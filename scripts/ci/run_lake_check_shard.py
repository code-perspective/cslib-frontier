#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Run sharded `leanexport` + `lake check --from-export` verification across the library.

Partitions every Lean module under `CslibFrontier/` and `CslibFrontierResults/` into
20 disjoint domain shards ending in a catch-all `core-other` shard so newly added
top-level directories are covered automatically and never dropped silently.

Each shard stays safely within a 16 GiB RAM runner (`ubuntu-24.04`) by:
1. Resolving `LEAN_PATH` and `PATH` once via a short-lived `lake env printenv` call and
   invoking `leanexport` directly (avoiding ~700 MiB of resident parent `lake` memory).
2. Sub-batching dense domain shards according to each shard's `max_batch_modules`
   (and tighter `paranoid_max_batch_modules` under `--paranoid`), emitting real-time
   per-batch progress to stderr, and deleting each temporary NDJSON export file
   immediately after checking it.
3. Inspecting `CslibFrontierResults.*` `.olean` parts (`.olean`, `.olean.server`,
   `.olean.private`) via Lean's `readModuleDataParts`: declaration-bearing modules (such as
   `CslibFrontierResults.Registry` or any future module adding declarations) undergo full
   `leanexport` + `lake check`, while zero-declaration registry entry modules (whose
   referenced theorems are already kernel-checked in full by the `CslibFrontier` shards)
   are verified via `leanexport <batch> --` + `lake check` so `CslibFrontierResults.Entries`
   does not re-export 500+ cross-domain imports in one process.

Note: `lake check` complements `scripts/CheckAxioms.lean` and does not replace it.
`lake check` replays exported terms through the kernel (and bundled external checkers
under `--paranoid`), while `CheckAxioms.lean` audits unreferenced custom axioms and
compiler-level declarations.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Sequence, TextIO

ROOT = Path(__file__).resolve().parents[2]
LIBRARY_ROOTS: tuple[str, ...] = ("CslibFrontier", "CslibFrontierResults")
RESULTS_PREFIX = "CslibFrontierResults"
ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
MAX_ARGV_BYTES = 1_048_576
BUILD_CHUNK_SIZE = 2000
RESULTS_EMPTY_BATCH_SIZE = 200


@dataclass(frozen=True)
class ShardSpec:
    """Declarative domain shard specification evaluated in order."""

    name: str
    prefixes: tuple[str, ...]
    description: str
    max_batch_modules: int
    paranoid_max_batch_modules: int | None = None
    is_catch_all: bool = False

    def effective_max_batch_modules(self, *, paranoid: bool = False) -> int:
        """Return the module batch cap for default or `--paranoid` execution."""
        if paranoid and self.paranoid_max_batch_modules is not None:
            return self.paranoid_max_batch_modules
        return self.max_batch_modules

    def matches(self, module: str) -> bool:
        """Return whether `module` is matched by this shard rule."""
        if self.is_catch_all:
            return True
        return any(
            module == prefix or module.startswith(prefix + ".")
            for prefix in self.prefixes
        )


# Ordered 20-shard layout: first matching rule owns the module. The final rule is the
# catch-all `core-other` shard so any newly added top-level directory is covered
# automatically. `max_batch_modules` bounds each `leanexport` invocation to <= 11.5 GiB
# peak process-tree RSS on standard 16 GiB `ubuntu-24.04` runners, while
# `paranoid_max_batch_modules` gives `--paranoid` runs extra memory headroom without
# pushing 4-vCPU wall times past the workflow timeout.
SHARDS: tuple[ShardSpec, ...] = (
    ShardSpec(
        name="computability-circuit-boolean",
        prefixes=("CslibFrontier.Computability.Circuit.Boolean",),
        description="Boolean circuit complexity and lower bounds",
        max_batch_modules=480,
    ),
    ShardSpec(
        name="computability-circuit-arithmetic",
        prefixes=("CslibFrontier.Computability.Circuit.Arithmetic",),
        description="Arithmetic circuits, PIT, and algebraic lower bounds",
        max_batch_modules=650,
    ),
    ShardSpec(
        name="computability-circuit-other",
        prefixes=("CslibFrontier.Computability.Circuit",),
        description="Remaining Circuit submodules (Frontier, Quantum, Monotone, etc.)",
        max_batch_modules=600,
    ),
    ShardSpec(
        name="computability-complexity-classes",
        prefixes=("CslibFrontier.Computability.Complexity.Classes",),
        description="Complexity classes, hierarchies, and separations",
        max_batch_modules=400,
        paranoid_max_batch_modules=380,
    ),
    ShardSpec(
        name="computability-complexity-other",
        prefixes=("CslibFrontier.Computability.Complexity",),
        description="Complexity problems, reductions, fine-grained, and completeness",
        max_batch_modules=500,
    ),
    ShardSpec(
        name="computability-machines-ram",
        prefixes=(
            "CslibFrontier.Computability.Machines",
            "CslibFrontier.Computability.WordRAM",
        ),
        description="Turing machine models and Word RAM computability",
        max_batch_modules=1700,
    ),
    ShardSpec(
        name="computability-comm-pcp",
        prefixes=(
            "CslibFrontier.Computability.Communication",
            "CslibFrontier.Computability.PCP",
            "CslibFrontier.Computability.Distributed",
            "CslibFrontier.Computability.LogSpaceDerandomization",
            "CslibFrontier.Computability.Automata",
            "CslibFrontier.Computability.Languages",
        ),
        description="Communication, PCP, distributed, automata, and formal languages",
        max_batch_modules=700,
    ),
    ShardSpec(
        name="computability-other",
        prefixes=("CslibFrontier.Computability",),
        description="Remaining Computability submodules (MCSP, QueryComplexity, etc.)",
        max_batch_modules=400,
    ),
    ShardSpec(
        name="foundations-data-comb",
        prefixes=(
            "CslibFrontier.Foundations.Data",
            "CslibFrontier.Foundations.Combinatorics",
        ),
        description="Foundations data encodings and combinatorics",
        max_batch_modules=1600,
    ),
    ShardSpec(
        name="foundations-algebra",
        prefixes=(
            "CslibFrontier.Foundations.Algebra",
            "CslibFrontier.Foundations.LinearAlgebra",
            "CslibFrontier.Foundations.RingTheory",
            "CslibFrontier.Foundations.FieldTheory",
            "CslibFrontier.Foundations.GroupTheory",
            "CslibFrontier.Foundations.NumberTheory",
        ),
        description="Foundations algebra, linear algebra, and number theory",
        max_batch_modules=1000,
    ),
    ShardSpec(
        name="foundations-other",
        prefixes=("CslibFrontier.Foundations",),
        description="Remaining Foundations submodules (Analysis, BooleanAnalysis, Quantum, etc.)",
        max_batch_modules=1350,
    ),
    ShardSpec(
        name="crypto-protocols-uc",
        prefixes=("CslibFrontier.Crypto.Protocols.UC",),
        description="Universal composability protocols",
        max_batch_modules=800,
        paranoid_max_batch_modules=350,
    ),
    ShardSpec(
        name="crypto-protocols-other",
        prefixes=("CslibFrontier.Crypto.Protocols",),
        description="Remaining cryptographic protocols (MPC, PIR, VOLE, KEM, etc.)",
        max_batch_modules=600,
        paranoid_max_batch_modules=400,
    ),
    ShardSpec(
        name="crypto-other",
        prefixes=("CslibFrontier.Crypto",),
        description="Computational cryptography, primitives, and games",
        max_batch_modules=600,
    ),
    ShardSpec(
        name="algorithms",
        prefixes=("CslibFrontier.Algorithms",),
        description="Algorithms",
        max_batch_modules=500,
    ),
    ShardSpec(
        name="datastructure",
        prefixes=("CslibFrontier.DataStructure",),
        description="Data structures",
        max_batch_modules=550,
        paranoid_max_batch_modules=380,
    ),
    ShardSpec(
        name="logics",
        prefixes=("CslibFrontier.Logics",),
        description="Logics",
        max_batch_modules=1000,
    ),
    ShardSpec(
        name="probability-game",
        prefixes=(
            "CslibFrontier.Probability",
            "CslibFrontier.GameTheory",
        ),
        description="Probability and game theory",
        max_batch_modules=1100,
    ),
    ShardSpec(
        name="languages-ml",
        prefixes=(
            "CslibFrontier.Languages",
            "CslibFrontier.MachineLearning",
        ),
        description="Languages and machine learning",
        max_batch_modules=700,
    ),
    ShardSpec(
        name="core-other",
        prefixes=(),
        description=(
            "Catch-all shard covering Tactic, Privacy, Databases, Systems, "
            "root modules, CslibFrontierResults, and any new top-level directory"
        ),
        max_batch_modules=500,
        is_catch_all=True,
    ),
)

SHARD_BY_NAME: dict[str, ShardSpec] = {spec.name: spec for spec in SHARDS}


def validate_shard_specs(specs: Sequence[ShardSpec] = SHARDS) -> None:
    """Validate structural invariants of the shard specification table."""
    if not specs:
        raise ValueError("SHARDS must not be empty")
    seen_names: set[str] = set()
    catch_all_indices: list[int] = []
    for idx, spec in enumerate(specs):
        if not spec.name or any(ch.isspace() for ch in spec.name):
            raise ValueError(f"invalid shard name: {spec.name!r}")
        if spec.name in seen_names:
            raise ValueError(f"duplicate shard name: {spec.name!r}")
        seen_names.add(spec.name)
        if spec.max_batch_modules < 1:
            raise ValueError(
                f"shard {spec.name!r} max_batch_modules must be >= 1, got {spec.max_batch_modules}"
            )
        if spec.paranoid_max_batch_modules is not None:
            if spec.paranoid_max_batch_modules < 1:
                raise ValueError(
                    f"shard {spec.name!r} paranoid_max_batch_modules must be >= 1, "
                    f"got {spec.paranoid_max_batch_modules}"
                )
            if spec.paranoid_max_batch_modules > spec.max_batch_modules:
                raise ValueError(
                    f"shard {spec.name!r} paranoid_max_batch_modules "
                    f"({spec.paranoid_max_batch_modules}) must be <= max_batch_modules "
                    f"({spec.max_batch_modules})"
                )
        if spec.is_catch_all:
            catch_all_indices.append(idx)
            if spec.prefixes:
                raise ValueError(
                    f"catch-all shard {spec.name!r} must not define prefixes"
                )
        else:
            if not spec.prefixes:
                raise ValueError(
                    f"non-catch-all shard {spec.name!r} must define prefixes"
                )
    if catch_all_indices != [len(specs) - 1]:
        raise ValueError(
            "SHARDS must have exactly one catch-all shard at the final position"
        )
    if specs[-1].name != "core-other":
        raise ValueError("catch-all shard must be named 'core-other'")


def discover_modules(
    root: Path = ROOT,
    library_roots: Sequence[str] = LIBRARY_ROOTS,
) -> list[str]:
    """Discover every `.lean` module under `library_roots` in deterministic sorted order."""
    modules: list[str] = []
    for lib_root in library_roots:
        lib_dir = root / lib_root
        if not lib_dir.is_dir():
            continue
        for path in sorted(lib_dir.rglob("*.lean")):
            if not path.is_file():
                continue
            rel = path.relative_to(lib_dir)
            if any(part.startswith(".") for part in rel.parts):
                continue
            mod = ".".join((lib_root,) + rel.with_suffix("").parts)
            modules.append(mod)
    modules.sort()
    return modules


def assign_module(module: str, specs: Sequence[ShardSpec] = SHARDS) -> str:
    """Assign a single module to the first matching shard."""
    for spec in specs:
        if spec.matches(module):
            return spec.name
    raise ValueError(f"module {module!r} did not match any shard")


def partition_modules(
    modules: Sequence[str],
    specs: Sequence[ShardSpec] = SHARDS,
) -> dict[str, list[str]]:
    """Partition `modules` into an ordered `{shard_name: [module, ...]}` mapping."""
    validate_shard_specs(specs)
    buckets: dict[str, list[str]] = {spec.name: [] for spec in specs}
    for mod in sorted(modules):
        shard_name = assign_module(mod, specs)
        buckets[shard_name].append(mod)
    return buckets


def verify_partition(
    modules: Sequence[str],
    buckets: dict[str, list[str]],
    specs: Sequence[ShardSpec] = SHARDS,
    *,
    require_non_empty: bool = False,
) -> list[str]:
    """Verify exact 100% coverage and pairwise disjointness; return list of errors."""
    errors: list[str] = []
    try:
        validate_shard_specs(specs)
    except ValueError as exc:
        errors.append(str(exc))
        return errors

    expected_names = [spec.name for spec in specs]
    if list(buckets.keys()) != expected_names:
        errors.append(
            f"shard keys mismatch: expected {expected_names}, got {list(buckets.keys())}"
        )

    expected_set = set(modules)
    if len(expected_set) != len(modules):
        errors.append("input module list contains duplicates")

    seen: dict[str, str] = {}
    for shard_name, shard_mods in buckets.items():
        if require_non_empty and not shard_mods:
            errors.append(f"shard {shard_name!r} matched 0 modules")
        for mod in shard_mods:
            if mod in seen:
                errors.append(
                    f"module {mod!r} assigned to both {seen[mod]!r} and {shard_name!r}"
                )
            else:
                seen[mod] = shard_name

    covered_set = set(seen.keys())
    missing = sorted(expected_set - covered_set)
    extra = sorted(covered_set - expected_set)
    if missing:
        errors.append(
            f"{len(missing)} module(s) missing from partition (first: {missing[0]!r})"
        )
    if extra:
        errors.append(
            f"{len(extra)} unexpected module(s) in partition (first: {extra[0]!r})"
        )
    return errors


def chunk_modules(modules: Sequence[str], max_batch_modules: int) -> list[list[str]]:
    """Split `modules` deterministically into balanced chunks of at most `max_batch_modules`."""
    if max_batch_modules < 1:
        raise ValueError(f"max_batch_modules must be >= 1, got {max_batch_modules}")
    if not modules:
        return []
    n = len(modules)
    num_batches = (n + max_batch_modules - 1) // max_batch_modules
    base, rem = divmod(n, num_batches)
    batches: list[list[str]] = []
    idx = 0
    for i in range(num_batches):
        size = base + (1 if i < rem else 0)
        batches.append(list(modules[idx : idx + size]))
        idx += size
    return batches


def check_argv_budget(cmd: Sequence[str], limit: int = MAX_ARGV_BYTES) -> None:
    """Fail cleanly if a subprocess argv would exceed a safe OS budget."""
    total = sum(len(arg.encode("utf-8")) + 1 for arg in cmd)
    if total > limit:
        raise ValueError(
            f"command argv size {total} bytes exceeds safe limit {limit} bytes "
            f"({len(cmd)} arguments); split this shard further"
        )


def resolve_lean_env(root: Path = ROOT) -> tuple[str, str, str]:
    """Resolve `(LEAN_PATH, PATH, leanexport_bin)` via short-lived `lake env printenv`."""
    env = os.environ.copy()
    env["LEAN_ABORT_ON_PANIC"] = "1"
    lean_path_proc = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=root,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if lean_path_proc.returncode != 0 or not lean_path_proc.stdout.strip():
        raise RuntimeError(
            f"failed to resolve LEAN_PATH via `lake env printenv`: "
            f"{lean_path_proc.stderr.strip()}"
        )
    path_proc = subprocess.run(
        ["lake", "env", "printenv", "PATH"],
        cwd=root,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if path_proc.returncode != 0 or not path_proc.stdout.strip():
        raise RuntimeError(
            f"failed to resolve PATH via `lake env printenv`: "
            f"{path_proc.stderr.strip()}"
        )
    lean_path = lean_path_proc.stdout.strip()
    path_val = path_proc.stdout.strip()
    leanexport_bin = shutil.which("leanexport", path=path_val)
    if not leanexport_bin:
        raise RuntimeError(
            "could not locate `leanexport` on resolved Lake toolchain PATH"
        )
    return lean_path, path_val, leanexport_bin


def inspect_declared_const_counts(
    modules: Sequence[str],
    *,
    root: Path = ROOT,
    lean_path: str,
    path_val: str,
) -> dict[str, int]:
    """Count declared constants across `.olean`/`.olean.server`/`.olean.private` per module."""
    if not modules:
        return {}
    lean_bin = shutil.which("lean", path=path_val)
    if not lean_bin:
        raise RuntimeError("could not locate `lean` on resolved Lake toolchain PATH")

    lean_code = """
import Lean
open Lean

#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let path? ← IO.getEnv "SHARD_INSPECT_MODULES_FILE"
  let some path := path? | throw <| IO.userError "missing SHARD_INSPECT_MODULES_FILE"
  let raw ← IO.FS.readFile (System.FilePath.mk path)
  let mods ← IO.ofExcept (Json.parse raw >>= fromJson? (α := Array String))
  for modStr in mods do
    let mod := modStr.toName
    let olean ← findOLean mod
    let srv := OLeanLevel.adjustFileName olean .server
    let priv := OLeanLevel.adjustFileName olean .private
    let srvExists ← srv.pathExists
    let privExists ← priv.pathExists
    unless srvExists == privExists do
      throw <| IO.userError s!"incomplete split module outputs for {modStr}: {olean}"
    let fnames : Array System.FilePath :=
      if srvExists then #[olean, srv, priv] else #[olean]
    let parts ← readModuleDataParts fnames
    let some (exportedData, _) := parts[0]?
      | throw <| IO.userError s!"cannot read module data for {modStr}: {olean}"
    unless exportedData.isModule == srvExists do
      throw <| IO.userError s!"incomplete split module outputs for {modStr}: {olean}"
    let mut count := 0
    for (md, _) in parts do
      unless md.constNames.size == md.constants.size do
        throw <| IO.userError s!"malformed module constant table for {modStr}: {olean}"
      count := count + md.constNames.size
    IO.println s!"CONST_COUNT {modStr} {count}"
"""
    with tempfile.TemporaryDirectory(prefix="lake-check-inspect-") as tmp_dir:
        modules_file = Path(tmp_dir) / "modules.json"
        modules_file.write_text(json.dumps(list(modules)), encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = lean_path
        env["PATH"] = path_val
        env["LEAN_ABORT_ON_PANIC"] = "1"
        env["SHARD_INSPECT_MODULES_FILE"] = str(modules_file)

        proc = subprocess.run(
            [lean_bin, "--stdin"],
            cwd=root,
            env=env,
            input=lean_code,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
    if proc.returncode != 0:
        raise RuntimeError(
            f"failed to inspect compiled .olean declarations (exit {proc.returncode}): "
            f"{proc.stderr.strip() or proc.stdout.strip()}"
        )
    counts: dict[str, int] = {}
    for line in proc.stdout.splitlines():
        if line.startswith("CONST_COUNT "):
            parts = line.split()
            if len(parts) == 3:
                counts[parts[1]] = int(parts[2])
    missing = [m for m in modules if m not in counts]
    if missing:
        raise RuntimeError(
            f"missing declaration count for {len(missing)} module(s) (first: {missing[0]!r})"
        )
    return counts


def build_leanexport_cmd(
    modules: Sequence[str],
    *,
    leanexport_bin: str = "leanexport",
    empty_constants: bool = False,
) -> list[str]:
    """Construct the `leanexport` command for `modules`."""
    cmd = [leanexport_bin, *modules]
    if empty_constants:
        cmd.append("--")
    check_argv_budget(cmd)
    return cmd


def build_lake_check_cmd(
    export_path: Path,
    *,
    paranoid: bool = False,
    no_sandbox: bool = False,
) -> list[str]:
    """Construct the `lake check --from-export` command."""
    cmd = ["lake", "check", "--from-export", str(export_path)]
    if paranoid:
        cmd.append("--paranoid")
    if no_sandbox:
        cmd.append("--inadvisably-no-sandbox")
    cmd.append("--json")
    return cmd


def parse_used_axioms(check_axioms_step: dict) -> list[str]:
    """Extract axiom names from the `report.check_axioms` step."""
    output = check_axioms_step.get("output")
    if not isinstance(output, dict):
        raise ValueError(f"malformed check_axioms output: {output!r}")
    str_obj = output.get("str")
    if not isinstance(str_obj, dict) or not isinstance(str_obj.get("string"), str):
        raise ValueError(f"missing string in check_axioms output: {output!r}")
    text = str_obj["string"].strip()
    if text == "Uses no axioms":
        return []
    prefix = "Uses axioms:"
    if not text.startswith(prefix):
        raise ValueError(f"unexpected check_axioms output string: {text!r}")
    raw = text[len(prefix) :].strip()
    if not raw:
        raise ValueError(f"empty axiom list in check_axioms output: {text!r}")
    axioms = [item.strip() for item in raw.split(",") if item.strip()]
    if not axioms:
        raise ValueError(f"empty axiom list in check_axioms output: {text!r}")
    return axioms


def validate_lake_check_report(
    report_data: object,
    *,
    paranoid: bool = False,
    no_sandbox: bool = False,
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
) -> dict:
    """Validate parsed `lake check --json` JSON and return structured verdict summary.

    Raises `ValueError` on any non-accepted judgement, failed kernel, sandbox mismatch,
    or axiom outside `allowed_axioms`.
    """
    if not isinstance(report_data, dict):
        raise ValueError("lake check JSON output is not an object")

    judgement = report_data.get("judgement")
    sandboxed = report_data.get("sandboxed")
    report = report_data.get("report")
    if not isinstance(report, dict):
        raise ValueError("lake check JSON missing 'report' object")

    if not no_sandbox and sandboxed is not True:
        raise ValueError(
            f"lake check ran without sandbox (sandboxed={sandboxed!r})"
        )

    check_axioms = report.get("check_axioms")
    if not isinstance(check_axioms, dict):
        raise ValueError("lake check JSON missing 'report.check_axioms'")
    if check_axioms.get("judgement") != "success":
        raise ValueError(f"lake check axiom step failed: {check_axioms!r}")
    axioms = parse_used_axioms(check_axioms)
    disallowed = sorted(ax for ax in axioms if ax not in allowed_axioms)
    if disallowed:
        raise ValueError(
            f"disallowed axiom(s) reported by lake check: {', '.join(disallowed)}"
        )

    kernel_reports = report.get("kernel_reports")
    if not isinstance(kernel_reports, dict) or not kernel_reports:
        raise ValueError("lake check JSON missing non-empty 'report.kernel_reports'")

    failed_kernels: list[str] = []
    kernel_statuses: dict[str, str] = {}
    for kernel_name, step_report in kernel_reports.items():
        status = (
            step_report.get("judgement")
            if isinstance(step_report, dict)
            else None
        )
        kernel_statuses[str(kernel_name)] = str(status)
        if status != "success":
            failed_kernels.append(f"{kernel_name}={status}")
    if failed_kernels:
        raise ValueError(f"kernel checker failure(s): {', '.join(failed_kernels)}")
    if paranoid and len(kernel_reports) < 2:
        raise ValueError(
            f"--paranoid requested but only {len(kernel_reports)} kernel report(s) ran"
        )

    if judgement != "accepted":
        raise ValueError(
            f"lake check judgement was {judgement!r}, expected 'accepted'"
        )

    return {
        "judgement": judgement,
        "sandboxed": bool(sandboxed),
        "axioms": axioms,
        "kernels": kernel_statuses,
    }


def validate_export_file(export_path: Path) -> int:
    """Confirm `export_path` exists, is non-empty, and starts with a valid NDJSON meta header."""
    if not export_path.is_file():
        raise ValueError(f"leanexport output file missing: {export_path}")
    size = export_path.stat().st_size
    if size <= 0:
        raise ValueError(f"leanexport produced an empty export file: {export_path}")
    with export_path.open("rb") as fh:
        first_line = fh.readline()
    try:
        header = json.loads(first_line.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError(f"leanexport produced invalid NDJSON header: {exc}") from exc
    if not isinstance(header, dict) or "meta" not in header:
        raise ValueError("leanexport header missing 'meta' field")
    return size


def build_shard_modules(
    modules: Sequence[str],
    *,
    root: Path = ROOT,
    chunk_size: int = BUILD_CHUNK_SIZE,
    dry_run: bool = False,
) -> list[list[str]]:
    """Build `modules` via chunked `lake build` commands; return commands run."""
    if not modules:
        return []
    commands: list[list[str]] = []
    env = os.environ.copy()
    env["LEAN_ABORT_ON_PANIC"] = "1"
    for offset in range(0, len(modules), chunk_size):
        chunk = list(modules[offset : offset + chunk_size])
        cmd = ["lake", "build", *chunk]
        check_argv_budget(cmd)
        commands.append(cmd)
        if not dry_run:
            proc = subprocess.run(cmd, cwd=root, env=env, check=False)
            if proc.returncode != 0:
                raise RuntimeError(
                    f"lake build failed with exit code {proc.returncode} "
                    f"on chunk starting at index {offset} ({chunk[0]})"
                )
    return commands


def _emit_progress(stream: TextIO | None, message: str) -> None:
    """Write a flushed real-time progress line when `stream` is enabled."""
    if stream is not None:
        print(message, file=stream, flush=True)


def _run_single_batch(
    batch_label: str,
    modules: Sequence[str],
    *,
    root: Path,
    lean_path: str,
    path_val: str,
    leanexport_bin: str,
    paranoid: bool,
    export_dir: Path | None,
    no_sandbox: bool,
    empty_constants: bool = False,
    batch_index: int = 1,
    batch_total: int = 1,
    progress_stream: TextIO | None = None,
) -> dict:
    """Export one batch directly via `leanexport` and verify via `lake check --from-export`."""
    export_cmd = build_leanexport_cmd(
        modules, leanexport_bin=leanexport_bin, empty_constants=empty_constants
    )

    export_env = os.environ.copy()
    export_env["LEAN_PATH"] = lean_path
    export_env["PATH"] = path_val
    export_env["LEAN_ABORT_ON_PANIC"] = "1"

    check_env = os.environ.copy()
    check_env["LEAN_ABORT_ON_PANIC"] = "1"

    export_path: Path | None = None
    tmp_dir_obj: tempfile.TemporaryDirectory[str] | None = None
    started_batch = time.monotonic()
    try:
        mod_word = "module" if len(modules) == 1 else "modules"
        empty_note = " (empty constants)" if empty_constants else ""
        _emit_progress(
            progress_stream,
            f"[lake-check] batch {batch_index}/{batch_total} ({batch_label}): "
            f"exporting {len(modules)} {mod_word}{empty_note}...",
        )

        if export_dir is not None:
            export_dir.mkdir(parents=True, exist_ok=True)
            fd, raw_path = tempfile.mkstemp(
                prefix=f"lake-check-{batch_label}-",
                suffix=".ndjson",
                dir=str(export_dir),
            )
            export_path = Path(raw_path)
            os.close(fd)
        else:
            tmp_dir_obj = tempfile.TemporaryDirectory(prefix=f"lake-check-{batch_label}-")
            export_path = Path(tmp_dir_obj.name) / f"{batch_label}.ndjson"
        t0 = time.monotonic()
        with export_path.open("wb") as out_fh:
            export_proc = subprocess.run(
                export_cmd,
                cwd=root,
                env=export_env,
                stdout=out_fh,
                stderr=subprocess.PIPE,
                text=False,
                check=False,
            )
        export_seconds = time.monotonic() - t0
        export_stderr = export_proc.stderr.decode("utf-8", errors="replace")
        if export_proc.returncode != 0:
            raise RuntimeError(
                f"leanexport failed for {batch_label!r} "
                f"(exit {export_proc.returncode}): {export_stderr.strip()}"
            )
        if "PANIC" in export_stderr:
            raise RuntimeError(
                f"leanexport reported PANIC for {batch_label!r}: "
                f"{export_stderr.strip()}"
            )
        export_bytes = validate_export_file(export_path)
        export_mib = export_bytes / (1024 * 1024)
        mode_note = " --paranoid" if paranoid else ""
        _emit_progress(
            progress_stream,
            f"[lake-check] batch {batch_index}/{batch_total} ({batch_label}): "
            f"exported {export_mib:.2f} MiB in {export_seconds:.2f}s; "
            f"starting lake check{mode_note}...",
        )

        check_cmd = build_lake_check_cmd(
            export_path, paranoid=paranoid, no_sandbox=no_sandbox
        )
        t1 = time.monotonic()
        check_proc = subprocess.run(
            check_cmd,
            cwd=root,
            env=check_env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        check_seconds = time.monotonic() - t1

        parsed_report: object = None
        parse_error: str | None = None
        if check_proc.stdout.strip():
            try:
                parsed_report = json.loads(check_proc.stdout)
            except json.JSONDecodeError as exc:
                parse_error = f"failed to parse lake check JSON output: {exc}"

        if check_proc.returncode != 0:
            detail = (
                json.dumps(parsed_report)
                if parsed_report is not None
                else (check_proc.stderr.strip() or check_proc.stdout.strip())
            )
            raise RuntimeError(
                f"lake check failed for {batch_label!r} "
                f"(exit {check_proc.returncode}): {detail}"
            )
        if parse_error is not None:
            raise RuntimeError(parse_error)

        verdict = validate_lake_check_report(
            parsed_report, paranoid=paranoid, no_sandbox=no_sandbox
        )
        total_seconds = time.monotonic() - started_batch
        kernels_str = ", ".join(
            f"{k}={v}" for k, v in sorted(verdict["kernels"].items())
        )
        _emit_progress(
            progress_stream,
            f"[lake-check] batch {batch_index}/{batch_total} ({batch_label}): "
            f"{verdict['judgement']} in {check_seconds:.2f}s "
            f"(total {total_seconds:.2f}s; kernels: {kernels_str})",
        )
        return {
            "batch": batch_label,
            "module_count": len(modules),
            "empty_constants": empty_constants,
            "export_bytes": export_bytes,
            "export_mib": round(export_mib, 2),
            "export_seconds": round(export_seconds, 2),
            "check_seconds": round(check_seconds, 2),
            "total_seconds": round(total_seconds, 2),
            **verdict,
        }
    finally:
        if export_path is not None:
            try:
                export_path.unlink(missing_ok=True)
            except OSError:
                pass
        if tmp_dir_obj is not None:
            tmp_dir_obj.cleanup()


def plan_shard_batches(
    shard_name: str,
    modules: Sequence[str],
    *,
    max_batch_modules: int | None = None,
    paranoid: bool = False,
    results_const_counts: dict[str, int] | None = None,
) -> list[tuple[str, list[str], bool]]:
    """Return ordered `(batch_label, batch_modules, empty_constants)` tuples for a shard."""
    spec = SHARD_BY_NAME.get(shard_name)
    cap = (
        max_batch_modules
        if max_batch_modules is not None
        else (
            spec.effective_max_batch_modules(paranoid=paranoid)
            if spec is not None
            else 500
        )
    )
    cf_mods = [
        m
        for m in modules
        if not (m == RESULTS_PREFIX or m.startswith(RESULTS_PREFIX + "."))
    ]
    res_mods = [
        m
        for m in modules
        if (m == RESULTS_PREFIX or m.startswith(RESULTS_PREFIX + "."))
    ]

    planned: list[tuple[str, list[str], bool]] = []
    cf_chunks = chunk_modules(cf_mods, cap)
    for idx, chunk in enumerate(cf_chunks, 1):
        label = (
            shard_name
            if len(cf_chunks) == 1 and not res_mods
            else f"{shard_name}-b{idx}"
        )
        planned.append((label, chunk, False))

    if res_mods:
        if results_const_counts is None:
            # Dry-run planning before `.olean` inspection: isolate `Entries` and chunk the rest.
            monolith = [m for m in res_mods if m == f"{RESULTS_PREFIX}.Entries"]
            other_res = [m for m in res_mods if m != f"{RESULTS_PREFIX}.Entries"]
            if monolith:
                planned.append((f"{shard_name}-results-entries-root", monolith, False))
            res_chunks = chunk_modules(other_res, RESULTS_EMPTY_BATCH_SIZE)
            for idx, chunk in enumerate(res_chunks, 1):
                planned.append((f"{shard_name}-results-{idx}", chunk, False))
        else:
            for mod, cnt in results_const_counts.items():
                if isinstance(cnt, bool) or not isinstance(cnt, int) or cnt < 0:
                    raise ValueError(
                        f"invalid declared constant count for {mod!r}: {cnt!r}"
                    )
            empty_mods = [m for m in res_mods if results_const_counts.get(m, 1) == 0]
            decl_mods = [m for m in res_mods if results_const_counts.get(m, 1) != 0]
            for idx, chunk in enumerate(chunk_modules(decl_mods, cap), 1):
                planned.append((f"{shard_name}-results-decls-{idx}", chunk, False))
            # Keep monolithic `CslibFrontierResults.Entries` in its own import batch so
            # its 500+ imports never stack with `CslibFrontierResults.Entries.*` imports.
            monolith = [m for m in empty_mods if m == f"{RESULTS_PREFIX}.Entries"]
            other_empty = [m for m in empty_mods if m != f"{RESULTS_PREFIX}.Entries"]
            if monolith:
                planned.append((f"{shard_name}-results-entries-root", monolith, True))
            for idx, chunk in enumerate(
                chunk_modules(other_empty, RESULTS_EMPTY_BATCH_SIZE), 1
            ):
                planned.append((f"{shard_name}-results-entries-{idx}", chunk, True))

    return planned


def run_shard_check(
    shard_name: str,
    modules: Sequence[str],
    *,
    root: Path = ROOT,
    paranoid: bool = False,
    export_dir: Path | None = None,
    dry_run: bool = False,
    no_sandbox: bool = False,
    max_batch_modules: int | None = None,
    progress_stream: TextIO | None = None,
) -> dict:
    """Export and kernel-check every batch of `modules` in `shard_name`."""
    if not modules:
        raise ValueError(f"shard {shard_name!r} has no modules to check")

    if dry_run:
        batches = plan_shard_batches(
            shard_name,
            modules,
            max_batch_modules=max_batch_modules,
            paranoid=paranoid,
        )
        batch_previews = []
        for label, batch_mods, empty_consts in batches:
            export_cmd = build_leanexport_cmd(
                batch_mods, leanexport_bin="leanexport", empty_constants=empty_consts
            )
            placeholder = (
                (export_dir / f"lake-check-{label}.ndjson")
                if export_dir is not None
                else Path(tempfile.gettempdir()) / f"lake-check-{label}.ndjson"
            )
            check_cmd = build_lake_check_cmd(
                placeholder, paranoid=paranoid, no_sandbox=no_sandbox
            )
            batch_previews.append(
                {
                    "batch": label,
                    "module_count": len(batch_mods),
                    "empty_constants": empty_consts,
                    "export_cmd_argv_bytes": sum(
                        len(a.encode("utf-8")) + 1 for a in export_cmd
                    ),
                    "export_cmd_preview": [
                        *export_cmd[:4],
                        f"... ({len(batch_mods)} modules)",
                    ],
                    "check_cmd": check_cmd,
                }
            )
        return {
            "shard": shard_name,
            "dry_run": True,
            "module_count": len(modules),
            "batch_count": len(batch_previews),
            "paranoid": paranoid,
            "sandboxed": not no_sandbox,
            "batches": batch_previews,
            "check_cmd": batch_previews[0]["check_cmd"],
        }

    lean_path, path_val, leanexport_bin = resolve_lean_env(root)
    res_mods = [
        m
        for m in modules
        if (m == RESULTS_PREFIX or m.startswith(RESULTS_PREFIX + "."))
    ]
    const_counts = (
        inspect_declared_const_counts(
            res_mods, root=root, lean_path=lean_path, path_val=path_val
        )
        if res_mods
        else None
    )
    batches = plan_shard_batches(
        shard_name,
        modules,
        max_batch_modules=max_batch_modules,
        paranoid=paranoid,
        results_const_counts=const_counts,
    )

    stream = sys.stderr if progress_stream is None else progress_stream
    batch_total = len(batches)
    started_total = time.monotonic()
    batch_results: list[dict] = []
    all_axioms: list[str] = []
    merged_kernels: dict[str, str] = {}
    for batch_index, (label, batch_mods, empty_consts) in enumerate(batches, 1):
        res = _run_single_batch(
            label,
            batch_mods,
            root=root,
            lean_path=lean_path,
            path_val=path_val,
            leanexport_bin=leanexport_bin,
            paranoid=paranoid,
            export_dir=export_dir,
            no_sandbox=no_sandbox,
            empty_constants=empty_consts,
            batch_index=batch_index,
            batch_total=batch_total,
            progress_stream=stream,
        )
        batch_results.append(res)
        for ax in res["axioms"]:
            if ax not in all_axioms:
                all_axioms.append(ax)
        merged_kernels.update(res["kernels"])

    total_seconds = time.monotonic() - started_total
    total_export_bytes = sum(r["export_bytes"] for r in batch_results)
    max_export_bytes = max(r["export_bytes"] for r in batch_results)
    return {
        "shard": shard_name,
        "module_count": len(modules),
        "batch_count": len(batch_results),
        "paranoid": paranoid,
        "sandboxed": all(r["sandboxed"] for r in batch_results),
        "judgement": "accepted",
        "axioms": all_axioms,
        "kernels": merged_kernels,
        "export_bytes": total_export_bytes,
        "export_mib": round(total_export_bytes / (1024 * 1024), 2),
        "max_batch_export_mib": round(max_export_bytes / (1024 * 1024), 2),
        "export_seconds": round(sum(r["export_seconds"] for r in batch_results), 2),
        "check_seconds": round(sum(r["check_seconds"] for r in batch_results), 2),
        "total_seconds": round(total_seconds, 2),
        "batches": batch_results,
    }


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Partition CslibFrontier and CslibFrontierResults into balanced domain "
            "shards and run `leanexport` + `lake check --from-export`."
        )
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root directory (default: auto-detected)",
    )
    parser.add_argument(
        "--list-shards",
        action="store_true",
        help="print all configured shard names (JSON array with --json)",
    )
    parser.add_argument(
        "--check-partition",
        action="store_true",
        help="verify 100%% module coverage and exact pairwise disjointness across shards",
    )
    parser.add_argument(
        "--require-non-empty",
        action="store_true",
        help="with --check-partition, also fail if any shard matches zero modules",
    )
    parser.add_argument(
        "--shard",
        metavar="NAME",
        help="shard name to inspect, build, or verify",
    )
    parser.add_argument(
        "--list-modules",
        action="store_true",
        help="with --shard, print the shard's modules without running checks",
    )
    parser.add_argument(
        "--build-only",
        action="store_true",
        help="with --shard, build only the shard's modules via `lake build` and exit",
    )
    parser.add_argument(
        "--max-batch-modules",
        type=int,
        default=None,
        help="override the per-shard maximum modules per `leanexport` batch",
    )
    parser.add_argument(
        "--paranoid",
        action="store_true",
        help="pass --paranoid to `lake check` to run all bundled external kernels",
    )
    parser.add_argument(
        "--export-dir",
        type=Path,
        default=None,
        help="directory for temporary NDJSON export file (removed on exit)",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="resolve shard modules and print commands without executing them",
    )
    parser.add_argument(
        "--inadvisably-no-sandbox",
        action="store_true",
        help="pass --inadvisably-no-sandbox to `lake check` (for local debugging only)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="emit structured JSON output",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    root = args.root.resolve()

    if args.max_batch_modules is not None and args.max_batch_modules < 1:
        parser.error("--max-batch-modules must be at least 1")

    if args.list_shards:
        validate_shard_specs(SHARDS)
        names = [spec.name for spec in SHARDS]
        if args.json:
            print(json.dumps(names))
        else:
            modules = discover_modules(root)
            buckets = partition_modules(modules, SHARDS)
            for spec in SHARDS:
                shard_mods = buckets[spec.name]
                count = len(shard_mods)
                batches = (
                    len(
                        plan_shard_batches(
                            spec.name,
                            shard_mods,
                            max_batch_modules=args.max_batch_modules,
                            paranoid=args.paranoid,
                        )
                    )
                    if count
                    else 0
                )
                suffix = "es" if batches != 1 else ""
                print(
                    f"{spec.name:34s} {count:6d} mods  "
                    f"({batches} batch{suffix})  {spec.description}"
                )
        return 0

    if args.check_partition:
        modules = discover_modules(root)
        buckets = partition_modules(modules, SHARDS)
        errors = verify_partition(
            modules,
            buckets,
            SHARDS,
            require_non_empty=args.require_non_empty,
        )
        if not modules:
            errors.append(f"no Lean modules discovered under {root}")
        counts = {name: len(mods) for name, mods in buckets.items()}
        if args.json:
            print(
                json.dumps(
                    {
                        "ok": not errors,
                        "total_modules": len(modules),
                        "shard_count": len(SHARDS),
                        "shards": counts,
                        "errors": errors,
                    },
                    indent=2,
                )
            )
        else:
            if errors:
                for err in errors:
                    print(f"error: {err}", file=sys.stderr)
            else:
                print(
                    f"Partition OK: {len(modules)} modules across {len(SHARDS)} disjoint shards."
                )
                for name, count in counts.items():
                    print(f"  {name:34s} {count:6d}")
        return 1 if errors else 0

    if not args.shard:
        parser.error("specify one of --list-shards, --check-partition, or --shard NAME")

    if args.shard not in SHARD_BY_NAME:
        print(
            f"error: unknown shard {args.shard!r}; valid shards: "
            f"{', '.join(spec.name for spec in SHARDS)}",
            file=sys.stderr,
        )
        return 2

    modules = discover_modules(root)
    buckets = partition_modules(modules, SHARDS)
    errors = verify_partition(modules, buckets, SHARDS)
    if errors:
        for err in errors:
            print(f"error: partition invariant violated: {err}", file=sys.stderr)
        return 1

    shard_modules = buckets[args.shard]

    if args.list_modules:
        if args.json:
            print(json.dumps(shard_modules))
        else:
            for mod in shard_modules:
                print(mod)
        return 0

    if args.build_only:
        if not shard_modules:
            print(
                f"error: shard {args.shard!r} matched 0 modules under {root}",
                file=sys.stderr,
            )
            return 1
        try:
            cmds = build_shard_modules(
                shard_modules, root=root, dry_run=args.dry_run
            )
        except (RuntimeError, ValueError) as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        if args.json:
            print(
                json.dumps(
                    {
                        "shard": args.shard,
                        "module_count": len(shard_modules),
                        "build_chunks": len(cmds),
                        "dry_run": args.dry_run,
                    },
                    indent=2,
                )
            )
        else:
            action = "Would build" if args.dry_run else "Built"
            print(
                f"{action} {len(shard_modules)} module(s) for shard {args.shard!r} "
                f"in {len(cmds)} chunk(s)."
            )
        return 0

    try:
        result = run_shard_check(
            args.shard,
            shard_modules,
            root=root,
            paranoid=args.paranoid,
            export_dir=args.export_dir,
            dry_run=args.dry_run,
            no_sandbox=args.inadvisably_no_sandbox,
            max_batch_modules=args.max_batch_modules,
        )
    except (RuntimeError, ValueError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(result, indent=2))
    elif args.dry_run:
        print(
            f"Dry run for shard {result['shard']!r}: "
            f"{result['module_count']} modules across {result['batch_count']} batch(es), "
            f"paranoid={result['paranoid']}, sandboxed={result['sandboxed']}"
        )
        for b in result["batches"]:
            print(
                f"  [{b['batch']}] {b['module_count']} mods, "
                f"argv={b['export_cmd_argv_bytes']} bytes, "
                f"check={' '.join(b['check_cmd'])}"
            )
    else:
        print(
            f"Shard {result['shard']!r}: {result['judgement']} "
            f"({result['module_count']} modules, {result['batch_count']} batch(es), "
            f"max export {result['max_batch_export_mib']} MiB, "
            f"export {result['export_seconds']}s, check {result['check_seconds']}s, "
            f"total {result['total_seconds']}s, sandboxed={result['sandboxed']})"
        )
        axioms_str = ", ".join(result["axioms"]) if result["axioms"] else "(none)"
        kernels_str = ", ".join(
            f"{k}={v}" for k, v in sorted(result["kernels"].items())
        )
        print(f"  axioms:  {axioms_str}")
        print(f"  kernels: {kernels_str}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
