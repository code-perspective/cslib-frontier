#!/usr/bin/env python3
"""Run CI's locally reproducible source and Lean validation; `scripts/check.sh` calls this.

Usage: python3 scripts/full_check.py [--base REF] [--advisories | --advisory-only]
           [--pr-body FILE | --pr N]

`STEPS` mirrors source-checks and lean-checks in job order, always running gated steps.
Use the working tree and the merge base of REF (default `origin/main`) with `HEAD` where CI
compares its merge commit with its first parent. Report every step and log, even after failure.

`scripts/check.sh` runs `PREFLIGHT` before cache bootstrap. `LOCAL_STEPS` check local artifact
restores after `STEPS`. `CI_ONLY` records exceptions such as hosted cache and GitHub operations.
`scripts/test_full_check.py` checks step coverage, commands, conditions, environment, order,
and the required `ci-checks` aggregator's dependencies, publication output and failure behavior.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import TextIO

try:
    import check_vm_map_count
    from check_progress import run_logged
except ModuleNotFoundError:
    from scripts import check_vm_map_count
    from scripts.check_progress import run_logged

ROOT = Path(__file__).resolve().parent.parent


@dataclass(frozen=True)
class Step:
    """A source- or Lean-check step: its CI name and every line of its `run` script except
    `set -e` and the computation of CI's base commit, which `BASE` replaces (`PLUMBING` in
    `scripts/test_full_check.py`)."""
    name: str
    commands: tuple[str, ...]
    cwd: str | None = None  # the step's `working-directory`
    env: dict[str, str] = field(default_factory=dict)  # the step's literal `env` values
    progress: bool = False  # stream the local cache audit's progress, retaining its full log


STEPS = (
    # The source-check job has no Lean installation, so the suite's Lean-gated tests skip there;
    # here Lean is installed and they run. It includes the manual checker's tests that check.sh
    # runs first.
    Step("Test Python tooling", ("python3 -B scripts/ci/run_python_tests.py",)),
    Step("Source hygiene", ("python3 -B scripts/check_hygiene.py --check-simp",)),
    Step("New-file line-count limit",
         ('python3 -B scripts/check_hygiene.py --added-only --base "$BASE" --max-lines 2000 --lines-only',)),
    Step("Bibliography cross-index", ("python3 -B scripts/check_bib_sources.py --check",)),
    Step("Forbid TimeM", ("python3 -B scripts/check_timem.py --report",)),
    Step("Encoding readability ratchet (changed modules)",
         ('python3 -B scripts/check_encoding_readability.py --base "$BASE"',)),
    Step("Root namespace ratchet (changed modules)",
         ('python3 -B scripts/check_root_namespaces.py --base "$BASE"',)),
    Step("Hardness assumptions locator ratchet",
         ('python3 -B scripts/check_hardness_assumptions.py --check-locator-ratchet --base "$BASE"',)),
    Step("Reduction witness gap ratchet",
         ('python3 -B scripts/check_reduction_witnesses.py --check-gap-ratchet --base "$BASE"',)),
    Step("Foundations layering ratchet",
         ('python3 -B scripts/check_foundations_layering.py --base "$BASE"',)),
    Step("Documentation pins", ("python3 -B scripts/check_docs.py --config-only",)),
    Step("Playground Lean declaration links",
         ("python3 -B -m unittest discover -s tools/playground -p 'test_*.py'",)),
    Step("Website tests that read the library",
         ("python3 -B scripts/ci/run_python_tests.py --start-dir tools/class_inclusions",
          "python3 -B scripts/ci/run_python_tests.py --start-dir tools/maps",
          "python3 -B scripts/ci/run_python_tests.py --start-dir tools/viz --pattern 'test_[!v]*.py'")),
    Step("Test Lake build handoff reuse",
         ("python3 -B -m unittest test_cache_handoff.HandoffTests"
          ".test_real_lake_reuses_module_and_native_outputs_without_setup_inputs",),
         cwd="scripts", env={"COMPLEXITYLIB_TEST_LAKE_HANDOFF": "1"}),
    Step("Test real Lake interrupt cleanup",
         ("python3 -B -m unittest "
          "scripts.test_check_cache_restores.RealLakeTests"
          ".test_parallel_real_lake_sigint_cleans_up_descendant_process_tree "
          "scripts.test_check_cache_restores.RealLakeTests"
          ".test_parallel_real_lake_sigterm_cleans_up_descendant_process_tree",)),
    Step("Test real Lake cache publication staging",
         ("python3 -B -m unittest scripts.test_cache_publish.RealLakePublicationTests",)),
    Step("lake build",
         ("lake build --wfail --iofail @cslib-frontier CslibFrontierResults CslibFrontierTests @/mk_all "
          "@/checkInitImports @/check_axioms @/frontier_lint @mathlib/lint-style",)),
    Step("lake lint", ("python3 -B scripts/run_linter.py",)),
    Step("Test post-build Python tooling",
         ("command -v lake",
          "command -v lean",
          "test -d .lake/packages",
          "TIDY_USAGE_NATIVE=1 python3 -B scripts/ci/run_python_tests.py --workers 4 --modules "
          "scripts/test_check_tidy_surface.py scripts/test_check_security_premises.py "
          "scripts/test_check_reduction_witnesses.py scripts/test_check_hardness_assumptions.py "
          "scripts/test_parallel_defs.py scripts/test_check_init_imports.py "
          "scripts/test_check_axioms.py scripts/test_barrel_gen.py scripts/test_run_linter.py "
          "scripts/test_frontier_lint.py scripts/test_lint_style.py scripts/test_lean_outputs.py "
          "scripts/test_tidy_usage.py scripts/test_check_sig_unchanged.py "
          "scripts/test_sig_fastlane.py")),
    Step("Test command-line tools",
         ("lake build --wfail --iofail @/cdcl @/lrat_check @/sql_eval @/pb_graph @/veripb_elab",
          'for tool in cdcl lrat_check sql_eval pb_graph veripb_elab; do test -f ".lake/build/bin/$tool"; done',
          "python3 -B -m unittest -v scripts/test_diff_test_sat.py scripts/test_diff_test_sql.py scripts/test_pb_cli.py")),
    Step("Post-build audits",
         ('python3 -B scripts/ci/run_post_build.py --base "$BASE" --no-build-check',)),
    Step("Test import generation with custom source directories",
         ("test -x .lake/build/bin/mk_all",
          "python3 -B -m unittest discover -s scripts -p 'test_mk_all.py'")),
    Step("lint-style", ("python3 -B scripts/lint_style.py --no-build",)),
)

# Run after `STEPS`; not CI steps, so `scripts/test_full_check.py` keeps their names apart from CI's.
LOCAL_STEPS = (
    # The local artifact cache restores outputs without their warnings, which `--wfail` and
    # `--iofail` then miss (#4523). CI's remote cache is published only from `main`.
    Step("Re-elaborate root-package files restored from the artifact cache",
         ("python3 -B scripts/check_cache_restores.py --progress",), progress=True),
)

# Run by scripts/check.sh before the cache bootstrap, in both full and quick modes.
PREFLIGHT = {
    "Operator manual links and excerpts": "python3 -B scripts/check_operator_manual.py",
}

CI_ONLY = {
    "Restore build outputs published by bump/next":
        "pin-changing main PRs/merge groups and the first main push on new pins only; CI cache. "
        "check.sh runs scripts/cache/ensure.sh",
    "Stop after an unconfirmed bump-cache shutdown":
        "pin-changing main PRs/merge groups and the first main push on new pins only; fails the "
        "job when the bump-cache download may still be running",
    "Stage bump/next cache publication":
        "manual runs on `bump/next` only; stages outputs for the bump bucket",
    "Hand off staged bump/next files to the bump publisher":
        "manual runs on `bump/next` only; hands the staged outputs to `publish-bump-cache`",
    "Dependency pins follow upstream cslib":
        "pull requests that change a pin only; asks GitHub about upstream cslib. Run "
        "`scripts/check_pin.py` to see it",
    "bump/next accepts only Lean repairs":
        "pull requests into `bump/next` only. Run `scripts/check_pin.py --bump-next-pr REF` to "
        "see it",
    "Documentation pins (bump/next)":
        "bump/next dispatches and repair PRs only; emits a warning when docbuild/guide lag on "
        "pending release-day tags while `Documentation pins` stays strict everywhere else",
    "Encoding readability report":
        "merge groups and main pushes only; reports and always succeeds",
    "Root namespace report":
        "merge groups and main pushes only; reports and always succeeds",
    "Repeated-proof-block notice (advisory)":
        "advisory; never fails the job. Run `scripts/proof_copies.py --base REF` to see it",
    "Long-proof notice (advisory)":
        "advisory; never fails the job. Run `scripts/proof_lengths.py --base REF` to see it",
    "Tactic adoption and hygiene notice (advisory)":
        "advisory; never fails the job. Run `scripts/frontier_lint.py tactics --base REF` to see it",
    "High-fan-in module impact (advisory)":
        "advisory; never fails the job. Run `scripts/check_hub_impact.py --base REF` to see it",
    "Semantic faithfulness notices (advisory)":
        "advisory; never fails the job. Run `scripts/check_semantic_advisory.py --base REF` to see it",
    "lake lint (affected modules)":
        "pull requests only (#5163); local full_check runs whole-library `lake lint` above",
    "lake build (merge group, fail fast)":
        "merge groups only; the `lake build` step with `--fail-fast`, so a failing group ends sooner",
    "Sample runner disk use": "hosted-runner disk telemetry",
    "Report runner disk use": "hosted-runner disk telemetry",
    "Attach .lake from the runner's cache volume":
        "CI cache on the `main` and merge-group runners' cache volume (#12122, #10370)",
    "Mark .lake on the cache volume complete":
        "CI cache on the `main` and merge-group runners' cache volume (#12122, #10370)",
    "Detach .lake from the cache volume":
        "CI cache on the `main` and merge-group runners' cache volume (#12122, #10370)",
    "Reclaim unused hosted-runner SDK space": "hosted-runner disk cleanup",
    "Restore .lake/build from the Actions cache":
        "CI cache; check.sh runs scripts/cache/ensure.sh",
    "Restore the earlier whole .lake snapshot":
        "CI cache, transition from the single `.lake` entry (#9913)",
    "Choose the restore order":
        "CI cache; sets the order of the snapshot and handoff restores (SPLIT_LAKE_RESTORE, #9913)",
    "Restore .lake/packages from the Actions cache":
        "CI cache; check.sh runs scripts/cache/ensure.sh",
    "Restore .lake/build after a build handoff miss":
        "CI cache, SPLIT_LAKE_RESTORE (#9913); check.sh runs scripts/cache/ensure.sh",
    "Save .lake/packages to the Actions cache": "main pushes only; CI cache",
    "Restore Mathlib cache with retries": "CI cache; check.sh runs scripts/cache/ensure.sh",
    "Restore nearest ancestor merge-group build outputs":
        "merge groups only; downloads an ancestor's merge-group artifact through the GitHub API",
    "Stop after an unconfirmed ancestor-handoff shutdown":
        "merge groups only; fails the job when the ancestor handoff step exits 125",
    "Restore PR base merge-group build outputs":
        "main-targeting PRs only; restores the merge-group artifact for the checked-out base parent",
    "Recover a cold PR from the main publication":
        "optional GitHub Actions publication on a hosted PR after the remote cache missed",
    "Fail fast on total PR cache miss":
        "same-repo hosted PRs only; stops before an unintended cold build when all caches miss",
    "Prepare SigSnapshot refactor fast-lane":
        "main-targeting PRs with a restored base merge-group handoff only; pre-build syntactic "
        "gate and base SigSnapshot capture (#17900)",
    "lake build (SigSnapshot fast-lane)":
        "main-targeting PRs eligible for the SigSnapshot refactor fast-lane only; rebuilds "
        "changed modules and CI helper executables before kernel certification",
    "Certify unchanged public signatures (SigSnapshot)":
        "main-targeting PRs eligible for the SigSnapshot refactor fast-lane only; certifies "
        "unchanged public signatures and axioms before skipping full lake build",
    "Post-build audits (SigSnapshot fast-lane)":
        "certified SigSnapshot fast-lane PRs only; runs `run_post_build.py --no-build-check` "
        "when unchanged downstream `.olean` traces were intentionally not re-stamped",
    "Restore build outputs from the remote cache":
        "CI cache; check.sh runs scripts/cache/ensure.sh",
    "Stop after an unconfirmed remote-cache shutdown":
        "CI cache; fails the job when the remote-cache restore step exits 125",
    "Restore validated merge-group build outputs":
        "main pushes only; downloads a merge-group artifact through the GitHub API",
    "Save .lake/build to the Actions cache": "main pushes only; CI cache",
    "Parallel-definition and duplicate-statement notices (advisory)":
        "advisory; never fails the job. Run `scripts/parallel_defs.py [--theorems]` to see it",
    "Upload early Lean advisory notices":
        "pull requests only; uploads the advisory parallel/duplicate summary before tail checks",
    "PR description names (advisory)":
        "advisory; reads the pull request event in `pr-notices`. Run `scripts/check_pr_names.py --pr N`",
    "Quality pass notice (advisory)":
        "advisory; reads the pull request event in `pr-notices`. Run `scripts/check_quality_pass.py --pr N`",
    "PR title":
        "pull requests only; reads the pull request title through the GitHub API in `pr-notices`",
    "Unused private and pure-lemma imports (advisory)":
        "advisory; never fails the job. Run `scripts/frontier_lint.py dead-code --pure-imports --base REF` to see it",
    "Stage merge-group build outputs":
        "merge groups only; build handoff to main and to later merge groups",
    "Upload merge-group build outputs":
        "merge groups only; build handoff to main and to later merge groups",
    "Stage cache publication": "main pushes only; cache publication",
    "Hand off staged files to the enabled publishers": "main pushes only; cache publication",
}


@dataclass(frozen=True)
class AdvisoryStep:
    """A local mirror of one CI advisory notice from `CI_ONLY` (never part of `STEPS`)."""
    name: str
    ci_step: str
    commands: tuple[str, ...]
    requires: str = "source"  # "source", "lean_build", "frontier_lint", or "pr_body"
    pr_commands: tuple[str, ...] = ()


ADVISORY_STEPS = (
    AdvisoryStep(
        "Repeated-proof-block notice",
        "Repeated-proof-block notice (advisory)",
        ('python3 -B scripts/proof_copies.py --base "$BASE"',),
    ),
    AdvisoryStep(
        "Long-proof notice",
        "Long-proof notice (advisory)",
        ('python3 -B scripts/proof_lengths.py --base "$BASE"',),
    ),
    AdvisoryStep(
        "High-fan-in module impact",
        "High-fan-in module impact (advisory)",
        ('python3 -B scripts/check_hub_impact.py --base "$BASE"',),
    ),
    AdvisoryStep(
        "Semantic faithfulness notices",
        "Semantic faithfulness notices (advisory)",
        ('python3 -B scripts/check_semantic_advisory.py --base "$BASE"',),
    ),
    AdvisoryStep(
        "Parallel-definition notice",
        "Parallel-definition and duplicate-statement notices (advisory)",
        ('python3 -B scripts/parallel_defs.py --base "$BASE" --no-build-check',),
        requires="lean_build",
    ),
    AdvisoryStep(
        "Duplicate-statement notice",
        "Parallel-definition and duplicate-statement notices (advisory)",
        ('python3 -B scripts/parallel_defs.py --theorems --base "$BASE" --no-build-check',),
        requires="lean_build",
    ),
    AdvisoryStep(
        "Tactic adoption and hygiene notice",
        "Tactic adoption and hygiene notice (advisory)",
        ('python3 -B scripts/frontier_lint.py tactics --base "$BASE"',),
        requires="frontier_lint",
    ),
    AdvisoryStep(
        "Unused private and pure-lemma imports",
        "Unused private and pure-lemma imports (advisory)",
        ('python3 -B scripts/frontier_lint.py dead-code --pure-imports --base "$BASE"',),
        requires="frontier_lint",
    ),
    AdvisoryStep(
        "PR description names",
        "PR description names (advisory)",
        ('python3 -B scripts/check_pr_names.py --file "$PR_BODY" --base "$BASE"',),
        requires="pr_body",
        pr_commands=('python3 -B scripts/check_pr_names.py --pr "$PR_NUMBER" --base "$BASE"',),
    ),
    AdvisoryStep(
        "Quality pass notice",
        "Quality pass notice (advisory)",
        ('python3 -B scripts/check_quality_pass.py --file "$PR_BODY" --base "$BASE"',),
        requires="pr_body",
        pr_commands=('python3 -B scripts/check_quality_pass.py --pr "$PR_NUMBER" --base "$BASE"',),
    ),
)


def _resolve_merge_base(root: Path, base: str) -> str:
    """Resolve the merge base of `HEAD` and `base`, falling back to `base` when unavailable
    (for example, in shallow clones or non-git test fixtures)."""
    result = subprocess.run(
        ["git", "merge-base", "HEAD", base],
        cwd=root, capture_output=True, text=True,
    )
    merged = result.stdout.strip()
    return merged if result.returncode == 0 and merged else base


def _has_fresh_frontier_lint(root: Path) -> bool:
    """Return True when `.lake/build/bin/frontier_lint` exists, is executable, and is not older
    than `scripts/FrontierLint.lean`, matching `scripts/frontier_lint.py:resolve_binary`."""
    binary = root / ".lake/build/bin/frontier_lint"
    if not (binary.is_file() and os.access(binary, os.X_OK)):
        return False
    source = root / "scripts/FrontierLint.lean"
    return not source.is_file() or binary.stat().st_mtime_ns >= source.stat().st_mtime_ns


def _changed_outputs_skip_reason(
    root: Path, base: str, roots: tuple[str, ...], *, need_ilean: bool
) -> str | None:
    """Return a skip reason if any changed `.lean` file under `roots` lacks fresh build outputs."""
    result = subprocess.run(
        ["git", "diff", "--name-only", "--no-renames", "--diff-filter=d", base, "--", *roots],
        cwd=root, capture_output=True, text=True,
    )
    if result.returncode != 0:
        return f"cannot list changed Lean files against {base!r} to verify output freshness"
    lib_dir = root / ".lake/build/lib/lean"
    stale: list[str] = []
    for rel_str in result.stdout.splitlines():
        if not rel_str.endswith(".lean"):
            continue
        rel = Path(rel_str)
        src = root / rel
        if not src.is_file():
            continue
        src_mtime = src.stat().st_mtime_ns
        olean = lib_dir / rel.with_suffix(".olean")
        required = [olean]
        server = Path(f"{olean}.server")
        private = Path(f"{olean}.private")
        if os.path.lexists(server) or os.path.lexists(private):
            required.extend((server, private))
        if need_ilean:
            required.append(lib_dir / rel.with_suffix(".ilean"))
        if any(not path.is_file() or path.stat().st_mtime_ns < src_mtime for path in required):
            stale.append(rel_str)
    if stale:
        return (f"missing or stale build outputs for {len(stale)} changed module(s), "
                f"e.g. {stale[0]}; rebuild changed modules first")
    return None


def _advisory_skip_reason(
    step: AdvisoryStep,
    root: Path,
    base: str,
    *,
    pr_body: Path | None,
    pr_number: int | None,
    fresh_build: bool,
) -> str | None:
    if step.requires == "source":
        return None
    if step.requires == "lean_build":
        if not (root / ".lake/packages").is_dir() or not (root / ".lake/build/lib/lean").is_dir():
            return "no .lake/packages or .lake/build/lib/lean; build changed modules first"
        if fresh_build:
            return None
        return _changed_outputs_skip_reason(root, base, ("CslibFrontier",), need_ilean=False)
    if step.requires == "frontier_lint":
        if not (root / ".lake/build/lib/lean").is_dir():
            return "no .lake/build/lib/lean; build changed modules first"
        if not _has_fresh_frontier_lint(root):
            return "no current .lake/build/bin/frontier_lint; run `lake build @/frontier_lint`"
        if fresh_build:
            return None
        return _changed_outputs_skip_reason(
            root, base, ("CslibFrontier", "CslibFrontierTests"), need_ilean=True
        )
    if step.requires == "pr_body":
        if pr_body is None and pr_number is None:
            return "pass --pr-body FILE or --pr N"
        return None
    raise ValueError(f"unknown advisory requirement: {step.requires!r}")


def run_advisories(
    steps: tuple[AdvisoryStep, ...],
    base: str,
    root: Path = ROOT,
    out: TextIO = sys.stdout,
    *,
    pr_body: Path | None = None,
    pr_number: int | None = None,
    fresh_build: bool = False,
) -> int:
    """Run CI's advisory notice scripts locally, surfacing stdout without triggering a build."""
    if pr_body is not None and pr_number is not None:
        raise ValueError("pass at most one of pr_body and pr_number")
    if pr_number is not None:
        for step in steps:
            if step.requires == "pr_body" and not step.pr_commands:
                raise ValueError(f"advisory step {step.name!r} has no pr_commands for --pr mode")
    # Resolve the merge base once so scripts like `check_pr_names.py` (which treats an explicit
    # `--base` as a literal commit rather than computing `git merge-base`) match `--base`'s contract.
    resolved_base = _resolve_merge_base(root, base)
    log_dir = Path(tempfile.mkdtemp(prefix="cslib-frontier-advisory."))
    passed = skipped = failed = 0
    for number, step in enumerate(steps, 1):
        reason = _advisory_skip_reason(
            step, root, resolved_base,
            pr_body=pr_body, pr_number=pr_number, fresh_build=fresh_build,
        )
        if reason is not None:
            skipped += 1
            out.write(f"skip  {step.name} ({reason})\n")
            out.flush()
            continue
        commands = step.commands
        extra_env: dict[str, str] = {"BASE": resolved_base}
        if step.requires == "pr_body":
            if pr_body is not None:
                extra_env["PR_BODY"] = str(pr_body)
            else:
                assert pr_number is not None
                commands = step.pr_commands
                extra_env["PR_NUMBER"] = str(pr_number)
        log = log_dir / f"{number}.log"
        with log.open("wb") as stream:
            result = run_logged(
                ["bash", "-e", "-c", "\n".join(commands)],
                cwd=root,
                env={**os.environ, **extra_env},
                log=stream,
            )
        text = log.read_text(errors="replace")
        if result.returncode:
            failed += 1
            out.write(f"FAIL  {step.name}\n")
            if text:
                out.write(text if text.endswith("\n") else text + "\n")
        else:
            passed += 1
            out.write(f"ok    {step.name}\n")
            if text.strip():
                out.write(text if text.endswith("\n") else text + "\n")
        out.flush()
    out.write(f"Advisory summary: {passed} ok, {skipped} skipped, {failed} failed\n")
    if failed:
        out.write(f"Full logs: {log_dir}\n")
        return 1
    shutil.rmtree(log_dir)
    return 0


def _positive_int(value: str) -> int:
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("PR number must be positive")
    return number


def run_steps(steps: tuple[Step, ...], base: str, root: Path = ROOT,
              out: TextIO = sys.stdout) -> int:
    """Run every step, as GitHub runs a `run` script (`bash -e`), with `BASE` set; report each."""
    log_dir = Path(tempfile.mkdtemp(prefix="cslib-frontier-check."))
    status = 0
    build_failed = False
    for number, step in enumerate(steps, 1):
        if step.name == "Post-build audits" and build_failed:
            out.write(f"skip  {step.name} (preceding lake build failed)\n")
            out.flush()
            continue
        log = log_dir / f"{number}.log"
        env = {**os.environ, **step.env, "BASE": base}
        if step.name == "Post-build audits":
            # Even inside a push or merge-group job, full_check runs every local PR gate.
            env["GITHUB_EVENT_NAME"] = "local"
        with log.open("wb") as stream:
            result = run_logged(
                ["bash", "-e", "-c", "\n".join(step.commands)],
                cwd=root / step.cwd if step.cwd else root,
                env=env,
                log=stream, progress=out if step.progress else None)
        if result.returncode:
            status = 1
            if step.name == "lake build":
                build_failed = True
            out.write(f"FAIL  {step.name}\n" + log.read_text(errors="replace"))
        else:
            out.write(f"ok    {step.name}\n")
        out.flush()
    if status:
        out.write(f"Full logs: {log_dir}\n")
    else:
        shutil.rmtree(log_dir)
    return status


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/main",
                        help="comparison ref; changes are taken from its merge base with HEAD")
    parser.add_argument("--skip-map-count-check", action="store_true",
                        help="skip the Linux vm.max_map_count preflight for whole-library imports")
    advisory_mode = parser.add_mutually_exclusive_group()
    advisory_mode.add_argument(
        "--advisories", action="store_true",
        help="also run CI's advisory notice checks after the required steps")
    advisory_mode.add_argument(
        "--advisory-only", action="store_true",
        help="run only CI's advisory notice checks (without building or running required steps)")
    pr_source = parser.add_mutually_exclusive_group()
    pr_source.add_argument(
        "--pr-body", type=Path, default=None, metavar="FILE",
        help="Markdown PR description file for PR-name and quality-pass advisory checks")
    pr_source.add_argument(
        "--pr", type=_positive_int, default=None, metavar="N",
        help="GitHub PR number for PR-name and quality-pass advisory checks")
    args = parser.parse_args(argv)
    if (args.pr_body is not None or args.pr is not None) and not (
        args.advisories or args.advisory_only
    ):
        parser.error("--pr-body and --pr require --advisories or --advisory-only")
    pr_body: Path | None = None
    if args.pr_body is not None:
        pr_body = args.pr_body.resolve()
        if not pr_body.is_file():
            parser.error(f"--pr-body file does not exist: {args.pr_body}")
    if args.advisory_only:
        return run_advisories(ADVISORY_STEPS, args.base, pr_body=pr_body, pr_number=args.pr)
    if not args.skip_map_count_check and check_vm_map_count.preflight(ROOT, sys.stdout) != 0:
        return 1
    status = run_steps(STEPS + LOCAL_STEPS, args.base)
    if args.advisories:
        advisory_status = run_advisories(
            ADVISORY_STEPS, args.base, pr_body=pr_body, pr_number=args.pr,
            fresh_build=(status == 0),
        )
        return 1 if (status or advisory_status) else 0
    return status


if __name__ == "__main__":
    sys.exit(main())
