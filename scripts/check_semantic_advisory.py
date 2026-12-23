#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Deterministic, pure-Python semantic faithfulness advisory checks for Lean sources.

Usage:
  python3 -B scripts/check_semantic_advisory.py [--base REF] [--github] [--summary-file PATH]
  python3 -B scripts/check_semantic_advisory.py --all [--stats] [--json] [--strict]

Runs strictly without Lean compilation, reusing `scripts/lean_source.py`,
`scripts/github_actions.py`, `scripts/proof_lengths.py`,
`scripts/results_registry.py`, and `scripts/check_changed_files.py`.
Exits 0 by default (advisory only); pass `--strict` to exit 1 when findings are present.

Rules:
1. `frozen-domain-ppt`: public `theorem`/`lemma`/`def` in `CslibFrontier/` applying `IsPPTOn`
   or `IsOraclePPTOn` with `encUnit` or `Unit` as the input encoding/domain (where polynomial
   time collapses to constant time `d = 0`).
2. `post-adversary-exists`: public `theorem`/`lemma` signature (strictly before `:=`/`where`)
   in `CslibFrontier/Crypto/` or `CslibFrontier/Computability/Complexity/` quantifying an
   adversary/distinguisher followed by an existential (`∃` or `Exists`) inside the statement.
3. `unguarded-counter-wrap`: newly added code in `CslibFrontier/Crypto/Protocols/` or
   `CslibFrontier/Crypto/Primitives/` using `% 2^32`, `% 2 ^ 32`, `% 4294967296`, or `UInt32`
   counter increments without a nearby explicit `< 2^32`/`P_MAX`/`A_MAX`/`dkLen ≤ ...` guard, or
   `listXor`/`zipWith (· ^^^ ·)` inside RFC-citing protocol files.
4. `unused-valid-predicate`: newly added `def`/`abbrev`/`structure`/`inductive` named
   `Valid*`, `IsValid*`, `*Valid`, `WellFormed*`, `*WellFormed`, or `*WF` (excluding `*OWF`) in
   a changed non-test library file with 0 other occurrences across library files.
5. `unread-structure-field`: newly added `structure` field in a changed non-test library file
   never referenced outside that structure definition across library files
   (skipping 1-char field names and `where`/`extends`/`deriving`).
6. `unguarded-junk-op-in-prop`: newly added public `theorem`/`lemma` statement or
   `def ... : Prop` signature (strictly before `:=`/`where`, never in proof bodies) containing
   `sInf`, `iInf`, `tsum`, `∑'`, `ENNReal.ofReal`, Bochner `∫`, `.toNat`, or `Real.log`
   without an obvious guard token on the same statement.
7. `toy-nonvacuity-witness`: newly added theorem/example in `CslibFrontier/` or
   `CslibFrontierTests/` whose name (or preceding doc/comment for `example`) suggests
   non-vacuity and whose body instantiates `Fin 0`, `Empty`, `PEmpty`, `Unit.unit`, or
   0-length trivial values only.
8. `unexposed-security-game`: newly added public `def` (not `abbrev`, no `@[expose]`, not
   inside an `@[expose]` section) in a `module`-headed `CslibFrontier/Crypto/` file whose
   name ends with `Game`, `Experiment`, `Advantage`, `Scheme`, or `Protocol`.
9. `register-result-overclaim`: newly added/modified `register_result` block in
   `CslibFrontierResults/` combining `review := .agentReviewed` / `.externalAgentReviewed` /
   `.humanReviewed` with placeholder/gap text (`TODO`, `TBD`, `sorry`, `partial`, `axiom`).
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, dataclass
import json
import multiprocessing
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from check_changed_files import (  # noqa: E402
    _consume_attr_block,
    _parse_git_hunks,
    changed_lean_files,
    comparison_base,
    has_module_header,
)
from github_actions import escape_github  # noqa: E402
from lean_source import (  # noqa: E402
    ID_FIRST,
    ID_REST,
    NAME,
    command_starts,
    comment_spans,
    masks,
    split_scope_name,
)
from proof_lengths import signature_end  # noqa: E402
from results_registry import (  # noqa: E402
    _MASKED_REGISTER_CMD_RE,
    _extract_register_slug,
    _mask_strings_from_masks,
)

TITLE = "Semantic faithfulness notices"
DEFAULT_NOTICE_LIMIT = 20
DEFAULT_WORKERS = min(os.cpu_count() or 4, 16)
PARALLEL_THRESHOLD = 64

ALL_RULES: tuple[str, ...] = (
    "frozen-domain-ppt",
    "post-adversary-exists",
    "unguarded-counter-wrap",
    "unused-valid-predicate",
    "unread-structure-field",
    "unguarded-junk-op-in-prop",
    "toy-nonvacuity-witness",
    "unexposed-security-game",
    "register-result-overclaim",
)

RULE_SUMMARIES: dict[str, str] = {
    "frozen-domain-ppt": "IsPPTOn/IsOraclePPTOn applied to Unit/encUnit input domain",
    "post-adversary-exists": "Existential after adversary/distinguisher quantification",
    "unguarded-counter-wrap": "Unguarded 32-bit counter wrap or raw list XOR in RFC protocol",
    "unused-valid-predicate": "Validity/well-formedness predicate with 0 other references",
    "unread-structure-field": "Structure field never referenced outside its definition",
    "unguarded-junk-op-in-prop": "Totalized/junk-value operator in Prop signature without guard",
    "toy-nonvacuity-witness": "Non-vacuity witness instantiating only trivial/0-length values",
    "unexposed-security-game": "Public Crypto game/scheme/protocol def missing @[expose]",
    "register-result-overclaim": "Reviewed register_result with placeholder/gap text",
}


@dataclass(frozen=True)
class Finding:
    """One semantic faithfulness advisory finding."""

    rule: str
    path: str
    line: int
    symbol: str
    message: str
    snippet: str = ""

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


@dataclass(frozen=True)
class DeclInfo:
    """Parsed top-level Lean declaration metadata."""

    kind: str
    name: str
    full_name: str
    cmd_start: int
    cmd_end: int
    decl_offset: int
    decl_line: int
    end_line: int
    sig_start: int
    sig_end: int
    sig_end_line: int
    body_start: int | None
    is_public: bool
    is_exposed: bool
    mods: frozenset[str]


@dataclass(frozen=True)
class ValidPredCandidate:
    """Candidate for `unused-valid-predicate` needing cross-file lookup."""

    path: str
    line: int
    name: str
    base_name: str
    snippet: str


@dataclass(frozen=True)
class StructFieldCandidate:
    """Candidate for `unread-structure-field` needing cross-file lookup."""

    path: str
    line: int
    struct_name: str
    field_name: str
    snippet: str


# --- Offset and line helpers --------------------------------------------------------------------

def _newline_offsets(text: str) -> list[int]:
    offsets: list[int] = []
    pos = text.find("\n")
    while pos != -1:
        offsets.append(pos)
        pos = text.find("\n", pos + 1)
    return offsets


def _line_of(newlines: list[int], offset: int) -> int:
    return bisect.bisect_left(newlines, offset) + 1


def _collapse_ws(text: str) -> str:
    """Collapse all ASCII/Unicode whitespace (including newlines) into single spaces."""
    return " ".join(text.split())


def _truncate_text(text: str, max_len: int = 120) -> str:
    """Collapse whitespace and cap text length so messages/notices stay bounded."""
    s = _collapse_ws(text)
    if len(s) > max_len:
        return s[: max_len - 3] + "..."
    return s


def _line_snippet(lines: list[str], line_no: int, max_len: int = 120) -> str:
    if 1 <= line_no <= len(lines):
        return _truncate_text(lines[line_no - 1], max_len=max_len)
    return ""


_OPEN_TO_CLOSE: dict[str, str] = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
_CLOSE_BRACKETS = frozenset(_OPEN_TO_CLOSE.values())


def _build_bracket_map(text: str) -> dict[int, int]:
    """Return bidirectional open<->close index map for matched brackets in O(n) time."""
    bmap: dict[int, int] = {}
    stack: list[tuple[int, str]] = []
    for idx, ch in enumerate(text):
        close = _OPEN_TO_CLOSE.get(ch)
        if close is not None:
            stack.append((idx, close))
        elif ch in _CLOSE_BRACKETS:
            # Pop matching entry (or unwind mismatched intermediates safely without O(n^2)).
            while stack and stack[-1][1] != ch:
                stack.pop()
            if stack:
                open_idx, _ = stack.pop()
                bmap[open_idx] = idx
                bmap[idx] = open_idx
    return bmap


def _mp_context() -> multiprocessing.context.BaseContext | None:
    """Prefer `fork` on POSIX where available to avoid re-importing modules across workers."""
    if "fork" in multiprocessing.get_all_start_methods():
        return multiprocessing.get_context("fork")
    return None


def _lines_touched(added_lines: set[int] | None, start_line: int, end_line: int) -> bool:
    if added_lines is None:
        return True
    return not added_lines.isdisjoint(range(start_line, end_line + 1))


# --- Top-level declaration parser ---------------------------------------------------------------

_IDENT_RE = re.compile(rf"[{ID_FIRST}][{ID_REST}]*")
_IDENT_BOUNDARY_RE = re.compile(rf"(?<![{ID_REST}])[{ID_FIRST}][{ID_REST}]*(?![{ID_REST}])")
_SCOPE_NAME = r"(?:[^ \t«\n]|«[^»\n]*»)+"
_SECTION_CMD = re.compile(rf"^section(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_NAMESPACE_CMD = re.compile(rf"^namespace(?![\w'!?])[ \t]+({_SCOPE_NAME})")
_MUTUAL_CMD = re.compile(r"^mutual(?![\w'!?])")
_END_CMD = re.compile(rf"^end(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_DECL_KIND_RE = re.compile(
    r"^(theorem|lemma|def|abbrev|structure|class|inductive|coinductive|example|instance|"
    r"opaque|axiom|irreducible_def)\b"
)
_ATTR_CMD_PREFIX_RE = re.compile(r"attribute(?![\w'!?])\s+\[")


_PREFIX_HEAD_RE = re.compile(
    r"(?:open(?:[ \t]+scoped)?|set_option|unset_option|attribute|universe|variable|"
    r"include|omit|#[A-Za-z_]\w*)(?![\w'!?])"
)
_PREFIX_SCAN_RE = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])"
    r"|(?<![\w'!?«.`])(?P<in>in)(?![\w'!?»])"
    r"|(?<![\w'!?«.`])(?P<stop>theorem|lemma|def|abbrev|structure|class|"
    r"inductive|coinductive|example|instance|opaque|axiom|namespace|section|"
    r"end|mutual|irreducible_def)(?![\w'!?»])"
)
_MOD_LOOP_RE = re.compile(
    r"(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped(?:\s*\[[^\]]*\])?|local|meta)(?![\w'!?])\s+"
)
_DECL_FALLBACK_RE = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])|(?P<assign>:=)"
    r"|(?<![\w'.!?])(?P<where>where)(?![\w'!?])"
)


def _token_extents(text: str) -> tuple[dict[str, int], dict[str, int]]:
    """Return `(first_start, last_start)` maps for every identifier token in `text` in O(n)."""
    first_pos: dict[str, int] = {}
    last_pos: dict[str, int] = {}
    for m in _IDENT_BOUNDARY_RE.finditer(text):
        tok = m.group(0)
        s = m.start()
        if tok not in first_pos:
            first_pos[tok] = s
        last_pos[tok] = s
    return first_pos, last_pos


def _strip_cmd_prefix_multiline(cmd: str) -> tuple[set[str], str, int, bool]:
    """Strip leading `@[...]` blocks, `open/set_option/... in` prefixes, and modifiers from `cmd`.

    Returns `(mods, rest, offset_in_cmd, saw_expose)` in linear time.
    """
    n = len(cmd)
    pos = 0
    saw_expose = False
    while pos < n:
        while pos < n and cmd[pos].isspace():
            pos += 1
        if cmd.startswith("@[", pos):
            new_pos, depth, exp = _consume_attr_block(cmd, pos + 2, 1)
            saw_expose = saw_expose or exp
            if depth > 0:
                return set(), "", n, saw_expose
            pos = new_pos
            continue
        # Handle same-line or multiline `open`/`set_option`/`attribute`/`universe`/`variable`/
        # `include`/`omit`/`#...` prefix terminated by top-level `in`.
        if _PREFIX_HEAD_RE.match(cmd, pos):
            depth = 0
            in_end: int | None = None
            for tok in _PREFIX_SCAN_RE.finditer(cmd, pos):
                grp = tok.lastgroup
                if grp == "open":
                    depth += 1
                elif grp == "close":
                    depth = max(0, depth - 1)
                elif depth:
                    continue
                elif grp == "in":
                    in_end = tok.end()
                    break
                elif grp == "stop":
                    break
            if in_end is not None:
                pos = in_end
                continue
        break

    while pos < n and cmd[pos].isspace():
        pos += 1
    mods: set[str] = set()
    while m := _MOD_LOOP_RE.match(cmd, pos):
        tok = m.group(0).split()[0]
        if tok.startswith("scoped"):
            tok = "scoped"
        mods.add(tok)
        pos = m.end()
    return mods, cmd[pos:], pos, saw_expose


def _attr_block_has_global_expose(attr_body: str) -> bool:
    """Whether a bracketed attribute list contains an unscoped, non-negated `expose` item."""
    # Split on top-level commas only so nested arguments inside other attributes do not confuse us.
    depth = 0
    start = 0
    for i, ch in enumerate(attr_body):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            if attr_body[start:i].strip() == "expose":
                return True
            start = i + 1
    return attr_body[start:].strip() == "expose"


def _collect_attribute_expose_targets(syntax: str, starts: list[int]) -> set[str]:
    """Collect qualified declaration names exposed via standalone unscoped `attribute [expose] ...`."""
    exposed: set[str] = set()
    if "expose" not in syntax or "attribute" not in syntax:
        return exposed
    ends = starts[1:] + [len(syntax)]
    ns_stack: list[str] = []
    for start, end in zip(starts, ends):
        cmd = syntax[start:end]
        pos = 0
        n = len(cmd)
        while pos < n and cmd[pos].isspace():
            pos += 1
        if pos >= n:
            continue
        # Track namespace/section/mutual/end so `attribute [expose] foo` inside `namespace A`
        # resolves to `A.foo` rather than exposing `B.foo`.
        _, rest, _, _ = _strip_cmd_prefix_multiline(cmd)
        if m := _SECTION_CMD.match(rest):
            parts = split_scope_name(m.group(1)) if m.group(1) else [""]
            for _ in parts:
                ns_stack.append("")
            continue
        if m := _NAMESPACE_CMD.match(rest):
            for part in split_scope_name(m.group(1)):
                ns_stack.append(part)
            continue
        if _MUTUAL_CMD.match(rest):
            ns_stack.append("")
            continue
        if m := _END_CMD.match(rest):
            count = len(split_scope_name(m.group(1))) if m.group(1) else 1
            for _ in range(count):
                if ns_stack:
                    ns_stack.pop()
            continue

        m_attr = _ATTR_CMD_PREFIX_RE.match(cmd, pos)
        if not m_attr:
            continue
        end_pos, depth, _ = _consume_attr_block(cmd, m_attr.end(), 1)
        if depth > 0:
            continue
        attr_body = cmd[m_attr.end() : end_pos - 1]
        if not _attr_block_has_global_expose(attr_body):
            continue
        tail = cmd[end_pos:]
        tokens = NAME.findall(tail)
        # Skip command-scoped `attribute [expose] foo in <cmd>`.
        if "in" in tokens:
            continue
        ns_prefix = "".join(p + "." for p in ns_stack if p)
        for tok in tokens:
            if tok.startswith("_root_."):
                exposed.add(tok[len("_root_."):])
            else:
                exposed.add(ns_prefix + tok)
                if "." in tok:
                    exposed.add(tok)
    return exposed


def _find_decl_signature_end(sub_syn: str, kind: str) -> tuple[int, int | None]:
    """Return `(sig_end, body_start)` offsets relative to `sub_syn`."""
    if kind in ("theorem", "lemma", "example", "def", "abbrev", "irreducible_def"):
        try:
            stop, body_off = signature_end(sub_syn)
            return stop, body_off
        except ValueError:
            pass
    # Fallback for `structure`/`inductive`/etc. or unusual defs: scan to depth-0 `:=` or `where`.
    depth = 0
    for m in _DECL_FALLBACK_RE.finditer(sub_syn):
        grp = m.lastgroup
        if grp == "open":
            depth += 1
        elif grp == "close":
            depth = max(0, depth - 1)
        elif depth == 0:
            return m.start(), m.end()
    return len(sub_syn), None


def _parse_declarations(
    code: str,
    syntax: str,
    newlines: list[int],
    has_mod: bool,
) -> list[DeclInfo]:
    """Parse top-level Lean declarations with visibility, `@[expose]`, and signature spans."""
    starts = command_starts(syntax)
    if not starts:
        return []
    ends = starts[1:] + [len(syntax)]
    attr_exposed = _collect_attribute_expose_targets(syntax, starts)

    # Scope stack entries: (is_public_section, is_expose_section, namespace_part)
    scope_stack: list[tuple[bool, bool, str]] = []
    pub_depth = 0
    exp_depth = 0
    decls: list[DeclInfo] = []

    for start, end in zip(starts, ends):
        cmd = syntax[start:end]
        mods, rest, rel_off, saw_expose = _strip_cmd_prefix_multiline(cmd)
        if not rest:
            continue

        if m := _SECTION_CMD.match(rest):
            is_pub = "public" in mods
            parts = split_scope_name(m.group(1)) if m.group(1) else [""]
            for idx, _ in enumerate(parts):
                p_flag = is_pub and idx == 0
                e_flag = saw_expose and idx == 0
                scope_stack.append((p_flag, e_flag, ""))
                pub_depth += int(p_flag)
                exp_depth += int(e_flag)
            continue
        if m := _NAMESPACE_CMD.match(rest):
            for part in split_scope_name(m.group(1)):
                scope_stack.append((False, False, part))
            continue
        if _MUTUAL_CMD.match(rest):
            scope_stack.append((False, False, ""))
            continue
        if m := _END_CMD.match(rest):
            count = len(split_scope_name(m.group(1))) if m.group(1) else 1
            for _ in range(count):
                if scope_stack:
                    p_flag, e_flag, _ = scope_stack.pop()
                    pub_depth -= int(p_flag)
                    exp_depth -= int(e_flag)
            continue

        m_kind = _DECL_KIND_RE.match(rest)
        if not m_kind:
            continue
        kind = m_kind.group(1)
        pos_after_kw = m_kind.end()
        while pos_after_kw < len(rest) and rest[pos_after_kw].isspace():
            pos_after_kw += 1
        if kind == "example":
            name = ""
        else:
            m_name = NAME.match(rest, pos_after_kw)
            name = m_name.group(0) if m_name else ""

        ns_prefix = "".join(part + "." for _, _, part in scope_stack if part)
        if name.startswith("_root_."):
            full_name = name[len("_root_."):]
        elif name:
            full_name = ns_prefix + name
        else:
            full_name = ""

        is_private = "private" in mods
        is_public = (not is_private) and ((not has_mod) or ("public" in mods) or pub_depth > 0)
        is_exposed = (
            saw_expose
            or exp_depth > 0
            or (bool(full_name) and full_name in attr_exposed)
        )

        decl_offset = start + rel_off
        decl_line = _line_of(newlines, decl_offset)
        cmd_code_rstrip = code[start:end].rstrip()
        end_offset = start + max(rel_off, len(cmd_code_rstrip) - 1) if cmd_code_rstrip else decl_offset
        end_line = _line_of(newlines, end_offset)

        sig_rel_end, body_rel_start = _find_decl_signature_end(rest, kind)
        sig_start = decl_offset
        sig_end = decl_offset + sig_rel_end
        sig_end_line = _line_of(newlines, max(sig_start, sig_end - 1))
        body_start = None if body_rel_start is None else decl_offset + body_rel_start

        decls.append(
            DeclInfo(
                kind=kind,
                name=name,
                full_name=full_name,
                cmd_start=start,
                cmd_end=end,
                decl_offset=decl_offset,
                decl_line=decl_line,
                end_line=end_line,
                sig_start=sig_start,
                sig_end=sig_end,
                sig_end_line=sig_end_line,
                body_start=body_start,
                is_public=is_public,
                is_exposed=is_exposed,
                mods=frozenset(mods),
            )
        )
    return decls


# --- Rule 1: frozen-domain-ppt ------------------------------------------------------------------

# Matches `IsPPTOn` and `IsOraclePPTOn` in strictly linear time; dotted prefixes and optional `@`
# are inspected backward from each hit. (`IsPPT` / `IsOraclePPT` fix the input encoding to
# `encProd encUnary encBits` and take `output` as their first explicit argument, so they are
# excluded here.)
_PPT_HEAD_RE = re.compile(r"(?<![\w'!?])(?P<head>Is(?:Oracle)?PPTOn)(?![\w'!?])(?!\.(?!\{))")
_FROZEN_INPUT_ATOM_RE = re.compile(
    r"^(?:(?:[\w']+\.)*encUnit|Unit|PUnit|\(\s*\)|"
    r"\(\s*(?:(?:[\w']+\.)*encUnit|Unit|PUnit)\s*\)|"
    r"\(\s*(?:[\w']+\.)*(?:encFinEnum|encSubsingleton)\s+(?:Unit|PUnit)\s*\))$"
)
_NAMED_PARAM_RE = re.compile(r"^[A-Za-z_α-ω][\w']*$")
_AT_FORMAL_PARAMS: dict[str, tuple[str, ...]] = {
    "IsPPTOn": ("α", "β", "input", "output", "program"),
    "IsOraclePPTOn": ("Operation", "α", "β", "inst", "input", "output", "program"),
}


def _ppt_has_at_prefix(text: str, head_start: int) -> bool:
    """Scan backward from `head_start` over optional dotted namespace prefix to detect `@`."""
    pos = head_start
    while pos > 0 and text[pos - 1] == ".":
        j = pos - 1
        while j > 0 and (text[j - 1].isalnum() or text[j - 1] in "_'"):
            j -= 1
        if j == pos - 1:
            break
        pos = j
    return pos > 0 and text[pos - 1] == "@"


def _parse_named_arg(arg: str) -> tuple[str, str] | None:
    """Parse `(param := val)` in O(n) without regex backtracking on unclosed groups."""
    if len(arg) < 6 or arg[0] != "(" or arg[-1] != ")":
        return None
    inner = arg[1:-1]
    assign = inner.find(":=")
    if assign < 0:
        return None
    param = inner[:assign].strip()
    if not _NAMED_PARAM_RE.match(param):
        return None
    val = inner[assign + 2 :].strip()
    if not val:
        return None
    return param, val


def _extract_app_args(
    text: str,
    start: int,
    max_args: int = 5,
    bracket_map: dict[int, int] | None = None,
) -> list[str]:
    """Extract up to `max_args` whitespace-separated Lean application arguments in O(n)."""
    n = len(text)
    pos = start
    # Skip optional universe-level instantiation `.{u, v}` attached directly to the head.
    if text.startswith(".{", pos):
        close_idx = bracket_map.get(pos + 1) if bracket_map is not None else None
        if close_idx is not None:
            pos = close_idx + 1
        else:
            depth = 1
            j = pos + 2
            while j < n and depth > 0:
                depth += (text[j] == "{") - (text[j] == "}")
                j += 1
            pos = j
    args: list[str] = []
    stops = frozenset({",", ";", "→", "↔", "∧", "∨", "=", "≤", "<", "≥", ">", ":=", "|", "⊢"})
    while pos < n and len(args) < max_args:
        while pos < n and text[pos].isspace():
            pos += 1
        if pos >= n:
            break
        ch = text[pos]
        if ch in ")]}⟩⦄,;|":
            break
        if ch in _OPEN_TO_CLOSE:
            if bracket_map is not None:
                close_idx = bracket_map.get(pos)
                if close_idx is None:
                    # Unclosed bracket: stop immediately so nested unclosed prefixes stay O(n).
                    break
                j = close_idx + 1
            else:
                close_ch = _OPEN_TO_CLOSE[ch]
                depth = 1
                j = pos + 1
                while j < n and depth > 0:
                    if text[j] == ch:
                        depth += 1
                    elif text[j] == close_ch:
                        depth -= 1
                    j += 1
                if depth > 0:
                    break
            args.append(text[pos:j].strip())
            pos = j
            continue
        if text.startswith(":=", pos) or ch in stops:
            break
        j = pos
        while j < n and not text[j].isspace() and text[j] not in "([{⟨⦃)]}⟩⦄,;|":
            j += 1
        tok = text[pos:j]
        if tok in ("by", "where", "in", "fun", "do", "let", "have", "match", "with") or tok in stops:
            break
        args.append(tok)
        pos = j
    return args


def _is_frozen_domain_ppt_app(
    syntax: str,
    match: re.Match[str],
    bracket_map: dict[int, int],
) -> str | None:
    """Return offending input token if `match` applies `IsPPTOn`/`IsOraclePPTOn` to Unit/encUnit."""
    head = match.group("head")
    is_at = _ppt_has_at_prefix(syntax, match.start())
    args = _extract_app_args(syntax, match.end(), max_args=8, bracket_map=bracket_map)
    if not args:
        return None

    positional: list[str] = []
    named_seen: set[str] = set()
    for arg in args:
        if arg.startswith("⦃"):
            continue
        parsed = _parse_named_arg(arg)
        if parsed is not None:
            param, raw_val = parsed
            val = _collapse_ws(raw_val)
            named_seen.add(param)
            if param in ("input", "α") and _FROZEN_INPUT_ATOM_RE.match(val):
                return f"({param} := {val})"
            continue
        positional.append(_collapse_ws(arg))

    if is_at:
        remaining = [p for p in _AT_FORMAL_PARAMS[head] if p not in named_seen]
        for param, val in zip(remaining, positional):
            if param in ("α", "input") and _FROZEN_INPUT_ATOM_RE.match(val):
                return val
        return None
    if "input" not in named_seen and positional and _FROZEN_INPUT_ATOM_RE.match(positional[0]):
        return positional[0]
    return None


def _check_frozen_domain_ppt(
    rel: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith("CslibFrontier/"):
        return []
    if "IsPPTOn" not in syntax and "IsOraclePPTOn" not in syntax:
        return []
    if (
        "encUnit" not in syntax
        and "Unit" not in syntax
        and "PUnit" not in syntax
        and "()" not in syntax
    ):
        return []
    findings: list[Finding] = []
    for d in decls:
        if not d.is_public or d.kind not in ("theorem", "lemma", "def"):
            continue
        scan_end = d.cmd_end if d.kind == "def" else d.sig_end
        scan_end_line = d.end_line if d.kind == "def" else d.sig_end_line
        if not _lines_touched(added_lines, d.decl_line, scan_end_line):
            continue
        seg = syntax[d.sig_start:scan_end]
        if "IsPPTOn" not in seg and "IsOraclePPTOn" not in seg:
            continue
        bmap = _build_bracket_map(seg)
        decl_sig_touched = _lines_touched(added_lines, d.decl_line, d.sig_end_line)
        for m in _PPT_HEAD_RE.finditer(seg):
            offending = _is_frozen_domain_ppt_app(seg, m, bmap)
            if offending is None:
                continue
            hit_line = _line_of(newlines, d.sig_start + m.start())
            if added_lines is not None and hit_line not in added_lines and not decl_sig_touched:
                continue
            findings.append(
                Finding(
                    rule="frozen-domain-ppt",
                    path=rel,
                    line=hit_line,
                    symbol=d.full_name or d.name,
                    message=(
                        f"public {d.kind} `{_truncate_text(d.name)}` applies `{m.group('head')}` with frozen "
                        f"input domain `{_truncate_text(offending)}` (polynomial time collapses to constant time d = 0)"
                    ),
                    snippet=_line_snippet(lines, hit_line),
                )
            )
            break
    return findings


# --- Rule 2: post-adversary-exists --------------------------------------------------------------

_RULE2_PREFIXES = (
    "CslibFrontier/Crypto/",
    "CslibFrontier/Computability/Complexity/",
)
_ADV_TYPE_HINT_RE = re.compile(
    r"(?:Adversary|Distinguisher|Forger|Attacker|Breaker|Inverter|CollisionFinder)\b"
)
_ADV_SHORT_TYPE_HINT_RE = re.compile(
    r"(?:Adversary|Distinguisher|Forger|Attacker|TwoStage|FunctionOracleComp|OracleComp|ProbComp)\b"
)
_ADV_EXPLICIT_NAME_RE = re.compile(
    r"^(?:adv|Adv|adversary|distinguisher|[a-zA-Z0-9_]*(?:Adversary|Distinguisher|Forger|Attacker))$",
)
_ADV_SHORT_NAME_RE = re.compile(r"^(?:A|D)[0-9'₀-₉]*$")
_HYP_BINDER_NAME_RE = re.compile(r"^h(?:[A-Z_0-9]|$)")
_NON_ADV_PRED_PREFIX_RE = re.compile(
    r"^(?:Is[A-Z]|Has[A-Z]|Valid|Negligible|PolynomiallyBounded|Admissible|∀|∃|¬|Prop\b)"
)
_NON_ADV_VALUE_TYPE_RE = re.compile(
    r"^(?:Set|Language|Finset|Matrix|ℕ|Nat|ℝ|Real|Int|ℤ|Bool|Fin|List)\b"
)
_ADV_HYP_HINT_RE = re.compile(
    r"\b(?:IsPPT|IsPPTOn|IsOraclePPT|IsOraclePPTOn|Admissible|IsQueryBounded|"
    r"QueryBounded|Advantage|advantage|succProbability|guessingAdvantage|Game|Experiment)\b"
)
_EXISTS_RE = re.compile(r"∃|(?<![\w'.!?])Exists(?![\w'!?])")
# Existentials that merely unpack a polynomial runtime/control-profile witness (equivalent to
# `IsPPT`), rather than a non-uniform post-adversary parameter/reduction choice.
_CONTROL_PROFILE_EXISTS_RE = re.compile(
    r"(?:∃|Exists)\s*(?:\(\s*)?[\w']+\s*:\s*[^,\n]*(?:ControlProfile|PolyControlBudget)\b"
)
_MEM_ADV_RE = re.compile(r"∈\s*adv(?![\w'!?])")
_CORROBORATED_KW_RE = re.compile(r"\b(?:IsPPT|IsPPTOn|IsOraclePPT|IsOraclePPTOn|Admissible)\b")
_ADVICE_THEOREM_RE = re.compile(r"(?:^|_)advice(?:_|$)", re.I)
_PPT_UNPACK_THEOREM_RE = re.compile(
    r"(?:\.IsPPT\.|(?:^|_)(?:query_bounds|poly_query_bounds|exists_poly_query_bounds|"
    r"exists_within\w+|controlWithin|support)(?:_|$))"
)


def _split_sig_binders_and_return(sig: str) -> tuple[list[tuple[int, int, str]], int]:
    """Return `(header_binder_groups, return_colon_offset)` for a theorem/lemma signature."""
    n = len(sig)
    m_kw = _IDENT_RE.match(sig, 0)
    pos = m_kw.end() if m_kw else 0
    while pos < n and sig[pos].isspace():
        pos += 1
    m_name = NAME.match(sig, pos)
    if m_name:
        pos = m_name.end()
    if sig.startswith(".{", pos):
        depth = 1
        pos += 2
        while pos < n and depth > 0:
            depth += (sig[pos] == "{") - (sig[pos] == "}")
            pos += 1
    groups: list[tuple[int, int, str]] = []
    while pos < n:
        ch = sig[pos]
        if ch.isspace():
            pos += 1
            continue
        if ch == ":":
            if pos + 1 < n and sig[pos + 1] == "=":
                return groups, -1
            return groups, pos
        if ch in "({[⦃":
            close_map = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
            close_ch = close_map[ch]
            depth = 1
            j = pos + 1
            while j < n and depth > 0:
                if sig[j] == ch:
                    depth += 1
                elif sig[j] == close_ch:
                    depth -= 1
                j += 1
            groups.append((pos, j, sig[pos:j]))
            pos = j
            continue
        pos += 1
    return groups, -1


def _binder_names_and_type(group: str) -> tuple[list[str], str]:
    """Extract `(names, type_str)` from a bracketed binder group `(a b : T)` or `{A : T}`."""
    if len(group) < 2:
        return [], ""
    inner = group[1:-1].strip()
    depth = 0
    colon = -1
    for i, ch in enumerate(inner):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            if i + 1 < len(inner) and inner[i + 1] == "=":
                continue
            colon = i
            break
    if colon < 0:
        if group[0] == "[":
            return [], inner
        return _IDENT_RE.findall(inner), ""
    names = _IDENT_RE.findall(inner[:colon])
    return names, inner[colon + 1:].strip()


_FORALL_HEAD_RE = re.compile(r"(?:∀|(?<![\w'.!?])forall(?![\w'!?]))")


def _extract_forall_binder_names(q_text: str) -> list[tuple[str, str]]:
    """Extract `(binder_name, binder_type)` pairs from the binder list between `∀` and `,`."""
    out: list[tuple[str, str]] = []
    n = len(q_text)
    pos = 0
    saw_group = False
    while pos < n:
        while pos < n and q_text[pos].isspace():
            pos += 1
        if pos >= n:
            break
        ch = q_text[pos]
        if ch in "({[⦃":
            saw_group = True
            close_map = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
            close_ch = close_map[ch]
            depth = 1
            j = pos + 1
            while j < n and depth > 0:
                if q_text[j] == ch:
                    depth += 1
                elif q_text[j] == close_ch:
                    depth -= 1
                j += 1
            names, ty = _binder_names_and_type(q_text[pos:j])
            for nm in names:
                out.append((nm, ty))
            pos = j
            continue
        if saw_group:
            # Bare binder after a bracketed group; stop before `:` or `∈`.
            if ch in ":∈":
                break
            m_id = _IDENT_RE.match(q_text, pos)
            if m_id:
                out.append((m_id.group(0), ""))
                pos = m_id.end()
            else:
                pos += 1
            continue
        # Unbracketed `∀ a b : T,` or `∀ x ∈ A,` binder list: names precede first top-level `:`/`∈`.
        depth = 0
        sep_idx = -1
        sep_ch = ""
        for i in range(pos, n):
            c = q_text[i]
            if c in "([{⟨⦃":
                depth += 1
            elif c in ")]}⟩⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and c in ":∈":
                if c == ":" and i + 1 < n and q_text[i + 1] == "=":
                    continue
                sep_idx = i
                sep_ch = c
                break
        if sep_idx >= 0 and sep_ch == ":":
            ty = q_text[sep_idx + 1 :].strip()
            for nm in _IDENT_RE.findall(q_text[pos:sep_idx]):
                out.append((nm, ty))
        elif sep_idx >= 0 and sep_ch == "∈":
            for nm in _IDENT_RE.findall(q_text[pos:sep_idx]):
                out.append((nm, ""))
        else:
            for nm in _IDENT_RE.findall(q_text[pos:]):
                out.append((nm, ""))
        break
    return out


def _corroborated_short_adv_names(sig: str) -> set[str]:
    """Return short binder names (`A`, `D`, ...) corroborated by PPT/Admissible in `sig` in O(n)."""
    out: set[str] = set()
    for line in sig.split("\n"):
        for seg in line.split(";"):
            m = _CORROBORATED_KW_RE.search(seg)
            if m is None:
                continue
            for tm in _IDENT_BOUNDARY_RE.finditer(seg, m.end()):
                tok = tm.group(0)
                if _ADV_SHORT_NAME_RE.match(tok):
                    out.add(tok)
    return out


def _find_top_level_comma(text: str, start: int) -> int:
    """Find the first `,` at bracket depth 0 starting from `start`, or `-1`."""
    depth = 0
    for i in range(start, len(text)):
        ch = text[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            if depth == 0:
                return -1
            depth -= 1
        elif ch == "," and depth == 0:
            return i
    return -1


def _find_adversary_quantifier_pos(sig: str) -> tuple[int, str] | None:
    """Return `(offset_in_sig, label)` of the first adversary/distinguisher quantification."""
    groups, ret_colon = _split_sig_binders_and_return(sig)
    ret_part = sig[ret_colon + 1:] if ret_colon >= 0 else ""
    has_mem_adv_sig = bool(_MEM_ADV_RE.search(sig))
    corroborated_short = _corroborated_short_adv_names(sig)

    # 1. Inspect header binders before the return `:`.
    for start, end, grp in groups:
        names, ty = _binder_names_and_type(grp)
        if not names:
            continue
        if ty and (
            _NON_ADV_PRED_PREFIX_RE.match(ty)
            or ("→" not in ty and "->" not in ty and _NON_ADV_VALUE_TYPE_RE.match(ty))
        ):
            continue
        if all(_HYP_BINDER_NAME_RE.match(nm) for nm in names):
            continue
        if ty and _ADV_TYPE_HINT_RE.search(ty):
            return end, f"{names[0]} : {_truncate_text(ty, 40)}"
        for nm in names:
            if _HYP_BINDER_NAME_RE.match(nm):
                continue
            if _ADV_EXPLICIT_NAME_RE.match(nm):
                if nm == "adv" and (
                    re.match(r"^(?:ℕ\s*→\s*(?:Finset|Set|List|BitString)|Advice\b)", ty)
                    or has_mem_adv_sig
                ):
                    continue
                return end, nm
            if _ADV_SHORT_NAME_RE.match(nm):
                # Require corroborating adversary/crypto signal in type or rest of signature,
                # so `(A : Set α)`, `(A : Matrix ...)`, `(A : X → Option Bool)`, or `(D : ℕ)`
                # are never flagged.
                if (ty and _ADV_SHORT_TYPE_HINT_RE.search(ty)) or nm in corroborated_short:
                    return end, nm

    # 2. Inspect `∀` quantifiers inside the return type in linear time.
    if ret_colon >= 0 and ("∀" in ret_part or "forall" in ret_part):
        last_mem_adv = -1
        for mm in _MEM_ADV_RE.finditer(ret_part):
            last_mem_adv = mm.start()
        last_adv_hyp_hint = -1
        for mh in _ADV_HYP_HINT_RE.finditer(ret_part):
            last_adv_hyp_hint = mh.start()
        pos = 0
        while True:
            m = _FORALL_HEAD_RE.search(ret_part, pos)
            if m is None:
                break
            comma = _find_top_level_comma(ret_part, m.end())
            if comma == -1:
                pos = m.end()
                continue
            q_text = ret_part[m.end():comma]
            q_end = ret_colon + 1 + comma + 1
            pos = comma + 1
            for nm, ty in _extract_forall_binder_names(q_text):
                if _HYP_BINDER_NAME_RE.match(nm):
                    continue
                if ty and _NON_ADV_PRED_PREFIX_RE.match(ty):
                    continue
                if ty and _ADV_TYPE_HINT_RE.search(ty):
                    return q_end, f"{nm} : {_truncate_text(ty, 40)}"
                if _ADV_EXPLICIT_NAME_RE.match(nm):
                    if nm == "adv" and last_mem_adv >= m.start():
                        continue
                    return q_end, nm
                if _ADV_SHORT_NAME_RE.match(nm) and last_adv_hyp_hint >= m.start():
                    if not (ty and _NON_ADV_VALUE_TYPE_RE.match(ty)):
                        return q_end, nm
    return None


_ARROW_FOLLOW_RE = re.compile(r"\s*(?:→|->)")


def _top_level_exists_in_conclusion(sig: str, scan_from: int) -> re.Match[str] | None:
    """Find an existential (`∃` or `Exists`) inside the scope after `scan_from` in `sig`,
    ignoring negated existentials (`¬ ∃`), existentials inside hypothesis antecedents
    `(∃ ...) → ...`, existentials after `scan_from`'s enclosing group closes, and
    control-profile unpacking lemmas. Runs in strict O(n) time."""
    match_close = _build_bracket_map(sig)

    # Track `(open_idx, cumulative_in_antecedent)` across `sig` from index 0 so enclosing
    # parentheses opened before `scan_from` (e.g. `(∀ (A : Adv), ∃ x, P A x) → Q`) are preserved.
    open_stack: list[tuple[int, bool]] = []
    last_nonws_ch = ""

    def _advance(start: int, stop: int) -> None:
        nonlocal last_nonws_ch
        for idx in range(start, stop):
            ch = sig[idx]
            if not ch.isspace():
                last_nonws_ch = ch
            if ch in _OPEN_TO_CLOSE:
                close_idx = match_close.get(idx)
                this_ant = close_idx is not None and bool(_ARROW_FOLLOW_RE.match(sig, close_idx + 1))
                prev_ant = open_stack[-1][1] if open_stack else False
                open_stack.append((idx, prev_ant or this_ant))
            elif ch in _CLOSE_BRACKETS and open_stack:
                open_stack.pop()

    _advance(0, scan_from)
    adv_scope_depth = len(open_stack)
    cursor = scan_from
    for m in _EXISTS_RE.finditer(sig, scan_from):
        for idx in range(cursor, m.start()):
            ch = sig[idx]
            if not ch.isspace():
                last_nonws_ch = ch
            if ch in _OPEN_TO_CLOSE:
                close_idx = match_close.get(idx)
                this_ant = close_idx is not None and bool(_ARROW_FOLLOW_RE.match(sig, close_idx + 1))
                prev_ant = open_stack[-1][1] if open_stack else False
                open_stack.append((idx, prev_ant or this_ant))
            elif ch in _CLOSE_BRACKETS and open_stack:
                open_stack.pop()
                if len(open_stack) < adv_scope_depth:
                    # Enclosing group of the `∀ adv` quantifier has closed; later `∃` is outside its scope.
                    return None
        cursor = m.start()
        if _CONTROL_PROFILE_EXISTS_RE.match(sig, m.start()):
            continue
        if last_nonws_ch == "¬":
            continue
        if open_stack and open_stack[-1][1]:
            continue
        return m
    return None


def _check_post_adversary_exists(
    rel: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith(_RULE2_PREFIXES):
        return []
    if "∃" not in syntax and "Exists" not in syntax:
        return []
    findings: list[Finding] = []
    for d in decls:
        if not d.is_public or d.kind not in ("theorem", "lemma"):
            continue
        if not _lines_touched(added_lines, d.decl_line, d.sig_end_line):
            continue
        if _ADVICE_THEOREM_RE.search(d.name) or _PPT_UNPACK_THEOREM_RE.search(d.full_name or d.name):
            continue
        sig = syntax[d.sig_start:d.sig_end]
        if "∃" not in sig and "Exists" not in sig:
            continue
        adv = _find_adversary_quantifier_pos(sig)
        if adv is None:
            continue
        adv_pos, adv_label = adv
        _, ret_colon = _split_sig_binders_and_return(sig)
        scan_from = max(adv_pos, ret_colon + 1) if ret_colon >= 0 else adv_pos
        ex_m = _top_level_exists_in_conclusion(sig, scan_from)
        if ex_m is None:
            continue
        ex_offset = d.sig_start + ex_m.start()
        hit_line = _line_of(newlines, ex_offset)
        findings.append(
            Finding(
                rule="post-adversary-exists",
                path=rel,
                line=hit_line,
                symbol=d.full_name or d.name,
                message=(
                    f"public {d.kind} `{_truncate_text(d.name)}` quantifies adversary/distinguisher "
                    f"`{_truncate_text(adv_label, 60)}` before `{ex_m.group(0)}` in statement "
                    "(check policy/statements.md uniformity / non-circularity)"
                ),
                snippet=_line_snippet(lines, hit_line),
            )
        )
    return findings


# --- Rule 3: unguarded-counter-wrap -------------------------------------------------------------

_RULE3_PREFIXES = (
    "CslibFrontier/Crypto/Protocols/",
    "CslibFrontier/Crypto/Primitives/",
)
_MOD_2_32_RE = re.compile(
    r"%\s*(?:\(\s*2\s*\^\s*32\s*\)|2\s*\^\s*32|4294967296|UInt32\.size)(?![0-9\w'])"
)
_ROUND_CONST_LINE_RE = re.compile(r"\broundConstants\b")
_COUNTER_VAR_INC_RE = re.compile(
    r"\b(?:ctr|counter|blockIdx|blkIdx|blkCtr|blockCtr|nonceCtr|seqNum|seqNo)\w*"
    r"\s*\+\s*(?:1\b|UInt32\.ofNat\b|\(\s*1\s*:\s*UInt32\s*\))",
    re.I,
)
_COUNTER_WORD_RE = re.compile(r"\b(?:ctr|counter|block|blk|idx|seq|nonce)\w*", re.I)
_UINT32_OFNAT_RE = re.compile(r"\bUInt32\.ofNat\s*\(")
_UINT32_ANNOT_RE = re.compile(r":\s*UInt32\s*\)")


def _find_uint32_counter_incs(syntax: str) -> list[tuple[int, str]]:
    """Strict O(n) finder for `UInt32` counter increments using a per-line paren map."""
    if "UInt32" not in syntax:
        return []
    hits: list[tuple[int, str]] = []
    for m in _COUNTER_VAR_INC_RE.finditer(syntax):
        hits.append((m.start(), _truncate_text(m.group(0))))
    offset = 0
    for line in syntax.split("\n"):
        if "UInt32" in line and "(" in line and ")" in line:
            # Build a single-pass `(` <-> `)` map for this line so nested/unclosed calls stay O(n).
            paren_map: dict[int, int] = {}
            pstack: list[int] = []
            for idx, ch in enumerate(line):
                if ch == "(":
                    pstack.append(idx)
                elif ch == ")" and pstack:
                    o = pstack.pop()
                    paren_map[o] = idx
                    paren_map[idx] = o
            if paren_map:
                for m in _UINT32_OFNAT_RE.finditer(line):
                    close_idx = paren_map.get(m.end() - 1)
                    if close_idx is not None:
                        inner = line[m.end() : close_idx]
                        if "+" in inner and _COUNTER_WORD_RE.search(inner):
                            hits.append((offset + m.start(), _truncate_text(line[m.start() : close_idx + 1])))
                for m in _UINT32_ANNOT_RE.finditer(line):
                    open_idx = paren_map.get(m.end() - 1)
                    if open_idx is not None and open_idx < m.start():
                        inner = line[open_idx + 1 : m.start()]
                        if "+" in inner and _COUNTER_WORD_RE.search(inner):
                            hits.append((offset + open_idx, _truncate_text(line[open_idx : m.end()])))
        offset += len(line) + 1
    hits.sort(key=lambda x: x[0])
    return hits


_COUNTER_GUARD_RE = re.compile(
    r"(?:"
    r"<\s*(?:2\s*\^\s*32|4294967296|0x100000000|UInt32\.size)\b"
    r"|≤\s*(?:\(\s*2\s*\^\s*32\s*-\s*1\s*\)|2\s*\^\s*32\s*-\s*1(?![0-9])|4294967295(?![0-9])|0x[Ff]{8}(?![0-9A-Fa-f]))"
    r"|\bdkLen\s*[≤<]"
    r"|[≥>]\s*dkLen\b"
    r"|\b(?:P_MAX|A_MAX|C_MAX|maxBlocks|maxPlaintext|maxCounter|ctrMax|counterBound|noWrap)\b"
    r")"
)
_RFC_CITE_RE = re.compile(r"\bRFC\s*(?:-\s*)?[0-9]{3,5}\b")
_RAW_XOR_RE = re.compile(
    r"(?:\b(?:BitString\.)?listXor\b|(?:\bList\.|\.)zipWith\s*\(\s*·\s*(?:\^\^\^|\^\^)\s*·\s*\))"
)


def _enclosing_decl(decls: list[DeclInfo], offset: int) -> DeclInfo | None:
    lo, hi = 0, len(decls) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        d = decls[mid]
        if d.cmd_start <= offset < d.cmd_end:
            return d
        if offset < d.cmd_start:
            hi = mid - 1
        else:
            lo = mid + 1
    return None


def _check_unguarded_counter_wrap(
    rel: str,
    raw: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith(_RULE3_PREFIXES):
        return []
    findings: list[Finding] = []
    syntax_lines = syntax.split("\n")
    seen_lines: set[tuple[int, str]] = set()
    decl_cache: dict[int, tuple[bool, bool]] = {}

    # Sub-check 3a: % 2^32 / % 4294967296 / UInt32 counter increments without nearby guard.
    if "%" in syntax or "UInt32" in syntax:
        candidates_3a: list[tuple[int, str, str]] = []
        if "%" in syntax:
            for m in _MOD_2_32_RE.finditer(syntax):
                candidates_3a.append((m.start(), "mod 2^32 wrap", _collapse_ws(m.group(0))))
        for off, expr in _find_uint32_counter_incs(syntax):
            candidates_3a.append((off, "UInt32 counter increment", expr))
        for off, kind_label, expr in candidates_3a:
            hit_line = _line_of(newlines, off)
            if added_lines is not None and hit_line not in added_lines:
                continue
            decl = _enclosing_decl(decls, off)
            # Only flag executable/specification definitions (not theorem statements proving
            # periodicity properties of an already-defined wrap).
            if decl is not None and decl.kind in ("theorem", "lemma", "example"):
                continue
            if kind_label == "mod 2^32 wrap" and _ROUND_CONST_LINE_RE.search(
                syntax_lines[hit_line - 1] if 1 <= hit_line <= len(syntax_lines) else ""
            ):
                continue
            decl_has_guard = False
            decl_has_uint32 = False
            if decl is not None:
                cached = decl_cache.get(decl.cmd_start)
                if cached is None:
                    decl_text = syntax[decl.cmd_start:decl.cmd_end]
                    cached = (bool(_COUNTER_GUARD_RE.search(decl_text)), "UInt32" in decl_text)
                    decl_cache[decl.cmd_start] = cached
                decl_has_guard, decl_has_uint32 = cached
            if decl_has_guard:
                continue
            key = (hit_line, kind_label)
            if key in seen_lines:
                continue
            win_start = max(0, hit_line - 16)
            win_end = min(len(syntax_lines), hit_line + 15)
            window = "\n".join(syntax_lines[win_start:win_end])
            if kind_label.startswith("UInt32") and not (decl_has_uint32 or "UInt32" in window):
                continue
            if _COUNTER_GUARD_RE.search(window):
                continue
            seen_lines.add(key)
            sym = (decl.full_name or decl.name) if decl else ""
            findings.append(
                Finding(
                    rule="unguarded-counter-wrap",
                    path=rel,
                    line=hit_line,
                    symbol=sym,
                    message=(
                        f"{kind_label} `{_truncate_text(expr)}` without nearby `< 2^32` / "
                        "`P_MAX` / `A_MAX` / `dkLen ≤ ...` overflow guard"
                    ),
                    snippet=_line_snippet(lines, hit_line),
                )
            )

    # Sub-check 3b: `listXor` / `zipWith (· ^^^ ·)` inside RFC-citing protocol files.
    if rel.startswith("CslibFrontier/Crypto/Protocols/") and _RFC_CITE_RE.search(raw):
        if "listXor" in syntax or "zipWith" in syntax:
            for m in _RAW_XOR_RE.finditer(syntax):
                hit_line = _line_of(newlines, m.start())
                if added_lines is not None and hit_line not in added_lines:
                    continue
                decl = _enclosing_decl(decls, m.start())
                # Only flag definitions/abbreviations (not proof lemmas about them).
                if decl is not None and decl.kind in ("theorem", "lemma", "example"):
                    continue
                key = (hit_line, "rfc-xor")
                if key in seen_lines:
                    continue
                seen_lines.add(key)
                sym = (decl.full_name or decl.name) if decl else ""
                findings.append(
                    Finding(
                        rule="unguarded-counter-wrap",
                        path=rel,
                        line=hit_line,
                        symbol=sym,
                        message=(
                            f"raw `{_collapse_ws(m.group(0))}` in RFC-citing protocol file "
                            "(check silent truncation or length-mismatch semantics)"
                        ),
                        snippet=_line_snippet(lines, hit_line),
                    )
                )
    return findings


# --- Rule 4: unused-valid-predicate -------------------------------------------------------------

_VALID_PRED_NAME_RE = re.compile(
    r"^(?!decidable|Decidable|instDecidable)"
    r"(?:Valid[\w']*|"
    r"IsValid[\w']*|"
    r"[\w']+Valid|"
    r"WellFormed[\w']*|"
    r"[\w']*WellFormed|"
    r"[\w']*(?<!O)WF)$"
)


def _has_occurrence_outside_span(
    first_pos: dict[str, int],
    last_pos: dict[str, int],
    token: str,
    span_start: int,
    span_end: int,
) -> bool:
    """Whether `token` appears as an identifier outside `[span_start, span_end)` in O(1)."""
    first = first_pos.get(token)
    if first is None:
        return False
    return first < span_start or last_pos[token] >= span_end


def _collect_valid_predicate_candidates(
    rel: str,
    first_pos: dict[str, int],
    last_pos: dict[str, int],
    lines: list[str],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[ValidPredCandidate]:
    if not rel.startswith("CslibFrontier/"):
        return []
    candidates: list[ValidPredCandidate] = []
    for d in decls:
        if d.kind not in ("def", "abbrev", "structure", "inductive") or not d.name:
            continue
        if added_lines is not None and d.decl_line not in added_lines:
            continue
        base = d.name.rsplit(".", 1)[-1]
        if not _VALID_PRED_NAME_RE.match(base):
            continue
        if _has_occurrence_outside_span(first_pos, last_pos, base, d.cmd_start, d.cmd_end):
            continue
        candidates.append(
            ValidPredCandidate(
                path=rel,
                line=d.decl_line,
                name=d.full_name or d.name,
                base_name=base,
                snippet=_line_snippet(lines, d.decl_line),
            )
        )
    return candidates


# --- Rule 5: unread-structure-field -------------------------------------------------------------

_STRUCT_FIELD_STOP = frozenset({
    "where", "extends", "deriving", "private", "protected", "public",
    "mk", "toFun", "coe", "in", "by", "let", "have", "match", "with",
})
_STRUCT_MOD_RE = re.compile(r"^(?:(?:public|private|protected)\s+)*")
_STRUCT_CTOR_RE = re.compile(rf"^(?:[{ID_FIRST}][{ID_REST}]*)\s*::")


_PROP_STRUCT_HEADER_RE = re.compile(r":\s*Prop\s*(?:extends\b.*)?where\b", re.S)


def _extract_structure_fields(
    struct_syn: str,
    struct_start: int,
    newlines: list[int],
) -> list[tuple[str, int, int]]:
    """Extract newly declared `(field_name, 1_based_line, end_offset_in_struct)` tuples from a
    masked non-`Prop` `structure` command."""
    # Find depth-0 `where`.
    depth = 0
    where_end = -1
    for m in re.finditer(
        r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])|(?<![\w'.!?])(?P<where>where)(?![\w'!?])",
        struct_syn,
    ):
        grp = m.lastgroup
        if grp == "open":
            depth += 1
        elif grp == "close":
            depth = max(0, depth - 1)
        elif depth == 0 and grp == "where":
            where_end = m.end()
            break
    if where_end < 0:
        return []
    # Skip `Prop`-valued conjunction/invariant structures (`structure Foo ... : Prop where`),
    # whose proof fields are routinely destructured positionally via `⟨h1, h2, ...⟩` or returned
    # as theorem conclusions without naming every projection.
    if _PROP_STRUCT_HEADER_RE.search(struct_syn[:where_end]):
        return []

    body = struct_syn[where_end:]
    body_base = struct_start + where_end
    fields: list[tuple[str, int, int]] = []
    field_indent: int | None = None
    offset = 0
    raw_lines = body.split("\n")

    for line_idx, line_text in enumerate(raw_lines):
        has_nl = line_idx + 1 < len(raw_lines)
        raw_len = len(line_text) + (1 if has_nl else 0)
        line_no_nl = line_text.rstrip("\r")
        stripped = line_no_nl.strip()
        line_offset = body_base + offset
        line_end_in_struct = where_end + offset + raw_len
        offset += raw_len
        if not stripped:
            continue
        indent = len(line_no_nl) - len(line_no_nl.lstrip(" \t"))
        if stripped.startswith("deriving") and (
            len(stripped) == 8 or not re.match(rf"[{ID_REST}]", stripped[8])
        ):
            break
        rest = _STRUCT_MOD_RE.sub("", stripped)
        if not rest:
            continue
        if _STRUCT_CTOR_RE.match(rest):
            continue
        if line_idx == 0:
            # Inline text on the `where` line itself (e.g., `where private mk ::`) must not pin
            # `field_indent` for subsequent indented field lines.
            continue
        if field_indent is None:
            field_indent = indent
        elif indent > field_indent:
            # Continuation line of previous field's type or default value.
            continue
        elif indent < field_indent:
            # Outdented clause (e.g. deriving or unexpected tail).
            continue
        # Scan field name(s) before `:`, `(`, `{`, `[`, `⦃`, or `:=`.
        # Require a type annotation `:` before any `:=` (so inherited field default overrides
        # like `parentField := val` are skipped!).
        has_colon_before_assign = False
        d_br = 0
        for i, ch in enumerate(rest):
            if ch in "([{⟨⦃":
                d_br += 1
            elif ch in ")]}⟩⦄":
                d_br = max(0, d_br - 1)
            elif d_br == 0 and ch == ":":
                if i + 1 < len(rest) and rest[i + 1] == "=":
                    break
                if i + 1 < len(rest) and rest[i + 1] == ":":
                    break
                has_colon_before_assign = True
                break
        if not has_colon_before_assign:
            continue

        # Collect identifier(s) at the head before `:` or binder brackets `(`/ `{` / `[` / `⦃`.
        head_end = len(rest)
        for i, ch in enumerate(rest):
            if ch in ":({[⦃":
                head_end = i
                break
        head_tokens = _IDENT_RE.findall(rest[:head_end])
        if not head_tokens:
            continue
        line_no = _line_of(newlines, line_offset)
        for tok in head_tokens:
            if len(tok) <= 1 or tok in _STRUCT_FIELD_STOP:
                continue
            fields.append((tok, line_no, line_end_in_struct))
    return fields


def _collect_structure_field_candidates(
    rel: str,
    syntax: str,
    first_pos: dict[str, int],
    last_pos: dict[str, int],
    lines: list[str],
    newlines: list[int],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[StructFieldCandidate]:
    if not rel.startswith("CslibFrontier/"):
        return []
    candidates: list[StructFieldCandidate] = []
    for d in decls:
        if d.kind != "structure" or not d.name:
            continue
        if not _lines_touched(added_lines, d.decl_line, d.end_line):
            continue
        struct_syn = syntax[d.decl_offset:d.cmd_end]
        fields = _extract_structure_fields(struct_syn, d.decl_offset, newlines)
        if not fields:
            continue
        _, struct_last_pos = _token_extents(struct_syn)
        for field_name, field_line, end_in_struct in fields:
            if added_lines is not None and field_line not in added_lines:
                continue
            # Skip dependent fields referenced in later field types of the same structure
            # (e.g., `width1 : ℕ` used in `C : Matrix (Fin width2) (Fin width1) F`).
            if struct_last_pos.get(field_name, -1) >= end_in_struct:
                continue
            if _has_occurrence_outside_span(first_pos, last_pos, field_name, d.cmd_start, d.cmd_end):
                continue
            candidates.append(
                StructFieldCandidate(
                    path=rel,
                    line=field_line,
                    struct_name=d.full_name or d.name,
                    field_name=field_name,
                    snippet=_line_snippet(lines, field_line),
                )
            )
    return candidates


# --- Rule 6: unguarded-junk-op-in-prop ----------------------------------------------------------

_JUNK_OP_RE = re.compile(
    r"(?<![\w'.!?])(?:sInf|iInf|tsum)(?![\w'!?])"
    r"|∑'"
    r"|(?<![\w'.!?])ENNReal\.ofReal(?![\w'!?])"
    r"|∫(?!⁻)"
    r"|\.toNat(?![\w'!?])"
    r"|(?<![\w'.!?])Real\.log(?![\w'!?])"
)
_PROP_GUARD_RE = re.compile(
    r"(?<![\w'.!?])(?:BddBelow|BddAbove|Summable|Integrable|HasSum|NeZero|"
    r"Finite|Fintype|Finset|Pos|IsProbabilityMeasure|IsFiniteMeasure)(?![\w'!?])"
    r"|(?:\.|(?<![\w'.!?]))Nonempty(?![\w'!?])"
    r"|\bpos\b"
    r"|(?<![\w'.])0\s*<"
    r"|(?<![\w'.])0\s*≤"
    r"|>\s*0(?![0-9])"
    r"|(?<![ℝℚ])≥\s*0(?![0-9∞])"
    r"|≠\s*0(?![0-9])"
    r"|(?<![\w'.])0\s*≠"
    r"|≠\s*⊤"
    r"|⊤\s*≠"
    r"|<\s*⊤"
    r"|[≥>]\s*[1-9]\d*(?![\w'.])"
)
_POS_LOWER_BOUND_RE = re.compile(r"(?<![\w'.\-])[1-9]\d*\s*[≤<]")
_DEF_PROP_RET_RE = re.compile(r":\s*Prop\s*$")
_UNSIGNED_TONAT_WORDS = frozenset({
    "Bool", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Char", "BitVec", "Fin", "ZMod",
    "Byte", "Word", "Nat", "ℕ", "val", "toBitVec", "toUInt8", "toUInt16", "toUInt32",
    "toUInt64", "toByte", "toBool", "isSome", "isNone", "decide", "testBit",
})
_UNSIGNED_TONAT_QUAL_PREFIXES = frozenset({
    "BitVec", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Byte", "Bool",
})
_UNSIGNED_BINDER_TYPES = frozenset({
    "Bool", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Char", "BitVec", "Fin", "ZMod",
    "Byte", "Word", "Nat", "ℕ", "NNReal", "BitString",
})
_SIGNED_OR_EXTENDED_NAT_RE = re.compile(
    r"ℤ|ℕ∞|ℝ≥0∞|\b(?:Int|ENat|WithTop|WithBot|ENNReal|EReal|Int\.toNat|ENat\.toNat)\b"
)
_POS_REAL_LIT_RE = re.compile(
    r"^(?:[1-9]\d*(?:\.\d+)?|0\.0*[1-9]\d*)(?:\s*:\s*(?:ℝ|Real))?$"
)
_POS_REAL_FRAC_RE = re.compile(
    r"^[1-9]\d*(?:\s*:\s*(?:ℝ|Real))?\s*/\s*[1-9]\d*(?:\s*:\s*(?:ℝ|Real))?$"
)
_NONNEG_REAL_LIT_RE = re.compile(
    r"^\d+(?:\.\d+)?(?:\s*:\s*(?:ℝ|Real))?$"
)
_NONNEG_SQ_RE = re.compile(
    r"^(?:[A-Za-z_][\w']*|\(\s*[A-Za-z_][\w']*\s*:\s*(?:ℝ|Real)\s*\))\s*\^\s*2$"
)
_NONNEG_APP_HEAD_RE = re.compile(r"^(?:Real\.exp|Real\.sqrt|dist)\b")
_ENNREAL_ONLY_RE = re.compile(r"ℝ≥0∞|\bENNReal\b|\bPMF\b")
_SIGNED_REAL_RE = re.compile(r"(?<![A-Za-z0-9_])ℝ(?!≥)|\bReal\b|\.toReal\b|ℂ")
_ID_REST_CHAR_RE = re.compile(rf"[{ID_REST}]")
_ID_FIRST_CHAR_RE = re.compile(rf"[{ID_FIRST}]")


def _has_prop_guard(sig: str) -> bool:
    """Whether `sig` contains an obvious domain/positivity/summability guard in O(n)."""
    if _PROP_GUARD_RE.search(sig):
        return True
    for m in _POS_LOWER_BOUND_RE.finditer(sig):
        # Reject arithmetic tails such as `x - 1 ≤ y` or `- 5 < z` where the preceding
        # non-whitespace token is a binary/unary arithmetic operator.
        k = m.start() - 1
        while k >= 0 and sig[k].isspace():
            k -= 1
        if k >= 0 and sig[k] in "-+*/":
            continue
        return True
    return False


def _strip_outer_parens(expr: str) -> str:
    """Strip balanced outer `(...)` wrappers around `expr` in a single O(n) pass."""
    s = expr.strip()
    if len(s) < 2 or s[0] != "(" or s[-1] != ")":
        return s
    bmap = _build_bracket_map(s)
    lo, hi = 0, len(s) - 1
    while lo < hi and s[lo] == "(" and bmap.get(lo) == hi:
        lo += 1
        hi -= 1
        while lo <= hi and s[lo].isspace():
            lo += 1
        while hi >= lo and s[hi].isspace():
            hi -= 1
    return s[lo : hi + 1]


def _has_top_level_minus(expr: str) -> bool:
    """Whether `expr` contains a top-level `-` operator outside nested brackets."""
    depth = 0
    for ch in expr:
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif ch == "-" and depth == 0:
            return True
    return False


def _trailing_ident_at(text: str, end: int) -> tuple[str, int, bool]:
    """O(token_len) extraction of trailing Lean identifier ending at `end`."""
    pos = end
    while pos > 0 and _ID_REST_CHAR_RE.match(text[pos - 1]):
        pos -= 1
    if pos == end:
        return "", end, False
    tok = text[pos:end]
    if not _ID_FIRST_CHAR_RE.match(tok[0]):
        return "", end, False
    preceded_by_dot = pos > 0 and text[pos - 1] == "."
    return tok, pos, preceded_by_dot


def _unsigned_binder_vars(sig: str) -> set[str]:
    """Return binder variable names explicitly typed as unsigned/total types in `sig`."""
    groups, _ = _split_sig_binders_and_return(sig)
    out: set[str] = set()
    for _, _, grp in groups:
        names, ty = _binder_names_and_type(grp)
        if not names or not ty:
            continue
        head = _IDENT_RE.match(ty.lstrip("({[ "))
        if head and head.group(0) in _UNSIGNED_BINDER_TYPES:
            out.update(names)
    return out


def _is_benign_real_log_arg(arg: str) -> bool:
    """Whether the single argument to `Real.log` is a manifestly strictly positive constant."""
    inner = _strip_outer_parens(arg)
    if not inner or _has_top_level_minus(inner):
        return False
    return bool(_POS_REAL_LIT_RE.fullmatch(inner) or _POS_REAL_FRAC_RE.fullmatch(inner))


def _is_benign_ofreal_arg(arg: str) -> bool:
    """Whether the single argument to `ENNReal.ofReal` is manifestly nonnegative as a whole expr."""
    inner = _strip_outer_parens(arg)
    if not inner or _has_top_level_minus(inner):
        return False
    if _NONNEG_REAL_LIT_RE.fullmatch(inner) or _POS_REAL_FRAC_RE.fullmatch(inner):
        return True
    if _NONNEG_SQ_RE.fullmatch(inner):
        return True
    if (inner.startswith("‖") and inner.endswith("‖") and "‖" not in inner[1:-1]) or (
        inner.startswith("|") and inner.endswith("|") and "|" not in inner[1:-1]
    ):
        return True
    if _NONNEG_APP_HEAD_RE.match(inner):
        return True
    if inner.startswith("∑") and ("‖" in inner or "|" in inner):
        return True
    return False


def _is_benign_junk_op_hit(
    sig: str,
    match: re.Match[str],
    unsigned_vars: set[str],
    *,
    bracket_map: dict[int, int],
    has_signed_or_ext: bool,
    has_ennreal_only: bool,
    has_signed_real: bool,
) -> bool:
    """Filter manifestly total / constant-guarded uses of junk-value operators in O(n)."""
    op = match.group(0)
    if op == ".toNat":
        # `.toNat` only introduces a clamping junk value (negative -> 0 or top -> 0) on signed
        # (`Int`/`ℤ`) or extended-nat (`ENat`/`ℕ∞`/`WithTop`/`ENNReal`/`EReal`) types, never on
        # `Bool`, `UInt*`, `BitVec`, `Fin`, `Byte`, or finite enums.
        if not has_signed_or_ext:
            return True
        end_idx = match.start()
        while end_idx > 0 and sig[end_idx - 1].isspace():
            end_idx -= 1
        tok, tok_start, preceded_by_dot = _trailing_ident_at(sig, end_idx)
        if tok:
            if tok in _UNSIGNED_TONAT_WORDS:
                return True
            if not preceded_by_dot and tok in unsigned_vars:
                return True
            if preceded_by_dot:
                qual, _, _ = _trailing_ident_at(sig, tok_start - 1)
                if qual in _UNSIGNED_TONAT_QUAL_PREFIXES:
                    return True
        if end_idx > 0 and sig[end_idx - 1] == ")":
            open_idx = bracket_map.get(end_idx - 1)
            if open_idx is not None:
                inner = sig[open_idx + 1 : end_idx - 1].strip()
                if re.match(r"^(?:decide|Bool\.|UInt\d+\.|BitVec\.|Byte\.|Fin\.)", inner) or re.search(
                    r":\s*(?:Bool|UInt\d+|USize|BitVec|Fin|ZMod|Byte|Char)\b", inner
                ):
                    return True
        return False
    if op == "Real.log":
        args = _extract_app_args(sig, match.end(), max_args=1, bracket_map=bracket_map)
        return bool(args) and _is_benign_real_log_arg(args[0])
    if op == "ENNReal.ofReal":
        args = _extract_app_args(sig, match.end(), max_args=1, bracket_map=bracket_map)
        return bool(args) and _is_benign_ofreal_arg(args[0])
    if op in ("tsum", "∑'"):
        # In `ℝ≥0∞` (`ENNReal`) and `PMF`, `tsum` is unconditionally summable (no junk 0).
        if has_ennreal_only and not has_signed_real:
            return True
        return False
    return False


def _is_prop_def_sig(sig: str) -> bool:
    _, ret_colon = _split_sig_binders_and_return(sig)
    if ret_colon < 0:
        return False
    return bool(_DEF_PROP_RET_RE.search(sig[ret_colon:]))


def _check_unguarded_junk_op_in_prop(
    rel: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith("CslibFrontier/"):
        return []
    if not _JUNK_OP_RE.search(syntax):
        return []
    findings: list[Finding] = []
    for d in decls:
        if not d.is_public:
            continue
        if d.kind not in ("theorem", "lemma", "def"):
            continue
        if not _lines_touched(added_lines, d.decl_line, d.sig_end_line):
            continue
        sig = syntax[d.sig_start:d.sig_end]
        if d.kind == "def" and not _is_prop_def_sig(sig):
            continue
        if _has_prop_guard(sig):
            continue
        if not _JUNK_OP_RE.search(sig):
            continue
        unsigned_vars = _unsigned_binder_vars(sig) if ".toNat" in sig else set()
        bmap = _build_bracket_map(sig)
        has_signed_or_ext = bool(_SIGNED_OR_EXTENDED_NAT_RE.search(sig))
        has_ennreal_only = bool(_ENNREAL_ONLY_RE.search(sig))
        has_signed_real = bool(_SIGNED_REAL_RE.search(sig))
        for m in _JUNK_OP_RE.finditer(sig):
            if _is_benign_junk_op_hit(
                sig,
                m,
                unsigned_vars,
                bracket_map=bmap,
                has_signed_or_ext=has_signed_or_ext,
                has_ennreal_only=has_ennreal_only,
                has_signed_real=has_signed_real,
            ):
                continue
            hit_line = _line_of(newlines, d.sig_start + m.start())
            findings.append(
                Finding(
                    rule="unguarded-junk-op-in-prop",
                    path=rel,
                    line=hit_line,
                    symbol=d.full_name or d.name,
                    message=(
                        f"public {d.kind} `{_truncate_text(d.name)}` statement uses `{m.group(0)}` without an "
                        "obvious guard (`BddBelow`, `Nonempty`, `Summable`, `Integrable`, `0 <`, "
                        "`0 ≤`, `≠ 0`, `≠ ⊤`, `pos`)"
                    ),
                    snippet=_line_snippet(lines, hit_line),
                )
            )
            break
    return findings


# --- Rule 7: toy-nonvacuity-witness -------------------------------------------------------------

_NONVACUOUS_NAME_RE = re.compile(
    r"(?:nonvacuous|nonVacuous|non_vacuous|nonvacuity|non_vacuity|nonempty_witness|exists_instance)",
    re.I,
)
_NONVACUOUS_DOC_RE = re.compile(
    r"(?:nonvacuous|non-vacuous|non_vacuous|nonvacuity|non-vacuity|nonempty_witness|exists_instance)",
    re.I,
)
_TOY_WITNESS_RE = re.compile(
    r"(?:"
    r"\bFin\s+0\b"
    r"|\b(?:P?Empty)(?:\.elim)?\b"
    r"|\b(?:P?Unit)\.unit\b"
    r"|\[\s*\]"
    r"|#\[\s*\]"
    r"|∅"
    r"|\bList\.nil\b"
    r"|\bList\.replicate\s+0\b"
    r"|\bBitString\s+0\b"
    r"|\bVector\.nil\b"
    r"|\bFin\.elim0\b"
    r")"
)
_TACTIC_BRACKET_HEAD_RE = re.compile(
    r"\b(?:simp|dsimp|simpa|simp_all|simp_rw|rw|rwa|erw|grind|norm_num|field_simp|"
    r"linarith|nlinarith|ring_nf|aesop|push_neg|positivity|gcongr|fun_prop|"
    r"measurability|continuity|decide|native_decide|tauto)(?:\s+only)?\s*\["
)
_NONTRIVIAL_WITNESS_RE = re.compile(
    r"(?:"
    r"\bFin\s+[1-9]\d*\b"
    r"|\bBitString\s+[1-9]\d*\b"
    r"|\bList\.replicate\s+[1-9]\d*\b"
    r"|(?<![A-Za-z0-9_'.])(?:[2-9]|[1-9]\d+)(?![A-Za-z0-9_'.])"
    r"|\[\s*[^\s\]]"
    r"|#\[\s*[^\s\]]"
    r"|\b(?:some|Sum\.inl|Sum\.inr|ProbOracleComp\.query)\b"
    r")"
)


def _strip_tactic_arg_brackets(body: str) -> str:
    """Blank bracketed tactic argument lists (e.g. `simp [P]`, `rw [h]`, `simp only [Q]`) in O(n)."""
    if "[" not in body:
        return body
    chars = list(body)
    n = len(body)
    blanked_until = 0
    for m in _TACTIC_BRACKET_HEAD_RE.finditer(body):
        open_idx = m.end() - 1
        if open_idx < blanked_until:
            continue
        depth = 1
        j = open_idx + 1
        while j < n and depth > 0:
            if body[j] == "[":
                depth += 1
            elif body[j] == "]":
                depth -= 1
            j += 1
        for k in range(open_idx, j):
            if chars[k] != "\n":
                chars[k] = " "
        blanked_until = j
    return "".join(chars)


def _preceding_comment_suggests_nonvacuity(
    raw: str,
    newlines: list[int],
    decl_offset: int,
    prev_decl_end: int,
    spans: list[tuple[int, int]],
    span_ends: list[int],
) -> bool:
    """Check comments/docstrings in the 6 lines immediately preceding an `example` in O(log n)."""
    nl_idx = bisect.bisect_left(newlines, decl_offset)
    win_nl_idx = nl_idx - 7
    line_window_start = (newlines[win_nl_idx] + 1) if win_nl_idx >= 0 else 0
    window_start = max(prev_decl_end, line_window_start, 0)
    idx = bisect.bisect_left(span_ends, window_start)
    while idx < len(spans):
        c_start, c_end = spans[idx]
        if c_start > decl_offset:
            break
        if c_start >= prev_decl_end and c_end >= window_start:
            if _NONVACUOUS_DOC_RE.search(raw[c_start:c_end]):
                return True
        idx += 1
    return False


def _check_toy_nonvacuity_witness(
    rel: str,
    raw: str,
    code: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith(("CslibFrontier/", "CslibFrontierTests/")):
        return []
    findings: list[Finding] = []
    spans: list[tuple[int, int]] | None = None
    span_ends: list[int] | None = None
    prev_decl_end = 0
    for d in decls:
        cur_prev_end = prev_decl_end
        # End of the previous declaration's actual code (excluding trailing comments/docstrings
        # that belong to the *next* declaration).
        prev_decl_end = d.cmd_start + len(code[d.cmd_start:d.cmd_end].rstrip())
        if d.kind not in ("theorem", "lemma", "example"):
            continue
        if not _lines_touched(added_lines, d.decl_line, d.end_line):
            continue
        if d.kind == "example":
            if spans is None:
                spans = comment_spans(raw, code)
                span_ends = [c_end for _, c_end in spans]
            assert span_ends is not None
            if not _preceding_comment_suggests_nonvacuity(
                raw, newlines, d.decl_offset, cur_prev_end, spans, span_ends
            ):
                continue
        else:
            if not _NONVACUOUS_NAME_RE.search(d.name):
                continue
        if d.body_start is None:
            continue
        body = syntax[d.body_start:d.cmd_end]
        # Strip tactic argument brackets (`simp [P]`, `simp []`, `rw [h]`) before scanning both
        # toy witnesses and nontrivial witnesses so `simp []` is never misread as a toy witness.
        stripped_body = _strip_tactic_arg_brackets(body)
        toy_hits = _TOY_WITNESS_RE.findall(stripped_body)
        if not toy_hits:
            continue
        if _NONTRIVIAL_WITNESS_RE.search(stripped_body):
            continue
        label = d.full_name or d.name or "example"
        uniq_toys = ", ".join(dict.fromkeys(_collapse_ws(t) for t in toy_hits[:3]))
        findings.append(
            Finding(
                rule="toy-nonvacuity-witness",
                path=rel,
                line=d.decl_line,
                symbol=label,
                message=(
                    f"non-vacuity witness `{_truncate_text(label)}` appears to instantiate only trivial/0-length "
                    f"values ({uniq_toys})"
                ),
                snippet=_line_snippet(lines, d.decl_line),
            )
        )
    return findings


# --- Rule 8: unexposed-security-game ------------------------------------------------------------

_SECURITY_DEF_SUFFIX_RE = re.compile(r"(?:Game|Experiment|Advantage|Scheme|Protocol)$")


def _check_unexposed_security_game(
    rel: str,
    has_mod: bool,
    lines: list[str],
    decls: list[DeclInfo],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith("CslibFrontier/Crypto/") or not has_mod:
        return []
    findings: list[Finding] = []
    for d in decls:
        if d.kind != "def" or not d.is_public or d.is_exposed:
            continue
        if not _lines_touched(added_lines, d.decl_line, d.sig_end_line):
            continue
        base = d.name.rsplit(".", 1)[-1]
        if not _SECURITY_DEF_SUFFIX_RE.search(base):
            continue
        findings.append(
            Finding(
                rule="unexposed-security-game",
                path=rel,
                line=d.decl_line,
                symbol=d.full_name or d.name,
                message=(
                    f"public def `{d.name}` in a `module`-headed Crypto file lacks `@[expose]` "
                    "(callers cannot unfold its body; add `@[expose]` or verify public interface "
                    "lemmas suffice)"
                ),
                snippet=_line_snippet(lines, d.decl_line),
            )
        )
    return findings


# --- Rule 9: register-result-overclaim ----------------------------------------------------------

_REGISTER_REVIEW_RE = re.compile(
    r"\breview\s*:=\s*\.?(?P<val>agentReviewed|externalAgentReviewed|humanReviewed)\b"
)
_OVERCLAIM_STRICT_GAP_RE = re.compile(
    r"\b(?:TODO|TBD|FIXME)\b"
    r"|\bsorry\b(?!\s*(?:-\s*)?free\b)",
    re.I,
)
_NEGATED_GAP_PREFIX_RE = re.compile(
    r"\b(?:no|zero|without|free\s+of)\s+(?:any\s+)?(?:[\w'`-]+\s+or\s+)?[`'\"]?\Z",
    re.I,
)
# Context-sensitive `partial` / `axiom` gap markers (avoiding mathematical prose like
# "partial function", "partial order", "partial sum", "partial derivative", "partial synchrony",
# "Partial Match", "Axiom of Choice", "Boolean-axiom-free", or "no custom axioms").
_OVERCLAIM_PARTIAL_GAP_RE = re.compile(
    r"\bpartial(?:ly)?\s+(?:formaliz\w*|proof|cover\w*|result|implement\w*|status|version|only)\b"
    r"|\bonly\s+partial(?:ly)?\b",
    re.I,
)
_OVERCLAIM_AXIOM_GAP_RE = re.compile(
    r"\b(?:custom|extra|unproved|unproven|additional|assumed|axiomatized)\s+axioms?\b"
    r"|\b(?:uses?|relies\s+on|depends\s+on|via)\s+(?:an?\s+)?axioms?\b",
    re.I,
)


def _find_overclaim_gap(block_code: str) -> re.Match[str] | None:
    """Find the first non-negated placeholder/gap marker inside a comment-masked registry entry."""
    # Replace escaped `\n`/`\t` inside Lean string literals with equal-length spaces so word
    # boundaries before `TODO`/`sorry` match while preserving exact character offsets.
    scan_text = block_code.replace("\\n", "  ").replace("\\t", "  ")
    for pat in (_OVERCLAIM_STRICT_GAP_RE, _OVERCLAIM_PARTIAL_GAP_RE, _OVERCLAIM_AXIOM_GAP_RE):
        for m in pat.finditer(scan_text):
            prefix = scan_text[max(0, m.start() - 40) : m.start()]
            if _NEGATED_GAP_PREFIX_RE.search(prefix):
                continue
            return m
    return None


def _check_register_result_overclaim(
    rel: str,
    raw: str,
    code: str,
    syntax: str,
    lines: list[str],
    newlines: list[int],
    added_lines: set[int] | None,
) -> list[Finding]:
    if not rel.startswith("CslibFrontierResults/") or rel == "CslibFrontierResults/Registry.lean":
        return []
    if "register_result" not in syntax:
        return []
    try:
        masked_for_reg = _mask_strings_from_masks(code, syntax)
    except ValueError:
        return []
    reg_matches = list(_MASKED_REGISTER_CMD_RE.finditer(masked_for_reg))
    if not reg_matches:
        return []
    all_cmd_starts = command_starts(syntax)
    findings: list[Finding] = []
    for idx, reg_m in enumerate(reg_matches):
        start = reg_m.start()
        next_reg = reg_matches[idx + 1].start() if idx + 1 < len(reg_matches) else len(raw)
        next_cmd_idx = bisect.bisect_right(all_cmd_starts, start)
        next_cmd = all_cmd_starts[next_cmd_idx] if next_cmd_idx < len(all_cmd_starts) else len(raw)
        raw_end = min(next_reg, next_cmd)
        # Trim trailing whitespace/comments (blanked in `code`) so comments immediately preceding
        # the next entry never bleed into this entry's span or gap text.
        block_code = code[start:raw_end].rstrip()
        entry_end = start + len(block_code)
        block_syn = syntax[start:entry_end]
        start_line = _line_of(newlines, start)
        end_line = _line_of(newlines, max(start, entry_end - 1))
        if not _lines_touched(added_lines, start_line, end_line):
            continue
        review_m = _REGISTER_REVIEW_RE.search(block_syn)
        if review_m is None:
            continue
        gap_m = _find_overclaim_gap(block_code)
        if gap_m is None:
            continue
        slug = _truncate_text(_extract_register_slug(code, start) or "")
        gap_line = _line_of(newlines, start + gap_m.start())
        findings.append(
            Finding(
                rule="register-result-overclaim",
                path=rel,
                line=start_line,
                symbol=slug,
                message=(
                    f"`register_result` `{slug}` combines `{_collapse_ws(review_m.group(0))}` with "
                    f"placeholder/gap text `{_truncate_text(gap_m.group(0), 60)}` (line {gap_line})"
                ),
                snippet=_line_snippet(lines, gap_line),
            )
        )
    return findings


# --- Single-file and cross-file scan driver -----------------------------------------------------

def _analyze_single_file(
    task: tuple[str, str, set[int] | None, frozenset[str]],
) -> tuple[list[Finding], list[ValidPredCandidate], list[StructFieldCandidate]]:
    """Run all per-file rules on one Lean source file."""
    rel, raw, added_lines, active_rules = task
    try:
        code, syntax = masks(raw)
    except ValueError:
        return [], [], []
    lines = raw.split("\n")
    newlines = _newline_offsets(raw)
    has_mod = has_module_header(raw)
    decls = _parse_declarations(code, syntax, newlines, has_mod)

    findings: list[Finding] = []
    valid_cands: list[ValidPredCandidate] = []
    field_cands: list[StructFieldCandidate] = []

    if "frozen-domain-ppt" in active_rules:
        findings.extend(_check_frozen_domain_ppt(rel, syntax, lines, newlines, decls, added_lines))
    if "post-adversary-exists" in active_rules:
        findings.extend(_check_post_adversary_exists(rel, syntax, lines, newlines, decls, added_lines))
    if "unguarded-counter-wrap" in active_rules:
        findings.extend(
            _check_unguarded_counter_wrap(rel, raw, syntax, lines, newlines, decls, added_lines)
        )
    need_extents = rel.startswith("CslibFrontier/") and (
        "unused-valid-predicate" in active_rules or "unread-structure-field" in active_rules
    )
    first_pos, last_pos = _token_extents(syntax) if need_extents else ({}, {})
    if "unused-valid-predicate" in active_rules:
        valid_cands = _collect_valid_predicate_candidates(
            rel, first_pos, last_pos, lines, decls, added_lines
        )
    if "unread-structure-field" in active_rules:
        field_cands = _collect_structure_field_candidates(
            rel, syntax, first_pos, last_pos, lines, newlines, decls, added_lines
        )
    if "unguarded-junk-op-in-prop" in active_rules:
        findings.extend(
            _check_unguarded_junk_op_in_prop(rel, syntax, lines, newlines, decls, added_lines)
        )
    if "toy-nonvacuity-witness" in active_rules:
        findings.extend(
            _check_toy_nonvacuity_witness(rel, raw, code, syntax, lines, newlines, decls, added_lines)
        )
    if "unexposed-security-game" in active_rules:
        findings.extend(_check_unexposed_security_game(rel, has_mod, lines, decls, added_lines))
    if "register-result-overclaim" in active_rules:
        findings.extend(
            _check_register_result_overclaim(rel, raw, code, syntax, lines, newlines, added_lines)
        )
    return findings, valid_cands, field_cands


def _scan_file_path_worker(
    args: tuple[str, str, set[int] | None, frozenset[str]],
) -> tuple[list[Finding], list[ValidPredCandidate], list[StructFieldCandidate]]:
    root_str, rel, added_lines, active_rules = args
    path = Path(root_str) / rel
    try:
        raw = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return [], [], []
    return _analyze_single_file((rel, raw, added_lines, active_rules))


def _extract_masked_token_hits(raw: str, token_set: frozenset[str]) -> set[str]:
    """Return subset of `token_set` appearing as identifiers in comment/string-masked `raw`."""
    raw_hits = set(_IDENT_BOUNDARY_RE.findall(raw)) & token_set
    if not raw_hits:
        return set()
    try:
        _, syntax = masks(raw)
    except ValueError:
        return set()
    return set(_IDENT_BOUNDARY_RE.findall(syntax)) & raw_hits


def _cross_file_hits_worker(
    args: tuple[str, list[str], frozenset[str]],
) -> dict[str, set[str]]:
    """Return `{token: {rel_paths_referencing_token}}` for a batch of library files in O(n)."""
    root_str, rels, token_set = args
    if not token_set:
        return {}
    hits: dict[str, set[str]] = defaultdict(set)
    root_path = Path(root_str)
    for rel in rels:
        try:
            raw = (root_path / rel).read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for tok in _extract_masked_token_hits(raw, token_set):
            hits[tok].add(rel)
    return dict(hits)


def _candidates_to_findings(
    valid_cands: list[ValidPredCandidate],
    field_cands: list[StructFieldCandidate],
    token_files: dict[str, set[str]],
) -> list[Finding]:
    """Convert unresolved Rule 4 / Rule 5 candidates into `Finding` records."""
    findings: list[Finding] = []
    for c in valid_cands:
        if not (token_files.get(c.base_name, set()) - {c.path}):
            findings.append(
                Finding(
                    rule="unused-valid-predicate",
                    path=c.path,
                    line=c.line,
                    symbol=c.name,
                    message=(
                        f"validity/well-formedness declaration `{c.name}` has 0 other "
                        "occurrences across scanned library files"
                    ),
                    snippet=c.snippet,
                )
            )
    for c in field_cands:
        if not (token_files.get(c.field_name, set()) - {c.path}):
            findings.append(
                Finding(
                    rule="unread-structure-field",
                    path=c.path,
                    line=c.line,
                    symbol=f"{c.struct_name}.{c.field_name}",
                    message=(
                        f"structure field `{c.struct_name}.{c.field_name}` is never referenced "
                        "outside its structure definition across scanned library files"
                    ),
                    snippet=c.snippet,
                )
            )
    return findings


def _git_show_file(root: Path, cmp_base: str, base_rel: str) -> str | None:
    """Return file contents at `cmp_base:base_rel`, or `None` if unavailable."""
    res = subprocess.run(
        ["git", "show", f"{cmp_base}:{base_rel}"],
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return res.stdout if res.returncode == 0 else None


def _filter_preexisting_candidates(
    root: Path,
    cmp_base: str,
    base_rel_by_path: dict[str, str | None],
    valid_cands: list[ValidPredCandidate],
    field_cands: list[StructFieldCandidate],
) -> tuple[list[ValidPredCandidate], list[StructFieldCandidate]]:
    """Drop Rule 4 / Rule 5 candidates already declared in `base_rel` at `cmp_base`."""
    if not valid_cands and not field_cands:
        return valid_cands, field_cands
    base_decls_cache: dict[str, tuple[set[str], set[tuple[str, str]]]] = {}

    def _load_base_symbols(rel: str) -> tuple[set[str], set[tuple[str, str]]]:
        cached = base_decls_cache.get(rel)
        if cached is not None:
            return cached
        base_rel = base_rel_by_path.get(rel)
        if base_rel is None:
            res: tuple[set[str], set[tuple[str, str]]] = (set(), set())
            base_decls_cache[rel] = res
            return res
        raw = _git_show_file(root, cmp_base, base_rel)
        if raw is None:
            res = (set(), set())
            base_decls_cache[rel] = res
            return res
        try:
            code_base, syn = masks(raw)
        except ValueError:
            res = (set(), set())
            base_decls_cache[rel] = res
            return res
        nls = _newline_offsets(raw)
        decls = _parse_declarations(code_base, syn, nls, has_module_header(raw))
        valid_names: set[str] = set()
        struct_fields: set[tuple[str, str]] = set()
        for d in decls:
            if d.kind in ("def", "abbrev", "structure", "inductive") and d.name:
                valid_names.add(d.name.rsplit(".", 1)[-1])
            if d.kind == "structure" and d.name:
                sname = d.full_name or d.name
                struct_syn = syn[d.decl_offset:d.cmd_end]
                for fname, _, _ in _extract_structure_fields(struct_syn, d.decl_offset, nls):
                    struct_fields.add((sname, fname))
        res = (valid_names, struct_fields)
        base_decls_cache[rel] = res
        return res

    kept_valid = [c for c in valid_cands if c.base_name not in _load_base_symbols(c.path)[0]]
    kept_fields = [
        c for c in field_cands if (c.struct_name, c.field_name) not in _load_base_symbols(c.path)[1]
    ]
    return kept_valid, kept_fields


_PLAIN_ASCII_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_GREP_PATTERN_BATCH_SIZE = 128


def _git_grep_files_for_tokens(
    root: Path,
    tokens: list[str],
    *,
    word_regexp: bool,
) -> list[str] | None:
    """Run NUL-delimited `git grep` over `CslibFrontier/*.lean` using `-f` to avoid `ARG_MAX`.

    Returns matching repo-relative `.lean` paths, or `None` if `git grep` is unavailable or fails.
    """
    if not tokens:
        return []
    matched: set[str] = set()
    for i in range(0, len(tokens), _GREP_PATTERN_BATCH_SIZE):
        batch = tokens[i : i + _GREP_PATTERN_BATCH_SIZE]
        tmp_path: str | None = None
        try:
            with tempfile.NamedTemporaryFile(
                mode="w",
                encoding="utf-8",
                prefix="semantic-advisory-grep-",
                delete=False,
            ) as fh:
                fh.write("\n".join(batch) + "\n")
                tmp_path = fh.name
            cmd = ["git", "grep", "-F", "-l", "-z", "--no-color"]
            if word_regexp:
                cmd.append("-w")
            cmd.extend(["-f", tmp_path, "--", "CslibFrontier/*.lean"])
            res = subprocess.run(
                cmd,
                cwd=root,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        except OSError:
            return None
        finally:
            if tmp_path is not None:
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
        if res.returncode not in (0, 1):
            return None
        for entry in res.stdout.split("\0"):
            if entry and entry.endswith(".lean"):
                matched.add(entry)
    return sorted(matched)


def _all_library_lean_files(root: Path) -> list[str]:
    """Fallback walk of all `CslibFrontier/**/*.lean` files when `git grep` is unavailable."""
    out: list[str] = []
    lib_dir = root / "CslibFrontier"
    if not lib_dir.is_dir():
        return out
    for path in sorted(lib_dir.rglob("*.lean")):
        if not path.is_symlink() and path.is_file():
            out.append(path.relative_to(root).as_posix())
    return out


def _resolve_base_cross_file_candidates(
    root: Path,
    changed_library_rels: list[str],
    valid_cands: list[ValidPredCandidate],
    field_cands: list[StructFieldCandidate],
    *,
    workers: int = DEFAULT_WORKERS,
) -> list[Finding]:
    """Resolve `--base` Rule 4/5 candidates with per-token `git grep -z` and early exit.

    A common short field name like `id` or `to` stops on the very first untouched library file
    that references it in masked syntax instead of scanning all 17,000+ raw grep matches.
    """
    if not valid_cands and not field_cands:
        return []
    # Map each candidate token to the declaring file(s) so we know what constitutes an *external* hit.
    declaring_paths: dict[str, set[str]] = defaultdict(set)
    for c in valid_cands:
        declaring_paths[c.base_name].add(c.path)
    for c in field_cands:
        declaring_paths[c.field_name].add(c.path)

    token_files: dict[str, set[str]] = defaultdict(set)
    # 1. Check changed library files first (already small and hot in cache).
    all_tokens = frozenset(declaring_paths)
    if len(changed_library_rels) > 1:
        for tok, rel_set in _cross_file_hits_worker((str(root), changed_library_rels, all_tokens)).items():
            token_files[tok].update(rel_set)

    # 2. For any token still lacking an external hit, run per-token `git grep -z` with early exit.
    unresolved = [
        tok
        for tok, decl_set in sorted(declaring_paths.items())
        if any(not (token_files.get(tok, set()) - {p}) for p in decl_set)
    ]
    if unresolved and (root / "CslibFrontier").is_dir():
        changed_set = set(changed_library_rels)
        grep_failed = False
        for tok in unresolved:
            # Guard against degenerate/unrepresentable tokens (e.g., embedded newlines).
            if "\n" in tok or "\0" in tok:
                continue
            word_flag = bool(_PLAIN_ASCII_IDENT_RE.match(tok))
            matched_files = _git_grep_files_for_tokens(root, [tok], word_regexp=word_flag)
            if matched_files is None:
                grep_failed = True
                break
            decl_set = declaring_paths[tok]
            tok_only = frozenset({tok})
            for rel in matched_files:
                if rel in changed_set:
                    continue
                if len(decl_set) == 1 and rel in decl_set:
                    continue
                try:
                    raw = (root / rel).read_text(encoding="utf-8", errors="replace")
                except OSError:
                    continue
                if tok in _extract_masked_token_hits(raw, tok_only):
                    token_files[tok].add(rel)
                    # Early exit once every declaring file for `tok` has at least one other caller.
                    if all(bool(token_files[tok] - {p}) for p in decl_set):
                        break
        if grep_failed:
            return _resolve_cross_file_candidates(
                root,
                sorted(set(changed_library_rels) | set(_all_library_lean_files(root))),
                valid_cands,
                field_cands,
                workers=workers,
            )

    return _candidates_to_findings(valid_cands, field_cands, token_files)


def _resolve_cross_file_candidates(
    root: Path,
    library_rels: list[str],
    valid_cands: list[ValidPredCandidate],
    field_cands: list[StructFieldCandidate],
    *,
    workers: int = DEFAULT_WORKERS,
) -> list[Finding]:
    """Eliminate Rule 4 / Rule 5 candidates referenced in any other scanned library file."""
    if not valid_cands and not field_cands:
        return []
    token_set = frozenset({c.base_name for c in valid_cands} | {c.field_name for c in field_cands})
    token_files: dict[str, set[str]] = defaultdict(set)

    if len(library_rels) > 1:
        if len(library_rels) >= PARALLEL_THRESHOLD and workers > 1:
            chunk_size = max(64, (len(library_rels) + workers * 2 - 1) // (workers * 2))
            batches = [
                (str(root), library_rels[i : i + chunk_size], token_set)
                for i in range(0, len(library_rels), chunk_size)
            ]
            with ProcessPoolExecutor(max_workers=workers, mp_context=_mp_context()) as pool:
                for batch_hits in pool.map(_cross_file_hits_worker, batches):
                    for tok, rel_set in batch_hits.items():
                        token_files[tok].update(rel_set)
        else:
            for tok, rel_set in _cross_file_hits_worker((str(root), library_rels, token_set)).items():
                token_files[tok].update(rel_set)

    return _candidates_to_findings(valid_cands, field_cands, token_files)


def _added_lines_for_file(root: Path, cmp_base: str, rel: str, base_rel: str | None) -> set[int] | None:
    """Return 1-based added/modified line numbers in `rel`, or `None` if the file is newly added."""
    if base_rel is None:
        return None
    if base_rel == rel:
        diff = subprocess.run(
            ["git", "diff", "--no-ext-diff", "-U0", cmp_base, "--", rel],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    else:
        diff = subprocess.run(
            ["git", "diff", "--no-ext-diff", "-U0", "-M", cmp_base, "--", base_rel, rel],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    if diff.returncode != 0:
        return None
    added: set[int] = set()
    for _, _, new_start, new_count in _parse_git_hunks(diff.stdout):
        if new_count > 0:
            added.update(range(new_start, new_start + new_count))
    return added


def scan_texts(
    files: dict[str, str],
    *,
    added_lines_by_file: dict[str, set[int] | None] | None = None,
    rules: frozenset[str] = frozenset(ALL_RULES),
) -> list[Finding]:
    """In-memory scan helper for tests and direct callers."""
    added_map = added_lines_by_file or {}
    findings: list[Finding] = []
    valid_cands: list[ValidPredCandidate] = []
    field_cands: list[StructFieldCandidate] = []
    library_texts: dict[str, str] = {}

    for rel in sorted(files):
        raw = files[rel]
        added = added_map.get(rel, None)
        f_list, v_cands, sf_cands = _analyze_single_file((rel, raw, added, rules))
        findings.extend(f_list)
        valid_cands.extend(v_cands)
        field_cands.extend(sf_cands)
        if rel.startswith("CslibFrontier/"):
            library_texts[rel] = raw

    if (valid_cands or field_cands) and library_texts:
        token_set = frozenset({c.base_name for c in valid_cands} | {c.field_name for c in field_cands})
        token_files: dict[str, set[str]] = defaultdict(set)
        for rel, raw in library_texts.items():
            for tok in _extract_masked_token_hits(raw, token_set):
                token_files[tok].add(rel)
        findings.extend(_candidates_to_findings(valid_cands, field_cands, token_files))

    findings.sort(key=lambda f: (ALL_RULES.index(f.rule), f.path, f.line, f.symbol))
    return findings


def scan_repository(
    root: Path,
    *,
    base: str | None = "origin/main",
    scan_all: bool = False,
    rules: frozenset[str] = frozenset(ALL_RULES),
    workers: int = DEFAULT_WORKERS,
) -> tuple[list[Finding], int]:
    """Scan either changed `.lean` files vs `base` or the entire repository (`scan_all=True`)."""
    file_tasks: list[tuple[str, str, set[int] | None, frozenset[str]]] = []
    library_rels: list[str] = []
    cmp_base: str | None = None
    base_rel_by_path: dict[str, str | None] = {}

    if scan_all:
        scan_dirs = ["CslibFrontier", "CslibFrontierResults"]
        if "toy-nonvacuity-witness" in rules:
            scan_dirs.append("CslibFrontierTests")
        for dirname in scan_dirs:
            base_dir = root / dirname
            if not base_dir.is_dir():
                continue
            for path in sorted(base_dir.rglob("*.lean")):
                if path.is_symlink() or not path.is_file():
                    continue
                rel = path.relative_to(root).as_posix()
                file_tasks.append((str(root), rel, None, rules))
                if rel.startswith("CslibFrontier/"):
                    library_rels.append(rel)
    else:
        assert base is not None
        cmp_base = comparison_base(root, base)
        changed = changed_lean_files(root, cmp_base)
        for rel, base_rel in changed:
            if not rel.startswith(("CslibFrontier/", "CslibFrontierResults/", "CslibFrontierTests/")):
                continue
            path = root / rel
            if path.is_symlink() or not path.is_file():
                continue
            added = _added_lines_for_file(root, cmp_base, rel, base_rel)
            if added is not None and not added:
                continue
            base_rel_by_path[rel] = base_rel
            file_tasks.append((str(root), rel, added, rules))
            if rel.startswith("CslibFrontier/"):
                library_rels.append(rel)

    if not file_tasks:
        return [], 0

    findings: list[Finding] = []
    valid_cands: list[ValidPredCandidate] = []
    field_cands: list[StructFieldCandidate] = []

    if len(file_tasks) >= PARALLEL_THRESHOLD and workers > 1:
        with ProcessPoolExecutor(max_workers=workers, mp_context=_mp_context()) as pool:
            for f_list, v_cands, sf_cands in pool.map(_scan_file_path_worker, file_tasks, chunksize=32):
                findings.extend(f_list)
                valid_cands.extend(v_cands)
                field_cands.extend(sf_cands)
    else:
        for task in file_tasks:
            f_list, v_cands, sf_cands = _scan_file_path_worker(task)
            findings.extend(f_list)
            valid_cands.extend(v_cands)
            field_cands.extend(sf_cands)

    if not scan_all and cmp_base is not None and (valid_cands or field_cands):
        valid_cands, field_cands = _filter_preexisting_candidates(
            root, cmp_base, base_rel_by_path, valid_cands, field_cands
        )
        if valid_cands or field_cands:
            findings.extend(
                _resolve_base_cross_file_candidates(
                    root, library_rels, valid_cands, field_cands, workers=workers
                )
            )
    else:
        findings.extend(
            _resolve_cross_file_candidates(
                root, library_rels, valid_cands, field_cands, workers=workers
            )
        )
    findings.sort(key=lambda f: (ALL_RULES.index(f.rule), f.path, f.line, f.symbol))
    return findings, len(file_tasks)


# --- Formatting and CLI -------------------------------------------------------------------------

def _md_escape_cell(text: str) -> str:
    """Escape backslashes before pipes for a single-line GitHub-Flavored Markdown table cell."""
    return _collapse_ws(text).replace("\\", "\\\\").replace("|", "\\|")


def _md_escape_detail(text: str, max_len: int = 240) -> str:
    """Escape untrusted message text for a GFM table cell, blocking pipes, Markdown, and HTML."""
    s = _truncate_text(text, max_len=max_len)
    s = s.replace("\\", "\\\\")
    s = s.replace("|", "\\|")
    s = s.replace("`", "\\`")
    s = s.replace("<", "&lt;").replace(">", "&gt;")
    s = s.replace("[", "\\[").replace("]", "\\]")
    s = s.replace("*", "\\*").replace("_", "\\_")
    return s


def _md_inline_code(text: str) -> str:
    """Wrap sanitized single-line text in an inline-code span safe inside a Markdown table cell."""
    clean = _md_escape_cell(text)
    max_ticks = 0
    cur = 0
    for ch in clean:
        if ch == "`":
            cur += 1
            if cur > max_ticks:
                max_ticks = cur
        else:
            cur = 0
    fence = "`" * (max_ticks + 1)
    if clean.startswith("`") or clean.endswith("`"):
        return f"{fence} {clean} {fence}"
    return f"{fence}{clean}{fence}"


def format_markdown(findings: list[Finding], files_scanned: int, max_rows: int = 30) -> str:
    """Render a concise Markdown summary for GitHub Actions job summaries."""
    counts = Counter(f.rule for f in findings)
    lines = [
        f"### {TITLE} (advisory)",
        "",
        f"Scanned {files_scanned:,} Lean file(s) and found **{len(findings)}** semantic "
        "faithfulness advisory notice(s) across "
        f"{len(counts)} rule(s). These notices are advisory only and never fail CI; "
        "inspect flagged declarations to confirm the formalization matches its intended semantics.",
        "",
        "| Rule | Count | Signal |",
        "| --- | ---: | --- |",
    ]
    for rule in ALL_RULES:
        if counts[rule]:
            lines.append(f"| `{rule}` | {counts[rule]} | {RULE_SUMMARIES[rule]} |")
    lines += [
        "",
        "| Location | Rule | Detail |",
        "| --- | --- | --- |",
    ]
    for f in findings[:max_rows]:
        loc = _md_inline_code(f"{f.path}:{f.line}")
        detail = _md_escape_detail(f.message)
        lines.append(f"| {loc} | `{f.rule}` | {detail} |")
    if len(findings) > max_rows:
        lines.append("")
        lines.append(f"Showing first {max_rows} of {len(findings)} notice(s).")
    return "\n".join(lines) + "\n"


def format_stats(findings: list[Finding], files_scanned: int, samples_per_rule: int = 5) -> str:
    """Render per-rule hit counts and sample matches."""
    by_rule: dict[str, list[Finding]] = defaultdict(list)
    for f in findings:
        by_rule[f.rule].append(f)
    lines = [
        f"Semantic advisory scan: {files_scanned:,} file(s), {len(findings):,} total finding(s)",
        "",
        "Per-rule counts:",
    ]
    for rule in ALL_RULES:
        hits = by_rule[rule]
        lines.append(f"  {rule:28s} {len(hits):6d}  ({RULE_SUMMARIES[rule]})")
    for rule in ALL_RULES:
        hits = by_rule[rule]
        if not hits:
            continue
        lines.append("")
        lines.append(f"=== {rule} ({len(hits)} hit(s), showing up to {samples_per_rule}) ===")
        for f in hits[:samples_per_rule]:
            snip = f" | {_collapse_ws(f.snippet)}" if f.snippet else ""
            lines.append(
                f"  {_collapse_ws(f.path)}:{f.line} [{_collapse_ws(f.symbol)}] "
                f"{_collapse_ws(f.message)}{snip}"
            )
    return "\n".join(lines) + "\n"


def emit_github_notices(findings: list[Finding], limit: int = DEFAULT_NOTICE_LIMIT) -> list[str]:
    """Format GitHub Actions `::notice` workflow commands."""
    out: list[str] = []
    for f in findings[:limit]:
        file_prop = escape_github(_collapse_ws(f.path), prop=True)
        title_prop = escape_github(f"Semantic advisory: {f.rule}", prop=True)
        msg = escape_github(f"[{f.rule}] {_collapse_ws(f.message)}")
        out.append(f"::notice file={file_prop},line={f.line},title={title_prop}::{msg}")
    if len(findings) > limit:
        extra = len(findings) - limit
        out.append(
            f"::notice title={escape_github(TITLE, prop=True)}::"
            f"{extra} additional semantic advisory notice(s) omitted; see job summary."
        )
    return out


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument(
        "--base",
        default="origin/main",
        help="comparison ref for diff-scoped scan (default: origin/main)",
    )
    scope.add_argument(
        "--all",
        action="store_true",
        help="scan all Lean files under CslibFrontier/, CslibFrontierResults/, and CslibFrontierTests/",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root")
    parser.add_argument(
        "--rule",
        action="append",
        choices=ALL_RULES,
        default=None,
        help="restrict scan to specific rule(s) (repeatable)",
    )
    parser.add_argument(
        "--stats",
        action="store_true",
        help="print per-rule hit counts and top sample matches",
    )
    parser.add_argument(
        "--samples",
        type=int,
        default=5,
        help="number of sample matches per rule for --stats (default: 5)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="emit machine-readable JSON output to stdout",
    )
    parser.add_argument(
        "--github",
        action="store_true",
        help="emit GitHub Actions ::notice annotations and write Markdown summary",
    )
    parser.add_argument(
        "--summary-file",
        type=Path,
        default=None,
        help="write Markdown summary to this file (in addition to $GITHUB_STEP_SUMMARY with --github)",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=DEFAULT_NOTICE_LIMIT,
        help=f"maximum ::notice annotations emitted with --github (default: {DEFAULT_NOTICE_LIMIT})",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=DEFAULT_WORKERS,
        help=f"worker processes for large scans (default: {DEFAULT_WORKERS})",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="exit 1 if any findings are reported (default: exit 0, advisory only)",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.limit < 0:
        parser.error("--limit must be non-negative")
    if args.samples < 0:
        parser.error("--samples must be non-negative")
    if args.workers < 1:
        parser.error("--workers must be at least 1")
    active_rules = frozenset(args.rule) if args.rule else frozenset(ALL_RULES)
    root = args.root.resolve()

    findings, files_scanned = scan_repository(
        root,
        base=None if args.all else args.base,
        scan_all=args.all,
        rules=active_rules,
        workers=args.workers,
    )

    if args.json:
        counts = {rule: 0 for rule in ALL_RULES if rule in active_rules}
        for f in findings:
            counts[f.rule] = counts.get(f.rule, 0) + 1
        payload = {
            "files_scanned": files_scanned,
            "total_findings": len(findings),
            "counts": counts,
            "findings": [f.to_dict() for f in findings],
        }
        print(json.dumps(payload, indent=2))
    elif args.stats:
        print(format_stats(findings, files_scanned, samples_per_rule=args.samples), end="")
    else:
        if not findings:
            print(f"No semantic faithfulness advisories ({files_scanned} Lean file(s) scanned).")
        else:
            for f in findings:
                line_text = f"{_collapse_ws(f.path)}:{f.line}: [{f.rule}] {_collapse_ws(f.message)}"
                if args.github:
                    print("  " + escape_github(line_text))
                else:
                    print(line_text)

    if findings and (args.github or args.summary_file is not None):
        md = format_markdown(findings, files_scanned)
        if args.summary_file is not None:
            args.summary_file.parent.mkdir(parents=True, exist_ok=True)
            with args.summary_file.open("a", encoding="utf-8") as fh:
                fh.write("\n" + md)
        if args.github:
            step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            if step_summary:
                with Path(step_summary).open("a", encoding="utf-8") as fh:
                    fh.write("\n" + md)
            if not args.json:
                for notice in emit_github_notices(findings, limit=args.limit):
                    print(notice)

    return 1 if (args.strict and findings) else 0


if __name__ == "__main__":
    raise SystemExit(main())
