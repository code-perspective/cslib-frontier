"""Select expensive CI jobs from the complete diff of the checked-out event revision.

Pull requests confined to allowlisted prose, non-Lean manual Markdown, website/CI files, or
verified source-only Python scripts skip `lean-checks`; merge groups still run it. Origin and
Lean-fixture tooling suites skip on PR and merge-group diffs confined to unaffected paths.
Unknown, empty, forced, or push/manual events fail closed.
"""

import json
import os
from pathlib import Path
import re
import subprocess

_WEB_ONLY_PATHS = frozenset({
    "docbuild/404.html",
    "docbuild/api-content.js",
    "scripts/check_docs.py",
    "scripts/test_check_docs.py",
    "scripts/site_pages.py",
    "scripts/site_search.py",
    "scripts/site_shell.py",
    "scripts/site_workflows.py",
    "scripts/test_site_shell.py",
    "scripts/check_site_browser.py",
    "scripts/test_check_site_browser.py",
    "scripts/test_packed_api_browser.py",
})
_WEB_TOOL_PATH_RE = re.compile(
    r"tools/(?:class_inclusions|maps|playground|stats|viz)"
    r"(?:/(?!\.\.?(?:/|\Z))[A-Za-z0-9._-]+)+"
)
_WEB_WORKFLOW_PATH_RE = re.compile(
    r"\.github/workflows/(?:class_inclusions|maps|playground|viz|stats|docs|site-smoke)\.yml"
)

# Manual Markdown pages read by compiled `lean-checks` audits (keep `lean=True`).
_LEAN_CHECKED_MANUAL_PATHS = frozenset({
    "manual/programs-crypto-and-probability/assumptions.md",
})

# Top-level pure-Python scripts and unit tests verified not to be executed or transitively
# imported by `lean-checks`, `cache-origin-checks`, or any `outputs.tooling`-gated step in
# `.github/workflows/lean_action_ci.yml` (enforced by AST closure test in `test_select_checks.py`).
# `source-checks` still runs `scripts/ci/run_python_tests.py` and all source audits unconditionally.
_SOURCE_ONLY_SCRIPT_PATHS = frozenset({
    "scripts/audit_packet.py",
    "scripts/audit_queries.py",
    "scripts/branch_cleanup.py",
    "scripts/build_operator_manual.py",
    "scripts/bump_next.py",
    "scripts/check_bib_sources.py",
    "scripts/check_foundations_layering.py",
    "scripts/check_game_spelling.py",
    "scripts/check_hub_impact.py",
    "scripts/check_negative_witnesses.py",
    "scripts/check_operator_manual.py",
    "scripts/check_pin.py",
    "scripts/check_quality_pass.py",
    "scripts/check_restack.py",
    "scripts/check_semantic_advisory.py",
    "scripts/check_single_def_vectors.py",
    "scripts/check_timem.py",
    "scripts/check_vm_map_count.py",
    "scripts/cslib_check.py",
    "scripts/gh_records.py",
    "scripts/mathlib_canary.py",
    "scripts/merge_driver.py",
    "scripts/out_of_order_moments.py",
    "scripts/pr_coach.py",
    "scripts/pr_preflight.py",
    "scripts/proof_copies.py",
    "scripts/queue_depends.py",
    "scripts/queue_freeze.py",
    "scripts/queue_pr.py",
    "scripts/queue_status.py",
    "scripts/resolve_aggregate_conflict.py",
    "scripts/resolve_assumptions_conflict.py",
    "scripts/resolve_bib_conflict.py",
    "scripts/resolve_sources_conflict.py",
    "scripts/resolve_witnesses_conflict.py",
    "scripts/restack_mechanical.py",
    "scripts/review_pr.py",
    "scripts/satlib_bench.py",
    "scripts/shake_report.py",
    "scripts/sources_format.py",
    "scripts/stale_notices.py",
    "scripts/tender_report.py",
    "scripts/test_audit_packet.py",
    "scripts/test_branch_cleanup.py",
    "scripts/test_bump_next.py",
    "scripts/test_cache_bootstrap.py",
    "scripts/test_cache_kill_switch.py",
    "scripts/test_cache_origin_operations.py",
    "scripts/test_cache_setup.py",
    "scripts/test_cancel_stale_merge_groups.py",
    "scripts/test_check_bib_sources.py",
    "scripts/test_check_changed_files.py",
    "scripts/test_check_encoding_readability.py",
    "scripts/test_check_foundations_layering.py",
    "scripts/test_check_game_spelling.py",
    "scripts/test_check_hub_impact.py",
    "scripts/test_check_hygiene.py",
    "scripts/test_check_negative_witnesses.py",
    "scripts/test_check_pin.py",
    "scripts/test_check_pr_names.py",
    "scripts/test_check_progress.py",
    "scripts/test_check_quality_pass.py",
    "scripts/test_check_restack.py",
    "scripts/test_check_root_namespaces.py",
    "scripts/test_check_semantic_advisory.py",
    "scripts/test_check_single_def_vectors.py",
    "scripts/test_check_timem.py",
    "scripts/test_check_vm_map_count.py",
    "scripts/test_cold_cache_gate.py",
    "scripts/test_cslib_check.py",
    "scripts/test_gh_records.py",
    "scripts/test_guide_cache.py",
    "scripts/test_guide_generation.py",
    "scripts/test_guide_selection.py",
    "scripts/test_lake_volume.py",
    "scripts/test_mathlib_cache.py",
    "scripts/test_mathlib_canary.py",
    "scripts/test_pr_coach.py",
    "scripts/test_pr_preflight.py",
    "scripts/test_prepare_runner.py",
    "scripts/test_proof_copies.py",
    "scripts/test_proof_lengths.py",
    "scripts/test_prune_lake_caches.py",
    "scripts/test_queue_depends.py",
    "scripts/test_queue_freeze.py",
    "scripts/test_queue_pr.py",
    "scripts/test_queue_status.py",
    "scripts/test_ranged_artifact.py",
    "scripts/test_resolve_aggregate_conflict.py",
    "scripts/test_resolve_assumptions_conflict.py",
    "scripts/test_resolve_bib_conflict.py",
    "scripts/test_resolve_sources_conflict.py",
    "scripts/test_resolve_witnesses_conflict.py",
    "scripts/test_restack_mechanical.py",
    "scripts/test_review_pr.py",
    "scripts/test_run_post_build.py",
    "scripts/test_run_python_tests.py",
    "scripts/test_runner_disk.py",
    "scripts/test_satlib_bench.py",
    "scripts/test_shake_report.py",
    "scripts/test_sources_format.py",
    "scripts/test_stale_notices.py",
    "scripts/test_tender_report.py",
    "scripts/test_tools_hardening.py",
    "scripts/test_upstream.py",
    "scripts/test_upstream_plan.py",
    "scripts/test_upstream_sync.py",
    "scripts/test_validate_bump.py",
    "scripts/test_workflow_hardening.py",
    "scripts/test_worktree.py",
    "scripts/upstream_sync.py",
    "scripts/validate_bump.py",
})


_SUBTREE_AGENTS_RE = re.compile(r"CslibFrontier/(?:[A-Za-z_][A-Za-z0-9_]*/)+AGENTS\.md")


def is_subtree_agents_md(path: str) -> bool:
    """Whether `path` is a subtree `CslibFrontier/<Area>/.../AGENTS.md` guide."""
    return _SUBTREE_AGENTS_RE.fullmatch(path) is not None


def is_bib_path(path: str) -> bool:
    """Whether `path` is `references.bib` or a flat `bib/<name>.bib` shard."""
    if path == "references.bib":
        return True
    if not (path.startswith("bib/") and path.endswith(".bib")):
        return False
    name = path[4:]
    return "/" not in name and name not in {".bib", "..bib"} and not name.startswith(".")


# Root metadata/legal files validated by `source-checks` (never `lean-checks`), kept
# separate from `prose_path` so local `quick_check.py` still routes `CITATION.cff` through
# `check_docs.py --config-only`.
_ROOT_METADATA_PROSE_PATHS = frozenset({
    "CITATION.cff",
    "NOTICE",
    "LICENSE",
    "CLAUDE.md",
})


def prose_path(path: str) -> bool:
    """Markdown maintained as prose, outside the compiled registries and Guide."""
    return (path in {"AGENTS.md", "README.md", "CONTRIBUTING.md", "ROADMAP.md"}
            or re.fullmatch(r"(policy|roadmap|results)/[^/]+\.md", path) is not None
            or is_subtree_agents_md(path))


def root_metadata_prose_path(path: str) -> bool:
    """Root metadata/legal files validated by `source-checks` without requiring `lean-checks`."""
    return path in _ROOT_METADATA_PROSE_PATHS


def manual_markdown_path(path: str) -> bool:
    """Markdown pages under `manual/` (excluding `manual/**/data/*` code and fixtures)."""
    return re.fullmatch(
        r"manual/(?:(?!data/)[a-z][a-z0-9-]*/)?[A-Za-z0-9_-]+\.md", path) is not None


def manual_prose_path(path: str) -> bool:
    """Manual Markdown pages not consumed by compiled `lean-checks` audits."""
    return manual_markdown_path(path) and path not in _LEAN_CHECKED_MANUAL_PATHS


def source_only_script_path(path: str) -> bool:
    """Pure-Python scripts and unit tests disjoint from `lean-checks` and `cache-origin-checks`."""
    if ".." in path or path.lower().endswith(".lean"):
        return False
    return path in _SOURCE_ONLY_SCRIPT_PATHS


# A Lean source of the library or of a test or results library.
LEAN_SOURCE = re.compile(r"CslibFrontier(?:Tests|Results)?(?:/[^/]+)*\.lean")


def web_only_path(path: str) -> bool:
    """Non-Lean website, subsite tooling, and site-workflow files (never `*.lean` or `..`).

    Verified in `.github/workflows/lean_action_ci.yml` not to be executed or imported by
    `lean-checks`, `cache-origin-checks`, or any `outputs.tooling`-gated test step; `source-checks`
    still runs `scripts/test_*.py` and `scripts/check_docs.py --config-only` unconditionally.
    """
    if ".." in path or path.lower().endswith(".lean"):
        return False
    return (path in _WEB_ONLY_PATHS
            or _WEB_TOOL_PATH_RE.fullmatch(path) is not None
            or _WEB_WORKFLOW_PATH_RE.fullmatch(path) is not None)


def classify(event: str, paths: list[str]) -> tuple[bool, bool, bool]:
    """Return whether to run Lean, the origin suite, and Lean-side Python tooling unit tests.

    On `pull_request`, diffs confined to `prose_path`, `manual_prose_path`, `web_only_path`, or
    `source_only_script_path` skip `lean`; `merge_group` still runs `lean`. Unknown, empty,
    forced, or push/manual changes enable all three (fail-closed).
    """
    if not paths or event not in {"pull_request", "merge_group"}:
        return True, True, True
    lean_unaffected = all(
        prose_path(path) or root_metadata_prose_path(path) or manual_prose_path(path)
        or web_only_path(path) or source_only_script_path(path)
        for path in paths)
    origin_unaffected = all(
        prose_path(path) or root_metadata_prose_path(path) or web_only_path(path)
        or source_only_script_path(path) or is_bib_path(path)
        or manual_markdown_path(path) or LEAN_SOURCE.fullmatch(path)
        for path in paths)
    tooling_unaffected = origin_unaffected and "CslibFrontierResults/Registry.lean" not in paths
    return (event != "pull_request" or not lean_unaffected,
            not origin_unaffected,
            not tooling_unaffected)


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args])


def event_paths(event: str, payload: dict, sha: str) -> list[str]:
    if git("rev-parse", "HEAD").decode().strip() != sha:
        raise ValueError("checkout differs from event SHA")
    if event == "pull_request":
        parents = git("show", "-s", "--format=%P", sha).decode().split()
        if len(parents) != 2 or parents[1] != payload["pull_request"]["head"]["sha"]:
            raise ValueError("pull request merge parents do not match the event")
        base = parents[0]
    else:
        group = payload["merge_group"]
        base = group["base_sha"]
        if group["head_sha"] != sha or not re.fullmatch("[0-9a-f]{40}", base):
            raise ValueError("invalid merge group range")
        if subprocess.run(["git", "cat-file", "-e", f"{base}^{{commit}}"],
                          stderr=subprocess.DEVNULL).returncode:
            git("fetch", "--no-tags", "--depth=1", "origin", base)
    diff = git("diff", "--no-renames", "--name-only", "-z", base, sha, "--")
    return [os.fsdecode(path) for path in diff.split(b"\0") if path]


def main() -> None:
    event = os.environ["GITHUB_EVENT_NAME"]
    paths = []
    if event in {"pull_request", "merge_group"} and os.getenv("FORCE_FULL_CI") not in {"1", "true"}:
        try:
            payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
            paths = event_paths(event, payload, os.environ["GITHUB_SHA"])
        except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
            print(f"Full validation because the comparison is unavailable: {error}")
    lean, origin, tooling = classify(event, paths)
    print(f"{len(paths)} changed paths; Lean: {lean}; HTTP cache origin: {origin}; "
          f"Lean tooling tests: {tooling}")
    with open(os.environ["GITHUB_OUTPUT"], "a") as output:
        print(f"lean={str(lean).lower()}\norigin={str(origin).lower()}\n"
              f"tooling={str(tooling).lower()}", file=output)


if __name__ == "__main__":
    main()
