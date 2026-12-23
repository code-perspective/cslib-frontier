"""`scripts/full_check.py` mirrors CI's source and Lean jobs, and its runner reports each step.

The parity test reads `.github/workflows/lean_action_ci.yml` as text (CI's Python has no YAML
library) and fails closed. Every named `source-checks` and `lean-checks` step must be mirrored by
`full_check.STEPS`, run by `scripts/check.sh` before the cache bootstrap (`PREFLIGHT`), or listed in
`CI_ONLY`. The `run` script of a mirrored or preflight step may contain only its local commands, in
order, and the lines in `PLUMBING` (`set -e` and the computation of `BASE`), which the local run
replaces by the merge base of `--base`; any other line is reported. So is a step key the local run
does not reproduce (anything outside `MIRRORED_KEYS`, such as `shell`, `continue-on-error` or
`timeout-minutes`), a working directory or literal environment that differs from CI's, an
environment value taken from GitHub context other than `CONTEXT_ENV`, a job-level `defaults` or
literal `env`, and mirrored steps out of order within either CI job. Local checks run unconditionally.
The tests below pin which steps CI may gate and the corresponding event conditions.
`ParityProblemTests` mutates the workflow to check that each kind
of drift is reported. Separate aggregator tests require both jobs to succeed and check that its
publication output is forwarded from `lean-checks`.
"""

import ast
import contextlib
from dataclasses import dataclass
import importlib.util
import io
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("full_check", Path(__file__).with_name("full_check.py"))
full = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = full
SPEC.loader.exec_module(full)
RUNNER_SPEC = importlib.util.spec_from_file_location(
    "run_python_tests", Path(__file__).parent / "ci" / "run_python_tests.py"
)
run_python_tests = importlib.util.module_from_spec(RUNNER_SPEC)
sys.modules[RUNNER_SPEC.name] = run_python_tests
RUNNER_SPEC.loader.exec_module(run_python_tests)
REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
WORKFLOW = REPO / ".github/workflows/lean_action_ci.yml"
EXECUTION_JOBS = ("source-checks", "lean-checks")
ADVISORY_JOBS = ("pr-notices",)
CHECKED_JOBS = EXECUTION_JOBS + ADVISORY_JOBS
AGGREGATOR_JOB = "ci-checks"
SOURCE_CHECK_NAMES = frozenset({
    "Test Python tooling",
    "Operator manual links and excerpts",
    "Source hygiene",
    "New-file line-count limit",
    "Bibliography cross-index",
    "Forbid TimeM",
    "Encoding readability ratchet (changed modules)",
    "Encoding readability report",
    "Root namespace ratchet (changed modules)",
    "Root namespace report",
    "Hardness assumptions locator ratchet",
    "Reduction witness gap ratchet",
    "Foundations layering ratchet",
    "Documentation pins",
    "Documentation pins (bump/next)",
    "Dependency pins follow upstream cslib",
    "bump/next accepts only Lean repairs",
    "Playground Lean declaration links",
    "Website tests that read the library",
})
PR_NOTICE_NAMES = frozenset({
    "Repeated-proof-block notice (advisory)",
    "Long-proof notice (advisory)",
    "High-fan-in module impact (advisory)",
    "Semantic faithfulness notices (advisory)",
    "PR description names (advisory)",
    "Quality pass notice (advisory)",
    "PR title",
})
# The only `run` lines of a mirrored step that the local run does not repeat: they compute CI's
# base commit, which `full_check.py` passes as `BASE` instead.
PLUMBING = frozenset({
    "set -e",
    "BASE=$(bash scripts/ci/comparison_base.sh)",
})
# Every other mirrored step runs unconditionally, except PR ratchets using --base.
CONDITIONS = {
    "Documentation pins": "!(github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/bump/next') && "
                          "!(github.event_name == 'pull_request' && github.base_ref == 'bump/next')",
    "lake build": "github.event_name != 'merge_group' && "
                  "steps.sig-fastlane-certify.outputs.certified != 'true'",
    "lake lint": "github.event_name == 'workflow_dispatch'",
    "Post-build audits": "${{ !cancelled() && (steps.build.outcome == 'success' || "
                         "steps.build-fail-fast.outcome == 'success') }}",
    **dict.fromkeys((
        "Test Lake build handoff reuse", "Test real Lake interrupt cleanup",
        "Test real Lake cache publication staging", "Test post-build Python tooling",
        "Test command-line tools", "Test import generation with custom source directories",
    ), "needs.select-checks.outputs.tooling == 'true'"),
}
MIRRORED_KEYS = frozenset({"name", "run", "working-directory", "env", "if", "id"})
# Environment a mirrored step may take from GitHub context: CI's base commit, replaced by `BASE`.
CONTEXT_ENV = frozenset({"RECORDED_BASE"})
STEP_KEY = re.compile(r"      (- |  )([A-Za-z-]+):(?: (.*))?$")  # a step key, indented 8


def unquote(value: str) -> str:
    value = value.strip()
    if len(value) > 1 and value[0] == value[-1] and value[0] in "'\"":
        return value[1:-1]
    return value


def job_lines(text: str, job: str) -> list[str]:
    """The lines of `job`, from its key to the next job."""
    lines = text.splitlines()
    start = lines.index(f"  {job}:")
    end = next((i for i in range(start + 1, len(lines))
                if re.match(r"  \S", lines[i])), len(lines))
    return lines[start:end]


def job_steps(text: str, job: str) -> list[dict]:
    """The steps of `job`, each a dict of its top-level keys (`with` and `env` as raw lines).

    Handles the forms this workflow uses: plain or quoted scalars and `|`/`>` block scalars. A line
    that is neither a step key nor indented deeper than one (inside a block scalar) raises
    `ValueError`, so a misindented key cannot be absorbed into the previous step."""
    lines = job_lines(text, job)
    steps: list[dict] = []
    folded: set[tuple[int, str]] = set()  # (step index, key) of `>` block scalars
    current: dict | None = None
    key = None
    for line in lines[lines.index("    steps:") + 1:]:
        if not line.strip() or line.lstrip().startswith("#"):
            if key and current is not None and isinstance(current.get(key), list):
                current[key].append("")
            continue
        match = STEP_KEY.match(line)
        if match:
            if match[1] == "- ":
                current = {}
                steps.append(current)
            key, value = match[2], (match[3] or "")
            current[key] = [] if value.strip() in ("|", "|-", ">", ">-", "") else unquote(value)
            if value.strip().startswith(">"):
                folded.add((len(steps) - 1, key))
            continue
        if (current is None or key is None or not isinstance(current.get(key), list)
                or len(line) - len(line.lstrip()) <= 8):
            raise ValueError(f"unparsed workflow line: {line!r}")
        current[key].append(line.strip())
    for index, step in enumerate(steps):
        for name, value in step.items():
            if isinstance(value, list) and name != "env":
                step[name] = (" " if (index, name) in folded else "\n").join(value).strip()
    return steps


def script_lines(run: str) -> tuple[str, ...]:
    """The lines of a `run` script other than blank lines and `PLUMBING`."""
    return tuple(line.strip() for line in run.splitlines()
                 if line.strip() and line.strip() not in PLUMBING)


def literal_env(lines: list[str]) -> dict[str, str]:
    env = {}
    for line in lines:
        name, _, value = line.partition(":")
        if line and "${{" not in value:
            env[name.strip()] = unquote(value)
    return env


def header_problems(lines: list[str], job: str) -> list[str]:
    """Job-level settings that would change how CI runs the mirrored steps."""
    problems, section = [], None
    for line in lines[1:lines.index("    steps:")]:
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if re.match(r"    \S", line):
            section = line.strip().split(":", 1)[0]
            if section == "defaults":
                problems.append(f"{job} sets job-level `defaults`, which the local run does not "
                                "reproduce")
        elif section == "env" and "${{" not in line:
            problems.append(f"{job} sets job-level `env` {line.strip()!r}, which the local run "
                            "does not reproduce")
    return problems


def parity_problems(text: str) -> list[str]:
    """Each way the source, Lean and advisory jobs of workflow `text` differ from the local check."""
    problems = []
    steps_by_job = {job: job_steps(text, job) for job in CHECKED_JOBS}
    for job in EXECUTION_JOBS:
        problems.extend(header_problems(job_lines(text, job), job))
    steps = [step for job in CHECKED_JOBS for step in steps_by_job[job]]
    for step in steps:
        if "name" not in step and "run" in step:
            problems.append(f"an unnamed `run` step ({step['run'].splitlines()[0]!r}) cannot be "
                            "classified; name it")
    named_steps = [step for step in steps if "name" in step]
    named = {step["name"]: step for step in named_steps}
    if len(named) != len(named_steps):
        problems.append("checked CI jobs have two steps with the same name")
    mirrored = {step.name: step for step in full.STEPS}
    homes = (mirrored, full.PREFLIGHT, full.CI_ONLY)
    for name in named:
        if sum(name in home for home in homes) != 1:
            problems.append(f"{name}: add the step to exactly one of full_check.STEPS or "
                            "full_check.PREFLIGHT, or record why it stays in CI in "
                            "full_check.CI_ONLY")
    for name in sorted(set().union(*homes) - set(named)):
        problems.append(f"{name}: listed in full_check, but CI no longer has this step in a "
                        "checked job")
    local = [(step.name, step.commands, step.cwd, step.env) for step in full.STEPS]
    local += [(name, (command,), None, {}) for name, command in full.PREFLIGHT.items()]
    for name, commands, cwd, env in local:
        ci = named.get(name)
        if ci is None:
            continue
        expected = CONDITIONS.get(name)
        if name in SOURCE_CHECK_NAMES and any("--base " in c for c in commands):
            expected = "github.event_name == 'pull_request'"
        if ci.get("if") != expected:
            problems.append(f"{name}: expected if condition {expected!r}, got {ci.get('if')!r}")
        extra = sorted(set(ci) - MIRRORED_KEYS)
        if extra:
            hint = "; advisory steps stay CI-only" if "continue-on-error" in extra else ""
            problems.append(f"{name}: sets {', '.join(extra)}, which the local run does not "
                            f"reproduce{hint}")
        lines = script_lines(ci.get("run", ""))
        if lines != commands:
            unknown = [line for line in lines if line not in commands]
            note = f"; neither PLUMBING nor local commands: {unknown}" if unknown else ""
            problems.append(f"{name}: CI runs {lines}, the local run {commands}{note}")
        if cwd != ci.get("working-directory"):
            problems.append(f"{name}: working-directory {ci.get('working-directory')!r} in CI, "
                            f"{cwd!r} locally")
        if env != literal_env(ci.get("env", [])):
            problems.append(f"{name}: literal env {literal_env(ci.get('env', []))} in CI, "
                            f"{env} locally")
        for line in ci.get("env", []):
            variable, _, value = line.partition(":")
            if "${{" in value and variable.strip() not in CONTEXT_ENV:
                problems.append(f"{name}: env {variable.strip()} comes from GitHub context, "
                                "which the local run does not reproduce")
    for job, job_entries in steps_by_job.items():
        order = [step["name"] for step in job_entries
                 if step.get("name") in mirrored]
        expected = [step.name for step in full.STEPS if step.name in order]
        if order != expected:
            problems.append(f"mirrored steps run in {job} in the order {order}, "
                            f"in full_check.STEPS in the order {expected}")
    return problems


class WorkflowParityTests(unittest.TestCase):
    def setUp(self):
        self.text = WORKFLOW.read_text()
        self.named_by_job = {
            job: [step for step in job_steps(self.text, job) if "name" in step]
            for job in CHECKED_JOBS
        }
        self.named = [step for job in CHECKED_JOBS for step in self.named_by_job[job]]

    def test_parser_reads_the_steps_it_compares(self):
        # A parser that silently lost steps would make the parity test vacuous.
        names = [step["name"] for step in self.named]
        source_names = [step["name"] for step in self.named_by_job["source-checks"]]
        notice_names = [step["name"] for step in self.named_by_job["pr-notices"]]
        lean_names = [step["name"] for step in self.named_by_job["lean-checks"]]
        self.assertEqual(set(source_names), SOURCE_CHECK_NAMES)
        self.assertEqual(set(notice_names), PR_NOTICE_NAMES)
        self.assertIn("Post-build audits", names)
        self.assertIn("lake build", lean_names)
        self.assertGreater(len(names), 25)
        handoff = next(step for step in self.named if step["name"] == "Test Lake build handoff reuse")
        local = next(step for step in full.STEPS if step.name == handoff["name"])
        self.assertEqual(script_lines(handoff["run"]), local.commands)  # a folded `>-` scalar

    def test_full_check_mirrors_ci(self):
        problems = parity_problems(self.text)
        self.assertEqual(problems, [], "\n".join(problems))

    def test_preflight_steps_run_in_check_sh_with_ci_commands(self):
        lines = [line.strip() for line in (REPO / "scripts/check.sh").read_text().splitlines()
                 if not line.lstrip().startswith("#")]
        for name, command in full.PREFLIGHT.items():
            with self.subTest(step=name):
                self.assertTrue(any(line.endswith(f" {command}") for line in lines), command)

    def test_post_build_audits_follow_the_build(self):
        names = [step.name for step in full.STEPS]
        self.assertGreater(names.index("Post-build audits"), names.index("lake build"))
        from scripts.ci import run_post_build as post_build
        audit_names = {check.name for check in post_build.CHECKS}
        for audit in ("Tidy statement ratchet", "Security premise report (changed modules)",
                      "Reduction witness ratchet (changed modules)",
                      "Named assumptions (whole library)", "Result registry references",
                      "Changed-file lints", "Dead code (changed files)",
                      "Projection chain ratchet (changed modules)", "Projection chain report",
                      "checkInitImports"):
            self.assertIn(audit, audit_names)

    def test_only_pull_requests_and_manual_runs_lint(self):
        # Merge groups and `main` pushes skip `lake lint`; daily-lint.yml lints `main` daily.
        lean = {step["name"]: step for step in self.named_by_job["lean-checks"]}
        self.assertEqual(lean["lake lint (affected modules)"]["if"], "github.event_name == 'pull_request'")
        self.assertIn("python3 -B scripts/quick_check.py --lint-only --base \"$BASE\"",
                      lean["lake lint (affected modules)"]["run"])
        self.assertEqual(script_lines(lean["lake lint"]["run"]),
                         ("python3 -B scripts/run_linter.py",))

    def test_documentation_pins_stays_strict_outside_bump_next(self):
        source = {step["name"]: step for step in self.named_by_job["source-checks"]}
        bump = source["Documentation pins (bump/next)"]
        self.assertEqual(source["Documentation pins"]["run"], "python3 -B scripts/check_docs.py --config-only")
        self.assertEqual(
            bump["run"],
            "python3 -B scripts/check_docs.py --config-only --allow-toolchain-lag",
        )
        self.assertEqual(
            bump["if"],
            "(github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/bump/next') || "
            "(github.event_name == 'pull_request' && github.base_ref == 'bump/next')",
        )

    def test_daily_workflow_lints_main_and_reports_failures(self):
        text = (REPO / ".github/workflows/daily-lint.yml").read_text()
        self.assertRegex(text, r'(?m)^  schedule:\n    - cron: "\d+ \d+ \* \* \*"$')
        steps = {step["name"]: step for step in job_steps(text, "lint") if "name" in step}
        self.assertEqual(steps["lake build"]["run"], "lake build @cslib-frontier CslibFrontierResults")
        self.assertEqual(script_lines(steps["lake lint"]["run"]),
                         ("python3 -B scripts/run_linter.py",))
        names = list(steps)
        self.assertLess(names.index("lake build"), names.index("lake lint"))
        report = steps["Open or update the failure issue"]
        self.assertEqual(report["if"], "failure() && github.event_name == 'schedule'")
        self.assertGreater(names.index(report["name"]), names.index("lake lint"))
        self.assertEqual(steps["lake build"]["id"], "build")
        reports = {
            "Security premise report": "python3 -B scripts/check_security_premises.py --report",
            "Reduction witness report": "python3 -B scripts/check_reduction_witnesses.py --report",
            "Named assumptions report": "python3 -B scripts/check_hardness_assumptions.py --report",
        }
        for name, command in reports.items():
            with self.subTest(report=name):
                self.assertEqual(steps[name]["run"], command)
                self.assertEqual(steps[name]["continue-on-error"], "true")
                self.assertEqual(steps[name]["if"],
                                 "${{ !cancelled() && steps.build.outcome == 'success' }}")
                self.assertGreater(names.index(name), names.index("lake lint"))
                self.assertLess(names.index(name), names.index(report["name"]))
        staleness_name = "Headline meaning-hash staleness report"
        self.assertEqual(steps[staleness_name]["run"],
                         "python3 -B scripts/audit_packet.py --check-stale")
        self.assertEqual(steps[staleness_name]["continue-on-error"], "true")
        self.assertEqual(steps[staleness_name]["if"], "${{ !cancelled() }}")
        self.assertGreater(names.index(staleness_name), names.index("lake lint"))
        self.assertLess(names.index(staleness_name), names.index(report["name"]))
        shake_name = "Missing direct upstream imports report (lake shake)"
        self.assertEqual(steps[shake_name]["run"], "python3 -B scripts/shake_report.py --github")
        self.assertEqual(steps[shake_name]["continue-on-error"], "true")
        self.assertEqual(steps[shake_name]["if"],
                         "${{ !cancelled() && steps.build.outcome == 'success' }}")
        self.assertGreater(names.index(shake_name), names.index("lake lint"))
        self.assertLess(names.index(shake_name), names.index(report["name"]))

    def test_fused_build_and_tooling_gates(self):
        select_header = "\n".join(job_lines(self.text, "select-checks"))
        self.assertIn("tooling: ${{ steps.select.outputs.tooling }}", select_header)
        source = job_lines(self.text, "source-checks")
        self.assertNotIn("needs:", "\n".join(source[:source.index("    steps:")]))
        lean = {step["name"]: step for step in self.named_by_job["lean-checks"]}
        self.assertIn("CslibFrontierTests", lean["lake build"]["run"])
        self.assertNotIn("lake test", lean)

    def test_whole_library_reports_run_only_in_the_daily_workflow(self):
        # The three reports never gate a merge; daily-lint.yml prints them once a day
        # (test_daily_workflow_lints_main_and_reports_failures), and no event repeats them here.
        names = {step["name"] for step in self.named}
        for name in ("Security premise report", "Reduction witness report",
                     "Named assumptions report"):
            with self.subTest(report=name):
                self.assertNotIn(name, names)
                self.assertNotIn(name, full.CI_ONLY)
        for script in ("check_security_premises", "check_reduction_witnesses",
                       "check_hardness_assumptions"):
            self.assertEqual(self.text.count(f"scripts/{script}.py --report"), 0)
        self.assertEqual(self.text.count("queue-verified"), 0)

    def test_publishers_run_after_a_skipped_ancestor(self):
        # `lean-checks` needs `cold-cache-gate`, which a push to `main` skips. GitHub skips a job
        # whose `if:` has no status function when any job in its dependency chain was skipped, so
        # each publisher must name one and then require the aggregator's success itself (#10416).
        for job in ("publish-gcs-cache", "publish-mit-cache"):
            with self.subTest(job=job):
                lines = job_lines(self.text, job)
                header = " ".join(line.strip() for line in lines[:lines.index("    steps:")])
                condition = header[header.index(" if: "):header.index(" runs-on: ")]
                self.assertIn("!cancelled()", condition)
                self.assertNotRegex(condition, r"always\(\)|failure\(\)")
                for required in ("github.event_name == 'push'",
                                 "github.ref == 'refs/heads/main'",
                                 "needs.ci-checks.result == 'success'",
                                 "needs.ci-checks.outputs.publication != ''"):
                    self.assertIn(required, condition)
                self.assertNotIn("||", condition)

    def test_merge_groups_build_the_same_targets_with_fail_fast(self):
        # The merge-group build must check exactly what the mirrored build checks; it may only
        # stop scheduling after the first failure. Exactly one of the two runs for every event.
        lean = {step["name"]: step for step in self.named_by_job["lean-checks"]}
        full_build = lean["lake build"]
        fail_fast = lean["lake build (merge group, fail fast)"]
        self.assertEqual((full_build["id"], fail_fast["id"]), ("build", "build-fail-fast"))
        self.assertEqual(fail_fast["if"], "github.event_name == 'merge_group'")
        self.assertEqual(set(fail_fast), {"name", "id", "if", "run"})
        words = full_build["run"].split()
        self.assertEqual(words[:2], ["lake", "build"])
        self.assertEqual([word for word in fail_fast["run"].split() if word != "--fail-fast"],
                         words)
        self.assertEqual(fail_fast["run"].split().count("--fail-fast"), 1)
        steps = job_steps(self.text, "lean-checks")
        names = [step.get("name") for step in steps]
        self.assertEqual(names.index("lake build (merge group, fail fast)"),
                         names.index("lake build") + 1)
        # A later step that needs a successful build must either run only on pushes or accept
        # the fail-fast build too; otherwise it would silently stop running in merge groups.
        gated = [step for step in steps
                 if "steps.build.outcome == 'success'" in step.get("if", "")]
        self.assertGreaterEqual(len(gated), 2)
        for step in gated:
            with self.subTest(step=step.get("name")):
                condition = step["if"]
                if "github.event_name == 'push'" not in condition:
                    self.assertIn("steps.build-fail-fast.outcome == 'success'", condition)

    def test_local_steps_are_not_ci_steps(self):
        # A local step must neither pass for a mirror of a CI step nor hide one from the parity check.
        ci = {step["name"] for step in self.named}
        others = {step.name for step in full.STEPS} | set(full.PREFLIGHT) | set(full.CI_ONLY)
        for step in full.LOCAL_STEPS:
            with self.subTest(step=step.name):
                self.assertNotIn(step.name, ci | others)


class AncestorHandoffFailurePolicyTests(unittest.TestCase):
    """Only the ancestor handoff's exit status 125 (unconfirmed process shutdown) stops the job.

    The step is optional (`continue-on-error`), which alone would also hide that status from the
    Git, cache and build steps after it. The step's own script and the guard's are run here with
    a stand-in for the handoff command; the guard's condition is compared as text."""

    RESTORE, GUARD = ("Restore nearest ancestor merge-group build outputs",
                      "Stop after an unconfirmed ancestor-handoff shutdown")
    CONDITION = "steps.ancestor-handoff.outputs.exit-status == '125'"

    def setUp(self):
        self.steps = job_steps(WORKFLOW.read_text(), "lean-checks")
        self.index = next(i for i, step in enumerate(self.steps)
                          if step.get("name") == self.RESTORE)
        self.restore, self.guard = self.steps[self.index], self.steps[self.index + 1]

    def run_script(self, script, status):
        """Run a step's script as Actions does, with `python3` exiting with `status`."""
        with tempfile.TemporaryDirectory(prefix="handoff-policy-") as temporary:
            stub = Path(temporary, "python3")
            stub.write_text(f"#!/bin/sh\necho \"$@\" > '{temporary}/arguments'\nexit {status}\n")
            stub.chmod(0o755)
            output = Path(temporary, "output")
            output.touch()
            result = subprocess.run(
                ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
                env={**os.environ, "PATH": f"{temporary}{os.pathsep}{os.environ['PATH']}",
                     "GITHUB_OUTPUT": str(output)}, capture_output=True, text=True)
            arguments = Path(temporary, "arguments")
            return (result, dict(line.split("=", 1) for line in output.read_text().splitlines()),
                    arguments.read_text().strip() if arguments.exists() else None)

    def test_mathlib_miss_allows_build_but_unsafe_shutdown_blocks_later_writers(self):
        index = next(i for i, step in enumerate(self.steps) if step.get("id") == "mathlib-cache")
        step = self.steps[index]
        self.assertNotIn("continue-on-error", step)
        self.assertLess(index, self.index)
        for status in (0, 125):
            result, _, _ = self.run_script(step["run"], status)
            self.assertEqual(result.returncode, status)
        # Actions skips later steps on failure unless a status function overrides success().
        for later in self.steps[index + 1:]:
            condition = later.get("if", "")
            if re.search(r"always\(\)|cancelled\(\)|failure\(\)", condition):
                if "steps.build.outcome == 'success'" not in condition:
                    self.assertIn("steps.mathlib-cache.outcome != 'failure'", condition)

    def test_optional_step_records_the_handoff_exit_status(self):
        self.assertEqual(self.restore.get("id"), "ancestor-handoff")
        self.assertEqual(self.restore.get("continue-on-error"), "true")
        self.assertEqual(self.restore.get("timeout-minutes"), "10")
        for status in (0, 1, 124, 125):
            with self.subTest(status=status):
                result, outputs, arguments = self.run_script(self.restore["run"], status)
                self.assertEqual(arguments, "-B scripts/cache_handoff.py restore --ancestor")
                self.assertEqual(result.returncode, status)
                self.assertEqual(outputs, {"exit-status": str(status)})
                # Only an unconfirmed shutdown satisfies the guard; a miss (0) and any other
                # failure of the optional step leave the job running.
                self.assertEqual(f"steps.ancestor-handoff.outputs.exit-status == '{status}'"
                                 == self.CONDITION, status == 125)

    def test_guard_fails_the_job_before_any_other_step(self):
        self.assertEqual(self.guard.get("name"), self.GUARD)
        self.assertEqual(set(self.guard), {"name", "if", "run"})  # not optional, not bounded away
        self.assertEqual(self.guard["if"], self.CONDITION)
        result, outputs, arguments = self.run_script(self.guard["run"], 0)
        self.assertEqual((result.returncode, outputs, arguments), (125, {}, None))
        self.assertIn("::error title=Unconfirmed cache process shutdown::", result.stdout)
        names = [step.get("name") for step in self.steps]
        for later in ("Restore build outputs from the remote cache",
                      "Restore validated merge-group build outputs", "lake build"):
            self.assertGreater(names.index(later), self.index + 1)

    def test_pr_handoff_is_an_optional_reader_before_the_remote_cache(self):
        names = [step.get("name") for step in self.steps]
        index = names.index("Restore PR base merge-group build outputs")
        self.assertLess(self.index + 1, index)
        self.assertLess(index, names.index("Restore build outputs from the remote cache"))
        step = self.steps[index]
        self.assertEqual(step["run"], "python3 -B scripts/cache_handoff.py restore --pr-base")
        self.assertEqual(step["continue-on-error"], "true")
        self.assertIn("github.event_name == 'pull_request' && github.base_ref == 'main'", step["if"])
        self.assertIn("vars.DISABLE_PR_BUILD_HANDOFF", step["if"])
        self.assertIn("RESTORED_LAKE_KEY: ${{ steps.lake-cache.outputs.cache-matched-key }}", step["env"])
        for name in ("Stage merge-group build outputs", "Upload merge-group build outputs"):
            self.assertIn("github.event_name == 'merge_group' &&", self.steps[names.index(name)]["if"])

    def test_every_handoff_reader_can_be_told_to_download_with_gh_only(self):
        readers = [step for step in self.steps
                   if step.get("run", "").find("scripts/cache_handoff.py restore") >= 0]
        self.assertEqual([step.get("id") for step in readers],
                         ["ancestor-handoff", "pr-handoff", "main-handoff", "pr-publication"])
        for step in readers:
            self.assertIn("GH_TOKEN: ${{ github.token }}", step["env"])
            if step["id"] == "pr-publication":  # Uses gh only, never the ranged build downloader.
                self.assertIn("steps.remote-cache.outputs.miss == 'true'", step["if"])
                self.assertIn("runner.environment == 'github-hosted'", step["if"])
                self.assertIn("github.base_ref != 'bump/next'", step["if"])
                self.assertIn("github.base_ref == 'main' || "
                              "github.event.pull_request.head.repo.full_name == github.repository",
                              step["if"])
                self.assertNotIn("continue-on-error", step)
            else:
                self.assertIn("HANDOFF_DOWNLOAD: ${{ vars.HANDOFF_DOWNLOAD }}", step["env"])

    def test_no_later_step_runs_after_the_guard_fails(self):
        # A failed step skips every later step whose condition has no status function. Those that
        # have one must require a completed build or explicitly exclude the guard failure. The
        # guard only fires in merge groups, which run the fail-fast build step.
        for build_id in ("build", "build-fail-fast"):
            build = next(step for step in self.steps if step.get("id") == build_id)
            self.assertGreater(self.steps.index(build), self.index + 1)
            self.assertNotRegex(build.get("if", ""), r"always\(\)|cancelled\(\)|failure\(\)")
        for step in self.steps[self.index + 2:]:
            condition = step.get("if", "")
            if re.search(r"always\(\)|cancelled\(\)|failure\(\)", condition):
                with self.subTest(step=step.get("name")):
                    if "steps.ancestor-handoff.outputs.exit-status != '125'" not in condition:
                        self.assertIn("steps.build.outcome == 'success'", condition)

    def test_handoff_cli_reserves_125_for_unconfirmed_shutdown(self):
        sys.path.insert(0, str(REPO / "scripts"))
        import cache_handoff
        self.addCleanup(sys.path.remove, str(REPO / "scripts"))
        for error, status in ((cache_handoff.UnsafeShutdown("unconfirmed"), 125),
                              (cache_handoff.Rejected("no handoff"), 0),
                              (subprocess.TimeoutExpired("gh", 60), 0), (OSError("transport"), 0)):
            with self.subTest(error=error), \
                    patch("sys.argv", ["cache_handoff.py", "restore", "--ancestor"]), \
                    patch.object(cache_handoff, "restore_ancestor", side_effect=error), \
                    patch("sys.stdout", io.StringIO()), patch("sys.stderr", io.StringIO()):
                self.assertEqual(cache_handoff.main(), status)


class AggregatorTests(unittest.TestCase):
    def setUp(self):
        self.text = WORKFLOW.read_text()
        self.lines = job_lines(self.text, AGGREGATOR_JOB)
        self.steps = job_steps(self.text, AGGREGATOR_JOB)

    def test_required_context_depends_on_both_jobs_and_forwards_lean_publication(self):
        header = "\n".join(self.lines[:self.lines.index("    steps:")])
        self.assertIn("needs: [select-checks, source-checks, lean-checks]", header)
        self.assertIn("if: always()", header)
        self.assertIn("publication: ${{ needs.lean-checks.outputs.publication }}", header)
        self.assertNotIn("steps.upload-publication.outputs", header)
        self.assertEqual([step.get("name") for step in self.steps],
                         ["Require source and Lean validation"])
        env = self.steps[0]["env"]
        self.assertIn("SOURCE_RESULT: ${{ needs.source-checks.result }}", env)
        self.assertIn("LEAN_RESULT: ${{ needs.lean-checks.result }}", env)

    def test_execution_jobs_can_start_in_parallel(self):
        for job in EXECUTION_JOBS:
            with self.subTest(job=job):
                lines = job_lines(self.text, job)
                header = "\n".join(lines[:lines.index("    steps:")])
                self.assertNotIn("needs: source-checks", header)
                self.assertNotIn("needs: lean-checks", header)

    def test_gate_accepts_only_the_selected_lean_result(self):
        env = self.steps[0]["env"]
        self.assertIn("SELECTION_RESULT: ${{ needs.select-checks.result }}", env)
        self.assertIn("EXPECTED_LEAN: ${{ github.event_name == 'pull_request' && "
                      "needs.select-checks.outputs.lean == 'false' && 'skipped' || 'success' }}", env)
        script = self.steps[0]["run"]
        for expected in ("success", "skipped"):
            for selection, source, lean in (
                ("success", "success", "success"), ("success", "success", "skipped"),
                ("failure", "success", expected), ("success", "failure", expected),
                ("success", "success", "failure"), ("success", "success", "cancelled")
            ):
                with self.subTest(expected=expected, selection=selection, source=source, lean=lean):
                    result = subprocess.run(["bash", "-e", "-c", script], env={
                        **os.environ, "SELECTION_RESULT": selection, "SOURCE_RESULT": source,
                        "EXPECTED_LEAN": expected, "LEAN_RESULT": lean}, capture_output=True)
                    self.assertEqual(result.returncode == 0,
                                     selection == source == "success" and lean == expected)


class HandoffOrderingTests(unittest.TestCase):
    """Every unit-replacing build handoff precedes remote-cache top-up, and exact hits skip it."""

    def test_all_handoffs_precede_remote_cache_and_exact_hits_skip_redundant_top_up(self):
        steps = job_steps(WORKFLOW.read_text(), "lean-checks")
        names = [step.get("name") for step in steps]
        remote_idx = names.index("Restore build outputs from the remote cache")
        for handoff_name in (
            "Restore nearest ancestor merge-group build outputs",
            "Restore PR base merge-group build outputs",
            "Restore validated merge-group build outputs",
        ):
            with self.subTest(handoff=handoff_name):
                self.assertLess(names.index(handoff_name), remote_idx)
        pr_step = steps[names.index("Restore PR base merge-group build outputs")]
        main_step = steps[names.index("Restore validated merge-group build outputs")]
        remote_step = steps[remote_idx]
        self.assertEqual(pr_step.get("id"), "pr-handoff")
        self.assertEqual(main_step.get("id"), "main-handoff")
        self.assertIn("steps.pr-handoff.outputs.restored != 'true'", remote_step["if"])
        self.assertIn("steps.main-handoff.outputs.restored != 'true'", remote_step["if"])
        self.assertNotIn("steps.ancestor-handoff", remote_step["if"])

    def test_draft_prs_gate_lean_checks_and_cold_miss_fails_fast(self):
        text = WORKFLOW.read_text()
        trigger = "\n".join(
            line for line in text.split("jobs:\n", 1)[0].splitlines()
            if not line.lstrip().startswith("#")
        )
        self.assertIn("types: [opened, synchronize, reopened, ready_for_review]", trigger)
        self.assertNotIn("labeled", trigger)
        self.assertNotIn("edited", trigger)

        # Draft gate (with `run-ci` opt-in) matches across select-checks probe, cold-cache-gate,
        # and lean-checks, while leaving non-draft stacked PRs enabled.
        probe = next(s for s in job_steps(text, "select-checks") if s.get("id") == "cold-cache")
        gate_lines = job_lines(text, "cold-cache-gate")
        gate_header = " ".join(
            line.strip() for line in gate_lines[:gate_lines.index("    steps:")]
            if not line.lstrip().startswith("#")
        )
        lean_lines = job_lines(text, "lean-checks")
        lean_header = " ".join(
            line.strip() for line in lean_lines[:lean_lines.index("    steps:")]
            if not line.lstrip().startswith("#")
        )
        for clause in (probe["if"], gate_header, lean_header):
            self.assertIn("!github.event.pull_request.draft", clause)
            self.assertIn("contains(github.event.pull_request.labels.*.name, 'run-ci')", clause)
        self.assertIn("github.event_name != 'pull_request'", lean_header)
        self.assertNotIn("github.base_ref == 'main'", lean_header)

        # `remote-cache` records exit-status, stops on 125 before `pr-publication`, and lets
        # `pr-publication` recover on non-125 failures before the fail-fast guard runs.
        steps = job_steps(text, "lean-checks")
        names = [step.get("name") for step in steps]
        remote_idx = names.index("Restore build outputs from the remote cache")
        stop_idx = names.index("Stop after an unconfirmed remote-cache shutdown")
        pub_idx = names.index("Recover a cold PR from the main publication")
        guard_idx = names.index("Fail fast on total PR cache miss")
        build_idx = names.index("lake build")
        self.assertEqual(stop_idx, remote_idx + 1)
        self.assertLess(stop_idx, pub_idx)
        self.assertLess(pub_idx, guard_idx)
        self.assertLess(guard_idx, build_idx)

        # Only BASE_FIRST emits miss=true, including upper layers with old pins.
        remote_env = " ".join(steps[remote_idx]["env"])
        self.assertIn("COMPLEXITYLIB_CACHE_BASE_FIRST", remote_env)
        self.assertIn("github.base_ref != 'bump/next'", remote_env)
        self.assertIn("github.base_ref == 'main' || "
                      "github.event.pull_request.head.repo.full_name == github.repository",
                      remote_env)
        self.assertIn('echo "exit-status=$status" >> "$GITHUB_OUTPUT"', steps[remote_idx]["run"])
        stop = steps[stop_idx]
        self.assertEqual(set(stop), {"name", "if", "run"})
        self.assertEqual(stop["if"], "steps.remote-cache.outputs.exit-status == '125'")
        self.assertIn("exit 125", stop["run"])

        pub_if = steps[pub_idx]["if"]
        for fragment in (
            "steps.remote-cache.outputs.miss == 'true'",
            "steps.remote-cache.outcome == 'failure'",
            "steps.remote-cache.outputs.exit-status != '125'",
        ):
            self.assertIn(fragment, pub_if)

        guard = steps[guard_idx]
        self.assertNotIn("continue-on-error", guard)
        for fragment in (
            "github.event_name == 'pull_request'",
            "github.base_ref != 'bump/next'",
            "github.event.pull_request.head.repo.full_name == github.repository",
            "runner.environment == 'github-hosted'",
            "(github.base_ref != 'main' || steps.packages-cache.outputs.cache-hit == 'true')",
            "steps.pr-handoff.outputs.restored != 'true'",
            "steps.remote-cache.outputs.miss == 'true'",
            "steps.remote-cache.outcome == 'failure'",
            "vars.ALLOW_COLD_PR_BUILD != 'true'",
            "vars.ALLOW_COLD_PR_BUILD != '1'",
        ):
            self.assertIn(fragment, guard["if"])

        with tempfile.TemporaryDirectory(prefix="cold-miss-guard-") as tmp:
            root = Path(tmp)
            base_env = {k: v for k, v in os.environ.items() if k != "LAKE_CACHE_DIR"}

            def check_guard(**env):
                return subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", guard["run"]],
                    cwd=root, env={**base_env, **env}, capture_output=True, text=True,
                )

            miss = check_guard(GITHUB_BASE_REF="lower")
            self.assertEqual(miss.returncode, 1)
            self.assertIn("::error title=PR build cache unavailable::", miss.stdout)
            self.assertIn("Base lower", miss.stdout)
            pub_dir = root / ".lake/pr-cache-123"
            pub_dir.mkdir(parents=True)
            self.assertEqual(check_guard(LAKE_CACHE_DIR=str(pub_dir)).returncode, 0)
            (root / ".lake/build/lib/lean/CslibFrontier").mkdir(parents=True)
            self.assertEqual(check_guard().returncode, 0)

        # `ci-checks` stays fail-closed on a skipped draft PR and prints a clear diagnostic.
        agg_step = job_steps(text, AGGREGATOR_JOB)[0]
        draft_res = subprocess.run(
            ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", agg_step["run"]],
            env={**os.environ, "SELECTION_RESULT": "success", "SOURCE_RESULT": "success",
                 "EXPECTED_LEAN": "success", "LEAN_RESULT": "skipped", "PR_DRAFT": "true"},
            capture_output=True, text=True,
        )
        self.assertEqual(draft_res.returncode, 1)
        self.assertIn("::notice title=lean-checks deferred for draft PR::", draft_res.stdout)
        self.assertIn("run-ci", draft_res.stdout)


class SplitLakeRestoreTests(unittest.TestCase):
    """The two `.lake` entries of #9913 and the opt-in handoff-first order of their restores."""

    PREFIX = ("${{ env.CACHE_RECOVERY_GENERATION }}-${{ runner.os }}-${{ runner.arch }}-"
              "${{ hashFiles('./lean-toolchain') }}-${{ hashFiles('./lake-manifest.json') }}")
    PACKAGES_KEY = "lake-packages-" + PREFIX
    ENABLED = "vars.DISABLE_CACHE_RESTORE != 'true' && vars.DISABLE_CACHE_RESTORE != '1'"
    MAIN = "github.event_name == 'push' && github.ref == 'refs/heads/main'"

    def setUp(self):
        self.text = WORKFLOW.read_text()
        self.steps = job_steps(self.text, "lean-checks")
        self.names = [step.get("name") for step in self.steps]

    def at(self, name):
        return self.names.index(name)

    def step(self, name):
        return self.steps[self.at(name)]

    def test_every_job_restores_the_packages_entry_as_an_optional_step(self):
        step = self.step("Restore .lake/packages from the Actions cache")
        self.assertEqual(step.get("id"), "packages-cache")
        self.assertEqual(step["continue-on-error"], "true")
        self.assertEqual(step["if"], self.ENABLED)
        self.assertEqual(step["with"], f"path: ./.lake/packages\nkey: {self.PACKAGES_KEY}\n"
                         "lookup-only: ${{ steps.lake-volume.outputs.hit == 'true' }}")

    def test_merge_group_handoff_staging_requires_restored_packages_cache(self):
        stage = self.step("Stage merge-group build outputs")
        upload = self.step("Upload merge-group build outputs")
        self.assertLess(self.at("Restore .lake/packages from the Actions cache"),
                        self.at("Stage merge-group build outputs"))
        self.assertLess(self.at("Stage merge-group build outputs"),
                        self.at("Upload merge-group build outputs"))
        self.assertEqual(stage.get("id"), "cache-handoff")
        condition = stage["if"]
        for required in (
            "github.event_name == 'merge_group'",
            "vars.DISABLE_BUILD_HANDOFF != '1'",
            "vars.DISABLE_BUILD_HANDOFF != 'true'",
            "steps.packages-cache.outcome == 'success'",
            "steps.packages-cache.outputs.cache-hit == 'true'",
        ):
            self.assertIn(required, condition)
        self.assertNotRegex(condition, r"always\(\)|cancelled\(\)|failure\(\)")
        self.assertIn("PACKAGES_CACHE_OUTCOME: ${{ steps.packages-cache.outcome }}", stage["env"])
        self.assertIn("PACKAGES_CACHE_HIT: ${{ steps.packages-cache.outputs.cache-hit }}",
                      stage["env"])
        self.assertIn("steps.cache-handoff.outputs.artifact-name != ''", upload["if"])

    def test_handoff_first_order_needs_the_variable_and_a_usable_handoff(self):
        step = self.step("Choose the restore order")
        self.assertEqual(step.get("id"), "restore-order")
        self.assertEqual(step["run"], 'echo "handoff-first=true" >> "$GITHUB_OUTPUT"')
        condition = step["if"]
        for required in (self.ENABLED,
                         "(vars.SPLIT_LAKE_RESTORE == 'pr' || vars.SPLIT_LAKE_RESTORE == 'all')",
                         "github.event_name == 'merge_group' && vars.SPLIT_LAKE_RESTORE == 'all'"):
            self.assertIn(required, condition)
        self.assertNotIn("push", condition)
        # A job whose handoff step cannot run would wait for nothing, so the order requires what
        # `ancestor-handoff` and `pr-handoff` require.
        ancestor = self.step("Restore nearest ancestor merge-group build outputs")["if"]
        pr = self.step("Restore PR base merge-group build outputs")["if"]
        for guard in ("vars.DISABLE_BUILD_HANDOFF != 'true'", "vars.DISABLE_BUILD_HANDOFF != '1'"):
            for handoff in (ancestor, pr):
                self.assertIn(guard, handoff)
            self.assertIn(guard, condition.split("(github.event_name", 1)[0])
        pull_request = condition.split("(github.event_name == 'pull_request' &&", 1)[1].split(
            "github.event_name == 'merge_group'", 1)[0]
        for guard in ("github.base_ref == 'main'", "vars.DISABLE_PR_BUILD_HANDOFF != 'true'",
                      "vars.DISABLE_PR_BUILD_HANDOFF != '1'"):
            self.assertIn(guard, pr)
            self.assertIn(guard, pull_request)

    def test_build_snapshot_is_restored_first_unless_the_handoff_goes_first(self):
        name = "Restore .lake/build from the Actions cache"
        snapshot = self.step(name)
        self.assertEqual(snapshot.get("id"), "lake-cache")
        for earlier in ("Restore .lake/packages from the Actions cache", "Choose the restore order"):
            self.assertLess(self.at(earlier), self.at(name))
        self.assertEqual(
            snapshot["if"], self.ENABLED + " && steps.restore-order.outputs.handoff-first != 'true'")
        self.assertEqual(snapshot["with"], "\n".join([
            "path: ./.lake/build",
            f"key: lake-build-{self.PREFIX}-${{{{ github.sha }}}}",
            f"restore-keys: lake-build-{self.PREFIX}"]))

    def test_snapshot_fallback_follows_the_handoffs_and_never_replaces_an_installed_build(self):
        snapshot = self.step("Restore .lake/build from the Actions cache")
        fallback = self.step("Restore .lake/build after a build handoff miss")
        index = self.at("Restore .lake/build after a build handoff miss")
        for handoff in ("Restore nearest ancestor merge-group build outputs",
                        "Stop after an unconfirmed ancestor-handoff shutdown",
                        "Restore PR base merge-group build outputs"):
            self.assertLess(self.at(handoff), index)
        self.assertLess(index, self.at("Restore build outputs from the remote cache"))
        self.assertEqual(
            fallback["if"],
            "steps.restore-order.outputs.handoff-first == 'true' && "
            "steps.ancestor-handoff.outputs.restored != 'true' && "
            "steps.pr-handoff.outputs.restored != 'true'")
        self.assertEqual(fallback["with"], snapshot["with"])
        self.assertEqual(fallback["uses"], snapshot["uses"])

    def test_only_main_pushes_save_the_packages_entry_once_per_pins(self):
        save = self.step("Save .lake/packages to the Actions cache")
        self.assertEqual(save.get("id"), "save-packages")
        self.assertEqual(save["if"], "${{ !cancelled() && " + self.MAIN + " && " + self.ENABLED
                         + " && steps.packages-cache.outputs.cache-primary-key != ''"
                         " && steps.packages-cache.outputs.cache-hit != 'true'"
                         # Later jobs skip the Mathlib download after a hit, so they never repair
                         # an entry saved after a failed download (#12389).
                         # A hit on the cache volume has the same guarantee (#12122).
                         " && (steps.mathlib-cache.outputs.restored == 'true' ||"
                         " steps.lake-volume.outputs.hit == 'true')"
                         " && steps.build.outcome == 'success' }}")
        self.assertEqual(save["continue-on-error"], "true")
        self.assertEqual(save["with"], "\n".join([
            "path: ./.lake/packages", "key: ${{ steps.packages-cache.outputs.cache-primary-key }}"]))
        self.assertLess(self.at("lake build"), self.at("Save .lake/packages to the Actions cache"))
        # `main` does not lint, so it does not build the lint driver either.
        self.assertNotIn("lake build batteries/runLinter", self.text)

    def test_superseded_entries_are_deleted_by_a_main_push_job_after_the_snapshot_save(self):
        name = "Delete superseded .lake entries from the Actions cache"
        self.assertNotIn(name, self.names)
        save_build = self.step("Save .lake/build to the Actions cache")
        self.assertEqual(save_build.get("id"), "save-build")
        self.assertIn("vars.ENABLE_ACTIONS_BUILD_SNAPSHOT == 'true'", save_build["if"])
        # The job that builds pull requests and merge groups cannot write to Actions.
        build = job_lines(self.text, "lean-checks")
        build = build[:build.index("    steps:")]
        self.assertIn("      actions: read", build)
        self.assertNotIn("      actions: write", build)
        self.assertIn("      packages-key: ${{ steps.packages-cache.outputs.cache-primary-key }}",
                      build)
        self.assertIn(
            "      packages-ready: ${{ (steps.packages-cache.outputs.cache-hit == 'true' || "
            "steps.save-packages.outcome == 'success') && 'true' || '' }}", build)
        self.assertIn("      snapshot-key: ${{ steps.save-build.outcome == 'success' && "
                      "steps.lake-cache.outputs.cache-primary-key || '' }}", build)
        job = job_lines(self.text, "prune-lake-caches")
        job = [line.strip() for line in job[:job.index("    steps:")]]
        for line in ("needs: lean-checks", "continue-on-error: true", "actions: write",
                     "${{ !cancelled() && " + self.MAIN + " &&",
                     "needs.lean-checks.outputs.packages-key != '' &&",
                     "(needs.lean-checks.outputs.snapshot-key != '' ||",
                     "needs.lean-checks.outputs.packages-ready == 'true') }}"):
            self.assertIn(line, job)
        checkout, prune = job_steps(self.text, "prune-lake-caches")
        self.assertTrue(checkout["uses"].startswith("actions/checkout@"))
        self.assertEqual(prune["name"], name)
        self.assertEqual(prune["run"], "python3 -B scripts/ci/prune_lake_caches.py")
        for line in ("GH_TOKEN: ${{ github.token }}",
                     "PACKAGES_KEY: ${{ needs.lean-checks.outputs.packages-key }}",
                     "SNAPSHOT_KEY: ${{ needs.lean-checks.outputs.snapshot-key }}"):
            self.assertIn(line, prune["env"])

    def test_cold_cache_gate_waits_for_the_packages_entry(self):
        gate = job_steps(self.text, "cold-cache-gate")
        env = next(step["env"] for step in gate if "env" in step)
        self.assertIn(f"LAKE_KEY_PREFIX: {self.PACKAGES_KEY}", env)
        select = job_steps(self.text, "select-checks")
        probe = next(step for step in select if step.get("id") == "cold-cache")
        self.assertIn(f"LAKE_KEY_PREFIX: {self.PACKAGES_KEY}", probe["env"])
        self.assertEqual(probe.get("continue-on-error"), "true")
        self.assertIn("timeout-minutes", probe)

    def test_other_workflows_read_both_entries_with_the_same_keys(self):
        for name in ("guide.yml", "daily-lint.yml"):
            with self.subTest(workflow=name):
                text = (WORKFLOW.parent / name).read_text()
                self.assertIn(f"          key: {self.PACKAGES_KEY}\n", text)
                self.assertIn(f"          key: lake-build-{self.PREFIX}-${{{{ github.sha }}}}\n", text)
                self.assertIn(f"          restore-keys: lake-build-{self.PREFIX}\n", text)
                self.assertNotIn("path: ./.lake\n", text)
                self.assertNotIn("actions/cache/save", text)


POST_BUILD_PREFIX = (
    "          RECORDED_BASE: ${{ github.event.pull_request.base.sha || github.event.merge_group.base_sha }}\n"
    "        run: |\n"
    "          set -e\n"
    "          BASE=$(bash scripts/ci/comparison_base.sh)\n"
)
POST_BUILD_CMD = '          python3 -B scripts/ci/run_post_build.py --base "$BASE" --no-build-check\n'
POST_BUILD = POST_BUILD_PREFIX + POST_BUILD_CMD
LINT_STYLE = ('      - name: "lint-style"\n'
              "        run: |\n"
              "          set -e\n"
              "          python3 -B scripts/lint_style.py --no-build\n")


class ParityProblemTests(unittest.TestCase):
    """Negative controls: each edit makes CI do something the local run would not."""

    def report(self, *edits: tuple[str, str]) -> list[str]:
        text = WORKFLOW.read_text()
        for old, new in edits:
            self.assertEqual(text.count(old), 1, old)
            text = text.replace(old, new)
        return parity_problems(text)

    def assertReported(self, problems: list[str], *fragments: str):
        self.assertTrue(any(all(f in p for f in fragments) for p in problems),
                        f"no problem mentions {fragments}: {problems}")

    def test_extra_lines_in_a_mirrored_script(self):
        for line in ("bash scripts/ci/extra_gate.sh", "cd scripts", "export TIDY_STRICT=1",
                     "python3 -B scripts/extra_gate.py", "if true; then"):
            with self.subTest(line=line):
                problems = self.report(
                    (POST_BUILD, f"{POST_BUILD_PREFIX}          {line}\n{POST_BUILD_CMD}")
                )
                self.assertReported(problems, "Post-build audits", line)

    def test_changed_arguments(self):
        old_cmd = "          python3 -B scripts/lint_style.py --no-build\n"
        new_cmd = "          python3 -B scripts/lint_style.py --no-build --fix\n"
        problems = self.report((LINT_STYLE, LINT_STYLE.replace(old_cmd, new_cmd, 1)))
        self.assertEqual(len(problems), 1, problems)
        self.assertReported(problems, "lint-style", "CI runs", "--fix")

    def test_step_settings_the_local_run_does_not_reproduce(self):
        for setting, fragment in (("working-directory: scripts", "working-directory"),
                                  ("env:\n          STRICT: \"1\"", "literal env"),
                                  ("env:\n          TOKEN: ${{ secrets.TOKEN }}", "GitHub context"),
                                  ("shell: sh {0}", "shell"),
                                  ("continue-on-error: true", "advisory"),
                                  ("timeout-minutes: 5", "timeout-minutes")):
            with self.subTest(setting=setting):
                problems = self.report((LINT_STYLE, f"{LINT_STYLE}        {setting}\n"))
                self.assertReported(problems, "lint-style", fragment)

    def test_mirrored_step_becomes_an_action(self):
        problems = self.report((LINT_STYLE, '      - name: "lint-style"\n'
                                            "        uses: ./.github/actions/lint-style\n"))
        self.assertReported(problems, "lint-style", "uses")

    def test_unclassified_unnamed_removed_and_reordered_steps(self):
        new = '      - name: "New gate"\n        run: python3 -B scripts/new_gate.py\n'
        self.assertReported(self.report((LINT_STYLE, new + LINT_STYLE)), "New gate", "CI_ONLY")
        unnamed = "      - run: python3 -B scripts/new_gate.py\n"
        self.assertReported(self.report((LINT_STYLE, unnamed + LINT_STYLE)), "unnamed")
        self.assertReported(self.report((LINT_STYLE, "")), "lint-style",
                            "no longer")
        post_build = '      - name: "Post-build audits"\n'
        self.assertReported(self.report((LINT_STYLE, ""), (post_build, LINT_STYLE + post_build)), "order")

    def test_source_steps_cannot_be_disabled(self):
        for step in ('"Source hygiene"', 'Operator manual links and excerpts'):
            header = f'      - name: {step}\n'
            self.assertReported(self.report((header, header + "        if: false\n")), "if condition")

    def test_preflight_drift(self):
        command = "python3 -B scripts/check_operator_manual.py"
        problems = self.report((f"run: {command}\n", f"run: {command} --strict\n"))
        self.assertReported(problems, "Operator manual links and excerpts", "--strict")

    def test_job_level_settings(self):
        anchor = "  lean-checks:\n"
        defaults = "    defaults:\n      run:\n        shell: sh\n"
        env = "    env:\n      STRICT: \"1\"\n"
        self.assertReported(self.report((anchor, anchor + defaults)), "defaults")
        self.assertReported(self.report((anchor, anchor + env)), "STRICT")

    def test_misindented_key_is_not_absorbed(self):
        with self.assertRaisesRegex(ValueError, "unparsed workflow line"):
            self.report((LINT_STYLE, LINT_STYLE.replace("      - name", "      -   name")))


class RunnerTests(unittest.TestCase):
    def run_steps(self, steps, base="example-base"):
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as temp, \
             patch.object(full.tempfile, "tempdir", temp):
            root = Path(temp) / "checkout"
            (root / "sub").mkdir(parents=True)
            status = full.run_steps(steps, base, root=root, out=out)
            leftover = sorted(p.name for p in Path(temp).glob("cslib-frontier-check.*"))
        return status, out.getvalue(), leftover

    def test_every_step_runs_and_failures_are_reported_with_logs(self):
        steps = (
            full.Step("first", ('test "$BASE" = example-base', "echo first-output")),
            full.Step("second", ("echo second-log", "false", "echo unreachable")),
            full.Step("third", ('test "$(basename "$PWD")" = sub', 'test "$FLAG" = on'),
                      cwd="sub", env={"FLAG": "on"}),
        )
        status, out, leftover = self.run_steps(steps)
        self.assertEqual(status, 1)
        self.assertIn("ok    first\n", out)
        self.assertNotIn("first-output", out)
        self.assertIn("FAIL  second\nsecond-log\n", out)
        self.assertNotIn("unreachable", out)  # `bash -e`, as GitHub runs a step
        self.assertIn("ok    third\n", out)
        self.assertIn("Full logs: ", out)
        self.assertEqual(len(leftover), 1)

    def test_local_post_build_ignores_inherited_push_event(self):
        from scripts.ci import run_post_build as post_build

        step = next(step for step in full.STEPS if step.name == "Post-build audits")
        with patch.dict(os.environ, {"GITHUB_EVENT_NAME": "push"}), \
             patch.object(full, "run_logged", return_value=subprocess.CompletedProcess([], 0)) as run:
            status, _, _ = self.run_steps((step,))
            self.assertEqual(status, 0)
            env = run.call_args.kwargs["env"]
            with patch.dict(os.environ, env, clear=True):
                selected = post_build.select_checks(None, env["BASE"])
            self.assertEqual(len(selected), 10)
            self.assertEqual(selected, post_build.select_checks("pull_request", env["BASE"]))
            self.assertEqual(os.environ["GITHUB_EVENT_NAME"], "push")

    def test_post_build_audits_skipped_when_lake_build_fails(self):
        steps = (
            full.Step("lake build", ("false",)),
            full.Step("Post-build audits", ("echo should-not-run",)),
        )
        status, out, _ = self.run_steps(steps)
        self.assertEqual(status, 1)
        self.assertIn("FAIL  lake build\n", out)
        self.assertIn("skip  Post-build audits (preceding lake build failed)\n", out)
        self.assertNotIn("should-not-run", out)

    def test_success_removes_the_logs(self):
        status, out, leftover = self.run_steps((full.Step("only", ("true",)),))
        self.assertEqual((status, out, leftover), (0, "ok    only\n", []))

    def test_main_passes_the_base_to_the_steps(self):
        with patch.object(full.check_vm_map_count, "preflight", return_value=0), \
             patch.object(full, "run_steps", return_value=0) as run:
            self.assertEqual(full.main(["--base", "abc123"]), 0)
            self.assertEqual(run.call_args.args, (full.STEPS + full.LOCAL_STEPS, "abc123"))
            full.main([])
            self.assertEqual(run.call_args.args, (full.STEPS + full.LOCAL_STEPS, "origin/main"))

    def test_main_stops_when_vm_map_count_preflight_fails(self):
        with patch.object(full.check_vm_map_count, "preflight", return_value=1), \
             patch.object(full, "run_steps", return_value=0) as run:
            self.assertEqual(full.main([]), 1)
            run.assert_not_called()
            self.assertEqual(full.main(["--skip-map-count-check"]), 0)
            run.assert_called_once()


class PrePushAdvisoryTests(unittest.TestCase):
    """`full_check.py` advisory mode and `scripts/check.sh --pre-push` cover all CI advisories."""

    def test_advisory_steps_cover_every_ci_only_advisory(self):
        ci_advisories = {name for name in full.CI_ONLY if name.endswith("(advisory)")}
        covered = {step.ci_step for step in full.ADVISORY_STEPS}
        self.assertEqual(covered, ci_advisories)
        commands = [cmd for step in full.ADVISORY_STEPS for cmd in step.commands]
        for expected in (
            "scripts/proof_copies.py",
            "scripts/proof_lengths.py",
            "scripts/check_hub_impact.py",
            "scripts/check_semantic_advisory.py",
            "scripts/parallel_defs.py --base",
            "scripts/parallel_defs.py --theorems",
            "scripts/frontier_lint.py tactics",
            "scripts/frontier_lint.py dead-code --pure-imports",
            "scripts/check_pr_names.py --file",
            "scripts/check_quality_pass.py --file",
        ):
            self.assertTrue(any(expected in cmd for cmd in commands), expected)

    def _run_advisories(self, steps, root: Path, temp: str, base: str = "base-ref", **kwargs):
        out = io.StringIO()
        with patch.object(full.tempfile, "tempdir", temp):
            status = full.run_advisories(steps, base, root=root, out=out, **kwargs)
            leftover = sorted(p.name for p in Path(temp).glob("cslib-frontier-advisory.*"))
        return status, out.getvalue(), leftover

    @staticmethod
    def _init_repo(root: Path) -> str:
        env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t",
               "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"}
        subprocess.run(["git", "init", "-q", "-b", "main"], cwd=root, check=True, env=env)
        (root / "README.md").write_text("base\n")
        subprocess.run(["git", "add", "README.md"], cwd=root, check=True, env=env)
        subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-qm", "base"],
                       cwd=root, check=True, env=env)
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()

    def test_source_compiled_and_pr_body_gating_and_output(self):
        steps = (
            full.AdvisoryStep("src", "c1", ('echo "notice for $BASE"',)),
            full.AdvisoryStep("silent", "c2", ("true",)),
            full.AdvisoryStep("lean", "c3", ("echo lean-ran",), requires="lean_build"),
            full.AdvisoryStep("flint", "c4", ("echo flint-ran",), requires="frontier_lint"),
            full.AdvisoryStep(
                "body", "c5", ('echo "file=$PR_BODY base=$BASE"',),
                requires="pr_body",
                pr_commands=('echo "pr=$PR_NUMBER base=$BASE"',),
            ),
        )
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / "repo"
            root.mkdir()
            # Non-git cold checkout falls back to literal base ref and runs only source steps.
            status, out, leftover = self._run_advisories(steps, root, temp)
            self.assertEqual((status, leftover), (0, []))
            self.assertIn("ok    src\nnotice for base-ref\n", out)
            self.assertIn("ok    silent\n", out)
            self.assertIn("skip  lean (", out)
            self.assertIn("skip  flint (no .lake/build/lib/lean", out)
            self.assertIn("skip  body (pass --pr-body FILE or --pr N)\n", out)
            self.assertIn("Advisory summary: 2 ok, 3 skipped, 0 failed\n", out)

            # Git repo with build dirs and a stale frontier_lint binary: lean runs, flint skips.
            base_sha = self._init_repo(root)
            (root / ".lake/packages").mkdir(parents=True)
            (root / ".lake/build/lib/lean").mkdir(parents=True)
            bin_path = root / ".lake/build/bin/frontier_lint"
            bin_path.parent.mkdir(parents=True)
            bin_path.write_text("#!/bin/sh\n")
            bin_path.chmod(0o755)
            src_path = root / "scripts/FrontierLint.lean"
            src_path.parent.mkdir(parents=True)
            src_path.write_text("-- newer\n")
            os.utime(bin_path, (1000, 1000))
            os.utime(src_path, (2000, 2000))
            body_file = Path(temp) / "my pr body.md"
            body_file.write_text("hello\n")
            status, out, _ = self._run_advisories(steps, root, temp, base="main", pr_body=body_file)
            self.assertEqual(status, 0)
            self.assertIn("ok    lean\nlean-ran\n", out)
            self.assertIn("skip  flint (", out)
            self.assertIn(f"ok    body\nfile={body_file} base={base_sha}\n", out)
            self.assertIn("Advisory summary: 4 ok, 1 skipped, 0 failed\n", out)

            # Fresh frontier_lint binary and --pr N mode: all 5 run.
            os.utime(bin_path, (3000, 3000))
            status, out, _ = self._run_advisories(steps, root, temp, base="main", pr_number=42)
            self.assertEqual(status, 0)
            self.assertIn("ok    flint\nflint-ran\n", out)
            self.assertIn(f"ok    body\npr=42 base={base_sha}\n", out)
            self.assertIn("Advisory summary: 5 ok, 0 skipped, 0 failed\n", out)

    def test_compiled_advisories_skip_stale_or_orphan_outputs_and_resolve_merge_base(self):
        steps = (
            full.AdvisoryStep("lean", "c1", ("echo lean-ran",), requires="lean_build"),
            full.AdvisoryStep("flint", "c2", ("echo flint-ran",), requires="frontier_lint"),
            full.AdvisoryStep("body", "c3", ('echo "base=$BASE"',), requires="pr_body",
                              pr_commands=('echo "base=$BASE"',)),
        )
        env_git = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t",
                   "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"}
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / "repo"
            root.mkdir()
            merge_base = self._init_repo(root)
            # Diverge `main` ahead of `feature` so `main` != `git merge-base HEAD main`.
            subprocess.run(["git", "checkout", "-qb", "feature"], cwd=root, check=True, env=env_git)
            mod_src = root / "CslibFrontier/Demo.lean"
            mod_src.parent.mkdir(parents=True)
            mod_src.write_text("def x := 1\n")
            subprocess.run(["git", "add", "CslibFrontier/Demo.lean"], cwd=root, check=True, env=env_git)
            subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-qm", "feat"],
                           cwd=root, check=True, env=env_git)
            subprocess.run(["git", "checkout", "-q", "main"], cwd=root, check=True, env=env_git)
            (root / "CslibFrontier").mkdir(exist_ok=True)
            (root / "CslibFrontier/Other.lean").write_text("def y := 2\n")
            subprocess.run(["git", "add", "CslibFrontier/Other.lean"], cwd=root, check=True, env=env_git)
            subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-qm", "main-advance"],
                           cwd=root, check=True, env=env_git)
            subprocess.run(["git", "checkout", "-q", "feature"], cwd=root, check=True, env=env_git)

            (root / ".lake/packages").mkdir(parents=True)
            lib = root / ".lake/build/lib/lean/CslibFrontier"
            lib.mkdir(parents=True)
            bin_path = root / ".lake/build/bin/frontier_lint"
            bin_path.parent.mkdir(parents=True)
            bin_path.write_text("#!/bin/sh\n")
            bin_path.chmod(0o755)
            body = Path(temp) / "body.md"
            body.write_text("desc\n")

            # Stale .olean (older than Demo.lean) -> both compiled advisories skip; BASE is merge_base.
            olean = lib / "Demo.olean"
            olean.write_bytes(b"old")
            os.utime(olean, (1000, 1000))
            os.utime(mod_src, (2000, 2000))
            status, out, _ = self._run_advisories(steps, root, temp, base="main", pr_body=body)
            self.assertEqual(status, 0)
            self.assertIn("skip  lean (missing or stale build outputs for 1 changed module(s), "
                          "e.g. CslibFrontier/Demo.lean", out)
            self.assertIn("skip  flint (missing or stale build outputs", out)
            self.assertIn(f"ok    body\nbase={merge_base}\n", out)

            # Fresh .olean but orphan .olean.server (missing .olean.private) -> still skipped.
            os.utime(olean, (3000, 3000))
            server = lib / "Demo.olean.server"
            server.write_bytes(b"srv")
            os.utime(server, (3000, 3000))
            _, out, _ = self._run_advisories(steps, root, temp, base="main", pr_body=body)
            self.assertIn("skip  lean (missing or stale build outputs", out)

            # Fresh paired .olean.private, still missing .ilean -> lean runs, flint skips.
            private = lib / "Demo.olean.private"
            private.write_bytes(b"prv")
            os.utime(private, (3000, 3000))
            _, out, _ = self._run_advisories(steps, root, temp, base="main", pr_body=body)
            self.assertIn("ok    lean\nlean-ran\n", out)
            self.assertIn("skip  flint (missing or stale build outputs", out)

            # Fresh .ilean -> both compiled advisories run.
            ilean = lib / "Demo.ilean"
            ilean.write_bytes(b"il")
            os.utime(ilean, (3000, 3000))
            _, out, _ = self._run_advisories(steps, root, temp, base="main", pr_body=body)
            self.assertIn("ok    lean\nlean-ran\n", out)
            self.assertIn("ok    flint\nflint-ran\n", out)

            # Empty pr_commands in --pr mode raises ValueError instead of running a no-op.
            bad_step = (full.AdvisoryStep("bad", "c", ("true",), requires="pr_body"),)
            with self.assertRaisesRegex(ValueError, "no pr_commands"):
                self._run_advisories(bad_step, root, temp, base="main", pr_number=7)

    def test_failing_advisory_keeps_logs_and_returns_nonzero(self):
        steps = (
            full.AdvisoryStep("broken", "c1", ('printf "boom"', "false")),
            full.AdvisoryStep("after", "c2", ("echo still-ran",)),
        )
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / "repo"
            root.mkdir()
            status, out, leftover = self._run_advisories(steps, root, temp)
            self.assertEqual(status, 1)
            self.assertEqual(len(leftover), 1)
            self.assertIn("FAIL  broken\nboom\nok    after\nstill-ran\n", out)
            self.assertIn("Advisory summary: 1 ok, 0 skipped, 1 failed\n", out)
            self.assertIn("Full logs: ", out)

    def test_main_advisory_flags_and_validation(self):
        with tempfile.TemporaryDirectory() as temp:
            body = Path(temp) / "body.md"
            body.write_text("desc\n")
            with patch.object(full.check_vm_map_count, "preflight", return_value=1) as preflight, \
                 patch.object(full, "run_steps", return_value=0) as run_steps, \
                 patch.object(full, "run_advisories", return_value=0) as run_adv:
                self.assertEqual(
                    full.main(["--advisory-only", "--base", "abc", "--pr-body", str(body)]), 0)
                preflight.assert_not_called()
                run_steps.assert_not_called()
                run_adv.assert_called_once_with(
                    full.ADVISORY_STEPS, "abc", pr_body=body.resolve(), pr_number=None)

            with patch.object(full.check_vm_map_count, "preflight", return_value=0), \
                 patch.object(full, "run_steps", return_value=0) as run_steps, \
                 patch.object(full, "run_advisories", return_value=1) as run_adv:
                self.assertEqual(full.main(["--advisories", "--pr", "123"]), 1)
                run_steps.assert_called_once()
                run_adv.assert_called_once_with(
                    full.ADVISORY_STEPS, "origin/main", pr_body=None, pr_number=123,
                    fresh_build=True)

            # A failed required build must NOT pass fresh_build=True to run_advisories.
            with patch.object(full.check_vm_map_count, "preflight", return_value=0), \
                 patch.object(full, "run_steps", return_value=1), \
                 patch.object(full, "run_advisories", return_value=0) as run_adv:
                self.assertEqual(full.main(["--advisories"]), 1)
                run_adv.assert_called_once_with(
                    full.ADVISORY_STEPS, "origin/main", pr_body=None, pr_number=None,
                    fresh_build=False)

            for bad in (
                ["--advisories", "--advisory-only"],
                ["--pr", "12"],
                ["--pr-body", str(body)],
                ["--advisory-only", "--pr", "0"],
                ["--advisory-only", "--pr", "12", "--pr-body", str(body)],
                ["--advisory-only", "--pr-body", str(Path(temp) / "missing.md")],
            ):
                with self.subTest(argv=bad), patch("sys.stderr", io.StringIO()):
                    with self.assertRaises(SystemExit) as exc:
                        full.main(bad)
                    self.assertEqual(exc.exception.code, 2)

    def test_check_sh_pre_push_skips_cache_bootstrap_and_forwards_args(self):
        with tempfile.TemporaryDirectory(prefix="check-sh-prepush-") as temp:
            root = Path(temp).resolve()
            (root / "scripts/cache").mkdir(parents=True)
            (root / "sub").mkdir()
            (root / "sub/body.md").write_text("pr body\n")
            shutil.copy2(REPO / "scripts/check.sh", root / "scripts/check.sh")
            for stub in ("scripts/check_operator_manual.py", "scripts/test_operator_manual.py"):
                (root / stub).write_text("raise SystemExit(0)\n")
            (root / "scripts/check_vm_map_count.py").write_text("raise SystemExit(99)\n")
            log = root / "calls.txt"
            recorder = (
                "#!/usr/bin/env python3\nimport os, sys\n"
                "with open(os.environ['CALL_LOG'], 'a') as fh:\n"
                "    fh.write('|'.join([os.path.basename(sys.argv[0]), *sys.argv[1:]]) + '\\n')\n"
            )
            for path in ("scripts/cache/ensure.sh", "scripts/full_check.py"):
                target = root / path
                target.write_text(recorder)
                target.chmod(0o755)
            env = {**os.environ, "CALL_LOG": str(log), "TMPDIR": str(root)}
            env.pop("COMPLEXITYLIB_CACHE_CHECK_STARTED", None)
            res = subprocess.run(
                ["bash", str(root / "scripts/check.sh"), "--pre-push",
                 "--base", "my-base", "--pr-body", "body.md"],
                cwd=root / "sub", env=env, capture_output=True, text=True,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertEqual(
                log.read_text().splitlines(),
                [f"full_check.py|--advisory-only|--base|my-base|--pr-body|{root / 'sub/body.md'}"],
            )
            for bad in (
                ("--pre-push", "--quick"),
                ("--pre-push", "--focused"),
                ("--pre-push", "--no-full-fallback"),
                ("--pr", "7"),
                ("--pre-push", "--pr", "7", "--pr-body", "body.md"),
            ):
                with self.subTest(args=bad):
                    err = subprocess.run(
                        ["bash", str(root / "scripts/check.sh"), *bad],
                        cwd=root, env=env, capture_output=True, text=True,
                    )
                    self.assertEqual(err.returncode, 2)


class AdvisoryNoticeTests(unittest.TestCase):
    """Advisory notices run early on pull requests and never block `ci-checks`."""

    def setUp(self):
        self.text = WORKFLOW.read_text()

    def test_pr_notices_job_is_independent_nonblocking_and_pull_request_only(self):
        lines = job_lines(self.text, "pr-notices")
        header = "\n".join(lines[:lines.index("    steps:")])
        self.assertIn("if: github.event_name == 'pull_request'", header)
        self.assertNotIn("needs:", header)
        self.assertIn("contents: read", header)
        self.assertIn("pull-requests: read", header)
        aggregator = "\n".join(job_lines(self.text, AGGREGATOR_JOB))
        self.assertNotIn("pr-notices", aggregator)
        steps = {s["name"]: s for s in job_steps(self.text, "pr-notices") if "name" in s}
        self.assertEqual(set(steps), PR_NOTICE_NAMES)
        for name, step in steps.items():
            with self.subTest(step=name):
                # The title check is the one step that may fail the job.
                self.assertEqual(step.get("continue-on-error"),
                                 None if name == "PR title" else "true")
                self.assertIn("timeout-minutes", step)
        self.assertIn("--fetch-deps", steps["PR description names (advisory)"]["run"])

    def test_parallel_definition_notices_run_right_after_lint_and_upload_early_summary(self):
        lean_steps = job_steps(self.text, "lean-checks")
        names = [s.get("name") for s in lean_steps]
        parallel_idx = names.index("Parallel-definition and duplicate-statement notices (advisory)")
        tactic_idx = names.index("Tactic adoption and hygiene notice (advisory)")
        pure_idx = names.index("Unused private and pure-lemma imports (advisory)")
        upload_idx = names.index("Upload early Lean advisory notices")
        self.assertGreater(parallel_idx, names.index("lake lint"))
        self.assertEqual(tactic_idx, parallel_idx + 1)
        self.assertEqual(pure_idx, tactic_idx + 1)
        self.assertEqual(upload_idx, pure_idx + 1)
        self.assertLess(upload_idx, names.index("Post-build audits"))
        parallel_step = lean_steps[parallel_idx]
        tactic_step = lean_steps[tactic_idx]
        pure_step = lean_steps[pure_idx]
        upload_step = lean_steps[upload_idx]
        for step in (parallel_step, tactic_step, pure_step):
            self.assertEqual(step.get("if"), "github.event_name == 'pull_request'")
            self.assertEqual(step.get("continue-on-error"), "true")
            self.assertIn("lean-advisory-notices.md", step["run"])
            self.assertIn("--summary-file", step["run"])
            self.assertNotIn("| tee", step["run"])
        self.assertIn("scripts/frontier_lint.py tactics", tactic_step["run"])
        self.assertIn("scripts/frontier_lint.py dead-code --pure-imports", pure_step["run"])
        self.assertEqual(upload_step.get("if"), "github.event_name == 'pull_request'")
        self.assertEqual(upload_step.get("continue-on-error"), "true")

    def test_parallel_definition_step_excludes_workflow_commands_and_marks_failures_incomplete(self):
        lean_steps = job_steps(self.text, "lean-checks")
        script = next(s["run"] for s in lean_steps
                      if s.get("name") == "Parallel-definition and duplicate-statement notices (advisory)")
        with tempfile.TemporaryDirectory(prefix="advisory-step-") as tmp:
            tmp_path = Path(tmp)
            env_git = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t",
                       "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"}
            origin = tmp_path / "origin.git"
            subprocess.run(["git", "init", "--bare", "-q", str(origin)], check=True, env=env_git)
            work = tmp_path / "work"
            work.mkdir()
            subprocess.run(["git", "init", "-q"], cwd=work, check=True, env=env_git)
            subprocess.run(["git", "remote", "add", "origin", str(origin)], cwd=work, check=True)
            (work / "README").write_text("base\n")
            subprocess.run(["git", "add", "README"], cwd=work, check=True)
            subprocess.run(["git", "-c", "commit.gpgsign=false", "commit", "-qm", "base"],
                           cwd=work, check=True, env=env_git)
            base_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=work, text=True).strip()
            subprocess.run(["git", "push", "-q", "origin", "HEAD:refs/heads/main"], cwd=work, check=True)
            (work / "scripts/ci").mkdir(parents=True)
            shutil.copy(REPO / "scripts/ci/comparison_base.sh", work / "scripts/ci")

            def run_step(stub_body: str, recorded_base: str = base_sha) -> tuple[int, str, str, str]:
                (work / "scripts/parallel_defs.py").write_text(stub_body, encoding="utf-8")
                runner_temp = tmp_path / "runner_temp"
                shutil.rmtree(runner_temp, ignore_errors=True)
                runner_temp.mkdir()
                step_summary = tmp_path / "step_summary.md"
                step_summary.write_text("", encoding="utf-8")
                res = subprocess.run(
                    ["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
                    cwd=work,
                    env={**os.environ, "RUNNER_TEMP": str(runner_temp),
                         "GITHUB_STEP_SUMMARY": str(step_summary),
                         "GITHUB_EVENT_NAME": "pull_request", "RECORDED_BASE": recorded_base},
                    capture_output=True, text=True,
                )
                artifact_md = (runner_temp / "lean-advisory-notices.md").read_text(encoding="utf-8")
                return res.returncode, res.stdout, artifact_md, step_summary.read_text(encoding="utf-8")

            # 1. Findings emit `::notice` to stdout while artifact & summary get pure Markdown.
            clean_stub = (
                "import os, pathlib, sys\n"
                "args = sys.argv[1:]\n"
                "sf = pathlib.Path(args[args.index('--summary-file') + 1])\n"
                "kinds = ['Parallel-definition', 'Duplicate-statement'] if '--both' in args else (\n"
                "    ['Duplicate-statement'] if '--theorems' in args else ['Parallel-definition'])\n"
                "for kind in kinds:\n"
                "    md = f'### {kind} notice (advisory)\\n\\n1 candidate.\\n'\n"
                "    print(md, end='')\n"
                "    sf.open('a').write(md)\n"
                "    open(os.environ['GITHUB_STEP_SUMMARY'], 'a').write(md)\n"
                "    print(f'::notice title=Possible {kind.lower()}::candidate')\n"
            )
            rc, stdout, artifact_md, summary_md = run_step(clean_stub)
            self.assertEqual(rc, 0)
            self.assertIn("::notice title=Possible parallel-definition::", stdout)
            self.assertIn("::notice title=Possible duplicate-statement::", stdout)
            self.assertIn("### Parallel-definition notice (advisory)", artifact_md)
            self.assertIn("### Duplicate-statement notice (advisory)", artifact_md)
            self.assertNotIn("::notice", artifact_md)
            self.assertEqual(artifact_md, summary_md)

            # 2. If the combined scanner crashes non-zero, status is preserved (not masked) and
            #    incomplete coverage is explicit in the artifact and summary.
            crash_stub = (
                "import sys\n"
                "sys.exit(2)\n"
            )
            rc, _, artifact_md, summary_md = run_step(crash_stub)
            self.assertEqual(rc, 2)
            self.assertIn("**Incomplete advisory check:** `parallel_defs.py --both` exited with status 2.",
                          artifact_md)
            self.assertIn("**Incomplete advisory check:**", summary_md)

            # A missing commit must leave both scans explicitly incomplete.
            subprocess.run(["git", "remote", "set-url", "origin", str(tmp_path / "missing.git")],
                           cwd=work, check=True)
            rc, _, artifact_md, summary_md = run_step(clean_stub, "0" * 40)
            self.assertNotEqual(rc, 0)
            self.assertIn("**Incomplete advisory check:** resolution of comparison base",
                          artifact_md)
            self.assertIn("neither duplication scan ran", summary_md)

            # The first parent is local and wins over a stale PR event even during an outage.
            subprocess.run(["git", "commit", "--allow-empty", "-qm", "second"],
                           cwd=work, check=True, env=env_git)
            self.assertEqual(run_step(clean_stub, "0" * 40)[0], 0)
            # A group must still compare against its recorded base.
            group = subprocess.run(["bash", "scripts/ci/comparison_base.sh"], cwd=work,
                                   env={**os.environ, "GITHUB_EVENT_NAME": "merge_group",
                                        "RECORDED_BASE": "0" * 40}, capture_output=True)
            self.assertNotEqual(group.returncode, 0)


# Lean/Lake-dependent Python test modules under `scripts/` that are intentionally NOT separately
# wired into mirrored `full_check.STEPS`, with a brief justification for each.
LEAN_TEST_ALLOWLIST = {
    "scripts/test_cache_mirrors.py":
        "RealLakeMirrorTests uses a self-contained loopback HTTP + Lake fixture without "
        "`.lake/packages` and already runs under 'Test Python tooling' when lake, curl and git "
        "are installed.",
    "scripts/test_quick_check.py":
        "NativeLeanTests uses a self-contained dependency-free Lake fixture and already runs under "
        "'Test Python tooling' whenever the repository toolchain is installed via elan.",
}

_LEAN_GUARD_RE = re.compile(
    r"(?:\b(?:lake|lean|elan|Mathlib)\b|\.lake/"
    r"|TIDY_USAGE_NATIVE|COMPLEXITYLIB_TEST_LAKE_HANDOFF"
    r"|(?:LAKE|LEAN)_[A-Z0-9_]+|[A-Z0-9_]+_(?:LAKE|LEAN)(?:_[A-Z0-9_]+)?"
    r"|DEFAULT_(?:CDCL|LRAT_CHECK|SQL_EVAL)|Lean toolchain)",
    re.IGNORECASE,
)
_LEAN_ENV_VAR_RE = re.compile(
    r"""os\.environ(?:\.get\(\s*|\[\s*)["']([A-Z0-9_]+)["']"""
)
_LEAN_ENV_NAME_RE = re.compile(r"(?:TIDY_USAGE_NATIVE|LAKE|LEAN)")
_INLINE_ENV_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)=(.*)$")


@dataclass(frozen=True)
class LeanTestRequirement:
    guards: tuple[str, ...]
    needs_packages: bool
    required_env_vars: frozenset[str]


def _base_name(expr: ast.expr) -> str:
    if isinstance(expr, ast.Name):
        return expr.id
    if isinstance(expr, ast.Attribute):
        return expr.attr
    return ""


def _lean_test_requirement(path: Path) -> LeanTestRequirement | None:
    """Detect whether a Python test file contains Lean/Lake/compiled-artifact skip guards."""
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    lean_path_vars: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Assign):
            rhs = ast.get_source_segment(src, node.value) or ""
            if ".lake/" in rhs or "mk_all" in rhs:
                for target in node.targets:
                    if isinstance(target, ast.Name):
                        lean_path_vars.add(target.id)

    guards: list[str] = []
    needs_packages = False
    required_env_vars: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ClassDef):
            for base in node.bases:
                if _base_name(base) == "IsolatedLakeFixture":
                    guards.append(f"L{node.lineno}: class {node.name} inherits IsolatedLakeFixture")
        if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            for dec in node.decorator_list:
                if not isinstance(dec, ast.Call):
                    continue
                fn = dec.func
                name = fn.attr if isinstance(fn, ast.Attribute) else (
                    fn.id if isinstance(fn, ast.Name) else ""
                )
                if name not in ("skipUnless", "skipIf"):
                    continue
                seg = ast.get_source_segment(src, dec) or ""
                if _LEAN_GUARD_RE.search(seg) or any(
                    re.search(rf"\b{re.escape(var)}\b", seg) for var in lean_path_vars
                ):
                    guards.append(f"L{dec.lineno}: {seg.splitlines()[0]}")
                    if ".lake/packages" in seg:
                        needs_packages = True
                    for env_var in _LEAN_ENV_VAR_RE.findall(seg):
                        if _LEAN_ENV_NAME_RE.search(env_var):
                            required_env_vars.add(env_var)
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Attribute) and fn.attr == "skipTest":
                seg = ast.get_source_segment(src, node) or ""
                if _LEAN_GUARD_RE.search(seg):
                    guards.append(f"L{node.lineno}: {seg.splitlines()[0]}")
                    if ".lake/packages" in seg:
                        needs_packages = True
    if not guards:
        return None
    return LeanTestRequirement(
        guards=tuple(guards),
        needs_packages=needs_packages,
        required_env_vars=frozenset(required_env_vars),
    )


def lean_dependent_test_modules(
    scripts_dir: Path, repo_root: Path
) -> dict[str, LeanTestRequirement]:
    """Map every Lean/Lake-gated `test_*.py` under `scripts_dir` to its detected requirements."""
    found: dict[str, LeanTestRequirement] = {}
    for path in sorted(scripts_dir.rglob("test_*.py")):
        if "__pycache__" in path.parts:
            continue
        req = _lean_test_requirement(path)
        if req is not None:
            found[path.relative_to(repo_root).as_posix()] = req
    return found


def wired_test_modules(
    steps: tuple[full.Step, ...],
    *,
    repo_root: Path = REPO,
) -> dict[str, list[tuple[int, str, dict[str, str]]]]:
    """Map every `test_*.py` explicitly invoked by `python3 ... -m unittest` or `run_python_tests.py --modules`."""
    resolved_repo = repo_root.resolve()
    wired: dict[str, list[tuple[int, str, dict[str, str]]]] = {}
    for index, step in enumerate(steps):
        for command in step.commands:
            try:
                argv = shlex.split(command)
            except ValueError:
                continue
            env = dict(step.env)
            pos = 0
            while pos < len(argv):
                matched = _INLINE_ENV_RE.match(argv[pos])
                if not matched:
                    break
                env[matched.group(1)] = matched.group(2)
                pos += 1
            argv = argv[pos:]
            if not argv or not Path(argv[0]).name.startswith("python"):
                continue
            targets: list[str] = []
            runner_idx = next(
                (i for i, tok in enumerate(argv[1:], start=1) if tok.endswith("run_python_tests.py")),
                None,
            )
            if runner_idx is not None:
                parser = run_python_tests.build_parser()
                try:
                    with contextlib.redirect_stderr(io.StringIO()):
                        parsed = parser.parse_args(argv[runner_idx + 1:])
                except SystemExit:
                    continue
                if parsed.modules is not None:
                    step_cwd = (resolved_repo / step.cwd).resolve() if step.cwd else resolved_repo
                    effective_root = run_python_tests.resolve_root(
                        parsed.root, default_root=resolved_repo, cwd=step_cwd
                    )
                    start_dir = run_python_tests.resolve_start_dir(parsed.start_dir, effective_root)
                    selected, resolve_errors = run_python_tests.resolve_explicit_modules(
                        start_dir, parsed.modules, root=effective_root
                    )
                    if not resolve_errors:
                        for _, mod_path in selected:
                            try:
                                rel = mod_path.resolve().relative_to(resolved_repo).as_posix()
                            except ValueError:
                                rel = mod_path.as_posix()
                            targets.append(rel)
                for target in targets:
                    wired.setdefault(target, []).append((index, step.name, env))
                continue
            try:
                m_idx = argv.index("-m")
            except ValueError:
                continue
            if m_idx + 1 >= len(argv) or argv[m_idx + 1] != "unittest":
                continue
            args = argv[m_idx + 2:]
            if args and args[0] == "discover":
                start_dir = step.cwd or "."
                pattern = "test*.py"
                i = 1
                while i < len(args):
                    if args[i] in ("-s", "--start-directory") and i + 1 < len(args):
                        start_dir = args[i + 1]
                        i += 2
                    elif args[i] in ("-p", "--pattern") and i + 1 < len(args):
                        pattern = args[i + 1]
                        i += 2
                    else:
                        i += 1
                if pattern.endswith(".py") and not any(ch in pattern for ch in "*?["):
                    targets.append((Path(start_dir) / pattern).as_posix().lstrip("./"))
            else:
                for token in args:
                    if token.startswith("-"):
                        continue
                    if token.endswith(".py"):
                        rel = Path(step.cwd, token) if step.cwd else Path(token)
                        targets.append(rel.as_posix().lstrip("./"))
                    else:
                        parts = token.split(".")
                        test_idx = next(
                            (i for i, part in enumerate(parts) if part.startswith("test_")),
                            None,
                        )
                        if test_idx is None:
                            continue
                        prefix = list(Path(step.cwd).parts) if step.cwd else []
                        mod_path = Path(*prefix, *parts[:test_idx + 1]).with_suffix(".py")
                        targets.append(mod_path.as_posix())
            for target in targets:
                wired.setdefault(target, []).append((index, step.name, env))
    return wired


def lean_test_coverage_problems(
    scripts_dir: Path,
    repo_root: Path,
    steps: tuple[full.Step, ...],
    allowlist: dict[str, str],
) -> list[str]:
    """Report Lean/Lake-gated test modules missing from `steps` and `allowlist`, or misconfigured."""
    problems: list[str] = []
    lean_modules = lean_dependent_test_modules(scripts_dir, repo_root)
    wired = wired_test_modules(steps, repo_root=repo_root)
    build_index = next((i for i, step in enumerate(steps) if step.name == "lake build"), -1)

    for rel_path, req in sorted(lean_modules.items()):
        in_wired = rel_path in wired
        in_allow = rel_path in allowlist
        if not in_wired and not in_allow:
            problems.append(
                f"{rel_path}: Lean/Lake-dependent test module is neither wired into full_check "
                f"nor listed in LEAN_TEST_ALLOWLIST ({req.guards[0]})"
            )
        if in_wired and in_allow:
            problems.append(
                f"{rel_path}: already wired into full_check; remove redundant entry from "
                "LEAN_TEST_ALLOWLIST"
            )
        if in_wired:
            entries = wired[rel_path]
            for env_var in sorted(req.required_env_vars):
                if not any(env.get(env_var) == "1" for _, _, env in entries):
                    problems.append(
                        f"{rel_path}: requires {env_var}=1, but no full_check step wiring it "
                        f"sets {env_var}=1"
                    )
            if req.needs_packages and build_index >= 0:
                if not any(step_index > build_index for step_index, _, _ in entries):
                    problems.append(
                        f"{rel_path}: requires `.lake/packages`, so it must be wired after "
                        "'lake build'"
                    )

    for rel_path, reason in sorted(allowlist.items()):
        if not reason.strip():
            problems.append(f"{rel_path}: LEAN_TEST_ALLOWLIST entry needs a non-empty justification")
        if rel_path not in lean_modules:
            problems.append(
                f"{rel_path}: stale LEAN_TEST_ALLOWLIST entry (not a Lean/Lake-dependent test module)"
            )
    return problems


class LeanTestCoverageParityTests(unittest.TestCase):
    """Every Lean/Lake-gated `scripts/test_*.py` module must be wired into `full_check` or allowlisted."""

    def test_repository_lean_test_modules_are_wired_or_allowlisted(self):
        problems = lean_test_coverage_problems(REPO / "scripts", REPO, full.STEPS, LEAN_TEST_ALLOWLIST)
        self.assertEqual(problems, [], "\n".join(problems))
        wired = wired_test_modules(full.STEPS)
        build = next(i for i, step in enumerate(full.STEPS) if step.name == "lake build")
        for suite in ("lean_outputs", "tidy_usage", "diff_test_sat", "diff_test_sql", "pb_cli"):
            with self.subTest(suite=suite):
                entries = wired[f"scripts/test_{suite}.py"]
                self.assertTrue(any(i > build for i, _, _ in entries))

    def test_unwired_missing_env_prebuild_and_stale_allowlist_are_reported(self):
        with tempfile.TemporaryDirectory(prefix="lean-test-parity-") as tmp:
            root = Path(tmp)
            scripts = root / "scripts"
            scripts.mkdir()
            # 1. Unwired `.lake/packages` suite -> flagged.
            (scripts / "test_unwired_pkg.py").write_text(
                'import shutil, unittest\n'
                '@unittest.skipUnless(shutil.which("lake") and (ROOT / ".lake/packages").is_dir(), "needs lake")\n'
                'class T(unittest.TestCase): pass\n',
                encoding="utf-8",
            )
            # 2. Wired env-gated suite missing its env var -> flagged.
            (scripts / "test_missing_env.py").write_text(
                'import os, unittest\n'
                '@unittest.skipUnless(os.environ.get("FOO_LEAN_NATIVE") == "1", "opt in")\n'
                'class T(unittest.TestCase): pass\n',
                encoding="utf-8",
            )
            # 3. `.lake/packages` suite wired BEFORE `lake build` -> flagged.
            (scripts / "test_prebuild_pkg.py").write_text(
                'import shutil, unittest\n'
                '@unittest.skipUnless(shutil.which("lake") and (ROOT / ".lake/packages").is_dir(), "needs lake")\n'
                'class T(unittest.TestCase): pass\n',
                encoding="utf-8",
            )
            # 4. Unwired `skipTest` Lean toolchain guard -> flagged.
            (scripts / "test_unwired_skiptest.py").write_text(
                'import unittest\n'
                'class T(unittest.TestCase):\n'
                '    def setUp(self):\n'
                '        self.skipTest("installed Lean toolchain unavailable")\n',
                encoding="utf-8",
            )
            # 5. Unwired `IsolatedLakeFixture` subclass -> flagged.
            (scripts / "test_unwired_fixture.py").write_text(
                'class T(cache_tests.IsolatedLakeFixture): pass\n',
                encoding="utf-8",
            )
            # 6. Wired AND allowlisted -> redundant allowlist entry flagged.
            (scripts / "test_both.py").write_text(
                'import shutil, unittest\n'
                '@unittest.skipUnless(shutil.which("lean"), "needs Lean")\n'
                'class T(unittest.TestCase): pass\n',
                encoding="utf-8",
            )
            # 7. Non-Lean skip guards -> NOT flagged.
            (scripts / "test_non_lean.py").write_text(
                'import os, shutil, sys, unittest\n'
                '@unittest.skipUnless(shutil.which("git") and sys.platform == "linux", "needs git")\n'
                '@unittest.skipUnless(os.environ.get("CACHE_ORIGIN_NGINX_TEST") == "1", "nginx")\n'
                'class T(unittest.TestCase): pass\n',
                encoding="utf-8",
            )
            fake_steps = (
                full.Step("Pre-build check", ("python3 -B -m unittest scripts/test_prebuild_pkg.py",)),
                full.Step("lake build", ("lake build",)),
                full.Step("Post-build check", (
                    "python3 -B -m unittest scripts/test_missing_env.py",
                    "python3 -B -m unittest scripts/test_both.py",
                )),
            )
            allowlist = {
                "scripts/test_both.py": "redundant justification",
                "scripts/test_non_lean.py": "stale non-Lean entry",
                "scripts/test_missing_file.py": "stale missing file",
            }
            problems = lean_test_coverage_problems(scripts, root, fake_steps, allowlist)
            joined = "\n".join(problems)
            self.assertIn("scripts/test_unwired_pkg.py: Lean/Lake-dependent", joined)
            self.assertIn("scripts/test_missing_env.py: requires FOO_LEAN_NATIVE=1", joined)
            self.assertIn("scripts/test_prebuild_pkg.py: requires `.lake/packages`", joined)
            self.assertIn("scripts/test_unwired_skiptest.py: Lean/Lake-dependent", joined)
            self.assertIn("scripts/test_unwired_fixture.py: Lean/Lake-dependent", joined)
            self.assertIn("scripts/test_both.py: already wired into full_check", joined)
            self.assertIn("scripts/test_non_lean.py: stale LEAN_TEST_ALLOWLIST", joined)
            self.assertIn("scripts/test_missing_file.py: stale LEAN_TEST_ALLOWLIST", joined)
            # Confirm non-Lean module itself is not detected as Lean-dependent.
            detected = lean_dependent_test_modules(scripts, root)
            self.assertNotIn("scripts/test_non_lean.py", detected)

    def test_runner_modules_resolve_start_dir_regardless_of_flag_order(self):
        with tempfile.TemporaryDirectory(prefix="runner-wiring-") as tmp:
            root = Path(tmp)
            scripts = root / "scripts"
            checks = root / "checks"
            pkg = checks / "sub"
            scripts.mkdir()
            pkg.mkdir(parents=True)
            (pkg / "__init__.py").write_text("", encoding="utf-8")
            lean_body = (
                'import shutil, unittest\n'
                '@unittest.skipUnless(shutil.which("lean"), "needs lean")\n'
                'class T(unittest.TestCase): pass\n'
            )
            (scripts / "test_example.py").write_text(lean_body, encoding="utf-8")
            (pkg / "test_example.py").write_text(lean_body, encoding="utf-8")

            steps = (
                full.Step("lake build", ("lake build",)),
                full.Step(
                    "Post-build check",
                    (
                        "python3 -B scripts/ci/run_python_tests.py "
                        "--modules sub.test_example --start-dir checks",
                    ),
                ),
            )
            wired = wired_test_modules(steps, repo_root=root)
            self.assertIn("checks/sub/test_example.py", wired)
            self.assertNotIn("scripts/sub/test_example.py", wired)
            self.assertNotIn("scripts/test_example.py", wired)
            # `scripts/test_example.py` must NOT be credited when `--start-dir checks` appears after `--modules`.
            problems = lean_test_coverage_problems(scripts, root, steps, {})
            self.assertTrue(
                any("scripts/test_example.py: Lean/Lake-dependent" in p for p in problems),
                problems,
            )

            # A step running from a subdirectory (`cwd="subcwd"`) with no `--root` still defaults
            # to the repository root, while a relative explicit `--root` resolves from `step.cwd`.
            subcwd = root / "subcwd"
            alt_pkg = subcwd / "alt_root" / "checks"
            alt_pkg.mkdir(parents=True)
            (alt_pkg / "test_alt.py").write_text(lean_body, encoding="utf-8")
            cwd_steps = (
                full.Step("lake build", ("lake build",)),
                full.Step(
                    "Subdir default root",
                    (
                        "python3 -B ../scripts/ci/run_python_tests.py "
                        "--modules sub.test_example --start-dir checks",
                    ),
                    cwd="subcwd",
                ),
                full.Step(
                    "Subdir relative root",
                    (
                        "python3 -B ../scripts/ci/run_python_tests.py "
                        "--root alt_root --modules test_alt --start-dir checks",
                    ),
                    cwd="subcwd",
                ),
            )
            wired_cwd = wired_test_modules(cwd_steps, repo_root=root)
            self.assertIn("checks/sub/test_example.py", wired_cwd)
            self.assertIn("subcwd/alt_root/checks/test_alt.py", wired_cwd)


if __name__ == "__main__":
    unittest.main()
