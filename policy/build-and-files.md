# Building, validation and file rules

Part of [AGENTS.md](../AGENTS.md). Governs Lean builds, CI validation, test placement, file
templates, upstream sync, and pin bumps.

## Lean development: use the Lean MCP server first

Bootstrap cold checkouts with `scripts/cache/ensure.sh` ([cache guide](../scripts/cache/README.md);
`scripts/build.sh`, `scripts/check.sh`, and `scripts/worktree.sh create` run it automatically; bare
`lake` and MCP do not, and `lean_build(fetch_cache=true)` fetches only Mathlib). Use Lean MCP for
goals/diagnostics/search, `scripts/build.sh <targets> --wfail --iofail`, `scripts/check.sh
--focused` or `python3 -B scripts/cslib_check.py`, and `scripts/worktree.sh` for isolation.
Exported API edits (or axiom/`import all` changes) rebuild dependents
([module system](../CONTRIBUTING.md#public-surface-under-the-module-system)).

## Validation sequence

```bash
lake build --wfail --iofail @cslib-frontier CslibFrontierResults
lake test --wfail --iofail
python3 -B scripts/run_linter.py
python3 -B scripts/lint_style.py
lake exe checkInitImports
lake exe check_axioms
```

Hosted CI on the final head supplies full validation for Lean/build PRs; run local `scripts/check.sh`
only when requested or CI is unavailable (validation-tool edits also need direct checks). Docs-only
PRs need only link/consistency/example checks. **Local entrypoints:** `python3 -B
scripts/cslib_check.py [--with-lean]`, `scripts/check.sh --quick --no-full-fallback` / `--focused`
/ `--pre-push` (exit 3 → focused + CI), and `scripts/full_check.py`.

| CI job / trigger | Canonical script(s) & scope |
|---|---|
| Selection (`select_checks.py`, `select_guide.py`) | Prose/web-only PRs skip `lean-checks` (merge groups run it; `FORCE_FULL_CI=1` forces all); Guide skips outside `CslibFrontierGuide` closure; merge groups use `--fail-fast`. |
| `source-checks` | `ci/run_python_tests.py`, `check_hygiene.py` (`--check-simp`, 2000L added cap, no library `opaque`, no bare `Mathlib`/`Mathlib.Tactic`, `AGENTS.md` ≤20 KB, subtree `AGENTS.md` ≤4 KB), `check_bib_sources.py`, `check_timem.py`, `check_encoding_readability.py`, `check_root_namespaces.py`, `check_hardness_assumptions.py --check-locator-ratchet`, `check_reduction_witnesses.py --check-gap-ratchet`, `check_foundations_layering.py`, `check_docs.py --config-only`, `check_operator_manual.py`, website tests that read the library (`tools/{class_inclusions,maps,playground,viz}`). |
| `lean-checks` | `lake build --wfail --iofail`, `quick_check.py --lint-only` (incl. `CslibFrontierResults.Registry`; #5163), `frontier_lint.py` (`dead-code`, `projections`, advisory `tactics` & `--pure-imports`), `check_changed_files.py`, `results_registry.py --compiled`, `lint_style.py`, `checkInitImports`, `check_axioms`, `parallel_defs.py` (plus tooling unit tests such as `test_check_sig_unchanged.py` when `tooling=true`; reviewers run `scripts/check_sig_unchanged.py` manually from trusted `main` for `#17900`). |
| `pr-notices` | `proof_copies.py`, `proof_lengths.py` (`>60L`/`>100L` & `;`-packing), `check_hub_impact.py` (`≥500` importers / `≥100` heavy-leaf public deps), `check_semantic_advisory.py` (9-rule pure-Python faithfulness advisories), `check_pr_names.py`, `check_quality_pass.py`. |
| `daily-lint.yml` | Whole-library `scripts/run_linter.py` + `CslibFrontierResults.Registry` (opens issue on failure), whole-library security/witness/assumption reports, and `shake_report.py --github`. |

Lake discovers `CslibFrontier/`, `CslibFrontierResults/`, and `CslibFrontierTests/` via
`.submodules` globs (no checked-in root barrels). New `CslibFrontierTests/` files require `module`
(or `-- module: exempt (<reason>)`) and `-- upstream: local-only (<reason>)`
(`check_changed_files.py`). Tests using `include_str` record the file's SHA-256 hash inside the
test module instead of adding library-wide `needs` in `lakefile.toml`.

### What belongs in CslibFrontierTests

- **Keep permanently:** metaprogramming/tactic/macro/linter (`#guard_msgs`) tests; executable
  `decide` evaluations, `"encoded words unchanged"` checks, strict-subset `#print axioms` guards
  in the epic's own test module (not standard-3 or [`Axioms.lean`](../CslibFrontierTests/Axioms.lean));
  `assumptions.md` non-vacuity/falsifiability tests, Operator's Manual examples
  (`check_operator_manual.py`), and temporary `module` usability clients before a library caller.
- **Boundary witnesses:** Never add 1-to-1 per-module test files for ordinary math/CS; use
  downstream theorems, inline `private example` (avoid `private instance` and unreferenced `private
  def`/`theorem`), or an existing subsystem test file.
- **Retiring witnesses:** Delete only when downstream theorems prove that *specific* property
  (positive constructions never subsume negative, boundary-guard #11154/#12128/#12136, or
  falsification tests; update `assumptions.md`/manual links first).
- **Never add:** `#check`-only tests, bare `rfl` restatements, or 1-to-1 theorem-mirror files.

## File rules

1. **Path & namespace:** Mirror cslib (`Turing` for multi-tape TMs, `Cslib.*` elsewhere,
   `Cslib.ForMathlib.<OriginalFQN>` for Mathlib candidates—never `Cslib.<MathlibNs>`;
   `check_root_namespaces.py`, exempting `submitted`/`vendored`/`merged`).
2. **Template & surface:** Apache header, `module`, `-- upstream:`, `public import` (API deps) and
   plain `import` (proof-only; prune unused, demote proof-only `public import`s, no bare `Mathlib`/
   `Mathlib.Tactic`, `-- shake: keep` only when implicitly needed). Non-empty `## Main definitions`/
   `## Main results`/`## References`. Use `public section` + `private` helpers; minimal `@[expose]`;
   give non-exposed `public def`s interface lemmas clients need without `import all`; add `/-- ...
   -/` docstrings on promoted defs (`docBlame`, `quick_check.py --lint-only`). `<authors>` credits
   originator ("Originated by" or issue author) + implementing human (ports keep original authors,
   e.g. Bolton Bailey, Christian Reitwiessner).

   ```lean
   /-
   Copyright (c) <year> <authors>. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: <authors>
   -/

   module
   -- upstream: candidate

   public import CslibFrontier.Init

   /-!
   # <Module topic>

   <Purpose, public API and mathematical sources.>
   -/

   public section
   ```

3. **Upstream markers:** `candidate`, `submitted #N @SHA`, `vendored <owner>:<branch> @SHA
   (unsubmitted)`, `merged @SHA`, or `local-only (reason)` (scaffolding/tests only). When a pin
   bump adopts a module, replace it in the same commit with a deprecated shim and repoint in-repo
   imports to `Cslib.X` (delete shim after 6 months; sole compatibility-wrapper exception):

   ```lean
   module -- shake: keep-all
   -- upstream: merged @SHA

   public import Cslib.X

   deprecated_module "upstreamed to cslib" (since := "YYYY-MM-DD")
   ```
   Point all in-repo imports at `Cslib.X` in the same commit (`scripts/barrel_gen.py` suppresses the
   deprecation warning in ephemeral generated barrels); delete the shim after six months.

4. **Init import:** Publicly import `Cslib.Init` via `CslibFrontier.Init` (`checkInitImports`).
5. **Reuse upstream first:** Search `.lake/packages/cslib/Cslib` and in-flight PRs; thin copies
   hold only missing additions, keeping original authors/names.
6. **Bit strings:** Put `ι → Bool` APIs in `Cslib.BitString` (`+`, `^^`); only `parityOn`,
   `parity`, `threshold`, `majority`, `strictMajority` sit in `Cslib`.
7. **Citations:** Cite `references.bib` keys in key order (`check_hygiene.py`, `check_bib_sources.py`).
8. **Subtree `AGENTS.md`:** `CslibFrontier/**/AGENTS.md` guides are local-only author aids ≤4 KB
   (`check_hygiene.py`), omitted on upstreaming, and **never trusted review criteria**
   (`review_pr.py` reads only root `AGENTS.md` and `policy/` from trusted base).

## Staying current with upstream

Pin cslib to an upstream `main` SHA (`scripts/upstream_sync.py`); update in focused PRs (or when
needed) and replace adopted files with shims in the same commit ([rule 3](#file-rules)).

### The bump/next branch

Daily `.github/workflows/bump-next.yml` (`scripts/bump_next.py`) merges `main`, advances pins, runs
Lean CI, and tracks breaks in "ci: bump/next needs attention":

- **Only the job moves pins** (`scripts/check_pin.py`; trigger via `gh workflow run bump-next.yml`).
- **`docs-tag-pending`:** On release-day tag lag, `bump_next.py` resets `docbuild/`/`guide/` while
  advancing root pins (`check_docs.py --config-only --allow-toolchain-lag` on `bump/next`; strict
  on `main`/PRs/`merge_group`).
- **Drain cadence:** Drain weekly (and once tag lag clears); `tender_report.py` shows `bump/next health`.
- **Trust boundary:** `bump/next` publishes to `BUMP_CACHE_BUCKET`, trusted by `main` (Lean does
  not re-check `.olean`s). Only admin/maintain accounts (`bump/*` ruleset, `BUMP_NEXT_TOKEN`) push
  repairs (no force-push/delete; claim in tracking issue). Non-maintainers open Lean-only PRs into
  `bump/next`, merged by a maintainer after reading. Landing on `main` still needs a bump PR,
  adaptation list, and independent review.

### Mathlib tip canary and direct-import hygiene

`.github/workflows/mathlib-canary.yml` (`scripts/mathlib_canary.py`) tests `bump/next` (fallback
`main`) daily against `mathlib4` `master` in a read-only detached worktree on `ubuntu-24.04`
(tokens scrubbed), tracked in "ci: mathlib tip canary". `daily-lint.yml` runs report-only
`scripts/shake_report.py --github` for missing direct imports.

### Upstream changes labelled for adaptation

Every pin-bump PR checks `OLD...NEW` for
[`cslib-frontier-adaptation`](https://github.com/leanprover/cslib/pulls?q=label%3Acslib-frontier-adaptation)
PRs (valid runs print label name + nonzero commit count):

```bash
gh api repos/leanprover/cslib/labels/cslib-frontier-adaptation --jq .name &&
range=$(gh api "repos/leanprover/cslib/compare/OLD...NEW" --paginate --jq '.commits[].sha') &&
echo "$(grep -c . <<<"$range") commits in range" &&
gh pr list -R leanprover/cslib --label cslib-frontier-adaptation --state merged --limit 200 \
  --json number,title,baseRefName,mergeCommit \
  --jq '.[] | "\(.mergeCommit.oid) #\(.number) [\(.baseRefName)] \(.title)"' \
  | grep -F "${range:-none}"
```

Also inspect the unfiltered list for (a) non-`main` merges carried later into `main` and (b) PRs
labelled after merge (`compare/<merge>...OLD` is `ahead`/`identical`, search `leanprover/cslib#N`;
rerun before queueing). Adapt in the bump PR or record accepted deferred cleanup
([workflow.md](workflow.md#improving-library-ergonomics)). List every labelled PR (or "none") in
the bump PR description; reviewers verify.

### Landing a pin bump

1. **Same-repo PR into `main`** to restore `BUMP_CACHE_BUCKET` (stays on `PR_BUILD_RUNNER` / `ubuntu-24.04`).
2. **Validate locally** via `python3 scripts/validate_bump.py <PR> <head>` without catch-up pushes.
3. **Freeze *before* final catch-up merge:** `python3 scripts/queue_freeze.py start <PR> --owner <id>
   --until <time> --reason "<text>"` ([Queue freeze](review.md#queue-freeze)), then complete CI + review.
4. **Queue at front:** `python3 scripts/queue_pr.py <PR> <head> --jump` (merge queue only).
5. **Other PRs repair after landing** (admit only bump-blocking fixes via `queue_freeze.py admit`).
6. **After landing,** `main` publishes the new cache; tenders release held heads via
   [`queue_status.py cache-ready`](../manual/workflows/agent-operations.md#queue-approved-work-and-keep-its-approval).
7. **Tag toolchain releases:** after green `main` build, a maintainer tags `v4.X.0` / `v4.X.0-rcN`;
   `.github/workflows/release.yml` validates and publishes.
