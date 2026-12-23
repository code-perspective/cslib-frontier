# Contribute and review

A useful contribution gives the next client a clearer theorem, construction or proof interface. Start with the intended mathematical endpoint and a representative use. For a substantial task, agree scope through an existing issue or a new issue after checking for duplicates. `ROADMAP.md` lists directions; it does not assign ownership or guarantee complete prerequisites. The authoritative [contribution process](../../CONTRIBUTING.md) governs the current checkout. [cslib-frontier][complexitylib]

## Design the statement before its proof

Specify the model, encodings, resource convention, uniformity and quantifier order. For a claim of correspondence with a published result, identify the source version and locator and map those choices to the source; original mathematics and internal infrastructure need no cited source, provided their names, docstrings and titles state their actual hypotheses and scope without implying a cited endpoint. For a conditional or restricted milestone, state its restriction and preserve the broader objective. Assuming the difficult endpoint is not constructing it.

A headline theorem assumes only what its source or advertised claim allows—for a security theorem, named hardness assumptions, the adversary's class and properties of components that the cited result takes as given ([security theorems](../programs-crypto-and-probability/security-games-and-primitives.md#security-theorems-and-efficiency-witnesses)). A theorem that assumes a step of the cited proof, a property of an object its proof builds (a reduction, distinguisher, simulator, extractor, hybrid or decoder), a caller-supplied object whose existence or efficiency is what the result proves, unassumed idealized behaviour of the construction's algorithms, or only a fixed instance is not the cited result, however carefully its limitations are listed ([faithful headlines](../../AGENTS.md#faithful-headlines)). When such a conditional statement is a useful, non-vacuous intermediate step, name it for what it proves (`…_of_reduction_le`, `…_of_realization`), open its docstring by saying it is a step or helper, and keep the cited theorem's name, locator, PR title and inventory entry for the statement that matches the source while keeping the objective open. When you later prove that statement, delete or demote the stand-in in the same change. A faithful statement matters more than the milestone: if the endpoint is out of reach, land the honest step and keep the objective open.

Model domain objects, problem instances, certificates, configurations, and multi-field algorithm contexts or states as documented `structure`s rather than tuple `abbrev`s or bare product sets, and declare field-tuple structure encodings with [`enc_structure`](choosing-models.md#write-the-contract-before-the-proof) ([structures for domain objects](../../AGENTS.md#structures-for-domain-objects-and-records)). Where ordinary pairs remain—such as generic combinators or `Instance × List Bool` verifier inputs—bind tuple components by name instead of reaching into nested tuples with chains such as `c.1.2`; CI stops a changed module from adding such chains to its public statements and definition bodies ([named components](../../CONTRIBUTING.md#library-quality-standard)). Write encodings so that readers can see them without parsing the same nested term repeatedly: name a compound encoding that recurs in a module's statements with a documented reducible `abbrev` (not a `local notation`, which CI rejects in changed modules), and keep unary versus binary and representation choices visible in names and docstrings. The [encoding rules](../../AGENTS.md#encodings-in-statements) state when a name is required.

Search CSLib, Mathlib, local modules and the in-flight work recorded in source markers and the [coordination threads](../../CONTRIBUTING.md#upstreaming). Reuse definitions that express the same mathematics. Similar names with different encodings, costs or adversary power prompt a search for a bridge, not an automatic identification of models. The [model-selection chapter](choosing-models.md) gives the questions to settle.

After building, `python3 scripts/parallel_defs.py --theorems --base origin/main` reports possible duplicate statements, including reversed equalities and built-in list lookup by a `Fin` index versus its natural value. It ignores the lookup's bounds proof while retaining the list and index. The report is advisory: a clean report does not replace the search above. Specializations, arbitrary definition unfolding and custom indexing instances are outside its [normalization contract](../../scripts/parallel_defs.py).

## Place the API and preserve its clients

Put general definitions and lemmas in the lowest suitable module imported by their consumers. Prefer a small topic module over a high-fan-out hub when both are mathematically appropriate. Keep specialized constructions with their applications. An exposed definition body is part of its interface: add `@[expose]` only when downstream proofs need it. A section-level `@[expose]` reaches only the section's `def`-kind declarations, and CI rejects a header over a section with nothing to expose. A hidden body that the module itself rewrites with `simp [f]` or `rw [f]` still reaches importers through its equation lemma; see [Public surface under the module system](../../CONTRIBUTING.md#public-surface-under-the-module-system).

Do not copy an argument from one proof into another. Before re-deriving a fact inside a proof, even a short one, search this library, CSLib, Mathlib and core for it: the library's `Nat.mul_add_div_of_lt` in [Div](../../CslibFrontier/Foundations/Data/Nat/Div.lean) and core's `Nat.mul_add_mod_of_lt` already give the quotient and remainder of `k * m + i` by `m` when `i < m`. When a proof you write needs a construction, bound or change of variables that another proof makes and nothing provides it, state it once as a lemma and use it in both, provided the lemma makes both proofs clearer; otherwise leave them. Make the lemma `private` if it is plumbing within one module; place a lemma shared across modules as the previous paragraph describes. Derive a special case, or the same result with another constant, from the general statement instead of copying and editing its proof. A routine side goal of a few lines usually stays inline: extract it only when the lemma states a fact a reader would look up by name, such as a round trip, and replaces a fragile `simpa` or a similar opaque step. A shared lemma pays when each call site can supply its hypotheses directly; one whose hypotheses restate most of what the copied block derives saves nothing. When callers of a routine keep re-deriving the same frame or invariant after each call, state the frame in the routine's specification in a form they can apply, such as a `Finset` of written registers, or prove the invariant's transfer across the call once, as a corollary of that specification. [Reuse routine postconditions and register frames](../algorithms-and-memory/memory-specifications.md#reuse-routine-postconditions-and-register-frames) shows the existing frame rules. [Library quality standard](../../CONTRIBUTING.md#library-quality-standard)

Library paths are intended to migrate from `CslibFrontier.` to `Cslib.` unchanged apart from that prefix. Documented exceptions cover general mathematics destined for Mathlib and project scaffolding. New modules use the Apache header, `module`, upstream marker, API documentation and required public import chain to `CslibFrontier.Init`/`Cslib.Init`. Use `public import` for API dependencies and ordinary `import` for proof-only dependencies. Follow the [exact file template and marker rules](../../AGENTS.md#file-rules).

Public resource statements use plain computability predicates; tidiness remains an internal machine-proof mechanism during migration. Before a supported release, renaming an interface means updating its in-repository clients and removing the superseded API, rather than adding compatibility aliases. Preserve ported files' authors and licenses and cite mathematical sources through the ordered `references.bib` keys. See [upstream coordination and credit](../design-and-assurance/upstream-and-credit.md).

Before handing off an API change, open a representative caller and inspect the work it must do
to use the result. Repeated Boolean-case analysis suggests a matcher characterization; repeated
coordinate arithmetic suggests an embedding range lemma; projection-certificate plumbing suggests
named records and the generated `enc_structure` rules. Use the improved interface in that caller
in the same change. Compare sibling implementations too: a PMF result may specialize a measure
result through an existing conversion theorem, and a game can call the handler its proof already
names. Keep one-proof representation wrappers private while retaining useful mathematical facts.
The [author and reviewer procedure](../../AGENTS.md#check-the-api-through-its-callers) describes
the checks and how to record a concise before/after example without a separate audit report.

## Validate the client, then the change

Begin with diagnostics for the changed file and a representative downstream client. The evidence
that a public API is usable is a `module` client with ordinary imports of it, preferably a library
module; then no test client is needed. A test client such as
[QuantumOracleModule.lean](../../CslibFrontierTests/QuantumOracleModule.lean) is for an API that no
library module uses yet and whose access is in doubt.
A client without `module`, or using `import all` for that API, has broader access and cannot
establish usability for ordinary clients. Intentional internal, metaprogramming and axiom tests
keep their documented access.

For new bundled hypotheses, provide a satisfying instance; use a negative case when it exposes vacuity or a model boundary. A library instance or inline `private example` suffices; do not create a new 1-to-1 per-module test file for ordinary formalizations (see [What belongs in CslibFrontierTests](../../policy/build-and-files.md#what-belongs-in-cslibfrontiertests)).

Lake discovers `CslibFrontier/`, `CslibFrontierResults/`, and `CslibFrontierTests/` via `.submodules` globs (`lakefile.toml`), so adding a library file requires no root aggregator update. Reserve new files under `CslibFrontierTests/` for permanent regression, automation, encoding, executable, assumption, or manual-example tests (and genuine standalone boundary or temporary public-API usability clients; built via a Lake glob). Any test reading committed files with `include_str` records their SHA-256 hashes in the test module (as in `CslibFrontierTests/KiCad/NetlistSubckt.lean`) rather than adding library-wide `needs` on `CslibFrontierTests` in `lakefile.toml` (which invalidates every test module's cache trace), so regenerating a fixture updates and rebuilds that test module (see [build and files](../../policy/build-and-files.md#what-belongs-in-cslibfrontiertests)).

## Choose a local check

Choose the command that answers your question.

| Question | Command | What to watch for |
|---|---|---|
| Did I break a client? | `scripts/check.sh --focused` | Ordinary checkpoint. Defers only an unchanged global axiom leaf. |
| Do I need the global test locally too? | `scripts/check.sh --quick --no-full-fallback` | Includes the affected axiom test. Both modes return 3 for unsupported plans. |
| Does my working tree match the planned PR? | `python3 scripts/pr_preflight.py --title "…" --body-file pr.md` | Includes uncommitted edits. Add `--head HEAD` for committed files and check which steps were skipped. |
| What can I check while editing? | `python3 scripts/quick_check.py --pre-pr` | Checks changed sources. Some checks need fresh outputs. Duplicate theorem search is omitted. |
| What will reviewers see? | `scripts/check.sh --pre-push --pr-body pr.md` | Includes both duplicate scans with fresh outputs. Read the skipped checks in the summary. |

Before writing a large proof, identify its caller and the closest existing result. Explain
the missing step where the result is documented. For a batch of inventory entries, compare a
representative entry against the assumptions inventory before repeating the pattern.

Quick mode (`--quick` or `--focused`) compares against the merge base with local `origin/main` without fetching by default. It includes committed, staged, unstaged and untracked changes and builds affected modules and importing clients when supported (`--focused` defers the unchanged `CslibFrontierTests.Axioms` leaf to hosted CI so leaf edits do not build the full root aggregate). It runs source hygiene on the changed files and the encoding readability ratchet on changed library modules before building, then the declaration linters on the affected library modules and the Lean-native dead-code and projection chain ratchets after building, so an argument that a change leaves unused in a client is reported before CI. A changed ratchet baseline (`scripts/encoding_readability_baseline.json` before building or `scripts/projection_chains_baseline.json` after building) runs its ratchet. An edit to a declared `[[input_file]]` that a library `needs` keeps the quick plan: it rebuilds every module of that library and their importing clients, and the file itself is not a source for the hygiene checks. Any other `needs`, and a `.lean` file declared as an input file, fall back to the full check. A library aggregate whose only edit is the import lines `lake exe mk_all` adds for new modules keeps the quick plan, which then builds the aggregate's importing clients. With `--no-full-fallback` (implied by `--focused`), other non-Lean, unsupported or ambiguous changes, including deletions and renames, report the reason and exit with status 3: run focused checks for the changed files and use hosted CI for full validation. Omitting the flag retains the automatic full-check fallback. Quick success is development feedback, not full integration validation.

Quick mode also runs the changed-file source lints before building (`python3 scripts/check_changed_files.py --source-only`: an `@[expose]` section with nothing to expose and a new test file that only restates signatures) and the Lean-native dead-code and projection-chain checks after building (`python3 scripts/frontier_lint.py dead-code --base origin/main` and `python3 scripts/frontier_lint.py projections --base origin/main`). CI's changed-file step additionally checks module-doc names against build outputs.

On a pull request, `lean-checks` also appends advisory notices for unused plain private imports and unused or proof-only `public import`s of pure-lemma `CslibFrontier.*` modules to `lean-advisory-notices`.
Run `python3 scripts/frontier_lint.py dead-code --pure-imports --base origin/main` after building to reproduce this
advisory. Check the affected modules and their callers when removing an import.

Lean, dependency or build changes need the six Lean gates on the final revision, together with the other required CI checks:

```bash
lake build --wfail --iofail @cslib-frontier CslibFrontierResults
lake exe mk_all --check
lake test --wfail --iofail
lake lint && lake lint -- CslibFrontierResults.Registry
python3 -B scripts/lint_style.py
lake exe checkInitImports
```

`scripts/check.sh` restores available caches and runs every locally reproducible step from CI's parallel `source-checks` and `lean-checks` jobs, whose results feed the required `ci-checks` aggregator, with CI's commands: these gates (`lean-checks` and `full_check.py` build `CslibFrontierResults` and `CslibFrontierTests` inside the `lake build --wfail --iofail` step alongside `@cslib-frontier` so registry and test compilation overlaps with long-pole library modules; pull requests scope `lake lint` to affected library modules plus `CslibFrontierResults.Registry` via `quick_check.py --lint-only` when within thresholds, merge groups and `main` pushes skip it, a daily workflow runs whole-library `lake lint` and `lake lint -- CslibFrontierResults.Registry` on `main`, `scripts/lint_style.py` style-lints both `CslibFrontier` and glob-built `CslibFrontierResults`, and pull requests and merge groups skip Lean-fixture Python tooling unit tests on non-tooling diffs), the Python tooling tests, source hygiene, the encoding readability and projection chain ratchets, documentation pins, and the tidy statement ratchet, result registry and changed-file lints that read the build outputs. [`scripts/full_check.py`](../../scripts/full_check.py) lists the steps and why the rest stay CI-only. After the Lean gates, it also re-elaborates built root-package sources whose outputs Lake restored from the shared local artifact cache without their warnings, including unchanged clients ([diagnosis](troubleshooting.md#diagnose-warnings-that-only-ci-reports)). A successful hosted run covering the final revision supplies this evidence without a duplicate local run. Required CI and merge-group checks still apply. Documentation-only changes need consistency, link and introduced Lean-example checks rather than a whole-library rebuild. Validation-tool changes also need direct checks of their changed behavior. [Validation policy](../../AGENTS.md#validation-sequence)

This split overlaps work rather than removing it. It adds another checkout and runner plus the aggregator's scheduling time, and saves only source-check time that would otherwise extend the slower Lean path. Treat measured wall-time improvements as run-specific rather than a fixed reduction.

## Update procedure pages and registries

Explain the result in its docstrings. Link existing evidence in the PR. Edit the manual only in two cases: a
change to a command, procedure or role updates the workflow or other procedure page that
describes it, and a change to a fact recorded in the
[assumptions inventory](../programs-crypto-and-probability/assumptions.md), the
[bibliography](../sources.md) or the [results inventory](../../results/README.md) updates that
registry. The reference chapters are frozen; do not update them
([policy](../../CONTRIBUTING.md#maintaining-the-manuals)).

An edit that changes the number of lines in a Lean file moves the declarations below it. When a
procedure page or registry links one of them as `File.lean#L120`, repoint the link (for
`[Ns.name](File.lean#Ln)` links, `python3 scripts/check_operator_manual.py --fix-anchors`
repoints unambiguous declaration headers automatically). The checker reports such a link that
no longer starts a declaration, or whose text names a declaration of the linked file that it
does not start. It does not check or repoint the frozen chapters' source links.

Run `python3 scripts/check_operator_manual.py` from the repository root, and check changed
complete Lean clients as above. Changes to agent roles, direction, permissions or
intervention update the [Agent Operator’s Manual](../AGENT_OPERATORS.md). The [maintenance procedure](../MAINTAINING.md)
sets out the human acceptance test and distinguishes live checks from dated history.

## Check the statement readers will see

Readers see the library statement itself: its module documentation, its declaration in the API documentation and any entry of the [results inventory](../../results/README.md) that lists it. Place new `register_result` entries in topic modules under `CslibFrontierResults/Entries/` (discovered automatically by Lake's `.submodules` glob, with no shared aggregator file to regenerate) so concurrent pull requests do not collide on [Entries.lean](../../CslibFrontierResults/Entries.lean); when changing a named theorem's model, encoding, bound or hypotheses, update that documentation and the entry's scope note in whichever module under `CslibFrontierResults/` defines it. Inspect changed rendered pages and declaration links.

The axiom audit checks allowed dependencies of declarations stored in imported CslibFrontier modules. The results registry checks that each listed theorem exists, is public and is a proposition. Neither replaces reading the model and comparing it to the advertised mathematics. See [assurance](../design-and-assurance/assurance.md).

## Make the handoff reviewable

Before pushing or opening a pull request, run through the [one-page preflight checklist](../preflight-checklist.md) alongside `python3 -B scripts/pr_preflight.py`.

Before approval, inspect the CI **Parallel-definition**, **Duplicate-statement**,
**Repeated-proof-block**, **Long-proof**, **High-fan-in module impact** and
**Semantic faithfulness** (`scripts/check_semantic_advisory.py`) notices for the reviewed revision.
Follow the source links, compare both declarations or proof
blocks, and record reuse, generalization or the concrete reason to retain both. Link existing
resolutions instead of repeating them. Skipped or incomplete scans need an explicit coverage
assessment and targeted source checks, following [the review cycle](../../AGENTS.md#review-cycle).
For local commands and matching limits, see [the tooling reference](../../CONTRIBUTING.md#ai-assistance-and-review).

`python3 scripts/check_pr_names.py --pr N` checks backticked declaration names in the PR
description against source text. It recognizes the encoder, `Fields` abbreviation and `_apply`
theorem generated by `enc_structure`, including parameterized commands. This source check
supplements compiled import clients and API review; it does not establish public visibility.

Consider alternative statements, representations, invariants and proof strategies when they make
the mathematics more natural to state, prove and apply. Demonstrate the benefit on actual clients,
preserve the mathematical claim and resource bounds, and complete the cleanup affecting the
contribution before approval. Deferral requires the exceptional disposition described in
[Improving library ergonomics](../../AGENTS.md#improving-library-ergonomics).

For proactive improvement work, run a read-only triage pass over candidates from
`python3 scripts/proof_lengths.py --path CslibFrontier/<Area> --top 30` (checking open PRs with
`gh pr list --state open --limit 300 --json number,isDraft,title,files` and recent refactors with
`git log -n 30 --grep='^refactor' --oneline -- <dir>` first so fleets do not collide or re-triage
the same files). Group sibling declarations in the same file or directory, classify each candidate
as substantial incidental length, essential length or API-blocked length, skip the essential and
API-blocked proofs, and assign or start refactors only on those long for bad reasons
([targeting long proofs](../../policy/workflow.md#targeting-long-proofs)). Fix the underlying cause
and sibling proofs that share it, remove helpers and imports left unused, and report the diagnosis,
before/after proof-body lines (`python3 scripts/proof_lengths.py --file-totals origin/main`),
elaboration cost and what remains long.

Write the PR for a contributor who has not followed the task. Introduce the setting, central
idea and what the change enables, using the
[PR-writing guidance](../../AGENTS.md#writing-in-issues-and-prs). Explain important
limitations and put validation after the explanation, linking detailed evidence.

Link the relevant issue and sources, preserve contributor credit and disclose AI assistance.
State what remains open after a milestone. Push fixes or reply on GitHub. The
[review team](../../review/rubrics/_conduct.md) arranges independent review of the latest
revision, including a fresh reviewer when required, and checks the surrounding code for
duplication. Contributors need no separate re-review request.

### For reviewers

Keep a source approval conditional while notices or other source questions still
need review. When releasing that hold, link the earlier proof/API/caller assessment and record
which remaining questions were resolved; reuse unchanged evidence. The queue helper's `--wait`
option queues automatically when CI passes, so finish any review of newly produced material
before starting it. Use the [helper procedure from trusted current main](agent-operations.md#queue-approved-work-and-keep-its-approval)
without refreshing the approved PR branch, following [Approve and queue](../../AGENTS.md#approve-and-queue).

If the helper sleeps for CI or mergeability, it records the PR body, top-level comments,
submitted reviews and inline threads before sleeping, then rereads their complete discussion
before enqueueing. A change, including an edit to an older comment or a dismissed review,
prints `not queued: its review discussion changed while waiting` and exits with status 1.
Reread the discussion and any holds; once they are resolved and the head remains approved,
rerun that trusted helper for the same approved head. An incomplete discussion read instead
exits with status 2; resolve the reported API error and retry. Check events and reactions alone
do not stop the wait, and an existing queue entry is only reported. This check neither interprets
hold prose nor reads linked issues. GitHub checks the expected head atomically, but provides no
equivalent discussion lease, so a change after the final read can still race with enqueue.

[complexitylib]: ../sources.md#complexitylib
