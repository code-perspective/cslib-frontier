# Lean `v4.34.1 -> v4.38.0-rc2` Port Notes for `Standards/`

- **Upstream source:** `anthropics/crypto-notes`, subdirectory `notes/000014-standards/lean/Standards/` (commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Lean `v4.34.1`, `packages = []`, zero Mathlib).
- **Attribution and License:** Copyright (c) 2026 Anthropic PBC. Dual-licensed under `MIT OR CC0-1.0` (license texts preserved in `LICENSE-MIT` and `LICENSE-CC0`).
- **Target toolchain:** `leanprover/lean4:v4.38.0-rc2` (matching `cslib-frontier` `lean-toolchain`).
- **Patch artifact:** `port.patch` (`274` lines across `13` secondary `Lemmas.lean` / `Fast.lean` files; `23` hunks total).

## 1. Semantics-Preservation and Safety Guarantee

- **Zero normative definition edits:** None of the `96` top-level `Standards/*.lean` files (`8` core modules + `88` RFC/FIPS/SP/SEC/X.690 specification files) and none of the `28` `Standards/*/Requirements.lean` files were modified by even a single character. Every constant, branch, domain check, and algorithm definition is byte-for-byte identical to upstream `a9d52cd52f439085d5bcb306a8c318cd258878e9`.
- **Static safety scan:** All `278` `.lean` files in `vendor/standards/Standards/` contain zero occurrences of `run_cmd`, `elab`, `IO.Process`, `IO.FS`, `unsafe`, `native_decide`, `sorry`, `admit`, `axiom`, `ofReduceBool`, `@[implemented_by]`, or `@[extern]`.
- **Zero theorem-statement changes:** Every hunk in `port.patch` edits tactic proof scripts inside secondary `Lemmas.lean` or `Fast.lean` files only.

## 2. Root Causes of the Three Lean `v4.34.1 -> v4.38.0-rc2` Breakages

Every single hunk in `port.patch` adapts proof tactics in secondary `Lemmas.lean` or `Fast.lean` files to one of three Lean 4 core changes between `v4.34.1` and `v4.38.0-rc2`:

1. **`Nat.repeat` became `@[reducible] def Nat.repeat := @Nat.iterate`:**
   `rw [Nat.repeat]` / `simp [Nat.repeat]` now only unfolds `Nat.repeat` to `Nat.iterate` without firing the recursion equation. Adding `Nat.iterate` (and `← Nat.repeat` when a subsequent tactic matches `Nat.repeat`) restores the exact `v4.34.1` proof step without altering any definition or statement.
2. **`rw [def]` no longer zeta-reduces top-level `let` bindings in unfolded definitions:**
   In `v4.38.0-rc2`, rewriting by a definition whose body begins with `let ...` leaves the `let` binding unreduced, causing subsequent `split`, `rw`, `generalize`, or `congr` tactics to fail to match. Adding `; dsimp only` (or `unfold ...; dsimp only`) restores the exact proof state.
3. **`partial_fixpoint` `.partial_correctness` gained an approximation-monotonicity binder:**
   In Lean `v4.38.0-rc2`, the generated `.partial_correctness` induction principle passes the monotonicity hypothesis between `next` and `ih`. Inserting a discarded `_` binder (`rintro next _ ih ...`) aligns every binder back to its original role.

## 3. Hunk-by-Hunk Breakdown of `port.patch` (13 Secondary Files, 23 Hunks)

| File (all secondary `Lemmas` / `Fast`) | Lines (upstream) | Category | Exact Change |
| --- | --- | --- | --- |
| `Standards/Fips197/Lemmas.lean` | L156 | (1) `Nat.repeat` | `rw [..., Nat.repeat, XTIMES_eq]` -> `rw [..., Nat.repeat, Nat.iterate, XTIMES_eq]` |
| `Standards/Fips197/Lemmas.lean` | L179, L184 | (1) `Nat.repeat` | Added `Nat.iterate` alongside `Nat.repeat` in `rw` and `simp only` |
| `Standards/Fips202/Lemmas.lean` | L143, L148 | (1) `Nat.repeat` | Added `Nat.iterate` alongside `Nat.repeat` in `simp_all` and `simp` |
| `Standards/Fips203/Lemmas.lean` | L299 | (3) `partial_correctness` | `rintro next ih _ â j r h t rfl hold` -> `rintro next _ ih _ â j r h t rfl hold` |
| `Standards/Fips203/Lemmas.lean` | L362 | (1) `Nat.repeat` | `rw [Nat.repeat]` -> `rw [Nat.repeat, Nat.iterate, ← Nat.repeat]` |
| `Standards/Fips204/Lemmas/Sampling.lean` | L148 | (3) `partial_correctness` | `rintro next ih _ a j r h t rfl hold` -> `rintro next _ ih _ a j r h t rfl hold` |
| `Standards/Fips204/Lemmas/Sampling.lean` | L183 | (3) `partial_correctness` | `rintro next ih _ a j r h t rfl hold` -> `rintro next _ ih _ a j r h t rfl hold` |
| `Standards/Fips204/Lemmas/Sampling.lean` | L271 | (3) `partial_correctness` | `rintro next ih _ _ r h t rfl rfl` -> `rintro next _ ih _ _ r h t rfl rfl` |
| `Standards/Fips204/Lemmas/Sampling.lean` | L306 | (3) `partial_correctness` | `rintro next ih _ _ r h` -> `rintro next _ ih _ _ r h` |
| `Standards/Fips204/Lemmas/Sampling.lean` | L336 | (3) `partial_correctness` | `rintro next ih κ (_ \| b) r h` -> `rintro next _ ih κ (_ \| b) r h` |
| `Standards/Fips205/Fast.lean` | L238 | (2) `let` zeta-reduction | Added `; dsimp only` after `rw [..., sha2]` |
| `Standards/Rfc7914/Fast.lean` | L39 | (1) `Nat.repeat` | `simp only [core, Nat.repeat, ← this]` -> `simp only [core, Nat.repeat, Nat.iterate, ← this]` |
| `Standards/Rfc7914/Fast.lean` | L65 | (2) `let` zeta-reduction | Added `; dsimp only` after `rw [..., Salsa]` |
| `Standards/Rfc7914/Lemmas.lean` | L118, L119 | (1) `Nat.repeat` | Added `Nat.iterate` alongside `Nat.repeat` in both `simp` calls |
| `Standards/Rfc7914/Lemmas.lean` | L138 | (1) `Nat.repeat` | Added `Nat.iterate` alongside `Nat.repeat` in `simp` |
| `Standards/Rfc8018/Fast.lean` | L28 | (1) `Nat.repeat` | `rw [Nat.repeat, ...]` -> `rw [Nat.repeat, Nat.iterate, ← Nat.repeat, ...]` |
| `Standards/Rfc8439/Lemmas.lean` | L36 | (1) `Nat.repeat` | Added `Nat.iterate` alongside `Nat.repeat` in `simp +decide only` |
| `Standards/Rfc8439/Lemmas.lean` | L256 | (2) `let` zeta-reduction | Added `; dsimp only at e` after `rw [decrypt_append, decrypt] at e` |
| `Standards/Rfc9106/Fast.lean` | L137 | (2) `let` zeta-reduction | Split `rw [Rfc9106.G, ...]` into `rw [Rfc9106.G]; dsimp only; rw [...]` |
| `Standards/Rfc9106/Lemmas.lean` | L168 | (2) `let` zeta-reduction | Split `rw [← this, finished, fromTo, ...]` into `rw [← this, finished]; dsimp only; rw [fromTo, ...]` |
| `Standards/Sp80038c/Lemmas.lean` | L432 | (2) `let` zeta-reduction | `rw [blocksA]` -> `unfold blocksA; dsimp only` |
| `Standards/Sp80038d/Lemmas.lean` | L81 | (1) `Nat.repeat` | Added `Nat.iterate` alongside `Nat.repeat` in `simp` |
| `Standards/Sp80038d/Lemmas.lean` | L114, L115, L255, L256 | (1) `Nat.repeat` | Added `Nat.iterate` (and `← Nat.repeat` in `succ` steps) alongside `Nat.repeat` |

## 4. Excluded Upstream Subdirectories and Unbuilt Secondary Files

- **`lean/Forms/` (excluded):** Contains `16` alternative computational restatements not imported by `Standards/`. All equivalence proofs target normative `Standards.*` definitions directly, so `Forms/` is excluded.
- **`lean/Run/` and `tools/` (excluded):** Runtime test drivers and scripts are excluded.
- **Unbuilt secondary files (`Standards/*/Kernel.lean` and unimported `Lemmas.lean` files):** Copied verbatim in `vendor/standards/Standards/` and untouched. Future equivalence modules importing an optional `Lemmas.lean` file that hits one of the three Lean `v4.38` patterns above can apply the same proof-only tactic fix and record it in `port.patch`.
