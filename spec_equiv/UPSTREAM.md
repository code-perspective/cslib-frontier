# Upstream Attribution and Build Instructions (`spec_equiv/`)

## Upstream Reference Corpus

The reference specifications under `vendor/standards/Standards/` are vendored from:

- **Repository:** `https://github.com/anthropics/crypto-notes`
- **Subdirectory:** `notes/000014-standards/lean/Standards/`
- **Pinned commit:** `a9d52cd52f439085d5bcb306a8c318cd258878e9`
- **Copyright:** `Copyright (c) 2026 Anthropic PBC`
- **License:** Dual-licensed under `MIT OR CC0-1.0` (full license texts preserved verbatim in [`LICENSE-MIT`](./LICENSE-MIT) and [`LICENSE-CC0`](./LICENSE-CC0))

## Integrity and Porting Policy

- **Zero normative edits:** Every top-level `vendor/standards/Standards/*.lean` file (`96` files) and every `vendor/standards/Standards/*/Requirements.lean` file (`28` files) is byte-for-byte identical to upstream commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`.
- **Tactic-only Lean `v4.34.1 -> v4.38.0-rc2` compatibility patch:** The exact diff from upstream `notes/000014-standards/lean/Standards/` is recorded in [`port.patch`](./port.patch) and explained hunk-by-hunk in [`PORT_NOTES.md`](./PORT_NOTES.md). Every hunk touches only tactic proof scripts in secondary `Lemmas.lean` or `Fast.lean` files, with zero edits to definitions, constants, or theorem statements.
- **Standalone subproject:** `spec_equiv/` has its own `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`, requiring `cslib-frontier` via `path = ".."` and reusing `../.lake/packages`. Root `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and `CslibFrontier/` remain completely untouched.

## How to Build and Verify

From the repository root (after restoring or building the `cslib-frontier` cache as usual):

```bash
cd spec_equiv
lake build
```

To build a single equivalence module (for example FIPS 180-4 SHA-2):

```bash
cd spec_equiv
lake build SpecEquiv.Fips180SHA2
```

To audit axioms on any exported equivalence theorem:

```bash
cd spec_equiv
lake env lean --stdin <<'EOF'
import SpecEquiv.Fips180SHA2
#print axioms SpecEquiv.Fips180SHA2.sha256_equiv
#print axioms SpecEquiv.Fips180SHA2.sha512_equiv
EOF
```

Every exported equivalence theorem in `SpecEquiv.*` compiles with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and depends strictly on a subset of Lean's standard axioms `{propext, Classical.choice, Quot.sound}`.
