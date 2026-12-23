/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.Basic
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.CPA
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.IntCtxt
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime

/-!
# Extended-Nonce AEAD via Subkey Derivation

This umbrella module re-exports generic subkey-derivation nonce extension over
`Cslib.Crypto.NonceCipher` (used by `c2sp.org/XAES-256-GCM` [C2SPXAES256GCM] and similar
nonce-extending AEAD modes), organized into four focused submodules separating the probabilistic
security reductions (`Basic`, `CPA`, `IntCtxt`) from the direct Turing-machine encodings and
strict oracle-PPT certificates (`PolyTime`) (note that `Basic` transitively imports
`CslibFrontier.Crypto.Computational.Encryption.NonceBased`'s `INDCPA` dependencies via
`Cslib.Crypto.NonceCipher`):

1. `CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.Basic`: concrete CPA and INT-CTXT
   advantages (`NonceCipher.cpaAdvantage`, `NonceCipher.intCtxtAdvantage`) over the canonical
   `NonceBased` games, the generic construction `extendNonceCipher` and
   `correct_extendNonceCipher`, adaptive distinct-prefix budgets (`PrefixBudgeted`), and
   discovery-order slot lookup (`lookupSlot`).
2. `CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.CPA`: explicit multi-prefix IND-CPA
   reduction (`kdfCPAReduction`, `hybridCPAReduction`, `cpaAdvantage_extendNonceCipher_le`) and
   a concrete finite one-time-pad non-vacuity witness.
3. `CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.IntCtxt`: explicit multi-prefix INT-CTXT
   reduction (`kdfIntCtxtReduction`, `slotIntCtxtReduction`,
   `intCtxtAdvantage_extendNonceCipher_le`) and a concrete single-prefix one-time-MAC
   non-vacuity witness.
4. `CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime`: uniform parameterized strict
   oracle-PPT certificates (`isOraclePPTOn_kdfCPAReduction`, `isOraclePPTOn_hybridCPAReduction`,
   `isOraclePPTOn_kdfIntCtxtReduction`, `isOraclePPTOn_slotIntCtxtReduction`) over shared
   `Cslib.Probability.PolyCodec` (`Computability.Probabilistic.Oracle.Codec`) and canonical
   `NonceCipher.encEncQuery` / `NonceCipher.encForgery` (`NonceBased`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed pp. 201–202) and Section 9.5 (associated-data syntax,
  Definition 9.7, Attack Game 9.3, and Definition 9.8, printed pp. 378–379).
* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/
