/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Envelope
public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Protocol
public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Security
public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.UCBridge

/-!
# The OPAQUE Augmented PAKE Protocol (RFC 9807)

Umbrella module publicly re-exporting the RFC 9807 OPAQUE-3DH asymmetric PAKE formalization over
the merged RFC 9497 `OPRF` specification (`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec`) and
the pull-based UC `fapake` bridge (`CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE`):

* `CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Envelope`: salted authenticated `Envelope` and
  `CleartextCredentials` (RFC 9807, Section 4), round-trip recovery, and exact tag-mismatch
  authentication-abort characterizations (`recoverEnvelope_eq_none_iff`,
  `recoverEnvelope_eq_some_iff`).
* `CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Protocol`: registration (Section 5) and OPAQUE-3DH
  online AKE with explicit key confirmation (Section 6) directly consuming `RFC9497.blind`,
  `RFC9497.blindEvaluate`, `RFC9497.finalize`, `RFC9497.evaluate`, and
  `RFC9497.finalize_blindEvaluate_eq_evaluate`.
* `CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Security`: pre-compromise password hiding of
  `RegistrationRequest` and `KE1` (directly via `RFC9497.blind_uniform_nonzero` and
  `RFC9497.blind_distrib_eq_of_ne_zero`), coordinate independence of independent per-user secrets
  (RFC 9807, Section 10.11), and idealized input-less offline-oracle `Q / |D|` dictionary-guessing
  bounds conditioned on finite-dictionary `expectedEnvelopeTag` collision-freeness.
* `CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.UCBridge`: pull-based UC protocol wrapper
  `opaqueUCProtocol` sharing `fapake`'s `(Fin 2, APAKEInput, APAKEOutput Key)` interface, using
  actual OPAQUE-3DH session keys with constant polynomial call budgets and honest-agreement,
  deterministic non-collision mismatch-abort, pre-compromise flag-gating, cross-user isolation, and
  write-once `deliverKE1`/`deliverKE2`/`deliverKE3` session terminalization bridges to `fapake`.

## References

* [D. Bourdrez, H. Krawczyk, K. Lewi, and C. A. Wood, *The OPAQUE Augmented
  Password-Authenticated Key Exchange (aPAKE) Protocol*, IRTF RFC 9807, July 2025]
  [BourdrezKrawczykLewiWood2025].
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023] (locator not verified).
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*, Cryptology ePrint Archive, Paper 2018/163][JareckiKrawczykXu2018]
  (locator not verified).
-/
