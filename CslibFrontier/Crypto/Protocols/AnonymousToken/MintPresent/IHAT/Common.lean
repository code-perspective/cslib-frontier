/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.Common
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.Scheme

/-!
# Shared IHAT Game Records and Combined Secret-Opening ZK Interface

Shared auxiliary types, optional strict cap predicate, uncurried nullifier PRF adapter, and the
combined issuance-and-redemption `SecretOpeningZK` interface used by concrete security reductions
(`OMUF`, `ChallengeBinding`, `Unlinkability`) for
`Cslib.Crypto.AnonymousToken.MintPresent.commitProveIHAT`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.IhatDeriveArg`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatDerivePreimage`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatTagTuple`: PRF-input, preimage-candidate, and
  salted tag-collision input records for IHAT games.
* `Cslib.Crypto.AnonymousToken.MintPresent.belowCap`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatConfig.deriveEval`: strict cap predicate on
  `showIndex` and uncurried nullifier PRF adapter.
* `Cslib.Crypto.AnonymousToken.MintPresent.IhatZKStmt`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatZKWit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatZKProof`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatRedeemAux`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatZKAux`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatCombinedSys`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatMkWit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatZKSpec`,
  `Cslib.Crypto.AnonymousToken.MintPresent.IhatSimToken`: combined issuance-and-redemption
  `SecretOpeningZK` interface and opening-free simulated token record.

## References

* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

/-- Public input to the per-token nullifier PRF `deriveNf nfKey ctxRed showIndex`. -/
structure IhatDeriveArg (Context : Type) where
  /-- Redemption context `ctx_red`. -/
  ctxRed : Context
  /-- Multishow index `show_index < max_shows`. -/
  showIndex : ℕ
  deriving DecidableEq

/-- Full preimage candidate `(nfKey, ctxRed, showIndex)` for nullifier target-preimage games. -/
structure IhatDerivePreimage (NfKey Context : Type) where
  /-- Candidate nullifier key. -/
  nfKey : NfKey
  /-- Candidate redemption context. -/
  ctxRed : Context
  /-- Candidate show index. -/
  showIndex : ℕ
  deriving DecidableEq

/-- Full salted input tuple `(c, salt, ctxIss)` to `mint.tag`. -/
structure IhatTagTuple (Com Salt Context : Type) where
  /-- Commitment digest `c`. -/
  c : Com
  /-- Anchor-sampled signing salt `salt`. -/
  salt : Salt
  /-- Issuance context `ctx_iss`. -/
  ctxIss : Context
  deriving DecidableEq

/-- Optional strict upper-bound predicate on `showIndex`
(`showIndex < maxShows ≤ m → showIndex < m`). -/
@[expose] def belowCap (cap : Option ℕ) (n : ℕ) : Prop :=
  match cap with
  | none => True
  | some m => n < m

instance (cap : Option ℕ) (n : ℕ) : Decidable (belowCap cap n) :=
  match cap with
  | none => isTrue trivial
  | some m => inferInstanceAs (Decidable (n < m))

/-- Uncurried PRF view of `cfg.deriveNf` on `IhatDeriveArg C.Context`. -/
@[expose] def IhatConfig.deriveEval {C : IhatCarriers} [DecidableEq C.PK]
    (cfg : IhatConfig C) (k : C.NfKey) (arg : IhatDeriveArg C.Context) : C.Nullifier :=
  cfg.deriveNf k arg.ctxRed arg.showIndex

/-! ### Combined Secret-Opening ZK interface for IHAT -/

section CombinedZK

variable {C : IhatCarriers} [DecidableEq C.PK]

/-- Combined issuance-or-redemption statement type for IHAT `SecretOpeningZK`. -/
abbrev IhatZKStmt (C : IhatCarriers) : Type :=
  IhatIssueStmt C.Context C.Com ⊕ IhatRedeemStmt C.PK C.Context C.Challenge C.Nullifier

/-- Combined issuance-or-redemption witness type for IHAT `SecretOpeningZK`. -/
abbrev IhatZKWit (C : IhatCarriers) : Type :=
  IhatIssueWit C.NfKey C.Opening ⊕ IhatRedeemWit C.NfKey C.Opening C.Salt C.Sig

/-- Combined issuance-or-redemption proof type for IHAT `SecretOpeningZK`. -/
abbrev IhatZKProof (C : IhatCarriers) : Type := C.IssueProof ⊕ C.RedeemProof

/-- Non-opening auxiliary witness supplied on an IHAT redemption `.prove` call. -/
structure IhatRedeemAux (C : IhatCarriers) where
  /-- Selected Anchor index in `stmt.anchors`. -/
  anchorIdx : ℕ
  /-- Anchor-sampled signing salt `salt`. -/
  salt : C.Salt
  /-- Multishow index `show_index`. -/
  showIndex : ℕ
  /-- Anchor signature `sig`. -/
  sig : C.Sig

/-- Auxiliary witness for `ihatMkWit`: `Unit` for issuance, `IhatRedeemAux` for redemption. -/
abbrev IhatZKAux (C : IhatCarriers) : Type := Unit ⊕ IhatRedeemAux C

/-- Combined issuance + redemption `PresentationSystem`. Each token's single handle `[cid]` is
reused across its `IssueProof` and arbitrarily many `RedeemProof`s (capturing multishow opening
reuse). -/
@[expose] def ihatCombinedSys (cfg : IhatConfig C) :
    PresentationSystem (IhatZKStmt C) (IhatZKWit C) (IhatZKProof C) :=
  cfg.mint.issueProof.sum cfg.redeemSys

/-- Witness assembler for IHAT `SecretOpeningZK` (always takes a 1-element handle list `[cid]`). -/
@[expose] def ihatMkWit :
    List (IhatComMsg C.NfKey C.Context × C.Opening) → IhatZKAux C → Option (IhatZKWit C)
  | [(m, r)], .inl () => some (.inl ⟨m.nfKey, r⟩)
  | [(m, r)], .inr aux => some (.inr ⟨aux.anchorIdx, m.nfKey, r, aux.salt, aux.showIndex, aux.sig⟩)
  | _, _ => none

/-- Oracle reply spec for IHAT `SecretOpeningZK` distinguishers. -/
abbrev IhatZKSpec (C : IhatCarriers) :=
  secretOpeningZKReply (IhatComMsg C.NfKey C.Context) C.Com
    (IhatZKStmt C) (IhatZKAux C) (IhatZKProof C)

/-- Opening-free honest token record shared by `IHAT-ChalBind` and `IHAT-UNLINK` reductions. -/
structure IhatSimToken (C : IhatCarriers) where
  /-- Opaque commitment handle `cid` (reused across `Issue` and every `Redeem`). -/
  cid : ℕ
  /-- Issuing Anchor public key. -/
  pk : C.PK
  /-- Issuance context. -/
  ctxIss : C.Context
  /-- Secret nullifier key (unused once switched to the PRF oracle). -/
  nfKey : C.NfKey
  /-- Public commitment `c` (used by `Cslib.ForMathlib.List.findLastMatchIdx?` without touching
  `r` or `nfKey`). -/
  c : C.Com
  /-- Anchor-sampled signing salt `salt`. -/
  salt : C.Salt
  /-- Anchor signature `sig`. -/
  sig : C.Sig

end CombinedZK

/-! ### Non-vacuity witness -/

private example :
    let C : IhatCarriers :=
      { PK := Bool, SK := Bool, Context := Bool, Challenge := Unit, NfKey := Bool,
        Nullifier := Bool, Com := IhatComMsg Bool Bool, Opening := Unit, Salt := Unit,
        Target := IhatComMsg Bool Bool, Sig := Bool, IssueProof := Unit, RedeemProof := Unit }
    belowCap (some 2) 1 ∧ ¬ belowCap (some 2) 2 ∧
    ihatMkWit (C := C) [] (.inl ()) = none ∧
    ihatMkWit (C := C) [(⟨true, false⟩, ())] (.inl ()) = some (.inl ⟨true, ()⟩) :=
  ⟨Nat.lt_succ_self 1, Nat.not_lt.mpr (le_refl 2), rfl, rfl⟩

end Cslib.Crypto.AnonymousToken.MintPresent
