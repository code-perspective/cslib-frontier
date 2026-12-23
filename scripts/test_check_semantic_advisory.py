# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `scripts/check_semantic_advisory.py`."""

from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_semantic_advisory as csa  # noqa: E402


class SemanticAdvisoryRuleTests(unittest.TestCase):
    """Positive and negative unit tests for all 9 semantic advisory rules."""

    def _scan_one(
        self,
        rel: str,
        text: str,
        *,
        rule: str | None = None,
        added_lines: set[int] | None = None,
    ) -> list[csa.Finding]:
        rules = frozenset({rule}) if rule else frozenset(csa.ALL_RULES)
        return csa.scan_texts(
            {rel: text},
            added_lines_by_file={rel: added_lines},
            rules=rules,
        )

    # --- Rule 1: frozen-domain-ppt --------------------------------------------------------------

    def test_rule1_frozen_domain_ppt_positives(self):
        cases = [
            (
                "isPPTOn_encUnit",
                "module\npublic theorem t : IsPPTOn encUnit encBool (fun _ => pure true) := by trivial\n",
            ),
            (
                "isOraclePPTOn_with_op_unit_and_encUnit",
                "module\npublic section\n"
                "theorem t : IsOraclePPTOn (Operation := Unit) encUnit encBool (fun _ => pure true) := by trivial\n"
                "end\n",
            ),
            (
                "isPPTOn_named_input",
                "module\npublic lemma l : IsPPTOn (input := encUnit) encBool (fun _ => pure true) := by trivial\n",
            ),
            (
                "isPPTOn_named_alpha_unit",
                "module\npublic theorem t : IsPPTOn (α := Unit) encUnit encBool (fun _ => pure true) := by trivial\n",
            ),
            (
                "public_def_prop_encUnit",
                "module\npublic def MyPPT : Prop := IsPPTOn encUnit encBits (fun _ => pure [])\n",
            ),
            (
                "at_isPPTOn_unit_alpha",
                "module\npublic theorem t : @IsPPTOn Unit Bool encUnit encBool f := by trivial\n",
            ),
            (
                "at_isOraclePPTOn_named_op_unit_alpha",
                "module\npublic theorem t : @IsOraclePPTOn (Operation := Unit) Unit Bool inst encBits encBool f := by trivial\n",
            ),
        ]
        for label, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one("CslibFrontier/Crypto/Demo.lean", src, rule="frozen-domain-ppt")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "frozen-domain-ppt")

    def test_rule1_frozen_domain_ppt_negatives(self):
        cases = [
            (
                "operation_unit_nonunit_input",
                "module\npublic theorem t : IsOraclePPTOn (Operation := Unit) encBits encBool f := by trivial\n",
            ),
            (
                "named_nonfrozen_input_with_unit_output",
                "module\npublic theorem t : IsPPTOn (input := encBits) encUnit f := by trivial\n",
            ),
            (
                "oracle_named_nonfrozen_input_with_unit_output",
                "module\npublic theorem t : IsOraclePPTOn (input := encBits) encUnit f := by trivial\n",
            ),
            (
                "at_isOraclePPTOn_named_op_nonfrozen_alpha",
                "module\npublic theorem t : @IsOraclePPTOn (Operation := Unit) (α := List Bool) (β := Unit) inst encBits encUnit f := by trivial\n",
            ),
            (
                "isPPT_encUnit_is_output_encoding",
                "module\npublic theorem t : IsPPT encUnit (fun _ _ => pure ()) := by trivial\n",
            ),
            (
                "at_isOraclePPT_unit_operation",
                "module\npublic theorem t : @IsOraclePPT Unit Bool inst encBool prog := by trivial\n",
            ),
            (
                "encUnit_as_output_only",
                "module\npublic theorem t : IsPPTOn encBits encUnit (fun _ => pure ()) := by trivial\n",
            ),
            (
                "encProd_with_encUnit",
                "module\npublic theorem t : IsPPTOn (encProd encUnit encBits) encBool f := by trivial\n",
            ),
            (
                "qualified_twostage_isPPT",
                "module\npublic theorem t : TwoStage.IsPPT encUnit encBits encBits encBool encBits r := by trivial\n",
            ),
            (
                "private_theorem_ignored",
                "module\nprivate theorem t : IsPPTOn encUnit encBool f := by trivial\n",
            ),
            (
                "module_default_private_ignored",
                "module\ntheorem t : IsPPTOn encUnit encBool f := by trivial\n",
            ),
            (
                "proof_body_only_ignored",
                "module\npublic theorem t : True := by\n  have h : IsPPTOn encUnit encBool f := sorry\n  trivial\n",
            ),
            (
                "comment_and_string_ignored",
                'module\n-- IsPPTOn encUnit encBool f\npublic def s : String := "IsPPTOn encUnit"\n',
            ),
        ]
        for label, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one("CslibFrontier/Crypto/Demo.lean", src, rule="frozen-domain-ppt")
                self.assertEqual(hits, [], hits)

    # --- Rule 2: post-adversary-exists ----------------------------------------------------------

    def test_rule2_post_adversary_exists_positives(self):
        cases = [
            (
                "crypto_header_adversary",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem sec (A : MyAdversary) (hA : A.IsPPT) : ∃ eps, adv A ≤ eps := by trivial\n",
            ),
            (
                "crypto_forall_distinguisher",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic lemma sec : ∀ (D : OracleDistinguisher), D.IsPPT → Exists (fun k => P D k) := by trivial\n",
            ),
            (
                "complexity_adv_binder",
                "CslibFrontier/Computability/Complexity/Demo.lean",
                "module\npublic theorem red (adv : CircuitAdversary) : ∃ c : Nat, bound adv c := by trivial\n",
            ),
            (
                "short_name_A_with_isPPT",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem sec (A : List Bool → ProbComp Bool) (hA : IsPPT encBool A) :\n"
                "    ∃ x : Nat, P A x := by trivial\n",
            ),
            (
                "primed_name_A_prime_with_isPPT",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem sec (A' : List Bool → ProbComp Bool) (hA : IsPPT encBool A') :\n"
                "    ∃ x : Nat, P A' x := by trivial\n",
            ),
        ]
        for label, rel, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one(rel, src, rule="post-adversary-exists")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "post-adversary-exists")

    def test_rule2_post_adversary_exists_negatives(self):
        cases = [
            (
                "pre_adversary_simulator_exists",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem zk : ∃ S : Sim, ∀ (A : MyAdversary), dist S A = 0 := by trivial\n",
            ),
            (
                "negated_exists_after_adversary",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem sec (A : MyAdversary) : ¬ ∃ x : Nat, P A x := by trivial\n",
            ),
            (
                "nested_antecedent_exists_ascii_arrow",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem sec (A : MyAdversary) : (∀ x, (∃ y, P A x y) -> Q A x) := by trivial\n",
            ),
            (
                "forall_binder_type_named_D_not_binder",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem sec : ∀ (x : Fin D), IsPPT encBool f → ∃ y, P x y := by trivial\n",
            ),
            (
                "set_A_in_complexity",
                "CslibFrontier/Computability/Complexity/Demo.lean",
                "module\npublic theorem t (A : Set (List Bool)) : ∃ x, x ∈ A := by trivial\n",
            ),
            (
                "verifier_not_adversary",
                "CslibFrontier/Computability/Complexity/Demo.lean",
                "module\npublic theorem t (V : ExactLengthVerifier) : ∃ w, V.verify w = true := by trivial\n",
            ),
            (
                "advice_function_not_adversary",
                "CslibFrontier/Computability/Complexity/Demo.lean",
                "module\npublic theorem exists_advice (adv : ℕ → Finset Nat) : ∃ y ∈ adv 0, True := by trivial\n",
            ),
            (
                "control_profile_unpack",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem t (A : MyAdversary) : ∃ B : ControlProfile, P A B := by trivial\n",
            ),
            (
                "exists_in_hypothesis_antecedent",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem t (A : MyAdversary) : (∃ x, Good A x) → Adv A = 0 := by trivial\n",
            ),
            (
                "exists_only_in_proof_body",
                "CslibFrontier/Crypto/Demo.lean",
                "module\npublic theorem t (A : MyAdversary) : Adv A = 0 := by\n  have : ∃ x : Nat, x = 0 := ⟨0, rfl⟩\n  trivial\n",
            ),
            (
                "outside_crypto_and_complexity",
                "CslibFrontier/Algorithms/Demo.lean",
                "module\npublic theorem t (A : MyAdversary) : ∃ x, P A x := by trivial\n",
            ),
            (
                "private_theorem",
                "CslibFrontier/Crypto/Demo.lean",
                "module\nprivate theorem t (A : MyAdversary) : ∃ x, P A x := by trivial\n",
            ),
        ]
        for label, rel, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one(rel, src, rule="post-adversary-exists")
                self.assertEqual(hits, [], hits)

    # --- Rule 3: unguarded-counter-wrap ---------------------------------------------------------

    def test_rule3_unguarded_counter_wrap_positives(self):
        cases = [
            (
                "mod_2_pow_32_no_space",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 2^32\n",
            ),
            (
                "mod_2_pow_32_spaced",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "mod_4294967296",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 4294967296\n",
            ),
            (
                "uint32_counter_inc",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def step (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "bare_dkLen_without_bound_still_flagged",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def derive (dkLen : Nat) (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "nested_parens_uint32_ofNat",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def step (x ctr : Nat) : UInt32 := UInt32.ofNat (f (x) + ctr)\n",
            ),
            (
                "rfc_listXor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Follows RFC 9420 Section 7. -/\ndef mask (n : Nat) (a b : List Bool) := BitString.listXor n [a, b]\n",
            ),
            (
                "rfc_zipWith_xor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Implements [RFC8439] stream encryption. -/\ndef xorBytes (a b : List UInt8) := List.zipWith (· ^^^ ·) a b\n",
            ),
            (
                "rfc_dot_zipWith_bool_xor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Implements RFC 9180 xor. -/\ndef xorBits (a b : List Bool) := a.zipWith (· ^^ ·) b\n",
            ),
        ]
        for label, rel, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one(rel, src, rule="unguarded-counter-wrap")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "unguarded-counter-wrap")

    def test_rule3_unguarded_counter_wrap_negatives(self):
        cases = [
            (
                "guarded_lt_2_32",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def nextCtr (c : Nat) (h : c + 1 < 2 ^ 32) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "guarded_P_MAX",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "def encrypt (P_MAX : Nat) (c : Nat) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "guarded_A_MAX",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def derive (A_MAX : Nat) (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "guarded_bounded_dkLen",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def derive (dkLen hLen : Nat) (h : dkLen ≤ (2 ^ 32 - 1) * hLen) (ctr : UInt32) : UInt32 := ctr + 1\n",
            ),
            (
                "non_rfc_listXor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Abstract toy protocol. -/\ndef mask (n : Nat) (a b : List Bool) := BitString.listXor n [a, b]\n",
            ),
            (
                "theorem_statement_not_def",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- RFC 8439 property. -/\ntheorem mod_eq (c : Nat) : f (c % 2 ^ 32) = f c := rfl\n",
            ),
            (
                "outside_protocols_and_primitives",
                "CslibFrontier/Algorithms/Demo.lean",
                "def nextCtr (c : Nat) : Nat := (c + 1) % 2 ^ 32\n",
            ),
            (
                "commented_wrap",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "-- (c + 1) % 2 ^ 32\ndef ok (c : Nat) : Nat := c\n",
            ),
        ]
        for label, rel, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one(rel, src, rule="unguarded-counter-wrap")
                self.assertEqual(hits, [], hits)

    # --- Rule 4: unused-valid-predicate ---------------------------------------------------------

    def test_rule4_unused_valid_predicate(self):
        src_pos = (
            "def ValidParams (n : Nat) : Prop := 0 < n\n"
            "abbrev IsValidKey (k : Nat) : Prop := k < 10\n"
            "structure StateWellFormed : Prop where\n  ok : True\n"
            "def WellFormedState (n : Nat) : Prop := n = 0\n"
            "inductive NodeWF : Prop where\n  | mk : NodeWF\n"
            "def BlockValid (n : Nat) : Prop := n = 0\n"
            "def ValidRec (n : Nat) : Prop := match n with | 0 => True | k + 1 => ValidRec k\n"
            "def IsAIOWF (f : Nat → Nat) : Prop := f 0 = 0\n"
            "def IsIoOWF (f : Nat → Nat) : Prop := f 0 = 0\n"
        )
        hits = self._scan_one("CslibFrontier/Crypto/Demo.lean", src_pos, rule="unused-valid-predicate")
        symbols = {h.symbol for h in hits}
        self.assertEqual(
            symbols,
            {
                "ValidParams",
                "IsValidKey",
                "StateWellFormed",
                "WellFormedState",
                "NodeWF",
                "BlockValid",
                "ValidRec",
            },
        )

        # Used in same file or another changed library file -> not flagged.
        files = {
            "CslibFrontier/Crypto/A.lean": (
                "def ValidLocal (n : Nat) : Prop := 0 < n\n"
                "def ValidCross (n : Nat) : Prop := 0 < n\n"
                "def decidableS2SValid : Bool := true\n"
                "theorem useLocal (h : ValidLocal 1) : True := trivial\n"
            ),
            "CslibFrontier/Crypto/B.lean": (
                "theorem useCross (h : ValidCross 1) : True := trivial\n"
            ),
            "CslibFrontierTests/TestA.lean": (
                "def ValidInTests (n : Nat) : Prop := 0 < n\n"
            ),
        }
        hits_neg = csa.scan_texts(files, rules=frozenset({"unused-valid-predicate"}))
        self.assertEqual(hits_neg, [], hits_neg)

    # --- Rule 5: unread-structure-field ---------------------------------------------------------

    def test_rule5_unread_structure_field(self):
        src = (
            "structure Config extends Base where\n"
            "  mk ::\n"
            "  x : Nat\n"
            "  usedField : Nat\n"
            "  unusedSalt : List Bool\n"
            "  width : Nat\n"
            "  table : Fin width → Nat\n"
            "  inheritedOverride := 0\n"
            "  deriving Repr\n\n"
            "def readUsed (c : Config) : Nat := c.usedField + c.table ⟨0, sorry⟩\n"
        )
        hits = self._scan_one("CslibFrontier/Crypto/Cfg.lean", src, rule="unread-structure-field")
        self.assertEqual([h.symbol for h in hits], ["Config.unusedSalt"])

        # Referenced in a second changed library file -> cleared.
        hits_cross = csa.scan_texts(
            {
                "CslibFrontier/Crypto/Cfg.lean": src,
                "CslibFrontier/Crypto/Use.lean": "def readSalt (c : Config) := c.unusedSalt\n",
            },
            rules=frozenset({"unread-structure-field"}),
        )
        self.assertEqual(hits_cross, [], hits_cross)

        # `private mk ::` on the `where` line must not break field-indent tracking.
        inline_ctor = (
            "structure InlineCtor where private mk ::\n"
            "  usedA : Nat\n"
            "  unusedB : Nat\n"
            "def useInline (c : InlineCtor) : Nat := c.usedA\n"
        )
        self.assertEqual(
            [h.symbol for h in self._scan_one("CslibFrontier/Crypto/Inline.lean", inline_ctor, rule="unread-structure-field")],
            ["InlineCtor.unusedB"],
        )

        # `structure ... : Prop where` proof bundles are skipped.
        prop_struct = (
            "structure ValidInv (n : Nat) : Prop where\n"
            "  bound_ok : n < 10\n"
        )
        self.assertEqual(
            self._scan_one("CslibFrontier/Crypto/Inv.lean", prop_struct, rule="unread-structure-field"),
            [],
        )

    # --- Rule 6: unguarded-junk-op-in-prop ------------------------------------------------------

    def test_rule6_unguarded_junk_op_in_prop_positives(self):
        cases = [
            ("sInf", "module\npublic theorem t (S : Set ℝ) : sInf S ≤ 1 := by trivial\n"),
            ("sInf_support_not_skipped", "module\npublic theorem sInf_support (S : Set ℝ) : sInf S ≤ 1 := by trivial\n"),
            ("iInf", "module\npublic lemma l (f : ℕ → ℝ) : iInf f ≤ 1 := by trivial\n"),
            ("tsum_ident", "module\npublic theorem t (f : ℕ → ℝ) : tsum f ≤ 1 := by trivial\n"),
            ("tsum_symbol", "module\npublic theorem t (f : ℕ → ℝ) : ∑' i, f i ≤ 1 := by trivial\n"),
            ("ofReal", "module\npublic theorem t (x : ℝ) : ENNReal.ofReal x ≤ 1 := by trivial\n"),
            ("ofReal_one_minus_delta", "module\npublic theorem t (δ : ℝ) : ENNReal.ofReal (1 - δ) ≤ 1 := by trivial\n"),
            ("ofReal_abs_minus_one", "module\npublic theorem t (x : ℝ) : ENNReal.ofReal (|x| - 1) ≤ 1 := by trivial\n"),
            ("ofReal_exp_minus_two", "module\npublic theorem t (x : ℝ) : ENNReal.ofReal (Real.exp x - 2) ≤ 1 := by trivial\n"),
            ("bochner_integral", "module\npublic theorem t (f : ℝ → ℝ) : ∫ x, f x ∂μ = 0 := by trivial\n"),
            ("int_toNat", "module\npublic theorem t (z : ℤ) : z.toNat ≤ 5 := by trivial\n"),
            ("enat_toNat", "module\npublic theorem t (e : ENat) : e.toNat ≤ 5 := by trivial\n"),
            ("field_toNat_shadowed_by_nat_binder", "module\npublic theorem t (x : Nat) (s : WithTop Nat) : s.x.toNat ≤ 5 := by trivial\n"),
            ("real_log", "module\npublic theorem t (x : ℝ) : Real.log x ≤ x := by trivial\n"),
            ("real_log_one_minus_x", "module\npublic theorem t (x : ℝ) : Real.log (1 - x) ≤ 0 := by trivial\n"),
            ("real_log_plus_one_parens", "module\npublic theorem t (x : ℝ) : (Real.log x + 1) ≤ x := by trivial\n"),
            ("real_log_x_plus_one", "module\npublic theorem t (x : ℝ) : Real.log (x + 1) ≤ x := by trivial\n"),
            ("def_prop_sig", "module\npublic def BadProp (x : ℝ) (h : Real.log x ≤ 1) : Prop := True\n"),
            ("ennreal_type_not_guard", "module\npublic theorem t (x : ℝ) (p : ℝ≥0∞) : ENNReal.ofReal x ≤ p := by trivial\n"),
            ("nnreal_type_not_guard", "module\npublic theorem t (x : ℝ) (ε : ℝ≥0) : Real.log x ≤ ε := by trivial\n"),
            ("negative_lower_bound_not_guard", "module\npublic theorem t (z : ℤ) (hz : -5 ≤ z) : z.toNat ≤ 5 := by trivial\n"),
            ("negative_decimal_not_guard", "module\npublic theorem t (x : ℝ) (hx : -1.0 < x) : Real.log x ≤ x := by trivial\n"),
            ("subtracted_literal_not_guard", "module\npublic theorem t (x y : ℝ) (h : x - 1 ≤ y) : Real.log y ≤ y := by trivial\n"),
        ]
        for label, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one("CslibFrontier/Foundations/Demo.lean", src, rule="unguarded-junk-op-in-prop")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "unguarded-junk-op-in-prop")

    def test_rule6_unguarded_junk_op_in_prop_negatives(self):
        cases = [
            ("sInf_guarded", "module\npublic theorem t (S : Set ℝ) (hb : BddBelow S) (hn : S.Nonempty) : sInf S ≤ 1 := by trivial\n"),
            ("sInf_dot_nonempty_alone", "module\npublic theorem t (S : Set ℝ) (hn : S.Nonempty) : sInf S ≤ 1 := by trivial\n"),
            ("enat_ne_top_guard", "module\npublic theorem t (e : ENat) (he : e ≠ ⊤) : e.toNat ≤ 5 := by trivial\n"),
            ("enat_lt_top_guard", "module\npublic theorem t (e : ENat) (he : e < ⊤) : e.toNat ≤ 5 := by trivial\n"),
            ("tsum_summable", "module\npublic theorem t (f : ℕ → ℝ) (hs : Summable f) : ∑' i, f i ≤ 1 := by trivial\n"),
            ("tsum_ennreal_total", "module\npublic theorem t (f : ℕ → ℝ≥0∞) : ∑' i, f i ≤ 1 := by trivial\n"),
            ("bochner_integrable", "module\npublic theorem t (f : ℝ → ℝ) (hi : Integrable f μ) : ∫ x, f x ∂μ = 0 := by trivial\n"),
            ("lebesgue_lintegral", "module\npublic theorem t (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂μ = 0 := by trivial\n"),
            ("bool_toNat_total", "module\npublic theorem t (a b : Bool) : a.toNat + b.toNat ≤ 2 := by trivial\n"),
            ("int_toNat_guarded", "module\npublic theorem t (z : ℤ) (hz : 0 ≤ z) : z.toNat ≤ 5 := by trivial\n"),
            ("real_log_const", "module\npublic theorem t (x : ℝ) : x ≤ 2 / Real.log 2 := by trivial\n"),
            ("real_log_const_typed", "module\npublic theorem t (x : ℝ) : x ≤ 2 / Real.log (2 : ℝ) := by trivial\n"),
            ("real_log_guarded_pos", "module\npublic theorem t (x : ℝ) (hx : 0 < x) : Real.log x ≤ x := by trivial\n"),
            ("real_log_guarded_ge_2", "module\npublic theorem t (n : ℕ) (hn : 2 ≤ n) : Real.log (n : ℝ) ≤ n := by trivial\n"),
            ("ofReal_norm", "module\npublic theorem t (x : ℝ) : ENNReal.ofReal ‖x‖ ≤ 1 := by trivial\n"),
            ("ofReal_exp", "module\npublic theorem t (x : ℝ) : ENNReal.ofReal (Real.exp x) ≤ 1 := by trivial\n"),
            ("proof_body_only", "module\npublic theorem t (x : ℝ) : x = x := by\n  have := Real.log x\n  rfl\n"),
            ("private_theorem", "module\nprivate theorem t (x : ℝ) : Real.log x ≤ x := by trivial\n"),
            ("non_prop_def", "module\npublic def f (x : ℝ) (h : Real.log x ≤ 1) : Nat := 0\n"),
        ]
        for label, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one("CslibFrontier/Foundations/Demo.lean", src, rule="unguarded-junk-op-in-prop")
                self.assertEqual(hits, [], hits)

    # --- Rule 7: toy-nonvacuity-witness ---------------------------------------------------------

    def test_rule7_toy_nonvacuity_witness(self):
        pos_cases = [
            ("fin0", "CslibFrontier/Demo.lean", "theorem foo_nonvacuous : ∃ x, P x := ⟨Fin 0, rfl⟩\n"),
            ("empty", "CslibFrontier/Demo.lean", "theorem bar_nonVacuous : ∃ α, Q α := ⟨Empty, rfl⟩\n"),
            ("unit_unit", "CslibFrontierTests/Demo.lean", "theorem exists_instance_demo : ∃ u, R u := ⟨Unit.unit, rfl⟩\n"),
            (
                "example_with_doc",
                "CslibFrontierTests/Demo.lean",
                "/-- Non-vacuity witness for the scheme. -/\nexample : ∃ xs, S xs := ⟨[], rfl⟩\n",
            ),
            (
                "example_with_doc_after_def",
                "CslibFrontierTests/Demo.lean",
                "def SchemePred (xs : List Nat) : Prop := True\n\n"
                "/-- Non-vacuity witness for SchemePred. -/\n"
                "example : ∃ xs, SchemePred xs := ⟨[], trivial⟩\n",
            ),
            (
                "example_with_doc_after_example",
                "CslibFrontierTests/Demo.lean",
                "example : True := trivial\n\n"
                "-- Non-vacuity witness.\n"
                "example : ∃ u, R u := ⟨Unit.unit, rfl⟩\n",
            ),
            (
                "nonvacuity_with_simp_bracket",
                "CslibFrontier/Demo.lean",
                "theorem foo_nonvacuity : ∃ xs, P xs := ⟨[], by simp [P]⟩\n",
            ),
            (
                "fin0_with_rw_bracket",
                "CslibFrontier/Demo.lean",
                "theorem bar_nonvacuous : ∃ n, Q n := ⟨Fin 0, by rw [h]⟩\n",
            ),
            (
                "empty_with_simp_only_bracket",
                "CslibFrontier/Demo.lean",
                "theorem baz_nonvacuous : ∃ α, Q α := ⟨Empty, by simp only [Q]⟩\n",
            ),
            (
                "fin0_with_false_fn",
                "CslibFrontier/Demo.lean",
                "theorem qux_nonvacuous : ∃ x, Q x := ⟨Fin 0, fun _ => false, rfl⟩\n",
            ),
        ]
        for label, rel, src in pos_cases:
            with self.subTest(pos=label):
                hits = self._scan_one(rel, src, rule="toy-nonvacuity-witness")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "toy-nonvacuity-witness")

        neg_cases = [
            (
                "nontrivial_fin_and_bools",
                "CslibFrontierTests/Demo.lean",
                "theorem foo_nonvacuous : ∃ xs : List Bool, P xs := ⟨[true, false], rfl⟩\n",
            ),
            (
                "nontrivial_fin4_alongside_empty",
                "CslibFrontierTests/Demo.lean",
                "theorem nonempty_witness_demo : ∃ n, P n := ⟨Fin 4, [], rfl⟩\n",
            ),
            (
                "ordinary_theorem_name",
                "CslibFrontier/Demo.lean",
                "theorem nil_length : ([] : List Nat).length = 0 := rfl\n",
            ),
            (
                "example_without_nonvacuous_comment",
                "CslibFrontierTests/Demo.lean",
                "/-- Empty list sanity check. -/\nexample : ([] : List Nat).length = 0 := rfl\n",
            ),
            (
                "nonvacuity_comment_does_not_spill_to_next_example",
                "CslibFrontierTests/Demo.lean",
                "/-- Non-vacuity witness. -/\n"
                "example : ∃ n, P n := ⟨Fin 4, rfl⟩\n"
                "example : ∃ xs, S xs := ⟨[], rfl⟩\n",
            ),
            (
                "simp_empty_bracket_not_toy_witness",
                "CslibFrontierTests/Demo.lean",
                "theorem foo_nonvacuous : ∃ n, P n := by simp []\n",
            ),
        ]
        for label, rel, src in neg_cases:
            with self.subTest(neg=label):
                hits = self._scan_one(rel, src, rule="toy-nonvacuity-witness")
                self.assertEqual(hits, [], hits)

    # --- Rule 8: unexposed-security-game --------------------------------------------------------

    def test_rule8_unexposed_security_game(self):
        pos_src = (
            "module\n"
            "public def myIndCpaGame : Nat := 0\n"
            "public noncomputable def myExperiment : Nat := 0\n"
            "public section\n"
            "def myAdvantage : Nat := 0\n"
            "def myScheme : Nat := 0\n"
            "def myProtocol : Nat := 0\n"
            "end\n"
        )
        hits = self._scan_one("CslibFrontier/Crypto/Demo.lean", pos_src, rule="unexposed-security-game")
        self.assertEqual(
            [h.symbol for h in hits],
            ["myIndCpaGame", "myExperiment", "myAdvantage", "myScheme", "myProtocol"],
        )

        neg_src = (
            "module\n"
            "@[expose] public def exposedGame : Nat := 0\n"
            "@[simp,\n  expose]\n"
            "public noncomputable def multilineExposedExperiment : Nat := 0\n"
            "public abbrev abbrevAdvantage : Nat := 0\n"
            "private def privateScheme : Nat := 0\n"
            "def defaultPrivateProtocol : Nat := 0\n"
            "public def regularHelper : Nat := 0\n"
            "public def attrExposedGame : Nat := 0\n"
            "attribute [expose] attrExposedGame\n"
            "@[expose] public section\n"
            "def sectionExposedGame : Nat := 0\n"
            "end\n"
        )
        self.assertEqual(
            self._scan_one("CslibFrontier/Crypto/Demo.lean", neg_src, rule="unexposed-security-game"),
            [],
        )
        # `attribute [-expose]`, `local`/`scoped` expose, command-scoped `... in ...`, and
        # exposing a different namespace must NOT suppress the finding.
        attr_edge_src = (
            "module\n"
            "public def removedExposeGame : Nat := 0\n"
            "attribute [-expose] removedExposeGame\n"
            "public def localExposeGame : Nat := 0\n"
            "local attribute [expose] localExposeGame\n"
            "public def localInsideExposeGame : Nat := 0\n"
            "attribute [local expose] localInsideExposeGame\n"
            "public def scopedInsideExposeGame : Nat := 0\n"
            "attribute [scoped expose] scopedInsideExposeGame\n"
            "public def cmdScopedExposeGame : Nat := 0\n"
            "attribute [expose] cmdScopedExposeGame in theorem helper : True := trivial\n"
            "namespace Foo\n"
            "attribute [expose] myGame\n"
            "end Foo\n"
            "namespace Bar\n"
            "public def myGame : Nat := 0\n"
            "end Bar\n"
            "attribute [expose] Baz.myGame\n"
        )
        self.assertEqual(
            [h.symbol for h in self._scan_one("CslibFrontier/Crypto/Demo.lean", attr_edge_src, rule="unexposed-security-game")],
            [
                "removedExposeGame",
                "localExposeGame",
                "localInsideExposeGame",
                "scopedInsideExposeGame",
                "cmdScopedExposeGame",
                "Bar.myGame",
            ],
        )
        # Non-module classic file and non-Crypto file are skipped.
        classic_src = "def classicGame : Nat := 0\n"
        self.assertEqual(
            self._scan_one("CslibFrontier/Crypto/Classic.lean", classic_src, rule="unexposed-security-game"),
            [],
        )
        self.assertEqual(
            self._scan_one("CslibFrontier/Algorithms/Demo.lean", pos_src, rule="unexposed-security-game"),
            [],
        )

    # --- Rule 9: register-result-overclaim ------------------------------------------------------

    def test_rule9_register_result_overclaim(self):
        pos_cases = [
            (
                "agentReviewed_todo",
                'register_result "demo-a" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "TODO: finish reduction"\n',
            ),
            (
                "externalAgentReviewed_sorry",
                'register_result "demo-b" where\n'
                '  title := "Demo"\n'
                '  review := .externalAgentReviewed\n'
                '  scope := "uses sorry in helper"\n',
            ),
            (
                "humanReviewed_partial",
                'register_result "demo-c" where\n'
                '  title := "Demo"\n'
                '  review := .humanReviewed\n'
                '  scope := "partial formalization of Theorem 1"\n',
            ),
            (
                "agentReviewed_axiom",
                'register_result "demo-d" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "relies on custom axiom"\n',
            ),
            (
                "agentReviewed_tbd",
                'register_result "demo-e" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "locator TBD"\n',
            ),
            (
                "humanReviewed_only_partially",
                'register_result "demo-f" where\n'
                '  title := "Demo"\n'
                '  review := .humanReviewed\n'
                '  scope := "only partially formalized"\n',
            ),
            (
                "escaped_newline_before_todo",
                'register_result "demo-g" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "line1\\nTODO finish"\n',
            ),
        ]
        for label, src in pos_cases:
            with self.subTest(pos=label):
                hits = self._scan_one("CslibFrontierResults/Entries/Demo.lean", src, rule="register-result-overclaim")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "register-result-overclaim")

        neg_cases = [
            (
                "recorded_with_todo",
                'register_result "demo-ok-1" where\n'
                '  title := "Demo"\n'
                '  review := .recorded\n'
                '  scope := "TODO: check locator"\n',
            ),
            (
                "agentReviewed_math_partial_and_axiom_free",
                'register_result "partial-sums-demo" where\n'
                '  title := "Partial-derivative and Partial Match lower bound"\n'
                '  review := .agentReviewed\n'
                '  scope := "Proves Boolean-axiom-free refutation lower bound for partial-synchrony."\n',
            ),
            (
                "agentReviewed_sorry_free_and_no_custom_axioms",
                'register_result "clean-negated" where\n'
                '  title := "Clean theorem"\n'
                '  review := .agentReviewed\n'
                '  scope := "Complete sorry-free proof with no `sorry` or custom axioms (without extra axioms)."\n',
            ),
            (
                "trailing_todo_comment_before_next_entry_does_not_bleed",
                'register_result "entry-a" where\n'
                '  title := "Entry A"\n'
                '  review := .agentReviewed\n'
                '  scope := "Complete proof."\n\n'
                '-- TODO: review Entry B next\n'
                'register_result "entry-b" where\n'
                '  title := "Entry B"\n'
                '  review := .recorded\n'
                '  scope := "Draft."\n',
            ),
        ]
        for label, src in neg_cases:
            with self.subTest(neg=label):
                hits = self._scan_one("CslibFrontierResults/Entries/Demo.lean", src, rule="register-result-overclaim")
                self.assertEqual(hits, [], hits)
        # Registry.lean itself is excluded.
        self.assertEqual(
            self._scan_one("CslibFrontierResults/Registry.lean", pos_cases[0][1], rule="register-result-overclaim"),
            [],
        )

    def test_linear_time_on_adversarial_inputs(self):
        # Regression guard for all formerly quadratic/cubic regexes & scans.
        for label, src, rel, rule in (
            (
                "forall_exists_commas",
                "module\npublic theorem t : " + "∀ (x : Nat), " * 1500 + "∃ y, y = y := by trivial\n",
                "CslibFrontier/Crypto/Q.lean",
                "post-adversary-exists",
            ),
            (
                "exists_spaces",
                "module\npublic theorem t (A : MyAdversary) : ∃" + " " * 4000 + "x, True := by trivial\n",
                "CslibFrontier/Crypto/Q.lean",
                "post-adversary-exists",
            ),
            (
                "short_binder_isppt_spam",
                "module\npublic theorem t (A B C D : Nat) : " + "IsPPT " * 1500 + "E → ∃ y, y = 0 := by trivial\n",
                "CslibFrontier/Crypto/Q.lean",
                "post-adversary-exists",
            ),
            (
                "unclosed_attr_expose",
                "module\nattribute [" + "expose " * 2000 + "\npublic def myGame : Nat := 0\n",
                "CslibFrontier/Crypto/Q.lean",
                "unexposed-security-game",
            ),
            (
                "unclosed_named_arg_ppt",
                "module\npublic theorem t : IsPPTOn (a :=" + " " * 3000 + "x := by trivial\n",
                "CslibFrontier/Crypto/Q.lean",
                "frozen-domain-ppt",
            ),
            (
                "open_in_chain",
                "module\n" + "open A in " * 1500 + "public def myGame : Nat := 0\n",
                "CslibFrontier/Crypto/Q.lean",
                "unexposed-security-game",
            ),
            (
                "rfc_spaces",
                "-- RFC" + " " * 4000 + "x\npublic def f (a b : List Bool) := listXor a b\n",
                "CslibFrontier/Crypto/Protocols/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "nested_uint32_ofnat",
                "public def f (ctr : Nat) := " + "UInt32.ofNat (" * 1500 + "ctr + 1\n",
                "CslibFrontier/Crypto/Primitives/Q.lean",
                "unguarded-counter-wrap",
            ),
            (
                "tonat_long_ident",
                "module\npublic theorem t (z : ℤ) : (" + "a" * 4000 + ").toNat ≤ 1 := by trivial\n",
                "CslibFrontier/Foundations/Q.lean",
                "unguarded-junk-op-in-prop",
            ),
            (
                "real_log_long_decimal",
                "module\npublic theorem t (x : ℝ) : Real.log (0." + "1" * 4000 + "x) ≤ x := by trivial\n",
                "CslibFrontier/Foundations/Q.lean",
                "unguarded-junk-op-in-prop",
            ),
            (
                "nested_simp_brackets",
                "theorem t_nonvacuous : ∃ x, P x := by " + "simp [" * 1500 + "]\n",
                "CslibFrontierTests/Q.lean",
                "toy-nonvacuity-witness",
            ),
            (
                "sorry_spaces_registry",
                'register_result "q" where\n  review := .agentReviewed\n  scope := "sorry'
                + " " * 4000
                + 'x"\n',
                "CslibFrontierResults/Entries/Q.lean",
                "register-result-overclaim",
            ),
        ):
            with self.subTest(case=label, rule=rule):
                self._scan_one(rel, src, rule=rule)


class SemanticAdvisoryCLITests(unittest.TestCase):
    """End-to-end CLI, git-diff hunk scoping, GitHub formatting, and strict-mode tests."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="semantic-advisory-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "maintenance.auto", "false")
        self.git("config", "gc.auto", "0")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")

    def git(self, *args: str) -> str:
        res = subprocess.run(
            ["git", "-C", str(self.root), *args],
            text=True,
            capture_output=True,
            check=True,
        )
        return res.stdout

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def _run_cli(self, argv: list[str], *, env_extra: dict[str, str] | None = None) -> tuple[int, str]:
        buf = io.StringIO()
        old_env = os.environ.copy()
        try:
            # Never leak synthetic test output into a live CI runner's GITHUB_STEP_SUMMARY.
            os.environ.pop("GITHUB_STEP_SUMMARY", None)
            if env_extra:
                os.environ.update(env_extra)
            with redirect_stdout(buf):
                rc = csa.main(["--root", str(self.root), *argv])
        finally:
            os.environ.clear()
            os.environ.update(old_env)
        return rc, buf.getvalue()

    def test_base_diff_scoping_ignores_untouched_legacy_and_proof_edits(self):
        # Seed commit with pre-existing legacy violations.
        self.write(
            "CslibFrontier/Crypto/Legacy.lean",
            "module\n"
            "public def legacyGame : Nat := 0\n"
            "public theorem legacyLog (x : ℝ) : Real.log x ≤ x := by\n"
            "  trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        base_sha = self.git("rev-parse", "HEAD").strip()

        # Edit ONLY the proof body of `legacyLog` -> must emit 0 findings!
        self.write(
            "CslibFrontier/Crypto/Legacy.lean",
            "module\n"
            "public def legacyGame : Nat := 0\n"
            "public theorem legacyLog (x : ℝ) : Real.log x ≤ x := by\n"
            "  have _ := Real.log x\n"
            "  trivial\n",
        )
        rc, out = self._run_cli(["--base", base_sha, "--json"])
        self.assertEqual(rc, 0)
        data = json.loads(out)
        self.assertEqual(data["total_findings"], 0, data)

        # Now add a genuinely new unexposed security game in a new untracked file + new line in Legacy.
        self.write(
            "CslibFrontier/Crypto/Legacy.lean",
            "module\n"
            "public def legacyGame : Nat := 0\n"
            "public theorem legacyLog (x : ℝ) : Real.log x ≤ x := by\n"
            "  trivial\n"
            "public def freshProtocol : Nat := 1\n",
        )
        self.write(
            "CslibFrontier/Crypto/NewFile.lean",
            "module\n"
            "public theorem badPpt : IsPPTOn encUnit encBool (fun _ => pure true) := by trivial\n",
        )
        rc, out = self._run_cli(["--base", base_sha, "--json"])
        self.assertEqual(rc, 0)
        data = json.loads(out)
        found = {(f["rule"], f["path"], f["symbol"]) for f in data["findings"]}
        self.assertEqual(
            found,
            {
                ("unexposed-security-game", "CslibFrontier/Crypto/Legacy.lean", "freshProtocol"),
                ("frozen-domain-ppt", "CslibFrontier/Crypto/NewFile.lean", "badPpt"),
            },
        )
        # Untouched `legacyGame` and `legacyLog` are NOT reported in `--base` mode.
        # In `--all` mode, ALL 4 are reported!
        rc_all, out_all = self._run_cli(["--all", "--json"])
        self.assertEqual(rc_all, 0)
        all_syms = {f["symbol"] for f in json.loads(out_all)["findings"]}
        self.assertEqual(all_syms, {"legacyGame", "legacyLog", "freshProtocol", "badPpt"})

    def test_cli_stats_github_summary_and_strict_modes(self):
        self.write(
            "CslibFrontier/Crypto/Demo.lean",
            "module\n"
            "public def leakedGame : Nat := 0\n",
        )
        self.write(
            "CslibFrontierResults/Entries/Demo.lean",
            'register_result "overclaim-demo" where\n'
            '  title := "Demo"\n'
            '  review := .agentReviewed\n'
            '  scope := "TODO: complete proof"\n',
        )
        self.write(
            "CslibFrontierTests/Demo.lean",
            "theorem demo_nonvacuous : ∃ u, P u := ⟨Unit.unit, rfl⟩\n",
        )

        # Default (advisory) exits 0 even with findings.
        rc_adv, out_stats = self._run_cli(["--all", "--stats"])
        self.assertEqual(rc_adv, 0)
        self.assertIn("unexposed-security-game", out_stats)
        self.assertIn("register-result-overclaim", out_stats)
        self.assertIn("toy-nonvacuity-witness", out_stats)

        # `--strict` exits 1 when findings are present.
        rc_strict, _ = self._run_cli(["--all", "--strict"])
        self.assertEqual(rc_strict, 1)

        # `--github` emits `::notice` lines and writes Markdown to both `--summary-file` and
        # `$GITHUB_STEP_SUMMARY`, still exiting 0 by default.
        step_summary = self.root / "step_summary.md"
        extra_summary = self.root / "extra_summary.md"
        rc_gh, out_gh = self._run_cli(
            ["--all", "--github", "--summary-file", str(extra_summary)],
            env_extra={"GITHUB_STEP_SUMMARY": str(step_summary)},
        )
        self.assertEqual(rc_gh, 0)
        self.assertIn("::notice file=CslibFrontier/Crypto/Demo.lean,line=2,", out_gh)
        self.assertIn("title=Semantic advisory%3A unexposed-security-game::", out_gh)
        for path in (step_summary, extra_summary):
            md = path.read_text(encoding="utf-8")
            self.assertIn("### Semantic faithfulness notices (advisory)", md)
            self.assertIn("`unexposed-security-game`", md)
            self.assertIn("`register-result-overclaim`", md)
            self.assertIn("`toy-nonvacuity-witness`", md)

    def test_strict_exits_zero_when_clean(self):
        self.write(
            "CslibFrontier/Crypto/Clean.lean",
            "module\n@[expose] public def cleanGame : Nat := 0\n",
        )
        rc, out = self._run_cli(["--all", "--strict"])
        self.assertEqual(rc, 0, out)
        self.assertIn("No semantic faithfulness advisories", out)

    def test_base_mode_cross_file_caller_and_preexisting_edit(self):
        # Seed commit with pre-existing defs AND an untouched sibling file that already references
        # `ValidMoved` and `MovedCfg.usedInSibling` (which we will add in a brand-new file below,
        # exercising live `--base` cross-file `git grep -z` clearance).
        self.write(
            "CslibFrontier/Crypto/Defs.lean",
            "module\n"
            "public def ValidOld (n : Nat) : Prop := 0 < n\n"
            "public structure OldCfg where\n"
            "  usedByOther : Nat\n",
        )
        self.write(
            "CslibFrontier/Crypto/Caller.lean",
            "module\n"
            "public theorem uses_old (c : OldCfg) (h : ValidOld c.usedByOther) : True := trivial\n"
            "public theorem uses_moved (m : MovedCfg) (h : ValidMoved m.usedInSibling) : True := trivial\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        base_sha = self.git("rev-parse", "HEAD").strip()

        # Reformat existing decl/field headers in Defs.lean, add a brand-new file Defs2.lean with
        # both sibling-referenced items (must be cleared via git grep -z!) and truly unused items.
        self.write(
            "CslibFrontier/Crypto/Defs.lean",
            "module\n"
            "public def ValidOld (n : Nat) : Prop := 1 ≤ n\n"
            "public def ValidBrandNew (n : Nat) : Prop := 0 < n\n"
            "public structure OldCfg where\n"
            "  usedByOther : Nat := 0\n"
            "  brandNewUnused : Nat\n",
        )
        self.write(
            "CslibFrontier/Crypto/Defs2.lean",
            "module\n"
            "public def ValidMoved (n : Nat) : Prop := 0 < n\n"
            "public structure MovedCfg where\n"
            "  usedInSibling : Nat\n"
            "  trulyUnusedField : Nat\n",
        )
        rc, out = self._run_cli(["--base", base_sha, "--json"])
        self.assertEqual(rc, 0)
        found = {(f["rule"], f["symbol"]) for f in json.loads(out)["findings"]}
        self.assertEqual(
            found,
            {
                ("unused-valid-predicate", "ValidBrandNew"),
                ("unread-structure-field", "OldCfg.brandNewUnused"),
                ("unread-structure-field", "MovedCfg.trulyUnusedField"),
            },
        )

    def test_github_stdout_and_markdown_sanitize_multiline_injection(self):
        self.write(
            "CslibFrontierResults/Entries/Inject.lean",
            'register_result "bad\\n::error::injected \\| `code` <img src=x> [link](u) '
            + "Z" * 200
            + '" where\n'
            '  title := "Demo"\n'
            '  review := .agentReviewed\n'
            '  scope := "TODO: finish"\n',
        )
        self.write(
            "CslibFrontier/Crypto/Multi.lean",
            "module\n"
            "public theorem sec : ∀ (D :\n"
            "  OracleDistinguisher), D.IsPPT → ∃ x, P D x := by trivial\n",
        )
        summary = self.root / "summary.md"
        outer_step_summary = self.root / "outer_ci_summary.md"
        old_outer = os.environ.get("GITHUB_STEP_SUMMARY")
        os.environ["GITHUB_STEP_SUMMARY"] = str(outer_step_summary)
        try:
            rc, out = self._run_cli(["--all", "--github", "--summary-file", str(summary)])
        finally:
            if old_outer is None:
                os.environ.pop("GITHUB_STEP_SUMMARY", None)
            else:
                os.environ["GITHUB_STEP_SUMMARY"] = old_outer
        self.assertEqual(rc, 0)
        # Outer GITHUB_STEP_SUMMARY must NOT be polluted by tests!
        self.assertFalse(outer_step_summary.exists())
        # No stdout line may begin with an injected workflow command (`::error::`).
        for line in out.splitlines():
            self.assertFalse(line.startswith("::error::"), f"injected workflow command: {line!r}")
            if line.startswith("::notice"):
                self.assertNotIn("\n", line)
        md = summary.read_text(encoding="utf-8")
        table_rows = [l for l in md.splitlines() if l.startswith("| `CslibFrontier")]
        self.assertEqual(len(table_rows), 2, md)
        inject_rows = [r for r in table_rows if "Inject.lean" in r]
        self.assertEqual(len(inject_rows), 1, table_rows)
        inject_row = inject_rows[0]
        self.assertIn("\\\\\\|", inject_row)
        self.assertIn("&lt;img", inject_row)
        self.assertIn("\\[link\\]", inject_row)
        self.assertNotIn("<img", inject_row)
        self.assertLess(len(inject_row), 450)
        for row in table_rows:
            self.assertNotIn("\r", row)


if __name__ == "__main__":
    unittest.main()
