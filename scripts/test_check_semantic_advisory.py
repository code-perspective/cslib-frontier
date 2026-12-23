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
import time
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
                "isPPT_encUnit_direct",
                "module\npublic theorem t : IsPPT encUnit (fun _ _ => pure ()) := by trivial\n",
            ),
            (
                "isOraclePPT_unit_direct",
                "module\npublic theorem t : IsOraclePPT Unit (fun _ _ => pure ()) := by trivial\n",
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
                "rfc_listXor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Follows RFC 9420 Section 7. -/\ndef mask (n : Nat) (a b : List Bool) := BitString.listXor n [a, b]\n",
            ),
            (
                "rfc_zipWith_xor",
                "CslibFrontier/Crypto/Protocols/Demo.lean",
                "/-- Implements [RFC8439] stream encryption. -/\ndef xorBytes (a b : List UInt8) := List.zipWith (· ^^^ ·) a b\n",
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
                "guarded_A_MAX_and_dkLen",
                "CslibFrontier/Crypto/Primitives/Demo.lean",
                "def derive (dkLen : Nat) (ctr : UInt32) : UInt32 := ctr + 1\n",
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
            "inductive NodeWF : Prop where\n  | mk : NodeWF\n"
            "def BlockValid (n : Nat) : Prop := n = 0\n"
            "def ValidRec (n : Nat) : Prop := match n with | 0 => True | k + 1 => ValidRec k\n"
        )
        hits = self._scan_one("CslibFrontier/Crypto/Demo.lean", src_pos, rule="unused-valid-predicate")
        symbols = {h.symbol for h in hits}
        self.assertEqual(
            symbols,
            {"ValidParams", "IsValidKey", "StateWellFormed", "NodeWF", "BlockValid", "ValidRec"},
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
            ("iInf", "module\npublic lemma l (f : ℕ → ℝ) : iInf f ≤ 1 := by trivial\n"),
            ("tsum_ident", "module\npublic theorem t (f : ℕ → ℝ) : tsum f ≤ 1 := by trivial\n"),
            ("tsum_symbol", "module\npublic theorem t (f : ℕ → ℝ) : ∑' i, f i ≤ 1 := by trivial\n"),
            ("ofReal", "module\npublic theorem t (x : ℝ) : ENNReal.ofReal x ≤ 1 := by trivial\n"),
            ("bochner_integral", "module\npublic theorem t (f : ℝ → ℝ) : ∫ x, f x ∂μ = 0 := by trivial\n"),
            ("int_toNat", "module\npublic theorem t (z : ℤ) : z.toNat ≤ 5 := by trivial\n"),
            ("real_log", "module\npublic theorem t (x : ℝ) : Real.log x ≤ x := by trivial\n"),
            ("def_prop_sig", "module\npublic def BadProp (x : ℝ) (h : Real.log x ≤ 1) : Prop := True\n"),
        ]
        for label, src in cases:
            with self.subTest(case=label):
                hits = self._scan_one("CslibFrontier/Foundations/Demo.lean", src, rule="unguarded-junk-op-in-prop")
                self.assertEqual(len(hits), 1, hits)
                self.assertEqual(hits[0].rule, "unguarded-junk-op-in-prop")

    def test_rule6_unguarded_junk_op_in_prop_negatives(self):
        cases = [
            ("sInf_guarded", "module\npublic theorem t (S : Set ℝ) (hb : BddBelow S) (hn : S.Nonempty) : sInf S ≤ 1 := by trivial\n"),
            ("tsum_summable", "module\npublic theorem t (f : ℕ → ℝ) (hs : Summable f) : ∑' i, f i ≤ 1 := by trivial\n"),
            ("tsum_ennreal_total", "module\npublic theorem t (f : ℕ → ℝ≥0∞) : ∑' i, f i ≤ 1 := by trivial\n"),
            ("bochner_integrable", "module\npublic theorem t (f : ℝ → ℝ) (hi : Integrable f μ) : ∫ x, f x ∂μ = 0 := by trivial\n"),
            ("lebesgue_lintegral", "module\npublic theorem t (f : ℝ → ℝ≥0∞) : ∫⁻ x, f x ∂μ = 0 := by trivial\n"),
            ("bool_toNat_total", "module\npublic theorem t (a b : Bool) : a.toNat + b.toNat ≤ 2 := by trivial\n"),
            ("int_toNat_guarded", "module\npublic theorem t (z : ℤ) (hz : 0 ≤ z) : z.toNat ≤ 5 := by trivial\n"),
            ("real_log_const", "module\npublic theorem t (x : ℝ) : x ≤ 2 / Real.log 2 := by trivial\n"),
            ("real_log_guarded_pos", "module\npublic theorem t (x : ℝ) (hx : 0 < x) : Real.log x ≤ x := by trivial\n"),
            ("real_log_guarded_ge_2", "module\npublic theorem t (n : ℕ) (hn : 2 ≤ n) : Real.log (n : ℝ) ≤ n := by trivial\n"),
            ("ofReal_norm", "module\npublic theorem t (x : ℝ) : ENNReal.ofReal ‖x‖ ≤ 1 := by trivial\n"),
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
                "status_verified_todo",
                'register_result "demo-a" where\n'
                '  title := "Demo"\n'
                '  status := .verified\n'
                '  scope := "TODO: finish reduction"\n',
            ),
            (
                "status_reviewed_sorry",
                'register_result "demo-b" where\n'
                '  title := "Demo"\n'
                '  status := .reviewed\n'
                '  scope := "uses sorry in helper"\n',
            ),
            (
                "status_verified_partial",
                'register_result "demo-c" where\n'
                '  title := "Demo"\n'
                '  status := .verified\n'
                '  scope := "partial formalization of Theorem 1"\n',
            ),
            (
                "status_reviewed_axiom",
                'register_result "demo-d" where\n'
                '  title := "Demo"\n'
                '  status := .reviewed\n'
                '  scope := "relies on custom axiom"\n',
            ),
            (
                "review_agentReviewed_tbd",
                'register_result "demo-e" where\n'
                '  title := "Demo"\n'
                '  review := .agentReviewed\n'
                '  scope := "locator TBD"\n',
            ),
            (
                "review_humanReviewed_partial_formalization",
                'register_result "demo-f" where\n'
                '  title := "Demo"\n'
                '  review := .humanReviewed\n'
                '  scope := "only partially formalized"\n',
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
                "clean_verified",
                'register_result "demo-clean" where\n'
                '  title := "Clean theorem"\n'
                '  status := .verified\n'
                '  scope := "Complete proof matching Theorem 1."\n',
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
        t0 = time.monotonic()
        rc, out = self._run_cli(["--base", base_sha, "--json"])
        elapsed = time.monotonic() - t0
        self.assertEqual(rc, 0)
        self.assertLess(elapsed, 5.0)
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
            '  status := .verified\n'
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


if __name__ == "__main__":
    unittest.main()
