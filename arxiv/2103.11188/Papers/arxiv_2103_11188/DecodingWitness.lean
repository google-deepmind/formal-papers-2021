module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Panaccione, "Attaining Sudan's
   decoding radius with no genus penalty for algebraic geometry codes", arXiv:2103.11188 (v2),
   https://arxiv.org/abs/2103.11188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11188.Errata
public import Papers.arxiv_2103_11188.PowerDecodingGeneral
public import Papers.arxiv_2103_11188.SudanAppendix

import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

/-!
# Unconditional Non-Degenerate Joint Decoding Witness

This module establishes an unconditional non-degenerate joint-hypothesis witness
(`Papers.arxiv_2103_11188.nonvacuity_decoding_witness`) on a nontrivial `[7, 2, 6]`
Reed–Solomon code over `RatFunc (ZMod 7)` (`⊥ < C < ⊤`) simultaneously inhabiting all standing
and theorem hypotheses of Isabella Panaccione, *"Attaining Sudan's decoding radius with no genus
penalty for algebraic geometry codes"* (`arXiv:2103.11188v2`):

1. Ehrhard unique decoding (`\label{thm:halfmd}`, `ehrhard_unique_decoding`) at `t = 2 ≤ (d^*-1)/2`
   with nonzero codeword `c ≠ 0` and nonzero error `e₂ ≠ 0`;
2. Beyond-half-designed-distance power decoding (`\label{thm:dec_rad}`, `powerDecodingTwo_theorem`
   at `ℓ = 2` and `powerDecodingGeneral_theorem` at `ℓ = 3`) and modified Sudan decoding
   (`sudanModified_nontrivial_of_radius_bound`) at `t = 3 > (d^* - 1)/2` with `c ≠ 0`, `e₃ ≠ 0`,
   `Δ₀(ℓ = 2) = 0 ≤ 2g`, `Δ₀(ℓ = 3) = 0 ≤ 3g`, attaining the exact equality of `\eqref{dec_rad}`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

section DecodingWitness

local instance instFactPrimeSevenWitness : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

private lemma witness_algPoly_mem_rr {n : ℕ} {D : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hD : D = (n : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))) (q : (ZMod 7)[X])
    (hq : q.natDegree ≤ n) :
    algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) q ∈ riemannRochSpace D :=
  hD ▸ mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mpr ⟨q, degree_le_of_natDegree_le hq, rfl⟩

private lemma witness_goppaEval_eq_eval {M : Divisor (ZMod 7) (RatFunc (ZMod 7))}
    (hM : ∀ j, M.coeff (errata7Place j) = 0) {f : RatFunc (ZMod 7)}
    (hf : f ∈ riemannRochSpace M) (p : (ZMod 7)[X])
    (hfp : f = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p) (j : Fin 7) :
    goppaEvalLinearMap degree_errata7Place hM ⟨f, hf⟩ j = p.eval (errata7Points j) := by
  rw [goppaEvalLinearMap_apply]
  have heq : ∀ (Q : Place (ZMod 7) (RatFunc (ZMod 7))) (hQ : Q.degree = 1),
      Q = Place.adicOfIrreducible (irreducible_X_sub_C (errata7Points j)) →
      ∀ (hp' : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p ∈ Q.integers),
        Q.evalAtRational hQ ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p, hp'⟩ =
          p.eval (errata7Points j) := by
    rintro Q hQ rfl hp'
    exact Place.evalAtRational_algebraMap_polynomial_adicOfIrreducible_X_sub_C
      (errata7Points j) p
  have hinj : (⟨f, mem_integers_of_mem_riemannRochSpace (hM j) hf⟩ :
      (errata7Place j).integers) =
      ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p,
        hfp ▸ mem_integers_of_mem_riemannRochSpace (hM j) hf⟩ := Subtype.ext hfp
  rw [hinj]
  exact heq _ _ (by rw [errata7Place_def, ratFuncReedSolomonPlace_def]) _

private lemma witness_poly_eq_zero_of_natDegree_le_three (h : (ZMod 7)[X])
    (hdeg : h.natDegree ≤ 3) (h3 : h.eval 3 = 0) (h4 : h.eval 4 = 0) (h5 : h.eval 5 = 0)
    (h6 : h.eval 6 = 0) : h = 0 := by
  by_contra hne
  have hsub : ({3, 4, 5, 6} : Finset (ZMod 7)) ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h3
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h4
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h5
        · rw [Finset.mem_singleton.mp hx]; exact h6
  have hc1 : ({3, 4, 5, 6} : Finset (ZMod 7)).card = 4 := by decide
  have hc2 := (Multiset.toFinset_card_le h.roots).trans ((Polynomial.card_roots' h).trans hdeg)
  have := Finset.card_le_card hsub
  omega

private noncomputable def witnessQ₀ : (ZMod 7)[X] :=
  (X - C 3) * (X - C 4) * (X - C 5) * (X - C 6)

private noncomputable def witnessFe₃Poly : (ZMod 7)[X] :=
  (C 4 * X + C 5) * witnessQ₀

private noncomputable def witnessFy₃Poly : (ZMod 7)[X] :=
  X + witnessFe₃Poly

private lemma witnessQ₀_natDeg : witnessQ₀.natDegree ≤ 4 := by
  dsimp [witnessQ₀]; compute_degree!

private lemma witnessQ₀_coeff_four : witnessQ₀.coeff 4 = 1 := by
  dsimp [witnessQ₀]; compute_degree!

private lemma witnessQ₀_roots :
    witnessQ₀.eval 3 = 0 ∧ witnessQ₀.eval 4 = 0 ∧
      witnessQ₀.eval 5 = 0 ∧ witnessQ₀.eval 6 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [witnessQ₀]

private lemma witnessFe₃Poly_natDeg : witnessFe₃Poly.natDegree ≤ 6 := by
  dsimp [witnessFe₃Poly, witnessQ₀]; compute_degree!

private lemma witnessFe₃Poly_eval (j : Fin 7) :
    witnessFe₃Poly.eval (errata7Points j) = (![1, 2, 4, 0, 0, 0, 0] : Fin 7 → ZMod 7) j := by
  rw [errata7Points_apply]
  fin_cases j <;>
    (simp only [witnessFe₃Poly, witnessQ₀, eval_mul, eval_add, eval_sub, eval_C, eval_X]; decide)

private lemma witnessFy₃Poly_eval (j : Fin 7) :
    witnessFy₃Poly.eval (errata7Points j) = (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) j := by
  rw [witnessFy₃Poly, eval_add, eval_X, witnessFe₃Poly_eval, errata7Points_apply]
  fin_cases j <;> decide

private lemma witness_powerLocatorSpace_two_le
    (e₃ : Fin 7 → ZMod 7) (he₃ : e₃ = ![1, 2, 4, 0, 0, 0, 0])
    (fy₃ : RatFunc (ZMod 7))
    (hfy₃ : fy₃ = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) witnessFy₃Poly) :
    powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃ 2 errata7DivisorF₃ ≤
      riemannRochSpace (errata7DivisorF₃ - errorDivisor errata7Place e₃) := by
  have hGG' : errata7DivisorG ≤ errata7DivisorG' := by
    rw [errata7DivisorG_def, errata7DivisorG'_def]
    exact zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by norm_num)
  have hF3_1G : errata7DivisorF₃ + 1 • errata7DivisorG =
      ((4 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
    rw [errata7DivisorF₃_def, errata7DivisorG_def, ← natCast_zsmul, smul_smul, ← add_zsmul]
    norm_num
  have hF3_2G : errata7DivisorF₃ + 2 • errata7DivisorG =
      ((5 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7)) := by
    rw [errata7DivisorF₃_def, errata7DivisorG_def, ← natCast_zsmul, smul_smul, ← add_zsmul]
    norm_num
  have hc9 : ∀ j, (errata7DivisorF₃ + 1 • errata7DivisorG').coeff (errata7Place j) = 0 :=
    coeff_add_nsmul_eq_zero coeff_errata7DivisorF₃ coeff_errata7DivisorG' 1
  have hc15 : ∀ j, (errata7DivisorF₃ + 2 • errata7DivisorG').coeff (errata7Place j) = 0 :=
    coeff_add_nsmul_eq_zero coeff_errata7DivisorF₃ coeff_errata7DivisorG' 2
  intro Λ hΛ
  rw [powerLocatorSpace_two, Submodule.mem_inf, mem_locatorStepSpace_iff,
    mem_locatorStepSpace_iff] at hΛ
  obtain ⟨⟨hΛF₃, hΛmul1⟩, ⟨_, hΛmul2⟩⟩ := hΛ
  obtain ⟨p, hpdeg, rfl⟩ :=
    mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp (errata7DivisorF₃_def ▸ hΛF₃)
  have hp_nat : p.natDegree ≤ 3 := natDegree_le_of_degree_le hpdeg
  obtain ⟨g₁, hg₁, h₁, hh₁, hgh₁⟩ := Submodule.mem_sup.mp hΛmul1
  obtain ⟨q₁, hq₁deg, rfl⟩ :=
    mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp (hF3_1G ▸ hg₁)
  have hq₁_nat : q₁.natDegree ≤ 4 := natDegree_le_of_degree_le hq₁deg
  have h1_9 : h₁ ∈ riemannRochSpace (errata7DivisorF₃ + 1 • errata7DivisorG') :=
    riemannRochSpace_mono (sub_le_self _ (goppaEvalDivisor_nonneg _)) hh₁
  have h1_ev : goppaEvalLinearMap degree_errata7Place hc9 ⟨h₁, h1_9⟩ = 0 :=
    LinearMap.mem_ker.mp ((SetLike.ext_iff.mp
      (ker_goppaEvalLinearMap errata7Place_injective degree_errata7Place hc9) ⟨h₁, h1_9⟩).mpr hh₁)
  have hev1 : ∀ j : Fin 7,
      p.eval (errata7Points j) * witnessFy₃Poly.eval (errata7Points j) =
        q₁.eval (errata7Points j) := by
    intro j
    have hmem9 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (p * witnessFy₃Poly) ∈
        riemannRochSpace (errata7DivisorF₃ + 1 • errata7DivisorG') := by
      rw [map_mul, ← hfy₃, ← pow_one fy₃, ← hgh₁]
      exact add_mem
        (riemannRochSpace_mono (add_le_add_right (nsmul_le_nsmul_right hGG' 1) _) hg₁) h1_9
    have hval9 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (p * witnessFy₃Poly) =
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) q₁ + h₁ := by
      rw [map_mul, ← hfy₃, ← pow_one fy₃, hgh₁]
    have hsplit : (⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (p * witnessFy₃Poly), hmem9⟩ :
          riemannRochSpace (errata7DivisorF₃ + 1 • errata7DivisorG')) =
        ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) q₁,
          riemannRochSpace_mono (add_le_add_right (nsmul_le_nsmul_right hGG' 1) _) hg₁⟩ +
        ⟨h₁, h1_9⟩ := Subtype.ext hval9
    have hj := congrFun (congrArg (goppaEvalLinearMap degree_errata7Place hc9) hsplit) j
    rw [map_add, Pi.add_apply, congrFun h1_ev j, Pi.zero_apply, add_zero,
      witness_goppaEval_eq_eval hc9 hmem9 (p * witnessFy₃Poly) rfl j,
      witness_goppaEval_eq_eval hc9 _ q₁ rfl j, eval_mul] at hj
    exact hj
  let diff₁ : (ZMod 7)[X] := q₁ - X * p
  let c₀ : ZMod 7 := diff₁.coeff 4
  have hdiff₁_nat : diff₁.natDegree ≤ 4 := by
    refine (natDegree_sub_le _ _).trans (max_le hq₁_nat ?_)
    exact (natDegree_mul_le).trans (by simp; omega)
  have hrem₁_deg : (diff₁ - C c₀ * witnessQ₀).natDegree ≤ 3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_sub, coeff_C_mul]
    have hk4 : 4 ≤ k := hk
    rcases eq_or_lt_of_le hk4 with rfl | hk5
    · simp [c₀, witnessQ₀_coeff_four]
    · have hk_diff : diff₁.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hk_q₀ : witnessQ₀.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (witnessQ₀_natDeg.trans_lt (by omega))
      simp [hk_diff, hk_q₀]
  have hrem₁_zero : diff₁ - C c₀ * witnessQ₀ = 0 := by
    refine witness_poly_eq_zero_of_natDegree_le_three _ hrem₁_deg ?_ ?_ ?_ ?_
    · have h := hev1 3
      rw [witnessFy₃Poly_eval 3, errata7Points_apply,
        show ((3 : Fin 7).1 : ZMod 7) = 3 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 3 = 3 from rfl] at h
      simp [diff₁, witnessQ₀_roots.1]; linear_combination -h
    · have h := hev1 4
      rw [witnessFy₃Poly_eval 4, errata7Points_apply,
        show ((4 : Fin 7).1 : ZMod 7) = 4 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 4 = 4 from rfl] at h
      simp [diff₁, witnessQ₀_roots.2.1]; linear_combination -h
    · have h := hev1 5
      rw [witnessFy₃Poly_eval 5, errata7Points_apply,
        show ((5 : Fin 7).1 : ZMod 7) = 5 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 5 = 5 from rfl] at h
      simp [diff₁, witnessQ₀_roots.2.2.1]; linear_combination -h
    · have h := hev1 6
      rw [witnessFy₃Poly_eval 6, errata7Points_apply,
        show ((6 : Fin 7).1 : ZMod 7) = 6 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 6 = 6 from rfl] at h
      simp [diff₁, witnessQ₀_roots.2.2.2]; linear_combination -h
  have hdiff₁_eq : diff₁ = C c₀ * witnessQ₀ := sub_eq_zero.mp hrem₁_zero
  have hp0_eq : p.eval 0 = 3 * c₀ := by
    have h := hev1 0
    rw [witnessFy₃Poly_eval 0, errata7Points_apply,
      show ((0 : Fin 7).1 : ZMod 7) = 0 from rfl,
      show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 0 = 1 from rfl] at h
    have hq₀0 : witnessQ₀.eval 0 = 3 := by
      simp only [witnessQ₀, eval_mul, eval_sub, eval_X, eval_C]; decide
    have hd := congrArg (eval (0 : ZMod 7)) hdiff₁_eq
    simp only [diff₁, eval_sub, eval_mul, eval_X, eval_C, hq₀0, zero_mul, sub_zero] at hd
    linear_combination h + hd
  have hp1_eq : p.eval 1 = 4 * c₀ := by
    have h := hev1 1
    rw [witnessFy₃Poly_eval 1, errata7Points_apply,
      show ((1 : Fin 7).1 : ZMod 7) = 1 from rfl,
      show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 1 = 3 from rfl] at h
    have hq₀1 : witnessQ₀.eval 1 = 1 := by
      simp only [witnessQ₀, eval_mul, eval_sub, eval_X, eval_C]; decide
    have hd := congrArg (eval (1 : ZMod 7)) hdiff₁_eq
    simp only [diff₁, eval_sub, eval_mul, eval_X, eval_C, hq₀1, one_mul, mul_one] at hd
    have h2c₀ : 2 * p.eval 1 = c₀ := by linear_combination h + hd
    calc p.eval 1 = 1 * p.eval 1 := (one_mul _).symm
      _ = (4 * 2) * p.eval 1 := by rw [show (1 : ZMod 7) = 4 * 2 from by decide]
      _ = 4 * (2 * p.eval 1) := mul_assoc 4 2 _
      _ = 4 * c₀ := by rw [h2c₀]
  have hp2_eq : p.eval 2 = 6 * c₀ := by
    have h := hev1 2
    rw [witnessFy₃Poly_eval 2, errata7Points_apply,
      show ((2 : Fin 7).1 : ZMod 7) = 2 from rfl,
      show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 2 = 6 from rfl] at h
    have hq₀2 : witnessQ₀.eval 2 = 3 := by
      simp only [witnessQ₀, eval_mul, eval_sub, eval_X, eval_C]; decide
    have hd := congrArg (eval (2 : ZMod 7)) hdiff₁_eq
    simp only [diff₁, eval_sub, eval_mul, eval_X, eval_C, hq₀2] at hd
    have h4c₀ : 4 * p.eval 2 = 3 * c₀ := by linear_combination h + hd
    calc p.eval 2 = 1 * p.eval 2 := (one_mul _).symm
      _ = (2 * 4) * p.eval 2 := by rw [show (1 : ZMod 7) = 2 * 4 from by decide]
      _ = 2 * (4 * p.eval 2) := mul_assoc 2 4 _
      _ = 2 * (3 * c₀) := by rw [h4c₀]
      _ = 6 * c₀ := by ring
  obtain ⟨g₂, hg₂, h₂, hh₂, hgh₂⟩ := Submodule.mem_sup.mp hΛmul2
  obtain ⟨q₂, hq₂deg, rfl⟩ :=
    mem_riemannRochSpace_zsmul_ofPoint_infty_iff.mp (hF3_2G ▸ hg₂)
  have hq₂_nat : q₂.natDegree ≤ 5 := natDegree_le_of_degree_le hq₂deg
  have h2_15 : h₂ ∈ riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG') :=
    riemannRochSpace_mono (sub_le_self _ (goppaEvalDivisor_nonneg _)) hh₂
  have h2_ev : goppaEvalLinearMap degree_errata7Place hc15 ⟨h₂, h2_15⟩ = 0 :=
    LinearMap.mem_ker.mp ((SetLike.ext_iff.mp
      (ker_goppaEvalLinearMap errata7Place_injective degree_errata7Place hc15) ⟨h₂, h2_15⟩).mpr hh₂)
  have hev2 : ∀ j : Fin 7,
      p.eval (errata7Points j) * witnessFy₃Poly.eval (errata7Points j) ^ 2 =
        q₂.eval (errata7Points j) := by
    intro j
    have hmem15 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (p * witnessFy₃Poly ^ 2) ∈
        riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG') := by
      rw [map_mul, map_pow, ← hfy₃, ← hgh₂]
      exact add_mem
        (riemannRochSpace_mono (add_le_add_right (nsmul_le_nsmul_right hGG' 2) _) hg₂) h2_15
    have hval15 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (p * witnessFy₃Poly ^ 2) =
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) q₂ + h₂ := by
      rw [map_mul, map_pow, ← hfy₃, hgh₂]
    have hsplit : (⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (p * witnessFy₃Poly ^ 2), hmem15⟩ :
          riemannRochSpace (errata7DivisorF₃ + 2 • errata7DivisorG')) =
        ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) q₂,
          riemannRochSpace_mono (add_le_add_right (nsmul_le_nsmul_right hGG' 2) _) hg₂⟩ +
        ⟨h₂, h2_15⟩ := Subtype.ext hval15
    have hj := congrFun (congrArg (goppaEvalLinearMap degree_errata7Place hc15) hsplit) j
    rw [map_add, Pi.add_apply, congrFun h2_ev j, Pi.zero_apply, add_zero,
      witness_goppaEval_eq_eval hc15 hmem15 (p * witnessFy₃Poly ^ 2) rfl j,
      witness_goppaEval_eq_eval hc15 _ q₂ rfl j, eval_mul, eval_pow] at hj
    exact hj
  let diff₂ : (ZMod 7)[X] := q₂ - X ^ 2 * p
  let d₁ : ZMod 7 := diff₂.coeff 5
  let d₀ : ZMod 7 := diff₂.coeff 4 - d₁ * witnessQ₀.coeff 3
  have hdiff₂_nat : diff₂.natDegree ≤ 5 := by
    refine (natDegree_sub_le _ _).trans (max_le hq₂_nat ?_)
    exact (natDegree_mul_le).trans (by simp; omega)
  have hlin_deg : (C d₁ * X + C d₀).natDegree ≤ 1 := by compute_degree!
  have hrem₂_deg : (diff₂ - (C d₁ * X + C d₀) * witnessQ₀).natDegree ≤ 3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_sub]
    have hk4 : 4 ≤ k := hk
    rcases eq_or_lt_of_le hk4 with rfl | hk5
    · have hmul4 : ((C d₁ * X + C d₀) * witnessQ₀).coeff 4 =
          d₁ * witnessQ₀.coeff 3 + d₀ * witnessQ₀.coeff 4 := by
        rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul]
      rw [hmul4, witnessQ₀_coeff_four, mul_one]
      simp [d₀]
    · have hk5' : 5 ≤ k := hk5
      rcases eq_or_lt_of_le hk5' with rfl | hk6
      · have hmul5 : ((C d₁ * X + C d₀) * witnessQ₀).coeff 5 =
            d₁ * witnessQ₀.coeff 4 + d₀ * witnessQ₀.coeff 5 := by
          rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul]
        have hq₀5 : witnessQ₀.coeff 5 = 0 :=
          coeff_eq_zero_of_natDegree_lt (witnessQ₀_natDeg.trans_lt (by omega))
        rw [hmul5, witnessQ₀_coeff_four, hq₀5, mul_one, mul_zero, add_zero]
        simp [d₁]
      · have hk_diff : diff₂.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hprod_nat : ((C d₁ * X + C d₀) * witnessQ₀).natDegree ≤ 5 :=
          (natDegree_mul_le).trans (by have := witnessQ₀_natDeg; omega)
        have hk_prod : ((C d₁ * X + C d₀) * witnessQ₀).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk_diff, hk_prod, sub_zero]
  have hrem₂_zero : diff₂ - (C d₁ * X + C d₀) * witnessQ₀ = 0 := by
    refine witness_poly_eq_zero_of_natDegree_le_three _ hrem₂_deg ?_ ?_ ?_ ?_
    · have h := hev2 3
      rw [witnessFy₃Poly_eval 3, errata7Points_apply,
        show ((3 : Fin 7).1 : ZMod 7) = 3 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 3 = 3 from rfl] at h
      simp [diff₂, witnessQ₀_roots.1]; linear_combination -h
    · have h := hev2 4
      rw [witnessFy₃Poly_eval 4, errata7Points_apply,
        show ((4 : Fin 7).1 : ZMod 7) = 4 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 4 = 4 from rfl] at h
      simp [diff₂, witnessQ₀_roots.2.1]; linear_combination -h
    · have h := hev2 5
      rw [witnessFy₃Poly_eval 5, errata7Points_apply,
        show ((5 : Fin 7).1 : ZMod 7) = 5 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 5 = 5 from rfl] at h
      simp [diff₂, witnessQ₀_roots.2.2.1]; linear_combination -h
    · have h := hev2 6
      rw [witnessFy₃Poly_eval 6, errata7Points_apply,
        show ((6 : Fin 7).1 : ZMod 7) = 6 from rfl,
        show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 6 = 6 from rfl] at h
      simp [diff₂, witnessQ₀_roots.2.2.2]; linear_combination -h
  have hdiff₂_eq : diff₂ = (C d₁ * X + C d₀) * witnessQ₀ := sub_eq_zero.mp hrem₂_zero
  have hd₀_eq : d₀ = c₀ := by
    have h := hev2 0
    rw [witnessFy₃Poly_eval 0, errata7Points_apply,
      show ((0 : Fin 7).1 : ZMod 7) = 0 from rfl,
      show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 0 = 1 from rfl] at h
    have hq₀0 : witnessQ₀.eval 0 = 3 := by
      simp only [witnessQ₀, eval_mul, eval_sub, eval_X, eval_C]; decide
    have hd := congrArg (eval (0 : ZMod 7)) hdiff₂_eq
    simp only [diff₂, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, hq₀0,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero, mul_zero,
      zero_add] at hd
    rw [hd, hp0_eq, one_pow, mul_one] at h
    have h3 : 3 * d₀ = 3 * c₀ := by linear_combination -h
    calc d₀ = 1 * d₀ := (one_mul d₀).symm
      _ = (5 * 3) * d₀ := by rw [show (1 : ZMod 7) = 5 * 3 from by decide]
      _ = 5 * (3 * d₀) := mul_assoc 5 3 d₀
      _ = 5 * (3 * c₀) := by rw [h3]
      _ = (5 * 3) * c₀ := (mul_assoc 5 3 c₀).symm
      _ = 1 * c₀ := by rw [show (5 * 3 : ZMod 7) = 1 from by decide]
      _ = c₀ := one_mul c₀
  have hd₁_eq : d₁ = 3 * c₀ := by
    have h := hev2 1
    rw [witnessFy₃Poly_eval 1, errata7Points_apply,
      show ((1 : Fin 7).1 : ZMod 7) = 1 from rfl,
      show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 1 = 3 from rfl] at h
    have hq₀1 : witnessQ₀.eval 1 = 1 := by
      simp only [witnessQ₀, eval_mul, eval_sub, eval_X, eval_C]; decide
    have hd := congrArg (eval (1 : ZMod 7)) hdiff₂_eq
    simp only [diff₂, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, hq₀1,
      one_pow, one_mul, mul_one] at hd
    rw [hp1_eq, mul_right_comm, show (4 : ZMod 7) * 3 ^ 2 = 1 from by decide, one_mul] at h
    rw [hp1_eq, hd₀_eq, ← h] at hd
    calc d₁ = d₁ + c₀ - c₀ := by ring
      _ = (c₀ - 4 * c₀) - c₀ := by rw [← hd]
      _ = (-4 : ZMod 7) * c₀ := by ring
      _ = 3 * c₀ := by rw [show (-4 : ZMod 7) = 3 from by decide]
  have hc₀_zero : c₀ = 0 := by
    have h := hev2 2
    rw [witnessFy₃Poly_eval 2, errata7Points_apply,
      show ((2 : Fin 7).1 : ZMod 7) = 2 from rfl,
      show (![1, 3, 6, 3, 4, 5, 6] : Fin 7 → ZMod 7) 2 = 6 from rfl] at h
    have hq₀2 : witnessQ₀.eval 2 = 3 := by
      simp only [witnessQ₀, eval_mul, eval_sub, eval_X, eval_C]; decide
    have hd := congrArg (eval (2 : ZMod 7)) hdiff₂_eq
    simp only [diff₂, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, hq₀2] at hd
    rw [hp2_eq, mul_right_comm, show (6 : ZMod 7) * 6 ^ 2 = 6 from by decide] at h
    rw [hp2_eq, hd₁_eq, hd₀_eq, ← h] at hd
    have h3 : 3 * c₀ = 0 := by
      calc 3 * c₀ = ((6 : ZMod 7) - 2 ^ 2 * 6 - (3 * 2 + 1) * 3) * c₀ := by
            rw [show (6 : ZMod 7) - 2 ^ 2 * 6 - (3 * 2 + 1) * 3 = 3 from by decide]
        _ = (6 * c₀ - 2 ^ 2 * (6 * c₀)) - (3 * c₀ * 2 + c₀) * 3 := by ring
        _ = 0 := sub_eq_zero.mpr hd
    calc c₀ = 1 * c₀ := (one_mul c₀).symm
      _ = (5 * 3) * c₀ := by rw [show (1 : ZMod 7) = 5 * 3 from by decide]
      _ = 5 * (3 * c₀) := mul_assoc 5 3 c₀
      _ = 5 * 0 := by rw [h3]
      _ = 0 := mul_zero 5
  rw [mem_riemannRochSpace_iff]
  intro Q
  by_cases hQ : ∃ j : Fin 7, errata7Place j = Q
  · obtain ⟨j, rfl⟩ := hQ
    rw [WeilDivisor.coeff_sub, coeff_errata7DivisorF₃ j,
      coeff_errorDivisor_apply errata7Place_injective]
    split_ifs with hej
    · rw [zero_sub]
      have hpj : p.eval (errata7Points j) = 0 := by
        have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by
          rw [he₃] at hej
          fin_cases j <;> simp at hej ⊢
        rcases hj3 with rfl | rfl | rfl
        · rw [errata7Points_apply, show ((0 : Fin 7).1 : ZMod 7) = 0 from rfl, hp0_eq, hc₀_zero,
            mul_zero]
        · rw [errata7Points_apply, show ((1 : Fin 7).1 : ZMod 7) = 1 from rfl, hp1_eq, hc₀_zero,
            mul_zero]
        · rw [errata7Points_apply, show ((2 : Fin 7).1 : ZMod 7) = 2 from rfl, hp2_eq, hc₀_zero,
            mul_zero]
      have hmem0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p ∈
          (errata7Place j).integers :=
        mem_integers_of_mem_riemannRochSpace (coeff_errata7DivisorF₃ j) hΛF₃
      have hev0 : (errata7Place j).evalAtRational (degree_errata7Place j) ⟨_, hmem0⟩ = 0 := by
        rw [← goppaEvalLinearMap_apply degree_errata7Place coeff_errata7DivisorF₃
          ⟨algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p, hΛF₃⟩ j,
          witness_goppaEval_eq_eval coeff_errata7DivisorF₃ hΛF₃ p rfl j, hpj]
      have hlt := ((errata7Place j).evalAtRational_eq_zero_iff_valuation_lt_one
        (degree_errata7Place j) ⟨_, hmem0⟩).mp hev0
      rcases eq_or_ne (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) p) 0 with h0 | h0
      · simp [h0]
      · have hpos := ((errata7Place j).valuation_lt_one_iff_ord_pos h0).mp hlt
        rw [(errata7Place j).valuation_eq_exp_neg_ord h0, WithZero.exp_le_exp]
        omega
    · rw [sub_zero, ← coeff_errata7DivisorF₃ j]
      exact mem_riemannRochSpace_iff.mp hΛF₃ (errata7Place j)
  · push Not at hQ
    rw [WeilDivisor.coeff_sub, coeff_errorDivisor_of_forall_ne e₃ fun j ↦ (hQ j).symm, sub_zero]
    exact mem_riemannRochSpace_iff.mp hΛF₃ Q

/-- **Unconditional non-degenerate joint decoding witness (`nonvacuity_decoding_witness`)**:
on the nontrivial `[7, 2, 6]` Reed–Solomon code `C = C_L(P, 1 • P_∞)` over `RatFunc (ZMod 7)`
(`⊥ < C < ⊤`, `n = 7`, `g = 0`, `deg G = 1`, `d^* = 6`), all standing and theorem hypotheses
hold simultaneously and non-vacuously for:
1. Ehrhard unique decoding (`\label{thm:halfmd}`, `ehrhard_unique_decoding`) at `t = 2 ≤ (d^*-1)/2`
   with nonzero codeword `c ≠ 0` and nonzero error `e₂ ≠ 0`;
2. Beyond-half-designed-distance power decoding (`\label{thm:dec_rad}`, `powerDecodingTwo_theorem`
   at `ℓ = 2` and `powerDecodingGeneral_theorem` at `ℓ = 3`) and modified Sudan decoding
   (`sudanModified_nontrivial_of_radius_bound`) at `t = 3 > (d^* - 1)/2` with `c ≠ 0`, `e₃ ≠ 0`,
   `Δ₀(ℓ = 2) = 0 ≤ 2g`, `Δ₀(ℓ = 3) = 0 ≤ 3g`, attaining the exact equality of `\eqref{dec_rad}`
   and recovering `fe₃` and `fc`. -/
theorem nonvacuity_decoding_witness :
    let C := goppaEvalCode degree_errata7Place coeff_errata7DivisorG
    let c : Fin 7 → ZMod 7 := fun j ↦ (j.1 : ZMod 7)
    let e₂ : Fin 7 → ZMod 7 := ![1, 1, 0, 0, 0, 0, 0]
    let e₃ : Fin 7 → ZMod 7 := ![1, 2, 4, 0, 0, 0, 0]
    ⊥ < C ∧ C < ⊤ ∧ c ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧
    IsReceivedWord C (c + e₂) c e₂ 2 ∧
    6 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ≤
      designedDistance errata7Place errata7DivisorG ∧
    2 * (2 : ℤ) ≤ designedDistance errata7Place errata7DivisorG - 1 ∧
    errata7DivisorF₂.degree = (2 : ℤ) + 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ∧
    (∃ (W : Divisor (ZMod 7) (RatFunc (ZMod 7)))
       (fc : riemannRochSpace errata7DivisorG) (fe₃ : riemannRochSpace errata7DivisorG')
       (fy₃ : riemannRochSpace errata7DivisorG'),
      W.IsRiemannRochDivisor (genus (ZMod 7) (RatFunc (ZMod 7))) ∧
      errata7DivisorG ≤ errata7DivisorG' ∧
      (W + goppaEvalDivisor errata7Place - errata7DivisorG').dim = 0 ∧
      goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG fc = c ∧
      goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG' fe₃ = e₃ ∧
      IsReceivedWord C (c + e₃) c e₃ 3 ∧
      fy₃.1 = fc.1 + fe₃.1 ∧
      (designedDistance errata7Place errata7DivisorG - 1) / 2 < (3 : ℤ) ∧
      (3 : ℤ) ≤ designedDistance errata7Place errata7DivisorG -
        3 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ∧
      errata7DivisorF₃.degree = (3 : ℤ) + 2 * (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) ∧
      (genus (ZMod 7) (RatFunc (ZMod 7)) : ℤ) - 1 ≤ errata7DivisorG.degree ∧
      (errata7DivisorF₃ + 2 • errata7DivisorG).degree < Fintype.card (Fin 7) ∧
      (errata7DivisorF₃ + 3 • errata7DivisorG).degree < Fintype.card (Fin 7) ∧
      locatorGap errata7Place errata7DivisorG errata7DivisorG' fy₃.1 e₃ 2 errata7DivisorF₃ = 0 ∧
      locatorGap errata7Place errata7DivisorG errata7DivisorG' fy₃.1 e₃ 3 errata7DivisorF₃ = 0 ∧
      3 * (3 : ℤ) ≤ 2 * (Fintype.card (Fin 7) : ℤ) - 3 * errata7DivisorG.degree - 2 ∧
      2 * ((3 : ℤ) + 1) * (3 : ℤ) ≤
        2 * (3 : ℤ) * (Fintype.card (Fin 7) : ℤ) -
          (3 : ℤ) * ((3 : ℤ) + 1) * errata7DivisorG.degree - 2 * (3 : ℤ)) := by
  intro C₀ c e₂ e₃
  have hF := IsFunctionField.ratFunc (ZMod 7)
  have hex := isIntegrallyClosedIn_ratFunc (k := ZMod 7)
  have hGG' : errata7DivisorG ≤ errata7DivisorG' := by
    rw [errata7DivisorG_def, errata7DivisorG'_def]
    exact zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by norm_num)
  have hX_mem : (RatFunc.X : RatFunc (ZMod 7)) ∈ riemannRochSpace errata7DivisorG := by
    simpa [RatFunc.algebraMap_X] using
      witness_algPoly_mem_rr (n := 1) (by rw [errata7DivisorG_def]; rfl) X (by simp)
  let fc : riemannRochSpace errata7DivisorG := ⟨RatFunc.X, hX_mem⟩
  have hfc : goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG fc = c := by
    ext j
    rw [witness_goppaEval_eq_eval coeff_errata7DivisorG hX_mem X RatFunc.algebraMap_X.symm j,
      eval_X, errata7Points_apply]
  have hc_mem : c ∈ C₀ := mem_goppaEvalCode_iff.mpr ⟨fc, hfc⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ (by decide : c 1 ≠ 0) (congrFun h0 1)
  have hC_bot : ⊥ < C₀ := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
    rw [hbot] at hc_mem
    exact hc_ne (by simpa using hc_mem)
  have hdegG : errata7DivisorG.degree < Fintype.card (Fin 7) := by
    rw [degree_errata7DivisorG, Fintype.card_fin]; norm_num
  have hC_dim : Module.finrank (ZMod 7) C₀ = 2 := by
    rw [(goppaEvalCode_parameters hF hex errata7Place_injective degree_errata7Place
      coeff_errata7DivisorG hdegG).1, errata7DivisorG_def,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Divisor.dim_natCast_zsmul_ofPoint_infty]
  have hC_top : C₀ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have h1 := congrArg (fun S : Submodule (ZMod 7) (Fin 7 → ZMod 7) ↦ Module.finrank (ZMod 7) S)
      htop
    rw [hC_dim, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  let W : Divisor (ZMod 7) (RatFunc (ZMod 7)) :=
    (-2 : ℤ) • WeilDivisor.ofPoint (Place.infty (ZMod 7))
  have hW : W.IsRiemannRochDivisor 0 :=
    Divisor.isRiemannRochDivisor_neg_two_zsmul_ofPoint_infty (ZMod 7)
  have hdim0 : (W + goppaEvalDivisor errata7Place - errata7DivisorG').dim = 0 := by
    apply Divisor.dim_eq_zero_of_degree_neg hF
    have hdegW : W.degree = -2 := by simpa using hW.degree_eq hF hex
    rw [map_sub, map_add, hdegW, degree_goppaEvalDivisor degree_errata7Place, Fintype.card_fin,
      degree_errata7DivisorG']
    omega
  let fe₃_val : RatFunc (ZMod 7) := algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) witnessFe₃Poly
  have hfe₃_mem : fe₃_val ∈ riemannRochSpace errata7DivisorG' :=
    witness_algPoly_mem_rr (n := 6) (by rw [errata7DivisorG'_def]; rfl)
      witnessFe₃Poly witnessFe₃Poly_natDeg
  let fe₃ : riemannRochSpace errata7DivisorG' := ⟨fe₃_val, hfe₃_mem⟩
  have hfe₃ : goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG' fe₃ = e₃ := by
    ext j
    exact (witness_goppaEval_eq_eval coeff_errata7DivisorG' hfe₃_mem witnessFe₃Poly rfl j).trans
      (witnessFe₃Poly_eval j)
  let fy₃ : riemannRochSpace errata7DivisorG' :=
    ⟨RatFunc.X + fe₃_val, add_mem (riemannRochSpace_mono hGG' hX_mem) hfe₃_mem⟩
  have hfy₃_eq : fy₃.1 = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) witnessFy₃Poly := by
    change RatFunc.X + algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) witnessFe₃Poly =
      algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X + witnessFe₃Poly)
    rw [map_add, RatFunc.algebraMap_X]
  have hgap2_le :
      powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃.1 2 errata7DivisorF₃ ≤
        riemannRochSpace (errata7DivisorF₃ - errorDivisor errata7Place e₃) :=
    witness_powerLocatorSpace_two_le e₃ rfl fy₃.1 hfy₃_eq
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ (by decide : e₂ 0 ≠ 0) (congrFun h0 0)
  have he₃_ne : e₃ ≠ 0 := fun h0 ↦ (by decide : e₃ 0 ≠ 0) (congrFun h0 0)
  have hrec2 : IsReceivedWord C₀ (c + e₂) c e₂ 2 :=
    isReceivedWord_iff.mpr ⟨hc_mem, by decide, rfl⟩
  have hrec3 : IsReceivedWord C₀ (c + e₃) c e₃ 3 :=
    isReceivedWord_iff.mpr ⟨hc_mem, by decide, rfl⟩
  have hfy₃_eval : goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG' fy₃ = c + e₃ := by
    ext j
    have hsum : fy₃ = ⟨RatFunc.X, riemannRochSpace_mono hGG' hX_mem⟩ + fe₃ := Subtype.ext rfl
    rw [hsum, map_add, Pi.add_apply]
    have hfc' : goppaEvalLinearMap degree_errata7Place coeff_errata7DivisorG'
        ⟨RatFunc.X, riemannRochSpace_mono hGG' hX_mem⟩ = c := by
      ext i
      rw [witness_goppaEval_eq_eval coeff_errata7DivisorG' _ X RatFunc.algebraMap_X.symm i,
        eval_X, errata7Points_apply]
    rw [hfc', hfe₃, Pi.add_apply]
  have hge2 :
      riemannRochSpace (errata7DivisorF₃ - errorDivisor errata7Place e₃) ≤
        powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃.1 2
          errata7DivisorF₃ :=
    riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace errata7Place_injective
      degree_errata7Place coeff_errata7DivisorG coeff_errata7DivisorG' hGG'
      hc_mem rfl hfy₃_eval 2 errata7DivisorF₃
  have hge3 :
      riemannRochSpace (errata7DivisorF₃ - errorDivisor errata7Place e₃) ≤
        powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃.1 3
          errata7DivisorF₃ :=
    riemannRochSpace_sub_errorDivisor_le_powerLocatorSpace errata7Place_injective
      degree_errata7Place coeff_errata7DivisorG coeff_errata7DivisorG' hGG'
      hc_mem rfl hfy₃_eval 3 errata7DivisorF₃
  have heq2 :
      powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃.1 2 errata7DivisorF₃ =
        riemannRochSpace (errata7DivisorF₃ - errorDivisor errata7Place e₃) :=
    le_antisymm hgap2_le hge2
  have heq3 :
      powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃.1 3 errata7DivisorF₃ =
        riemannRochSpace (errata7DivisorF₃ - errorDivisor errata7Place e₃) := by
    refine le_antisymm ?_ hge3
    have h23 :
        powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃.1 3
          errata7DivisorF₃ ≤
        powerLocatorSpace errata7Place errata7DivisorG errata7DivisorG' fy₃.1 2
          errata7DivisorF₃ := by
      rw [powerLocatorSpace_eq_biInf_of_one_le errata7Place errata7DivisorG errata7DivisorG'
          fy₃.1 (ℓ := 3) (by decide) errata7DivisorF₃,
        powerLocatorSpace_eq_biInf_of_one_le errata7Place errata7DivisorG errata7DivisorG'
          fy₃.1 (ℓ := 2) (by decide) errata7DivisorF₃]
      exact biInf_mono fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm ⊢; omega
    exact h23.trans hgap2_le
  have hgap2 :
      locatorGap errata7Place errata7DivisorG errata7DivisorG' fy₃.1 e₃ 2 errata7DivisorF₃ = 0 :=
    (locatorGap_eq_zero_iff hF hge2).mpr heq2
  have hgap3 :
      locatorGap errata7Place errata7DivisorG errata7DivisorG' fy₃.1 e₃ 3 errata7DivisorF₃ = 0 :=
    (locatorGap_eq_zero_iff hF hge3).mpr heq3
  refine ⟨hC_bot, hC_top, hc_ne, he₂_ne, he₃_ne, hrec2,
    by rw [genus_ratFunc, designedDistance_eq, degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [designedDistance_eq, degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, degree_errata7DivisorF₂]; norm_num,
    W, fc, fe₃, fy₃, by simpa [genus_ratFunc] using hW, hGG',
    hdim0, hfc, hfe₃, hrec3, rfl,
    by rw [designedDistance_eq, degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, designedDistance_eq, degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [genus_ratFunc, degree_errata7DivisorF₃]; norm_num,
    by rw [genus_ratFunc, degree_errata7DivisorG]; norm_num,
    by rw [map_add, map_nsmul, degree_errata7DivisorF₃, degree_errata7DivisorG,
      Fintype.card_fin]; norm_num,
    by rw [map_add, map_nsmul, degree_errata7DivisorF₃, degree_errata7DivisorG,
      Fintype.card_fin]; norm_num,
    hgap2, hgap3,
    by rw [degree_errata7DivisorG, Fintype.card_fin]; norm_num,
    by rw [degree_errata7DivisorG, Fintype.card_fin]; norm_num⟩

end DecodingWitness

end Papers.arxiv_2103_11188
