module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Chen, Thomas Trogdon, Shashanka
   Ubaru, "Analysis of stochastic Lanczos quadrature for spectrum approximation",
   arXiv:2105.06595 (v2), https://arxiv.org/abs/2105.06595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2105_06595.Defs
public import Papers.arxiv_2105_06595.GaussQuadDefs
public import Papers.arxiv_2105_06595.KarlinShapleyAndInterlacing
public import Papers.arxiv_2105_06595.LanczosDefs

import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Smooth and Analytic Gaussian Quadrature Error Bounds

Formalization of the smooth and analytic Gaussian quadrature error bounds for `arXiv:2105.06595v2`
under standard Lean axioms:

1. **Smooth Gaussian Quadrature Error**: `IsMonicOrthogonalPoly`, `gaussQuad_smooth_error`,
   `gaussQuad_smooth_error_of_contDiff`, and the counterexample
   `not_gaussQuad_smooth_error_prod_typo` disproving the typographical product in the source.
2. **Analytic Blaschke–Chebyshev Approximation and Quadrature Error**:
   `exists_degreeLE_abs_sub_le_of_differentiableOn_bernsteinEllipse`,
   `abs_integral_sub_le_of_momentsEqualUpTo_analytic`, and `lanczos_quadrature_analytic_bound`.

## Source correspondence

- `lanczos_spec_appendix.tex` Section C (lines 453–501).

## Formalization Notes

- The smooth Gaussian quadrature error formula writes `\int \prod_{i=1}^k p_k(s)^2 d\mu(s)`
  instead of `\int p_k(s)^2 d\mu(s)`.
- The analytic Bernstein ellipse description refers to the sum of major and minor axes (rather than
  semi-axes) as `\rho`.
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2105_06595

/-! ### 1. Smooth Gaussian Quadrature Error -/

section SmoothGaussQuad

/-- `IsMonicOrthogonalPoly μ k p` asserts that `p : ℝ[X]` is a monic degree-`k` polynomial
orthogonal in $L^2(\mathrm{d}\mu)$ to all polynomials of degree strictly less than `k`. -/
def IsMonicOrthogonalPoly (μ : ℝ → ℝ) (k : ℕ) (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.natDegree = k ∧
    ∃ hμ : IsCdf μ, ∀ q ∈ Polynomial.degreeLT ℝ k,
      Integrable (fun x ↦ q.eval x * p.eval x) (measureOfCdf μ hμ) ∧
        ∫ x, q.eval x * p.eval x ∂(measureOfCdf μ hμ) = 0

/-- Definitional unfolding of `IsMonicOrthogonalPoly`. -/
theorem isMonicOrthogonalPoly_def (μ : ℝ → ℝ) (k : ℕ) (p : ℝ[X]) :
    IsMonicOrthogonalPoly μ k p ↔
      p.Monic ∧ p.natDegree = k ∧
        ∃ hμ : IsCdf μ, ∀ q ∈ Polynomial.degreeLT ℝ k,
          Integrable (fun x ↦ q.eval x * p.eval x) (measureOfCdf μ hμ) ∧
            ∫ x, q.eval x * p.eval x ∂(measureOfCdf μ hμ) = 0 := Iff.rfl

/-- Explicit-CDF characterization of `IsMonicOrthogonalPoly`. -/
theorem isMonicOrthogonalPoly_iff {μ : ℝ → ℝ} (hμ : IsCdf μ) (k : ℕ) (p : ℝ[X]) :
    IsMonicOrthogonalPoly μ k p ↔
      p.Monic ∧ p.natDegree = k ∧
        ∀ q ∈ Polynomial.degreeLT ℝ k,
          Integrable (fun x ↦ q.eval x * p.eval x) (measureOfCdf μ hμ) ∧
            ∫ x, q.eval x * p.eval x ∂(measureOfCdf μ hμ) = 0 :=
  ⟨fun ⟨hm, hd, _, h⟩ ↦ ⟨hm, hd, h⟩, fun ⟨hm, hd, h⟩ ↦ ⟨hm, hd, hμ, h⟩⟩

private lemma stepCdf_support_representation {k : ℕ} (θ : Fin k → ℝ) {d : Fin k → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∑ j, d j = 1) (hν : IsCdf (stepCdf θ d)) :
    let S : Finset ℝ := (Finset.univ.filter fun j : Fin k ↦ d j ≠ 0).image θ
    let w : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ θ j = z), d j
    S.card ≤ k ∧ (∀ z ∈ S, 0 < w z) ∧ (∑ z ∈ S, w z = 1) ∧
      ∀ f : ℝ → ℝ, ∫ x, f x ∂(measureOfCdf (stepCdf θ d) hν) = ∑ z ∈ S, w z * f z := by
  classical
  intro S w
  have hcard : S.card ≤ k :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))
  have hw_pos : ∀ z ∈ S, 0 < w z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j₀, hj₀, rfl⟩
    rw [Finset.mem_filter] at hj₀
    exact lt_of_lt_of_le (lt_of_le_of_ne (hd j₀) hj₀.2.symm)
      (Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩))
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂(measureOfCdf (stepCdf θ d) hν) = ∑ z ∈ S, w z * f z := by
    intro f
    rw [integral_measureOfCdf_stepCdf θ hd hsum hν f]
    let s₀ : Finset (Fin k) := Finset.univ.filter fun j ↦ d j ≠ 0
    have hsplit : ∑ j : Fin k, d j * f (θ j) = ∑ j ∈ s₀, d j * f (θ j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ d j ≠ 0)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ d j ≠ 0), d j * f (θ j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hj
          rw [hj, zero_mul]
      rw [hzero, add_zero]
    rw [hsplit,
      ← Finset.sum_fiberwise_of_maps_to (s := s₀) (fun _ hj ↦ Finset.mem_image_of_mem θ hj)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hθ : θ j = z
    · by_cases hdj : d j ≠ 0 <;> simp [hθ, hdj, not_not.mp]
    · simp [hθ]
  have hw_sum : ∑ z ∈ S, w z = 1 := by
    have : IsProbabilityMeasure (measureOfCdf (stepCdf θ d) hν) :=
      isProbabilityMeasure_measureOfCdf _ hν
    simpa using (hint (fun _ ↦ 1)).symm
  exact ⟨hcard, hw_pos, hw_sum, hint⟩

private lemma support_subset_Icc_of_isGaussQuadRuleWith {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ}
    (hgq : IsGaussQuadRuleWith μ k θ d ν) :
    let S : Finset ℝ := (Finset.univ.filter fun j : Fin k ↦ d j ≠ 0).image θ
    ∀ z ∈ S, z ∈ Set.Icc a b := by
  classical
  intro S z₀ hz₀
  rcases (isGaussQuadRuleWith_def μ k θ d ν).mp hgq with ⟨hk, _, hd, hν_eq, hmom⟩
  have hν_fun : ν = stepCdf θ d := funext hν_eq
  have hsum : ∑ j, d j = 1 := tendsto_nhds_unique
    ((tendsto_stepCdf_atTop_sum θ d).congr fun x ↦ (hν_eq x).symm) hν.tendsto_atTop
  have hν_step : IsCdf (stepCdf θ d) := hν_fun ▸ hν
  obtain ⟨hcard, hw_pos, _, hint⟩ := stepCdf_support_representation θ hd hsum hν_step
  set w : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ θ j = z), d j
  have hmom_poly : ∀ P : ℝ[X], P.natDegree ≤ 2 * k - 1 →
      ∫ s, P.eval s ∂(measureOfCdf μ hμ) = ∑ z ∈ S, w z * P.eval z := fun P hP ↦ by
    have hmem : P ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) :=
      Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hP)
    rw [((momentsEqualUpTo_iff hμ hν (2 * k - 1)).mp hmom P hmem).2.2,
      show measureOfCdf ν hν = measureOfCdf (stepCdf θ d) hν_step by subst hν_fun; rfl, hint]
  have hcardS : S.card ≤ k := hcard
  set P₀ : ℝ[X] := ∏ z ∈ S.erase z₀, (X - C z : ℝ[X]) ^ 2
  have hP_deg : P₀.natDegree ≤ 2 * (k - 1) := by
    have h1 : P₀.natDegree ≤ ∑ z ∈ S.erase z₀, ((X - C z : ℝ[X]) ^ 2).natDegree :=
      natDegree_prod_le (S.erase z₀) fun z ↦ (X - C z : ℝ[X]) ^ 2
    have h2 : ∑ z ∈ S.erase z₀, ((X - C z : ℝ[X]) ^ 2).natDegree ≤ (S.erase z₀).card * 2 :=
      (Finset.sum_le_card_nsmul _ _ 2 fun _ _ ↦ natDegree_pow_le.trans (by simp)).trans_eq
        (smul_eq_mul _ _)
    have h3 : (S.erase z₀).card = S.card - 1 := Finset.card_erase_of_mem hz₀
    omega
  have hP₀_nonneg : ∀ x : ℝ, 0 ≤ P₀.eval x := fun x ↦ by
    rw [eval_prod]; exact Finset.prod_nonneg fun z _ ↦ by simp [sq_nonneg]
  have hP₀_pos : 0 < P₀.eval z₀ := by
    rw [eval_prod]; refine Finset.prod_pos fun z hz ↦ ?_
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm)
  have hP₀_zero : ∀ z ∈ S, z ≠ z₀ → P₀.eval z = 0 := fun z hz hne ↦ by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hz⟩) (by simp)
  constructor
  · by_contra hlt
    let Q : ℝ[X] := (C a - X) * P₀
    have hQ_deg : Q.natDegree ≤ 2 * k - 1 := natDegree_mul_le.trans
      (by have : (C a - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp); omega)
    have hL : ∫ s, Q.eval s ∂(measureOfCdf μ hμ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with s hs
      simp only [Q, eval_mul, eval_sub, eval_C, eval_X]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.1) (hP₀_nonneg s)
    have hR : 0 < ∑ z ∈ S, w z * Q.eval z := by
      rw [← Finset.add_sum_erase S (fun z ↦ w z * Q.eval z) hz₀,
        Finset.sum_eq_zero fun z hz ↦ by
          simp [Q, hP₀_zero z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1], add_zero]
      simp only [Q, eval_mul, eval_sub, eval_C, eval_X]
      exact mul_pos (hw_pos z₀ hz₀) (mul_pos (sub_pos.mpr (lt_of_not_ge hlt)) hP₀_pos)
    linarith [hmom_poly Q hQ_deg]
  · by_contra hgt
    let Q : ℝ[X] := (X - C b) * P₀
    have hQ_deg : Q.natDegree ≤ 2 * k - 1 := natDegree_mul_le.trans
      (by have : (X - C b : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp); omega)
    have hL : ∫ s, Q.eval s ∂(measureOfCdf μ hμ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with s hs
      simp only [Q, eval_mul, eval_sub, eval_C, eval_X]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (hP₀_nonneg s)
    have hR : 0 < ∑ z ∈ S, w z * Q.eval z := by
      rw [← Finset.add_sum_erase S (fun z ↦ w z * Q.eval z) hz₀,
        Finset.sum_eq_zero fun z hz ↦ by
          simp [Q, hP₀_zero z (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1], add_zero]
      simp only [Q, eval_mul, eval_sub, eval_C, eval_X]
      exact mul_pos (hw_pos z₀ hz₀) (mul_pos (sub_pos.mpr (lt_of_not_ge hgt)) hP₀_pos)
    linarith [hmom_poly Q hQ_deg]

private lemma iteratedDeriv_eval_poly (q : ℝ[X]) :
    ∀ m : ℕ, ∀ x : ℝ, iteratedDeriv m (fun y : ℝ ↦ q.eval y) x = (derivative^[m] q).eval x := by
  intro m
  induction m generalizing q with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun y : ℝ ↦ q.eval y) = fun y ↦ q.derivative.eval y :=
      funext fun y ↦ (q.hasDerivAt y).deriv
    rw [hderiv, ih q.derivative x]

private lemma iterate_derivative_monic_eq_factorial {q : ℝ[X]} (hm : q.Monic) :
    ∀ x : ℝ, (derivative^[q.natDegree] q).eval x = (q.natDegree.factorial : ℝ) := by
  intro x
  set d := q.natDegree
  have hsub_deg : (q - X ^ d).natDegree < d ∨ d = 0 := by
    by_cases hd0 : d = 0
    · exact Or.inr hd0
    · left
      by_cases hzero : q - X ^ d = 0
      · rw [hzero, natDegree_zero]; exact Nat.pos_of_ne_zero hd0
      · have hlt : (q - X ^ d).degree < q.degree := Polynomial.degree_sub_lt_left
          (by rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.degree_X_pow])
          hm.ne_zero (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
        rw [Polynomial.degree_eq_natDegree hzero, Polynomial.degree_eq_natDegree hm.ne_zero] at hlt
        exact WithBot.coe_lt_coe.mp hlt
  have hlin : ∀ (n : ℕ) (p₁ p₂ : ℝ[X]),
      derivative^[n] (p₁ + p₂) = derivative^[n] p₁ + derivative^[n] p₂ := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro p₁ p₂
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        derivative_add, ih]
  rcases hsub_deg with hlt | hd0
  · have hq : q = X ^ d + (q - X ^ d) := by ring
    rw [hq, hlin, Polynomial.iterate_derivative_eq_zero hlt, add_zero,
      Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self, eval_C]
  · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm hd0
    simp [d, hd0, hq1]

private lemma exists_iteratedDeriv_eq_zero_of_zeros {a b : ℝ} :
    ∀ (m : ℕ), 1 ≤ m → ∀ {g : ℝ → ℝ},
      (∀ j < m, Differentiable ℝ (iteratedDeriv j g)) →
      ∀ (Z : Finset ℝ), Z.card = m + 1 → (∀ z ∈ Z, z ∈ Set.Icc a b) → (∀ z ∈ Z, g z = 0) →
      ∃ ξ ∈ Set.Ioo a b, iteratedDeriv m g ξ = 0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ g hdiff Z hcard hZ_Icc hZ_zero
    let emb : Fin (m + 2) ↪o ℝ := Z.orderEmbOfFin hcard
    have hemb_mem : ∀ i : Fin (m + 2), emb i ∈ Z := fun i ↦ Finset.orderEmbOfFin_mem Z hcard i
    have hgap : ∀ i : Fin (m + 1), ∃ c ∈ Set.Ioo (emb i.castSucc) (emb i.succ), deriv g c = 0 := by
      intro i
      have hlt : emb i.castSucc < emb i.succ := emb.strictMono Fin.castSucc_lt_succ
      have hcont : ContinuousOn g (Set.Icc (emb i.castSucc) (emb i.succ)) :=
        (hdiff 0 (Nat.zero_lt_succ m)).continuous.continuousOn
      have heq : g (emb i.castSucc) = g (emb i.succ) :=
        (hZ_zero _ (hemb_mem i.castSucc)).trans (hZ_zero _ (hemb_mem i.succ)).symm
      exact exists_deriv_eq_zero hlt hcont heq
    cases m with
    | zero =>
      obtain ⟨c, hc_mem, hc_zero⟩ := hgap 0
      have ha : a ≤ emb (0 : Fin 2) := (hZ_Icc _ (hemb_mem 0)).1
      have hb : emb (1 : Fin 2) ≤ b := (hZ_Icc _ (hemb_mem 1)).2
      exact ⟨c, ⟨lt_of_le_of_lt ha hc_mem.1, lt_of_lt_of_le hc_mem.2 hb⟩,
        by rw [iteratedDeriv_one]; exact hc_zero⟩
    | succ m' =>
      choose c hc_mem hc_zero using hgap
      have hc_strict : StrictMono c := fun i j hij ↦ by
        have hle : emb i.succ ≤ emb j.castSucc :=
          emb.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)
        exact lt_trans (hc_mem i).2 (lt_of_le_of_lt hle (hc_mem j).1)
      let Z' : Finset ℝ := Finset.univ.image c
      have hZ'_card : Z'.card = (m' + 1) + 1 := by
        rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
      have hZ'_Icc : ∀ z ∈ Z', z ∈ Set.Icc a b := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        exact ⟨(hZ_Icc _ (hemb_mem i.castSucc)).1.trans (hc_mem i).1.le,
          (hc_mem i).2.le.trans (hZ_Icc _ (hemb_mem i.succ)).2⟩
      have hZ'_zero : ∀ z ∈ Z', deriv g z = 0 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        exact hc_zero i
      have hdiff' : ∀ j < m' + 1, Differentiable ℝ (iteratedDeriv j (deriv g)) := fun j hj ↦ by
        rw [← iteratedDeriv_succ']; exact hdiff (j + 1) (by omega)
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        ih (Nat.succ_pos m') hdiff' Z' hZ'_card hZ'_Icc hZ'_zero
      exact ⟨ξ, hξ_mem, by rw [iteratedDeriv_succ']; exact hξ_zero⟩

private lemma exists_hermite_interpolant (S : Finset ℝ) (f : ℝ → ℝ) :
    ∃ H : ℝ[X], H.natDegree ≤ 2 * S.card - 1 ∧
      (∀ z ∈ S, H.eval z = f z) ∧ (∀ z ∈ S, H.derivative.eval z = deriv f z) := by
  classical
  let L : ℝ → ℝ[X] := fun z ↦ Lagrange.basis S id z
  let A : ℝ → ℝ[X] := fun z ↦ (1 - C (2 * (L z).derivative.eval z) * (X - C z)) * L z ^ 2
  let B : ℝ → ℝ[X] := fun z ↦ (X - C z) * L z ^ 2
  let H : ℝ[X] := ∑ z ∈ S, (C (f z) * A z + C (deriv f z) * B z)
  have hL_deg : ∀ z ∈ S, (L z).natDegree ≤ S.card - 1 := fun z hz ↦
    (Lagrange.natDegree_basis (Set.injOn_id _) hz).le
  have hL_self : ∀ z ∈ S, (L z).eval z = 1 := fun z hz ↦
    Lagrange.eval_basis_self (Set.injOn_id _) hz
  have hL_ne : ∀ z ∈ S, ∀ y ∈ S, y ≠ z → (L z).eval y = 0 := fun z _ y hy hyz ↦
    Lagrange.eval_basis_of_ne (v := id) hyz.symm hy
  have hH_deg : H.natDegree ≤ 2 * S.card - 1 := by
    refine (natDegree_sum_le S _).trans (Finset.sup_le fun z hz ↦ ?_)
    have hLz : (L z).natDegree ≤ S.card - 1 := hL_deg z hz
    have hL2 : (L z ^ 2).natDegree ≤ 2 * (S.card - 1) :=
      natDegree_pow_le.trans (by omega)
    have hXsub : (X - C z : ℝ[X]).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans (by simp)
    have hA_deg : (A z).natDegree ≤ 2 * S.card - 1 := by
      have h1 : (1 - C (2 * (L z).derivative.eval z) * (X - C z) : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans hXsub))
      exact natDegree_mul_le.trans (by
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hz⟩
        omega)
    have hB_deg : (B z).natDegree ≤ 2 * S.card - 1 :=
      natDegree_mul_le.trans (by
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hz⟩
        omega)
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hA_deg)
      ((natDegree_C_mul_le _ _).trans hB_deg))
  have hH_eval : ∀ y ∈ S, H.eval y = f y := by
    intro y hy
    change Polynomial.evalRingHom y H = f y
    rw [show H = ∑ z ∈ S, (C (f z) * A z + C (deriv f z) * B z) from rfl, map_sum,
      Finset.sum_eq_single y]
    · simp [A, B, hL_self y hy]
    · intro z hz hzy
      simp [A, B, hL_ne z hz y hy hzy.symm]
    · intro hnot; exact absurd hy hnot
  have hH_deriv : ∀ y ∈ S, H.derivative.eval y = deriv f y := by
    intro y hy
    have hder : H.derivative = ∑ z ∈ S, (C (f z) * (A z).derivative +
        C (deriv f z) * (B z).derivative) := by
      simp only [H, derivative_sum, derivative_add, derivative_C_mul]
    change Polynomial.evalRingHom y H.derivative = deriv f y
    rw [hder, map_sum, Finset.sum_eq_single y]
    · have hAd : (A y).derivative.eval y = 0 := by
        simp only [A, derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_C,
          derivative_pow, eval_add, eval_mul, eval_sub, eval_zero, eval_one, eval_C,
          eval_X, eval_pow, hL_self y hy]
        ring
      have hBd : (B y).derivative.eval y = 1 := by
        simp only [B, derivative_mul, derivative_X_sub_C, derivative_pow, eval_add, eval_mul,
          eval_sub, eval_X, eval_C, eval_pow, eval_one, hL_self y hy]
        ring
      simp [hAd, hBd]
    · intro z hz hzy
      have hL0 : (L z).eval y = 0 := hL_ne z hz y hy hzy.symm
      have hAd : (A z).derivative.eval y = 0 := by
        simp only [A, derivative_mul, derivative_sub, derivative_one, derivative_pow, eval_add,
          eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow, hL0]
        ring
      have hBd : (B z).derivative.eval y = 0 := by
        simp only [B, derivative_mul, derivative_X_sub_C, derivative_pow, eval_add, eval_mul,
          eval_sub, eval_X, eval_C, eval_pow, eval_one, hL0]
        ring
      simp [hAd, hBd]
    · intro hnot; exact absurd hy hnot
  exact ⟨H, hH_deg, hH_eval, hH_deriv⟩

private lemma integral_eq_of_ae_mem_finset {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {S : Finset ℝ} {w : ℝ → ℝ}
    (hae : ∀ᵐ s ∂(measureOfCdf μ hμ), s ∈ (S : Set ℝ))
    (hν_int : ∀ f : ℝ → ℝ, ∫ s, f s ∂(measureOfCdf ν hν) = ∑ z ∈ S, w z * f z)
    (hmom : ∀ P : ℝ[X], P.natDegree < S.card →
      ∫ s, P.eval s ∂(measureOfCdf μ hμ) = ∑ z ∈ S, w z * P.eval z)
    (f : ℝ → ℝ) :
    ∫ s, f s ∂(measureOfCdf μ hμ) = ∫ s, f s ∂(measureOfCdf ν hν) := by
  classical
  let P : ℝ[X] := Lagrange.interpolate S id f
  have hP_eval : ∀ z ∈ S, P.eval z = f z := fun z hz ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hz
  have hP_deg : P.natDegree < S.card ∨ S = ∅ := by
    by_cases hSe : S = ∅
    · exact Or.inr hSe
    · left
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
      have hle : P.natDegree ≤ S.card - 1 := by
        have hlt : P.degree < S.card := Lagrange.degree_interpolate_lt f (Set.injOn_id _)
        by_cases hP0 : P = 0
        · simp [hP0]
        · rw [Polynomial.degree_eq_natDegree hP0] at hlt
          have hlt' : P.natDegree < S.card := WithBot.coe_lt_coe.mp hlt
          omega
      omega
  rcases hP_deg with hdeg | rfl
  · have hae_eq : (fun s ↦ f s) =ᵐ[measureOfCdf μ hμ] fun s ↦ P.eval s := by
      filter_upwards [hae] with s hs
      exact (hP_eval s hs).symm
    rw [integral_congr_ae hae_eq, hmom P hdeg, hν_int]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [hP_eval z hz]
  · exfalso
    have : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
    have h0 : measureOfCdf μ hμ Set.univ = 0 := by
      rw [← Set.compl_empty]
      simpa using ae_iff.mp hae
    exact one_ne_zero (measure_univ.symm.trans h0)

/-- Smooth Gaussian quadrature error formula: if `μ` is a CDF constant off `[a, b]`, `ν` is its
`k`-point Gaussian quadrature rule (`1 ≤ k`), `p` is a `k`-th monic orthogonal polynomial of `μ`,
and `f : ℝ → ℝ` is `2k`-times differentiable, then there exists `ξ ∈ [a, b]` such that
`∫ f dμ - ∫ f dν = (f^{(2k)}(ξ) / (2k)!) * ∫ p(s)^2 dμ(s)`. -/
theorem gaussQuad_smooth_error {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} (hk : 1 ≤ k)
    (hgq : IsGaussQuadRule μ k ν) {p : ℝ[X]} (hp : IsMonicOrthogonalPoly μ k p)
    {f : ℝ → ℝ} (hf : ∀ m < 2 * k, Differentiable ℝ (iteratedDeriv m f)) :
    ∃ ξ ∈ Set.Icc a b,
      (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) =
        (iteratedDeriv (2 * k) f ξ / ((2 * k).factorial : ℝ)) *
          ∫ s, (p.eval s) ^ 2 ∂(measureOfCdf μ hμ) := by
  classical
  have hab : a ≤ b := le_of_constantOffIcc hμ_supp
  have hf_cont : Continuous f := (hf 0 (by omega)).continuous
  rcases (isGaussQuadRule_def μ k ν).mp hgq with ⟨θ, d, hgqw⟩
  rcases (isGaussQuadRuleWith_def μ k θ d ν).mp hgqw with ⟨_, _, hd, hν_eq, hmom⟩
  rcases (isMonicOrthogonalPoly_iff hμ k p).mp hp with ⟨hp_mon, hp_deg, hp_orth⟩
  have hν_fun : ν = stepCdf θ d := funext hν_eq
  have hsum : ∑ j, d j = 1 := tendsto_nhds_unique
    ((tendsto_stepCdf_atTop_sum θ d).congr fun x ↦ (hν_eq x).symm) hν.tendsto_atTop
  have hν_step : IsCdf (stepCdf θ d) := hν_fun ▸ hν
  obtain ⟨hcard, hw_pos, hw_sum, hν_int_step⟩ := stepCdf_support_representation θ hd hsum hν_step
  set S : Finset ℝ := (Finset.univ.filter fun j : Fin k ↦ d j ≠ 0).image θ
  set w : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ θ j = z), d j
  have hS_Icc : ∀ z ∈ S, z ∈ Set.Icc a b :=
    support_subset_Icc_of_isGaussQuadRuleWith hμ hν hμ_supp hgqw
  have hν_int : ∀ φ : ℝ → ℝ, ∫ s, φ s ∂(measureOfCdf ν hν) = ∑ z ∈ S, w z * φ z := fun φ ↦ by
    have hcongr : measureOfCdf ν hν = measureOfCdf (stepCdf θ d) hν_step := by subst hν_fun; rfl
    rw [hcongr, hν_int_step]
  have hmom_poly : ∀ P : ℝ[X], P.natDegree ≤ 2 * k - 1 →
      ∫ s, P.eval s ∂(measureOfCdf μ hμ) = ∑ z ∈ S, w z * P.eval z := fun P hP ↦ by
    have hmem : P ∈ Polynomial.degreeLE ℝ (2 * k - 1 : ℕ) :=
      Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hP)
    rw [((momentsEqualUpTo_iff hμ hν (2 * k - 1)).mp hmom P hmem).2.2, hν_int]
  by_cases hlt : S.card < k
  · let P : ℝ[X] := ∏ z ∈ S, (X - C z : ℝ[X]) ^ 2
    have hP_deg : P.natDegree ≤ 2 * k - 1 := by
      have h1 : P.natDegree ≤ ∑ z ∈ S, ((X - C z : ℝ[X]) ^ 2).natDegree :=
        natDegree_prod_le S fun z ↦ (X - C z : ℝ[X]) ^ 2
      have h2 : ∑ z ∈ S, ((X - C z : ℝ[X]) ^ 2).natDegree ≤ S.card * 2 :=
        (Finset.sum_le_card_nsmul _ _ 2 fun _ _ ↦ natDegree_pow_le.trans (by simp)).trans_eq
          (smul_eq_mul _ _)
      exact h1.trans (h2.trans (by omega))
    have hP_nonneg : ∀ x : ℝ, 0 ≤ P.eval x := fun x ↦ by
      rw [eval_prod]; exact Finset.prod_nonneg fun z _ ↦ by simp [sq_nonneg]
    have hP_int0 : ∫ s, P.eval s ∂(measureOfCdf μ hμ) = 0 := by
      rw [hmom_poly P hP_deg]
      exact Finset.sum_eq_zero fun z hz ↦ by
        have hPz : P.eval z = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero hz (by simp)
        rw [hPz, mul_zero]
    have hP_ae0 : ∀ᵐ s ∂(measureOfCdf μ hμ), P.eval s = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun s ↦ hP_nonneg s)
        (integrable_of_continuous_of_constantOffIcc hμ hμ_supp P.continuous)).mp hP_int0
    have hae_S : ∀ᵐ s ∂(measureOfCdf μ hμ), s ∈ (S : Set ℝ) := by
      filter_upwards [hP_ae0] with s hs
      rw [eval_prod, Finset.prod_eq_zero_iff] at hs
      rcases hs with ⟨z, hz, hzs⟩
      simp only [eval_pow, eval_sub, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, pow_eq_zero_iff, sub_eq_zero] at hzs
      exact hzs ▸ hz
    have hLHS0 : (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) = 0 := by
      rw [integral_eq_of_ae_mem_finset hμ hν hae_S hν_int
        (fun Q hQ ↦ hmom_poly Q (by omega)) f, sub_self]
    have hRHS0 : ∫ s, (p.eval s) ^ 2 ∂(measureOfCdf μ hμ) = 0 := by
      let r : ℝ[X] := Lagrange.interpolate S id (fun z ↦ p.eval z)
      have hr_mem : r ∈ Polynomial.degreeLT ℝ k := by
        rw [Polynomial.mem_degreeLT]
        exact (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)).trans
          (WithBot.coe_lt_coe.mpr hlt)
      have hae_sq : (fun s ↦ (p.eval s) ^ 2) =ᵐ[measureOfCdf μ hμ] fun s ↦ r.eval s * p.eval s := by
        filter_upwards [hae_S] with s hs
        have hsr : r.eval s = p.eval s :=
          Lagrange.eval_interpolate_at_node (fun z ↦ p.eval z) (Set.injOn_id _) hs
        rw [hsr, sq]
      rw [integral_congr_ae hae_sq, (hp_orth r hr_mem).2]
    exact ⟨a, Set.left_mem_Icc.mpr hab, by rw [hLHS0, hRHS0, mul_zero]⟩
  · have hScard : S.card = k := le_antisymm hcard (not_lt.mp hlt)
    have hp_roots : ∀ z ∈ S, p.eval z = 0 := by
      intro z hz
      let Lz : ℝ[X] := Lagrange.basis S id z
      have hLz_lt : Lz ∈ Polynomial.degreeLT ℝ k := by
        rw [Polynomial.mem_degreeLT, Lagrange.degree_basis (Set.injOn_id _) hz, hScard]
        exact Nat.cast_lt.mpr (by omega)
      have hLzp_deg : (Lz * p).natDegree ≤ 2 * k - 1 := by
        have h1 : Lz.natDegree = k - 1 := by
          rw [Lagrange.natDegree_basis (Set.injOn_id _) hz, hScard]
        exact natDegree_mul_le.trans (by omega)
      have h0 := (hp_orth Lz hLz_lt).2
      have heq := hmom_poly (Lz * p) hLzp_deg
      simp only [eval_mul] at heq
      rw [h0] at heq
      have hsingle : ∑ y ∈ S, w y * (Lz.eval y * p.eval y) = w z * p.eval z := by
        rw [Finset.sum_eq_single z]
        · have h1 : Lz.eval z = 1 := Lagrange.eval_basis_self (Set.injOn_id _) hz
          rw [h1, one_mul]
        · intro y hy hyz
          have h0' : Lz.eval y = 0 := Lagrange.eval_basis_of_ne (v := id) hyz.symm hy
          rw [h0', zero_mul, mul_zero]
        · intro hnot; exact absurd hz hnot
      rw [hsingle] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left (hw_pos z hz).ne'
    let q : ℝ[X] := ∏ z ∈ S, (X - C z : ℝ[X])
    have hq_mon : q.Monic := monic_prod_of_monic S _ fun z _ ↦ monic_X_sub_C z
    have hq_deg : q.natDegree = k := by
      rw [natDegree_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z]; simp [hScard]
    have hp_eq_q : p = q := by
      have hdvd : q ∣ p := Finset.prod_dvd_of_coprime
        (fun x _ y _ hxy ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy)
        (fun z hz ↦ Polynomial.dvd_iff_isRoot.mpr (hp_roots z hz))
      rcases hdvd with ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h ↦ hp_mon.ne_zero (by rw [hr, h, mul_zero])
      have hr_deg : r.natDegree = 0 := by
        have hdeg := congrArg Polynomial.natDegree hr
        rw [hp_deg, natDegree_mul hq_mon.ne_zero hr0, hq_deg] at hdeg
        omega
      have hrC := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
      have hlc := congrArg Polynomial.leadingCoeff hr
      rw [hp_mon.leadingCoeff, leadingCoeff_mul, hq_mon.leadingCoeff, one_mul, hrC,
        leadingCoeff_C] at hlc
      rw [hr, hrC, ← hlc, map_one, mul_one]
    have hp_sq_zero_iff : ∀ s : ℝ, (p.eval s) ^ 2 = 0 ↔ s ∈ S := fun s ↦ by
      rw [hp_eq_q, sq_eq_zero_iff, eval_prod, Finset.prod_eq_zero_iff]
      simp [sub_eq_zero]
    set Ip : ℝ := ∫ s, (p.eval s) ^ 2 ∂(measureOfCdf μ hμ)
    have hIp_nonneg : 0 ≤ Ip := integral_nonneg fun s ↦ sq_nonneg _
    rcases eq_or_lt_of_le hIp_nonneg with hIp0 | hIp_pos
    · have hae_p0 : ∀ᵐ s ∂(measureOfCdf μ hμ), (p.eval s) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun s ↦ sq_nonneg _)
          (integrable_of_continuous_of_constantOffIcc hμ hμ_supp
            (p.continuous.pow 2))).mp hIp0.symm
      have hae_S : ∀ᵐ s ∂(measureOfCdf μ hμ), s ∈ (S : Set ℝ) := by
        filter_upwards [hae_p0] with s hs; exact (hp_sq_zero_iff s).mp hs
      have hLHS0 : (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) = 0 := by
        rw [integral_eq_of_ae_mem_finset hμ hν hae_S hν_int
          (fun Q hQ ↦ hmom_poly Q (by omega)) f, sub_self]
      exact ⟨a, Set.left_mem_Icc.mpr hab, by rw [hLHS0, ← hIp0, mul_zero]⟩
    · obtain ⟨H, hH_deg, hH_eval, hH_deriv⟩ := exists_hermite_interpolant S f
      have hH_deg' : H.natDegree ≤ 2 * k - 1 := hScard ▸ hH_deg
      have hE_eq : (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) =
          ∫ s, (f s - H.eval s) ∂(measureOfCdf μ hμ) := by
        have hH_int : ∫ s, H.eval s ∂(measureOfCdf μ hμ) = ∫ s, f s ∂(measureOfCdf ν hν) := by
          rw [hmom_poly H hH_deg', hν_int]
          exact Finset.sum_congr rfl fun z hz ↦ by rw [hH_eval z hz]
        rw [← hH_int, integral_sub
          (integrable_of_continuous_of_constantOffIcc hμ hμ_supp hf_cont)
          (integrable_of_continuous_of_constantOffIcc hμ hμ_supp H.continuous)]
      have hrolle_pt : ∀ x₀ ∈ Set.Icc a b, x₀ ∉ S →
          ∃ ξ ∈ Set.Ioo a b,
            iteratedDeriv (2 * k) f ξ / ((2 * k).factorial : ℝ) =
              (f x₀ - H.eval x₀) / (p.eval x₀) ^ 2 := by
        intro x₀ hx₀_Icc hx₀_notS
        set c₀ : ℝ := (f x₀ - H.eval x₀) / (p.eval x₀) ^ 2
        let φ : ℝ → ℝ := fun s ↦ f s - H.eval s - c₀ * (p.eval s) ^ 2
        have hp_x₀_ne : (p.eval x₀) ^ 2 ≠ 0 := fun h ↦ hx₀_notS ((hp_sq_zero_iff x₀).mp h)
        have hφ_zero : ∀ z ∈ insert x₀ S, φ z = 0 := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzS
          · simp only [φ, c₀, div_mul_cancel₀ _ hp_x₀_ne, sub_self]
          · have hpz : p.eval z = 0 := hp_roots z hzS
            simp [φ, hH_eval z hzS, hpz]
        have hφ_deriv : ∀ z ∈ S, deriv φ z = 0 := by
          intro z hz
          have h1 : HasDerivAt (fun s ↦ f s - H.eval s) (deriv f z - H.derivative.eval z) z :=
            (hf 0 (by omega) z).hasDerivAt.sub (H.hasDerivAt z)
          have h2 : HasDerivAt (fun s ↦ c₀ * (p.eval s) ^ 2)
              (c₀ * (2 * p.eval z * p.derivative.eval z)) z := by
            have hsq : HasDerivAt (fun s ↦ p.eval s * p.eval s)
                (p.derivative.eval z * p.eval z + p.eval z * p.derivative.eval z) z :=
              (p.hasDerivAt z).mul (p.hasDerivAt z)
            have hsq' : HasDerivAt (fun s ↦ (p.eval s) ^ 2)
                (2 * p.eval z * p.derivative.eval z) z := by
              convert hsq using 1
              · ext s; exact sq (p.eval s)
              · ring
            exact hsq'.const_mul c₀
          have h3 : HasDerivAt φ
              ((deriv f z - H.derivative.eval z) - c₀ * (2 * p.eval z * p.derivative.eval z)) z :=
            h1.sub h2
          rw [h3.deriv, hH_deriv z hz, hp_roots z hz]
          ring
        have hS'_card : (insert x₀ S).card = k + 1 := by
          rw [Finset.card_insert_of_notMem hx₀_notS, hScard]
        let emb : Fin (k + 1) ↪o ℝ := (insert x₀ S).orderEmbOfFin hS'_card
        have hemb_mem : ∀ i : Fin (k + 1), emb i ∈ insert x₀ S := fun i ↦
          Finset.orderEmbOfFin_mem (insert x₀ S) hS'_card i
        have hgap : ∀ i : Fin k, ∃ v ∈ Set.Ioo (emb i.castSucc) (emb i.succ), deriv φ v = 0 := by
          intro i
          have hlt' : emb i.castSucc < emb i.succ := emb.strictMono Fin.castSucc_lt_succ
          have hcont : ContinuousOn φ (Set.Icc (emb i.castSucc) (emb i.succ)) :=
            ((hf_cont.sub H.continuous).sub
              (continuous_const.mul (p.continuous.pow 2))).continuousOn
          have heq : φ (emb i.castSucc) = φ (emb i.succ) :=
            (hφ_zero _ (hemb_mem i.castSucc)).trans (hφ_zero _ (hemb_mem i.succ)).symm
          exact exists_deriv_eq_zero hlt' hcont heq
        choose v hv_mem hv_zero using hgap
        have hv_strict : StrictMono v := fun i j hij ↦ by
          have hle : emb i.succ ≤ emb j.castSucc :=
            emb.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij)
          exact lt_trans (hv_mem i).2 (lt_of_le_of_lt hle (hv_mem j).1)
        have hv_notS : ∀ i : Fin k, v i ∉ S := by
          intro i hviS
          have hviS' : v i ∈ insert x₀ S := Finset.mem_insert_of_mem hviS
          have hrange : v i ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]; exact hviS'
          rcases hrange with ⟨j, hj⟩
          rcases le_or_gt j i.castSucc with hle | hgt
          · exact not_lt_of_ge (emb.monotone hle) (hj.symm ▸ (hv_mem i).1)
          · have hge : i.succ ≤ j := Nat.succ_le_of_lt hgt
            exact not_lt_of_ge (emb.monotone hge) (hj.symm ▸ (hv_mem i).2)
        let Z₁ : Finset ℝ := (Finset.univ.image v) ∪ S
        have hdisj : Disjoint (Finset.univ.image v) S :=
          Finset.disjoint_left.mpr fun z hz ↦ by
            rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact hv_notS i
        have hZ₁_card : Z₁.card = (2 * k - 1) + 1 := by
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ hv_strict.injective, Finset.card_fin, hScard]
          omega
        have hZ₁_Icc : ∀ z ∈ Z₁, z ∈ Set.Icc a b := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · rcases Finset.mem_image.mp hz1 with ⟨i, _, rfl⟩
            have hmem_Icc : ∀ u ∈ insert x₀ S, u ∈ Set.Icc a b := fun u hu ↦
              (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hx₀_Icc) (hS_Icc u)
            exact ⟨(hmem_Icc _ (hemb_mem i.castSucc)).1.trans (hv_mem i).1.le,
              (hv_mem i).2.le.trans (hmem_Icc _ (hemb_mem i.succ)).2⟩
          · exact hS_Icc z hz2
        have hZ₁_zero : ∀ z ∈ Z₁, deriv φ z = 0 := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · rcases Finset.mem_image.mp hz1 with ⟨i, _, rfl⟩; exact hv_zero i
          · exact hφ_deriv z hz2
        have hφ_iter : ∀ j ≤ 2 * k, ∀ s : ℝ,
            iteratedDeriv j φ s = iteratedDeriv j f s -
              iteratedDeriv j (fun y ↦ H.eval y) s -
              c₀ * iteratedDeriv j (fun y ↦ (p ^ 2).eval y) s := by
          intro j
          induction j with
          | zero => intro _ s; simp [φ]
          | succ j ih =>
            intro hj s
            have hf_d : Differentiable ℝ (iteratedDeriv j f) := hf j (by omega)
            have hH_d : Differentiable ℝ (iteratedDeriv j (fun y ↦ H.eval y)) := by
              have hfun : iteratedDeriv j (fun y ↦ H.eval y) =
                  fun y ↦ (derivative^[j] H).eval y := funext (iteratedDeriv_eval_poly H j)
              rw [hfun]; exact (derivative^[j] H).differentiable
            have hp_d : Differentiable ℝ (iteratedDeriv j (fun y ↦ (p ^ 2).eval y)) := by
              have hfun : iteratedDeriv j (fun y ↦ (p ^ 2).eval y) =
                  fun y ↦ (derivative^[j] (p ^ 2)).eval y :=
                funext (iteratedDeriv_eval_poly (p ^ 2) j)
              rw [hfun]; exact (derivative^[j] (p ^ 2)).differentiable
            have hfun : iteratedDeriv j φ = fun y ↦ iteratedDeriv j f y -
                iteratedDeriv j (fun y ↦ H.eval y) y -
                c₀ * iteratedDeriv j (fun y ↦ (p ^ 2).eval y) y :=
              funext (ih (by omega))
            rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
              hfun]
            exact (((hf_d s).hasDerivAt.sub (hH_d s).hasDerivAt).sub
              ((hp_d s).hasDerivAt.const_mul c₀)).deriv
        have hdiff_dφ : ∀ j < 2 * k - 1, Differentiable ℝ (iteratedDeriv j (deriv φ)) := by
          intro j hj
          rw [← iteratedDeriv_succ']
          have hfun : iteratedDeriv (j + 1) φ = fun s ↦ iteratedDeriv (j + 1) f s -
              (derivative^[j + 1] H).eval s - c₀ * (derivative^[j + 1] (p ^ 2)).eval s := by
            ext s
            rw [hφ_iter (j + 1) (by omega) s, iteratedDeriv_eval_poly, iteratedDeriv_eval_poly]
          rw [hfun]
          exact ((hf (j + 1) (by omega)).sub (derivative^[j + 1] H).differentiable).sub
            ((derivative^[j + 1] (p ^ 2)).differentiable.const_mul c₀)
        obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_zeros (2 * k - 1)
          (by omega) hdiff_dφ Z₁ hZ₁_card hZ₁_Icc hZ₁_zero
        rw [← iteratedDeriv_succ', show (2 * k - 1) + 1 = 2 * k by omega,
          hφ_iter (2 * k) le_rfl ξ, iteratedDeriv_eval_poly, iteratedDeriv_eval_poly,
          Polynomial.iterate_derivative_eq_zero (by omega : H.natDegree < 2 * k), eval_zero,
          sub_zero] at hξ_zero
        have hp2_mon : (p ^ 2).Monic := hp_mon.pow 2
        have hp2_deg : (p ^ 2).natDegree = 2 * k := by
          rw [hp_mon.natDegree_pow, hp_deg]
        have hp2_val : (derivative^[2 * k] (p ^ 2)).eval ξ = ((2 * k).factorial : ℝ) := by
          simpa only [hp2_deg] using iterate_derivative_monic_eq_factorial hp2_mon ξ
        rw [hp2_val] at hξ_zero
        have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        refine ⟨ξ, hξ_mem, ?_⟩
        rw [div_eq_iff hfac_pos.ne']
        linarith
      set c : ℝ := (∫ s, (f s - H.eval s) ∂(measureOfCdf μ hμ)) / Ip
      let ψ : ℝ → ℝ := fun s ↦ f s - H.eval s - c * (p.eval s) ^ 2
      have hψ_cont : Continuous ψ :=
        (hf_cont.sub H.continuous).sub (continuous_const.mul (p.continuous.pow 2))
      have hψ_int0 : ∫ s, ψ s ∂(measureOfCdf μ hμ) = 0 := by
        dsimp only [ψ]
        have hsub_int : ∫ s, ((f s - H.eval s) - c * (p.eval s) ^ 2) ∂(measureOfCdf μ hμ) =
            (∫ s, (f s - H.eval s) ∂(measureOfCdf μ hμ)) -
              ∫ s, (c * (p.eval s) ^ 2) ∂(measureOfCdf μ hμ) :=
          integral_sub
            (integrable_of_continuous_of_constantOffIcc hμ hμ_supp (hf_cont.sub H.continuous))
            (integrable_of_continuous_of_constantOffIcc hμ hμ_supp
              (continuous_const.mul (p.continuous.pow 2)))
        rw [hsub_int, integral_const_mul]
        change (∫ s, (f s - H.eval s) ∂(measureOfCdf μ hμ)) - c * Ip = 0
        rw [show c * Ip = ∫ s, (f s - H.eval s) ∂(measureOfCdf μ hμ) from
          div_mul_cancel₀ _ hIp_pos.ne', sub_self]
      have hψ_S : ∀ z ∈ S, ψ z = 0 := fun z hz ↦ by
        simp [ψ, hH_eval z hz, hp_roots z hz]
      have hex_nonneg : ∃ x₁ ∈ Set.Icc a b, x₁ ∉ S ∧ 0 ≤ ψ x₁ := by
        by_contra h
        push Not at h
        have hle0 : ∀ s ∈ Set.Icc a b, 0 ≤ -ψ s := fun s hs ↦ by
          by_cases hsS : s ∈ S
          · rw [hψ_S s hsS, neg_zero]
          · linarith [h s hs hsS]
        have hneg_int0 : ∫ s, (-ψ s) ∂(measureOfCdf μ hμ) = 0 := by
          rw [integral_neg, hψ_int0, neg_zero]
        have hae0 : ∀ᵐ s ∂(measureOfCdf μ hμ), -ψ s = 0 := by
          have hae_nonneg : 0 ≤ᵐ[measureOfCdf μ hμ] fun s ↦ -ψ s := by
            filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with s hs; exact hle0 s hs
          exact (integral_eq_zero_iff_of_nonneg_ae hae_nonneg
            (integrable_of_continuous_of_constantOffIcc hμ hμ_supp hψ_cont.neg)).mp hneg_int0
        have hae_S : ∀ᵐ s ∂(measureOfCdf μ hμ), s ∈ (S : Set ℝ) := by
          filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp, hae0] with s hs hs0
          by_contra hsS
          linarith [h s hs hsS]
        have hIp_zero : Ip = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae_S] with s hs; exact (hp_sq_zero_iff s).mpr hs
        linarith
      have hex_nonpos : ∃ x₂ ∈ Set.Icc a b, x₂ ∉ S ∧ ψ x₂ ≤ 0 := by
        by_contra h
        push Not at h
        have hge0 : ∀ s ∈ Set.Icc a b, 0 ≤ ψ s := fun s hs ↦ by
          by_cases hsS : s ∈ S
          · rw [hψ_S s hsS]
          · exact (h s hs hsS).le
        have hae0 : ∀ᵐ s ∂(measureOfCdf μ hμ), ψ s = 0 := by
          have hae_nonneg : 0 ≤ᵐ[measureOfCdf μ hμ] ψ := by
            filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with s hs; exact hge0 s hs
          exact (integral_eq_zero_iff_of_nonneg_ae hae_nonneg
            (integrable_of_continuous_of_constantOffIcc hμ hμ_supp hψ_cont)).mp hψ_int0
        have hae_S : ∀ᵐ s ∂(measureOfCdf μ hμ), s ∈ (S : Set ℝ) := by
          filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp, hae0] with s hs hs0
          by_contra hsS
          linarith [h s hs hsS]
        have hIp_zero : Ip = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae_S] with s hs; exact (hp_sq_zero_iff s).mpr hs
        linarith
      rcases hex_nonneg with ⟨x₁, hx₁_Icc, hx₁_notS, hψ₁⟩
      rcases hex_nonpos with ⟨x₂, hx₂_Icc, hx₂_notS, hψ₂⟩
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := hrolle_pt x₁ hx₁_Icc hx₁_notS
      obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := hrolle_pt x₂ hx₂_Icc hx₂_notS
      have hp₁_pos : 0 < (p.eval x₁) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (fun h ↦ hx₁_notS ((hp_sq_zero_iff x₁).mp h.symm))
      have hp₂_pos : 0 < (p.eval x₂) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (fun h ↦ hx₂_notS ((hp_sq_zero_iff x₂).mp h.symm))
      have hc_le₁ : c ≤ iteratedDeriv (2 * k) f ξ₁ / ((2 * k).factorial : ℝ) := by
        rw [hξ₁_eq, le_div_iff₀ hp₁_pos]; simp only [ψ] at hψ₁; linarith
      have hc_ge₂ : iteratedDeriv (2 * k) f ξ₂ / ((2 * k).factorial : ℝ) ≤ c := by
        rw [hξ₂_eq, div_le_iff₀ hp₂_pos]; simp only [ψ] at hψ₂; linarith
      have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hord : Set.OrdConnected (deriv (iteratedDeriv (2 * k - 1) f) '' Set.Icc a b) :=
        Set.ordConnected_Icc.image_deriv fun x _ ↦ hf (2 * k - 1) (by omega) x
      have hiter_eq : ∀ x : ℝ, deriv (iteratedDeriv (2 * k - 1) f) x =
          iteratedDeriv (2 * k) f x := fun x ↦ by
        rw [← iteratedDeriv_succ, show (2 * k - 1) + 1 = 2 * k by omega]
      have hmem₁ : iteratedDeriv (2 * k) f ξ₁ ∈
          deriv (iteratedDeriv (2 * k - 1) f) '' Set.Icc a b :=
        ⟨ξ₁, Set.Ioo_subset_Icc_self hξ₁_mem, hiter_eq ξ₁⟩
      have hmem₂ : iteratedDeriv (2 * k) f ξ₂ ∈
          deriv (iteratedDeriv (2 * k - 1) f) '' Set.Icc a b :=
        ⟨ξ₂, Set.Ioo_subset_Icc_self hξ₂_mem, hiter_eq ξ₂⟩
      have htarget_mem : c * ((2 * k).factorial : ℝ) ∈
          Set.Icc (iteratedDeriv (2 * k) f ξ₂) (iteratedDeriv (2 * k) f ξ₁) :=
        ⟨by rw [div_le_iff₀ hfac_pos] at hc_ge₂; exact hc_ge₂,
         by rw [le_div_iff₀ hfac_pos] at hc_le₁; exact hc_le₁⟩
      rcases hord.out hmem₂ hmem₁ htarget_mem with ⟨ξ, hξ_Icc, hξ_eq⟩
      refine ⟨ξ, hξ_Icc, ?_⟩
      rw [hE_eq, ← hiter_eq ξ, hξ_eq, mul_div_cancel_right₀ _ hfac_pos.ne']
      simp only [c, Ip]
      exact (div_mul_cancel₀ _ hIp_pos.ne').symm

/-- Smooth Gaussian quadrature error corollary for $C^{2k}$ functions. -/
theorem gaussQuad_smooth_error_of_contDiff {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} (hk : 1 ≤ k)
    (hgq : IsGaussQuadRule μ k ν) {p : ℝ[X]} (hp : IsMonicOrthogonalPoly μ k p)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * k : ℕ) f) :
    ∃ ξ ∈ Set.Icc a b,
      (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) =
        (iteratedDeriv (2 * k) f ξ / ((2 * k).factorial : ℝ)) *
          ∫ s, (p.eval s) ^ 2 ∂(measureOfCdf μ hμ) :=
  gaussQuad_smooth_error hμ hν hμ_supp hk hgq hp fun m hm ↦
    hf.differentiable_iteratedDeriv m (by exact_mod_cast hm)

/-- Counterexample to the literal product typo `\int \prod_{i=1}^k p_k(s)^2 d\mu(s)` in the source
appendix smooth Gaussian quadrature error formula: at `k = 2` with the uniform 3-point distribution
on `{-1, 0, 1}` and `f(s) = s^4`, the true error is `2/9` while the literal product formula gives
`2/27`. -/
theorem not_gaussQuad_smooth_error_prod_typo :
    ∃ (μ ν : ℝ → ℝ) (hμ : IsCdf μ) (hν : IsCdf ν) (p : ℝ[X]) (f : ℝ → ℝ),
      ConstantOffIcc μ (-1) 1 ∧ IsGaussQuadRule μ 2 ν ∧ IsMonicOrthogonalPoly μ 2 p ∧
      ContDiff ℝ (2 * 2 : ℕ) f ∧
      ∀ ξ ∈ Set.Icc (-1 : ℝ) 1,
        (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) ≠
          (iteratedDeriv (2 * 2) f ξ / ((2 * 2).factorial : ℝ)) *
            ∫ s, (∏ _i : Fin 2, (p.eval s) ^ 2) ∂(measureOfCdf μ hμ) := by
  let θμ : Fin 3 → ℝ := ![-1, 0, 1]
  let dμ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  let μ : ℝ → ℝ := stepCdf θμ dμ
  have hdμ : ∀ i, 0 ≤ dμ i := fun i ↦ by fin_cases i <;> norm_num [dμ]
  have hsumμ : ∑ i : Fin 3, dμ i = 1 := by simp [Fin.sum_univ_three, dμ]; norm_num
  have hμ : IsCdf μ := isCdf_stepCdf θμ hdμ hsumμ
  have hμ_supp : ConstantOffIcc μ (-1) 1 := (constantOffIcc_def μ (-1) 1).mpr <| by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [μ, stepCdf_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, θμ, dμ]
      have h1 : ¬ (-1 : ℝ) ≤ x := by linarith
      have h2 : ¬ (0 : ℝ) ≤ x := by linarith
      have h3 : ¬ (1 : ℝ) ≤ x := by linarith
      simp [h1, h2, h3]
    · simp only [μ, stepCdf_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, θμ, dμ]
      have h1 : (-1 : ℝ) ≤ x := by linarith
      have h2 : (0 : ℝ) ≤ x := by linarith
      simp [h1, h2, hx]; norm_num
  let r : ℝ := Real.sqrt (2 / 3)
  have hr_sq : r ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  let θν : Fin 2 → ℝ := ![-r, r]
  let dν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ν : ℝ → ℝ := stepCdf θν dν
  have hdν : ∀ i, 0 ≤ dν i := fun i ↦ by fin_cases i <;> norm_num [dν]
  have hsumν : ∑ i : Fin 2, dν i = 1 := by simp [Fin.sum_univ_two, dν]; norm_num
  have hν : IsCdf ν := isCdf_stepCdf θν hdν hsumν
  have hθ_mono : Monotone θν := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [θν] at hij ⊢; linarith
  have hμ_int : ∀ φ : ℝ → ℝ, ∫ s, φ s ∂(measureOfCdf μ hμ) =
      (1 / 3 : ℝ) * φ (-1) + (1 / 3 : ℝ) * φ 0 + (1 / 3 : ℝ) * φ 1 := fun φ ↦ by
    rw [integral_measureOfCdf_stepCdf θμ hdμ hsumμ hμ φ, Fin.sum_univ_three]
    simp [θμ, dμ]
  have hν_int : ∀ φ : ℝ → ℝ, ∫ s, φ s ∂(measureOfCdf ν hν) =
      (1 / 2 : ℝ) * φ (-r) + (1 / 2 : ℝ) * φ r := fun φ ↦ by
    rw [integral_measureOfCdf_stepCdf θν hdν hsumν hν φ, Fin.sum_univ_two]
    simp [θν, dν]
  have hmom : MomentsEqualUpTo μ ν (2 * 2 - 1) := by
    refine (momentsEqualUpTo_iff hμ hν 3).mpr fun q hq ↦ ?_
    refine ⟨integrable_measureOfCdf_stepCdf θμ hdμ hsumμ hμ _,
      integrable_measureOfCdf_stepCdf θν hdν hsumν hν _, ?_⟩
    have hdeg : q.natDegree ≤ 3 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq)
    have hq_exp : ∀ x : ℝ, q.eval x =
        q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 + q.coeff 3 * x ^ 3 := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hμ_int, hν_int, hq_exp (-1), hq_exp 0, hq_exp 1, hq_exp (-r), hq_exp r]
    linear_combination -q.coeff 2 * hr_sq
  have hgq : IsGaussQuadRule μ 2 ν :=
    (isGaussQuadRule_def μ 2 ν).mpr ⟨θν, dν,
      (isGaussQuadRuleWith_def μ 2 θν dν ν).mpr ⟨by omega, hθ_mono, hdν, fun _ ↦ rfl, hmom⟩⟩
  let p : ℝ[X] := X ^ 2 - C (2 / 3 : ℝ)
  have hp_mon : p.Monic := by
    have hdeg : (C (2 / 3 : ℝ) : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (by norm_num)
    exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
  have hp_deg : p.natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num),
      Polynomial.natDegree_X_pow]
  have hp_orth : IsMonicOrthogonalPoly μ 2 p := by
    refine (isMonicOrthogonalPoly_iff hμ 2 p).mpr ⟨hp_mon, hp_deg, fun q hq ↦ ?_⟩
    refine ⟨integrable_measureOfCdf_stepCdf θμ hdμ hsumμ hμ _, ?_⟩
    have hq_deg : q.natDegree ≤ 1 := by
      rw [Polynomial.mem_degreeLT] at hq
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [Polynomial.degree_eq_natDegree hq0] at hq
        have : q.natDegree < 2 := WithBot.coe_lt_coe.mp hq
        omega
    have hq_exp : ∀ x : ℝ, q.eval x = q.coeff 0 + q.coeff 1 * x := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg), Finset.sum_range_succ,
        Finset.sum_range_one]
      ring
    rw [hμ_int]
    simp only [p, eval_sub, eval_pow, eval_X, eval_C, hq_exp (-1), hq_exp 0, hq_exp 1]
    ring
  let f : ℝ → ℝ := fun s ↦ s ^ 4
  have hf_smooth : ContDiff ℝ (2 * 2 : ℕ) f := contDiff_id.pow 4
  refine ⟨μ, ν, hμ, hν, p, f, hμ_supp, hgq, hp_orth, hf_smooth, fun ξ _ ↦ ?_⟩
  have hLHS : (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) = 2 / 9 := by
    rw [hμ_int, hν_int]
    simp only [f]
    have hr4 : r ^ 4 = 4 / 9 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this, hr_sq]; norm_num
    linear_combination -hr4
  have hiter : iteratedDeriv (2 * 2) f ξ = 24 := by
    simp [f, iteratedDeriv_pow]
  have hRHS_int : ∫ s, (∏ _i : Fin 2, (p.eval s) ^ 2) ∂(measureOfCdf μ hμ) = 2 / 27 := by
    rw [hμ_int]
    simp only [Fin.prod_univ_two, p, eval_sub, eval_pow, eval_X, eval_C]
    norm_num
  rw [hLHS, hiter, hRHS_int]
  norm_num

end SmoothGaussQuad

/-! ### 2. Analytic Blaschke–Chebyshev Approximation and Quadrature Error -/

section AnalyticGaussQuad

private lemma eval_chebyshevT_ofReal (m : ℕ) (x : ℝ) :
    Complex.ofReal ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x) =
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (x : ℂ) := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast, Polynomial.Chebyshev.T_add_two, Polynomial.Chebyshev.T_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
        ← hcast1]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma deriv_joukowsky_eq {w : ℂ} (hw : w ≠ 0) :
    deriv Complex.joukowsky w = (w - w⁻¹) / (2 * w) := by
  have hfun : Complex.joukowsky = fun z ↦ (z + z⁻¹) / 2 := funext Complex.joukowsky_def
  rw [hfun]
  have hd : HasDerivAt (fun z : ℂ ↦ (z + z⁻¹) / 2) ((1 + -(w ^ 2)⁻¹) / 2) w :=
    ((hasDerivAt_id w).add (hasDerivAt_inv hw)).div_const 2
  rw [hd.deriv]
  field_simp [hw]
  ring

private lemma blaschke_chebyshev_kernel_identity {r : ℝ} (hr : 1 < r) {w u : ℂ}
    (hw_norm : ‖w‖ = r) (hu_norm : ‖u‖ = 1) {k : ℕ} (hk : 1 ≤ k) :
    let s : ℂ := Complex.joukowsky u
    let c : ℕ → ℂ := fun m ↦
      if m = 0 then w⁻¹
      else if m < 2 * k - 1 then 2 * (w ^ (m + 1))⁻¹
      else 2 * (w ^ (2 * k))⁻¹ * (1 + ((r : ℂ) ^ 2 - 1)⁻¹)
    (Complex.joukowsky w - s)⁻¹ * deriv Complex.joukowsky w -
        ∑ m ∈ Finset.range (2 * k), c m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval s =
      (w ^ (2 * k - 1))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹ *
        (u ^ (2 * k - 1) * (starRingEnd ℂ w * u - 1) / (w - u) +
          (u ^ (2 * k - 1))⁻¹ * (starRingEnd ℂ w * u⁻¹ - 1) / (w - u⁻¹)) := by
  intro s c
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (hw_norm.symm ▸ hr0)
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu_norm.symm ▸ zero_lt_one)
  have hu_inv_norm : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu_norm, inv_one]
  have hwu : w - u ≠ 0 := fun h ↦ by
    have : ‖w‖ = ‖u‖ := congrArg norm (sub_eq_zero.mp h)
    linarith
  have hwu' : w - u⁻¹ ≠ 0 := fun h ↦ by
    have : ‖w‖ = ‖u⁻¹‖ := congrArg norm (sub_eq_zero.mp h)
    linarith
  have hr2_ne : (r : ℂ) ^ 2 - 1 ≠ 0 := by
    have hpos : (0 : ℝ) < r ^ 2 - 1 := by nlinarith
    exact_mod_cast hpos.ne'
  have hwwbar : w * starRingEnd ℂ w = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
    norm_cast
  have hkern : (Complex.joukowsky w - s)⁻¹ * deriv Complex.joukowsky w =
      (w - u)⁻¹ + (w - u⁻¹)⁻¹ - w⁻¹ := by
    rw [deriv_joukowsky_eq hw_ne]
    simp only [s, Complex.joukowsky_def]
    have hdiff : (w + w⁻¹) / 2 - (u + u⁻¹) / 2 = (w - u) * (w - u⁻¹) / (2 * w) := by
      have : (w + w⁻¹) / 2 - (u + u⁻¹) / 2 - (w - u) * (w - u⁻¹) / (2 * w) = 0 := by
        field_simp [hw_ne, hu_ne]; ring
      exact sub_eq_zero.mp this
    rw [hdiff, inv_div]
    have hden : (w - u) * (w - u⁻¹) ≠ 0 := mul_ne_zero hwu hwu'
    have h1 : 2 * w / ((w - u) * (w - u⁻¹)) * ((w - w⁻¹) / (2 * w)) =
        (w - w⁻¹) / ((w - u) * (w - u⁻¹)) := by
      rw [div_mul_div_comm, mul_comm (2 * w),
        mul_div_mul_right _ _ (mul_ne_zero two_ne_zero hw_ne)]
    rw [h1, div_eq_iff hden]
    have hrhs : ((w - u)⁻¹ + (w - u⁻¹)⁻¹ - w⁻¹) * ((w - u) * (w - u⁻¹)) =
        (w - u⁻¹) + (w - u) - w⁻¹ * ((w - u) * (w - u⁻¹)) := by
      rw [sub_mul, add_mul, ← mul_assoc, inv_mul_cancel₀ hwu, one_mul,
        mul_comm (w - u), ← mul_assoc, inv_mul_cancel₀ hwu', one_mul]
    rw [hrhs]
    have hww : w⁻¹ * w = 1 := inv_mul_cancel₀ hw_ne
    have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu_ne
    linear_combination (w - u - u⁻¹) * hww + w⁻¹ * huu
  have hgeom : ∀ z : ℂ, z ≠ w →
      (w - z)⁻¹ = (∑ m ∈ Finset.range (2 * k), z ^ m * (w ^ (m + 1))⁻¹) +
        z ^ (2 * k) * ((w ^ (2 * k))⁻¹ * (w - z)⁻¹) := by
    intro z hzw
    have h1 : (1 - z * w⁻¹) * ∑ m ∈ Finset.range (2 * k), (z * w⁻¹) ^ m =
        1 - (z * w⁻¹) ^ (2 * k) := by
      generalize 2 * k = N
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hsum_eq : ∑ m ∈ Finset.range (2 * k), z ^ m * (w ^ (m + 1))⁻¹ =
        w⁻¹ * ∑ m ∈ Finset.range (2 * k), (z * w⁻¹) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, inv_pow, pow_succ]; ring
    rw [hsum_eq]
    have hsub : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
    have h1zw : 1 - z * w⁻¹ ≠ 0 := by
      intro h0
      apply hsub
      have := congrArg (· * w) h0
      simp only [sub_mul, one_mul, zero_mul] at this
      rw [mul_assoc, inv_mul_cancel₀ hw_ne, mul_one] at this
      exact sub_eq_zero.mpr (sub_eq_zero.mp this)
    have hsum_sol : ∑ m ∈ Finset.range (2 * k), (z * w⁻¹) ^ m =
        (1 - (z * w⁻¹) ^ (2 * k)) * (1 - z * w⁻¹)⁻¹ := by
      rw [← h1]; field_simp [h1zw]
    rw [hsum_sol, mul_pow, inv_pow]
    field_simp [hw_ne, hsub, h1zw]
    ring
  have hT_eval : ∀ m : ℕ, (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval s =
      (u ^ m + (u⁻¹) ^ m) / 2 := fun m ↦ by
    simpa [s, zpow_natCast, zpow_neg, inv_pow] using Complex.eval_chebyshevT_joukowsky hu_ne m
  have hsum_split : ∑ m ∈ Finset.range (2 * k), c m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval s =
      (∑ m ∈ Finset.range (2 * k), (u ^ m + (u⁻¹) ^ m) * (w ^ (m + 1))⁻¹) - w⁻¹ +
        (u ^ (2 * k - 1) + (u⁻¹) ^ (2 * k - 1)) * (w ^ (2 * k))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹ := by
    have hsum_base : ∑ m ∈ Finset.range (2 * k),
        (if m = 0 then w⁻¹ else 2 * (w ^ (m + 1))⁻¹) * ((u ^ m + (u⁻¹) ^ m) / 2) =
        (∑ m ∈ Finset.range (2 * k), (u ^ m + (u⁻¹) ^ m) * (w ^ (m + 1))⁻¹) - w⁻¹ := by
      have h0mem : 0 ∈ Finset.range (2 * k) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase (Finset.range (2 * k))
        (fun m ↦ (u ^ m + (u⁻¹) ^ m) * (w ^ (m + 1))⁻¹) h0mem]
      have hrest : ∑ m ∈ (Finset.range (2 * k)).erase 0,
          (if m = 0 then w⁻¹ else 2 * (w ^ (m + 1))⁻¹) * ((u ^ m + (u⁻¹) ^ m) / 2) =
          ∑ m ∈ (Finset.range (2 * k)).erase 0, (u ^ m + (u⁻¹) ^ m) * (w ^ (m + 1))⁻¹ := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        simp only [hm0, ↓reduceIte]; ring
      rw [hrest]
      simp only [↓reduceIte, pow_zero, zero_add, pow_one]
      ring
    have hdiff_c : ∀ m ∈ Finset.range (2 * k),
        c m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval s =
          (if m = 0 then w⁻¹ else 2 * (w ^ (m + 1))⁻¹) * ((u ^ m + (u⁻¹) ^ m) / 2) +
            if m = 2 * k - 1 then
              (u ^ (2 * k - 1) + (u⁻¹) ^ (2 * k - 1)) * (w ^ (2 * k))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹
            else 0 := by
      intro m hm
      rw [hT_eval m]
      have hmlt : m < 2 * k := Finset.mem_range.mp hm
      by_cases hm0 : m = 0
      · subst hm0
        have hne : (0 : ℕ) ≠ 2 * k - 1 := by omega
        simp only [c, ↓reduceIte, hne, add_zero]
      · by_cases hml : m < 2 * k - 1
        · have hne : m ≠ 2 * k - 1 := by omega
          simp only [c, hm0, hml, ↓reduceIte, hne, add_zero]
        · have hmeq : m = 2 * k - 1 := by omega
          subst hmeq
          have hne0 : 2 * k - 1 ≠ 0 := by omega
          have hnotlt : ¬ (2 * k - 1 < 2 * k - 1) := lt_irrefl _
          simp only [c, hne0, hnotlt, ↓reduceIte]
          rw [show (2 * k - 1) + 1 = 2 * k by omega]
          ring
    rw [Finset.sum_congr rfl hdiff_c, Finset.sum_add_distrib, hsum_base, Finset.sum_ite_eq']
    have hmem_last : 2 * k - 1 ∈ Finset.range (2 * k) := Finset.mem_range.mpr (by omega)
    simp only [hmem_last, ↓reduceIte]
  rw [hkern, hsum_split, hgeom u (fun h ↦ hwu (sub_eq_zero.mpr h.symm)),
    hgeom u⁻¹ (fun h ↦ hwu' (sub_eq_zero.mpr h.symm))]
  have hsum_add : (∑ m ∈ Finset.range (2 * k), u ^ m * (w ^ (m + 1))⁻¹) +
      (∑ m ∈ Finset.range (2 * k), (u⁻¹) ^ m * (w ^ (m + 1))⁻¹) =
      ∑ m ∈ Finset.range (2 * k), (u ^ m + (u⁻¹) ^ m) * (w ^ (m + 1))⁻¹ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hterm_alg : ∀ z : ℂ, w - z ≠ 0 →
      z ^ (2 * k) * ((w ^ (2 * k))⁻¹ * (w - z)⁻¹) -
        z ^ (2 * k - 1) * (w ^ (2 * k))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹ =
      (w ^ (2 * k - 1))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹ *
        (z ^ (2 * k - 1) * (starRingEnd ℂ w * z - 1) / (w - z)) := by
    intro z hzw
    have hpow_z : z ^ (2 * k) = z ^ (2 * k - 1) * z := by
      rw [← pow_succ, show (2 * k - 1) + 1 = 2 * k by omega]
    have hpow_w : w ^ (2 * k) = w ^ (2 * k - 1) * w := by
      rw [← pow_succ, show (2 * k - 1) + 1 = 2 * k by omega]
    have hwn_ne : w ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ hw_ne
    rw [hpow_z, hpow_w, mul_inv]
    field_simp [hw_ne, hwn_ne, hzw, hr2_ne]
    linear_combination z ^ (2 * k - 1) * z * hwwbar.symm
  have hcancel :
      ((∑ m ∈ Finset.range (2 * k), u ^ m * (w ^ (m + 1))⁻¹) +
        u ^ (2 * k) * ((w ^ (2 * k))⁻¹ * (w - u)⁻¹)) +
      ((∑ m ∈ Finset.range (2 * k), (u⁻¹) ^ m * (w ^ (m + 1))⁻¹) +
        (u⁻¹) ^ (2 * k) * ((w ^ (2 * k))⁻¹ * (w - u⁻¹)⁻¹)) - w⁻¹ -
      ((∑ m ∈ Finset.range (2 * k), (u ^ m + (u⁻¹) ^ m) * (w ^ (m + 1))⁻¹) - w⁻¹ +
        (u ^ (2 * k - 1) + (u⁻¹) ^ (2 * k - 1)) * (w ^ (2 * k))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹) =
      (u ^ (2 * k) * ((w ^ (2 * k))⁻¹ * (w - u)⁻¹) -
        u ^ (2 * k - 1) * (w ^ (2 * k))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹) +
      ((u⁻¹) ^ (2 * k) * ((w ^ (2 * k))⁻¹ * (w - u⁻¹)⁻¹) -
        (u⁻¹) ^ (2 * k - 1) * (w ^ (2 * k))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹) := by
    rw [← hsum_add]; ring
  rw [hcancel, hterm_alg u hwu, hterm_alg u⁻¹ hwu', inv_pow]
  ring

private lemma norm_blaschke_factor_eq_one {w z : ℂ} (hz : ‖z‖ = 1) (hwz : w - z ≠ 0) :
    ‖starRingEnd ℂ w * z - 1‖ / ‖w - z‖ = 1 := by
  have hzzbar : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hfac : starRingEnd ℂ w * z - 1 = z * starRingEnd ℂ (w - z) := by
    rw [map_sub, mul_sub, hzzbar]; ring
  rw [hfac, norm_mul, hz, one_mul, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hwz)]

/-- Sharp Bernstein degree-`(2k - 1)` polynomial approximation on `[-1, 1]` for functions analytic
and bounded by `Mρ` on `Complex.bernsteinEllipse ρ`, obtained by integrating the Blaschke–Chebyshev
kernel on `C(0, r)` for any `1 < r < ρ`. -/
theorem exists_degreeLE_abs_sub_le_of_differentiableOn_bernsteinEllipse
    {ρ r Mρ : ℝ} (hr : 1 < r) (hrρ : r < ρ) {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → ℝ} {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hg_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (x : ℂ) = (f x : ℂ))
    (hg_bd : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ Mρ) :
    ∃ q ∈ Polynomial.degreeLE ℝ ↑(2 * k - 1), ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      |f s - q.eval s| ≤ 2 * Mρ / ((r ^ 2 - 1) * r ^ (2 * (k - 1))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hρ1 : 1 < ρ := hr.trans hrρ
  have hMρ : 0 ≤ Mρ :=
    (norm_nonneg (g 0)).trans (hg_bd 0 (Complex.zero_mem_bernsteinEllipse hρ1))
  let c : ℕ → ℂ → ℂ := fun m w ↦
    if m = 0 then w⁻¹
    else if m < 2 * k - 1 then 2 * (w ^ (m + 1))⁻¹
    else 2 * (w ^ (2 * k))⁻¹ * (1 + ((r : ℂ) ^ 2 - 1)⁻¹)
  let a : ℕ → ℂ := fun m ↦
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ w in C(0, r), c m w * g (Complex.joukowsky w)
  let q : ℝ[X] := ∑ m ∈ Finset.range (2 * k),
    Polynomial.C (a m).re * Polynomial.Chebyshev.T ℝ (m : ℤ)
  have hq_deg : q ∈ Polynomial.degreeLE ℝ ↑(2 * k - 1) := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hmlt : m < 2 * k := Finset.mem_range.mp hm
    refine (Polynomial.degree_mul_le _ _).trans ?_
    refine (add_le_add Polynomial.degree_C_le le_rfl).trans ?_
    rw [zero_add, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
    exact Nat.cast_le.mpr (by omega)
  have hgj_cont : ContinuousOn (fun w : ℂ ↦ g (Complex.joukowsky w)) (Metric.sphere (0 : ℂ) r) := by
    have hj_cont : ContinuousOn Complex.joukowsky (Metric.sphere (0 : ℂ) r) :=
      (Complex.differentiableOn_joukowsky fun h0 ↦ by
        simp only [Metric.mem_sphere, dist_zero_right, norm_zero] at h0; linarith).continuousOn
    refine hg_diff.continuousOn.comp hj_cont fun w hw ↦ ?_
    exact Complex.bernsteinEllipseBoundary_subset_bernsteinEllipse hr hrρ
      (Complex.joukowsky_mem_bernsteinEllipseBoundary (by simpa [Metric.mem_sphere] using hw))
  have hc_cont : ∀ m : ℕ, ContinuousOn (fun w : ℂ ↦ c m w) (Metric.sphere (0 : ℂ) r) := by
    intro m
    have hne : ∀ w ∈ Metric.sphere (0 : ℂ) r, w ≠ 0 := fun w hw ↦ by
      simp only [Metric.mem_sphere, dist_zero_right] at hw
      exact norm_pos_iff.mp (hw.symm ▸ hr0)
    simp only [c]
    split_ifs
    · exact continuousOn_id.inv₀ hne
    · exact continuousOn_const.mul
        ((continuousOn_id.pow _).inv₀ fun w hw ↦ pow_ne_zero _ (hne w hw))
    · exact (continuousOn_const.mul
        ((continuousOn_id.pow _).inv₀ fun w hw ↦ pow_ne_zero _ (hne w hw))).mul continuousOn_const
  have hci_term : ∀ m : ℕ, CircleIntegrable (fun w : ℂ ↦ c m w * g (Complex.joukowsky w)) 0 r :=
    fun m ↦ ((hc_cont m).mul hgj_cont).circleIntegrable hr0.le
  refine ⟨q, hq_deg, fun s hs ↦ ?_⟩
  have hs_mem : (s : ℂ) ∈ Complex.bernsteinEllipse r :=
    Complex.ofReal_Icc_subset_bernsteinEllipse hr ⟨s, hs, rfl⟩
  have hcauchy : g (s : ℂ) = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ w in C(0, r), ((Complex.joukowsky w - (s : ℂ))⁻¹ * deriv Complex.joukowsky w) *
        g (Complex.joukowsky w) := by
    simpa [smul_eq_mul] using
      (Complex.two_pi_I_inv_smul_circleIntegral_joukowsky_eq hr hrρ hg_diff hs_mem).symm
  have hci_cauchy : CircleIntegrable (fun w : ℂ ↦
      ((Complex.joukowsky w - (s : ℂ))⁻¹ * deriv Complex.joukowsky w) *
        g (Complex.joukowsky w)) 0 r := by
    have hne_w : ∀ w ∈ Metric.sphere (0 : ℂ) r, w ≠ 0 := fun w hw ↦ by
      simp only [Metric.mem_sphere, dist_zero_right] at hw
      exact norm_pos_iff.mp (hw.symm ▸ hr0)
    have hne_sub : ∀ w ∈ Metric.sphere (0 : ℂ) r, Complex.joukowsky w - (s : ℂ) ≠ 0 := by
      intro w hw h0
      have hmem1 : Complex.joukowsky w ∈ Complex.bernsteinEllipseBoundary r :=
        Complex.joukowsky_mem_bernsteinEllipseBoundary (by simpa [Metric.mem_sphere] using hw)
      have hmem2 : (s : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := ⟨s, hs, rfl⟩
      rw [sub_eq_zero.mp h0] at hmem1
      exact Set.disjoint_left.mp
        (Complex.disjoint_bernsteinEllipseBoundary_ofReal_Icc hr) hmem1 hmem2
    have hj_cont : ContinuousOn Complex.joukowsky (Metric.sphere (0 : ℂ) r) :=
      (Complex.differentiableOn_joukowsky fun h0 ↦ by
        simp only [Metric.mem_sphere, dist_zero_right, norm_zero] at h0; linarith).continuousOn
    have hdj_cont : ContinuousOn (deriv Complex.joukowsky) (Metric.sphere (0 : ℂ) r) := by
      have hcongr : EqOn (deriv Complex.joukowsky) (fun w : ℂ ↦ (w - w⁻¹) / (2 * w))
          (Metric.sphere (0 : ℂ) r) := fun w hw ↦ deriv_joukowsky_eq (hne_w w hw)
      refine ContinuousOn.congr ?_ hcongr
      exact (continuousOn_id.sub (continuousOn_id.inv₀ hne_w)).div
        (continuousOn_const.mul continuousOn_id) (fun w hw ↦ mul_ne_zero two_ne_zero (hne_w w hw))
    exact (((hj_cont.sub continuousOn_const).inv₀ hne_sub).mul hdj_cont).mul hgj_cont
      |>.circleIntegrable hr0.le
  have hsum_ci : ∀ (S : Finset ℕ) (F : ℕ → ℂ → ℂ),
      (∀ m ∈ S, CircleIntegrable (F m) 0 r) →
      CircleIntegrable (fun w ↦ ∑ m ∈ S, F m w) 0 r ∧
      (∮ w in C(0, r), ∑ m ∈ S, F m w) = ∑ m ∈ S, ∮ w in C(0, r), F m w := by
    intro S F hF
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp [CircleIntegrable], ?_⟩
      simp only [Finset.sum_empty, circleIntegral, smul_zero, intervalIntegral.integral_zero]
    | @insert m S hm ih =>
      obtain ⟨hS_ci, hS_eq⟩ := ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
      have hm_ci : CircleIntegrable (F m) 0 r := hF m (Finset.mem_insert_self m S)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hm]
        exact hm_ci.add hS_ci
      · simp_rw [Finset.sum_insert hm]
        rw [circleIntegral.integral_add hm_ci hS_ci, hS_eq]
  have hterm_ci : ∀ m : ℕ, CircleIntegrable (fun w : ℂ ↦
      c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) * g (Complex.joukowsky w)) 0 r := by
    intro m
    exact (((hc_cont m).mul continuousOn_const).mul hgj_cont).circleIntegrable hr0.le
  have hsum_eval :
      ∑ m ∈ Finset.range (2 * k), a m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, r),
          (∑ m ∈ Finset.range (2 * k), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)) *
            g (Complex.joukowsky w) := by
    simp only [a, Finset.sum_mul]
    rw [(hsum_ci _ _ (fun m _ ↦ hterm_ci m)).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (∮ w in C(0, r), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) *
        g (Complex.joukowsky w)) =
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) *
          (∮ w in C(0, r), c m w * g (Complex.joukowsky w)) := by
      have hcongr : (∮ w in C(0, r), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) *
          g (Complex.joukowsky w)) =
          ∮ w in C(0, r), (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) •
            (c m w * g (Complex.joukowsky w)) :=
        circleIntegral.integral_congr hr0.le fun w _ ↦ by simp only [smul_eq_mul]; ring
      rw [hcongr, circleIntegral.integral_smul, smul_eq_mul]
    rw [hmul]; ring
  have hci_poly : CircleIntegrable (fun w : ℂ ↦
      (∑ m ∈ Finset.range (2 * k), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)) *
        g (Complex.joukowsky w)) 0 r := by
    have hfun : (fun w : ℂ ↦
        (∑ m ∈ Finset.range (2 * k), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)) *
          g (Complex.joukowsky w)) =
        fun w : ℂ ↦ ∑ m ∈ Finset.range (2 * k),
          c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) * g (Complex.joukowsky w) := by
      ext w; rw [Finset.sum_mul]
    rw [hfun]
    exact (hsum_ci _ _ (fun m _ ↦ hterm_ci m)).1
  have hdiff_eq : g (s : ℂ) - ∑ m ∈ Finset.range (2 * k),
      a m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, r),
          (((Complex.joukowsky w - (s : ℂ))⁻¹ * deriv Complex.joukowsky w) -
            ∑ m ∈ Finset.range (2 * k), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)) *
            g (Complex.joukowsky w) := by
    rw [hcauchy, hsum_eval, ← mul_sub, ← circleIntegral.integral_sub hci_cauchy hci_poly]
    congr 1
    refine circleIntegral.integral_congr hr0.le fun w _ ↦ by ring
  have hre_eq : (g (s : ℂ) - ∑ m ∈ Finset.range (2 * k),
      a m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)).re = f s - q.eval s := by
    rw [Complex.sub_re, hg_ext s hs, Complex.ofReal_re, Complex.re_sum]
    have hq_eval : q.eval s = ∑ m ∈ Finset.range (2 * k),
        (a m).re * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval s := by
      dsimp only [q]
      change Polynomial.evalRingHom s _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hq_eval]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← eval_chebyshevT_ofReal m s, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hnorm_bound : ∀ w ∈ Metric.sphere (0 : ℂ) r,
      ‖(((Complex.joukowsky w - (s : ℂ))⁻¹ * deriv Complex.joukowsky w) -
          ∑ m ∈ Finset.range (2 * k), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)) *
          g (Complex.joukowsky w)‖ ≤
        2 * Mρ / (r * (r ^ 2 - 1) * r ^ (2 * (k - 1))) := by
    intro w hw
    have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere] using hw
    have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
    let α : ℝ := Real.arccos s
    let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    have hu_inv_norm : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu_norm, inv_one]
    have hs_jouk : Complex.joukowsky u = (s : ℂ) := by
      rw [Complex.joukowsky_exp_ofReal_mul_I α, Real.cos_arccos hs.1 hs.2]
    have hwu : w - u ≠ 0 := fun h ↦ by
      have : ‖w‖ = ‖u‖ := congrArg norm (sub_eq_zero.mp h); linarith
    have hwu' : w - u⁻¹ ≠ 0 := fun h ↦ by
      have : ‖w‖ = ‖u⁻¹‖ := congrArg norm (sub_eq_zero.mp h); linarith
    have hid := blaschke_chebyshev_kernel_identity hr hw_norm hu_norm hk
    simp only [hs_jouk] at hid
    rw [norm_mul, hid]
    have hsum_le : ‖u ^ (2 * k - 1) * (starRingEnd ℂ w * u - 1) / (w - u) +
        (u ^ (2 * k - 1))⁻¹ * (starRingEnd ℂ w * u⁻¹ - 1) / (w - u⁻¹)‖ ≤ 2 := by
      have ht1 : ‖u ^ (2 * k - 1) * (starRingEnd ℂ w * u - 1) / (w - u)‖ = 1 := by
        rw [norm_div, norm_mul, norm_pow, hu_norm, one_pow, one_mul,
          norm_blaschke_factor_eq_one hu_norm hwu]
      have ht2 : ‖(u ^ (2 * k - 1))⁻¹ * (starRingEnd ℂ w * u⁻¹ - 1) / (w - u⁻¹)‖ = 1 := by
        rw [norm_div, norm_mul, norm_inv, norm_pow, hu_norm, one_pow, inv_one, one_mul,
          norm_blaschke_factor_eq_one hu_inv_norm hwu']
      calc ‖u ^ (2 * k - 1) * (starRingEnd ℂ w * u - 1) / (w - u) +
            (u ^ (2 * k - 1))⁻¹ * (starRingEnd ℂ w * u⁻¹ - 1) / (w - u⁻¹)‖
        _ ≤ ‖u ^ (2 * k - 1) * (starRingEnd ℂ w * u - 1) / (w - u)‖ +
            ‖(u ^ (2 * k - 1))⁻¹ * (starRingEnd ℂ w * u⁻¹ - 1) / (w - u⁻¹)‖ := norm_add_le _ _
        _ = 2 := by rw [ht1, ht2]; norm_num
    have hkern_le : ‖(w ^ (2 * k - 1))⁻¹ * ((r : ℂ) ^ 2 - 1)⁻¹ *
        (u ^ (2 * k - 1) * (starRingEnd ℂ w * u - 1) / (w - u) +
          (u ^ (2 * k - 1))⁻¹ * (starRingEnd ℂ w * u⁻¹ - 1) / (w - u⁻¹))‖ ≤
        2 / (r * (r ^ 2 - 1) * r ^ (2 * (k - 1))) := by
      rw [norm_mul, norm_mul, norm_inv, norm_pow, hw_norm, norm_inv]
      have hr2_norm : ‖(r : ℂ) ^ 2 - 1‖ = r ^ 2 - 1 := by
        have hcast : ((r ^ 2 - 1 : ℝ) : ℂ) = (r : ℂ) ^ 2 - 1 := by push_cast; ring
        rw [← hcast, Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
      rw [hr2_norm]
      have hrpow : r ^ (2 * k - 1) = r * r ^ (2 * (k - 1)) := by
        rw [← pow_succ', show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
      rw [hrpow]
      have hle := mul_le_mul_of_nonneg_left hsum_le
        (by positivity : 0 ≤ (r * r ^ (2 * (k - 1)))⁻¹ * (r ^ 2 - 1)⁻¹)
      refine hle.trans_eq ?_
      field_simp [hr0.ne', hr2_pos.ne']
    have hg_le : ‖g (Complex.joukowsky w)‖ ≤ Mρ :=
      hg_bd _ (Complex.bernsteinEllipseBoundary_subset_bernsteinEllipse hr hrρ
        (Complex.joukowsky_mem_bernsteinEllipseBoundary hw_norm))
    calc ‖_‖ * ‖g (Complex.joukowsky w)‖
      _ ≤ (2 / (r * (r ^ 2 - 1) * r ^ (2 * (k - 1)))) * Mρ :=
          mul_le_mul hkern_le hg_le (norm_nonneg _) (by positivity)
      _ = 2 * Mρ / (r * (r ^ 2 - 1) * r ^ (2 * (k - 1))) := by ring
  calc |f s - q.eval s|
    _ = |(g (s : ℂ) - ∑ m ∈ Finset.range (2 * k),
          a m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)).re| := by rw [hre_eq]
    _ ≤ ‖g (s : ℂ) - ∑ m ∈ Finset.range (2 * k),
          a m * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ *
          ‖∮ w in C(0, r),
            (((Complex.joukowsky w - (s : ℂ))⁻¹ * deriv Complex.joukowsky w) -
              ∑ m ∈ Finset.range (2 * k), c m w * (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s : ℂ)) *
              g (Complex.joukowsky w)‖ := by rw [hdiff_eq, norm_mul]
    _ ≤ (2 * Real.pi)⁻¹ *
          (2 * Real.pi * r * (2 * Mρ / (r * (r ^ 2 - 1) * r ^ (2 * (k - 1))))) := by
        have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
          rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [hpi_norm]
        exact mul_le_mul_of_nonneg_left
          (circleIntegral.norm_integral_le_of_norm_le_const hr0.le hnorm_bound)
          (by positivity)
    _ = 2 * Mρ / ((r ^ 2 - 1) * r ^ (2 * (k - 1))) := by
        have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
        field_simp [Real.pi_pos.ne', hr0.ne', hr2_pos.ne']

/-- General analytic quadrature error bound: if `μ` and `ν` are CDFs constant off `[-1, 1]` with
matching moments up to degree `2k - 1` (`1 ≤ k`), and `f : ℝ → ℝ` extends to `g : ℂ → ℂ` analytic
and bounded by `Mρ` on `Complex.bernsteinEllipse ρ` (`1 < ρ`), then
`|∫ f dμ - ∫ f dν| ≤ 4 * Mρ / ((ρ^2 - 1) * ρ^(2*(k - 1)))`. -/
theorem abs_integral_sub_le_of_momentsEqualUpTo_analytic {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    (hμ_supp : ConstantOffIcc μ (-1) 1) (hν_supp : ConstantOffIcc ν (-1) 1)
    {k : ℕ} (hk : 1 ≤ k) (hmom : MomentsEqualUpTo μ ν (2 * k - 1))
    {ρ Mρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hg_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (x : ℂ) = (f x : ℂ))
    (hg_bd : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ Mρ) :
    |(∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν))| ≤
      4 * Mρ / ((ρ ^ 2 - 1) * ρ ^ (2 * (k - 1))) := by
  have : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
  have : IsProbabilityMeasure (measureOfCdf ν hν) := isProbabilityMeasure_measureOfCdf ν hν
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) := by
    have hgre : ContinuousOn (fun x : ℝ ↦ (g (x : ℂ)).re) (Set.Icc (-1 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn <|
        hg_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun x hx ↦ Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩
    exact hgre.congr fun x hx ↦ by dsimp only; rw [hg_ext x hx, Complex.ofReal_re]
  have hf_int_μ : Integrable f (measureOfCdf μ hμ) :=
    integrable_of_continuousOn_Icc_of_constantOffIcc hμ hμ_supp hf_cont
  have hf_int_ν : Integrable f (measureOfCdf ν hν) :=
    integrable_of_continuousOn_Icc_of_constantOffIcc hν hν_supp hf_cont
  have hbound_r : ∀ r ∈ Set.Ioo (1 : ℝ) ρ,
      |(∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν))| ≤
        4 * Mρ / ((r ^ 2 - 1) * r ^ (2 * (k - 1))) := by
    intro r hr
    obtain ⟨q, hq_deg, hq_approx⟩ :=
      exists_degreeLE_abs_sub_le_of_differentiableOn_bernsteinEllipse hr.1 hr.2 hk
        hg_diff hg_ext hg_bd
    have hmom_q : ∫ s, q.eval s ∂(measureOfCdf μ hμ) = ∫ s, q.eval s ∂(measureOfCdf ν hν) :=
      ((momentsEqualUpTo_iff_of_constantOffIcc hμ hν hμ_supp hν_supp (2 * k - 1)).mp hmom) q hq_deg
    have hq_int_μ : Integrable (fun s ↦ q.eval s) (measureOfCdf μ hμ) :=
      integrable_of_continuous_of_constantOffIcc hμ hμ_supp q.continuous
    have hq_int_ν : Integrable (fun s ↦ q.eval s) (measureOfCdf ν hν) :=
      integrable_of_continuous_of_constantOffIcc hν hν_supp q.continuous
    have hsub : (∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν)) =
        (∫ s, (f s - q.eval s) ∂(measureOfCdf μ hμ)) -
          ∫ s, (f s - q.eval s) ∂(measureOfCdf ν hν) := by
      rw [integral_sub hf_int_μ hq_int_μ, integral_sub hf_int_ν hq_int_ν, hmom_q]; ring
    set B : ℝ := 2 * Mρ / ((r ^ 2 - 1) * r ^ (2 * (k - 1)))
    have hbd_μ : |∫ s, (f s - q.eval s) ∂(measureOfCdf μ hμ)| ≤ B := by
      have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := measureOfCdf μ hμ)
        (f := fun s ↦ f s - q.eval s) (C := B) (by
          filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with s hs
          rw [Real.norm_eq_abs]; exact hq_approx s hs)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
    have hbd_ν : |∫ s, (f s - q.eval s) ∂(measureOfCdf ν hν)| ≤ B := by
      have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := measureOfCdf ν hν)
        (f := fun s ↦ f s - q.eval s) (C := B) (by
          filter_upwards [ae_mem_Icc_measureOfCdf hν hν_supp] with s hs
          rw [Real.norm_eq_abs]; exact hq_approx s hs)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
    calc |(∫ s, f s ∂(measureOfCdf μ hμ)) - (∫ s, f s ∂(measureOfCdf ν hν))|
      _ = |(∫ s, (f s - q.eval s) ∂(measureOfCdf μ hμ)) -
            ∫ s, (f s - q.eval s) ∂(measureOfCdf ν hν)| := by rw [hsub]
      _ ≤ |∫ s, (f s - q.eval s) ∂(measureOfCdf μ hμ)| +
            |∫ s, (f s - q.eval s) ∂(measureOfCdf ν hν)| := abs_sub _ _
      _ ≤ B + B := add_le_add hbd_μ hbd_ν
      _ = 4 * Mρ / ((r ^ 2 - 1) * r ^ (2 * (k - 1))) := by simp only [B]; ring
  have htend : Tendsto (fun r : ℝ ↦ 4 * Mρ / ((r ^ 2 - 1) * r ^ (2 * (k - 1))))
      (𝓝[<] ρ) (𝓝 (4 * Mρ / ((ρ ^ 2 - 1) * ρ ^ (2 * (k - 1))))) := by
    have hden : (ρ ^ 2 - 1) * ρ ^ (2 * (k - 1)) ≠ 0 := by
      have h1 : 0 < ρ ^ 2 - 1 := by nlinarith
      have h2 : 0 < ρ := zero_lt_one.trans hρ
      positivity
    exact (tendsto_const_nhds.div
      (((continuous_id.pow 2).sub continuous_const).mul (continuous_id.pow _)).continuousAt.tendsto
      hden).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r hr
  exact hbound_r r hr

/-- Analytic Gaussian quadrature error bound for $k$-step Lanczos quadrature:
if $\mathbf{A}$ is real symmetric with spectrum in $[-1, 1]$, $\mathbf{v}$ is a unit vector,
and $f : \mathbb{R} \to \mathbb{R}$ extends to $g : \mathbb{C} \to \mathbb{C}$ analytic and
bounded by $M_{\rho}$ on `Complex.bernsteinEllipse ρ` ($\rho > 1$), then
$\left|\int f(s)\,\mathrm{d}\Psi(s) - \int f(s)\,\mathrm{d}[\Psi]_k^{\mathrm{gq}}(s)\right|
\le \frac{4 M_{\rho}}{(\rho^2 - 1)\rho^{2(k-1)}}$. -/
theorem lanczos_quadrature_analytic_bound {n k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (heig : ∀ i : Fin n, hA.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {ρ Mρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hg_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (x : ℂ) = (f x : ℂ))
    (hg_bd : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ Mρ) :
    |(∫ s, f s ∂(measureOfCdf (weightedCesm hA v) (isCdf_weightedCesm hA hv))) -
      (∫ s, f s ∂(measureOfCdf (weightedCesm (isHermitian_lanczosMatrix hA v k) (eHat k))
        (isCdf_weightedCesm (isHermitian_lanczosMatrix hA v k) (norm_eHat hk))))| ≤
      4 * Mρ / ((ρ ^ 2 - 1) * ρ ^ (2 * (k - 1))) := by
  let hΨ := isCdf_weightedCesm hA hv
  let hT := isHermitian_lanczosMatrix hA v k
  let hG := isCdf_weightedCesm hT (norm_eHat hk)
  have hΨ_supp : ConstantOffIcc (weightedCesm hA v) (-1) 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (by simp [Subsingleton.elim v 0] at hv)
    · exact constantOffIcc_weightedCesm_of_bounds hA hv
        ((le_minEig_iff hA hn).mpr fun i ↦ (heig i).1)
        ((maxEig_le_iff hA hn).mpr fun i ↦ (heig i).2)
  have hgqw := isGaussQuadRuleWith_lanczos hk hA hv
  obtain ⟨_, _, _, _, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp hgqw
  have hG_supp := constantOffIcc_of_isGaussQuadRuleWith hΨ hΨ_supp hgqw
  exact abs_integral_sub_le_of_momentsEqualUpTo_analytic hΨ hG hΨ_supp hG_supp hk hmom hρ
    hg_diff hg_ext hg_bd

end AnalyticGaussQuad

end Papers.arxiv_2105_06595
