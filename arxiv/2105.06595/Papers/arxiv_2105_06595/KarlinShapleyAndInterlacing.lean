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

public import Papers.arxiv_2105_06595.Defs
public import Papers.arxiv_2105_06595.GaussQuadDefs
public import Papers.arxiv_2105_06595.LanczosDefs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Karlin–Shapley Interlacing, Lanczos Gaussian Quadrature, and A Posteriori Bounds

Formalization of the Karlin–Shapley sign-change theorem for distribution functions with matching
moments, Gaussian quadrature interlacing envelopes, a posteriori Kolmogorov–Smirnov and
Wasserstein error bounds for Gaussian quadrature and SLQ, the Lanczos–Gaussian quadrature
identification (in both non-breakdown and invariant-subspace breakdown regimes), and exactness
of $n$-step Lanczos for matrices with simple spectrum for `arXiv:2105.06595v2`, proved in Lean
under standard Lean axioms:

1. **Karlin–Shapley Moments–CDF Sign Changes**: `karlin_shapley_moments_cdf` via a Fubini
   Stieltjes integration-by-parts identity for polynomials.
2. **Gaussian Quadrature Interlacing and A Posteriori Bounds**: `IsGaussQuadRuleWith.one_le`,
   `constantOffIcc_of_isGaussQuadRuleWith`, `gaussQuad_interlace`, `gqApostWassersteinBound`,
   `gaussQuad_apost_ksDist`, `gaussQuad_apost_wassersteinDist`, and `gaussQuad_apost`.
3. **Lanczos as Gaussian Quadrature and SLQ A Posteriori Guarantees**:
   `isGaussQuadRuleWith_lanczos`, `isGaussQuadRule_lanczos`,
   `gaussQuadRule_weightedCesm_eq_lanczos`, `slq_apost_ksDist`, `slq_apost_wassersteinDist`,
   and `slq_apost_distances`.
4. **Exact $n$-Step Lanczos and Repeated-Eigenvalue Sharpness**:
   `exact_lanczos_charpoly_and_cesm` and `exists_not_exact_lanczos_of_repeated_eigenvalues`.

## Source correspondence

- `lanczos_spec_body.tex`: `` (lines 264–268),
  `` (lines 342–360, proof lines 733–735),
  `` (lines 532–537), `` (lines 542–561),
  `` (lines 598–611), `` (lines 687–692).
- `lanczos_spec_appendix.tex`: proofs of `` (lines 10–48),
  `` (lines 50–72), and `` (lines 250–281).

## Formalization Notes

- In `lanczos_spec_body.tex:535` (`arXiv:2105.06595v2`), `` writes
  $\gamma : [a, b] \to [0, 1]$ for $\gamma = \mu - \nu$, whereas $\mu - \nu$ takes values in
  $[-1, 1]$ and sign changes occur in $(a, b)$.
- In `lanczos_spec_body.tex:354,359` (`arXiv:2105.06595v2`), `` writes
  upper summation index $n$ and $[\theta_i]_{n+1}, [d_i]_{n+1}$ in place of $k$ and $k + 1$
  (matching `lanczos_spec_body.tex:608`).
- In `lanczos_spec_body.tex:264-268` (`arXiv:2105.06595v2`), `` omits
  the simple-spectrum assumption on $\mathbf{A}$; repeated eigenvalues cause early invariant
  breakdown even when $\mathbf{v}$ has nonzero projection on every eigenvector
  (`exists_not_exact_lanczos_of_repeated_eigenvalues`).
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2105_06595

/-! ### 1. Fubini Stieltjes Integration by Parts and Karlin–Shapley Sign-Change Theorem -/

section KarlinShapley

private def extGrid {m : ℕ} (a b : ℝ) (f : Fin m → ℝ) (i : Fin (m + 2)) : ℝ :=
  if _ : (i : ℕ) = 0 then a else if _ : (i : ℕ) ≤ m then f ⟨(i : ℕ) - 1, by omega⟩ else b

private lemma extGrid_zero {m : ℕ} (a b : ℝ) (f : Fin m → ℝ) : extGrid a b f 0 = a := by
  simp [extGrid]

private lemma extGrid_last {m : ℕ} (a b : ℝ) (f : Fin m → ℝ) :
    extGrid a b f (Fin.last (m + 1)) = b := by simp [extGrid]

private lemma extGrid_mid {m : ℕ} (a b : ℝ) (f : Fin m → ℝ) (j : Fin m) :
    extGrid a b f ⟨(j : ℕ) + 1, by omega⟩ = f j := by simp [extGrid, show (j : ℕ) + 1 ≤ m by omega]

private lemma extGrid_strictMono {m : ℕ} {a b : ℝ} (hab : a < b) {f : Fin m → ℝ}
    (hf_mono : StrictMono f) (hf_mem : ∀ j : Fin m, f j ∈ Set.Ioo a b) :
    StrictMono (extGrid a b f) := fun i j hij ↦ by
  have hij_lt : (i : ℕ) < (j : ℕ) := hij; simp only [extGrid]
  split_ifs <;> first
    | omega | exact (hf_mem _).1 | exact (hf_mem _).2
    | exact hf_mono (by change (i : ℕ) - 1 < (j : ℕ) - 1; omega)

private lemma exists_subinterval_of_mem_Ico {m : ℕ} {t : Fin (m + 2) → ℝ} {a b x : ℝ}
    (ht0 : t 0 = a) (htlast : t (Fin.last (m + 1)) = b) (hx : x ∈ Set.Ico a b) :
    ∃ j : Fin (m + 1), x ∈ Set.Ico (t j.castSucc) (t j.succ) := by
  classical
  let Sx : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ t j.castSucc ≤ x
  have h0x : (0 : Fin (m + 1)) ∈ Sx :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ht0] using hx.1⟩
  let j := Sx.max' ⟨0, h0x⟩
  refine ⟨j, (Finset.mem_filter.mp (Finset.max'_mem Sx ⟨0, h0x⟩)).2, ?_⟩
  by_cases hlast : (j : ℕ) = m
  · rw [show j.succ = Fin.last (m + 1) from Fin.ext (by simp [hlast]), htlast]; exact hx.2
  · let j' : Fin (m + 1) := ⟨(j : ℕ) + 1, by omega⟩
    rw [← show j'.castSucc = j.succ from Fin.ext (by simp [j'])]
    exact lt_of_not_ge fun hle ↦ by
      have : (j' : ℕ) ≤ (j : ℕ) :=
        Finset.le_max' Sx j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      simp only [j'] at this; omega

private lemma integrableOn_poly_mul_cdf {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ} (P : ℝ[X]) :
    IntegrableOn (fun x ↦ P.eval x * μ x) (Set.Icc a b) volume := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn P.continuous.continuousOn
  refine Integrable.mono' (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne))
    (P.continuous.measurable.mul hμ.monotone.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul, Real.norm_of_nonneg (hμ.nonneg x)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hμ.le_one x)).trans (hC x hx)

private lemma integral_Icc_deriv_mul_cdf {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hsupp : ConstantOffIcc μ a b) (R : ℝ[X]) :
    ∫ x in Set.Icc a b, R.derivative.eval x * μ x =
      R.eval b - ∫ y, R.eval y ∂(measureOfCdf μ hμ) := by
  let M : Measure ℝ := measureOfCdf μ hμ
  have : IsProbabilityMeasure M := isProbabilityMeasure_measureOfCdf μ hμ
  let ν : Measure ℝ := volume.restrict (Set.Icc a b); have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let r : ℝ[X] := R.derivative; let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then r.eval p.1 else 0
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn r.continuous.continuousOn
  have hF_int : Integrable F (ν.prod M) := by
    refine Integrable.mono' (integrable_const C) (Measurable.ite
      (isClosed_le continuous_snd continuous_fst).measurableSet
      (r.continuous.measurable.comp measurable_fst) measurable_const).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    dsimp only [F]; split_ifs
    · exact hC p.1 hp
    · rw [norm_zero]; exact (norm_nonneg _).trans (hC a ⟨le_rfl, le_of_constantOffIcc hsupp⟩)
  have hleft : ∫ z, F z ∂(ν.prod M) = ∫ x in Set.Icc a b, r.eval x * μ x := by
    rw [MeasureTheory.integral_prod F hF_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [show (fun y : ℝ ↦ F (x, y)) = (Set.Iic x).indicator (fun _ ↦ r.eval x) by
        ext y; simp [F, Set.indicator_apply],
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, Measure.real_def,
      measureOfCdf_Iic μ hμ x, ENNReal.toReal_ofReal (hμ.nonneg x), mul_comm]
  have hright : ∫ z, F z ∂(ν.prod M) = R.eval b - ∫ y, R.eval y ∂M := by
    rw [MeasureTheory.integral_prod_symm F hF_int]
    have hcongr : (fun y : ℝ ↦ ∫ x, F (x, y) ∂ν) =ᵐ[M] fun y ↦ R.eval b - R.eval y := by
      filter_upwards [ae_mem_Icc_measureOfCdf hμ hsupp] with y hy
      rw [show (fun x : ℝ ↦ F (x, y)) = (Set.Ici y).indicator (fun x ↦ r.eval x) by
          ext x; simp [F, Set.indicator_apply],
        integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_comm, show Set.Icc a b ∩ Set.Ici y = Set.Icc y b by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hy.1.trans h.1, h.2⟩, h.1⟩⟩,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.2]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ R.hasDerivAt x)
        (r.continuous.intervalIntegrable y b)
    rw [integral_congr_ae hcongr, integral_sub (integrable_const _)
        (integrable_of_continuous_of_constantOffIcc hμ hsupp R.continuous),
      integral_const, probReal_univ, one_smul]
  exact hleft.symm.trans hright

private lemma integral_Icc_deriv_mul_sub_cdf {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b) (R : ℝ[X]) :
    ∫ x in Set.Icc a b, R.derivative.eval x * (μ x - ν x) =
      (∫ y, R.eval y ∂(measureOfCdf ν hν)) - ∫ y, R.eval y ∂(measureOfCdf μ hμ) := by
  rw [show (fun x ↦ R.derivative.eval x * (μ x - ν x)) =
      fun x ↦ R.derivative.eval x * μ x - R.derivative.eval x * ν x by ext x; ring,
    integral_sub (integrableOn_poly_mul_cdf hμ R.derivative)
      (integrableOn_poly_mul_cdf hν R.derivative),
    integral_Icc_deriv_mul_cdf hμ hμ_supp R, integral_Icc_deriv_mul_cdf hν hν_supp R]; ring

private noncomputable def polyAntideriv (r : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (r.natDegree + 1), C (r.coeff i / ((i : ℝ) + 1)) * X ^ (i + 1)

private lemma derivative_polyAntideriv (r : ℝ[X]) : (polyAntideriv r).derivative = r := by
  rw [polyAntideriv, map_sum]; conv_rhs => rw [r.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]; push_cast
  rw [div_mul_cancel₀ _ (by positivity : ((i : ℝ) + 1) ≠ 0)]

private lemma polyAntideriv_mem_degreeLE {r : ℝ[X]} {s : ℕ} (hr : r.natDegree + 1 ≤ s) :
    polyAntideriv r ∈ Polynomial.degreeLE ℝ s :=
  Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦
    (Polynomial.degree_C_mul_X_pow_le (i + 1) _).trans
      (WithBot.coe_le_coe.mpr (show i + 1 ≤ s by have := Finset.mem_range.mp hi; omega))))

private lemma exists_pos_on_Ico_of_rightContinuous {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousWithinAt f (Set.Ici x₀) x₀) (hpos : 0 < f x₀) :
    ∃ δ > 0, ∀ y ∈ Set.Ico x₀ (x₀ + δ), f x₀ / 2 < f y := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hf (f x₀ / 2) (half_pos hpos)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hfy := hclose hy.1
    (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2])
  rw [Real.dist_eq] at hfy; linarith [(abs_lt.mp hfy).1]

private lemma exists_mem_Ioo_pos_of_rightContinuous {g : ℝ → ℝ} {u c : ℝ} (huc : u < c)
    (hg : ContinuousWithinAt g (Set.Ici u) u) (hpos : 0 < g u) :
    ∃ w ∈ Set.Ioo u c, 0 < g w := by
  obtain ⟨δ, hδ, hclose⟩ := exists_pos_on_Ico_of_rightContinuous hg hpos
  let w := min (u + δ / 2) ((u + c) / 2); have huw : u < w := lt_min (by linarith) (by linarith)
  exact ⟨w, ⟨huw, (min_le_right _ _).trans_lt (by linarith)⟩,
    (half_pos hpos).trans (hclose w ⟨huw.le, (min_le_left _ _).trans_lt (by linarith)⟩)⟩

private lemma insert_signChange {γ : ℝ → ℝ} {a b : ℝ} {m : ℕ} {f : Fin m → ℝ}
    (hf_mono : StrictMono f) (hf_sc : ∀ j : Fin m, HasSignChangeOn γ a b (f j)) (k : Fin (m + 1))
    {z : ℝ} (hz_left : ∀ j : Fin m, (j : ℕ) < (k : ℕ) → f j < z)
    (hz_right : ∀ j : Fin m, (k : ℕ) ≤ (j : ℕ) → z < f j) (hz_sc : HasSignChangeOn γ a b z) :
    signChangeCountOn γ a b (m + 1) := by
  rw [signChangeCountOn_def]
  let f' : Fin (m + 1) → ℝ := fun i ↦ if _ : (i : ℕ) < (k : ℕ) then f ⟨i, by have := k.2; omega⟩
    else if _ : (i : ℕ) = (k : ℕ) then z else f ⟨(i : ℕ) - 1, by have := i.2; omega⟩
  refine ⟨f', fun i j hij ↦ ?_,
    fun i ↦ by dsimp only [f']; split_ifs <;> first | exact hf_sc _ | exact hz_sc⟩
  have hij_lt : (i : ℕ) < (j : ℕ) := hij; dsimp only [f']
  split_ifs with hi1 <;> first
    | omega | exact hf_mono (by change (i : ℕ) < (j : ℕ); exact hij_lt)
    | exact hz_left ⟨i, by have := k.2; omega⟩ hi1
    | exact hf_mono (by change (i : ℕ) < (j : ℕ) - 1; omega)
    | exact hz_right ⟨(j : ℕ) - 1, by have := j.2; omega⟩ (by simp; omega)
    | exact hf_mono (by change (i : ℕ) - 1 < (j : ℕ) - 1; omega)

/-- Karlin–Shapley sign-change theorem for distribution functions with matching moments:
if two CDFs `μ` and `ν` constant off `[a, b]` share moments up to degree `s`, then
`γ = μ - ν` is either identically zero or has at least `s` sign changes on `(a, b)`. -/
theorem karlin_shapley_moments_cdf {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b)
    {s : ℕ} (hmom : MomentsEqualUpTo μ ν s) :
    (∀ x, μ x - ν x = 0) ∨ signChangeCountOn (fun x ↦ μ x - ν x) a b s := by
  classical
  obtain ⟨hμ0, hμ1⟩ := (constantOffIcc_def μ a b).mp hμ_supp
  obtain ⟨hν0, hν1⟩ := (constantOffIcc_def ν a b).mp hν_supp
  let γ : ℝ → ℝ := fun x ↦ μ x - ν x
  have hγ_rc : ∀ x : ℝ, ContinuousWithinAt γ (Set.Ici x) x := fun x ↦
    (hμ.continuousWithinAt_Ici x).sub (hν.continuousWithinAt_Ici x)
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact Or.inr ((signChangeCountOn_def _ _ _ _).mpr ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩)
  rcases eq_or_lt_of_le (le_of_constantOffIcc hμ_supp) with rfl | hab_lt
  · exact Or.inl fun x ↦ (lt_or_ge x a).elim
      (fun h ↦ by simp [hμ0 x h, hν0 x h]) (fun h ↦ by simp [hμ1 x h, hν1 x h])
  by_cases hzero : ∀ x, γ x = 0
  · exact Or.inl hzero
  right; by_contra hnot_sc
  push Not at hzero; obtain ⟨x₀, hx₀⟩ := hzero
  have hx₀_Ico : x₀ ∈ Set.Ico a b :=
    ⟨by by_contra hlt; exact hx₀ (by dsimp only [γ]; rw [hμ0 x₀ (lt_of_not_ge hlt),
        hν0 x₀ (lt_of_not_ge hlt), sub_self]),
     by by_contra hge; exact hx₀ (by dsimp only [γ]; rw [hμ1 x₀ (le_of_not_gt hge),
        hν1 x₀ (le_of_not_gt hge), sub_self])⟩
  have hx₁_ex : ∃ x₁ ∈ Set.Ioo a b, γ x₁ ≠ 0 := by
    obtain ⟨x₁, hx₁, hmul⟩ := exists_mem_Ioo_pos_of_rightContinuous hx₀_Ico.2
      ((hγ_rc x₀).mul continuousWithinAt_const) (mul_self_pos.mpr hx₀)
    exact ⟨x₁, ⟨hx₀_Ico.1.trans_lt hx₁.1, hx₁.2⟩, left_ne_zero_of_mul hmul.ne'⟩
  let Snat : Finset ℕ := (Finset.range s).filter fun k ↦ signChangeCountOn γ a b k
  have h0_mem : 0 ∈ Snat := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_pos,
    (signChangeCountOn_def _ _ _ _).mpr ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  let m : ℕ := Snat.max' ⟨0, h0_mem⟩
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem Snat ⟨0, h0_mem⟩)
  have hm_lt : m < s := Finset.mem_range.mp hm_mem.1
  have hm_max : ¬ signChangeCountOn γ a b (m + 1) := fun hsucc ↦ by
    by_cases hlt : m + 1 < s
    · have := Finset.le_max' Snat (m + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hsucc⟩); omega
    · exact hnot_sc ((by omega : m + 1 = s) ▸ hsucc)
  obtain ⟨f, hf_mono, hf_sc⟩ := (signChangeCountOn_def _ _ _ _).mp hm_mem.2
  let t : Fin (m + 2) → ℝ := extGrid a b f
  have ht_mono := extGrid_strictMono hab_lt hf_mono
    fun j ↦ ((hasSignChangeOn_def _ _ _ _).mp (hf_sc j)).1
  have hno_opp : ∀ k : Fin (m + 1), ∀ u ∈ Set.Ioo (t k.castSucc) (t k.succ),
      ∀ v ∈ Set.Ioo (t k.castSucc) (t k.succ), 0 ≤ γ u * γ v := fun k u hu v hv ↦ by
    by_contra hneg; have hlt : γ u * γ v < 0 := lt_of_not_ge hneg
    obtain ⟨u', hu', v', hv', huv', hprod_neg⟩ : ∃ u' ∈ Set.Ioo (t k.castSucc) (t k.succ),
        ∃ v' ∈ Set.Ioo (t k.castSucc) (t k.succ), u' < v' ∧ γ u' * γ v' < 0 := by
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact ⟨u, hu, v, hv, huv, hlt⟩
      · exact absurd hlt (not_lt_of_ge (mul_self_nonneg (γ u)))
      · exact ⟨v, hv, u, hu, hvu, by rwa [mul_comm]⟩
    have hu'_ne : γ u' ≠ 0 := left_ne_zero_of_mul hprod_neg.ne
    let U : Set ℝ := {w : ℝ | u' < w ∧ γ w * γ u' < 0}
    have hU_ne : U.Nonempty := ⟨v', huv', by rwa [mul_comm]⟩
    have hz_le_v' : sInf U ≤ v' := csInf_le ⟨u', fun w hw ↦ hw.1.le⟩ ⟨huv', by rwa [mul_comm]⟩
    have hu'_lt_z : u' < sInf U := by
      obtain ⟨δ, hδ, hpos⟩ := exists_pos_on_Ico_of_rightContinuous
        ((hγ_rc u').mul continuousWithinAt_const) (mul_self_pos.mpr hu'_ne)
      have hle : u' + δ ≤ sInf U := le_csInf hU_ne fun w hw ↦ le_of_not_gt fun hlt_w ↦
        not_lt_of_gt (lt_trans (half_pos (mul_self_pos.mpr hu'_ne))
          (hpos w ⟨hw.1.le, hlt_w⟩)) hw.2
      linarith
    have ha_le := (extGrid_zero a b f).symm.trans_le (ht_mono.monotone (Fin.zero_le k.castSucc))
    have hle_b := (ht_mono.monotone (Fin.le_last k.succ)).trans_eq (extGrid_last a b f)
    exact hm_max (insert_signChange hf_mono hf_sc k
      (fun j hj ↦ (extGrid_mid a b f j).symm.trans_lt ((ht_mono.monotone
        (show (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 2)) ≤ k.castSucc by
          change (j : ℕ) + 1 ≤ (k : ℕ); omega)).trans_lt (hu'.1.trans hu'_lt_z)))
      (fun j hj ↦ ((hz_le_v'.trans_lt hv'.2).trans_le (ht_mono.monotone
        (show k.succ ≤ (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 2)) by
          change (k : ℕ) + 1 ≤ (j : ℕ) + 1; omega))).trans_eq (extGrid_mid a b f j))
      ((hasSignChangeOn_def _ _ _ _).mpr
        ⟨⟨ha_le.trans_lt (hu'.1.trans hu'_lt_z), (hz_le_v'.trans_lt hv'.2).trans_le hle_b⟩,
          u', ⟨ha_le.trans_lt hu'.1, hu'_lt_z⟩, hu'_ne, hU_ne, rfl⟩))
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ : ∃ y₀ ∈ Set.Ioo (t (0 : Fin (m + 1)).castSucc)
      (t (0 : Fin (m + 1)).succ), γ y₀ ≠ 0 := by
    have ht0 : t (0 : Fin (m + 1)).castSucc = a := extGrid_zero a b f
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [ht0, show t (0 : Fin (m + 1)).succ = b from
        (congrArg t (Fin.ext (by simp [hm0]) : (0 : Fin (m + 1)).succ = Fin.last (m + 1))).trans
          (extGrid_last a b f)]; exact hx₁_ex
    · obtain ⟨_, x', hx', hx'0, _, _⟩ := (hasSignChangeOn_def _ _ _ _).mp (hf_sc ⟨0, hm_pos⟩)
      exact ⟨x', by rwa [ht0, show t (0 : Fin (m + 1)).succ = f ⟨0, hm_pos⟩ from
        extGrid_mid a b f ⟨0, hm_pos⟩], hx'0⟩
  let σ : ℝ := if 0 < γ y₀ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_pos0 : 0 < σ * γ y₀ := by
    dsimp only [σ]; split_ifs with h <;>
      first | linarith | linarith [lt_of_le_of_ne (le_of_not_gt h) hy₀_ne]
  have hsq_mul : ∀ {c u v : ℝ}, c ^ 2 = 1 → (c * u) * (c * v) = u * v :=
    fun {c u v} h ↦ by linear_combination u * v * h
  have hsign_alt : ∀ k : Fin (m + 1),
      (∃ y ∈ Set.Ioo (t k.castSucc) (t k.succ), 0 < ((-1 : ℝ) ^ (k : ℕ) * σ) * γ y) ∧
      (∀ x ∈ Set.Ioo (t k.castSucc) (t k.succ), 0 ≤ ((-1 : ℝ) ^ (k : ℕ) * σ) * γ x) := fun k ↦ by
    induction k using Fin.induction with
    | zero =>
      refine ⟨⟨y₀, hy₀_mem, by simpa using hσ_pos0⟩, fun x hx ↦ ?_⟩
      simp only [Fin.val_zero, pow_zero, one_mul]
      exact nonneg_of_mul_nonneg_left
        (by rw [hsq_mul hσ_sq]; exact hno_opp 0 x hx y₀ hy₀_mem) hσ_pos0
    | succ j ih =>
      obtain ⟨⟨yj, hyj_mem, hyj_pos⟩, hle_j⟩ := ih
      set sj : ℝ := (-1 : ℝ) ^ (j : ℕ) * σ
      have hsj_sq : sj ^ 2 = 1 := by
        dsimp only [sj]; rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 2, pow_mul]; norm_num [hσ_sq]
      obtain ⟨_, x', hx', hx'0, hU_ne, hfj_inf⟩ := (hasSignChangeOn_def _ _ _ _).mp (hf_sc j)
      let Uj : Set ℝ := {u : ℝ | x' < u ∧ γ u * γ x' < 0}
      have hUj_bdd : BddBelow Uj := ⟨x', fun u hu ↦ hu.1.le⟩
      have hfj_eq : f j = t j.succ.castSucc := (extGrid_mid a b f j).symm
      obtain ⟨w, hw_mem, hw_neg⟩ : ∃ w ∈ Set.Ioo (t j.succ.castSucc) (t j.succ.succ),
          γ w * γ x' < 0 := by
        obtain ⟨u, hu_mem, hu_lt⟩ := exists_lt_of_csInf_lt hU_ne
          (by rw [← hfj_inf, hfj_eq]; exact ht_mono (Fin.castSucc_lt_succ (i := j.succ)))
        rcases eq_or_lt_of_le (by rw [← hfj_eq, hfj_inf]; exact csInf_le hUj_bdd hu_mem :
            t j.succ.castSucc ≤ u) with hEq | hLt
        · obtain ⟨w, hw, hpos⟩ := exists_mem_Ioo_pos_of_rightContinuous hu_lt
            (((hγ_rc u).mul continuousWithinAt_const).neg) (neg_pos.mpr hu_mem.2)
          dsimp only [Pi.neg_apply, Pi.mul_apply] at hpos
          exact ⟨w, ⟨hEq ▸ hw.1, hw.2⟩, by linarith⟩
        · exact ⟨u, ⟨hLt, hu_lt⟩, hu_mem.2⟩
      have hx'_pos : 0 < sj * γ x' := lt_of_le_of_ne (by
        rcases lt_or_ge (t j.castSucc.castSucc) x' with hgt | hle
        · exact hle_j x' ⟨hgt, hfj_eq ▸ hx'.2⟩
        · refine nonneg_of_mul_nonneg_right ?_ hyj_pos
          change 0 ≤ (sj * γ yj) * (sj * γ x'); rw [hsq_mul hsj_sq]
          exact le_of_not_gt fun hlt ↦ notMem_of_lt_csInf
            (by rw [← hfj_inf, hfj_eq]; exact hyj_mem.2) hUj_bdd ⟨hle.trans_lt hyj_mem.1, hlt⟩)
        (mul_ne_zero (fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hsj_sq; exact zero_ne_one hsj_sq)
          hx'0).symm
      have hw_pos : 0 < (-sj) * γ w := pos_of_mul_pos_left (by
        rw [show ((-sj) * γ w) * (sj * γ x') = sj ^ 2 * (-(γ w * γ x')) by ring, hsj_sq, one_mul]
        exact neg_pos.mpr hw_neg) hx'_pos.le
      rw [show (-1 : ℝ) ^ (j.succ : ℕ) * σ = -sj by simp only [Fin.val_succ, pow_succ, sj]; ring]
      refine ⟨⟨w, hw_mem, hw_pos⟩, fun x hx ↦ nonneg_of_mul_nonneg_left ?_ hw_pos⟩
      rw [hsq_mul (show (-sj) ^ 2 = 1 by linarith)]; exact hno_opp j.succ x hx w hw_mem
  let r : ℝ[X] := C (σ * (-1 : ℝ) ^ m) * ∏ j : Fin m, (X - C (f j))
  have hr_deg : r.natDegree ≤ m := natDegree_mul_le.trans
    (by rw [natDegree_C, zero_add]; exact (natDegree_prod_le _ _).trans (by simp))
  have hr_sign_on : ∀ k : Fin (m + 1), ∀ x ∈ Set.Ioo (t k.castSucc) (t k.succ),
      ∃ P > 0, r.eval x = ((-1 : ℝ) ^ (k : ℕ) * σ) * P := fun k x hx ↦ by
    let P : ℝ := ∏ j : Fin m, if (j : ℕ) < (k : ℕ) then x - f j else f j - x
    refine ⟨P, Finset.prod_pos fun j _ ↦ by
      split_ifs with hjk
      · linarith [hx.1, (extGrid_mid a b f j).symm.trans_le (ht_mono.monotone
          (show (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 2)) ≤ k.castSucc by
            change (j : ℕ) + 1 ≤ (k : ℕ); omega))]
      · linarith [hx.2, (ht_mono.monotone (show k.succ ≤ (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 2)) by
          change (k : ℕ) + 1 ≤ (j : ℕ) + 1; omega)).trans_eq (extGrid_mid a b f j)], ?_⟩
    have hcard : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < (k : ℕ)).card = (k : ℕ) :=
      (Finset.card_bij (t := (Finset.univ : Finset (Fin (k : ℕ))))
        (fun (j : Fin m) hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k)) h))
        (fun i _ ↦ ⟨⟨i.1, by have := i.2; have := k.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)).trans (Finset.card_fin (k : ℕ))
    have hprod_eq : (-1 : ℝ) ^ m * ∏ j : Fin m, (x - f j) = (-1 : ℝ) ^ (k : ℕ) * P := by
      rw [show (-1 : ℝ) ^ m = ∏ _ : Fin m, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib,
        ← hcard, ← Finset.prod_const,
        show (∏ _j ∈ Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < (k : ℕ), (-1 : ℝ)) * P =
          (∏ j : Fin m, if (j : ℕ) < (k : ℕ) then (-1 : ℝ) else 1) * P by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one], ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> ring
    simp only [r, eval_mul, eval_C, eval_prod, eval_sub, eval_X]; rw [mul_assoc, hprod_eq]; ring
  have hr_nonneg_Ioo : ∀ x ∈ Set.Ioo a b, 0 ≤ r.eval x * γ x := fun x hx ↦ by
    obtain ⟨k, hk_Ico⟩ := exists_subinterval_of_mem_Ico (extGrid_zero a b f) (extGrid_last a b f)
      ⟨hx.1.le, hx.2⟩
    rcases eq_or_lt_of_le hk_Ico.1 with heq | hlt
    · rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk_pos
      · exact absurd ((extGrid_zero a b f).symm.trans (by rwa [show k = 0 from Fin.ext hk0] at heq))
          hx.1.ne
      · let j₀ : Fin m := ⟨(k : ℕ) - 1, by have := k.2; omega⟩
        have hfx : f j₀ = x := by
          rw [← extGrid_mid a b f j₀]; convert heq using 2; ext; simp [j₀]; omega
        rw [show r.eval x = 0 by
          simp only [r, eval_mul, eval_prod, ← hfx]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp), mul_zero], zero_mul]
    · obtain ⟨P, hP_pos, hrx⟩ := hr_sign_on k x ⟨hlt, hk_Ico.2⟩
      rw [hrx, mul_assoc, mul_comm P, ← mul_assoc]
      exact mul_nonneg ((hsign_alt k).2 x ⟨hlt, hk_Ico.2⟩) hP_pos.le
  have hint_pos : 0 < ∫ x in Set.Icc a b, r.eval x * γ x := by
    obtain ⟨P₀, hP₀_pos, hr_y₀⟩ := hr_sign_on 0 y₀ hy₀_mem
    have hval_pos : 0 < r.eval y₀ * γ y₀ := by
      rw [hr_y₀, show ((-1 : ℝ) ^ ((0 : Fin (m + 1)) : ℕ) * σ) * P₀ * γ y₀ =
        P₀ * (σ * γ y₀) by simp; ring]; exact mul_pos hP₀_pos hσ_pos0
    obtain ⟨δ, hδ, hclose⟩ := exists_pos_on_Ico_of_rightContinuous
      (r.continuous.continuousWithinAt.mul (hγ_rc y₀)) hval_pos
    have hy₀_lt_b : y₀ < b :=
      hy₀_mem.2.trans_le ((ht_mono.monotone (Fin.le_last _)).trans_eq (extGrid_last a b f))
    let δ' := min (δ / 2) ((b - y₀) / 2)
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
    have hsub : Set.Icc y₀ (y₀ + δ') ⊆ Set.Ioo a b := fun x hx ↦
      ⟨(extGrid_zero a b f).symm.trans_lt (hy₀_mem.1.trans_le hx.1),
        hx.2.trans_lt (by linarith [min_le_right (δ / 2) ((b - y₀) / 2)])⟩
    have hint_Ioo : IntegrableOn (fun x ↦ r.eval x * γ x) (Set.Ioo a b) volume :=
      (show (fun x ↦ r.eval x * γ x) = fun x ↦ r.eval x * μ x - r.eval x * ν x by
        ext x; dsimp only [γ]; ring) ▸ ((integrableOn_poly_mul_cdf hμ r).sub
        (integrableOn_poly_mul_cdf hν r)).mono_set Set.Ioo_subset_Icc_self
    rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
    exact (show 0 < ∫ x in Set.Icc y₀ (y₀ + δ'), (r.eval y₀ * γ y₀) / 2 by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
        show y₀ + δ' - y₀ = δ' by ring]; exact mul_pos hδ'_pos (half_pos hval_pos)).trans_le
      ((setIntegral_mono_on (integrableOn_const (C := (r.eval y₀ * γ y₀) / 2)
          (hs := measure_Icc_lt_top.ne)) (hint_Ioo.mono_set hsub) measurableSet_Icc fun x hx ↦
        (hclose x ⟨hx.1,
          hx.2.trans_lt (by linarith [min_le_left (δ / 2) ((b - y₀) / 2)])⟩).le).trans
        (setIntegral_mono_set hint_Ioo
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hr_nonneg_Ioo))
          (ae_of_all _ hsub)))
  have hint_zero : ∫ x in Set.Icc a b, r.eval x * γ x = 0 := by
    rw [← derivative_polyAntideriv r,
      integral_Icc_deriv_mul_sub_cdf hμ hν hμ_supp hν_supp (polyAntideriv r)]
    linarith [((momentsEqualUpTo_iff hμ hν s).mp hmom (polyAntideriv r)
      (polyAntideriv_mem_degreeLE (by omega))).2.2]
  linarith

end KarlinShapley

/-! ### 2. Gaussian Quadrature Support, Interlacing, and A Posteriori Bounds -/

section GaussQuadInterlacingAndApost

/-- Any $k$-point Gaussian quadrature rule has at least one node ($1 \le k$). -/
theorem IsGaussQuadRuleWith.one_le {μ : ℝ → ℝ} {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) : 1 ≤ k :=
  ((isGaussQuadRuleWith_def μ k θ d ν).mp h).1

private def extWeight {k : ℕ} (d : Fin k → ℝ) (i : Fin (k + 2)) : ℝ :=
  if _ : (i : ℕ) = 0 then 0 else if _ : (i : ℕ) ≤ k then d ⟨(i : ℕ) - 1, by omega⟩ else 0

private lemma measureOfCdf_congr_eq {μ₁ μ₂ : ℝ → ℝ} (h₁ : IsCdf μ₁) (h₂ : IsCdf μ₂)
    (h : μ₁ = μ₂) : measureOfCdf μ₁ h₁ = measureOfCdf μ₂ h₂ := by subst h; rfl

private lemma sum_weights_eq_one_of_isGaussQuadRuleWith {μ : ℝ → ℝ} {k : ℕ} {θ d : Fin k → ℝ}
    {ν : ℝ → ℝ} (h : IsGaussQuadRuleWith μ k θ d ν) : ∑ j : Fin k, d j = 1 := by
  obtain ⟨_, _, _, hν_eq, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  exact tendsto_nhds_unique ((tendsto_stepCdf_atTop_sum θ d).congr fun x ↦ (hν_eq x).symm)
    hmom.isCdf_right.tendsto_atTop

private lemma integral_poly_of_isGaussQuadRuleWith {μ : ℝ → ℝ} (hμ : IsCdf μ) {k : ℕ}
    {θ d : Fin k → ℝ} {ν : ℝ → ℝ} (h : IsGaussQuadRuleWith μ k θ d ν)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2 * k - 1) :
    ∫ x, P.eval x ∂(measureOfCdf μ hμ) = ∑ j : Fin k, d j * P.eval (θ j) := by
  obtain ⟨_, _, hd_nn, hν_eq, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  have hsum := sum_weights_eq_one_of_isGaussQuadRuleWith h
  rw [((momentsEqualUpTo_iff hμ hmom.isCdf_right (2 * k - 1)).mp hmom P
      (Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hP))).2.2,
    ← measureOfCdf_congr_eq (isCdf_stepCdf θ hd_nn hsum) hmom.isCdf_right (funext hν_eq).symm,
    integral_measureOfCdf_stepCdf θ hd_nn hsum]

private lemma eq_of_support_subset_finset {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {k : ℕ} (hk : 1 ≤ k) {S : Finset ℝ} (hcard : S.card ≤ k)
    (hmom : MomentsEqualUpTo μ ν (2 * k - 1))
    (hμS : measureOfCdf μ hμ (S : Set ℝ)ᶜ = 0)
    (hνS : measureOfCdf ν hν (S : Set ℝ)ᶜ = 0) : μ = ν := by
  classical
  let Mμ := measureOfCdf μ hμ; let Mν := measureOfCdf ν hν
  have : IsProbabilityMeasure Mμ := isProbabilityMeasure_measureOfCdf μ hμ
  have : IsProbabilityMeasure Mν := isProbabilityMeasure_measureOfCdf ν hν
  have hint_finset : ∀ (M : Measure ℝ) [IsFiniteMeasure M], M (S : Set ℝ)ᶜ = 0 →
      ∀ f : ℝ → ℝ, ∫ x, f x ∂M = ∑ y ∈ S, M.real {y} * f y := fun M _ hMS f ↦ by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hMS),
      show (S : Set ℝ) = ⋃ y ∈ S, ({y} : Set ℝ) by ext x; simp]
    rw [MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_singleton _)
      (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun y _ ↦ by
        rw [IntegrableOn, Measure.restrict_singleton]
        exact (integrable_dirac (by simp)).smul_measure (measure_ne_top M {y}))]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, Measure.real_def,
        smul_eq_mul]
  have hsingle : ∀ z ∈ S, Mμ.real {z} = Mν.real {z} := fun z hz ↦ by
    let Q : ℝ[X] := ∏ y ∈ S.erase z, (X - C y)
    have hQ_deg : Q.natDegree ≤ 2 * k - 1 := by
      have : Q.natDegree ≤ (S.erase z).card := (natDegree_prod_le _ _).trans (by simp)
      have := Finset.card_erase_le (s := S) (a := z); omega
    have hQ0 : ∀ y ∈ S.erase z, Q.eval y = 0 := fun y hy ↦ by
      rw [eval_prod]; exact Finset.prod_eq_zero hy (by simp)
    have heq := ((momentsEqualUpTo_iff hμ hν (2 * k - 1)).mp hmom Q
      (Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hQ_deg))).2.2
    rw [hint_finset Mμ hμS, hint_finset Mν hνS,
      ← Finset.add_sum_erase S (fun y ↦ Mμ.real {y} * Q.eval y) hz,
      ← Finset.add_sum_erase S (fun y ↦ Mν.real {y} * Q.eval y) hz,
      Finset.sum_eq_zero (fun y hy ↦ by rw [hQ0 y hy, mul_zero]),
      Finset.sum_eq_zero (fun y hy ↦ by rw [hQ0 y hy, mul_zero]), add_zero, add_zero] at heq
    exact mul_right_cancel₀ (by
      rw [eval_prod, Finset.prod_ne_zero_iff]; exact fun y hy ↦ by
        simp only [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
      heq
  ext x
  have hreal_Iic : ∀ (η : ℝ → ℝ) (hη : IsCdf η), measureOfCdf η hη (S : Set ℝ)ᶜ = 0 →
      η x = ∑ y ∈ S, (measureOfCdf η hη).real {y} * if y ≤ x then 1 else 0 := fun η hη hηS ↦ by
    have : IsProbabilityMeasure (measureOfCdf η hη) := isProbabilityMeasure_measureOfCdf η hη
    have h1 := hint_finset (measureOfCdf η hη) hηS (fun y ↦ if y ≤ x then (1 : ℝ) else 0)
    rwa [show (fun y : ℝ ↦ if y ≤ x then (1 : ℝ) else 0) = (Set.Iic x).indicator (fun _ ↦ 1) by
        ext y; simp [Set.indicator_apply], integral_indicator measurableSet_Iic, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def, measureOfCdf_Iic η hη x,
      ENNReal.toReal_ofReal (hη.nonneg x)] at h1
  rw [hreal_Iic μ hμ hμS, hreal_Iic ν hν hνS]
  exact Finset.sum_congr rfl fun y hy ↦ by rw [hsingle y hy]

private lemma gaussQuad_linear_pos_of_ne {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) (hne : μ ≠ ν) (hd_pos : ∀ j : Fin k, 0 < d j)
    (hθ_inj : Function.Injective θ)
    (hνS : measureOfCdf ν ((isGaussQuadRuleWith_def _ _ _ _ _).mp h).2.2.2.2.isCdf_right
      ((Finset.univ.image θ : Finset ℝ) : Set ℝ)ᶜ = 0)
    (j₀ : Fin k) (L : ℝ[X]) (hL_deg : L.natDegree ≤ 1)
    (hL_nn : ∀ x ∈ Set.Icc a b, 0 ≤ L.eval x)
    (hL_root : ∀ x, L.eval x = 0 → L.eval (θ j₀) = 0 → x = θ j₀) : 0 < L.eval (θ j₀) := by
  classical
  obtain ⟨hk, _, _, _, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  by_contra hle; let P : ℝ[X] := L * ∏ j ∈ Finset.univ.erase j₀, (X - C (θ j)) ^ 2
  have hP_deg : P.natDegree ≤ 2 * k - 1 := by
    have h1 : (∏ j ∈ Finset.univ.erase j₀, (X - C (θ j)) ^ 2).natDegree ≤ (k - 1) * 2 :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun _ _ ↦
        natDegree_pow_le.trans (by simp)).trans_eq (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, smul_eq_mul]))
    exact natDegree_mul_le.trans (by omega)
  have hP_ae_nn : 0 ≤ᵐ[measureOfCdf μ hμ] fun x ↦ P.eval x := by
    filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with x hx
    simp only [P, eval_mul, eval_prod]
    exact mul_nonneg (hL_nn x hx) (Finset.prod_nonneg fun _ _ ↦ by simp [sq_nonneg])
  have hInt_eq : ∫ x, P.eval x ∂(measureOfCdf μ hμ) = d j₀ * P.eval (θ j₀) := by
    rw [integral_poly_of_isGaussQuadRuleWith hμ h hP_deg,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ d j * P.eval (θ j)) (Finset.mem_univ j₀),
      add_eq_left]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp only [P, eval_mul, eval_prod]; rw [Finset.prod_eq_zero hj (by simp), mul_zero, mul_zero]
  rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt | heq
  · have hP_neg : P.eval (θ j₀) < 0 := by
      simp only [P, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos hlt (Finset.prod_pos fun j hj ↦
        sq_pos_of_ne_zero (sub_ne_zero.mpr (hθ_inj.ne (Finset.mem_erase.mp hj).1.symm)))
    linarith [integral_nonneg_of_ae hP_ae_nn, mul_neg_of_pos_of_neg (hd_pos j₀) hP_neg]
  · rw [show P.eval (θ j₀) = 0 by simp [P, heq], mul_zero] at hInt_eq
    have hP_ae0 := (integral_eq_zero_iff_of_nonneg_ae hP_ae_nn
      (integrable_of_continuous_of_constantOffIcc hμ hμ_supp P.continuous)).mp hInt_eq
    exact hne (eq_of_support_subset_finset hμ hmom.isCdf_right hk
      (Finset.card_image_le.trans_eq (Fintype.card_fin k)) hmom (ae_iff.mp (by
        filter_upwards [hP_ae0] with x hx; change P.eval x = 0 at hx
        simp only [P, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
          Finset.prod_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
          sub_eq_zero] at hx
        rw [Finset.mem_coe, Finset.mem_image]
        rcases hx with hLx | ⟨j, _, rfl⟩
        · exact ⟨j₀, Finset.mem_univ _, (hL_root x hLx heq).symm⟩
        · exact ⟨j, Finset.mem_univ _, rfl⟩)) hνS)

private lemma gaussQuad_strict_of_ne {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) (hne : μ ≠ ν) :
    (∀ j : Fin k, 0 < d j) ∧ StrictMono θ ∧ ∀ j : Fin k, θ j ∈ Set.Ioo a b := by
  classical
  obtain ⟨hk, hθ_mono, hd_nn, hν_eq, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  have hν : IsCdf ν := hmom.isCdf_right
  have hsum := sum_weights_eq_one_of_isGaussQuadRuleWith h
  let S : Finset ℝ := (Finset.univ.filter fun j : Fin k ↦ d j ≠ 0).image θ
  have hνS : measureOfCdf ν hν (S : Set ℝ)ᶜ = 0 := by
    rw [← measureOfCdf_congr_eq (isCdf_stepCdf θ hd_nn hsum) hν (funext hν_eq).symm,
      measureOfCdf_stepCdf_eq θ hd_nn hsum,
      Measure.sum_apply _ (Finset.finite_toSet S).measurableSet.compl, tsum_fintype]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hdj : d j = 0
    · simp [hdj]
    · rw [smul_apply, Measure.dirac_apply' _ (Finset.finite_toSet S).measurableSet.compl,
        Set.indicator_of_notMem (not_not.mpr (Finset.mem_image_of_mem θ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩))), smul_zero]
  have hScard_le : S.card ≤ k :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k))
  have hScard_eq : S.card = k := by
    by_contra hlt_ne; have hlt : S.card < k := lt_of_le_of_ne hScard_le hlt_ne
    let P : ℝ[X] := ∏ z ∈ S, (X - C z) ^ 2
    have hP_deg : P.natDegree ≤ 2 * k - 1 := by
      have : P.natDegree ≤ S.card * 2 := (natDegree_prod_le _ _).trans
        ((Finset.sum_le_card_nsmul S _ 2 fun _ _ ↦ natDegree_pow_le.trans (by simp)).trans_eq
          (smul_eq_mul _ _))
      omega
    have hP_int0 : ∫ x, P.eval x ∂(measureOfCdf μ hμ) = 0 := by
      rw [integral_poly_of_isGaussQuadRuleWith hμ h hP_deg]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hdj : d j = 0
      · rw [hdj, zero_mul]
      · rw [eval_prod, Finset.prod_eq_zero
          (Finset.mem_image_of_mem θ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩)) (by simp),
          mul_zero]
    have hP_ae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ by
        rw [eval_prod]; exact Finset.prod_nonneg fun _ _ ↦ by simp [sq_nonneg])
      (integrable_of_continuous_of_constantOffIcc hμ hμ_supp P.continuous)).mp hP_int0
    exact hne (eq_of_support_subset_finset hμ hν hk hScard_le hmom (ae_iff.mp (by
      filter_upwards [hP_ae0] with x hx
      change P.eval x = 0 at hx; rw [eval_prod, Finset.prod_eq_zero_iff] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      simp only [eval_pow, eval_sub, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, pow_eq_zero_iff, sub_eq_zero] at hzx
      exact Finset.mem_coe.mpr (hzx ▸ hz))) hνS)
  have hd_pos : ∀ j : Fin k, 0 < d j := fun j ↦ lt_of_le_of_ne (hd_nn j) (Finset.mem_filter.mp
    ((Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [Finset.card_fin]; exact hScard_eq.symm.trans_le Finset.card_image_le)) ▸
      Finset.mem_univ j)).2.symm
  have hS_eq : S = Finset.univ.image θ := by dsimp only [S]; congr 1; ext j; simp [(hd_pos j).ne']
  have hθ_inj : Function.Injective θ := fun i j hij ↦
    Finset.injOn_of_card_image_eq (by rw [← hS_eq, hScard_eq, Finset.card_fin])
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have ha_lt : a < θ ⟨0, hk⟩ := by
    have h0 := gaussQuad_linear_pos_of_ne hμ hμ_supp h hne hd_pos hθ_inj (hS_eq ▸ hνS)
      ⟨0, hk⟩ (X - C a) (by simp) (fun x hx ↦ by simp [sub_nonneg.mpr hx.1])
      (fun x hx hθ0 ↦ by simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hx hθ0; linarith)
    simp only [eval_sub, eval_X, eval_C] at h0; linarith
  have hlt_b : θ ⟨k - 1, by omega⟩ < b := by
    have h0 := gaussQuad_linear_pos_of_ne hμ hμ_supp h hne hd_pos hθ_inj (hS_eq ▸ hνS)
      ⟨k - 1, by omega⟩ (C b - X) ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
      (fun x hx ↦ by simp [sub_nonneg.mpr hx.2])
      (fun x hx hθ1 ↦ by simp only [eval_sub, eval_C, eval_X, sub_eq_zero] at hx hθ1; linarith)
    simp only [eval_sub, eval_C, eval_X] at h0; linarith
  exact ⟨hd_pos, hθ_mono.strictMono_of_injective hθ_inj, fun j ↦
    ⟨ha_lt.trans_le (hθ_mono (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le _)),
     (hθ_mono (show j ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt j.2)).trans_lt hlt_b⟩⟩

/-- Every $k$-point Gaussian quadrature rule for a CDF constant off `[a, b]` is itself constant
off `[a, b]`. -/
theorem constantOffIcc_of_isGaussQuadRuleWith {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) : ConstantOffIcc ν a b := by
  by_cases heq : μ = ν
  · exact heq ▸ hμ_supp
  · obtain ⟨_, _, _, hν_eq, _⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
    obtain ⟨_, _, hθ_mem⟩ := gaussQuad_strict_of_ne hμ hμ_supp h heq
    rw [constantOffIcc_def]; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hν_eq x, stepCdf_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [not_le_of_gt (hx.trans (hθ_mem j).1)]
    · rw [hν_eq x, stepCdf_apply]
      exact (Finset.sum_congr rfl fun j _ ↦ by simp [(hθ_mem j).2.le.trans hx]).trans
        (sum_weights_eq_one_of_isGaussQuadRuleWith h)

private lemma pos_weight_node_mem_Icc {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) {j : Fin k} (hdj : 0 < d j) : θ j ∈ Set.Icc a b := by
  obtain ⟨_, _, hd_nn, hν_eq, _⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  obtain ⟨hν0, hν1⟩ :=
    (constantOffIcc_def ν a b).mp (constantOffIcc_of_isGaussQuadRuleWith hμ hμ_supp h)
  refine ⟨le_of_not_gt fun hlt ↦ ?_, le_of_not_gt fun hgt ↦ ?_⟩
  · have h0 := hν0 (θ j) hlt; rw [hν_eq, stepCdf_apply] at h0
    linarith [show d j ≤ ∑ i : Fin k, d i * if θ i ≤ θ j then 1 else 0 by
      simpa using Finset.single_le_sum (f := fun i : Fin k ↦ d i * if θ i ≤ θ j then 1 else 0)
        (fun i _ ↦ mul_nonneg (hd_nn i) (by split_ifs <;> norm_num)) (Finset.mem_univ j)]
  · have h1 := hν1 b le_rfl; rw [hν_eq, stepCdf_apply] at h1
    have hle : ∑ i : Fin k, d i * (if θ i ≤ b then 1 else 0) ≤ (∑ i : Fin k, d i) - d j := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ d i * if θ i ≤ b then 1 else 0)
          (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ j),
        show d j * (if θ j ≤ b then 1 else 0) = 0 by simp [not_le_of_gt hgt],
        zero_add, add_sub_cancel_left]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hd_nn i) (by split_ifs <;> norm_num)
    linarith [sum_weights_eq_one_of_isGaussQuadRuleWith h]

private lemma strictMono_fin_self_eq_id {m : ℕ} {g : Fin m → Fin m} (hg : StrictMono g) :
    ∀ i : Fin m, g i = i := by
  have hge : ∀ i : Fin m, (i : ℕ) ≤ (g i : ℕ) := fun ⟨val, hlt⟩ ↦ by
    induction val with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have h1 : v ≤ (g ⟨v, by omega⟩ : ℕ) := ih (by omega)
      have h2 : (g ⟨v, by omega⟩ : ℕ) < (g ⟨v + 1, hlt⟩ : ℕ) :=
        hg (show (⟨v, by omega⟩ : Fin m) < ⟨v + 1, hlt⟩ from Nat.lt_succ_self v)
      change v + 1 ≤ (g ⟨v + 1, hlt⟩ : ℕ); omega
  have hsum : ∑ i : Fin m, (g i : ℕ) = ∑ i : Fin m, (i : ℕ) :=
    Fintype.sum_equiv (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg.injective))
      (fun i ↦ (g i : ℕ)) (fun i ↦ (i : ℕ)) fun _ ↦ rfl
  exact fun i ↦ Fin.ext
    ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hge j)).mp hsum.symm i (Finset.mem_univ i)).symm

private lemma envelope_eval_on_subinterval {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} {θ d : Fin k → ℝ}
    (hθ_strict : StrictMono θ) (hθ_mem : ∀ j : Fin k, θ j ∈ Set.Ioo a b) (j : Fin (k + 1))
    {x : ℝ} (hx : x ∈ Set.Ico (extGrid a b θ j.castSucc) (extGrid a b θ j.succ)) :
    stepCdf θ d x = (∑ r : Fin k, if (r : ℕ) < (j : ℕ) then d r else 0) ∧
    gaussQuadLowerRules θ d x = (∑ r : Fin k, if (r : ℕ) + 1 < (j : ℕ) then d r else 0) ∧
    gaussQuadUpperRules hk θ d x = (∑ r : Fin k, if (r : ℕ) ≤ (j : ℕ) then d r else 0) := by
  have ht_strict : StrictMono (extGrid a b θ) :=
    extGrid_strictMono ((hθ_mem ⟨0, hk⟩).1.trans (hθ_mem ⟨0, hk⟩).2) hθ_strict hθ_mem
  have hcmp : ∀ r : Fin k, θ r ≤ x ↔ (r : ℕ) < (j : ℕ) := fun r ↦ by
    rw [← extGrid_mid a b θ r]
    refine ⟨fun hle ↦ lt_of_not_ge fun hge ↦ ?_, fun hlt ↦ (ht_strict.monotone
      (show (⟨(r : ℕ) + 1, by omega⟩ : Fin (k + 2)) ≤ j.castSucc by
        change (r : ℕ) + 1 ≤ (j : ℕ); omega)).trans hx.1⟩
    linarith [hx.2, ht_strict.monotone (show j.succ ≤ ⟨(r : ℕ) + 1, by omega⟩ by
      change (j : ℕ) + 1 ≤ (r : ℕ) + 1; omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  refine ⟨?_, ?_, ?_⟩
  · rw [stepCdf_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [hcmp r]; split_ifs <;> simp
  · rw [gaussQuadLowerRules_def, Fin.sum_univ_castSucc]
    simp only [show ¬ (Fin.last m : ℕ) + 1 < (j : ℕ) by simp; have := j.2; omega, ↓reduceIte,
      add_zero]
    exact Finset.sum_congr rfl fun r _ ↦ by
      change d r.castSucc * (if θ r.succ ≤ x then 1 else 0) = _
      simp only [hcmp r.succ, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> simp
  · rw [gaussQuadUpperRules_def, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by
      change d r.succ * (if θ r.castSucc ≤ x then 1 else 0) = _
      simp only [show θ r.castSucc ≤ x ↔ (r.succ : ℕ) ≤ (j : ℕ) by
        rw [hcmp r.castSucc]; simp only [Fin.val_castSucc, Fin.val_succ]; omega]
      split_ifs <;> simp

private lemma signChange_on_monotoneOn_Ico {γ : ℝ → ℝ} {a b c d y : ℝ}
    (hγ_mono : MonotoneOn γ (Set.Ico c d)) (hy : y ∈ Set.Ioo c d)
    (hy_sc : HasSignChangeOn γ a b y) :
    γ c ≤ 0 ∧ (∀ t ∈ Set.Ioo y d, 0 < γ t) ∧ ∀ y₂ ∈ Set.Ioo y d, ¬ HasSignChangeOn γ a b y₂ := by
  obtain ⟨_, x', hx', _, hU_ne, hy_inf⟩ := (hasSignChangeOn_def _ _ _ _).mp hy_sc
  have hU_bdd : BddBelow {t : ℝ | x' < t ∧ γ t * γ x' < 0} := ⟨x', fun t ht ↦ ht.1.le⟩
  obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hU_ne (hy_inf ▸ hy.2)
  have ht₁_mem : t₁ ∈ Set.Ico c d := ⟨hy.1.le.trans (hy_inf ▸ csInf_le hU_bdd ht₁), ht₁_lt⟩
  have hx'_neg : γ x' < 0 := lt_of_not_ge fun hnn ↦ by
    have hx'_pos : 0 < γ x' := lt_of_le_of_ne hnn (right_ne_zero_of_mul ht₁.2.ne).symm
    have hx'_lt : x' < c := lt_of_not_ge fun hge ↦ by
      linarith [hγ_mono ⟨hge, hx'.2.trans hy.2⟩ ht₁_mem ht₁.1.le,
        neg_of_mul_neg_left ht₁.2 hx'_pos.le]
    linarith [hy.1, hy_inf ▸ csInf_le hU_bdd ⟨hx'_lt, mul_neg_of_neg_of_pos
      ((hγ_mono ⟨le_rfl, hy.1.trans hy.2⟩ ht₁_mem ht₁_mem.1).trans_lt
        (neg_of_mul_neg_left ht₁.2 hx'_pos.le)) hx'_pos⟩]
  have hpos_right : ∀ t ∈ Set.Ioo y d, 0 < γ t := fun t ht ↦ by
    obtain ⟨t', ht', ht'_lt⟩ := exists_lt_of_csInf_lt hU_ne (hy_inf ▸ ht.1)
    exact (pos_of_mul_neg_left ht'.2 hx'_neg.le).trans_le
      (hγ_mono ⟨hy.1.le.trans (hy_inf ▸ csInf_le hU_bdd ht'), ht'_lt.trans ht.2⟩
        ⟨hy.1.le.trans ht.1.le, ht.2⟩ ht'_lt.le)
  refine ⟨?_, hpos_right, fun y₂ hy₂ hy₂_sc ↦ ?_⟩
  · rcases le_or_gt c x' with hle | hlt
    · exact (hγ_mono ⟨le_rfl, hy.1.trans hy.2⟩ ⟨hle, hx'.2.trans hy.2⟩ hle).trans hx'_neg.le
    · exact nonpos_of_mul_nonneg_right (le_of_not_gt fun hlt' ↦
        notMem_of_lt_csInf (hy_inf ▸ hy.1) hU_bdd ⟨hlt, by rwa [mul_comm]⟩) hx'_neg
  · obtain ⟨_, x₂', hx₂', _, hU₂_ne, hy₂_inf⟩ := (hasSignChangeOn_def _ _ _ _).mp hy₂_sc
    have hU₂_bdd : BddBelow {t : ℝ | x₂' < t ∧ γ t * γ x₂' < 0} := ⟨x₂', fun t ht ↦ ht.1.le⟩
    obtain ⟨t₂, ht₂, ht₂_lt⟩ := exists_lt_of_csInf_lt hU₂_ne (hy₂_inf ▸ hy₂.2)
    have hx₂'_neg : γ x₂' < 0 := neg_of_mul_neg_right ht₂.2
      (hpos_right t₂ ⟨hy₂.1.trans_le (hy₂_inf ▸ csInf_le hU₂_bdd ht₂), ht₂_lt⟩).le
    have ht₀_pos : 0 < γ ((y + y₂) / 2) :=
      hpos_right ((y + y₂) / 2) ⟨by linarith [hy₂.1], by linarith [hy₂.1, hy₂.2]⟩
    have hx₂'_lt : x₂' < (y + y₂) / 2 := lt_of_not_ge fun hge ↦ by
      linarith [hγ_mono ⟨by linarith [hy.1, hy₂.1], by linarith [hy₂.1, hy₂.2]⟩
        ⟨by linarith [hy.1, hy₂.1, hge], hx₂'.2.trans hy₂.2⟩ hge]
    linarith [hy₂.1, hy₂_inf ▸ csInf_le hU₂_bdd ⟨hx₂'_lt, mul_neg_of_pos_of_neg ht₀_pos hx₂'_neg⟩]

/-- Gaussian quadrature interlacing theorem: any CDF `μ` constant off `[a, b]` is pointwise
sandwiched on `[a, b]` between the lower and upper envelopes `gaussQuadLowerRules` and
`gaussQuadUpperRules` of its $k$-point Gaussian quadrature rule. -/
theorem gaussQuad_interlace {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) :
    ∀ x ∈ Set.Icc a b,
      gaussQuadLowerRules θ d x ≤ μ x ∧ μ x ≤ gaussQuadUpperRules h.one_le θ d x := by
  classical
  obtain ⟨hk, hθ_mono, hd_nn, hν_eq, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  by_cases heq : μ = ν
  · intro x _; change gaussQuadLowerRules θ d x ≤ μ x ∧ μ x ≤ gaussQuadUpperRules hk θ d x
    rw [heq, hν_eq x]; exact ⟨gaussQuadLowerRules_le_stepCdf hθ_mono hd_nn x,
      stepCdf_le_gaussQuadUpperRules hk hθ_mono hd_nn x⟩
  · have hsum := sum_weights_eq_one_of_isGaussQuadRuleWith h
    have hν_supp := constantOffIcc_of_isGaussQuadRuleWith hμ hμ_supp h
    obtain ⟨_, hθ_strict, hθ_mem⟩ := gaussQuad_strict_of_ne hμ hμ_supp h heq
    let γ : ℝ → ℝ := fun x ↦ μ x - ν x
    obtain ⟨f, hf_mono, hf_sc⟩ := (signChangeCountOn_def _ _ _ _).mp
      ((karlin_shapley_moments_cdf hμ hmom.isCdf_right hμ_supp hν_supp hmom).resolve_left fun h0 ↦
        heq (funext fun x ↦ sub_eq_zero.mp (h0 x)))
    have hν_before : ∀ x < θ ⟨0, hk⟩, ν x = 0 := fun x hx ↦ by
      rw [hν_eq x, stepCdf_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [not_le_of_gt (hx.trans_le (hθ_mono (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le _)))]
    have hν_after : ∀ x ≥ θ ⟨k - 1, by omega⟩, ν x = 1 := fun x hx ↦ by
      rw [hν_eq x, stepCdf_apply]; exact (Finset.sum_congr rfl fun j _ ↦ by
        simp [(hθ_mono (show j ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt j.2)).trans hx]).trans
        hsum
    have hν_on : ∀ j : Fin k, ∀ x, θ j ≤ x → (∀ hlt : (j : ℕ) + 1 < k, x < θ ⟨j + 1, hlt⟩) →
        ν x = ∑ i : Fin k, if (i : ℕ) ≤ (j : ℕ) then d i else 0 := fun j x hjx hlt ↦ by
      rw [hν_eq x, stepCdf_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : (i : ℕ) ≤ (j : ℕ)
      · simp [hij, (hθ_mono hij).trans hjx]
      · have hsucc_lt : (j : ℕ) + 1 < k := by have := i.2; omega
        simp [hij, not_le_of_gt ((hlt hsucc_lt).trans_le (hθ_mono
          (show (⟨(j : ℕ) + 1, hsucc_lt⟩ : Fin k) ≤ i by change (j : ℕ) + 1 ≤ (i : ℕ); omega)))]
    have hno_left : ∀ x, HasSignChangeOn γ a b x → θ ⟨0, hk⟩ ≤ x := fun x hx ↦ by
      by_contra hlt; have hx_lt : x < θ ⟨0, hk⟩ := lt_of_not_ge hlt
      obtain ⟨_, x', hx', hx'0, hU_ne, hx_inf⟩ := (hasSignChangeOn_def _ _ _ _).mp hx
      obtain ⟨t, ht, ht_lt⟩ := exists_lt_of_csInf_lt hU_ne (hx_inf ▸ hx_lt)
      exact not_le_of_gt ht.2 (mul_nonneg
        (by dsimp only [γ]; rw [hν_before t ht_lt, sub_zero]; exact hμ.nonneg t)
        (lt_of_le_of_ne (by
          dsimp only [γ]; rw [hν_before x' (hx'.2.trans hx_lt), sub_zero]; exact hμ.nonneg x')
          hx'0.symm).le)
    have hno_right : ∀ x, HasSignChangeOn γ a b x → x ≤ θ ⟨k - 1, by omega⟩ := fun x hx ↦ by
      by_contra hgt; have hx_Ioo := ((hasSignChangeOn_def _ _ _ _).mp hx).1
      have hpos := (signChange_on_monotoneOn_Ico (fun u hu v hv huv ↦ by
          dsimp only [γ]; rw [hν_after u hu.1, hν_after v hv.1]; linarith [hμ.monotone huv])
        ⟨lt_of_not_ge hgt, hx_Ioo.2⟩ hx).2.1 ((x + b) / 2)
        ⟨by linarith [hx_Ioo.2], by linarith [hx_Ioo.2]⟩
      dsimp only [γ] at hpos; rw [hν_after _ (by linarith [lt_of_not_ge hgt, hx_Ioo.2])] at hpos
      linarith [hμ.le_one ((x + b) / 2)]
    have hgap_props : ∀ j : Fin (k - 1), ∀ y ∈ Set.Ioo (θ ⟨j, by omega⟩) (θ ⟨j + 1, by omega⟩),
        HasSignChangeOn γ a b y → γ (θ ⟨j, by omega⟩) ≤ 0 ∧
        (∀ t ∈ Set.Ioo y (θ ⟨j + 1, by omega⟩), 0 < γ t) ∧
        (∀ y₂ ∈ Set.Ioo y (θ ⟨j + 1, by omega⟩), ¬ HasSignChangeOn γ a b y₂) := fun j y hy ↦
      signChange_on_monotoneOn_Ico (fun u hu v hv huv ↦ by
        dsimp only [γ]
        rw [hν_on ⟨j, by omega⟩ u hu.1 (fun _ ↦ hu.2), hν_on ⟨j, by omega⟩ v hv.1 (fun _ ↦ hv.2)]
        linarith [hμ.monotone huv]) hy
    have hslot_ex : ∀ i : Fin (2 * k - 1), ∃ p : Fin (2 * k - 1),
        ((p : ℕ) % 2 = 0 ∧ f i = θ ⟨(p : ℕ) / 2, by have := p.2; omega⟩) ∨
        (∃ _ : (p : ℕ) % 2 = 1, f i ∈ Set.Ioo (θ ⟨(p : ℕ) / 2, by have := p.2; omega⟩)
          (θ ⟨(p : ℕ) / 2 + 1, by have := p.2; omega⟩)) := fun i ↦ by
      let Si : Finset (Fin k) := Finset.univ.filter fun j ↦ θ j ≤ f i
      have h0i : (⟨0, hk⟩ : Fin k) ∈ Si :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_left (f i) (hf_sc i)⟩
      let j := Si.max' ⟨⟨0, hk⟩, h0i⟩
      have hj_le : θ j ≤ f i := (Finset.mem_filter.mp (Finset.max'_mem Si ⟨⟨0, hk⟩, h0i⟩)).2
      rcases eq_or_lt_of_le hj_le with heq_fi | hlt_fi
      · exact ⟨⟨2 * (j : ℕ), by have := j.2; omega⟩,
          Or.inl ⟨by simp, by convert heq_fi.symm using 2; ext; simp⟩⟩
      · have hj_lt : (j : ℕ) < k - 1 := by
          by_contra hge
          rw [show j = ⟨k - 1, by omega⟩ from Fin.ext (by simp only; have := j.2; omega)] at hlt_fi
          linarith [hno_right (f i) (hf_sc i)]
        have hfi_lt : f i < θ ⟨(j : ℕ) + 1, by omega⟩ := lt_of_not_ge fun hge ↦ by
          have : (j : ℕ) + 1 ≤ (j : ℕ) := Finset.le_max' Si ⟨(j : ℕ) + 1, by omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩); omega
        exact ⟨⟨2 * (j : ℕ) + 1, by omega⟩, Or.inr ⟨by simp,
          by convert hlt_fi using 2; ext; simp; omega, by convert hfi_lt using 2; ext; simp; omega⟩⟩
    choose g hg using hslot_ex
    have hg_strict : StrictMono g := fun i₁ i₂ hi ↦ by
      have hfi : f i₁ < f i₂ := hf_mono hi
      have hθ_le : ∀ p q : ℕ, (hp : p < k) → (hq : q < k) → p ≤ q → θ ⟨p, hp⟩ ≤ θ ⟨q, hq⟩ :=
        fun _ _ _ _ h ↦ hθ_mono h
      by_contra hge; have hle : (g i₂ : ℕ) ≤ (g i₁ : ℕ) := le_of_not_gt hge
      rcases hg i₁ with ⟨hp1, hf1⟩ | ⟨hp1, hf1⟩ <;> rcases hg i₂ with ⟨hp2, hf2⟩ | ⟨hp2, hf2⟩
      · linarith [hθ_le _ _ (by have := (g i₂).2; omega) (by have := (g i₁).2; omega)
          (Nat.div_le_div_right (c := 2) hle)]
      · linarith [hf2.2, hθ_le _ _ (by have := (g i₂).2; omega) (by have := (g i₁).2; omega)
          (by omega : (g i₂ : ℕ) / 2 + 1 ≤ (g i₁ : ℕ) / 2)]
      · linarith [hf1.1, hθ_le _ _ (by have := (g i₂).2; omega) (by have := (g i₁).2; omega)
          (Nat.div_le_div_right (c := 2) hle)]
      · rcases eq_or_lt_of_le hle with hEq | hLt
        · exact (hgap_props ⟨(g i₁ : ℕ) / 2, by have := (g i₁).2; omega⟩ (f i₁) hf1 (hf_sc i₁)).2.2
            (f i₂) ⟨hfi, by convert hf2.2 using 2; ext; simp [hEq]⟩ (hf_sc i₂)
        · linarith [hf1.1, hf2.2, hθ_le _ _ (by have := (g i₂).2; omega)
            (by have := (g i₁).2; omega) (by omega : (g i₂ : ℕ) / 2 + 1 ≤ (g i₁ : ℕ) / 2)]
    have hg_id := strictMono_fin_self_eq_id hg_strict
    have hgap_ex : ∀ j : Fin (k - 1),
        ∃ y ∈ Set.Ioo (θ ⟨j, by omega⟩) (θ ⟨j + 1, by omega⟩), HasSignChangeOn γ a b y := fun j ↦ by
      let idx : Fin (2 * k - 1) := ⟨2 * (j : ℕ) + 1, by have := j.2; omega⟩
      have hval : (g idx : ℕ) = 2 * (j : ℕ) + 1 := by rw [hg_id idx]
      rcases hg idx with ⟨hp, _⟩ | ⟨_, hmem⟩
      · rw [hval] at hp; omega
      · exact ⟨f idx, by convert hmem using 3 <;> (ext; simp [hval]; omega), hf_sc idx⟩
    have hμ_le_node : ∀ j : Fin k,
        μ (θ j) ≤ ∑ r : Fin k, if (r : ℕ) ≤ (j : ℕ) then d r else 0 := fun j ↦ by
      by_cases hlast : (j : ℕ) = k - 1
      · rw [(Finset.sum_congr rfl fun r _ ↦ by
          have := r.2; simp [show (r : ℕ) ≤ (j : ℕ) by omega]).trans hsum]; exact hμ.le_one (θ j)
      · obtain ⟨y, hy, hy_sc⟩ := hgap_ex ⟨j, by have := j.2; omega⟩
        have hγ_le : μ (θ j) - ν (θ j) ≤ 0 := (hgap_props ⟨j, by have := j.2; omega⟩ y hy hy_sc).1
        rw [hν_on j (θ j) le_rfl (fun hlt ↦ hθ_strict (show j < ⟨j + 1, hlt⟩ from
          Nat.lt_succ_self _))] at hγ_le; linarith
    have hnode_le_μ : ∀ j : Fin k,
        ∑ r : Fin k, (if (r : ℕ) < (j : ℕ) then d r else 0) ≤ μ (θ j) := fun j ↦ by
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
      · simp only [hj0, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]; exact hμ.nonneg (θ j)
      · let j' : Fin (k - 1) := ⟨(j : ℕ) - 1, by have := j.2; omega⟩
        obtain ⟨y, hy, hy_sc⟩ := hgap_ex j'
        have hjeq : (⟨(j' : ℕ) + 1, by omega⟩ : Fin k) = j := Fin.ext (by simp [j']; omega)
        have ht_mem : (y + θ j) / 2 ∈ Set.Ioo y (θ ⟨(j' : ℕ) + 1, by omega⟩) := by
          rw [hjeq]; exact ⟨by linarith [hjeq ▸ hy.2], by linarith [hjeq ▸ hy.2]⟩
        have hγt_pos : 0 < μ ((y + θ j) / 2) - ν ((y + θ j) / 2) :=
          (hgap_props j' y hy hy_sc).2.1 _ ht_mem
        rw [show (∑ r : Fin k, if (r : ℕ) < (j : ℕ) then d r else 0) = ν ((y + θ j) / 2) by
          rw [hν_on ⟨j', by omega⟩ ((y + θ j) / 2) (hy.1.le.trans ht_mem.1.le) (fun _ ↦ ht_mem.2)]
          exact Finset.sum_congr rfl fun r _ ↦ by
            simp [show (r : ℕ) < (j : ℕ) ↔ (r : ℕ) ≤ (j' : ℕ) by simp [j']; omega]]
        linarith [hμ.monotone (by linarith [hjeq ▸ hy.2] : (y + θ j) / 2 ≤ θ j)]
    intro x hx; change gaussQuadLowerRules θ d x ≤ μ x ∧ μ x ≤ gaussQuadUpperRules hk θ d x
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · rw [((constantOffIcc_def μ a x).mp hμ_supp).2 x le_rfl,
        ← ((constantOffIcc_def ν a x).mp hν_supp).2 x le_rfl, hν_eq x]
      exact ⟨gaussQuadLowerRules_le_stepCdf hθ_mono hd_nn x,
        stepCdf_le_gaussQuadUpperRules hk hθ_mono hd_nn x⟩
    · obtain ⟨j, hj⟩ := exists_subinterval_of_mem_Ico (extGrid_zero a b θ) (extGrid_last a b θ)
        ⟨hx.1, hxb⟩
      obtain ⟨_, hlow_eq, hupp_eq⟩ := envelope_eval_on_subinterval hk hθ_strict hθ_mem j hj
      rw [hlow_eq, hupp_eq]; constructor
      · rcases le_or_gt (j : ℕ) 1 with hj1 | hj2
        · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun hlt ↦ by omega]; exact hμ.nonneg x
        · let r₀ : Fin k := ⟨(j : ℕ) - 1, by have := j.2; omega⟩
          refine (Finset.sum_congr rfl fun r _ ↦ by
            simp [show (r : ℕ) + 1 < (j : ℕ) ↔ (r : ℕ) < (r₀ : ℕ) by simp [r₀]; omega]).trans_le
            ((hnode_le_μ r₀).trans (hμ.monotone (by
              rw [← extGrid_mid a b θ r₀]; convert hj.1 using 2; ext; simp [r₀]; omega)))
      · by_cases hlast : (j : ℕ) = k
        · rw [(Finset.sum_congr rfl fun r _ ↦ by
            have := r.2; simp [show (r : ℕ) ≤ (j : ℕ) by omega]).trans hsum]; exact hμ.le_one x
        · let r₀ : Fin k := ⟨j, by have := j.2; omega⟩
          exact (hμ.monotone (by rw [← extGrid_mid a b θ r₀]; exact hj.2.le)).trans (hμ_le_node r₀)

/-- A posteriori Wasserstein bound functional
$\sum_{j=0}^{k} \max\{d_j, d_{j+1}\} (\theta_{j+1} - \theta_j)$ with boundary values
$\theta_0 = a$, $\theta_{k+1} = b$, and $d_0 = d_{k+1} = 0$. -/
noncomputable def gqApostWassersteinBound {k : ℕ} (a b : ℝ) (θ d : Fin k → ℝ) : ℝ :=
  let θExt : Fin (k + 2) → ℝ := fun i ↦
    if _ : (i : ℕ) = 0 then a else if _ : (i : ℕ) ≤ k then θ ⟨(i : ℕ) - 1, by omega⟩ else b
  let dExt : Fin (k + 2) → ℝ := fun i ↦
    if _ : (i : ℕ) = 0 then 0 else if _ : (i : ℕ) ≤ k then d ⟨(i : ℕ) - 1, by omega⟩ else 0
  ∑ j : Fin (k + 1), max (dExt j.castSucc) (dExt j.succ) * (θExt j.succ - θExt j.castSucc)

/-- Definitional unfolding of `gqApostWassersteinBound`. -/
theorem gqApostWassersteinBound_def {k : ℕ} (a b : ℝ) (θ d : Fin k → ℝ) :
    gqApostWassersteinBound a b θ d =
      let θExt : Fin (k + 2) → ℝ := fun i ↦
        if _ : (i : ℕ) = 0 then a else if _ : (i : ℕ) ≤ k then θ ⟨(i : ℕ) - 1, by omega⟩ else b
      let dExt : Fin (k + 2) → ℝ := fun i ↦
        if _ : (i : ℕ) = 0 then 0 else if _ : (i : ℕ) ≤ k then d ⟨(i : ℕ) - 1, by omega⟩ else 0
      ∑ j : Fin (k + 1), max (dExt j.castSucc) (dExt j.succ) * (θExt j.succ - θExt j.castSucc) := by
  rfl

private lemma abs_sub_le_max_ext_on_interval {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) (hne : μ ≠ ν) :
    StrictMono (extGrid a b θ) ∧ ∀ j : Fin (k + 1),
      ∀ x ∈ Set.Ico (extGrid a b θ j.castSucc) (extGrid a b θ j.succ),
        |μ x - ν x| ≤ max (extWeight d j.castSucc) (extWeight d j.succ) := by
  obtain ⟨hk, _, _, hν_eq, _⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  obtain ⟨_, hθ_strict, hθ_mem⟩ := gaussQuad_strict_of_ne hμ hμ_supp h hne
  have ht_strict := extGrid_strictMono ((hθ_mem ⟨0, hk⟩).1.trans (hθ_mem ⟨0, hk⟩).2) hθ_strict
    hθ_mem
  have hext_sum : ∀ i : Fin (k + 2),
      (∑ r : Fin k, if (r : ℕ) + 1 = (i : ℕ) then d r else 0) = extWeight d i := fun i ↦ by
    simp only [extWeight]; split_ifs with h0 hk'
    · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h ↦ by omega
    · let r₀ : Fin k := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ ite_eq_right fun heq ↦
          absurd (Fin.ext (by simp [r₀]; omega)) hr) (fun hm ↦ absurd (Finset.mem_univ r₀) hm)]
      simp [r₀, show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
    · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h ↦ by have := r.2; omega
  refine ⟨ht_strict, fun j x hx ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := gaussQuad_interlace hμ hμ_supp h x
    ⟨(extGrid_zero a b θ).symm.trans_le ((ht_strict.monotone (Fin.zero_le _)).trans hx.1),
     hx.2.le.trans ((ht_strict.monotone (Fin.le_last _)).trans_eq (extGrid_last a b θ))⟩
  obtain ⟨hstep_eq, hlow_eq, hupp_eq⟩ := envelope_eval_on_subinterval hk hθ_strict hθ_mem j hx
  have hdiff_low : stepCdf θ d x - gaussQuadLowerRules θ d x = extWeight d j.castSucc := by
    rw [hstep_eq, hlow_eq, ← Finset.sum_sub_distrib, ← hext_sum j.castSucc]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Fin.val_castSucc]; split_ifs <;> first | omega | ring
  have hdiff_upp : gaussQuadUpperRules hk θ d x - stepCdf θ d x = extWeight d j.succ := by
    rw [hupp_eq, hstep_eq, ← Finset.sum_sub_distrib, ← hext_sum j.succ]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Fin.val_succ]; split_ifs <;> first | omega | ring
  rw [hν_eq x, abs_sub_le_iff]
  exact ⟨by linarith [le_max_right (extWeight d j.castSucc) (extWeight d j.succ)],
    by linarith [le_max_left (extWeight d j.castSucc) (extWeight d j.succ)]⟩

/-- A posteriori Kolmogorov–Smirnov error bound for a $k$-point Gaussian quadrature rule:
$d_{\mathrm{KS}}(\mu, \nu) \le \max_{j} d_j$. -/
theorem gaussQuad_apost_ksDist {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) :
    ksDist μ ν ≤ Finset.univ.sup' ⟨⟨0, h.one_le⟩, Finset.mem_univ _⟩ d := by
  obtain ⟨hk, _, hd_nn, _, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  obtain ⟨hμ0, hμ1⟩ := (constantOffIcc_def μ a b).mp hμ_supp
  obtain ⟨hν0, hν1⟩ :=
    (constantOffIcc_def ν a b).mp (constantOffIcc_of_isGaussQuadRuleWith hμ hμ_supp h)
  change ksDist μ ν ≤ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ d
  rw [ksDist_le_iff_of_isCdf hμ hmom.isCdf_right]
  have hsup_nn := (hd_nn ⟨0, hk⟩).trans (Finset.le_sup' d (Finset.mem_univ ⟨0, hk⟩))
  by_cases heq : μ = ν
  · intro x; rw [heq, sub_self, abs_zero]; exact hsup_nn
  · obtain ⟨_, hbd⟩ := abs_sub_le_max_ext_on_interval hμ hμ_supp h heq
    have hdExt_le : ∀ i : Fin (k + 2),
        extWeight d i ≤ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ d := fun i ↦ by
      simp only [extWeight]
      split_ifs <;> first | exact hsup_nn | exact Finset.le_sup' d (Finset.mem_univ _)
    intro x; by_cases hx : x ∈ Set.Ico a b
    · obtain ⟨j, hj⟩ := exists_subinterval_of_mem_Ico (extGrid_zero a b θ) (extGrid_last a b θ) hx
      exact (hbd j x hj).trans (max_le (hdExt_le j.castSucc) (hdExt_le j.succ))
    · rcases lt_or_ge x a with hlt | hge
      · rw [hμ0 x hlt, hν0 x hlt, sub_self, abs_zero]; exact hsup_nn
      · rw [hμ1 x (le_of_not_gt fun h ↦ hx ⟨hge, h⟩), hν1 x (le_of_not_gt fun h ↦ hx ⟨hge, h⟩),
          sub_self, abs_zero]; exact hsup_nn

/-- A posteriori $1$-Wasserstein error bound for a $k$-point Gaussian quadrature rule:
$d_{\mathrm{W}}(\mu, \nu) \le \sum_{j=0}^{k} \max\{d_j, d_{j+1}\} (\theta_{j+1} - \theta_j)$. -/
theorem gaussQuad_apost_wassersteinDist {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) :
    wassersteinDist μ ν ≤ gqApostWassersteinBound a b θ d := by
  obtain ⟨hk, hθ_mono, hd_nn, _, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp h
  have hν_supp := constantOffIcc_of_isGaussQuadRuleWith hμ hμ_supp h
  obtain ⟨hμ0, hμ1⟩ := (constantOffIcc_def μ a b).mp hμ_supp
  obtain ⟨hν0, hν1⟩ := (constantOffIcc_def ν a b).mp hν_supp
  rw [gqApostWassersteinBound_def]; change wassersteinDist μ ν ≤ ∑ j : Fin (k + 1),
    max (extWeight d j.castSucc) (extWeight d j.succ) *
      (extGrid a b θ j.succ - extGrid a b θ j.castSucc)
  by_cases heq : μ = ν
  · rw [heq, wassersteinDist_self]; refine Finset.sum_nonneg fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
    · obtain rfl : j = 0 := Fin.ext hj0
      simp only [extWeight, extGrid, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, ↓reduceDIte,
        Nat.succ_ne_zero, hk, max_eq_right (hd_nn ⟨0, hk⟩)]
      rcases eq_or_lt_of_le (hd_nn ⟨0, hk⟩) with hd0 | hd_pos
      · rw [← hd0, zero_mul]
      · exact mul_nonneg hd_pos.le (sub_nonneg.mpr (pos_weight_node_mem_Icc hμ hμ_supp h hd_pos).1)
    · by_cases hlast : (j : ℕ) = k
      · obtain rfl : j = Fin.last k := Fin.ext hlast
        simp only [extWeight, extGrid, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
          show k ≠ 0 by omega, le_refl, ↓reduceDIte, Nat.succ_ne_zero, Nat.not_succ_le_self,
          max_eq_left (hd_nn ⟨k - 1, by omega⟩)]
        rcases eq_or_lt_of_le (hd_nn ⟨k - 1, by omega⟩) with hd0 | hd_pos
        · rw [← hd0, zero_mul]
        · exact mul_nonneg hd_pos.le
            (sub_nonneg.mpr (pos_weight_node_mem_Icc hμ hμ_supp h hd_pos).2)
      · refine mul_nonneg (le_max_of_le_left (by simp only [extWeight]; split_ifs <;>
            first | exact le_rfl | exact hd_nn _)) (sub_nonneg.mpr ?_)
        simp only [extGrid, Fin.val_castSucc, Fin.val_succ, show (j : ℕ) ≠ 0 by omega,
          show (j : ℕ) ≤ k by have := j.2; omega, show (j : ℕ) + 1 ≤ k by omega,
          Nat.succ_ne_zero, ↓reduceDIte]
        exact hθ_mono (by change (j : ℕ) - 1 ≤ (j : ℕ) + 1 - 1; omega)
  · obtain ⟨ht_strict, hbd⟩ := abs_sub_le_max_ext_on_interval hμ hμ_supp h heq
    have hint_all := integrable_abs_sub_of_constantOffIcc hμ hmom.isCdf_right hμ_supp hν_supp
    rw [wassersteinDist_def, show ∫ x, |μ x - ν x| = ∫ x in Set.Icc a b, |μ x - ν x| by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ Set.Icc a b
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; dsimp only; rcases not_and_or.mp hx with hlt | hgt
          · rw [hμ0 x (lt_of_not_ge hlt), hν0 x (lt_of_not_ge hlt), sub_self, abs_zero]
          · rw [hμ1 x (le_of_not_ge hgt), hν1 x (le_of_not_ge hgt), sub_self, abs_zero],
      MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo,
      show Set.Ico a b = ⋃ j ∈ (Finset.univ : Finset (Fin (k + 1))),
        Set.Ico (extGrid a b θ j.castSucc) (extGrid a b θ j.succ) by
        ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
        exact ⟨exists_subinterval_of_mem_Ico (extGrid_zero a b θ) (extGrid_last a b θ),
          fun ⟨j, h1, h2⟩ ↦ ⟨(extGrid_zero a b θ).symm.trans_le
            ((ht_strict.monotone (Fin.zero_le _)).trans h1),
            h2.trans_le ((ht_strict.monotone (Fin.le_last _)).trans_eq (extGrid_last a b θ))⟩⟩,
      MeasureTheory.integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ico)
        (fun i _ j _ hij ↦ by
          rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · linarith [hxi.2, hxj.1, ht_strict.monotone (show i.succ ≤ j.castSucc from hlt)]
          · linarith [hxj.2, hxi.1, ht_strict.monotone (show j.succ ≤ i.castSucc from hgt)])
        (fun _ _ ↦ hint_all.integrableOn)]
    refine Finset.sum_le_sum fun j _ ↦ (setIntegral_mono_on hint_all.integrableOn
      (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico (hbd j)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (ht_strict (Fin.castSucc_lt_succ (i := j))).le, mul_comm]

/-- Combined a posteriori Kolmogorov–Smirnov and $1$-Wasserstein error bounds for a $k$-point
Gaussian quadrature rule. -/
theorem gaussQuad_apost {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {k : ℕ} {θ d : Fin k → ℝ} {ν : ℝ → ℝ}
    (h : IsGaussQuadRuleWith μ k θ d ν) : ksDist μ ν ≤
      Finset.univ.sup' ⟨⟨0, h.one_le⟩, Finset.mem_univ _⟩ d ∧
      wassersteinDist μ ν ≤ gqApostWassersteinBound a b θ d :=
  ⟨gaussQuad_apost_ksDist hμ hμ_supp h, gaussQuad_apost_wassersteinDist hμ hμ_supp h⟩

end GaussQuadInterlacingAndApost

/-! ### 3. Lanczos as Gaussian Quadrature and SLQ A Posteriori Distance Bounds -/

section LanczosGaussQuadAndSLQ

private lemma aeval_toEuclideanLin_eq_sum {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) (u : EuclideanSpace ℝ (Fin m)) (P : ℝ[X]) :
    Polynomial.aeval B.toEuclideanLin P u =
      ∑ i : Fin m, (inner ℝ (hB.eigenvectorBasis i) u * P.eval (hB.eigenvalues i)) •
        hB.eigenvectorBasis i := by
  have heig : ∀ i : Fin m, Polynomial.aeval B.toEuclideanLin P (hB.eigenvectorBasis i) =
      (P.eval (hB.eigenvalues i)) • hB.eigenvectorBasis i := fun i ↦ by
    have hlin : B.toEuclideanLin (hB.eigenvectorBasis i) =
        (hB.eigenvalues i) • hB.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2; exact hB.mulVec_eigenvectorBasis i
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
    | monomial k a =>
      induction k with
      | zero => simp [Algebra.algebraMap_eq_smul_one]
      | succ k ih =>
        rw [← C_mul_X_pow_eq_monomial, pow_succ, ← mul_assoc]
        simp only [map_mul, mul_apply_eq_comp, aeval_X, hlin, map_smul,
          C_mul_X_pow_eq_monomial, ih, smul_smul, eval_mul, eval_X, mul_comm (eval _ _)]
  conv_lhs => rw [← hB.eigenvectorBasis.sum_repr' u]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, heig i, smul_smul]

private lemma integral_poly_measureOfCdf_weightedCesm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (P : ℝ[X]) :
    ∫ x, P.eval x ∂(measureOfCdf (weightedCesm hB u) (isCdf_weightedCesm hB hu)) =
      inner ℝ u (Polynomial.aeval B.toEuclideanLin P u) := by
  let w : Fin m → ℝ := fun i ↦ (inner ℝ u (hB.eigenvectorBasis i)) ^ 2
  have hw_nn : ∀ i, 0 ≤ w i := fun _ ↦ sq_nonneg _
  have hw_sum : ∑ i : Fin m, w i = 1 := by
    have hp := hB.eigenvectorBasis.sum_sq_norm_inner_right u
    simp only [Real.norm_eq_abs, sq_abs, hu, one_pow] at hp
    simpa only [w, real_inner_comm u] using hp
  rw [← measureOfCdf_congr_eq (isCdf_stepCdf hB.eigenvalues hw_nn hw_sum)
      (isCdf_weightedCesm hB hu) (by ext x; rw [weightedCesm_apply, stepCdf_apply]),
    integral_measureOfCdf_stepCdf hB.eigenvalues hw_nn hw_sum,
    aeval_toEuclideanLin_eq_sum hB u P, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [w]; rw [inner_smul_right, real_inner_comm (hB.eigenvectorBasis i) u, sq]; ring

private lemma dotProduct_ofLp_eq_inner {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    dotProduct x.ofLp y.ofLp = inner ℝ x y := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp [RCLike.inner_apply, mul_comm]

private lemma eHat_ofLp_eq_single {k : ℕ} (hk : 0 < k) :
    (eHat k).ofLp = Pi.single (⟨0, hk⟩ : Fin k) (1 : ℝ) := by
  ext i; rw [eHat_apply, Pi.single_apply]
  by_cases hi : i = ⟨0, hk⟩
  · subst hi; simp
  · simp [hi, show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]

private lemma arnoldiQ_mulVec_single_zero {n j : ℕ} (hj : 0 < j)
    (A : Matrix (Fin n) (Fin n) ℝ) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    Matrix.arnoldiQ A v j *ᵥ Pi.single (⟨0, hj⟩ : Fin j) (1 : ℝ) = v.ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.arnoldiQ_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.arnoldiVec_zero, hv,
    RCLike.ofReal_one, inv_one, one_smul]

private lemma inner_pow_lanczos_eq {n k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {s : ℕ} (hs : s ≤ 2 * k - 1) :
    inner ℝ v ((A.toEuclideanLin ^ s) v) =
      inner ℝ (eHat k) (((lanczosMatrix A v k).toEuclideanLin ^ s) (eHat k)) := by
  have hk_pos : 0 < k := hk; have : NeZero k := ⟨by omega⟩
  have hT_eq : lanczosMatrix A v k = Matrix.arnoldiH A v k := lanczosMatrix_eq_arnoldiH hA v k
  have hpow : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) (r : ℕ),
      ((M.toEuclideanLin ^ r) u).ofLp = (M ^ r) *ᵥ u.ofLp := fun M u r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', ← Matrix.mulVec_mulVec, ← ih]; rfl
  have htr : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ), Mᴴ = Mᵀ := fun M ↦ by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hT_eq, ← dotProduct_ofLp_eq_inner, ← dotProduct_ofLp_eq_inner, hpow A v s,
    hpow (Matrix.arnoldiH A v k) (eHat k) s, eHat_ofLp_eq_single hk_pos]
  let e₀k : Fin k → ℝ := Pi.single (⟨0, hk_pos⟩ : Fin k) (1 : ℝ)
  have hA_t : Aᵀ = A := (htr A).symm.trans hA
  have hH_t : (Matrix.arnoldiH A v k)ᵀ = Matrix.arnoldiH A v k :=
    (htr _).symm.trans (hT_eq ▸ isHermitian_lanczosMatrix hA v k)
  by_cases hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v k) = k
  · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp only [pow_zero, Matrix.one_mulVec]
      rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq, hv, one_pow,
        ← eHat_ofLp_eq_single hk_pos, dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq,
        norm_eHat hk_pos, one_pow]
    · let a : ℕ := (s - 1) / 2; let b : ℕ := (s - 1) - a; have hab : a + 1 + b = s := by omega
      have hArn := Matrix.isArnoldiDecomp_arnoldi hk hdim
      let Q := Matrix.arnoldiQ A v k; let H := Matrix.arnoldiH A v k
      have hQa := hArn.pow_mulVec_single_zero (by omega : a < k)
      have hQb := hArn.pow_mulVec_single_zero (by omega : b < k)
      rw [arnoldiQ_mulVec_single_zero hk_pos A hv] at hQa hQb
      calc dotProduct v.ofLp ((A ^ s) *ᵥ v.ofLp)
        _ = dotProduct ((A ^ a)ᵀ *ᵥ v.ofLp) (A *ᵥ ((A ^ b) *ᵥ v.ofLp)) := by
            rw [← hab, pow_add, pow_add, pow_one, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct ((H ^ a) *ᵥ e₀k) ((Qᵀ * A * Q) *ᵥ ((H ^ b) *ᵥ e₀k)) := by
            rw [Matrix.transpose_pow, hA_t, hQa, hQb, ← Matrix.vecMul_transpose,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
        _ = dotProduct e₀k ((H ^ s) *ᵥ e₀k) := by
            rw [← htr Q, hArn.conjTranspose_mul_mul, ← Matrix.vecMul_transpose,
              ← Matrix.dotProduct_mulVec, Matrix.transpose_pow, hH_t, ← hab, pow_add, pow_add,
              pow_one, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  · have hdim1 : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v 1) = 1 := by
      rw [Module.End.krylovSubspace_one]
      exact finrank_span_singleton fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hv)
    let Sfull : Finset ℕ := (Finset.range k).filter fun j ↦
      Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v j) = j
    have h1_mem : 1 ∈ Sfull := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_not_ge fun hle ↦ hdim ((by omega : k = 1) ▸ hdim1)), hdim1⟩
    let m : ℕ := Sfull.max' ⟨1, h1_mem⟩
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem Sfull ⟨1, h1_mem⟩)
    have hm_ge1 : 1 ≤ m := Finset.le_max' Sfull 1 h1_mem
    have hm_lt : m < k := Finset.mem_range.mp hm_mem.1
    have hsub_m : Matrix.arnoldiSubdiag A v (m - 1) = 0 := by
      rcases Matrix.arnoldi_step_dichotomy hm_ge1 hm_mem.2 with ⟨_, hlt, _⟩ | ⟨hsub, _, _⟩
      · have hsucc := Matrix.finrank_krylovSubspace_succ_of_lt hm_mem.2 hlt
        by_cases hlt' : m + 1 < k
        · have := Finset.le_max' Sfull (m + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hsucc⟩); omega
        · exact absurd ((by omega : m + 1 = k) ▸ hsucc) hdim
      · exact hsub
    let Hm := Matrix.arnoldiH A v m; let Hk := Matrix.arnoldiH A v k
    let Qm := Matrix.arnoldiQ A v m; let e₀m : Fin m → ℝ := Pi.single (⟨0, hm_ge1⟩ : Fin m) (1 : ℝ)
    let extVec : (Fin m → ℝ) → (Fin k → ℝ) := fun w i ↦ if h : (i : ℕ) < m then w ⟨i, h⟩ else 0
    have hext_single : extVec e₀m = e₀k := by
      ext i; dsimp only [extVec, e₀m, e₀k]; split_ifs with hi
      · simp only [Pi.single_apply, Fin.ext_iff]
      · rw [Pi.single_eq_of_ne]; intro h0; subst h0; exact hi hm_ge1
    have hHk_ext : ∀ w : Fin m → ℝ, Hk *ᵥ extVec w = extVec (Hm *ᵥ w) := fun w ↦ by
      ext i; simp only [Matrix.mulVec, dotProduct, extVec]
      by_cases hi : (i : ℕ) < m
      · simp only [hi, ↓reduceDIte]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ (j : ℕ) < m),
            Hk i j * (if h : (j : ℕ) < m then w ⟨j, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ (j : ℕ) < m),
          hzero, add_zero]
        exact Finset.sum_bij (fun (j : Fin k) hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
          (fun j _ ↦ ⟨⟨j.1, j.2.trans hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          fun j hj ↦ by
            simp only [(Finset.mem_filter.mp hj).2, ↓reduceDIte, Hk, Hm, Matrix.arnoldiH_apply]
      · simp only [hi, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : (j : ℕ) < m
        · rw [show Hk i j = 0 by
            simp only [Hk, Matrix.arnoldiH_apply, show ¬ (i : ℕ) ≤ (j : ℕ) by omega, ↓reduceDIte]
            split_ifs with hsub_ij
            · rw [show (j : ℕ) = m - 1 by omega, hsub_m, RCLike.ofReal_zero]
            · rfl, zero_mul]
        · simp [hj]
    have hHk_pow : ∀ r : ℕ, (Hk ^ r) *ᵥ e₀k = extVec ((Hm ^ r) *ᵥ e₀m) := fun r ↦ by
      induction r with
      | zero => simp [hext_single]
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hHk_ext, Matrix.mulVec_mulVec, ← pow_succ']
    have hArn_m := Matrix.isArnoldiDecomp_arnoldi hm_ge1 hm_mem.2
    have hApow_m : A ^ s * Qm = Qm * Hm ^ s := by
      simpa using hArn_m.aeval_mul_of_eq_zero (by exact_mod_cast hsub_m) (X ^ s)
    rw [← arnoldiQ_mulVec_single_zero hm_ge1 A hv, Matrix.mulVec_mulVec, hApow_m,
      ← Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ← htr Qm, (Matrix.isArnoldiDecomp_iff.mp hArn_m).1, Matrix.one_mulVec,
      hHk_pow s]
    have hm_pos : 0 < m := hm_ge1
    simp only [e₀m, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, extVec, hm_pos, ↓reduceDIte]

/-- For $k \ge 1$, real symmetric `A`, and unit `v`, the $k$-step Lanczos Ritz values and Ritz
weights realize a $k$-point Gaussian quadrature rule for `weightedCesm hA v`. -/
theorem isGaussQuadRuleWith_lanczos {n k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    IsGaussQuadRuleWith (weightedCesm hA v) k
      (ritzValues (isHermitian_lanczosMatrix hA v k))
      (ritzWeights (isHermitian_lanczosMatrix hA v k))
      (weightedCesm (isHermitian_lanczosMatrix hA v k) (eHat k)) := by
  let hT := isHermitian_lanczosMatrix hA v k
  have hΨ_cdf := isCdf_weightedCesm hA hv; have hG_cdf := isCdf_weightedCesm hT (norm_eHat hk)
  rw [isGaussQuadRuleWith_def]; refine ⟨hk, monotone_ritzValues hT, ritzWeights_nonneg hT,
    fun x ↦ (stepCdf_ritzValues_ritzWeights hT x).symm, ?_⟩
  rw [momentsEqualUpTo_iff hΨ_cdf hG_cdf]; intro p hp
  refine ⟨integrable_of_continuous_of_constantOffIcc hΨ_cdf (constantOffIcc_weightedCesm hA hv)
      p.continuous,
    integrable_of_continuous_of_constantOffIcc hG_cdf
      (constantOffIcc_weightedCesm hT (norm_eHat hk)) p.continuous, ?_⟩
  rw [integral_poly_measureOfCdf_weightedCesm hA hv p,
    integral_poly_measureOfCdf_weightedCesm hT (norm_eHat hk) p, p.as_sum_support_C_mul_X_pow]
  simp only [map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ 2 * k - 1 := WithBot.coe_le_coe.mp
    ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hs)).trans
      (Polynomial.mem_degreeLE.mp hp))
  simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, LinearMap.smul_apply, inner_smul_right]
  rw [inner_pow_lanczos_eq hk hA hv hs_le]

/-- For $k \ge 1$, real symmetric `A`, and unit `v`, the Lanczos weighted CESM
$\Psi[[\mathbf{T}]_{:k,:k}, \hat{\mathbf{e}}]$ is a $k$-point Gaussian quadrature rule for
$\Psi[\mathbf{A}, \mathbf{v}]$. -/
theorem isGaussQuadRule_lanczos {n k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    IsGaussQuadRule (weightedCesm hA v) k
      (weightedCesm (isHermitian_lanczosMatrix hA v k) (eHat k)) :=
  (isGaussQuadRule_def _ _ _).mpr ⟨_, _, isGaussQuadRuleWith_lanczos hk hA hv⟩

/-- The canonical $k$-point Gaussian quadrature rule for $\Psi[\mathbf{A}, \mathbf{v}]$ equals
the $k$-step Lanczos weighted CESM $\Psi[[\mathbf{T}]_{:k,:k}, \hat{\mathbf{e}}]$. -/
theorem gaussQuadRule_weightedCesm_eq_lanczos {n k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) : gaussQuadRule (weightedCesm hA v) k =
      weightedCesm (isHermitian_lanczosMatrix hA v k) (eHat k) :=
  gaussQuadRule_eq_of_isGaussQuadRule (isGaussQuadRule_lanczos hk hA hv)

/-- A posteriori Kolmogorov–Smirnov distance bound for stochastic Lanczos quadrature:
$d_{\mathrm{KS}}(\langle \Psi_i \rangle, \langle [\Psi_i]_k^{\mathrm{gq}} \rangle) \le
\langle \max_j [d_i]_j \rangle$. -/
theorem slq_apost_ksDist {n nv k : ℕ} (hnv : 0 < nv) (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Fin nv → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ = 1) :
    ksDist (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (v i) x) (slqEstimate hA v k) ≤
      sampleAvg fun i ↦ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (ritzWeights (isHermitian_lanczosMatrix hA (v i) k)) := by
  rw [ksDist_le_iff_of_isCdf (isCdf_sampleAvg hnv fun i ↦ isCdf_weightedCesm hA (hv i))
    (isCdf_slqEstimate hnv hk hA v)]
  intro x; rw [slqEstimate_apply, show (sampleAvg fun i ↦ weightedCesm hA (v i) x) -
      (sampleAvg fun i ↦ weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (eHat k) x) =
      sampleAvg fun i ↦ weightedCesm hA (v i) x -
        weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (eHat k) x by
    simp only [sampleAvg_def, ← mul_sub, ← Finset.sum_sub_distrib]]
  exact (abs_sampleAvg_le _).trans (sampleAvg_le_sampleAvg fun i ↦
    (abs_sub_le_ksDist_of_isCdf (isCdf_weightedCesm hA (hv i))
      (isCdf_weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (norm_eHat hk)) x).trans
      (gaussQuad_apost_ksDist (isCdf_weightedCesm hA (hv i))
        (constantOffIcc_weightedCesm hA (hv i)) (isGaussQuadRuleWith_lanczos hk hA (hv i))))

/-- A posteriori $1$-Wasserstein distance bound for stochastic Lanczos quadrature:
$d_{\mathrm{W}}(\langle \Psi_i \rangle, \langle [\Psi_i]_k^{\mathrm{gq}} \rangle) \le
\langle \sum_{j=0}^{k} \max\{[d_i]_j, [d_i]_{j+1}\} ([\theta_i]_{j+1} - [\theta_i]_j) \rangle$
for any spectral enclosure $a \le \lambda_{\min}[\mathbf{A}]$ and
$\lambda_{\max}[\mathbf{A}] \le b$. -/
theorem slq_apost_wassersteinDist {n nv k : ℕ} (hnv : 0 < nv) (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Fin nv → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ = 1)
    {a b : ℝ} (ha : a ≤ minEig hA) (hb : maxEig hA ≤ b) :
    wassersteinDist (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (v i) x) (slqEstimate hA v k) ≤
      sampleAvg fun i ↦ gqApostWassersteinBound a b
        (ritzValues (isHermitian_lanczosMatrix hA (v i) k))
        (ritzWeights (isHermitian_lanczosMatrix hA (v i) k)) := by
  have hΨ := fun i ↦ isCdf_weightedCesm hA (hv i)
  have hG := fun i ↦ isCdf_weightedCesm (isHermitian_lanczosMatrix hA (v i) k) (norm_eHat hk)
  have hΨs := fun i ↦ constantOffIcc_weightedCesm_of_bounds hA (hv i) ha hb
  have hGs := fun i ↦ constantOffIcc_of_isGaussQuadRuleWith (hΨ i) (hΨs i)
    (isGaussQuadRuleWith_lanczos hk hA (hv i))
  rw [slqEstimate_def hA v k]
  exact (wassersteinDist_sampleAvg_le
    (fun i ↦ integrable_abs_sub_of_constantOffIcc (hΨ i) (hG i) (hΨs i) (hGs i))
    (integrable_abs_sub_of_constantOffIcc (isCdf_sampleAvg hnv hΨ) (isCdf_sampleAvg hnv hG)
      (constantOffIcc_sampleAvg hnv hΨs) (constantOffIcc_sampleAvg hnv hGs))).trans
    (sampleAvg_le_sampleAvg fun i ↦
      gaussQuad_apost_wassersteinDist (hΨ i) (hΨs i) (isGaussQuadRuleWith_lanczos hk hA (hv i)))

/-- Combined a posteriori Kolmogorov–Smirnov and $1$-Wasserstein distance bounds for SLQ. -/
theorem slq_apost_distances {n nv k : ℕ} (hnv : 0 < nv) (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Fin nv → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ = 1)
    {a b : ℝ} (ha : a ≤ minEig hA) (hb : maxEig hA ≤ b) :
    ksDist (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (v i) x) (slqEstimate hA v k) ≤
      (sampleAvg fun i ↦ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (ritzWeights (isHermitian_lanczosMatrix hA (v i) k))) ∧
    wassersteinDist (fun x ↦ sampleAvg fun i ↦ weightedCesm hA (v i) x) (slqEstimate hA v k) ≤
      sampleAvg fun i ↦ gqApostWassersteinBound a b
        (ritzValues (isHermitian_lanczosMatrix hA (v i) k))
        (ritzWeights (isHermitian_lanczosMatrix hA (v i) k)) :=
  ⟨slq_apost_ksDist hnv hk hA v hv, slq_apost_wassersteinDist hnv hk hA v hv ha hb⟩

end LanczosGaussQuadAndSLQ

/-! ### 4. Exact $n$-Step Lanczos under Simple Spectrum and Sharpness Counterexample -/

section ExactLanczos

/-- Exact $n$-step Lanczos theorem: if `A` is a real symmetric $n \times n$ matrix with simple
eigenvalues (`Function.Injective hA.eigenvalues`) and `v` has nonzero inner product with every
eigenvector in `hA.eigenvectorBasis`, then `lanczosMatrix A v n` has the same characteristic
polynomial, eigenvalues, and CESM as `A`. -/
theorem exact_lanczos_charpoly_and_cesm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin n)}
    (hinj : Function.Injective hA.eigenvalues)
    (hv : ∀ i : Fin n, inner ℝ v (hA.eigenvectorBasis i) ≠ 0) :
    (lanczosMatrix A v n).charpoly = A.charpoly ∧
      (isHermitian_lanczosMatrix hA v n).eigenvalues = hA.eigenvalues ∧
      cesm (isHermitian_lanczosMatrix hA v n) = cesm hA := by
  classical
  have hchar : (lanczosMatrix A v n).charpoly = A.charpoly := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact congrArg Matrix.charpoly (Subsingleton.elim _ _)
    · have hli : LinearIndependent ℝ (fun r : Fin n ↦ (A.toEuclideanLin ^ (r : ℕ)) v) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        let P : ℝ[X] := ∑ r : Fin n, C (c r) * X ^ (r : ℕ)
        have hPv : Polynomial.aeval A.toEuclideanLin P v = 0 := by
          simpa [P, map_sum, LinearMap.sum_apply, map_mul, aeval_C, aeval_X_pow,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply] using hc
        have hroots : ∀ i : Fin n, P.eval (hA.eigenvalues i) = 0 := fun i ↦ by
          have hinner := congrArg (inner ℝ (hA.eigenvectorBasis i))
            ((aeval_toEuclideanLin_eq_sum hA v P).symm.trans hPv)
          rw [inner_zero_right, inner_sum, Finset.sum_eq_single i
            (fun j _ hji ↦ by rw [inner_smul_right, hA.eigenvectorBasis.orthonormal.2 hji.symm,
              mul_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi), inner_smul_right,
            real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one,
            real_inner_comm] at hinner
          exact (mul_eq_zero.mp hinner).resolve_left (hv i)
        have hP0 : P = 0 := by
          by_contra hPne
          have hcard_ge : n ≤ P.natDegree := (Finset.card_fin n).symm.trans_le
            ((Finset.card_image_of_injective _ hinj).symm.trans_le ((Finset.card_le_card fun x hx ↦
              by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
                 rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
                 exact hroots i).trans ((Multiset.toFinset_card_le _).trans
                   (Polynomial.card_roots' P))))
          have hdeg : P.degree < (n : WithBot ℕ) := (Polynomial.degree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun r _ ↦
              (Polynomial.degree_C_mul_X_pow_le (r : ℕ) _).trans_lt (WithBot.coe_lt_coe.mpr r.2))
          rw [Polynomial.degree_eq_natDegree hPne] at hdeg
          have : P.natDegree < n := WithBot.coe_lt_coe.mp hdeg; omega
        intro r; have hcoeff := congrArg (Polynomial.lcoeff ℝ (r : ℕ)) hP0
        simp only [P, map_sum, map_zero, lcoeff_apply, coeff_C_mul_X_pow] at hcoeff
        rw [Finset.sum_eq_single r
          (fun s _ hsr ↦ ite_eq_right fun heq ↦ absurd (Fin.ext (Eq.symm heq)) hsr)
          (fun hr ↦ absurd (Finset.mem_univ r) hr)] at hcoeff; simpa using hcoeff
      have hdim := (Matrix.finrank_krylovSubspace_eq_iff_linearIndependent A v n).mpr hli
      rw [lanczosMatrix_eq_arnoldiH hA v n, ← Matrix.conjTranspose_arnoldiQ_mul_mul hn hdim,
        Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp (Matrix.conjTranspose_arnoldiQ_mul_self hdim), Matrix.one_mul]
  exact ⟨hchar, ((isHermitian_lanczosMatrix hA v n).eigenvalues_eq_eigenvalues_iff hA).mpr hchar,
    cesm_eq_sum_of_eigenvalues _ hA hchar⟩

/-- Sharpness witness for `exact_lanczos_charpoly_and_cesm`: for the $2 \times 2$ identity matrix
(which has repeated eigenvalue $1$), a unit vector with nonzero projection onto every eigenvector
causes invariant breakdown at step $1$, so `lanczosMatrix A v 2` has a different characteristic
polynomial and CESM from `A`. -/
theorem exists_not_exact_lanczos_of_repeated_eigenvalues :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin 2)),
      ‖v‖ = 1 ∧ (∀ i : Fin 2, inner ℝ v (hA.eigenvectorBasis i) ≠ 0) ∧
        (lanczosMatrix A v 2).charpoly ≠ A.charpoly ∧
        cesm (isHermitian_lanczosMatrix hA v 2) ≠ cesm hA := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; have hA : A.IsHermitian := Matrix.isHermitian_one
  let b := hA.eigenvectorBasis; let c : ℝ := (Real.sqrt 2)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  let v : EuclideanSpace ℝ (Fin 2) := c • (b 0 + b 1)
  have hb : ∀ i : Fin 2, inner ℝ (b i) (b i) = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hb01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have hb10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
  have hv_inner : inner ℝ v v = 1 := by
    simp only [v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      starRingEnd_apply, star_trivial, hb, hb01, hb10]
    rw [show c * (c * (1 + 0) + c * (0 + 1)) = 2 * c ^ 2 by ring,
      show c ^ 2 = (2 : ℝ)⁻¹ by dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]]; norm_num
  have hv_norm : ‖v‖ = 1 := by
    nlinarith [norm_nonneg v, (real_inner_self_eq_norm_sq v).symm.trans hv_inner]
  have hv_proj : ∀ i : Fin 2, inner ℝ v (b i) ≠ 0 := fun i ↦ by
    fin_cases i
    · change inner ℝ v (b 0) ≠ 0; simpa [v, inner_smul_left, inner_add_left, hb10] using hc_ne
    · change inner ℝ v (b 1) ≠ 0; simpa [v, inner_smul_left, inner_add_left, hb01] using hc_ne
  have hA_id : ∀ u : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin u = u := fun u ↦
    WithLp.ofLp_injective 2 (by ext i; simp [A, Matrix.toEuclideanLin])
  have hq0 : lanczosVec A v 0 = v := by rw [lanczosVec_zero, hv_norm, inv_one, one_smul]
  have ha0 : lanczosAlpha A v 0 = 1 := by rw [lanczosAlpha_zero, hq0, hA_id v, hv_inner]
  let T := lanczosMatrix A v 2; have hT_herm := isHermitian_lanczosMatrix hA v 2
  have hT_det : T.det = 0 := by rw [Matrix.det_fin_two]; simp [T, lanczosMatrix_apply, ha0,
    lanczosBeta_def, lanczosTilde_zero, hq0, hA_id v]
  refine ⟨A, hA, v, hv_norm, hv_proj, fun hchar ↦ zero_ne_one (by
    rw [← hT_det, ← Matrix.det_one (n := Fin 2), hT_herm.det_eq_prod_eigenvalues,
      hA.det_eq_prod_eigenvalues, (hT_herm.eigenvalues_eq_eigenvalues_iff hA).mpr hchar]),
    fun hcesm ↦ ?_⟩
  have hA_eig : ∀ i : Fin 2, hA.eigenvalues i = 1 := fun i ↦ by
    have h1 := congrArg (inner ℝ (b i)) ((hA_id (b i)).symm.trans (show A.toEuclideanLin (b i) =
      hA.eigenvalues i • b i by apply WithLp.ofLp_injective 2; exact hA.mulVec_eigenvectorBasis i))
    rw [inner_smul_right, hb i, mul_one] at h1; exact h1.symm
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp
    (hT_herm.det_eq_prod_eigenvalues.symm.trans hT_det)
  have hA_cesm0 : cesm hA 0 = 0 := by
    rw [cesm_apply, Finset.sum_eq_zero (fun i _ ↦ by simp [hA_eig i]), mul_zero]
  have hT_cesm0 : 0 < cesm hT_herm 0 := by
    rw [cesm_apply]
    have h1 := Finset.single_le_sum (f := fun i : Fin 2 ↦ if hT_herm.eigenvalues i ≤ 0 then (1 : ℝ)
      else 0) (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
    simp only [show hT_herm.eigenvalues i₀ = 0 by simpa using hi₀, le_refl, ↓reduceIte] at h1
    exact mul_pos (by norm_num) (by linarith)
  linarith [congrFun hcesm 0]

end ExactLanczos

end Papers.arxiv_2105_06595
