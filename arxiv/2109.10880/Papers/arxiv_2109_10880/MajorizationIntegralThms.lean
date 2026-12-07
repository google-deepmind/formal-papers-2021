module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.IntegralAverage
public import Papers.arxiv_2109_10880.UnitarilyInvariantNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Papers.arxiv_2109_10880.LogMajorizationApprox

/-!
# Integral-Average Majorization Theorems and Convex Spectral Bridges

Formalizes Section 3.2 of `arXiv:2109.10880v2`, together with shared spectral
measurability, convex `g ∘ exp` monotonicity, and log-integral approximation lemmas used by
`WeakLogMajorizationIntegral` and `StrongLogMajorizationIntegral`.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal Matrix.Norms.L2Operator

/-! ### 1. Measurability Bridges, Spectral Bounds, and Convex Helpers -/

section Helpers

/-- Continuous symmetric tensor families have a.e. strongly measurable T-eigenvalue vectors. -/
theorem aestronglyMeasurable_tEigVec_of_continuous {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : Measure Ω) {p m : ℕ}
    {D : Ω → Tensor3D (Fin m) (Fin m) p ℝ} (hD : ∀ τ, IsSymmetric (D τ))
    (hD_cont : Continuous D) :
    AEStronglyMeasurable (fun τ ↦ tEigVec (hD τ)) ν := by
  have hb : Continuous (bcirc (α := Fin m) (β := Fin m) (p := p) (R := ℝ)) :=
    continuous_pi fun ⟨i, a⟩ ↦ continuous_pi fun ⟨j, b⟩ ↦ by
      simp only [bcirc_apply]
      exact (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply (i - j)))
  have hclm := ((Matrix.continuous_toEuclideanCLM (ι := Fin p × Fin m) (𝕜 := ℝ)).comp hb).comp
    hD_cont
  have hcont : Continuous (fun τ ↦ tEigVec (hD τ)) := by
    refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hclm.continuousAt ε hε] with τ hτ
    rw [Real.dist_eq, abs_sub_comm]
    have hle := abs_tEigVec_sub_le_l2OpNorm (isHermitian_iff_isSymmetric.mpr (hD τ₀))
      (isHermitian_iff_isSymmetric.mpr (hD τ)) i
    rw [← tEigVec_def (hD τ₀), ← tEigVec_def (hD τ)] at hle
    dsimp only [Function.comp_apply] at hτ
    rw [dist_comm, dist_eq_norm, ← map_sub, ← bcirc_sub, Matrix.l2_opNorm_toEuclideanCLM] at hτ
    exact hle.trans_lt hτ
  exact hcont.measurable.stronglyMeasurable.aestronglyMeasurable

/-- Continuous tensor families have a.e. strongly measurable T-singular value vectors. -/
theorem aestronglyMeasurable_tSingVec_of_continuous {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : Measure Ω) {p m : ℕ} [NeZero p]
    {𝕜 : Type*} [RCLike 𝕜] {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜} (hD_cont : Continuous D) :
    AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν :=
  (continuous_tSingVec.comp hD_cont).measurable.stronglyMeasurable.aestronglyMeasurable

/-- For a TPSD real tensor, `tSingVec C` coincides with `tEigVec hCs`. -/
theorem tSingVec_eq_tEigVec_of_isTPSD {p m : ℕ} [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsTPSD C) (hCs : IsSymmetric C) :
    tSingVec C = tEigVec hCs := by
  rw [tSingVec_of_isTPSD hC, tEigVec_def]

private lemma isSymmetric_zero {p m : ℕ} : IsSymmetric (0 : Tensor3D (Fin m) (Fin m) p ℝ) := by
  rw [isSymmetric_def]; ext k a b; simp [tTranspose_apply]

private lemma tEigVec_zero_eq_zero {p m : ℕ} (j : Fin (p * m)) :
    tEigVec (isSymmetric_zero (p := p) (m := m)) j = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Fin.elim0 (Fin.cast (Nat.zero_mul m) j)
  · have : NeZero p := ⟨hp.ne'⟩
    have h0 : IsTPSD (0 : Tensor3D (Fin m) (Fin m) p ℝ) := by
      rw [isTPSD_iff_bcirc_posSemidef, bcirc_zero]; exact Matrix.PosSemidef.zero
    rw [← tSingVec_eq_tEigVec_of_isTPSD h0 isSymmetric_zero, tSingVec_zero]; rfl

private lemma abs_tEigVec_le_tOpNorm {p m : ℕ} {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (j : Fin (p * m)) : |tEigVec hC j| ≤ tOpNorm C := by
  have h := abs_tEigVec_sub_le_l2OpNorm (isHermitian_iff_isSymmetric.mpr hC)
    (isHermitian_iff_isSymmetric.mpr isSymmetric_zero) j
  rw [← tEigVec_def hC, ← tEigVec_def isSymmetric_zero, tEigVec_zero_eq_zero, sub_zero] at h
  simpa [tOpNorm_def] using h

/-- Every T-singular value is bounded above by the tensor operator norm `tOpNorm C`. -/
theorem tSingVec_le_tOpNorm {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) (j : Fin (p * m)) : tSingVec C j ≤ tOpNorm C := by
  simpa [abs_of_nonneg (tSingVec_nonneg C j), tOpNorm_def] using
    abs_tSingVec_sub_le_l2OpNorm C 0 j

/-- Evaluation of `tUINorm ρ (tCfc f C)` when `C` is TPSD and `ρ` is a symmetric gauge. -/
theorem tUINorm_tCfc_of_isTPSD {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge) (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) :
    tUINorm ρ (tCfc f C) = ρ (fun j ↦ f (tSingVec C j)) := by
  rw [tUINorm_tCfc_of_isSymmetricGauge hρ f ((isTPSD_def C).mp hC).1, ← tSingVec_of_isTPSD hC]
  rfl

/-- Determinant of a real TPSD tensor equals the product of its T-singular values. -/
theorem tDet_eq_prod_tSingVec {p m : ℕ} [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsTPSD C) : tDet C = ∏ j : Fin (p * m), tSingVec C j := by
  have hCs : IsSymmetric C := isHermitian_iff_isSymmetric.mp ((isTPSD_def C).mp hC).1
  rw [tDet_eq_prod_tEigVec hCs, tSingVec_eq_tEigVec_of_isTPSD hC hCs]

/-- A TPSD tensor is TPD iff every T-singular value is strictly positive. -/
theorem isTPD_iff_tSingVec_pos {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) :
    IsTPD C ↔ ∀ j : Fin (p * m), 0 < tSingVec C j := by
  rw [((isTPSD_def C).mp hC).1.isTPD_iff_tEigVec_pos, tSingVec_of_isTPSD hC]

/-- Trace norm of `tRpow C (-q)` equals `∑ j, (tSingVec C j) ^ (-q)` for TPSD `C`. -/
theorem tSchattenNorm_one_tRpow_eq_sum {p m : ℕ} [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsTPSD C) (q : ℝ) :
    tSchattenNorm 1 le_rfl (tRpow C (-q)) = ∑ j : Fin (p * m), (tSingVec C j) ^ (-q) := by
  rw [tSchattenNorm_one_eq_tKyFanNorm, tKyFanNorm_def, tRpow_eq_tCfc hC (-q),
    tUINorm_tCfc_of_isTPSD (isSymmetricGauge_kyFanGaugeSeminorm (p * m) (p * m)) _ hC,
    kyFanGaugeSeminorm_apply]
  have hfilt : (univ.filter fun j : Fin (p * m) ↦ j.val < p * m) = univ := by ext j; simp
  rw [hfilt, TauCeti.sum_decSort]
  exact sum_congr rfl fun j _ ↦ abs_of_nonneg (Real.rpow_nonneg (tSingVec_nonneg C j) _)

private lemma finset_integrable_sum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure Ω} {s : Finset ι} {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun τ ↦ ∑ i ∈ s, f i τ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    exact (hf j (mem_insert_self j t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma finset_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ τ, (∑ i ∈ s, f i τ) ∂ν = ∑ i ∈ s, ∫ τ, f i τ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp only [sum_insert hjt]
    rw [integral_add (hf j (mem_insert_self j t))
      (finset_integrable_sum fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma finset_continuous_prod {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert j t hjt ih =>
    simp only [prod_insert hjt]
    exact (hf j (mem_insert_self j t)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tEigVec_integrable_and_antitone {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} {D : Ω → Tensor3D (Fin m) (Fin m) p ℝ}
    (hD : ∀ τ, IsSymmetric (D τ)) (hD_meas : AEStronglyMeasurable (fun τ ↦ tEigVec (hD τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M) :
    (∀ j : Fin (p * m), Integrable (fun τ ↦ tEigVec (hD τ) j) ν) ∧
      Antitone (fun j : Fin (p * m) ↦ ∫ τ, tEigVec (hD τ) j ∂ν) := by
  obtain ⟨M, hM⟩ := hD_bdd
  have hint : ∀ j : Fin (p * m), Integrable (fun τ ↦ tEigVec (hD τ) j) ν := fun j ↦
    Integrable.of_bound ((continuous_apply j).comp_aestronglyMeasurable hD_meas) M
      (hM.mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs]; exact (abs_tEigVec_le_tOpNorm (hD τ) j).trans hτ)
  refine ⟨hint, fun i j hij ↦ integral_mono (hint j) (hint i) fun τ ↦ tEigVec_antitone (hD τ) hij⟩

/-- Coordinatewise measurability and uniform boundedness of `tSingVec (D τ)`. -/
theorem tSingVec_bdd_nonneg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {D : Ω → Tensor3D (Fin m) (Fin m) p 𝕜}
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tSingVec (D τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M) :
    (∀ j : Fin (p * m), AEStronglyMeasurable (fun τ ↦ tSingVec (D τ) j) ν) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ τ ∂ν, ∀ j : Fin (p * m),
        0 ≤ tSingVec (D τ) j ∧ tSingVec (D τ) j ≤ M := by
  obtain ⟨M, hM⟩ := hD_bdd
  refine ⟨fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hD_meas, max M 0,
    le_max_right M 0, hM.mono fun τ hτ j ↦ ⟨tSingVec_nonneg (D τ) j,
      (tSingVec_le_tOpNorm (D τ) j).trans (hτ.trans (le_max_left M 0))⟩⟩

/-- Composition with a function continuous on `(0, ∞)` preserves `AEStronglyMeasurable` for
a.e. positive bounded functions. -/
theorem aestronglyMeasurable_comp_Ioi {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {y : Ω → ℝ} (hy : AEStronglyMeasurable y ν) {M : ℝ} (hM : 1 ≤ M)
    (hy_bdd : ∀ᵐ τ ∂ν, 0 < y τ ∧ y τ ≤ M) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) :
    AEStronglyMeasurable (fun τ ↦ f (y τ)) ν := by
  let fn : ℕ → Ω → ℝ := fun n τ ↦ f (min (max (y τ) (1 / ((n : ℝ) + 1))) M)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fn n) ν := fun n ↦ by
    have hle : 1 / ((n : ℝ) + 1) ≤ M :=
      (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith) |>.trans hM
    exact (hf.comp_continuous ((continuous_id.max continuous_const).min continuous_const) fun t ↦
      lt_of_lt_of_le (by positivity) (le_min (le_max_right _ _) hle)).comp_aestronglyMeasurable hy
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas (hy_bdd.mono fun τ ⟨hpos, hle⟩ ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have h1 : 1 / ((n : ℝ) + 1) ≤ y τ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans
      hN.le
  change f (y τ) = f (min (max (y τ) (1 / ((n : ℝ) + 1))) M)
  rw [max_eq_left h1, min_eq_left hle]

/-- Measurability of `τ ↦ ρ (fun j ↦ f (w τ j))` for continuous `f` on `(0, ∞)`. -/
theorem aestronglyMeasurable_rho_comp_Ioi {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {r : ℕ} (ρ : Seminorm ℝ (Fin r → ℝ)) {w : Ω → Fin r → ℝ}
    (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν) {M : ℝ} (hM : 1 ≤ M)
    (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, 0 < w τ j ∧ w τ j ≤ M) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) :
    AEStronglyMeasurable (fun τ ↦ ρ (fun j ↦ f (w τ j))) ν := by
  have hc : ∀ j, AEStronglyMeasurable (fun τ ↦ f (w τ j)) ν := fun j ↦
    aestronglyMeasurable_comp_Ioi (hw_meas j) hM (hw_bdd.mono fun τ hτ ↦ hτ j) hf
  have heq : (fun τ j ↦ f (w τ j)) =
      ∑ j : Fin r, fun τ ↦ f (w τ j) • Pi.single j (1 : ℝ) := by
    classical
    ext τ k
    simp [Finset.sum_apply, Pi.single_apply]
  exact (continuous_seminorm_fin ρ).comp_aestronglyMeasurable
    (heq ▸ aestronglyMeasurable_sum univ fun j _ ↦ (hc j).smul_const (Pi.single j (1 : ℝ)))

private lemma integrable_comp_of_continuous_bdd {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {y : Ω → ℝ} (hy : AEStronglyMeasurable y ν) {a b : ℝ} (hab : a ≤ b)
    (hy_bdd : ∀ᵐ τ ∂ν, y τ ∈ Set.Icc a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Integrable (fun τ ↦ f (y τ)) ν := by
  have hcont : Continuous fun t ↦ f (min (max t a) b) :=
    hf.comp_continuous ((continuous_id.max continuous_const).min continuous_const) fun t ↦
      ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
  have hmeas : AEStronglyMeasurable (fun τ ↦ f (y τ)) ν :=
    (hcont.comp_aestronglyMeasurable hy).congr
      (hy_bdd.mono fun τ hτ ↦ by simp [max_eq_left hτ.1, min_eq_left hτ.2])
  obtain ⟨xMax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hf
  obtain ⟨xMin, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hf
  refine Integrable.of_bound hmeas (max |f xMin| |f xMax|) (hy_bdd.mono fun τ hτ ↦ ?_)
  have hlo : f xMin ≤ f (y τ) := hmin hτ
  have hhi : f (y τ) ≤ f xMax := hmax hτ
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (f xMin), le_max_left |f xMin| |f xMax|],
    by linarith [le_abs_self (f xMax), le_max_right |f xMin| |f xMax|]⟩

/-- Convex Jensen + symmetric-gauge dominance bridge on bounded probability integrals. -/
theorem vector_integral_submajorized_bridge {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {ρ : Seminorm ℝ (Fin r → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {x : Fin r → ℝ} {y : Ω → Fin r → ℝ} (hy_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ y τ j) ν)
    {a b : ℝ} (hab : a ≤ b) (hy_bdd : ∀ᵐ τ ∂ν, ∀ j, y τ j ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_nn : ∀ t, 0 ≤ f t)
    (hsub : TauCeti.WeaklySubmajorizedBy (f ∘ x) (fun j ↦ f (∫ τ, y τ j ∂ν))) :
    Integrable (fun τ ↦ ρ (fun j ↦ f (y τ j))) ν ∧
      ρ (f ∘ x) ≤ ∫ τ, ρ (fun j ↦ f (y τ j)) ∂ν := by
  have hf_cont : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
  have hy_int : ∀ j, Integrable (fun τ ↦ y τ j) ν := fun j ↦
    Integrable.of_bound (hy_meas j) (max |a| |b|) (hy_bdd.mono fun τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hτ j).1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [(hτ j).2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hfy_int : ∀ j, Integrable (fun τ ↦ f (y τ j)) ν := fun j ↦
    integrable_comp_of_continuous_bdd (hy_meas j) hab (hy_bdd.mono fun τ hτ ↦ hτ j)
      hf_cont.continuousOn
  have hjensen : ∀ j, f (∫ τ, y τ j ∂ν) ≤ ∫ τ, f (y τ j) ∂ν := fun j ↦
    hf_conv.map_integral_le hf_cont.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hy_int j) (hfy_int j)
  exact ⟨(seminorm_integral_le ν ρ hfy_int).1,
    symmetricGauge_integral_le_of_weaklySubmajorizedBy ν hρ (fun j ↦ hf_nn _) hfy_int
      (hsub.trans (TauCeti.WeaklySubmajorizedBy.of_le hjensen))⟩

/-- Convexity of `u ↦ log (exp u + δ)` on `ℝ` for `δ > 0`. -/
theorem convexOn_log_exp_add {δ : ℝ} (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (fun u ↦ Real.log (Real.exp u + δ)) := by
  let φ : ℝ → ℝ := fun u ↦ Real.log (Real.exp u + δ)
  let φ' : ℝ → ℝ := fun u ↦ Real.exp u / (Real.exp u + δ)
  have hderiv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦
    ((Real.hasDerivAt_exp u).add_const δ).log (add_pos (Real.exp_pos u) hδ).ne'
  refine MonotoneOn.convexOn_of_deriv convex_univ
    ((Continuous.log (Real.continuous_exp.add continuous_const)
      fun u ↦ (add_pos (Real.exp_pos u) hδ).ne').continuousOn)
    (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) ?_
  rw [interior_univ, show deriv φ = φ' from funext fun u ↦ (hderiv u).deriv]
  intro u _ v _ huv
  have h1 : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have hp1 : 0 < Real.exp u + δ := add_pos (Real.exp_pos u) hδ
  have hp2 : 0 < Real.exp v + δ := add_pos (Real.exp_pos v) hδ
  rw [div_le_div_iff₀ hp1 hp2]; nlinarith

private lemma convexOn_univ_monotone_or_antitone_atBot {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) :
    Monotone φ ∨
      ∃ u₀ : ℝ, ∃ s > 0, AntitoneOn φ (Set.Iic u₀) ∧
        (∀ u ≤ u₀, φ u₀ + s * (u₀ - u) ≤ φ u) ∧ Tendsto φ atBot atTop := by
  by_cases hmono : Monotone φ
  · exact Or.inl hmono
  · right
    simp only [Monotone, not_forall, not_le] at hmono
    obtain ⟨u₁, u₂, hu12, hgt⟩ := hmono
    have hu12_lt : u₁ < u₂ := lt_of_le_of_ne hu12 fun h ↦ by subst h; exact lt_irrefl _ hgt
    set s : ℝ := (φ u₁ - φ u₂) / (u₂ - u₁)
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hgt) (sub_pos.mpr hu12_lt)
    have hslope : ∀ u < u₁, φ u₁ + s * (u₁ - u) ≤ φ u := fun u hu ↦ by
      have h1 := hφ.slope_mono_adjacent (Set.mem_univ u) (Set.mem_univ u₂) hu hu12_lt
      rw [show (φ u₂ - φ u₁) / (u₂ - u₁) = -s by dsimp [s]; ring] at h1
      have h2 := (div_le_iff₀ (sub_pos.mpr hu)).mp h1
      linarith
    refine ⟨u₁, s, hs_pos, fun x hx y hy hxy ↦ ?_, fun u hu ↦ ?_,
      tendsto_atBot_atTop.mpr fun B ↦ ?_⟩
    · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · exact le_rfl
      · have hsl : (φ y - φ x) / (y - x) < 0 := by
          rcases eq_or_lt_of_le hy with rfl | hy_lt
          · have h1 := hφ.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ u₂) hxy_lt hu12_lt
            rw [show (φ u₂ - φ y) / (u₂ - y) = -s by dsimp [s]; ring] at h1
            exact h1.trans_lt (neg_lt_zero.mpr hs_pos)
          · have h1 :=
              (hφ.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ u₁) hxy_lt hy_lt).trans
              (hφ.slope_mono_adjacent (Set.mem_univ y) (Set.mem_univ u₂) hy_lt hu12_lt)
            rw [show (φ u₂ - φ u₁) / (u₂ - u₁) = -s by dsimp [s]; ring] at h1
            exact h1.trans_lt (neg_lt_zero.mpr hs_pos)
        by_contra hlt; push Not at hlt
        exact absurd hsl (not_lt.mpr (div_nonneg (sub_nonneg.mpr hlt.le) (sub_pos.mpr hxy_lt).le))
    · rcases eq_or_lt_of_le hu with rfl | hu_lt
      · simp
      · exact hslope u hu_lt
    · refine ⟨min u₁ (u₁ - (B - φ u₁) / s), fun x hx ↦ ?_⟩
      have hx1 : x ≤ u₁ := hx.trans (min_le_left _ _)
      have hx2 : (B - φ u₁) / s ≤ u₁ - x := by linarith [hx.trans (min_le_right _ _)]
      have hmul : B - φ u₁ ≤ s * (u₁ - x) := by
        simpa [mul_div_cancel₀ _ hs_pos.ne'] using mul_le_mul_of_nonneg_left hx2 hs_pos.le
      linarith [eq_or_lt_of_le hx1 |>.elim (fun h ↦ by subst h; simp) (hslope x)]

private lemma not_tendsto_nhds_of_atTop {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    (hTop : Tendsto f l atTop) {L : ℝ} (hL : Tendsto f l (𝓝 L)) : False := by
  obtain ⟨x, hx1, hx2⟩ :=
    ((tendsto_atTop.mp hTop (L + 1)).and (Metric.tendsto_nhds.mp hL 1 one_pos)).exists
  rw [Real.dist_eq, abs_lt] at hx2; linarith

private lemma exists_tendsto_of_monotoneOn_Ioi {f : ℝ → ℝ} (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_mono : MonotoneOn f (Set.Ioi 0)) : ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  set L := sInf (f '' Set.Ioo 0 1)
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  have hne : (f '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨f (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hδ_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
  refine ⟨δ, hδ.1, fun {x} hx hxδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hx] at hxδ
  have hL_le : L ≤ f x := csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hf_nn y hy.1⟩
    ⟨x, ⟨hx, hxδ.trans hδ.2⟩, rfl⟩
  have hfx_le : f x ≤ f δ := hf_mono hx hδ.1 hxδ.le
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- If `g ∘ exp` is convex and `g` has no finite right limit at `0`, then `g` is antitone with
a logarithmic lower bound on `(0, ε]`. -/
theorem exists_antitoneOn_Ioc_and_slope_of_convexOn_exp {g : ℝ → ℝ}
    (hg_nn : ∀ x > 0, 0 ≤ g x) (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)))
    (hg_nlim : ¬ ∃ L : ℝ, Tendsto g (𝓝[>] 0) (𝓝 L)) :
    ∃ ε > 0, ∃ s > 0, AntitoneOn g (Set.Ioc 0 ε) ∧
      ∀ x ∈ Set.Ioc 0 ε, g ε + s * (Real.log ε - Real.log x) ≤ g x := by
  rcases convexOn_univ_monotone_or_antitone_atBot hg_conv with hmono | ⟨u₀, s, hs, hanti, hlin, _⟩
  · exact absurd (exists_tendsto_of_monotoneOn_Ioi hg_nn fun x hx y hy hxy ↦ by
      simpa only [Real.exp_log hx, Real.exp_log hy] using hmono (Real.log_le_log hx hxy)) hg_nlim
  · refine ⟨Real.exp u₀, Real.exp_pos u₀, s, hs, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
    · simpa only [Real.exp_log hx.1, Real.exp_log hy.1] using
        hanti ((Real.log_le_log hx.1 hx.2).trans_eq (Real.log_exp u₀))
          ((Real.log_le_log hy.1 hy.2).trans_eq (Real.log_exp u₀)) (Real.log_le_log hx.1 hxy)
    · have hle := hlin (Real.log x) ((Real.log_le_log hx.1 hx.2).trans_eq (Real.log_exp u₀))
      simpa only [Real.exp_log hx.1, Real.log_exp] using hle

/-- If `log ∘ f ∘ exp` is convex and `f` has no finite right limit at `0`, then `f` is antitone
with a logarithmic lower bound on `(0, ε]`. -/
theorem exists_antitoneOn_Ioc_and_slope_of_log_convexOn_exp {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))))
    (hf_nlim : ¬ ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L)) :
    ∃ ε > 0, ∃ s > 0, AntitoneOn f (Set.Ioc 0 ε) ∧
      ∀ x ∈ Set.Ioc 0 ε, Real.log (f ε) + s * (Real.log ε - Real.log x) ≤ Real.log (f x) := by
  rcases convexOn_univ_monotone_or_antitone_atBot hf_conv with hmono | ⟨u₀, s, hs, hanti, hlin, _⟩
  · refine absurd (exists_tendsto_of_monotoneOn_Ioi (fun x hx ↦ (hf_pos x hx).le)
      fun x hx y hy hxy ↦ ?_) hf_nlim
    have hlog := hmono (Real.log_le_log hx hxy)
    simp only [Real.exp_log hx, Real.exp_log hy] at hlog
    exact (Real.log_le_log_iff (hf_pos x hx) (hf_pos y hy)).mp hlog
  · refine ⟨Real.exp u₀, Real.exp_pos u₀, s, hs, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
    · have hlog := hanti ((Real.log_le_log hx.1 hx.2).trans_eq (Real.log_exp u₀))
        ((Real.log_le_log hy.1 hy.2).trans_eq (Real.log_exp u₀)) (Real.log_le_log hx.1 hxy)
      simp only [Real.exp_log hx.1, Real.exp_log hy.1] at hlog
      exact (Real.log_le_log_iff (hf_pos y hy.1) (hf_pos x hx.1)).mp hlog
    · have hle := hlin (Real.log x) ((Real.log_le_log hx.1 hx.2).trans_eq (Real.log_exp u₀))
      simpa only [Real.exp_log hx.1, Real.log_exp] using hle

/-- Convex `g ∘ exp` with a finite right limit at `0` is monotone on `ℝ`. -/
theorem monotone_of_convexOn_exp_tendsto {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u)))
    {L : ℝ} (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 L)) : Monotone (fun u ↦ g (Real.exp u)) := by
  rcases convexOn_univ_monotone_or_antitone_atBot hg_conv with hmono | ⟨_, _, _, _, _, htop⟩
  · exact hmono
  · exact False.elim (not_tendsto_nhds_of_atTop htop (hg_lim.comp Real.tendsto_exp_atBot_nhdsGT))

/-- Convex `log ∘ f ∘ exp` with a finite right limit at `0` is monotone on `ℝ`. -/
theorem monotone_of_log_convexOn_exp_tendsto {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u))))
    {L : ℝ} (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    Monotone (fun u ↦ Real.log (f (Real.exp u))) := by
  rcases convexOn_univ_monotone_or_antitone_atBot hf_conv with hmono | ⟨_, _, _, _, _, htop⟩
  · exact hmono
  · refine False.elim (not_tendsto_nhds_of_atTop ?_ (hf_lim.comp Real.tendsto_exp_atBot_nhdsGT))
    rw [show (f ∘ Real.exp) = fun u ↦ Real.exp (Real.log (f (Real.exp u))) from
      funext fun u ↦ (Real.exp_log (hf_pos _ (Real.exp_pos u))).symm]
    exact Real.tendsto_exp_atTop.comp htop

end Helpers

/-! ### 2. Additive Integral-Average Majorization -/

section AdditiveMajorization

/-- Forward direction of Theorem 4: weak submajorization
`tEigVec hC ≺_w ∫ tEigVec (hD τ) dν` yields integrability and `tUINorm ρ (tCfc f C) ≤ ∫ ...`
for every symmetric gauge `ρ` and nonnegative nondecreasing convex `f : ℝ → ℝ`. -/
theorem weakSubmajorized_integral_tUINorm_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p ℝ} (hD : ∀ τ, IsSymmetric (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tEigVec (hD τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : TauCeti.WeaklySubmajorizedBy (tEigVec hC) (fun j ↦ ∫ τ, tEigVec (hD τ) j ∂ν))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_mono : Monotone f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    Integrable (fun τ ↦ tUINorm ρ (tCfc f (D τ))) ν ∧
      tUINorm ρ (tCfc f C) ≤ ∫ τ, tUINorm ρ (tCfc f (D τ)) ∂ν := by
  obtain ⟨M, hM⟩ := hD_bdd
  have hy_bdd : ∀ᵐ τ ∂ν, ∀ j, tEigVec (hD τ) j ∈ Set.Icc (-max M 0) (max M 0) :=
    hM.mono fun τ hτ j ↦ abs_le.mp ((abs_tEigVec_le_tOpNorm (hD τ) j).trans
      (hτ.trans (le_max_left M 0)))
  have hvec := vector_integral_submajorized_bridge ν hρ
    (fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hD_meas)
    (by linarith [le_max_right M 0]) hy_bdd hf_conv hf_nn
    (TauCeti.WeaklySubmajorizedBy.comp_convexOn_mono hmaj hf_conv (hf_mono.monotoneOn Set.univ)
      (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _))
  have heq_D : (fun τ ↦ tUINorm ρ (tCfc f (D τ))) = fun τ ↦ ρ (fun j ↦ f (tEigVec (hD τ) j)) :=
    funext fun τ ↦ by
      rw [tUINorm_tCfc_of_isSymmetricGauge hρ f (isHermitian_iff_isSymmetric.mpr (hD τ)),
        ← tEigVec_def]; rfl
  rw [heq_D, tUINorm_tCfc_of_isSymmetricGauge hρ f (isHermitian_iff_isSymmetric.mpr hC),
    ← tEigVec_def]
  exact hvec

/-- Theorem 4: integral-average weak submajorization
equivalence over all symmetric gauges and nonnegative nondecreasing convex `f : ℝ → ℝ`. -/
theorem weakSubmajorized_integral_iff_forall_tUINorm {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p ℝ} (hD : ∀ τ, IsSymmetric (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tEigVec (hD τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M) :
    TauCeti.WeaklySubmajorizedBy (tEigVec hC) (fun j ↦ ∫ τ, tEigVec (hD τ) j ∂ν) ↔
      ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → Monotone f → (∀ x, 0 ≤ f x) →
          tUINorm ρ (tCfc f C) ≤ ∫ τ, tUINorm ρ (tCfc f (D τ)) ∂ν := by
  refine ⟨fun hmaj ρ hρ f hfc hfm hfn ↦
    (weakSubmajorized_integral_tUINorm_le ν hC hD hD_meas hD_bdd hmaj hρ hfc hfm hfn).2,
    fun hall ↦ ?_⟩
  obtain ⟨M, hM⟩ := hD_bdd
  obtain ⟨hD_int, hmean_anti⟩ := tEigVec_integrable_and_antitone ν hD hD_meas ⟨M, hM⟩
  set c : ℝ := max M 0 + tOpNorm C + 1
  set f : ℝ → ℝ := fun x ↦ max (x + c) 0
  have hf_conv : ConvexOn ℝ Set.univ f :=
    ((convexOn_id convex_univ).add (convexOn_const c convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hf_mono : Monotone f := fun _ _ h ↦ max_le_max_right 0 (by linarith)
  have hcC : ∀ j, 0 ≤ tEigVec hC j + c := fun j ↦ by
    linarith [(abs_le.mp (abs_tEigVec_le_tOpNorm hC j)).1, le_max_right M 0]
  have hcD : ∀ᵐ τ ∂ν, ∀ j, 0 ≤ tEigVec (hD τ) j + c :=
    hM.mono fun τ hτ j ↦ by
      linarith [(abs_le.mp ((abs_tEigVec_le_tOpNorm (hD τ) j).trans hτ)).1,
        le_max_left M 0, tOpNorm_nonneg C]
  rw [TauCeti.weaklySubmajorizedBy_def, TauCeti.decSort_eq_self_of_antitone (tEigVec_antitone hC),
    TauCeti.decSort_eq_self_of_antitone hmean_anti]
  intro k
  have hle := hall (kyFanGaugeSeminorm (p * m) k) (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k)
    f hf_conv hf_mono (fun _ ↦ le_max_right _ _)
  have heval : ∀ {A : Tensor3D (Fin m) (Fin m) p ℝ} (hA : IsSymmetric A),
      (∀ j, 0 ≤ tEigVec hA j + c) →
      tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc f A) =
        (∑ j : Fin (p * m) with j.val < k, tEigVec hA j) +
          (#(univ.filter fun j : Fin (p * m) ↦ j.val < k) : ℝ) * c := fun hA hpos ↦ by
    rw [tUINorm_tCfc_of_isSymmetricGauge (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) f
      (isHermitian_iff_isSymmetric.mpr hA), ← tEigVec_def hA, kyFanGaugeSeminorm_apply]
    have habs : (fun j ↦ |(f ∘ tEigVec hA) j|) = fun j ↦ tEigVec hA j + c :=
      funext fun j ↦ by simp [f, max_eq_left (hpos j), abs_of_nonneg (hpos j)]
    have hsort : TauCeti.decSort (fun j ↦ |(f ∘ tEigVec hA) j|) = fun j ↦ tEigVec hA j + c := by
      rw [habs]; exact TauCeti.decSort_eq_self_of_antitone fun _ _ h ↦ by
        linarith [tEigVec_antitone hA h]
    rw [hsort, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hrhs : ∫ τ, tUINorm (kyFanGaugeSeminorm (p * m) k) (tCfc f (D τ)) ∂ν =
      TauCeti.prefixSum k (fun j ↦ ∫ τ, tEigVec (hD τ) j ∂ν) +
        (#(univ.filter fun j : Fin (p * m) ↦ j.val < k) : ℝ) * c := by
    have hsum_int : Integrable (fun τ ↦ ∑ j : Fin (p * m) with j.val < k, tEigVec (hD τ) j) ν :=
      finset_integrable_sum fun j _ ↦ hD_int j
    rw [integral_congr_ae (hcD.mono fun τ hτ ↦ heval (hD τ) hτ),
      integral_add hsum_int (integrable_const _),
      finset_integral_sum fun j _ ↦ hD_int j, integral_const, probReal_univ, one_smul,
      TauCeti.prefixSum_def]
  rw [heval hC hcC, hrhs] at hle
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  rw [TauCeti.prefixSum_def] at hle
  linarith

/-- Forward direction of Theorem 5: majorization
`tEigVec hC ≺ ∫ tEigVec (hD τ) dν` yields integrability and `tUINorm ρ (tCfc f C) ≤ ∫ ...`
for every symmetric gauge `ρ` and nonnegative convex `f : ℝ → ℝ`. -/
theorem majorized_integral_tUINorm_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p ℝ} (hD : ∀ τ, IsSymmetric (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tEigVec (hD τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M)
    (hmaj : TauCeti.MajorizedBy (tEigVec hC) (fun j ↦ ∫ τ, tEigVec (hD τ) j ∂ν))
    {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_nn : ∀ x, 0 ≤ f x) :
    Integrable (fun τ ↦ tUINorm ρ (tCfc f (D τ))) ν ∧
      tUINorm ρ (tCfc f C) ≤ ∫ τ, tUINorm ρ (tCfc f (D τ)) ∂ν := by
  obtain ⟨M, hM⟩ := hD_bdd
  have hy_bdd : ∀ᵐ τ ∂ν, ∀ j, tEigVec (hD τ) j ∈ Set.Icc (-max M 0) (max M 0) :=
    hM.mono fun τ hτ j ↦ abs_le.mp ((abs_tEigVec_le_tOpNorm (hD τ) j).trans
      (hτ.trans (le_max_left M 0)))
  have hvec := vector_integral_submajorized_bridge ν hρ
    (fun j ↦ (continuous_apply j).comp_aestronglyMeasurable hD_meas)
    (by linarith [le_max_right M 0]) hy_bdd hf_conv hf_nn
    (hmaj.weaklySubmajorizedBy_comp_convexOn hf_conv fun _ ↦ Set.mem_univ _)
  have heq_D : (fun τ ↦ tUINorm ρ (tCfc f (D τ))) = fun τ ↦ ρ (fun j ↦ f (tEigVec (hD τ) j)) :=
    funext fun τ ↦ by
      rw [tUINorm_tCfc_of_isSymmetricGauge hρ f (isHermitian_iff_isSymmetric.mpr (hD τ)),
        ← tEigVec_def]; rfl
  rw [heq_D, tUINorm_tCfc_of_isSymmetricGauge hρ f (isHermitian_iff_isSymmetric.mpr hC),
    ← tEigVec_def]
  exact hvec

/-- Theorem 5: integral-average majorization equivalence
over all symmetric gauges and nonnegative convex `f : ℝ → ℝ`. -/
theorem majorized_integral_iff_forall_tUINorm {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {p m : ℕ} [NeZero p]
    {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C)
    {D : Ω → Tensor3D (Fin m) (Fin m) p ℝ} (hD : ∀ τ, IsSymmetric (D τ))
    (hD_meas : AEStronglyMeasurable (fun τ ↦ tEigVec (hD τ)) ν)
    (hD_bdd : ∃ M : ℝ, ∀ᵐ τ ∂ν, tOpNorm (D τ) ≤ M) :
    TauCeti.MajorizedBy (tEigVec hC) (fun j ↦ ∫ τ, tEigVec (hD τ) j ∂ν) ↔
      ∀ (ρ : Seminorm ℝ (Fin (p * m) → ℝ)), ρ.IsSymmetricGauge →
        ∀ (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → (∀ x, 0 ≤ f x) →
          tUINorm ρ (tCfc f C) ≤ ∫ τ, tUINorm ρ (tCfc f (D τ)) ∂ν := by
  refine ⟨fun hmaj ρ hρ f hfc hfn ↦
    (majorized_integral_tUINorm_le ν hC hD hD_meas hD_bdd hmaj hρ hfc hfn).2, fun hall ↦ ?_⟩
  have hwsub : TauCeti.WeaklySubmajorizedBy (tEigVec hC) (fun j ↦ ∫ τ, tEigVec (hD τ) j ∂ν) :=
    (weakSubmajorized_integral_iff_forall_tUINorm ν hC hD hD_meas hD_bdd).mpr
      fun ρ hρ f hfc _ hfn ↦ hall ρ hρ f hfc hfn
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨hwsub, le_antisymm hwsub.sum_le ?_⟩
  obtain ⟨M, hM⟩ := hD_bdd
  obtain ⟨hD_int, _⟩ := tEigVec_integrable_and_antitone ν hD hD_meas ⟨M, hM⟩
  set c : ℝ := max M 0 + tOpNorm C + 1
  set f : ℝ → ℝ := fun x ↦ max (c - x) 0
  have hf_conv : ConvexOn ℝ Set.univ f :=
    ((convexOn_const c convex_univ).sub (concaveOn_id convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hcC : ∀ j, 0 ≤ c - tEigVec hC j := fun j ↦ by
    linarith [(abs_le.mp (abs_tEigVec_le_tOpNorm hC j)).2, le_max_right M 0]
  have hcD : ∀ᵐ τ ∂ν, ∀ j, 0 ≤ c - tEigVec (hD τ) j :=
    hM.mono fun τ hτ j ↦ by
      linarith [(abs_le.mp ((abs_tEigVec_le_tOpNorm (hD τ) j).trans hτ)).2,
        le_max_left M 0, tOpNorm_nonneg C]
  have hle := hall (kyFanGaugeSeminorm (p * m) (p * m))
    (isSymmetricGauge_kyFanGaugeSeminorm (p * m) (p * m)) f hf_conv (fun _ ↦ le_max_right _ _)
  have heval : ∀ {A : Tensor3D (Fin m) (Fin m) p ℝ} (hA : IsSymmetric A),
      (∀ j, 0 ≤ c - tEigVec hA j) →
      tUINorm (kyFanGaugeSeminorm (p * m) (p * m)) (tCfc f A) =
        ((p * m : ℕ) : ℝ) * c - ∑ j : Fin (p * m), tEigVec hA j := fun hA hpos ↦ by
    have hfilt : (univ.filter fun j : Fin (p * m) ↦ j.val < p * m) = univ := by ext j; simp
    rw [tUINorm_tCfc_of_isSymmetricGauge (isSymmetricGauge_kyFanGaugeSeminorm (p * m) (p * m)) f
      (isHermitian_iff_isSymmetric.mpr hA), ← tEigVec_def hA, kyFanGaugeSeminorm_apply, hfilt,
      TauCeti.sum_decSort]
    simp only [Function.comp_apply, f, max_eq_left (hpos _), abs_of_nonneg (hpos _),
      sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
  have hrhs : ∫ τ, tUINorm (kyFanGaugeSeminorm (p * m) (p * m)) (tCfc f (D τ)) ∂ν =
      ((p * m : ℕ) : ℝ) * c - ∑ j : Fin (p * m), ∫ τ, tEigVec (hD τ) j ∂ν := by
    have hsum_int : Integrable (fun τ ↦ ∑ j : Fin (p * m), tEigVec (hD τ) j) ν :=
      finset_integrable_sum fun j _ ↦ hD_int j
    rw [integral_congr_ae (hcD.mono fun τ hτ ↦ heval (hD τ) hτ),
      integral_sub (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
      finset_integral_sum fun j _ ↦ hD_int j]
  rw [heval hC hcC, hrhs] at hle; linarith

end AdditiveMajorization

/-! ### 3. Shared Log-Majorization and Convex-Exponential Continuity Helpers -/

section LogMajorizationHelpers

private lemma finset_prod_lt_of_nonneg_lt {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨a, ha⟩ := hs
  rw [← insert_erase ha, prod_insert (notMem_erase a s), prod_insert (notMem_erase a s)]
  have htle : ∏ i ∈ s.erase a, f i ≤ ∏ i ∈ s.erase a, g i := Finset.prod_le_prod₀
    (fun i hi ↦ hf i (mem_of_mem_erase hi)) (fun i hi ↦ (hfg i (mem_of_mem_erase hi)).le)
  have htpos : 0 < ∏ i ∈ s.erase a, g i :=
    prod_pos fun i hi ↦ (hf i (mem_of_mem_erase hi)).trans_lt (hfg i (mem_of_mem_erase hi))
  exact (mul_le_mul_of_nonneg_left htle (hf a ha)).trans_lt
    (mul_lt_mul_of_pos_right (hfg a ha) htpos)

/-- Adding a positive constant `δ` strictly increases `expIntegralLog ν h` for bounded `h ≥ 0`. -/
theorem expIntegralLog_strict_lt_add {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {h : Ω → ℝ} (hh : AEStronglyMeasurable h ν) {M : ℝ}
    (hbdd : ∀ᵐ τ ∂ν, 0 ≤ h τ ∧ h τ ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    expIntegralLog ν h < expIntegralLog ν (fun τ ↦ h τ + δ) := by
  have hplus := expIntegralLog_of_pos_bdd (M := M + δ) ν (hh.add_const δ) hδ
    (hbdd.mono fun τ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
  have hpos_rhs : δ ≤ expIntegralLog ν (fun τ ↦ h τ + δ) := by
    rw [hplus.2]; conv_lhs => rw [← Real.exp_log hδ]
    rw [Real.exp_le_exp]
    have hle := integral_mono_ae (integrable_const (Real.log δ)) hplus.1
      (hbdd.mono fun τ ⟨_, _⟩ ↦ Real.log_le_log hδ (by linarith))
    rwa [integral_const, probReal_univ, one_smul] at hle
  rcases (expIntegralLog_nonneg ν h).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hδ.trans_le hpos_rhs
  · rw [expIntegralLog_pos_iff] at hpos
    rw [expIntegralLog_eq_exp_of_ae_pos_integrable hpos.1 hpos.2, hplus.2, Real.exp_lt_exp]
    have hdiff_pos : ∀ᵐ τ ∂ν, 0 < Real.log (h τ + δ) - Real.log (h τ) :=
      hpos.1.mono fun τ hτ ↦ sub_pos.mpr (Real.log_lt_log hτ (by linarith))
    have hdiff_int : Integrable (fun τ ↦ Real.log (h τ + δ) - Real.log (h τ)) ν :=
      hplus.1.sub hpos.2
    have hint_nn : 0 ≤ ∫ τ, Real.log (h τ + δ) - Real.log (h τ) ∂ν :=
      integral_nonneg_of_ae (hdiff_pos.mono fun _ h ↦ h.le)
    have hint_ne : ∫ τ, Real.log (h τ + δ) - Real.log (h τ) ∂ν ≠ 0 := by
      intro h0'
      obtain ⟨τ, h1, h2⟩ := (hdiff_pos.and ((integral_eq_zero_iff_of_nonneg_ae
        (hdiff_pos.mono fun _ h ↦ h.le) hdiff_int).mp h0')).exists
      exact h1.ne' h2
    rw [integral_sub hplus.1 hpos.2] at hint_nn hint_ne
    linarith [lt_of_le_of_ne hint_nn hint_ne.symm]

/-- Positive perturbation preservation for weak log-majorization against `expIntegralLog`. -/
theorem exists_pos_shift_isLogMajorizedBy {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {r : ℕ} {x : Fin r → ℝ}
    {w : Ω → Fin r → ℝ} (hw_meas : ∀ j, AEStronglyMeasurable (fun τ ↦ w τ j) ν) {M : ℝ}
    (hw_bdd : ∀ᵐ τ ∂ν, ∀ j, 0 ≤ w τ j ∧ w τ j ≤ M)
    (hmaj : ∀ k : ℕ, (∏ j : Fin r with j.val < k, x j) ≤
      ∏ j : Fin r with j.val < k, expIntegralLog ν (fun τ ↦ w τ j))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Set.Ioc 0 δ,
      ∀ k : ℕ, (∏ j : Fin r with j.val < k, (x j + ε)) ≤
        ∏ j : Fin r with j.val < k, Real.exp (∫ τ, Real.log (w τ j + δ) ∂ν) := by
  let z : Fin r → ℝ := fun j ↦ Real.exp (∫ τ, Real.log (w τ j + δ) ∂ν)
  have hlt_j : ∀ j : Fin r, expIntegralLog ν (fun τ ↦ w τ j) < z j := fun j ↦ by
    have hplus := expIntegralLog_of_pos_bdd (M := M + δ) ν ((hw_meas j).add_const δ) hδ
      (hw_bdd.mono fun τ hτ ↦ hτ j |> fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
    rw [show z j = expIntegralLog ν (fun τ ↦ w τ j + δ) from hplus.2.symm]
    exact expIntegralLog_strict_lt_add ν (hw_meas j) (hw_bdd.mono fun τ hτ ↦ hτ j) hδ
  have hev : ∀ k ∈ range (r + 1), ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∏ j : Fin r with j.val < k, (x j + ε)) ≤ ∏ j : Fin r with j.val < k, z j := by
    intro k _
    let s : Finset (Fin r) := univ.filter fun j : Fin r ↦ j.val < k
    by_cases hs : s.Nonempty
    · have hlt : (∏ j ∈ s, x j) < ∏ j ∈ s, z j :=
        (hmaj k).trans_lt (finset_prod_lt_of_nonneg_lt hs
          (fun j _ ↦ expIntegralLog_nonneg ν _) (fun j _ ↦ hlt_j j))
      have hcont : Continuous fun ε : ℝ ↦ ∏ j ∈ s, (x j + ε) :=
        finset_continuous_prod s fun j _ ↦ continuous_const.add continuous_id
      have htend : Tendsto (fun ε : ℝ ↦ ∏ j ∈ s, (x j + ε)) (𝓝 0) (𝓝 (∏ j ∈ s, x j)) := by
        simpa only [add_zero] using hcont.tendsto 0
      exact (htend.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
    · rw [not_nonempty_iff_eq_empty] at hs
      exact Eventually.of_forall fun _ ↦ by simp [s, hs]
  obtain ⟨η, hη, hη_spec⟩ :=
    Metric.eventually_nhds_iff.mp ((eventually_all_finset (range (r + 1))).mpr hev)
  refine ⟨min δ (η / 2), ⟨lt_min hδ (half_pos hη), min_le_left _ _⟩, fun k ↦ ?_⟩
  have hdist : dist (min δ (η / 2)) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min hδ (half_pos hη))]
    exact (min_le_right _ _).trans_lt (half_lt_self hη)
  have hmin := hη_spec hdist (min k r) (mem_range.mpr (Nat.lt_succ_of_le (min_le_right k r)))
  have hfilt : (univ.filter fun j : Fin r ↦ j.val < k) =
      univ.filter fun j : Fin r ↦ j.val < min k r := by
    ext j; simp only [mem_filter, mem_univ, true_and, lt_min_iff]
    exact ⟨fun h ↦ ⟨h, j.isLt⟩, fun h ↦ h.1⟩
  rwa [hfilt]

/-- Composition of `Real.exp` with a convex function on `ℝ` is convex on `ℝ`. -/
theorem convexOn_exp_comp {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ConvexOn ℝ Set.univ (fun u ↦ Real.exp (φ u)) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦
    (Real.exp_le_exp.mpr (hφ.2 trivial trivial ha hb hab)).trans
      (convexOn_exp.2 trivial trivial ha hb hab)⟩

/-- Convexity of `g ∘ exp` on `ℝ` implies continuity of `g` on `(0, ∞)`. -/
theorem continuousOn_Ioi_of_convexOn_exp {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ (fun u ↦ g (Real.exp u))) : ContinuousOn g (Set.Ioi 0) := by
  have hc : Continuous fun u ↦ g (Real.exp u) := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  refine (hc.continuousOn.comp (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦
    (Real.continuousAt_log hx.ne').continuousWithinAt) (Set.mapsTo_univ _ _)).congr ?_
  intro x hx; simp [Function.comp_apply, Real.exp_log hx]

/-- Convexity of `log ∘ f ∘ exp` on `ℝ` with `f > 0` on `(0, ∞)` implies continuity of `f` on
`(0, ∞)`. -/
theorem continuousOn_Ioi_of_log_convexOn_exp {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf : ConvexOn ℝ Set.univ (fun u ↦ Real.log (f (Real.exp u)))) :
    ContinuousOn f (Set.Ioi 0) := by
  have hc : Continuous fun u ↦ Real.exp (Real.log (f (Real.exp u))) :=
    Real.continuous_exp.comp (continuousOn_univ.mp (hf.continuousOn isOpen_univ))
  refine (hc.continuousOn.comp (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦
    (Real.continuousAt_log hx.ne').continuousWithinAt) (Set.mapsTo_univ _ _)).congr ?_
  intro x hx; simp [Function.comp_apply, Real.exp_log hx, Real.exp_log (hf_pos x hx)]

/-- Passage to the limit under `expIntegralLog` for uniformly bounded nonnegative converging
sequences. -/
theorem le_expIntegralLog_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {h : Ω → ℝ} {hSeq : ℕ → Ω → ℝ}
    (hh_meas : AEStronglyMeasurable h ν) (hn_meas : ∀ n, AEStronglyMeasurable (hSeq n) ν)
    {B : ℝ} (hB : 0 ≤ B) (hh_bdd : ∀ᵐ τ ∂ν, 0 ≤ h τ ∧ h τ ≤ B)
    (hn_bdd : ∀ n, ∀ᵐ τ ∂ν, 0 ≤ hSeq n τ ∧ hSeq n τ ≤ B)
    (h_lim : ∀ᵐ τ ∂ν, Tendsto (fun n ↦ hSeq n τ) atTop (𝓝 (h τ)))
    {L : ℝ} {LSeq : ℕ → ℝ} (hL_lim : Tendsto LSeq atTop (𝓝 L))
    (hle : ∀ n, LSeq n ≤ expIntegralLog ν (hSeq n)) : L ≤ expIntegralLog ν h := by
  have hstep : ∀ k : ℕ, L ≤ Real.exp (∫ τ, Real.log (h τ + 1 / ((k : ℝ) + 1)) ∂ν) := fun k ↦ by
    set η : ℝ := 1 / ((k : ℝ) + 1)
    have hη : 0 < η := by positivity
    have hint_lim : Tendsto (fun n ↦ ∫ τ, Real.log (hSeq n τ + η) ∂ν) atTop
        (𝓝 (∫ τ, Real.log (h τ + η) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ max |Real.log η| |Real.log (B + η)|)
        (fun n ↦ (Real.measurable_log.comp_aemeasurable
          ((hn_meas n).add_const η).aemeasurable).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ (hn_bdd n).mono fun τ ⟨h0, hleB⟩ ↦ ?_)
        ((hh_bdd.and h_lim).mono fun τ ⟨⟨hh0, _⟩, hτ⟩ ↦
          ((Real.continuousAt_log (by linarith : h τ + η ≠ 0)).tendsto).comp (hτ.add_const η))
      · rw [Real.norm_eq_abs, abs_le]
        have h1 : Real.log η ≤ Real.log (hSeq n τ + η) := Real.log_le_log hη (by linarith)
        have h2 : Real.log (hSeq n τ + η) ≤ Real.log (B + η) :=
          Real.log_le_log (by linarith) (by linarith)
        exact ⟨by linarith [neg_abs_le (Real.log η), le_max_left |Real.log η| |Real.log (B + η)|],
          by linarith [le_abs_self (Real.log (B + η)),
            le_max_right |Real.log η| |Real.log (B + η)|]⟩
    have hexp_lim : Tendsto (fun n ↦ expIntegralLog ν (fun τ ↦ hSeq n τ + η)) atTop
        (𝓝 (Real.exp (∫ τ, Real.log (h τ + η) ∂ν))) := by
      have heq : ∀ n, expIntegralLog ν (fun τ ↦ hSeq n τ + η) =
          Real.exp (∫ τ, Real.log (hSeq n τ + η) ∂ν) := fun n ↦
        (expIntegralLog_of_pos_bdd (M := B + η) ν ((hn_meas n).add_const η) hη
          ((hn_bdd n).mono fun τ ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)).2
      simpa only [heq, Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp hint_lim
    refine le_of_tendsto_of_tendsto hL_lim hexp_lim (Eventually.of_forall fun n ↦ ?_)
    have hint_hi : Integrable (fun τ ↦ hSeq n τ + η) ν :=
      Integrable.of_bound ((hn_meas n).add_const η) (B + η)
        ((hn_bdd n).mono fun τ ⟨h1, h2⟩ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg] <;> linarith)
    exact (hle n).trans (expIntegralLog_mono ν ((hn_meas n).add_const η) hint_hi
      (Eventually.of_forall fun τ ↦ by linarith))
  exact ge_of_tendsto (tendsto_exp_integral_log_add ν hh_meas hB hh_bdd (fun _ ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat) (Eventually.of_forall hstep)

end LogMajorizationHelpers

end Papers.arxiv_2109_10880
