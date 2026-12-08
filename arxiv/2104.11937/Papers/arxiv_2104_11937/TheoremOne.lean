module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "Non-commutative graphs based on finite-infinite system couplings: quantum error correction
   for a qubit coupled to a coherent field", arXiv:2104.11937 (v1),
   https://arxiv.org/abs/2104.11937, DOI: https://doi.org/10.1103/PhysRevA.103.042407. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11937.Prerequisites.Analysis.InnerProductSpace.GazeauKlauder
public import Papers.arxiv_2104_11937.QuantumGraphs
public import Papers.arxiv_2104_11937.JaynesCummings

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gazeau–Klauder Coherent States, Resolutions of the Identity, and Main Graph Theorem

Formalizes Section 5 (L266–343, Eqs. `resol1`, `resol2`, `ts1`, `ts2`, and Theorem 1) together
with the Section 5 statement errata of Amosov, Mokeev, and Pechen (`arXiv:2104.11937v1`) under
standard Lean axioms: Gazeau–Klauder coherent states and projections in `ℋ₁` and `ℋ₂`, Cesàro–
Bochner and WOT/ultraweak resolutions of the identity, temporal stability under `jcUnitary`,
the non-commutative operator graph and quantum anticlique `ℋ₃`, a joint non-vacuity witness,
and statement errata for the `x = R` boundary, missing `R⁻¹` weight, and cross-term typo.
-/

public section
noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2104_11937

/-! ### Private Linear-Isometry and Integrability Helpers -/

private lemma linearIsometry_adjoint_comp_self {K H : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : K →ₗᵢ[ℂ] H) (v : K) :
    ι.toContinuousLinearMap.adjoint (ι v) = v := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    ι.inner_map_map]

private lemma linearIsometry_map_tsum {K H : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : K →ₗᵢ[ℂ] H) (f : ℕ → K) :
    ι (∑' k : ℕ, f k) = ∑' k : ℕ, ι (f k) := by
  by_cases hs : Summable f
  · exact ι.toContinuousLinearMap.map_tsum hs
  · have hs' : ¬ Summable (fun k ↦ ι (f k)) := fun hsu ↦ hs <| by
      have hback : (fun k ↦ ι.toContinuousLinearMap.adjoint (ι (f k))) = f :=
        funext fun k ↦ linearIsometry_adjoint_comp_self ι (f k)
      exact hback ▸ (ι.toContinuousLinearMap.adjoint.hasSum hsu.hasSum).summable
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

private lemma isometryConjCLM_subtype_one (S : Submodule ℂ JCHilbert)
    [CompleteSpace S] [S.HasOrthogonalProjection] :
    InnerProductSpace.isometryConjCLM S.subtypeₗᵢ 1 = S.starProjection := by
  ext x
  rw [InnerProductSpace.isometryConjCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self]
  refine (Submodule.eq_starProjection_of_mem_orthogonal (K := S)
    (u := x) (v := S.subtypeₗᵢ (S.subtypeₗᵢ.toContinuousLinearMap.adjoint x))
    (S.subtypeₗᵢ.toContinuousLinearMap.adjoint x).prop fun w hw ↦ ?_).symm
  let w' : S := ⟨w, hw⟩
  change ⟪(S.subtypeₗᵢ w' : JCHilbert),
    x - S.subtypeₗᵢ.toContinuousLinearMap (S.subtypeₗᵢ.toContinuousLinearMap.adjoint x)⟫_ℂ = 0
  rw [inner_sub_right, LinearIsometry.coe_toContinuousLinearMap, S.subtypeₗᵢ.inner_map_map,
    ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, sub_self]

private lemma continuous_gazeauKlauderProj_y {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ℕ ℂ K) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R x : ℝ} (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (hx : x ∈ Set.Ico 0 R) :
    Continuous fun y : ℝ ↦ InnerProductSpace.gazeauKlauderProj b h ρ R x y :=
  continuousOn_univ.mp (((InnerProductSpace.continuousOn_gazeauKlauderProj b h hρ_int hρ_pos).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hx, trivial⟩).congr
    fun _ _ ↦ rfl)

private lemma intervalIntegrable_avgX_proj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (b : HilbertBasis ℕ ℂ K) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (L : ℝ) :
    IntervalIntegrable (fun x ↦ InnerProductSpace.gazeauKlauderTau ρ R x •
      ∫ y in (-L)..L, InnerProductSpace.gazeauKlauderProj b h ρ R x y) volume 0 r := by
  have hrr' : r < (r + R) / 2 := by linarith
  have hr'R : (r + R) / 2 < R := by linarith
  have hτ_int : IntegrableOn (InnerProductSpace.gazeauKlauderTau ρ R) (Set.Ioc 0 r) volume :=
    (InnerProductSpace.integrableOn_gazeauKlauderTau hr'R hρ_int hρ_pos).mono_set
      (Set.Ioc_subset_Ioo_right hrr')
  have hcontY : ContinuousOn
      (fun x ↦ ∫ y in (-L)..L, InnerProductSpace.gazeauKlauderProj b h ρ R x y) (Set.Icc 0 r) :=
    fun x₀ hx₀ ↦ intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun _ ↦ (1 : ℝ))
      (eventually_nhdsWithin_of_forall fun x hx ↦
        (continuous_gazeauKlauderProj_y b h hρ_int hρ_pos
          ⟨hx.1, hx.2.trans_lt hrR⟩).aestronglyMeasurable)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; filter_upwards with y _
          exact InnerProductSpace.norm_gazeauKlauderProj_le_one b h y (hr0.trans_lt hrR)
            hρ_int hρ_pos ⟨hx.1, hx.2.trans_lt hrR⟩)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun y _ ↦
        have hxy : ContinuousOn (fun x : ℝ ↦ (x, y)) (Set.Icc 0 r) :=
          (continuous_id.prodMk continuous_const).continuousOn
        ((InnerProductSpace.continuousOn_gazeauKlauderProj b h hρ_int hρ_pos).comp hxy
          fun x hx' ↦ ⟨⟨hx'.1, hx'.2.trans_lt hrR⟩, trivial⟩) x₀ hx₀)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0]
  refine (hτ_int.norm.const_mul (1 * |L - (-L)|)).mono' (hτ_int.aestronglyMeasurable.smul
    ((hcontY.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm (1 * |L - (-L)|)]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const fun y _ ↦
    InnerProductSpace.norm_gazeauKlauderProj_le_one b h y (hr0.trans_lt hrR) hρ_int hρ_pos
      ⟨hx.1.le, hx.2.trans_lt hrR⟩) (abs_nonneg _)

private lemma isometryConjCLM_gazeauKlauderAvgOp {K H : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ι : K →ₗᵢ[ℂ] H) (b : HilbertBasis ℕ ℂ K) (h : ℕ → ℝ) {ρ : ℝ → ℝ}
    {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (L : ℝ) :
    ((2 * L)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..r, InnerProductSpace.gazeauKlauderTau ρ R x •
        ∫ y in (-L)..L, InnerProductSpace.isometryConjCLM ι
          (InnerProductSpace.gazeauKlauderProj b h ρ R x y) =
      InnerProductSpace.isometryConjCLM ι
        (InnerProductSpace.gazeauKlauderAvgOp b h ρ R r L) := by
  let Φ : (K →L[ℂ] K) →L[ℝ] (H →L[ℂ] H) :=
    (InnerProductSpace.isometryConjCLM ι).restrictScalars ℝ
  rw [InnerProductSpace.gazeauKlauderAvgOp_def]
  change ((2 * L)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..r, InnerProductSpace.gazeauKlauderTau ρ R x •
      ∫ y in (-L)..L, Φ (InnerProductSpace.gazeauKlauderProj b h ρ R x y) = Φ _
  rw [map_smul, ← Φ.intervalIntegral_comp_comm
    (intervalIntegrable_avgX_proj b h hr0 hrR hρ_int hρ_pos L)]
  refine congrArg _ (intervalIntegral.integral_congr fun x hx ↦ ?_)
  rw [Set.uIcc_of_le hr0] at hx
  rw [map_smul, ← Φ.intervalIntegral_comp_comm
    ((continuous_gazeauKlauderProj_y b h hρ_int hρ_pos
      ⟨hx.1, hx.2.trans_lt hrR⟩).intervalIntegrable (-L) L)]

private lemma starProjection_comp_rankOne_left_eq_zero {U V : Submodule ℂ JCHilbert}
    [U.HasOrthogonalProjection] (hUV : U ⟂ V) {u : JCHilbert} (hu : u ∈ V) (v : JCHilbert) :
    U.starProjection ∘L InnerProductSpace.rankOne ℂ u v = 0 := by
  ext w
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul, zero_apply,
    Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (hUV.symm hu),
    Submodule.coe_zero, smul_zero]

private lemma rankOne_comp_starProjection_eq_zero {U V : Submodule ℂ JCHilbert}
    [U.HasOrthogonalProjection] (hUV : U ⟂ V) (u : JCHilbert) {v : JCHilbert} (hv : v ∈ V) :
    InnerProductSpace.rankOne ℂ u v ∘L U.starProjection = 0 := by
  ext w
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, zero_apply,
    hUV (Submodule.starProjection_apply_mem U w) v hv, zero_smul]

private lemma rankOne_comp_rankOne_eq_zero {U V : Submodule ℂ JCHilbert} (hUV : U ⟂ V)
    {u₁ u₂ v₁ v₂ : JCHilbert} (hu₂ : u₂ ∈ U) (hv₁ : v₁ ∈ V) :
    InnerProductSpace.rankOne ℂ u₁ u₂ ∘L InnerProductSpace.rankOne ℂ v₁ v₂ = 0 := by
  ext w
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, zero_apply, inner_smul_right, hUV.symm hv₁ u₂ hu₂,
    mul_zero, zero_smul]

/-! ### Coherent States in `ℋ₁` and `ℋ₂` -/

section CoherentStates

/-- Gazeau–Klauder coherent state `|J, x, y⟩` in the upper dressed subspace `ℋ₁`. -/
def gkStateJ (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) : JCHilbert :=
  (jcSubspace1 ωf ωs κ).subtypeₗᵢ
    (InnerProductSpace.gazeauKlauderVec (jcSubspace1Basis ωf ωs κ) (jcSeqJ ωf ωs κ) ρ₁ R x y)
/-- Definitional formula for `gkStateJ`. -/
theorem gkStateJ_def (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) :
    gkStateJ ωf ωs κ ρ₁ R x y = (jcSubspace1 ωf ωs κ).subtypeₗᵢ
      (InnerProductSpace.gazeauKlauderVec (jcSubspace1Basis ωf ωs κ) (jcSeqJ ωf ωs κ) ρ₁ R x y) :=
  by rfl

/-- Exact series expansion of `|J, x, y⟩` in the dressed basis `{|k + 1, +⟩}`. -/
theorem gkStateJ_eq_tsum (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) :
    gkStateJ ωf ωs κ ρ₁ R x y = ∑' k : ℕ,
      ((((InnerProductSpace.gazeauKlauderNorm ρ₁ R x)⁻¹ *
        Real.sqrt (x ^ k / InnerProductSpace.gazeauKlauderMoment ρ₁ R k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (jcSeqJ ωf ωs κ k : ℂ) * (y : ℂ))) •
        jcDressedPlus ωf ωs κ (k + 1) := by
  rw [gkStateJ_def, InnerProductSpace.gazeauKlauderVec_def, linearIsometry_map_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [InnerProductSpace.gazeauKlauderVecTerm_def, map_smul]
  exact congrArg (_ • ·) (jcSubspace1Basis_apply ωf ωs κ k)

/-- Every coherent state `|J, x, y⟩` belongs to `ℋ₁`. -/
theorem gkStateJ_mem_jcSubspace1 (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) :
    gkStateJ ωf ωs κ ρ₁ R x y ∈ jcSubspace1 ωf ωs κ := by
  rw [gkStateJ_def]
  exact (InnerProductSpace.gazeauKlauderVec (jcSubspace1Basis ωf ωs κ)
    (jcSeqJ ωf ωs κ) ρ₁ R x y).prop

/-- Every coherent state `|J, x, y⟩` (`x ∈ [0, R)`) has unit norm. -/
theorem norm_gkStateJ (ωf ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R x : ℝ} (y : ℝ) (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) (hx : x ∈ Set.Ico 0 R) :
    ‖gkStateJ ωf ωs κ ρ₁ R x y‖ = 1 := by
  rw [gkStateJ_def, LinearIsometry.norm_map,
    InnerProductSpace.norm_gazeauKlauderVec _ _ y hR hρ₁_int hρ₁_pos hx]

/-- Continuity of `(x, y) ↦ |J, x, y⟩` on `[0, R) × ℝ`. -/
theorem continuousOn_gkStateJ (ωf ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R : ℝ}
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gkStateJ ωf ωs κ ρ₁ R p.1 p.2) (Set.Ico 0 R ×ˢ Set.univ) :=
  (jcSubspace1 ωf ωs κ).subtypeₗᵢ.continuous.comp_continuousOn
    (InnerProductSpace.continuousOn_gazeauKlauderVec _ _ hρ₁_int hρ₁_pos)

/-- Gazeau–Klauder coherent state `|S, x, y⟩` in the shifted lower dressed subspace `ℋ₂(K₀)`. -/
def gkStateS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ) : JCHilbert :=
  (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
    (InnerProductSpace.gazeauKlauderVec (jcSubspace2Basis ωf ωs κ K₀ hK₀)
      (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R x y)
/-- Definitional formula for `gkStateS`. -/
theorem gkStateS_def (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ) :
    gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y = (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
      (InnerProductSpace.gazeauKlauderVec (jcSubspace2Basis ωf ωs κ K₀ hK₀)
        (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R x y) := by rfl

/-- Exact series expansion of `|S, x, y⟩` in the dressed basis `{|k + K₀, -⟩}`. -/
theorem gkStateS_eq_tsum (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ) :
    gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y = ∑' k : ℕ,
      ((((InnerProductSpace.gazeauKlauderNorm ρ₂ R x)⁻¹ *
        Real.sqrt (x ^ k / InnerProductSpace.gazeauKlauderMoment ρ₂ R k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (jcSeqS ωf ωs κ (k + K₀) : ℂ) * (y : ℂ))) •
        jcDressedMinus ωf ωs κ (k + K₀) := by
  rw [gkStateS_def, InnerProductSpace.gazeauKlauderVec_def, linearIsometry_map_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [InnerProductSpace.gazeauKlauderVecTerm_def, map_smul]
  exact congrArg (_ • ·) (jcSubspace2Basis_apply ωf ωs κ hK₀ k)

/-- Every coherent state `|S, x, y⟩` belongs to `ℋ₂(K₀)`. -/
theorem gkStateS_mem_jcSubspace2 (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ)
    (R x y : ℝ) : gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y ∈ jcSubspace2 ωf ωs κ K₀ := by
  rw [gkStateS_def]
  exact (InnerProductSpace.gazeauKlauderVec (jcSubspace2Basis ωf ωs κ K₀ hK₀)
    (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R x y).prop

/-- Every coherent state `|S, x, y⟩` (`x ∈ [0, R)`) has unit norm. -/
theorem norm_gkStateS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) {ρ₂ : ℝ → ℝ} {R x : ℝ} (y : ℝ)
    (hR : 0 < R) (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) (hx : x ∈ Set.Ico 0 R) :
    ‖gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y‖ = 1 := by
  rw [gkStateS_def, LinearIsometry.norm_map,
    InnerProductSpace.norm_gazeauKlauderVec _ _ y hR hρ₂_int hρ₂_pos hx]

/-- Continuity of `(x, y) ↦ |S, x, y⟩` on `[0, R) × ℝ`. -/
theorem continuousOn_gkStateS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) {ρ₂ : ℝ → ℝ} {R : ℝ}
    (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gkStateS ωf ωs κ K₀ hK₀ ρ₂ R p.1 p.2)
      (Set.Ico 0 R ×ˢ Set.univ) :=
  (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ.continuous.comp_continuousOn
    (InnerProductSpace.continuousOn_gazeauKlauderVec _ _ hρ₂_int hρ₂_pos)

end CoherentStates

/-! ### Rank-One Projections and Resolutions of the Identity -/

section ProjectionsAndResolution

/-- Rank-one projection `|J, x, y⟩⟨J, x, y|` on `JCHilbert`. -/
def gkProjJ (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) : JCHilbert →L[ℂ] JCHilbert :=
  InnerProductSpace.rankOne ℂ (gkStateJ ωf ωs κ ρ₁ R x y) (gkStateJ ωf ωs κ ρ₁ R x y)
/-- Definitional formula for `gkProjJ`. -/
theorem gkProjJ_def (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) :
    gkProjJ ωf ωs κ ρ₁ R x y =
      InnerProductSpace.rankOne ℂ (gkStateJ ωf ωs κ ρ₁ R x y) (gkStateJ ωf ωs κ ρ₁ R x y) := by
  rfl
/-- Evaluation of `gkProjJ` on a vector `v`. -/
@[simp] theorem gkProjJ_apply (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) (v : JCHilbert) :
    gkProjJ ωf ωs κ ρ₁ R x y v =
      ⟪gkStateJ ωf ωs κ ρ₁ R x y, v⟫_ℂ • gkStateJ ωf ωs κ ρ₁ R x y := by rfl

/-- Pushforward identity expressing `gkProjJ` via `isometryConjCLM`. -/
theorem gkProjJ_eq_isometryConj (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) :
    gkProjJ ωf ωs κ ρ₁ R x y = InnerProductSpace.isometryConjCLM (jcSubspace1 ωf ωs κ).subtypeₗᵢ
      (InnerProductSpace.gazeauKlauderProj (jcSubspace1Basis ωf ωs κ) (jcSeqJ ωf ωs κ) ρ₁ R x y) :=
  by
    let v := InnerProductSpace.gazeauKlauderVec (jcSubspace1Basis ωf ωs κ)
      (jcSeqJ ωf ωs κ) ρ₁ R x y
    have h1 := InnerProductSpace.gazeauKlauderProj_def (jcSubspace1Basis ωf ωs κ)
      (jcSeqJ ωf ωs κ) ρ₁ R x y
    have h2 := InnerProductSpace.isometryConjCLM_rankOne (jcSubspace1 ωf ωs κ).subtypeₗᵢ v v
    exact (gkProjJ_def _ _ _ _ _ _ _).trans <|
      (congrArg₂ (fun a b : JCHilbert ↦ InnerProductSpace.rankOne ℂ a b)
        (gkStateJ_def _ _ _ _ _ _ _) (gkStateJ_def _ _ _ _ _ _ _)).trans <|
      h2.symm.trans (congrArg (InnerProductSpace.isometryConjCLM _) h1.symm)

/-- Every projection `|J, x, y⟩⟨J, x, y|` is self-adjoint. -/
theorem isSelfAdjoint_gkProjJ (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y : ℝ) :
    IsSelfAdjoint (gkProjJ ωf ωs κ ρ₁ R x y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', gkProjJ_def, InnerProductSpace.adjoint_rankOne]

/-- Every `|J, x, y⟩⟨J, x, y|` (`x ∈ [0, R)`) is an orthogonal (star) projection. -/
theorem isStarProjection_gkProjJ (ωf ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R x : ℝ} (y : ℝ) (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) (hx : x ∈ Set.Ico 0 R) :
    IsStarProjection (gkProjJ ωf ωs κ ρ₁ R x y) :=
  gkProjJ_def ωf ωs κ ρ₁ R x y ▸ InnerProductSpace.isStarProjection_rankOne_self
    (norm_gkStateJ ωf ωs κ y hR hρ₁_int hρ₁_pos hx)

/-- Rank-one projection `|S, x, y⟩⟨S, x, y|` on `JCHilbert`. -/
def gkProjS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ) :
    JCHilbert →L[ℂ] JCHilbert :=
  InnerProductSpace.rankOne ℂ (gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y)
    (gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y)
/-- Definitional formula for `gkProjS`. -/
theorem gkProjS_def (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ) :
    gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x y = InnerProductSpace.rankOne ℂ
      (gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y) (gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y) := by rfl
/-- Evaluation of `gkProjS` on a vector `v`. -/
@[simp] theorem gkProjS_apply (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ)
    (v : JCHilbert) : gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x y v =
      ⟪gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y, v⟫_ℂ • gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y := by rfl

/-- Pushforward identity expressing `gkProjS` via `isometryConjCLM`. -/
theorem gkProjS_eq_isometryConj (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ) :
    gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x y =
      InnerProductSpace.isometryConjCLM (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
        (InnerProductSpace.gazeauKlauderProj (jcSubspace2Basis ωf ωs κ K₀ hK₀)
          (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R x y) := by
  let v := InnerProductSpace.gazeauKlauderVec (jcSubspace2Basis ωf ωs κ K₀ hK₀)
    (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R x y
  have h1 := InnerProductSpace.gazeauKlauderProj_def (jcSubspace2Basis ωf ωs κ K₀ hK₀)
    (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R x y
  have h2 := InnerProductSpace.isometryConjCLM_rankOne (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ v v
  exact (gkProjS_def _ _ _ _ _ _ _ _ _).trans <|
    (congrArg₂ (fun a b : JCHilbert ↦ InnerProductSpace.rankOne ℂ a b)
      (gkStateS_def _ _ _ _ _ _ _ _ _) (gkStateS_def _ _ _ _ _ _ _ _ _)).trans <|
    h2.symm.trans (congrArg (InnerProductSpace.isometryConjCLM _) h1.symm)

/-- Every projection `|S, x, y⟩⟨S, x, y|` is self-adjoint. -/
theorem isSelfAdjoint_gkProjS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R x y : ℝ) :
    IsSelfAdjoint (gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', gkProjS_def, InnerProductSpace.adjoint_rankOne]

/-- Every `|S, x, y⟩⟨S, x, y|` (`x ∈ [0, R)`) is an orthogonal (star) projection. -/
theorem isStarProjection_gkProjS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) {ρ₂ : ℝ → ℝ} {R x : ℝ}
    (y : ℝ) (hR : 0 < R) (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) (hx : x ∈ Set.Ico 0 R) :
    IsStarProjection (gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x y) :=
  gkProjS_def ωf ωs κ K₀ hK₀ ρ₂ R x y ▸ InnerProductSpace.isStarProjection_rankOne_self
    (norm_gkStateS ωf ωs κ K₀ hK₀ y hR hρ₂_int hρ₂_pos hx)

/-- Operator-norm Cesàro–Bochner convergence for `|J, x, y⟩⟨J, x, y|` on `[0, r]`. -/
theorem tendsto_gkProjJ_avg_norm {ωf : ℝ} (hωf : 0 < ωf) (ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R r : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) :
    Tendsto (fun L : ℝ ↦ ((2 * L)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..r,
        InnerProductSpace.gazeauKlauderTau ρ₁ R x •
          ∫ y in (-L)..L, gkProjJ ωf ωs κ ρ₁ R x y) atTop
      (𝓝 (InnerProductSpace.isometryConjCLM (jcSubspace1 ωf ωs κ).subtypeₗᵢ
        (InnerProductSpace.gazeauKlauderDiagOp (jcSubspace1Basis ωf ωs κ) ρ₁ R r))) := by
  have hconv := (InnerProductSpace.isometryConjCLM (jcSubspace1 ωf ωs κ).subtypeₗᵢ
    ).continuous.continuousAt.tendsto.comp
      (InnerProductSpace.tendsto_gazeauKlauderAvgOp_norm (jcSubspace1Basis ωf ωs κ)
        (strictMono_jcSeqJ hωf ωs κ) hr0 hrR hρ₁_int hρ₁_pos)
  refine hconv.congr fun L ↦ ?_
  simp_rw [Function.comp_def, gkProjJ_eq_isometryConj]
  exact (isometryConjCLM_gazeauKlauderAvgOp (jcSubspace1 ωf ωs κ).subtypeₗᵢ
    (jcSubspace1Basis ωf ωs κ) (jcSeqJ ωf ωs κ) hr0 hrR hρ₁_int hρ₁_pos L).symm

/-- WOT convergence of the truncated diagonal operators on `ℋ₁` to `P_{ℋ₁}` as `r ↗ R`. -/
theorem tendsto_gkDiagOpJ_wot (ωf ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) :
    Tendsto (fun r : ℝ ↦ ContinuousLinearMapWOT.ofCLM
        (InnerProductSpace.isometryConjCLM (jcSubspace1 ωf ωs κ).subtypeₗᵢ
          (InnerProductSpace.gazeauKlauderDiagOp (jcSubspace1Basis ωf ωs κ) ρ₁ R r)))
      (𝓝[<] R) (𝓝 (ContinuousLinearMapWOT.ofCLM (jcSubspace1 ωf ωs κ).starProjection)) := by
  have h := InnerProductSpace.tendsto_isometryConj_wot (jcSubspace1 ωf ωs κ).subtypeₗᵢ
    (InnerProductSpace.tendsto_gazeauKlauderDiagOp_wot (jcSubspace1Basis ωf ωs κ)
      hR hρ₁_int hρ₁_pos)
  rw [← isometryConjCLM_subtype_one (jcSubspace1 ωf ωs κ)]
  exact h

/-- Ultraweak convergence of the truncated diagonal operators on `ℋ₁` to `P_{ℋ₁}` as `r ↗ R`. -/
theorem tendsto_gkDiagOpJ_ultraweak (ωf ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) :
    Tendsto (fun r : ℝ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (InnerProductSpace.isometryConjCLM (jcSubspace1 ωf ωs κ).subtypeₗᵢ
          (InnerProductSpace.gazeauKlauderDiagOp (jcSubspace1Basis ωf ωs κ) ρ₁ R r)))
      (𝓝[<] R) (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (jcSubspace1 ωf ωs κ).starProjection)) := by
  have h := InnerProductSpace.tendsto_isometryConj_ultraweak (jcSubspace1 ωf ωs κ).subtypeₗᵢ
    (InnerProductSpace.tendsto_gazeauKlauderDiagOp_ultraweak (jcSubspace1Basis ωf ωs κ)
      hR hρ₁_int hρ₁_pos)
  rw [← isometryConjCLM_subtype_one (jcSubspace1 ωf ωs κ)]
  exact h

/-- Operator-norm Cesàro–Bochner convergence for `|S, x, y⟩⟨S, x, y|` on `[0, r]`. -/
theorem tendsto_gkProjS_avg_norm {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {K₀ : ℕ} (hK₀ : jcMinThreshold ωf ωs κ ≤ K₀) {ρ₂ : ℝ → ℝ} {R r : ℝ} (hr0 : 0 ≤ r)
    (hrR : r < R) (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) :
    Tendsto (fun L : ℝ ↦ ((2 * L)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..r,
        InnerProductSpace.gazeauKlauderTau ρ₂ R x • ∫ y in (-L)..L,
          gkProjS ωf ωs κ K₀ ((one_le_jcMinThreshold ωf ωs κ).trans hK₀) ρ₂ R x y) atTop
      (𝓝 (InnerProductSpace.isometryConjCLM (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
        (InnerProductSpace.gazeauKlauderDiagOp
          (jcSubspace2Basis ωf ωs κ K₀ ((one_le_jcMinThreshold ωf ωs κ).trans hK₀)) ρ₂ R r))) := by
  have hK₀1 : 1 ≤ K₀ := (one_le_jcMinThreshold ωf ωs κ).trans hK₀
  have hconv := (InnerProductSpace.isometryConjCLM (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
    ).continuous.continuousAt.tendsto.comp
      (InnerProductSpace.tendsto_gazeauKlauderAvgOp_norm (jcSubspace2Basis ωf ωs κ K₀ hK₀1)
        (jcSeqS_strictMono_ge hωf hκ ωs hK₀) hr0 hrR hρ₂_int hρ₂_pos)
  refine hconv.congr fun L ↦ ?_
  simp_rw [Function.comp_def, gkProjS_eq_isometryConj]
  exact (isometryConjCLM_gazeauKlauderAvgOp (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
    (jcSubspace2Basis ωf ωs κ K₀ hK₀1) (fun k ↦ jcSeqS ωf ωs κ (k + K₀))
    hr0 hrR hρ₂_int hρ₂_pos L).symm

/-- WOT convergence of the truncated diagonal operators on `ℋ₂(K₀)` to `P_{ℋ₂}` as `r ↗ R`. -/
theorem tendsto_gkDiagOpS_wot (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {ρ₂ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) :
    Tendsto (fun r : ℝ ↦ ContinuousLinearMapWOT.ofCLM
        (InnerProductSpace.isometryConjCLM (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
          (InnerProductSpace.gazeauKlauderDiagOp (jcSubspace2Basis ωf ωs κ K₀ hK₀) ρ₂ R r)))
      (𝓝[<] R) (𝓝 (ContinuousLinearMapWOT.ofCLM (jcSubspace2 ωf ωs κ K₀).starProjection)) := by
  have h := InnerProductSpace.tendsto_isometryConj_wot (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
    (InnerProductSpace.tendsto_gazeauKlauderDiagOp_wot (jcSubspace2Basis ωf ωs κ K₀ hK₀)
      hR hρ₂_int hρ₂_pos)
  rw [← isometryConjCLM_subtype_one (jcSubspace2 ωf ωs κ K₀)]
  exact h

/-- Ultraweak convergence of the truncated diagonal operators on `ℋ₂(K₀)` to `P_{ℋ₂}` as `r ↗ R`. -/
theorem tendsto_gkDiagOpS_ultraweak (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {ρ₂ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) :
    Tendsto (fun r : ℝ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (InnerProductSpace.isometryConjCLM (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
          (InnerProductSpace.gazeauKlauderDiagOp (jcSubspace2Basis ωf ωs κ K₀ hK₀) ρ₂ R r)))
      (𝓝[<] R) (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (jcSubspace2 ωf ωs κ K₀).starProjection)) := by
  have h := InnerProductSpace.tendsto_isometryConj_ultraweak (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
    (InnerProductSpace.tendsto_gazeauKlauderDiagOp_ultraweak (jcSubspace2Basis ωf ωs κ K₀ hK₀)
      hR hρ₂_int hρ₂_pos)
  rw [← isometryConjCLM_subtype_one (jcSubspace2 ωf ωs κ K₀)]
  exact h

private lemma map_gazeauKlauderSpan_J (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R : ℝ) :
    (InnerProductSpace.gazeauKlauderSpan (jcSubspace1Basis ωf ωs κ) (jcSeqJ ωf ωs κ) ρ₁ R).map
        (InnerProductSpace.isometryConjCLM (jcSubspace1 ωf ωs κ).subtypeₗᵢ).toLinearMap =
      Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
        ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gkProjJ ωf ωs κ ρ₁ R x y} := by
  rw [InnerProductSpace.gazeauKlauderSpan_def, Submodule.map_span]
  congr 1; ext T; constructor
  · rintro ⟨_, ⟨x, hx, y, rfl⟩, rfl⟩
    exact ⟨x, hx, y, (gkProjJ_eq_isometryConj _ _ _ _ _ _ _).symm⟩
  · rintro ⟨x, hx, y, rfl⟩
    exact ⟨_, ⟨x, hx, y, rfl⟩, (gkProjJ_eq_isometryConj _ _ _ _ _ _ _).symm⟩

private lemma map_gazeauKlauderSpan_S (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ) (R : ℝ) :
    (InnerProductSpace.gazeauKlauderSpan (jcSubspace2Basis ωf ωs κ K₀ hK₀)
        (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R).map
        (InnerProductSpace.isometryConjCLM (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ).toLinearMap =
      Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
        ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x y} := by
  rw [InnerProductSpace.gazeauKlauderSpan_def, Submodule.map_span]
  congr 1; ext T; constructor
  · rintro ⟨_, ⟨x, hx, y, rfl⟩, rfl⟩
    exact ⟨x, hx, y, (gkProjS_eq_isometryConj _ _ _ _ _ _ _ _ _).symm⟩
  · rintro ⟨x, hx, y, rfl⟩
    exact ⟨_, ⟨x, hx, y, rfl⟩, (gkProjS_eq_isometryConj _ _ _ _ _ _ _ _ _).symm⟩

/-- Resolution of the identity on `ℋ₁`: `P_{ℋ₁}` lies in the ultraweak closure of `gkProjJ`. -/
theorem starProjection_jcSubspace1_mem_ultraweakClosure_gkProjJ {ωf : ℝ} (hωf : 0 < ωf)
    (ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) :
    (jcSubspace1 ωf ωs κ).starProjection ∈ QuantumInfo.ultraweakClosureSubmodule
      (Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
        ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gkProjJ ωf ωs κ ρ₁ R x y}) := by
  rw [← map_gazeauKlauderSpan_J, ← isometryConjCLM_subtype_one]
  exact InnerProductSpace.isometryConj_mem_ultraweakClosure_of_mem (jcSubspace1 ωf ωs κ).subtypeₗᵢ
    (InnerProductSpace.one_mem_ultraweakClosure_gazeauKlauderProj (jcSubspace1Basis ωf ωs κ)
      (strictMono_jcSeqJ hωf ωs κ) hR hρ₁_int hρ₁_pos)

/-- Resolution of the identity on `ℋ₁`: `P_{ℋ₁}` lies in the WOT closure of `gkProjJ`. -/
theorem starProjection_jcSubspace1_mem_wotClosure_gkProjJ {ωf : ℝ} (hωf : 0 < ωf)
    (ωs κ : ℝ) {ρ₁ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume)
    (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t) :
    (jcSubspace1 ωf ωs κ).starProjection ∈ InnerProductSpace.wotClosureSubmodule
      (Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
        ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gkProjJ ωf ωs κ ρ₁ R x y}) :=
  InnerProductSpace.ultraweakClosureSubmodule_le_wotClosureSubmodule _
    (starProjection_jcSubspace1_mem_ultraweakClosure_gkProjJ hωf ωs κ hR hρ₁_int hρ₁_pos)

/-- Resolution of the identity on `ℋ₂(K₀)`: `P_{ℋ₂}` lies in the ultraweak closure of `gkProjS`. -/
theorem starProjection_jcSubspace2_mem_ultraweakClosure_gkProjS {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) {K₀ : ℕ} (hK₀ : jcMinThreshold ωf ωs κ ≤ K₀) {ρ₂ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) :
    (jcSubspace2 ωf ωs κ K₀).starProjection ∈ QuantumInfo.ultraweakClosureSubmodule
      (Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
        ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ,
          T = gkProjS ωf ωs κ K₀ ((one_le_jcMinThreshold ωf ωs κ).trans hK₀) ρ₂ R x y}) := by
  have hK₀1 : 1 ≤ K₀ := (one_le_jcMinThreshold ωf ωs κ).trans hK₀
  rw [← map_gazeauKlauderSpan_S ωf ωs κ K₀ hK₀1, ← isometryConjCLM_subtype_one]
  exact InnerProductSpace.isometryConj_mem_ultraweakClosure_of_mem
    (jcSubspace2 ωf ωs κ K₀).subtypeₗᵢ
    (InnerProductSpace.one_mem_ultraweakClosure_gazeauKlauderProj (jcSubspace2Basis ωf ωs κ K₀ hK₀1)
      (jcSeqS_strictMono_ge hωf hκ ωs hK₀) hR hρ₂_int hρ₂_pos)

/-- Resolution of the identity on `ℋ₂(K₀)`: `P_{ℋ₂}` lies in the WOT closure of `gkProjS`. -/
theorem starProjection_jcSubspace2_mem_wotClosure_gkProjS {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) {K₀ : ℕ} (hK₀ : jcMinThreshold ωf ωs κ ≤ K₀) {ρ₂ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume)
    (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t) :
    (jcSubspace2 ωf ωs κ K₀).starProjection ∈ InnerProductSpace.wotClosureSubmodule
      (Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
        ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ,
          T = gkProjS ωf ωs κ K₀ ((one_le_jcMinThreshold ωf ωs κ).trans hK₀) ρ₂ R x y}) :=
  InnerProductSpace.ultraweakClosureSubmodule_le_wotClosureSubmodule _
    (starProjection_jcSubspace2_mem_ultraweakClosure_gkProjS hωf ωs hκ hK₀ hR hρ₂_int hρ₂_pos)

end ProjectionsAndResolution

/-! ### Temporal Stability -/

section TemporalStability

/-- Temporal stability of upper coherent states: `U_t |J, x, y⟩ = |J, x, y + t⟩`. -/
theorem jcUnitary_apply_gkStateJ (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y t : ℝ) :
    jcUnitary ωf ωs κ t (gkStateJ ωf ωs κ ρ₁ R x y) = gkStateJ ωf ωs κ ρ₁ R x (y + t) := by
  let S := jcSubspace1 ωf ωs κ
  let U₁ : S →L[ℂ] S := S.subtypeₗᵢ.toContinuousLinearMap.adjoint ∘L
    jcUnitary ωf ωs κ t ∘L S.subtypeₗᵢ.toContinuousLinearMap
  have hS (v : S) : S.subtypeₗᵢ (U₁ v) = jcUnitary ωf ωs κ t (S.subtypeₗᵢ v) := by
    have h1 : S.subtypeₗᵢ (U₁ v) =
        InnerProductSpace.isometryConjCLM S.subtypeₗᵢ 1 (jcUnitary ωf ωs κ t (S.subtypeₗᵢ v)) := by
      rw [InnerProductSpace.isometryConjCLM_apply]; rfl
    rw [h1, isometryConjCLM_subtype_one]
    exact Submodule.starProjection_eq_self_iff.mpr (jcUnitary_mem_jcSubspace1 ωf ωs κ t v.prop)
  have hbasis (k : ℕ) : U₁ (jcSubspace1Basis ωf ωs κ k) =
      Complex.exp (-Complex.I * (jcSeqJ ωf ωs κ k : ℂ) * (t : ℂ)) • jcSubspace1Basis ωf ωs κ k := by
    apply S.subtypeₗᵢ.injective
    rw [hS, map_smul]; change jcUnitary ωf ωs κ t (jcSubspace1Basis ωf ωs κ k : JCHilbert) =
      _ • (jcSubspace1Basis ωf ωs κ k : JCHilbert)
    rw [jcSubspace1Basis_apply, jcUnitary_apply_dressedPlus ωf ωs κ t (Nat.succ_pos k), jcSeqJ_def]
  rw [gkStateJ_def, gkStateJ_def, ← hS]
  exact congrArg S.subtypeₗᵢ (InnerProductSpace.apply_gazeauKlauderVec_of_apply_basis
    (jcSubspace1Basis ωf ωs κ) (jcSeqJ ωf ωs κ) ρ₁ R x y t hbasis)

/-- Temporal stability of lower coherent states: `U_t |S, x, y⟩ = |S, x, y + t⟩`. -/
theorem jcUnitary_apply_gkStateS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ)
    (R x y t : ℝ) :
    jcUnitary ωf ωs κ t (gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x y) =
      gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x (y + t) := by
  let S := jcSubspace2 ωf ωs κ K₀
  let U₂ : S →L[ℂ] S := S.subtypeₗᵢ.toContinuousLinearMap.adjoint ∘L
    jcUnitary ωf ωs κ t ∘L S.subtypeₗᵢ.toContinuousLinearMap
  have hS (v : S) : S.subtypeₗᵢ (U₂ v) = jcUnitary ωf ωs κ t (S.subtypeₗᵢ v) := by
    have h1 : S.subtypeₗᵢ (U₂ v) =
        InnerProductSpace.isometryConjCLM S.subtypeₗᵢ 1 (jcUnitary ωf ωs κ t (S.subtypeₗᵢ v)) := by
      rw [InnerProductSpace.isometryConjCLM_apply]; rfl
    rw [h1, isometryConjCLM_subtype_one]
    exact Submodule.starProjection_eq_self_iff.mpr (jcUnitary_mem_jcSubspace2 ωf ωs κ t hK₀ v.prop)
  have hbasis (k : ℕ) : U₂ (jcSubspace2Basis ωf ωs κ K₀ hK₀ k) =
      Complex.exp (-Complex.I * (jcSeqS ωf ωs κ (k + K₀) : ℂ) * (t : ℂ)) •
        jcSubspace2Basis ωf ωs κ K₀ hK₀ k := by
    apply S.subtypeₗᵢ.injective
    rw [hS, map_smul]; change jcUnitary ωf ωs κ t (jcSubspace2Basis ωf ωs κ K₀ hK₀ k : JCHilbert) =
      _ • (jcSubspace2Basis ωf ωs κ K₀ hK₀ k : JCHilbert)
    have hk : 1 ≤ k + K₀ := by omega
    rw [jcSubspace2Basis_apply, jcUnitary_apply_dressedMinus ωf ωs κ t hk,
      jcSeqS_of_pos ωf ωs κ hk]
  rw [gkStateS_def, gkStateS_def, ← hS]
  exact congrArg S.subtypeₗᵢ (InnerProductSpace.apply_gazeauKlauderVec_of_apply_basis
    (jcSubspace2Basis ωf ωs κ K₀ hK₀) (fun k ↦ jcSeqS ωf ωs κ (k + K₀)) ρ₂ R x y t hbasis)

/-- Temporal stability of upper coherent projections: `U_t P_{J,x,y} U_t† = P_{J,x,y+t}`. -/
theorem jcUnitary_conj_gkProjJ (ωf ωs κ : ℝ) (ρ₁ : ℝ → ℝ) (R x y t : ℝ) :
    jcUnitary ωf ωs κ t ∘L gkProjJ ωf ωs κ ρ₁ R x y ∘L (jcUnitary ωf ωs κ t).adjoint =
      gkProjJ ωf ωs κ ρ₁ R x (y + t) := by
  rw [gkProjJ_def, gkProjJ_def, InnerProductSpace.rankOne_comp,
    ContinuousLinearMap.adjoint_adjoint, InnerProductSpace.comp_rankOne, jcUnitary_apply_gkStateJ]

/-- Temporal stability of lower coherent projections: `U_t P_{S,x,y} U_t† = P_{S,x,y+t}`. -/
theorem jcUnitary_conj_gkProjS (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₂ : ℝ → ℝ)
    (R x y t : ℝ) :
    jcUnitary ωf ωs κ t ∘L gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x y ∘L (jcUnitary ωf ωs κ t).adjoint =
      gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x (y + t) := by
  rw [gkProjS_def, gkProjS_def, InnerProductSpace.rankOne_comp,
    ContinuousLinearMap.adjoint_adjoint, InnerProductSpace.comp_rankOne, jcUnitary_apply_gkStateS]

end TemporalStability

/-! ### Projection Family, Bridge Operator `Q_x`, and Main Theorem -/

section TheoremOne

/-- The three-branch projection family `{P_x^1, P_x^2, P_{ℋ₃}}` indexed by `Fin 3 × [0, R)`. -/
def jcProjectionFamily (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₁ ρ₂ : ℝ → ℝ) (R : ℝ) :
    Fin 3 × Set.Ico (0 : ℝ) R → (JCHilbert →L[ℂ] JCHilbert)
  | (0, x) => gkProjJ ωf ωs κ ρ₁ R x.1 0
  | (1, x) => gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x.1 0
  | (2, _) => (jcSubspace3 ωf ωs κ K₀).starProjection
/-- Evaluation of `jcProjectionFamily` on branch `0` (`P_x^1`). -/
@[simp] theorem jcProjectionFamily_zero (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (ρ₁ ρ₂ : ℝ → ℝ) (R : ℝ) (x : Set.Ico (0 : ℝ) R) :
    jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R (0, x) = gkProjJ ωf ωs κ ρ₁ R x.1 0 := by rfl
/-- Evaluation of `jcProjectionFamily` on branch `1` (`P_x^2`). -/
@[simp] theorem jcProjectionFamily_one (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (ρ₁ ρ₂ : ℝ → ℝ) (R : ℝ) (x : Set.Ico (0 : ℝ) R) :
    jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R (1, x) = gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x.1 0 := by rfl
/-- Evaluation of `jcProjectionFamily` on branch `2` (`P_{ℋ₃}`). -/
@[simp] theorem jcProjectionFamily_two (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (ρ₁ ρ₂ : ℝ → ℝ) (R : ℝ) (x : Set.Ico (0 : ℝ) R) :
    jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R (2, x) =
      (jcSubspace3 ωf ωs κ K₀).starProjection := by rfl

/-- Every operator in `jcProjectionFamily` is self-adjoint. -/
theorem isSelfAdjoint_jcProjectionFamily (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (ρ₁ ρ₂ : ℝ → ℝ) (R : ℝ) (a : Fin 3 × Set.Ico (0 : ℝ) R) :
    IsSelfAdjoint (jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R a) := by
  rcases a with ⟨j, x⟩; fin_cases j
  · exact isSelfAdjoint_gkProjJ ωf ωs κ ρ₁ R x.1 0
  · exact isSelfAdjoint_gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x.1 0
  · exact isSelfAdjoint_starProjection (jcSubspace3 ωf ωs κ K₀)

/-- Every operator in `jcProjectionFamily` is an orthogonal (star) projection on `[0, R)`. -/
theorem isStarProjection_jcProjectionFamily (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    {ρ₁ ρ₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume) (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t)
    (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume) (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t)
    (a : Fin 3 × Set.Ico (0 : ℝ) R) :
    IsStarProjection (jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R a) := by
  rcases a with ⟨j, x⟩; fin_cases j
  · exact isStarProjection_gkProjJ ωf ωs κ 0 hR hρ₁_int hρ₁_pos x.2
  · exact isStarProjection_gkProjS ωf ωs κ K₀ hK₀ 0 hR hρ₂_int hρ₂_pos x.2
  · exact ⟨Submodule.isIdempotentElem_starProjection (jcSubspace3 ωf ωs κ K₀),
      isSelfAdjoint_starProjection (jcSubspace3 ωf ωs κ K₀)⟩

/-- Pairwise orthogonality of `P_x^1`, `P_x^2`, and `P_{ℋ₃}` at any fixed `x ∈ [0, R)`. -/
theorem jcProjectionFamily_comp_eq_zero (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (ρ₁ ρ₂ : ℝ → ℝ) (R : ℝ) {j₁ j₂ : Fin 3} (hne : j₁ ≠ j₂) (x : Set.Ico (0 : ℝ) R) :
    jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R (j₁, x) ∘L
      jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R (j₂, x) = 0 := by
  have h12 := jcSubspace1_orthogonal_jcSubspace2 ωf ωs κ hK₀
  have h13 := jcSubspace1_orthogonal_jcSubspace3 ωf ωs κ K₀
  have h23 := jcSubspace2_orthogonal_jcSubspace3 ωf ωs κ hK₀
  fin_cases j₁ <;> fin_cases j₂ <;> try exact absurd rfl hne
  · exact rankOne_comp_rankOne_eq_zero h12 (gkStateJ_mem_jcSubspace1 _ _ _ _ _ _ _)
      (gkStateS_mem_jcSubspace2 _ _ _ _ _ _ _ _ _)
  · exact rankOne_comp_starProjection_eq_zero h13.symm _ (gkStateJ_mem_jcSubspace1 _ _ _ _ _ _ _)
  · exact rankOne_comp_rankOne_eq_zero h12.symm (gkStateS_mem_jcSubspace2 _ _ _ _ _ _ _ _ _)
      (gkStateJ_mem_jcSubspace1 _ _ _ _ _ _ _)
  · exact rankOne_comp_starProjection_eq_zero h23.symm _
      (gkStateS_mem_jcSubspace2 _ _ _ _ _ _ _ _ _)
  · exact starProjection_comp_rankOne_left_eq_zero h13.symm
      (gkStateJ_mem_jcSubspace1 _ _ _ _ _ _ _) _
  · exact starProjection_comp_rankOne_left_eq_zero h23.symm
      (gkStateS_mem_jcSubspace2 _ _ _ _ _ _ _ _ _) _

/-- Bridge operator `Q_x = P_x^1 + (τ₂(x) / τ₁(x)) P_x^2 + (1 / τ₁(x)) P_{ℋ₃}`. -/
def jcBridgeOp (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₁ ρ₂ : ℝ → ℝ) (R x : ℝ) :
    JCHilbert →L[ℂ] JCHilbert :=
  gkProjJ ωf ωs κ ρ₁ R x 0 +
    ((InnerProductSpace.gazeauKlauderTau ρ₂ R x /
      InnerProductSpace.gazeauKlauderTau ρ₁ R x : ℝ) : ℂ) •
        gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x 0 +
    (((InnerProductSpace.gazeauKlauderTau ρ₁ R x)⁻¹ : ℝ) : ℂ) •
      (jcSubspace3 ωf ωs κ K₀).starProjection
/-- Definitional formula for `jcBridgeOp`. -/
theorem jcBridgeOp_def (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₁ ρ₂ : ℝ → ℝ) (R x : ℝ) :
    jcBridgeOp ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R x =
      gkProjJ ωf ωs κ ρ₁ R x 0 +
        ((InnerProductSpace.gazeauKlauderTau ρ₂ R x /
          InnerProductSpace.gazeauKlauderTau ρ₁ R x : ℝ) : ℂ) •
            gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x 0 +
        (((InnerProductSpace.gazeauKlauderTau ρ₁ R x)⁻¹ : ℝ) : ℂ) •
          (jcSubspace3 ωf ωs κ K₀).starProjection := by rfl

/-- Time evolution of the bridge operator `Q_x` under `jcUnitary`. -/
theorem jcUnitary_conj_jcBridgeOp (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) (ρ₁ ρ₂ : ℝ → ℝ)
    (R x t : ℝ) :
    jcUnitary ωf ωs κ t ∘L jcBridgeOp ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R x ∘L (jcUnitary ωf ωs κ t).adjoint =
      gkProjJ ωf ωs κ ρ₁ R x t +
        ((InnerProductSpace.gazeauKlauderTau ρ₂ R x /
          InnerProductSpace.gazeauKlauderTau ρ₁ R x : ℝ) : ℂ) •
            gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x t +
        (((InnerProductSpace.gazeauKlauderTau ρ₁ R x)⁻¹ : ℝ) : ℂ) •
          (jcSubspace3 ωf ωs κ K₀).starProjection := by
  simp only [jcBridgeOp_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, jcUnitary_conj_gkProjJ,
    jcUnitary_conj_gkProjS, jcUnitary_comp_starProjection_jcSubspace3, zero_add]

/-- Every bridge operator `Q_x` (`x ∈ [0, R)`) lies in the unitary-orbit span. -/
theorem jcBridgeOp_mem_unitaryOrbitSpan (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (ρ₁ ρ₂ : ℝ → ℝ) {R x : ℝ} (hx : x ∈ Set.Ico 0 R) :
    jcBridgeOp ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R x ∈
      unitaryOrbitSpan (jcUnitary ωf ωs κ) (jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R) := by
  let P := jcProjectionFamily ωf ωs κ K₀ hK₀ ρ₁ ρ₂ R
  have hmem (j : Fin 3) : P (j, ⟨x, hx⟩) ∈ unitaryOrbitSpan (jcUnitary ωf ωs κ) P := by
    have h0 := mem_unitaryOrbitSpan (jcUnitary ωf ωs κ) P 0 (j, ⟨x, hx⟩)
    simpa [jcUnitary_zero, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] using h0
  rw [jcBridgeOp_def]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hmem 0) (Submodule.smul_mem _ _ (hmem 1)))
    (Submodule.smul_mem _ _ (hmem 2))

/-- Vanishing of `P_{ℋ₃} ∘L |J, x, t⟩⟨J, x, t| ∘L P_{ℋ₃}`. -/
theorem starProjection_jcSubspace3_comp_gkProjJ_comp (ωf ωs κ : ℝ) (K₀ : ℕ) (ρ₁ : ℝ → ℝ)
    (R x t : ℝ) :
    (jcSubspace3 ωf ωs κ K₀).starProjection ∘L gkProjJ ωf ωs κ ρ₁ R x t ∘L
      (jcSubspace3 ωf ωs κ K₀).starProjection = 0 := by
  rw [← ContinuousLinearMap.comp_assoc, gkProjJ_def,
    starProjection_comp_rankOne_left_eq_zero (jcSubspace1_orthogonal_jcSubspace3 ωf ωs κ K₀).symm
      (gkStateJ_mem_jcSubspace1 _ _ _ _ _ _ _), ContinuousLinearMap.zero_comp]

/-- Vanishing of `P_{ℋ₃} ∘L |S, x, t⟩⟨S, x, t| ∘L P_{ℋ₃}`. -/
theorem starProjection_jcSubspace3_comp_gkProjS_comp (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (ρ₂ : ℝ → ℝ) (R x t : ℝ) :
    (jcSubspace3 ωf ωs κ K₀).starProjection ∘L gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x t ∘L
      (jcSubspace3 ωf ωs κ K₀).starProjection = 0 := by
  rw [← ContinuousLinearMap.comp_assoc, gkProjS_def,
    starProjection_comp_rankOne_left_eq_zero
      (jcSubspace2_orthogonal_jcSubspace3 ωf ωs κ hK₀).symm
      (gkStateS_mem_jcSubspace2 _ _ _ _ _ _ _ _ _), ContinuousLinearMap.zero_comp]

/-- The identity operator belongs to the ultraweak unitary-orbit graph of `jcProjectionFamily`. -/
theorem one_mem_unitaryOrbitUltraweakGraph_jc {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) {ρ₁ ρ₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume) (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t)
    (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume) (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t)
    {K₀ : ℕ} (hK₀ : jcMinThreshold ωf ωs κ ≤ K₀) :
    let hK₀1 : 1 ≤ K₀ := (one_le_jcMinThreshold ωf ωs κ).trans hK₀
    (1 : JCHilbert →L[ℂ] JCHilbert) ∈ unitaryOrbitUltraweakGraph (jcUnitary ωf ωs κ)
      (jcProjectionFamily ωf ωs κ K₀ hK₀1 ρ₁ ρ₂ R) := by
  intro hK₀1
  let U := jcUnitary ωf ωs κ
  let P := jcProjectionFamily ωf ωs κ K₀ hK₀1 ρ₁ ρ₂ R
  have hspanJ : Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
      ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gkProjJ ωf ωs κ ρ₁ R x y} ≤ unitaryOrbitSpan U P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, rfl⟩
    have hmem := mem_unitaryOrbitSpan U P y (0, ⟨x, hx⟩)
    dsimp only [U, P] at hmem
    rwa [jcProjectionFamily_zero, jcUnitary_conj_gkProjJ, zero_add] at hmem
  have hspanS : Submodule.span ℂ {T : JCHilbert →L[ℂ] JCHilbert |
      ∃ x ∈ Set.Ico 0 R, ∃ y : ℝ, T = gkProjS ωf ωs κ K₀ hK₀1 ρ₂ R x y} ≤ unitaryOrbitSpan U P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, rfl⟩
    have hmem := mem_unitaryOrbitSpan U P y (1, ⟨x, hx⟩)
    dsimp only [U, P] at hmem
    rwa [jcProjectionFamily_one, jcUnitary_conj_gkProjS, zero_add] at hmem
  have hP1 : (jcSubspace1 ωf ωs κ).starProjection ∈ unitaryOrbitUltraweakGraph U P := by
    rw [unitaryOrbitUltraweakGraph_def]
    exact ultraweakClosureSubmodule_mono hspanJ
      (starProjection_jcSubspace1_mem_ultraweakClosure_gkProjJ hωf ωs κ hR hρ₁_int hρ₁_pos)
  have hP2 : (jcSubspace2 ωf ωs κ K₀).starProjection ∈ unitaryOrbitUltraweakGraph U P := by
    rw [unitaryOrbitUltraweakGraph_def]
    exact ultraweakClosureSubmodule_mono hspanS
      (starProjection_jcSubspace2_mem_ultraweakClosure_gkProjS hωf ωs hκ hK₀ hR hρ₂_int hρ₂_pos)
  have hP3 : (jcSubspace3 ωf ωs κ K₀).starProjection ∈ unitaryOrbitUltraweakGraph U P := by
    rw [unitaryOrbitUltraweakGraph_def]
    have hmem := mem_unitaryOrbitSpan U P 0 (2, ⟨0, le_rfl, hR⟩)
    dsimp only [U, P] at hmem
    rw [jcProjectionFamily_two, jcUnitary_comp_starProjection_jcSubspace3] at hmem
    exact QuantumInfo.le_ultraweakClosureSubmodule _ hmem
  have hsum := jcStarProjection_sum_eq_id ωf ωs κ hK₀1
  rw [← ContinuousLinearMap.one_def] at hsum
  exact hsum ▸ Submodule.add_mem _ (Submodule.add_mem _ hP1 hP2) hP3

/-- The identity operator belongs to the WOT unitary-orbit graph of `jcProjectionFamily`. -/
theorem one_mem_unitaryOrbitWOTGraph_jc {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) {ρ₁ ρ₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume) (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t)
    (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume) (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t)
    {K₀ : ℕ} (hK₀ : jcMinThreshold ωf ωs κ ≤ K₀) :
    let hK₀1 : 1 ≤ K₀ := (one_le_jcMinThreshold ωf ωs κ).trans hK₀
    (1 : JCHilbert →L[ℂ] JCHilbert) ∈ unitaryOrbitWOTGraph (jcUnitary ωf ωs κ)
      (jcProjectionFamily ωf ωs κ K₀ hK₀1 ρ₁ ρ₂ R) := by
  intro hK₀1
  rw [unitaryOrbitWOTGraph_def]
  have h := one_mem_unitaryOrbitUltraweakGraph_jc hωf ωs hκ hR hρ₁_int hρ₁_pos hρ₂_int hρ₂_pos hK₀
  dsimp only at h
  rw [unitaryOrbitUltraweakGraph_def] at h
  exact InnerProductSpace.ultraweakClosureSubmodule_le_wotClosureSubmodule _ h

/-- Main graph theorem: the unitary-orbit WOT and ultraweak closures generated by
`jcProjectionFamily` are non-commutative operator graphs admitting `ℋ₃(K₀)` as a quantum
anticlique for every `K₀ ≥ max 2 (jcMinThreshold ωf ωs κ)`. -/
theorem theoremOne {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {ρ₁ ρ₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume) (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t)
    (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume) (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t)
    {K₀ : ℕ} (hK₀ : max 2 (jcMinThreshold ωf ωs κ) ≤ K₀) :
    let hK₀1 : 1 ≤ K₀ := by omega
    let P := jcProjectionFamily ωf ωs κ K₀ hK₀1 ρ₁ ρ₂ R
    IsNoncommutativeGraph (unitaryOrbitWOTGraph (jcUnitary ωf ωs κ) P) ∧
      IsNoncommutativeGraph (unitaryOrbitUltraweakGraph (jcUnitary ωf ωs κ) P) ∧
      IsPaperQuantumAnticlique (unitaryOrbitWOTGraph (jcUnitary ωf ωs κ) P)
        (jcSubspace3 ωf ωs κ K₀) ∧
      IsPaperQuantumAnticlique (unitaryOrbitUltraweakGraph (jcUnitary ωf ωs κ) P)
        (jcSubspace3 ωf ωs κ K₀) := by
  intro hK₀1 P
  have hK₀M : jcMinThreshold ωf ωs κ ≤ K₀ := (le_max_right 2 _).trans hK₀
  have hdim : (2 : Cardinal) ≤ Module.rank ℂ (jcSubspace3 ωf ωs κ K₀) :=
    two_le_rank_of_two_le_finrank (by rw [finrank_jcSubspace3 ωf ωs κ hK₀1]; omega)
  have h1_ult : (1 : JCHilbert →L[ℂ] JCHilbert) ∈
      unitaryOrbitUltraweakGraph (jcUnitary ωf ωs κ) P :=
    one_mem_unitaryOrbitUltraweakGraph_jc hωf ωs hκ hR hρ₁_int hρ₁_pos hρ₂_int hρ₂_pos hK₀M
  have h1_wot : (1 : JCHilbert →L[ℂ] JCHilbert) ∈
      unitaryOrbitWOTGraph (jcUnitary ωf ωs κ) P :=
    one_mem_unitaryOrbitWOTGraph_jc hωf ωs hκ hR hρ₁_int hρ₁_pos hρ₂_int hρ₂_pos hK₀M
  have hsa : ∀ a, IsSelfAdjoint (P a) := isSelfAdjoint_jcProjectionFamily ωf ωs κ K₀ hK₀1 ρ₁ ρ₂ R
  have hgen (t : ℝ) (a : Fin 3 × Set.Ico (0 : ℝ) R) : ∃ c : ℂ,
      (jcSubspace3 ωf ωs κ K₀).starProjection ∘L
        (jcUnitary ωf ωs κ t ∘L P a ∘L (jcUnitary ωf ωs κ t).adjoint) ∘L
        (jcSubspace3 ωf ωs κ K₀).starProjection = c • (jcSubspace3 ωf ωs κ K₀).starProjection := by
    rcases a with ⟨j, x⟩
    match j with
    | 0 =>
      refine ⟨0, ?_⟩
      simp only [P, jcProjectionFamily_zero, jcUnitary_conj_gkProjJ, zero_add, zero_smul]
      exact starProjection_jcSubspace3_comp_gkProjJ_comp ωf ωs κ K₀ ρ₁ R x.1 t
    | 1 =>
      refine ⟨0, ?_⟩
      simp only [P, jcProjectionFamily_one, jcUnitary_conj_gkProjS, zero_add, zero_smul]
      exact starProjection_jcSubspace3_comp_gkProjS_comp ωf ωs κ hK₀1 ρ₂ R x.1 t
    | 2 =>
      refine ⟨1, ?_⟩
      simp only [P, jcProjectionFamily_two, jcUnitary_comp_starProjection_jcSubspace3, one_smul]
      have hidem := Submodule.isIdempotentElem_starProjection (jcSubspace3 ωf ωs κ K₀)
      rw [IsIdempotentElem, ContinuousLinearMap.mul_def] at hidem
      rw [hidem, hidem]
  refine ⟨(noncommutativeGraph_iff_isOperatorSystem _).mpr
      ((isOperatorSystem_unitaryOrbitWOTGraph_iff_one_mem _ hsa).mpr h1_wot),
    (noncommutativeGraph_iff_isOperatorSystem _).mpr
      ((isOperatorSystem_unitaryOrbitUltraweakGraph_iff_one_mem _ hsa).mpr h1_ult),
    (isPaperQuantumAnticlique_unitaryOrbitWOTGraph_iff _ P h1_wot).mpr ⟨hdim, hgen⟩,
    (isPaperQuantumAnticlique_unitaryOrbitUltraweakGraph_iff _ P h1_ult).mpr ⟨hdim, hgen⟩⟩

/-- Paper threshold corollary: under `K₀ ≥ max 3 (jcMinThreshold ωf ωs κ)`, the main graph
theorem holds and the error-correcting subspace has dimension at least `3`. -/
theorem theoremOne_paper_threshold {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {ρ₁ ρ₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ₁_int : IntegrableOn ρ₁ (Set.Ioo 0 R) volume) (hρ₁_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₁ t)
    (hρ₂_int : IntegrableOn ρ₂ (Set.Ioo 0 R) volume) (hρ₂_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ₂ t)
    {K₀ : ℕ} (hK₀ : max 3 (jcMinThreshold ωf ωs κ) ≤ K₀) :
    let hK₀1 : 1 ≤ K₀ := by omega
    let P := jcProjectionFamily ωf ωs κ K₀ hK₀1 ρ₁ ρ₂ R
    IsNoncommutativeGraph (unitaryOrbitWOTGraph (jcUnitary ωf ωs κ) P) ∧
      IsNoncommutativeGraph (unitaryOrbitUltraweakGraph (jcUnitary ωf ωs κ) P) ∧
      IsPaperQuantumAnticlique (unitaryOrbitWOTGraph (jcUnitary ωf ωs κ) P)
        (jcSubspace3 ωf ωs κ K₀) ∧
      IsPaperQuantumAnticlique (unitaryOrbitUltraweakGraph (jcUnitary ωf ωs κ) P)
        (jcSubspace3 ωf ωs κ K₀) ∧
      3 ≤ Module.finrank ℂ (jcSubspace3 ωf ωs κ K₀) := by
  intro hK₀1 P
  obtain ⟨h1, h2, h3, h4⟩ := theoremOne hωf ωs hκ hR hρ₁_int hρ₁_pos hρ₂_int hρ₂_pos
    (show max 2 (jcMinThreshold ωf ωs κ) ≤ K₀ by omega)
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [finrank_jcSubspace3 ωf ωs κ hK₀1]; omega

/-- Joint non-vacuity witness at `ωf = 1`, `ωs = 1`, `κ = 1`, `R = 1`, `ρ₁ = ρ₂ = 1`, `K₀ = 3`. -/
theorem theoremOne_witness :
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let P := jcProjectionFamily 1 1 1 3 (by decide) ρ ρ 1
    IsNoncommutativeGraph (unitaryOrbitWOTGraph (jcUnitary 1 1 1) P) ∧
      IsNoncommutativeGraph (unitaryOrbitUltraweakGraph (jcUnitary 1 1 1) P) ∧
      IsPaperQuantumAnticlique (unitaryOrbitWOTGraph (jcUnitary 1 1 1) P)
        (jcSubspace3 1 1 1 3) ∧
      IsPaperQuantumAnticlique (unitaryOrbitUltraweakGraph (jcUnitary 1 1 1) P)
        (jcSubspace3 1 1 1 3) ∧
      Module.finrank ℂ (jcSubspace3 1 1 1 3) = 3 := by
  intro ρ P
  have hρ_int : IntegrableOn ρ (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hρ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ρ t := fun _ _ ↦ one_pos
  have hM0_le : jcMinThreshold 1 1 1 ≤ 1 := by
    rw [jcMinThreshold_le_iff_of_pos one_pos one_pos 1 le_rfl]
    push_cast
    have h1 : (1 : ℝ) < Real.sqrt (jcDetuning 1 1 ^ 2 + 1 ^ 2 * (1 + 1)) +
        Real.sqrt (jcDetuning 1 1 ^ 2 + 1 ^ 2 * 1) := by
      simp only [jcDetuning_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, one_pow, one_mul, zero_add, Real.sqrt_one]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 + 1)]
    calc (Real.sqrt (jcDetuning 1 1 ^ 2 + 1 ^ 2 * (1 + 1)) +
            Real.sqrt (jcDetuning 1 1 ^ 2 + 1 ^ 2 * 1))⁻¹
        < 1⁻¹ := inv_strictAnti₀ one_pos h1
      _ < 2 * 1 / 1 ^ 2 := by norm_num
  obtain ⟨h1, h2, h3, h4, _⟩ := theoremOne_paper_threshold one_pos 1 zero_le_one one_pos
    hρ_int hρ_pos hρ_int hρ_pos (show max 3 (jcMinThreshold 1 1 1) ≤ 3 by omega)
  exact ⟨h1, h2, h3, h4, finrank_jcSubspace3 1 1 1 (by decide)⟩

end TheoremOne

/-! ### Statement Errata for Boundary Convergence, Integral Weight, and Cross-Term Identity -/

section Errata

/-- Statement erratum (general Gazeau–Klauder boundary): at `x = R`, the normalization series
`∑ k, R^k / c_k` diverges for every positive integrable weight `ρ`, so the totalized state
`gazeauKlauderVec b h ρ R R y` vanishes rather than defining a unit vector. -/
theorem erratum_gazeauKlauderVec_boundary_diverges {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) (h : ℕ → ℝ) {ρ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t) (y : ℝ) :
    ¬ Summable (fun k : ℕ ↦ R ^ k / InnerProductSpace.gazeauKlauderMoment ρ R k) ∧
      InnerProductSpace.gazeauKlauderVec b h ρ R R y = 0 := by
  have hc0 : 0 < InnerProductSpace.gazeauKlauderMoment ρ R 0 :=
    InnerProductSpace.gazeauKlauderMoment_pos hR hρ_int hρ_pos 0
  have hdiv : ¬ Summable (fun k : ℕ ↦ R ^ k / InnerProductSpace.gazeauKlauderMoment ρ R k) := by
    intro hsum
    have ht0 : Tendsto (fun k : ℕ ↦ R ^ k / InnerProductSpace.gazeauKlauderMoment ρ R k)
        atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hge : ∀ k : ℕ, (InnerProductSpace.gazeauKlauderMoment ρ R 0)⁻¹ ≤
        R ^ k / InnerProductSpace.gazeauKlauderMoment ρ R k := fun k ↦ by
      have hck : 0 < InnerProductSpace.gazeauKlauderMoment ρ R k :=
        InnerProductSpace.gazeauKlauderMoment_pos hR hρ_int hρ_pos k
      have hle := InnerProductSpace.gazeauKlauderMoment_le_zero_mul_pow hρ_int hρ_pos k
      have hRk : 0 < R ^ k := pow_pos hR k
      calc (InnerProductSpace.gazeauKlauderMoment ρ R 0)⁻¹
          = R ^ k / (InnerProductSpace.gazeauKlauderMoment ρ R 0 * R ^ k) := by
              field_simp [hc0.ne', hRk.ne']
        _ ≤ R ^ k / InnerProductSpace.gazeauKlauderMoment ρ R k :=
              div_le_div_of_nonneg_left hRk.le hck hle
    have hle0 : (InnerProductSpace.gazeauKlauderMoment ρ R 0)⁻¹ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht0 (Eventually.of_forall hge)
    linarith [inv_pos.mpr hc0]
  have hnorm0 : InnerProductSpace.gazeauKlauderNorm ρ R R = 0 := by
    rw [InnerProductSpace.gazeauKlauderNorm_def, InnerProductSpace.gazeauKlauderNormSq_def,
      tsum_eq_zero_of_not_summable hdiv, Real.sqrt_zero]
  refine ⟨hdiv, ?_⟩
  rw [InnerProductSpace.gazeauKlauderVec_def,
    show InnerProductSpace.gazeauKlauderVecTerm b h ρ R R y = fun _ ↦ (0 : H) from
      funext fun k ↦ by simp [InnerProductSpace.gazeauKlauderVecTerm_def, hnorm0],
    tsum_zero]

/-- Statement erratum (Jaynes–Cummings boundary): at `x = R`, the normalization series diverges,
`gkStateJ ωf ωs κ ρ R R y = 0`, and `‖gkProjJ ωf ωs κ ρ R R y‖ ≠ 1`. -/
theorem erratum_gazeauKlauder_boundary_diverges (ωf ωs κ : ℝ) {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ_int : IntegrableOn ρ (Set.Ioo 0 R) volume) (hρ_pos : ∀ t ∈ Set.Ioo 0 R, 0 < ρ t)
    (y : ℝ) :
    ¬ Summable (fun k : ℕ ↦ R ^ k / InnerProductSpace.gazeauKlauderMoment ρ R k) ∧
      gkStateJ ωf ωs κ ρ R R y = 0 ∧ ‖gkProjJ ωf ωs κ ρ R R y‖ ≠ 1 := by
  obtain ⟨hdiv, hvec0⟩ := erratum_gazeauKlauderVec_boundary_diverges
    (jcSubspace1Basis ωf ωs κ) (jcSeqJ ωf ωs κ) hR hρ_int hρ_pos y
  have hstate0 : gkStateJ ωf ωs κ ρ R R y = 0 := by rw [gkStateJ_def, hvec0, map_zero]
  refine ⟨hdiv, hstate0, ?_⟩
  rw [gkProjJ_def, hstate0, InnerProductSpace.norm_rankOne, norm_zero, mul_zero]
  exact zero_ne_one

/-- Statement erratum (missing `R⁻¹` weight on `P_{ℋ₃}`): integrating `1 • P_{ℋ₃}` over `[0, 2]`
yields `2 • P_{ℋ₃} ≠ P_{ℋ₃}`, whereas dividing by `R` recovers `P_{ℋ₃}` for any `R ≠ 0`. -/
theorem erratum_integral_weight_missing_inv_R (ωf ωs κ : ℝ) (K₀ : ℕ) {R : ℝ} (hR : R ≠ 0) :
    (∫ _ in (0 : ℝ)..(2 : ℝ), (1 : ℝ) • (jcSubspace3 ωf ωs κ K₀).starProjection) =
      (2 : ℝ) • (jcSubspace3 ωf ωs κ K₀).starProjection ∧
    (∫ _ in (0 : ℝ)..(2 : ℝ), (1 : ℝ) • (jcSubspace3 ωf ωs κ K₀).starProjection) ≠
      (jcSubspace3 ωf ωs κ K₀).starProjection ∧
    (R⁻¹ : ℝ) • (∫ _ in (0 : ℝ)..R, (1 : ℝ) • (jcSubspace3 ωf ωs κ K₀).starProjection) =
      (jcSubspace3 ωf ωs κ K₀).starProjection := by
  have hint2 : (∫ _ in (0 : ℝ)..(2 : ℝ), (1 : ℝ) • (jcSubspace3 ωf ωs κ K₀).starProjection) =
      (2 : ℝ) • (jcSubspace3 ωf ωs κ K₀).starProjection := by
    simp [intervalIntegral.integral_const]
  refine ⟨hint2, ?_, ?_⟩
  · rw [hint2]; intro heq
    have hv := DFunLike.congr_fun heq (jcKetG 0)
    have hproj : (jcSubspace3 ωf ωs κ K₀).starProjection (jcKetG 0) = jcKetG 0 :=
      Submodule.starProjection_eq_self_iff.mpr (jcKetG_zero_mem_jcSubspace3 ωf ωs κ K₀)
    rw [smul_apply, hproj] at hv
    have hn := congrArg (‖·‖) hv
    rw [norm_smul, Real.norm_ofNat] at hn
    have hnorm : ‖jcKetG 0‖ = 1 := by
      rw [← jcDressedBasis_none ωf ωs κ]; exact (jcDressedBasis ωf ωs κ).orthonormal.1 none
    rw [hnorm] at hn; norm_num at hn
  · simp [intervalIntegral.integral_const, smul_smul, inv_mul_cancel₀ hR]

/-- Statement erratum (middle-term subspace typo): replacing `P_{ℋ₃}` by `P_{ℋ₂}` in
`P_{ℋ₁} + P_{ℋ₂} + P_{ℋ₃}` fails to recover the identity operator on `JCHilbert`. -/
theorem erratum_middle_term_subspace2_ne_one (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    (jcSubspace1 ωf ωs κ).starProjection + (jcSubspace2 ωf ωs κ K₀).starProjection +
      (jcSubspace2 ωf ωs κ K₀).starProjection ≠ (1 : JCHilbert →L[ℂ] JCHilbert) := by
  intro heq
  have hv := DFunLike.congr_fun heq (jcKetG 0)
  have hmem := jcKetG_zero_mem_jcSubspace3 ωf ωs κ K₀
  have h1 : (jcSubspace1 ωf ωs κ).starProjection (jcKetG 0) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      ((jcSubspace1_orthogonal_jcSubspace3 ωf ωs κ K₀).symm hmem), Submodule.coe_zero]
  have h2 : (jcSubspace2 ωf ωs κ K₀).starProjection (jcKetG 0) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      ((jcSubspace2_orthogonal_jcSubspace3 ωf ωs κ hK₀).symm hmem), Submodule.coe_zero]
  simp only [add_apply, one_apply_eq_self, h1, h2, add_zero] at hv
  have hnorm : ‖jcKetG 0‖ = 1 := by
    rw [← jcDressedBasis_none ωf ωs κ]; exact (jcDressedBasis ωf ωs κ).orthonormal.1 none
  rw [← hv, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- Statement erratum (anticlique cross-term typo): both the printed cross term
`P_{ℋ₃} |S, x, t⟩⟨J, x, t| P_{ℋ₃}` and the intended diagonal projection
`P_{ℋ₃} |S, x, t⟩⟨S, x, t| P_{ℋ₃}` vanish identically. -/
theorem erratum_anticlique_cross_term_zero (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (ρ₁ ρ₂ : ℝ → ℝ) (R x t : ℝ) :
    (jcSubspace3 ωf ωs κ K₀).starProjection ∘L
        InnerProductSpace.rankOne ℂ (gkStateS ωf ωs κ K₀ hK₀ ρ₂ R x t)
          (gkStateJ ωf ωs κ ρ₁ R x t) ∘L
        (jcSubspace3 ωf ωs κ K₀).starProjection = 0 ∧
      (jcSubspace3 ωf ωs κ K₀).starProjection ∘L
        gkProjS ωf ωs κ K₀ hK₀ ρ₂ R x t ∘L
        (jcSubspace3 ωf ωs κ K₀).starProjection = 0 :=
  ⟨by rw [← ContinuousLinearMap.comp_assoc, starProjection_comp_rankOne_left_eq_zero
      (jcSubspace2_orthogonal_jcSubspace3 ωf ωs κ hK₀).symm
      (gkStateS_mem_jcSubspace2 _ _ _ _ _ _ _ _ _), ContinuousLinearMap.zero_comp],
    starProjection_jcSubspace3_comp_gkProjS_comp ωf ωs κ hK₀ ρ₂ R x t⟩

end Errata

end Papers.arxiv_2104_11937
end
