module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellProblemsExistence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Smooth Parametric Torus Tools, Smooth Transition Densities, and Finite Cell Sums

This module develops the calculus-on-the-torus machinery and $C^\infty$ density/inhomogeneity
regularity needed for the smoothness proof of Lemma 4.5 (`lem:existenceofcellpro`) in
Section 4.2 (`sec:ProbabilisticProof`) of `TDFlows-JSCV6.tex`
(`arXiv:2106.00953v1`):

1. **Parametric torus integration & `C(α, ℝ)`-valued lifts**:
   `contDiff_integral_torus` (via `ContDiff.parametric_integral` over $(0, 1]^2$) and
   `contDiff_continuousMap_of_lift` (global Taylor series in $C(\alpha, \mathbb{R})$ via a compact
   quotient cover).
2. **Smoothness of transition densities and finite cell sums**:
   `contDiff_periodicGaussian1D_coe` (via `Real.contDiff_gaussianLatticeSum`),
   `contDiff_stepKernelDensity2D_lift`, `contDiff_multiStepKernelDensity2D_succ_lift`,
   `contDiff_periodKernelDensity2D_lift`, `finiteCellSum`, `finiteCellSum_meanZero`, and
   `isSmoothSpaceTime_finiteCellSum`.

## Main declarations

* `Papers.«arxiv-2106.00953».contDiff_integral_torus`,
  `Papers.«arxiv-2106.00953».contDiff_continuousMap_of_lift`
* `Papers.«arxiv-2106.00953».contDiff_periodicGaussian1D_coe`,
  `Papers.«arxiv-2106.00953».contDiff_periodKernelDensity2D_lift`
* `Papers.«arxiv-2106.00953».finiteCellSum`,
  `Papers.«arxiv-2106.00953».finiteCellSum_meanZero`,
  `Papers.«arxiv-2106.00953».isSmoothSpaceTime_finiteCellSum`

## Source correspondence

Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`):
* Section 4.2 (`sec:ProbabilisticProof`), transition-kernel density smoothness in the proof of
  Lemma 4.5 (`lem:existenceofcellpro`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Smooth Parametric Torus Integrals and `C(α, ℝ)`-Valued Lifts -/

section SmoothTorusTools

private theorem integral_unitAddTorus_finTwo_eq_setIntegral_prod {φ : UnitAddTorus (Fin 2) → ℝ}
    (hφ : Continuous φ) :
    ∫ y : UnitAddTorus (Fin 2), φ y =
      ∫ u in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1,
        φ ![(u.1 : UnitAddCircle), (u.2 : UnitAddCircle)] := by
  let e : UnitAddTorus (Fin 2) ≃ᵐ (UnitAddCircle × UnitAddCircle) :=
    MeasurableEquiv.piFinTwo fun _ ↦ UnitAddCircle
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinTwo fun _ ↦ UnitAddCircle
  have hcont_prod : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦ φ ![p.1, p.2]) :=
    hφ.comp (continuous_pi fun j ↦ by fin_cases j <;> [exact continuous_fst; exact continuous_snd])
  have hfub_prod : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ φ ![p.1, p.2])
      (volume.prod volume) :=
    hcont_prod.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpi_eq : ∫ y : UnitAddTorus (Fin 2), φ y =
      ∫ x₁ : UnitAddCircle, ∫ x₂ : UnitAddCircle, φ ![x₁, x₂] := by
    have hpi : ∀ x : UnitAddTorus (Fin 2), ![x 0, x 1] = x := fun x ↦ by
      ext j; fin_cases j <;> rfl
    have hmp' := hmp.integral_comp' (g := fun p : UnitAddCircle × UnitAddCircle ↦ φ ![p.1, p.2])
    simpa only [e, MeasurableEquiv.piFinTwo_apply, hpi] using
      hmp'.trans (by rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hfub_prod])
  have h1d : ∀ x₁ : UnitAddCircle,
      (∫ x₂ : UnitAddCircle, φ ![x₁, x₂]) =
        ∫ u₂ in Set.Ioc (0 : ℝ) 1, φ ![x₁, (u₂ : UnitAddCircle)] := fun x₁ ↦ by
    rw [← UnitAddCircle.integral_preimage 0 (fun x₂ ↦ φ ![x₁, x₂]), zero_add]
  rw [hpi_eq]
  simp_rw [h1d]
  rw [← UnitAddCircle.integral_preimage 0
      (fun x₁ : UnitAddCircle ↦ ∫ u₂ in Set.Ioc (0 : ℝ) 1, φ ![x₁, (u₂ : UnitAddCircle)]),
    zero_add]
  have hcont_real : Continuous (fun u : ℝ × ℝ ↦
      φ ![(u.1 : UnitAddCircle), (u.2 : UnitAddCircle)]) :=
    hcont_prod.comp ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1))
  have hint_prod : IntegrableOn
      (fun u : ℝ × ℝ ↦ φ ![(u.1 : UnitAddCircle), (u.2 : UnitAddCircle)])
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
    (hcont_real.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]

/-- Parametric torus integral `x ↦ ∫ y : UnitAddTorus (Fin 2), F x y` is $C^\infty$ whenever the
Euclidean lift of `F` is jointly $C^\infty$. -/
theorem contDiff_integral_torus {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → UnitAddTorus (Fin 2) → ℝ}
    (hF : ContDiff ℝ ∞ fun q : H × (ℝ × ℝ) ↦
      F q.1 ![(q.2.1 : UnitAddCircle), (q.2.2 : UnitAddCircle)]) :
    ContDiff ℝ ∞ fun x : H ↦ ∫ y : UnitAddTorus (Fin 2), F x y := by
  have hquot : Topology.IsQuotientMap (fun u : Fin 2 → ℝ ↦ fun i ↦ (u i : UnitAddCircle)) :=
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap
  have hslice_cont : ∀ x : H, Continuous (F x) := fun x ↦ by
    rw [hquot.continuous_iff]
    change Continuous fun u : Fin 2 → ℝ ↦ F x (fun i ↦ (u i : UnitAddCircle))
    have heq : (fun u : Fin 2 → ℝ ↦ F x (fun i ↦ (u i : UnitAddCircle))) =
        fun u ↦ F x ![(u 0 : UnitAddCircle), (u 1 : UnitAddCircle)] := by
      ext u; congr 1; ext i; fin_cases i <;> rfl
    rw [heq]
    exact hF.continuous.comp ((continuous_const : Continuous (fun _ : Fin 2 → ℝ ↦ x)).prodMk
      ((continuous_apply 0).prodMk (continuous_apply 1)))
  have hint_eq : (fun x : H ↦ ∫ y : UnitAddTorus (Fin 2), F x y) =
      fun x : H ↦ ∫ u in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1,
        F x ![(u.1 : UnitAddCircle), (u.2 : UnitAddCircle)] :=
    funext fun x ↦ integral_unitAddTorus_finTwo_eq_setIntegral_prod (hslice_cont x)
  rw [hint_eq]
  have hvol : (volume : Measure (ℝ × ℝ)) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      mul_one]
    exact ENNReal.one_ne_top
  exact ContDiff.parametric_integral (𝕜 := ℝ) (n := (⊤ : ℕ∞))
    (isCompact_Icc.prod isCompact_Icc)
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self) hvol hF

/-- Any parametric family `F : H → α → ℝ` whose pullback along a quotient map `q : β → α`
covered by a compact set `K ⊆ β` is jointly $C^\infty$ defines a $C^\infty$ map into the Banach
space `C(α, ℝ)`. -/
theorem contDiff_continuousMap_of_lift
    {H α β : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace α] [CompactSpace α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {q : β → α} (hq : Topology.IsQuotientMap q) {K : Set β} (hK : IsCompact K)
    (hK_surj : ∀ a : α, ∃ u ∈ K, q u = a) {F : H → α → ℝ}
    (hF : ContDiff ℝ ∞ fun p : H × β ↦ F p.1 (q p.2)) :
    ∃ hFc : ∀ x : H, Continuous (F x),
      ContDiff ℝ ∞ fun x : H ↦ (⟨F x, hFc x⟩ : C(α, ℝ)) := by
  have hFc : ∀ x : H, Continuous (F x) := fun x ↦
    hq.continuous_iff.mpr (hF.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨hFc, ?_⟩
  let G : H × β → ℝ := fun p ↦ F p.1 (q p.2)
  have hG_ts : HasFTaylorSeriesUpTo (⊤ : ℕ∞) G (ftaylorSeries ℝ G) := hF.ftaylorSeries
  let ι (u : β) : H →ᴬ[ℝ] H × β :=
    { toFun := fun y ↦ (y, u)
      linear := LinearMap.inl ℝ H β
      map_vadd' := fun p v ↦ by simp
      cont := by fun_prop }
  have hι_lin : ∀ u : β, (ι u).contLinear = ContinuousLinearMap.inl ℝ H β := fun u ↦ by
    ext x <;> rfl
  have hslice_ts : ∀ u : β, HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun y ↦ F y (q u))
      (fun y m ↦ (ftaylorSeries ℝ G (y, u) m).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inl ℝ H β) := fun u ↦ by
    have h1 : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (G ∘ ⇑(ι u))
        (fun y m ↦ (ftaylorSeries ℝ G (ι u y) m).compContinuousLinearMap
          fun _ ↦ (ι u).contLinear) :=
      hasFTaylorSeriesUpToOn_univ_iff.mp
        ((hG_ts.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap (ι u))
    simp only [hι_lin u] at h1
    exact h1
  have hslice_eq : ∀ (u : β) (y : H) (m : ℕ),
      (ftaylorSeries ℝ G (y, u) m).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ H β) =
        iteratedFDeriv ℝ m (fun y' ↦ F y' (q u)) y := fun u y m ↦
    (hslice_ts u).eq_iteratedFDeriv (by simp) y
  have hcont_val : ∀ (x : H) (m : ℕ) (v : Fin m → H),
      Continuous fun a : α ↦ iteratedFDeriv ℝ m (fun y' ↦ F y' a) x v := fun x m v ↦ by
    rw [hq.continuous_iff]
    change Continuous fun u : β ↦ iteratedFDeriv ℝ m (fun y' ↦ F y' (q u)) x v
    have heq : (fun u : β ↦ iteratedFDeriv ℝ m (fun y' ↦ F y' (q u)) x v) =
        fun u ↦ (ftaylorSeries ℝ G (x, u) m) (fun i ↦ (v i, 0)) := funext fun u ↦ by
      rw [← hslice_eq u x m]
      rfl
    rw [heq]
    have hcont_ts : Continuous (fun u : β ↦ ftaylorSeries ℝ G (x, u) m) :=
      (hG_ts.cont m (by simp)).comp (continuous_const.prodMk continuous_id)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ H × β) ℝ
      (fun i ↦ (v i, 0))).continuous.comp hcont_ts
  let P : H → FormalMultilinearSeries ℝ H C(α, ℝ) := fun x m ↦
    let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ H) C(α, ℝ) :=
      { toFun := fun v ↦ ⟨fun a ↦ iteratedFDeriv ℝ m (fun y' ↦ F y' a) x v, hcont_val x m v⟩
        map_update_add' := fun v i v₁ v₂ ↦ by
          ext a
          exact (iteratedFDeriv ℝ m (fun y' ↦ F y' a) x).map_update_add v i v₁ v₂
        map_update_smul' := fun v i c v₁ ↦ by
          ext a
          simp }
    have hslice_cont : Continuous (fun u : β ↦
        (ftaylorSeries ℝ G (x, u) m).compContinuousLinearMap
          fun _ ↦ ContinuousLinearMap.inl ℝ H β) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin m ↦ ContinuousLinearMap.inl ℝ H β)).continuous.comp
        ((hG_ts.cont m (by simp)).comp (continuous_const.prodMk continuous_id))
    let B₀ : ℝ := (hK.exists_bound_of_continuousOn hslice_cont.continuousOn).choose
    have hB₀ : ∀ u ∈ K, ‖(ftaylorSeries ℝ G (x, u) m).compContinuousLinearMap
        fun _ ↦ ContinuousLinearMap.inl ℝ H β‖ ≤ B₀ :=
      (hK.exists_bound_of_continuousOn hslice_cont.continuousOn).choose_spec
    let B : ℝ := max B₀ 0
    have hB : 0 ≤ B := le_max_right _ _
    M.mkContinuous B fun v ↦ (ContinuousMap.norm_le _
      (mul_nonneg hB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun a ↦ by
      obtain ⟨u, hu, rfl⟩ := hK_surj a
      change |iteratedFDeriv ℝ m (fun y' ↦ F y' (q u)) x v| ≤ B * ∏ i, ‖v i‖
      have h1 : |iteratedFDeriv ℝ m (fun y' ↦ F y' (q u)) x v| ≤
          ‖iteratedFDeriv ℝ m (fun y' ↦ F y' (q u)) x‖ * ∏ i, ‖v i‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousMultilinearMap.le_opNorm _ v
      rw [← hslice_eq u x m] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right ((hB₀ u hu).trans (le_max_left B₀ 0))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  have hTS : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun x : H ↦ (⟨F x, hFc x⟩ : C(α, ℝ))) P := by
    rw [hasFTaylorSeriesUpTo_top_iff' le_rfl]
    refine ⟨fun x ↦ ?_, fun m x ↦ ?_⟩
    · ext a
      simp only [P, ContinuousMultilinearMap.curry0_apply, MultilinearMap.coe_mkContinuous,
        MultilinearMap.coe_mk, ContinuousMap.coe_mk, iteratedFDeriv_zero_apply]
    · rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
      intro ε hε
      by_cases hKne : K.Nonempty
      · let Φ_deriv : H × β → H →L[ℝ] (H [×m]→L[ℝ] ℝ) := fun p ↦
          ((ftaylorSeries ℝ G p (m + 1)).compContinuousLinearMap
            fun _ ↦ ContinuousLinearMap.inl ℝ H β).curryLeft
        have hΦ_cont : Continuous Φ_deriv :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ H) ℝ).continuous.comp
            ((ContinuousMultilinearMap.compContinuousLinearMapL
              (fun _ : Fin (m + 1) ↦ ContinuousLinearMap.inl ℝ H β)).continuous.comp
              (hG_ts.cont (m + 1) (by simp)))
        have hball : ∀ u : β, ∃ δ : ℝ, 0 < δ ∧
            (u ∈ K → ∀ (y : H) (u' : β), y ∈ Metric.ball x δ → u' ∈ Metric.ball u δ →
              ‖Φ_deriv (y, u') - Φ_deriv (x, u')‖ < ε / 2) := fun u ↦ by
          obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := (x, u)))
            (ε / 4) (by linarith)
          refine ⟨δ, hδ, fun _ y u' hy hu' ↦ ?_⟩
          have h1 : ‖Φ_deriv (y, u') - Φ_deriv (x, u)‖ < ε / 4 := by
            have hd : dist (y, u') (x, u) < δ :=
              max_lt (by simpa [Metric.mem_ball] using hy) (by simpa [Metric.mem_ball] using hu')
            simpa [dist_eq_norm] using hb hd
          have h2 : ‖Φ_deriv (x, u') - Φ_deriv (x, u)‖ < ε / 4 := by
            have hd : dist (x, u') (x, u) < δ :=
              max_lt (by simpa using hδ) (by simpa [Metric.mem_ball] using hu')
            simpa [dist_eq_norm] using hb hd
          calc ‖Φ_deriv (y, u') - Φ_deriv (x, u')‖
              = ‖(Φ_deriv (y, u') - Φ_deriv (x, u)) - (Φ_deriv (x, u') - Φ_deriv (x, u))‖ := by
                abel_nf
            _ ≤ ‖Φ_deriv (y, u') - Φ_deriv (x, u)‖ + ‖Φ_deriv (x, u') - Φ_deriv (x, u)‖ :=
                norm_sub_le _ _
            _ < ε / 4 + ε / 4 := add_lt_add h1 h2
            _ = ε / 2 := by ring
        choose δ hδ_pos hδ_bd using hball
        obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
          (fun u _ ↦ Metric.isOpen_ball)
          (fun u hu ↦ Set.mem_iUnion₂.mpr ⟨u, hu, Metric.mem_ball_self (hδ_pos u)⟩)
        let s : Finset β := ht_fin.toFinset
        have hs_sub : (s : Set β) ⊆ K := by simpa [s] using ht_sub
        have hs_cov : K ⊆ ⋃ u ∈ s, Metric.ball u (δ u) := by simpa [s] using ht_cov
        have hs_ne : s.Nonempty := by
          obtain ⟨u₀, hu₀⟩ := hKne
          obtain ⟨u, hus, _⟩ := Set.mem_iUnion₂.mp (hs_cov hu₀)
          exact ⟨u, hus⟩
        let r : ℝ := s.inf' hs_ne δ
        have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun u _ ↦ hδ_pos u
        refine Filter.mem_of_superset (Metric.ball_mem_nhds x hr_pos) fun y hy ↦ ?_
        have hderiv_bd : ∀ u' ∈ K, ∀ z ∈ Metric.ball x r,
            ‖Φ_deriv (z, u') - Φ_deriv (x, u')‖ ≤ ε / 2 := fun u' hu' z hz ↦ by
          obtain ⟨u, hus, hu'u⟩ := Set.mem_iUnion₂.mp (hs_cov hu')
          have hr_le : r ≤ δ u := Finset.inf'_le _ hus
          have hz' : z ∈ Metric.ball x (δ u) := Metric.ball_subset_ball hr_le hz
          exact (hδ_bd u (hs_sub hus) z u' hz' hu'u).le
        have hnorm_le : ‖P y m - P x m - (P x (m + 1)).curryLeft (y - x)‖ ≤
            (ε / 2) * ‖y - x‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound
            (mul_nonneg (by positivity) (norm_nonneg _)) fun v ↦ ?_
          refine (ContinuousMap.norm_le _
            (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).mpr fun a ↦ ?_
          obtain ⟨u', hu', rfl⟩ := hK_surj a
          let g : H → (H [×m]→L[ℝ] ℝ) := fun z ↦
            (ftaylorSeries ℝ G (z, u') m).compContinuousLinearMap
              fun _ ↦ ContinuousLinearMap.inl ℝ H β
          have hg_deriv : ∀ z : H, HasFDerivAt g (Φ_deriv (z, u')) z := fun z ↦
            (hslice_ts u').fderiv m (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) z
          have hmvt : ‖g y - g x - (Φ_deriv (x, u')) (y - x)‖ ≤ (ε / 2) * ‖y - x‖ := by
            refine (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
              (fun z _ ↦ (hg_deriv z).differentiableAt) (fun z hz ↦ ?_)
              (Metric.mem_ball_self hr_pos) hy
            rw [(hg_deriv z).fderiv]
            exact hderiv_bd u' hu' z hz
          have hval_eq : (P y m - P x m - (P x (m + 1)).curryLeft (y - x)) v (q u') =
              (g y - g x - (Φ_deriv (x, u')) (y - x)) v := by
            simp only [sub_apply, ContinuousMap.sub_apply, P,
              MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk, ContinuousMap.coe_mk,
              ContinuousMultilinearMap.curryLeft_apply]
            rw [← hslice_eq u' y m, ← hslice_eq u' x m, ← hslice_eq u' x (m + 1)]
            rfl
          rw [Real.norm_eq_abs, hval_eq]
          exact (ContinuousMultilinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right hmvt (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        rcases eq_or_ne y x with rfl | hyx
        · dsimp only [Set.mem_ofPred_eq]
          simp only [sub_self, map_zero, norm_zero, mul_zero, dist_self]
          exact hε
        · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
          have hmul : ‖y - x‖⁻¹ * ‖P y m - P x m - (P x (m + 1)).curryLeft (y - x)‖ ≤ ε / 2 := by
            rw [inv_mul_le_iff₀ hpos]
            linarith [hnorm_le]
          dsimp only [Set.mem_ofPred_eq]
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
          exact lt_of_le_of_lt hmul (by linarith)
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        have hα : IsEmpty α := ⟨fun a ↦ by obtain ⟨u, hu, _⟩ := hK_surj a; simp [hKne] at hu⟩
        refine Filter.Eventually.of_forall fun y ↦ ?_
        have hzero : P y m - P x m - (P x m.succ).curryLeft (y - x) = 0 := by
          ext v a; exact hα.elim a
        rw [hzero, norm_zero, mul_zero, dist_self]
        exact hε
  exact hTS.contDiff

end SmoothTorusTools

/-! ### 2. Smoothness of Transition Densities and Finite Cell Sums -/

section SmoothDensities

/-- Smoothness of `r ↦ periodicGaussian1D u (r : UnitAddCircle)` on `ℝ` for `u > 0`, via
`Real.contDiff_gaussianLatticeSum`. -/
theorem contDiff_periodicGaussian1D_coe {u : ℝ} (hu : 0 < u) :
    ContDiff ℝ ∞ fun r : ℝ ↦ periodicGaussian1D u (r : UnitAddCircle) := by
  have heq : (fun r : ℝ ↦ periodicGaussian1D u (r : UnitAddCircle)) =
      fun r : ℝ ↦ (√(2 * π * u))⁻¹ * Real.gaussianLatticeSum r (√u) := funext fun r ↦ by
    rw [periodicGaussian1D_coe hu r, Real.gaussianLatticeSum_def]
    have hgauss : ∀ k : ℤ, gaussianPDFReal 0 ⟨u, hu.le⟩ (r + k) =
        (√(2 * π * u))⁻¹ * rexp (-(((-k : ℤ) : ℝ) - r) ^ 2 / (2 * (√u) ^ 2)) := fun k ↦ by
      simp only [gaussianPDFReal, sub_zero, Real.sq_sqrt hu.le, Int.cast_neg]
      congr 2
      change -(r + (k : ℝ)) ^ 2 / (2 * u) = -(-(k : ℝ) - r) ^ 2 / (2 * u)
      ring
    simp_rw [hgauss, tsum_mul_left]
    congr 1
    exact (Equiv.neg ℤ).tsum_eq fun n : ℤ ↦ rexp (-((n : ℝ) - r) ^ 2 / (2 * (√u) ^ 2))
  rw [heq]
  exact contDiff_const.mul (Real.contDiff_gaussianLatticeSum (√u))

private theorem contDiff_stepKernelDensity2D_lift (v : VelocityField 2) {σ dt : ℝ} (hσ : σ ≠ 0)
    (hdt : 0 < dt) :
    ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      stepKernelDensity2D v σ dt (q.1 : UnitAddCircle) (fun i ↦ (q.2.1 i : UnitAddCircle))
        (fun i ↦ (q.2.2 i : UnitAddCircle)) := by
  have hv0 := isSmoothSpaceTime_iff.mp (v.smooth 0)
  have hv1 := isSmoothSpaceTime_iff.mp (v.smooth 1)
  have hvar : 0 < σ ^ 2 * dt := mul_pos (sq_pos_of_ne_zero hσ) hdt
  have harg0 : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      q.2.2 0 - liftStepDet2D v dt q.1 q.2.1 0 := by
    simp_rw [liftStepDet2D_zero]
    have hvel : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        v.val 0 (spaceTimeLift (q.1 + dt / 2) q.2.1) :=
      hv0.comp ((contDiff_fst.add contDiff_const).prodMk (contDiff_fst.comp contDiff_snd))
    exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_snd.comp contDiff_snd)).sub
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_fst.comp contDiff_snd)).add
        (contDiff_const.mul hvel))
  have harg1 : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      q.2.2 1 - liftStepDet2D v dt q.1 q.2.1 1 := by
    simp_rw [liftStepDet2D_one]
    have hinner : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (q.1 + dt / 2, fun j : Fin 2 ↦
          if j = 0 then
            q.2.1 0 + dt * v.val 0 (spaceTimeLift (q.1 + dt / 2) q.2.1)
          else q.2.1 1) := by
      refine (contDiff_fst.add contDiff_const).prodMk (contDiff_pi.mpr fun j ↦ ?_)
      fin_cases j
      · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_fst.comp contDiff_snd)).add
          (contDiff_const.mul
            (hv0.comp ((contDiff_fst.add contDiff_const).prodMk (contDiff_fst.comp contDiff_snd))))
      · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_fst.comp contDiff_snd)
    have hinner_eq : ∀ q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ),
        v.val 1 (spaceTimeLift (q.1 + dt / 2)
          ![q.2.1 0 + dt * v.val 0 (spaceTimeLift (q.1 + dt / 2) q.2.1), q.2.1 1]) =
        v.val 1 (spaceTimeLift (q.1 + dt / 2) (fun j : Fin 2 ↦
          if j = 0 then
            q.2.1 0 + dt * v.val 0 (spaceTimeLift (q.1 + dt / 2) q.2.1)
          else q.2.1 1)) := fun q ↦ by
      congr 2; ext j; fin_cases j <;> rfl
    simp_rw [hinner_eq]
    have hterm1 : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        dt * v.val 1 (spaceTimeLift (q.1 + dt / 2) (fun j : Fin 2 ↦
          if j = 0 then
            q.2.1 0 + dt * v.val 0 (spaceTimeLift (q.1 + dt / 2) q.2.1)
          else q.2.1 1)) :=
      contDiff_const.mul (hv1.comp hinner)
    exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_snd.comp contDiff_snd)).sub
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_fst.comp contDiff_snd)).add
        hterm1)
  have heq : (fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      stepKernelDensity2D v σ dt (q.1 : UnitAddCircle) (fun i ↦ (q.2.1 i : UnitAddCircle))
        (fun i ↦ (q.2.2 i : UnitAddCircle))) =
      fun q ↦ periodicGaussian1D (σ ^ 2 * dt) ((q.2.2 0 - liftStepDet2D v dt q.1 q.2.1 0 : ℝ) :
          UnitAddCircle) *
        periodicGaussian1D (σ ^ 2 * dt) ((q.2.2 1 - liftStepDet2D v dt q.1 q.2.1 1 : ℝ) :
          UnitAddCircle) := funext fun q ↦ by
    rw [stepKernelDensity2D_def]
    dsimp only
    rw [torusStepDet2D_coe]
    simp only [QuotientAddGroup.mk_sub]
  rw [heq]
  exact ((contDiff_periodicGaussian1D_coe hvar).comp harg0).mul
    ((contDiff_periodicGaussian1D_coe hvar).comp harg1)

private theorem contDiff_multiStepKernelDensity2D_succ_lift (v : VelocityField 2) {σ dt : ℝ}
    (hσ : σ ≠ 0) (hdt : 0 < dt) (k : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      multiStepKernelDensity2D v σ dt (q.1 : UnitAddCircle) (k + 1)
        (fun i ↦ (q.2.1 i : UnitAddCircle)) (fun i ↦ (q.2.2 i : UnitAddCircle)) := by
  induction k with
  | zero =>
    simpa only [zero_add, multiStepKernelDensity2D_one] using
      contDiff_stepKernelDensity2D_lift v hσ hdt
  | succ k ih =>
    simp_rw [multiStepKernelDensity2D_succ_succ]
    refine contDiff_integral_torus (H := ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) ?_
    have hu_cd : ContDiff ℝ ∞ fun u : ℝ × ℝ ↦ (fun i : Fin 2 ↦ if i = 0 then u.1 else u.2) :=
      contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
    have hu_eq' : ∀ u : ℝ × ℝ,
        ![(u.1 : UnitAddCircle), (u.2 : UnitAddCircle)] =
          fun i : Fin 2 ↦ ((if i = 0 then u.1 else u.2 : ℝ) : UnitAddCircle) := fun u ↦ by
      ext i; fin_cases i <;> rfl
    simp_rw [hu_eq']
    have hleft : ContDiff ℝ ∞ fun p : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × (ℝ × ℝ) ↦
        multiStepKernelDensity2D v σ dt (p.1.1 : UnitAddCircle) (k + 1)
          (fun i ↦ (p.1.2.1 i : UnitAddCircle))
          (fun i ↦ ((if i = 0 then p.2.1 else p.2.2 : ℝ) : UnitAddCircle)) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk (hu_cd.comp contDiff_snd)))
    have hτ : ∀ p : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × (ℝ × ℝ),
        (p.1.1 : UnitAddCircle) + (((k + 1 : ℕ) : ℝ) * dt : UnitAddCircle) =
          ((p.1.1 + ((k + 1 : ℕ) : ℝ) * dt : ℝ) : UnitAddCircle) := fun p ↦ by
      rw [QuotientAddGroup.mk_add]
    simp_rw [hτ]
    have hright : ContDiff ℝ ∞ fun p : (ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) × (ℝ × ℝ) ↦
        stepKernelDensity2D v σ dt ((p.1.1 + ((k + 1 : ℕ) : ℝ) * dt : ℝ) : UnitAddCircle)
          (fun i ↦ ((if i = 0 then p.2.1 else p.2.2 : ℝ) : UnitAddCircle))
          (fun i ↦ (p.1.2.2 i : UnitAddCircle)) :=
      (contDiff_stepKernelDensity2D_lift v hσ hdt).comp
        (((contDiff_fst.comp contDiff_fst).add contDiff_const).prodMk
          ((hu_cd.comp contDiff_snd).prodMk
            (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
    exact hleft.mul hright

/-- Joint $C^\infty$ smoothness of the lifted 1-period density `periodKernelDensity2D` in
`(τ, x, y)`. -/
theorem contDiff_periodKernelDensity2D_lift (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) :
    ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      periodKernelDensity2D v σ N (q.1 : UnitAddCircle) (fun i ↦ (q.2.1 i : UnitAddCircle))
        (fun i ↦ (q.2.2 i : UnitAddCircle)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hdt : (0 : ℝ) < 1 / ((m.succ : ℕ) : ℝ) := by positivity
  simpa only [periodKernelDensity2D_def] using
    contDiff_multiStepKernelDensity2D_succ_lift v hσ hdt m

/-- Finite $N$-step inhomogeneity sum `finiteCellSum v σ N g` appearing on the RHS of the 1-period
equation `(I - I_{τ, 1+τ}) w = G`. -/
def finiteCellSum (v : VelocityField 2) (σ : ℝ) (N : ℕ) (g : SpaceTimeTorus 2 → ℝ)
    (p : SpaceTimeTorus 2) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ∫ y : UnitAddTorus (Fin 2),
    g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
      ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2)

/-- Definitional unfolding of `finiteCellSum`. -/
theorem finiteCellSum_def (v : VelocityField 2) (σ : ℝ) (N : ℕ) (g : SpaceTimeTorus 2 → ℝ) :
    finiteCellSum v σ N g = fun p ↦
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2) :=
  by rfl

/-- Pointwise evaluation of `finiteCellSum`. -/
@[simp] theorem finiteCellSum_apply (v : VelocityField 2) (σ : ℝ) (N : ℕ)
    (g : SpaceTimeTorus 2 → ℝ) (p : SpaceTimeTorus 2) :
    finiteCellSum v σ N g p =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ∫ y : UnitAddTorus (Fin 2),
        g (p.1 + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) p.1 i p.2) :=
  by rfl

/-- Spatial zero mean of `finiteCellSum` when `g` is bounded, measurable, and spatial mean-zero. -/
theorem finiteCellSum_meanZero (v : VelocityField 2) (σ : ℝ) (N : ℕ) {g : SpaceTimeTorus 2 → ℝ}
    {M : ℝ} (hgm : Measurable g) (hgb : ∀ p, |g p| ≤ M) (hgmean : IsMeanZeroSpace 2 g) :
    IsMeanZeroSpace 2 (finiteCellSum v σ N g) := by
  rw [isMeanZeroSpace_iff]
  intro τ
  let F : ℕ → UnitAddTorus (Fin 2) → ℝ := fun i x ↦ ∫ y : UnitAddTorus (Fin 2),
    g (τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
      ∂(multiStepKernel2D v σ (1 / (N : ℝ)) τ i x)
  have hF_int : ∀ i : ℕ, Integrable (F i) volume := fun i ↦ by
    refine .of_bound ?_ M (Eventually.of_forall fun x ↦ ?_)
    · have hgm' : StronglyMeasurable (fun y : UnitAddTorus (Fin 2) ↦
          g (τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)) :=
        (hgm.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      exact hgm'.integral_kernel.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine abs_integral_le_integral_abs.trans ?_
      have hint : Integrable (fun y : UnitAddTorus (Fin 2) ↦
          g (τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y))
          (multiStepKernel2D v σ (1 / (N : ℝ)) τ i x) :=
        .of_bound (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
          (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hgb _)
      simpa [measure_univ] using integral_mono hint.abs (integrable_const M) fun y ↦ hgb _
  have hterm0 : ∀ i : ℕ, ∫ x : UnitAddTorus (Fin 2), F i x ∂volume = 0 := fun i ↦ by
    set τi : UnitAddCircle := τ + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle)
    have hint_g : Integrable (fun y : UnitAddTorus (Fin 2) ↦ g (τi, y))
        (volume : Measure (UnitAddTorus (Fin 2))) :=
      .of_bound (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
        (Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hgb (τi, y))
    have hcomp : ((multiStepKernel2D v σ (1 / (N : ℝ)) τ i) ∘ₖ Kernel.const Unit volume) () =
        volume := by
      rw [Kernel.comp_const, Kernel.const_apply,
        (multiStepKernel2D_invariant_volume v σ (1 / (N : ℝ)) τ i).def]
    have hint' : Integrable (fun y ↦ g (τi, y))
        (((multiStepKernel2D v σ (1 / (N : ℝ)) τ i) ∘ₖ Kernel.const Unit volume) ()) :=
      hcomp.symm ▸ hint_g
    have heq := (Kernel.integral_comp hint').symm
    simp only [Kernel.const_apply] at heq
    rw [heq, hcomp]
    exact isMeanZeroSpace_iff.mp hgmean τi
  simp only [finiteCellSum]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hF_int i]
  simp_rw [hterm0]
  simp

/-- Joint $C^\infty$ smoothness of `finiteCellSum v σ N g` when `g` is smooth. -/
theorem isSmoothSpaceTime_finiteCellSum (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    {N : ℕ} (hN : 0 < N) {g : SpaceTimeTorus 2 → ℝ} (hg : IsSmoothSpaceTime 2 g) :
    IsSmoothSpaceTime 2 (finiteCellSum v σ N g) := by
  rw [isSmoothSpaceTime_iff]
  have hdt : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hg_cd := isSmoothSpaceTime_iff.mp hg
  have hterm_cd : ∀ i : ℕ, ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) ↦
      ∫ y : UnitAddTorus (Fin 2),
        g ((q.1 : UnitAddCircle) + ((((i : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle), y)
          ∂(multiStepKernel2D v σ (1 / (N : ℝ)) (q.1 : UnitAddCircle) i
            (fun j ↦ (q.2 j : UnitAddCircle))) := fun i ↦ by
    cases i with
    | zero =>
      have heq : (fun q : ℝ × (Fin 2 → ℝ) ↦ ∫ y : UnitAddTorus (Fin 2),
          g ((q.1 : UnitAddCircle) + ((((0 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y)
            ∂(multiStepKernel2D v σ (1 / (N : ℝ)) (q.1 : UnitAddCircle) 0
              (fun j ↦ (q.2 j : UnitAddCircle)))) =
          fun q : ℝ × (Fin 2 → ℝ) ↦
            g (spaceTimeLift (q.1 + (1 / 2) * (1 / (N : ℝ))) q.2) := funext fun q ↦ by
        simp only [Nat.cast_zero, zero_add, multiStepKernel2D_zero, Kernel.id_apply]
        rw [integral_dirac _ _]
        simp only [spaceTimeLift_apply, QuotientAddGroup.mk_add]
      rw [heq]
      exact hg_cd.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
    | succ m =>
      have hdens : ∀ q : ℝ × (Fin 2 → ℝ),
          (∫ y : UnitAddTorus (Fin 2),
            g ((q.1 : UnitAddCircle) + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y)
              ∂(multiStepKernel2D v σ (1 / (N : ℝ)) (q.1 : UnitAddCircle) (m + 1)
                (fun j ↦ (q.2 j : UnitAddCircle)))) =
          ∫ y : UnitAddTorus (Fin 2),
            g ((q.1 : UnitAddCircle) + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ), y) *
              multiStepKernelDensity2D v σ (1 / (N : ℝ)) (q.1 : UnitAddCircle) (m + 1)
                (fun j ↦ (q.2 j : UnitAddCircle)) y ∂volume := fun q ↦ by
        rw [multiStepKernel2D_succ_eq_withDensity v hσ hdt (q.1 : UnitAddCircle) m _]
        have hd_meas : Measurable (fun y : UnitAddTorus (Fin 2) ↦ ENNReal.ofReal
            (multiStepKernelDensity2D v σ (1 / (N : ℝ)) (q.1 : UnitAddCircle) (m + 1)
              (fun j ↦ (q.2 j : UnitAddCircle)) y)) :=
          ((continuous_multiStepKernelDensity2D_succ v σ (1 / (N : ℝ)) m).comp
            (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))).measurable.ennreal_ofReal
        rw [integral_withDensity_eq_integral_toReal_smul hd_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal (multiStepKernelDensity2D_nonneg _ _ _ _ _ _ _),
          mul_comm]
      simp_rw [hdens]
      refine contDiff_integral_torus (H := ℝ × (Fin 2 → ℝ)) ?_
      have hu_cd : ContDiff ℝ ∞ fun u : ℝ × ℝ ↦ (fun j : Fin 2 ↦ if j = 0 then u.1 else u.2) :=
        contDiff_pi.mpr fun j ↦ by fin_cases j <;> [exact contDiff_fst; exact contDiff_snd]
      have hu_eq' : ∀ u : ℝ × ℝ,
          ![(u.1 : UnitAddCircle), (u.2 : UnitAddCircle)] =
            fun j : Fin 2 ↦ ((if j = 0 then u.1 else u.2 : ℝ) : UnitAddCircle) := fun u ↦ by
        ext j; fin_cases j <;> rfl
      simp_rw [hu_eq']
      have hτ : ∀ q : (ℝ × (Fin 2 → ℝ)) × (ℝ × ℝ),
          (q.1.1 : UnitAddCircle) + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) =
            ((q.1.1 + ((m + 1 : ℕ) + 1 / 2) * (1 / (N : ℝ)) : ℝ) : UnitAddCircle) := fun q ↦ by
        rw [QuotientAddGroup.mk_add]
      have hleft : ContDiff ℝ ∞ fun p : (ℝ × (Fin 2 → ℝ)) × (ℝ × ℝ) ↦
          g ((p.1.1 : UnitAddCircle) + ((((m + 1 : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)) : ℝ),
            fun j ↦ ((if j = 0 then p.2.1 else p.2.2 : ℝ) : UnitAddCircle)) := by
        simp_rw [hτ, ← spaceTimeLift_apply]
        have hfst : ContDiff ℝ ∞ fun p : (ℝ × (Fin 2 → ℝ)) × (ℝ × ℝ) ↦
            p.1.1 + ((m + 1 : ℕ) + 1 / 2) * (1 / (N : ℝ)) :=
          (contDiff_fst.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × (Fin 2 → ℝ)) (F := ℝ × ℝ))).add
            contDiff_const
        exact hg_cd.comp (hfst.prodMk (hu_cd.comp contDiff_snd))
      have hright : ContDiff ℝ ∞ fun p : (ℝ × (Fin 2 → ℝ)) × (ℝ × ℝ) ↦
          multiStepKernelDensity2D v σ (1 / (N : ℝ)) (p.1.1 : UnitAddCircle) (m + 1)
            (fun j ↦ (p.1.2 j : UnitAddCircle))
            (fun j ↦ ((if j = 0 then p.2.1 else p.2.2 : ℝ) : UnitAddCircle)) :=
        (contDiff_multiStepKernelDensity2D_succ_lift v hσ hdt m).comp
          ((contDiff_fst.comp contDiff_fst).prodMk
            ((contDiff_snd.comp contDiff_fst).prodMk (hu_cd.comp contDiff_snd)))
      exact hleft.mul hright
  simp only [finiteCellSum, spaceTimeLift_apply]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hterm_cd i)

end SmoothDensities

end Papers.arxiv_2106_00953
