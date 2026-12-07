module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Liouville-type results in two dimensions for stationary points of functionals with linear
   growth", arXiv:2101.00623 (v2), https://arxiv.org/abs/2101.00623. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2101_00623.LiouvilleEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Dimensional Liouville Theorems for μ-Elliptic Systems of Linear Growth

This module formalizes the global Liouville-type theorems for entire solutions `u : ℝ² → ℝ^N` of
two-dimensional degenerate `μ`-elliptic Euler–Lagrange systems `div [∇F(∇u)] = 0` of linear growth
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2101_00623.integrable_secondVariationDensity`,
  `Papers.arxiv_2101_00623.exists_ball_gradMat_norm_integral_le`,
  `Papers.arxiv_2101_00623.integral_secondVariationDensity_eq_zero`: global `L¹` integrability
  and identical vanishing of the second-variation density under `O(‖x‖)` growth.
* `Papers.arxiv_2101_00623.liouville_const_of_sublinear_growth`,
  `Papers.arxiv_2101_00623.liouville_const_of_bddAbove_norm`,
  `Papers.arxiv_2101_00623.liouville_affine_of_limsup_div_norm_lt_top`,
  `Papers.arxiv_2101_00623.liouville_affine_of_iSup_gradMat_lt_top`,
  `Papers.arxiv_2101_00623.liouville_affine_of_bddAbove_gradMat`: global Liouville theorems.
* `Papers.arxiv_2101_00623.exists_vector_minimalSurface_liouville_witness`,
  `Papers.arxiv_2101_00623.exists_quadratic_harmonic_non_affine_system_solution`: genuine
  vector-valued (`N = 2`) intended-domain witness and hypothesis-sharpness counterexample.

## Source correspondence

Read against `arXiv:2101.00623v2` (`Liouville_linear_extended.tex`): Section 1, Theorem 1.1
(Eqs. (1.4)–(1.6)) and Remark 1.1(a); Section 3, Eqs. (3.1)–(3.5).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_00623

/-! ### 1. Global Liouville Theorems under Sublinear, At-Most-Linear, and Bounded-Gradient Growth -/

private lemma integrable_and_integral_le_of_ball_integral_le
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ R > 0, ∫ x in Metric.ball 0 R, g x ≤ B) :
    Integrable g volume ∧ ∫ x, g x ≤ B := by
  let s : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ Metric.ball 0 ((n : ℝ) + 1)
  let fn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun n ↦ (s n).indicator fun x ↦ ENNReal.ofReal (g x)
  have hfn_meas : ∀ n, Measurable (fn n) :=
    fun n ↦ hg_cont.measurable.ennreal_ofReal.indicator measurableSet_ball
  have hfn_mono : Monotone fn := fun m n hmn x ↦
    indicator_le_indicator_of_subset
      (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1))
      (fun _ ↦ zero_le) x
  have hsup_eq : ∀ x, (⨆ n, fn n x) = ENNReal.ofReal (g x) := fun x ↦ by
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ x) ?_
    let n : ℕ := Nat.floor ‖x‖ + 1
    have hx_mem : x ∈ s n := by
      rw [Metric.mem_ball, dist_zero_right]
      have hlt : ‖x‖ < (Nat.floor ‖x‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
      push_cast [n]; linarith
    simpa [fn, hx_mem] using le_iSup (fun k ↦ fn k x) n
  have hlint_n : ∀ n, ∫⁻ x, fn n x ≤ ENNReal.ofReal B := fun n ↦ by
    have hR : 0 < (n : ℝ) + 1 := by positivity
    rw [lintegral_indicator measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_ball_of_continuous hg_cont _)
        (Eventually.of_forall hg_nn)]
    exact ENNReal.ofReal_le_ofReal (hB ((n : ℝ) + 1) hR)
  have hlint_le : ∫⁻ x, ENNReal.ofReal (g x) ≤ ENNReal.ofReal B := by
    simp_rw [← hsup_eq]
    rw [lintegral_iSup hfn_meas hfn_mono]
    exact iSup_le hlint_n
  have hfin : HasFiniteIntegral g volume := by
    change ∫⁻ x, ‖g x‖ₑ < ⊤
    simp_rw [Real.eNorm_eq_ofReal (hg_nn _)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hg_int : Integrable g volume := ⟨hg_cont.aestronglyMeasurable, hfin⟩
  refine ⟨hg_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
  exact hlint_le

/-- Liouville theorem under sublinear growth at infinity: if `u ∈ C²(ℝ², ℝ^N)` solves the
`μ`-elliptic system `div [∇F(∇u)] = 0` with `1 < μ`, bounded gradient, and two-sided Hessian
bounds, and `‖u x‖ / ‖x‖ → 0` along the cocompact filter, then `u` is constant. -/
theorem liouville_const_of_sublinear_growth {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam Lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hhess : ∀ Z Y,
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hlim : Filter.Tendsto (fun x ↦ ‖u x‖ / ‖x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) :
    ∃ c : EuclideanSpace ℝ (Fin N), ∀ x, u x = c := by
  obtain ⟨C_cac, hC_cac_pos, hC_cac⟩ :=
    exists_caccioppoli_eps_annulus_bound hF hlam hLam hμ hhess hu hsol
  obtain ⟨C_ann, hC_ann_pos, hC_ann⟩ :=
    exists_annular_inner_grad_sub_le_sup hF hM hlam hμ hgrad (fun Z Y ↦ (hhess Z Y).1) hu hsol
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV₁_pos : 0 < V₁ := volume_unitBall_fin2_toReal_pos
  let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (1 + ‖gradMat u x‖) ^ (-μ) * hessianMatSq u x
  have hw_cont : Continuous w := by
    dsimp [w]
    refine ((continuous_const.add (contDiff_gradMat hu).continuous.norm).rpow_const
      fun x ↦ ?_).mul (continuous_hessianMatSq hu)
    have hp : 0 < 1 + ‖gradMat u x‖ := by linarith [norm_nonneg (gradMat u x)]
    exact Or.inl hp.ne'
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (hessianMatSq_nonneg u x)
  have hball_eps : ∀ ε > 0, ∀ R > 0,
      ∫ x in Metric.ball 0 R, w x ≤ (4 * C_cac * V₁ + 1) * ε := by
    intro ε hε
    have hθ_pos : 0 < auxTheta lam μ ε := auxTheta_pos hlam hμ hε
    let K_coeff : ℝ := C_cac * (auxTheta lam μ ε)⁻¹ * C_ann
    have hK_coeff_pos : 0 < K_coeff := by positivity
    let δ : ℝ := ε / (5 / 2 * K_coeff)
    obtain ⟨K, hK_comp, hK_sub⟩ :=
      Filter.mem_cocompact.mp (hlim.eventually (Iio_mem_nhds (by positivity : 0 < δ)))
    obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let R₀ : ℝ := max (2 * max R_K 0 + 2) 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hlarge : ∀ r ≥ R₀, ∫ x in Metric.ball 0 r, w x ≤ (4 * C_cac * V₁ + 1) * ε := fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
      let A_r : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * r) \ Metric.ball 0 r
      let K_r : Set (EuclideanSpace ℝ (Fin 2)) :=
        Metric.closedBall 0 (5 * r / 2) \ Metric.ball 0 (r / 2)
      have hsup_le : sSup ((fun x ↦ ‖u x‖) '' K_r) ≤ (5 / 2 * δ) * r := by
        refine csSup_le (Set.Nonempty.image _ (nonempty_enlargedAnnulus hr_pos)) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_lo : r / 2 ≤ ‖x‖ := by
          have hnb := hx.2; rw [Metric.mem_ball, dist_zero_right] at hnb; linarith
        have hx_hi : ‖x‖ ≤ 5 * r / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
        have hx_pos : 0 < ‖x‖ := by linarith
        have hx_not_K : x ∉ K := fun hm ↦ by
          have hcb := hR_K hm; rw [Metric.mem_closedBall, dist_zero_right] at hcb
          linarith [(le_max_left _ _).trans hr, le_max_left R_K 0]
        have hlt_x : ‖u x‖ / ‖x‖ < δ := hK_sub hx_not_K
        have hlt_x' : ‖u x‖ < δ * ‖x‖ := (div_lt_iff₀ hx_pos).mp hlt_x
        have hmul : δ * ‖x‖ ≤ δ * (5 * r / 2) := mul_le_mul_of_nonneg_left hx_hi (by positivity)
        linarith
      let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun x ↦ ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ
      have hd_int : IntegrableOn d A_r volume := integrableOn_dyadicAnnulus_of_continuous
        ((((hF.continuous_gradient (by norm_num)).comp (contDiff_gradMat hu).continuous).sub
          continuous_const).inner (contDiff_gradMat hu).continuous) r
      have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ε) A_r volume :=
        integrableOn_dyadicAnnulus_of_continuous continuous_const r
      have hsplit_A : ∫ x in A_r, (ε + (auxTheta lam μ ε)⁻¹ * d x) =
          (volume A_r).toReal * ε + (auxTheta lam μ ε)⁻¹ * ∫ x in A_r, d x := by
        change ∫ x in A_r, ((fun _ ↦ ε) x + ((auxTheta lam μ ε)⁻¹ * d x)) = _
        rw [integral_add hc_int (hd_int.const_mul _), setIntegral_const, Measure.real, smul_eq_mul,
          integral_const_mul]
      have hcac_r := hC_cac r hr_pos ε hε
      rw [hsplit_A, rpow_neg_two_eq_inv_sq hr_pos.le] at hcac_r
      have hann_r := hC_ann r hr_pos
      have hvol_A := volume_dyadicAnnulus_toReal_le hr_pos.le
      have hterm2 : C_cac * (r ^ 2)⁻¹ * ((auxTheta lam μ ε)⁻¹ * ∫ x in A_r, d x) ≤ ε := by
        calc
          C_cac * (r ^ 2)⁻¹ * ((auxTheta lam μ ε)⁻¹ * ∫ x in A_r, d x)
            ≤ C_cac * (r ^ 2)⁻¹ *
                ((auxTheta lam μ ε)⁻¹ * (C_ann * r * sSup ((fun x ↦ ‖u x‖) '' K_r))) := by gcongr
          _ = K_coeff * r⁻¹ * sSup ((fun x ↦ ‖u x‖) '' K_r) := by
                dsimp [K_coeff]; field_simp [hr_pos.ne']
          _ ≤ K_coeff * r⁻¹ * ((5 / 2 * δ) * r) :=
                mul_le_mul_of_nonneg_left hsup_le (by positivity)
          _ = ε := by dsimp [δ]; field_simp [hr_pos.ne', hK_coeff_pos.ne']
      have hterm1 : C_cac * (r ^ 2)⁻¹ * ((volume A_r).toReal * ε) ≤ 4 * C_cac * V₁ * ε := by
        calc
          C_cac * (r ^ 2)⁻¹ * ((volume A_r).toReal * ε)
            ≤ C_cac * (r ^ 2)⁻¹ * ((4 * V₁ * r ^ 2) * ε) := by gcongr
          _ = 4 * C_cac * V₁ * ε := by field_simp [hr_pos.ne']
      linarith
    intro R hR
    rcases le_or_gt R₀ R with hge | hlt
    · exact hlarge R hge
    · exact (integral_mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hlt.le) le_rfl)
        (Eventually.of_forall hw_nn) (integrableOn_ball_of_continuous hw_cont R₀)).trans
        (hlarge R₀ le_rfl)
  have hw_int : Integrable w volume :=
    (integrable_and_integral_le_of_ball_integral_le hw_cont hw_nn (by positivity)
      (hball_eps 1 zero_lt_one)).1
  have hint_zero : ∫ x, w x = 0 := by
    refine le_antisymm ?_ (integral_nonneg hw_nn)
    by_contra hpos
    push Not at hpos
    let ε₀ : ℝ := (∫ x, w x) / (2 * (4 * C_cac * V₁ + 1))
    have hle := (integrable_and_integral_le_of_ball_integral_le hw_cont hw_nn (by positivity)
      (hball_eps ε₀ (div_pos hpos (by positivity)))).2
    have hhalf : (4 * C_cac * V₁ + 1) * ε₀ = (∫ x, w x) / 2 := by
      dsimp [ε₀]; field_simp [(by positivity : (4 * C_cac * V₁ + 1 : ℝ) ≠ 0)]
    linarith
  have hw_eq0 : ∀ x, w x = 0 :=
    congrFun ((hw_cont.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hw_nn hw_int).mp hint_zero))
  have hhess0 : ∀ x, hessianMatSq u x = 0 := fun x ↦
    (mul_eq_zero.mp (hw_eq0 x)).resolve_left
      (Real.rpow_pos_of_pos (by positivity) _).ne'
  obtain ⟨A, a, hAa⟩ := (hessianMatSq_eq_zero_iff_exists_clm_add hu).mp hhess0
  have hA0 : ∀ v : EuclideanSpace ℝ (Fin 2), A v = 0 := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · exact map_zero A
    · by_contra hAv
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hAv_pos : 0 < ‖A v‖ := norm_pos_iff.mpr hAv
      let δ : ℝ := ‖A v‖ / (2 * ‖v‖)
      obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
        (hlim.eventually (Iio_mem_nhds (div_pos hAv_pos (by positivity) : 0 < δ)))
      obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      let t : ℝ := max ((max R_K 0 + 1) / ‖v‖) ((2 * ‖a‖ + 1) / ‖A v‖)
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by positivity) hv_pos) (le_max_left _ _)
      have htv_norm : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hnot_K : t • v ∉ K := fun hm ↦ by
        have hcb := hR_K hm; rw [Metric.mem_closedBall, dist_zero_right, htv_norm] at hcb
        linarith [(div_le_iff₀ hv_pos).mp (le_max_left _ _ : (max R_K 0 + 1) / ‖v‖ ≤ t),
          le_max_left R_K 0]
      have htv_pos : 0 < ‖t • v‖ := by rw [htv_norm]; positivity
      have hu_lt : ‖u (t • v)‖ < (t / 2) * ‖A v‖ := by
        have h1 : ‖u (t • v)‖ < δ * (t * ‖v‖) := by
          rw [← htv_norm]; exact (div_lt_iff₀ htv_pos).mp (hK_sub hnot_K)
        have h2 : δ * (t * ‖v‖) = (t / 2) * ‖A v‖ := by dsimp [δ]; field_simp [hv_pos.ne']
        rwa [h2] at h1
      have hrev : t * ‖A v‖ ≤ ‖u (t • v)‖ + ‖a‖ := by
        have heq : t • A v = u (t • v) - a := by rw [hAa (t • v), map_smul, add_sub_cancel_right]
        calc
          t * ‖A v‖ = ‖t • A v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ = ‖u (t • v) - a‖ := by rw [heq]
          _ ≤ ‖u (t • v)‖ + ‖a‖ := norm_sub_le _ _
      linarith [(div_le_iff₀ hAv_pos).mp (le_max_right _ _ : (2 * ‖a‖ + 1) / ‖A v‖ ≤ t)]
  refine ⟨a, fun x ↦ ?_⟩
  rw [hAa x, hA0 x, zero_add]

/-- Every globally bounded map `u : ℝ² → ℝ^N` satisfies the sublinear growth condition
`‖u x‖ / ‖x‖ → 0` along the cocompact filter. -/
theorem tendsto_div_norm_zero_of_bddAbove_norm {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hbdd : BddAbove (Set.range fun x ↦ ‖u x‖)) :
    Filter.Tendsto (fun x ↦ ‖u x‖ / ‖x‖)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hbdd
  let B' : ℝ := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  have hu_le : ∀ x, ‖u x‖ ≤ B' := fun x ↦
    (hB (mem_range_self x)).trans ((le_max_left B 0).trans (by linarith))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(isCompact_closedBall 0 (B' / ε)).compl_mem_cocompact] with x hx
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
  push Not at hx
  have hx_pos : 0 < ‖x‖ := lt_trans (div_pos hB'_pos hε) hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hx_pos.le),
    div_lt_iff₀ hx_pos]
  exact (hu_le x).trans_lt (by linarith [(div_lt_iff₀ hε).mp hx])

/-- Every bounded entire `C²` solution `u : ℝ² → ℝ^N` of a two-dimensional `μ`-elliptic system of
linear growth (`1 < μ`) is constant. -/
theorem liouville_const_of_bddAbove_norm {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam Lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hhess : ∀ Z Y,
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hbdd : BddAbove (Set.range fun x ↦ ‖u x‖)) :
    ∃ c : EuclideanSpace ℝ (Fin N), ∀ x, u x = c :=
  liouville_const_of_sublinear_growth hF hM hlam hLam hμ hgrad hhess hu hsol
    (tendsto_div_norm_zero_of_bddAbove_norm hbdd)

/-- Equivalence between finiteness of the extended-real cocompact `limsup` of `‖u x‖ / ‖x‖` and an
explicit exterior linear growth bound `‖u x‖ / ‖x‖ ≤ C` for `‖x‖ ≥ R`. -/
theorem limsup_ofReal_div_norm_lt_top_iff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} :
    Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) < ⊤ ↔
    ∃ C R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → ‖u x‖ / ‖x‖ ≤ C := by
  constructor
  · intro hlt
    set L : ℝ≥0∞ := Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2)))
    have hL_lt : L < L + 1 := ENNReal.lt_add_right hlt.ne one_ne_zero
    have hL1_fin : L + 1 ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.one_lt_top⟩).ne
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (Filter.eventually_lt_of_limsup_lt hL_lt)
    obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    refine ⟨(L + 1).toReal, max R₀ 0 + 1, fun x hx ↦ ?_⟩
    have hx_not_K : x ∉ K := fun hm ↦ by
      have hcb := hR₀ hm; rw [Metric.mem_closedBall, dist_zero_right] at hcb
      linarith [le_max_left R₀ 0]
    have hlt_x : ENNReal.ofReal (‖u x‖ / ‖x‖) < L + 1 := hK_sub hx_not_K
    rcases le_or_gt (‖u x‖ / ‖x‖) 0 with hnp | hpos
    · exact hnp.trans ENNReal.toReal_nonneg
    · have hle := ENNReal.toReal_mono hL1_fin hlt_x.le
      rwa [ENNReal.toReal_ofReal hpos.le] at hle
  · rintro ⟨C, R, hCR⟩
    have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin 2) in Filter.cocompact (EuclideanSpace ℝ (Fin 2)),
        ENNReal.ofReal (‖u x‖ / ‖x‖) ≤ ENNReal.ofReal (max C 0) := by
      filter_upwards [(isCompact_closedBall 0 (max R 1)).compl_mem_cocompact] with x hx
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
      push Not at hx
      exact ENNReal.ofReal_le_ofReal ((hCR x ((le_max_left R 1).trans hx.le)).trans
        (le_max_left C 0))
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top

private lemma exists_affine_norm_bound_of_limsup_lt_top {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : Continuous u)
    (hlimsup : Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) < ⊤) :
    ∃ M₀ ≥ 0, ∃ C_u ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2), ‖u x‖ ≤ M₀ + C_u * ‖x‖ := by
  obtain ⟨C, R, hCR⟩ := limsup_ofReal_div_norm_lt_top_iff.mp hlimsup
  let R₁ : ℝ := max R 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₁)
    |>.exists_bound_of_continuousOn hu.continuousOn
  let M₀ : ℝ := max B 0
  let C_u : ℝ := max C 0
  refine ⟨M₀, le_max_right _ _, C_u, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₁
  · have h1 : ‖u x‖ ≤ M₀ := (hB x hx).trans (le_max_left B 0)
    have h2 : 0 ≤ C_u * ‖x‖ := mul_nonneg (le_max_right C 0) (norm_nonneg x)
    linarith
  · rw [Metric.mem_closedBall, dist_zero_right] at hx
    push Not at hx
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hx.le)
    have hdiv : ‖u x‖ / ‖x‖ ≤ C_u :=
      (hCR x ((le_max_left R 1).trans hx.le)).trans (le_max_left C 0)
    have hmul : ‖u x‖ ≤ C_u * ‖x‖ := (div_le_iff₀ hx_pos).mp hdiv
    have hM₀_nn : 0 ≤ M₀ := le_max_right B 0
    linarith

/-- Global `L¹` integrability of `secondVariationDensity F u` on `ℝ²` for any `C²` solution `u`
with finite cocompact `limsup` of `‖u x‖ / ‖x‖`. -/
theorem integrable_secondVariationDensity {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam Lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hhess : ∀ Z Y,
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hlimsup : Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) < ⊤) :
    Integrable (secondVariationDensity F u) volume := by
  obtain ⟨M₀, hM₀_nn, C_u, hC_u_nn, hu_bound⟩ :=
    exists_affine_norm_bound_of_limsup_lt_top hu.continuous hlimsup
  obtain ⟨C_cac, hC_cac_pos, hC_cac⟩ :=
    exists_caccioppoli_secondVariation_ball hF hlam hLam hhess hu hsol
  obtain ⟨C_ann, hC_ann_pos, hC_ann⟩ :=
    exists_annular_inner_grad_sub_le_sup hF hM hlam hμ hgrad (fun Z Y ↦ (hhess Z Y).1) hu hsol
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV₁_pos : 0 < V₁ := volume_unitBall_fin2_toReal_pos
  have hθ1_pos : 0 < auxTheta lam μ 1 := auxTheta_pos hlam hμ zero_lt_one
  let sv : EuclideanSpace ℝ (Fin 2) → ℝ := secondVariationDensity F u
  have hsv_cont : Continuous sv := continuous_secondVariationDensity hF hu
  have hsv_nn : ∀ x, 0 ≤ sv x := secondVariationDensity_nonneg hlam.le (fun Z Y ↦ (hhess Z Y).1) u
  let B : ℝ := C_cac * (4 * V₁ + (auxTheta lam μ 1)⁻¹ * C_ann * (M₀ + 5 / 2 * C_u))
  have hge1 : ∀ r ≥ 1, ∫ x in Metric.ball 0 r, sv x ≤ B := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let A_r : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * r) \ Metric.ball 0 r
    let K_r : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall 0 (5 * r / 2) \ Metric.ball 0 (r / 2)
    have hsup_le : sSup ((fun x ↦ ‖u x‖) '' K_r) ≤ (M₀ + 5 / 2 * C_u) * r := by
      refine csSup_le (Set.Nonempty.image _ (nonempty_enlargedAnnulus hr_pos)) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx_hi : ‖x‖ ≤ 5 * r / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
      calc
        ‖u x‖ ≤ M₀ + C_u * ‖x‖ := hu_bound x
        _ ≤ M₀ * r + C_u * (5 * r / 2) :=
            add_le_add (le_mul_of_one_le_right hM₀_nn hr)
              (mul_le_mul_of_nonneg_left hx_hi hC_u_nn)
        _ = (M₀ + 5 / 2 * C_u) * r := by ring
    let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ
    have hd_int : IntegrableOn d A_r volume := integrableOn_dyadicAnnulus_of_continuous
      ((((hF.continuous_gradient (by norm_num)).comp (contDiff_gradMat hu).continuous).sub
        continuous_const).inner (contDiff_gradMat hu).continuous) r
    have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) A_r volume :=
      integrableOn_dyadicAnnulus_of_continuous continuous_const r
    have hm_A : ∫ x in A_r, ‖gradMat u x‖ ≤
        (volume A_r).toReal + (auxTheta lam μ 1)⁻¹ * ∫ x in A_r, d x := by
      have hm := setIntegral_mono_on
        (integrableOn_dyadicAnnulus_of_continuous (contDiff_gradMat hu).continuous.norm r)
        (hc_int.add (Integrable.const_mul hd_int (auxTheta lam μ 1)⁻¹))
        (measurableSet_ball.diff measurableSet_ball) fun x _ ↦
        norm_le_add_inv_auxTheta_mul_inner_grad_sub hF hlam hμ (fun Z Y ↦ (hhess Z Y).1)
          zero_lt_one (gradMat u x)
      dsimp only [Pi.add_apply] at hm
      rwa [integral_add hc_int (hd_int.const_mul _), setIntegral_const, Measure.real, smul_eq_mul,
        mul_one, integral_const_mul] at hm
    have hvol_A := volume_dyadicAnnulus_toReal_le hr_pos.le
    calc
      ∫ x in Metric.ball 0 r, sv x
        ≤ C_cac * (r ^ 2)⁻¹ * ∫ x in A_r, ‖gradMat u x‖ := by
            simpa [rpow_neg_two_eq_inv_sq hr_pos.le] using hC_cac r hr_pos
      _ ≤ C_cac * (r ^ 2)⁻¹ * ((volume A_r).toReal + (auxTheta lam μ 1)⁻¹ * ∫ x in A_r, d x) :=
          mul_le_mul_of_nonneg_left hm_A (by positivity)
      _ ≤ C_cac * (r ^ 2)⁻¹ *
            (4 * V₁ * r ^ 2 +
              (auxTheta lam μ 1)⁻¹ * (C_ann * r * ((M₀ + 5 / 2 * C_u) * r))) := by
          gcongr
          exact (hC_ann r hr_pos).trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
      _ = B := by dsimp [B]; field_simp [hr_pos.ne']
  refine (integrable_and_integral_le_of_ball_integral_le (B := B) hsv_cont hsv_nn (by positivity)
    fun R _ ↦ ?_).1
  rcases le_or_gt 1 R with hge | hlt
  · exact hge1 R hge
  · exact (integral_mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hlt.le) le_rfl)
      (Eventually.of_forall hsv_nn) (integrableOn_ball_of_continuous hsv_cont 1)).trans
      (hge1 1 le_rfl)

/-- Quadratic ball-growth estimate for the `L¹` norm of `∇u`: under finite cocompact `limsup` of
`‖u x‖ / ‖x‖`, there exists `C_g > 0` such that `∫_{B_R(0)} ‖∇u(x)‖ ≤ C_g * (1 + R²)` for every
`R > 0`. -/
theorem exists_ball_gradMat_norm_integral_le {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hlow : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hlimsup : Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) < ⊤) :
    ∃ C_g > 0, ∀ R > 0,
      ∫ x in Metric.ball 0 R, ‖gradMat u x‖ ≤ C_g * (1 + R ^ 2) := by
  obtain ⟨M₀, hM₀_nn, C_u, hC_u_nn, hu_bound⟩ :=
    exists_affine_norm_bound_of_limsup_lt_top hu.continuous hlimsup
  obtain ⟨C_η, hC_η_pos, hC_η⟩ := exists_grad_bound_unitBallCutoff
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV₁_pos : 0 < V₁ := volume_unitBall_fin2_toReal_pos
  have hθ1_pos : 0 < auxTheta lam μ 1 := auxTheta_pos hlam hμ zero_lt_one
  let C_g : ℝ := V₁ + 16 * (auxTheta lam μ 1)⁻¹ * M * C_η * V₁ * (M₀ + 2 * C_u + 1)
  refine ⟨C_g, by positivity, fun R hR ↦ ?_⟩
  let A_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := rescaledBallCutoff R
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ
  have hd_nn : ∀ x, 0 ≤ d x := fun x ↦
    (mul_nonneg (auxTheta_nonneg hlam.le hμ (norm_nonneg _)) (norm_nonneg _)).trans
      (auxTheta_mul_norm_le_inner_grad_sub hF hlam hμ hlow (gradMat u x))
  have hd_cont : Continuous d :=
    (((hF.continuous_gradient (by norm_num)).comp (contDiff_gradMat hu).continuous).sub
      continuous_const).inner (contDiff_gradMat hu).continuous
  have hd_ball_le : ∫ x in Metric.ball 0 R, d x ≤ ∫ x, (η x) ^ 2 * d x :=
    setIntegral_ball_le_integral_rescaledBallCutoff_sq hR hd_cont hd_nn
  have hibp := integral_sq_mul_inner_grad_sub_le hF hgrad hu hsol
    (contDiff_rescaledBallCutoff R) (hasCompactSupport_rescaledBallCutoff hR)
    fun x ↦ ⟨rescaledBallCutoff_nonneg R x, rescaledBallCutoff_le_one R x⟩
  have hrhs_set : ∫ x, ‖∇ η x‖ * ‖u x‖ = ∫ x in A_R, ‖∇ η x‖ * ‖u x‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [gradient_rescaledBallCutoff_eq_zero_of_notMem hR hx, norm_zero, zero_mul]).symm
  have hm_A : ∫ x in A_R, ‖∇ η x‖ * ‖u x‖ ≤
      (volume A_R).toReal * (C_η * R⁻¹ * (M₀ + 2 * C_u * R)) := by
    have hm := setIntegral_mono_on
      (integrableOn_dyadicAnnulus_of_continuous
        (((contDiff_rescaledBallCutoff R).continuous_gradient (by norm_num)).norm.mul
          hu.continuous.norm) R)
      (integrableOn_dyadicAnnulus_of_continuous
        (continuous_const (y := C_η * R⁻¹ * (M₀ + 2 * C_u * R))) R)
      (measurableSet_ball.diff measurableSet_ball) fun (x : EuclideanSpace ℝ (Fin 2)) hx ↦ by
      have hx2 : ‖x‖ ≤ 2 * R := (by simpa [A_R, Metric.mem_ball, dist_zero_right] using hx.1 :
        ‖x‖ < 2 * R).le
      exact mul_le_mul (norm_gradient_rescaledBallCutoff_le hR hC_η x)
        ((hu_bound x).trans (by nlinarith)) (norm_nonneg _) (by positivity)
    rwa [setIntegral_const, Measure.real, smul_eq_mul] at hm
  have hd_le : ∫ x in Metric.ball 0 R, d x ≤
      16 * M * C_η * V₁ * (M₀ + 2 * C_u + 1) * (1 + R ^ 2) := by
    have hprod : 16 * M * C_η * V₁ * (M₀ * R + 2 * C_u * R ^ 2) ≤
        16 * M * C_η * V₁ * (M₀ + 2 * C_u + 1) * (1 + R ^ 2) :=
      (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (R - 1 / 2), sq_nonneg R] :
          M₀ * R + 2 * C_u * R ^ 2 ≤ (M₀ + 2 * C_u + 1) * (1 + R ^ 2))
        (by positivity)).trans_eq (by ring)
    calc
      ∫ x in Metric.ball 0 R, d x ≤ 4 * M * ∫ x in A_R, ‖∇ η x‖ * ‖u x‖ := by
          rw [hrhs_set] at hibp; exact hd_ball_le.trans hibp
      _ ≤ 4 * M * ((4 * V₁ * R ^ 2) * (C_η * R⁻¹ * (M₀ + 2 * C_u * R))) :=
          mul_le_mul_of_nonneg_left
            (hm_A.trans (mul_le_mul_of_nonneg_right (volume_dyadicAnnulus_toReal_le hR.le)
              (by positivity))) (by positivity)
      _ = 16 * M * C_η * V₁ * (M₀ * R + 2 * C_u * R ^ 2) := by field_simp [hR.ne']; ring
      _ ≤ 16 * M * C_η * V₁ * (M₀ + 2 * C_u + 1) * (1 + R ^ 2) := hprod
  let c1_fun : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  have hc_int_B : IntegrableOn c1_fun (Metric.ball 0 R) volume :=
    integrableOn_ball_of_continuous continuous_const R
  have hd_int_B : IntegrableOn d (Metric.ball 0 R) volume :=
    integrableOn_ball_of_continuous hd_cont R
  have hd_mul_int_B : IntegrableOn (fun x ↦ (auxTheta lam μ 1)⁻¹ * d x) (Metric.ball 0 R) volume :=
    hd_int_B.const_mul _
  have hm_B := setIntegral_mono_on
    (integrableOn_ball_of_continuous (contDiff_gradMat hu).continuous.norm R)
    (hc_int_B.add hd_mul_int_B) measurableSet_ball fun x _ ↦
    norm_le_add_inv_auxTheta_mul_inner_grad_sub hF hlam hμ hlow zero_lt_one (gradMat u x)
  dsimp only [Pi.add_apply, c1_fun] at hm_B
  rw [integral_add hc_int_B hd_mul_int_B, setIntegral_const, Measure.real, smul_eq_mul,
    mul_one, integral_const_mul, volume_ball_fin2_toReal hR.le] at hm_B
  have hV_le : R ^ 2 * V₁ ≤ V₁ * (1 + R ^ 2) := by nlinarith
  have hd_mul := mul_le_mul_of_nonneg_left hd_le (inv_pos.mpr hθ1_pos).le
  dsimp [C_g]
  linarith

/-- Identical vanishing of the global second-variation integral under finite cocompact `limsup` of
`‖u x‖ / ‖x‖`: `∫_{ℝ²} secondVariationDensity F u = 0`. -/
theorem integral_secondVariationDensity_eq_zero {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam Lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hhess : ∀ Z Y,
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hlimsup : Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) < ⊤) :
    ∫ x, secondVariationDensity F u x = 0 := by
  let sv : EuclideanSpace ℝ (Fin 2) → ℝ := secondVariationDensity F u
  have hsv_cont : Continuous sv := continuous_secondVariationDensity hF hu
  have hsv_nn : ∀ x, 0 ≤ sv x := secondVariationDensity_nonneg hlam.le (fun Z Y ↦ (hhess Z Y).1) u
  have hsv_int : Integrable sv volume :=
    integrable_secondVariationDensity hF hM hlam hLam hμ hgrad hhess hu hsol hlimsup
  obtain ⟨C_g, hC_g_pos, hC_g⟩ :=
    exists_ball_gradMat_norm_integral_le hF hM hlam hμ hgrad (fun Z Y ↦ (hhess Z Y).1)
      hu hsol hlimsup
  obtain ⟨C_η, hC_η_pos, hC_η⟩ := exists_grad_bound_unitBallCutoff
  have htail_tendsto :
      Tendsto (fun R : ℝ ↦ ∫ x in (Metric.ball 0 R)ᶜ, sv x) atTop (𝓝 0) := by
    let F_R : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun R ↦ ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ).indicator sv
    have hmeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (F_R R) volume :=
      Eventually.of_forall fun R ↦
        hsv_int.aestronglyMeasurable.indicator measurableSet_ball.compl
    have hdom : ∀ᶠ R : ℝ in atTop, ∀ᵐ x, ‖F_R R x‖ ≤ sv x := by
      refine Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ ?_
      simp only [F_R, Real.norm_eq_abs]
      by_cases hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ
      · rw [indicator_of_mem hx, abs_of_nonneg (hsv_nn x)]
      · rw [indicator_of_notMem hx, abs_zero]; exact hsv_nn x
    have hlim : ∀ᵐ x, Tendsto (fun R ↦ F_R R x) atTop (𝓝 0) := by
      refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_atTop ‖x‖] with R hR
      have hx : x ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ := by
        rw [notMem_compl_iff, Metric.mem_ball, dist_zero_right]; exact hR
      exact (indicator_of_notMem hx _).symm
    have ht := tendsto_integral_filter_of_dominated_convergence sv hmeas hdom hsv_int hlim
    simpa only [F_R, integral_indicator measurableSet_ball.compl, integral_zero] using ht
  refine le_antisymm ?_ (integral_nonneg hsv_nn)
  by_contra hpos
  push Not at hpos
  let ε : ℝ := (∫ x, sv x) / 2
  have hε : 0 < ε := half_pos hpos
  let K₂ : ℝ := 5 * Lam * C_η ^ 2 * C_g
  have hK₂_pos : 0 < K₂ := by positivity
  let δ : ℝ := (ε / 2) ^ 2 / K₂
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (htail_tendsto.eventually
      (Iio_mem_nhds (div_pos (sq_pos_of_pos (half_pos hε)) hK₂_pos : 0 < δ)))
  let R₁ : ℝ := max R₀ 1
  have hge_R₁ : ∀ r ≥ R₁, ∫ x in Metric.ball 0 r, sv x ≤ ε := fun r hr ↦ by
    have hr_ge1 : 1 ≤ r := (le_max_right R₀ 1).trans hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    let A_r : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * r) \ Metric.ball 0 r
    have hkey := (secondVariation_cutoff_key_estimate hF hlam hLam hhess hu hsol hC_η_pos hC_η
      hr_pos).1
    have hsub_compl : A_r ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ := fun _ hx ↦ hx.2
    have hA_sv_le : ∫ x in A_r, sv x ≤ δ :=
      (integral_mono_measure (Measure.restrict_mono hsub_compl le_rfl)
        (Eventually.of_forall hsv_nn) hsv_int.integrableOn).trans
        (hR₀ r ((le_max_left R₀ 1).trans hr)).le
    have hA_grad_le : Lam * C_η ^ 2 * r ^ (-2 : ℝ) * ∫ x in A_r, ‖gradMat u x‖ ≤ K₂ := by
      have hm : ∫ x in A_r, ‖gradMat u x‖ ≤ ∫ x in Metric.ball 0 (2 * r), ‖gradMat u x‖ :=
        integral_mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrableOn_ball_of_continuous (contDiff_gradMat hu).continuous.norm (2 * r))
      have hr_sq_ge1 : 1 ≤ r ^ 2 := by nlinarith
      have h5 : C_g * (1 + (2 * r) ^ 2) ≤ 5 * C_g * r ^ 2 := by nlinarith
      rw [rpow_neg_two_eq_inv_sq hr_pos.le]
      calc
        Lam * C_η ^ 2 * (r ^ 2)⁻¹ * ∫ x in A_r, ‖gradMat u x‖
          ≤ Lam * C_η ^ 2 * (r ^ 2)⁻¹ * (5 * C_g * r ^ 2) :=
              mul_le_mul_of_nonneg_left (hm.trans ((hC_g (2 * r) (by positivity)).trans h5))
                (by positivity)
        _ = K₂ := by dsimp [K₂]; field_simp [hr_pos.ne']
    have hprod_le : 2 * Real.sqrt (∫ x in A_r, sv x) *
        Real.sqrt (Lam * C_η ^ 2 * r ^ (-2 : ℝ) * ∫ x in A_r, ‖gradMat u x‖) ≤ ε := by
      have hm := mul_le_mul (Real.sqrt_le_sqrt hA_sv_le) (Real.sqrt_le_sqrt hA_grad_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hcalc : 2 * (Real.sqrt δ * Real.sqrt K₂) = ε := by
        dsimp [δ]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (half_pos hε).le,
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hK₂_pos).ne']
        ring
      linarith
    exact (setIntegral_ball_le_integral_rescaledBallCutoff_sq hr_pos hsv_cont hsv_nn).trans
      (hkey.trans hprod_le)
  have hall : ∀ R > 0, ∫ x in Metric.ball 0 R, sv x ≤ ε := fun R _ ↦ by
    rcases le_or_gt R₁ R with hge | hlt
    · exact hge_R₁ R hge
    · exact (integral_mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hlt.le) le_rfl)
        (Eventually.of_forall hsv_nn) (integrableOn_ball_of_continuous hsv_cont R₁)).trans
        (hge_R₁ R₁ le_rfl)
  have hle_eps := (integrable_and_integral_le_of_ball_integral_le hsv_cont hsv_nn hε.le hall).2
  dsimp [ε] at hle_eps
  linarith

/-- Liouville theorem under at-most-linear growth at infinity: if `u ∈ C²(ℝ², ℝ^N)` solves the
`μ`-elliptic system `div [∇F(∇u)] = 0` with `1 < μ`, bounded gradient, and two-sided Hessian
bounds, and `limsup (‖u x‖ / ‖x‖) < ⊤` along the cocompact filter, then `u` is affine. -/
theorem liouville_affine_of_limsup_div_norm_lt_top {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam Lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hhess : ∀ Z Y,
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hlimsup : Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) < ⊤) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N), ∀ x, u x = f x := by
  have hsv_int := integrable_secondVariationDensity hF hM hlam hLam hμ hgrad hhess hu hsol hlimsup
  have hsv_zero :=
    integral_secondVariationDensity_eq_zero hF hM hlam hLam hμ hgrad hhess hu hsol hlimsup
  have hsv_nn : ∀ x, 0 ≤ secondVariationDensity F u x :=
    secondVariationDensity_nonneg hlam.le (fun Z Y ↦ (hhess Z Y).1) u
  have hsv_eq0 : ∀ x, secondVariationDensity F u x = 0 :=
    congrFun (((continuous_secondVariationDensity hF hu).ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hsv_nn hsv_int).mp hsv_zero))
  have hhess0 : ∀ x, hessianMatSq u x = 0 := fun x ↦ by
    have hlo := weighted_hessianMatSq_le_secondVariationDensity (fun Z Y ↦ (hhess Z Y).1) u x
    rw [hsv_eq0 x] at hlo
    have hpos : 0 < lam * (1 + ‖gradMat u x‖) ^ (-μ) :=
      mul_pos hlam (Real.rpow_pos_of_pos (by positivity) _)
    exact le_antisymm (nonpos_of_mul_nonpos_right hlo hpos) (hessianMatSq_nonneg u x)
  exact (hessianMatSq_eq_zero_iff_exists_affineMap hu).mp hhess0

private lemma opNorm_fderiv_le_norm_gradMat {N : ℕ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ u x‖ ≤ ‖gradMat u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have hw_eq : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) +
      w 1 • EuclideanSpace.single 1 (1 : ℝ) :=
    PiLp.ext fun β ↦ by fin_cases β <;> simp
  let d0 : EuclideanSpace ℝ (Fin N) := fderiv ℝ u x (EuclideanSpace.single 0 1)
  let d1 : EuclideanSpace ℝ (Fin N) := fderiv ℝ u x (EuclideanSpace.single 1 1)
  have hfw : fderiv ℝ u x w = w 0 • d0 + w 1 • d1 := by
    conv_lhs => rw [hw_eq]
    rw [map_add, map_smul, map_smul]
  rw [hfw]
  have htri : ‖w 0 • d0 + w 1 • d1‖ ≤ |w 0| * ‖d0‖ + |w 1| * ‖d1‖ :=
    (norm_add_le _ _).trans (by simp [norm_smul])
  have hw_sq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hg_sq : ‖gradMat u x‖ ^ 2 = ‖d0‖ ^ 2 + ‖d1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; rfl
  have hcs : (|w 0| * ‖d0‖ + |w 1| * ‖d1‖) ^ 2 ≤ (‖gradMat u x‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, hw_sq, hg_sq]
    nlinarith [sq_abs (w 0), sq_abs (w 1), sq_nonneg (|w 0| * ‖d1‖ - |w 1| * ‖d0‖)]
  have hsq := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (by positivity),
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsq
  exact htri.trans hsq

/-- Equivalence between finiteness of `(⨆ x, ENNReal.ofReal ‖gradMat u x‖)` and boundedness above
of `Set.range (fun x ↦ ‖gradMat u x‖)`. -/
theorem iSup_ofReal_gradMat_lt_top_iff_bddAbove {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} :
    (⨆ x, ENNReal.ofReal ‖gradMat u x‖) < ⊤ ↔
      BddAbove (Set.range fun x ↦ ‖gradMat u x‖) := by
  constructor
  · intro hlt
    refine ⟨(⨆ x, ENNReal.ofReal ‖gradMat u x‖).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hm := ENNReal.toReal_mono hlt.ne (le_iSup (fun y ↦ ENNReal.ofReal ‖gradMat u y‖) x)
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hm
  · rintro ⟨C, hC⟩
    exact (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal
      ((hC (mem_range_self x)).trans (le_max_left C 0))).trans_lt ENNReal.ofReal_lt_top

/-- Bounded gradient implies at-most-linear growth at infinity: if `u : ℝ² → ℝ^N` is `C¹` with
`(⨆ x, ENNReal.ofReal ‖gradMat u x‖) < ⊤`, then `limsup (‖u x‖ / ‖x‖) < ⊤` along the cocompact
filter. -/
theorem limsup_div_norm_lt_top_of_iSup_gradMat_lt_top {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 1 u)
    (hgrad_bdd : (⨆ x, ENNReal.ofReal ‖gradMat u x‖) < ⊤) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (‖u x‖ / ‖x‖))
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  obtain ⟨C, hC⟩ := iSup_ofReal_gradMat_lt_top_iff_bddAbove.mp hgrad_bdd
  let C' : ℝ := max C 0
  have hfd_le : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ‖fderiv ℝ u x‖ ≤ C' := fun x _ ↦
    (opNorm_fderiv_le_norm_gradMat u x).trans ((hC (mem_range_self x)).trans (le_max_left C 0))
  rw [limsup_ofReal_div_norm_lt_top_iff]
  refine ⟨‖u 0‖ + C', 1, fun x hx ↦ ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hu.differentiable one_ne_zero z) hfd_le (mem_univ 0) (mem_univ x)
  rw [sub_zero] at hmvt
  have hu_le : ‖u x‖ ≤ ‖u 0‖ + C' * ‖x‖ := by
    linarith [show ‖u x‖ ≤ ‖u x - u 0‖ + ‖u 0‖ by
      simpa [sub_add_cancel] using norm_add_le (u x - u 0) (u 0)]
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hx)]
  calc
    ‖u x‖ ≤ ‖u 0‖ * ‖x‖ + C' * ‖x‖ :=
        hu_le.trans (add_le_add_left (le_mul_of_one_le_right (norm_nonneg _) hx) _)
    _ = (‖u 0‖ + C') * ‖x‖ := by ring

/-- Liouville theorem under globally bounded gradient (extended-real supremum form): every entire
`C²` solution `u : ℝ² → ℝ^N` of a two-dimensional `μ`-elliptic system of linear growth (`1 < μ`)
with `(⨆ x, ENNReal.ofReal ‖gradMat u x‖) < ⊤` is affine. -/
theorem liouville_affine_of_iSup_gradMat_lt_top {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam Lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hhess : ∀ Z Y,
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hgrad_bdd : (⨆ x, ENNReal.ofReal ‖gradMat u x‖) < ⊤) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N), ∀ x, u x = f x :=
  liouville_affine_of_limsup_div_norm_lt_top hF hM hlam hLam hμ hgrad hhess hu hsol
    (limsup_div_norm_lt_top_of_iSup_gradMat_lt_top (hu.of_le (by norm_num)) hgrad_bdd)

/-- Liouville theorem under globally bounded gradient (`BddAbove` form): every entire `C²` solution
`u : ℝ² → ℝ^N` of a two-dimensional `μ`-elliptic system of linear growth (`1 < μ`) with bounded
gradient norm range is affine. -/
theorem liouville_affine_of_bddAbove_gradMat {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F)
    {M lam Lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hhess : ∀ Z Y,
      lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    (hgrad_bdd : BddAbove (Set.range fun x ↦ ‖gradMat u x‖)) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N), ∀ x, u x = f x :=
  liouville_affine_of_iSup_gradMat_lt_top hF hM hlam hLam hμ hgrad hhess hu hsol
    (iSup_ofReal_gradMat_lt_top_iff_bddAbove.mpr hgrad_bdd)

/-! ### 2. Vector-Valued (`N = 2`) Intended-Domain Witness & Hypothesis Sharpness -/

/-- Joint non-vacuity witness for the vector-valued (`N = 2`) Liouville theorem: the minimal-surface
density `F = minimalSurfaceDensity (N := 2)` satisfies all hypotheses of
`liouville_affine_of_bddAbove_gradMat` with `M = 1`, `lam = 1`, `Lam = √2`, `μ = 3`, and the
non-constant identity map `u(x) = x` on `ℝ²` is a genuine unbounded `C²` solution with bounded
gradient (`‖∇u(x)‖ = √2 > 0`). -/
theorem exists_vector_minimalSurface_liouville_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 F ∧
      (∀ Z, ‖∇ F Z‖ ≤ 1) ∧
      (∀ Z Y,
        1 * (1 + ‖Z‖) ^ (-(3 : ℝ)) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
          fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Real.sqrt 2 * (1 + ‖Z‖) ^ (-(1 : ℝ)) * ‖Y‖ ^ 2) ∧
      ContDiff ℝ 2 u ∧
      IsEulerSystemSolution F u ∧
      BddAbove (Set.range fun x ↦ ‖gradMat u x‖) ∧
      ¬ BddAbove (Set.range fun x ↦ ‖u x‖) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ := minimalSurfaceDensity (N := 2)
  let f : E →ᵃ[ℝ] E := AffineMap.id ℝ E
  let u : E → E := fun x ↦ f x
  have hu : ContDiff ℝ 2 u := (ContinuousLinearMap.id ℝ E).contDiff
  have hsol : IsEulerSystemSolution F u := isEulerSystemSolution_affineMap F f
  have hgrad_const : ∀ x : E, ‖gradMat u x‖ = ‖gradMat (fun y ↦ f y) 0‖ := fun x ↦ by
    change ‖gradMat f x‖ = ‖gradMat f 0‖
    rw [gradMat_affineMap f x 0]
  have hgrad_bdd : BddAbove (Set.range fun x ↦ ‖gradMat u x‖) := by
    refine ⟨‖gradMat (fun y ↦ f y) 0‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hgrad_const x).le
  have hunbdd : ¬ BddAbove (Set.range fun x ↦ ‖u x‖) := by
    rintro ⟨B, hB⟩
    let x₀ : E := (max B 0 + 1) • EuclideanSpace.single 0 (1 : ℝ)
    have hx₀ : ‖u x₀‖ = max B 0 + 1 := by
      change ‖x₀‖ = max B 0 + 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        EuclideanSpace.orthonormal_single.norm_eq_one 0, mul_one]
    linarith [hB (mem_range_self x₀), le_max_left B 0]
  exact ⟨F, u, contDiff_minimalSurfaceDensity, norm_gradient_minimalSurfaceDensity_le,
    fun Z Y ↦ by simpa only [one_mul] using hessian_bounds_minimalSurfaceDensity Z Y,
    hu, hsol, hgrad_bdd, hunbdd⟩

/-- Hypothesis-sharpness counterexample showing that the linear-growth hypotheses on `F`
(`‖∇F(Z)‖ ≤ M` and `D²F(Z)(Y, Y) ≤ Lam * (1 + ‖Z‖)⁻¹ * ‖Y‖²`) cannot be omitted from Theorem 1.1:
for the quadratic Dirichlet integrand `F(Z) = ‖Z‖² / 2` on `ℝ^{2 × 2}`, the holomorphic map
`u(x₀, x₁) = (x₀² - x₁², 2 x₀ x₁)` is a `C²` entire solution of `IsEulerSystemSolution F u`
(`Δu = 0`) that is not affine. -/
theorem exists_quadratic_harmonic_non_affine_system_solution :
    ∃ (F : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 F ∧
      ContDiff ℝ 2 u ∧
      IsEulerSystemSolution F u ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x, u x = f x := by
  let E := EuclideanSpace ℝ (Fin 2)
  let M2 := EuclideanSpace ℝ (Fin 2 × Fin 2)
  let F : M2 → ℝ := fun Z ↦ ‖Z‖ ^ 2 * (2 : ℝ)⁻¹
  let u : E → E := fun x ↦
    ((x 0) ^ 2 - (x 1) ^ 2) • EuclideanSpace.single 0 (1 : ℝ) +
      (2 * x 0 * x 1) • EuclideanSpace.single 1 (1 : ℝ)
  have hF_c2 : ContDiff ℝ 2 F := by
    have hF_eq : F = fun Z : M2 ↦ ⟪Z, Z⟫_ℝ * (2 : ℝ)⁻¹ := by
      ext Z; rw [real_inner_self_eq_norm_sq]
    have hinner : ContDiff ℝ 2 (fun Z : M2 ↦ ⟪Z, Z⟫_ℝ) := contDiff_id.inner ℝ contDiff_id
    rw [hF_eq]
    exact hinner.mul contDiff_const
  have hp0 : ContDiff ℝ 2 (fun x : E ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 2 (fun x : E ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).contDiff
  have hu_c2 : ContDiff ℝ 2 u :=
    (((hp0.pow 2).sub (hp1.pow 2)).smul contDiff_const).add
      ((((contDiff_const.mul hp0).mul hp1)).smul contDiff_const)
  have hgradF : ∀ Z : M2, ∇ F Z = Z := fun Z ↦ by
    have hfd : HasFDerivAt F (innerSL ℝ Z) Z := by
      have hns := (hasStrictFDerivAt_norm_sq Z).hasFDerivAt.mul_const (2 : ℝ)⁻¹
      refine hns.congr_fderiv ?_
      ext W
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    refine ext_inner_right ℝ fun W ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, innerSL_apply_apply]
  have hfd_u : ∀ x : E, fderiv ℝ u x =
      ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) -
        (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single 0 (1 : ℝ)) +
      ((2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) +
        (2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single 1 (1 : ℝ)) := fun x ↦ by
    have h0 : HasFDerivAt (fun y : E ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).hasFDerivAt
    have h1 : HasFDerivAt (fun y : E ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).hasFDerivAt
    have hc0 : HasFDerivAt (fun y : E ↦ (y 0) ^ 2 - (y 1) ^ 2)
        ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) -
          (2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ)) x := by
      simpa [mul_comm (x 0) 2, mul_comm (x 1) 2] using (h0.pow 2).fun_sub (h1.pow 2)
    have hc1 : HasFDerivAt (fun y : E ↦ 2 * y 0 * y 1)
        ((2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) +
          (2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ)) x := by
      refine (((h0.const_mul 2).mul h1)).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hp0v : (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) v = v 0 := rfl
      have hp1v : (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) v = v 1 := rfl
      rw [hp0v, hp1v]; ring
    exact ((hc0.smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
      (hc1.smul_const (EuclideanSpace.single 1 (1 : ℝ)))).fderiv
  have hsol : IsEulerSystemSolution F u := by
    intro x
    refine PiLp.ext fun i ↦ ?_
    change ∑ α : Fin 2, fderiv ℝ (fun y : E ↦ ∇ F (gradMat u y) (α, i)) x
        (EuclideanSpace.single α 1) = 0
    rw [Fin.sum_univ_two]
    have hcomp0 : (fun y : E ↦ ∇ F (gradMat u y) (0, i)) = fun y : E ↦ gradMat u y (0, i) := by
      ext y; rw [hgradF]
    have hcomp1 : (fun y : E ↦ ∇ F (gradMat u y) (1, i)) = fun y : E ↦ gradMat u y (1, i) := by
      ext y; rw [hgradF]
    rw [hcomp0, hcomp1]
    have hg0 : (fun y : E ↦ gradMat u y (0, i)) = fun y : E ↦
        (2 * y 0) * (EuclideanSpace.single 0 (1 : ℝ) i) +
          (2 * y 1) * (EuclideanSpace.single 1 (1 : ℝ) i) := by
      ext y; rw [gradMat_apply, hfd_u y]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply, smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      have hp00 : (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) (EuclideanSpace.single 0 1) = 1 := by
        change (EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)) 0 = 1; simp
      have hp10 : (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) (EuclideanSpace.single 0 1) = 0 := by
        change (EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)) 1 = 0; simp
      rw [hp00, hp10]; ring
    have hg1 : (fun y : E ↦ gradMat u y (1, i)) = fun y : E ↦
        (-2 * y 1) * (EuclideanSpace.single 0 (1 : ℝ) i) +
          (2 * y 0) * (EuclideanSpace.single 1 (1 : ℝ) i) := by
      ext y; rw [gradMat_apply, hfd_u y]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply, smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      have hp01 : (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) (EuclideanSpace.single 1 1) = 0 := by
        change (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ)) 0 = 0; simp
      have hp11 : (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) (EuclideanSpace.single 1 1) = 1 := by
        change (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ)) 1 = 1; simp
      rw [hp01, hp11]; ring
    rw [hg0, hg1]
    have hd0 :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul 2).mul_const
        (EuclideanSpace.single 0 (1 : ℝ) i)).fun_add
      ((((EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul 2).mul_const
        (EuclideanSpace.single 1 (1 : ℝ) i))
    have hd1 :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).hasFDerivAt
        (x := x)).const_mul (-2)).mul_const (EuclideanSpace.single 0 (1 : ℝ) i)).fun_add
      ((((EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul 2).mul_const
        (EuclideanSpace.single 1 (1 : ℝ) i))
    change fderiv ℝ (fun y : E ↦
          2 * EuclideanSpace.proj (𝕜 := ℝ) 0 y * EuclideanSpace.single 0 (1 : ℝ) i +
            2 * EuclideanSpace.proj (𝕜 := ℝ) 1 y * EuclideanSpace.single 1 (1 : ℝ) i) x
          (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y : E ↦
          (-2) * EuclideanSpace.proj (𝕜 := ℝ) 1 y * EuclideanSpace.single 0 (1 : ℝ) i +
            2 * EuclideanSpace.proj (𝕜 := ℝ) 0 y * EuclideanSpace.single 1 (1 : ℝ) i) x
          (EuclideanSpace.single 1 1) = 0
    rw [hd0.fderiv, hd1.fderiv]
    simp only [Fin.isValue, add_apply, smul_apply, smul_eq_mul, neg_smul, neg_apply]
    have hp00 : (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) (EuclideanSpace.single 0 1) = 1 := by
      change (EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)) 0 = 1; simp
    have hp10 : (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) (EuclideanSpace.single 0 1) = 0 := by
      change (EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)) 1 = 0; simp
    have hp01 : (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) (EuclideanSpace.single 1 1) = 0 := by
      change (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ)) 0 = 0; simp
    have hp11 : (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) (EuclideanSpace.single 1 1) = 1 := by
      change (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ)) 1 = 1; simp
    rw [hp00, hp10, hp01, hp11]; ring
  have hnot_affine : ¬ ∃ f : E →ᵃ[ℝ] E, ∀ x, u x = f x := by
    rintro ⟨f, hf⟩
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    have h0 := congr_arg (fun v : E ↦ v 0) (hf 0)
    have h1 := congr_arg (fun v : E ↦ v 0) (hf e₀)
    have h2 := congr_arg (fun v : E ↦ v 0) (hf ((2 : ℝ) • e₀))
    have hf2 : (f ((2 : ℝ) • e₀)) 0 = 2 * ((f e₀) 0 - (f 0) 0) + (f 0) 0 := by
      have hlin := congr_fun f.decomp ((2 : ℝ) • e₀)
      have hlin1 := congr_fun f.decomp e₀
      simp only [Pi.add_apply, LinearMap.map_smul] at hlin hlin1
      have hl2 := congr_arg (fun v : E ↦ v 0) hlin
      have hl1 := congr_arg (fun v : E ↦ v 0) hlin1
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hl2
      rw [PiLp.add_apply] at hl1
      linarith
    have hu0 : (u 0) 0 = 0 := by
      dsimp [u]; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; simp
    have hu1 : (u e₀) 0 = 1 := by
      dsimp [u, e₀]; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; simp
    have hu2 : (u ((2 : ℝ) • e₀)) 0 = 4 := by
      dsimp [u, e₀]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp; norm_num
    linarith
  exact ⟨F, u, hF_c2, hu_c2, hsol, hnot_affine⟩

end Papers.arxiv_2101_00623
