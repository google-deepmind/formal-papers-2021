module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Galvis, Freddy Hernández-Romero,
   Francisco Gómez, "A note on averaging prediction accuracy, Green's functions and other
   kernels", arXiv:2111.08146 (v2), https://arxiv.org/abs/2111.08146. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08146.IntegralAverageTransform
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Two-Dimensional Half-Space Poisson Problem (Remark 4)

This module formalizes Remark 4 (`main.tex:713-732`) for dimension $n = 2$:
for $f \in C^2_c(\mathbb{R}^2)$ with $\mathrm{supp}(f) \subseteq \mathbb{R}^2_+$, the odd
reflection extension $Ef$ has zero total integral, so its ball integral average transform
stabilizes for $R > R_0 + \|\mathbf{x}\|$, the truncation constant $C_2(R)$ cancels,
`halfSpaceExtIAT f` and `halfSpaceCutBallIAT f` represent the method-of-images Green integral, and
$-\Delta u = f$ in $\mathbb{R}^2_+$.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology

namespace Papers.arxiv_2111_08146

/-- For `Integrable f` supported in $\mathbb{R}^n_+$, the total integral of `oddHalfSpaceExt f`
is $0$. -/
theorem integral_oddHalfSpaceExt_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f)
    (hsupp : Function.support f ⊆ halfSpacePos n) :
    ∫ y, oddHalfSpaceExt f y = 0 := by
  have heq : oddHalfSpaceExt f = fun y ↦ f y - f (reflectLast n y) :=
    funext (oddHalfSpaceExt_eq_sub_comp_reflectLast hn hsupp)
  have hf_ref : Integrable fun y ↦ f (reflectLast n y) :=
    ((measurePreserving_reflectLast n).integrable_comp_emb
      (measurableEmbedding_reflectLast n)).mpr hf
  have hcomp : ∫ y, f (reflectLast n y) = ∫ y, f y :=
    (measurePreserving_reflectLast n).integral_comp (measurableEmbedding_reflectLast n) f
  rw [heq, integral_sub hf hf_ref, hcomp, sub_self]

/-- If $\mathrm{supp}(f) \subseteq B_{R_0}(\mathbf{0})$ and $\mathrm{supp}(f) \subseteq
\mathbb{R}^n_+$, then $\mathrm{supp}(Ef) \subseteq B_{R_0}(\mathbf{0})$. -/
theorem support_oddHalfSpaceExt_subset_ball {n : ℕ} (hn : 1 ≤ n) {R₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : Function.support f ⊆ halfSpacePos n)
    (hball : Function.support f ⊆ Metric.ball 0 R₀) :
    Function.support (oddHalfSpaceExt f) ⊆ Metric.ball 0 R₀ := fun y hy ↦ by
  rw [Function.mem_support, oddHalfSpaceExt_eq_sub_comp_reflectLast hn hsupp] at hy
  by_cases hfy : f y = 0
  · have href : f (reflectLast n y) ≠ 0 := fun h ↦ hy (by simp [hfy, h])
    have hb := hball (Function.mem_support.mpr href)
    rw [Metric.mem_ball, dist_zero_right] at hb ⊢
    rwa [← coe_reflectLastEquiv, (reflectLastEquiv n).norm_map] at hb
  · exact hball (Function.mem_support.mpr hfy)

/-- When $\int f = 0$ and $\mathrm{supp}(f) \subseteq B_R(\mathbf{x})$, the untruncated ball
IAT coincides with the truncated ball IAT: `poissonBallIAT f x = truncatedPoissonBallIAT R f x`. -/
theorem poissonBallIAT_eq_truncatedPoissonBallIAT_of_integral_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf0 : ∫ y, f y = 0)
    {x : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hsupp : Function.support f ⊆ Metric.ball x R) :
    poissonBallIAT f x = truncatedPoissonBallIAT R f x := by
  rw [poissonBallIAT_def, truncatedPoissonBallIAT_def,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hsR : s < R
  · by_cases hs0 : 0 < s
    · simp [hs0, hsR]
    · simp [hs0]
  · have hsub : Function.support f ⊆ Metric.ball x s :=
      hsupp.trans (Metric.ball_subset_ball (le_of_not_gt hsR))
    have hint : ∫ y in Metric.ball x s, f y = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy ↦ Function.notMem_support.mp fun h ↦ hy (hsub h)), hf0]
    by_cases hs0 : 0 < s <;> simp [hs0, hsR, setAverage_eq, hint]

private lemma integrable_mul_laplaceFundamentalSol_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ f y * laplaceFundamentalSol 2 y x) := by
  let e := Complex.orthonormalBasisOneI.repr
  have hc_g : HasCompactSupport (f ∘ e) := hc.comp_homeomorph e.toHomeomorph
  have hconv := hc_g.convolutionExists_right (L := ContinuousLinearMap.mul ℝ ℝ)
    TauCeti.locallyIntegrable_planarNewtonianKernel (hf.comp e.continuous) (e.symm x)
  have hmp_sub := Measure.measurePreserving_sub_left (volume : Measure ℂ) (e.symm x)
  have hconv_swap :
      Integrable (fun w ↦ TauCeti.planarNewtonianKernel (e.symm x - w) * f (e w)) := by
    have h_emb := (Homeomorph.subLeft (e.symm x)).measurableEmbedding
    refine (hmp_sub.integrable_comp_emb h_emb).mp ?_
    refine hconv.congr (ae_of_all _ fun w ↦ ?_)
    change TauCeti.planarNewtonianKernel w * (f ∘ e) (e.symm x - w) =
      TauCeti.planarNewtonianKernel (e.symm x - (e.symm x - w)) * f (e (e.symm x - w))
    simp
  have hmp := Complex.orthonormalBasisOneI.measurePreserving_repr
  refine (hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mp ?_
  refine hconv_swap.congr (ae_of_all _ fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [laplaceFundamentalSol_def]; simp only [↓reduceIte]
  rw [TauCeti.planarNewtonianKernel_def,
    show ‖x - e w‖ = ‖e.symm x - w‖ by
      rw [← e.norm_map (e.symm x - w), map_sub, e.apply_symm_apply]]
  ring

/-- Remark 4 ($n = 2$): for $f \in C_c(\mathbb{R}^2)$ supported in $\mathbb{R}^2_+ \cap
B_{R_0}(\mathbf{0})$ and $R > R_0 + \|\mathbf{x}\|$, `halfSpaceExtIAT f x` equals the difference
of truncated ball IATs, the difference of truncated kernel integrals, and the method-of-images
fundamental-solution integral. -/
theorem halfSpaceExtIAT_two_eq_integral_sub {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {R₀ R : ℝ} (hf : Continuous f)
    (hsupp : Function.support f ⊆ halfSpacePos 2)
    (hball : Function.support f ⊆ Metric.ball 0 R₀) (hR₀ : 0 < R₀) (hR : R₀ + ‖x‖ < R) :
    halfSpaceExtIAT f x =
        truncatedPoissonBallIAT R f x - truncatedPoissonBallIAT R f (reflectLast 2 x) ∧
      halfSpaceExtIAT f x =
        ∫ y, f y * (laplaceFundamentalSol 2 y x - laplaceFundamentalSol 2 y (reflectLast 2 x)) ∧
      halfSpaceExtIAT f x =
        ∫ y, f y *
          (truncatedLaplaceKernel 2 R y x - truncatedLaplaceKernel 2 R y (reflectLast 2 x)) := by
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
      (hball.trans ball_subset_closedBall)
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hsupp_x : Function.support f ⊆ Metric.ball x R := fun y hy ↦ by
    have hy0 : ‖y‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hball hy
    rw [Metric.mem_ball, dist_eq_norm]; exact (norm_sub_le y x).trans_lt (by linarith)
  have hsupp_rx : Function.support f ⊆ Metric.ball (reflectLast 2 x) R := fun y hy ↦ by
    have hy0 : ‖y‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hball hy
    have hnr : ‖reflectLast 2 x‖ = ‖x‖ := by
      rw [← coe_reflectLastEquiv]; exact (reflectLastEquiv 2).norm_map x
    rw [Metric.mem_ball, dist_eq_norm]; exact (norm_sub_le y _).trans_lt (by linarith)
  have hsupp_ext : Function.support (oddHalfSpaceExt f) ⊆ Metric.ball x R :=
    (support_oddHalfSpaceExt_subset_ball (by decide) hsupp hball).trans fun y hy ↦ by
      have hy0 : ‖y‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      rw [Metric.mem_ball, dist_eq_norm]; exact (norm_sub_le y x).trans_lt (by linarith)
  have hRpos : 0 < R := by linarith [norm_nonneg x]
  have h_eq : halfSpaceExtIAT f x = truncatedPoissonBallIAT R (oddHalfSpaceExt f) x := by
    rw [halfSpaceExtIAT_def]
    exact poissonBallIAT_eq_truncatedPoissonBallIAT_of_integral_eq_zero
      (integral_oddHalfSpaceExt_eq_zero (by decide) hfi hsupp) hsupp_ext
  have h_trunc : truncatedPoissonBallIAT R (oddHalfSpaceExt f) x =
      truncatedPoissonBallIAT R f x - truncatedPoissonBallIAT R f (reflectLast 2 x) := by
    rw [truncatedPoissonBallIAT_def, truncatedPoissonBallIAT_def, truncatedPoissonBallIAT_def]
    have h1 := integrableOn_Ioo_ball_average (by decide : 2 ≤ 2) (R := R) hf hc x
    have h2 := integrableOn_Ioo_ball_average (by decide : 2 ≤ 2) (R := R) hf hc (reflectLast 2 x)
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [setAverage_oddHalfSpaceExt_eq (by decide) hfi hsupp x s]; ring
  have h_diff_trunc := h_eq.trans h_trunc
  have h_G :
      truncatedPoissonBallIAT R f x - truncatedPoissonBallIAT R f (reflectLast 2 x) =
        (∫ y, f y * laplaceFundamentalSol 2 y x) -
          ∫ y, f y * laplaceFundamentalSol 2 y (reflectLast 2 x) := by
    rw [truncatedPoissonBallIAT_eq_add le_rfl hRpos hf hsupp_x,
      truncatedPoissonBallIAT_eq_add le_rfl hRpos hf hsupp_rx]
    ring
  have h_int_G :
      (∫ y, f y * laplaceFundamentalSol 2 y x) -
          ∫ y, f y * laplaceFundamentalSol 2 y (reflectLast 2 x) =
        ∫ y, f y * (laplaceFundamentalSol 2 y x - laplaceFundamentalSol 2 y (reflectLast 2 x)) := by
    rw [← integral_sub (integrable_mul_laplaceFundamentalSol_two hf hc x)
      (integrable_mul_laplaceFundamentalSol_two hf hc (reflectLast 2 x))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have h_int_K :
      ∫ y, f y * (laplaceFundamentalSol 2 y x - laplaceFundamentalSol 2 y (reflectLast 2 x)) =
        ∫ y, f y *
          (truncatedLaplaceKernel 2 R y x - truncatedLaplaceKernel 2 R y (reflectLast 2 x)) := by
    refine integral_congr_ae ?_
    filter_upwards [(volume.ae_ne x).and (volume.ae_ne (reflectLast 2 x))] with y ⟨hy1, hy2⟩
    by_cases hfy : f y = 0
    · simp [hfy]
    · have hy_mem := Function.mem_support.mpr hfy
      have hRx : ‖x - y‖ < R := by
        rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hsupp_x hy_mem
      have hRrx : ‖reflectLast 2 x - y‖ < R := by
        rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hsupp_rx hy_mem
      rw [laplaceFundamentalSol_sub_reflectLast_eq_truncatedLaplaceKernel_sub le_rfl
        (Ne.symm hy1) (Ne.symm hy2) hRx hRrx]
  exact ⟨h_diff_trunc, h_diff_trunc.trans (h_G.trans h_int_G),
    h_diff_trunc.trans (h_G.trans (h_int_G.trans h_int_K))⟩

/-- Remark 4 ($n = 2$) PDE via odd extension: for $f \in C^2_c(\mathbb{R}^2)$ with
$\mathrm{supp}(f) \subseteq \mathbb{R}^2_+$, $u = \mathrm{halfSpaceExtIAT}(f)$ satisfies
$-\Delta u = f$ in $\mathbb{R}^2_+$. -/
theorem laplacian_halfSpaceExtIAT_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hsupp : Function.support f ⊆ halfSpacePos 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfSpacePos 2) :
    -Δ (halfSpaceExtIAT f) x = f x := by
  obtain ⟨R₀, hR₀_ball⟩ := hc.isCompact.isBounded.subset_ball 0
  let R₀' := max R₀ 1
  have hR₀' : 0 < R₀' := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hball : Function.support f ⊆ Metric.ball 0 R₀' :=
    (subset_tsupport f).trans (hR₀_ball.trans (Metric.ball_subset_ball (le_max_left R₀ 1)))
  have hsupp_ext := support_oddHalfSpaceExt_subset_ball (by decide) hsupp hball
  have hint_ext0 := integral_oddHalfSpaceExt_eq_zero (by decide)
    (hf.continuous.integrable_of_hasCompactSupport hc) hsupp
  let R := R₀' + ‖x‖ + 1
  have hnhds : halfSpaceExtIAT f =ᶠ[𝓝 x] truncatedPoissonBallIAT R (oddHalfSpaceExt f) := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with z (hz : dist z x < 1)
    have hsupp_z : Function.support (oddHalfSpaceExt f) ⊆ Metric.ball z R := fun y hy ↦ by
      have hy0 : ‖y‖ < R₀' := by simpa [Metric.mem_ball, dist_eq_norm] using hsupp_ext hy
      have hzx : ‖z - x‖ < 1 := by simpa [dist_eq_norm] using hz
      have htri : ‖y - z‖ ≤ ‖y‖ + ‖x‖ + ‖z - x‖ := by
        calc ‖y - z‖ = ‖y - x - (z - x)‖ := by congr 1; abel
          _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
          _ ≤ (‖y‖ + ‖x‖) + ‖z - x‖ := by gcongr; exact norm_sub_le y x
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    rw [halfSpaceExtIAT_def]
    exact poissonBallIAT_eq_truncatedPoissonBallIAT_of_integral_eq_zero hint_ext0 hsupp_z
  rw [(laplacian_congr_nhds hnhds).eq_of_nhds,
    laplacian_truncatedPoissonBallIAT_two (contDiff_oddHalfSpaceExt (by decide) hf hsupp)
      hsupp_ext hR₀' one_pos le_rfl,
    oddHalfSpaceExt_of_mem_halfSpacePos f hx]

/-- Remark 4 ($n = 2$) PDE via cut-ball averages: for $f \in C^2_c(\mathbb{R}^2)$ with
$\mathrm{supp}(f) \subseteq \mathbb{R}^2_+$, $u = \mathrm{halfSpaceCutBallIAT}(f)$ satisfies
$-\Delta u = f$ in $\mathbb{R}^2_+$. -/
theorem laplacian_halfSpaceCutBallIAT_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hsupp : Function.support f ⊆ halfSpacePos 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfSpacePos 2) :
    -Δ (halfSpaceCutBallIAT f) x = f x := by
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hnhds : halfSpaceCutBallIAT f =ᶠ[𝓝 x] halfSpaceExtIAT f := by
    filter_upwards [(isOpen_halfSpacePos 2).mem_nhds hx] with z hz
    exact halfSpaceCutBallIAT_eq_halfSpaceExtIAT (by decide) hfi hsupp (Or.inl hz)
  rw [(laplacian_congr_nhds hnhds).eq_of_nhds, laplacian_halfSpaceExtIAT_two hf hc hsupp hx]

end Papers.arxiv_2111_08146
