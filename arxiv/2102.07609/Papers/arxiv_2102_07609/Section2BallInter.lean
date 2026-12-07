module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shvartsman, "On the Core of a Low
   Dimensional Set-Valued Mapping", arXiv:2102.07609v2, https://arxiv.org/abs/2102.07609
   (published in Rev. Mat. Iberoam. 2022, https://doi.org/10.4171/rmi/1334). Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Convex
public import Papers.arxiv_2102_07609.Section2Squareness

/-!
# Przesławski–Yost Theorem and Ball-Intersection Inclusions (`arXiv:2102.07609v2`, Section 2.2)

Complete formalization (under standard Lean axioms) of Parts 2–4 of Section 2 (*Neighborhoods of
intersections of convex sets in a Banach space*) of Pavel Shvartsman, *On the Core of a Low
Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`, lines `1741–2373`).

## Main declarations

- **Przesławski–Yost Lipschitz ball-intersection theorem**:
  `Papers.arxiv_2102_07609.przeslawski_yost`,
  `Papers.arxiv_2102_07609.hausdorffEDist_inter_closedBall_le`,
  `Papers.arxiv_2102_07609.hausdorffDist_inter_closedBall_le`.
- **Ball-intersection Hausdorff bounds and Minkowski inclusions**:
  `Papers.arxiv_2102_07609.inter_add_closedBall_subset_modulusOfSquareness`,
  `Papers.arxiv_2102_07609.hausdorffEDist_inter_closedBall_add_closedBall_le`,
  `Papers.arxiv_2102_07609.hausdorffDist_inter_closedBall_add_closedBall_le`,
  `Papers.arxiv_2102_07609.banachBallInterFactor`,
  `Papers.arxiv_2102_07609.banachBallInterFactor_def`,
  `Papers.arxiv_2102_07609.hilbertBallInterFactor`,
  `Papers.arxiv_2102_07609.hilbertBallInterFactor_def`,
  `Papers.arxiv_2102_07609.inter_add_closedBall_subset_banach`,
  `Papers.arxiv_2102_07609.inter_add_closedBall_subset_hilbert`,
  `Papers.arxiv_2102_07609.inter_add_closedBall_subset_hilbert_three`,
  `Papers.arxiv_2102_07609.not_inter_add_closedBall_subset_without_nonempty_piLp_top`.

## Source correspondence

- Theorem 2.1:
  `Papers.arxiv_2102_07609.przeslawski_yost`,
  `Papers.arxiv_2102_07609.hausdorffEDist_inter_closedBall_le`,
  `Papers.arxiv_2102_07609.hausdorffDist_inter_closedBall_le`.
- Proposition 2.2:
  `Papers.arxiv_2102_07609.hausdorffEDist_inter_closedBall_add_closedBall_le`,
  `Papers.arxiv_2102_07609.hausdorffDist_inter_closedBall_add_closedBall_le`.
- Theorem 2.3, Eq. (2.7), Eq. (2.8), Eq. (2.9), Remark (`lines 2250–2373`):
  `Papers.arxiv_2102_07609.banachBallInterFactor`,
  `Papers.arxiv_2102_07609.hilbertBallInterFactor`,
  `Papers.arxiv_2102_07609.inter_add_closedBall_subset_banach`,
  `Papers.arxiv_2102_07609.inter_add_closedBall_subset_hilbert`,
  `Papers.arxiv_2102_07609.inter_add_closedBall_subset_hilbert_three`,
  `Papers.arxiv_2102_07609.not_inter_add_closedBall_subset_without_nonempty_piLp_top`.
-/

namespace Papers.arxiv_2102_07609

public section

open Convex
open scoped ENNReal Pointwise

/-! ### 2. Przesławski–Yost Lipschitz ball-intersection theorem (Theorem 2.1) -/

section RescaledSegmentHelper

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_mem_convex_norm_sub_eq_and_norm_sub_le {C : Set X} (hC : Convex ℝ C)
    {a v v' : X} (hv : v ∈ C) (hv' : v' ∈ C) {R γ : ℝ} (hR : 0 < R) (hγ : 1 < γ)
    (hv_gt : R < ‖v - a‖) (hv'_le : ‖v' - a‖ ≤ R / γ) :
    ∃ q ∈ C, ‖q - a‖ = R ∧
      ‖v - q‖ ≤ modulusOfSquareness X (1 / γ) * (‖v - a‖ - R) := by
  have h1γ1 : 1 / γ < 1 := (div_lt_one (by linarith)).mpr hγ
  let x : X := R⁻¹ • (v - a)
  let y : X := R⁻¹ • (v' - a)
  have hx : 1 < ‖x‖ := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (lt_inv_mul_iff₀ hR).mpr (by linarith)
  have hy_le : ‖y‖ ≤ 1 / γ := by
    dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (mul_le_mul_of_nonneg_left hv'_le (inv_nonneg.mpr hR.le)).trans_eq
      (by field_simp [hR.ne'])
  have hy : ‖y‖ < 1 := lt_of_le_of_lt hy_le h1γ1
  let w : X := unitSphereSegmentPoint x y hy hx
  let q : X := a + R • w
  have hq_C : q ∈ C := by
    obtain ⟨α, β, hα, hβ, hαβ, hw_eq⟩ := unitSphereSegmentPoint_mem_segment hy hx
    have hcomb : q = α • v + β • v' := by
      dsimp [q, w]
      rw [← hw_eq, smul_add, smul_comm R α, smul_comm R β, smul_inv_smul₀ hR.ne' (v - a),
        smul_inv_smul₀ hR.ne' (v' - a), smul_sub, smul_sub]
      nth_rw 1 [show a = α • a + β • a by rw [← add_smul, hαβ, one_smul]]; abel
    exact hcomb ▸ hC hv hv' hα hβ hαβ
  have hq_norm : ‖q - a‖ = R := by
    rw [show q - a = R • w by dsimp [q]; abel, norm_smul, Real.norm_of_nonneg hR.le,
      norm_unitSphereSegmentPoint, mul_one]
  have hvq_eq : v - q = R • (x - w) := by
    dsimp [q, x]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel
  have hxw_le : ‖x - w‖ ≤ modulusOfSquareness X (1 / γ) * (‖x‖ - 1) := by
    have hrat := squarenessRatio_le_modulusOfSquareness hy hx hy_le h1γ1
    rw [squarenessRatio_def, div_le_iff₀ (by linarith)] at hrat; exact hrat
  have hRx : R * ‖x‖ = ‖v - a‖ := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      mul_inv_cancel_left₀ hR.ne']
  refine ⟨q, hq_C, hq_norm, ?_⟩
  calc ‖v - q‖ = R * ‖x - w‖ := by rw [hvq_eq, norm_smul, Real.norm_of_nonneg hR.le]
    _ ≤ R * (modulusOfSquareness X (1 / γ) * (‖x‖ - 1)) := mul_le_mul_of_nonneg_left hxw_le hR.le
    _ = modulusOfSquareness X (1 / γ) * (‖v - a‖ - R) := by rw [← hRx]; ring

private lemma exists_mem_convex_closedBall_norm_sub_le {C : Set X} (hC : Convex ℝ C)
    {a v v' : X} (hv : v ∈ C) (hv' : v' ∈ C) {R γ : ℝ} (hR : 0 < R) (hγ : 1 < γ)
    (hv_gt : R < ‖v - a‖) (hv'_le : ‖v' - a‖ ≤ R / γ) :
    ∃ q ∈ C ∩ Metric.closedBall a R,
      ‖v - q‖ ≤ modulusOfSquareness X (1 / γ) * (‖v - a‖ - R) := by
  obtain ⟨q, hqC, hq_norm, hvq⟩ :=
    exists_mem_convex_norm_sub_eq_and_norm_sub_le hC hv hv' hR hγ hv_gt hv'_le
  exact ⟨q, ⟨hqC, Metric.mem_closedBall.mpr (dist_eq_norm q a ▸ hq_norm.le)⟩, hvq⟩

end RescaledSegmentHelper

private lemma nonempty_inter_closedBall_of_gamma_infDist_le {M : Type*} [PseudoMetricSpace M]
    {x₀ : M} {r γ : ℝ} {A : Set M} (hr : 0 ≤ r) (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hγ : 1 < γ) (hdist : γ * Metric.infDist x₀ A ≤ r) :
    (A ∩ Metric.closedBall x₀ r).Nonempty := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hinf_zero : Metric.infDist x₀ A = 0 := by
      nlinarith [Metric.infDist_nonneg (x := x₀) (s := A)]
    exact ⟨x₀, (hA_cl.mem_iff_infDist_zero hA_ne).mpr hinf_zero, Metric.mem_closedBall_self le_rfl⟩
  · have hinf_lt : Metric.infDist x₀ A < r :=
      lt_of_le_of_lt ((le_div_iff₀' (by linarith)).mpr hdist) (div_lt_self hr_pos hγ)
    obtain ⟨w, hwA, hw_dist⟩ := (Metric.infDist_lt_iff hA_ne).mp hinf_lt
    exact ⟨w, hwA, Metric.mem_closedBall.mpr (dist_comm x₀ w ▸ hw_dist.le)⟩

section PrzeslawskiYost

variable {S X : Type*} [PseudoMetricSpace S] [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_mem_inter_closedBall_dist_le [Nontrivial X]
    {f : S → X} {g : S → ℝ} {F : S → Set X} {Lf Lg LF γ : ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hF : ∀ x, (F x).Nonempty ∧ IsClosed (F x) ∧ Convex ℝ (F x))
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hLF : 0 ≤ LF)
    (hf_lip : ∀ x y, dist (f x) (f y) ≤ Lf * dist x y)
    (hg_lip : ∀ x y, |g x - g y| ≤ Lg * dist x y)
    (hF_lip : ∀ x y, Metric.hausdorffEDist (F x) (F y) ≤ ENNReal.ofReal LF * edist x y)
    (hγ : 1 < γ) (hγ_dist : ∀ x, γ * Metric.infDist (f x) (F x) ≤ g x)
    (x y : S) {u : X} (hu : u ∈ F x ∩ Metric.closedBall (f x) (g x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ F y ∩ Metric.closedBall (f y) (g y),
      dist u z ≤ (LF + (LF + Lf + Lg) * modulusOfSquareness X (1 / γ)) * dist x y + ε := by
  let ξ : ℝ := modulusOfSquareness X (1 / γ)
  have h1_le_ξ : 1 ≤ ξ := one_le_modulusOfSquareness X (by positivity)
    ((div_lt_one (by linarith)).mpr hγ)
  let d : ℝ := dist x y
  have hd_nonneg : 0 ≤ d := dist_nonneg
  let C_lip : ℝ := LF + (LF + Lf + Lg) * ξ
  rcases eq_or_lt_of_le (hg_nonneg y) with hgy0 | hgy_pos
  · have hinf_zero : Metric.infDist (f y) (F y) = 0 := by
      have hbd := hγ_dist y; rw [← hgy0] at hbd
      nlinarith [Metric.infDist_nonneg (x := f y) (s := F y)]
    refine ⟨f y, ⟨((hF y).2.1.mem_iff_infDist_zero (hF y).1).mpr hinf_zero,
      Metric.mem_closedBall_self (hg_nonneg y)⟩, ?_⟩
    have hgx_le : g x ≤ Lg * d := by
      have hlip := hg_lip x y; rw [← hgy0, sub_zero] at hlip; exact (le_abs_self (g x)).trans hlip
    have hu_fx : dist u (f x) ≤ Lg * d := (Metric.mem_closedBall.mp hu.2).trans hgx_le
    have hmul_le : (Lf + Lg) * d ≤ C_lip * d :=
      mul_le_mul_of_nonneg_right (by dsimp [C_lip]; nlinarith) hd_nonneg
    linarith [dist_triangle u (f x) (f y), hf_lip x y]
  · let δ : ℝ := ε / (2 * (1 + ξ))
    have hδ_pos : 0 < δ := by positivity
    have hed_lt : Metric.hausdorffEDist (F x) (F y) < ENNReal.ofReal (LF * d + δ) := by
      refine lt_of_le_of_lt (hF_lip x y) ?_
      rw [edist_dist, ← ENNReal.ofReal_mul hLF,
        ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < LF * d + δ)]
      dsimp [d]; linarith
    obtain ⟨v, hv_Fy, huv_edist⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hu.1 hed_lt
    have huv_dist : dist u v ≤ LF * d + δ :=
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (edist_dist u v ▸ huv_edist)).le
    by_cases hv_in : dist v (f y) ≤ g y
    · refine ⟨v, ⟨hv_Fy, Metric.mem_closedBall.mpr hv_in⟩, ?_⟩
      linarith [mul_le_mul_of_nonneg_right (by dsimp [C_lip]; nlinarith : LF ≤ C_lip) hd_nonneg,
        div_le_self hε.le (by linarith : 1 ≤ 2 * (1 + ξ))]
    · push Not at hv_in
      have hv_excess : ‖v - f y‖ - g y ≤ (LF + Lf + Lg) * d + δ := by
        have hgx_gy : g x ≤ g y + Lg * d := by linarith [(le_abs_self _).trans (hg_lip x y)]
        have hu_fx : dist u (f x) ≤ g y + Lg * d := (Metric.mem_closedBall.mp hu.2).trans hgx_gy
        rw [← dist_eq_norm]
        linarith [dist_comm u v ▸ huv_dist, dist_triangle v u (f y),
          dist_triangle u (f x) (f y), hf_lip x y]
      let η₁ : ℝ := g y / (2 * γ)
      let η₂ : ℝ := g y * (1 - 1 / γ) / 2
      let η₃ : ℝ := (γ - 1) * ε / (6 * γ ^ 2)
      have h1γ1 : 1 / γ < 1 := (div_lt_one (by linarith)).mpr hγ
      let η : ℝ := min (min η₁ η₂) η₃
      have hη_pos : 0 < η := lt_min
        (lt_min (by positivity) (half_pos (mul_pos hgy_pos (by linarith))))
        (div_pos (mul_pos (by linarith) hε) (by positivity))
      have hη_le₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hη_le₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
      have hη_le₃ : η ≤ η₃ := min_le_right _ _
      have hinf_lt : Metric.infDist (f y) (F y) < g y / γ + η := by
        linarith [(le_div_iff₀' (by linarith)).mpr (hγ_dist y)]
      obtain ⟨w, hw_Fy, hfw_dist⟩ := (Metric.infDist_lt_iff (hF y).1).mp hinf_lt
      have hw_norm : ‖w - f y‖ ≤ g y / γ + η := by rw [← dist_eq_norm, dist_comm]; exact hfw_dist.le
      let R : ℝ := g y + γ * η
      have hγη_pos : 0 < γ * η := mul_pos (by linarith) hη_pos
      have hR_pos : 0 < R := by dsimp [R]; linarith
      have hR_le : R ≤ 2 * g y := by
        have h1 : γ * η ≤ γ * η₁ := mul_le_mul_of_nonneg_left hη_le₁ (by linarith)
        have h2 : γ * η₁ = g y / 2 := by dsimp [η₁]; field_simp
        dsimp [R]; linarith
      have hw_lt_gy : g y / γ + η < g y := by
        dsimp [η₂] at hη_le₂; linarith [show g y * (1 - 1 / γ) = g y - g y / γ by ring]
      have hq_exists :
          ∃ q ∈ F y, ‖q - f y‖ ≤ R ∧ ‖v - q‖ ≤ (LF + Lf + Lg) * ξ * d + ξ * δ := by
        by_cases hvR : ‖v - f y‖ ≤ R
        · exact ⟨v, hv_Fy, hvR, by rw [sub_self, norm_zero]; positivity⟩
        · push Not at hvR
          have hw_Rγ : ‖w - f y‖ ≤ R / γ := hw_norm.trans_eq (by dsimp [R]; field_simp)
          obtain ⟨q, ⟨hq_Fy, hq_ball⟩, hvq⟩ :=
            exists_mem_convex_closedBall_norm_sub_le (hF y).2.2 hv_Fy hw_Fy hR_pos hγ hvR hw_Rγ
          refine ⟨q, hq_Fy, dist_eq_norm q (f y) ▸ Metric.mem_closedBall.mp hq_ball, ?_⟩
          have hR_gt : g y ≤ R := by dsimp [R]; linarith
          calc ‖v - q‖ ≤ ξ * (‖v - f y‖ - R) := hvq
            _ ≤ ξ * ((LF + Lf + Lg) * d + δ) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ = (LF + Lf + Lg) * ξ * d + ξ * δ := by ring
      obtain ⟨q, hq_Fy, hq_R, hvq_le⟩ := hq_exists
      let aVal : ℝ := g y / γ + η
      let den : ℝ := R - aVal
      have hR_sub_pos : 0 < R - g y := by dsimp [R]; linarith
      have hden_gt : R - g y < den := by dsimp [den, aVal]; linarith
      have hden_pos : 0 < den := lt_trans hR_sub_pos hden_gt
      let t : ℝ := (R - g y) / den
      have ht_pos : 0 < t := div_pos hR_sub_pos hden_pos
      have ht_lt_one : t < 1 := (div_lt_one hden_pos).mpr hden_gt
      let p : X := (1 - t) • q + t • w
      have hp_Fy : p ∈ F y := (hF y).2.2 hq_Fy hw_Fy (by linarith) ht_pos.le (by ring)
      have hp_ball : p ∈ Metric.closedBall (f y) (g y) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hp_sub : p - f y = (1 - t) • (q - f y) + t • (w - f y) := by
          dsimp [p]; rw [smul_sub, smul_sub]
          nth_rw 1 [show f y = (1 - t) • f y + t • f y by rw [← add_smul, sub_add_cancel, one_smul]]
          abel
        calc ‖p - f y‖ ≤ ‖(1 - t) • (q - f y)‖ + ‖t • (w - f y)‖ := hp_sub ▸ norm_add_le _ _
          _ = (1 - t) * ‖q - f y‖ + t * ‖w - f y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg ht_pos.le]
          _ ≤ (1 - t) * R + t * aVal := add_le_add (mul_le_mul_of_nonneg_left hq_R (by linarith))
              (mul_le_mul_of_nonneg_left hw_norm ht_pos.le)
          _ = g y := by dsimp [t, den]; field_simp [(by dsimp [den] at hden_pos; linarith :
              R - aVal ≠ 0)]; ring
      have hqp_le : ‖q - p‖ ≤ ε / 2 := by
        have hqp_eq : q - p = t • (q - w) := by dsimp [p]; rw [sub_smul, one_smul, smul_sub]; abel
        have hqw_le : ‖q - w‖ ≤ 3 * g y := by
          have htri := norm_sub_le (q - f y) (w - f y)
          rw [show (q - f y) - (w - f y) = q - w by abel] at htri; linarith
        have hden_ge : g y * (γ - 1) / γ ≤ den := by
          rw [show den = g y * (γ - 1) / γ + (γ - 1) * η by dsimp [den, aVal, R]; field_simp]
          nlinarith
        have ht_le : t ≤ γ ^ 2 * η / (g y * (γ - 1)) := by
          dsimp [t]; rw [show R - g y = γ * η by dsimp [R]; ring]
          exact (div_le_div_of_nonneg_left hγη_pos.le
            (div_pos (mul_pos hgy_pos (by linarith)) (by linarith)) hden_ge).trans_eq
            (by field_simp)
        calc ‖q - p‖ = t * ‖q - w‖ := by rw [hqp_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ (γ ^ 2 * η / (g y * (γ - 1))) * (3 * g y) :=
              mul_le_mul ht_le hqw_le (norm_nonneg _) (by positivity)
          _ = (3 * γ ^ 2 / (γ - 1)) * η := by field_simp [hgy_pos.ne', (by linarith : γ - 1 ≠ 0)]
          _ ≤ (3 * γ ^ 2 / (γ - 1)) * η₃ :=
              mul_le_mul_of_nonneg_left hη_le₃ (div_nonneg (by positivity) (by linarith))
          _ = ε / 2 := by dsimp [η₃]; field_simp [(by linarith : γ - 1 ≠ 0)]; ring
      refine ⟨p, ⟨hp_Fy, hp_ball⟩, ?_⟩
      have htri_up : dist u p ≤ dist u v + ‖v - q‖ + ‖q - p‖ := by
        rw [← dist_eq_norm v q, ← dist_eq_norm q p]
        linarith [dist_triangle u v p, dist_triangle v q p]
      have hδ_term : (1 + ξ) * δ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : 1 + ξ ≠ 0)]
      linarith [show (LF * d + δ) + ((LF + Lf + Lg) * ξ * d + ξ * δ) + ε / 2 =
        C_lip * d + (1 + ξ) * δ + ε / 2 by dsimp [C_lip]; ring]

/-- **Przesławski–Yost Lipschitz ball-intersection theorem** (Theorem 2.1): if `f : S → X`,
`g : S → ℝ` (`0 ≤ g`), and `F : S → Set X` (nonempty closed convex values) are Lipschitz with
constants `Lf`, `Lg`, `LF`, and `γ * Metric.infDist (f x) (F x) ≤ g x` holds for some `γ > 1`,
then `x ↦ F x ∩ Metric.closedBall (f x) (g x)` takes nonempty closed convex bounded values and is
Lipschitz in both `Metric.hausdorffEDist` and `Metric.hausdorffDist` with constant
`LF + (LF + Lf + Lg) * modulusOfSquareness X (1 / γ)`. -/
theorem przeslawski_yost {f : S → X} {g : S → ℝ} {F : S → Set X} {Lf Lg LF γ : ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hF : ∀ x, (F x).Nonempty ∧ IsClosed (F x) ∧ Convex ℝ (F x))
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hLF : 0 ≤ LF)
    (hf_lip : ∀ x y, dist (f x) (f y) ≤ Lf * dist x y)
    (hg_lip : ∀ x y, |g x - g y| ≤ Lg * dist x y)
    (hF_lip : ∀ x y, Metric.hausdorffEDist (F x) (F y) ≤ ENNReal.ofReal LF * edist x y)
    (hγ : 1 < γ) (hγ_dist : ∀ x, γ * Metric.infDist (f x) (F x) ≤ g x) :
    (∀ x, (F x ∩ Metric.closedBall (f x) (g x)).Nonempty ∧
      IsClosed (F x ∩ Metric.closedBall (f x) (g x)) ∧
      Convex ℝ (F x ∩ Metric.closedBall (f x) (g x)) ∧
      Bornology.IsBounded (F x ∩ Metric.closedBall (f x) (g x))) ∧
    (∀ x y,
      Metric.hausdorffEDist (F x ∩ Metric.closedBall (f x) (g x))
          (F y ∩ Metric.closedBall (f y) (g y)) ≤
        ENNReal.ofReal (LF + (LF + Lf + Lg) * modulusOfSquareness X (1 / γ)) * edist x y) ∧
    (∀ x y,
      Metric.hausdorffDist (F x ∩ Metric.closedBall (f x) (g x))
          (F y ∩ Metric.closedBall (f y) (g y)) ≤
        (LF + (LF + Lf + Lg) * modulusOfSquareness X (1 / γ)) * dist x y) := by
  have hG_props : ∀ x, (F x ∩ Metric.closedBall (f x) (g x)).Nonempty ∧
      IsClosed (F x ∩ Metric.closedBall (f x) (g x)) ∧
      Convex ℝ (F x ∩ Metric.closedBall (f x) (g x)) ∧
      Bornology.IsBounded (F x ∩ Metric.closedBall (f x) (g x)) := fun x ↦
    ⟨nonempty_inter_closedBall_of_gamma_infDist_le (hg_nonneg x) (hF x).1 (hF x).2.1 hγ (hγ_dist x),
      (hF x).2.1.inter Metric.isClosed_closedBall,
      (hF x).2.2.inter (convex_closedBall (f x) (g x)),
      Metric.isBounded_closedBall.subset Set.inter_subset_right⟩
  have hξ_nonneg : 0 ≤ modulusOfSquareness X (1 / γ) :=
    modulusOfSquareness_nonneg X ((div_lt_one (by linarith)).mpr hγ)
  let C_lip : ℝ := LF + (LF + Lf + Lg) * modulusOfSquareness X (1 / γ)
  have hC_nonneg : 0 ≤ C_lip := by dsimp [C_lip]; positivity
  have hEDist : ∀ x y, Metric.hausdorffEDist (F x ∩ Metric.closedBall (f x) (g x))
      (F y ∩ Metric.closedBall (f y) (g y)) ≤ ENNReal.ofReal C_lip * edist x y := fun x y ↦ by
    rcases subsingleton_or_nontrivial X with hsub | hnt
    · obtain ⟨u, hu⟩ := (hG_props x).1
      obtain ⟨v, hv⟩ := (hG_props y).1
      have hGx_eq : F x ∩ Metric.closedBall (f x) (g x) = F y ∩ Metric.closedBall (f y) (g y) :=
        Set.ext fun z ↦ ⟨fun _ ↦ Subsingleton.elim v z ▸ hv, fun _ ↦ Subsingleton.elim u z ▸ hu⟩
      simp [hGx_eq]
    · rw [edist_dist, ← ENNReal.ofReal_mul hC_nonneg]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεR_pos : 0 < (ε : ℝ) := by exact_mod_cast hε
      refine (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (C_lip * dist x y + ε))
        (fun u hu ↦ ?_) (fun v hv ↦ ?_)).trans ?_
      · obtain ⟨z, hz, huz⟩ := exists_mem_inter_closedBall_dist_le hg_nonneg hF hLf hLg hLF
          hf_lip hg_lip hF_lip hγ hγ_dist x y hu hεR_pos
        exact ⟨z, hz, edist_dist u z ▸ ENNReal.ofReal_le_ofReal huz⟩
      · obtain ⟨z, hz, hvz⟩ := exists_mem_inter_closedBall_dist_le hg_nonneg hF hLf hLg hLF
          hf_lip hg_lip hF_lip hγ hγ_dist y x hv hεR_pos
        exact ⟨z, hz, edist_dist v z ▸ ENNReal.ofReal_le_ofReal (dist_comm y x ▸ hvz)⟩
      · rw [ENNReal.ofReal_add (mul_nonneg hC_nonneg dist_nonneg) hεR_pos.le]; simp
  refine ⟨hG_props, hEDist, fun x y ↦ ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hC_nonneg dist_nonneg) ?_⟩
  have hle := hEDist x y; rw [edist_dist, ← ENNReal.ofReal_mul hC_nonneg] at hle; exact hle

/-- Extended-real Hausdorff-distance projection of `Papers.arxiv_2102_07609.przeslawski_yost`
(Theorem 2.1). -/
theorem hausdorffEDist_inter_closedBall_le {f : S → X} {g : S → ℝ} {F : S → Set X}
    {Lf Lg LF γ : ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hF : ∀ x, (F x).Nonempty ∧ IsClosed (F x) ∧ Convex ℝ (F x)) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hLF : 0 ≤ LF) (hf_lip : ∀ x y, dist (f x) (f y) ≤ Lf * dist x y)
    (hg_lip : ∀ x y, |g x - g y| ≤ Lg * dist x y)
    (hF_lip : ∀ x y, Metric.hausdorffEDist (F x) (F y) ≤ ENNReal.ofReal LF * edist x y)
    (hγ : 1 < γ) (hγ_dist : ∀ x, γ * Metric.infDist (f x) (F x) ≤ g x) (x y : S) :
    Metric.hausdorffEDist (F x ∩ Metric.closedBall (f x) (g x))
        (F y ∩ Metric.closedBall (f y) (g y)) ≤
      ENNReal.ofReal (LF + (LF + Lf + Lg) * modulusOfSquareness X (1 / γ)) * edist x y :=
  (przeslawski_yost hg_nonneg hF hLf hLg hLF hf_lip hg_lip hF_lip hγ hγ_dist).2.1 x y

/-- Real-valued Hausdorff-distance projection of `Papers.arxiv_2102_07609.przeslawski_yost`
(Theorem 2.1). -/
theorem hausdorffDist_inter_closedBall_le {f : S → X} {g : S → ℝ} {F : S → Set X}
    {Lf Lg LF γ : ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hF : ∀ x, (F x).Nonempty ∧ IsClosed (F x) ∧ Convex ℝ (F x)) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hLF : 0 ≤ LF) (hf_lip : ∀ x y, dist (f x) (f y) ≤ Lf * dist x y)
    (hg_lip : ∀ x y, |g x - g y| ≤ Lg * dist x y)
    (hF_lip : ∀ x y, Metric.hausdorffEDist (F x) (F y) ≤ ENNReal.ofReal LF * edist x y)
    (hγ : 1 < γ) (hγ_dist : ∀ x, γ * Metric.infDist (f x) (F x) ≤ g x) (x y : S) :
    Metric.hausdorffDist (F x ∩ Metric.closedBall (f x) (g x))
        (F y ∩ Metric.closedBall (f y) (g y)) ≤
      (LF + (LF + Lf + Lg) * modulusOfSquareness X (1 / γ)) * dist x y :=
  (przeslawski_yost hg_nonneg hF hLf hLg hLF hf_lip hg_lip hF_lip hγ hγ_dist).2.2 x y

end PrzeslawskiYost

/-! ### 3. Ball-intersection Hausdorff bounds and Minkowski inclusions -/

/-- Banach-space dilation factor $\theta(L) = (3 L + 1) / (L - 1)$ (Eq. (2.8)). -/
noncomputable def banachBallInterFactor (L : ℝ) : ℝ := (3 * L + 1) / (L - 1)

theorem banachBallInterFactor_def (L : ℝ) : banachBallInterFactor L = (3 * L + 1) / (L - 1) := (rfl)

/-- Euclidean/Hilbert dilation factor $\theta(L) = 1 + 2 L / \sqrt{L^2 - 1}$ (Eq. (2.9)). -/
noncomputable def hilbertBallInterFactor (L : ℝ) : ℝ := 1 + 2 * L / Real.sqrt (L ^ 2 - 1)

theorem hilbertBallInterFactor_def (L : ℝ) :
    hilbertBallInterFactor L = 1 + 2 * L / Real.sqrt (L ^ 2 - 1) := (rfl)

private lemma one_add_two_mul_banachSquarenessBound_inv {L : ℝ} (hL : 1 < L) :
    1 + 2 * banachSquarenessBound (1 / L) = banachBallInterFactor L := by
  rw [banachSquarenessBound_def, banachBallInterFactor_def]
  have hL_ne : L ≠ 0 := by linarith
  have hsub_ne : 1 - 1 / L ≠ 0 := fun h ↦ by
    have h1 : 1 / L = 1 := by linarith
    rw [div_eq_one_iff_eq hL_ne] at h1; linarith
  field_simp [hL_ne, (by linarith : L - 1 ≠ 0), hsub_ne]; ring

private lemma one_add_two_mul_hilbertSquarenessBound_inv {L : ℝ} (hL : 1 < L) :
    1 + 2 * hilbertSquarenessBound (1 / L) = hilbertBallInterFactor L := by
  rw [hilbertSquarenessBound_eq_one_div_sqrt (by positivity) ((div_lt_one (by linarith)).mpr hL),
    hilbertBallInterFactor_def]
  have hL_pos : 0 < L := by linarith
  have hL2_pos : 0 < L ^ 2 - 1 := by nlinarith
  rw [show 1 - (1 / L) ^ 2 = (L ^ 2 - 1) / L ^ 2 by field_simp [hL_pos.ne'],
    Real.sqrt_div hL2_pos.le, Real.sqrt_sq hL_pos.le]
  field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL2_pos).ne']

section BallIntersections

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Universal modulus-of-squareness neighborhood inclusion for intersections of convex sets with
balls: if `C` is convex and `C ∩ B(a, r)` is nonempty (`0 ≤ r`), then for all `0 < s` and `1 < L`,
`((C + B(0, s)) ∩ B(a, L r + s)) ⊆ (C ∩ B(a, L r)) + B(0, (1 + 2 ξ_X(1 / L)) s)`. -/
theorem inter_add_closedBall_subset_modulusOfSquareness {C : Set X} (hC : Convex ℝ C)
    (a : X) {r s L : ℝ} (hr : 0 ≤ r) (hCr : (C ∩ Metric.closedBall a r).Nonempty)
    (hs : 0 < s) (hL : 1 < L) :
    (C + Metric.closedBall (0 : X) s) ∩ Metric.closedBall a (L * r + s) ⊆
      (C ∩ Metric.closedBall a (L * r)) +
        Metric.closedBall (0 : X) ((1 + 2 * modulusOfSquareness X (1 / L)) * s) := by
  let ξ : ℝ := modulusOfSquareness X (1 / L)
  have hξ_nonneg : 0 ≤ ξ := modulusOfSquareness_nonneg X ((div_lt_one (by linarith)).mpr hL)
  intro z ⟨hz_sum, hz_ball⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · obtain ⟨w, hwC, hw0⟩ := hCr
    obtain rfl : w = a := dist_le_zero.mp (Metric.mem_closedBall.mp hw0)
    refine Set.mem_add.mpr ⟨w, ⟨hwC, by simp⟩, z - w, ?_, by abel⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (by simpa using Metric.mem_closedBall.mp hz_ball : dist z w ≤ s).trans (by nlinarith)
  · obtain ⟨v, hvC, b, hb, rfl⟩ := Set.mem_add.mp hz_sum
    have hb_norm : ‖b‖ ≤ s := by simpa using Metric.mem_closedBall.mp hb
    by_cases hva : ‖v - a‖ ≤ L * r
    · refine Set.mem_add.mpr
        ⟨v, ⟨hvC, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩, b, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hb_norm.trans (by nlinarith)
    · push Not at hva
      obtain ⟨v', hv'C, hv'a⟩ := hCr
      have hv'_Rγ : ‖v' - a‖ ≤ L * r / L := by
        rw [mul_div_cancel_left₀ r (by linarith : L ≠ 0), ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hv'a
      obtain ⟨vtilde, hvtilde_mem, hvv_norm⟩ :=
        exists_mem_convex_closedBall_norm_sub_le hC hvC hv'C (by positivity) hL hva hv'_Rγ
      have hva_upper : ‖v - a‖ ≤ L * r + 2 * s := by
        have hza : ‖v + b - a‖ ≤ L * r + s :=
          dist_eq_norm (v + b) a ▸ Metric.mem_closedBall.mp hz_ball
        have htri := norm_sub_le (v + b - a) b
        rw [show (v + b - a) - b = v - a by abel] at htri; linarith
      have hvv_le : ‖v - vtilde‖ ≤ 2 * ξ * s :=
        (hvv_norm.trans (mul_le_mul_of_nonneg_left (by linarith : ‖v - a‖ - L * r ≤ 2 * s)
          hξ_nonneg)).trans_eq (by dsimp [ξ]; ring)
      refine Set.mem_add.mpr ⟨vtilde, hvtilde_mem, v + b - vtilde, ?_, by abel⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le (v - vtilde) b
      rw [show (v - vtilde) + b = v + b - vtilde by abel] at htri; linarith

/-- Extended-real Hausdorff distance estimate for ball intersections of convex neighborhoods
(Proposition 2.2). -/
theorem hausdorffEDist_inter_closedBall_add_closedBall_le {C : Set X} (hC : Convex ℝ C)
    (a : X) {r s L : ℝ} (hr : 0 ≤ r) (hCr : (C ∩ Metric.closedBall a r).Nonempty)
    (hs : 0 < s) (hL : 1 < L) :
    Metric.hausdorffEDist (C ∩ Metric.closedBall a (L * r))
        ((C + Metric.closedBall (0 : X) s) ∩ Metric.closedBall a (L * r + s)) ≤
      ENNReal.ofReal ((1 + 2 * modulusOfSquareness X (1 / L)) * s) := by
  refine Metric.hausdorffEDist_le_of_mem_edist (fun u hu ↦ ?_) (fun z hz ↦ ?_)
  · refine ⟨u, ⟨Set.mem_add.mpr ⟨u, hu.1, 0, Metric.mem_closedBall_self hs.le, add_zero u⟩,
      Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu.2).trans (by linarith))⟩, by simp⟩
  · obtain ⟨v, hv, b, hb, rfl⟩ :=
      Set.mem_add.mp (inter_add_closedBall_subset_modulusOfSquareness hC a hr hCr hs hL hz)
    refine ⟨v, hv, ?_⟩
    rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal (by simpa using Metric.mem_closedBall.mp hb)

/-- Real-valued Hausdorff distance estimate for ball intersections of convex neighborhoods
(Proposition 2.2). -/
theorem hausdorffDist_inter_closedBall_add_closedBall_le {C : Set X} (hC : Convex ℝ C)
    (a : X) {r s L : ℝ} (hr : 0 ≤ r) (hCr : (C ∩ Metric.closedBall a r).Nonempty)
    (hs : 0 < s) (hL : 1 < L) :
    Metric.hausdorffDist (C ∩ Metric.closedBall a (L * r))
        ((C + Metric.closedBall (0 : X) s) ∩ Metric.closedBall a (L * r + s)) ≤
      (1 + 2 * modulusOfSquareness X (1 / L)) * s := by
  have hξ_nonneg : 0 ≤ modulusOfSquareness X (1 / L) :=
    modulusOfSquareness_nonneg X ((div_lt_one (by linarith)).mpr hL)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hausdorffEDist_inter_closedBall_add_closedBall_le hC a hr hCr hs hL)

/-- Banach-space convex-ball neighborhood inclusion (Theorem 2.3, Eq. (2.7),
Eq. (2.8)). -/
theorem inter_add_closedBall_subset_banach {C : Set X} (hC : Convex ℝ C)
    (a : X) {r s L : ℝ} (hr : 0 ≤ r) (hCr : (C ∩ Metric.closedBall a r).Nonempty)
    (hs : 0 < s) (hL : 1 < L) :
    (C + Metric.closedBall (0 : X) s) ∩ Metric.closedBall a (L * r + s) ⊆
      (C ∩ Metric.closedBall a (L * r)) +
        Metric.closedBall (0 : X) (banachBallInterFactor L * s) := by
  refine (inter_add_closedBall_subset_modulusOfSquareness hC a hr hCr hs hL).trans
    (Set.add_subset_add_left (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right ?_ hs.le)))
  have hξ := modulusOfSquareness_le_banachSquarenessBound X (by positivity)
    ((div_lt_one (by linarith)).mpr hL)
  linarith [one_add_two_mul_banachSquarenessBound_inv hL]

end BallIntersections

private lemma hilbertSquarenessBound_one_third :
    hilbertSquarenessBound (1 / 3) = 3 / (2 * Real.sqrt 2) := by
  rw [hilbertSquarenessBound_eq_one_div_sqrt (by norm_num) (by norm_num)]
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (1 : ℝ) - (1 / 3) ^ 2 = (2 / 3 * Real.sqrt 2) ^ 2 by nlinarith,
    Real.sqrt_sq (by positivity)]
  field_simp [hrt2_pos.ne']

private lemma hilbert_three_coord_sq_le {R s t w₁ d₁ nw nd : ℝ}
    (hR : 0 < R) (hs : 0 < s) (ht : 0 < t) (hnw : 0 ≤ nw) (hnd : 0 ≤ nd)
    (hw_sq : w₁ ^ 2 + nw ^ 2 ≤ s ^ 2)
    (huw_sq : (R + t - w₁) ^ 2 + nw ^ 2 ≤ (R + s) ^ 2)
    (hd_sq : d₁ ^ 2 + nd ^ 2 ≤ (3 / (2 * Real.sqrt 2) * t) ^ 2)
    (hud_sq : (R + t - d₁) ^ 2 + nd ^ 2 = R ^ 2) :
    (d₁ - w₁) ^ 2 + (nd + nw) ^ 2 ≤ ((5 / 2 : ℝ) * s) ^ 2 := by
  set rt2 : ℝ := Real.sqrt 2
  have hrt2_pos : 0 < rt2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : rt2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_ge_one : 1 ≤ rt2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2rt2_lt_3 : 2 * rt2 < 3 := by nlinarith only [hrt2_pos, hrt2_sq]
  have hw₁_le : w₁ ≤ s := by nlinarith only [hs, hw_sq]
  have hnw_le : nw ≤ s := by nlinarith only [hs, hw_sq]
  have htw₁_le : t - w₁ ≤ s := by nlinarith only [hR, hs, huw_sq]
  have ht_le : t ≤ 2 * s := by linarith
  have ht_le_d₁ : t ≤ d₁ := by nlinarith only [hR, hud_sq]
  have h3t_pos : 0 < 3 / (2 * rt2) * t := by positivity
  have hd₁_le : d₁ ≤ 3 / (2 * rt2) * t := by nlinarith only [h3t_pos, hd_sq]
  have hnd_le_t : nd ≤ 1 / (2 * rt2) * t := by
    have h1 : (1 / (2 * rt2) * t) ^ 2 = 1 / 8 * t ^ 2 := by
      field_simp [hrt2_pos.ne']; rw [hrt2_sq]; ring
    have h2 : (3 / (2 * rt2) * t) ^ 2 = 9 / 8 * t ^ 2 := by
      field_simp [hrt2_pos.ne']; rw [hrt2_sq]; ring
    have h1t_pos : 0 < 1 / (2 * rt2) * t := by positivity
    nlinarith only [ht, ht_le_d₁, hd_sq, h1, h2, h1t_pos]
  have hnd_le_s : nd ≤ 1 / rt2 * s :=
    (hnd_le_t.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))).trans_eq
      (by field_simp [hrt2_pos.ne'])
  have hperp_sq : (nd + nw) ^ 2 ≤ ((1 / rt2 + 1) * s) ^ 2 := by
    have hsum_le : nd + nw ≤ (1 / rt2 + 1) * s := by linarith
    nlinarith only [hnw, hnd, hsum_le]
  have hc_gt_one : 1 < 3 / (2 * rt2) := (one_lt_div (by positivity)).mpr h2rt2_lt_3
  have hd₁w₁_upper : d₁ - w₁ ≤ (3 / rt2 - 1) * s :=
    calc d₁ - w₁ ≤ (3 / (2 * rt2) - 1) * t + (t - w₁) := by linarith
      _ ≤ (3 / (2 * rt2) - 1) * (2 * s) + s :=
          add_le_add (mul_le_mul_of_nonneg_left ht_le (by linarith)) htw₁_le
      _ = (3 / rt2 - 1) * s := by field_simp [hrt2_pos.ne']; ring
  have hd₁w₁_lower : -((3 / rt2 - 1) * s) ≤ d₁ - w₁ := by
    have h2_lt : 2 < 3 / rt2 := (lt_div_iff₀ hrt2_pos).mpr (by linarith)
    nlinarith only [hs, h2_lt, ht, ht_le_d₁, hw₁_le]
  have hlong_sq : (d₁ - w₁) ^ 2 ≤ ((3 / rt2 - 1) * s) ^ 2 := by
    nlinarith only [hd₁w₁_upper, hd₁w₁_lower]
  have hcoeff_eq : (3 / rt2 - 1) ^ 2 + (1 / rt2 + 1) ^ 2 = 7 - 2 * rt2 := by
    field_simp [hrt2_pos.ne']; linear_combination (2 * rt2 - 5) * hrt2_sq
  have hcoeff_le : (3 / rt2 - 1) ^ 2 + (1 / rt2 + 1) ^ 2 ≤ 25 / 4 := by linarith
  calc (d₁ - w₁) ^ 2 + (nd + nw) ^ 2
      ≤ ((3 / rt2 - 1) * s) ^ 2 + ((1 / rt2 + 1) * s) ^ 2 := add_le_add hlong_sq hperp_sq
    _ = ((3 / rt2 - 1) ^ 2 + (1 / rt2 + 1) ^ 2) * s ^ 2 := by ring
    _ ≤ 25 / 4 * s ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg s)
    _ = ((5 / 2 : ℝ) * s) ^ 2 := by ring

section HilbertBallIntersections

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma inner_ortho_proj_sub {e y : X} (he : ‖e‖ = 1) :
    inner ℝ e (y - inner ℝ e y • e) = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring

private lemma pythagoras_unit {e z : X} (he : ‖e‖ = 1) (hez : inner ℝ e z = 0) (c : ℝ) :
    ‖c • e + z‖ ^ 2 = c ^ 2 + ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_left, hez]
  ring

private lemma ortho_decomp_sq {e y : X} (he : ‖e‖ = 1) (c : ℝ) :
    inner ℝ e y ^ 2 + ‖y - inner ℝ e y • e‖ ^ 2 = ‖y‖ ^ 2 ∧
      (c - inner ℝ e y) ^ 2 + ‖y - inner ℝ e y • e‖ ^ 2 = ‖c • e - y‖ ^ 2 := by
  have ho := inner_ortho_proj_sub he (y := y)
  have hon : inner ℝ e (-(y - inner ℝ e y • e)) = 0 := by rw [inner_neg_right, ho, neg_zero]
  have h1 := pythagoras_unit he ho (inner ℝ e y)
  have h2 := pythagoras_unit he hon (c - inner ℝ e y)
  rw [show inner ℝ e y • e + (y - inner ℝ e y • e) = y by abel] at h1
  rw [show (c - inner ℝ e y) • e + -(y - inner ℝ e y • e) = c • e - y by
    rw [sub_smul]; abel, norm_neg] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- Euclidean/Hilbert convex-ball neighborhood inclusion (Theorem 2.3, Eq. (2.7),
Eq. (2.9)) in every real inner product space of arbitrary dimension. -/
theorem inter_add_closedBall_subset_hilbert {C : Set X} (hC : Convex ℝ C)
    (a : X) {r s L : ℝ} (hr : 0 ≤ r) (hCr : (C ∩ Metric.closedBall a r).Nonempty)
    (hs : 0 < s) (hL : 1 < L) :
    (C + Metric.closedBall (0 : X) s) ∩ Metric.closedBall a (L * r + s) ⊆
      (C ∩ Metric.closedBall a (L * r)) +
        Metric.closedBall (0 : X) (hilbertBallInterFactor L * s) := by
  refine (inter_add_closedBall_subset_modulusOfSquareness hC a hr hCr hs hL).trans
    (Set.add_subset_add_left (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right ?_ hs.le)))
  have hξ := modulusOfSquareness_le_hilbertSquarenessBound X (by positivity)
    ((div_lt_one (by linarith)).mpr hL)
  linarith [one_add_two_mul_hilbertSquarenessBound_inv hL]

/-- Sharp Euclidean/Hilbert convex-ball neighborhood inclusion at `L = 3` (Theorem 2.3,
Eq. (2.7), Eq. (2.9)): in every real inner product space of arbitrary dimension,
orthogonal decomposition along the radial direction improves the dilation factor at `L = 3` from
$\theta(3) = 1 + 3 / \sqrt{2}$ to $5 / 2$. -/
theorem inter_add_closedBall_subset_hilbert_three {C : Set X} (hC : Convex ℝ C)
    (a : X) {r s : ℝ} (hr : 0 ≤ r) (hCr : (C ∩ Metric.closedBall a r).Nonempty)
    (hs : 0 < s) :
    (C + Metric.closedBall (0 : X) s) ∩ Metric.closedBall a (3 * r + s) ⊆
      (C ∩ Metric.closedBall a (3 * r)) + Metric.closedBall (0 : X) ((5 / 2 : ℝ) * s) := by
  intro z ⟨hz_sum, hz_ball⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · obtain ⟨w, hwC, hw0⟩ := hCr
    obtain rfl : w = a := dist_le_zero.mp (Metric.mem_closedBall.mp hw0)
    refine Set.mem_add.mpr ⟨w, ⟨hwC, by simp⟩, z - w, ?_, by abel⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (by simpa using Metric.mem_closedBall.mp hz_ball : dist z w ≤ s).trans (by linarith)
  · obtain ⟨v, hvC, b, hb, rfl⟩ := Set.mem_add.mp hz_sum
    have hb_norm : ‖b‖ ≤ s := by simpa using Metric.mem_closedBall.mp hb
    by_cases hva : ‖v - a‖ ≤ 3 * r
    · refine Set.mem_add.mpr
        ⟨v, ⟨hvC, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩, b, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hb_norm.trans (by linarith)
    · push Not at hva
      let R : ℝ := 3 * r
      have hR_pos : 0 < R := by dsimp [R]; positivity
      let u : X := v - a
      have hu_gt : R < ‖u‖ := hva
      have hu_pos : 0 < ‖u‖ := lt_trans hR_pos hu_gt
      let t : ℝ := ‖u‖ - R
      have ht_pos : 0 < t := by dsimp [t]; linarith
      obtain ⟨v', hv'C, hv'a⟩ := hCr
      have hv'_R3 : ‖v' - a‖ ≤ R / 3 := by
        dsimp [R]; rw [mul_div_cancel_left₀ r (by norm_num), ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hv'a
      obtain ⟨vtilde, hvtildeC, hvtilde_norm, hvv_norm⟩ :=
        exists_mem_convex_norm_sub_eq_and_norm_sub_le hC hvC hv'C hR_pos (by norm_num)
          hu_gt hv'_R3
      let d : X := v - vtilde
      have hd_norm : ‖d‖ ≤ 3 / (2 * Real.sqrt 2) * t := by
        have hξ : modulusOfSquareness X (1 / 3) ≤ 3 / (2 * Real.sqrt 2) :=
          (modulusOfSquareness_le_hilbertSquarenessBound X (by norm_num) (by norm_num)).trans_eq
            hilbertSquarenessBound_one_third
        exact hvv_norm.trans (mul_le_mul_of_nonneg_right hξ ht_pos.le)
      let e : X := ‖u‖⁻¹ • u
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have hu_eq : u = (R + t) • e := by
        dsimp [e, t]; rw [smul_smul, add_sub_cancel, mul_inv_cancel₀ hu_pos.ne', one_smul]
      let w : X := -b
      let w₁ : ℝ := inner ℝ e w
      let wp : X := w - w₁ • e
      obtain ⟨hw_pyth, huw_pyth⟩ := ortho_decomp_sq he_norm (R + t) (y := w)
      have hw_sq : w₁ ^ 2 + ‖wp‖ ^ 2 ≤ s ^ 2 := by
        have hw_le : ‖w‖ ≤ s := by dsimp [w]; rwa [norm_neg]
        change w₁ ^ 2 + ‖wp‖ ^ 2 = ‖w‖ ^ 2 at hw_pyth
        nlinarith only [hw_pyth, hw_le, norm_nonneg w]
      have huw_sq : (R + t - w₁) ^ 2 + ‖wp‖ ^ 2 ≤ (R + s) ^ 2 := by
        have huw_eq : (R + t) • e - w = v + b - a := by rw [← hu_eq]; dsimp [u, w]; abel
        have hza : ‖v + b - a‖ ≤ R + s := dist_eq_norm (v + b) a ▸ Metric.mem_closedBall.mp hz_ball
        change (R + t - w₁) ^ 2 + ‖wp‖ ^ 2 = ‖(R + t) • e - w‖ ^ 2 at huw_pyth
        rw [huw_eq] at huw_pyth
        nlinarith only [huw_pyth, hza, norm_nonneg (v + b - a)]
      let d₁ : ℝ := inner ℝ e d
      let dp : X := d - d₁ • e
      obtain ⟨hd_pyth, hud_pyth⟩ := ortho_decomp_sq he_norm (R + t) (y := d)
      have hd_sq : d₁ ^ 2 + ‖dp‖ ^ 2 ≤ (3 / (2 * Real.sqrt 2) * t) ^ 2 := by
        change d₁ ^ 2 + ‖dp‖ ^ 2 = ‖d‖ ^ 2 at hd_pyth
        nlinarith only [hd_pyth, hd_norm, norm_nonneg d]
      have hud_sq : (R + t - d₁) ^ 2 + ‖dp‖ ^ 2 = R ^ 2 := by
        have hud_eq : (R + t) • e - d = vtilde - a := by rw [← hu_eq]; dsimp [u, d]; abel
        change (R + t - d₁) ^ 2 + ‖dp‖ ^ 2 = ‖(R + t) • e - d‖ ^ 2 at hud_pyth
        rw [hud_eq, hvtilde_norm] at hud_pyth; exact hud_pyth
      have hcoord := hilbert_three_coord_sq_le hR_pos hs ht_pos (norm_nonneg wp) (norm_nonneg dp)
        hw_sq huw_sq hd_sq hud_sq
      have hzv_sq : ‖v + b - vtilde‖ ^ 2 ≤ ((5 / 2 : ℝ) * s) ^ 2 := by
        have hdecomp : (d₁ - w₁) • e + (dp - wp) = v + b - vtilde := by
          dsimp [dp, wp, d, w]; rw [sub_smul]; abel
        have hortho_diff : inner ℝ e (dp - wp) = 0 := by
          rw [inner_sub_right, inner_ortho_proj_sub he_norm, inner_ortho_proj_sub he_norm, sub_self]
        have h1 : ‖v + b - vtilde‖ ^ 2 = (d₁ - w₁) ^ 2 + ‖dp - wp‖ ^ 2 := by
          rw [← hdecomp, pythagoras_unit he_norm hortho_diff (d₁ - w₁)]
        have htri : ‖dp - wp‖ ≤ ‖dp‖ + ‖wp‖ := norm_sub_le dp wp
        nlinarith only [h1, htri, hcoord, norm_nonneg (dp - wp)]
      refine Set.mem_add.mpr ⟨vtilde, ⟨hvtildeC, Metric.mem_closedBall.mpr
        (dist_eq_norm vtilde a ▸ hvtilde_norm.le)⟩, v + b - vtilde, ?_, by abel⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h5s : 0 ≤ (5 / 2 : ℝ) * s := by positivity
      nlinarith only [hzv_sq, h5s, norm_nonneg (v + b - vtilde)]

end HilbertBallIntersections

/-! ### 4. Sharpness of `C ∩ B(a, r) ≠ ∅` in $\ell_\infty^2$ (Section 2 Remark) -/

/-- Sharpness of the nonemptiness hypothesis $C \cap B_X(a, r) \ne \emptyset$ in
`Papers.arxiv_2102_07609.inter_add_closedBall_subset_banach`: on $X = \ell_\infty^2$ at $L = 2$
($\theta(2) = 7$), there exist $a \in X$, $r > 0$, $s > 0$, and a closed convex half-plane
$C \subseteq X$ with $C \cap B_X(a, r) = \emptyset$ and $C \cap B_X(a, 2 r) \ne \emptyset$ for
which the inclusion
$(C + s B_X) \cap B_X(a, 2 r + s) \subseteq (C \cap B_X(a, 2 r)) + \theta(2) s B_X$ fails. -/
theorem not_inter_add_closedBall_subset_without_nonempty_piLp_top :
    ∃ (a : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) (r s : ℝ) (C : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ))),
      0 < r ∧ 0 < s ∧ IsClosed C ∧ Convex ℝ C ∧
      C ∩ Metric.closedBall a r = ∅ ∧
      (C ∩ Metric.closedBall a (2 * r)).Nonempty ∧
      ¬ ((C + Metric.closedBall (0 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) s) ∩
          Metric.closedBall a (2 * r + s) ⊆
        (C ∩ Metric.closedBall a (2 * r)) +
          Metric.closedBall (0 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) (banachBallInterFactor 2 * s)) := by
  let C : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
    {p | 20 + (1 / 20 : ℝ) * (20 - p.ofLp 0) ≤ p.ofLp 1}
  refine ⟨0, 10, 1, C, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont0 : Continuous (fun p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦ p.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp ∞ _)
    exact isClosed_le (by fun_prop) ((continuous_apply 1).comp (PiLp.continuous_ofLp ∞ _))
  · intro p hp q hq u v hu hv huv
    simp only [C, Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hp hq ⊢; nlinarith
  · ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpC hp_ball
    rw [Metric.mem_closedBall, dist_zero_right, ← PiLp.norm_ofLp,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)] at hp_ball
    have hp0 : p.ofLp 0 ≤ 10 := (le_abs_self _).trans (by simpa using hp_ball 0)
    have hp1 : p.ofLp 1 ≤ 10 := (le_abs_self _).trans (by simpa using hp_ball 1)
    simp only [C, Set.mem_ofPred_eq] at hpC; linarith
  · refine ⟨WithLp.toLp ∞ ![20, 20], by norm_num [C], ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_toLp,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10)]
    intro i; fin_cases i <;> norm_num
  · intro hsub
    let z : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![0, 21]
    have hz_lhs : z ∈ (C + Metric.closedBall 0 1) ∩ Metric.closedBall 0 (2 * 10 + 1) := by
      refine ⟨Set.mem_add.mpr ⟨z, by norm_num [z, C], 0,
        Metric.mem_closedBall_self (by norm_num), add_zero z⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_toLp,
        pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 + 1)]
      intro i; fin_cases i <;> norm_num
    obtain ⟨q, ⟨hqC, hq_ball⟩, w, hw_ball, hqw_eq⟩ := Set.mem_add.mp (hsub hz_lhs)
    have hθ : banachBallInterFactor 2 * 1 = 7 := by rw [banachBallInterFactor_def]; norm_num
    rw [Metric.mem_closedBall, dist_zero_right, ← PiLp.norm_ofLp,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10)] at hq_ball
    rw [hθ, Metric.mem_closedBall, dist_zero_right, ← PiLp.norm_ofLp,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 7)] at hw_ball
    have hq1 : q.ofLp 1 ≤ 2 * 10 := (le_abs_self _).trans (by simpa using hq_ball 1)
    have hw0 : -7 ≤ w.ofLp 0 := neg_le_of_abs_le (by simpa using hw_ball 0)
    have hz0 : q.ofLp 0 + w.ofLp 0 = 0 := by
      simpa [z] using congrArg (fun p : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) ↦ p.ofLp 0) hqw_eq
    simp only [C, Set.mem_ofPred_eq] at hqC; linarith

end

end Papers.arxiv_2102_07609
