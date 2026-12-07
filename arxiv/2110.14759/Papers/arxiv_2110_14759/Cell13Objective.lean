module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14759.ConvergenceBasic
public import Papers.arxiv_2110_14759.Cell13Curve

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import PaperLib.Analysis.Convex.SemiConcave
import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence

/-!
# Smooth `C^{1,1}` Objective for the Theorem 1 Cell (1, 3) Asymptotic Counterexample

Constructs the 3D `C^{1,1}` `cell13Lf`-semi-concave objective `cell13F`, its gradient `cell13Gradf`,
and the box indicator regularizer `cell13G = charIndicator [-1, 1]^3` (`σ_g = 0`) on
`E3 = EuclideanSpace ℝ (Fin 3)`, together with `isGFWAssumptions_cell13` and exact gradient
evaluations on the fractal critical arc `K0`, the top vertical segment `Ktop`, the side barrier
`K1`, the bottom segment `K2`, and the top transition bridge `{(t, 1/2, 1/2) | t ∈ ℝ}`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_14759

/-- Three-dimensional Euclidean space `ℝ³` for the Theorem 1 Cell `(1, 3)` counterexample. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a vector in `E3` from three real coordinates. -/
@[expose]
def vec3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

/-- Definitional unfolding of `vec3`. -/
theorem vec3_def (a b c : ℝ) : vec3 a b c = WithLp.toLp 2 ![a, b, c] := rfl

@[simp]
lemma vec3_apply_0 (a b c : ℝ) : vec3 a b c 0 = a := by unfold vec3; rfl

@[simp]
lemma vec3_apply_1 (a b c : ℝ) : vec3 a b c 1 = b := by unfold vec3; rfl

@[simp]
lemma vec3_apply_2 (a b c : ℝ) : vec3 a b c 2 = c := by unfold vec3; rfl

private def embedCoord (v : Fin 3 → ℝ) : E3 :=
  vec3 (v 0 / 2) (v 1 / 2) (v 2 / 2 - 1 / 2)

private lemma embedCoord_apply_0 (v : Fin 3 → ℝ) : embedCoord v 0 = v 0 / 2 := by
  unfold embedCoord; simp

private lemma embedCoord_apply_1 (v : Fin 3 → ℝ) : embedCoord v 1 = v 1 / 2 := by
  unfold embedCoord; simp

private lemma embedCoord_apply_2 (v : Fin 3 → ℝ) : embedCoord v 2 = v 2 / 2 - 1 / 2 := by
  unfold embedCoord; simp

private lemma continuous_embedCoord : Continuous embedCoord := by
  refine PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun d ↦ ?_)
  fin_cases d <;> dsimp [vec3] <;> fun_prop

private lemma embedCoord_inj {v v' : Fin 3 → ℝ} (h : embedCoord v = embedCoord v') : v = v' := by
  have h0 : v 0 = v' 0 := by
    have := congrFun (congrArg (fun z : E3 ↦ (z : Fin 3 → ℝ)) h) 0
    simp only [embedCoord_apply_0] at this; linarith
  have h1 : v 1 = v' 1 := by
    have := congrFun (congrArg (fun z : E3 ↦ (z : Fin 3 → ℝ)) h) 1
    simp only [embedCoord_apply_1] at this; linarith
  have h2 : v 2 = v' 2 := by
    have := congrFun (congrArg (fun z : E3 ↦ (z : Fin 3 → ℝ)) h) 2
    simp only [embedCoord_apply_2] at this; linarith
  ext d; fin_cases d <;> first | exact h0 | exact h1 | exact h2

/-- Embedding of the self-similar Cantor-space curve `curvePhi` into `[0, 1/2]^2 × [-1/2, 0]`. -/
def embedCurve (w : ℕ → Fin 95) : E3 := embedCoord (curvePhi w)

@[simp]
lemma embedCurve_apply_0 (w : ℕ → Fin 95) : embedCurve w 0 = curvePhi w 0 / 2 := by
  unfold embedCurve; exact embedCoord_apply_0 _

@[simp]
lemma embedCurve_apply_1 (w : ℕ → Fin 95) : embedCurve w 1 = curvePhi w 1 / 2 := by
  unfold embedCurve; exact embedCoord_apply_1 _

@[simp]
lemma embedCurve_apply_2 (w : ℕ → Fin 95) : embedCurve w 2 = curvePhi w 2 / 2 - 1 / 2 := by
  unfold embedCurve; exact embedCoord_apply_2 _

private def K0 : Set E3 := Set.range embedCurve

private def Ktop : Set E3 := (fun z : ℝ ↦ vec3 (1 / 2) (1 / 2) z) '' Set.Icc 0 (1 / 2)

/-- Side barrier union `K1 ⊆ {-1/2} × [0, 1/2] × [-1/2, 1/2]` on which `f1 = 0` and `∇f1 = 0`. -/
def K1 : Set E3 :=
  ((fun z : ℝ ↦ vec3 (-1 / 2) 0 z) '' Set.Icc (-1 / 2) (1 / 2)) ∪
    ((fun y : ℝ ↦ vec3 (-1 / 2) y (1 / 2)) '' Set.Icc 0 (1 / 2))

lemma mem_K1_vert {z : ℝ} (hz : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    vec3 (-1 / 2) 0 z ∈ K1 :=
  Or.inl ⟨z, hz, rfl⟩

lemma mem_K1_horiz {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    vec3 (-1 / 2) y (1 / 2) ∈ K1 :=
  Or.inr ⟨y, hy, rfl⟩

private def K2 : Set E3 := (fun t : ℝ ↦ vec3 (-t) 0 (-1 / 2)) '' Set.Icc 0 (1 / 2)

/-- Compact union `K = K0 ∪ Ktop ∪ K1 ∪ K2 ⊆ [-1/2, 1/2]^3` where `∇f₁ = 0`. -/
def critSetK : Set E3 := K0 ∪ Ktop ∪ K1 ∪ K2

private lemma isCompact_K0 : IsCompact K0 :=
  isCompact_range (continuous_embedCoord.comp continuous_curvePhi')

private lemma isCompact_Ktop : IsCompact Ktop :=
  isCompact_Icc.image (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun d ↦ by
    fin_cases d <;> dsimp <;> fun_prop))

private lemma isCompact_K1 : IsCompact K1 :=
  (isCompact_Icc.image (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun d ↦ by
    fin_cases d <;> dsimp <;> fun_prop))).union
    (isCompact_Icc.image (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun d ↦ by
      fin_cases d <;> dsimp <;> fun_prop)))

private lemma isCompact_K2 : IsCompact K2 :=
  isCompact_Icc.image (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun d ↦ by
    fin_cases d <;> dsimp <;> fun_prop))

private lemma isCompact_critSetK : IsCompact critSetK :=
  ((isCompact_K0.union isCompact_Ktop).union isCompact_K1).union isCompact_K2

private lemma nonempty_critSetK : critSetK.Nonempty :=
  ⟨vec3 0 0 (-1 / 2), Or.inr ⟨0, left_mem_Icc.2 (by norm_num), by simp [vec3]⟩⟩

private noncomputable def fK (x : E3) : ℝ :=
  @dite ℝ (x ∈ K0) (Classical.propDecidable _) (fun h ↦ streamVal h.choose)
    (fun _ ↦ @ite ℝ (x ∈ Ktop) (Classical.propDecidable _) 1 0)

private lemma fK_embedCurve (w : ℕ → Fin 95) : fK (embedCurve w) = streamVal w := by
  have hx : embedCurve w ∈ K0 := ⟨w, rfl⟩
  unfold fK
  rw [dite_eq_left hx]
  exact streamVal_eq_of_curvePhi_eq (embedCoord_inj hx.choose_spec)

private lemma fK_mem_Ktop {x : E3} (hx : x ∈ Ktop) : fK x = 1 := by
  rcases hx with ⟨z, hz, rfl⟩
  by_cases h0 : vec3 (1 / 2) (1 / 2) z ∈ K0
  · obtain ⟨w, hw⟩ := h0
    have hw2 : curvePhi w 2 / 2 - 1 / 2 = z := by
      have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) hw) 2
      simpa [embedCurve, embedCoord] using this
    have hz_le : z ≤ 0 := by linarith [curvePhi_le_one w 2]
    have hz0 : z = 0 := le_antisymm hz_le hz.1
    have hc0 : curvePhi w 0 = 1 := by
      have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) hw) 0
      simp only [embedCurve_apply_0, vec3_apply_0] at this; linarith
    have hc1 : curvePhi w 1 = 1 := by
      have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) hw) 1
      simp only [embedCurve_apply_1, vec3_apply_1] at this; linarith
    have hc2 : curvePhi w 2 = 1 := by linarith
    have hphi : curvePhi w = fun _ ↦ 1 := by
      ext d; fin_cases d <;> first | exact hc0 | exact hc1 | exact hc2
    have hlast : curvePhi w = curvePhi (fun _ ↦ ⟨94, by omega⟩) := by
      rw [hphi]; ext d; rw [curvePhi_last]
    dsimp only
    rw [← hw, fK_embedCurve, streamVal_eq_of_curvePhi_eq hlast, streamVal_last]
  · unfold fK
    rw [dite_eq_right h0, ite_eq_left ⟨z, hz, rfl⟩]

private lemma fK_mem_K1 {x : E3} (hx : x ∈ K1) : fK x = 0 := by
  have hk_prop : x 0 = -1 / 2 := by
    rcases hx with ⟨z, _, rfl⟩ | ⟨y, _, rfl⟩ <;> simp
  have hnot0 : x ∉ K0 := by
    rintro ⟨w, hw⟩
    have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) hw) 0
    simp only [embedCurve_apply_0] at this
    linarith [curvePhi_nonneg w 0, hk_prop]
  have hnotTop : x ∉ Ktop := by
    rintro ⟨z', _, h⟩
    have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) h) 0
    simp only [vec3_apply_0] at this; linarith [hk_prop]
  unfold fK
  rw [dite_eq_right hnot0, ite_eq_right hnotTop]

private lemma fK_mem_K2 {x : E3} (hx : x ∈ K2) : fK x = 0 := by
  rcases hx with ⟨t, ht, rfl⟩
  by_cases h0 : vec3 (-t) 0 (-1 / 2) ∈ K0
  · obtain ⟨w, hw⟩ := h0
    have hw0 := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) hw) 0
    simp only [embedCurve_apply_0, vec3_apply_0] at hw0
    have ht0 : t = 0 := by linarith [ht.1, curvePhi_nonneg w 0]
    have hc0 : curvePhi w 0 = 0 := by linarith
    have hc1 : curvePhi w 1 = 0 := by
      have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) hw) 1
      simp only [embedCurve_apply_1, vec3_apply_1] at this; linarith
    have hc2 : curvePhi w 2 = 0 := by
      have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) hw) 2
      simp only [embedCurve_apply_2, vec3_apply_2] at this; linarith
    have hphi : curvePhi w = fun _ ↦ 0 := by
      ext d; fin_cases d <;> first | exact hc0 | exact hc1 | exact hc2
    have hzero : curvePhi w = curvePhi (fun _ ↦ 0) := by
      rw [hphi]; ext d; rw [curvePhi_zero]
    dsimp only
    rw [← hw, fK_embedCurve, streamVal_eq_of_curvePhi_eq hzero, streamVal_zero]
  · have hnotTop : vec3 (-t) 0 (-1 / 2) ∉ Ktop := by
      rintro ⟨z', hz', h⟩
      have := congrFun (congrArg (fun y : E3 ↦ (y : Fin 3 → ℝ)) h) 0
      simp only [vec3_apply_0] at this; linarith [ht.1]
    unfold fK
    rw [dite_eq_right h0, ite_eq_right hnotTop]

private lemma fK_nonneg (x : E3) : 0 ≤ fK x := by
  by_cases h0 : x ∈ K0
  · unfold fK; rw [dite_eq_left h0]; exact streamVal_nonneg _
  · by_cases htop : x ∈ Ktop
    · unfold fK; rw [dite_eq_right h0, ite_eq_left htop]; exact zero_le_one
    · unfold fK; rw [dite_eq_right h0, ite_eq_right htop]

private lemma fK_le_one (x : E3) : fK x ≤ 1 := by
  by_cases h0 : x ∈ K0
  · unfold fK; rw [dite_eq_left h0]; exact streamVal_le_one _
  · by_cases htop : x ∈ Ktop
    · unfold fK; rw [dite_eq_right h0, ite_eq_left htop]
    · unfold fK; rw [dite_eq_right h0, ite_eq_right htop]; exact zero_le_one

private lemma norm_sq_E3 (x y : E3) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [PiLp.sub_apply]

private abbrev C_whitney : ℝ := 26244

private lemma norm_le_one_of_mem_critSetK {y : E3} (hy : y ∈ critSetK) : ‖y‖ ≤ 1 := by
  have hcoord : |y 0| ≤ 1 / 2 ∧ |y 1| ≤ 1 / 2 ∧ |y 2| ≤ 1 / 2 := by
    rcases hy with ((⟨w, rfl⟩ | ⟨z, hz, rfl⟩) | (⟨z, hz, rfl⟩ | ⟨y', hy', rfl⟩)) | ⟨t, ht, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp only [embedCurve_apply_0]
        exact abs_le.2 ⟨by linarith [curvePhi_nonneg w 0], by linarith [curvePhi_le_one w 0]⟩
      · simp only [embedCurve_apply_1]
        exact abs_le.2 ⟨by linarith [curvePhi_nonneg w 1], by linarith [curvePhi_le_one w 1]⟩
      · simp only [embedCurve_apply_2]
        exact abs_le.2 ⟨by linarith [curvePhi_nonneg w 2], by linarith [curvePhi_le_one w 2]⟩
    · simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]
      refine ⟨by norm_num, by norm_num, abs_le.2 ⟨by linarith [hz.1], hz.2⟩⟩
    · simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]
      refine ⟨by norm_num, by norm_num, abs_le.2 ⟨by linarith [hz.1], hz.2⟩⟩
    · simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]
      refine ⟨by norm_num, abs_le.2 ⟨by linarith [hy'.1], hy'.2⟩, by norm_num⟩
    · simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]
      refine ⟨abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
        by norm_num, by norm_num⟩
  have hsq : ‖y‖ ^ 2 ≤ 1 := by
    have hsub : ‖y - 0‖ ^ 2 ≤ 1 := by
      rw [norm_sq_E3]
      simp only [PiLp.zero_apply, sub_zero]
      have h0 : (y 0) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hcoord.1]
      have h1 : (y 1) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hcoord.2.1]
      have h2 : (y 2) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hcoord.2.2]
      linarith
    simpa using hsub
  nlinarith [norm_nonneg y]

private lemma abs_fK_sub_le (x y : E3) (hx : x ∈ critSetK) (hy : y ∈ critSetK) :
    |fK x - fK y| ≤ C_whitney * ‖x - y‖ ^ 2 := by
  have hK0_K0 : ∀ w w', |fK (embedCurve w) - fK (embedCurve w')| ≤
      C_whitney * ‖embedCurve w - embedCurve w'‖ ^ 2 := fun w w' ↦ by
    rw [fK_embedCurve, fK_embedCurve]
    have h1 := abs_streamVal_sub_le_sq_curvePhi w w'
    have h2 : ‖embedCurve w - embedCurve w'‖ ^ 2 =
        (∑ d : Fin 3, (curvePhi w d - curvePhi w' d) ^ 2) / 4 := by
      rw [norm_sq_E3, Fin.sum_univ_three]
      simp only [embedCurve_apply_0, embedCurve_apply_1, embedCurve_apply_2]
      ring
    rw [h2]; linarith
  have hK0_Ktop : ∀ w z, z ∈ Set.Icc (0 : ℝ) (1 / 2) →
      |fK (embedCurve w) - fK (vec3 (1 / 2) (1 / 2) z)| ≤
        C_whitney * ‖embedCurve w - vec3 (1 / 2) (1 / 2) z‖ ^ 2 := fun w z hz ↦ by
    have hc0 : embedCurve (fun _ ↦ ⟨94, by omega⟩) 0 = 1 / 2 := by
      rw [embedCurve_apply_0, curvePhi_last]
    have hc1 : embedCurve (fun _ ↦ ⟨94, by omega⟩) 1 = 1 / 2 := by
      rw [embedCurve_apply_1, curvePhi_last]
    have hc2 : embedCurve (fun _ ↦ ⟨94, by omega⟩) 2 = 0 := by
      rw [embedCurve_apply_2, curvePhi_last]; norm_num
    have hlast : embedCurve (fun _ ↦ ⟨94, by omega⟩) = vec3 (1 / 2) (1 / 2) 0 := by
      ext d; fin_cases d
      · simpa using hc0
      · simpa using hc1
      · simpa using hc2
    have hk_top : fK (vec3 (1 / 2) (1 / 2) z) = 1 := fK_mem_Ktop ⟨z, hz, rfl⟩
    have hk_top0 : fK (vec3 (1 / 2) (1 / 2) 0) = 1 :=
      fK_mem_Ktop ⟨0, left_mem_Icc.2 (by norm_num), rfl⟩
    have hle := hK0_K0 w (fun _ ↦ ⟨94, by omega⟩)
    rw [hlast, hk_top0] at hle
    rw [hk_top]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [norm_sq_E3, norm_sq_E3]
    simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2, embedCurve_apply_0, embedCurve_apply_1,
      embedCurve_apply_2]
    have hz0 : 0 ≤ z := hz.1
    have hc : curvePhi w 2 / 2 - 1 / 2 ≤ 0 := by linarith [curvePhi_le_one w 2]
    nlinarith
  have hK0_K2 : ∀ w t, t ∈ Set.Icc (0 : ℝ) (1 / 2) →
      |fK (embedCurve w) - fK (vec3 (-t) 0 (-1 / 2))| ≤
        C_whitney * ‖embedCurve w - vec3 (-t) 0 (-1 / 2)‖ ^ 2 := fun w t ht ↦ by
    have hc0 : embedCurve (fun _ ↦ 0) 0 = 0 := by rw [embedCurve_apply_0, curvePhi_zero]; norm_num
    have hc1 : embedCurve (fun _ ↦ 0) 1 = 0 := by rw [embedCurve_apply_1, curvePhi_zero]; norm_num
    have hc2 : embedCurve (fun _ ↦ 0) 2 = -1 / 2 := by
      rw [embedCurve_apply_2, curvePhi_zero]; norm_num
    have hzero : embedCurve (fun _ ↦ 0) = vec3 0 0 (-1 / 2) := by
      ext d; fin_cases d
      · simpa using hc0
      · simpa using hc1
      · simpa using hc2
    have hk_2 : fK (vec3 (-t) 0 (-1 / 2)) = 0 := fK_mem_K2 ⟨t, ht, rfl⟩
    have hk_20 : fK (vec3 0 0 (-1 / 2)) = 0 := by
      simpa using fK_mem_K2 (⟨0, left_mem_Icc.2 (by norm_num), by simp⟩ : vec3 0 0 (-1 / 2) ∈ K2)
    have hle := hK0_K0 w (fun _ ↦ 0)
    rw [hzero, hk_20] at hle
    rw [hk_2]
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [norm_sq_E3, norm_sq_E3]
    simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2, embedCurve_apply_0, embedCurve_apply_1,
      embedCurve_apply_2]
    have ht0 : 0 ≤ t := ht.1
    have hc : 0 ≤ curvePhi w 0 / 2 := by linarith [curvePhi_nonneg w 0]
    nlinarith
  have h_half_bd : ∀ a b : E3, 1 / 2 ≤ ‖a - b‖ → |fK a - fK b| ≤ C_whitney * ‖a - b‖ ^ 2 :=
    fun a b hdist ↦ by
      have h1 : |fK a - fK b| ≤ 1 :=
        abs_le.2 ⟨by linarith [fK_nonneg a, fK_le_one b], by linarith [fK_le_one a, fK_nonneg b]⟩
      have hsq : 1 / 4 ≤ ‖a - b‖ ^ 2 := by nlinarith
      nlinarith
  have hx0_nonneg : ∀ a ∈ K0 ∪ Ktop, 0 ≤ a 0 := by
    rintro a (⟨w, rfl⟩ | ⟨z, _, rfl⟩)
    · simp only [embedCurve_apply_0]; linarith [curvePhi_nonneg w 0]
    · simp only [vec3_apply_0]; norm_num
  have h_one_side : ∀ a b, a ∈ K0 ∪ Ktop → b ∈ K1 ∪ K2 →
      |fK a - fK b| ≤ C_whitney * ‖a - b‖ ^ 2 := fun a b ha hb ↦ by
    rcases hb with (⟨z, _, rfl⟩ | ⟨y', _, rfl⟩) | ⟨t, ht, rfl⟩
    · refine h_half_bd a _ ?_
      have h0 : 1 / 2 ≤ |a 0 - (-1 / 2)| := by
        have := hx0_nonneg a ha
        rw [abs_of_nonneg (by linarith)]; linarith
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖a - vec3 (-1 / 2) 0 z‖ ^ 2 := by
        rw [norm_sq_E3, vec3_apply_0]
        nlinarith [sq_abs (a 0 - (-1 / 2)), sq_nonneg (a 1 - 0), sq_nonneg (a 2 - z)]
      nlinarith [norm_nonneg (a - vec3 (-1 / 2) 0 z)]
    · refine h_half_bd a _ ?_
      have h0 : 1 / 2 ≤ |a 0 - (-1 / 2)| := by
        have := hx0_nonneg a ha
        rw [abs_of_nonneg (by linarith)]; linarith
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖a - vec3 (-1 / 2) y' (1 / 2)‖ ^ 2 := by
        rw [norm_sq_E3, vec3_apply_0]
        nlinarith [sq_abs (a 0 - (-1 / 2)), sq_nonneg (a 1 - y'), sq_nonneg (a 2 - 1 / 2)]
      nlinarith [norm_nonneg (a - vec3 (-1 / 2) y' (1 / 2))]
    · rcases ha with ⟨w, rfl⟩ | ⟨z, hz, rfl⟩
      · exact hK0_K2 w t ht
      · refine h_half_bd _ _ ?_
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖vec3 (1 / 2) (1 / 2) z - vec3 (-t) 0 (-1 / 2)‖ ^ 2 := by
          rw [norm_sq_E3]; simp only [vec3_apply_0]; nlinarith [ht.1]
        nlinarith [norm_nonneg (vec3 (1 / 2) (1 / 2) z - vec3 (-t) 0 (-1 / 2))]
  rcases hx with ((⟨w, rfl⟩ | hx_top) | hx1) | hx2 <;>
    rcases hy with ((⟨w', rfl⟩ | hy_top) | hy1) | hy2
  · exact hK0_K0 w w'
  · rcases hy_top with ⟨z, hz, rfl⟩; exact hK0_Ktop w z hz
  · exact h_one_side _ _ (Or.inl ⟨w, rfl⟩) (Or.inl hy1)
  · exact h_one_side _ _ (Or.inl ⟨w, rfl⟩) (Or.inr hy2)
  · rcases hx_top with ⟨z, hz, rfl⟩; rw [abs_sub_comm, norm_sub_rev]; exact hK0_Ktop w' z hz
  · rw [fK_mem_Ktop hx_top, fK_mem_Ktop hy_top, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · exact h_one_side _ _ (Or.inr hx_top) (Or.inl hy1)
  · exact h_one_side _ _ (Or.inr hx_top) (Or.inr hy2)
  · rw [abs_sub_comm, norm_sub_rev]; exact h_one_side _ _ (Or.inl ⟨w', rfl⟩) (Or.inl hx1)
  · rw [abs_sub_comm, norm_sub_rev]; exact h_one_side _ _ (Or.inr hy_top) (Or.inl hx1)
  · rw [fK_mem_K1 hx1, fK_mem_K1 hy1, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · rw [fK_mem_K1 hx1, fK_mem_K2 hy2, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · rw [abs_sub_comm, norm_sub_rev]; exact h_one_side _ _ (Or.inl ⟨w', rfl⟩) (Or.inr hx2)
  · rw [abs_sub_comm, norm_sub_rev]; exact h_one_side _ _ (Or.inr hy_top) (Or.inr hx2)
  · rw [fK_mem_K2 hx2, fK_mem_K1 hy1, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · rw [fK_mem_K2 hx2, fK_mem_K2 hy2, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)

/-! ### Lasry–Lions `C^{1,1}` extension `f₁` of `fK` on `critSetK` -/

private noncomputable def h0 (x : E3) : ℝ :=
  ⨅ y : critSetK, (fK y.1 + 2 * C_whitney * ‖x - y.1‖ ^ 2)

private lemma h0_bddBelow (x : E3) :
    BddBelow (Set.range fun y : critSetK ↦ fK y.1 + 2 * C_whitney * ‖x - y.1‖ ^ 2) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; have := fK_nonneg y.1; positivity⟩

private lemma h0_le_add {y : E3} (hy : y ∈ critSetK) (x : E3) :
    h0 x ≤ fK y + 2 * C_whitney * ‖x - y‖ ^ 2 :=
  ciInf_le (h0_bddBelow x) ⟨y, hy⟩

private lemma h0_eq_fK {y : E3} (hy : y ∈ critSetK) : h0 y = fK y := by
  have : Nonempty critSetK := ⟨⟨y, hy⟩⟩
  refine le_antisymm ?_ (le_ciInf fun z ↦ ?_)
  · simpa using h0_le_add hy y
  · have hsub := abs_fK_sub_le y z.1 hy z.2
    have hle : fK y - fK z.1 ≤ C_whitney * ‖y - z.1‖ ^ 2 := (le_abs_self _).trans hsub
    have h2 : C_whitney * ‖y - z.1‖ ^ 2 ≤ 2 * C_whitney * ‖y - z.1‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y - z.1‖]
    linarith

private lemma continuous_h0 : Continuous h0 := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [Metric.continuousAt_iff]; intro ε hε
  let M : ℝ := 2 * C_whitney * (2 * ‖x₀‖ + 4)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq]
  have hx_dist : ‖x - x₀‖ < min 1 (ε / M) := by rwa [dist_eq_norm] at hx
  have hx1 : ‖x - x₀‖ < 1 := hx_dist.trans_le (min_le_left _ _)
  have hnorm_x : ‖x‖ ≤ ‖x₀‖ + 1 := by
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := by linarith
      _ = ‖x₀‖ + 1 := add_comm _ _
  have : Nonempty critSetK := ⟨⟨nonempty_critSetK.some, nonempty_critSetK.some_mem⟩⟩
  have hdiff_le : ∀ a b : E3, ‖a‖ ≤ ‖x₀‖ + 1 → ‖b‖ ≤ ‖x₀‖ + 1 →
      h0 a - h0 b ≤ M * ‖a - b‖ := fun a b ha hb ↦ by
    have hle_y : ∀ y : critSetK,
        h0 a - M * ‖a - b‖ ≤ fK y.1 + 2 * C_whitney * ‖b - y.1‖ ^ 2 := by
      intro y
      have hy1 : ‖y.1‖ ≤ 1 := norm_le_one_of_mem_critSetK y.2
      have ha_y : ‖a - y.1‖ ≤ ‖x₀‖ + 2 := (norm_sub_le a y.1).trans (by linarith)
      have hb_y : ‖b - y.1‖ ≤ ‖x₀‖ + 2 := (norm_sub_le b y.1).trans (by linarith)
      have hsq : ‖a - y.1‖ ^ 2 - ‖b - y.1‖ ^ 2 ≤ (2 * ‖x₀‖ + 4) * ‖a - b‖ := by
        have h1 : ‖a - y.1‖ - ‖b - y.1‖ ≤ ‖a - b‖ := by
          simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (a - y.1) (b - y.1)
        have h2 : ‖a - y.1‖ + ‖b - y.1‖ ≤ 2 * ‖x₀‖ + 4 := by linarith
        have h3 : (‖a - y.1‖ - ‖b - y.1‖) * (‖a - y.1‖ + ‖b - y.1‖) ≤
            ‖a - b‖ * (2 * ‖x₀‖ + 4) := by
          by_cases hneg : ‖a - y.1‖ - ‖b - y.1‖ ≤ 0
          · exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
          · exact mul_le_mul h1 h2 (by positivity) (by positivity)
        nlinarith
      have h0a := h0_le_add y.2 a
      have hC : 0 ≤ 2 * C_whitney := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq hC]
    have hci : h0 a - M * ‖a - b‖ ≤ h0 b := le_ciInf hle_y
    linarith
  have h1 := hdiff_le x x₀ hnorm_x (by linarith)
  have h2 := hdiff_le x₀ x (by linarith) hnorm_x
  rw [norm_sub_rev] at h2
  have hMeps : M * ‖x - x₀‖ < ε := by
    have := hx_dist.trans_le (min_le_right _ _)
    exact (lt_div_iff₀' hM_pos).1 this
  exact (abs_le.2 ⟨by linarith, by linarith⟩).trans_lt hMeps

private lemma weaklyConvex_neg_h0 : NonsmoothOptimization.IsWeaklyConvex (4 * C_whitney) (-h0) := by
  have : Nonempty critSetK := ⟨⟨nonempty_critSetK.some, nonempty_critSetK.some_mem⟩⟩
  have hwc : NonsmoothOptimization.IsWeaklyConcaveOn (4 * C_whitney) Set.univ h0 := by
    refine NonsmoothOptimization.IsWeaklyConcaveOn.iInf convex_univ (fun y ↦ ?_)
      (fun x _ ↦ h0_bddBelow x)
    rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
    let c0 : ℝ := -(fK y.1 + 2 * C_whitney * ‖y.1‖ ^ 2)
    have heq : (fun x : E3 ↦ -(fK y.1 + 2 * C_whitney * ‖x - y.1‖ ^ 2) +
          (4 * C_whitney / 2) * ‖x‖ ^ 2) =
        fun x : E3 ↦ c0 + (innerSL ℝ ((4 * C_whitney) • y.1)) x := by
      ext x
      rw [norm_sub_sq_real, innerSL_apply_apply, real_inner_smul_left, real_inner_comm x y.1]
      dsimp only [c0]
      ring
    rw [heq]
    refine (convexOn_const c0 convex_univ).add ?_
    exact ((innerSL ℝ ((4 * C_whitney) • y.1)).toLinearMap).convexOn convex_univ
  exact hwc

private noncomputable def rZero : E3 → EReal := VariationalAnalysis.charIndicator Set.univ

private lemma isClosedConvexProper_rZero : NonsmoothOptimization.IsClosedConvexProper rZero :=
  NonsmoothOptimization.isClosedConvexProper_charIndicator Set.univ_nonempty isClosed_univ
    convex_univ

private def γ0 : ℝ≥0 := ⟨1 / (8 * C_whitney), by positivity⟩

private lemma γ0_coe : (γ0 : ℝ) = 1 / (8 * C_whitney) := rfl

private lemma γ0_pos : (0 : ℝ≥0) < γ0 := by
  change (0 : ℝ) < (γ0 : ℝ); rw [γ0_coe]; positivity

private lemma threshold_pos : 0 < 1 - (4 * C_whitney) * (γ0 : ℝ) := by
  rw [γ0_coe]; norm_num

private noncomputable def f1 (x : E3) : ℝ :=
  -TauCeti.moreauEnvelope (NonsmoothOptimization.compositeObj (-h0) rZero) γ0 x

private noncomputable def gradf1 (x : E3) : E3 :=
  -((γ0 : ℝ)⁻¹ •
    (x - TauCeti.proximalMap (NonsmoothOptimization.compositeObj (-h0) rZero) γ0 x))

private lemma hasGradientAt_f1 (x : E3) : HasGradientAt f1 (gradf1 x) x := by
  have h := (NonsmoothOptimization.hasGradientAt_moreauEnvelope_compositeObj
    weaklyConvex_neg_h0 continuous_h0.neg.lowerSemicontinuous isClosedConvexProper_rZero
    γ0_pos threshold_pos x).neg
  change HasFDerivAt f1 ((InnerProductSpace.toDual ℝ E3) (gradf1 x)) x
  rw [gradf1, map_neg]
  exact h

private lemma lipschitzWith_gradf1 : LipschitzWith (8 * C_whitney).toNNReal gradf1 := by
  have hlip := NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_compositeObj
    weaklyConvex_neg_h0 continuous_h0.neg.lowerSemicontinuous isClosedConvexProper_rZero
    γ0_pos threshold_pos
  have hmax : max (γ0 : ℝ)⁻¹ (|4 * C_whitney| / (1 - 4 * C_whitney * (γ0 : ℝ))) =
      8 * C_whitney := by
    rw [γ0_coe]; norm_num
  rw [hmax] at hlip
  have hgrad_eq : gradf1 =
      fun x ↦ -(gradient
        (TauCeti.moreauEnvelope (NonsmoothOptimization.compositeObj (-h0) rZero) γ0) x) := by
    ext x
    rw [NonsmoothOptimization.gradient_moreauEnvelope_compositeObj
      weaklyConvex_neg_h0 continuous_h0.neg.lowerSemicontinuous isClosedConvexProper_rZero
      γ0_pos threshold_pos x]
    rfl
  rw [hgrad_eq]
  exact hlip.neg

private lemma f1_eq_on_critSetK {y : E3} (hy : y ∈ critSetK) :
    f1 y = fK y ∧ gradf1 y = 0 := by
  set F := NonsmoothOptimization.compositeObj (-h0) rZero
  set p := TauCeti.proximalMap F γ0 y
  have hdiv : (2 * (γ0 : ℝ))⁻¹ = 4 * C_whitney := by rw [γ0_coe]; norm_num
  have hcoef : (1 - (4 * C_whitney) * (γ0 : ℝ)) / (2 * (γ0 : ℝ)) = 2 * C_whitney := by
    rw [γ0_coe]; norm_num
  have heq := NonsmoothOptimization.moreauEnvelope_compositeObj_eq_add_div
    weaklyConvex_neg_h0 continuous_h0.neg.lowerSemicontinuous isClosedConvexProper_rZero
    γ0_pos threshold_pos y
  have hle_self := NonsmoothOptimization.moreauEnvelope_compositeObj_add_le_self
    weaklyConvex_neg_h0 continuous_h0.neg.lowerSemicontinuous isClosedConvexProper_rZero
    γ0_pos threshold_pos (by simp [rZero, VariationalAnalysis.charIndicator_of_mem] : rZero y ≠ ⊤)
  have hrp : rZero p = 0 := by simp [rZero, VariationalAnalysis.charIndicator_of_mem]
  have hry : rZero y = 0 := by simp [rZero, VariationalAnalysis.charIndicator_of_mem]
  have hp_le : h0 p ≤ fK y + 2 * C_whitney * ‖y - p‖ ^ 2 := by
    rw [norm_sub_rev]; exact h0_le_add hy p
  change -TauCeti.moreauEnvelope F γ0 y = fK y ∧ -((γ0 : ℝ)⁻¹ • (y - p)) = 0
  rw [show rZero (TauCeti.proximalMap (NonsmoothOptimization.compositeObj (-h0) rZero) γ0 y) = 0
      from hrp, EReal.toReal_zero, add_zero, div_eq_mul_inv, hdiv] at heq
  rw [hcoef, hry, EReal.toReal_zero, add_zero] at hle_self
  change TauCeti.moreauEnvelope F γ0 y = (-h0) p + ‖y - p‖ ^ 2 * (4 * C_whitney) at heq
  change TauCeti.moreauEnvelope F γ0 y + 2 * C_whitney * ‖y - p‖ ^ 2 ≤ (-h0) y at hle_self
  have hneg_p : (-h0) p = -h0 p := rfl
  have hneg_y : (-h0) y = -h0 y := rfl
  rw [hneg_p] at heq
  rw [hneg_y] at hle_self
  have h0y : h0 y = fK y := h0_eq_fK hy
  have hnorm_sq_le : 2 * C_whitney * ‖y - p‖ ^ 2 ≤ 0 := by
    have : TauCeti.moreauEnvelope F γ0 y ≥ -fK y + 2 * C_whitney * ‖y - p‖ ^ 2 := by linarith
    linarith
  have hnorm_sq_eq : ‖y - p‖ ^ 2 = 0 := by
    have hC : 0 < 2 * C_whitney := by positivity
    nlinarith [sq_nonneg ‖y - p‖]
  have hyp : y = p := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq_eq))
  constructor
  · linarith
  · rw [hyp, sub_self, smul_zero, neg_zero]

private lemma gradf1_norm_le_ball {x : E3} (hx : x ∈ Metric.ball (0 : E3) 3) :
    ‖gradf1 x‖ ≤ 32 * C_whitney := by
  let y₀ : E3 := vec3 0 0 (-1 / 2)
  have hy₀ : y₀ ∈ critSetK :=
    Or.inr ⟨0, left_mem_Icc.2 (by norm_num), by simp [y₀]⟩
  have hy₀_grad : gradf1 y₀ = 0 := (f1_eq_on_critSetK hy₀).2
  have hdist : ‖x - y₀‖ ≤ 4 := by
    have hx3 : ‖x‖ < 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy1 : ‖y₀‖ ≤ 1 := norm_le_one_of_mem_critSetK hy₀
    exact (norm_sub_le x y₀).trans (by linarith)
  have hlip := lipschitzWith_gradf1.norm_sub_le x y₀
  rw [hy₀_grad, sub_zero, Real.coe_toNNReal _ (by positivity)] at hlip
  nlinarith [mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 8 * C_whitney)]

private lemma abs_f1_sub_le_ball {x y : E3} (hx : x ∈ Metric.ball (0 : E3) 3)
    (hy : y ∈ Metric.ball (0 : E3) 3) :
    ‖f1 x - f1 y‖ ≤ 32 * C_whitney * ‖x - y‖ := by
  refine (convex_ball (0 : E3) 3).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hasGradientAt_f1 z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ ?_) hy hx
  have hop : ‖innerSL ℝ (gradf1 z)‖ = ‖gradf1 z‖ :=
    (InnerProductSpace.toDual ℝ E3).norm_map (gradf1 z)
  calc ‖innerSL ℝ (gradf1 z)‖ = ‖gradf1 z‖ := hop
    _ ≤ 32 * C_whitney := gradf1_norm_le_ball hz

private lemma abs_f1_le_ball {x : E3} (hx : x ∈ Metric.ball (0 : E3) 3) :
    |f1 x| ≤ 128 * C_whitney := by
  let y₀ : E3 := vec3 0 0 (-1 / 2)
  have hy₀ : y₀ ∈ critSetK :=
    Or.inr ⟨0, left_mem_Icc.2 (by norm_num), by simp [y₀]⟩
  have hy₀_mem : y₀ ∈ Metric.ball (0 : E3) 3 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_le_one_of_mem_critSetK hy₀).trans_lt (by norm_num)
  have hy₀_val : f1 y₀ = 0 := by
    rw [(f1_eq_on_critSetK hy₀).1]
    exact fK_mem_K2 ⟨0, left_mem_Icc.2 (by norm_num), by simp [y₀]⟩
  have hsub := abs_f1_sub_le_ball hx hy₀_mem
  rw [hy₀_val, sub_zero, Real.norm_eq_abs] at hsub
  have hdist : ‖x - y₀‖ ≤ 4 := by
    have hx3 : ‖x‖ < 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy1 : ‖y₀‖ ≤ 1 := norm_le_one_of_mem_critSetK hy₀
    exact (norm_sub_le x y₀).trans (by linarith)
  nlinarith [show (0 : ℝ) ≤ 32 * C_whitney by positivity]

/-! ### `C^{1,1}` transition ramp `quadStep`, glued objective `f`, and `IsGFWAssumptions` -/

private def quadStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 / 2 then 2 * t ^ 2
  else if t ≤ 1 then 1 - 2 * (1 - t) ^ 2
  else 1

private def quadStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 / 2 then 4 * t
  else if t ≤ 1 then 4 * (1 - t)
  else 0

private lemma quadStep_nonneg (t : ℝ) : 0 ≤ quadStep t := by
  dsimp only [quadStep]; split_ifs with h1 h2 h3
  · exact le_rfl
  · positivity
  · nlinarith
  · exact zero_le_one

private lemma quadStep_le_one (t : ℝ) : quadStep t ≤ 1 := by
  dsimp only [quadStep]; split_ifs with h1 h2 h3
  · exact zero_le_one
  · nlinarith
  · nlinarith [sq_nonneg (1 - t)]
  · exact le_rfl

private lemma quadStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : quadStep t = 0 := by
  simp [quadStep, ht]

private lemma quadStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : quadStep t = 1 := by
  dsimp only [quadStep]
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · have : t = 1 := le_antisymm h3 ht; rw [this]; norm_num
  · rfl

private lemma quadStepDeriv_nonneg (t : ℝ) : 0 ≤ quadStepDeriv t := by
  dsimp only [quadStepDeriv]; split_ifs <;> linarith

private lemma quadStepDeriv_le_two (t : ℝ) : quadStepDeriv t ≤ 2 := by
  dsimp only [quadStepDeriv]; split_ifs <;> linarith

private lemma quadStepDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) : quadStepDeriv t = 0 := by
  simp [quadStepDeriv, ht]

private lemma quadStepDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : quadStepDeriv t = 0 := by
  dsimp only [quadStepDeriv]
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · have : t = 1 := le_antisymm h3 ht; rw [this]; norm_num
  · rfl

private lemma quadStepDeriv_half : quadStepDeriv (1 / 2) = 2 := by
  norm_num [quadStepDeriv]

private lemma quadStepDeriv_lipschitz : LipschitzWith 4 quadStepDeriv := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s t
  rw [Real.dist_eq, Real.dist_eq]
  wlog hst : s ≤ t generalizing s t
  · calc |quadStepDeriv s - quadStepDeriv t|
        = |quadStepDeriv t - quadStepDeriv s| := abs_sub_comm _ _
      _ ≤ ↑4 * |t - s| := this t s (le_of_not_ge hst)
      _ = ↑4 * |s - t| := by rw [abs_sub_comm t s]
  rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 hst)]
  norm_cast
  dsimp only [quadStepDeriv]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma quadStep_hasDerivAt (t : ℝ) : HasDerivAt quadStep (quadStepDeriv t) t := by
  have hd_r0 : HasDerivWithinAt quadStep 0 (Set.Iic (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const 0 (Set.Iic (0 : ℝ)) 0).congr
      (fun x hx ↦ quadStep_of_nonpos hx) (quadStep_of_nonpos le_rfl)
  have hd_l0 : HasDerivWithinAt quadStep 0 (Set.Ici (0 : ℝ)) 0 := by
    have hq_012 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), quadStep x = 2 * x ^ 2 := fun x hx ↦ by
      dsimp only [quadStep]
      split_ifs with h1 h2 h3
      · have hx0 : x = 0 := le_antisymm h1 hx.1; rw [hx0]; norm_num
      · rfl
      · linarith [hx.2]
      · linarith [hx.2]
    have hnhds : ∀ᶠ x in 𝓝[Set.Ici (0 : ℝ)] 0, quadStep x = 2 * x ^ 2 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx hx0
      exact hq_012 x ⟨hx0, hx.le⟩
    have h0' : quadStep 0 = 2 * (0 : ℝ) ^ 2 := by norm_num [quadStep]
    have hda : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (0 : ℝ) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)
    exact hda.hasDerivWithinAt.congr_of_eventuallyEq hnhds h0'
  have hd0 : HasDerivAt quadStep 0 0 := by
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hd_r0.union hd_l0
  have hd_half_l : HasDerivWithinAt quadStep 2 (Set.Iic (1 / 2 : ℝ)) (1 / 2) := by
    have hnhds : ∀ᶠ x in 𝓝[Set.Iic (1 / 2 : ℝ)] (1 / 2), quadStep x = 2 * x ^ 2 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx hx12
      simp only [Set.mem_Iic] at hx12
      dsimp only [quadStep]
      split_ifs <;> first | rfl | linarith
    have hda : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) 2 (1 / 2 : ℝ) := by
      convert ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 2) using 1; norm_num
    exact hda.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by norm_num [quadStep])
  have hd_half_r : HasDerivWithinAt quadStep 2 (Set.Ici (1 / 2 : ℝ)) (1 / 2) := by
    have hnhds : ∀ᶠ x in 𝓝[Set.Ici (1 / 2 : ℝ)] (1 / 2), quadStep x = 1 - 2 * (1 - x) ^ 2 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_lt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx hx12
      simp only [Set.mem_Ici] at hx12
      dsimp only [quadStep]
      split_ifs with h1 h2 h3
      · linarith
      · have heq : x = 1 / 2 := le_antisymm h2 hx12; rw [heq]; norm_num
      · rfl
      · linarith
    have hda : HasDerivAt (fun x : ℝ ↦ 1 - 2 * (1 - x) ^ 2) 2 (1 / 2 : ℝ) := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 / 2 : ℝ) :=
        (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
      convert ((h1.pow 2).const_mul 2).const_sub 1 using 1; norm_num
    exact hda.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by norm_num [quadStep])
  have hd_half : HasDerivAt quadStep 2 (1 / 2 : ℝ) := by
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hd_half_l.union hd_half_r
  have hd_one_l : HasDerivWithinAt quadStep 0 (Set.Iic (1 : ℝ)) 1 := by
    have hnhds : ∀ᶠ x in 𝓝[Set.Iic (1 : ℝ)] 1, quadStep x = 1 - 2 * (1 - x) ^ 2 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx hx1
      simp only [Set.mem_Iic] at hx1
      dsimp only [quadStep]
      split_ifs <;> first | rfl | linarith
    have hda : HasDerivAt (fun x : ℝ ↦ 1 - 2 * (1 - x) ^ 2) 0 (1 : ℝ) := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 : ℝ) :=
        (hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)
      convert ((h1.pow 2).const_mul 2).const_sub 1 using 1; norm_num
    exact hda.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by norm_num [quadStep])
  have hd_one_r : HasDerivWithinAt quadStep 0 (Set.Ici (1 : ℝ)) 1 :=
    (hasDerivWithinAt_const 1 (Set.Ici (1 : ℝ)) 1).congr
      (fun x hx ↦ quadStep_of_one_le hx) (quadStep_of_one_le le_rfl)
  have hd_one : HasDerivAt quadStep 0 1 := by
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hd_one_l.union hd_one_r
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [quadStepDeriv_of_nonpos ht0.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht0] with x hx
    exact quadStep_of_nonpos hx.le
  · simpa [quadStepDeriv] using hd0
  · rcases lt_trichotomy t (1 / 2) with hth | hhalf | hth
    · have hdv : quadStepDeriv t = 4 * t := by
        dsimp only [quadStepDeriv]; split_ifs <;> linarith
      rw [hdv]
      have hda : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul 2) using 1; ring
      refine hda.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht0, eventually_lt_nhds hth] with x hx0 hx12
      dsimp [quadStep]; split_ifs <;> linarith
    · rw [hhalf, quadStepDeriv_half]; exact hd_half
    · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · have hdv : quadStepDeriv t = 4 * (1 - t) := by
          dsimp only [quadStepDeriv]; split_ifs <;> linarith
        rw [hdv]
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        have hda : HasDerivAt (fun x : ℝ ↦ 1 - 2 * (1 - x) ^ 2) (4 * (1 - t)) t := by
          convert ((h1.pow 2).const_mul 2).const_sub 1 using 1; ring
        refine hda.congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds hth, eventually_lt_nhds ht1] with x hx12 hx1
        dsimp [quadStep]; split_ifs <;> linarith
      · simpa [quadStepDeriv_of_one_le le_rfl] using hd_one
      · rw [quadStepDeriv_of_one_le ht1.le]
        refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds ht1] with x hx
        exact quadStep_of_one_le hx.le

private lemma quadStep_lipschitz : LipschitzWith 2 quadStep :=
  lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (quadStep_hasDerivAt x).differentiableAt) fun x ↦ by
    rw [(quadStep_hasDerivAt x).deriv, Real.nnNorm_of_nonneg (quadStepDeriv_nonneg x)]
    exact_mod_cast quadStepDeriv_le_two x

private def psi (t : ℝ) : ℝ := quadStep (t + 1 / 2)

/-- Derivative of the `C^{1,1}` transition ramp `psi` on `[-1/2, 1/2]`. -/
def psiDeriv (t : ℝ) : ℝ := quadStepDeriv (t + 1 / 2)

lemma psiDeriv_nonneg (t : ℝ) : 0 ≤ psiDeriv t := quadStepDeriv_nonneg _

lemma psiDeriv_zero : psiDeriv 0 = 2 := by
  dsimp [psiDeriv]; rw [zero_add]; exact quadStepDeriv_half

private lemma psi_hasDerivAt (t : ℝ) : HasDerivAt psi (psiDeriv t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x + 1 / 2) 1 t :=
    (hasDerivAt_id t).add_const (1 / 2 : ℝ)
  have hcomp := (quadStep_hasDerivAt (t + 1 / 2)).comp t h1
  rw [mul_one] at hcomp
  exact hcomp

private lemma psi_lipschitz : LipschitzWith 2 psi := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [psi] using quadStep_lipschitz.dist_le_mul (x + 1 / 2) (y + 1 / 2)

private lemma psiDeriv_lipschitz : LipschitzWith 4 psiDeriv := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa [psiDeriv] using quadStepDeriv_lipschitz.dist_le_mul (x + 1 / 2) (y + 1 / 2)

private def eta (z : ℝ) : ℝ := quadStep (4 * z - 1)

private def etaDeriv (z : ℝ) : ℝ := 4 * quadStepDeriv (4 * z - 1)

private lemma eta_hasDerivAt (z : ℝ) : HasDerivAt eta (etaDeriv z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x - 1) 4 z := by
    simpa using ((hasDerivAt_id z).const_mul 4).sub_const (1 : ℝ)
  have hcomp := (quadStep_hasDerivAt (4 * z - 1)).comp z h1
  rwa [mul_comm _ 4] at hcomp

private lemma eta_lipschitz : LipschitzWith 8 eta := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  have h := quadStep_lipschitz.dist_le_mul (4 * x - 1) (4 * y - 1)
  rw [Real.dist_eq, Real.dist_eq] at h ⊢
  have hsub : |(4 * x - 1) - (4 * y - 1)| = 4 * |x - y| := by
    rw [show (4 * x - 1) - (4 * y - 1) = 4 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hsub] at h
  exact h.trans_eq (by norm_num; ring)

private lemma etaDeriv_lipschitz : LipschitzWith 64 etaDeriv := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  have h := quadStepDeriv_lipschitz.dist_le_mul (4 * x - 1) (4 * y - 1)
  rw [Real.dist_eq, Real.dist_eq] at h ⊢
  have hsub : |(4 * x - 1) - (4 * y - 1)| = 4 * |x - y| := by
    rw [show (4 * x - 1) - (4 * y - 1) = 4 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [hsub] at h
  dsimp [etaDeriv]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
  exact h4.trans_eq (by norm_num; ring)

/-- First standard basis vector `(1, 0, 0)` in `E3`. -/
@[expose]
def e3Zero : E3 := vec3 1 0 0

/-- Definitional unfolding of `e3Zero`. -/
theorem e3Zero_def : e3Zero = vec3 1 0 0 := rfl

private def e3_2 : E3 := vec3 0 0 1

lemma inner_e3Zero (v : E3) : ⟪e3Zero, v⟫ = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [e3Zero]

private lemma inner_e3_2 (v : E3) : ⟪e3_2, v⟫ = v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [e3_2]

private lemma norm_e3Zero : ‖e3Zero‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e3Zero]; simp [e3Zero]

private lemma norm_e3_2 : ‖e3_2‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_e3_2]; simp [e3_2]

private lemma hasFDerivAt_coord0 (x : E3) :
    HasFDerivAt (fun z : E3 ↦ z 0) (innerSL ℝ e3Zero) x := by
  have heq : (fun z : E3 ↦ z 0) = ⇑(innerSL ℝ e3Zero) := by
    ext z; simp [inner_e3Zero]
  rw [heq]; exact (innerSL ℝ e3Zero).hasFDerivAt

private lemma hasFDerivAt_coord2 (x : E3) :
    HasFDerivAt (fun z : E3 ↦ z 2) (innerSL ℝ e3_2) x := by
  have heq : (fun z : E3 ↦ z 2) = ⇑(innerSL ℝ e3_2) := by
    ext z; simp [inner_e3_2]
  rw [heq]; exact (innerSL ℝ e3_2).hasFDerivAt

private lemma abs_coord_le_norm (v : E3) (d : Fin 3) : |v d| ≤ ‖v‖ := by
  have h1 : (v d) ^ 2 ≤ ‖v‖ ^ 2 := by
    have hsq : ‖v - 0‖ ^ 2 = (v 0 - 0) ^ 2 + (v 1 - 0) ^ 2 + (v 2 - 0) ^ 2 := norm_sq_E3 v 0
    simp only [sub_zero] at hsq
    have hv0 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    have hv2 : (v 2) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    fin_cases d <;> first | exact hv0 | exact hv1 | exact hv2
  nlinarith [abs_nonneg (v d), norm_nonneg v, sq_abs (v d)]

/-- Glued `C^{1,1}` objective for the Theorem 1 Cell `(1, 3)` counterexample. -/
noncomputable def cell13F (x : E3) : ℝ :=
  (1 - eta (x 2)) * f1 x + eta (x 2) * psi (x 0)

/-- Exact Fréchet gradient of `cell13F`. -/
noncomputable def cell13Gradf (x : E3) : E3 :=
  (1 - eta (x 2)) • gradf1 x + (eta (x 2) * psiDeriv (x 0)) • e3Zero +
    (etaDeriv (x 2) * (psi (x 0) - f1 x)) • e3_2

private lemma hasFDerivAt_cell13F (x : E3) :
    HasFDerivAt cell13F (innerSL ℝ (cell13Gradf x)) x := by
  have hη : HasFDerivAt (fun z : E3 ↦ eta (z 2)) (etaDeriv (x 2) • innerSL ℝ e3_2) x :=
    (eta_hasDerivAt (x 2)).comp_hasFDerivAt (h₂ := eta) x (hasFDerivAt_coord2 x)
  have h1η := (hasFDerivAt_const (1 : ℝ) x).sub hη
  have hψ : HasFDerivAt (fun z : E3 ↦ psi (z 0)) (psiDeriv (x 0) • innerSL ℝ e3Zero) x :=
    (psi_hasDerivAt (x 0)).comp_hasFDerivAt (h₂ := psi) x (hasFDerivAt_coord0 x)
  have hf1 : HasFDerivAt f1 (innerSL ℝ (gradf1 x)) x := (hasGradientAt_f1 x).hasFDerivAt
  have hsum := (h1η.mul hf1).add (hη.mul hψ)
  have heq :
      ((1 - eta (x 2)) • innerSL ℝ (gradf1 x) +
          f1 x • ((0 : E3 →L[ℝ] ℝ) - etaDeriv (x 2) • innerSL ℝ e3_2)) +
        (eta (x 2) • (psiDeriv (x 0) • innerSL ℝ e3Zero) +
          psi (x 0) • (etaDeriv (x 2) • innerSL ℝ e3_2)) =
        innerSL ℝ (cell13Gradf x) := by
    ext v
    simp [cell13Gradf]
    ring
  rw [← heq]
  exact hsum

/-- Lipschitz constant of `cell13Gradf` on `Metric.ball 0 3`. -/
def cell13Lf : ℝ := 8720 * C_whitney + 100

/-- Numeric value of `cell13Lf`. -/
theorem cell13Lf_def : cell13Lf = 8720 * 26244 + 100 := by
  unfold cell13Lf; rfl

private lemma lipschitzOnWith_cell13Gradf :
    LipschitzOnWith cell13Lf.toNNReal cell13Gradf (Metric.ball (0 : E3) 3) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by dsimp [cell13Lf]; positivity)]
  have hxd0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using abs_coord_le_norm (x - y) 0
  have hxd2 : |x 2 - y 2| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using abs_coord_le_norm (x - y) 2
  have hη_b : ∀ z : E3, 0 ≤ eta (z 2) ∧ eta (z 2) ≤ 1 := fun z ↦
    ⟨quadStep_nonneg _, quadStep_le_one _⟩
  have hψ_b : ∀ z : E3, 0 ≤ psi (z 0) ∧ psi (z 0) ≤ 1 := fun z ↦
    ⟨quadStep_nonneg _, quadStep_le_one _⟩
  have hψd_b : ∀ z : E3, 0 ≤ psiDeriv (z 0) ∧ psiDeriv (z 0) ≤ 2 := fun z ↦
    ⟨quadStepDeriv_nonneg _, quadStepDeriv_le_two _⟩
  have hηd_b : ∀ z : E3, 0 ≤ etaDeriv (z 2) ∧ etaDeriv (z 2) ≤ 8 := fun z ↦
    ⟨mul_nonneg (by norm_num) (quadStepDeriv_nonneg _),
      by have := quadStepDeriv_le_two (4 * z 2 - 1); dsimp [etaDeriv]; linarith⟩
  have hη_lip : |eta (x 2) - eta (y 2)| ≤ 8 * ‖x - y‖ := by
    have := eta_lipschitz.dist_le_mul (x 2) (y 2)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (by norm_num; linarith)
  have hηd_lip : |etaDeriv (x 2) - etaDeriv (y 2)| ≤ 64 * ‖x - y‖ := by
    have := etaDeriv_lipschitz.dist_le_mul (x 2) (y 2)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (by norm_num; linarith)
  have hψ_lip : |psi (x 0) - psi (y 0)| ≤ 2 * ‖x - y‖ := by
    have := psi_lipschitz.dist_le_mul (x 0) (y 0)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (by norm_num; linarith)
  have hψd_lip : |psiDeriv (x 0) - psiDeriv (y 0)| ≤ 4 * ‖x - y‖ := by
    have := psiDeriv_lipschitz.dist_le_mul (x 0) (y 0)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (by norm_num; linarith)
  have hg1_lip : ‖gradf1 x - gradf1 y‖ ≤ (8 * C_whitney) * ‖x - y‖ := by
    have := lipschitzWith_gradf1.norm_sub_le x y
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have hf1_lip : |f1 x - f1 y| ≤ (32 * C_whitney) * ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using abs_f1_sub_le_ball hx hy
  have hg1_b : ‖gradf1 x‖ ≤ 32 * C_whitney := gradf1_norm_le_ball hx
  have hf1_b : |f1 y| ≤ 128 * C_whitney := abs_f1_le_ball hy
  have ht1 : ‖(1 - eta (x 2)) • gradf1 x - (1 - eta (y 2)) • gradf1 y‖ ≤
      (264 * C_whitney) * ‖x - y‖ := by
    rw [show (1 - eta (x 2)) • gradf1 x - (1 - eta (y 2)) • gradf1 y =
        ((1 - eta (x 2)) - (1 - eta (y 2))) • gradf1 x +
          (1 - eta (y 2)) • (gradf1 x - gradf1 y) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      show |(1 - eta (x 2)) - (1 - eta (y 2))| = |eta (x 2) - eta (y 2)| by
        rw [show (1 - eta (x 2)) - (1 - eta (y 2)) = -(eta (x 2) - eta (y 2)) by ring, abs_neg],
      abs_of_nonneg (sub_nonneg.2 (hη_b y).2)]
    have hA : |eta (x 2) - eta (y 2)| * ‖gradf1 x‖ ≤ (8 * ‖x - y‖) * (32 * C_whitney) :=
      mul_le_mul hη_lip hg1_b (norm_nonneg _) (by positivity)
    have hB : (1 - eta (y 2)) * ‖gradf1 x - gradf1 y‖ ≤ 1 * ((8 * C_whitney) * ‖x - y‖) :=
      mul_le_mul (by linarith [(hη_b y).1]) hg1_lip (norm_nonneg _) zero_le_one
    linarith
  have ht2 : ‖(eta (x 2) * psiDeriv (x 0)) • e3Zero - (eta (y 2) * psiDeriv (y 0)) • e3Zero‖ ≤
      20 * ‖x - y‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_e3Zero, mul_one,
      show eta (x 2) * psiDeriv (x 0) - eta (y 2) * psiDeriv (y 0) =
        (eta (x 2) - eta (y 2)) * psiDeriv (x 0) + eta (y 2) * (psiDeriv (x 0) - psiDeriv (y 0))
        by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hψd_b x).1, abs_of_nonneg (hη_b y).1]
    have hA : |eta (x 2) - eta (y 2)| * psiDeriv (x 0) ≤ (8 * ‖x - y‖) * 2 :=
      mul_le_mul hη_lip (hψd_b x).2 (hψd_b x).1 (by positivity)
    have hB : eta (y 2) * |psiDeriv (x 0) - psiDeriv (y 0)| ≤ 1 * (4 * ‖x - y‖) :=
      mul_le_mul (hη_b y).2 hψd_lip (abs_nonneg _) zero_le_one
    linarith
  have ht3 : ‖(etaDeriv (x 2) * (psi (x 0) - f1 x)) • e3_2 -
      (etaDeriv (y 2) * (psi (y 0) - f1 y)) • e3_2‖ ≤ (8456 * C_whitney + 80) * ‖x - y‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_e3_2, mul_one,
      show etaDeriv (x 2) * (psi (x 0) - f1 x) - etaDeriv (y 2) * (psi (y 0) - f1 y) =
        etaDeriv (x 2) * ((psi (x 0) - psi (y 0)) - (f1 x - f1 y)) +
          (etaDeriv (x 2) - etaDeriv (y 2)) * (psi (y 0) - f1 y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hηd_b x).1]
    have hdiff_b : |(psi (x 0) - psi (y 0)) - (f1 x - f1 y)| ≤
        (2 + 32 * C_whitney) * ‖x - y‖ :=
      (abs_sub _ _).trans (by linarith)
    have hval_b : |psi (y 0) - f1 y| ≤ 1 + 128 * C_whitney := by
      have hψy : |psi (y 0)| ≤ 1 := abs_of_nonneg (hψ_b y).1 |>.trans_le (hψ_b y).2
      exact (abs_sub _ _).trans (by linarith)
    have hA : etaDeriv (x 2) * |(psi (x 0) - psi (y 0)) - (f1 x - f1 y)| ≤
        8 * ((2 + 32 * C_whitney) * ‖x - y‖) :=
      mul_le_mul (hηd_b x).2 hdiff_b (abs_nonneg _) (by norm_num)
    have hB : |etaDeriv (x 2) - etaDeriv (y 2)| * |psi (y 0) - f1 y| ≤
        (64 * ‖x - y‖) * (1 + 128 * C_whitney) :=
      mul_le_mul hηd_lip hval_b (abs_nonneg _) (by positivity)
    have h0n : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  have hsplit : cell13Gradf x - cell13Gradf y =
      ((1 - eta (x 2)) • gradf1 x - (1 - eta (y 2)) • gradf1 y) +
        ((eta (x 2) * psiDeriv (x 0)) • e3Zero - (eta (y 2) * psiDeriv (y 0)) • e3Zero) +
        ((etaDeriv (x 2) * (psi (x 0) - f1 x)) • e3_2 -
          (etaDeriv (y 2) * (psi (y 0) - f1 y)) • e3_2) := by
    dsimp only [cell13Gradf]; abel
  rw [hsplit]
  calc ‖((1 - eta (x 2)) • gradf1 x - (1 - eta (y 2)) • gradf1 y) +
          ((eta (x 2) * psiDeriv (x 0)) • e3Zero - (eta (y 2) * psiDeriv (y 0)) • e3Zero) +
          ((etaDeriv (x 2) * (psi (x 0) - f1 x)) • e3_2 -
            (etaDeriv (y 2) * (psi (y 0) - f1 y)) • e3_2)‖
      ≤ ‖((1 - eta (x 2)) • gradf1 x - (1 - eta (y 2)) • gradf1 y) +
            ((eta (x 2) * psiDeriv (x 0)) • e3Zero - (eta (y 2) * psiDeriv (y 0)) • e3Zero)‖ +
          ‖(etaDeriv (x 2) * (psi (x 0) - f1 x)) • e3_2 -
            (etaDeriv (y 2) * (psi (y 0) - f1 y)) • e3_2‖ := norm_add_le _ _
    _ ≤ (‖(1 - eta (x 2)) • gradf1 x - (1 - eta (y 2)) • gradf1 y‖ +
            ‖(eta (x 2) * psiDeriv (x 0)) • e3Zero - (eta (y 2) * psiDeriv (y 0)) • e3Zero‖) +
          ‖(etaDeriv (x 2) * (psi (x 0) - f1 x)) • e3_2 -
            (etaDeriv (y 2) * (psi (y 0) - f1 y)) • e3_2‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ cell13Lf * ‖x - y‖ := by dsimp [cell13Lf]; linarith

/-- Compact box `[-1, 1]^3` serving as the constraint domain `dom g`. -/
def cell13Box : Set E3 := {x : E3 | ∀ d : Fin 3, |x d| ≤ 1}

lemma mem_cell13Box_iff (x : E3) : x ∈ cell13Box ↔ ∀ d : Fin 3, |x d| ≤ 1 := by
  unfold cell13Box; exact Iff.rfl

/-- Indicator regularizer `g = δ_{[-1, 1]^3}` (`σ_g = 0`). -/
noncomputable def cell13G : E3 → EReal := VariationalAnalysis.charIndicator cell13Box

lemma cell13G_eq_zero_iff (x : E3) : cell13G x ≠ ⊤ ↔ x ∈ cell13Box := by
  by_cases hx : x ∈ cell13Box <;>
    simp [cell13G, VariationalAnalysis.charIndicator_of_mem,
      VariationalAnalysis.charIndicator_of_notMem, hx]

lemma cell13G_toReal_of_mem {x : E3} (hx : x ∈ cell13Box) : (cell13G x).toReal = 0 := by
  simp [cell13G, VariationalAnalysis.charIndicator_of_mem hx]

private lemma cell13Box_subset_ball : cell13Box ⊆ Metric.ball (0 : E3) 3 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x - 0‖ ^ 2 ≤ 3 := by
    rw [norm_sq_E3]
    simp only [PiLp.zero_apply, sub_zero]
    have h0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.1 (hx 0)]
    have h1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.1 (hx 1)]
    have h2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.1 (hx 2)]
    linarith
  have hsq' : ‖x‖ ^ 2 < 9 := by simpa using hsq.trans_lt (by norm_num : (3 : ℝ) < 9)
  nlinarith [norm_nonneg x]

lemma isGFWAssumptions_cell13 :
    IsGFWAssumptions (Metric.ball (0 : E3) 3) cell13Lf 0 cell13F cell13Gradf cell13G := by
  have hf_sc : IsSemiConcaveAssumption (Metric.ball (0 : E3) 3) cell13Lf cell13F cell13Gradf := by
    have hdiff : ∀ x ∈ Metric.ball (0 : E3) 3, DifferentiableAt ℝ cell13F x := fun x _ ↦
      (hasFDerivAt_cell13F x).differentiableAt
    have hgrad_eq : gradient cell13F = cell13Gradf := by
      funext x
      rw [(hasFDerivAt_cell13F x).hasGradientAt.gradient]
      exact (InnerProductSpace.toDual ℝ E3).symm_apply_apply (cell13Gradf x)
    have hsemi : TauCeti.IsSemiConcaveOn cell13Lf (Metric.ball (0 : E3) 3) cell13F := by
      have hsc := TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient (convex_ball (0 : E3) 3) hdiff
        (hgrad_eq ▸ lipschitzOnWith_cell13Gradf)
      rwa [Real.coe_toNNReal _ (by dsimp [cell13Lf]; positivity)] at hsc
    refine ⟨by dsimp [cell13Lf]; positivity, Metric.isOpen_ball, convex_ball (0 : E3) 3,
      fun x _ ↦ hasFDerivAt_cell13F x, ?_⟩
    exact (isSemiConcaveOn_iff_concaveOn_of_hasFDerivAt (convex_ball (0 : E3) 3)
      (fun x _ ↦ hasFDerivAt_cell13F x)).1 hsemi
  have hbox_ne : cell13Box.Nonempty := ⟨0, fun _ ↦ by simp⟩
  have hbox_conv : Convex ℝ cell13Box := by
    intro x hx y hy a b ha hb hab d
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hx d, hy d])
  have hbox_cl : IsClosed cell13Box := by
    have heq : cell13Box = ⋂ d : Fin 3, {x : E3 | |x d| ≤ 1} := by ext x; simp [cell13Box]
    rw [heq]
    refine isClosed_iInter fun d ↦ isClosed_le ?_ continuous_const
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) d)).abs
  have hbox_bdd : Bornology.IsBounded cell13Box :=
    Metric.isBounded_ball.subset cell13Box_subset_ball
  have hbox_comp : IsCompact cell13Box := Metric.isCompact_of_isClosed_isBounded hbox_cl hbox_bdd
  have hg_reg : IsStrongConvexRegAssumption (Metric.ball (0 : E3) 3) 0 cell13G := by
    have hne_top : {x : E3 | cell13G x ≠ ⊤} = cell13Box := by
      ext x; exact cell13G_eq_zero_iff x
    have hsc_e : VariationalAnalysis.IsStronglyConvexWith 0 cell13G := by
      unfold cell13G
      rw [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn
        (VariationalAnalysis.charIndicator_ne_bot cell13Box)]
      change Convex ℝ {x : E3 | VariationalAnalysis.charIndicator cell13Box x ≠ ⊤} ∧ _
      have hne_top' :
          {x : E3 | VariationalAnalysis.charIndicator cell13Box x ≠ ⊤} = cell13Box := hne_top
      rw [hne_top']
      refine ⟨hbox_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simpa only [VariationalAnalysis.charIndicator_of_mem hx,
        VariationalAnalysis.charIndicator_of_mem hy,
        VariationalAnalysis.charIndicator_of_mem (hbox_conv hx hy ha hb hab),
        EReal.toReal_zero] using
        (strongConvexOn_zero.2 (convexOn_const (0 : ℝ) hbox_conv)).2 hx hy ha hb hab
    refine ⟨le_rfl, hbox_ne.elim fun x hx ↦ ⟨x, (cell13G_eq_zero_iff x).2 hx⟩,
      by unfold cell13G; exact VariationalAnalysis.charIndicator_ne_bot cell13Box,
      by unfold cell13G
         exact VariationalAnalysis.isClosed_lowerSemicontinuous_charIndicator hbox_comp.isClosed,
      hsc_e, hne_top.symm ▸ hbox_comp, hne_top.symm ▸ cell13Box_subset_ball⟩
  exact ⟨hf_sc, hg_reg⟩

lemma cell13Gradf_on_K0 {w : ℕ → Fin 95} :
    cell13Gradf (embedCurve w) = 0 := by
  have hx : embedCurve w ∈ critSetK := Or.inl (Or.inl (Or.inl ⟨w, rfl⟩))
  have h1 := (f1_eq_on_critSetK hx).2
  have hz : embedCurve w 2 ≤ 1 / 4 := by
    simp only [embedCurve_apply_2]; linarith [curvePhi_le_one w 2]
  have hη : eta (embedCurve w 2) = 0 := quadStep_of_nonpos (by linarith)
  have hηd : etaDeriv (embedCurve w 2) = 0 := by
    dsimp [etaDeriv]; rw [quadStepDeriv_of_nonpos (by linarith), mul_zero]
  rw [cell13Gradf, h1, hη, hηd]
  simp

lemma cell13Gradf_on_Ktop {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    cell13Gradf (vec3 (1 / 2) (1 / 2) z) = 0 := by
  have hx : vec3 (1 / 2) (1 / 2) z ∈ critSetK := Or.inl (Or.inl (Or.inr ⟨z, hz, rfl⟩))
  have h1 := f1_eq_on_critSetK hx
  have hfK : fK (vec3 (1 / 2) (1 / 2) z) = 1 := fK_mem_Ktop ⟨z, hz, rfl⟩
  have hψ : psi (1 / 2 : ℝ) = 1 := quadStep_of_one_le (by norm_num)
  have hψd : psiDeriv (1 / 2 : ℝ) = 0 := quadStepDeriv_of_one_le (by norm_num)
  rw [cell13Gradf, vec3_apply_0, vec3_apply_2, h1.1, h1.2, hfK, hψ, hψd]
  simp

lemma cell13Gradf_on_K1 {x : E3} (hx : x ∈ K1) : cell13Gradf x = 0 := by
  have hxK : x ∈ critSetK := Or.inl (Or.inr hx)
  have h1 := f1_eq_on_critSetK hxK
  have hfK : fK x = 0 := fK_mem_K1 hx
  have hx0 : x 0 = -1 / 2 := by rcases hx with ⟨z, _, rfl⟩ | ⟨y, _, rfl⟩ <;> simp
  have hψ : psi (x 0) = 0 := by rw [hx0]; exact quadStep_of_nonpos (by norm_num)
  have hψd : psiDeriv (x 0) = 0 := by rw [hx0]; exact quadStepDeriv_of_nonpos (by norm_num)
  rw [cell13Gradf, h1.1, h1.2, hfK, hψ, hψd]
  simp

lemma cell13Gradf_on_K2 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    cell13Gradf (vec3 (-t) 0 (-1 / 2)) = 0 := by
  have hx : vec3 (-t) 0 (-1 / 2) ∈ critSetK := Or.inr ⟨t, ht, rfl⟩
  have h1 := (f1_eq_on_critSetK hx).2
  have hη : eta (-1 / 2 : ℝ) = 0 := quadStep_of_nonpos (by norm_num)
  have hηd : etaDeriv (-1 / 2 : ℝ) = 0 := by
    dsimp [etaDeriv]; rw [quadStepDeriv_of_nonpos (by norm_num), mul_zero]
  rw [cell13Gradf, vec3_apply_2, h1, hη, hηd]
  simp

lemma cell13Gradf_on_bridge (t : ℝ) :
    cell13Gradf (vec3 t (1 / 2) (1 / 2)) = psiDeriv t • e3Zero := by
  have hη : eta (1 / 2 : ℝ) = 1 := quadStep_of_one_le (by norm_num)
  have hηd : etaDeriv (1 / 2 : ℝ) = 0 := by
    dsimp [etaDeriv]; rw [quadStepDeriv_of_one_le (by norm_num), mul_zero]
  rw [cell13Gradf, vec3_apply_0, vec3_apply_2, hη, hηd]
  simp

end Papers.arxiv_2110_14759

end
