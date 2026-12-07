module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2107_04370.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! # Spectral Norms, Perron-Frobenius Eigenvectors, and Matrix Norm Inequalities
Formalizes Perron-Frobenius eigenvectors (`\label{lem1}`), contracting vector norms
(`\label{lemma4}`), induced matrix-operator norm bounds (`\label{lemma5}`), norm equivalence
constants (`\label{lemma6}`), Young-type norm-squared inequalities (Lemma 8, `\label{lm8}`,
`(12)`), and the spectral-radius bridge `realSpectralRadius_eq_perronRoot` from Sections II–III
and Appendix A of Chen, Huang, He, Dey, and Shi (`arXiv:2107.04370v2`). -/
@[expose] public section
open scoped BigOperators Matrix InnerProductSpace NNReal
open Filter Topology
namespace Papers.arxiv_2107_04370
/-! ### 1. Vector Norms, Operator Norms, and Equivalences -/
section VectorAndOperatorNorms
private lemma continuous_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u : ι → ℝ ↦ ∑ i ∈ s, f i (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).comp (continuous_apply a)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma abs_apply_le_l2VecNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ l2VecNorm x := by
  have hsq : |x i| ^ 2 ≤ (l2VecNorm x) ^ 2 := (sq_abs (x i)).trans_le ((l2VecNorm_sq x).symm ▸
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  nlinarith [abs_nonneg (x i), l2VecNorm_nonneg x]
/-- A function `ν : (ι → ℝ) → ℝ` is a vector norm if it is nonnegative, absolutely homogeneous,
subadditive, and positive definite. -/
def IsVectorNorm {ι : Type*} (ν : (ι → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ ν x) ∧ (∀ c x, ν (c • x) = |c| * ν x) ∧
  (∀ x y, ν (x + y) ≤ ν x + ν y) ∧ (∀ x, ν x = 0 ↔ x = 0)
@[simp, grind =]
theorem isVectorNorm_iff {ι : Type*} (ν : (ι → ℝ) → ℝ) :
    IsVectorNorm ν ↔ (∀ x, 0 ≤ ν x) ∧ (∀ c x, ν (c • x) = |c| * ν x) ∧
      (∀ x y, ν (x + y) ≤ ν x + ν y) ∧ (∀ x, ν x = 0 ↔ x = 0) := Iff.rfl
section Projections
variable {ι : Type*} {ν : (ι → ℝ) → ℝ} (h : IsVectorNorm ν)
include h
theorem IsVectorNorm.nonneg (x : ι → ℝ) : 0 ≤ ν x := h.1 x
theorem IsVectorNorm.smul (c : ℝ) (x : ι → ℝ) : ν (c • x) = |c| * ν x := h.2.1 c x
theorem IsVectorNorm.add_le (x y : ι → ℝ) : ν (x + y) ≤ ν x + ν y := h.2.2.1 x y
theorem IsVectorNorm.eq_zero_iff (x : ι → ℝ) : ν x = 0 ↔ x = 0 := h.2.2.2 x
theorem IsVectorNorm.pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < ν x :=
  lt_of_le_of_ne (h.nonneg x) (Ne.symm ((h.eq_zero_iff x).not.mpr hx))
theorem IsVectorNorm.zero : ν 0 = 0 := (h.eq_zero_iff 0).mpr rfl
theorem IsVectorNorm.neg (x : ι → ℝ) : ν (-x) = ν x := by
  rw [show -x = (-1 : ℝ) • x by simp, h.smul, abs_neg, abs_one, one_mul]
theorem IsVectorNorm.sub_le (x y : ι → ℝ) : ν (x - y) ≤ ν x + ν y :=
  sub_eq_add_neg x y ▸ (h.add_le x (-y)).trans_eq (by rw [h.neg])
theorem IsVectorNorm.abs_sub_le (x y : ι → ℝ) : |ν x - ν y| ≤ ν (x - y) := abs_sub_le_iff.mpr
  ⟨by have := h.add_le (x - y) y; rw [sub_add_cancel] at this; linarith,
   by have := h.add_le (y - x) x; rw [sub_add_cancel, ← neg_sub x y, h.neg] at this; linarith⟩
theorem IsVectorNorm.sum_le {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    ν (∑ j ∈ s, f j) ≤ ∑ j ∈ s, ν (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h.add_le _ _).trans (add_le_add_right ih _)
theorem IsVectorNorm.smul_pos {c : ℝ} (hc : 0 < c) : IsVectorNorm (fun x ↦ c * ν x) :=
  ⟨fun x ↦ mul_nonneg hc.le (h.nonneg x), fun a x ↦ by dsimp; rw [h.smul]; ring,
   fun x y ↦ by dsimp; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h.add_le x y) hc.le,
   fun x ↦ by simp [hc.ne', h.eq_zero_iff]⟩
end Projections
/-- Standard `ℓ₁` vector norm on `ι → ℝ`. -/
def l1VecNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i : ι, |x i|
theorem l1VecNorm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) : l1VecNorm x = ∑ i : ι, |x i| := rfl
theorem l1VecNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l1VecNorm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem IsVectorNorm.l1VecNorm {ι : Type*} [Fintype ι] :
    IsVectorNorm (Papers.arxiv_2107_04370.l1VecNorm (ι := ι)) := ⟨l1VecNorm_nonneg,
   fun c x ↦ by simp only [l1VecNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum],
   fun x y ↦ by simp only [l1VecNorm_def, Pi.add_apply, ← Finset.sum_add_distrib]
                exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i),
   fun x ↦ ⟨fun h0 ↦ funext fun i ↦ abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
     fun _ _ ↦ abs_nonneg _).mp h0 i (Finset.mem_univ i)), fun h0 ↦ by simp [l1VecNorm_def, h0]⟩⟩
private lemma l2VecNorm_eq_euclideanNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l2VecNorm x = ‖WithLp.toLp 2 x‖ := by
  have hsq : (l2VecNorm x) ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [l2VecNorm_sq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [l2VecNorm_nonneg x, norm_nonneg (WithLp.toLp 2 x)]
theorem IsVectorNorm.l2VecNorm {ι : Type*} [Fintype ι] :
    IsVectorNorm (Papers.arxiv_2107_04370.l2VecNorm (ι := ι)) := ⟨l2VecNorm_nonneg,
   fun c x ↦ by
     simp only [l2VecNorm_eq_euclideanNorm]
     change ‖c • WithLp.toLp 2 x‖ = |c| * ‖WithLp.toLp 2 x‖; rw [norm_smul, Real.norm_eq_abs],
   fun x y ↦ by simp only [l2VecNorm_eq_euclideanNorm]; exact norm_add_le _ _,
   fun x ↦ by simp only [l2VecNorm_eq_euclideanNorm, norm_eq_zero]
              exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩⟩
private lemma IsVectorNorm.le_sum_abs_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν) (x : ι → ℝ) :
    ν x ≤ ∑ j : ι, |x j| * ν (Pi.single j 1) := by
  have hx : x = ∑ j : ι, (x j) • Pi.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]
  exact (hx ▸ hν.sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ hν.smul _ _)
/-- Any vector norm on `ι → ℝ` is bounded above by a positive constant times `l2VecNorm`. -/
theorem IsVectorNorm.exists_le_mul_l2VecNorm {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) :
    ∃ c₂ > 0, ∀ x : ι → ℝ, ν x ≤ c₂ * Papers.arxiv_2107_04370.l2VecNorm x := by
  classical
  have hnn : 0 ≤ ∑ j : ι, ν (Pi.single j 1) := Finset.sum_nonneg fun j _ ↦ hν.nonneg _
  refine ⟨1 + ∑ j : ι, ν (Pi.single j 1), by linarith, fun x ↦ ?_⟩
  exact ((hν.le_sum_abs_basis x).trans ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (abs_apply_le_l2VecNorm x j) (hν.nonneg _)).trans_eq
      (by rw [← Finset.mul_sum, mul_comm]))).trans
    (mul_le_mul_of_nonneg_right (by linarith) (l2VecNorm_nonneg x))
theorem IsVectorNorm.continuous {ι : Type*} [Finite ι] {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν) :
    Continuous ν := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι; let C : ℝ := 1 + ∑ j : ι, ν (Pi.single j 1)
  have hC : 0 < C := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hν.nonneg (Pi.single j 1)]
  rw [Metric.continuous_iff]; intro x ε hε; refine ⟨ε / C, div_pos hε hC, fun y hy ↦ ?_⟩
  have h1 : ν (y - x) ≤ C * dist y x := ((hν.le_sum_abs_basis (y - x)).trans
    ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (by simpa [Real.dist_eq] using dist_le_pi_dist y x j) (hν.nonneg _)).trans_eq
      (by rw [← Finset.mul_sum, mul_comm]))).trans
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  rw [Real.dist_eq]; exact (hν.abs_sub_le y x).trans_lt (h1.trans_lt ((lt_div_iff₀' hC).mp hy))
/-- Equivalence of any vector norm on `ι → ℝ` with `l2VecNorm`. -/
theorem IsVectorNorm.exists_pos_bounds_l2VecNorm {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) : ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ι → ℝ,
      c₁ * Papers.arxiv_2107_04370.l2VecNorm x ≤ ν x ∧
        ν x ≤ c₂ * Papers.arxiv_2107_04370.l2VecNorm x := by
  let l2 := Papers.arxiv_2107_04370.l2VecNorm (ι := ι)
  have hl2 : IsVectorNorm l2 := IsVectorNorm.l2VecNorm
  obtain ⟨c₂, hc₂, hub⟩ := hν.exists_le_mul_l2VecNorm; by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne; let S : Set (ι → ℝ) := {x | l2 x = 1}
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq hl2.continuous continuous_const) (isBounded_iff_forall_norm_le.mpr ⟨1,
        fun x (hx : l2 x = 1) ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
          (Real.norm_eq_abs _).trans_le ((abs_apply_le_l2VecNorm x i).trans_eq hx)⟩)
    have hS_ne : S.Nonempty := by
      classical
      exact ⟨Pi.single i₀ 1, by simp [S, l2, l2VecNorm_def, Pi.single_apply]⟩
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_comp.exists_isMinOn hS_ne hν.continuous.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have : l2 x₀ = 0 := by simp [h0, hl2.zero]
      linarith [show l2 x₀ = 1 from hx₀S]
    refine ⟨ν x₀, hν.pos_of_ne_zero hx₀_ne, c₂, hc₂, fun x ↦ ⟨?_, hub x⟩⟩; by_cases hx : x = 0
    · simp [hx, hν.zero, IsVectorNorm.l2VecNorm.zero]
    · have hl2x : 0 < l2 x := hl2.pos_of_ne_zero hx
      have hmin : ν x₀ ≤ ν ((l2 x)⁻¹ • x) := hx₀min (by
        change l2 ((l2 x)⁻¹ • x) = 1
        rw [hl2.smul, abs_of_pos (inv_pos.mpr hl2x), inv_mul_cancel₀ hl2x.ne'])
      rw [hν.smul, abs_of_pos (inv_pos.mpr hl2x)] at hmin
      exact mul_comm (ν x₀) _ ▸ (le_inv_mul_iff₀ hl2x).mp hmin
  · refine ⟨1, zero_lt_one, c₂, hc₂, fun x ↦ ⟨?_, hub x⟩⟩
    have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [Subsingleton.elim x 0, hν.zero, IsVectorNorm.l2VecNorm.zero]
private lemma IsVectorNorm.isCompact_le {ι : Type*} [Finite ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) (R : ℝ) : IsCompact {x : ι → ℝ | ν x ≤ R} := by
  obtain ⟨_⟩ := nonempty_fintype ι; obtain ⟨c₁, hc₁, _, _, hb⟩ := hν.exists_pos_bounds_l2VecNorm
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hν.continuous continuous_const)
    (isBounded_iff_forall_norm_le.mpr ⟨c₁⁻¹ * max 0 R, fun x hx ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hc₁.le) (le_max_left _ _))).mpr
        fun i ↦ (Real.norm_eq_abs _).trans_le ((abs_apply_le_l2VecNorm x i).trans
          ((le_inv_mul_iff₀ hc₁).mpr ((hb x).1.trans (hx.trans (le_max_right _ _)))))⟩)
/-- Induced operator norm `sup {ν₁ (W *ᵥ x) | ν₂ x ≤ 1}` of `W : Matrix ι κ ℝ`. -/
noncomputable def inducedOpNorm₂ {ι κ : Type*} [Fintype κ] (ν₁ : (ι → ℝ) → ℝ) (ν₂ : (κ → ℝ) → ℝ)
    (W : Matrix ι κ ℝ) : ℝ := sSup {r : ℝ | ∃ x : κ → ℝ, ν₂ x ≤ 1 ∧ r = ν₁ (W.mulVec x)}
/-- Induced operator norm of a square matrix `W : Matrix ι ι ℝ` with respect to `ν`. -/
noncomputable abbrev inducedOpNorm {ι : Type*} [Fintype ι] (ν : (ι → ℝ) → ℝ)
    (W : Matrix ι ι ℝ) : ℝ := inducedOpNorm₂ ν ν W
section OpNorm
variable {ι κ : Type*} [Fintype κ] {ν₁ : (ι → ℝ) → ℝ} {ν₂ : (κ → ℝ) → ℝ}
  (hν₁ : IsVectorNorm ν₁) (hν₂ : IsVectorNorm ν₂) (W : Matrix ι κ ℝ)
include hν₁ hν₂
theorem inducedOpNorm₂_bddAbove :
    BddAbove {r : ℝ | ∃ x : κ → ℝ, ν₂ x ≤ 1 ∧ r = ν₁ (W.mulVec x)} := by
  obtain ⟨c₁, hc₁, _, _, hb₂⟩ := IsVectorNorm.exists_pos_bounds_l2VecNorm (ι := κ) hν₂
  refine ⟨∑ j : κ, c₁⁻¹ * ν₁ (fun i ↦ W i j), ?_⟩; rintro r ⟨x, hx, rfl⟩
  have hcol : W.mulVec x = ∑ j : κ, x j • fun i ↦ W i j := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hxl2 : l2VecNorm x ≤ c₁⁻¹ :=
    ((le_inv_mul_iff₀ hc₁).mpr ((hb₂ x).1.trans hx)).trans_eq (mul_one _)
  exact (hcol ▸ hν₁.sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [hν₁.smul]; exact mul_le_mul_of_nonneg_right
      ((abs_apply_le_l2VecNorm x j).trans hxl2) (hν₁.nonneg _))
theorem inducedOpNorm₂_nonneg : 0 ≤ inducedOpNorm₂ ν₁ ν₂ W := le_csSup
  (inducedOpNorm₂_bddAbove hν₁ hν₂ W) ⟨(0 : κ → ℝ), by rw [hν₂.zero]; exact zero_le_one,
    by rw [Matrix.mulVec_zero, hν₁.zero]⟩
theorem inducedOpNorm₂_mulVec_le (x : κ → ℝ) :
    ν₁ (W.mulVec x) ≤ inducedOpNorm₂ ν₁ ν₂ W * ν₂ x := by
  by_cases hx : x = 0
  · simp [hx, Matrix.mulVec_zero, hν₁.zero, hν₂.zero]
  · have hnx : 0 < ν₂ x := hν₂.pos_of_ne_zero hx
    have hsup : ν₁ (W.mulVec ((ν₂ x)⁻¹ • x)) ≤ inducedOpNorm₂ ν₁ ν₂ W :=
      le_csSup (inducedOpNorm₂_bddAbove hν₁ hν₂ W) ⟨_, by
        rw [hν₂.smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne'], rfl⟩
    rw [Matrix.mulVec_smul, hν₁.smul, abs_of_pos (inv_pos.mpr hnx)] at hsup
    exact ((inv_mul_le_iff₀ hnx).mp hsup).trans_eq (mul_comm _ _)
theorem inducedOpNorm₂_le {B : ℝ}
    (h : ∀ x : κ → ℝ, ν₂ x ≤ 1 → ν₁ (W.mulVec x) ≤ B) : inducedOpNorm₂ ν₁ ν₂ W ≤ B := csSup_le
  ⟨0, (0 : κ → ℝ), by rw [hν₂.zero]; exact zero_le_one, by rw [Matrix.mulVec_zero, hν₁.zero]⟩
  (by rintro r ⟨x, hx, rfl⟩; exact h x hx)
/-- Compactness attainment of `inducedOpNorm₂` when `Fintype κ` and `Finite ι`. -/
theorem inducedOpNorm₂_attained [Finite ι] :
    ∃ x : κ → ℝ, ν₂ x ≤ 1 ∧ inducedOpNorm₂ ν₁ ν₂ W = ν₁ (W.mulVec x) := by
  obtain ⟨x₀, hx₀U, hx₀max⟩ := (hν₂.isCompact_le 1).exists_isMaxOn
    ⟨(0 : κ → ℝ), by simp [hν₂.zero]⟩
    (hν₁.continuous.comp (Matrix.mulVecLin W).continuous_of_finiteDimensional).continuousOn
  refine ⟨x₀, hx₀U, le_antisymm (inducedOpNorm₂_le hν₁ hν₂ W fun _ hx ↦ hx₀max hx)
    (le_csSup (inducedOpNorm₂_bddAbove hν₁ hν₂ W) ⟨x₀, hx₀U, rfl⟩)⟩
end OpNorm
/-- Dual vector norm `ν*(y) = sup {∑ j, y j * x j | ν x ≤ 1}`. -/
noncomputable def IsVectorNorm.dual {ι : Type*} [Fintype ι] (ν : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |∑ j : ι, y j * x j|}
private lemma IsVectorNorm.dual_bddAbove {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) (y : ι → ℝ) :
    BddAbove {r : ℝ | ∃ x : ι → ℝ, ν x ≤ 1 ∧ r = |∑ j : ι, y j * x j|} := by
  obtain ⟨c₁, hc₁, _, _, hb⟩ := IsVectorNorm.exists_pos_bounds_l2VecNorm (ι := ι) hν
  refine ⟨∑ j : ι, |y j| * c₁⁻¹, ?_⟩; rintro r ⟨x, hx, rfl⟩
  exact (Finset.abs_sum_le_sum_abs (fun j : ι ↦ y j * x j) Finset.univ).trans
    (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_apply_le_l2VecNorm x j).trans
        (((le_inv_mul_iff₀ hc₁).mpr ((hb x).1.trans hx)).trans_eq (mul_one _))) (abs_nonneg _))
private lemma IsVectorNorm.dual_le {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) (y : ι → ℝ) {B : ℝ}
    (h : ∀ x : ι → ℝ, ν x ≤ 1 → |∑ j : ι, y j * x j| ≤ B) : IsVectorNorm.dual ν y ≤ B :=
  csSup_le ⟨0, (0 : ι → ℝ), by rw [hν.zero]; exact zero_le_one, by simp⟩
    (by rintro r ⟨x, hx, rfl⟩; exact h x hx)
theorem IsVectorNorm.dual_dot_le {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) (y x : ι → ℝ) : |∑ j : ι, y j * x j| ≤ IsVectorNorm.dual ν y * ν x := by
  by_cases hx : x = 0
  · simp [hx, hν.zero]
  · have hnx : 0 < ν x := hν.pos_of_ne_zero hx
    have hsup : |∑ j : ι, y j * ((ν x)⁻¹ • x) j| ≤ IsVectorNorm.dual ν y :=
      le_csSup (IsVectorNorm.dual_bddAbove hν y) ⟨_, by
        rw [hν.smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne'], rfl⟩
    have h1 : ∑ j : ι, y j * ((ν x)⁻¹ • x) j = (ν x)⁻¹ * ∑ j : ι, y j * x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hnx)] at hsup
    exact ((inv_mul_le_iff₀ hnx).mp hsup).trans_eq (mul_comm _ _)
theorem IsVectorNorm.dual_isVectorNorm {ι : Type*} [Fintype ι] {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) : IsVectorNorm (IsVectorNorm.dual ν) := by
  have hnn y : 0 ≤ IsVectorNorm.dual ν y :=
    le_csSup (IsVectorNorm.dual_bddAbove hν y) ⟨0, by rw [hν.zero]; exact zero_le_one, by simp⟩
  have hsmul (c : ℝ) (y x : ι → ℝ) : |∑ j, (c • y) j * x j| = |c| * |∑ j, y j * x j| := by
    rw [← abs_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hnn, fun c y ↦ le_antisymm
    (IsVectorNorm.dual_le hν _ fun x hx ↦ hsmul c y x ▸ mul_le_mul_of_nonneg_left
      ((hν.dual_dot_le y x).trans (mul_le_of_le_one_right (hnn y) hx)) (abs_nonneg c)) ?_,
    fun y₁ y₂ ↦ IsVectorNorm.dual_le hν _ fun x hx ↦ ?_,
    fun y ↦ ⟨fun h0 ↦ funext fun j₀ ↦ ?_, fun h0 ↦
      h0 ▸ le_antisymm (IsVectorNorm.dual_le hν 0 fun _ _ ↦ by simp) (hnn 0)⟩⟩
  · by_cases hc : c = 0
    · simp [hc, hnn]
    · have hcp : 0 < |c| := abs_pos.mpr hc; rw [← le_div_iff₀' hcp]
      exact IsVectorNorm.dual_le hν y fun x hx ↦ (le_div_iff₀' hcp).mpr
        (hsmul c y x ▸ (hν.dual_dot_le (c • y) x).trans (mul_le_of_le_one_right (hnn _) hx))
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact (abs_add_le _ _).trans (add_le_add
      ((hν.dual_dot_le y₁ x).trans (mul_le_of_le_one_right (hnn y₁) hx))
      ((hν.dual_dot_le y₂ x).trans (mul_le_of_le_one_right (hnn y₂) hx)))
  · classical
    have hle := (hν.dual_dot_le y (Pi.single j₀ 1)).trans_eq (by rw [h0, zero_mul])
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
end VectorAndOperatorNorms
/-! ### 2. Lemma 1 (`\label{lem1}`): Perron-Frobenius Eigenvectors -/
section Lemma1
section Helpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
  (hM : M ∈ Matrix.rowStochastic ℝ ι)
include hM
private lemma left_eigenvector_step {u : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_left : ∀ j, ∑ i, u i * M i j = u j) {a b : ι} (hba : 0 < M b a) (hub : 0 < u b) :
    0 < u a :=
  hu_left a ▸ lt_of_lt_of_le (mul_pos hub hba) (Finset.single_le_sum (f := fun i ↦ u i * M i a)
    (fun i _ ↦ mul_nonneg (hu_nn i) (Matrix.nonneg_of_mem_rowStochastic hM)) (Finset.mem_univ b))
private lemma left_eigenvector_back {u : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i)
    (hu_left : ∀ j, ∑ i, u i * M i j = u j) {a b : ι}
    (hab : Relation.ReflTransGen (fun x y ↦ 0 < M y x) a b) : 0 < u b → 0 < u a := by
  induction hab with
  | refl => exact id
  | tail _ hxy ih => exact fun hy ↦ ih (left_eigenvector_step M hM hu_nn hu_left hxy hy)
private lemma exists_left_eigenvector_rowStochastic :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * M i j = u j) ∧ (∑ i, u i = Fintype.card ι) := by
  have hMnn {i j} : 0 ≤ M i j := Matrix.nonneg_of_mem_rowStochastic hM; let N : ℝ := Fintype.card ι
  let Δ : Set (ι → ℝ) := (⋂ i : ι, (fun u : ι → ℝ ↦ u i) ⁻¹' Set.Ici 0) ∩ {u | ∑ i, u i = N}
  have hmemΔ (u : ι → ℝ) : u ∈ Δ ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i = N := by simp [Δ, Set.mem_iInter]
  let T := Matrix.mulVecLin Mᵀ; have hT_apply (u : ι → ℝ) (j : ι) : T u j = ∑ i, u i * M i j := by
    simp [T, Matrix.vecMul, dotProduct, mul_comm]
  have hT_maps : ∀ u ∈ Δ, T u ∈ Δ := fun u hu ↦ by
    obtain ⟨hu_nn, hu_sum⟩ := (hmemΔ u).mp hu
    refine (hmemΔ _).mpr ⟨fun j ↦ hT_apply u j ▸ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hu_nn i) hMnn, ?_⟩
    simp only [hT_apply]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hM, mul_one, hu_sum]
  have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter (isClosed_eq
      (continuous_sum_apply Finset.univ (fun _ x ↦ x) fun _ _ ↦ continuous_id) continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨N, fun u hu ↦ by
      obtain ⟨hu_nn, hu_sum⟩ := (hmemΔ u).mp hu
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i ↦ ?_
      dsimp [N] at hu_sum; rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn i), ← hu_sum]
      exact Finset.single_le_sum (fun j _ ↦ hu_nn j) (Finset.mem_univ i)⟩)
  let upow (m : ℕ) := (T^[m]) (fun _ ↦ 1); have hupow (m : ℕ) : upow m ∈ Δ := Nat.recOn m
    ((hmemΔ _).mpr ⟨fun _ ↦ zero_le_one, by simp [upow, N]⟩)
    fun _ ih ↦ by simpa [upow, Function.iterate_succ_apply'] using hT_maps _ ih
  let uavg (k : ℕ) := ((k + 1 : ℝ)⁻¹) • ∑ m ∈ Finset.range (k + 1), upow m
  have huavg (k : ℕ) : uavg k ∈ Δ := (hmemΔ _).mpr ⟨fun i ↦ by
    simp only [uavg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ((hmemΔ _).mp (hupow m)).1 i),
    by simp only [uavg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
       rw [Finset.sum_comm]; simp only [((hmemΔ _).mp (hupow _)).2, Finset.sum_const,
         Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; field_simp⟩
  obtain ⟨u, huΔ, φ, hφ_mono, hφ_tend⟩ := hΔ_comp.tendsto_subseq huavg
  have hdiff_tend : Tendsto (fun k ↦ T (uavg (φ k)) - uavg (φ k)) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]; intro j
    have hbound (k : ℕ) : ‖T (uavg k) j - uavg k j‖ ≤ (N + 1) * ((k + 1 : ℝ)⁻¹) := by
      have hkpos : (0 : ℝ) < k + 1 := by positivity
      have hTlin : T (uavg k) = ((k + 1 : ℝ)⁻¹) • ∑ m ∈ Finset.range (k + 1), upow (m + 1) := by
        simp only [uavg, map_smul, map_sum, upow, Function.iterate_succ_apply']
      rw [hTlin]; simp only [uavg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub,
        ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun m ↦ upow m j) (k + 1),
        Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hkpos)]
      rw [mul_comm ((k + 1 : ℝ)⁻¹)]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hk1 := (hmemΔ _).mp (hupow (k + 1))
      have h2 : upow (k + 1) j ≤ N :=
        hk1.2 ▸ Finset.single_le_sum (fun i _ ↦ hk1.1 i) (Finset.mem_univ j)
      simp only [upow, Function.iterate_zero, id_eq]; rw [abs_le]
      constructor <;> linarith [hk1.1 j]
    have h0 : Tendsto (fun k ↦ (N + 1) * ((φ k + 1 : ℝ)⁻¹)) atTop (nhds ((N + 1) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right
        atTop 1 (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
    rw [mul_zero] at h0; exact squeeze_zero_norm (fun k ↦ hbound (φ k)) h0
  have hTu : T u = u := sub_eq_zero.mp (tendsto_nhds_unique
    (((T.continuous_of_finiteDimensional.tendsto u).comp hφ_tend).sub hφ_tend) hdiff_tend)
  obtain ⟨hu_nn, hu_sum⟩ := (hmemΔ u).mp huΔ
  exact ⟨u, hu_nn, fun j ↦ (hT_apply u j).symm.trans (congrFun hTu j), hu_sum⟩
private lemma left_eigenvector_pos_at_root [Nonempty ι] {r : ι}
    (hr : ∀ j, Relation.ReflTransGen (fun a b ↦ 0 < M b a) r j) {u : ι → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hu_left : ∀ j, ∑ i, u i * M i j = u j)
    (hu_sum : ∑ i, u i = Fintype.card ι) : 0 < u r := by
  have hex : ∃ j₀, 0 < u j₀ := by
    by_contra! hall
    have h0 : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hu_nn i)
    linarith [show (0 : ℝ) < Fintype.card ι from Nat.cast_pos.mpr Fintype.card_pos]
  obtain ⟨j₀, hj₀⟩ := hex; exact left_eigenvector_back M hM hu_nn hu_left (hr j₀) hj₀
private lemma reaches_root_of_left_eigenvector_pos {r l : ι}
    (hr : ∀ j, Relation.ReflTransGen (fun a b ↦ 0 < M b a) r j) {u : ι → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hu_left : ∀ j, ∑ i, u i * M i j = u j) (hul : 0 < u l) :
    Relation.ReflTransGen (fun a b ↦ 0 < M b a) l r := by
  classical
  have hMnn {i j} : 0 ≤ M i j := Matrix.nonneg_of_mem_rowStochastic hM; by_contra hnr
  let S := Finset.univ.filter fun j ↦ Relation.ReflTransGen (fun a b ↦ 0 < M b a) l j
  have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, Relation.ReflTransGen.refl⟩
  have hrS : r ∉ S := fun h ↦ hnr (Finset.mem_filter.mp h).2
  have haux {a b : ι} (hab : Relation.ReflTransGen (fun p q ↦ 0 < M q p) a b) : a ∉ S → b ∈ S →
      ∃ y ∈ S, (∑ c ∈ S, M y c < 1) ∧ Relation.ReflTransGen (fun p q ↦ 0 < M q p) y b := by
    induction hab with
    | refl => intro ha hb; exact absurd hb ha
    | @tail p q _ hpq ih =>
      intro ha hq; by_cases hp : p ∈ S
      · obtain ⟨y, hyS, hylt, hy_to_p⟩ := ih ha hp; exact ⟨y, hyS, hylt, hy_to_p.tail hpq⟩
      · refine ⟨q, hq, ?_, Relation.ReflTransGen.refl⟩
        have hsub : (∑ c ∈ S, M q c) + M q p ≤ ∑ c : ι, M q c := by
          rw [← Finset.sum_singleton (f := fun c ↦ M q c),
            ← Finset.sum_union (Finset.disjoint_singleton_right.mpr hp) (f := fun c ↦ M q c)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hMnn
        linarith [Matrix.sum_row_of_mem_rowStochastic hM q]
  obtain ⟨y₀, hy₀, hy₀_lt1, hy₀_to_l⟩ := haux (hr l) hrS hlS
  have hsumS : ∑ a ∈ S, u a = ∑ b ∈ S, u b * (∑ a ∈ S, M b a) := by
    have h1 : ∑ a ∈ S, u a = ∑ b : ι, u b * (∑ a ∈ S, M b a) :=
      (Finset.sum_congr rfl fun a _ ↦ (hu_left a).symm).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm))
    refine h1.trans (Finset.sum_subset (Finset.subset_univ S) fun b _ hbS ↦ ?_).symm
    rw [Finset.sum_eq_zero fun a haS ↦ by
      by_contra! hne0; exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
        (Finset.mem_filter.mp haS).2.tail (lt_of_le_of_ne hMnn (Ne.symm hne0))⟩), mul_zero]
  have huy₀ : u y₀ = 0 := by
    by_contra! hne0; linarith [Finset.sum_lt_sum (fun b _ ↦ mul_le_of_le_one_right (hu_nn b)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun _ _ _ ↦ hMnn).trans_eq (Matrix.sum_row_of_mem_rowStochastic hM b)))
      ⟨y₀, hy₀, mul_lt_of_lt_one_right (lt_of_le_of_ne (hu_nn y₀) (Ne.symm hne0)) hy₀_lt1⟩]
  linarith [left_eigenvector_back M hM hu_nn hu_left hy₀_to_l hul]
private lemma existsUnique_left_eigenvector_rowStochastic [Nonempty ι] {r : ι}
    (hr : ∀ j, Relation.ReflTransGen (fun a b ↦ 0 < M b a) r j) : ∃! u : ι → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * M i j = u j) ∧ (∑ i, u i = Fintype.card ι) := by
  obtain ⟨u, hu_nn, hu_left, hu_sum⟩ := exists_left_eigenvector_rowStochastic M hM
  refine ⟨u, ⟨hu_nn, hu_left, hu_sum⟩, fun u₁ ⟨hu₁_nn, hu₁_left, hu₁_sum⟩ ↦ ?_⟩
  let S := Finset.univ.filter fun i ↦ 0 < u i; have hrS : r ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, left_eigenvector_pos_at_root M hM hr hu_nn hu_left hu_sum⟩
  let t := S.inf' ⟨r, hrS⟩ (fun i ↦ u₁ i / u i)
  obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.exists_mem_eq_inf' ⟨r, hrS⟩ (fun i ↦ u₁ i / u i)
  have hui₀ : 0 < u i₀ := (Finset.mem_filter.mp hi₀S).2; let z i := u₁ i - t * u i
  have hz_nn i : 0 ≤ z i := by
    by_cases hi : 0 < u i
    · have := (le_div_iff₀ hi).mp (Finset.inf'_le (fun i ↦ u₁ i / u i)
        ((Finset.mem_filter (p := fun i ↦ 0 < u i)).mpr ⟨Finset.mem_univ i, hi⟩))
      dsimp [z]; linarith
    · simp [z, le_antisymm (not_lt.mp hi) (hu_nn i), hu₁_nn i]
  have hz_left j : ∑ i, z i * M i j = z j := by
    have hsub : ∑ i, (u₁ i - t * u i) * M i j = (∑ i, u₁ i * M i j) - t * (∑ i, u i * M i j) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg ((∑ i, u₁ i * M i j) - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    exact hsub.trans (by rw [hu₁_left j, hu_left j])
  have hstep_fwd {a b : ι} (hza : z a = 0) (hba : 0 < M b a) : z b = 0 :=
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hz_nn i) (Matrix.nonneg_of_mem_rowStochastic hM)).mp
      ((hz_left a).trans hza) b (Finset.mem_univ b))).resolve_right hba.ne'
  have hreach_zero {a b : ι} (hab : Relation.ReflTransGen (fun p q ↦ 0 < M q p) a b)
      (ha : z a = 0) : z b = 0 :=
    Relation.ReflTransGen.recOn hab ha fun _ hpq ih ↦ hstep_fwd ih hpq
  have hzi₀ : z i₀ = 0 := by dsimp [z, t]; rw [hi₀_eq, div_mul_cancel₀ _ hui₀.ne', sub_self]
  have hu₁_eq i : u₁ i = t * u i := sub_eq_zero.mp (hreach_zero (hr i)
    (hreach_zero (reaches_root_of_left_eigenvector_pos M hM hr hu_nn hu_left hui₀) hzi₀))
  have ht1 : t = 1 := by
    have hsum : ∑ i, u₁ i = t * ∑ i, u i := by simp [hu₁_eq, Finset.mul_sum]
    rw [hu₁_sum, hu_sum] at hsum
    exact (mul_eq_right₀ (Nat.cast_pos.mpr Fintype.card_pos).ne').mp hsum.symm
  ext i; rw [hu₁_eq i, ht1, one_mul]
end Helpers
private lemma stateDecompMatrix_conj {n : ℕ} (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x : Fin n ⊕ Fin n → ℝ) :
    (∀ a, ∑ b, C a b * x b = x a) ↔ (∀ a, ∑ b, ((2 : ℝ) • x) b * Cᵀ b a = ((2 : ℝ) • x) a) := by
  have hmul a : ∑ b, ((2 : ℝ) • x) b * Cᵀ b a = 2 * ∑ b, C a b * x b := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  constructor
  · intro hx a; rw [hmul a, hx a]; simp
  · intro hx a; have := hx a; rw [hmul a] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this; linarith
/-- Lemma 1 (`\label{lem1}`, part 1): unique normalized left eigenvector `u` of `R`, with `0 < u r`
at every root `r` of `𝒢_R`. -/
theorem existsUnique_left_eigenvector_R {n : ℕ} [NeZero n]
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hValid : IsValidWeightMatrices R Ctilde α β)
    (hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β)) :
    (∃! u : Fin n → ℝ, (∀ i : Fin n, 0 ≤ u i) ∧
      (∀ j : Fin n, ∑ i : Fin n, u i * R i j = u j) ∧ (∑ i : Fin n, u i = n)) ∧
    (∀ u : Fin n → ℝ, (∀ i : Fin n, 0 ≤ u i) → (∀ j : Fin n, ∑ i : Fin n, u i * R i j = u j) →
      (∑ i : Fin n, u i = n) →
      ∀ r : Fin n, (∀ j : Fin n, Relation.ReflTransGen (induceDigraph R).Adj r j) → 0 < u r) := by
  obtain ⟨r₀, hr₀, _⟩ := hRoot
  exact ⟨by simpa using existsUnique_left_eigenvector_rowStochastic R hValid.1 hr₀,
    fun u hunn huleft husum r hr ↦
      left_eigenvector_pos_at_root R hValid.1 hr hunn huleft (by simpa using husum)⟩
/-- Lemma 1 (`\label{lem1}`, part 2): unique normalized right eigenvector `v` of `C`, with
`0 < v (Sum.inl r)` at every root `Sum.inl r` of `𝒢_{Cᵀ}`. -/
theorem existsUnique_right_eigenvector_C {n : ℕ} [NeZero n]
    {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hValid : IsValidWeightMatrices R Ctilde α β)
    (hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β)) :
    (∃! v : Fin n ⊕ Fin n → ℝ, (∀ a : Fin n ⊕ Fin n, 0 ≤ v a) ∧
      (∀ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a) ∧
      (∑ a : Fin n ⊕ Fin n, v a = n)) ∧
    (∀ v : Fin n ⊕ Fin n → ℝ, (∀ a : Fin n ⊕ Fin n, 0 ≤ v a) →
      (∀ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n, stateDecompMatrix Ctilde α β a b * v b = v a) →
      (∑ a : Fin n ⊕ Fin n, v a = n) → ∀ r : Fin n, (∀ b : Fin n ⊕ Fin n,
          Relation.ReflTransGen (fun a b' ↦ 0 < stateDecompMatrix Ctilde α β a b') (Sum.inl r) b) →
        0 < v (Sum.inl r)) := by
  let C := stateDecompMatrix Ctilde α β
  have hCT : Cᵀ ∈ Matrix.rowStochastic ℝ (Fin n ⊕ Fin n) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr
      hValid.stateDecompMatrix_mem_colStochastic
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by simp [Fintype.card_sum]; ring
  obtain ⟨r₀, _, hr₀C⟩ := hRoot; refine ⟨?_, fun v hvnn hvright hvsum r hr ↦ ?_⟩
  · obtain ⟨w, ⟨hw_nn, hw_left, hw_sum⟩, hw_uniq⟩ :=
      existsUnique_left_eigenvector_rowStochastic Cᵀ hCT hr₀C
    refine ⟨(2 : ℝ)⁻¹ • w, ⟨fun a ↦ mul_nonneg (by positivity) (hw_nn a),
      (stateDecompMatrix_conj C _).mpr (by simpa [smul_smul] using hw_left),
      by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw_sum, hcard]; ring⟩,
      fun v₁ ⟨hv₁_nn, hv₁_right, hv₁_sum⟩ ↦ ?_⟩
    have h2v := hw_uniq ((2 : ℝ) • v₁) ⟨fun a ↦ mul_nonneg zero_le_two (hv₁_nn a),
      (stateDecompMatrix_conj C v₁).mp hv₁_right, by simp [← Finset.mul_sum, hv₁_sum]; ring⟩
    ext a; have ha := congrFun h2v a; simp only [Pi.smul_apply, smul_eq_mul] at ha ⊢; linarith
  · have h2v_pos : 0 < ((2 : ℝ) • v) (Sum.inl r) :=
      left_eigenvector_pos_at_root Cᵀ hCT hr (fun a ↦ mul_nonneg zero_le_two (hvnn a))
        ((stateDecompMatrix_conj C v).mp hvright) (by simp [← Finset.mul_sum, hvsum]; ring)
    simp only [Pi.smul_apply, smul_eq_mul] at h2v_pos; linarith
/-- Positivity of `uᵀ T v = ∑ i, u i * v (Sum.inl i)` under Assumptions 2 and 3. -/
theorem u_dot_Tv_pos {n : ℕ} [NeZero n] {R Ctilde : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hValid : IsValidWeightMatrices R Ctilde α β)
    (hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β))
    {u : Fin n → ℝ} (hunn : ∀ i, 0 ≤ u i) (huR : ∀ j, ∑ i, u i * R i j = u j)
    (huSum : ∑ i, u i = n) {v : Fin n ⊕ Fin n → ℝ} (hvnn : ∀ a, 0 ≤ v a)
    (hvC : ∀ a, ∑ b, stateDecompMatrix Ctilde α β a b * v b = v a) (hvSum : ∑ a, v a = n) :
    0 < ∑ i : Fin n, u i * v (Sum.inl i) := by
  obtain ⟨r, hrR, hrC⟩ := hRoot; exact lt_of_lt_of_le (mul_pos
    ((existsUnique_left_eigenvector_R hValid ⟨r, hrR, hrC⟩).2 u hunn huR huSum r hrR)
    ((existsUnique_right_eigenvector_C hValid ⟨r, hrR, hrC⟩).2 v hvnn hvC hvSum r hrC))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hunn i) (hvnn (Sum.inl i))) (Finset.mem_univ r))
end Lemma1

/-! ### 3. Lemma 4 (`\label{lemma4}`): Contracting Vector Norms -/
section Lemma4
private lemma abs_sum_eq_sum_abs_mul_nonneg {ι : Type*} [Fintype ι]
    {b : ι → ℝ} (heq : |∑ m : ι, b m| = ∑ m : ι, |b m|) (m₁ m₂ : ι) : 0 ≤ b m₁ * b m₂ := by
  classical
  by_cases hm : m₁ = m₂
  · subst hm; exact mul_self_nonneg _
  · let R := (Finset.univ.erase m₁).erase m₂
    have hsplit (f : ι → ℝ) : ∑ m, f m = f m₁ + f m₂ + ∑ m ∈ R, f m := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁), ← Finset.add_sum_erase
        (Finset.univ.erase m₁) _ (Finset.mem_erase.mpr ⟨Ne.symm hm, Finset.mem_univ m₂⟩)]; ring
    have htri2 : |∑ m, b m| ≤ |b m₁ + b m₂| + ∑ m ∈ R, |b m| :=
      (hsplit b).symm ▸ (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    have hpair : |b m₁| + |b m₂| ≤ |b m₁ + b m₂| := by linarith [hsplit (fun m ↦ |b m|)]
    have hsq : (|b m₁| + |b m₂|) ^ 2 ≤ (b m₁ + b m₂) ^ 2 :=
      sq_abs (b m₁ + b m₂) ▸ by nlinarith [abs_nonneg (b m₁), abs_nonneg (b m₂)]
    nlinarith [sq_abs (b m₁), sq_abs (b m₂), mul_nonneg (abs_nonneg (b m₁)) (abs_nonneg (b m₂))]
section Helpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
  (hM : M ∈ Matrix.rowStochastic ℝ ι) (hdiag : ∀ i, 0 < M i i)
include hM hdiag
private lemma rowStochastic_pow_diag_pos (l : ι) (k : ℕ) : 0 < (M ^ k) l l :=
  Nat.recOn k (by simp) fun k ih ↦ by
    rw [pow_succ, Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos ih (hdiag l))
      (Finset.single_le_sum (f := fun j ↦ (M ^ k) l j * M j l)
        (fun j _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hM k))
          (Matrix.nonneg_of_mem_rowStochastic hM)) (Finset.mem_univ l))
private lemma rowStochastic_pow_pos_of_reachable {a b : ι}
    (hab : Relation.ReflTransGen (fun p q ↦ 0 < M q p) a b) : 0 < (M ^ Fintype.card ι) b a := by
  have hMnn {i j} : 0 ≤ M i j := Matrix.nonneg_of_mem_rowStochastic hM; let K := Fintype.card ι
  let reach (k : ℕ) := Finset.univ.filter fun q ↦ ∃ d ≤ k, 0 < (M ^ d) q a
  have hmono k : reach k ⊆ reach (k + 1) := fun q hq ↦ by
    obtain ⟨d, hdk, hd⟩ := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, d, Nat.le_succ_of_le hdk, hd⟩
  have hex_eq : ∃ k ≤ K, reach k = reach (k + 1) := by
    by_contra! hne; have hcard : ∀ k ≤ K + 1, k ≤ (reach k).card := fun k ↦
      Nat.recOn k (fun _ ↦ Nat.zero_le _) fun k ih hk ↦ Nat.succ_le_of_lt
        (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk)) (Finset.card_lt_card
          (ssubset_iff_subset_ne.mpr ⟨hmono k, hne k (Nat.le_of_succ_le_succ hk)⟩)))
    have := hcard (K + 1) le_rfl; have := Finset.card_le_univ (reach (K + 1)); omega
  obtain ⟨k, hkK, hkeq⟩ := hex_eq; have hb_mem : b ∈ reach k :=
    Relation.ReflTransGen.recOn hab
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, 0, Nat.zero_le k, by simp⟩)
      fun _ hpq ih ↦ by
        rw [hkeq]; obtain ⟨d, hdk, hd⟩ := (Finset.mem_filter.mp ih).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d + 1, Nat.succ_le_succ hdk, ?_⟩
        rw [pow_succ', Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos hpq hd)
          (Finset.single_le_sum (f := fun j ↦ M _ j * (M ^ d) j a)
            (fun x _ ↦ mul_nonneg hMnn
              (Matrix.nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hM d))) (Finset.mem_univ _))
  obtain ⟨d, hdk, hd⟩ := (Finset.mem_filter.mp hb_mem).2; have hdK : d ≤ K := hdk.trans hkK
  change 0 < (M ^ K) b a
  rw [show K = d + (K - d) from (Nat.add_sub_of_le hdK).symm, pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hd (rowStochastic_pow_diag_pos M hM hdiag a (K - d)))
    (Finset.single_le_sum (f := fun j ↦ (M ^ d) b j * (M ^ (K - d)) j a)
      (fun x _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hM d))
        (Matrix.nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hM (K - d)))) (Finset.mem_univ a))
private theorem exists_contracting_norm_rowStochastic [Nonempty ι] {r : ι}
    (hr : ∀ j, Relation.ReflTransGen (fun a b ↦ 0 < M b a) r j)
    {u : ι → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_left : ∀ j, ∑ i, u i * M i j = u j)
    (hu_sum : ∑ i, u i = Fintype.card ι) (hu_r : 0 < u r) :
    ∃ (ν : (ι → ℝ) → ℝ) (σ : ℝ), IsVectorNorm ν ∧ 0 ≤ σ ∧ σ < 1 ∧
      ∀ x : ι → ℝ, ν ((M - ((Fintype.card ι : ℝ)⁻¹) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
        σ * ν x := by
  let K := Fintype.card ι; have hKpos : 0 < K := Fintype.card_pos
  have hKrpos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos; let MK := M ^ K
  have hMK_stoch : MK ∈ Matrix.rowStochastic ℝ ι := Submonoid.pow_mem _ hM K
  have hMKnn {i j} : 0 ≤ MK i j := Matrix.nonneg_of_mem_rowStochastic hMK_stoch
  have hMK_col_r j : 0 < MK j r := rowStochastic_pow_pos_of_reachable M hM hdiag (hr j)
  have hMK_row_r l (hul : 0 < u l) : 0 < MK r l := rowStochastic_pow_pos_of_reachable M hM hdiag
    (reaches_root_of_left_eigenvector_pos M hM hr hu_nn hu_left hul)
  have hu_pow (m : ℕ) : ∀ j : ι, ∑ i, u i * (M ^ m) i j = u j :=
    Nat.recOn m (fun j ↦ by simp [Matrix.one_apply]) fun m ih j ↦ by
      simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ih, hu_left]
  have habs_MK (z : ι → ℝ) (i : ι) : |MK.mulVec z i| ≤ ∑ m, MK i m * |z m| :=
    (Finset.abs_sum_le_sum_abs (fun m ↦ MK i m * z m) Finset.univ).trans
      (Finset.sum_le_sum fun m _ ↦ by rw [abs_mul, abs_of_nonneg hMKnn])
  let wNorm (z : ι → ℝ) := ∑ j, u j * |z j|; let g (z : ι → ℝ) := wNorm z + ‖z‖
  have hw_nn z : 0 ≤ wNorm z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu_nn j) (abs_nonneg _)
  have hg_norm : IsVectorNorm g := ⟨fun z ↦ add_nonneg (hw_nn z) (norm_nonneg z),
    fun c z ↦ by
      simp only [g, wNorm, Pi.smul_apply, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs,
        mul_add, Finset.mul_sum]
      exact congrArg (· + |c| * ‖z‖) (Finset.sum_congr rfl fun j _ ↦ by ring),
    fun z₁ z₂ ↦ by
      have h1 : wNorm (z₁ + z₂) ≤ wNorm z₁ + wNorm z₂ := by
        simp only [wNorm, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ mul_add (u j) _ _ ▸
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (hu_nn j)
      linarith [norm_add_le z₁ z₂],
    fun z ↦ ⟨fun h0 ↦ norm_eq_zero.mp (by linarith [hw_nn z, norm_nonneg z]),
      fun h0 ↦ by simp [h0, g, wNorm]⟩⟩
  have hw_MK_eq (z : ι → ℝ) : ∑ j, u j * ∑ m, MK j m * |z m| = wNorm z := by
    dsimp [wNorm, MK]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hu_pow K]
  have hw_MK_le (z : ι → ℝ) : wNorm (MK.mulVec z) ≤ wNorm z :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (habs_MK z j) (hu_nn j)).trans_eq
      (hw_MK_eq z)
  have hlinf_MK_le (z : ι → ℝ) : ‖MK.mulVec z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ (Real.norm_eq_abs _).trans_le
      ((habs_MK z i).trans ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Real.norm_eq_abs (z j) ▸ norm_le_pi_norm z j) hMKnn).trans_eq
        (by rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hMK_stoch i, one_mul])))
  have hg_strict (z : ι → ℝ) (hzu : ∑ i, u i * z i = 0) (hzne : z ≠ 0) :
      g (MK.mulVec z) < g z := by
    by_cases hwpos : 0 < wNorm z
    · refine add_lt_add_of_lt_of_le ?_ (hlinf_MK_le z); by_contra! hge
      have hr_row_eq : |∑ m, MK r m * z m| = ∑ m, MK r m * |z m| := by
        by_contra! hne_r
        have hlt_r := lt_of_le_of_ne (by simpa [Matrix.mulVec, dotProduct] using habs_MK z r) hne_r
        linarith [(Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (habs_MK z j) (hu_nn j))
          ⟨r, Finset.mem_univ r, mul_lt_mul_of_pos_left hlt_r hu_r⟩).trans_eq (hw_MK_eq z)]
      have hr_row_eq' : |∑ m, MK r m * z m| = ∑ m, |MK r m * z m| := hr_row_eq.trans
        (Finset.sum_congr rfl fun m _ ↦ by rw [abs_mul, abs_of_nonneg hMKnn])
      have hpair_sign l₁ l₂ (hul₁ : 0 < u l₁) (hul₂ : 0 < u l₂) : 0 ≤ z l₁ * z l₂ :=
        (mul_nonneg_iff_of_pos_left (mul_pos (hMK_row_r l₁ hul₁) (hMK_row_r l₂ hul₂))).mp
          ((show (MK r l₁ * MK r l₂) * (z l₁ * z l₂) = (MK r l₁ * z l₁) * (MK r l₂ * z l₂) by
            ring) ▸ abs_sum_eq_sum_abs_mul_nonneg hr_row_eq' l₁ l₂)
      have hex_l0 : ∃ l₀, 0 < u l₀ ∧ z l₀ ≠ 0 := by
        by_contra! hall0; linarith [(Finset.sum_eq_zero fun l _ ↦ by
          by_cases hul : 0 < u l
          · simp [hall0 l hul]
          · simp [le_antisymm (not_lt.mp hul) (hu_nn l)] : wNorm z = 0)]
      obtain ⟨l₀, hul₀, hzl₀⟩ := hex_l0
      have hsum_sign : ∑ l, u l * (z l₀ * z l) = 0 := by
        simp_rw [mul_left_comm (u _), ← Finset.mul_sum, hzu, mul_zero]
      have hterm0 : u l₀ * (z l₀ * z l₀) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ by
        by_cases hul : 0 < u l
        · exact mul_nonneg hul.le (hpair_sign l₀ l hul₀ hul)
        · simp [le_antisymm (not_lt.mp hul) (hu_nn l)]).mp hsum_sign l₀ (Finset.mem_univ l₀)
      exact hzl₀ (mul_self_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left hul₀.ne'))
    · refine add_lt_add_of_le_of_lt (hw_MK_le z) ?_
      have hzr0 : z r = 0 := abs_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ mul_nonneg (hu_nn j) (abs_nonneg _)).mp (le_antisymm (not_lt.mp hwpos) (hw_nn z))
        r (Finset.mem_univ r))).resolve_left hu_r.ne')
      have hlinf_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne; rw [pi_norm_lt_iff hlinf_pos]; intro i
      have herase : ∑ m, MK i m * |z m| = ∑ m ∈ Finset.univ.erase r, MK i m * |z m| := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hzr0, abs_zero, mul_zero,
          zero_add]
      have hsum_ub : ∑ m ∈ Finset.univ.erase r, MK i m * |z m| ≤ (1 - MK i r) * ‖z‖ :=
        (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (Real.norm_eq_abs (z m) ▸ norm_le_pi_norm z m) hMKnn).trans_eq (by
            rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ r),
              Matrix.sum_row_of_mem_rowStochastic hMK_stoch i])
      exact (Real.norm_eq_abs _).trans_lt ((habs_MK z i).trans_lt (herase ▸ hsum_ub.trans_lt
        ((mul_lt_mul_of_pos_right (by linarith [hMK_col_r i]) hlinf_pos).trans_eq (one_mul _))))
  let SH : Set (ι → ℝ) := {z | ∑ i, u i * z i = 0 ∧ g z = 1}
  have hunit_mem {z : ι → ℝ} (hzu : ∑ i, u i * z i = 0) (hzne : z ≠ 0) : (g z)⁻¹ • z ∈ SH :=
    ⟨by simp [Pi.smul_apply, smul_eq_mul, mul_left_comm (u _), ← Finset.mul_sum, hzu], by
      have hgz := hg_norm.pos_of_ne_zero hzne
      rw [hg_norm.smul, abs_of_pos (inv_pos.mpr hgz), inv_mul_cancel₀ hgz.ne']⟩
  have hγ_bound : ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      ∀ z : ι → ℝ, ∑ i, u i * z i = 0 → g (MK.mulVec z) ≤ γ * g z := by
    by_cases hSH_ne : SH.Nonempty
    · have hSH_comp : IsCompact SH := (hg_norm.isCompact_le 1).of_isClosed_subset
        ((isClosed_eq (continuous_sum_apply Finset.univ (fun i x ↦ u i * x)
          fun _ _ ↦ continuous_const.mul continuous_id) continuous_const).inter
          (isClosed_eq hg_norm.continuous continuous_const)) fun _ hz ↦ hz.2.le
      obtain ⟨z₀, hz₀SH, hz₀max⟩ := hSH_comp.exists_isMaxOn hSH_ne (hg_norm.continuous.comp
        (Matrix.mulVecLin MK).continuous_of_finiteDimensional).continuousOn
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
        have h0' : g z₀ = 0 := by simp [h0, hg_norm.zero]
        linarith [hz₀SH.2]
      refine ⟨g (MK.mulVec z₀), hg_norm.nonneg _, (hg_strict z₀ hz₀SH.1 hz₀_ne).trans_eq hz₀SH.2,
        fun z hzu ↦ ?_⟩; by_cases hz0 : z = 0
      · simp [hz0, Matrix.mulVec_zero, hg_norm.zero]
      · have hgz : 0 < g z := hg_norm.pos_of_ne_zero hz0
        have hmax := hz₀max (hunit_mem hzu hz0); dsimp at hmax
        rw [Matrix.mulVec_smul, hg_norm.smul, abs_of_pos (inv_pos.mpr hgz)] at hmax
        exact mul_comm (g (MK.mulVec z₀)) _ ▸ (inv_mul_le_iff₀ hgz).mp hmax
    · refine ⟨0, le_rfl, zero_lt_one, fun z hzu ↦ ?_⟩; by_cases hz0 : z = 0
      · simp [hz0, Matrix.mulVec_zero, hg_norm.zero]
      · exact absurd ⟨_, hunit_mem hzu hz0⟩ hSH_ne
  obtain ⟨γ, _, hγ1, hγ_spec⟩ := hγ_bound; let ρ := max γ (1 / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let σ := ρ ^ ((1 : ℝ) / (K : ℝ)); have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hρ_pos _
  have hσ_lt1 : σ < 1 := Real.rpow_lt_one hρ_pos.le (max_lt hγ1 (by norm_num)) (by positivity)
  have hγ_le_σK : γ ≤ σ ^ K := (le_max_left γ (1 / 2)).trans_eq (by
    dsimp [σ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, one_div_mul_cancel hKrpos.ne',
      Real.rpow_one])
  let P : Matrix ι ι ℝ := M - ((K : ℝ)⁻¹) • Matrix.vecMulVec (fun _ ↦ 1) u
  have hP_mul (x : ι → ℝ) :
      P.mulVec x = M.mulVec x - (((K : ℝ)⁻¹ * ∑ j, u j * x j) • fun _ ↦ 1) := by
    ext i; simp only [P, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]; ring_nf
  have hP_one : P.mulVec (fun _ ↦ 1) = 0 := by
    rw [hP_mul]; ext i; simp only [Matrix.mulVec, dotProduct, mul_one,
      Matrix.sum_row_of_mem_rowStochastic hM i, hu_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    change 1 - (K : ℝ)⁻¹ * K = 0; rw [inv_mul_cancel₀ hKrpos.ne', sub_self]
  have hu_P (x : ι → ℝ) : ∑ i, u i * P.mulVec x i = 0 := by
    rw [hP_mul]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hu_sum]
    have h1 : ∑ i, u i * M.mulVec x i = ∑ j, u j * x j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, hu_left]
    rw [h1]; change (∑ j, u j * x j) - (K : ℝ) * ((K : ℝ)⁻¹ * ∑ j, u j * x j) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hKrpos.ne', one_mul, sub_self]
  have hPK_eq (z : ι → ℝ) (hzu : ∑ i, u i * z i = 0) : (P ^ K).mulVec z = MK.mulVec z :=
    (Nat.recOn (motive := fun m ↦ ∀ z, ∑ i, u i * z i = 0 → (P ^ m).mulVec z = (M ^ m).mulVec z) K
      (fun _ _ ↦ by simp) fun m ih z hzu ↦ by
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih z hzu, pow_succ', ← Matrix.mulVec_mulVec, hP_mul]
        have hMzu : ∑ i, u i * ((M ^ m).mulVec z i) = 0 := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
          simp_rw [← mul_assoc, ← Finset.sum_mul, hu_pow m]; exact hzu
        rw [hMzu, mul_zero, zero_smul, sub_zero]) z hzu
  have hPK_one : (P ^ K).mulVec (fun _ ↦ 1) = 0 := by
    rw [show K = (K - 1) + 1 from (Nat.sub_add_cancel hKpos).symm, pow_add, pow_one,
      ← Matrix.mulVec_mulVec, hP_one, Matrix.mulVec_zero]
  let w2 : ℝ := (K + 1 : ℝ) / (K : ℝ); have hw2_pos : 0 < w2 := by positivity
  let ν₀ (x : ι → ℝ) := ∑ m ∈ Finset.range K, σ ^ (-(m : ℤ)) * g ((P ^ m).mulVec x)
  let ν (x : ι → ℝ) := ν₀ x + w2 * |∑ i, u i * x i|
  have hν₀_nn x : 0 ≤ ν₀ x :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (zpow_nonneg hσ_pos.le _) (hg_norm.nonneg _)
  have hν_norm : IsVectorNorm ν :=
    ⟨fun x ↦ add_nonneg (hν₀_nn x) (mul_nonneg hw2_pos.le (abs_nonneg _)), fun c x ↦ by
       simp only [ν, ν₀, Matrix.mulVec_smul, hg_norm.smul, Pi.smul_apply, smul_eq_mul, mul_add,
         Finset.mul_sum]
       refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ by ring) ?_
       have hsum : ∑ i, u i * (c * x i) = c * ∑ i, u i * x i := by
         rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
       rw [hsum, abs_mul]; ring,
     fun x y ↦ by
       have h1 : ν₀ (x + y) ≤ ν₀ x + ν₀ y := by
         simp only [ν₀, ← Finset.sum_add_distrib, Matrix.mulVec_add]
         exact Finset.sum_le_sum fun m _ ↦ mul_add (σ ^ (-(m : ℤ))) _ _ ▸
           mul_le_mul_of_nonneg_left (hg_norm.add_le _ _) (zpow_nonneg hσ_pos.le _)
       simp only [ν, Pi.add_apply, mul_add, Finset.sum_add_distrib]
       linarith [mul_le_mul_of_nonneg_left
         (abs_add_le (∑ i, u i * x i) (∑ i, u i * y i)) hw2_pos.le],
     fun x ↦ ⟨fun h0 ↦ by
       have hν₀0 : ν₀ x = 0 := by
         linarith [hν₀_nn x, mul_nonneg hw2_pos.le (abs_nonneg (∑ i, u i * x i))]
       have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
         mul_nonneg (zpow_nonneg hσ_pos.le _) (hg_norm.nonneg _)).mp hν₀0 0
           (Finset.mem_range.mpr hKpos)
       simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, pow_zero, Matrix.one_mulVec] at hm0
       exact (hg_norm.eq_zero_iff x).mp hm0, fun h0 ↦ by simp [ν, ν₀, h0, hg_norm.zero]⟩⟩
  refine ⟨ν, σ, hν_norm, hσ_pos.le, hσ_lt1, fun x ↦ ?_⟩
  let a (m : ℕ) := σ ^ (-(m : ℤ)) * g ((P ^ m).mulVec x)
  have hshift : ν (P.mulVec x) = σ * ∑ m ∈ Finset.range K, a (m + 1) := by
    simp only [ν, ν₀, hu_P x, abs_zero, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [a]; rw [Matrix.mulVec_mulVec, ← pow_succ]
    rw [show -(m : ℤ) = 1 + -((m : ℤ) + 1) by ring, zpow_add₀ hσ_pos.ne', zpow_one]; ring
  have htele := Finset.sum_range_sub a K; rw [Finset.sum_sub_distrib] at htele
  let c : ℝ := (K : ℝ)⁻¹ * ∑ i, u i * x i; let z : ι → ℝ := x - c • (fun _ ↦ 1)
  have hzu : ∑ i, u i * z i = 0 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hu_sum]
    change (∑ i, u i * x i) - (K : ℝ) * ((K : ℝ)⁻¹ * ∑ i, u i * x i) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hKrpos.ne', one_mul, sub_self]
  have hPKx : (P ^ K).mulVec x = MK.mulVec z := by
    rw [show x = z + c • (fun _ ↦ 1) by simp [z], Matrix.mulVec_add, Matrix.mulVec_smul,
      hPK_one, smul_zero, add_zero, hPK_eq z hzu]
  have hgz_le : g z ≤ g x + w2 * |∑ i, u i * x i| := by
    have h1 : g z ≤ g x + |c| * g (fun _ ↦ 1) := by
      simpa [z, sub_eq_add_neg, hg_norm.neg, hg_norm.smul] using
        hg_norm.add_le x (-(c • (fun _ : ι ↦ (1 : ℝ))))
    have hc_eq : |c| * g (fun _ ↦ 1) = w2 * |∑ i, u i * x i| :=
      (congrArg (|c| * ·) (by simp [g, pi_norm_const, wNorm, hu_sum, K] :
        g (fun _ ↦ 1) = (K : ℝ) + 1)).trans (by
        dsimp [c, w2]; rw [abs_mul, abs_of_pos (inv_pos.mpr hKrpos)]; ring)
    linarith
  have haK : a K ≤ g z := by
    change σ ^ (-(K : ℤ)) * g ((P ^ K).mulVec x) ≤ g z
    exact (mul_le_mul_of_nonneg_left ((hPKx ▸ hγ_spec z hzu).trans
      (mul_le_mul_of_nonneg_right hγ_le_σK (hg_norm.nonneg z))) (zpow_nonneg hσ_pos.le _)).trans_eq
      (by rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hσ_pos.ne', neg_add_cancel,
        zpow_zero, one_mul])
  have ha0 : a 0 = g x := by simp [a]
  rw [hshift, show ν x = (∑ m ∈ Finset.range K, a m) + w2 * |∑ i, u i * x i| from rfl]
  exact mul_le_mul_of_nonneg_left (by linarith) hσ_pos.le
end Helpers
/-- `Matrix.realSpectralRadius` and `Matrix.perronRoot` coincide definitionally on real matrices. -/
theorem realSpectralRadius_eq_perronRoot {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    M.realSpectralRadius = M.perronRoot := by
  rw [Matrix.realSpectralRadius_def, Matrix.perronRoot_def]; rfl
private lemma linftyOpNorm_mulVec_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ‖A.mulVec x‖ ≤ A.linftyOpNorm * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg A.linftyOpNorm_nonneg (norm_nonneg x))]; intro i
  have hrow : ‖(A.mulVec x) i‖ ≤ (∑ j : ι, |A i j|) * ‖x‖ := by
    simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _))
  have hsup : ∑ j : ι, |A i j| ≤ A.linftyOpNorm := by
    rw [Matrix.linftyOpNorm_def]
    have hle : ∑ j : ι, ‖A i j‖₊ ≤ Finset.univ.sup fun a : ι ↦ ∑ j : ι, ‖A a j‖₊ :=
      Finset.le_sup (f := fun a : ι ↦ ∑ j : ι, ‖A a j‖₊) (Finset.mem_univ i)
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [← Real.norm_eq_abs, ← coe_nnNorm]).trans_le
      (by simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle)
  exact hrow.trans (mul_le_mul_of_nonneg_right hsup (norm_nonneg x))
private lemma realSpectralRadius_le_of_isVectorNorm_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hcontr : ∀ x, ν (P.mulVec x) ≤ σ * ν x) : P.realSpectralRadius ≤ σ := by
  classical
  have hpow : ∀ k : ℕ, ∀ x : ι → ℝ, ν ((P ^ k).mulVec x) ≤ σ ^ k * ν x := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hcontr _).trans ((mul_le_mul_of_nonneg_left (ih x) hσ0).trans_eq (by ring))
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := hν.exists_pos_bounds_l2VecNorm
  let C : ℝ := max 1 ((Fintype.card ι : ℝ) * (c₁⁻¹ * c₂))
  have hC_ge : 1 ≤ C := le_max_left _ _; have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  have hlinf_bd (k : ℕ) : (P ^ k).linftyOpNorm ≤ C * σ ^ k := by
    rw [Matrix.linftyOpNorm_def]
    have hrhs_nn : 0 ≤ (Fintype.card ι : ℝ) * (c₁⁻¹ * c₂) * σ ^ k := by positivity
    have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖(P ^ k) i j‖₊) ≤
        Real.toNNReal ((Fintype.card ι : ℝ) * (c₁⁻¹ * c₂) * σ ^ k) := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hrhs_nn, NNReal.coe_sum]
      calc ∑ j : ι, (‖(P ^ k) i j‖₊ : ℝ)
          = ∑ j : ι, |(P ^ k) i j| := Finset.sum_congr rfl fun _ _ ↦ by
              rw [coe_nnNorm, Real.norm_eq_abs]
        _ ≤ ∑ _ : ι, (c₁⁻¹ * c₂) * σ ^ k := Finset.sum_le_sum fun j _ ↦ by
              let ej : ι → ℝ := Pi.single j 1
              have hej_l2 : l2VecNorm ej = 1 := by simp [ej, l2VecNorm_def, Pi.single_apply]
              have h1 : |(P ^ k) i j| ≤ l2VecNorm ((P ^ k).mulVec ej) := by
                have hmv : ((P ^ k).mulVec ej) i = (P ^ k) i j := by
                  simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
                exact hmv ▸ abs_apply_le_l2VecNorm _ i
              have h2 : l2VecNorm ((P ^ k).mulVec ej) ≤ c₁⁻¹ * ν ((P ^ k).mulVec ej) :=
                (le_inv_mul_iff₀ hc₁).mpr (hbounds _).1
              have h3 : c₁⁻¹ * ν ((P ^ k).mulVec ej) ≤ c₁⁻¹ * (σ ^ k * ν ej) :=
                mul_le_mul_of_nonneg_left (hpow k ej) (inv_nonneg.mpr hc₁.le)
              have h4 : c₁⁻¹ * (σ ^ k * ν ej) ≤ c₁⁻¹ * (σ ^ k * (c₂ * l2VecNorm ej)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbounds ej).2
                  (pow_nonneg hσ0 k)) (inv_nonneg.mpr hc₁.le)
              rw [hej_l2, mul_one] at h4
              exact (h1.trans (h2.trans (h3.trans h4))).trans_eq (by ring)
        _ = (Fintype.card ι : ℝ) * (c₁⁻¹ * c₂) * σ ^ k := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hsup' := (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal _ hrhs_nn)
    exact hsup'.trans (mul_le_mul_of_nonneg_right
      (le_max_right 1 ((Fintype.card ι : ℝ) * (c₁⁻¹ * c₂))) (pow_nonneg hσ0 k))
  have hroot_bd : ∀ᶠ k : ℕ in atTop,
      ((P ^ k).linftyOpNorm) ^ (1 / (k : ℝ)) ≤ C ^ (1 / (k : ℝ)) * σ := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hpow_le := Real.rpow_le_rpow (P ^ k).linftyOpNorm_nonneg (hlinf_bd k)
      (div_nonneg zero_le_one hk_pos.le)
    rw [Real.mul_rpow hC_pos.le (pow_nonneg hσ0 k),
      show (1 : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ by rw [one_div],
      Real.pow_rpow_inv_natCast hσ0 (Nat.ne_of_gt hk)] at hpow_le
    simpa [one_div] using hpow_le
  have htend_rhs : Tendsto (fun k : ℕ ↦ C ^ (1 / (k : ℝ)) * σ) atTop (𝓝 (1 * σ)) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ C ^ (1 / (k : ℝ))) atTop (𝓝 (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    simpa using hpow0.mul tendsto_const_nhds
  rw [one_mul] at htend_rhs
  exact le_of_tendsto_of_tendsto (Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius P)
    htend_rhs hroot_bd
private lemma exists_contracting_norm_near_of_realSpectralRadius_lt_one {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.realSpectralRadius < 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ (ν : (ι → ℝ) → ℝ) (σ : ℝ), IsVectorNorm ν ∧
      0 ≤ σ ∧ σ < 1 ∧ P.realSpectralRadius ≤ σ ∧ σ < P.realSpectralRadius + ε ∧
      ∀ x : ι → ℝ, ν (P.mulVec x) ≤ σ * ν x := by
  classical
  let σ : ℝ := P.realSpectralRadius + min (ε / 2) ((1 - P.realSpectralRadius) / 2)
  have hmin_pos : 0 < min (ε / 2) ((1 - P.realSpectralRadius) / 2) :=
    lt_min (half_pos hε) (half_pos (sub_pos.mpr hP))
  have hPσ : P.realSpectralRadius < σ := lt_add_of_pos_right _ hmin_pos
  have hσ_pos : 0 < σ := lt_of_le_of_lt P.realSpectralRadius_nonneg hPσ
  have hσ_lt1 : σ < 1 := by
    have : min (ε / 2) ((1 - P.realSpectralRadius) / 2) ≤ (1 - P.realSpectralRadius) / 2 :=
      min_le_right _ _
    linarith
  have hσ_eps : σ < P.realSpectralRadius + ε := by
    have : min (ε / 2) ((1 - P.realSpectralRadius) / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius P).eventually (gt_mem_nhds hPσ)
  let K : ℕ := max N₀ 1; have hK_pos : 0 < K := Nat.lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKr_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hPK_norm : (P ^ K).linftyOpNorm ≤ σ ^ K := by
    have hnn := (P ^ K).linftyOpNorm_nonneg
    have h1 := (hN₀ K (le_max_left _ _)).le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hKr_pos.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hKr_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h2
  let ν (x : ι → ℝ) : ℝ := ∑ m ∈ Finset.range K, σ ^ (-(m : ℤ)) * ‖(P ^ m).mulVec x‖
  have hν_norm : IsVectorNorm ν := ⟨fun x ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (zpow_nonneg hσ_pos.le _) (norm_nonneg _),
    fun c x ↦ by
      simp only [ν, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring,
    fun x y ↦ by
      simp only [ν, Matrix.mulVec_add, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ ↦ mul_add (σ ^ (-(m : ℤ))) _ _ ▸
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (zpow_nonneg hσ_pos.le _),
    fun x ↦ ⟨fun h0 ↦ by
      have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (zpow_nonneg hσ_pos.le _) (norm_nonneg _)).mp h0 0
          (Finset.mem_range.mpr hK_pos)
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, pow_zero, Matrix.one_mulVec,
        norm_eq_zero] at hm0
      exact hm0, fun h0 ↦ by simp [ν, h0]⟩⟩
  refine ⟨ν, σ, hν_norm, hσ_pos.le, hσ_lt1, hPσ.le, hσ_eps, fun x ↦ ?_⟩
  let a (m : ℕ) : ℝ := σ ^ (-(m : ℤ)) * ‖(P ^ m).mulVec x‖
  have hshift : ν (P.mulVec x) = σ * ∑ m ∈ Finset.range K, a (m + 1) := by
    simp only [ν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [a]; rw [Matrix.mulVec_mulVec, ← pow_succ]
    rw [show -(m : ℤ) = 1 + -((m : ℤ) + 1) by ring, zpow_add₀ hσ_pos.ne', zpow_one]; ring
  have htele := Finset.sum_range_sub a K; rw [Finset.sum_sub_distrib] at htele
  have haK : a K ≤ a 0 := by
    have ha0 : a 0 = ‖x‖ := by simp [a]
    have hbd : ‖(P ^ K).mulVec x‖ ≤ σ ^ K * ‖x‖ :=
      (linftyOpNorm_mulVec_le (P ^ K) x).trans (mul_le_mul_of_nonneg_right hPK_norm (norm_nonneg x))
    rw [ha0]; dsimp [a]
    exact (mul_le_mul_of_nonneg_left hbd (zpow_nonneg hσ_pos.le _)).trans_eq
      (by rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hσ_pos.ne', neg_add_cancel,
        zpow_zero, one_mul])
  rw [hshift]; exact mul_le_mul_of_nonneg_left (by linarith) hσ_pos.le
/-- Lemma 4 (`\label{lemma4}`, part 1): spectral radius `ρ(R - 1_n uᵀ / n) < 1` and contracting
vector norm `normR` with `σ_R < 1` arbitrarily close to `ρ(R - 1_n uᵀ / n)`. -/
theorem exists_contracting_norm_R {n : ℕ} [NeZero n] {R Ctilde : Matrix (Fin n) (Fin n) ℝ}
    {α β : Fin n → ℝ} (hValid : IsValidWeightMatrices R Ctilde α β)
    (hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β))
    {u : Fin n → ℝ} (hunn : ∀ i, 0 ≤ u i) (huR : ∀ j, ∑ i, u i * R i j = u j)
    (huSum : ∑ i, u i = n) :
    let P_R := R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u
    P_R.realSpectralRadius < 1 ∧
    ∀ {ε : ℝ}, 0 < ε → ∃ (normR : (Fin n → ℝ) → ℝ) (σ_R : ℝ), IsVectorNorm normR ∧
      0 ≤ σ_R ∧ σ_R < 1 ∧ P_R.realSpectralRadius ≤ σ_R ∧
      σ_R < P_R.realSpectralRadius + ε ∧
      ∀ x : Fin n → ℝ, normR (P_R.mulVec x) ≤ σ_R * normR x := by
  dsimp only; obtain ⟨r, hrR, hrC⟩ := hRoot
  obtain ⟨ν₀, σ₀, hν₀, hσ₀0, hσ₀1, hcontr₀⟩ := exists_contracting_norm_rowStochastic R
    hValid.1 hValid.2.1 hrR hunn huR (by simpa using huSum)
    ((existsUnique_left_eigenvector_R hValid ⟨r, hrR, hrC⟩).2 u hunn huR huSum r hrR)
  have hP_lt : (R - (1 / (n : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).realSpectralRadius < 1 :=
    (realSpectralRadius_le_of_isVectorNorm_mulVec hν₀ hσ₀0
      (by simpa [one_div] using hcontr₀)).trans_lt hσ₀1
  exact ⟨hP_lt, fun {ε} hε ↦ exists_contracting_norm_near_of_realSpectralRadius_lt_one hP_lt hε⟩
/-- Lemma 4 (`\label{lemma4}`, part 2): spectral radius `ρ(C - v 1_{2n}ᵀ / n) < 1` and contracting
vector norm `normC` with `σ_C < 1` arbitrarily close to `ρ(C - v 1_{2n}ᵀ / n)`. -/
theorem exists_contracting_norm_C {n : ℕ} [NeZero n] {R Ctilde : Matrix (Fin n) (Fin n) ℝ}
    {α β : Fin n → ℝ} (hValid : IsValidWeightMatrices R Ctilde α β)
    (hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β))
    {v : Fin n ⊕ Fin n → ℝ} (hvnn : ∀ a, 0 ≤ v a)
    (hvC : ∀ a, ∑ b, stateDecompMatrix Ctilde α β a b * v b = v a) (hvSum : ∑ a, v a = n) :
    let P_C := stateDecompMatrix Ctilde α β - (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
    P_C.realSpectralRadius < 1 ∧
    ∀ {ε : ℝ}, 0 < ε → ∃ (normC : (Fin n ⊕ Fin n → ℝ) → ℝ) (σ_C : ℝ), IsVectorNorm normC ∧
      0 ≤ σ_C ∧ σ_C < 1 ∧ P_C.realSpectralRadius ≤ σ_C ∧
      σ_C < P_C.realSpectralRadius + ε ∧
      ∀ y : Fin n ⊕ Fin n → ℝ, normC (P_C.mulVec y) ≤ σ_C * normC y := by
  dsimp only; let C := stateDecompMatrix Ctilde α β; obtain ⟨r, hrR, hrC⟩ := hRoot
  obtain ⟨ν, σ_C, hν, hσ0, hσ1, hcontr⟩ := exists_contracting_norm_rowStochastic Cᵀ
    (Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr
      hValid.stateDecompMatrix_mem_colStochastic)
    (fun a ↦ by simpa [Matrix.transpose_apply] using hValid.stateDecompMatrix_diag_pos a)
    hrC (fun a ↦ mul_nonneg zero_le_two (hvnn a)) ((stateDecompMatrix_conj C v).mp hvC)
    (by simp [← Finset.mul_sum, hvSum]; ring) (mul_pos zero_lt_two
      ((existsUnique_right_eigenvector_C hValid ⟨r, hrR, hrC⟩).2 v hvnn hvC hvSum r hrC))
  let PC := C - (1 / (n : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
  have hPCT : PCᵀ = Cᵀ - ((Fintype.card (Fin n ⊕ Fin n) : ℝ)⁻¹) •
      Matrix.vecMulVec (fun _ ↦ 1) ((2 : ℝ) • v) := by
    have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
      simp [Fintype.card_sum]; ring
    ext a b; simp only [PC, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_one, hcard]; field_simp
  have hcontrPC : ∀ y : Fin n ⊕ Fin n → ℝ, (IsVectorNorm.dual ν) (PC.mulVec y) ≤
      σ_C * (IsVectorNorm.dual ν) y := fun y ↦ IsVectorNorm.dual_le hν _ fun x hx ↦ by
    have hdot : ∑ a, (PC.mulVec y) a * x a = ∑ b, y b * (PCᵀ.mulVec x) b := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    exact hdot ▸ (hν.dual_dot_le y (PCᵀ.mulVec x)).trans ((mul_le_mul_of_nonneg_left
      ((hPCT ▸ hcontr x).trans (mul_le_of_le_one_right hσ0 hx))
      (hν.dual_isVectorNorm.nonneg y)).trans_eq (mul_comm _ _))
  have hPC_lt : PC.realSpectralRadius < 1 :=
    (realSpectralRadius_le_of_isVectorNorm_mulVec hν.dual_isVectorNorm hσ0 hcontrPC).trans_lt hσ1
  exact ⟨hPC_lt, fun {ε} hε ↦ exists_contracting_norm_near_of_realSpectralRadius_lt_one hPC_lt hε⟩
end Lemma4
/-! ### 4. Lemma 5 (`\label{lemma5}`): Matrix-Action and Rank-One Norm Bounds -/
/-- Generalized Lemma 5 (`\label{lemma5}`, part 1) for rectangular matrices `W : Matrix ι κ ℝ`. -/
theorem inducedMatNorm_matAct_le₂ {ι κ : Type*} [Fintype κ] {p : ℕ}
    {ν₁ : (ι → ℝ) → ℝ} {ν₂ : (κ → ℝ) → ℝ} (hν₁ : IsVectorNorm ν₁) (hν₂ : IsVectorNorm ν₂)
    (W : Matrix ι κ ℝ) (X : κ → EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm ν₁ (matAct W X) ≤ inducedOpNorm₂ ν₁ ν₂ W * inducedMatNorm ν₂ X := by
  suffices hsq : (inducedMatNorm ν₁ (matAct W X)) ^ 2 ≤
      (inducedOpNorm₂ ν₁ ν₂ W * inducedMatNorm ν₂ X) ^ 2 by
    nlinarith [inducedMatNorm_nonneg ν₁ (matAct W X),
      mul_nonneg (inducedOpNorm₂_nonneg hν₁ hν₂ W) (inducedMatNorm_nonneg ν₂ X)]
  rw [inducedMatNorm_sq, mul_pow, inducedMatNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [show (fun i : ι ↦ matAct W X i r) = W.mulVec (fun j : κ ↦ X j r) from
    funext fun i ↦ by simp [matAct_apply, Matrix.mulVec, dotProduct]]
  have hle := inducedOpNorm₂_mulVec_le hν₁ hν₂ W (fun j : κ ↦ X j r)
  nlinarith [hν₁.nonneg (W.mulVec (fun j : κ ↦ X j r)), inducedOpNorm₂_nonneg hν₁ hν₂ W,
    hν₂.nonneg (fun j : κ ↦ X j r)]
/-- Lemma 5 (`\label{lemma5}`, part 1): `‖W X‖ ≤ ‖W‖ ‖X‖` for square `W : Matrix ι ι ℝ`. -/
theorem inducedMatNorm_matAct_le {ι : Type*} [Fintype ι] {p : ℕ} {ν : (ι → ℝ) → ℝ}
    (hν : IsVectorNorm ν) (W : Matrix ι ι ℝ) (X : ι → EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm ν (matAct W X) ≤ inducedOpNorm ν W * inducedMatNorm ν X :=
  inducedMatNorm_matAct_le₂ hν hν W X
/-- Lemma 5 (`\label{lemma5}`, part 2): `‖w xᵀ‖ = ν(w) ‖x‖₂` for rank-one matrix arrays. -/
theorem inducedMatNorm_rankOne_eq {ι : Type*} {p : ℕ} {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν)
    (w : ι → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    inducedMatNorm ν (fun i : ι ↦ w i • x) = ν w * ‖x‖ := by
  suffices hsq : (inducedMatNorm ν (fun i : ι ↦ w i • x)) ^ 2 = (ν w * ‖x‖) ^ 2 by
    nlinarith [inducedMatNorm_nonneg ν (fun i : ι ↦ w i • x),
      mul_nonneg (hν.nonneg w) (norm_nonneg x)]
  rw [inducedMatNorm_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcol : (fun i : ι ↦ (w i • x) r) = (x r) • w := funext fun i ↦ by simp [mul_comm]
  simp only [hcol, hν.smul, Real.norm_eq_abs, sq_abs, mul_pow]; ring
/-! ### 5. Lemma 6 (`\label{lemma6}`): Norm Equivalence Constants -/
/-- Lemma 6 (`\label{lemma6}`): norm equivalence constants after positive rescaling. -/
theorem exists_norm_equivalence_constants {n : ℕ} {normR : (Fin n → ℝ) → ℝ}
    (hnormR : IsVectorNorm normR) {normC : (Fin n ⊕ Fin n → ℝ) → ℝ} (hnormC : IsVectorNorm normC) :
    ∃ (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ) (δ_CR δ_C2 δ_RC δ_R2 : ℝ),
      IsVectorNorm normR' ∧ IsVectorNorm normC' ∧
      (∃ cR > 0, normR' = fun x ↦ cR * normR x) ∧ (∃ cC > 0, normC' = fun y ↦ cC * normC y) ∧
      0 < δ_CR ∧ 0 < δ_C2 ∧ 0 < δ_RC ∧ 0 < δ_R2 ∧
      (∀ y : Fin n ⊕ Fin n → ℝ, normC' y ≤ δ_C2 * l2VecNorm y ∧ l2VecNorm y ≤ normC' y) ∧
      (∀ x : Fin n → ℝ, normR' x ≤ δ_R2 * l2VecNorm x ∧ l2VecNorm x ≤ normR' x) ∧
      (∀ y : Fin n ⊕ Fin n → ℝ, normR' (fun i ↦ y (Sum.inl i)) ≤ δ_RC * normC' y) ∧
      (∀ x : Fin n → ℝ, normC' (Sum.elim x 0) ≤ δ_CR * normR' x) ∧ (∀ y : Fin n ⊕ Fin n → ℝ,
        normC' y ≤ δ_CR * (normR' (fun i ↦ y (Sum.inl i)) + normR' (fun i ↦ y (Sum.inr i)))) := by
  obtain ⟨cR₁, hcR₁, cR₂, hcR₂, hbR⟩ := hnormR.exists_pos_bounds_l2VecNorm
  obtain ⟨cC₁, hcC₁, cC₂, hcC₂, hbC⟩ := hnormC.exists_pos_bounds_l2VecNorm
  let normR' (x : Fin n → ℝ) := cR₁⁻¹ * normR x
  let normC' (y : Fin n ⊕ Fin n → ℝ) := cC₁⁻¹ * normC y
  let δ_R2 := cR₁⁻¹ * cR₂; let δ_C2 := cC₁⁻¹ * cC₂
  have hδ_R2 : 0 < δ_R2 := mul_pos (inv_pos.mpr hcR₁) hcR₂
  have hδ_C2 : 0 < δ_C2 := mul_pos (inv_pos.mpr hcC₁) hcC₂
  have hbR' x : normR' x ≤ δ_R2 * l2VecNorm x ∧ l2VecNorm x ≤ normR' x :=
    ⟨(mul_assoc cR₁⁻¹ cR₂ _).symm ▸ mul_le_mul_of_nonneg_left (hbR x).2 (by positivity),
     (le_inv_mul_iff₀ hcR₁).mpr (hbR x).1⟩
  have hbC' y : normC' y ≤ δ_C2 * l2VecNorm y ∧ l2VecNorm y ≤ normC' y :=
    ⟨(mul_assoc cC₁⁻¹ cC₂ _).symm ▸ mul_le_mul_of_nonneg_left (hbC y).2 (by positivity),
     (le_inv_mul_iff₀ hcC₁).mpr (hbC y).1⟩
  have h_elim_l (x : Fin n → ℝ) : normC' (Sum.elim x 0) ≤ δ_C2 * normR' x := (hbC' _).1.trans
    ((show l2VecNorm (Sum.elim x (0 : Fin n → ℝ)) = l2VecNorm x by simp [l2VecNorm_def]).symm ▸
      mul_le_mul_of_nonneg_left (hbR' x).2 hδ_C2.le)
  have h_elim_r (x : Fin n → ℝ) : normC' (Sum.elim 0 x) ≤ δ_C2 * normR' x := (hbC' _).1.trans
    ((show l2VecNorm (Sum.elim (0 : Fin n → ℝ) x) = l2VecNorm x by simp [l2VecNorm_def]).symm ▸
      mul_le_mul_of_nonneg_left (hbR' x).2 hδ_C2.le)
  refine ⟨normR', normC', δ_C2, δ_C2, δ_R2, δ_R2, hnormR.smul_pos (inv_pos.mpr hcR₁),
    hnormC.smul_pos (inv_pos.mpr hcC₁), ⟨cR₁⁻¹, inv_pos.mpr hcR₁, rfl⟩,
    ⟨cC₁⁻¹, inv_pos.mpr hcC₁, rfl⟩, hδ_C2, hδ_C2, hδ_R2, hδ_R2, hbC', hbR', fun y ↦ ?_, h_elim_l,
    fun y ↦ ?_⟩
  · have hl2 : l2VecNorm (fun i ↦ y (Sum.inl i)) ≤ l2VecNorm y := by
      have hsq : (l2VecNorm (fun i ↦ y (Sum.inl i))) ^ 2 ≤ (l2VecNorm y) ^ 2 := by
        rw [l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]
        linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (y (Sum.inr i)))]
      nlinarith [l2VecNorm_nonneg (fun i ↦ y (Sum.inl i)), l2VecNorm_nonneg y]
    exact (hbR' _).1.trans ((mul_le_mul_of_nonneg_left hl2 hδ_R2.le).trans
      (mul_le_mul_of_nonneg_left (hbC' y).2 hδ_R2.le))
  · have htri := (hnormC.smul_pos (inv_pos.mpr hcC₁)).add_le
      (Sum.elim (fun i ↦ y (Sum.inl i)) (0 : Fin n → ℝ))
      (Sum.elim (0 : Fin n → ℝ) (fun i ↦ y (Sum.inr i)))
    have hy : y = (Sum.elim (fun i ↦ y (Sum.inl i)) (0 : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ) +
        Sum.elim (0 : Fin n → ℝ) (fun i ↦ y (Sum.inr i)) := funext fun a ↦ by cases a <;> simp
    rw [← hy] at htri
    linarith [h_elim_l (fun i ↦ y (Sum.inl i)), h_elim_r (fun i ↦ y (Sum.inr i))]
/-! ### 6. Lemma 8 (`\label{lm8}`, `(12)`): Young-Type Norm-Squared Bounds -/
/-- Lemma 8 (`\label{lm8}`, `(12)`): `‖U + V‖² ≤ τ' ‖U‖² + (τ' / (τ' - 1)) ‖V‖²` for `τ' > 1`. -/
theorem inducedMatNorm_add_sq_le {ι : Type*} {p : ℕ} {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν)
    (U V : ι → EuclideanSpace ℝ (Fin p)) {τ' : ℝ} (hτ : 1 < τ') : (inducedMatNorm ν (U + V)) ^ 2 ≤
      τ' * (inducedMatNorm ν U) ^ 2 + (τ' / (τ' - 1)) * (inducedMatNorm ν V) ^ 2 := by
  have hτ1 : 0 < τ' - 1 := sub_pos.mpr hτ
  rw [inducedMatNorm_sq, inducedMatNorm_sq, inducedMatNorm_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  set a : ℝ := ν (fun i ↦ U i r); set b : ℝ := ν (fun i ↦ V i r)
  have hab : (ν fun i ↦ ((U + V) i).ofLp r) ≤ a + b := hν.add_le (fun i ↦ U i r) (fun i ↦ V i r)
  have hsq1 : (ν (fun i ↦ (U + V) i r)) ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [hν.nonneg (fun i ↦ (U + V) i r), hν.nonneg (fun i ↦ U i r),
      hν.nonneg (fun i ↦ V i r)]
  have hdiv1 := (le_div_iff₀ hτ1).mpr (by nlinarith [sq_nonneg ((τ' - 1) * a - b)] :
    (2 * a * b) * (τ' - 1) ≤ ((τ' - 1) * a ^ 2) * (τ' - 1) + b ^ 2)
  rw [add_div, mul_div_cancel_right₀ _ hτ1.ne'] at hdiv1
  have hdiv2 : (τ' / (τ' - 1)) * b ^ 2 = b ^ 2 + b ^ 2 / (τ' - 1) := by
    rw [div_mul_eq_mul_div, show τ' * b ^ 2 = (τ' - 1) * b ^ 2 + b ^ 2 by ring,
      add_div, mul_div_cancel_left₀ _ hτ1.ne', add_comm]
  linarith
/-- Lemma 8 (`\label{lm8}`, part 2):
`‖U₁ + U₂ + U₃‖² ≤ τ₁ ‖U₁‖² + (2 τ₁ / (τ₁ - 1))(‖U₂‖² + ‖U₃‖²)` for `τ₁ > 1`. -/
theorem inducedMatNorm_add₃_sq_le {ι : Type*} {p : ℕ} {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν)
    (U₁ U₂ U₃ : ι → EuclideanSpace ℝ (Fin p)) {τ₁ : ℝ} (hτ : 1 < τ₁) :
    (inducedMatNorm ν (U₁ + U₂ + U₃)) ^ 2 ≤ τ₁ * (inducedMatNorm ν U₁) ^ 2 +
        (2 * τ₁ / (τ₁ - 1)) * ((inducedMatNorm ν U₂) ^ 2 + (inducedMatNorm ν U₃) ^ 2) := by
  have hτ1 : 0 < τ₁ - 1 := sub_pos.mpr hτ; rw [add_assoc]
  have h2 := inducedMatNorm_add_sq_le hν U₂ U₃ (by norm_num : (1 : ℝ) < 2); norm_num at h2
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith : 0 ≤ τ₁) hτ1.le)
  have hcoef : (τ₁ / (τ₁ - 1)) * (2 * ((inducedMatNorm ν U₂) ^ 2 + (inducedMatNorm ν U₃) ^ 2)) =
      (2 * τ₁ / (τ₁ - 1)) * ((inducedMatNorm ν U₂) ^ 2 + (inducedMatNorm ν U₃) ^ 2) := by
    field_simp
  linarith [inducedMatNorm_add_sq_le hν U₁ (U₂ + U₃) hτ]
/-- Lemma 8 (`\label{lm8}`, part 3): `‖U₁ + U₂ + U₃‖² ≤ 3 ‖U₁‖² + 3 ‖U₂‖² + 3 ‖U₃‖²`. -/
theorem inducedMatNorm_add₃_sq_le_three {ι : Type*} {p : ℕ} {ν : (ι → ℝ) → ℝ} (hν : IsVectorNorm ν)
    (U₁ U₂ U₃ : ι → EuclideanSpace ℝ (Fin p)) : (inducedMatNorm ν (U₁ + U₂ + U₃)) ^ 2 ≤
      3 * (inducedMatNorm ν U₁) ^ 2 + 3 * (inducedMatNorm ν U₂) ^ 2 +
        3 * (inducedMatNorm ν U₃) ^ 2 := by
  have h := inducedMatNorm_add₃_sq_le hν U₁ U₂ U₃ (by norm_num : (1 : ℝ) < 3)
  rw [show 2 * (3 : ℝ) / ((3 : ℝ) - 1) = 3 by norm_num] at h; linarith
end Papers.arxiv_2107_04370
