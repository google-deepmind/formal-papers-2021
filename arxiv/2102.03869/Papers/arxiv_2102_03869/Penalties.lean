module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Piecewise

/-!
# Structured Sparsity Penalties, Weighted Proximal Operators, and Reduction Lemmas

This module formalizes the structured sparsity-inducing penalties (mixed $\ell_1/\ell_2$ norm and
group Minimax Concave Penalty), proximal and weighted proximal objectives and operators, the
matrix square-root reduction from weighted to unweighted proximal operators, and the separable
group decomposition for diagonal preconditioners.

## Main declarations

- **Group restriction and penalties**: `groupRestrict`, `uniformGroupWeights`, `mixedL1L2`, `mcp`,
  `mcpQuadLift`, `groupMCP`, and their continuity, nonnegativity, convexity, and derivative lemmas.
- **Proximal and weighted proximal operators**: `proxObj`, `weightedProxObj`,
  `diagWeightedProxObj`, `proxSet`, `weightedProxSet`, `diagWeightedProxSet`, `prox`,
  `weightedProx`, `diagWeightedProx`, and existence (`nonempty_weightedProxSet_of_posDef`,
  `nonempty_diagWeightedProxSet_of_pos`, `nonempty_proxSet`).
- **Weighted-to-unweighted proximal reduction**: `posDefSqrt`, `posDefInvSqrt`,
  `isMinOn_weightedProxObj_iff_posDefSqrt`, `weightedProxSet_eq_image_posDefInvSqrt_proxSet`,
  `weightedProx_eq_posDefSqrt_prox`, `diagMulVec`, `diagSqrt`, `diagInvSqrt`,
  `isMinOn_diagWeightedProxObj_iff_sqrt`, `diagWeightedProx_eq_sqrt_prox`.
- **Group-separable decomposition**: `isMinOn_diagWeightedProxObj_group_iff`,
  `groupRestrict_eq_self_of_isMinOn_diagWeightedProxObj`, `diagWeightedProx_group_eq`,
  `diagWeightedProx_group_eq_sum`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`):
- `\eqref{eq:l1-l2}` (Section 3.1): `mixedL1L2`, `uniformGroupWeights`.
- `\eqref{eq:mcp}` (Section 3.2): `mcp`, `mcpQuadLift`; `\eqref{eq:mcp-l2}`: `groupMCP`.
- `\eqref{eq:proximal-operator}` (Section 3.3): `proxObj`, `proxSet`, `prox`.
- `\eqref{eq:weighted-proximal-operator}` (Section 4): `weightedProxObj`, `weightedProxSet`,
  `weightedProx`, `diagWeightedProxObj`, `diagWeightedProxSet`, `diagWeightedProx`.
- `\label{lem:weighted-prox-to-prox}` (Appendix A): `posDefSqrt`, `posDefInvSqrt`,
  `isMinOn_weightedProxObj_iff_posDefSqrt`, `weightedProxSet_eq_image_posDefInvSqrt_proxSet`,
  `weightedProx_eq_posDefSqrt_prox`, `isMinOn_diagWeightedProxObj_iff_sqrt`,
  `diagWeightedProx_eq_sqrt_prox`.
- Group-separability (Section 3.3 & Section 4): `isMinOn_diagWeightedProxObj_group_iff`,
  `diagWeightedProx_group_eq`, `diagWeightedProx_group_eq_sum`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2102_03869

/-! ### Private Helpers -/

section Helpers

private lemma continuous_finset_sum' {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
    ext x; simp [Finset.sum_insert ha]

private lemma convexOn_finset_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset α} {f : α → E → ℝ}
    (hf : ∀ a ∈ t, ConvexOn ℝ s (f a)) : ConvexOn ℝ s (fun x ↦ ∑ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a t ha ih =>
    convert (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) using 1
    ext x; simp [Finset.sum_insert ha]

private lemma hasDerivAt_const_of_sq_bound {f : ℝ → ℝ} {x c : ℝ}
    (hbound : ∀ y : ℝ, |f y - f x| ≤ c * (y - x) ^ 2) : HasDerivAt f 0 x := by
  rw [hasDerivAt_iff_tendsto]
  have hcont : Continuous (fun y : ℝ ↦ c * |y - x|) := by fun_prop
  refine squeeze_zero (g := fun y ↦ c * |y - x|) (fun _ ↦ by positivity) (fun y ↦ ?_)
    (by simpa using hcont.tendsto x)
  calc ‖y - x‖⁻¹ * ‖f y - f x - (y - x) • (0 : ℝ)‖
      = |y - x|⁻¹ * |f y - f x| := by simp [Real.norm_eq_abs]
    _ ≤ |y - x|⁻¹ * (c * (y - x) ^ 2) := by gcongr; exact hbound y
    _ = c * |y - x| := by
      by_cases hyx : y = x
      · simp [hyx]
      · have hne : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hyx)
        rw [← sq_abs]; field_simp [hne]

private lemma eigenvectorUnitary_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.1.eigenvectorUnitary

private lemma eigenvectorUnitary_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.1.eigenvectorUnitary

private lemma posDef_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A = (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hA.1.eigenvalues *
      (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.1.spectral_theorem

private lemma spectral_conj_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (f : ι → ℝ) :
    ((hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal f *
      (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma spectral_conj_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ((hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal f *
      (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (spectral_conj_isSymm hA f)) fun x hx ↦ ?_
  let U : Matrix ι ι ℝ := (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hA
  let w : ι → ℝ := Uᵀ *ᵥ x
  have hw_ne : w ≠ 0 := fun hw ↦ hx <| by
    calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (U * Uᵀ) *ᵥ x := by rw [hUUt]
      _ = U *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hdot : star x ⬝ᵥ ((U * Matrix.diagonal f * Uᵀ) *ᵥ x) = ∑ i, f i * (w i) ^ 2 := by
    change x ⬝ᵥ ((U * Matrix.diagonal f * Uᵀ) *ᵥ x) = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [w, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [hdot]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hf i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma spectral_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (f g : ι → ℝ) :
    ((hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal f *
        (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ) *
      ((hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal g *
        (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ) =
      (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ f i * g i) *
        (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  let U : Matrix ι ι ℝ := (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)
  calc (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ)
      = U * (Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
        rw [eigenvectorUnitary_transpose_mul_self hA, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

private lemma posDef_diagonal_of_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  let := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose d)) fun v hv ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hdot : star v ⬝ᵥ (Matrix.diagonal d *ᵥ v) = ∑ i, d i * (v i) ^ 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [hdot]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma dite_set_nonempty_congr {α : Type*} {S₁ S₂ : Set α} (h : S₁ = S₂) (e : α) :
    (@dite α S₁.Nonempty (Classical.propDecidable _) (fun hne ↦ hne.choose) (fun _ ↦ e)) =
      (@dite α S₂.Nonempty (Classical.propDecidable _) (fun hne ↦ hne.choose) (fun _ ↦ e)) := by
  subst h; rfl

private lemma bij_isMinOn_iff {α : Type*} (T Tinv : α → α) (hTTinv : ∀ w, T (Tinv w) = w)
    (obj₁ obj₂ : α → ℝ) (heq : ∀ z, obj₂ (T z) = obj₁ z) (z : α) :
    IsMinOn obj₁ Set.univ z ↔ IsMinOn obj₂ Set.univ (T z) := by
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left]
  refine ⟨fun hz w ↦ ?_, fun hz y ↦ ?_⟩
  · rw [← hTTinv w, heq, heq]; exact hz _
  · rw [← heq, ← heq]; exact hz _

private lemma bij_dite_eq {α : Type*} (T Tinv : α → α) (hTinvT : ∀ z, Tinv (T z) = z)
    (hTTinv : ∀ w, T (Tinv w) = w) (S₁ S₂ : Set α) (hiff : ∀ z, z ∈ S₁ ↔ T z ∈ S₂)
    (x : α) (hsub : S₁.Subsingleton) :
    (@dite α S₁.Nonempty (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x)) =
      Tinv (@dite α S₂.Nonempty (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ T x)) := by
  classical
  by_cases hne : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := let ⟨z₀, hz₀⟩ := hne; ⟨T z₀, (hiff z₀).mp hz₀⟩
    split_ifs
    exact hsub hne.choose_spec ((hiff _).mpr (by rw [hTTinv]; exact hne₂.choose_spec))
  · have hne₂ : ¬S₂.Nonempty := by
      rintro ⟨w, hw⟩; exact hne ⟨Tinv w, (hiff (Tinv w)).mpr (by rwa [hTTinv])⟩
    split_ifs; exact (hTinvT x).symm

end Helpers

/-! ### Group Restriction and Structured Sparsity Penalties -/

section Penalties

/-- Restriction of `x : EuclideanSpace ℝ ι` to coordinates in `g : Finset ι` (`0` outside `g`). -/
def groupRestrict {ι : Type*} [DecidableEq ι] (g : Finset ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if i ∈ g then x i else 0)

/-- Definitional unfolding of `groupRestrict`. -/
lemma groupRestrict_def {ι : Type*} [DecidableEq ι] (g : Finset ι) (x : EuclideanSpace ℝ ι) :
    groupRestrict g x = WithLp.toLp 2 (fun i ↦ if i ∈ g then x i else 0) := rfl

/-- Coordinate evaluation of `groupRestrict`. -/
@[simp, grind =] lemma groupRestrict_apply {ι : Type*} [DecidableEq ι] (g : Finset ι)
    (x : EuclideanSpace ℝ ι) (i : ι) : groupRestrict g x i = if i ∈ g then x i else 0 := rfl

/-- Group restriction of the zero vector is zero. -/
@[simp, grind =] lemma groupRestrict_zero {ι : Type*} [DecidableEq ι] (g : Finset ι) :
    groupRestrict g 0 = 0 := by ext i; simp

/-- Group restriction commutes with negation. -/
@[simp, grind =] lemma groupRestrict_neg {ι : Type*} [DecidableEq ι] (g : Finset ι)
    (x : EuclideanSpace ℝ ι) : groupRestrict g (-x) = -groupRestrict g x := by
  ext i; by_cases hi : i ∈ g <;> simp [hi]

/-- Group restriction distributes over addition. -/
lemma groupRestrict_add {ι : Type*} [DecidableEq ι] (g : Finset ι) (x y : EuclideanSpace ℝ ι) :
    groupRestrict g (x + y) = groupRestrict g x + groupRestrict g y := by
  ext i; by_cases hi : i ∈ g <;> simp [hi]

/-- Group restriction distributes over subtraction. -/
lemma groupRestrict_sub {ι : Type*} [DecidableEq ι] (g : Finset ι) (x y : EuclideanSpace ℝ ι) :
    groupRestrict g (x - y) = groupRestrict g x - groupRestrict g y := by
  ext i; by_cases hi : i ∈ g <;> simp [hi]

/-- Group restriction commutes with scalar multiplication. -/
lemma groupRestrict_smul {ι : Type*} [DecidableEq ι] (g : Finset ι)
    (c : ℝ) (x : EuclideanSpace ℝ ι) : groupRestrict g (c • x) = c • groupRestrict g x := by
  ext i; by_cases hi : i ∈ g <;> simp [hi]

/-- Group restriction is idempotent. -/
@[simp, grind =] lemma groupRestrict_idem {ι : Type*} [DecidableEq ι] (g : Finset ι)
    (x : EuclideanSpace ℝ ι) : groupRestrict g (groupRestrict g x) = groupRestrict g x := by
  ext i; by_cases hi : i ∈ g <;> simp [hi]

/-- Restricting to disjoint groups gives zero upon composition. -/
lemma groupRestrict_eq_zero_of_disjoint {ι : Type*} [DecidableEq ι]
    {g₁ g₂ : Finset ι} (hdisj : Disjoint g₁ g₂) (x : EuclideanSpace ℝ ι) :
    groupRestrict g₁ (groupRestrict g₂ x) = 0 := by
  ext i; by_cases hi : i ∈ g₁ <;> simp [hi, Finset.disjoint_left.mp hdisj]

/-- Squared Euclidean norm of `groupRestrict g x` as the sum of squared coordinates in `g`. -/
lemma norm_groupRestrict_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Finset ι)
    (x : EuclideanSpace ℝ ι) : ‖groupRestrict g x‖ ^ 2 = ∑ j ∈ g, (x j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [groupRestrict_apply, ite_pow, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Coordinate restriction `groupRestrict g` is continuous. -/
lemma continuous_groupRestrict {ι : Type*} [DecidableEq ι] (g : Finset ι) :
    Continuous (groupRestrict g) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i ∈ g
  · simpa [hi] using (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)
  · simpa [hi] using continuous_const

/-- The group norm `x ↦ ‖groupRestrict g x‖` is convex on `EuclideanSpace ℝ ι`. -/
lemma convexOn_norm_groupRestrict {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Finset ι) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖groupRestrict g x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [groupRestrict_add, groupRestrict_smul, groupRestrict_smul]
  calc ‖a • groupRestrict g x + b • groupRestrict g y‖
      ≤ ‖a • groupRestrict g x‖ + ‖b • groupRestrict g y‖ := norm_add_le _ _
    _ = a * ‖groupRestrict g x‖ + b * ‖groupRestrict g y‖ := by
      rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]

/-- Standard group weight `λ_g = λ * √|g|` accounting for varying group sizes. -/
noncomputable def uniformGroupWeights {ι : Type*} (lam : ℝ) (g : Finset ι) : ℝ :=
  lam * Real.sqrt (g.card : ℝ)

/-- Definitional unfolding of `uniformGroupWeights`. -/
lemma uniformGroupWeights_def {ι : Type*} (lam : ℝ) (g : Finset ι) :
    uniformGroupWeights lam g = lam * Real.sqrt (g.card : ℝ) := rfl

/-- Evaluation formula for `uniformGroupWeights`. -/
@[simp, grind =] lemma uniformGroupWeights_apply {ι : Type*} (lam : ℝ) (g : Finset ι) :
    uniformGroupWeights lam g = lam * Real.sqrt (g.card : ℝ) := rfl

/-- The mixed $\ell_1/\ell_2$ structured sparsity penalty `h(x) = ∑_{g ∈ G} λ_g ‖x_g‖_2`. -/
noncomputable def mixedL1L2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset (Finset ι)) (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ g ∈ G, lam g * ‖groupRestrict g x‖

/-- Definitional unfolding of `mixedL1L2`. -/
lemma mixedL1L2_def {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset (Finset ι))
    (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) :
    mixedL1L2 G lam x = ∑ g ∈ G, lam g * ‖groupRestrict g x‖ := rfl

/-- Evaluation formula for `mixedL1L2`. -/
lemma mixedL1L2_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset (Finset ι))
    (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) :
    mixedL1L2 G lam x = ∑ g ∈ G, lam g * ‖groupRestrict g x‖ := rfl

/-- The mixed $\ell_1/\ell_2$ penalty vanishes at zero. -/
@[simp, grind =] lemma mixedL1L2_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset (Finset ι)) (lam : Finset ι → ℝ) : mixedL1L2 G lam 0 = 0 := by simp [mixedL1L2_def]

/-- The mixed $\ell_1/\ell_2$ penalty is even. -/
lemma mixedL1L2_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset (Finset ι))
    (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) :
    mixedL1L2 G lam (-x) = mixedL1L2 G lam x := by simp [mixedL1L2_def]

/-- The mixed $\ell_1/\ell_2$ penalty is nonnegative when all group weights are nonnegative. -/
lemma mixedL1L2_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Finset (Finset ι)}
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι) :
    0 ≤ mixedL1L2 G lam x := Finset.sum_nonneg fun g hg ↦ mul_nonneg (hlam g hg) (norm_nonneg _)

/-- The range of `mixedL1L2 G lam` is bounded below when all group weights are nonnegative. -/
lemma bddBelow_range_mixedL1L2 {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Finset (Finset ι)}
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) : BddBelow (Set.range (mixedL1L2 G lam)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact mixedL1L2_nonneg hlam x⟩

/-- The mixed $\ell_1/\ell_2$ penalty is continuous. -/
lemma continuous_mixedL1L2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset (Finset ι)) (lam : Finset ι → ℝ) : Continuous (mixedL1L2 G lam) :=
  continuous_finset_sum' G fun g _ ↦
    continuous_const.mul (continuous_norm.comp (continuous_groupRestrict g))

/-- The mixed $\ell_1/\ell_2$ penalty is convex when all group weights are nonnegative. -/
lemma convexOn_mixedL1L2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Finset (Finset ι)} {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) :
    ConvexOn ℝ Set.univ (mixedL1L2 G lam) := by
  have heq : mixedL1L2 G lam = fun x ↦ ∑ g ∈ G, lam g • ‖groupRestrict g x‖ := by
    ext x; simp [mixedL1L2_def]
  rw [heq]; exact convexOn_finset_sum convex_univ fun g hg ↦
    (convexOn_norm_groupRestrict g).smul (hlam g hg)

/-- The scalar Minimax Concave Penalty (MCP) with concavity parameter `β` and threshold `λ`. -/
noncomputable def mcp (beta lam x : ℝ) : ℝ :=
  if |x| ≤ beta * lam then lam * |x| - x ^ 2 / (2 * beta) else beta * lam ^ 2 / 2

/-- Definitional unfolding of `mcp`. -/
lemma mcp_def (beta lam x : ℝ) : mcp beta lam x =
    if |x| ≤ beta * lam then lam * |x| - x ^ 2 / (2 * beta) else beta * lam ^ 2 / 2 := rfl

/-- Evaluation of `mcp` in the quadratic regime `|x| ≤ β * λ`. -/
lemma mcp_of_abs_le {beta lam x : ℝ} (h : |x| ≤ beta * lam) :
    mcp beta lam x = lam * |x| - x ^ 2 / (2 * beta) := by simp [mcp_def, h]

/-- Evaluation of `mcp` in the saturated constant regime `β * λ < |x|`. -/
lemma mcp_of_lt_abs {beta lam x : ℝ} (h : beta * lam < |x|) :
    mcp beta lam x = beta * lam ^ 2 / 2 := by simp [mcp_def, not_le.mpr h]

/-- At the threshold `|x| = β * λ` (`β ≠ 0`), both branches of `mcp` equal `β * λ^2 / 2`. -/
lemma mcp_eq_of_abs_eq {beta lam x : ℝ} (hbeta : beta ≠ 0) (h : |x| = beta * lam) :
    mcp beta lam x = beta * lam ^ 2 / 2 := by
  rw [mcp_of_abs_le h.le, show x ^ 2 = (beta * lam) ^ 2 by rw [← sq_abs, h], h]
  field_simp [hbeta]; ring

/-- `mcp` vanishes at zero whenever `0 ≤ β * λ`. -/
@[simp, grind =] lemma mcp_zero {beta lam : ℝ} (h : 0 ≤ beta * lam) : mcp beta lam 0 = 0 := by
  rw [mcp_of_abs_le (by simpa using h)]; simp

/-- `mcp` is an even function of `x`. -/
@[simp, grind =] lemma mcp_neg (beta lam x : ℝ) : mcp beta lam (-x) = mcp beta lam x := by
  simp [mcp_def]

/-- `mcp` is nonnegative for `0 < β` and `0 ≤ λ`. -/
lemma mcp_nonneg {beta lam : ℝ} (hbeta : 0 < beta) (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ mcp beta lam x := by
  by_cases hx : |x| ≤ beta * lam
  · rw [mcp_of_abs_le hx, ← sq_abs]
    have hnum : 0 ≤ |x| * (2 * beta * lam - |x|) := mul_nonneg (abs_nonneg x) (by nlinarith)
    have heq : lam * |x| - |x| ^ 2 / (2 * beta) = |x| * (2 * beta * lam - |x|) / (2 * beta) := by
      field_simp [hbeta.ne']
    rw [heq]; positivity
  · rw [mcp_of_lt_abs (not_le.mp hx)]; positivity

/-- `mcp beta lam` is continuous whenever `β ≠ 0`. -/
lemma continuous_mcp {beta lam : ℝ} (hbeta : beta ≠ 0) : Continuous (mcp beta lam) := by
  have heq : mcp beta lam = fun x ↦
      if |x| ≤ beta * lam then lam * |x| - x ^ 2 / (2 * beta) else beta * lam ^ 2 / 2 := rfl
  rw [heq]; refine Continuous.if (fun x hx ↦ ?_) (by fun_prop) continuous_const
  rw [frontier_eq_closure_inter_closure, Set.compl_def] at hx
  have hle : |x| ≤ beta * lam := by
    have hcl : IsClosed {y : ℝ | |y| ≤ beta * lam} := isClosed_Iic.preimage continuous_abs
    simpa [hcl.closure_eq] using hx.1
  have hge : beta * lam ≤ |x| := by
    have hcl : IsClosed {y : ℝ | beta * lam ≤ |y|} := isClosed_Ici.preimage continuous_abs
    exact (hcl.closure_subset_iff.mpr fun y hy ↦ by simpa using (not_le.mp hy).le) hx.2
  have habs : |x| = beta * lam := le_antisymm hle hge
  rw [show x ^ 2 = (beta * lam) ^ 2 by rw [← sq_abs, habs], habs]; field_simp [hbeta]; ring

private lemma hasDerivAt_mcp_of_abs_eq {beta lam x : ℝ} (hbeta : beta ≠ 0)
    (heq : |x| = beta * lam) : HasDerivAt (mcp beta lam) 0 x := by
  refine hasDerivAt_const_of_sq_bound (c := (2 * |beta|)⁻¹) fun y ↦ ?_
  rw [mcp_eq_of_abs_eq hbeta heq]
  by_cases hy : |y| ≤ beta * lam
  · rw [mcp_of_abs_le hy]
    have hdiff : lam * |y| - y ^ 2 / (2 * beta) - beta * lam ^ 2 / 2 =
        -(|y| - |x|) ^ 2 / (2 * beta) := by
      rw [show y ^ 2 = |y| ^ 2 from (sq_abs y).symm, heq]; field_simp [hbeta]; ring
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub y x)) (by positivity)
  · rw [mcp_of_lt_abs (not_le.mp hy), sub_self, abs_zero]; positivity

/-- Derivative of `mcp beta lam` at any positive point `0 < x` (including at `x = β * λ`). -/
lemma hasDerivAt_mcp_of_pos {beta lam x : ℝ} (hbeta : beta ≠ 0) (hx : 0 < x) :
    HasDerivAt (mcp beta lam) (if |x| ≤ beta * lam then lam - x / beta else 0) x := by
  rcases lt_trichotomy |x| (beta * lam) with hlt | heq | hgt
  · simp only [hlt.le, ↓reduceIte]
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventuallyEq_of_mem
      ((isOpen_Iio.preimage continuous_abs).mem_nhds hlt) fun y hy ↦ mcp_of_abs_le (le_of_lt hy))
    have h1 : HasDerivAt (fun y : ℝ ↦ lam * |y|) lam x := by
      simpa using (hasDerivAt_abs_pos hx).const_mul lam
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * beta)) (x / beta) x := by
      convert ((hasDerivAt_pow 2 x).div_const (2 * beta)) using 1; field_simp [hbeta]; ring
    exact h1.sub h2
  · have hval : (if |x| ≤ beta * lam then lam - x / beta else 0) = 0 := by
      have hx_eq : x = beta * lam := (abs_of_pos hx).symm.trans heq
      have hzero : lam - x / beta = 0 := by rw [hx_eq]; field_simp [hbeta]; ring
      rw [hzero]; simp
    rw [hval]; exact hasDerivAt_mcp_of_abs_eq hbeta heq
  · simp only [not_le.mpr hgt, ↓reduceIte]
    exact (hasDerivAt_const x (beta * lam ^ 2 / 2)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_Ioi.preimage continuous_abs).mem_nhds hgt)
        fun y hy ↦ mcp_of_lt_abs hy)

/-- Derivative of `mcp beta lam` at any negative point `x < 0` (including at `x = -β * λ`). -/
lemma hasDerivAt_mcp_of_neg {beta lam x : ℝ} (hbeta : beta ≠ 0) (hx : x < 0) :
    HasDerivAt (mcp beta lam) (if |x| ≤ beta * lam then -lam - x / beta else 0) x := by
  have h1 := (hasDerivAt_mcp_of_pos (lam := lam) hbeta (neg_pos.mpr hx)).comp x (hasDerivAt_neg x)
  have hcomp : mcp beta lam ∘ Neg.neg = mcp beta lam := by ext y; exact mcp_neg beta lam y
  rw [hcomp] at h1; convert h1 using 1; simp only [abs_neg, mul_neg_one]; split_ifs <;> ring

/-- Derivative of `mcp beta lam` at any nonzero point `x ≠ 0` (including at `|x| = β * λ`). -/
lemma hasDerivAt_mcp_of_ne_zero {beta lam x : ℝ} (hbeta : beta ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (mcp beta lam)
      (if |x| ≤ beta * lam then lam * (if 0 < x then 1 else -1) - x / beta else 0) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · convert hasDerivAt_mcp_of_neg hbeta hneg using 1; simp [not_lt.mpr hneg.le]
  · exact absurd rfl hx
  · convert hasDerivAt_mcp_of_pos hbeta hpos using 1; simp [hpos]

/-- Convex quadratic lift `r ↦ MCP(r; β, λ) + r^2 / (2β)` of the scalar MCP penalty. -/
noncomputable def mcpQuadLift (beta lam r : ℝ) : ℝ := mcp beta lam r + r ^ 2 / (2 * beta)

/-- Definitional unfolding of `mcpQuadLift`. -/
lemma mcpQuadLift_def (beta lam r : ℝ) :
    mcpQuadLift beta lam r = mcp beta lam r + r ^ 2 / (2 * beta) := rfl

/-- In the regime `|r| ≤ β * λ`, `mcpQuadLift beta lam r = λ * |r|`. -/
lemma mcpQuadLift_of_le {beta lam r : ℝ} (h : |r| ≤ beta * lam) :
    mcpQuadLift beta lam r = lam * |r| := by rw [mcpQuadLift_def, mcp_of_abs_le h]; ring

/-- In the regime `β * λ < |r|`, `mcpQuadLift beta lam r = β * λ^2 / 2 + r^2 / (2β)`. -/
lemma mcpQuadLift_of_gt {beta lam r : ℝ} (h : beta * lam < |r|) :
    mcpQuadLift beta lam r = beta * lam ^ 2 / 2 + r ^ 2 / (2 * beta) := by
  rw [mcpQuadLift_def, mcp_of_lt_abs h]

/-- `mcp beta lam r` is bounded above by `mcpQuadLift beta lam r` for `0 < β`. -/
lemma mcp_le_mcpQuadLift {beta lam : ℝ} (hbeta : 0 < beta) (r : ℝ) :
    mcp beta lam r ≤ mcpQuadLift beta lam r := le_add_of_nonneg_right (by positivity)

/-- `mcpQuadLift beta lam` is monotone on `[0, ∞)` when `0 < β` and `0 ≤ λ`. -/
lemma monotoneOn_mcpQuadLift {beta lam : ℝ} (hbeta : 0 < beta) (hlam : 0 ≤ lam) :
    MonotoneOn (mcpQuadLift beta lam) (Set.Ici 0) := by
  intro x hx y hy hxy
  have habsx : |x| = x := abs_of_nonneg hx
  have habsy : |y| = y := abs_of_nonneg hy
  by_cases hyle : y ≤ beta * lam
  · have hxle : x ≤ beta * lam := hxy.trans hyle
    rw [mcpQuadLift_of_le (r := x) (by rwa [habsx]), mcpQuadLift_of_le (r := y) (by rwa [habsy]),
      habsx, habsy]
    exact mul_le_mul_of_nonneg_left hxy hlam
  · push Not at hyle; rw [mcpQuadLift_of_gt (r := y) (by rwa [habsy])]
    by_cases hxle : x ≤ beta * lam
    · rw [mcpQuadLift_of_le (r := x) (by rwa [habsx]), habsx]
      have h1 : lam * x ≤ lam * (beta * lam) := mul_le_mul_of_nonneg_left hxle hlam
      have h2 : lam * (beta * lam) = beta * lam ^ 2 / 2 + (beta * lam) ^ 2 / (2 * beta) := by
        field_simp [hbeta.ne']; ring
      have h3 : (beta * lam) ^ 2 / (2 * beta) ≤ y ^ 2 / (2 * beta) := by gcongr
      linarith
    · push Not at hxle; rw [mcpQuadLift_of_gt (r := x) (by rwa [habsx])]; gcongr

/-- `mcpQuadLift beta lam` is convex on `[0, ∞)` when `0 < β`. -/
lemma convexOn_mcpQuadLift {beta lam : ℝ} (hbeta : 0 < beta) :
    ConvexOn ℝ (Set.Ici 0) (mcpQuadLift beta lam) := by
  have hcont : ContinuousOn (mcpQuadLift beta lam) (Set.Ici 0) :=
    ((continuous_mcp hbeta.ne').add (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (mcpQuadLift beta lam) (max lam (x / beta)) x := by
    intro x hx; have hxpos : 0 < x := hx
    have h1 := hasDerivAt_mcp_of_pos (lam := lam) hbeta.ne' hxpos
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / (2 * beta)) (x / beta) x := by
      convert ((hasDerivAt_pow 2 x).div_const (2 * beta)) using 1; field_simp [hbeta.ne']; ring
    have hsum : (if |x| ≤ beta * lam then lam - x / beta else 0) + x / beta =
        max lam (x / beta) := by
      rw [abs_of_pos hxpos]; by_cases hle : x ≤ beta * lam
      · simp [hle, max_eq_left ((div_le_iff₀ hbeta).mpr (by simpa [mul_comm] using hle))]
      · push Not at hle; simp [not_le.mpr hle,
          max_eq_right ((le_div_iff₀ hbeta).mpr (by simpa [mul_comm] using hle.le))]
    exact (h1.add h2).congr_deriv hsum
  have hdiff : DifferentiableOn ℝ (mcpQuadLift beta lam) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]; exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (mcpQuadLift beta lam)) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]; intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact max_le_max_left lam (div_le_div_of_nonneg_right hxy hbeta.le)
  exact MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont hdiff hmono

/-- Composition `x ↦ mcpQuadLift beta lam ‖groupRestrict g x‖` is convex on `EuclideanSpace ℝ ι`. -/
lemma convexOn_mcpQuadLift_norm_groupRestrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Finset ι) {beta lam : ℝ} (hbeta : 0 < beta) (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun x ↦ mcpQuadLift beta lam ‖groupRestrict g x‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have h1 := (convexOn_norm_groupRestrict g).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  dsimp only at h1
  calc mcpQuadLift beta lam ‖groupRestrict g (a • x + b • y)‖
      ≤ mcpQuadLift beta lam (a * ‖groupRestrict g x‖ + b * ‖groupRestrict g y‖) :=
        monotoneOn_mcpQuadLift hbeta hlam (Set.mem_Ici.mpr (norm_nonneg _))
          (Set.mem_Ici.mpr (by positivity)) h1
    _ ≤ a * mcpQuadLift beta lam ‖groupRestrict g x‖ +
          b * mcpQuadLift beta lam ‖groupRestrict g y‖ :=
        (convexOn_mcpQuadLift hbeta).2 (Set.mem_Ici.mpr (norm_nonneg _))
          (Set.mem_Ici.mpr (norm_nonneg _)) ha hb hab

/-- The group Minimax Concave Penalty `h(x) = ∑_{g ∈ G} MCP(‖x_g‖_2; β, λ_g)`. -/
noncomputable def groupMCP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset (Finset ι)) (beta : ℝ) (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ g ∈ G, mcp beta (lam g) ‖groupRestrict g x‖

/-- Definitional unfolding of `groupMCP`. -/
lemma groupMCP_def {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset (Finset ι)) (beta : ℝ)
    (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) :
    groupMCP G beta lam x = ∑ g ∈ G, mcp beta (lam g) ‖groupRestrict g x‖ := rfl

/-- Evaluation formula for `groupMCP`. -/
lemma groupMCP_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset (Finset ι)) (beta : ℝ)
    (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) :
    groupMCP G beta lam x = ∑ g ∈ G, mcp beta (lam g) ‖groupRestrict g x‖ := rfl

/-- `groupMCP` vanishes at zero whenever `0 ≤ β * λ_g` for all `g ∈ G`. -/
@[simp, grind =] lemma groupMCP_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Finset (Finset ι)} {beta : ℝ} {lam : Finset ι → ℝ} (h : ∀ g ∈ G, 0 ≤ beta * lam g) :
    groupMCP G beta lam 0 = 0 := by
  rw [groupMCP_def]; exact Finset.sum_eq_zero fun g hg ↦ by simp [h g hg]

/-- `groupMCP` is an even function of `x`. -/
lemma groupMCP_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Finset (Finset ι)) (beta : ℝ)
    (lam : Finset ι → ℝ) (x : EuclideanSpace ℝ ι) :
    groupMCP G beta lam (-x) = groupMCP G beta lam x := by simp [groupMCP_def]

/-- `groupMCP` is nonnegative when `0 < β` and `0 ≤ λ_g` for all `g ∈ G`. -/
lemma groupMCP_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Finset (Finset ι)}
    {beta : ℝ} {lam : Finset ι → ℝ} (hbeta : 0 < beta) (hlam : ∀ g ∈ G, 0 ≤ lam g)
    (x : EuclideanSpace ℝ ι) : 0 ≤ groupMCP G beta lam x :=
  Finset.sum_nonneg fun g hg ↦ mcp_nonneg hbeta (hlam g hg) _

/-- The range of `groupMCP G beta lam` is bounded below when `0 < β` and `0 ≤ λ_g`. -/
lemma bddBelow_range_groupMCP {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Finset (Finset ι)}
    {beta : ℝ} {lam : Finset ι → ℝ} (hbeta : 0 < beta) (hlam : ∀ g ∈ G, 0 ≤ lam g) :
    BddBelow (Set.range (groupMCP G beta lam)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact groupMCP_nonneg hbeta hlam x⟩

/-- `groupMCP G beta lam` is continuous whenever `β ≠ 0`. -/
lemma continuous_groupMCP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Finset (Finset ι)) {beta : ℝ} (hbeta : beta ≠ 0) (lam : Finset ι → ℝ) :
    Continuous (groupMCP G beta lam) :=
  continuous_finset_sum' G fun g _ ↦
    (continuous_mcp hbeta).comp (continuous_norm.comp (continuous_groupRestrict g))

end Penalties

/-! ### Proximal and Weighted Proximal Objectives, Argmin Sets, and Operators -/

section Proximal

/-- Unweighted proximal objective `z ↦ (1 / 2) * ‖z - x‖^2 + α * h z`. -/
noncomputable def proxObj {ι : Type*} [Fintype ι] (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) : ℝ := (1 / 2) * ‖z - x‖ ^ 2 + α * h z

/-- Definitional unfolding of `proxObj`. -/
lemma proxObj_def {ι : Type*} [Fintype ι] (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x z : EuclideanSpace ℝ ι) : proxObj α h x z = (1 / 2) * ‖z - x‖ ^ 2 + α * h z := rfl

/-- Evaluation formula for `proxObj`. -/
@[simp, grind =] lemma proxObj_apply {ι : Type*} [Fintype ι] (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x z : EuclideanSpace ℝ ι) : proxObj α h x z = (1 / 2) * ‖z - x‖ ^ 2 + α * h z := rfl

/-- Matrix-weighted proximal objective `z ↦ (1 / 2) * ⟨z - x, A (z - x)⟩ + α * h z`. -/
noncomputable def weightedProxObj {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2) * inner ℝ (z - x) (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (z - x))) + α * h z

/-- Definitional unfolding of `weightedProxObj`. -/
lemma weightedProxObj_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    weightedProxObj A α h x z =
      (1 / 2) * inner ℝ (z - x) (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (z - x))) + α * h z := rfl

/-- Evaluation formula for `weightedProxObj`. -/
@[simp, grind =] lemma weightedProxObj_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    weightedProxObj A α h x z =
      (1 / 2) * inner ℝ (z - x) (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (z - x))) + α * h z := rfl

/-- Diagonally weighted proximal objective `z ↦ (1 / 2) * ∑ i, d i * (z i - x i)^2 + α * h z`. -/
noncomputable def diagWeightedProxObj {ι : Type*} [Fintype ι] (d : ι → ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2) * (∑ i, d i * (z i - x i) ^ 2) + α * h z

/-- Definitional unfolding of `diagWeightedProxObj`. -/
lemma diagWeightedProxObj_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    diagWeightedProxObj d α h x z = (1 / 2) * (∑ i, d i * (z i - x i) ^ 2) + α * h z := rfl

/-- Evaluation formula for `diagWeightedProxObj`. -/
@[simp, grind =] lemma diagWeightedProxObj_apply {ι : Type*} [Fintype ι] (d : ι → ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    diagWeightedProxObj d α h x z = (1 / 2) * (∑ i, d i * (z i - x i) ^ 2) + α * h z := rfl

/-- With identity weight matrix `1`, `weightedProxObj` reduces to `proxObj`. -/
lemma weightedProxObj_one_eq_proxObj {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    weightedProxObj 1 α h x z = proxObj α h x z := by
  rw [weightedProxObj_def, proxObj_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

/-- With diagonal weight matrix `Matrix.diagonal d`, `weightedProxObj` reduces to
`diagWeightedProxObj`. -/
lemma weightedProxObj_diagonal_eq_diagWeightedProxObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    weightedProxObj (Matrix.diagonal d) α h x z = diagWeightedProxObj d α h x z := by
  rw [weightedProxObj_def, diagWeightedProxObj_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm, mul_comm]

/-- Set of global minimizers of `proxObj α h x`. -/
def proxSet {ι : Type*} [Fintype ι] (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {z | IsMinOn (proxObj α h x) Set.univ z}

/-- Definitional unfolding of `proxSet`. -/
lemma proxSet_def {ι : Type*} [Fintype ι] (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : proxSet α h x = {z | IsMinOn (proxObj α h x) Set.univ z} := rfl

/-- Membership characterization for `proxSet`. -/
@[simp, grind =] lemma mem_proxSet_iff {ι : Type*} [Fintype ι] {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x z : EuclideanSpace ℝ ι} :
    z ∈ proxSet α h x ↔ IsMinOn (proxObj α h x) Set.univ z := Iff.rfl

/-- Set of global minimizers of `weightedProxObj A α h x`. -/
def weightedProxSet {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {z | IsMinOn (weightedProxObj A α h x) Set.univ z}

/-- Definitional unfolding of `weightedProxSet`. -/
lemma weightedProxSet_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    weightedProxSet A α h x = {z | IsMinOn (weightedProxObj A α h x) Set.univ z} := rfl

/-- Membership characterization for `weightedProxSet`. -/
@[simp, grind =] lemma mem_weightedProxSet_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x z : EuclideanSpace ℝ ι} :
    z ∈ weightedProxSet A α h x ↔ IsMinOn (weightedProxObj A α h x) Set.univ z := Iff.rfl

/-- Set of global minimizers of `diagWeightedProxObj d α h x`. -/
def diagWeightedProxSet {ι : Type*} [Fintype ι] (d : ι → ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {z | IsMinOn (diagWeightedProxObj d α h x) Set.univ z}

/-- Definitional unfolding of `diagWeightedProxSet`. -/
lemma diagWeightedProxSet_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagWeightedProxSet d α h x = {z | IsMinOn (diagWeightedProxObj d α h x) Set.univ z} := rfl

/-- Membership characterization for `diagWeightedProxSet`. -/
@[simp, grind =] lemma mem_diagWeightedProxSet_iff {ι : Type*} [Fintype ι] {d : ι → ℝ} {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x z : EuclideanSpace ℝ ι} :
    z ∈ diagWeightedProxSet d α h x ↔ IsMinOn (diagWeightedProxObj d α h x) Set.univ z := Iff.rfl

/-- With identity weight matrix `1`, `weightedProxSet` equals `proxSet`. -/
lemma weightedProxSet_one_eq_proxSet {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    weightedProxSet 1 α h x = proxSet α h x := by
  ext z; simp only [mem_weightedProxSet_iff, mem_proxSet_iff, isMinOn_iff, Set.mem_univ,
    forall_true_left, weightedProxObj_one_eq_proxObj]

/-- With diagonal weight matrix `Matrix.diagonal d`, `weightedProxSet` equals
`diagWeightedProxSet`. -/
lemma weightedProxSet_diagonal_eq_diagWeightedProxSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    weightedProxSet (Matrix.diagonal d) α h x = diagWeightedProxSet d α h x := by
  ext z; simp only [mem_weightedProxSet_iff, mem_diagWeightedProxSet_iff, isMinOn_iff,
    Set.mem_univ, forall_true_left, weightedProxObj_diagonal_eq_diagWeightedProxObj]

/-- Matrix-weighted proximal operator `prox_{α h}^A(x)`. -/
noncomputable def weightedProx {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical exact if hne : (weightedProxSet A α h x).Nonempty then hne.choose else x

/-- Definitional unfolding of `weightedProx`. -/
lemma weightedProx_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : weightedProx A α h x =
      (by classical exact if hne : (weightedProxSet A α h x).Nonempty then hne.choose else x) :=
  rfl

/-- Unweighted proximal operator `prox_{α h}(x)`. -/
noncomputable def prox {ι : Type*} [Fintype ι] (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical exact if hne : (proxSet α h x).Nonempty then hne.choose else x

/-- Definitional unfolding of `prox`. -/
lemma prox_def {ι : Type*} [Fintype ι] (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : prox α h x =
      (by classical exact if hne : (proxSet α h x).Nonempty then hne.choose else x) := rfl

/-- Diagonally weighted proximal operator `prox_{α h}^{diag(d)}(x)`. -/
noncomputable def diagWeightedProx {ι : Type*} [Fintype ι] (d : ι → ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical exact if hne : (diagWeightedProxSet d α h x).Nonempty then hne.choose else x

/-- Definitional unfolding of `diagWeightedProx`. -/
lemma diagWeightedProx_def {ι : Type*} [Fintype ι] (d : ι → ℝ) (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : diagWeightedProx d α h x =
      (by classical exact
        if hne : (diagWeightedProxSet d α h x).Nonempty then hne.choose else x) := rfl

/-- With identity weight matrix `1`, `weightedProx` equals `prox`. -/
lemma weightedProx_one_eq_prox {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    weightedProx 1 α h x = prox α h x := by
  rw [weightedProx_def, prox_def]
  exact dite_set_nonempty_congr (weightedProxSet_one_eq_proxSet α h x) x

/-- With diagonal weight matrix `Matrix.diagonal d`, `weightedProx` equals `diagWeightedProx`. -/
lemma weightedProx_diagonal_eq_diagWeightedProx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    weightedProx (Matrix.diagonal d) α h x = diagWeightedProx d α h x := by
  rw [weightedProx_def, diagWeightedProx_def]
  exact dite_set_nonempty_congr (weightedProxSet_diagonal_eq_diagWeightedProxSet d α h x) x

/-- When `weightedProxSet A α h x` is nonempty, `weightedProx A α h x` belongs to it. -/
lemma weightedProx_mem_of_nonempty {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hne : (weightedProxSet A α h x).Nonempty) :
    weightedProx A α h x ∈ weightedProxSet A α h x := by
  classical
  rw [weightedProx_def]
  split_ifs
  exact hne.choose_spec

/-- When `proxSet α h x` is nonempty, `prox α h x` belongs to it. -/
lemma prox_mem_of_nonempty {ι : Type*} [Fintype ι] {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hne : (proxSet α h x).Nonempty) :
    prox α h x ∈ proxSet α h x := by
  classical
  rw [prox_def]
  split_ifs
  exact hne.choose_spec

/-- When `diagWeightedProxSet d α h x` is nonempty, `diagWeightedProx d α h x` belongs to it. -/
lemma diagWeightedProx_mem_of_nonempty {ι : Type*} [Fintype ι] {d : ι → ℝ} {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hne : (diagWeightedProxSet d α h x).Nonempty) :
    diagWeightedProx d α h x ∈ diagWeightedProxSet d α h x := by
  classical
  rw [diagWeightedProx_def]
  split_ifs
  exact hne.choose_spec

/-- When `weightedProxSet A α h x = {z}`, `weightedProx A α h x = z`. -/
lemma weightedProx_eq_of_eq_singleton {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x z : EuclideanSpace ℝ ι}
    (hsing : weightedProxSet A α h x = {z}) : weightedProx A α h x = z := by
  have hm := weightedProx_mem_of_nonempty ⟨z, hsing ▸ Set.mem_singleton z⟩
  rwa [hsing, Set.mem_singleton_iff] at hm

/-- When `diagWeightedProxSet d α h x = {z}`, `diagWeightedProx d α h x = z`. -/
lemma diagWeightedProx_eq_of_eq_singleton {ι : Type*} [Fintype ι] {d : ι → ℝ} {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x z : EuclideanSpace ℝ ι}
    (hsing : diagWeightedProxSet d α h x = {z}) : diagWeightedProx d α h x = z := by
  have hm := diagWeightedProx_mem_of_nonempty ⟨z, hsing ▸ Set.mem_singleton z⟩
  rwa [hsing, Set.mem_singleton_iff] at hm

/-- When `proxSet α h x = {z}`, `prox α h x = z`. -/
lemma prox_eq_of_eq_singleton {ι : Type*} [Fintype ι] {α : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {x z : EuclideanSpace ℝ ι}
    (hsing : proxSet α h x = {z}) : prox α h x = z := by
  have hm := prox_mem_of_nonempty ⟨z, hsing ▸ Set.mem_singleton z⟩
  rwa [hsing, Set.mem_singleton_iff] at hm

private lemma exists_pos_quad_bound_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ u : EuclideanSpace ℝ ι,
      c * ‖u‖ ^ 2 ≤ inner ℝ u (WithLp.toLp 2 (A *ᵥ WithLp.ofLp u)) := by
  classical
  let U : Matrix ι ι ℝ := (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)
  let ev : ι → ℝ := hA.1.eigenvalues
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hA
  have hspec : A = U * Matrix.diagonal ev * Uᵀ := posDef_spectral_eq hA
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty ev
  refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA.eigenvalues_pos i,
    fun u ↦ ?_⟩
  let w : ι → ℝ := Uᵀ *ᵥ WithLp.ofLp u
  have hnorm_w : ∑ i, (w i) ^ 2 = ‖u‖ ^ 2 := by
    have hdot : w ⬝ᵥ w = ∑ i, (w i) ^ 2 := by simp [dotProduct, sq]
    rw [← hdot, EuclideanSpace.real_norm_sq_eq]
    have h1 : (Uᵀ *ᵥ WithLp.ofLp u) ⬝ᵥ (Uᵀ *ᵥ WithLp.ofLp u) =
        WithLp.ofLp u ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ WithLp.ofLp u)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    rw [h1, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]; simp [dotProduct, sq]
  have hquad : inner ℝ u (WithLp.toLp 2 (A *ᵥ WithLp.ofLp u)) = ∑ i, ev i * (w i) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change WithLp.ofLp u ⬝ᵥ (A *ᵥ WithLp.ofLp u) = _
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [w, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [hquad, ← hnorm_w, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Existence of a global minimizer for `weightedProxObj A α h x` when `A` is positive definite,
`0 < α`, and `h` is continuous and bounded below. -/
theorem nonempty_weightedProxSet_of_posDef {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {α : ℝ} (hα : 0 < α) {h : EuclideanSpace ℝ ι → ℝ}
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h)) (x : EuclideanSpace ℝ ι) :
    (weightedProxSet A α h x).Nonempty := by
  by_cases hι : Nonempty ι
  · obtain ⟨c, hc, hquad⟩ := exists_pos_quad_bound_of_posDef hA
    obtain ⟨B, hB⟩ := hh_bdd
    let M : ℝ := weightedProxObj A α h x x
    let R : ℝ := max 1 (2 * (M - α * B) / c + 1)
    have hR0 : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    have hR_gt : M < (1 / 2) * c * R ^ 2 + α * B := by
      have hdiv : 2 * (M - α * B) / c < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hmul : 2 * (M - α * B) < c * R := by linarith [(div_lt_iff₀ hc).mp hdiv]
      have hR_sq : R ≤ R ^ 2 := by
        have := le_max_left (1 : ℝ) (2 * (M - α * B) / c + 1); nlinarith
      nlinarith
    have hmat_cont : Continuous (fun z : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 (A *ᵥ WithLp.ofLp (z - x))) := by
      refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finset_sum' Finset.univ fun j _ ↦ continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).comp (continuous_id.sub continuous_const))
    have hobj_cont : Continuous (weightedProxObj A α h x) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).inner hmat_cont)).add
        (continuous_const.mul hh_cont)
    obtain ⟨z₀, _, hz₀_min⟩ :=
      (isCompact_closedBall x R).exists_isMinOn ⟨x, Metric.mem_closedBall_self hR0.le⟩
        hobj_cont.continuousOn
    refine ⟨z₀, fun z _ ↦ ?_⟩
    by_cases hz : z ∈ Metric.closedBall x R
    · exact hz₀_min hz
    · have hnorm : R < ‖z - x‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using not_le.mp hz
      have hnorm_sq : R ^ 2 < ‖z - x‖ ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hR0, abs_of_pos (hR0.trans hnorm)]; exact hnorm)
      have hz₀_le_x : weightedProxObj A α h x z₀ ≤ M :=
        hz₀_min (Metric.mem_closedBall_self hR0.le)
      have hM_lt : M < weightedProxObj A α h x z := by
        have h1 : (1 / 2) * c * R ^ 2 ≤ (1 / 2) * (c * ‖z - x‖ ^ 2) := by nlinarith
        have h2 : α * B ≤ α * h z := mul_le_mul_of_nonneg_left (hB ⟨z, rfl⟩) hα.le
        have h3 := hquad (z - x); rw [weightedProxObj_def]; linarith
      exact hz₀_le_x.trans hM_lt.le
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨x, fun z _ ↦ ?_⟩
    have hzx : z = x := by ext i; exact IsEmpty.elim ‹IsEmpty ι› i
    simp [hzx]

/-- Existence of a global minimizer for `diagWeightedProxObj d α h x` when `∀ i, 0 < d i`,
`0 < α`, and `h` is continuous and bounded below. -/
theorem nonempty_diagWeightedProxSet_of_pos {ι : Type*} [Fintype ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) {h : EuclideanSpace ℝ ι → ℝ}
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h)) (x : EuclideanSpace ℝ ι) :
    (diagWeightedProxSet d α h x).Nonempty := by
  classical
  rw [← weightedProxSet_diagonal_eq_diagWeightedProxSet]
  exact nonempty_weightedProxSet_of_posDef (posDef_diagonal_of_pos hd) hα hh_cont hh_bdd x

/-- Existence of a global minimizer for `proxObj α h x` when `0 < α` and `h` is continuous and
bounded below. -/
theorem nonempty_proxSet {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (x : EuclideanSpace ℝ ι) : (proxSet α h x).Nonempty := by
  classical
  rw [← weightedProxSet_one_eq_proxSet, ← Matrix.diagonal_one]
  exact nonempty_weightedProxSet_of_posDef (posDef_diagonal_of_pos fun _ ↦ zero_lt_one)
    hα hh_cont hh_bdd x

end Proximal

/-! ### Matrix Square Root and Weighted-to-Unweighted Proximal Reduction -/

section Reduction

/-- Symmetric positive definite square root `A^{1/2} = U * diag(√λ_i) * Uᵀ`. -/
noncomputable def posDefSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : Matrix ι ι ℝ :=
  (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hA.1.eigenvalues i)) *
    (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

/-- Definitional unfolding of `posDefSqrt`. -/
lemma posDefSqrt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    posDefSqrt hA =
      (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hA.1.eigenvalues i)) *
        (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := rfl

/-- Symmetric positive definite inverse square root `A^{-1/2} = U * diag(1 / √λ_i) * Uᵀ`. -/
noncomputable def posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : Matrix ι ι ℝ :=
  (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (hA.1.eigenvalues i))⁻¹) *
    (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

/-- Definitional unfolding of `posDefInvSqrt`. -/
lemma posDefInvSqrt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    posDefInvSqrt hA =
      (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (hA.1.eigenvalues i))⁻¹) *
        (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := rfl

/-- `posDefSqrt hA` is a symmetric matrix. -/
lemma posDefSqrt_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (posDefSqrt hA).IsSymm := spectral_conj_isSymm hA _

/-- `posDefInvSqrt hA` is a symmetric matrix. -/
lemma posDefInvSqrt_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (posDefInvSqrt hA).IsSymm := spectral_conj_isSymm hA _

/-- `posDefSqrt hA` is positive definite. -/
lemma posDefSqrt_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (posDefSqrt hA).PosDef :=
  spectral_conj_posDef hA fun i ↦ Real.sqrt_pos.mpr (hA.eigenvalues_pos i)

/-- `posDefInvSqrt hA` is positive definite. -/
lemma posDefInvSqrt_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (posDefInvSqrt hA).PosDef :=
  spectral_conj_posDef hA fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hA.eigenvalues_pos i))

/-- `posDefSqrt hA * posDefSqrt hA = A`. -/
lemma posDefSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : posDefSqrt hA * posDefSqrt hA = A := by
  rw [posDefSqrt_def, spectral_conj_mul hA]
  have hdiag : (fun i ↦ Real.sqrt (hA.1.eigenvalues i) * Real.sqrt (hA.1.eigenvalues i)) =
      hA.1.eigenvalues := by ext i; exact Real.mul_self_sqrt (hA.eigenvalues_pos i).le
  rw [hdiag, ← posDef_spectral_eq hA]

/-- `posDefInvSqrt hA * posDefSqrt hA = 1`. -/
lemma posDefInvSqrt_mul_posDefSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : posDefInvSqrt hA * posDefSqrt hA = 1 := by
  rw [posDefInvSqrt_def, posDefSqrt_def, spectral_conj_mul hA]
  have hdiag : (fun i ↦ (Real.sqrt (hA.1.eigenvalues i))⁻¹ * Real.sqrt (hA.1.eigenvalues i)) =
      fun _ ↦ 1 := by ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
  rw [hdiag, Matrix.diagonal_one, Matrix.mul_one, eigenvectorUnitary_mul_transpose_self hA]

/-- `posDefSqrt hA * posDefInvSqrt hA = 1`. -/
lemma posDefSqrt_mul_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : posDefSqrt hA * posDefInvSqrt hA = 1 := by
  rw [← Matrix.transpose_eq_one, Matrix.transpose_mul, (posDefSqrt_isSymm hA).eq,
    (posDefInvSqrt_isSymm hA).eq, posDefInvSqrt_mul_posDefSqrt]

private lemma toEuclideanLin_posDefInvSqrt_posDefSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (posDefInvSqrt hA) (Matrix.toEuclideanLin (posDefSqrt hA) x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, posDefInvSqrt_mul_posDefSqrt,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_posDefSqrt_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (posDefSqrt hA) (Matrix.toEuclideanLin (posDefInvSqrt hA) x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, posDefSqrt_mul_posDefInvSqrt,
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma proxObj_posDefSqrt_eq_weightedProxObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x z : EuclideanSpace ℝ ι) :
    proxObj α (h ∘ Matrix.toEuclideanLin (posDefInvSqrt hA))
        (Matrix.toEuclideanLin (posDefSqrt hA) x) (Matrix.toEuclideanLin (posDefSqrt hA) z) =
      weightedProxObj A α h x z := by
  rw [proxObj_def, weightedProxObj_def, Function.comp_apply,
    toEuclideanLin_posDefInvSqrt_posDefSqrt hA z, ← map_sub]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
  have hdot : ∑ i, (Matrix.toEuclideanLin (posDefSqrt hA) (z - x) i) ^ 2 =
      (posDefSqrt hA *ᵥ WithLp.ofLp (z - x)) ⬝ᵥ (posDefSqrt hA *ᵥ WithLp.ofLp (z - x)) := by
    simp [Matrix.toLpLin_apply, dotProduct, sq]
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (posDefSqrt_isSymm hA).eq,
    Matrix.mulVec_mulVec, posDefSqrt_mul_self hA]
  exact dotProduct_comm _ _

/-- Minimality equivalence reducing the `A`-weighted proximal objective to the unweighted
proximal objective via `A^{1/2}` and `A^{-1/2}`. -/
theorem isMinOn_weightedProxObj_iff_posDefSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x z : EuclideanSpace ℝ ι) :
    IsMinOn (weightedProxObj A α h x) Set.univ z ↔
      IsMinOn (proxObj α (h ∘ Matrix.toEuclideanLin (posDefInvSqrt hA))
        (Matrix.toEuclideanLin (posDefSqrt hA) x)) Set.univ
        (Matrix.toEuclideanLin (posDefSqrt hA) z) :=
  bij_isMinOn_iff (Matrix.toEuclideanLin (posDefSqrt hA))
    (Matrix.toEuclideanLin (posDefInvSqrt hA)) (toEuclideanLin_posDefSqrt_posDefInvSqrt hA)
    (weightedProxObj A α h x)
    (proxObj α (h ∘ Matrix.toEuclideanLin (posDefInvSqrt hA))
      (Matrix.toEuclideanLin (posDefSqrt hA) x))
    (proxObj_posDefSqrt_eq_weightedProxObj hA α h x) z

/-- Exact argmin-set identity
`weightedProxSet A α h x = A^{-1/2} '' proxSet α (h ∘ A^{-1/2}) (A^{1/2} x)` for any positive
definite matrix `A`, without uniqueness assumptions on `h`. -/
theorem weightedProxSet_eq_image_posDefInvSqrt_proxSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    weightedProxSet A α h x =
      Matrix.toEuclideanLin (posDefInvSqrt hA) ''
        proxSet α (h ∘ Matrix.toEuclideanLin (posDefInvSqrt hA))
          (Matrix.toEuclideanLin (posDefSqrt hA) x) := by
  ext z
  simp only [mem_weightedProxSet_iff, Set.mem_image, mem_proxSet_iff]
  refine ⟨fun hz ↦ ⟨Matrix.toEuclideanLin (posDefSqrt hA) z,
    (isMinOn_weightedProxObj_iff_posDefSqrt hA α h x z).mp hz,
    toEuclideanLin_posDefInvSqrt_posDefSqrt hA z⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  rw [isMinOn_weightedProxObj_iff_posDefSqrt hA, toEuclideanLin_posDefSqrt_posDefInvSqrt hA]
  exact hw

/-- When `weightedProxSet A α h x` is nonempty, applying `A^{-1/2}` to
`prox_{α (h ∘ A^{-1/2})}(A^{1/2} x)` yields an element of `weightedProxSet A α h x`. -/
lemma posDefInvSqrt_prox_mem_weightedProxSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hne : (weightedProxSet A α h x).Nonempty) :
    Matrix.toEuclideanLin (posDefInvSqrt hA)
        (prox α (h ∘ Matrix.toEuclideanLin (posDefInvSqrt hA))
          (Matrix.toEuclideanLin (posDefSqrt hA) x)) ∈
      weightedProxSet A α h x := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hm := prox_mem_of_nonempty ⟨Matrix.toEuclideanLin (posDefSqrt hA) z₀,
    (isMinOn_weightedProxObj_iff_posDefSqrt hA α h x z₀).mp hz₀⟩
  rw [mem_weightedProxSet_iff, isMinOn_weightedProxObj_iff_posDefSqrt hA,
    toEuclideanLin_posDefSqrt_posDefInvSqrt hA]
  exact hm

/-- Weighted-to-unweighted proximal operator identity
`prox_{α h}^A(x) = A^{-1/2} prox_{α (h ∘ A^{-1/2})}(A^{1/2} x)` whenever the weighted proximal
minimizer set is a subsingleton (in particular, a singleton). -/
theorem weightedProx_eq_posDefSqrt_prox {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hsub : (weightedProxSet A α h x).Subsingleton) :
    weightedProx A α h x =
      Matrix.toEuclideanLin (posDefInvSqrt hA)
        (prox α (h ∘ Matrix.toEuclideanLin (posDefInvSqrt hA))
          (Matrix.toEuclideanLin (posDefSqrt hA) x)) := by
  rw [weightedProx_def, prox_def]
  exact bij_dite_eq (Matrix.toEuclideanLin (posDefSqrt hA))
    (Matrix.toEuclideanLin (posDefInvSqrt hA))
    (toEuclideanLin_posDefInvSqrt_posDefSqrt hA) (toEuclideanLin_posDefSqrt_posDefInvSqrt hA)
    (weightedProxSet A α h x)
    (proxSet α (h ∘ Matrix.toEuclideanLin (posDefInvSqrt hA))
      (Matrix.toEuclideanLin (posDefSqrt hA) x))
    (isMinOn_weightedProxObj_iff_posDefSqrt hA α h x) x hsub

/-- Pointwise multiplication by a diagonal vector `d : ι → ℝ` on `EuclideanSpace ℝ ι`. -/
def diagMulVec {ι : Type*} (d : ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ d i * x i)

/-- Definitional unfolding of `diagMulVec`. -/
lemma diagMulVec_def {ι : Type*} (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagMulVec d x = WithLp.toLp 2 (fun i ↦ d i * x i) := rfl

/-- Coordinate evaluation of `diagMulVec`. -/
@[simp, grind =] lemma diagMulVec_apply {ι : Type*} (d : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    diagMulVec d x i = d i * x i := rfl

/-- `diagMulVec` maps zero to zero. -/
@[simp, grind =] lemma diagMulVec_zero {ι : Type*} (d : ι → ℝ) :
    diagMulVec d 0 = 0 := by ext i; simp

/-- `diagMulVec` commutes with negation. -/
@[simp, grind =] lemma diagMulVec_neg {ι : Type*} (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    diagMulVec d (-x) = -diagMulVec d x := by ext i; simp

/-- `diagMulVec` distributes over subtraction. -/
lemma diagMulVec_sub {ι : Type*} (d : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    diagMulVec d (x - y) = diagMulVec d x - diagMulVec d y := by ext i; simp [mul_sub]

/-- Elementwise square root `i ↦ √(d i)` of a diagonal vector `d : ι → ℝ`. -/
noncomputable def diagSqrt {ι : Type*} (d : ι → ℝ) : ι → ℝ := fun i ↦ Real.sqrt (d i)

/-- Definitional unfolding of `diagSqrt`. -/
lemma diagSqrt_def {ι : Type*} (d : ι → ℝ) : diagSqrt d = fun i ↦ Real.sqrt (d i) := rfl

/-- Evaluation formula for `diagSqrt`. -/
@[simp, grind =] lemma diagSqrt_apply {ι : Type*} (d : ι → ℝ) (i : ι) :
    diagSqrt d i = Real.sqrt (d i) := rfl

/-- Elementwise inverse square root `i ↦ (√(d i))⁻¹` of a diagonal vector `d : ι → ℝ`. -/
noncomputable def diagInvSqrt {ι : Type*} (d : ι → ℝ) : ι → ℝ := fun i ↦ (Real.sqrt (d i))⁻¹

/-- Definitional unfolding of `diagInvSqrt`. -/
lemma diagInvSqrt_def {ι : Type*} (d : ι → ℝ) : diagInvSqrt d = fun i ↦ (Real.sqrt (d i))⁻¹ := rfl

/-- Evaluation formula for `diagInvSqrt`. -/
@[simp, grind =] lemma diagInvSqrt_apply {ι : Type*} (d : ι → ℝ) (i : ι) :
    diagInvSqrt d i = (Real.sqrt (d i))⁻¹ := rfl

/-- `diagMulVec (diagInvSqrt d)` is a left inverse to `diagMulVec (diagSqrt d)` when `0 < d i`. -/
lemma diagMulVec_diagInvSqrt_diagSqrt {ι : Type*} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    diagMulVec (diagInvSqrt d) (diagMulVec (diagSqrt d) x) = x := by
  ext i; simp [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hd i)).ne']

/-- `diagMulVec (diagInvSqrt d)` is a right inverse to `diagMulVec (diagSqrt d)` when `0 < d i`. -/
lemma diagMulVec_diagSqrt_diagInvSqrt {ι : Type*} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (x : EuclideanSpace ℝ ι) :
    diagMulVec (diagSqrt d) (diagMulVec (diagInvSqrt d) x) = x := by
  ext i; simp [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hd i)).ne']

private lemma proxObj_diagSqrt_eq_diagWeightedProxObj {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    proxObj α (h ∘ diagMulVec (diagInvSqrt d))
        (diagMulVec (diagSqrt d) x) (diagMulVec (diagSqrt d) z) =
      diagWeightedProxObj d α h x z := by
  rw [proxObj_def, diagWeightedProxObj_def, Function.comp_apply,
    diagMulVec_diagInvSqrt_diagSqrt hd z, EuclideanSpace.real_norm_sq_eq]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, diagMulVec_apply, diagSqrt_apply]
  have hfac : Real.sqrt (d i) * z i - Real.sqrt (d i) * x i = Real.sqrt (d i) * (z i - x i) := by
    ring
  rw [hfac, mul_pow, Real.sq_sqrt (hd i).le]

/-- Minimality equivalence reducing the diagonally weighted proximal objective to the unweighted
proximal objective via `diagSqrt d` and `diagInvSqrt d`. -/
theorem isMinOn_diagWeightedProxObj_iff_sqrt {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ) (x z : EuclideanSpace ℝ ι) :
    IsMinOn (diagWeightedProxObj d α h x) Set.univ z ↔
      IsMinOn (proxObj α (h ∘ diagMulVec (diagInvSqrt d)) (diagMulVec (diagSqrt d) x))
        Set.univ (diagMulVec (diagSqrt d) z) :=
  bij_isMinOn_iff (diagMulVec (diagSqrt d)) (diagMulVec (diagInvSqrt d))
    (diagMulVec_diagSqrt_diagInvSqrt hd) (diagWeightedProxObj d α h x)
    (proxObj α (h ∘ diagMulVec (diagInvSqrt d)) (diagMulVec (diagSqrt d) x))
    (proxObj_diagSqrt_eq_diagWeightedProxObj hd α h x) z

/-- When `diagWeightedProxSet d α h x` is nonempty and `∀ i, 0 < d i`, applying
`diagMulVec (diagInvSqrt d)` to `prox_{α (h ∘ D^{-1/2})}(D^{1/2} x)` yields an element of
`diagWeightedProxSet d α h x`. -/
lemma diagInvSqrt_prox_mem_diagWeightedProxSet {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hne : (diagWeightedProxSet d α h x).Nonempty) :
    diagMulVec (diagInvSqrt d)
        (prox α (h ∘ diagMulVec (diagInvSqrt d)) (diagMulVec (diagSqrt d) x)) ∈
      diagWeightedProxSet d α h x := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hm := prox_mem_of_nonempty ⟨diagMulVec (diagSqrt d) z₀,
    (isMinOn_diagWeightedProxObj_iff_sqrt hd α h x z₀).mp hz₀⟩
  rw [mem_diagWeightedProxSet_iff, isMinOn_diagWeightedProxObj_iff_sqrt hd,
    diagMulVec_diagSqrt_diagInvSqrt hd]
  exact hm

/-- Diagonal weighted-to-unweighted proximal operator identity
`prox_{α h}^{diag(d)}(x) = D^{-1/2} prox_{α (h ∘ D^{-1/2})}(D^{1/2} x)` whenever `∀ i, 0 < d i`
and `diagWeightedProxSet d α h x` is a subsingleton (in particular, a singleton). -/
theorem diagWeightedProx_eq_sqrt_prox {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (α : ℝ) (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hsub : (diagWeightedProxSet d α h x).Subsingleton) :
    diagWeightedProx d α h x =
      diagMulVec (diagInvSqrt d)
        (prox α (h ∘ diagMulVec (diagInvSqrt d)) (diagMulVec (diagSqrt d) x)) := by
  rw [diagWeightedProx_def, prox_def]
  exact bij_dite_eq (diagMulVec (diagSqrt d)) (diagMulVec (diagInvSqrt d))
    (diagMulVec_diagInvSqrt_diagSqrt hd) (diagMulVec_diagSqrt_diagInvSqrt hd)
    (diagWeightedProxSet d α h x)
    (proxSet α (h ∘ diagMulVec (diagInvSqrt d)) (diagMulVec (diagSqrt d) x))
    (isMinOn_diagWeightedProxObj_iff_sqrt hd α h x) x hsub

end Reduction

/-! ### Group-Separable Decomposition of Diagonally Weighted Proximal Operators -/

section GroupDecomposition

private def patchGroup {ι : Type*} [DecidableEq ι] (g : Finset ι)
    (w z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if i ∈ g then w i else z i)

private lemma groupRestrict_patchGroup_self {ι : Type*} [DecidableEq ι] (g : Finset ι)
    (w z : EuclideanSpace ℝ ι) : groupRestrict g (patchGroup g w z) = groupRestrict g w := by
  ext i; by_cases hi : i ∈ g <;> simp [patchGroup, hi]

private lemma groupRestrict_patchGroup_of_disjoint {ι : Type*} [DecidableEq ι]
    {g₁ g₂ : Finset ι} (hdisj : Disjoint g₁ g₂) (w z : EuclideanSpace ℝ ι) :
    groupRestrict g₁ (patchGroup g₂ w z) = groupRestrict g₁ z := by
  ext i; by_cases hi : i ∈ g₁ <;> simp [patchGroup, hi, Finset.disjoint_left.mp hdisj]

private lemma diagWeightedProxObj_groupRestrict_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α : ℝ) {g : Finset ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ w, f (groupRestrict g w) = f w) (x w : EuclideanSpace ℝ ι) :
    diagWeightedProxObj d α f (groupRestrict g x) (groupRestrict g w) =
      (1 / 2) * (∑ i ∈ g, d i * (w i - x i) ^ 2) + α * f w := by
  rw [diagWeightedProxObj_def, hf w]
  refine congrArg (fun s : ℝ ↦ (1 / 2) * s + α * f w) ?_
  rw [← Finset.sum_subset (Finset.subset_univ g) fun i _ hi ↦ by simp [hi]]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma diagWeightedProxObj_groupRestrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (α : ℝ) {g : Finset ι} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ w, f (groupRestrict g w) = f w) (x w : EuclideanSpace ℝ ι) :
    diagWeightedProxObj d α f (groupRestrict g x) (groupRestrict g w) ≤
      diagWeightedProxObj d α f (groupRestrict g x) w := by
  rw [diagWeightedProxObj_groupRestrict_eq d α hf x w, diagWeightedProxObj_def]
  have hsum : ∑ i ∈ g, d i * (w i - x i) ^ 2 ≤ ∑ i : ι, d i * (w i - groupRestrict g x i) ^ 2 := by
    have hg : ∑ i ∈ g, d i * (w i - groupRestrict g x i) ^ 2 = ∑ i ∈ g, d i * (w i - x i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [← Finset.sum_add_sum_compl g (fun i ↦ d i * (w i - groupRestrict g x i) ^ 2), hg]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
  linarith

private lemma diagWeightedProxObj_group_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (α : ℝ) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id)
    {h_g : Finset ι → EuclideanSpace ℝ ι → ℝ}
    (hh_g : ∀ g ∈ G, ∀ w, h_g g (groupRestrict g w) = h_g g w)
    (x w : EuclideanSpace ℝ ι) :
    diagWeightedProxObj d α (fun z ↦ ∑ g ∈ G, h_g g z) x w =
      (∑ g ∈ G, diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g w)) +
        (1 / 2) * ∑ i ∈ (G.biUnion id)ᶜ, d i * (w i - x i) ^ 2 := by
  rw [diagWeightedProxObj_def,
    ← Finset.sum_add_sum_compl (G.biUnion id) (fun i ↦ d i * (w i - x i) ^ 2),
    Finset.sum_biUnion fun g₁ hg₁ g₂ hg₂ hne ↦ hG hg₁ hg₂ hne]
  have hsum_groups :
      ∑ g ∈ G, diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g w) =
        (1 / 2) * (∑ g ∈ G, ∑ i ∈ g, d i * (w i - x i) ^ 2) + α * ∑ g ∈ G, h_g g w := by
    calc ∑ g ∈ G, diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g w)
        = ∑ g ∈ G, ((1 / 2) * (∑ i ∈ g, d i * (w i - x i) ^ 2) + α * h_g g w) :=
          Finset.sum_congr rfl fun g hg ↦ diagWeightedProxObj_groupRestrict_eq d α (hh_g g hg) x w
      _ = (1 / 2) * (∑ g ∈ G, ∑ i ∈ g, d i * (w i - x i) ^ 2) + α * ∑ g ∈ G, h_g g w := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_groups]; simp only [id_eq]; ring

/-- Separable group characterization of global minimizers of `diagWeightedProxObj` for a
pairwise-disjoint collection of groups `G` and group-supported penalties `h_g`. -/
theorem isMinOn_diagWeightedProxObj_group_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (α : ℝ) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id)
    {h_g : Finset ι → EuclideanSpace ℝ ι → ℝ}
    (hh_g : ∀ g ∈ G, ∀ w, h_g g (groupRestrict g w) = h_g g w)
    (x z : EuclideanSpace ℝ ι) :
    IsMinOn (diagWeightedProxObj d α (fun w ↦ ∑ g ∈ G, h_g g w) x) Set.univ z ↔
      (∀ g ∈ G, IsMinOn (diagWeightedProxObj d α (h_g g) (groupRestrict g x)) Set.univ
        (groupRestrict g z)) ∧
      (∀ i, (∀ g ∈ G, i ∉ g) → z i = x i) := by
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left]
  constructor
  · intro hz; refine ⟨fun g₀ hg₀ w ↦ ?_, fun i₀ hi₀ ↦ ?_⟩
    · let y := patchGroup g₀ w z
      have hy_compl : ∑ i ∈ (G.biUnion id)ᶜ, d i * (y i - x i) ^ 2 =
          ∑ i ∈ (G.biUnion id)ᶜ, d i * (z i - x i) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
        have hi₀ : i ∉ g₀ :=
          fun hm ↦ (Finset.mem_compl.mp hi) (Finset.mem_biUnion.mpr ⟨g₀, hg₀, hm⟩)
        simp [y, patchGroup, hi₀]
      have hle := hz y
      rw [diagWeightedProxObj_group_decomp d α hG hh_g x z,
        diagWeightedProxObj_group_decomp d α hG hh_g x y, hy_compl] at hle
      have hsum_le :
          ∑ g ∈ G, diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g z) ≤
            ∑ g ∈ G, diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g y) := by
        linarith
      have herase :
          ∑ g ∈ G.erase g₀,
              diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g y) =
            ∑ g ∈ G.erase g₀,
              diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g z) :=
        Finset.sum_congr rfl fun g hg ↦ by
          have hdisj : Disjoint g g₀ :=
            hG (Finset.mem_of_mem_erase hg) hg₀ (Finset.ne_of_mem_erase hg)
          rw [groupRestrict_patchGroup_of_disjoint hdisj]
      rw [← Finset.add_sum_erase _ _ hg₀, ← Finset.add_sum_erase _ _ hg₀, herase] at hsum_le
      have hg₀_le :
          diagWeightedProxObj d α (h_g g₀) (groupRestrict g₀ x) (groupRestrict g₀ z) ≤
            diagWeightedProxObj d α (h_g g₀) (groupRestrict g₀ x) (groupRestrict g₀ w) := by
        rw [← groupRestrict_patchGroup_self g₀ w z]; linarith
      exact hg₀_le.trans (diagWeightedProxObj_groupRestrict_le hd α (hh_g g₀ hg₀) x w)
    · let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then x i₀ else z i)
      have hy_groups : ∀ g ∈ G, groupRestrict g y = groupRestrict g z := fun g hg ↦ by
        ext i; by_cases hi : i ∈ g
        · have hne : i ≠ i₀ := fun heq ↦ hi₀ g hg (heq ▸ hi)
          simp [y, hi, hne]
        · simp [hi]
      have hgroups_eq :
          ∑ g ∈ G, diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g y) =
            ∑ g ∈ G, diagWeightedProxObj d α (h_g g) (groupRestrict g x) (groupRestrict g z) :=
        Finset.sum_congr rfl fun g hg ↦ by rw [hy_groups g hg]
      have hle := hz y
      rw [diagWeightedProxObj_group_decomp d α hG hh_g x z,
        diagWeightedProxObj_group_decomp d α hG hh_g x y, hgroups_eq] at hle
      have hcompl_le :
          ∑ i ∈ (G.biUnion id)ᶜ, d i * (z i - x i) ^ 2 ≤
            ∑ i ∈ (G.biUnion id)ᶜ, d i * (y i - x i) ^ 2 := by linarith
      have hi₀_mem : i₀ ∈ (G.biUnion id)ᶜ := by
        rw [Finset.mem_compl, Finset.mem_biUnion]; rintro ⟨g, hg, hm⟩; exact hi₀ g hg hm
      have herase :
          ∑ i ∈ (G.biUnion id)ᶜ.erase i₀, d i * (y i - x i) ^ 2 =
            ∑ i ∈ (G.biUnion id)ᶜ.erase i₀, d i * (z i - x i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [y, Finset.ne_of_mem_erase hi]
      rw [← Finset.add_sum_erase _ _ hi₀_mem, ← Finset.add_sum_erase _ _ hi₀_mem,
        herase] at hcompl_le
      have hy_i₀ : y i₀ = x i₀ := by simp [y]
      rw [hy_i₀, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hcompl_le
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith) (hd i₀)) (sq_nonneg _)))
  · rintro ⟨hz_g, hz_compl⟩ y
    rw [diagWeightedProxObj_group_decomp d α hG hh_g x z,
      diagWeightedProxObj_group_decomp d α hG hh_g x y]
    have hsum_le := Finset.sum_le_sum fun g hg ↦ hz_g g hg (groupRestrict g y)
    have hz_compl_zero : ∑ i ∈ (G.biUnion id)ᶜ, d i * (z i - x i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hz_compl i fun g hg hm ↦ (Finset.mem_compl.mp hi) (Finset.mem_biUnion.mpr ⟨g, hg, hm⟩),
          sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    have hy_compl_nonneg : 0 ≤ ∑ i ∈ (G.biUnion id)ᶜ, d i * (y i - x i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _)
    linarith

/-- Any global minimizer `w` of `diagWeightedProxObj d α f (groupRestrict g x)` with `∀ i, 0 < d i`
and `f (groupRestrict g w) = f w` is supported on `g`, i.e., `groupRestrict g w = w`. -/
lemma groupRestrict_eq_self_of_isMinOn_diagWeightedProxObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (α : ℝ) {g : Finset ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ∀ w, f (groupRestrict g w) = f w)
    (x w : EuclideanSpace ℝ ι)
    (hw : IsMinOn (diagWeightedProxObj d α f (groupRestrict g x)) Set.univ w) :
    groupRestrict g w = w := by
  have hle : diagWeightedProxObj d α f (groupRestrict g x) w ≤
      diagWeightedProxObj d α f (groupRestrict g x) (groupRestrict g w) := hw (Set.mem_univ _)
  have hg_eq : ∑ i ∈ g, d i * (w i - groupRestrict g x i) ^ 2 =
      ∑ i ∈ g, d i * (w i - x i) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hcompl_eq : ∑ i ∈ gᶜ, d i * (w i - groupRestrict g x i) ^ 2 = ∑ i ∈ gᶜ, d i * (w i) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
  rw [diagWeightedProxObj_def, diagWeightedProxObj_groupRestrict_eq d α hf x w,
    ← Finset.sum_add_sum_compl g (fun i ↦ d i * (w i - groupRestrict g x i) ^ 2),
    hg_eq, hcompl_eq] at hle
  have hcompl_zero : ∑ i ∈ gᶜ, d i * (w i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
  ext i; by_cases hi : i ∈ g
  · simp [hi]
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (hd j).le (sq_nonneg _))).mp hcompl_zero i (Finset.mem_compl.mpr hi)
    have hw_zero : w i = 0 := by
      rcases mul_eq_zero.mp hterm with hd0 | hw0
      · exact absurd hd0 (hd i).ne'
      · exact sq_eq_zero_iff.mp hw0
    simp [hi, hw_zero]

/-- Explicit group decomposition of `diagWeightedProx` when `G` is pairwise disjoint and each
group subproblem admits a unique minimizer `z_g g` supported on `g`. -/
theorem diagWeightedProx_group_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (α : ℝ) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id)
    {h_g : Finset ι → EuclideanSpace ℝ ι → ℝ}
    (hh_g : ∀ g ∈ G, ∀ w, h_g g (groupRestrict g w) = h_g g w)
    (x : EuclideanSpace ℝ ι) (z_g : Finset ι → EuclideanSpace ℝ ι)
    (hz_g : ∀ g ∈ G, diagWeightedProxSet d α (h_g g) (groupRestrict g x) = {z_g g})
    (hz_g_restrict : ∀ g ∈ G, groupRestrict g (z_g g) = z_g g) :
    diagWeightedProx d α (fun w ↦ ∑ g ∈ G, h_g g w) x =
      (∑ g ∈ G, z_g g) + groupRestrict (G.biUnion id)ᶜ x := by
  let zStar : EuclideanSpace ℝ ι := (∑ g ∈ G, z_g g) + groupRestrict (G.biUnion id)ᶜ x
  have hsum_apply : ∀ i, (∑ g ∈ G, z_g g) i = ∑ g ∈ G, z_g g i := fun i ↦ by
    change WithLp.ofLp (∑ g ∈ G, z_g g) i = ∑ g ∈ G, WithLp.ofLp (z_g g) i
    simp [WithLp.ofLp_sum]
  have hzStar_group : ∀ g ∈ G, groupRestrict g zStar = z_g g := by
    intro g₀ hg₀; ext i; simp only [zStar, groupRestrict_apply, PiLp.add_apply]
    by_cases hi : i ∈ g₀
    · have hi_nc : i ∉ (G.biUnion id)ᶜ :=
        fun hc ↦ (Finset.mem_compl.mp hc) (Finset.mem_biUnion.mpr ⟨g₀, hg₀, hi⟩)
      have hsum_single : ∑ g ∈ G, z_g g i = z_g g₀ i := by
        rw [← Finset.add_sum_erase _ _ hg₀]
        have herase : ∑ g ∈ G.erase g₀, z_g g i = 0 := Finset.sum_eq_zero fun g hg ↦ by
          have hdisj := hG (Finset.mem_of_mem_erase hg) hg₀ (Finset.ne_of_mem_erase hg)
          have hni : i ∉ g := Finset.disjoint_right.mp hdisj hi
          rw [← hz_g_restrict g (Finset.mem_of_mem_erase hg), groupRestrict_apply]; simp [hni]
        rw [herase, add_zero]
      simp [hi, hi_nc, hsum_apply, hsum_single]
    · have hzg_zero : z_g g₀ i = 0 := by
        rw [← hz_g_restrict g₀ hg₀, groupRestrict_apply]; simp [hi]
      simp [hi, hzg_zero]
  have hzStar_compl : ∀ i, (∀ g ∈ G, i ∉ g) → zStar i = x i := fun i hi ↦ by
    have hi_compl : i ∈ (G.biUnion id)ᶜ := by
      rw [Finset.mem_compl, Finset.mem_biUnion]; rintro ⟨g, hg, hm⟩; exact hi g hg hm
    have hsum_zero : ∑ g ∈ G, z_g g i = 0 := Finset.sum_eq_zero fun g hg ↦ by
      rw [← hz_g_restrict g hg, groupRestrict_apply]; simp [hi g hg]
    simp [zStar, hi_compl, hsum_apply, hsum_zero]
  have hsing : diagWeightedProxSet d α (fun w ↦ ∑ g ∈ G, h_g g w) x = {zStar} := by
    ext w
    rw [Set.mem_singleton_iff, mem_diagWeightedProxSet_iff,
      isMinOn_diagWeightedProxObj_group_iff hd α hG hh_g x w]
    refine ⟨fun ⟨hw_g, hw_compl⟩ ↦ ?_, fun hweq ↦ hweq ▸ ⟨fun g hg ↦ ?_, hzStar_compl⟩⟩
    · ext i; by_cases hex : ∃ g ∈ G, i ∈ g
      · obtain ⟨g, hg, hi⟩ := hex
        have hwg_eq : groupRestrict g w = z_g g := by
          have hm : groupRestrict g w ∈ diagWeightedProxSet d α (h_g g) (groupRestrict g x) :=
            hw_g g hg
          rwa [hz_g g hg, Set.mem_singleton_iff] at hm
        have h1 : w i = groupRestrict g w i := by simp [hi]
        rw [h1, hwg_eq, ← hzStar_group g hg, groupRestrict_apply]; simp [hi]
      · push Not at hex; rw [hw_compl i hex, hzStar_compl i hex]
    · rw [hzStar_group g hg]
      have hm : z_g g ∈ diagWeightedProxSet d α (h_g g) (groupRestrict g x) := by
        rw [hz_g g hg]; exact Set.mem_singleton _
      exact hm
  exact diagWeightedProx_eq_of_eq_singleton hsing

/-- Specialization of `diagWeightedProx_group_eq` when the disjoint groups cover all coordinates
(`G.biUnion id = Finset.univ`). -/
theorem diagWeightedProx_group_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (α : ℝ) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {h_g : Finset ι → EuclideanSpace ℝ ι → ℝ}
    (hh_g : ∀ g ∈ G, ∀ w, h_g g (groupRestrict g w) = h_g g w)
    (x : EuclideanSpace ℝ ι) (z_g : Finset ι → EuclideanSpace ℝ ι)
    (hz_g : ∀ g ∈ G, diagWeightedProxSet d α (h_g g) (groupRestrict g x) = {z_g g})
    (hz_g_restrict : ∀ g ∈ G, groupRestrict g (z_g g) = z_g g) :
    diagWeightedProx d α (fun w ↦ ∑ g ∈ G, h_g g w) x = ∑ g ∈ G, z_g g := by
  rw [diagWeightedProx_group_eq hd α hG hh_g x z_g hz_g hz_g_restrict, hcover]
  have hempty : groupRestrict (Finset.univ : Finset ι)ᶜ x = 0 := by ext i; simp
  rw [hempty, add_zero]

end GroupDecomposition

end Papers.arxiv_2102_03869
