module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Darbon, Gabriel P. Langlois,
   "Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual
   hybrid gradient algorithms", arXiv:2111.15426, https://arxiv.org/abs/2111.15426. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_15426.ExplicitAlgorithm
public import Papers.arxiv_2111_15426.Problem
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.FirstOrder.GroupSparse
import PaperLib.Statistics.HighDimensional.SoftThresholding
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2111_15426.LassoConvergence
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# General Proper, LSC, Convex Penalties for Adaptive Nonlinear PDHG

Formalizes the problem setup and proximal algorithm for Section 3 (`2_methodology.tex`, line 138):
adapting the adaptive nonlinear PDHG algorithm (Eq. (13), Eq. (14)
repaired) to logistic regression regularized by an arbitrary proper, lower semicontinuous, convex
extended-real penalty $R : \mathbb{R}^n \to \overline{\mathbb{R}}$.

## Main declarations

- `Papers.arxiv_2111_15426.logisticFitTerm`, `Papers.arxiv_2111_15426.genObjective`,
  `Papers.arxiv_2111_15426.genLagrangian`, `Papers.arxiv_2111_15426.genLagrangianReal`,
  `Papers.arxiv_2111_15426.IsGenSaddlePoint`: regularized objective, extended-real saddle
  Lagrangian (with guarded real representative on $\mathrm{dom}\,R$), and saddle-point predicate.
- `Papers.arxiv_2111_15426.isGenSaddlePoint_iff_optCond`,
  `Papers.arxiv_2111_15426.isGenSaddlePoint_of_isMinOn_genObjective`,
  `Papers.arxiv_2111_15426.isMinOn_genObjective_of_isGenSaddlePoint`,
  `Papers.arxiv_2111_15426.eq_dual_of_isGenSaddlePoint`: saddle-point optimality conditions,
  equivalence with primal global minimizers, and dual saddle-point uniqueness.
- `Papers.arxiv_2111_15426.genConvexPrimalProxObj`,
  `Papers.arxiv_2111_15426.genConvexPrimalNext`,
  `Papers.arxiv_2111_15426.isMinOn_genConvexPrimalProxObj_iff_eq`,
  `Papers.arxiv_2111_15426.genConvexPrimalStep_variational_real`,
  `Papers.arxiv_2111_15426.genConvexStep`,
  `Papers.arxiv_2111_15426.genConvexSeq`,
  `Papers.arxiv_2111_15426.oneStep_genConvex_saddle_gap_le`,
  `Papers.arxiv_2111_15426.genConvexSeq_eq_lassoSeq`: proximal update of $m R$ via
  `TauCeti.proximalMap`, domain invariance, proximal variational inequality, adaptive PDHG
  sequence, one-step saddle-gap bound, and exact agreement with `lassoSeq` when
  $R(\theta) = \lambda\|\theta\|_1$.

## Source correspondence

- `2_methodology.tex`, Section 3 (lines 107–138): general proper,
  lower semicontinuous, convex penalty extension of Eq. (13) and
  Eq. (14) under solution existence.
- Uses the repaired $4/m$ Pinsker modulus and
  $\sigma^{(0)} = 2 / (m \tau^{(0)} \|A\|_{\mathrm{op}}^2)$ step-size condition; see
  `README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section GeneralConvexPenalty

/-! ### 1. Extended-real objective, saddle Lagrangian, and optimality equivalence -/

/-- Unregularized logistic regression data-fit term
$\theta \mapsto \frac{1}{m}\sum_{i=1}^m \log(1 + \exp((A\theta)_i)) -
\frac{1}{m}\langle y, A\theta\rangle$. -/
@[expose] noncomputable def logisticFitTerm (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
    (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ)

lemma logisticFitTerm_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin n)) :
    logisticFitTerm m n A y θ =
      (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin θ) := rfl

/-- Regularized binary logistic regression objective for a general extended-real penalty
$R : \mathbb{R}^n \to \overline{\mathbb{R}}$. -/
@[expose] noncomputable def genObjective (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) : EReal :=
  (logisticFitTerm m n A y θ : EReal) + R θ

lemma genObjective_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) :
    genObjective m n A y R θ = (logisticFitTerm m n A y θ : EReal) + R θ := rfl

lemma genObjective_ne_bot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    {θ : EuclideanSpace ℝ (Fin n)} (hbot : R θ ≠ ⊥) :
    genObjective m n A y R θ ≠ ⊥ := by
  rw [genObjective_def]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hbot⟩

lemma genObjective_eq_top_iff (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) :
    genObjective m n A y R θ = ⊤ ↔ R θ = ⊤ := by
  rw [genObjective_def]
  cases h : R θ with
  | bot => simp
  | coe r => simp [← EReal.coe_add]
  | top => simp

/-- Extended-real saddle-point Lagrangian for a general penalty $R : \mathbb{R}^n \to
\overline{\mathbb{R}}$. -/
@[expose] noncomputable def genLagrangian (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((-(m : ℝ)⁻¹ * psiFunReal m s -
    (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ) : ℝ) : EReal) +
    R θ

lemma genLagrangian_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    genLagrangian m n A y R θ s =
      ((-(m : ℝ)⁻¹ * psiFunReal m s -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s)
          (A.toEuclideanLin θ) : ℝ) : EReal) + R θ := rfl

/-- Real representative of `genLagrangian` on $\mathrm{dom}\,R \times [0, 1]^m$. -/
@[expose] noncomputable def genLagrangianReal (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(m : ℝ)⁻¹ * psiFunReal m s -
    (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ) +
    (R θ).toReal

lemma genLagrangianReal_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θ : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    genLagrangianReal m n A y R θ s =
      -(m : ℝ)⁻¹ * psiFunReal m s -
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θ) +
        (R θ).toReal := rfl

lemma genLagrangian_eq_coe_genLagrangianReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    {θ : EuclideanSpace ℝ (Fin n)} (hbot : R θ ≠ ⊥) (htop : R θ ≠ ⊤)
    (s : EuclideanSpace ℝ (Fin m)) :
    genLagrangian m n A y R θ s = (genLagrangianReal m n A y R θ s : EReal) := by
  rw [genLagrangian_def, genLagrangianReal_def, EReal.coe_add, EReal.coe_toReal htop hbot]

lemma genLagrangian_eq_top_of_eq_top {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    {θ : EuclideanSpace ℝ (Fin n)} (htop : R θ = ⊤) (s : EuclideanSpace ℝ (Fin m)) :
    genLagrangian m n A y R θ s = ⊤ := by
  rw [genLagrangian_def, htop, EReal.coe_add_top]

/-- A pair `(θStar, sStar)` is a saddle point of `genLagrangian` on
$\mathbb{R}^n \times [0, 1]^m$ when $R(\theta^*) \in \mathbb{R}$, $s^* \in [0, 1]^m$, and
$L(\theta^*, s) \le L(\theta^*, s^*) \le L(\theta, s^*)$ for all $s \in [0, 1]^m$ and
$\theta \in \mathbb{R}^n$. -/
@[expose] def IsGenSaddlePoint (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (R θStar ≠ ⊥ ∧ R θStar ≠ ⊤) ∧
    (∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
      genLagrangian m n A y R θStar s ≤ genLagrangian m n A y R θStar sStar) ∧
    (∀ θ : EuclideanSpace ℝ (Fin n),
      genLagrangian m n A y R θStar sStar ≤ genLagrangian m n A y R θ sStar)

lemma isGenSaddlePoint_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) :
    IsGenSaddlePoint m n A y R θStar sStar ↔
      (R θStar ≠ ⊥ ∧ R θStar ≠ ⊤) ∧
      (∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        genLagrangian m n A y R θStar s ≤ genLagrangian m n A y R θStar sStar) ∧
      (∀ θ : EuclideanSpace ℝ (Fin n),
        genLagrangian m n A y R θStar sStar ≤ genLagrangian m n A y R θ sStar) :=
  Iff.rfl

private lemma inner_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ u (A.toEuclideanLin v) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin u) v := by
  have hadj_eq : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    have h0 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm
  have h2 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (A.toEuclideanLin v) u =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ v (LinearMap.adjoint A.toEuclideanLin u) :=
    (LinearMap.adjoint_inner_right A.toEuclideanLin v u).symm
  rw [real_inner_comm, h2, hadj_eq, real_inner_comm]

private lemma grad_logisticFitTerm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (θStar : EuclideanSpace ℝ (Fin n)) :
    let sStar : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))
    HasGradientAt (logisticFitTerm m n A y)
      (-((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar))) θStar := by
  intro sStar
  have hadj := inner_toEuclideanLin A
  have hA_fderiv : HasFDerivAt
      (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      A.toEuclideanLin.toContinuousLinearMap θStar :=
    A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
  have hcoord : ∀ i : Fin m,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ logisticLoss1D (A.toEuclideanLin z i))
        (Real.sigmoid (A.toEuclideanLin θStar i) •
          ((EuclideanSpace.proj (ι := Fin m) i :
            StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
            A.toEuclideanLin.toContinuousLinearMap)) θStar := fun i ↦ by
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin z i)
        ((EuclideanSpace.proj (ι := Fin m) i :
          StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
          A.toEuclideanLin.toContinuousLinearMap) θStar :=
      ((EuclideanSpace.proj (ι := Fin m) i :
        StrongDual ℝ (EuclideanSpace ℝ (Fin m))).hasFDerivAt).comp θStar hA_fderiv
    simpa only [Function.comp_def] using
      (hasDerivAt_logisticLoss1D (A.toEuclideanLin θStar i)).comp_hasFDerivAt θStar hproj
  have hsum := (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).const_mul (m : ℝ)⁻¹
  have hlin : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z))
      ((m : ℝ)⁻¹ • ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap)) θStar :=
    ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap).hasFDerivAt.const_mul (m : ℝ)⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg_eq : logisticFitTerm m n A y =
      ((fun z ↦ (m : ℝ)⁻¹ * (∑ i : Fin m, fun w ↦ logisticLoss1D (A.toEuclideanLin w i)) z) -
        (fun z ↦ (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y (A.toEuclideanLin z))) := by
    ext z; simp [logisticFitTerm_def]
  rw [hg_eq]
  have hcomb := hsum.sub hlin
  have heq_grad :
      (m : ℝ)⁻¹ • ∑ i : Fin m, Real.sigmoid (A.toEuclideanLin θStar i) •
          ((EuclideanSpace.proj (ι := Fin m) i :
            StrongDual ℝ (EuclideanSpace ℝ (Fin m))).comp
            A.toEuclideanLin.toContinuousLinearMap) -
        (m : ℝ)⁻¹ • ((innerSL ℝ y).comp A.toEuclideanLin.toContinuousLinearMap) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (-((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar))) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, sub_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      EuclideanSpace.coe_proj, innerSL_apply_apply, smul_eq_mul, inner_neg_left,
      real_inner_smul_left, ← hadj]
    have hs_inner : ∑ i : Fin m, Real.sigmoid (A.toEuclideanLin θStar i) * A.toEuclideanLin v i =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ sStar (A.toEuclideanLin v) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sStar, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hs_inner, inner_sub_left]; ring
  rwa [← heq_grad]

private lemma gen_dual_max_iff_sigmoid {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    {θStar : EuclideanSpace ℝ (Fin n)} (hbot : R θStar ≠ ⊥) (htop : R θStar ≠ ⊤)
    {sStar : EuclideanSpace ℝ (Fin m)} (hsStar : ∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        genLagrangian m n A y R θStar s ≤ genLagrangian m n A y R θStar sStar) ↔
      ∀ i : Fin m, sStar i = Real.sigmoid (A.toEuclideanLin θStar i) := by
  let Rr : EuclideanSpace ℝ (Fin n) → ℝ := fun θ ↦ if θ = θStar then (R θStar).toReal else 0
  have heq_iff :
      (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        genLagrangian m n A y R θStar s ≤ genLagrangian m n A y R θStar sStar) ↔
      (∀ s : EuclideanSpace ℝ (Fin m), (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) →
        -(m : ℝ)⁻¹ * psiFunReal m s - (m : ℝ)⁻¹ *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θStar) ≤
        -(m : ℝ)⁻¹ * psiFunReal m sStar - (m : ℝ)⁻¹ *
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θStar)) := by
    refine forall₂_congr fun s _ ↦ ?_
    rw [genLagrangian_eq_coe_genLagrangianReal A y hbot htop s,
      genLagrangian_eq_coe_genLagrangianReal A y hbot htop sStar, EReal.coe_le_coe_iff,
      genLagrangianReal_def, genLagrangianReal_def]
    constructor <;> intro h <;> linarith
  rw [heq_iff]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro hmax i
    set u_i : ℝ := A.toEuclideanLin θStar i
    set sig_i : ℝ := Real.sigmoid u_i
    have hsig_mem : sig_i ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sigmoid_nonneg u_i, Real.sigmoid_le_one u_i⟩
    let s_cand : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (Function.update (fun j ↦ sStar j) i sig_i)
    have hs_cand : ∀ j : Fin m, s_cand j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [s_cand] using hsig_mem
      · simpa [s_cand, Function.update_of_ne hj] using hsStar j
    have hle := hmax s_cand hs_cand
    simp only [inner_sub_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      psiFunReal_def] at hle
    have hcomm1 : ∑ x : Fin m, A.toEuclideanLin θStar x * s_cand x =
        ∑ j : Fin m, s_cand j * A.toEuclideanLin θStar j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hcomm2 : ∑ x : Fin m, A.toEuclideanLin θStar x * sStar x =
        ∑ j : Fin m, sStar j * A.toEuclideanLin θStar j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hle' : (m : ℝ)⁻¹ * (∑ j : Fin m, s_cand j * A.toEuclideanLin θStar j -
        ∑ j : Fin m, binaryNegEntropy1D (s_cand j)) ≤
        (m : ℝ)⁻¹ * (∑ j : Fin m, sStar j * A.toEuclideanLin θStar j -
        ∑ j : Fin m, binaryNegEntropy1D (sStar j)) := by
      rw [← hcomm1, ← hcomm2]; linarith
    have hle_sum : sig_i * u_i - binaryNegEntropy1D sig_i ≤
        sStar i * u_i - binaryNegEntropy1D (sStar i) := by
      have h1 := le_of_mul_le_mul_left hle' (inv_pos.mpr hm_pos)
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h1
      have hrest : ∑ j ∈ Finset.univ.erase i, (s_cand j * A.toEuclideanLin θStar j -
          binaryNegEntropy1D (s_cand j)) =
          ∑ j ∈ Finset.univ.erase i, (sStar j * A.toEuclideanLin θStar j -
          binaryNegEntropy1D (sStar j)) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [s_cand, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hi_cand : s_cand i = sig_i := by simp [s_cand]
      rw [hrest, hi_cand] at h1
      dsimp only [u_i]; linarith
    have hfy (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        t * u_i - binaryNegEntropy1D t ≤ logisticLoss1D u_i := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (logisticLoss1D x : EReal)) u_i t
      rw [fenchelConjugate_logisticLoss1D, ite_eq_left ht, innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial] at h
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
      linarith
    have hsig_val : sig_i * u_i - binaryNegEntropy1D sig_i = logisticLoss1D u_i := by
      dsimp only [sig_i]; linarith [binaryNegEntropy1D_sigmoid_sub u_i]
    have h_eq_min : binaryNegEntropy1D (sStar i) - u_i * sStar i =
        binaryNegEntropy1D sig_i - u_i * sig_i := by
      have := hfy (sStar i) (hsStar i); linarith
    have hmin_sig : IsMinOn (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) (Set.Icc 0 1) sig_i :=
      fun t ht ↦ by have := hfy t ht; change binaryNegEntropy1D sig_i - u_i * sig_i ≤ _; linarith
    have hmin_s :
        IsMinOn (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) (Set.Icc 0 1) (sStar i) :=
      fun t ht ↦ by
        change binaryNegEntropy1D (sStar i) - u_i * sStar i ≤ _; rw [h_eq_min]; exact hmin_sig ht
    have hstrict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t : ℝ ↦ binaryNegEntropy1D t - u_i * t) :=
      strictConvexOn_binaryNegEntropy1D.sub_concaveOn
        ((LinearMap.mul ℝ ℝ u_i).concaveOn (convex_Icc 0 1))
    exact hstrict.eq_of_isMinOn hmin_s hmin_sig (hsStar i) hsig_mem
  · intro hsig s hs
    have hsub : ∀ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i ≤
        binaryNegEntropy1D (s i) - binaryNegEntropy1D (sStar i) := fun i ↦ by
      rw [hsig i]
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (logisticLoss1D x : EReal)) (A.toEuclideanLin θStar i) (s i)
      rw [fenchelConjugate_logisticLoss1D, ite_eq_left (hs i), innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial] at hfy
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
      linarith [binaryNegEntropy1D_sigmoid_sub (A.toEuclideanLin θStar i)]
    have hsum : ∑ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i ≤
        psiFunReal m s - psiFunReal m sStar := by
      rw [psiFunReal_def, psiFunReal_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hsub i
    have hdiff_in :
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar) (A.toEuclideanLin θStar) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin θStar) =
        ∑ i : Fin m, (s i - sStar i) * A.toEuclideanLin θStar i := by
      rw [← inner_sub_left, show (y - sStar) - (y - s) = s - sStar by abel, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]
    have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
    nlinarith

/-- **First-order optimality conditions for `genLagrangian`**:
for $0 < m$ and any $R : \mathbb{R}^n \to \overline{\mathbb{R}}$, `(θStar, sStar)` is a saddle
point iff $\frac{1}{m} A^T (y - s^*) \in \partial R(\theta^*)$ and
$s_i^* = (1 + \exp(-(A\theta^*)_i))^{-1}$ for all $i$. -/
theorem isGenSaddlePoint_iff_optCond {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin n) → EReal)
    (θStar : EuclideanSpace ℝ (Fin n)) (sStar : EuclideanSpace ℝ (Fin m)) :
    IsGenSaddlePoint m n A y R θStar sStar ↔
      ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) R θStar) ∧
      (∀ i : Fin m, sStar i = Real.sigmoid (A.toEuclideanLin θStar i)) := by
  have hprimal_iff (hbot : R θStar ≠ ⊥) (htop : R θStar ≠ ⊤) :
      (∀ θ : EuclideanSpace ℝ (Fin n),
        genLagrangian m n A y R θStar sStar ≤ genLagrangian m n A y R θ sStar) ↔
      ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) R θStar) := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨fun h ↦ ⟨hbot, htop, fun θ ↦ ?_⟩, fun ⟨_, _, h⟩ θ ↦ ?_⟩
    · have hθ := h θ
      rw [genLagrangian_def, genLagrangian_def] at hθ
      have hcomm :
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θStar)
              ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar)) =
            @inner ℝ (EuclideanSpace ℝ (Fin n)) _ ((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar))
              (θ - θStar) := real_inner_comm _ _
      cases hRθ : R θ with
      | top => simp
      | bot =>
        rw [hRθ, EReal.add_bot] at hθ
        have hnb := EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot (-(m : ℝ)⁻¹ * psiFunReal m sStar -
          (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - sStar)
            (A.toEuclideanLin θStar)), hbot⟩
        exact absurd (le_bot_iff.mp hθ) hnb
      | coe r =>
        rw [← EReal.coe_toReal htop hbot, hRθ, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hθ
        rw [← EReal.coe_toReal htop hbot, innerₗ_apply_apply, hcomm, real_inner_smul_left,
          inner_sub_right, ← inner_toEuclideanLin A _ θ, ← inner_toEuclideanLin A _ θStar,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
    · have hθ := h θ
      rw [genLagrangian_def, genLagrangian_def]
      cases hRθ : R θ with
      | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      | bot =>
        rw [hRθ] at hθ
        exact absurd (le_bot_iff.mp hθ) (EReal.add_ne_bot_iff.mpr ⟨hbot, EReal.coe_ne_bot _⟩)
      | coe r =>
        rw [← EReal.coe_toReal htop hbot, hRθ, innerₗ_apply_apply,
          real_inner_comm _ _, real_inner_smul_left, inner_sub_right,
          ← inner_toEuclideanLin A _ θ, ← inner_toEuclideanLin A _ θStar, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hθ
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
  rw [isGenSaddlePoint_def]
  constructor
  · rintro ⟨⟨hbot, htop⟩, hs_mem, hdual, hprimal⟩
    exact ⟨(hprimal_iff hbot htop).mp hprimal,
      (gen_dual_max_iff_sigmoid hm A y R hbot htop hs_mem).mp hdual⟩
  · rintro ⟨hopt, hsig⟩
    have hbot := TauCeti.ne_bot_of_mem_subdifferential _ hopt
    have htop := TauCeti.ne_top_of_mem_subdifferential _ hopt
    have hs_mem : ∀ i : Fin m, sStar i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      rw [hsig i]; exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
    exact ⟨⟨hbot, htop⟩, hs_mem,
      (gen_dual_max_iff_sigmoid hm A y R hbot htop hs_mem).mpr hsig,
      (hprimal_iff hbot htop).mpr hopt⟩

/-- **Saddle point from any global primal minimizer** of `genObjective` when $R$ is proper and
convex (`2_methodology.tex`, line 138). -/
theorem isGenSaddlePoint_of_isMinOn_genObjective {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    {θStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (genObjective m n A y R) Set.univ θStar) :
    IsGenSaddlePoint m n A y R θStar
      (WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))) := by
  let sStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ Real.sigmoid (A.toEuclideanLin θStar i))
  have hθStar_top : R θStar ≠ ⊤ := by
    obtain ⟨θ₀, hθ₀⟩ := hR_prop.exists_ne_top
    have hle : genObjective m n A y R θStar ≤ genObjective m n A y R θ₀ := hmin (Set.mem_univ θ₀)
    intro htop
    rw [genObjective_def, htop, EReal.coe_add_top, top_le_iff, genObjective_eq_top_iff] at hle
    exact hθ₀ hle
  have hθStar_bot : R θStar ≠ ⊥ := hR_prop.ne_bot θStar
  refine (isGenSaddlePoint_iff_optCond hm A y R θStar sStar).mpr ⟨?_, fun _ ↦ rfl⟩
  let gFun := logisticFitTerm m n A y
  let gGrad : EuclideanSpace ℝ (Fin n) := -((m : ℝ)⁻¹ • Aᵀ.toEuclideanLin (y - sStar))
  have hg_deriv : HasGradientAt gFun gGrad θStar := grad_logisticFitTerm A y θStar
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ (Fin n))) hR_prop.ne_bot hθStar_top).mpr fun θ hθ_top ↦ ?_
  have hdir : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t +
        ((R θ).toReal - (R θStar).toReal) ≥ 0 := by
    intro t ht0 ht1
    set θt : EuclideanSpace ℝ (Fin n) := (1 - t) • θStar + t • θ
    have hθt : θt = θStar + t • (θ - θStar) := by dsimp [θt]; module
    have hmin_t : genObjective m n A y R θStar ≤ genObjective m n A y R θt :=
      hmin (Set.mem_univ θt)
    have hconv_R := TauCeti.le_coe_of_convex_epigraph hR_conv hθStar_top hθ_top
      (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hchain : ((gFun θStar + (R θStar).toReal : ℝ) : EReal) ≤
        ((gFun θt + ((1 - t) * (R θStar).toReal + t * (R θ).toReal) : ℝ) : EReal) := by
      calc ((gFun θStar + (R θStar).toReal : ℝ) : EReal)
          = genObjective m n A y R θStar := by
            rw [genObjective_def, EReal.coe_add, EReal.coe_toReal hθStar_top hθStar_bot]
        _ ≤ genObjective m n A y R θt := hmin_t
        _ ≤ (gFun θt : EReal) + (((1 - t) * (R θStar).toReal + t * (R θ).toReal : ℝ) : EReal) := by
            rw [genObjective_def]; gcongr
        _ = _ := by rw [← EReal.coe_add]
    rw [EReal.coe_le_coe_iff] at hchain
    have hdiff : 0 ≤ (gFun (θStar + t • (θ - θStar)) - gFun θStar) +
        t * ((R θ).toReal - (R θStar).toReal) := by
      rw [← hθt]; linarith
    simpa [add_div, mul_div_cancel_left₀ _ ht0.ne'] using div_nonneg hdiff ht0.le
  have hline : HasDerivAt (fun t : ℝ ↦ gFun (θStar + t • (θ - θStar)))
      (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar)) 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ θStar + t • (θ - θStar)) (θ - θStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (θ - θStar)).const_add θStar
    have hc := (by simpa only [zero_smul, add_zero] using hg_deriv.hasFDerivAt :
      HasFDerivAt gFun (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) gGrad)
        (θStar + (0 : ℝ) • (θ - θStar))).comp_hasDerivAt 0 haff
    change HasDerivAt (gFun ∘ fun t : ℝ ↦ θStar + t • (θ - θStar))
      (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar)) 0
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hc
  have hlim : Tendsto (fun t : ℝ ↦
      (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t +
        ((R θ).toReal - (R θStar).toReal))
      (𝓝[>] 0)
      (𝓝 (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar) +
        ((R θ).toReal - (R θStar).toReal))) := by
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
    have hsl' : Tendsto (fun t : ℝ ↦ (gFun (θStar + t • (θ - θStar)) - gFun θStar) / t)
        (𝓝[>] 0) (𝓝 (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ gGrad (θ - θStar))) :=
      hsl.congr (fun t ↦ by simp [slope, sub_zero, smul_eq_mul, div_eq_inv_mul])
    exact hsl'.add_const _
  have hge := ge_of_tendsto hlim
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hdir t ht.1 ht.2.le)
  simp only [innerₗ_apply_apply, gGrad, inner_neg_left] at hge ⊢
  rw [real_inner_comm]; linarith

/-- Global primal minimizer recovery from any saddle point of `genLagrangian`. -/
theorem isMinOn_genObjective_of_isGenSaddlePoint {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_bot : ∀ θ, R θ ≠ ⊥)
    {θStar : EuclideanSpace ℝ (Fin n)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsp : IsGenSaddlePoint m n A y R θStar sStar) :
    IsMinOn (genObjective m n A y R) Set.univ θStar := by
  intro θ _
  change genObjective m n A y R θStar ≤ genObjective m n A y R θ
  rcases eq_or_ne (R θ) ⊤ with htop | hθ_top
  · rw [(genObjective_eq_top_iff m n A y R θ).mpr htop]; exact le_top
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcond := (isGenSaddlePoint_iff_optCond hm A y R θStar sStar).mp hsp
  have hL_eq : genLagrangianReal m n A y R θStar sStar =
      logisticFitTerm m n A y θStar + (R θStar).toReal := by
    have hsum_sig :
        ∑ i : Fin m, (sStar i * A.toEuclideanLin θStar i - binaryNegEntropy1D (sStar i)) =
          ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θStar i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hcond.2 i]; linarith [binaryNegEntropy1D_sigmoid_sub (A.toEuclideanLin θStar i)]
    have hs_in : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ sStar (A.toEuclideanLin θStar) -
        psiFunReal m sStar = ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θStar i) := by
      rw [PiLp.inner_apply, psiFunReal_def, ← Finset.sum_sub_distrib, ← hsum_sig]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [genLagrangianReal_def, logisticFitTerm_def, inner_sub_left]
    linarith [show (m : ℝ)⁻¹ * (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ sStar
        (A.toEuclideanLin θStar) - psiFunReal m sStar) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θStar i) by rw [hs_in]]
  have hL_le : genLagrangianReal m n A y R θ sStar ≤
      logisticFitTerm m n A y θ + (R θ).toReal := by
    have hsub : ∑ i : Fin m, (sStar i * A.toEuclideanLin θ i - binaryNegEntropy1D (sStar i)) ≤
        ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (logisticLoss1D x : EReal)) (A.toEuclideanLin θ i) (sStar i)
      rw [fenchelConjugate_logisticLoss1D, ite_eq_left (hsp.2.1 i), innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
      linarith
    have hs_in : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ sStar (A.toEuclideanLin θ) -
        psiFunReal m sStar ≤ ∑ i : Fin m, logisticLoss1D (A.toEuclideanLin θ i) := by
      rw [PiLp.inner_apply, psiFunReal_def, ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans_le hsub
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [genLagrangianReal_def, logisticFitTerm_def, inner_sub_left]
    have hmul := mul_le_mul_of_nonneg_left hs_in (inv_nonneg.mpr hm_pos.le)
    linarith
  have hsp_le : genLagrangianReal m n A y R θStar sStar ≤ genLagrangianReal m n A y R θ sStar := by
    have h := hsp.2.2.2 θ
    rwa [genLagrangian_eq_coe_genLagrangianReal A y hsp.1.1 hsp.1.2 sStar,
      genLagrangian_eq_coe_genLagrangianReal A y (hR_bot θ) hθ_top sStar,
      EReal.coe_le_coe_iff] at h
  rw [genObjective_def, genObjective_def, ← EReal.coe_toReal hsp.1.2 hsp.1.1,
    ← EReal.coe_toReal hθ_top (hR_bot θ), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith

/-- Uniqueness of the dual saddle component across all saddle points of `genLagrangian`. -/
theorem eq_dual_of_isGenSaddlePoint {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin n) → EReal)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : EuclideanSpace ℝ (Fin m)}
    (hsp₁ : IsGenSaddlePoint m n A y R θ₁ s₁)
    (hsp₂ : IsGenSaddlePoint m n A y R θ₂ s₂) :
    s₁ = s₂ := by
  have h1 := hsp₁.2.2.1 s₂ hsp₂.2.1
  have h2 := hsp₁.2.2.2 θ₂
  have h3 := hsp₂.2.2.1 s₁ hsp₁.2.1
  have h4 := hsp₂.2.2.2 θ₁
  have heq : genLagrangian m n A y R θ₁ s₂ = genLagrangian m n A y R θ₁ s₁ :=
    le_antisymm h1 (h2.trans (h3.trans h4))
  have hs₁_sig := (gen_dual_max_iff_sigmoid hm A y R hsp₁.1.1 hsp₁.1.2 hsp₁.2.1).mp hsp₁.2.2.1
  have hs₂_sig := (gen_dual_max_iff_sigmoid hm A y R hsp₁.1.1 hsp₁.1.2 hsp₂.2.1).mp
    fun s hs ↦ (hsp₁.2.2.1 s hs).trans_eq heq.symm
  ext i; rw [hs₁_sig i, hs₂_sig i]

/-! ### 2. General convex proximal update and variational inequality -/

/-- Primal proximal minimization objective for general extended-real penalty $R$:
$\theta \mapsto m R(\theta) + \langle s_{\mathrm{next}} - y, A\theta\rangle +
\frac{1}{2\tau}\|\theta - \theta_{\mathrm{prev}}\|_2^2$. -/
@[expose] noncomputable def genConvexPrimalProxObj (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((m : ℝ) : EReal) * R θ +
    ((@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
      (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 : ℝ) : EReal)

lemma genConvexPrimalProxObj_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    genConvexPrimalProxObj m n A y R τ θPrev sNext θ =
      ((m : ℝ) : EReal) * R θ +
        ((@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
          (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 : ℝ) : EReal) := rfl

/-- Primal proximal update for general penalty $R$:
$\theta^{(k+1)} = \mathrm{prox}_{\tau (m R)}(\theta^{(k)} - \tau A^T(s^{(k+1)} - y))$. -/
@[expose] noncomputable def genConvexPrimalNext (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  TauCeti.proximalMap (fun θ : EuclideanSpace ℝ (Fin n) ↦ ((m : ℝ) : EReal) * R θ)
    (Real.toNNReal τ) (explicitPrimalPreThresh m n A y τ θPrev sNext)

lemma genConvexPrimalNext_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    genConvexPrimalNext m n A y R τ θPrev sNext =
      TauCeti.proximalMap (fun θ : EuclideanSpace ℝ (Fin n) ↦ ((m : ℝ) : EReal) * R θ)
        (Real.toNNReal τ) (explicitPrimalPreThresh m n A y τ θPrev sNext) := rfl

private lemma isProper_coe_mul_ereal {E : Type*} {c : ℝ} (hc : 0 < c) {R : E → EReal}
    (hR : TauCeti.IsProper R) :
    TauCeti.IsProper (fun θ : E ↦ (c : EReal) * R θ) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun θ ↦ ?_, ?_⟩
  · cases h : R θ with
    | bot => exact absurd h (hR.ne_bot θ)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hc]; simp
  · obtain ⟨θ₀, hθ₀⟩ := hR.exists_ne_top
    refine ⟨θ₀, ?_⟩
    rw [← EReal.coe_toReal hθ₀ (hR.ne_bot θ₀), ← EReal.coe_mul]
    exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_coe_mul_ereal {E : Type*} [TopologicalSpace E] {c : ℝ}
    (hc : 0 < c) {R : E → EReal} (hlsc : LowerSemicontinuous R) :
    LowerSemicontinuous (fun θ : E ↦ (c : EReal) * R θ) := by
  intro θ a ha
  cases a with
  | top => exact absurd ha (not_lt_of_ge le_top)
  | bot =>
    have hbot_θ : ⊥ < R θ := by
      rw [bot_lt_iff_ne_bot]
      intro h; dsimp only at ha; rw [h, EReal.coe_mul_bot_of_pos hc] at ha; exact lt_irrefl _ ha
    filter_upwards [(hlsc.isOpen_preimage ⊥).mem_nhds hbot_θ] with z hz
    change ⊥ < R z at hz
    change ⊥ < (c : EReal) * R z
    rw [bot_lt_iff_ne_bot] at hz ⊢
    cases hRz : R z with
    | bot => exact absurd hRz hz
    | coe s => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hc]; simp
  | coe r =>
    have hlt_iff : ∀ x : EReal, ((r / c : ℝ) : EReal) < x ↔ (r : EReal) < (c : EReal) * x := by
      intro x
      have heq : (r : EReal) = (c : EReal) * ((r / c : ℝ) : EReal) := by
        rw [← EReal.coe_mul, mul_div_cancel₀ r hc.ne']
      rw [lt_iff_not_ge, lt_iff_not_ge, not_iff_not]
      conv_rhs => rw [heq]
      exact (EReal.coe_mul_le_coe_mul_iff hc x ((r / c : ℝ) : EReal)).symm
    have hθ : ((r / c : ℝ) : EReal) < R θ := (hlt_iff (R θ)).mpr ha
    filter_upwards [(hlsc.isOpen_preimage ((r / c : ℝ) : EReal)).mem_nhds hθ] with z hz
    exact (hlt_iff (R z)).mp hz

/-- `genConvexPrimalNext` always lies in the effective domain of $R$. -/
lemma genConvexPrimalNext_mem_dom {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {τ : ℝ} (hτ : 0 < τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    let θNext := genConvexPrimalNext m n A y R τ θPrev sNext
    R θNext ≠ ⊥ ∧ R θNext ≠ ⊤ := by
  intro θNext
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hφ := isProper_coe_mul_ereal hm_pos hR_prop
  have hconv := (TauCeti.convex_epigraph_coe_mul_iff hm_pos R).mpr hR_conv
  have hlsc := lowerSemicontinuous_coe_mul_ereal hm_pos hR_lsc
  have hnt := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc (Real.toNNReal_pos.mpr hτ)
    (explicitPrimalPreThresh m n A y τ θPrev sNext)
  exact ⟨hR_prop.ne_bot θNext, EReal.ne_top_of_coe_mul_ne_top hm_pos hnt⟩

private lemma genConvexPrimalProxObj_eq_prox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal) {τ : ℝ} (hτ : 0 < τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
    genConvexPrimalProxObj m n A y R τ θPrev sNext θ =
      ((m : ℝ) : EReal) * R θ + ((‖θHat - θ‖ ^ 2 / (2 * τ) : ℝ) : EReal) +
        ((@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θPrev) -
          (τ / 2) * ‖Aᵀ.toEuclideanLin (sNext - y)‖ ^ 2 : ℝ) : EReal) := by
  intro θHat
  have hadj : ∀ v : EuclideanSpace ℝ (Fin n),
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin v) =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) v :=
    fun v ↦ inner_toEuclideanLin A (sNext - y) v
  have hhat : θHat - θ = (θPrev - θ) - τ • Aᵀ.toEuclideanLin (sNext - y) := by
    dsimp only [θHat]; rw [explicitPrimalPreThresh_def]; abel
  have hsq : ‖θHat - θ‖ ^ 2 =
      ‖θ - θPrev‖ ^ 2 +
        2 * τ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) (θ - θPrev) +
        τ ^ 2 * ‖Aᵀ.toEuclideanLin (sNext - y)‖ ^ 2 := by
    rw [hhat, norm_sub_sq_real, norm_sub_rev θPrev θ, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow,
      real_inner_smul_right, ← neg_sub θ θPrev, inner_neg_left, real_inner_comm]
    ring
  have hreal_id :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
          (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 =
        ‖θHat - θ‖ ^ 2 / (2 * τ) +
          (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θPrev) -
            (τ / 2) * ‖Aᵀ.toEuclideanLin (sNext - y)‖ ^ 2) := by
    rw [hsq, inner_sub_right, ← hadj θ, ← hadj θPrev]
    field_simp [hτ.ne']; ring
  rw [genConvexPrimalProxObj_def, hreal_id, EReal.coe_add, add_assoc]

/-- **Primal proximal optimality characterization** for proper, LSC, convex $R$:
`genConvexPrimalNext` is the unique global minimizer of `genConvexPrimalProxObj`. -/
theorem isMinOn_genConvexPrimalProxObj_iff_eq {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {τ : ℝ} (hτ : 0 < τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (genConvexPrimalProxObj m n A y R τ θPrev sNext) Set.univ θNext ↔
      θNext = genConvexPrimalNext m n A y R τ θPrev sNext := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let φ : EuclideanSpace ℝ (Fin n) → EReal := fun θ ↦ ((m : ℝ) : EReal) * R θ
  have hφ := isProper_coe_mul_ereal hm_pos hR_prop
  have hconv := (TauCeti.convex_epigraph_coe_mul_iff hm_pos R).mpr hR_conv
  have hlsc := lowerSemicontinuous_coe_mul_ereal hm_pos hR_lsc
  let τnn : ℝ≥0 := Real.toNNReal τ
  have hτnn : 0 < τnn := Real.toNNReal_pos.mpr hτ
  have hτ_eq : (τnn : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
  let c : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θPrev) -
    (τ / 2) * ‖Aᵀ.toEuclideanLin (sNext - y)‖ ^ 2
  have hiff_res :
      IsMinOn (genConvexPrimalProxObj m n A y R τ θPrev sNext) Set.univ θNext ↔
        θNext ∈ TauCeti.moreauYosidaResolvent φ τnn θHat := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun θ ↦ ?_
    have h1 := genConvexPrimalProxObj_eq_prox A y R hτ θPrev sNext θNext
    have h2 := genConvexPrimalProxObj_eq_prox A y R hτ θPrev sNext θ
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτnn,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτnn, dist_eq_norm, dist_eq_norm, hτ_eq]
    dsimp only [φ, θHat] at h1 h2 ⊢
    rw [h1, h2]
    change _ + (c : EReal) ≤ _ + (c : EReal) ↔ _
    exact ⟨fun h ↦ by
      have hsub := EReal.sub_le_sub h (le_refl (c : EReal))
      rwa [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hsub,
      fun h ↦ by gcongr⟩
  rw [hiff_res, genConvexPrimalNext_def]
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτnn).symm

private lemma inner_hat_add_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {τ : ℝ} (hτ : 0 < τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θNext θ : EuclideanSpace ℝ (Fin n)) :
    let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
    τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (θHat - θNext) =
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) +
        ((2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2 - (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 +
          (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2) := by
  intro θHat
  have hadj := inner_toEuclideanLin A (sNext - y) (θNext - θ)
  have hhat : θHat - θNext = (θPrev - θNext) - τ • Aᵀ.toEuclideanLin (sNext - y) := by
    dsimp only [θHat]; rw [explicitPrimalPreThresh_def]; abel
  have hinner_hat :
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (τ⁻¹ • (θHat - θNext)) =
        τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (θPrev - θNext) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) := by
    rw [real_inner_smul_right, hhat, inner_sub_right, real_inner_smul_right, hadj]
    have hneg : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) (θNext - θ) =
        -@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (Aᵀ.toEuclideanLin (sNext - y)) := by
      rw [real_inner_comm, ← neg_sub θ θNext, inner_neg_left]
    rw [hneg]; field_simp [hτ.ne']; ring
  have hnorm_id :
      τ⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (θ - θNext) (θPrev - θNext) =
        (2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2 - (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 +
          (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2 := by
    have hsq := norm_sub_sq_real (θ - θNext) (θPrev - θNext)
    have hdiff : (θ - θNext) - (θPrev - θNext) = θ - θPrev := by abel
    rw [hdiff, norm_sub_rev θPrev θNext] at hsq
    field_simp [hτ.ne']; linarith
  rw [real_inner_smul_right] at hinner_hat
  linarith [hinner_hat, hnorm_id]

/-- **Primal step variational inequality** (real form on $\mathrm{dom}\,R$):
for proper, LSC, convex $R$ and any $\theta$ with $R(\theta) \ne \top$,
$m R(\theta_{\mathrm{next}}) + \langle s_{\mathrm{next}} - y, A(\theta_{\mathrm{next}} - \theta)
\rangle + \frac{1}{2\tau}\|\theta - \theta_{\mathrm{next}}\|_2^2 -
\frac{1}{2\tau}\|\theta - \theta_{\mathrm{prev}}\|_2^2 +
\frac{1}{2\tau}\|\theta_{\mathrm{next}} - \theta_{\mathrm{prev}}\|_2^2 \le m R(\theta)$. -/
theorem genConvexPrimalStep_variational_real {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {τ : ℝ} (hτ : 0 < τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ_top : R θ ≠ ⊤) :
    let θNext := genConvexPrimalNext m n A y R τ θPrev sNext
    (m : ℝ) * (R θNext).toReal +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) +
        (2 * τ)⁻¹ * ‖θ - θNext‖ ^ 2 - (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 +
        (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2 ≤
      (m : ℝ) * (R θ).toReal := by
  intro θNext
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let φ : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ ((m : ℝ) : EReal) * R z
  have hφ := isProper_coe_mul_ereal hm_pos hR_prop
  have hconv := (TauCeti.convex_epigraph_coe_mul_iff hm_pos R).mpr hR_conv
  have hlsc := lowerSemicontinuous_coe_mul_ereal hm_pos hR_lsc
  let τnn : ℝ≥0 := Real.toNNReal τ
  have hτnn : 0 < τnn := Real.toNNReal_pos.mpr hτ
  have hτ_eq : (τnn : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτnn θHat
  change (τnn : ℝ)⁻¹ • (θHat - θNext) ∈
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) φ θNext at hmem
  have hφθ_top : φ θ ≠ ⊤ := by
    dsimp only [φ]
    rw [← EReal.coe_toReal hθ_top (hR_prop.ne_bot θ), ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n))) hmem hφθ_top
  simp only [innerₗ_apply_apply, real_inner_smul_right, hτ_eq] at hsub
  have hdom_next := genConvexPrimalNext_mem_dom hm A y hR_prop hR_conv hR_lsc hτ θPrev sNext
  dsimp only at hdom_next
  have hφNext_eq : (φ θNext).toReal = (m : ℝ) * (R θNext).toReal := by
    have hR : R θNext = ((R θNext).toReal : EReal) :=
      (EReal.coe_toReal hdom_next.2 hdom_next.1).symm
    dsimp only [φ]
    conv_lhs => rw [hR, ← EReal.coe_mul, EReal.toReal_coe]
  have hφθ_eq : (φ θ).toReal = (m : ℝ) * (R θ).toReal := by
    have hR : R θ = ((R θ).toReal : EReal) :=
      (EReal.coe_toReal hθ_top (hR_prop.ne_bot θ)).symm
    dsimp only [φ]
    conv_lhs => rw [hR, ← EReal.coe_mul, EReal.toReal_coe]
  have hid := inner_hat_add_norm_sq A y hτ θPrev sNext θNext θ
  dsimp only [θHat] at hsub hid
  rw [hφNext_eq, hφθ_eq] at hsub
  linarith [hsub, hid]

/-! ### 3. Adaptive general convex PDHG sequence and $O(1 / k^2)$ convergence -/

/-- One step of the adaptive general convex nonlinear PDHG algorithm (`2_methodology.tex`,
line 138) replacing soft thresholding with `genConvexPrimalNext`. -/
@[expose] noncomputable def genConvexStep (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ σ τ : ℝ) (st : PDHGState m n) : PDHGState m n :=
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  let sNext := explicitDualNext m n A σ st.sCurr θBar
  let θNext := genConvexPrimalNext m n A y R τ st.θCurr sNext
  ⟨st.θCurr, θNext, sNext⟩

@[simp, grind =]
lemma genConvexStep_θPrev (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ σ τ : ℝ) (st : PDHGState m n) :
    (genConvexStep m n A y R ρ σ τ st).θPrev = st.θCurr := rfl

@[simp, grind =]
lemma genConvexStep_sCurr (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ σ τ : ℝ) (st : PDHGState m n) :
    (genConvexStep m n A y R ρ σ τ st).sCurr =
      explicitDualNext m n A σ st.sCurr (st.θCurr + ρ • (st.θCurr - st.θPrev)) := rfl

@[simp, grind =]
lemma genConvexStep_θCurr (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ σ τ : ℝ) (st : PDHGState m n) :
    (genConvexStep m n A y R ρ σ τ st).θCurr =
      genConvexPrimalNext m n A y R τ st.θCurr
        (genConvexStep m n A y R ρ σ τ st).sCurr := rfl

/-- Adaptive nonlinear PDHG sequence for a general extended-real penalty $R$ (`2_methodology.tex`,
line 138) using `lassoStepParams`. -/
@[expose] noncomputable def genConvexSeq (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ0 σ0 τ0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    ℕ → PDHGState m n
  | 0 => ⟨θ0, θ0, s0⟩
  | k + 1 =>
    let (ρk, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
    genConvexStep m n A y R ρk σk τk (genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0 k)

@[simp, grind =]
lemma genConvexSeq_zero (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ0 σ0 τ0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0 0 = ⟨θ0, θ0, s0⟩ := rfl

@[simp, grind =]
lemma genConvexSeq_succ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ0 σ0 τ0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0 (k + 1) =
      let (ρk, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
      genConvexStep m n A y R ρk σk τk (genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0 k) := rfl

lemma genConvexSeq_sCurr_mem_Ioo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (R : EuclideanSpace ℝ (Fin n) → EReal)
    (ρ0 σ0 τ0 : ℝ) (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∀ i : Fin m, (genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0 k).sCurr i ∈ Set.Ioo (0 : ℝ) 1 := by
  cases k with
  | zero => exact hs0
  | succ k' => exact explicitDualNext_mem_Ioo m n A _ _ _

lemma genConvexSeq_succ_θCurr_mem_dom {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {R : EuclideanSpace ℝ (Fin n) → EReal} (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ0 σ0 τ0 : ℝ}
    (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    let θNext := (genConvexSeq m n A y R ρ0 σ0 τ0 θ0 s0 (k + 1)).θCurr
    R θNext ≠ ⊥ ∧ R θNext ≠ ⊤ := by
  have hpos := (lassoStepParams_pos hρ0 hσ0 hτ0 k).2.2
  exact genConvexPrimalNext_mem_dom hm A y hR_prop hR_conv hR_lsc hpos _ _

/-- One-step saddle-gap inequality for `genConvexStep`. -/
theorem oneStep_genConvex_saddle_gap_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {R : EuclideanSpace ℝ (Fin n) → EReal}
    (hR_prop : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | R p.1 ≤ p.2})
    (hR_lsc : LowerSemicontinuous R) {ρ σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ_top : R θ ≠ ⊤)
    {s : EuclideanSpace ℝ (Fin m)} (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    let stNext := genConvexStep m n A y R ρ σ τ st
    (m : ℝ) * (genLagrangianReal m n A y R stNext.θCurr s -
        genLagrangianReal m n A y R θ stNext.sCurr) +
        (2 * τ)⁻¹ * ‖θ - stNext.θCurr‖ ^ 2 +
        ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr ≤
      (2 * τ)⁻¹ * ‖θ - st.θCurr‖ ^ 2 +
        σ⁻¹ * klBregmanDivReal m s st.sCurr -
        (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
        σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
  intro stNext
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  have hsNext_eq : stNext.sCurr = explicitDualNext m n A σ st.sCurr θBar :=
    genConvexStep_sCurr m n A y R ρ σ τ st
  have hθNext_eq : stNext.θCurr = genConvexPrimalNext m n A y R τ st.θCurr stNext.sCurr :=
    genConvexStep_θCurr m n A y R ρ σ τ st
  have hdual := dualStep_variational_eq A hσ hsCurr θBar hs
  rw [← hsNext_eq] at hdual
  have hinv : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ.ne'
  have hdual' : psiFunReal m stNext.sCurr - psiFunReal m s +
      ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
      σ⁻¹ * klBregmanDivReal m s st.sCurr + σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr =
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
    calc psiFunReal m stNext.sCurr - psiFunReal m s +
          ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
          σ⁻¹ * klBregmanDivReal m s st.sCurr + σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr
        = σ⁻¹ * (σ * (psiFunReal m stNext.sCurr - psiFunReal m s) +
            (1 + σ) * klBregmanDivReal m s stNext.sCurr -
            klBregmanDivReal m s st.sCurr + klBregmanDivReal m stNext.sCurr st.sCurr) := by
          field_simp [hσ.ne']
      _ = σ⁻¹ * (σ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
            (stNext.sCurr - s) (A.toEuclideanLin θBar)) := by rw [hdual]
      _ = @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
          rw [← mul_assoc, hinv, one_mul]
  have hprimal := genConvexPrimalStep_variational_real hm A y hR_prop hR_conv hR_lsc hτ
    st.θCurr stNext.sCurr hθ_top
  rw [← hθNext_eq] at hprimal
  dsimp only at hprimal
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hgap_alg :
      (m : ℝ) * (genLagrangianReal m n A y R stNext.θCurr s -
          genLagrangianReal m n A y R θ stNext.sCurr) =
        (psiFunReal m stNext.sCurr - psiFunReal m s) +
          ((m : ℝ) * (R stNext.θCurr).toReal - (m : ℝ) * (R θ).toReal) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) := by
    rw [genLagrangianReal_def, genLagrangianReal_def]
    have h_in1 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin stNext.θCurr) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) := by
      simp only [inner_sub_left, map_sub, inner_sub_right]; ring
    calc (m : ℝ) * ((-(m : ℝ)⁻¹ * psiFunReal m s - (m : ℝ)⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) +
              (R stNext.θCurr).toReal) - (-(m : ℝ)⁻¹ * psiFunReal m stNext.sCurr - (m : ℝ)⁻¹ *
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ) +
              (R θ).toReal))
        = ((m : ℝ) * (m : ℝ)⁻¹) * ((psiFunReal m stNext.sCurr - psiFunReal m s) -
            (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
              @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ))) +
            ((m : ℝ) * (R stNext.θCurr).toReal - (m : ℝ) * (R θ).toReal) := by ring
      _ = _ := by rw [hm_inv, one_mul, h_in1]; ring
  have h_in_diff :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) =
        -@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
    have hvec : θBar - stNext.θCurr =
        -(stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev)) := by dsimp only [θBar]; abel
    rw [← inner_sub_right, ← map_sub, hvec, map_neg, inner_neg_right]
  linarith [hdual', hprimal, hgap_alg, h_in_diff]


/-- **Consistency with Lasso**: when $R(\theta) = \lambda \|\theta\|_1$, `genConvexSeq` coincides
pointwise with `lassoSeq`. -/
theorem genConvexSeq_eq_lassoSeq {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam ρ0 σ0 τ0 : ℝ}
    (hlam : 0 ≤ lam) (hρ0 : 0 < ρ0) (hσ0 : 0 < σ0) (hτ0 : 0 < τ0)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    genConvexSeq m n A y (fun θ ↦ ((lam * l1Norm θ : ℝ) : EReal)) ρ0 σ0 τ0 θ0 s0 k =
      lassoSeq m n A y ((m : ℝ) * lam) ρ0 σ0 τ0 θ0 s0 k := by
  have heq_w : (fun θ : EuclideanSpace ℝ (Fin n) ↦
      ((m : ℝ) : EReal) * ((lam * l1Norm θ : ℝ) : EReal)) =
      fun θ ↦ (Optimization.weightedL1 ((m : ℝ) * lam) θ : EReal) := by
    ext θ
    rw [← EReal.coe_mul, Optimization.weightedL1_def, ← l1Norm_def, mul_assoc]
  have hprimal_eq : ∀ τ : ℝ, 0 < τ → ∀ θPrev sNext,
      genConvexPrimalNext m n A y (fun θ ↦ ((lam * l1Norm θ : ℝ) : EReal)) τ θPrev sNext =
        explicitPrimalNext m n A y ((m : ℝ) * lam) 0 τ θPrev sNext := by
    intro τ hτ θPrev sNext
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [genConvexPrimalNext_def, heq_w,
      Optimization.proximalMap_weightedL1 (mul_nonneg hm_pos.le hlam)
        (Real.toNNReal_pos.mpr hτ)]
    ext j
    rw [explicitPrimalNext_def, EuclideanSpace.softThreshold_apply,
      EuclideanSpace.softThreshold_apply, Real.coe_toNNReal _ hτ.le]
    simp only [zero_mul, add_zero, inv_one, one_smul, div_one, mul_comm τ ((m : ℝ) * lam)]
  induction k with
  | zero => rfl
  | succ k ih =>
    have hτk := (lassoStepParams_pos hρ0 hσ0 hτ0 k).2.2
    rw [genConvexSeq_succ, lassoSeq_succ, ih]
    refine PDHGState.ext (by simp) ?_ (by simp)
    rw [genConvexStep_θCurr, genConvexStep_sCurr, pdhgStep_θCurr, pdhgStep_sCurr]
    exact hprimal_eq _ hτk _ _

end GeneralConvexPenalty

end Papers.arxiv_2111_15426
