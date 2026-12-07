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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2110_14759.StronglyConvexRates
public import Papers.arxiv_2110_14759.Tightness

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Regularized Frank-Wolfe Instantiations: `ℓ₂`FW, `e`FW, Mean Field, and CCCP

Formalization of Sections 3.3, 3.4, 4.1, Appendix A.3, and Appendices D.1–D.2 of Lê-Huu and Alahari
(`arXiv:2110.14759v2`). All results hold under standard Lean axioms.

## Main declarations

- **CRF assumptions, regularizers, and convergence corollaries**:
  `isSemiConcaveAssumption_continuousEnergy`, `isStrongConvexRegAssumption_domainErealRegularizer`,
  `l2RegPotential`, `entropyRegPotential`, `strongConvexOn_Icc_mul_log`,
  `strongConvexOn_crfSimplex_sum_mul_log`, `isGFWAssumptions_crf_l2`,
  `isGFWAssumptions_crf_entropy`, `crf_min_condGradNorm_le_const_strongConvex`,
  `crf_adaptive_converges`, `dampedMeanField_tendsto_condGradNorm_zero`.
- **Euclidean Frank-Wolfe (`ℓ₂`FW) and sorting-based simplex projection**:
  `projCrfSimplex`, `isGFWSubproblemSol_l2_iff_eq_projCrfSimplex`,
  `existsUnique_isGFWSubproblemSol_l2`, `sortDescCutoff`, `sortDescOptimalCutoffIndex`,
  `projSimplex_eq_of_sorted_threshold`.
- **Entropic Frank-Wolfe (`e`FW) and negative-entropy simplex conjugate**:
  `crfSoftmax`, `lem_entropy_conjugate`, `isGFWSubproblemSol_entropy_iff_eq_crfSoftmax`,
  `existsUnique_isGFWSubproblemSol_entropy`.
- **Mean field, CCCP, and Gaussian dense CRFs**: `eq_meanField_parallel`,
  `cccp_iff_gfw_unit_step`, `cccp_smooth_eq_gfw_unit_step`, `gaussianPotentialMatrix`,
  `gaussianPotentialMatrix_eq_kronecker`, `convergentMF1_assumptions`, `convergentMF2_assumptions`.

## Source correspondence

- `arXiv:2110.14759v2`, Section 3.3 (`sec:instantiations`, `eq:update-l2-FW`,
  `eq:update-entropy-FW`): Euclidean Frank-Wolfe (`ℓ₂`FW) and Entropic Frank-Wolfe (`e`FW) updates.
- `arXiv:2110.14759v2`, Section 3.4 (`sec:special-cases`, `eq:mean-field-parallel`): parallel mean
  field as `e`FW with `λ = 1`, `α_k = 1`, and equivalence of unit-step generalized Frank-Wolfe with
  the concave-convex procedure (CCCP).
- `arXiv:2110.14759v2`, Section 4.1 (`sec:convergence-analysis`): `‖P‖₂`-semi-concavity of the
  continuous CRF energy, `1`-strong convexity of negative entropy on the product simplex, `O(1/k)`
  convergence of `ℓ₂`FW / `e`FW, and convergence of damped mean field.
- `arXiv:2110.14759v2`, Appendix A.3: Kronecker-product decomposition of Gaussian dense CRF
  potentials and Convergent Mean Field splittings 1 & 2.
- `arXiv:2110.14759v2`, Appendix D.1 (`sec:lfw-details`, Lemma 5) and Appendix D.2
  (`sec:efw-details`, Lemma 6 `lem:entropy-conjugate`): sorting-threshold simplex projection and
  softmax subproblem optimality.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Kronecker RealInnerProductSpace

namespace Papers.arxiv_2110_14759

/-! ### 1. CRF Assumptions 1 & 2, `ℓ₂` and entropic regularizers, and convergence corollaries -/

section CRFAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General bridge from a `σg`-strongly convex continuous-on function `h : E → ℝ` over a nonempty
compact convex set `C ⊆ domf` to `IsStrongConvexRegAssumption` for `TauCeti.domainErealRegularizer`.
-/
theorem isStrongConvexRegAssumption_domainErealRegularizer {domf C : Set E} {σg : ℝ}
    {h : E → ℝ} (hσ : 0 ≤ σg) (hne : C.Nonempty) (hcomp : IsCompact C) (hconv : Convex ℝ C)
    (hsub : C ⊆ domf) (hcont : ContinuousOn h C) (hsc : StrongConvexOn C σg h) :
    IsStrongConvexRegAssumption domf σg (TauCeti.domainErealRegularizer h C) := by
  have hne_top : {x : E | TauCeti.domainErealRegularizer h C x ≠ ⊤} = C :=
    TauCeti.setOf_domainErealRegularizer_ne_top h C
  have hsc_e : VariationalAnalysis.IsStronglyConvexWith σg
      (TauCeti.domainErealRegularizer h C) := by
    rw [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn
      (TauCeti.domainErealRegularizer_ne_bot h C), hne_top]
    refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [TauCeti.domainErealRegularizer_of_mem hx,
      TauCeti.domainErealRegularizer_of_mem hy,
      TauCeti.domainErealRegularizer_of_mem (hconv hx hy ha hb hab),
      EReal.toReal_coe] using hsc.2 hx hy ha hb hab
  refine ⟨hσ, hne.elim fun x hx ↦ ⟨x, by simp [hx]⟩,
    TauCeti.domainErealRegularizer_ne_bot h C,
    TauCeti.lowerSemicontinuous_domainErealRegularizer hcomp.isClosed hcont.lowerSemicontinuousOn,
    hsc_e, hne_top.symm ▸ hcomp, hne_top.symm ▸ hsub⟩

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Semi-concavity assumption `IsSemiConcaveAssumption` holds for `continuousEnergy P u` on
`Set.univ` with constant `Lf = ‖Matrix.toEuclideanCLM P‖` whenever `P` is symmetric. -/
theorem isSemiConcaveAssumption_continuousEnergy {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) :
    IsSemiConcaveAssumption (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ (continuousEnergy P u) (energyGrad P u) :=
  ⟨norm_nonneg _, isOpen_univ, convex_univ,
    fun x _ ↦ hasFDerivAt_continuousEnergy P u x hP,
    concaveOn_half_mul_norm_sq_sub_continuousEnergy P u hP⟩

/-- Quadratic `ℓ₂` regularizer `r(x) = (λ / 2) * ‖x‖ ^ 2`. -/
@[expose]
def l2RegPotential (lam : ℝ) (x : EuclideanSpace ℝ (V × S)) : ℝ :=
  (lam / 2) * ‖x‖ ^ 2

omit [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `l2RegPotential`. -/
theorem l2RegPotential_def (lam : ℝ) (x : EuclideanSpace ℝ (V × S)) :
    l2RegPotential lam x = (lam / 2) * ‖x‖ ^ 2 := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- Evaluation formula for `l2RegPotential`. -/
@[simp, grind =]
theorem l2RegPotential_apply (lam : ℝ) (x : EuclideanSpace ℝ (V × S)) :
    l2RegPotential lam x = (lam / 2) * ‖x‖ ^ 2 := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- `l2RegPotential lam` is `lam`-strongly convex on `crfSimplex V S`. -/
theorem strongConvexOn_l2RegPotential (lam : ℝ) :
    StrongConvexOn (crfSimplex V S) lam (l2RegPotential (V := V) (S := S) lam) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ (V × S) ↦ l2RegPotential lam x - lam / 2 * ‖x‖ ^ 2) =
      fun _ ↦ (0 : ℝ) := by
    ext x
    simp
  rw [heq]
  exact convexOn_const (0 : ℝ) convex_crfSimplex

omit [DecidableEq V] [DecidableEq S] in
/-- Strong-convexity regularizer assumption `IsStrongConvexRegAssumption` for `l2RegPotential lam`
on `crfSimplex V S` (`0 ≤ lam`). -/
theorem isStrongConvexRegAssumption_l2RegPotential [Nonempty (V → S)]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsStrongConvexRegAssumption (Set.univ : Set (EuclideanSpace ℝ (V × S))) lam
      (TauCeti.domainErealRegularizer (l2RegPotential (V := V) (S := S) lam) (crfSimplex V S)) :=
  isStrongConvexRegAssumption_domainErealRegularizer hlam crfSimplex_nonempty isCompact_crfSimplex
    convex_crfSimplex (Set.subset_univ _)
    (show Continuous (fun x ↦ l2RegPotential (V := V) (S := S) lam x) by
      simp_rw [l2RegPotential_def]; fun_prop).continuousOn
    (strongConvexOn_l2RegPotential lam)

/-- Composite generalized Frank-Wolfe assumptions `IsGFWAssumptions` for Euclidean Frank-Wolfe on a
symmetric CRF energy (`0 ≤ lam`). -/
theorem isGFWAssumptions_crf_l2 [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam (continuousEnergy P u) (energyGrad P u)
      (TauCeti.domainErealRegularizer (l2RegPotential (V := V) (S := S) lam) (crfSimplex V S)) :=
  ⟨isSemiConcaveAssumption_continuousEnergy hP u,
    isStrongConvexRegAssumption_l2RegPotential hlam⟩

/-- Negative-entropy regularizer `r(x) = λ * ∑ p, x p * log (x p) = -λ H(x)`. -/
@[expose]
def entropyRegPotential (lam : ℝ) (x : EuclideanSpace ℝ (V × S)) : ℝ :=
  lam * ∑ p : V × S, x p * Real.log (x p)

omit [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `entropyRegPotential`. -/
theorem entropyRegPotential_def (lam : ℝ) (x : EuclideanSpace ℝ (V × S)) :
    entropyRegPotential lam x = lam * ∑ p : V × S, x p * Real.log (x p) := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- Evaluation formula for `entropyRegPotential`. -/
@[simp, grind =]
theorem entropyRegPotential_apply (lam : ℝ) (x : EuclideanSpace ℝ (V × S)) :
    entropyRegPotential lam x = lam * ∑ p : V × S, x p * Real.log (x p) := rfl

omit [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S] in
/-- Scalar negative entropy `z ↦ z * log z` is `1`-strongly convex on `[0, 1]`. -/
theorem strongConvexOn_Icc_mul_log :
    StrongConvexOn (Set.Icc (0 : ℝ) 1) 1 (fun z : ℝ ↦ z * Real.log z) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun z : ℝ ↦ z * Real.log z - (1 : ℝ) / 2 * ‖z‖ ^ 2) =
      fun z : ℝ ↦ z * Real.log z - 1 / 2 * z ^ 2 := by
    ext z
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  let g : ℝ → ℝ := fun z ↦ z * Real.log z - 1 / 2 * z ^ 2
  have hg_deriv : ∀ z : ℝ, z ≠ 0 → HasDerivAt g (Real.log z + 1 - z) z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℝ ↦ w * Real.log w) (Real.log z + 1) z :=
      Real.hasDerivAt_mul_log hz
    have h2 := (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h2
    rw [show (1 / 2 : ℝ) * (2 * z) = z by ring] at h2
    exact h1.sub h2
  have hg_deriv_eq : Set.EqOn (deriv g) (fun z ↦ Real.log z + 1 - z) (Set.Ioo (0 : ℝ) 1) :=
    fun z hz ↦ (hg_deriv z hz.1.ne').deriv
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_
  · exact (Real.continuous_mul_log.sub (continuous_const.mul (continuous_pow 2))).continuousOn
  · rw [interior_Icc]
    exact fun z hz ↦ (hg_deriv z hz.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    refine DifferentiableOn.congr (fun z hz ↦ ?_) hg_deriv_eq
    exact (((Real.hasDerivAt_log hz.1.ne').add_const 1).sub
      (hasDerivAt_id z)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    have h_raw : HasDerivAt (fun z : ℝ ↦ Real.log z + 1 - z) (x⁻¹ - 1) x :=
      ((Real.hasDerivAt_log hx.1.ne').add_const 1).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (deriv g) (x⁻¹ - 1) x :=
      h_raw.congr_of_eventuallyEq (hg_deriv_eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
    change 0 ≤ deriv (deriv g) x
    rw [h2.deriv]
    exact sub_nonneg.2 ((one_le_inv₀ hx.1).2 hx.2.le)

omit [DecidableEq V] [DecidableEq S] in
/-- On `crfSimplex V S`, `x ↦ ∑ p, x p * log (x p)` is `1`-strongly convex. -/
theorem strongConvexOn_crfSimplex_sum_mul_log :
    StrongConvexOn (crfSimplex V S) 1 (fun x : EuclideanSpace ℝ (V × S) ↦
      ∑ p : V × S, x p * Real.log (x p)) := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun x : EuclideanSpace ℝ (V × S) ↦
        (∑ p : V × S, x p * Real.log (x p)) - 1 / 2 * ‖x‖ ^ 2) =
      fun x ↦ ∑ p : V × S, (x p * Real.log (x p) - 1 / 2 * ‖x p‖ ^ 2) := by
    ext x
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsub]
  have hcoord : ∀ p : V × S, ConvexOn ℝ (crfSimplex V S)
      (fun x : EuclideanSpace ℝ (V × S) ↦ x p * Real.log (x p) - 1 / 2 * ‖x p‖ ^ 2) := by
    intro p
    have h1d : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z : ℝ ↦ z * Real.log z - 1 / 2 * ‖z‖ ^ 2) :=
      (strongConvexOn_iff_convex.1 strongConvexOn_Icc_mul_log)
    refine ⟨convex_crfSimplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx_mem : x p ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨(hx p.1).1 p.2, ?_⟩
      calc x p = nodeSlice x p.1 p.2 := rfl
        _ ≤ ∑ t : S, nodeSlice x p.1 t :=
            Finset.single_le_sum (fun t _ ↦ (hx p.1).1 t) (Finset.mem_univ p.2)
        _ = 1 := (hx p.1).2
    have hy_mem : y p ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨(hy p.1).1 p.2, ?_⟩
      calc y p = nodeSlice y p.1 p.2 := rfl
        _ ≤ ∑ t : S, nodeSlice y p.1 t :=
            Finset.single_le_sum (fun t _ ↦ (hy p.1).1 t) (Finset.mem_univ p.2)
        _ = 1 := (hy p.1).2
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      h1d.2 hx_mem hy_mem ha hb hab
  refine ⟨convex_crfSimplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ (hcoord p).2 hx hy ha hb hab

omit [DecidableEq V] [DecidableEq S] in
/-- For `0 ≤ lam`, `entropyRegPotential lam` is `lam`-strongly convex on `crfSimplex V S`. -/
theorem strongConvexOn_entropyRegPotential {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn (crfSimplex V S) lam (entropyRegPotential (V := V) (S := S) lam) := by
  have h := strongConvexOn_crfSimplex_sum_mul_log (V := V) (S := S)
  rw [strongConvexOn_iff_convex] at h ⊢
  have heq : (fun x : EuclideanSpace ℝ (V × S) ↦ entropyRegPotential lam x - lam / 2 * ‖x‖ ^ 2) =
      fun x ↦ lam * ((∑ p : V × S, x p * Real.log (x p)) - 1 / 2 * ‖x‖ ^ 2) := by
    ext x
    rw [entropyRegPotential_apply]
    ring
  rw [heq]
  exact h.smul hlam

omit [DecidableEq V] [DecidableEq S] in
/-- Strong-convexity regularizer assumption `IsStrongConvexRegAssumption` for
`entropyRegPotential lam` on `crfSimplex V S` (`0 ≤ lam`). -/
theorem isStrongConvexRegAssumption_entropyRegPotential [Nonempty (V → S)]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    IsStrongConvexRegAssumption (Set.univ : Set (EuclideanSpace ℝ (V × S))) lam
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) lam)
        (crfSimplex V S)) := by
  have hcont : Continuous (fun x ↦ entropyRegPotential (V := V) (S := S) lam x) := by
    simp_rw [entropyRegPotential_def]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦ ?_)
    exact Real.continuous_mul_log.comp (PiLp.continuous_apply 2 (fun _ : V × S ↦ ℝ) p)
  exact isStrongConvexRegAssumption_domainErealRegularizer hlam crfSimplex_nonempty
    isCompact_crfSimplex convex_crfSimplex (Set.subset_univ _) hcont.continuousOn
    (strongConvexOn_entropyRegPotential hlam)

/-- Composite generalized Frank-Wolfe assumptions `IsGFWAssumptions` for Entropic Frank-Wolfe on a
symmetric CRF energy (`0 ≤ lam`). -/
theorem isGFWAssumptions_crf_entropy [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam (continuousEnergy P u) (energyGrad P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) lam)
        (crfSimplex V S)) :=
  ⟨isSemiConcaveAssumption_continuousEnergy hP u,
    isStrongConvexRegAssumption_entropyRegPotential hlam⟩

/-- On `crfSimplex V S`, `TauCeti.compositeObj` with `domainErealRegularizer r (crfSimplex V S)`
equals `continuousEnergy P u x + r x`. -/
theorem compositeObj_domainErealRegularizer_eq (P : Matrix (V × S) (V × S) ℝ)
    (u : EuclideanSpace ℝ (V × S)) (r : EuclideanSpace ℝ (V × S) → ℝ)
    {x : EuclideanSpace ℝ (V × S)} (hx : x ∈ crfSimplex V S) :
    TauCeti.compositeObj (continuousEnergy P u)
        (TauCeti.domainErealRegularizer r (crfSimplex V S)) x =
      continuousEnergy P u x + r x := by
  simp [TauCeti.compositeObj_def, hx]

/-- `O(1/k)` convergence rate and conditional-gradient norm convergence for any `λ`-strongly convex
regularized CRF solver (`0 < λ`) under constant stepsize `0 < α < min 1 (2 * λ / (‖P‖₂ + λ))`. -/
theorem crf_min_condGradNorm_le_const_strongConvex [Nonempty (V → S)]
    {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S))
    {lam : ℝ} (hlam : 0 < lam) {r : EuclideanSpace ℝ (V × S) → ℝ}
    (hcont : ContinuousOn r (crfSimplex V S)) (hsc : StrongConvexOn (crfSimplex V S) lam r)
    {x p : ℕ → EuclideanSpace ℝ (V × S)} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hα_lt : α < 2 * gfwOmega ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam)
    (htraj : IsGFWTrajectory (energyGrad P u)
      (TauCeti.domainErealRegularizer r (crfSimplex V S)) x p (fun _ ↦ α))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj (continuousEnergy P u)
      (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm (energyGrad P u)
          (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x i) (p i)) ≤
      (TauCeti.compositeObj (continuousEnergy P u)
          (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x 0) - Fstar) /
        (gfwRho ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam α * ((k : ℝ) + 1)) ∧
      Tendsto (fun i ↦ condGradNorm (energyGrad P u)
          (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x i) (p i)) atTop (𝓝 0) := by
  have hf := isSemiConcaveAssumption_continuousEnergy hP u
  have hg := isStrongConvexRegAssumption_domainErealRegularizer hlam.le crfSimplex_nonempty
    isCompact_crfSimplex convex_crfSimplex (Set.subset_univ _) hcont hsc
  exact ⟨min_condGradNorm_le_const_strongConvex_lt hf hg hlam hα_pos hα_le hα_lt htraj hFstar k,
    tendsto_condGradNorm_zero_of_const_strongConvex_lt hf hg hlam hα_pos hα_le hα_lt htraj hFstar⟩

/-- Adaptive-stepsize `O(1/k)` convergence and conditional-gradient norm convergence for any
`λ`-strongly convex regularized CRF solver (`0 < λ`). -/
theorem crf_adaptive_converges [Nonempty (V → S)]
    {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S))
    {lam : ℝ} (hlam : 0 < lam) {r : EuclideanSpace ℝ (V × S) → ℝ}
    (hcont : ContinuousOn r (crfSimplex V S)) (hsc : StrongConvexOn (crfSimplex V S) lam r)
    {x p : ℕ → EuclideanSpace ℝ (V × S)} {α : ℕ → ℝ}
    (htraj : IsGFWTrajectory (energyGrad P u)
      (TauCeti.domainErealRegularizer r (crfSimplex V S)) x p α)
    (hadapt : ∀ k, α k = adaptiveStepSize ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam
      (energyGrad P u) (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x k) (p k))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj (continuousEnergy P u)
      (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x k)) (k : ℕ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩
        (fun i ↦ condGradNorm (energyGrad P u)
          (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x i) (p i)) ≤
      (TauCeti.compositeObj (continuousEnergy P u)
          (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x 0) - Fstar) /
        (gfwOmega ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam * ((k : ℝ) + 1)) ∧
      Tendsto (fun i ↦ condGradNorm (energyGrad P u)
          (TauCeti.domainErealRegularizer r (crfSimplex V S)) (x i) (p i)) atTop (𝓝 0) := by
  have hf := isSemiConcaveAssumption_continuousEnergy hP u
  have hg := isStrongConvexRegAssumption_domainErealRegularizer hlam.le crfSimplex_nonempty
    isCompact_crfSimplex convex_crfSimplex (Set.subset_univ _) hcont hsc
  exact ⟨min_condGradNorm_le_adaptive_strongConvex hf hg hlam htraj hadapt hFstar k,
    tendsto_condGradNorm_zero_of_adaptive_strongConvex hf hg hlam htraj hadapt hFstar⟩

/-- Damped mean field convergence: Entropic Frank-Wolfe with `λ = 1` and constant damping
`0 < α < 2 / (‖P‖₂ + 1)` drives `condGradNorm` to `0` even when `continuousEnergy P u` is
nonconvex. -/
theorem dampedMeanField_tendsto_condGradNorm_zero [Nonempty (V → S)]
    {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S))
    {x p : ℕ → EuclideanSpace ℝ (V × S)} {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hα_lt : α < 2 * gfwOmega ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ 1)
    (htraj : IsGFWTrajectory (energyGrad P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1) (crfSimplex V S))
      x p (fun _ ↦ α))
    {Fstar : ℝ} (hFstar : ∀ k, Fstar ≤ TauCeti.compositeObj (continuousEnergy P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1) (crfSimplex V S))
      (x k)) :
    Tendsto (fun k ↦ condGradNorm (energyGrad P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1) (crfSimplex V S))
      (x k) (p k)) atTop (𝓝 0) :=
  tendsto_condGradNorm_zero_of_const_strongConvex_lt
    (isSemiConcaveAssumption_continuousEnergy hP u)
    (isStrongConvexRegAssumption_entropyRegPotential zero_le_one)
    zero_lt_one hα_pos hα_le hα_lt htraj hFstar

end CRFAssumptions

/-! ### 2. Euclidean Frank-Wolfe (`eq:update-l2-FW`) and Appendix D.1 Simplex Projection (Lemma 5)
-/

section EuclideanFW

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Product-simplex Euclidean metric projection `Π_X(x)` projecting each node slice `nodeSlice x i`
onto `Optimization.stdSimplex S`. -/
@[expose]
def projCrfSimplex (x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (fun p ↦ Optimization.projSimplex (nodeSlice x p.1) p.2)

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `projCrfSimplex`. -/
theorem projCrfSimplex_def (x : EuclideanSpace ℝ (V × S)) :
    projCrfSimplex x = WithLp.toLp 2 (fun p ↦ Optimization.projSimplex (nodeSlice x p.1) p.2) :=
  rfl

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Slicewise formula for `projCrfSimplex`. -/
@[simp, grind =]
theorem nodeSlice_projCrfSimplex (x : EuclideanSpace ℝ (V × S)) (i : V) :
    nodeSlice (projCrfSimplex x) i = Optimization.projSimplex (nodeSlice x i) := by
  ext s
  rfl

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- `projCrfSimplex x` lies in `crfSimplex V S`. -/
theorem projCrfSimplex_mem [Nonempty S] (x : EuclideanSpace ℝ (V × S)) :
    projCrfSimplex x ∈ crfSimplex V S := fun i ↦ by
  rw [nodeSlice_projCrfSimplex]
  exact Optimization.projSimplex_mem _

omit [DecidableEq V] [DecidableEq S] in
/-- Variational inequality characterization of `projCrfSimplex x` on `crfSimplex V S`. -/
theorem eq_projCrfSimplex_iff [Nonempty S] {x p : EuclideanSpace ℝ (V × S)} :
    p = projCrfSimplex x ↔ p ∈ crfSimplex V S ∧ ∀ y ∈ crfSimplex V S, ⟪x - p, y - p⟫ ≤ 0 := by
  constructor
  · rintro rfl
    refine ⟨projCrfSimplex_mem x, fun y hy ↦ ?_⟩
    rw [inner_eq_sum_nodeSlice]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [nodeSlice_sub, nodeSlice_sub, nodeSlice_projCrfSimplex]
    exact Optimization.inner_sub_projSimplex_nonpos (nodeSlice x i) (hy i)
  · rintro ⟨hp, hvi⟩
    classical
    ext ⟨i, s⟩
    suffices hslice : nodeSlice p i = Optimization.projSimplex (nodeSlice x i) by
      rw [← nodeSlice_apply p i s, hslice, ← nodeSlice_projCrfSimplex, nodeSlice_apply]
    refine Optimization.eq_projSimplex_iff.2 ⟨hp i, fun z hz ↦ ?_⟩
    let y : EuclideanSpace ℝ (V × S) :=
      WithLp.toLp 2 (fun q ↦ if q.1 = i then z q.2 else p q)
    have hy_self : nodeSlice y i = z := by ext t; simp [y]
    have hy_ne : ∀ j ≠ i, nodeSlice y j = nodeSlice p j := fun j hj ↦ by ext t; simp [y, hj]
    have hy_mem : y ∈ crfSimplex V S := fun j ↦ by
      by_cases hj : j = i
      · subst hj; rwa [hy_self]
      · rw [hy_ne j hj]; exact hp j
    have hle := hvi y hy_mem
    rw [inner_eq_sum_nodeSlice,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hle
    have hrest : ∑ j ∈ Finset.univ.erase i, ⟪nodeSlice (x - p) j, nodeSlice (y - p) j⟫ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp_rw [nodeSlice_sub]
      rw [hy_ne j (Finset.ne_of_mem_erase hj), sub_self, inner_zero_right]
    rw [hrest, add_zero, nodeSlice_sub, nodeSlice_sub, hy_self] at hle
    exact hle

private lemma norm_sub_sq_le_of_inner_sub_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p v q : E} (hvi : ⟪v - p, q - p⟫ ≤ 0) :
    ‖p - v‖ ^ 2 ≤ ‖q - v‖ ^ 2 := by
  have hdiff : q - v = (q - p) - (v - p) := by abel
  have hsq : ‖q - v‖ ^ 2 =
      ‖q - p‖ ^ 2 - 2 * ⟪v - p, q - p⟫ + ‖p - v‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, norm_sub_rev v p, real_inner_comm]
  linarith [sq_nonneg ‖q - p‖]

/-- Closed-form Euclidean Frank-Wolfe update: for `0 < lam`,
`p = projCrfSimplex (-lam⁻¹ • energyGrad P u x)` is the unique minimizer of
`p ↦ ⟪P x + u, p⟫ + (lam / 2) * ‖p‖ ^ 2` over `crfSimplex V S` (and hence the unique solution
to `IsGFWSubproblemSol`). -/
theorem isGFWSubproblemSol_l2_iff_eq_projCrfSimplex [Nonempty S]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 < lam)
    (x p : EuclideanSpace ℝ (V × S)) :
    IsGFWSubproblemSol (energyGrad P u)
        (TauCeti.domainErealRegularizer (l2RegPotential lam) (crfSimplex V S)) x p ↔
      p = projCrfSimplex (-(lam⁻¹) • energyGrad P u x) := by
  let v := -(lam⁻¹) • energyGrad P u x
  have hsq : ∀ q : EuclideanSpace ℝ (V × S),
      ⟪energyGrad P u x, q⟫ + (lam / 2) * ‖q‖ ^ 2 =
        (lam / 2) * ‖q - v‖ ^ 2 - (lam / 2) * ‖v‖ ^ 2 := fun q ↦ by
    have hv_eq : lam • v = -energyGrad P u x := by
      simp [v, smul_smul, mul_inv_cancel₀ hlam.ne']
    have hinner : ⟪energyGrad P u x, q⟫ = -lam * ⟪q, v⟫ := by
      rw [← neg_neg (energyGrad P u x), ← hv_eq, inner_neg_left, real_inner_smul_left,
        real_inner_comm]
      ring
    rw [norm_sub_sq_real, hinner]
    ring
  have hmin_iff : (p ∈ crfSimplex V S ∧ ∀ q ∈ crfSimplex V S,
      ⟪energyGrad P u x, p⟫ + (lam / 2) * ‖p‖ ^ 2 ≤
        ⟪energyGrad P u x, q⟫ + (lam / 2) * ‖q‖ ^ 2) ↔ p = projCrfSimplex v := by
    constructor
    · rintro ⟨hp, hmin⟩
      rw [eq_projCrfSimplex_iff]
      refine ⟨hp, fun y hy ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ⟪v - p, y - p⟫ := hlt
      rcases eq_or_ne y p with rfl | hne
      · simp at hpos
      · have hnorm_pos : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
        let t : ℝ := min 1 (⟪v - p, y - p⟫ / (2 * ‖y - p‖ ^ 2))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
        have ht_le : t ≤ 1 := min_le_left _ _
        let q : EuclideanSpace ℝ (V × S) := p + t • (y - p)
        have hq_mem : q ∈ crfSimplex V S := by
          have heq : q = (1 - t) • p + t • y := by simp only [q]; module
          rw [heq]
          exact convex_crfSimplex hp hy (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
        have hdist : ‖q - v‖ ^ 2 < ‖p - v‖ ^ 2 := by
          have hqv : q - v = (p - v) + t • (y - p) := by simp only [q]; abel
          rw [hqv, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
            real_inner_smul_right, show p - v = -(v - p) by abel, norm_neg, inner_neg_left]
          have hbd : t * ‖y - p‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪v - p, y - p⟫ := by
            have hdiv : t ≤ ⟪v - p, y - p⟫ / (2 * ‖y - p‖ ^ 2) := min_le_right _ _
            have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hnorm_pos)
            have hnp : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
            have hid : (⟪v - p, y - p⟫ / (2 * ‖y - p‖ ^ 2)) * ‖y - p‖ ^ 2 =
                (1 / 2 : ℝ) * ⟪v - p, y - p⟫ := by
              field_simp [hnp]
            linarith
          nlinarith
        have hle := hmin q hq_mem
        rw [hsq p, hsq q] at hle
        nlinarith
    · rintro rfl
      refine ⟨projCrfSimplex_mem v, fun q hq ↦ ?_⟩
      rw [hsq, hsq]
      have hvi := ((eq_projCrfSimplex_iff (x := v) (p := projCrfSimplex v)).1 rfl).2 q hq
      have hdist : ‖projCrfSimplex v - v‖ ^ 2 ≤ ‖q - v‖ ^ 2 :=
        norm_sub_sq_le_of_inner_sub_nonpos hvi
      nlinarith
  rw [← hmin_iff, isGFWSubproblemSol_def]
  constructor
  · rintro ⟨hp_top, hmin⟩
    have hp : p ∈ crfSimplex V S :=
      not_not.1 (TauCeti.domainErealRegularizer_eq_top_iff.not.1 hp_top)
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hq_top : TauCeti.domainErealRegularizer (l2RegPotential lam) (crfSimplex V S) q ≠ ⊤ := by
      rw [TauCeti.domainErealRegularizer_of_mem hq]
      exact EReal.coe_ne_top _
    have hle := hmin q hq_top
    rw [TauCeti.domainErealRegularizer_of_mem hp, TauCeti.domainErealRegularizer_of_mem hq,
      EReal.toReal_coe, EReal.toReal_coe, l2RegPotential_apply, l2RegPotential_apply] at hle
    exact hle
  · rintro ⟨hp, hmin⟩
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [TauCeti.domainErealRegularizer_of_mem hp]
      exact EReal.coe_ne_top _
    · have hq_mem : q ∈ crfSimplex V S :=
        not_not.1 (TauCeti.domainErealRegularizer_eq_top_iff.not.1 hq)
      rw [TauCeti.domainErealRegularizer_of_mem hp, TauCeti.domainErealRegularizer_of_mem hq_mem,
        EReal.toReal_coe, EReal.toReal_coe, l2RegPotential_apply, l2RegPotential_apply]
      exact hmin q hq_mem

/-- Existence and uniqueness of the Euclidean Frank-Wolfe (`ℓ₂`FW) subproblem solution. -/
theorem existsUnique_isGFWSubproblemSol_l2 [Nonempty S]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (V × S)) :
    ∃! p, IsGFWSubproblemSol (energyGrad P u)
      (TauCeti.domainErealRegularizer (l2RegPotential lam) (crfSimplex V S)) x p := by
  refine ⟨projCrfSimplex (-(lam⁻¹) • energyGrad P u x), ?_, ?_⟩
  · exact (isGFWSubproblemSol_l2_iff_eq_projCrfSimplex P u hlam x _).2 rfl
  · intro p hp
    exact (isGFWSubproblemSol_l2_iff_eq_projCrfSimplex P u hlam x p).1 hp

/-- Sorted prefix threshold `γ_k = ((∑_{j ≤ k} a_j) - 1) / (k + 1)`, where
`a = c ∘ Tuple.sortDesc c` sorts `c : Fin d → ℝ` in descending order. -/
@[expose]
def sortDescCutoff {d : ℕ} (c : Fin d → ℝ) (k : Fin d) : ℝ :=
  (∑ j : Fin d with j ≤ k, c (Tuple.sortDesc c j) - 1) / ((k : ℝ) + 1)

/-- Definitional unfolding of `sortDescCutoff`. -/
theorem sortDescCutoff_def {d : ℕ} (c : Fin d → ℝ) (k : Fin d) :
    sortDescCutoff c k =
      (∑ j : Fin d with j ≤ k, c (Tuple.sortDesc c j) - 1) / ((k : ℝ) + 1) := rfl

/-- The set of active sorted indices `k` with `sortDescCutoff c k < c (Tuple.sortDesc c k)` is
always nonempty (since index `0` qualifies). -/
theorem sortDescActiveFinset_nonempty {d : ℕ} [NeZero d] (c : Fin d → ℝ) :
    (Finset.univ.filter
      (fun k : Fin d ↦ sortDescCutoff c k < c (Tuple.sortDesc c k))).Nonempty := by
  refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, ?_⟩⟩
  have hle0 : (Finset.univ.filter (fun j : Fin d ↦ j ≤ (0 : Fin d))) = {0} := by
    ext j
    simp
  rw [sortDescCutoff_def, hle0, Finset.sum_singleton]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, div_one]
  linarith

/-- Largest sorted index `k*` satisfying `c (Tuple.sortDesc c k*) > sortDescCutoff c k*`. -/
@[expose]
def sortDescOptimalCutoffIndex {d : ℕ} [NeZero d] (c : Fin d → ℝ) : Fin d :=
  (Finset.univ.filter (fun k : Fin d ↦ sortDescCutoff c k < c (Tuple.sortDesc c k))).max'
    (sortDescActiveFinset_nonempty c)

/-- Definitional unfolding of `sortDescOptimalCutoffIndex`. -/
theorem sortDescOptimalCutoffIndex_def {d : ℕ} [NeZero d] (c : Fin d → ℝ) :
    sortDescOptimalCutoffIndex c =
      (Finset.univ.filter (fun k : Fin d ↦ sortDescCutoff c k < c (Tuple.sortDesc c k))).max'
        (sortDescActiveFinset_nonempty c) := rfl

/-- Sorting-based formula for Euclidean projection onto the standard simplex: for
`c : EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), setting
`γ = sortDescCutoff c (sortDescOptimalCutoffIndex c)` yields
`z* = max 0 (c - γ) = Optimization.projSimplex c`, minimizing `‖z - c‖ ^ 2` over
`Optimization.stdSimplex (Fin d)`. -/
theorem projSimplex_eq_of_sorted_threshold {d : ℕ} [NeZero d] (c : EuclideanSpace ℝ (Fin d)) :
    let γ : ℝ := sortDescCutoff c (sortDescOptimalCutoffIndex c)
    let zStar : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ max 0 (c i - γ))
    zStar = Optimization.projSimplex c ∧
      (∀ z ∈ Optimization.stdSimplex (Fin d), ‖zStar - c‖ ^ 2 ≤ ‖z - c‖ ^ 2) := by
  intro γ zStar
  set kStar := sortDescOptimalCutoffIndex c
  set σ := Tuple.sortDesc (fun i : Fin d ↦ c i)
  let a : Fin d → ℝ := fun j ↦ c (σ j)
  have ha_anti : Antitone a := Tuple.antitone_sortDesc (fun i : Fin d ↦ c i)
  have hkStar_lt : γ < a kStar :=
    (Finset.mem_filter.1 (Finset.max'_mem _ (sortDescActiveFinset_nonempty c))).2
  have hle_kStar : ∀ j : Fin d, j ≤ kStar → γ < a j := fun j hj ↦
    lt_of_lt_of_le hkStar_lt (ha_anti hj)
  have hgt_kStar : ∀ j : Fin d, kStar < j → a j ≤ γ := by
    intro j hj
    have hsucc_lt_d : (kStar : ℕ) + 1 < d := Nat.lt_of_le_of_lt hj j.isLt
    let k1 : Fin d := ⟨(kStar : ℕ) + 1, hsucc_lt_d⟩
    have hk1_gt : kStar < k1 := Fin.mk_lt_mk.2 (Nat.lt_succ_self _)
    have hk1_le_γ1 : a k1 ≤ sortDescCutoff c k1 := by
      by_contra hlt
      push Not at hlt
      have hmem : k1 ∈ Finset.univ.filter
          (fun k : Fin d ↦ sortDescCutoff c k < c (Tuple.sortDesc c k)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ k1, hlt⟩
      have hle_max : k1 ≤ kStar := Finset.le_max' _ k1 hmem
      exact (not_le_of_gt hk1_gt) hle_max
    have hfilter_eq : (Finset.univ.filter (fun i : Fin d ↦ i ≤ k1)) =
        insert k1 (Finset.univ.filter (fun i : Fin d ↦ i ≤ kStar)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff, k1]
      omega
    have hk1_not_mem : k1 ∉ Finset.univ.filter (fun i : Fin d ↦ i ≤ kStar) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, k1]
      omega
    have hsum_rec : (∑ i : Fin d with i ≤ k1, a i) =
        (∑ i : Fin d with i ≤ kStar, a i) + a k1 := by
      rw [hfilter_eq, Finset.sum_insert hk1_not_mem, add_comm]
    have hkStar_pos : (0 : ℝ) < (kStar : ℝ) + 1 := by positivity
    have hk1_pos : (0 : ℝ) < (k1 : ℝ) + 1 := by positivity
    have hk1_val : ((k1 : ℕ) : ℝ) + 1 = ((kStar : ℕ) : ℝ) + 1 + 1 := by
      simp [k1, Nat.cast_add, add_assoc]
    have hγ_sum : (∑ i : Fin d with i ≤ kStar, a i) - 1 = ((kStar : ℝ) + 1) * γ := by
      change (∑ i : Fin d with i ≤ kStar, a i) - 1 = ((kStar : ℝ) + 1) * sortDescCutoff c kStar
      rw [sortDescCutoff_def]
      exact (mul_div_cancel₀ _ hkStar_pos.ne').symm
    have hγ1_sum : (∑ i : Fin d with i ≤ k1, a i) - 1 = ((k1 : ℝ) + 1) * sortDescCutoff c k1 :=
      (mul_div_cancel₀ _ hk1_pos.ne').symm
    have hrec_mul : ((k1 : ℝ) + 1) * sortDescCutoff c k1 =
        ((kStar : ℝ) + 1) * γ + a k1 := by
      rw [← hγ1_sum, hsum_rec, add_sub_right_comm, hγ_sum]
    have hk1_le_γ : a k1 ≤ γ := by
      have hmul_le : ((k1 : ℝ) + 1) * a k1 ≤ ((kStar : ℝ) + 1) * γ + a k1 := by
        calc ((k1 : ℝ) + 1) * a k1 ≤ ((k1 : ℝ) + 1) * sortDescCutoff c k1 :=
              mul_le_mul_of_nonneg_left hk1_le_γ1 hk1_pos.le
          _ = ((kStar : ℝ) + 1) * γ + a k1 := hrec_mul
      rw [hk1_val] at hmul_le
      nlinarith
    exact (ha_anti (show k1 ≤ j from hj)).trans hk1_le_γ
  have hz_sum : ∑ i : Fin d, zStar i = 1 := by
    have hperm_sum : ∑ i : Fin d, max 0 (c i - γ) = ∑ j : Fin d, max 0 (a j - γ) :=
      (Equiv.sum_comp σ (fun i : Fin d ↦ max 0 (c i - γ))).symm
    have hsplit : ∑ j : Fin d, max 0 (a j - γ) =
        ∑ j : Fin d with j ≤ kStar, (a j - γ) := by
      have hsub : (Finset.univ.filter (fun j : Fin d ↦ j ≤ kStar)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt := hle_kStar j (Finset.mem_filter.1 hj).2
        rw [max_eq_right (sub_nonneg.2 hlt.le)]
      · intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
        exact max_eq_left (sub_nonpos.2 (hgt_kStar j hj))
    have hcard_le : (Finset.univ.filter (fun j : Fin d ↦ j ≤ kStar)).card = (kStar : ℕ) + 1 := by
      have heq : (Finset.univ.filter (fun j : Fin d ↦ j ≤ kStar)) = Finset.Iic kStar := by
        ext j
        simp
      rw [heq, Fin.card_Iic]
    have hγ_sum : (∑ j : Fin d with j ≤ kStar, a j) - 1 = ((kStar : ℝ) + 1) * γ := by
      change (∑ j : Fin d with j ≤ kStar, a j) - 1 = ((kStar : ℝ) + 1) * sortDescCutoff c kStar
      rw [sortDescCutoff_def]
      exact (mul_div_cancel₀ _ (by positivity)).symm
    change ∑ i : Fin d, max 0 (c i - γ) = 1
    rw [hperm_sum, hsplit, Finset.sum_sub_distrib, Finset.sum_const, hcard_le, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    linarith
  have hz_eq : zStar = Optimization.projSimplex c :=
    Optimization.eq_projSimplex_of_eq_max (fun _ ↦ rfl) hz_sum
  refine ⟨hz_eq, fun z hz ↦ ?_⟩
  rw [hz_eq]
  exact norm_sub_sq_le_of_inner_sub_nonpos (Optimization.inner_sub_projSimplex_nonpos c hz)

end EuclideanFW

/-! ### 3. Entropic Frank-Wolfe (`eq:update-entropy-FW`) and Appendix D.2 Lemma 6
(`lem:entropy-conjugate`) -/

section EntropicFW

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Product-simplex softmax operator `softmax(x)` applying `Finset.softmax` independently on each
node slice `nodeSlice x i`. -/
@[expose]
def crfSoftmax (x : EuclideanSpace ℝ (V × S)) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (fun p ↦ Finset.softmax Finset.univ (fun s ↦ x (p.1, s)) p.2)

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `crfSoftmax`. -/
theorem crfSoftmax_def (x : EuclideanSpace ℝ (V × S)) :
    crfSoftmax x =
      WithLp.toLp 2 (fun p ↦ Finset.softmax Finset.univ (fun s ↦ x (p.1, s)) p.2) := rfl

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Coordinate evaluation formula for `crfSoftmax`. -/
@[simp, grind =]
theorem crfSoftmax_apply (x : EuclideanSpace ℝ (V × S)) (i : V) (s : S) :
    crfSoftmax x (i, s) =
      Real.exp (x (i, s)) / ∑ t : S, Real.exp (x (i, t)) := rfl

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Slicewise formula for `crfSoftmax`. -/
@[simp]
theorem nodeSlice_crfSoftmax (x : EuclideanSpace ℝ (V × S)) (i : V) :
    nodeSlice (crfSoftmax x) i =
      WithLp.toLp 2 (Finset.softmax Finset.univ (fun s ↦ nodeSlice x i s)) := by
  ext s
  rfl

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- `crfSoftmax x` belongs to `crfSimplex V S`. -/
theorem crfSoftmax_mem [Nonempty S] (x : EuclideanSpace ℝ (V × S)) :
    crfSoftmax x ∈ crfSimplex V S := fun i ↦ by
  refine ⟨fun s ↦ ?_, ?_⟩
  · change 0 ≤ crfSoftmax x (i, s)
    rw [crfSoftmax_apply]
    exact Finset.softmax_nonneg Finset.univ (fun t ↦ x (i, t)) s
  · change ∑ s : S, crfSoftmax x (i, s) = 1
    simp_rw [crfSoftmax_apply]
    exact Finset.sum_softmax Finset.univ_nonempty (fun t ↦ x (i, t))

omit [Fintype V] [DecidableEq V] [DecidableEq S] in
/-- Every coordinate of `crfSoftmax x` is strictly positive when `[Nonempty S]`. -/
theorem crfSoftmax_pos [Nonempty S] (x : EuclideanSpace ℝ (V × S)) (p : V × S) :
    0 < crfSoftmax x p :=
  Finset.softmax_pos Finset.univ_nonempty (fun s ↦ x (p.1, s)) p.2

omit [DecidableEq S] in
/-- Negative-entropy conjugate minimization on the simplex: for any `c : EuclideanSpace ℝ S`
(`[Nonempty S]`), `z* = WithLp.toLp 2 (Finset.softmax Finset.univ (-c))` uniquely minimizes
`z ↦ ⟪c, z⟫ + ∑ s, z s * Real.log (z s)` over `Optimization.stdSimplex S`. -/
theorem lem_entropy_conjugate [Nonempty S] (c : EuclideanSpace ℝ S) :
    let zStar : EuclideanSpace ℝ S := WithLp.toLp 2 (Finset.softmax Finset.univ (fun s ↦ -c s))
    IsMinOn (fun z ↦ ⟪c, z⟫ + ∑ s : S, z s * Real.log (z s)) (Optimization.stdSimplex S) zStar ∧
      ∀ z ∈ Optimization.stdSimplex S,
        (⟪c, z⟫ + ∑ s : S, z s * Real.log (z s) ≤
          ⟪c, zStar⟫ + ∑ s : S, zStar s * Real.log (zStar s) ↔ z = zStar) := by
  intro zStar
  have hne : (Finset.univ : Finset S).Nonempty := Finset.univ_nonempty
  have hsoft_eval :
      ⟪c, zStar⟫ + ∑ s : S, zStar s * Real.log (zStar s) =
        Finset.softmin Finset.univ 1 (fun s ↦ c s) := by
    have hsw : (Finset.univ : Finset S).IsSimplexWeightOn (fun s ↦ zStar s) :=
      Finset.isSimplexWeightOn_softmax hne (fun s ↦ -c s)
    have hid : ∑ s : S, zStar s * c s + (1 : ℝ)⁻¹ * ∑ s : S, zStar s * Real.log (zStar s) =
        Finset.softmin Finset.univ 1 (fun s ↦ c s) :=
      (Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hsw zero_lt_one (fun s ↦ c s)).2
        fun s _ ↦ by simp [zStar]
    have hinner : ⟪c, zStar⟫ = ∑ s : S, zStar s * c s := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simpa [inv_one, one_mul, hinner] using hid
  have hle_all : ∀ z ∈ Optimization.stdSimplex S,
      Finset.softmin Finset.univ 1 (fun s ↦ c s) ≤ ⟪c, z⟫ + ∑ s : S, z s * Real.log (z s) := by
    intro z hz
    have hsw : (Finset.univ : Finset S).IsSimplexWeightOn (fun s ↦ z s) :=
      ⟨fun s _ ↦ hz.1 s, hz.2⟩
    have hinner : ⟪c, z⟫ = ∑ s : S, z s * c s := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hbound := Finset.softmin_le_sum_mul_add_inv_mul_sum_mul_log hsw zero_lt_one (fun s ↦ c s)
    simpa [inv_one, one_mul, hinner] using hbound
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [hsoft_eval]
    exact hle_all z hz
  · constructor
    · intro hle
      have heq : ⟪c, z⟫ + ∑ s : S, z s * Real.log (z s) =
          Finset.softmin Finset.univ 1 (fun s ↦ c s) :=
        le_antisymm (hsoft_eval ▸ hle) (hle_all z hz)
      have hsw : (Finset.univ : Finset S).IsSimplexWeightOn (fun s ↦ z s) :=
        ⟨fun s _ ↦ hz.1 s, hz.2⟩
      have hinner : ⟪c, z⟫ = ∑ s : S, z s * c s := by
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have heq' : ∑ s : S, z s * c s + (1 : ℝ)⁻¹ * ∑ s : S, z s * Real.log (z s) =
          Finset.softmin Finset.univ 1 (fun s ↦ c s) := by
        simpa [hinner, inv_one, one_mul] using heq
      have hiff := (Finset.sum_mul_add_inv_mul_sum_mul_log_eq_softmin_iff hsw zero_lt_one
        (fun s ↦ c s)).1 heq'
      ext s
      simpa [zStar] using hiff s (Finset.mem_univ s)
    · rintro rfl
      exact le_rfl

/-- Closed-form Entropic Frank-Wolfe update: for `0 < lam`,
`p = crfSoftmax (-lam⁻¹ • energyGrad P u x)` is the unique solution to `IsGFWSubproblemSol` for
`entropyRegPotential lam`. -/
theorem isGFWSubproblemSol_entropy_iff_eq_crfSoftmax [Nonempty S]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 < lam)
    (x p : EuclideanSpace ℝ (V × S)) :
    IsGFWSubproblemSol (energyGrad P u)
        (TauCeti.domainErealRegularizer (entropyRegPotential lam) (crfSimplex V S)) x p ↔
      p = crfSoftmax (-(lam⁻¹) • energyGrad P u x) := by
  let v := -(lam⁻¹) • energyGrad P u x
  have hslice_obj : ∀ q : EuclideanSpace ℝ (V × S),
      ⟪energyGrad P u x, q⟫ + entropyRegPotential lam q =
        lam * ∑ i : V,
          (⟪nodeSlice (-v) i, nodeSlice q i⟫ +
            ∑ s : S, nodeSlice q i s * Real.log (nodeSlice q i s)) := fun q ↦ by
    have h1 : ∀ i : V, ⟪nodeSlice (energyGrad P u x) i, nodeSlice q i⟫ =
        lam * ⟪nodeSlice (-v) i, nodeSlice q i⟫ := fun i ↦ by
      have hneg : nodeSlice (-v) i = lam⁻¹ • nodeSlice (energyGrad P u x) i := by
        ext s
        simp [v, smul_eq_mul]
      rw [hneg, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    rw [inner_eq_sum_nodeSlice, Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.mul_sum,
      entropyRegPotential_apply, Fintype.sum_prod_type, ← mul_add, ← Finset.sum_add_distrib]
    rfl
  have hopt_slice : ∀ (i : V) (z : EuclideanSpace ℝ S), z ∈ Optimization.stdSimplex S →
      ⟪nodeSlice (-v) i, nodeSlice (crfSoftmax v) i⟫ +
          ∑ s : S, nodeSlice (crfSoftmax v) i s * Real.log (nodeSlice (crfSoftmax v) i s) ≤
        ⟪nodeSlice (-v) i, z⟫ + ∑ s : S, z s * Real.log (z s) := fun i z hz ↦ by
    have hlem := (lem_entropy_conjugate (nodeSlice (-v) i)).1 hz
    simpa [nodeSlice_crfSoftmax] using hlem
  constructor
  · rintro ⟨hp_top, hmin⟩
    have hp : p ∈ crfSimplex V S :=
      not_not.1 (TauCeti.domainErealRegularizer_eq_top_iff.not.1 hp_top)
    have hle_soft := hmin (crfSoftmax v) (by
      rw [TauCeti.domainErealRegularizer_of_mem (crfSoftmax_mem v)]
      exact EReal.coe_ne_top _)
    rw [TauCeti.domainErealRegularizer_of_mem hp,
      TauCeti.domainErealRegularizer_of_mem (crfSoftmax_mem v),
      EReal.toReal_coe, EReal.toReal_coe] at hle_soft
    rw [hslice_obj p, hslice_obj (crfSoftmax v), mul_le_mul_iff_right₀ hlam] at hle_soft
    have hcoord_eq : ∀ i ∈ (Finset.univ : Finset V),
        (⟪nodeSlice (-v) i, nodeSlice p i⟫ +
            ∑ s : S, nodeSlice p i s * Real.log (nodeSlice p i s)) -
          (⟪nodeSlice (-v) i, nodeSlice (crfSoftmax v) i⟫ +
            ∑ s : S, nodeSlice (crfSoftmax v) i s * Real.log (nodeSlice (crfSoftmax v) i s)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.2 (hopt_slice i (nodeSlice p i) (hp i))).1
        (le_antisymm (by rw [Finset.sum_sub_distrib]; linarith)
          (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (hopt_slice i (nodeSlice p i) (hp i))))
    ext ⟨i, s⟩
    have hi_le :
        ⟪nodeSlice (-v) i, nodeSlice p i⟫ +
            ∑ t : S, nodeSlice p i t * Real.log (nodeSlice p i t) ≤
          ⟪nodeSlice (-v) i, nodeSlice (crfSoftmax v) i⟫ +
            ∑ t : S, nodeSlice (crfSoftmax v) i t * Real.log (nodeSlice (crfSoftmax v) i t) :=
      by linarith [hcoord_eq i (Finset.mem_univ i)]
    have heq_i := ((lem_entropy_conjugate (nodeSlice (-v) i)).2 (nodeSlice p i) (hp i)).1
      (by simpa [nodeSlice_crfSoftmax] using hi_le)
    have heq_i' : nodeSlice p i = nodeSlice (crfSoftmax v) i := by
      simpa only [nodeSlice_crfSoftmax, nodeSlice_apply, PiLp.neg_apply, neg_neg] using heq_i
    rw [← nodeSlice_apply p i s, heq_i', nodeSlice_apply]
  · rintro rfl
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [TauCeti.domainErealRegularizer_of_mem (crfSoftmax_mem v)]
      exact EReal.coe_ne_top _
    · have hq_mem : q ∈ crfSimplex V S :=
        not_not.1 (TauCeti.domainErealRegularizer_eq_top_iff.not.1 hq)
      rw [TauCeti.domainErealRegularizer_of_mem (crfSoftmax_mem v),
        TauCeti.domainErealRegularizer_of_mem hq_mem, EReal.toReal_coe, EReal.toReal_coe]
      rw [hslice_obj (crfSoftmax v), hslice_obj q, mul_le_mul_iff_right₀ hlam]
      exact Finset.sum_le_sum fun i _ ↦ hopt_slice i (nodeSlice q i) (hq_mem i)

/-- Existence and uniqueness of the Entropic Frank-Wolfe (`e`FW) subproblem solution. -/
theorem existsUnique_isGFWSubproblemSol_entropy [Nonempty S]
    (P : Matrix (V × S) (V × S) ℝ) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (V × S)) :
    ∃! p, IsGFWSubproblemSol (energyGrad P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential lam) (crfSimplex V S)) x p := by
  refine ⟨crfSoftmax (-(lam⁻¹) • energyGrad P u x), ?_, ?_⟩
  · exact (isGFWSubproblemSol_entropy_iff_eq_crfSoftmax P u hlam x _).2 rfl
  · intro p hp
    exact (isGFWSubproblemSol_entropy_iff_eq_crfSoftmax P u hlam x p).1 hp

end EntropicFW

/-! ### 4. Parallel Mean Field, CCCP Equivalence, and Gaussian Dense CRF Kronecker Form -/

section MeanFieldAndCCCP

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Parallel mean field as a special case of Entropic Frank-Wolfe: with `λ = 1` and `α_k = 1`,
each iterate satisfies `x_{k+1} = crfSoftmax (-P x_k - u)`, matching coordinatewise
`exp(-θ_i(s) - ∑_{j≠i, t} θ_{ij}(s, t) x_{jt}^k) / Z_i`. -/
theorem eq_meanField_parallel [Nonempty S]
    {P : Matrix (V × S) (V × S) ℝ} {u : EuclideanSpace ℝ (V × S)}
    {θ₁ : V → S → ℝ} {θ₂ : V → V → S → S → ℝ}
    (hP_diag : ∀ i s t, P (i, s) (i, t) = 0)
    (hP_off : ∀ i j, i ≠ j → ∀ s t, P (i, s) (j, t) = θ₂ i j s t)
    (hu : ∀ i s, u (i, s) = θ₁ i s)
    {x p : ℕ → EuclideanSpace ℝ (V × S)}
    (htraj : IsGFWTrajectory (energyGrad P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1) (crfSimplex V S))
      x p (fun _ ↦ 1)) (k : ℕ) :
    x (k + 1) = crfSoftmax (-energyGrad P u (x k)) ∧
      ∀ i s, x (k + 1) (i, s) =
        Real.exp (-θ₁ i s - ∑ j : V, if j ≠ i then ∑ t : S, θ₂ i j s t * x k (j, t) else 0) /
          ∑ s' : S, Real.exp
            (-θ₁ i s' - ∑ j : V, if j ≠ i then ∑ t : S, θ₂ i j s' t * x k (j, t) else 0) := by
  have hpk : p k = crfSoftmax (-energyGrad P u (x k)) := by
    simpa only [inv_one, neg_smul, one_smul] using
      (isGFWSubproblemSol_entropy_iff_eq_crfSoftmax P u zero_lt_one (x k) (p k)).1 (htraj.sol k)
  have hxsucc : x (k + 1) = crfSoftmax (-energyGrad P u (x k)) := by
    rw [htraj.step_eq k, one_smul, add_sub_cancel, hpk]
  refine ⟨hxsucc, fun i s ↦ ?_⟩
  rw [hxsucc, crfSoftmax_apply]
  have hcoord : ∀ s', -(energyGrad P u (x k) (i, s')) =
      -θ₁ i s' - ∑ j : V, if j ≠ i then ∑ t : S, θ₂ i j s' t * x k (j, t) else 0 := fun s' ↦ by
    rw [energyGrad_apply, Fintype.sum_prod_type, hu i s']
    have hsplit : ∑ j : V, ∑ t : S, P (i, s') (j, t) * x k (j, t) =
        ∑ j : V, if j ≠ i then ∑ t : S, θ₂ i j s' t * x k (j, t) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i
      · subst hij; simp [hP_diag]
      · simp [hij, hP_off i j (Ne.symm hij)]
    rw [hsplit]
    ring
  simp_rw [PiLp.neg_apply, hcoord]

/-- Concave-convex procedure (CCCP) equivalence: for proper `g` (`∀ z, g z ≠ ⊥`), generalized
Frank-Wolfe with unit stepsize `α_k = 1` is equivalent to the CCCP subdifferential update
`-gradf (x k) ∈ ∂g (x (k + 1))`. -/
theorem cccp_iff_gfw_unit_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradf : E → E) {g : E → EReal} (hbot : ∀ z, g z ≠ ⊥) {x : ℕ → E} :
    IsGFWTrajectory gradf g x (fun k ↦ x (k + 1)) (fun _ ↦ 1) ↔
      g (x 0) ≠ ⊤ ∧ ∀ k, -gradf (x k) ∈ TauCeti.subdifferential (innerₗ E) g (x (k + 1)) := by
  constructor
  · intro htraj
    refine ⟨htraj.1, fun k ↦ ?_⟩
    exact (isGFWSubproblemSol_iff_neg_mem_subdifferential hbot).1 (htraj.sol k)
  · rintro ⟨h0, hcccp⟩
    refine ⟨h0, fun k ↦ ⟨?_, right_mem_Icc.2 zero_le_one, ?_⟩⟩
    · exact (isGFWSubproblemSol_iff_neg_mem_subdifferential hbot).2 (hcccp k)
    · simp

/-- Smooth CCCP special case: when `g x = (h x : EReal)` is convex and differentiable everywhere
with gradient `gradh` on `E`, generalized Frank-Wolfe with unit stepsize `α_k = 1` satisfies
`-gradf (x k) = gradh (x (k + 1))`. -/
theorem cccp_smooth_eq_gfw_unit_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradf gradh : E → E) {h : E → ℝ} (hgrad : ∀ z, HasFDerivAt h (innerSL ℝ (gradh z)) z)
    {x : ℕ → E}
    (htraj : IsGFWTrajectory gradf (fun z ↦ (h z : EReal)) x (fun k ↦ x (k + 1)) (fun _ ↦ 1))
    (k : ℕ) : -gradf (x k) = gradh (x (k + 1)) := by
  have hsub := ((cccp_iff_gfw_unit_step gradf (fun _ ↦ EReal.coe_ne_bot _)).1 htraj).2 k
  have hdom : ∀ᶠ z in 𝓝 (x (k + 1)), ((h z : EReal) ≠ ⊤) :=
    Eventually.of_forall fun z ↦ EReal.coe_ne_top _
  have hderiv : HasFDerivAt (fun z ↦ ((h z : EReal)).toReal)
      (innerSL ℝ (gradh (x (k + 1)))) (x (k + 1)) := by
    simpa only [EReal.toReal_coe] using hgrad (x (k + 1))
  have hinner : ∀ v : E, ⟪gradh (x (k + 1)) + gradf (x k), v⟫ = 0 := fun v ↦ by
    have heq := TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential (innerₗ E) hsub hdom hderiv v
    simp only [innerSL_apply_apply, innerₗ_apply_apply] at heq
    rw [real_inner_comm] at heq
    have hsub0 : ⟪v, gradh (x (k + 1))⟫ - ⟪v, -gradf (x k)⟫ = 0 := sub_eq_zero.2 heq
    rw [← inner_sub_right, sub_neg_eq_add, real_inner_comm] at hsub0
    exact hsub0
  have hnorm0 : ‖gradh (x (k + 1)) + gradf (x k)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner _
  have hsum0 : gradh (x (k + 1)) + gradf (x k) = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
  exact (eq_neg_of_add_eq_zero_left hsum0).symm

/-- Pairwise potential matrix constructed from Gaussian kernel matrices `K^(c) : Matrix V V ℝ` and
label compatibility matrices `M^(c) : Matrix S S ℝ`, with self-interactions `i = j` set to `0`. -/
@[expose]
def gaussianPotentialMatrix {C : ℕ} (Kcomp : Fin C → Matrix V V ℝ)
    (Mcomp : Fin C → Matrix S S ℝ) : Matrix (V × S) (V × S) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then 0 else ∑ c : Fin C, Mcomp c p.2 q.2 * Kcomp c p.1 q.1

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Definitional unfolding of `gaussianPotentialMatrix`. -/
theorem gaussianPotentialMatrix_def {C : ℕ} (Kcomp : Fin C → Matrix V V ℝ)
    (Mcomp : Fin C → Matrix S S ℝ) :
    gaussianPotentialMatrix Kcomp Mcomp =
      Matrix.of fun p q ↦
        if p.1 = q.1 then 0 else ∑ c : Fin C, Mcomp c p.2 q.2 * Kcomp c p.1 q.1 := rfl

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Definitional entry formula for `gaussianPotentialMatrix`. -/
@[simp, grind =]
theorem gaussianPotentialMatrix_apply {C : ℕ} (Kcomp : Fin C → Matrix V V ℝ)
    (Mcomp : Fin C → Matrix S S ℝ) (i j : V) (s t : S) :
    gaussianPotentialMatrix Kcomp Mcomp (i, s) (j, t) =
      if i = j then 0 else ∑ c : Fin C, Mcomp c s t * Kcomp c i j := rfl

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Kronecker product identity for Gaussian dense CRFs: when each kernel matrix `K^(c)` has unit
diagonal `K^(c)_{ii} = 1`,
`P = ∑ c, (K^(c) - 1) ⊗ₖ M^(c) = -(1 ⊗ₖ ∑ c, M^(c)) + ∑ c, K^(c) ⊗ₖ M^(c)`. -/
theorem gaussianPotentialMatrix_eq_kronecker {C : ℕ} (Kcomp : Fin C → Matrix V V ℝ)
    (Mcomp : Fin C → Matrix S S ℝ) (hdiag : ∀ c i, Kcomp c i i = 1) :
    gaussianPotentialMatrix Kcomp Mcomp =
        ∑ c : Fin C, (Kcomp c - 1) ⊗ₖ Mcomp c ∧
      gaussianPotentialMatrix Kcomp Mcomp =
        -(1 ⊗ₖ ∑ c : Fin C, Mcomp c) + ∑ c : Fin C, Kcomp c ⊗ₖ Mcomp c := by
  have h1 : gaussianPotentialMatrix Kcomp Mcomp = ∑ c : Fin C, (Kcomp c - 1) ⊗ₖ Mcomp c := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [gaussianPotentialMatrix_apply, Matrix.sum_apply, Matrix.kronecker_apply,
      Matrix.sub_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hdiag]
    · simp [hij, mul_comm]
  have h2 : (∑ c : Fin C, (Kcomp c - 1) ⊗ₖ Mcomp c) =
      -(1 ⊗ₖ ∑ c : Fin C, Mcomp c) + ∑ c : Fin C, Kcomp c ⊗ₖ Mcomp c := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.kronecker_apply,
      Matrix.sub_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  exact ⟨h1, h1.trans h2⟩

/-- Quadratic concavity helper: if `Q` is symmetric and `-Q` is positive semidefinite, then
`continuousEnergy Q u` is globally concave on `Set.univ`, hence `0`-semi-concave (`Lf = 0`). -/
theorem isSemiConcaveAssumption_zero_of_neg_posSemidef {Q : Matrix (V × S) (V × S) ℝ}
    (hQ_symm : Q.IsSymm) (hQ_nsd : (-Q).PosSemidef) (u : EuclideanSpace ℝ (V × S)) :
    IsSemiConcaveAssumption (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0
      (continuousEnergy Q u) (energyGrad Q u) := by
  refine ⟨le_rfl, isOpen_univ, convex_univ,
    fun x _ ↦ hasFDerivAt_continuousEnergy Q u x hQ_symm, ?_⟩
  have hconv : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      (fun x ↦ -(continuousEnergy Q u x - (0 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnn : 0 ≤ ⟪x - y, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) (x - y)⟫ := by
      rw [Matrix.inner_toEuclideanCLM]
      simpa [star_trivial] using hQ_nsd.dotProduct_mulVec_nonneg (WithLp.ofLp (x - y))
    have hlin : ∀ z : EuclideanSpace ℝ (V × S),
        -(continuousEnergy Q u z - (0 / 2 : ℝ) * ‖z‖ ^ 2) =
          (1 / 2 : ℝ) * ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) z⟫ - ⟪u, z⟫ := fun z ↦ by
      simp only [continuousEnergy_def, zero_div, zero_mul, sub_zero, map_neg,
        neg_apply, inner_neg_right]
      ring
    have hadj : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) y⟫ =
        ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) x⟫ := by
      have hsym : (-Q).IsSymm := hQ_symm.neg
      rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
        Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym.eq]
    have hid :
        a * ((1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) x⟫ - ⟪u, x⟫) +
          b * ((1 / 2 : ℝ) * ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) y⟫ - ⟪u, y⟫) -
          ((1 / 2 : ℝ) * ⟪a • x + b • y, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) (a • x + b • y)⟫ -
            ⟪u, a • x + b • y⟫) =
          (1 / 2 : ℝ) * (a * b) * ⟪x - y, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) (x - y)⟫ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, hadj]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    dsimp only
    rw [hlin x, hlin y, hlin (a • x + b • y)]
    simp only [smul_eq_mul]
    have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * (a * b) *
        ⟪x - y, Matrix.toEuclideanCLM (𝕜 := ℝ) (-Q) (x - y)⟫ :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha hb)) hnn
    linarith
  exact hconv.neg.congr fun x _ ↦ neg_neg _

/-- Exact concave-convex splitting for convergent mean field: splitting
`f(x) = continuousEnergy (P + 1 ⊗ₖ M) u x` and
`g(x) = -(1/2) ⟪x, (1 ⊗ₖ M) x⟫ + ∑ x log x + δ_X(x)` preserves `f + g = E + xᵀ log x` on
`crfSimplex V S` and satisfies `IsGFWAssumptions` with `Lf = 0` and `σg = 1` whenever
`-(P + 1 ⊗ₖ M)` and `-M` are positive semidefinite. -/
theorem convergentMF1_assumptions [Nonempty (V → S)]
    {P : Matrix (V × S) (V × S) ℝ} {M : Matrix S S ℝ} (u : EuclideanSpace ℝ (V × S))
    (hP_symm : P.IsSymm) (hM_symm : M.IsSymm)
    (hconc : (-(P + (1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef) (hM_nsd : (-M).PosSemidef) :
    let Q : Matrix (V × S) (V × S) ℝ := P + (1 : Matrix V V ℝ) ⊗ₖ M
    let gFun : EuclideanSpace ℝ (V × S) → ℝ := fun x ↦
      -(1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M) x⟫ +
        entropyRegPotential 1 x
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 1
      (continuousEnergy Q u) (energyGrad Q u)
      (TauCeti.domainErealRegularizer gFun (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy Q u)
          (TauCeti.domainErealRegularizer gFun (crfSimplex V S)) x =
          continuousEnergy P u x + entropyRegPotential 1 x := by
  intro Q gFun
  have hI_M_symm : ((1 : Matrix V V ℝ) ⊗ₖ M).IsSymm := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply, eq_comm,
      hM_symm.apply s t]
  have hQ_symm : Q.IsSymm := hP_symm.add hI_M_symm
  have hIM_nsd : (-((1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef := by
    have hneg : (-((1 : Matrix V V ℝ) ⊗ₖ M)) = (1 : Matrix V V ℝ) ⊗ₖ (-M) := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [hneg]
    let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    exact (Matrix.PosSemidef.one (R := ℝ) (n := V)).kronecker hM_nsd
  have hf := isSemiConcaveAssumption_zero_of_neg_posSemidef hQ_symm hconc u
  have hg_quad_conv : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      (fun x ↦ -(1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M) x⟫) := by
    have h0 := isSemiConcaveAssumption_zero_of_neg_posSemidef hI_M_symm hIM_nsd 0
    have hc := h0.concaveOn_of_zero
    rw [← neg_convexOn_iff] at hc
    refine hc.congr fun x _ ↦ ?_
    simp [continuousEnergy_def]
  have hg_sc : StrongConvexOn (crfSimplex V S) 1 gFun := by
    rw [strongConvexOn_iff_convex]
    have hEnt : ConvexOn ℝ (crfSimplex V S) (fun x : EuclideanSpace ℝ (V × S) ↦
        entropyRegPotential 1 x - 1 / 2 * ‖x‖ ^ 2) :=
      strongConvexOn_iff_convex.1 (strongConvexOn_entropyRegPotential zero_le_one)
    have heq : (fun x : EuclideanSpace ℝ (V × S) ↦ gFun x - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ (-(1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M) x⟫) +
          (entropyRegPotential 1 x - 1 / 2 * ‖x‖ ^ 2) := by
      ext x
      dsimp only [gFun]
      ring
    rw [heq]
    exact (hg_quad_conv.subset (Set.subset_univ _) convex_crfSimplex).add hEnt
  have hg_cont : Continuous gFun := by
    dsimp only [gFun]
    simp_rw [entropyRegPotential_def]
    refine Continuous.add ?_ ?_
    · exact continuous_const.mul (continuous_id.inner
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M)).continuous)
    · exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        Real.continuous_mul_log.comp (PiLp.continuous_apply 2 (fun _ : V × S ↦ ℝ) p))
  have hg := isStrongConvexRegAssumption_domainErealRegularizer zero_le_one crfSimplex_nonempty
    isCompact_crfSimplex convex_crfSimplex (Set.subset_univ _) hg_cont.continuousOn hg_sc
  refine ⟨⟨hf, hg⟩, fun x hx ↦ ?_⟩
  rw [compositeObj_domainErealRegularizer_eq]
  · simp only [continuousEnergy_def, Q, gFun, map_add, add_apply, inner_add_right]
    ring
  · exact hx

/-- Concave-approximation mean field splitting: taking `f(x) = continuousEnergy (P + 1 ⊗ₖ M) u x`
and `g(x) = ∑ x log x + δ_X(x)` satisfies `IsGFWAssumptions` with `Lf = 0` and `σg = 1` whenever
`-(P + 1 ⊗ₖ M)` is positive semidefinite, matching
`E(x) + (1 / 2) * ⟪x, (1 ⊗ₖ M) x⟫ + xᵀ log x` on `crfSimplex V S`. -/
theorem convergentMF2_assumptions [Nonempty (V → S)]
    {P : Matrix (V × S) (V × S) ℝ} {M : Matrix S S ℝ} (u : EuclideanSpace ℝ (V × S))
    (hP_symm : P.IsSymm) (hM_symm : M.IsSymm)
    (hconc : (-(P + (1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef) :
    let Q : Matrix (V × S) (V × S) ℝ := P + (1 : Matrix V V ℝ) ⊗ₖ M
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 1
      (continuousEnergy Q u) (energyGrad Q u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1)
        (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy Q u)
          (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1)
            (crfSimplex V S)) x =
          continuousEnergy P u x +
            (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M) x⟫ +
            entropyRegPotential 1 x := by
  intro Q
  have hI_M_symm : ((1 : Matrix V V ℝ) ⊗ₖ M).IsSymm := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply, eq_comm,
      hM_symm.apply s t]
  refine ⟨⟨isSemiConcaveAssumption_zero_of_neg_posSemidef (hP_symm.add hI_M_symm) hconc u,
    isStrongConvexRegAssumption_entropyRegPotential zero_le_one⟩, fun x hx ↦ ?_⟩
  rw [compositeObj_domainErealRegularizer_eq]
  · simp only [continuousEnergy_def, Q, map_add, add_apply, inner_add_right]
    ring
  · exact hx

end MeanFieldAndCCCP

end Papers.arxiv_2110_14759

end
