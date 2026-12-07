module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amélie Lambert, "A tight compact
   quadratically constrained convex relaxation of the Optimal Power Flow problem",
   arXiv:2105.00453v1, https://arxiv.org/abs/2105.00453. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2105_00453.Defs

import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 2–3: Compact Convexification, Equivalent Family, and McCormick Relaxation

Formalizes Sections 2 and 3 of Amélie Lambert, *A tight compact quadratically constrained convex
relaxation of the Optimal Power Flow problem* (`arXiv:2105.00453v1`), inside
`namespace Papers.arxiv_2105_00453`:

1. **Objective and quadratic-form convexity**: convexity of `opfObjective` under `∀ i, 0 ≤ C_{i,i}`,
   existence of convexifying parameters `(φ = 0, γ' ≥ 0)`, and joint convexity of `paramObj φ γ'`
   when `∑ φ_r A_r + diag(γ') ⪰ 0`.
2. **Hammer–Rubin eigenvalue shift**: `A_r - λ_{min}(A_r) I ⪰ 0`, `-A_r - λ_{min}(-A_r) I ⪰ 0`,
   and convexity of `compactIneqOne` and `compactIneqTwo`.
3. **Exact reformulation `(OPF) ↔ (OPF_{φ,γ})`**: equivalence of feasible sets and optimal values
   `opfFamilyOptVal φ γ' = opfOptVal`.
4. **McCormick relaxation `(\overline{OPF}_{φ,γ'})`**: convexity and closedness of the McCormick
   envelope `InOPFMcCormick` and the full relaxed feasible set, validity for `(OPF)`-feasible
   solutions, and `relaxedOPFOptVal φ γ' ≤ bestRelaxOptVal ≤ opfOptVal`.

## Source correspondence

- Section 2 (`CompactRelaxationsOfOPF.tex:234-296`): `quadMat_sub_lambdaMinPos_posSemidef`,
  `neg_quadMat_sub_lambdaMinNeg_posSemidef`, `convexOn_compactIneqOne`, `convexOn_compactIneqTwo`.
- Section 3 (`CompactRelaxationsOfOPF.tex:301-361`): `convexOn_opfObjective`, `convexOn_paramObj`,
  `isBestRelaxParamFeasible_zero`, `isOPFFamilyFeasible_iff_isOPFFeasible`,
  `opfFamilyOptVal_eq_opfOptVal`, `convex_inOPFMcCormick`, `isClosed_inOPFMcCormick`,
  `convex_isRelaxedOPFFeasible`, `isClosed_isRelaxedOPFFeasible`,
  `relaxedOPFOptVal_le_opfOptVal`, `bestRelaxOptVal_le_opfOptVal`.

## Formalization Notes

None for Sections 2–3 (`A_r` is used throughout in the quadratic-form convention
`⟨A_r, x xᵀ⟩ = xᵀ A_r x` matching `CompactRelaxationsOfOPF.tex:264-265, 305`).
-/

public section

open Matrix PaperLib

namespace Papers.arxiv_2105_00453

section ConvexityTools

private lemma convexOn_quadForm_of_posSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ Matrix.symmTraceInner M (Matrix.vecMulVec x x)) := by
  have hS : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [symmTraceInner_vecMulVec hS, smul_eq_mul]
  have hxy : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    calc y ⬝ᵥ (M *ᵥ x) = (y ᵥ* M) ⬝ᵥ x := by rw [← Matrix.dotProduct_mulVec]
      _ = (Mᵀ *ᵥ y) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
      _ = (M *ᵥ y) ⬝ᵥ x := by rw [hS.eq]
      _ = x ⬝ᵥ (M *ᵥ y) := dotProduct_comm _ _
  have hid : (a • x + b • y) ⬝ᵥ (M *ᵥ (a • x + b • y)) =
      a * (x ⬝ᵥ (M *ᵥ x)) + b * (y ⬝ᵥ (M *ᵥ y)) -
        a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by
    have hdiff : (a • x + b • y) ⬝ᵥ (M *ᵥ (a • x + b • y)) -
        (a * (x ⬝ᵥ (M *ᵥ x)) + b * (y ⬝ᵥ (M *ᵥ y)) -
          a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y)))) =
        a * (a + b - 1) * (x ⬝ᵥ (M *ᵥ x)) + b * (a + b - 1) * (y ⬝ᵥ (M *ᵥ y)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hxy]
      ring
    simp only [hab, sub_self, mul_zero, zero_mul, add_zero] at hdiff
    linarith
  have hpsd : 0 ≤ (x - y) ⬝ᵥ (M *ᵥ (x - y)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (x - y)
  have hnn : 0 ≤ a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by positivity
  linarith

private lemma convexOn_linearFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (a : ℝ) x, f (a • x) = a * f x) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  rw [hf_add, hf_smul, hf_smul, smul_eq_mul, smul_eq_mul]

private lemma convexOn_constFun {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) :
    ConvexOn ℝ Set.univ (fun _ : E ↦ c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]

end ConvexityTools

section ObjectiveAndParams

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

omit [Fintype Nd] in
/-- Convexity of the separable quadratic generation cost `h(p)` when `∀ i, 0 ≤ C_{i,i}`. -/
theorem OPFProblem.convexOn_opfObjective (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    ConvexOn ℝ Set.univ P.opfObjective := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [OPFProblem.opfObjective_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : (a * p₁ i + b * p₂ i) ^ 2 =
      (a + b) * (a * p₁ i ^ 2 + b * p₂ i ^ 2) - a * b * (p₁ i - p₂ i) ^ 2 := by ring
  rw [hsq, hab, one_mul]
  have hnonneg : 0 ≤ P.costQuad i * (a * b * (p₁ i - p₂ i) ^ 2) :=
    mul_nonneg (hC i) (by positivity)
  have hlin : (a + b) * (P.costLin i * (a * p₁ i + b * p₂ i)) =
      a * (P.costLin i * p₁ i) + b * (P.costLin i * p₂ i) := by
    rw [hab, one_mul]; ring
  nlinarith [hC i]

/-- Explicit parameter choice `(φ = 0, γ' ≥ 0)` always satisfies the PSD convexity condition
(`CompactRelaxationsOfOPF.tex:317`). -/
theorem OPFProblem.isBestRelaxParamFeasible_zero (P : OPFProblem Ng Nd)
    {γ' : XVar Ng Nd → ℝ} (hγ : ∀ k : XVar Ng Nd, 0 ≤ γ' k) :
    P.IsBestRelaxParamFeasible 0 γ' := by
  classical
  rw [P.isBestRelaxParamFeasible_iff]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, diagMatrix_eq_diagonal]
  exact Matrix.PosSemidef.diagonal hγ

/-- There always exist parameters `(φ, γ')` satisfying `IsBestRelaxParamFeasible`
(`CompactRelaxationsOfOPF.tex:317`). -/
theorem OPFProblem.exists_isBestRelaxParamFeasible (P : OPFProblem Ng Nd) :
    ∃ φ γ', P.IsBestRelaxParamFeasible φ γ' :=
  ⟨0, 0, P.isBestRelaxParamFeasible_zero fun _ ↦ le_rfl⟩

/-- Joint convexity of the parameterized objective `h_{φ,γ'}(x, y, z)` when `∀ i, 0 ≤ C_{i,i}`
and `∑ φ_r A_r + diag(γ') ⪰ 0` (`CompactRelaxationsOfOPF.tex:317, 366, 371`). -/
theorem OPFProblem.convexOn_paramObj (P : OPFProblem Ng Nd)
    {φ : Constr Ng Nd → ℝ} {γ' : XVar Ng Nd → ℝ}
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (hparam : P.IsBestRelaxParamFeasible φ γ') :
    ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        P.paramObj φ γ' p.1 p.2.1 p.2.2) := by
  rw [OPFProblem.isBestRelaxParamFeasible_iff] at hparam
  have h1 : ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        P.opfObjective (p.2.1 ∘ Sum.inl)) :=
    ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ (P.convexOn_opfObjective hC).2
      (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have h2 : ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        Matrix.symmTraceInner (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ')
          (Matrix.vecMulVec p.1 p.1)) :=
    ⟨convex_univ, fun p _ q _ a b ha hb hab ↦
      (convexOn_quadForm_of_posSemidef hparam).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have h3 : ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ p.2.1) - γ' ⬝ᵥ p.2.2) :=
    convexOn_linearFun _
      (fun p q ↦ by
        simp only [Prod.snd_add, Prod.fst_add, dotProduct_add, mul_add, Finset.sum_add_distrib]
        ring)
      (fun a p ↦ by
        simp only [Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul, mul_sub,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h4 : ConvexOn ℝ Set.univ
      (fun _ : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        -(∑ r : Constr Ng Nd, φ r * P.rhsVal r)) :=
    convexOn_constFun _
  have hsum := ((h1.add h2).add h3).add h4
  refine hsum.congr fun p _ ↦ ?_
  simp only [Pi.add_apply, OPFProblem.paramObj_def, mul_sub, Finset.sum_sub_distrib]
  ring

end ObjectiveAndParams

section HammerRubin

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

private lemma symm_diagMatrix {ι : Type*} (d : ι → ℝ) : (diagMatrix d).IsSymm := by
  classical
  rw [diagMatrix_eq_diagonal]
  exact Matrix.isSymm_diagonal d

private lemma diagMatrix_const_eq_smul_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    diagMatrix (fun _ : ι ↦ c) = c • (1 : Matrix ι ι ℝ) := by
  rw [diagMatrix_eq_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Hammer–Rubin PSD shift: `A_r - diag(λ_{min}(A_r)) ⪰ 0` (`CompactRelaxationsOfOPF.tex:264`). -/
theorem OPFProblem.quadMat_sub_lambdaMinPos_posSemidef (P : OPFProblem Ng Nd)
    (r : Constr Ng Nd) :
    (P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinPos r)).PosSemidef := by
  classical
  rw [diagMatrix_const_eq_smul_one]
  have hS : (P.quadMat r - P.lambdaMinPos r • (1 : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ)).IsSymm :=
    (P.isSymm_quadMat r).sub ((Matrix.isSymm_one).smul _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS)
    fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, P.lambdaMinPos_eq]
  exact sub_nonneg.mpr ((P.isHermitian_quadMat r).minEigenvalue_mul_dotProduct_le x)

/-- Negated Hammer–Rubin PSD shift: `-A_r - diag(λ_{min}(-A_r)) ⪰ 0`
(`CompactRelaxationsOfOPF.tex:264`). -/
theorem OPFProblem.neg_quadMat_sub_lambdaMinNeg_posSemidef (P : OPFProblem Ng Nd)
    (r : Constr Ng Nd) :
    (-P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinNeg r)).PosSemidef := by
  classical
  rw [diagMatrix_const_eq_smul_one]
  have hS :
      (-P.quadMat r - P.lambdaMinNeg r • (1 : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ)).IsSymm :=
    (P.isSymm_quadMat r).neg.sub ((Matrix.isSymm_one).smul _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS)
    fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, P.lambdaMinNeg_eq]
  exact sub_nonneg.mpr ((P.isHermitian_quadMat r).neg.minEigenvalue_mul_dotProduct_le x)

private lemma compactIneqOne_rewrite (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.compactIneqOne r x y z =
      Matrix.symmTraceInner (P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinPos r))
        (Matrix.vecMulVec x x) +
      (P.linVec r ⬝ᵥ y + P.lambdaMinPos r * ∑ k : XVar Ng Nd, z k) - P.rhsVal r := by
  classical
  rw [OPFProblem.compactIneqOne_def, diagMatrix_const_eq_smul_one, Matrix.symmTraceInner_sub_left,
    Matrix.symmTraceInner_smul_left, symmTraceInner_vecMulVec Matrix.isSymm_one,
    Matrix.one_mulVec, quadPairDiff_def, Finset.sum_sub_distrib, mul_sub]
  have hsq : x ⬝ᵥ x = ∑ k : XVar Ng Nd, x k ^ 2 := by
    simp only [dotProduct, sq]
  rw [hsq]
  ring

private lemma compactIneqTwo_rewrite (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.compactIneqTwo r x y z =
      Matrix.symmTraceInner (-P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinNeg r))
        (Matrix.vecMulVec x x) +
      (-(P.linVec r ⬝ᵥ y) + P.lambdaMinNeg r * ∑ k : XVar Ng Nd, z k) + P.rhsVal r := by
  classical
  rw [OPFProblem.compactIneqTwo_def, diagMatrix_const_eq_smul_one, Matrix.symmTraceInner_sub_left,
    Matrix.symmTraceInner_smul_left, symmTraceInner_vecMulVec Matrix.isSymm_one,
    Matrix.one_mulVec, quadPairDiff_def, Finset.sum_sub_distrib, mul_sub]
  have hsq : x ⬝ᵥ x = ∑ k : XVar Ng Nd, x k ^ 2 := by
    simp only [dotProduct, sq]
  rw [hsq]
  ring

/-- Convexity of the first Hammer–Rubin constraint function `compactIneqOne r` in `(x, y, z)`
(`CompactRelaxationsOfOPF.tex:264-276, 326`). -/
theorem OPFProblem.convexOn_compactIneqOne (P : OPFProblem Ng Nd) (r : Constr Ng Nd) :
    ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        P.compactIneqOne r p.1 p.2.1 p.2.2) := by
  have hq : ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        Matrix.symmTraceInner (P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinPos r))
          (Matrix.vecMulVec p.1 p.1)) :=
    ⟨convex_univ, fun p _ q _ a b ha hb hab ↦
      (convexOn_quadForm_of_posSemidef (P.quadMat_sub_lambdaMinPos_posSemidef r)).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hl : ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        P.linVec r ⬝ᵥ p.2.1 + P.lambdaMinPos r * ∑ k : XVar Ng Nd, p.2.2 k) :=
    convexOn_linearFun _
      (fun p q ↦ by
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, dotProduct_add,
          Finset.sum_add_distrib, mul_add]
        ring)
      (fun a p ↦ by
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
          ← Finset.mul_sum]
        ring)
  have hc : ConvexOn ℝ Set.univ
      (fun _ : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ -P.rhsVal r) :=
    convexOn_constFun _
  exact ((hq.add hl).add hc).congr fun p _ ↦ by
    simp only [Pi.add_apply, compactIneqOne_rewrite]; ring

/-- Convexity of the second Hammer–Rubin constraint function `compactIneqTwo r` in `(x, y, z)`
(`CompactRelaxationsOfOPF.tex:264-276, 327`). -/
theorem OPFProblem.convexOn_compactIneqTwo (P : OPFProblem Ng Nd) (r : Constr Ng Nd) :
    ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        P.compactIneqTwo r p.1 p.2.1 p.2.2) := by
  have hq : ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        Matrix.symmTraceInner (-P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinNeg r))
          (Matrix.vecMulVec p.1 p.1)) :=
    ⟨convex_univ, fun p _ q _ a b ha hb hab ↦
      (convexOn_quadForm_of_posSemidef (P.neg_quadMat_sub_lambdaMinNeg_posSemidef r)).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hl : ConvexOn ℝ Set.univ
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
        -(P.linVec r ⬝ᵥ p.2.1) + P.lambdaMinNeg r * ∑ k : XVar Ng Nd, p.2.2 k) :=
    convexOn_linearFun _
      (fun p q ↦ by
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, dotProduct_add,
          Finset.sum_add_distrib, mul_add]
        ring)
      (fun a p ↦ by
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
          ← Finset.mul_sum]
        ring)
  have hc : ConvexOn ℝ Set.univ
      (fun _ : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ P.rhsVal r) :=
    convexOn_constFun _
  exact ((hq.add hl).add hc).congr fun p _ ↦ by
    simp only [Pi.add_apply, compactIneqTwo_rewrite]

end HammerRubin

section FamilyEquivalence

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- When `z_k = x_k^2`, the two Hammer–Rubin inequalities (28)–(29) equal
`⟨A_r, x xᵀ⟩ + a_rᵀ y = b_r`. -/
theorem OPFProblem.compactIneqPair_iff_eq_of_sq (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    {x : XVar Ng Nd → ℝ} {y : YVar Ng → ℝ} {z : XVar Ng Nd → ℝ} (hz : ∀ k, z k = x k ^ 2) :
    (P.compactIneqOne r x y z ≤ 0 ∧ P.compactIneqTwo r x y z ≤ 0) ↔
      Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
        P.linVec r ⬝ᵥ y = P.rhsVal r := by
  have hzfun : z = fun k ↦ x k ^ 2 := funext hz
  rw [OPFProblem.compactIneqOne_def, OPFProblem.compactIneqTwo_def, hzfun, quadPairDiff_self_sq,
    Matrix.symmTraceInner_neg_left]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

/-- Exact feasibility equivalence between `(OPF_{φ,γ})` and `(OPF)`
(`CompactRelaxationsOfOPF.tex:333`). -/
theorem OPFProblem.isOPFFamilyFeasible_iff_isOPFFeasible (P : OPFProblem Ng Nd)
    (x : XVar Ng Nd → ℝ) (y : YVar Ng → ℝ) (z : XVar Ng Nd → ℝ) :
    P.IsOPFFamilyFeasible x y z ↔
      P.IsOPFFeasible (x ∘ Sum.inl) (x ∘ Sum.inr) (y ∘ Sum.inl) (y ∘ Sum.inr) ∧
      ∀ k : XVar Ng Nd, z k = x k ^ 2 := by
  have hx : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    ext (_ | _) <;> rfl
  have hy : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by
    ext (_ | _) <;> rfl
  rw [OPFProblem.isOPFFamilyFeasible_iff, OPFProblem.isOPFFeasible_iff]
  constructor
  · rintro ⟨hp, hq, hz, hv, hineq⟩
    have hcomp : ∀ r : Constr Ng Nd,
        Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
          P.linVec r ⬝ᵥ y = P.rhsVal r :=
      fun r ↦ (P.compactIneqPair_iff_eq_of_sq r hz).mp (hineq r)
    rw [← hx, ← hy] at hcomp
    obtain ⟨h1, h2, h3, h4⟩ := (P.compactEq_iff_powerBalance _ _ _ _).mp hcomp
    refine ⟨⟨h1, h2, h3, h4, fun b ↦ ?_, hp, hq⟩, hz⟩
    have hvb := hv b
    rw [hz (Sum.inl b), hz (Sum.inr b)] at hvb
    exact hvb
  · rintro ⟨⟨h1, h2, h3, h4, hv, hp, hq⟩, hz⟩
    have hcomp := (P.compactEq_iff_powerBalance (x ∘ Sum.inl) (x ∘ Sum.inr)
      (y ∘ Sum.inl) (y ∘ Sum.inr)).mpr ⟨h1, h2, h3, h4⟩
    rw [hx, hy] at hcomp
    refine ⟨hp, hq, hz, fun b ↦ ?_, fun r ↦ (P.compactIneqPair_iff_eq_of_sq r hz).mpr (hcomp r)⟩
    rw [hz (Sum.inl b), hz (Sum.inr b)]
    exact hv b

/-- Exact objective equality `h_{φ,γ'}(x, y, z) = h(p)` on `(OPF_{φ,γ})`-feasible solutions
(`CompactRelaxationsOfOPF.tex:333`). -/
theorem OPFProblem.paramObj_eq_opfObjective_of_isOPFFamilyFeasible (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' : XVar Ng Nd → ℝ)
    {x : XVar Ng Nd → ℝ} {y : YVar Ng → ℝ} {z : XVar Ng Nd → ℝ}
    (hf : P.IsOPFFamilyFeasible x y z) :
    P.paramObj φ γ' x y z = P.opfObjective (y ∘ Sum.inl) := by
  classical
  have hpair := (P.isOPFFamilyFeasible_iff_isOPFFeasible x y z).mp hf
  rw [OPFProblem.isOPFFamilyFeasible_iff] at hf
  have hcomp : ∀ r : Constr Ng Nd,
      Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
        P.linVec r ⬝ᵥ y = P.rhsVal r :=
    fun r ↦ (P.compactIneqPair_iff_eq_of_sq r hpair.2).mp (hf.2.2.2.2 r)
  rw [OPFProblem.paramObj_def, diagMatrix_eq_diagonal, Matrix.symmTraceInner_add_left,
    Matrix.symmTraceInner_sum_left, symmTraceInner_vecMulVec (Matrix.isSymm_diagonal _)]
  simp only [Matrix.symmTraceInner_smul_left]
  have hdiag : x ⬝ᵥ (Matrix.diagonal γ' *ᵥ x) - γ' ⬝ᵥ z = 0 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hpair.2 k]
    ring
  have hsum : ∑ r : Constr Ng Nd,
      (φ r * Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
        φ r * (P.linVec r ⬝ᵥ y - P.rhsVal r)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr : Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
        (P.linVec r ⬝ᵥ y - P.rhsVal r) = 0 := by linarith [hcomp r]
    calc φ r * Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
          φ r * (P.linVec r ⬝ᵥ y - P.rhsVal r)
        = φ r * (Matrix.symmTraceInner (P.quadMat r) (Matrix.vecMulVec x x) +
            (P.linVec r ⬝ᵥ y - P.rhsVal r)) := by ring
      _ = 0 := by rw [hr, mul_zero]
  rw [Finset.sum_add_distrib] at hsum
  linarith [hdiag, hsum]

/-- Optimal value equivalence `v(OPF_{φ,γ'}) = v(OPF)` for every parameter choice `(φ, γ')`
(`CompactRelaxationsOfOPF.tex:333`). -/
theorem OPFProblem.opfFamilyOptVal_eq_opfOptVal (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' : XVar Ng Nd → ℝ) :
    P.opfFamilyOptVal φ γ' = P.opfOptVal := by
  rw [OPFProblem.opfFamilyOptVal_def, OPFProblem.opfOptVal_def]
  congr 2
  ext r
  constructor
  · rintro ⟨x, y, z, hf, rfl⟩
    have hpair := (P.isOPFFamilyFeasible_iff_isOPFFeasible x y z).mp hf
    exact ⟨x ∘ Sum.inl, x ∘ Sum.inr, y ∘ Sum.inl, y ∘ Sum.inr, hpair.1,
      (P.paramObj_eq_opfObjective_of_isOPFFamilyFeasible φ γ' hf).symm⟩
  · rintro ⟨e, f, p, q, hf, rfl⟩
    let x : XVar Ng Nd → ℝ := Sum.elim e f
    let y : YVar Ng → ℝ := Sum.elim p q
    let z : XVar Ng Nd → ℝ := fun k ↦ x k ^ 2
    have hfam : P.IsOPFFamilyFeasible x y z :=
      (P.isOPFFamilyFeasible_iff_isOPFFeasible x y z).mpr ⟨hf, fun _ ↦ rfl⟩
    refine ⟨x, y, z, hfam, ?_⟩
    exact P.paramObj_eq_opfObjective_of_isOPFFamilyFeasible φ γ' hfam

end FamilyEquivalence

section McCormickRelaxation

private lemma convex_Icc_combo {lo hi x y a b : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi := by
  have hlo : a * lo + b * lo = lo := by rw [← add_mul, hab, one_mul]
  have hhi : a * hi + b * hi = hi := by rw [← add_mul, hab, one_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb],
    by linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]⟩

section McCormickNoFintypeRel

variable {Ng Nd : Type*}

/-- Convexity of the McCormick convex envelope set `D` (`CompactRelaxationsOfOPF.tex:343-346`). -/
theorem OPFProblem.convex_inOPFMcCormick (P : OPFProblem Ng Nd) :
    Convex ℝ {p : (XVar Ng Nd → ℝ) × (XVar Ng Nd → ℝ) | P.InOPFMcCormick p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, OPFProblem.inOPFMcCormick_iff] at hp hq ⊢
  intro k
  rw [Optimization.isQuadEnvelope_iff]
  have hpk := (Optimization.isQuadEnvelope_iff _ _ _ _).mp (hp k)
  have hqk := (Optimization.isQuadEnvelope_iff _ _ _ _).mp (hq k)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · have hquad : (a * p.1 k + b * q.1 k) ^ 2 =
        (a + b) * (a * p.1 k ^ 2 + b * q.1 k ^ 2) - a * b * (p.1 k - q.1 k) ^ 2 := by ring
    rw [hquad, hab, one_mul]
    have hcomb : a * p.1 k ^ 2 + b * q.1 k ^ 2 ≤ a * p.2 k + b * q.2 k :=
      add_le_add (mul_le_mul_of_nonneg_left hpk.1 ha) (mul_le_mul_of_nonneg_left hqk.1 hb)
    have hnn : 0 ≤ a * b * (p.1 k - q.1 k) ^ 2 := by positivity
    linarith
  · have hcomb : a * p.2 k + b * q.2 k ≤
        a * ((P.mcLower k + P.mcUpper k) * p.1 k - P.mcLower k * P.mcUpper k) +
          b * ((P.mcLower k + P.mcUpper k) * q.1 k - P.mcLower k * P.mcUpper k) :=
      add_le_add (mul_le_mul_of_nonneg_left hpk.2 ha) (mul_le_mul_of_nonneg_left hqk.2 hb)
    have hrhs : a * ((P.mcLower k + P.mcUpper k) * p.1 k - P.mcLower k * P.mcUpper k) +
          b * ((P.mcLower k + P.mcUpper k) * q.1 k - P.mcLower k * P.mcUpper k) =
        (P.mcLower k + P.mcUpper k) * (a * p.1 k + b * q.1 k) -
          (a + b) * (P.mcLower k * P.mcUpper k) := by ring
    rw [hrhs, hab, one_mul] at hcomb
    exact hcomb

/-- Closedness of the McCormick convex envelope set `D` in `ℝ^{2n} × ℝ^{2n}`. -/
theorem OPFProblem.isClosed_inOPFMcCormick (P : OPFProblem Ng Nd) :
    IsClosed {p : (XVar Ng Nd → ℝ) × (XVar Ng Nd → ℝ) | P.InOPFMcCormick p.1 p.2} := by
  have heq : {p : (XVar Ng Nd → ℝ) × (XVar Ng Nd → ℝ) | P.InOPFMcCormick p.1 p.2} =
      ⋂ k : XVar Ng Nd,
        {p | p.1 k ^ 2 ≤ p.2 k} ∩
          {p | p.2 k ≤ (P.mcLower k + P.mcUpper k) * p.1 k - P.mcLower k * P.mcUpper k} := by
    ext p
    simp [OPFProblem.inOPFMcCormick_iff, Optimization.isQuadEnvelope_iff]
  rw [heq]
  refine isClosed_iInter fun k ↦ IsClosed.inter ?_ ?_
  · exact isClosed_le (((continuous_apply k).comp continuous_fst).pow 2)
      ((continuous_apply k).comp continuous_snd)
  · exact isClosed_le ((continuous_apply k).comp continuous_snd)
      ((continuous_const.mul ((continuous_apply k).comp continuous_fst)).sub continuous_const)

/-- Any `(x, z)` with `z = x^2` and `x_{inl b}^2 + x_{inr b}^2 ≤ v̄_b` belongs to `D`
(`CompactRelaxationsOfOPF.tex:333-346`). -/
theorem OPFProblem.inOPFMcCormick_of_sq_le_vMax (P : OPFProblem Ng Nd)
    {x z : XVar Ng Nd → ℝ} (hz : ∀ k : XVar Ng Nd, z k = x k ^ 2)
    (hv : ∀ b : Bus Ng Nd, x (Sum.inl b) ^ 2 + x (Sum.inr b) ^ 2 ≤ P.vMax b) :
    P.InOPFMcCormick x z := by
  rw [OPFProblem.inOPFMcCormick_iff]
  intro k
  rw [hz k]
  refine Optimization.isQuadEnvelope_self ⟨?_, ?_⟩
  · cases k with
    | inl b =>
      have hsq : x (Sum.inl b) ^ 2 ≤ P.vMax b := by linarith [hv b, sq_nonneg (x (Sum.inr b))]
      rw [OPFProblem.mcLower_def]
      exact neg_le_of_neg_le (le_trans (neg_le_abs _) (Real.abs_le_sqrt hsq))
    | inr b =>
      have hsq : x (Sum.inr b) ^ 2 ≤ P.vMax b := by linarith [hv b, sq_nonneg (x (Sum.inl b))]
      rw [OPFProblem.mcLower_def]
      exact neg_le_of_neg_le (le_trans (neg_le_abs _) (Real.abs_le_sqrt hsq))
  · cases k with
    | inl b =>
      have hsq : x (Sum.inl b) ^ 2 ≤ P.vMax b := by linarith [hv b, sq_nonneg (x (Sum.inr b))]
      rw [OPFProblem.mcUpper_def]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)
    | inr b =>
      have hsq : x (Sum.inr b) ^ 2 ≤ P.vMax b := by linarith [hv b, sq_nonneg (x (Sum.inl b))]
      rw [OPFProblem.mcUpper_def]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)

end McCormickNoFintypeRel

section WithNonemptyBusRel

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- Every feasible solution of `(OPF_{φ,γ})` is feasible for the McCormick relaxation
`(\overline{OPF}_{φ,γ'})`. -/
theorem OPFProblem.isRelaxedOPFFeasible_of_isOPFFamilyFeasible (P : OPFProblem Ng Nd)
    {x : XVar Ng Nd → ℝ} {y : YVar Ng → ℝ} {z : XVar Ng Nd → ℝ}
    (hf : P.IsOPFFamilyFeasible x y z) :
    P.IsRelaxedOPFFeasible x y z := by
  rw [OPFProblem.isOPFFamilyFeasible_iff] at hf
  rw [OPFProblem.isRelaxedOPFFeasible_iff]
  refine ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2, P.inOPFMcCormick_of_sq_le_vMax hf.2.2.1 fun b ↦ ?_⟩
  have hvb := (hf.2.2.2.1 b).2
  rw [hf.2.2.1 (Sum.inl b), hf.2.2.1 (Sum.inr b)] at hvb
  exact hvb

/-- Every `(OPF)`-feasible solution `(e, f, p, q)` lifts to a feasible solution of
`(\overline{OPF}_{φ,γ'})` with the same objective value. -/
theorem OPFProblem.isRelaxedOPFFeasible_of_isOPFFeasible (P : OPFProblem Ng Nd)
    {e f : Bus Ng Nd → ℝ} {p q : Ng → ℝ} (hf : P.IsOPFFeasible e f p q) :
    P.IsRelaxedOPFFeasible (Sum.elim e f) (Sum.elim p q) (fun k ↦ Sum.elim e f k ^ 2) :=
  P.isRelaxedOPFFeasible_of_isOPFFamilyFeasible
    ((P.isOPFFamilyFeasible_iff_isOPFFeasible _ _ _).mpr ⟨hf, fun _ ↦ rfl⟩)

/-- Convexity of the feasible region of `(\overline{OPF}_{φ,γ'})`
(`CompactRelaxationsOfOPF.tex:349-360`). -/
theorem OPFProblem.convex_isRelaxedOPFFeasible (P : OPFProblem Ng Nd) :
    Convex ℝ
      {p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) |
        P.IsRelaxedOPFFeasible p.1 p.2.1 p.2.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, OPFProblem.isRelaxedOPFFeasible_iff] at hp hq ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun b' ↦ ?_, fun r ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [Prod.smul_snd, Prod.smul_fst, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact convex_Icc_combo (hp.1 i) (hq.1 i) ha hb hab
  · simp only [Prod.smul_snd, Prod.smul_fst, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact convex_Icc_combo (hp.2.1 i) (hq.2.1 i) ha hb hab
  · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : a * p.2.2 (Sum.inl b') + b * q.2.2 (Sum.inl b') +
        (a * p.2.2 (Sum.inr b') + b * q.2.2 (Sum.inr b')) =
        a * (p.2.2 (Sum.inl b') + p.2.2 (Sum.inr b')) +
          b * (q.2.2 (Sum.inl b') + q.2.2 (Sum.inr b')) := by ring
    rw [hsum]
    exact convex_Icc_combo (hp.2.2.1 b') (hq.2.2.1 b') ha hb hab
  · exact le_trans ((P.convexOn_compactIneqOne r).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab)
      (by simp only [smul_eq_mul]; nlinarith [(hp.2.2.2.1 r).1, (hq.2.2.2.1 r).1])
  · exact le_trans ((P.convexOn_compactIneqTwo r).2 (Set.mem_univ p) (Set.mem_univ q) ha hb hab)
      (by simp only [smul_eq_mul]; nlinarith [(hp.2.2.2.1 r).2, (hq.2.2.2.1 r).2])
  · exact P.convex_inOPFMcCormick (x := (p.1, p.2.2)) (y := (q.1, q.2.2))
      (Set.mem_ofPred_eq.mpr hp.2.2.2.2) (Set.mem_ofPred_eq.mpr hq.2.2.2.2) ha hb hab

/-- Closedness of the feasible region of `(\overline{OPF}_{φ,γ'})`. -/
theorem OPFProblem.isClosed_isRelaxedOPFFeasible (P : OPFProblem Ng Nd) :
    IsClosed
      {p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) |
        P.IsRelaxedOPFFeasible p.1 p.2.1 p.2.2} := by
  have heq :
      {p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) |
        P.IsRelaxedOPFFeasible p.1 p.2.1 p.2.2} =
      (⋂ i : Ng, {p | P.pMin i ≤ p.2.1 (Sum.inl i)} ∩ {p | p.2.1 (Sum.inl i) ≤ P.pMax i}) ∩
      (⋂ i : Ng, {p | P.qMin i ≤ p.2.1 (Sum.inr i)} ∩ {p | p.2.1 (Sum.inr i) ≤ P.qMax i}) ∩
      (⋂ b : Bus Ng Nd,
        {p | P.vMin b ≤ p.2.2 (Sum.inl b) + p.2.2 (Sum.inr b)} ∩
        {p | p.2.2 (Sum.inl b) + p.2.2 (Sum.inr b) ≤ P.vMax b}) ∩
      (⋂ r : Constr Ng Nd,
        {p | P.compactIneqOne r p.1 p.2.1 p.2.2 ≤ 0} ∩
        {p | P.compactIneqTwo r p.1 p.2.1 p.2.2 ≤ 0}) ∩
      {p | P.InOPFMcCormick p.1 p.2.2} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      OPFProblem.isRelaxedOPFFeasible_iff]
    tauto
  rw [heq]
  have hc_x : Continuous (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ p.1) :=
    continuous_fst
  have hc_y : Continuous (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hc_z : Continuous (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hc_qd : Continuous
      (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦ quadPairDiff p.1 p.2.2) := by
    simp_rw [quadPairDiff_def]
    exact continuous_finsetSum _ fun k _ ↦
      (((continuous_apply k).comp hc_x).pow 2).sub ((continuous_apply k).comp hc_z)
  have hc_tr : ∀ M : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ, Continuous
      (fun x : XVar Ng Nd → ℝ ↦ Matrix.symmTraceInner M (Matrix.vecMulVec x x)) := fun M ↦ by
    simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.vecMulVec_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (((continuous_apply j).comp continuous_id).mul
        ((continuous_apply i).comp continuous_id))
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun i ↦ IsClosed.inter
      (isClosed_le continuous_const ((continuous_apply (Sum.inl i)).comp hc_y))
      (isClosed_le ((continuous_apply (Sum.inl i)).comp hc_y) continuous_const)
  · exact isClosed_iInter fun i ↦ IsClosed.inter
      (isClosed_le continuous_const ((continuous_apply (Sum.inr i)).comp hc_y))
      (isClosed_le ((continuous_apply (Sum.inr i)).comp hc_y) continuous_const)
  · exact isClosed_iInter fun b ↦ IsClosed.inter
      (isClosed_le continuous_const
        (((continuous_apply (Sum.inl b)).comp hc_z).add
          ((continuous_apply (Sum.inr b)).comp hc_z)))
      (isClosed_le
        (((continuous_apply (Sum.inl b)).comp hc_z).add
          ((continuous_apply (Sum.inr b)).comp hc_z))
        continuous_const)
  · refine isClosed_iInter fun r ↦ IsClosed.inter ?_ ?_
    · have hcont : Continuous
          (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
            P.compactIneqOne r p.1 p.2.1 p.2.2) := by
        simp only [OPFProblem.compactIneqOne_def, dotProduct]
        exact ((((hc_tr (P.quadMat r)).comp hc_x).add
          (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hc_y))).sub
          (continuous_const.mul hc_qd)).sub continuous_const
      exact isClosed_le hcont continuous_const
    · have hcont : Continuous
          (fun p : (XVar Ng Nd → ℝ) × (YVar Ng → ℝ) × (XVar Ng Nd → ℝ) ↦
            P.compactIneqTwo r p.1 p.2.1 p.2.2) := by
        simp only [OPFProblem.compactIneqTwo_def, dotProduct]
        exact ((((hc_tr (-P.quadMat r)).comp hc_x).sub
          (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hc_y))).sub
          (continuous_const.mul hc_qd)).add continuous_const
      exact isClosed_le hcont continuous_const
  · exact P.isClosed_inOPFMcCormick.preimage (hc_x.prodMk hc_z)

/-- Valid lower bound: `v(\overline{OPF}_{φ,γ'}) ≤ v(OPF)` for any `(φ, γ')`
(`CompactRelaxationsOfOPF.tex:349-360`). -/
theorem OPFProblem.relaxedOPFOptVal_le_opfOptVal (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (γ' : XVar Ng Nd → ℝ) :
    P.relaxedOPFOptVal φ γ' ≤ P.opfOptVal := by
  rw [OPFProblem.le_opfOptVal_iff]
  intro e f p q hf
  have hfam : P.IsOPFFamilyFeasible (Sum.elim e f) (Sum.elim p q) (fun k ↦ Sum.elim e f k ^ 2) :=
    (P.isOPFFamilyFeasible_iff_isOPFFeasible _ _ _).mpr ⟨hf, fun _ ↦ rfl⟩
  have hrel := P.isRelaxedOPFFeasible_of_isOPFFamilyFeasible hfam
  have hobj := P.paramObj_eq_opfObjective_of_isOPFFamilyFeasible φ γ' hfam
  simpa only [hobj, Function.comp_def, Sum.elim_inl] using
    P.relaxedOPFOptVal_le_of_feasible (φ := φ) (γ' := γ') hrel

/-- Valid lower bound for the supremum relaxation: `v(P) ≤ v(OPF)`. -/
theorem OPFProblem.bestRelaxOptVal_le_opfOptVal (P : OPFProblem Ng Nd) :
    P.bestRelaxOptVal ≤ P.opfOptVal :=
  OPFProblem.bestRelaxOptVal_le_iff.mpr fun φ γ' _ ↦ P.relaxedOPFOptVal_le_opfOptVal φ γ'

end WithNonemptyBusRel

end McCormickRelaxation

end Papers.arxiv_2105_00453
