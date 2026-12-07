module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushan He, Hongyuan Zha, Xiaojing Ye,
   "Influence Estimation and Maximization via Neural Mean-Field Dynamics", arXiv:2106.02608
   (v1), https://arxiv.org/abs/2106.02608. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02608.Defs
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Powerset
import TauCeti.Analysis.Matrix.Normed

/-!
# Continuous-Time Independent Cascade Jump Process and Moment ODEs

Formalization of Section 1.3 (`eq:x`), Section 2.1 (`thm:z_ode`, `eq:z_ode`, `eq:f`, `eq:F`),
and Appendix A.1 (`subsec:pf_z_ode`) of the paper.

## Main declarations

- `Papers.arxiv_2106_02608.cicGenerator_row_sum`,
  `Papers.arxiv_2106_02608.cicGenerator_isMarkovGenerator`: Conservative row-sum zero and
  canonical `Matrix.IsMarkovGenerator` property of `cicGenerator A`.
- `Papers.arxiv_2106_02608.stateProb_hasDerivAt`: Kolmogorov forward ODE
  `(stateProb A S)'(t) = (cicGenerator A)ᵀ *ᵥ stateProb A S t`.
- `Papers.arxiv_2106_02608.cic_conditional_intensity_hasDerivAt`: Right derivative at `τ = 0`
  of the semigroup conditional infection probability (`eq:lambda`, `eq:lambda_exp`), recovering
  `nodeInfectionRate A ξ i`.
- `Papers.arxiv_2106_02608.sum_stateProb_eq_one`,
  `Papers.arxiv_2106_02608.isProbDist_stateProb`: Conservation of total probability and
  canonical `ProbabilityTheory.IsProbDist` membership for `0 ≤ t`, yielding
  `nodeProb_nonneg` and `nodeProb_le_one` (`x_i(t) ∈ [0, 1]`).
- `Papers.arxiv_2106_02608.nodeProb_zero`, `Papers.arxiv_2106_02608.residualMoment_zero`,
  `Papers.arxiv_2106_02608.cicMomentResidual_zero`: Initial conditions `x_i(0) = χ_S(i)`,
  `e_I(0) = 0`, and combined state `(x(0), e(0)) = (χ_S, 0)`.
- `Papers.arxiv_2106_02608.nodeProb_hasDerivAt`: Exact marginal ODE
  `x_i'(t) = f(x(t); A)_i - ∑ j, A i j * e_{i,j}(t)`.
- `Papers.arxiv_2106_02608.subsetMoment_hasDerivAt`,
  `Papers.arxiv_2106_02608.residualMoment_hasDerivAt`,
  `Papers.arxiv_2106_02608.cicMomentResidual_hasDerivAt`: Exact Kolmogorov master-equation
  ODEs for subset moments `x_I(t)`, residual correlations `e_I'(t) = exactResidualDrift ...`,
  and the combined full state `z(t) = (x(t), e(t))` (`eq:z_ode`).
- `Papers.arxiv_2106_02608.paper_eq_F_counterexample`,
  `Papers.arxiv_2106_02608.paper_eq_F_counterexample_proper`: Standard-Lean-axioms
  counterexamples showing `exactResidualDrift ≠ paperResidualDrift` and `¬ HasDerivAt` for the
  literal printed `eq:F` right-hand side on both a 2-node directed edge (`I = Finset.univ`) and
  a strict proper subset `I ⊊ Finset.univ` with zero internal edges.
- `Papers.arxiv_2106_02608.jumpProcess_nonvacuity`: Concrete 3-node witness inhabiting
  `IsTransmissionMatrix A`, `2 ≤ I.card`, `nodeProb_hasDerivAt`, and
  `residualMoment_hasDerivAt`.

## Source correspondence

- Marginal probabilities `x(t) ∈ [0, 1]^n` and influence `σ`: `nmf_arxiv.tex` §1.3 (`eq:x`).
- Conditional infection intensity: `nmf_arxiv.tex` §2.1 (`eq:lambda`) and Appendix A.1
  (`eq:lambda_exp`).
- Jump process moment ODEs and initial values: `nmf_arxiv.tex` §2.1 (`thm:z_ode`, `eq:z_ode`,
  `eq:f`, `eq:F`) and Appendix A.1 (`subsec:pf_z_ode`).
- Source statement discrepancy on `eq:F`: `Papers/arxiv_2106_02608/README.md`
  (`## Formalization Notes`).
-/

namespace Papers.arxiv_2106_02608

open scoped Matrix

public section

section JumpProcess

variable {V : Type*} [Fintype V]

/-- Generator action on an arbitrary observable `φ : (V → Bool) → ℝ`:
`∑ η, cicGenerator A ξ η * φ η = ∑ i, nodeInfectionRate A ξ i * (φ (update ξ i true) - φ ξ)`. -/
theorem cicGenerator_sum_mul [DecidableEq V] (A : Matrix V V ℝ) (ξ : V → Bool)
    (φ : (V → Bool) → ℝ) :
    ∑ η : V → Bool, cicGenerator A ξ η * φ η =
      ∑ i : V, nodeInfectionRate A ξ i * (φ (Function.update ξ i true) - φ ξ) := by
  classical
  have hsum :
      (∑ η : V → Bool, cicGenerator A ξ η * φ η) =
        cicGenerator A ξ ξ * φ ξ +
          ∑ η ∈ Finset.univ.erase ξ, cicGenerator A ξ η * φ η := by
    convert (Finset.add_sum_erase Finset.univ (fun η ↦ cicGenerator A ξ η * φ η)
      (Finset.mem_univ ξ)).symm
  rw [hsum, cicGenerator_diag, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hoff :
      ∑ η ∈ Finset.univ.erase ξ, cicGenerator A ξ η * φ η =
        ∑ i : V,
          ∑ η ∈ Finset.univ.erase ξ,
            if ξ i = false ∧ η = Function.update ξ i true then
              nodeInfectionRate A ξ i * φ η
            else 0 := by
    calc ∑ η ∈ Finset.univ.erase ξ, cicGenerator A ξ η * φ η
        = ∑ η ∈ Finset.univ.erase ξ,
            ∑ i : V,
              if ξ i = false ∧ η = Function.update ξ i true then
                nodeInfectionRate A ξ i * φ η
              else 0 := by
          refine Finset.sum_congr rfl fun η hη ↦ ?_
          rw [cicGenerator_of_ne A (Finset.ne_of_mem_erase hη), Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hite : ∀ (dv₁ dv₂ : DecidableEq V)
              (d₁ : Decidable (ξ i = false ∧ η = @Function.update V (fun _ ↦ Bool) dv₁ ξ i true))
              (d₂ : Decidable (ξ i = false ∧ η = @Function.update V (fun _ ↦ Bool) dv₂ ξ i true)),
              (@ite ℝ _ d₁ (nodeInfectionRate A ξ i) 0) * φ η =
                @ite ℝ _ d₂ (nodeInfectionRate A ξ i * φ η) 0 := fun dv₁ dv₂ d₁ d₂ ↦ by
            cases Subsingleton.elim dv₁ dv₂
            cases Subsingleton.elim d₁ d₂
            by_cases hc : ξ i = false ∧ η = @Function.update V (fun _ ↦ Bool) dv₁ ξ i true <;>
              simp [hc]
          exact hite _ _ _ _
      _ = ∑ i : V,
            ∑ η ∈ Finset.univ.erase ξ,
              if ξ i = false ∧ η = Function.update ξ i true then
                nodeInfectionRate A ξ i * φ η
              else 0 := Finset.sum_comm
  rw [hoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hξi : ξ i = true
  · simp [hξi]
  · have hfalse : ξ i = false := Bool.eq_false_iff.mpr hξi
    have hne : Function.update ξ i true ≠ ξ := by
      intro heq
      have h1 : (Function.update ξ i true) i = ξ i := congrFun heq i
      simp [hfalse] at h1
    have hmem : Function.update ξ i true ∈ Finset.univ.erase ξ :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hsingle :
        (∑ η ∈ Finset.univ.erase ξ,
          if ξ i = false ∧ η = Function.update ξ i true then
            nodeInfectionRate A ξ i * φ η
          else 0) = nodeInfectionRate A ξ i * φ (Function.update ξ i true) := by
      simp [hfalse, Finset.sum_ite_eq', hmem]
    rw [hsingle]
    ring

/-- Every row of `cicGenerator A` sums to zero. -/
theorem cicGenerator_row_sum [DecidableEq V] (A : Matrix V V ℝ) (ξ : V → Bool) :
    ∑ η : V → Bool, cicGenerator A ξ η = 0 := by
  simpa using cicGenerator_sum_mul A ξ (fun _ ↦ 1)

/-- Under a nonnegative transmission matrix `A`, `cicGenerator A` is a canonical
`Matrix.IsMarkovGenerator`. -/
theorem cicGenerator_isMarkovGenerator [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsTransmissionMatrix A) : (cicGenerator A).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun ξ η hne ↦ ?_, cicGenerator_row_sum A⟩
  rw [cicGenerator_apply_of_ne A hne.symm]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact nodeInfectionRate_nonneg hA ξ i
  · exact le_rfl

/-- Kolmogorov forward ODE for the configuration probability distribution `stateProb A S`. -/
theorem stateProb_hasDerivAt [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) :
    HasDerivAt (fun s ↦ stateProb A S s) ((cicGenerator A)ᵀ.mulVec (stateProb A S t)) t := by
  let Q : Matrix (V → Bool) (V → Bool) ℝ := (cicGenerator A)ᵀ
  open scoped Matrix.Norms.Operator in
  let L : Matrix (V → Bool) (V → Bool) ℝ →L[ℝ] ((V → Bool) → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M.mulVec (initDist S)
        map_add' := fun M N ↦ Matrix.add_mulVec M N (initDist S)
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M (initDist S) }
      ‖initDist S‖
      fun M ↦ (Matrix.linfty_opNorm_mulVec M (initDist S)).trans_eq (mul_comm _ _)
  open scoped Matrix.Norms.Operator in
  have hexp :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Q)) (Q * NormedSpace.exp (t • Q)) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ L (NormedSpace.exp (s • Q)))
        (L (Q * NormedSpace.exp (t • Q))) t :=
    L.hasFDerivAt.comp_hasDerivAt t hexp
  have hfun : (fun s : ℝ ↦ L (NormedSpace.exp (s • Q))) = fun s ↦ stateProb A S s := by
    ext s ξ
    exact congrFun (stateProb_def A S s).symm ξ
  have hderiv :
      L (Q * NormedSpace.exp (t • Q)) = Q.mulVec (stateProb A S t) := by
    rw [stateProb_def A S t]
    change (Q * NormedSpace.exp (t • Q)).mulVec (initDist S) =
      Q.mulVec ((NormedSpace.exp (t • Q)).mulVec (initDist S))
    rw [Matrix.mulVec_mulVec]
  rw [hfun, hderiv] at hcomp
  exact hcomp

/-- Coordinatewise Kolmogorov forward ODE for `stateProb A S · ξ`. -/
theorem stateProb_apply_hasDerivAt [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ)
    (ξ : V → Bool) :
    HasDerivAt (fun s ↦ stateProb A S s ξ)
      (((cicGenerator A)ᵀ.mulVec (stateProb A S t)) ξ) t :=
  hasDerivAt_pi.mp (stateProb_hasDerivAt A S t) ξ

/-- Conditional infection intensity (`eq:lambda`, `eq:lambda_exp`): the derivative at `τ = 0`
of the semigroup conditional infection probability `((exp (τ • Q)) *ᵥ 1_{η i = true}) ξ`
equals `nodeInfectionRate A ξ i`. -/
theorem cic_conditional_intensity_hasDerivAt [DecidableEq V] (A : Matrix V V ℝ)
    (ξ : V → Bool) (i : V) :
    HasDerivAt
      (fun τ : ℝ ↦ ((NormedSpace.exp (τ • cicGenerator A)) *ᵥ
        (fun η : V → Bool ↦ if η i = true then (1 : ℝ) else 0)) ξ)
      (nodeInfectionRate A ξ i) 0 := by
  let Q : Matrix (V → Bool) (V → Bool) ℝ := cicGenerator A
  let φ : (V → Bool) → ℝ := fun η ↦ if η i = true then 1 else 0
  open scoped Matrix.Norms.Operator in
  let L : Matrix (V → Bool) (V → Bool) ℝ →L[ℝ] ((V → Bool) → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M.mulVec φ
        map_add' := fun M N ↦ Matrix.add_mulVec M N φ
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M φ }
      ‖φ‖
      fun M ↦ (Matrix.linfty_opNorm_mulVec M φ).trans_eq (mul_comm _ _)
  open scoped Matrix.Norms.Operator in
  have hexp :
      HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • Q))
        (Q * NormedSpace.exp ((0 : ℝ) • Q)) 0 :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q 0
  have hcomp :
      HasDerivAt (fun τ : ℝ ↦ (L (NormedSpace.exp (τ • Q))) ξ)
        ((L (Q * NormedSpace.exp ((0 : ℝ) • Q))) ξ) 0 :=
    hasDerivAt_pi.mp (L.hasFDerivAt.comp_hasDerivAt 0 hexp) ξ
  have hderiv : (L (Q * NormedSpace.exp ((0 : ℝ) • Q))) ξ = nodeInfectionRate A ξ i := by
    have hmul : (L (Q * NormedSpace.exp ((0 : ℝ) • Q))) ξ = (Q *ᵥ φ) ξ := by
      change ((Q * NormedSpace.exp ((0 : ℝ) • Q)) *ᵥ φ) ξ = (Q *ᵥ φ) ξ
      rw [zero_smul, NormedSpace.exp_zero, mul_one]
    rw [hmul]
    change ∑ η : V → Bool, cicGenerator A ξ η * φ η = nodeInfectionRate A ξ i
    rw [cicGenerator_sum_mul]
    by_cases hξi : ξ i = true
    · rw [nodeInfectionRate_of_true A hξi]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hupd : Function.update ξ k true i = true := by
        by_cases hki : i = k
        · subst hki; simp
        · simp [Function.update_of_ne hki, hξi]
      simp [φ, hupd, hξi]
    · have hfalse : ξ i = false := Bool.eq_false_iff.mpr hξi
      rw [Finset.sum_eq_single i]
      · simp [φ, hfalse]
      · intro k _ hki
        have hupd : Function.update ξ k true i = false := by
          simp [Function.update_of_ne (Ne.symm hki), hfalse]
        simp [φ, hupd, hfalse]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
  rw [hderiv] at hcomp
  exact hcomp

/-- The initial Dirac distribution `initDist S` is a canonical `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_initDist [DecidableEq V] (S : Finset V) :
    ProbabilityTheory.IsProbDist (initDist S) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · by_cases h : ξ = sourceConfig S
    · subst h; simp
    · simp [h]
  · have hsplit :
        (∑ ξ : V → Bool, initDist S ξ) =
          initDist S (sourceConfig S) + ∑ ξ ∈ Finset.univ.erase (sourceConfig S), initDist S ξ :=
      (Finset.add_sum_erase Finset.univ (initDist S) (Finset.mem_univ (sourceConfig S))).symm
    rw [hsplit, initDist_self]
    have hrest : ∑ ξ ∈ Finset.univ.erase (sourceConfig S), initDist S ξ = 0 :=
      Finset.sum_eq_zero fun ξ hξ ↦ initDist_of_ne (Finset.ne_of_mem_erase hξ)
    rw [hrest, add_zero]

/-- For every `0 ≤ t` and transmission matrix `A`, `stateProb A S t` is a canonical
`ProbabilityTheory.IsProbDist` on `{0, 1}^V`. -/
theorem isProbDist_stateProb [DecidableEq V] {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A)
    (S : Finset V) {t : ℝ} (ht : 0 ≤ t) : ProbabilityTheory.IsProbDist (stateProb A S t) := by
  have hP := Matrix.isStochasticMatrix_exp_smul (cicGenerator_isMarkovGenerator hA) ht
  have hst :
      stateProb A S t = (NormedSpace.exp (t • cicGenerator A)) (sourceConfig S) := by
    rw [stateProb_def, ← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.mulVec_transpose]
    ext η
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (sourceConfig S)]
    · simp
    · intro ξ _ hne
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hst, ProbabilityTheory.isProbDist_iff]
  exact ⟨fun η ↦ hP.nonneg (sourceConfig S) η, hP.row_sum (sourceConfig S)⟩

/-- Total probability conservation: `∑ ξ, stateProb A S t ξ = 1` for all `t : ℝ`. -/
theorem sum_stateProb_eq_one [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) :
    ∑ ξ : V → Bool, stateProb A S t ξ = 1 := by
  let total : ℝ → ℝ := fun s ↦ ∑ ξ : V → Bool, stateProb A S s ξ
  have hzero : ∀ s : ℝ, HasDerivAt total 0 s := by
    intro s
    have hsum :
        HasDerivAt total (∑ ξ : V → Bool, ((cicGenerator A)ᵀ.mulVec (stateProb A S s)) ξ) s :=
      HasDerivAt.fun_sum fun ξ _ ↦ stateProb_apply_hasDerivAt A S s ξ
    have hcalc :
        ∑ ξ : V → Bool, ((cicGenerator A)ᵀ.mulVec (stateProb A S s)) ξ = 0 := by
      calc ∑ ξ : V → Bool, ((cicGenerator A)ᵀ.mulVec (stateProb A S s)) ξ
          = ∑ ξ : V → Bool, ∑ η : V → Bool, cicGenerator A η ξ * stateProb A S s η := by
            simp only [Matrix.mulVec, dotProduct]
            rfl
        _ = ∑ η : V → Bool, ∑ ξ : V → Bool, cicGenerator A η ξ * stateProb A S s η :=
            Finset.sum_comm
        _ = ∑ η : V → Bool, (∑ ξ : V → Bool, cicGenerator A η ξ) * stateProb A S s η := by
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            rw [Finset.sum_mul]
        _ = 0 := by simp [cicGenerator_row_sum]
    rw [hcalc] at hsum
    exact hsum
  have hmono : Monotone total := monotone_of_hasDerivAt_nonneg hzero fun _ ↦ le_rfl
  have hanti : Antitone total := antitone_of_hasDerivAt_nonpos hzero fun _ ↦ le_rfl
  have hconst : total t = total 0 := by
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (hanti ht) (hmono ht)
    · exact le_antisymm (hmono ht) (hanti ht)
  have h0 : total 0 = 1 := by
    change ∑ ξ : V → Bool, stateProb A S 0 ξ = 1
    simp only [stateProb_zero]
    exact (isProbDist_initDist S).sum_eq_one
  exact hconst.trans h0

/-- Joint subset moments are nonnegative for `0 ≤ t`. -/
theorem subsetMoment_nonneg {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (S : Finset V)
    {t : ℝ} (ht : 0 ≤ t) (I : Finset V) : 0 ≤ subsetMoment A S t I := by
  classical
  rw [subsetMoment_def]
  refine Finset.sum_nonneg fun ξ _ ↦ mul_nonneg ((isProbDist_stateProb hA S ht).nonneg ξ) ?_
  split_ifs <;> norm_num

/-- Joint subset moments are at most `1` for `0 ≤ t`. -/
theorem subsetMoment_le_one {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (S : Finset V)
    {t : ℝ} (ht : 0 ≤ t) (I : Finset V) : subsetMoment A S t I ≤ 1 := by
  classical
  rw [subsetMoment_def]
  calc ∑ ξ : V → Bool, stateProb A S t ξ * (if ∀ i ∈ I, ξ i = true then 1 else 0)
      ≤ ∑ ξ : V → Bool, stateProb A S t ξ := by
        refine Finset.sum_le_sum fun ξ _ ↦ ?_
        have hnn := (isProbDist_stateProb hA S ht).nonneg ξ
        split_ifs
        · linarith
        · linarith
    _ = 1 := (isProbDist_stateProb hA S ht).sum_eq_one

/-- Marginal node infection probability is nonnegative (`0 ≤ x_i(t)` for `0 ≤ t`, `eq:x`). -/
theorem nodeProb_nonneg {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (S : Finset V)
    {t : ℝ} (ht : 0 ≤ t) (i : V) : 0 ≤ nodeProb A S t i := by
  rw [nodeProb_def]
  exact subsetMoment_nonneg hA S ht {i}

/-- Marginal node infection probability is at most `1` (`x_i(t) ≤ 1` for `0 ≤ t`, `eq:x`). -/
theorem nodeProb_le_one {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (S : Finset V)
    {t : ℝ} (ht : 0 ≤ t) (i : V) : nodeProb A S t i ≤ 1 := by
  rw [nodeProb_def]
  exact subsetMoment_le_one hA S ht {i}

/-- Expected influence is nonnegative for `0 ≤ t`. -/
theorem influence_nonneg {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (S : Finset V)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ influence A S t := by
  rw [influence_def]
  exact Finset.sum_nonneg fun i _ ↦ nodeProb_nonneg hA S ht i

/-- Expected influence is bounded above by the network size `|V|` for `0 ≤ t`. -/
theorem influence_le_card {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (S : Finset V)
    {t : ℝ} (ht : 0 ≤ t) : influence A S t ≤ Fintype.card V := by
  rw [influence_def]
  calc ∑ i : V, nodeProb A S t i ≤ ∑ _i : V, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ nodeProb_le_one hA S ht i
    _ = Fintype.card V := by simp

private lemma expectation_hasDerivAt [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ)
    (φ : (V → Bool) → ℝ) :
    HasDerivAt (fun s ↦ ∑ ξ : V → Bool, stateProb A S s ξ * φ ξ)
      (∑ ξ : V → Bool, stateProb A S t ξ *
        ∑ i : V, nodeInfectionRate A ξ i * (φ (Function.update ξ i true) - φ ξ)) t := by
  have hsum :
      HasDerivAt (fun s ↦ ∑ ξ : V → Bool, stateProb A S s ξ * φ ξ)
        (∑ ξ : V → Bool, ((cicGenerator A)ᵀ.mulVec (stateProb A S t)) ξ * φ ξ) t :=
    HasDerivAt.fun_sum fun ξ _ ↦ (stateProb_apply_hasDerivAt A S t ξ).mul_const (φ ξ)
  have hcalc :
      ∑ ξ : V → Bool, ((cicGenerator A)ᵀ.mulVec (stateProb A S t)) ξ * φ ξ =
        ∑ η : V → Bool, stateProb A S t η *
          ∑ i : V, nodeInfectionRate A η i * (φ (Function.update η i true) - φ η) := by
    calc ∑ ξ : V → Bool, ((cicGenerator A)ᵀ.mulVec (stateProb A S t)) ξ * φ ξ
        = ∑ ξ : V → Bool, (∑ η : V → Bool, cicGenerator A η ξ * stateProb A S t η) * φ ξ := by
          simp only [Matrix.mulVec, dotProduct]
          rfl
      _ = ∑ ξ : V → Bool, ∑ η : V → Bool, stateProb A S t η * (cicGenerator A η ξ * φ ξ) := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun η _ ↦ by ring
      _ = ∑ η : V → Bool, ∑ ξ : V → Bool, stateProb A S t η * (cicGenerator A η ξ * φ ξ) :=
          Finset.sum_comm
      _ = ∑ η : V → Bool, stateProb A S t η * ∑ ξ : V → Bool, cicGenerator A η ξ * φ ξ := by
          refine Finset.sum_congr rfl fun η _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ η : V → Bool, stateProb A S t η *
            ∑ i : V, nodeInfectionRate A η i * (φ (Function.update η i true) - φ η) := by
          refine Finset.sum_congr rfl fun η _ ↦ by rw [cicGenerator_sum_mul]
  rw [hcalc] at hsum
  exact hsum

/-- Initial subset moment `x_I(0) = ∏_{i ∈ I} χ_S(i)`. -/
theorem subsetMoment_zero (A : Matrix V V ℝ) (S I : Finset V) :
    subsetMoment A S 0 I = ∏ i ∈ I, sourceIndicator S i := by
  classical
  have hlhs :
      subsetMoment A S 0 I =
        if ∀ i ∈ I, sourceConfig S i = true then (1 : ℝ) else 0 := by
    rw [subsetMoment_def]
    simp only [stateProb_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (sourceConfig S))]
    rw [initDist_self, one_mul]
    have hrest :
        ∑ ξ ∈ Finset.univ.erase (sourceConfig S),
          initDist S ξ * (if ∀ i ∈ I, ξ i = true then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun ξ hξ ↦ by
        rw [initDist_of_ne (Finset.ne_of_mem_erase hξ), zero_mul]
    rw [hrest, add_zero]
  have hrhs :
      (∏ i ∈ I, sourceIndicator S i) =
        if ∀ i ∈ I, sourceConfig S i = true then (1 : ℝ) else 0 := by
    have hterm :
        (∏ i ∈ I, sourceIndicator S i) =
          ∏ i ∈ I, if sourceConfig S i = true then (1 : ℝ) else 0 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · rw [sourceIndicator_mem hi, sourceConfig_mem hi]
        simp
      · rw [sourceIndicator_notMem hi, sourceConfig_notMem hi]
        simp
    rw [hterm, Finset.prod_boole]
    by_cases h : ∀ i ∈ I, sourceConfig S i = true <;> simp [h]
  exact hlhs.trans hrhs.symm

/-- Initial marginal infection probability `x_i(0) = χ_S(i)`. -/
theorem nodeProb_zero (A : Matrix V V ℝ) (S : Finset V) (i : V) :
    nodeProb A S 0 i = sourceIndicator S i := by
  rw [nodeProb_def, subsetMoment_zero, Finset.prod_singleton]

/-- Initial residual correlation `e_I(0) = 0` for every subset `I`. -/
theorem residualMoment_zero (A : Matrix V V ℝ) (S I : Finset V) :
    residualMoment A S 0 I = 0 := by
  rw [residualMoment_def, prodMoment_def, subsetMoment_zero]
  have hprod : ∏ i ∈ I, nodeProb A S 0 i = ∏ i ∈ I, sourceIndicator S i :=
    Finset.prod_congr rfl fun i _ ↦ nodeProb_zero A S i
  rw [hprod, sub_self]

/-- Combined initial condition `(x(0), e(0)) = (χ_S, 0)` for the full moment-residual state
(`eq:z_ode`). -/
theorem cicMomentResidual_zero (A : Matrix V V ℝ) (S : Finset V) :
    (nodeProb A S 0, residualMoment A S 0) = (sourceIndicator S, 0) :=
  Prod.ext (funext (nodeProb_zero A S)) (funext (residualMoment_zero A S))

/-- Singleton residual correlation vanishes identically: `e_{i}(t) = 0`. -/
@[simp]
theorem residualMoment_singleton (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) (i : V) :
    residualMoment A S t {i} = 0 := by
  rw [residualMoment_def, prodMoment_def, Finset.prod_singleton, nodeProb_def, sub_self]

/-- Diagonal pair residual correlation vanishes identically: `e_{i,i}(t) = 0`. -/
theorem residualMoment_pair_self [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ)
    (i : V) :
    residualMoment A S t {i, i} = 0 := by
  rw [Finset.pair_eq_singleton, residualMoment_singleton]

/-- Empty-subset moment is identically `1`: `x_∅(t) = 1`. -/
theorem subsetMoment_empty (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) :
    subsetMoment A S t ∅ = 1 := by
  classical
  rw [subsetMoment_def]
  simpa using sum_stateProb_eq_one A S t

/-- Reconstructed moment on `(nodeProb A S t, residualMoment A S t)` recovers `subsetMoment A S t`
for every subset `J : Finset V`. -/
theorem reconstructedMoment_nodeProb_residualMoment (A : Matrix V V ℝ) (S : Finset V) (t : ℝ)
    (J : Finset V) :
    reconstructedMoment (nodeProb A S t) (residualMoment A S t) J = subsetMoment A S t J := by
  rw [reconstructedMoment_def]
  split_ifs with hJ
  · obtain h0 | h1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hJ
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, subsetMoment_empty]
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      rw [hk, Finset.prod_singleton, nodeProb_def]
  · rw [residualMoment_def, prodMoment_def]
    ring

/-- Exact Kolmogorov master-equation ODE for `subsetMoment A S · I`. -/
theorem subsetMoment_hasDerivAt [DecidableEq V] (A : Matrix V V ℝ) (S : Finset V) (t : ℝ)
    (I : Finset V) :
    HasDerivAt (fun s ↦ subsetMoment A S s I)
      (∑ i ∈ I,
        ((∑ j ∈ I.erase i,
            A i j * (subsetMoment A S t (I.erase i) - subsetMoment A S t I)) +
         (∑ j ∈ Finset.univ \ I,
            A i j * (subsetMoment A S t (insert j (I.erase i)) -
              subsetMoment A S t (insert j I))))) t := by
  let φ : Finset V → (V → Bool) → ℝ :=
    fun J ξ ↦ if ∀ k ∈ J, ξ k = true then 1 else 0
  have hsub : (fun s ↦ subsetMoment A S s I) =
      fun s ↦ ∑ ξ : V → Bool, stateProb A S s ξ * φ I ξ := by
    ext s
    exact subsetMoment_def A S s I
  rw [hsub]
  have hderiv := expectation_hasDerivAt A S t (φ I)
  have hstep :
      ∀ ξ : V → Bool,
        (∑ i : V, nodeInfectionRate A ξ i * (φ I (Function.update ξ i true) - φ I ξ)) =
          ∑ i ∈ I,
            ((∑ j ∈ I.erase i, A i j * (φ (I.erase i) ξ - φ I ξ)) +
             (∑ j ∈ Finset.univ \ I,
               A i j * (φ (insert j (I.erase i)) ξ - φ (insert j I) ξ))) := by
    intro ξ
    have hzero_out :
        ∀ i ∈ (Finset.univ : Finset V), i ∉ I →
          nodeInfectionRate A ξ i * (φ I (Function.update ξ i true) - φ I ξ) = 0 := by
      intro i _ hi
      have hupd : φ I (Function.update ξ i true) = φ I ξ := by
        simp only [φ]
        congr 1
        refine propext ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
        · have hne : k ≠ i := fun heq ↦ hi (heq ▸ hk)
          simpa [Function.update_of_ne hne] using h k hk
        · have hne : k ≠ i := fun heq ↦ hi (heq ▸ hk)
          simpa [Function.update_of_ne hne] using h k hk
      rw [hupd, sub_self, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ I) hzero_out]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hξi : ξ i = true
    · have hrate0 : nodeInfectionRate A ξ i = 0 := nodeInfectionRate_of_true A hξi
      have hi1 : ∀ j ∈ I.erase i, φ (I.erase i) ξ - φ I ξ = 0 := by
        intro j _
        simp only [φ]
        have heq : (∀ k ∈ I.erase i, ξ k = true) ↔ ∀ k ∈ I, ξ k = true := by
          refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ h k (Finset.mem_of_mem_erase hk)⟩
          by_cases hki : k = i
          · exact hki ▸ hξi
          · exact h k (Finset.mem_erase.mpr ⟨hki, hk⟩)
        rw [if_congr heq rfl rfl, sub_self]
      have hi2 : ∀ j ∈ Finset.univ \ I,
          φ (insert j (I.erase i)) ξ - φ (insert j I) ξ = 0 := by
        intro j _
        simp only [φ]
        have heq : (∀ k ∈ insert j (I.erase i), ξ k = true) ↔ ∀ k ∈ insert j I, ξ k = true := by
          refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
          · rcases Finset.mem_insert.mp hk with rfl | hkI
            · exact h _ (Finset.mem_insert_self _ _)
            · by_cases hki : k = i
              · exact hki ▸ hξi
              · exact h _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hki, hkI⟩))
          · rcases Finset.mem_insert.mp hk with rfl | hkI
            · exact h _ (Finset.mem_insert_self _ _)
            · exact h _ (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hkI))
        rw [if_congr heq rfl rfl, sub_self]
      rw [hrate0, zero_mul]
      have hs1 : ∑ j ∈ I.erase i, A i j * (φ (I.erase i) ξ - φ I ξ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hi1 j hj, mul_zero]
      have hs2 : ∑ j ∈ Finset.univ \ I,
          A i j * (φ (insert j (I.erase i)) ξ - φ (insert j I) ξ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hi2 j hj, mul_zero]
      rw [hs1, hs2, add_zero]
    · have hfalse : ξ i = false := Bool.eq_false_iff.mpr hξi
      have hφI : φ I ξ = 0 := by
        simp only [φ]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h i hi) (by simp [hfalse])
      have hφupd : φ I (Function.update ξ i true) = φ (I.erase i) ξ := by
        simp only [φ]
        congr 1
        refine propext ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
        · have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          simpa [Function.update_of_ne hne] using h k (Finset.mem_of_mem_erase hk)
        · by_cases hki : k = i
          · simp [hki]
          · simpa [Function.update_of_ne hki] using h k (Finset.mem_erase.mpr ⟨hki, hk⟩)
      rw [hφupd, hφI, sub_zero, nodeInfectionRate_of_false A hfalse]
      have herase :
          (∑ j : V, A i j * (if ξ j = true then 1 else 0)) =
            ∑ j ∈ Finset.univ.erase i, A i j * (if ξ j = true then 1 else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp [hfalse]
      rw [herase, Finset.sum_mul]
      have hunion : Finset.univ.erase i = (I.erase i) ∪ (Finset.univ \ I) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_sdiff, true_and]
        constructor
        · intro hne
          by_cases hj : j ∈ I
          · exact Or.inl ⟨hne, hj⟩
          · exact Or.inr hj
        · rintro (⟨hne, _⟩ | hnot)
          · exact hne
          · exact fun heq ↦ hnot (heq ▸ hi)
      have hdisj : Disjoint (I.erase i) (Finset.univ \ I) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [φ]
        by_cases hcond : ∀ k ∈ I.erase i, ξ k = true
        · have hjtrue : ξ j = true := hcond j hj
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
            ite_eq_left_iff.mpr fun h ↦ absurd hjtrue h, mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mul_zero, mul_zero]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hφins : φ (insert j I) ξ = 0 := by
          simp only [φ]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (h i (Finset.mem_insert_of_mem hi))
            (by simp [hfalse])
        rw [hφins, sub_zero]
        dsimp only [φ]
        simp only [Finset.forall_mem_insert]
        by_cases hjtrue : ξ j = true <;> by_cases hcond : ∀ k ∈ I.erase i, ξ k = true
        · simp [hjtrue]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hcond, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjtrue, mul_zero, zero_mul,
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjtrue, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjtrue, mul_zero]
  have hrhs :
      (∑ ξ : V → Bool, stateProb A S t ξ *
        ∑ i : V, nodeInfectionRate A ξ i * (φ I (Function.update ξ i true) - φ I ξ)) =
      ∑ i ∈ I,
        ((∑ j ∈ I.erase i,
            A i j * (subsetMoment A S t (I.erase i) - subsetMoment A S t I)) +
         (∑ j ∈ Finset.univ \ I,
            A i j * (subsetMoment A S t (insert j (I.erase i)) -
              subsetMoment A S t (insert j I)))) := by
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [subsetMoment_def A S t (I.erase i), subsetMoment_def A S t I,
        mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      change stateProb A S t ξ * (A i j * (φ (I.erase i) ξ - φ I ξ)) =
        A i j * (stateProb A S t ξ * φ (I.erase i) ξ) -
          A i j * (stateProb A S t ξ * φ I ξ)
      ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [subsetMoment_def A S t (insert j (I.erase i)), subsetMoment_def A S t (insert j I),
        mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      change stateProb A S t ξ * (A i j * (φ (insert j (I.erase i)) ξ - φ (insert j I) ξ)) =
        A i j * (stateProb A S t ξ * φ (insert j (I.erase i)) ξ) -
          A i j * (stateProb A S t ξ * φ (insert j I) ξ)
      ring
  rw [hrhs] at hderiv
  exact hderiv

private lemma nodeProb_deriv_eq_erase_sum [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsTransmissionMatrix A) (S : Finset V) (t : ℝ) (i : V) :
    meanFieldDrift A (nodeProb A S t) i - ∑ j : V, A i j * residualMoment A S t {i, j} =
      ∑ j ∈ Finset.univ.erase i,
        A i j * (nodeProb A S t j - nodeProb A S t i * nodeProb A S t j -
          residualMoment A S t {i, j}) := by
  have hmf :
      meanFieldDrift A (nodeProb A S t) i =
        ∑ j : V, A i j * (nodeProb A S t j - nodeProb A S t i * nodeProb A S t j) := by
    rw [meanFieldDrift_def]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmf, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [hA.diag_zero i, zero_mul, zero_mul, sub_self, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact marginal ODE for `nodeProb A S · i`:
`x_i'(t) = f(x(t); A)_i - ∑ j, A i j * e_{i,j}(t)`. -/
theorem nodeProb_hasDerivAt [DecidableEq V] {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A)
    (S : Finset V) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ nodeProb A S s i)
      (meanFieldDrift A (nodeProb A S t) i - ∑ j : V, A i j * residualMoment A S t {i, j}) t := by
  have hfn : (fun s ↦ nodeProb A S s i) = fun s ↦ subsetMoment A S s {i} := by
    ext s; exact nodeProb_def A S s i
  rw [hfn]
  have hsub := subsetMoment_hasDerivAt A S t {i}
  have hrhs :
      (∑ k ∈ ({i} : Finset V),
        ((∑ j ∈ ({i} : Finset V).erase k,
            A k j * (subsetMoment A S t (({i} : Finset V).erase k) - subsetMoment A S t {i})) +
         (∑ j ∈ Finset.univ \ {i},
            A k j * (subsetMoment A S t (insert j (({i} : Finset V).erase k)) -
              subsetMoment A S t (insert j {i}))))) =
        meanFieldDrift A (nodeProb A S t) i - ∑ j : V, A i j * residualMoment A S t {i, j} := by
    rw [Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, zero_add,
      nodeProb_deriv_eq_erase_sum hA S t i]
    have hdiff : Finset.univ \ ({i} : Finset V) = Finset.univ.erase i := by
      ext j
      simp [Finset.mem_sdiff, Finset.mem_erase]
    rw [hdiff]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hsub_pair :
        subsetMoment A S t (insert j {i}) =
          nodeProb A S t i * nodeProb A S t j + residualMoment A S t {i, j} := by
      have hpair : insert j ({i} : Finset V) = {i, j} := Finset.pair_comm j i
      rw [hpair, residualMoment_def, prodMoment_def, Finset.prod_pair hne.symm]
      ring
    have hins_empty : subsetMoment A S t (insert j ∅) = nodeProb A S t j :=
      (nodeProb_def A S t j).symm
    rw [hins_empty, hsub_pair]
    ring
  rw [hrhs] at hsub
  exact hsub

/-- Exact Kolmogorov master-equation residual ODE for `residualMoment A S · I` (stated in
`thm:z_ode` for `|I| ≥ 2`). -/
theorem residualMoment_hasDerivAt {A : Matrix V V ℝ} (hA : IsTransmissionMatrix A) (S : Finset V)
    (t : ℝ) (I : Finset V) :
    HasDerivAt (fun s ↦ residualMoment A S s I)
      (exactResidualDrift A (nodeProb A S t) (residualMoment A S t) I) t := by
  classical
  have hfn :
      (fun s ↦ residualMoment A S s I) =
        fun s ↦ subsetMoment A S s I - ∏ k ∈ I, nodeProb A S s k := by
    ext s
    rw [residualMoment_def, prodMoment_def]
  rw [hfn]
  have h1 := subsetMoment_hasDerivAt A S t I
  have h2 := HasDerivAt.fun_finsetProd fun k (_ : k ∈ I) ↦ nodeProb_hasDerivAt hA S t k
  have hdiff := h1.sub h2
  have hrhs :
      (∑ i ∈ I,
        ((∑ j ∈ I.erase i,
            A i j * (subsetMoment A S t (I.erase i) - subsetMoment A S t I)) +
         (∑ j ∈ Finset.univ \ I,
            A i j * (subsetMoment A S t (insert j (I.erase i)) -
              subsetMoment A S t (insert j I))))) -
        ∑ i ∈ I, (∏ k ∈ I.erase i, nodeProb A S t k) •
          (meanFieldDrift A (nodeProb A S t) i - ∑ j : V, A i j * residualMoment A S t {i, j}) =
        exactResidualDrift A (nodeProb A S t) (residualMoment A S t) I := by
    rw [exactResidualDrift_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [reconstructedMoment_nodeProb_residualMoment]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, nodeProb_deriv_eq_erase_sum hA S t i]
  rw [hrhs] at hdiff
  exact hdiff

/-- Combined full-state ODE `z'(t) = f̄(z(t))` (`eq:z_ode` / `thm:z_ode` with repaired
`exactResidualDrift`) for `z(t) = (nodeProb A S t, residualMoment A S t)`. -/
theorem cicMomentResidual_hasDerivAt {A : Matrix V V ℝ}
    (hA : IsTransmissionMatrix A) (S : Finset V) (t : ℝ) :
    HasDerivAt (fun s ↦ (nodeProb A S s, residualMoment A S s))
      (cicMomentResidualDrift A (nodeProb A S t, residualMoment A S t)) t := by
  classical
  rw [cicMomentResidualDrift_def]
  exact (hasDerivAt_pi.mpr (nodeProb_hasDerivAt hA S t)).prodMk
    (hasDerivAt_pi.mpr (residualMoment_hasDerivAt hA S t))

/-- Exact cardinality of the residual index subtype: `|ResidualSubset V| = 2^n - n - 1`. -/
theorem card_residualSubset :
    Fintype.card (ResidualSubset V) = 2 ^ Fintype.card V - Fintype.card V - 1 := by
  classical
  have hpart : (Finset.univ : Finset (Finset V)).card =
      ((Finset.univ : Finset (Finset V)).filter fun I ↦ 2 ≤ I.card).card +
      ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1).card +
      ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0).card := by
    have h01 : Disjoint
        ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1)
        ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0) := by
      rw [Finset.disjoint_filter]; intro I _ h1 h0; omega
    have h2_01 : Disjoint
        ((Finset.univ : Finset (Finset V)).filter fun I ↦ 2 ≤ I.card)
        (((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1) ∪
         ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0)) := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_filter.mpr fun I _ h2 h1 ↦ by omega,
        Finset.disjoint_filter.mpr fun I _ h2 h0 ↦ by omega⟩
    have hunion :
        ((Finset.univ : Finset (Finset V)).filter fun I ↦ 2 ≤ I.card) ∪
        (((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1) ∪
         ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0)) =
          Finset.univ := by
      ext I; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    calc (Finset.univ : Finset (Finset V)).card
        = (((Finset.univ : Finset (Finset V)).filter fun I ↦ 2 ≤ I.card) ∪
          (((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1) ∪
           ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0))).card := by rw [hunion]
      _ = ((Finset.univ : Finset (Finset V)).filter fun I ↦ 2 ≤ I.card).card +
          ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1).card +
          ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0).card := by
          rw [Finset.card_union_of_disjoint h2_01, Finset.card_union_of_disjoint h01, add_assoc]
  have h0 : ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0).card = 1 := by
    rw [show ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 0) = {∅} by
      ext I; simp]
    exact Finset.card_singleton ∅
  have h1 : ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1).card =
      Fintype.card V := by
    rw [show ((Finset.univ : Finset (Finset V)).filter fun I ↦ I.card = 1) =
        Finset.univ.image (fun i : V ↦ ({i} : Finset V)) by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.card_eq_one, eq_comm]]
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  have hpow : (Finset.univ : Finset (Finset V)).card = 2 ^ Fintype.card V := by
    rw [Finset.card_univ, Fintype.card_finset]
  rw [hpow, h0, h1] at hpart
  rw [Fintype.card_subtype]
  omega

/-- Exact `(2^n - n - 1)`-dimensional residual correlation vector `(e_I(t))_{|I| ≥ 2}`. -/
noncomputable def residualMomentReduced (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) :
    ResidualSubset V → ℝ :=
  fun I ↦ residualMoment A S t I.1

lemma residualMomentReduced_def (A : Matrix V V ℝ) (S : Finset V) (t : ℝ) :
    residualMomentReduced A S t = fun I ↦ residualMoment A S t I.1 := by
  unfold residualMomentReduced; rfl

@[simp]
lemma residualMomentReduced_apply (A : Matrix V V ℝ) (S : Finset V) (t : ℝ)
    (I : ResidualSubset V) :
    residualMomentReduced A S t I = residualMoment A S t I.1 := by
  unfold residualMomentReduced; rfl

/-- Initial condition `(x(0), e(0)) = (χ_S, 0)` on `(V → ℝ) × (ResidualSubset V → ℝ)`. -/
theorem cicMomentResidualReduced_zero (A : Matrix V V ℝ) (S : Finset V) :
    (nodeProb A S 0, residualMomentReduced A S 0) = (sourceIndicator S, 0) :=
  Prod.ext (funext (nodeProb_zero A S)) (funext fun I ↦ residualMoment_zero A S I.1)

/-- Exact `(2^n - n - 1)`-dimensional reduced CIC state-residual ODE `z'(t) = f̄(z(t))`
(`thm:z_ode`, `eq:z_ode`) on `(V → ℝ) × (ResidualSubset V → ℝ)`. -/
theorem cicMomentResidualReduced_hasDerivAt {A : Matrix V V ℝ}
    (hA : IsTransmissionMatrix A) (S : Finset V) (t : ℝ) :
    HasDerivAt (fun s ↦ (nodeProb A S s, residualMomentReduced A S s))
      (cicMomentResidualReducedDrift A (nodeProb A S t, residualMomentReduced A S t)) t := by
  have hext :
      ∀ J : Finset V, 2 ≤ J.card →
        residualExtend (residualMomentReduced A S t) J = residualMoment A S t J := by
    intro J hJ
    rw [residualExtend_of_two_le _ hJ]
    rfl
  have hcongr := cicMomentResidualDrift_congr_of_card_ge_two hA (nodeProb A S t) hext
  have hfull := cicMomentResidual_hasDerivAt hA S t
  have h1 : HasDerivAt (fun s ↦ nodeProb A S s)
      (cicMomentResidualReducedDrift A (nodeProb A S t, residualMomentReduced A S t)).1 t := by
    rw [cicMomentResidualReducedDrift_def, hcongr]
    exact (ContinuousLinearMap.fst ℝ (V → ℝ) (Finset V → ℝ)).hasFDerivAt.comp_hasDerivAt t hfull
  have h2 : HasDerivAt (fun s ↦ residualMomentReduced A S s)
      (cicMomentResidualReducedDrift A (nodeProb A S t, residualMomentReduced A S t)).2 t := by
    rw [cicMomentResidualReducedDrift_def, hcongr]
    refine hasDerivAt_pi.mpr fun I ↦ ?_
    exact (hasDerivAt_pi.mp
      ((ContinuousLinearMap.snd ℝ (V → ℝ) (Finset V → ℝ)).hasFDerivAt.comp_hasDerivAt t hfull)) I.1
  exact h1.prodMk h2

omit [Fintype V] in
private lemma continuous_reconstructedMoment (J : Finset V) :
    Continuous (fun z : (V → ℝ) × (Finset V → ℝ) ↦ reconstructedMoment z.1 z.2 J) := by
  simp_rw [reconstructedMoment_def]
  split_ifs <;> fun_prop

/-- Continuity of the combined CIC state-residual drift `cicMomentResidualDrift A`. -/
lemma continuous_cicMomentResidualDrift (A : Matrix V V ℝ) :
    Continuous (cicMomentResidualDrift A) := by
  classical
  refine (continuous_pi fun i ↦ ?_).prodMk (continuous_pi fun I ↦ ?_)
  · simp_rw [cicMomentResidualDrift_fst, meanFieldDrift_def, Matrix.mulVec, dotProduct]
    fun_prop
  · simp_rw [cicMomentResidualDrift_snd, exactResidualDrift_def]
    refine (continuous_finsetSum _ fun i _ ↦ ?_).sub
      (continuous_finsetSum _ fun i _ ↦ ?_)
    · refine Continuous.add ?_ ?_
      · exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((continuous_reconstructedMoment _).sub (continuous_reconstructedMoment _))
      · exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((continuous_reconstructedMoment _).sub (continuous_reconstructedMoment _))
    · exact (continuous_finsetProd _ fun k _ ↦ (continuous_apply k).comp continuous_fst).mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((((continuous_apply j).comp continuous_fst).sub
            (((continuous_apply i).comp continuous_fst).mul
              ((continuous_apply j).comp continuous_fst))).sub
            ((continuous_apply {i, j}).comp continuous_snd)))

/-- Continuity of the `(2^n - n - 1)`-dimensional reduced CIC drift
`cicMomentResidualReducedDrift A`. -/
lemma continuous_cicMomentResidualReducedDrift (A : Matrix V V ℝ) :
    Continuous (cicMomentResidualReducedDrift A) := by
  have hext_cont : Continuous (residualExtend (V := V)) := by
    refine continuous_pi fun I ↦ ?_
    simp_rw [residualExtend_def]
    split_ifs with hI
    · exact continuous_apply (⟨I, hI⟩ : ResidualSubset V)
    · exact continuous_const
  have hcomp : Continuous (fun z : (V → ℝ) × (ResidualSubset V → ℝ) ↦
      cicMomentResidualDrift A (z.1, residualExtend z.2)) :=
    (continuous_cicMomentResidualDrift A).comp
      (continuous_fst.prodMk (hext_cont.comp continuous_snd))
  rw [show cicMomentResidualReducedDrift A = fun z ↦
      ((cicMomentResidualDrift A (z.1, residualExtend z.2)).1,
       fun I ↦ (cicMomentResidualDrift A (z.1, residualExtend z.2)).2 I.1) from
    funext (cicMomentResidualReducedDrift_def A)]
  refine (continuous_fst.comp hcomp).prodMk (continuous_pi fun I ↦ ?_)
  exact (continuous_apply I.1).comp (continuous_snd.comp hcomp)

/-- Counterexample refuting the literal printed equation `eq:F` in `thm:z_ode`: on `V = Fin 2`
with single directed edge `0 → 1` of rate `1` (`A 1 0 = 1`), seed set `S = {0}`, and
`I = Finset.univ`, `exactResidualDrift` equals `0` whereas `paperResidualDrift` equals `-1`, so
`HasDerivAt (fun s ↦ residualMoment A S s I) (paperResidualDrift ...) 0` is false. -/
theorem paper_eq_F_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let S : Finset (Fin 2) := {0}
    let I : Finset (Fin 2) := Finset.univ
    IsTransmissionMatrix A ∧ I.card = 2 ∧
      exactResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I ≠
        paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I ∧
      ¬ HasDerivAt (fun s ↦ residualMoment A S s I)
          (paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I) 0 := by
  intro A S I
  have hA : IsTransmissionMatrix A := by
    rw [isTransmissionMatrix_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> simp [A]
    · fin_cases i <;> fin_cases j <;> simp [A]
  have hcard : I.card = 2 := by decide
  have hx0 : nodeProb A S 0 0 = 1 := by
    rw [nodeProb_zero, sourceIndicator_mem (by simp [S])]
  have hx1 : nodeProb A S 0 1 = 0 := by
    rw [nodeProb_zero, sourceIndicator_notMem (by simp [S])]
  have he0 : ∀ J : Finset (Fin 2), residualMoment A S 0 J = 0 := fun J ↦
    residualMoment_zero A S J
  have hrec : ∀ J : Finset (Fin 2),
      reconstructedMoment (nodeProb A S 0) (residualMoment A S 0) J =
        ∏ k ∈ J, nodeProb A S 0 k := by
    intro J
    rw [reconstructedMoment_def, he0 J, add_zero]
    split_ifs <;> rfl
  have herase0 : I.erase 0 = {1} := by decide
  have herase1 : I.erase 1 = {0} := by decide
  have hsdiff : Finset.univ \ I = ∅ := by simp [I]
  have hexact : exactResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I = 0 := by
    rw [exactResidualDrift_def]
    simp_rw [hsdiff, Finset.sum_empty, add_zero, hrec, he0]
    simp [I, A, Fin.sum_univ_two, herase0, herase1, hx0, hx1]
  have hpaper : paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I = -1 := by
    rw [paperResidualDrift_def]
    simp_rw [hsdiff, Finset.sum_empty, he0]
    simp [I, A, Fin.sum_univ_two, herase0, herase1, hx0, hx1]
  have hne :
      exactResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I ≠
        paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I := by
    rw [hexact, hpaper]
    norm_num
  refine ⟨hA, hcard, hne, ?_⟩
  intro hbad
  have hgood := residualMoment_hasDerivAt hA S 0 I
  exact hne (hgood.unique hbad)

/-- Proper-subset counterexample refuting the literal printed equation `eq:F` in `thm:z_ode`
even with zero internal edges in `I`: on `V = Fin 3` with single directed edge `2 → 1` of rate
`1` (`A 1 2 = 1`), seed set `S = {0, 2}`, and proper subset `I = {0, 1} ⊊ Finset.univ`,
`exactResidualDrift` equals `0` whereas `paperResidualDrift` equals `-1` (exposing the second
discrepancy `x_I - x_{I ∪ {j}}` vs `x_{(I \ {i}) ∪ {j}} - x_{I ∪ {j}}`). -/
theorem paper_eq_F_counterexample_proper :
    let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
    let S : Finset (Fin 3) := {0, 2}
    let I : Finset (Fin 3) := {0, 1}
    IsTransmissionMatrix A ∧ A ≠ 0 ∧ I.card = 2 ∧ I ≠ Finset.univ ∧
      exactResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I ≠
        paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I ∧
      ¬ HasDerivAt (fun s ↦ residualMoment A S s I)
          (paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I) 0 := by
  intro A S I
  have hA : IsTransmissionMatrix A := by
    rw [isTransmissionMatrix_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> simp [A]
    · fin_cases i <;> fin_cases j <;> simp [A]
  have hAne : A ≠ 0 := by
    intro h0
    have h12 : A 1 2 = (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 := congrFun (congrFun h0 1) 2
    simp [A] at h12
  have hcard : I.card = 2 := by decide
  have hIproper : I ≠ Finset.univ := by decide
  have hx0 : nodeProb A S 0 0 = 1 := by
    rw [nodeProb_zero, sourceIndicator_mem (by simp [S])]
  have hx1 : nodeProb A S 0 1 = 0 := by
    rw [nodeProb_zero, sourceIndicator_notMem (by simp [S])]
  have hx2 : nodeProb A S 0 2 = 1 := by
    rw [nodeProb_zero, sourceIndicator_mem (by simp [S])]
  have he0 : ∀ J : Finset (Fin 3), residualMoment A S 0 J = 0 := fun J ↦
    residualMoment_zero A S J
  have hrec : ∀ J : Finset (Fin 3),
      reconstructedMoment (nodeProb A S 0) (residualMoment A S 0) J =
        ∏ k ∈ J, nodeProb A S 0 k := by
    intro J
    rw [reconstructedMoment_def, he0 J, add_zero]
    split_ifs <;> rfl
  have herase0 : I.erase 0 = {1} := by decide
  have herase1 : I.erase 1 = {0} := by decide
  have hsdiff : Finset.univ \ I = {2} := by decide
  have hexact : exactResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I = 0 := by
    rw [exactResidualDrift_def]
    simp_rw [hsdiff, hrec, he0]
    simp [I, A, herase0, herase1, hx0, hx1, hx2]
  have hpaper : paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I = -1 := by
    rw [paperResidualDrift_def]
    simp_rw [hsdiff, hrec, he0]
    simp [I, A, herase0, herase1, hx0, hx1, hx2]
  have hne :
      exactResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I ≠
        paperResidualDrift A (nodeProb A S 0) (residualMoment A S 0) I := by
    rw [hexact, hpaper]
    norm_num
  refine ⟨hA, hAne, hcard, hIproper, hne, ?_⟩
  intro hbad
  have hgood := residualMoment_hasDerivAt hA S 0 I
  exact hne (hgood.unique hbad)

/-- Non-vacuity witness on `V = Fin 3`: concrete 3-node transmission network with multiple
nonzero edges (`0 → 1`, `0 → 2`, `1 → 2`, `1 → 0`), seed `S = {0}`, and `I = {1, 2}`
(`2 ≤ I.card`) satisfying `IsTransmissionMatrix A`, `nodeProb_hasDerivAt`, and
`residualMoment_hasDerivAt` for all `t : ℝ`. -/
theorem jumpProcess_nonvacuity :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (S I : Finset (Fin 3)),
      IsTransmissionMatrix A ∧
      A 1 0 ≠ 0 ∧ A 2 0 ≠ 0 ∧ A 2 1 ≠ 0 ∧
      2 ≤ I.card ∧
      (∀ t i, HasDerivAt (fun s ↦ nodeProb A S s i)
        (meanFieldDrift A (nodeProb A S t) i - ∑ j : Fin 3, A i j * residualMoment A S t {i, j})
        t) ∧
      (∀ t, HasDerivAt (fun s ↦ residualMoment A S s I)
        (exactResidualDrift A (nodeProb A S t) (residualMoment A S t) I) t) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1 / 2, 0], ![1, 0, 0], ![2, 1, 0]]
  let S : Finset (Fin 3) := {0}
  let I : Finset (Fin 3) := {1, 2}
  have hA : IsTransmissionMatrix A := by
    rw [isTransmissionMatrix_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> simp [A]
    · fin_cases i <;> fin_cases j <;> norm_num [A]
  have hI : 2 ≤ I.card := by decide
  refine ⟨A, S, I, hA, ?_, ?_, ?_, hI, ?_, ?_⟩
  · norm_num [A]
  · norm_num [A]
  · norm_num [A]
  · exact fun t i ↦ nodeProb_hasDerivAt hA S t i
  · exact fun t ↦ residualMoment_hasDerivAt hA S t I

end JumpProcess

end

end Papers.arxiv_2106_02608
