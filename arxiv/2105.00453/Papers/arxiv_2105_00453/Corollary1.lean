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

public import Papers.arxiv_2105_00453.DualityStrong

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 3): Symmetric `(P)` Variant and Corollary 1

Formalizes the symmetric-parameter variant of `(P)` and **Corollary 1** from Section 4 of
Amélie Lambert, *A tight compact quadratically constrained convex relaxation of the Optimal Power
Flow problem* (`arXiv:2105.00453v1`), inside `namespace Papers.arxiv_2105_00453`:

1. **Symmetric parameter theorem (`v(P_symm) = v(SDP)`)**: proves that restricting the parameter
   vector `γ' ∈ ℝ^{2n}` in `(P)` to the symmetric form `γ' = (γ, γ)` of Sections 2–3 still
   achieves `v(SDP)`.
2. **Corollary 1 (`CompactRelaxationsOfOPF.tex:496-498`)**: defines dual optimality
   `OPFProblem.IsSDPDualOptimal`, proves that any optimal dual solution `d^*` yields optimal
   parameters `(d^*.phi, d^*.gammaPrime)` attaining `v(\overline{OPF}_{φ^*,γ'^*}) = v(P) = v(SDP)`,
   and proves existence of such an optimal dual solution `d^*` unconditionally under
   `HasSDPPrimalSlater` and `∀ i, 0 ≤ C_{i,i}`.

## Source correspondence

- Section 3–4 (`CompactRelaxationsOfOPF.tex:314, 364`): `OPFProblem.bestRelaxSymmOptVal`,
  `OPFProblem.bestRelaxSymmOptVal_eq_sdpOptVal`.
- Corollary 1 (`CompactRelaxationsOfOPF.tex:496-498`): `OPFProblem.IsSDPDualOptimal`,
  `OPFProblem.corollary1_of_isSDPDualOptimal`,
  `OPFProblem.exists_isSDPDualOptimal_of_hasSDPPrimalSlater`,
  `OPFProblem.corollary1_of_hasSDPPrimalSlater`.

## Formalization Notes

All dual feasibility assumptions follow the repaired `IsSDPDualFeasible` of `Defs.lean`. Dual
attainment in `exists_isSDPDualOptimal_of_hasSDPPrimalSlater` and `corollary1_of_hasSDPPrimalSlater`
is isolated under the standard strict Primal Slater condition `HasSDPPrimalSlater`, alongside the
unconditional implication from any optimal dual solution `corollary1_of_isSDPDualOptimal`
(`CompactRelaxationsOfOPF.tex:496-498`).
-/

public section

open Matrix

namespace Papers.arxiv_2105_00453

section SymmetricParamAndCorollary1

variable {Ng Nd : Type*}

lemma OPFDualVars.gammaPrime_eq_sumElim (d : OPFDualVars Ng Nd) :
    d.gammaPrime = Sum.elim (d.gammaBar - d.gammaUnderline) (d.gammaBar - d.gammaUnderline) := by
  ext (b | b) <;> simp [d.gammaPrime_inl, d.gammaPrime_inr]

section SymmetricParam

variable [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- Optimal value of `(P)` restricted to symmetric `γ' = (γ, γ)` as introduced in Section 3
(`CompactRelaxationsOfOPF.tex:314, 364`). -/
noncomputable def OPFProblem.bestRelaxSymmOptVal (P : OPFProblem Ng Nd) : EReal :=
  sSup {v : EReal | ∃ (φ : Constr Ng Nd → ℝ) (γ : Bus Ng Nd → ℝ),
    P.IsBestRelaxParamFeasible φ (Sum.elim γ γ) ∧ P.relaxedOPFOptVal φ (Sum.elim γ γ) = v}

lemma OPFProblem.bestRelaxSymmOptVal_def (P : OPFProblem Ng Nd) :
    P.bestRelaxSymmOptVal =
      sSup {v : EReal | ∃ (φ : Constr Ng Nd → ℝ) (γ : Bus Ng Nd → ℝ),
        P.IsBestRelaxParamFeasible φ (Sum.elim γ γ) ∧ P.relaxedOPFOptVal φ (Sum.elim γ γ) = v} :=
  by rfl

theorem OPFProblem.relaxedOPFOptVal_le_bestRelaxSymmOptVal {P : OPFProblem Ng Nd}
    {φ : Constr Ng Nd → ℝ} {γ : Bus Ng Nd → ℝ}
    (h : P.IsBestRelaxParamFeasible φ (Sum.elim γ γ)) :
    P.relaxedOPFOptVal φ (Sum.elim γ γ) ≤ P.bestRelaxSymmOptVal :=
  le_sSup ⟨φ, γ, h, rfl⟩

theorem OPFProblem.bestRelaxSymmOptVal_le_bestRelaxOptVal (P : OPFProblem Ng Nd) :
    P.bestRelaxSymmOptVal ≤ P.bestRelaxOptVal := by
  rw [OPFProblem.bestRelaxSymmOptVal_def]
  refine sSup_le ?_
  rintro v ⟨φ, γ, hf, rfl⟩
  exact P.relaxedOPFOptVal_le_bestRelaxOptVal hf

theorem OPFProblem.sdpDualOptVal_le_bestRelaxSymmOptVal (P : OPFProblem Ng Nd) :
    P.sdpDualOptVal ≤ P.bestRelaxSymmOptVal := by
  rw [OPFProblem.sdpDualOptVal_le_iff]
  intro d hd
  have hfeas := P.isBestRelaxParamFeasible_of_isSDPDualFeasible hd
  have hgp := d.gammaPrime_eq_sumElim
  rw [hgp] at hfeas
  exact (P.sdpDualObjective_le_relaxedOPFOptVal hd).trans <| by
    simpa only [hgp] using P.relaxedOPFOptVal_le_bestRelaxSymmOptVal hfeas

/-- Variant of Theorem 1: restricting `(P)` to symmetric `γ' = (γ, γ)` still attains `v(SDP)`
whenever `∀ i, 0 ≤ C_{i,i}`. -/
theorem OPFProblem.bestRelaxSymmOptVal_eq_sdpOptVal (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    P.bestRelaxSymmOptVal = P.sdpOptVal :=
  le_antisymm
    (P.bestRelaxSymmOptVal_le_bestRelaxOptVal.trans_eq (P.bestRelaxOptVal_eq_sdpOptVal hC))
    ((P.sdpDualOptVal_eq_sdpOptVal hC).symm.trans_le P.sdpDualOptVal_le_bestRelaxSymmOptVal)

end SymmetricParam

section DualOptimalityAndCorollary1

variable [Fintype Ng] [Fintype Nd]

/-- Dual optimality predicate for `(D)` (`CompactRelaxationsOfOPF.tex:477, 496-498`). -/
def OPFProblem.IsSDPDualOptimal (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) : Prop :=
  P.IsSDPDualFeasible d ∧
    ∀ d' : OPFDualVars Ng Nd, P.IsSDPDualFeasible d' → P.sdpDualObjective d' ≤ P.sdpDualObjective d

lemma OPFProblem.isSDPDualOptimal_def (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) :
    P.IsSDPDualOptimal d =
      (P.IsSDPDualFeasible d ∧
        ∀ d' : OPFDualVars Ng Nd, P.IsSDPDualFeasible d' →
          P.sdpDualObjective d' ≤ P.sdpDualObjective d) := by rfl

@[simp, grind =] lemma OPFProblem.isSDPDualOptimal_iff (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) :
    P.IsSDPDualOptimal d ↔
      P.IsSDPDualFeasible d ∧
      ∀ d' : OPFDualVars Ng Nd, P.IsSDPDualFeasible d' →
        P.sdpDualObjective d' ≤ P.sdpDualObjective d := by rfl

theorem OPFProblem.IsSDPDualOptimal.isSDPDualFeasible {P : OPFProblem Ng Nd}
    {d : OPFDualVars Ng Nd} (hd : P.IsSDPDualOptimal d) : P.IsSDPDualFeasible d := hd.1

theorem OPFProblem.IsSDPDualOptimal.le {P : OPFProblem Ng Nd} {d d' : OPFDualVars Ng Nd}
    (hd : P.IsSDPDualOptimal d) (hd' : P.IsSDPDualFeasible d') :
    P.sdpDualObjective d' ≤ P.sdpDualObjective d := hd.2 d' hd'

theorem OPFProblem.isSDPDualOptimal_iff_sdpDualOptVal_eq {P : OPFProblem Ng Nd}
    {d : OPFDualVars Ng Nd} :
    P.IsSDPDualOptimal d ↔
      P.IsSDPDualFeasible d ∧ P.sdpDualOptVal = (P.sdpDualObjective d : EReal) := by
  rw [OPFProblem.isSDPDualOptimal_iff]
  refine ⟨fun ⟨hf, hle⟩ ↦ ⟨hf, le_antisymm
      (OPFProblem.sdpDualOptVal_le_iff.mpr fun d' hd' ↦
        EReal.coe_le_coe_iff.mpr (hle d' hd'))
      (P.le_sdpDualOptVal_of_feasible hf)⟩,
    fun ⟨hf, heq⟩ ↦ ⟨hf, fun d' hd' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ P.le_sdpDualOptVal_of_feasible hd')⟩⟩

/-- **Corollary 1** (given a dual optimum): any dual optimal solution `d^*` of `(D)` furnishes
parameters `(φ^*, γ'^*) = (d^*.phi, (d^*.gammaBar - d^*.gammaUnderline, ...))` solving `(P)` and
attaining `v(\overline{OPF}_{φ^*,γ'^*}) = v(P) = v(SDP)` (`CompactRelaxationsOfOPF.tex:496-498`).
-/
theorem OPFProblem.corollary1_of_isSDPDualOptimal [Nonempty (Bus Ng Nd)] (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) {d : OPFDualVars Ng Nd} (hd : P.IsSDPDualOptimal d) :
    P.IsBestRelaxParamFeasible d.phi d.gammaPrime ∧
      d.gammaPrime = Sum.elim (d.gammaBar - d.gammaUnderline) (d.gammaBar - d.gammaUnderline) ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = P.bestRelaxOptVal ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = P.bestRelaxSymmOptVal ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = P.sdpOptVal ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = (P.sdpDualObjective d : EReal) := by
  have hfeas : P.IsBestRelaxParamFeasible d.phi d.gammaPrime :=
    P.isBestRelaxParamFeasible_of_isSDPDualFeasible hd.1
  have h1 : (P.sdpDualObjective d : EReal) ≤ P.relaxedOPFOptVal d.phi d.gammaPrime :=
    P.sdpDualObjective_le_relaxedOPFOptVal hd.1
  have h2 : P.relaxedOPFOptVal d.phi d.gammaPrime ≤ P.bestRelaxOptVal :=
    P.relaxedOPFOptVal_le_bestRelaxOptVal hfeas
  have h3 : P.bestRelaxOptVal = P.sdpOptVal := P.bestRelaxOptVal_eq_sdpOptVal hC
  have h4 : P.sdpOptVal = (P.sdpDualObjective d : EReal) := by
    rw [← P.sdpDualOptVal_eq_sdpOptVal hC]
    exact (P.isSDPDualOptimal_iff_sdpDualOptVal_eq.mp hd).2
  have hrel_sdp : P.relaxedOPFOptVal d.phi d.gammaPrime = P.sdpOptVal :=
    le_antisymm (h2.trans_eq h3) (h4.symm ▸ h1)
  exact ⟨hfeas, d.gammaPrime_eq_sumElim, hrel_sdp.trans h3.symm,
    hrel_sdp.trans (P.bestRelaxSymmOptVal_eq_sdpOptVal hC).symm, hrel_sdp, hrel_sdp.trans h4⟩

end DualOptimalityAndCorollary1

section DualAttainmentSlater

variable {Ng Nd : Type*}

private lemma posDef_liftYBlock_vecMulVec_add_one {Ng : Type*} [Finite Ng] (y₀ : YVar Ng → ℝ) :
    (liftYBlock y₀ (Matrix.vecMulVec y₀ y₀ + diagMatrix (fun _ ↦ (1 : ℝ)))).PosDef := by
  classical
  let _ := Fintype.ofFinite Ng
  rw [diagMatrix_eq_diagonal, Matrix.diagonal_one]
  have hsymm : (liftYBlock y₀ (Matrix.vecMulVec y₀ y₀ + 1)).IsSymm := by
    ext (u | i) (w | j) <;> simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun v hv ↦ ?_
  let t : ℝ := v (Sum.inl ())
  let u : YVar Ng → ℝ := v ∘ Sum.inr
  have hmv_inl : (liftYBlock y₀ (Matrix.vecMulVec y₀ y₀ + 1) *ᵥ v) (Sum.inl ()) =
      t + y₀ ⬝ᵥ u := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    simp [t, u, dotProduct]
  have hmv_inr : ∀ i : YVar Ng,
      (liftYBlock y₀ (Matrix.vecMulVec y₀ y₀ + 1) *ᵥ v) (Sum.inr i) =
        y₀ i * (t + y₀ ⬝ᵥ u) + u i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [liftYBlock_inr_inl, liftYBlock_inr_inr, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsum : ∑ x : YVar Ng, y₀ i * y₀ x * v (Sum.inr x) =
        ∑ x : YVar Ng, y₀ i * (y₀ x * u x) :=
      Finset.sum_congr rfl fun x _ ↦ by dsimp [u]; ring
    rw [hsum, ← Finset.mul_sum]
    dsimp [t, u, dotProduct]
    ring
  have hquad : star v ⬝ᵥ (liftYBlock y₀ (Matrix.vecMulVec y₀ y₀ + 1) *ᵥ v) =
      (t + y₀ ⬝ᵥ u) ^ 2 + u ⬝ᵥ u := by
    rw [star_trivial, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, hmv_inl]
    simp_rw [hmv_inr]
    have hcross : ∑ x : YVar Ng, v (Sum.inr x) * (y₀ x * (t + y₀ ⬝ᵥ u) + u x) =
        (y₀ ⬝ᵥ u) * (t + y₀ ⬝ᵥ u) + u ⬝ᵥ u := by
      simp only [mul_add, Finset.sum_add_distrib]
      have h1a : ∑ x : YVar Ng, v (Sum.inr x) * (y₀ x * t) = (y₀ ⬝ᵥ u) * t := by
        rw [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [u]; ring
      have h1b : ∑ x : YVar Ng, v (Sum.inr x) * (y₀ x * (y₀ ⬝ᵥ u)) =
          (y₀ ⬝ᵥ u) * (y₀ ⬝ᵥ u) := by
        rw [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [u]; ring
      have h2 : ∑ x : YVar Ng, v (Sum.inr x) * u x = u ⬝ᵥ u :=
        Finset.sum_congr rfl fun x _ ↦ rfl
      rw [h1a, h1b, h2]
    have ht' : v (Sum.inl ()) = t := rfl
    rw [ht', hcross]
    exact (by ring : t * (t + y₀ ⬝ᵥ u) + ((y₀ ⬝ᵥ u) * (t + y₀ ⬝ᵥ u) + u ⬝ᵥ u) =
      (t + y₀ ⬝ᵥ u) ^ 2 + u ⬝ᵥ u)
  rw [hquad]
  by_cases hu : u = 0
  · have ht0 : t ≠ 0 := by
      intro ht
      apply hv
      ext (a | i)
      · cases a; exact ht
      · exact congrFun hu i
    simp only [hu, dotProduct_zero, add_zero]
    exact sq_pos_of_ne_zero ht0
  · have hune : ∃ i₀ : YVar Ng, u i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hu (funext h0)
    obtain ⟨i₀, hi₀⟩ := hune
    have hu_pos : 0 < u ⬝ᵥ u := by
      rw [dotProduct]
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    linarith [sq_nonneg (t + y₀ ⬝ᵥ u)]

private lemma minEigenvalue_mul_trace_le_symmTraceInner {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    hB.minEigenvalue * A.trace ≤ Matrix.symmTraceInner A B := by
  let μ : ℝ := hB.minEigenvalue
  have hS : (B - μ • (1 : Matrix ι ι ℝ)).IsSymm :=
    (Matrix.isHermitian_iff_isSymm.mp hB).sub (Matrix.isSymm_one.smul μ)
  have hpsd : (B - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    exact sub_nonneg.mpr (hB.minEigenvalue_mul_dotProduct_le x)
  have htr : 0 ≤ Matrix.symmTraceInner A (B - μ • (1 : Matrix ι ι ℝ)) :=
    hA.symmTraceInner_nonneg hpsd
  rw [Matrix.symmTraceInner_sub_right, Matrix.symmTraceInner_smul_right] at htr
  have h1 : Matrix.symmTraceInner A (1 : Matrix ι ι ℝ) = A.trace := by
    rw [Matrix.symmTraceInner_def, Matrix.mul_one]
  rw [h1] at htr
  linarith

private lemma dualTopBlock_offDiag_sq_le {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    {P : OPFProblem Ng Nd} {d : OPFDualVars Ng Nd} (htop : (P.dualTopBlock d).PosSemidef)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (k : YVar Ng) :
    P.dualLinSlack d k ^ 2 ≤ 4 * P.costBlock k k * d.rho := by
  classical
  have hc_nn : 0 ≤ P.costBlock k k := by
    rw [OPFProblem.costBlock_def, diagMatrix_eq_diagonal]
    rcases k with i | i <;> simp [hC i]
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hlin0 : P.dualLinSlack d k = 0 := by
      by_contra hne
      let s : ℝ := -(d.rho + 1) / P.dualLinSlack d k
      let y : YVar Ng → ℝ := fun j ↦ if j = k then s else 0
      have hq := htop.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) y)
      rw [star_trivial, P.dualTopBlock_dotProduct_mulVec, one_pow, one_mul, one_mul] at hq
      have hy_cost : ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 = 0 := by
        rcases k with i₀ | i₀
        · simp only [y, Sum.inl.injEq]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          split_ifs with hi
          · subst hi
            have hc' : P.costQuad i = 0 := by
              simpa [OPFProblem.costBlock_def, diagMatrix_eq_diagonal] using hc0.symm
            simp [hc']
          · simp
        · simp [y]
      have hdot : P.dualLinSlack d ⬝ᵥ y = s * P.dualLinSlack d k := by
        simp [dotProduct, y, Finset.sum_ite_eq', Finset.mem_univ, mul_comm]
      have hmul : s * P.dualLinSlack d k = -(d.rho + 1) := by
        dsimp [s]; field_simp [hne]
      rw [hy_cost, hdot, hmul] at hq
      linarith
    rw [hlin0, ← hc0]
    norm_num
  · let t : ℝ := 2 * P.costBlock k k
    let y : YVar Ng → ℝ := fun j ↦ if j = k then -P.dualLinSlack d k else 0
    have hq := htop.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Unit ↦ t) y)
    rw [star_trivial, P.dualTopBlock_dotProduct_mulVec] at hq
    have hy_cost : ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 =
        P.costBlock k k * P.dualLinSlack d k ^ 2 := by
      rcases k with i₀ | i₀
      · have heq : P.costBlock (Sum.inl i₀) (Sum.inl i₀) = P.costQuad i₀ := by
          simp [OPFProblem.costBlock_def, diagMatrix_eq_diagonal]
        rw [heq, Finset.sum_eq_single i₀]
        · simp only [y, ↓reduceIte, neg_sq]
        · intro i _ hne
          have hyi : y (Sum.inl i) = 0 := by simp [y, hne]
          rw [hyi]
          ring
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      · have heq : P.costBlock (Sum.inr i₀) (Sum.inr i₀) = 0 := by
          simp [OPFProblem.costBlock_def, diagMatrix_eq_diagonal]
        rw [heq, zero_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hyi : y (Sum.inl i) = 0 := by simp [y]
        rw [hyi]
        ring
    have hdot : P.dualLinSlack d ⬝ᵥ y = -(P.dualLinSlack d k ^ 2) := by
      simp [dotProduct, y, Finset.sum_ite_eq', Finset.mem_univ]
      ring
    rw [hy_cost, hdot] at hq
    have hfac : t ^ 2 * d.rho + t * -(P.dualLinSlack d k ^ 2) +
          P.costBlock k k * P.dualLinSlack d k ^ 2 =
        P.costBlock k k * (4 * P.costBlock k k * d.rho - P.dualLinSlack d k ^ 2) := by
      dsimp [t]; ring
    rw [hfac] at hq
    have hnn := nonneg_of_mul_nonneg_right hq hc_pos
    linarith

private lemma posSemidef_entry_abs_le_trace {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (k l : ι) : |A k l| ≤ A.trace := by
  classical
  have hdiag_le : ∀ m : ι, A m m ≤ A.trace := fun m ↦
    Finset.single_le_sum (fun j _ ↦ hA.diag_nonneg (i := j)) (Finset.mem_univ m)
  have hsq : A k l ^ 2 ≤ A k k * A l l := by
    rcases eq_or_ne k l with rfl | hkl
    · rw [sq]
    have hsym : A l k = A k l := ((Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply l k).symm
    rcases (hA.diag_nonneg (i := l)).eq_or_lt with h0 | hpos
    · by_contra! hgt
      have hne : A k l ≠ 0 := fun hkl0 ↦ by
        nlinarith [mul_nonneg (hA.diag_nonneg (i := k)) (hA.diag_nonneg (i := l)),
          sq_nonneg (A k l)]
      let s : ℝ := -(A k k + 1) / (2 * A k l)
      let v : ι → ℝ := fun m ↦ (if m = k then 1 else 0) + (if m = l then s else 0)
      have hnn := hA.dotProduct_mulVec_nonneg v
      rw [star_trivial] at hnn
      have hmv : ∀ m : ι, (A *ᵥ v) m = A m k + s * A m l := fun m ↦ by
        simp [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ]
        ring
      have hquad : v ⬝ᵥ (A *ᵥ v) = A k k + 2 * s * A k l + s ^ 2 * A l l := by
        simp [dotProduct, v, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, hmv, hsym]
        ring
      have heval : A k k + 2 * s * A k l + s ^ 2 * A l l = -1 := by
        rw [← h0]; dsimp [s]; field_simp [hne]; ring
      linarith
    · let v : ι → ℝ := fun m ↦ (if m = k then A l l else 0) + (if m = l then -A k l else 0)
      have hnn := hA.dotProduct_mulVec_nonneg v
      rw [star_trivial] at hnn
      have hmv : ∀ m : ι, (A *ᵥ v) m = A m k * A l l - A m l * A k l := fun m ↦ by
        simp [Matrix.mulVec, dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ]
        ring
      have hquad : v ⬝ᵥ (A *ᵥ v) = A l l * (A k k * A l l - A k l ^ 2) := by
        simp [dotProduct, v, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, hmv, hsym]
        ring
      rw [hquad] at hnn
      nlinarith
  have htr_nn : 0 ≤ A.trace := Finset.sum_nonneg fun j _ ↦ hA.diag_nonneg (i := j)
  have hsq2 : A k l ^ 2 ≤ A.trace ^ 2 := by
    calc A k l ^ 2 ≤ A k k * A l l := hsq
      _ ≤ A.trace * A.trace := mul_le_mul (hdiag_le k) (hdiag_le l) (hA.diag_nonneg) htr_nn
      _ = A.trace ^ 2 := (sq _).symm
  exact (sq_le_sq₀ (abs_nonneg _) htr_nn).mp (by simpa [sq_abs] using hsq2)

private lemma duality_gap_identity {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) {y₀ : YVar Ng → ℝ}
    {Y₀ : Matrix (YVar Ng) (YVar Ng) ℝ} {X₀ : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ}
    (heq : ∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X₀ + P.linVec r ⬝ᵥ y₀ =
      P.rhsVal r) :
    P.sdpObjective Y₀ y₀ - P.sdpDualObjective d =
      Matrix.symmTraceInner (P.dualTopBlock d) (liftYBlock y₀ Y₀) +
      Matrix.symmTraceInner (P.dualBotBlock d) X₀ +
      ∑ i : Ng, (d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) +
        d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) +
        d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) +
        d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i))) +
      ∑ b : Bus Ng Nd, (d.gammaUnderline b *
          (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) +
        d.gammaBar b *
          (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b)))) := by
  classical
  rw [P.dualTopBlock_symmTraceInner_liftYBlock, OPFProblem.dualBotBlock_def,
    Matrix.symmTraceInner_add_left, Matrix.symmTraceInner_sum_left]
  simp only [Matrix.symmTraceInner_smul_left]
  have hdiagX : Matrix.symmTraceInner (diagMatrix d.gammaPrime) X₀ =
      ∑ b : Bus Ng Nd, (d.gammaBar b - d.gammaUnderline b) *
        (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b)) := by
    simp only [diagMatrix_eq_diagonal, Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr]
      ring
  have hslack : P.dualLinSlack d ⬝ᵥ y₀ =
      ∑ i : Ng, P.costLin i * y₀ (Sum.inl i) +
      ∑ i : Ng, (d.thetaBarP i * y₀ (Sum.inl i) - d.thetaUnderlineP i * y₀ (Sum.inl i) +
        d.thetaBarQ i * y₀ (Sum.inr i) - d.thetaUnderlineQ i * y₀ (Sum.inr i)) +
      ∑ r : Constr Ng Nd, d.phi r * (P.linVec r ⬝ᵥ y₀) := by
    have h1 : ∀ k : YVar Ng, P.dualLinSlack d k * y₀ k =
        P.costVec k * y₀ k + (d.thetaBar k * y₀ k - d.thetaUnderline k * y₀ k) +
          ∑ r : Constr Ng Nd, d.phi r * (P.linVec r k * y₀ k) := fun k ↦ by
      simp only [OPFProblem.dualLinSlack_apply, add_mul, sub_mul, Finset.sum_mul, mul_assoc]
      ring
    simp only [dotProduct]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Fintype.sum_sum_type]; simp
      · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
  have heq_phi : ∑ r : Constr Ng Nd, d.phi r * (P.linVec r ⬝ᵥ y₀) +
      ∑ r : Constr Ng Nd, d.phi r * Matrix.symmTraceInner (P.quadMat r) X₀ =
      ∑ r : Constr Ng Nd, d.phi r * P.rhsVal r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc d.phi r * (P.linVec r ⬝ᵥ y₀) + d.phi r * Matrix.symmTraceInner (P.quadMat r) X₀
        = d.phi r * (Matrix.symmTraceInner (P.quadMat r) X₀ + P.linVec r ⬝ᵥ y₀) := by ring
      _ = d.phi r * P.rhsVal r := by rw [heq r]
  have hobj_eq : ∑ i : Ng, P.costQuad i * Y₀ (Sum.inl i) (Sum.inl i) +
      ∑ i : Ng, P.costLin i * y₀ (Sum.inl i) = P.sdpObjective Y₀ y₀ := by
    rw [OPFProblem.sdpObjective_def, ← Finset.sum_add_distrib]
  have hth_eq : ∑ i : Ng, (d.thetaBarP i * y₀ (Sum.inl i) - d.thetaUnderlineP i * y₀ (Sum.inl i) +
        d.thetaBarQ i * y₀ (Sum.inr i) - d.thetaUnderlineQ i * y₀ (Sum.inr i)) +
      ∑ i : Ng, (d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) +
        d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) +
        d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) +
        d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i))) =
      -∑ i : Ng, (d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
        d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgam_eq : ∑ b : Bus Ng Nd, (d.gammaBar b - d.gammaUnderline b) *
        (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b)) +
      ∑ b : Bus Ng Nd, (d.gammaUnderline b *
          (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) +
        d.gammaBar b *
          (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b)))) =
      -∑ b : Bus Ng Nd, (d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hdiagX, hslack, OPFProblem.sdpDualObjective_def]
  linarith [heq_phi, hobj_eq, hth_eq, hgam_eq]

private abbrev DualVec (Ng Nd : Type*) :=
  EuclideanSpace ℝ (Constr Ng Nd) × (Bus Ng Nd → ℝ) × (Bus Ng Nd → ℝ) ×
    (Ng → ℝ) × (Ng → ℝ) × (Ng → ℝ) × (Ng → ℝ) × ℝ

private def toDualVec {Ng Nd : Type*} (d : OPFDualVars Ng Nd) : DualVec Ng Nd :=
  (WithLp.toLp 2 d.phi, d.gammaBar, d.gammaUnderline, d.thetaBarP, d.thetaUnderlineP,
    d.thetaBarQ, d.thetaUnderlineQ, d.rho)

private def ofDualVec {Ng Nd : Type*} (v : DualVec Ng Nd) : OPFDualVars Ng Nd :=
  { phi := v.1.ofLp
    gammaBar := v.2.1
    gammaUnderline := v.2.2.1
    thetaBarP := v.2.2.2.1
    thetaUnderlineP := v.2.2.2.2.1
    thetaBarQ := v.2.2.2.2.2.1
    thetaUnderlineQ := v.2.2.2.2.2.2.1
    rho := v.2.2.2.2.2.2.2 }

private lemma continuous_dualBlockMatrix_entry {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    (P : OPFProblem Ng Nd) (a b : (Unit ⊕ YVar Ng) ⊕ XVar Ng Nd) :
    Continuous (fun v : DualVec Ng Nd ↦ P.dualBlockMatrix (ofDualVec v) a b) := by
  have hc_phi : ∀ r : Constr Ng Nd, Continuous (fun v : DualVec Ng Nd ↦ v.1.ofLp r) := fun r ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) r).comp continuous_fst
  have hc_gb : ∀ k : Bus Ng Nd, Continuous (fun v : DualVec Ng Nd ↦ v.2.1 k) := fun k ↦
    (continuous_apply k).comp (continuous_fst.comp continuous_snd)
  have hc_gu : ∀ k : Bus Ng Nd, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.1 k) := fun k ↦
    (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hc_tbp : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.1 i) := fun i ↦
    (continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hc_tup : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.1 i) := fun i ↦
    (continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hc_tbq : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.1 i) := fun i ↦
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have hc_tuq : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.2.1 i) := fun i ↦
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  have hc_rho : Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have hc_slack : ∀ k : YVar Ng,
      Continuous (fun v : DualVec Ng Nd ↦ P.dualLinSlack (ofDualVec v) k) := fun k ↦ by
    rcases k with i | i
    · simp only [P.dualLinSlack_inl, ofDualVec]
      exact ((continuous_const.add (hc_tbp i)).sub (hc_tup i)).add (hc_phi (Sum.inl (Sum.inl i)))
    · simp only [P.dualLinSlack_inr, ofDualVec]
      exact ((hc_tbq i).sub (hc_tuq i)).add (hc_phi (Sum.inr (Sum.inl i)))
  simp only [OPFProblem.dualBlockMatrix_def]
  rcases a with (u | i) | k <;> rcases b with (w | j) | l
  · simp only [Matrix.fromBlocks_apply₁₁, OPFProblem.dualTopBlock_inl_inl, ofDualVec]
    exact hc_rho
  · simp only [Matrix.fromBlocks_apply₁₁, OPFProblem.dualTopBlock_inl_inr]
    exact continuous_const.mul (hc_slack j)
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; exact continuous_const
  · simp only [Matrix.fromBlocks_apply₁₁, OPFProblem.dualTopBlock_inr_inl]
    exact continuous_const.mul (hc_slack i)
  · simp only [Matrix.fromBlocks_apply₁₁, OPFProblem.dualTopBlock_inr_inr]
    exact continuous_const
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; exact continuous_const
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; exact continuous_const
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; exact continuous_const
  · simp only [Matrix.fromBlocks_apply₂₂, OPFProblem.dualBotBlock_def, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (continuous_finsetSum _ fun r _ ↦ (hc_phi r).mul continuous_const).add ?_
    classical
    by_cases hkl : k = l
    · subst hkl
      simp only [diagMatrix_apply_same, ofDualVec]
      rcases k with b | b
      · simp only [OPFDualVars.gammaPrime_inl]
        exact (hc_gb b).sub (hc_gu b)
      · simp only [OPFDualVars.gammaPrime_inr]
        exact (hc_gb b).sub (hc_gu b)
    · simp only [diagMatrix_apply_ne _ hkl]
      exact continuous_const

private lemma dualBotBlock_isSymm {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) : (P.dualBotBlock d).IsSymm := by
  classical
  rw [OPFProblem.dualBotBlock_def, diagMatrix_eq_diagonal, Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_sum, (Matrix.isSymm_diagonal _).eq]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Matrix.transpose_smul, (P.isSymm_quadMat r).eq]

private lemma dualBlockMatrix_isSymm {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) : (P.dualBlockMatrix d).IsSymm := by
  simp only [OPFProblem.dualBlockMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, (P.dualTopBlock_isSymm d).eq, (dualBotBlock_isSymm P d).eq]

variable [Fintype Ng] [Fintype Nd]

/-- Under `∀ i, 0 ≤ C_{i,i}` and `P.HasSDPPrimalSlater`, an optimal solution `d^*` of `(D)`
exists and attains `v(D) = v(SDP)` (`CompactRelaxationsOfOPF.tex:496-498`). -/
theorem OPFProblem.exists_isSDPDualOptimal_of_hasSDPPrimalSlater (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (hslater : P.HasSDPPrimalSlater) :
    ∃ d : OPFDualVars Ng Nd, P.IsSDPDualOptimal d := by
  classical
  rcases isEmpty_or_nonempty (Bus Ng Nd) with hempty | hne
  · have hNg : IsEmpty Ng := ⟨fun i ↦ hempty.false (Sum.inl i)⟩
    obtain ⟨d₀, hd₀⟩ := P.exists_isSDPDualFeasible_of_costQuad_nonneg hC
    let d : OPFDualVars Ng Nd := { d₀ with rho := 0 }
    have htop0 : P.dualTopBlock d = 0 := by
      ext (u | i) (v | j)
      · cases u; cases v; simp [d]
      · exact hNg.elim (Sum.rec id id j)
      · exact hNg.elim (Sum.rec id id i)
      · exact hNg.elim (Sum.rec id id i)
    have hbot0 : P.dualBotBlock d = 0 := by
      ext k l; exact False.elim (hempty.false (busOfXVar k))
    have hfeas : P.IsSDPDualFeasible d := by
      rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
        Matrix.posSemidef_fromBlocks_zero_iff]
      exact ⟨⟨htop0 ▸ Matrix.PosSemidef.zero, hbot0 ▸ Matrix.PosSemidef.zero⟩,
        fun b ↦ False.elim (hempty.false b), fun i ↦ False.elim (hNg.false i)⟩
    refine ⟨d, hfeas, fun d' hd' ↦ ?_⟩
    rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
      Matrix.posSemidef_fromBlocks_zero_iff] at hd'
    have hrho_nn : 0 ≤ d'.rho := by
      simpa using hd'.1.1.diag_nonneg (i := Sum.inl ())
    simp only [OPFProblem.sdpDualObjective_def, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add, sub_zero, zero_sub, d]
    linarith
  · rw [OPFProblem.hasSDPPrimalSlater_iff] at hslater
    obtain ⟨y₀, X₀, heq, hv_s, hp_s, hq_s, hX₀_pd⟩ := hslater
    let Y₀ : Matrix (YVar Ng) (YVar Ng) ℝ := Matrix.vecMulVec y₀ y₀ + diagMatrix (fun _ ↦ (1 : ℝ))
    have hL_pd := posDef_liftYBlock_vecMulVec_add_one y₀
    let μY : ℝ := hL_pd.isHermitian.minEigenvalue
    have hμY : 0 < μY := hL_pd.minEigenvalue_pos
    let μX : ℝ := hX₀_pd.isHermitian.minEigenvalue
    have hμX : 0 < μX := hX₀_pd.minEigenvalue_pos
    obtain ⟨d₀, hd₀⟩ := P.exists_isSDPDualFeasible_of_costQuad_nonneg hC
    let Gap : ℝ := P.sdpObjective Y₀ y₀ - P.sdpDualObjective d₀
    have hgap_expr : ∀ d : OPFDualVars Ng Nd,
        P.sdpObjective Y₀ y₀ - P.sdpDualObjective d =
          Matrix.symmTraceInner (P.dualTopBlock d) (liftYBlock y₀ Y₀) +
          Matrix.symmTraceInner (P.dualBotBlock d) X₀ +
          ∑ i : Ng, (d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) +
            d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) +
            d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) +
            d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i))) +
          ∑ b : Bus Ng Nd, (d.gammaUnderline b *
              (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) +
            d.gammaBar b *
              (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b)))) :=
      fun d ↦ duality_gap_identity P d heq
    let E := EuclideanSpace ℝ (Constr Ng Nd)
    let W := EuclideanSpace ℝ ((XVar Ng Nd × XVar Ng Nd) ⊕ YVar Ng)
    let T : E →ₗ[ℝ] W :=
      { toFun v := WithLp.toLp 2 <| Sum.elim
          (fun p : XVar Ng Nd × XVar Ng Nd ↦ (∑ r : Constr Ng Nd, v.ofLp r • P.quadMat r) p.1 p.2)
          (fun j : YVar Ng ↦ (∑ r : Constr Ng Nd, v.ofLp r • P.linVec r) j)
        map_add' u v := by
          dsimp only [E, W]
          ext (⟨k, l⟩ | j)
          · simp only [PiLp.add_apply, Sum.elim_inl, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul, add_mul, Finset.sum_add_distrib]
          · simp only [PiLp.add_apply, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, add_mul, Finset.sum_add_distrib]
        map_smul' a u := by
          dsimp only [E, W]
          ext (⟨k, l⟩ | j)
          · simp only [PiLp.smul_apply, Sum.elim_inl, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
          · simp only [PiLp.smul_apply, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    let K : Submodule ℝ E := LinearMap.ker T
    have hT_cont : Continuous T := LinearMap.continuous_of_finiteDimensional T
    have hcoerce : ∃ M : ℝ, 0 < M ∧ ∀ v : E, v ∈ Kᗮ → ‖v‖ ≤ M * ‖T v‖ := by
      let S : Set E := Metric.sphere (0 : E) 1 ∩ (Kᗮ : Set E)
      by_cases hSne : S.Nonempty
      · have hScomp : IsCompact S :=
          (isCompact_sphere (0 : E) 1).inter_right (Submodule.isClosed_of_finiteDimensional Kᗮ)
        have hcont_norm : Continuous (fun v : E ↦ ‖T v‖) := hT_cont.norm
        obtain ⟨w₀, hw₀S, hw₀min⟩ := hScomp.exists_isMinOn hSne hcont_norm.continuousOn
        have hw₀_norm1 : ‖w₀‖ = 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hw₀S.1
        have hTw₀_pos : 0 < ‖T w₀‖ := by
          refine norm_pos_iff.mpr fun hT0 ↦ ?_
          have hw₀K : w₀ ∈ K := LinearMap.mem_ker.mpr hT0
          have hw₀0 : w₀ = 0 := Submodule.disjoint_def.mp K.orthogonal_disjoint w₀ hw₀K hw₀S.2
          rw [hw₀0, norm_zero] at hw₀_norm1
          exact zero_ne_one hw₀_norm1
        refine ⟨(‖T w₀‖)⁻¹, inv_pos.mpr hTw₀_pos, fun v hv ↦ ?_⟩
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let u : E := (‖v‖⁻¹) • v
          have huS : u ∈ S := ⟨by
              rw [Metric.mem_sphere, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne'],
            Kᗮ.smul_mem _ hv⟩
          have hle : ‖T w₀‖ ≤ ‖T u‖ := hw₀min huS
          have hTu : ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le)]
          rw [hTu] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hTw₀_pos).le
          rw [inv_mul_cancel₀ hTw₀_pos.ne'] at hmul
          have hmul2 := mul_le_mul_of_nonneg_left hmul hvn.le
          rw [mul_one, mul_left_comm, mul_inv_cancel_left₀ hvn.ne'] at hmul2
          exact hmul2
      · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
        by_cases hv0 : v = 0
        · simp [hv0]
        · exfalso
          apply hSne
          have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          refine ⟨(‖v‖⁻¹) • v, ?_, Kᗮ.smul_mem _ hv⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    obtain ⟨Mφ, hMφ_pos, hMφ⟩ := hcoerce
    have hproj : ∀ d : OPFDualVars Ng Nd,
        ∃ d' : OPFDualVars Ng Nd,
          (WithLp.toLp 2 d'.phi : E) ∈ Kᗮ ∧
          P.dualLinSlack d' = P.dualLinSlack d ∧
          P.dualTopBlock d' = P.dualTopBlock d ∧
          P.dualBotBlock d' = P.dualBotBlock d ∧
          P.sdpDualObjective d' = P.sdpDualObjective d ∧
          d'.gammaBar = d.gammaBar ∧ d'.gammaUnderline = d.gammaUnderline ∧
          d'.thetaBarP = d.thetaBarP ∧ d'.thetaUnderlineP = d.thetaUnderlineP ∧
          d'.thetaBarQ = d.thetaBarQ ∧ d'.thetaUnderlineQ = d.thetaUnderlineQ ∧
          d'.rho = d.rho := by
      intro d
      let u : E := WithLp.toLp 2 d.phi
      let pK : E := K.starProjection u
      let v : E := u - pK
      have hv_orth : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (K := K) u
      have huv_ker : u - v ∈ K := by
        have hsub : u - v = pK := by dsimp [v]; abel
        rw [hsub]
        exact K.starProjection_apply_mem u
      have hTu : T (u - v) = 0 := LinearMap.mem_ker.mp huv_ker
      have hT_eq : T v = T u := by
        have hsub : T u - T v = 0 := by rw [← map_sub]; exact hTu
        exact (sub_eq_zero.mp hsub).symm
      have hquad_eq : ∑ r : Constr Ng Nd, v.ofLp r • P.quadMat r =
          ∑ r : Constr Ng Nd, d.phi r • P.quadMat r := by
        ext k l
        have hkl := congrFun (congrArg WithLp.ofLp hT_eq) (Sum.inl (k, l))
        simpa [T, u] using hkl
      have hlin_eq : ∑ r : Constr Ng Nd, v.ofLp r • P.linVec r =
          ∑ r : Constr Ng Nd, d.phi r • P.linVec r := by
        ext j
        have hj := congrFun (congrArg WithLp.ofLp hT_eq) (Sum.inr j)
        simpa [T, u] using hj
      have hrhs_eq : ∑ r : Constr Ng Nd, v.ofLp r * P.rhsVal r =
          ∑ r : Constr Ng Nd, d.phi r * P.rhsVal r := by
        have hsum_diff : ∑ r : Constr Ng Nd, (d.phi r - v.ofLp r) * P.rhsVal r = 0 := by
          have hexp : ∀ r : Constr Ng Nd, P.rhsVal r =
              Matrix.symmTraceInner (P.quadMat r) X₀ + P.linVec r ⬝ᵥ y₀ :=
            fun r ↦ (heq r).symm
          simp_rw [hexp, mul_add]
          rw [Finset.sum_add_distrib]
          have h1 : ∑ r : Constr Ng Nd, (d.phi r - v.ofLp r) *
                Matrix.symmTraceInner (P.quadMat r) X₀ =
              Matrix.symmTraceInner (∑ r : Constr Ng Nd, (d.phi r - v.ofLp r) • P.quadMat r)
                X₀ := by
            rw [Matrix.symmTraceInner_sum_left]
            exact Finset.sum_congr rfl fun r _ ↦ (Matrix.symmTraceInner_smul_left _ _ _).symm
          have h2 : ∑ r : Constr Ng Nd, (d.phi r - v.ofLp r) * (P.linVec r ⬝ᵥ y₀) =
              (∑ r : Constr Ng Nd, (d.phi r - v.ofLp r) • P.linVec r) ⬝ᵥ y₀ := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have hmat0 : ∑ r : Constr Ng Nd, (d.phi r - v.ofLp r) • P.quadMat r = 0 := by
            simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [hquad_eq, sub_self]
          have hlin0 : ∑ r : Constr Ng Nd, (d.phi r - v.ofLp r) • P.linVec r = 0 := by
            simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [hlin_eq, sub_self]
          rw [h1, h2, hmat0, hlin0, Matrix.symmTraceInner_zero_left, zero_dotProduct, add_zero]
        simp_rw [sub_mul, Finset.sum_sub_distrib] at hsum_diff
        linarith
      let d' : OPFDualVars Ng Nd := { d with phi := v.ofLp }
      have htb' : d'.thetaBar = d.thetaBar := by ext (i | i) <;> simp [d']
      have htu' : d'.thetaUnderline = d.thetaUnderline := by ext (i | i) <;> simp [d']
      have hgp' : d'.gammaPrime = d.gammaPrime := by ext (b | b) <;> simp [d']
      have hslack' : P.dualLinSlack d' = P.dualLinSlack d := by
        rw [OPFProblem.dualLinSlack_def, OPFProblem.dualLinSlack_def]
        dsimp [d']; rw [htb', htu', hlin_eq]
      have htop' : P.dualTopBlock d' = P.dualTopBlock d := by
        ext (a | i) (b | j)
        · simp [d']
        · simp only [OPFProblem.dualTopBlock_inl_inr, hslack']
        · simp only [OPFProblem.dualTopBlock_inr_inl, hslack']
        · simp only [OPFProblem.dualTopBlock_inr_inr]
      have hbot' : P.dualBotBlock d' = P.dualBotBlock d := by
        rw [OPFProblem.dualBotBlock_def, OPFProblem.dualBotBlock_def]
        dsimp [d']; rw [hquad_eq, hgp']
      have hobj' : P.sdpDualObjective d' = P.sdpDualObjective d := by
        rw [OPFProblem.sdpDualObjective_def, OPFProblem.sdpDualObjective_def]
        dsimp [d']; rw [hrhs_eq]
      exact ⟨d', hv_orth, hslack', htop', hbot', hobj', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let R_rho : ℝ := max (Gap / μY - ∑ i : Ng, P.costQuad i) 0
    let R_gp : Bus Ng Nd → ℝ := fun b ↦
      Gap / (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) +
      Gap / (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b)))
    let B_mat : ℝ := Gap / μX + ∑ b : Bus Ng Nd, R_gp b
    let B_lin : ℝ := ∑ i : Ng, |P.costLin i| +
      ∑ i : Ng, (Gap / (y₀ (Sum.inl i) - P.pMin i) + Gap / (P.pMax i - y₀ (Sum.inl i)) +
        Gap / (y₀ (Sum.inr i) - P.qMin i) + Gap / (P.qMax i - y₀ (Sum.inr i))) +
      ∑ j : YVar Ng, (1 + 4 * P.costBlock j j + R_rho)
    let B_T : ℝ := Real.sqrt (∑ _ : XVar Ng Nd × XVar Ng Nd, B_mat ^ 2 + ∑ _ : YVar Ng, B_lin ^ 2)
    let B_phi : ℝ := Mφ * B_T
    have hbound : ∀ d : OPFDualVars Ng Nd, P.IsSDPDualFeasible d →
        P.sdpDualObjective d₀ ≤ P.sdpDualObjective d →
        (WithLp.toLp 2 d.phi : E) ∈ Kᗮ →
        ‖(WithLp.toLp 2 d.phi : E)‖ ≤ B_phi ∧
        (0 ≤ d.rho ∧ d.rho ≤ R_rho) ∧
        (∀ b : Bus Ng Nd, 0 ≤ d.gammaBar b ∧
          d.gammaBar b ≤ Gap / (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) +
            X₀ (Sum.inr b) (Sum.inr b)))) ∧
        (∀ b : Bus Ng Nd, 0 ≤ d.gammaUnderline b ∧
          d.gammaUnderline b ≤ Gap / (X₀ (Sum.inl b) (Sum.inl b) +
            X₀ (Sum.inr b) (Sum.inr b) - P.vMin b)) ∧
        (∀ i : Ng, 0 ≤ d.thetaBarP i ∧ d.thetaBarP i ≤ Gap / (P.pMax i - y₀ (Sum.inl i))) ∧
        (∀ i : Ng, 0 ≤ d.thetaUnderlineP i ∧
          d.thetaUnderlineP i ≤ Gap / (y₀ (Sum.inl i) - P.pMin i)) ∧
        (∀ i : Ng, 0 ≤ d.thetaBarQ i ∧ d.thetaBarQ i ≤ Gap / (P.qMax i - y₀ (Sum.inr i))) ∧
        (∀ i : Ng, 0 ≤ d.thetaUnderlineQ i ∧
          d.thetaUnderlineQ i ≤ Gap / (y₀ (Sum.inr i) - P.qMin i)) := by
      intro d hd hge hK
      have hgap_le : P.sdpObjective Y₀ y₀ - P.sdpDualObjective d ≤ Gap := by dsimp [Gap]; linarith
      rw [hgap_expr d] at hgap_le
      rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
        Matrix.posSemidef_fromBlocks_zero_iff] at hd
      have htrY_nn : 0 ≤ Matrix.symmTraceInner (P.dualTopBlock d) (liftYBlock y₀ Y₀) :=
        hd.1.1.symmTraceInner_nonneg hL_pd.posSemidef
      have htrX_nn : 0 ≤ Matrix.symmTraceInner (P.dualBotBlock d) X₀ :=
        hd.1.2.symmTraceInner_nonneg hX₀_pd.posSemidef
      have hth_terms_nn : ∀ i : Ng,
          0 ≤ d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) +
            d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) +
            d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) +
            d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i)) := fun i ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hd.2.2 i
        obtain ⟨hp1, hp2⟩ := hp_s i
        obtain ⟨hq1, hq2⟩ := hq_s i
        nlinarith
      have hgam_terms_nn : ∀ b : Bus Ng Nd,
          0 ≤ d.gammaUnderline b *
              (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) +
            d.gammaBar b *
              (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b))) := fun b ↦ by
        obtain ⟨h1, h2⟩ := hd.2.1 b
        obtain ⟨hv1, hv2⟩ := hv_s b
        nlinarith
      have hth_sum_nn : (0 : ℝ) ≤ ∑ i : Ng,
          (d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) +
            d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) +
            d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) +
            d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i))) :=
        Finset.sum_nonneg fun i _ ↦ hth_terms_nn i
      have hgam_sum_nn : (0 : ℝ) ≤ ∑ b : Bus Ng Nd,
          (d.gammaUnderline b *
              (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) +
            d.gammaBar b *
              (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b)))) :=
        Finset.sum_nonneg fun b _ ↦ hgam_terms_nn b
      have htrY_le : Matrix.symmTraceInner (P.dualTopBlock d) (liftYBlock y₀ Y₀) ≤ Gap := by
        linarith
      have htrX_le : Matrix.symmTraceInner (P.dualBotBlock d) X₀ ≤ Gap := by linarith
      have htop_tr : (P.dualTopBlock d).trace = d.rho + ∑ i : Ng, P.costQuad i := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Fintype.sum_unique,
          OPFProblem.dualTopBlock_inl_inl, OPFProblem.dualTopBlock_inr_inr,
          OPFProblem.costBlock_def, diagMatrix_apply_same, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, Finset.sum_const_zero, add_zero]
      have hrho_nn : 0 ≤ d.rho := by simpa using hd.1.1.diag_nonneg (i := Sum.inl ())
      have hrho_le : d.rho ≤ R_rho := by
        have h1 := minEigenvalue_mul_trace_le_symmTraceInner hd.1.1 hL_pd.isHermitian
        change μY * (P.dualTopBlock d).trace ≤ _ at h1
        rw [htop_tr] at h1
        have h2 : μY * (d.rho + ∑ i : Ng, P.costQuad i) ≤ Gap := h1.trans htrY_le
        have h3 : d.rho + ∑ i : Ng, P.costQuad i ≤ Gap / μY := (le_div_iff₀ hμY).mpr (by linarith)
        exact le_trans (by linarith) (le_max_left _ _)
      have hbot_tr_le : (P.dualBotBlock d).trace ≤ Gap / μX := by
        have h1 := minEigenvalue_mul_trace_le_symmTraceInner hd.1.2 hX₀_pd.isHermitian
        change μX * (P.dualBotBlock d).trace ≤ _ at h1
        exact (le_div_iff₀ hμX).mpr (by linarith [h1.trans htrX_le])
      have hgam_bd : ∀ b : Bus Ng Nd, 0 ≤ d.gammaBar b ∧
          d.gammaBar b ≤ Gap / (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) +
            X₀ (Sum.inr b) (Sum.inr b))) := fun b ↦ by
        obtain ⟨hb1, hb2⟩ := hd.2.1 b
        obtain ⟨hv1, hv2⟩ := hv_s b
        have hsingle : d.gammaBar b *
              (P.vMax b - (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b))) ≤ Gap := by
          have hsum := Finset.single_le_sum (fun b' _ ↦ hgam_terms_nn b') (Finset.mem_univ b)
          linarith [mul_nonneg hb2 (sub_pos.mpr hv1).le]
        exact ⟨hb1, (le_div_iff₀ (sub_pos.mpr hv2)).mpr hsingle⟩
      have hgamU_bd : ∀ b : Bus Ng Nd, 0 ≤ d.gammaUnderline b ∧
          d.gammaUnderline b ≤ Gap / (X₀ (Sum.inl b) (Sum.inl b) +
            X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) := fun b ↦ by
        obtain ⟨hb1, hb2⟩ := hd.2.1 b
        obtain ⟨hv1, hv2⟩ := hv_s b
        have hsingle : d.gammaUnderline b *
              (X₀ (Sum.inl b) (Sum.inl b) + X₀ (Sum.inr b) (Sum.inr b) - P.vMin b) ≤ Gap := by
          have hsum := Finset.single_le_sum (fun b' _ ↦ hgam_terms_nn b') (Finset.mem_univ b)
          linarith [mul_nonneg hb1 (sub_pos.mpr hv2).le]
        exact ⟨hb2, (le_div_iff₀ (sub_pos.mpr hv1)).mpr hsingle⟩
      have hthP_bd : ∀ i : Ng, 0 ≤ d.thetaBarP i ∧
          d.thetaBarP i ≤ Gap / (P.pMax i - y₀ (Sum.inl i)) := fun i ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hd.2.2 i
        obtain ⟨hp1, hp2⟩ := hp_s i
        obtain ⟨hq1, hq2⟩ := hq_s i
        have hsingle : d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) ≤ Gap := by
          have hsum := Finset.single_le_sum (fun i' _ ↦ hth_terms_nn i') (Finset.mem_univ i)
          have ha1 : 0 ≤ d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) :=
            mul_nonneg h2 (sub_pos.mpr hp1).le
          have ha2 : 0 ≤ d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) :=
            mul_nonneg h4 (sub_pos.mpr hq1).le
          have ha3 : 0 ≤ d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i)) :=
            mul_nonneg h3 (sub_pos.mpr hq2).le
          linarith
        exact ⟨h1, (le_div_iff₀ (sub_pos.mpr hp2)).mpr hsingle⟩
      have hthPU_bd : ∀ i : Ng, 0 ≤ d.thetaUnderlineP i ∧
          d.thetaUnderlineP i ≤ Gap / (y₀ (Sum.inl i) - P.pMin i) := fun i ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hd.2.2 i
        obtain ⟨hp1, hp2⟩ := hp_s i
        obtain ⟨hq1, hq2⟩ := hq_s i
        have hsingle : d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) ≤ Gap := by
          have hsum := Finset.single_le_sum (fun i' _ ↦ hth_terms_nn i') (Finset.mem_univ i)
          have ha1 : 0 ≤ d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) :=
            mul_nonneg h1 (sub_pos.mpr hp2).le
          have ha2 : 0 ≤ d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) :=
            mul_nonneg h4 (sub_pos.mpr hq1).le
          have ha3 : 0 ≤ d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i)) :=
            mul_nonneg h3 (sub_pos.mpr hq2).le
          linarith
        exact ⟨h2, (le_div_iff₀ (sub_pos.mpr hp1)).mpr hsingle⟩
      have hthQ_bd : ∀ i : Ng, 0 ≤ d.thetaBarQ i ∧
          d.thetaBarQ i ≤ Gap / (P.qMax i - y₀ (Sum.inr i)) := fun i ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hd.2.2 i
        obtain ⟨hp1, hp2⟩ := hp_s i
        obtain ⟨hq1, hq2⟩ := hq_s i
        have hsingle : d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i)) ≤ Gap := by
          have hsum := Finset.single_le_sum (fun i' _ ↦ hth_terms_nn i') (Finset.mem_univ i)
          have ha1 : 0 ≤ d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) :=
            mul_nonneg h2 (sub_pos.mpr hp1).le
          have ha2 : 0 ≤ d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) :=
            mul_nonneg h1 (sub_pos.mpr hp2).le
          have ha3 : 0 ≤ d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) :=
            mul_nonneg h4 (sub_pos.mpr hq1).le
          linarith
        exact ⟨h3, (le_div_iff₀ (sub_pos.mpr hq2)).mpr hsingle⟩
      have hthQU_bd : ∀ i : Ng, 0 ≤ d.thetaUnderlineQ i ∧
          d.thetaUnderlineQ i ≤ Gap / (y₀ (Sum.inr i) - P.qMin i) := fun i ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hd.2.2 i
        obtain ⟨hp1, hp2⟩ := hp_s i
        obtain ⟨hq1, hq2⟩ := hq_s i
        have hsingle : d.thetaUnderlineQ i * (y₀ (Sum.inr i) - P.qMin i) ≤ Gap := by
          have hsum := Finset.single_le_sum (fun i' _ ↦ hth_terms_nn i') (Finset.mem_univ i)
          have ha1 : 0 ≤ d.thetaUnderlineP i * (y₀ (Sum.inl i) - P.pMin i) :=
            mul_nonneg h2 (sub_pos.mpr hp1).le
          have ha2 : 0 ≤ d.thetaBarP i * (P.pMax i - y₀ (Sum.inl i)) :=
            mul_nonneg h1 (sub_pos.mpr hp2).le
          have ha3 : 0 ≤ d.thetaBarQ i * (P.qMax i - y₀ (Sum.inr i)) :=
            mul_nonneg h3 (sub_pos.mpr hq2).le
          linarith
        exact ⟨h4, (le_div_iff₀ (sub_pos.mpr hq1)).mpr hsingle⟩
      have hT_bd : ‖T (WithLp.toLp 2 d.phi)‖ ≤ B_T := by
        have hmat_entry : ∀ k l : XVar Ng Nd,
            |(∑ r : Constr Ng Nd, d.phi r • P.quadMat r) k l| ≤ B_mat := fun k l ↦ by
          have heq_sub : ∑ r : Constr Ng Nd, d.phi r • P.quadMat r =
              P.dualBotBlock d - diagMatrix d.gammaPrime := by
            rw [OPFProblem.dualBotBlock_def]; abel
          rw [heq_sub, Matrix.sub_apply]
          have h1 : |P.dualBotBlock d k l| ≤ Gap / μX :=
            (posSemidef_entry_abs_le_trace hd.1.2 k l).trans hbot_tr_le
          have h2 : |diagMatrix d.gammaPrime k l| ≤ ∑ b : Bus Ng Nd, R_gp b := by
            by_cases hkl : k = l
            · subst hkl
              rw [diagMatrix_apply_same]
              have hgp_le : |d.gammaPrime k| ≤ R_gp (busOfXVar k) := by
                rcases k with b | b
                · simp only [OPFDualVars.gammaPrime_inl]
                  change |d.gammaBar b - d.gammaUnderline b| ≤ R_gp b
                  refine (abs_sub _ _).trans ?_
                  rw [abs_of_nonneg (hgam_bd b).1, abs_of_nonneg (hgamU_bd b).1]
                  linarith [(hgam_bd b).2, (hgamU_bd b).2]
                · simp only [OPFDualVars.gammaPrime_inr]
                  change |d.gammaBar b - d.gammaUnderline b| ≤ R_gp b
                  refine (abs_sub _ _).trans ?_
                  rw [abs_of_nonneg (hgam_bd b).1, abs_of_nonneg (hgamU_bd b).1]
                  linarith [(hgam_bd b).2, (hgamU_bd b).2]
              exact hgp_le.trans (Finset.single_le_sum (fun b _ ↦ by
                have := (hgam_bd b).1.trans (hgam_bd b).2
                have := (hgamU_bd b).1.trans (hgamU_bd b).2
                dsimp [R_gp]; linarith) (Finset.mem_univ (busOfXVar k)))
            · rw [diagMatrix_apply_ne _ hkl, abs_zero]
              exact Finset.sum_nonneg fun b _ ↦ by
                have := (hgam_bd b).1.trans (hgam_bd b).2
                have := (hgamU_bd b).1.trans (hgamU_bd b).2
                dsimp [R_gp]; linarith
          calc |P.dualBotBlock d k l - diagMatrix d.gammaPrime k l|
              ≤ |P.dualBotBlock d k l| + |diagMatrix d.gammaPrime k l| := abs_sub _ _
            _ ≤ B_mat := add_le_add h1 h2
        have hlin_entry : ∀ j : YVar Ng,
            |(∑ r : Constr Ng Nd, d.phi r • P.linVec r) j| ≤ B_lin := fun j ↦ by
          have heq_sub : (∑ r : Constr Ng Nd, d.phi r • P.linVec r) j =
              P.dualLinSlack d j - P.costVec j - d.thetaBar j + d.thetaUnderline j := by
            simp only [OPFProblem.dualLinSlack_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have hslack_bd : |P.dualLinSlack d j| ≤ 1 + 4 * P.costBlock j j + R_rho := by
            have hsq := dualTopBlock_offDiag_sq_le hd.1.1 hC j
            have hc_nn : 0 ≤ P.costBlock j j := by
              rw [OPFProblem.costBlock_def, diagMatrix_eq_diagonal]
              rcases j with i | i <;> simp [hC i]
            have hR_nn : 0 ≤ R_rho := le_max_right _ _
            have hsq2 : P.dualLinSlack d j ^ 2 ≤ (1 + 4 * P.costBlock j j + R_rho) ^ 2 := by
              calc P.dualLinSlack d j ^ 2 ≤ 4 * P.costBlock j j * d.rho := hsq
                _ ≤ 4 * P.costBlock j j * R_rho :=
                    mul_le_mul_of_nonneg_left hrho_le (by positivity)
                _ ≤ (1 + 4 * P.costBlock j j + R_rho) ^ 2 := by nlinarith [hc_nn, hR_nn]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa [sq_abs] using hsq2)
          have hslack_term_nn : ∀ j' : YVar Ng, 0 ≤ 1 + 4 * P.costBlock j' j' + R_rho := by
            intro j'
            have hc' : 0 ≤ P.costBlock j' j' := by
              rw [OPFProblem.costBlock_def, diagMatrix_eq_diagonal]
              rcases j' with i | i <;> simp [hC i]
            have hR' : 0 ≤ R_rho := le_max_right _ _
            positivity
          have hslack_sum : |P.dualLinSlack d j| ≤
              ∑ j' : YVar Ng, (1 + 4 * P.costBlock j' j' + R_rho) :=
            hslack_bd.trans (Finset.single_le_sum (fun j' _ ↦ hslack_term_nn j')
              (Finset.mem_univ j))
          have hcost_sum : |P.costVec j| ≤ ∑ i : Ng, |P.costLin i| := by
            rcases j with i | i
            · simpa using Finset.single_le_sum (fun i' _ ↦ abs_nonneg (P.costLin i'))
                (Finset.mem_univ i)
            · simp [Finset.sum_nonneg fun i' _ ↦ abs_nonneg (P.costLin i')]
          have hth_sum : |d.thetaBar j| + |d.thetaUnderline j| ≤
              ∑ i : Ng, (Gap / (y₀ (Sum.inl i) - P.pMin i) + Gap / (P.pMax i - y₀ (Sum.inl i)) +
                Gap / (y₀ (Sum.inr i) - P.qMin i) + Gap / (P.qMax i - y₀ (Sum.inr i))) := by
            have hterm_nn : ∀ i : Ng,
                0 ≤ Gap / (y₀ (Sum.inl i) - P.pMin i) + Gap / (P.pMax i - y₀ (Sum.inl i)) +
                  Gap / (y₀ (Sum.inr i) - P.qMin i) + Gap / (P.qMax i - y₀ (Sum.inr i)) :=
              fun i ↦ by
              have := (hthPU_bd i).1.trans (hthPU_bd i).2
              have := (hthP_bd i).1.trans (hthP_bd i).2
              have := (hthQU_bd i).1.trans (hthQU_bd i).2
              have := (hthQ_bd i).1.trans (hthQ_bd i).2
              linarith
            rcases j with i | i
            · simp only [OPFDualVars.thetaBar_inl, OPFDualVars.thetaUnderline_inl,
                abs_of_nonneg (hthP_bd i).1, abs_of_nonneg (hthPU_bd i).1]
              have hle : d.thetaBarP i + d.thetaUnderlineP i ≤
                  Gap / (y₀ (Sum.inl i) - P.pMin i) + Gap / (P.pMax i - y₀ (Sum.inl i)) +
                  Gap / (y₀ (Sum.inr i) - P.qMin i) + Gap / (P.qMax i - y₀ (Sum.inr i)) := by
                have := (hthQU_bd i).1.trans (hthQU_bd i).2
                have := (hthQ_bd i).1.trans (hthQ_bd i).2
                linarith [(hthP_bd i).2, (hthPU_bd i).2]
              exact hle.trans (Finset.single_le_sum (fun i' _ ↦ hterm_nn i') (Finset.mem_univ i))
            · simp only [OPFDualVars.thetaBar_inr, OPFDualVars.thetaUnderline_inr,
                abs_of_nonneg (hthQ_bd i).1, abs_of_nonneg (hthQU_bd i).1]
              have hle : d.thetaBarQ i + d.thetaUnderlineQ i ≤
                  Gap / (y₀ (Sum.inl i) - P.pMin i) + Gap / (P.pMax i - y₀ (Sum.inl i)) +
                  Gap / (y₀ (Sum.inr i) - P.qMin i) + Gap / (P.qMax i - y₀ (Sum.inr i)) := by
                have := (hthPU_bd i).1.trans (hthPU_bd i).2
                have := (hthP_bd i).1.trans (hthP_bd i).2
                linarith [(hthQ_bd i).2, (hthQU_bd i).2]
              exact hle.trans (Finset.single_le_sum (fun i' _ ↦ hterm_nn i') (Finset.mem_univ i))
          rw [heq_sub]
          calc |P.dualLinSlack d j - P.costVec j - d.thetaBar j + d.thetaUnderline j|
              ≤ |P.dualLinSlack d j - P.costVec j - d.thetaBar j| + |d.thetaUnderline j| :=
                  abs_add_le _ _
            _ ≤ |P.dualLinSlack d j - P.costVec j| + |d.thetaBar j| + |d.thetaUnderline j| := by
                  linarith [abs_sub (P.dualLinSlack d j - P.costVec j) (d.thetaBar j)]
            _ ≤ |P.dualLinSlack d j| + |P.costVec j| + (|d.thetaBar j| + |d.thetaUnderline j|) := by
                  linarith [abs_sub (P.dualLinSlack d j) (P.costVec j)]
            _ ≤ B_lin := by dsimp [B_lin]; linarith
        have hsq_le : ‖T (WithLp.toLp 2 d.phi)‖ ^ 2 ≤
            ∑ _ : XVar Ng Nd × XVar Ng Nd, B_mat ^ 2 + ∑ _ : YVar Ng, B_lin ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
          refine add_le_add (Finset.sum_le_sum fun kl _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · simp only [Real.norm_eq_abs, sq_abs, T]
            exact sq_le_sq' (abs_le.mp (hmat_entry kl.1 kl.2)).1
              (abs_le.mp (hmat_entry kl.1 kl.2)).2
          · simp only [Real.norm_eq_abs, sq_abs, T]
            exact sq_le_sq' (abs_le.mp (hlin_entry j)).1 (abs_le.mp (hlin_entry j)).2
        exact Real.le_sqrt_of_sq_le hsq_le
      exact ⟨(hMφ _ hK).trans (mul_le_mul_of_nonneg_left hT_bd hMφ_pos.le),
        ⟨hrho_nn, hrho_le⟩, hgam_bd, hgamU_bd, hthP_bd, hthPU_bd, hthQ_bd, hthQU_bd⟩
    have hopt_fin : P.sdpDualOptVal ≠ ⊤ := by
      have hfeas_sl : P.IsSDPFeasible y₀ Y₀ X₀ := by
        rw [OPFProblem.isSDPFeasible_iff]
        exact ⟨heq, fun b ↦ ⟨(hv_s b).1.le, (hv_s b).2.le⟩,
          fun i ↦ ⟨(hp_s i).1.le, (hp_s i).2.le⟩,
          fun i ↦ ⟨(hq_s i).1.le, (hq_s i).2.le⟩,
          hL_pd.posSemidef, hX₀_pd.posSemidef⟩
      have hle_obj : P.sdpDualOptVal ≤ (P.sdpObjective Y₀ y₀ : EReal) :=
        P.sdpDualOptVal_le_sdpOptVal.trans (P.sdpOptVal_le_of_feasible hfeas_sl)
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_obj
    have hopt_bot : P.sdpDualOptVal ≠ ⊥ := (P.bot_lt_sdpDualOptVal_of_costQuad_nonneg hC).ne'
    let optR : ℝ := P.sdpDualOptVal.toReal
    have hoptR : P.sdpDualOptVal = (optR : EReal) := (EReal.coe_toReal hopt_fin hopt_bot).symm
    have hd₀_le : P.sdpDualObjective d₀ ≤ optR := by
      rw [← EReal.coe_le_coe_iff, ← hoptR]
      exact P.le_sdpDualOptVal_of_feasible hd₀
    by_cases hopt0 : P.sdpDualObjective d₀ = optR
    · refine ⟨d₀, hd₀, fun d' hd' ↦ ?_⟩
      rw [hopt0, ← EReal.coe_le_coe_iff, ← hoptR]
      exact P.le_sdpDualOptVal_of_feasible hd'
    have hd₀_lt : P.sdpDualObjective d₀ < optR := lt_of_le_of_ne hd₀_le hopt0
    have hex_seq : ∀ n : ℕ, ∃ d : OPFDualVars Ng Nd, P.IsSDPDualFeasible d ∧
        P.sdpDualObjective d₀ ≤ P.sdpDualObjective d ∧
        optR - 1 / (n + 1 : ℝ) ≤ P.sdpDualObjective d ∧
        (WithLp.toLp 2 d.phi : E) ∈ Kᗮ := by
      intro n
      let cn : ℝ := max (P.sdpDualObjective d₀) (optR - 1 / (n + 1 : ℝ))
      have hcn_lt : (cn : EReal) < P.sdpDualOptVal := by
        rw [hoptR, EReal.coe_lt_coe_iff]
        exact max_lt hd₀_lt (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      rw [OPFProblem.sdpDualOptVal_def, lt_sSup_iff] at hcn_lt
      obtain ⟨_, ⟨_, ⟨d_raw, hd_raw, rfl⟩, rfl⟩, hgt⟩ := hcn_lt
      rw [EReal.coe_lt_coe_iff] at hgt
      obtain ⟨d', hd'_K, _, hd'_top, hd'_bot, hd'_obj, h1, h2, h3, h4, h5, h6, _⟩ := hproj d_raw
      have hd'_feas : P.IsSDPDualFeasible d' := by
        rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
          Matrix.posSemidef_fromBlocks_zero_iff] at hd_raw ⊢
        refine ⟨⟨hd'_top ▸ hd_raw.1.1, hd'_bot ▸ hd_raw.1.2⟩, ?_, ?_⟩
        · simpa [h1, h2] using hd_raw.2.1
        · simpa [h3, h4, h5, h6] using hd_raw.2.2
      refine ⟨d', hd'_feas, ?_, ?_, hd'_K⟩
      · rw [hd'_obj]; exact (le_max_left _ _).trans hgt.le
      · rw [hd'_obj]; exact (le_max_right _ _).trans hgt.le
    choose dSeq hdSeq_feas hdSeq_ge hdSeq_eps hdSeq_K using hex_seq
    let R_gam : ℝ := ∑ b : Bus Ng Nd, R_gp b
    let R_th : ℝ := ∑ i : Ng,
      (Gap / (y₀ (Sum.inl i) - P.pMin i) + Gap / (P.pMax i - y₀ (Sum.inl i)) +
        Gap / (y₀ (Sum.inr i) - P.qMin i) + Gap / (P.qMax i - y₀ (Sum.inr i)))
    let R_all : ℝ := max B_phi (max R_rho (max R_gam R_th))
    have hball : ∀ n : ℕ, toDualVec (dSeq n) ∈ Metric.closedBall (0 : DualVec Ng Nd) R_all := by
      intro n
      have hbd := hbound (dSeq n) (hdSeq_feas n) (hdSeq_ge n) (hdSeq_K n)
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [toDualVec, Prod.norm_mk, max_le_iff]
      have hR_gp_nn : ∀ b' : Bus Ng Nd, 0 ≤ R_gp b' := fun b' ↦ by
        have := (hbd.2.2.1 b').1.trans (hbd.2.2.1 b').2
        have := (hbd.2.2.2.1 b').1.trans (hbd.2.2.2.1 b').2
        dsimp [R_gp]; linarith
      have hR_gam_nn : 0 ≤ R_gam := Finset.sum_nonneg fun b _ ↦ hR_gp_nn b
      have hR_th_nn : 0 ≤ R_th := Finset.sum_nonneg fun i _ ↦ by
        have := (hbd.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.1 i).2
        have := (hbd.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.1 i).2
        have := (hbd.2.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.2.1 i).2
        have := (hbd.2.2.2.2.2.2.2 i).1.trans (hbd.2.2.2.2.2.2.2 i).2
        linarith
      have hgb_n : ‖(dSeq n).gammaBar‖ ≤ R_gam :=
        (pi_norm_le_iff_of_nonneg hR_gam_nn).mpr fun b ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd.2.2.1 b).1]
          have hgu := (hbd.2.2.2.1 b).1.trans (hbd.2.2.2.1 b).2
          have hle1 : (dSeq n).gammaBar b ≤ R_gp b := by dsimp [R_gp]; linarith [(hbd.2.2.1 b).2]
          exact hle1.trans (Finset.single_le_sum (fun b' _ ↦ hR_gp_nn b') (Finset.mem_univ b))
      have hgu_n : ‖(dSeq n).gammaUnderline‖ ≤ R_gam :=
        (pi_norm_le_iff_of_nonneg hR_gam_nn).mpr fun b ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd.2.2.2.1 b).1]
          have hgb := (hbd.2.2.1 b).1.trans (hbd.2.2.1 b).2
          have hle1 : (dSeq n).gammaUnderline b ≤ R_gp b := by
            dsimp [R_gp]; linarith [(hbd.2.2.2.1 b).2]
          exact hle1.trans (Finset.single_le_sum (fun b' _ ↦ hR_gp_nn b') (Finset.mem_univ b))
      have hth_item_nn : ∀ i : Ng,
          0 ≤ Gap / (y₀ (Sum.inl i) - P.pMin i) + Gap / (P.pMax i - y₀ (Sum.inl i)) +
            Gap / (y₀ (Sum.inr i) - P.qMin i) + Gap / (P.qMax i - y₀ (Sum.inr i)) := fun i ↦ by
        have := (hbd.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.1 i).2
        have := (hbd.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.1 i).2
        have := (hbd.2.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.2.1 i).2
        have := (hbd.2.2.2.2.2.2.2 i).1.trans (hbd.2.2.2.2.2.2.2 i).2
        linarith
      have htbp_n : ‖(dSeq n).thetaBarP‖ ≤ R_th :=
        (pi_norm_le_iff_of_nonneg hR_th_nn).mpr fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd.2.2.2.2.1 i).1]
          have h1 := (hbd.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.1 i).2
          have h2 := (hbd.2.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.2.1 i).2
          have h3 := (hbd.2.2.2.2.2.2.2 i).1.trans (hbd.2.2.2.2.2.2.2 i).2
          exact (show (dSeq n).thetaBarP i ≤ _ by linarith [(hbd.2.2.2.2.1 i).2]).trans
            (Finset.single_le_sum (fun i' _ ↦ hth_item_nn i') (Finset.mem_univ i))
      have htup_n : ‖(dSeq n).thetaUnderlineP‖ ≤ R_th :=
        (pi_norm_le_iff_of_nonneg hR_th_nn).mpr fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd.2.2.2.2.2.1 i).1]
          have h1 := (hbd.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.1 i).2
          have h2 := (hbd.2.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.2.1 i).2
          have h3 := (hbd.2.2.2.2.2.2.2 i).1.trans (hbd.2.2.2.2.2.2.2 i).2
          exact (show (dSeq n).thetaUnderlineP i ≤ _ by linarith [(hbd.2.2.2.2.2.1 i).2]).trans
            (Finset.single_le_sum (fun i' _ ↦ hth_item_nn i') (Finset.mem_univ i))
      have htbq_n : ‖(dSeq n).thetaBarQ‖ ≤ R_th :=
        (pi_norm_le_iff_of_nonneg hR_th_nn).mpr fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd.2.2.2.2.2.2.1 i).1]
          have h1 := (hbd.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.1 i).2
          have h2 := (hbd.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.1 i).2
          have h3 := (hbd.2.2.2.2.2.2.2 i).1.trans (hbd.2.2.2.2.2.2.2 i).2
          exact (show (dSeq n).thetaBarQ i ≤ _ by linarith [(hbd.2.2.2.2.2.2.1 i).2]).trans
            (Finset.single_le_sum (fun i' _ ↦ hth_item_nn i') (Finset.mem_univ i))
      have htuq_n : ‖(dSeq n).thetaUnderlineQ‖ ≤ R_th :=
        (pi_norm_le_iff_of_nonneg hR_th_nn).mpr fun i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbd.2.2.2.2.2.2.2 i).1]
          have h1 := (hbd.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.1 i).2
          have h2 := (hbd.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.1 i).2
          have h3 := (hbd.2.2.2.2.2.2.1 i).1.trans (hbd.2.2.2.2.2.2.1 i).2
          exact (show (dSeq n).thetaUnderlineQ i ≤ _ by linarith [(hbd.2.2.2.2.2.2.2 i).2]).trans
            (Finset.single_le_sum (fun i' _ ↦ hth_item_nn i') (Finset.mem_univ i))
      refine ⟨hbd.1.trans (le_max_left _ _), hgb_n.trans ?_, hgu_n.trans ?_,
        htbp_n.trans ?_, htup_n.trans ?_, htbq_n.trans ?_, htuq_n.trans ?_, ?_⟩
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [Real.norm_eq_abs, abs_of_nonneg hbd.2.1.1]
        exact hbd.2.1.2.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hcomp : IsCompact (Metric.closedBall (0 : DualVec Ng Nd) R_all) :=
      isCompact_closedBall 0 R_all
    let seq : ℕ → DualVec Ng Nd := fun n ↦ toDualVec (dSeq n)
    have hmap : Filter.map seq Filter.atTop ≤ Filter.principal (Metric.closedBall 0 R_all) :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hball))
    obtain ⟨vStar, _, hclust⟩ := hcomp.exists_clusterPt hmap
    let G : Filter ℕ := Filter.comap seq (nhds vStar) ⊓ Filter.atTop
    have hG_ne : G.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      rw [Filter.inf_eq_bot_iff] at hbot
      obtain ⟨A, hA, B, hB, hAB⟩ := hbot
      obtain ⟨U, hU, hUp⟩ := Filter.mem_comap.mp hA
      have hdisj : U ∩ seq '' B = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
        rintro hx ⟨n, hnB, rfl⟩
        have hmem : n ∈ A ∩ B := ⟨hUp hx, hnB⟩
        rw [hAB] at hmem
        exact hmem
      have hempty : ∅ ∈ nhds vStar ⊓ Filter.map seq Filter.atTop :=
        hdisj ▸ Filter.inter_mem (Filter.mem_inf_of_left hU)
          (Filter.mem_inf_of_right (Filter.image_mem_map hB))
      exact hclust.ne (Filter.empty_mem_iff_bot.mp hempty)
    have hseq_tend : Filter.Tendsto seq G (nhds vStar) :=
      Filter.tendsto_inf_left Filter.tendsto_comap
    have hof_to : ∀ d : OPFDualVars Ng Nd, ofDualVec (toDualVec d) = d := fun d ↦ by
      ext <;> rfl
    have hdSeq_psd : ∀ n : ℕ, (P.dualBlockMatrix (dSeq n)).PosSemidef := fun n ↦
      ((OPFProblem.isSDPDualFeasible_iff P (dSeq n)).mp (hdSeq_feas n)).1
    have hdSeq_gam : ∀ n : ℕ, ∀ b : Bus Ng Nd,
        0 ≤ (dSeq n).gammaBar b ∧ 0 ≤ (dSeq n).gammaUnderline b := fun n b ↦
      ((OPFProblem.isSDPDualFeasible_iff P (dSeq n)).mp (hdSeq_feas n)).2.1 b
    have hdSeq_th : ∀ n : ℕ, ∀ i : Ng,
        0 ≤ (dSeq n).thetaBarP i ∧ 0 ≤ (dSeq n).thetaUnderlineP i ∧
        0 ≤ (dSeq n).thetaBarQ i ∧ 0 ≤ (dSeq n).thetaUnderlineQ i := fun n i ↦
      ((OPFProblem.isSDPDualFeasible_iff P (dSeq n)).mp (hdSeq_feas n)).2.2 i
    let dStar : OPFDualVars Ng Nd := ofDualVec vStar
    have hpsd_star : (P.dualBlockMatrix dStar).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr (dualBlockMatrix_isSymm P dStar)) fun z ↦ ?_
      rw [star_trivial]
      have hcont_q : Continuous (fun v : DualVec Ng Nd ↦
          z ⬝ᵥ (P.dualBlockMatrix (ofDualVec v) *ᵥ z)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun b _ ↦
            (continuous_dualBlockMatrix_entry P a b).mul continuous_const)
      have hq_tend : Filter.Tendsto
          (fun n ↦ z ⬝ᵥ (P.dualBlockMatrix (dSeq n) *ᵥ z)) G
          (nhds (z ⬝ᵥ (P.dualBlockMatrix dStar *ᵥ z))) :=
        (hcont_q.continuousAt.tendsto.comp hseq_tend).congr fun n ↦ by
          simp only [Function.comp_apply, seq, hof_to]
      refine ge_of_tendsto hq_tend (Filter.Eventually.of_forall fun n ↦ ?_)
      simpa only [star_trivial] using (hdSeq_psd n).dotProduct_mulVec_nonneg z
    have hgam_star : ∀ b : Bus Ng Nd, 0 ≤ dStar.gammaBar b ∧ 0 ≤ dStar.gammaUnderline b :=
      fun b ↦ by
      have hc1 : Continuous (fun v : DualVec Ng Nd ↦ v.2.1 b) :=
        (continuous_apply b).comp (continuous_fst.comp continuous_snd)
      have hc2 : Continuous (fun v : DualVec Ng Nd ↦ v.2.2.1 b) :=
        (continuous_apply b).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      exact ⟨ge_of_tendsto (hc1.continuousAt.tendsto.comp hseq_tend)
          (Filter.Eventually.of_forall fun n ↦ (hdSeq_gam n b).1),
        ge_of_tendsto (hc2.continuousAt.tendsto.comp hseq_tend)
          (Filter.Eventually.of_forall fun n ↦ (hdSeq_gam n b).2)⟩
    have hth_star : ∀ i : Ng, 0 ≤ dStar.thetaBarP i ∧ 0 ≤ dStar.thetaUnderlineP i ∧
        0 ≤ dStar.thetaBarQ i ∧ 0 ≤ dStar.thetaUnderlineQ i := fun i ↦ by
      have hc1 : Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.1 i) :=
        (continuous_apply i).comp
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have hc2 : Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.1 i) :=
        (continuous_apply i).comp (continuous_fst.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      have hc3 : Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.1 i) :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      have hc4 : Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.2.1 i) :=
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
      exact ⟨ge_of_tendsto (hc1.continuousAt.tendsto.comp hseq_tend)
          (Filter.Eventually.of_forall fun n ↦ (hdSeq_th n i).1),
        ge_of_tendsto (hc2.continuousAt.tendsto.comp hseq_tend)
          (Filter.Eventually.of_forall fun n ↦ (hdSeq_th n i).2.1),
        ge_of_tendsto (hc3.continuousAt.tendsto.comp hseq_tend)
          (Filter.Eventually.of_forall fun n ↦ (hdSeq_th n i).2.2.1),
        ge_of_tendsto (hc4.continuousAt.tendsto.comp hseq_tend)
          (Filter.Eventually.of_forall fun n ↦ (hdSeq_th n i).2.2.2)⟩
    have hfeas_star : P.IsSDPDualFeasible dStar :=
      (OPFProblem.isSDPDualFeasible_iff P dStar).mpr ⟨hpsd_star, hgam_star, hth_star⟩
    have hc_obj : Continuous (fun v : DualVec Ng Nd ↦ P.sdpDualObjective (ofDualVec v)) := by
      simp only [OPFProblem.sdpDualObjective_def, ofDualVec]
      have hc_phi : ∀ r : Constr Ng Nd, Continuous (fun v : DualVec Ng Nd ↦ v.1.ofLp r) :=
        fun r ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) r).comp continuous_fst
      have hc_gb : ∀ k : Bus Ng Nd, Continuous (fun v : DualVec Ng Nd ↦ v.2.1 k) := fun k ↦
        (continuous_apply k).comp (continuous_fst.comp continuous_snd)
      have hc_gu : ∀ k : Bus Ng Nd, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.1 k) := fun k ↦
        (continuous_apply k).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hc_tbp : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.1 i) := fun i ↦
        (continuous_apply i).comp
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have hc_tup : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.1 i) := fun i ↦
        (continuous_apply i).comp (continuous_fst.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      have hc_tbq : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.1 i) := fun i ↦
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      have hc_tuq : ∀ i : Ng, Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.2.1 i) := fun i ↦
        (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
      have hc_rho : Continuous (fun v : DualVec Ng Nd ↦ v.2.2.2.2.2.2.2) :=
        continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      exact (((continuous_finsetSum _ fun i _ ↦
          ((((hc_tup i).mul continuous_const).add ((hc_tuq i).mul continuous_const)).sub
            ((hc_tbp i).mul continuous_const)).sub ((hc_tbq i).mul continuous_const)).add
        (continuous_finsetSum _ fun b _ ↦
          ((hc_gu b).mul continuous_const).sub ((hc_gb b).mul continuous_const))).sub
        (continuous_finsetSum _ fun r _ ↦ (hc_phi r).mul continuous_const)).sub hc_rho
    have hobj_tend : Filter.Tendsto (fun n ↦ P.sdpDualObjective (dSeq n)) G
        (nhds (P.sdpDualObjective dStar)) :=
      (hc_obj.continuousAt.tendsto.comp hseq_tend).congr fun n ↦ by
        simp only [Function.comp_apply, seq, hof_to]
    have heps_tend : Filter.Tendsto (fun n : ℕ ↦ optR - 1 / (n + 1 : ℝ)) G (nhds optR) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ optR - 1 / (n + 1 : ℝ)) Filter.atTop (nhds optR) :=
        by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := optR)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.mono_left inf_le_right
    have hge_optR : optR ≤ P.sdpDualObjective dStar :=
      le_of_tendsto_of_tendsto' heps_tend hobj_tend hdSeq_eps
    refine ⟨dStar, hfeas_star, fun d' hd' ↦ ?_⟩
    have hd'_le : P.sdpDualObjective d' ≤ optR := by
      rw [← EReal.coe_le_coe_iff, ← hoptR]
      exact P.le_sdpDualOptVal_of_feasible hd'
    exact hd'_le.trans hge_optR

/-- **Corollary 1** (under Primal Slater): when `∀ i, 0 ≤ C_{i,i}` and `P.HasSDPPrimalSlater`,
there exists a dual optimal solution `d^*` of `(D)` whose components `(d^*.phi, d^*.gammaPrime)`
solve `(P)` and satisfy `v(\overline{OPF}_{φ^*,γ'^*}) = v(P) = v(SDP)`
(`CompactRelaxationsOfOPF.tex:496-498`). -/
theorem OPFProblem.corollary1_of_hasSDPPrimalSlater [Nonempty (Bus Ng Nd)] (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) (hslater : P.HasSDPPrimalSlater) :
    ∃ d : OPFDualVars Ng Nd, P.IsSDPDualOptimal d ∧
      P.IsBestRelaxParamFeasible d.phi d.gammaPrime ∧
      d.gammaPrime = Sum.elim (d.gammaBar - d.gammaUnderline) (d.gammaBar - d.gammaUnderline) ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = P.bestRelaxOptVal ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = P.bestRelaxSymmOptVal ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = P.sdpOptVal ∧
      P.relaxedOPFOptVal d.phi d.gammaPrime = (P.sdpDualObjective d : EReal) := by
  obtain ⟨d, hd⟩ := P.exists_isSDPDualOptimal_of_hasSDPPrimalSlater hC hslater
  exact ⟨d, hd, P.corollary1_of_isSDPDualOptimal hC hd⟩

end DualAttainmentSlater

end SymmetricParamAndCorollary1

end Papers.arxiv_2105_00453
