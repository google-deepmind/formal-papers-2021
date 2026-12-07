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

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Papers.arxiv_2105_00453.Convexification

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 1): Reduced SDP, First Half of Theorem 1, and Weak Duality

Formalizes the weak-duality chain and reduced rank relaxation of Section 4 of Amélie Lambert,
*A tight compact quadratically constrained convex relaxation of the Optimal Power Flow problem*
(`arXiv:2105.00453v1`), inside `namespace Papers.arxiv_2105_00453`:

1. **Dual linear/block structure**: evaluation of `P.dualLinSlack`, symmetry and quadratic-form
   characterization of `P.dualTopBlock`, and trace pairing against `liftYBlock y Y`.
2. **Reduced `(SDP)` (`Y = y yᵀ`)**: elimination of `Y` via the Schur inequality `y_k^2 ≤ Y_{k,k}`
   whenever `∀ i, 0 ≤ C_{i,i}`, proving `sdpOptVal = reducedSDPOptVal` and `sdpOptVal ≤ opfOptVal`.
3. **Theorem 1, part 1 (`v(P) ≤ v(SDP)`)**: embeds any `(SDP)`-feasible `(y, Y, X)` as
   `(0, y, diag X)` in `(\overline{OPF}_{φ,γ'})`, repairing the sign/eigenvalue slip in
   `CompactRelaxationsOfOPF.tex:427-436` via the exact PSD trace identities
   `⟨A_r - d(λ_r), X⟩ ≥ 0` and `⟨-A_r - d(λ'_r), X⟩ ≥ 0`.
4. **Weak duality (`v(D) ≤ v(P)` and `v(D) ≤ v(SDP)`)**: any dual feasible solution `d` yields a
   feasible `(P)` parameter `(d.phi, d.gammaPrime)` with
   `sdpDualObjective d ≤ relaxedOPFOptVal d.phi d.gammaPrime ≤ bestRelaxOptVal` and direct
   SDP weak duality `sdpDualOptVal ≤ sdpOptVal`.

## Source correspondence

- Section 4 (`CompactRelaxationsOfOPF.tex:380-491`):
  `OPFProblem.IsReducedSDPFeasible`, `OPFProblem.sdpOptVal_eq_reducedSDPOptVal`,
  `OPFProblem.isRelaxedOPFFeasible_zero_diag_of_isSDPFeasible`,
  `OPFProblem.relaxedOPFOptVal_le_sdpOptVal`, `OPFProblem.bestRelaxOptVal_le_sdpOptVal`,
  `OPFProblem.isBestRelaxParamFeasible_of_isSDPDualFeasible`,
  `OPFProblem.sdpDualObjective_le_paramObj`, `OPFProblem.sdpDualOptVal_le_bestRelaxOptVal`,
  `OPFProblem.sdpDualOptVal_le_sdpOptVal`.

## Formalization Notes

In the paper's proof of `v(P) ≤ v(SDP)` (`CompactRelaxationsOfOPF.tex:427-436`), it asserts
`λ_r ≤ 0`, `⟨A_r, X⟩ ≥ 0`, and `⟨-A_r, X⟩ ≥ 0` separately; in fact `⟨A_r, X⟩` and `⟨-A_r, X⟩`
cannot both be nonnegative when nonzero, and `λ_r` can be positive. The true inequality
`compactIneqOne r 0 y (diag X) ≤ 0` holds directly from `⟨A_r - d(λ_r), X⟩ ≥ 0`
(`compactIneqOne_zero_diag_eq`, `compactIneqTwo_zero_diag_eq`).
-/

public section

open Matrix PaperLib

namespace Papers.arxiv_2105_00453

section LinVecAndDualBlocks

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Evaluates `∑ r, φ r * P.linVec r (Sum.inl i)` without unfolding `P.linVec`. -/
theorem OPFProblem.sum_mul_linVec_inl (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (i : Ng) :
    ∑ r : Constr Ng Nd, φ r * P.linVec r (Sum.inl i) = φ (Sum.inl (Sum.inl i)) := by
  classical
  let p : Ng → ℝ := fun j ↦ if j = i then 1 else 0
  have hdp := P.linVec_dotProduct p 0
  have heval : ∀ r : Constr Ng Nd, P.linVec r (Sum.inl i) = P.linVec r ⬝ᵥ Sum.elim p 0 := by
    intro r
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, p, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [heval]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hdp.1, hdp.2.1, hdp.2.2.1, hdp.2.2.2, p]

/-- Evaluates `∑ r, φ r * P.linVec r (Sum.inr i)` without unfolding `P.linVec`. -/
theorem OPFProblem.sum_mul_linVec_inr (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (i : Ng) :
    ∑ r : Constr Ng Nd, φ r * P.linVec r (Sum.inr i) = φ (Sum.inr (Sum.inl i)) := by
  classical
  let q : Ng → ℝ := fun j ↦ if j = i then 1 else 0
  have hdp := P.linVec_dotProduct 0 q
  have heval : ∀ r : Constr Ng Nd, P.linVec r (Sum.inr i) = P.linVec r ⬝ᵥ Sum.elim 0 q := by
    intro r
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, q, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [heval]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hdp.1, hdp.2.1, hdp.2.2.1, hdp.2.2.2, q]

/-- Expands `∑ r, φ r * (P.linVec r ⬝ᵥ y)` into active and reactive generator sums. -/
theorem OPFProblem.sum_mul_linVec_dotProduct (P : OPFProblem Ng Nd)
    (φ : Constr Ng Nd → ℝ) (y : YVar Ng → ℝ) :
    ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ y) =
      ∑ i : Ng, φ (Sum.inl (Sum.inl i)) * y (Sum.inl i) +
        ∑ i : Ng, φ (Sum.inr (Sum.inl i)) * y (Sum.inr i) := by
  have hy : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by ext (_ | _) <;> rfl
  obtain ⟨hp, hpd, hq, hqd⟩ := P.linVec_dotProduct (y ∘ Sum.inl) (y ∘ Sum.inr)
  have h1 : ∀ i : Ng, P.linVec (Sum.inl (Sum.inl i)) ⬝ᵥ y = y (Sum.inl i) := fun i ↦ by
    simpa [hy] using hp i
  have h2 : ∀ j : Nd, P.linVec (Sum.inl (Sum.inr j)) ⬝ᵥ y = 0 := fun j ↦ by
    simpa [hy] using hpd j
  have h3 : ∀ i : Ng, P.linVec (Sum.inr (Sum.inl i)) ⬝ᵥ y = y (Sum.inr i) := fun i ↦ by
    simpa [hy] using hq i
  have h4 : ∀ j : Nd, P.linVec (Sum.inr (Sum.inr j)) ⬝ᵥ y = 0 := fun j ↦ by
    simpa [hy] using hqd j
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [h1, h2, h3, h4, mul_zero, Finset.sum_const_zero, add_zero]

/-- Active-power coordinate of `P.dualLinSlack d`. -/
theorem OPFProblem.dualLinSlack_inl (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) (i : Ng) :
    P.dualLinSlack d (Sum.inl i) =
      P.costLin i + d.thetaBarP i - d.thetaUnderlineP i + d.phi (Sum.inl (Sum.inl i)) := by
  simp only [P.dualLinSlack_apply, P.costVec_inl, d.thetaBar_inl,
    d.thetaUnderline_inl, P.sum_mul_linVec_inl]

/-- Reactive-power coordinate of `P.dualLinSlack d`. -/
theorem OPFProblem.dualLinSlack_inr (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) (i : Ng) :
    P.dualLinSlack d (Sum.inr i) =
      d.thetaBarQ i - d.thetaUnderlineQ i + d.phi (Sum.inr (Sum.inl i)) := by
  simp only [P.dualLinSlack_apply, P.costVec_inr, zero_add,
    d.thetaBar_inr, d.thetaUnderline_inr, P.sum_mul_linVec_inr]

end LinVecAndDualBlocks

section DualTopBlockSection

variable {Ng Nd : Type*}

private lemma costBlock_isSymm (P : OPFProblem Ng Nd) : P.costBlock.IsSymm := by
  classical
  rw [OPFProblem.costBlock_def, diagMatrix_eq_diagonal]
  exact Matrix.isSymm_diagonal _

/-- Symmetry of the top-left LMI block `P.dualTopBlock d` (independent of `Nd`). -/
theorem OPFProblem.dualTopBlock_isSymm [Fintype Ng] [Fintype Nd] (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) : (P.dualTopBlock d).IsSymm := by
  classical
  ext a b
  rw [Matrix.transpose_apply]
  rcases a with u | i <;> rcases b with v | j
  · simp
  · simp
  · simp
  · simp only [P.dualTopBlock_inr_inr d]
    exact (costBlock_isSymm P).apply i j

section DualTopBlockWithFintype

variable [Fintype Ng] [Fintype Nd]

/-- Exact quadratic-form formula for `P.dualTopBlock d` evaluated at `(t, y)`. -/
theorem OPFProblem.dualTopBlock_dotProduct_mulVec (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (t : ℝ) (y : YVar Ng → ℝ) :
    Sum.elim (fun _ : Unit ↦ t) y ⬝ᵥ (P.dualTopBlock d *ᵥ Sum.elim (fun _ : Unit ↦ t) y) =
      t ^ 2 * d.rho + t * (P.dualLinSlack d ⬝ᵥ y) +
        ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 := by
  classical
  have hmv_inl :
      (P.dualTopBlock d *ᵥ Sum.elim (fun _ : Unit ↦ t) y) (Sum.inl ()) =
        d.rho * t + (1 / 2 : ℝ) * (P.dualLinSlack d ⬝ᵥ y) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Sum.elim_inl, Sum.elim_inr, OPFProblem.dualTopBlock_inl_inl,
      OPFProblem.dualTopBlock_inl_inr, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmv_inr : ∀ k : YVar Ng,
      (P.dualTopBlock d *ᵥ Sum.elim (fun _ : Unit ↦ t) y) (Sum.inr k) =
        (1 / 2 : ℝ) * P.dualLinSlack d k * t + (P.costBlock *ᵥ y) k := by
    intro k
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Sum.elim_inl, Sum.elim_inr, OPFProblem.dualTopBlock_inr_inl,
      OPFProblem.dualTopBlock_inr_inr, Matrix.mulVec, dotProduct]
  have hcost : y ⬝ᵥ (P.costBlock *ᵥ y) = ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 := by
    rw [OPFProblem.costBlock_def, diagMatrix_eq_diagonal, dotProduct]
    simp_rw [Matrix.mulVec_diagonal]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, hmv_inl]
  simp_rw [Sum.elim_inr, hmv_inr, mul_add, Finset.sum_add_distrib]
  have hcross2 : ∑ k : YVar Ng, y k * ((1 / 2 : ℝ) * P.dualLinSlack d k * t) =
      t * ((1 / 2 : ℝ) * (P.dualLinSlack d ⬝ᵥ y)) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcost' : ∑ k : YVar Ng, y k * (P.costBlock *ᵥ y) k =
      ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 := by
    simpa [dotProduct] using hcost
  rw [hcross2, hcost']
  ring

/-- Equivalence between `(P.dualTopBlock d).PosSemidef` and global quadratic nonnegativity
when `∀ i, 0 ≤ P.costQuad i`. -/
theorem OPFProblem.dualTopBlock_posSemidef_iff (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    (P.dualTopBlock d).PosSemidef ↔
      ∀ y : YVar Ng → ℝ, 0 ≤ (∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2) +
        P.dualLinSlack d ⬝ᵥ y + d.rho := by
  constructor
  · intro hpsd y
    have hq := hpsd.dotProduct_mulVec_nonneg (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) y)
    rw [star_trivial, P.dualTopBlock_dotProduct_mulVec] at hq
    linarith
  · intro hall
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (P.dualTopBlock_isSymm d)) fun v ↦ ?_
    let t : ℝ := v (Sum.inl ())
    let y : YVar Ng → ℝ := v ∘ Sum.inr
    have hv : v = Sum.elim (fun _ : Unit ↦ t) y := by
      ext (u | k)
      · cases u; rfl
      · rfl
    rw [star_trivial, hv, P.dualTopBlock_dotProduct_mulVec]
    by_cases ht : t = 0
    · rw [ht]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (sq_nonneg _)
    · have hbase := hall (t⁻¹ • y)
      have hquad : ∑ i : Ng, P.costQuad i * ((t⁻¹ • y) (Sum.inl i)) ^ 2 =
          (t ^ 2)⁻¹ * ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hlin : P.dualLinSlack d ⬝ᵥ (t⁻¹ • y) = t⁻¹ * (P.dualLinSlack d ⬝ᵥ y) := by
        rw [dotProduct_smul, smul_eq_mul]
      rw [hquad, hlin] at hbase
      have hmul := mul_nonneg (sq_nonneg t) hbase
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      have heq : t ^ 2 * ((t ^ 2)⁻¹ * (∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2) +
            t⁻¹ * (P.dualLinSlack d ⬝ᵥ y) + d.rho) =
          t ^ 2 * d.rho + t * (P.dualLinSlack d ⬝ᵥ y) +
            ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 := by
        field_simp
        ring
      linarith

/-- Exact trace pairing `⟨dualTopBlock d, liftYBlock y Y⟩` (`CompactRelaxationsOfOPF.tex:461-465`).
-/
theorem OPFProblem.dualTopBlock_symmTraceInner_liftYBlock (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (y : YVar Ng → ℝ) (Y : Matrix (YVar Ng) (YVar Ng) ℝ) :
    Matrix.symmTraceInner (P.dualTopBlock d) (liftYBlock y Y) =
      d.rho + P.dualLinSlack d ⬝ᵥ y + ∑ i : Ng, P.costQuad i * Y (Sum.inl i) (Sum.inl i) := by
  classical
  have hdiag_inl : (P.dualTopBlock d * liftYBlock y Y) (Sum.inl ()) (Sum.inl ()) =
      d.rho + (1 / 2 : ℝ) * (P.dualLinSlack d ⬝ᵥ y) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [OPFProblem.dualTopBlock_inl_inl, OPFProblem.dualTopBlock_inl_inr,
      liftYBlock_inl_inl, liftYBlock_inr_inl, mul_one, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiag_inr : ∀ k : YVar Ng,
      (P.dualTopBlock d * liftYBlock y Y) (Sum.inr k) (Sum.inr k) =
        (1 / 2 : ℝ) * P.dualLinSlack d k * y k + (P.costBlock * Y) k k := by
    intro k
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [OPFProblem.dualTopBlock_inr_inl, OPFProblem.dualTopBlock_inr_inr,
      liftYBlock_inl_inr, liftYBlock_inr_inr, Matrix.mul_apply]
  have htr_cost : ∑ k : YVar Ng, (P.costBlock * Y) k k =
      ∑ i : Ng, P.costQuad i * Y (Sum.inl i) (Sum.inl i) := by
    simp only [OPFProblem.costBlock_def, diagMatrix_eq_diagonal, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero]
  rw [Matrix.symmTraceInner_def, Matrix.trace, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.diag_apply, hdiag_inl]
  simp_rw [Matrix.diag_apply, hdiag_inr, Finset.sum_add_distrib]
  have hcross : ∑ k : YVar Ng, (1 / 2 : ℝ) * P.dualLinSlack d k * y k =
      (1 / 2 : ℝ) * (P.dualLinSlack d ⬝ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcross, htr_cost]
  ring

end DualTopBlockWithFintype

end DualTopBlockSection

section ReducedSDP

section LiftYBlockPosSemidef

variable {Ng : Type*} [Finite Ng]

/-- Schur inequality from `liftYBlock y Y ⪰ 0`: `y_k^2 ≤ Y_{k,k}` for every `k : YVar Ng`. -/
theorem sq_le_diag_of_posSemidef_liftYBlock {y : YVar Ng → ℝ}
    {Y : Matrix (YVar Ng) (YVar Ng) ℝ} (hY : (liftYBlock y Y).PosSemidef) (k : YVar Ng) :
    y k ^ 2 ≤ Y k k := by
  classical
  let _ := Fintype.ofFinite Ng
  let v : Unit ⊕ YVar Ng → ℝ := Sum.elim (fun _ ↦ -y k) (fun j ↦ if j = k then 1 else 0)
  have hnn := hY.dotProduct_mulVec_nonneg v
  rw [star_trivial] at hnn
  have hmv_inl : (liftYBlock y Y *ᵥ v) (Sum.inl ()) = 0 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [v, Sum.elim_inl, Sum.elim_inr, liftYBlock_inl_inl, liftYBlock_inl_inr, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
    ring
  have hmv_inr : ∀ j : YVar Ng, (liftYBlock y Y *ᵥ v) (Sum.inr j) = Y j k - y j * y k := by
    intro j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [v, Sum.elim_inl, Sum.elim_inr, liftYBlock_inr_inl, liftYBlock_inr_inr, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hval : v ⬝ᵥ (liftYBlock y Y *ᵥ v) = Y k k - y k ^ 2 := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    simp_rw [hmv_inr]
    have h0 : v (Sum.inl ()) * (liftYBlock y Y *ᵥ v) (Sum.inl ()) = 0 := by
      rw [hmv_inl, mul_zero]
    change v (Sum.inl ()) * (liftYBlock y Y *ᵥ v) (Sum.inl ()) +
        ∑ x : YVar Ng, v (Sum.inr x) * (Y x k - y x * y k) = Y k k - y k ^ 2
    rw [h0, zero_add]
    simp only [v, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  linarith

/-- Rank-one lifting `liftYBlock y (vecMulVec y y)` is always positive semidefinite. -/
theorem posSemidef_liftYBlock_vecMulVec (y : YVar Ng → ℝ) :
    (liftYBlock y (Matrix.vecMulVec y y)).PosSemidef := by
  let _ := Fintype.ofFinite Ng
  let v : Unit ⊕ YVar Ng → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) y
  have heq : liftYBlock y (Matrix.vecMulVec y y) = Matrix.vecMulVec v (star v) := by
    ext (u | i) (w | j) <;> simp [v, Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star v

end LiftYBlockPosSemidef

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

/-- Replacing `Y` by `y yᵀ` preserves feasibility of `(SDP)`. -/
theorem OPFProblem.isSDPFeasible_vecMulVec_of_isSDPFeasible {P : OPFProblem Ng Nd}
    {y : YVar Ng → ℝ} {Y : Matrix (YVar Ng) (YVar Ng) ℝ}
    {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hf : P.IsSDPFeasible y Y X) :
    P.IsSDPFeasible y (Matrix.vecMulVec y y) X := by
  rw [OPFProblem.isSDPFeasible_iff] at hf ⊢
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, posSemidef_liftYBlock_vecMulVec y, hf.2.2.2.2.2⟩

/-- When `∀ i, 0 ≤ C_{i,i}`, `(SDP)` objective is at least the quadratic objective `h(p)`. -/
theorem OPFProblem.opfObjective_le_sdpObjective_of_isSDPFeasible {P : OPFProblem Ng Nd}
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) {y : YVar Ng → ℝ} {Y : Matrix (YVar Ng) (YVar Ng) ℝ}
    {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hf : P.IsSDPFeasible y Y X) :
    P.opfObjective (y ∘ Sum.inl) ≤ P.sdpObjective Y y := by
  rw [OPFProblem.isSDPFeasible_iff] at hf
  simp only [OPFProblem.opfObjective_apply, OPFProblem.sdpObjective_apply, Function.comp_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq := sq_le_diag_of_posSemidef_liftYBlock hf.2.2.2.2.1 (Sum.inl i)
  linarith [mul_le_mul_of_nonneg_left hsq (hC i)]

/-- Reduced `(SDP)` feasibility predicate in `(y, X)` obtained after eliminating `Y = y yᵀ`. -/
def OPFProblem.IsReducedSDPFeasible (P : OPFProblem Ng Nd) (y : YVar Ng → ℝ)
    (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ) : Prop :=
  (∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y = P.rhsVal r) ∧
  (∀ b : Bus Ng Nd, P.vMin b ≤ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
    X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
  (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
  (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
  X.PosSemidef

lemma OPFProblem.isReducedSDPFeasible_def (P : OPFProblem Ng Nd) (y : YVar Ng → ℝ)
    (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ) :
    P.IsReducedSDPFeasible y X =
      ((∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y =
          P.rhsVal r) ∧
       (∀ b : Bus Ng Nd, P.vMin b ≤ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
         X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
       (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
       (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
       X.PosSemidef) := by rfl

@[simp, grind =] lemma OPFProblem.isReducedSDPFeasible_iff (P : OPFProblem Ng Nd)
    (y : YVar Ng → ℝ) (X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ) :
    P.IsReducedSDPFeasible y X ↔
      (∀ r : Constr Ng Nd, Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y =
        P.rhsVal r) ∧
      (∀ b : Bus Ng Nd, P.vMin b ≤ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ∧
        X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b) ≤ P.vMax b) ∧
      (∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i) ∧
      (∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) ∧
      X.PosSemidef := by rfl

/-- Extended-real optimal value of the reduced rank relaxation without matrix `Y`. -/
noncomputable def OPFProblem.reducedSDPOptVal (P : OPFProblem Ng Nd) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r | ∃ y X, P.IsReducedSDPFeasible y X ∧ P.opfObjective (y ∘ Sum.inl) = r})

lemma OPFProblem.reducedSDPOptVal_def (P : OPFProblem Ng Nd) :
    P.reducedSDPOptVal = sInf ((fun r : ℝ ↦ (r : EReal)) ''
      {r | ∃ y X, P.IsReducedSDPFeasible y X ∧ P.opfObjective (y ∘ Sum.inl) = r}) := by rfl

theorem OPFProblem.reducedSDPOptVal_le_of_feasible {P : OPFProblem Ng Nd} {y : YVar Ng → ℝ}
    {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (h : P.IsReducedSDPFeasible y X) :
    P.reducedSDPOptVal ≤ (P.opfObjective (y ∘ Sum.inl) : EReal) :=
  sInf_le ⟨P.opfObjective (y ∘ Sum.inl), ⟨y, X, h, rfl⟩, rfl⟩

theorem OPFProblem.le_reducedSDPOptVal_iff {P : OPFProblem Ng Nd} {v : EReal} :
    v ≤ P.reducedSDPOptVal ↔
      ∀ y X, P.IsReducedSDPFeasible y X → v ≤ (P.opfObjective (y ∘ Sum.inl) : EReal) := by
  rw [OPFProblem.reducedSDPOptVal_def, le_sInf_iff, Set.forall_mem_image]
  refine ⟨fun h y X hf ↦ h ⟨y, X, hf, rfl⟩, ?_⟩
  rintro h _ ⟨y, X, hf, rfl⟩
  exact h y X hf

/-- Exact equivalence `P.sdpOptVal = P.reducedSDPOptVal` under `∀ i, 0 ≤ C_{i,i}`. -/
theorem OPFProblem.sdpOptVal_eq_reducedSDPOptVal (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    P.sdpOptVal = P.reducedSDPOptVal := by
  refine le_antisymm ?_ ?_
  · rw [OPFProblem.le_reducedSDPOptVal_iff]
    intro y X hf
    rw [OPFProblem.isReducedSDPFeasible_iff] at hf
    have hsdp : P.IsSDPFeasible y (Matrix.vecMulVec y y) X := by
      rw [OPFProblem.isSDPFeasible_iff]
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, posSemidef_liftYBlock_vecMulVec y, hf.2.2.2.2⟩
    have hobj : P.sdpObjective (Matrix.vecMulVec y y) y = P.opfObjective (y ∘ Sum.inl) := by
      simp [OPFProblem.sdpObjective_apply, OPFProblem.opfObjective_apply,
        Matrix.vecMulVec_apply, sq]
    simpa only [hobj] using P.sdpOptVal_le_of_feasible hsdp
  · rw [OPFProblem.le_sdpOptVal_iff]
    intro y Y X hf
    have hred : P.IsReducedSDPFeasible y X := by
      rw [OPFProblem.isSDPFeasible_iff] at hf
      rw [OPFProblem.isReducedSDPFeasible_iff]
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2⟩
    exact (P.reducedSDPOptVal_le_of_feasible hred).trans
      (EReal.coe_le_coe_iff.mpr (P.opfObjective_le_sdpObjective_of_isSDPFeasible hC hf))

/-- Every `(OPF)`-feasible solution lifts to a feasible solution of `(SDP)`. -/
theorem OPFProblem.isSDPFeasible_of_isOPFFeasible (P : OPFProblem Ng Nd)
    {e f : Bus Ng Nd → ℝ} {p q : Ng → ℝ} (hf : P.IsOPFFeasible e f p q) :
    P.IsSDPFeasible (Sum.elim p q) (Matrix.vecMulVec (Sum.elim p q) (Sum.elim p q))
      (Matrix.vecMulVec (Sum.elim e f) (Sum.elim e f)) := by
  rw [OPFProblem.isOPFFeasible_iff] at hf
  rw [OPFProblem.isSDPFeasible_iff]
  have hcomp := (P.compactEq_iff_powerBalance e f p q).mpr ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
  refine ⟨hcomp, fun b ↦ ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2,
    posSemidef_liftYBlock_vecMulVec (Sum.elim p q), ?_⟩
  · simpa only [Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr, ← sq] using hf.2.2.2.2.1 b
  · rw [← star_trivial (Sum.elim e f)]
    exact Matrix.posSemidef_vecMulVec_self_star (Sum.elim e f)

/-- Rank relaxation lower bound `v(SDP) ≤ v(OPF)`. -/
theorem OPFProblem.sdpOptVal_le_opfOptVal (P : OPFProblem Ng Nd) :
    P.sdpOptVal ≤ P.opfOptVal := by
  rw [OPFProblem.le_opfOptVal_iff]
  intro e f p q hf
  have hobj : P.sdpObjective (Matrix.vecMulVec (Sum.elim p q) (Sum.elim p q)) (Sum.elim p q) =
      P.opfObjective p := by
    simp [OPFProblem.sdpObjective_apply, OPFProblem.opfObjective_apply, Matrix.vecMulVec_apply, sq]
  simpa only [hobj] using P.sdpOptVal_le_of_feasible (P.isSDPFeasible_of_isOPFFeasible hf)

end ReducedSDP

section Theorem1Part1AndWeakDuality

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]

section WithNonemptyBusWeak

variable [Nonempty (Bus Ng Nd)]

/-- Exact repaired trace identity for `compactIneqOne` at `(x = 0, y, z = diag X)` when
`⟨A_r, X⟩ + a_rᵀ y = b_r`. -/
theorem OPFProblem.compactIneqOne_zero_diag_eq (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    {y : YVar Ng → ℝ} {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ}
    (heq : Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y = P.rhsVal r) :
    P.compactIneqOne r 0 y (fun k ↦ X k k) =
      -Matrix.symmTraceInner (P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinPos r)) X := by
  classical
  have htr : Matrix.symmTraceInner (diagMatrix (fun _ ↦ P.lambdaMinPos r)) X =
      P.lambdaMinPos r * ∑ k : XVar Ng Nd, X k k := by
    simp only [diagMatrix_eq_diagonal, Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  rw [OPFProblem.compactIneqOne_def, Matrix.symmTraceInner_sub_left, htr]
  have hzero : Matrix.vecMulVec (0 : XVar Ng Nd → ℝ) (0 : XVar Ng Nd → ℝ) = 0 := by
    ext i j; simp
  rw [hzero, Matrix.symmTraceInner_zero_right, zero_add, quadPairDiff_zero_left]
  linarith

/-- Exact repaired trace identity for `compactIneqTwo` at `(x = 0, y, z = diag X)` when
`⟨A_r, X⟩ + a_rᵀ y = b_r`. -/
theorem OPFProblem.compactIneqTwo_zero_diag_eq (P : OPFProblem Ng Nd) (r : Constr Ng Nd)
    {y : YVar Ng → ℝ} {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ}
    (heq : Matrix.symmTraceInner (P.quadMat r) X + P.linVec r ⬝ᵥ y = P.rhsVal r) :
    P.compactIneqTwo r 0 y (fun k ↦ X k k) =
      -Matrix.symmTraceInner (-P.quadMat r - diagMatrix (fun _ ↦ P.lambdaMinNeg r)) X := by
  classical
  have htr : Matrix.symmTraceInner (diagMatrix (fun _ ↦ P.lambdaMinNeg r)) X =
      P.lambdaMinNeg r * ∑ k : XVar Ng Nd, X k k := by
    simp only [diagMatrix_eq_diagonal, Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  rw [OPFProblem.compactIneqTwo_def, Matrix.symmTraceInner_sub_left, Matrix.symmTraceInner_neg_left,
    htr]
  have hzero : Matrix.vecMulVec (0 : XVar Ng Nd → ℝ) (0 : XVar Ng Nd → ℝ) = 0 := by
    ext i j; simp
  rw [hzero, Matrix.symmTraceInner_zero_right, neg_zero, zero_sub, quadPairDiff_zero_left,
    Matrix.symmTraceInner_neg_left, mul_neg]
  linarith

/-- Any `(SDP)`-feasible triple `(y, Y, X)` maps to `(0, y, diag X)` in `(\overline{OPF}_{φ,γ'})`.
(`CompactRelaxationsOfOPF.tex:420-444`). -/
theorem OPFProblem.isRelaxedOPFFeasible_zero_diag_of_isSDPFeasible (P : OPFProblem Ng Nd)
    {y : YVar Ng → ℝ} {Y : Matrix (YVar Ng) (YVar Ng) ℝ}
    {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ} (hf : P.IsSDPFeasible y Y X) :
    P.IsRelaxedOPFFeasible 0 y (fun k ↦ X k k) := by
  rw [OPFProblem.isSDPFeasible_iff] at hf
  rw [OPFProblem.isRelaxedOPFFeasible_iff]
  have hXpsd : X.PosSemidef := hf.2.2.2.2.2
  have hdiag_nn : ∀ k : XVar Ng Nd, 0 ≤ X k k := fun _ ↦ hXpsd.diag_nonneg
  refine ⟨hf.2.2.1, hf.2.2.2.1, hf.2.1, fun r ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [P.compactIneqOne_zero_diag_eq r (hf.1 r), neg_nonpos]
    exact (P.quadMat_sub_lambdaMinPos_posSemidef r).symmTraceInner_nonneg hXpsd
  · rw [P.compactIneqTwo_zero_diag_eq r (hf.1 r), neg_nonpos]
    exact (P.neg_quadMat_sub_lambdaMinNeg_posSemidef r).symmTraceInner_nonneg hXpsd
  · rw [OPFProblem.inOPFMcCormick_iff]
    intro k
    rw [Optimization.isQuadEnvelope_iff]
    refine ⟨by simp [hdiag_nn k], ?_⟩
    have hvb : 0 ≤ P.vMax (busOfXVar k) := by
      cases k with
      | inl b => linarith [(hf.2.1 b).2, hdiag_nn (Sum.inl b), hdiag_nn (Sum.inr b)]
      | inr b => linarith [(hf.2.1 b).2, hdiag_nn (Sum.inl b), hdiag_nn (Sum.inr b)]
    rw [Pi.zero_apply, mul_zero, zero_sub, P.mcLower_mul_mcUpper k hvb]
    cases k with
    | inl b => linarith [(hf.2.1 b).2, hdiag_nn (Sum.inr b)]
    | inr b => linarith [(hf.2.1 b).2, hdiag_nn (Sum.inl b)]

omit [Nonempty (Bus Ng Nd)] in
/-- Objective comparison `h_{φ,γ'}(0, y, diag X) ≤ h(Y, p)` (`CompactRelaxationsOfOPF.tex:446-455`).
-/
theorem OPFProblem.paramObj_zero_diag_le_sdpObjective (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) {φ : Constr Ng Nd → ℝ} {γ' : XVar Ng Nd → ℝ}
    (hparam : P.IsBestRelaxParamFeasible φ γ') {y : YVar Ng → ℝ}
    {Y : Matrix (YVar Ng) (YVar Ng) ℝ} {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ}
    (hf : P.IsSDPFeasible y Y X) :
    P.paramObj φ γ' 0 y (fun k ↦ X k k) ≤ P.sdpObjective Y y := by
  classical
  rw [OPFProblem.isBestRelaxParamFeasible_iff] at hparam
  rw [OPFProblem.isSDPFeasible_iff] at hf
  have hzero : Matrix.vecMulVec (0 : XVar Ng Nd → ℝ) (0 : XVar Ng Nd → ℝ) = 0 := by
    ext i j; simp
  have htr : Matrix.symmTraceInner (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ') X =
      ∑ r : Constr Ng Nd, φ r * Matrix.symmTraceInner (P.quadMat r) X + γ' ⬝ᵥ fun k ↦ X k k := by
    rw [Matrix.symmTraceInner_add_left, Matrix.symmTraceInner_sum_left]
    simp only [Matrix.symmTraceInner_smul_left, diagMatrix_eq_diagonal]
    congr 1
    simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      dotProduct]
  have htr_nn : 0 ≤ Matrix.symmTraceInner
      (∑ r : Constr Ng Nd, φ r • P.quadMat r + diagMatrix γ') X :=
    hparam.symmTraceInner_nonneg hf.2.2.2.2.2
  have hlin_sum : ∑ r : Constr Ng Nd, φ r * (P.linVec r ⬝ᵥ y - P.rhsVal r) =
      -∑ r : Constr Ng Nd, φ r * Matrix.symmTraceInner (P.quadMat r) X := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := hf.1 r
    have hdiff : P.linVec r ⬝ᵥ y - P.rhsVal r = -Matrix.symmTraceInner (P.quadMat r) X := by
      linarith
    rw [hdiff]
    ring
  have hcost : P.opfObjective (y ∘ Sum.inl) ≤ P.sdpObjective Y y :=
    P.opfObjective_le_sdpObjective_of_isSDPFeasible hC
      ((OPFProblem.isSDPFeasible_iff _ _ _ _).mpr hf)
  rw [OPFProblem.paramObj_def, hzero, Matrix.symmTraceInner_zero_right, add_zero, hlin_sum]
  linarith

/-- For every feasible `(φ, γ')` of `(P)`, `v(\overline{OPF}_{φ,γ'}) ≤ v(SDP)` when
`∀ i, 0 ≤ C_{i,i}`. -/
theorem OPFProblem.relaxedOPFOptVal_le_sdpOptVal (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) {φ : Constr Ng Nd → ℝ} {γ' : XVar Ng Nd → ℝ}
    (hparam : P.IsBestRelaxParamFeasible φ γ') :
    P.relaxedOPFOptVal φ γ' ≤ P.sdpOptVal := by
  rw [OPFProblem.le_sdpOptVal_iff]
  intro y Y X hf
  have hrel := P.isRelaxedOPFFeasible_zero_diag_of_isSDPFeasible hf
  exact (P.relaxedOPFOptVal_le_of_feasible hrel).trans
    (EReal.coe_le_coe_iff.mpr (P.paramObj_zero_diag_le_sdpObjective hC hparam hf))

/-- Theorem 1, part 1: `v(P) ≤ v(SDP)` under `∀ i, 0 ≤ C_{i,i}`
(`CompactRelaxationsOfOPF.tex:409-456`). -/
theorem OPFProblem.bestRelaxOptVal_le_sdpOptVal (P : OPFProblem Ng Nd)
    (hC : ∀ i : Ng, 0 ≤ P.costQuad i) :
    P.bestRelaxOptVal ≤ P.sdpOptVal :=
  OPFProblem.bestRelaxOptVal_le_iff.mpr fun _ _ hparam ↦
    P.relaxedOPFOptVal_le_sdpOptVal hC hparam

end WithNonemptyBusWeak

/-- Every `(D)`-feasible dual solution yields a feasible `(P)` parameter `(d.phi, d.gammaPrime)`. -/
theorem OPFProblem.isBestRelaxParamFeasible_of_isSDPDualFeasible (P : OPFProblem Ng Nd)
    {d : OPFDualVars Ng Nd} (hd : P.IsSDPDualFeasible d) :
    P.IsBestRelaxParamFeasible d.phi d.gammaPrime := by
  rw [P.isSDPDualFeasible_iff, P.dualBlockMatrix_def,
    Matrix.posSemidef_fromBlocks_zero_iff] at hd
  rw [P.isBestRelaxParamFeasible_iff, ← P.dualBotBlock_def]
  exact hd.1.2

private lemma dualLinSlack_dotProduct_eq
    (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) (y : YVar Ng → ℝ) :
    P.dualLinSlack d ⬝ᵥ y =
      ∑ i : Ng, P.costLin i * y (Sum.inl i) +
      ∑ i : Ng, (d.thetaBarP i * y (Sum.inl i) - d.thetaUnderlineP i * y (Sum.inl i) +
        d.thetaBarQ i * y (Sum.inr i) - d.thetaUnderlineQ i * y (Sum.inr i)) +
      ∑ r : Constr Ng Nd, d.phi r * (P.linVec r ⬝ᵥ y) := by
  have hdot : P.dualLinSlack d ⬝ᵥ y =
      (P.costVec ⬝ᵥ y) + (d.thetaBar ⬝ᵥ y - d.thetaUnderline ⬝ᵥ y) +
        ∑ r : Constr Ng Nd, d.phi r * (P.linVec r ⬝ᵥ y) := by
    simp only [dotProduct, OPFProblem.dualLinSlack_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hphi : ∑ x : YVar Ng, (∑ r : Constr Ng Nd, d.phi r * P.linVec r x) * y x =
        ∑ r : Constr Ng Nd, d.phi r * ∑ x : YVar Ng, P.linVec r x * y x := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hphi]
    ring
  have hc : P.costVec ⬝ᵥ y = ∑ i : Ng, P.costLin i * y (Sum.inl i) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hth : d.thetaBar ⬝ᵥ y - d.thetaUnderline ⬝ᵥ y =
      ∑ i : Ng, (d.thetaBarP i * y (Sum.inl i) - d.thetaUnderlineP i * y (Sum.inl i) +
        d.thetaBarQ i * y (Sum.inr i) - d.thetaUnderlineQ i * y (Sum.inr i)) := by
    simp only [dotProduct, Fintype.sum_sum_type, OPFDualVars.thetaBar_inl,
      OPFDualVars.thetaBar_inr, OPFDualVars.thetaUnderline_inl, OPFDualVars.thetaUnderline_inr,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot, hc, hth]

omit [Fintype Nd] in
private lemma theta_dual_bound_le (P : OPFProblem Ng Nd)
    (d : OPFDualVars Ng Nd) (y : YVar Ng → ℝ)
    (hd : ∀ i : Ng, 0 ≤ d.thetaBarP i ∧ 0 ≤ d.thetaUnderlineP i ∧
      0 ≤ d.thetaBarQ i ∧ 0 ≤ d.thetaUnderlineQ i)
    (hp : ∀ i : Ng, P.pMin i ≤ y (Sum.inl i) ∧ y (Sum.inl i) ≤ P.pMax i)
    (hq : ∀ i : Ng, P.qMin i ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ P.qMax i) :
    ∑ i : Ng, (d.thetaUnderlineP i * P.pMin i + d.thetaUnderlineQ i * P.qMin i -
        d.thetaBarP i * P.pMax i - d.thetaBarQ i * P.qMax i) ≤
      ∑ i : Ng, (d.thetaUnderlineP i * y (Sum.inl i) - d.thetaBarP i * y (Sum.inl i) +
        d.thetaUnderlineQ i * y (Sum.inr i) - d.thetaBarQ i * y (Sum.inr i)) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hd i
  obtain ⟨hp1, hp2⟩ := hp i
  obtain ⟨hq1, hq2⟩ := hq i
  have a1 := mul_le_mul_of_nonneg_left hp1 h2
  have a2 := mul_le_mul_of_nonneg_left hp2 h1
  have a3 := mul_le_mul_of_nonneg_left hq1 h4
  have a4 := mul_le_mul_of_nonneg_left hq2 h3
  linarith

private lemma gamma_dual_bound_le
    (P : OPFProblem Ng Nd) (d : OPFDualVars Ng Nd) (w : Bus Ng Nd → ℝ)
    (hd : ∀ b : Bus Ng Nd, 0 ≤ d.gammaBar b ∧ 0 ≤ d.gammaUnderline b)
    (hw : ∀ b : Bus Ng Nd, P.vMin b ≤ w b ∧ w b ≤ P.vMax b) :
    ∑ b : Bus Ng Nd, (d.gammaUnderline b * P.vMin b - d.gammaBar b * P.vMax b) ≤
      ∑ b : Bus Ng Nd, (d.gammaUnderline b - d.gammaBar b) * w b := by
  refine Finset.sum_le_sum fun b _ ↦ ?_
  obtain ⟨hg1, hg2⟩ := hd b
  obtain ⟨hv1, hv2⟩ := hw b
  have a1 := mul_le_mul_of_nonneg_left hv1 hg2
  have a2 := mul_le_mul_of_nonneg_left hv2 hg1
  linarith

section WithNonemptyBusDual

variable [Nonempty (Bus Ng Nd)]

/-- Pointwise dual weak duality `v_D(d) ≤ h_{φ,γ'}(x, y, z)` on any `(\overline{OPF}_{φ,γ'})`-
feasible `(x, y, z)` (`CompactRelaxationsOfOPF.tex:477-491`). -/
theorem OPFProblem.sdpDualObjective_le_paramObj (P : OPFProblem Ng Nd)
    {d : OPFDualVars Ng Nd} (hd : P.IsSDPDualFeasible d)
    {x : XVar Ng Nd → ℝ} {y : YVar Ng → ℝ} {z : XVar Ng Nd → ℝ}
    (hf : P.IsRelaxedOPFFeasible x y z) :
    P.sdpDualObjective d ≤ P.paramObj d.phi d.gammaPrime x y z := by
  rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
    Matrix.posSemidef_fromBlocks_zero_iff] at hd
  rw [OPFProblem.isRelaxedOPFFeasible_iff] at hf
  have htop_nn : 0 ≤ Sum.elim (fun _ : Unit ↦ (1 : ℝ)) y ⬝ᵥ
      (P.dualTopBlock d *ᵥ Sum.elim (fun _ : Unit ↦ (1 : ℝ)) y) := by
    simpa only [star_trivial] using hd.1.1.dotProduct_mulVec_nonneg _
  rw [P.dualTopBlock_dotProduct_mulVec, one_pow, one_mul, one_mul] at htop_nn
  have hbot_nn : 0 ≤ Matrix.symmTraceInner (P.dualBotBlock d) (Matrix.vecMulVec x x) := by
    refine hd.1.2.symmTraceInner_nonneg ?_
    rw [← star_trivial x]
    exact Matrix.posSemidef_vecMulVec_self_star x
  have hg : d.gammaPrime ⬝ᵥ z =
      ∑ b : Bus Ng Nd, (d.gammaBar b - d.gammaUnderline b) * (z (Sum.inl b) + z (Sum.inr b)) := by
    rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr]
      ring
  have hslack := dualLinSlack_dotProduct_eq P d y
  have htheta_le := theta_dual_bound_le P d y hd.2.2 hf.1 hf.2.1
  have hgam_le := gamma_dual_bound_le P d (fun b ↦ z (Sum.inl b) + z (Sum.inr b)) hd.2.1 hf.2.2.1
  have hobj_split : P.opfObjective (y ∘ Sum.inl) =
      ∑ i : Ng, P.costQuad i * y (Sum.inl i) ^ 2 + ∑ i : Ng, P.costLin i * y (Sum.inl i) := by
    simp only [OPFProblem.opfObjective_apply, Function.comp_def, Finset.sum_add_distrib]
  have hphi_split : ∑ r : Constr Ng Nd, d.phi r * (P.linVec r ⬝ᵥ y - P.rhsVal r) =
      ∑ r : Constr Ng Nd, d.phi r * (P.linVec r ⬝ᵥ y) -
        ∑ r : Constr Ng Nd, d.phi r * P.rhsVal r := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hgam_neg : ∑ b : Bus Ng Nd, (d.gammaUnderline b - d.gammaBar b) *
        (z (Sum.inl b) + z (Sum.inr b)) =
      -(∑ b : Bus Ng Nd, (d.gammaBar b - d.gammaUnderline b) *
        (z (Sum.inl b) + z (Sum.inr b))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hth_neg : ∑ i : Ng, (d.thetaUnderlineP i * y (Sum.inl i) - d.thetaBarP i * y (Sum.inl i) +
        d.thetaUnderlineQ i * y (Sum.inr i) - d.thetaBarQ i * y (Sum.inr i)) =
      -(∑ i : Ng, (d.thetaBarP i * y (Sum.inl i) - d.thetaUnderlineP i * y (Sum.inl i) +
        d.thetaBarQ i * y (Sum.inr i) - d.thetaUnderlineQ i * y (Sum.inr i))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [OPFProblem.sdpDualObjective_def, OPFProblem.paramObj_def, ← OPFProblem.dualBotBlock_def, hg,
    hobj_split, hphi_split]
  linarith [htop_nn, hbot_nn, hslack, htheta_le, hgam_le, hgam_neg, hth_neg]

/-- Every `(D)`-feasible `d` lower-bounds `P.relaxedOPFOptVal d.phi d.gammaPrime`. -/
theorem OPFProblem.sdpDualObjective_le_relaxedOPFOptVal (P : OPFProblem Ng Nd)
    {d : OPFDualVars Ng Nd} (hd : P.IsSDPDualFeasible d) :
    (P.sdpDualObjective d : EReal) ≤ P.relaxedOPFOptVal d.phi d.gammaPrime := by
  rw [OPFProblem.le_relaxedOPFOptVal_iff]
  intro x y z hf
  exact EReal.coe_le_coe_iff.mpr (P.sdpDualObjective_le_paramObj hd hf)

/-- Weak duality `v(D) ≤ v(P)` (`CompactRelaxationsOfOPF.tex:457-491`). -/
theorem OPFProblem.sdpDualOptVal_le_bestRelaxOptVal (P : OPFProblem Ng Nd) :
    P.sdpDualOptVal ≤ P.bestRelaxOptVal := by
  rw [OPFProblem.sdpDualOptVal_le_iff]
  intro d hd
  exact (P.sdpDualObjective_le_relaxedOPFOptVal hd).trans
    (P.relaxedOPFOptVal_le_bestRelaxOptVal (P.isBestRelaxParamFeasible_of_isSDPDualFeasible hd))

end WithNonemptyBusDual

/-- Direct primal–dual SDP weak duality `v_D(d) ≤ h(Y, p)` without `Nonempty Bus` or
`costQuad ≥ 0`. -/
theorem OPFProblem.sdpDualObjective_le_sdpObjective (P : OPFProblem Ng Nd)
    {d : OPFDualVars Ng Nd} (hd : P.IsSDPDualFeasible d) {y : YVar Ng → ℝ}
    {Y : Matrix (YVar Ng) (YVar Ng) ℝ} {X : Matrix (XVar Ng Nd) (XVar Ng Nd) ℝ}
    (hf : P.IsSDPFeasible y Y X) :
    P.sdpDualObjective d ≤ P.sdpObjective Y y := by
  rw [OPFProblem.isSDPDualFeasible_iff, OPFProblem.dualBlockMatrix_def,
    Matrix.posSemidef_fromBlocks_zero_iff] at hd
  rw [OPFProblem.isSDPFeasible_iff] at hf
  have htop_nn : 0 ≤ Matrix.symmTraceInner (P.dualTopBlock d) (liftYBlock y Y) :=
    hd.1.1.symmTraceInner_nonneg hf.2.2.2.2.1
  rw [P.dualTopBlock_symmTraceInner_liftYBlock] at htop_nn
  have hbot_nn : 0 ≤ Matrix.symmTraceInner (P.dualBotBlock d) X :=
    hd.1.2.symmTraceInner_nonneg hf.2.2.2.2.2
  rw [OPFProblem.dualBotBlock_def, Matrix.symmTraceInner_add_left,
    Matrix.symmTraceInner_sum_left] at hbot_nn
  simp only [Matrix.symmTraceInner_smul_left] at hbot_nn
  have heq_r : ∑ r : Constr Ng Nd, d.phi r * Matrix.symmTraceInner (P.quadMat r) X =
      ∑ r : Constr Ng Nd, d.phi r * P.rhsVal r -
        ∑ r : Constr Ng Nd, d.phi r * (P.linVec r ⬝ᵥ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := hf.1 r
    have htr : Matrix.symmTraceInner (P.quadMat r) X = P.rhsVal r - P.linVec r ⬝ᵥ y := by linarith
    rw [htr]
    ring
  have hdiagX : Matrix.symmTraceInner (diagMatrix d.gammaPrime) X =
      ∑ b : Bus Ng Nd, (d.gammaBar b - d.gammaUnderline b) *
        (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) := by
    classical
    simp only [diagMatrix_eq_diagonal, Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [OPFDualVars.gammaPrime_inl, OPFDualVars.gammaPrime_inr]
      ring
  have hslack := dualLinSlack_dotProduct_eq P d y
  have htheta_le := theta_dual_bound_le P d y hd.2.2 hf.2.2.1 hf.2.2.2.1
  have hgam_le := gamma_dual_bound_le P d
    (fun b ↦ X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) hd.2.1 hf.2.1
  have hobj_split : P.sdpObjective Y y =
      ∑ i : Ng, P.costQuad i * Y (Sum.inl i) (Sum.inl i) +
        ∑ i : Ng, P.costLin i * y (Sum.inl i) := by
    simp only [OPFProblem.sdpObjective_apply, Finset.sum_add_distrib]
  have hgam_neg : ∑ b : Bus Ng Nd, (d.gammaUnderline b - d.gammaBar b) *
        (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b)) =
      -(∑ b : Bus Ng Nd, (d.gammaBar b - d.gammaUnderline b) *
        (X (Sum.inl b) (Sum.inl b) + X (Sum.inr b) (Sum.inr b))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hth_neg : ∑ i : Ng, (d.thetaUnderlineP i * y (Sum.inl i) - d.thetaBarP i * y (Sum.inl i) +
        d.thetaUnderlineQ i * y (Sum.inr i) - d.thetaBarQ i * y (Sum.inr i)) =
      -(∑ i : Ng, (d.thetaBarP i * y (Sum.inl i) - d.thetaUnderlineP i * y (Sum.inl i) +
        d.thetaBarQ i * y (Sum.inr i) - d.thetaUnderlineQ i * y (Sum.inr i))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [OPFProblem.sdpDualObjective_def, hobj_split]
  linarith [htop_nn, hbot_nn, heq_r, hdiagX, hslack, htheta_le, hgam_le, hgam_neg, hth_neg]

/-- Direct SDP weak duality `v(D) ≤ v(SDP)` in `EReal`. -/
theorem OPFProblem.sdpDualOptVal_le_sdpOptVal (P : OPFProblem Ng Nd) :
    P.sdpDualOptVal ≤ P.sdpOptVal :=
  OPFProblem.sdpDualOptVal_le_iff.mpr fun _ hd ↦
    OPFProblem.le_sdpOptVal_iff.mpr fun _ _ _ hf ↦
      EReal.coe_le_coe_iff.mpr (P.sdpDualObjective_le_sdpObjective hd hf)

end Theorem1Part1AndWeakDuality

end Papers.arxiv_2105_00453
