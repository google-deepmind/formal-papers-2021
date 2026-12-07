module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Funext
public import Papers.arxiv_2104_00394.StructuralPerturbation

import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Global Observability Assumption and Row-Stochastic Structural Observability

This module formalizes Assumption 1, Remark 1, Lemma 1, and Section III.D item 2 from
`arXiv:2104.00394v2`:

1. **Global plant observability and neighborhood non-observability**:
`IsGloballyObservablePlant` (invertible plant matrix `A` and globally
   observable pair `(A, C)`), detectability consequence `IsGloballyObservablePlant.isDetectable`,
   aggregated in-neighborhood measurement row `inNeighborhoodSensorSum`, and a concrete strongly
   connected self-damped witness `exists_globallyObservable_not_inNeighborhood_observable` where
   neither individual sensors nor in-neighborhood sensor sums are locally observable.
2. **Row-stochastic structural observability and Zariski genericity (`\label{lem_irreducible}`,
   Section III.D item 2)**: via Perron–Frobenius similarity scaling
   (`P_{ij} = W_{ij} u_j / (r u_i)`) of `exists_structuredMatrices_isObservable`, we prove
   unconditional existence of an irreducible
   self-damped row-stochastic realization `P₀ ∈ structuredMatrices D ℝ` making
   `(P₀ ⊗ₖ A, obsDiagGram C)` observable (`exists_structuredMatrices_rowStochastic_isObservable`),
   unconditional Zariski-dense polynomial nonvanishing (`exists_zariski_dense_observable_weights`),
   affine-line finiteness (`finite_not_isObservable_affine_line`), and generic pattern-preserving
   row-stochastic observability for any irreducible self-damped consensus matrix `P`
   (`isStructurallyObservable_kronecker_of_isIrreducible`,
   `exists_close_samePattern_rowStochastic_isObservable_of_isIrreducible`), plus the two-sensor
   distributed benchmark `exists_distributed_observable_not_locally_observable_witness`.

## Main declarations

* `Papers.arxiv_2104_00394.IsGloballyObservablePlant`,
  `Papers.arxiv_2104_00394.IsGloballyObservablePlant.isDetectable`,
  `Papers.arxiv_2104_00394.inNeighborhoodSensorSum`,
  `Papers.arxiv_2104_00394.exists_globallyObservable_not_inNeighborhood_observable`.
* `Papers.arxiv_2104_00394.finite_not_isObservable_affine_line`,
  `Papers.arxiv_2104_00394.exists_structuredMatrices_rowStochastic_isObservable`,
  `Papers.arxiv_2104_00394.exists_zariski_dense_observable_weights`,
  `Papers.arxiv_2104_00394.isStructurallyObservable_kronecker_of_isIrreducible`,
  `Papers.arxiv_2104_00394.exists_close_samePattern_rowStochastic_isObservable_of_isIrreducible`,
  `Papers.arxiv_2104_00394.exists_distributed_observable_not_locally_observable_witness`.

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`):
* Section II.A, Assumption 1: `IsGloballyObservablePlant`,
  `IsGloballyObservablePlant.isDetectable`,
  `exists_globallyObservable_not_inNeighborhood_observable`.
* Section III, Remark 1: `inNeighborhoodSensorSum`,
  `exists_globallyObservable_not_inNeighborhood_observable`.
* Section III, Lemma 1:
  `isStructurallyObservable_kronecker_of_isIrreducible`,
  `exists_close_samePattern_rowStochastic_isObservable_of_isIrreducible`,
  `exists_structuredMatrices_rowStochastic_isObservable`.
* Section III.D, item 2: `exists_zariski_dense_observable_weights`,
  `finite_not_isObservable_affine_line`.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Global Plant Observability Assumption and In-Neighborhood Sensor Sums -/

section GlobalObservabilityAndNeighborhoods

/-- **Global plant observability**: the plant matrix `A` is full-rank
(`IsUnit A.det`) and the stacked multi-sensor pair `(A, C)` is globally observable. -/
def IsGloballyObservablePlant {N n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  IsUnit A.det ∧ Matrix.IsObservable A C

/-- Definitional unfolding of `IsGloballyObservablePlant`. -/
@[simp, grind =]
theorem isGloballyObservablePlant_def {N n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ) :
    IsGloballyObservablePlant A C ↔ IsUnit A.det ∧ Matrix.IsObservable A C :=
  Iff.rfl

/-- Under `IsGloballyObservablePlant A C`, the pair `(A, C)` is also detectable. -/
theorem IsGloballyObservablePlant.isDetectable {N n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin N) (Fin n) ℝ}
    (h : IsGloballyObservablePlant A C) : Matrix.IsDetectable A C :=
  h.2.isDetectable

/-- Aggregated `1 × n` measurement row `∑_{j ∈ N_i} C_j` over the in-neighborhood
`N_i = {j | D.Adj j i}` of sensor `i`. -/
noncomputable def inNeighborhoodSensorSum {N n : ℕ}
    (D : Digraph (Fin N)) (C : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    Matrix (Fin 1) (Fin n) ℝ := by
  classical
  exact Matrix.of fun _ l ↦ ∑ j : Fin N, if D.Adj j i then C j l else 0

/-- Entrywise evaluation of `inNeighborhoodSensorSum` under decidable adjacency. -/
@[simp, grind =]
theorem inNeighborhoodSensorSum_apply {N n : ℕ}
    (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (C : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) (r : Fin 1) (l : Fin n) :
    inNeighborhoodSensorSum D C i r l = ∑ j : Fin N, if D.Adj j i then C j l else 0 := by
  dsimp [inNeighborhoodSensorSum]
  congr 1
  ext j
  by_cases h : D.Adj j i
  · simp [h]
  · simp [h]

/-- **Witness for Assumption 1 and Remark 1**: on a
strongly connected, self-damped `3`-sensor directed cycle (`0 → 1 → 2 → 0` with self-loops) and
invertible unstable `3`-state plant `A = diag(2, 3, 5)` with `C = I_3`, `(A, C)` satisfies
`IsGloballyObservablePlant A C`, whereas at every sensor `i : Fin 3` neither `(A, sensorRow C i)`
nor `(A, inNeighborhoodSensorSum D C i)` is observable. -/
theorem exists_globallyObservable_not_inNeighborhood_observable :
    ∃ (D : Digraph (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ u v : Fin 3, Relation.ReflTransGen D.Adj u v) ∧
      (∀ i : Fin 3, D.Adj i i) ∧
      IsGloballyObservablePlant A C ∧
      (∀ i : Fin 3, ¬ Matrix.IsObservable A (sensorRow C i)) ∧
      (∀ i : Fin 3, ¬ Matrix.IsObservable A (inNeighborhoodSensorSum D C i)) := by
  let D : Digraph (Fin 3) := ⟨fun j i ↦ i = j ∨ i = j + 1⟩
  let dVal : Fin 3 → ℝ := ![2, 3, 5]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal dVal
  let C : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hSelf : ∀ i : Fin 3, D.Adj i i := fun i ↦ Or.inl rfl
  have hStep : ∀ u : Fin 3, D.Adj u (u + 1) := fun u ↦ Or.inr rfl
  have hSC : ∀ u v : Fin 3, Relation.ReflTransGen D.Adj u v := by
    intro u v
    fin_cases u
    · fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (hStep 0)
      · exact (Relation.ReflTransGen.single (hStep 0)).tail (hStep 1)
    · fin_cases v
      · exact (Relation.ReflTransGen.single (hStep 1)).tail (hStep 2)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (hStep 1)
    · fin_cases v
      · exact Relation.ReflTransGen.single (hStep 2)
      · exact (Relation.ReflTransGen.single (hStep 2)).tail (hStep 0)
      · exact Relation.ReflTransGen.refl
  have hAdet : IsUnit A.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    dsimp [dVal]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAC : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    simpa [C] using hx 0
  have hpow_single : ∀ (j₀ : Fin 3) (k : ℕ),
      (A ^ k) *ᵥ Pi.single j₀ (1 : ℝ) = (dVal j₀ ^ k) • Pi.single j₀ (1 : ℝ) := by
    intro j₀ k
    induction k with
    | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      have hA_single : A *ᵥ Pi.single j₀ (1 : ℝ) = dVal j₀ • Pi.single j₀ (1 : ℝ) := by
        ext l
        by_cases hlj : l = j₀
        · subst hlj
          simp [A, Matrix.mulVec_diagonal]
        · simp [A, Matrix.mulVec_diagonal, hlj]
      rw [hA_single, smul_smul, ← pow_succ]
  have hnot_obs_of_orth : ∀ (G : Matrix (Fin 1) (Fin 3) ℝ) (j₀ : Fin 3),
      G 0 j₀ = 0 → ¬ Matrix.IsObservable A G := by
    intro G j₀ hG0 hobs
    rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
    have hv0 : (Pi.single j₀ (1 : ℝ) : Fin 3 → ℝ) = 0 := by
      refine hobs (Pi.single j₀ 1) fun k ↦ ?_
      rw [← Matrix.mulVec_mulVec, hpow_single j₀ k, Matrix.mulVec_smul]
      ext r
      fin_cases r
      rw [Matrix.mulVec_single_one]
      simp [Matrix.col_apply, hG0]
    have h1 := congrFun hv0 j₀
    simp at h1
  have hnot_loc : ∀ i : Fin 3, ¬ Matrix.IsObservable A (sensorRow C i) := by
    intro i
    fin_cases i
    · exact hnot_obs_of_orth (sensorRow C 0) 1 (by simp [sensorRow_apply, C])
    · exact hnot_obs_of_orth (sensorRow C 1) 0 (by simp [sensorRow_apply, C])
    · exact hnot_obs_of_orth (sensorRow C 2) 0 (by simp [sensorRow_apply, C])
  have hnot_nbhd : ∀ i : Fin 3, ¬ Matrix.IsObservable A (inNeighborhoodSensorSum D C i) := by
    classical
    intro i
    fin_cases i
    · refine hnot_obs_of_orth (inNeighborhoodSensorSum D C 0) 1 ?_
      rw [inNeighborhoodSensorSum_apply, Fin.sum_univ_three]
      simp [D, C]
    · refine hnot_obs_of_orth (inNeighborhoodSensorSum D C 1) 2 ?_
      rw [inNeighborhoodSensorSum_apply, Fin.sum_univ_three]
      simp [D, C]
    · refine hnot_obs_of_orth (inNeighborhoodSensorSum D C 2) 0 ?_
      rw [inNeighborhoodSensorSum_apply, Fin.sum_univ_three]
      simp [D, C]
  exact ⟨D, A, C, hSC, hSelf, ⟨hAdet, hAC⟩, hnot_loc, hnot_nbhd⟩

end GlobalObservabilityAndNeighborhoods

/-! ### 2. Polynomial Observability Gramian Locus and Affine-Line Finiteness -/

section PolynomialObservabilityLocus

private noncomputable def obsGramDetPolyOf {N n : ℕ} {σ : Type*}
    (V : Matrix (Fin N) (Fin N) (MvPolynomial σ ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ) : MvPolynomial σ ℝ :=
  let O := kalmanObsMatrix (V ⊗ₖ A.map MvPolynomial.C)
    ((obsDiagMatrix C).map MvPolynomial.C)
  (Oᵀ * O).det

private lemma eval_obsGramDetPolyOf {N n : ℕ} {σ : Type*}
    (V : Matrix (Fin N) (Fin N) (MvPolynomial σ ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ) (v : σ → ℝ) :
    MvPolynomial.eval v (obsGramDetPolyOf V A C) =
      ((kalmanObsMatrix (V.map (MvPolynomial.eval v) ⊗ₖ A) (obsDiagMatrix C))ᵀ *
        kalmanObsMatrix (V.map (MvPolynomial.eval v) ⊗ₖ A) (obsDiagMatrix C)).det := by
  let φ : MvPolynomial σ ℝ →+* ℝ := MvPolynomial.eval v
  have hk : (V ⊗ₖ A.map MvPolynomial.C).map φ = V.map φ ⊗ₖ A := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [φ]
  have hO : (kalmanObsMatrix (V ⊗ₖ A.map MvPolynomial.C)
      ((obsDiagMatrix C).map MvPolynomial.C)).map φ =
      kalmanObsMatrix (V.map φ ⊗ₖ A) (obsDiagMatrix C) := by
    ext p q
    simp only [Matrix.map_apply, kalmanObsMatrix_apply]
    have hpow : ((V ⊗ₖ A.map MvPolynomial.C) ^ p.1.val).map φ =
        (V.map φ ⊗ₖ A) ^ p.1.val := by
      rw [← hk]
      exact map_pow (RingHom.mapMatrix φ) (V ⊗ₖ A.map MvPolynomial.C) p.1.val
    simp only [Matrix.mul_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrFun (congrFun hpow j) q
    simp only [Matrix.map_apply] at hj
    rw [hj]
    simp [φ]
  let O := kalmanObsMatrix (V ⊗ₖ A.map MvPolynomial.C)
    ((obsDiagMatrix C).map MvPolynomial.C)
  change φ (Matrix.det (Oᵀ * O)) = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map, hO]

private lemma det_transpose_mul_self_ne_zero_iff_injective {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι] (O : Matrix κ ι ℝ) :
    (Oᵀ * O).det ≠ 0 ↔ Function.Injective O.mulVec := by
  refine ⟨fun hdet v₁ v₂ hv ↦ ?_, fun hinj hdet ↦ ?_⟩
  · have hsub : O *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have h0 : (Oᵀ * O) *ᵥ (v₁ - v₂) = 0 := by
      rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    have heq : v₁ - v₂ = 0 := by
      calc v₁ - v₂ = ((Oᵀ * O)⁻¹ * (Oᵀ * O)) *ᵥ (v₁ - v₂) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
        _ = 0 := by
            rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    exact sub_eq_zero.mp heq
  · obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = 0 := by
      calc (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = (v ᵥ* Oᵀ) ⬝ᵥ (O *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ (Oᵀ *ᵥ (O *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = 0 := by rw [Matrix.mulVec_mulVec, hv0, dotProduct_zero]
    exact hv_ne (hinj ((dotProduct_self_eq_zero.mp hdot).trans (Matrix.mulVec_zero O).symm))

private lemma eval_obsGramDetPolyOf_ne_zero_iff_isObservable {N n : ℕ} {σ : Type*}
    (V : Matrix (Fin N) (Fin N) (MvPolynomial σ ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ) (v : σ → ℝ) :
    MvPolynomial.eval v (obsGramDetPolyOf V A C) ≠ 0 ↔
      Matrix.IsObservable (V.map (MvPolynomial.eval v) ⊗ₖ A) (obsDiagGram C) := by
  rw [eval_obsGramDetPolyOf, det_transpose_mul_self_ne_zero_iff_injective,
    mulVec_kalmanObsMatrix_injective_iff_isObservable, ← isObservable_obsDiagGram_iff]

private lemma eval_mvPolynomial_eval₂_poly {σ : Type*} (f : σ → ℝ[X])
    (p : MvPolynomial σ ℝ) (t : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C f p).eval t = MvPolynomial.eval (fun s ↦ (f s).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p s ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, ih,
      map_mul, MvPolynomial.eval_X]

/-- Along any affine line `W(t) = (1 - t) • P₀ + t • P₁` through an observable consensus matrix
`P₀`, all but finitely many real parameters `t` yield an observable pair
`(W(t) ⊗ₖ A, obsDiagGram C)`. -/
theorem finite_not_isObservable_affine_line {N n : ℕ}
    {P₀ : Matrix (Fin N) (Fin N) ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ)
    (hP₀ : Matrix.IsObservable (P₀ ⊗ₖ A) (obsDiagGram C)) (P₁ : Matrix (Fin N) (Fin N) ℝ) :
    {t : ℝ | ¬ Matrix.IsObservable (((1 - t) • P₀ + t • P₁) ⊗ₖ A) (obsDiagGram C)}.Finite := by
  let V : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℝ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  have hmap : ∀ W : Matrix (Fin N) (Fin N) ℝ,
      V.map (MvPolynomial.eval fun ij ↦ W ij.1 ij.2) = W := fun W ↦ by
    ext i j
    simp [V]
  let f : Fin N × Fin N → ℝ[X] := fun ij ↦
    (1 - Polynomial.X) * Polynomial.C (P₀ ij.1 ij.2) + Polynomial.X * Polynomial.C (P₁ ij.1 ij.2)
  let q : ℝ[X] := MvPolynomial.eval₂ Polynomial.C f (obsGramDetPolyOf V A C)
  have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (fun ij ↦ ((1 - t) • P₀ + t • P₁) ij.1 ij.2)
      (obsGramDetPolyOf V A C) := fun t ↦ by
    dsimp only [q]
    rw [eval_mvPolynomial_eval₂_poly]
    refine congrArg (fun g ↦ MvPolynomial.eval g (obsGramDetPolyOf V A C)) ?_
    ext ij
    simp [f]
    ring
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h0 := hq_eval 0
    rw [hq0, Polynomial.eval_zero] at h0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
    exact (eval_obsGramDetPolyOf_ne_zero_iff_isObservable V A C
      (fun ij ↦ P₀ ij.1 ij.2)).mpr (by rwa [hmap P₀]) h0.symm
  refine (Set.not_infinite.mp fun hinf ↦
    hq_ne (Polynomial.eq_zero_of_infinite_isRoot q hinf)).subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hq_eval t]
  by_contra hne
  have hobs := (eval_obsGramDetPolyOf_ne_zero_iff_isObservable V A C _).mp hne
  rw [hmap] at hobs
  exact ht hobs

end PolynomialObservabilityLocus

/-! ### 3. Unconditional Structural Observability and Row-Stochastic Realizations -/

section UnconditionalStructuralObservability

private noncomputable def uniformStructuredStochastic {N : ℕ} (D : Digraph (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if D.Adj j i then ((Finset.univ.filter fun k : Fin N ↦ D.Adj k i).card : ℝ)⁻¹ else 0

private lemma uniformStructuredStochastic_props {N : ℕ} (D : Digraph (Fin N))
    (hSC : ∀ u v : Fin N, Relation.ReflTransGen D.Adj u v)
    (hSelf : ∀ i : Fin N, D.Adj i i) :
    uniformStructuredStochastic D ∈ structuredMatrices D ℝ ∧
      uniformStructuredStochastic D ∈ Matrix.rowStochastic ℝ (Fin N) ∧
      (uniformStructuredStochastic D).IsIrreducible ∧
      (∀ i : Fin N, 0 < uniformStructuredStochastic D i i) := by
  classical
  let deg (i : Fin N) : ℕ := (Finset.univ.filter fun k : Fin N ↦ D.Adj k i).card
  have hdeg_pos : ∀ i : Fin N, 0 < (deg i : ℝ) := by
    intro i
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      hSelf i⟩⟩)
  have happ : ∀ i j : Fin N,
      uniformStructuredStochastic D i j = if D.Adj j i then (deg i : ℝ)⁻¹ else 0 := by
    intro i j
    unfold uniformStructuredStochastic
    by_cases h : D.Adj j i
    · simp only [Matrix.of_apply, h, ↓reduceIte, deg]
    · simp only [Matrix.of_apply, h, ↓reduceIte]
  have hmem : uniformStructuredStochastic D ∈ structuredMatrices D ℝ := by
    rw [mem_structuredMatrices_iff]
    intro i j
    rw [happ i j]
    by_cases h : D.Adj j i
    · simp [h, (inv_pos.mpr (hdeg_pos i)).ne']
    · simp [h]
  have hnn : ∀ i j : Fin N, 0 ≤ uniformStructuredStochastic D i j := by
    intro i j
    rw [happ i j]
    by_cases h : D.Adj j i
    · simp [h, (inv_pos.mpr (hdeg_pos i)).le]
    · simp [h]
  have hstoch : uniformStructuredStochastic D ∈ Matrix.rowStochastic ℝ (Fin N) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨hnn, fun i ↦ ?_⟩
    have hsum : (∑ j : Fin N, uniformStructuredStochastic D i j) =
        ∑ j ∈ Finset.univ.filter (fun k : Fin N ↦ D.Adj k i), (deg i : ℝ)⁻¹ := by
      calc (∑ j : Fin N, uniformStructuredStochastic D i j)
          = ∑ j : Fin N, if D.Adj j i then (deg i : ℝ)⁻¹ else 0 :=
            Finset.sum_congr rfl fun j _ ↦ happ i j
        _ = ∑ j ∈ Finset.univ.filter (fun k : Fin N ↦ D.Adj k i), (deg i : ℝ)⁻¹ := by
            rw [← Finset.sum_filter]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (hdeg_pos i).ne'
  have hirr : (uniformStructuredStochastic D).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
    intro i j
    have hwalk := hSC j i
    induction hwalk with
    | refl =>
      have hp : 0 < uniformStructuredStochastic D j j := by
        rw [happ j j]
        simp only [hSelf j, ↓reduceIte]
        exact inv_pos.mpr (hdeg_pos j)
      exact Matrix.hasAccess_of_pos hp
    | @tail b c _ hbc ih =>
      have hp : 0 < uniformStructuredStochastic D c b := by
        rw [happ c b]
        simp only [hbc, ↓reduceIte]
        exact inv_pos.mpr (hdeg_pos c)
      exact (Matrix.hasAccess_of_pos hp).trans hnn ih
  have hdiag : ∀ i : Fin N, 0 < uniformStructuredStochastic D i i := by
    intro i
    rw [happ i i]
    simp only [hSelf i, ↓reduceIte]
    exact inv_pos.mpr (hdeg_pos i)
  exact ⟨hmem, hstoch, hirr, hdiag⟩

private lemma isObservable_perron_scaled {N n : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin N) (Fin n) ℝ} {r : ℝ} {u : Fin N → ℝ}
    (hr : 0 < r) (hu : ∀ i : Fin N, 0 < u i)
    (hobs : Matrix.IsObservable (W ⊗ₖ A) (obsDiagGram C)) :
    let P₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ W i j * u j / (r * u i)
    Matrix.IsObservable (P₀ ⊗ₖ A) (obsDiagGram C) := by
  intro P₀
  rw [isObservable_obsDiagGram_iff] at hobs ⊢
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs ⊢
  intro x hx
  let S_vec (v : Fin N × Fin n → ℝ) : Fin N × Fin n → ℝ := fun p ↦ u p.1 * v p
  let Sinv_vec (v : Fin N × Fin n → ℝ) : Fin N × Fin n → ℝ := fun p ↦ (u p.1)⁻¹ * v p
  have hpow : ∀ (k : ℕ) (v : Fin N × Fin n → ℝ),
      ((P₀ ⊗ₖ A) ^ k) *ᵥ v = r⁻¹ ^ k • Sinv_vec (((W ⊗ₖ A) ^ k) *ᵥ S_vec v) := by
    intro k
    induction k with
    | zero =>
      intro v
      ext ⟨i, l⟩
      simp [S_vec, Sinv_vec, inv_mul_cancel_left₀ (hu i).ne']
    | succ k ih =>
      intro v
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih ((P₀ ⊗ₖ A) *ᵥ v)]
      have hstep : S_vec ((P₀ ⊗ₖ A) *ᵥ v) = r⁻¹ • ((W ⊗ₖ A) *ᵥ S_vec v) := by
        ext ⟨i, l⟩
        simp only [S_vec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply, P₀, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        have hui : u i ≠ 0 := (hu i).ne'
        field_simp [hui, hr.ne']
      have hlin_smul : ∀ (c : ℝ) (w : Fin N × Fin n → ℝ),
          ((W ⊗ₖ A) ^ k) *ᵥ (c • w) = c • (((W ⊗ₖ A) ^ k) *ᵥ w) :=
        fun c w ↦ Matrix.mulVec_smul ((W ⊗ₖ A) ^ k) c w
      rw [hstep, hlin_smul]
      ext ⟨i, l⟩
      simp only [Sinv_vec, Pi.smul_apply, smul_eq_mul, pow_succ, ← Matrix.mulVec_mulVec]
      ring
  have hSx_zero : S_vec x = 0 := by
    refine hobs (S_vec x) fun k ↦ ?_
    ext ⟨i, q⟩
    have hk := congrFun (hx k) (i, q)
    rw [← Matrix.mulVec_mulVec, hpow k x, Matrix.mulVec_smul] at hk
    have hblock : (obsDiagMatrix C *ᵥ Sinv_vec (((W ⊗ₖ A) ^ k) *ᵥ S_vec x)) (i, q) =
        (u i)⁻¹ * ((obsDiagMatrix C * (W ⊗ₖ A) ^ k) *ᵥ S_vec x) (i, q) := by
      rw [← Matrix.mulVec_mulVec, obsDiagMatrix_def, blockDiagMatrix_mulVec, blockDiagMatrix_mulVec]
      have hfun : (fun b : Fin n ↦ Sinv_vec (((W ⊗ₖ A) ^ k) *ᵥ S_vec x) (i, b)) =
          (u i)⁻¹ • (fun b : Fin n ↦ (((W ⊗ₖ A) ^ k) *ᵥ S_vec x) (i, b)) := rfl
      rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [Pi.smul_apply, smul_eq_mul, hblock, Pi.zero_apply] at hk
    have hcoeff_ne : r⁻¹ ^ k * (u i)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero k (inv_ne_zero hr.ne')) (inv_ne_zero (hu i).ne')
    have hprod : (r⁻¹ ^ k * (u i)⁻¹) * ((obsDiagMatrix C * (W ⊗ₖ A) ^ k) *ᵥ S_vec x) (i, q) =
        0 := by
      linear_combination hk
    simpa using (mul_eq_zero.mp hprod).resolve_left hcoeff_ne
  ext ⟨i, l⟩
  have hi := congrFun hSx_zero (i, l)
  simpa [S_vec, (hu i).ne'] using hi

/-- **Unconditional row-stochastic structural observability on strongly connected self-damped
digraphs (`\label{lem_irreducible}`, Section III.D item 2)**: if `D` is strongly connected and
self-damped, `A` is invertible, and `(A, C)` is observable, there exists an irreducible,
self-damped, row-stochastic consensus matrix `P₀ ∈ structuredMatrices D ℝ` such that
`(P₀ ⊗ₖ A, obsDiagGram C)` is observable. -/
theorem exists_structuredMatrices_rowStochastic_isObservable {N n : ℕ}
    (D : Digraph (Fin N)) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ)
    (hSC : ∀ u v : Fin N, Relation.ReflTransGen D.Adj u v)
    (hSelf : ∀ i : Fin N, D.Adj i i)
    (hAdet : IsUnit A.det) (hAC : Matrix.IsObservable A C) :
    ∃ P₀ ∈ structuredMatrices D ℝ,
      P₀ ∈ Matrix.rowStochastic ℝ (Fin N) ∧
      P₀.IsIrreducible ∧
      (∀ i : Fin N, 0 < P₀ i i) ∧
      Matrix.IsObservable (P₀ ⊗ₖ A) (obsDiagGram C) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hmem, hstoch, hirr, hdiag⟩ := uniformStructuredStochastic_props D hSC hSelf
    refine ⟨uniformStructuredStochastic D, hmem, hstoch, hirr, hdiag, ?_⟩
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x _
    ext ⟨i, _⟩
    exact Fin.elim0 i
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨W, hW_mem, hW_nn, hW_obs⟩ :=
    exists_structuredMatrices_isObservable D A C hSC hSelf hAdet hAC
  have hW_pos_iff : ∀ i j : Fin N, 0 < W i j ↔ D.Adj j i := by
    intro i j
    have hm := (mem_structuredMatrices_iff D).mp hW_mem i j
    exact ⟨fun hp ↦ hm.mp hp.ne', fun hadj ↦ lt_of_le_of_ne (hW_nn i j) (hm.mpr hadj).symm⟩
  have hW_irr : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hW_nn]
    intro i j
    have hwalk := hSC j i
    induction hwalk with
    | refl =>
      exact Matrix.hasAccess_of_pos ((hW_pos_iff j j).mpr (hSelf j))
    | @tail b c _ hbc ih =>
      exact (Matrix.hasAccess_of_pos ((hW_pos_iff c b).mpr hbc)).trans hW_nn ih
  obtain ⟨r, hr, u, hu, hWu⟩ := hW_irr.exists_mulVec_eq_smul
  let P₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ W i j * u j / (r * u i)
  have hP₀_pos_iff : ∀ i j : Fin N, 0 < P₀ i j ↔ D.Adj j i := by
    intro i j
    dsimp [P₀]
    have hden : 0 < r * u i := mul_pos hr (hu i)
    rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_right (hu j)]
    exact hW_pos_iff i j
  have hP₀_nn : ∀ i j : Fin N, 0 ≤ P₀ i j := by
    intro i j
    dsimp [P₀]
    exact div_nonneg (mul_nonneg (hW_nn i j) (hu j).le) (mul_pos hr (hu i)).le
  have hP₀_mem : P₀ ∈ structuredMatrices D ℝ := by
    rw [mem_structuredMatrices_iff]
    intro i j
    refine ⟨fun hne ↦ (hP₀_pos_iff i j).mp (lt_of_le_of_ne (hP₀_nn i j) hne.symm),
      fun hadj ↦ ((hP₀_pos_iff i j).mpr hadj).ne'⟩
  have hP₀_stoch : P₀ ∈ Matrix.rowStochastic ℝ (Fin N) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨hP₀_nn, fun i ↦ ?_⟩
    dsimp [P₀]
    rw [← Finset.sum_div]
    have hnum : (∑ j : Fin N, W i j * u j) = r * u i := by
      have hi := congrFun hWu i
      simpa [Matrix.mulVec, dotProduct] using hi
    rw [hnum, div_self (mul_pos hr (hu i)).ne']
  have hP₀_irr : P₀.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hP₀_nn]
    intro i j
    have hwalk := hSC j i
    induction hwalk with
    | refl =>
      exact Matrix.hasAccess_of_pos ((hP₀_pos_iff j j).mpr (hSelf j))
    | @tail b c _ hbc ih =>
      exact (Matrix.hasAccess_of_pos ((hP₀_pos_iff c b).mpr hbc)).trans hP₀_nn ih
  have hP₀_diag : ∀ i : Fin N, 0 < P₀ i i := fun i ↦ (hP₀_pos_iff i i).mpr (hSelf i)
  have hP₀_obs : Matrix.IsObservable (P₀ ⊗ₖ A) (obsDiagGram C) :=
    isObservable_perron_scaled hr hu hW_obs
  exact ⟨P₀, hP₀_mem, hP₀_stoch, hP₀_irr, hP₀_diag, hP₀_obs⟩

/-- **Unconditional Zariski-dense distributed observability across structured consensus weights
(`\label{lem_irreducible}`, Section III.D item 2)**: for any strongly connected self-damped digraph
`D`, invertible plant matrix `A`, and observable `(A, C)`, there exists a nonzero multivariate
polynomial `p` in the arc-supported weight variables `{e : Fin N × Fin N // D.Adj e.2 e.1}` whose
nonvanishing locus guarantees `Matrix.IsObservable (W ⊗ₖ A) (obsDiagGram C)` for every
`W ∈ structuredMatrices D ℝ`. -/
theorem exists_zariski_dense_observable_weights {N n : ℕ} (D : Digraph (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (hSC : ∀ u v : Fin N, Relation.ReflTransGen D.Adj u v)
    (hSelf : ∀ i : Fin N, D.Adj i i)
    (hAdet : IsUnit A.det) (hAC : Matrix.IsObservable A C) :
    ∃ p : MvPolynomial {e : Fin N × Fin N // D.Adj e.2 e.1} ℝ, p ≠ 0 ∧
      ∀ W ∈ structuredMatrices D ℝ,
        MvPolynomial.eval (fun e ↦ W e.1.1 e.1.2) p ≠ 0 →
          Matrix.IsObservable (W ⊗ₖ A) (obsDiagGram C) := by
  classical
  obtain ⟨P₀, hP₀_mem, _, hobs₀⟩ :=
    exists_structuredMatrices_isObservable D A C hSC hSelf hAdet hAC
  let V : Matrix (Fin N) (Fin N) (MvPolynomial {e : Fin N × Fin N // D.Adj e.2 e.1} ℝ) :=
    Matrix.of fun i j ↦ if h : D.Adj j i then MvPolynomial.X ⟨(i, j), h⟩ else 0
  have hmap : ∀ W ∈ structuredMatrices D ℝ,
      V.map (MvPolynomial.eval fun e ↦ W e.1.1 e.1.2) = W := fun W hW ↦ by
    ext i j
    simp only [V, Matrix.map_apply, Matrix.of_apply]
    by_cases h : D.Adj j i
    · simp [h]
    · simp only [h, ↓reduceDIte, map_zero]
      symm
      by_contra hne
      exact h (((mem_structuredMatrices_iff D).mp hW i j).mp hne)
  refine ⟨obsGramDetPolyOf V A C, ?_, fun W hW hval ↦ ?_⟩
  · intro hp0
    have hev := (eval_obsGramDetPolyOf_ne_zero_iff_isObservable V A C
      (fun e ↦ P₀ e.1.1 e.1.2)).mpr (by rwa [hmap P₀ hP₀_mem])
    rw [hp0, map_zero] at hev
    exact hev rfl
  · have hobs := (eval_obsGramDetPolyOf_ne_zero_iff_isObservable V A C
      (fun e ↦ W e.1.1 e.1.2)).mp hval
    rwa [hmap W hW] at hobs

private lemma reflTransGen_influenceDigraph_of_isIrreducible {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP_irr : P.IsIrreducible) :
    ∀ u v : Fin N, Relation.ReflTransGen (influenceDigraph P).Adj u v := by
  have hpow_walk : ∀ (m : ℕ) (i j : Fin N), 0 < (P ^ m) i j →
      Relation.ReflTransGen (influenceDigraph P).Adj j i := by
    intro m
    induction m with
    | zero =>
      intro i j hpos
      by_cases hij : i = j
      · subst hij
        exact Relation.ReflTransGen.refl
      · simp [hij] at hpos
    | succ k ih =>
      intro i j hpos
      rw [pow_succ, Matrix.mul_apply] at hpos
      have hex : ∃ l : Fin N, 0 < (P ^ k) i l * P l j := by
        by_contra hno
        push Not at hno
        have hle : (∑ l : Fin N, (P ^ k) i l * P l j) ≤ 0 :=
          Finset.sum_nonpos fun l _ ↦ hno l
        linarith
      obtain ⟨l, hl⟩ := hex
      have hnn1 : 0 ≤ (P ^ k) i l := Matrix.pow_apply_nonneg hP_irr.nonneg k i l
      have hnn2 : 0 ≤ P l j := hP_irr.nonneg l j
      have hp1 : 0 < (P ^ k) i l := by
        refine lt_of_le_of_ne hnn1 fun h0 ↦ ?_
        rw [← h0, zero_mul] at hl
        exact lt_irrefl 0 hl
      have hp2 : 0 < P l j := by
        refine lt_of_le_of_ne hnn2 fun h0 ↦ ?_
        rw [← h0, mul_zero] at hl
        exact lt_irrefl 0 hl
      have hadj : (influenceDigraph P).Adj j l := (influenceDigraph_adj P j l).mpr hp2.ne'
      exact (Relation.ReflTransGen.single hadj).trans (ih i l hp1)
  intro u v
  obtain ⟨m, _, hm⟩ := hP_irr.hasAccess v u
  exact hpow_walk m v u hm

/-- **Lemma 1: structural observability of `(P ⊗ A, \overline{D}_C)`
for irreducible self-damped consensus matrices**: let `A` be full-rank (`IsUnit A.det`), `(A, C)`
observable, and `P` an irreducible row-stochastic consensus matrix with strictly positive diagonal
entries (`∀ i, 0 < P i i`). Then within the exact zero/nonzero pattern class `samePattern P` there
exists an irreducible self-damped row-stochastic matrix `P₀` making `(P₀ ⊗ₖ A, obsDiagGram C)`
observable, and along the pattern-preserving row-stochastic segment `(1 - t) • P₀ + t • P` all but
finitely many `t ∈ ℝ` yield an observable pair. -/
theorem isStructurallyObservable_kronecker_of_isIrreducible {N n : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin N) (Fin n) ℝ}
    (hAdet : IsUnit A.det) (hAC : Matrix.IsObservable A C)
    (hP_stoch : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (hP_irr : P.IsIrreducible) (hP_diag : ∀ i : Fin N, 0 < P i i) :
    ∃ P₀ ∈ samePattern P,
      P₀ ∈ Matrix.rowStochastic ℝ (Fin N) ∧
      P₀.IsIrreducible ∧
      (∀ i : Fin N, 0 < P₀ i i) ∧
      Matrix.IsObservable (P₀ ⊗ₖ A) (obsDiagGram C) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • P₀ + t • P ∈ Matrix.rowStochastic ℝ (Fin N)) ∧
      {t : ℝ | ¬ Matrix.IsObservable (((1 - t) • P₀ + t • P) ⊗ₖ A) (obsDiagGram C)}.Finite := by
  have hSC : ∀ u v : Fin N, Relation.ReflTransGen (influenceDigraph P).Adj u v :=
    reflTransGen_influenceDigraph_of_isIrreducible hP_irr
  have hSelf : ∀ i : Fin N, (influenceDigraph P).Adj i i :=
    fun i ↦ (influenceDigraph_adj P i i).mpr (hP_diag i).ne'
  obtain ⟨P₀, hP₀_mem, hP₀_stoch, hP₀_irr, hP₀_diag, hP₀_obs⟩ :=
    exists_structuredMatrices_rowStochastic_isObservable (influenceDigraph P) A C
      hSC hSelf hAdet hAC
  have hsame : P₀ ∈ samePattern P := by
    rwa [samePattern_eq_structuredMatrices_influenceDigraph]
  obtain ⟨hP_nn, hP_sum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hP_stoch
  obtain ⟨hP₀_nn, hP₀_sum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hP₀_stoch
  have hseg_stoch :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • P₀ + t • P ∈ Matrix.rowStochastic ℝ (Fin N) := by
    intro t ⟨ht0, ht1⟩
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ add_nonneg (mul_nonneg h1mt (hP₀_nn i j)) (mul_nonneg ht0 (hP_nn i j)),
      fun i ↦ ?_⟩
    change (∑ j : Fin N, ((1 - t) * P₀ i j + t * P i j)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP₀_sum i, hP_sum i]
    ring
  exact ⟨P₀, hsame, hP₀_stoch, hP₀_irr, hP₀_diag, hP₀_obs, hseg_stoch,
    finite_not_isObservable_affine_line A C hP₀_obs P⟩

/-- **Arbitrarily small pattern-preserving row-stochastic perturbations achieve observability**:
under the hypotheses of Lemma 1, for every `ε > 0` there exists an
irreducible self-damped row-stochastic consensus matrix `P' ∈ samePattern P` with entrywise
perturbation `|P' i j - P i j| < ε` such that `Matrix.IsObservable (P' ⊗ₖ A) (obsDiagGram C)`. -/
theorem exists_close_samePattern_rowStochastic_isObservable_of_isIrreducible {N n : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin N) (Fin n) ℝ}
    (hAdet : IsUnit A.det) (hAC : Matrix.IsObservable A C)
    (hP_stoch : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (hP_irr : P.IsIrreducible) (hP_diag : ∀ i : Fin N, 0 < P i i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P' ∈ samePattern P,
      P' ∈ Matrix.rowStochastic ℝ (Fin N) ∧
      P'.IsIrreducible ∧
      (∀ i : Fin N, 0 < P' i i) ∧
      (∀ i j : Fin N, |P' i j - P i j| < ε) ∧
      Matrix.IsObservable (P' ⊗ₖ A) (obsDiagGram C) := by
  obtain ⟨P₀, hP₀_pat, hP₀_stoch, _, _, _, hseg_stoch, hfin⟩ :=
    isStructurallyObservable_kronecker_of_isIrreducible hAdet hAC hP_stoch hP_irr hP_diag
  obtain ⟨hP_nn, hP_sum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hP_stoch
  obtain ⟨hP₀_nn, hP₀_sum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hP₀_stoch
  let δ : ℝ := min (1 / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by norm_num))
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hIoo_inf : (Set.Ioo (1 - δ) 1).Infinite := Set.Ioo_infinite (sub_lt_self 1 hδ_pos)
  obtain ⟨t, ht_Ioo, ht_nmem⟩ := (hIoo_inf.sdiff hfin).nonempty
  obtain ⟨ht_lo, ht_hi⟩ := ht_Ioo
  have ht_pos : 0 < t := by linarith only [ht_lo, hδ_lt_one]
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_hi
  let P' : Matrix (Fin N) (Fin N) ℝ := (1 - t) • P₀ + t • P
  have hP'_obs : Matrix.IsObservable (P' ⊗ₖ A) (obsDiagGram C) := by
    by_contra hnot
    exact ht_nmem hnot
  have hP'_nn : ∀ i j : Fin N, 0 ≤ P' i j := fun i j ↦
    add_nonneg (mul_nonneg h1mt_pos.le (hP₀_nn i j)) (mul_nonneg ht_pos.le (hP_nn i j))
  have hP'_pos_iff : ∀ i j : Fin N, 0 < P' i j ↔ P i j ≠ 0 := by
    intro i j
    have hpat := mem_samePattern_iff.mp hP₀_pat i j
    constructor
    · intro hpos hP0
      have hP₀0 : P₀ i j = 0 := by
        by_contra hne
        exact (hpat.mp hne) hP0
      dsimp [P'] at hpos
      simp [hP0, hP₀0] at hpos
    · intro hPne
      have hPpos : 0 < P i j := lt_of_le_of_ne (hP_nn i j) hPne.symm
      have hP₀ne : P₀ i j ≠ 0 := hpat.mpr hPne
      have hP₀pos : 0 < P₀ i j := lt_of_le_of_ne (hP₀_nn i j) hP₀ne.symm
      dsimp [P']
      exact add_pos (mul_pos h1mt_pos hP₀pos) (mul_pos ht_pos hPpos)
  have hP'_pat : P' ∈ samePattern P := by
    rw [mem_samePattern_iff]
    intro i j
    exact ⟨fun hne ↦ (hP'_pos_iff i j).mp (lt_of_le_of_ne (hP'_nn i j) hne.symm),
      fun hne ↦ ((hP'_pos_iff i j).mpr hne).ne'⟩
  have hP'_stoch : P' ∈ Matrix.rowStochastic ℝ (Fin N) :=
    hseg_stoch t ⟨ht_pos.le, ht_hi.le⟩
  have hP'_irr : P'.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hP'_nn]
    intro i j
    have hSC := reflTransGen_influenceDigraph_of_isIrreducible hP_irr j i
    induction hSC with
    | refl =>
      exact Matrix.hasAccess_of_pos ((hP'_pos_iff j j).mpr (hP_diag j).ne')
    | @tail b c _ hbc ih =>
      have hcb_ne : P c b ≠ 0 := (influenceDigraph_adj P b c).mp hbc
      exact (Matrix.hasAccess_of_pos ((hP'_pos_iff c b).mpr hcb_ne)).trans hP'_nn ih
  have hP'_diag : ∀ i : Fin N, 0 < P' i i := fun i ↦ (hP'_pos_iff i i).mpr (hP_diag i).ne'
  have hP'_close : ∀ i j : Fin N, |P' i j - P i j| < ε := by
    intro i j
    have hP_le1 : P i j ≤ 1 := by
      rw [← hP_sum i]
      exact Finset.single_le_sum (fun k _ ↦ hP_nn i k) (Finset.mem_univ j)
    have hP₀_le1 : P₀ i j ≤ 1 := by
      rw [← hP₀_sum i]
      exact Finset.single_le_sum (fun k _ ↦ hP₀_nn i k) (Finset.mem_univ j)
    have hdiff : P' i j - P i j = (1 - t) * (P₀ i j - P i j) := by
      dsimp [P']
      ring
    have hP₀_nn_ij : 0 ≤ P₀ i j := hP₀_nn i j
    have hP_nn_ij : 0 ≤ P i j := hP_nn i j
    have habs_le : |P₀ i j - P i j| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hP₀_nn_ij, hP_le1], by linarith only [hP_nn_ij, hP₀_le1]⟩
    have h1mt_lt : 1 - t < ε / 3 := lt_of_lt_of_le (sub_lt_comm.mp ht_lo) (min_le_right _ _)
    rw [hdiff, abs_mul, abs_of_pos h1mt_pos]
    calc (1 - t) * |P₀ i j - P i j| ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left habs_le h1mt_pos.le
      _ = 1 - t := mul_one _
      _ < ε / 3 := h1mt_lt
      _ < ε := div_lt_self hε (by norm_num)
  exact ⟨P', hP'_pat, hP'_stoch, hP'_irr, hP'_diag, hP'_close, hP'_obs⟩

/-- **Distributed observability benchmark witness**: on `N = 2` sensors and `n = 2` states with
unstable diagonal plant `A = diag(2, 3)`, single-coordinate sensors `C = I_2`, and symmetric
row-stochastic consensus matrix `P = [[2/3, 1/3], [1/3, 2/3]]`, neither sensor is locally
observable (`¬ Matrix.IsObservable A (sensorRow C i)`), yet `(A, C)` and
`(P ⊗ₖ A, obsDiagGram C)` are observable and admit a stabilizing closed-loop gain `L_gram`. -/
theorem exists_distributed_observable_not_locally_observable_witness :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ Matrix.IsObservable A C ∧
      (∀ i : Fin 2, ¬ Matrix.IsObservable A (sensorRow C i)) ∧
      Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) ∧
      ∃ L_gram : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
        (delayFreeClosedLoopMatrix P A C L_gram).IsSchurStable := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 / 3 else 1 / 3
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · fin_cases j
        · norm_num [P]
        · norm_num [P]
      · fin_cases j
        · norm_num [P]
        · norm_num [P]
    · fin_cases i
      · norm_num [P, Fin.sum_univ_two]
      · norm_num [P, Fin.sum_univ_two]
  have hAC : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    simpa [C] using hx 0
  have hnot_loc : ∀ i : Fin 2, ¬ Matrix.IsObservable A (sensorRow C i) := by
    have hpow_single : ∀ (j₀ : Fin 2) (k : ℕ),
        (A ^ k) *ᵥ Pi.single j₀ (1 : ℝ) = ((![2, 3] : Fin 2 → ℝ) j₀ ^ k) • Pi.single j₀ 1 := by
      intro j₀ k
      induction k with
      | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
        have hstep : A *ᵥ Pi.single j₀ (1 : ℝ) = ((![2, 3] : Fin 2 → ℝ) j₀) • Pi.single j₀ 1 := by
          ext l
          by_cases hlj : l = j₀
          · subst hlj
            simp [A, Matrix.mulVec_diagonal]
          · simp [A, Matrix.mulVec_diagonal, hlj]
        rw [hstep, smul_smul, ← pow_succ]
    intro i
    fin_cases i
    · intro hobs
      rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
      have hv0 : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) = 0 := by
        refine hobs (Pi.single 1 1) fun k ↦ ?_
        rw [← Matrix.mulVec_mulVec, hpow_single 1 k, Matrix.mulVec_smul]
        ext r
        fin_cases r
        rw [Matrix.mulVec_single_one]
        simp [Matrix.col_apply, sensorRow_apply, C]
      have h1 := congrFun hv0 1
      simp at h1
    · intro hobs
      rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
      have hv0 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) = 0 := by
        refine hobs (Pi.single 0 1) fun k ↦ ?_
        rw [← Matrix.mulVec_mulVec, hpow_single 0 k, Matrix.mulVec_smul]
        ext r
        fin_cases r
        rw [Matrix.mulVec_single_one]
        simp [Matrix.col_apply, sensorRow_apply, C]
      have h1 := congrFun hv0 0
      simp at h1
  have hobs : Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) := by
    rw [isObservable_obsDiagGram_iff, Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    simp only [pow_zero, Matrix.mul_one] at h0
    simp only [pow_one, ← Matrix.mulVec_mulVec] at h1
    have hx00 : x (0, 0) = 0 := by
      have h := congrFun h0 (0, 0)
      rw [obsDiagMatrix_def, blockDiagMatrix_mulVec] at h
      simpa [sensorRow_apply, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hx11 : x (1, 1) = 0 := by
      have h := congrFun h0 (1, 0)
      rw [obsDiagMatrix_def, blockDiagMatrix_mulVec] at h
      simpa [sensorRow_apply, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hx10 : x (1, 0) = 0 := by
      have h := congrFun h1 (0, 0)
      rw [obsDiagMatrix_def, blockDiagMatrix_mulVec] at h
      simp only [sensorRow_apply, C, Matrix.one_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, P, A,
        Matrix.of_apply, Matrix.diagonal_apply, hx00] at h
      norm_num at h
      exact h
    have hx01 : x (0, 1) = 0 := by
      have h := congrFun h1 (1, 0)
      rw [obsDiagMatrix_def, blockDiagMatrix_mulVec] at h
      simp only [sensorRow_apply, C, Matrix.one_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, P, A,
        Matrix.of_apply, Matrix.diagonal_apply, hx11] at h
      norm_num at h
      exact h
    ext ⟨i, j⟩
    fin_cases i
    · fin_cases j
      · exact hx00
      · exact hx01
    · fin_cases j
      · exact hx10
      · exact hx11
  obtain ⟨L_gram, hL_gram⟩ := exists_gramGain_isSchurStable_of_isObservable hobs
  exact ⟨P, A, C, hP, hAC, hnot_loc, hobs, L_gram, hL_gram⟩

end UnconditionalStructuralObservability

end Papers.arxiv_2104_00394
