/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park,
   "Existence and emergent dynamics of quadratically separable states to the Lohe tensor model",
   arXiv:2103.17029, https://arxiv.org/abs/2103.17029, DOI: https://doi.org/10.1137/21m1409664.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2103_17029.DoubleMatrix
public import Papers.arxiv_2103_17029.DoubleSphere
public import Papers.arxiv_2103_17029.DoubleSphereDynamics
public import Papers.arxiv_2103_17029.DoubleUnitary
public import Papers.arxiv_2103_17029.LoheTensor
public import Papers.arxiv_2103_17029.MultiMatrix
public import Papers.arxiv_2103_17029.MultiSphere
public import Papers.arxiv_2103_17029.MultiUnitary
public import Papers.arxiv_2103_17029.UnitaryRelativeEstimates
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Genuine-Carrier Counterexamples: Sphere, Matrix & Unitary Reductions (`arXiv:2103.17029v1`)

Public counterexample theorems under standard Lean axioms for the repaired statement discrepancies
in Sections 2, 3, 5, and Remark 4.3 (documented in `README.md` under `## Formalization Notes`;
differential-inequality counterexamples for Section 4 and Appendices A–C are in
`ErrataEstimates.lean`, and formal disproofs for Section 4 are in `UnitaryEmergence.lean`):
1. `prop2_2_counterexample_hetero_freq` & `prop2_2_counterexample_zero_kappa` (`Proposition 2.2`,
   `main.tex:254–264`).
2. `eq_B4_counterexample_nonzero_freq` (`Eq. (2.4)`, `main.tex:269–274`).
3. `eq_B15_counterexample_mode_mask` & `prop2_3_counterexample_zero_kappa` (`Eq. (2.8)` &
   `Proposition 2.3`, `main.tex:314–346`).
4. `prop3_1_prop5_1_counterexample_unnormalized` (`Proposition 3.1(1)`, `main.tex:508` &
   `Proposition 5.1(1)`, `main.tex:1220`) and `prop5_2_counterexample_unitary_qss`
   (`Proposition 5.2(1)`, `main.tex:1261`).
5. `lemma3_2_counterexample_rank4_skew` & `eq_C17_counterexample_kappa1` (`Lemma 3.2`,
   `main.tex:589–598` & `Eq. (3.15)`, `main.tex:656`).
6. `cor3_1_counterexample_kappa_two` (`Corollary 3.1`, `main.tex:666–671`).
7. `remark4_3_counterexample_pl_order` (`Remark 4.3`, `main.tex:1106–1114`).

## Main declarations

- **Sphere models (§2)**: `prop2_2_counterexample_hetero_freq`,
  `prop2_2_counterexample_zero_kappa`, `eq_B4_counterexample_nonzero_freq`,
  `eq_B15_counterexample_mode_mask`, `prop2_3_counterexample_zero_kappa`.
- **Matrix & unitary reductions (§3, §5, Remark 4.3)**:
  `prop3_1_prop5_1_counterexample_unnormalized`, `prop5_2_counterexample_unitary_qss`,
  `lemma3_2_counterexample_rank4_skew`, `eq_C17_counterexample_kappa1`,
  `cor3_1_counterexample_kappa_two`, `remark4_3_counterexample_pl_order`.

## Source correspondence

- `Proposition 2.2`, `Eq. (2.4)`, `Eq. (2.8)`, `Proposition 2.3`
  (`main.tex` ll. 254–346):
  `prop2_2_counterexample_hetero_freq`, `prop2_2_counterexample_zero_kappa`,
  `eq_B4_counterexample_nonzero_freq`, `eq_B15_counterexample_mode_mask`,
  `prop2_3_counterexample_zero_kappa`.
- `Proposition 3.1`, `Lemma 3.2`, `Eq. (3.15)`, `Corollary 3.1`, `Remark 4.3`,
  `Proposition 5.1`, `Proposition 5.2` (`main.tex` ll. 505–671, 1103–1276):
  `prop3_1_prop5_1_counterexample_unnormalized`, `prop5_2_counterexample_unitary_qss`,
  `lemma3_2_counterexample_rank4_skew`, `eq_C17_counterexample_kappa1`,
  `cor3_1_counterexample_kappa_two`, `remark4_3_counterexample_pl_order`.

## Formalization notes

Documents repairable statement discrepancies in Sections 2, 3, 5, and Remark 4.3 accompanied by
repaired theorems across the sibling modules; see `Papers/arxiv_2103_17029/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_17029

open Filter Topology
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 :=
  (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j

private lemma continuousOn_sum_fin2 {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set ℝ} {f : Fin 2 → ℝ → E}
    (hf : ∀ k, ContinuousOn (f k) s) :
    ContinuousOn (fun x ↦ ∑ k : Fin 2, f k x) s := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

/-! ### 1. Sphere Model Counterexamples -/

private noncomputable def e2Vec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma norm_e2Vec_10 : ‖e2Vec 1 0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [e2Vec, Fin.sum_univ_two]

private lemma norm_e2Vec_35_45 : ‖e2Vec (3 / 5) (4 / 5)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [e2Vec, Fin.sum_univ_two]; norm_num

private lemma dist_e2Vec_pos : 0 < ‖e2Vec 1 0 - e2Vec (3 / 5) (4 / 5)‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp [e2Vec] at h1; norm_num at h1

/-- Without uniform natural frequencies, even for `κ = 2 > 0` on `S¹ × S¹` (`N = 2`),
heterogeneous skew-symmetric frequencies `Ω_0 = -(4/5) J`, `Ω_1 = (4/5) J` admit a stationary
unit-sphere solution with strictly positive initial pairwise inner products whose pairwise agent
distance stays strictly positive for all `t ≥ 0`. -/
theorem prop2_2_counterexample_hetero_freq :
    ∃ (Ω Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ)
      (u v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ i, (Ω i)ᵀ = -Ω i) ∧ (∀ i, (Λ i)ᵀ = -Λ i) ∧ 0 < κ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1) ∧
      (∀ i j, 0 < ⟪u i 0, u j 0⟫_ℝ ∧ 0 < ⟪v i 0, v j 0⟫_ℝ) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
        HasDerivWithinAt (u i) (sdsRhsU Ω κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t ∧
        HasDerivWithinAt (v i) (sdsRhsV Λ κ (fun j ↦ u j t) (fun j ↦ v j t) i) (Set.Ici 0) t) ∧
      ¬ Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
          fun p : Fin 2 × Fin 2 ↦ ‖u p.1 t - u p.2 t‖) atTop (nhds 0) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b : Fin 2 ↦ if a = b then 0 else if a = 0 then -1 else 1
  let Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![-(4 / 5 : ℝ) • J, (4 / 5 : ℝ) • J]
  let Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let u₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e2Vec 1 0, e2Vec (3 / 5) (4 / 5)]
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e2Vec 1 0, e2Vec 1 0]
  let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ u₀ i
  let v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ v₀ i
  have hΩ : ∀ i, (Ω i)ᵀ = -Ω i := fun i ↦ by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Ω, J]
  have hΛ : ∀ i, (Λ i)ᵀ = -Λ i := fun _ ↦ by ext; simp [Λ]
  have hnorm : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1 := fun _ _ i ↦ by
    fin_cases i <;> simp [u, v, u₀, v₀, norm_e2Vec_10, norm_e2Vec_35_45]
  have hpos : ∀ i j, 0 < ⟪u i 0, u j 0⟫_ℝ ∧ 0 < ⟪v i 0, v j 0⟫_ℝ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [u, v, u₀, v₀, e2Vec, PiLp.inner_apply, Fin.sum_univ_two]
  have hrhsU : ∀ i, sdsRhsU Ω 2 u₀ v₀ i = 0 := fun i ↦ by
    rcases fin2_cases i with rfl | rfl <;>
      ext k <;> rcases fin2_cases k with rfl | rfl <;>
      simp [sdsRhsU_apply, Ω, J, u₀, v₀, e2Vec, PiLp.inner_apply, Matrix.toLpLin_apply,
        Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two] <;>
      norm_num
  have hrhsV : ∀ i, sdsRhsV Λ 2 u₀ v₀ i = 0 := fun i ↦ by
    rcases fin2_cases i with rfl | rfl <;>
      ext k <;> rcases fin2_cases k with rfl | rfl <;>
      simp [sdsRhsV_apply, Λ, u₀, v₀, e2Vec, PiLp.inner_apply]
  refine ⟨Ω, Λ, 2, u, v, hΩ, hΛ, by norm_num, hnorm, hpos, fun t _ i ↦ ?_, ?_⟩
  · change HasDerivWithinAt (fun _ ↦ u₀ i) (sdsRhsU Ω 2 u₀ v₀ i) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun _ ↦ v₀ i) (sdsRhsV Λ 2 u₀ v₀ i) (Set.Ici 0) t
    rw [hrhsU i, hrhsV i]
    exact ⟨hasDerivWithinAt_const t (Set.Ici 0) (u₀ i),
      hasDerivWithinAt_const t (Set.Ici 0) (v₀ i)⟩
  · intro htend
    have hle : ∀ t, ‖e2Vec 1 0 - e2Vec (3 / 5) (4 / 5)‖ ≤
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ ‖u p.1 t - u p.2 t‖ :=
      fun t ↦ Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖u p.1 t - u p.2 t‖) (Finset.mem_univ (0, 1))
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)
    linarith [dist_e2Vec_pos]

/-- At zero coupling `κ = 0` under uniform zero frequencies `Ω = Λ = 0`, non-aligned unit vectors in
the positive cone stay stationary and do not synchronize. -/
theorem prop2_2_counterexample_zero_kappa :
    ∃ (u v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, ‖u i t‖ = 1 ∧ ‖v i t‖ = 1) ∧
      (∀ i j, 0 < ⟪u i 0, u j 0⟫_ℝ ∧ 0 < ⟪v i 0, v j 0⟫_ℝ) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ i,
        HasDerivWithinAt (u i) (sdsRhsU (fun _ ↦ 0) 0 (fun j ↦ u j t) (fun j ↦ v j t) i)
          (Set.Ici 0) t ∧
        HasDerivWithinAt (v i) (sdsRhsV (fun _ ↦ 0) 0 (fun j ↦ u j t) (fun j ↦ v j t) i)
          (Set.Ici 0) t) ∧
      ¬ Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
          fun p : Fin 2 × Fin 2 ↦ ‖u p.1 t - u p.2 t‖) atTop (nhds 0) := by
  let u₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e2Vec 1 0, e2Vec (3 / 5) (4 / 5)]
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e2Vec 1 0, e2Vec 1 0]
  let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ u₀ i
  let v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ v₀ i
  refine ⟨u, v, fun _ _ i ↦ by fin_cases i <;> simp [u, v, u₀, v₀, norm_e2Vec_10, norm_e2Vec_35_45],
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [u, v, u₀, v₀, e2Vec, PiLp.inner_apply, Fin.sum_univ_two],
    fun t _ i ↦ ⟨?_, ?_⟩, ?_⟩
  · have h0 : sdsRhsU (fun _ ↦ 0) 0 u₀ v₀ i = 0 := by simp [sdsRhsU_apply]
    simpa [u, v, h0] using hasDerivWithinAt_const t (Set.Ici 0) (u₀ i)
  · have h0 : sdsRhsV (fun _ ↦ 0) 0 u₀ v₀ i = 0 := by simp [sdsRhsV_apply]
    simpa [u, v, h0] using hasDerivWithinAt_const t (Set.Ici 0) (v₀ i)
  · intro htend
    have hle : ∀ t, ‖e2Vec 1 0 - e2Vec (3 / 5) (4 / 5)‖ ≤
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ ‖u p.1 t - u p.2 t‖ :=
      fun t ↦ Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ ‖u p.1 t - u p.2 t‖) (Finset.mem_univ (0, 1))
    linarith [dist_e2Vec_pos,
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)]

/-- For non-zero skew-symmetric free-flow matrix `Ω_0 = J` on `S¹ × S¹`, `sdsRhsU Ω 1 u v 0`
differs from the pure tangent-projected gradient `-(N * κ / 2) • sphereProj (∇_{u_0} E) (u_0)`. -/
theorem eq_B4_counterexample_nonzero_freq :
    ∃ (Ω : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, (Ω i)ᵀ = -Ω i) ∧ (∀ i, ‖u i‖ = 1 ∧ ‖v i‖ = 1) ∧
      sdsRhsU Ω 1 u v 0 ≠ -((1 : ℝ) * 1 / 2) •
        sphereProj (gradient (fun x ↦ sdsPotential (Function.update u 0 x) v) (u 0)) (u 0) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b : Fin 2 ↦ if a = b then 0 else if a = 0 then -1 else 1
  let Ω : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ J
  let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e2Vec 1 0
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e2Vec 1 0
  refine ⟨Ω, u, v, fun _ ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp [Ω, J],
    fun _ ↦ ⟨norm_e2Vec_10, norm_e2Vec_10⟩, ?_⟩
  rw [sds_gradFlow_rhsU Ω 1 u v 0]
  intro heq
  have hlin : Matrix.toEuclideanLin (Ω 0) (u 0) = 0 := by
    have h1 := congrArg (· + ((1 : ℝ) * 1 / 2) •
      sphereProj (gradient (fun x ↦ sdsPotential (Function.update u 0 x) v) (u 0)) (u 0)) heq
    simpa [sub_eq_add_neg, add_assoc] using h1
  have hc1 := congrFun (congrArg WithLp.ofLp hlin) 1
  simp [Ω, J, u, e2Vec, Matrix.toLpLin_apply, Matrix.vecHead] at hc1

/-- On `(S¹)³` (`m = 3`, `N = 2`, `κ = 1`), replacing `smsModeMask k` (`l != k`) with the singleton
mask `fun l ↦ l == k` produces a non-zero velocity component at index `![1, 1, 0]` where
`smsTensorRhs` and every differentiable rank-1 factorized curve through `u₀` have zero velocity. -/
theorem eq_B15_counterexample_mode_mask :
    ∃ (u₀ : Fin 2 → (k : Fin 3) → EuclideanSpace ℝ (Fin 2)),
      (∀ p k, ‖u₀ p k‖ = 1) ∧
      (∀ p q k, 0 < ⟪u₀ p k, u₀ q k⟫_ℝ) ∧
      let T₀ : Fin 2 → EuclideanSpace ℝ ((k : Fin 3) → Fin 2) := fun p ↦ smsTensorProd (u₀ p)
      let litRhs : EuclideanSpace ℝ ((k : Fin 3) → Fin 2) :=
        ((1 : ℝ) / (2 : ℝ)) • ∑ k : Fin 3, ∑ l : Fin 2, ltModeTerm (fun r ↦ r == k) T₀ 0 l
      litRhs ≠ smsTensorRhs 1 T₀ 0 ∧
        ∀ u : Fin 2 → ℝ → (k : Fin 3) → EuclideanSpace ℝ (Fin 2),
          u 0 0 = u₀ 0 → (∀ k, DifferentiableWithinAt ℝ (fun t ↦ u 0 t k) (Set.Ici 0) 0) →
          ¬ HasDerivWithinAt (fun t ↦ smsTensorProd (u 0 t)) litRhs (Set.Ici 0) 0 := by
  let u₀ : Fin 2 → (k : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun p k ↦
    if p = 0 then e2Vec 1 0
    else if k = 2 then e2Vec 1 0 else e2Vec (3 / 5) (4 / 5)
  have hnorm : ∀ p k, ‖u₀ p k‖ = 1 := fun p k ↦ by
    fin_cases p <;> fin_cases k <;> simp [u₀, norm_e2Vec_10, norm_e2Vec_35_45]
  have hpos : ∀ p q k, 0 < ⟪u₀ p k, u₀ q k⟫_ℝ := fun p q k ↦ by
    fin_cases p <;> fin_cases q <;> fin_cases k <;>
      simp [u₀, e2Vec, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨u₀, hnorm, hpos, ?_⟩
  intro T₀ litRhs
  let α₀ : Fin 3 → Fin 2 := ![1, 1, 0]
  have hlit_val : litRhs α₀ = 8 / 25 := by
    have hT0_eq : ∀ β : Fin 3 → Fin 2,
        T₀ 0 β = if β 0 = 0 ∧ β 1 = 0 ∧ β 2 = 0 then 1 else 0 := fun β ↦ by
      have h0 : β 0 = 0 ∨ β 0 = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (β 0)
      have h1 : β 1 = 0 ∨ β 1 = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (β 1)
      have h2 : β 2 = 0 ∨ β 2 = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (β 2)
      rcases h0 with hb0 | hb0 <;> rcases h1 with hb1 | hb1 <;> rcases h2 with hb2 | hb2 <;>
        simp [T₀, smsTensorProd_apply, Fin.prod_univ_three, u₀, e2Vec, hb0, hb1, hb2]
    have hterm0 : ∑ l : Fin 2, ltModeTerm (fun r : Fin 3 ↦ r == 0) T₀ 0 l α₀ = 0 := by
      rw [Fin.sum_univ_two, ltModeTerm_apply, ltModeTerm_apply]
      have hz : ∀ β : Fin 3 → Fin 2,
          T₀ 0 (fun r : Fin 3 ↦ if r = 0 then α₀ r else β r) = 0 := fun β ↦ by
        rw [hT0_eq]; simp [α₀]
      simp [hz]
    have hterm1 : ∑ l : Fin 2, ltModeTerm (fun r : Fin 3 ↦ r == 1) T₀ 0 l α₀ = 0 := by
      rw [Fin.sum_univ_two, ltModeTerm_apply, ltModeTerm_apply]
      have hz : ∀ β : Fin 3 → Fin 2,
          T₀ 0 (fun r : Fin 3 ↦ if r = 1 then α₀ r else β r) = 0 := fun β ↦ by
        rw [hT0_eq]; simp [α₀]
      simp [hz]
    have hterm2_0 : ltModeTerm (fun r : Fin 3 ↦ r == 2) T₀ 0 0 α₀ = 0 := by
      rw [ltModeTerm_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
    have hterm2_1 : ltModeTerm (fun r : Fin 3 ↦ r == 2) T₀ 0 1 α₀ = 16 / 25 := by
      rw [ltModeTerm_apply]
      have hsingle : ∀ β : Fin 3 → Fin 2, β ≠ (fun _ ↦ 0) →
          (T₀ 1 (fun r ↦ if (r == 2) = true then β r else α₀ r) * T₀ 0 β *
              T₀ 0 (fun r ↦ if (r == 2) = true then α₀ r else β r) -
            T₀ 0 (fun r ↦ if (r == 2) = true then β r else α₀ r) * T₀ 1 β *
              T₀ 0 (fun r ↦ if (r == 2) = true then α₀ r else β r)) = 0 := fun β hne ↦ by
        have hT0β : T₀ 0 β = 0 := by
          rw [hT0_eq, ite_eq_right_iff]
          rintro ⟨h0, h1, h2⟩
          exact False.elim (hne (funext fun i ↦ by fin_cases i <;> assumption))
        have hT0α : T₀ 0 (fun r ↦ if (r == 2) = true then β r else α₀ r) = 0 := by
          rw [hT0_eq]; simp [α₀]
        rw [hT0β, hT0α]; ring
      rw [Finset.sum_eq_single (fun _ ↦ 0) (fun β _ hne ↦ hsingle β hne) (by simp)]
      simp [T₀, smsTensorProd_apply, Fin.prod_univ_three, u₀, e2Vec, α₀]
      norm_num
    change ((1 : ℝ) / 2) * (∑ k : Fin 3, ∑ l : Fin 2,
      ltModeTerm (fun r ↦ r == k) T₀ 0 l) α₀ = 8 / 25
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Fin.sum_univ_three, hterm0, hterm1, Fin.sum_univ_two, hterm2_0, hterm2_1]
    norm_num
  have hsms_val : smsTensorRhs 1 T₀ 0 α₀ = 0 := by
    obtain ⟨u, hu_init, hu_sol, _⟩ := sms_existsUnique_globalForward 1 u₀ hnorm
    have hsep := (prop2_3_separability 1 hnorm).1 u hu_init
      (fun t ht p k ↦ (hu_sol t ht p k).2.hasDerivWithinAt) 0 le_rfl 0
    have hcoord : HasDerivWithinAt (fun t ↦ smsTensorProd (u 0 t) α₀)
        (smsTensorRhs 1 (fun q ↦ smsTensorProd (u q 0)) 0 α₀) (Set.Ici 0) 0 := by
      let ev : EuclideanSpace ℝ ((k : Fin 3) → Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj α₀
      exact ev.hasFDerivAt.comp_hasDerivWithinAt 0 hsep
    have hprod_deriv : HasDerivWithinAt (fun t ↦ ∏ k : Fin 3, u 0 t k (α₀ k)) 0 (Set.Ici 0) 0 := by
      have hd : ∀ k : Fin 3, HasDerivWithinAt (fun t ↦ u 0 t k (α₀ k))
          (smsRhs 1 (fun q ↦ u q 0) 0 k (α₀ k)) (Set.Ici 0) 0 := fun k ↦ by
        let evk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (α₀ k)
        have hsol_k := (hu_sol 0 le_rfl 0 k).2.hasDerivWithinAt (s := Set.Ici 0)
        exact evk.hasFDerivAt.comp_hasDerivWithinAt 0 hsol_k
      have hp := HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
        (f := fun k t ↦ u 0 t k (α₀ k)) fun k _ ↦ hd k
      refine hp.congr_deriv ?_
      rw [Fin.sum_univ_three]
      have hz0 : u 0 0 0 (α₀ 0) = 0 := by rw [hu_init 0]; simp [u₀, e2Vec, α₀]
      have hz1 : u 0 0 1 (α₀ 1) = 0 := by rw [hu_init 0]; simp [u₀, e2Vec, α₀]
      have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
      have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [he0, he1, he2]
      simp [hz0, hz1]
    have heq_T0 : (fun q ↦ smsTensorProd (u q 0)) = T₀ := funext fun q ↦ by rw [hu_init q]
    rw [heq_T0] at hcoord
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) hcoord hprod_deriv
  refine ⟨fun h ↦ by have := congrArg (fun x ↦ x α₀) h; linarith, fun u hu0 hdiff hderiv ↦ ?_⟩
  let ev : EuclideanSpace ℝ ((k : Fin 3) → Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj α₀
  have hcoord : HasDerivWithinAt (fun t ↦ ∏ k : Fin 3, u 0 t k (α₀ k)) (litRhs α₀) (Set.Ici 0) 0 :=
    ev.hasFDerivAt.comp_hasDerivWithinAt 0 hderiv
  have hd_each : ∀ k : Fin 3, ∃ d : ℝ,
      HasDerivWithinAt (fun t ↦ u 0 t k (α₀ k)) d (Set.Ici 0) 0 := fun k ↦ by
    let evk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (α₀ k)
    exact ⟨_, (evk.differentiableAt.comp_differentiableWithinAt 0 (hdiff k)).hasDerivWithinAt⟩
  have hp := HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (f := fun k t ↦ u 0 t k (α₀ k)) fun k _ ↦ (Classical.choose_spec (hd_each k))
  have hp0 : HasDerivWithinAt (fun t ↦ ∏ k : Fin 3, u 0 t k (α₀ k)) 0 (Set.Ici 0) 0 := by
    refine hp.congr_deriv ?_
    rw [Fin.sum_univ_three]
    have hz0 : u 0 0 0 (α₀ 0) = 0 := by rw [hu0]; simp [u₀, e2Vec, α₀]
    have hz1 : u 0 0 1 (α₀ 1) = 0 := by rw [hu0]; simp [u₀, e2Vec, α₀]
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [he0, he1, he2]
    simp [hz0, hz1]
  have heq := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) hcoord hp0
  linarith [hlit_val]

/-- At zero coupling `κ = 0` on `(S¹)³` (`N = 2`), factorized positive-cone initial data remain
stationary and do not aggregate. -/
theorem prop2_3_counterexample_zero_kappa :
    ∃ (u : Fin 2 → ℝ → (k : Fin 3) → EuclideanSpace ℝ (Fin 2))
      (T : Fin 2 → ℝ → EuclideanSpace ℝ ((k : Fin 3) → Fin 2)),
      (∀ p k, ‖u p 0 k‖ = 1) ∧
      (∀ p q k, 0 < ⟪u p 0 k, u q 0 k⟫_ℝ) ∧
      (∀ p t, T p t = smsTensorProd (u p t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p k,
        HasDerivWithinAt (fun s ↦ u p s k) (smsRhs 0 (fun q ↦ u q t) p k) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ p,
        HasDerivWithinAt (T p) (smsTensorRhs 0 (fun q ↦ T q t) p) (Set.Ici 0) t) ∧
      ¬ Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin 2 × Fin 2 ↦ ‖T q.1 t - T q.2 t‖) atTop (nhds 0) := by
  let u₀ : Fin 2 → (k : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun p _ ↦
    if p = 0 then e2Vec 1 0 else e2Vec (3 / 5) (4 / 5)
  let u : Fin 2 → ℝ → (k : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun p _ ↦ u₀ p
  let T : Fin 2 → ℝ → EuclideanSpace ℝ ((k : Fin 3) → Fin 2) := fun p _ ↦ smsTensorProd (u₀ p)
  refine ⟨u, T,
    fun p k ↦ by fin_cases p <;> simp [u, u₀, norm_e2Vec_10, norm_e2Vec_35_45],
    fun p q k ↦ by
      fin_cases p <;> fin_cases q <;>
        simp [u, u₀, e2Vec, PiLp.inner_apply, Fin.sum_univ_two],
    fun _ _ ↦ rfl,
    fun t _ p k ↦ by
      have h0 : smsRhs 0 u₀ p k = 0 := by simp [smsRhs_apply]
      simpa [u, h0] using hasDerivWithinAt_const t (Set.Ici 0) (u₀ p k),
    fun t _ p ↦ by
      have h0 : smsTensorRhs 0 (fun q ↦ smsTensorProd (u₀ q)) p = 0 := by simp [smsTensorRhs_apply]
      simpa [T, h0] using hasDerivWithinAt_const t (Set.Ici 0) (smsTensorProd (u₀ p)), ?_⟩
  intro htend
  have hpos_dist : 0 < ‖smsTensorProd (u₀ 0) - smsTensorProd (u₀ 1)‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hc := congrFun (congrArg WithLp.ofLp heq) (fun _ ↦ 0)
    simp [smsTensorProd_apply, u₀, e2Vec] at hc; norm_num at hc
  have hle : ∀ t, ‖smsTensorProd (u₀ 0) - smsTensorProd (u₀ 1)‖ ≤
      Finset.univ.sup' Finset.univ_nonempty fun q : Fin 2 × Fin 2 ↦ ‖T q.1 t - T q.2 t‖ :=
    fun t ↦ Finset.le_sup' (fun q : Fin 2 × Fin 2 ↦ ‖T q.1 t - T q.2 t‖) (Finset.mem_univ (0, 1))
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)]

/-! ### 2. Matrix & Unitary Reduction Counterexamples -/

private lemma norm_eq_one_of_isQuadraticallySeparable {N m : ℕ}
    {d₁ d₂ : Fin m → Type u} [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)]
    {T : Fin N → EuclideanSpace ℂ ((r : Fin (2 * m)) → mmDim d₁ d₂ r)}
    (hQ : IsQuadraticallySeparable T) (i : Fin N) :
    ‖T i‖ = 1 := by
  rw [isQuadraticallySeparable_iff] at hQ
  obtain ⟨U, hnorm, hT⟩ := hQ
  rw [hT i, norm_tensorProdMatrices]
  exact Finset.prod_eq_one fun k _ ↦ hnorm i k

private lemma fin1_frob_inner (A B : Matrix (Fin 1) (Fin 1) ℂ) :
    ⟪A, B⟫_ℂ = star (A 0 0) * B 0 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Without unit-norm initial data, `U(t) ≡ 2 • 1` and `V(t) ≡ 1` solve the double-matrix and
`m = 2` multi-matrix systems with `κ₁ = κ₂ = 1`, yet `T_i = U_i ⊗ V_i` has Frobenius norm `2 ≠ 1`
and fails `IsQuadraticallySeparable`. -/
theorem prop3_1_prop5_1_counterexample_unnormalized :
    ∃ (U V : ℝ → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
      IsDMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 1 U V ∧
      IsMMSol (dmPackB (fun _ ↦ 0) (fun _ ↦ 0)) 1 1 (fun t ↦ dmPackMat (U t) (V t)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        ¬ IsQuadraticallySeparable (m := 2)
          (d₁ := dmDimFst (Fin 1) (Fin 1)) (d₂ := dmDimSnd (Fin 1) (Fin 1))
          (fun i ↦ tensorProdMatrices (dmPackMat (U t) (V t) i)) := by
  let U₀ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ (2 : ℂ) • 1
  let V₀ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let U : ℝ → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ U₀
  let V : ℝ → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ V₀
  have hDM : IsDMSol (fun _ ↦ 0) (fun _ ↦ 0) 1 1 U V := by
    rw [isDMSol_iff]
    refine ⟨fun _ ↦ by ext; simp, fun _ ↦ by ext; simp, fun t _ ↦ ⟨?_, ?_⟩⟩
    · have h0 : (fun j : Fin 1 ↦ dmRhsU (fun _ ↦ 0) 1 1 (U t) (V t) j) = 0 := by
        ext j a b; fin_cases j; fin_cases a; fin_cases b
        simp [dmRhsU_apply, dmApplyRank4_apply, U, V, U₀, V₀]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) U₀
    · have h0 : (fun j : Fin 1 ↦ dmRhsV (fun _ ↦ 0) 1 1 (U t) (V t) j) = 0 := by
        ext j a b; fin_cases j; fin_cases a; fin_cases b
        simp [dmRhsV_def, dmRhsU_apply, dmApplyRank4_apply, U, V, U₀, V₀]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) V₀
  refine ⟨U, V, hDM, (isDMSol_iff_isMMSol _ _ 1 1 U V).mp hDM, fun t _ hQ ↦ ?_⟩
  have h1 := norm_eq_one_of_isQuadraticallySeparable hQ (0 : Fin 1)
  rw [norm_tensorProdMatrices, Fin.prod_univ_two] at h1
  have hnU : ‖dmPackMat (U t) (V t) 0 0‖ = 2 := by
    rw [dmPackMat_zero]
    change ‖(2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 2
    rw [norm_smul, Complex.norm_ofNat]
    have h1n : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [unitary_norm_sq (one_mem _)]; simp
    rw [h1n, mul_one]
  have hnV : ‖dmPackMat (U t) (V t) 0 1‖ = 1 := by
    rw [dmPackMat_one]
    change ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [unitary_norm_sq (one_mem _)]; simp
  rw [hnU, hnV] at h1
  norm_num at h1

/-- Every solution `W` of the multiple unitary matrix model on `U(2) × U(2)` has
`‖W_i^p(t)‖_F = √2`, so the unrescaled tensor product `T_i = W_i^1 ⊗ W_i^2` has norm `2 ≠ 1` and
fails `IsQuadraticallySeparable`. -/
theorem prop5_2_counterexample_unitary_qss :
    ∃ (W : ℝ → Fin 1 → (p : Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      IsMUMSol (fun _ _ ↦ 0) 1 W ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        ¬ IsQuadraticallySeparable (m := 2)
          (d₁ := fun _ ↦ Fin 2) (d₂ := fun _ ↦ Fin 2)
          (fun i ↦ tensorProdMatrices (W t i)) := by
  obtain ⟨W, _, hW, _, hW_unit, _⟩ := existsUnique_isMUMSol
    (d := fun _ : Fin 2 ↦ Fin 2) (H := fun (_ : Fin 1) _ ↦ 0) (fun _ _ ↦ by simp) 1
    (U₀ := fun _ _ ↦ 1) (fun _ _ ↦ one_mem _)
  refine ⟨W, hW, fun t ht hQ ↦ ?_⟩
  have h1 := norm_eq_one_of_isQuadraticallySeparable hQ (0 : Fin 1)
  rw [norm_tensorProdMatrices, Fin.prod_univ_two] at h1
  have hn : ∀ p : Fin 2, ‖W t 0 p‖ = Real.sqrt 2 := fun p ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [unitary_norm_sq (hW_unit t ht 0 p), Fintype.card_fin, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hn 0, hn 1, Real.mul_self_sqrt (by norm_num)] at h1
  norm_num at h1

/-- For general skew-Hermitian rank-4 frequency tensors on `Fin 2 × Fin 2` (outside the
Hamiltonian left-multiplication class), unitarity is not preserved: a solution starting at
`(1, 1) ∈ U(2) × U(2)` leaves `U(2)` at `t = π / 4 > 0`. -/
theorem lemma3_2_counterexample_rank4_skew :
    ∃ (B C : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (U V : ℝ → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, (B j)ᴴ = -B j) ∧ (∀ j, (C j)ᴴ = -C j) ∧
      (∀ j, U 0 j ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V 0 j ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      IsDMSol B C 0 0 U V ∧
      0 < Real.pi / 4 ∧ U (Real.pi / 4) 0 ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  let B₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q : Fin 2 × Fin 2 ↦
      if p = (0, 0) ∧ q = (0, 1) then -1
      else if p = (0, 1) ∧ q = (0, 0) then 1
      else 0
  let B : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun _ ↦ B₀
  let C : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun _ ↦ 0
  let V₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let E00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
  let E11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then 1 else 0
  let U : ℝ → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t _ ↦ (Real.cos t : ℂ) • E00 + (Real.sin t : ℂ) • E01 + E11
  let V : ℝ → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ V₀
  have hB : ∀ j, (B j)ᴴ = -B j := fun _ ↦ by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [B, B₀, Matrix.conjTranspose_apply]
  have hC : ∀ j, (C j)ᴴ = -C j := fun _ ↦ by ext; simp [C]
  have hU0_eq : U 0 0 = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [U, E00, E01, E11]
  have hinit : ∀ j, U 0 j ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      V 0 j ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun j ↦ by
    fin_cases j; exact ⟨by rw [hU0_eq]; exact one_mem _, one_mem _⟩
  have hDM : IsDMSol B C 0 0 U V := by
    rw [isDMSol_iff]
    refine ⟨hB, hC, fun t _ ↦ ⟨?_, ?_⟩⟩
    · refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
      fin_cases j
      have hd_cos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)).congr_deriv
          (by simp)
      have hd_sin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos t : ℂ) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).congr_deriv
          (by simp)
      refine (((hd_cos.smul_const E00).add (hd_sin.smul_const E01)).add
        (hasDerivAt_const t E11)).hasDerivWithinAt.congr_deriv ?_
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [dmRhsU_apply, dmApplyRank4_apply, B, B₀, U, E00, E01, E11, Fin.sum_univ_two]
    · have h0 : (fun j : Fin 1 ↦ dmRhsV C 0 0 (U t) (V t) j) = 0 := by
        ext j a b; fin_cases j; fin_cases a <;> fin_cases b <;>
          simp [dmRhsV_def, dmRhsU_apply, dmApplyRank4_apply, C]
      rw [h0]; exact hasDerivWithinAt_const t (Set.Ici 0) V₀
  refine ⟨B, C, U, V, hB, hC, hinit, hDM, by positivity, fun hmem ↦ ?_⟩
  have hmul : U (Real.pi / 4) 0 * (U (Real.pi / 4) 0)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  have h01 := congrFun (congrFun hmul 0) 1
  have hre := congrArg Complex.re h01
  simp [U, E00, E01, E11, Matrix.mul_apply, -Complex.ofReal_sin, -Complex.ofReal_cos] at hre

/-- For `κ₁ = κ₂ = 1` (`κ = κ₁ + κ₂ = 2`) on `U(1) × U(1)`, the reduced DM velocity
`dmRhsV 0 1 1 U V 0` equals `dumRhsV 0 (1 + 1) U V 0` and differs from `dumRhsV 0 1 U V 0`. -/
theorem eq_C17_counterexample_kappa1 :
    ∃ (U V : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ),
      (∀ j, U j ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧ V j ∈ Matrix.unitaryGroup (Fin 1) ℂ) ∧
      dmRhsV (fun _ ↦ 0) 1 1 U V 0 = dumRhsV (fun _ ↦ 0) (1 + 1) U V 0 ∧
      dmRhsV (fun _ ↦ 0) 1 1 U V 0 ≠ dumRhsV (fun _ ↦ 0) 1 U V 0 := by
  let U : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![1, 1]
  let V : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![1, Complex.I • 1]
  have hI_mem : Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    ext a b; fin_cases a; fin_cases b; simp
  refine ⟨U, V, fun j ↦ by fin_cases j <;> simp [U, V, one_mem _, hI_mem], ?_, ?_⟩
  · ext a b; fin_cases a; fin_cases b
    norm_num [dmRhsV_def, dumRhsV_def, dmRhsU_apply, dumRhsU_apply, dmApplyRank4_apply,
      U, V, Fin.sum_univ_two, Fin.sum_univ_one, fin1_frob_inner, Matrix.mul_apply]
    ring
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have h1 := congrArg Complex.im h00
    simp [dmRhsV_def, dumRhsV_def, dmRhsU_apply, dumRhsU_apply, dmApplyRank4_apply,
      U, V, Fin.sum_univ_two] at h1

/-- Along a zero-frequency DUM trajectory on `U(1) × U(1)` with `κ = 2`, there exists `t > 0` where
the derivative of `dmPotential` equals `-(1 / (κ * N)) ∑_j (‖U̇_j‖² + ‖V̇_j‖²)` and differs from
`-(κ / N) ∑_j (‖U̇_j‖² + ‖V̇_j‖²)`. -/
theorem cor3_1_counterexample_kappa_two :
    ∃ (U V : ℝ → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ),
      0 < t ∧ IsDUMSol (fun _ ↦ 0) (fun _ ↦ 0) 2 U V ∧
      ¬ HasDerivWithinAt (fun s ↦ dmPotential (U s) (V s))
        (-(2 / (2 : ℝ)) * ∑ j : Fin 2,
          (‖dumRhsU (fun _ ↦ 0) 2 (U t) (V t) j‖ ^ 2 +
            ‖dumRhsV (fun _ ↦ 0) 2 (U t) (V t) j‖ ^ 2)) (Set.Ici 0) t := by
  have hI_mem : Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    ext a b; fin_cases a; fin_cases b; simp
  obtain ⟨U, V, hU0, hV0, hUV, hd, _, _⟩ := existsUnique_isDUMSol
    (H := fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ by simp)
    (G := fun _ : Fin 2 ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ by simp) 2
    (U₀ := ![1, 1]) (fun j ↦ by fin_cases j <;> exact one_mem _)
    (V₀ := ![1, Complex.I • 1]) (fun j ↦ by fin_cases j <;> simp [one_mem _, hI_mem])
  let S : ℝ → ℝ := fun s ↦ ∑ j : Fin 2,
    (‖dumRhsU (fun _ ↦ 0) 2 (U s) (V s) j‖ ^ 2 + ‖dumRhsV (fun _ ↦ 0) 2 (U s) (V s) j‖ ^ 2)
  have hS0_pos : 0 < S 0 := by
    have hv0 : dumRhsV (fun _ ↦ 0) 2 (U 0) (V 0) 0 ≠ 0 := by
      rw [hU0, hV0]; intro hz
      have h00 := congrFun (congrFun hz 0) 0
      simp [dumRhsV_def, dumRhsU_apply, Fin.sum_univ_two] at h00
    have hv_pos : 0 < ‖dumRhsV (fun _ ↦ 0) 2 (U 0) (V 0) 0‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hv0)
    dsimp [S]; rw [Fin.sum_univ_two]; positivity
  have hcU : ContinuousOn U (Set.Ici 0) := fun s hs ↦ (hd s hs).1.continuousAt.continuousWithinAt
  have hcV : ContinuousOn V (Set.Ici 0) := fun s hs ↦ (hd s hs).2.continuousAt.continuousWithinAt
  have hc_rhsU : ∀ j, ContinuousOn (fun s ↦ dumRhsU (fun _ ↦ 0) 2 (U s) (V s) j) (Set.Ici 0) :=
    fun j ↦ by
      simp only [dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add]
      refine (continuous_const_smul (2 : ℂ)).comp_continuousOn
        ((continuous_const_smul (2 : ℂ)⁻¹).comp_continuousOn
          (continuousOn_sum_fin2 (E := Matrix (Fin 1) (Fin 1) ℂ) fun k ↦ ?_))
      have hjU : ContinuousOn (fun s ↦ U s j) (Set.Ici 0) :=
        (continuous_apply j).comp_continuousOn hcU
      have hkU : ContinuousOn (fun s ↦ U s k) (Set.Ici 0) :=
        (continuous_apply k).comp_continuousOn hcU
      have hjV : ContinuousOn (fun s ↦ V s j) (Set.Ici 0) :=
        (continuous_apply j).comp_continuousOn hcV
      have hkV : ContinuousOn (fun s ↦ V s k) (Set.Ici 0) :=
        (continuous_apply k).comp_continuousOn hcV
      have hkUh : ContinuousOn (fun s ↦ (U s k)ᴴ) (Set.Ici 0) :=
        (Continuous.matrix_conjTranspose continuous_id).comp_continuousOn hkU
      exact (((hjV.inner (𝕜 := ℂ) hkV).smul hkU).sub
        ((hkV.inner (𝕜 := ℂ) hjV).smul ((hjU.mul hkUh).mul hjU))).congr (fun _ _ ↦ rfl)
  have hc_rhsV : ∀ j, ContinuousOn (fun s ↦ dumRhsV (fun _ ↦ 0) 2 (U s) (V s) j) (Set.Ici 0) :=
    fun j ↦ by
      simp only [dumRhsV_def, dumRhsU_def, Matrix.zero_mul, smul_zero, neg_zero, zero_add]
      refine (continuous_const_smul (2 : ℂ)).comp_continuousOn
        ((continuous_const_smul (2 : ℂ)⁻¹).comp_continuousOn
          (continuousOn_sum_fin2 (E := Matrix (Fin 1) (Fin 1) ℂ) fun k ↦ ?_))
      have hjU : ContinuousOn (fun s ↦ U s j) (Set.Ici 0) :=
        (continuous_apply j).comp_continuousOn hcU
      have hkU : ContinuousOn (fun s ↦ U s k) (Set.Ici 0) :=
        (continuous_apply k).comp_continuousOn hcU
      have hjV : ContinuousOn (fun s ↦ V s j) (Set.Ici 0) :=
        (continuous_apply j).comp_continuousOn hcV
      have hkV : ContinuousOn (fun s ↦ V s k) (Set.Ici 0) :=
        (continuous_apply k).comp_continuousOn hcV
      have hkVh : ContinuousOn (fun s ↦ (V s k)ᴴ) (Set.Ici 0) :=
        (Continuous.matrix_conjTranspose continuous_id).comp_continuousOn hkV
      exact (((hjU.inner (𝕜 := ℂ) hkU).smul hkV).sub
        ((hkU.inner (𝕜 := ℂ) hjU).smul ((hjV.mul hkVh).mul hjV))).congr (fun _ _ ↦ rfl)
  have hcS : ContinuousOn S (Set.Ici 0) :=
    continuousOn_sum_fin2 fun j ↦
      (((hc_rhsU j).norm.pow 2).add ((hc_rhsV j).norm.pow 2))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcS 0 le_rfl) (S 0 / 2)
    (half_pos hS0_pos)
  let t := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have hSt_pos : 0 < S t := by
    have hd_lt : dist t 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]; exact half_lt_self hδ
    have hb := hball ht_pos.le hd_lt
    rw [Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).1]
  refine ⟨U, V, t, ht_pos, hUV, fun hwrong ↦ ?_⟩
  have htrue :=
    repaired_cor3_1_dmPotential_hasDerivWithinAt (by norm_num : (2 : ℝ) ≠ 0) hUV t ht_pos.le
  have heq := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 t ht_pos.le) hwrong htrue
  change -(2 / (2 : ℝ)) * S t = -(1 / (2 * (2 : ℝ))) * S t at heq
  linarith

/-- Stationary rotating-frame DUM solution `(U_i^∞ e^{-i Γ_U t}, V_i^∞ e^{-i Γ_V t})` on
`U(1) × U(1)` (`Γ_U = Γ_V = 0`, `κ = 2`) for which the reversed inner-product order
`⟪V_k^∞, V_j^∞⟫ U_k^∞ U_i^{∞,†} - ⟪V_j^∞, V_k^∞⟫ U_i^∞ U_k^{∞,†}` fails for every `j ∈ Fin 2`. -/
theorem remark4_3_counterexample_pl_order :
    ∃ (H G Uinf Vinf : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ)
      (ΓU ΓV : Matrix (Fin 1) (Fin 1) ℂ),
      (∀ i, (H i)ᴴ = H i ∧ (G i)ᴴ = G i) ∧ ΓUᴴ = ΓU ∧ ΓVᴴ = ΓV ∧
      (∀ i, Uinf i ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧ Vinf i ∈ Matrix.unitaryGroup (Fin 1) ℂ) ∧
      IsDUMSol H G 2
        (fun t i ↦ Uinf i * NormedSpace.exp (((-Complex.I) * (t : ℂ)) • ΓU))
        (fun t i ↦ Vinf i * NormedSpace.exp (((-Complex.I) * (t : ℂ)) • ΓV)) ∧
      ∀ j : Fin 2, ¬ (∀ i : Fin 2,
        Uinf i * ΓU * (Uinf i)ᴴ = H i + ((Complex.I * 2) / (2 : ℂ)) •
          ∑ k : Fin 2, (⟪Vinf k, Vinf j⟫_ℂ • (Uinf k * (Uinf i)ᴴ) -
            ⟪Vinf j, Vinf k⟫_ℂ • (Uinf i * (Uinf k)ᴴ))) := by
  let H : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![(2 : ℂ) • 1, (-2 : ℂ) • 1]
  let G : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![(2 : ℂ) • 1, (-2 : ℂ) • 1]
  let Uinf : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![1, 1]
  let Vinf : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![1, Complex.I • 1]
  have hI_mem : Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    ext a b; fin_cases a; fin_cases b; simp
  have hHG : ∀ i, (H i)ᴴ = H i ∧ (G i)ᴴ = G i := fun i ↦ by
    fin_cases i <;> exact ⟨by ext a b; fin_cases a; fin_cases b; simp [H],
      by ext a b; fin_cases a; fin_cases b; simp [G]⟩
  have hunit : ∀ i, Uinf i ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      Vinf i ∈ Matrix.unitaryGroup (Fin 1) ℂ := fun i ↦ by
    fin_cases i <;> simp [Uinf, Vinf, one_mem _, hI_mem]
  have hansatz : IsLohePhaseLockedAnsatz H G 2 Uinf Vinf 0 0 := by
    rw [isLohePhaseLockedAnsatz_iff]
    refine ⟨fun i ↦ (hunit i).1, fun i ↦ (hunit i).2, by simp, by simp, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        norm_num [H, Uinf, Vinf, Fin.sum_univ_two, Fin.sum_univ_one, fin1_frob_inner,
          Matrix.mul_apply, Complex.I_mul_I] <;>
        ring_nf <;> simp [Complex.I_sq]
    · fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        norm_num [G, Uinf, Vinf, Fin.sum_univ_two, Fin.sum_univ_one, fin1_frob_inner,
          Matrix.mul_apply, Complex.I_mul_I] <;>
        ring_nf <;> simp [Complex.I_sq]
  have hsol0 := (isDUMSol_rotatingFrame_iff_phaseLocked
    (fun i ↦ (hHG i).1) (fun i ↦ (hHG i).2) 2
    (fun i ↦ (hunit i).1) (fun i ↦ (hunit i).2)
    (by simp : (0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 0)
    (by simp : (0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 0)).mpr hansatz
  have hsol : IsDUMSol H G 2
      (fun t i ↦
        Uinf i * NormedSpace.exp (((-Complex.I) * (t : ℂ)) • (0 : Matrix (Fin 1) (Fin 1) ℂ)))
      (fun t i ↦
        Vinf i * NormedSpace.exp (((-Complex.I) * (t : ℂ)) • (0 : Matrix (Fin 1) (Fin 1) ℂ))) := by
    simpa only [smul_zero, neg_zero] using hsol0
  refine ⟨H, G, Uinf, Vinf, 0, 0, hHG, by simp, by simp, hunit, hsol, fun j hall ↦ ?_⟩
  rcases fin2_cases j with rfl | rfl
  · have hre := congrArg Complex.re (congrFun (congrFun (hall 0) 0) 0)
    norm_num [H, Uinf, Vinf, Fin.sum_univ_two, fin1_frob_inner,
      Complex.mul_re, Complex.I_re, Complex.I_im] at hre
  · have hre := congrArg Complex.re (congrFun (congrFun (hall 1) 0) 0)
    norm_num [H, Uinf, Vinf, Fin.sum_univ_two, fin1_frob_inner,
      Complex.mul_re, Complex.I_re, Complex.I_im] at hre

end Papers.arxiv_2103_17029
