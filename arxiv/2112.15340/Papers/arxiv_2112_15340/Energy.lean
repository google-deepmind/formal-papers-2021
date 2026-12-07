module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paolo Piersanti, Kristen White, Bogdan Dragnea, Roger Temam, "Modelling Virus Contact Mechanics
under Atomic Force Imaging Conditions", arXiv:2112.15340 (v4), https://arxiv.org/abs/2112.15340v4.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2112_15340.Geometry

import Mathlib.Data.Matrix.Mul

/-!
# Stretching and Bending Elastic Energies and Stiffness Matrices

This module formalizes the Euclidean displacement space $\mathbb{R}^{2n-2}$ (`DispSpace n`,
`EuclideanSpace ℝ (Fin (n - 1) × Fin 2)`), the discrete stretching operator $\Sigma$ and
stretching energy $J_s$, the discrete bending operator $\Theta$ (both the exact linearized
sum-of-squares operator $\Theta$ and the matrix $\Theta_{\mathrm{lit}}$ printed in Section 4 of the
source) and bending energy $J_b$, the total elastic energy $J = J_s + J_b$, positive-definiteness
of $\Sigma^T \Sigma$ and positive-semidefiniteness of $\Theta^T \Theta$, and the resulting
positive-definiteness and strict convexity of the total elastic energy matrix.

## Main declarations

* `Papers.arxiv_2112_15340.DispIndex`: free-displacement index type `Fin (n - 1) × Fin 2` of
  cardinality $2n - 2$.
* `Papers.arxiv_2112_15340.DispSpace`: Euclidean displacement space
  `EuclideanSpace ℝ (DispIndex n)` of dimension $2n - 2$ (`finrank_dispSpace`).
* `Papers.arxiv_2112_15340.toNodalDisp`, `Papers.arxiv_2112_15340.ofNodalDisp`: conversion
  between flattened Euclidean displacement vectors in `DispSpace n` and nodal displacement families
  `Fin (n - 1) → PlanarVec`.
* `Papers.arxiv_2112_15340.stretchingEnergy`: Hookean stretching energy
  $J_s(U) = \frac{k}{4} \sum_{i=1}^n \sum_{j \in \{i-1, i+1\}} |\vec{u}_i - \vec{u}_j|^2$.
* `Papers.arxiv_2112_15340.stretchingMatrix`: $2n \times (2n-2)$ block discrete-gradient matrix
  $\Sigma$.
* `Papers.arxiv_2112_15340.stretchingEnergy_eq_matrix_form`: identity
  $J_s(U) = \frac{k}{2} U^T (\Sigma^T \Sigma) U$.
* `Papers.arxiv_2112_15340.posDef_stretchingGram`: positive-definiteness of $\Sigma^T \Sigma$
  and strict positivity of all its eigenvalues
  (`Papers.arxiv_2112_15340.eigenvalues_stretchingGram_pos`).
* `Papers.arxiv_2112_15340.bendingEnergy`: linearized bending energy
  $J_b(U) = \frac{\kappa C^2}{2} \sum_{i=2}^n
  |\overrightarrow{P_{i-1} P_i} \cdot \vec{u}_{i+1} +
  (\overrightarrow{P_i P_{i+1}} - \overrightarrow{P_{i-1} P_i}) \cdot \vec{u}_i -
  \overrightarrow{P_i P_{i+1}} \cdot \vec{u}_{i-1}|^2$.
* `Papers.arxiv_2112_15340.bendingMatrix`: exact $(n - 1) \times (2n - 2)$ matrix $\Theta$
  realizing $J_b(U) = \frac{\kappa C^2}{2} U^T (\Theta^T \Theta) U$
  (`Papers.arxiv_2112_15340.bendingEnergy_eq_matrix_form`).
* `Papers.arxiv_2112_15340.printedBendingMatrix`: literal $(n - 1) \times (2n - 2)$ matrix with
  positive subdiagonal entries $+\overrightarrow{P_i P_{i+1}}^T$ as printed in Section 4 of the
  source, together with `printedBendingMatrix_discrepancy_counterexample` witnessing that its
  quadratic form differs from $J_b(U)$ on a regular triangle ($n = 3$) and
  `bendingMatrix_rowCard_ne` recording that its row count is $n - 1 \ne n$.
* `Papers.arxiv_2112_15340.posSemidef_bendingGram`: positive-semidefiniteness of $\Theta^T \Theta$
  and nonnegativity of all its eigenvalues
  (`Papers.arxiv_2112_15340.eigenvalues_bendingGram_nonneg`).
* `Papers.arxiv_2112_15340.totalEnergyMatrix`, `Papers.arxiv_2112_15340.totalEnergy`: total
  stiffness matrix $A = k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta$ and total elastic energy
  $J(U) = \frac{1}{2} U^T A U$.
* `Papers.arxiv_2112_15340.posDef_totalEnergyMatrix`,
  `Papers.arxiv_2112_15340.strictConvexOn_totalEnergy`:
  positive-definiteness of $A$ and strict convexity of $J$.

## Source correspondence

Formalizes Section 4 of `arXiv:2112.15340v4` (`ApplAnMs.tex`, lines 69--191):
* Stretching energy $J_s(U)$ and matrix form $\frac{k}{2} U^T \Sigma^T \Sigma U$:
  `Papers.arxiv_2112_15340.stretchingEnergy`, `Papers.arxiv_2112_15340.stretchingMatrix`,
  `Papers.arxiv_2112_15340.stretchingEnergy_eq_matrix_form`.
* Positive-definiteness of $\Sigma^T \Sigma$ and positivity of its eigenvalues:
  `Papers.arxiv_2112_15340.posDef_stretchingGram`,
  `Papers.arxiv_2112_15340.eigenvalues_stretchingGram_pos`.
* Bending energy $J_b(U)$, matrix form $\frac{\kappa C^2}{2} U^T \Theta^T \Theta U$, and
  positive-semidefiniteness of $\Theta^T \Theta$:
  `Papers.arxiv_2112_15340.bendingEnergy`, `Papers.arxiv_2112_15340.bendingMatrix`,
  `Papers.arxiv_2112_15340.bendingEnergy_eq_matrix_form`,
  `Papers.arxiv_2112_15340.posSemidef_bendingGram`,
  `Papers.arxiv_2112_15340.eigenvalues_bendingGram_nonneg`
  (see `README.md#formalization-notes`, Item 1, and
  `Papers.arxiv_2112_15340.printedBendingMatrix_discrepancy_counterexample`,
  `Papers.arxiv_2112_15340.bendingMatrix_rowCard_ne` for the subdiagonal sign and row count of
  the printed block matrix).
* Total elastic energy $J(U) = J_s(U) + J_b(U)$, positive-definiteness of the total energy
  matrix, and strict convexity:
  `Papers.arxiv_2112_15340.totalEnergyMatrix`, `Papers.arxiv_2112_15340.totalEnergy`,
  `Papers.arxiv_2112_15340.totalEnergy_eq_add`,
  `Papers.arxiv_2112_15340.posDef_totalEnergyMatrix`,
  `Papers.arxiv_2112_15340.strictConvexOn_totalEnergy`.
-/

public section

open Matrix
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2112_15340

/-- Index type `Fin (n - 1) × Fin 2` for the $2n - 2$ scalar degrees of freedom of the free
vertices $P_2, \dots, P_n$. -/
@[nolint defsWithUnderscore]
abbrev DispIndex (n : ℕ) : Type := Fin (n - 1) × Fin 2

/-- Index type `Fin n × Fin 2` for the $2n$ rows of the stretching matrix $\Sigma$. -/
@[nolint defsWithUnderscore]
abbrev EdgeIndex (n : ℕ) : Type := Fin n × Fin 2

/-- Euclidean displacement space $\mathbb{R}^{2n-2}$ equipped with the standard $L^2$ inner product
and Euclidean norm. -/
@[nolint defsWithUnderscore]
abbrev DispSpace (n : ℕ) : Type := EuclideanSpace ℝ (DispIndex n)

/-- Cardinality of `DispIndex n` is $2n - 2$ for $n \ge 1$. -/
theorem card_dispIndex {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (DispIndex n) = 2 * n - 2 := by
  simp [DispIndex]; omega

/-- Real vector-space dimension of `DispSpace n` is $2n - 2$ for $n \ge 1$. -/
theorem finrank_dispSpace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (DispSpace n) = 2 * n - 2 := by
  rw [finrank_euclideanSpace, card_dispIndex hn]

/-- Extract the planar displacement $\vec{u}_i \in \mathbb{R}^2$ at free-vertex index
`j : Fin (n - 1)` (representing $P_{j+2}$) from `U : DispSpace n`. -/
@[expose, nolint defsWithUnderscore]
def toNodalDisp {n : ℕ} (U : DispSpace n) (j : Fin (n - 1)) : PlanarVec :=
  WithLp.toLp 2 (fun c : Fin 2 ↦ U.ofLp (j, c))

/-- Definitional unfolding of `toNodalDisp`. -/
theorem toNodalDisp_def {n : ℕ} (U : DispSpace n) (j : Fin (n - 1)) :
    toNodalDisp U j = WithLp.toLp 2 (fun c : Fin 2 ↦ U.ofLp (j, c)) := rfl

@[simp, grind =]
theorem toNodalDisp_apply {n : ℕ} (U : DispSpace n) (j : Fin (n - 1)) (c : Fin 2) :
    toNodalDisp U j c = U.ofLp (j, c) := rfl

/-- Flatten a nodal displacement family `u : Fin (n - 1) → PlanarVec` into a Euclidean vector in
`DispSpace n`. -/
@[expose, nolint defsWithUnderscore]
def ofNodalDisp {n : ℕ} (u : Fin (n - 1) → PlanarVec) : DispSpace n :=
  WithLp.toLp 2 (fun p : DispIndex n ↦ u p.1 p.2)

/-- Definitional unfolding of `ofNodalDisp`. -/
theorem ofNodalDisp_def {n : ℕ} (u : Fin (n - 1) → PlanarVec) :
    ofNodalDisp u = WithLp.toLp 2 (fun p : DispIndex n ↦ u p.1 p.2) := rfl

@[simp, grind =]
theorem ofNodalDisp_apply {n : ℕ} (u : Fin (n - 1) → PlanarVec) (j : Fin (n - 1)) (c : Fin 2) :
    (ofNodalDisp u).ofLp (j, c) = u j c := rfl

@[simp, grind =]
theorem toNodalDisp_ofNodalDisp {n : ℕ} (u : Fin (n - 1) → PlanarVec) :
    toNodalDisp (ofNodalDisp u) = u := by
  ext j c; rfl

@[simp, grind =]
theorem ofNodalDisp_toNodalDisp {n : ℕ} (U : DispSpace n) :
    ofNodalDisp (toNodalDisp U) = U := by
  ext ⟨j, c⟩; rfl

/-- Full vertex displacement $\vec{u}_i \in \mathbb{R}^2$ for $i \in \mathrm{Fin}\,n$, with
$\vec{u}_1 = 0$ at index `0` and $\vec{u}_{j+2}$ extracted from `U : DispSpace n`. -/
@[expose, nolint defsWithUnderscore]
def fullDispVec {n : ℕ} (U : DispSpace n) (i : Fin n) : PlanarVec :=
  fullDisp (toNodalDisp U) i

/-- Definitional unfolding of `fullDispVec`. -/
theorem fullDispVec_def {n : ℕ} (U : DispSpace n) (i : Fin n) :
    fullDispVec U i = fullDisp (toNodalDisp U) i := rfl

@[simp, grind =]
theorem fullDispVec_zero {n : ℕ} [NeZero n] (U : DispSpace n) :
    fullDispVec U 0 = 0 :=
  fullDisp_zero (toNodalDisp U)

@[simp, grind =]
theorem fullDispVec_succ {m : ℕ} (U : DispSpace (m + 1)) (j : Fin m) :
    fullDispVec U j.succ = toNodalDisp U j :=
  fullDisp_succ (toNodalDisp U) j

/-! ### Stretching energy and stretching matrix $\Sigma$ -/

/-- Hookean stretching energy
$J_s(U) = \frac{k}{4} \sum_{i=1}^n \sum_{j \in \{i-1, i+1\}} |\vec{u}_i - \vec{u}_j|^2$
(indices modulo $n$, with $\vec{u}_1 = 0$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stretchingEnergy (n : ℕ) (k : ℝ) (U : DispSpace n) : ℝ :=
  (k / 4) * ∑ i : Fin n,
    (‖fullDispVec U i - fullDispVec U (prevIdx i)‖ ^ 2 +
      ‖fullDispVec U i - fullDispVec U (nextIdx i)‖ ^ 2)

/-- Definitional unfolding of `stretchingEnergy`. -/
theorem stretchingEnergy_def (n : ℕ) (k : ℝ) (U : DispSpace n) :
    stretchingEnergy n k U =
      (k / 4) * ∑ i : Fin n,
        (‖fullDispVec U i - fullDispVec U (prevIdx i)‖ ^ 2 +
          ‖fullDispVec U i - fullDispVec U (nextIdx i)‖ ^ 2) := rfl

/-- The $2n \times (2n-2)$ stretching block discrete-gradient matrix $\Sigma$:
row block $i \in \mathrm{Fin}\,n$ computes $\vec{u}_i - \vec{u}_{i+1}$ (with $\vec{u}_1 = 0$), so
row `0` has $-\mathcal{I}$ in column `0`, interior rows $r$ have $+\mathcal{I}$ in column $r-1$
and $-\mathcal{I}$ in column $r$, and the last row $n - 1$ has $+\mathcal{I}$ in column $n - 2$. -/
@[expose, nolint defsWithUnderscore]
def stretchingMatrix (n : ℕ) : Matrix (EdgeIndex n) (DispIndex n) ℝ :=
  Matrix.of fun (r, c₁) (j, c₂) ↦
    if c₁ = c₂ then
      (if r.val = j.val + 1 then (1 : ℝ) else 0) -
        (if r.val = j.val then (1 : ℝ) else 0)
    else 0

/-- Definitional unfolding of `stretchingMatrix`. -/
theorem stretchingMatrix_def (n : ℕ) :
    stretchingMatrix n =
      Matrix.of fun (r, c₁) (j, c₂) ↦
        if c₁ = c₂ then
          (if r.val = j.val + 1 then (1 : ℝ) else 0) -
            (if r.val = j.val then (1 : ℝ) else 0)
        else 0 := rfl

/-- Gram matrix $\Sigma^T \Sigma$ associated with the stretching energy. -/
@[expose, nolint defsWithUnderscore]
def stretchingGram (n : ℕ) : Matrix (DispIndex n) (DispIndex n) ℝ :=
  (stretchingMatrix n)ᵀ * stretchingMatrix n

/-- Definitional unfolding of `stretchingGram`. -/
theorem stretchingGram_def (n : ℕ) :
    stretchingGram n = (stretchingMatrix n)ᵀ * stretchingMatrix n := rfl

/-- Action of $\Sigma$ on a displacement vector $U$: row `(i, c)` equals
$(\vec{u}_i - \vec{u}_{i+1})_c$ (indices modulo $n$, with $\vec{u}_1 = 0$). -/
theorem stretchingMatrix_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (U : DispSpace n)
    (i : Fin n) (c : Fin 2) :
    (stretchingMatrix n *ᵥ U.ofLp) (i, c) =
      fullDispVec U i c - fullDispVec U (nextIdx i) c := by
  classical
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hcoord : ∀ j : Fin (n - 1),
      ∑ c₂ : Fin 2, stretchingMatrix n (i, c) (j, c₂) * U.ofLp (j, c₂) =
        ((if i.val = j.val + 1 then (1 : ℝ) else 0) -
          (if i.val = j.val then (1 : ℝ) else 0)) * U.ofLp (j, c) := by
    intro j
    rw [Finset.sum_eq_single c]
    · simp [stretchingMatrix_def]
    · intro c₂ _ hc₂; simp [stretchingMatrix_def, hc₂.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  simp_rw [hcoord, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hfirst :
      ∑ j : Fin (n - 1), (if i.val = j.val + 1 then (1 : ℝ) else 0) * U.ofLp (j, c) =
        fullDispVec U i c := by
    by_cases hi0 : i.val = 0
    · simp [fullDispVec_def, fullDisp_def, hi0]
    · let j₀ : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : i.val = j₀.val + 1 := by dsimp [j₀]; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₀ h), one_mul, fullDispVec_def, fullDisp_def]
        simp only [hi0, ↓reduceDIte]
        rfl
      · intro j _ hne
        have hne_val : i.val ≠ j.val + 1 := by
          intro h; apply hne; exact Fin.ext (by dsimp [j₀]; omega)
        simp [hne_val]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hsecond :
      ∑ j : Fin (n - 1), (if i.val = j.val then (1 : ℝ) else 0) * U.ofLp (j, c) =
        fullDispVec U (nextIdx i) c := by
    have hrot := Fin.coe_finRotate_eq_ite i
    by_cases hlast : i.val + 1 = n
    · have hval0 : (nextIdx i).val = 0 := by rw [nextIdx_def, hrot]; simp [hlast]
      have hzero_sum : ∀ j : Fin (n - 1),
          (if i.val = j.val then (1 : ℝ) else 0) * U.ofLp (j, c) = 0 := by
        intro j; have hne : i.val ≠ j.val := by omega
        simp [hne]
      simp [hzero_sum, fullDispVec_def, fullDisp_def, hval0]
    · have hval : (nextIdx i).val = i.val + 1 := by rw [nextIdx_def, hrot]; simp [hlast]
      let j₀ : Fin (n - 1) := ⟨i.val, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : i.val = j₀.val := rfl
        have hne0 : (nextIdx i).val ≠ 0 := by omega
        have hidx : (⟨(nextIdx i).val - 1, by omega⟩ : Fin (n - 1)) = j₀ :=
          Fin.ext (by dsimp [j₀]; omega)
        simp only [hj₀, ↓reduceIte, one_mul, fullDispVec_def, fullDisp_def, hne0, ↓reduceDIte]
        rw [hidx, toNodalDisp_apply]
      · intro j _ hne
        have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hne_val]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hfirst, hsecond]

/-- Matrix form of the stretching energy:
$J_s(U) = \frac{k}{2} U^T (\Sigma^T \Sigma) U$ for all $n \ge 2$. -/
theorem stretchingEnergy_eq_matrix_form {n : ℕ} (hn : 2 ≤ n) (k : ℝ) (U : DispSpace n) :
    stretchingEnergy n k U = (k / 2) * (U.ofLp ⬝ᵥ (stretchingGram n *ᵥ U.ofLp)) := by
  rw [stretchingGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hgram : (stretchingMatrix n *ᵥ U.ofLp) ⬝ᵥ (stretchingMatrix n *ᵥ U.ofLp) =
      ∑ i : Fin n, ‖fullDispVec U i - fullDispVec U (nextIdx i)‖ ^ 2 := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [stretchingMatrix_mulVec_apply hn, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring
  rw [hgram, stretchingEnergy_def, Finset.sum_add_distrib]
  have hshift :
      ∑ i : Fin n, ‖fullDispVec U i - fullDispVec U (prevIdx i)‖ ^ 2 =
        ∑ i : Fin n, ‖fullDispVec U i - fullDispVec U (nextIdx i)‖ ^ 2 := by
    refine Fintype.sum_equiv (finRotate n).symm _ _ fun i ↦ ?_
    have h2 : nextIdx ((finRotate n).symm i) = i := nextIdx_prevIdx i
    rw [h2, norm_sub_rev]
    rfl
  rw [hshift]
  ring

/-- Injectivity of the discrete-gradient matrix $\Sigma$: $\Sigma U = 0 \iff U = 0$ for
$n \ge 2$. -/
theorem stretchingMatrix_mulVec_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (U : DispSpace n) :
    stretchingMatrix n *ᵥ U.ofLp = 0 ↔ U = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hstep : ∀ i : Fin n, fullDispVec U i = fullDispVec U (nextIdx i) := by
    intro i
    ext c
    have hi := congrFun h (i, c)
    rw [stretchingMatrix_mulVec_apply hn, Pi.zero_apply] at hi
    linarith
  have hzero : ∀ m : ℕ, (hm : m < n) → fullDispVec U ⟨m, hm⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : NeZero n := ⟨by omega⟩
      have h0 : (⟨0, hm⟩ : Fin n) = 0 := rfl
      rw [h0]; exact fullDispVec_zero U
    | succ k ih =>
      intro hkn
      have hk : k < n := by omega
      have hnext : nextIdx ⟨k, hk⟩ = ⟨k + 1, hkn⟩ := by
        apply Fin.ext
        rw [nextIdx_def, Fin.coe_finRotate_eq_ite]
        have hne : k + 1 ≠ n := by omega
        simp [hne]
      rw [← hnext, ← hstep ⟨k, hk⟩, ih hk]
  ext ⟨j, c⟩
  have hj : j.val + 1 < n := by omega
  have hval := congrArg (fun v : PlanarVec ↦ v c) (hzero (j.val + 1) hj)
  have hne0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
  have hfull : fullDispVec U ⟨j.val + 1, hj⟩ c = U.ofLp (j, c) := by
    simp only [fullDispVec_def, fullDisp_def, hne0, ↓reduceDIte, toNodalDisp_apply]
    rfl
  simpa [hfull] using hval

/-- Positive-definiteness of $\Sigma^T \Sigma$ for all $n \ge 2$. -/
theorem posDef_stretchingGram {n : ℕ} (hn : 2 ≤ n) :
    (stretchingGram n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun U hU ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, stretchingGram_def, Matrix.IsSymm,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [stretchingGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hULp : (WithLp.toLp 2 U : DispSpace n) ≠ 0 := fun h0 ↦
      hU (congrArg WithLp.ofLp h0)
    have hne : stretchingMatrix n *ᵥ U ≠ 0 := by
      intro h0
      exact hULp ((stretchingMatrix_mulVec_eq_zero_iff hn (WithLp.toLp 2 U)).mp h0)
    have hpos : 0 < ∑ p : EdgeIndex n, (stretchingMatrix n *ᵥ U) p ^ 2 := by
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
      refine Finset.sum_pos' (fun q _ ↦ sq_nonneg _) ⟨p, Finset.mem_univ p, ?_⟩
      exact sq_pos_of_ne_zero (by simpa using hp)
    simpa [dotProduct, sq] using hpos

/-- Every eigenvalue of $\Sigma^T \Sigma$ is strictly positive ($n \ge 2$). -/
theorem eigenvalues_stretchingGram_pos {n : ℕ} (hn : 2 ≤ n) (i : DispIndex n) :
    0 < (posDef_stretchingGram hn).isHermitian.eigenvalues i :=
  (posDef_stretchingGram hn).eigenvalues_pos i

/-! ### Bending energy and bending matrix $\Theta$ -/

/-- Linearized angle-variation factor at vertex $i \in \mathrm{Fin}\,n$:
$\overrightarrow{P_{i-1} P_i} \cdot \vec{u}_{i+1} +
(\overrightarrow{P_i P_{i+1}} - \overrightarrow{P_{i-1} P_i}) \cdot \vec{u}_i -
\overrightarrow{P_i P_{i+1}} \cdot \vec{u}_{i-1}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bendingRowFactor {n : ℕ} (poly : Polygon PlanarVec n) (U : DispSpace n)
    (i : Fin n) : ℝ :=
  inner ℝ (prevEdgeVec poly i) (fullDispVec U (nextIdx i)) +
    inner ℝ (edgeVec poly i - prevEdgeVec poly i) (fullDispVec U i) -
    inner ℝ (edgeVec poly i) (fullDispVec U (prevIdx i))

/-- Definitional unfolding of `bendingRowFactor`. -/
theorem bendingRowFactor_def {n : ℕ} (poly : Polygon PlanarVec n) (U : DispSpace n)
    (i : Fin n) :
    bendingRowFactor poly U i =
      inner ℝ (prevEdgeVec poly i) (fullDispVec U (nextIdx i)) +
        inner ℝ (edgeVec poly i - prevEdgeVec poly i) (fullDispVec U i) -
        inner ℝ (edgeVec poly i) (fullDispVec U (prevIdx i)) := rfl

/-- Lift a free-vertex index `r : Fin (n - 1)` to vertex index $P_{r+2}$ in `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def freeVertexIdx {n : ℕ} (r : Fin (n - 1)) : Fin n :=
  ⟨r.val + 1, by omega⟩

/-- Definitional unfolding of `freeVertexIdx`. -/
theorem freeVertexIdx_def {n : ℕ} (r : Fin (n - 1)) :
    freeVertexIdx r = ⟨r.val + 1, by omega⟩ := rfl

/-- Total linearized bending energy
$J_b(U) = \frac{\kappa C^2}{2} \sum_{i=2}^n
|\overrightarrow{P_{i-1} P_i} \cdot \vec{u}_{i+1} +
(\overrightarrow{P_i P_{i+1}} - \overrightarrow{P_{i-1} P_i}) \cdot \vec{u}_i -
\overrightarrow{P_i P_{i+1}} \cdot \vec{u}_{i-1}|^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bendingEnergy {n : ℕ} (poly : Polygon PlanarVec n)
    (κ C : ℝ) (U : DispSpace n) : ℝ :=
  (κ * C ^ 2 / 2) * ∑ r : Fin (n - 1), (bendingRowFactor poly U (freeVertexIdx r)) ^ 2

/-- Definitional unfolding of `bendingEnergy`. -/
theorem bendingEnergy_def {n : ℕ} (poly : Polygon PlanarVec n)
    (κ C : ℝ) (U : DispSpace n) :
    bendingEnergy poly κ C U =
      (κ * C ^ 2 / 2) * ∑ r : Fin (n - 1), (bendingRowFactor poly U (freeVertexIdx r)) ^ 2 :=
  rfl

/-- Exact $(n - 1) \times (2n - 2)$ bending matrix $\Theta$ whose row `r` (corresponding to
vertex $P_{r+2}$, $2 \le i \le n$) has:
- diagonal block $(\overrightarrow{P_i P_{i+1}} - \overrightarrow{P_{i-1} P_i})^T$ at column `r`,
- superdiagonal block $+\overrightarrow{P_{i-1} P_i}^T$ at column `r + 1` (when $r + 1 < n - 1$),
- subdiagonal block $-\overrightarrow{P_i P_{i+1}}^T$ at column `r - 1` (when $0 < r$). -/
@[expose, nolint defsWithUnderscore]
def bendingMatrix {n : ℕ} (poly : Polygon PlanarVec n) :
    Matrix (Fin (n - 1)) (DispIndex n) ℝ :=
  Matrix.of fun r (j, c) ↦
    let i := freeVertexIdx r
    (if j.val = r.val then (edgeVec poly i - prevEdgeVec poly i) c else 0) +
    (if j.val = r.val + 1 then prevEdgeVec poly i c else 0) -
    (if j.val + 1 = r.val then edgeVec poly i c else 0)

/-- Definitional unfolding of `bendingMatrix`. -/
theorem bendingMatrix_def {n : ℕ} (poly : Polygon PlanarVec n) :
    bendingMatrix poly =
      Matrix.of fun r (j, c) ↦
        let i := freeVertexIdx r
        (if j.val = r.val then (edgeVec poly i - prevEdgeVec poly i) c else 0) +
        (if j.val = r.val + 1 then prevEdgeVec poly i c else 0) -
        (if j.val + 1 = r.val then edgeVec poly i c else 0) := rfl

/-- Row count of `bendingMatrix` (indexing $i = 2, \dots, n$) is $n - 1$, strictly differing from
the $n \times (2n - 2)$ dimension stated in prose in Section 4 (`ApplAnMs.tex`, line 166) for every
$n \ge 1$. -/
theorem bendingMatrix_rowCard_ne {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin (n - 1)) ≠ n := by
  simp; omega

/-- Gram matrix $\Theta^T \Theta$ associated with the bending energy. -/
@[expose, nolint defsWithUnderscore]
def bendingGram {n : ℕ} (poly : Polygon PlanarVec n) :
    Matrix (DispIndex n) (DispIndex n) ℝ :=
  (bendingMatrix poly)ᵀ * bendingMatrix poly

/-- Definitional unfolding of `bendingGram`. -/
theorem bendingGram_def {n : ℕ} (poly : Polygon PlanarVec n) :
    bendingGram poly = (bendingMatrix poly)ᵀ * bendingMatrix poly := rfl

/-- Action of $\Theta$ on a displacement vector $U$: row `r` equals
`bendingRowFactor poly U (freeVertexIdx r)`. -/
theorem bendingMatrix_mulVec_apply {n : ℕ} (hn : 3 ≤ n) (poly : Polygon PlanarVec n)
    (U : DispSpace n) (r : Fin (n - 1)) :
    (bendingMatrix poly *ᵥ U.ofLp) r =
      bendingRowFactor poly U (freeVertexIdx r) := by
  classical
  set i := freeVertexIdx r
  have hinner : ∀ (v : PlanarVec) (j : Fin (n - 1)),
      ∑ c : Fin 2, v c * U.ofLp (j, c) = inner ℝ v (toNodalDisp U j) := by
    intro v j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, toNodalDisp_apply]
    ring
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hsplit :
      ∑ j : Fin (n - 1), ∑ c : Fin 2, bendingMatrix poly r (j, c) * U.ofLp (j, c) =
        (∑ j : Fin (n - 1),
          (if j.val = r.val then inner ℝ (edgeVec poly i - prevEdgeVec poly i) (toNodalDisp U j)
            else 0)) +
        (∑ j : Fin (n - 1),
          (if j.val = r.val + 1 then inner ℝ (prevEdgeVec poly i) (toNodalDisp U j) else 0)) -
        (∑ j : Fin (n - 1),
          (if j.val + 1 = r.val then inner ℝ (edgeVec poly i) (toNodalDisp U j) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow : ∀ c : Fin 2,
        bendingMatrix poly r (j, c) * U.ofLp (j, c) =
          (if j.val = r.val then (edgeVec poly i - prevEdgeVec poly i) c * U.ofLp (j, c) else 0) +
          (if j.val = r.val + 1 then prevEdgeVec poly i c * U.ofLp (j, c) else 0) -
          (if j.val + 1 = r.val then edgeVec poly i c * U.ofLp (j, c) else 0) := by
      intro c
      simp only [bendingMatrix_def, Matrix.of_apply, i]
      split_ifs <;> ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 :
        ∑ c : Fin 2,
            (if j.val = r.val then (edgeVec poly i - prevEdgeVec poly i) c * U.ofLp (j, c)
              else 0) =
          if j.val = r.val then inner ℝ (edgeVec poly i - prevEdgeVec poly i) (toNodalDisp U j)
          else 0 := by
      split_ifs
      · exact hinner (edgeVec poly i - prevEdgeVec poly i) j
      · simp
    have h2 :
        ∑ c : Fin 2, (if j.val = r.val + 1 then prevEdgeVec poly i c * U.ofLp (j, c) else 0) =
          if j.val = r.val + 1 then inner ℝ (prevEdgeVec poly i) (toNodalDisp U j) else 0 := by
      split_ifs
      · exact hinner (prevEdgeVec poly i) j
      · simp
    have h3 :
        ∑ c : Fin 2, (if j.val + 1 = r.val then edgeVec poly i c * U.ofLp (j, c) else 0) =
          if j.val + 1 = r.val then inner ℝ (edgeVec poly i) (toNodalDisp U j) else 0 := by
      split_ifs
      · exact hinner (edgeVec poly i) j
      · simp
    rw [h1, h2, h3]
  rw [hsplit]
  have hdiag :
      ∑ j : Fin (n - 1),
        (if j.val = r.val then inner ℝ (edgeVec poly i - prevEdgeVec poly i) (toNodalDisp U j)
          else 0) =
        inner ℝ (edgeVec poly i - prevEdgeVec poly i) (fullDispVec U i) := by
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      have hi_disp : fullDispVec U i = toNodalDisp U r := by
        simp only [fullDispVec_def, fullDisp_def, i, freeVertexIdx_def]
        have hne0 : r.val + 1 ≠ 0 := Nat.succ_ne_zero r.val
        simp only [hne0, ↓reduceDIte]
        rfl
      rw [hi_disp]
    · intro j _ hne; simp [Fin.val_ne_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have hsuper :
      ∑ j : Fin (n - 1),
        (if j.val = r.val + 1 then inner ℝ (prevEdgeVec poly i) (toNodalDisp U j) else 0) =
        inner ℝ (prevEdgeVec poly i) (fullDispVec U (nextIdx i)) := by
    have hrot := Fin.coe_finRotate_eq_ite i
    by_cases hlast : r.val + 1 = n - 1
    · have hi_last : i.val + 1 = n := by dsimp [i, freeVertexIdx]; omega
      have hnext0 : (nextIdx i).val = 0 := by rw [nextIdx_def, hrot]; simp [hi_last]
      have hzero : fullDispVec U (nextIdx i) = 0 := by
        simp [fullDispVec_def, fullDisp_def, hnext0]
      rw [hzero, inner_zero_right]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.val ≠ r.val + 1 := by omega
      simp [hne]
    · have hjlt : r.val + 1 < n - 1 := by omega
      let j₀ : Fin (n - 1) := ⟨r.val + 1, hjlt⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [j₀, ↓reduceIte]
        have hi_not_last : i.val + 1 ≠ n := by dsimp [i, freeVertexIdx]; omega
        have hnext_val : (nextIdx i).val = r.val + 2 := by
          rw [nextIdx_def, hrot, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_not_last)]
          dsimp [i, freeVertexIdx]
        have hnext_disp : fullDispVec U (nextIdx i) = toNodalDisp U j₀ := by
          simp only [fullDispVec_def, fullDisp_def]
          have hne0 : (nextIdx i).val ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp [j₀]; omega)
        rw [hnext_disp]
      · intro j _ hne
        have hne_val : j.val ≠ r.val + 1 := fun h ↦ hne (Fin.ext h)
        simp [hne_val]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hsub :
      ∑ j : Fin (n - 1),
        (if j.val + 1 = r.val then inner ℝ (edgeVec poly i) (toNodalDisp U j) else 0) =
        inner ℝ (edgeVec poly i) (fullDispVec U (prevIdx i)) := by
    by_cases hr0 : r.val = 0
    · have : NeZero n := ⟨by omega⟩
      have hprev0 : prevIdx i = 0 := by
        apply (finRotate n).injective
        rw [prevIdx_def, Equiv.apply_symm_apply]
        apply Fin.ext
        rw [Fin.coe_finRotate_eq_ite]
        have hne : (0 : Fin n).val + 1 ≠ n := by simp; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        dsimp [i, freeVertexIdx]; simp [hr0]
      rw [hprev0, fullDispVec_zero, inner_zero_right]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.val + 1 ≠ r.val := by omega
      simp [hne]
    · let j₀ : Fin (n - 1) := ⟨r.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : j₀.val + 1 = r.val := by dsimp [j₀]; omega
        simp only [hj₀, ↓reduceIte]
        have hprev_eq : prevIdx i = ⟨r.val, by omega⟩ := by
          apply (finRotate n).injective
          rw [prevIdx_def, Equiv.apply_symm_apply]
          apply Fin.ext
          rw [Fin.coe_finRotate_eq_ite]
          have hne : r.val + 1 ≠ n := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          rfl
        have hprev_disp : fullDispVec U (prevIdx i) = toNodalDisp U j₀ := by
          rw [hprev_eq]
          simp only [fullDispVec_def, fullDisp_def, hr0, ↓reduceDIte]
          congr 1
        rw [hprev_disp]
      · intro j _ hne
        have hne_val : j.val + 1 ≠ r.val := fun h ↦ hne (Fin.ext (by dsimp [j₀]; omega))
        simp [hne_val]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hdiag, hsuper, hsub, bendingRowFactor_def]
  ring

/-- Matrix form of the linearized bending energy:
$J_b(U) = \frac{\kappa C^2}{2} U^T (\Theta^T \Theta) U$ for all $n \ge 3$. -/
theorem bendingEnergy_eq_matrix_form {n : ℕ} (hn : 3 ≤ n) (poly : Polygon PlanarVec n)
    (κ C : ℝ) (U : DispSpace n) :
    bendingEnergy poly κ C U =
      (κ * C ^ 2 / 2) * (U.ofLp ⬝ᵥ (bendingGram poly *ᵥ U.ofLp)) := by
  rw [bendingGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct,
    bendingEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bendingMatrix_mulVec_apply hn, sq]

/-- Positive-semidefiniteness of $\Theta^T \Theta$. -/
theorem posSemidef_bendingGram {n : ℕ} (poly : Polygon PlanarVec n) :
    (bendingGram poly).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun U ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, bendingGram_def, Matrix.IsSymm,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [bendingGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
    exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _

/-- Every eigenvalue of $\Theta^T \Theta$ is nonnegative. -/
theorem eigenvalues_bendingGram_nonneg {n : ℕ} (poly : Polygon PlanarVec n)
    (i : DispIndex n) :
    0 ≤ (posSemidef_bendingGram poly).isHermitian.eigenvalues i :=
  (posSemidef_bendingGram poly).eigenvalues_nonneg i

/-! ### Sign discrepancy witness: subdiagonal blocks in the printed $\Theta$ -/

/-- The literal $(n - 1) \times (2n - 2)$ matrix $\Theta_{\mathrm{lit}}$ printed in Section 4 of
`arXiv:2112.15340v4` (`ApplAnMs.tex`, lines 168--176), which carries positive subdiagonal blocks
$+\overrightarrow{P_i P_{i+1}}^T$ instead of $-\overrightarrow{P_i P_{i+1}}^T$. -/
@[expose, nolint defsWithUnderscore]
def printedBendingMatrix {n : ℕ} (poly : Polygon PlanarVec n) :
    Matrix (Fin (n - 1)) (DispIndex n) ℝ :=
  Matrix.of fun r (j, c) ↦
    let i := freeVertexIdx r
    (if j.val = r.val then (edgeVec poly i - prevEdgeVec poly i) c else 0) +
    (if j.val = r.val + 1 then prevEdgeVec poly i c else 0) +
    (if j.val + 1 = r.val then edgeVec poly i c else 0)

/-- Definitional unfolding of `printedBendingMatrix`. -/
theorem printedBendingMatrix_def {n : ℕ} (poly : Polygon PlanarVec n) :
    printedBendingMatrix poly =
      Matrix.of fun r (j, c) ↦
        let i := freeVertexIdx r
        (if j.val = r.val then (edgeVec poly i - prevEdgeVec poly i) c else 0) +
        (if j.val = r.val + 1 then prevEdgeVec poly i c else 0) +
        (if j.val + 1 = r.val then edgeVec poly i c else 0) := rfl

/-- Counterexample demonstrating that the literal printed matrix $\Theta_{\mathrm{lit}}$
(with positive subdiagonal blocks $+\overrightarrow{P_i P_{i+1}}^T$) does not satisfy
$J_b(U) = \frac{\kappa C^2}{2} U^T (\Theta_{\mathrm{lit}}^T \Theta_{\mathrm{lit}}) U$:
on the unit regular triangle ($n = 3$, $\ell = 1$, $\kappa = 1$), displacing $P_2$ horizontally by
$(1, 0)$ and $P_3$ vertically by $(0, 1)$ yields strictly different quadratic forms. -/
theorem printedBendingMatrix_discrepancy_counterexample :
    ∃ (U : DispSpace 3),
      bendingEnergy (regularPolygon 3 1) 1 (bendingConst 3 1) U ≠
        (1 * (bendingConst 3 1) ^ 2 / 2) *
          (U.ofLp ⬝ᵥ (((printedBendingMatrix (regularPolygon 3 1))ᵀ *
            printedBendingMatrix (regularPolygon 3 1)) *ᵥ U.ofLp)) := by
  let poly := regularPolygon 3 1
  let U : DispSpace 3 := WithLp.toLp 2 fun p ↦
    if p = (0, 0) then 1 else if p = (1, 1) then 1 else 0
  refine ⟨U, ?_⟩
  have hC_pos : 0 < bendingConst 3 1 := bendingConst_pos (by omega) one_pos
  have hcoef_ne : (1 * (bendingConst 3 1) ^ 2 / 2) ≠ 0 := by positivity
  rw [bendingEnergy_eq_matrix_form (by omega)]
  intro heq
  have hquad :
      U.ofLp ⬝ᵥ (bendingGram poly *ᵥ U.ofLp) =
        U.ofLp ⬝ᵥ (((printedBendingMatrix poly)ᵀ * printedBendingMatrix poly) *ᵥ U.ofLp) :=
    mul_left_cancel₀ hcoef_ne heq
  have hlhs : U.ofLp ⬝ᵥ (bendingGram poly *ᵥ U.ofLp) =
      (bendingMatrix poly *ᵥ U.ofLp) ⬝ᵥ (bendingMatrix poly *ᵥ U.ofLp) := by
    rw [bendingGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hrhs : U.ofLp ⬝ᵥ (((printedBendingMatrix poly)ᵀ * printedBendingMatrix poly) *ᵥ U.ofLp) =
      (printedBendingMatrix poly *ᵥ U.ofLp) ⬝ᵥ (printedBendingMatrix poly *ᵥ U.ofLp) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hlhs, hrhs] at hquad
  have hquad2 :
      (bendingMatrix poly *ᵥ U.ofLp) 0 * (bendingMatrix poly *ᵥ U.ofLp) 0 +
        (bendingMatrix poly *ᵥ U.ofLp) 1 * (bendingMatrix poly *ᵥ U.ofLp) 1 =
      (printedBendingMatrix poly *ᵥ U.ofLp) 0 * (printedBendingMatrix poly *ᵥ U.ofLp) 0 +
        (printedBendingMatrix poly *ᵥ U.ofLp) 1 * (printedBendingMatrix poly *ᵥ U.ofLp) 1 := by
    change ∑ i : Fin 2, (bendingMatrix poly *ᵥ U.ofLp) i *
        (bendingMatrix poly *ᵥ U.ofLp) i =
      ∑ i : Fin 2, (printedBendingMatrix poly *ᵥ U.ofLp) i *
        (printedBendingMatrix poly *ᵥ U.ofLp) i at hquad
    simpa only [Fin.sum_univ_two] using hquad
  have hrow0 : (bendingMatrix poly *ᵥ U.ofLp) 0 =
      (printedBendingMatrix poly *ᵥ U.ofLp) 0 := by
    rw [mulVec, mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun ⟨j, c⟩ _ ↦ ?_
    simp [bendingMatrix_def, printedBendingMatrix_def]
  rw [hrow0] at hquad2
  have hrow1_sq :
      (bendingMatrix poly *ᵥ U.ofLp) 1 * (bendingMatrix poly *ᵥ U.ofLp) 1 =
        (printedBendingMatrix poly *ᵥ U.ofLp) 1 *
          (printedBendingMatrix poly *ᵥ U.ofLp) 1 := by
    linarith
  have he2 := edgeVec_regularPolygon_coords (by omega : 3 ≤ 3) 1 (2 : Fin 3)
  have he1 := edgeVec_regularPolygon_coords (by omega : 3 ≤ 3) 1 (1 : Fin 3)
  have hprev2 : prevEdgeVec poly (2 : Fin 3) = edgeVec poly (1 : Fin 3) := rfl
  have hcos1 : Real.cos (2 * Real.pi * ((1 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) = -1 := by
    rw [show (2 * Real.pi * ((1 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) = Real.pi by
      norm_num; ring, Real.cos_pi]
  have hsin1 : Real.sin (2 * Real.pi * ((1 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) = 0 := by
    rw [show (2 * Real.pi * ((1 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) = Real.pi by
      norm_num; ring, Real.sin_pi]
  have hcos2 :
      Real.cos (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) = 1 / 2 := by
    rw [show (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) =
        2 * Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hsin2 :
      Real.sin (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ)) =
        -(Real.sqrt 3 / 2) := by
    rw [show (2 * Real.pi * ((2 : Fin 3) : ℕ) / (3 : ℕ) + Real.pi / (3 : ℕ) : ℝ) =
        2 * Real.pi - Real.pi / 3 by norm_num; ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have h2_0 : edgeVec poly (2 : Fin 3) 0 = 1 / 2 := by rw [he2.1, hcos2, one_mul]
  have h2_1 : edgeVec poly (2 : Fin 3) 1 = -(Real.sqrt 3 / 2) := by rw [he2.2, hsin2, one_mul]
  have h1_1 : prevEdgeVec poly (2 : Fin 3) 1 = 0 := by rw [hprev2, he1.2, hsin1, mul_zero]
  have h1_1' : poly (2 : Fin 3) 1 - poly (prevIdx (2 : Fin 3)) 1 = 0 := by
    simpa [prevEdgeVec_eq] using h1_1
  have hbm1 : (bendingMatrix poly *ᵥ U.ofLp) 1 = -(Real.sqrt 3 / 2) - 1 / 2 := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, bendingMatrix_def, Matrix.of_apply, U, freeVertexIdx_def]
    simp [PiLp.sub_apply, h2_0, h2_1]
    linarith [h1_1']
  have hpm1 : (printedBendingMatrix poly *ᵥ U.ofLp) 1 = -(Real.sqrt 3 / 2) + 1 / 2 := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, printedBendingMatrix_def, Matrix.of_apply, U, freeVertexIdx_def]
    simp [PiLp.sub_apply, h2_0, h2_1]
    linarith [h1_1']
  rw [hbm1, hpm1] at hrow1_sq
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-! ### Total elastic energy matrix and strict convexity -/

/-- Total stiffness matrix $A = k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def totalEnergyMatrix {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) : Matrix (DispIndex n) (DispIndex n) ℝ :=
  k • stretchingGram n + (κ * C ^ 2) • bendingGram poly

/-- Definitional unfolding of `totalEnergyMatrix`. -/
theorem totalEnergyMatrix_def {n : ℕ} (poly : Polygon PlanarVec n) (k κ C : ℝ) :
    totalEnergyMatrix poly k κ C =
      k • stretchingGram n + (κ * C ^ 2) • bendingGram poly := rfl

/-- Total elastic energy $J(U) = \frac{1}{2} U^T A U$ associated with the Euclidean displacement
vector $U \in \mathbb{R}^{2n-2}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def totalEnergy {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (U : DispSpace n) : ℝ :=
  (1 / 2) * (U.ofLp ⬝ᵥ (totalEnergyMatrix poly k κ C *ᵥ U.ofLp))

/-- Definitional unfolding of `totalEnergy`. -/
theorem totalEnergy_def {n : ℕ} (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (U : DispSpace n) :
    totalEnergy poly k κ C U =
      (1 / 2) * (U.ofLp ⬝ᵥ (totalEnergyMatrix poly k κ C *ᵥ U.ofLp)) := rfl

/-- Decomposition $J(U) = J_s(U) + J_b(U)$ of the total elastic energy ($n \ge 3$). -/
theorem totalEnergy_eq_add {n : ℕ} (hn : 3 ≤ n) (poly : Polygon PlanarVec n)
    (k κ C : ℝ) (U : DispSpace n) :
    totalEnergy poly k κ C U =
      stretchingEnergy n k U + bendingEnergy poly κ C U := by
  rw [totalEnergy_def, totalEnergyMatrix_def, stretchingEnergy_eq_matrix_form (by omega),
    bendingEnergy_eq_matrix_form hn, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Symmetry of the total stiffness matrix $A = k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta$. -/
theorem isSymm_totalEnergyMatrix {n : ℕ} (hn : 2 ≤ n) (poly : Polygon PlanarVec n) (k κ C : ℝ) :
    (totalEnergyMatrix poly k κ C).IsSymm := by
  rw [totalEnergyMatrix_def]
  have hs : (stretchingGram n).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (posDef_stretchingGram hn).isHermitian
  have hb : (bendingGram poly).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (posSemidef_bendingGram poly).isHermitian
  exact (hs.smul k).add (hb.smul (κ * C ^ 2))

/-- Positive-definiteness of the total energy matrix
$A = k \Sigma^T \Sigma + \kappa C^2 \Theta^T \Theta$ for all $n \ge 2$, $k > 0$, and
$\kappa \ge 0$ (in particular $\kappa > 0$). -/
theorem posDef_totalEnergyMatrix {n : ℕ} (hn : 2 ≤ n) (poly : Polygon PlanarVec n)
    {k κ : ℝ} (hk : 0 < k) (hκ : 0 ≤ κ) (C : ℝ) :
    (totalEnergyMatrix poly k κ C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_totalEnergyMatrix hn poly k κ C), fun U hU ↦ ?_⟩
  rw [star_trivial, totalEnergyMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hs : 0 < U ⬝ᵥ (stretchingGram n *ᵥ U) := (posDef_stretchingGram hn).dotProduct_mulVec_pos hU
  have hb : 0 ≤ U ⬝ᵥ (bendingGram poly *ᵥ U) :=
    (posSemidef_bendingGram poly).dotProduct_mulVec_nonneg U
  have h1 : 0 < k * (U ⬝ᵥ (stretchingGram n *ᵥ U)) := mul_pos hk hs
  have h2 : 0 ≤ (κ * C ^ 2) * (U ⬝ᵥ (bendingGram poly *ᵥ U)) :=
    mul_nonneg (mul_nonneg hκ (sq_nonneg C)) hb
  linarith

/-- Strict convexity of the total elastic energy $J(U)$ on any convex subset
$S \subseteq \mathbb{R}^{2n-2}$ (and in particular on all of `DispSpace n`) when
$n \ge 2$, $k > 0$, $\kappa \ge 0$. -/
theorem strictConvexOn_totalEnergy {n : ℕ} (hn : 2 ≤ n) (poly : Polygon PlanarVec n)
    {k κ : ℝ} (hk : 0 < k) (hκ : 0 ≤ κ) (C : ℝ) {S : Set (DispSpace n)}
    (hS : Convex ℝ S) :
    StrictConvexOn ℝ S (totalEnergy poly k κ C) := by
  have hA : (totalEnergyMatrix poly k κ C).PosDef :=
    posDef_totalEnergyMatrix hn poly hk hκ C
  have hsymm : (totalEnergyMatrix poly k κ C).IsSymm :=
    isSymm_totalEnergyMatrix hn poly k κ C
  refine ⟨hS, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set A := totalEnergyMatrix poly k κ C
  have hdiff : y.ofLp - x.ofLp ≠ 0 :=
    fun h0 ↦ hxy.symm (WithLp.ofLp_injective 2 (sub_eq_zero.mp h0))
  have hqpos : 0 < (y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ (y.ofLp - x.ofLp)) := hA.dotProduct_mulVec_pos hdiff
  have hsymm_dot : ∀ u v : DispIndex n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  have hcomb : (a • x + b • y).ofLp = x.ofLp + b • (y.ofLp - x.ofLp) := by
    ext p
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha']; ring
  have hexp :
      a * totalEnergy poly k κ C x + b * totalEnergy poly k κ C y -
          totalEnergy poly k κ C (a • x + b • y) =
        (1 / 2) * (a * b) * ((y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ (y.ofLp - x.ofLp))) := by
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    simp only [totalEnergy_def]
    have hqy : y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) =
        x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) + 2 * ((y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp)) +
          (y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ (y.ofLp - x.ofLp)) := by
      have hy : y.ofLp = x.ofLp + (y.ofLp - x.ofLp) := (add_sub_cancel x.ofLp y.ofLp).symm
      conv_lhs => rw [hy]
      simp only [mulVec_add, add_dotProduct, dotProduct_add]
      rw [hsymm_dot x.ofLp (y.ofLp - x.ofLp)]
      ring
    have hqcomb : (a • x + b • y).ofLp ⬝ᵥ (A *ᵥ (a • x + b • y).ofLp) =
        x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) + 2 * b * ((y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp)) +
          b ^ 2 * ((y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ (y.ofLp - x.ofLp))) := by
      rw [hcomb, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        hsymm_dot x.ofLp (y.ofLp - x.ofLp)]
      simp only [smul_eq_mul]
      ring
    change a * (1 / 2 * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))) + b * (1 / 2 * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp))) -
        1 / 2 * ((a • x + b • y).ofLp ⬝ᵥ (A *ᵥ (a • x + b • y).ofLp)) =
      1 / 2 * (a * b) * ((y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ (y.ofLp - x.ofLp)))
    rw [hqy, hqcomb, ha']
    ring
  have hpos : 0 < (1 / 2) * (a * b) * ((y.ofLp - x.ofLp) ⬝ᵥ (A *ᵥ (y.ofLp - x.ofLp))) := by
    positivity
  simp only [smul_eq_mul]
  linarith

end Papers.arxiv_2112_15340
