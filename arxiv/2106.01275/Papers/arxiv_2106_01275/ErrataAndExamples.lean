module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01275.CliqueFormulas
public import Papers.arxiv_2106_01275.ExperimentalMetrics

/-!
# Formalization Notes Counterexamples, $32^3 \times 64$ Benchmarks, and Joint Laplacian Non-Vacuity

This module provides compiling counterexamples on genuine mathematical carriers for every
mathematical discrepancy in `arXiv:2106.01275v2`, formal verification of the $32^3 \times 64$
Lattice QCD tile-size and color-count benchmark tables, and a joint intended-domain non-vacuity
verification on a concrete 2D shifted toroidal Laplacian:

- **Erratum 1 (`Sections/Introduction.tex`, ``, line 16)**:
  - `erratum_hutchinsonVar_diag_entry`: a $2 \times 2$ real symmetric invertible matrix $A$ where
    subtracting $\sum_i (A_{i,i})^2$ instead of $\sum_i ((A^{-1})_{i,i})^2$ yields
    $-124/9 \ne 4/9 = \mathrm{Var}(z^T A^{-1} z)$.
  - `erratum_hutchinsonVar_nonsymm_perm`: a $3$-site 1D toroidal displacement permutation
    $M = P_1 A^{-1}$ ($A = I_3$, $p = 1$) where non-symmetry makes
    $\mathrm{Var}(z^T M z) = 3 \ne 6 = 2(\|M\|_F^2 - \sum_x M_{x,x}^2)$.
- **Erratum 2 (`Sections/Background.tex`, Section 2.1, line 17)**:
  - `erratum_neumann_norm_condition`: the $2 \times 2$ matrix $A = -\frac{1}{2} I_2$ is
    nonsingular and satisfies $\|A\|_2 = \frac{1}{2} < 1$, yet $\|(I - A)^k\|_2 = (3/2)^k$ so
    $\sum_{k=0}^\infty (I - A)^k$ diverges.
- **Erratum 3 (`Sections/Probing_w_Displacements.tex`, ``, ``,
  line 240)**:
  - `erratum_oddC_printed_strict_ineq`: proves both at $(d, p, k) = (2, 1, 2)$ ($\beta = 0$) and
    at Figure 5c's parameters (``, ``,
    `Graphics/Cliquek7p4.pdf`, $(d, p, k) = (3, 4, 7)$, $\alpha = 5, \beta = 1$) that the printed
    strict bound $1 \le x_2 < \beta + 1$ omits valid clique vertices ($v = (1, 1)$ and
    $w = (1, 2, 0)$) and violates $|C'| = |C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$.
- **Erratum 4 (`Algorithms/RecursiveAlg.tex`, ``, lines 10–31)**:
  - `erratum_algRecMin_printed`: `recMinColorsPrinted` returns `3` at $(d, p, k) = (1, 1, 3)$
    (true lower bound `5`) and `5` at $(d, p, k) = (2, 2, 4)$ (true lower bound `17`).
- **Erratum 5 (`Tables/ActualColsTab.tex`, ``, lines 7 & 13)**:
  - `erratum_actualColsTab_lowerBounds`: verifies that at $(p, k) = (6, 1)$ and $(p, k) = (3, 7)$
    the printed lower bounds (`4` and `192`) disagree with `dispColorLowerBound 4 p k` (`3` and
    `191`), while all other 88 cells match and all 90 cells satisfy
    `dispColorLowerBound 4 p k ≤ actualColsPrinted p k`.
- **$32^3 \times 64$ Lattice QCD Benchmarks & Joint Toroidal Laplacian Non-Vacuity**:
  - `lqcdTileDim_matches_tileSizesTab`, `lqcdLattice_colorable_from_tile`, and
    `lqcdGreedy_colorable_example`.
  - `shiftedTorusLaplacian_joint_nonvacuity`: joint instantiation of symmetry, non-diagonality,
    nearest-neighbor sparsity, $\|I - A\|_2 < 1$, invertibility, permuted Neumann convergence,
    exact displaced trace recovery, main-diagonal annihilation, shell nonemptiness, and zero
    uncleared neighbors on $\mathbb{Z}_8 \times \mathbb{Z}_8$.

## Main declarations

- `Papers.arxiv_2106_01275.erratum_hutchinsonVar_diag_entry`,
  `Papers.arxiv_2106_01275.erratum_hutchinsonVar_nonsymm_perm`,
  `Papers.arxiv_2106_01275.erratum_neumann_norm_condition`,
  `Papers.arxiv_2106_01275.erratum_oddC_printed_strict_ineq`,
  `Papers.arxiv_2106_01275.erratum_algRecMin_printed`,
  `Papers.arxiv_2106_01275.erratum_actualColsTab_lowerBounds`
- `Papers.arxiv_2106_01275.lqcdLatticeDims`,
  `Papers.arxiv_2106_01275.lqcdTileDim_matches_tileSizesTab`,
  `Papers.arxiv_2106_01275.lqcdLattice_colorable_from_tile`,
  `Papers.arxiv_2106_01275.lqcdGreedy_colorable_example`
- `Papers.arxiv_2106_01275.torus2DShiftedLaplacian`,
  `Papers.arxiv_2106_01275.shiftedTorusLaplacian_joint_nonvacuity`

## Source correspondence

- `Sections/Introduction.tex`: `` (line 16).
- `Sections/Background.tex`: Section 2.1 (line 17).
- `Sections/Probing_w_Displacements.tex`: ``
  (lines 235–249), Figure 5c (``, ``,
  `Graphics/Cliquek7p4.pdf`, lines 211–233).
- `Algorithms/RecursiveAlg.tex`: `` (lines 10–31).
- `Tables/ActualColsTab.tex` (``, lines 7 &
  13), `Tables/TileSizesTab.tex` (``, lines 1–20).

## Formalization Notes

See `README.md#formalization-notes` for full documentation of Errata 1–5.
-/

public section

open scoped Matrix
open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2106_01275

section FrobeniusCounterexamples

open scoped Matrix.Norms.Frobenius

/-- Counterexample showing that for the $2 \times 2$ real symmetric positive-definite matrix
$A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, the expression
$2(\|A^{-1}\|_F^2 - \sum_i A_{i,i}^2) = -124/9$ disagrees with the exact Hutchinson variance
$\mathrm{Var}(z^T A^{-1} z) = 4/9$. -/
theorem erratum_hutchinsonVar_diag_entry :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    A.IsSymm ∧ IsUnit A.det ∧
      hutchinsonVariance A⁻¹ ≠ 2 * (‖A⁻¹‖ ^ 2 - ∑ i : Fin 2, (A i i) ^ 2) := by
  intro A
  have hsymm : A.IsSymm := by
    ext i j
    simp [A, eq_comm]
  let Ainv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 / 3 else -1 / 3
  have hmul : A * Ainv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨Ainv.det, by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  have hinv : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hmul
  have hvar : hutchinsonVariance A⁻¹ = 4 / 9 := by
    rw [hinv, hutchinsonVariance_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Ainv, Matrix.of_apply]
    norm_num
  have hprinted : 2 * (‖A⁻¹‖ ^ 2 - ∑ i : Fin 2, (A i i) ^ 2) = -124 / 9 := by
    rw [hinv, frobenius_norm_sq_real, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A, Ainv, Matrix.of_apply]
    norm_num
  refine ⟨hsymm, hdet, ?_⟩
  rw [hvar, hprinted]
  norm_num

/-- Counterexample showing that for the non-symmetric displacement matrix $M = P_1 A^{-1}$ on the
$3$-site 1D torus ($D = [3]$, $A = I_3$, $p = 1$), $\mathrm{Var}(z^T M z) = 3$ whereas
$2(\|M\|_F^2 - \sum_x M_{x,x}^2) = 6$. -/
theorem erratum_hutchinsonVar_nonsymm_perm :
    let D : Fin 1 → ℕ := fun _ ↦ 3
    let p : Fin 1 → ZMod 3 := fun _ ↦ 1
    let A : Matrix ((i : Fin 1) → ZMod (D i)) ((i : Fin 1) → ZMod (D i)) ℝ := 1
    let M : Matrix ((i : Fin 1) → ZMod (D i)) ((i : Fin 1) → ZMod (D i)) ℝ :=
      torusShiftMatrix D ℝ p * A⁻¹
    p ≠ 0 ∧
      hutchinsonVariance M ≠ 2 * (‖M‖ ^ 2 - ∑ x, (M x x) ^ 2) := by
  intro D p A M
  have hp : p ≠ 0 := fun h ↦ by
    have h0 : (1 : ZMod 3) = 0 := congrFun h 0
    revert h0; decide
  have hM : M = torusShiftMatrix D ℝ p := by
    simp [M, A]
  let e : (Fin 1 → ZMod 3) ≃ Fin 3 :=
    { toFun := fun x ↦ ⟨(x 0).val, ZMod.val_lt (x 0)⟩
      invFun := fun k _ ↦ (k.val : ZMod 3)
      left_inv := fun x ↦ by
        ext i; obtain rfl : i = 0 := Fin.ext (by omega); simp
      right_inv := fun k ↦ by ext; simp [Nat.mod_eq_of_lt k.isLt] }
  have hMe : ∀ x y : Fin 1 → ZMod 3,
      M x y = if (e y).val = ((e x).val + 1) % 3 then (1 : ℝ) else 0 := by
    intro x y
    rw [hM, torusShiftMatrix_apply]
    have hp0 : (p 0).val = 1 := rfl
    have hiff : y = x + p ↔ (e y).val = ((e x).val + 1) % 3 := by
      rw [funext_iff]
      constructor
      · intro h
        have h0 := congrArg ZMod.val (h 0)
        simpa [e, ZMod.val_add, hp0] using h0
      · intro h i
        obtain rfl : i = 0 := Fin.ext (by omega)
        apply ZMod.val_injective
        simpa [e, ZMod.val_add, hp0, Nat.mod_eq_of_lt (ZMod.val_lt (y 0))] using h
    by_cases hyx : y = x + p
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hyx h),
        ite_eq_left_iff.2 (fun h ↦ absurd (hiff.1 hyx) h)]
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hyx),
        ite_eq_right_iff.2 (fun h ↦ absurd (hiff.2 h) hyx)]
  have hvar_eq : hutchinsonVariance M =
      ∑ i : Fin 3, ∑ j : Fin 3, if i = j then (0 : ℝ) else
        (if j.val = (i.val + 1) % 3 then (1 : ℝ) else 0) ^ 2 +
        (if j.val = (i.val + 1) % 3 then (1 : ℝ) else 0) *
          (if i.val = (j.val + 1) % 3 then (1 : ℝ) else 0) := by
    rw [hutchinsonVariance_def]
    refine Fintype.sum_equiv e _ _ fun x ↦ Fintype.sum_equiv e _ _ fun y ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hexy : e x ≠ e y := e.injective.ne hxy
      simp [hxy, hexy, hMe]
  have hvar : hutchinsonVariance M = 3 := by
    rw [hvar_eq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    norm_num
  have hfrob_eq : ‖M‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (if j.val = (i.val + 1) % 3 then (1 : ℝ) else 0) ^ 2 := by
    rw [frobenius_norm_sq_real]
    refine Fintype.sum_equiv e _ _ fun x ↦ Fintype.sum_equiv e _ _ fun y ↦ ?_
    rw [hMe x y]
  have hfrob : ‖M‖ ^ 2 = 3 := by
    rw [hfrob_eq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    norm_num
  have hdiag : (∑ x : Fin 1 → ZMod 3, (M x x) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hMe]
    have hne : (e x).val ≠ ((e x).val + 1) % 3 := by omega
    simp [hne]
  refine ⟨hp, ?_⟩
  rw [hvar, hfrob, hdiag]
  norm_num

end FrobeniusCounterexamples

section NeumannCounterexample

open scoped Matrix.Norms.L2Operator

/-- Counterexample showing that the $2 \times 2$ matrix $A = -\frac{1}{2} I_2$ is nonsingular and
satisfies $\|A\|_2 = \frac{1}{2} < 1$, yet $\|(I - A)^k\|_2 = (3/2)^k \ge 1$ so the Neumann series
$\sum_{k=0}^\infty (I - A)^k$ diverges. -/
theorem erratum_neumann_norm_condition :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ -(2 : ℝ)⁻¹
    IsUnit A.det ∧ ‖A‖ < 1 ∧ ¬ Summable (fun k : ℕ ↦ (1 - A) ^ k) := by
  intro A
  have hdet : IsUnit A.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hnorm : ‖A‖ < 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    have hpi : ‖(fun _ : Fin 2 ↦ -(2 : ℝ)⁻¹)‖ = (2 : ℝ)⁻¹ := by
      refine le_antisymm (pi_norm_le_iff_of_nonneg (by norm_num) |>.2 fun _ ↦ by norm_num) ?_
      have h0 := norm_le_pi_norm (fun _ : Fin 2 ↦ -(2 : ℝ)⁻¹) 0
      simpa only [Real.norm_eq_abs, abs_neg, abs_inv, Nat.abs_ofNat] using h0
    rw [hpi]
    norm_num
  refine ⟨hdet, hnorm, ?_⟩
  intro hsum
  have ht := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (1 / 2) (by norm_num)
  have hle := hN N le_rfl
  rw [dist_zero_right] at hle
  have hpow : (1 - A) ^ N = Matrix.diagonal fun _ ↦ (3 / 2 : ℝ) ^ N := by
    have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - A = Matrix.diagonal fun _ ↦ (3 / 2 : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    rw [hsub, Matrix.diagonal_pow]
    rfl
  have hnorm_pow : ‖(1 - A) ^ N‖ = (3 / 2 : ℝ) ^ N := by
    rw [hpow, Matrix.l2_opNorm_diagonal]
    have hnn : 0 ≤ (3 / 2 : ℝ) ^ N := by positivity
    refine le_antisymm
      (pi_norm_le_iff_of_nonneg hnn |>.2 fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hnn]) ?_
    have h0 := norm_le_pi_norm (fun _ : Fin 2 ↦ (3 / 2 : ℝ) ^ N) 0
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn] at h0
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  linarith

end NeumannCounterexample

section CombinatorialAndTableErrata

/-- Counterexamples for the strict upper bound $1 \le x_2 < \beta + 1$ in `oddCliqueTPrinted`:
1. At $(d, p, k) = (2, 1, 2)$ ($\alpha = 1, \beta = 0$), the strict inequality forces
   $T_{\mathrm{printed}} = \emptyset$ and $|S| + |T_{\mathrm{printed}}| = 1 < 3 = |C(1, 1, 0)|$,
   whereas $v = (1, 1)$ belongs to `oddCliqueT` and forms a clique with `oddClique 2 _ 1 2`.
2. At $(d, p, k) = (3, 4, 7)$ ($\alpha = 5, \beta = 1$), the vertex $w = (1, 2, 0)$ ($x_2 = 2$) is
   excluded by `oddCliqueTPrinted`, making `oddCliquePrinted` strictly smaller than
   $|C(3, 5, 1)| + |C(2, 5, 1)|$. -/
theorem erratum_oddC_printed_strict_ineq :
    let hd2 : 0 < 2 := by decide
    let hd3 : 0 < 3 := by decide
    let v : Fin 2 → ℤ := ![1, 1]
    let w : Fin 3 → ℤ := ![1, 2, 0]
    (oddCliqueTPrinted 2 hd2 1 1 0).card + (oddCliqueS 2 hd2 1 1 0).card <
      (evenClique 1 1 0).card ∧
    v ∉ oddCliqueTPrinted 2 hd2 1 1 0 ∧
    v ∈ oddCliqueT 2 hd2 1 1 0 ∧
    (∀ y ∈ oddClique 2 hd2 1 2, v ∈ dispNeighborhood y (dispAxisVec 2 hd2 1) 2) ∧
    w ∉ oddCliqueTPrinted 3 hd3 4 5 1 ∧
    w ∈ oddCliqueT 3 hd3 4 5 1 ∧
    (oddCliquePrinted 3 hd3 4 7).card <
      (evenClique 3 5 1).card + (evenClique 2 5 1).card := by
  intro hd2 hd3 v w
  have hTprint : (oddCliqueTPrinted 2 hd2 1 1 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [oddCliqueTPrinted_def, Finset.mem_filter] at hx
    omega
  have hS : (oddCliqueS 2 hd2 1 1 0).card = 1 := by
    have h1 : oddCliqueS 2 hd2 1 1 0 = {intAxisPoint 2 ⟨0, hd2⟩ 2} := by
      ext x
      rw [mem_oddCliqueS hd2, Finset.mem_singleton, intL1Norm_eq_natAbs_add_tailL1Norm hd2]
      have hsec : (secondCoord 2 x).natAbs = tailL1Norm x := by
        rw [secondCoord_of_one_lt (by decide), tailL1Norm_def, Fin.sum_univ_two]
        simp
      constructor
      · intro hx
        have htail0 : tailL1Norm x = 0 := by omega
        ext i
        fin_cases i
        · simp only [intAxisPoint_apply, ↓reduceIte]; omega
        · have h1 : (x 1).natAbs = 0 := by
            rw [tailL1Norm_def, Fin.sum_univ_two] at htail0
            simpa using htail0
          simp only [intAxisPoint_apply]
          exact Int.natAbs_eq_zero.1 h1
      · rintro rfl
        have hnorm : intL1Norm (intAxisPoint 2 ⟨0, hd2⟩ 2) = 2 := by simp
        have htail : tailL1Norm (intAxisPoint 2 ⟨0, hd2⟩ 2) = 0 := by
          rw [tailL1Norm_def, Fin.sum_univ_two]; simp
        rw [intL1Norm_eq_natAbs_add_tailL1Norm hd2] at hnorm
        simp only [intAxisPoint_apply, ↓reduceIte]
        rw [hsec, htail]
        omega
    rw [h1, Finset.card_singleton]
  have hC1 : ((evenClique 1 1 0).card : ℤ) = 3 := by simpa using card_evenClique_one 1 0
  have hv_not : v ∉ oddCliqueTPrinted 2 hd2 1 1 0 := by
    intro h
    simp only [oddCliqueTPrinted_def, Finset.mem_filter,
      secondCoord_of_one_lt (by decide : 1 < 2)] at h
    omega
  have hv_mem : v ∈ oddCliqueT 2 hd2 1 1 0 := by
    rw [mem_oddCliqueT hd2 (by decide : 1 + 0 = 1)]
    have htail : tailL1Norm v = 1 := by
      rw [tailL1Norm_def, Fin.sum_univ_two]; simp [v]
    simp [v, htail]
  have hv_clique :
      ∀ y ∈ oddClique 2 hd2 1 2, v ∈ dispNeighborhood y (dispAxisVec 2 hd2 1) 2 := by
    have hv_odd : v ∈ oddClique 2 hd2 1 2 := by
      rw [oddClique_def, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inr hv_mem)
    exact fun y hy ↦ oddClique_isClique hd2 (by decide : 1 < 2) (by decide : Odd (2 + 1))
      v hv_odd y hy
  have hw_not : w ∉ oddCliqueTPrinted 3 hd3 4 5 1 := by
    intro h
    simp only [oddCliqueTPrinted_def, Finset.mem_filter,
      secondCoord_of_one_lt (by decide : 1 < 3)] at h
    have hw1 : w ⟨1, by decide⟩ = 2 := rfl
    omega
  have hw_mem : w ∈ oddCliqueT 3 hd3 4 5 1 := by
    rw [mem_oddCliqueT hd3 (by decide : 4 + 1 = 5)]
    have htail : tailL1Norm w = 2 := by
      rw [tailL1Norm_def, Fin.sum_univ_three]
      simp [w]
    simp [w, htail]
  have hw_not_printed : w ∉ oddCliquePrinted 3 hd3 4 7 := by
    intro h
    rw [oddCliquePrinted_def, Finset.mem_union, Finset.mem_union] at h
    have htail : tailL1Norm w = 2 := by
      rw [tailL1Norm_def, Fin.sum_univ_three]; simp [w]
    rcases h with (hC | hT) | hS3
    · rw [mem_evenClique] at hC; change _ ∧ tailL1Norm w ≤ 1 at hC; omega
    · exact hw_not hT
    · rw [mem_oddCliqueS hd3] at hS3
      have hw0 : w ⟨0, hd3⟩ = 1 := rfl
      have hlo : (4 : ℤ) + 1 ≤ w ⟨0, hd3⟩ := hS3.1
      omega
  have hw_odd : w ∈ oddClique 3 hd3 4 7 := by
    rw [oddClique_def, Finset.mem_union, Finset.mem_union]
    exact Or.inl (Or.inr hw_mem)
  have hssub : oddCliquePrinted 3 hd3 4 7 ⊂ oddClique 3 hd3 4 7 := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu ↦ ?_, fun heq ↦ hw_not_printed (heq ▸ hw_odd)⟩
    rw [oddCliquePrinted_def, Finset.mem_union, Finset.mem_union] at hu
    rw [oddClique_def, Finset.mem_union, Finset.mem_union]
    rcases hu with (huC | huT) | huS
    · exact Or.inl (Or.inl huC)
    · exact Or.inl (Or.inr (oddCliqueTPrinted_subset_oddCliqueT 3 hd3 4 5 1 huT))
    · exact Or.inr huS
  have hcard3 : (oddCliquePrinted 3 hd3 4 7).card <
      (evenClique 3 5 1).card + (evenClique 2 5 1).card := by
    have hlt := Finset.card_lt_card hssub
    have heq := card_oddClique hd3 (by decide : 4 < 7) (by decide : Odd (7 + 4))
    simpa using hlt.trans_eq heq
  exact ⟨by omega, hv_not, hv_mem, hv_clique, hw_not, hw_mem, hcard3⟩

/-- Counterexample for `recMinColorsPrinted`: using $\lfloor \frac{k-p}{2} \rfloor - s$ instead of
$\alpha - s = \lfloor \frac{k+p}{2} \rfloor - s$ and omitting $|C(d - 1, \alpha, \beta)|$ when
$k + p$ is odd returns `3` at $(d, p, k) = (1, 1, 3)$ (true lower bound `5`) and `5` at
$(d, p, k) = (2, 2, 4)$ (true lower bound `17`). -/
theorem erratum_algRecMin_printed :
    recMinColorsPrinted 3 1 0 1 0 = 3 ∧
      dispColorLowerBound 1 1 3 = 5 ∧
      recMinColorsPrinted 3 1 0 1 0 < dispChromaticNum 1 (by decide) 1 3 ∧
    recMinColorsPrinted 4 2 0 2 0 = 5 ∧
      dispColorLowerBound 2 2 4 = 17 ∧
      recMinColorsPrinted 4 2 0 2 0 < dispChromaticNum 2 (by decide) 2 4 := by
  have h1 : recMinColorsPrinted 3 1 0 1 0 = 3 := by decide
  have hlb1 : dispColorLowerBound 1 1 3 = 5 := by
    rw [← recMinColorsRepaired_eq_dispColorLowerBound]
    decide
  have hchr1 : 5 ≤ dispChromaticNum 1 (by decide) 1 3 := by
    simpa [hlb1] using dispColorLowerBound_le_dispChromaticNum (by decide : 0 < 1) 1 3
  have h2 : recMinColorsPrinted 4 2 0 2 0 = 5 := by decide
  have hlb2 : dispColorLowerBound 2 2 4 = 17 := by
    rw [← recMinColorsRepaired_eq_dispColorLowerBound]
    decide
  have hchr2 : 17 ≤ dispChromaticNum 2 (by decide) 2 4 := by
    simpa [hlb2] using dispColorLowerBound_le_dispChromaticNum (by decide : 0 < 2) 2 4
  exact ⟨h1, hlb1, by omega, h2, hlb2, by omega⟩

/-- Tabulated theoretical lower-bound entries (second number in each cell) on $d = 4$ for
$p \in \{0,\dots,8\}$ and $k \in \{1,\dots,10\}$. -/
@[expose]
def lowerBoundPrinted : ℕ → ℕ → ℕ
  | 0, 1 => 2 | 1, 1 => 3 | 2, 1 => 4 | 3, 1 => 3 | 4, 1 => 3
  | 5, 1 => 3 | 6, 1 => 4 | 7, 1 => 3 | 8, 1 => 3
  | 0, 2 => 9 | 1, 2 => 6 | 2, 2 => 5 | 3, 2 => 6 | 4, 2 => 4
  | 5, 2 => 4 | 6, 2 => 3 | 7, 2 => 3 | 8, 2 => 3
  | 0, 3 => 16 | 1, 3 => 23 | 2, 3 => 10 | 3, 3 => 7 | 4, 3 => 8
  | 5, 3 => 5 | 6, 3 => 4 | 7, 3 => 4 | 8, 3 => 4
  | 0, 4 => 41 | 1, 4 => 40 | 2, 4 => 37 | 3, 4 => 14 | 4, 4 => 9
  | 5, 4 => 10 | 6, 4 => 6 | 7, 4 => 5 | 8, 4 => 4
  | 0, 5 => 66 | 1, 5 => 91 | 2, 5 => 64 | 3, 5 => 51 | 4, 5 => 18
  | 5, 5 => 11 | 6, 5 => 12 | 7, 5 => 7 | 8, 5 => 6
  | 0, 6 => 129 | 1, 6 => 142 | 2, 6 => 141 | 3, 6 => 88 | 4, 6 => 65
  | 5, 6 => 22 | 6, 6 => 13 | 7, 6 => 14 | 8, 6 => 8
  | 0, 7 => 192 | 1, 7 => 255 | 2, 7 => 218 | 3, 7 => 192 | 4, 7 => 112
  | 5, 7 => 79 | 6, 7 => 26 | 7, 7 => 15 | 8, 7 => 16
  | 0, 8 => 321 | 1, 8 => 368 | 2, 8 => 381 | 3, 8 => 294 | 4, 8 => 241
  | 5, 8 => 136 | 6, 8 => 93 | 7, 8 => 30 | 8, 8 => 17
  | 0, 9 => 450 | 1, 9 => 579 | 2, 9 => 544 | 3, 9 => 507 | 4, 9 => 370
  | 5, 9 => 291 | 6, 9 => 160 | 7, 9 => 107 | 8, 9 => 34
  | 0, 10 => 681 | 1, 10 => 790 | 2, 10 => 837 | 3, 10 => 720 | 4, 10 => 633
  | 5, 10 => 446 | 6, 10 => 341 | 7, 10 => 184 | 8, 10 => 121
  | _, _ => 0

/-- Tabulated achieved greedy color counts (first number in each cell) on $d = 4$ for
$p \in \{0,\dots,8\}$ and $k \in \{1,\dots,10\}$. -/
@[expose]
def actualColsPrinted : ℕ → ℕ → ℕ
  | 0, 1 => 2 | 1, 1 => 5 | 2, 1 => 4 | 3, 1 => 5 | 4, 1 => 3
  | 5, 1 => 4 | 6, 1 => 4 | 7, 1 => 3 | 8, 1 => 3
  | 0, 2 => 16 | 1, 2 => 9 | 2, 2 => 6 | 3, 2 => 10 | 4, 2 => 4
  | 5, 2 => 6 | 6, 2 => 5 | 7, 2 => 4 | 8, 2 => 3
  | 0, 3 => 16 | 1, 3 => 32 | 2, 3 => 11 | 3, 3 => 9 | 4, 3 => 8
  | 5, 3 => 6 | 6, 3 => 7 | 7, 3 => 5 | 8, 3 => 4
  | 0, 4 => 119 | 1, 4 => 64 | 2, 4 => 92 | 3, 4 => 17 | 4, 4 => 14
  | 5, 4 => 12 | 6, 4 => 10 | 7, 4 => 6 | 8, 4 => 4
  | 0, 5 => 170 | 1, 5 => 324 | 2, 5 => 96 | 3, 5 => 64 | 4, 5 => 27
  | 5, 5 => 21 | 6, 5 => 19 | 7, 5 => 9 | 8, 5 => 6
  | 0, 6 => 256 | 1, 6 => 442 | 2, 6 => 586 | 3, 6 => 128 | 4, 6 => 104
  | 5, 6 => 34 | 6, 6 => 19 | 7, 6 => 18 | 8, 6 => 8
  | 0, 7 => 256 | 1, 7 => 815 | 2, 7 => 795 | 3, 7 => 866 | 4, 7 => 192
  | 5, 7 => 172 | 6, 7 => 37 | 7, 7 => 17 | 8, 7 => 16
  | 0, 8 => 1037 | 1, 8 => 976 | 2, 8 => 1024 | 3, 8 => 1206 | 4, 8 => 1254
  | 5, 8 => 336 | 6, 8 => 160 | 7, 8 => 33 | 8, 8 => 30
  | 0, 9 => 1298 | 1, 9 => 2031 | 2, 9 => 1024 | 3, 9 => 1760 | 4, 9 => 1577
  | 5, 9 => 1556 | 6, 9 => 288 | 7, 9 => 128 | 8, 9 => 52
  | 0, 10 => 2220 | 1, 10 => 2462 | 2, 10 => 3238 | 3, 10 => 1922 | 4, 10 => 2082
  | 5, 10 => 1976 | 6, 10 => 1954 | 7, 10 => 256 | 8, 10 => 264
  | _, _ => 0

/-- Comparison of `lowerBoundPrinted` and `actualColsPrinted` against `dispColorLowerBound 4 p k`:
- At $(p, k) = (6, 1)$, the tabulated lower bound is `4` whereas `dispColorLowerBound 4 6 1 = 3`.
- At $(p, k) = (3, 7)$, the tabulated lower bound is `192` whereas
  `dispColorLowerBound 4 3 7 = 191`.
- All other 88 cells in $p \in \{0,\dots,8\}, k \in \{1,\dots,10\}$ match
  `dispColorLowerBound 4 p k`, and all 90 cells satisfy
  `dispColorLowerBound 4 p k ≤ actualColsPrinted p k`. -/
theorem erratum_actualColsTab_lowerBounds :
    lowerBoundPrinted 6 1 = 4 ∧ dispColorLowerBound 4 6 1 = 3 ∧
    lowerBoundPrinted 3 7 = 192 ∧ dispColorLowerBound 4 3 7 = 191 ∧
    (∀ pk ∈ Finset.product (Finset.range 9) (Finset.Icc 1 10),
      (pk ≠ (6, 1) ∧ pk ≠ (3, 7) →
        lowerBoundPrinted pk.1 pk.2 = dispColorLowerBound 4 pk.1 pk.2) ∧
      dispColorLowerBound 4 pk.1 pk.2 ≤ actualColsPrinted pk.1 pk.2) := by
  simp_rw [← recMinColorsRepaired_eq_dispColorLowerBound]
  decide

end CombinatorialAndTableErrata

section LQCD32x64Benchmarks

/-- Four-dimensional Lattice QCD torus dimensions $32^3 \times 64$. -/
@[expose]
def lqcdLatticeDims : Fin 4 → ℕ := ![32, 32, 32, 64]

local instance instNeZeroLqcdLatticeDims (i : Fin 4) : NeZero (lqcdLatticeDims i) :=
  ⟨by fin_cases i <;> decide⟩

/-- Tabulated periodic tile dimensions for $p \in \{0,\dots,8\}$ and $k \in \{1,\dots,10\}$ on the
$32^3 \times 64$ lattice. -/
@[expose]
def tileSizePrinted (p k : ℕ) : Fin 4 → ℕ :=
  if k = 1 then
    if p = 0 then ![4, 4, 4, 4]
    else if p ≤ 2 then ![8, 4, 4, 4]
    else if p ≤ 6 then ![16, 4, 4, 4]
    else ![32, 4, 4, 4]
  else if k = 2 then
    if p ≤ 1 then ![8, 8, 8, 8]
    else if p ≤ 5 then ![16, 8, 8, 8]
    else ![32, 8, 8, 8]
  else if k = 3 then
    if p = 0 then ![8, 8, 8, 8]
    else if p ≤ 4 then ![16, 8, 8, 8]
    else ![32, 8, 8, 8]
  else if k = 4 then
    if p ≤ 3 then ![16, 16, 16, 16]
    else ![32, 16, 16, 16]
  else if k = 5 then
    if p ≤ 2 then ![16, 16, 16, 16]
    else ![32, 16, 16, 16]
  else if k = 6 then
    if p ≤ 1 then ![16, 16, 16, 16]
    else ![32, 16, 16, 16]
  else if k = 7 then
    if p = 0 then ![16, 16, 16, 16]
    else ![32, 16, 16, 16]
  else
    ![32, 32, 32, 32]

/-- Exact agreement of `lqcdTileDim` on $32^3 \times 64$ with all 90 tabulated cells
($p \in \{0,\dots,8\}, k \in \{1,\dots,10\}$). -/
theorem lqcdTileDim_matches_tileSizesTab :
    ∀ pk ∈ Finset.product (Finset.range 9) (Finset.Icc 1 10),
      lqcdTileDim lqcdLatticeDims (dispAxisVec 4 (by decide) pk.1) pk.2 =
        tileSizePrinted pk.1 pk.2 := by
  decide

/-- Full $32^3 \times 64$ Lattice QCD torus colorability pulled back from periodic tile colorings.
-/
theorem lqcdLattice_colorable_from_tile (p : ℤ) (k m : ℕ)
    (hcol :
      (torusDispGraph (lqcdTileDim lqcdLatticeDims (intAxisPoint 4 ⟨0, by decide⟩ p) k)
        (torusProj (lqcdTileDim lqcdLatticeDims (intAxisPoint 4 ⟨0, by decide⟩ p) k)
          (intAxisPoint 4 ⟨0, by decide⟩ p)) k).Colorable m) :
    (torusDispGraph lqcdLatticeDims
      (torusProj lqcdLatticeDims (intAxisPoint 4 ⟨0, by decide⟩ p)) k).Colorable m := by
  have hpow : ∀ i : Fin 4, ∃ e : ℕ, lqcdLatticeDims i = 2 ^ e := by
    intro i
    fin_cases i
    · exact ⟨5, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
  exact lqcdTile_colorable_full lqcdLatticeDims hpow (intAxisPoint 4 ⟨0, by decide⟩ p) k m hcol

/-- Explicit constructive greedy coloring of the $32^3 \times 64$ LQCD lattice via its
periodic tile (`dispGreedyColoring_colorable` + `lqcdLattice_colorable_from_tile`). -/
theorem lqcdGreedy_colorable_example (p : ℤ) (k : ℕ) :
    let T := lqcdTileDim lqcdLatticeDims (intAxisPoint 4 ⟨0, by decide⟩ p) k
    (torusDispGraph lqcdLatticeDims
      (torusProj lqcdLatticeDims (intAxisPoint 4 ⟨0, by decide⟩ p)) k).Colorable
        ((torusDispNeighborhood T 0
          (torusProj T (intAxisPoint 4 ⟨0, by decide⟩ p)) k).erase 0).card.succ := by
  intro T
  exact lqcdLattice_colorable_from_tile p k _
    (dispGreedyColoring_colorable T (torusProj T (intAxisPoint 4 ⟨0, by decide⟩ p)) k)

end LQCD32x64Benchmarks

section JointToroidalLaplacianNonVacuity

open scoped Matrix.Norms.L2Operator

/-- Concrete 2D toroidal lattice dimensions $D = [8, 8]$ ($\mathbb{Z}_8 \times \mathbb{Z}_8$). -/
@[expose]
def torus2DDims : Fin 2 → ℕ := ![8, 8]

local instance instNeZeroTorus2DDims (i : Fin 2) : NeZero (torus2DDims i) :=
  ⟨by fin_cases i <;> decide⟩

/-- First coordinate unit shift $e_0 = (1, 0)$ on $\mathbb{Z}_8 \times \mathbb{Z}_8$. -/
def torus2DShift0 : (i : Fin 2) → ZMod (torus2DDims i) :=
  torusProj torus2DDims ![1, 0]

/-- Second coordinate unit shift $e_1 = (0, 1)$ on $\mathbb{Z}_8 \times \mathbb{Z}_8$. -/
def torus2DShift1 : (i : Fin 2) → ZMod (torus2DDims i) :=
  torusProj torus2DDims ![0, 1]

/-- Shifted symmetric 2D nearest-neighbor toroidal Laplacian
$A = I - \frac{1}{8}(P_{e_0} + P_{-e_0} + P_{e_1} + P_{-e_1})$ on $\mathbb{Z}_8 \times
\mathbb{Z}_8$. -/
noncomputable def torus2DShiftedLaplacian :
    Matrix ((i : Fin 2) → ZMod (torus2DDims i)) ((i : Fin 2) → ZMod (torus2DDims i)) ℝ :=
  1 - (1 / 8 : ℝ) •
    (torusShiftMatrix torus2DDims ℝ torus2DShift0 +
      torusShiftMatrix torus2DDims ℝ (-torus2DShift0) +
      torusShiftMatrix torus2DDims ℝ torus2DShift1 +
      torusShiftMatrix torus2DDims ℝ (-torus2DShift1))

private lemma torusShiftMatrix_transpose_eq {d : ℕ} (D : Fin d → ℕ)
    (q : (i : Fin d) → ZMod (D i)) :
    (torusShiftMatrix D ℝ q)ᵀ = torusShiftMatrix D ℝ (-q) := by
  ext x y
  rw [Matrix.transpose_apply, torusShiftMatrix_apply, torusShiftMatrix_apply]
  have hiff : x = y + q ↔ y = x + -q :=
    ⟨fun h ↦ by subst h; abel, fun h ↦ by subst h; abel⟩
  by_cases h : x = y + q
  · rw [ite_eq_left_iff.2 (fun hn ↦ absurd h hn),
      ite_eq_left_iff.2 (fun hn ↦ absurd (hiff.1 h) hn)]
  · rw [ite_eq_right_iff.2 (fun hp ↦ absurd hp h),
      ite_eq_right_iff.2 (fun hp ↦ absurd (hiff.2 hp) h)]

private lemma torusShiftMatrix_l2_opNorm_le_one {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (q : (i : Fin d) → ZMod (D i)) :
    ‖torusShiftMatrix D ℝ q‖ ≤ 1 := by
  let P := torusShiftMatrix D ℝ q
  have hconj : Pᴴ = torusShiftMatrix D ℝ (-q) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, torusShiftMatrix_transpose_eq]
  have horth : Pᴴ * P = 1 := by
    rw [hconj]
    dsimp only [P]
    ext x y
    rw [torusShiftMatrix_mul_apply, torusShiftMatrix_apply, Matrix.one_apply]
    have hiff : y = x + -q + q ↔ x = y :=
      ⟨fun h ↦ by subst h; abel, fun h ↦ by subst h; abel⟩
    by_cases h : x = y
    · rw [ite_eq_left_iff.2 (fun hn ↦ absurd (hiff.2 h) hn),
        ite_eq_left_iff.2 (fun hn ↦ absurd h hn)]
    · rw [ite_eq_right_iff.2 (fun hp ↦ absurd (hiff.1 hp) h),
        ite_eq_right_iff.2 (fun hp ↦ absurd hp h)]
  have hone : ‖(1 : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) ℝ)‖ ≤ 1 := by
    have hdiag : (1 : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) ℝ) =
        Matrix.diagonal fun _ ↦ (1 : ℝ) := (Matrix.diagonal_one).symm
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by norm_num
  have hsq : ‖P‖ * ‖P‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self P, horth]
    exact hone
  have hnn : 0 ≤ ‖P‖ := norm_nonneg P
  nlinarith

/-- Joint intended-domain non-vacuity theorem: the concrete 64-site 2D shifted toroidal Laplacian
`A = torus2DShiftedLaplacian` on $\mathbb{Z}_8 \times \mathbb{Z}_8$ simultaneously satisfies
symmetry, genuine off-diagonal coupling ($A_{0, e_0} = -1/8 \ne 0$), nearest-neighbor sparsity for
both $A$ and $I - A$, $\|I - A\|_2 < 1$, invertibility, convergent permuted Neumann series,
nonempty distance-$2$ displaced shell, and constructive existence of a proper greedy coloring of
`torusDispGraph` achieving exact displaced trace recovery, main-diagonal annihilation of $A^{-1}$,
and zero uncleared neighbors. -/
theorem shiftedTorusLaplacian_joint_nonvacuity :
    let A := torus2DShiftedLaplacian
    let p := torus2DShift0
    A.IsSymm ∧
    A 0 p = -(1 / 8 : ℝ) ∧
    IsTorusNearestNeighbor torus2DDims A ∧
    IsTorusNearestNeighbor torus2DDims (1 - A) ∧
    ‖(1 : Matrix _ _ ℝ) - A‖ < 1 ∧
    IsUnit A.det ∧
    HasSum (fun k : ℕ ↦ torusShiftMatrix torus2DDims ℝ p * (1 - A) ^ k)
      (torusShiftMatrix torus2DDims ℝ p * A⁻¹) ∧
    (torusDispShell torus2DDims 0 p 2).Nonempty ∧
    ∃ (m : ℕ) (c : (torusDispGraph torus2DDims p 2).Coloring (Fin m)),
      Matrix.trace (torusShiftMatrix torus2DDims ℝ p * (1 - A) ^ 2) =
        (∑ j : Fin m, dotProduct (probingVec c j)
          ((torusShiftMatrix torus2DDims ℝ p * (1 - A) ^ 2) *ᵥ probingVec c j)) ∧
      probedMatrix (torusShiftMatrix torus2DDims ℝ p * A⁻¹) c (-p) 0 = 0 ∧
      avgUnclearedDispPercent torus2DDims c p 2 = 0 := by
  intro A p
  let B := (1 / 8 : ℝ) •
    (torusShiftMatrix torus2DDims ℝ torus2DShift0 +
      torusShiftMatrix torus2DDims ℝ (-torus2DShift0) +
      torusShiftMatrix torus2DDims ℝ torus2DShift1 +
      torusShiftMatrix torus2DDims ℝ (-torus2DShift1))
  have h1sub : (1 : Matrix _ _ ℝ) - A = B := sub_sub_cancel _ _
  have hsymm : A.IsSymm := by
    rw [Matrix.IsSymm]
    dsimp [A, torus2DShiftedLaplacian]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
      torusShiftMatrix_transpose_eq, torusShiftMatrix_transpose_eq,
      torusShiftMatrix_transpose_eq, torusShiftMatrix_transpose_eq, neg_neg, neg_neg]
    congr 2
    abel
  have hp_ne : p ≠ 0 := fun h ↦ by
    have h0 : (1 : ZMod (torus2DDims 0)) = 0 := by simpa [p, torus2DShift0] using congrFun h 0
    revert h0; decide
  have hA0p : A 0 p = -(1 / 8 : ℝ) := by
    have h1 : p = (0 : (i : Fin 2) → ZMod (torus2DDims i)) + torus2DShift0 := by simp [p]
    have h2 : p ≠ 0 + -torus2DShift0 := fun h ↦ by
      have h0 : (1 : ZMod (torus2DDims 0)) = -1 := by simpa [p, torus2DShift0] using congrFun h 0
      revert h0; decide
    have h3 : p ≠ 0 + torus2DShift1 := fun h ↦ by
      have h0 : (1 : ZMod (torus2DDims 0)) = 0 := by
        simpa [p, torus2DShift0, torus2DShift1] using congrFun h 0
      revert h0; decide
    have h4 : p ≠ 0 + -torus2DShift1 := fun h ↦ by
      have h0 : (1 : ZMod (torus2DDims 0)) = 0 := by
        simpa [p, torus2DShift0, torus2DShift1] using congrFun h 0
      revert h0; decide
    have hAeq : A = 1 - B := rfl
    rw [hAeq, Matrix.sub_apply, Matrix.one_apply, ite_eq_right_iff.2 (fun h ↦ absurd h.symm hp_ne)]
    dsimp only [B]
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      torusShiftMatrix_apply, torusShiftMatrix_apply, torusShiftMatrix_apply,
      torusShiftMatrix_apply, smul_eq_mul,
      ite_eq_left_iff.2 (fun h ↦ absurd h1 h),
      ite_eq_right_iff.2 (fun h ↦ absurd h h2),
      ite_eq_right_iff.2 (fun h ↦ absurd h h3),
      ite_eq_right_iff.2 (fun h ↦ absurd h h4)]
    norm_num
  have hnorm_e0 : torusL1Norm torus2DShift0 = 1 := by
    rw [torus2DShift0, torusL1Norm_torusProj_eq_of_two_mul_lt]
    · simp [intL1Norm_def, Fin.sum_univ_two]
    · intro i; fin_cases i <;> right <;> decide
  have hnorm_e1 : torusL1Norm torus2DShift1 = 1 := by
    rw [torus2DShift1, torusL1Norm_torusProj_eq_of_two_mul_lt]
    · simp [intL1Norm_def, Fin.sum_univ_two]
    · intro i; fin_cases i <;> right <;> decide
  have hB_nn : IsTorusNearestNeighbor torus2DDims B := by
    rw [isTorusNearestNeighbor_def]
    intro x y hne
    dsimp only [B] at hne
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      torusShiftMatrix_apply, torusShiftMatrix_apply, torusShiftMatrix_apply,
      torusShiftMatrix_apply, smul_eq_mul] at hne
    by_cases h0 : y = x + torus2DShift0
    · subst h0; rw [torusL1Dist_def, show x - (x + torus2DShift0) = -torus2DShift0 by abel,
        torusL1Norm_neg, hnorm_e0]
    · by_cases h0n : y = x + -torus2DShift0
      · subst h0n; rw [torusL1Dist_def, show x - (x + -torus2DShift0) = torus2DShift0 by abel,
          hnorm_e0]
      · by_cases h1 : y = x + torus2DShift1
        · subst h1; rw [torusL1Dist_def, show x - (x + torus2DShift1) = -torus2DShift1 by abel,
            torusL1Norm_neg, hnorm_e1]
        · by_cases h1n : y = x + -torus2DShift1
          · subst h1n; rw [torusL1Dist_def, show x - (x + -torus2DShift1) = torus2DShift1 by abel,
              hnorm_e1]
          · exfalso; apply hne; simp [h0, h0n, h1, h1n]
  have h1sub_nn : IsTorusNearestNeighbor torus2DDims (1 - A) := h1sub ▸ hB_nn
  have hA_nn : IsTorusNearestNeighbor torus2DDims A := by
    rw [isTorusNearestNeighbor_def]
    intro x y hne
    by_cases hxy : x = y
    · subst hxy; simp
    · refine (isTorusNearestNeighbor_def torus2DDims B).1 hB_nn x y fun hB0 ↦ hne ?_
      have hAeq : A = 1 - B := rfl
      rw [hAeq, Matrix.sub_apply, Matrix.one_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hxy),
        hB0, sub_zero]
  have hnorm_lt : ‖(1 : Matrix _ _ ℝ) - A‖ < 1 := by
    rw [h1sub]
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have hsum_le : ‖torusShiftMatrix torus2DDims ℝ torus2DShift0 +
        torusShiftMatrix torus2DDims ℝ (-torus2DShift0) +
        torusShiftMatrix torus2DDims ℝ torus2DShift1 +
        torusShiftMatrix torus2DDims ℝ (-torus2DShift1)‖ ≤ 4 := by
      have n1 := torusShiftMatrix_l2_opNorm_le_one torus2DDims torus2DShift0
      have n2 := torusShiftMatrix_l2_opNorm_le_one torus2DDims (-torus2DShift0)
      have n3 := torusShiftMatrix_l2_opNorm_le_one torus2DDims torus2DShift1
      have n4 := torusShiftMatrix_l2_opNorm_le_one torus2DDims (-torus2DShift1)
      have t1 := norm_add_le
        (torusShiftMatrix torus2DDims ℝ torus2DShift0 +
          torusShiftMatrix torus2DDims ℝ (-torus2DShift0) +
          torusShiftMatrix torus2DDims ℝ torus2DShift1)
        (torusShiftMatrix torus2DDims ℝ (-torus2DShift1))
      have t2 := norm_add_le
        (torusShiftMatrix torus2DDims ℝ torus2DShift0 +
          torusShiftMatrix torus2DDims ℝ (-torus2DShift0))
        (torusShiftMatrix torus2DDims ℝ torus2DShift1)
      have t3 := norm_add_le
        (torusShiftMatrix torus2DDims ℝ torus2DShift0)
        (torusShiftMatrix torus2DDims ℝ (-torus2DShift0))
      linarith
    linarith
  obtain ⟨hdet, _⟩ := neumannSeries_hasSum hnorm_lt
  have hp_eq : p = torusProj torus2DDims (dispAxisVec 2 (by decide) 1) := by
    ext i; fin_cases i <;> simp [p, torus2DShift0]
  have hshell : (torusDispShell torus2DDims 0 p 2).Nonempty := by
    rw [hp_eq]
    exact torusDispShell_nonempty (by decide : 0 < 2) torus2DDims 0 (by decide : 0 < 1 + 2)
      (by decide : 2 * (1 + 2) < torus2DDims ⟨0, by decide⟩)
  obtain ⟨c⟩ := dispGreedyColoring_colorable torus2DDims p 2
  refine ⟨hsymm, hA0p, hA_nn, h1sub_nn, hnorm_lt, hdet,
    permMatrix_mul_neumannSeries_hasSum (torusShiftPerm torus2DDims p) hnorm_lt, hshell,
    _, c, trace_shift_mul_pow_eq_sum_probingVec torus2DDims (1 - A) h1sub_nn p 2 _ c, ?_,
    avgUnclearedDispPercent_eq_zero_of_clearance torus2DDims p 2 _ c p (by simp)⟩
  simpa using (diag_inv_annihilated_of_dispColoring torus2DDims hp_ne 2 _ c A⁻¹ 0).2.1

end JointToroidalLaplacianNonVacuity

end Papers.arxiv_2106_01275
