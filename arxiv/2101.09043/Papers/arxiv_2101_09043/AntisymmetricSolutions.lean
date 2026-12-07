module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09043.Discretization
public import Papers.arxiv_2101_09043.StieltjesEigenproblem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Antisymmetric Solutions of the 1D Discretized Gross–Pitaevskii Eigenvalue Problem

This module formalizes Theorem 2.6 (equations (30) and (35)) of Xuping Zhang and Haimei Huo,
*Homotopy Methods for Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`).

## Main declarations

* `Papers.«arxiv-2101.09043».HasLiteralSourceAntisymSign`,
  `Papers.«arxiv-2101.09043».not_exists_hasLiteralSourceAntisymSign`: literal source statement
  and proof that no vector on `Fin n` (`1 ≤ n`) can be both antisymmetric and strictly positive on
  all `n` grid nodes (correcting the typographical sign range `j = 1, ..., n` in Theorem 2.6 to
  positivity on the left half-grid `j.1 < k`).
* `Papers.«arxiv-2101.09043».halfStiffnessOdd`, `Papers.«arxiv-2101.09043».halfStiffnessEven`:
  reduced half-domain discrete operators `D₂` on `Fin k` for odd (`n = 2 * k + 1`) and even
  (`n = 2 * k`) grid sizes, together with `isIrreducibleStieltjes_halfStiffnessOdd` and
  `isIrreducibleStieltjes_halfStiffnessEven`.
* `Papers.«arxiv-2101.09043».antisymExtendOdd`, `Papers.«arxiv-2101.09043».antisymExtendEven`:
  antisymmetric extensions from `Fin k` to `Fin (2 * k + 1)` and `Fin (2 * k)`.
* `Papers.«arxiv-2101.09043».existsUnique_antisym_nonlinearEigenpair1D_odd`,
  `Papers.«arxiv-2101.09043».existsUnique_antisym_nonlinearEigenpair1D_even`,
  `Papers.«arxiv-2101.09043».existsUnique_antisym_harmonic1D_odd`,
  `Papers.«arxiv-2101.09043».existsUnique_antisym_harmonic1D_even`: existence and uniqueness of
  antisymmetric solutions with `φ_j > 0` on the left half-grid `j.1 < k`.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Theorem 2.6(i)–(ii) (`nonlinear_eigenvalue_problem.tex:312-330`):
    `HasLiteralSourceAntisymSign`, `not_exists_hasLiteralSourceAntisymSign`,
    `existsUnique_antisym_nonlinearEigenpair1D_odd`,
    `existsUnique_antisym_nonlinearEigenpair1D_even`,
    `existsUnique_antisym_harmonic1D_odd`, `existsUnique_antisym_harmonic1D_even`
  * Section 2.2, Eq. (30): `halfStiffnessOdd`, `isIrreducibleStieltjes_halfStiffnessOdd`,
    `antisymExtendOdd`
  * Section 2.2, Eq. (35): `halfStiffnessEven`, `isIrreducibleStieltjes_halfStiffnessEven`,
    `antisymExtendEven`

## Formalization notes

* In Theorem 2.6 (`nonlinear_eigenvalue_problem.tex:312-330`), both parts (i) and (ii) state
  `φ_j > 0, j = 1, ..., n` alongside `φ_1 = -φ_n, ...` (and `φ_{(n+1)/2} = 0` for odd `n`),
  which is impossible because `φ_n = -φ_1 < 0` whenever `φ_1 > 0`. The proof of Theorem 2.6
  constructs a strictly positive vector on the first `k = ⌊n / 2⌋` nodes (`j = 1, ..., k`) and
  extends it antisymmetrically (`not_exists_hasLiteralSourceAntisymSign` and
  `existsUnique_antisym_nonlinearEigenpair1D_{odd,even}`).
-/

public section

open Matrix Quiver
open scoped BigOperators

namespace Papers.arxiv_2101_09043

/-! ### 1. Literal Source Sign-Range Counterexample -/

/-- Literal antisymmetry and positivity conditions stated in Theorem 2.6 of `arXiv:2101.09043v1`,
requiring both `φ j = -φ (n - 1 - j)` and `0 < φ j` across all `j : Fin n`. -/
def HasLiteralSourceAntisymSign {n : ℕ} (φ : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, φ j = -φ ⟨n - 1 - j.1, by omega⟩) ∧ (∀ j : Fin n, 0 < φ j)

theorem hasLiteralSourceAntisymSign_iff {n : ℕ} (φ : Fin n → ℝ) :
    HasLiteralSourceAntisymSign φ ↔
      (∀ j : Fin n, φ j = -φ ⟨n - 1 - j.1, by omega⟩) ∧ (∀ j : Fin n, 0 < φ j) :=
  Iff.rfl

/-- For every `1 ≤ n`, no vector `φ : Fin n → ℝ` satisfies `HasLiteralSourceAntisymSign φ`:
positivity at `j = 0` forces `φ (n - 1) = -φ 0 < 0` (and for odd `n`, `φ ((n - 1) / 2) = 0`). -/
theorem not_exists_hasLiteralSourceAntisymSign {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ φ : Fin n → ℝ, HasLiteralSourceAntisymSign φ := by
  rintro ⟨φ, hanti, hpos⟩
  have h0 := hanti ⟨0, by omega⟩
  have hpos0 := hpos ⟨0, by omega⟩
  have hpos1 := hpos ⟨n - 1 - 0, by omega⟩
  linarith

/-! ### 2. Half-Domain Stieltjes Operators (Equations (30) and (35)) -/

/-- Reduced half-domain discrete operator `D₂` on `Fin k` for odd grid size `n = 2 * k + 1`
(Eq. (30)), coinciding with `stiffness1D h v`. -/
@[expose] noncomputable def halfStiffnessOdd (k : ℕ) (h : ℝ) (v : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  stiffness1D h v

theorem halfStiffnessOdd_def (k : ℕ) (h : ℝ) (v : Fin k → ℝ) :
    halfStiffnessOdd k h v = stiffness1D h v :=
  rfl

@[simp, grind =]
theorem halfStiffnessOdd_apply (k : ℕ) (h : ℝ) (v : Fin k → ℝ) (i j : Fin k) :
    halfStiffnessOdd k h v i j = stiffness1D h v i j :=
  rfl

/-- `halfStiffnessOdd k h v` is an irreducible Stieltjes matrix for `1 ≤ k`, `h ≠ 0`, and
nonnegative `v`. -/
theorem isIrreducibleStieltjes_halfStiffnessOdd {k : ℕ} (_hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0)
    {v : Fin k → ℝ} (hv : ∀ j, 0 ≤ v j) :
    IsIrreducibleStieltjes (halfStiffnessOdd k h v) :=
  isIrreducibleStieltjes_stiffness1D hh hv

/-- Reduced half-domain discrete operator `D₂` on `Fin k` for even grid size `n = 2 * k`
(Eq. (35)), obtained from `stiffness1D h v` by adding `1 / (2 * h ^ 2)` to the last diagonal entry
`(k - 1, k - 1)`. -/
@[expose] noncomputable def halfStiffnessEven (k : ℕ) (h : ℝ) (v : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  stiffness1D h v +
    Matrix.diagonal (fun i : Fin k ↦ if i.1 + 1 = k then 1 / (2 * h ^ 2) else 0)

theorem halfStiffnessEven_def (k : ℕ) (h : ℝ) (v : Fin k → ℝ) :
    halfStiffnessEven k h v =
      stiffness1D h v +
        Matrix.diagonal (fun i : Fin k ↦ if i.1 + 1 = k then 1 / (2 * h ^ 2) else 0) :=
  rfl

@[simp, grind =]
theorem halfStiffnessEven_apply (k : ℕ) (h : ℝ) (v : Fin k → ℝ) (i j : Fin k) :
    halfStiffnessEven k h v i j =
      stiffness1D h v i j +
        if i = j then (if i.1 + 1 = k then 1 / (2 * h ^ 2) else 0) else 0 := by
  simp [halfStiffnessEven_def, Matrix.diagonal_apply]

private def pathChainOfLe {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hstep : ∀ k : ℕ, (hk : k + 1 < n) → 0 < B ⟨k, by omega⟩ ⟨k + 1, hk⟩) :
    ∀ (b : ℕ) (hb : b < n) (a : ℕ) (hab : a ≤ b),
      @Quiver.Path (Fin n) B.toQuiver ⟨a, by omega⟩ ⟨b, hb⟩
  | 0, hb, a, hab => by
    have ha : a = 0 := by omega
    subst ha
    exact @Quiver.Path.nil (Fin n) B.toQuiver _
  | b + 1, hb, a, hab =>
    if heq : a = b + 1 then by
      subst heq
      exact @Quiver.Path.nil (Fin n) B.toQuiver _
    else
      @Quiver.Path.cons (Fin n) B.toQuiver _ ⟨b, by omega⟩ ⟨b + 1, hb⟩
        (pathChainOfLe hstep b (by omega) a (by omega)) ⟨hstep b hb⟩

private noncomputable def pathChainOfGe {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hstep : ∀ k : ℕ, (hk : k + 1 < n) → 0 < B ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (a b : ℕ) (ha : a < n) (hab : b ≤ a) :
    @Quiver.Path (Fin n) B.toQuiver ⟨a, ha⟩ ⟨b, by omega⟩ :=
  Matrix.transposePath (A := Bᵀ)
    (pathChainOfLe (B := Bᵀ) (fun k hk ↦ by simpa [Matrix.transpose_apply] using hstep k hk)
      a ha b hab)

/-- `halfStiffnessEven k h v` is an irreducible Stieltjes matrix for `1 ≤ k`, `h ≠ 0`, and
nonnegative `v`. -/
theorem isIrreducibleStieltjes_halfStiffnessEven {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : h ≠ 0)
    {v : Fin k → ℝ} (hv : ∀ j, 0 ≤ v j) :
    IsIrreducibleStieltjes (halfStiffnessEven k h v) where
  isSymm := (isSymm_stiffness1D h v).add (isSymm_diagonal _)
  posDef := by
    refine (posDef_stiffness1D hh hv).add_posSemidef (posSemidef_diagonal_of_nonneg fun i ↦ ?_)
    split_ifs <;> positivity
  offDiag_nonpos i j hij := by
    rw [halfStiffnessEven_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hij h1).elim), add_zero]
    exact stiffness1D_offDiag_nonpos h v i j hij
  exists_shift_isIrreducible := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let D := halfStiffnessEven k h v
    let c : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ D i i) + 1
    have hc : ∀ i : Fin k, D i i < c := fun i ↦ by
      have hle : D i i ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin k ↦ D j j :=
        Finset.le_sup' (fun j : Fin k ↦ D j j) (Finset.mem_univ i)
      dsimp [c]
      linarith
    refine ⟨c, hc, ?_⟩
    let B : Matrix (Fin k) (Fin k) ℝ := c • (1 : Matrix (Fin k) (Fin k) ℝ) - D
    have hB_nonneg : ∀ i j : Fin k, 0 ≤ B i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        linarith [hc i]
      · simp only [B, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          smul_eq_mul, mul_zero, zero_sub, halfStiffnessEven_apply,
          ite_eq_right_iff.mpr (fun h1 ↦ (hij h1).elim), add_zero]
        linarith [stiffness1D_offDiag_nonpos h v i j hij]
    refine ⟨hB_nonneg, fun i j ↦ ?_⟩
    have hloop : ∀ m : Fin k, 0 < B m m := fun m ↦ by
      simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      linarith [hc m]
    have hadj : ∀ m : ℕ, (hm : m + 1 < k) →
        0 < B ⟨m, by omega⟩ ⟨m + 1, hm⟩ ∧ 0 < B ⟨m + 1, hm⟩ ⟨m, by omega⟩ := fun m hm ↦ by
      have hne1 : (⟨m, by omega⟩ : Fin k) ≠ ⟨m + 1, hm⟩ := by intro h1; simp at h1
      have hne2 : (⟨m + 1, hm⟩ : Fin k) ≠ ⟨m, by omega⟩ := hne1.symm
      constructor
      · simp only [B, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne1,
          smul_eq_mul, mul_zero, zero_sub, halfStiffnessEven_apply,
          ite_eq_right_iff.mpr (fun h1 ↦ (hne1 h1).elim), add_zero]
        linarith [stiffness1D_adj_neg hh v ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Or.inl rfl)]
      · simp only [B, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne2,
          smul_eq_mul, mul_zero, zero_sub, halfStiffnessEven_apply,
          ite_eq_right_iff.mpr (fun h1 ↦ (hne2 h1).elim), add_zero]
        linarith [stiffness1D_adj_neg hh v ⟨m + 1, hm⟩ ⟨m, by omega⟩ (Or.inr rfl)]
    rcases le_total i.1 j.1 with hij | hji
    · let p := pathChainOfLe (fun m hm ↦ (hadj m hm).1) j.1 j.2 i.1 hij
      exact ⟨@Quiver.Path.cons (Fin k) B.toQuiver _ j j p ⟨hloop j⟩, by simp⟩
    · let p := pathChainOfGe (fun m hm ↦ (hadj m hm).2) i.1 j.1 i.2 hji
      exact ⟨@Quiver.Path.cons (Fin k) B.toQuiver _ j j p ⟨hloop j⟩, by simp⟩

/-! ### 3. Tridiagonal Row Expansion of `stiffness1D` -/

private lemma stiffness1D_apply_eq_zero_of_not_adj {n : ℕ} (h : ℝ) (v : Fin n → ℝ)
    (j l : Fin n) (hne : j ≠ l) (hl1 : l.1 + 1 ≠ j.1) (hl2 : j.1 + 1 ≠ l.1) :
    stiffness1D h v j l = 0 := by
  have hval : j.1 ≠ l.1 := fun h1 ↦ hne (Fin.ext h1)
  simp [stiffness1D_apply, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply,
    hne, hval, hl1, hl2]

private lemma stiffness1D_apply_diag {n : ℕ} (h : ℝ) (v : Fin n → ℝ) (j : Fin n) :
    stiffness1D h v j j = 1 / h ^ 2 + v j := by
  simp only [stiffness1D_apply, ↓reduceIte, Matrix.dirichletLaplacian1D_apply,
    Matrix.poissonTridiag_apply]
  ring

private lemma stiffness1D_apply_adj {n : ℕ} (h : ℝ) (v : Fin n → ℝ) (j l : Fin n)
    (hadj : j.1 + 1 = l.1 ∨ l.1 + 1 = j.1) :
    stiffness1D h v j l = -1 / (2 * h ^ 2) := by
  have hne : j ≠ l := by rintro rfl; omega
  have hval : j.1 ≠ l.1 := by omega
  simp only [stiffness1D_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hne h1).elim), add_zero,
    Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply,
    ite_eq_right_iff.mpr (fun h1 ↦ (hval h1).elim),
    ite_eq_left_iff.mpr (fun h1 ↦ (h1 hadj).elim)]
  ring

private lemma stiffness1D_mulVec_apply {n : ℕ} (h : ℝ) (v : Fin n → ℝ) (φ : Fin n → ℝ)
    (j : Fin n) :
    (stiffness1D h v *ᵥ φ) j =
      (if hj0 : 0 < j.1 then (-1 / (2 * h ^ 2)) * φ ⟨j.1 - 1, by omega⟩ else 0) +
      (1 / h ^ 2 + v j) * φ j +
      (if hjn : j.1 + 1 < n then (-1 / (2 * h ^ 2)) * φ ⟨j.1 + 1, by omega⟩ else 0) := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    stiffness1D_apply_diag]
  have hleft : ∑ l ∈ Finset.univ.erase j, stiffness1D h v j l * φ l =
      (if hj0 : 0 < j.1 then (-1 / (2 * h ^ 2)) * φ ⟨j.1 - 1, by omega⟩ else 0) +
        ∑ l ∈ (Finset.univ.erase j).filter (fun l : Fin n ↦ l.1 + 1 ≠ j.1),
          stiffness1D h v j l * φ l := by
    by_cases hj0 : 0 < j.1
    · simp only [hj0, ↓reduceDIte]
      let lL : Fin n := ⟨j.1 - 1, by omega⟩
      have hlL_mem : lL ∈ Finset.univ.erase j := by
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ lL⟩
        intro h1
        have := congr_arg Fin.val h1; dsimp [lL] at this; omega
      rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hlL_mem,
        stiffness1D_apply_adj h v j lL (Or.inr (by dsimp [lL]; omega))]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext l
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, lL]
      constructor
      · rintro ⟨hne1, hne2⟩
        refine ⟨hne2, fun h1 ↦ hne1 (Fin.ext ?_)⟩
        simp; omega
      · rintro ⟨hne2, h1⟩
        refine ⟨fun heq ↦ h1 ?_, hne2⟩
        have := congr_arg Fin.val heq; simp at this; omega
    · simp only [hj0, ↓reduceDIte, zero_add]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext l
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
      constructor
      · intro hne
        exact ⟨hne, by omega⟩
      · exact fun h1 ↦ h1.1
  rw [hleft]
  have hright : ∑ l ∈ (Finset.univ.erase j).filter (fun l : Fin n ↦ l.1 + 1 ≠ j.1),
      stiffness1D h v j l * φ l =
      if hjn : j.1 + 1 < n then (-1 / (2 * h ^ 2)) * φ ⟨j.1 + 1, by omega⟩ else 0 := by
    by_cases hjn : j.1 + 1 < n
    · simp only [hjn, ↓reduceDIte]
      let lR : Fin n := ⟨j.1 + 1, hjn⟩
      have hlR_mem : lR ∈ (Finset.univ.erase j).filter (fun l : Fin n ↦ l.1 + 1 ≠ j.1) := by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, lR]
        refine ⟨fun h1 ↦ ?_, by omega⟩
        have := congr_arg Fin.val h1; simp at this
      rw [← Finset.add_sum_erase
          ((Finset.univ.erase j).filter (fun l : Fin n ↦ l.1 + 1 ≠ j.1)) _ hlR_mem,
        stiffness1D_apply_adj h v j lR (Or.inl (by dsimp [lR]))]
      have hsum0 : ∑ x ∈ ((Finset.univ.erase j).filter (fun l : Fin n ↦ l.1 + 1 ≠ j.1)).erase lR,
          stiffness1D h v j x * φ x = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, lR] at hl
        have hl2 : j.1 + 1 ≠ l.1 := fun h1 ↦ hl.1 (Fin.ext (by simp; omega))
        rw [stiffness1D_apply_eq_zero_of_not_adj h v j l hl.2.1.symm hl.2.2 hl2, zero_mul]
      rw [hsum0, add_zero]
    · simp only [hjn, ↓reduceDIte]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hl
      rw [stiffness1D_apply_eq_zero_of_not_adj h v j l hl.1.symm hl.2 (by omega), zero_mul]
  rw [hright]
  ring

/-! ### 4. Antisymmetric Extension Operators and Reduction Lemmas -/

private lemma fin_sum_eq_range {n : ℕ} (g : Fin n → ℝ) :
    ∑ j : Fin n, g j = ∑ x ∈ Finset.range n, if hx : x < n then g ⟨x, hx⟩ else 0 :=
  Finset.sum_fin_eq_sum_range g

/-- Antisymmetric extension of `ψ : Fin k → ℝ` to `Fin (2 * k + 1)`:
`(ψ 0, ..., ψ (k - 1), 0, -ψ (k - 1), ..., -ψ 0)`. -/
@[expose] def antisymExtendOdd {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k + 1)) : ℝ :=
  if hj : j.1 < k then ψ ⟨j.1, hj⟩
  else if hj2 : k < j.1 then -ψ ⟨2 * k - j.1, by omega⟩
  else 0

theorem antisymExtendOdd_def {k : ℕ} (ψ : Fin k → ℝ) :
    antisymExtendOdd ψ = fun j : Fin (2 * k + 1) ↦
      if hj : j.1 < k then ψ ⟨j.1, hj⟩
      else if hj2 : k < j.1 then -ψ ⟨2 * k - j.1, by omega⟩
      else 0 :=
  rfl

@[simp, grind =]
theorem antisymExtendOdd_apply_lt {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k + 1)) (hj : j.1 < k) :
    antisymExtendOdd ψ j = ψ ⟨j.1, hj⟩ := by
  simp [antisymExtendOdd_def, hj]

@[simp, grind =]
theorem antisymExtendOdd_apply_mid {k : ℕ} (ψ : Fin k → ℝ) :
    antisymExtendOdd ψ ⟨k, by omega⟩ = 0 := by
  simp [antisymExtendOdd_def]

@[simp, grind =]
theorem antisymExtendOdd_apply_gt {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k + 1)) (hj : k < j.1) :
    antisymExtendOdd ψ j = -ψ ⟨2 * k - j.1, by omega⟩ := by
  have hnot : ¬ j.1 < k := by omega
  simp [antisymExtendOdd_def, hnot, hj]

theorem antisymExtendOdd_antisym {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k + 1)) :
    antisymExtendOdd ψ j = -antisymExtendOdd ψ ⟨2 * k - j.1, by omega⟩ := by
  by_cases h1 : j.1 < k
  · have h2 : k < 2 * k - j.1 := by omega
    rw [antisymExtendOdd_apply_lt ψ j h1, antisymExtendOdd_apply_gt ψ ⟨2 * k - j.1, by omega⟩ h2]
    have hidx : (⟨2 * k - (2 * k - j.1), by omega⟩ : Fin k) = ⟨j.1, h1⟩ := by
      ext; simp; omega
    rw [hidx, neg_neg]
  · by_cases h2 : k < j.1
    · have h3 : 2 * k - j.1 < k := by omega
      rw [antisymExtendOdd_apply_gt ψ j h2, antisymExtendOdd_apply_lt ψ ⟨2 * k - j.1, by omega⟩ h3]
    · have hmid : j = ⟨k, by omega⟩ := by ext; simp; omega
      have hmid2 : (⟨2 * k - k, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := by ext; simp; omega
      rw [hmid, hmid2, antisymExtendOdd_apply_mid, neg_zero]

theorem eq_antisymExtendOdd_of_antisym {k : ℕ} {φ : Fin (2 * k + 1) → ℝ}
    (hanti : ∀ j : Fin (2 * k + 1), φ j = -φ ⟨2 * k - j.1, by omega⟩) :
    φ = antisymExtendOdd (fun i : Fin k ↦ φ ⟨i.1, by omega⟩) := by
  ext j
  by_cases h1 : j.1 < k
  · simp [h1]
  · by_cases h2 : k < j.1
    · rw [antisymExtendOdd_apply_gt _ j h2, hanti j]
    · have hmid : j = ⟨k, by omega⟩ := by ext; simp; omega
      have h0 := hanti ⟨k, by omega⟩
      have hidx : (⟨2 * k - k, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := by ext; simp; omega
      rw [hidx] at h0
      rw [hmid, antisymExtendOdd_apply_mid]
      linarith

theorem dotProduct_antisymExtendOdd {k : ℕ} (ψ : Fin k → ℝ) :
    dotProduct (antisymExtendOdd ψ) (antisymExtendOdd ψ) = 2 * dotProduct ψ ψ := by
  rw [dotProduct, dotProduct, fin_sum_eq_range, fin_sum_eq_range]
  have hsplit : ∑ x ∈ Finset.range (2 * k + 1),
      (if hx : x < 2 * k + 1 then
        antisymExtendOdd ψ ⟨x, hx⟩ * antisymExtendOdd ψ ⟨x, hx⟩
      else 0) =
      (∑ x ∈ Finset.range (k + 1),
        if hx : x < 2 * k + 1 then
          antisymExtendOdd ψ ⟨x, hx⟩ * antisymExtendOdd ψ ⟨x, hx⟩
        else 0) +
      ∑ x ∈ Finset.range k,
        if hx : k + 1 + x < 2 * k + 1 then
          antisymExtendOdd ψ ⟨k + 1 + x, hx⟩ * antisymExtendOdd ψ ⟨k + 1 + x, hx⟩
        else 0 := by
    have heq : 2 * k + 1 = (k + 1) + k := by omega
    conv_lhs => arg 1; rw [heq]
    rw [Finset.sum_range_add]
  rw [hsplit, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range k,
      (if hx : x < 2 * k + 1 then
        antisymExtendOdd ψ ⟨x, hx⟩ * antisymExtendOdd ψ ⟨x, hx⟩
      else 0) =
      ∑ x ∈ Finset.range k, (if hx : x < k then ψ ⟨x, hx⟩ * ψ ⟨x, hx⟩ else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hx2 : x < 2 * k + 1 := by omega
    simp only [hx, hx2, ↓reduceDIte]
    rw [antisymExtendOdd_apply_lt ψ _ hx]
  have hmid : (if hx : k < 2 * k + 1 then
      antisymExtendOdd ψ ⟨k, hx⟩ * antisymExtendOdd ψ ⟨k, hx⟩ else 0) = 0 := by
    have hx : k < 2 * k + 1 := by omega
    simp only [hx, ↓reduceDIte, antisymExtendOdd_apply_mid, zero_mul]
  have h2 : ∑ x ∈ Finset.range k,
      (if hx : k + 1 + x < 2 * k + 1 then
        antisymExtendOdd ψ ⟨k + 1 + x, hx⟩ * antisymExtendOdd ψ ⟨k + 1 + x, hx⟩
      else 0) =
      ∑ x ∈ Finset.range k, (if hx : x < k then ψ ⟨x, hx⟩ * ψ ⟨x, hx⟩ else 0) := by
    rw [← Finset.sum_range_reflect (fun x ↦
      if hx : k + 1 + x < 2 * k + 1 then
        antisymExtendOdd ψ ⟨k + 1 + x, hx⟩ * antisymExtendOdd ψ ⟨k + 1 + x, hx⟩
      else 0) k]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hx2 : k + 1 + (k - 1 - x) < 2 * k + 1 := by omega
    simp only [hx, hx2, ↓reduceDIte]
    have hgt : k < (⟨k + 1 + (k - 1 - x), hx2⟩ : Fin (2 * k + 1)).1 := by simp; omega
    rw [antisymExtendOdd_apply_gt ψ _ hgt]
    have hidx : (⟨2 * k - (k + 1 + (k - 1 - x)), by omega⟩ : Fin k) = ⟨x, hx⟩ := by
      ext; simp; omega
    rw [hidx]
    ring
  rw [h1, hmid, h2]
  ring

private lemma stiffness1D_mulVec_antisymExtendOdd_lt {k : ℕ} (h : ℝ)
    (v : Fin (2 * k + 1) → ℝ) (ψ : Fin k → ℝ) (i : Fin k) :
    (stiffness1D h v *ᵥ antisymExtendOdd ψ) ⟨i.1, by omega⟩ =
      (halfStiffnessOdd k h (fun r : Fin k ↦ v ⟨r.1, by omega⟩) *ᵥ ψ) i := by
  rw [halfStiffnessOdd_def, stiffness1D_mulVec_apply, stiffness1D_mulVec_apply]
  rw [antisymExtendOdd_apply_lt ψ _ i.2]
  have hleft :
      (if hj0 : 0 < (⟨i.1, by omega⟩ : Fin (2 * k + 1)).1 then
        (-1 / (2 * h ^ 2)) *
          antisymExtendOdd ψ ⟨(⟨i.1, by omega⟩ : Fin (2 * k + 1)).1 - 1, by omega⟩
      else 0) =
      if hi0 : 0 < i.1 then (-1 / (2 * h ^ 2)) * ψ ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hi0
    · rw [antisymExtendOdd_apply_lt ψ _ (by simp; omega)]
    · rfl
  have hjn : (⟨i.1, by omega⟩ : Fin (2 * k + 1)).1 + 1 < 2 * k + 1 := by simp; omega
  simp only [hjn, ↓reduceDIte]
  have hright :
      (-1 / (2 * h ^ 2)) *
        antisymExtendOdd ψ ⟨(⟨i.1, by omega⟩ : Fin (2 * k + 1)).1 + 1, hjn⟩ =
      if hik : i.1 + 1 < k then (-1 / (2 * h ^ 2)) * ψ ⟨i.1 + 1, hik⟩ else 0 := by
    by_cases hik : i.1 + 1 < k
    · simp only [hik, ↓reduceDIte]
      rw [antisymExtendOdd_apply_lt ψ _ (by simp; omega)]
    · simp only [hik, ↓reduceDIte]
      have hmid_idx : (⟨(⟨i.1, by omega⟩ : Fin (2 * k + 1)).1 + 1, hjn⟩ : Fin (2 * k + 1)) =
          ⟨k, by omega⟩ := by ext; simp; omega
      rw [hmid_idx, antisymExtendOdd_apply_mid, mul_zero]
  rw [hleft, hright]

private lemma stiffness1D_mulVec_antisymExtendOdd_mid {k : ℕ} (h : ℝ)
    (v : Fin (2 * k + 1) → ℝ) (ψ : Fin k → ℝ) :
    (stiffness1D h v *ᵥ antisymExtendOdd ψ) ⟨k, by omega⟩ = 0 := by
  cases k with
  | zero =>
    rw [stiffness1D_mulVec_apply, antisymExtendOdd_apply_mid]
    simp
  | succ k =>
    rw [stiffness1D_mulVec_apply, antisymExtendOdd_apply_mid, mul_zero, add_zero]
    have hj0 : 0 < (⟨k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)).1 := by simp
    have hjn : (⟨k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)).1 + 1 < 2 * (k + 1) + 1 := by
      simp
    simp only [hj0, hjn, ↓reduceDIte]
    have hleft_val : antisymExtendOdd ψ ⟨k + 1 - 1, by omega⟩ = ψ ⟨k, by omega⟩ := by
      rw [antisymExtendOdd_apply_lt ψ _ (by simp)]
      rfl
    have hright_val : antisymExtendOdd ψ ⟨k + 1 + 1, hjn⟩ = -ψ ⟨k, by omega⟩ := by
      rw [antisymExtendOdd_apply_gt ψ _ (by simp)]
      have hidx : (⟨2 * (k + 1) - (k + 1 + 1), by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by
        ext; simp; omega
      rw [hidx]
    rw [hleft_val, hright_val]
    ring

private lemma stiffness1D_mulVec_antisymExtendOdd_gt {k : ℕ} (h : ℝ)
    {v : Fin (2 * k + 1) → ℝ} (hv_symm : ∀ j : Fin (2 * k + 1), v j = v ⟨2 * k - j.1, by omega⟩)
    (ψ : Fin k → ℝ) (j : Fin (2 * k + 1)) (hj : k < j.1) :
    (stiffness1D h v *ᵥ antisymExtendOdd ψ) j =
      -(stiffness1D h v *ᵥ antisymExtendOdd ψ) ⟨2 * k - j.1, by omega⟩ := by
  let m : ℕ := j.1
  have hm_lt : m < 2 * k + 1 := j.2
  have hk_lt_m : k < m := hj
  let j' : Fin (2 * k + 1) := ⟨2 * k - m, by omega⟩
  change (stiffness1D h v *ᵥ antisymExtendOdd ψ) j =
    -(stiffness1D h v *ᵥ antisymExtendOdd ψ) j'
  rw [stiffness1D_mulVec_apply, stiffness1D_mulVec_apply]
  have hself : antisymExtendOdd ψ j = -antisymExtendOdd ψ j' :=
    antisymExtendOdd_antisym ψ j
  have hvj : v j = v j' := hv_symm j
  have hj0 : 0 < j.1 := by dsimp [m] at hk_lt_m; omega
  have hj'n : j'.1 + 1 < 2 * k + 1 := by dsimp [j']; omega
  simp only [hj0, hj'n, ↓reduceDIte]
  have hleft_to_right :
      (-1 / (2 * h ^ 2)) * antisymExtendOdd ψ ⟨j.1 - 1, by omega⟩ =
      -((-1 / (2 * h ^ 2)) * antisymExtendOdd ψ ⟨j'.1 + 1, hj'n⟩) := by
    have hanti := antisymExtendOdd_antisym ψ ⟨j.1 - 1, by omega⟩
    have hidx : (⟨2 * k - (j.1 - 1), by omega⟩ : Fin (2 * k + 1)) = ⟨j'.1 + 1, hj'n⟩ := by
      ext; dsimp [j', m] at hm_lt hk_lt_m ⊢; omega
    rw [hanti, hidx]
    ring
  have hright_to_left :
      (if hjn : j.1 + 1 < 2 * k + 1 then (-1 / (2 * h ^ 2)) * antisymExtendOdd ψ ⟨j.1 + 1, hjn⟩
      else 0) =
      -(if hj'0 : 0 < j'.1 then (-1 / (2 * h ^ 2)) * antisymExtendOdd ψ ⟨j'.1 - 1, by omega⟩
      else 0) := by
    by_cases hjn : j.1 + 1 < 2 * k + 1
    · have hj'0 : 0 < j'.1 := by dsimp [j', m] at hjn ⊢; omega
      simp only [hjn, hj'0, ↓reduceDIte]
      have hanti := antisymExtendOdd_antisym ψ ⟨j.1 + 1, hjn⟩
      have hidx : (⟨2 * k - (j.1 + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨j'.1 - 1, by omega⟩ := by
        ext; dsimp [j', m] at hjn ⊢; omega
      rw [hanti, hidx]
      ring
    · have hj'0 : ¬ 0 < j'.1 := by dsimp [j', m] at hm_lt hjn ⊢; omega
      simp only [hjn, hj'0, ↓reduceDIte, neg_zero]
  rw [hself, hvj, hleft_to_right, hright_to_left]
  ring

/-- Antisymmetric extension of `ψ : Fin k → ℝ` to `Fin (2 * k)`:
`(ψ 0, ..., ψ (k - 1), -ψ (k - 1), ..., -ψ 0)`. -/
@[expose] def antisymExtendEven {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k)) : ℝ :=
  if hj : j.1 < k then ψ ⟨j.1, hj⟩
  else -ψ ⟨2 * k - 1 - j.1, by omega⟩

theorem antisymExtendEven_def {k : ℕ} (ψ : Fin k → ℝ) :
    antisymExtendEven ψ = fun j : Fin (2 * k) ↦
      if hj : j.1 < k then ψ ⟨j.1, hj⟩
      else -ψ ⟨2 * k - 1 - j.1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem antisymExtendEven_apply_lt {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k)) (hj : j.1 < k) :
    antisymExtendEven ψ j = ψ ⟨j.1, hj⟩ := by
  simp [antisymExtendEven_def, hj]

@[simp, grind =]
theorem antisymExtendEven_apply_ge {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k)) (hj : k ≤ j.1) :
    antisymExtendEven ψ j = -ψ ⟨2 * k - 1 - j.1, by omega⟩ := by
  have hnot : ¬ j.1 < k := by omega
  simp [antisymExtendEven_def, hnot]

theorem antisymExtendEven_antisym {k : ℕ} (ψ : Fin k → ℝ) (j : Fin (2 * k)) :
    antisymExtendEven ψ j = -antisymExtendEven ψ ⟨2 * k - 1 - j.1, by omega⟩ := by
  by_cases h1 : j.1 < k
  · have h2 : k ≤ 2 * k - 1 - j.1 := by omega
    rw [antisymExtendEven_apply_lt ψ j h1,
      antisymExtendEven_apply_ge ψ ⟨2 * k - 1 - j.1, by omega⟩ h2]
    have hidx : (⟨2 * k - 1 - (2 * k - 1 - j.1), by omega⟩ : Fin k) = ⟨j.1, h1⟩ := by
      ext; simp; omega
    rw [hidx, neg_neg]
  · have h2 : k ≤ j.1 := by omega
    have h3 : 2 * k - 1 - j.1 < k := by omega
    rw [antisymExtendEven_apply_ge ψ j h2,
      antisymExtendEven_apply_lt ψ ⟨2 * k - 1 - j.1, by omega⟩ h3]

theorem eq_antisymExtendEven_of_antisym {k : ℕ} {φ : Fin (2 * k) → ℝ}
    (hanti : ∀ j : Fin (2 * k), φ j = -φ ⟨2 * k - 1 - j.1, by omega⟩) :
    φ = antisymExtendEven (fun i : Fin k ↦ φ ⟨i.1, by omega⟩) := by
  ext j
  by_cases h1 : j.1 < k
  · simp [h1]
  · rw [antisymExtendEven_apply_ge _ j (by omega), hanti j]

theorem dotProduct_antisymExtendEven {k : ℕ} (ψ : Fin k → ℝ) :
    dotProduct (antisymExtendEven ψ) (antisymExtendEven ψ) = 2 * dotProduct ψ ψ := by
  rw [dotProduct, dotProduct, fin_sum_eq_range, fin_sum_eq_range]
  have hsplit : ∑ x ∈ Finset.range (2 * k),
      (if hx : x < 2 * k then
        antisymExtendEven ψ ⟨x, hx⟩ * antisymExtendEven ψ ⟨x, hx⟩
      else 0) =
      (∑ x ∈ Finset.range k,
        if hx : x < 2 * k then
          antisymExtendEven ψ ⟨x, hx⟩ * antisymExtendEven ψ ⟨x, hx⟩
        else 0) +
      ∑ x ∈ Finset.range k,
        if hx : k + x < 2 * k then
          antisymExtendEven ψ ⟨k + x, hx⟩ * antisymExtendEven ψ ⟨k + x, hx⟩
        else 0 := by
    have heq : 2 * k = k + k := by omega
    conv_lhs => arg 1; rw [heq]
    rw [Finset.sum_range_add]
  rw [hsplit]
  have h1 : ∑ x ∈ Finset.range k,
      (if hx : x < 2 * k then
        antisymExtendEven ψ ⟨x, hx⟩ * antisymExtendEven ψ ⟨x, hx⟩
      else 0) =
      ∑ x ∈ Finset.range k, (if hx : x < k then ψ ⟨x, hx⟩ * ψ ⟨x, hx⟩ else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hx2 : x < 2 * k := by omega
    simp only [hx, hx2, ↓reduceDIte]
    rw [antisymExtendEven_apply_lt ψ _ hx]
  have h2 : ∑ x ∈ Finset.range k,
      (if hx : k + x < 2 * k then
        antisymExtendEven ψ ⟨k + x, hx⟩ * antisymExtendEven ψ ⟨k + x, hx⟩
      else 0) =
      ∑ x ∈ Finset.range k, (if hx : x < k then ψ ⟨x, hx⟩ * ψ ⟨x, hx⟩ else 0) := by
    rw [← Finset.sum_range_reflect (fun x ↦
      if hx : k + x < 2 * k then
        antisymExtendEven ψ ⟨k + x, hx⟩ * antisymExtendEven ψ ⟨k + x, hx⟩
      else 0) k]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hx2 : k + (k - 1 - x) < 2 * k := by omega
    simp only [hx, hx2, ↓reduceDIte]
    have hge : k ≤ (⟨k + (k - 1 - x), hx2⟩ : Fin (2 * k)).1 := by simp
    rw [antisymExtendEven_apply_ge ψ _ hge]
    have hidx : (⟨2 * k - 1 - (k + (k - 1 - x)), by omega⟩ : Fin k) = ⟨x, hx⟩ := by
      ext; simp; omega
    rw [hidx]
    ring
  rw [h1, h2]
  ring

private lemma stiffness1D_mulVec_antisymExtendEven_lt {k : ℕ} (h : ℝ)
    (v : Fin (2 * k) → ℝ) (ψ : Fin k → ℝ) (i : Fin k) :
    (stiffness1D h v *ᵥ antisymExtendEven ψ) ⟨i.1, by omega⟩ =
      (halfStiffnessEven k h (fun r : Fin k ↦ v ⟨r.1, by omega⟩) *ᵥ ψ) i := by
  have hdiag_vec : (halfStiffnessEven k h (fun r : Fin k ↦ v ⟨r.1, by omega⟩) *ᵥ ψ) i =
      (stiffness1D h (fun r : Fin k ↦ v ⟨r.1, by omega⟩) *ᵥ ψ) i +
        (if i.1 + 1 = k then (1 / (2 * h ^ 2)) * ψ i else 0) := by
    rw [halfStiffnessEven_def, add_mulVec, Pi.add_apply, mulVec_diagonal]
    split_ifs <;> ring
  rw [hdiag_vec, stiffness1D_mulVec_apply, stiffness1D_mulVec_apply]
  rw [antisymExtendEven_apply_lt ψ _ i.2]
  have hleft :
      (if hj0 : 0 < (⟨i.1, by omega⟩ : Fin (2 * k)).1 then
        (-1 / (2 * h ^ 2)) *
          antisymExtendEven ψ ⟨(⟨i.1, by omega⟩ : Fin (2 * k)).1 - 1, by omega⟩
      else 0) =
      if hi0 : 0 < i.1 then (-1 / (2 * h ^ 2)) * ψ ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hi0
    · rw [antisymExtendEven_apply_lt ψ _ (by simp; omega)]
    · rfl
  rw [hleft]
  have hjn : (⟨i.1, by omega⟩ : Fin (2 * k)).1 + 1 < 2 * k := by simp; omega
  simp only [hjn, ↓reduceDIte]
  by_cases hik : i.1 + 1 < k
  · have hnot_last : i.1 + 1 ≠ k := by omega
    simp only [hik, ↓reduceDIte, hnot_last, ↓reduceIte]
    rw [antisymExtendEven_apply_lt ψ _ (by simp; omega)]
    have hidx : (⟨i.1 + 1, by omega⟩ : Fin k) = ⟨i.1 + 1, hik⟩ := rfl
    rw [hidx, add_zero]
  · have hlast : i.1 + 1 = k := by have := i.2; omega
    simp only [hlast, ↓reduceIte, lt_irrefl, ↓reduceDIte]
    rw [antisymExtendEven_apply_ge ψ _ (le_refl k)]
    have hidx : (⟨2 * k - 1 - k, by omega⟩ : Fin k) = i := by
      ext; simp; omega
    rw [hidx]
    ring

private lemma stiffness1D_mulVec_antisymExtendEven_ge {k : ℕ} (h : ℝ)
    {v : Fin (2 * k) → ℝ} (hv_symm : ∀ j : Fin (2 * k), v j = v ⟨2 * k - 1 - j.1, by omega⟩)
    (ψ : Fin k → ℝ) (j : Fin (2 * k)) (hj : k ≤ j.1) :
    (stiffness1D h v *ᵥ antisymExtendEven ψ) j =
      -(stiffness1D h v *ᵥ antisymExtendEven ψ) ⟨2 * k - 1 - j.1, by omega⟩ := by
  let m : ℕ := j.1
  have hm_lt : m < 2 * k := j.2
  have hk_le_m : k ≤ m := hj
  let j' : Fin (2 * k) := ⟨2 * k - 1 - m, by omega⟩
  change (stiffness1D h v *ᵥ antisymExtendEven ψ) j =
    -(stiffness1D h v *ᵥ antisymExtendEven ψ) j'
  rw [stiffness1D_mulVec_apply, stiffness1D_mulVec_apply]
  have hself : antisymExtendEven ψ j = -antisymExtendEven ψ j' :=
    antisymExtendEven_antisym ψ j
  have hvj : v j = v j' := hv_symm j
  have hj0 : 0 < j.1 := by dsimp [m] at hk_le_m; omega
  have hj'n : j'.1 + 1 < 2 * k := by dsimp [j']; omega
  simp only [hj0, hj'n, ↓reduceDIte]
  have hleft_to_right :
      (-1 / (2 * h ^ 2)) * antisymExtendEven ψ ⟨j.1 - 1, by omega⟩ =
      -((-1 / (2 * h ^ 2)) * antisymExtendEven ψ ⟨j'.1 + 1, hj'n⟩) := by
    have hanti := antisymExtendEven_antisym ψ ⟨j.1 - 1, by omega⟩
    have hidx : (⟨2 * k - 1 - (j.1 - 1), by omega⟩ : Fin (2 * k)) = ⟨j'.1 + 1, hj'n⟩ := by
      ext; dsimp [j', m] at hm_lt hk_le_m ⊢; omega
    rw [hanti, hidx]
    ring
  have hright_to_left :
      (if hjn : j.1 + 1 < 2 * k then (-1 / (2 * h ^ 2)) * antisymExtendEven ψ ⟨j.1 + 1, hjn⟩
      else 0) =
      -(if hj'0 : 0 < j'.1 then (-1 / (2 * h ^ 2)) * antisymExtendEven ψ ⟨j'.1 - 1, by omega⟩
      else 0) := by
    by_cases hjn : j.1 + 1 < 2 * k
    · have hj'0 : 0 < j'.1 := by dsimp [j', m] at hjn ⊢; omega
      simp only [hjn, hj'0, ↓reduceDIte]
      have hanti := antisymExtendEven_antisym ψ ⟨j.1 + 1, hjn⟩
      have hidx : (⟨2 * k - 1 - (j.1 + 1), by omega⟩ : Fin (2 * k)) = ⟨j'.1 - 1, by omega⟩ := by
        ext; dsimp [j', m] at hjn ⊢; omega
      rw [hanti, hidx]
      ring
    · have hj'0 : ¬ 0 < j'.1 := by dsimp [j', m] at hm_lt hjn ⊢; omega
      simp only [hjn, hj'0, ↓reduceDIte, neg_zero]
  rw [hself, hvj, hleft_to_right, hright_to_left]
  ring

/-! ### 5. Repaired Theorem 2.6: Existence and Uniqueness of Antisymmetric Solutions -/

/-- **Theorem 2.6(i) (odd grid size `n = 2 * k + 1`)**:
for `1 ≤ k`, `0 < h`, `0 < β`, and symmetric nonnegative potential `v`, there exists a unique
1D discrete nonlinear eigenpair `(φ, λ)` satisfying `φ_j = -φ_{n - 1 - j}` (`j : Fin n`),
`φ_k = 0`, and `φ_j > 0` on the left half-grid `j.1 < k`. -/
theorem existsUnique_antisym_nonlinearEigenpair1D_odd {k : ℕ} (hk : 1 ≤ k)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) {v : Fin (2 * k + 1) → ℝ}
    (hv_nonneg : ∀ j, 0 ≤ v j)
    (hv_symm : ∀ j : Fin (2 * k + 1), v j = v ⟨2 * k - j.1, by omega⟩) :
    ∃! p : (Fin (2 * k + 1) → ℝ) × ℝ,
      IsNonlinearEigenpair1D (stiffness1D h v) β h p.1 p.2 ∧
      (∀ j : Fin (2 * k + 1), p.1 j = -p.1 ⟨2 * k - j.1, by omega⟩) ∧
      p.1 ⟨k, by omega⟩ = 0 ∧
      (∀ j : Fin (2 * k + 1), j.1 < k → 0 < p.1 j) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let vHalf : Fin k → ℝ := fun i ↦ v ⟨i.1, by omega⟩
  have hD2 : IsIrreducibleStieltjes (halfStiffnessOdd k h vHalf) :=
    isIrreducibleStieltjes_halfStiffnessOdd hk hh.ne' (fun i ↦ hv_nonneg _)
  have hc : 0 < 1 / (2 * h) := by positivity
  obtain ⟨⟨ψ₀, lam₀⟩, ⟨hψ₀_pos, hψ₀_eq, hψ₀_norm⟩, hψ₀_uniq⟩ :=
    existsUnique_pos_cubic_stieltjes hD2 hβ hc
  dsimp only at hψ₀_pos hψ₀_eq hψ₀_norm
  refine ⟨⟨antisymExtendOdd ψ₀, lam₀⟩, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · ext j
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecCube_apply]
    by_cases h1 : j.1 < k
    · have hstep := stiffness1D_mulVec_antisymExtendOdd_lt h v ψ₀ ⟨j.1, h1⟩
      rw [hstep, antisymExtendOdd_apply_lt ψ₀ j h1]
      have hrow := congr_fun hψ₀_eq ⟨j.1, h1⟩
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecCube_apply] at hrow
      linarith
    · by_cases h2 : k < j.1
      · rw [stiffness1D_mulVec_antisymExtendOdd_gt h hv_symm ψ₀ j h2,
          antisymExtendOdd_antisym ψ₀ j]
        have hlt : 2 * k - j.1 < k := by omega
        have hstep := stiffness1D_mulVec_antisymExtendOdd_lt h v ψ₀ ⟨2 * k - j.1, hlt⟩
        rw [hstep, antisymExtendOdd_apply_lt ψ₀ _ hlt]
        have hrow := congr_fun hψ₀_eq ⟨2 * k - j.1, hlt⟩
        simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          vecCube_apply] at hrow
        calc -((halfStiffnessOdd k h vHalf *ᵥ ψ₀) ⟨2 * k - j.1, hlt⟩) +
              β * (-ψ₀ ⟨2 * k - j.1, hlt⟩) ^ 3 - lam₀ * -ψ₀ ⟨2 * k - j.1, hlt⟩
            = -((halfStiffnessOdd k h vHalf *ᵥ ψ₀) ⟨2 * k - j.1, hlt⟩ +
                β * ψ₀ ⟨2 * k - j.1, hlt⟩ ^ 3 - lam₀ * ψ₀ ⟨2 * k - j.1, hlt⟩) := by ring
          _ = 0 := by linarith
      · have hmid : j = ⟨k, by omega⟩ := by ext; simp; omega
        rw [hmid, stiffness1D_mulVec_antisymExtendOdd_mid, antisymExtendOdd_apply_mid]
        ring
  · rw [dotProduct_antisymExtendOdd]
    have hnorm' : dotProduct ψ₀ ψ₀ = 1 / (2 * h) := by linarith
    rw [hnorm']
    have hh_ne : h ≠ 0 := hh.ne'
    field_simp
    ring
  · exact antisymExtendOdd_antisym ψ₀
  · exact antisymExtendOdd_apply_mid ψ₀
  · intro j hj
    dsimp only
    rw [antisymExtendOdd_apply_lt ψ₀ j hj]
    exact hψ₀_pos ⟨j.1, hj⟩
  · intro q hq
    obtain ⟨φ, lam⟩ := q
    obtain ⟨⟨heq, hnorm⟩, hanti, _, hpos⟩ := hq
    let ψ : Fin k → ℝ := fun i ↦ φ ⟨i.1, by omega⟩
    have hφ_ext : φ = antisymExtendOdd ψ := eq_antisymExtendOdd_of_antisym hanti
    have hψ_pos : ∀ i : Fin k, 0 < ψ i := fun i ↦ hpos ⟨i.1, by omega⟩ i.2
    have hψ_eq : halfStiffnessOdd k h vHalf *ᵥ ψ + β • vecCube ψ - lam • ψ = 0 := by
      ext i
      have hrow := congr_fun heq ⟨i.1, by omega⟩
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecCube_apply] at hrow ⊢
      rw [hφ_ext, stiffness1D_mulVec_antisymExtendOdd_lt, antisymExtendOdd_apply_lt ψ _ i.2]
        at hrow
      exact hrow
    have hψ_norm : 1 / 2 * (1 / (2 * h) - dotProduct ψ ψ) = 0 := by
      rw [hφ_ext, dotProduct_antisymExtendOdd] at hnorm
      have hh_ne : h ≠ 0 := hh.ne'
      have hdot : 1 / h - 2 * dotProduct ψ ψ = 0 := by linarith
      have h2 : 2 * dotProduct ψ ψ = 1 / h := by linarith
      have hhalf : dotProduct ψ ψ = 1 / (2 * h) := by
        calc dotProduct ψ ψ = (2 * dotProduct ψ ψ) / 2 := by ring
          _ = (1 / h) / 2 := by rw [h2]
          _ = 1 / (2 * h) := by field_simp
      rw [hhalf]
      ring
    have hpair := hψ₀_uniq ⟨ψ, lam⟩ ⟨hψ_pos, hψ_eq, hψ_norm⟩
    have hψ_eq_ψ₀ : ψ = ψ₀ := congr_arg Prod.fst hpair
    have hlam_eq_lam₀ : lam = lam₀ := congr_arg Prod.snd hpair
    ext j
    · dsimp only
      rw [hφ_ext, hψ_eq_ψ₀]
    · exact hlam_eq_lam₀

/-- **Theorem 2.6(ii) (even grid size `n = 2 * k`)**:
for `1 ≤ k`, `0 < h`, `0 < β`, and symmetric nonnegative potential `v`, there exists a unique
1D discrete nonlinear eigenpair `(φ, λ)` satisfying `φ_j = -φ_{n - 1 - j}` (`j : Fin n`) and
`φ_j > 0` on the left half-grid `j.1 < k`. -/
theorem existsUnique_antisym_nonlinearEigenpair1D_even {k : ℕ} (hk : 1 ≤ k)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) {v : Fin (2 * k) → ℝ}
    (hv_nonneg : ∀ j, 0 ≤ v j)
    (hv_symm : ∀ j : Fin (2 * k), v j = v ⟨2 * k - 1 - j.1, by omega⟩) :
    ∃! p : (Fin (2 * k) → ℝ) × ℝ,
      IsNonlinearEigenpair1D (stiffness1D h v) β h p.1 p.2 ∧
      (∀ j : Fin (2 * k), p.1 j = -p.1 ⟨2 * k - 1 - j.1, by omega⟩) ∧
      (∀ j : Fin (2 * k), j.1 < k → 0 < p.1 j) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let vHalf : Fin k → ℝ := fun i ↦ v ⟨i.1, by omega⟩
  have hD2 : IsIrreducibleStieltjes (halfStiffnessEven k h vHalf) :=
    isIrreducibleStieltjes_halfStiffnessEven hk hh.ne' (fun i ↦ hv_nonneg _)
  have hc : 0 < 1 / (2 * h) := by positivity
  obtain ⟨⟨ψ₀, lam₀⟩, ⟨hψ₀_pos, hψ₀_eq, hψ₀_norm⟩, hψ₀_uniq⟩ :=
    existsUnique_pos_cubic_stieltjes hD2 hβ hc
  dsimp only at hψ₀_pos hψ₀_eq hψ₀_norm
  refine ⟨⟨antisymExtendEven ψ₀, lam₀⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · ext j
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecCube_apply]
    by_cases h1 : j.1 < k
    · have hstep := stiffness1D_mulVec_antisymExtendEven_lt h v ψ₀ ⟨j.1, h1⟩
      rw [hstep, antisymExtendEven_apply_lt ψ₀ j h1]
      have hrow := congr_fun hψ₀_eq ⟨j.1, h1⟩
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecCube_apply] at hrow
      linarith
    · have h2 : k ≤ j.1 := by omega
      rw [stiffness1D_mulVec_antisymExtendEven_ge h hv_symm ψ₀ j h2,
        antisymExtendEven_antisym ψ₀ j]
      have hlt : 2 * k - 1 - j.1 < k := by omega
      have hstep := stiffness1D_mulVec_antisymExtendEven_lt h v ψ₀ ⟨2 * k - 1 - j.1, hlt⟩
      rw [hstep, antisymExtendEven_apply_lt ψ₀ _ hlt]
      have hrow := congr_fun hψ₀_eq ⟨2 * k - 1 - j.1, hlt⟩
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecCube_apply] at hrow
      calc -((halfStiffnessEven k h vHalf *ᵥ ψ₀) ⟨2 * k - 1 - j.1, hlt⟩) +
            β * (-ψ₀ ⟨2 * k - 1 - j.1, hlt⟩) ^ 3 - lam₀ * -ψ₀ ⟨2 * k - 1 - j.1, hlt⟩
          = -((halfStiffnessEven k h vHalf *ᵥ ψ₀) ⟨2 * k - 1 - j.1, hlt⟩ +
              β * ψ₀ ⟨2 * k - 1 - j.1, hlt⟩ ^ 3 - lam₀ * ψ₀ ⟨2 * k - 1 - j.1, hlt⟩) := by ring
        _ = 0 := by linarith
  · rw [dotProduct_antisymExtendEven]
    have hnorm' : dotProduct ψ₀ ψ₀ = 1 / (2 * h) := by linarith
    rw [hnorm']
    have hh_ne : h ≠ 0 := hh.ne'
    field_simp
    ring
  · exact antisymExtendEven_antisym ψ₀
  · intro j hj
    dsimp only
    rw [antisymExtendEven_apply_lt ψ₀ j hj]
    exact hψ₀_pos ⟨j.1, hj⟩
  · intro q hq
    obtain ⟨φ, lam⟩ := q
    obtain ⟨⟨heq, hnorm⟩, hanti, hpos⟩ := hq
    let ψ : Fin k → ℝ := fun i ↦ φ ⟨i.1, by omega⟩
    have hφ_ext : φ = antisymExtendEven ψ := eq_antisymExtendEven_of_antisym hanti
    have hψ_pos : ∀ i : Fin k, 0 < ψ i := fun i ↦ hpos ⟨i.1, by omega⟩ i.2
    have hψ_eq : halfStiffnessEven k h vHalf *ᵥ ψ + β • vecCube ψ - lam • ψ = 0 := by
      ext i
      have hrow := congr_fun heq ⟨i.1, by omega⟩
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecCube_apply] at hrow ⊢
      rw [hφ_ext, stiffness1D_mulVec_antisymExtendEven_lt, antisymExtendEven_apply_lt ψ _ i.2]
        at hrow
      exact hrow
    have hψ_norm : 1 / 2 * (1 / (2 * h) - dotProduct ψ ψ) = 0 := by
      rw [hφ_ext, dotProduct_antisymExtendEven] at hnorm
      have hh_ne : h ≠ 0 := hh.ne'
      have hdot : 1 / h - 2 * dotProduct ψ ψ = 0 := by linarith
      have h2 : 2 * dotProduct ψ ψ = 1 / h := by linarith
      have hhalf : dotProduct ψ ψ = 1 / (2 * h) := by
        calc dotProduct ψ ψ = (2 * dotProduct ψ ψ) / 2 := by ring
          _ = (1 / h) / 2 := by rw [h2]
          _ = 1 / (2 * h) := by field_simp
      rw [hhalf]
      ring
    have hpair := hψ₀_uniq ⟨ψ, lam⟩ ⟨hψ_pos, hψ_eq, hψ_norm⟩
    have hψ_eq_ψ₀ : ψ = ψ₀ := congr_arg Prod.fst hpair
    have hlam_eq_lam₀ : lam = lam₀ := congr_arg Prod.snd hpair
    ext j
    · dsimp only
      rw [hφ_ext, hψ_eq_ψ₀]
    · exact hlam_eq_lam₀

/-! ### 6. Harmonic Potential Instantiation on `[-a, a]` -/

/-- Symmetry of the uniform interior grid `gridPoint1D (-a) a n` on `[-a, a]`:
`x_j = -x_{n - 1 - j}`. -/
theorem gridPoint1D_neg_symm (a : ℝ) (n : ℕ) (j : Fin n) :
    gridPoint1D (-a) a n j = -gridPoint1D (-a) a n ⟨n - 1 - j.1, by omega⟩ := by
  simp only [gridPoint1D_def, stepSize1D_def]
  have hcast : ((⟨n - 1 - j.1, by omega⟩ : Fin n).1 : ℝ) + 1 = (n : ℝ) - (j.1 : ℝ) := by
    have hj : j.1 ≤ n - 1 := by omega
    have hn1 : 1 ≤ n := by omega
    simp only
    rw [Nat.cast_sub hj, Nat.cast_sub hn1]
    push_cast
    ring
  rw [hcast]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **Theorem 2.6(i) on `Ω = [-a, a]` with harmonic potential `V(x) = (1/2) x^2`**
(Eq. (30)). -/
theorem existsUnique_antisym_harmonic1D_odd {k : ℕ} (hk : 1 ≤ k) {a β : ℝ} (ha : 0 < a)
    (hβ : 0 < β) :
    let n := 2 * k + 1
    let h := stepSize1D (-a) a n
    let v : Fin n → ℝ := fun j ↦ (1 / 2 : ℝ) * (gridPoint1D (-a) a n j) ^ 2
    ∃! p : (Fin n → ℝ) × ℝ,
      IsNonlinearEigenpair1D (stiffness1D h v) β h p.1 p.2 ∧
      (∀ j : Fin n, p.1 j = -p.1 ⟨n - 1 - j.1, by omega⟩) ∧
      p.1 ⟨k, by omega⟩ = 0 ∧
      (∀ j : Fin n, j.1 < k → 0 < p.1 j) := by
  dsimp only
  have hh : 0 < stepSize1D (-a) a (2 * k + 1) := stepSize1D_pos (by linarith) (2 * k + 1)
  refine existsUnique_antisym_nonlinearEigenpair1D_odd hk hh hβ (fun j ↦ by positivity) ?_
  intro j
  rw [gridPoint1D_neg_symm a (2 * k + 1) j]
  have hidx : (⟨2 * k + 1 - 1 - j.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k - j.1, by omega⟩ := by
    ext; simp
  rw [hidx]
  ring

/-- **Theorem 2.6(ii) on `Ω = [-a, a]` with harmonic potential `V(x) = (1/2) x^2`**
(Eq. (35)). -/
theorem existsUnique_antisym_harmonic1D_even {k : ℕ} (hk : 1 ≤ k) {a β : ℝ} (ha : 0 < a)
    (hβ : 0 < β) :
    let n := 2 * k
    let h := stepSize1D (-a) a n
    let v : Fin n → ℝ := fun j ↦ (1 / 2 : ℝ) * (gridPoint1D (-a) a n j) ^ 2
    ∃! p : (Fin n → ℝ) × ℝ,
      IsNonlinearEigenpair1D (stiffness1D h v) β h p.1 p.2 ∧
      (∀ j : Fin n, p.1 j = -p.1 ⟨n - 1 - j.1, by omega⟩) ∧
      (∀ j : Fin n, j.1 < k → 0 < p.1 j) := by
  dsimp only
  have hh : 0 < stepSize1D (-a) a (2 * k) := stepSize1D_pos (by linarith) (2 * k)
  refine existsUnique_antisym_nonlinearEigenpair1D_even hk hh hβ (fun j ↦ by positivity) ?_
  intro j
  rw [gridPoint1D_neg_symm a (2 * k) j]
  ring

end Papers.arxiv_2101_09043
