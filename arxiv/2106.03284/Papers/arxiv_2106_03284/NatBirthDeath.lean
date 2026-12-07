module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2106_03284.DiscreteBDMatrix

/-!
# Semi-Infinite Birth-and-Death Generators, Stationary Laws, and Jacobi Operators

Formalization under standard Lean axioms of the algebraic operator framework of Section 3
(`Discrete time Birth and Death process`) of Ryu Sasaki, *Exactly solvable discrete time birth and
death processes*, `arXiv:2106.03284v1` (`main.tex`, lines 273–546),
on the semi-infinite lattice `ℕ` (`ℤ_{≥ 0}`):

1. **Continuous-time semi-infinite birth-and-death generator `L_{BD}` and time discretization**:
   `IsNatContBDRates`, `natContBDKernel`, tri-diagonality, column sum zero, inner and endpoint
   evolution equations, and `L = I + t_S L_{BD}` with common eigenvectors and `1 + t_S μ`
   eigenvalues (`IsNatContBDRates.isNatDiscreteBDRates_mul`, `natDiscreteBDKernel_mul_eq`,
   `natDiscreteBDKernel_mul_eigenvector_iff`).
2. **Difference operator `\widetilde{\mathcal H}`, ground state `\phi_0`, stationary distribution
   `\pi`, upper-bidiagonal annihilator `\mathcal A`, and symmetric Jacobi operator `\mathcal H`**:
   `natDiffOp`, uniqueness of eigenfunctions normalized at `0`, `natPhi0`, `natStationaryDist`
   (stationary for both `L_{BD}` and `L` independently of `t_S`), `natSymHamiltonianOp`,
   `natSymHamiltonianEntry`, `natUpperAOp`, `natUpperATransposeOp`, factorization
   `{}^t\mathcal A \circ \mathcal A = \mathcal H`, zero-mode identities `\mathcal A \phi_0 = 0`
   and `\mathcal H \phi_0 = 0`, and similarity relations `\mathcal H = \Phi \widetilde{\mathcal H}
   \Phi^{-1}` and `L_{BD} = -\Phi \mathcal H \Phi^{-1}`.

## Main declarations

* `Papers.arxiv_2106_03284.IsNatContBDRates`,
  `Papers.arxiv_2106_03284.natContBDKernel`,
  `Papers.arxiv_2106_03284.hasSum_col_natContBDKernel`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.isNatDiscreteBDRates_mul`,
  `Papers.arxiv_2106_03284.natDiscreteBDKernel_mul_eq`,
  `Papers.arxiv_2106_03284.natDiscreteBDKernel_mul_eigenvector_iff`.
* `Papers.arxiv_2106_03284.natDiffOp`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.eq_of_natDiffOp_eq`,
  `Papers.arxiv_2106_03284.natPhi0`,
  `Papers.arxiv_2106_03284.natStationaryDist`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.isNatProbDist_natStationaryDist`.
* `Papers.arxiv_2106_03284.natSymHamiltonianOp`,
  `Papers.arxiv_2106_03284.natSymHamiltonianEntry`,
  `Papers.arxiv_2106_03284.natUpperAOp`,
  `Papers.arxiv_2106_03284.natUpperATransposeOp`,
  `Papers.arxiv_2106_03284.natUpperATransposeOp_natUpperAOp`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.natUpperAOp_natPhi0`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.natSymHamiltonianOp_natPhi0`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.natSymHamiltonianOp_natPhi0_mul`,
  `Papers.arxiv_2106_03284.IsNatContBDRates.natMarkovStep_natContBDKernel_natPhi0_mul`.

## Source correspondence

`main.tex`, Section 3 (`\label{sec:dtbd}`, lines 273–546):
* `\label{bdeqformal}`,
  `\label{bdproconv}` (`lines 287–328`): `IsNatContBDRates`, `natContBDKernel`,
  `natContBDKernel_eq_zero_of_two_le_abs_sub`, `hasSum_col_natContBDKernel`,
  `natMarkovStep_natContBDKernel_succ`, `natMarkovStep_natContBDKernel_of_one_le`,
  `natMarkovStep_natContBDKernel_zero`.
* `\label{theo1}`, `\label{eigrel}` (`lines 333–351`):
  `IsNatContBDRates.isNatDiscreteBDRates_mul`,
  `IsNatContBDRates.isNatDiscreteBDRates_mul_of_le`, `natDiscreteBDKernel_mul_eq`,
  `natMarkovStep_natDiscreteBDKernel_mul_eq`, `natDiscreteBDKernel_mul_eigenvector_iff`.
* `\label{htdef}`, `\label{constsol}`
  (`lines 365–413`): `natDiffOp`, `natDiffOp_const`, `IsNatContBDRates.eq_of_natDiffOp_eq`,
  `IsNatContBDRates.apply_zero_ne_zero_of_natDiffOp_eq`.
* `\label{phi0def}`, `\label{LBDsol}`
  (`lines 419–546`): `natPhi0`, `natStationaryDist`, `natSymHamiltonianOp`,
  `natSymHamiltonianEntry`, `natUpperAOp`, `natUpperATransposeOp`,
  `natUpperATransposeOp_natUpperAOp`, `IsNatContBDRates.natUpperAOp_natPhi0`,
  `IsNatContBDRates.natSymHamiltonianOp_natPhi0`,
  `IsNatContBDRates.natContBDKernel_eq_neg_natPhi0_mul`,
  `IsNatContBDRates.natSymHamiltonianOp_natPhi0_mul`,
  `IsNatContBDRates.natMarkovStep_natContBDKernel_natPhi0_mul`,
  `IsNatContBDRates.natMarkovStep_natContBDKernel_natPhi0_mul_of_eig`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03284

open Finset
open scoped BigOperators

/-! ### 1. Continuous-time semi-infinite birth-and-death kernel and time discretization -/

section NatContinuousBD

variable {B D : ℕ → ℝ}

/-- Admissibility conditions for continuous-time birth-and-death rates `B` and `D` on the
semi-infinite lattice `ℕ`: reflecting boundary condition `D 0 = 0`, strict positivity of `B x`
for all `x`, and strict positivity of `D x` for all `x ≥ 1`. -/
def IsNatContBDRates (B D : ℕ → ℝ) : Prop :=
  D 0 = 0 ∧ (∀ x, 0 < B x) ∧ ∀ x, 1 ≤ x → 0 < D x

lemma isNatContBDRates_def (B D : ℕ → ℝ) :
    IsNatContBDRates B D = (D 0 = 0 ∧ (∀ x, 0 < B x) ∧ ∀ x, 1 ≤ x → 0 < D x) := by rfl

@[grind =] lemma isNatContBDRates_iff :
    IsNatContBDRates B D ↔ D 0 = 0 ∧ (∀ x, 0 < B x) ∧ ∀ x, 1 ≤ x → 0 < D x := by rfl

lemma IsNatContBDRates.D_zero (h : IsNatContBDRates B D) : D 0 = 0 := h.1
lemma IsNatContBDRates.B_pos (h : IsNatContBDRates B D) (x : ℕ) : 0 < B x := h.2.1 x
lemma IsNatContBDRates.D_pos (h : IsNatContBDRates B D) {x : ℕ} (hx : 1 ≤ x) : 0 < D x :=
  h.2.2 x hx
lemma IsNatContBDRates.B_nonneg (h : IsNatContBDRates B D) (x : ℕ) : 0 ≤ B x := (h.B_pos x).le

lemma IsNatContBDRates.D_nonneg (h : IsNatContBDRates B D) (x : ℕ) : 0 ≤ D x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp [h.D_zero]
  · exact (h.D_pos (Nat.one_le_iff_ne_zero.mpr hne)).le

lemma IsNatContBDRates.add_pos (h : IsNatContBDRates B D) (x : ℕ) : 0 < B x + D x :=
  add_pos_of_pos_of_nonneg (h.B_pos x) (h.D_nonneg x)

/-- Semi-infinite tri-diagonal continuous-time birth-and-death generator kernel `L_{BD}` on `ℕ`
with birth rates `B` (`y → y + 1`), death rates `D` (`y → y - 1`), and diagonal entries
`-B y - D y`. -/
def natContBDKernel (B D : ℕ → ℝ) (x y : ℕ) : ℝ :=
  if x = y then -B y - D y
  else if x = y + 1 then B y
  else if x + 1 = y then D y
  else 0

lemma natContBDKernel_def (B D : ℕ → ℝ) :
    natContBDKernel B D = fun x y ↦
      if x = y then -B y - D y
      else if x = y + 1 then B y
      else if x + 1 = y then D y
      else 0 := by rfl

lemma natContBDKernel_apply (B D : ℕ → ℝ) (x y : ℕ) :
    natContBDKernel B D x y =
      if x = y then -B y - D y
      else if x = y + 1 then B y
      else if x + 1 = y then D y
      else 0 := by rfl

@[simp, grind =]
lemma natContBDKernel_diag (B D : ℕ → ℝ) (x : ℕ) :
    natContBDKernel B D x x = -B x - D x := by simp [natContBDKernel_apply]

@[simp, grind =]
lemma natContBDKernel_succ_left (B D : ℕ → ℝ) (y : ℕ) :
    natContBDKernel B D (y + 1) y = B y := by simp [natContBDKernel_apply]

@[simp, grind =]
lemma natContBDKernel_succ_right (B D : ℕ → ℝ) (x : ℕ) :
    natContBDKernel B D x (x + 1) = D (x + 1) := by
  have h₀ : x ≠ x + 1 := by omega
  have h₁ : x ≠ x + 1 + 1 := by omega
  simp only [natContBDKernel_apply, h₀, h₁, ↓reduceIte]

lemma natContBDKernel_eq_zero_of_ne (B D : ℕ → ℝ) {x y : ℕ}
    (h₀ : x ≠ y) (h₁ : x ≠ y + 1) (h₂ : x + 1 ≠ y) :
    natContBDKernel B D x y = 0 := by
  simp only [natContBDKernel_apply, h₀, h₁, h₂, ↓reduceIte]

/-- Tri-diagonality of `natContBDKernel`: entries vanish whenever `2 ≤ |(x : ℤ) - (y : ℤ)|`. -/
theorem natContBDKernel_eq_zero_of_two_le_abs_sub (B D : ℕ → ℝ) {x y : ℕ}
    (h : 2 ≤ |(x : ℤ) - (y : ℤ)|) : natContBDKernel B D x y = 0 := by
  rcases abs_cases ((x : ℤ) - (y : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    · rw [hab] at h
      exact natContBDKernel_eq_zero_of_ne B D (by omega) (by omega) (by omega)

private lemma natContBDKernel_eq_add_three (B D : ℕ → ℝ) (x y : ℕ) :
    natContBDKernel B D x y =
      (if x = y then -B y - D y else 0) +
      (if x = y + 1 then B y else 0) +
      (if x + 1 = y then D y else 0) := by
  rw [natContBDKernel_apply]
  rcases eq_or_ne x y with rfl | hne
  · have h₁ : ¬ (x = x + 1) := by omega
    have h₂ : ¬ (x + 1 = x) := by omega
    simp only [↓reduceIte, h₁, h₂, add_zero]
  · simp only [hne, ↓reduceIte, zero_add]
    by_cases h₁ : x = y + 1
    · have h₂ : ¬ (y + 1 + 1 = y) := by omega
      simp only [h₁, h₂, ↓reduceIte, add_zero]
    · simp only [h₁, ↓reduceIte, zero_add]

/-- Every column of `natContBDKernel B D` has infinite sum `0` when `D 0 = 0`. -/
theorem hasSum_col_natContBDKernel (hD₀ : D 0 = 0) (y : ℕ) :
    HasSum (fun x ↦ natContBDKernel B D x y) 0 := by
  have hd := hasSum_ite_eq y (-B y - D y)
  have hsub := hasSum_ite_eq (y + 1) (B y)
  have hsup : HasSum (fun x ↦ if x + 1 = y then D y else 0) (D y) := by
    rcases y with _ | k
    · simp [hD₀]
    · have hiff : (fun x ↦ if x + 1 = k + 1 then D (k + 1) else 0) =
          fun x ↦ if x = k then D (k + 1) else 0 := by ext x; simp
      rw [hiff]; exact hasSum_ite_eq k (D (k + 1))
  have hsum := (hd.add hsub).add hsup
  have hfn : (fun x ↦ (if x = y then -B y - D y else 0) +
      (if x = y + 1 then B y else 0) + (if x + 1 = y then D y else 0)) =
      fun x ↦ natContBDKernel B D x y :=
    funext fun x ↦ (natContBDKernel_eq_add_three B D x y).symm
  have hval : -B y - D y + B y + D y = 0 := by ring
  rwa [hfn, hval] at hsum

/-- Inner-point action of `natContBDKernel` at `x + 1`. -/
@[grind =]
theorem natMarkovStep_natContBDKernel_succ (B D p : ℕ → ℝ) (x : ℕ) :
    natMarkovStep (natContBDKernel B D) p (x + 1) =
      -(B (x + 1) + D (x + 1)) * p (x + 1) + B x * p x + D (x + 2) * p (x + 2) := by
  rw [natMarkovStep_apply]
  have hfn : (fun y ↦ natContBDKernel B D (x + 1) y * p y) =
      fun y ↦ (if y = x + 1 then -(B (x + 1) + D (x + 1)) * p (x + 1) else 0) +
        (if y = x then B x * p x else 0) +
        (if y = x + 2 then D (x + 2) * p (x + 2) else 0) := by
    ext y
    rw [natContBDKernel_eq_add_three, right_distrib, right_distrib]
    have hd : (if x + 1 = y then -B y - D y else 0) * p y =
        if y = x + 1 then -(B (x + 1) + D (x + 1)) * p (x + 1) else 0 := by
      rcases eq_or_ne y (x + 1) with rfl | hne
      · simp only [↓reduceIte]; ring
      · simp [hne, Ne.symm hne]
    have hsub : (if x + 1 = y + 1 then B y else 0) * p y =
        if y = x then B x * p x else 0 := by
      rcases eq_or_ne y x with rfl | hne
      · simp
      · simp [hne, Ne.symm hne]
    have hsup : (if x + 1 + 1 = y then D y else 0) * p y =
        if y = x + 2 then D (x + 2) * p (x + 2) else 0 := by
      rcases eq_or_ne y (x + 2) with rfl | hne
      · simp
      · have hne' : x + 1 + 1 ≠ y := by omega
        simp [hne, hne']
    rw [hd, hsub, hsup]
  rw [hfn]
  exact (((hasSum_ite_eq (x + 1) (-(B (x + 1) + D (x + 1)) * p (x + 1))).add
    (hasSum_ite_eq x (B x * p x))).add
      (hasSum_ite_eq (x + 2) (D (x + 2) * p (x + 2)))).tsum_eq

/-- Inner-point action of `natContBDKernel` at any `x ≥ 1`. -/
theorem natMarkovStep_natContBDKernel_of_one_le (B D p : ℕ → ℝ) {x : ℕ} (hx : 1 ≤ x) :
    natMarkovStep (natContBDKernel B D) p x =
      -(B x + D x) * p x + B (x - 1) * p (x - 1) + D (x + 1) * p (x + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
  simpa using natMarkovStep_natContBDKernel_succ B D p k

/-- Left-endpoint (`0`) action of `natContBDKernel` when `D 0 = 0`. -/
theorem natMarkovStep_natContBDKernel_zero (hD₀ : D 0 = 0) (p : ℕ → ℝ) :
    natMarkovStep (natContBDKernel B D) p 0 = -B 0 * p 0 + D 1 * p 1 := by
  rw [natMarkovStep_apply]
  have hfn : (fun y ↦ natContBDKernel B D 0 y * p y) =
      fun y ↦ (if y = 0 then -B 0 * p 0 else 0) + (if y = 1 then D 1 * p 1 else 0) := by
    ext y
    rw [natContBDKernel_eq_add_three, right_distrib, right_distrib]
    have hd : (if 0 = y then -B y - D y else 0) * p y =
        if y = 0 then -B 0 * p 0 else 0 := by
      rcases eq_or_ne y 0 with rfl | hne
      · simp [hD₀]
      · simp [hne, Ne.symm hne]
    have hsub : (if 0 = y + 1 then B y else 0) * p y = 0 := by simp
    have hsup : (if 0 + 1 = y then D y else 0) * p y =
        if y = 1 then D 1 * p 1 else 0 := by
      rcases eq_or_ne y 1 with rfl | hne
      · simp
      · simp [hne, Ne.symm hne]
    rw [hd, hsub, hsup, add_zero]
  rw [hfn]
  exact ((hasSum_ite_eq 0 (-B 0 * p 0)).add (hasSum_ite_eq 1 (D 1 * p 1))).tsum_eq

/-- Scaling continuous-time birth-and-death rates `(B, D)` by `t_S > 0` satisfying
`t_S * (B x + D x) < 1` for all `x` produces admissible discrete-time birth-and-death rates. -/
theorem IsNatContBDRates.isNatDiscreteBDRates_mul (hBD : IsNatContBDRates B D) {t_S : ℝ}
    (ht : 0 < t_S) (hbnd : ∀ x, t_S * (B x + D x) < 1) :
    IsNatDiscreteBDRates (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) := by
  refine isNatDiscreteBDRates_iff.mpr
    ⟨by simp [hBD.D_zero], fun x ↦ mul_pos ht (hBD.B_pos x),
      fun x hx ↦ mul_pos ht (hBD.D_pos hx), fun x ↦ ?_⟩
  linarith [hbnd x]

/-- Bounded-rate form of time discretization: if `B x + D x ≤ M` for all `x` and `0 < t_S`
satisfies `t_S * M < 1`, then `(t_S * B, t_S * D)` are admissible discrete-time birth-and-death
rates on `ℕ`. -/
theorem IsNatContBDRates.isNatDiscreteBDRates_mul_of_le (hBD : IsNatContBDRates B D) {t_S M : ℝ}
    (ht : 0 < t_S) (hM : ∀ x, B x + D x ≤ M) (htM : t_S * M < 1) :
    IsNatDiscreteBDRates (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) :=
  hBD.isNatDiscreteBDRates_mul ht fun x ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM x) ht.le) htM

/-- Entrywise time-discretization relation `L = I + t_S · L_{BD}` on `ℕ`. -/
theorem natDiscreteBDKernel_mul_eq (B D : ℕ → ℝ) (t_S : ℝ) (x y : ℕ) :
    natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y =
      (if x = y then 1 else 0) + t_S * natContBDKernel B D x y := by
  rw [natDiscreteBDKernel_apply, natContBDKernel_apply]
  split_ifs <;> ring

private lemma summable_natContBDKernel_mul (B D p : ℕ → ℝ) (x : ℕ) :
    Summable (fun y ↦ natContBDKernel B D x y * p y) := by
  refine summable_of_ne_finset_zero (s := {x - 1, x, x + 1}) fun y hy ↦ ?_
  simp only [mem_insert, mem_singleton, not_or] at hy
  rw [natContBDKernel_eq_zero_of_ne B D (by omega) (by omega) (by omega), zero_mul]

/-- Operator time-discretization identity `(L p)(x) = p(x) + t_S (L_{BD} p)(x)` on `ℕ`. -/
theorem natMarkovStep_natDiscreteBDKernel_mul_eq (B D p : ℕ → ℝ) (t_S : ℝ) (x : ℕ) :
    natMarkovStep (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)) p x =
      p x + t_S * natMarkovStep (natContBDKernel B D) p x := by
  rw [natMarkovStep_apply, natMarkovStep_apply]
  have hfn : (fun y ↦ natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y * p y) =
      fun y ↦ (if y = x then p x else 0) + t_S * (natContBDKernel B D x y * p y) := by
    ext y
    rw [natDiscreteBDKernel_mul_eq]
    rcases eq_or_ne x y with rfl | hne
    · simp only [↓reduceIte]; ring
    · simp only [hne, Ne.symm hne, ↓reduceIte, zero_add]; ring
  have hcont_sum := summable_natContBDKernel_mul B D p x
  rw [hfn]
  exact ((hasSum_ite_eq x (p x)).add (hcont_sum.hasSum.mul_left t_S)).tsum_eq

/-- Eigenvector and eigenvalue correspondence between discrete-time and continuous-time
birth-and-death operators: for `t_S ≠ 0`, a sequence `v` is an eigenvector of `L` with eigenvalue
`1 + t_S * μ` if and only if `v` is an eigenvector of `L_{BD}` with eigenvalue `μ`. -/
theorem natDiscreteBDKernel_mul_eigenvector_iff (B D v : ℕ → ℝ) {t_S μ : ℝ} (ht : t_S ≠ 0) :
    (∀ x, natMarkovStep (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)) v x =
      (1 + t_S * μ) * v x) ↔
    ∀ x, natMarkovStep (natContBDKernel B D) v x = μ * v x := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x
    rw [natMarkovStep_natDiscreteBDKernel_mul_eq] at hx
    have hmul : t_S * natMarkovStep (natContBDKernel B D) v x = t_S * (μ * v x) := by linarith
    exact mul_left_cancel₀ ht hmul
  · rw [natMarkovStep_natDiscreteBDKernel_mul_eq, h x]; ring

end NatContinuousBD

/-! ### 2. Difference operator `\widetilde{\mathcal H}`, ground state `\phi_0`, stationary law
`\pi`, annihilator `\mathcal A`, and symmetric Jacobi operator `\mathcal H` -/

section NatHamiltonian

variable {B D : ℕ → ℝ}

/-- Difference operator `\widetilde{\mathcal H}` on `ℕ`:
`(\widetilde{\mathcal H} u)(x) = B(x)(u(x) - u(x + 1)) + D(x)(u(x) - u(x - 1))`. -/
def natDiffOp (B D u : ℕ → ℝ) (x : ℕ) : ℝ :=
  B x * (u x - u (x + 1)) + D x * (u x - u (x - 1))

lemma natDiffOp_def (B D u : ℕ → ℝ) :
    natDiffOp B D u = fun x ↦ B x * (u x - u (x + 1)) + D x * (u x - u (x - 1)) := by rfl

lemma natDiffOp_apply (B D u : ℕ → ℝ) (x : ℕ) :
    natDiffOp B D u x = B x * (u x - u (x + 1)) + D x * (u x - u (x - 1)) := by rfl

@[simp, grind =]
lemma natDiffOp_zero (hD₀ : D 0 = 0) (u : ℕ → ℝ) :
    natDiffOp B D u 0 = B 0 * (u 0 - u 1) := by simp [natDiffOp_apply, hD₀]

/-- Constant sequences lie in the kernel of `natDiffOp`. -/
@[simp]
lemma natDiffOp_const (B D : ℕ → ℝ) (c : ℝ) (x : ℕ) :
    natDiffOp B D (fun _ ↦ c) x = 0 := by simp [natDiffOp_apply]

/-- Uniqueness of solutions to `\widetilde{\mathcal H} u = E u` normalized at `x = 0`: any two
solutions with the same eigenvalue `E` and `u 0 = v 0` coincide everywhere on `ℕ`. -/
theorem IsNatContBDRates.eq_of_natDiffOp_eq (hBD : IsNatContBDRates B D) {u v : ℕ → ℝ} {E : ℝ}
    (hu : ∀ x, natDiffOp B D u x = E * u x) (hv : ∀ x, natDiffOp B D v x = E * v x)
    (h0 : u 0 = v 0) : u = v := by
  ext x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact h0
    · have hu0 := hu 0; have hv0 := hv 0
      rw [natDiffOp_zero hBD.D_zero] at hu0 hv0
      rw [h0] at hu0
      have hB : B 0 ≠ 0 := (hBD.B_pos 0).ne'
      have hsub : B 0 * (u 1 - v 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hB)
    · have hk : u k = v k := ih k (by omega)
      have hk1 : u (k + 1) = v (k + 1) := ih (k + 1) (by omega)
      have huk := hu (k + 1); have hvk := hv (k + 1)
      simp only [natDiffOp_apply, Nat.add_sub_cancel] at huk hvk
      rw [hk, hk1] at huk
      have hB : B (k + 1) ≠ 0 := (hBD.B_pos (k + 1)).ne'
      have hsub : B (k + 1) * (u (k + 2) - v (k + 2)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hB)

/-- Every nonzero eigenfunction `u` of `natDiffOp B D` satisfies `u 0 ≠ 0`. -/
theorem IsNatContBDRates.apply_zero_ne_zero_of_natDiffOp_eq (hBD : IsNatContBDRates B D)
    {u : ℕ → ℝ} {E : ℝ} (hu : ∀ x, natDiffOp B D u x = E * u x) (hne : u ≠ 0) : u 0 ≠ 0 :=
  fun h0 ↦ hne (hBD.eq_of_natDiffOp_eq hu (fun x ↦ by simp [natDiffOp_apply]) h0)

/-- Ground-state weight function `\phi_0(x) = \sqrt{\prod_{y < x} B(y)/D(y+1)}`. -/
noncomputable def natPhi0 (B D : ℕ → ℝ) (x : ℕ) : ℝ :=
  Real.sqrt (∏ y ∈ Finset.range x, (B y / D (y + 1)))

lemma natPhi0_def (B D : ℕ → ℝ) :
    natPhi0 B D = fun x ↦ Real.sqrt (∏ y ∈ Finset.range x, (B y / D (y + 1))) := by rfl

lemma natPhi0_apply (B D : ℕ → ℝ) (x : ℕ) :
    natPhi0 B D x = Real.sqrt (∏ y ∈ Finset.range x, (B y / D (y + 1))) := by rfl

@[simp, grind =]
lemma natPhi0_zero (B D : ℕ → ℝ) : natPhi0 B D 0 = 1 := by simp [natPhi0_apply]

lemma IsNatContBDRates.natPhi0_pos (hBD : IsNatContBDRates B D) (x : ℕ) : 0 < natPhi0 B D x := by
  rw [natPhi0_apply]
  exact Real.sqrt_pos.mpr (Finset.prod_pos fun y _ ↦ div_pos (hBD.B_pos y) (hBD.D_pos (by omega)))

lemma IsNatContBDRates.natPhi0_ne_zero (hBD : IsNatContBDRates B D) (x : ℕ) :
    natPhi0 B D x ≠ 0 := (hBD.natPhi0_pos x).ne'

lemma IsNatContBDRates.natPhi0_sq (hBD : IsNatContBDRates B D) (x : ℕ) :
    (natPhi0 B D x) ^ 2 = ∏ y ∈ Finset.range x, (B y / D (y + 1)) := by
  rw [natPhi0_apply]
  exact Real.sq_sqrt (Finset.prod_nonneg fun y _ ↦ div_nonneg (hBD.B_nonneg y) (hBD.D_nonneg _))

/-- One-step ratio `\phi_0(x + 1) = \phi_0(x) \sqrt{B(x)} / \sqrt{D(x + 1)}`. -/
theorem IsNatContBDRates.natPhi0_succ (hBD : IsNatContBDRates B D) (x : ℕ) :
    natPhi0 B D (x + 1) = natPhi0 B D x * (Real.sqrt (B x) / Real.sqrt (D (x + 1))) := by
  rw [natPhi0_apply, natPhi0_apply, Finset.prod_range_succ,
    Real.sqrt_mul (Finset.prod_nonneg fun y _ ↦ div_nonneg (hBD.B_nonneg y) (hBD.D_nonneg _)),
    Real.sqrt_div (hBD.B_nonneg x)]

/-- Zero-mode balance identity `\sqrt{B(x)}\phi_0(x) = \sqrt{D(x+1)}\phi_0(x+1)`. -/
theorem IsNatContBDRates.sqrt_mul_natPhi0_eq (hBD : IsNatContBDRates B D) (x : ℕ) :
    Real.sqrt (B x) * natPhi0 B D x = Real.sqrt (D (x + 1)) * natPhi0 B D (x + 1) := by
  rw [hBD.natPhi0_succ x]
  have hD : Real.sqrt (D (x + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hBD.D_pos (by omega))).ne'
  field_simp [hD]

/-- Invariance of `natPhi0` under positive time-step rescaling `(B, D) ↦ (t_S B, t_S D)`. -/
theorem natPhi0_mul_eq (B D : ℕ → ℝ) {t_S : ℝ} (ht : 0 < t_S) (x : ℕ) :
    natPhi0 (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x = natPhi0 B D x := by
  simp only [natPhi0_apply]
  congr 1
  exact Finset.prod_congr rfl fun y _ ↦ mul_div_mul_left _ _ ht.ne'

/-- Normalized stationary distribution `\pi(x) = \phi_0(x)^2 / \sum_{y=0}^\infty \phi_0(y)^2`. -/
noncomputable def natStationaryDist (B D : ℕ → ℝ) (x : ℕ) : ℝ :=
  (natPhi0 B D x) ^ 2 / ∑' y, (natPhi0 B D y) ^ 2

lemma natStationaryDist_def (B D : ℕ → ℝ) :
    natStationaryDist B D = fun x ↦ (natPhi0 B D x) ^ 2 / ∑' y, (natPhi0 B D y) ^ 2 := by rfl

lemma natStationaryDist_apply (B D : ℕ → ℝ) (x : ℕ) :
    natStationaryDist B D x = (natPhi0 B D x) ^ 2 / ∑' y, (natPhi0 B D y) ^ 2 := by rfl

lemma tsum_natPhi0_sq_pos (B D : ℕ → ℝ) (hsum : Summable fun x ↦ (natPhi0 B D x) ^ 2) :
    0 < ∑' x, (natPhi0 B D x) ^ 2 := by
  calc
    (0 : ℝ) < (natPhi0 B D 0) ^ 2 := by simp
    _ ≤ ∑' x, (natPhi0 B D x) ^ 2 := hsum.le_tsum 0 fun x _ ↦ sq_nonneg _

lemma IsNatContBDRates.tsum_natPhi0_sq_pos (_hBD : IsNatContBDRates B D)
    (hsum : Summable fun x ↦ (natPhi0 B D x) ^ 2) : 0 < ∑' x, (natPhi0 B D x) ^ 2 :=
  Papers.arxiv_2106_03284.tsum_natPhi0_sq_pos B D hsum

/-- Whenever `\phi_0` is square-summable on `ℕ`, `natStationaryDist B D` is a probability
distribution on `ℕ`. -/
theorem IsNatContBDRates.isNatProbDist_natStationaryDist (hBD : IsNatContBDRates B D)
    (hsum : Summable fun x ↦ (natPhi0 B D x) ^ 2) : IsNatProbDist (natStationaryDist B D) := by
  have hZ : 0 < ∑' y, (natPhi0 B D y) ^ 2 := hBD.tsum_natPhi0_sq_pos hsum
  have hfn : natStationaryDist B D =
      fun x ↦ (natPhi0 B D x) ^ 2 * (∑' y, (natPhi0 B D y) ^ 2)⁻¹ :=
    funext fun x ↦ by rw [natStationaryDist_apply, div_eq_mul_inv]
  refine isNatProbDist_iff_summable_and_tsum_eq_one.mpr
    ⟨fun x ↦ div_nonneg (sq_nonneg _) hZ.le, ?_, ?_⟩
  · rw [hfn]; exact hsum.mul_right _
  · rw [hfn, tsum_mul_right]; exact mul_inv_cancel₀ hZ.ne'

/-- Invariance of `natStationaryDist` under positive time-step rescaling
`(B, D) ↦ (t_S B, t_S D)`. -/
theorem natStationaryDist_mul_eq (B D : ℕ → ℝ) {t_S : ℝ} (ht : 0 < t_S) (x : ℕ) :
    natStationaryDist (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x = natStationaryDist B D x := by
  simp only [natStationaryDist_apply, natPhi0_mul_eq B D ht]

/-- Detailed balance for `natStationaryDist`: `B(x)\pi(x) = D(x+1)\pi(x+1)`. -/
theorem IsNatContBDRates.natStationaryDist_detailed_balance (hBD : IsNatContBDRates B D) (x : ℕ) :
    B x * natStationaryDist B D x = D (x + 1) * natStationaryDist B D (x + 1) := by
  simp only [natStationaryDist_apply, hBD.natPhi0_succ x, mul_pow, div_pow,
    Real.sq_sqrt (hBD.B_nonneg x), Real.sq_sqrt (hBD.D_nonneg (x + 1))]
  have hD : D (x + 1) ≠ 0 := (hBD.D_pos (by omega)).ne'
  field_simp [hD]

/-- Stationarity of `natStationaryDist` under the continuous-time generator `L_{BD}`:
`(L_{BD} \pi)(x) = 0`. -/
theorem IsNatContBDRates.natMarkovStep_natContBDKernel_natStationaryDist
    (hBD : IsNatContBDRates B D) (x : ℕ) :
    natMarkovStep (natContBDKernel B D) (natStationaryDist B D) x = 0 := by
  rcases x with _ | k
  · rw [natMarkovStep_natContBDKernel_zero hBD.D_zero]
    linarith [hBD.natStationaryDist_detailed_balance 0]
  · rw [natMarkovStep_natContBDKernel_succ]
    linarith [hBD.natStationaryDist_detailed_balance k,
      hBD.natStationaryDist_detailed_balance (k + 1)]

/-- Stationarity of `natStationaryDist` under the discrete-time transition kernel
`L = natDiscreteBDKernel (t_S B) (t_S D)`, independent of the step parameter `t_S`. -/
theorem IsNatContBDRates.natMarkovStep_natDiscreteBDKernel_natStationaryDist
    (hBD : IsNatContBDRates B D) (t_S : ℝ) (x : ℕ) :
    natMarkovStep (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z))
      (natStationaryDist B D) x = natStationaryDist B D x := by
  rw [natMarkovStep_natDiscreteBDKernel_mul_eq,
    hBD.natMarkovStep_natContBDKernel_natStationaryDist x]
  ring

/-- Real symmetric tri-diagonal Jacobi operator `\mathcal H` on `ℕ`:
`(\mathcal H \psi)(x) = (B(x)+D(x))\psi(x) - \sqrt{B(x)D(x+1)}\psi(x+1)
- \sqrt{B(x-1)D(x)}\psi(x-1)`. -/
noncomputable def natSymHamiltonianOp (B D ψ : ℕ → ℝ) (x : ℕ) : ℝ :=
  (B x + D x) * ψ x - Real.sqrt (B x * D (x + 1)) * ψ (x + 1) -
    if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * ψ (x - 1)

lemma natSymHamiltonianOp_def (B D ψ : ℕ → ℝ) :
    natSymHamiltonianOp B D ψ = fun x ↦
      (B x + D x) * ψ x - Real.sqrt (B x * D (x + 1)) * ψ (x + 1) -
        if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * ψ (x - 1) := by rfl

lemma natSymHamiltonianOp_apply (B D ψ : ℕ → ℝ) (x : ℕ) :
    natSymHamiltonianOp B D ψ x =
      (B x + D x) * ψ x - Real.sqrt (B x * D (x + 1)) * ψ (x + 1) -
        if x = 0 then 0 else Real.sqrt (B (x - 1) * D x) * ψ (x - 1) := by rfl

@[simp, grind =]
lemma natSymHamiltonianOp_zero (B D ψ : ℕ → ℝ) :
    natSymHamiltonianOp B D ψ 0 =
      (B 0 + D 0) * ψ 0 - Real.sqrt (B 0 * D 1) * ψ 1 := by
  simp [natSymHamiltonianOp_apply]

@[simp, grind =]
lemma natSymHamiltonianOp_succ (B D ψ : ℕ → ℝ) (k : ℕ) :
    natSymHamiltonianOp B D ψ (k + 1) =
      (B (k + 1) + D (k + 1)) * ψ (k + 1) -
        Real.sqrt (B (k + 1) * D (k + 2)) * ψ (k + 2) -
        Real.sqrt (B k * D (k + 1)) * ψ k := by
  simp [natSymHamiltonianOp_apply]

lemma natSymHamiltonianOp_add (B D φ ψ : ℕ → ℝ) (x : ℕ) :
    natSymHamiltonianOp B D (fun y ↦ φ y + ψ y) x =
      natSymHamiltonianOp B D φ x + natSymHamiltonianOp B D ψ x := by
  rcases x with _ | k <;> simp only [natSymHamiltonianOp_zero, natSymHamiltonianOp_succ] <;> ring

lemma natSymHamiltonianOp_const_mul (B D : ℕ → ℝ) (c : ℝ) (ψ : ℕ → ℝ) (x : ℕ) :
    natSymHamiltonianOp B D (fun y ↦ c * ψ y) x = c * natSymHamiltonianOp B D ψ x := by
  rcases x with _ | k <;> simp only [natSymHamiltonianOp_zero, natSymHamiltonianOp_succ] <;> ring

/-- Matrix entries `\mathcal H_{x, y}` of the symmetric Jacobi operator on `ℕ`. -/
noncomputable def natSymHamiltonianEntry (B D : ℕ → ℝ) (x y : ℕ) : ℝ :=
  if x = y then B x + D x
  else if x + 1 = y then -Real.sqrt (B x * D (x + 1))
  else if x = y + 1 then -Real.sqrt (B y * D (y + 1))
  else 0

lemma natSymHamiltonianEntry_def (B D : ℕ → ℝ) :
    natSymHamiltonianEntry B D = fun x y ↦
      if x = y then B x + D x
      else if x + 1 = y then -Real.sqrt (B x * D (x + 1))
      else if x = y + 1 then -Real.sqrt (B y * D (y + 1))
      else 0 := by rfl

lemma natSymHamiltonianEntry_apply (B D : ℕ → ℝ) (x y : ℕ) :
    natSymHamiltonianEntry B D x y =
      if x = y then B x + D x
      else if x + 1 = y then -Real.sqrt (B x * D (x + 1))
      else if x = y + 1 then -Real.sqrt (B y * D (y + 1))
      else 0 := by rfl

/-- Real symmetry `\mathcal H_{x, y} = \mathcal H_{y, x}` of `natSymHamiltonianEntry`. -/
theorem natSymHamiltonianEntry_symm (B D : ℕ → ℝ) (x y : ℕ) :
    natSymHamiltonianEntry B D x y = natSymHamiltonianEntry B D y x := by
  rw [natSymHamiltonianEntry_apply, natSymHamiltonianEntry_apply]
  rcases eq_or_ne x y with rfl | h0
  · simp
  · simp only [h0, Ne.symm h0, ↓reduceIte]
    by_cases h1 : x + 1 = y
    · subst h1
      have h2 : ¬ (x + 1 + 1 = x) := by omega
      simp only [↓reduceIte, h2]
    · by_cases h2 : x = y + 1
      · subst h2
        have h2' : ¬ (y + 1 + 1 = y) := by omega
        simp only [↓reduceIte, h2']
      · have h1' : ¬ (y + 1 = x) := fun h ↦ h2 h.symm
        have h2' : ¬ (y = x + 1) := fun h ↦ h1 h.symm
        simp only [h1, h2, h1', h2', ↓reduceIte]

/-- Upper-bidiagonal operator `\mathcal A` on `ℕ`:
`(\mathcal A \psi)(x) = \sqrt{B(x)} \psi(x) - \sqrt{D(x + 1)} \psi(x + 1)`. -/
noncomputable def natUpperAOp (B D ψ : ℕ → ℝ) (x : ℕ) : ℝ :=
  Real.sqrt (B x) * ψ x - Real.sqrt (D (x + 1)) * ψ (x + 1)

lemma natUpperAOp_def (B D ψ : ℕ → ℝ) :
    natUpperAOp B D ψ = fun x ↦ Real.sqrt (B x) * ψ x - Real.sqrt (D (x + 1)) * ψ (x + 1) := by rfl

@[simp, grind =]
lemma natUpperAOp_apply (B D ψ : ℕ → ℝ) (x : ℕ) :
    natUpperAOp B D ψ x = Real.sqrt (B x) * ψ x - Real.sqrt (D (x + 1)) * ψ (x + 1) := by rfl

/-- Formal transpose operator `{}^t\mathcal A` on `ℕ`:
`({}^t\mathcal A \xi)(x) = \sqrt{B(x)} \xi(x) - \sqrt{D(x)} \xi(x - 1)` (with the `x - 1` term
absent at `x = 0`). -/
noncomputable def natUpperATransposeOp (B D ξ : ℕ → ℝ) (x : ℕ) : ℝ :=
  Real.sqrt (B x) * ξ x - if x = 0 then 0 else Real.sqrt (D x) * ξ (x - 1)

lemma natUpperATransposeOp_def (B D ξ : ℕ → ℝ) :
    natUpperATransposeOp B D ξ =
      fun x ↦ Real.sqrt (B x) * ξ x - if x = 0 then 0 else Real.sqrt (D x) * ξ (x - 1) := by rfl

lemma natUpperATransposeOp_apply (B D ξ : ℕ → ℝ) (x : ℕ) :
    natUpperATransposeOp B D ξ x =
      Real.sqrt (B x) * ξ x - if x = 0 then 0 else Real.sqrt (D x) * ξ (x - 1) := by rfl

/-- Positive semi-definite operator factorization `\mathcal H = {}^t\mathcal A \circ \mathcal A`
on `ℕ` whenever `0 ≤ B x`, `0 ≤ D x`, and `D 0 = 0`. -/
theorem natUpperATransposeOp_natUpperAOp (hB : ∀ x, 0 ≤ B x) (hD : ∀ x, 0 ≤ D x) (hD₀ : D 0 = 0)
    (ψ : ℕ → ℝ) (x : ℕ) :
    natUpperATransposeOp B D (natUpperAOp B D ψ) x = natSymHamiltonianOp B D ψ x := by
  rcases x with _ | k
  · simp only [natUpperATransposeOp_apply, natUpperAOp_apply, ↓reduceIte, sub_zero,
      natSymHamiltonianOp_zero, hD₀, add_zero]
    rw [Real.sqrt_mul (hB 0)]
    have hsq : Real.sqrt (B 0) * Real.sqrt (B 0) = B 0 := Real.mul_self_sqrt (hB 0)
    calc
      Real.sqrt (B 0) * (Real.sqrt (B 0) * ψ 0 - Real.sqrt (D 1) * ψ 1)
        = (Real.sqrt (B 0) * Real.sqrt (B 0)) * ψ 0 -
            Real.sqrt (B 0) * Real.sqrt (D 1) * ψ 1 := by ring
      _ = B 0 * ψ 0 - Real.sqrt (B 0) * Real.sqrt (D 1) * ψ 1 := by rw [hsq]
  · simp only [natUpperATransposeOp_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      natUpperAOp_apply, natSymHamiltonianOp_succ]
    rw [Real.sqrt_mul (hB (k + 1)), Real.sqrt_mul (hB k)]
    have hsqB : Real.sqrt (B (k + 1)) * Real.sqrt (B (k + 1)) = B (k + 1) :=
      Real.mul_self_sqrt (hB (k + 1))
    have hsqD : Real.sqrt (D (k + 1)) * Real.sqrt (D (k + 1)) = D (k + 1) :=
      Real.mul_self_sqrt (hD (k + 1))
    calc
      Real.sqrt (B (k + 1)) *
          (Real.sqrt (B (k + 1)) * ψ (k + 1) - Real.sqrt (D (k + 2)) * ψ (k + 2)) -
          Real.sqrt (D (k + 1)) * (Real.sqrt (B k) * ψ k - Real.sqrt (D (k + 1)) * ψ (k + 1))
        = (Real.sqrt (B (k + 1)) * Real.sqrt (B (k + 1)) +
            Real.sqrt (D (k + 1)) * Real.sqrt (D (k + 1))) * ψ (k + 1) -
            Real.sqrt (B (k + 1)) * Real.sqrt (D (k + 2)) * ψ (k + 2) -
            Real.sqrt (B k) * Real.sqrt (D (k + 1)) * ψ k := by ring
      _ = (B (k + 1) + D (k + 1)) * ψ (k + 1) -
            Real.sqrt (B (k + 1)) * Real.sqrt (D (k + 2)) * ψ (k + 2) -
            Real.sqrt (B k) * Real.sqrt (D (k + 1)) * ψ k := by rw [hsqB, hsqD]

/-- The ground state `natPhi0 B D` is annihilated by the upper-bidiagonal operator `\mathcal A`:
`(\mathcal A \phi_0)(x) = 0`. -/
theorem IsNatContBDRates.natUpperAOp_natPhi0 (hBD : IsNatContBDRates B D) (x : ℕ) :
    natUpperAOp B D (natPhi0 B D) x = 0 := by
  rw [natUpperAOp_apply, hBD.sqrt_mul_natPhi0_eq x, sub_self]

private lemma IsNatContBDRates.sqrt_mul_natPhi0_succ (hBD : IsNatContBDRates B D) (k : ℕ) :
    Real.sqrt (B k * D (k + 1)) * natPhi0 B D (k + 1) = B k * natPhi0 B D k := by
  rw [hBD.natPhi0_succ k, Real.sqrt_mul (hBD.B_nonneg k)]
  have hD : Real.sqrt (D (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hBD.D_pos (by omega))).ne'
  have hsq : Real.sqrt (B k) * Real.sqrt (B k) = B k := Real.mul_self_sqrt (hBD.B_nonneg k)
  calc
    Real.sqrt (B k) * Real.sqrt (D (k + 1)) *
        (natPhi0 B D k * (Real.sqrt (B k) / Real.sqrt (D (k + 1))))
      = (Real.sqrt (B k) * Real.sqrt (B k)) *
          (Real.sqrt (D (k + 1)) / Real.sqrt (D (k + 1))) * natPhi0 B D k := by ring
    _ = B k * natPhi0 B D k := by rw [hsq, div_self hD]; ring

private lemma IsNatContBDRates.sqrt_mul_natPhi0_self (hBD : IsNatContBDRates B D) (k : ℕ) :
    Real.sqrt (B k * D (k + 1)) * natPhi0 B D k = D (k + 1) * natPhi0 B D (k + 1) := by
  rw [hBD.natPhi0_succ k, Real.sqrt_mul (hBD.B_nonneg k)]
  have hD : Real.sqrt (D (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hBD.D_pos (by omega))).ne'
  have hsq : Real.sqrt (D (k + 1)) * Real.sqrt (D (k + 1)) = D (k + 1) :=
    Real.mul_self_sqrt (hBD.D_nonneg (k + 1))
  calc
    Real.sqrt (B k) * Real.sqrt (D (k + 1)) * natPhi0 B D k
      = Real.sqrt (B k) * (Real.sqrt (D (k + 1)) * Real.sqrt (D (k + 1)) /
          Real.sqrt (D (k + 1))) * natPhi0 B D k := by rw [mul_div_cancel_right₀ _ hD]
    _ = D (k + 1) * (natPhi0 B D k * (Real.sqrt (B k) / Real.sqrt (D (k + 1)))) := by
        rw [hsq]; ring

/-- Entrywise similarity relation
`{L_{BD}}_{x, y} = -\phi_0(x) \mathcal H_{x, y} \phi_0(y)^{-1}`. -/
theorem IsNatContBDRates.natContBDKernel_eq_neg_natPhi0_mul (hBD : IsNatContBDRates B D)
    (x y : ℕ) :
    natContBDKernel B D x y =
      -natPhi0 B D x * natSymHamiltonianEntry B D x y * (natPhi0 B D y)⁻¹ := by
  rw [natContBDKernel_apply, natSymHamiltonianEntry_apply]
  rcases eq_or_ne x y with rfl | h0
  · have hinv : natPhi0 B D x * (natPhi0 B D x)⁻¹ = 1 := mul_inv_cancel₀ (hBD.natPhi0_ne_zero x)
    simp only [↓reduceIte]
    linear_combination (-B x - D x) * hinv.symm
  · simp only [h0, ↓reduceIte]
    by_cases h1 : x = y + 1
    · subst h1
      have h2 : ¬ (y + 1 + 1 = y) := by omega
      simp only [↓reduceIte, h2]
      have hrel := hBD.sqrt_mul_natPhi0_succ y
      calc
        B y = (B y * natPhi0 B D y) * (natPhi0 B D y)⁻¹ :=
          (mul_inv_cancel_right₀ (hBD.natPhi0_ne_zero y) (B y)).symm
        _ = (Real.sqrt (B y * D (y + 1)) * natPhi0 B D (y + 1)) * (natPhi0 B D y)⁻¹ := by
          rw [← hrel]
        _ = -natPhi0 B D (y + 1) * -Real.sqrt (B y * D (y + 1)) * (natPhi0 B D y)⁻¹ := by ring
    · by_cases h2 : x + 1 = y
      · subst h2
        simp only [h1, ↓reduceIte]
        have hrel := hBD.sqrt_mul_natPhi0_self x
        calc
          D (x + 1) = (D (x + 1) * natPhi0 B D (x + 1)) * (natPhi0 B D (x + 1))⁻¹ :=
            (mul_inv_cancel_right₀ (hBD.natPhi0_ne_zero (x + 1)) (D (x + 1))).symm
          _ = (Real.sqrt (B x * D (x + 1)) * natPhi0 B D x) * (natPhi0 B D (x + 1))⁻¹ := by
            rw [← hrel]
          _ = -natPhi0 B D x * -Real.sqrt (B x * D (x + 1)) * (natPhi0 B D (x + 1))⁻¹ := by ring
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]

/-- Operator similarity transformation `\mathcal H (\Phi u) = \Phi (\widetilde{\mathcal H} u)`. -/
theorem IsNatContBDRates.natSymHamiltonianOp_natPhi0_mul (hBD : IsNatContBDRates B D)
    (u : ℕ → ℝ) (x : ℕ) :
    natSymHamiltonianOp B D (fun y ↦ natPhi0 B D y * u y) x =
      natPhi0 B D x * natDiffOp B D u x := by
  rcases x with _ | k
  · rw [natSymHamiltonianOp_zero, natDiffOp_zero hBD.D_zero, hBD.D_zero, natPhi0_zero,
      one_mul, add_zero, one_mul]
    have h0 := hBD.sqrt_mul_natPhi0_succ 0
    rw [natPhi0_zero, mul_one] at h0
    linear_combination -u 1 * h0
  · rw [natSymHamiltonianOp_succ, natDiffOp_apply, Nat.add_sub_cancel]
    linear_combination -u (k + 2) * hBD.sqrt_mul_natPhi0_succ (k + 1) -
      u k * hBD.sqrt_mul_natPhi0_self k

/-- The ground state `natPhi0 B D` is annihilated by `natSymHamiltonianOp B D`:
`(\mathcal H \phi_0)(x) = 0`. -/
theorem IsNatContBDRates.natSymHamiltonianOp_natPhi0 (hBD : IsNatContBDRates B D) (x : ℕ) :
    natSymHamiltonianOp B D (natPhi0 B D) x = 0 := by
  rw [← natUpperATransposeOp_natUpperAOp hBD.B_nonneg hBD.D_nonneg hBD.D_zero]
  have hzero : natUpperAOp B D (natPhi0 B D) = 0 := funext hBD.natUpperAOp_natPhi0
  rw [hzero, natUpperATransposeOp_apply]
  simp

/-- Similarity relation `L_{BD} (\Phi \psi) = -\Phi (\mathcal H \psi)` on `ℕ`. -/
theorem IsNatContBDRates.natMarkovStep_natContBDKernel_natPhi0_mul (hBD : IsNatContBDRates B D)
    (ψ : ℕ → ℝ) (x : ℕ) :
    natMarkovStep (natContBDKernel B D) (fun y ↦ natPhi0 B D y * ψ y) x =
      -natPhi0 B D x * natSymHamiltonianOp B D ψ x := by
  rcases x with _ | k
  · rw [natMarkovStep_natContBDKernel_zero hBD.D_zero, natSymHamiltonianOp_zero, hBD.D_zero,
      natPhi0_zero, one_mul, add_zero]
    have h0 := hBD.sqrt_mul_natPhi0_self 0
    rw [natPhi0_zero, mul_one] at h0
    linear_combination -ψ 1 * h0
  · rw [natMarkovStep_natContBDKernel_succ, natSymHamiltonianOp_succ]
    linear_combination -ψ k * hBD.sqrt_mul_natPhi0_succ k -
      ψ (k + 2) * hBD.sqrt_mul_natPhi0_self (k + 1)

/-- Eigenfunction action of `L_{BD}`: `L_{BD}(\phi_0 \psi) = -E (\phi_0 \psi)` whenever
`\mathcal H \psi = E \psi`. -/
theorem IsNatContBDRates.natMarkovStep_natContBDKernel_natPhi0_mul_of_eig
    (hBD : IsNatContBDRates B D) {ψ : ℕ → ℝ} {E : ℝ}
    (hψ : ∀ x, natSymHamiltonianOp B D ψ x = E * ψ x) (x : ℕ) :
    natMarkovStep (natContBDKernel B D) (fun y ↦ natPhi0 B D y * ψ y) x =
      -E * (natPhi0 B D x * ψ x) := by
  rw [hBD.natMarkovStep_natContBDKernel_natPhi0_mul ψ x, hψ x]; ring

/-- Similarity relation for the discrete-time transition kernel
`L = natDiscreteBDKernel (t_S B) (t_S D)`:
`(L (\Phi \psi))(x) = \phi_0(x) (\psi(x) - t_S (\mathcal H \psi)(x))`. -/
theorem IsNatContBDRates.natMarkovStep_natDiscreteBDKernel_natPhi0_mul
    (hBD : IsNatContBDRates B D) (t_S : ℝ) (ψ : ℕ → ℝ) (x : ℕ) :
    natMarkovStep (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z))
      (fun y ↦ natPhi0 B D y * ψ y) x =
      natPhi0 B D x * (ψ x - t_S * natSymHamiltonianOp B D ψ x) := by
  rw [natMarkovStep_natDiscreteBDKernel_mul_eq, hBD.natMarkovStep_natContBDKernel_natPhi0_mul]; ring

end NatHamiltonian

end Papers.arxiv_2106_03284
