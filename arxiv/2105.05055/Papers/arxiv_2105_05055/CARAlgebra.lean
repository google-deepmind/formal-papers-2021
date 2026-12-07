module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Canonical Anticommutation Relations and Two-Mode Bogoliubov Quasiparticle Algebra

This module formalizes the finite-dimensional canonical anticommutation relation (CAR) algebra,
unitary linear transformations of fermionic mode operators, total fermion-number and parity
invariance, and two-mode Bogoliubov quasiparticle transformations from Section 2
(``) of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity
Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*, New J. Phys. 23,
093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.IsCARFamily`, `Papers.arxiv_2105_05055.isHermitian_numberOp`,
  `Papers.arxiv_2105_05055.carModeParity`, `Papers.arxiv_2105_05055.carTotalParity`: canonical
  anticommutation relations $\{c_i, c_j\} = 0$, $\{c_i, c_j^\dagger\} = \delta_{ij} I$, nilpotency,
  Hermitian idempotent commuting number operators $c_i^\dagger c_i$, commuting mode parity
  involutions $I - 2 c_i^\dagger c_i$, and the total parity operator
  $\prod_i (I - 2 c_i^\dagger c_i) = \exp(\mathrm{i}\pi \sum_i c_i^\dagger c_i)$.
* `Papers.arxiv_2105_05055.carTransform`, `Papers.arxiv_2105_05055.isCARFamily_carTransform`,
  `Papers.arxiv_2105_05055.sum_conjTranspose_mul_carTransform`,
  `Papers.arxiv_2105_05055.carTotalParity_carTransform`: unitary linear transformations of CAR
  families and invariance of total fermion number and total parity.
* `Papers.arxiv_2105_05055.bogoliubovAnnihilatorPos`,
  `Papers.arxiv_2105_05055.bogoliubovAnnihilatorNeg`,
  `Papers.arxiv_2105_05055.carPairHamiltonian`,
  `Papers.arxiv_2105_05055.carBoundaryHamiltonian`,
  `Papers.arxiv_2105_05055.carPairHamiltonian_eq_bogoliubov`: two-mode Bogoliubov quasiparticle
  CAR operators and exact diagonalization of each $(k, -k)$ quadratic fermion block.

## Source correspondence

* Section 2 (``, ``, ``,
  ``, ``): `IsCARFamily`, `carTransform`,
  `bogoliubovAnnihilatorPos`, `bogoliubovAnnihilatorNeg`, `carPairHamiltonian`,
  `carBoundaryHamiltonian`, `carPairHamiltonian_eq_bogoliubov`.

## Formalization Notes

None in this module (see `JordanWigner` for the real-space and momentum-space pairing sign errata).
-/

public section
noncomputable section

open NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2105_05055

/-! ### 1. Canonical Anticommutation Relations, Number Operators, and Mode Parity Involutions -/

section CARAlgebra

/-- Canonical anticommutation relations $\{c_i, c_j\} = 0$ and
$\{c_i, c_j^\dagger\} = \delta_{ij} I$ for a family of complex matrices $c : \iota \to
\mathrm{Matrix}\,n\,n\,\mathbb{C}$. -/
def IsCARFamily {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
    (c : ι → Matrix n n ℂ) : Prop :=
  (∀ i j, c i * c j + c j * c i = 0) ∧
    (∀ i j, c i * (c j)ᴴ + (c j)ᴴ * c i = if i = j then 1 else 0)

/-- Definitional expansion of `IsCARFamily`. -/
theorem isCARFamily_def {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
    (c : ι → Matrix n n ℂ) :
    IsCARFamily c = ((∀ i j, c i * c j + c j * c i = 0) ∧
      (∀ i j, c i * (c j)ᴴ + (c j)ᴴ * c i = if i = j then 1 else 0)) := by rfl

/-- Characterization of `IsCARFamily` by its two anticommutation axioms. -/
theorem isCARFamily_iff {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
    {c : ι → Matrix n n ℂ} :
    IsCARFamily c ↔
      (∀ i j, c i * c j + c j * c i = 0) ∧
        (∀ i j, c i * (c j)ᴴ + (c j)ᴴ * c i = if i = j then 1 else 0) := Iff.rfl

/-- Every fermionic number operator $c_i^\dagger c_i$ is Hermitian. -/
theorem isHermitian_numberOp {n ι : Type*} [Fintype n] (c : ι → Matrix n n ℂ) (i : ι) :
    ((c i)ᴴ * c i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Single-mode fermionic parity operator $P_i = I - 2 c_i^\dagger c_i$. -/
def carModeParity {n ι : Type*} [Fintype n] [DecidableEq n] (c : ι → Matrix n n ℂ) (i : ι) :
    Matrix n n ℂ :=
  1 - (2 : ℂ) • ((c i)ᴴ * c i)

/-- Definitional expansion of `carModeParity`. -/
theorem carModeParity_def {n ι : Type*} [Fintype n] [DecidableEq n]
    (c : ι → Matrix n n ℂ) (i : ι) :
    carModeParity c i = 1 - (2 : ℂ) • ((c i)ᴴ * c i) := by rfl

/-- Each mode parity operator $I - 2 c_i^\dagger c_i$ is Hermitian. -/
theorem isHermitian_carModeParity {n ι : Type*} [Fintype n] [DecidableEq n]
    (c : ι → Matrix n n ℂ) (i : ι) : (carModeParity c i).IsHermitian := by
  rw [carModeParity_def, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, (isHermitian_numberOp c i).eq]
  simp

section BasicIdentities

variable {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι] {c : ι → Matrix n n ℂ}

/-- Anticommutation $c_i c_j = -c_j c_i$ of annihilation operators in a CAR family. -/
theorem IsCARFamily.mul_eq_neg_mul (hc : IsCARFamily c) (i j : ι) :
    c i * c j = -(c j * c i) :=
  eq_neg_of_add_eq_zero_left (hc.1 i j)

/-- Nilpotency $c_i^2 = 0$ of each annihilation operator in a CAR family. -/
theorem IsCARFamily.mul_self (hc : IsCARFamily c) (i : ι) : c i * c i = 0 := by
  have h : (2 : ℂ) • (c i * c i) = 0 := by rw [two_smul]; exact hc.1 i i
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- Nilpotency $(c_i^\dagger)^2 = 0$ of each creation operator in a CAR family. -/
theorem IsCARFamily.conjTranspose_mul_conjTranspose_self (hc : IsCARFamily c) (i : ι) :
    (c i)ᴴ * (c i)ᴴ = 0 := by
  rw [← Matrix.conjTranspose_mul, hc.mul_self i, Matrix.conjTranspose_zero]

/-- Anticommutation $c_i^\dagger c_j^\dagger + c_j^\dagger c_i^\dagger = 0$ of creation operators.
-/
theorem IsCARFamily.conjTranspose_mul_add_conjTranspose (hc : IsCARFamily c) (i j : ι) :
    (c i)ᴴ * (c j)ᴴ + (c j)ᴴ * (c i)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (hc.1 j i)
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using h

/-- Anticommutation $c_i^\dagger c_j^\dagger = -c_j^\dagger c_i^\dagger$ of creation operators. -/
theorem IsCARFamily.conjTranspose_mul_eq_neg (hc : IsCARFamily c) (i j : ι) :
    (c i)ᴴ * (c j)ᴴ = -((c j)ᴴ * (c i)ᴴ) :=
  eq_neg_of_add_eq_zero_left (hc.conjTranspose_mul_add_conjTranspose i j)

/-- Same-mode CAR identity $c_i c_i^\dagger + c_i^\dagger c_i = I$. -/
theorem IsCARFamily.mul_conjTranspose_self (hc : IsCARFamily c) (i : ι) :
    c i * (c i)ᴴ + (c i)ᴴ * c i = 1 := by
  simpa using hc.2 i i

/-- Same-mode rewrite $c_i c_i^\dagger = I - c_i^\dagger c_i$. -/
theorem IsCARFamily.mul_conjTranspose_eq_one_sub (hc : IsCARFamily c) (i : ι) :
    c i * (c i)ᴴ = 1 - (c i)ᴴ * c i :=
  eq_sub_of_add_eq (hc.mul_conjTranspose_self i)

/-- Distinct-mode anticommutation $c_i c_j^\dagger + c_j^\dagger c_i = 0$ for $i \ne j$. -/
theorem IsCARFamily.mul_conjTranspose_add_of_ne (hc : IsCARFamily c) {i j : ι} (hij : i ≠ j) :
    c i * (c j)ᴴ + (c j)ᴴ * c i = 0 := by
  simpa [hij] using hc.2 i j

/-- Distinct-mode anticommutation $c_i c_j^\dagger = -c_j^\dagger c_i$ for $i \ne j$. -/
theorem IsCARFamily.mul_conjTranspose_of_ne (hc : IsCARFamily c) {i j : ι} (hij : i ≠ j) :
    c i * (c j)ᴴ = -((c j)ᴴ * c i) :=
  eq_neg_of_add_eq_zero_left (hc.mul_conjTranspose_add_of_ne hij)

/-- Distinct-mode anticommutation $c_j^\dagger c_i = -c_i c_j^\dagger$ for $i \ne j$. -/
theorem IsCARFamily.conjTranspose_mul_of_ne (hc : IsCARFamily c) {i j : ι} (hij : i ≠ j) :
    (c j)ᴴ * c i = -(c i * (c j)ᴴ) :=
  eq_neg_of_add_eq_zero_right (hc.mul_conjTranspose_add_of_ne hij)

/-- Absorption $c_i (c_i^\dagger c_i) = c_i$. -/
theorem IsCARFamily.mul_numberOp_self (hc : IsCARFamily c) (i : ι) :
    c i * ((c i)ᴴ * c i) = c i := by
  rw [← Matrix.mul_assoc, hc.mul_conjTranspose_eq_one_sub i, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, hc.mul_self i, Matrix.mul_zero, sub_zero]

/-- Annihilation $(c_i^\dagger c_i) c_i = 0$. -/
theorem IsCARFamily.numberOp_mul_self_annihilate (hc : IsCARFamily c) (i : ι) :
    ((c i)ᴴ * c i) * c i = 0 := by
  rw [Matrix.mul_assoc, hc.mul_self i, Matrix.mul_zero]

/-- Creation absorption $(c_i^\dagger c_i) c_i^\dagger = c_i^\dagger$. -/
theorem IsCARFamily.numberOp_mul_self_create (hc : IsCARFamily c) (i : ι) :
    ((c i)ᴴ * c i) * (c i)ᴴ = (c i)ᴴ := by
  rw [Matrix.mul_assoc, hc.mul_conjTranspose_eq_one_sub i, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, hc.conjTranspose_mul_conjTranspose_self i, Matrix.zero_mul, sub_zero]

/-- Creation nilpotency $c_i^\dagger (c_i^\dagger c_i) = 0$. -/
theorem IsCARFamily.create_mul_numberOp_self (hc : IsCARFamily c) (i : ι) :
    (c i)ᴴ * ((c i)ᴴ * c i) = 0 := by
  rw [← Matrix.mul_assoc, hc.conjTranspose_mul_conjTranspose_self i, Matrix.zero_mul]

/-- Idempotency $(c_i^\dagger c_i)^2 = c_i^\dagger c_i$ of each fermionic number operator. -/
theorem IsCARFamily.numberOp_mul_self (hc : IsCARFamily c) (i : ι) :
    ((c i)ᴴ * c i) * ((c i)ᴴ * c i) = (c i)ᴴ * c i := by
  rw [← Matrix.mul_assoc, hc.numberOp_mul_self_create i]

/-- Distinct-mode commutation $[c_i^\dagger c_i, c_j] = 0$ for $j \ne i$. -/
theorem IsCARFamily.commute_numberOp_annihilate_of_ne (hc : IsCARFamily c) {i j : ι}
    (hij : j ≠ i) : Commute ((c i)ᴴ * c i) (c j) := by
  rw [Commute, SemiconjBy, Matrix.mul_assoc, hc.mul_eq_neg_mul i j, Matrix.mul_neg,
    ← Matrix.mul_assoc, hc.conjTranspose_mul_of_ne hij, neg_mul, neg_neg, Matrix.mul_assoc]

/-- Distinct-mode commutation $[c_i^\dagger c_i, c_j^\dagger] = 0$ for $j \ne i$. -/
theorem IsCARFamily.commute_numberOp_create_of_ne (hc : IsCARFamily c) {i j : ι}
    (hij : j ≠ i) : Commute ((c i)ᴴ * c i) ((c j)ᴴ) := by
  rw [Commute, SemiconjBy, Matrix.mul_assoc, hc.mul_conjTranspose_of_ne hij.symm, Matrix.mul_neg,
    ← Matrix.mul_assoc, hc.conjTranspose_mul_eq_neg i j, neg_mul, neg_neg, Matrix.mul_assoc]

/-- Pairwise commutation $[c_i^\dagger c_i, c_j^\dagger c_j] = 0$ across all modes $i, j$. -/
theorem IsCARFamily.commute_numberOp (hc : IsCARFamily c) (i j : ι) :
    Commute ((c i)ᴴ * c i) ((c j)ᴴ * c j) := by
  by_cases hij : j = i
  · subst hij; exact Commute.refl _
  · exact (hc.commute_numberOp_create_of_ne hij).mul_right
      (hc.commute_numberOp_annihilate_of_ne hij)

/-- Involution property $(I - 2 c_i^\dagger c_i)^2 = I$. -/
theorem IsCARFamily.carModeParity_mul_self (hc : IsCARFamily c) (i : ι) :
    carModeParity c i * carModeParity c i = 1 := by
  rw [carModeParity_def, two_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hc.numberOp_mul_self i]
  abel

/-- Pairwise commutation of all mode parity involutions `carModeParity c i` and
`carModeParity c j`. -/
theorem IsCARFamily.commute_carModeParity (hc : IsCARFamily c) (i j : ι) :
    Commute (carModeParity c i) (carModeParity c j) := by
  rw [carModeParity_def, carModeParity_def]
  exact (Commute.one_left _).sub_left
    (((Commute.one_right _).sub_right ((hc.commute_numberOp i j).smul_right _)).smul_left _)

/-- Left action $(I - 2 c_i^\dagger c_i) c_i = c_i$. -/
theorem IsCARFamily.carModeParity_mul_annihilate_self (hc : IsCARFamily c) (i : ι) :
    carModeParity c i * c i = c i := by
  rw [carModeParity_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    hc.numberOp_mul_self_annihilate i, smul_zero, sub_zero]

/-- Right action $c_i (I - 2 c_i^\dagger c_i) = -c_i$. -/
theorem IsCARFamily.annihilate_mul_carModeParity_self (hc : IsCARFamily c) (i : ι) :
    c i * carModeParity c i = -c i := by
  rw [carModeParity_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hc.mul_numberOp_self i,
    two_smul]
  abel

/-- Anticommutation $\{I - 2 c_i^\dagger c_i, c_i\} = 0$. -/
theorem IsCARFamily.carModeParity_anticommute_annihilate_self (hc : IsCARFamily c) (i : ι) :
    carModeParity c i * c i + c i * carModeParity c i = 0 := by
  rw [hc.carModeParity_mul_annihilate_self i, hc.annihilate_mul_carModeParity_self i,
    add_neg_cancel]

/-- Left action $(I - 2 c_i^\dagger c_i) c_i^\dagger = -c_i^\dagger$. -/
theorem IsCARFamily.carModeParity_mul_create_self (hc : IsCARFamily c) (i : ι) :
    carModeParity c i * (c i)ᴴ = -(c i)ᴴ := by
  rw [carModeParity_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    hc.numberOp_mul_self_create i, two_smul]
  abel

/-- Right action $c_i^\dagger (I - 2 c_i^\dagger c_i) = c_i^\dagger$. -/
theorem IsCARFamily.create_mul_carModeParity_self (hc : IsCARFamily c) (i : ι) :
    (c i)ᴴ * carModeParity c i = (c i)ᴴ := by
  rw [carModeParity_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    hc.create_mul_numberOp_self i, smul_zero, sub_zero]

/-- Anticommutation $\{I - 2 c_i^\dagger c_i, c_i^\dagger\} = 0$. -/
theorem IsCARFamily.carModeParity_anticommute_create_self (hc : IsCARFamily c) (i : ι) :
    carModeParity c i * (c i)ᴴ + (c i)ᴴ * carModeParity c i = 0 := by
  rw [hc.carModeParity_mul_create_self i, hc.create_mul_carModeParity_self i, neg_add_cancel]

/-- Distinct-mode commutation $[I - 2 c_i^\dagger c_i, c_j] = 0$ for $j \ne i$. -/
theorem IsCARFamily.commute_carModeParity_annihilate_of_ne (hc : IsCARFamily c) {i j : ι}
    (hij : j ≠ i) : Commute (carModeParity c i) (c j) := by
  rw [carModeParity_def]
  exact (Commute.one_left _).sub_left ((hc.commute_numberOp_annihilate_of_ne hij).smul_left _)

/-- Distinct-mode commutation $[I - 2 c_i^\dagger c_i, c_j^\dagger] = 0$ for $j \ne i$. -/
theorem IsCARFamily.commute_carModeParity_create_of_ne (hc : IsCARFamily c) {i j : ι}
    (hij : j ≠ i) : Commute (carModeParity c i) ((c j)ᴴ) := by
  rw [carModeParity_def]
  exact (Commute.one_left _).sub_left ((hc.commute_numberOp_create_of_ne hij).smul_left _)

end BasicIdentities

/-! ### 2. Unitary CAR Transformations and Total Number / Total Parity Invariance -/

/-- Total fermionic parity operator $\prod_{i \in \iota} (I - 2 c_i^\dagger c_i)$ of a finite CAR
family, defined via `Finset.noncommProd` of the pairwise commuting involutions `carModeParity`. -/
def carTotalParity {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) : Matrix n n ℂ :=
  Finset.univ.noncommProd (carModeParity c) (fun i _ j _ _ ↦ hc.commute_carModeParity i j)

/-- Definitional expansion of `carTotalParity`. -/
theorem carTotalParity_def {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) :
    carTotalParity hc =
      Finset.univ.noncommProd (carModeParity c) (fun i _ j _ _ ↦ hc.commute_carModeParity i j) :=
  by rfl

private lemma noncommProd_commute {α M : Type*} [Monoid M] (s : Finset α) (f : α → M) (comm)
    {x : M} (hx : ∀ i ∈ s, Commute (f i) x) :
    Commute (s.noncommProd f comm) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Commute.one_left]
  | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a f comm ha]
      exact (hx a (Finset.mem_insert_self a s)).mul_left
        (ih _ fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

/-- Involution property `carTotalParity hc * carTotalParity hc = 1`. -/
@[simp]
theorem carTotalParity_mul_self {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) :
    carTotalParity hc * carTotalParity hc = 1 := by
  rw [carTotalParity_def]
  suffices ∀ (s : Finset ι) (comm),
      s.noncommProd (carModeParity c) comm * s.noncommProd (carModeParity c) comm = 1 from
    this Finset.univ _
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem s a (carModeParity c) comm ha]
      set P_s := s.noncommProd (carModeParity c) _
      have hcomm : Commute P_s (carModeParity c a) :=
        noncommProd_commute s (carModeParity c) _ fun i _ ↦ hc.commute_carModeParity i a
      calc (carModeParity c a * P_s) * (carModeParity c a * P_s)
          = carModeParity c a * (P_s * carModeParity c a) * P_s := by simp only [Matrix.mul_assoc]
        _ = (carModeParity c a * carModeParity c a) * (P_s * P_s) := by
              rw [hcomm.eq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hc.carModeParity_mul_self a, ih, Matrix.one_mul]

/-- `carTotalParity hc` is Hermitian. -/
theorem isHermitian_carTotalParity {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) :
    (carTotalParity hc).IsHermitian := by
  rw [carTotalParity_def]
  suffices ∀ (s : Finset ι) (comm), (s.noncommProd (carModeParity c) comm).IsHermitian from
    this Finset.univ _
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [Matrix.isHermitian_one]
  | insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem s a (carModeParity c) comm ha]
      set P_s := s.noncommProd (carModeParity c) _
      have hcomm : Commute P_s (carModeParity c a) :=
        noncommProd_commute s (carModeParity c) _ fun i _ ↦ hc.commute_carModeParity i a
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (ih _).eq,
        (isHermitian_carModeParity c a).eq, hcomm.eq]

/-- Anticommutation `carTotalParity hc * c i = -(c i * carTotalParity hc)` with every annihilation
operator. -/
theorem IsCARFamily.carTotalParity_mul_annihilate {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) (i : ι) :
    carTotalParity hc * c i = -(c i * carTotalParity hc) := by
  rw [carTotalParity_def]
  have hp : (↑(insert i (Finset.univ.erase i)) : Set ι).Pairwise
      (Function.onFun Commute (carModeParity c)) :=
    fun a _ b _ _ ↦ hc.commute_carModeParity a b
  have hins : Finset.univ.noncommProd (carModeParity c)
        (fun a _ b _ _ ↦ hc.commute_carModeParity a b) =
      (insert i (Finset.univ.erase i)).noncommProd (carModeParity c) hp :=
    Finset.noncommProd_congr (Finset.insert_erase (Finset.mem_univ i)).symm
      (fun _ _ ↦ rfl) _
  rw [hins, Finset.noncommProd_insert_of_notMem (Finset.univ.erase i) i (carModeParity c) hp
    (Finset.notMem_erase i Finset.univ)]
  set P_rest := (Finset.univ.erase i).noncommProd (carModeParity c) _
  have hcomm : Commute P_rest (c i) :=
    noncommProd_commute (Finset.univ.erase i) (carModeParity c) _ fun j hj ↦
      hc.commute_carModeParity_annihilate_of_ne (Finset.ne_of_mem_erase hj).symm
  calc (carModeParity c i * P_rest) * c i
      = carModeParity c i * (P_rest * c i) := by rw [Matrix.mul_assoc]
    _ = (carModeParity c i * c i) * P_rest := by rw [hcomm.eq, Matrix.mul_assoc]
    _ = -((c i * carModeParity c i) * P_rest) := by
          rw [hc.carModeParity_mul_annihilate_self i, hc.annihilate_mul_carModeParity_self i,
            neg_mul, neg_neg]
    _ = -(c i * (carModeParity c i * P_rest)) := by rw [Matrix.mul_assoc]

/-- Anticommutation `carTotalParity hc * (c i)ᴴ = -((c i)ᴴ * carTotalParity hc)` with every
creation operator. -/
theorem IsCARFamily.carTotalParity_mul_create {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) (i : ι) :
    carTotalParity hc * (c i)ᴴ = -((c i)ᴴ * carTotalParity hc) := by
  have h := congrArg Matrix.conjTranspose (hc.carTotalParity_mul_annihilate i)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    (isHermitian_carTotalParity hc).eq, neg_eq_iff_eq_neg] using h.symm

private lemma smul_idempotent_pow {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ)
    {E : Matrix n n ℂ} (hE : E * E = E) :
    ∀ k : ℕ, (z • E) ^ k = if k = 0 then 1 else (z ^ k) • E
  | 0 => rfl
  | 1 => by simp
  | k + 2 => by
      rw [pow_succ, smul_idempotent_pow z hE (k + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, hE, smul_smul]
      congr 1
      ring

private lemma exp_smul_idempotent {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ)
    {E : Matrix n n ℂ} (hE : E * E = E) :
    exp (z • E) = (1 - E) + exp z • E := by
  have hz_pow : ∀ k : ℕ, ((Matrix.diagonal fun _ : Fin 1 ↦ z) ^ k) 0 0 = z ^ k := by
    intro k; rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq]; rfl
  have hz_sum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • z ^ k) (exp z) := by
    have h := Matrix.exp_series_hasSum_exp_apply (Matrix.diagonal fun _ : Fin 1 ↦ z) 0 0
    simpa only [hz_pow, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp] using h
  ext x y
  have h1 := hasSum_ite_eq (0 : ℕ) ((1 - E) x y)
  have h2 := hz_sum.mul_right (E x y)
  have hcomb := h1.add h2
  have hterm : (fun k : ℕ ↦ (if k = 0 then (1 - E) x y else 0) +
        ((k.factorial⁻¹ : ℚ) • z ^ k) * E x y) =
      fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((z • E) ^ k) x y := by
    funext k
    rw [smul_idempotent_pow z hE k]
    rcases k with _ | k
    · simp
    · simp [Rat.smul_def, mul_assoc]
  rw [hterm] at hcomb
  exact (Matrix.exp_series_hasSum_exp_apply (z • E) x y).unique hcomb

/-- Matrix-exponential representation $\exp(\mathrm{i}\pi E) = I - 2 E$ for any idempotent matrix
$E^2 = E$. -/
theorem exp_pi_mul_I_smul_of_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ} (hE : E * E = E) :
    exp ((Real.pi * Complex.I) • E) = 1 - (2 : ℂ) • E := by
  have hexp : exp (Real.pi * Complex.I) = (-1 : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]
  rw [exp_smul_idempotent (Real.pi * Complex.I) hE, hexp]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exponential-sum representation
$\prod_i (I - 2 c_i^\dagger c_i) = \exp\!\left(\mathrm{i}\pi \sum_i c_i^\dagger c_i\right)$ of
`carTotalParity`. -/
theorem carTotalParity_eq_exp_sum {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) :
    carTotalParity hc = exp ((Real.pi * Complex.I) • ∑ i : ι, (c i)ᴴ * c i) := by
  have hexp := NormedSpace.exp_sum_of_commute (𝔸 := Matrix n n ℂ) Finset.univ
    (fun i : ι ↦ (Real.pi * Complex.I) • ((c i)ᴴ * c i))
    (fun i _ j _ _ ↦ ((hc.commute_numberOp i j).smul_left _).smul_right _)
  refine Eq.trans ?_ ((congrArg exp Finset.smul_sum).trans hexp).symm
  rw [carTotalParity_def]
  exact Finset.noncommProd_congr rfl
    (fun i _ ↦ (exp_pi_mul_I_smul_of_idempotent (hc.numberOp_mul_self i)).symm) _

/-- Linear transformation $d_k = \sum_{j \in \iota} U_{k, j} c_j$ of a family of mode matrices by a
coefficient matrix $U$. -/
def carTransform {n ι κ : Type*} [Fintype ι] (U : Matrix κ ι ℂ) (c : ι → Matrix n n ℂ)
    (k : κ) : Matrix n n ℂ :=
  ∑ j : ι, U k j • c j

/-- Definitional expansion of `carTransform`. -/
theorem carTransform_def {n ι κ : Type*} [Fintype ι] (U : Matrix κ ι ℂ) (c : ι → Matrix n n ℂ) :
    carTransform U c = fun k ↦ ∑ j : ι, U k j • c j := by rfl

@[simp, grind =]
theorem carTransform_apply {n ι κ : Type*} [Fintype ι] (U : Matrix κ ι ℂ)
    (c : ι → Matrix n n ℂ) (k : κ) :
    carTransform U c k = ∑ j : ι, U k j • c j := by rfl

/-- Composition law `carTransform V (carTransform U c) = carTransform (V * U) c`. -/
theorem carTransform_carTransform {n ι κ ν : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ν κ ℂ) (U : Matrix κ ι ℂ) (c : ι → Matrix n n ℂ) :
    carTransform V (carTransform U c) = carTransform (V * U) c := by
  funext l
  simp only [carTransform_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

@[simp]
theorem carTransform_one {n ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Matrix n n ℂ) :
    carTransform (1 : Matrix ι ι ℂ) c = c := by
  funext i
  simp [carTransform_apply, Matrix.one_apply]

/-- A coisometric matrix $U$ ($U U^\dagger = I$) preserves `IsCARFamily`. -/
theorem isCARFamily_carTransform {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] [DecidableEq κ] {U : Matrix κ ι ℂ} (hU : U * Uᴴ = 1)
    {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) :
    IsCARFamily (carTransform U c) := by
  refine ⟨fun k l ↦ ?_, fun k l ↦ ?_⟩
  · have hlhs : carTransform U c k * carTransform U c l =
        ∑ i : ι, ∑ j : ι, (U k i * U l j) • (c i * c j) := by
      rw [carTransform_apply, carTransform_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hrhs : carTransform U c l * carTransform U c k =
        ∑ i : ι, ∑ j : ι, (U k i * U l j) • (c j * c i) := by
      rw [carTransform_apply, carTransform_apply, Finset.sum_mul]
      have hswap : (∑ j : ι, U l j • c j * ∑ i : ι, U k i • c i) =
          ∑ j : ι, ∑ i : ι, (U k i * U l j) • (c j * c i) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (U l j)]
      rw [hswap, Finset.sum_comm]
    rw [hlhs, hrhs, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← smul_add, hc.1 i j, smul_zero]
  · have hlhs : carTransform U c k * (carTransform U c l)ᴴ =
        ∑ i : ι, ∑ j : ι, (U k i * star (U l j)) • (c i * (c j)ᴴ) := by
      rw [carTransform_apply, carTransform_apply, Matrix.conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hrhs : (carTransform U c l)ᴴ * carTransform U c k =
        ∑ i : ι, ∑ j : ι, (U k i * star (U l j)) • ((c j)ᴴ * c i) := by
      rw [carTransform_apply, carTransform_apply, Matrix.conjTranspose_sum, Finset.sum_mul]
      have hswap : (∑ j : ι, (U l j • c j)ᴴ * ∑ i : ι, U k i • c i) =
          ∑ j : ι, ∑ i : ι, (U k i * star (U l j)) • ((c j)ᴴ * c i) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              mul_comm (star (U l j))]
      rw [hswap, Finset.sum_comm]
    rw [hlhs, hrhs, ← Finset.sum_add_distrib]
    have hinner : (∑ i : ι, (∑ j : ι, (U k i * star (U l j)) • (c i * (c j)ᴴ) +
          ∑ j : ι, (U k i * star (U l j)) • ((c j)ᴴ * c i))) =
        ∑ i : ι, (U k i * star (U l i)) • (1 : Matrix n n ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      have hterm : (∑ j : ι, ((U k i * star (U l j)) • (c i * (c j)ᴴ) +
            (U k i * star (U l j)) • ((c j)ᴴ * c i))) =
          ∑ j : ι, (if i = j then (U k i * star (U l j)) • (1 : Matrix n n ℂ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_add, hc.2 i j]
        split_ifs <;> simp
      rw [hterm, Finset.sum_ite_eq Finset.univ i]
      simp
    rw [hinner, ← Finset.sum_smul]
    have hentry : ∑ i : ι, U k i * star (U l i) = if k = l then 1 else 0 := by
      have h := congr_fun₂ hU k l
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hentry]
    split_ifs <;> simp

/-- An isometric matrix $U$ ($U^\dagger U = I$) preserves the total fermion number operator
$\sum_k d_k^\dagger d_k = \sum_j c_j^\dagger c_j$. -/
theorem sum_conjTranspose_mul_carTransform {n ι κ : Type*} [Fintype n]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {U : Matrix κ ι ℂ} (hU' : Uᴴ * U = 1)
    (c : ι → Matrix n n ℂ) :
    ∑ k : κ, (carTransform U c k)ᴴ * carTransform U c k = ∑ j : ι, (c j)ᴴ * c j := by
  have hexp : (∑ k : κ, (carTransform U c k)ᴴ * carTransform U c k) =
      ∑ k : κ, ∑ i : ι, ∑ j : ι, (star (U k i) * U k j) • ((c i)ᴴ * c j) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [carTransform_apply, Matrix.conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum : (∑ j : ι, ∑ k : κ, (star (U k i) * U k j) • ((c i)ᴴ * c j)) =
      ∑ j : ι, (if i = j then ((c i)ᴴ * c j) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
    have hentry : ∑ k : κ, star (U k i) * U k j = if i = j then 1 else 0 := by
      have h := congr_fun₂ hU' i j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hentry]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq Finset.univ i]
  simp

/-- A unitary transformation ($U U^\dagger = I$ and $U^\dagger U = I$) preserves the total
fermionic parity operator `carTotalParity`. -/
theorem carTotalParity_carTransform {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix κ ι ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) :
    carTotalParity (isCARFamily_carTransform hU hc) = carTotalParity hc := by
  rw [carTotalParity_eq_exp_sum, carTotalParity_eq_exp_sum, sum_conjTranspose_mul_carTransform hU']

end CARAlgebra

/-! ### 3. Bogoliubov Quasiparticle Algebra and Quadratic Pair Blocks -/

section BogoliubovAlgebra

/-- Positive-momentum Bogoliubov quasiparticle annihilator
$\gamma_k = \cos(\vartheta / 2)\, c_k + \sin(\vartheta / 2)\, c_{-k}^\dagger$. -/
def bogoliubovAnnihilatorPos {n : Type*} (ϑ : ℝ) (ck cmk : Matrix n n ℂ) : Matrix n n ℂ :=
  (Real.cos (ϑ / 2) : ℂ) • ck + (Real.sin (ϑ / 2) : ℂ) • cmkᴴ

/-- Definitional expansion of `bogoliubovAnnihilatorPos`. -/
theorem bogoliubovAnnihilatorPos_def {n : Type*} (ϑ : ℝ) (ck cmk : Matrix n n ℂ) :
    bogoliubovAnnihilatorPos ϑ ck cmk =
      (Real.cos (ϑ / 2) : ℂ) • ck + (Real.sin (ϑ / 2) : ℂ) • cmkᴴ := by rfl

/-- Negative-momentum Bogoliubov quasiparticle annihilator
$\gamma_{-k} = \cos(\vartheta / 2)\, c_{-k} - \sin(\vartheta / 2)\, c_k^\dagger$ corresponding to
$\vartheta_{-k} = -\vartheta_k$. -/
def bogoliubovAnnihilatorNeg {n : Type*} (ϑ : ℝ) (ck cmk : Matrix n n ℂ) : Matrix n n ℂ :=
  (Real.cos (ϑ / 2) : ℂ) • cmk - (Real.sin (ϑ / 2) : ℂ) • ckᴴ

/-- Definitional expansion of `bogoliubovAnnihilatorNeg`. -/
theorem bogoliubovAnnihilatorNeg_def {n : Type*} (ϑ : ℝ) (ck cmk : Matrix n n ℂ) :
    bogoliubovAnnihilatorNeg ϑ ck cmk =
      (Real.cos (ϑ / 2) : ℂ) • cmk - (Real.sin (ϑ / 2) : ℂ) • ckᴴ := by rfl

/-- Two distinct modes of an `IsCARFamily` form a `Fin 2`-indexed `IsCARFamily`. -/
theorem IsCARFamily.pair_of_ne {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
    {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) {i j : ι} (hij : i ≠ j) :
    IsCARFamily (fun b : Fin 2 ↦ if b = 0 then c i else c j) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [hc.1]
  · fin_cases a <;> fin_cases b <;>
      simp [hc.mul_conjTranspose_self, hc.mul_conjTranspose_add_of_ne hij,
        hc.mul_conjTranspose_add_of_ne hij.symm]

/-- For any two-mode `IsCARFamily` `(ck, cmk)`, the Bogoliubov operators
`bogoliubovAnnihilatorPos ϑ ck cmk` and `bogoliubovAnnihilatorNeg ϑ ck cmk` form a two-mode
`IsCARFamily`. -/
theorem isCARFamily_bogoliubovPair {n : Type*} [Fintype n] [DecidableEq n] (ϑ : ℝ)
    {ck cmk : Matrix n n ℂ}
    (hc : IsCARFamily (fun b : Fin 2 ↦ if b = 0 then ck else cmk)) :
    IsCARFamily (fun b : Fin 2 ↦
      if b = 0 then bogoliubovAnnihilatorPos ϑ ck cmk else bogoliubovAnnihilatorNeg ϑ ck cmk) := by
  set u : ℂ := (Real.cos (ϑ / 2) : ℂ)
  set v : ℂ := (Real.sin (ϑ / 2) : ℂ)
  have hu_star : star u = u := Complex.conj_ofReal _
  have hv_star : star v = v := Complex.conj_ofReal _
  have huv_sq : u * u + v * v = 1 := by
    dsimp only [u, v]
    have htrig : Real.cos (ϑ / 2) * Real.cos (ϑ / 2) + Real.sin (ϑ / 2) * Real.sin (ϑ / 2) = 1 := by
      simpa only [sq] using Real.cos_sq_add_sin_sq (ϑ / 2)
    exact_mod_cast htrig
  have hck2 : ck * ck = 0 := by simpa using hc.mul_self 0
  have hcmk2 : cmk * cmk = 0 := by simpa using hc.mul_self 1
  have hck2' : ckᴴ * ckᴴ = 0 := by simpa using hc.conjTranspose_mul_conjTranspose_self 0
  have hcmk2' : cmkᴴ * cmkᴴ = 0 := by simpa using hc.conjTranspose_mul_conjTranspose_self 1
  have hantic : cmk * ck = -(ck * cmk) := by simpa using hc.mul_eq_neg_mul 1 0
  have hantic' : cmkᴴ * ckᴴ = -(ckᴴ * cmkᴴ) := by simpa using hc.conjTranspose_mul_eq_neg 1 0
  have hcc1 : ckᴴ * ck = 1 - ck * ckᴴ := eq_sub_of_add_eq (by
    rw [add_comm]; simpa using hc.mul_conjTranspose_self 0)
  have hcc2 : cmkᴴ * cmk = 1 - cmk * cmkᴴ := eq_sub_of_add_eq (by
    rw [add_comm]; simpa using hc.mul_conjTranspose_self 1)
  have hcross1 : cmkᴴ * ck = -(ck * cmkᴴ) := by
    simpa using hc.conjTranspose_mul_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have hcross2 : cmk * ckᴴ = -(ckᴴ * cmk) := by
    simpa using hc.mul_conjTranspose_of_ne (by decide : (1 : Fin 2) ≠ 0)
  have hpos : bogoliubovAnnihilatorPos ϑ ck cmk = u • ck + v • cmkᴴ := rfl
  have hneg : bogoliubovAnnihilatorNeg ϑ ck cmk = u • cmk - v • ckᴴ := rfl
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, hpos, hneg,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, hck2, hcmk2, hck2', hcmk2', hantic, hantic', hcc1, hcc2, hcross1,
        hcross2, smul_zero, smul_neg, smul_sub, smul_add, smul_smul, mul_comm v u, add_zero,
        zero_add, sub_zero] <;> abel
  · fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
        hpos, hneg, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, hu_star, hv_star, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hck2, hcmk2, hck2',
        hcmk2', hantic, hantic', hcc1, hcc2, hcross1, hcross2, smul_zero, smul_neg, smul_sub,
        smul_add, smul_smul, mul_comm v u, add_zero, zero_add, sub_zero]
    · refine Eq.trans (b := (u * u + v * v) • (1 : Matrix n n ℂ)) ?_ (by rw [huv_sq, one_smul])
      rw [add_smul]; abel
    · abel
    · abel
    · refine Eq.trans (b := (u * u + v * v) • (1 : Matrix n n ℂ)) ?_ (by rw [huv_sq, one_smul])
      rw [add_smul]; abel

/-- Quadratic fermion pair Hamiltonian
$2(g - \cos k)(c_k^\dagger c_k - c_{-k} c_{-k}^\dagger) +
2\gamma \sin k\,(c_k^\dagger c_{-k}^\dagger + c_{-k} c_k)$. -/
def carPairHamiltonian {n : Type*} [Fintype n] (γ g k : ℝ) (ck cmk : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ((2 * (g - Real.cos k) : ℝ) : ℂ) • (ckᴴ * ck - cmk * cmkᴴ) +
    ((2 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ + cmk * ck)

/-- Definitional expansion of `carPairHamiltonian`. -/
theorem carPairHamiltonian_def {n : Type*} [Fintype n] (γ g k : ℝ) (ck cmk : Matrix n n ℂ) :
    carPairHamiltonian γ g k ck cmk =
      ((2 * (g - Real.cos k) : ℝ) : ℂ) • (ckᴴ * ck - cmk * cmkᴴ) +
        ((2 * (γ * Real.sin k) : ℝ) : ℂ) • (ckᴴ * cmkᴴ + cmk * ck) := by rfl

/-- Boundary mode quadratic fermion Hamiltonian $\varepsilon (c^\dagger c - c c^\dagger)$ at
momentum $0$ ($\varepsilon = g - 1$) or $\pi$ ($\varepsilon = g + 1$). -/
def carBoundaryHamiltonian {n : Type*} [Fintype n] (ε : ℝ) (c0 : Matrix n n ℂ) : Matrix n n ℂ :=
  (ε : ℂ) • (c0ᴴ * c0 - c0 * c0ᴴ)

/-- Definitional expansion of `carBoundaryHamiltonian`. -/
theorem carBoundaryHamiltonian_def {n : Type*} [Fintype n] (ε : ℝ) (c0 : Matrix n n ℂ) :
    carBoundaryHamiltonian ε c0 = (ε : ℂ) • (c0ᴴ * c0 - c0 * c0ᴴ) := by rfl

/-- `carPairHamiltonian γ g k ck cmk` is Hermitian for arbitrary matrices `ck, cmk`. -/
theorem isHermitian_carPairHamiltonian {n : Type*} [Fintype n] (γ g k : ℝ)
    (ck cmk : Matrix n n ℂ) : (carPairHamiltonian γ g k ck cmk).IsHermitian := by
  rw [carPairHamiltonian_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal, add_comm (cmk * ck)]

/-- `carBoundaryHamiltonian ε c0` is Hermitian for any matrix `c0`. -/
theorem isHermitian_carBoundaryHamiltonian {n : Type*} [Fintype n] (ε : ℝ)
    (c0 : Matrix n n ℂ) : (carBoundaryHamiltonian ε c0).IsHermitian := by
  rw [carBoundaryHamiltonian_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]

/-- Exact Bogoliubov diagonalization identity for a two-mode CAR pair `(ck, cmk)`: whenever
`cos ϑ * ε = g - cos k` and `sin ϑ * ε = γ * sin k`,
`carPairHamiltonian γ g k ck cmk = ((2 * ε : ℝ) : ℂ) • (γkᴴ * γk + γmkᴴ * γmk - 1)`. -/
theorem carPairHamiltonian_eq_bogoliubov {n : Type*} [Fintype n] [DecidableEq n]
    {γ g k ε ϑ : ℝ} (hcos : Real.cos ϑ * ε = g - Real.cos k)
    (hsin : Real.sin ϑ * ε = γ * Real.sin k) {ck cmk : Matrix n n ℂ}
    (hc : IsCARFamily (fun b : Fin 2 ↦ if b = 0 then ck else cmk)) :
    let γk := bogoliubovAnnihilatorPos ϑ ck cmk
    let γmk := bogoliubovAnnihilatorNeg ϑ ck cmk
    carPairHamiltonian γ g k ck cmk = ((2 * ε : ℝ) : ℂ) • (γkᴴ * γk + γmkᴴ * γmk - 1) := by
  intro γk γmk
  set u : ℂ := (Real.cos (ϑ / 2) : ℂ)
  set v : ℂ := (Real.sin (ϑ / 2) : ℂ)
  have hu_star : star u = u := Complex.conj_ofReal _
  have hv_star : star v = v := Complex.conj_ofReal _
  have hcos_half : u * u - v * v = (Real.cos ϑ : ℂ) := by
    dsimp only [u, v]
    have h := Real.cos_two_mul (ϑ / 2)
    rw [show 2 * (ϑ / 2) = ϑ by ring] at h
    have h' : Real.cos (ϑ / 2) * Real.cos (ϑ / 2) - Real.sin (ϑ / 2) * Real.sin (ϑ / 2) =
        Real.cos ϑ := by
      have hcs := Real.cos_sq_add_sin_sq (ϑ / 2)
      linarith [sq (Real.cos (ϑ / 2)), sq (Real.sin (ϑ / 2))]
    exact_mod_cast h'
  have hsin_half : 2 * u * v = (Real.sin ϑ : ℂ) := by
    dsimp only [u, v]
    have h := Real.sin_two_mul (ϑ / 2)
    rw [show 2 * (ϑ / 2) = ϑ by ring] at h
    have h' : 2 * Real.cos (ϑ / 2) * Real.sin (ϑ / 2) = Real.sin ϑ := by linarith
    exact_mod_cast h'
  have hantic : ck * cmk = -(cmk * ck) := by simpa using hc.mul_eq_neg_mul 0 1
  have hantic' : cmkᴴ * ckᴴ = -(ckᴴ * cmkᴴ) := by simpa using hc.conjTranspose_mul_eq_neg 1 0
  have hcc1 : ck * ckᴴ = 1 - ckᴴ * ck :=
    eq_sub_of_add_eq (by simpa using hc.mul_conjTranspose_self 0)
  have hcc2 : cmkᴴ * cmk = 1 - cmk * cmkᴴ := eq_sub_of_add_eq (by
    rw [add_comm]; simpa using hc.mul_conjTranspose_self 1)
  have huv1 : u * u + v * v = 1 := by
    dsimp only [u, v]
    have hcs : Real.cos (ϑ / 2) * Real.cos (ϑ / 2) + Real.sin (ϑ / 2) * Real.sin (ϑ / 2) = 1 := by
      simpa only [sq] using Real.cos_sq_add_sin_sq (ϑ / 2)
    exact_mod_cast hcs
  have hγk : γk = u • ck + v • cmkᴴ := rfl
  have hγmk : γmk = u • cmk - v • ckᴴ := rfl
  have hnum_eq : γkᴴ * γk + γmkᴴ * γmk - 1 =
      (Real.cos ϑ : ℂ) • (ckᴴ * ck - cmk * cmkᴴ) +
        (Real.sin ϑ : ℂ) • (ckᴴ * cmkᴴ + cmk * ck) := by
    have h1 : γkᴴ * γk = (u * u) • (ckᴴ * ck) + (u * v) • (ckᴴ * cmkᴴ) +
        (u * v) • (cmk * ck) + (v * v) • (cmk * cmkᴴ) := by
      rw [hγk, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, hu_star, hv_star]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, mul_comm v u]
      abel
    have h2 : γmkᴴ * γmk = (u * u) • (1 - cmk * cmkᴴ) + (u * v) • (ckᴴ * cmkᴴ) +
        (u * v) • (cmk * ck) + (v * v) • (1 - ckᴴ * ck) := by
      rw [hγmk, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, hu_star, hv_star]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hcc1, hcc2,
        hantic, hantic', smul_neg, smul_sub, smul_smul, mul_comm v u]
      abel
    rw [h1, h2]
    simp only [smul_sub]
    rw [← hcos_half, ← hsin_half, sub_smul, sub_smul, smul_add]
    have h1_eq : (u * u) • (1 : Matrix n n ℂ) + (v * v) • (1 : Matrix n n ℂ) = 1 := by
      rw [← add_smul, huv1, one_smul]
    have h2uv1 : (2 * u * v) • (ckᴴ * cmkᴴ) = (u * v) • (ckᴴ * cmkᴴ) + (u * v) • (ckᴴ * cmkᴴ) := by
      rw [← add_smul]; congr 1; ring
    have h2uv2 : (2 * u * v) • (cmk * ck) = (u * v) • (cmk * ck) + (u * v) • (cmk * ck) := by
      rw [← add_smul]; congr 1; ring
    rw [h2uv1, h2uv2]
    calc (u * u) • (ckᴴ * ck) + (u * v) • (ckᴴ * cmkᴴ) + (u * v) • (cmk * ck) +
          (v * v) • (cmk * cmkᴴ) +
          ((u * u) • 1 - (u * u) • (cmk * cmkᴴ) + (u * v) • (ckᴴ * cmkᴴ) +
          (u * v) • (cmk * ck) + ((v * v) • 1 - (v * v) • (ckᴴ * ck))) - 1
        = ((u * u) • (ckᴴ * ck) - (v * v) • (ckᴴ * ck)) -
            ((u * u) • (cmk * cmkᴴ) - (v * v) • (cmk * cmkᴴ)) +
            (((u * v) • (ckᴴ * cmkᴴ) + (u * v) • (ckᴴ * cmkᴴ)) +
              ((u * v) • (cmk * ck) + (u * v) • (cmk * ck))) +
            (((u * u) • 1 + (v * v) • 1) - 1) := by abel
      _ = ((u * u) • (ckᴴ * ck) - (v * v) • (ckᴴ * ck)) -
            ((u * u) • (cmk * cmkᴴ) - (v * v) • (cmk * cmkᴴ)) +
            (((u * v) • (ckᴴ * cmkᴴ) + (u * v) • (ckᴴ * cmkᴴ)) +
              ((u * v) • (cmk * ck) + (u * v) • (cmk * ck))) := by
              rw [h1_eq, sub_self, add_zero]
  rw [hnum_eq, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    show 2 * ε * Real.cos ϑ = 2 * (Real.cos ϑ * ε) by ring,
    show 2 * ε * Real.sin ϑ = 2 * (Real.sin ϑ * ε) by ring, hcos, hsin, carPairHamiltonian_def]

end BogoliubovAlgebra


end Papers.arxiv_2105_05055
