module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albert T. Schmitz, Nicolas P. D. Sawaya,
Sonika Johri, and A.Y. Matsuura, "Graph Optimization Perspective for Low-Depth Trotter-Suzuki
Decomposition", arXiv:2103.08602 (v2), https://arxiv.org/abs/2103.08602.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The $N$-Qubit Pauli Space, Symplectic Form, and Multi-Qubit Hermitian Pauli Operators

This module formalizes the $N$-qubit phase-modded Pauli space, its nondegenerate alternating
symplectic form, and its concrete representation by Hermitian involutory operators on the
multi-qubit Hilbert space `QuantumInformation.QubitSpace N`.

## Main declarations

- `Papers.«arxiv-2103.08602».PauliSpace`, `Papers.«arxiv-2103.08602».finrank_pauliSpace`,
  `Papers.«arxiv-2103.08602».card_pauliSpace`
- `Papers.«arxiv-2103.08602».pauliZ`, `Papers.«arxiv-2103.08602».pauliX`,
  `Papers.«arxiv-2103.08602».pauliY`, `Papers.«arxiv-2103.08602».pauliY_eq_pauliZ_add_pauliX`
- `Papers.«arxiv-2103.08602».symplecticForm`, `Papers.«arxiv-2103.08602».symplecticBilin`,
  `Papers.«arxiv-2103.08602».isAlt_symplecticBilin`,
  `Papers.«arxiv-2103.08602».symplecticForm_eq_zero_iff`,
  `Papers.«arxiv-2103.08602».nondegenerate_symplecticBilin`
- `Papers.«arxiv-2103.08602».pauliSiteFactor`, `Papers.«arxiv-2103.08602».pauliHermitianOp`,
  `Papers.«arxiv-2103.08602».pauliHermitianCLM`,
  `Papers.«arxiv-2103.08602».pauliHermitianOp_comp_self`,
  `Papers.«arxiv-2103.08602».isSymmetric_pauliHermitianOp`,
  `Papers.«arxiv-2103.08602».pauliHermitianOp_comp_comm`,
  `Papers.«arxiv-2103.08602».commute_pauliHermitianOp_iff`,
  `Papers.«arxiv-2103.08602».pauliHermitianOp_conj`

## Source correspondence

- `circsynth_paper.tex` (`arXiv:2103.08602v2`):
  - Section 3.1, Eqs. (3a)–(3c) and (4) (lines 147–177): `PauliSpace`, `finrank_pauliSpace`,
    `card_pauliSpace`, `pauliZ`, `pauliX`, `pauliY`, `pauliY_eq_pauliZ_add_pauliX`,
    `symplecticForm`, `symplecticBilin`, `isAlt_symplecticBilin`, `nondegenerate_symplecticBilin`,
    `pauliSiteFactor`, `pauliHermitianOp`, `pauliHermitianCLM`, `pauliHermitianOp_comp_self`,
    `isSymmetric_pauliHermitianOp`, `pauliHermitianOp_comp_comm`, `commute_pauliHermitianOp_iff`
  - Section 3.1, Eq. (10) (line 224): `pauliHermitianOp_conj`
-/

@[expose] public section

namespace Papers.arxiv_2103_08602

open scoped InnerProductSpace
open QuantumInformation

/-! ### 1. The $N$-Qubit Pauli Space $\mathcal{P}_N$ and Symplectic Form $\lambda$ -/

/-- The $N$-qubit phase-modded Pauli space $\mathcal{P}_N = \mathcal{P}'_N / U(1) \cong
\mathbb{F}_2^N \times \mathbb{F}_2^N$, represented as pairs $(z, x)$ of $Z$-support and $X$-support
bit vectors over $\mathbb{F}_2 = \mathrm{ZMod}\,2$. -/
abbrev PauliSpace (N : ℕ) : Type :=
  (Fin N → ZMod 2) × (Fin N → ZMod 2)

/-- The $\mathbb{F}_2$-vector space dimension of the $N$-qubit Pauli space
$\mathcal{P}_N$ is $2N$. -/
theorem finrank_pauliSpace (N : ℕ) :
    Module.finrank (ZMod 2) (PauliSpace N) = 2 * N := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]

/-- The cardinality of the $N$-qubit Pauli space $\mathcal{P}_N$ is $2^{2N}$. -/
theorem card_pauliSpace (N : ℕ) :
    Fintype.card (PauliSpace N) = 2 ^ (2 * N) := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, two_mul, pow_add]

/-- Every element of $\mathcal{P}_N$ has order dividing $2$: $p + p = 0$. -/
@[scoped simp, scoped grind =]
theorem add_self_eq_zero {N : ℕ} (p : PauliSpace N) : p + p = 0 := by
  ext i <;> exact CharTwo.add_self_eq_zero _

/-- Over $\mathbb{F}_2$, negation on $\mathcal{P}_N$ is the identity: $-p = p$. -/
@[scoped simp]
lemma neg_eq_self_pauliSpace {N : ℕ} (p : PauliSpace N) : -p = p := by
  ext i <;> exact CharTwo.neg_eq _

/-- The single-qubit Pauli-$Z_i$ generator in $\mathcal{P}_N$ supported at qubit $i$. -/
def pauliZ {N : ℕ} (i : Fin N) : PauliSpace N :=
  (Pi.single i 1, 0)

/-- Definitional expansion of `pauliZ i`. -/
lemma pauliZ_def {N : ℕ} (i : Fin N) : pauliZ i = (Pi.single i 1, 0) :=
  rfl

/-- The first ($Z$-support) component of `pauliZ i` is `Pi.single i 1`. -/
@[simp, grind =]
lemma pauliZ_fst {N : ℕ} (i : Fin N) : (pauliZ i).1 = Pi.single i 1 :=
  rfl

/-- The second ($X$-support) component of `pauliZ i` is $0$. -/
@[simp, grind =]
lemma pauliZ_snd {N : ℕ} (i : Fin N) : (pauliZ i).2 = 0 :=
  rfl

/-- The single-qubit Pauli-$X_i$ generator in $\mathcal{P}_N$ supported at qubit $i$. -/
def pauliX {N : ℕ} (i : Fin N) : PauliSpace N :=
  (0, Pi.single i 1)

/-- Definitional expansion of `pauliX i`. -/
lemma pauliX_def {N : ℕ} (i : Fin N) : pauliX i = (0, Pi.single i 1) :=
  rfl

/-- The first ($Z$-support) component of `pauliX i` is $0$. -/
@[simp, grind =]
lemma pauliX_fst {N : ℕ} (i : Fin N) : (pauliX i).1 = 0 :=
  rfl

/-- The second ($X$-support) component of `pauliX i` is `Pi.single i 1`. -/
@[simp, grind =]
lemma pauliX_snd {N : ℕ} (i : Fin N) : (pauliX i).2 = Pi.single i 1 :=
  rfl

/-- The single-qubit Pauli-$Y_i$ generator in $\mathcal{P}_N$ supported at qubit $i$. -/
def pauliY {N : ℕ} (i : Fin N) : PauliSpace N :=
  (Pi.single i 1, Pi.single i 1)

/-- Definitional expansion of `pauliY i`. -/
lemma pauliY_def {N : ℕ} (i : Fin N) : pauliY i = (Pi.single i 1, Pi.single i 1) :=
  rfl

/-- The first ($Z$-support) component of `pauliY i` is `Pi.single i 1`. -/
@[simp, grind =]
lemma pauliY_fst {N : ℕ} (i : Fin N) : (pauliY i).1 = Pi.single i 1 :=
  rfl

/-- The second ($X$-support) component of `pauliY i` is `Pi.single i 1`. -/
@[simp, grind =]
lemma pauliY_snd {N : ℕ} (i : Fin N) : (pauliY i).2 = Pi.single i 1 :=
  rfl

/-- In the phase-modded Pauli space $\mathcal{P}_N$, $Y_i = Z_i + X_i$. -/
lemma pauliY_eq_pauliZ_add_pauliX {N : ℕ} (i : Fin N) :
    pauliY i = pauliZ i + pauliX i := by
  ext j <;> simp

/-- Every single-qubit generator $Z_i \in \mathcal{P}_N$ is nonzero. -/
lemma pauliZ_ne_zero {N : ℕ} (i : Fin N) : pauliZ i ≠ 0 := by
  intro h
  have hi : (pauliZ i).1 i = 0 := by rw [h]; rfl
  simp at hi

/-- Every single-qubit generator $X_i \in \mathcal{P}_N$ is nonzero. -/
lemma pauliX_ne_zero {N : ℕ} (i : Fin N) : pauliX i ≠ 0 := by
  intro h
  have hi : (pauliX i).2 i = 0 := by rw [h]; rfl
  simp at hi

/-- Every single-qubit generator $Y_i \in \mathcal{P}_N$ is nonzero. -/
lemma pauliY_ne_zero {N : ℕ} (i : Fin N) : pauliY i ≠ 0 := by
  intro h
  have hi : (pauliY i).1 i = 0 := by rw [h]; rfl
  simp at hi

/-- The symplectic form $\lambda : \mathcal{P}_N \times \mathcal{P}_N \to \mathbb{F}_2$ encoding
commutation ($0$) and anticommutation ($1$) of Pauli operators. -/
def symplecticForm {N : ℕ} (p q : PauliSpace N) : ZMod 2 :=
  ∑ i : Fin N, (p.1 i * q.2 i + p.2 i * q.1 i)

/-- Definitional expansion of `symplecticForm`. -/
lemma symplecticForm_def {N : ℕ} (p q : PauliSpace N) :
    symplecticForm p q = ∑ i : Fin N, (p.1 i * q.2 i + p.2 i * q.1 i) :=
  rfl

/-- The symplectic form is alternating: $\lambda(p, p) = 0$ for all $p \in \mathcal{P}_N$. -/
@[simp, grind =]
theorem symplecticForm_self {N : ℕ} (p : PauliSpace N) :
    symplecticForm p p = 0 := by
  rw [symplecticForm_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mul_comm (p.2 i) (p.1 i)]
  exact CharTwo.add_self_eq_zero (p.1 i * p.2 i)

/-- Over $\mathbb{F}_2$, the symplectic form is symmetric: $\lambda(p, q) = \lambda(q, p)$. -/
theorem symplecticForm_comm {N : ℕ} (p q : PauliSpace N) :
    symplecticForm p q = symplecticForm q p := by
  rw [symplecticForm_def, symplecticForm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Left evaluation of `symplecticForm` at $0$ vanishes. -/
@[simp, grind =]
lemma symplecticForm_zero_left {N : ℕ} (q : PauliSpace N) :
    symplecticForm 0 q = 0 := by
  simp [symplecticForm_def]

/-- Right evaluation of `symplecticForm` at $0$ vanishes. -/
@[simp, grind =]
lemma symplecticForm_zero_right {N : ℕ} (p : PauliSpace N) :
    symplecticForm p 0 = 0 := by
  simp [symplecticForm_def]

/-- Left additivity of `symplecticForm`. -/
@[simp, grind =]
lemma symplecticForm_add_left {N : ℕ} (p₁ p₂ q : PauliSpace N) :
    symplecticForm (p₁ + p₂) q = symplecticForm p₁ q + symplecticForm p₂ q := by
  simp only [symplecticForm_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right additivity of `symplecticForm`. -/
@[simp, grind =]
lemma symplecticForm_add_right {N : ℕ} (p q₁ q₂ : PauliSpace N) :
    symplecticForm p (q₁ + q₂) = symplecticForm p q₁ + symplecticForm p q₂ := by
  simp only [symplecticForm_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Left $\mathbb{F}_2$-linearity of `symplecticForm`. -/
@[simp, grind =]
lemma symplecticForm_smul_left {N : ℕ} (c : ZMod 2) (p q : PauliSpace N) :
    symplecticForm (c • p) q = c * symplecticForm p q := by
  simp only [symplecticForm_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Right $\mathbb{F}_2$-linearity of `symplecticForm`. -/
@[simp, grind =]
lemma symplecticForm_smul_right {N : ℕ} (c : ZMod 2) (p q : PauliSpace N) :
    symplecticForm p (c • q) = c * symplecticForm p q := by
  simp only [symplecticForm_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Left sum expansion of `symplecticForm`. -/
lemma symplecticForm_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PauliSpace N)
    (q : PauliSpace N) :
    symplecticForm (∑ i ∈ s, f i) q = ∑ i ∈ s, symplecticForm (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, symplecticForm_add_left, ih, Finset.sum_insert ha]

/-- Right sum expansion of `symplecticForm`. -/
lemma symplecticForm_sum_right {N : ℕ} {ι : Type*} (p : PauliSpace N) (s : Finset ι)
    (f : ι → PauliSpace N) :
    symplecticForm p (∑ i ∈ s, f i) = ∑ i ∈ s, symplecticForm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, symplecticForm_add_right, ih, Finset.sum_insert ha]

/-- The symplectic form $\lambda$ bundled as an $\mathbb{F}_2$-bilinear form on `PauliSpace N`. -/
def symplecticBilin (N : ℕ) : LinearMap.BilinForm (ZMod 2) (PauliSpace N) where
  toFun p :=
    { toFun := fun q ↦ symplecticForm p q
      map_add' := fun q₁ q₂ ↦ symplecticForm_add_right p q₁ q₂
      map_smul' := fun c q ↦ by simp }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ symplecticForm_add_left p₁ p₂ q
  map_smul' c p := LinearMap.ext fun q ↦ symplecticForm_smul_left c p q

/-- Evaluating `symplecticBilin N` on $p, q \in \mathcal{P}_N$ recovers `symplecticForm p q`. -/
@[simp, grind =]
lemma symplecticBilin_apply {N : ℕ} (p q : PauliSpace N) :
    symplecticBilin N p q = symplecticForm p q :=
  rfl

/-- The bundled bilinear form `symplecticBilin N` is alternating. -/
theorem isAlt_symplecticBilin (N : ℕ) : (symplecticBilin N).IsAlt :=
  symplecticForm_self

/-- Pairing `pauliZ i` on the left extracts the $i$-th $X$-coordinate $p_X(i)$. -/
@[simp]
lemma symplecticForm_pauliZ_left {N : ℕ} (i : Fin N) (p : PauliSpace N) :
    symplecticForm (pauliZ i) p = p.2 i := by
  simp [symplecticForm_def, Pi.single_apply]

/-- Pairing `pauliX i` on the left extracts the $i$-th $Z$-coordinate $p_Z(i)$. -/
@[simp]
lemma symplecticForm_pauliX_left {N : ℕ} (i : Fin N) (p : PauliSpace N) :
    symplecticForm (pauliX i) p = p.1 i := by
  simp [symplecticForm_def, Pi.single_apply]

/-- Pairing `pauliZ i` on the right extracts the $i$-th $X$-coordinate $p_X(i)$. -/
@[simp]
lemma symplecticForm_pauliZ_right {N : ℕ} (p : PauliSpace N) (i : Fin N) :
    symplecticForm p (pauliZ i) = p.2 i := by
  rw [symplecticForm_comm, symplecticForm_pauliZ_left]

/-- Pairing `pauliX i` on the right extracts the $i$-th $Z$-coordinate $p_Z(i)$. -/
@[simp]
lemma symplecticForm_pauliX_right {N : ℕ} (p : PauliSpace N) (i : Fin N) :
    symplecticForm p (pauliX i) = p.1 i := by
  rw [symplecticForm_comm, symplecticForm_pauliX_left]

/-- Symplectic pairing of $Z_i$ and $X_j$ equals the Kronecker delta $\delta_{ij}$. -/
lemma symplecticForm_pauliZ_pauliX {N : ℕ} (i j : Fin N) :
    symplecticForm (pauliZ i) (pauliX j) = if i = j then 1 else 0 := by
  simp [Pi.single_apply, eq_comm]

/-- Symplectic pairing of $X_i$ and $Z_j$ equals the Kronecker delta $\delta_{ij}$. -/
lemma symplecticForm_pauliX_pauliZ {N : ℕ} (i j : Fin N) :
    symplecticForm (pauliX i) (pauliZ j) = if i = j then 1 else 0 := by
  simp [Pi.single_apply, eq_comm]

/-- Nondegeneracy of the symplectic form $\lambda$: $\lambda(p, q) = 0$ for all
$q \in \mathcal{P}_N$ if and only if $p = 0$. -/
theorem symplecticForm_eq_zero_iff {N : ℕ} (p : PauliSpace N) :
    (∀ q : PauliSpace N, symplecticForm p q = 0) ↔ p = 0 := by
  constructor
  · intro h
    ext i
    · simpa using h (pauliX i)
    · simpa using h (pauliZ i)
  · rintro rfl q
    exact symplecticForm_zero_left q

/-- The bundled $\mathbb{F}_2$-bilinear form `symplecticBilin N` is nondegenerate. -/
theorem nondegenerate_symplecticBilin (N : ℕ) :
    (symplecticBilin N).Nondegenerate :=
  ⟨fun p hp ↦ (symplecticForm_eq_zero_iff p).mp hp,
   fun q hq ↦ (symplecticForm_eq_zero_iff q).mp fun p ↦ by
     rw [symplecticForm_comm]
     exact hq p⟩

/-! ### 2. Concrete Multi-Qubit Hilbert Space Realization on `QubitSpace N` -/

/-- Single-site phase and spin factor for the Hermitian Pauli operator with binary $(z, x)$ indices
acting on computational basis bit $b \in \mathrm{Bool}$. -/
noncomputable def pauliSiteFactor (z x : ZMod 2) (b : Bool) : ℂ :=
  (if z = 1 ∧ x = 1 then -Complex.I else 1) *
    (if z = 1 then (QuantumInformation.bitSpin b : ℂ) else 1)

/-- Definitional expansion of `pauliSiteFactor`. -/
lemma pauliSiteFactor_def (z x : ZMod 2) (b : Bool) :
    pauliSiteFactor z x b =
      (if z = 1 ∧ x = 1 then -Complex.I else 1) *
        (if z = 1 then (QuantumInformation.bitSpin b : ℂ) else 1) :=
  rfl

/-- At $(0, 0)$, `pauliSiteFactor` equals $1$. -/
@[simp, grind =]
lemma pauliSiteFactor_zero_zero (b : Bool) : pauliSiteFactor 0 0 b = 1 := by
  simp [pauliSiteFactor_def]

/-- At $(1, 0)$, `pauliSiteFactor` equals `bitSpin b`. -/
@[simp, grind =]
lemma pauliSiteFactor_one_zero (b : Bool) :
    pauliSiteFactor 1 0 b = (QuantumInformation.bitSpin b : ℂ) := by
  simp [pauliSiteFactor_def]

/-- At $(0, 1)$, `pauliSiteFactor` equals $1$. -/
@[simp, grind =]
lemma pauliSiteFactor_zero_one (b : Bool) : pauliSiteFactor 0 1 b = 1 := by
  simp [pauliSiteFactor_def]

/-- At $(1, 1)$, `pauliSiteFactor` equals $-i\,\mathrm{bitSpin}(b)$. -/
@[simp, grind =]
lemma pauliSiteFactor_one_one (b : Bool) :
    pauliSiteFactor 1 1 b = -Complex.I * (QuantumInformation.bitSpin b : ℂ) := by
  simp [pauliSiteFactor_def]

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

@[simp]
private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 :=
  rfl

@[simp]
private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 :=
  rfl

private lemma pauliSiteFactor_mul_self (z x : ZMod 2) (b : Bool) :
    pauliSiteFactor z x b * pauliSiteFactor z x (if x = 1 then !b else b) = 1 := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    cases b <;> simp

private lemma star_pauliSiteFactor (z x : ZMod 2) (b : Bool) :
    starRingEnd ℂ (pauliSiteFactor z x b) = pauliSiteFactor z x (if x = 1 then !b else b) := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    cases b <;> simp

private lemma pauliSiteFactor_mul_comm (z₁ x₁ z₂ x₂ : ZMod 2) (b : Bool) :
    pauliSiteFactor z₁ x₁ b * pauliSiteFactor z₂ x₂ (if x₁ = 1 then !b else b) =
      ((-1 : ℂ) ^ (z₁ * x₂ + x₁ * z₂).val) *
        (pauliSiteFactor z₂ x₂ b * pauliSiteFactor z₁ x₁ (if x₂ = 1 then !b else b)) := by
  rcases zmod_two_eq_zero_or_one z₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one x₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one z₂ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one x₂ with rfl | rfl <;>
    cases b <;> simp

private lemma neg_one_pow_zmod_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp

private lemma prod_neg_one_pow_zmod {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_one_pow_zmod_add, ih]

private lemma cond_not_cond_not (a b : ZMod 2) (x : Bool) :
    (if b = 1 then !(if a = 1 then !x else x) else (if a = 1 then !x else x)) =
      (if a + b = 1 then !x else x) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    cases x <;> rfl

/-- The concrete $N$-qubit Hermitian Pauli operator on `QuantumInformation.QubitSpace N`
representing $p = (p_Z, p_X) \in \mathcal{P}_N$ as the tensor product of conventional Hermitian
single-qubit Pauli matrices $\{I, X, Y, Z\}$. -/
noncomputable def pauliHermitianOp {N : ℕ} (p : PauliSpace N) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N where
  toFun ψ :=
    WithLp.toLp 2 fun x ↦
      (∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (x i)) *
        ψ.ofLp (fun i ↦ if p.2 i = 1 then !x i else x i)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Coordinate evaluation of `pauliHermitianOp p` on $\psi \in \mathrm{QubitSpace}(N)$ at a
bitstring $x : \mathrm{Fin}\,N \to \mathrm{Bool}$. -/
@[simp, grind =]
lemma pauliHermitianOp_apply {N : ℕ} (p : PauliSpace N) (ψ : QuantumInformation.QubitSpace N)
    (x : Fin N → Bool) :
    (pauliHermitianOp p ψ).ofLp x =
      (∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (x i)) *
        ψ.ofLp (fun i ↦ if p.2 i = 1 then !x i else x i) :=
  rfl

/-- The zero element $0 \in \mathcal{P}_N$ acts as the identity operator on `QubitSpace N`. -/
@[simp]
theorem pauliHermitianOp_zero {N : ℕ} :
    pauliHermitianOp (0 : PauliSpace N) = LinearMap.id := by
  ext ψ x
  simp

private lemma fun_ite_single_one_not {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    (fun j : Fin N ↦ if (Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) j = 1 then !x j else x j) =
      QuantumInformation.bitFlip i x := by
  ext j
  rw [QuantumInformation.bitFlip_eval]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- On the single-qubit generator `pauliZ i`, `pauliHermitianOp` agrees with
`QuantumInformation.pauliZOp i`. -/
@[simp]
theorem pauliHermitianOp_pauliZ {N : ℕ} (i : Fin N) :
    pauliHermitianOp (pauliZ i) = QuantumInformation.pauliZOp i := by
  ext ψ x
  simp only [pauliHermitianOp_apply, pauliZ_fst, pauliZ_snd, Pi.zero_apply, zero_ne_one, ↓reduceIte,
    QuantumInformation.pauliZOp_apply]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- On the single-qubit generator `pauliX i`, `pauliHermitianOp` agrees with
`QuantumInformation.pauliXOp i`. -/
@[simp]
theorem pauliHermitianOp_pauliX {N : ℕ} (i : Fin N) :
    pauliHermitianOp (pauliX i) = QuantumInformation.pauliXOp i := by
  ext ψ x
  rw [pauliX_def]
  simp only [pauliHermitianOp_apply, Pi.zero_apply, QuantumInformation.pauliXOp_apply,
    fun_ite_single_one_not]
  have hprod :
      (∏ j : Fin N, pauliSiteFactor 0 ((Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) j) (x j)) =
        1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rcases zmod_two_eq_zero_or_one ((Pi.single i (1 : ZMod 2) : Fin N → ZMod 2) j) with h | h <;>
      simp [h]
  rw [hprod, one_mul]

/-- On the single-qubit generator `pauliY i`, `pauliHermitianOp` agrees with
`QuantumInformation.pauliYOp i`. -/
@[simp]
theorem pauliHermitianOp_pauliY {N : ℕ} (i : Fin N) :
    pauliHermitianOp (pauliY i) = QuantumInformation.pauliYOp i := by
  ext ψ x
  rw [pauliY_def]
  simp only [pauliHermitianOp_apply, QuantumInformation.pauliYOp_apply, fun_ite_single_one_not]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Every $N$-qubit Hermitian Pauli operator squares to the identity:
$P_p \circ P_p = \mathrm{id}$. -/
@[simp]
theorem pauliHermitianOp_comp_self {N : ℕ} (p : PauliSpace N) :
    pauliHermitianOp p ∘ₗ pauliHermitianOp p = LinearMap.id := by
  ext ψ x
  simp only [LinearMap.comp_apply, pauliHermitianOp_apply, LinearMap.id_apply]
  have hshift :
      (fun i : Fin N ↦
        if p.2 i = 1 then !(if p.2 i = 1 then !x i else x i)
        else (if p.2 i = 1 then !x i else x i)) = x := by
    ext i
    rw [cond_not_cond_not, CharTwo.add_self_eq_zero]
    simp
  have hprod :
      (∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (x i)) *
        (∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (if p.2 i = 1 then !x i else x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ pauliSiteFactor_mul_self (p.1 i) (p.2 i) (x i)
  rw [hshift, ← mul_assoc, hprod, one_mul]

/-- Applying `pauliHermitianOp p` twice to any state $\psi$ returns $\psi$. -/
@[simp]
lemma pauliHermitianOp_apply_pauliHermitianOp {N : ℕ} (p : PauliSpace N)
    (ψ : QuantumInformation.QubitSpace N) :
    pauliHermitianOp p (pauliHermitianOp p ψ) = ψ :=
  DFunLike.congr_fun (pauliHermitianOp_comp_self p) ψ

/-- Every $N$-qubit Pauli operator `pauliHermitianOp p` is Hermitian (symmetric) on
`QubitSpace N`. -/
theorem isSymmetric_pauliHermitianOp {N : ℕ} (p : PauliSpace N) :
    (pauliHermitianOp p).IsSymmetric := by
  intro ψ φ
  have hinv : Function.Involutive (fun (x : Fin N → Bool) i ↦ if p.2 i = 1 then !x i else x i) := by
    intro x
    ext i
    dsimp only
    rw [cond_not_cond_not, CharTwo.add_self_eq_zero]
    simp
  let τ : Equiv.Perm (Fin N → Bool) := hinv.toPerm
  simp only [PiLp.inner_apply, pauliHermitianOp_apply, RCLike.inner_apply, map_mul, map_prod]
  refine Finset.sum_equiv τ (fun _ ↦ by simp) fun x _ ↦ ?_
  have hτ : τ x = fun i ↦ if p.2 i = 1 then !x i else x i := by simp [τ]
  have hτ2 : (fun i ↦ if p.2 i = 1 then !τ x i else τ x i) = x := by
    rw [hτ]
    exact hinv x
  have hstar :
      (∏ i : Fin N, starRingEnd ℂ (pauliSiteFactor (p.1 i) (p.2 i) (x i))) =
        ∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (τ x i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [star_pauliSiteFactor, hτ]
  rw [hstar, ← hτ, hτ2]
  ring

/-- Exact symplectic commutation theorem: for any $p, q \in \mathcal{P}_N$,
$P_p \circ P_q = (-1)^{\lambda(p, q)} (P_q \circ P_p)$. -/
theorem pauliHermitianOp_comp_comm {N : ℕ} (p q : PauliSpace N) :
    pauliHermitianOp p ∘ₗ pauliHermitianOp q =
      ((-1 : ℂ) ^ (symplecticForm p q).val) • (pauliHermitianOp q ∘ₗ pauliHermitianOp p) := by
  ext ψ x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliHermitianOp_apply]
  have hshift :
      (fun i : Fin N ↦
        if q.2 i = 1 then !(if p.2 i = 1 then !x i else x i)
        else (if p.2 i = 1 then !x i else x i)) =
      (fun i : Fin N ↦
        if p.2 i = 1 then !(if q.2 i = 1 then !x i else x i)
        else (if q.2 i = 1 then !x i else x i)) := by
    ext i
    rw [cond_not_cond_not, cond_not_cond_not, add_comm]
  have hprod :
      (∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (x i)) *
        (∏ i : Fin N, pauliSiteFactor (q.1 i) (q.2 i) (if p.2 i = 1 then !x i else x i)) =
      ((-1 : ℂ) ^ (symplecticForm p q).val) *
        ((∏ i : Fin N, pauliSiteFactor (q.1 i) (q.2 i) (x i)) *
          (∏ i : Fin N, pauliSiteFactor (p.1 i) (p.2 i) (if q.2 i = 1 then !x i else x i))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, symplecticForm_def,
      ← prod_neg_one_pow_zmod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact pauliSiteFactor_mul_comm (p.1 i) (p.2 i) (q.1 i) (q.2 i) (x i)
  rw [hshift, ← mul_assoc, hprod]
  ring

/-- Two $N$-qubit Hermitian Pauli operators commute if and only if their symplectic pairing
vanishes. -/
theorem commute_pauliHermitianOp_iff {N : ℕ} (p q : PauliSpace N) :
    Commute (pauliHermitianOp p) (pauliHermitianOp q) ↔ symplecticForm p q = 0 := by
  change pauliHermitianOp p ∘ₗ pauliHermitianOp q = pauliHermitianOp q ∘ₗ pauliHermitianOp p ↔
    symplecticForm p q = 0
  rw [pauliHermitianOp_comp_comm]
  constructor
  · intro h
    rcases zmod_two_eq_zero_or_one (symplecticForm p q) with h0 | h1
    · exact h0
    · rw [h1, ZMod.val_one, pow_one, neg_one_smul] at h
      have happ :=
        congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
          T (pauliHermitianOp p (pauliHermitianOp q (ket (fun _ ↦ false))))) h
      simp only [LinearMap.neg_apply, LinearMap.comp_apply,
        pauliHermitianOp_apply_pauliHermitianOp] at happ
      have hket := ket_ne_zero (fun _ : Fin N ↦ false)
      have hzero : (2 : ℂ) • ket (fun _ : Fin N ↦ false) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr happ.symm
      rcases smul_eq_zero.mp hzero with h2 | hk
      · norm_num at h2
      · exact False.elim (hket hk)
  · intro h
    simp [h]

/-- Pauli conjugation sign identity: conjugating $P_p$ by $P_r$ multiplies $P_p$ by
$(-1)^{\lambda(p, r)}$. -/
theorem pauliHermitianOp_conj {N : ℕ} (p r : PauliSpace N) :
    pauliHermitianOp r ∘ₗ pauliHermitianOp p ∘ₗ pauliHermitianOp r =
      ((-1 : ℂ) ^ (symplecticForm p r).val) • pauliHermitianOp p := by
  rw [pauliHermitianOp_comp_comm p r, LinearMap.comp_smul,
    ← LinearMap.comp_assoc, pauliHermitianOp_comp_self r, LinearMap.id_comp]

/-- The $N$-qubit Hermitian Pauli operator `pauliHermitianOp p` bundled as a continuous
$\mathbb{C}$-linear endomorphism of `QubitSpace N`. -/
noncomputable def pauliHermitianCLM {N : ℕ} (p : PauliSpace N) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  (pauliHermitianOp p).toContinuousLinearMap

/-- Applying `pauliHermitianCLM p` agrees with `pauliHermitianOp p`. -/
@[simp, grind =]
lemma pauliHermitianCLM_apply {N : ℕ} (p : PauliSpace N) (ψ : QuantumInformation.QubitSpace N) :
    pauliHermitianCLM p ψ = pauliHermitianOp p ψ :=
  rfl

/-- Every `pauliHermitianCLM p` squares to `1` in the Banach algebra of bounded operators. -/
@[simp]
theorem pauliHermitianCLM_mul_self {N : ℕ} (p : PauliSpace N) :
    pauliHermitianCLM p * pauliHermitianCLM p = 1 := by
  ext ψ x
  simp

/-- Commutation relation for `pauliHermitianCLM`: $P_p P_q = (-1)^{\lambda(p, q)} P_q P_p$. -/
theorem pauliHermitianCLM_mul_comm {N : ℕ} (p q : PauliSpace N) :
    pauliHermitianCLM p * pauliHermitianCLM q =
      ((-1 : ℂ) ^ (symplecticForm p q).val) • (pauliHermitianCLM q * pauliHermitianCLM p) :=
  ContinuousLinearMap.ext fun ψ ↦ DFunLike.congr_fun (pauliHermitianOp_comp_comm p q) ψ

/-- Conjugation sign identity for `pauliHermitianCLM`:
$P_r P_p P_r = (-1)^{\lambda(p, r)} P_p$. -/
theorem pauliHermitianCLM_conj {N : ℕ} (p r : PauliSpace N) :
    pauliHermitianCLM r * pauliHermitianCLM p * pauliHermitianCLM r =
      ((-1 : ℂ) ^ (symplecticForm p r).val) • pauliHermitianCLM p :=
  ContinuousLinearMap.ext fun ψ ↦ DFunLike.congr_fun (pauliHermitianOp_conj p r) ψ

end Papers.arxiv_2103_08602
