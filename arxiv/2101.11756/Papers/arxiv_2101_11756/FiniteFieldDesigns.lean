module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Iverson, Emily J. King, Dustin G.
   Mixon, "A note on tight projective 2-designs", arXiv:2101.11756 (v2),
   https://arxiv.org/abs/2101.11756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11756.ComplexDefs
public import Papers.arxiv_2101_11756.FiniteFieldFrames
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic

/-!
# Projective $2$-Designs and Tight Design Characterizations over Finite Fields

Formalization of Section 3.1 of Iverson–King–Mixon, *A note on tight projective $2$-designs*
(`arXiv:2101.11756v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11756.ffTensorProd`, `Papers.arxiv_2101_11756.ffTensorSq`,
  `Papers.arxiv_2101_11756.ffSymTensorSubspace`, `Papers.arxiv_2101_11756.ffSymProjMatrix`:
  tensor product $x \otimes y$, tensor square $x^{\otimes 2}$, symmetric tensor subspace
  $(\mathbb{F}_{q^2}^d)^{\otimes 2}_{\mathrm{sym}}$, and symmetric projector $\Pi_d^{(2)}$.
- `Papers.arxiv_2101_11756.lem_symmetric_tensors_nondegenerate`:
  $(\mathbb{F}_{q^2}^d)^{\otimes 2}_{\mathrm{sym}}$ is nondegenerate when $\mathrm{char}(E) \neq 2$,
  and $\Pi_d^{(2)}$ is its orthogonal projection matrix.
- `Papers.arxiv_2101_11756.IsFFProjectiveTwoDesign`,
  `Papers.arxiv_2101_11756.IsFFSomeProjectiveTwoDesign`:
  $(a, c_1, c_2)$-projective $2$-designs over $\mathbb{F}_{q^2}^d$.
- `Papers.arxiv_2101_11756.lem_decomposition_of_A`:
  $A = \frac{2}{c_2} \sum_k x_k x_k^* A x_k x_k^* - \mathrm{tr}(A) I_d$ when $c_2 \neq 0$.
- `Papers.arxiv_2101_11756.thm_finite_field_bound`:
  every projective $2$-design in $\mathbb{F}_{q^2}^d$ ($\mathrm{char} \neq 2$) satisfies
  $n \ge d^2$.
- `Papers.arxiv_2101_11756.lem_ebr_esque_move_ff`,
  `Papers.arxiv_2101_11756.lem_ebr_esque_move_complex`:
  $\sum_k (x_k^{\otimes 2})(x_k^{\otimes 2})^* = \sum_{i,j} e_i e_j^* \otimes \Psi(e_i e_j^*)$
  over both $\mathbb{F}_{q^2}$ and $\mathbb{C}$.
- `Papers.arxiv_2101_11756.thm_characterization_of_tight_designs`:
  any two of (a) projective $2$-design, (b) $n = d^2$, and (c) tight-design ETF conditions imply
  the third, with $c_2 = 2(a^2 - b)$.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 3.1 `L462-L895`):
  - `L464-L476`: symmetric tensor subspace $(\mathbb{F}_{q^2}^d)^{\otimes 2}_{\mathrm{sym}}$ and
    projection $\Pi_d^{(2)}$ (`ffSymTensorSubspace`, `ffSymProjMatrix`).
  - Lemma 14 (`L479-L515`):
    `isFFNondegenerate_ffSymTensorSubspace`, `ffOrthProjMatrix_ffSymTensorSubspace`,
    `lem_symmetric_tensors_nondegenerate`.
  - Definition 15 (`L520-L530`): `IsFFProjectiveTwoDesign`, `IsFFSomeProjectiveTwoDesign`.
  - Theorem 16 (`L534-L537`, proof `L593-L623`):
    `card_ge_sq_add_of_c₂_eq_zero`, `thm_finite_field_bound`, `thm_finite_field_bound_of_some`.
  - Lemma 17 (`L541-L591`): `ffPartialTraceFirst`,
    `ffPartialTraceFirst_ffKronMatrix`, `lem_decomposition_of_A`.
  - Theorem 18 (`L625-L647`, proof `L691-L895`):
    `IsFFTightDesignETF`, `IsFFSomeTightDesignETF`, `thm_tight_design_ac_imp_b`,
    `thm_tight_design_ab_imp_c_param`, `thm_tight_design_ab_imp_c`,
    `thm_tight_design_bc_imp_a_param`, `thm_tight_design_bc_imp_a`,
    `thm_characterization_of_tight_designs`.
  - Lemma 19 (`L652-L689`): `ffEbrPsi`, `ffEbrPsiStar`,
    `lem_ebr_esque_move_ff`, `complexEbrPsi`, `lem_ebr_esque_move_complex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix

/-! ### Characteristic and Single-Matrix Helpers -/

section Helpers

/-- In a field of characteristic different from $2$, $2 \neq 0$. -/
theorem two_ne_zero_of_ringChar_ne_two {E : Type*} [Field E] (hchar : ringChar E ≠ 2) :
    (2 : E) ≠ 0 := by
  intro h2
  have hdvd : ringChar E ∣ 2 := by rw [← ringChar.spec E 2]; norm_cast
  have hle : ringChar E ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hne0 : ringChar E ≠ 0 := fun h0 ↦ by
    rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by decide)
  have hne1 : ringChar E ≠ 1 := fun h1 ↦ by
    have h10 : ((1 : ℕ) : E) = 0 := (ringChar.spec E 1).mpr (by simp [h1])
    simp at h10
  omega

/-- For $p = \mathrm{ringChar}(E)$, the congruence $d \equiv -1 \pmod p$ (`(d : ZMod p) = -1`) is
equivalent to $(d : E) + 1 = 0$. -/
theorem zmod_ringChar_eq_neg_one_iff {E : Type*} [Field E] (d : ℕ) :
    (d : ZMod (ringChar E)) = -1 ↔ (d : E) + 1 = 0 := by
  have h1 : (d : ZMod (ringChar E)) = -1 ↔ ((d + 1 : ℕ) : ZMod (ringChar E)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨fun h ↦ by rw [h, neg_add_cancel], fun h ↦ eq_neg_of_add_eq_zero_left h⟩
  rw [h1, ZMod.natCast_eq_zero_iff (d + 1) (ringChar E), ← ringChar.spec E (d + 1),
    Nat.cast_add, Nat.cast_one]

private lemma sum_single_diag_eq_one {E : Type*} [Semiring E] (d : ℕ) :
    ∑ i : Fin d, Matrix.single i i (1 : E) = 1 := by
  ext p q; simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]

private lemma sum_smul_single_eq_self {E : Type*} [Semiring E] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) E) :
    ∑ i : Fin d, ∑ j : Fin d, A j i • Matrix.single j i (1 : E) = A := by
  ext p q; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma trace_single_eq_ite {E : Type*} [Semiring E] {d : ℕ} (i j : Fin d) :
    (Matrix.single i j (1 : E)).trace = if i = j then 1 else 0 := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, ite_and, eq_comm]

private lemma trace_single_mul_matrix {E : Type*} [Semiring E] {d : ℕ} (i j : Fin d)
    (A : Matrix (Fin d) (Fin d) E) :
    (Matrix.single i j (1 : E) * A).trace = A j i := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]

private lemma sigmaConjTranspose_single_one {E : Type*} [Semiring E] (σ : E →+* E) {d : ℕ}
    (i j : Fin d) :
    (Matrix.single i j (1 : E)).sigmaConjTranspose σ = Matrix.single j i (1 : E) := by
  ext p q; simp [Matrix.sigmaConjTranspose_apply, Matrix.single_apply, and_comm]

private lemma sigmaConjTranspose_one_mat {E : Type*} [Semiring E] (σ : E →+* E) (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) E).sigmaConjTranspose σ = 1 := by
  ext p q; simp [Matrix.sigmaConjTranspose_apply, Matrix.one_apply, eq_comm]

end Helpers

/-! ### Tensor Space `(E^d)^{\otimes 2}`, Symmetric Tensors, and $\Pi_d^{(2)}$ -/

section SymmetricTensors

/-- Tensor product $x \otimes y \in (\mathbb{F}_{q^2}^d)^{\otimes 2}$ identified with
`Fin (d * d) → E` via `finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)`. -/
def ffTensorProd {E : Type*} [Mul E] {d : ℕ} (x y : Fin d → E) : Fin (d * d) → E :=
  fun idx ↦ x (finProdFinEquiv.symm idx).1 * y (finProdFinEquiv.symm idx).2

theorem ffTensorProd_def {E : Type*} [Mul E] {d : ℕ} (x y : Fin d → E) :
    ffTensorProd x y =
      fun idx ↦ x (finProdFinEquiv.symm idx).1 * y (finProdFinEquiv.symm idx).2 := by rfl

@[simp, grind =]
theorem ffTensorProd_finProdFinEquiv {E : Type*} [Mul E] {d : ℕ} (x y : Fin d → E)
    (i j : Fin d) :
    ffTensorProd x y (finProdFinEquiv (i, j)) = x i * y j := by
  simp [ffTensorProd_def]

/-- Tensor square $x^{\otimes 2} = x \otimes x \in (\mathbb{F}_{q^2}^d)^{\otimes 2}$. -/
def ffTensorSq {E : Type*} [Mul E] {d : ℕ} (x : Fin d → E) : Fin (d * d) → E :=
  ffTensorProd x x

theorem ffTensorSq_def {E : Type*} [Mul E] {d : ℕ} (x : Fin d → E) :
    ffTensorSq x = ffTensorProd x x := by rfl

@[simp, grind =]
theorem ffTensorSq_finProdFinEquiv {E : Type*} [Mul E] {d : ℕ} (x : Fin d → E) (i j : Fin d) :
    ffTensorSq x (finProdFinEquiv (i, j)) = x i * x j := by
  simp [ffTensorSq_def]

/-- Kronecker product $A \otimes B$ on `Fin (d * d)` indexed via `finProdFinEquiv`. -/
def ffKronMatrix {E : Type*} [Mul E] {d : ℕ} (A B : Matrix (Fin d) (Fin d) E) :
    Matrix (Fin (d * d)) (Fin (d * d)) E :=
  Matrix.of fun p q ↦
    A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
      B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

theorem ffKronMatrix_def {E : Type*} [Mul E] {d : ℕ} (A B : Matrix (Fin d) (Fin d) E) :
    ffKronMatrix A B = Matrix.of fun p q ↦
      A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by rfl

@[simp, grind =]
theorem ffKronMatrix_apply {E : Type*} [Mul E] {d : ℕ} (A B : Matrix (Fin d) (Fin d) E)
    (p q : Fin (d * d)) :
    ffKronMatrix A B p q =
      A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by rfl

theorem ffKronMatrix_finProdFinEquiv {E : Type*} [Mul E] {d : ℕ} (A B : Matrix (Fin d) (Fin d) E)
    (i j k ℓ : Fin d) :
    ffKronMatrix A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, ℓ)) = A i k * B j ℓ := by
  simp

/-- Bridge between `ffKronMatrix` and `Matrix.kroneckerMap`. -/
theorem ffKronMatrix_reindex_eq_kroneckerMap {E : Type*} [Mul E] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) E) :
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (ffKronMatrix A B) =
      Matrix.kroneckerMap (· * ·) A B := by
  ext ⟨i, j⟩ ⟨k, ℓ⟩; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

theorem ffKronMatrix_mul {E : Type*} [CommSemiring E] {d : ℕ}
    (A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) E) :
    ffKronMatrix A₁ B₁ * ffKronMatrix A₂ B₂ = ffKronMatrix (A₁ * A₂) (B₁ * B₂) := by
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨i, j⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨k, ℓ⟩, rfl⟩
  rw [Matrix.mul_apply, ffKronMatrix_finProdFinEquiv, ← finProdFinEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, ffKronMatrix_finProdFinEquiv, Matrix.mul_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

theorem ffKronMatrix_add_right {E : Type*} [Semiring E] {d : ℕ}
    (A B₁ B₂ : Matrix (Fin d) (Fin d) E) :
    ffKronMatrix A (B₁ + B₂) = ffKronMatrix A B₁ + ffKronMatrix A B₂ := by
  ext p q; simp [mul_add]

theorem ffKronMatrix_smul_right {E : Type*} [CommSemiring E] {d : ℕ} (c : E)
    (A B : Matrix (Fin d) (Fin d) E) :
    ffKronMatrix A (c • B) = c • ffKronMatrix A B := by
  ext p q; simp only [ffKronMatrix_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem ffKronMatrix_sum_right {E : Type*} [Semiring E] {ι : Type*} {d : ℕ}
    (s : Finset ι) (A : Matrix (Fin d) (Fin d) E) (f : ι → Matrix (Fin d) (Fin d) E) :
    ffKronMatrix A (∑ k ∈ s, f k) = ∑ k ∈ s, ffKronMatrix A (f k) := by
  ext p q; simp [ffKronMatrix_apply, Matrix.sum_apply, Finset.mul_sum]

theorem ffInner_ffTensorProd {E : Type*} [Field E] (σ : E →+* E) {d : ℕ}
    (x₁ y₁ x₂ y₂ : Fin d → E) :
    ffInner σ (ffTensorProd x₁ y₁) (ffTensorProd x₂ y₂) =
      ffInner σ x₁ x₂ * ffInner σ y₁ y₂ := by
  rw [ffInner_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [ffTensorProd_finProdFinEquiv, map_mul, ffInner_def, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem ffInner_ffTensorSq {E : Type*} [Field E] (σ : E →+* E) {d : ℕ} (x y : Fin d → E) :
    ffInner σ (ffTensorSq x) (ffTensorSq y) = (ffInner σ x y) ^ 2 := by
  rw [ffTensorSq_def, ffTensorSq_def, ffInner_ffTensorProd, sq]

theorem ffOuter_ffTensorProd {E : Type*} [Field E] (σ : E →+* E) {d : ℕ}
    (x y : Fin d → E) :
    ffOuter σ (ffTensorProd x y) = ffKronMatrix (ffOuter σ x) (ffOuter σ y) := by
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨i, j⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨k, ℓ⟩, rfl⟩
  simp only [Matrix.rankOneHermitian_apply, ffTensorProd_finProdFinEquiv,
    ffKronMatrix_finProdFinEquiv, map_mul]
  ring

theorem ffOuter_ffTensorSq {E : Type*} [Field E] (σ : E →+* E) {d : ℕ} (x : Fin d → E) :
    ffOuter σ (ffTensorSq x) = ffKronMatrix (ffOuter σ x) (ffOuter σ x) :=
  ffOuter_ffTensorProd σ x x

/-- Subspace $(\mathbb{F}_{q^2}^d)^{\otimes 2}_{\mathrm{sym}}$ of symmetric $2$-tensors
(`c_{ij} = c_{ji}` for all `i, j ∈ Fin d`). -/
def ffSymTensorSubspace (E : Type*) [Field E] (d : ℕ) : Submodule E (Fin (d * d) → E) where
  carrier := {v | ∀ i j : Fin d, v (finProdFinEquiv (i, j)) = v (finProdFinEquiv (j, i))}
  zero_mem' _ _ := rfl
  add_mem' hx hy i j := by simp [hx i j, hy i j]
  smul_mem' c _ hx i j := by simp [hx i j]

theorem mem_ffSymTensorSubspace_iff {E : Type*} [Field E] {d : ℕ} {v : Fin (d * d) → E} :
    v ∈ ffSymTensorSubspace E d ↔
      ∀ i j : Fin d, v (finProdFinEquiv (i, j)) = v (finProdFinEquiv (j, i)) := by rfl

theorem ffTensorSq_mem_ffSymTensorSubspace {E : Type*} [Field E] {d : ℕ} (x : Fin d → E) :
    ffTensorSq x ∈ ffSymTensorSubspace E d := fun i j ↦ by simp [mul_comm]

/-- Dimension identity $2 \dim_E (\mathbb{F}_{q^2}^d)^{\otimes 2}_{\mathrm{sym}} = d^2 + d$. -/
theorem two_mul_finrank_ffSymTensorSubspace (E : Type*) [Field E] (d : ℕ) :
    2 * Module.finrank E (ffSymTensorSubspace E d) = d ^ 2 + d := by
  classical
  let U := {p : Fin d × Fin d // p.1 ≤ p.2}
  let equiv : ↥(ffSymTensorSubspace E d) ≃ₗ[E] (U → E) :=
    { toFun := fun v p ↦ v.1 (finProdFinEquiv p.1)
      invFun := fun f ↦
        ⟨fun idx ↦
          let p := finProdFinEquiv.symm idx
          if h : p.1 ≤ p.2 then f ⟨p, h⟩ else f ⟨(p.2, p.1), le_of_not_ge h⟩,
        fun i j ↦ by
          simp only [Equiv.symm_apply_apply]
          by_cases hij : i ≤ j
          · by_cases hji : j ≤ i
            · have heq : i = j := le_antisymm hij hji
              subst heq; simp
            · simp [hij, hji]
          · simp [hij, le_of_not_ge hij]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext idx
        rcases finProdFinEquiv.surjective idx with ⟨⟨i, j⟩, rfl⟩
        simp only [Equiv.symm_apply_apply]
        split_ifs with h
        · rfl
        · exact (hv i j).symm
      right_inv := fun f ↦ by ext ⟨⟨i, j⟩, hij⟩; simp [hij] }
  have hfin : Module.finrank E (ffSymTensorSubspace E d) = Fintype.card U := by
    rw [equiv.finrank_eq, Module.finrank_pi]
  rw [hfin]
  let S_le : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let S_lt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  let S_gt : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
  let S_eq : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hcard_U : Fintype.card U = S_le.card :=
    Fintype.card_of_subtype S_le fun _ ↦ Finset.mem_filter.trans (by simp)
  have hcard_le : S_le.card = S_eq.card + S_lt.card := by
    have hdisj : Disjoint S_eq S_lt :=
      Finset.disjoint_filter.mpr fun p _ heq hlt ↦ (ne_of_lt hlt) heq
    have hunion : S_eq ∪ S_lt = S_le := by ext p; simp [S_eq, S_lt, S_le, le_iff_eq_or_lt]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_all : S_le.card + S_gt.card = d * d := by
    have hdisj : Disjoint S_le S_gt :=
      Finset.disjoint_filter.mpr fun p _ hle hgt ↦ not_lt_of_ge hle hgt
    have hunion : S_le ∪ S_gt = Finset.univ := by ext p; simp [S_le, S_gt, le_or_gt]
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at this
    exact this
  have hcard_lt_gt : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
    · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hcard_eq : S_eq.card = d := by
    calc
      S_eq.card = (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
        · intro i _; exact ⟨(i, i), by simp [S_eq], rfl⟩
      _ = d := by simp
  have hd2 : d ^ 2 = d * d := sq d
  omega

theorem finrank_ffSymTensorSubspace (E : Type*) [Field E] (d : ℕ) :
    Module.finrank E (ffSymTensorSubspace E d) = (d ^ 2 + d) / 2 := by
  have h := two_mul_finrank_ffSymTensorSubspace E d
  omega

/-- Symmetric tensor projection matrix
$\Pi_d^{(2)} = \frac{1}{2} \sum_{i,j} (e_i e_i^* \otimes e_j e_j^* + e_i e_j^* \otimes e_j e_i^*)$.
-/
def ffSymProjMatrix (E : Type*) [Field E] (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) E :=
  ((2 : E)⁻¹) • ∑ i : Fin d, ∑ j : Fin d,
    (ffKronMatrix (Matrix.single i i (1 : E)) (Matrix.single j j (1 : E)) +
      ffKronMatrix (Matrix.single i j (1 : E)) (Matrix.single j i (1 : E)))

theorem ffSymProjMatrix_def (E : Type*) [Field E] (d : ℕ) :
    ffSymProjMatrix E d = ((2 : E)⁻¹) • ∑ i : Fin d, ∑ j : Fin d,
      (ffKronMatrix (Matrix.single i i (1 : E)) (Matrix.single j j (1 : E)) +
        ffKronMatrix (Matrix.single i j (1 : E)) (Matrix.single j i (1 : E))) := by rfl

theorem ffSymProjMatrix_finProdFinEquiv (E : Type*) [Field E] {d : ℕ} (i₀ j₀ k ℓ : Fin d) :
    ffSymProjMatrix E d (finProdFinEquiv (i₀, j₀)) (finProdFinEquiv (k, ℓ)) =
      (2 : E)⁻¹ * ((if i₀ = k ∧ j₀ = ℓ then 1 else 0) + (if i₀ = ℓ ∧ j₀ = k then 1 else 0)) := by
  rw [ffSymProjMatrix_def, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.sum_apply, Matrix.add_apply, ffKronMatrix_finProdFinEquiv,
    Matrix.single_apply, Finset.sum_add_distrib, ite_and]
  congr 1
  · simp [eq_comm]
    split_ifs <;> rfl
  · simp [eq_comm]

theorem ffSymProjMatrix_mulVec_finProdFinEquiv {E : Type*} [Field E] {d : ℕ}
    (x : Fin (d * d) → E) (i j : Fin d) :
    Matrix.mulVec (ffSymProjMatrix E d) x (finProdFinEquiv (i, j)) =
      (2 : E)⁻¹ * (x (finProdFinEquiv (i, j)) + x (finProdFinEquiv (j, i))) := by
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ k ℓ : Fin d,
      (ffSymProjMatrix E d) (finProdFinEquiv (i, j)) (finProdFinEquiv (k, ℓ)) *
        x (finProdFinEquiv (k, ℓ)) =
      (2 : E)⁻¹ * ((if i = k then if j = ℓ then x (finProdFinEquiv (k, ℓ)) else 0 else 0) +
        (if i = ℓ then if j = k then x (finProdFinEquiv (k, ℓ)) else 0 else 0)) := by
    intro k ℓ
    rw [ffSymProjMatrix_finProdFinEquiv]
    simp only [ite_and]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1; congr 1
  · simp
  · rw [Finset.sum_comm]; simp

/-- Nondegeneracy of the symmetric tensor subspace $(E^d)^{\otimes 2}_{\mathrm{sym}}$ under a
quadratic involution $\sigma$ when $\mathrm{char}(E) \neq 2$. -/
theorem isFFNondegenerate_ffSymTensorSubspace {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2) (d : ℕ) :
    IsFFNondegenerate σ (ffSymTensorSubspace E d) := by
  classical
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rw [isFFNondegenerate_iff, eq_bot_iff]
  intro y ⟨hy_sym, hy_orth⟩
  rw [Submodule.mem_bot]
  ext idx
  rcases finProdFinEquiv.surjective idx with ⟨⟨k, ℓ⟩, rfl⟩
  let w : Fin (d * d) → E :=
    Pi.single (finProdFinEquiv (k, ℓ)) 1 + Pi.single (finProdFinEquiv (ℓ, k)) 1
  have hw_sym : w ∈ ffSymTensorSubspace E d := fun i j ↦ by
    simp only [w, Pi.add_apply, Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h1 : i = k ∧ j = ℓ
    · rcases h1 with ⟨rfl, rfl⟩; simp [and_comm]; ring
    · by_cases h2' : i = ℓ ∧ j = k
      · rcases h2' with ⟨rfl, rfl⟩; simp [and_comm]; ring
      · have h1' : ¬(j = k ∧ i = ℓ) := fun ⟨hjk, hiℓ⟩ ↦ h2' ⟨hiℓ, hjk⟩
        have h2'' : ¬(j = ℓ ∧ i = k) := fun ⟨hjℓ, hik⟩ ↦ h1 ⟨hik, hjℓ⟩
        simp [h1, h2', h1', h2'']
  have h0 : ffInner σ y w = 0 := hy_orth w hw_sym
  have hw_eval : ffInner σ y w = 2 * σ (y (finProdFinEquiv (k, ℓ))) := by
    change ffInner σ y
      (Pi.single (finProdFinEquiv (k, ℓ)) 1 + Pi.single (finProdFinEquiv (ℓ, k)) 1) = _
    rw [ffInner_add_right, ffInner_def, ffInner_def]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [hy_sym ℓ k]; ring
  rw [hw_eval, mul_eq_zero] at h0
  have hinv := congrArg σ (h0.resolve_left h2)
  rwa [FiniteField.IsQuadraticInvolution.involutive (σ := σ), map_zero] at hinv

/-- Identification of the orthogonal projection matrix onto $(E^d)^{\otimes 2}_{\mathrm{sym}}$
with $\Pi_d^{(2)}$ when $\mathrm{char}(E) \neq 2$. -/
theorem ffOrthProjMatrix_ffSymTensorSubspace {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2) (d : ℕ) :
    ffOrthProjMatrix σ (isFFNondegenerate_ffSymTensorSubspace σ hchar d) =
      ffSymProjMatrix E d := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let hV := isFFNondegenerate_ffSymTensorSubspace σ hchar d
  have hmulVec : ∀ x : Fin (d * d) → E,
      ffOrthProj σ hV x = Matrix.mulVec (ffSymProjMatrix E d) x := by
    intro x
    let p := Matrix.mulVec (ffSymProjMatrix E d) x
    have hp_mem : p ∈ ffSymTensorSubspace E d := fun i j ↦ by
      simp only [p, ffSymProjMatrix_mulVec_finProdFinEquiv, add_comm]
    have hsub_orth : x - p ∈ ffOrthogonal σ (ffSymTensorSubspace E d) := by
      intro y hy
      rw [ffInner_def, ← finProdFinEquiv.sum_comp]
      have hterm : ∀ q : Fin d × Fin d,
          σ ((x - p) (finProdFinEquiv q)) * y (finProdFinEquiv q) =
            (2 : E)⁻¹ * (σ (x (finProdFinEquiv (q.1, q.2))) * y (finProdFinEquiv (q.1, q.2)) -
              σ (x (finProdFinEquiv (q.2, q.1))) * y (finProdFinEquiv (q.2, q.1))) := by
        rintro ⟨k, ℓ⟩
        have hsub_val : (x - p) (finProdFinEquiv (k, ℓ)) =
            (2 : E)⁻¹ * (x (finProdFinEquiv (k, ℓ)) - x (finProdFinEquiv (ℓ, k))) := by
          simp only [Pi.sub_apply, p, ffSymProjMatrix_mulVec_finProdFinEquiv]
          field_simp [h2]; ring
        have hσ2 : σ ((2 : E)⁻¹) = (2 : E)⁻¹ := by rw [map_inv₀, map_ofNat]
        have hykℓ : y (finProdFinEquiv (ℓ, k)) = y (finProdFinEquiv (k, ℓ)) := hy ℓ k
        rw [hsub_val, map_mul, hσ2, map_sub, hykℓ]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hswap : ∑ q : Fin d × Fin d,
          σ (x (finProdFinEquiv (q.2, q.1))) * y (finProdFinEquiv (q.2, q.1)) =
        ∑ q : Fin d × Fin d,
          σ (x (finProdFinEquiv (q.1, q.2))) * y (finProdFinEquiv (q.1, q.2)) :=
        Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun _ ↦ rfl
      rw [hswap, sub_self, mul_zero]
    have hdecomp : x = p + (x - p) := (add_sub_cancel p x).symm
    conv_lhs => rw [hdecomp]
    rw [map_add, ffOrthProj_eq_self_of_mem σ hV hp_mem,
      ffOrthProj_eq_zero_of_mem_ffOrthogonal σ hV hsub_orth, add_zero]
  apply Matrix.ext_of_mulVec_single
  intro idx; rw [ffOrthProjMatrix_mulVec, hmulVec]

/-- Combined nondegeneracy and projection-matrix characterization for the symmetric tensor subspace
$(E^d)^{\otimes 2}_{\mathrm{sym}}$ when $\mathrm{char}(E) \neq 2$. -/
theorem lem_symmetric_tensors_nondegenerate {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2) (d : ℕ) :
    ∃ hV : IsFFNondegenerate σ (ffSymTensorSubspace E d),
      ffOrthProjMatrix σ hV = ffSymProjMatrix E d :=
  ⟨isFFNondegenerate_ffSymTensorSubspace σ hchar d,
    ffOrthProjMatrix_ffSymTensorSubspace σ hchar d⟩

end SymmetricTensors

/-! ### Definition 15 (`L520-L530`), Lemma 17 (``, `L541-L591`),
and Theorem 16 (``, `L534-L537`) -/

section ProjectiveTwoDesigns

/-- A sequence $\{x_k\}_{k \in [n]}$ in $E^d$ is an $(a, c_1, c_2)$-projective $2$-design when
$a, c_1, c_2$ lie in the fixed subfield `FFBase σ`, $\langle x_k, x_k \rangle = a$ for all $k$,
$\{x_k\}$ is a $c_1$-tight frame for $E^d$, and $\{x_k^{\otimes 2}\}$ is a $c_2$-tight frame for
$(E^d)^{\otimes 2}_{\mathrm{sym}}$. -/
@[expose] def IsFFProjectiveTwoDesign {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (a c₁ c₂ : E) (x : Fin n → Fin d → E) : Prop :=
  a ∈ FFBase σ ∧ c₁ ∈ FFBase σ ∧ c₂ ∈ FFBase σ ∧
    (∀ k : Fin n, ffInner σ (x k) (x k) = a) ∧
    IsFFTightFrame σ (⊤ : Submodule E (Fin d → E)) c₁ x ∧
    IsFFTightFrame σ (ffSymTensorSubspace E d) c₂ (fun k ↦ ffTensorSq (x k))

theorem isFFProjectiveTwoDesign_def {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (a c₁ c₂ : E) (x : Fin n → Fin d → E) :
    IsFFProjectiveTwoDesign σ a c₁ c₂ x =
      (a ∈ FFBase σ ∧ c₁ ∈ FFBase σ ∧ c₂ ∈ FFBase σ ∧
        (∀ k : Fin n, ffInner σ (x k) (x k) = a) ∧
        IsFFTightFrame σ (⊤ : Submodule E (Fin d → E)) c₁ x ∧
        IsFFTightFrame σ (ffSymTensorSubspace E d) c₂ (fun k ↦ ffTensorSq (x k))) := by rfl

theorem isFFProjectiveTwoDesign_iff {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (a c₁ c₂ : E) (x : Fin n → Fin d → E) :
    IsFFProjectiveTwoDesign σ a c₁ c₂ x ↔
      a ∈ FFBase σ ∧ c₁ ∈ FFBase σ ∧ c₂ ∈ FFBase σ ∧
        (∀ k : Fin n, ffInner σ (x k) (x k) = a) ∧
        IsFFTightFrame σ (⊤ : Submodule E (Fin d → E)) c₁ x ∧
        IsFFTightFrame σ (ffSymTensorSubspace E d) c₂ (fun k ↦ ffTensorSq (x k)) := by rfl

/-- Unparameterized predicate: $\{x_k\}_{k \in [n]}$ is an $(a, c_1, c_2)$-projective $2$-design
for some $a, c_1, c_2 \in \mathbb{F}_q$. -/
@[expose] def IsFFSomeProjectiveTwoDesign {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) : Prop :=
  ∃ a c₁ c₂ : E, IsFFProjectiveTwoDesign σ a c₁ c₂ x

theorem isFFSomeProjectiveTwoDesign_def {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) :
    IsFFSomeProjectiveTwoDesign σ x =
      (∃ a c₁ c₂ : E, IsFFProjectiveTwoDesign σ a c₁ c₂ x) := by rfl

theorem isFFSomeProjectiveTwoDesign_iff {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) :
    IsFFSomeProjectiveTwoDesign σ x ↔
      ∃ a c₁ c₂ : E, IsFFProjectiveTwoDesign σ a c₁ c₂ x := by rfl

theorem IsFFProjectiveTwoDesign.toNTF {E : Type*} [Field E] {σ : E →+* E} {d n : ℕ}
    {a c₁ c₂ : E} {x : Fin n → Fin d → E} (hx : IsFFProjectiveTwoDesign σ a c₁ c₂ x) :
    IsFFNTF σ (⊤ : Submodule E (Fin d → E)) a c₁ x :=
  ⟨hx.1, hx.2.2.2.2.1, hx.2.2.2.1⟩

/-- Partial trace $\mathrm{tr}_1 \colon E^{d \times d} \otimes E^{d \times d} \to E^{d \times d}$
tracing out the first tensor factor. -/
def ffPartialTraceFirst {E : Type*} [AddCommMonoid E] {d : ℕ}
    (M : Matrix (Fin (d * d)) (Fin (d * d)) E) : Matrix (Fin d) (Fin d) E :=
  Matrix.of fun j₁ j₂ ↦ ∑ i : Fin d, M (finProdFinEquiv (i, j₁)) (finProdFinEquiv (i, j₂))

theorem ffPartialTraceFirst_def {E : Type*} [AddCommMonoid E] {d : ℕ}
    (M : Matrix (Fin (d * d)) (Fin (d * d)) E) :
    ffPartialTraceFirst M =
      Matrix.of fun j₁ j₂ ↦ ∑ i : Fin d, M (finProdFinEquiv (i, j₁)) (finProdFinEquiv (i, j₂)) := by
  rfl

@[simp, grind =]
theorem ffPartialTraceFirst_apply {E : Type*} [AddCommMonoid E] {d : ℕ}
    (M : Matrix (Fin (d * d)) (Fin (d * d)) E) (j₁ j₂ : Fin d) :
    ffPartialTraceFirst M j₁ j₂ =
      ∑ i : Fin d, M (finProdFinEquiv (i, j₁)) (finProdFinEquiv (i, j₂)) := by rfl

theorem ffPartialTraceFirst_add {E : Type*} [AddCommMonoid E] {d : ℕ}
    (M N : Matrix (Fin (d * d)) (Fin (d * d)) E) :
    ffPartialTraceFirst (M + N) = ffPartialTraceFirst M + ffPartialTraceFirst N := by
  ext j₁ j₂; simp [Finset.sum_add_distrib]

theorem ffPartialTraceFirst_smul {E : Type*} [Semiring E] {d : ℕ} (c : E)
    (M : Matrix (Fin (d * d)) (Fin (d * d)) E) :
    ffPartialTraceFirst (c • M) = c • ffPartialTraceFirst M := by
  ext j₁ j₂; simp [Finset.mul_sum]

theorem ffPartialTraceFirst_sum {E : Type*} [AddCommMonoid E] {ι : Type*} {d : ℕ}
    (s : Finset ι) (f : ι → Matrix (Fin (d * d)) (Fin (d * d)) E) :
    ffPartialTraceFirst (∑ k ∈ s, f k) = ∑ k ∈ s, ffPartialTraceFirst (f k) := by
  ext j₁ j₂; simp only [ffPartialTraceFirst_apply, Matrix.sum_apply]; exact Finset.sum_comm

/-- Partial trace of a Kronecker product: $\mathrm{tr}_1(A \otimes B) = \mathrm{tr}(A) \cdot B$. -/
theorem ffPartialTraceFirst_ffKronMatrix {E : Type*} [Semiring E] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) E) :
    ffPartialTraceFirst (ffKronMatrix A B) = A.trace • B := by
  ext j₁ j₂
  simp only [ffPartialTraceFirst_apply, ffKronMatrix_finProdFinEquiv, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

private lemma ffOuter_mul_matrix_mul_ffOuter {E : Type*} [Field E] (σ : E →+* E) {d : ℕ}
    (u : Fin d → E) (A : Matrix (Fin d) (Fin d) E) :
    (ffOuter σ u * A).trace • ffOuter σ u = ffOuter σ u * A * ffOuter σ u := by
  ext p q
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.rankOneHermitian_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma ffOuter_mul_ffOuter_mul_ffOuter {E : Type*} [Field E] (σ : E →+* E) {d : ℕ}
    (u v : Fin d → E) :
    ffOuter σ u * ffOuter σ v * ffOuter σ u =
      (ffInner σ u v * ffInner σ v u) • ffOuter σ u := by
  rw [← ffOuter_mul_matrix_mul_ffOuter, trace_ffOuter_mul_ffOuter]

private lemma ffOuter_mul_self {E : Type*} [Field E] (σ : E →+* E) {d : ℕ} (u : Fin d → E) :
    ffOuter σ u * ffOuter σ u = ffInner σ u u • ffOuter σ u := by
  ext p q; rw [ffOuter_mul_outer]; simp [Matrix.rankOneHermitian_apply]

/-- Matrix reconstruction formula for an $(a, c_1, c_2)$-projective $2$-design with
$c_2 \neq 0$ and $\mathrm{char}(E) \neq 2$:
$A = \frac{2}{c_2} \sum_k x_k x_k^* A x_k x_k^* - \mathrm{tr}(A) I_d$ for every
$A \in E^{d \times d}$. -/
theorem lem_decomposition_of_A {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} {a c₁ c₂ : E} {x : Fin n → Fin d → E}
    (hx : IsFFProjectiveTwoDesign σ a c₁ c₂ x) (hc₂ : c₂ ≠ 0)
    (A : Matrix (Fin d) (Fin d) E) :
    A = (2 / c₂) • ∑ k : Fin n, ffOuter σ (x k) * A * ffOuter σ (x k) -
      A.trace • (1 : Matrix (Fin d) (Fin d) E) := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let hV := isFFNondegenerate_ffSymTensorSubspace σ hchar d
  have htight := hx.2.2.2.2.2
  have hmat := (prop_tightFrame_eq_rankOneSum σ hV c₂ htight.2.1).mp htight.2.2.2
  rw [ffOrthProjMatrix_ffSymTensorSubspace σ hchar d] at hmat
  have hmul := congrArg (fun M ↦ ffPartialTraceFirst (M * ffKronMatrix A 1)) hmat
  have hlhs : ffPartialTraceFirst
      ((∑ k : Fin n, ffOuter σ (ffTensorSq (x k))) * ffKronMatrix A 1) =
      ∑ k : Fin n, ffOuter σ (x k) * A * ffOuter σ (x k) := by
    rw [Finset.sum_mul, ffPartialTraceFirst_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ffOuter_ffTensorSq, ffKronMatrix_mul, Matrix.mul_one, ffPartialTraceFirst_ffKronMatrix,
      ffOuter_mul_matrix_mul_ffOuter]
  have hrhs : ffPartialTraceFirst ((c₂ • ffSymProjMatrix E d) * ffKronMatrix A 1) =
      (c₂ * (2 : E)⁻¹) • (A.trace • (1 : Matrix (Fin d) (Fin d) E) + A) := by
    rw [ffSymProjMatrix_def, smul_smul, Matrix.smul_mul, ffPartialTraceFirst_smul]
    congr 1
    rw [Finset.sum_mul, ffPartialTraceFirst_sum]
    simp_rw [Finset.sum_mul, ffPartialTraceFirst_sum, add_mul, ffPartialTraceFirst_add,
      ffKronMatrix_mul, Matrix.mul_one, ffPartialTraceFirst_ffKronMatrix, trace_single_mul_matrix,
      Finset.sum_add_distrib]
    rw [sum_smul_single_eq_self A]
    congr 1
    simp_rw [← Finset.smul_sum, sum_single_diag_eq_one d, ← Finset.sum_smul]
    rfl
  rw [hlhs, hrhs] at hmul
  have hscale := congrArg (fun M : Matrix (Fin d) (Fin d) E ↦ (2 / c₂) • M) hmul
  simp only [smul_smul] at hscale
  have hunit : 2 / c₂ * (c₂ * (2 : E)⁻¹) = 1 := by field_simp [h2, hc₂]
  rw [hunit, one_smul] at hscale
  ext p q
  have hpq := congrArg (fun M : Matrix (Fin d) (Fin d) E ↦ M p q) hscale
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply] at hpq ⊢
  linear_combination -hpq

/-- When $c_2 = 0$, a projective $2$-design in $E^d$ ($\mathrm{char}(E) \neq 2$) satisfies
$d^2 + d \le n$. -/
theorem card_ge_sq_add_of_c₂_eq_zero {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} {a c₁ : E} {x : Fin n → Fin d → E}
    (hx : IsFFProjectiveTwoDesign σ a c₁ 0 x) :
    d ^ 2 + d ≤ n := by
  have hV := isFFNondegenerate_ffSymTensorSubspace σ hchar d
  have hred := prop_vanishing_frame_bound_redundancy σ hV hx.2.2.2.2.2
  rwa [two_mul_finrank_ffSymTensorSubspace E d] at hred

/-- Lower bound for projective $2$-designs over finite fields of odd characteristic: every
$(a, c_1, c_2)$-projective $2$-design $\{x_k\}_{k \in [n]}$ in $E^d$ satisfies $d^2 \le n$. -/
theorem thm_finite_field_bound {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} {a c₁ c₂ : E} {x : Fin n → Fin d → E}
    (hx : IsFFProjectiveTwoDesign σ a c₁ c₂ x) :
    d ^ 2 ≤ n := by
  classical
  by_cases hd0 : d = 0
  · simp [hd0]
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  by_cases hc₂ : c₂ = 0
  · subst hc₂; have h := card_ge_sq_add_of_c₂_eq_zero σ hchar hx; omega
  have hframe1 : ∑ k : Fin n, ffOuter σ (x k) = c₁ • (1 : Matrix (Fin d) (Fin d) E) := by
    have h := (prop_tightFrame_eq_rankOneSum σ (isFFNondegenerate_top σ d) c₁
      hx.2.2.2.2.1.2.1).mp hx.2.2.2.2.1.2.2.2
    rwa [ffOrthProjMatrix_top] at h
  by_cases hc₁ : c₁ = 0
  · -- Case III: c₁ = 0 and c₂ ≠ 0 (`L619-L623`)
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      have hspan := hx.2.2.2.2.1.2.2.1
      rw [Set.range_eq_empty, Submodule.span_empty] at hspan
      have hmem : (Pi.single ⟨0, hd⟩ (1 : E)) ∈ (⊤ : Submodule E (Fin d → E)) := trivial
      rw [← hspan, Submodule.mem_bot] at hmem
      have h10 := congrFun hmem ⟨0, hd⟩
      simp at h10
    let S : ((Fin n → E) × E) →ₗ[E] Matrix (Fin d) (Fin d) E :=
      { toFun := fun p ↦ ∑ k : Fin n, p.1 k • ffOuter σ (x k) + p.2 • 1
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        map_smul' := fun r p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            smul_add, Finset.smul_sum, smul_smul] }
    have hS_surj : Function.Surjective S := by
      intro A
      refine ⟨(fun k ↦ (2 / c₂) * (ffOuter σ (x k) * A).trace, -A.trace), ?_⟩
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, neg_smul, ← sub_eq_add_neg]
      conv_rhs => rw [lem_decomposition_of_A σ hchar hx hc₂ A]
      congr 1; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ffOuter_mul_matrix_mul_ffOuter, smul_smul]
    have hsum0 : ∑ k : Fin n, ffOuter σ (x k) = 0 := by simpa [hc₁] using hframe1
    let w : (Fin n → E) × E := (fun _ ↦ 1, 0)
    have hw_ker : w ∈ LinearMap.ker S := by rw [LinearMap.mem_ker]; simp [S, w, hsum0]
    have hw_ne : (⟨w, hw_ker⟩ : LinearMap.ker S) ≠ 0 := fun h0 ↦
      one_ne_zero (congrFun (congrArg (fun u ↦ u.1.1) h0) ⟨0, hn_pos⟩)
    have hnt : Nontrivial (LinearMap.ker S) := ⟨⟨⟨w, hw_ker⟩, 0, hw_ne⟩⟩
    have hker_pos : 0 < Module.finrank E (LinearMap.ker S) := Module.finrank_pos
    have hrk := LinearMap.finrank_range_add_finrank_ker S
    rw [LinearMap.range_eq_top.mpr hS_surj, finrank_top, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self] at hrk
    have hd2 : d ^ 2 = d * d := sq d
    omega
  · -- Case II: c₁ ≠ 0 and c₂ ≠ 0 (`L607-L618`)
    let S : (Fin n → E) →ₗ[E] Matrix (Fin d) (Fin d) E :=
      { toFun := fun c ↦ ∑ k : Fin n, c k • ffOuter σ (x k)
        map_add' := fun c₁' c₂' ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
    have h1_eq : (1 : Matrix (Fin d) (Fin d) E) = c₁⁻¹ • ∑ k : Fin n, ffOuter σ (x k) := by
      rw [hframe1, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
    have hS_surj : Function.Surjective S := by
      intro A
      refine ⟨fun k ↦ (2 / c₂) * (ffOuter σ (x k) * A).trace - c₁⁻¹ * A.trace, ?_⟩
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, sub_smul, Finset.sum_sub_distrib]
      conv_rhs => rw [lem_decomposition_of_A σ hchar hx hc₂ A, h1_eq]
      congr 1
      · rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← ffOuter_mul_matrix_mul_ffOuter, smul_smul]
      · rw [smul_smul, mul_comm A.trace c₁⁻¹, Finset.smul_sum]
    have hrk := LinearMap.finrank_range_add_finrank_ker S
    rw [LinearMap.range_eq_top.mpr hS_surj, finrank_top, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one, Module.finrank_fin_fun] at hrk
    have hd2 : d ^ 2 = d * d := sq d
    omega

/-- Unparameterized lower bound: every projective $2$-design $\{x_k\}_{k \in [n]}$ in $E^d$
($\mathrm{char}(E) \neq 2$) satisfies $d^2 \le n$. -/
theorem thm_finite_field_bound_of_some {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} {x : Fin n → Fin d → E} (hx : IsFFSomeProjectiveTwoDesign σ x) :
    d ^ 2 ≤ n := by
  rcases hx with ⟨a, c₁, c₂, h⟩
  exact thm_finite_field_bound σ hchar h

end ProjectiveTwoDesigns

/-! ### Lemma 19 (``, `L652-L689`) over $\mathbb{F}_{q^2}$ and
$\mathbb{C}$ -/

section EbrEsqueMove

/-- Linear-conjugate channel-type operator $\Psi(A) = \sum_{k \in [n]} x_k x_k^* A^* x_k x_k^*$
over a field $E$ with automorphism $\sigma$. -/
def ffEbrPsi {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) (A : Matrix (Fin d) (Fin d) E) : Matrix (Fin d) (Fin d) E :=
  ∑ k : Fin n, ffOuter σ (x k) * A.sigmaConjTranspose σ * ffOuter σ (x k)

theorem ffEbrPsi_def {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) (A : Matrix (Fin d) (Fin d) E) :
    ffEbrPsi σ x A =
      ∑ k : Fin n, ffOuter σ (x k) * A.sigmaConjTranspose σ * ffOuter σ (x k) := by rfl

@[simp, grind =]
theorem ffEbrPsi_apply {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) (A : Matrix (Fin d) (Fin d) E) (a b : Fin d) :
    ffEbrPsi σ x A a b =
      (∑ k : Fin n, ffOuter σ (x k) * A.sigmaConjTranspose σ * ffOuter σ (x k)) a b := by rfl

/-- Linear map $\Psi^*(A) = \sum_{k \in [n]} x_k x_k^* A x_k x_k^*$ on $d \times d$ matrices
over $E$. -/
def ffEbrPsiStar {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) :
    Matrix (Fin d) (Fin d) E →ₗ[E] Matrix (Fin d) (Fin d) E where
  toFun A := ∑ k : Fin n, ffOuter σ (x k) * A * ffOuter σ (x k)
  map_add' A B := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

theorem ffEbrPsiStar_apply {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    (x : Fin n → Fin d → E) (A : Matrix (Fin d) (Fin d) E) :
    ffEbrPsiStar σ x A = ∑ k : Fin n, ffOuter σ (x k) * A * ffOuter σ (x k) := by rfl

private lemma sigmaConjTranspose_mul_comm {E : Type*} [CommSemiring E] (σ : E →+* E) {d : ℕ}
    (M N : Matrix (Fin d) (Fin d) E) :
    (M * N).sigmaConjTranspose σ = N.sigmaConjTranspose σ * M.sigmaConjTranspose σ := by
  ext a b
  simp only [Matrix.sigmaConjTranspose_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

theorem ffEbrPsi_eq_sigmaConjTranspose_psiStar {E : Type*} [Field E]
    {σ : E →+* E} (hσ : Function.Involutive σ) {d n : ℕ}
    (x : Fin n → Fin d → E) (A : Matrix (Fin d) (Fin d) E) :
    ffEbrPsi σ x A = (ffEbrPsiStar σ x A).sigmaConjTranspose σ := by
  have hsum : ∀ s : Finset (Fin n),
      (∑ k ∈ s, ffOuter σ (x k) * A * ffOuter σ (x k)).sigmaConjTranspose σ =
        ∑ k ∈ s, ffOuter σ (x k) * A.sigmaConjTranspose σ * ffOuter σ (x k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext a b; simp [Matrix.sigmaConjTranspose_apply]
    | @insert k s hks ih =>
      have hadd : ∀ P Q : Matrix (Fin d) (Fin d) E,
          (P + Q).sigmaConjTranspose σ = P.sigmaConjTranspose σ + Q.sigmaConjTranspose σ :=
        fun P Q ↦ by ext a b; simp [Matrix.sigmaConjTranspose_apply]
      have hk_eq : (ffOuter σ (x k)).sigmaConjTranspose σ = ffOuter σ (x k) :=
        Matrix.isSigmaHermitian_rankOneHermitian hσ (x k)
      rw [Finset.sum_insert hks, Finset.sum_insert hks, hadd, ih,
        sigmaConjTranspose_mul_comm, sigmaConjTranspose_mul_comm, hk_eq, Matrix.mul_assoc]
  rw [ffEbrPsi_def, ffEbrPsiStar_apply, hsum]

/-- Tensor-Choi decomposition over $E$:
$\sum_{k \in [n]} (x_k^{\otimes 2})(x_k^{\otimes 2})^* =
\sum_{i, j \in [d]} e_i e_j^* \otimes \Psi(e_i e_j^*)$. -/
theorem lem_ebr_esque_move_ff {E : Type*} [Field E] (σ : E →+* E)
    {d n : ℕ} (x : Fin n → Fin d → E) :
    ∑ k : Fin n, ffOuter σ (ffTensorSq (x k)) =
      ∑ i : Fin d, ∑ j : Fin d,
        ffKronMatrix (Matrix.single i j (1 : E)) (ffEbrPsi σ x (Matrix.single i j (1 : E))) := by
  ext p q
  rcases finProdFinEquiv.surjective p with ⟨⟨i₀, a⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨j₀, b⟩, rfl⟩
  have hrhs : (∑ i : Fin d, ∑ j : Fin d,
      ffKronMatrix (Matrix.single i j (1 : E))
        (ffEbrPsi σ x (Matrix.single i j (1 : E))))
      (finProdFinEquiv (i₀, a)) (finProdFinEquiv (j₀, b)) =
      ffEbrPsi σ x (Matrix.single i₀ j₀ (1 : E)) a b := by
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hrhs, ffEbrPsi_apply, sigmaConjTranspose_single_one]
  simp only [Matrix.sum_apply, Matrix.rankOneHermitian_apply, ffTensorSq_finProdFinEquiv,
    map_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.rankOneHermitian_apply, Matrix.single_apply, ite_and]
  have h1 : ∀ s : Fin d,
      (∑ r : Fin d, x k a * σ (x k r) * if j₀ = r then if i₀ = s then (1 : E) else 0 else 0) =
      if i₀ = s then x k a * σ (x k j₀) else 0 := by
    intro s; by_cases hs : i₀ = s
    · subst hs; simp
    · simp [hs]
  simp_rw [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte]
  ring

/-- Operator $\Psi(A) = \sum_{k \in [n]} x_k x_k^* A^* x_k x_k^*$ over $\mathbb{C}$ acting on
$d \times d$ complex matrices. -/
def complexEbrPsi {d n : ℕ} (x : Fin n → CSpace d) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k : Fin n,
    Matrix.rankOneHermitian (starRingEnd ℂ) (fun i ↦ x k i) * Aᴴ *
      Matrix.rankOneHermitian (starRingEnd ℂ) (fun i ↦ x k i)

theorem complexEbrPsi_def {d n : ℕ} (x : Fin n → CSpace d) (A : Matrix (Fin d) (Fin d) ℂ) :
    complexEbrPsi x A =
      ∑ k : Fin n,
        Matrix.rankOneHermitian (starRingEnd ℂ) (fun i ↦ x k i) * Aᴴ *
          Matrix.rankOneHermitian (starRingEnd ℂ) (fun i ↦ x k i) := by rfl

/-- Tensor-Choi decomposition over $\mathbb{C}$:
$\sum_{k \in [n]} (x_k^{\otimes 2})(x_k^{\otimes 2})^* =
\sum_{i, j \in [d]} e_i e_j^* \otimes \Psi(e_i e_j^*)$ on `CTensor d 2`. -/
theorem lem_ebr_esque_move_complex {d n : ℕ} (x : Fin n → CSpace d) :
    Matrix.of (fun (p q : Fin d × Fin d) ↦
      tensorOpMatrix (∑ k : Fin n, rankOneProj (tensorPower (x k) 2))
        ![p.1, p.2] ![q.1, q.2]) =
    ∑ i : Fin d, ∑ j : Fin d,
      Matrix.kroneckerMap (· * ·) (Matrix.single i j (1 : ℂ))
        (complexEbrPsi x (Matrix.single i j (1 : ℂ))) := by
  ext ⟨i₀, a⟩ ⟨j₀, b⟩
  have hsum_eval : ∀ (s : Finset (Fin n)) (u : Fin n → CTensor d 2) (f : Fin 2 → Fin d),
      (∑ k ∈ s, u k) f = ∑ k ∈ s, u k f := by
    intro s u f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih => simp [Finset.sum_insert hks, ih]
  have hlhs : tensorOpMatrix (∑ k : Fin n, rankOneProj (tensorPower (x k) 2))
      ![i₀, a] ![j₀, b] =
      ∑ k : Fin n, (x k i₀ * x k a) * (star (x k j₀) * star (x k b)) := by
    rw [tensorOpMatrix_apply, sum_apply, hsum_eval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h := tensorOpMatrix_rankOneProj (tensorPower (x k) 2) ![i₀, a] ![j₀, b]
    rw [tensorOpMatrix_apply] at h
    rw [h, tensorPower_apply, tensorPower_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul]
    ring
  have hrhs : (∑ i : Fin d, ∑ j : Fin d,
      Matrix.kroneckerMap (· * ·) (Matrix.single i j (1 : ℂ))
        (complexEbrPsi x (Matrix.single i j (1 : ℂ)))) (i₀, a) (j₀, b) =
      complexEbrPsi x (Matrix.single i₀ j₀ (1 : ℂ)) a b := by
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, ite_and]
  rw [Matrix.of_apply, hlhs, hrhs, complexEbrPsi_def]
  have hconj : (Matrix.single i₀ j₀ (1 : ℂ))ᴴ = Matrix.single j₀ i₀ (1 : ℂ) := by
    ext p q; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [hconj, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.rankOneHermitian_apply, starRingEnd_apply,
    Matrix.single_apply, ite_and]
  have h1 : ∀ s : Fin d,
      (∑ r : Fin d, x k a * star (x k r) * if j₀ = r then if i₀ = s then (1 : ℂ) else 0 else 0) =
      if i₀ = s then x k a * star (x k j₀) else 0 := by
    intro s; by_cases hs : i₀ = s
    · subst hs; simp
    · simp [hs]
  simp_rw [h1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte]
  ring

end EbrEsqueMove

/-! ### Theorem 18 (``, `L625-L647`):
Characterization of Tight Projective $2$-Designs -/

section TightDesignCharacterization

/-- Tight-design ETF parameters $a, b, c_1$ in the fixed subfield `FFBase σ` for $E^d$:
(i) $a^2 \neq b$, (ii) $a^2 - b = b c_1 / a$ when $a \neq 0$,
(iii) $d \equiv -1 \pmod{\mathrm{ringChar}(E)}$ when $a = 0$, and
(iv) $\{x_k\}_{k \in [n]}$ is an $(a, b, c_1)$-equiangular tight frame for $E^d$. -/
@[expose] def IsFFTightDesignETF {E : Type*} [Field E] (σ : E →+* E) (d : ℕ) {n : ℕ}
    (a b c₁ : E) (x : Fin n → Fin d → E) : Prop :=
  a ∈ FFBase σ ∧ b ∈ FFBase σ ∧ c₁ ∈ FFBase σ ∧
    a ^ 2 ≠ b ∧
    (a ≠ 0 → a ^ 2 - b = b * c₁ / a) ∧
    (a = 0 → (d : ZMod (ringChar E)) = -1) ∧
    IsFFETF σ (⊤ : Submodule E (Fin d → E)) a b c₁ x

theorem isFFTightDesignETF_def {E : Type*} [Field E] (σ : E →+* E) (d : ℕ) {n : ℕ}
    (a b c₁ : E) (x : Fin n → Fin d → E) :
    IsFFTightDesignETF σ d a b c₁ x =
      (a ∈ FFBase σ ∧ b ∈ FFBase σ ∧ c₁ ∈ FFBase σ ∧
        a ^ 2 ≠ b ∧
        (a ≠ 0 → a ^ 2 - b = b * c₁ / a) ∧
        (a = 0 → (d : ZMod (ringChar E)) = -1) ∧
        IsFFETF σ (⊤ : Submodule E (Fin d → E)) a b c₁ x) := by rfl

theorem isFFTightDesignETF_iff {E : Type*} [Field E] (σ : E →+* E) (d : ℕ) {n : ℕ}
    (a b c₁ : E) (x : Fin n → Fin d → E) :
    IsFFTightDesignETF σ d a b c₁ x ↔
      a ∈ FFBase σ ∧ b ∈ FFBase σ ∧ c₁ ∈ FFBase σ ∧
        a ^ 2 ≠ b ∧
        (a ≠ 0 → a ^ 2 - b = b * c₁ / a) ∧
        (a = 0 → (d : ZMod (ringChar E)) = -1) ∧
        IsFFETF σ (⊤ : Submodule E (Fin d → E)) a b c₁ x := by rfl

/-- Existential form of the tight-design ETF conditions on $\{x_k\}_{k \in [n]}$ in $E^d$:
there exist $a, b, c_1 \in \mathrm{FFBase}\,\sigma$ satisfying `IsFFTightDesignETF`. -/
@[expose] def IsFFSomeTightDesignETF {E : Type*} [Field E] (σ : E →+* E) (d : ℕ) {n : ℕ}
    (x : Fin n → Fin d → E) : Prop :=
  ∃ a b c₁ : E, IsFFTightDesignETF σ d a b c₁ x

theorem isFFSomeTightDesignETF_def {E : Type*} [Field E] (σ : E →+* E) (d : ℕ) {n : ℕ}
    (x : Fin n → Fin d → E) :
    IsFFSomeTightDesignETF σ d x = (∃ a b c₁ : E, IsFFTightDesignETF σ d a b c₁ x) := by rfl

theorem isFFSomeTightDesignETF_iff {E : Type*} [Field E] (σ : E →+* E) (d : ℕ) {n : ℕ}
    (x : Fin n → Fin d → E) :
    IsFFSomeTightDesignETF σ d x ↔ ∃ a b c₁ : E, IsFFTightDesignETF σ d a b c₁ x := by rfl

/-- Tight-design implication `(a) ∧ (c) ⇒ (b)`: in odd characteristic with $0 < d$, a projective
$2$-design satisfying the tight-design ETF conditions has size $n = d^2$. -/
theorem thm_tight_design_ac_imp_b {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} (hd : 0 < d) {x : Fin n → Fin d → E}
    (ha : IsFFSomeProjectiveTwoDesign σ x) (hc : IsFFSomeTightDesignETF σ d x) :
    n = d ^ 2 := by
  have hge : d ^ 2 ≤ n := thm_finite_field_bound_of_some σ hchar ha
  rcases hc with ⟨a, b, c₁, hc'⟩
  exact le_antisymm (prop_gerzon_bound σ hd hc'.2.2.2.1 hc'.2.2.2.2.2.2.toEquiangularSystem) hge

/-- Parameterized tight-design implication `(a) ∧ (b) ⇒ (c)`: an $(a, c_1, c_2)$-projective
$2$-design of size $n = d^2$ ($0 < d$, $\mathrm{char}(E) \neq 2$) determines an angle parameter
$b$ satisfying `IsFFTightDesignETF` and $c_2 = 2(a^2 - b)$. -/
theorem thm_tight_design_ab_imp_c_param {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} (hd : 0 < d) {a c₁ c₂ : E} {x : Fin n → Fin d → E}
    (hx : IsFFProjectiveTwoDesign σ a c₁ c₂ x) (hn : n = d ^ 2) :
    ∃ b : E, IsFFTightDesignETF σ d a b c₁ x ∧ c₂ = 2 * (a ^ 2 - b) := by
  classical
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hn_pos : 0 < n := by rw [hn]; positivity
  have hc₂ : c₂ ≠ 0 := fun hc₂0 ↦ by
    subst hc₂0; have hge := card_ge_sq_add_of_c₂_eq_zero σ hchar hx; omega
  have hframe1 : ∑ k : Fin n, ffOuter σ (x k) = c₁ • (1 : Matrix (Fin d) (Fin d) E) := by
    have h := (prop_tightFrame_eq_rankOneSum σ (isFFNondegenerate_top σ d) c₁
      hx.2.2.2.2.1.2.1).mp hx.2.2.2.2.1.2.2.2
    rwa [ffOrthProjMatrix_top] at h
  have hid_scalar : (1 : E) = 2 * a * c₁ / c₂ - (d : E) := by
    have hI := lem_decomposition_of_A σ hchar hx hc₂ 1
    have hsq : ∀ k : Fin n, ffOuter σ (x k) * 1 * ffOuter σ (x k) = a • ffOuter σ (x k) :=
      fun k ↦ by rw [Matrix.mul_one, ffOuter_mul_self, hx.2.2.2.1 k]
    simp_rw [hsq, ← Finset.smul_sum, hframe1, Matrix.trace_one, Fintype.card_fin,
      smul_smul] at hI
    have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) E ↦ M ⟨0, hd⟩ ⟨0, hd⟩) hI
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h00
    linear_combination h00
  have hntf_rel : (n : E) * a = c₁ * (d : E) := by
    have h := prop_parameter_relations_ntf σ (isFFNondegenerate_top σ d) hx.toNTF
    rwa [finrank_top, Module.finrank_fin_fun] at h
  have ha_iff_hc₁ : a = 0 ↔ c₁ = 0 := by
    constructor
    · intro ha0
      have hd_neg1 : (d : E) = -1 := by
        rw [ha0, mul_zero, zero_mul, zero_div, zero_sub] at hid_scalar
        linear_combination hid_scalar
      rw [ha0, mul_zero, hd_neg1] at hntf_rel
      linear_combination hntf_rel
    · intro hc₁0
      have hd_neg1 : (d : E) = -1 := by
        rw [hc₁0, mul_zero, zero_div, zero_sub] at hid_scalar
        linear_combination hid_scalar
      have hn1 : (n : E) = 1 := by rw [hn, Nat.cast_pow, hd_neg1]; ring
      rw [hc₁0, zero_mul, hn1, one_mul] at hntf_rel
      exact hntf_rel
  by_cases hc₁ : c₁ = 0
  · -- Case III: c₁ = 0 and c₂ ≠ 0 (`L760-L797`)
    have ha0 : a = 0 := ha_iff_hc₁.mpr hc₁
    have hd_mod : (d : ZMod (ringChar E)) = -1 := by
      rw [zmod_ringChar_eq_neg_one_iff]
      rw [hc₁, mul_zero, zero_div, zero_sub] at hid_scalar
      linear_combination hid_scalar
    let b : E := -c₂ / 2
    have hb_base : b ∈ FFBase σ := by
      have hc₂_eq : σ c₂ = c₂ := hx.2.2.1
      rw [RingHom.mem_eqLocusField, RingHom.id_apply]
      simp [b, hc₂_eq, map_ofNat]
    have hab : a ^ 2 ≠ b := by
      rw [ha0, zero_pow two_ne_zero]
      intro hb0
      have hmul := congrArg (· * 2) hb0.symm
      simp only [b, div_mul_cancel₀ _ h2, zero_mul, neg_eq_zero] at hmul
      exact hc₂ hmul
    let trL : Matrix (Fin d) (Fin d) E →ₗ[E] E := Matrix.traceLinearMap (Fin d) E E
    have htr_surj : Function.Surjective trL := fun r ↦
      ⟨Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ r, by simp [trL, Matrix.traceLinearMap_apply]⟩
    let T_E := LinearMap.ker trL
    have hfin_TE : Module.finrank E T_E = d ^ 2 - 1 := by
      change Module.finrank E (LinearMap.ker trL) = d ^ 2 - 1
      have hrk := LinearMap.finrank_range_add_finrank_ker trL
      rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, Module.finrank_self,
        Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrk
      have hd2 : d ^ 2 = d * d := sq d
      omega
    let L_E : (Fin n → E) →ₗ[E] T_E :=
      { toFun := fun c ↦
          ⟨∑ k : Fin n, c k • ffOuter σ (x k), by
            rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sum]
            simp [ffOuter_trace, hx.2.2.2.1, ha0]⟩
        map_add' := fun c₁' c₂' ↦ by ext i j; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by ext i j; simp [Finset.smul_sum, smul_smul] }
    have hLE_surj : Function.Surjective L_E := by
      rintro ⟨A, hA⟩
      have hAtr : A.trace = 0 := LinearMap.mem_ker.mp hA
      refine ⟨fun k ↦ (2 / c₂) * (ffOuter σ (x k) * A).trace, ?_⟩
      ext p q
      have hdecomp := lem_decomposition_of_A σ hchar hx hc₂ A
      rw [hAtr, zero_smul, sub_zero, Finset.smul_sum] at hdecomp
      simp_rw [← ffOuter_mul_matrix_mul_ffOuter, smul_smul] at hdecomp
      exact congrArg (fun M : Matrix (Fin d) (Fin d) E ↦ M p q) hdecomp.symm
    have hfin_ker : Module.finrank E (LinearMap.ker L_E) = 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker L_E
      rw [LinearMap.range_eq_top.mpr hLE_surj, finrank_top, hfin_TE,
        Module.finrank_fin_fun] at hrk
      have hd2 : 0 < d ^ 2 := by positivity
      omega
    let u₀ : Fin n → E := fun _ ↦ 1
    have hu₀_ker : u₀ ∈ LinearMap.ker L_E := by
      rw [LinearMap.mem_ker]; ext p q
      have hsum0 : ∑ k : Fin n, ffOuter σ (x k) = 0 := by simpa [hc₁] using hframe1
      simpa [L_E, u₀] using congrArg (fun M : Matrix (Fin d) (Fin d) E ↦ M p q) hsum0
    have hu₀_ne : (⟨u₀, hu₀_ker⟩ : LinearMap.ker L_E) ≠ 0 := fun h0 ↦
      one_ne_zero (congrFun (congrArg Subtype.val h0) ⟨0, hn_pos⟩)
    have hspan_u₀ : Submodule.span E ({(⟨u₀, hu₀_ker⟩ : LinearMap.ker L_E)} : Set _) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu₀_ne, hfin_ker])
    have hker_const : ∀ z : Fin n → E,
        ∑ k : Fin n, z k • ffOuter σ (x k) = 0 → ∃ r : E, ∀ k : Fin n, z k = r := by
      intro z hz
      have hz_ker : z ∈ LinearMap.ker L_E := LinearMap.mem_ker.mpr (Subtype.ext hz)
      have hmem : (⟨z, hz_ker⟩ : LinearMap.ker L_E) ∈
          Submodule.span E ({(⟨u₀, hu₀_ker⟩ : LinearMap.ker L_E)} : Set _) := by
        rw [hspan_u₀]; trivial
      rcases Submodule.mem_span_singleton.mp hmem with ⟨r, hr⟩
      exact ⟨r, fun k ↦ by simpa [u₀] using congrFun (congrArg Subtype.val hr.symm) k⟩
    have hetf_off : ∀ k ℓ : Fin n, k ≠ ℓ →
        ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b := by
      intro k ℓ hkℓ
      have hdecomp := lem_decomposition_of_A σ hchar hx hc₂ (ffOuter σ (x ℓ))
      rw [ffOuter_trace, hx.2.2.2.1 ℓ, ha0, zero_smul, sub_zero, Finset.smul_sum] at hdecomp
      simp_rw [ffOuter_mul_ffOuter_mul_ffOuter, smul_smul] at hdecomp
      let z : Fin n → E := fun m ↦
        (2 / c₂) * (ffInner σ (x m) (x ℓ) * ffInner σ (x ℓ) (x m)) - if m = ℓ then 1 else 0
      have hz0 : ∑ m : Fin n, z m • ffOuter σ (x m) = 0 := by
        simp only [z, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hdecomp, sub_self]
      rcases hker_const z hz0 with ⟨r, hr⟩
      have hrℓ : r = -1 := by
        have hℓ := (hr ℓ).symm
        simp only [z, hx.2.2.2.1 ℓ, ha0, mul_zero, ↓reduceIte, zero_sub] at hℓ
        exact hℓ
      have hzk : z k = -1 := (hr k).trans hrℓ
      simp only [z, hkℓ, ↓reduceIte, sub_zero] at hzk
      have hmul := congrArg (fun t ↦ (c₂ / 2) * t) hzk
      have hunit : (c₂ / 2) * ((2 / c₂) * (ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k))) =
          ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) := by field_simp [h2, hc₂]
      rw [hunit] at hmul
      calc
        ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = (c₂ / 2) * (-1) := hmul
        _ = b := by simp only [b]; ring
    refine ⟨b, ⟨hx.1, hb_base, hx.2.1, hab, fun hne ↦ absurd ha0 hne, fun _ ↦ hd_mod,
      ⟨hb_base, hx.toNTF, hetf_off⟩⟩, ?_⟩
    rw [ha0]; simp only [b]; field_simp [h2]; ring
  · -- Case II: c₁ ≠ 0 and c₂ ≠ 0 (`L715-L759`)
    have ha : a ≠ 0 := fun ha0 ↦ hc₁ (ha_iff_hc₁.mp ha0)
    let b : E := a * c₂ / (2 * c₁)
    have hb_base : b ∈ FFBase σ := by
      have ha_eq : σ a = a := hx.1
      have hc₁_eq : σ c₁ = c₁ := hx.2.1
      have hc₂_eq : σ c₂ = c₂ := hx.2.2.1
      rw [RingHom.mem_eqLocusField, RingHom.id_apply]
      simp [b, ha_eq, hc₁_eq, hc₂_eq, map_ofNat]
    let S : (Fin n → E) →ₗ[E] Matrix (Fin d) (Fin d) E :=
      { toFun := fun c ↦ ∑ k : Fin n, c k • ffOuter σ (x k)
        map_add' := fun c₁' c₂' ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
    have h1_eq : (1 : Matrix (Fin d) (Fin d) E) = c₁⁻¹ • ∑ k : Fin n, ffOuter σ (x k) := by
      rw [hframe1, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
    have hdecomp_unique : ∀ A : Matrix (Fin d) (Fin d) E,
        S (fun k ↦ (2 / c₂) * (ffOuter σ (x k) * A).trace - c₁⁻¹ * A.trace) = A := by
      intro A
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, sub_smul, Finset.sum_sub_distrib]
      conv_rhs => rw [lem_decomposition_of_A σ hchar hx hc₂ A, h1_eq]
      congr 1
      · rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← ffOuter_mul_matrix_mul_ffOuter, smul_smul]
      · rw [smul_smul, mul_comm A.trace c₁⁻¹, Finset.smul_sum]
    have hS_inj : Function.Injective S := by
      have hS_surj : Function.Surjective S := fun A ↦ ⟨_, hdecomp_unique A⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker S
      rw [LinearMap.range_eq_top.mpr hS_surj, finrank_top, Module.finrank_matrix,
        Fintype.card_fin, Module.finrank_self, mul_one, Module.finrank_fin_fun] at hrk
      have hd2 : d ^ 2 = d * d := sq d
      have hker0 : Module.finrank E (LinearMap.ker S) = 0 := by omega
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have hv_ker : v ∈ LinearMap.ker S := LinearMap.mem_ker.mpr hv
      have hnt : Nontrivial (LinearMap.ker S) :=
        ⟨⟨⟨v, hv_ker⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
      have hpos : 0 < Module.finrank E (LinearMap.ker S) := Module.finrank_pos
      omega
    have hcoeff : ∀ k ℓ : Fin n,
        (2 / c₂) * (ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k)) - c₁⁻¹ * a =
          if k = ℓ then 1 else 0 := by
      intro k ℓ
      have heq : S (fun m ↦ (2 / c₂) * (ffOuter σ (x m) * ffOuter σ (x ℓ)).trace -
          c₁⁻¹ * (ffOuter σ (x ℓ)).trace) = S (Pi.single ℓ 1) := by
        rw [hdecomp_unique]; simp [S, Pi.single_apply]
      simpa [trace_ffOuter_mul_ffOuter, ffOuter_trace, hx.2.2.2.1 ℓ, Pi.single_apply] using
        congrFun (hS_inj heq) k
    have hdiag : (2 / c₂) * a ^ 2 - c₁⁻¹ * a = 1 := by
      simpa [hx.2.2.2.1 ⟨0, hn_pos⟩, sq] using hcoeff ⟨0, hn_pos⟩ ⟨0, hn_pos⟩
    have hb_eq : (2 / c₂) * b - c₁⁻¹ * a = 0 := by
      simp only [b]; field_simp [h2, hc₁, hc₂]; ring
    have hab_diff : a ^ 2 - b = c₂ / 2 := by
      have hsub : (2 / c₂) * (a ^ 2 - b) = 1 := by linear_combination hdiag - hb_eq
      have hmul := congrArg (fun t ↦ (c₂ / 2) * t) hsub
      have hunit : (c₂ / 2) * ((2 / c₂) * (a ^ 2 - b)) = a ^ 2 - b := by field_simp [h2, hc₂]
      simpa [hunit] using hmul
    have hab : a ^ 2 ≠ b := fun heq ↦ by
      rw [heq, sub_self] at hab_diff
      have hmul := congrArg (· * 2) hab_diff.symm
      exact hc₂ (by simpa [div_mul_cancel₀ _ h2] using hmul)
    have hetf_off : ∀ k ℓ : Fin n, k ≠ ℓ →
        ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) = b := by
      intro k ℓ hkℓ
      have h0 := hcoeff k ℓ
      simp only [hkℓ, ↓reduceIte] at h0
      have hdiff : (2 / c₂) * (ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k) - b) = 0 := by
        linear_combination h0 - hb_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (div_ne_zero h2 hc₂))
    have hrel_ii : a ^ 2 - b = b * c₁ / a := by
      rw [hab_diff]; simp only [b]; field_simp [h2, hc₁, ha]
    refine ⟨b, ⟨hx.1, hb_base, hx.2.1, hab, fun _ ↦ hrel_ii, fun ha0 ↦ absurd ha0 ha,
      ⟨hb_base, hx.toNTF, hetf_off⟩⟩, ?_⟩
    rw [hab_diff]; field_simp [h2]

/-- Tight-design implication `(a) ∧ (b) ⇒ (c)`: in odd characteristic with $0 < d$, every
projective $2$-design of size $n = d^2$ satisfies the tight-design ETF conditions. -/
theorem thm_tight_design_ab_imp_c {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} (hd : 0 < d) {x : Fin n → Fin d → E}
    (ha : IsFFSomeProjectiveTwoDesign σ x) (hb : n = d ^ 2) :
    IsFFSomeTightDesignETF σ d x := by
  rcases ha with ⟨a, c₁, c₂, hx⟩
  rcases thm_tight_design_ab_imp_c_param σ hchar hd hx hb with ⟨b, hbc, _⟩
  exact ⟨a, b, c₁, hbc⟩

/-- Decomposition of any $d \times d$ matrix over $E$ as $A_1 + \theta A_2$ with
$A_1, A_2 \in \mathrm{Herm}_\sigma(d)$ and $\theta \notin \mathbb{F}_q$. -/
private lemma exists_hermitian_decomp {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) E) :
    ∃ θ : E, θ ∉ FFBase σ ∧
      ∃ A₁ A₂ : Matrix (Fin d) (Fin d) E,
        A₁.IsSigmaHermitian σ ∧ A₂.IsSigmaHermitian σ ∧ A = A₁ + θ • A₂ := by
  obtain ⟨θ, hθ⟩ :=
    RingHom.exists_notMem_eqLocusField (FiniteField.IsQuadraticInvolution.ne_id (σ := σ))
  have hθ_ne : θ - σ θ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hθ (RingHom.mem_eqLocusField.mpr h.symm)
  let A₁ : Matrix (Fin d) (Fin d) E := (θ - σ θ)⁻¹ • (θ • A.sigmaConjTranspose σ - σ θ • A)
  let A₂ : Matrix (Fin d) (Fin d) E := (θ - σ θ)⁻¹ • (A - A.sigmaConjTranspose σ)
  have h1 : A₁.IsSigmaHermitian σ := Matrix.IsSigmaHermitian.ext fun i j ↦ by
    simp only [A₁, Matrix.smul_apply, Matrix.sub_apply, Matrix.sigmaConjTranspose_apply,
      smul_eq_mul, map_mul, map_sub, map_inv₀]
    rw [FiniteField.IsQuadraticInvolution.involutive (σ := σ) θ,
      FiniteField.IsQuadraticInvolution.involutive (σ := σ) (A i j), ← neg_sub θ (σ θ), inv_neg]
    ring
  have h2 : A₂.IsSigmaHermitian σ := Matrix.IsSigmaHermitian.ext fun i j ↦ by
    simp only [A₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.sigmaConjTranspose_apply,
      smul_eq_mul, map_mul, map_sub, map_inv₀]
    rw [FiniteField.IsQuadraticInvolution.involutive (σ := σ) θ,
      FiniteField.IsQuadraticInvolution.involutive (σ := σ) (A i j), ← neg_sub θ (σ θ), inv_neg]
    ring
  refine ⟨θ, hθ, A₁, A₂, h1, h2, ?_⟩
  ext i j
  simp only [A₁, A₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.sigmaConjTranspose_apply, smul_eq_mul]
  field_simp [hθ_ne]; ring

private lemma le_span_E_of_mem_span_base {E : Type*} [Field E] (σ : E →+* E) {d n : ℕ}
    {f : Fin n → Matrix (Fin d) (Fin d) E} {M : Matrix (Fin d) (Fin d) E}
    (hM : M ∈ Submodule.span (FFBase σ) (Set.range f)) :
    M ∈ Submodule.span E (Set.range f) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hM ⊢
  rcases hM with ⟨c, rfl⟩
  exact ⟨fun k ↦ (c k : E), by rfl⟩

/-- Parameterized tight-design implication `(b) ∧ (c) ⇒ (a)`: in odd characteristic with $0 < d$,
a collection of $n = d^2$ vectors satisfying `IsFFTightDesignETF σ d a b c₁ x` forms an
$(a, c_1, 2(a^2 - b))$-projective $2$-design. -/
theorem thm_tight_design_bc_imp_a_param {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} (hd : 0 < d) {a b c₁ : E} {x : Fin n → Fin d → E}
    (hn : n = d ^ 2) (hc : IsFFTightDesignETF σ d a b c₁ x) :
    IsFFProjectiveTwoDesign σ a c₁ (2 * (a ^ 2 - b)) x := by
  classical
  have h2 : (2 : E) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  rcases hc with ⟨ha_base, hb_base, hc₁_base, hab, hrel_nz, hrel_z, hetf⟩
  let c₂ : E := 2 * (a ^ 2 - b)
  have hσ_ab : σ (a ^ 2 - b) = a ^ 2 - b := by
    have ha_eq : σ a = a := ha_base
    have hb_eq : σ b = b := hb_base
    simp [ha_eq, hb_eq]
  have hc₂_base : c₂ ∈ FFBase σ := by
    rw [RingHom.mem_eqLocusField, RingHom.id_apply]; simp [c₂, hσ_ab, map_ofNat]
  have hc₂_ne : c₂ ≠ 0 := mul_ne_zero h2 (sub_ne_zero.mpr hab)
  have hframe1 : ∑ k : Fin n, ffOuter σ (x k) = c₁ • (1 : Matrix (Fin d) (Fin d) E) := by
    have h := (prop_tightFrame_eq_rankOneSum σ (isFFNondegenerate_top σ d) c₁
      hetf.2.1.2.1.2.1).mp hetf.2.1.2.1.2.2.2
    rwa [ffOrthProjMatrix_top] at h
  have hpsiStar_outer : ∀ ℓ : Fin n,
      ffEbrPsiStar σ x (ffOuter σ (x ℓ)) =
        (a ^ 2 - b) • ffOuter σ (x ℓ) + (b * c₁) • (1 : Matrix (Fin d) (Fin d) E) := by
    intro ℓ
    rw [ffEbrPsiStar_apply]
    simp_rw [ffOuter_mul_ffOuter_mul_ffOuter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), hetf.2.1.2.2 ℓ, ← sq]
    have herase : ∑ k ∈ Finset.univ.erase ℓ,
        (ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k)) • ffOuter σ (x k) =
        b • (c₁ • (1 : Matrix (Fin d) (Fin d) E) - ffOuter σ (x ℓ)) := by
      have hterm : ∀ k ∈ Finset.univ.erase ℓ,
          (ffInner σ (x k) (x ℓ) * ffInner σ (x ℓ) (x k)) • ffOuter σ (x k) =
            b • ffOuter σ (x k) :=
        fun k hk ↦ by rw [hetf.2.2 k ℓ (Finset.ne_of_mem_erase hk)]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
      congr 1
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ ffOuter σ (x k)) (Finset.mem_univ ℓ)
      rw [hframe1] at hsplit
      exact eq_sub_of_add_eq' hsplit
    rw [herase, smul_sub, smul_smul]; ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let target : Matrix (Fin d) (Fin d) E →ₗ[E] Matrix (Fin d) (Fin d) E :=
    { toFun := fun A ↦ (a ^ 2 - b) • (A + A.trace • 1)
      map_add' := fun A B ↦ by simp only [Matrix.trace_add, add_smul]; module
      map_smul' := fun r A ↦ by
        simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
        ext p q; simp; ring }
  have hpsiStar_all : ∀ A : Matrix (Fin d) (Fin d) E, ffEbrPsiStar σ x A = target A := by
    by_cases ha : a = 0
    · -- Case II: `a = 0` (`L844-L879`)
      have hd_neg1 : (d : E) = -1 :=
        eq_neg_of_add_eq_zero_left ((zmod_ringChar_eq_neg_one_iff d).mp (hrel_z ha))
      have hc₁0 : c₁ = 0 := by
        have hntf := prop_parameter_relations_ntf σ (isFFNondegenerate_top σ d) hetf.2.1
        rw [finrank_top, Module.finrank_fin_fun, ha, mul_zero, hd_neg1] at hntf
        linear_combination hntf
      have hgerz := prop_gerzon_eq_zero σ hd (by simpa [ha] using hab) hn
        (by simpa [ha] using hetf.toEquiangularSystem)
      have hpsi_outer0 : ∀ ℓ : Fin n,
          ffEbrPsiStar σ x (ffOuter σ (x ℓ)) = -b • ffOuter σ (x ℓ) := fun ℓ ↦ by
        rw [hpsiStar_outer ℓ, ha, hc₁0, mul_zero, zero_smul, add_zero, zero_pow two_ne_zero,
          zero_sub]
      have hspan_tr0 : ∀ M : Matrix (Fin d) (Fin d) E, M.trace = 0 →
          M ∈ Submodule.span E (Set.range fun k : Fin n ↦ ffOuter σ (x k)) := by
        intro M hMtr
        obtain ⟨θ, hθ, M₁, M₂, hM₁, hM₂, rfl⟩ := exists_hermitian_decomp σ M
        have htr1_base : M₁.trace ∈ FFBase σ := by
          rw [RingHom.mem_eqLocusField, RingHom.id_apply, Matrix.trace, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hM₁.apply i i
        have htr2_base : M₂.trace ∈ FFBase σ := by
          rw [RingHom.mem_eqLocusField, RingHom.id_apply, Matrix.trace, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ hM₂.apply i i
        rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hMtr
        have htr2_zero : M₂.trace = 0 := by
          by_contra hne
          have hθ_eq : θ = -M₁.trace * (M₂.trace)⁻¹ := by
            field_simp [hne]; linear_combination hMtr
          exact hθ (hθ_eq ▸ Subfield.mul_mem _ (Subfield.neg_mem _ htr1_base)
            (Subfield.inv_mem _ htr2_base))
        have htr1_zero : M₁.trace = 0 := by rwa [htr2_zero, mul_zero, add_zero] at hMtr
        have hM₁_mem : M₁ ∈ Submodule.span E (Set.range fun k : Fin n ↦ ffOuter σ (x k)) :=
          le_span_E_of_mem_span_base σ (hgerz.1.symm ▸ ⟨hM₁, htr1_zero⟩)
        have hM₂_mem : M₂ ∈ Submodule.span E (Set.range fun k : Fin n ↦ ffOuter σ (x k)) :=
          le_span_E_of_mem_span_base σ (hgerz.1.symm ▸ ⟨hM₂, htr2_zero⟩)
        exact Submodule.add_mem _ hM₁_mem (Submodule.smul_mem _ θ hM₂_mem)
      have hpsi_tr0 : ∀ M : Matrix (Fin d) (Fin d) E, M.trace = 0 →
          ffEbrPsiStar σ x M = -b • M := by
        intro M hMtr
        have hM_mem := hspan_tr0 M hMtr
        rw [Submodule.mem_span_range_iff_exists_fun] at hM_mem
        rcases hM_mem with ⟨c, rfl⟩
        simp only [map_sum, map_smul, hpsi_outer0, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
      have hpsi_one : ffEbrPsiStar σ x 1 = 0 := by
        rw [ffEbrPsiStar_apply]
        have hsq : ∀ k : Fin n, ffOuter σ (x k) * 1 * ffOuter σ (x k) = 0 := fun k ↦ by
          rw [Matrix.mul_one, ffOuter_mul_self, hetf.2.1.2.2 k, ha, zero_smul]
        simp_rw [hsq, Finset.sum_const_zero]
      intro A
      let Ahat : Matrix (Fin d) (Fin d) E := A + A.trace • 1
      have hAhat_tr : Ahat.trace = 0 := by
        simp only [Ahat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, hd_neg1]
        ring
      have hA_eq : A = Ahat - A.trace • 1 := by simp [Ahat]
      calc
        ffEbrPsiStar σ x A = ffEbrPsiStar σ x (Ahat - A.trace • 1) := by rw [← hA_eq]
        _ = ffEbrPsiStar σ x Ahat - A.trace • ffEbrPsiStar σ x 1 := by rw [map_sub, map_smul]
        _ = -b • Ahat := by rw [hpsi_tr0 Ahat hAhat_tr, hpsi_one, smul_zero, sub_zero]
        _ = target A := by simp [target, Ahat, ha]
    · -- Case I: `a ≠ 0` (`L812-L825`)
      have hbc₁ : b * c₁ = (a ^ 2 - b) * a := by
        rw [hrel_nz ha]; exact (div_mul_cancel₀ (b * c₁) ha).symm
      have hagree : ∀ ℓ : Fin n, ffEbrPsiStar σ x (ffOuter σ (x ℓ)) = target (ffOuter σ (x ℓ)) :=
        fun ℓ ↦ by
          rw [hpsiStar_outer ℓ]
          simp only [target, LinearMap.coe_mk, AddHom.coe_mk, ffOuter_trace, hetf.2.1.2.2 ℓ,
            smul_add, smul_smul, hbc₁]
      have hgerz := prop_gerzon_eq_nonzero σ hab ha hn hetf.toEquiangularSystem
      have hspan_all : ∀ A : Matrix (Fin d) (Fin d) E,
          A ∈ Submodule.span E (Set.range fun k : Fin n ↦ ffOuter σ (x k)) := by
        intro A
        obtain ⟨θ, _, A₁, A₂, hA₁, hA₂, rfl⟩ := exists_hermitian_decomp σ A
        exact Submodule.add_mem _
          (le_span_E_of_mem_span_base σ (hgerz.2.symm ▸ hA₁))
          (Submodule.smul_mem _ θ (le_span_E_of_mem_span_base σ (hgerz.2.symm ▸ hA₂)))
      intro A
      have hA_mem := hspan_all A
      rw [Submodule.mem_span_range_iff_exists_fun] at hA_mem
      rcases hA_mem with ⟨c, rfl⟩
      simp_rw [map_sum, map_smul, hagree]
  have hσ_inv := FiniteField.IsQuadraticInvolution.involutive (σ := σ)
  have hpsi_single : ∀ i j : Fin d,
      ffEbrPsi σ x (Matrix.single i j (1 : E)) =
        (a ^ 2 - b) • (Matrix.single j i (1 : E) +
          (if i = j then (1 : E) else 0) • (1 : Matrix (Fin d) (Fin d) E)) := by
    intro i j
    rw [ffEbrPsi_eq_sigmaConjTranspose_psiStar hσ_inv, hpsiStar_all]
    have hsmul_ct : ∀ (r : E) (M : Matrix (Fin d) (Fin d) E),
        (r • M).sigmaConjTranspose σ = σ r • M.sigmaConjTranspose σ :=
      fun r M ↦ by ext p q; simp [Matrix.sigmaConjTranspose_apply]
    have hadd_ct : ∀ M N : Matrix (Fin d) (Fin d) E,
        (M + N).sigmaConjTranspose σ = M.sigmaConjTranspose σ + N.sigmaConjTranspose σ :=
      fun M N ↦ by ext p q; simp [Matrix.sigmaConjTranspose_apply]
    change ((a ^ 2 - b) • (Matrix.single i j (1 : E) +
      (Matrix.single i j (1 : E)).trace • 1)).sigmaConjTranspose σ = _
    rw [trace_single_eq_ite, hsmul_ct, hσ_ab, hadd_ct, sigmaConjTranspose_single_one, hsmul_ct,
      sigmaConjTranspose_one_mat]
    have hσ_ite : σ (if i = j then (1 : E) else 0) = if i = j then 1 else 0 := by
      split_ifs <;> simp
    rw [hσ_ite]
  have hsum_tensor : ∑ k : Fin n, ffOuter σ (ffTensorSq (x k)) = c₂ • ffSymProjMatrix E d := by
    rw [lem_ebr_esque_move_ff σ x]
    simp_rw [hpsi_single, ffKronMatrix_smul_right, ← Finset.smul_sum, ffSymProjMatrix_def,
      smul_smul]
    have hcoeff_eq : c₂ * (2 : E)⁻¹ = a ^ 2 - b := by simp only [c₂]; field_simp [h2]
    rw [hcoeff_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [ffKronMatrix_add_right, Finset.sum_add_distrib]
    rw [add_comm]; congr 1
    have hdiag_term : ∀ j : Fin d,
        ffKronMatrix (Matrix.single i j (1 : E))
          ((if i = j then (1 : E) else 0) • (1 : Matrix (Fin d) (Fin d) E)) =
        if i = j then ffKronMatrix (Matrix.single i j (1 : E)) 1 else 0 := by
      intro j; by_cases hij : i = j
      · simp [hij]
      · ext p q; simp [hij]
    simp_rw [hdiag_term, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte, ← sum_single_diag_eq_one d, ffKronMatrix_sum_right]
  let hV := isFFNondegenerate_ffSymTensorSubspace σ hchar d
  have hxV : ∀ k : Fin n, ffTensorSq (x k) ∈ ffSymTensorSubspace E d :=
    fun k ↦ ffTensorSq_mem_ffSymTensorSubspace (x k)
  have hsum_vec : ∀ y ∈ ffSymTensorSubspace E d,
      ∑ k : Fin n, ffInner σ (ffTensorSq (x k)) y • ffTensorSq (x k) = c₂ • y := by
    rw [prop_tightFrame_eq_rankOneSum σ hV c₂ hxV, ffOrthProjMatrix_ffSymTensorSubspace σ hchar d]
    exact hsum_tensor
  have hspan_sym : Submodule.span E (Set.range fun k : Fin n ↦ ffTensorSq (x k)) =
      ffSymTensorSubspace E d :=
    span_eq_of_tight_sum_ne_zero σ hc₂_ne hxV hsum_vec
  exact ⟨ha_base, hc₁_base, hc₂_base, hetf.2.1.2.2, hetf.2.1.2.1,
    ⟨hc₂_base, hxV, hspan_sym, hsum_vec⟩⟩

/-- Tight-design implication `(b) ∧ (c) ⇒ (a)`: in odd characteristic with $0 < d$, a system of
$n = d^2$ vectors satisfying the tight-design ETF conditions forms a projective $2$-design. -/
theorem thm_tight_design_bc_imp_a {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} (hd : 0 < d) {x : Fin n → Fin d → E}
    (hb : n = d ^ 2) (hc : IsFFSomeTightDesignETF σ d x) :
    IsFFSomeProjectiveTwoDesign σ x := by
  rcases hc with ⟨a, b, c₁, hc'⟩
  exact ⟨a, c₁, 2 * (a ^ 2 - b), thm_tight_design_bc_imp_a_param σ hchar hd hb hc'⟩

/-- Characterization of tight projective $2$-designs over finite fields of odd characteristic with
$0 < d$: any two of (a) projective $2$-design, (b) $n = d^2$, and (c) tight-design ETF conditions
imply the third, and when (b) and (c) hold for $(a, b, c_1)$, $\{x_k\}_{k \in [n]}$ is an
$(a, c_1, 2(a^2 - b))$-projective $2$-design. -/
theorem thm_characterization_of_tight_designs {E : Type*} [Field E] [Finite E]
    (σ : E →+* E) [FiniteField.IsQuadraticInvolution σ] (hchar : ringChar E ≠ 2)
    {d n : ℕ} (hd : 0 < d) (x : Fin n → Fin d → E) :
    (IsFFSomeProjectiveTwoDesign σ x ∧ IsFFSomeTightDesignETF σ d x → n = d ^ 2) ∧
    (IsFFSomeProjectiveTwoDesign σ x ∧ n = d ^ 2 → IsFFSomeTightDesignETF σ d x) ∧
    (n = d ^ 2 ∧ IsFFSomeTightDesignETF σ d x → IsFFSomeProjectiveTwoDesign σ x) ∧
    (∀ a b c₁ : E, n = d ^ 2 → IsFFTightDesignETF σ d a b c₁ x →
      IsFFProjectiveTwoDesign σ a c₁ (2 * (a ^ 2 - b)) x) :=
  ⟨fun ⟨ha, hc⟩ ↦ thm_tight_design_ac_imp_b σ hchar hd ha hc,
   fun ⟨ha, hb⟩ ↦ thm_tight_design_ab_imp_c σ hchar hd ha hb,
   fun ⟨hb, hc⟩ ↦ thm_tight_design_bc_imp_a σ hchar hd hb hc,
   fun _ _ _ hb hc ↦ thm_tight_design_bc_imp_a_param σ hchar hd hb hc⟩

end TightDesignCharacterization

end Papers.arxiv_2101_11756
