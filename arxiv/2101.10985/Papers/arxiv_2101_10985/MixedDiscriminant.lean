module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter E. Frenkel, "Classical simulations of
   communication channels", arXiv:2101.10985 (v4), https://arxiv.org/abs/2101.10985, DOI:
   https://doi.org/10.22331/q-2022-06-29-751. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10985.Defs
public import PaperLib.Analysis.Matrix.AscendingWeyl

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Complex Mixed Discriminants and Spectral Inequalities

Formalizes the complex mixed discriminant, Bapat's nonnegativity inequality for positive
semidefinite matrices, and the eigenvalue-sum inequalities of Section 2 in Péter E. Frenkel,
*Classical simulations of communication channels* (`arXiv:2101.10985v4`).

## Main declarations
- `Papers.arxiv_2101_10985.complexMixedDiscriminant`: the mixed discriminant
  `D(E_1, ..., E_n)` of an `n`-tuple of `n × n` complex matrices.
- `Papers.arxiv_2101_10985.complexMixedDiscriminant_const`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_one`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_comp_perm`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_update_add`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_update_smul`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_update_zero`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_update_sum`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_sum`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_unitary_conj`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_diagonal`,
  `Papers.arxiv_2101_10985.complexMixedDiscriminant_repeat_add`,
  `Papers.arxiv_2101_10985.sum_povm_discriminant_card_gt_eq`:
  symmetry, multilinearity, unitary conjugation invariance, diagonal evaluation, and binomial /
  POVM expansions of the complex mixed discriminant.
- `Papers.arxiv_2101_10985.complexMixedDiscriminant_nonneg_of_posSemidef`:
  Bapat's inequality (`D(E_1, ..., E_n) ≥ 0` for positive semidefinite Hermitian matrices).
- `Papers.arxiv_2101_10985.sum_sub_card_pos_prod_le`: binomial expectation inequality for
  truncated sums.
- `Papers.arxiv_2101_10985.sum_choose_complexMixedDiscriminant_le`: mixed discriminant trace-sum
  bound for quantum effects `0 ≤ E ≤ 1`.
- `Papers.arxiv_2101_10985.sum_eigenvaluesInc_range_le_sum_orthonormal`,
  `Papers.arxiv_2101_10985.kyFan_min_concave`: Ky Fan minimum principle and concavity of the sum
  of the `r` smallest eigenvalues.
- `Papers.arxiv_2101_10985.sum_povm_discriminant_min_le`: POVM mixed-discriminant minimum-sum
  inequality.

## Source correspondence
- `complexMixedDiscriminant` and multilinearity/symmetry properties:
  `main.tex`, Section 2, equation `\eqref{*}` (lines 299–301).
- `sum_sub_card_pos_prod_le`: `main.tex`, Section 2, Lemma 2.1
  (``, equation `\eqref{lambda}`, lines 305–310).
- `sum_choose_complexMixedDiscriminant_le`: `main.tex`, Section 2,
  Lemma 2.2 (``, lines 313–319).
- `complexMixedDiscriminant_nonneg_of_posSemidef`: `main.tex`,
  Section 2, equation `\eqref{**}` (line 321).
- `sum_povm_discriminant_min_le`: `main.tex`, Section 2, Lemma 2.3
  (``, equation `\eqref{***}`, lines 324–337).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix ComplexOrder InnerProductSpace

public section

/-! ### Complex Mixed Discriminant -/

/-- The complex mixed discriminant `D(E_1, ..., E_n)` of an `n`-tuple of `n × n` complex
matrices, defined as `(n!)⁻¹ ∑_{π ∈ S_n} det [e_{π(1)}^1, ..., e_{π(n)}^n]`. -/
@[expose] noncomputable def complexMixedDiscriminant {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ((n.factorial : ℂ)⁻¹) *
    ∑ π : Equiv.Perm (Fin n), (Matrix.of fun r c ↦ E (π c) r c).det

/-- Definitional expansion of `complexMixedDiscriminant`. -/
theorem complexMixedDiscriminant_def {n : ℕ} (E : Fin n → Matrix (Fin n) (Fin n) ℂ) :
    complexMixedDiscriminant E =
      ((n.factorial : ℂ)⁻¹) *
        ∑ π : Equiv.Perm (Fin n), (Matrix.of fun r c ↦ E (π c) r c).det := rfl

/-- On a constant `n`-tuple `(A, ..., A)`, the complex mixed discriminant equals `det A`. -/
theorem complexMixedDiscriminant_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    complexMixedDiscriminant (fun _ ↦ A) = A.det := by
  rw [complexMixedDiscriminant_def, show (Matrix.of fun r c ↦ A r c) = A by ext; rfl]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- On the constant identity tuple `(1, ..., 1)`, the complex mixed discriminant equals `1`. -/
theorem complexMixedDiscriminant_one {n : ℕ} :
    complexMixedDiscriminant (fun _ : Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  rw [complexMixedDiscriminant_const, Matrix.det_one]

/-- The complex mixed discriminant is symmetric under permuting its `n` matrix arguments. -/
theorem complexMixedDiscriminant_comp_perm {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) :
    complexMixedDiscriminant (E ∘ σ) = complexMixedDiscriminant E := by
  rw [complexMixedDiscriminant_def, complexMixedDiscriminant_def]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun π : Equiv.Perm (Fin n) ↦ (Matrix.of fun r c ↦ E (π c) r c).det)

private lemma matrix_of_update_eq_updateCol {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (m : Fin n) (X : Matrix (Fin n) (Fin n) ℂ)
    (π : Equiv.Perm (Fin n)) :
    (Matrix.of fun r c ↦ Function.update E m X (π c) r c) =
      (Matrix.of fun r c ↦ E (π c) r c).updateCol (π.symm m) (fun r ↦ X r (π.symm m)) := by
  ext r c
  simp only [Matrix.of_apply, Matrix.updateCol_apply]
  by_cases hc : c = π.symm m
  · subst hc; simp
  · have hne : π c ≠ m := fun h ↦ hc (π.eq_symm_apply.mpr h)
    simp [hc, hne]

/-- Additivity of the complex mixed discriminant in slot `m`. -/
theorem complexMixedDiscriminant_update_add {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (m : Fin n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    complexMixedDiscriminant (Function.update E m (A + B)) =
      complexMixedDiscriminant (Function.update E m A) +
        complexMixedDiscriminant (Function.update E m B) := by
  rw [complexMixedDiscriminant_def, complexMixedDiscriminant_def, complexMixedDiscriminant_def,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [matrix_of_update_eq_updateCol, matrix_of_update_eq_updateCol, matrix_of_update_eq_updateCol]
  exact Matrix.det_updateCol_add _ (π.symm m) (fun r ↦ A r (π.symm m)) (fun r ↦ B r (π.symm m))

/-- Scalar homogeneity of the complex mixed discriminant in slot `m`. -/
theorem complexMixedDiscriminant_update_smul {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (m : Fin n) (a : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    complexMixedDiscriminant (Function.update E m (a • A)) =
      a * complexMixedDiscriminant (Function.update E m A) := by
  rw [complexMixedDiscriminant_def, complexMixedDiscriminant_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr (M := ℂ) rfl fun π _ ↦ ?_
  have hcol : (fun r ↦ (a • A) r (π.symm m)) = a • (fun r ↦ A r (π.symm m)) :=
    funext fun r ↦ Matrix.smul_apply a A r (π.symm m)
  rw [matrix_of_update_eq_updateCol, matrix_of_update_eq_updateCol, hcol, Matrix.det_updateCol_smul]
  ring

/-- Vanishing of the complex mixed discriminant when slot `m` is `0`. -/
theorem complexMixedDiscriminant_update_zero {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (m : Fin n) :
    complexMixedDiscriminant (Function.update E m 0) = 0 := by
  have h := complexMixedDiscriminant_update_smul E m (0 : ℂ) (0 : Matrix (Fin n) (Fin n) ℂ)
  rw [show (0 : ℂ) • (0 : Matrix (Fin n) (Fin n) ℂ) = 0 from smul_zero _, zero_mul] at h
  exact h

/-- Finite-sum linearity of the complex mixed discriminant in slot `m`. -/
theorem complexMixedDiscriminant_update_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (m : Fin n) (A : ι → Matrix (Fin n) (Fin n) ℂ) :
    complexMixedDiscriminant (Function.update E m (∑ i ∈ s, A i)) =
      ∑ i ∈ s, complexMixedDiscriminant (Function.update E m (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexMixedDiscriminant_update_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, complexMixedDiscriminant_update_add, ih, Finset.sum_insert ha]

/-- Full multilinearity of the complex mixed discriminant across all `n` matrix slots. -/
theorem complexMixedDiscriminant_sum {n : ℕ} {ι : Fin n → Type*}
    (s : ∀ m, Finset (ι m)) (A : ∀ m, ι m → Matrix (Fin n) (Fin n) ℂ) :
    complexMixedDiscriminant (fun m ↦ ∑ i ∈ s m, A m i) =
      ∑ I ∈ Fintype.piFinset s, complexMixedDiscriminant (fun m ↦ A m (I m)) := by
  classical
  rw [complexMixedDiscriminant_def]; simp_rw [complexMixedDiscriminant_def]
  rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [← Finset.mul_sum]; congr 1
  have hentry : ∀ c : Fin n,
      (Matrix.of fun r c' ↦ (∑ i ∈ s (π c'), A (π c') i) r c') (σ c) c =
        ∑ i ∈ s (π c), A (π c) i (σ c) c := fun _ ↦ by simp only [Matrix.of_apply, Matrix.sum_apply]
  simp_rw [hentry]
  rw [Finset.prod_univ_sum (t := fun c ↦ s (π c)) (f := fun c i ↦ A (π c) i (σ c) c)]
  let e : (∀ c : Fin n, ι (π c)) ≃ (∀ m : Fin n, ι m) := Equiv.piCongrLeft ι π
  refine Finset.sum_bij (fun J _ ↦ e J)
    (fun J hJ ↦ Fintype.mem_piFinset.mpr fun m ↦ by
      obtain ⟨c, rfl⟩ := π.surjective m
      dsimp only [e]; rw [Equiv.piCongrLeft_apply_apply]
      exact Fintype.mem_piFinset.mp hJ c)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun I hI ↦ ⟨e.symm I, Fintype.mem_piFinset.mpr fun c ↦ by
      dsimp only [e]; rw [Equiv.piCongrLeft_symm_apply]
      exact Fintype.mem_piFinset.mp hI (π c), e.apply_symm_apply I⟩)
    (fun J _ ↦ Finset.prod_congr rfl fun c _ ↦ by
      have hc : e J (π c) = J c := Equiv.piCongrLeft_apply_apply ι π J c
      rw [Matrix.of_apply, hc])

/-- Evaluation of the complex mixed discriminant on diagonal matrices. -/
theorem complexMixedDiscriminant_diagonal {n : ℕ} (d : Fin n → Fin n → ℂ) :
    complexMixedDiscriminant (fun i ↦ Matrix.diagonal (d i)) =
      ((n.factorial : ℂ)⁻¹) * ∑ π : Equiv.Perm (Fin n), ∏ c : Fin n, d (π c) c := by
  rw [complexMixedDiscriminant_def]; congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hmat : (Matrix.of fun r c ↦ Matrix.diagonal (d (π c)) r c) =
      Matrix.diagonal (fun c ↦ d (π c) c) := by
    ext r c; simp only [Matrix.of_apply, Matrix.diagonal_apply]; split_ifs with h <;> simp [h]
  rw [hmat, Matrix.det_diagonal]

/-- Invariance of the complex mixed discriminant under simultaneous unitary conjugation. -/
theorem complexMixedDiscriminant_unitary_conj {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) :
    complexMixedDiscriminant (fun i ↦ U * E i * Uᴴ) = complexMixedDiscriminant E := by
  classical
  rw [complexMixedDiscriminant_def, complexMixedDiscriminant_def]; congr 1
  have hfactor : ∀ π : Equiv.Perm (Fin n),
      (Matrix.of fun r c ↦ (U * E (π c) * Uᴴ) r c).det =
        U.det * (Matrix.of fun a c ↦ ∑ b, E (π c) a b * Uᴴ b c).det := fun π ↦ by
    have hmat : (Matrix.of fun r c ↦ (U * E (π c) * Uᴴ) r c) =
        U * (Matrix.of fun a c ↦ ∑ b, E (π c) a b * Uᴴ b c) := by
      ext r c; simp only [Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    rw [hmat, Matrix.det_mul]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hinner :
      (∑ π : Equiv.Perm (Fin n), (Matrix.of fun a c ↦ ∑ b, E (π c) a b * Uᴴ b c).det) =
        (∑ π : Equiv.Perm (Fin n), (Matrix.of fun r c ↦ E (π c) r c).det) * Uᴴ.det := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hprod_expand : ∀ (π σ : Equiv.Perm (Fin n)),
        (∏ c : Fin n, (Matrix.of fun a c' ↦ ∑ b, E (π c') a b * Uᴴ b c') (σ c) c) =
          ∑ f : Fin n → Fin n, ∏ c : Fin n, E (π c) (σ c) (f c) * Uᴴ (f c) c := fun π σ ↦ by
      simp only [Matrix.of_apply]
      exact Finset.prod_univ_sum (t := fun _ ↦ Finset.univ)
        (f := fun c b ↦ E (π c) (σ c) b * Uᴴ b c)
    simp_rw [hprod_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin n → Fin n)))]
    rw [Finset.sum_comm, Finset.sum_comm]
    have hnoninj : ∀ f : Fin n → Fin n, ¬ Function.Injective f →
        (∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, E (π c) (σ c) (f c) * Uᴴ (f c) c) = 0 := by
      intro f hnf; unfold Function.Injective at hnf; push Not at hnf
      rcases hnf with ⟨c₁, c₂, hfeq, hne⟩
      let s : Equiv.Perm (Fin n) := Equiv.swap c₁ c₂
      have hfs : ∀ c : Fin n, f (s c) = f c := fun c ↦ by
        simp only [s, Equiv.swap_apply_def]; split_ifs with h1 h2
        · subst h1; exact hfeq.symm
        · subst h2; exact hfeq
        · rfl
      have hneg : ∀ π σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign (σ * s) : ℤ) : ℂ) *
              ∏ c : Fin n, E ((π * s) c) ((σ * s) c) (f c) * Uᴴ (f c) c =
            -(((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ c : Fin n, E (π c) (σ c) (f c) * Uᴴ (f c) c) := fun π σ ↦ by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Units.val_neg,
          Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one, mul_neg_one, neg_mul]
        simp_rw [Finset.prod_mul_distrib]
        refine congr_arg
          (fun z ↦ -(((Equiv.Perm.sign σ : ℤ) : ℂ) * (z * ∏ c, Uᴴ (f c) c))) ?_
        refine (Finset.prod_congr rfl fun c _ ↦ ?_).trans
          (Equiv.prod_comp s fun c ↦ E (π c) (σ c) (f c))
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfs]
      have hpair : (∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, E (π c) (σ c) (f c) * Uᴴ (f c) c) =
          -(∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, E (π c) (σ c) (f c) * Uᴴ (f c) c) := by
        calc _ = ∑ π, ∑ σ, ((Equiv.Perm.sign (σ * s) : ℤ) : ℂ) *
                ∏ c, E ((π * s) c) ((σ * s) c) (f c) * Uᴴ (f c) c := by
              refine (Equiv.sum_comp (Equiv.mulRight s) _).symm.trans ?_
              exact Finset.sum_congr rfl fun π _ ↦ (Equiv.sum_comp (Equiv.mulRight s) _).symm
          _ = _ := by simp_rw [hneg, Finset.sum_neg_distrib]
      exact CharZero.eq_neg_self_iff.mp hpair
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : Fin n → Fin n ↦ Function.Injective f),
      Finset.sum_eq_zero (fun f hf ↦ hnoninj f (Finset.mem_filter.mp hf).2), add_zero]
    have hbij :
        (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n ↦ Function.Injective f),
          ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, E (π c) (σ c) (f c) * Uᴴ (f c) c) =
        ∑ τ : Equiv.Perm (Fin n),
          ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, E (π c) (σ c) (τ c) * Uᴴ (τ c) c := by
      refine (Finset.sum_bij (fun (τ : Equiv.Perm (Fin n)) _ ↦ (τ : Fin n → Fin n))
        (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩)
        (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
        (fun f hf ↦ ⟨Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨(Finset.mem_filter.mp hf).2, rfl⟩),
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij]
    have htau : ∀ τ : Equiv.Perm (Fin n),
        (∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, E (π c) (σ c) (τ c) * Uᴴ (τ c) c) =
        (∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ b : Fin n, E (π b) (σ b) b) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ c : Fin n, Uᴴ (τ c) c) := fun τ ↦ by
      have hterm : ∀ π σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, E (π c) (σ c) (τ c) * Uᴴ (τ c) c =
            (((Equiv.Perm.sign (σ * τ⁻¹) : ℤ) : ℂ) *
              ∏ b : Fin n, E ((π * τ⁻¹) b) ((σ * τ⁻¹) b) b) *
              (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ c : Fin n, Uᴴ (τ c) c) := fun π σ ↦ by
        have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
            ((Equiv.Perm.sign (σ * τ⁻¹) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
          conv_lhs => rw [show σ = (σ * τ⁻¹) * τ by group]
          rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
        rw [Finset.prod_mul_distrib, hsign]
        have hprod : (∏ c : Fin n, E (π c) (σ c) (τ c)) =
            ∏ b : Fin n, E ((π * τ⁻¹) b) ((σ * τ⁻¹) b) b :=
          (Finset.prod_congr rfl fun c _ ↦ by simp).trans
            (Equiv.prod_comp τ fun b ↦ E ((π * τ⁻¹) b) ((σ * τ⁻¹) b) b)
        rw [hprod]; ring
      simp_rw [hterm, ← Finset.sum_mul]; congr 1
      have hsum_pi :
          (∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign (σ * τ⁻¹) : ℤ) : ℂ) *
              ∏ b : Fin n, E ((π * τ⁻¹) b) ((σ * τ⁻¹) b) b) =
          ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ b : Fin n, E ((π * τ⁻¹) b) (σ b) b :=
        Finset.sum_congr rfl fun π _ ↦
          Equiv.sum_comp (Equiv.mulRight τ⁻¹)
            (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ b : Fin n, E ((π * τ⁻¹) b) (σ b) b)
      rw [hsum_pi]
      exact Equiv.sum_comp (Equiv.mulRight τ⁻¹)
        (fun π ↦ ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ b : Fin n, E (π b) (σ b) b)
    rw [Finset.sum_congr rfl fun τ _ ↦ htau τ, ← Finset.mul_sum]
    simp only [Matrix.of_apply]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]; rw [← Finset.mul_sum]
  rw [hinner, ← mul_assoc, mul_right_comm, ← Matrix.det_mul, hU, Matrix.det_one, one_mul]

private lemma card_filter_ge_sub {n q : ℕ} (hqn : q ≤ n) :
    (Finset.univ.filter fun m : Fin n ↦ n - q ≤ (m : ℕ)).card = q := by
  let R := Finset.univ.filter fun m : Fin n ↦ n - q ≤ (m : ℕ)
  have hcomp : (Finset.univ \ R).card = n - q := by
    rw [← Finset.card_range (n - q)]
    refine Finset.card_bij (fun m _ ↦ (m : ℕ))
      (fun m hm ↦ by
        have h1 := (Finset.mem_sdiff.mp hm).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, R] at h1
        exact Finset.mem_range.mpr h1)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun s hs ↦ ⟨⟨s, lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.sub_le n q)⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_range.mp hs; simp [R]; omega⟩, rfl⟩)
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  rw [Finset.card_univ, Fintype.card_fin, hcomp] at hsum; dsimp only [R] at hsum; omega

private lemma perm_between_sets {n q : ℕ} (hqn : q ≤ n) (Q : Finset (Fin n)) (hQ : Q.card = q) :
    ∃ σ : Equiv.Perm (Fin n), ∀ m : Fin n, (n - q ≤ (m : ℕ)) ↔ σ m ∈ Q := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ n - q ≤ (m : ℕ)
  have hRcard : R.card = q := card_filter_ge_sub hqn
  have hQc : (Finset.univ \ Q).card = n - q := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
    rw [Finset.card_univ, Fintype.card_fin, hQ] at hsum; omega
  have hRc : (Finset.univ \ R).card = n - q := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
    rw [Finset.card_univ, Fintype.card_fin, hRcard] at hsum; omega
  let eQ : R ≃ Q := (R.equivFinOfCardEq hRcard).trans (Q.equivFinOfCardEq hQ).symm
  let eRcompl : {a : Fin n // a ∉ R} ≃ ↥(Finset.univ \ R) := Equiv.subtypeEquivRight fun _ ↦ by simp
  let eQcompl : {a : Fin n // a ∉ Q} ≃ ↥(Finset.univ \ Q) := Equiv.subtypeEquivRight fun _ ↦ by simp
  let eQc : {a : Fin n // a ∉ R} ≃ {a : Fin n // a ∉ Q} :=
    eRcompl.trans (((Finset.univ \ R).equivFinOfCardEq hRc).trans
      (((Finset.univ \ Q).equivFinOfCardEq hQc).symm.trans eQcompl.symm))
  refine ⟨(Equiv.sumCompl (· ∈ R)).symm.trans
    ((Equiv.sumCongr eQ eQc).trans (Equiv.sumCompl (· ∈ Q))), fun m ↦ ?_⟩
  simp only [Equiv.trans_apply]
  by_cases hm : m ∈ R
  · have hle : n - q ≤ (m : ℕ) := (Finset.mem_filter.mp hm).2
    have hsym : (Equiv.sumCompl (· ∈ R)).symm m = Sum.inl ⟨m, hm⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ⟨fun _ ↦ (eQ ⟨m, hm⟩).2, fun _ ↦ hle⟩
  · have hnotle : ¬ n - q ≤ (m : ℕ) := fun hle ↦
      hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hsym : (Equiv.sumCompl (· ∈ R)).symm m = Sum.inr ⟨m, hm⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact ⟨fun h ↦ absurd h hnotle, fun h ↦ absurd h (eQc ⟨m, hm⟩).2⟩

private lemma complexMixedDiscriminant_ite_notMem_eq {n q : ℕ} (hqn : q ≤ n)
    (F G : Matrix (Fin n) (Fin n) ℂ) {Q : Finset (Fin n)} (hQ : Q.card = q) :
    complexMixedDiscriminant (fun m ↦ if m ∉ Q then F else G) =
      complexMixedDiscriminant (fun m : Fin n ↦ if (m : ℕ) < n - q then F else G) := by
  obtain ⟨σ, hσ⟩ := perm_between_sets hqn Q hQ
  have hcomp : (fun m : Fin n ↦ if (m : ℕ) < n - q then F else G) =
      (fun m ↦ if m ∉ Q then F else G) ∘ σ := by
    ext m; simp only [Function.comp_apply]
    by_cases hm : σ m ∈ Q
    · simp [hm, not_lt.mpr ((hσ m).mpr hm)]
    · simp [hm, lt_of_not_ge fun hge ↦ hm ((hσ m).mp hge)]
  rw [hcomp, complexMixedDiscriminant_comp_perm]

private lemma sum_range_eq_of_ge_zero {n r : ℕ} (hrn : r ≤ n) (f : ℕ → ℝ)
    (hf : ∀ q, r ≤ q → f q = 0) :
    ∑ q ∈ Finset.range (n + 1), f q = ∑ q ∈ Finset.range r, f q := by
  rw [← Finset.sum_sdiff (Finset.range_mono (by omega : r ≤ n + 1)),
    Finset.sum_eq_zero (fun q hq ↦ hf q (not_lt.mp fun hlt ↦
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_range.mpr hlt))), zero_add]

/-- Binomial expansion of `D(F + G, ..., F + G)`. -/
theorem complexMixedDiscriminant_repeat_add {n : ℕ} (F G : Matrix (Fin n) (Fin n) ℂ) :
    complexMixedDiscriminant (fun _ : Fin n ↦ F + G) =
      ∑ q ∈ Finset.range (n + 1), (Nat.choose n q : ℂ) *
        complexMixedDiscriminant (fun m : Fin n ↦ if (m : ℕ) < n - q then F else G) := by
  classical
  have hsum := complexMixedDiscriminant_sum (fun _ : Fin n ↦ (Finset.univ : Finset Bool))
    (fun _ b ↦ if b then F else G)
  rw [show (fun _ : Fin n ↦ ∑ b ∈ (Finset.univ : Finset Bool), if b then F else G) =
    (fun _ : Fin n ↦ F + G) by ext; simp] at hsum
  rw [hsum]
  let Qof : (Fin n → Bool) → Finset (Fin n) := fun I ↦ Finset.univ.filter fun m ↦ I m = false
  have huniv : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset Bool)) = Finset.univ := by
    ext I; simp [Fintype.mem_piFinset]
  rw [huniv]
  have hbij : (∑ I : Fin n → Bool, complexMixedDiscriminant (fun m ↦ if I m then F else G)) =
      ∑ Q ∈ (Finset.univ : Finset (Fin n)).powerset,
        complexMixedDiscriminant (fun m ↦ if m ∉ Q then F else G) :=
    Finset.sum_bij (fun I _ ↦ Qof I) (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun I₁ _ I₂ _ h ↦ by
        ext m; have hm : m ∈ Qof I₁ ↔ m ∈ Qof I₂ := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qof] at hm
        cases h1 : I₁ m <;> cases h2 : I₂ m <;> simp_all)
      (fun Q _ ↦ ⟨fun m ↦ decide (m ∉ Q), Finset.mem_univ _, by ext m; simp [Qof]⟩)
      (fun I _ ↦ by congr 1; ext m; by_cases hm : I m = true <;> simp [Qof, hm])
  rw [hbij, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [Finset.sum_congr rfl (fun Q hQ ↦
    complexMixedDiscriminant_ite_notMem_eq hqn F G (Finset.mem_powersetCard.mp hQ).2),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For a POVM `E` and threshold `i`, summing `D(E_{i_1}, ..., E_{i_n})` over tuples `I` having
exactly `q` indices `m` with `i < I m` equals `C(n, q) D(F_i, ..., F_i, 1 - F_i, ..., 1 - F_i)`,
where `F_i = ∑_{s ≤ i} E_s`. -/
theorem sum_povm_discriminant_card_gt_eq {n k q : ℕ}
    {E : Fin k → Matrix (Fin n) (Fin n) ℂ} (hE : Matrix.IsPOVM E) (i : Fin k) (hqn : q ≤ n) :
    (∑ I ∈ Finset.univ.filter (fun I : Fin n → Fin k ↦
        (Finset.univ.filter fun m ↦ i < I m).card = q),
      complexMixedDiscriminant (fun m ↦ E (I m))) =
      (Nat.choose n q : ℂ) *
        complexMixedDiscriminant (fun m : Fin n ↦
          if (m : ℕ) < n - q then ∑ s ∈ Finset.univ.filter (· ≤ i), E s
          else 1 - ∑ s ∈ Finset.univ.filter (· ≤ i), E s) := by
  classical
  let F : Matrix (Fin n) (Fin n) ℂ := ∑ s ∈ Finset.univ.filter (· ≤ i), E s
  have h1F : 1 - F = ∑ s ∈ Finset.univ.filter (i < ·), E s := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (· ≤ i) E
    have hnotle : Finset.univ.filter (fun s : Fin k ↦ ¬ s ≤ i) = Finset.univ.filter (i < ·) := by
      ext s; simp [not_le]
    rw [hnotle, hE.2] at hpart; exact (eq_sub_of_add_eq' hpart).symm
  have hfib : ∀ Q : Finset (Fin n),
      (∑ I ∈ Finset.univ.filter (fun I : Fin n → Fin k ↦
          (Finset.univ.filter fun m ↦ i < I m) = Q),
        complexMixedDiscriminant (fun m ↦ E (I m))) =
        complexMixedDiscriminant (fun m ↦ if m ∉ Q then F else 1 - F) := by
    intro Q
    let s : Fin n → Finset (Fin k) := fun m ↦
      if m ∈ Q then Finset.univ.filter (i < ·) else Finset.univ.filter (· ≤ i)
    have hmul := complexMixedDiscriminant_sum s (fun _ t ↦ E t)
    have hsF : (fun m ↦ ∑ t ∈ s m, E t) = (fun m ↦ if m ∉ Q then F else 1 - F) :=
      funext fun m ↦ by
        by_cases hm : m ∈ Q
        · simp only [s, hm, ↓reduceIte, not_true_eq_false]; exact h1F.symm
        · simp only [s, hm, ↓reduceIte]; rfl
    rw [hsF] at hmul
    rw [hmul]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, s]
    refine ⟨fun hQ m ↦ ?_, fun hI ↦ ?_⟩
    · by_cases hm : m ∈ Q
      · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have hm' : m ∈ Finset.univ.filter fun m ↦ i < I m := by rw [hQ]; exact hm
        exact (Finset.mem_filter.mp hm').2
      · simp only [hm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_of_not_gt fun hgt ↦ hm (hQ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : m ∈ Q
      · have hgt : i < I m := by have := hI m; simpa [hm] using this
        simp [hm, hgt]
      · have hle : I m ≤ i := by have := hI m; simpa [hm] using this
        simp [hm, not_lt.mpr hle]
  have hunion : (Finset.univ.powersetCard q).biUnion
      (fun Q ↦ Finset.univ.filter fun I : Fin n → Fin k ↦
        (Finset.univ.filter fun m ↦ i < I m) = Q) =
      Finset.univ.filter fun I : Fin n → Fin k ↦
        (Finset.univ.filter fun m ↦ i < I m).card = q := by
    ext I; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun ⟨_, hQ, hI⟩ ↦ hI ▸ hQ, fun hc ↦ ⟨_, hc, rfl⟩⟩
  rw [← hunion, Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
  simp_rw [hfib]
  rw [Finset.sum_congr rfl (fun Q hQ ↦
    complexMixedDiscriminant_ite_notMem_eq hqn F (1 - F) (Finset.mem_powersetCard.mp hQ).2),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Bapat's Nonnegativity Inequality -/

private def rankOne {n : ℕ} (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ w a * star (w b)

private lemma complexMixedDiscriminant_rankOne {n : ℕ} (w : Fin n → Fin n → ℂ) :
    complexMixedDiscriminant (fun m ↦ rankOne (w m)) =
      ((n.factorial : ℂ)⁻¹) *
        (star (Matrix.of fun r c ↦ w c r).det * (Matrix.of fun r c ↦ w c r).det) := by
  rw [complexMixedDiscriminant_def]; congr 1
  let W : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c ↦ w c r
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (Matrix.of fun r c ↦ rankOne (w (π c)) r c).det =
        (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ c : Fin n, Wᴴ (π c) c) * W.det := fun π ↦ by
    have hmat : (Matrix.of fun r c ↦ rankOne (w (π c)) r c) =
        (W.submatrix id π) * Matrix.diagonal (fun c ↦ star (w (π c) c)) := by
      ext r c; simp [rankOne, W, Matrix.mul_diagonal]
    have hsub : (W.submatrix id π).det = ((Equiv.Perm.sign π : ℤ) : ℂ) * W.det := by
      rw [← Matrix.det_transpose]
      exact (Matrix.det_permute π Wᵀ).trans (by rw [Matrix.det_transpose])
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, hsub]
    have hprod : (∏ c : Fin n, star (w (π c) c)) = ∏ c : Fin n, Wᴴ (π c) c :=
      Finset.prod_congr rfl fun c _ ↦ by simp [W, Matrix.conjTranspose_apply]
    rw [hprod]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Matrix.det_conjTranspose, Matrix.det_apply,
    Units.smul_def, zsmul_eq_mul]; rfl

/-- Bapat's inequality (`\eqref{**}`): the complex mixed discriminant of positive semidefinite
Hermitian matrices is real and nonnegative. -/
theorem complexMixedDiscriminant_nonneg_of_posSemidef {n : ℕ}
    {E : Fin n → Matrix (Fin n) (Fin n) ℂ} (hE : ∀ i, (E i).PosSemidef) :
    (complexMixedDiscriminant E).im = 0 ∧ 0 ≤ (complexMixedDiscriminant E).re := by
  classical
  let lam : Fin n → Fin n → ℝ := fun m r ↦ (hE m).isHermitian.eigenvalues r
  let v : Fin n → Fin n → Fin n → ℂ := fun m r a ↦
    ((hE m).isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) a r
  have hEeq : E = fun m ↦ ∑ r : Fin n, ((lam m r : ℝ) : ℂ) • rankOne (v m r) := by
    ext m a b; rw [(hE m).isHermitian.apply_eq_sum_eigenvalues a b]
    simp [lam, v, rankOne, Matrix.sum_apply, mul_assoc]
  rw [hEeq, complexMixedDiscriminant_sum]
  have hterm : ∀ R : Fin n → Fin n,
      (complexMixedDiscriminant
        (fun m ↦ ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m)))).im = 0 ∧
      0 ≤ (complexMixedDiscriminant
        (fun m ↦ ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m)))).re := by
    intro R
    have hscale :
        complexMixedDiscriminant (fun m ↦ ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m))) =
          (((∏ m : Fin n, lam m (R m)) : ℝ) : ℂ) *
            complexMixedDiscriminant (fun m ↦ rankOne (v m (R m))) := by
      have hind : ∀ s : Finset (Fin n),
          complexMixedDiscriminant (fun m : Fin n ↦
            if m ∈ s then ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m))
            else rankOne (v m (R m))) =
          (∏ m ∈ s, ((lam m (R m) : ℝ) : ℂ)) *
            complexMixedDiscriminant (fun m ↦ rankOne (v m (R m))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert m₀ s hm₀ ih =>
          have hupd : (fun m : Fin n ↦
              if m ∈ insert m₀ s then ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m))
              else rankOne (v m (R m))) =
              Function.update (fun m : Fin n ↦
                if m ∈ s then ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m))
                else rankOne (v m (R m))) m₀
                (((lam m₀ (R m₀) : ℝ) : ℂ) • rankOne (v m₀ (R m₀))) := by
            ext m; by_cases hm : m = m₀ <;> simp [hm]
          have hupd0 : (fun m : Fin n ↦
              if m ∈ s then ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m))
              else rankOne (v m (R m))) =
              Function.update (fun m : Fin n ↦
                if m ∈ s then ((lam m (R m) : ℝ) : ℂ) • rankOne (v m (R m))
                else rankOne (v m (R m))) m₀ (rankOne (v m₀ (R m₀))) := by
            ext m; by_cases hm : m = m₀ <;> simp [hm, hm₀]
          rw [hupd, complexMixedDiscriminant_update_smul, ← hupd0, ih,
            Finset.prod_insert hm₀, mul_assoc]
      have hfull := hind Finset.univ; simp only [Finset.mem_univ, ↓reduceIte] at hfull
      simpa using hfull
    rw [hscale, complexMixedDiscriminant_rankOne]
    set z : ℂ := (Matrix.of fun r c ↦ v c (R c) r).det
    set c : ℝ := (∏ m : Fin n, lam m (R m)) * (n.factorial : ℝ)⁻¹
    have hc : 0 ≤ c := mul_nonneg
      (Finset.prod_nonneg fun m _ ↦ (hE m).eigenvalues_nonneg (R m))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hval : (((∏ m : Fin n, lam m (R m)) : ℝ) : ℂ) *
        (((n.factorial : ℂ)⁻¹) * (star z * z)) = (c : ℂ) * ((Complex.normSq z : ℝ) : ℂ) := by
      have hzz : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj z
      rw [hzz]; simp only [c, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]; ring
    rw [hval]
    exact ⟨by simp [Complex.mul_im],
      by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
         exact mul_nonneg hc (Complex.normSq_nonneg z)⟩
  exact ⟨by rw [Complex.im_sum]; exact Finset.sum_eq_zero fun R _ ↦ (hterm R).1,
    by rw [Complex.re_sum]; exact Finset.sum_nonneg fun R _ ↦ (hterm R).2⟩

/-! ### Lemma 2.1: Truncated Binomial Sum Inequality -/

/-- Lemma 2.1 (``, `\eqref{lambda}`): for `λ_1, ..., λ_n ∈ [0, 1]` and `1 ≤ r ≤ n`,
`∑_{Q ⊆ [n]} (r - |Q|)_+ ∏_{m ∉ Q} λ_m ∏_{m ∈ Q} (1 - λ_m) ≤ λ_1 + ... + λ_r`. -/
theorem sum_sub_card_pos_prod_le {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ m, 0 ≤ lam m ∧ lam m ≤ 1) {r : ℕ} (_hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∑ Q : Finset (Fin n),
      (max ((r : ℝ) - (Q.card : ℝ)) 0) * (∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m)) ≤
      ∑ m : Fin r, lam (Fin.castLE hrn m) := by
  classical
  let Sr : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < r
  have hSrcard : Sr.card = r := by
    rw [← Finset.card_range r]
    refine Finset.card_bij (fun m _ ↦ (m : ℕ))
      (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun s hs ↦ ⟨⟨s, lt_of_lt_of_le (Finset.mem_range.mp hs) hrn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hs⟩, rfl⟩)
  have hpoint : ∀ Q : Finset (Fin n),
      max ((r : ℝ) - (Q.card : ℝ)) 0 ≤ ∑ m ∈ Sr, if m ∉ Q then (1 : ℝ) else 0 := fun Q ↦ by
    have hsplit := Finset.card_sdiff_add_card_inter Sr Q
    have hle : r ≤ (Sr \ Q).card + Q.card := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Sr) (s₂ := Q)); omega
    have hcard_eq : ((Sr \ Q).card : ℝ) = ∑ m ∈ Sr, if m ∉ Q then (1 : ℝ) else 0 := by
      have hsdiff : Sr \ Q = Sr.filter (· ∉ Q) := by ext m; simp
      exact_mod_cast (by rw [hsdiff, Finset.card_filter] :
        (Sr \ Q).card = ∑ m ∈ Sr, if m ∉ Q then 1 else 0)
    rw [← hcard_eq]; refine max_le ?_ (Nat.cast_nonneg _)
    have hleR : (r : ℝ) ≤ ((Sr \ Q).card : ℝ) + (Q.card : ℝ) := by exact_mod_cast hle
    linarith
  have hprod_nonneg : ∀ Q : Finset (Fin n),
      0 ≤ (∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m)) := fun Q ↦
    mul_nonneg (Finset.prod_nonneg fun m _ ↦ (hlam m).1)
      (Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (hlam m).2)
  have hSr_sum : ∑ m ∈ Sr, lam m = ∑ m : Fin r, lam (Fin.castLE hrn m) :=
    (Finset.sum_bij (fun m _ ↦ Fin.castLE hrn m)
      (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hrn h)
      (fun m hm ↦ ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [← hSr_sum]
  calc ∑ Q : Finset (Fin n),
        (max ((r : ℝ) - (Q.card : ℝ)) 0) * (∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m))
      ≤ ∑ Q : Finset (Fin n),
          (∑ m ∈ Sr, if m ∉ Q then (1 : ℝ) else 0) *
            ((∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m))) :=
        Finset.sum_le_sum fun Q _ ↦ by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hpoint Q) (hprod_nonneg Q)
    _ = ∑ m₀ ∈ Sr, ∑ Q : Finset (Fin n),
          (if m₀ ∉ Q then (1 : ℝ) else 0) *
            ((∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m))) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ m₀ ∈ Sr, lam m₀ := by
        refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
        let U' : Finset (Fin n) := Finset.univ.erase m₀
        have hsum_pow : (∑ Q : Finset (Fin n),
            (if m₀ ∉ Q then (1 : ℝ) else 0) *
              ((∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m)))) =
            ∑ Q ∈ U'.powerset, (∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m)) := by
          simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext Q; simp [U', Finset.subset_iff]
        rw [hsum_pow]
        have hfactor : ∀ Q ∈ U'.powerset,
            (∏ m ∈ Finset.univ \ Q, lam m) * (∏ m ∈ Q, (1 - lam m)) =
              lam m₀ * ((∏ m ∈ Q, (1 - lam m)) * (∏ m ∈ U' \ Q, lam m)) := fun Q hQ ↦ by
          have hnm : m₀ ∉ Q := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hQ hm)).1 rfl
          have hsdiff : Finset.univ \ Q = insert m₀ (U' \ Q) := by
            ext m; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, U']
            by_cases hm : m = m₀
            · subst hm; simp [hnm]
            · simp [hm]
          rw [hsdiff, Finset.prod_insert (by simp [U'])]; ring
        rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ← Finset.prod_add,
          Finset.prod_congr rfl (fun m _ ↦ sub_add_cancel 1 (lam m)),
          Finset.prod_const_one, mul_one]

/-! ### Eigenbasis and Lemma 2.2 -/

private noncomputable def eigenBasisInc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card (Fin n))) ℂ (EuclideanSpace ℂ (Fin n)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).reindex Fin.revPerm

private lemma toEuclideanLin_eigenBasisInc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (m : Fin (Fintype.card (Fin n))) :
    A.toEuclideanLin (eigenBasisInc hA m) =
      ((hA.eigenvaluesInc m : ℝ) : ℂ) • eigenBasisInc hA m := by
  simp only [eigenBasisInc, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
      finrank_euclideanSpace m.rev,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀]; rfl

private noncomputable def eigenUnitaryInc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a m ↦ eigenBasisInc hA (Fin.cast (Fintype.card_fin n).symm m) a

private lemma eigenUnitaryInc_mul_conjTranspose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : eigenUnitaryInc hA * (eigenUnitaryInc hA)ᴴ = 1 := by
  ext a c
  let b := eigenBasisInc hA
  let y : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single c 1
  have hy := congr_arg (fun v : EuclideanSpace ℂ (Fin n) ↦ v.ofLp a) (b.sum_repr y)
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, y,
    EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply] at hy
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hy
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, eigenUnitaryInc, Matrix.of_apply,
    Matrix.one_apply]
  have hcast : (∑ m : Fin n, (b (Fin.cast (Fintype.card_fin n).symm m)).ofLp a *
      star ((b (Fin.cast (Fintype.card_fin n).symm m)).ofLp c)) =
      ∑ k : Fin (Fintype.card (Fin n)), (b k).ofLp a * star ((b k).ofLp c) :=
    Equiv.sum_comp (finCongr (Fintype.card_fin n).symm)
      (fun k ↦ (b k).ofLp a * star ((b k).ofLp c))
  rw [hcast]
  calc (∑ k : Fin (Fintype.card (Fin n)), (b k).ofLp a * star ((b k).ofLp c))
      = ∑ k : Fin (Fintype.card (Fin n)), star ((b k).ofLp c) * (b k).ofLp a :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = if a = c then 1 else 0 := hy

private lemma eq_eigenUnitaryInc_mul_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A = eigenUnitaryInc hA *
      Matrix.diagonal (fun m : Fin n ↦
        ((hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) : ℝ) : ℂ)) *
      (eigenUnitaryInc hA)ᴴ := by
  let U := eigenUnitaryInc hA
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun m : Fin n ↦
    ((hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) : ℝ) : ℂ)
  have hAU : A * U = U * D := by
    ext a m
    let k := Fin.cast (Fintype.card_fin n).symm m
    have hv := congr_arg (fun v : EuclideanSpace ℂ (Fin n) ↦ v.ofLp a)
      (toEuclideanLin_eigenBasisInc hA k)
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply,
      smul_eq_mul] at hv
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, U, D, eigenUnitaryInc, Matrix.of_apply]
    exact hv.trans (mul_comm _ _)
  calc A = A * (U * Uᴴ) := by rw [eigenUnitaryInc_mul_conjTranspose hA, mul_one]
    _ = (A * U) * Uᴴ := by rw [Matrix.mul_assoc]
    _ = U * D * Uᴴ := by rw [hAU]

private lemma card_perm_preimage_ge_eq {n q : ℕ} (hqn : q ≤ n) (Q : Finset (Fin n))
    (hQ : Q.card = q) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      Finset.univ.filter (fun c : Fin n ↦ n - q ≤ (π c : ℕ)) = Q).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          Finset.univ.filter (fun c : Fin n ↦ n - q ≤ (π c : ℕ)) =
            Finset.univ.filter (fun m : Fin n ↦ n - q ≤ (m : ℕ))).card := by
  classical
  obtain ⟨σ, hσ⟩ := perm_between_sets hqn Q hQ
  have hmem_filt : ∀ (p : Fin n → Prop) [DecidablePred p] (c : Fin n),
      c ∈ Finset.univ.filter p ↔ p c := fun _ _ _ ↦ by simp
  refine Finset.card_bij (fun π _ ↦ π * σ)
    (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun π' hπ' ↦ ⟨π' * σ⁻¹, ?_, inv_mul_cancel_right π' σ⟩)
  · rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, Finset.ext fun m ↦ ?_⟩
    rw [hmem_filt, hmem_filt, Equiv.Perm.coe_mul, Function.comp_apply]
    have hc := Finset.ext_iff.mp hπ.2 (σ m)
    rw [hmem_filt] at hc
    exact hc.trans (hσ m).symm
  · rw [Finset.mem_filter] at hπ' ⊢
    refine ⟨Finset.mem_univ _, Finset.ext fun c ↦ ?_⟩
    rw [hmem_filt, Equiv.Perm.coe_mul, Function.comp_apply]
    have hc := Finset.ext_iff.mp hπ'.2 (σ⁻¹ c)
    rw [hmem_filt, hmem_filt] at hc
    refine hc.trans ((hσ (σ⁻¹ c)).trans ?_)
    have hinv : σ (σ⁻¹ c) = c := by
      change (σ * σ⁻¹) c = c; rw [mul_inv_cancel]; rfl
    rw [hinv]

/-- Lemma 2.2 (``): for an effect `0 ≤ E ≤ 1` with ascending eigenvalues
`λ_1 ≤ ... ≤ λ_n` and `1 ≤ r ≤ n`,
`∑_{q=0}^{r-1} (r - q) C(n, q) D(E, ..., E, 1 - E, ..., 1 - E) ≤ λ_1 + ... + λ_r`. -/
theorem sum_choose_complexMixedDiscriminant_le {n : ℕ} {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : E.IsEffect) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∑ q ∈ Finset.range r,
      ((r : ℝ) - (q : ℝ)) * (Nat.choose n q : ℝ) *
        (complexMixedDiscriminant
          (fun m : Fin n ↦ if (m : ℕ) < n - q then E else 1 - E)).re ≤
      ∑ m : Fin r, hE.isHermitian.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
  classical
  let hH := hE.isHermitian
  let lam : Fin n → ℝ := fun m ↦ hH.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m)
  have hlam : ∀ m : Fin n, 0 ≤ lam m ∧ lam m ≤ 1 := fun m ↦ by
    let k := Fin.cast (Fintype.card_fin n).symm m
    refine ⟨hE.posSemidef.eigenvaluesInc_nonneg k, ?_⟩
    have h1E : (1 - E).IsHermitian := hE.one_sub.isHermitian
    have h1E' : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ((1 : ℝ) : ℂ) • E).IsHermitian :=
      hH.real_smul_one_sub_real_smul 1 1
    have heig1E := hH.eigenvaluesInc_smul_one_sub_of_nonneg 1 zero_le_one h1E' k.rev
    have hnn := hE.one_sub.posSemidef.eigenvaluesInc_nonneg k.rev
    have h1Eeq : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ((1 : ℝ) : ℂ) • E = 1 - E := by
      simp
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr h1Eeq h1E' h1E
    rw [hcongr, Fin.rev_rev, one_mul] at heig1E
    dsimp only [lam, k]; linarith
  let U := eigenUnitaryInc hH
  have hUU : U * Uᴴ = 1 := eigenUnitaryInc_mul_conjTranspose hH
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun m : Fin n ↦ ((lam m : ℝ) : ℂ)
  have hEU : E = U * D * Uᴴ := eq_eigenUnitaryInc_mul_diagonal hH
  have h1EU : 1 - E = U * (1 - D) * Uᴴ := by rw [hEU, mul_sub, sub_mul, mul_one, hUU]
  have hdiag_step : ∀ q ∈ Finset.range r,
      (Nat.choose n q : ℝ) *
        (complexMixedDiscriminant (fun m : Fin n ↦ if (m : ℕ) < n - q then E else 1 - E)).re =
      ∑ Q ∈ Finset.univ.powersetCard q,
        (∏ c ∈ Finset.univ \ Q, lam c) * (∏ c ∈ Q, (1 - lam c)) := by
    intro q hq; have hqr : q < r := Finset.mem_range.mp hq; have hqn : q ≤ n := by omega
    have hconj : (fun m : Fin n ↦ if (m : ℕ) < n - q then E else 1 - E) =
        fun m : Fin n ↦ U * (if (m : ℕ) < n - q then D else 1 - D) * Uᴴ :=
      funext fun m ↦ by
        by_cases hm : (m : ℕ) < n - q
        · simp [hm, hEU]
        · simp only [hm, ↓reduceIte]; exact h1EU
    rw [hconj, complexMixedDiscriminant_unitary_conj _ hUU]
    let d : Fin n → Fin n → ℂ := fun m c ↦
      if (m : ℕ) < n - q then ((lam c : ℝ) : ℂ) else 1 - ((lam c : ℝ) : ℂ)
    have hdiagD : (fun m : Fin n ↦ if (m : ℕ) < n - q then D else 1 - D) =
        fun m ↦ Matrix.diagonal (d m) := by
      ext m a c; by_cases hm : (m : ℕ) < n - q
      · simp [hm, d, D, Matrix.diagonal_apply]
      · simp only [hm, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, d, D]
        split_ifs with hac <;> simp [hac]
    rw [hdiagD, complexMixedDiscriminant_diagonal]
    have hprod_re : ∀ π : Equiv.Perm (Fin n),
        (∏ c : Fin n, d (π c) c) =
          (((∏ c ∈ Finset.univ \
              (Finset.univ.filter fun c : Fin n ↦ n - q ≤ (π c : ℕ)), lam c) *
            (∏ c ∈ Finset.univ.filter
              (fun c : Fin n ↦ n - q ≤ (π c : ℕ)), (1 - lam c)) : ℝ) : ℂ) := by
      intro π; let Qπ := Finset.univ.filter fun c : Fin n ↦ n - q ≤ (π c : ℕ)
      rw [← Finset.prod_sdiff (Finset.subset_univ Qπ)]; push_cast; congr 1
      · refine Finset.prod_congr rfl fun c hc ↦ ?_
        have hlt : (π c : ℕ) < n - q := lt_of_not_ge fun hge ↦
          (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        simp [d, hlt]
      · exact Finset.prod_congr rfl fun c hc ↦ by simp [d, not_lt.mpr (Finset.mem_filter.mp hc).2]
    simp_rw [hprod_re, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have hcard_eq : ∀ π : Equiv.Perm (Fin n),
        (Finset.univ.filter fun c : Fin n ↦ n - q ≤ (π c : ℕ)).card = q := fun π ↦ by
      have hbij : (Finset.univ.filter fun c : Fin n ↦ n - q ≤ (π c : ℕ)).card =
          (Finset.univ.filter fun m : Fin n ↦ n - q ≤ (m : ℕ)).card :=
        Finset.card_bij (fun c _ ↦ π c)
          (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h ↦ π.injective h)
          (fun m hm ↦ ⟨π.symm m,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hm).2⟩,
            π.apply_symm_apply m⟩)
      rw [hbij]; exact card_filter_ge_sub hqn
    have hunion : (Finset.univ.powersetCard q).biUnion
        (fun Q ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          Finset.univ.filter (fun c : Fin n ↦ n - q ≤ (π c : ℕ)) = Q) = Finset.univ := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ, iff_true]
      exact ⟨_, hcard_eq π, rfl⟩
    let C := (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      Finset.univ.filter (fun c : Fin n ↦ n - q ≤ (π c : ℕ)) =
        Finset.univ.filter (fun m : Fin n ↦ n - q ≤ (m : ℕ))).card
    have hfib : (∑ π : Equiv.Perm (Fin n),
        (∏ c ∈ Finset.univ \ (Finset.univ.filter fun c : Fin n ↦ n - q ≤ (π c : ℕ)), lam c) *
        (∏ c ∈ Finset.univ.filter (fun c : Fin n ↦ n - q ≤ (π c : ℕ)), (1 - lam c))) =
        (C : ℝ) * ∑ Q ∈ Finset.univ.powersetCard q,
          (∏ c ∈ Finset.univ \ Q, lam c) * (∏ c ∈ Q, (1 - lam c)) := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQmem ↦ ?_
      rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
        Finset.sum_const, card_perm_preimage_ge_eq hqn Q (Finset.mem_powersetCard.mp hQmem).2,
        nsmul_eq_mul]
    have hcount : (Nat.choose n q : ℝ) * (C : ℝ) = (n.factorial : ℝ) := by
      have h1 : (∑ _ : Equiv.Perm (Fin n), (1 : ℝ)) =
          ∑ Q ∈ Finset.univ.powersetCard q,
            ∑ _ ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
              Finset.univ.filter (fun c : Fin n ↦ n - q ≤ (π c : ℕ)) = Q), (1 : ℝ) := by
        conv_lhs => rw [← hunion]
        exact Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      have h2 : (∑ Q ∈ Finset.univ.powersetCard q,
          ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            Finset.univ.filter (fun c : Fin n ↦ n - q ≤ (π c : ℕ)) = Q).card : ℝ)) =
          (Nat.choose n q : ℝ) * (C : ℝ) := by
        rw [Finset.sum_congr rfl (fun Q hQmem ↦
          congr_arg Nat.cast (card_perm_preimage_ge_eq hqn Q (Finset.mem_powersetCard.mp hQmem).2)),
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      linarith
    rw [hfib, ← mul_assoc, ← mul_assoc]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hch : (Nat.choose n q : ℝ) * (n.factorial : ℝ)⁻¹ * (C : ℝ) = 1 := by
      calc (Nat.choose n q : ℝ) * (n.factorial : ℝ)⁻¹ * (C : ℝ)
          = ((Nat.choose n q : ℝ) * (C : ℝ)) * (n.factorial : ℝ)⁻¹ := by ring
        _ = 1 := by rw [hcount, mul_inv_cancel₀ hfac]
    rw [hch, one_mul]
  calc ∑ q ∈ Finset.range r,
        ((r : ℝ) - (q : ℝ)) * (Nat.choose n q : ℝ) *
          (complexMixedDiscriminant (fun m : Fin n ↦ if (m : ℕ) < n - q then E else 1 - E)).re
      = ∑ q ∈ Finset.range r, ∑ Q ∈ Finset.univ.powersetCard q,
          (max ((r : ℝ) - (Q.card : ℝ)) 0) *
            (∏ c ∈ Finset.univ \ Q, lam c) * (∏ c ∈ Q, (1 - lam c)) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqr : q < r := Finset.mem_range.mp hq
        rw [mul_assoc, hdiag_step q hq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q hQ ↦ ?_
        rw [(Finset.mem_powersetCard.mp hQ).2,
          max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hqr))), mul_assoc]
    _ = ∑ Q : Finset (Fin n),
          (max ((r : ℝ) - (Q.card : ℝ)) 0) *
            (∏ c ∈ Finset.univ \ Q, lam c) * (∏ c ∈ Q, (1 - lam c)) := by
        have hpow : (∑ Q : Finset (Fin n),
            (max ((r : ℝ) - (Q.card : ℝ)) 0) *
              (∏ c ∈ Finset.univ \ Q, lam c) * (∏ c ∈ Q, (1 - lam c))) =
            ∑ q ∈ Finset.range (n + 1), ∑ Q ∈ Finset.univ.powersetCard q,
              (max ((r : ℝ) - (Q.card : ℝ)) 0) *
                (∏ c ∈ Finset.univ \ Q, lam c) * (∏ c ∈ Q, (1 - lam c)) := by
          rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
        rw [hpow, sum_range_eq_of_ge_zero hrn _ (fun q hqr ↦ Finset.sum_eq_zero fun Q hQ ↦ by
          rw [(Finset.mem_powersetCard.mp hQ).2,
            max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hqr))]; simp)]
    _ ≤ ∑ m : Fin r, lam (Fin.castLE hrn m) := sum_sub_card_pos_prod_le lam hlam hr1 hrn
    _ = ∑ m : Fin r, hE.isHermitian.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := rfl

/-! ### Ky Fan Minimum Principle and Lemma 2.3 -/

/-- Ky Fan minimum principle: the sum of the `r` smallest eigenvalues of a Hermitian matrix `A`
is at most `∑ s : Fin r, Re ⟨w s, A (w s)⟩` for any orthonormal `r`-frame `w`. -/
theorem sum_eigenvaluesInc_range_le_sum_orthonormal {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hrn : r ≤ n)
    {w : Fin r → EuclideanSpace ℂ (Fin n)} (hw : Orthonormal ℂ w) :
    ∑ m : Fin r, hA.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) ≤
      ∑ s : Fin r, Complex.re (inner ℂ (w s) (A.toEuclideanLin (w s))) := by
  let W : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun a s ↦ w s a
  have hW : Wᴴ * W = 1 := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    by_cases h : s = t
    · subst h
      have h1 : ⟪w s, w s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw.1 s]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1; simpa [mul_comm] using h1
    · have hi : ⟪w s, w t⟫_ℂ = 0 := hw.2 h
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hi; simpa [h, mul_comm] using hi
  let B : Matrix (Fin r) (Fin r) ℂ := Wᴴ * A * W
  have hB : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul W hA
  have hint := Matrix.Interlaces.conjTranspose_mul_mul hA hW
  have hsum_eig : (∑ s : Fin r, hB.eigenvaluesInc (Fin.cast (Fintype.card_fin r).symm s)) =
      (B.trace).re := by
    have htr : B.trace = ∑ i, (hB.eigenvalues i : ℂ) := by
      simpa using hB.trace_pow_eq_sum_eigenvalues_pow 1
    rw [htr, Complex.re_sum]; simp only [Complex.ofReal_re]
    let e : Fin r ≃ Fin r :=
      (finCongr (Fintype.card_fin r).symm).trans
        (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))))
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (Equiv.sum_comp e hB.eigenvalues)
    simp only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      e, Equiv.trans_apply, Equiv.symm_apply_apply, Fin.revPerm_apply, finCongr_apply]
  have htr_eq : (B.trace).re =
      ∑ s : Fin r, Complex.re (inner ℂ (w s) (A.toEuclideanLin (w s))) := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ congr_arg Complex.re ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [B, W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_assoc, mul_comm (star _)]; rfl
  calc ∑ m : Fin r, hA.eigenvaluesInc (Fin.castLE (by simp [hrn]) m)
      ≤ ∑ s : Fin r, hB.eigenvaluesInc (Fin.cast (Fintype.card_fin r).symm s) :=
        Finset.sum_le_sum fun s _ ↦ hint.le_eigenvaluesInc (Fin.cast (Fintype.card_fin r).symm s)
    _ = (B.trace).re := hsum_eig
    _ = ∑ s : Fin r, Complex.re (inner ℂ (w s) (A.toEuclideanLin (w s))) := htr_eq

/-- Concavity of the sum of the `r` smallest eigenvalues on nonnegative combinations of Hermitian
matrices. -/
theorem kyFan_min_concave {n k r : ℕ} (v : Fin k → ℝ) (hv : ∀ i, 0 ≤ v i)
    {F : Fin k → Matrix (Fin n) (Fin n) ℂ} (hF : ∀ i, (F i).IsHermitian) (hrn : r ≤ n)
    (hE : (∑ i : Fin k, (v i : ℂ) • F i).IsHermitian) :
    ∑ i : Fin k, v i * (∑ m : Fin r, (hF i).eigenvaluesInc (Fin.castLE (by simp [hrn]) m)) ≤
      ∑ m : Fin r, hE.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
  let w : Fin r → EuclideanSpace ℂ (Fin n) := fun s ↦
    eigenBasisInc hE (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn s))
  have hw : Orthonormal ℂ w :=
    (eigenBasisInc hE).orthonormal.comp
      (fun s ↦ Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn s))
      (fun _ _ h ↦ Fin.castLE_injective hrn (Fin.cast_injective _ h))
  have heq_E :
      (∑ s : Fin r,
        Complex.re (inner ℂ (w s) ((∑ i : Fin k, (v i : ℂ) • F i).toEuclideanLin (w s)))) =
      ∑ m : Fin r, hE.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [w, toEuclideanLin_eigenBasisInc, inner_smul_right]
    have hn : ⟪eigenBasisInc hE (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn s)),
        eigenBasisInc hE (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn s))⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (eigenBasisInc hE).orthonormal.1 _]; norm_num
    rw [hn, mul_one, Complex.ofReal_re]; rfl
  rw [← heq_E]
  have hlin : ∀ s : Fin r,
      Complex.re (inner ℂ (w s) ((∑ i : Fin k, (v i : ℂ) • F i).toEuclideanLin (w s))) =
        ∑ i : Fin k, v i * Complex.re (inner ℂ (w s) ((F i).toEuclideanLin (w s))) := fun s ↦ by
    have hmap : (∑ i : Fin k, (v i : ℂ) • F i).toEuclideanLin (w s) =
        ∑ i : Fin k, (v i : ℂ) • (F i).toEuclideanLin (w s) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.smul_mulVec]
    rw [hmap, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]; simp [Complex.mul_re]
  simp_rw [hlin]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_eigenvaluesInc_range_le_sum_orthonormal (hF i) hrn hw) (hv i)

private lemma abel_sum_antitone {k : ℕ} (u : Fin k → ℝ) (i : Fin k) :
    u i = ∑ s ∈ Finset.univ.filter (i ≤ ·),
      (if h : s.1 + 1 < k then u s - u ⟨s.1 + 1, h⟩ else u s) := by
  let v : Fin k → ℝ := fun s ↦ if h : s.1 + 1 < k then u s - u ⟨s.1 + 1, h⟩ else u s
  have hind : ∀ d : ℕ, ∀ j : Fin k, k - 1 - j.1 = d →
      u j = ∑ s ∈ Finset.univ.filter (j ≤ ·), v s := by
    intro d; induction d with
    | zero =>
      intro j hj; have hlast : j.1 + 1 = k := by omega
      have hfilt : Finset.univ.filter (j ≤ ·) = {j} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def]
        exact ⟨fun hle ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
      rw [hfilt, Finset.sum_singleton]; simp [v, hlast]
    | succ d ih =>
      intro j hj; have hlt : j.1 + 1 < k := by omega
      let j' : Fin k := ⟨j.1 + 1, hlt⟩
      have hfilt : Finset.univ.filter (j ≤ ·) = insert j (Finset.univ.filter (j' ≤ ·)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, j']
        exact ⟨fun hle ↦ if heq : s.1 = j.1 then Or.inl (Fin.ext heq) else Or.inr (by omega),
          fun h ↦ h.elim (fun e ↦ by subst e; omega) (fun hle ↦ by omega)⟩
      rw [hfilt, Finset.sum_insert (by simp [Fin.le_def, j']),
        ← ih j' (by dsimp only [j']; omega)]
      simp [v, hlt, j']
  exact hind (k - 1 - i.1) i rfl

private lemma min_subset_sum_le_abel {n k r : ℕ} (u : Fin k → ℝ) (hu_nn : ∀ i, 0 ≤ u i)
    (_hu_anti : Antitone u) (hrn : r ≤ n) (I : Fin n → Fin k) :
    sInf {∑ m ∈ S, u (I m) | (S : Finset (Fin n)) (_ : S.card = r)} ≤
      ∑ s : Fin k,
        (if h : s.1 + 1 < k then u s - u ⟨s.1 + 1, h⟩ else u s) *
          max ((r : ℝ) - ((Finset.univ.filter fun m : Fin n ↦ s < I m).card : ℝ)) 0 := by
  classical
  let v : Fin k → ℝ := fun s ↦ if h : s.1 + 1 < k then u s - u ⟨s.1 + 1, h⟩ else u s
  let τ : Equiv.Perm (Fin n) := Tuple.sort I
  have hτ_mono : Monotone (I ∘ τ) := Tuple.monotone_sort I
  let Rr : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ n - r ≤ (j : ℕ)
  let S₀ : Finset (Fin n) := Rr.image τ
  have hS₀_card : S₀.card = r := by
    rw [Finset.card_image_of_injective _ τ.injective]; exact card_filter_ge_sub hrn
  have hbdd : BddBelow {∑ m ∈ S, u (I m) | (S : Finset (Fin n)) (_ : S.card = r)} :=
    ⟨0, by rintro _ ⟨S, _, rfl⟩; exact Finset.sum_nonneg fun m _ ↦ hu_nn (I m)⟩
  refine (csInf_le hbdd ⟨S₀, hS₀_card, rfl⟩).trans (le_of_eq ?_)
  have habel : ∑ m ∈ S₀, u (I m) =
      ∑ m ∈ S₀, ∑ s ∈ Finset.univ.filter (I m ≤ ·), v s :=
    Finset.sum_congr rfl fun m _ ↦ abel_sum_antitone u (I m)
  have hsum_u : ∑ m ∈ S₀, u (I m) =
      ∑ s : Fin k, v s * ((S₀.filter fun m ↦ I m ≤ s).card : ℝ) := by
    rw [habel]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_filter, show (∑ m ∈ S₀ with I m ≤ s, v s) =
      ((S₀.filter fun m ↦ I m ≤ s).card : ℝ) * v s by rw [Finset.sum_const, nsmul_eq_mul],
      mul_comm]
  rw [hsum_u]; refine Finset.sum_congr rfl fun s _ ↦ congr_arg (v s * ·) ?_
  let Qs : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ s < I m
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ s < I (τ j)
  have hQ_T : Qs.card = T.card :=
    Finset.card_bij (fun m _ ↦ τ.symm m)
      (fun m hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ _ _ h ↦ τ.symm.injective h)
      (fun j hj ↦ ⟨τ j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
        τ.symm_apply_apply j⟩)
  have hT_eq : T = Finset.univ.filter fun j : Fin n ↦ n - T.card ≤ (j : ℕ) := by
    let RT := Finset.univ.filter fun j : Fin n ↦ n - T.card ≤ (j : ℕ)
    have hT_le : T.card ≤ n := by simpa using Finset.card_le_univ T
    have hRTcard : RT.card = T.card := card_filter_ge_sub hT_le
    by_contra hne
    rcases Finset.sdiff_nonempty.mpr (fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hRTcard))) with ⟨a, ha⟩
    rcases Finset.sdiff_nonempty.mpr (fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hRTcard.symm)).symm) with ⟨b, hb⟩
    have haT := (Finset.mem_sdiff.mp ha).1; have haRT := (Finset.mem_sdiff.mp ha).2
    have hbRT := (Finset.mem_sdiff.mp hb).1; have hbT := (Finset.mem_sdiff.mp hb).2
    have ha_lt : (a : ℕ) < n - T.card := lt_of_not_ge fun hge ↦
      haRT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    have hb_ge : n - T.card ≤ (b : ℕ) := (Finset.mem_filter.mp hbRT).2
    have hb_le : I (τ b) ≤ s := le_of_not_gt fun hgt ↦
      hbT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    have hab : a ≤ b := Fin.le_def.mpr (by omega)
    have hle_ab : I (τ a) ≤ I (τ b) := hτ_mono hab
    exact not_lt_of_ge (hle_ab.trans hb_le) (Finset.mem_filter.mp haT).2
  have hfilt_eq : S₀.filter (fun m ↦ I m ≤ s) = (Rr \ T).image τ := by
    ext m
    simp only [S₀, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
      true_and, T]
    exact ⟨fun ⟨⟨j, hj, hjm⟩, hm⟩ ↦ ⟨j, ⟨hj, by rw [hjm]; exact not_lt.mpr hm⟩, hjm⟩,
      fun ⟨j, ⟨hj, hnot⟩, hjm⟩ ↦ ⟨⟨j, hj, hjm⟩, hjm ▸ le_of_not_gt hnot⟩⟩
  rw [hfilt_eq, Finset.card_image_of_injective _ τ.injective, hQ_T]
  by_cases hTr : T.card ≤ r
  · have hsub : T ⊆ Rr := fun j hj ↦ by
      rw [hT_eq] at hj
      have hge := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_filter_ge_sub hrn] at hdiff
    have hcard : (Rr \ T).card = r - T.card := by omega
    rw [hcard, Nat.cast_sub hTr, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hTr))]
  · have hlt : r < T.card := lt_of_not_ge hTr
    have hsub : Rr ⊆ T := fun j hj ↦ by
      rw [hT_eq]
      have hge := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_lt hlt)))]

private lemma sum_povm_discriminant_min_le_of_nonneg_antitone {n k r : ℕ}
    {E : Fin k → Matrix (Fin n) (Fin n) ℂ} (hE : Matrix.IsPOVM E) (u : Fin k → ℝ)
    (hu_nn : ∀ i, 0 ≤ u i) (hu_anti : Antitone u) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hSum : (∑ i, (u i : ℂ) • E i).IsHermitian) :
    ∑ I : Fin n → Fin k,
      (complexMixedDiscriminant (fun m ↦ E (I m))).re *
        sInf {∑ m ∈ S, u (I m) | (S : Finset (Fin n)) (_ : S.card = r)} ≤
      ∑ m : Fin r, hSum.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
  classical
  let v : Fin k → ℝ := fun s ↦ if h : s.1 + 1 < k then u s - u ⟨s.1 + 1, h⟩ else u s
  have hv_nn : ∀ s : Fin k, 0 ≤ v s := fun s ↦ by
    dsimp only [v]; split_ifs with h
    · exact sub_nonneg.mpr (hu_anti (Fin.le_def.mpr (Nat.le_succ _)))
    · exact hu_nn s
  let F : Fin k → Matrix (Fin n) (Fin n) ℂ := fun s ↦ ∑ t ∈ Finset.univ.filter (· ≤ s), E t
  have hF_eff : ∀ s : Fin k, (F s).IsEffect := fun s ↦ by
    rw [Matrix.isEffect_iff]
    refine ⟨Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero (fun t _ ↦ hE.1 t), ?_⟩
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (· ≤ s) E
    have hnotle : Finset.univ.filter (fun t : Fin k ↦ ¬ t ≤ s) = Finset.univ.filter (s < ·) := by
      ext t; simp [not_le]
    rw [hnotle, hE.2] at hpart; rw [(eq_sub_of_add_eq' hpart).symm]
    exact Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun t _ ↦ hE.1 t
  have hsum_vF : ∑ s : Fin k, (v s : ℂ) • F s = ∑ i : Fin k, (u i : ℂ) • E i := by
    simp only [F, Finset.smul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hite_sum : (∑ s : Fin k, (v s : ℂ) • if t ≤ s then E t else 0) =
        ((∑ s ∈ Finset.univ.filter (t ≤ ·), v s : ℝ) : ℂ) • E t := by
      rw [Complex.ofReal_sum, Finset.sum_smul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    rw [hite_sum, ← abel_sum_antitone u t]
  have hky : ∑ s : Fin k, v s *
      (∑ m : Fin r, (hF_eff s).isHermitian.eigenvaluesInc (Fin.castLE (by simp [hrn]) m)) ≤
      ∑ m : Fin r, hSum.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
    have hSum' : (∑ s : Fin k, (v s : ℂ) • F s).IsHermitian := by rw [hsum_vF]; exact hSum
    have h1 := kyFan_min_concave v hv_nn (fun s ↦ (hF_eff s).isHermitian) hrn hSum'
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hsum_vF hSum' hSum
    rw [hcongr] at h1; exact h1
  calc ∑ I : Fin n → Fin k,
        (complexMixedDiscriminant (fun m ↦ E (I m))).re *
          sInf {∑ m ∈ S, u (I m) | (S : Finset (Fin n)) (_ : S.card = r)}
      ≤ ∑ I : Fin n → Fin k,
          (complexMixedDiscriminant (fun m ↦ E (I m))).re *
            ∑ s : Fin k, v s *
              max ((r : ℝ) - ((Finset.univ.filter fun m : Fin n ↦ s < I m).card : ℝ)) 0 :=
        Finset.sum_le_sum fun I _ ↦ mul_le_mul_of_nonneg_left
          (min_subset_sum_le_abel u hu_nn hu_anti hrn I)
          (complexMixedDiscriminant_nonneg_of_posSemidef fun m ↦ hE.1 (I m)).2
    _ = ∑ s : Fin k, v s *
          ∑ I : Fin n → Fin k,
            (complexMixedDiscriminant (fun m ↦ E (I m))).re *
              max ((r : ℝ) - ((Finset.univ.filter fun m : Fin n ↦ s < I m).card : ℝ)) 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ s : Fin k, v s *
          ∑ m : Fin r, (hF_eff s).isHermitian.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hv_nn s)
        have hunion : (Finset.range (n + 1)).biUnion
            (fun q ↦ Finset.univ.filter fun I : Fin n → Fin k ↦
              (Finset.univ.filter fun m ↦ s < I m).card = q) = Finset.univ := by
          ext I
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          have hc := Finset.card_le_univ (Finset.univ.filter fun m : Fin n ↦ s < I m)
          rw [Fintype.card_fin] at hc; exact ⟨_, by omega, rfl⟩
        have hpart : (∑ I : Fin n → Fin k,
            (complexMixedDiscriminant (fun m ↦ E (I m))).re *
              max ((r : ℝ) - ((Finset.univ.filter fun m : Fin n ↦ s < I m).card : ℝ)) 0) =
            ∑ q ∈ Finset.range (n + 1),
              ∑ I ∈ Finset.univ.filter (fun I : Fin n → Fin k ↦
                (Finset.univ.filter fun m ↦ s < I m).card = q),
                (complexMixedDiscriminant (fun m ↦ E (I m))).re *
                  max ((r : ℝ) - (q : ℝ)) 0 := by
          conv_lhs => rw [← hunion]
          rw [Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hI ↦ ?_
          rw [(Finset.mem_filter.mp hI).2]
        rw [hpart, sum_range_eq_of_ge_zero hrn _ (fun q hqr ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hqr))]; simp)]
        have hterm_q : (∑ q ∈ Finset.range r,
            ∑ I ∈ Finset.univ.filter (fun I : Fin n → Fin k ↦
              (Finset.univ.filter fun m ↦ s < I m).card = q),
              (complexMixedDiscriminant (fun m ↦ E (I m))).re *
                max ((r : ℝ) - (q : ℝ)) 0) =
            ∑ q ∈ Finset.range r, ((r : ℝ) - (q : ℝ)) * (Nat.choose n q : ℝ) *
              (complexMixedDiscriminant
                (fun m : Fin n ↦ if (m : ℕ) < n - q then F s else 1 - F s)).re := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqr : q < r := Finset.mem_range.mp hq
          have hmax : max ((r : ℝ) - (q : ℝ)) 0 = (r : ℝ) - (q : ℝ) :=
            max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hqr)))
          simp_rw [hmax, ← Finset.sum_mul]
          have hpovm := congr_arg Complex.re
            (sum_povm_discriminant_card_gt_eq (q := q) hE s (by omega))
          rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at hpovm
          rw [hpovm]; ring
        rw [hterm_q]; exact sum_choose_complexMixedDiscriminant_le (hF_eff s) hr1 hrn
    _ ≤ ∑ m : Fin r, hSum.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := hky

/-- Lemma 2.3 (``, `\eqref{***}`): for a POVM `E_1, ..., E_k ∈ M_n(ℂ)`, real weights
`u_1, ..., u_k`, and `1 ≤ r ≤ n`,
`∑_{I ∈ [k]^n} D(E_{i_1}, ..., E_{i_n}) min_{|S|=r} ∑_{m ∈ S} u_{i_m} ≤ λ_1 + ... + λ_r`,
where `λ_1 ≤ ... ≤ λ_n` are the eigenvalues of `∑_{i=1}^k u_i E_i`. -/
theorem sum_povm_discriminant_min_le {n k : ℕ} {E : Fin k → Matrix (Fin n) (Fin n) ℂ}
    (hE : Matrix.IsPOVM E) (u : Fin k → ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hSum : (∑ i, (u i : ℂ) • E i).IsHermitian) :
    ∑ I : Fin n → Fin k,
      (complexMixedDiscriminant (fun m ↦ E (I m))).re *
        sInf {∑ m ∈ S, u (I m) | (S : Finset (Fin n)) (_ : S.card = r)} ≤
      ∑ m : Fin r, hSum.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
  classical
  have hk : 0 < k := by
    by_contra hk0; have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0; subst hk'
    have h1 := hE.2; simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h00 := congr_arg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) h1
    simp at h00
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum_prob : ∑ I : Fin n → Fin k, (complexMixedDiscriminant (fun m ↦ E (I m))).re = 1 := by
    have h1 := complexMixedDiscriminant_sum (fun _ : Fin n ↦ (Finset.univ : Finset (Fin k)))
      (fun _ i ↦ E i)
    have huniv :
        Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (Fin k))) = Finset.univ := by
      ext I; simp
    have hE1 : (fun _ : Fin n ↦ ∑ i : Fin k, E i) = (fun _ : Fin n ↦ 1) := funext fun _ ↦ hE.2
    rw [huniv, hE1, complexMixedDiscriminant_one] at h1
    simpa [Complex.re_sum] using (congr_arg Complex.re h1).symm
  let u_min : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let u₁ : Fin k → ℝ := fun i ↦ u i - u_min
  have hu₁_nn : ∀ i, 0 ≤ u₁ i := fun i ↦ sub_nonneg.mpr (Finset.inf'_le u (Finset.mem_univ i))
  have hSum₁_eq : ∑ i : Fin k, (u₁ i : ℂ) • E i =
      (∑ i : Fin k, (u i : ℂ) • E i) - (u_min : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [u₁, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hE.2]
  have hSum₁ : (∑ i : Fin k, (u₁ i : ℂ) • E i).IsHermitian := by
    rw [hSum₁_eq]; exact hSum.sub (Matrix.isHermitian_one.smul (Complex.conj_ofReal u_min))
  let σ : Equiv.Perm (Fin k) := Fin.revPerm.trans (Tuple.sort u₁)
  have hu₂_anti : Antitone (u₁ ∘ σ) := fun a b hab ↦
    Tuple.monotone_sort u₁ (Fin.rev_le_rev.mpr hab)
  have hE₂ : Matrix.IsPOVM (E ∘ σ) := by
    rw [Matrix.isPOVM_iff] at hE ⊢; exact ⟨fun i ↦ hE.1 (σ i), (Equiv.sum_comp σ E).trans hE.2⟩
  have hSum₂_eq : ∑ i : Fin k, ((u₁ ∘ σ) i : ℂ) • (E ∘ σ) i =
      ∑ i : Fin k, (u₁ i : ℂ) • E i := Equiv.sum_comp σ (fun i ↦ (u₁ i : ℂ) • E i)
  have hSum₂ : (∑ i : Fin k, ((u₁ ∘ σ) i : ℂ) • (E ∘ σ) i).IsHermitian := by
    rw [hSum₂_eq]; exact hSum₁
  have hbound₂ := sum_povm_discriminant_min_le_of_nonneg_antitone hE₂ (u₁ ∘ σ)
    (fun i ↦ hu₁_nn (σ i)) hu₂_anti hr1 hrn hSum₂
  let πI : (Fin n → Fin k) ≃ (Fin n → Fin k) := Equiv.piCongrRight fun _ ↦ σ
  have hlhs_perm : (∑ I : Fin n → Fin k,
      (complexMixedDiscriminant (fun m ↦ (E ∘ σ) (I m))).re *
        sInf {∑ m ∈ S, (u₁ ∘ σ) (I m) | (S : Finset (Fin n)) (_ : S.card = r)}) =
      ∑ I : Fin n → Fin k,
        (complexMixedDiscriminant (fun m ↦ E (I m))).re *
          sInf {∑ m ∈ S, u₁ (I m) | (S : Finset (Fin n)) (_ : S.card = r)} := by
    change (∑ I : Fin n → Fin k,
      (complexMixedDiscriminant (fun m ↦ E (πI I m))).re *
        sInf {∑ m ∈ S, u₁ (πI I m) | (S : Finset (Fin n)) (_ : S.card = r)}) = _
    exact Equiv.sum_comp πI (fun I : Fin n → Fin k ↦
      (complexMixedDiscriminant (fun m ↦ E (I m))).re *
        sInf {∑ m ∈ S, u₁ (I m) | (S : Finset (Fin n)) (_ : S.card = r)})
  have hrhs_perm : (∑ m : Fin r, hSum₂.eigenvaluesInc (Fin.castLE (by simp [hrn]) m)) =
      ∑ m : Fin r, hSum₁.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hSum₂_eq hSum₂ hSum₁
    rw [hcongr]
  have hbound₁ : ∑ I : Fin n → Fin k,
      (complexMixedDiscriminant (fun m ↦ E (I m))).re *
        sInf {∑ m ∈ S, u₁ (I m) | (S : Finset (Fin n)) (_ : S.card = r)} ≤
      ∑ m : Fin r, hSum₁.eigenvaluesInc (Fin.castLE (by simp [hrn]) m) := by
    rw [← hlhs_perm, ← hrhs_perm]; exact hbound₂
  have hlhs_shift : ∀ I : Fin n → Fin k,
      sInf {∑ m ∈ S, u₁ (I m) | (S : Finset (Fin n)) (_ : S.card = r)} =
        sInf {∑ m ∈ S, u (I m) | (S : Finset (Fin n)) (_ : S.card = r)} - (r : ℝ) * u_min := by
    intro I
    let A : Set ℝ := {∑ m ∈ S, u (I m) | (S : Finset (Fin n)) (_ : S.card = r)}
    have hA_ne : A.Nonempty := by
      let S₀ : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ n - r ≤ (m : ℕ)
      exact ⟨∑ m ∈ S₀, u (I m), S₀, card_filter_ge_sub hrn, rfl⟩
    have hA_bdd : BddBelow A := ⟨(r : ℝ) * u_min, by
      rintro _ ⟨S, hS, rfl⟩
      calc (r : ℝ) * u_min = ∑ _ ∈ S, u_min := by rw [Finset.sum_const, hS, nsmul_eq_mul]
        _ ≤ ∑ m ∈ S, u (I m) :=
            Finset.sum_le_sum fun m _ ↦ Finset.inf'_le u (Finset.mem_univ (I m))⟩
    have hset : {∑ m ∈ S, u₁ (I m) | (S : Finset (Fin n)) (_ : S.card = r)} =
        (fun x ↦ x - (r : ℝ) * u_min) '' A := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, A, u₁]
      refine ⟨fun ⟨S, hS, hy⟩ ↦ ⟨∑ m ∈ S, u (I m), ⟨S, hS, rfl⟩, ?_⟩,
        fun ⟨_, ⟨S, hS, rfl⟩, hy⟩ ↦ ⟨S, hS, ?_⟩⟩
      · simpa [Finset.sum_sub_distrib, hS] using hy
      · simpa [Finset.sum_sub_distrib, hS] using hy
    rw [hset]
    have hle1 : sInf ((fun x ↦ x - (r : ℝ) * u_min) '' A) ≤ sInf A - (r : ℝ) * u_min := by
      rw [le_sub_iff_add_le]
      refine le_csInf hA_ne fun x hx ↦ ?_
      rw [← le_sub_iff_add_le]
      exact csInf_le ⟨sInf A - (r : ℝ) * u_min, by
        rintro _ ⟨y, hy, rfl⟩; exact sub_le_sub_right (csInf_le hA_bdd hy) _⟩ ⟨x, hx, rfl⟩
    have hle2 : sInf A - (r : ℝ) * u_min ≤ sInf ((fun x ↦ x - (r : ℝ) * u_min) '' A) := by
      refine le_csInf (hA_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_right (csInf_le hA_bdd hx) _
    exact le_antisymm hle1 hle2
  have hrhs_shift : ∀ m : Fin (Fintype.card (Fin n)),
      hSum₁.eigenvaluesInc m = hSum.eigenvaluesInc m - u_min := by
    intro m
    have hSum' : (((-u_min : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        ((1 : ℝ) : ℂ) • (∑ i : Fin k, (u i : ℂ) • E i)).IsHermitian :=
      hSum.real_smul_one_add_real_smul (-u_min) 1
    have haff : (((-u_min : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        ((1 : ℝ) : ℂ) • (∑ i : Fin k, (u i : ℂ) • E i)) = ∑ i : Fin k, (u₁ i : ℂ) • E i := by
      rw [hSum₁_eq]; simp [sub_eq_add_neg, add_comm]
    have h1 := hSum.eigenvaluesInc_smul_one_add_of_nonneg (-u_min) zero_le_one hSum' m
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr haff hSum' hSum₁
    rw [hcongr] at h1; linarith
  simp_rw [hlhs_shift, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_prob,
    one_mul] at hbound₁
  simp_rw [hrhs_shift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hbound₁
  linarith

end

end Papers.arxiv_2101_10985
