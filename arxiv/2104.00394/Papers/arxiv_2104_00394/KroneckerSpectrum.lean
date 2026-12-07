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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2104_00394.SpectralPrelims

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectrum and Spectral Radius of Kronecker Products

Exact characterization of the complex spectrum of `P ⊗ₖ A` as pairwise products of eigenvalues
(`mem_spectrum_kronecker`, `spectrum_kronecker_eq`) and multiplicativity of the real spectral
radius (`spectralRadius_kronecker`, `perronRoot_kronecker`), formalizing Appendix Lemma 3 of
`arXiv:2104.00394v2`.

## Main declarations

* `Papers.arxiv_2104_00394.mem_spectrum_kronecker`
* `Papers.arxiv_2104_00394.spectrum_kronecker_eq`
* `Papers.arxiv_2104_00394.spectralRadius_kronecker`
* `Papers.arxiv_2104_00394.perronRoot_kronecker`

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`),
Appendix Lemma 3.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

section KroneckerSpectrum

private def uniqueProdEquivKron (u α : Type*) [Unique u] : α ≃ u × α where
  toFun a := (default, a)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Any product `μ₁ * μ₂` of eigenvalues `μ₁ ∈ spectrum ℂ P` and `μ₂ ∈ spectrum ℂ A` belongs to
`spectrum ℂ (P ⊗ₖ A)`. -/
theorem mem_spectrum_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (P : Matrix m m ℂ) (A : Matrix n n ℂ)
    {μ₁ μ₂ : ℂ} (h₁ : μ₁ ∈ spectrum ℂ P) (h₂ : μ₂ ∈ spectrum ℂ A) :
    μ₁ * μ₂ ∈ spectrum ℂ (P ⊗ₖ A) := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at h₁ h₂ ⊢
  obtain ⟨u, hu0, hPu⟩ := h₁
  obtain ⟨v, hv0, hAv⟩ := h₂
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
  refine ⟨fun ij ↦ u ij.1 * v ij.2, ?_, Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hPu hAv⟩
  intro hw0
  exact mul_ne_zero hi₀ hj₀ (congrFun hw0 (i₀, j₀))

private lemma exists_mem_spectrum_complex {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) : (spectrum ℂ M).Nonempty := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  exact ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ⟩

private lemma le_spectralRadius_of_mem_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ M) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ

private lemma charpoly_mul_comm_of_card_eq {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] (hcard : Fintype.card ι₁ = Fintype.card ι₂)
    (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (A * B).charpoly = (B * A).charpoly := by
  have h := Matrix.charpoly_mul_comm' A B
  rw [hcard] at h
  exact (Polynomial.monic_X_pow (Fintype.card ι₂)).isRegular.left h

private lemma fromBlocks_kronecker_submatrix {m₁ m₂ n R : Type*} [CommRing R]
    (M₁₁ : Matrix m₁ m₁ R) (M₁₂ : Matrix m₁ m₂ R) (M₂₂ : Matrix m₂ m₂ R) (A : Matrix n n R) :
    ((Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂) ⊗ₖ A).submatrix
        (Equiv.sumProdDistrib m₁ m₂ n).symm (Equiv.sumProdDistrib m₁ m₂ n).symm =
      Matrix.fromBlocks (M₁₁ ⊗ₖ A)
        (((Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂) ⊗ₖ A).submatrix
          (fun p ↦ (Equiv.sumProdDistrib m₁ m₂ n).symm (Sum.inl p))
          (fun q ↦ (Equiv.sumProdDistrib m₁ m₂ n).symm (Sum.inr q)))
        0 (M₂₂ ⊗ₖ A) := by
  ext p q
  rcases p with ⟨u₁, a₁⟩ | ⟨i₁, a₁⟩
  · rcases q with ⟨u₂, a₂⟩ | ⟨i₂, a₂⟩
    · simp
    · simp
  · rcases q with ⟨u₂, a₂⟩ | ⟨i₂, a₂⟩
    · simp
    · simp

private lemma unit_kronecker_submatrix {n R : Type*} [CommRing R]
    (μ₀ : R) (A : Matrix n n R) :
    ((Matrix.of fun _ _ : Unit ↦ μ₀) ⊗ₖ A).submatrix
        (uniqueProdEquivKron Unit n) (uniqueProdEquivKron Unit n) =
      μ₀ • A := by
  ext a₁ a₂
  rfl

private lemma mem_spectrum_kronecker_imp_aux :
    ∀ (k : ℕ) {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n],
      Fintype.card m = k →
      ∀ (P : Matrix m m ℂ) (A : Matrix n n ℂ) {z : ℂ},
        z ∈ spectrum ℂ (P ⊗ₖ A) →
        ∃ μ₁ ∈ spectrum ℂ P, ∃ μ₂ ∈ spectrum ℂ A, z = μ₁ * μ₂ := by
  intro k
  induction k with
  | zero =>
    intro m n _ _ _ _ hk P A z hz
    have hempty : IsEmpty m := Fintype.card_eq_zero_iff.mp hk
    obtain ⟨w, hw0, _⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
    exact absurd (_root_.funext fun p : m × n ↦ isEmptyElim p.1) hw0
  | succ k ih =>
    intro m n _ _ _ _ hk P A z hz
    rcases isEmpty_or_nonempty n with _ | _
    · obtain ⟨w, hw0, _⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
      exact absurd (_root_.funext fun p : m × n ↦ isEmptyElim p.2) hw0
    · classical
      have _ : Nonempty m := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨μ₀, hμ₀_spec⟩ := exists_mem_spectrum_complex P
      obtain ⟨u₀, hu₀0, hPu₀⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ₀_spec
      have hv_indep : LinearIndependent ℂ (fun _ : Unit ↦ u₀) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg ()
        rw [Finset.univ_unique, Finset.sum_singleton] at hg
        exact (smul_eq_zero.mp hg).resolve_right hu₀0
      let b := Module.Basis.sumExtend hv_indep
      let s := Module.Basis.sumExtendIndex hv_indep
      have hfin_sum : Finite (Unit ⊕ s) := by
        by_contra hinf
        rw [not_finite_iff_infinite] at hinf
        have h1 := b.linearIndependent.aleph0_le_rank
        rw [← Module.finrank_eq_rank, Module.finrank_fintype_fun_eq_card] at h1
        exact (Cardinal.natCast_lt_aleph0 (n := Fintype.card m)).not_ge h1
      have hfin_s : Finite s :=
        @Finite.of_injective ↥s (Unit ⊕ ↥s) hfin_sum
          (fun x ↦ Sum.inr x) (fun _ _ h ↦ Sum.inr.inj h)
      let _ : Fintype s := Fintype.ofFinite s
      have hcard_sum : Fintype.card (Unit ⊕ s) = Fintype.card m := by
        rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
      have hcard_s : Fintype.card s = k := by
        simp only [Fintype.card_sum, Fintype.card_unit, hk] at hcard_sum
        omega
      let std : Module.Basis m ℂ (m → ℂ) := Pi.basisFun ℂ m
      let U : Matrix m (Unit ⊕ s) ℂ := std.toMatrix b
      let Uinv : Matrix (Unit ⊕ s) m ℂ := b.toMatrix std
      let Q : Matrix (Unit ⊕ s) (Unit ⊕ s) ℂ := LinearMap.toMatrix b b P.mulVecLin
      have hstd_P : LinearMap.toMatrix std std P.mulVecLin = P := by
        ext i j
        rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec_single_one, Pi.basisFun_repr, Matrix.col_apply]
      have hQP : Uinv * P * U = Q := by
        have h :=
          basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b std b std P.mulVecLin
        rwa [hstd_P] at h
      have hUUinv : U * Uinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip std b
      have hb_inl : b (Sum.inl ()) = u₀ := by
        dsimp only [b, Module.Basis.sumExtend]
        rw [Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
        rfl
      have hQ_col0 : ∀ r : Unit ⊕ s, Q r (Sum.inl ()) = if r = Sum.inl () then μ₀ else 0 := by
        intro r
        change (LinearMap.toMatrix b b P.mulVecLin) r (Sum.inl ()) = _
        rw [LinearMap.toMatrix_apply, hb_inl]
        change b.repr (P *ᵥ u₀) r = _
        have hrepr : b.repr u₀ = Finsupp.single (Sum.inl ()) 1 := by
          have h := congrArg b.repr hb_inl.symm
          rwa [Module.Basis.repr_self] at h
        rw [hPu₀, map_smul, hrepr, Finsupp.smul_single, smul_eq_mul, mul_one]
        by_cases hr : r = Sum.inl ()
        · subst hr
          simp
        · simp [hr]
      let P' : Matrix s s ℂ := fun i j ↦ Q (Sum.inr i) (Sum.inr j)
      let R_row : Matrix Unit s ℂ := fun i j ↦ Q (Sum.inl i) (Sum.inr j)
      have hQ_blocks : Q = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ μ₀) R_row 0 P' := by
        ext r c
        rcases r with u | i
        · rcases c with v | j
          · have hu : u = () := rfl
            have hv : v = () := rfl
            subst hu hv
            simpa using hQ_col0 (Sum.inl ())
          · rfl
        · rcases c with v | j
          · have hv : v = () := rfl
            subst hv
            simpa using hQ_col0 (Sum.inr i)
          · rfl
      have hQ_char : Q.charpoly = (Polynomial.X - Polynomial.C μ₀) * P'.charpoly := by
        rw [hQ_blocks, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly, Matrix.det_unique]
        simp [Matrix.charmatrix]
      have hP_char : P.charpoly = (Polynomial.X - Polynomial.C μ₀) * P'.charpoly := by
        rw [← hQ_char, ← hQP, Matrix.mul_assoc,
          charpoly_mul_comm_of_card_eq hcard_sum Uinv (P * U),
          Matrix.mul_assoc, hUUinv, Matrix.mul_one]
      have hsim_kron :
          (Uinv ⊗ₖ (1 : Matrix n n ℂ)) * ((P ⊗ₖ A) * (U ⊗ₖ (1 : Matrix n n ℂ))) =
            Q ⊗ₖ A := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, hQP]
      have hcard_prod : Fintype.card ((Unit ⊕ s) × n) = Fintype.card (m × n) := by
        simp [hcard_sum]
      have hkron_char : (P ⊗ₖ A).charpoly = (Q ⊗ₖ A).charpoly := by
        have hc := charpoly_mul_comm_of_card_eq hcard_prod
          (Uinv ⊗ₖ (1 : Matrix n n ℂ)) ((P ⊗ₖ A) * (U ⊗ₖ (1 : Matrix n n ℂ)))
        rw [hsim_kron] at hc
        rw [hc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hUUinv, Matrix.one_mul,
          Matrix.one_kronecker_one, Matrix.mul_one]
      let e_prod : (Unit × n) ⊕ (s × n) ≃ (Unit ⊕ s) × n :=
        (Equiv.sumProdDistrib Unit s n).symm
      have hQA_char : (Q ⊗ₖ A).charpoly = (μ₀ • A).charpoly * (P' ⊗ₖ A).charpoly := by
        have hre : (Q ⊗ₖ A).charpoly = ((Q ⊗ₖ A).submatrix e_prod e_prod).charpoly := by
          simpa [Matrix.reindex_apply] using (Matrix.charpoly_reindex e_prod.symm (Q ⊗ₖ A)).symm
        have hBul : ((Matrix.of fun _ _ : Unit ↦ μ₀) ⊗ₖ A).charpoly = (μ₀ • A).charpoly := by
          rw [← unit_kronecker_submatrix μ₀ A]
          simpa [Matrix.reindex_apply] using
            (Matrix.charpoly_reindex (uniqueProdEquivKron Unit n).symm
              ((Matrix.of fun _ _ : Unit ↦ μ₀) ⊗ₖ A)).symm
        rw [hre, hQ_blocks, fromBlocks_kronecker_submatrix, Matrix.charpoly_fromBlocks_zero₂₁,
          hBul]
      have hz_root : (P ⊗ₖ A).charpoly.IsRoot z :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
      rw [Polynomial.IsRoot, hkron_char, hQA_char, Polynomial.eval_mul, mul_eq_zero] at hz_root
      rcases hz_root with hz1 | hz2
      · have hz_smul : z ∈ spectrum ℂ (μ₀ • A) :=
          Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz1
        obtain ⟨v, hv0, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz_smul
        by_cases hμ₀0 : μ₀ = 0
        · subst hμ₀0
          rw [zero_smul, Matrix.zero_mulVec] at hAv
          have hz0 : z = 0 := (smul_eq_zero.mp hAv.symm).resolve_right hv0
          obtain ⟨μ₂, hμ₂⟩ := exists_mem_spectrum_complex A
          exact ⟨0, hμ₀_spec, μ₂, hμ₂, by simp [hz0]⟩
        · refine ⟨μ₀, hμ₀_spec, μ₀⁻¹ * z, ?_, by field_simp [hμ₀0]⟩
          rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
          refine ⟨v, hv0, ?_⟩
          rw [Matrix.smul_mulVec] at hAv
          have hmul := congrArg (μ₀⁻¹ • ·) hAv
          simpa [smul_smul, inv_mul_cancel₀ hμ₀0] using hmul
      · have hz' : z ∈ spectrum ℂ (P' ⊗ₖ A) :=
          Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz2
        obtain ⟨μ₁, hμ₁', μ₂, hμ₂, rfl⟩ := ih hcard_s P' A hz'
        have hμ₁_root : P'.charpoly.IsRoot μ₁ :=
          Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ₁'
        have hμ₁ : μ₁ ∈ spectrum ℂ P := by
          rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hP_char,
            Polynomial.eval_mul, hμ₁_root.eq_zero, mul_zero]
        exact ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩

/-- **Spectrum of a Kronecker product**: over `ℂ`,
`spectrum ℂ (P ⊗ₖ A)` consists precisely of all products `μ₁ * μ₂` with `μ₁ ∈ spectrum ℂ P`
and `μ₂ ∈ spectrum ℂ A`. -/
theorem spectrum_kronecker_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (P : Matrix m m ℂ) (A : Matrix n n ℂ) :
    spectrum ℂ (P ⊗ₖ A) = {z | ∃ μ₁ ∈ spectrum ℂ P, ∃ μ₂ ∈ spectrum ℂ A, z = μ₁ * μ₂} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hz ↦ mem_spectrum_kronecker_imp_aux (Fintype.card m) rfl P A hz,
    fun ⟨μ₁, h₁, μ₂, h₂, heq⟩ ↦ heq ▸ mem_spectrum_kronecker P A h₁ h₂⟩

private lemma map_ofRealHom_kronecker {m n : Type*} (P : Matrix m m ℝ) (A : Matrix n n ℝ) :
    (P ⊗ₖ A).map Complex.ofRealHom = P.map Complex.ofRealHom ⊗ₖ A.map Complex.ofRealHom := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

private lemma spectralRadius_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (M : Matrix ι ι ℂ) : spectralRadius ℂ M = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) bot_le
  classical
  obtain ⟨w, hw0, _⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
  exact absurd (_root_.funext fun i : ι ↦ isEmptyElim i) hw0

/-- **Spectral radius of a Kronecker product**: for real square matrices
`P` and `A`, the real spectral radius of `P ⊗ₖ A` equals the product of the real spectral radii
of `P` and `A`. -/
theorem spectralRadius_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m m ℝ) (A : Matrix n n ℝ) :
    (spectralRadius ℂ ((P ⊗ₖ A).map Complex.ofRealHom)).toReal =
      (spectralRadius ℂ (P.map Complex.ofRealHom)).toReal *
        (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal := by
  classical
  rcases isEmpty_or_nonempty m with _ | _
  · rw [spectralRadius_eq_zero_of_isEmpty (P.map Complex.ofRealHom),
      spectralRadius_eq_zero_of_isEmpty ((P ⊗ₖ A).map Complex.ofRealHom)]
    simp
  · rcases isEmpty_or_nonempty n with _ | _
    · rw [spectralRadius_eq_zero_of_isEmpty (A.map Complex.ofRealHom),
        spectralRadius_eq_zero_of_isEmpty ((P ⊗ₖ A).map Complex.ofRealHom)]
      simp
    · let _ : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℂ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
      let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
      let _ : NormedRing (Matrix (m × n) (m × n) ℂ) := Matrix.linftyOpNormedRing
      let _ : NormedAlgebra ℂ (Matrix (m × n) (m × n) ℂ) := Matrix.linftyOpNormedAlgebra
      let Pℂ : Matrix m m ℂ := P.map Complex.ofRealHom
      let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
      have hk : (P ⊗ₖ A).map Complex.ofRealHom = Pℂ ⊗ₖ Aℂ := map_ofRealHom_kronecker P A
      rw [hk]
      obtain ⟨μ₁, hμ₁_mem, hμ₁_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
        (exists_mem_spectrum_complex Pℂ)
      obtain ⟨μ₂, hμ₂_mem, hμ₂_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
        (exists_mem_spectrum_complex Aℂ)
      obtain ⟨z, hz_mem, hz_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
        (exists_mem_spectrum_complex (Pℂ ⊗ₖ Aℂ))
      have hspec_eq : spectralRadius ℂ (Pℂ ⊗ₖ Aℂ) =
          spectralRadius ℂ Pℂ * spectralRadius ℂ Aℂ := by
        refine le_antisymm ?_ ?_
        · obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := (spectrum_kronecker_eq Pℂ Aℂ).subset hz_mem
          rw [← hz_eq, nnNorm_mul, ENNReal.coe_mul]
          exact mul_le_mul' (le_spectralRadius_of_mem_complex hν₁)
            (le_spectralRadius_of_mem_complex hν₂)
        · rw [← hμ₁_eq, ← hμ₂_eq, ← ENNReal.coe_mul, ← nnNorm_mul]
          exact le_spectralRadius_of_mem_complex (mem_spectrum_kronecker Pℂ Aℂ hμ₁_mem hμ₂_mem)
      rw [hspec_eq, ENNReal.toReal_mul]

/-- **Real spectral radius multiplicativity for Kronecker products**:
`realSpectralRadius (P ⊗ₖ A) = realSpectralRadius P * realSpectralRadius A`. -/
theorem perronRoot_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m m ℝ) (A : Matrix n n ℝ) :
    realSpectralRadius (P ⊗ₖ A) = realSpectralRadius P * realSpectralRadius A := by
  rw [realSpectralRadius_def, realSpectralRadius_def, realSpectralRadius_def]
  exact spectralRadius_kronecker P A

end KroneckerSpectrum

end Papers.arxiv_2104_00394
