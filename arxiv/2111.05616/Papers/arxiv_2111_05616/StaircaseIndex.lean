module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Drazin
public import PaperLib.LinearAlgebra.Matrix.KroneckerCanonicalForm
public import Papers.arxiv_2111_05616.StaircaseRegularity

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Differentiation Index (`0`, `1`, `2`, `⊤`) via Weierstrass Canonical Form and Drazin Index

Formalization under standard Lean axioms of the differentiation index classification (`0`, `1`,
`2`, or `⊤` when irregular) for constant-coefficient linear dissipative Hamiltonian
differential-algebraic systems from Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B.
Szyld, *On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems Arising from Dissipative
Hamiltonian DAEs* (`arXiv:2111.05616v3`):

1. **Weierstrass-form differentiation index**: `DHDAESystem.diffIndex : WithTop ℕ` defined as the
   size of the largest Jordan block associated with the eigenvalue `∞` in the Weierstrass canonical
   form of `(E, J - R)` (and `⊤` when irregular), proved equal to `⊤` iff `¬ sys.IsRegular`
   (`diffIndex_eq_top_iff_not_isRegular`, `diffIndex_ne_top_iff_isRegular`) and equal to the
   Drazin index of `(sys.pencil lam)⁻¹ * sys.E` (`diffIndex_eq_drazinIndex`).
2. **Staircase index theorem (`[AchAM21, Cor. 1]`)**: non-circular derivation of the staircase index
   formula `StaircaseForm.diffIndex_eq` (`if 0 < st.n₁ then 2 else if 0 < st.n₃ then 1 else 0`)
   for every regular dHDAE system, together with `diffIndex_le_two`, `diffIndex_trichotomy`,
   `posDef_E_iff_isRegular_and_diffIndex_eq_zero`, `posDef_E_iff_diffIndex_eq_zero`,
   `not_isUnit_E_iff_diffIndex_eq_one_or_two`, coordinate-free index-`1` and index-`2` criteria,
   and concrete `Fin` witnesses (`indexZeroWitness`, `indexOneWitness`, `indexTwoWitness`,
   `irregularWitness`).

## Source correspondence

- `glms.tex`:
  - Section 2, lines 242--250: differentiation index (size of the largest Jordan block associated
    with the eigenvalue $\infty$) trichotomy (`0`, `1`, `2`), positive definite index-zero
    characterization $E > 0$, and singular-flow index `1`/`2` dichotomy.
-/

public section

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Polynomial

namespace Papers.arxiv_2111_05616

namespace DHDAESystem

section Helpers
variable {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]

private lemma isUnit_iff_forall_mulVec_eq_zero [DecidableEq ι] {M : Matrix ι ι 𝕜} :
    IsUnit M ↔ ∀ v : ι → 𝕜, M *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hu v hv ↦ Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero hv, fun h ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (h v hv0)

end Helpers

/-! ### 3. Differentiation index (`0`, `1`, `2`, `⊤`) classification -/

section RCLikeEmbedding

/-- Canonical `ℝ`-algebra embedding `𝕜 →+* ℂ` for `[RCLike 𝕜]`. -/
def rcLikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp [map_add]; ring
  map_mul' x y := by
    simp only [RCLike.mul_re, RCLike.mul_im, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add]
    ring_nf
    simp [Complex.I_sq]
    ring

/-- Definitional formula for `DHDAESystem.rcLikeToComplex`. -/
theorem rcLikeToComplex_apply (𝕜 : Type*) [RCLike 𝕜] (x : 𝕜) :
    rcLikeToComplex 𝕜 x = (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I := by rfl

end RCLikeEmbedding

section DifferentiationIndex
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma isUnit_blockDiag2_iff {n₁ n₂ n : ℕ} {K : Type*} [Field K]
    (hn : n₁ + n₂ = n) (A : Matrix (Fin n₁) (Fin n₁) K) (B : Matrix (Fin n₂) (Fin n₂) K) :
    IsUnit (blockDiag2 hn hn A B) ↔ IsUnit A ∧ IsUnit B := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ isUnit_blockDiag2 hn hA hB⟩
  rw [blockDiag2_def] at h
  have hdet : IsUnit (Matrix.fromBlocks A (0 : Matrix (Fin n₁) (Fin n₂) K)
      (0 : Matrix (Fin n₂) (Fin n₁) K) B).det := by
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self] at h
  rw [Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet.1,
    (Matrix.isUnit_iff_isUnit_det B).mpr hdet.2⟩

private lemma blockDiag2_inv_of_units {n₁ n₂ n : ℕ} {K : Type*} [Field K]
    (hn : n₁ + n₂ = n) (uA : (Matrix (Fin n₁) (Fin n₁) K)ˣ)
    (uB : (Matrix (Fin n₂) (Fin n₂) K)ˣ) :
    (blockDiag2 hn hn (uA : Matrix (Fin n₁) (Fin n₁) K)
      (uB : Matrix (Fin n₂) (Fin n₂) K))⁻¹ =
      blockDiag2 hn hn (↑uA⁻¹ : Matrix (Fin n₁) (Fin n₁) K)
        (↑uB⁻¹ : Matrix (Fin n₂) (Fin n₂) K) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [blockDiag2_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel]
  exact blockDiag2_one hn

private lemma upperJordanBlock_zero_pow_eq_zero' {K : Type*} [Semiring K]
    (r k : ℕ) (hk : r ≤ k) :
    (upperJordanBlock r (0 : K)) ^ k = 0 := by
  ext a b
  rw [upperJordanBlock_pow_apply]
  simp only [Matrix.zero_apply]
  split_ifs with hab
  · have hpos : 0 < k - ((b : ℕ) - a) := by omega
    rw [zero_pow hpos.ne', mul_zero]
  · rfl

private lemma jordanNormalMatrix_zero_pow_eq_zero_of_le {p n : ℕ} {K : Type*} [Semiring K]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (k : ℕ) (hk : ∀ i, r i ≤ k) :
    (jordanNormalMatrix r (fun _ ↦ (0 : K)) hsum) ^ k = 0 := by
  rw [jordanNormalMatrix_def, ← sigmaBlockDiag_pow, ← sigmaBlockDiag_zero r hsum]
  congr 1; funext i
  exact upperJordanBlock_zero_pow_eq_zero' (r i) k (hk i)

private lemma jordanNormalMatrix_zero_pow_ne_zero {p n : ℕ} {K : Type*} [Field K]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (i₀ : Fin p) (hi₀ : 0 < r i₀) :
    (jordanNormalMatrix r (fun _ ↦ (0 : K)) hsum) ^ (r i₀ - 1) ≠ 0 := by
  intro hzero
  let a : Fin (r i₀) := ⟨0, hi₀⟩
  let b : Fin (r i₀) := ⟨r i₀ - 1, Nat.sub_lt hi₀ Nat.one_pos⟩
  have h0 := congr_fun (congr_fun hzero (Fin.cast hsum (finSigmaFinEquiv ⟨i₀, a⟩)))
    (Fin.cast hsum (finSigmaFinEquiv ⟨i₀, b⟩))
  rw [jordanNormalMatrix_def, ← sigmaBlockDiag_pow, sigmaBlockDiag_apply_same,
    upperJordanBlock_pow_apply] at h0
  have hab : (a : ℕ) ≤ b := Nat.zero_le _
  have hsub : (b : ℕ) - a = r i₀ - 1 := by simp [a, b]
  simp only [hab, ↓reduceIte, hsub, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, Matrix.zero_apply] at h0
  exact one_ne_zero h0

private theorem drazinIndex_of_weierstrassCanonicalForm {n : ℕ} {K : Type*} [Field K]
    {E A : Matrix (Fin n) (Fin n) K}
    {nf nσ pf pσ : ℕ} {rf : Fin pf → ℕ} {μf : Fin pf → K} {rσ : Fin pσ → ℕ}
    {hsum_f : ∑ i, rf i = nf} {hsum_σ : ∑ i, rσ i = nσ} {hdim : nf + nσ = n}
    {P Q : Matrix (Fin n) (Fin n) K}
    (hrσ : ∀ i, 0 < rσ i) (hP : IsUnit P) (hQ : IsUnit Q)
    (hE : P * E * Q = blockDiag2 hdim hdim (1 : Matrix (Fin nf) (Fin nf) K)
      (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ))
    (hA : P * A * Q = blockDiag2 hdim hdim (jordanNormalMatrix rf μf hsum_f)
      (1 : Matrix (Fin nσ) (Fin nσ) K))
    {lam : K} (hL : IsUnit (lam • E - A)) :
    drazinIndex ((lam • E - A)⁻¹ * E) = Finset.univ.sup rσ := by
  rcases hP with ⟨uP, rfl⟩
  rcases hQ with ⟨uQ, rfl⟩
  rcases hL with ⟨uL, huL⟩
  have hL_inv : (lam • E - A)⁻¹ = (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) := by
    rw [← huL]
    exact Matrix.inv_eq_left_inv uL.inv_mul
  rw [hL_inv]
  let Jf := jordanNormalMatrix rf μf hsum_f
  let Jσ := jordanNormalMatrix rσ (fun _ ↦ (0 : K)) hsum_σ
  let B₁ : Matrix (Fin nf) (Fin nf) K := lam • 1 - Jf
  let B₂ : Matrix (Fin nσ) (Fin nσ) K := lam • Jσ - 1
  have hPLQ : (uP : Matrix (Fin n) (Fin n) K) * (uL : Matrix (Fin n) (Fin n) K) *
      (uQ : Matrix (Fin n) (Fin n) K) = blockDiag2 hdim hdim B₁ B₂ := by
    calc (uP : Matrix (Fin n) (Fin n) K) * (uL : Matrix (Fin n) (Fin n) K) *
          (uQ : Matrix (Fin n) (Fin n) K)
        = (uP : Matrix (Fin n) (Fin n) K) * (lam • E - A) *
            (uQ : Matrix (Fin n) (Fin n) K) := by rw [← huL]
      _ = lam • ((uP : Matrix (Fin n) (Fin n) K) * E * (uQ : Matrix (Fin n) (Fin n) K)) -
            (uP : Matrix (Fin n) (Fin n) K) * A * (uQ : Matrix (Fin n) (Fin n) K) := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = blockDiag2 hdim hdim B₁ B₂ := by
          rw [hE, hA, Matrix.blockDiag2_smul, Matrix.blockDiag2_sub]
  have hB12 : IsUnit B₁ ∧ IsUnit B₂ := by
    rw [← isUnit_blockDiag2_iff hdim, ← hPLQ]
    exact (uP.isUnit.mul uL.isUnit).mul uQ.isUnit
  rcases hB12.1 with ⟨uB₁, huB₁⟩
  rcases hB12.2 with ⟨uB₂, huB₂⟩
  have hM_conj : (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) * E =
      (uQ : Matrix (Fin n) (Fin n) K) *
        blockDiag2 hdim hdim (↑uB₁⁻¹ : Matrix (Fin nf) (Fin nf) K)
          ((↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) * Jσ) *
        (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K) := by
    have hinv : (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K) * (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) *
        (↑uP⁻¹ : Matrix (Fin n) (Fin n) K) =
        blockDiag2 hdim hdim (↑uB₁⁻¹ : Matrix (Fin nf) (Fin nf) K)
          (↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) := by
      calc (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K) * (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) *
            (↑uP⁻¹ : Matrix (Fin n) (Fin n) K)
          = (blockDiag2 hdim hdim (uB₁ : Matrix (Fin nf) (Fin nf) K)
              (uB₂ : Matrix (Fin nσ) (Fin nσ) K))⁻¹ := by
            refine (Matrix.inv_eq_left_inv ?_).symm
            rw [huB₁, huB₂, ← hPLQ]
            simp only [← Units.val_mul]
            norm_cast
            simp [mul_assoc]
        _ = blockDiag2 hdim hdim (↑uB₁⁻¹ : Matrix (Fin nf) (Fin nf) K)
              (↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) := blockDiag2_inv_of_units hdim uB₁ uB₂
    calc (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) * E
        = (uQ : Matrix (Fin n) (Fin n) K) *
            ((↑uQ⁻¹ : Matrix (Fin n) (Fin n) K) * (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) *
              (↑uP⁻¹ : Matrix (Fin n) (Fin n) K) *
              ((uP : Matrix (Fin n) (Fin n) K) * E * (uQ : Matrix (Fin n) (Fin n) K))) *
            (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K) := by
          have hq : (uQ : Matrix (Fin n) (Fin n) K) * (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K) = 1 :=
            uQ.val_inv
          have hp : (↑uP⁻¹ : Matrix (Fin n) (Fin n) K) * (uP : Matrix (Fin n) (Fin n) K) = 1 :=
            uP.inv_val
          calc (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) * E
              = 1 * (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) * (1 * (E * 1)) := by simp
            _ = ((uQ : Matrix (Fin n) (Fin n) K) * (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K)) *
                  (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) *
                  (((↑uP⁻¹ : Matrix (Fin n) (Fin n) K) * (uP : Matrix (Fin n) (Fin n) K)) *
                    (E * ((uQ : Matrix (Fin n) (Fin n) K) *
                      (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K)))) := by rw [hq, hp]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hinv, hE, blockDiag2_mul, Matrix.mul_one]
  let k := Finset.univ.sup rσ
  have hcomm : Commute (↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) Jσ := by
    have hc : Commute (uB₂ : Matrix (Fin nσ) (Fin nσ) K) Jσ := by
      rw [huB₂]
      refine Commute.sub_left ?_ (Commute.one_left Jσ)
      exact (Commute.refl Jσ).smul_left lam
    exact hc.units_inv_left
  let N : Matrix (Fin nσ) (Fin nσ) K := (↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) * Jσ
  by_cases hpσ : pσ = 0
  · subst hpσ
    have hk0 : k = 0 := by simp [k]
    have hnσ0 : nσ = 0 := by simp [← hsum_σ]
    rw [show Finset.univ.sup rσ = 0 from hk0, drazinIndex_eq_zero_iff_isUnit_of_field, hM_conj]
    refine (uQ.isUnit.mul (isUnit_blockDiag2 hdim uB₁⁻¹.isUnit ?_)).mul uQ⁻¹.isUnit
    subst hnσ0
    exact isUnit_of_subsingleton _
  · have hne : Nonempty (Fin pσ) := ⟨⟨0, Nat.pos_of_ne_zero hpσ⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty rσ
    have hk_pos : 1 ≤ k := by change 1 ≤ Finset.univ.sup rσ; rw [hi₀]; exact hrσ i₀
    have hN_pow : N ^ k = 0 := by
      rw [show N ^ k = (↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) ^ k * Jσ ^ k from hcomm.mul_pow k]
      rw [jordanNormalMatrix_zero_pow_eq_zero_of_le rσ hsum_σ k
        (fun i ↦ Finset.le_sup (Finset.mem_univ i)), Matrix.mul_zero]
    have hN_pred : N ^ (k - 1) ≠ 0 := by
      rw [show N ^ (k - 1) = (↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) ^ (k - 1) * Jσ ^ (k - 1)
        from hcomm.mul_pow (k - 1)]
      intro h0
      have hJ0 : Jσ ^ (k - 1) = 0 := by
        calc Jσ ^ (k - 1)
            = ((↑(uB₂ ^ (k - 1) * (uB₂ ^ (k - 1))⁻¹) : Matrix (Fin nσ) (Fin nσ) K)) *
                Jσ ^ (k - 1) := by
              rw [mul_inv_cancel, Units.val_one, Matrix.one_mul]
          _ = (uB₂ : Matrix (Fin nσ) (Fin nσ) K) ^ (k - 1) *
                ((↑uB₂⁻¹ : Matrix (Fin nσ) (Fin nσ) K) ^ (k - 1) * Jσ ^ (k - 1)) := by
              rw [Units.val_mul, Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val,
                Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero]
      change Jσ ^ (Finset.univ.sup rσ - 1) = 0 at hJ0
      rw [hi₀] at hJ0
      exact jordanNormalMatrix_zero_pow_ne_zero rσ hsum_σ i₀ (hrσ i₀) hJ0
    have hM_core : (↑uL⁻¹ : Matrix (Fin n) (Fin n) K) * E =
        (uQ : Matrix (Fin n) (Fin n) K) *
          (fromBlocks (↑uB₁⁻¹ : Matrix (Fin nf) (Fin nf) K) 0 0 N).reindex
            (finSumFinEquiv.trans (finCongr hdim)) (finSumFinEquiv.trans (finCongr hdim)) *
          (↑uQ⁻¹ : Matrix (Fin n) (Fin n) K) := by
      simpa only [blockDiag2_def] using hM_conj
    exact drazinIndex_of_coreNilpotent (finSumFinEquiv.trans (finCongr hdim)) uQ uB₁⁻¹ hk_pos
      hN_pow hN_pred hM_core

private lemma drazinIndex_map_injective {n : Type*} [Fintype n] [DecidableEq n]
    {K L : Type*} [Field K] [Field L] (φ : K →+* L) (A : Matrix n n K) :
    drazinIndex (A.map φ) = drazinIndex A := by
  let Φ := RingHom.mapMatrix (m := n) φ
  by_cases hu : IsUnit A
  · rw [(drazinIndex_eq_zero_iff_isUnit_of_field A).mpr hu,
      (drazinIndex_eq_zero_iff_isUnit_of_field (A.map φ)).mpr (hu.map Φ)]
  · obtain ⟨r, s, e, U, C, N, hk_pos, hN_pow, hN_pred, hA, -⟩ :=
      exists_coreNilpotent_decomposition_of_not_isUnit hu
    let U' : (Matrix n n L)ˣ := Units.map Φ.toMonoidHom U
    let C' : (Matrix (Fin r) (Fin r) L)ˣ := Units.map (RingHom.mapMatrix φ).toMonoidHom C
    have hN'_pow : (N.map φ) ^ drazinIndex A = 0 := by
      change (RingHom.mapMatrix φ N) ^ drazinIndex A = 0
      rw [← map_pow, hN_pow, map_zero]
    have hN'_pred : (N.map φ) ^ (drazinIndex A - 1) ≠ 0 := by
      change (RingHom.mapMatrix φ N) ^ (drazinIndex A - 1) ≠ 0
      rw [← map_pow]
      intro h0
      apply hN_pred
      ext i j
      have hij := congr_fun (congr_fun h0 i) j
      simpa using φ.injective (by simpa using hij)
    have hA' : A.map φ = (U' : Matrix n n L) *
        (fromBlocks (C' : Matrix (Fin r) (Fin r) L) 0 0 (N.map φ)).reindex e e *
        (↑U'⁻¹ : Matrix n n L) := by
      have hC' : (C' : Matrix (Fin r) (Fin r) L) = (C : Matrix (Fin r) (Fin r) K).map φ := rfl
      have hU' : (U' : Matrix n n L) = Φ U := rfl
      have hU'inv : (↑U'⁻¹ : Matrix n n L) = Φ ↑U⁻¹ := rfl
      have hfb : (fromBlocks (C' : Matrix (Fin r) (Fin r) L) (0 : Matrix (Fin r) (Fin s) L)
          (0 : Matrix (Fin s) (Fin r) L) (N.map φ)).reindex e e =
          Φ ((fromBlocks C.val 0 0 N).reindex e e) := by
        ext i j
        simp only [reindex_apply, submatrix_apply, Φ, RingHom.mapMatrix_apply, map_apply, hC']
        rcases e.symm i with i₁ | i₂ <;> rcases e.symm j with j₁ | j₂ <;> simp
      rw [hU', hU'inv, hfb, ← map_mul, ← map_mul, ← hA]; rfl
    exact drazinIndex_of_coreNilpotent e U' C' hk_pos hN'_pow hN'_pred hA'

private def unitaryConjEquiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {K : Type*} [RCLike K]
    (V : Matrix m n K) (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) :
    Matrix n n K ≃+* Matrix m m K where
  toFun A := V * A * Vᴴ
  invFun B := Vᴴ * B * V
  left_inv A := by
    calc Vᴴ * (V * A * Vᴴ) * V
        = (Vᴴ * V) * A * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    calc V * (Vᴴ * B * V) * Vᴴ
        = (V * Vᴴ) * B * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  map_mul' A B := by
    calc V * (A * B) * Vᴴ
        = V * (A * (1 * B)) * Vᴴ := by rw [Matrix.one_mul]
      _ = V * (A * ((Vᴴ * V) * B)) * Vᴴ := by rw [h1]
      _ = (V * A * Vᴴ) * (V * B * Vᴴ) := by simp only [Matrix.mul_assoc]
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]

private def ofLinearFun {n : Type*} [DecidableEq n] {K : Type*} [CommRing K]
    (f : (n → K) →ₗ[K] (n → K)) : Matrix n n K :=
  Matrix.of fun i j ↦ f (Pi.single j 1) i

private lemma ofLinearFun_mulVec {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    (f : (n → K) →ₗ[K] (n → K)) (v : n → K) :
    ofLinearFun f *ᵥ v = f v := by
  ext i
  calc (ofLinearFun f *ᵥ v) i
      = ∑ j : n, f (Pi.single j 1) i * v j := rfl
    _ = ∑ j : n, (v j • f (Pi.single j 1)) i :=
        Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    _ = (∑ j : n, f (v j • Pi.single j 1)) i := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ (congr_fun (map_smul f (v j) _) i).symm
    _ = f (∑ j : n, v j • Pi.single j (1 : K)) i := by rw [← map_sum]
    _ = f v i := by rw [← pi_eq_sum_univ' v]

private lemma eq_of_mulVec_eq {n : Type*} [Fintype n] {K : Type*} [CommRing K]
    {A B : Matrix n n K} (h : ∀ v : n → K, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  have hij := congr_fun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hij

private lemma isRegularSquarePencil_of_isUnit_pencil (sys : DHDAESystem I 𝕜)
    {lam : 𝕜} (hlam : IsUnit (sys.pencil lam)) :
    let e := (Fintype.equivFin I).symm
    let φ := rcLikeToComplex 𝕜
    IsRegularSquarePencil ((sys.E.submatrix e e).map φ)
      (((sys.J - sys.R).submatrix e e).map φ) := by
  dsimp only
  rw [Matrix.isRegularSquarePencil_iff]
  intro hzero
  let e := (Fintype.equivFin I).symm
  let φ := rcLikeToComplex 𝕜
  let Eℂ := (sys.E.submatrix e e).map φ
  let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
  let ev : ℂ[X] →+* ℂ := Polynomial.evalRingHom (φ lam)
  have hdet0 : ((Polynomial.X : ℂ[X]) • Eℂ.map Polynomial.C - Aℂ.map Polynomial.C).det = 0 :=
    hzero
  have heval : (ev.mapMatrix
      ((Polynomial.X : ℂ[X]) • Eℂ.map Polynomial.C - Aℂ.map Polynomial.C)).det = 0 := by
    rw [← RingHom.map_det ev _, hdet0, map_zero]
  have hmat : ev.mapMatrix
      ((Polynomial.X : ℂ[X]) • Eℂ.map Polynomial.C - Aℂ.map Polynomial.C) =
      ((sys.pencil lam).submatrix e e).map φ := by
    ext i j
    simp only [ev, Eℂ, Aℂ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Matrix.submatrix_apply,
      DHDAESystem.pencil_apply, map_sub, map_mul]
  rw [hmat] at heval
  have hu : IsUnit (((sys.pencil lam).submatrix e e).map φ) := by
    have hsub : IsUnit ((sys.pencil lam).submatrix e e) := by
      rw [Matrix.isUnit_iff_isUnit_det] at hlam ⊢
      simpa using hlam
    exact hsub.map (RingHom.mapMatrix φ)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero heval

private lemma isRegularSquarePencil_iff_isRegular (sys : DHDAESystem I 𝕜) :
    let e := (Fintype.equivFin I).symm
    let φ := rcLikeToComplex 𝕜
    IsRegularSquarePencil ((sys.E.submatrix e e).map φ)
      (((sys.J - sys.R).submatrix e e).map φ) ↔ sys.IsRegular := by
  intro e φ
  refine ⟨fun hregℂ ↦ ?_, fun hreg ↦ ?_⟩
  · rw [sys.isRegular_iff_ker_eq_bot]
    intro x hE hJ hR
    let Eℂ := (sys.E.submatrix e e).map φ
    let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
    let y : Fin (Fintype.card I) → ℂ[X] := fun i ↦ Polynomial.C (φ (x (e i)))
    have hy : ((Polynomial.X : ℂ[X]) • Eℂ.map Polynomial.C - Aℂ.map Polynomial.C) *ᵥ y = 0 := by
      rw [sub_mulVec, smul_mulVec]
      have hEy : (Eℂ.map Polynomial.C) *ᵥ y = 0 := by
        funext i
        have hxi := congr_arg (fun z ↦ Polynomial.C (φ z)) (congr_fun hE (e i))
        simp only [Matrix.mulVec, dotProduct] at hxi
        rw [← e.sum_comp] at hxi
        simpa [Matrix.mulVec, dotProduct, Eℂ, y, map_sum, map_mul] using hxi
      have hAy : (Aℂ.map Polynomial.C) *ᵥ y = 0 := by
        funext i
        have hJR : (sys.J - sys.R) *ᵥ x = 0 := by rw [sub_mulVec, hJ, hR, sub_self]
        have hxi := congr_arg (fun z ↦ Polynomial.C (φ z)) (congr_fun hJR (e i))
        simp only [Matrix.mulVec, dotProduct] at hxi
        rw [← e.sum_comp] at hxi
        simpa [Matrix.mulVec, dotProduct, Aℂ, y, map_sum, map_mul] using hxi
      rw [hEy, hAy, smul_zero, sub_self]
    have hy0 :=
      Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.isRegularSquarePencil_iff _ _).mp hregℂ) hy
    ext k
    have hyk := congr_fun hy0 (e.symm k)
    simp only [y, Pi.zero_apply, Equiv.apply_symm_apply, map_eq_zero] at hyk
    exact hyk
  · obtain ⟨lam, hlam⟩ := sys.isRegular_iff.mp hreg
    exact isRegularSquarePencil_of_isUnit_pencil sys hlam

private structure WeierstrassFormWitness {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℂ) where
  nf : ℕ
  nσ : ℕ
  pf : ℕ
  pσ : ℕ
  rf : Fin pf → ℕ
  μf : Fin pf → ℂ
  rσ : Fin pσ → ℕ
  hsum_f : ∑ i, rf i = nf
  hsum_σ : ∑ i, rσ i = nσ
  hdim : nf + nσ = n
  P : Matrix (Fin n) (Fin n) ℂ
  Q : Matrix (Fin n) (Fin n) ℂ
  hrf : ∀ i, 0 < rf i
  hrσ : ∀ i, 0 < rσ i
  hP : IsUnit P
  hQ : IsUnit Q
  hE : P * E * Q = blockDiag2 hdim hdim (1 : Matrix (Fin nf) (Fin nf) ℂ)
    (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
  hA : P * A * Q = blockDiag2 hdim hdim (jordanNormalMatrix rf μf hsum_f)
    (1 : Matrix (Fin nσ) (Fin nσ) ℂ)

private lemma exists_weierstrassFormWitness {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℂ)
    (hreg : IsRegularSquarePencil E A) : Nonempty (WeierstrassFormWitness E A) := by
  obtain ⟨nf, nσ, pf, pσ, rf, μf, rσ, hsum_f, hsum_σ, hdim, P, Q, hrf, hrσ, hP, hQ, hE, hA⟩ :=
    Matrix.exists_weierstrassCanonicalForm E A hreg
  exact ⟨⟨nf, nσ, pf, pσ, rf, μf, rσ, hsum_f, hsum_σ, hdim, P, Q, hrf, hrσ, hP, hQ, hE, hA⟩⟩

/-- Size of the largest Jordan block associated with the eigenvalue `∞` in a Weierstrass
canonical form of a regular complex square pencil `(E, A)`. -/
noncomputable def weierstrassInfIndex {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℂ)
    (hreg : IsRegularSquarePencil E A) : ℕ :=
  Finset.univ.sup (Classical.choice (exists_weierstrassFormWitness E A hreg)).rσ

/-- **Differentiation index** of `sys : DHDAESystem I 𝕜` (`glms.tex`, lines 242--248): for a
regular pencil `λ E - (J - R)`, the size of the largest Jordan block associated with the eigenvalue
`∞` in its Weierstrass canonical form (embedded into `ℂ` and reindexed to `Fin (Fintype.card I)`);
for an irregular pencil (`n₅ > 0`), `⊤`. -/
noncomputable def diffIndex (sys : DHDAESystem I 𝕜) : WithTop ℕ := by
  classical
  let e := (Fintype.equivFin I).symm
  let φ := rcLikeToComplex 𝕜
  let Eℂ := (sys.E.submatrix e e).map φ
  let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
  exact if hreg : IsRegularSquarePencil Eℂ Aℂ then
    ((weierstrassInfIndex Eℂ Aℂ hreg : ℕ) : WithTop ℕ) else ⊤

/-- Definitional formula for `DHDAESystem.diffIndex`. -/
theorem diffIndex_def (sys : DHDAESystem I 𝕜) :
    sys.diffIndex =
      let e := (Fintype.equivFin I).symm
      let φ := rcLikeToComplex 𝕜
      let Eℂ := (sys.E.submatrix e e).map φ
      let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
      @dite (WithTop ℕ) (IsRegularSquarePencil Eℂ Aℂ) (Classical.propDecidable _)
        (fun hreg ↦ ((weierstrassInfIndex Eℂ Aℂ hreg : ℕ) : WithTop ℕ)) (fun _ ↦ ⊤) := by
  rfl

/-- `sys.diffIndex = ⊤` iff `¬ sys.IsRegular`. -/
theorem diffIndex_eq_top_iff_not_isRegular (sys : DHDAESystem I 𝕜) :
    sys.diffIndex = ⊤ ↔ ¬ sys.IsRegular := by
  classical
  let e := (Fintype.equivFin I).symm
  let φ := rcLikeToComplex 𝕜
  let Eℂ := (sys.E.submatrix e e).map φ
  let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
  have hiff : IsRegularSquarePencil Eℂ Aℂ ↔ sys.IsRegular :=
    sys.isRegularSquarePencil_iff_isRegular
  change (if hreg : IsRegularSquarePencil Eℂ Aℂ then
    ((weierstrassInfIndex Eℂ Aℂ hreg : ℕ) : WithTop ℕ) else ⊤) = ⊤ ↔ ¬ sys.IsRegular
  rw [← hiff]
  split_ifs with hreg <;> simp [hreg]

/-- `sys.diffIndex ≠ ⊤` iff `sys.IsRegular`. -/
theorem diffIndex_ne_top_iff_isRegular (sys : DHDAESystem I 𝕜) :
    sys.diffIndex ≠ ⊤ ↔ sys.IsRegular := by
  rw [ne_eq, sys.diffIndex_eq_top_iff_not_isRegular, not_not]

private lemma drazinIndex_pencil_inv_mul_complex (sys : DHDAESystem I 𝕜) {lam : 𝕜}
    (hlam : IsUnit (sys.pencil lam)) :
    let e := (Fintype.equivFin I).symm
    let φ := rcLikeToComplex 𝕜
    let Eℂ := (sys.E.submatrix e e).map φ
    let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
    drazinIndex ((φ lam • Eℂ - Aℂ)⁻¹ * Eℂ) = drazinIndex ((sys.pencil lam)⁻¹ * sys.E) := by
  intro e φ Eℂ Aℂ
  let Ψ : Matrix I I 𝕜 →+* Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ :=
    (RingHom.mapMatrix φ).comp (Matrix.reindexRingEquiv 𝕜 e.symm).toRingHom
  have hΨ_apply : ∀ M : Matrix I I 𝕜, Ψ M = (M.submatrix e e).map φ := fun M ↦ by
    ext i j; simp [Ψ]
  have hmat1 : φ lam • Eℂ - Aℂ = Ψ (sys.pencil lam) := by
    rw [hΨ_apply]
    ext i j; simp [Eℂ, Aℂ, DHDAESystem.pencil_def, map_sub, map_mul]
  rcases hlam with ⟨uL, huL⟩
  have hL_inv : (sys.pencil lam)⁻¹ = ↑uL⁻¹ := by
    rw [← huL]; exact Matrix.inv_eq_left_inv uL.inv_mul
  have hinv1 : (φ lam • Eℂ - Aℂ)⁻¹ = Ψ ↑uL⁻¹ := by
    rw [hmat1, ← huL]
    refine Matrix.inv_eq_left_inv ?_
    change Ψ ↑uL⁻¹ * Ψ ↑uL = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hEℂ : Eℂ = Ψ sys.E := (hΨ_apply sys.E).symm
  rw [hinv1, hEℂ, ← map_mul, ← hL_inv, hΨ_apply, drazinIndex_map_injective,
    drazinIndex_submatrix_equiv]

/-- **Drazin-index characterization**: for any `lam : 𝕜` with `IsUnit (sys.pencil lam)`,
`sys.diffIndex` equals the Drazin index of `(sys.pencil lam)⁻¹ * sys.E`. -/
theorem diffIndex_eq_drazinIndex (sys : DHDAESystem I 𝕜)
    {lam : 𝕜} (hlam : IsUnit (sys.pencil lam)) :
    sys.diffIndex = (drazinIndex ((sys.pencil lam)⁻¹ * sys.E) : ℕ) := by
  classical
  let e := (Fintype.equivFin I).symm
  let φ := rcLikeToComplex 𝕜
  let Eℂ := (sys.E.submatrix e e).map φ
  let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
  have hreg : IsRegularSquarePencil Eℂ Aℂ :=
    isRegularSquarePencil_of_isUnit_pencil sys hlam
  have hdiff : sys.diffIndex = ((weierstrassInfIndex Eℂ Aℂ hreg : ℕ) : WithTop ℕ) := by
    change (if h : IsRegularSquarePencil Eℂ Aℂ then
      ((weierstrassInfIndex Eℂ Aℂ h : ℕ) : WithTop ℕ) else ⊤) = _
    split_ifs; rfl
  rw [hdiff]
  congr 1
  have hlamℂ : IsUnit (φ lam • Eℂ - Aℂ) := by
    have hmat : φ lam • Eℂ - Aℂ = ((sys.pencil lam).submatrix e e).map φ := by
      ext i j; simp [Eℂ, Aℂ, DHDAESystem.pencil_def, map_sub, map_mul]
    rw [hmat]
    have hsub : IsUnit ((sys.pencil lam).submatrix e e) := by
      rw [Matrix.isUnit_iff_isUnit_det] at hlam ⊢
      simpa using hlam
    exact hsub.map (RingHom.mapMatrix φ)
  have hweier : weierstrassInfIndex Eℂ Aℂ hreg =
      drazinIndex ((φ lam • Eℂ - Aℂ)⁻¹ * Eℂ) := by
    let w := Classical.choice (exists_weierstrassFormWitness Eℂ Aℂ hreg)
    exact (drazinIndex_of_weierstrassCanonicalForm w.hrσ w.hP w.hQ w.hE w.hA hlamℂ).symm
  rw [hweier, drazinIndex_pencil_inv_mul_complex sys hlam]

/-- **Invariance of the largest Jordan block at `∞`**: for any Weierstrass canonical form of the
complexified reindexed pencil `(Eℂ, Aℂ)` of a regular system `sys`, `sys.diffIndex` equals
`Finset.univ.sup rσ`. -/
theorem diffIndex_eq_sup_of_weierstrassCanonicalForm (sys : DHDAESystem I 𝕜) (hreg : sys.IsRegular)
    {nf nσ pf pσ : ℕ} {rf : Fin pf → ℕ} {μf : Fin pf → ℂ} {rσ : Fin pσ → ℕ}
    {hsum_f : ∑ i, rf i = nf} {hsum_σ : ∑ i, rσ i = nσ}
    {hdim : nf + nσ = Fintype.card I}
    {P Q : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ}
    (hrσ : ∀ i, 0 < rσ i) (hP : IsUnit P) (hQ : IsUnit Q)
    (hE : P * ((sys.E.submatrix (Fintype.equivFin I).symm (Fintype.equivFin I).symm).map
        (rcLikeToComplex 𝕜)) * Q =
      blockDiag2 hdim hdim (1 : Matrix (Fin nf) (Fin nf) ℂ)
        (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ))
    (hA : P * (((sys.J - sys.R).submatrix (Fintype.equivFin I).symm
        (Fintype.equivFin I).symm).map (rcLikeToComplex 𝕜)) * Q =
      blockDiag2 hdim hdim (jordanNormalMatrix rf μf hsum_f)
        (1 : Matrix (Fin nσ) (Fin nσ) ℂ)) :
    sys.diffIndex = (Finset.univ.sup rσ : ℕ) := by
  have h1 : IsUnit (sys.pencil (1 : 𝕜)) := sys.isUnit_pencil_of_isRegular hreg (by simp)
  rw [sys.diffIndex_eq_drazinIndex h1]
  congr 1
  let e := (Fintype.equivFin I).symm
  let φ := rcLikeToComplex 𝕜
  let Eℂ := (sys.E.submatrix e e).map φ
  let Aℂ := ((sys.J - sys.R).submatrix e e).map φ
  have h1ℂ : IsUnit (φ 1 • Eℂ - Aℂ) := by
    have hmat : φ 1 • Eℂ - Aℂ = ((sys.pencil 1).submatrix e e).map φ := by
      ext i j; simp [Eℂ, Aℂ, DHDAESystem.pencil_def, map_sub]
    rw [hmat]
    have hsub : IsUnit ((sys.pencil (1 : 𝕜)).submatrix e e) := by
      rw [Matrix.isUnit_iff_isUnit_det] at h1 ⊢
      simpa using h1
    exact hsub.map (RingHom.mapMatrix φ)
  have hweier := drazinIndex_of_weierstrassCanonicalForm hrσ hP hQ hE hA h1ℂ
  rw [← hweier, drazinIndex_pencil_inv_mul_complex sys h1]

private theorem drazinIndex_staircase (sys : DHDAESystem I 𝕜)
    (st : sys.StaircaseForm) (hn₅ : st.n₅ = 0) :
    drazinIndex ((sys.pencil 1)⁻¹ * sys.E) =
      if 0 < st.n₁ then 2 else if 0 < st.n₃ then 1 else 0 := by
  have hreg : sys.IsRegular := st.isRegular_iff_n₅_eq_zero.mpr hn₅
  obtain ⟨uL, huL⟩ := sys.isUnit_pencil_of_isRegular hreg (by simp : (0 : ℝ) < RCLike.re (1 : 𝕜))
  let N₀ := StaircaseIdx st.n₁ st.n₂ st.n₃ st.n₄ st.n₅
  let P : Matrix N₀ N₀ 𝕜 := st.flowMatrix - st.driftMatrix
  let M : Matrix N₀ N₀ 𝕜 := P⁻¹ * st.flowMatrix
  let U : Matrix I I 𝕜 := uL
  let Uinv : Matrix I I 𝕜 := ↑uL⁻¹
  have hP_eq : P = st.Vᴴ * sys.pencil 1 * st.V := by
    rw [DHDAESystem.pencil_def, one_smul, Matrix.mul_sub, Matrix.sub_mul,
      st.conj_E, st.conj_drift, ← st.flowMatrix_def, ← st.driftMatrix_def]
  have hP_inv_eq : st.Vᴴ * Uinv * st.V * P = 1 ∧ P * (st.Vᴴ * Uinv * st.V) = 1 := by
    rw [hP_eq, ← huL]
    constructor
    · calc st.Vᴴ * Uinv * st.V * (st.Vᴴ * U * st.V)
          = st.Vᴴ * Uinv * (st.V * st.Vᴴ) * U * st.V := by simp only [Matrix.mul_assoc]
        _ = st.Vᴴ * (Uinv * U) * st.V := by
            rw [st.V_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [show Uinv * U = 1 from uL.inv_mul, Matrix.mul_one, st.conjTranspose_mul_V]
    · calc st.Vᴴ * U * st.V * (st.Vᴴ * Uinv * st.V)
          = st.Vᴴ * U * (st.V * st.Vᴴ) * Uinv * st.V := by simp only [Matrix.mul_assoc]
        _ = st.Vᴴ * (U * Uinv) * st.V := by
            rw [st.V_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [show U * Uinv = 1 from uL.val_inv, Matrix.mul_one, st.conjTranspose_mul_V]
  let uP : (Matrix N₀ N₀ 𝕜)ˣ := ⟨P, st.Vᴴ * Uinv * st.V, hP_inv_eq.2, hP_inv_eq.1⟩
  have hP_inv : P⁻¹ = st.Vᴴ * Uinv * st.V := Matrix.inv_eq_left_inv hP_inv_eq.1
  have hL_inv : (sys.pencil 1)⁻¹ = Uinv := by
    rw [← huL]; exact Matrix.inv_eq_left_inv uL.inv_mul
  have hconj_M : (unitaryConjEquiv st.V st.conjTranspose_mul_V st.V_mul_conjTranspose) M =
      (sys.pencil 1)⁻¹ * sys.E := by
    change st.V * (P⁻¹ * st.flowMatrix) * st.Vᴴ = (sys.pencil 1)⁻¹ * sys.E
    rw [hP_inv, hL_inv, st.flowMatrix_def, ← st.conj_E]
    calc st.V * (st.Vᴴ * Uinv * st.V * (st.Vᴴ * sys.E * st.V)) * st.Vᴴ
        = (st.V * st.Vᴴ) * Uinv * (st.V * st.Vᴴ) * sys.E * (st.V * st.Vᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Uinv * sys.E := by
          rw [st.V_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  rw [← hconj_M, RingEquiv.drazinIndex_apply]
  have hflow_ker : ∀ w : N₀ → 𝕜,
      st.flowMatrix *ᵥ w = 0 → staircaseProj₁ w = 0 ∧ staircaseProj₂ w = 0 := fun w hw ↦ by
    rw [← staircaseVec_proj w, st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec,
      staircaseVec_eq_zero_iff] at hw
    have hsum : Matrix.fromBlocks st.E₁₁ st.E₁₂ st.E₂₁ st.E₂₂ *ᵥ
        Sum.elim (staircaseProj₁ w) (staircaseProj₂ w) = 0 := by
      rw [fromBlocks_mulVec]; ext (i | j) <;> simp [hw.1, hw.2.1]
    have hz := isUnit_iff_forall_mulVec_eq_zero.mp st.posDef_E₁₂.isUnit _ hsum
    exact ⟨funext fun i ↦ congr_fun hz (Sum.inl i), funext fun j ↦ congr_fun hz (Sum.inr j)⟩
  have hPM_mul : P * M = st.flowMatrix := by
    dsimp only [M]
    rw [← Matrix.mul_assoc, hP_inv, hP_inv_eq.2, Matrix.one_mul]
  have hPM_vec : ∀ v : N₀ → 𝕜, P *ᵥ (M *ᵥ v) = st.flowMatrix *ᵥ v := fun v ↦ by
    rw [mulVec_mulVec, hPM_mul]
  have h_zero5 : ∀ x₅ : Fin st.n₅ → 𝕜, x₅ = 0 := fun x₅ ↦
    funext fun i ↦ False.elim (by have := i.isLt; omega)
  have hP_mulVec_sv : ∀ x₁ x₂ x₃ x₄ x₅,
      P *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅ =
        staircaseVec
          ((st.E₁₁ *ᵥ x₁ + st.E₁₂ *ᵥ x₂) -
            ((st.J₁₁ - st.R₁₁) *ᵥ x₁ + (st.J₁₂ - st.R₁₂) *ᵥ x₂ +
              (st.J₁₃ - st.R₁₃) *ᵥ x₃ + st.J₁₄ *ᵥ x₄))
          ((st.E₂₁ *ᵥ x₁ + st.E₂₂ *ᵥ x₂) -
            ((st.J₂₁ - st.R₂₁) *ᵥ x₁ + (st.J₂₂ - st.R₂₂) *ᵥ x₂ +
              (st.J₂₃ - st.R₂₃) *ᵥ x₃))
          (-((st.J₃₁ - st.R₃₁) *ᵥ x₁ + (st.J₃₂ - st.R₃₂) *ᵥ x₂ + (st.J₃₃ - st.R₃₃) *ᵥ x₃))
          (-(st.J₄₁ *ᵥ x₁)) 0 := fun x₁ x₂ x₃ x₄ x₅ ↦ by
    dsimp only [P]
    rw [sub_mulVec, st.flowMatrix_def, st.driftMatrix_def,
      staircaseFlow_mulVec_staircaseVec, staircaseDrift_mulVec_staircaseVec]
    ext (((i₁ | i₂) | i₃) | (i₄ | i₅)) <;> simp [staircaseVec_def]
  have hM_proj1 : ∀ v : N₀ → 𝕜, staircaseProj₁ (M *ᵥ v) = 0 := fun v ↦ by
    have h := congr_arg staircaseProj₄ (hPM_vec v)
    have hL : staircaseProj₄ (P *ᵥ (M *ᵥ v)) = -(st.J₄₁ *ᵥ staircaseProj₁ (M *ᵥ v)) := by
      conv_lhs => rw [← staircaseVec_proj (M *ᵥ v), hP_mulVec_sv]
      simp
    have hR : staircaseProj₄ (st.flowMatrix *ᵥ v) = 0 := by
      conv_lhs => rw [← staircaseVec_proj v, st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec]
      simp
    rw [hL, hR, neg_eq_zero, st.mulVec_J₄₁_eq_zero_iff] at h
    exact h
  have hM_proj5 : ∀ v : N₀ → 𝕜, staircaseProj₅ (M *ᵥ v) = 0 := fun v ↦ h_zero5 _
  let K₃₂ : Matrix (Fin st.n₃) (Fin st.n₂) 𝕜 :=
    -((st.J₃₃ - st.R₃₃)⁻¹ * (st.J₃₂ - st.R₃₂))
  have hM_proj3 : ∀ v : N₀ → 𝕜,
      staircaseProj₃ (M *ᵥ v) = K₃₂ *ᵥ staircaseProj₂ (M *ᵥ v) := fun v ↦ by
    have h := congr_arg staircaseProj₃ (hPM_vec v)
    have hL : staircaseProj₃ (P *ᵥ (M *ᵥ v)) =
        -((st.J₃₂ - st.R₃₂) *ᵥ staircaseProj₂ (M *ᵥ v) +
          (st.J₃₃ - st.R₃₃) *ᵥ staircaseProj₃ (M *ᵥ v)) := by
      conv_lhs => rw [← staircaseVec_proj (M *ᵥ v), hP_mulVec_sv]
      simp [hM_proj1 v]
    have hR : staircaseProj₃ (st.flowMatrix *ᵥ v) = 0 := by
      conv_lhs => rw [← staircaseVec_proj v, st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec]
      simp
    rw [hL, hR, neg_eq_zero, add_eq_zero_iff_eq_neg] at h
    rcases st.isUnit_J₃₃_sub_R₃₃ with ⟨u33, hu33⟩
    have hinv33 : (st.J₃₃ - st.R₃₃)⁻¹ = ↑u33⁻¹ := by
      rw [← hu33]; exact Matrix.inv_eq_left_inv u33.inv_mul
    have hm := congr_arg ((st.J₃₃ - st.R₃₃)⁻¹ *ᵥ ·) h
    rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, hinv33, ← hu33, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_mulVec] at hm
    have hm' := congr_arg (-·) hm
    simpa [K₃₂, neg_mulVec, ← hinv33] using hm'.symm
  have hM_ig : ∀ x₁ x₂ x₃ x₄ x₅,
      M *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅ = M *ᵥ staircaseVec x₁ x₂ 0 0 0 := by
    intro x₁ x₂ x₃ x₄ x₅
    have h1 : P *ᵥ (M *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅) =
        P *ᵥ (M *ᵥ staircaseVec x₁ x₂ 0 0 0) := by
      rw [hPM_vec, hPM_vec, st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec,
        staircaseFlow_mulVec_staircaseVec]
    let uPinv : Matrix N₀ N₀ 𝕜 := ↑uP⁻¹
    have h2 := congr_arg (uPinv *ᵥ ·) h1
    rw [mulVec_mulVec (M *ᵥ staircaseVec x₁ x₂ x₃ x₄ x₅) uPinv P,
      mulVec_mulVec (M *ᵥ staircaseVec x₁ x₂ 0 0 0) uPinv P,
      show uPinv * P = 1 from uP.inv_val, one_mulVec, one_mulVec] at h2
    exact h2
  have sv_add : ∀ (a₁ b₁ : Fin st.n₁ → 𝕜) (a₂ b₂ : Fin st.n₂ → 𝕜) (a₃ b₃ : Fin st.n₃ → 𝕜)
      (a₄ b₄ : Fin st.n₄ → 𝕜) (a₅ b₅ : Fin st.n₅ → 𝕜),
      staircaseVec a₁ a₂ a₃ a₄ a₅ + staircaseVec b₁ b₂ b₃ b₄ b₅ =
        staircaseVec (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) (a₅ + b₅) := by
    intros; ext (((i | i) | i) | (i | i)) <;> simp [staircaseVec_def]
  have sv_smul : ∀ (c : 𝕜) (a₁ : Fin st.n₁ → 𝕜) (a₂ : Fin st.n₂ → 𝕜) (a₃ : Fin st.n₃ → 𝕜)
      (a₄ : Fin st.n₄ → 𝕜) (a₅ : Fin st.n₅ → 𝕜),
      c • staircaseVec a₁ a₂ a₃ a₄ a₅ =
        staircaseVec (c • a₁) (c • a₂) (c • a₃) (c • a₄) (c • a₅) := by
    intros; ext (((i | i) | i) | (i | i)) <;> simp [staircaseVec_def]
  have staircaseProj₁_add : ∀ u v : N₀ → 𝕜,
      staircaseProj₁ (u + v) = staircaseProj₁ u + staircaseProj₁ v := fun u v ↦ by
    conv_lhs => rw [← staircaseVec_proj u, ← staircaseVec_proj v, sv_add]
    exact staircaseProj₁_vec _ _ _ _ _
  have staircaseProj₁_smul : ∀ (c : 𝕜) (u : N₀ → 𝕜),
      staircaseProj₁ (c • u) = c • staircaseProj₁ u := fun c u ↦ by
    conv_lhs => rw [← staircaseVec_proj u, sv_smul]
    exact staircaseProj₁_vec _ _ _ _ _
  have staircaseProj₂_add : ∀ u v : N₀ → 𝕜,
      staircaseProj₂ (u + v) = staircaseProj₂ u + staircaseProj₂ v := fun u v ↦ by
    conv_lhs => rw [← staircaseVec_proj u, ← staircaseVec_proj v, sv_add]
    exact staircaseProj₂_vec _ _ _ _ _
  have staircaseProj₂_smul : ∀ (c : 𝕜) (u : N₀ → 𝕜),
      staircaseProj₂ (c • u) = c • staircaseProj₂ u := fun c u ↦ by
    conv_lhs => rw [← staircaseVec_proj u, sv_smul]
    exact staircaseProj₂_vec _ _ _ _ _
  let proj₁LM : (N₀ → 𝕜) →ₗ[𝕜] (Fin st.n₁ → 𝕜) :=
    { toFun := staircaseProj₁
      map_add' := staircaseProj₁_add
      map_smul' := staircaseProj₁_smul }
  let proj₂LM : (N₀ → 𝕜) →ₗ[𝕜] (Fin st.n₂ → 𝕜) :=
    { toFun := staircaseProj₂
      map_add' := fun u v ↦ by
        conv_lhs => rw [← staircaseVec_proj u, ← staircaseVec_proj v, sv_add]
        exact staircaseProj₂_vec _ _ _ _ _
      map_smul' := fun c u ↦ by
        conv_lhs => rw [← staircaseVec_proj u, sv_smul]
        exact staircaseProj₂_vec _ _ _ _ _ }
  let proj₄LM : (N₀ → 𝕜) →ₗ[𝕜] (Fin st.n₄ → 𝕜) :=
    { toFun := staircaseProj₄
      map_add' := fun u v ↦ by
        conv_lhs => rw [← staircaseVec_proj u, ← staircaseVec_proj v, sv_add]
        exact staircaseProj₄_vec _ _ _ _ _
      map_smul' := fun c u ↦ by
        conv_lhs => rw [← staircaseVec_proj u, sv_smul]
        exact staircaseProj₄_vec _ _ _ _ _ }
  let sv₁LM : (Fin st.n₁ → 𝕜) →ₗ[𝕜] (N₀ → 𝕜) :=
    { toFun := fun x₁ ↦ staircaseVec x₁ 0 0 0 0
      map_add' := fun x y ↦ by rw [sv_add]; simp
      map_smul' := fun c x ↦ by rw [sv_smul]; simp }
  let sv₂LM : (Fin st.n₂ → 𝕜) →ₗ[𝕜] (N₀ → 𝕜) :=
    { toFun := fun x₂ ↦ staircaseVec 0 x₂ 0 0 0
      map_add' := fun x y ↦ by rw [sv_add]; simp
      map_smul' := fun c x ↦ by rw [sv_smul]; simp }
  let L_B₁ : (Fin st.n₁ → 𝕜) →ₗ[𝕜] (Fin st.n₂ → 𝕜) :=
    proj₂LM.comp (M.mulVecLin.comp sv₁LM)
  let L_B₂ : (Fin st.n₂ → 𝕜) →ₗ[𝕜] (Fin st.n₂ → 𝕜) :=
    proj₂LM.comp (M.mulVecLin.comp sv₂LM)
  let L_C₂ : (Fin st.n₂ → 𝕜) →ₗ[𝕜] (Fin st.n₄ → 𝕜) :=
    proj₄LM.comp (M.mulVecLin.comp sv₂LM)
  let B₂ : Matrix (Fin st.n₂) (Fin st.n₂) 𝕜 := ofLinearFun L_B₂
  have hB₂_unit : IsUnit B₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨x₂, hx₂_ne, hx₂⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [ofLinearFun_mulVec] at hx₂
    let w := M *ᵥ staircaseVec 0 x₂ 0 0 0
    have hw1 : staircaseProj₁ w = 0 := hM_proj1 _
    have hw2 : staircaseProj₂ w = 0 := hx₂
    have hw3 : staircaseProj₃ w = 0 := by rw [hM_proj3, hw2, mulVec_zero]
    have h2 := congr_arg staircaseProj₂ (hPM_vec (staircaseVec 0 x₂ 0 0 0))
    have hL : staircaseProj₂ (P *ᵥ w) = 0 := by
      conv_lhs => rw [← staircaseVec_proj w, hP_mulVec_sv]
      simp [hw1, hw2, hw3]
    have hR : staircaseProj₂ (st.flowMatrix *ᵥ staircaseVec 0 x₂ 0 0 0) = st.E₂₂ *ᵥ x₂ := by
      rw [st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec]; simp
    rw [hL, hR] at h2
    exact hx₂_ne (Matrix.eq_zero_of_mulVec_eq_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp st.posDef_E₂₂.isUnit).ne_zero h2.symm)
  rcases hB₂_unit with ⟨uB₂, huB₂⟩
  let B₂inv : Matrix (Fin st.n₂) (Fin st.n₂) 𝕜 := ↑uB₂⁻¹
  have hB₂_mul_inv : ∀ x₂, B₂ *ᵥ (B₂inv *ᵥ x₂) = x₂ := fun x₂ ↦ by
    rw [mulVec_mulVec, ← huB₂, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hB₂_inv_mul : ∀ x₂, B₂inv *ᵥ (B₂ *ᵥ x₂) = x₂ := fun x₂ ↦ by
    rw [mulVec_mulVec, ← huB₂, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hM_proj2 : ∀ v : N₀ → 𝕜,
      staircaseProj₂ (M *ᵥ v) = L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v := fun v ↦ by
    have hsv : staircaseVec (staircaseProj₁ v) (staircaseProj₂ v) 0 0 0 =
        sv₁LM (staircaseProj₁ v) + sv₂LM (staircaseProj₂ v) := by
      change staircaseVec _ _ 0 0 0 = staircaseVec _ 0 0 0 0 + staircaseVec 0 _ 0 0 0
      rw [sv_add]; simp
    calc staircaseProj₂ (M *ᵥ v)
        = staircaseProj₂ (M *ᵥ staircaseVec (staircaseProj₁ v) (staircaseProj₂ v) 0 0 0) := by
          conv_lhs => rw [← staircaseVec_proj v, hM_ig]
      _ = proj₂LM (M *ᵥ sv₁LM (staircaseProj₁ v) + M *ᵥ sv₂LM (staircaseProj₂ v)) := by
          rw [hsv, mulVec_add]; rfl
      _ = L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v := by
          rw [proj₂LM.map_add, ofLinearFun_mulVec]; rfl
  have hM_of_proj1_zero : ∀ {y : N₀ → 𝕜}, staircaseProj₁ y = 0 →
      M *ᵥ y = staircaseVec 0 (B₂ *ᵥ staircaseProj₂ y)
        (K₃₂ *ᵥ (B₂ *ᵥ staircaseProj₂ y)) (L_C₂ (staircaseProj₂ y)) 0 := by
    intro y hy1
    have h1 : M *ᵥ y = M *ᵥ staircaseVec 0 (staircaseProj₂ y) 0 0 0 := by
      conv_lhs => rw [← staircaseVec_proj y, hy1, hM_ig]
    have h2 : staircaseProj₂ (M *ᵥ y) = B₂ *ᵥ staircaseProj₂ y := by
      rw [hM_proj2 y, hy1, map_zero, zero_add]
    have h4 : staircaseProj₄ (M *ᵥ y) = L_C₂ (staircaseProj₂ y) := by
      rw [h1]; rfl
    conv_lhs =>
      rw [← staircaseVec_proj (M *ᵥ y), hM_proj1 y, h2, hM_proj3 y, h2, h4, hM_proj5 y]
  by_cases hn1 : 0 < st.n₁
  · simp only [hn1, ↓reduceIte]
    let X_LM : (N₀ → 𝕜) →ₗ[𝕜] (N₀ → 𝕜) :=
      { toFun := fun v ↦
          let z₂ := B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v)
          staircaseVec 0 z₂ (K₃₂ *ᵥ z₂) (L_C₂ (B₂inv *ᵥ z₂)) 0
        map_add' := fun u v ↦ by
          dsimp only
          have hz : B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ (u + v)) + staircaseProj₂ (u + v)) =
              (B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ u) + staircaseProj₂ u)) +
              (B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v)) := by
            simp only [staircaseProj₁_add, staircaseProj₂_add, map_add, mulVec_add]
            abel
          rw [hz]
          simp only [mulVec_add, map_add, sv_add, add_zero]
        map_smul' := fun c u ↦ by
          dsimp only
          have hz : B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ (c • u)) + staircaseProj₂ (c • u)) =
              c • (B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ u) + staircaseProj₂ u)) := by
            rw [staircaseProj₁_smul, staircaseProj₂_smul, map_smul, mulVec_smul, ← smul_add,
              mulVec_smul]
          rw [hz]
          simp only [mulVec_smul, map_smul]
          change _ = c • staircaseVec _ _ _ _ _
          simp only [sv_smul, smul_zero] }
    let X := ofLinearFun X_LM
    have hX_mul : ∀ v, X *ᵥ v = X_LM v := fun v ↦ ofLinearFun_mulVec X_LM v
    have hMX_comm : M * X = X * M := by
      refine eq_of_mulVec_eq fun v ↦ ?_
      rw [← mulVec_mulVec v M X, ← mulVec_mulVec v X M, hX_mul, hX_mul]
      have hX1 : staircaseProj₁ (X_LM v) = 0 := by simp [X_LM]
      have hX2 : staircaseProj₂ (X_LM v) =
          B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v) := by simp [X_LM]
      rw [hM_of_proj1_zero hX1, hX2, hB₂_mul_inv]
      have hM2 : staircaseProj₂ (M *ᵥ v) = L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v :=
        hM_proj2 v
      have hz' : B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ (M *ᵥ v)) + staircaseProj₂ (M *ᵥ v)) =
          B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v := by
        rw [hM_proj1 v, map_zero, mulVec_zero, zero_add, hM2, mulVec_add, hB₂_inv_mul]
      simp only [X_LM, LinearMap.coe_mk, AddHom.coe_mk, hz']
    have hXMX : X * M * X = X := by
      refine eq_of_mulVec_eq fun v ↦ ?_
      rw [Matrix.mul_assoc X M X, ← mulVec_mulVec v X (M * X), ← mulVec_mulVec v M X]
      simp only [hX_mul]
      have hX1 : staircaseProj₁ (X_LM v) = 0 := by simp [X_LM]
      have hX2 : staircaseProj₂ (X_LM v) =
          B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v) := by simp [X_LM]
      rw [hM_of_proj1_zero hX1, hX2, hB₂_mul_inv]
      dsimp only [X_LM]
      simp [map_zero, mulVec_zero]
    have hM3X : M ^ (2 + 1) * X = M ^ 2 := by
      refine eq_of_mulVec_eq fun v ↦ ?_
      have hlhs : (M ^ (2 + 1) * X) *ᵥ v = M *ᵥ (M *ᵥ (M *ᵥ (X *ᵥ v))) := by
        rw [show M ^ (2 + 1) * X = M * (M * (M * X)) by
          simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]]
        rw [← mulVec_mulVec v M (M * (M * X)), ← mulVec_mulVec v M (M * X),
          ← mulVec_mulVec v M X]
      have hrhs : (M ^ 2) *ᵥ v = M *ᵥ (M *ᵥ v) := by
        rw [sq, ← mulVec_mulVec v M M]
      rw [hlhs, hrhs, hX_mul]
      have hX1 : staircaseProj₁ (X_LM v) = 0 := by simp [X_LM]
      have hX2 : staircaseProj₂ (X_LM v) =
          B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v) := by simp [X_LM]
      have hstep1 : M *ᵥ X_LM v =
          staircaseVec 0 (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v)
            (K₃₂ *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v))
            (L_C₂ (B₂inv *ᵥ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v))) 0 := by
        rw [hM_of_proj1_zero hX1, hX2, hB₂_mul_inv]
      have hstep2 : M *ᵥ (M *ᵥ X_LM v) =
          staircaseVec 0 (L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v)
            (K₃₂ *ᵥ (L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v))
            (L_C₂ (B₂inv *ᵥ L_B₁ (staircaseProj₁ v) + staircaseProj₂ v)) 0 := by
        rw [hstep1, hM_of_proj1_zero (by simp)]
        simp [mulVec_add, hB₂_mul_inv]
      have hstep3 : M *ᵥ (M *ᵥ (M *ᵥ X_LM v)) =
          staircaseVec 0 (B₂ *ᵥ (L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v))
            (K₃₂ *ᵥ (B₂ *ᵥ (L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v)))
            (L_C₂ (L_B₁ (staircaseProj₁ v) + B₂ *ᵥ staircaseProj₂ v)) 0 := by
        rw [hstep2, hM_of_proj1_zero (by simp)]
        simp
      rw [hstep3, hM_of_proj1_zero (hM_proj1 v), hM_proj2 v]
    have hD : IsDrazinInverseOf M X 2 :=
      isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hMX_comm, hXMX, hM3X⟩
    have hle : drazinIndex M ≤ 2 := hD.drazinIndex_le
    have hgt : 1 < drazinIndex M := by
      by_contra hle1
      have hle1' : drazinIndex M ≤ 1 := by omega
      have hD1 : IsDrazinInverseOf M (drazinInverse M) 1 :=
        (isDrazinInvertible_of_field M).isDrazinInverseOf_iff_drazinIndex_le.mpr hle1'
      let i₀ : Fin st.n₁ := ⟨0, hn1⟩
      let v : N₀ → 𝕜 := staircaseVec (Pi.single i₀ (1 : 𝕜)) 0 0 0 0
      let u := M *ᵥ (drazinInverse M *ᵥ v)
      have hMu : M *ᵥ u = M *ᵥ v := by
        dsimp only [u]
        rw [mulVec_mulVec v M (drazinInverse M), mulVec_mulVec v M (M * drazinInverse M),
          show M * (M * drazinInverse M) = M ^ (1 + 1) * drazinInverse M by
            simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc],
          hD1.pow_succ_mul_eq_pow le_rfl, pow_one]
      have hEu : st.flowMatrix *ᵥ (v - u) = 0 := by
        rw [mulVec_sub, ← hPM_vec v, ← hPM_vec u, hMu, sub_self]
      have hv_proj1 : staircaseProj₁ (v - u) = 0 := (hflow_ker (v - u) hEu).1
      have hu_proj1 : staircaseProj₁ u = 0 := hM_proj1 _
      have hsingle : (Pi.single i₀ (1 : 𝕜) : Fin st.n₁ → 𝕜) = 0 := by
        have hv1 : staircaseProj₁ v = Pi.single i₀ (1 : 𝕜) := by simp [v]
        have hsub : staircaseProj₁ v - staircaseProj₁ u = 0 := by
          change proj₁LM v - proj₁LM u = 0
          rw [← map_sub]; exact hv_proj1
        rw [hv1, hu_proj1, sub_zero] at hsub
        exact hsub
      exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa using congr_fun hsingle i₀)
    omega
  · simp only [hn1, ↓reduceIte]
    have hn1_0 : st.n₁ = 0 := by omega
    have hn4_0 : st.n₄ = 0 := st.eq_n₁_n₄.symm.trans hn1_0
    have h_zero1 : ∀ x₁ : Fin st.n₁ → 𝕜, x₁ = 0 := fun x₁ ↦
      funext fun i ↦ False.elim (by have := i.isLt; omega)
    have h_zero4 : ∀ x₄ : Fin st.n₄ → 𝕜, x₄ = 0 := fun x₄ ↦
      funext fun i ↦ False.elim (by have := i.isLt; omega)
    by_cases hn3 : 0 < st.n₃
    · simp only [hn3, ↓reduceIte]
      let X_LM : (N₀ → 𝕜) →ₗ[𝕜] (N₀ → 𝕜) :=
        { toFun := fun v ↦
            staircaseVec 0 (B₂inv *ᵥ staircaseProj₂ v) (K₃₂ *ᵥ (B₂inv *ᵥ staircaseProj₂ v)) 0 0
          map_add' := fun u v ↦ by
            have h2 : staircaseProj₂ (u + v) = staircaseProj₂ u + staircaseProj₂ v :=
              proj₂LM.map_add u v
            rw [h2, mulVec_add, mulVec_add, sv_add]; simp
          map_smul' := fun c u ↦ by
            have h2 : staircaseProj₂ (c • u) = c • staircaseProj₂ u :=
              proj₂LM.map_smul c u
            rw [h2, mulVec_smul, mulVec_smul, sv_smul]; simp }
      have hX_LM : ∀ w, X_LM w =
          staircaseVec 0 (B₂inv *ᵥ staircaseProj₂ w) (K₃₂ *ᵥ (B₂inv *ᵥ staircaseProj₂ w)) 0 0 :=
        fun _ ↦ rfl
      let X := ofLinearFun X_LM
      have hX_mul : ∀ v, X *ᵥ v = X_LM v := fun v ↦ ofLinearFun_mulVec X_LM v
      have hMX_comm : M * X = X * M := by
        refine eq_of_mulVec_eq fun v ↦ ?_
        rw [← mulVec_mulVec v M X, ← mulVec_mulVec v X M, hX_mul, hX_mul]
        have hX1 : staircaseProj₁ (X_LM v) = 0 := h_zero1 _
        rw [hM_of_proj1_zero hX1, hX_LM v]
        simp only [staircaseProj₂_vec, hB₂_mul_inv]
        have hM2 : staircaseProj₂ (M *ᵥ v) = B₂ *ᵥ staircaseProj₂ v := by
          rw [hM_proj2 v, h_zero1 (staircaseProj₁ v), map_zero, zero_add]
        rw [hX_LM (M *ᵥ v), hM2, hB₂_inv_mul, h_zero4 (L_C₂ (B₂inv *ᵥ staircaseProj₂ v))]
      have hXMX : X * M * X = X := by
        refine eq_of_mulVec_eq fun v ↦ ?_
        rw [Matrix.mul_assoc X M X, ← mulVec_mulVec v X (M * X), ← mulVec_mulVec v M X]
        simp only [hX_mul]
        have hX1 : staircaseProj₁ (X_LM v) = 0 := h_zero1 _
        rw [hM_of_proj1_zero hX1, hX_LM v, hX_LM _]
        simp only [staircaseProj₂_vec, hB₂_mul_inv]
      have hM2X : M ^ (1 + 1) * X = M ^ 1 := by
        refine eq_of_mulVec_eq fun v ↦ ?_
        rw [pow_one, show M ^ (1 + 1) * X = M * (M * X) by
          simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]]
        rw [← mulVec_mulVec v M (M * X), ← mulVec_mulVec v M X, hX_mul]
        have hX1 : staircaseProj₁ (X_LM v) = 0 := h_zero1 _
        rw [hM_of_proj1_zero hX1, hX_LM v]
        simp only [staircaseProj₂_vec, hB₂_mul_inv]
        rw [hM_of_proj1_zero (h_zero1 _), hM_of_proj1_zero (h_zero1 (staircaseProj₁ v))]
        simp only [staircaseProj₂_vec]
      have hD : IsDrazinInverseOf M X 1 :=
        isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨hMX_comm, hXMX, hM2X⟩
      have hle : drazinIndex M ≤ 1 := hD.drazinIndex_le
      have hnu : ¬ IsUnit M := by
        intro huM
        let i₀ : Fin st.n₃ := ⟨0, hn3⟩
        let v : N₀ → 𝕜 := staircaseVec 0 0 (Pi.single i₀ (1 : 𝕜)) 0 0
        have hv0 : st.flowMatrix *ᵥ v = 0 := by
          rw [st.flowMatrix_def, staircaseFlow_mulVec_staircaseVec]; simp
        have hvM : M *ᵥ v = 0 := by
          have hPv : P *ᵥ (M *ᵥ v) = 0 := by rw [hPM_vec v]; exact hv0
          calc M *ᵥ v = ((↑(uP⁻¹ * uP) : Matrix N₀ N₀ 𝕜)) *ᵥ (M *ᵥ v) := by
                rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
            _ = (↑uP⁻¹ : Matrix N₀ N₀ 𝕜) *ᵥ (P *ᵥ (M *ᵥ v)) := by
                rw [Units.val_mul, ← mulVec_mulVec]
            _ = 0 := by rw [hPv, mulVec_zero]
        have hvz := Matrix.eq_zero_of_mulVec_eq_zero
          ((Matrix.isUnit_iff_isUnit_det M).mp huM).ne_zero hvM
        have hsing : (Pi.single i₀ (1 : 𝕜) : Fin st.n₃ → 𝕜) = 0 :=
          (staircaseVec_eq_zero_iff.mp hvz).2.2.1
        exact (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa using congr_fun hsing i₀)
      have hge := (one_le_drazinIndex_iff_not_isUnit M).mpr hnu
      omega
    · simp only [hn3, ↓reduceIte]
      have hn3_0 : st.n₃ = 0 := by omega
      have h_zero3 : ∀ x₃ : Fin st.n₃ → 𝕜, x₃ = 0 := fun x₃ ↦
        funext fun i ↦ False.elim (by have := i.isLt; omega)
      have huE : IsUnit st.flowMatrix := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        intro hdet
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
        obtain ⟨hv1, hv2⟩ := hflow_ker v hv0
        apply hv_ne
        calc v = staircaseVec (staircaseProj₁ v) (staircaseProj₂ v) (staircaseProj₃ v)
              (staircaseProj₄ v) (staircaseProj₅ v) := (staircaseVec_proj v).symm
          _ = 0 := by
            rw [hv1, hv2, h_zero3 (staircaseProj₃ v), h_zero4 (staircaseProj₄ v),
              h_zero5 (staircaseProj₅ v), staircaseVec_zero]
      have huM : IsUnit M := by
        dsimp only [M]
        rw [hP_inv]
        exact uP⁻¹.isUnit.mul huE
      exact (drazinIndex_eq_zero_iff_isUnit_of_field M).mpr huM

namespace StaircaseForm
variable {sys : DHDAESystem I 𝕜} (st : sys.StaircaseForm)

/-- **`[AchAM21, Cor. 1]` (`glms.tex`, lines 242--248)**: for any regular dHDAE system
(`sys.IsRegular`, equivalently `st.n₅ = 0`), `sys.diffIndex` agrees with the staircase formula
`if 0 < st.n₁ then 2 else if 0 < st.n₃ then 1 else 0` for every `st : sys.StaircaseForm`. -/
theorem diffIndex_eq (hreg : sys.IsRegular) :
    sys.diffIndex = if 0 < st.n₁ then 2 else if 0 < st.n₃ then 1 else 0 := by
  have hn₅ : st.n₅ = 0 := st.isRegular_iff_n₅_eq_zero.mp hreg
  have h1 : IsUnit (sys.pencil (1 : 𝕜)) := sys.isUnit_pencil_of_isRegular hreg (by simp)
  rw [sys.diffIndex_eq_drazinIndex h1, sys.drazinIndex_staircase st hn₅]
  split_ifs <;> rfl

/-- For a regular dHDAE system, `sys.diffIndex = 0` iff `st.n₁ = 0 ∧ st.n₄ = 0 ∧ st.n₃ = 0`. -/
theorem diffIndex_eq_zero_iff (hreg : sys.IsRegular) :
    sys.diffIndex = 0 ↔ st.n₁ = 0 ∧ st.n₄ = 0 ∧ st.n₃ = 0 := by
  have h14 := st.eq_n₁_n₄
  by_cases h1 : 0 < st.n₁ <;> by_cases h3 : 0 < st.n₃ <;>
    simp [st.diffIndex_eq hreg, h1, h3] <;> omega

/-- For a regular dHDAE system, `sys.diffIndex = 0` iff `st.n₂ = Fintype.card I`. -/
theorem diffIndex_eq_zero_iff_n₂_eq_card (hreg : sys.IsRegular) :
    sys.diffIndex = 0 ↔ st.n₂ = Fintype.card I := by
  have hn₅ : st.n₅ = 0 := st.isRegular_iff_n₅_eq_zero.mp hreg
  have hcard := st.card_eq
  have h14 := st.eq_n₁_n₄
  rw [st.diffIndex_eq_zero_iff hreg]; omega

/-- For a regular dHDAE system, `sys.diffIndex = 1` iff `st.n₁ = 0 ∧ st.n₄ = 0 ∧ 0 < st.n₃`. -/
theorem diffIndex_eq_one_iff (hreg : sys.IsRegular) :
    sys.diffIndex = 1 ↔ st.n₁ = 0 ∧ st.n₄ = 0 ∧ 0 < st.n₃ := by
  have h14 := st.eq_n₁_n₄
  by_cases h1 : 0 < st.n₁ <;> by_cases h3 : 0 < st.n₃ <;>
    simp [st.diffIndex_eq hreg, h1, h3] <;> omega

/-- For a regular dHDAE system, `sys.diffIndex = 2` iff `0 < st.n₁ ∧ st.n₁ = st.n₄`. -/
theorem diffIndex_eq_two_iff (hreg : sys.IsRegular) :
    sys.diffIndex = 2 ↔ 0 < st.n₁ ∧ st.n₁ = st.n₄ := by
  have h14 := st.eq_n₁_n₄
  by_cases h1 : 0 < st.n₁ <;> by_cases h3 : 0 < st.n₃ <;>
    simp [st.diffIndex_eq hreg, h1, h3] <;> omega

end StaircaseForm

/-- The differentiation index of any regular linear dHDAE system is at most `2`. -/
theorem diffIndex_le_two {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular) : sys.diffIndex ≤ 2 := by
  let st := Classical.choice sys.exists_staircaseForm
  rw [st.diffIndex_eq hreg]
  split_ifs <;> norm_num

/-- Exhaustive index trichotomy `sys.diffIndex = 0 ∨ sys.diffIndex = 1 ∨ sys.diffIndex = 2` for any
regular dHDAE system (`glms.tex`, lines 244--250). -/
theorem diffIndex_trichotomy {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular) :
    sys.diffIndex = 0 ∨ sys.diffIndex = 1 ∨ sys.diffIndex = 2 := by
  let st := Classical.choice sys.exists_staircaseForm
  rw [st.diffIndex_eq hreg]
  split_ifs <;> simp

/-- Positive definiteness `sys.E.PosDef` holds iff `sys` is regular and has differentiation
index `0`. -/
theorem posDef_E_iff_isRegular_and_diffIndex_eq_zero (sys : DHDAESystem I 𝕜) :
    sys.E.PosDef ↔ sys.IsRegular ∧ sys.diffIndex = 0 := by
  let st := Classical.choice sys.exists_staircaseForm
  have hpd_ker : sys.E.PosDef ↔ LinearMap.ker sys.E.toEuclideanLin = ⊥ := by
    rw [sys.posSemidef_E.posDef_iff_mulVec_injective, Submodule.eq_bot_iff]
    refine ⟨fun hinj x hx ↦ WithLp.ofLp_injective 2
      (hinj (by simpa using congr_arg WithLp.ofLp hx)), fun h x y hxy ↦ sub_eq_zero.mp ?_⟩
    have hx0 : WithLp.toLp 2 (x - y) = 0 := h (WithLp.toLp 2 (x - y))
      (WithLp.ofLp_injective 2 (by change sys.E *ᵥ (x - y) = 0; rw [mulVec_sub, hxy, sub_self]))
    exact congr_arg WithLp.ofLp hx0
  rw [hpd_ker, ← Submodule.finrank_eq_zero, st.finrank_ker_E, st.isRegular_iff_n₅_eq_zero]
  have h14 := st.eq_n₁_n₄
  constructor
  · intro hsum
    have hn5 : st.n₅ = 0 := by omega
    have hreg : sys.IsRegular := st.isRegular_iff_n₅_eq_zero.mpr hn5
    refine ⟨hn5, (st.diffIndex_eq_zero_iff hreg).mpr ⟨by omega, by omega, by omega⟩⟩
  · rintro ⟨hn5, h0⟩
    have hreg : sys.IsRegular := st.isRegular_iff_n₅_eq_zero.mpr hn5
    obtain ⟨hn1, hn4, hn3⟩ := (st.diffIndex_eq_zero_iff hreg).mp h0
    omega

/-- Positive definiteness `sys.E.PosDef` holds iff `sys.diffIndex = 0`. -/
theorem posDef_E_iff_diffIndex_eq_zero (sys : DHDAESystem I 𝕜) :
    sys.E.PosDef ↔ sys.diffIndex = 0 := by
  rw [sys.posDef_E_iff_isRegular_and_diffIndex_eq_zero]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  by_contra hnot
  rw [sys.diffIndex_eq_top_iff_not_isRegular.mpr hnot] at h
  exact absurd h (by decide)

/-- For a regular dHDAE system, `sys.E` is singular iff `sys.diffIndex` is `1` or `2`. -/
theorem not_isUnit_E_iff_diffIndex_eq_one_or_two {sys : DHDAESystem I 𝕜} (hreg : sys.IsRegular) :
    ¬ IsUnit sys.E ↔ sys.diffIndex = 1 ∨ sys.diffIndex = 2 := by
  have hpd_iff : IsUnit sys.E ↔ sys.E.PosDef :=
    ⟨fun hu ↦ sys.posSemidef_E.posDef_iff_mulVec_injective.mpr fun x y hxy ↦
      sub_eq_zero.mp (isUnit_iff_forall_mulVec_eq_zero.mp hu (x - y)
        (by rw [mulVec_sub, hxy, sub_self])), PosDef.isUnit⟩
  rw [hpd_iff, sys.posDef_E_iff_isRegular_and_diffIndex_eq_zero, and_iff_right hreg]
  rcases sys.diffIndex_trichotomy hreg with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

/-- Coordinate-free index-two criterion for regular dHDAE systems: `sys.diffIndex = 2` iff there
exists a nonzero vector `x ∈ ker E` with `(J - R) x ∈ range E`. -/
theorem diffIndex_eq_two_iff_exists_ker_drift_mem_range {sys : DHDAESystem I 𝕜}
    (hreg : sys.IsRegular) :
    sys.diffIndex = 2 ↔
      ∃ x : I → 𝕜, x ≠ 0 ∧ sys.E *ᵥ x = 0 ∧ ∃ y : I → 𝕜, (sys.J - sys.R) *ᵥ x = sys.E *ᵥ y := by
  let st := Classical.choice sys.exists_staircaseForm
  have hn₅ : st.n₅ = 0 := st.isRegular_iff_n₅_eq_zero.mp hreg
  let W := LinearMap.ker sys.E.toEuclideanLin ⊓
    (LinearMap.range sys.E.toEuclideanLin).comap (sys.J - sys.R).toEuclideanLin
  have hfin : Module.finrank 𝕜 ↥W = st.n₁ := by
    rw [st.finrank_ker_E_inf_comap_range_E, hn₅, add_zero, st.eq_n₁_n₄]
  rw [st.diffIndex_eq_two_iff hreg, and_iff_left st.eq_n₁_n₄, ← hfin,
    Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  push Not
  constructor
  · rintro ⟨u, ⟨hE, y, hy⟩, hu_ne⟩
    refine ⟨u.ofLp, fun h ↦ hu_ne (WithLp.ofLp_injective 2 h), congr_arg WithLp.ofLp hE,
      y.ofLp, congr_arg WithLp.ofLp hy.symm⟩
  · rintro ⟨x, hx_ne, hE, y, hy⟩
    refine ⟨WithLp.toLp 2 x, ⟨WithLp.ofLp_injective 2 hE, WithLp.toLp 2 y,
      WithLp.ofLp_injective 2 hy.symm⟩, fun h ↦ hx_ne (congr_arg WithLp.ofLp h)⟩

/-- Coordinate-free index-one criterion for regular dHDAE systems: `sys.diffIndex = 1` iff `sys.E`
is singular and `{x ∈ ker E | (J - R) x ∈ range E} = {0}`. -/
theorem diffIndex_eq_one_iff_ker_drift_disjoint_range {sys : DHDAESystem I 𝕜}
    (hreg : sys.IsRegular) :
    sys.diffIndex = 1 ↔
      ¬ IsUnit sys.E ∧
        ∀ x : I → 𝕜, sys.E *ᵥ x = 0 → (∃ y : I → 𝕜, (sys.J - sys.R) *ᵥ x = sys.E *ᵥ y) →
          x = 0 := by
  have h12 := sys.not_isUnit_E_iff_diffIndex_eq_one_or_two hreg
  have h2 := sys.diffIndex_eq_two_iff_exists_ker_drift_mem_range hreg
  constructor
  · intro h1
    refine ⟨h12.mpr (Or.inl h1), fun x hE ⟨y, hy⟩ ↦ ?_⟩
    by_contra hx
    have heq2 : sys.diffIndex = 2 := h2.mpr ⟨x, hx, hE, y, hy⟩
    rw [h1] at heq2
    exact absurd heq2 (by decide)
  · rintro ⟨hnu, hdisj⟩
    rcases h12.mp hnu with h1 | heq2
    · exact h1
    · obtain ⟨x, hx, hE, y, hy⟩ := h2.mp heq2
      exact (hx (hdisj x hE ⟨y, hy⟩)).elim

end DifferentiationIndex

/-! ### 4. Concrete `Fin` witnesses for index `0`, index `1`, index `2`, and irregular systems -/

section Witnesses
variable (𝕜 : Type*) [RCLike 𝕜]

/-- Canonical regular index-`0` dHDAE witness on `Fin 1` (`E = 1`, `J = 0`, `R = 1`). -/
def indexZeroWitness : DHDAESystem (Fin 1) 𝕜 where
  E := 1
  J := 0
  R := 1
  posSemidef_E := Matrix.PosSemidef.one
  conjTranspose_J := by simp
  posSemidef_R := Matrix.PosSemidef.one

/-- `indexZeroWitness 𝕜` is regular and has differentiation index `0`. -/
theorem isRegular_and_diffIndex_indexZeroWitness :
    (indexZeroWitness 𝕜).IsRegular ∧ (indexZeroWitness 𝕜).diffIndex = 0 :=
  ((indexZeroWitness 𝕜).posDef_E_iff_isRegular_and_diffIndex_eq_zero).mp Matrix.PosDef.one

/-- Canonical regular index-`1` dHDAE witness on `Fin 1` (`E = 0`, `J = 0`, `R = 1`). -/
def indexOneWitness : DHDAESystem (Fin 1) 𝕜 where
  E := 0
  J := 0
  R := 1
  posSemidef_E := Matrix.PosSemidef.zero
  conjTranspose_J := by simp
  posSemidef_R := Matrix.PosSemidef.one

/-- `indexOneWitness 𝕜` is regular and has differentiation index `1`. -/
theorem isRegular_and_diffIndex_indexOneWitness :
    (indexOneWitness 𝕜).IsRegular ∧ (indexOneWitness 𝕜).diffIndex = 1 := by
  have hreg : (indexOneWitness 𝕜).IsRegular :=
    (indexOneWitness 𝕜).isRegular_iff_ker_eq_bot.mpr fun x _ _ hR ↦ by
      simpa [indexOneWitness] using hR
  refine ⟨hreg, ((indexOneWitness 𝕜).diffIndex_eq_one_iff_ker_drift_disjoint_range hreg).mpr
    ⟨?_, fun x _ ⟨y, hy⟩ ↦ ?_⟩⟩
  · intro hu
    have h0 : (fun _ : Fin 1 ↦ (1 : 𝕜)) = 0 :=
      isUnit_iff_forall_mulVec_eq_zero.mp hu _ (by simp [indexOneWitness])
    exact one_ne_zero (congr_fun h0 0)
  · simpa [indexOneWitness, neg_mulVec] using hy

/-- Canonical regular index-`2` dHDAE witness on `Fin 2` (`E = diag(1, 0)`,
`J = [[0, 1], [-1, 0]]`, `R = 0`). -/
def indexTwoWitness : DHDAESystem (Fin 2) 𝕜 where
  E := Matrix.diagonal ![1, 0]
  J := Matrix.of ![![0, 1], ![-1, 0]]
  R := 0
  posSemidef_E := Matrix.PosSemidef.diagonal (Fin.forall_fin_two.mpr ⟨zero_le_one, le_rfl⟩)
  conjTranspose_J := by ext i j; fin_cases i <;> fin_cases j <;> simp
  posSemidef_R := Matrix.PosSemidef.zero

/-- `indexTwoWitness 𝕜` is regular and has differentiation index `2`. -/
theorem isRegular_and_diffIndex_indexTwoWitness :
    (indexTwoWitness 𝕜).IsRegular ∧ (indexTwoWitness 𝕜).diffIndex = 2 := by
  have hreg : (indexTwoWitness 𝕜).IsRegular := by
    refine (indexTwoWitness 𝕜).isRegular_iff_ker_eq_bot.mpr fun x hE hJ _ ↦ ?_
    have hx0 : x 0 = 0 := by simpa [indexTwoWitness, mulVec_diagonal] using congr_fun hE 0
    have hx1 : x 1 = 0 := by
      simpa [indexTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0] using
        congr_fun hJ 0
    ext i; fin_cases i <;> assumption
  refine ⟨hreg, ((indexTwoWitness 𝕜).diffIndex_eq_two_iff_exists_ker_drift_mem_range hreg).mpr
    ⟨![0, 1], fun h ↦ one_ne_zero (congr_fun h 1), ?_, ![1, 0], ?_⟩⟩
  · ext i; fin_cases i <;> simp [indexTwoWitness, mulVec_diagonal]
  · ext i; fin_cases i <;>
      simp [indexTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Canonical irregular dHDAE witness on `Fin 1` (`E = 0`, `J = 0`, `R = 0`). -/
def irregularWitness : DHDAESystem (Fin 1) 𝕜 where
  E := 0
  J := 0
  R := 0
  posSemidef_E := Matrix.PosSemidef.zero
  conjTranspose_J := by simp
  posSemidef_R := Matrix.PosSemidef.zero

/-- `irregularWitness 𝕜` is not regular (`n₅ = 1 ≠ 0`). -/
theorem not_isRegular_irregularWitness : ¬ (irregularWitness 𝕜).IsRegular := by
  rw [(irregularWitness 𝕜).isRegular_iff_ker_eq_bot]
  intro h
  exact one_ne_zero (congr_fun (h (fun _ ↦ 1) (by simp [irregularWitness])
    (by simp [irregularWitness]) (by simp [irregularWitness])) 0)

/-- `irregularWitness 𝕜` has differentiation index `⊤` (irregular pencil). -/
theorem diffIndex_irregularWitness : (irregularWitness 𝕜).diffIndex = ⊤ :=
  (diffIndex_eq_top_iff_not_isRegular (irregularWitness 𝕜)).mpr
    (not_isRegular_irregularWitness 𝕜)

end Witnesses

end DHDAESystem

end Papers.arxiv_2111_05616
