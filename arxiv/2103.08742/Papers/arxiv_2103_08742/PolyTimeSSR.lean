module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Charles Johnson, "The
   Complexity of Checking Partial Total Positivity", arXiv:2103.08742 (v2),
   https://arxiv.org/abs/2103.08742. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.Computability.Complexity.RatPoly.Encoding
public import Papers.arxiv_2103_08742.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2103_08742.Dodgson

/-!
# Polynomial-Time Strictly Sign Regular (SSR) Matrix Construction

Constructs explicit integer and rational strictly sign regular (SSR) matrices of arbitrary
dimensions $m \times n$ and prescribed sign signature prefix `signs : List Bool` with entries of
polynomial bit-size computable in polynomial time under standard Lean axioms.

## Main definitions

- `ssrShiftExponent`, `ssrSigVal`, `ssrDiagSign`: scaling exponent and diagonal sign factors.
- `polySSRMatrixInt`, `polySSRMatrixRat`: explicit $m \times n$ integer and rational SSR matrices
  factoring as $U \cdot \mathrm{diag}(d) \cdot V$ with integer Vandermonde totally positive
  factors $U, V$ and exponentially separated diagonal entries $d_t$.

## Main results

- `isStrictlySignRegular_polySSRMatrixInt`, `isStrictlySignRegular_polySSRMatrixRat`:
  strict sign regularity for every sign signature matching `signs` on $1 \le k \le \min(m, n)$.
- `natAbs_polySSRMatrixInt_lt`: polynomial bit-size bound on all matrix entries.
- `computableInPolyTime_polySSREntryInt`, `computableInPolyTime_polySSREntryRat`:
  polynomial-time computability of the entry oracle in binary integer and binary rational encodings.
-/

public section

namespace Papers.arxiv_2103_08742

open Matrix Finset

/-! ### 1. Explicit Polynomial-Bit-Size SSR Matrix Definitions -/

/-- Scaling exponent $B = r + 2r^2 + r^2(m + n) + 1$ with $r = \min(m, n)$, ensuring strict
dominance of the leading $k$-subset $\{0, \dots, k - 1\}$ in the Cauchy–Binet expansion of every
$k \times k$ minor. -/
def ssrShiftExponent (m n : ℕ) : ℕ :=
  let r := min m n
  r + 2 * r * r + r * r * (m + n) + 1

/-- Sign value $e_k \in \{-1, 1\}$ decoded from a Boolean prefix `signs` (defaulting to `+1`). -/
def ssrSigVal (signs : List Bool) (k : ℕ) : ℤ :=
  if signs.getD (k - 1) true then 1 else -1

/-- Diagonal sign entry $d_t^{\mathrm{sgn}} \in \{-1, 1\}$ whose prefix products telescope to the
prescribed signature: $\prod_{t=0}^{k-1} d_t^{\mathrm{sgn}} = e_k$. -/
def ssrDiagSign (signs : List Bool) (t : ℕ) : ℤ :=
  if t = 0 then ssrSigVal signs 1 else ssrSigVal signs (t + 1) * ssrSigVal signs t

/-- Explicit $m \times n$ integer strictly sign regular matrix with signature prefix `signs`,
equal to $U \cdot \mathrm{diag}(d) \cdot V$ for integer Vandermonde matrices $U, V$. -/
def polySSRMatrixInt (m n : ℕ) (signs : List Bool) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    ∑ t ∈ Finset.range (min m n),
      ssrDiagSign signs t * (((i.1 + 1 : ℤ) * (j.1 + 1 : ℤ)) ^ t) *
        (2 : ℤ) ^ (ssrShiftExponent m n * (min m n - 1 - t))

/-- Rational version of `polySSRMatrixInt`, obtained by casting each integer entry to `ℚ`. -/
def polySSRMatrixRat (m n : ℕ) (signs : List Bool) : Matrix (Fin m) (Fin n) ℚ :=
  (polySSRMatrixInt m n signs).map Int.cast

theorem polySSRMatrixInt_apply (m n : ℕ) (signs : List Bool) (i : Fin m) (j : Fin n) :
    polySSRMatrixInt m n signs i j =
      ∑ t ∈ Finset.range (min m n),
        ssrDiagSign signs t * (((i.1 + 1 : ℤ) * (j.1 + 1 : ℤ)) ^ t) *
          (2 : ℤ) ^ (ssrShiftExponent m n * (min m n - 1 - t)) := by
  simp [polySSRMatrixInt]

@[simp]
theorem polySSRMatrixRat_apply (m n : ℕ) (signs : List Bool) (i : Fin m) (j : Fin n) :
    polySSRMatrixRat m n signs i j = (polySSRMatrixInt m n signs i j : ℚ) := by
  simp [polySSRMatrixRat]

/-! ### 2. Integer Vandermonde Total Positivity -/

private def vandermondeInt (m r : ℕ) : Matrix (Fin m) (Fin r) ℤ :=
  Matrix.of fun i t ↦ (i.1 + 1 : ℤ) ^ t.1

private lemma minor_map_intCast_rat {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    minor (A.map (Int.cast : ℤ → ℚ)) r c = (minor (R := ℤ) A r c : ℚ) := by
  rw [minor_def, minor_def]
  have hsub : (A.map (Int.cast : ℤ → ℚ)).submatrix r c =
      (Int.castRingHom ℚ).mapMatrix (A.submatrix r c) := by
    ext a b; rfl
  rw [hsub, ← RingHom.map_det]
  rfl

private lemma isContiguouslyPositive_vandermondeInt_rat (m r : ℕ) :
    IsContiguouslyPositive ((vandermondeInt m r).map (Int.cast : ℤ → ℚ)) := by
  intro k i₀ j₀ _ hi hj
  rw [contiguousMinor_def]
  let d : Fin k → ℚ := fun a ↦ ((i₀ + a.1 + 1 : ℕ) : ℚ) ^ j₀
  let v : Fin k → ℚ := fun a ↦ ((i₀ + a.1 + 1 : ℕ) : ℚ)
  have hfact : contiguousSubmatrix ((vandermondeInt m r).map (Int.cast : ℤ → ℚ)) k i₀ j₀ hi hj =
      Matrix.diagonal d * Matrix.vandermonde v := by
    ext a b
    simp only [contiguousSubmatrix_apply, map_apply, vandermondeInt, of_apply,
      diagonal_mul, vandermonde_apply, d, v]
    push_cast
    rw [pow_add]
  rw [hfact, det_mul, det_diagonal, det_vandermonde]
  refine mul_pos (Finset.prod_pos fun a _ ↦ pow_pos (by positivity) j₀) ?_
  refine Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b hb ↦ ?_
  have hab : a < b := Finset.mem_Ioi.mp hb
  have _hlt : a.1 < b.1 := hab
  dsimp only [v]
  have hlt' : i₀ + a.1 + 1 < i₀ + b.1 + 1 := by omega
  have hq : ((i₀ + a.1 + 1 : ℕ) : ℚ) < ((i₀ + b.1 + 1 : ℕ) : ℚ) := Nat.cast_lt.mpr hlt'
  linarith

private lemma isTotallyPositive_vandermondeInt (m r : ℕ) :
    IsTotallyPositive (vandermondeInt m r) := by
  have hTP_rat : IsTotallyPositive ((vandermondeInt m r).map (Int.cast : ℤ → ℚ)) :=
    (isTotallyPositive_iff_isContiguouslyPositive _).mpr
      (isContiguouslyPositive_vandermondeInt_rat m r)
  intro k hk row col
  have hpos : (0 : ℚ) < minor ((vandermondeInt m r).map (Int.cast : ℤ → ℚ)) row col :=
    hTP_rat hk row col
  rw [minor_map_intCast_rat] at hpos
  exact Int.cast_pos.mp hpos

private lemma one_le_minor_vandermondeInt {m r k : ℕ} (hk : 1 ≤ k)
    (row : Fin k ↪o Fin m) (col : Fin k ↪o Fin r) :
    1 ≤ minor (vandermondeInt m r) row col := by
  have hpos := isTotallyPositive_vandermondeInt m r hk row col
  omega

/-! ### 3. Rectangular Cauchy–Binet Formula -/

private lemma orderEmb_eq_of_image_eq {k r : ℕ} {s₁ s₂ : Fin k ↪o Fin r}
    (him : Finset.univ.image s₁ = Finset.univ.image s₂) : s₁ = s₂ := by
  have hfun : (s₁ : Fin k → Fin r) = (s₂ : Fin k → Fin r) := by
    have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image s₁)
      (h := by rw [Finset.card_image_of_injective _ s₁.injective, Finset.card_fin])
      (f := s₁) (fun a ↦ Finset.mem_image_of_mem s₁ (Finset.mem_univ a)) s₁.strictMono
    have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image s₁)
      (h := by rw [Finset.card_image_of_injective _ s₁.injective, Finset.card_fin])
      (f := s₂) (fun a ↦ him ▸ Finset.mem_image_of_mem s₂ (Finset.mem_univ a)) s₂.strictMono
    exact h1.trans h2.symm
  exact DFunLike.coe_injective hfun

private lemma exists_orderEmb_comp_perm {k r : ℕ} (f : Fin k ↪ Fin r) :
    ∃ (s : Fin k ↪o Fin r) (τ : Equiv.Perm (Fin k)), ∀ i, s (τ i) = f i := by
  let S : Finset (Fin r) := Finset.univ.image f
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  let eS : Fin k ≃o S := S.orderIsoOfFin hS
  let g : Fin k → Fin k := fun i ↦ eS.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have h1 := congrArg (fun x ↦ (eS x).1) hab
    simp only [g, OrderIso.apply_symm_apply] at h1
    exact f.injective h1
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨S.orderEmbOfFin hS, τ, fun i ↦ ?_⟩
  change (eS (eS.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)).1 = f i
  simp

private noncomputable def orderEmbPermEquivEmbedding (k r : ℕ) :
    ((Fin k ↪o Fin r) × Equiv.Perm (Fin k)) ≃ (Fin k ↪ Fin r) :=
  Equiv.ofBijective
    (fun p ↦ p.2.toEmbedding.trans p.1.toEmbedding)
    ⟨by
      rintro ⟨s₁, τ₁⟩ ⟨s₂, τ₂⟩ h
      have hfun : ∀ i, s₁ (τ₁ i) = s₂ (τ₂ i) := fun i ↦ congrFun (congrArg DFunLike.coe h) i
      have him : Finset.univ.image s₁ = Finset.univ.image s₂ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨τ₂ (τ₁.symm a), by simpa using (hfun (τ₁.symm a)).symm⟩
        · rintro ⟨a, rfl⟩
          exact ⟨τ₁ (τ₂.symm a), by simpa using hfun (τ₂.symm a)⟩
      have hs : s₁ = s₂ := orderEmb_eq_of_image_eq him
      subst hs
      exact Prod.ext rfl (Equiv.ext fun i ↦ s₁.injective (hfun i)),
     by
      intro f
      rcases exists_orderEmb_comp_perm f with ⟨s, τ, hst⟩
      refine ⟨(s, τ), ?_⟩
      exact Function.Embedding.ext fun i ↦ hst i⟩

private lemma det_submatrix_id_perm {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    (M.submatrix id τ).det = Equiv.Perm.sign τ • M.det := by
  rw [← det_transpose, transpose_submatrix, det_permute, det_transpose]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

private lemma det_mul_rect {R : Type*} [CommRing R] {k r : ℕ}
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det =
      ∑ s : Fin k ↪o Fin r, (A.submatrix id s).det * (B.submatrix s id).det := by
  classical
  have h1 : (A * B).det =
      ∑ f : Fin k → Fin r, (∏ i : Fin k, B (f i) i) * (A.submatrix id f).det := by
    rw [det_apply]
    simp_rw [Matrix.mul_apply, Finset.prod_univ_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_mul_distrib, mul_comm (∏ i, A (σ i) (f i)), mul_smul_comm]
    rfl
  rw [h1]
  have h2 : ∑ f : Fin k → Fin r, (∏ i : Fin k, B (f i) i) * (A.submatrix id f).det =
      ∑ f : Fin k ↪ Fin r, (∏ i : Fin k, B (f i) i) * (A.submatrix id f).det := by
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.image (fun f : Fin k ↪ Fin r ↦ (f : Fin k → Fin r)))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ DFunLike.coe_injective h)]
    · intro f _ hf
      have hnotinj : ¬ Function.Injective f := by
        intro hinj
        exact hf (Finset.mem_image.mpr ⟨⟨f, hinj⟩, Finset.mem_univ _, rfl⟩)
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i₁, i₂, heq, hne⟩
      have hdet : (A.submatrix id f).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun a ↦ by simp [heq])
      simp [hdet]
  rw [h2, ← Equiv.sum_comp (orderEmbPermEquivEmbedding k r), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv_rhs => rw [det_apply (B.submatrix s id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change (∏ i : Fin k, B (s (τ i)) i) * (A.submatrix id (s ∘ τ)).det =
    (A.submatrix id s).det * (Equiv.Perm.sign τ • ∏ i : Fin k, B (s (τ i)) i)
  have hsub : A.submatrix id (s ∘ τ) = (A.submatrix id s).submatrix id τ := rfl
  rw [hsub, det_submatrix_id_perm, mul_smul_comm, mul_comm, ← mul_smul_comm]

/-! ### 4. Factorization and Cauchy–Binet Expansion of `polySSRMatrixInt` -/

private def ssrDiag (m n : ℕ) (signs : List Bool) : Fin (min m n) → ℤ :=
  fun t ↦ ssrDiagSign signs t.1 * (2 : ℤ) ^ (ssrShiftExponent m n * (min m n - 1 - t.1))

private lemma polySSRMatrixInt_eq_mul (m n : ℕ) (signs : List Bool) :
    polySSRMatrixInt m n signs =
      vandermondeInt m (min m n) * Matrix.diagonal (ssrDiag m n signs) *
        (vandermondeInt n (min m n))ᵀ := by
  ext i j
  rw [polySSRMatrixInt_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, vandermondeInt, Matrix.of_apply, ssrDiag]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_pow]
  ring

private lemma minor_polySSRMatrixInt_eq_sum {m n k : ℕ} (signs : List Bool)
    (row : Fin k ↪o Fin m) (col : Fin k ↪o Fin n) :
    minor (polySSRMatrixInt m n signs) row col =
      ∑ s : Fin k ↪o Fin (min m n),
        (∏ a : Fin k, ssrDiag m n signs (s a)) *
          minor (vandermondeInt m (min m n)) row s *
          minor (vandermondeInt n (min m n)) col s := by
  rw [polySSRMatrixInt_eq_mul, minor_def]
  have hsub :
      (vandermondeInt m (min m n) * Matrix.diagonal (ssrDiag m n signs) *
          (vandermondeInt n (min m n))ᵀ).submatrix row col =
        ((vandermondeInt m (min m n)).submatrix row id *
          Matrix.diagonal (ssrDiag m n signs)) *
        ((vandermondeInt n (min m n))ᵀ.submatrix id col) := by
    ext a b
    simp [Matrix.mul_apply]
  rw [hsub, det_mul_rect]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hL :
      ((vandermondeInt m (min m n)).submatrix row id *
          Matrix.diagonal (ssrDiag m n signs)).submatrix id s =
        (vandermondeInt m (min m n)).submatrix row s *
          Matrix.diagonal (fun a : Fin k ↦ ssrDiag m n signs (s a)) := by
    ext a b
    simp [mul_diagonal]
  have hR : ((vandermondeInt n (min m n))ᵀ.submatrix id col).submatrix s id =
      ((vandermondeInt n (min m n)).submatrix col s)ᵀ := by
    ext a b; rfl
  rw [hL, det_mul, det_diagonal, hR, det_transpose, minor_def, minor_def]
  ring

/-! ### 5. Sign Telescoping and Dominance Bounds -/

private lemma ssrSigVal_eq_of_hsigns {m n : ℕ} {e : ℕ → ℤ} (he : IsSignSignature e)
    {signs : List Bool}
    (hsigns : ∀ k, 1 ≤ k → k ≤ min m n → signs.getD (k - 1) true = decide (e k = 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ min m n) :
    ssrSigVal signs k = e k := by
  unfold ssrSigVal
  rw [hsigns k hk1 hkr]
  rcases he hk1 with h | h <;> simp [h]

private lemma prod_ssrDiagSign_eq {m n k : ℕ} {e : ℕ → ℤ} (he : IsSignSignature e)
    {signs : List Bool}
    (hsigns : ∀ j, 1 ≤ j → j ≤ min m n → signs.getD (j - 1) true = decide (e j = 1))
    (hk1 : 1 ≤ k) (hkr : k ≤ min m n) :
    ∏ a : Fin k, ssrDiagSign signs a.1 = e k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction j with
  | zero =>
    change ∏ a : Fin 1, ssrDiagSign signs a.1 = e 1
    simp only [Fin.prod_univ_one, Fin.val_zero, ssrDiagSign, ↓reduceIte]
    exact ssrSigVal_eq_of_hsigns he hsigns le_rfl hkr
  | succ j ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev : ∏ a : Fin (j + 1), ssrDiagSign signs a.1 = e (j + 1) :=
      ih (Nat.succ_pos j) (by omega)
    rw [hprev]
    simp only [ssrDiagSign, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [ssrSigVal_eq_of_hsigns he hsigns (by omega) hkr,
      ssrSigVal_eq_of_hsigns he hsigns (by omega) (by omega)]
    rcases he (by omega : 1 ≤ j + 1) with h | h <;> rw [h] <;> ring

private lemma natAbs_ssrSigVal (signs : List Bool) (k : ℕ) :
    (ssrSigVal signs k).natAbs = 1 := by
  unfold ssrSigVal
  split_ifs <;> rfl

private lemma natAbs_ssrDiagSign (signs : List Bool) (t : ℕ) :
    (ssrDiagSign signs t).natAbs = 1 := by
  unfold ssrDiagSign
  split_ifs
  · exact natAbs_ssrSigVal signs 1
  · rw [Int.natAbs_mul, natAbs_ssrSigVal, natAbs_ssrSigVal]

private lemma natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  rw [← Nat.cast_le (α := ℤ), Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs f s).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ (Int.natCast_natAbs (f i)).symm

private lemma natAbs_det_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (C : ℕ)
    (hC : ∀ i j, (M i j).natAbs ≤ C) :
    M.det.natAbs ≤ k.factorial * C ^ k := by
  rw [det_apply]
  calc (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i).natAbs :=
        natAbs_sum_le_sum_natAbs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), C ^ k := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hsign : (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i).natAbs =
            (∏ i : Fin k, M (σ i) i).natAbs := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign]
        have hprod : (∏ i : Fin k, M (σ i) i).natAbs = ∏ i : Fin k, (M (σ i) i).natAbs := by
          rw [← Nat.cast_inj (R := ℤ), Nat.cast_prod]
          simp
        rw [hprod]
        calc ∏ i : Fin k, (M (σ i) i).natAbs
            ≤ ∏ _i : Fin k, C := Finset.prod_le_prod fun i _ ↦ hC (σ i) i
          _ = C ^ k := by simp
    _ = k.factorial * C ^ k := by
        simp [Fintype.card_perm, Fintype.card_fin]

private lemma factorial_le_pow_self (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma natAbs_minor_vandermondeInt_le {m r k : ℕ} (hk : k ≤ r) (hm : 1 ≤ m)
    (row : Fin k ↪o Fin m) (col : Fin k ↪o Fin r) :
    (minor (vandermondeInt m r) row col).natAbs ≤ r ^ r * m ^ (r * r) := by
  rw [minor_def]
  have hC : ∀ a b : Fin k, ((vandermondeInt m r).submatrix row col a b).natAbs ≤ m ^ r := by
    intro a b
    simp only [submatrix_apply, vandermondeInt, of_apply]
    have hbase : ((row a).1 + 1 : ℤ).natAbs = (row a).1 + 1 := by omega
    rw [Int.natAbs_pow, hbase]
    calc ((row a).1 + 1) ^ (col b).1
        ≤ m ^ (col b).1 := Nat.pow_le_pow_left (row a).2 _
      _ ≤ m ^ r := Nat.pow_le_pow_right hm (le_of_lt (col b).2)
  calc ((vandermondeInt m r).submatrix row col).det.natAbs
      ≤ k.factorial * (m ^ r) ^ k := natAbs_det_le _ (m ^ r) hC
    _ ≤ r ^ r * m ^ (r * r) := by
        rw [← pow_mul]
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hm (Nat.mul_le_mul_left r hk))
        exact (factorial_le_pow_self k).trans
          ((Nat.pow_le_pow_left hk k).trans
            (if hr : r = 0 then by subst hr; simp [Nat.le_zero.mp hk]
             else Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) hk))

private lemma card_orderEmb_le_two_pow (k r : ℕ) :
    Fintype.card (Fin k ↪o Fin r) ≤ 2 ^ r := by
  have hinj : Function.Injective (fun s : Fin k ↪o Fin r ↦ Finset.univ.image s) :=
    fun _ _ h ↦ orderEmb_eq_of_image_eq h
  calc Fintype.card (Fin k ↪o Fin r)
      ≤ Fintype.card (Finset (Fin r)) := Fintype.card_le_of_injective _ hinj
    _ = 2 ^ r := by simp [Fintype.card_fin]

private lemma orderEmb_id_le {k r : ℕ} (s : Fin k ↪o Fin r) (a : Fin k) : a.1 ≤ (s a).1 := by
  rcases a with ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt : (s ⟨n, by omega⟩).1 < (s ⟨n + 1, hn⟩).1 :=
      s.strictMono (show (⟨n, by omega⟩ : Fin k) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
    have hprev : n ≤ (s ⟨n, by omega⟩).1 := ih (by omega)
    dsimp only
    omega

private lemma ssrShiftExponent_bound (m n : ℕ) :
    2 ^ (min m n) * (min m n) ^ (2 * min m n) * m ^ (min m n * min m n) *
        n ^ (min m n * min m n) <
      2 ^ ssrShiftExponent m n := by
  set r := min m n
  have hr : r ≤ 2 ^ r := le_of_lt Nat.lt_two_pow_self
  have hm : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
  have hn : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
  have h1 : r ^ (2 * r) ≤ 2 ^ (2 * r * r) := by
    calc r ^ (2 * r) ≤ (2 ^ r) ^ (2 * r) := Nat.pow_le_pow_left hr _
      _ = 2 ^ (r * (2 * r)) := (pow_mul 2 r (2 * r)).symm
      _ = 2 ^ (2 * r * r) := by ring_nf
  have h2 : m ^ (r * r) ≤ 2 ^ (r * r * m) := by
    calc m ^ (r * r) ≤ (2 ^ m) ^ (r * r) := Nat.pow_le_pow_left hm _
      _ = 2 ^ (m * (r * r)) := (pow_mul 2 m (r * r)).symm
      _ = 2 ^ (r * r * m) := by ring_nf
  have h3 : n ^ (r * r) ≤ 2 ^ (r * r * n) := by
    calc n ^ (r * r) ≤ (2 ^ n) ^ (r * r) := Nat.pow_le_pow_left hn _
      _ = 2 ^ (n * (r * r)) := (pow_mul 2 n (r * r)).symm
      _ = 2 ^ (r * r * n) := by ring_nf
  calc 2 ^ r * r ^ (2 * r) * m ^ (r * r) * n ^ (r * r)
      ≤ 2 ^ r * 2 ^ (2 * r * r) * 2 ^ (r * r * m) * 2 ^ (r * r * n) := by
        gcongr
    _ = 2 ^ (r + 2 * r * r + r * r * (m + n)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
    _ < 2 ^ (r + 2 * r * r + r * r * (m + n) + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
    _ = 2 ^ ssrShiftExponent m n := rfl

/-! ### 6. Main Strict Sign Regularity and Bit-Size Theorems -/

/-- `polySSRMatrixInt m n signs` is strictly sign regular with any sign signature `e` agreeing
with `signs` on $1 \le k \le \min(m, n)$. -/
theorem isStrictlySignRegular_polySSRMatrixInt (m n : ℕ) (e : ℕ → ℤ) (he : IsSignSignature e)
    (signs : List Bool)
    (hsigns : ∀ k, 1 ≤ k → k ≤ min m n → signs.getD (k - 1) true = decide (e k = 1)) :
    IsStrictlySignRegular e (polySSRMatrixInt m n signs) := by
  intro k hk row col
  set r := min m n
  set B := ssrShiftExponent m n
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective row row.injective
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective col col.injective
  have hkr : k ≤ r := le_min hkm hkn
  have hm1 : 1 ≤ m := le_trans hk hkm
  have hn1 : 1 ≤ n := le_trans hk hkn
  rw [minor_polySSRMatrixInt_eq_sum]
  let s₀ : Fin k ↪o Fin r := contiguousEmb k 0 (by omega)
  let term : (Fin k ↪o Fin r) → ℤ := fun s ↦
    (∏ a : Fin k, ssrDiag m n signs (s a)) *
      minor (vandermondeInt m r) row s *
      minor (vandermondeInt n r) col s
  let expSum : (Fin k ↪o Fin r) → ℕ := fun s ↦ ∑ a : Fin k, (r - 1 - (s a).1)
  have hprod_diag : ∀ s : Fin k ↪o Fin r,
      ∏ a : Fin k, ssrDiag m n signs (s a) =
        (∏ a : Fin k, ssrDiagSign signs (s a).1) * (2 : ℤ) ^ (B * expSum s) := by
    intro s
    simp only [ssrDiag, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, expSum,
      ← Finset.mul_sum]
    rfl
  have hlead : ((2 : ℤ) ^ (B * expSum s₀)) ≤ e k * term s₀ := by
    dsimp only [term]
    rw [hprod_diag s₀]
    have hs₀_sign : ∏ a : Fin k, ssrDiagSign signs (s₀ a).1 = e k := by
      simpa [s₀] using prod_ssrDiagSign_eq he hsigns hk hkr
    rw [hs₀_sign]
    have he2 : e k * e k = 1 := by rcases he hk with h | h <;> rw [h] <;> ring
    have hU : 1 ≤ minor (vandermondeInt m r) row s₀ := one_le_minor_vandermondeInt hk row s₀
    have hV : 1 ≤ minor (vandermondeInt n r) col s₀ := one_le_minor_vandermondeInt hk col s₀
    have hUV : 1 ≤ minor (vandermondeInt m r) row s₀ * minor (vandermondeInt n r) col s₀ := by
      nlinarith
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (B * expSum s₀) := by positivity
    calc (2 : ℤ) ^ (B * expSum s₀)
        = (2 : ℤ) ^ (B * expSum s₀) * 1 := (mul_one _).symm
      _ ≤ (2 : ℤ) ^ (B * expSum s₀) *
            (minor (vandermondeInt m r) row s₀ * minor (vandermondeInt n r) col s₀) :=
          mul_le_mul_of_nonneg_left hUV (le_of_lt h2pos)
      _ = (e k * e k) * ((2 : ℤ) ^ (B * expSum s₀) *
            (minor (vandermondeInt m r) row s₀ * minor (vandermondeInt n r) col s₀)) := by
          rw [he2, one_mul]
      _ = e k * (e k * (2 : ℤ) ^ (B * expSum s₀) *
            minor (vandermondeInt m r) row s₀ * minor (vandermondeInt n r) col s₀) := by ring
  have htail_lt :
      (∑ s ∈ Finset.univ.erase s₀, (term s).natAbs) < 2 ^ (B * expSum s₀) := by
    by_cases hne : (Finset.univ.erase s₀ : Finset (Fin k ↪o Fin r)).Nonempty
    · have hexp_lt : ∀ s ∈ Finset.univ.erase s₀, expSum s + 1 ≤ expSum s₀ := by
        intro s hs
        have hsne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
        have hex : ∃ a : Fin k, a.1 < (s a).1 := by
          by_contra hall
          push Not at hall
          apply hsne
          ext a
          have hle := orderEmb_id_le s a
          have hge := hall a
          change (s a).1 = 0 + a.1
          omega
        rcases hex with ⟨a₀, ha₀⟩
        have hlt : expSum s < expSum s₀ := by
          refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
          · have hle := orderEmb_id_le s a
            change r - 1 - (s a).1 ≤ r - 1 - (0 + a.1)
            omega
          · have _ha₀r := (s a₀).2
            change r - 1 - (s a₀).1 < r - 1 - (0 + a₀.1)
            omega
        omega
      rcases hne with ⟨s₁, hs₁⟩
      have hE0_pos : 1 ≤ expSum s₀ := by
        have := hexp_lt s₁ hs₁
        omega
      let M : ℕ := r ^ (2 * r) * m ^ (r * r) * n ^ (r * r)
      have hterm_le : ∀ s ∈ Finset.univ.erase s₀,
          (term s).natAbs ≤ 2 ^ (B * (expSum s₀ - 1)) * M := by
        intro s hs
        dsimp only [term]
        rw [hprod_diag s, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
        have hsgn : (∏ a : Fin k, ssrDiagSign signs (s a).1).natAbs = 1 := by
          have h1 : ∀ a : Fin k, (ssrDiagSign signs (s a).1).natAbs = 1 :=
            fun a ↦ natAbs_ssrDiagSign signs (s a).1
          rw [← Nat.cast_inj (R := ℤ)]
          simp only [Int.natCast_natAbs, abs_prod, Nat.cast_one]
          refine Finset.prod_eq_one fun a _ ↦ ?_
          rw [← Int.natCast_natAbs, h1 a]; rfl
        have hpow_nat : ((2 : ℤ) ^ (B * expSum s)).natAbs = 2 ^ (B * expSum s) := by
          rw [Int.natAbs_pow]; rfl
        rw [hsgn, one_mul, hpow_nat]
        have hU := natAbs_minor_vandermondeInt_le hkr hm1 row s
        have hV := natAbs_minor_vandermondeInt_le hkr hn1 col s
        have hpow_le : 2 ^ (B * expSum s) ≤ 2 ^ (B * (expSum s₀ - 1)) :=
          Nat.pow_le_pow_right (by decide : 0 < 2)
            (Nat.mul_le_mul_left B (by have := hexp_lt s hs; omega))
        calc 2 ^ (B * expSum s) * (minor (vandermondeInt m r) row s).natAbs *
              (minor (vandermondeInt n r) col s).natAbs
            ≤ 2 ^ (B * (expSum s₀ - 1)) * (r ^ r * m ^ (r * r)) * (r ^ r * n ^ (r * r)) := by
              gcongr
          _ = 2 ^ (B * (expSum s₀ - 1)) * M := by
              dsimp only [M]
              rw [show 2 * r = r + r by omega, pow_add]
              ring
      calc ∑ s ∈ Finset.univ.erase s₀, (term s).natAbs
          ≤ ∑ _s ∈ Finset.univ.erase s₀, (2 ^ (B * (expSum s₀ - 1)) * M) :=
            Finset.sum_le_sum hterm_le
        _ = (Finset.univ.erase s₀).card * (2 ^ (B * (expSum s₀ - 1)) * M) := by simp
        _ ≤ 2 ^ r * (2 ^ (B * (expSum s₀ - 1)) * M) := by
            have hcard : (Finset.univ.erase s₀).card ≤ 2 ^ r :=
              (Finset.card_le_univ _).trans (card_orderEmb_le_two_pow k r)
            exact Nat.mul_le_mul_right _ hcard
        _ = 2 ^ (B * (expSum s₀ - 1)) * (2 ^ r * M) := by ring
        _ < 2 ^ (B * (expSum s₀ - 1)) * 2 ^ B := by
            refine Nat.mul_lt_mul_of_pos_left ?_ (by positivity)
            simpa [M, r, B, mul_assoc] using ssrShiftExponent_bound m n
        _ = 2 ^ (B * expSum s₀) := by
            rw [← pow_add]
            congr 1
            have : expSum s₀ - 1 + 1 = expSum s₀ := Nat.sub_add_cancel hE0_pos
            calc B * (expSum s₀ - 1) + B = B * (expSum s₀ - 1 + 1) := by ring
              _ = B * expSum s₀ := by rw [this]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hsplit :
      e k * ∑ s : Fin k ↪o Fin r, term s =
        e k * term s₀ + ∑ s ∈ Finset.univ.erase s₀, e k * term s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), mul_add, Finset.mul_sum]
  change 0 < e k * ∑ s : Fin k ↪o Fin r, term s
  rw [hsplit]
  have htail_abs :
      (∑ s ∈ Finset.univ.erase s₀, e k * term s).natAbs < 2 ^ (B * expSum s₀) := by
    calc (∑ s ∈ Finset.univ.erase s₀, e k * term s).natAbs
        ≤ ∑ s ∈ Finset.univ.erase s₀, (e k * term s).natAbs := natAbs_sum_le_sum_natAbs _ _
      _ = ∑ s ∈ Finset.univ.erase s₀, (term s).natAbs := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Int.natAbs_mul]
          rcases he hk with h | h <;> simp [h]
      _ < 2 ^ (B * expSum s₀) := htail_lt
  have htail_int :
      -((2 : ℤ) ^ (B * expSum s₀)) < ∑ s ∈ Finset.univ.erase s₀, e k * term s := by
    have hlt_z : (((∑ s ∈ Finset.univ.erase s₀, e k * term s).natAbs : ℕ) : ℤ) <
        (2 : ℤ) ^ (B * expSum s₀) := by
      exact_mod_cast htail_abs
    rw [Int.natCast_natAbs] at hlt_z
    have hneg := neg_le_abs (∑ s ∈ Finset.univ.erase s₀, e k * term s)
    linarith
  linarith

/-- `polySSRMatrixRat m n signs` is strictly sign regular with any sign signature `e` agreeing
with `signs` on $1 \le k \le \min(m, n)$. -/
theorem isStrictlySignRegular_polySSRMatrixRat (m n : ℕ) (e : ℕ → ℤ) (he : IsSignSignature e)
    (signs : List Bool)
    (hsigns : ∀ k, 1 ≤ k → k ≤ min m n → signs.getD (k - 1) true = decide (e k = 1)) :
    IsStrictlySignRegular e (polySSRMatrixRat m n signs) := by
  intro k hk row col
  have hInt : (0 : ℤ) < e k * minor (polySSRMatrixInt m n signs) row col := by
    simpa only [Int.cast_id] using
      isStrictlySignRegular_polySSRMatrixInt m n e he signs hsigns hk row col
  rw [polySSRMatrixRat, minor_map_intCast_rat]
  exact_mod_cast hInt

/-- Polynomial bit-size bound for every entry of `polySSRMatrixInt m n signs`. -/
theorem natAbs_polySSRMatrixInt_lt (m n : ℕ) (signs : List Bool) (i : Fin m) (j : Fin n) :
    (polySSRMatrixInt m n signs i j).natAbs <
      2 ^ ((min m n + 1) * (ssrShiftExponent m n + m + n + 1)) := by
  set r := min m n
  set B := ssrShiftExponent m n
  rw [polySSRMatrixInt_apply]
  calc (∑ t ∈ Finset.range r,
          ssrDiagSign signs t * (((i.1 + 1 : ℤ) * (j.1 + 1 : ℤ)) ^ t) *
            (2 : ℤ) ^ (B * (r - 1 - t))).natAbs
      ≤ ∑ t ∈ Finset.range r,
          (ssrDiagSign signs t * (((i.1 + 1 : ℤ) * (j.1 + 1 : ℤ)) ^ t) *
            (2 : ℤ) ^ (B * (r - 1 - t))).natAbs := natAbs_sum_le_sum_natAbs _ _
    _ ≤ ∑ _t ∈ Finset.range r, 2 ^ (r * (B + m + n)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have htr : t < r := Finset.mem_range.mp ht
        rw [Int.natAbs_mul, Int.natAbs_mul, natAbs_ssrDiagSign, one_mul,
          Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow]
        have hi_abs : (i.1 + 1 : ℤ).natAbs = i.1 + 1 := by omega
        have hj_abs : (j.1 + 1 : ℤ).natAbs = j.1 + 1 := by omega
        rw [hi_abs, hj_abs]
        have h2abs : (2 : ℤ).natAbs = 2 := rfl
        rw [h2abs]
        have hmn_le : (i.1 + 1) * (j.1 + 1) ≤ 2 ^ (m + n) := by
          rw [pow_add]
          exact Nat.mul_le_mul (Nat.le_trans i.2 Nat.lt_two_pow_self.le)
            (Nat.le_trans j.2 Nat.lt_two_pow_self.le)
        have hpow1 : ((i.1 + 1) * (j.1 + 1)) ^ t ≤ 2 ^ (r * (m + n)) := by
          calc ((i.1 + 1) * (j.1 + 1)) ^ t
              ≤ (2 ^ (m + n)) ^ t := Nat.pow_le_pow_left hmn_le t
            _ = 2 ^ ((m + n) * t) := (pow_mul 2 (m + n) t).symm
            _ ≤ 2 ^ (r * (m + n)) :=
                Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
        have hpow2 : 2 ^ (B * (r - 1 - t)) ≤ 2 ^ (r * B) := by
          have hle : r - 1 - t ≤ r := (Nat.sub_le (r - 1) t).trans (Nat.sub_le r 1)
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
        calc ((i.1 + 1) * (j.1 + 1)) ^ t * 2 ^ (B * (r - 1 - t))
            ≤ 2 ^ (r * (m + n)) * 2 ^ (r * B) := Nat.mul_le_mul hpow1 hpow2
          _ = 2 ^ (r * (B + m + n)) := by
              rw [← pow_add]; congr 1; ring
    _ = r * 2 ^ (r * (B + m + n)) := by simp
    _ < 2 ^ r * 2 ^ (r * (B + m + n)) :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2 ^ (r * (B + m + n + 1)) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((r + 1) * (B + m + n + 1)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ (Nat.le_succ r))

/-! ### 7. Polynomial-Time Computability of SSR Matrix Entries -/

section PolyTimeEntry

open Computability

private abbrev SSRQuery : Type := ((ℕ × ℕ) × List Bool) × (ℕ × ℕ)

private abbrev encodeSSRQuery : SSRQuery → List (((Unit ⊕ Unit) ⊕ Bool) ⊕ (Unit ⊕ Unit)) :=
  encodeProdList
    (encodeProdList
      (encodeProdList unaryUnit unaryUnit)
      (id : List Bool → List Bool))
    (encodeProdList unaryUnit unaryUnit)

private lemma to_raw {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma of_raw {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma list_prod_map_range_const (a t : ℕ) :
    ((List.range t).map fun _ ↦ a).prod = a ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp [pow_succ]

private lemma list_sum_map_range_eq_finset {α : Type*} [AddCommMonoid α] (f : ℕ → α) (r : ℕ) :
    ((List.range r).map f).sum = ∑ t ∈ Finset.range r, f t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma getD_true_eq_ite (l : List Bool) (k : ℕ) :
    l.getD k true = if decide (k < l.length) then l.getD k false else true := by
  by_cases h : k < l.length
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

private lemma computableInPolyTime_ssrTerm :
    ComputableInPolyTime (encodeProdList encodeSSRQuery unaryUnit) encodeBinaryInt
      (fun p : SSRQuery × ℕ ↦
        ssrDiagSign p.1.1.2 p.2 *
          (((p.1.2.1 + 1 : ℤ) * (p.1.2.2 + 1 : ℤ)) ^ p.2) *
          (2 : ℤ) ^ (ssrShiftExponent p.1.1.1.1 p.1.1.1.2 *
            (min p.1.1.1.1 p.1.1.1.2 - 1 - p.2))) := by
  let ea := encodeProdList encodeSSRQuery unaryUnit
  have hq : ComputableInPolyTime ea encodeSSRQuery Prod.fst :=
    computableInPolyTime_fst encodeSSRQuery unaryUnit
  have ht : ComputableInPolyTime ea unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeSSRQuery unaryUnit
  have hm : ComputableInPolyTime ea unaryUnit (fun p : SSRQuery × ℕ ↦ p.1.1.1.1) :=
    hq.comp ((computableInPolyTime_fst _ _).comp
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)))
  have hn : ComputableInPolyTime ea unaryUnit (fun p : SSRQuery × ℕ ↦ p.1.1.1.2) :=
    hq.comp ((computableInPolyTime_fst _ _).comp
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)))
  have hsigns : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun p : SSRQuery × ℕ ↦ p.1.1.2) :=
    hq.comp ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _))
  have hi : ComputableInPolyTime ea unaryUnit (fun p : SSRQuery × ℕ ↦ p.1.2.1) :=
    hq.comp ((computableInPolyTime_snd _ _).comp (computableInPolyTime_fst _ _))
  have hj : ComputableInPolyTime ea unaryUnit (fun p : SSRQuery × ℕ ↦ p.1.2.2) :=
    hq.comp ((computableInPolyTime_snd _ _).comp (computableInPolyTime_snd _ _))
  have hadd {f g : SSRQuery × ℕ → ℕ}
      (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
      ComputableInPolyTime ea unaryUnit (fun p ↦ f p + g p) :=
    (hf.prodMk hg).comp computableInPolyTime_add_unary
  have hmul {f g : SSRQuery × ℕ → ℕ}
      (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
      ComputableInPolyTime ea unaryUnit (fun p ↦ f p * g p) :=
    (hf.prodMk hg).comp computableInPolyTime_mul_unary
  have hsub {f g : SSRQuery × ℕ → ℕ}
      (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
      ComputableInPolyTime ea unaryUnit (fun p ↦ f p - g p) :=
    (hf.prodMk hg).comp computableInPolyTime_sub_unary
  have hconstN (c : ℕ) : ComputableInPolyTime ea unaryUnit (fun _ : SSRQuery × ℕ ↦ c) :=
    computableInPolyTime_const ea unaryUnit c
  have hr : ComputableInPolyTime ea unaryUnit
      (fun p : SSRQuery × ℕ ↦ min p.1.1.1.1 p.1.1.1.2) :=
    (ComputableInPolyTime.ite ((hm.prodMk hn).comp computableInPolyTime_le_unary) hm hn).of_eq
      fun p ↦ by
        by_cases h : p.1.1.1.1 ≤ p.1.1.1.2
        · simp [h]
        · simp [h, Nat.min_eq_right (le_of_not_ge h)]
  have hB : ComputableInPolyTime ea unaryUnit
      (fun p : SSRQuery × ℕ ↦ ssrShiftExponent p.1.1.1.1 p.1.1.1.2) := by
    have hrr := hmul hr hr
    have h1 := hadd hr (hmul (hmul (hconstN 2) hr) hr)
    have h2 := hadd h1 (hmul hrr (hadd hm hn))
    exact (hadd h2 (hconstN 1)).of_eq fun p ↦ rfl
  have hshift : ComputableInPolyTime ea unaryUnit
      (fun p : SSRQuery × ℕ ↦
        ssrShiftExponent p.1.1.1.1 p.1.1.1.2 * (min p.1.1.1.1 p.1.1.1.2 - 1 - p.2)) :=
    hmul hB (hsub (hsub hr (hconstN 1)) ht)
  have hbaseNat : ComputableInPolyTime ea encodeBinaryNat
      (fun p : SSRQuery × ℕ ↦ (p.1.2.1 + 1) * (p.1.2.2 + 1)) :=
    (hmul (hadd hi (hconstN 1)) (hadd hj (hconstN 1))).comp
      computableInPolyTime_unaryUnit_to_binaryNat
  have hpowList : ComputableInPolyTime ea encodeBinaryNatList
      (fun p : SSRQuery × ℕ ↦ (List.range p.2).map fun _ ↦ (p.1.2.1 + 1) * (p.1.2.2 + 1)) := by
    have hbuild := computableInPolyTime_framedBoolLists_build ht
      (to_raw ((computableInPolyTime_fst ea unaryUnit).comp hbaseNat))
    exact of_raw (hbuild.of_eq fun p ↦ by
      rw [encodeBinaryNatList_eq_encodeFramedBoolLists, List.map_map]
      rfl)
  have hpowNat : ComputableInPolyTime ea encodeBinaryNat
      (fun p : SSRQuery × ℕ ↦ ((p.1.2.1 + 1) * (p.1.2.2 + 1)) ^ p.2) :=
    (hpowList.comp computableInPolyTime_binaryNatList_prod).of_eq fun p ↦
      list_prod_map_range_const _ _
  have hmagNat : ComputableInPolyTime ea encodeBinaryNat
      (fun p : SSRQuery × ℕ ↦
        ((p.1.2.1 + 1) * (p.1.2.2 + 1)) ^ p.2 *
          2 ^ (ssrShiftExponent p.1.1.1.1 p.1.1.1.2 * (min p.1.1.1.1 p.1.1.1.2 - 1 - p.2))) :=
    (hpowNat.prodMk hshift).comp computableInPolyTime_binaryNat_shiftLeft_unary
  have hmagInt : ComputableInPolyTime ea encodeBinaryInt
      (fun p : SSRQuery × ℕ ↦
        ((((p.1.2.1 + 1) * (p.1.2.2 + 1)) ^ p.2 *
          2 ^ (ssrShiftExponent p.1.1.1.1 p.1.1.1.2 *
            (min p.1.1.1.1 p.1.1.1.2 - 1 - p.2)) : ℕ) : ℤ)) :=
    hmagNat.comp computableInPolyTime_int_ofNat
  have hgetDTrue : ∀ (idx : SSRQuery × ℕ → ℕ),
      ComputableInPolyTime ea unaryUnit idx →
      ComputableInPolyTime ea encodeBool (fun p ↦ p.1.1.2.getD (idx p) true) := by
    intro idx hidx
    have hlen : ComputableInPolyTime ea unaryUnit (fun p : SSRQuery × ℕ ↦ p.1.1.2.length) :=
      hsigns.comp (computableInPolyTime_length (id : List Bool → List Bool))
    have hlt := (hidx.prodMk hlen).comp computableInPolyTime_lt_unary
    have hget := (hsigns.prodMk hidx).comp computableInPolyTime_list_getD
    exact (ComputableInPolyTime.ite hlt hget
      (computableInPolyTime_const ea encodeBool true)).of_eq
      fun p ↦ (getD_true_eq_ite p.1.1.2 (idx p)).symm
  have hs0 : ComputableInPolyTime ea encodeBool (fun p : SSRQuery × ℕ ↦ p.1.1.2.getD 0 true) :=
    hgetDTrue (fun _ ↦ 0) (hconstN 0)
  have hst : ComputableInPolyTime ea encodeBool (fun p : SSRQuery × ℕ ↦ p.1.1.2.getD p.2 true) :=
    hgetDTrue Prod.snd ht
  have hst1 : ComputableInPolyTime ea encodeBool
      (fun p : SSRQuery × ℕ ↦ p.1.1.2.getD (p.2 - 1) true) :=
    hgetDTrue (fun p ↦ p.2 - 1) (hsub ht (hconstN 1))
  have hsignPos : ComputableInPolyTime ea encodeBool
      (fun p : SSRQuery × ℕ ↦
        if decide (p.2 = 0) then p.1.1.2.getD 0 true
        else (p.1.1.2.getD p.2 true == p.1.1.2.getD (p.2 - 1) true)) :=
    ComputableInPolyTime.ite ((ht.prodMk (hconstN 0)).comp computableInPolyTime_eq_unary)
      hs0 (hst.beq_bool hst1)
  have hnegMagInt := hmagInt.comp computableInPolyTime_binaryInt_neg
  refine (ComputableInPolyTime.ite hsignPos hmagInt hnegMagInt).of_eq fun p ↦ ?_
  dsimp only [Function.comp_apply]
  have hcast :
      ((((p.1.2.1 + 1) * (p.1.2.2 + 1)) ^ p.2 *
          2 ^ (ssrShiftExponent p.1.1.1.1 p.1.1.1.2 *
            (min p.1.1.1.1 p.1.1.1.2 - 1 - p.2)) : ℕ) : ℤ) =
        (((p.1.2.1 + 1 : ℤ) * (p.1.2.2 + 1 : ℤ)) ^ p.2) *
          (2 : ℤ) ^ (ssrShiftExponent p.1.1.1.1 p.1.1.1.2 *
            (min p.1.1.1.1 p.1.1.1.2 - 1 - p.2)) := by
    push_cast; rfl
  rw [hcast]
  unfold ssrDiagSign ssrSigVal
  by_cases ht0 : p.2 = 0
  · simp only [ht0, decide_true, ↓reduceIte, Nat.sub_self]
    cases p.1.1.2.getD 0 true <;> simp
  · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    cases p.1.1.2.getD p.2 true <;> cases p.1.1.2.getD (p.2 - 1) true <;> simp

/-- The integer SSR matrix entry oracle is computable in polynomial time with unary dimensions
and binary integer output. -/
theorem computableInPolyTime_polySSREntryInt :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList
          (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit)
          (id : List Bool → List Bool))
        (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit))
      Computability.encodeBinaryInt
      (fun q : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦
        if h : q.2.1 < q.1.1.1 ∧ q.2.2 < q.1.1.2 then
          polySSRMatrixInt q.1.1.1 q.1.1.2 q.1.2 ⟨q.2.1, h.1⟩ ⟨q.2.2, h.2⟩
        else 0) := by
  have hm : ComputableInPolyTime encodeSSRQuery unaryUnit (fun q : SSRQuery ↦ q.1.1.1) :=
    (computableInPolyTime_fst _ _).comp
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _))
  have hn : ComputableInPolyTime encodeSSRQuery unaryUnit (fun q : SSRQuery ↦ q.1.1.2) :=
    (computableInPolyTime_fst _ _).comp
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _))
  have hi : ComputableInPolyTime encodeSSRQuery unaryUnit (fun q : SSRQuery ↦ q.2.1) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_fst _ _)
  have hj : ComputableInPolyTime encodeSSRQuery unaryUnit (fun q : SSRQuery ↦ q.2.2) :=
    (computableInPolyTime_snd _ _).comp (computableInPolyTime_snd _ _)
  have hr : ComputableInPolyTime encodeSSRQuery unaryUnit
      (fun q : SSRQuery ↦ min q.1.1.1 q.1.1.2) :=
    (ComputableInPolyTime.ite ((hm.prodMk hn).comp computableInPolyTime_le_unary) hm hn).of_eq
      fun q ↦ by
        by_cases h : q.1.1.1 ≤ q.1.1.2
        · simp [h]
        · simp [h, Nat.min_eq_right (le_of_not_ge h)]
  have hlist : ComputableInPolyTime encodeSSRQuery encodeBinaryIntList
      (fun q : SSRQuery ↦
        (List.range (min q.1.1.1 q.1.1.2)).map fun t ↦
          ssrDiagSign q.1.2 t * (((q.2.1 + 1 : ℤ) * (q.2.2 + 1 : ℤ)) ^ t) *
            (2 : ℤ) ^ (ssrShiftExponent q.1.1.1 q.1.1.2 * (min q.1.1.1 q.1.1.2 - 1 - t))) := by
    have hbuild := computableInPolyTime_framedBoolLists_build hr
      (to_raw computableInPolyTime_ssrTerm)
    exact of_raw (hbuild.of_eq fun q ↦ by
      rw [encodeBinaryIntList_def, List.map_map]
      rfl)
  have hsum := hlist.comp computableInPolyTime_binaryIntList_sum
  have hcond : ComputableInPolyTime encodeSSRQuery encodeBool
      (fun q : SSRQuery ↦ decide (q.2.1 < q.1.1.1) && decide (q.2.2 < q.1.1.2)) :=
    ((hi.prodMk hm).comp computableInPolyTime_lt_unary).and
      ((hj.prodMk hn).comp computableInPolyTime_lt_unary)
  refine (ComputableInPolyTime.ite hcond hsum
    (computableInPolyTime_const encodeSSRQuery encodeBinaryInt 0)).of_eq fun q ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h : q.2.1 < q.1.1.1 ∧ q.2.2 < q.1.1.2
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, polySSRMatrixInt_apply]
    exact list_sum_map_range_eq_finset _ _
  · have hfalse : (decide (q.2.1 < q.1.1.1) && decide (q.2.2 < q.1.1.2)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      tauto
    simp [h, hfalse]

/-- The rational SSR matrix entry oracle is computable in polynomial time with unary dimensions
and binary rational output. -/
theorem computableInPolyTime_polySSREntryRat :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList
          (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit)
          (id : List Bool → List Bool))
        (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit))
      Computability.encodeBinaryRat
      (fun q : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦
        if h : q.2.1 < q.1.1.1 ∧ q.2.2 < q.1.1.2 then
          polySSRMatrixRat q.1.1.1 q.1.1.2 q.1.2 ⟨q.2.1, h.1⟩ ⟨q.2.2, h.2⟩
        else 0) := by
  let fInt : SSRQuery → ℤ := fun q ↦
    if h : q.2.1 < q.1.1.1 ∧ q.2.2 < q.1.1.2 then
      polySSRMatrixInt q.1.1.1 q.1.1.2 q.1.2 ⟨q.2.1, h.1⟩ ⟨q.2.2, h.2⟩
    else 0
  have hfInt : ComputableInPolyTime encodeSSRQuery encodeBinaryInt fInt :=
    computableInPolyTime_polySSREntryInt
  have hneg : ComputableInPolyTime encodeSSRQuery encodeBool (fun q ↦ decide (fInt q < 0)) :=
    hfInt.comp computableInPolyTime_int_isNeg
  have hmag : ComputableInPolyTime encodeSSRQuery (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat (fInt q).natAbs) :=
    to_raw (hfInt.comp computableInPolyTime_int_natAbs)
  refine (computableInPolyTime_encodeBinaryRat_int _ _ hneg hmag).of_eq fun q ↦ ?_
  have hcast :
      (if decide (fInt q < 0) then -((fInt q).natAbs : ℚ) else ((fInt q).natAbs : ℚ)) =
        (fInt q : ℚ) := by
    by_cases hlt : fInt q < 0
    · simp only [hlt, decide_true, ↓reduceIte]
      have hz : -((fInt q).natAbs : ℤ) = fInt q := by omega
      rw [← Int.cast_natCast, ← Int.cast_neg, hz]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hz : ((fInt q).natAbs : ℤ) = fInt q := by omega
      rw [← Int.cast_natCast, hz]
  rw [hcast]
  dsimp only [fInt]
  split_ifs <;> simp

end PolyTimeEntry

end Papers.arxiv_2103_08742
