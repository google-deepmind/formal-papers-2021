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
public import Papers.arxiv_2101_10985.MixedDiscriminant

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Majorization

/-!
# Classical Simulation of Noisy Quantum Channels

Formalizes Section 2 (``) and the `δ`-noisy channel equivalence of Section 3 in
Péter E. Frenkel, *Classical simulations of communication channels* (`arXiv:2101.10985v4`),
including the von Neumann trace inequality for Hermitian matrices, majorization membership in
convex permutation-invariant sets, Farkas duality for single-input POVM decompositions, and
Theorem 2.4 (``).

## Main declarations
- `Papers.arxiv_2101_10985.re_trace_mul_ge_sum_eigenvaluesInc_mul_rev`:
  von Neumann / Ruhe trace lower bound `∑ m, λ_m μ_{n-1-m} ≤ Re tr(E ρ)` for Hermitian matrices.
- `Papers.arxiv_2101_10985.mem_of_sorted_prefixSum_ge_of_sum_eq`:
  majorization membership criterion for convex permutation-invariant subsets of `ℝ^n`.
- `Papers.arxiv_2101_10985.exists_kNoisy_classical_decomposition`:
  Farkas decomposition of `(Re tr(E_i ρ))` over `K`-noisy classical states with mixed
  discriminant weights.
- `Papers.arxiv_2101_10985.fixedInputCanSimulate_multiNoisyQuantum_multiNoisyClassical`:
  Theorem 2.4 (``), `(K_1, ..., K_l)`-noisy quantum channels can be simulated by
  `(K_1, ..., K_l)`-noisy classical channels.
- `Papers.arxiv_2101_10985.canSimulate_kNoisyQuantum_kNoisyClassical`,
  `Papers.arxiv_2101_10985.channelEquiv_kNoisyQuantum_kNoisyClassical`:
  simulation and equivalence of `K`-noisy quantum and classical channels.
- `Papers.arxiv_2101_10985.channelEquiv_deltaQuantum_deltaClassical`:
  equivalence of `δ`-noisy quantum and classical channels for `0 < n` and `0 ≤ δ ≤ 1`.

## Source correspondence
- `re_trace_mul_ge_sum_eigenvaluesInc_mul_rev`: `main.tex`,
  Section 2 (line 367, von Neumann's inequality).
- `mem_of_sorted_prefixSum_ge_of_sum_eq`: `main.tex`,
  Section 2 (line 351).
- `exists_kNoisy_classical_decomposition`,
  `fixedInputCanSimulate_multiNoisyQuantum_multiNoisyClassical`,
  `canSimulate_kNoisyQuantum_kNoisyClassical`,
  `channelEquiv_kNoisyQuantum_kNoisyClassical`:
  `main.tex`, Section 2, Theorem 2.4 (``,
  lines 341–370).
- `channelEquiv_deltaQuantum_deltaClassical`: `main.tex`,
  Section 3 (lines 383–385).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2101_10985

open scoped BigOperators Matrix ComplexOrder

public section

/-! ### Finite Index Helpers and Von Neumann Trace Inequality -/

private lemma card_filter_Ico {n : ℕ} (a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b).card = b - a :=
  (Finset.card_bij (s := Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b)
    (t := Finset.Ico a b) (fun i _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩)).trans
    (Nat.card_Ico a b)

private noncomputable def revEigenEquiv (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _)))

private lemma eigenvalues_revEigenEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (m : Fin n) :
    hA.eigenvalues (revEigenEquiv n m) =
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) := by
  simp [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues, revEigenEquiv]

private lemma exists_unitary_diag_eigenvaluesInc {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ A = U * Matrix.diagonal
      (fun m : Fin n ↦ ((hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) : ℝ) : ℂ)) *
        Uᴴ := by
  let e := revEigenEquiv n
  let U0 : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let U : Matrix (Fin n) (Fin n) ℂ := U0.submatrix id e
  have hU0 : U0 * (U0)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU0' : (U0)ᴴ * U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.submatrix_apply, id_eq]
    exact (Equiv.sum_comp e fun i ↦ U0 a i * star (U0 b i)).trans (congrFun (congrFun hU0 a) b)
  have hUU' : Uᴴ * U = 1 := by
    ext m₁ m₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.submatrix_apply, id_eq]
    change ((U0)ᴴ * U0) (e m₁) (e m₂) = (1 : Matrix (Fin n) (Fin n) ℂ) m₁ m₂
    rw [hU0', Matrix.one_apply, Matrix.one_apply]; simp only [e.injective.eq_iff]
  have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  refine ⟨U, hUU, hUU', ?_⟩; ext a b
  have hab := congrFun (congrFun hspec a) b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, U, Matrix.submatrix_apply, id_eq]
    at hab ⊢
  rw [hab]; symm
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
    (Equiv.sum_comp e fun i ↦ U0 a i * ((hA.eigenvalues i : ℝ) : ℂ) * star (U0 b i))
  dsimp only [e]; rw [eigenvalues_revEigenEquiv hA m]

private lemma telescope_fin_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    f i = f 0 + ∑ s : Fin m, (f s.succ - f s.castSucc) * if s.1 < i.1 then 1 else 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ k _ =>
    have hstep : ∀ s : Fin m,
        (f s.succ - f s.castSucc) * (if s.1 < (k.succ : ℕ) then (1 : ℝ) else 0) =
          (f s.succ - f s.castSucc) * (if s.1 < (k.castSucc : ℕ) then (1 : ℝ) else 0) +
            if s = k then f k.succ - f k.castSucc else 0 := fun s ↦ by
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases hsk : s = k
      · subst hsk; simp
      · have hlt : (s.1 < k.1 + 1) ↔ (s.1 < k.1) := by
          have hne : s.1 ≠ k.1 := fun h ↦ hsk (Fin.ext h); omega
        simp [hsk, hlt]
    rw [Fin.val_succ, ← add_zero (f k.succ)]
    have hsum : (∑ s : Fin m, (f s.succ - f s.castSucc) *
          if s.1 < (k.succ : ℕ) then (1 : ℝ) else 0) =
        (∑ s : Fin m, (f s.succ - f s.castSucc) *
          if s.1 < (k.castSucc : ℕ) then (1 : ℝ) else 0) + (f k.succ - f k.castSucc) := by
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change f k.succ + 0 = f 0 + ∑ s : Fin m, (f s.succ - f s.castSucc) *
      if s.1 < (k.succ : ℕ) then (1 : ℝ) else 0
    rw [hsum]; linarith

private lemma doubly_stochastic_sum_mono_mul_ge {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW_nn : ∀ j i, 0 ≤ W j i) (hW_row : ∀ j, ∑ i, W j i = 1)
    (hW_col : ∀ i, ∑ j, W j i = 1) {lam μ : Fin n → ℝ}
    (hlam : Monotone lam) (hμ : Monotone μ) :
    ∑ i : Fin n, lam i * μ i.rev ≤ ∑ j : Fin n, μ j * ∑ i : Fin n, lam i * W j i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a : Fin m → ℝ := fun s ↦ lam s.succ - lam s.castSucc
  let b : Fin m → ℝ := fun t ↦ μ t.succ - μ t.castSucc
  have ha : ∀ s, 0 ≤ a s := fun s ↦ sub_nonneg.mpr (hlam (Fin.castSucc_le_succ s))
  have hb : ∀ t, 0 ≤ b t := fun t ↦ sub_nonneg.mpr (hμ (Fin.castSucc_le_succ t))
  let A : Fin (m + 1) → ℝ := fun i ↦ ∑ s : Fin m, a s * if s.1 < i.1 then 1 else 0
  let B : Fin (m + 1) → ℝ := fun j ↦ ∑ t : Fin m, b t * if t.1 < j.1 then 1 else 0
  have hR : (∑ j : Fin (m + 1), μ j * ∑ i : Fin (m + 1), lam i * W j i) =
      ((m : ℝ) + 1) * (lam 0 * μ 0) + lam 0 * (∑ j, B j) + μ 0 * (∑ i, A i) +
        ∑ s : Fin m, ∑ t : Fin m, a s * b t *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ t.1 < j.1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ s.1 < i.1), W j i := by
    have h1 : (∑ j : Fin (m + 1), μ j * ∑ i : Fin (m + 1), lam i * W j i) =
        ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
          (W j i * (lam 0 * μ 0) + W j i * (lam 0 * B j) +
            W j i * (A i * μ 0) + W j i * (A i * B j)) :=
      Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).trans <|
        Finset.sum_congr rfl fun i _ ↦ by
          rw [telescope_fin_succ lam i, telescope_fin_succ μ j]; ring
    rw [h1]; simp_rw [Finset.sum_add_distrib]
    have ht1 : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), W j i * (lam 0 * μ 0)) =
        ((m : ℝ) + 1) * (lam 0 * μ 0) := by
      have hr : ∀ j : Fin (m + 1), (∑ i, W j i * (lam 0 * μ 0)) = lam 0 * μ 0 :=
        fun j ↦ by rw [← Finset.sum_mul, hW_row j, one_mul]
      simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have ht2 : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), W j i * (lam 0 * B j)) =
        lam 0 * ∑ j, B j := by simp_rw [← Finset.sum_mul, hW_row, one_mul, ← Finset.mul_sum]
    have ht3 : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), W j i * (A i * μ 0)) =
        μ 0 * ∑ i, A i := by
      rw [Finset.sum_comm]
      have hc : ∀ i : Fin (m + 1), (∑ j, W j i * (A i * μ 0)) = A i * μ 0 :=
        fun i ↦ by rw [← Finset.sum_mul, hW_col i, one_mul]
      simp_rw [hc, ← Finset.sum_mul, mul_comm]
    have ht4 : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), W j i * (A i * B j)) =
        ∑ s : Fin m, ∑ t : Fin m, a s * b t *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ t.1 < j.1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ s.1 < i.1), W j i := by
      have hexp : ∀ j i : Fin (m + 1), W j i * (A i * B j) = ∑ s : Fin m, ∑ t : Fin m,
          if t.1 < j.1 ∧ s.1 < i.1 then a s * b t * W j i else 0 := fun j i ↦ by
        dsimp only [A, B]; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hs : s.1 < i.1 <;> by_cases ht : t.1 < j.1 <;> simp [hs, ht, mul_assoc]; ring
      have hswap1 : ∀ j : Fin (m + 1), (∑ i : Fin (m + 1), W j i * (A i * B j)) =
          ∑ s : Fin m, ∑ t : Fin m, ∑ i : Fin (m + 1),
            if t.1 < j.1 ∧ s.1 < i.1 then a s * b t * W j i else 0 := fun j ↦ by
        simp_rw [hexp]; rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1))))]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1))))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1))))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hf : ∀ j : Fin (m + 1),
          (∑ i : Fin (m + 1), if t.1 < j.1 ∧ s.1 < i.1 then a s * b t * W j i else 0) =
            if t.1 < j.1 then a s * b t *
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ s.1 < i.1), W j i else 0 :=
        fun j ↦ by
          by_cases ht : t.1 < j.1
          · simp only [ht, true_and, ↓reduceIte, ← Finset.sum_filter, ← Finset.mul_sum]
          · simp [ht]
      simp_rw [hf, ← Finset.sum_filter, ← Finset.mul_sum]
    rw [ht1, ht2, ht3, ht4]
  have hL : (∑ i : Fin (m + 1), lam i * μ i.rev) =
      ((m : ℝ) + 1) * (lam 0 * μ 0) + lam 0 * (∑ j, B j) + μ 0 * (∑ i, A i) +
        ∑ s : Fin m, ∑ t : Fin m, a s * b t *
          ((Finset.univ.filter fun i : Fin (m + 1) ↦
            s.1 < i.1 ∧ t.1 < i.rev.1).card : ℝ) := by
    have h1 : (∑ i : Fin (m + 1), lam i * μ i.rev) =
        ∑ i : Fin (m + 1), (lam 0 * μ 0 + lam 0 * B i.rev + A i * μ 0 + A i * B i.rev) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [telescope_fin_succ lam i, telescope_fin_succ μ i.rev]; ring
    rw [h1]; simp_rw [Finset.sum_add_distrib]
    have ht1 : (∑ _ : Fin (m + 1), lam 0 * μ 0) = ((m : ℝ) + 1) * (lam 0 * μ 0) := by
      simp [Finset.sum_const]
    have ht2 : (∑ i : Fin (m + 1), lam 0 * B i.rev) = lam 0 * ∑ j, B j := by
      rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp Fin.revPerm B
    have ht3 : (∑ i : Fin (m + 1), A i * μ 0) = μ 0 * ∑ i, A i := by
      rw [← Finset.sum_mul, mul_comm]
    have ht4 : (∑ i : Fin (m + 1), A i * B i.rev) = ∑ s : Fin m, ∑ t : Fin m, a s * b t *
        ((Finset.univ.filter fun i : Fin (m + 1) ↦ s.1 < i.1 ∧ t.1 < i.rev.1).card : ℝ) := by
      have hexp : ∀ i : Fin (m + 1), A i * B i.rev = ∑ s : Fin m, ∑ t : Fin m, a s * b t *
          if s.1 < i.1 ∧ t.1 < i.rev.1 then (1 : ℝ) else 0 := fun i ↦ by
        dsimp only [A, B]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).trans <|
          Finset.sum_congr rfl fun t _ ↦ by by_cases hs : s.1 < i.1 <;> simp [hs]
      simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [ht1, ht2, ht3, ht4]
  rw [hL, hR]; gcongr with s _ t _
  · exact mul_nonneg (ha s) (hb t)
  · let As := Finset.univ.filter fun i : Fin (m + 1) ↦ s.1 < i.1
    let Bt := Finset.univ.filter fun j : Fin (m + 1) ↦ t.1 < j.1
    have hnn : 0 ≤ ∑ j ∈ Bt, ∑ i ∈ As, W j i :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hW_nn j i
    have hsplit : (∑ j ∈ Finset.univ \ Bt, ∑ i ∈ As, W j i) +
        (∑ j ∈ Bt, ∑ i ∈ As, W j i) = ∑ j : Fin (m + 1), ∑ i ∈ As, W j i :=
      Finset.sum_sdiff (Finset.subset_univ Bt)
    have htot : (∑ j : Fin (m + 1), ∑ i ∈ As, W j i) = (As.card : ℝ) := by
      rw [Finset.sum_comm]; simp_rw [hW_col, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcomp : (∑ j ∈ Finset.univ \ Bt, ∑ i ∈ As, W j i) ≤ ((Finset.univ \ Bt).card : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ As)
        fun i _ _ ↦ hW_nn j i).trans (by
          simp_rw [hW_row, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl)
    have hAs : As.card = m - s.1 := by
      have hf : As = Finset.univ.filter fun i : Fin (m + 1) ↦ s.1 + 1 ≤ i.1 ∧ i.1 < m + 1 := by
        ext i; simp only [As, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf, card_filter_Ico (s.1 + 1) (m + 1) le_rfl]; omega
    have hBt : (Finset.univ \ Bt).card = t.1 + 1 := by
      have hf : Finset.univ \ Bt =
          Finset.univ.filter fun j : Fin (m + 1) ↦ 0 ≤ j.1 ∧ j.1 < t.1 + 1 := by
        ext j; simp only [Bt, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf, card_filter_Ico 0 (t.1 + 1) (by omega), Nat.sub_zero]
    have hAB : (Finset.univ.filter fun i : Fin (m + 1) ↦ s.1 < i.1 ∧ t.1 < i.rev.1).card =
        (m - s.1) - (t.1 + 1) := by
      have hf : (Finset.univ.filter fun i : Fin (m + 1) ↦ s.1 < i.1 ∧ t.1 < i.rev.1) =
          Finset.univ.filter fun i : Fin (m + 1) ↦ s.1 + 1 ≤ i.1 ∧ i.1 < m - t.1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega
      rw [hf, card_filter_Ico (s.1 + 1) (m - t.1) (by omega)]; omega
    rw [hAB]
    by_cases hle : t.1 + 1 ≤ m - s.1
    · rw [Nat.cast_sub hle]
      have hAs' : (As.card : ℝ) = ((m - s.1 : ℕ) : ℝ) := congr_arg Nat.cast hAs
      have hBt' : ((Finset.univ \ Bt).card : ℝ) = ((t.1 + 1 : ℕ) : ℝ) := congr_arg Nat.cast hBt
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]; exact hnn

/-- **Von Neumann trace inequality**: for `n × n` Hermitian matrices `E` and `ρ`,
`∑ m, λ_m(E) μ_{n - 1 - m}(ρ) ≤ Re tr(E * ρ)`, where `λ` and `μ` are the eigenvalues in
nondecreasing order. -/
theorem re_trace_mul_ge_sum_eigenvaluesInc_mul_rev {n : ℕ}
    {E ρ : Matrix (Fin n) (Fin n) ℂ} (hE : E.IsHermitian) (hρ : ρ.IsHermitian) :
    ∑ m : Fin n,
        hE.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) *
          hρ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m.rev) ≤
      Complex.re (Matrix.trace (E * ρ)) := by
  let lam : Fin n → ℝ := fun m ↦ hE.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m)
  let μ : Fin n → ℝ := fun m ↦ hρ.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m)
  obtain ⟨U, hUU, hUU', hρ_eq⟩ := exists_unitary_diag_eigenvaluesInc hρ
  obtain ⟨V0, hV0V0, hV0'V0, hE_eq⟩ := exists_unitary_diag_eigenvaluesInc hE
  let V : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V0
  have hVV : V * Vᴴ = 1 := by
    calc V * Vᴴ = Uᴴ * (V0 * (V0)ᴴ) * U := by
          simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hV0V0, Matrix.mul_one, hUU']
  have hVV' : Vᴴ * V = 1 := by
    calc Vᴴ * V = (V0)ᴴ * (U * Uᴴ) * V0 := by
          simp [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hV0'V0]
  let D_E : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ ((lam i : ℝ) : ℂ)
  let D_ρ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j : Fin n ↦ ((μ j : ℝ) : ℂ)
  have htr : Matrix.trace (E * ρ) = Matrix.trace ((V * D_E * Vᴴ) * D_ρ) := by
    calc Matrix.trace (E * ρ) = Matrix.trace ((E * (U * D_ρ)) * Uᴴ) := by
          rw [hρ_eq]; simp only [D_ρ, μ, Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (E * (U * D_ρ))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᴴ * E * U) * D_ρ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((V * D_E * Vᴴ) * D_ρ) := by
          rw [hE_eq]; simp only [D_E, lam, V, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hre : Complex.re (Matrix.trace (E * ρ)) =
      ∑ j : Fin n, μ j * ∑ i : Fin n, lam i * Complex.normSq (V j i) := by
    rw [htr, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      Complex.re_sum, D_ρ, D_E]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (∑ i : Fin n, V j i * (lam i : ℂ) * star (V j i)) * (μ j : ℂ) =
        (μ j : ℂ) * ∑ i : Fin n, ((lam i * Complex.normSq (V j i) : ℝ) : ℂ) := by
      rw [mul_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : V j i * star (V j i) = ((Complex.normSq (V j i) : ℝ) : ℂ) := Complex.mul_conj _
      calc V j i * (lam i : ℂ) * star (V j i) = (lam i : ℂ) * (V j i * star (V j i)) := by ring
        _ = ((lam i * Complex.normSq (V j i) : ℝ) : ℂ) := by rw [hc]; push_cast; ring
    rw [hmul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  let W : Fin n → Fin n → ℝ := fun j i ↦ Complex.normSq (V j i)
  have hW_row : ∀ j, ∑ i, W j i = 1 := fun j ↦ by
    have hj := congr_arg Complex.re (congrFun (congrFun hVV j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Complex.re_sum] at hj
    rw [← hj]; exact Finset.sum_congr rfl fun i _ ↦ by
      have hc : V j i * star (V j i) = ((Complex.normSq (V j i) : ℝ) : ℂ) := Complex.mul_conj _
      rw [hc, Complex.ofReal_re]
  have hW_col : ∀ i, ∑ j, W j i = 1 := fun i ↦ by
    have hi := congr_arg Complex.re (congrFun (congrFun hVV' i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Complex.re_sum] at hi
    rw [← hi]; exact Finset.sum_congr rfl fun j _ ↦ by
      have hc : star (V j i) * V j i = ((Complex.normSq (V j i) : ℝ) : ℂ) :=
        (mul_comm _ _).trans (Complex.mul_conj _)
      rw [hc, Complex.ofReal_re]
  exact doubly_stochastic_sum_mono_mul_ge W (fun _ _ ↦ Complex.normSq_nonneg _) hW_row hW_col
    (fun _ _ hab ↦ hE.eigenvaluesInc_mono (Fin.le_def.mpr (by simpa using hab)))
    (fun _ _ hab ↦ hρ.eigenvaluesInc_mono (Fin.le_def.mpr (by simpa using hab)))

/-! ### Majorization Membership in Convex Permutation-Invariant Sets -/

private lemma prefixSum_comp_revPerm {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    TauCeti.prefixSum k (f ∘ Fin.revPerm) = (∑ j : Fin n, f j) - TauCeti.prefixSum (n - k) f := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  let Q : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < n - k
  have hPQ : ∑ i ∈ P, (f ∘ Fin.revPerm) i = ∑ j ∈ Q, f j :=
    Finset.sum_bij (fun i _ ↦ i.rev)
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; simp only [Q, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.val_rev]; omega)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨j.rev, by have := (Finset.mem_filter.mp hj).2; simp only [P, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.val_rev]; omega, Fin.rev_rev j⟩)
      (fun _ _ ↦ rfl)
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun j : Fin n ↦ j.1 < n - k) f
  dsimp only [Q] at hPQ; linarith

/-- If `K ⊆ ℝ^n` is convex and permutation-invariant, `μ ∈ K`, `∑ m, x m = ∑ m, μ m`, and
for every `r ≤ n` the first `r` coordinates of `μ` sum to at most the `r` smallest coordinates
of `x`, then `x ∈ K`. -/
theorem mem_of_sorted_prefixSum_ge_of_sum_eq {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_perm : IsPermInvariant K)
    {μ x : Fin n → ℝ} (hμ_mem : μ ∈ K) (hx_sum : ∑ m, x m = ∑ m, μ m)
    (hx_pref : ∀ r : ℕ, r ≤ n →
      TauCeti.prefixSum r μ ≤ TauCeti.prefixSum r (x ∘ Tuple.sort x)) :
    x ∈ K := by
  let y : Fin n → ℝ := μ ∘ Fin.revPerm
  let d : Fin n → ℝ := (x ∘ Tuple.sort x) ∘ Fin.revPerm
  have hy_mem : y ∈ K := hK_perm Fin.revPerm μ hμ_mem
  have hd_anti : Antitone d := fun _ _ hab ↦ Tuple.monotone_sort x (Fin.rev_le_rev.mpr hab)
  have hsum_dy : ∑ m, d m = ∑ m, y m := by
    have hd_sum : ∑ m, d m = ∑ m, x m :=
      (Equiv.sum_comp Fin.revPerm (x ∘ Tuple.sort x)).trans (Equiv.sum_comp (Tuple.sort x) x)
    have hy_sum : ∑ m, y m = ∑ m, μ m := Equiv.sum_comp Fin.revPerm μ
    rw [hd_sum, hy_sum, hx_sum]
  have hpref : ∀ k : ℕ, TauCeti.prefixSum k d ≤ TauCeti.prefixSum k y := fun k ↦ by
    by_cases hkn : k ≤ n
    · rw [prefixSum_comp_revPerm (x ∘ Tuple.sort x) hkn, prefixSum_comp_revPerm μ hkn]
      have htot : ∑ j : Fin n, (x ∘ Tuple.sort x) j = ∑ j : Fin n, μ j :=
        (Equiv.sum_comp (Tuple.sort x) x).trans hx_sum
      linarith [hx_pref (n - k) (Nat.sub_le n k)]
    · have hnk : n ≤ k := le_of_not_ge hkn
      rw [TauCeti.prefixSum_of_le hnk d, TauCeti.prefixSum_of_le hnk y, hsum_dy]
  have hd_mem : d ∈ K := TauCeti.mem_of_prefixSum_le_of_sum_eq
    (fun z hz i j δ hδ hδ' ↦ Convex.robinHood_mem hK_conv hz (hK_perm (Equiv.swap i j) z hz) hδ hδ')
    hy_mem hd_anti hpref hsum_dy
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort x)
  have hx_eq : x = d ∘ σ.symm := by ext m; change x m = x (σ (σ.symm m)); simp
  rw [hx_eq]; exact hK_perm σ.symm d hd_mem

/-- Subset-sum variant of `mem_of_sorted_prefixSum_ge_of_sum_eq`: if every `S`-sum of `x` is at
least the prefix sum of `S.card` coordinates of `μ`, then `x ∈ K`. -/
theorem mem_of_subset_sum_ge_of_sum_eq {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_perm : IsPermInvariant K)
    {μ x : Fin n → ℝ} (hμ_mem : μ ∈ K) (hx_sum : ∑ m, x m = ∑ m, μ m)
    (hx_sub : ∀ S : Finset (Fin n), TauCeti.prefixSum S.card μ ≤ ∑ m ∈ S, x m) :
    x ∈ K := by
  refine mem_of_sorted_prefixSum_ge_of_sum_eq hK_conv hK_perm hμ_mem hx_sum fun r hr ↦ ?_
  let R : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ m.1 < r
  let S : Finset (Fin n) := R.image (Tuple.sort x)
  have hR_card : R.card = r := by
    have hf : R = Finset.univ.filter fun m : Fin n ↦ 0 ≤ m.1 ∧ m.1 < r := by ext m; simp [R]
    rw [hf, card_filter_Ico 0 r hr, Nat.sub_zero]
  have hS_sum : ∑ m ∈ S, x m = TauCeti.prefixSum r (x ∘ Tuple.sort x) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ (Tuple.sort x).injective h), TauCeti.prefixSum_def]; rfl
  rw [← hS_sum, ← hR_card, ← Finset.card_image_of_injective R (Tuple.sort x).injective]
  exact hx_sub S

/-! ### Farkas Duality and Single-Input Decomposition -/

private lemma sum_eigenvaluesInc_eq_re_trace {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ∑ m : Fin n, hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm m) = Complex.re A.trace := by
  rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact (Finset.sum_congr rfl fun m _ ↦ by simp [← eigenvalues_revEigenEquiv hA m]).trans
    (Equiv.sum_comp (revEigenEquiv n) hA.eigenvalues)

private lemma sum_povm_discriminant_re_eq_one {n k : ℕ}
    {E : Fin k → Matrix (Fin n) (Fin n) ℂ} (hE : Matrix.IsPOVM E) :
    ∑ I : Fin n → Fin k, (complexMixedDiscriminant (fun m ↦ E (I m))).re = 1 := by
  have h1 := complexMixedDiscriminant_sum (fun _ : Fin n ↦ (Finset.univ : Finset (Fin k)))
    (fun _ i ↦ E i)
  have huniv : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (Fin k))) = Finset.univ := by
    ext I; simp
  have hE1 : (fun _ : Fin n ↦ ∑ i : Fin k, E i) = (fun _ : Fin n ↦ 1) := funext fun _ ↦ hE.2
  rw [huniv, hE1, complexMixedDiscriminant_one] at h1
  simpa [Complex.re_sum] using (congr_arg Complex.re h1).symm

private lemma val_eq_sum_increments {m : ℕ} (μ : Fin (m + 1) → ℝ) (t : Fin (m + 1)) :
    let Δ : Fin (m + 1) → ℝ := fun s ↦ if h : 0 < s.1 then μ s - μ ⟨s.1 - 1, by omega⟩ else μ 0
    μ t = ∑ s ∈ Finset.univ.filter (· ≤ t), Δ s := by
  intro Δ; induction t using Fin.induction with
  | zero =>
    have hfilt : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def]
      exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ h ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton]; simp [Δ]
  | succ k ih =>
    have hfilt : Finset.univ.filter (· ≤ k.succ) =
        insert k.succ (Finset.univ.filter (· ≤ k.castSucc)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact ⟨fun h ↦ by cases eq_or_lt_of_le h with
        | inl he => exact Or.inl (Fin.ext he) | inr hl => exact Or.inr (Nat.lt_succ_iff.mp hl),
        fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) (fun h' ↦ Nat.le_succ_of_le h')⟩
    have hnot : k.succ ∉ Finset.univ.filter (· ≤ k.castSucc) := by simp [Fin.le_def]
    have hΔk : Δ k.succ = μ k.succ - μ k.castSucc := by
      simp only [Δ, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
    rw [hfilt, Finset.sum_insert hnot, hΔk, ← ih]; ring

private lemma prefixSum_eq_sum_increments {m : ℕ} (μ : Fin (m + 1) → ℝ)
    (H : Finset (Fin (m + 1))) :
    let Δ : Fin (m + 1) → ℝ := fun s ↦ if h : 0 < s.1 then μ s - μ ⟨s.1 - 1, by omega⟩ else μ 0
    TauCeti.prefixSum H.card μ =
      ∑ s : Fin (m + 1), Δ s * ((H.card + (m + 1 - s.1) - (m + 1) : ℕ) : ℝ) := by
  intro Δ; rw [TauCeti.prefixSum_def]
  have h1 : (∑ t : Fin (m + 1) with t.1 < H.card, μ t) =
      ∑ t : Fin (m + 1) with t.1 < H.card, ∑ s ∈ Finset.univ.filter (· ≤ t), Δ s :=
    Finset.sum_congr rfl fun t _ ↦ val_eq_sum_increments μ t
  rw [h1]; simp_rw [Finset.sum_filter]
  have hsum_ite : (∑ t : Fin (m + 1), if t.1 < H.card then ∑ s : Fin (m + 1),
        if s ≤ t then Δ s else 0 else 0) =
      ∑ t : Fin (m + 1), ∑ s : Fin (m + 1), if s.1 ≤ t.1 ∧ t.1 < H.card then Δ s else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      by_cases ht : t.1 < H.card
      · simp only [ht, ↓reduceIte]; exact Finset.sum_congr rfl fun s _ ↦ by
          by_cases hs : s ≤ t <;> [ simp [hs, Fin.le_def.mp hs]; simp [hs, mt Fin.le_def.mpr hs] ]
      · simp [ht]
  rw [hsum_ite, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hH : H.card ≤ m + 1 := by simpa using Finset.card_le_univ H
  rw [card_filter_Ico s.1 H.card hH]; congr 2; omega

private lemma farkas_dual_contradiction {m k : ℕ}
    {E : Fin k → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hE : Matrix.IsPOVM E)
    {ρ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hρ_dm : ρ.IsDensityMatrix)
    (w : (Fin (m + 1) → Fin k) → Finset (Fin (m + 1)) → ℝ)
    (hw_nn : ∀ I H, 0 ≤ w I H) (u : Fin k → ℝ)
    (hstart : ∀ I j, ∑ H : Finset (Fin (m + 1)) with j ∈ H, w I H ≤
      (complexMixedDiscriminant (fun r ↦ E (I r))).re * u (I j)) :
    let μ : Fin (m + 1) → ℝ := fun t ↦
      hρ_dm.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (m + 1)).symm t)
    ∑ I : Fin (m + 1) → Fin k, ∑ H : Finset (Fin (m + 1)),
        w I H * TauCeti.prefixSum H.card μ ≤
      ∑ i : Fin k, u i * Complex.re (Matrix.trace (E i * ρ)) := by
  intro μ
  let p : (Fin (m + 1) → Fin k) → ℝ := fun I ↦ (complexMixedDiscriminant (fun r ↦ E (I r))).re
  have hp_nn : ∀ I, 0 ≤ p I := fun I ↦
    (complexMixedDiscriminant_nonneg_of_posSemidef fun r ↦ hE.1 (I r)).2
  let E_sum : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := ∑ i : Fin k, (u i : ℂ) • E i
  have hE_sum : E_sum.IsHermitian :=
    Matrix.isHermitian_sum Finset.univ _ fun i _ ↦ (hE.1 i).isHermitian.real_smul (u i)
  let lam : Fin (m + 1) → ℝ := fun t ↦
    hE_sum.eigenvaluesInc (Fin.cast (Fintype.card_fin (m + 1)).symm t)
  have htr_eq : ∑ i : Fin k, u i * Complex.re (Matrix.trace (E i * ρ)) =
      Complex.re (Matrix.trace (E_sum * ρ)) := by
    simp only [E_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_re]
  let Δ : Fin (m + 1) → ℝ := fun s ↦ if h : 0 < s.1 then μ s - μ ⟨s.1 - 1, by omega⟩ else μ 0
  have hΔ_nn : ∀ s : Fin (m + 1), 0 ≤ Δ s := fun s ↦ by
    dsimp only [Δ]; split_ifs with hs
    · exact sub_nonneg.mpr (hρ_dm.isHermitian.eigenvaluesInc_mono (Fin.le_def.mpr (by simp)))
    · exact hρ_dm.posSemidef.eigenvaluesInc_nonneg _
  have hstep_r : ∀ r : ℕ, 1 ≤ r → r ≤ m + 1 →
      ∑ I : Fin (m + 1) → Fin k, ∑ H : Finset (Fin (m + 1)),
          w I H * ((H.card + r - (m + 1) : ℕ) : ℝ) ≤
        ∑ t : Fin (m + 1) with t.1 < r, lam t := by
    intro r hr1 hrn
    have hI : ∀ I : Fin (m + 1) → Fin k,
        ∑ H : Finset (Fin (m + 1)), w I H * ((H.card + r - (m + 1) : ℕ) : ℝ) ≤
          p I * sInf {∑ j ∈ S, u (I j) | (S : Finset (Fin (m + 1))) (_ : S.card = r)} := by
      intro I
      let A : Set ℝ := {∑ j ∈ S, u (I j) | (S : Finset (Fin (m + 1))) (_ : S.card = r)}
      have hS_bound : ∀ S : Finset (Fin (m + 1)), S.card = r →
          ∑ H : Finset (Fin (m + 1)), w I H * ((H.card + r - (m + 1) : ℕ) : ℝ) ≤
            p I * ∑ j ∈ S, u (I j) := fun S _ ↦ by
        have hcomb : ∀ H : Finset (Fin (m + 1)), H.card + r - (m + 1) ≤ (S ∩ H).card := by
          intro H; have hcu := Finset.card_union_add_card_inter S H
          have hun : (S ∪ H).card ≤ m + 1 := by simpa using Finset.card_le_univ (S ∪ H)
          omega
        calc ∑ H : Finset (Fin (m + 1)), w I H * ((H.card + r - (m + 1) : ℕ) : ℝ)
            ≤ ∑ H : Finset (Fin (m + 1)), w I H * (((S ∩ H).card : ℕ) : ℝ) :=
              Finset.sum_le_sum fun H _ ↦ mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (hcomb H)) (hw_nn I H)
          _ = ∑ H : Finset (Fin (m + 1)), ∑ j ∈ S, if j ∈ H then w I H else 0 :=
              Finset.sum_congr rfl fun H _ ↦ by
                have hc : (((S ∩ H).card : ℕ) : ℝ) = ∑ j ∈ S, if j ∈ H then (1 : ℝ) else 0 := by
                  have hs : S ∩ H = S.filter (· ∈ H) := by ext j; simp
                  exact_mod_cast (by rw [hs, Finset.card_filter] :
                    (S ∩ H).card = ∑ j ∈ S, if j ∈ H then 1 else 0)
                rw [hc, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          _ = ∑ j ∈ S, ∑ H : Finset (Fin (m + 1)) with j ∈ H, w I H := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
                (Finset.sum_filter (fun H : Finset (Fin (m + 1)) ↦ j ∈ H) (w I)).symm
          _ ≤ ∑ j ∈ S, p I * u (I j) := Finset.sum_le_sum fun j _ ↦ hstart I j
          _ = p I * ∑ j ∈ S, u (I j) := (Finset.mul_sum S _ _).symm
      let S0 : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 < r
      have hS0 : S0.card = r := by
        have hf : S0 = Finset.univ.filter fun j : Fin (m + 1) ↦ 0 ≤ j.1 ∧ j.1 < r := by
          ext j; simp [S0]
        rw [hf, card_filter_Ico 0 r hrn, Nat.sub_zero]
      rcases eq_or_lt_of_le (hp_nn I) with hp0 | hp_pos
      · have hL0 := hS_bound S0 hS0; rw [← hp0, zero_mul] at hL0 ⊢; exact hL0
      · have hle_inf : (∑ H : Finset (Fin (m + 1)),
            w I H * ((H.card + r - (m + 1) : ℕ) : ℝ)) / p I ≤ sInf A := by
          refine le_csInf ⟨∑ j ∈ S0, u (I j), S0, hS0, rfl⟩ ?_
          rintro _ ⟨S, hS, rfl⟩
          exact (div_le_iff₀ hp_pos).mpr (by rw [mul_comm]; exact hS_bound S hS)
        exact ((div_le_iff₀ hp_pos).mp hle_inf).trans (le_of_eq (mul_comm _ _))
    have hL3 := sum_povm_discriminant_min_le hE u hr1 hrn hE_sum
    have hrhs_eq : (∑ j : Fin r, hE_sum.eigenvaluesInc (Fin.castLE (by simp [hrn]) j)) =
        ∑ t : Fin (m + 1) with t.1 < r, lam t :=
      Finset.sum_bij (fun j _ ↦ Fin.castLE hrn j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hrn h)
        (fun t ht ↦ ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hrhs_eq]; exact (Finset.sum_le_sum fun I _ ↦ hI I).trans hL3
  have hLHS_exp : (∑ I : Fin (m + 1) → Fin k, ∑ H : Finset (Fin (m + 1)),
        w I H * TauCeti.prefixSum H.card μ) =
      ∑ s : Fin (m + 1), Δ s * ∑ I : Fin (m + 1) → Fin k,
        ∑ H : Finset (Fin (m + 1)), w I H * ((H.card + (m + 1 - s.1) - (m + 1) : ℕ) : ℝ) := by
    have hI : ∀ I : Fin (m + 1) → Fin k,
        (∑ H : Finset (Fin (m + 1)), w I H * TauCeti.prefixSum H.card μ) =
          ∑ s : Fin (m + 1), Δ s * ∑ H : Finset (Fin (m + 1)),
            w I H * ((H.card + (m + 1 - s.1) - (m + 1) : ℕ) : ℝ) := fun I ↦ by
      simp_rw [prefixSum_eq_sum_increments μ, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hterm : ∑ H : Finset (Fin (m + 1)), w I H *
            ((if h : 0 < s.1 then μ s - μ ⟨s.1 - 1, by omega⟩ else μ 0) *
              ((H.card + (m + 1 - s.1) - (m + 1) : ℕ) : ℝ)) =
          ∑ H : Finset (Fin (m + 1)),
            Δ s * (w I H * ((H.card + (m + 1 - s.1) - (m + 1) : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun H _ ↦ by dsimp only [Δ]; ring
      rw [hterm, ← Finset.mul_sum]
    simp_rw [hI]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  have hRHS_exp : (∑ t : Fin (m + 1), lam t * μ t.rev) =
      ∑ s : Fin (m + 1), Δ s * ∑ t : Fin (m + 1) with t.1 < m + 1 - s.1, lam t := by
    have h1 : (∑ t : Fin (m + 1), lam t * μ t.rev) =
        ∑ t : Fin (m + 1), lam t * ∑ s ∈ Finset.univ.filter (· ≤ t.rev), Δ s :=
      Finset.sum_congr rfl fun t _ ↦ congr_arg (lam t * ·) (val_eq_sum_increments μ t.rev)
    rw [h1]; simp_rw [Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hiff : ∀ t : Fin (m + 1), s ≤ t.rev ↔ t.1 < m + 1 - s.1 := fun t ↦ by
      simp only [Fin.le_def, Fin.val_rev]; omega
    have hterm : (∑ t : Fin (m + 1), if s ≤ t.rev then lam t * Δ s else 0) =
        ∑ t : Fin (m + 1), if t.1 < m + 1 - s.1 then Δ s * lam t else 0 :=
      Finset.sum_congr rfl fun t _ ↦ by
        by_cases hst : s ≤ t.rev
        · simp [hst, (hiff t).mp hst, mul_comm]
        · simp [hst, mt (hiff t).mpr hst]
    rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  calc ∑ I : Fin (m + 1) → Fin k, ∑ H : Finset (Fin (m + 1)),
        w I H * TauCeti.prefixSum H.card μ
      = ∑ s : Fin (m + 1), Δ s * ∑ I : Fin (m + 1) → Fin k,
          ∑ H : Finset (Fin (m + 1)), w I H * ((H.card + (m + 1 - s.1) - (m + 1) : ℕ) : ℝ) :=
        hLHS_exp
    _ ≤ ∑ s : Fin (m + 1), Δ s * ∑ t : Fin (m + 1) with t.1 < m + 1 - s.1, lam t :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (hstep_r (m + 1 - s.1) (by omega) (Nat.sub_le (m + 1) s.1)) (hΔ_nn s)
    _ = ∑ t : Fin (m + 1), lam t * μ t.rev := hRHS_exp.symm
    _ ≤ Complex.re (Matrix.trace (E_sum * ρ)) :=
        re_trace_mul_ge_sum_eigenvaluesInc_mul_rev hE_sum hρ_dm.isHermitian
    _ = ∑ i : Fin k, u i * Complex.re (Matrix.trace (E i * ρ)) := htr_eq.symm

/-- Core single-input decomposition for Theorem 2.4 (``): for any POVM `E` and any
`K`-noisy density matrix `ρ` (where `K` is convex and permutation-invariant), there exist
`x I ∈ K` for `I : Fin n → Fin k` reproducing `Re tr(E_i ρ)` with mixed-discriminant
weights `p_I = Re D(E_{I(1)}, ..., E_{I(n)})`. -/
theorem exists_kNoisy_classical_decomposition {n k : ℕ} {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_perm : IsPermInvariant K)
    {E : Fin k → Matrix (Fin n) (Fin n) ℂ} (hE : Matrix.IsPOVM E)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsKNoisyDensityMatrix K ρ) :
    ∃ x : (Fin n → Fin k) → Fin n → ℝ, (∀ I : Fin n → Fin k, x I ∈ K) ∧
      ∀ i : Fin k, Complex.re (Matrix.trace (E i * ρ)) =
        ∑ I : Fin n → Fin k, (complexMixedDiscriminant (fun m ↦ E (I m))).re *
          ∑ m : Fin n with I m = i, x I m := by
  classical
  obtain ⟨hρ_dm, hμ_mem⟩ := (isKNoisyDensityMatrix_iff_of_isPermInvariant hK_perm).mp hρ
  have : Nonempty (Fin n) := hρ_dm.nonempty
  have hn : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let μ : Fin (m₀ + 1) → ℝ := fun m ↦
    hρ_dm.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (m₀ + 1)).symm m)
  have hμ_sum : ∑ m : Fin (m₀ + 1), μ m = 1 := by
    rw [sum_eigenvaluesInc_eq_re_trace hρ_dm.isHermitian, hρ_dm.trace, Complex.one_re]
  let p : (Fin (m₀ + 1) → Fin k) → ℝ := fun I ↦ (complexMixedDiscriminant (fun m ↦ E (I m))).re
  have hp_nn : ∀ I, 0 ≤ p I := fun I ↦
    (complexMixedDiscriminant_nonneg_of_posSemidef fun m ↦ hE.1 (I m)).2
  have hp_sum : ∑ I : Fin (m₀ + 1) → Fin k, p I = 1 := sum_povm_discriminant_re_eq_one hE
  let D : Matrix (((Fin (m₀ + 1) → Fin k) × Fin (m₀ + 1)) ⊕
        ((Fin (m₀ + 1) → Fin k) × Finset (Fin (m₀ + 1))) ⊕ Fin k ⊕ Fin k)
      ((Fin (m₀ + 1) → Fin k) × Fin (m₀ + 1)) ℝ := Matrix.of fun r v ↦ match r with
    | Sum.inl (I, m) => if v.1 = I ∧ v.2 = m then -1 else 0
    | Sum.inr (Sum.inl (I, H)) => if v.1 = I ∧ v.2 ∈ H then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)) => if v.1 v.2 = i then p v.1 else 0
    | Sum.inr (Sum.inr (Sum.inr i)) => if v.1 v.2 = i then -p v.1 else 0
  let d : (((Fin (m₀ + 1) → Fin k) × Fin (m₀ + 1)) ⊕
        ((Fin (m₀ + 1) → Fin k) × Finset (Fin (m₀ + 1))) ⊕ Fin k ⊕ Fin k) → ℝ := fun r ↦
    match r with
      | Sum.inl _ => 0 | Sum.inr (Sum.inl (_, H)) => -TauCeti.prefixSum H.card μ
      | Sum.inr (Sum.inr (Sum.inl i)) => Complex.re (Matrix.trace (E i * ρ))
      | Sum.inr (Sum.inr (Sum.inr i)) => -Complex.re (Matrix.trace (E i * ρ))
  have hfeas : ∃ x₀ : (Fin (m₀ + 1) → Fin k) × Fin (m₀ + 1) → ℝ, D *ᵥ x₀ ≤ d := by
    rw [Matrix.exists_mulVec_le_iff_not_exists_dual D d]
    rintro ⟨W, hW_nn, hDW, hWd⟩
    let w₀ : (Fin (m₀ + 1) → Fin k) → Fin (m₀ + 1) → ℝ := fun I m ↦ W (Sum.inl (I, m))
    let w : (Fin (m₀ + 1) → Fin k) → Finset (Fin (m₀ + 1)) → ℝ :=
      fun I H ↦ W (Sum.inr (Sum.inl (I, H)))
    let u : Fin k → ℝ :=
      fun i ↦ W (Sum.inr (Sum.inr (Sum.inl i))) - W (Sum.inr (Sum.inr (Sum.inr i)))
    have hstart : ∀ I m, ∑ H : Finset (Fin (m₀ + 1)) with m ∈ H, w I H ≤ p I * u (I m) := by
      intro I m; have h0 := congrFun hDW (I, m)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
      have s1 : (∑ I' : Fin (m₀ + 1) → Fin k, ∑ m' : Fin (m₀ + 1),
          D (Sum.inl (I', m')) (I, m) * W (Sum.inl (I', m'))) = -w₀ I m := by
        rw [Finset.sum_eq_single I (fun I' _ hI ↦ Finset.sum_eq_zero fun m' _ ↦ by
          simp [D, Ne.symm hI]) (fun h ↦ absurd (Finset.mem_univ I) h),
          Finset.sum_eq_single m (fun m' _ hm ↦ by simp [D, Ne.symm hm])
            (fun h ↦ absurd (Finset.mem_univ m) h)]; simp [D, w₀]
      have s2 : (∑ I' : Fin (m₀ + 1) → Fin k, ∑ H : Finset (Fin (m₀ + 1)),
          D (Sum.inr (Sum.inl (I', H))) (I, m) * W (Sum.inr (Sum.inl (I', H)))) =
          -∑ H : Finset (Fin (m₀ + 1)) with m ∈ H, w I H := by
        rw [Finset.sum_eq_single I (fun I' _ hI ↦ Finset.sum_eq_zero fun H _ ↦ by
          simp [D, Ne.symm hI]) (fun h ↦ absurd (Finset.mem_univ I) h),
          Finset.sum_filter, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun H _ ↦ by by_cases hm : m ∈ H <;> simp [D, w, hm]
      have s3 : (∑ i : Fin k, D (Sum.inr (Sum.inr (Sum.inl i))) (I, m) *
          W (Sum.inr (Sum.inr (Sum.inl i)))) = p I * W (Sum.inr (Sum.inr (Sum.inl (I m)))) := by
        rw [Finset.sum_eq_single (I m) (fun i _ hi ↦ by simp [D, Ne.symm hi])
          (fun h ↦ absurd (Finset.mem_univ (I m)) h)]; simp [D]
      have s4 : (∑ i : Fin k, D (Sum.inr (Sum.inr (Sum.inr i))) (I, m) *
          W (Sum.inr (Sum.inr (Sum.inr i)))) = -(p I * W (Sum.inr (Sum.inr (Sum.inr (I m))))) := by
        rw [Finset.sum_eq_single (I m) (fun i _ hi ↦ by simp [D, Ne.symm hi])
          (fun h ↦ absurd (Finset.mem_univ (I m)) h)]; simp [D]
      rw [s1, s2, s3, s4] at h0
      have hw0 : 0 ≤ w₀ I m := hW_nn (Sum.inl (I, m)); dsimp only [u] at *; linarith
    have hdot_lt : ∑ i : Fin k, u i * Complex.re (Matrix.trace (E i * ρ)) <
        ∑ I : Fin (m₀ + 1) → Fin k, ∑ H : Finset (Fin (m₀ + 1)),
          w I H * TauCeti.prefixSum H.card μ := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type] at hWd
      have h1 : (∑ I : Fin (m₀ + 1) → Fin k, ∑ m : Fin (m₀ + 1),
          W (Sum.inl (I, m)) * d (Sum.inl (I, m))) = 0 := by simp [d]
      have h2 : (∑ I : Fin (m₀ + 1) → Fin k, ∑ H : Finset (Fin (m₀ + 1)),
          W (Sum.inr (Sum.inl (I, H))) * d (Sum.inr (Sum.inl (I, H)))) =
          -∑ I : Fin (m₀ + 1) → Fin k, ∑ H : Finset (Fin (m₀ + 1)),
            w I H * TauCeti.prefixSum H.card μ := by simp [d, w, Finset.sum_neg_distrib]
      have h34 : (∑ i : Fin k, W (Sum.inr (Sum.inr (Sum.inl i))) *
            d (Sum.inr (Sum.inr (Sum.inl i)))) +
          (∑ i : Fin k, W (Sum.inr (Sum.inr (Sum.inr i))) *
            d (Sum.inr (Sum.inr (Sum.inr i)))) =
          ∑ i : Fin k, u i * Complex.re (Matrix.trace (E i * ρ)) :=
        (Finset.sum_add_distrib).symm.trans <| Finset.sum_congr rfl fun i _ ↦ by
          dsimp [d, u]; ring
      rw [h1, zero_add, h2] at hWd; linarith [hWd, h34]
    exact not_lt_of_ge (farkas_dual_contradiction hE hρ_dm w
      (fun I H ↦ hW_nn (Sum.inr (Sum.inl (I, H)))) u hstart) hdot_lt
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hx₀_sub : ∀ I H, TauCeti.prefixSum H.card μ ≤ ∑ m ∈ H, x₀ (I, m) := by
    intro I H; have hr := hx₀ (Sum.inr (Sum.inl (I, H)))
    simp only [Matrix.mulVec, dotProduct, D, d, Fintype.sum_prod_type] at hr
    have hI : (∑ I' : Fin (m₀ + 1) → Fin k, ∑ m : Fin (m₀ + 1),
        (if I' = I ∧ m ∈ H then (-1 : ℝ) else 0) * x₀ (I', m)) = -∑ m ∈ H, x₀ (I, m) := by
      rw [Finset.sum_eq_single I (fun I' _ hI ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hI])
        (fun h ↦ absurd (Finset.mem_univ I) h)]
      have hm : ∀ m : Fin (m₀ + 1), (if I = I ∧ m ∈ H then (-1 : ℝ) else 0) * x₀ (I, m) =
          if m ∈ H then -x₀ (I, m) else 0 := fun m ↦ by by_cases h : m ∈ H <;> simp [h]
      rw [Finset.sum_congr rfl fun m _ ↦ hm m, ← Finset.sum_filter, Finset.sum_neg_distrib]
      exact congr_arg Neg.neg (Finset.sum_congr (Finset.filter_univ_mem H) fun _ _ ↦ rfl)
    have hr' : (∑ I' : Fin (m₀ + 1) → Fin k, ∑ m : Fin (m₀ + 1),
        (if I' = I ∧ m ∈ H then (-1 : ℝ) else 0) * x₀ (I', m)) ≤
        -TauCeti.prefixSum H.card μ := by simpa using hr
    rw [hI] at hr'; linarith
  have hx₀_eq : ∀ i : Fin k, Complex.re (Matrix.trace (E i * ρ)) =
      ∑ I : Fin (m₀ + 1) → Fin k, p I * ∑ m : Fin (m₀ + 1) with I m = i, x₀ (I, m) := by
    intro i
    have hrew : ∀ sgn : ℝ, (∑ v : (Fin (m₀ + 1) → Fin k) × Fin (m₀ + 1),
          (if v.1 v.2 = i then sgn * p v.1 else 0) * x₀ v) =
        sgn * ∑ I : Fin (m₀ + 1) → Fin k, p I *
          ∑ m : Fin (m₀ + 1) with I m = i, x₀ (I, m) := fun sgn ↦ by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : I m = i <;> simp [hm]; ring
    have h1 : (∑ v : (Fin (m₀ + 1) → Fin k) × Fin (m₀ + 1),
        (if v.1 v.2 = i then 1 * p v.1 else 0) * x₀ v) ≤ Complex.re (Matrix.trace (E i * ρ)) := by
      simpa [Matrix.mulVec, dotProduct, D, d] using hx₀ (Sum.inr (Sum.inr (Sum.inl i)))
    have h2 : (∑ v : (Fin (m₀ + 1) → Fin k) × Fin (m₀ + 1),
        (if v.1 v.2 = i then (-1) * p v.1 else 0) * x₀ v) ≤
        -Complex.re (Matrix.trace (E i * ρ)) := by
      simpa [Matrix.mulVec, dotProduct, D, d] using hx₀ (Sum.inr (Sum.inr (Sum.inr i)))
    rw [hrew 1, one_mul] at h1; rw [hrew (-1)] at h2; linarith
  have hsum_ge_one : ∀ I : Fin (m₀ + 1) → Fin k, 1 ≤ ∑ m : Fin (m₀ + 1), x₀ (I, m) := fun I ↦ by
    have h := hx₀_sub I Finset.univ
    rwa [Finset.card_univ, Fintype.card_fin, TauCeti.prefixSum_of_le le_rfl, hμ_sum] at h
  have hsum_all : ∑ I : Fin (m₀ + 1) → Fin k, p I * ∑ m : Fin (m₀ + 1), x₀ (I, m) = 1 := by
    have hsum_lhs : ∑ i : Fin k, Complex.re (Matrix.trace (E i * ρ)) = 1 := by
      have h1 : (∑ i : Fin k, E i * ρ) = ρ := by rw [← Finset.sum_mul, hE.2, one_mul]
      rw [← Complex.re_sum, ← Matrix.trace_sum, h1, hρ_dm.trace, Complex.one_re]
    have hsum_rhs : (∑ i : Fin k, ∑ I : Fin (m₀ + 1) → Fin k,
          p I * ∑ m : Fin (m₀ + 1) with I m = i, x₀ (I, m)) =
        ∑ I : Fin (m₀ + 1) → Fin k, p I * ∑ m : Fin (m₀ + 1), x₀ (I, m) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [← hsum_rhs]; exact (Finset.sum_congr rfl fun i _ ↦ (hx₀_eq i).symm).trans hsum_lhs
  have hdiff_zero :
      ∑ I : Fin (m₀ + 1) → Fin k, p I * (∑ m : Fin (m₀ + 1), x₀ (I, m) - 1) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_all, hp_sum, sub_self]
  have hp_sum_one : ∀ I : Fin (m₀ + 1) → Fin k, p I ≠ 0 → ∑ m, x₀ (I, m) = 1 := fun I hp0 ↦ by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦
      mul_nonneg (hp_nn J) (sub_nonneg.mpr (hsum_ge_one J))).mp hdiff_zero I (Finset.mem_univ I)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hall).resolve_left hp0)
  let x : (Fin (m₀ + 1) → Fin k) → Fin (m₀ + 1) → ℝ :=
    fun I m ↦ if p I = 0 then μ m else x₀ (I, m)
  refine ⟨x, fun I ↦ ?_, fun i ↦ ?_⟩
  · by_cases hp0 : p I = 0
    · rw [show x I = μ from funext fun m ↦ by simp [x, hp0]]; exact hμ_mem
    · rw [show x I = fun m ↦ x₀ (I, m) from funext fun m ↦ by simp [x, hp0]]
      exact mem_of_subset_sum_ge_of_sum_eq hK_conv hK_perm hμ_mem
        ((hp_sum_one I hp0).trans hμ_sum.symm) (hx₀_sub I)
  · rw [hx₀_eq i]
    exact Finset.sum_congr rfl fun I _ ↦ by by_cases hp0 : p I = 0 <;> simp [p, x, hp0]

/-! ### Theorem 2.4 (``) and `δ`-Noisy Channel Equivalence -/

/-- **Theorem 2.4** (``, multi-input form): the `(K_1, ..., K_l)`-noisy quantum
channel can be simulated by the `(K_1, ..., K_l)`-noisy classical channel when each `K_j ⊆ Δ_n`
is convex and permutation-invariant. -/
theorem fixedInputCanSimulate_multiNoisyQuantum_multiNoisyClassical {n l : ℕ}
    {K : Fin l → Set (Fin n → ℝ)} (hK_conv : ∀ j, Convex ℝ (K j))
    (hK_perm : ∀ j, IsPermInvariant (K j)) (_hK_sub : ∀ j, K j ⊆ simplex n) :
    FixedInputCanSimulate (multiNoisyQuantumChannel K) (multiNoisyClassicalChannel K) := by
  intro k hk A hA; rcases hA with ⟨E, ρ, hE, hρ, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact subset_convexHull ℝ _ ⟨0, 0, ⟨⟨fun _ j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩,
        fun _ j ↦ Fin.elim0 j⟩, fun j ↦ Fin.elim0 j, by ext i j; exact Fin.elim0 j⟩
    · exact absurd (hρ ⟨0, hl⟩).1.nonempty (by simp)
  let p : (Fin n → Fin k) → ℝ := fun I ↦ (complexMixedDiscriminant (fun m ↦ E (I m))).re
  have hp_nn : ∀ I, 0 ≤ p I := fun I ↦
    (complexMixedDiscriminant_nonneg_of_posSemidef fun m ↦ hE.1 (I m)).2
  have hp_sum : ∑ I : Fin n → Fin k, p I = 1 := sum_povm_discriminant_re_eq_one hE
  have hdec : ∀ j : Fin l, ∃ x : (Fin n → Fin k) → Fin n → ℝ,
      (∀ I : Fin n → Fin k, x I ∈ K j) ∧
      ∀ i : Fin k, Complex.re (Matrix.trace (E i * ρ j)) =
        ∑ I : Fin n → Fin k, p I * ∑ m : Fin n with I m = i, x I m := fun j ↦
    exists_kNoisy_classical_decomposition (hK_conv j) (hK_perm j) hE (hρ j)
  choose x hx_mem hx_eq using hdec
  let E_det : (Fin n → Fin k) → Matrix (Fin k) (Fin n) ℝ := fun I ↦
    Matrix.of fun i m ↦ if I m = i then 1 else 0
  let X : (Fin n → Fin k) → Matrix (Fin n) (Fin l) ℝ := fun I ↦ Matrix.of fun m j ↦ x j I m
  let B : (Fin n → Fin k) → Matrix (Fin k) (Fin l) ℝ := fun I ↦ E_det I * X I
  have hB_mem : ∀ I : Fin n → Fin k, B I ∈ multiNoisyClassicalChannel K k := fun I ↦
    ⟨E_det I, X I, isZeroOneStochastic_of_map I, fun j ↦ hx_mem j I, rfl⟩
  have hA_eq : (Matrix.of fun i j ↦ Complex.re (Matrix.trace (E i * ρ j))) =
      ∑ I : Fin n → Fin k, p I • B I := by
    ext i j; simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B,
      Matrix.mul_apply, E_det, X, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    exact hx_eq j i
  rw [hA_eq]
  exact (convex_convexHull ℝ (multiNoisyClassicalChannel K k)).sum_mem
    (fun I _ ↦ hp_nn I) hp_sum (fun I _ ↦ subset_convexHull ℝ _ (hB_mem I))

/-- **Theorem 2.4** (``): the `K`-noisy quantum channel can be simulated by the
`K`-noisy classical channel when `K ⊆ Δ_n` is convex and permutation-invariant. -/
theorem canSimulate_kNoisyQuantum_kNoisyClassical {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_perm : IsPermInvariant K) (hK_sub : K ⊆ simplex n) :
    CanSimulate (kNoisyQuantumChannel K) (kNoisyClassicalChannel K) :=
  fun k l hk _ ↦ fixedInputCanSimulate_multiNoisyQuantum_multiNoisyClassical
    (fun _ : Fin l ↦ hK_conv) (fun _ : Fin l ↦ hK_perm) (fun _ : Fin l ↦ hK_sub) k hk

/-- **Theorem 2.4** (``, channel equivalence): for convex permutation-invariant
`K ⊆ Δ_n`, the `K`-noisy quantum and classical channels are equivalent. -/
theorem channelEquiv_kNoisyQuantum_kNoisyClassical {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_perm : IsPermInvariant K) (hK_sub : K ⊆ simplex n) :
    ChannelEquiv (kNoisyQuantumChannel K) (kNoisyClassicalChannel K) :=
  ⟨canSimulate_kNoisyQuantum_kNoisyClassical hK_conv hK_perm hK_sub,
   canSimulate_kNoisyClassical_kNoisyQuantum hK_sub⟩

private lemma canSimulate_deltaSimplexClassical_deltaClassical {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    CanSimulate (kNoisyClassicalChannel (deltaSimplex n δ)) (deltaClassicalChannel n δ) := by
  intro k l _ _ A hA; rcases hA with ⟨E, X, hE01, hX_mem, rfl⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let v : Fin n → Fin n → ℝ := fun r m ↦
    if m = r then 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) else δ / (n : ℝ)
  have hv_nn : ∀ r m, 0 ≤ v r m := fun r m ↦ by
    dsimp only [v]; split_ifs
    · have hle : ((n : ℝ) - 1) * (δ / (n : ℝ)) ≤ 1 := by
        calc ((n : ℝ) - 1) * (δ / (n : ℝ)) ≤ ((n : ℝ) - 1) * (1 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ1 (by positivity))
                (sub_nonneg.mpr (Nat.one_le_cast.mpr hn))
          _ = 1 - 1 / (n : ℝ) := by field_simp [hn0]
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
      linarith
    · positivity
  have hv_sum : ∀ r, ∑ m : Fin n, v r m = 1 := fun r ↦ by
    rw [← Finset.add_sum_erase Finset.univ (v r) (Finset.mem_univ r)]
    have hother : ∑ m ∈ Finset.univ.erase r, v r m = ((n : ℝ) - 1) * (δ / (n : ℝ)) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ δ / (n : ℝ)) fun m hm ↦ by
          simp [v, (Finset.mem_erase.mp hm).1], Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    have hr : v r r = 1 - ((n : ℝ) - 1) * (δ / (n : ℝ)) := by simp [v]
    linarith
  let c : Fin l → Fin n → ℝ := fun j r ↦
    if δ = 1 then (n : ℝ)⁻¹ else (X r j - δ / (n : ℝ)) / (1 - δ)
  have hc_nn : ∀ j r, 0 ≤ c j r := fun j r ↦ by
    dsimp only [c]; split_ifs
    · positivity
    · exact div_nonneg (sub_nonneg.mpr ((hX_mem j).2 r)) (sub_nonneg.mpr hδ1)
  have hc_sum : ∀ j, ∑ r : Fin n, c j r = 1 := fun j ↦ by
    dsimp only [c]; split_ifs with h1
    · simp [Finset.sum_const, hn0]
    · have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      rw [← Finset.sum_div, Finset.sum_sub_distrib, (hX_mem j).1.2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn0, h1δ]
  have hc_rep : ∀ j m, ∑ r : Fin n, c j r * v r m = X m j := fun j m ↦ by
    by_cases h1 : δ = 1
    · subst h1
      have hv1 : ∀ r, v r m = (n : ℝ)⁻¹ := fun r ↦ by
        dsimp only [v]; split_ifs <;> [ (field_simp [hn0]; ring); field_simp [hn0] ]
      have hXm : X m j = (n : ℝ)⁻¹ := by
        have hsum_eq : ∑ r : Fin n, (X r j - (n : ℝ)⁻¹) = 0 := by
          rw [Finset.sum_sub_distrib, (hX_mem j).1.2, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0, sub_self]
        linarith [(Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
          sub_nonneg.mpr (by simpa [one_div] using (hX_mem j).2 r)).mp
            hsum_eq m (Finset.mem_univ m)]
      simp only [c, ↓reduceIte, hv1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hXm]; field_simp [hn0]
    · have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hsplit : ∑ r : Fin n, c j r * v r m = c j m * (1 - ((n : ℝ) - 1) * (δ / (n : ℝ))) +
          ∑ r ∈ Finset.univ.erase m, c j r * (δ / (n : ℝ)) := by
        rw [← Finset.add_sum_erase Finset.univ (fun r ↦ c j r * v r m) (Finset.mem_univ m)]
        exact congrArg₂ (· + ·) (by simp [v])
          (Finset.sum_congr rfl fun r hr ↦ by simp [v, Ne.symm (Finset.mem_erase.mp hr).1])
      have hsum_er : (∑ r ∈ Finset.univ.erase m, c j r) = 1 - c j m := by
        have h := Finset.add_sum_erase Finset.univ (c j) (Finset.mem_univ m)
        rw [hc_sum j] at h; linarith
      have hcm : c j m = (X m j - δ / (n : ℝ)) / (1 - δ) := by simp [c, h1]
      rw [hsplit, ← Finset.sum_mul, hsum_er, hcm]; field_simp [hn0, h1δ]; ring
  let w : (Fin l → Fin n) → ℝ := fun s ↦ ∏ j : Fin l, c j (s j)
  let Xs : (Fin l → Fin n) → Matrix (Fin n) (Fin l) ℝ := fun s ↦ Matrix.of fun m j ↦ v (s j) m
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ Finset.prod_nonneg fun j _ ↦ hc_nn j (s j)
  have huniv : Fintype.piFinset (fun _ : Fin l ↦ (Finset.univ : Finset (Fin n))) =
      Finset.univ := by ext s; simp
  have hw_sum : ∑ s : Fin l → Fin n, w s = 1 := by
    have hp := (Finset.prod_univ_sum (t := fun _ : Fin l ↦ (Finset.univ : Finset (Fin n)))
      (f := fun j r ↦ c j r)).symm
    rw [huniv] at hp; rw [hp]; simp [hc_sum]
  have hEX_eq : E * X = ∑ s : Fin l → Fin n, w s • (E * Xs s) := by
    have hX_eq : X = ∑ s : Fin l → Fin n, w s • Xs s := by
      ext m j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Xs, Matrix.of_apply]
      let f : Fin l → Fin n → ℝ := fun j' r ↦ if j' = j then c j' r * v r m else c j' r
      have hprod := (Finset.prod_univ_sum
        (t := fun _ : Fin l ↦ (Finset.univ : Finset (Fin n))) f).symm
      rw [huniv] at hprod
      have hlhs : ∀ s : Fin l → Fin n, (∏ j' : Fin l, f j' (s j')) = w s * v (s j) m := fun s ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ f j' (s j')) (Finset.mem_univ j),
          Finset.prod_congr rfl (g := fun j' ↦ c j' (s j')) fun j' hj' ↦ by
            simp [f, (Finset.mem_erase.mp hj').1],
          show f j (s j) = c j (s j) * v (s j) m by simp [f]]
        dsimp only [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ c j' (s j')) (Finset.mem_univ j)]; ring
      have hrhs : (∏ j' : Fin l, ∑ r : Fin n, f j' r) = X m j := by
        rw [← Finset.prod_erase_mul Finset.univ (fun j' ↦ ∑ r : Fin n, f j' r) (Finset.mem_univ j),
          Finset.prod_eq_one fun j' hj' ↦ by simp [f, (Finset.mem_erase.mp hj').1, hc_sum j'],
          one_mul]
        simp [f, hc_rep j m]
      simp_rw [hlhs] at hprod; rw [hprod, hrhs]
    rw [hX_eq, Matrix.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ Matrix.mul_smul E (w s) (Xs s)
  rw [hEX_eq]
  exact (convex_convexHull ℝ (deltaClassicalChannel n δ k l)).sum_mem
    (fun s _ ↦ hw_nn s) hw_sum fun s _ ↦ subset_convexHull ℝ _
      ⟨E, Xs s, hE01, ⟨⟨fun m j ↦ hv_nn (s j) m, fun j ↦ hv_sum (s j)⟩, s, fun _ _ ↦ rfl⟩, rfl⟩

/-- **Section 3** (special case of Theorem 2.4): for `0 < n` and `0 ≤ δ ≤ 1`, the `δ`-noisy
quantum channel of level `n` is equivalent to the `δ`-noisy classical channel with `n` states. -/
theorem channelEquiv_deltaQuantum_deltaClassical {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ChannelEquiv (deltaQuantumChannel n δ) (deltaClassicalChannel n δ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hK_eq := channelEquiv_kNoisyQuantum_kNoisyClassical
    (convex_deltaSimplex n δ) (isPermInvariant_deltaSimplex n δ) (fun _ h ↦ h.1)
  have hdelta_sub_C : ∀ k l, 0 < k → 0 < l →
      deltaClassicalChannel n δ k l ⊆ kNoisyClassicalChannel (deltaSimplex n δ) k l := by
    intro k l _ _ A hA; rcases hA with ⟨E, X, hE01, ⟨hXcol, s, hX⟩, rfl⟩
    refine ⟨E, X, hE01, fun j ↦ ⟨⟨fun m ↦ hXcol.1 m j, hXcol.2 j⟩, fun m ↦ ?_⟩, rfl⟩
    dsimp only; rw [hX m j]; split_ifs
    · have hle : (n : ℝ) * (δ / (n : ℝ)) ≤ 1 := by rw [mul_div_cancel₀ _ hn0]; exact hδ1
      linarith
    · exact le_rfl
  exact ⟨hK_eq.1.trans (canSimulate_deltaSimplexClassical_deltaClassical hn hδ0 hδ1),
    CanSimulate.trans (fun k l hk hl ↦ (hdelta_sub_C k l hk hl).trans (subset_convexHull ℝ _))
      hK_eq.2⟩

end

end Papers.arxiv_2101_10985
