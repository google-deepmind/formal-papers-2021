module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11855.MinimaxDuality

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts

/-!
# Closed-Form Discrepancy Values for Diagonal and Hermitian Matrices

Top-$k$ subset-sum characterization of the Ky Fan norm of a diagonal matrix
(`isGreatest_kyFanNorm_diagonal`), the Section 4.2 closed-form discrepancy norms and discrepancy
values of Hermitian matrices (`discrepancyNorm_of_isHermitian`, `discrepancyValues_of_isHermitian`,
`discrepancyValues_of_isHermitian_pair`, `discrepancyValues_of_isHermitian_odd_last`), and the
explicit paired-eigenvector discrepancy-frame maximizer (`pairedEigenvectorFrame`,
`hermitianDiscrepancyFrame`, `exists_hermitian_discrepancy_frame_maximizer_of_le`,
`exists_hermitian_discrepancy_frame_maximizer`) for `arXiv:2111.11855v3`.

## Formalization notes

* `properties.tex:150-151` states that the paired eigenvector frame $(x_j, y_j)$ maximizes
  Def.~\ref{Def:radii} (eq. (3.1), `variationalDiscrepancyNorm A k`) for Hermitian $A$. For every
  $k \le 2\lfloor n / 2 \rfloor$ (both even and odd $k$), $(x, y)$ belongs to
  `variationalDiscrepancyFrameSet n k` with $\langle x_j, y_j \rangle = 0$ individually and attains
  both `discrepancyNorm A k` and `partialIsometryDiscrepancyNorm A k` (as well as
  `variationalDiscrepancyNorm A 1` at $k = 1$ when $2 \le n$). However, at $k \ge 2$, literal
  eq. (3.1) does not equal `discrepancyNorm A k` even for positive-definite Hermitian matrices: on
  $A = \mathrm{diag}(3, 1) \in M_2(\mathbb{C})$, `variationalDiscrepancyNorm A 2 = 4 > 2 =
  discrepancyNorm A 2` (`not_variationalDiscrepancyNorm_eq_discrepancyNorm_hermitian_two`).
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

section HermitianDiscrepancy
variable {n : ℕ}

/-- Top-$k$ subset-sum characterization of `kyFanNorm (diagonal d) k` for any $k \le n$. -/
theorem isGreatest_kyFanNorm_diagonal {d : Fin n → ℂ} {k : ℕ} (hk : k ≤ n) :
    IsGreatest ((fun s : Finset (Fin n) ↦ ∑ i ∈ s, ‖d i‖) '' {s | s.card = k})
      (kyFanNorm (diagonal d) k) := by
  let a : Fin n → ℝ := fun i ↦ ‖d i‖
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc a
  let d' : Fin n → ℝ := fun i ↦ a (σ i)
  have hd'_anti : Antitone d' := Tuple.antitone_sortDesc a
  have hd'_nonneg : ∀ i, 0 ≤ d' i := fun i ↦ norm_nonneg _
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  let Φ : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun j ↦ if d (σ j) = 0 then 1 else d (σ j) / (‖d (σ j)‖ : ℂ)
  have hP : P ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte, star_one, one_mul, σ.injective.eq_iff]
    · intro r _ hr
      have hne : ¬ r = σ i := hr
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hΦ : Φ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    simp only [Φ, diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.one_apply, diagonal_apply,
      Pi.star_apply, RCLike.star_def]
    by_cases h1 : i = j
    · subst h1; simp only [↓reduceIte]
      by_cases h2 : d (σ i) = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        have hn : (‖d (σ i)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h2)
        rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sq]
        push_cast; field_simp [hn]
    · simp [h1]
  have hΦP : Φ * Pᴴ ∈ unitaryGroup (Fin n) ℂ :=
    Submonoid.mul_mem _ hΦ (Unitary.star_mem hP)
  have hSVD : diagonal d = (⟨P, hP⟩ : unitaryGroup (Fin n) ℂ) *
      diagonal (fun j ↦ (d' j : ℂ)) * (⟨Φ * Pᴴ, hΦP⟩ : unitaryGroup (Fin n) ℂ) := by
    ext i j
    have hmul1 : (P * diagonal fun j ↦ (d' j : ℂ)) i (σ.symm i) = (‖d i‖ : ℂ) := by
      simp [P, mul_diagonal, d', a]
    have hmul2 (r : Fin n) (hr : r ≠ σ.symm i) : (P * diagonal fun j ↦ (d' j : ℂ)) i r = 0 := by
      have hne : i ≠ σ r := fun h ↦ hr (by rw [h, Equiv.symm_apply_apply])
      simp [P, mul_diagonal, hne]
    have hmul3 (r : Fin n) : (Φ * Pᴴ) r j =
        if j = σ r then (if d (σ r) = 0 then 1 else d (σ r) / (‖d (σ r)‖ : ℂ)) else 0 := by
      simp only [Φ, P, diagonal_mul, conjTranspose_apply, Matrix.of_apply]
      split_ifs <;> simp
    change diagonal d i j = ∑ r : Fin n, (P * diagonal fun j ↦ (d' j : ℂ)) i r * (Φ * Pᴴ) r j
    rw [Finset.sum_eq_single (σ.symm i) (fun r _ hr ↦ by rw [hmul2 r hr, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [hmul1, hmul3, Equiv.apply_symm_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hd0 : d i = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte]
        have hn : (‖d i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd0)
        exact (mul_div_cancel₀ _ hn).symm
    · simp [hij, Ne.symm hij]
  have hsv : singularValuesVec (diagonal d) = d' := by
    ext i; rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (diagonal d) d'
      hd'_nonneg hd'_anti ⟨P, hP⟩ ⟨Φ * Pᴴ, hΦP⟩ hSVD i
  have hkf_eq : kyFanNorm (diagonal d) k = ∑ r ∈ Finset.range k,
      if hr : r < n then d' ⟨r, hr⟩ else 0 := by
    rw [kyFanNorm_eq_prefixSum_singularValuesVec, hsv]
    have hd'_eq : d' = fun i : Fin n ↦ if hi : (i : ℕ) < n then d' ⟨i, hi⟩ else 0 := by
      ext i; simp [i.isLt]
    conv_lhs => rw [hd'_eq]
    rw [TauCeti.prefixSum_eq_sum_range k (fun r ↦ if hr : r < n then d' ⟨r, hr⟩ else 0),
      min_eq_left hk]
  refine ⟨?_, ?_⟩
  · let s₀ : Finset (Fin n) :=
      (Finset.univ : Finset (Fin k)).map ((Fin.castLEEmb hk).trans σ.toEmbedding)
    have hs₀_card : s₀.card = k := by simp [s₀]
    refine ⟨s₀, hs₀_card, ?_⟩
    dsimp only [s₀]
    rw [hkf_eq, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (j : ℕ) < n := lt_of_lt_of_le j.isLt hk
    simp only [Fin.castLEEmb_apply, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
      hlt, ↓reduceDIte, d', a]
    rfl
  · rintro _ ⟨s, hscard, rfl⟩
    dsimp only
    rw [hkf_eq]
    let t : Finset (Fin n) := s.map σ.symm.toEmbedding
    have htcard : t.card = k := by rw [Finset.card_map, hscard]
    have hsum_t : ∑ i ∈ s, ‖d i‖ = ∑ j ∈ t, d' j := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [d', a]
    rw [hsum_t]
    let w : ℕ → ℝ := fun r ↦ if hr : r < n then d' ⟨r, hr⟩ else 0
    let c : ℕ → ℝ := fun r ↦ if hr : r < n then if (⟨r, hr⟩ : Fin n) ∈ t then 1 else 0 else 0
    have hlhs : ∑ j ∈ t, d' j = ∑ r ∈ Finset.range n, w r * c r := by
      rw [← Fin.sum_univ_eq_sum_range]
      calc ∑ j ∈ t, d' j
          = ∑ j : Fin n, if j ∈ t then d' j else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j : Fin n, w j * c j := Finset.sum_congr rfl fun j _ ↦ by
            simp only [w, c, j.isLt, ↓reduceDIte]; split_ifs <;> ring
    rw [hlhs]
    refine TauCeti.sum_range_mul_le_sum_range_of_sum_le hk (fun i _ hi ↦ ?_) (fun i hi ↦ ?_) ?_
      (fun i hi ↦ ?_) ?_
    · dsimp only [c]; split_ifs <;> norm_num
    · dsimp only [c]; split_ifs <;> norm_num
    · rw [← Fin.sum_univ_eq_sum_range]
      have hc : ∑ j : Fin n, c j = (t.card : ℝ) := by
        calc ∑ j : Fin n, c j
            = ∑ j : Fin n, if j ∈ t then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by simp [c, j.isLt]
          _ = ∑ _j ∈ t, (1 : ℝ) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = (t.card : ℝ) := by simp
      rw [hc, htcard]
    · have hi0 : i < n := Nat.lt_of_succ_lt hi
      simpa [w, hi0, hi] using hd'_anti (Fin.mk_le_mk.mpr (Nat.le_succ i))
    · dsimp only [w]; split_ifs <;> [exact hd'_nonneg _; exact le_rfl]

/-- Closed-form $k$-th discrepancy norm of a Hermitian matrix $A \in M_n(\mathbb{C})$
(`properties.tex`, lines 149--154). -/
theorem discrepancyNorm_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (k : ℕ) (hk : k ≤ n) :
    discrepancyNorm A k =
      ∑ r : Fin (k / 2),
        (hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩) +
      if h : k % 2 = 1 ∧ k < n then
        (hA.eigenvalues₀ ⟨k / 2, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - k / 2, by rw [Fintype.card_fin]; omega⟩) / 2
      else 0 := by
  let lam : Fin n → ℝ := fun i ↦ hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩
  have hlam_anti : Antitone lam := fun i j hij ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hdiag : discrepancyNorm A k = discrepancyNorm (diagonal fun i : Fin n ↦ (lam i : ℂ)) k := by
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hU := discrepancyNorm_unitary_conj hA.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) k
    rw [← star_eq_conjTranspose, ← hspec] at hU
    rw [hU]
    let π : Fin n ≃ Fin n :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans e
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = π.symm j then 1 else 0
    have hP : P ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (π.symm i)]
      · simp only [↓reduceIte, star_one, one_mul, π.symm.injective.eq_iff]
      · intro r _ hr
        have hne : ¬ r = π.symm i := hr
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hconj : ((⟨P, hP⟩ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i : Fin n ↦ (lam i : ℂ)) *
        ((⟨P, hP⟩ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      change ∑ r : Fin n, (P * diagonal fun s : Fin n ↦ (lam s : ℂ)) i r * (Pᴴ) r j =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) i j
      rw [Finset.sum_eq_single (π i)]
      · simp only [mul_diagonal, P, Matrix.of_apply, conjTranspose_apply, Equiv.symm_apply_apply,
          ↓reduceIte, one_mul, diagonal_apply, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, star_one, mul_one, lam,
            Matrix.IsHermitian.eigenvalues, π, e, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
        · simp [hij, Ne.symm hij]
      · intro r _ hr
        have hne : i ≠ π.symm r := fun h ↦ hr (by rw [h, Equiv.apply_symm_apply])
        simp [mul_diagonal, P, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hconj, discrepancyNorm_unitary_conj]
  rw [hdiag]
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i : Fin n ↦ (lam i : ℂ)
  let q := k / 2
  let RHS : ℝ :=
    ∑ r : Fin q, (lam ⟨r, by omega⟩ - lam ⟨n - 1 - r, by omega⟩) +
      if h : k % 2 = 1 ∧ k < n then
        (lam ⟨q, by omega⟩ - lam ⟨n - 1 - q, by omega⟩) / 2
      else 0
  have hRHS_eq :
      (∑ r : Fin (k / 2),
        (hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩) +
      if h : k % 2 = 1 ∧ k < n then
        (hA.eigenvalues₀ ⟨k / 2, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - k / 2, by rw [Fintype.card_fin]; omega⟩) / 2
      else 0) = RHS := rfl
  rw [hRHS_eq]
  change discrepancyNorm D k = RHS
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [RHS, q]
    rcases eq_or_lt_of_le hk with hkeq | hkn
    · have hq_def : q = n / 2 := by simp [q, hkeq]
      have hn0 : n ≠ 0 := by omega
      let α₀ : ℝ :=
        if h : n % 2 = 1 then lam ⟨q, by omega⟩
        else (lam ⟨q - 1, by omega⟩ + lam ⟨n - q, by omega⟩) / 2
      refine (discrepancyNorm_le_kyFanNorm_sub_smul D (α₀ : ℂ) k).trans ?_
      rw [hkeq]
      have hDsub : D - (α₀ : ℂ) • 1 = diagonal fun i : Fin n ↦ ((lam i - α₀ : ℝ) : ℂ) := by
        ext i j; simp [D, diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [hDsub]
      obtain ⟨s, hscard, hsval⟩ :=
        (isGreatest_kyFanNorm_diagonal le_rfl (d := fun i ↦ ((lam i - α₀ : ℝ) : ℂ))).1
      rw [← hsval]; dsimp only
      simp_rw [Complex.norm_real, Real.norm_eq_abs]
      have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hscard)
      rw [hs_univ]
      have hodd_false : ¬ (k % 2 = 1 ∧ k < n) := by omega
      simp only [RHS, hodd_false, ↓reduceDIte, add_zero]
      have hα_between (r : Fin q) :
          lam ⟨n - 1 - r, by omega⟩ ≤ α₀ ∧ α₀ ≤ lam ⟨r, by omega⟩ := by
        dsimp only [α₀]; split_ifs with hmod
        · exact ⟨hlam_anti (Fin.mk_le_mk.mpr (by omega)), hlam_anti (Fin.mk_le_mk.mpr (by omega))⟩
        · have h1 : lam ⟨n - 1 - r, by omega⟩ ≤ lam ⟨n - q, by omega⟩ :=
            hlam_anti (Fin.mk_le_mk.mpr (by omega))
          have h2 : lam ⟨n - q, by omega⟩ ≤ lam ⟨q - 1, by omega⟩ :=
            hlam_anti (Fin.mk_le_mk.mpr (by omega))
          have h3 : lam ⟨q - 1, by omega⟩ ≤ lam ⟨r, by omega⟩ :=
            hlam_anti (Fin.mk_le_mk.mpr (by omega))
          exact ⟨by linarith, by linarith⟩
      let S1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q
      let S2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - 1 - q < (i : ℕ)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
      have hS1 : ∑ i ∈ S1, |lam i - α₀| = ∑ r : Fin q, |lam ⟨r, by omega⟩ - α₀| := by
        symm
        refine Finset.sum_nbij (fun r : Fin q ↦ (⟨r, by omega⟩ : Fin n))
          (fun r _ ↦ by simp [S1, r.isLt])
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun _ _ ↦ rfl)
      have hS2 : ∑ i ∈ S2, |lam i - α₀| = ∑ r : Fin q, |lam ⟨n - 1 - r, by omega⟩ - α₀| := by
        symm
        refine Finset.sum_nbij (fun r : Fin q ↦ (⟨n - 1 - r, by omega⟩ : Fin n))
          (fun r _ ↦ by
            have hr := r.isLt
            simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun a _ b _ h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun i hi ↦ by
            have hmem := (Finset.mem_filter.mp hi).2
            refine ⟨⟨n - 1 - i, by omega⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp; omega)
          (fun _ _ ↦ rfl)
      have hpair : ∑ i : Fin n, |lam i - α₀| =
          (∑ r : Fin q, (|lam ⟨r, by omega⟩ - α₀| + |lam ⟨n - 1 - r, by omega⟩ - α₀|)) +
            if h : n % 2 = 1 then |lam ⟨q, by omega⟩ - α₀| else 0 := by
        rw [Finset.sum_add_distrib, ← hS1, ← hS2, ← Finset.sum_union hdisj]
        split_ifs with hmod
        · have hq_nmem : (⟨q, by omega⟩ : Fin n) ∉ S1 ∪ S2 := by
            simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [add_comm, ← Finset.sum_insert (f := fun i ↦ |lam i - α₀|) hq_nmem]
          congr 1; ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, true_and, true_iff, S1, S2, Fin.ext_iff]; omega
        · rw [add_zero]; congr 1; ext i
          have hi_lt : (i : ℕ) < n := i.isLt
          have h2q : 2 * q = n := by omega
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
            S1, S2]; omega
      rw [hpair]
      have hmid0 : (if h : n % 2 = 1 then |lam ⟨q, by omega⟩ - α₀| else 0) = 0 := by
        split_ifs with hmod
        · simp [α₀, hmod]
        · rfl
      rw [hmid0, add_zero]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).le
      obtain ⟨hlo, hhi⟩ := hα_between r
      rw [abs_of_nonneg (sub_nonneg.mpr hhi), abs_of_nonpos (sub_nonpos.mpr hlo)]; ring
    · let α₀ : ℝ := (lam ⟨q, by omega⟩ + lam ⟨n - 1 - q, by omega⟩) / 2
      let r_val : ℝ := (lam ⟨q, by omega⟩ - lam ⟨n - 1 - q, by omega⟩) / 2
      refine (discrepancyNorm_le_kyFanNorm_sub_smul D (α₀ : ℂ) k).trans ?_
      have hDsub : D - (α₀ : ℂ) • 1 = diagonal fun i : Fin n ↦ ((lam i - α₀ : ℝ) : ℂ) := by
        ext i j; simp [D, diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [hDsub]
      obtain ⟨s, hscard, hsval⟩ :=
        (isGreatest_kyFanNorm_diagonal hk (d := fun i ↦ ((lam i - α₀ : ℝ) : ℂ))).1
      rw [← hsval]; dsimp only
      simp_rw [Complex.norm_real, Real.norm_eq_abs]
      have hmid_le (i : Fin n) (hi1 : q ≤ (i : ℕ)) (hi2 : (i : ℕ) ≤ n - 1 - q) :
          |lam i - α₀| ≤ r_val := by
        have h1 : lam i ≤ lam ⟨q, by omega⟩ := hlam_anti (Fin.mk_le_mk.mpr hi1)
        have h2 : lam ⟨n - 1 - q, by omega⟩ ≤ lam i := hlam_anti (Fin.mk_le_mk.mpr hi2)
        rw [abs_le]; dsimp only [α₀, r_val]; constructor <;> linarith
      have hhi_eq (r : Fin q) : |lam ⟨r, by omega⟩ - α₀| = lam ⟨r, by omega⟩ - α₀ := by
        apply abs_of_nonneg
        have h1 : lam ⟨q, by omega⟩ ≤ lam ⟨r, by omega⟩ := hlam_anti (Fin.mk_le_mk.mpr (by omega))
        have h2 : lam ⟨n - 1 - q, by omega⟩ ≤ lam ⟨q, by omega⟩ :=
          hlam_anti (Fin.mk_le_mk.mpr (by omega))
        dsimp only [α₀]; linarith
      have hlo_eq (r : Fin q) :
          |lam ⟨n - 1 - r, by omega⟩ - α₀| = α₀ - lam ⟨n - 1 - r, by omega⟩ := by
        rw [← abs_neg, neg_sub]; apply abs_of_nonneg
        have h1 : lam ⟨n - 1 - r, by omega⟩ ≤ lam ⟨n - 1 - q, by omega⟩ :=
          hlam_anti (Fin.mk_le_mk.mpr (by omega))
        have h2 : lam ⟨n - 1 - q, by omega⟩ ≤ lam ⟨q, by omega⟩ :=
          hlam_anti (Fin.mk_le_mk.mpr (by omega))
        dsimp only [α₀]; linarith
      have hbound_all (i : Fin n) : |lam i - α₀| - r_val ≤
          if (i : ℕ) < q then (lam i - α₀) - r_val
          else if n - 1 - q < (i : ℕ) then (α₀ - lam i) - r_val else 0 := by
        split_ifs with h1 h2
        · rw [hhi_eq ⟨i, h1⟩]
        · have hr : n - 1 - (i : ℕ) < q := by omega
          have heq : (⟨n - 1 - (n - 1 - (i : ℕ)), by omega⟩ : Fin n) = i := by
            ext; dsimp; omega
          have := hlo_eq ⟨n - 1 - (i : ℕ), hr⟩; rw [heq] at this; rw [this]
        · linarith [hmid_le i (by omega) (by omega)]
      have hnonneg_all (i : Fin n) : (0 : ℝ) ≤
          if (i : ℕ) < q then (lam i - α₀) - r_val
          else if n - 1 - q < (i : ℕ) then (α₀ - lam i) - r_val else 0 := by
        split_ifs with h1 h2
        · have : lam ⟨q, by omega⟩ ≤ lam i := hlam_anti (Fin.mk_le_mk.mpr (by omega))
          dsimp only [α₀, r_val]; linarith
        · have : lam i ≤ lam ⟨n - 1 - q, by omega⟩ := hlam_anti (Fin.mk_le_mk.mpr (by omega))
          dsimp only [α₀, r_val]; linarith
        · exact le_rfl
      have hsum_step : ∑ i ∈ s, |lam i - α₀| - (k : ℝ) * r_val ≤
          ∑ i : Fin n, (if (i : ℕ) < q then (lam i - α₀) - r_val
            else if n - 1 - q < (i : ℕ) then (α₀ - lam i) - r_val else 0) := by
        calc ∑ i ∈ s, |lam i - α₀| - (k : ℝ) * r_val
            = ∑ i ∈ s, (|lam i - α₀| - r_val) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, hscard, nsmul_eq_mul]
          _ ≤ ∑ i ∈ s, (if (i : ℕ) < q then (lam i - α₀) - r_val
                else if n - 1 - q < (i : ℕ) then (α₀ - lam i) - r_val else 0) :=
              Finset.sum_le_sum fun i _ ↦ hbound_all i
          _ ≤ ∑ i : Fin n, _ := Finset.sum_le_univ_sum_of_nonneg hnonneg_all
      have hsum_eval : ∑ i : Fin n, (if (i : ℕ) < q then (lam i - α₀) - r_val
            else if n - 1 - q < (i : ℕ) then (α₀ - lam i) - r_val else 0) =
          (∑ r : Fin q, (lam ⟨r, by omega⟩ - lam ⟨n - 1 - r, by omega⟩)) - (2 * q : ℝ) * r_val := by
        let S1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q
        let S2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - 1 - q < (i : ℕ)
        have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
        let g : Fin n → ℝ := fun i ↦
          if (i : ℕ) < q then (lam i - α₀) - r_val
          else if n - 1 - q < (i : ℕ) then (α₀ - lam i) - r_val else 0
        have htot : ∑ i : Fin n, g i =
            (∑ i ∈ S1, ((lam i - α₀) - r_val)) + (∑ i ∈ S2, ((α₀ - lam i) - r_val)) := by
          calc ∑ i : Fin n, g i = ∑ i ∈ S1 ∪ S2, g i := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
                have h1 : ¬ (i : ℕ) < q := fun h ↦ hi (Finset.mem_union_left _ (by simp [S1, h]))
                have h2 : ¬ n - 1 - q < (i : ℕ) :=
                  fun h ↦ hi (Finset.mem_union_right _ (by simp [S2, h]))
                simp [g, h1, h2]
            _ = (∑ i ∈ S1, g i) + (∑ i ∈ S2, g i) := Finset.sum_union hdisj
            _ = (∑ i ∈ S1, ((lam i - α₀) - r_val)) + (∑ i ∈ S2, ((α₀ - lam i) - r_val)) := by
                congr 1
                · exact Finset.sum_congr rfl fun i hi ↦ by simp [g, (Finset.mem_filter.mp hi).2]
                · refine Finset.sum_congr rfl fun i hi ↦ ?_
                  have h2 := (Finset.mem_filter.mp hi).2
                  have h1 : ¬ (i : ℕ) < q := by omega
                  simp [g, h1, h2]
        have hS1 : ∑ i ∈ S1, ((lam i - α₀) - r_val) =
            ∑ r : Fin q, ((lam ⟨r, by omega⟩ - α₀) - r_val) := by
          symm
          refine Finset.sum_nbij (fun r : Fin q ↦ (⟨r, by omega⟩ : Fin n))
            (fun r _ ↦ by simp [S1, r.isLt])
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
            (fun _ _ ↦ rfl)
        have hS2 : ∑ i ∈ S2, ((α₀ - lam i) - r_val) =
            ∑ r : Fin q, ((α₀ - lam ⟨n - 1 - r, by omega⟩) - r_val) := by
          symm
          refine Finset.sum_nbij (fun r : Fin q ↦ (⟨n - 1 - r, by omega⟩ : Fin n))
            (fun r _ ↦ by
              have hr := r.isLt
              simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            (fun a _ b _ h ↦ by
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun i hi ↦ by
              have hmem := (Finset.mem_filter.mp hi).2
              refine ⟨⟨n - 1 - i, by omega⟩, Finset.mem_univ _, ?_⟩
              ext; dsimp; omega)
            (fun _ _ ↦ rfl)
        change ∑ i : Fin n, g i = _
        rw [htot, hS1, hS2, ← Finset.sum_add_distrib]
        calc ∑ r : Fin q, ((lam ⟨r, by omega⟩ - α₀ - r_val) +
              (α₀ - lam ⟨n - 1 - r, by omega⟩ - r_val))
            = ∑ r : Fin q, ((lam ⟨r, by omega⟩ - lam ⟨n - 1 - r, by omega⟩) - 2 * r_val) :=
              Finset.sum_congr rfl fun r _ ↦ by ring
          _ = (∑ r : Fin q, (lam ⟨r, by omega⟩ - lam ⟨n - 1 - r, by omega⟩)) -
                (2 * q : ℝ) * r_val := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]; ring
      rw [hsum_eval] at hsum_step
      by_cases hmod : k % 2 = 1
      · have hk_eq : (k : ℝ) = (2 * q : ℝ) + 1 := by exact_mod_cast (show k = 2 * q + 1 by omega)
        have hodd : k % 2 = 1 ∧ k < n := ⟨hmod, hkn⟩
        simp only [RHS, hodd, and_self, ↓reduceDIte]
        have hstep' : ∑ i ∈ s, |lam i - α₀| ≤
            (∑ r : Fin q, (lam ⟨r, by omega⟩ - lam ⟨n - 1 - r, by omega⟩)) + r_val := by
          rw [hk_eq] at hsum_step; linarith
        simpa [r_val] using hstep'
      · have hk_eq : (k : ℝ) = (2 * q : ℝ) := by exact_mod_cast (show k = 2 * q by omega)
        have hnot : ¬ (k % 2 = 1 ∧ k < n) := fun h ↦ hmod h.1
        simp only [RHS, hnot, ↓reduceDIte, add_zero]
        rw [hk_eq] at hsum_step; linarith
  · let w : Fin n → ℝ := fun i ↦
      if (i : ℕ) < q then 1
      else if n - 1 - q < (i : ℕ) then -1
      else if k % 2 = 1 ∧ k < n then
        if (i : ℕ) = q then 1 / 2
        else if (i : ℕ) = n - 1 - q then -1 / 2
        else 0
      else 0
    let M : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (w i : ℂ)
    have hw_abs (i : Fin n) : |w i| ≤ 1 := by dsimp only [w]; split_ifs <;> norm_num
    have hM_mem : M ∈ tracelessKyFanDualBall n k := by
      have hkf1 : kyFanNorm M 1 ≤ 1 := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [Subsingleton.elim M 0]
        obtain ⟨s, hscard, hsval⟩ := (isGreatest_kyFanNorm_diagonal (Nat.pos_of_ne_zero hn0)
          (d := fun i : Fin n ↦ (w i : ℂ))).1
        rw [← hsval]; dsimp only
        obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hscard
        simpa [Complex.norm_real, Real.norm_eq_abs] using hw_abs i₀
      have hsum_abs : ∑ i : Fin n, |w i| ≤ (k : ℝ) := by
        let S1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q
        let S2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - 1 - q < (i : ℕ)
        have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
        have hcard1 : S1.card = q := by
          have h : S1 = Finset.univ.map (Fin.castLEEmb (show q ≤ n by omega)) := by
            ext i; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castLEEmb_apply]
            exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
          rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hcard2 : S2.card = q := by
          let emb : Fin q ↪ Fin n :=
            ⟨fun r : Fin q ↦ (⟨n - 1 - r, by omega⟩ : Fin n),
              fun a b hab ↦ by
                have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)⟩
          have h : S2 = Finset.univ.map emb := by
            ext i; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hi
              refine ⟨⟨n - 1 - i, by omega⟩, Fin.ext ?_⟩
              change n - 1 - (n - 1 - (i : ℕ)) = (i : ℕ); omega
            · rintro ⟨r, rfl⟩
              have hr := r.isLt
              change n - 1 - q < n - 1 - (r : ℕ); omega
          rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        by_cases hodd : k % 2 = 1 ∧ k < n
        · let i1 : Fin n := ⟨q, by omega⟩
          let i2 : Fin n := ⟨n - 1 - q, by omega⟩
          have hi12 : i1 ≠ i2 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
          have hsplit : ∑ i : Fin n, |w i| =
              (∑ i ∈ S1, |w i|) + (∑ i ∈ S2, |w i|) + |w i1| + |w i2| := by
            have hsub : (S1 ∪ S2) ∪ {i1, i2} ⊆ Finset.univ := Finset.subset_univ _
            have hd1 : Disjoint (S1 ∪ S2) {i1, i2} := by
              rw [Finset.disjoint_right]; intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> simp [S1, S2, i1, i2] <;> omega
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_union hd1, Finset.sum_union hdisj, Finset.sum_pair hi12]; ring
            · intro i _ hi
              have h1 : ¬ (i : ℕ) < q := fun h ↦ hi (Finset.mem_union_left _
                (Finset.mem_union_left _ (by simp [S1, h])))
              have h2 : ¬ n - 1 - q < (i : ℕ) := fun h ↦
                hi (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S2, h])))
              have h3 : (i : ℕ) ≠ q := fun h ↦
                hi (Finset.mem_union_right _ (Finset.mem_insert_self _ _ |> fun hm ↦ by
                  rwa [show i = i1 by ext; exact h]))
              have h4 : (i : ℕ) ≠ n - 1 - q := fun h ↦
                hi (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                  (Finset.mem_singleton_self _) |> fun hm ↦ by rwa [show i = i2 by ext; exact h]))
              simp [w, h1, h2, hodd, h3, h4]
          rw [hsplit]
          have hs1 : ∑ i ∈ S1, |w i| = (q : ℝ) := by
            have hcongr : ∑ i ∈ S1, |w i| = ∑ _i ∈ S1, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [w, (Finset.mem_filter.mp hi).2]
            rw [hcongr, Finset.sum_const, hcard1, nsmul_eq_mul, mul_one]
          have hs2 : ∑ i ∈ S2, |w i| = (q : ℝ) := by
            have hcongr : ∑ i ∈ S2, |w i| = ∑ _i ∈ S2, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have h := (Finset.mem_filter.mp hi).2
                have h1 : ¬ (i : ℕ) < q := by omega
                simp [w, h1, h]
            rw [hcongr, Finset.sum_const, hcard2, nsmul_eq_mul, mul_one]
          have hw1 : |w i1| = 1 / 2 := by
            have h1 : ¬ (i1 : ℕ) < q := by dsimp [i1]; omega
            have h2 : ¬ n - 1 - q < (i1 : ℕ) := by dsimp [i1]; omega
            dsimp only [w]
            simp only [h1, h2, hodd, and_self, ↓reduceIte, i1]
            norm_num
          have hw2 : |w i2| = 1 / 2 := by
            have h1 : ¬ (i2 : ℕ) < q := by dsimp [i2]; omega
            have h2 : ¬ n - 1 - q < (i2 : ℕ) := by dsimp [i2]; omega
            have h3 : (i2 : ℕ) ≠ q := by dsimp [i2]; omega
            dsimp only [w]
            simp only [h1, h2, hodd, and_self, h3, ↓reduceIte, i2]
            norm_num
          rw [hs1, hs2, hw1, hw2]
          have hk_eq : (k : ℝ) = (q : ℝ) + (q : ℝ) + 1 := by
            exact_mod_cast (show k = q + q + 1 by omega)
          linarith
        · have hsplit : ∑ i : Fin n, |w i| = (∑ i ∈ S1, |w i|) + (∑ i ∈ S2, |w i|) := by
            rw [← Finset.sum_union hdisj]; symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
            have h1 : ¬ (i : ℕ) < q := fun h ↦ hi (Finset.mem_union_left _ (by simp [S1, h]))
            have h2 : ¬ n - 1 - q < (i : ℕ) := fun h ↦
              hi (Finset.mem_union_right _ (by simp [S2, h]))
            simp [w, h1, h2, hodd]
          rw [hsplit]
          have hs1 : ∑ i ∈ S1, |w i| = (q : ℝ) := by
            have hcongr : ∑ i ∈ S1, |w i| = ∑ _i ∈ S1, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [w, (Finset.mem_filter.mp hi).2]
            rw [hcongr, Finset.sum_const, hcard1, nsmul_eq_mul, mul_one]
          have hs2 : ∑ i ∈ S2, |w i| = (q : ℝ) := by
            have hcongr : ∑ i ∈ S2, |w i| = ∑ _i ∈ S2, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have h := (Finset.mem_filter.mp hi).2
                have h1 : ¬ (i : ℕ) < q := by omega
                simp [w, h1, h]
            rw [hcongr, Finset.sum_const, hcard2, nsmul_eq_mul, mul_one]
          rw [hs1, hs2]
          exact_mod_cast (show q + q ≤ k by omega)
      have hkfn : kyFanNorm M n ≤ (k : ℝ) := by
        obtain ⟨s, hscard, hsval⟩ :=
          (isGreatest_kyFanNorm_diagonal le_rfl (d := fun i : Fin n ↦ (w i : ℂ))).1
        have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hscard)
        rw [← hsval]; dsimp only; rw [hs_univ]
        simpa [Complex.norm_real, Real.norm_eq_abs] using hsum_abs
      have htrM : M.trace = 0 := by
        have hw_rev (i : Fin n) : w i.rev = -w i := by
          dsimp only [w]
          have hrev_val : (i.rev : ℕ) = n - 1 - (i : ℕ) := by simp [Fin.val_rev]; omega
          have hi_lt : (i : ℕ) < n := i.isLt
          have hq_eq : q = k / 2 := rfl
          rw [hrev_val]
          split_ifs <;> norm_num <;> omega
        have hsum_neg : ∑ i : Fin n, w i = -∑ i : Fin n, w i := by
          calc ∑ i : Fin n, w i = ∑ i : Fin n, w i.rev := (Equiv.sum_comp Fin.revPerm w).symm
            _ = ∑ i : Fin n, (-w i) := Finset.sum_congr rfl fun i _ ↦ hw_rev i
            _ = -∑ i : Fin n, w i := Finset.sum_neg_distrib (f := w)
        have hsum0 : ∑ i : Fin n, w i = 0 := by linarith
        simp only [M, trace_diagonal, ← Complex.ofReal_sum, hsum0, Complex.ofReal_zero]
      exact (mem_tracelessKyFanDualBall_iff).mpr ⟨(mem_kyFanDualBall_iff).mpr ⟨hkf1, hkfn⟩, htrM⟩
    have htrDM : (D * M).trace.re = RHS := by
      have hprod : (D * M).trace.re = ∑ i : Fin n, lam i * w i := by
        simp [D, M, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
      rw [hprod]
      let S1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < q
      let S2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ n - 1 - q < (i : ℕ)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
      have hS1 : ∑ i ∈ S1, lam i * w i = ∑ r : Fin q, lam ⟨r, by omega⟩ := by
        symm
        refine Finset.sum_nbij (fun r : Fin q ↦ (⟨r, by omega⟩ : Fin n))
          (fun r _ ↦ by simp [S1, r.isLt])
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun r _ ↦ by simp [w, r.isLt])
      have hS2 : ∑ i ∈ S2, lam i * w i = ∑ r : Fin q, (-lam ⟨n - 1 - r, by omega⟩) := by
        symm
        refine Finset.sum_nbij (fun r : Fin q ↦ (⟨n - 1 - r, by omega⟩ : Fin n))
          (fun r _ ↦ by
            have hr := r.isLt
            simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun a _ b _ h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun i hi ↦ by
            have hmem := (Finset.mem_filter.mp hi).2
            refine ⟨⟨n - 1 - i, by omega⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp; omega)
          (fun r _ ↦ by
            have hr := r.isLt
            have h1 : ¬ n - 1 - (r : ℕ) < q := by omega
            have h2 : n - 1 - q < n - 1 - (r : ℕ) := by omega
            simp [w, h1, h2])
      by_cases hodd : k % 2 = 1 ∧ k < n
      · let i1 : Fin n := ⟨q, by omega⟩
        let i2 : Fin n := ⟨n - 1 - q, by omega⟩
        have hi12 : i1 ≠ i2 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
        have hd1 : Disjoint (S1 ∪ S2) {i1, i2} := by
          rw [Finset.disjoint_right]; intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> simp [S1, S2, i1, i2] <;> omega
        have hsplit : ∑ i : Fin n, lam i * w i =
            (∑ i ∈ S1, lam i * w i) + (∑ i ∈ S2, lam i * w i) + lam i1 * w i1 + lam i2 * w i2 := by
          rw [← Finset.sum_subset (Finset.subset_univ ((S1 ∪ S2) ∪ {i1, i2}))]
          · rw [Finset.sum_union hd1, Finset.sum_union hdisj, Finset.sum_pair hi12]; ring
          · intro i _ hi
            have h1 : ¬ (i : ℕ) < q := fun h ↦ hi (Finset.mem_union_left _
              (Finset.mem_union_left _ (by simp [S1, h])))
            have h2 : ¬ n - 1 - q < (i : ℕ) := fun h ↦
              hi (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [S2, h])))
            have h3 : (i : ℕ) ≠ q := fun h ↦
              hi (Finset.mem_union_right _ (Finset.mem_insert_self _ _ |> fun hm ↦ by
                rwa [show i = i1 by ext; exact h]))
            have h4 : (i : ℕ) ≠ n - 1 - q := fun h ↦
              hi (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self _) |> fun hm ↦ by rwa [show i = i2 by ext; exact h]))
            simp [w, h1, h2, hodd, h3, h4]
        have hw1 : w i1 = 1 / 2 := by
          have h1 : ¬ (i1 : ℕ) < q := by dsimp [i1]; omega
          have h2 : ¬ n - 1 - q < (i1 : ℕ) := by dsimp [i1]; omega
          dsimp only [w]
          simp only [h1, h2, hodd, and_self, ↓reduceIte, i1]
        have hw2 : w i2 = -1 / 2 := by
          have h1 : ¬ (i2 : ℕ) < q := by dsimp [i2]; omega
          have h2 : ¬ n - 1 - q < (i2 : ℕ) := by dsimp [i2]; omega
          have h3 : (i2 : ℕ) ≠ q := by dsimp [i2]; omega
          dsimp only [w]
          simp only [h1, h2, hodd, and_self, h3, ↓reduceIte, i2]
        rw [hsplit, hS1, hS2, hw1, hw2, ← Finset.sum_add_distrib]
        simp only [RHS, hodd, and_self, ↓reduceDIte, i1, i2, ← sub_eq_add_neg]; ring
      · have hsplit : ∑ i : Fin n, lam i * w i =
            (∑ i ∈ S1, lam i * w i) + (∑ i ∈ S2, lam i * w i) := by
          rw [← Finset.sum_union hdisj]; symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have h1 : ¬ (i : ℕ) < q := fun h ↦ hi (Finset.mem_union_left _ (by simp [S1, h]))
          have h2 : ¬ n - 1 - q < (i : ℕ) := fun h ↦
            hi (Finset.mem_union_right _ (by simp [S2, h]))
          simp [w, h1, h2, hodd]
        rw [hsplit, hS1, hS2, ← Finset.sum_add_distrib]
        simp only [RHS, hodd, ↓reduceDIte, add_zero, ← sub_eq_add_neg]
    rw [← htrDM]
    exact (isGreatest_re_trace_tracelessKyFanDualBall D k).2 ⟨M, hM_mem, rfl⟩

/-- Closed-form discrepancy values of a Hermitian matrix $A \in M_n(\mathbb{C})$
(`properties.tex`, lines 149--154). -/
theorem discrepancyValues_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (i : Fin n) :
    discrepancyValues A i =
      if (i : ℕ) / 2 < n / 2 then
        (hA.eigenvalues₀ ⟨(i : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - (i : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩) / 2
      else 0 := by
  let f : ℕ → ℝ := fun r ↦
    if hr : r < n / 2 then
      hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ -
        hA.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩
    else 0
  have hnorm (k : ℕ) (hk : k ≤ n) :
      discrepancyNorm A k =
        (∑ r ∈ Finset.range (k / 2), f r) + if k % 2 = 1 ∧ k < n then f (k / 2) / 2 else 0 := by
    rw [discrepancyNorm_of_isHermitian hA k hk, ← Fin.sum_univ_eq_sum_range]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by simp [f, show (r : ℕ) < n / 2 by omega]
    · split_ifs with h
      · simp [f, show k / 2 < n / 2 by omega]
      · rfl
  rw [discrepancyValues_apply, hnorm ((i : ℕ) + 1) (by omega), hnorm (i : ℕ) (by omega)]
  by_cases hpar : (i : ℕ) % 2 = 0
  · have hdiv : ((i : ℕ) + 1) / 2 = (i : ℕ) / 2 := by omega
    have hmod1 : ((i : ℕ) + 1) % 2 = 1 := by omega
    have hmod0 : ¬ ((i : ℕ) % 2 = 1 ∧ (i : ℕ) < n) := by omega
    rw [hdiv]; simp only [hmod0, ↓reduceIte, add_zero, add_sub_cancel_left]
    by_cases hlt : (i : ℕ) + 1 < n
    · have hhalf : (i : ℕ) / 2 < n / 2 := by omega
      simp [hmod1, hlt, hhalf, f]
    · have hhalf : ¬ (i : ℕ) / 2 < n / 2 := by omega
      simp [hlt, hhalf]
  · have hdiv : ((i : ℕ) + 1) / 2 = (i : ℕ) / 2 + 1 := by omega
    have hmod1 : ¬ (((i : ℕ) + 1) % 2 = 1 ∧ (i : ℕ) + 1 < n) := by omega
    have hmod0 : (i : ℕ) % 2 = 1 ∧ (i : ℕ) < n := ⟨by omega, i.isLt⟩
    have hhalf : (i : ℕ) / 2 < n / 2 := by omega
    rw [hdiv, Finset.sum_range_succ]
    simp only [hmod1, hmod0, and_self, hhalf, ↓reduceIte, add_zero, f, ↓reduceDIte]; ring

/-- **Paired equality for Hermitian matrices**: $\delta_{2r}(A) = \delta_{2r + 1}(A) =
\mathrm{spr}^+(A)_r / 2$ for every $r < \lfloor n / 2 \rfloor$. -/
theorem discrepancyValues_of_isHermitian_pair {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (r : Fin (n / 2)) :
    discrepancyValues A ⟨2 * (r : ℕ), by omega⟩ = spectralSpread hA r / 2 ∧
      discrepancyValues A ⟨2 * (r : ℕ) + 1, by omega⟩ = spectralSpread hA r / 2 := by
  constructor
  · rw [discrepancyValues_of_isHermitian hA]
    have h1 : (2 * (r : ℕ)) / 2 = (r : ℕ) := by omega
    simp [h1, r.isLt, spectralSpread_apply]
  · rw [discrepancyValues_of_isHermitian hA]
    have h1 : (2 * (r : ℕ) + 1) / 2 = (r : ℕ) := by omega
    simp [h1, r.isLt, spectralSpread_apply]

/-- When $n$ is odd, the last discrepancy value of any Hermitian matrix $A \in M_n(\mathbb{C})$
vanishes: $\delta_{n - 1}(A) = 0$. -/
theorem discrepancyValues_of_isHermitian_odd_last {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hodd : n % 2 = 1) :
    discrepancyValues A ⟨n - 1, by omega⟩ = 0 := by
  rw [discrepancyValues_of_isHermitian hA]
  have h1 : ¬ (n - 1) / 2 < n / 2 := by omega
  simp [h1]

/-- Nonincreasing orthonormal eigenbasis of a Hermitian matrix $A \in M_n(\mathbb{C})$ indexed
by `Fin n`, matching `hA.eigenvalues₀`. -/
def hermitianDiscrepancyEigenbasis {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    Fin n → EuclideanSpace ℂ (Fin n) :=
  let eqCard : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  fun r : Fin n ↦ hA.eigenvectorBasis (eqCard ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩)

theorem hermitianDiscrepancyEigenbasis_def {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    hermitianDiscrepancyEigenbasis hA =
      let eqCard : Fin (Fintype.card (Fin n)) ≃ Fin n :=
        Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      fun r : Fin n ↦ hA.eigenvectorBasis (eqCard ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩) := by
  rfl

@[simp, grind =] theorem hermitianDiscrepancyEigenbasis_apply {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (r : Fin n) :
    hermitianDiscrepancyEigenbasis hA r =
      hA.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
          ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩) := by
  rfl

/-- `hermitianDiscrepancyEigenbasis hA` is orthonormal. -/
theorem orthonormal_hermitianDiscrepancyEigenbasis {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Orthonormal ℂ (hermitianDiscrepancyEigenbasis hA) := by
  let eqCard : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  refine hA.eigenvectorBasis.orthonormal.comp _ fun a b hab ↦ ?_
  have hval := congrArg Fin.val (eqCard.injective hab)
  exact Fin.ext hval

/-- Each vector `hermitianDiscrepancyEigenbasis hA r` is an eigenvector of `A` with eigenvalue
`hA.eigenvalues₀ r`. -/
theorem toEuclideanLin_hermitianDiscrepancyEigenbasis {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (r : Fin n) :
    toEuclideanLin A (hermitianDiscrepancyEigenbasis hA r) =
      ((hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ : ℝ) : ℂ) •
        hermitianDiscrepancyEigenbasis hA r := by
  let eqCard : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hmul := hA.mulVec_eigenvectorBasis (eqCard ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩)
  ext s
  have hs := congr_fun hmul s
  simp only [hermitianDiscrepancyEigenbasis_apply, toLpLin_apply, Matrix.IsHermitian.eigenvalues,
    eqCard, Equiv.symm_apply_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] at hs ⊢
  exact hs

/-- Explicit paired eigenvector $k$-frame $(x, y)$ constructed from vectors $v_0, \dots, v_{n-1}$
for $k \le 2\lfloor n / 2 \rfloor$ (`properties.tex`, lines 150--151):
$x_{2r} = (-v_r + v_{n-1-r})/\sqrt{2}$, $y_{2r} = (-v_r - v_{n-1-r})/\sqrt{2}$, and
$x_{2r+1} = y_{2r}$, $y_{2r+1} = x_{2r}$. -/
def pairedEigenvectorFrame (n k : ℕ) (hk : k ≤ 2 * (n / 2))
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    (Fin k → EuclideanSpace ℂ (Fin n)) × (Fin k → EuclideanSpace ℂ (Fin n)) :=
  (fun j : Fin k ↦
    let r : Fin n := ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩
    let r' : Fin n := ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩
    if (j : ℕ) % 2 = 0 then (Real.sqrt 2)⁻¹ • (-v r + v r')
    else (Real.sqrt 2)⁻¹ • (-v r - v r'),
   fun j : Fin k ↦
    let r : Fin n := ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩
    let r' : Fin n := ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩
    if (j : ℕ) % 2 = 0 then (Real.sqrt 2)⁻¹ • (-v r - v r')
    else (Real.sqrt 2)⁻¹ • (-v r + v r'))

theorem pairedEigenvectorFrame_def (n k : ℕ) (hk : k ≤ 2 * (n / 2))
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    pairedEigenvectorFrame n k hk v =
      (fun j : Fin k ↦
        let r : Fin n := ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩
        let r' : Fin n := ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩
        if (j : ℕ) % 2 = 0 then (Real.sqrt 2)⁻¹ • (-v r + v r')
        else (Real.sqrt 2)⁻¹ • (-v r - v r'),
       fun j : Fin k ↦
        let r : Fin n := ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩
        let r' : Fin n := ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩
        if (j : ℕ) % 2 = 0 then (Real.sqrt 2)⁻¹ • (-v r - v r')
        else (Real.sqrt 2)⁻¹ • (-v r + v r')) := by
  rfl

@[simp, grind =] theorem pairedEigenvectorFrame_fst_apply (n k : ℕ) (hk : k ≤ 2 * (n / 2))
    (v : Fin n → EuclideanSpace ℂ (Fin n)) (j : Fin k) :
    (pairedEigenvectorFrame n k hk v).1 j =
      if (j : ℕ) % 2 = 0 then
        (Real.sqrt 2)⁻¹ •
          (-v ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ +
            v ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩)
      else
        (Real.sqrt 2)⁻¹ •
          (-v ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ -
            v ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩) := by
  rfl

@[simp, grind =] theorem pairedEigenvectorFrame_snd_apply (n k : ℕ) (hk : k ≤ 2 * (n / 2))
    (v : Fin n → EuclideanSpace ℂ (Fin n)) (j : Fin k) :
    (pairedEigenvectorFrame n k hk v).2 j =
      if (j : ℕ) % 2 = 0 then
        (Real.sqrt 2)⁻¹ •
          (-v ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ -
            v ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩)
      else
        (Real.sqrt 2)⁻¹ •
          (-v ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ +
            v ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩) := by
  rfl

/-- Canonical paired eigenvector $k$-frame of a Hermitian matrix $A \in M_n(\mathbb{C})$ for
$k \le 2\lfloor n / 2 \rfloor$. -/
def hermitianDiscrepancyFrame {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (k : ℕ) (hk : k ≤ 2 * (n / 2)) :
    (Fin k → EuclideanSpace ℂ (Fin n)) × (Fin k → EuclideanSpace ℂ (Fin n)) :=
  pairedEigenvectorFrame n k hk (hermitianDiscrepancyEigenbasis hA)

theorem hermitianDiscrepancyFrame_def {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (k : ℕ) (hk : k ≤ 2 * (n / 2)) :
    hermitianDiscrepancyFrame hA k hk =
      pairedEigenvectorFrame n k hk (hermitianDiscrepancyEigenbasis hA) := by
  rfl

@[simp, grind =] theorem hermitianDiscrepancyFrame_fst_apply {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ 2 * (n / 2)) (j : Fin k) :
    (hermitianDiscrepancyFrame hA k hk).1 j =
      if (j : ℕ) % 2 = 0 then
        (Real.sqrt 2)⁻¹ •
          (-hermitianDiscrepancyEigenbasis hA ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ +
            hermitianDiscrepancyEigenbasis hA ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩)
      else
        (Real.sqrt 2)⁻¹ •
          (-hermitianDiscrepancyEigenbasis hA ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ -
            hermitianDiscrepancyEigenbasis hA ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩) := by
  rfl

@[simp, grind =] theorem hermitianDiscrepancyFrame_snd_apply {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ 2 * (n / 2)) (j : Fin k) :
    (hermitianDiscrepancyFrame hA k hk).2 j =
      if (j : ℕ) % 2 = 0 then
        (Real.sqrt 2)⁻¹ •
          (-hermitianDiscrepancyEigenbasis hA ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ -
            hermitianDiscrepancyEigenbasis hA ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩)
      else
        (Real.sqrt 2)⁻¹ •
          (-hermitianDiscrepancyEigenbasis hA ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ +
            hermitianDiscrepancyEigenbasis hA ⟨n - 1 - (j : ℕ) / 2, by have := j.isLt; omega⟩) := by
  rfl

private lemma pairedEigenvectorFrame_inner_pair {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : Orthonormal ℂ v) (r₁ r₂ : Fin n) (s₁ s₂ t₁ t₂ : ℂ)
    (h1 : (r₁ : ℕ) < n / 2) (h2 : (r₂ : ℕ) < n / 2) :
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    inner ℂ (c • (s₁ • v r₁ + t₁ • v ⟨n - 1 - r₁, by omega⟩))
      (c • (s₂ • v r₂ + t₂ • v ⟨n - 1 - r₂, by omega⟩)) =
      if r₁ = r₂ then (1 / 2 : ℂ) * (starRingEnd ℂ s₁ * s₂ + starRingEnd ℂ t₁ * t₂) else 0 := by
  intro c
  have hc_sq : starRingEnd ℂ c * c = (1 / 2 : ℂ) := by
    simp only [c, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hdisj1 : r₁ ≠ ⟨n - 1 - r₂, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hdisj2 : (⟨n - 1 - r₁, by omega⟩ : Fin n) ≠ r₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hrev_eq : (⟨n - 1 - r₁, by omega⟩ : Fin n) = ⟨n - 1 - r₂, by omega⟩ ↔ r₁ = r₂ := by
    constructor
    · intro h; have := congrArg Fin.val h; dsimp at this; ext; omega
    · intro h; subst h; rfl
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, hc_sq, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [orthonormal_iff_ite.mp hv, hdisj1, hdisj2, hrev_eq, ↓reduceIte, mul_zero,
    add_zero, zero_add]
  split_ifs <;> simp

/-- For any orthonormal family $v$ and any $k \le 2\lfloor n / 2 \rfloor$ (even or odd),
`pairedEigenvectorFrame n k hk v` belongs to `variationalDiscrepancyFrameSet n k` and satisfies
$\langle x_j, y_j \rangle = 0$ termwise. -/
theorem pairedEigenvectorFrame_mem_variationalDiscrepancyFrameSet
    {k : ℕ} (hk : k ≤ 2 * (n / 2)) {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℂ v) :
    pairedEigenvectorFrame n k hk v ∈ variationalDiscrepancyFrameSet n k ∧
      ∀ j : Fin k,
        inner ℂ ((pairedEigenvectorFrame n k hk v).1 j)
          ((pairedEigenvectorFrame n k hk v).2 j) = 0 := by
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hsmul (w : EuclideanSpace ℂ (Fin n)) : ((Real.sqrt 2)⁻¹ : ℝ) • w = c • w := by
    simp [c, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  let x := (pairedEigenvectorFrame n k hk v).1
  let y := (pairedEigenvectorFrame n k hk v).2
  have hx_on : Orthonormal ℂ x := by
    rw [orthonormal_iff_ite]; intro i j
    have hi : (i : ℕ) / 2 < n / 2 := by omega
    have hj : (j : ℕ) / 2 < n / 2 := by omega
    dsimp only [x]; simp only [pairedEigenvectorFrame_fst_apply, hsmul]
    by_cases hpi : (i : ℕ) % 2 = 0 <;> by_cases hpj : (j : ℕ) % 2 = 0
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) 1 1 hi hj
      simp only [neg_smul, one_smul] at h
      rw [h]; split_ifs with hdiv hij hij
      · norm_num
      · exact absurd (Fin.ext (by have := congrArg Fin.val hdiv; dsimp at this; omega)) hij
      · subst hij; exact absurd rfl hdiv
      · rfl
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) 1 (-1) hi hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
      have hne : i ≠ j := fun heq ↦ hpj (heq ▸ hpi)
      rw [h]; simp [hne]
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) (-1) 1 hi hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
      have hne : i ≠ j := fun heq ↦ hpi (heq ▸ hpj)
      rw [h]; simp [hne]
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) (-1) (-1) hi hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
      rw [h]; split_ifs with hdiv hij hij
      · norm_num
      · exact absurd (Fin.ext (by have := congrArg Fin.val hdiv; dsimp at this; omega)) hij
      · subst hij; exact absurd rfl hdiv
      · rfl
  have hy_on : Orthonormal ℂ y := by
    rw [orthonormal_iff_ite]; intro i j
    have hi : (i : ℕ) / 2 < n / 2 := by omega
    have hj : (j : ℕ) / 2 < n / 2 := by omega
    dsimp only [y]; simp only [pairedEigenvectorFrame_snd_apply, hsmul]
    by_cases hpi : (i : ℕ) % 2 = 0 <;> by_cases hpj : (j : ℕ) % 2 = 0
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) (-1) (-1) hi hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
      rw [h]; split_ifs with hdiv hij hij
      · norm_num
      · exact absurd (Fin.ext (by have := congrArg Fin.val hdiv; dsimp at this; omega)) hij
      · subst hij; exact absurd rfl hdiv
      · rfl
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) (-1) 1 hi hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
      have hne : i ≠ j := fun heq ↦ hpj (heq ▸ hpi)
      rw [h]; simp [hne]
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) 1 (-1) hi hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
      have hne : i ≠ j := fun heq ↦ hpi (heq ▸ hpj)
      rw [h]; simp [hne]
    · simp only [hpi, hpj, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(i : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) 1 1 hi hj
      simp only [neg_smul, one_smul] at h
      rw [h]; split_ifs with hdiv hij hij
      · norm_num
      · exact absurd (Fin.ext (by have := congrArg Fin.val hdiv; dsimp at this; omega)) hij
      · subst hij; exact absurd rfl hdiv
      · rfl
  have hxy_zero (j : Fin k) : inner ℂ (x j) (y j) = 0 := by
    have hj : (j : ℕ) / 2 < n / 2 := by omega
    dsimp only [x, y]
    simp only [pairedEigenvectorFrame_fst_apply, pairedEigenvectorFrame_snd_apply, hsmul]
    by_cases hp : (j : ℕ) % 2 = 0
    · simp only [hp, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(j : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) 1 (-1) hj hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg, ↓reduceIte] at h; rw [h]; norm_num
    · simp only [hp, ↓reduceIte]
      have h := pairedEigenvectorFrame_inner_pair hv ⟨(j : ℕ) / 2, by omega⟩
        ⟨(j : ℕ) / 2, by omega⟩ (-1) (-1) (-1) 1 hj hj
      simp only [neg_smul, one_smul, ← sub_eq_add_neg, ↓reduceIte] at h; rw [h]; norm_num
  exact ⟨(mem_variationalDiscrepancyFrameSet_iff).mpr
    ⟨hx_on, hy_on, Finset.sum_eq_zero fun j _ ↦ hxy_zero j⟩, hxy_zero⟩

/-- For any orthonormal nonincreasing eigenbasis $v$ of a Hermitian matrix $A \in M_n(\mathbb{C})$
and any $k \le 2\lfloor n / 2 \rfloor$, each term $\langle A x_j, y_j \rangle$ is nonnegative real
and the frame attains `discrepancyNorm A k`. -/
theorem pairedEigenvectorFrame_sum_norm_inner_eq {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ 2 * (n / 2))
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℂ v)
    (hAv : ∀ r : Fin n, toEuclideanLin A (v r) =
      ((hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩ : ℝ) : ℂ) • v r) :
    let p := pairedEigenvectorFrame n k hk v
    (∀ j : Fin k,
      inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j) =
        (((hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩) / 2 : ℝ) :
          ℂ)) ∧
      ∑ j : Fin k, ‖inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j)‖ = discrepancyNorm A k := by
  intro p
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hsmul (w : EuclideanSpace ℂ (Fin n)) : ((Real.sqrt 2)⁻¹ : ℝ) • w = c • w := by
    simp [c, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hinner_term (j : Fin k) :
      inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j) =
        (((hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩) / 2 : ℝ) :
          ℂ) := by
    have hj : (j : ℕ) / 2 < n / 2 := by omega
    let r : Fin n := ⟨(j : ℕ) / 2, by omega⟩
    let r' : Fin n := ⟨n - 1 - (j : ℕ) / 2, by omega⟩
    let lam1 : ℝ := hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩
    let lam2 : ℝ := hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩
    dsimp only [p]
    simp only [pairedEigenvectorFrame_fst_apply, pairedEigenvectorFrame_snd_apply, hsmul]
    by_cases hp : (j : ℕ) % 2 = 0
    · simp only [hp, ↓reduceIte]
      have hAx : toEuclideanLin A (c • (-v r + v r')) =
          c • ((-(lam1 : ℂ)) • v r + (lam2 : ℂ) • v r') := by
        rw [map_smul, map_add, map_neg, hAv r, hAv r', neg_smul]
      change inner ℂ (toEuclideanLin A (c • (-v r + v r'))) (c • (-v r - v r')) =
        (((lam1 - lam2) / 2 : ℝ) : ℂ)
      rw [hAx]
      have h := pairedEigenvectorFrame_inner_pair hv r r (-(lam1 : ℂ)) (-1) (lam2 : ℂ) (-1) hj hj
      have hr' : (⟨n - 1 - (r : ℕ), by omega⟩ : Fin n) = r' := rfl
      rw [hr'] at h
      simp only [↓reduceIte] at h
      rw [show c • (-v r - v r') = c • ((-1 : ℂ) • v r + (-1 : ℂ) • v r') by
        simp [sub_eq_add_neg]]
      rw [h, show (1 / 2 : ℂ) * ((starRingEnd ℂ) (-(lam1 : ℂ)) * (-1) +
          (starRingEnd ℂ) (lam2 : ℂ) * (-1)) = (((lam1 - lam2) / 2 : ℝ) : ℂ) by
        simp [Complex.conj_ofReal]; ring]
    · simp only [hp, ↓reduceIte]
      have hAx : toEuclideanLin A (c • (-v r - v r')) =
          c • ((-(lam1 : ℂ)) • v r + (-(lam2 : ℂ)) • v r') := by
        rw [map_smul, map_sub, map_neg, hAv r, hAv r', sub_eq_add_neg, neg_smul, neg_smul]
      change inner ℂ (toEuclideanLin A (c • (-v r - v r'))) (c • (-v r + v r')) =
        (((lam1 - lam2) / 2 : ℝ) : ℂ)
      rw [hAx]
      have h := pairedEigenvectorFrame_inner_pair hv r r (-(lam1 : ℂ)) (-1) (-(lam2 : ℂ)) 1 hj hj
      have hr' : (⟨n - 1 - (r : ℕ), by omega⟩ : Fin n) = r' := rfl
      rw [hr'] at h
      simp only [↓reduceIte] at h
      rw [show c • (-v r + v r') = c • ((-1 : ℂ) • v r + (1 : ℂ) • v r') by simp]
      rw [h, show (1 / 2 : ℂ) * ((starRingEnd ℂ) (-(lam1 : ℂ)) * (-1) +
          (starRingEnd ℂ) (-(lam2 : ℂ)) * 1) = (((lam1 - lam2) / 2 : ℝ) : ℂ) by
        simp [Complex.conj_ofReal]; ring]
  refine ⟨hinner_term, ?_⟩
  have hnorm_term (j : Fin k) :
      ‖inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j)‖ =
        (hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩) / 2 := by
    have hj : (j : ℕ) / 2 < n / 2 := by omega
    have hdiff_nonneg :
        0 ≤ (hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩) / 2 := by
      have hge :
          hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ ≤
            hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      linarith
    rw [hinner_term j, Complex.norm_real, Real.norm_of_nonneg hdiff_nonneg]
  simp_rw [hnorm_term]
  rw [discrepancyNorm_of_isHermitian hA k (by omega)]
  let g : ℕ → ℝ := fun r ↦
    if hr : r < n / 2 then
      hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ -
        hA.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩
    else 0
  have hpair_sum (m : ℕ) :
      ∑ i ∈ Finset.range (2 * m), g (i / 2) / 2 = ∑ r ∈ Finset.range m, g r := by
    induction m with
    | zero => simp
    | succ s ih =>
      rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hd1 : (2 * s) / 2 = s := by omega
      have hd2 : (2 * s + 1) / 2 = s := by omega
      rw [hd1, hd2]; ring
  have hconv : (∑ j : Fin k,
      (hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ -
        hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩) / 2) =
      ∑ j : Fin k, g ((j : ℕ) / 2) / 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [g, show (j : ℕ) / 2 < n / 2 by omega]
  rw [hconv, Fin.sum_univ_eq_sum_range (f := fun j ↦ g (j / 2) / 2)]
  have hrhs_sum :
      (∑ r : Fin (k / 2),
        (hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ -
          hA.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩)) =
        ∑ r ∈ Finset.range (k / 2), g r := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, show (r : ℕ) < n / 2 by omega]
  rw [hrhs_sum]
  by_cases hpar : k % 2 = 0
  · have hnot : ¬ (k % 2 = 1 ∧ k < n) := by omega
    simp only [hnot, ↓reduceDIte, add_zero]
    conv_lhs => rw [show k = 2 * (k / 2) by omega, hpair_sum (k / 2)]
  · have hodd : k % 2 = 1 ∧ k < n := ⟨by omega, by omega⟩
    split_ifs
    conv_lhs =>
      rw [show k = 2 * (k / 2) + 1 by omega, Finset.sum_range_succ, hpair_sum (k / 2)]
    have hdiv : (2 * (k / 2)) / 2 = k / 2 := by omega
    rw [hdiv]
    simp only [g, show k / 2 < n / 2 by omega, ↓reduceDIte]

/-- For a Hermitian matrix $A \in M_n(\mathbb{C})$ and every $k \le 2\lfloor n / 2 \rfloor$,
`partialIsometryDiscrepancyNorm A k = discrepancyNorm A k`. -/
theorem partialIsometryDiscrepancyNorm_of_isHermitian {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ 2 * (n / 2)) :
    partialIsometryDiscrepancyNorm A k = discrepancyNorm A k := by
  refine le_antisymm (partialIsometryDiscrepancyNorm_le_discrepancyNorm A k) ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [partialIsometryDiscrepancyNorm_def]
  have hn : 2 ≤ n := by omega
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkn : k ≤ n := by omega
  rw [partialIsometryDiscrepancyNorm_eq_sSup_norm_sum_inner A hn hk1 hkn]
  let p := hermitianDiscrepancyFrame hA k hk
  have hp_mem : p ∈ variationalDiscrepancyFrameSet n k :=
    (pairedEigenvectorFrame_mem_variationalDiscrepancyFrameSet hk
      (orthonormal_hermitianDiscrepancyEigenbasis hA)).1
  obtain ⟨hp_terms, hp_sum⟩ := pairedEigenvectorFrame_sum_norm_inner_eq hA hk
    (orthonormal_hermitianDiscrepancyEigenbasis hA)
    (toEuclideanLin_hermitianDiscrepancyEigenbasis hA)
  have hnorm_sum_eq :
      ‖∑ j : Fin k, inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j)‖ = discrepancyNorm A k := by
    let r : Fin k → ℝ := fun j ↦
      (hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ -
        hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩) / 2
    have hr_nn (j : Fin k) : 0 ≤ r j := by
      have hge :
          hA.eigenvalues₀ ⟨n - 1 - (j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ ≤
            hA.eigenvalues₀ ⟨(j : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ :=
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      dsimp only [r]; linarith
    have hsum_real :
        ∑ j : Fin k, inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j) =
          ((∑ j : Fin k, r j : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hp_terms j
    have hr_eq : ∑ j : Fin k, r j = discrepancyNorm A k := by
      rw [← hp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hp_terms j, Complex.norm_real, Real.norm_of_nonneg (hr_nn j)]
    rw [hsum_real, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ hr_nn j), hr_eq]
  have hbdd : BddAbove ((fun q ↦ ‖∑ i : Fin k, inner ℂ (toEuclideanLin A (q.1 i)) (q.2 i)‖) ''
      variationalDiscrepancyFrameSet n k) := by
    refine ⟨kyFanNorm A k, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2, _⟩ := (mem_variationalDiscrepancyFrameSet_iff).mp hq
    exact (norm_sum_le _ _).trans
      ((isGreatest_sum_norm_inner_orthonormal A (by simp [hkn])).2 ⟨q, ⟨hq1, hq2⟩, rfl⟩)
  exact hnorm_sum_eq ▸ le_csSup hbdd ⟨p, hp_mem, rfl⟩

/-- **Section 4.2 discrepancy-frame maximizer (general $k \le 2\lfloor n / 2 \rfloor$)**
(`properties.tex`, lines 150--151): for any Hermitian matrix $A \in M_n(\mathbb{C})$ and every
$k \le 2\lfloor n / 2 \rfloor$ (both even and odd $k$, including $k = 1$ when $n \ge 2$),
`hermitianDiscrepancyFrame hA k hk` belongs to `variationalDiscrepancyFrameSet n k` with
$\langle x_j, y_j \rangle = 0$ termwise and attains `discrepancyNorm A k` and
`partialIsometryDiscrepancyNorm A k` (as well as `variationalDiscrepancyNorm A 1` at $k = 1$). -/
theorem exists_hermitian_discrepancy_frame_maximizer_of_le {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ 2 * (n / 2)) :
    let p := hermitianDiscrepancyFrame hA k hk
    p ∈ variationalDiscrepancyFrameSet n k ∧
      (∀ j : Fin k, inner ℂ (p.1 j) (p.2 j) = 0) ∧
      ∑ j : Fin k, ‖inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j)‖ = discrepancyNorm A k ∧
      partialIsometryDiscrepancyNorm A k = discrepancyNorm A k ∧
      (k = 1 → variationalDiscrepancyNorm A 1 = discrepancyNorm A 1) := by
  intro p
  obtain ⟨hp_mem, hp_zero⟩ := pairedEigenvectorFrame_mem_variationalDiscrepancyFrameSet hk
    (orthonormal_hermitianDiscrepancyEigenbasis hA)
  obtain ⟨_, hp_sum⟩ := pairedEigenvectorFrame_sum_norm_inner_eq hA hk
    (orthonormal_hermitianDiscrepancyEigenbasis hA)
    (toEuclideanLin_hermitianDiscrepancyEigenbasis hA)
  refine ⟨hp_mem, hp_zero, hp_sum, partialIsometryDiscrepancyNorm_of_isHermitian hA hk, ?_⟩
  rintro rfl
  exact (discrepancyNorm_one_eq_variationalDiscrepancyNorm_one A (by omega)).symm

/-- **Section 4.2 discrepancy-frame maximizer (even $k = 2q$ specialization)**
(`properties.tex`, lines 150--151): for a Hermitian matrix $A \in M_n(\mathbb{C})$, the paired
eigenvector frame attains $\|A\|_{(2q)}^\delta$ in `variationalDiscrepancyFrameSet n (2 * q)` for
every $q \le \lfloor n / 2 \rfloor$. -/
theorem exists_hermitian_discrepancy_frame_maximizer {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (q : ℕ) (hq : q ≤ n / 2) :
    ∃ p ∈ variationalDiscrepancyFrameSet n (2 * q),
      ∑ j : Fin (2 * q), ‖inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j)‖ =
        discrepancyNorm A (2 * q) := by
  have h := exists_hermitian_discrepancy_frame_maximizer_of_le hA (k := 2 * q) (by omega)
  exact ⟨hermitianDiscrepancyFrame hA (2 * q) (by omega), h.1, h.2.2.1⟩

/-- **Source note (Hermitian case of eq. (3.1) at $k = 2$)**: on the positive-definite Hermitian
matrix $A = \mathrm{diag}(3, 1) \in M_2(\mathbb{C})$, the variational frame objective in
`variationalDiscrepancyFrameSet 2 2` reaches $4$, so `variationalDiscrepancyNorm A 2 = 4 > 2 =
discrepancyNorm A 2 = partialIsometryDiscrepancyNorm A 2`. Thus Def.~\ref{Def:radii} (eq. (3.1))
does not equal `discrepancyNorm A k` for Hermitian matrices when $k \ge 2$ unless replaced by
`discrepancyNorm` or `partialIsometryDiscrepancyNorm`. -/
theorem not_variationalDiscrepancyNorm_eq_discrepancyNorm_hermitian_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(3 : ℂ), 1]
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let p : (Fin 2 → EuclideanSpace ℂ (Fin 2)) × (Fin 2 → EuclideanSpace ℂ (Fin 2)) :=
      (b, fun j : Fin 2 ↦ if j = 0 then b 0 else -b 1)
    A.IsHermitian ∧
      p ∈ variationalDiscrepancyFrameSet 2 2 ∧
      ∑ j : Fin 2, ‖inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j)‖ = 4 ∧
      discrepancyNorm A 2 = 2 ∧
      partialIsometryDiscrepancyNorm A 2 = 2 ∧
      variationalDiscrepancyNorm A 2 = 4 ∧
      discrepancyNorm A 2 < variationalDiscrepancyNorm A 2 := by
  intro A b p
  have hAh : A.IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hb := orthonormal_iff_ite.mp b.orthonormal
  have hy_on : Orthonormal ℂ p.2 := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [p, inner_neg_left, inner_neg_right, hb]
  have hp_sum : ∑ j : Fin 2, inner ℂ (p.1 j) (p.2 j) = 0 := by
    rw [Fin.sum_univ_two]
    simp [p, inner_neg_right]
  have hp_mem : p ∈ variationalDiscrepancyFrameSet 2 2 :=
    (mem_variationalDiscrepancyFrameSet_iff).mpr ⟨b.orthonormal, hy_on, hp_sum⟩
  have hp_obj : ∑ j : Fin 2, ‖inner ℂ (toEuclideanLin A (p.1 j)) (p.2 j)‖ = 4 := by
    rw [Fin.sum_univ_two]
    simp [A, p, b, EuclideanSpace.basisFun_apply, toLpLin_apply, PiLp.inner_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single]
    norm_num
  have hkfA : kyFanNorm A 2 = 4 := by
    obtain ⟨s, hscard, hsval⟩ := (isGreatest_kyFanNorm_diagonal le_rfl (d := ![(3 : ℂ), 1])).1
    rw [← hsval]; dsimp only
    rw [Finset.eq_univ_of_card s (by simpa using hscard), Fin.sum_univ_two]
    norm_num
  have hvar : variationalDiscrepancyNorm A 2 = 4 := by
    rw [variationalDiscrepancyNorm_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have hbdd : BddAbove ((fun q ↦ ∑ i : Fin 2, ‖inner ℂ (toEuclideanLin A (q.1 i)) (q.2 i)‖) ''
        variationalDiscrepancyFrameSet 2 2) := by
      refine ⟨kyFanNorm A 2, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hq1, hq2, _⟩ := (mem_variationalDiscrepancyFrameSet_iff).mp hq
      exact (isGreatest_sum_norm_inner_orthonormal A le_rfl).2 ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨p, hp_mem⟩) ?_) ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨hq1, hq2, _⟩ := (mem_variationalDiscrepancyFrameSet_iff).mp hq
      exact ((isGreatest_sum_norm_inner_orthonormal A le_rfl).2 ⟨q, ⟨hq1, hq2⟩, rfl⟩).trans_eq
        hkfA
    · exact hp_obj ▸ le_csSup hbdd ⟨p, hp_mem, rfl⟩
  have hdn : discrepancyNorm A 2 = 2 := by
    refine le_antisymm ?_ ?_
    · have hsub : A - (2 : ℂ) • 1 = diagonal ![(1 : ℂ), -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
      have hle := discrepancyNorm_le_kyFanNorm_sub_smul A (2 : ℂ) 2
      rw [hsub] at hle
      obtain ⟨s, hscard, hsval⟩ :=
        (isGreatest_kyFanNorm_diagonal le_rfl (d := ![(1 : ℂ), -1])).1
      rw [← hsval] at hle; dsimp only at hle
      rw [Finset.eq_univ_of_card s (by simpa using hscard), Fin.sum_univ_two] at hle
      norm_num at hle; exact hle
    · let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), -1]
      have hM_kf1 : kyFanNorm M 1 = 1 := by
        obtain ⟨s, hscard, hsval⟩ :=
          (isGreatest_kyFanNorm_diagonal (by omega : 1 ≤ 2) (d := ![(1 : ℂ), -1])).1
        rw [← hsval]; dsimp only
        obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hscard
        fin_cases i₀ <;> norm_num
      have hM_kf2 : kyFanNorm M 2 = 2 := by
        obtain ⟨s, hscard, hsval⟩ :=
          (isGreatest_kyFanNorm_diagonal le_rfl (d := ![(1 : ℂ), -1])).1
        rw [← hsval]; dsimp only
        rw [Finset.eq_univ_of_card s (by simpa using hscard), Fin.sum_univ_two]
        norm_num
      have hM_mem : M ∈ tracelessKyFanDualBall 2 2 :=
        (mem_tracelessKyFanDualBall_iff).mpr
          ⟨(mem_kyFanDualBall_iff).mpr ⟨hM_kf1.le, hM_kf2.le⟩, by
            simp [M, Matrix.trace, Fin.sum_univ_two]⟩
      have htr : (A * M).trace.re = 2 := by
        simp [A, M, Matrix.trace, Fin.sum_univ_two]; norm_num
      exact htr ▸ (isGreatest_re_trace_tracelessKyFanDualBall A 2).2 ⟨M, hM_mem, rfl⟩
  have hpi : partialIsometryDiscrepancyNorm A 2 = 2 := by
    rw [partialIsometryDiscrepancyNorm_of_isHermitian hAh (by omega), hdn]
  exact ⟨hAh, hp_mem, hp_obj, hdn, hpi, hvar, by linarith⟩

end HermitianDiscrepancy

end Papers.arxiv_2111_11855
