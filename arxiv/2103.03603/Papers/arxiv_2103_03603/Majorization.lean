module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, R. B. Bapat, Shivani Goel,
   "Generalized Euclidean distance matrices", arXiv:2103.03603,
   https://arxiv.org/abs/2103.03603. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_03603.Spectrum

/-!
# Generalized Euclidean Distance Matrices: Majorization and Spectral-Radius Bounds

This module formalizes Section 2.6 (Majorization and spectral-radius bounds) of R. Balaji,
R. B. Bapat, and Shivani Goel, *Generalized Euclidean distance matrices* (`arXiv:2103.03603v2`),
under standard Lean axioms.

## Main declarations

* `IsGEDM.diag_majorizedBy_sortedEigenvalues`: Theorem 2.20, showing `D.diag ≺ λ(D)`.
* `IsGEDM.sortedEigenvalues_majorizedBy_symmPart`: Theorem 2.21, showing
  `λ(D) ≺ λ((D + Dᵀ) / 2)`.
* `IsGEDM.perronRoot_le_perronRoot_symmPart`, `IsGEDM.spectralRadius_le_spectralRadius_symmPart`:
  Corollary 2.22 (`ρ(D) ≤ ρ((D + Dᵀ) / 2)`).

## Source correspondence

* Section 2.6 (Theorems 2.20 and 2.21, Corollary 2.22):
  `IsGEDM.diag_majorizedBy_sortedEigenvalues`, `IsGEDM.sortedEigenvalues_majorizedBy_symmPart`,
  `IsGEDM.perronRoot_le_perronRoot_symmPart`, `IsGEDM.spectralRadius_le_spectralRadius_symmPart`.

## Formalization notes

* In the proof of Theorem 2.21, the step `λ(Uᵀ(D + Dᵀ)U - α Q) ≺ λ(D + Dᵀ) - α λ(Q)` misapplies
  Ky Fan majorization with the wrong sign on `Q`; `IsGEDM.sortedEigenvalues_majorizedBy_symmPart`
  proves the theorem statement directly by expressing `2 F` as a convex combination of
  `Uᵀ(D + Dᵀ)U` and its conjugation by `Diag(-1, 1, …, 1)`.
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2103_03603

section Majorization

private lemma card_filter_lt {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = min k n := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb (min_le_right k n)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, lt_min hi i.isLt⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ lt_of_lt_of_le j.isLt (min_le_left k n)⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma prefixSum_incSort_le_prefixSum_self {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    TauCeti.prefixSum k (TauCeti.incSort x) ≤ TauCeti.prefixSum k x := by
  have h1 := TauCeti.prefixSum_incSort_le_sum x (Finset.univ.filter fun i : Fin n ↦ i.val < k)
  rw [card_filter_lt, TauCeti.prefixSum_min] at h1; simpa [TauCeti.prefixSum_def] using h1

private lemma prefixSum_self_le_prefixSum_decSort {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    TauCeti.prefixSum k x ≤ TauCeti.prefixSum k (TauCeti.decSort x) := by
  have h1 := TauCeti.sum_le_prefixSum_decSort x (Finset.univ.filter fun i : Fin n ↦ i.val < k)
  rw [card_filter_lt, TauCeti.prefixSum_min] at h1; simpa [TauCeti.prefixSum_def] using h1

/-- **Theorem 2.20**: for any generalized Euclidean distance matrix `D`, `D.diag` is majorized by
`sortedEigenvalues D`. -/
theorem IsGEDM.diag_majorizedBy_sortedEigenvalues {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) : TauCeti.MajorizedBy D.diag (sortedEigenvalues D) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact TauCeti.majorizedBy_def.mpr
      ⟨TauCeti.weaklySupermajorizedBy_def.mpr fun k ↦ by simp [TauCeti.prefixSum_def], by simp⟩
  · have _ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
    let F := gedmSymmModel a b L; let x : Fin n → ℝ := F.diag
    have hschur_F := schur_diag_majorizedBy_sortedEigenvalues (isSymm_gedmSymmModel a b L)
    have hsort_eq : sortedEigenvalues F = sortedEigenvalues (gedm a b L) := by
      change sortedEigenvalues (gedmSymmModel a b L) = sortedEigenvalues (gedm a b L)
      rw [← gedmSimUnits_conj_gedm ha.ne' hb.ne' hL, sortedEigenvalues_conj_units]
    rw [hsort_eq] at hschur_F
    refine TauCeti.MajorizedBy.trans ?_ hschur_F
    have hx_entry : ∀ i : Fin n, x i =
        if i.val = 0 then (a ^ 2 + b ^ 2) * L.trace
        else -(2 * a * b) * gedmLaplacianEigenvalues L i := fun i ↦ by
      simp only [x, F, Matrix.diag_apply, gedmSymmModel_apply]
      by_cases hi : i.val = 0 <;> simp [hi]
    have hx_anti : Antitone x := fun i j hij ↦ by
      rw [hx_entry i, hx_entry j]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte]
        exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos ha hb])
          (hL.gedmLaplacianEigenvalues_nonneg j)).trans (mul_nonneg (by positivity) hL.trace_nonneg)
      · exfalso; have : i.val ≤ j.val := hij; omega
      · simp only [hi, hj, ↓reduceIte]
        exact mul_le_mul_of_nonpos_left (hL.monotone_gedmLaplacianEigenvalues hij)
          (by linarith [mul_pos ha hb])
    have hx_diff : ∀ i : Fin n, x i =
        (if i.val = 0 then (a ^ 2 + b ^ 2) * L.trace else 0) -
        (2 * a * b) * gedmLaplacianEigenvalues L i := fun i ↦ by
      rw [hx_entry i]; by_cases hi : i.val = 0
      · simp [show i = 0 from Fin.ext hi, gedmLaplacianEigenvalues_zero]
      · simp [hi]
    have hsum_eq : ∑ i : Fin n, (gedm a b L).diag i = ∑ i : Fin n, x i := by
      have hx_split : ∑ i : Fin n, x i = (a ^ 2 + b ^ 2) * L.trace -
          (2 * a * b) * ∑ i : Fin n, gedmLaplacianEigenvalues L i := by
        simp_rw [hx_diff, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_eq_single (0 : Fin n)]
        · simp
        · intro i _ hi0; simp [show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ (0 : Fin n)) hmem
      rw [hx_split, hL.sum_gedmLaplacianEigenvalues, gedm_diag]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      change (a - b) ^ 2 * L.trace = (a ^ 2 + b ^ 2) * L.trace - 2 * a * b * L.trace; ring
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_eq⟩
    rw [TauCeti.decSort_eq_self_of_antitone hx_anti]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k x]
      set m := min k n; have hm_pos : 0 < m := lt_min hk hn
      have hα_le : TauCeti.prefixSum m (gedmLaplacianEigenvalues L) ≤
          TauCeti.prefixSum m (TauCeti.decSort L.diag) := by
        have hsup := TauCeti.weaklySupermajorizedBy_def.mp
          (schur_diag_majorizedBy_sortedEigenvalues hL.isSymm).weaklySupermajorizedBy m
        rw [hL.incSort_sortedEigenvalues_eq_gedmLaplacianEigenvalues] at hsup
        exact hsup.trans ((prefixSum_incSort_le_prefixSum_self m L.diag).trans
          (prefixSum_self_le_prefixSum_decSort m L.diag))
      have hdec_le_tr : TauCeti.prefixSum m (TauCeti.decSort L.diag) ≤ L.trace := by
        rw [TauCeti.prefixSum_def, show L.trace = ∑ i : Fin n, TauCeti.decSort L.diag i from
          (TauCeti.sum_decSort L.diag).symm]
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
          rw [TauCeti.decSort_eq_comp_sortDesc]; exact hL.diag_nonneg _
      have hdiag_split : TauCeti.prefixSum m (TauCeti.decSort (gedm a b L).diag) =
          (a - b) ^ 2 * TauCeti.prefixSum m (TauCeti.decSort L.diag) := by
        rw [gedm_diag]
        change TauCeti.prefixSum m (TauCeti.decSort (fun i ↦ (a - b) ^ 2 * L.diag i)) = _
        rw [TauCeti.decSort_const_mul (sq_nonneg (a - b)), TauCeti.prefixSum_def]
        simp only [← Finset.mul_sum, TauCeti.prefixSum_def]
      have hx_prefix : TauCeti.prefixSum m x = (a ^ 2 + b ^ 2) * L.trace -
          (2 * a * b) * TauCeti.prefixSum m (gedmLaplacianEigenvalues L) := by
        rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
        simp_rw [hx_diff, Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_eq_single (0 : Fin n)]
        · simp
        · intro i _ hi0; simp [show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h)]
        · intro hmem; exfalso; apply hmem; simp [hm_pos]
      rw [hdiag_split, hx_prefix]
      nlinarith [show (0 : ℝ) ≤ a ^ 2 + b ^ 2 by positivity, mul_pos ha hb]

/-- **Theorem 2.21**: for any generalized Euclidean distance matrix `D`, `sortedEigenvalues D` is
majorized by `sortedEigenvalues ((2 : ℝ)⁻¹ • (D + Dᵀ))`. -/
theorem IsGEDM.sortedEigenvalues_majorizedBy_symmPart {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) :
    TauCeti.MajorizedBy (sortedEigenvalues D) (sortedEigenvalues ((2 : ℝ)⁻¹ • (D + Dᵀ))) := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  let U := gedmOrthogonal L; let F := gedmSymmModel a b L
  let M : Matrix (Fin n) (Fin n) ℝ := Uᵀ * (gedm a b L + (gedm a b L)ᵀ) * U
  let J₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then -1 else 1
  have hJ₀_sq : J₀ * J₀ = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i.val = 0 <;> simp [J₀, hi]
    · simp [J₀, hij]
  let J₀U : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨J₀, J₀, hJ₀_sq, hJ₀_sq⟩
  have hM_symm : M.IsSymm := by
    have hs : (gedm a b L + (gedm a b L)ᵀ).IsSymm := by ext i j; simp [add_comm]
    ext i j; simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hs.eq]
  have hJMJ_symm : (J₀ * M * J₀).IsSymm := by
    ext i j; simp only [Matrix.transpose_mul, hM_symm.eq, Matrix.mul_assoc, J₀,
      Matrix.diagonal_transpose]
  have hM_entry : ∀ i j : Fin n, M i j =
      (if j.val = 0 then (a ^ 2 + b ^ 2) * gedmDiagProjVec L i else 0) +
      (if i.val = 0 then (a ^ 2 + b ^ 2) * gedmDiagProjVec L j else 0) -
      (if i = j then 4 * a * b * gedmLaplacianEigenvalues L i else 0) := fun i j ↦ by
    have hsplit : M = Uᵀ * gedm a b L * U + Uᵀ * gedm b a L * U := by
      simp only [M, gedm_transpose hL.isSymm a b, Matrix.mul_add, Matrix.add_mul]
    rw [hsplit, Matrix.add_apply, gedmOrthogonal_conj_gedm_apply hL a b i j,
      gedmOrthogonal_conj_gedm_apply hL b a i j]; split_ifs <;> ring
  let c : ℝ := 2 * a * b / (a ^ 2 + b ^ 2); let t : ℝ := (1 + c) / 2
  have hc_le : c ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (a - b)])
  have ht0 : 0 ≤ t := by
    have hc0 : 0 < c := div_pos (by positivity) (by positivity)
    dsimp [t]; linarith
  have h1t0 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hconv : (2 : ℝ) • F = t • M + (1 - t) • (J₀ * M * J₀) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i; exact i.elim0
    · have _ : NeZero n := ⟨hn.ne'⟩; ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, F, gedmSymmModel_apply]
      have hJ_mul : (J₀ * M * J₀) i j =
          (if i.val = 0 then -1 else 1) * M i j * (if j.val = 0 then -1 else 1) := by
        rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
      rw [hJ_mul, hM_entry i j]; have hne : a ^ 2 + b ^ 2 ≠ 0 := by positivity
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp only [show i = 0 from Fin.ext hi, show j = 0 from Fin.ext hj, and_self,
          ↓reduceIte, gedmDiagProjVec_apply_zero, gedmLaplacianEigenvalues_zero]
        dsimp [t, c]; field_simp; ring
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp only [hi, hj, hij, ↓reduceIte, and_false]; dsimp [t, c]; field_simp; ring
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        simp only [hi, hj, hij, ↓reduceIte, false_and]; dsimp [t, c]; field_simp; ring
      · simp only [hi, hj, ↓reduceIte, and_false]
        by_cases hij : i = j
        · simp [hij, t]; ring
        · simp [hij]
  have hky : TauCeti.MajorizedBy (sortedEigenvalues ((2 : ℝ) • F))
      (sortedEigenvalues (t • M) + sortedEigenvalues ((1 - t) • (J₀ * M * J₀))) := by
    rw [hconv]
    exact kyFan_sortedEigenvalues_add_majorizedBy (hM_symm.smul t) (hJMJ_symm.smul (1 - t))
  have hM_eq : sortedEigenvalues M = sortedEigenvalues (gedm a b L + (gedm a b L)ᵀ) := by
    have hM_conj : (gedmOrthogonalUnits L : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
        (gedm a b L + (gedm a b L)ᵀ) * gedmOrthogonalUnits L = M := by
      rw [coe_gedmOrthogonalUnits_inv, coe_gedmOrthogonalUnits]
    have hc := sortedEigenvalues_conj_units (gedm a b L + (gedm a b L)ᵀ) (gedmOrthogonalUnits L)
    rwa [hM_conj] at hc
  have hJMJ_eq : sortedEigenvalues (J₀ * M * J₀) = sortedEigenvalues M := by
    have hconj : ((J₀U : Matrix (Fin n) (Fin n) ℝ)⁻¹ * M * J₀U) = J₀ * M * J₀ := by
      rw [← Matrix.coe_units_inv]; rfl
    have hc := sortedEigenvalues_conj_units M J₀U
    rwa [hconj] at hc
  have hF_eq : sortedEigenvalues F = sortedEigenvalues (gedm a b L) := by
    change sortedEigenvalues (gedmSymmModel a b L) = sortedEigenvalues (gedm a b L)
    have hc := sortedEigenvalues_conj_units (gedm a b L) (gedmSimUnits ha.ne' hb.ne' L)
    rwa [gedmSimUnits_conj_gedm ha.ne' hb.ne' hL] at hc
  have hLHS : sortedEigenvalues ((2 : ℝ) • F) = (2 : ℝ) • sortedEigenvalues (gedm a b L) := by
    rw [sortedEigenvalues_smul_of_nonneg zero_le_two
      (IsSymm.hasRealSpectrum (isSymm_gedmSymmModel a b L)), hF_eq]
  have hRHS : sortedEigenvalues (t • M) + sortedEigenvalues ((1 - t) • (J₀ * M * J₀)) =
      sortedEigenvalues (gedm a b L + (gedm a b L)ᵀ) := by
    rw [sortedEigenvalues_smul_of_nonneg ht0 (IsSymm.hasRealSpectrum hM_symm),
      sortedEigenvalues_smul_of_nonneg h1t0 (IsSymm.hasRealSpectrum hJMJ_symm), hJMJ_eq, hM_eq]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hLHS, hRHS] at hky
  have hscaled := hky.smul (2 : ℝ)⁻¹
  have hhalf_lhs : (2 : ℝ)⁻¹ • ((2 : ℝ) • sortedEigenvalues (gedm a b L)) =
      sortedEigenvalues (gedm a b L) := by rw [smul_smul]; norm_num
  have hhalf_rhs : (2 : ℝ)⁻¹ • sortedEigenvalues (gedm a b L + (gedm a b L)ᵀ) =
      sortedEigenvalues ((2 : ℝ)⁻¹ • (gedm a b L + (gedm a b L)ᵀ)) := by
    have hs : (gedm a b L + (gedm a b L)ᵀ).IsSymm := by ext i j; simp [add_comm]
    exact (sortedEigenvalues_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (IsSymm.hasRealSpectrum hs)).symm
  rwa [hhalf_lhs, hhalf_rhs] at hscaled

/-- **Corollary 2.22 (Perron root form)**: for any generalized Euclidean distance matrix `D`,
`perronRoot D ≤ perronRoot ((2 : ℝ)⁻¹ • (D + Dᵀ))`. -/
theorem IsGEDM.perronRoot_le_perronRoot_symmPart {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) :
    Matrix.perronRoot D ≤ Matrix.perronRoot ((2 : ℝ)⁻¹ • (D + Dᵀ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (congrArg Matrix.perronRoot (Matrix.ext fun i ↦ i.elim0)).le
  · have _ : NeZero n := ⟨hn.ne'⟩
    let M : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (D + Dᵀ)
    have hM_symm : M.IsSymm := by ext i j; simp [M, add_comm]
    have hM_nn : M.IsEntrywiseNonneg :=
      (hD.isEntrywiseNonneg.add hD.transpose.isEntrywiseNonneg).smul (by norm_num)
    rw [hD.hasRealSpectrum.perronRoot_eq_sortedEigenvalues_zero hD.isEntrywiseNonneg,
      (IsSymm.hasRealSpectrum hM_symm).perronRoot_eq_sortedEigenvalues_zero hM_nn]
    have hmaj := TauCeti.weaklySubmajorizedBy_def.mp
      hD.sortedEigenvalues_majorizedBy_symmPart.weaklySubmajorizedBy 1
    rw [TauCeti.decSort_eq_self_of_antitone (sortedEigenvalues_antitone hD.hasRealSpectrum),
      TauCeti.decSort_eq_self_of_antitone
        (sortedEigenvalues_antitone (IsSymm.hasRealSpectrum hM_symm))] at hmaj
    simpa [TauCeti.prefixSum_succ hn, TauCeti.prefixSum_zero] using hmaj

/-- **Corollary 2.22 (spectral radius form)**: for any generalized Euclidean distance matrix `D`,
`spectralRadius ℂ (D.map Complex.ofReal) ≤
spectralRadius ℂ (((2 : ℝ)⁻¹ • (D + Dᵀ)).map Complex.ofReal)`. -/
theorem IsGEDM.spectralRadius_le_spectralRadius_symmPart {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) :
    spectralRadius ℂ (D.map Complex.ofReal) ≤
      spectralRadius ℂ (((2 : ℝ)⁻¹ • (D + Dᵀ)).map Complex.ofReal) := by
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot D,
    ← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot ((2 : ℝ)⁻¹ • (D + Dᵀ))]
  exact ENNReal.ofReal_le_ofReal hD.perronRoot_le_perronRoot_symmPart

end Majorization

end Papers.arxiv_2103_03603
