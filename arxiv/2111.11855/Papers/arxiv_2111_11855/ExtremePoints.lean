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

public import Papers.arxiv_2111_11855.HermitianInterlacing

/-!
# Extreme Points of the Ky Fan Dual Ball

Completes the characterization in Lemma 4.2 (Part 1, `properties.tex:78-80`) showing that for
every $k \le n$, the set of extreme points of `kyFanDualBall n k` equals
`partialIsometryOrderSet n k` (`extremePoints_kyFanDualBall_eq`).
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

section ExtremePoints

private lemma unitary_mul_diagonal_mul_unitary_mem_kyFanDualBall {n k : ℕ}
    (P Q : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ)
    (hd1 : ∀ i : Fin n, |d i| ≤ 1) (hdn : ∑ i : Fin n, |d i| ≤ (k : ℝ)) :
    P.1 * diagonal (fun i : Fin n ↦ (d i : ℂ)) * Q.1 ∈ kyFanDualBall n k := by
  have hnorm_eq (m : ℕ) :
      kyFanNorm (P.1 * diagonal (fun i : Fin n ↦ (d i : ℂ)) * Q.1) m =
        kyFanNorm (diagonal fun i : Fin n ↦ (d i : ℂ)) m := by
    rw [kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]
  rw [mem_kyFanDualBall_iff, hnorm_eq 1, hnorm_eq n]
  refine ⟨?_, ?_⟩
  · by_cases hn : n = 0
    · subst hn; rw [kyFanNorm_of_le _ (by omega), kyFanNorm_zero_right]; norm_num
    · have h1n : 1 ≤ n := Nat.pos_of_ne_zero hn
      obtain ⟨s, hscard, hsval⟩ :=
        (isGreatest_kyFanNorm_diagonal (d := fun i : Fin n ↦ (d i : ℂ)) h1n).1
      rw [← hsval]
      rcases Finset.card_eq_one.mp hscard with ⟨i₀, rfl⟩
      simpa using hd1 i₀
  · obtain ⟨s, hscard, hsval⟩ :=
      (isGreatest_kyFanNorm_diagonal (d := fun i : Fin n ↦ (d i : ℂ)) le_rfl).1
    have hsuniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hscard)
    rw [← hsval, hsuniv]
    simpa using hdn

private lemma not_mem_extremePoints_of_perturb {n k : ℕ}
    (P Q : unitaryGroup (Fin n) ℂ) {s d₁ d₂ : Fin n → ℝ}
    (hX : P.1 * diagonal (fun i : Fin n ↦ (s i : ℂ)) * Q.1 ∈
      Set.extremePoints ℝ (kyFanDualBall n k))
    (hne : d₁ ≠ d₂) (havg : ∀ i : Fin n, d₁ i + d₂ i = 2 * s i)
    (h1_1 : ∀ i : Fin n, |d₁ i| ≤ 1) (h1_n : ∑ i : Fin n, |d₁ i| ≤ (k : ℝ))
    (h2_1 : ∀ i : Fin n, |d₂ i| ≤ 1) (h2_n : ∑ i : Fin n, |d₂ i| ≤ (k : ℝ)) :
    False := by
  let Y : Matrix (Fin n) (Fin n) ℂ := P.1 * diagonal (fun i : Fin n ↦ (d₁ i : ℂ)) * Q.1
  let Z : Matrix (Fin n) (Fin n) ℂ := P.1 * diagonal (fun i : Fin n ↦ (d₂ i : ℂ)) * Q.1
  have hY : Y ∈ kyFanDualBall n k :=
    unitary_mul_diagonal_mul_unitary_mem_kyFanDualBall P Q d₁ h1_1 h1_n
  have hZ : Z ∈ kyFanDualBall n k :=
    unitary_mul_diagonal_mul_unitary_mem_kyFanDualBall P Q d₂ h2_1 h2_n
  have hcomb : (1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Z =
      P.1 * diagonal (fun i : Fin n ↦ (s i : ℂ)) * Q.1 := by
    have hdiag : (1 / 2 : ℝ) • diagonal (fun i : Fin n ↦ (d₁ i : ℂ)) +
        (1 / 2 : ℝ) • diagonal (fun i : Fin n ↦ (d₂ i : ℂ)) =
        diagonal (fun i : Fin n ↦ (s i : ℂ)) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, Complex.real_smul]
      split_ifs with hij
      · have havgR : (1 / 2 : ℝ) * d₁ i + (1 / 2 : ℝ) * d₂ i = s i := by linarith [havg i]
        exact_mod_cast havgR
      · simp
    calc (1 / 2 : ℝ) • Y + (1 / 2 : ℝ) • Z
        = P.1 * ((1 / 2 : ℝ) • diagonal (fun i : Fin n ↦ (d₁ i : ℂ)) +
            (1 / 2 : ℝ) • diagonal (fun i : Fin n ↦ (d₂ i : ℂ))) * Q.1 := by
          simp only [Y, Z, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = P.1 * diagonal (fun i : Fin n ↦ (s i : ℂ)) * Q.1 := by rw [hdiag]
  have hYX : Y = P.1 * diagonal (fun i : Fin n ↦ (s i : ℂ)) * Q.1 :=
    hX.2 hY hZ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcomb⟩
  have hP : P.1ᴴ * P.1 = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self P
  have hQ : Q.1 * Q.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
  have hdiag_eq : diagonal (fun i : Fin n ↦ (d₁ i : ℂ)) =
      diagonal (fun i : Fin n ↦ (s i : ℂ)) := by
    have := congrArg (fun M ↦ P.1ᴴ * M * Q.1ᴴ) hYX
    simpa only [Y, Matrix.mul_assoc, hQ, Matrix.mul_one, ← Matrix.mul_assoc P.1ᴴ P.1, hP,
      Matrix.one_mul] using this
  have hd1_eq : d₁ = s := by
    ext i
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i i).re) hdiag_eq
    simpa using hi
  apply hne; ext i
  have h2 := havg i
  have h1 := congrFun hd1_eq i
  linarith

private lemma two_mul_norm_sq_or_abs {x : ℝ} (hx : 0 ≤ x) : |x| = x := abs_of_nonneg hx

/-- **Lemma 4.2 (Part 1, reverse inclusion, `properties.tex:78-80`)**: when $k \le n$, every
extreme point of `kyFanDualBall n k` belongs to `partialIsometryOrderSet n k`. -/
theorem extremePoints_kyFanDualBall_subset {n k : ℕ} (hk : k ≤ n) :
    Set.extremePoints ℝ (kyFanDualBall n k) ⊆ partialIsometryOrderSet n k := by
  intro X hX
  have hX_mem : X ∈ kyFanDualBall n k := extremePoints_subset hX
  obtain ⟨P, Q, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary X
  let s : Fin n → ℝ := singularValuesVec X
  have hX_eq : X = P.1 * diagonal (fun i : Fin n ↦ (s i : ℂ)) * Q.1 := by
    simpa [s, singularValuesVec_apply] using hSVD
  have hX'_ext : P.1 * diagonal (fun i : Fin n ↦ (s i : ℂ)) * Q.1 ∈
      Set.extremePoints ℝ (kyFanDualBall n k) := hX_eq ▸ hX
  have hs_nn : ∀ i : Fin n, 0 ≤ s i := singularValuesVec_nonneg X
  have hs_anti : Antitone s := antitone_singularValuesVec X
  have hMb := (mem_kyFanDualBall_iff).mp hX_mem
  have hs_le1 : ∀ i : Fin n, s i ≤ 1 := fun i ↦ by
    have h0 := hs_anti (show (⟨0, i.pos⟩ : Fin n) ≤ i from Nat.zero_le _)
    have hs0 : s ⟨0, i.pos⟩ = kyFanNorm X 1 := by
      rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_succ i.pos,
        TauCeti.prefixSum_zero, zero_add]
    exact h0.trans (hs0 ▸ hMb.1)
  have hsum_le : ∑ i : Fin n, s i ≤ (k : ℝ) := by
    have hkf : kyFanNorm X n = ∑ i : Fin n, s i := by
      rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl]
    exact hkf ▸ hMb.2
  by_cases hfrac : ∃ j : Fin n, 0 < s j ∧ s j < 1
  · exfalso
    obtain ⟨j, hj0, hj1⟩ := hfrac
    by_cases hlt : ∑ i : Fin n, s i < (k : ℝ)
    · let ε : ℝ := min (min (s j) (1 - s j)) ((k : ℝ) - ∑ i : Fin n, s i)
      have hε_pos : 0 < ε := lt_min (lt_min hj0 (sub_pos.mpr hj1)) (sub_pos.mpr hlt)
      let d₁ : Fin n → ℝ := Function.update s j (s j + ε)
      let d₂ : Fin n → ℝ := Function.update s j (s j - ε)
      have hd₁_nn (i : Fin n) : 0 ≤ d₁ i := by
        by_cases hi : i = j
        · subst i; simp [d₁]; linarith
        · simp [d₁, hi, hs_nn i]
      have hd₂_nn (i : Fin n) : 0 ≤ d₂ i := by
        by_cases hi : i = j
        · subst i; simp [d₂]; linarith [min_le_left (s j) (1 - s j), min_le_left (min (s j) (1 -
          s j)) ((k : ℝ) - ∑ r : Fin n, s r)]
        · simp [d₂, hi, hs_nn i]
      have hd₁_le1 (i : Fin n) : |d₁ i| ≤ 1 := by
        rw [abs_of_nonneg (hd₁_nn i)]
        by_cases hi : i = j
        · subst i; simp [d₁]; linarith [min_le_right (s j) (1 - s j), min_le_left (min (s j) (1 -
          s j)) ((k : ℝ) - ∑ r : Fin n, s r)]
        · simp [d₁, hi, hs_le1 i]
      have hd₂_le1 (i : Fin n) : |d₂ i| ≤ 1 := by
        rw [abs_of_nonneg (hd₂_nn i)]
        by_cases hi : i = j
        · subst i; simp [d₂]; linarith
        · simp [d₂, hi, hs_le1 i]
      have hd₁_sum : ∑ i : Fin n, |d₁ i| ≤ (k : ℝ) := by
        have h1 : ∑ i : Fin n, |d₁ i| = ∑ i : Fin n, d₁ i :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hd₁_nn i)
        have h2 : ∑ i : Fin n, d₁ i = (∑ i : Fin n, s i) + ε := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ s (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, d₁ i = ∑ i ∈ Finset.univ.erase j, s i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [d₁, (Finset.mem_erase.mp hi).1]
          simp [d₁, hrest]; ring
        rw [h1, h2]
        linarith [min_le_right (min (s j) (1 - s j)) ((k : ℝ) - ∑ r : Fin n, s r)]
      have hd₂_sum : ∑ i : Fin n, |d₂ i| ≤ (k : ℝ) := by
        have h1 : ∑ i : Fin n, |d₂ i| = ∑ i : Fin n, d₂ i :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hd₂_nn i)
        have h2 : ∑ i : Fin n, d₂ i = (∑ i : Fin n, s i) - ε := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ s (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, d₂ i = ∑ i ∈ Finset.univ.erase j, s i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [d₂, (Finset.mem_erase.mp hi).1]
          simp [d₂, hrest]
        rw [h1, h2]; linarith
      refine not_mem_extremePoints_of_perturb P Q hX'_ext ?_ ?_ hd₁_le1 hd₁_sum hd₂_le1 hd₂_sum
      · intro h
        have hj := congrFun h j
        simp [d₁, d₂] at hj
        linarith
      · intro i; by_cases hi : i = j
        · subst hi; simp [d₁, d₂]; ring
        · simp [d₁, d₂, hi]; ring
    · have hsum_eq : ∑ i : Fin n, s i = (k : ℝ) := le_antisymm hsum_le (not_lt.mp hlt)
      have hex_l : ∃ l : Fin n, l ≠ j ∧ 0 < s l ∧ s l < 1 := by
        by_contra hno
        push Not at hno
        have hint : ∀ i ∈ Finset.univ.erase j, s i = 0 ∨ s i = 1 := fun i hi ↦ by
          have hne := (Finset.mem_erase.mp hi).1
          rcases le_or_gt (s i) 0 with h0 | h0
          · exact Or.inl (le_antisymm h0 (hs_nn i))
          · exact Or.inr (le_antisymm (hs_le1 i) (hno i hne h0))
        let T := (Finset.univ.erase j).filter (fun i ↦ s i = 1)
        have hsum_rest : ∑ i ∈ Finset.univ.erase j, s i = (T.card : ℝ) := by
          have h1 : ∀ i ∈ Finset.univ.erase j, s i = if s i = 1 then 1 else 0 := fun i hi ↦ by
            rcases hint i hi with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [Finset.sum_congr rfl h1, Finset.sum_boole]
        rw [← Finset.add_sum_erase _ s (Finset.mem_univ j), hsum_rest] at hsum_eq
        have hsj_eq : s j = ((k : ℤ) - (T.card : ℤ) : ℝ) := by push_cast; linarith
        have hsj_lt1 : (0 : ℤ) < (k : ℤ) - (T.card : ℤ) := by exact_mod_cast (hsj_eq ▸ hj0)
        have hsj_gt1 : (k : ℤ) - (T.card : ℤ) < 1 := by exact_mod_cast (hsj_eq ▸ hj1)
        omega
      obtain ⟨l, hlj, hl0, hl1⟩ := hex_l
      let ε : ℝ := min (min (s j) (1 - s j)) (min (s l) (1 - s l))
      have hε_pos : 0 < ε :=
        lt_min (lt_min hj0 (sub_pos.mpr hj1)) (lt_min hl0 (sub_pos.mpr hl1))
      let d₁ : Fin n → ℝ := fun i ↦ if i = j then s j + ε else if i = l then s l - ε else s i
      let d₂ : Fin n → ℝ := fun i ↦ if i = j then s j - ε else if i = l then s l + ε else s i
      have hd₁_nn (i : Fin n) : 0 ≤ d₁ i := by
        dsimp [d₁]; split_ifs with h1 h2
        · linarith
        · linarith [min_le_left (s l) (1 - s l), min_le_right (min (s j) (1 - s j)) (min (s l) (1 -
          s l))]
        · exact hs_nn i
      have hd₂_nn (i : Fin n) : 0 ≤ d₂ i := by
        dsimp [d₂]; split_ifs with h1 h2
        · linarith [min_le_left (s j) (1 - s j), min_le_left (min (s j) (1 - s j)) (min (s l) (1 -
          s l))]
        · linarith
        · exact hs_nn i
      have hd₁_le1 (i : Fin n) : |d₁ i| ≤ 1 := by
        rw [abs_of_nonneg (hd₁_nn i)]
        dsimp [d₁]; split_ifs with h1 h2
        · linarith [min_le_right (s j) (1 - s j), min_le_left (min (s j) (1 - s j)) (min (s l) (1 -
          s l))]
        · linarith
        · exact hs_le1 i
      have hd₂_le1 (i : Fin n) : |d₂ i| ≤ 1 := by
        rw [abs_of_nonneg (hd₂_nn i)]
        dsimp [d₂]; split_ifs with h1 h2
        · linarith
        · linarith [min_le_right (s l) (1 - s l), min_le_right (min (s j) (1 - s j)) (min (s l) (1 -
          s l))]
        · exact hs_le1 i
      have hsum_d₁ : ∑ i : Fin n, |d₁ i| ≤ (k : ℝ) := by
        rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hd₁_nn i)]
        have hdiff : ∑ i : Fin n, (d₁ i - s i) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hmeml : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
          rw [← Finset.add_sum_erase _ _ hmeml]
          have hrest : ∑ i ∈ (Finset.univ.erase j).erase l, (d₁ i - s i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              have hne2 := (Finset.mem_erase.mp hi).1
              simp [d₁, hne1, hne2]
          simp [d₁, hlj, hrest]
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hsum_d₂ : ∑ i : Fin n, |d₂ i| ≤ (k : ℝ) := by
        rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hd₂_nn i)]
        have hdiff : ∑ i : Fin n, (d₂ i - s i) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hmeml : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
          rw [← Finset.add_sum_erase _ _ hmeml]
          have hrest : ∑ i ∈ (Finset.univ.erase j).erase l, (d₂ i - s i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              have hne2 := (Finset.mem_erase.mp hi).1
              simp [d₂, hne1, hne2]
          simp [d₂, hlj, hrest]
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      refine not_mem_extremePoints_of_perturb P Q hX'_ext ?_ ?_ hd₁_le1 hsum_d₁ hd₂_le1 hsum_d₂
      · intro h; have hj := congrFun h j; simp [d₁, d₂] at hj; linarith
      · intro i; dsimp [d₁, d₂]; split_ifs with h1 h2
        · subst h1; ring
        · subst h2; ring
        · ring
  · push Not at hfrac
    have hs_bin (i : Fin n) : s i = 0 ∨ s i = 1 := by
      rcases eq_or_lt_of_le (hs_nn i) with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (le_antisymm (hs_le1 i) (hfrac i h0))
    let S1 : Finset (Fin n) := Finset.univ.filter (fun i ↦ s i = 1)
    let r : ℕ := S1.card
    have hsum_r : ∑ i : Fin n, s i = (r : ℝ) := by
      have h1 : ∀ i : Fin n, s i = if s i = 1 then 1 else 0 := fun i ↦ by
        rcases hs_bin i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_boole]
    have hr_le : r ≤ k := by exact_mod_cast (hsum_r ▸ hsum_le)
    by_cases hrk : r < k
    · exfalso
      have hrn : r < n := lt_of_lt_of_le hrk hk
      have hex0 : ∃ j : Fin n, s j = 0 := by
        by_contra hno
        push Not at hno
        have hS1 : S1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hs_bin i).resolve_left (hno i)⟩
        have hcard : r = n := by dsimp [r]; rw [hS1, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, hj0⟩ := hex0
      let d₁ : Fin n → ℝ := Function.update s j 1
      let d₂ : Fin n → ℝ := Function.update s j (-1)
      have hd₁_le1 (i : Fin n) : |d₁ i| ≤ 1 := by
        by_cases hi : i = j
        · subst hi; simp [d₁]
        · simp [d₁, hi, abs_of_nonneg (hs_nn i), hs_le1 i]
      have hd₂_le1 (i : Fin n) : |d₂ i| ≤ 1 := by
        by_cases hi : i = j
        · subst hi; simp [d₂]
        · simp [d₂, hi, abs_of_nonneg (hs_nn i), hs_le1 i]
      have hd₁_sum : ∑ i : Fin n, |d₁ i| ≤ (k : ℝ) := by
        have h1 : ∑ i : Fin n, |d₁ i| = (∑ i : Fin n, s i) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ s (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, |d₁ i| = ∑ i ∈ Finset.univ.erase j, s i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [d₁, (Finset.mem_erase.mp hi).1, abs_of_nonneg (hs_nn i)]
          simp [d₁, hrest, hj0]; ring
        rw [h1, hsum_r]
        exact_mod_cast Nat.succ_le_of_lt hrk
      have hd₂_sum : ∑ i : Fin n, |d₂ i| ≤ (k : ℝ) := by
        have h1 : ∑ i : Fin n, |d₂ i| = (∑ i : Fin n, s i) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ s (Finset.mem_univ j)]
          have hrest : ∑ i ∈ Finset.univ.erase j, |d₂ i| = ∑ i ∈ Finset.univ.erase j, s i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [d₂, (Finset.mem_erase.mp hi).1, abs_of_nonneg (hs_nn i)]
          simp [d₂, hrest, hj0]; ring
        rw [h1, hsum_r]
        exact_mod_cast Nat.succ_le_of_lt hrk
      refine not_mem_extremePoints_of_perturb P Q hX'_ext ?_ ?_ hd₁_le1 hd₁_sum hd₂_le1 hd₂_sum
      · intro h; have hj := congrFun h j; simp [d₁, d₂] at hj; norm_num at hj
      · intro i; by_cases hi : i = j
        · subst hi; simp [d₁, d₂, hj0]
        · simp [d₁, d₂, hi]; ring
    · have hr_eq : r = k := le_antisymm hr_le (not_lt.mp hrk)
      have hS1_eq : S1 = Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
        rw [← hr_eq]
        exact filter_eq_lt_card_of_downward (P := fun i : Fin n ↦ s i = 1) fun i j hij hj1 ↦
          le_antisymm (hs_le1 i) (hj1 ▸ hs_anti hij)
      have hs_ind (i : Fin n) : s i = indicatorVec n k i := by
        by_cases hik : (i : ℕ) < k
        · have him : i ∈ S1 := hS1_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩
          simp [indicatorVec_apply, hik, (Finset.mem_filter.mp him).2]
        · have him : i ∉ S1 := fun h ↦ by
            rw [hS1_eq] at h
            exact hik (Finset.mem_filter.mp h).2
          have hs0 : s i = 0 := (hs_bin i).resolve_right fun h1 ↦
            him (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          simp [indicatorVec_apply, hik, hs0]
      let U : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i j ↦ Q.1ᴴ i (Fin.castLE hk j)
      let V : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i j ↦ P.1 i (Fin.castLE hk j)
      have hU : IsMatrixIsometry U := by
        rw [isMatrixIsometry_iff]
        ext a b
        have hQQ : Q.1 * Q.1ᴴ = 1 := by
          simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
        have hab := congrFun (congrFun hQQ (Fin.castLE hk a)) (Fin.castLE hk b)
        simpa [U, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using hab
      have hV : IsMatrixIsometry V := by
        rw [isMatrixIsometry_iff]
        ext a b
        have hPP : P.1ᴴ * P.1 = 1 := by
          simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self P
        have hab := congrFun (congrFun hPP (Fin.castLE hk a)) (Fin.castLE hk b)
        simpa [V, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using hab
      have hX_VU : X = V * Uᴴ := by
        rw [hX_eq]
        ext i j
        have hdiag_lhs : (P.1 * diagonal (fun r : Fin n ↦ (s r : ℂ)) * Q.1) i j =
            ∑ r : Fin n, P.1 i r * ((s r : ℂ) * Q.1 r j) := by
          rw [Matrix.mul_assoc]
          simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        have hsum_ind : ∑ r : Fin n, P.1 i r * ((s r : ℂ) * Q.1 r j) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < k), P.1 i r * Q.1 r j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ (r : ℕ) < k)]
          have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < k),
              P.1 i r * ((s r : ℂ) * Q.1 r j) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < k), P.1 i r * Q.1 r j :=
            Finset.sum_congr rfl fun r hr ↦ by
              have hlt := (Finset.mem_filter.mp hr).2
              simp [hs_ind r, indicatorVec_apply, hlt]
          have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ (r : ℕ) < k),
              P.1 i r * ((s r : ℂ) * Q.1 r j) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              have hnlt := (Finset.mem_filter.mp hr).2
              simp [hs_ind r, indicatorVec_apply, hnlt]
          rw [h1, h2, add_zero]
        have hrhs : (V * Uᴴ) i j =
          ∑ c : Fin k, P.1 i (Fin.castLE hk c) * Q.1 (Fin.castLE hk c) j := by
          simp [V, U, Matrix.mul_apply, conjTranspose_apply]
        rw [hdiag_lhs, hsum_ind, hrhs]
        symm
        refine Finset.sum_bij (fun (c : Fin k) _ ↦ Fin.castLE hk c) ?_ ?_ ?_ ?_
        · intro c _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩
        · intro c₁ _ c₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro r hr
          have hrk' := (Finset.mem_filter.mp hr).2
          exact ⟨⟨r, hrk'⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro c _
          rfl
      exact (mem_partialIsometryOrderSet_iff).mpr ⟨U, V, hU, hV, hX_VU⟩

/-- **Lemma 4.2 (Part 1, `properties.tex:78-80`)**: for every $k \le n$, the set of extreme
points of `kyFanDualBall n k` equals `partialIsometryOrderSet n k`. -/
theorem extremePoints_kyFanDualBall_eq {n k : ℕ} (hk : k ≤ n) :
    Set.extremePoints ℝ (kyFanDualBall n k) = partialIsometryOrderSet n k :=
  Set.Subset.antisymm (extremePoints_kyFanDualBall_subset hk)
    (partialIsometryOrderSet_subset_extremePoints_kyFanDualBall hk)

end ExtremePoints

end Papers.arxiv_2111_11855
