module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Repeated Sums and
   Binomial Coefficients", arXiv:2102.12391 (v2), https://arxiv.org/abs/2102.12391, DOI:
   https://doi.org/10.30538/psrp-odam2021.0057. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12391.BinomialSums

/-!
# Binomial Coefficients as Repeated Sums and Repeated Sequences

This module formalizes Section 3 of Roudy El Haddad, *Repeated Sums and Binomial Coefficients*
(`arXiv:2102.12391v2`), establishing the characterization of binomial coefficients as repeated
sums of ones, the binomial expansion of iterated backward differences, existence and uniqueness
of repeated sequences, explicit binomial formulas for repeated sequences and unity repeated
sequences, and closed-form repeated sums of repeated sequences under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_12391.theorem_3_1` and `theorem_3_3`: binomial coefficients expressed as
  repeated sums of ones starting at `1` and `0`.
- `Papers.arxiv_2102_12391.theorem_explicitVariation1` and `corollary_explicitVariation2`:
  binomial expansion of the `m`-th backward difference in terms of lower-order differences and
  sequence entries.
- `Papers.arxiv_2102_12391.lemma_3_1` through `lemma_3_4`: boundary vanishing and repeated
  summation identities for iterated backward differences.
- `Papers.arxiv_2102_12391.theorem_3_4`, `repeatedSeq_isRepeatedSequence`,
  `isRepeatedSequence_unique`, and `corollary_3_1`: characterization, existence, and uniqueness
  of repeated sequences via repeated sums of ones.
- `Papers.arxiv_2102_12391.theorem_3_5`, `corollary_3_2`, `theorem_3_6`, and `corollary_3_3`:
  binomial coefficient formulas for repeated sequences and their repeated sums, together with
  illustrative examples `example_3_1` through `example_3_5`.

## Source correspondence

- Section 3 (``, lines 289–729 of
  `Repeated_Sums_2.tex`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2102_12391

public section

/-- Repeated sums of ones starting at `1` and `0` evaluate to `(n + m).choose (m + 1)` and
`(n + m + 1).choose (m + 1)`. -/
theorem theorem_3_1 (m n : ℕ) (hn : 1 ≤ n) :
    (repeatedSum (fun _ ↦ (1 : ℕ)) (m + 1) 1 n = (n + m).choose (m + 1)) ∧
    (repeatedSum (fun _ ↦ (1 : ℕ)) (m + 1) 0 n = (n + m + 1).choose (m + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [corollary_2_4 m 1 n hn]
    have harg : n - 1 + m + 1 = n + m := by omega
    rw [harg]
  · rw [corollary_2_4 m 0 n (Nat.zero_le n), Nat.sub_zero]

/-- Any positive-order binomial coefficient `n.choose (k + 1)` with `k + 1 ≤ n` can be expressed
as a `(k + 1)`-fold repeated sum of ones starting at `1` or `0`. -/
theorem theorem_3_3 (k n : ℕ) (hkn : k + 1 ≤ n) :
    (n.choose (k + 1) = repeatedSum (fun _ ↦ (1 : ℕ)) (k + 1) 1 (n - (k + 1) + 1)) ∧
    (n.choose (k + 1) = repeatedSum (fun _ ↦ (1 : ℕ)) (k + 1) 0 (n - (k + 1))) := by
  refine ⟨?_, ?_⟩
  · have h := (theorem_3_1 k (n - (k + 1) + 1) (Nat.le_add_left 1 _)).1
    have harg : n - (k + 1) + 1 + k = n := by omega
    rw [harg] at h
    exact h.symm
  · have h := corollary_2_4 k 0 (n - (k + 1)) (Nat.zero_le _)
    have harg : n - (k + 1) - 0 + k + 1 = n := by omega
    rw [harg] at h
    exact h.symm

private theorem iterBackwardDiff_eq_alternating_sum {G : Type*} [AddCommGroup G]
    (x : ℤ → G) (p : ℕ) (n : ℤ) :
    iterBackwardDiff p x n =
      ∑ j ∈ Finset.Icc 0 p, ((-1 : ℤ) ^ j * (p.choose j : ℤ)) • x (n - j) := by
  induction p generalizing n with
  | zero => simp
  | succ p ih =>
    rw [iterBackwardDiff_succ, ih n, ih (n - 1), sub_eq_add_neg]
    have hIcc : Finset.Icc 0 (p + 1) = insert 0 (Finset.Icc 1 (p + 1)) := by
      ext j
      simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 (p + 1) := by simp
    have hfirst :
        ∑ j ∈ Finset.Icc 0 p, ((-1 : ℤ) ^ j * (p.choose j : ℤ)) • x (n - j) =
        x n + ∑ j ∈ Finset.Icc 1 (p + 1), ((-1 : ℤ) ^ j * (p.choose j : ℤ)) • x (n - j) := by
      have htop :
          ∑ j ∈ Finset.Icc 0 (p + 1), ((-1 : ℤ) ^ j * (p.choose j : ℤ)) • x (n - j) =
          ∑ j ∈ Finset.Icc 0 p, ((-1 : ℤ) ^ j * (p.choose j : ℤ)) • x (n - j) := by
        rw [Finset.sum_Icc_succ_top (Nat.zero_le (p + 1)),
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p)]
        simp
      rw [← htop, hIcc, Finset.sum_insert hnotmem]
      simp
    have hshift :
        Finset.Icc 1 (p + 1) = (Finset.Icc 0 p).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
      constructor
      · intro ⟨hj1, hjp⟩
        exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨i, hip, rfl⟩
        exact ⟨by omega, by omega⟩
    have hsecond :
        -(∑ j ∈ Finset.Icc 0 p, ((-1 : ℤ) ^ j * (p.choose j : ℤ)) • x (n - 1 - j)) =
        ∑ j ∈ Finset.Icc 1 (p + 1),
          ((-1 : ℤ) ^ j * (p.choose (j - 1) : ℤ)) • x (n - j) := by
      rw [hshift, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have harg : n - 1 - (j : ℤ) = n - ((j : ℤ) + 1) := by ring
      have hpow : (-1 : ℤ) ^ (j + 1) = -((-1 : ℤ) ^ j) := by
        rw [pow_succ']
        ring
      rw [harg, hpow, neg_mul, neg_smul]
    rw [hfirst, hsecond, add_assoc, ← Finset.sum_add_distrib, hIcc,
      Finset.sum_insert hnotmem]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
      Nat.cast_zero, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj_eq : j = (j - 1) + 1 := by omega
    have hsucc : (j - 1).succ = j := by omega
    have hchoose : ((p + 1).choose j : ℤ) = (p.choose j : ℤ) + (p.choose (j - 1) : ℤ) := by
      conv_lhs => rw [hj_eq, Nat.choose_succ_succ]
      rw [hsucc, Nat.cast_add, add_comm]
    rw [hchoose, mul_add, add_smul]

/-- Binomial expansion of the `m`-th backward difference in terms of `(m - p)`-th backward
differences for `p ≤ m`. -/
theorem theorem_explicitVariation1 {G : Type*} [AddCommGroup G]
    (x : ℤ → G) (m p : ℕ) (n : ℤ) (hpm : p ≤ m) :
    iterBackwardDiff m x n =
      ∑ j ∈ Finset.Icc 0 p,
        ((-1 : ℤ) ^ j * (p.choose j : ℤ)) • iterBackwardDiff (m - p) x (n - j) := by
  induction m, hpm using Nat.le_induction generalizing n with
  | base =>
    simp only [Nat.sub_self, iterBackwardDiff_zero]
    exact iterBackwardDiff_eq_alternating_sum x p n
  | succ m hpm ih =>
    rw [iterBackwardDiff_succ, ih n, ih (n - 1), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : m + 1 - p = (m - p) + 1 := by omega
    have harg : n - 1 - (j : ℤ) = n - (j : ℤ) - 1 := by ring
    rw [← smul_sub, hsub, iterBackwardDiff_succ, harg]

/-- Specializing the backward-difference expansion to `p = m` expresses `iterBackwardDiff m x n`
as an alternating binomial combination of `x (n - j)`. -/
theorem corollary_explicitVariation2 {G : Type*} [AddCommGroup G]
    (x : ℤ → G) (m : ℕ) (n : ℤ) :
    iterBackwardDiff m x n =
      ∑ j ∈ Finset.Icc 0 m, ((-1 : ℤ) ^ j * (m.choose j : ℤ)) • x (n - j) := by
  simpa using theorem_explicitVariation1 x m m n (le_refl m)

/-- If `x i = 0` for all `i ≤ 0`, then every iterated backward difference `iterBackwardDiff m x i`
vanishes for `i ≤ 0`. -/
theorem lemma_3_1 {G : Type*} [AddCommGroup G] {x : ℤ → G}
    (hx0 : ∀ i : ℤ, i ≤ 0 → x i = 0) (m : ℕ) {i : ℤ} (hi : i ≤ 0) :
    iterBackwardDiff m x i = 0 := by
  induction m generalizing i with
  | zero => exact hx0 i hi
  | succ m ih =>
    rw [iterBackwardDiff_succ, ih hi, ih (by omega : i - 1 ≤ 0), sub_zero]

/-- If `x i = 0` for all `i ≤ 0`, then `iterBackwardDiff m x 1 = x 1` for every order `m`. -/
theorem lemma_3_2 {G : Type*} [AddCommGroup G] {x : ℤ → G}
    (hx0 : ∀ i : ℤ, i ≤ 0 → x i = 0) (m : ℕ) :
    iterBackwardDiff m x 1 = x 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterBackwardDiff_succ, sub_self, lemma_3_1 hx0 m (le_refl 0), sub_zero, ih]

/-- Telescoping sum of `(m + 1)`-st backward differences from `1` to `n` for a sequence vanishing
on nonpositive indices. -/
theorem lemma_3_3 {G : Type*} [AddCommGroup G] {x : ℤ → G}
    (hx0 : ∀ i : ℤ, i ≤ 0 → x i = 0) (m n : ℕ) (hn : 1 ≤ n) :
    ∑ N ∈ Finset.Icc 1 n, iterBackwardDiff (m + 1) x N = iterBackwardDiff m x n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact (lemma_3_2 hx0 (m + 1)).trans (lemma_3_2 hx0 m).symm
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, iterBackwardDiff_succ]
    have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by
      push_cast
      ring
    rw [hcast, add_sub_cancel]

/-- Iterating the summation of `iterBackwardDiff m x` `j` times from `1` to `n` reduces the
difference order to `m - j` when `1 ≤ j ≤ m` and `1 ≤ n`. -/
theorem lemma_3_4 {G : Type*} [AddCommGroup G] {x : ℤ → G}
    (hx0 : ∀ i : ℤ, i ≤ 0 → x i = 0) (m j n : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) (hjm : j ≤ m) :
    repeatedSum (fun N₁ ↦ iterBackwardDiff m x N₁) j 1 n = iterBackwardDiff (m - j) x n := by
  induction j, hj using Nat.le_induction generalizing n with
  | base =>
    rw [repeatedSum_one]
    have hm : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm]
    exact lemma_3_3 hx0 (m - 1) n hn
  | succ j hj ih =>
    rw [repeatedSum_succ]
    have hcongr :
        ∑ N ∈ Finset.Icc 1 n, repeatedSum (fun N₁ ↦ iterBackwardDiff m x N₁) j 1 N =
        ∑ N ∈ Finset.Icc 1 n, iterBackwardDiff (m - j) x N := by
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      rw [Finset.mem_Icc] at hN
      exact ih N hN.1 (by omega)
    rw [hcongr]
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    rw [hsub]
    exact lemma_3_3 hx0 (m - (j + 1)) n hn

private theorem repeatedSum_nsmul_const {G : Type*} [AddCommMonoid G]
    (a : ℕ → ℕ) (δ : G) (m q n : ℕ) :
    repeatedSum (fun i ↦ a i • δ) m q n = repeatedSum a m q n • δ := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [repeatedSum_succ, ih]
    induction (Finset.Icc q n) using Finset.induction_on with
    | empty => simp
    | insert x s hx ihs => simp [Finset.sum_insert hx, add_nsmul, ihs]

/-- Any repeated sequence `x` of degree `m` with `m`-th backward difference `δ` satisfies
`x n = repeatedSum (fun _ ↦ (1 : ℕ)) m 1 n • δ` for all `n ≥ 1`. -/
theorem theorem_3_4 {G : Type*} [AddCommGroup G] {m n : ℕ} {δ : G} {x : ℤ → G}
    (hx : IsRepeatedSequence m δ x) (hn : 1 ≤ n) :
    x n = repeatedSum (fun _ ↦ (1 : ℕ)) m 1 n • δ := by
  rw [isRepeatedSequence_iff] at hx
  rcases hx with ⟨hx0, hxδ⟩
  cases m with
  | zero =>
    rw [repeatedSum_zero, one_nsmul]
    exact hxδ n hn
  | succ m =>
    have hred := lemma_3_4 hx0 (m + 1) (m + 1) n hn (by omega) (le_refl (m + 1))
    rw [Nat.sub_self, iterBackwardDiff_zero] at hred
    rw [← hred]
    have hcongr :
        repeatedSum (fun N₁ ↦ iterBackwardDiff (m + 1) x N₁) (m + 1) 1 n =
        repeatedSum (fun _ ↦ (1 : ℕ) • δ) (m + 1) 1 n := by
      refine repeatedSum_succ_congr m 1 n fun N₁ h1 _ ↦ ?_
      rw [one_nsmul]
      exact hxδ N₁ h1
    rw [hcongr, repeatedSum_nsmul_const]

private theorem iterBackwardDiff_one_repeatedSeq {G : Type*} [AddCommGroup G]
    (m : ℕ) (δ : G) :
    iterBackwardDiff 1 (repeatedSeq (m + 1) δ) = repeatedSeq m δ := by
  ext i
  simp only [iterBackwardDiff_succ, iterBackwardDiff_zero]
  by_cases hi : i ≤ 0
  · rw [repeatedSeq_of_nonpos (m + 1) δ hi, repeatedSeq_of_nonpos (m + 1) δ (by omega : i - 1 ≤ 0),
      repeatedSeq_of_nonpos m δ hi, sub_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
    rw [repeatedSeq_ofNat (m + 1) δ (Nat.le_add_left 1 k),
      repeatedSeq_ofNat m δ (Nat.le_add_left 1 k)]
    cases k with
    | zero =>
      have hcast : ((0 + 1 : ℕ) : ℤ) - 1 = 0 := by norm_num
      rw [hcast, repeatedSeq_of_nonpos (m + 1) δ (le_refl 0), sub_zero,
        repeatedSum_self, repeatedSum_self]
    | succ k =>
      have hcast : ((k + 1 + 1 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hcast, repeatedSeq_ofNat (m + 1) δ (Nat.le_add_left 1 k), repeatedSum_succ,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 (k + 1)), ← repeatedSum_succ,
        add_nsmul, add_sub_cancel_left]

/-- The canonical sequence `repeatedSeq m δ` is a repeated sequence of degree `m` with `m`-th
backward difference `δ`. -/
theorem repeatedSeq_isRepeatedSequence {G : Type*} [AddCommGroup G] (m : ℕ) (δ : G) :
    IsRepeatedSequence m δ (repeatedSeq m δ) := by
  rw [isRepeatedSequence_iff]
  refine ⟨fun i hi ↦ repeatedSeq_of_nonpos m δ hi, fun n hn ↦ ?_⟩
  induction m with
  | zero =>
    rw [iterBackwardDiff_zero, repeatedSeq_ofNat 0 δ hn, repeatedSum_zero, one_nsmul]
  | succ m ih =>
    rw [iterBackwardDiff_add, iterBackwardDiff_one_repeatedSeq m δ]
    exact ih

/-- Uniqueness of repeated sequences: any two sequences `x` and `y` satisfying
`IsRepeatedSequence m δ` are equal everywhere on `ℤ`. -/
theorem isRepeatedSequence_unique {G : Type*} [AddCommGroup G]
    {m : ℕ} {δ : G} {x y : ℤ → G}
    (hx : IsRepeatedSequence m δ x) (hy : IsRepeatedSequence m δ y) :
    x = y := by
  ext i
  by_cases hi : i ≤ 0
  · exact (hx.1 i hi).trans (hy.1 i hi).symm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, by omega⟩
    have hn : 1 ≤ n := by omega
    exact (theorem_3_4 hx hn).trans (theorem_3_4 hy hn).symm

/-- Every positive-index term of the `m`-th unity repeated sequence equals the `m`-fold
repeated sum of ones cast into the ring `R`. -/
theorem corollary_3_1 {R : Type*} [Ring R] (m n : ℕ) (hn : 1 ≤ n) :
    unityRepeatedSeq (R := R) m n = (repeatedSum (fun _ ↦ (1 : ℕ)) m 1 n : R) := by
  have hunity : IsRepeatedSequence m (1 : R) (unityRepeatedSeq (R := R) m) := by
    rw [isRepeatedSequence_iff]
    exact ⟨fun i hi ↦ unityRepeatedSeq_of_nonpos (R := R) m hi,
      fun k hk ↦ (repeatedSeq_isRepeatedSequence m (1 : R)).2 k hk⟩
  simp only [theorem_3_4 hunity hn, nsmul_eq_mul, mul_one, repeatedSum_cast]

/-- Explicit binomial coefficient formula for the `n`-th term (`n ≥ 1`) of a repeated sequence
of degree `m` and difference `δ`. -/
theorem theorem_3_5 {G : Type*} [AddCommGroup G] (m n : ℕ) (δ : G) (hn : 1 ≤ n) :
    repeatedSeq m δ n = (n + m - 1).choose m • δ := by
  rw [repeatedSeq_ofNat m δ hn]
  cases m with
  | zero =>
    simp
  | succ m =>
    rw [(theorem_3_1 m n hn).1]
    have harg : n + m = n + (m + 1) - 1 := by omega
    rw [harg]

/-- Explicit binomial coefficient formula for the `n`-th term (`n ≥ 1`) of the `m`-th unity
repeated sequence. -/
theorem corollary_3_2 {R : Type*} [Ring R] (m n : ℕ) (hn : 1 ≤ n) :
    unityRepeatedSeq (R := R) m n = ((n + m - 1).choose m : R) := by
  rw [unityRepeatedSeq_ofNat (R := R) m hn]
  cases m with
  | zero =>
    simp
  | succ m =>
    rw [(theorem_3_1 m n hn).1]
    have harg : n + m = n + (m + 1) - 1 := by omega
    rw [harg]

/-- The `k`-fold repeated sum (`k ≥ 1`) of a repeated sequence of degree `m` and difference `δ`
equals the `(k + m)`-fold repeated sum of ones times `δ`, `(n + m + k - 1).choose (m + k) • δ`,
and the `n`-th term of the repeated sequence of degree `m + k`. -/
theorem theorem_3_6 {G : Type*} [AddCommGroup G]
    (k m n : ℕ) (δ : G) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (repeatedSum (fun N₁ ↦ repeatedSeq m δ N₁) k 1 n =
      repeatedSum (fun _ ↦ (1 : ℕ)) (k + m) 1 n • δ) ∧
    (repeatedSum (fun _ ↦ (1 : ℕ)) (k + m) 1 n • δ =
      (n + m + k - 1).choose (m + k) • δ) ∧
    ((n + m + k - 1).choose (m + k) • δ =
      repeatedSeq (m + k) δ n) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 :
      repeatedSum (fun N₁ ↦ repeatedSeq m δ N₁) (k' + 1) 1 n =
      repeatedSum (fun _ ↦ (1 : ℕ)) (k' + 1 + m) 1 n • δ := by
    have hcongr :
        repeatedSum (fun N₁ ↦ repeatedSeq m δ N₁) (k' + 1) 1 n =
        repeatedSum (fun N₁ ↦ repeatedSum (fun _ ↦ (1 : ℕ)) m 1 N₁ • δ) (k' + 1) 1 n := by
      refine repeatedSum_succ_congr k' 1 n fun N₁ h1 _ ↦ ?_
      exact repeatedSeq_ofNat m δ h1
    rw [hcongr, repeatedSum_nsmul_const, repeatedSum_add_order]
  have h3 :
      (n + m + (k' + 1) - 1).choose (m + (k' + 1)) • δ =
      repeatedSeq (m + (k' + 1)) δ n := by
    rw [theorem_3_5 (m + (k' + 1)) n δ hn, Nat.add_assoc n m (k' + 1)]
  have h2 :
      repeatedSum (fun _ ↦ (1 : ℕ)) (k' + 1 + m) 1 n • δ =
      (n + m + (k' + 1) - 1).choose (m + (k' + 1)) • δ := by
    rw [h3, Nat.add_comm (k' + 1) m, repeatedSeq_ofNat (m + (k' + 1)) δ hn]
  exact ⟨h1, h2, h3⟩

/-- The `k`-fold repeated sum (`k ≥ 1`) of the `m`-th unity repeated sequence equals the
`(k + m)`-fold repeated sum of ones, `((n + m + k - 1).choose (m + k) : R)`, and the `n`-th term
of the `(m + k)`-th unity repeated sequence. -/
theorem corollary_3_3 {R : Type*} [Ring R]
    (k m n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (repeatedSum (fun N₁ ↦ unityRepeatedSeq (R := R) m N₁) k 1 n =
      (repeatedSum (fun _ ↦ (1 : ℕ)) (k + m) 1 n : R)) ∧
    ((repeatedSum (fun _ ↦ (1 : ℕ)) (k + m) 1 n : R) =
      ((n + m + k - 1).choose (m + k) : R)) ∧
    (((n + m + k - 1).choose (m + k) : R) =
      unityRepeatedSeq (R := R) (m + k) n) := by
  have h := theorem_3_6 k m n (1 : R) hk hn
  have hcongr :
      repeatedSum (fun N₁ ↦ unityRepeatedSeq (R := R) m N₁) k 1 n =
      repeatedSum (fun N₁ ↦ repeatedSeq m (1 : R) N₁) k 1 n := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine repeatedSum_succ_congr k' 1 n fun N₁ h1 _ ↦ ?_
    simp only [unityRepeatedSeq_ofNat (R := R) m h1, repeatedSeq_ofNat m (1 : R) h1,
      nsmul_eq_mul, mul_one]
  have hu : unityRepeatedSeq (R := R) (m + k) n = repeatedSeq (m + k) (1 : R) n := by
    simp only [unityRepeatedSeq_ofNat (R := R) (m + k) hn,
      repeatedSeq_ofNat (m + k) (1 : R) hn, nsmul_eq_mul, mul_one]
  rcases h with ⟨h1, h2, h3⟩
  simp only [nsmul_eq_mul, mul_one, repeatedSum_cast] at h1 h2 h3
  exact ⟨hcongr.trans h1, h2, h3.trans hu.symm⟩

/-- First three positive terms of the unity repeated sequence of order `0` are `1, 1, 1`. -/
theorem example_3_1 {R : Type*} [Ring R] :
    unityRepeatedSeq (R := R) 0 1 = 1 ∧
    unityRepeatedSeq (R := R) 0 2 = 1 ∧
    unityRepeatedSeq (R := R) 0 3 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using unityRepeatedSeq_ofNat (R := R) 0 (n := 1) (by omega)
  · simpa using unityRepeatedSeq_ofNat (R := R) 0 (n := 2) (by omega)
  · simpa using unityRepeatedSeq_ofNat (R := R) 0 (n := 3) (by omega)

/-- First three positive terms of the unity repeated sequence of order `1` are `1, 2, 3`. -/
theorem example_3_2 {R : Type*} [Ring R] :
    unityRepeatedSeq (R := R) 1 1 = 1 ∧
    unityRepeatedSeq (R := R) 1 2 = 2 ∧
    unityRepeatedSeq (R := R) 1 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using corollary_3_2 (R := R) 1 1 (by omega)
  · simpa using corollary_3_2 (R := R) 1 2 (by omega)
  · simpa using corollary_3_2 (R := R) 1 3 (by omega)

/-- First three positive terms of the unity repeated sequence of order `2` are `1, 3, 6`. -/
theorem example_3_3 {R : Type*} [Ring R] :
    unityRepeatedSeq (R := R) 2 1 = 1 ∧
    unityRepeatedSeq (R := R) 2 2 = 3 ∧
    unityRepeatedSeq (R := R) 2 3 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using corollary_3_2 (R := R) 2 1 (by omega)
  · simpa using corollary_3_2 (R := R) 2 2 (by omega)
  · have h := corollary_3_2 (R := R) 2 3 (by omega)
    have hval : (3 + 2 - 1).choose 2 = 6 := by decide
    rw [hval] at h
    simpa using h

/-- Order-`3` repeated sum of the first `10` terms of the unity repeated sequence of order `1`
equals `(13).choose 4 = 715`. -/
theorem example_3_4 {R : Type*} [Ring R] :
    repeatedSum (fun N₁ ↦ unityRepeatedSeq (R := R) 1 N₁) 3 1 10 =
      ((10 + 1 + 3 - 1).choose (1 + 3) : R) ∧
    ((10 + 1 + 3 - 1).choose (1 + 3) : R) = ((13 : ℕ).choose 4 : R) ∧
    (((13 : ℕ).choose 4 : R) = 715) := by
  have h := corollary_3_3 (R := R) 3 1 10 (by omega) (by omega)
  refine ⟨h.1.trans h.2.1, ?_, ?_⟩
  · norm_num
  · have hval : (13 : ℕ).choose 4 = 715 := by decide
    rw [hval]
    norm_num

/-- Order-`3` repeated sum of the first `10` terms of the unity repeated sequence of order `2`
equals `(14).choose 5 = 2002`. -/
theorem example_3_5 {R : Type*} [Ring R] :
    repeatedSum (fun N₁ ↦ unityRepeatedSeq (R := R) 2 N₁) 3 1 10 =
      ((10 + 2 + 3 - 1).choose (2 + 3) : R) ∧
    ((10 + 2 + 3 - 1).choose (2 + 3) : R) = ((14 : ℕ).choose 5 : R) ∧
    (((14 : ℕ).choose 5 : R) = 2002) := by
  have h := corollary_3_3 (R := R) 3 2 10 (by omega) (by omega)
  refine ⟨h.1.trans h.2.1, ?_, ?_⟩
  · norm_num
  · have hval : (14 : ℕ).choose 5 = 2002 := by decide
    rw [hval]
    norm_num

end

end Papers.arxiv_2102_12391
