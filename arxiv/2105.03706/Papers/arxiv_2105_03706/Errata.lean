module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2105_03706.Defs

import Papers.arxiv_2105_03706.BoseChowla

/-!
# Formalized Statement Discrepancies and Counterexamples for $B_k[g]$ Sets

This module formalizes concrete, family-level, and asymptotic counterexamples documenting two
statement discrepancies in `arXiv:2105.03706v2`:

1. **Overlapping positive and negative terms in (2.1)**:
   For an additive $B_k[1]$ set $A \subset \mathbb{Z}$, pairs of tuples
   $(a, b) \in A^{\lceil k/2 \rceil} \times A^{\lfloor k/2 \rfloor}$ with
   $\sum a_i - \sum b_j = c$ need not be unique up to rearranging when positive and negative
   summands overlap ($a_i = b_j$). Consequently, the pointwise probability bound
   $\mathbb{P}[Y = x] \le \lceil k/2 \rceil! \lfloor k/2 \rfloor! |A|^{-k}$ fails in general.
   We exhibit concrete non-degenerate witnesses (`{1, 2, 4}` for $k = 2$, even up to unordered
   multisets in `Sym ℤ 2`; and `{1, 2, 5}` for $k = 3$ at $c = 1$) as well as arbitrarily large
   prime-power Bose–Chowla $B_k[1]$ sets for every $k \ge 2$.
2. **Asymptotic variable in the variance lower bound (Theorem 2.3)**:
   In `main.tex` (lines 178–187), the `o(1)` error term must be taken as $|A| \to \infty$ rather
   than as $n \to \infty$ for fixed $A \subseteq \{1, \dots, n\}$; taking $n \to \infty$ alone is
   refuted on non-degenerate (`0 < intVariance A`) $B_2[1]$ sets via `A = {1, 2}` for all `n ≥ 2`.

## Main declarations

All declarations below live in `Papers.arxiv_2105_03706`:

* `sidonDiffCounterexampleEven`, `sidonDiffCounterexampleEven_def`,
  `counterexample_diff_fiber_even`: concrete $B_2[1]$ witness `{1, 2, 4} ⊆ {1, ..., 4}`
  with difference fiber cardinality `3 > 1` at `c = 0` (including `3` distinct unordered
  multisets in `Sym ℤ 2`) and strict probability-bound reversal.
* `sidonDiffCounterexampleOdd`, `sidonDiffCounterexampleOdd_def`,
  `counterexample_diff_fiber_odd`: concrete $B_3[1]$ witness `{1, 2, 5} ⊆ {1, ..., 5}`
  with difference fiber cardinality `5 > 2` at `c = 1` and probability reversal `2/27 < 5/27`.
* `exists_large_isAddSidonOfOrder_diff_fiber_gt`: for every `k ≥ 2` and `M : ℕ`, a
  Bose–Chowla $B_k[1]$ set `A ⊆ {1, ..., n}` with `M ≤ A.card`, `0 < intVariance A`, and a
  difference fiber exceeding `⌈k / 2⌉₊! * ⌊k / 2⌋₊!`.
* `not_eventually_atTop_n_variance_bound_one`: refutation of the `n → ∞` variance bound
  for non-degenerate (`0 < intVariance A`) $B_2[1]$ sets in `{1, ..., n}`.

## Source correspondence

* Section 2, (2.1) (`main.tex`, lines 155–159, 192, 312–314): `sidonDiffCounterexampleEven`,
  `counterexample_diff_fiber_even`, `sidonDiffCounterexampleOdd`, `counterexample_diff_fiber_odd`,
  `exists_large_isAddSidonOfOrder_diff_fiber_gt`.
* Section 2, Theorem 2.3 (`main.tex`, lines 178–199): `not_eventually_atTop_n_variance_bound_one`.

## Formalization notes

* Equation (2.1) (`main.tex:157`) and the derived fiber/probability bounds (`main.tex:192, 314`)
  hold only for pairs of tuples with disjoint values
  (`card_disjoint_diff_fiber_le_of_isAddSidonOfOrder`), not unconditionally when positive and
  negative terms overlap.
* Theorem 2.3 (`main.tex:178-187`) requires the `o(1)` error term to tend to `0` as `|A| → ∞`,
  rather than as `n → ∞` for fixed non-degenerate `A ⊆ [n]`.
-/

public section

namespace Papers.arxiv_2105_03706

/-! ### 1. Overlapping Differences in $B_k[1]$ Sets -/

/-- Concrete $B_2[1]$ subset `{1, 2, 4}` of `{1, ..., 4}` witnessing overlapping positive and
negative terms in the difference equation `a₁ - a₂ = 0`. -/
def sidonDiffCounterexampleEven : Finset ℤ := {1, 2, 4}

/-- Definitional equality unfolding `sidonDiffCounterexampleEven`. -/
theorem sidonDiffCounterexampleEven_def :
    sidonDiffCounterexampleEven = {1, 2, 4} := by
  rfl

/-- `{1, 2, 4}` is a non-degenerate $B_2[1]$ subset of `{1, ..., 4}` of cardinality `3` and
empirical variance `14 / 9 > 0` whose `c = 0` difference fiber has cardinality `3 > 1! * 1!`,
yielding `3` distinct unordered multisets in `Sym ℤ 2` admitting a `(+1, -1)` signing summing to
`0` and strictly reversing the uniform difference probability bound. -/
theorem counterexample_diff_fiber_even :
    sidonDiffCounterexampleEven ⊆ Finset.Icc 1 (4 : ℤ) ∧
    Set.IsAddSidonOfOrder (sidonDiffCounterexampleEven : Set ℤ) 2 1 ∧
    sidonDiffCounterexampleEven.card = 3 ∧
    0 < intVariance sidonDiffCounterexampleEven ∧
    intVariance sidonDiffCounterexampleEven = 14 / 9 ∧
    (Finset.univ.filter fun ab :
        (Fin ((2 + 1) / 2) → ↥sidonDiffCounterexampleEven) ×
          (Fin (2 / 2) → ↥sidonDiffCounterexampleEven) ↦
        (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 0).card = 3 ∧
    ⌈(2 : ℝ) / 2⌉₊.factorial * ⌊(2 : ℝ) / 2⌋₊.factorial <
      (Finset.univ.filter fun ab :
          (Fin ((2 + 1) / 2) → ↥sidonDiffCounterexampleEven) ×
            (Fin (2 / 2) → ↥sidonDiffCounterexampleEven) ↦
          (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 0).card ∧
    ((sidonDiffCounterexampleEven.sym 2).filter fun m : Sym ℤ 2 ↦
        ∃ a : ↥sidonDiffCounterexampleEven, ∃ b : ↥sidonDiffCounterexampleEven,
          (a : ℤ) ::ₛ (b : ℤ) ::ₛ Sym.nil = m ∧ (a : ℤ) - (b : ℤ) = 0) =
      {(1 : ℤ) ::ₛ (1 : ℤ) ::ₛ Sym.nil,
       (2 : ℤ) ::ₛ (2 : ℤ) ::ₛ Sym.nil,
       (4 : ℤ) ::ₛ (4 : ℤ) ::ₛ Sym.nil} ∧
    ⌈(2 : ℝ) / 2⌉₊.factorial * ⌊(2 : ℝ) / 2⌋₊.factorial <
      ((sidonDiffCounterexampleEven.sym 2).filter fun m : Sym ℤ 2 ↦
          ∃ a : ↥sidonDiffCounterexampleEven, ∃ b : ↥sidonDiffCounterexampleEven,
            (a : ℤ) ::ₛ (b : ℤ) ::ₛ Sym.nil = m ∧ (a : ℤ) - (b : ℤ) = 0).card ∧
    ((⌈(2 : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(2 : ℝ) / 2⌋₊.factorial : ℝ)) *
        ((sidonDiffCounterexampleEven.card : ℝ) ^ 2)⁻¹ <
      ((Finset.univ.filter fun ab :
          (Fin ((2 + 1) / 2) → ↥sidonDiffCounterexampleEven) ×
            (Fin (2 / 2) → ↥sidonDiffCounterexampleEven) ↦
          (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 0).card : ℝ) /
        ((sidonDiffCounterexampleEven.card : ℝ) ^ 2) := by
  have hsub : sidonDiffCounterexampleEven ⊆ Finset.Icc 1 (4 : ℤ) := by
    rw [sidonDiffCounterexampleEven_def]
    decide
  have hsidon : Set.IsAddSidonOfOrder (sidonDiffCounterexampleEven : Set ℤ) 2 1 := by
    rw [sidonDiffCounterexampleEven_def]
    decide
  have hcard : sidonDiffCounterexampleEven.card = 3 := by
    rw [sidonDiffCounterexampleEven_def]
    decide
  have hvar : intVariance sidonDiffCounterexampleEven = 14 / 9 := by
    have hmean : intMean sidonDiffCounterexampleEven = 7 / 3 := by
      rw [intMean_def, hcard, sidonDiffCounterexampleEven_def]
      norm_num
    rw [intVariance_def, hmean, hcard, sidonDiffCounterexampleEven_def]
    norm_num
  have hvar_pos : 0 < intVariance sidonDiffCounterexampleEven := by linarith
  have hfib : (Finset.univ.filter fun ab :
      (Fin ((2 + 1) / 2) → ↥sidonDiffCounterexampleEven) ×
        (Fin (2 / 2) → ↥sidonDiffCounterexampleEven) ↦
      (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 0).card = 3 := by decide
  have hsym_eq : ((sidonDiffCounterexampleEven.sym 2).filter fun m : Sym ℤ 2 ↦
      ∃ a : ↥sidonDiffCounterexampleEven, ∃ b : ↥sidonDiffCounterexampleEven,
        (a : ℤ) ::ₛ (b : ℤ) ::ₛ Sym.nil = m ∧ (a : ℤ) - (b : ℤ) = 0) =
      {(1 : ℤ) ::ₛ (1 : ℤ) ::ₛ Sym.nil,
       (2 : ℤ) ::ₛ (2 : ℤ) ::ₛ Sym.nil,
       (4 : ℤ) ::ₛ (4 : ℤ) ::ₛ Sym.nil} := by decide
  have hsym_card : ({(1 : ℤ) ::ₛ (1 : ℤ) ::ₛ Sym.nil,
      (2 : ℤ) ::ₛ (2 : ℤ) ::ₛ Sym.nil,
      (4 : ℤ) ::ₛ (4 : ℤ) ::ₛ Sym.nil} : Finset (Sym ℤ 2)).card = 3 := by decide
  have h2 : ((2 : ℕ) : ℝ) / 2 = (2 : ℝ) / 2 := by norm_num
  have hceil : ⌈(2 : ℝ) / 2⌉₊ = 1 := by
    rw [← h2, ceil_half_natCast]
  have hfloor : ⌊(2 : ℝ) / 2⌋₊ = 1 := by
    rw [← h2, floor_half_natCast]
  have hfac : ⌈(2 : ℝ) / 2⌉₊.factorial * ⌊(2 : ℝ) / 2⌋₊.factorial = 1 := by
    rw [hceil, hfloor]
    norm_num
  have hprob : ((⌈(2 : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(2 : ℝ) / 2⌋₊.factorial : ℝ)) *
      ((sidonDiffCounterexampleEven.card : ℝ) ^ 2)⁻¹ <
      ((Finset.univ.filter fun ab :
          (Fin ((2 + 1) / 2) → ↥sidonDiffCounterexampleEven) ×
            (Fin (2 / 2) → ↥sidonDiffCounterexampleEven) ↦
          (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 0).card : ℝ) /
        ((sidonDiffCounterexampleEven.card : ℝ) ^ 2) := by
    rw [hceil, hfloor, hcard, hfib]
    norm_num
  exact ⟨hsub, hsidon, hcard, hvar_pos, hvar, hfib, by rw [hfac, hfib]; omega, hsym_eq,
    by rw [hfac, hsym_eq, hsym_card]; omega, hprob⟩

/-- Concrete $B_3[1]$ subset `{1, 2, 5}` of `{1, ..., 5}` witnessing overlapping positive and
negative terms in the difference equation `a₁ + a₂ - a₃ = 1`. -/
def sidonDiffCounterexampleOdd : Finset ℤ := {1, 2, 5}

/-- Definitional equality unfolding `sidonDiffCounterexampleOdd`. -/
theorem sidonDiffCounterexampleOdd_def :
    sidonDiffCounterexampleOdd = {1, 2, 5} := by
  rfl

/-- `{1, 2, 5}` is a non-degenerate $B_3[1]$ subset of `{1, ..., 5}` of cardinality `3` and
empirical variance `26 / 9 > 0` whose `c = 1` difference fiber has cardinality `5 > 2! * 1!`,
strictly reversing the uniform difference probability bound. -/
theorem counterexample_diff_fiber_odd :
    sidonDiffCounterexampleOdd ⊆ Finset.Icc 1 (5 : ℤ) ∧
    Set.IsAddSidonOfOrder (sidonDiffCounterexampleOdd : Set ℤ) 3 1 ∧
    sidonDiffCounterexampleOdd.card = 3 ∧
    0 < intVariance sidonDiffCounterexampleOdd ∧
    intVariance sidonDiffCounterexampleOdd = 26 / 9 ∧
    (Finset.univ.filter fun ab :
        (Fin ((3 + 1) / 2) → ↥sidonDiffCounterexampleOdd) ×
          (Fin (3 / 2) → ↥sidonDiffCounterexampleOdd) ↦
        (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 1).card = 5 ∧
    ⌈(3 : ℝ) / 2⌉₊.factorial * ⌊(3 : ℝ) / 2⌋₊.factorial <
      (Finset.univ.filter fun ab :
          (Fin ((3 + 1) / 2) → ↥sidonDiffCounterexampleOdd) ×
            (Fin (3 / 2) → ↥sidonDiffCounterexampleOdd) ↦
          (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 1).card ∧
    ((⌈(3 : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(3 : ℝ) / 2⌋₊.factorial : ℝ)) *
        ((sidonDiffCounterexampleOdd.card : ℝ) ^ 3)⁻¹ <
      (5 : ℝ) / 27 := by
  have hsub : sidonDiffCounterexampleOdd ⊆ Finset.Icc 1 (5 : ℤ) := by
    rw [sidonDiffCounterexampleOdd_def]
    decide
  have hsidon : Set.IsAddSidonOfOrder (sidonDiffCounterexampleOdd : Set ℤ) 3 1 := by
    rw [sidonDiffCounterexampleOdd_def]
    decide
  have hcard : sidonDiffCounterexampleOdd.card = 3 := by
    rw [sidonDiffCounterexampleOdd_def]
    decide
  have hvar : intVariance sidonDiffCounterexampleOdd = 26 / 9 := by
    have hmean : intMean sidonDiffCounterexampleOdd = 8 / 3 := by
      rw [intMean_def, hcard, sidonDiffCounterexampleOdd_def]
      norm_num
    rw [intVariance_def, hmean, hcard, sidonDiffCounterexampleOdd_def]
    norm_num
  have hvar_pos : 0 < intVariance sidonDiffCounterexampleOdd := by linarith
  have hfib : (Finset.univ.filter fun ab :
      (Fin ((3 + 1) / 2) → ↥sidonDiffCounterexampleOdd) ×
        (Fin (3 / 2) → ↥sidonDiffCounterexampleOdd) ↦
      (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = 1).card = 5 := by decide
  have h3 : ((3 : ℕ) : ℝ) / 2 = (3 : ℝ) / 2 := by norm_num
  have hceil : ⌈(3 : ℝ) / 2⌉₊ = 2 := by
    rw [← h3, ceil_half_natCast]
  have hfloor : ⌊(3 : ℝ) / 2⌋₊ = 1 := by
    rw [← h3, floor_half_natCast]
  have hfac : ⌈(3 : ℝ) / 2⌉₊.factorial * ⌊(3 : ℝ) / 2⌋₊.factorial = 2 := by
    rw [hceil, hfloor]
    norm_num
  have hprob : ((⌈(3 : ℝ) / 2⌉₊.factorial : ℝ) * (⌊(3 : ℝ) / 2⌋₊.factorial : ℝ)) *
      ((sidonDiffCounterexampleOdd.card : ℝ) ^ 3)⁻¹ < (5 : ℝ) / 27 := by
    rw [hceil, hfloor, hcard]
    norm_num
  exact ⟨hsub, hsidon, hcard, hvar_pos, hvar, hfib, by rw [hfac, hfib]; omega, hprob⟩

/-- For every `k ≥ 2` and every cardinality threshold `M : ℕ`, there exist `n ≥ 1`, a
non-degenerate additive $B_k[1]$ subset `A ⊆ {1, ..., n}` of cardinality at least `M`, and an
integer `c` whose difference fiber exceeds `⌈k / 2⌉₊! * ⌊k / 2⌋₊!`. -/
theorem exists_large_isAddSidonOfOrder_diff_fiber_gt {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ A : Finset ℤ, ∃ c : ℤ,
      A ⊆ Finset.Icc 1 (n : ℤ) ∧
      Set.IsAddSidonOfOrder (A : Set ℤ) k 1 ∧
      M ≤ A.card ∧
      0 < intVariance A ∧
      ⌈(k : ℝ) / 2⌉₊.factorial * ⌊(k : ℝ) / 2⌋₊.factorial <
        (Finset.univ.filter fun ab : (Fin ((k + 1) / 2) → ↥A) × (Fin (k / 2) → ↥A) ↦
          (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = c).card := by
  rw [ceil_half_natCast, floor_half_natCast]
  set p := (k + 1) / 2
  set r := k / 2
  obtain ⟨q, hq_ge, hq_prime⟩ :=
    Nat.exists_infinite_primes (max M (max 2 (p.factorial * r.factorial)) + 1)
  have hqM : M ≤ q := by omega
  have hq3 : 3 ≤ q := by omega
  have hqfac : p.factorial * r.factorial < q := by omega
  let n : ℕ := q ^ k
  have hn1 : 1 ≤ n := Nat.one_le_pow k q (by omega)
  have hn_div : (q ^ k - 1) / 1 ≤ n := by omega
  obtain ⟨A, hAIcc, hAcard, hAsidon⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_of_isPrimePow
      hk le_rfl hq_prime.isPrimePow (one_dvd _) hn_div
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_sub : ¬ (A : Set ℤ).Subsingleton := by
    intro hsub
    have hle : A.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
      hsub (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
    omega
  have hvar_ne : intVariance A ≠ 0 := by
    rw [ne_eq, intVariance_eq_zero_iff hAne]
    exact hnot_sub
  have hvar_pos : 0 < intVariance A :=
    lt_of_le_of_ne (intVariance_nonneg A) hvar_ne.symm
  obtain ⟨a₀, ha₀⟩ := hAne
  let a₀' : ↥A := ⟨a₀, ha₀⟩
  let c : ℤ := if k % 2 = 0 then 0 else a₀
  let f : (Fin r → ↥A) → (Fin p → ↥A) × (Fin r → ↥A) := fun x ↦
    (fun i : Fin p ↦ if h : i.val < r then x ⟨i.val, h⟩ else a₀', x)
  have hf_inj : Function.Injective f := fun _ _ hxy ↦ (Prod.ext_iff.mp hxy).2
  let fiber : Finset ((Fin p → ↥A) × (Fin r → ↥A)) :=
    Finset.univ.filter fun ab ↦ (∑ i, (ab.1 i : ℤ)) - (∑ j, (ab.2 j : ℤ)) = c
  have hf_mem : ∀ x : Fin r → ↥A, f x ∈ fiber := by
    intro x
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hk2 : k % 2 = 0
    · have hpr : p = r := by omega
      let e : Fin p ≃ Fin r := (Fin.castOrderIso hpr).toEquiv
      have hsum : (∑ i : Fin p, ((f x).1 i : ℤ)) = ∑ j : Fin r, (x j : ℤ) := by
        refine Fintype.sum_equiv e _ _ fun i ↦ ?_
        have hi : i.val < r := by omega
        have hfx : (f x).1 i = x ⟨i.val, hi⟩ := by
          dsimp only [f]
          split_ifs
          rfl
        rw [hfx]
        rfl
      rw [hsum, sub_self]
      simp [c, hk2]
    · have hpr : p = r + 1 := by omega
      let e : Fin p ≃ Fin (r + 1) := (Fin.castOrderIso hpr).toEquiv
      have hsum : (∑ i : Fin p, ((f x).1 i : ℤ)) = (∑ j : Fin r, (x j : ℤ)) + a₀ := by
        calc ∑ i : Fin p, ((f x).1 i : ℤ)
            = ∑ j : Fin (r + 1), ((f x).1 (e.symm j) : ℤ) := by
              refine Fintype.sum_equiv e _ _ fun i ↦ ?_
              simp
          _ = (∑ j : Fin r, ((f x).1 (e.symm (Fin.castSucc j)) : ℤ)) +
                ((f x).1 (e.symm (Fin.last r)) : ℤ) := Fin.sum_univ_castSucc _
          _ = (∑ j : Fin r, (x j : ℤ)) + a₀ := by
              congr 1
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp [f, e]
              · have hlast : ¬ (e.symm (Fin.last r)).val < r := by simp [e]
                simp [f, hlast, a₀']
      rw [hsum, add_sub_cancel_left]
      simp [c, hk2]
  have hle_fib : Fintype.card (Fin r → ↥A) ≤ fiber.card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn f (fun x _ ↦ Finset.mem_coe.mpr (hf_mem x))
      (fun x _ y _ h ↦ hf_inj h)
  have hdom_card : Fintype.card (Fin r → ↥A) = q ^ r := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hAcard]
  have hpow : q ≤ q ^ r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : 1 ≤ r)
  exact ⟨n, hn1, A, c, hAIcc, hAsidon, hAcard ▸ hqM, hvar_pos,
    lt_of_lt_of_le (lt_of_lt_of_le hqfac hpow) (hdom_card ▸ hle_fib)⟩

/-! ### 2. Asymptotic Regime of the Variance Lower Bound -/

/-- The variance lower bound for `g = 1` does not hold with an `o(1)` error term as `n → ∞` for
fixed non-degenerate (`0 < intVariance A`) $B_2[1]$ subsets `A ⊆ {1, ..., n}`: witnessed by
`A = {1, 2}` for all `n ≥ 2`. -/
theorem not_eventually_atTop_n_variance_bound_one :
    ¬ ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (n : ℤ) →
          Set.IsAddSidonOfOrder (A : Set ℤ) 2 1 → 0 < intVariance A →
          (A.card : ℝ) ^ (2 * 2) /
              (12 * ((⌈(2 : ℝ) / 2⌉₊.factorial * ⌊(2 : ℝ) / 2⌋₊.factorial : ℕ) : ℝ) ^ 2) ≤
            (2 + o n) * intVariance A := by
  rintro ⟨o, ho, hev⟩
  let A : Finset ℤ := {1, 2}
  have hSidon : Set.IsAddSidonOfOrder (A : Set ℤ) 2 1 := by decide
  have hcard : A.card = 2 := by decide
  have hvar : intVariance A = 1 / 4 := by
    have hmean : intMean A = 3 / 2 := by
      rw [intMean_def, hcard]
      norm_num [A]
    rw [intVariance_def, hmean, hcard]
    norm_num [A]
  have hvar_pos : 0 < intVariance A := by linarith
  have hsub_ev : ∀ᶠ n : ℕ in Filter.atTop, A ⊆ Finset.Icc 1 (n : ℤ) := by
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn z hz ↦ ?_⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_Icc]
    rcases hz with rfl | rfl <;> omega
  have h2 : ((2 : ℕ) : ℝ) / 2 = (2 : ℝ) / 2 := by norm_num
  have hceil : ⌈(2 : ℝ) / 2⌉₊ = 1 := by
    rw [← h2, ceil_half_natCast]
  have hfloor : ⌊(2 : ℝ) / 2⌋₊ = 1 := by
    rw [← h2, floor_half_natCast]
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) / 3 ≤ (2 + o n) * (1 / 4) := by
    filter_upwards [hev, hsub_ev] with n hn hsub
    have hbound := hn A hsub hSidon hvar_pos
    rw [hceil, hfloor, hcard, hvar] at hbound
    norm_num at hbound ⊢
    exact hbound
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ (2 + o n) * (1 / 4)) Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    have hadd := tendsto_const_nhds (x := (2 : ℝ)).add ho
    have hmul := hadd.mul_const ((1 : ℝ) / 4)
    have hlim : ((2 + (0 : ℝ)) * (1 / 4)) = 1 / 2 := by norm_num
    rwa [hlim] at hmul
  have hcontra : (4 : ℝ) / 3 ≤ 1 / 2 := ge_of_tendsto htend hle_ev
  norm_num at hcontra

end Papers.arxiv_2105_03706
