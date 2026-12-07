module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10169.IntervalPoly

import Papers.arxiv_2112_10169.BojanovApplications
import Papers.arxiv_2112_10169.Equioscillation
import Papers.arxiv_2112_10169.Intertwining

/-!
# Chebyshev Constants on Finite Unions of Compact Intervals

Comparison of restricted and unrestricted Bojanov–Chebyshev constants on finite disjoint unions
$E = \bigcup_{\ell=0}^{k-1} [a_\ell, b_\ell]$ for upper semicontinuous weights $w \ge 0$,
corresponding to Section 6.2 of
`arXiv:2112.10169v3`.

## Main declarations

- `Papers.arxiv_2112_10169.unionIntervalSet`: disjoint union $E = \bigcup_{\ell=0}^{k-1} [a_\ell,
  b_\ell]$
  of $k$ compact intervals with $a_0 < b_0 < a_1 < b_1 < \dots < a_{k-1} < b_{k-1}$.
- `Papers.arxiv_2112_10169.unionIntervalConst`: sharp comparison factor
  $C(k, \mathbf{r}) = 2^{\max \{ \sum_{i \in s} r_i : |s| \le k - 1 \}}$.
- `Papers.arxiv_2112_10169.unionIntervalConst_eq_card_eq_of_le`: agreement of `unionIntervalConst
  k r`
  with the maximum over exact cardinality $|s| = k - 1$ whenever $k - 1 \le n$ and $r_i \ge 0$.
- `Papers.arxiv_2112_10169.chebyshev_union_of_intervals`: comparison inequality
  $C_{\mathbf{r}}^w(E) \le R_{\mathbf{r}}^w(E) \le C(k, \mathbf{r})\, C_{\mathbf{r}}^w(E)$ for any
  $k \ge 1$, ordered disjoint intervals $[a_\ell, b_\ell]$, positive exponents $r_i > 0$, and
  upper semicontinuous weight $w \ge 0$ on $E$ (along with
  `Papers.arxiv_2112_10169.unordered_restricted_le_unionIntervalConst_mul` for unordered root
  tuples in
  $E^n$).
- `Papers.arxiv_2112_10169.chebyshev_union_of_intervals_monic`: unit-exponent specialization
  $C_{\mathbf{1}}^w(E) \le R_{\mathbf{1}}^w(E) \le 2^{k-1} C_{\mathbf{1}}^w(E)$ for all $n$.
- `Papers.arxiv_2112_10169.twotype_chebyshev_empty_index_counterexample`: concrete counterexample
  ($k = 3$, $n = 1$, $\mathbf{r} = (1)$, $E = [0, 1] \cup [2, 3] \cup [9, 10]$, $w \equiv 1$)
  showing $C_{\mathbf{r}}^w(E) = 5$ and $R_{\mathbf{r}}^w(E) = 7$, so the empty-index supremum
  over strictly increasing $(k - 1)$-tuples fails when $k - 1 > n$ whereas
  `unionIntervalConst 3 (fun _ ↦ 1) = 2` gives $7 \le 2 \cdot 5 = 10$.

## Source correspondence

Anchored to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 6.2 (`\label{sec:Widom}`,
`\eqref{ineqbetweenChebyshevs}`, lines 1433–1498):
- `Papers.arxiv_2112_10169.unionIntervalSet`, `Papers.arxiv_2112_10169.unionIntervalConst`,
  `Papers.arxiv_2112_10169.unionIntervalConst_eq_card_eq_of_le`,
  `Papers.arxiv_2112_10169.chebyshev_union_of_intervals`,
  `Papers.arxiv_2112_10169.unordered_restricted_le_unionIntervalConst_mul`,
  `Papers.arxiv_2112_10169.chebyshev_union_of_intervals_monic`,
  `Papers.arxiv_2112_10169.twotype_chebyshev_empty_index_counterexample`.

## Formalization Notes

- In `arXiv:2112.10169v3`, Section 6.2, Theorem 6.2 (`\label{thm:TwotypeChebyshev}`, line 1452),
  the comparison factor is written as
  `C(k, r) := 2^max{r_{i_1} + ... + r_{i_{k-1}} : 1 ≤ i_1 < ... < i_{k-1} ≤ n}`
  for arbitrary $k, n \in \mathbb{N} = \{1, 2, \dots\}$. When $k - 1 > n$, the index set of
  strictly increasing $(k - 1)$-tuples in $\{1, \dots, n\}$ is empty, whereas at most
  $\min(n, k - 1)$ roots can lie in the $k - 1$ open gaps $(b_\ell, a_{\ell+1})$. On $k = 3$,
  $n = 1$, $\mathbf{r} = (1)$, $E = [0, 1] \cup [2, 3] \cup [9, 10]$, and $w \equiv 1$, one has
  $C_{\mathbf{r}}^w(E) = 5$ and $R_{\mathbf{r}}^w(E) = 7$, so $R_{\mathbf{r}}^w(E) > 1 \cdot
  C_{\mathbf{r}}^w(E)$ (refuting both empty-supremum conventions $2^{-\infty} = 0$ and $2^0 = 1$),
  while the proof's bound over subsets of cardinality at most $k - 1$
  (`Papers.arxiv_2112_10169.unionIntervalConst`) gives $2^1 = 2$ and $7 \le 2 \cdot 5 = 10$
  (`Papers.arxiv_2112_10169.twotype_chebyshev_empty_index_counterexample`). Whenever
  $k - 1 \le n$ and $r_i \ge 0$, the maximum over $|s| \le k - 1$ agrees with the maximum over
  $|s| = k - 1$ (`Papers.arxiv_2112_10169.unionIntervalConst_eq_card_eq_of_le`), and the
  unit-exponent
  corollary $R_n^w(E) \le 2^{k-1} C_n^w(E)$ holds unconditionally for all $k \ge 1$ and $n$
  (`Papers.arxiv_2112_10169.chebyshev_union_of_intervals_monic`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2112_10169

/-- The finite union $E = \bigcup_{\ell=0}^{k-1} [a_\ell, b_\ell]$ of compact intervals. -/
def unionIntervalSet {k : ℕ} (a b : Fin k → ℝ) : Set ℝ :=
  ⋃ l : Fin k, Set.Icc (a l) (b l)

theorem unionIntervalSet_def {k : ℕ} (a b : Fin k → ℝ) :
    unionIntervalSet a b = ⋃ l : Fin k, Set.Icc (a l) (b l) := by rfl

@[simp, grind =]
theorem mem_unionIntervalSet_iff {k : ℕ} {a b : Fin k → ℝ} {t : ℝ} :
    t ∈ unionIntervalSet a b ↔ ∃ l : Fin k, a l ≤ t ∧ t ≤ b l := by
  simp [unionIntervalSet_def]

/-- Compactness of `unionIntervalSet a b`. -/
theorem isCompact_unionIntervalSet {k : ℕ} (a b : Fin k → ℝ) :
    IsCompact (unionIntervalSet a b) :=
  isCompact_iUnion fun _ ↦ isCompact_Icc

/-- Closedness of `unionIntervalSet a b`. -/
theorem isClosed_unionIntervalSet {k : ℕ} (a b : Fin k → ℝ) :
    IsClosed (unionIntervalSet a b) :=
  (isCompact_unionIntervalSet a b).isClosed

/-- Nonemptiness of `unionIntervalSet a b` when $k \ge 1$ and $a_\ell \le b_\ell$. -/
theorem nonempty_unionIntervalSet {k : ℕ} (hk : 0 < k) {a b : Fin k → ℝ}
    (hab : ∀ l : Fin k, a l ≤ b l) : (unionIntervalSet a b).Nonempty :=
  ⟨a ⟨0, hk⟩, mem_unionIntervalSet_iff.mpr ⟨⟨0, hk⟩, le_rfl, hab ⟨0, hk⟩⟩⟩

/-- Comparison constant $C(k, \mathbf{r}) = 2^{\max \{\sum_{i \in s} r_i : |s| \le k - 1\}}$
governing the restricted vs. unrestricted Chebyshev inequality on $k$ intervals. -/
noncomputable def unionIntervalConst {n : ℕ} (k : ℕ) (r : Fin n → ℝ) : ℝ :=
  (2 : ℝ) ^ (Finset.sup'
    (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ k - 1))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
    (fun s ↦ ∑ i ∈ s, r i))

theorem unionIntervalConst_def {n : ℕ} (k : ℕ) (r : Fin n → ℝ) :
    unionIntervalConst k r =
      (2 : ℝ) ^ (Finset.sup'
        (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ k - 1))
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
        (fun s ↦ ∑ i ∈ s, r i)) := by rfl

/-- When $k - 1 \le n$ and all exponents are nonnegative ($r_i \ge 0$), `unionIntervalConst k r`
agrees with $2^{\max \{ \sum_{i \in s} r_i : |s| = k - 1 \}}$, matching the strictly increasing
$(k - 1)$-tuple formula in the statement. -/
theorem unionIntervalConst_eq_card_eq_of_le {n k : ℕ} (hkn : k - 1 ≤ n) {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, 0 ≤ r i) :
    let S_eq := Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k - 1)
    have hS_ne : S_eq.Nonempty := by
      obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
        (show k - 1 ≤ (Finset.univ : Finset (Fin n)).card by simpa using hkn)
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
    unionIntervalConst k r = (2 : ℝ) ^ (S_eq.sup' hS_ne fun s ↦ ∑ i ∈ s, r i) := by
  intro S_eq hS_ne
  rw [unionIntervalConst_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun s hs ↦ ?_
    have hcard : s.card ≤ k - 1 := (Finset.mem_filter.mp hs).2
    have hrem : k - 1 - s.card ≤ (Finset.univ \ s).card := by
      have huniv : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
      have hsub : s ⊆ Finset.univ := Finset.subset_univ s
      rw [Finset.card_sdiff_of_subset hsub, huniv]
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint s t := Finset.disjoint_left.mpr fun a ha ht ↦
      (Finset.mem_sdiff.mp (ht_sub ht)).2 ha
    have hst_mem : s ∪ t ∈ S_eq := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, ht_card]
      omega
    have hsum_le : ∑ i ∈ s, r i ≤ ∑ i ∈ s ∪ t, r i := by
      rw [Finset.sum_union hdisj]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hr i)
    exact hsum_le.trans (Finset.le_sup' (fun u ↦ ∑ i ∈ u, r i) hst_mem)
  · refine Finset.sup'_le _ _ fun s hs ↦ ?_
    have hmem : s ∈ Finset.univ.filter (fun u : Finset (Fin n) ↦ u.card ≤ k - 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.le⟩
    exact Finset.le_sup' (fun u ↦ ∑ i ∈ u, r i) hmem

/-- Upper bound `unionIntervalConst k (fun _ ↦ 1) ≤ 2 ^ (k - 1)` for unit exponents $r_i = 1$
and arbitrary $k, n \in \mathbb{N}$ (with equality when $k - 1 \le n$). -/
theorem unionIntervalConst_one_le {n k : ℕ} :
    unionIntervalConst k (fun _ : Fin n ↦ (1 : ℝ)) ≤ (2 : ℝ) ^ (k - 1) := by
  rw [unionIntervalConst_def]
  have hsup_le :
      Finset.sup'
        (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card ≤ k - 1))
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
        (fun s ↦ ∑ _i ∈ s, (1 : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) := by
    refine Finset.sup'_le _ _ fun s hs ↦ ?_
    have hcard : s.card ≤ k - 1 := (Finset.mem_filter.mp hs).2
    simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using (Nat.cast_le (α := ℝ)).mpr hcard
  calc
    (2 : ℝ) ^ (Finset.sup' _ _ _) ≤ (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hsup_le
    _ = (2 : ℝ) ^ (k - 1) := Real.rpow_natCast (2 : ℝ) (k - 1)

private lemma upperSemicontinuousOn_indicator_isCompact {E : Set ℝ} (hE : IsClosed E)
    {w : ℝ → ℝ} (hw_usc : UpperSemicontinuousOn w E) (hw_nonneg : ∀ t ∈ E, 0 ≤ w t)
    [DecidablePred (· ∈ E)] :
    UpperSemicontinuous (fun t ↦ if t ∈ E then w t else 0) := by
  intro t₀ c hc
  by_cases ht₀ : t₀ ∈ E
  · have hwt₀ : w t₀ < c := by simpa [ht₀] using hc
    have hev : ∀ᶠ t in 𝓝[E] t₀, w t < c := hw_usc t₀ ht₀ c hwt₀
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with t ht
    by_cases htE : t ∈ E
    · simpa [htE] using ht htE
    · have h0_lt : 0 < c := (hw_nonneg t₀ ht₀).trans_lt hwt₀
      simpa [htE] using h0_lt
  · have h0_lt : 0 < c := by simpa [ht₀] using hc
    filter_upwards [hE.isOpen_compl.mem_nhds ht₀] with t ht_not
    have ht_not' : t ∉ E := ht_not
    simpa [ht_not'] using h0_lt

private lemma monotone_of_adj_lt {k : ℕ} {f : Fin k → ℝ}
    (hstep : ∀ i : ℕ, (hi : i + 1 < k) → f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) :
    Monotone f := by
  have hlt_all : ∀ j i : ℕ, (hij : i < j) → (hj : j < k) →
      f ⟨i, lt_trans hij hj⟩ < f ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _ h _; omega
    | succ m ih =>
      intro i hij hm1
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt' | heq
      · exact (ih i hlt' (Nat.lt_of_succ_lt hm1)).trans (hstep m hm1)
      · subst heq; exact hstep i hm1
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hlt_all j.1 i.1 hlt j.2).le

private lemma weightedSupNorm_union_eq_Icc_ext {k : ℕ} (hk : 0 < k) {a b : Fin k → ℝ}
    (hab_int : ∀ l : Fin k, a l < b l)
    (h_a_mono : Monotone a) (h_b_mono : Monotone b)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ unionIntervalSet a b, 0 ≤ w t) (f : ℝ → ℝ)
    [DecidablePred (· ∈ unionIntervalSet a b)] :
    let A := a ⟨0, hk⟩
    let B := b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    weightedSupNorm (unionIntervalSet a b) w f =
      weightedSupNorm (Set.Icc A B) (fun t ↦ if t ∈ unionIntervalSet a b then w t else 0) f := by
  dsimp only
  let E := unionIntervalSet a b
  let A : ℝ := a ⟨0, hk⟩
  let B : ℝ := b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let wext : ℝ → ℝ := fun t ↦ if t ∈ unionIntervalSet a b then w t else 0
  have hE_ne : E.Nonempty := nonempty_unionIntervalSet hk (fun l ↦ (hab_int l).le)
  have hE_sub : E ⊆ Set.Icc A B := fun t ht ↦ by
    obtain ⟨l, hla, hlb⟩ := mem_unionIntervalSet_iff.mp ht
    exact ⟨(h_a_mono (show (⟨0, hk⟩ : Fin k) ≤ l from Nat.zero_le l.1)).trans hla,
      hlb.trans (h_b_mono (show l ≤ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from
        Nat.le_pred_of_lt l.2))⟩
  have hAB : A < B :=
    (h_a_mono (show (⟨0, hk⟩ : Fin k) ≤ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from
      Nat.zero_le _)).trans_lt (hab_int ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
  have hwext_eq : ∀ t ∈ E, wext t = w t := fun t ht ↦ by
    dsimp only [wext]
    split_ifs with h
    · rfl
    · exact False.elim (h ht)
  have hwext_zero : ∀ t, t ∉ E → wext t = 0 := fun t ht ↦ by
    dsimp only [wext]
    split_ifs with h
    · exact False.elim (ht h)
    · rfl
  have h0_mem : (0 : ℝ) ∈ (fun t ↦ |f t| * wext t) '' Set.Icc A B ∨ E = Set.Icc A B := by
    by_cases hfull : ∀ t ∈ Set.Icc A B, t ∈ E
    · exact Or.inr (Set.Subset.antisymm hE_sub hfull)
    · push Not at hfull
      obtain ⟨t0, ht0_AB, ht0_nE⟩ := hfull
      refine Or.inl ⟨t0, ht0_AB, ?_⟩
      dsimp only; rw [hwext_zero t0 ht0_nE, mul_zero]
  have him_E : ((fun t ↦ |f t| * w t) '' E) ⊆ (fun t ↦ |f t| * wext t) '' Set.Icc A B := by
    rintro _ ⟨t, htE, rfl⟩
    exact ⟨t, hE_sub htE, by dsimp only; rw [hwext_eq t htE]⟩
  have him_AB : ((fun t ↦ |f t| * wext t) '' Set.Icc A B) ⊆
      ((fun t ↦ |f t| * w t) '' E) ∪ {0} := by
    rintro _ ⟨t, _, rfl⟩
    by_cases htE : t ∈ E
    · exact Or.inl ⟨t, htE, by dsimp only; rw [hwext_eq t htE]⟩
    · exact Or.inr (by dsimp only; rw [hwext_zero t htE, mul_zero]; rfl)
  rw [weightedSupNorm_def, weightedSupNorm_def]
  rcases h0_mem with _ | hEq
  · by_cases hbdd : BddAbove ((fun t ↦ |f t| * w t) '' E)
    · refine le_antisymm ?_ ?_
      · have hbdd_AB : BddAbove ((fun t ↦ |f t| * wext t) '' Set.Icc A B) := by
          rcases hbdd with ⟨M, hM⟩
          exact ⟨max M 0, by
            rintro v hv
            rcases him_AB hv with hE' | rfl
            · exact (hM hE').trans (le_max_left M 0)
            · exact le_max_right M 0⟩
        exact csSup_le_csSup hbdd_AB (hE_ne.image _) him_E
      · refine csSup_le ((Set.nonempty_Icc.mpr hAB.le).image _) ?_
        rintro v hv
        rcases him_AB hv with hE' | rfl
        · exact le_csSup hbdd hE'
        · simpa [weightedSupNorm_def] using weightedSupNorm_nonneg (f := f) hE_ne hw_nonneg
    · have hbdd_not_AB : ¬BddAbove ((fun t ↦ |f t| * wext t) '' Set.Icc A B) := fun h ↦
        hbdd (h.mono him_E)
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd_not_AB]
  · congr 1
    ext v
    simp only [Set.mem_image]
    refine exists_congr fun t ↦ ?_
    constructor
    · rintro ⟨htE, rfl⟩
      have htE' : t ∈ E := htE
      exact ⟨hEq ▸ htE', by change |f t| * wext t = |f t| * w t; rw [hwext_eq t htE']⟩
    · rintro ⟨htAB, rfl⟩
      have htE : t ∈ E := hEq.symm ▸ htAB
      exact ⟨htE, by change |f t| * w t = |f t| * wext t; rw [hwext_eq t htE]⟩

private lemma chebyshev_union_of_intervals_of_posCount {n k : ℕ} (hk : 0 < k) {a b : Fin k → ℝ}
    (hab_int : ∀ l : Fin k, a l < b l)
    (hab_gap : ∀ l : Fin k, ∀ hl : l.1 + 1 < k, b l < a ⟨l.1 + 1, hl⟩)
    {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    {w : ℝ → ℝ} (hw_usc : UpperSemicontinuousOn w (unionIntervalSet a b))
    (hw_nonneg : ∀ t ∈ unionIntervalSet a b, 0 ≤ w t)
    [DecidablePred (· ∈ unionIntervalSet a b)]
    (hpos_cnt : 2 * (n : ℕ∞) <
      weightedPosCount (a ⟨0, hk⟩) (b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
        (fun t ↦ if t ∈ unionIntervalSet a b then w t else 0)) :
    restrictedBojanovConst r w (unionIntervalSet a b) ≤
      unionIntervalConst k r * unrestrictedBojanovConst r w (unionIntervalSet a b) := by
  let E := unionIntervalSet a b
  have hE_ne : E.Nonempty := nonempty_unionIntervalSet hk (fun l ↦ (hab_int l).le)
  let A : ℝ := a ⟨0, hk⟩
  let B : ℝ := b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have h_a_mono : Monotone a := monotone_of_adj_lt fun i hi ↦
    (hab_int ⟨i, Nat.lt_of_succ_lt hi⟩).trans (hab_gap ⟨i, Nat.lt_of_succ_lt hi⟩ hi)
  have h_b_mono : Monotone b := monotone_of_adj_lt fun i hi ↦
    (hab_gap ⟨i, Nat.lt_of_succ_lt hi⟩ hi).trans (hab_int ⟨i + 1, hi⟩)
  have hE_sub : E ⊆ Set.Icc A B := fun t ht ↦ by
    obtain ⟨l, hla, hlb⟩ := mem_unionIntervalSet_iff.mp ht
    exact ⟨(h_a_mono (show (⟨0, hk⟩ : Fin k) ≤ l from Nat.zero_le l.1)).trans hla,
      hlb.trans (h_b_mono (show l ≤ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from
        Nat.le_pred_of_lt l.2))⟩
  have hAB : A < B :=
    (h_a_mono (show (⟨0, hk⟩ : Fin k) ≤ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from
      Nat.zero_le _)).trans_lt (hab_int ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
  let wext : ℝ → ℝ := fun t ↦ if t ∈ E then w t else 0
  have hwext_usc : UpperSemicontinuousOn wext (Set.Icc A B) :=
    (upperSemicontinuousOn_indicator_isCompact (isClosed_unionIntervalSet a b)
      hw_usc hw_nonneg).upperSemicontinuousOn (Set.Icc A B)
  have hwext_nonneg : ∀ t ∈ Set.Icc A B, 0 ≤ wext t := fun t _ ↦ by
    dsimp only [wext]
    split_ifs with htE
    · exact hw_nonneg t htE
    · exact le_rfl
  have hnorm_ext : ∀ f : ℝ → ℝ, weightedSupNorm E w f = weightedSupNorm (Set.Icc A B) wext f :=
    fun f ↦ weightedSupNorm_union_eq_Icc_ext hk hab_int h_a_mono h_b_mono hw_nonneg f
  have hC_eq_Icc : unrestrictedBojanovConst r w E = unrestrictedBojanovConst r wext (Set.Icc A B) :=
    by
      rw [unrestrictedBojanovConst_def, unrestrictedBojanovConst_def]
      congr 1
      ext v
      simp only [Set.mem_image, hnorm_ext]
  have hpos_cnt' : 2 * (n : ℕ∞) < weightedPosCount A B wext := hpos_cnt
  obtain ⟨⟨hCR_AB, _⟩, x_star, hx_star_cl, _, hx_star_R, _, _, _, _⟩ :=
    bojanov_more_general hr hAB hwext_usc hwext_nonneg hpos_cnt'
  have hC_val : unrestrictedBojanovConst r w E =
      weightedSupNorm (Set.Icc A B) wext (genAlgPoly r x_star) := by
    rw [hC_eq_Icc, hCR_AB, hx_star_R]
  let w₀ : ℝ → ℝ := fun s ↦ wext (affineMapIcc A B s)
  let J : ℝ → WithBot ℝ := weightField w₀
  have hw₀_usc : UpperSemicontinuousOn w₀ (Set.Icc (0 : ℝ) 1) :=
    hwext_usc.comp (affineMapIcc_continuous A B).continuousOn
      fun _ hs ↦ affineMapIcc_mem_Icc hAB.le hs
  have hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1) :=
    upperSemicontinuousOn_weightField hw₀_usc
  have hJ : IsFieldFunction n J := isFieldFunction_of_upperSemicontinuousOn hJ_usc
    ((weightedPointCount_finitenessSet_eq_weightedPosCount hAB wext).symm ▸ hpos_cnt')
  obtain ⟨_, y_star, hy_reg, hy_open, _, _, hy_min_iff, _⟩ :=
    existsUnique_equioscillation_minimax_maximin isSingularKernel_logKernel
      isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
  obtain ⟨_, hMS_cl, _, _, _⟩ := minimax_eq_maximin_strict isSingularKernel_logKernel
    isStrictlyConcaveKernel_logKernel isStrictlyMonotoneKernel_logKernel hJ hJ_usc hr
  have hy_star_cl : y_star ∈ closedSimplex n := openSimplex_subset_closedSimplex n hy_open
  have hy_min_val : maxIntervalMax logKernel J r y_star =
      minimaxVal logKernel J r (closedSimplex n) :=
    hMS_cl.trans ((hy_min_iff y_star hy_star_cl).mpr rfl).symm |>.symm
  have hx_star_to : toUnitNodes A B x_star = y_star := by
    have hfy_cl : fromUnitNodes A B y_star ∈ closedIntervalSimplex n A B :=
      (mem_closedIntervalSimplex_iff_toUnitNodes hAB).mpr
        (by rw [toUnitNodes_fromUnitNodes hAB]; exact hy_star_cl)
    have hmin_y : maxIntervalMax logKernel J r y_star ≤
        maxIntervalMax logKernel J r (toUnitNodes A B x_star) :=
      ((isMinOn_maxIntervalMax_closedSimplex_iff hy_star_cl).mpr hy_min_val)
        ((mem_closedIntervalSimplex_iff_toUnitNodes hAB).mp hx_star_cl)
    have hmin_x : weightedSupNorm (Set.Icc A B) wext (genAlgPoly r x_star) ≤
        weightedSupNorm (Set.Icc A B) wext (genAlgPoly r (fromUnitNodes A B y_star)) := by
      rw [hx_star_R, restrictedBojanovConst_Icc_eq]
      refine csInf_le ⟨(0 : ℝ), ?_⟩ (Set.mem_image_of_mem _ hfy_cl)
      rintro _ ⟨z, _, rfl⟩
      exact weightedSupNorm_nonneg (Set.nonempty_Icc.mpr hAB.le) hwext_nonneg
    rw [weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hAB hr hwext_usc hwext_nonneg
        hx_star_cl,
      weightedSupNorm_Icc_eq_scale_expWithBot_maxIntervalMax hAB hr hwext_usc hwext_nonneg
        hfy_cl,
      toUnitNodes_fromUnitNodes hAB] at hmin_x
    have hle_wb := expWithBot_strictMono.le_iff_le.mp
      (le_of_mul_le_mul_left hmin_x (scaleFactor_pos hAB r))
    have heq_wb : maxIntervalMax logKernel J r (toUnitNodes A B x_star) =
        maxIntervalMax logKernel J r y_star := le_antisymm hle_wb hmin_y
    exact (hy_min_iff (toUnitNodes A B x_star)
      ((mem_closedIntervalSimplex_iff_toUnitNodes hAB).mp hx_star_cl)).mp
      (heq_wb.trans ((hy_min_iff y_star hy_star_cl).mpr rfl))
  have hx_sub_pos : ∀ j : Fin (n + 1),
      0 < weightedSupNorm (intervalNodeSubinterval A B x_star j) wext (genAlgPoly r x_star) :=
    fun j ↦ by
      rw [weightedSupNorm_subinterval_eq_scale_expWithBot hAB hr hwext_usc hwext_nonneg
        hx_star_cl j, hx_star_to, mul_pos_iff_of_pos_left (scaleFactor_pos hAB r),
        expWithBot_pos_iff]
      exact (mem_regularitySet_iff.mp hy_reg).2 j
  have hx_sub_nonempty_E : ∀ j : Fin (n + 1),
      (intervalNodeSubinterval A B x_star j ∩ E).Nonempty := fun j ↦ by
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hzero : weightedSupNorm (intervalNodeSubinterval A B x_star j) wext
        (genAlgPoly r x_star) = 0 := by
      have him : ((fun t ↦ |genAlgPoly r x_star t| * wext t) ''
          intervalNodeSubinterval A B x_star j) = {0} := by
        have hsub_ne : (intervalNodeSubinterval A B x_star j).Nonempty := by
          rw [intervalNodeSubinterval_eq_image hAB]
          exact (nonempty_nodeInterval_of_mem_closedSimplex
            ((mem_closedIntervalSimplex_iff_toUnitNodes hAB).mp hx_star_cl) j).image _
        refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hsub_ne.image _, ?_⟩
        rintro _ ⟨t, htj, rfl⟩
        have ht_nE : t ∉ E := fun htE ↦ by
          have hmem : t ∈ intervalNodeSubinterval A B x_star j ∩ E := ⟨htj, htE⟩
          rw [hdisj] at hmem
          exact hmem
        simp [wext, ht_nE]
      rw [weightedSupNorm_def, him, csSup_singleton]
    exact (hx_sub_pos j).ne' hzero
  have h_at_most_one_in_gap : ∀ l : Fin k, ∀ hl : l.1 + 1 < k,
      ∀ i₁ i₂ : Fin n,
        b l < x_star i₁ → x_star i₁ < a ⟨l.1 + 1, hl⟩ →
        b l < x_star i₂ → x_star i₂ < a ⟨l.1 + 1, hl⟩ →
        i₁ = i₂ := by
    intro l hl i₁ i₂ hi₁_lo hi₁_hi hi₂_lo hi₂_hi
    by_contra hne
    wlog hlt_idx : i₁ < i₂ generalizing i₁ i₂ with H
    · exact H i₂ i₁ hi₂_lo hi₂_hi hi₁_lo hi₁_hi (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt_idx) (Ne.symm hne))
    have hsub_in_gap : intervalNodeSubinterval A B x_star i₁.succ ⊆
        Set.Ioo (b l) (a ⟨l.1 + 1, hl⟩) := fun t ht ↦ by
      rw [mem_intervalNodeSubinterval_iff] at ht
      have hlo : extIntervalNode A B x_star i₁.succ.castSucc = x_star i₁ :=
        extIntervalNode_succ_castSucc A B x_star i₁
      have hsucc_lt : i₁.1 + 1 ≤ i₂.1 := hlt_idx
      have hhi_le : extIntervalNode A B x_star i₁.succ.succ ≤ x_star i₂ := by
        rcases eq_or_lt_of_le hsucc_lt with h_eq | h_lt
        · have : i₁.succ = i₂.castSucc := Fin.ext h_eq
          rw [this, extIntervalNode_castSucc_succ]
        · have hlt' : i₁.succ ≤ i₂.castSucc := h_lt.le
          have hle_ext : extIntervalNode A B x_star i₁.succ.succ ≤
              extIntervalNode A B x_star i₂.castSucc.succ := by
            have hmono : Monotone (extIntervalNode A B x_star) := by
              intro u v huv
              rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
              · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
                · exact le_rfl
                · rcases Fin.eq_castSucc_or_eq_last v' with ⟨iv, rfl⟩ | rfl
                  · simp [(closedIntervalSimplex.mem_Icc hx_star_cl iv).1]
                  · simp [hAB.le]
              · rcases Fin.eq_castSucc_or_eq_last u' with ⟨iu, rfl⟩ | rfl
                · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
                  · exact False.elim (Nat.not_lt_zero _ huv)
                  · rcases Fin.eq_castSucc_or_eq_last v' with ⟨iv, rfl⟩ | rfl
                    · simp only [extIntervalNode_castSucc_succ]
                      exact (closedIntervalSimplex.monotone hx_star_cl)
                        (Fin.succ_le_succ_iff.mp huv)
                    · simp [(closedIntervalSimplex.mem_Icc hx_star_cl iu).2]
                · have hv_last : v = Fin.last (n + 1) :=
                    le_antisymm (Fin.le_last v) (by simpa [Fin.succ_last] using huv)
                  subst hv_last
                  exact le_rfl
            exact hmono (Fin.succ_le_succ_iff.mpr hlt')
          simpa [extIntervalNode_castSucc_succ] using hle_ext
      exact ⟨hi₁_lo.trans_le (hlo ▸ ht.1), (ht.2.trans hhi_le).trans_lt hi₂_hi⟩
    obtain ⟨t, ht_sub, ht_E⟩ := hx_sub_nonempty_E i₁.succ
    have ht_gap := hsub_in_gap ht_sub
    obtain ⟨m, hm_lo, hm_hi⟩ := mem_unionIntervalSet_iff.mp ht_E
    rcases le_or_gt m.1 l.1 with hml | hlm
    · have hbm : b m ≤ b l := h_b_mono hml
      linarith [ht_gap.1, hm_hi]
    · have hal : a ⟨l.1 + 1, hl⟩ ≤ a m := h_a_mono (show (⟨l.1 + 1, hl⟩ : Fin k) ≤ m from hlm)
      linarith [ht_gap.2, hm_lo]
  have hx_not_E_gap : ∀ i : Fin n, x_star i ∉ E →
      ∃ l : Fin k, ∃ hl : l.1 + 1 < k, b l < x_star i ∧ x_star i < a ⟨l.1 + 1, hl⟩ :=
    fun i hi_nE ↦ by
      have hi_AB := closedIntervalSimplex.mem_Icc hx_star_cl i
      have hi_ex : ∀ m : ℕ, (hm : m < k) → x_star i < a ⟨m, hm⟩ →
          ∃ l : Fin k, ∃ hl : l.1 + 1 < k, b l < x_star i ∧ x_star i < a ⟨l.1 + 1, hl⟩ := by
        intro m
        induction m with
        | zero =>
          intro hm hlt
          exact absurd (hi_AB.1.trans_lt hlt) (lt_irrefl _)
        | succ m' ih =>
          intro hm hlt
          have hm' : m' < k := Nat.lt_of_succ_lt hm
          by_cases hbm' : b ⟨m', hm'⟩ < x_star i
          · exact ⟨⟨m', hm'⟩, hm, hbm', hlt⟩
          · push Not at hbm'
            have ham' : x_star i < a ⟨m', hm'⟩ := by
              by_contra hnot
              push Not at hnot
              exact hi_nE (mem_unionIntervalSet_iff.mpr ⟨⟨m', hm'⟩, hnot, hbm'⟩)
            exact ih hm' ham'
      have hnot_last : x_star i < a ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∨
          a ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ≤ x_star i := lt_or_ge _ _
      rcases hnot_last with hlt | hge
      · exact hi_ex (k - 1) (Nat.sub_lt hk zero_lt_one) hlt
      · exact absurd (mem_unionIntervalSet_iff.mpr
          ⟨⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, hge, hi_AB.2⟩) hi_nE
  let S_gap : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x_star i ∉ E)
  have hS_gap_card : S_gap.card ≤ k - 1 := by
    have ex_l : ∀ i ∈ S_gap, ∃ l : Fin (k - 1),
        b ⟨l.1, Nat.lt_trans l.2 (Nat.sub_lt hk zero_lt_one)⟩ < x_star i ∧
          x_star i < a ⟨l.1 + 1, Nat.add_lt_of_lt_sub l.2⟩ := fun i hi ↦ by
      obtain ⟨l, hl, hlo, hhi⟩ := hx_not_E_gap i (Finset.mem_filter.mp hi).2
      exact ⟨⟨l.1, Nat.lt_sub_of_add_lt hl⟩, hlo, hhi⟩
    choose φ hφ_lo hφ_hi using fun i : {i : Fin n // i ∈ S_gap} ↦ ex_l i.1 i.2
    have hφ_inj : Function.Injective φ := fun i₁ i₂ heq ↦ by
      have hl1 := Nat.lt_trans (φ i₁).2 (Nat.sub_lt hk zero_lt_one)
      have hhl1 := Nat.add_lt_of_lt_sub (φ i₁).2
      have h2_lo := hφ_lo i₂
      have h2_hi := hφ_hi i₂
      rw [← heq] at h2_lo h2_hi
      exact Subtype.ext (h_at_most_one_in_gap ⟨(φ i₁).1, hl1⟩ hhl1 i₁.1 i₂.1
        (hφ_lo i₁) (hφ_hi i₁) h2_lo h2_hi)
    calc
      S_gap.card = Fintype.card {i : Fin n // i ∈ S_gap} := (Fintype.card_coe S_gap).symm
      _ ≤ Fintype.card (Fin (k - 1)) := Fintype.card_le_of_injective φ hφ_inj
      _ = k - 1 := Fintype.card_fin (k - 1)
  let x_proj : Fin n → ℝ := fun i ↦
    if hi : x_star i ∈ E then x_star i
    else
      let l := Classical.choose (hx_not_E_gap i hi)
      let hl := Classical.choose (Classical.choose_spec (hx_not_E_gap i hi))
      if x_star i - b l ≤ a ⟨l.1 + 1, hl⟩ - x_star i then b l else a ⟨l.1 + 1, hl⟩
  have hx_proj_mem : ∀ i : Fin n, x_proj i ∈ E := fun i ↦ by
    dsimp only [x_proj]
    split_ifs with hi hd
    · exact hi
    · exact mem_unionIntervalSet_iff.mpr ⟨_, (hab_int _).le, le_rfl⟩
    · exact mem_unionIntervalSet_iff.mpr ⟨_, le_rfl, (hab_int _).le⟩
  have hx_proj_between : ∀ i : Fin n, (hi : x_star i ∉ E) →
      let l := Classical.choose (hx_not_E_gap i hi)
      let hl := Classical.choose (Classical.choose_spec (hx_not_E_gap i hi))
      b l ≤ x_proj i ∧ x_proj i ≤ a ⟨l.1 + 1, hl⟩ ∧
        |x_proj i - x_star i| ≤ (a ⟨l.1 + 1, hl⟩ - b l) / 2 := fun i hi ↦ by
    dsimp only
    set l := Classical.choose (hx_not_E_gap i hi)
    set hl := Classical.choose (Classical.choose_spec (hx_not_E_gap i hi))
    have hspec := Classical.choose_spec (Classical.choose_spec (hx_not_E_gap i hi))
    have hxproj_def : x_proj i =
        if x_star i - b l ≤ a ⟨l.1 + 1, hl⟩ - x_star i then b l else a ⟨l.1 + 1, hl⟩ := by
      simp only [x_proj, hi, ↓reduceDIte]
      rfl
    rw [hxproj_def]
    split_ifs with hd
    · refine ⟨le_rfl, (hab_gap l hl).le, ?_⟩
      rw [abs_of_neg (by linarith [hspec.1])]
      linarith
    · refine ⟨(hab_gap l hl).le, le_rfl, ?_⟩
      rw [abs_of_pos (by linarith [hspec.2])]
      linarith
  have hx_proj_mono : Monotone x_proj := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_cases hi : x_star i ∈ E <;> by_cases hj : x_star j ∈ E
      · have hxi : x_proj i = x_star i := by
          dsimp only [x_proj]; split_ifs; rfl
        have hxj : x_proj j = x_star j := by
          dsimp only [x_proj]; split_ifs; rfl
        rw [hxi, hxj]
        exact (closedIntervalSimplex.monotone hx_star_cl) hij
      · have hxi : x_proj i = x_star i := by
          dsimp only [x_proj]; split_ifs; rfl
        rw [hxi]
        have hjb := hx_proj_between j hj
        set lj := Classical.choose (hx_not_E_gap j hj)
        set hlj := Classical.choose (Classical.choose_spec (hx_not_E_gap j hj))
        have hj_spec := Classical.choose_spec (Classical.choose_spec (hx_not_E_gap j hj))
        have hxi_le_xj : x_star i ≤ x_star j := (closedIntervalSimplex.monotone hx_star_cl) hij
        obtain ⟨mi, hmi_lo, hmi_hi⟩ := mem_unionIntervalSet_iff.mp hi
        have hmi_le_lj : mi.1 ≤ lj.1 := by
          by_contra hgt
          push Not at hgt
          have halj : a ⟨lj.1 + 1, hlj⟩ ≤ a mi :=
            h_a_mono (show (⟨lj.1 + 1, hlj⟩ : Fin k) ≤ mi from hgt)
          linarith [hj_spec.2, hmi_lo, hxi_le_xj]
        exact hmi_hi.trans ((h_b_mono hmi_le_lj).trans hjb.1)
      · have hxj : x_proj j = x_star j := by
          dsimp only [x_proj]; split_ifs; rfl
        rw [hxj]
        have hib := hx_proj_between i hi
        set li := Classical.choose (hx_not_E_gap i hi)
        set hli := Classical.choose (Classical.choose_spec (hx_not_E_gap i hi))
        have hi_spec := Classical.choose_spec (Classical.choose_spec (hx_not_E_gap i hi))
        have hxi_le_xj : x_star i ≤ x_star j := (closedIntervalSimplex.monotone hx_star_cl) hij
        obtain ⟨mj, hmj_lo, hmj_hi⟩ := mem_unionIntervalSet_iff.mp hj
        have hli1_le_mj : li.1 + 1 ≤ mj.1 := by
          by_contra hlt_mj
          push Not at hlt_mj
          have hbmj : b mj ≤ b li := h_b_mono (Nat.lt_succ_iff.mp hlt_mj)
          linarith [hi_spec.1, hmj_hi, hxi_le_xj]
        exact hib.2.1.trans ((h_a_mono hli1_le_mj).trans hmj_lo)
      · have hib := hx_proj_between i hi
        have hjb := hx_proj_between j hj
        set li := Classical.choose (hx_not_E_gap i hi)
        set hli := Classical.choose (Classical.choose_spec (hx_not_E_gap i hi))
        have hi_spec := Classical.choose_spec (Classical.choose_spec (hx_not_E_gap i hi))
        set lj := Classical.choose (hx_not_E_gap j hj)
        set hlj := Classical.choose (Classical.choose_spec (hx_not_E_gap j hj))
        have hj_spec := Classical.choose_spec (Classical.choose_spec (hx_not_E_gap j hj))
        have hli_lt_lj : li.1 < lj.1 := by
          by_contra hge_l
          push Not at hge_l
          rcases eq_or_lt_of_le hge_l with heq_l | hgt_l
          · have hli_eq : li = lj := Fin.ext heq_l.symm
            have hj_lo' : b li < x_star j := by
              have h1 := hj_spec.1
              have h1' : b lj < x_star j := h1
              exact (congrArg (fun l ↦ b l < x_star j) hli_eq).mpr h1'
            have hj_hi' : x_star j < a ⟨li.1 + 1, hli⟩ := by
              have h2 := hj_spec.2
              have heq_idx : (⟨lj.1 + 1, hlj⟩ : Fin k) = ⟨li.1 + 1, hli⟩ := by
                ext; exact congrArg (· + 1) heq_l
              exact (congrArg (fun idx ↦ x_star j < a idx) heq_idx).mp h2
            have hij_eq := h_at_most_one_in_gap li hli i j hi_spec.1 hi_spec.2 hj_lo' hj_hi'
            exact hlt.ne hij_eq
          · have hle_ba : a ⟨lj.1 + 1, hlj⟩ ≤ b li :=
              (h_a_mono (show (⟨lj.1 + 1, hlj⟩ : Fin k) ≤ li from hgt_l)).trans (hab_int li).le
            have hxi_le_xj : x_star i ≤ x_star j :=
              (closedIntervalSimplex.monotone hx_star_cl) hij
            linarith [hi_spec.1, hj_spec.2]
        have ha_le_b : a ⟨li.1 + 1, hli⟩ ≤ b lj :=
          (h_a_mono (show (⟨li.1 + 1, hli⟩ : Fin k) ≤ lj from hli_lt_lj)).trans (hab_int lj).le
        exact hib.2.1.trans (ha_le_b.trans hjb.1)
  have hfactor_le : ∀ i : Fin n, ∀ t ∈ E,
      |t - x_proj i| ^ (r i) ≤ (if x_star i ∈ E then 1 else (2 : ℝ) ^ (r i)) *
        |t - x_star i| ^ (r i) := fun i t htE ↦ by
    by_cases hi : x_star i ∈ E
    · have hxi : x_proj i = x_star i := by
        dsimp only [x_proj]; split_ifs; rfl
      split_ifs
      rw [one_mul, hxi]
    · split_ifs
      have hib := hx_proj_between i hi
      set li := Classical.choose (hx_not_E_gap i hi)
      set hli := Classical.choose (Classical.choose_spec (hx_not_E_gap i hi))
      have hi_spec := Classical.choose_spec (Classical.choose_spec (hx_not_E_gap i hi))
      have hgap_t : |x_proj i - x_star i| ≤ |t - x_star i| := by
        obtain ⟨m, hm_lo, hm_hi⟩ := mem_unionIntervalSet_iff.mp htE
        rcases le_or_gt m.1 li.1 with hmli | hlim
        · have hbm : b m ≤ b li := h_b_mono hmli
          have ht_le : t ≤ b li := hm_hi.trans hbm
          have h_dist_le : x_star i - b li ≤ |t - x_star i| := by
            rw [abs_of_neg (by linarith [hi_spec.1, ht_le])]
            linarith
          by_cases hmid : x_star i - b li ≤ a ⟨li.1 + 1, hli⟩ - x_star i
          · have hxb : x_proj i = b li := by
              simp only [x_proj, hi, ↓reduceDIte]
              split_ifs with hle
              · rfl
              · exact False.elim (hle hmid)
            rw [hxb, abs_of_neg (by linarith [hi_spec.1])]
            simpa [neg_sub] using h_dist_le
          · push Not at hmid
            have h_mid_le : (a ⟨li.1 + 1, hli⟩ - b li) / 2 ≤ |t - x_star i| := by
              have hlen : (a ⟨li.1 + 1, hli⟩ - b li) / 2 < x_star i - b li := by linarith
              exact hlen.le.trans h_dist_le
            exact hib.2.2.trans h_mid_le
        · have hal : a ⟨li.1 + 1, hli⟩ ≤ a m :=
            h_a_mono (show (⟨li.1 + 1, hli⟩ : Fin k) ≤ m from hlim)
          have ht_ge : a ⟨li.1 + 1, hli⟩ ≤ t := hal.trans hm_lo
          have h_dist_le : a ⟨li.1 + 1, hli⟩ - x_star i ≤ |t - x_star i| := by
            rw [abs_of_pos (by linarith [hi_spec.2, ht_ge])]
            linarith
          by_cases hmid : x_star i - b li ≤ a ⟨li.1 + 1, hli⟩ - x_star i
          · have h_mid_le : (a ⟨li.1 + 1, hli⟩ - b li) / 2 ≤ |t - x_star i| := by
              have hlen : (a ⟨li.1 + 1, hli⟩ - b li) / 2 ≤ a ⟨li.1 + 1, hli⟩ - x_star i := by
                linarith
              exact hlen.trans h_dist_le
            exact hib.2.2.trans h_mid_le
          · push Not at hmid
            have hxa : x_proj i = a ⟨li.1 + 1, hli⟩ := by
              simp only [x_proj, hi, ↓reduceDIte]
              split_ifs with hle
              · exact False.elim ((not_le_of_gt hmid) hle)
              · rfl
            rw [hxa, abs_of_pos (by linarith [hi_spec.2])]
            exact h_dist_le
      have htri : |t - x_proj i| ≤ 2 * |t - x_star i| := by
        calc
          |t - x_proj i| = |(t - x_star i) - (x_proj i - x_star i)| := by ring_nf
          _ ≤ |t - x_star i| + |x_proj i - x_star i| := abs_sub _ _
          _ ≤ |t - x_star i| + |t - x_star i| := add_le_add_right hgap_t _
          _ = 2 * |t - x_star i| := by ring
      calc
        |t - x_proj i| ^ (r i) ≤ (2 * |t - x_star i|) ^ (r i) :=
          Real.rpow_le_rpow (abs_nonneg _) htri (hr i).le
        _ = (2 : ℝ) ^ (r i) * |t - x_star i| ^ (r i) :=
          Real.mul_rpow zero_le_two (abs_nonneg _)
  have hpoly_le : ∀ t ∈ E,
      genAlgPoly r x_proj t ≤ unionIntervalConst k r * genAlgPoly r x_star t := fun t htE ↦ by
    have hprod_le : genAlgPoly r x_proj t ≤
        (∏ i ∈ S_gap, (2 : ℝ) ^ (r i)) * genAlgPoly r x_star t := by
      rw [genAlgPoly_def, genAlgPoly_def]
      have h1 : ∏ i : Fin n, |t - x_proj i| ^ (r i) ≤
          ∏ i : Fin n, ((if x_star i ∈ E then (1 : ℝ) else (2 : ℝ) ^ (r i)) *
            |t - x_star i| ^ (r i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (fun i _ ↦ hfactor_le i t htE)
      have h2 : ∏ i : Fin n, (if x_star i ∈ E then (1 : ℝ) else (2 : ℝ) ^ (r i)) =
          ∏ i ∈ S_gap, (2 : ℝ) ^ (r i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ x_star i ∈ E)]
        have h_in : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ x_star i ∈ E),
            (if x_star i ∈ E then (1 : ℝ) else (2 : ℝ) ^ (r i)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        have h_out : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬x_star i ∈ E),
            (if x_star i ∈ E then (1 : ℝ) else (2 : ℝ) ^ (r i)) =
            ∏ i ∈ S_gap, (2 : ℝ) ^ (r i) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        rw [h_in, one_mul, h_out]
      calc
        ∏ i : Fin n, |t - x_proj i| ^ (r i)
          ≤ ∏ i : Fin n, ((if x_star i ∈ E then (1 : ℝ) else (2 : ℝ) ^ (r i)) *
              |t - x_star i| ^ (r i)) := h1
        _ = (∏ i : Fin n, (if x_star i ∈ E then (1 : ℝ) else (2 : ℝ) ^ (r i))) *
              (∏ i : Fin n, |t - x_star i| ^ (r i)) := Finset.prod_mul_distrib
        _ = (∏ i ∈ S_gap, (2 : ℝ) ^ (r i)) * ∏ i : Fin n, |t - x_star i| ^ (r i) := by rw [h2]
    have hpow_le : ∏ i ∈ S_gap, (2 : ℝ) ^ (r i) ≤ unionIntervalConst k r := by
      have hsum_pow : (2 : ℝ) ^ (∑ i ∈ S_gap, r i) = ∏ i ∈ S_gap, (2 : ℝ) ^ (r i) := by
        induction S_gap using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Real.rpow_add zero_lt_two, ih,
            Finset.prod_insert ha]
      rw [← hsum_pow, unionIntervalConst_def]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      exact Finset.le_sup' (fun s : Finset (Fin n) ↦ ∑ i ∈ s, r i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S_gap, hS_gap_card⟩)
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hpow_le (genAlgPoly_nonneg r x_star t))
  have hnorm_proj_le : weightedSupNorm E w (genAlgPoly r x_proj) ≤
      unionIntervalConst k r * weightedSupNorm E w (genAlgPoly r x_star) := by
    have hbdd_star := bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
      (continuous_genAlgPoly (fun i ↦ (hr i).le) x_star).continuousOn hw_usc hw_nonneg
    rw [weightedSupNorm_def]
    refine csSup_le (hE_ne.image _) ?_
    rintro _ ⟨t, htE, rfl⟩
    dsimp only
    rw [abs_of_nonneg (genAlgPoly_nonneg _ _ _)]
    have h1 : genAlgPoly r x_proj t * w t ≤
        (unionIntervalConst k r * genAlgPoly r x_star t) * w t :=
      mul_le_mul_of_nonneg_right (hpoly_le t htE) (hw_nonneg t htE)
    have h2 : (unionIntervalConst k r * genAlgPoly r x_star t) * w t =
        unionIntervalConst k r * (|genAlgPoly r x_star t| * w t) := by
      rw [abs_of_nonneg (genAlgPoly_nonneg _ _ _), mul_assoc]
    have hC_nonneg : 0 ≤ unionIntervalConst k r := Real.rpow_nonneg zero_le_two _
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (le_weightedSupNorm htE hbdd_star) hC_nonneg)
  have hR_le_proj : restrictedBojanovConst r w E ≤
      weightedSupNorm E w (genAlgPoly r x_proj) := by
    rw [restrictedBojanovConst_def]
    refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ ⟨hx_proj_mem, hx_proj_mono⟩)
    rintro _ ⟨y, _, rfl⟩
    exact weightedSupNorm_nonneg hE_ne hw_nonneg
  have hstar_norm : weightedSupNorm E w (genAlgPoly r x_star) = unrestrictedBojanovConst r w E := by
    rw [hC_val, hnorm_ext]
  exact hR_le_proj.trans (hnorm_proj_le.trans_eq (by rw [hstar_norm]))

/-- **Comparison of Chebyshev Constants on a Union of $k$ Intervals**:
for $k \ge 1$, ordered disjoint compact intervals $a_0 < b_0 < a_1 < b_1 < \dots < a_{k-1} <
b_{k-1}$, $E = \bigcup_{\ell=0}^{k-1} [a_\ell, b_\ell]$, positive exponents $r_i > 0$, and an
upper semicontinuous nonnegative weight $w \ge 0$ on $E$,
$$C_{\mathbf{r}}^w(E) \le R_{\mathbf{r}}^w(E) \le C(k, \mathbf{r})\, C_{\mathbf{r}}^w(E),$$
where $C(k, \mathbf{r}) = 2^{\max\{\sum_{i \in s} r_i : |s| \le k - 1\}}$
(`Papers.arxiv_2112_10169.unionIntervalConst k r`). -/
theorem chebyshev_union_of_intervals {n k : ℕ} (hk : 0 < k) {a b : Fin k → ℝ}
    (hab_int : ∀ l : Fin k, a l < b l)
    (hab_gap : ∀ l : Fin k, ∀ hl : l.1 + 1 < k, b l < a ⟨l.1 + 1, hl⟩)
    {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    {w : ℝ → ℝ} (hw_usc : UpperSemicontinuousOn w (unionIntervalSet a b))
    (hw_nonneg : ∀ t ∈ unionIntervalSet a b, 0 ≤ w t) :
    unrestrictedBojanovConst r w (unionIntervalSet a b) ≤
      restrictedBojanovConst r w (unionIntervalSet a b) ∧
    restrictedBojanovConst r w (unionIntervalSet a b) ≤
      unionIntervalConst k r * unrestrictedBojanovConst r w (unionIntervalSet a b) := by
  classical
  set E := unionIntervalSet a b
  have hE_ne : E.Nonempty := nonempty_unionIntervalSet hk (fun l ↦ (hab_int l).le)
  refine ⟨unrestricted_le_restricted_of_nonempty hE_ne hw_nonneg, ?_⟩
  let A : ℝ := a ⟨0, hk⟩
  let B : ℝ := b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have h_a_mono : Monotone a := monotone_of_adj_lt fun i hi ↦
    (hab_int ⟨i, Nat.lt_of_succ_lt hi⟩).trans (hab_gap ⟨i, Nat.lt_of_succ_lt hi⟩ hi)
  have h_b_mono : Monotone b := monotone_of_adj_lt fun i hi ↦
    (hab_gap ⟨i, Nat.lt_of_succ_lt hi⟩ hi).trans (hab_int ⟨i + 1, hi⟩)
  have hAB : A < B :=
    (h_a_mono (show (⟨0, hk⟩ : Fin k) ≤ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from
      Nat.zero_le _)).trans_lt (hab_int ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
  let c : Fin (n + 1) → ℝ := fun j ↦
    a ⟨0, hk⟩ + (b ⟨0, hk⟩ - a ⟨0, hk⟩) * (((j.1 : ℝ) + 1) / ((n : ℝ) + 2))
  have hc_strictMono : StrictMono c := fun j₁ j₂ hj ↦ by
    have hpos : 0 < b ⟨0, hk⟩ - a ⟨0, hk⟩ := sub_pos.mpr (hab_int ⟨0, hk⟩)
    have hfrac : ((j₁.1 : ℝ) + 1) / ((n : ℝ) + 2) < ((j₂.1 : ℝ) + 1) / ((n : ℝ) + 2) := by
      gcongr
      exact_mod_cast hj
    dsimp only [c]
    linarith [mul_lt_mul_of_pos_left hfrac hpos]
  have hc_mem_Ioo0 : ∀ j : Fin (n + 1), c j ∈ Set.Ioo (a ⟨0, hk⟩) (b ⟨0, hk⟩) := fun j ↦ by
    have hpos : 0 < b ⟨0, hk⟩ - a ⟨0, hk⟩ := sub_pos.mpr (hab_int ⟨0, hk⟩)
    have hf_pos : 0 < ((j.1 : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
    have hf_lt : ((j.1 : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have hj_lt : (j.1 : ℝ) < n + 1 := by exact_mod_cast j.2
      linarith
    dsimp only [c]
    exact ⟨by linarith [mul_pos hpos hf_pos],
      by linarith [mul_lt_of_lt_one_right hpos hf_lt]⟩
  have hc_mem_E : ∀ j : Fin (n + 1), c j ∈ E := fun j ↦
    mem_unionIntervalSet_iff.mpr ⟨⟨0, hk⟩, (hc_mem_Ioo0 j).1.le, (hc_mem_Ioo0 j).2.le⟩
  have hc_mem_IooAB : ∀ j : Fin (n + 1), c j ∈ Set.Ioo A B := fun j ↦ by
    have hb0_le_B : b ⟨0, hk⟩ ≤ B :=
      h_b_mono (show (⟨0, hk⟩ : Fin k) ≤ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ from Nat.zero_le _)
    exact ⟨(hc_mem_Ioo0 j).1, (hc_mem_Ioo0 j).2.trans_le hb0_le_B⟩
  have hC_pos : 0 < unionIntervalConst k r := Real.rpow_pos_of_pos zero_lt_two _
  have h_forall_z : ∀ z : Fin n → ℂ, Monotone (fun j ↦ (z j).re) →
      restrictedBojanovConst r w E ≤
        unionIntervalConst k r * weightedSupNorm E w (complexGenAlgPoly r z) := fun z hz_mono ↦ by
    by_contra hlt_bad
    push Not at hlt_bad
    set M_z : ℝ :=
      weightedSupNorm E (fun _ ↦ (1 : ℝ)) (complexGenAlgPoly r z) + 1
    have hM_z_pos : 0 < M_z := by
      have h0 := weightedSupNorm_nonneg (f := complexGenAlgPoly r z) hE_ne (fun _ _ ↦ zero_le_one)
      linarith
    set diff : ℝ := restrictedBojanovConst r w E -
      unionIntervalConst k r * weightedSupNorm E w (complexGenAlgPoly r z)
    have hdiff_pos : 0 < diff := sub_pos.mpr hlt_bad
    set δ : ℝ := diff / (2 * unionIntervalConst k r * M_z)
    have hδ_pos : 0 < δ := div_pos hdiff_pos (by positivity)
    let w_δ : ℝ → ℝ := fun t ↦ w t + (if t ∈ Set.range c then δ else 0)
    have hw_δ_usc : UpperSemicontinuousOn w_δ E := by
      have h_ind_usc : UpperSemicontinuous (fun t : ℝ ↦ if t ∈ Set.range c then δ else 0) := by
        intro t₀ u hu
        by_cases ht₀ : t₀ ∈ Set.range c
        · have hδu : δ < u := by simpa [ht₀] using hu
          filter_upwards with t
          split_ifs
          · exact hδu
          · exact hδ_pos.trans hδu
        · have h0u : 0 < u := by simpa [ht₀] using hu
          have hclosed : IsClosed (Set.range c) := (Set.finite_range c).isClosed
          filter_upwards [hclosed.isOpen_compl.mem_nhds ht₀] with t ht_not
          have ht_not' : t ∉ Set.range c := ht_not
          simp [ht_not', h0u]
      exact hw_usc.add (h_ind_usc.upperSemicontinuousOn E)
    have hw_δ_nonneg : ∀ t ∈ E, 0 ≤ w_δ t := fun t htE ↦ by
      dsimp only [w_δ]
      have h0 : 0 ≤ (if t ∈ Set.range c then δ else 0) := by
        split_ifs <;> linarith [hδ_pos]
      exact add_nonneg (hw_nonneg t htE) h0
    have hpos_cnt_δ : 2 * (n : ℕ∞) <
        weightedPosCount A B (fun t ↦ if t ∈ E then w_δ t else 0) := by
      have hsub_range : Set.range c ⊆
          {t ∈ Set.Ioo A B | 0 < (if t ∈ E then w_δ t else 0)} := by
        rintro _ ⟨j, rfl⟩
        have hcj_E : c j ∈ E := hc_mem_E j
        have hwδ_pos : 0 < w_δ (c j) := by
          have h1 : 0 ≤ w (c j) := hw_nonneg _ hcj_E
          have h2 : (if c j ∈ Set.range c then δ else 0) = δ := by
            split_ifs with hmem
            · rfl
            · exact False.elim (hmem ⟨j, rfl⟩)
          dsimp only [w_δ]
          linarith
        exact ⟨hc_mem_IooAB j, by simpa [hcj_E] using hwδ_pos⟩
      have hcard_range : (Set.range c).encard = ((n + 1 : ℕ) : ℕ∞) := by
        rw [hc_strictMono.injective.encard_range, ENat.card_eq_coe_fintype_card,
          Fintype.card_fin]
      have h_encard_ge : ((n + 1 : ℕ) : ℕ∞) ≤
          Set.encard {t ∈ Set.Ioo A B | 0 < (if t ∈ E then w_δ t else 0)} :=
        hcard_range ▸ Set.encard_mono hsub_range
      rw [weightedPosCount_def]
      have h2_le : 2 * ((n + 1 : ℕ) : ℕ∞) ≤
          2 * Set.encard {t ∈ Set.Ioo A B | 0 < (if t ∈ E then w_δ t else 0)} :=
        mul_le_mul_of_nonneg_left h_encard_ge (by decide)
      have hlt_2n : 2 * (n : ℕ∞) < 2 * ((n + 1 : ℕ) : ℕ∞) := by
        have hnat : 2 * n < 2 * (n + 1) := by omega
        exact_mod_cast hnat
      exact hlt_2n.trans_le (h2_le.trans le_add_self)
    have hδ_ineq := chebyshev_union_of_intervals_of_posCount hk hab_int hab_gap hr hw_δ_usc
      hw_δ_nonneg hpos_cnt_δ
    have hR_le_Rδ : restrictedBojanovConst r w E ≤ restrictedBojanovConst r w_δ E := by
      have hw_le_wδ : ∀ t ∈ E, w t ≤ w_δ t := fun t _ ↦ by
        dsimp only [w_δ]
        have h0 : 0 ≤ (if t ∈ Set.range c then δ else 0) := by
          split_ifs <;> linarith [hδ_pos]
        linarith
      rw [restrictedBojanovConst_def, restrictedBojanovConst_def]
      refine le_csInf ⟨weightedSupNorm E w_δ (genAlgPoly r (fun _ ↦ a ⟨0, hk⟩)),
          fun _ ↦ a ⟨0, hk⟩, ⟨fun _ ↦ mem_unionIntervalSet_iff.mpr ⟨⟨0, hk⟩, le_rfl,
            (hab_int ⟨0, hk⟩).le⟩, monotone_const⟩, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hnorm_le : weightedSupNorm E w (genAlgPoly r x) ≤
          weightedSupNorm E w_δ (genAlgPoly r x) := by
        have hbdd_δ := bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
          (continuous_genAlgPoly (fun i ↦ (hr i).le) x).continuousOn hw_δ_usc hw_δ_nonneg
        rw [weightedSupNorm_def]
        refine csSup_le (hE_ne.image _) ?_
        rintro _ ⟨t, htE, rfl⟩
        have hpt : |genAlgPoly r x t| * w t ≤ |genAlgPoly r x t| * w_δ t :=
          mul_le_mul_of_nonneg_left (hw_le_wδ t htE) (abs_nonneg _)
        exact hpt.trans (le_weightedSupNorm htE hbdd_δ)
      refine le_trans (csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hx)) hnorm_le
      rintro _ ⟨y, _, rfl⟩
      exact weightedSupNorm_nonneg hE_ne hw_nonneg
    have hCδ_le_z : unrestrictedBojanovConst r w_δ E ≤
        weightedSupNorm E w (complexGenAlgPoly r z) + δ * M_z := by
      have hnorm_z_δ : weightedSupNorm E w_δ (complexGenAlgPoly r z) ≤
          weightedSupNorm E w (complexGenAlgPoly r z) + δ * M_z := by
        have hbdd_z := bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
          (continuous_complexGenAlgPoly (fun i ↦ (hr i).le) z).continuousOn hw_usc hw_nonneg
        have hbdd_z1 := bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
          (continuous_complexGenAlgPoly (fun i ↦ (hr i).le) z).continuousOn
          continuousOn_const.upperSemicontinuousOn (fun _ _ ↦ zero_le_one)
        rw [weightedSupNorm_def]
        refine csSup_le (hE_ne.image _) ?_
        rintro _ ⟨t, htE, rfl⟩
        dsimp only
        have h_ind_le : (if t ∈ Set.range c then δ else 0) ≤ δ := by
          split_ifs <;> linarith [hδ_pos]
        have h_pt1 : |complexGenAlgPoly r z t| * 1 ≤ M_z := by
          have h1 := le_weightedSupNorm (w := fun _ ↦ (1 : ℝ)) (f := complexGenAlgPoly r z)
            htE hbdd_z1
          linarith
        have h_pt_w := le_weightedSupNorm (w := w) (f := complexGenAlgPoly r z) htE hbdd_z
        calc
          |complexGenAlgPoly r z t| * w_δ t
            = |complexGenAlgPoly r z t| * w t +
                |complexGenAlgPoly r z t| * (if t ∈ Set.range c then δ else 0) := by
              dsimp only [w_δ]; ring
          _ ≤ weightedSupNorm E w (complexGenAlgPoly r z) +
                (|complexGenAlgPoly r z t| * 1) * δ := by
              refine add_le_add h_pt_w ?_
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left h_ind_le (abs_nonneg _)
          _ ≤ weightedSupNorm E w (complexGenAlgPoly r z) + M_z * δ :=
              add_le_add_right (mul_le_mul_of_nonneg_right h_pt1 hδ_pos.le) _
          _ = weightedSupNorm E w (complexGenAlgPoly r z) + δ * M_z := by ring
      have hC_le_pt : unrestrictedBojanovConst r w_δ E ≤
          weightedSupNorm E w_δ (complexGenAlgPoly r z) := by
        rw [unrestrictedBojanovConst_def]
        refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hz_mono)
        rintro _ ⟨z', _, rfl⟩
        exact weightedSupNorm_nonneg hE_ne hw_δ_nonneg
      exact hC_le_pt.trans hnorm_z_δ
    have h_comb : restrictedBojanovConst r w E ≤
        unionIntervalConst k r * (weightedSupNorm E w (complexGenAlgPoly r z) + δ * M_z) :=
      hR_le_Rδ.trans (hδ_ineq.trans (mul_le_mul_of_nonneg_left hCδ_le_z hC_pos.le))
    have h_δ_eq : unionIntervalConst k r * (δ * M_z) = diff / 2 := by
      dsimp only [δ]
      have hC_ne : unionIntervalConst k r ≠ 0 := hC_pos.ne'
      have hM_ne : M_z ≠ 0 := hM_z_pos.ne'
      field_simp
    linarith [h_comb, h_δ_eq]
  rw [unrestrictedBojanovConst_def]
  have hunres_ne : ({z : Fin n → ℂ | Monotone (fun j ↦ (z j).re)}).Nonempty :=
    ⟨fun _ ↦ 0, monotone_const⟩
  have hdiv_le : restrictedBojanovConst r w E / unionIntervalConst k r ≤
      sInf ((fun z ↦ weightedSupNorm E w (complexGenAlgPoly r z)) ''
        {z : Fin n → ℂ | Monotone (fun j ↦ (z j).re)}) := by
    refine le_csInf (hunres_ne.image _) ?_
    rintro _ ⟨z, hz_mono, rfl⟩
    rw [div_le_iff₀' hC_pos]
    exact h_forall_z z hz_mono
  exact (div_le_iff₀' hC_pos).mp hdiv_le

/-- For unordered root tuples $\mathbf{x} \in E^n$ on $E = \bigcup_{\ell=0}^{k-1} [a_\ell, b_\ell]$,
the weighted GAP infimum is bounded above by `restrictedBojanovConst r w E` and hence by
`unionIntervalConst k r * unrestrictedBojanovConst r w E`. -/
theorem unordered_restricted_le_unionIntervalConst_mul {n k : ℕ} (hk : 0 < k) {a b : Fin k → ℝ}
    (hab_int : ∀ l : Fin k, a l < b l)
    (hab_gap : ∀ l : Fin k, ∀ hl : l.1 + 1 < k, b l < a ⟨l.1 + 1, hl⟩)
    {r : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i)
    {w : ℝ → ℝ} (hw_usc : UpperSemicontinuousOn w (unionIntervalSet a b))
    (hw_nonneg : ∀ t ∈ unionIntervalSet a b, 0 ≤ w t) :
    sInf ((fun x : Fin n → ℝ ↦ weightedSupNorm (unionIntervalSet a b) w (genAlgPoly r x)) ''
      {x | ∀ j, x j ∈ unionIntervalSet a b}) ≤
      unionIntervalConst k r * unrestrictedBojanovConst r w (unionIntervalSet a b) := by
  set E := unionIntervalSet a b
  obtain ⟨e₀, he₀⟩ := nonempty_unionIntervalSet hk fun l ↦ (hab_int l).le
  have hle : sInf ((fun x : Fin n → ℝ ↦ weightedSupNorm E w (genAlgPoly r x)) ''
      {x | ∀ j, x j ∈ E}) ≤ restrictedBojanovConst r w E := by
    rw [restrictedBojanovConst_def]
    refine csInf_le_csInf ⟨0, ?_⟩
      (Set.Nonempty.image _ ⟨fun _ ↦ e₀, fun _ ↦ he₀, monotone_const⟩)
      (Set.image_mono fun _ hx ↦ hx.1)
    rintro _ ⟨_, _, rfl⟩
    exact weightedSupNorm_nonneg ⟨e₀, he₀⟩ hw_nonneg
  exact hle.trans (chebyshev_union_of_intervals hk hab_int hab_gap hr hw_usc hw_nonneg).2

/-- **Unit-Exponent Comparison of Chebyshev Constants on $k$ Intervals**:
for $k \ge 1$, ordered disjoint compact intervals $a_0 < b_0 < \dots < a_{k-1} < b_{k-1}$,
$E = \bigcup_{\ell=0}^{k-1} [a_\ell, b_\ell]$, and any upper semicontinuous weight $w \ge 0$ on $E$,
$$C_{\mathbf{1}}^w(E) \le R_{\mathbf{1}}^w(E) \le 2^{k-1} C_{\mathbf{1}}^w(E),$$
independently of the polynomial degree $n \in \mathbb{N}$. -/
theorem chebyshev_union_of_intervals_monic {n k : ℕ} (hk : 0 < k) {a b : Fin k → ℝ}
    (hab_int : ∀ l : Fin k, a l < b l)
    (hab_gap : ∀ l : Fin k, ∀ hl : l.1 + 1 < k, b l < a ⟨l.1 + 1, hl⟩)
    {w : ℝ → ℝ} (hw_usc : UpperSemicontinuousOn w (unionIntervalSet a b))
    (hw_nonneg : ∀ t ∈ unionIntervalSet a b, 0 ≤ w t) :
    unrestrictedBojanovConst (fun _ : Fin n ↦ (1 : ℝ)) w (unionIntervalSet a b) ≤
      restrictedBojanovConst (fun _ : Fin n ↦ (1 : ℝ)) w (unionIntervalSet a b) ∧
    restrictedBojanovConst (fun _ : Fin n ↦ (1 : ℝ)) w (unionIntervalSet a b) ≤
      (2 : ℝ) ^ (k - 1) *
        unrestrictedBojanovConst (fun _ : Fin n ↦ (1 : ℝ)) w (unionIntervalSet a b) := by
  have h := chebyshev_union_of_intervals hk hab_int hab_gap (r := fun _ : Fin n ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) hw_usc hw_nonneg
  refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right unionIntervalConst_one_le ?_)⟩
  rw [unrestrictedBojanovConst_def]
  refine le_csInf ⟨weightedSupNorm (unionIntervalSet a b) w
    (complexGenAlgPoly (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ 0)), fun _ ↦ 0, monotone_const, rfl⟩
    ?_
  rintro _ ⟨z, _, rfl⟩
  exact weightedSupNorm_nonneg (nonempty_unionIntervalSet hk fun l ↦ (hab_int l).le) hw_nonneg

/-- **Counterexample to the Empty-Index Formula when $k - 1 > n$**:
for $k = 3$, $n = 1$, $\mathbf{r} = (1)$, $E = [0, 1] \cup [2, 3] \cup [9, 10]$, and $w \equiv 1$:
- $C_{\mathbf{r}}^w(E) = 5$ (attained by $z_0 = 5$);
- $R_{\mathbf{r}}^w(E) = 7$ (attained by $x_0 = 3$);
- the set of strictly increasing $(k - 1)$-tuples in $\mathrm{Fin}\, 1$ is empty, so both
  empty-supremum conventions $2^{-\infty} = 0$ and $2^0 = 1$ give $7 \le 0$ or $7 \le 5$, which
  are false, whereas `unionIntervalConst 3 (fun _ ↦ 1) = 2` gives $7 \le 2 \cdot 5 = 10$. -/
theorem twotype_chebyshev_empty_index_counterexample :
    let a : Fin 3 → ℝ := ![0, 2, 9]
    let b : Fin 3 → ℝ := ![1, 3, 10]
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ := fun _ ↦ 1
    let E := unionIntervalSet a b
    (∀ l : Fin 3, a l < b l) ∧
    (∀ l : Fin 3, ∀ hl : l.1 + 1 < 3, b l < a ⟨l.1 + 1, hl⟩) ∧
    UpperSemicontinuousOn w E ∧
    (∀ t ∈ E, 0 ≤ w t) ∧
    IsEmpty {f : Fin (3 - 1) → Fin 1 // StrictMono f} ∧
    unrestrictedBojanovConst r w E = 5 ∧
    restrictedBojanovConst r w E = 7 ∧
    (1 : ℝ) * unrestrictedBojanovConst r w E < restrictedBojanovConst r w E ∧
    unionIntervalConst 3 r = 2 ∧
    restrictedBojanovConst r w E ≤ unionIntervalConst 3 r * unrestrictedBojanovConst r w E := by
  intro a b r w E
  have hab_int : ∀ l : Fin 3, a l < b l := by
    intro l; fin_cases l <;> norm_num [a, b]
  have hab_gap : ∀ l : Fin 3, ∀ hl : l.1 + 1 < 3, b l < a ⟨l.1 + 1, hl⟩ := by
    intro l hl
    fin_cases l
    · norm_num [a, b]
    · norm_num [a, b]
    · simp at hl
  have h0_mem : (0 : ℝ) ∈ E := mem_unionIntervalSet_iff.mpr ⟨0, by norm_num [a, b]⟩
  have h3_mem : (3 : ℝ) ∈ E := mem_unionIntervalSet_iff.mpr ⟨1, by norm_num [a, b]⟩
  have h10_mem : (10 : ℝ) ∈ E := mem_unionIntervalSet_iff.mpr ⟨2, by norm_num [a, b]⟩
  have hnorm_ge : ∀ z : Fin 1 → ℂ,
      max ‖((0 : ℝ) : ℂ) - z 0‖ ‖((10 : ℝ) : ℂ) - z 0‖ ≤
        weightedSupNorm E w (complexGenAlgPoly r z) := fun z ↦ by
    have hbdd := bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
      (continuous_complexGenAlgPoly (fun _ ↦ zero_le_one) z).continuousOn
      continuousOn_const.upperSemicontinuousOn (fun _ _ ↦ zero_le_one)
    have h0 := le_weightedSupNorm h0_mem hbdd
    have h10 := le_weightedSupNorm h10_mem hbdd
    simp only [complexGenAlgPoly_apply, Fin.prod_univ_one, Real.rpow_one,
      abs_of_nonneg (norm_nonneg _), mul_one] at h0 h10
    exact max_le h0 h10
  have hfive_le : ∀ z : Fin 1 → ℂ, 5 ≤ weightedSupNorm E w (complexGenAlgPoly r z) := fun z ↦ by
    have htri : (10 : ℝ) ≤ ‖((0 : ℝ) : ℂ) - z 0‖ + ‖((10 : ℝ) : ℂ) - z 0‖ := by
      have h10_norm : (10 : ℝ) = ‖((10 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)‖ := by norm_num
      have hsplit : ((10 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) =
          (((10 : ℝ) : ℂ) - z 0) + -(((0 : ℝ) : ℂ) - z 0) := by ring
      calc
        (10 : ℝ) = ‖((10 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)‖ := h10_norm
        _ = ‖(((10 : ℝ) : ℂ) - z 0) + -(((0 : ℝ) : ℂ) - z 0)‖ := by rw [hsplit]
        _ ≤ ‖((10 : ℝ) : ℂ) - z 0‖ + ‖-(((0 : ℝ) : ℂ) - z 0)‖ := norm_add_le _ _
        _ = ‖((0 : ℝ) : ℂ) - z 0‖ + ‖((10 : ℝ) : ℂ) - z 0‖ := by rw [norm_neg, add_comm]
    have hmax := hnorm_ge z
    linarith [le_max_left ‖((0 : ℝ) : ℂ) - z 0‖ ‖((10 : ℝ) : ℂ) - z 0‖,
      le_max_right ‖((0 : ℝ) : ℂ) - z 0‖ ‖((10 : ℝ) : ℂ) - z 0‖]
  have hnorm_five : weightedSupNorm E w (complexGenAlgPoly r (fun _ ↦ (5 : ℂ))) = 5 := by
    rw [weightedSupNorm_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨5, 0, h0_mem, by norm_num [complexGenAlgPoly_apply, r, w]⟩ ?_
      rintro _ ⟨t, htE, rfl⟩
      simp only [complexGenAlgPoly_apply, Fin.prod_univ_one, r, Real.rpow_one,
        abs_of_nonneg (norm_nonneg _), w, mul_one]
      have hle10 : ‖(t : ℂ) - (5 : ℂ)‖ = |t - 5| := by
        rw [← Complex.ofReal_ofNat 5, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hle10]
      obtain ⟨l, hla, hlb⟩ := mem_unionIntervalSet_iff.mp htE
      fin_cases l <;>
        · dsimp [a, b] at hla hlb
          rw [abs_le]; constructor <;> linarith
    · exact le_csSup (bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
        (continuous_complexGenAlgPoly (fun _ ↦ zero_le_one) (fun _ ↦ 5)).continuousOn
        continuousOn_const.upperSemicontinuousOn (fun _ _ ↦ zero_le_one))
        ⟨0, h0_mem, by norm_num [complexGenAlgPoly_apply, r, w]⟩
  have hC_eq : unrestrictedBojanovConst r w E = 5 := by
    rw [unrestrictedBojanovConst_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨5, ?_⟩ ⟨fun _ ↦ (5 : ℂ), monotone_const, hnorm_five⟩
      rintro _ ⟨z, _, rfl⟩; exact hfive_le z
    · refine le_csInf ⟨5, fun _ ↦ (5 : ℂ), monotone_const, hnorm_five⟩ ?_
      rintro _ ⟨z, _, rfl⟩; exact hfive_le z
  have hseven_le : ∀ x : Fin 1 → ℝ, x 0 ∈ E →
      7 ≤ weightedSupNorm E w (genAlgPoly r x) := fun x hxE ↦ by
    have hbdd := bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
      (continuous_genAlgPoly (fun _ ↦ zero_le_one) x).continuousOn
      continuousOn_const.upperSemicontinuousOn (fun _ _ ↦ zero_le_one)
    have h0 := le_weightedSupNorm h0_mem hbdd
    have h10 := le_weightedSupNorm h10_mem hbdd
    simp only [genAlgPoly_apply, Fin.prod_univ_one, Real.rpow_one, abs_abs, mul_one] at h0 h10
    obtain ⟨l, hla, hlb⟩ := mem_unionIntervalSet_iff.mp hxE
    fin_cases l
    · dsimp [a, b] at hla hlb
      have h_ge : 9 ≤ |10 - x 0| := by rw [abs_of_pos (by linarith)]; linarith
      linarith
    · dsimp [a, b] at hla hlb
      have h_ge : 7 ≤ |10 - x 0| := by rw [abs_of_pos (by linarith)]; linarith
      linarith
    · dsimp [a, b] at hla hlb
      have h_ge : 9 ≤ |0 - x 0| := by rw [abs_of_neg (by linarith)]; linarith
      linarith
  have hnorm_seven : weightedSupNorm E w (genAlgPoly r (fun _ ↦ 3)) = 7 := by
    rw [weightedSupNorm_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨7, 10, h10_mem, by norm_num [genAlgPoly_apply, r, w]⟩ ?_
      rintro _ ⟨t, htE, rfl⟩
      simp only [genAlgPoly_apply, Fin.prod_univ_one, r, Real.rpow_one, abs_abs, w, mul_one]
      obtain ⟨l, hla, hlb⟩ := mem_unionIntervalSet_iff.mp htE
      fin_cases l <;>
        · dsimp [a, b] at hla hlb
          rw [abs_le]; constructor <;> linarith
    · exact le_csSup (bddAbove_weightedSupNorm_image (isCompact_unionIntervalSet a b)
        (continuous_genAlgPoly (fun _ ↦ zero_le_one) (fun _ ↦ 3)).continuousOn
        continuousOn_const.upperSemicontinuousOn (fun _ _ ↦ zero_le_one))
        ⟨10, h10_mem, by norm_num [genAlgPoly_apply, r, w]⟩
  have hR_eq : restrictedBojanovConst r w E = 7 := by
    rw [restrictedBojanovConst_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨7, ?_⟩ ⟨fun _ ↦ 3, ⟨fun _ ↦ h3_mem, monotone_const⟩, hnorm_seven⟩
      rintro _ ⟨x, hx, rfl⟩; exact hseven_le x (hx.1 0)
    · refine le_csInf ⟨7, fun _ ↦ 3, ⟨fun _ ↦ h3_mem, monotone_const⟩, hnorm_seven⟩ ?_
      rintro _ ⟨x, hx, rfl⟩; exact hseven_le x (hx.1 0)
  have hC_const : unionIntervalConst 3 r = 2 := by
    rw [unionIntervalConst_def]
    have hsup_eq : Finset.sup'
        (Finset.univ.filter (fun s : Finset (Fin 1) ↦ s.card ≤ 3 - 1))
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
        (fun s ↦ ∑ i ∈ s, r i) = 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun s _ ↦ ?_
        have hs : s.card ≤ 1 := by simpa using Finset.card_le_univ s
        simpa [r, Finset.sum_const, nsmul_eq_mul, mul_one] using (Nat.cast_le (α := ℝ)).mpr hs
      · exact (by simp [r] : (1 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 1)), r i).trans
          (Finset.le_sup' (fun s ↦ ∑ i ∈ s, r i)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩))
    rw [hsup_eq]
    norm_num
  have h_empty : IsEmpty {f : Fin (3 - 1) → Fin 1 // StrictMono f} := ⟨fun ⟨f, hf⟩ ↦ by
    have hlt := hf (show (0 : Fin 2) < 1 by decide)
    omega⟩
  refine ⟨hab_int, hab_gap, continuousOn_const.upperSemicontinuousOn, fun _ _ ↦ zero_le_one,
    h_empty, hC_eq, hR_eq, ?_, hC_const, ?_⟩
  · rw [hC_eq, hR_eq]; norm_num
  · rw [hC_eq, hR_eq, hC_const]; norm_num

end Papers.arxiv_2112_10169
