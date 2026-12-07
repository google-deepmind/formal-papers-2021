module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3,
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Chain
public import Papers.arxiv_2107_11706.WellSpacedRow
import Mathlib.Order.Interval.Finset.Nat

/-!
# Extremal Well-Spaced Row Sequences and Set-Level Star-Elimination

This module develops the extremal well-spaced row sequences and set-level star-elimination
machinery of Section 2 ("Well-spaced rows and star-elimination") of Benson-Tilsen, Brock, Faunce,
Kumar, Stein, and Zelinsky, *Total Difference Chromatic Numbers of Regular Infinite Graphs*
(`arXiv:2107.11706v3`), under standard Lean axioms:

1. **Extremal well-spaced row sequences**: `minWellSpacedMax` (`E(n)`, OEIS A005047),
   `minWellSpacedRows`, `distinctMinWellSpacedCount` (`D(n)`), `minElemMinWellSpaced` (`Mi₁(n)`),
   `maxMinElemMinWellSpaced` (`Mi₂(n)`), and `minWellSpacedDiff` (`J(n)`), with `E(n) < E(n + 1)`,
   comparison inequalities, and exact values of `E(n), D(n), Mi₁(n), Mi₂(n)` for `n ≤ 7` and
   `J(n)` for `n ≤ 6`.
2. **Set-level star-elimination**: `IsStarAcceptable`, `IsStarVulnerable`, pair-filtering
   certificates (`isStarVulnerable_of_pair_filter`, `isStarVulnerableCert`),
   `IsStarEliminationSeq` with invariant propagation (`IsStarEliminationSeq.subset_getLast`), and
   concrete certificates for `(k, n) ∈ {(3, 6), (4, 7), (5, 9), (6, 11), (4, 8)}`.

## Main declarations

* `minWellSpacedMax`, `minWellSpacedRows`, `distinctMinWellSpacedCount`, `minElemMinWellSpaced`,
  `maxMinElemMinWellSpaced`, `minWellSpacedDiff`, `strictMono_minWellSpacedMax`,
  `minWellSpacedRows_zero`–`minWellSpacedRows_seven`.
* `IsStarAcceptable`, `IsStarVulnerable`, `isStarVulnerable_of_pair_filter`,
  `IsStarEliminationSeq`, `starEliminationScan`, `starEliminationScanCert`.

## Source correspondence

* Section 2, lines 229–279: `minWellSpacedMax`, `minWellSpacedRows`, `distinctMinWellSpacedCount`,
  `minElemMinWellSpaced`, `maxMinElemMinWellSpaced`, `minWellSpacedDiff`, and exact evaluations
  (`E, D, Mi₁, Mi₂` for `n ≤ 7`; `J` for `n ≤ 6`).
* Section 2, lines 418–426 (with Section 3–4 certificates): `IsStarAcceptable`,
  `IsStarVulnerable`, `IsStarEliminationSeq`, `isStarEliminationSeq_three_six_step`,
  `exists_starEliminationSeq_three_six`, `exists_starEliminationSeq_four_seven`,
  `isStarEliminationSeq_five_nine_step`, `exists_starEliminationSeq_six_eleven`,
  `isStarEliminationSeq_four_eight_partial`.

## Formalization Notes

* **Star-elimination ambient set and terminal cardinality (lines 418–426)**: In clause (3) of the
  star-elimination sequence definition (line 424), `k`-star-vulnerability of `j ∈ S_{i-1} \ S_i`
  is evaluated relative to `S_{i-1}`, and excluding `j` from `j`-acceptable neighbor sets matches
  lines 364 & 368. Concluding that no `k`-regular `n`-total-difference labeling exists (line 426)
  additionally requires `|S_m| ≤ k` (line 370), as witnessed at `k = 4, n = 8` by
  `isStarEliminationSeq_four_eight_partial` (terminal cardinality `7 > 4`).
-/

public section

namespace Papers.arxiv_2107_11706

/-! ### 1. Extremal well-spaced row sequences `E(n)`, `D(n)`, `Mi₁(n)`, `Mi₂(n)`, `J(n)` -/

/-- Equivalence between bounded `n`-element well-spaced rows and `powersetCard` filtering. -/
theorem exists_wellSpacedFinset_card_le_iff_powersetCard {n M : ℕ} :
    (∃ R ∈ (Finset.Icc 1 M).powersetCard n, IsWellSpacedFinset R) ↔
      ∃ R : Finset ℕ, IsWellSpacedFinset R ∧ R.card = n ∧ ∀ x ∈ R, x ≤ M := by
  refine ⟨fun ⟨R, hmem, hR⟩ ↦ ?_, fun ⟨R, hR, hcard, hle⟩ ↦ ?_⟩
  · rw [Finset.mem_powersetCard] at hmem
    exact ⟨R, hR, hmem.2, fun x hx ↦ (Finset.mem_Icc.mp (hmem.1 hx)).2⟩
  · exact ⟨R, Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨hR.one_le hx, hle x hx⟩, hcard⟩, hR⟩

/-- Decidability of whether `{1, ..., M}` contains an `n`-element well-spaced row. -/
local instance instDecidablePredExistsWellSpacedFinset (n : ℕ) :
    DecidablePred (fun M ↦ ∃ R : Finset ℕ, IsWellSpacedFinset R ∧ R.card = n ∧ ∀ x ∈ R, x ≤ M) :=
  fun _ ↦ decidable_of_iff _ exists_wellSpacedFinset_card_le_iff_powersetCard

/-- Existence witness bounding the minimal `n`-element well-spaced row maximum by `OS(n)`. -/
theorem exists_wellSpacedFinset_bounded (n : ℕ) :
    ∃ M : ℕ, ∃ R : Finset ℕ, IsWellSpacedFinset R ∧ R.card = n ∧ ∀ x ∈ R, x ≤ M :=
  ⟨greedyWellSpacedMax n, greedyWellSpacedFinset n, greedyWellSpacedFinset_isWellSpacedFinset n,
    card_greedyWellSpacedFinset n, fun _ hx ↦ le_greedyWellSpacedMax_of_mem hx⟩

/-- `E(n)` (OEIS A005047): least maximum bound among `n`-element well-spaced rows (`0` at `0`). -/
def minWellSpacedMax (n : ℕ) : ℕ := Nat.find (exists_wellSpacedFinset_bounded n)
theorem minWellSpacedMax_def (n : ℕ) :
    minWellSpacedMax n = Nat.find (exists_wellSpacedFinset_bounded n) := by rw [minWellSpacedMax]

/-- There exists an `n`-element well-spaced row bounded above by `minWellSpacedMax n`. -/
theorem exists_isWellSpacedFinset_card_eq_minWellSpacedMax (n : ℕ) :
    ∃ R : Finset ℕ, IsWellSpacedFinset R ∧ R.card = n ∧ ∀ x ∈ R, x ≤ minWellSpacedMax n := by
  rw [minWellSpacedMax_def]; exact Nat.find_spec (exists_wellSpacedFinset_bounded n)

/-- `minWellSpacedMax n ≤ M` iff `{1, ..., M}` contains an `n`-element well-spaced row. -/
theorem minWellSpacedMax_le_iff {n M : ℕ} :
    minWellSpacedMax n ≤ M ↔
      ∃ R : Finset ℕ, IsWellSpacedFinset R ∧ R.card = n ∧ ∀ x ∈ R, x ≤ M := by
  refine ⟨fun hle ↦ ?_, fun hEx ↦ ?_⟩
  · obtain ⟨R, hR, hc, hmax⟩ := exists_isWellSpacedFinset_card_eq_minWellSpacedMax n
    exact ⟨R, hR, hc, fun x hx ↦ (hmax x hx).trans hle⟩
  · rw [minWellSpacedMax_def]; exact Nat.find_min' (exists_wellSpacedFinset_bounded n) hEx

/-- Any finite well-spaced row `R` bounded by `M` satisfies `minWellSpacedMax R.card ≤ M`. -/
theorem minWellSpacedMax_le_of_isWellSpacedFinset {R : Finset ℕ} (hR : IsWellSpacedFinset R)
    {M : ℕ} (hM : ∀ x ∈ R, x ≤ M) : minWellSpacedMax R.card ≤ M :=
  minWellSpacedMax_le_iff.mpr ⟨R, hR, rfl, hM⟩

/-- For every `n : ℕ`, `E(n) ≤ OS(n)`. -/
theorem minWellSpacedMax_le_greedyWellSpacedMax (n : ℕ) :
    minWellSpacedMax n ≤ greedyWellSpacedMax n :=
  minWellSpacedMax_le_iff.mpr
    ⟨greedyWellSpacedFinset n, greedyWellSpacedFinset_isWellSpacedFinset n,
      card_greedyWellSpacedFinset n, fun _ hx ↦ le_greedyWellSpacedMax_of_mem hx⟩

/-- For every `n : ℕ`, `minWellSpacedMax n ≤ 3 ^ Nat.clog 2 n`. -/
theorem minWellSpacedMax_le_three_pow_clog (n : ℕ) : minWellSpacedMax n ≤ 3 ^ Nat.clog 2 n :=
  (minWellSpacedMax_le_greedyWellSpacedMax n).trans (greedyWellSpacedMax_le_three_pow_clog n)

/-- The finite family of all minimal `n`-element well-spaced rows in `{1, ..., E(n)}`. -/
def minWellSpacedRows (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (minWellSpacedMax n)).powersetCard n).filter IsWellSpacedFinset
theorem minWellSpacedRows_def (n : ℕ) :
    minWellSpacedRows n =
      ((Finset.Icc 1 (minWellSpacedMax n)).powersetCard n).filter IsWellSpacedFinset := by
  rw [minWellSpacedRows]
@[simp, grind =]
theorem mem_minWellSpacedRows {n : ℕ} {R : Finset ℕ} :
    R ∈ minWellSpacedRows n ↔
      IsWellSpacedFinset R ∧ R.card = n ∧ ∀ x ∈ R, x ≤ minWellSpacedMax n := by
  rw [minWellSpacedRows_def, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨hsub, hcard⟩, hR⟩ ↦ ⟨hR, hcard, fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2⟩,
    fun ⟨hR, hcard, hle⟩ ↦ ⟨⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨hR.one_le hx, hle x hx⟩, hcard⟩, hR⟩⟩

/-- For every `n : ℕ`, `minWellSpacedRows n` is nonempty. -/
theorem minWellSpacedRows_nonempty (n : ℕ) : (minWellSpacedRows n).Nonempty :=
  let ⟨R, hR⟩ := exists_isWellSpacedFinset_card_eq_minWellSpacedMax n
  ⟨R, mem_minWellSpacedRows.mpr hR⟩

/-- Every nonempty minimal `n`-element well-spaced row has maximum `minWellSpacedMax n`. -/
theorem max'_eq_minWellSpacedMax_of_mem_minWellSpacedRows {n : ℕ} {R : Finset ℕ}
    (hR : R ∈ minWellSpacedRows n) (hne : R.Nonempty) : R.max' hne = minWellSpacedMax n := by
  obtain ⟨hwsr, hcard, hle⟩ := mem_minWellSpacedRows.mp hR
  refine le_antisymm (hle _ (Finset.max'_mem R hne)) ?_
  rw [← hcard]; exact minWellSpacedMax_le_of_isWellSpacedFinset hwsr (Finset.le_max' R)

/-- For `1 ≤ n`, every `R ∈ minWellSpacedRows n` contains `minWellSpacedMax n`. -/
theorem minWellSpacedMax_mem_of_mem_minWellSpacedRows {n : ℕ} (hn : 1 ≤ n) {R : Finset ℕ}
    (hR : R ∈ minWellSpacedRows n) : minWellSpacedMax n ∈ R := by
  have hne : R.Nonempty := Finset.card_pos.mp (by rw [(mem_minWellSpacedRows.mp hR).2.1]; omega)
  rw [← max'_eq_minWellSpacedMax_of_mem_minWellSpacedRows hR hne]; exact Finset.max'_mem R hne

/-- An `(n + 1)`-element well-spaced row `R` bounded by `E(n) + 1` contains `E(n) + 1` and
erasing `E(n) + 1` yields a member of `minWellSpacedRows n`. -/
theorem mem_and_erase_mem_minWellSpacedRows {n : ℕ} {R : Finset ℕ} (hR : IsWellSpacedFinset R)
    (hc : R.card = n + 1) (hle : ∀ x ∈ R, x ≤ minWellSpacedMax n + 1) :
    minWellSpacedMax n + 1 ∈ R ∧ R.erase (minWellSpacedMax n + 1) ∈ minWellSpacedRows n := by
  have hne : R.Nonempty := Finset.card_pos.mp (by omega)
  let m := R.max' hne
  have hm_mem : m ∈ R := Finset.max'_mem R hne
  have hm1 := hR.one_le hm_mem; have hm_le := hle m hm_mem
  have hS_wsr : IsWellSpacedFinset (R.erase m) := hR.mono (Finset.erase_subset m R)
  have hS_card : (R.erase m).card = n := by
    rw [Finset.card_erase_of_mem hm_mem, hc, Nat.add_sub_cancel]
  have hS_le : ∀ x ∈ R.erase m, x ≤ m - 1 := fun x hx ↦ by
    have hne_m := (Finset.mem_erase.mp hx).1
    have hx_le := Finset.le_max' R x (Finset.mem_erase.mp hx).2; omega
  have hm_ge : minWellSpacedMax n ≤ m - 1 :=
    hS_card ▸ minWellSpacedMax_le_of_isWellSpacedFinset hS_wsr hS_le
  have hm_eq : m = minWellSpacedMax n + 1 := by omega
  refine ⟨hm_eq ▸ hm_mem, mem_minWellSpacedRows.mpr ⟨hm_eq ▸ hS_wsr, hm_eq ▸ hS_card, ?_⟩⟩
  intro x hx; have hx' := hS_le x (hm_eq.symm ▸ hx); omega

/-- `E(n) < E(n + 1)` for every `n : ℕ`. -/
theorem minWellSpacedMax_lt_succ (n : ℕ) : minWellSpacedMax n < minWellSpacedMax (n + 1) := by
  by_contra! hle
  obtain ⟨R, hR⟩ := minWellSpacedRows_nonempty (n + 1)
  obtain ⟨hwsr, hcard, hmax⟩ := mem_minWellSpacedRows.mp hR
  have hmem := (mem_and_erase_mem_minWellSpacedRows hwsr hcard
    (fun x hx ↦ (hmax x hx).trans (by omega))).1
  have hlt := (hmax _ hmem).trans hle; omega

/-- `minWellSpacedMax` is strictly increasing. -/
theorem strictMono_minWellSpacedMax : StrictMono minWellSpacedMax :=
  strictMono_nat_of_lt_succ minWellSpacedMax_lt_succ

/-- `D(n)`: the number of distinct minimal well-spaced rows of cardinality `n`. -/
def distinctMinWellSpacedCount (n : ℕ) : ℕ := (minWellSpacedRows n).card
theorem distinctMinWellSpacedCount_def (n : ℕ) :
    distinctMinWellSpacedCount n = (minWellSpacedRows n).card := by
  rw [distinctMinWellSpacedCount]
@[simp, grind =]
theorem card_minWellSpacedRows (n : ℕ) :
    (minWellSpacedRows n).card = distinctMinWellSpacedCount n := by
  rw [distinctMinWellSpacedCount]

/-- For every `n : ℕ`, `1 ≤ D(n)`. -/
theorem one_le_distinctMinWellSpacedCount (n : ℕ) : 1 ≤ distinctMinWellSpacedCount n := by
  rw [distinctMinWellSpacedCount_def]; exact Finset.card_pos.mpr (minWellSpacedRows_nonempty n)

/-- `Mi₁(n)`: minimum element across all minimal `n`-element well-spaced rows (`0` at `n = 0`). -/
def minElemMinWellSpaced (n : ℕ) : ℕ :=
  if h : ((minWellSpacedRows n).biUnion id).Nonempty then
    ((minWellSpacedRows n).biUnion id).min' h
  else 0
theorem minElemMinWellSpaced_def (n : ℕ) :
    minElemMinWellSpaced n =
      if h : ((minWellSpacedRows n).biUnion id).Nonempty then
        ((minWellSpacedRows n).biUnion id).min' h
      else 0 := by rw [minElemMinWellSpaced]

/-- `Mi₂(n)`: maximum over `R ∈ minWellSpacedRows n` of `R.min'` (`0` at `n = 0`). -/
def maxMinElemMinWellSpaced (n : ℕ) : ℕ :=
  (minWellSpacedRows n).sup (fun R ↦ if hR : R.Nonempty then R.min' hR else 0)
theorem maxMinElemMinWellSpaced_def (n : ℕ) :
    maxMinElemMinWellSpaced n =
      (minWellSpacedRows n).sup (fun R ↦ if hR : R.Nonempty then R.min' hR else 0) := by
  rw [maxMinElemMinWellSpaced]

/-- `J(n) = E(n + 1) - E(n)`: the first difference of `minWellSpacedMax`. -/
def minWellSpacedDiff (n : ℕ) : ℕ := minWellSpacedMax (n + 1) - minWellSpacedMax n
theorem minWellSpacedDiff_def :
    minWellSpacedDiff = fun n ↦ minWellSpacedMax (n + 1) - minWellSpacedMax n := by
  ext n; rw [minWellSpacedDiff]
@[simp, grind =]
theorem minWellSpacedDiff_apply (n : ℕ) :
    minWellSpacedDiff n = minWellSpacedMax (n + 1) - minWellSpacedMax n := by
  rw [minWellSpacedDiff]

/-- Every step `J(n)` is at least `1`. -/
theorem one_le_minWellSpacedDiff (n : ℕ) : 1 ≤ minWellSpacedDiff n := by
  have h := minWellSpacedMax_lt_succ n; rw [minWellSpacedDiff_apply]; omega

private lemma biUnion_minWellSpacedRows_nonempty {n : ℕ} (hn : 1 ≤ n) :
    ((minWellSpacedRows n).biUnion id).Nonempty := by
  obtain ⟨R, hR⟩ := minWellSpacedRows_nonempty n
  obtain ⟨x, hx⟩ : R.Nonempty :=
    Finset.card_pos.mp (by rw [(mem_minWellSpacedRows.mp hR).2.1]; omega)
  exact ⟨x, Finset.mem_biUnion.mpr ⟨R, hR, hx⟩⟩

/-- For `1 ≤ n`, `minElemMinWellSpaced n` belongs to some minimal `n`-element well-spaced row. -/
theorem exists_mem_minWellSpacedRows_minElem_mem {n : ℕ} (hn : 1 ≤ n) :
    ∃ R ∈ minWellSpacedRows n, minElemMinWellSpaced n ∈ R := by
  have hU := biUnion_minWellSpacedRows_nonempty hn
  have hmem : minElemMinWellSpaced n ∈ (minWellSpacedRows n).biUnion id := by
    rw [minElemMinWellSpaced_def]; simp only [hU, ↓reduceDIte]; exact Finset.min'_mem _ hU
  simpa using Finset.mem_biUnion.mp hmem

/-- Every element `x` of every `R ∈ minWellSpacedRows n` satisfies `Mi₁(n) ≤ x`. -/
theorem minElemMinWellSpaced_le_of_mem {n : ℕ} {R : Finset ℕ} (hR : R ∈ minWellSpacedRows n)
    {x : ℕ} (hx : x ∈ R) : minElemMinWellSpaced n ≤ x := by
  have hxU : x ∈ (minWellSpacedRows n).biUnion id := Finset.mem_biUnion.mpr ⟨R, hR, hx⟩
  have hne : ((minWellSpacedRows n).biUnion id).Nonempty := ⟨x, hxU⟩
  rw [minElemMinWellSpaced_def]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ x hxU

/-- For `1 ≤ n`, `1 ≤ Mi₁(n)`. -/
theorem one_le_minElemMinWellSpaced {n : ℕ} (hn : 1 ≤ n) : 1 ≤ minElemMinWellSpaced n := by
  obtain ⟨R, hR, hx⟩ := exists_mem_minWellSpacedRows_minElem_mem hn
  exact (mem_minWellSpacedRows.mp hR).1.one_le hx

/-- For every `n : ℕ`, `Mi₁(n) ≤ Mi₂(n)`. -/
theorem minElemMinWellSpaced_le_maxMinElemMinWellSpaced (n : ℕ) :
    minElemMinWellSpaced n ≤ maxMinElemMinWellSpaced n := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [minElemMinWellSpaced_def, minWellSpacedRows_def]
  · obtain ⟨R, hR⟩ := minWellSpacedRows_nonempty n
    have hne : R.Nonempty := Finset.card_pos.mp (by rw [(mem_minWellSpacedRows.mp hR).2.1]; omega)
    refine (minElemMinWellSpaced_le_of_mem hR (Finset.min'_mem R hne)).trans ?_
    rw [maxMinElemMinWellSpaced_def]
    simpa [hne] using
      Finset.le_sup (f := fun S : Finset ℕ ↦ if hS : S.Nonempty then S.min' hS else 0) hR

/-- For every `n : ℕ`, `Mi₂(n) ≤ E(n)`. -/
theorem maxMinElemMinWellSpaced_le_minWellSpacedMax (n : ℕ) :
    maxMinElemMinWellSpaced n ≤ minWellSpacedMax n := by
  rw [maxMinElemMinWellSpaced_def]; refine Finset.sup_le fun R hR ↦ ?_
  split_ifs with hne
  · exact (mem_minWellSpacedRows.mp hR).2.2 _ (Finset.min'_mem R hne)
  · exact Nat.zero_le _

/-- Whenever `D(n) = 1`, `Mi₁(n) = Mi₂(n)`. -/
theorem minElemMinWellSpaced_eq_of_distinctMinWellSpacedCount_eq_one {n : ℕ}
    (hD : distinctMinWellSpacedCount n = 1) :
    minElemMinWellSpaced n = maxMinElemMinWellSpaced n := by
  rw [distinctMinWellSpacedCount_def] at hD
  obtain ⟨R, hR_eq⟩ := Finset.card_eq_one.mp hD
  rw [minElemMinWellSpaced_def, maxMinElemMinWellSpaced_def, hR_eq, Finset.singleton_biUnion,
    id_eq, Finset.sup_singleton]

/-! #### Exact small-`n` evaluations (`0 ≤ n ≤ 7`) -/

@[simp, grind =]
theorem minWellSpacedMax_zero : minWellSpacedMax 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    minWellSpacedMax_le_iff.mpr ⟨∅, isWellSpacedFinset_empty, rfl, by simp⟩

@[simp, grind =]
theorem minWellSpacedMax_one : minWellSpacedMax 1 = 1 := by
  have hlt : 0 < minWellSpacedMax 1 := by simpa using minWellSpacedMax_lt_succ 0
  have hle : minWellSpacedMax 1 ≤ 1 := by simpa using minWellSpacedMax_le_greedyWellSpacedMax 1
  omega

@[simp, grind =]
theorem minWellSpacedMax_two : minWellSpacedMax 2 = 3 := by
  have hle : minWellSpacedMax 2 ≤ 3 := by
    simpa [odlyzkoStanley_two] using minWellSpacedMax_le_greedyWellSpacedMax 2
  have hnot2 : ¬ minWellSpacedMax 2 ≤ 2 := by
    rw [minWellSpacedMax_le_iff]; rintro ⟨R, hwsr, hcard, hmax⟩
    have hsub : R ⊆ ({1, 2} : Finset ℕ) := fun x hx ↦ by
      have h1 := hwsr.one_le hx; have h2 := hmax x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have heq : R = {1, 2} := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    exact (heq ▸ hwsr).not_mem_one_and_two ⟨by decide, by decide⟩
  omega

@[simp, grind =]
theorem minWellSpacedMax_three : minWellSpacedMax 3 = 4 := by
  have hlt : 3 < minWellSpacedMax 3 := by simpa using minWellSpacedMax_lt_succ 2
  have hle : minWellSpacedMax 3 ≤ 4 := by
    simpa [odlyzkoStanley_three] using minWellSpacedMax_le_greedyWellSpacedMax 3
  omega

private lemma not_exists_wsr_four_le_seven :
    ∀ R ∈ (Finset.Icc 1 7).powersetCard 4, ¬ IsWellSpacedFinset R := by decide

/-- `E(4) = 8`: the minimal maximum element of a 4-element well-spaced row is `8 < OS(4) = 9`. -/
@[simp, grind =]
theorem minWellSpacedMax_four : minWellSpacedMax 4 = 8 := by
  refine le_antisymm (minWellSpacedMax_le_iff.mpr ⟨{1, 3, 7, 8}, by decide, by decide, by decide⟩)
    ?_
  by_contra! hlt
  obtain ⟨R, hmem, hwsr⟩ := exists_wellSpacedFinset_card_le_iff_powersetCard.mpr
    (minWellSpacedMax_le_iff.mp (show minWellSpacedMax 4 ≤ 7 by omega))
  exact not_exists_wsr_four_le_seven R hmem hwsr

/-- Every 4-element well-spaced row contained in `{1, ..., 8}` must contain `8`. -/
theorem eight_mem_of_isWellSpacedFinset_card_four {R : Finset ℕ} (hR : IsWellSpacedFinset R)
    (hc : R.card = 4) (hle : ∀ x ∈ R, x ≤ 8) : 8 ∈ R := by
  have hmem : R ∈ minWellSpacedRows 4 := by
    rw [mem_minWellSpacedRows, minWellSpacedMax_four]; exact ⟨hR, hc, hle⟩
  simpa using minWellSpacedMax_mem_of_mem_minWellSpacedRows (by decide : 1 ≤ 4) hmem

/-- The four minimal 4-element well-spaced rows are `{1,3,7,8}`, `{1,5,6,8}`, `{1,5,7,8}`,
`{2,3,7,8}`. -/
theorem minWellSpacedRows_four :
    minWellSpacedRows 4 = {{1, 3, 7, 8}, {1, 5, 6, 8}, {1, 5, 7, 8}, {2, 3, 7, 8}} := by
  rw [minWellSpacedRows_def, minWellSpacedMax_four]; decide

@[simp, grind =]
theorem distinctMinWellSpacedCount_four : distinctMinWellSpacedCount 4 = 4 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_four]; decide

@[simp, grind =]
theorem minElemMinWellSpaced_four : minElemMinWellSpaced 4 = 1 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_four]; decide

@[simp, grind =]
theorem maxMinElemMinWellSpaced_four : maxMinElemMinWellSpaced 4 = 2 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_four]; decide

private lemma not_insert_nine_wsr_of_mem_four :
    ∀ S ∈ ({{1, 3, 7, 8}, {1, 5, 6, 8}, {1, 5, 7, 8}, {2, 3, 7, 8}} : Finset (Finset ℕ)),
      ¬ IsWellSpacedFinset (insert 9 S) := by decide

/-- `E(5) = 10`: no minimal 4-element well-spaced row extends by `9`. -/
@[simp, grind =]
theorem minWellSpacedMax_five : minWellSpacedMax 5 = 10 := by
  refine le_antisymm
    (by simpa [odlyzkoStanley_five] using minWellSpacedMax_le_greedyWellSpacedMax 5) ?_
  by_contra! hlt
  obtain ⟨R, hwsr, hcard, hmax⟩ :=
    minWellSpacedMax_le_iff.mp (show minWellSpacedMax 5 ≤ 9 by omega)
  obtain ⟨h9, hS_mem4⟩ := mem_and_erase_mem_minWellSpacedRows (n := 4) hwsr hcard
    (by simpa [minWellSpacedMax_four] using hmax)
  simp only [minWellSpacedMax_four] at h9 hS_mem4
  rw [minWellSpacedRows_four] at hS_mem4
  have hR_eq : insert 9 (R.erase 9) = R := Finset.insert_erase h9
  exact not_insert_nine_wsr_of_mem_four (R.erase 9) hS_mem4 (hR_eq.symm ▸ hwsr)

private lemma not_insert_eleven_ten_wsr_of_mem_four :
    ∀ T ∈ ({{1, 3, 7, 8}, {1, 5, 6, 8}, {1, 5, 7, 8}, {2, 3, 7, 8}} : Finset (Finset ℕ)),
      ¬ IsWellSpacedFinset (insert 11 (insert 10 T)) := by decide

/-- `E(6) = 12`: no 6-element well-spaced row fits inside `{1, ..., 11}`. -/
@[simp, grind =]
theorem minWellSpacedMax_six : minWellSpacedMax 6 = 12 := by
  refine le_antisymm
    (by simpa [odlyzkoStanley_six] using minWellSpacedMax_le_greedyWellSpacedMax 6) ?_
  by_contra! hlt
  obtain ⟨R, hwsr, hcard, hmax⟩ :=
    minWellSpacedMax_le_iff.mp (show minWellSpacedMax 6 ≤ 11 by omega)
  obtain ⟨h11, hS_mem5⟩ := mem_and_erase_mem_minWellSpacedRows (n := 5) hwsr hcard
    (by simpa [minWellSpacedMax_five] using hmax)
  simp only [minWellSpacedMax_five] at h11 hS_mem5
  let S := R.erase 11
  have h10_S : 10 ∈ S := minWellSpacedMax_five ▸
    minWellSpacedMax_mem_of_mem_minWellSpacedRows (by decide : 1 ≤ 5) hS_mem5
  have h9_notR : 9 ∉ R := fun h9 ↦ by
    have heq : (9 : ℕ) = 10 := hwsr.threeAPFree h9 (Finset.mem_of_mem_erase h10_S) h11 rfl; omega
  let T := S.erase 10
  have hT_mem4 : T ∈ minWellSpacedRows 4 := by
    rw [mem_minWellSpacedRows, minWellSpacedMax_four]
    refine ⟨(mem_minWellSpacedRows.mp hS_mem5).1.mono (Finset.erase_subset 10 S), ?_,
      fun x hx ↦ ?_⟩
    · rw [Finset.card_erase_of_mem h10_S, (mem_minWellSpacedRows.mp hS_mem5).2.1]
    · have hne10 := (Finset.mem_erase.mp hx).1; have hxS := (Finset.mem_erase.mp hx).2
      have hx10 : x ≤ 10 := minWellSpacedMax_five ▸ (mem_minWellSpacedRows.mp hS_mem5).2.2 x hxS
      have hne9 : x ≠ 9 := fun h ↦ h9_notR (h ▸ Finset.mem_of_mem_erase hxS); omega
  rw [minWellSpacedRows_four] at hT_mem4
  have hR_eq : insert 11 (insert 10 T) = R := by
    rw [Finset.insert_erase h10_S, Finset.insert_erase h11]
  exact not_insert_eleven_ten_wsr_of_mem_four T hT_mem4 (hR_eq.symm ▸ hwsr)

/-- `E(7) = 13`, squeezed between `12 = E(6) < E(7)` and `E(7) ≤ OS(7) = 13`. -/
@[simp, grind =]
theorem minWellSpacedMax_seven : minWellSpacedMax 7 = 13 := by
  have hlt : 12 < minWellSpacedMax 7 := by simpa using minWellSpacedMax_lt_succ 6
  have hle : minWellSpacedMax 7 ≤ 13 := by
    simpa [odlyzkoStanley_seven] using minWellSpacedMax_le_greedyWellSpacedMax 7
  omega

theorem minWellSpacedRows_zero : minWellSpacedRows 0 = {∅} := by
  rw [minWellSpacedRows_def, minWellSpacedMax_zero]; decide

theorem minWellSpacedRows_one : minWellSpacedRows 1 = {{1}} := by
  rw [minWellSpacedRows_def, minWellSpacedMax_one]; decide

theorem minWellSpacedRows_two : minWellSpacedRows 2 = {{1, 3}, {2, 3}} := by
  rw [minWellSpacedRows_def, minWellSpacedMax_two]; decide

theorem minWellSpacedRows_three : minWellSpacedRows 3 = {{1, 3, 4}} := by
  rw [minWellSpacedRows_def, minWellSpacedMax_three]; decide

private lemma unique_wsr_five_core :
    ∀ W ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℕ).powersetCard 4,
      IsWellSpacedFinset (insert 10 W) →
        insert 10 W ∈ ({{1, 3, 4, 9, 10}, {1, 3, 7, 8, 10}, {1, 3, 7, 9, 10},
          {1, 4, 6, 9, 10}, {1, 6, 7, 9, 10}, {2, 3, 7, 8, 10}, {2, 3, 7, 9, 10}} :
            Finset (Finset ℕ)) := by decide

/-- The seven minimal `5`-element well-spaced rows (`D(5) = 7`). -/
theorem minWellSpacedRows_five :
    minWellSpacedRows 5 =
      {{1, 3, 4, 9, 10}, {1, 3, 7, 8, 10}, {1, 3, 7, 9, 10}, {1, 4, 6, 9, 10},
        {1, 6, 7, 9, 10}, {2, 3, 7, 8, 10}, {2, 3, 7, 9, 10}} := by
  apply Finset.Subset.antisymm
  · intro R hR
    obtain ⟨hwsr, hcard, hle⟩ := mem_minWellSpacedRows.mp hR
    have h10 : 10 ∈ R :=
      minWellSpacedMax_five ▸ minWellSpacedMax_mem_of_mem_minWellSpacedRows (by decide) hR
    have h5 : 5 ∉ R := fun h5 ↦ hwsr.ne_two_mul h10 h5 rfl
    let W := R.erase 10
    have hW : W ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℕ).powersetCard 4 := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem h10, hcard]⟩
      have hxR := Finset.mem_of_mem_erase hx; have hne10 := (Finset.mem_erase.mp hx).1
      have hx1 := hwsr.one_le hxR; have hx10 : x ≤ 10 := minWellSpacedMax_five ▸ hle x hxR
      have hx5 : x ≠ 5 := fun h ↦ h5 (h ▸ hxR)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hR_eq : insert 10 W = R := Finset.insert_erase h10
    exact hR_eq ▸ unique_wsr_five_core W hW (hR_eq.symm ▸ hwsr)
  · intro R hR; rw [mem_minWellSpacedRows, minWellSpacedMax_five]; revert R hR; decide

private lemma wsr_six_of_mem_five :
    ∀ S ∈ ({{1, 3, 4, 9, 10}, {1, 3, 7, 8, 10}, {1, 3, 7, 9, 10},
      {1, 4, 6, 9, 10}, {1, 6, 7, 9, 10}, {2, 3, 7, 8, 10}, {2, 3, 7, 9, 10}} :
        Finset (Finset ℕ)),
      IsWellSpacedFinset (insert 12 S) →
        insert 12 S ∈ ({{1, 3, 4, 9, 10, 12}, {1, 3, 4, 9, 11, 12}, {1, 3, 7, 9, 10, 12},
          {1, 3, 8, 9, 11, 12}, {2, 3, 5, 9, 11, 12}, {2, 3, 8, 9, 11, 12}} :
            Finset (Finset ℕ)) := by decide

private lemma wsr_six_with_eleven :
    ∀ W ∈ ({1, 2, 3, 4, 5, 7, 8, 9} : Finset ℕ).powersetCard 4,
      IsWellSpacedFinset (insert 12 (insert 11 W)) →
        insert 12 (insert 11 W) ∈ ({{1, 3, 4, 9, 10, 12}, {1, 3, 4, 9, 11, 12},
          {1, 3, 7, 9, 10, 12}, {1, 3, 8, 9, 11, 12}, {2, 3, 5, 9, 11, 12},
          {2, 3, 8, 9, 11, 12}} : Finset (Finset ℕ)) := by decide

/-- The six minimal `6`-element well-spaced rows (`D(6) = 6`). -/
theorem minWellSpacedRows_six :
    minWellSpacedRows 6 =
      {{1, 3, 4, 9, 10, 12}, {1, 3, 4, 9, 11, 12}, {1, 3, 7, 9, 10, 12},
        {1, 3, 8, 9, 11, 12}, {2, 3, 5, 9, 11, 12}, {2, 3, 8, 9, 11, 12}} := by
  apply Finset.Subset.antisymm
  · intro R hR
    obtain ⟨hwsr, hcard, hle⟩ := mem_minWellSpacedRows.mp hR
    have h12 : 12 ∈ R :=
      minWellSpacedMax_six ▸ minWellSpacedMax_mem_of_mem_minWellSpacedRows (by decide) hR
    have h6 : 6 ∉ R := fun h6 ↦ hwsr.ne_two_mul h12 h6 rfl
    let S := R.erase 12
    have hS_ins : insert 12 S = R := Finset.insert_erase h12
    by_cases h11 : 11 ∈ R
    · have h11_S : 11 ∈ S := Finset.mem_erase.mpr ⟨by decide, h11⟩
      have h10 : 10 ∉ R := fun h10 ↦ by
        have heq := hwsr.threeAPFree h10 h11 h12 rfl; omega
      let W := S.erase 11
      have hW : W ∈ ({1, 2, 3, 4, 5, 7, 8, 9} : Finset ℕ).powersetCard 4 := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem h11_S,
          Finset.card_erase_of_mem h12, hcard]⟩
        have hne11 := (Finset.mem_erase.mp hx).1; have hxS := (Finset.mem_erase.mp hx).2
        have hne12 := (Finset.mem_erase.mp hxS).1; have hxR := (Finset.mem_erase.mp hxS).2
        have hx1 := hwsr.one_le hxR; have hx12 : x ≤ 12 := minWellSpacedMax_six ▸ hle x hxR
        have hx6 : x ≠ 6 := fun h ↦ h6 (h ▸ hxR)
        have hx10 : x ≠ 10 := fun h ↦ h10 (h ▸ hxR)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hR_eq : insert 12 (insert 11 W) = R := by rw [Finset.insert_erase h11_S, hS_ins]
      exact hR_eq ▸ wsr_six_with_eleven W hW (hR_eq.symm ▸ hwsr)
    · have hS_mem5 : S ∈ minWellSpacedRows 5 := by
        rw [mem_minWellSpacedRows, minWellSpacedMax_five]
        refine ⟨hwsr.mono (Finset.erase_subset 12 R), by rw [Finset.card_erase_of_mem h12, hcard],
          fun x hx ↦ ?_⟩
        have hne12 := (Finset.mem_erase.mp hx).1; have hxR := (Finset.mem_erase.mp hx).2
        have hx12 : x ≤ 12 := minWellSpacedMax_six ▸ hle x hxR
        have hx11 : x ≠ 11 := fun h ↦ h11 (h ▸ hxR)
        omega
      rw [minWellSpacedRows_five] at hS_mem5
      exact hS_ins ▸ wsr_six_of_mem_five S hS_mem5 (hS_ins.symm ▸ hwsr)
  · intro R hR; rw [mem_minWellSpacedRows, minWellSpacedMax_six]; revert R hR; decide

private lemma unique_wsr_seven_core :
    ∀ W ∈ ({1, 2, 3, 4, 7, 8, 9} : Finset ℕ).powersetCard 4,
      IsWellSpacedFinset (insert 13 (insert 12 (insert 10 W))) → W = {1, 3, 4, 9} := by decide

/-- `{1, 3, 4, 9, 10, 12, 13}` is the unique minimal well-spaced row of cardinality `7`. -/
theorem minWellSpacedRows_seven : minWellSpacedRows 7 = {{1, 3, 4, 9, 10, 12, 13}} := by
  apply Finset.Subset.antisymm
  · intro R hR
    obtain ⟨hwsr, hcard, hle⟩ := mem_minWellSpacedRows.mp hR
    obtain ⟨h13, hU_mem6⟩ := mem_and_erase_mem_minWellSpacedRows (n := 6) hwsr hcard
      (by simpa [minWellSpacedMax_six, minWellSpacedMax_seven] using hle)
    simp only [minWellSpacedMax_six] at h13 hU_mem6
    let U := R.erase 13
    have h12_U : 12 ∈ U := minWellSpacedMax_six ▸
      minWellSpacedMax_mem_of_mem_minWellSpacedRows (by decide : 1 ≤ 6) hU_mem6
    have h12 : 12 ∈ R := Finset.mem_of_mem_erase h12_U
    have h11_notR : 11 ∉ R := fun h11 ↦ by
      have heq : (11 : ℕ) = 12 := hwsr.threeAPFree h11 h12 h13 rfl; omega
    let V := U.erase 12
    have hV_mem5 : V ∈ minWellSpacedRows 5 := by
      rw [mem_minWellSpacedRows, minWellSpacedMax_five]
      refine ⟨(mem_minWellSpacedRows.mp hU_mem6).1.mono (Finset.erase_subset 12 U), ?_, ?_⟩
      · rw [Finset.card_erase_of_mem h12_U, (mem_minWellSpacedRows.mp hU_mem6).2.1]
      · intro x hx
        have hne12 := (Finset.mem_erase.mp hx).1; have hxU := (Finset.mem_erase.mp hx).2
        have hx12 : x ≤ 12 := minWellSpacedMax_six ▸ (mem_minWellSpacedRows.mp hU_mem6).2.2 x hxU
        have hne11 : x ≠ 11 := fun h11 ↦ h11_notR (h11 ▸ Finset.mem_of_mem_erase hxU); omega
    have h10_V : 10 ∈ V := minWellSpacedMax_five ▸
      minWellSpacedMax_mem_of_mem_minWellSpacedRows (by decide : 1 ≤ 5) hV_mem5
    have h10 : 10 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h10_V)
    let W := V.erase 10
    have hW_mem : W ∈ ({1, 2, 3, 4, 7, 8, 9} : Finset ℕ).powersetCard 4 := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hxR := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        have hx1 := hwsr.one_le hxR; have hne10 := (Finset.mem_erase.mp hx).1
        have hx10 : x ≤ 10 := minWellSpacedMax_five ▸
          (mem_minWellSpacedRows.mp hV_mem5).2.2 x (Finset.mem_erase.mp hx).2
        have ne5 : x ≠ 5 := fun h ↦ hwsr.ne_two_mul h10 (h ▸ hxR) rfl
        have ne6 : x ≠ 6 := fun h ↦ hwsr.ne_two_mul h12 (h ▸ hxR) rfl
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · rw [Finset.card_erase_of_mem h10_V, (mem_minWellSpacedRows.mp hV_mem5).2.1]
    have hR_eq : insert 13 (insert 12 (insert 10 W)) = R := by
      rw [Finset.insert_erase h10_V, Finset.insert_erase h12_U, Finset.insert_erase h13]
    have hW_eq := unique_wsr_seven_core W hW_mem (hR_eq.symm ▸ hwsr)
    rw [Finset.mem_singleton, ← hR_eq, hW_eq]; decide
  · intro R hR
    rw [Finset.mem_singleton] at hR; rw [hR, mem_minWellSpacedRows, minWellSpacedMax_seven]
    exact ⟨by decide, by decide, by decide⟩

@[simp, grind =]
theorem distinctMinWellSpacedCount_zero : distinctMinWellSpacedCount 0 = 1 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_zero]; decide
@[simp, grind =]
theorem distinctMinWellSpacedCount_one : distinctMinWellSpacedCount 1 = 1 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_one]; decide
@[simp, grind =]
theorem distinctMinWellSpacedCount_two : distinctMinWellSpacedCount 2 = 2 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_two]; decide
@[simp, grind =]
theorem distinctMinWellSpacedCount_three : distinctMinWellSpacedCount 3 = 1 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_three]; decide
@[simp, grind =]
theorem distinctMinWellSpacedCount_five : distinctMinWellSpacedCount 5 = 7 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_five]; decide
@[simp, grind =]
theorem distinctMinWellSpacedCount_six : distinctMinWellSpacedCount 6 = 6 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_six]; decide
@[simp, grind =]
theorem distinctMinWellSpacedCount_seven : distinctMinWellSpacedCount 7 = 1 := by
  rw [distinctMinWellSpacedCount_def, minWellSpacedRows_seven]; rfl

@[simp, grind =]
theorem minElemMinWellSpaced_zero : minElemMinWellSpaced 0 = 0 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_zero]; decide
@[simp, grind =]
theorem minElemMinWellSpaced_one : minElemMinWellSpaced 1 = 1 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_one]; decide
@[simp, grind =]
theorem minElemMinWellSpaced_two : minElemMinWellSpaced 2 = 1 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_two]; decide
@[simp, grind =]
theorem minElemMinWellSpaced_three : minElemMinWellSpaced 3 = 1 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_three]; decide
@[simp, grind =]
theorem minElemMinWellSpaced_five : minElemMinWellSpaced 5 = 1 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_five]; decide
@[simp, grind =]
theorem minElemMinWellSpaced_six : minElemMinWellSpaced 6 = 1 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_six]; decide
@[simp, grind =]
theorem minElemMinWellSpaced_seven : minElemMinWellSpaced 7 = 1 := by
  rw [minElemMinWellSpaced_def, minWellSpacedRows_seven]; decide

@[simp, grind =]
theorem maxMinElemMinWellSpaced_zero : maxMinElemMinWellSpaced 0 = 0 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_zero]; decide
@[simp, grind =]
theorem maxMinElemMinWellSpaced_one : maxMinElemMinWellSpaced 1 = 1 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_one]; decide
@[simp, grind =]
theorem maxMinElemMinWellSpaced_two : maxMinElemMinWellSpaced 2 = 2 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_two]; decide
@[simp, grind =]
theorem maxMinElemMinWellSpaced_three : maxMinElemMinWellSpaced 3 = 1 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_three]; decide
@[simp, grind =]
theorem maxMinElemMinWellSpaced_five : maxMinElemMinWellSpaced 5 = 2 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_five]; decide
@[simp, grind =]
theorem maxMinElemMinWellSpaced_six : maxMinElemMinWellSpaced 6 = 2 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_six]; decide
@[simp, grind =]
theorem maxMinElemMinWellSpaced_seven : maxMinElemMinWellSpaced 7 = 1 := by
  rw [maxMinElemMinWellSpaced_def, minWellSpacedRows_seven]; decide

theorem minWellSpacedDiff_zero : minWellSpacedDiff 0 = 1 := by
  simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_one : minWellSpacedDiff 1 = 2 := by
  simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_two : minWellSpacedDiff 2 = 1 := by
  simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_three : minWellSpacedDiff 3 = 4 := by
  simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_four : minWellSpacedDiff 4 = 2 := by
  simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_five : minWellSpacedDiff 5 = 2 := by
  simp [minWellSpacedDiff_apply]
theorem minWellSpacedDiff_six : minWellSpacedDiff 6 = 1 := by
  simp [minWellSpacedDiff_apply]

/-! ### 2. Set-level star-elimination -/

/-- A subset `B ⊆ A` is **`j`-acceptable** if `B` omits `j`, `2 * j`, and (for even `j`) `j / 2`,
and contains no pair summing to `2 * j`. -/
def IsStarAcceptable (j : ℕ) (A B : Finset ℕ) : Prop :=
  B ⊆ A ∧ j ∉ B ∧ 2 * j ∉ B ∧ (Even j → j / 2 ∉ B) ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ≠ 2 * j
theorem isStarAcceptable_def (j : ℕ) (A B : Finset ℕ) :
    IsStarAcceptable j A B =
      (B ⊆ A ∧ j ∉ B ∧ 2 * j ∉ B ∧ (Even j → j / 2 ∉ B) ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ≠ 2 * j) := by
  rw [IsStarAcceptable]
@[simp, grind =]
theorem isStarAcceptable_iff {j : ℕ} {A B : Finset ℕ} :
    IsStarAcceptable j A B ↔
      B ⊆ A ∧ j ∉ B ∧ 2 * j ∉ B ∧ (Even j → j / 2 ∉ B) ∧ ∀ a ∈ B, ∀ b ∈ B, a + b ≠ 2 * j :=
  Iff.rfl

/-- Decidability of `IsStarAcceptable`. -/
instance instDecidableIsStarAcceptable (j : ℕ) (A B : Finset ℕ) :
    Decidable (IsStarAcceptable j A B) := decidable_of_iff _ isStarAcceptable_iff.symm

/-- `j` is **`k`-star-vulnerable** in `A` if every `j`-acceptable `B ⊆ A` has `B.card < k`. -/
def IsStarVulnerable (k : ℕ) (A : Finset ℕ) (j : ℕ) : Prop :=
  ∀ B : Finset ℕ, IsStarAcceptable j A B → B.card < k
theorem isStarVulnerable_def (k : ℕ) (A : Finset ℕ) (j : ℕ) :
    IsStarVulnerable k A j = (∀ B : Finset ℕ, IsStarAcceptable j A B → B.card < k) := by
  rw [IsStarVulnerable]
@[simp, grind =]
theorem isStarVulnerable_iff {k : ℕ} {A : Finset ℕ} {j : ℕ} :
    IsStarVulnerable k A j ↔ ∀ B : Finset ℕ, IsStarAcceptable j A B → B.card < k := Iff.rfl

/-- `IsStarVulnerable` is contravariant in the ambient label set `A`. -/
theorem IsStarVulnerable.anti {k : ℕ} {A₁ A₂ : Finset ℕ} (hA : A₁ ⊆ A₂) {j : ℕ}
    (hv : IsStarVulnerable k A₂ j) : IsStarVulnerable k A₁ j :=
  fun B ⟨hsub, hj, h2j, hhalf, hap⟩ ↦ hv B ⟨hsub.trans hA, hj, h2j, hhalf, hap⟩

/-- Candidate neighbor labels in `A` around `j`, omitting `j`, `2 * j`, and (if even) `j / 2`. -/
def starCandidateFinset (j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun x ↦ x ≠ j ∧ x ≠ 2 * j ∧ (Even j → x ≠ j / 2))
theorem starCandidateFinset_def (j : ℕ) (A : Finset ℕ) :
    starCandidateFinset j A = A.filter (fun x ↦ x ≠ j ∧ x ≠ 2 * j ∧ (Even j → x ≠ j / 2)) := by
  rw [starCandidateFinset]
@[simp, grind =]
theorem mem_starCandidateFinset {j : ℕ} {A : Finset ℕ} {x : ℕ} :
    x ∈ starCandidateFinset j A ↔ x ∈ A ∧ x ≠ j ∧ x ≠ 2 * j ∧ (Even j → x ≠ j / 2) := by
  rw [starCandidateFinset_def, Finset.mem_filter]

/-- Lower elements `x < j` in `starCandidateFinset j A` paired with `2 * j - x`. -/
def starPairFinset (j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (starCandidateFinset j A).filter (fun x ↦ x < j ∧ 2 * j - x ∈ starCandidateFinset j A)
theorem starPairFinset_def (j : ℕ) (A : Finset ℕ) :
    starPairFinset j A =
      (starCandidateFinset j A).filter (fun x ↦ x < j ∧ 2 * j - x ∈ starCandidateFinset j A) := by
  rw [starPairFinset]
@[simp, grind =]
theorem mem_starPairFinset {j : ℕ} {A : Finset ℕ} {x : ℕ} :
    x ∈ starPairFinset j A ↔
      x ∈ starCandidateFinset j A ∧ x < j ∧ 2 * j - x ∈ starCandidateFinset j A := by
  rw [starPairFinset_def, Finset.mem_filter]

/-- Every `j`-acceptable subset `B ⊆ A` has cardinality at most
`(starCandidateFinset j A).card - (starPairFinset j A).card`. -/
theorem card_le_starCandidate_sub_starPair {j : ℕ} {A B : Finset ℕ}
    (hB : IsStarAcceptable j A B) :
    B.card ≤ (starCandidateFinset j A).card - (starPairFinset j A).card := by
  let C := starCandidateFinset j A; let P := starPairFinset j A
  let U := P.image (fun x ↦ 2 * j - x)
  have hBC : B ⊆ C := fun x hx ↦ mem_starCandidateFinset.mpr
    ⟨hB.1 hx, fun heq ↦ hB.2.1 (heq ▸ hx), fun heq ↦ hB.2.2.1 (heq ▸ hx),
      fun heven heq ↦ hB.2.2.2.1 heven (heq ▸ hx)⟩
  have hUC : U ⊆ C := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hxP, rfl⟩; exact (mem_starPairFinset.mp hxP).2.2
  have hU_card : U.card = P.card := Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
    have hxj := (mem_starPairFinset.mp hx).2.1; have hyj := (mem_starPairFinset.mp hy).2.1; omega
  let f : ℕ → ℕ := fun x ↦ if x ∈ U then 2 * j - x else x
  have hf_maps : Set.MapsTo f B (C \ U : Finset ℕ) := fun x hxB ↦ by
    rw [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe]
    by_cases hxU : x ∈ U
    · rw [show f x = 2 * j - x by simp [f, hxU]]
      rcases Finset.mem_image.mp hxU with ⟨x₀, hx₀P, rfl⟩
      have hx₀C := (mem_starPairFinset.mp hx₀P).1; have hx₀j := (mem_starPairFinset.mp hx₀P).2.1
      rw [show 2 * j - (2 * j - x₀) = x₀ by omega]; refine ⟨hx₀C, fun hmemU ↦ ?_⟩
      rcases Finset.mem_image.mp hmemU with ⟨z, hzP, hz_eq⟩
      have hzj := (mem_starPairFinset.mp hzP).2.1; omega
    · rw [show f x = x by simp [f, hxU]]; exact ⟨hBC hxB, hxU⟩
  have hf_inj : Set.InjOn f B := fun x hxB y hyB hxy ↦ by
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [f, hxU, hyU, ↓reduceIte] at hxy
      rcases Finset.mem_image.mp hxU with ⟨x₀, hx₀P, rfl⟩
      rcases Finset.mem_image.mp hyU with ⟨y₀, hy₀P, rfl⟩
      have hx₀j := (mem_starPairFinset.mp hx₀P).2.1
      have hy₀j := (mem_starPairFinset.mp hy₀P).2.1; omega
    · simp only [f, hxU, hyU, ↓reduceIte] at hxy
      rcases Finset.mem_image.mp hxU with ⟨x₀, hx₀P, rfl⟩
      have hx₀j := (mem_starPairFinset.mp hx₀P).2.1
      exact (hB.2.2.2.2 (2 * j - x₀) hxB y hyB (by omega)).elim
    · simp only [f, hxU, hyU, ↓reduceIte] at hxy
      rcases Finset.mem_image.mp hyU with ⟨y₀, hy₀P, rfl⟩
      have hy₀j := (mem_starPairFinset.mp hy₀P).2.1
      exact (hB.2.2.2.2 x hxB (2 * j - y₀) hyB (by omega)).elim
    · simpa [f, hxU, hyU] using hxy
  calc B.card ≤ (C \ U).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
    _ = C.card - U.card := Finset.card_sdiff_of_subset hUC
    _ = C.card - P.card := by rw [hU_card]

/-- **Fast pair-filtering certificate for `IsStarVulnerable`**. -/
theorem isStarVulnerable_of_pair_filter {k : ℕ} {A : Finset ℕ} {j : ℕ}
    (h : (starCandidateFinset j A).card - (starPairFinset j A).card < k) :
    IsStarVulnerable k A j :=
  fun _ hB ↦ (card_le_starCandidate_sub_starPair hB).trans_lt h

/-- Computable `O(|A|)` boolean certificate for `k`-star-vulnerability of `j` in `A`. -/
def isStarVulnerableCert (k : ℕ) (A : Finset ℕ) (j : ℕ) : Bool :=
  decide ((starCandidateFinset j A).card - (starPairFinset j A).card < k)
theorem isStarVulnerableCert_def (k : ℕ) (A : Finset ℕ) (j : ℕ) :
    isStarVulnerableCert k A j =
      decide ((starCandidateFinset j A).card - (starPairFinset j A).card < k) := by
  rw [isStarVulnerableCert]
@[simp, grind =]
theorem isStarVulnerableCert_eq_true_iff {k : ℕ} {A : Finset ℕ} {j : ℕ} :
    isStarVulnerableCert k A j = true ↔
      (starCandidateFinset j A).card - (starPairFinset j A).card < k := by
  rw [isStarVulnerableCert_def, decide_eq_true_eq]

/-- Soundness of `isStarVulnerableCert`. -/
theorem isStarVulnerable_of_isStarVulnerableCert {k : ℕ} {A : Finset ℕ} {j : ℕ}
    (h : isStarVulnerableCert k A j = true) : IsStarVulnerable k A j :=
  isStarVulnerable_of_pair_filter (isStarVulnerableCert_eq_true_iff.mp h)

/-- A **star-elimination sequence** with respect to `(k, n)` is a nonempty list of label sets
starting at `Finset.Icc 1 n` where each step erases only `k`-star-vulnerable labels. -/
def IsStarEliminationSeq (k n : ℕ) (S : List (Finset ℕ)) : Prop :=
  ∃ h : S ≠ [], S.head h = Finset.Icc 1 n ∧
    S.IsChain (fun A B ↦ B ⊆ A ∧ ∀ j ∈ A \ B, IsStarVulnerable k A j)
theorem isStarEliminationSeq_def (k n : ℕ) (S : List (Finset ℕ)) :
    IsStarEliminationSeq k n S = (∃ h : S ≠ [], S.head h = Finset.Icc 1 n ∧
      S.IsChain (fun A B ↦ B ⊆ A ∧ ∀ j ∈ A \ B, IsStarVulnerable k A j)) := by
  rw [IsStarEliminationSeq]
@[simp, grind =]
theorem isStarEliminationSeq_iff {k n : ℕ} {S : List (Finset ℕ)} :
    IsStarEliminationSeq k n S ↔ ∃ h : S ≠ [], S.head h = Finset.Icc 1 n ∧
      S.IsChain (fun A B ↦ B ⊆ A ∧ ∀ j ∈ A \ B, IsStarVulnerable k A j) := Iff.rfl

/-- Every star-elimination sequence is nonempty. -/
theorem IsStarEliminationSeq.ne_nil {k n : ℕ} {S : List (Finset ℕ)}
    (hS : IsStarEliminationSeq k n S) : S ≠ [] := hS.choose

/-- **Set-level star-elimination propagation**: if `L ⊆ Finset.Icc 1 n` avoids all
`k`-star-vulnerable elements of supersets `A ⊇ L`, then `L ⊆ S.getLast h`. -/
theorem IsStarEliminationSeq.subset_getLast {k n : ℕ} {S : List (Finset ℕ)}
    (hS : IsStarEliminationSeq k n S) {L : Set ℕ} (hL0 : L ⊆ (Finset.Icc 1 n : Set ℕ))
    (hstep : ∀ A : Finset ℕ, L ⊆ (A : Set ℕ) → ∀ j ∈ A, IsStarVulnerable k A j → j ∉ L)
    (h : S ≠ []) : L ⊆ (S.getLast h : Set ℕ) := by
  obtain ⟨_, hhead, hchain⟩ := hS
  have haux : ∀ (l : List (Finset ℕ)) (hl : l ≠ []),
      l.IsChain (fun A B ↦ B ⊆ A ∧ ∀ j ∈ A \ B, IsStarVulnerable k A j) →
        L ⊆ (l.head hl : Set ℕ) → L ⊆ (l.getLast hl : Set ℕ) := by
    intro l; induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons A tl ih =>
      intro hl hch hLA; cases tl with
      | nil => exact hLA
      | cons B rest =>
        rw [List.isChain_cons_cons] at hch
        refine ih (List.cons_ne_nil B rest) hch.2 fun x hxL ↦ ?_
        have hxA : x ∈ A := hLA hxL; by_contra hxB
        exact hstep A hLA x hxA (hch.1.2 x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)) hxL
  exact haux S h hchain (hhead.symm ▸ hL0)

private def starEliminationScanAux : Finset ℕ → List ℕ → List (Finset ℕ)
  | A, [] => [A]
  | A, j :: js => A :: starEliminationScanAux (A.erase j) js
private lemma starEliminationScanAux_eq_scanl (elims : List ℕ) (A : Finset ℕ) :
    starEliminationScanAux A elims = elims.scanl Finset.erase A := by
  induction elims generalizing A with
  | nil => simp [starEliminationScanAux]
  | cons j js ih => simp [starEliminationScanAux, ih]

/-- Sequentially erases `elims` starting from `Finset.Icc 1 n`, recording intermediate sets. -/
def starEliminationScan (n : ℕ) (elims : List ℕ) : List (Finset ℕ) :=
  starEliminationScanAux (Finset.Icc 1 n) elims
theorem starEliminationScan_def (n : ℕ) (elims : List ℕ) :
    starEliminationScan n elims = elims.scanl Finset.erase (Finset.Icc 1 n) :=
  starEliminationScanAux_eq_scanl elims (Finset.Icc 1 n)
@[simp, grind =]
theorem starEliminationScan_nil (n : ℕ) : starEliminationScan n [] = [Finset.Icc 1 n] := by
  rw [starEliminationScan, starEliminationScanAux]
@[simp, grind =]
theorem length_starEliminationScan (n : ℕ) (elims : List ℕ) :
    (starEliminationScan n elims).length = elims.length + 1 := by
  rw [starEliminationScan_def, List.length_scanl]

/-- Every trace produced by `starEliminationScan` is nonempty. -/
theorem starEliminationScan_ne_nil (n : ℕ) (elims : List ℕ) :
    starEliminationScan n elims ≠ [] := by
  cases elims <;> simp [starEliminationScan, starEliminationScanAux]

/-- Computable boolean verifier checking sequential `k`-star-vulnerability along `elims`. -/
def starEliminationScanCert (k : ℕ) : Finset ℕ → List ℕ → Bool
  | _, [] => true
  | A, j :: js => isStarVulnerableCert k A j && starEliminationScanCert k (A.erase j) js
theorem starEliminationScanCert_def (k : ℕ) (A : Finset ℕ) (elims : List ℕ) :
    starEliminationScanCert k A elims = match elims with
      | [] => true
      | j :: js => isStarVulnerableCert k A j && starEliminationScanCert k (A.erase j) js := by
  cases elims <;> rfl
@[simp, grind =]
theorem starEliminationScanCert_nil (k : ℕ) (A : Finset ℕ) :
    starEliminationScanCert k A [] = true := by rw [starEliminationScanCert]
@[simp, grind =]
theorem starEliminationScanCert_cons (k : ℕ) (A : Finset ℕ) (j : ℕ) (js : List ℕ) :
    starEliminationScanCert k A (j :: js) =
      (isStarVulnerableCert k A j && starEliminationScanCert k (A.erase j) js) := by
  rw [starEliminationScanCert]

private lemma isChain_starEliminationScanAux {k : ℕ} :
    ∀ (elims : List ℕ) (A : Finset ℕ), starEliminationScanCert k A elims = true →
      (starEliminationScanAux A elims).IsChain
        (fun B C ↦ C ⊆ B ∧ ∀ j ∈ B \ C, IsStarVulnerable k B j)
  | [], A, _ => .singleton A
  | j :: js, A, hcert => by
    simp only [starEliminationScanCert, Bool.and_eq_true] at hcert
    have hv : IsStarVulnerable k A j := isStarVulnerable_of_isStarVulnerableCert hcert.1
    have hstep : A.erase j ⊆ A ∧ ∀ x ∈ A \ A.erase j, IsStarVulnerable k A x := by
      refine ⟨Finset.erase_subset j A, fun x hx ↦ ?_⟩
      rw [Finset.mem_sdiff, Finset.mem_erase] at hx; have hxj : x = j := by grind
      exact hxj ▸ hv
    have hih := isChain_starEliminationScanAux js (A.erase j) hcert.2
    cases js <;> exact List.isChain_cons_cons.mpr ⟨hstep, hih⟩

/-- Any elimination order passing `starEliminationScanCert` yields an `IsStarEliminationSeq`. -/
theorem isStarEliminationSeq_scan_of_cert (k n : ℕ) (elims : List ℕ)
    (h : starEliminationScanCert k (Finset.Icc 1 n) elims = true) :
    IsStarEliminationSeq k n (starEliminationScan n elims) := by
  refine ⟨starEliminationScan_ne_nil n elims, ?_,
    isChain_starEliminationScanAux elims (Finset.Icc 1 n) h⟩
  cases elims <;> rfl

/-! #### Concrete star-elimination certificates -/

/-- Explicit 3-step star-elimination trace at `k = 3, n = 6` eliminating `3, 2, 5`. -/
theorem isStarEliminationSeq_three_six_step :
    IsStarEliminationSeq 3 6
      [Finset.Icc 1 6, (Finset.Icc 1 6).erase 3, ((Finset.Icc 1 6).erase 3).erase 2,
        (((Finset.Icc 1 6).erase 3).erase 2).erase 5] := by
  exact isStarEliminationSeq_scan_of_cert 3 6 [3, 2, 5] (by decide)

/-- At `k = 3, n = 6`, eliminating `3, 2, 5` ends in `{1, 4, 6}` of cardinality `3 ≤ 3`. -/
theorem exists_starEliminationSeq_three_six :
    ∃ S : List (Finset ℕ), IsStarEliminationSeq 3 6 S ∧ ∃ h : S ≠ [], (S.getLast h).card ≤ 3 :=
  ⟨starEliminationScan 6 [3, 2, 5], isStarEliminationSeq_scan_of_cert 3 6 [3, 2, 5] (by decide),
    starEliminationScan_ne_nil 6 [3, 2, 5], by decide⟩

/-- At `k = 4, n = 7`, eliminating `4, 3, 6` ends in `{1, 2, 5, 7}` of cardinality `4 ≤ 4`. -/
theorem exists_starEliminationSeq_four_seven :
    ∃ S : List (Finset ℕ), IsStarEliminationSeq 4 7 S ∧ ∃ h : S ≠ [], (S.getLast h).card ≤ 4 :=
  ⟨starEliminationScan 7 [4, 3, 6], isStarEliminationSeq_scan_of_cert 4 7 [4, 3, 6] (by decide),
    starEliminationScan_ne_nil 7 [4, 3, 6], by decide⟩

/-- At `k = 5, n = 9`, eliminating `5, 4` leaves `{1, 2, 3, 6, 7, 8, 9}`. -/
theorem isStarEliminationSeq_five_nine_step :
    IsStarEliminationSeq 5 9
      [Finset.Icc 1 9, (Finset.Icc 1 9).erase 5, ((Finset.Icc 1 9).erase 5).erase 4] := by
  exact isStarEliminationSeq_scan_of_cert 5 9 [5, 4] (by decide)

/-- If `L ⊆ Finset.Icc 1 9` avoids all `5`-star-vulnerable labels of supersets `A ⊇ L`, then
`L ⊆ ({1, 2, 3, 6, 7, 8, 9} : Finset ℕ)`. -/
theorem subset_of_not_isStarVulnerable_five_nine {L : Set ℕ} (hL0 : L ⊆ (Finset.Icc 1 9 : Set ℕ))
    (hstep : ∀ A : Finset ℕ, L ⊆ (A : Set ℕ) → ∀ j ∈ A, IsStarVulnerable 5 A j → j ∉ L) :
    L ⊆ (({1, 2, 3, 6, 7, 8, 9} : Finset ℕ) : Set ℕ) := by
  have hsub := isStarEliminationSeq_five_nine_step.subset_getLast hL0 hstep (List.cons_ne_nil _ _)
  have hlast :
      [Finset.Icc 1 9, (Finset.Icc 1 9).erase 5, ((Finset.Icc 1 9).erase 5).erase 4].getLast
        (List.cons_ne_nil _ _) = {1, 2, 3, 6, 7, 8, 9} := by decide
  rwa [hlast] at hsub

/-- At `k = 6, n = 11`, eliminating `5, 6, 4, 9, 2, 7` ends in `{1, 3, 8, 10, 11}` of
cardinality `5 ≤ 6`. -/
theorem exists_starEliminationSeq_six_eleven :
    ∃ S : List (Finset ℕ), IsStarEliminationSeq 6 11 S ∧ ∃ h : S ≠ [], (S.getLast h).card ≤ 6 :=
  ⟨starEliminationScan 11 [5, 6, 4, 9, 2, 7],
    isStarEliminationSeq_scan_of_cert 6 11 [5, 6, 4, 9, 2, 7] (by decide),
    starEliminationScan_ne_nil 11 [5, 6, 4, 9, 2, 7], by decide⟩

/-- At `k = 4, n = 8`, `[Finset.Icc 1 8, (Finset.Icc 1 8).erase 4]` is a valid nonempty
star-elimination sequence whose terminal set has cardinality `7 > 4`. -/
theorem isStarEliminationSeq_four_eight_partial :
    IsStarEliminationSeq 4 8 [Finset.Icc 1 8, (Finset.Icc 1 8).erase 4] := by
  exact isStarEliminationSeq_scan_of_cert 4 8 [4] (by decide)

end Papers.arxiv_2107_11706
