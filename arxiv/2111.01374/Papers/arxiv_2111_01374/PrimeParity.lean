module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra Bhat, "A Game of Primes",
   arXiv:2111.01374 (v5), https://arxiv.org/abs/2111.01374. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01374.Dynamics
public import PaperLib.NumberTheory.Prime.PrimeTuples.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Middle-Column Prime Quadruples, Checkerboard Parity, and PNT Consequences

This module formalizes Section 4 (middle-column prime-quadruple characterization, computational
table verification, conditional infinitude under Dickson's and the prime $k$-tuples conjectures,
universal checkerboard parity, and Theorem 4.4) of Raghavendra N. Bhat's "A Game of Primes"
(`arXiv:2111.01374v5`):

- **Middle-column prime quadruples**: Necessary and sufficient conditions for a cell `c` in
  `ngopm k` to have four prime Moore neighbors with values `{x - 1, x + 1, x - k, x + k}`,
  showing that `Odd k` and middle-column placement `2 * c.2.val + 1 = k` are forced and yield
  even cycle length via Theorem 4.2.
- **Computational table & source discrepancies**: Verification of `IsPrimeQuadrupleCenter p x`
  for all
  24 prime `(p, x)` entries in the paper's table (`p = 5..101`, correcting `83 X 89` to `83`),
  together with proofs that `p = 2` and `p = 3` admit no such `x`, **all 24** table entries sit
  off the middle column (`primeQuadrupleCenter_table_not_middleColumn`), `x = 12` in `ngopm 5`
  has only `3` prime neighbors (whereas `x = 18` at `(3, 2)` is middle-column with `4`), and
  `ngopm 7` admits no middle-column prime quadruple.
- **Conditional infinitude**: Admissibility of the 5-tuple `(24m + 5, 84m + 17, 84m + 19,
  60m + 13, 108m + 23)` and conditional infinitude of prime NGOPM dimensions with even cycle
  length under `PrimeTuples.DicksonConjecture` and `PrimeTuples.PrimeKTuplesConjecture`.
- **Universal checkerboard parity & Theorem 4.4**: Exact parity law `(ngopm n).val c` even iff
  `Odd (c.1.val + c.2.val)`, proving that every non-boundary cell in any NGOPM grid (even or odd
  dimension) has `4` odd and `4` even Moore neighbors, exhibiting an `8 × 8` counterexample
  (and strictly positive uniform excitation fraction) refuting Theorem 4.4(1) at cell `(1, 3)`
  (value `13`, no neighbor `2`, excited on day `1`), proving the odd-prime PNT density from
  `PrimeTuples.satisfiesPrimeTupleAsymptotic_fin_one`, deriving the cell-level Cramér day-1
  excitation probability `4 p^3 (1 - p) + p^4` for Theorem 4.4(2), and verifying the `5 × 5`
  grid mismatch `4 / 5 ≠ 4 / 4`.

## Main declarations

- `Papers.arxiv_2111_01374.IsMiddleColumnCell`: middle-column predicate
  `Odd k ∧ 2 * c.2.val + 1 = k`.
- `Papers.arxiv_2111_01374.ngopm_val_neighbors_of_mid_col`: orthogonal neighbor values
  `{x - 1, x + 1, x - k, x + k}` around an interior middle-column cell.
- `Papers.arxiv_2111_01374.middle_column_of_quad_prime_neighbors`: necessity of `Odd k`,
  middle-column placement, and even cycle length when `{x - 1, x + 1, x - k, x + k}` are prime
  Moore neighbors.
- `Papers.arxiv_2111_01374.even_cycleLength_of_mid_col_quad_primes`: sufficiency of interior
  middle-column prime quadruples for even cycle length.
- `Papers.arxiv_2111_01374.IsPrimeQuadrupleCenter`: prime-quadruple center predicate for `(k, x)`.
- `Papers.arxiv_2111_01374.primeQuadrupleCenter_table_not_middleColumn`: off-middle-column
  verification for all 24 table pairs.
- `Papers.arxiv_2111_01374.infinite_even_cycleLength_prime_dim_of_dickson`,
  `Papers.arxiv_2111_01374.infinite_even_cycleLength_of_primeKTuples`: conditional infinitude.
- `Papers.arxiv_2111_01374.ngopm_val_even_iff`,
  `Papers.arxiv_2111_01374.card_odd_mooreNeighbors_of_not_isBoundaryCell`,
  `Papers.arxiv_2111_01374.theorem_4_4_part1_counterexample_dim8`: checkerboard parity and
  `8 × 8` counterexample to Theorem 4.4(1).
- `Papers.arxiv_2111_01374.oddPrimeCount_density_tendsto`,
  `Papers.arxiv_2111_01374.cramerExciteProb_cell_eq`,
  `Papers.arxiv_2111_01374.theorem_4_4_part2_cramer_same_prob`: odd-prime PNT density and
  Cramér day-1 excitation probability for Theorem 4.4(2).

## Source correspondence

- `main.tex`, Section 4 (`Theorems`, lines 166–269).

## Formalization Notes

- Claim in Section 4 (`main.tex:255`) that every prime `p` admits `x ∈ [p + 1, p^2 - p - 1]`
  with `x - 1, x + 1, x - p, x + p` prime fails for `p = 2` and `p = 3`; the search script
  (`main.tex:183–196`) omits the middle-column constraint, so all 24 table entries
  (`main.tex:204–250`) lie off the middle column (and row 21 prints `83 X 89` for `83 X 83`).
- Theorem 4.4(1) (`main.tex:264`) fails in `ngopm 8` at cell `(1, 3)` (`val = 13`, odd,
  non-boundary, no neighbor `2`, yet `3` prime neighbors `{3, 5, 19}` so excited on day `1`).
-/

public section

open Asymptotics Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2111_01374

/-! ### Section 4: Middle-Column and Prime-Quadruple Characterization -/

/-- A cell `c` in a `k × k` grid lies in the unique middle column if `Odd k` and
`2 * c.2.val + 1 = k` (Section 4). -/
def IsMiddleColumnCell (k : ℕ) (c : Fin k × Fin k) : Prop :=
  Odd k ∧ 2 * c.2.val + 1 = k

lemma isMiddleColumnCell_def (k : ℕ) (c : Fin k × Fin k) :
    IsMiddleColumnCell k c = (Odd k ∧ 2 * c.2.val + 1 = k) := by
  unfold IsMiddleColumnCell; rfl

@[simp]
lemma isMiddleColumnCell_iff {k : ℕ} {c : Fin k × Fin k} :
    IsMiddleColumnCell k c ↔ Odd k ∧ 2 * c.2.val + 1 = k := by
  rw [isMiddleColumnCell_def]

lemma ngopm_val_of_mid_col {k : ℕ} {c : Fin k × Fin k} (hmid : 2 * c.2.val + 1 = k) :
    (ngopm k).val c = 1 + c.1.val * k + c.2.val := by
  rw [ngopm_val, snakeIndex_def]
  split_ifs <;> omega

/-- Around any interior middle-column cell `c` in `ngopm k` (`Odd k`, `3 ≤ k`), the four
orthogonal neighbors `(c.1, c.2 - 1)`, `(c.1, c.2 + 1)`, `(c.1 - 1, c.2)`, and `(c.1 + 1, c.2)`
belong to `mooreNeighbors k c`, are pairwise distinct, and carry the values
`{x - 1, x + 1, x - k, x + k}` where `x = (ngopm k).val c` (Section 4). -/
theorem ngopm_val_neighbors_of_mid_col {k : ℕ} (hk : 3 ≤ k) {c : Fin k × Fin k}
    (hr1 : 0 < c.1.val) (hr2 : c.1.val + 1 < k) (hmid : 2 * c.2.val + 1 = k) :
    let x := (ngopm k).val c
    let qL : Fin k × Fin k := (c.1, ⟨c.2.val - 1, by omega⟩)
    let qR : Fin k × Fin k := (c.1, ⟨c.2.val + 1, by omega⟩)
    let qU : Fin k × Fin k := (⟨c.1.val - 1, by omega⟩, c.2)
    let qD : Fin k × Fin k := (⟨c.1.val + 1, by omega⟩, c.2)
    qL ∈ mooreNeighbors k c ∧ qR ∈ mooreNeighbors k c ∧
    qU ∈ mooreNeighbors k c ∧ qD ∈ mooreNeighbors k c ∧
    ({qL, qR, qU, qD} : Finset (Fin k × Fin k)).card = 4 ∧
    ({qL, qR, qU, qD} : Finset (Fin k × Fin k)).image (ngopm k).val =
      {x - 1, x + 1, x - k, x + k} := by
  intro x qL qR qU qD
  have hx : x = 1 + c.1.val * k + c.2.val := ngopm_val_of_mid_col hmid
  have hqL_mem : qL ∈ mooreNeighbors k c := by
    rw [mem_mooreNeighbors_iff]
    refine ⟨fun h ↦ ?_, by simp [qL], by dsimp [qL]; omega⟩
    have hv := congrArg (fun p : Fin k × Fin k ↦ p.2.val) h
    dsimp [qL] at hv
    omega
  have hqR_mem : qR ∈ mooreNeighbors k c := by
    rw [mem_mooreNeighbors_iff]
    refine ⟨fun h ↦ ?_, by simp [qR], by dsimp [qR]; omega⟩
    have hv := congrArg (fun p : Fin k × Fin k ↦ p.2.val) h
    dsimp [qR] at hv
    omega
  have hqU_mem : qU ∈ mooreNeighbors k c := by
    rw [mem_mooreNeighbors_iff]
    refine ⟨fun h ↦ ?_, by dsimp [qU]; omega, by simp [qU]⟩
    have hv := congrArg (fun p : Fin k × Fin k ↦ p.1.val) h
    dsimp [qU] at hv
    omega
  have hqD_mem : qD ∈ mooreNeighbors k c := by
    rw [mem_mooreNeighbors_iff]
    refine ⟨fun h ↦ ?_, by dsimp [qD]; omega, by simp [qD]⟩
    have hv := congrArg (fun p : Fin k × Fin k ↦ p.1.val) h
    dsimp [qD] at hv
    omega
  have hU_val : (ngopm k).val qU = x - k := by
    have hmul : (c.1.val - 1) * k + k = c.1.val * k := by
      have : (c.1.val - 1 + 1) * k = c.1.val * k := by congr 1; omega
      linarith
    have hmid_qU : 2 * qU.2.val + 1 = k := hmid
    rw [ngopm_val_of_mid_col hmid_qU]
    dsimp [qU]
    omega
  have hD_val : (ngopm k).val qD = x + k := by
    have hmul : (c.1.val + 1) * k = c.1.val * k + k := by ring
    have hmid_qD : 2 * qD.2.val + 1 = k := hmid
    rw [ngopm_val_of_mid_col hmid_qD]
    dsimp [qD]
    omega
  have hLR_vals :
      ((ngopm k).val qL = x - 1 ∧ (ngopm k).val qR = x + 1) ∨
      ((ngopm k).val qL = x + 1 ∧ (ngopm k).val qR = x - 1) := by
    by_cases he : Even c.1.val
    · left
      rw [ngopm_val, snakeIndex_even_row qL he, ngopm_val, snakeIndex_even_row qR he]
      dsimp [qL, qR]
      omega
    · right
      rw [ngopm_val, snakeIndex_odd_row qL he, ngopm_val, snakeIndex_odd_row qR he]
      dsimp [qL, qR]
      omega
  have hcard4 : ({qL, qR, qU, qD} : Finset (Fin k × Fin k)).card = 4 := by
    have h1 : qL ∉ ({qR, qU, qD} : Finset (Fin k × Fin k)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, qL, qR, qU, qD]
      omega
    have h2 : qR ∉ ({qU, qD} : Finset (Fin k × Fin k)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, qR, qU, qD]
      omega
    have h3 : qU ∉ ({qD} : Finset (Fin k × Fin k)) := by
      simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, qU, qD]
      omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  refine ⟨hqL_mem, hqR_mem, hqU_mem, hqD_mem, hcard4, ?_⟩
  change Finset.image (fun p : Fin k × Fin k ↦ (ngopm k).val p) {qL, qR, qU, qD} =
    {x - 1, x + 1, x - k, x + k}
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    hU_val, hD_val]
  rcases hLR_vals with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · rw [hL, hR]
  · rw [hL, hR]
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- **Middle-Column Necessity Theorem**: If a cell `c` in `ngopm k` has value `x = (ngopm k).val c`
with `k < x` and four Moore neighbors with values `x - 1`, `x + 1`, `x - k`, `x + k` all prime,
then `Odd k`, `3 ≤ k`, `Even x`, `k + 2 ≤ x ≤ k ^ 2 - k - 1`, `c` lies strictly inside the middle
column (`0 < c.1.val`, `c.1.val + 1 < k`, `2 * c.2.val + 1 = k`),
`4 ≤ (ngopm k).primeNeighborCount c`, and
`Even (ngopm k).cyclePeriod ∧ Even (ngopm k).activeCycleLength` (Section 4). -/
theorem middle_column_of_quad_prime_neighbors {k : ℕ} {c : Fin k × Fin k}
    (hkx : k < (ngopm k).val c)
    {q₁ q₂ q₃ q₄ : Fin k × Fin k}
    (hq₁ : q₁ ∈ mooreNeighbors k c) (hq₂ : q₂ ∈ mooreNeighbors k c)
    (hq₃ : q₃ ∈ mooreNeighbors k c) (hq₄ : q₄ ∈ mooreNeighbors k c)
    (hv₁ : (ngopm k).val q₁ = (ngopm k).val c - 1)
    (hv₂ : (ngopm k).val q₂ = (ngopm k).val c + 1)
    (hv₃ : (ngopm k).val q₃ = (ngopm k).val c - k)
    (hv₄ : (ngopm k).val q₄ = (ngopm k).val c + k)
    (hp₁ : ((ngopm k).val c - 1).Prime) (hp₂ : ((ngopm k).val c + 1).Prime)
    (hp₃ : ((ngopm k).val c - k).Prime) (hp₄ : ((ngopm k).val c + k).Prime) :
    Odd k ∧ 3 ≤ k ∧ Even ((ngopm k).val c) ∧
    k + 2 ≤ (ngopm k).val c ∧ (ngopm k).val c ≤ k ^ 2 - k - 1 ∧
    0 < c.1.val ∧ c.1.val + 1 < k ∧ IsMiddleColumnCell k c ∧
    4 ≤ (ngopm k).primeNeighborCount c ∧
    Even (ngopm k).cyclePeriod ∧ Even (ngopm k).activeCycleLength := by
  set x := (ngopm k).val c
  have hpos_k : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 c.1)
  have hx_le_sq : x ≤ k * k := ngopm_val_le_sq c
  have hq₄_le_sq : x + k ≤ k * k := hv₄ ▸ ngopm_val_le_sq q₄
  have hge2_k : 2 ≤ k := by nlinarith
  have hx_ge : k + 2 ≤ x := by
    have := hp₃.two_le
    omega
  have hx_even : Even x := by
    have hodd1 : Odd (x - 1) := hp₁.odd_of_ne_two (by omega)
    rcases hodd1 with ⟨t, ht⟩
    exact ⟨t + 1, by omega⟩
  have hk_odd : Odd k := by
    have hodd4 : Odd (x + k) := hp₄.odd_of_ne_two (by omega)
    rcases hx_even with ⟨a, ha⟩
    rcases hodd4 with ⟨b, hb⟩
    exact ⟨b - a, by omega⟩
  have hge3_k : 3 ≤ k := by
    rcases hk_odd with ⟨m, hm⟩
    omega
  have hx_le_bound : x ≤ k ^ 2 - k - 1 := by
    have hnot_prime_sq : ¬ (k * k).Prime := Nat.not_prime_mul (by omega) (by omega)
    have hne_sq : x + k ≠ k * k := fun heq ↦ hnot_prime_sq (heq ▸ hp₄)
    have hsq_eq : k ^ 2 = k * k := sq k
    omega
  set s := snakeIndex k c
  have hxs : x = s + 1 := by
    change (ngopm k).val c = snakeIndex k c + 1
    rw [ngopm_val k c, Nat.add_comm]
  have hs₃ : snakeIndex k q₃ = s - k := by
    have h := hv₃
    rw [ngopm_val] at h
    omega
  have hs₄ : snakeIndex k q₄ = s + k := by
    have h := hv₄
    rw [ngopm_val] at h
    omega
  have hsk : k ≤ s := by omega
  have hr₃ : q₃.1.val = c.1.val - 1 := by
    rw [← snakeIndex_div_dim q₃, hs₃, ← snakeIndex_div_dim c]
    have hsub : s - k + k = s := by omega
    have hdiv : s / k = (s - k) / k + 1 := by
      calc
        s / k = (s - k + k) / k := by rw [hsub]
        _ = (s - k) / k + 1 := Nat.add_div_right (s - k) hpos_k
    have h1 : (s - k) / k = s / k - 1 := by
      rw [hdiv, Nat.add_sub_cancel]
    exact h1
  have hr₄ : q₄.1.val = c.1.val + 1 := by
    rw [← snakeIndex_div_dim q₄, hs₄, ← snakeIndex_div_dim c]
    rw [Nat.add_div_right _ hpos_k]
  have hr_low : 0 < c.1.val := by
    by_contra h0
    have hc0 : c.1.val = 0 := by omega
    have hs_lt : s < k := by
      rw [show s = snakeIndex k c from rfl, snakeIndex_def]
      have he0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simp only [hc0, zero_mul, zero_add, he0, ↓reduceIte]
      exact c.2.isLt
    omega
  have hr_high : c.1.val + 1 < k := by
    rw [← hr₄]
    exact q₄.1.isLt
  have hcol_diff : Int.natAbs ((q₃.2 : ℤ) - c.2) ≤ 1 := (mem_mooreNeighbors_iff.mp hq₃).2.2
  have hcol_sum : q₃.2.val + c.2.val = k - 1 := by
    have hs_eq : snakeIndex k q₃ + k = snakeIndex k c := by omega
    rw [snakeIndex_def, snakeIndex_def, hr₃] at hs_eq
    have hmul : (c.1.val - 1) * k + k = c.1.val * k := by
      have : (c.1.val - 1 + 1) * k = c.1.val * k := by congr 1; omega
      linarith
    have hc2 := c.2.isLt
    have hq3_2 := q₃.2.isLt
    by_cases he : Even c.1.val
    · have hnot : ¬ Even (c.1.val - 1) := by
        rcases he with ⟨t, ht⟩
        rw [Nat.not_even_iff_odd]
        exact ⟨t - 1, by omega⟩
      simp only [he, hnot, ↓reduceIte] at hs_eq
      omega
    · have he' : Even (c.1.val - 1) := by
        rw [Nat.not_even_iff_odd] at he
        rcases he with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      simp only [he, he', ↓reduceIte] at hs_eq
      omega
  have hmid_val : 2 * c.2.val + 1 = k := by
    rcases hk_odd with ⟨m, hm⟩
    omega
  have hmid : IsMiddleColumnCell k c := ⟨hk_odd, hmid_val⟩
  have hsub : ({q₁, q₂, q₃, q₄} : Finset (Fin k × Fin k)) ⊆ (ngopm k).primeNeighbors c := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    refine (GopmGrid.mem_primeNeighbors_iff (ngopm k) c q).mpr ?_
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨hq₁, hv₁ ▸ hp₁⟩
    · exact ⟨hq₂, hv₂ ▸ hp₂⟩
    · exact ⟨hq₃, hv₃ ▸ hp₃⟩
    · exact ⟨hq₄, hv₄ ▸ hp₄⟩
  have hcard_quad : ({q₁, q₂, q₃, q₄} : Finset (Fin k × Fin k)).card = 4 := by
    have h12 : q₁ ≠ q₂ := fun h ↦ by have := congrArg (ngopm k).val h; omega
    have h13 : q₁ ≠ q₃ := fun h ↦ by have := congrArg (ngopm k).val h; omega
    have h14 : q₁ ≠ q₄ := fun h ↦ by have := congrArg (ngopm k).val h; omega
    have h23 : q₂ ≠ q₃ := fun h ↦ by have := congrArg (ngopm k).val h; omega
    have h24 : q₂ ≠ q₄ := fun h ↦ by have := congrArg (ngopm k).val h; omega
    have h34 : q₃ ≠ q₄ := fun h ↦ by have := congrArg (ngopm k).val h; omega
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  have hcnt4 : 4 ≤ (ngopm k).primeNeighborCount c := by
    rw [show (ngopm k).primeNeighborCount c = ((ngopm k).primeNeighbors c).card from
        GopmGrid.primeNeighborCount_def (ngopm k) c,
      ← hcard_quad]
    exact Finset.card_le_card hsub
  obtain ⟨hper, hact, _⟩ := theorem_4_2_even_cycleLength (ngopm k) ⟨c, hcnt4⟩
  exact ⟨hk_odd, hge3_k, hx_even, hx_ge, hx_le_bound, hr_low, hr_high, hmid, hcnt4, hper, hact⟩

/-- **Middle-Column Sufficiency Theorem**: If `3 ≤ k`, `c` is an interior middle-column
cell of `ngopm k` (so `Odd k`), and `x - 1, x + 1, x - k, x + k` are all prime for
`x = (ngopm k).val c`, then `k + 2 ≤ x ≤ k ^ 2 - k - 1`, `4 ≤ (ngopm k).primeNeighborCount c`,
and both `(ngopm k).cyclePeriod` and `(ngopm k).activeCycleLength` are even (Section 4). -/
theorem even_cycleLength_of_mid_col_quad_primes {k : ℕ} (hk3 : 3 ≤ k)
    {c : Fin k × Fin k} (hr1 : 0 < c.1.val) (hr2 : c.1.val + 1 < k)
    (hmid : IsMiddleColumnCell k c)
    (hp₁ : ((ngopm k).val c - 1).Prime) (hp₂ : ((ngopm k).val c + 1).Prime)
    (hp₃ : ((ngopm k).val c - k).Prime) (hp₄ : ((ngopm k).val c + k).Prime) :
    k + 2 ≤ (ngopm k).val c ∧ (ngopm k).val c ≤ k ^ 2 - k - 1 ∧
    4 ≤ (ngopm k).primeNeighborCount c ∧
    Even (ngopm k).cyclePeriod ∧ Even (ngopm k).activeCycleLength := by
  set x := (ngopm k).val c
  have hx : x = 1 + c.1.val * k + c.2.val := ngopm_val_of_mid_col hmid.2
  have hx_low : k + 2 ≤ x := by
    have := hp₃.two_le
    omega
  have hx_high : x ≤ k ^ 2 - k - 1 := by
    have hmul : (c.1.val + 2) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have hmul2 : c.1.val * k + k + k = (c.1.val + 2) * k := by ring
    have hsq : k ^ 2 = k * k := sq k
    have hmid2 := hmid.2
    omega
  have hc2_lt : c.2.val + 1 < k := by
    have hmid2 := hmid.2
    omega
  obtain ⟨hqL, hqR, hqU, hqD, hcard4, himg⟩ := ngopm_val_neighbors_of_mid_col hk3 hr1 hr2 hmid.2
  set S : Finset (Fin k × Fin k) :=
    {(c.1, ⟨c.2.val - 1, by omega⟩), (c.1, ⟨c.2.val + 1, hc2_lt⟩),
     (⟨c.1.val - 1, by omega⟩, c.2), (⟨c.1.val + 1, hr2⟩, c.2)}
  have hsub : S ⊆ (ngopm k).primeNeighbors c := by
    intro q hq
    refine (GopmGrid.mem_primeNeighbors_iff (ngopm k) c q).mpr ?_
    refine ⟨?_, ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    · have hv_mem : (ngopm k).val q ∈ ({x - 1, x + 1, x - k, x + k} : Finset ℕ) := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with h | h | h | h <;> rw [h] <;> assumption
  have hcnt4 : 4 ≤ (ngopm k).primeNeighborCount c := by
    rw [show (ngopm k).primeNeighborCount c = ((ngopm k).primeNeighbors c).card from
        GopmGrid.primeNeighborCount_def (ngopm k) c,
      ← hcard4]
    exact Finset.card_le_card hsub
  obtain ⟨hper, hact, _⟩ := theorem_4_2_even_cycleLength (ngopm k) ⟨c, hcnt4⟩
  exact ⟨hx_low, hx_high, hcnt4, hper, hact⟩

/-! ### Section 4: Prime-Quadruple Center Predicate, Table Verification, and Errata -/

/-- Search predicate from the Section 4 algorithm: `x` lies in `[k + 2, k^2 - k - 1]` and
`x - 1`, `x + 1`, `x - k`, and `x + k` are all prime (Section 4). -/
def IsPrimeQuadrupleCenter (k x : ℕ) : Prop :=
  k + 2 ≤ x ∧ x ≤ k ^ 2 - k - 1 ∧
    (x - 1).Prime ∧ (x + 1).Prime ∧ (x - k).Prime ∧ (x + k).Prime

lemma isPrimeQuadrupleCenter_def (k x : ℕ) :
    IsPrimeQuadrupleCenter k x =
      (k + 2 ≤ x ∧ x ≤ k ^ 2 - k - 1 ∧
        (x - 1).Prime ∧ (x + 1).Prime ∧ (x - k).Prime ∧ (x + k).Prime) := by
  unfold IsPrimeQuadrupleCenter; rfl

@[simp]
lemma isPrimeQuadrupleCenter_iff {k x : ℕ} :
    IsPrimeQuadrupleCenter k x ↔
      k + 2 ≤ x ∧ x ≤ k ^ 2 - k - 1 ∧
        (x - 1).Prime ∧ (x + 1).Prime ∧ (x - k).Prime ∧ (x + k).Prime := by
  rw [isPrimeQuadrupleCenter_def]

/-- Verification of all 24 prime `(p, x)` entries in the Section 4 table (`p = 5..101`, with
`p = 83` at row 21 where the source table prints `83 X 89`) (Section 4). -/
theorem primeQuadrupleCenter_table_verified :
    ∀ p x : ℕ, (p, x) ∈
      [(5, 12), (7, 12), (11, 18), (13, 18), (17, 30), (19, 42), (23, 30), (29, 42),
       (31, 42), (37, 42), (41, 60), (43, 60), (47, 60), (53, 60), (59, 72), (61, 102),
       (67, 72), (71, 102), (73, 240), (79, 102), (83, 150), (89, 102), (97, 102), (101, 138)] →
      p.Prime ∧ IsPrimeQuadrupleCenter p x := by
  intro p x hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [isPrimeQuadrupleCenter_iff]
    norm_num

lemma IsMiddleColumnCell.val_sub_one_mod {k : ℕ} {c : Fin k × Fin k}
    (hmid : IsMiddleColumnCell k c) :
    2 * (((ngopm k).val c - 1) % k) + 1 = k := by
  have hc2 : c.2.val < k := c.2.isLt
  have hval : (ngopm k).val c = 1 + c.1.val * k + c.2.val := ngopm_val_of_mid_col hmid.2
  have hsub : (ngopm k).val c - 1 = c.1.val * k + c.2.val := by omega
  rw [hsub, Nat.mul_comm c.1.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2]
  exact hmid.2

/-- **Erratum 1 Witness (All 24 Section 4 Table Entries Sit Off the Middle Column)**:
Although the Section 4 search algorithm (`main.tex:183–196`) checks
`IsPrimeQuadrupleCenter p x` without enforcing the middle-column condition, **none** of the 24
`(p, x)` entries printed in the Section 4 table (`main.tex:204–250`, with row 21 corrected from
`83 X 89` to `83 X 83`) sits in the middle column of `ngopm p`. -/
theorem primeQuadrupleCenter_table_not_middleColumn :
    ∀ p x : ℕ, (p, x) ∈
      [(5, 12), (7, 12), (11, 18), (13, 18), (17, 30), (19, 42), (23, 30), (29, 42),
       (31, 42), (37, 42), (41, 60), (43, 60), (47, 60), (53, 60), (59, 72), (61, 102),
       (67, 72), (71, 102), (73, 240), (79, 102), (83, 150), (89, 102), (97, 102), (101, 138)] →
      ∀ c : Fin p × Fin p, (ngopm p).val c = x → ¬ IsMiddleColumnCell p c := by
  intro p x hmem c hval hmid
  have hmod := hmid.val_sub_one_mod
  rw [hval] at hmod
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  omega

/-- **Erratum 1 Witness (`p = 2`)**: No `x` satisfies `2 + 1 ≤ x ≤ 2 ^ 2 - 2 - 1` with
`x - 1, x + 1, x - 2, x + 2` prime, falsifying the universal prime claim in Section 4. -/
theorem not_exists_primeQuadrupleCenter_two :
    ¬ ∃ x : ℕ, 2 + 1 ≤ x ∧ x ≤ 2 ^ 2 - 2 - 1 ∧
      (x - 1).Prime ∧ (x + 1).Prime ∧ (x - 2).Prime ∧ (x + 2).Prime := by
  rintro ⟨x, h1, h2, _⟩
  omega

/-- **Erratum 1 Witness (`p = 3`)**: No `x` satisfies `3 + 1 ≤ x ≤ 3 ^ 2 - 3 - 1` with
`x - 1, x + 1, x - 3, x + 3` prime, falsifying the universal prime claim in Section 4. -/
theorem not_exists_primeQuadrupleCenter_three :
    ¬ ∃ x : ℕ, 3 + 1 ≤ x ∧ x ≤ 3 ^ 2 - 3 - 1 ∧
      (x - 1).Prime ∧ (x + 1).Prime ∧ (x - 3).Prime ∧ (x + 3).Prime := by
  rintro ⟨x, h1, h2, hp₁, _, hp₃, _⟩
  have hcases : x = 4 ∨ x = 5 := by omega
  rcases hcases with rfl | rfl
  · norm_num at hp₃
  · norm_num at hp₁

private lemma ngopm_val_eq_formula (n : ℕ) (c : Fin n × Fin n) :
    (ngopm n).val c =
      1 + (c.1.val * n + if Even c.1.val then c.2.val else n - 1 - c.2.val) := by
  rw [ngopm_val, snakeIndex_def]

/-- **Erratum 1 Witness (`5 × 5` off-middle-column entry `x = 12`)**: In `ngopm 5`, `x = 12`
satisfies `IsPrimeQuadrupleCenter 5 12` and sits at cell `(2, 1)`, which is NOT in the middle
column (`2 * 1 + 1 ≠ 5`), has neither `7` nor `17` as a Moore neighbor, and has only `3` prime
neighbors (whereas cell `(3, 2)` has value `18`, lies in the middle column, and has `4` prime
neighbors) (Section 4). -/
theorem dim5_val12_not_middleColumn :
    let c12 : Fin 5 × Fin 5 := (⟨2, by omega⟩, ⟨1, by omega⟩)
    let c18 : Fin 5 × Fin 5 := (⟨3, by omega⟩, ⟨2, by omega⟩)
    (ngopm 5).val c12 = 12 ∧
    IsPrimeQuadrupleCenter 5 12 ∧
    ¬ IsMiddleColumnCell 5 c12 ∧
    (∀ q ∈ mooreNeighbors 5 c12, (ngopm 5).val q ≠ 7 ∧ (ngopm 5).val q ≠ 17) ∧
    (ngopm 5).primeNeighborCount c12 = 3 ∧
    (ngopm 5).val c18 = 18 ∧
    IsMiddleColumnCell 5 c18 ∧
    IsPrimeQuadrupleCenter 5 18 ∧
    (ngopm 5).primeNeighborCount c18 = 4 := by
  intro c12 c18
  have hcnt12 : (ngopm 5).primeNeighborCount c12 = 3 := by
    rw [← maskPrimeNeighborCount_eq_primeNeighborCount (ngopm 5) c12]
    decide
  have hcnt18 : (ngopm 5).primeNeighborCount c18 = 4 := by
    rw [← maskPrimeNeighborCount_eq_primeNeighborCount (ngopm 5) c18]
    decide
  refine ⟨?_, ?_, ?_, ?_, hcnt12, ?_, ?_, ?_, hcnt18⟩
  · rw [ngopm_val_eq_formula]; dsimp [c12]; decide
  · rw [isPrimeQuadrupleCenter_iff]; norm_num
  · simp [c12]
  · intro q hq
    rw [mem_mooreNeighbors_iff] at hq
    rw [ngopm_val_eq_formula]
    revert q
    decide
  · rw [ngopm_val_eq_formula]; dsimp [c18]; decide
  · rw [isMiddleColumnCell_iff]; dsimp [c18]; decide
  · rw [isPrimeQuadrupleCenter_iff]; norm_num

/-- **Erratum 1 Witness (`7 × 7` has no middle-column prime quadruple)**: Although the table
prints `7 X 7 | 12` (which sits off the middle column at `(1, 2)`), no middle-column cell `c` in
`ngopm 7` satisfies `IsPrimeQuadrupleCenter 7 ((ngopm 7).val c)` (Section 4). -/
theorem dim7_no_middleColumn_quad :
    ¬ ∃ c : Fin 7 × Fin 7, IsMiddleColumnCell 7 c ∧ IsPrimeQuadrupleCenter 7 ((ngopm 7).val c) := by
  rintro ⟨⟨r, col⟩, hmid, hquad⟩
  rw [isMiddleColumnCell_iff] at hmid
  dsimp only at hmid
  rw [isPrimeQuadrupleCenter_iff] at hquad
  have hr : r.val < 7 := r.isLt
  have hcol : col.val = 3 := by omega
  have hr_cases :
      r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 ∨ r.val = 5 ∨ r.val = 6 := by
    omega
  rcases hr_cases with h | h | h | h | h | h | h
  · have hc_eq : (r, col) = ((0 : Fin 7), (3 : Fin 7)) := by ext <;> simp [h, hcol]
    rw [hc_eq, ngopm_val_eq_formula] at hquad; revert hquad; decide
  · have hc_eq : (r, col) = ((1 : Fin 7), (3 : Fin 7)) := by ext <;> simp [h, hcol]
    rw [hc_eq, ngopm_val_eq_formula] at hquad; revert hquad; decide
  · have hc_eq : (r, col) = ((2 : Fin 7), (3 : Fin 7)) := by ext <;> simp [h, hcol]
    rw [hc_eq, ngopm_val_eq_formula] at hquad; revert hquad; decide
  · have hc_eq : (r, col) = ((3 : Fin 7), (3 : Fin 7)) := by ext <;> simp [h, hcol]
    rw [hc_eq, ngopm_val_eq_formula] at hquad; revert hquad; decide
  · have hc_eq : (r, col) = ((4 : Fin 7), (3 : Fin 7)) := by ext <;> simp [h, hcol]
    rw [hc_eq, ngopm_val_eq_formula] at hquad; revert hquad; decide
  · have hc_eq : (r, col) = ((5 : Fin 7), (3 : Fin 7)) := by ext <;> simp [h, hcol]
    rw [hc_eq, ngopm_val_eq_formula] at hquad; revert hquad; decide
  · have hc_eq : (r, col) = ((6 : Fin 7), (3 : Fin 7)) := by ext <;> simp [h, hcol]
    rw [hc_eq, ngopm_val_eq_formula] at hquad; revert hquad; decide

/-! ### Section 4: Conditional Infinitude via Dickson's and Prime $k$-Tuples Conjectures -/

/-- Leading coefficients `(24, 84, 84, 60, 108)` of the middle-column prime-quadruple linear forms
(Section 4). -/
def midColQuadCoeff : Fin 5 → ℕ := ![24, 84, 84, 60, 108]

/-- Constant terms `(5, 17, 19, 13, 23)` of the middle-column prime-quadruple linear forms
(Section 4). -/
def midColQuadConst : Fin 5 → ℤ := ![5, 17, 19, 13, 23]

/-- The 5-tuple of linear forms `(24m + 5, 84m + 17, 84m + 19, 60m + 13, 108m + 23)` is admissible
in the sense of `PrimeTuples.IsAdmissibleLinearTuple` (Section 4). -/
theorem isAdmissibleLinearTuple_midColQuad :
    PrimeTuples.IsAdmissibleLinearTuple midColQuadCoeff midColQuadConst := by
  refine ⟨fun i : Fin 5 ↦ by fin_cases i <;> decide, fun (i j : Fin 5) hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [midColQuadCoeff, midColQuadConst]
  · refine PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const
      midColQuadCoeff midColQuadConst fun p hp hdvd ↦ ?_
    refine ⟨1, le_rfl, fun hdiv1 ↦ ?_⟩
    have hconst : (∏ i : Fin 5, midColQuadConst i) = 5 * 17 * 19 * 13 * 23 := by
      simp [midColQuadConst, Fin.prod_univ_five]
    have hval1 : (∏ i : Fin 5, ((midColQuadCoeff i : ℤ) * (1 : ℤ) + midColQuadConst i)) =
        29 * 101 * 103 * 73 * 131 := by
      simp [midColQuadCoeff, midColQuadConst, Fin.prod_univ_five]
    rw [hconst] at hdvd
    simp only [Nat.cast_one] at hdiv1
    rw [hval1] at hdiv1
    have hdvd_nat : p ∣ 5 * 17 * 19 * 13 * 23 := Int.ofNat_dvd.mp hdvd
    have hcases : p = 5 ∨ p = 17 ∨ p = 19 ∨ p = 13 ∨ p = 23 := by
      rcases hp.dvd_mul.mp hdvd_nat with h1 | h23
      · rcases hp.dvd_mul.mp h1 with h2 | h13
        · rcases hp.dvd_mul.mp h2 with h3 | h19
          · rcases hp.dvd_mul.mp h3 with h5 | h17
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
            · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h19)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h23))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num at hdiv1

/-- **Conditional Infinitude under Dickson's Conjecture**: Assuming `PrimeTuples.DicksonConjecture`,
there exist infinitely many prime dimensions `p` for which `ngopm p` has a middle-column cell with
at least `4` prime neighbors and hence even cycle period and active cycle length (Section 4). -/
theorem infinite_even_cycleLength_prime_dim_of_dickson (hD : PrimeTuples.DicksonConjecture) :
    {p : ℕ | p.Prime ∧ ∃ c : Fin p × Fin p,
      IsMiddleColumnCell p c ∧ 4 ≤ (ngopm p).primeNeighborCount c ∧
      Even (ngopm p).cyclePeriod ∧ Even (ngopm p).activeCycleLength}.Infinite := by
  have hadm := isAdmissibleLinearTuple_midColQuad
  have hS := hD 5 midColQuadCoeff midColQuadConst hadm.pos hadm.hasNoFixedPrimeDivisor
  have himg : ((fun m : ℕ ↦ 24 * m + 5) ''
      {m : ℕ | 1 ≤ m ∧ ∀ i : Fin 5,
        0 < (midColQuadCoeff i : ℤ) * (m : ℤ) + midColQuadConst i ∧
        Prime ((midColQuadCoeff i : ℤ) * (m : ℤ) + midColQuadConst i)}).Infinite :=
    hS.image (fun m₁ _ m₂ _ h ↦ by omega)
  refine himg.mono ?_
  rintro p ⟨m, ⟨hm1, hm_prime⟩, rfl⟩
  have hp_nat : ∀ i : Fin 5, (midColQuadCoeff i * m + (midColQuadConst i).toNat).Prime := by
    intro i
    have hi := (PrimeTuples.pos_and_prime_iff_pos_and_natAbs_prime _).mp (hm_prime i) |>.2
    have hcast : ((midColQuadCoeff i : ℤ) * (m : ℤ) + midColQuadConst i).natAbs =
        midColQuadCoeff i * m + (midColQuadConst i).toNat := by
      fin_cases i <;> dsimp [midColQuadCoeff, midColQuadConst] <;> omega
    rwa [hcast] at hi
  have hp0 : (24 * m + 5).Prime := by simpa [midColQuadCoeff, midColQuadConst] using hp_nat 0
  have hp1 : (84 * m + 17).Prime := by simpa [midColQuadCoeff, midColQuadConst] using hp_nat 1
  have hp2 : (84 * m + 19).Prime := by simpa [midColQuadCoeff, midColQuadConst] using hp_nat 2
  have hp3 : (60 * m + 13).Prime := by simpa [midColQuadCoeff, midColQuadConst] using hp_nat 3
  have hp4 : (108 * m + 23).Prime := by simpa [midColQuadCoeff, midColQuadConst] using hp_nat 4
  set k := 24 * m + 5
  have hk_odd : Odd k := ⟨12 * m + 2, by omega⟩
  have hk3 : 3 ≤ k := by omega
  let c : Fin k × Fin k := (⟨3, by omega⟩, ⟨12 * m + 2, by omega⟩)
  have hmid : IsMiddleColumnCell k c := ⟨hk_odd, by dsimp [c]; omega⟩
  have hval : (ngopm k).val c = 84 * m + 18 := by
    rw [ngopm_val_of_mid_col hmid.2]
    dsimp [c, k]
    ring
  have hq1 : ((ngopm k).val c - 1).Prime := by rw [hval]; simpa using hp1
  have hq2 : ((ngopm k).val c + 1).Prime := by rw [hval]; simpa using hp2
  have hq3 : ((ngopm k).val c - k).Prime := by
    have : (ngopm k).val c - k = 60 * m + 13 := by rw [hval]; dsimp [k]; omega
    rwa [this]
  have hq4 : ((ngopm k).val c + k).Prime := by
    have : (ngopm k).val c + k = 108 * m + 23 := by rw [hval]; dsimp [k]; omega
    rwa [this]
  obtain ⟨_, _, hcnt4, hper, hact⟩ :=
    even_cycleLength_of_mid_col_quad_primes hk3 (by dsimp [c]; omega) (by dsimp [c]; omega)
      hmid hq1 hq2 hq3 hq4
  exact ⟨hp0, c, hmid, hcnt4, hper, hact⟩

/-- **Conditional Infinitude under the Prime `k`-Tuples Conjecture**: Assuming
`PrimeTuples.PrimeKTuplesConjecture`, there exist infinitely many NGOPM dimensions `n` with even
cycle period and even active cycle length (Section 4). -/
theorem infinite_even_cycleLength_of_primeKTuples (hPKT : PrimeTuples.PrimeKTuplesConjecture) :
    {n : ℕ | Even (ngopm n).cyclePeriod ∧ Even (ngopm n).activeCycleLength}.Infinite := by
  refine (infinite_even_cycleLength_prime_dim_of_dickson
    (PrimeTuples.PrimeKTuplesConjecture.dicksonConjecture hPKT)).mono ?_
  rintro p ⟨_, _, _, _, hper, hact⟩
  exact ⟨hper, hact⟩

/-! ### Section 4: Universal Checkerboard Parity and Theorem 4.4 -/

/-- **Universal Checkerboard Parity (Even)**: For every dimension `n` (even or odd) and every
cell `c`, `(ngopm n).val c` is even if and only if `c.1.val + c.2.val` is odd (Section 4). -/
theorem ngopm_val_even_iff (n : ℕ) (c : Fin n × Fin n) :
    Even ((ngopm n).val c) ↔ Odd (c.1.val + c.2.val) := by
  rw [ngopm_val, snakeIndex_def]
  have hc2 := c.2.isLt
  split_ifs with he
  · rcases he with ⟨a, ha⟩
    obtain ⟨m, hm⟩ : ∃ m, a * n = m := ⟨a * n, rfl⟩
    have hmul : (a + a) * n = m + m := by rw [← hm]; ring
    constructor
    · rintro ⟨b, hb⟩
      rw [ha, hmul] at hb
      rw [ha]
      exact ⟨a + b - (m + 1), by omega⟩
    · rintro ⟨b, hb⟩
      rw [ha] at hb
      rw [ha, hmul]
      exact ⟨m + b + 1 - a, by omega⟩
  · rw [Nat.not_even_iff_odd] at he
    rcases he with ⟨a, ha⟩
    obtain ⟨m, hm⟩ : ∃ m, a * n = m := ⟨a * n, rfl⟩
    have hmul : (2 * a + 1) * n = 2 * m + n := by rw [← hm]; ring
    have ham : a ≤ m := by
      rw [← hm]
      exact Nat.le_mul_of_pos_right a (by omega)
    constructor
    · rintro ⟨b, hb⟩
      rw [ha, hmul] at hb
      rw [ha]
      exact ⟨a + (m + n - b), by omega⟩
    · rintro ⟨b, hb⟩
      rw [ha] at hb
      rw [ha, hmul]
      exact ⟨m + n + a - b, by omega⟩

/-- **Universal Checkerboard Parity (Odd)**: For every dimension `n` (even or odd) and every
cell `c`, `(ngopm n).val c` is odd if and only if `c.1.val + c.2.val` is even (Section 4). -/
theorem ngopm_val_odd_iff (n : ℕ) (c : Fin n × Fin n) :
    Odd ((ngopm n).val c) ↔ Even (c.1.val + c.2.val) := by
  rw [← Nat.not_even_iff_odd, ngopm_val_even_iff, Nat.not_odd_iff_even]

/-- Every non-boundary cell in `ngopm n` (for ALL `n`, even or odd!) has exactly `4` Moore
neighbors carrying odd numbers (Section 4, correcting the parity count in Theorem 4.4). -/
theorem card_odd_mooreNeighbors_of_not_isBoundaryCell {n : ℕ} {c : Fin n × Fin n}
    (hc : ¬ IsBoundaryCell n c) :
    ((mooreNeighbors n c).filter fun q ↦ Odd ((ngopm n).val q)).card = 4 := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := not_isBoundaryCell_iff.mp hc
  let r0 : Fin n := ⟨c.1.val - 1, by omega⟩
  let r2 : Fin n := ⟨c.1.val + 1, by omega⟩
  let c0 : Fin n := ⟨c.2.val - 1, by omega⟩
  let c2 : Fin n := ⟨c.2.val + 1, by omega⟩
  let L_even : List (Fin n × Fin n) := [(r0, c0), (r0, c2), (r2, c0), (r2, c2)]
  let L_odd : List (Fin n × Fin n) := [(r0, c.2), (c.1, c0), (c.1, c2), (r2, c.2)]
  have hinj : Function.Injective (fun p : Fin n × Fin n ↦ (p.1.val, p.2.val)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2)
  have hnodup_even : L_even.Nodup := by
    rw [← List.nodup_map_iff hinj]
    simp only [L_even, List.map_cons, List.map_nil, r0, r2, c0, c2, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, Prod.mk.injEq,
      not_or, not_and]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> intro <;> omega
  have hnodup_odd : L_odd.Nodup := by
    rw [← List.nodup_map_iff hinj]
    simp only [L_odd, List.map_cons, List.map_nil, r0, r2, c0, c2, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, Prod.mk.injEq,
      not_or, not_and]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> intro <;> omega
  have hfilt :
      ((mooreNeighbors n c).filter fun q ↦ Odd ((ngopm n).val q)) =
        (mooreNeighbors n c).filter fun q : Fin n × Fin n ↦ Even (q.1.val + q.2.val) := by
    apply Finset.filter_congr
    intro q _
    exact ngopm_val_odd_iff n q
  rw [hfilt]
  by_cases hsum : Even (c.1.val + c.2.val)
  · have hset :
        ((mooreNeighbors n c).filter fun q : Fin n × Fin n ↦ Even (q.1.val + q.2.val)) =
          L_even.toFinset := by
      apply Finset.ext
      intro q
      rw [Finset.mem_filter, mem_mooreNeighbors_iff, List.mem_toFinset]
      simp only [L_even, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
      dsimp [r0, r2, c0, c2]
      rcases hsum with ⟨t, ht⟩
      constructor
      · rintro ⟨⟨hne, hqr, hqc⟩, ⟨u, hu⟩⟩
        have h1 : q.1.val = c.1.val - 1 ∨ q.1.val = c.1.val ∨ q.1.val = c.1.val + 1 := by omega
        have h2 : q.2.val = c.2.val - 1 ∨ q.2.val = c.2.val ∨ q.2.val = c.2.val + 1 := by omega
        have hodd_u : q.1.val + q.2.val = 2 * u := by omega
        have heven_t : c.1.val + c.2.val = 2 * t := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exfalso; omega
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exfalso; omega
        · exfalso; exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
      · intro hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t - 1, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq; omega
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq; omega
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq; omega
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t + 1, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq; omega
    rw [hset]
    exact List.toFinset_card_of_nodup hnodup_even
  · rw [Nat.not_even_iff_odd] at hsum
    have hset :
        ((mooreNeighbors n c).filter fun q : Fin n × Fin n ↦ Even (q.1.val + q.2.val)) =
          L_odd.toFinset := by
      apply Finset.ext
      intro q
      rw [Finset.mem_filter, mem_mooreNeighbors_iff, List.mem_toFinset]
      simp only [L_odd, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
      dsimp [r0, r2, c0, c2]
      rcases hsum with ⟨t, ht⟩
      constructor
      · rintro ⟨⟨hne, hqr, hqc⟩, ⟨u, hu⟩⟩
        have h1 : q.1.val = c.1.val - 1 ∨ q.1.val = c.1.val ∨ q.1.val = c.1.val + 1 := by omega
        have h2 : q.2.val = c.2.val - 1 ∨ q.2.val = c.2.val ∨ q.2.val = c.2.val + 1 := by omega
        have hodd_u : q.1.val + q.2.val = 2 * u := by omega
        have hodd_t : c.1.val + c.2.val = 2 * t + 1 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · exfalso; omega
        · exact Or.inl ⟨h1, h2⟩
        · exfalso; omega
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exfalso; exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
        · exfalso; omega
      · intro hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq; omega
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq; omega
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t + 1, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq; omega
        · refine ⟨⟨fun heq ↦ ?_, by omega, by omega⟩, ⟨t + 1, by omega⟩⟩
          have := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq; omega
    rw [hset]
    exact List.toFinset_card_of_nodup hnodup_odd

/-- Every non-boundary cell in `ngopm n` (for ALL `n`, even or odd!) also has exactly `4` Moore
neighbors carrying even numbers (Section 4). -/
theorem card_even_mooreNeighbors_of_not_isBoundaryCell {n : ℕ} {c : Fin n × Fin n}
    (hc : ¬ IsBoundaryCell n c) :
    ((mooreNeighbors n c).filter fun q ↦ Even ((ngopm n).val q)).card = 4 := by
  have hfilt_odd :
      ((mooreNeighbors n c).filter fun q ↦ Odd ((ngopm n).val q)) =
        (mooreNeighbors n c).filter fun q : Fin n × Fin n ↦ Even (q.1.val + q.2.val) := by
    apply Finset.filter_congr
    intro q _
    exact ngopm_val_odd_iff n q
  have hfilt_even :
      ((mooreNeighbors n c).filter fun q ↦ Even ((ngopm n).val q)) =
        (mooreNeighbors n c).filter fun q : Fin n × Fin n ↦ ¬ Even (q.1.val + q.2.val) := by
    apply Finset.filter_congr
    intro q _
    rw [ngopm_val_even_iff n q, ← Nat.not_even_iff_odd]
  have hodd := card_odd_mooreNeighbors_of_not_isBoundaryCell hc
  rw [hfilt_odd] at hodd
  rw [hfilt_even]
  have hsum := Finset.card_filter_add_card_filter_not
    (fun q : Fin n × Fin n ↦ Even (q.1.val + q.2.val)) (s := mooreNeighbors n c)
  have htot := card_mooreNeighbors_of_not_isBoundaryCell hc
  rw [htot] at hsum
  have hodd' :
      ((mooreNeighbors n c).filter fun q : Fin n × Fin n ↦ Even (q.1.val + q.2.val)).card = 4 :=
    hodd
  have heven' :
      ((mooreNeighbors n c).filter
        fun q : Fin n × Fin n ↦ ¬ Even (q.1.val + q.2.val)).card = 4 := by
    omega
  exact heven'

/-- For `3 ≤ n`, cell `(0, 1)` carries `2` in `ngopm n`, and among non-boundary **odd** cells `c`
only `(1, 1)` has `(0, 1)` as a Moore neighbor (whereas `(1, 2)` is even for `4 ≤ n`)
(Section 4). -/
theorem mem_mooreNeighbors_two_of_not_isBoundaryCell {n : ℕ} (hn : 3 ≤ n) {c : Fin n × Fin n}
    (hc : ¬ IsBoundaryCell n c) (hodd : Odd ((ngopm n).val c)) :
    (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ mooreNeighbors n c ↔ c.1.val = 1 ∧ c.2.val = 1 := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := not_isBoundaryCell_iff.mp hc
  have heven_sum : Even (c.1.val + c.2.val) := (ngopm_val_odd_iff n c).mp hodd
  rw [mem_mooreNeighbors_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    dsimp only at h1 h2
    simp only [Nat.cast_zero, Nat.cast_one] at h1 h2
    have h1' : Int.natAbs (0 - (c.1.val : ℤ)) ≤ 1 := h1
    have h2' : Int.natAbs (1 - (c.2.val : ℤ)) ≤ 1 := h2
    rcases heven_sum with ⟨t, ht⟩
    omega
  · rintro ⟨hc1, hc2⟩
    refine ⟨fun heq ↦ ?_, ?_, ?_⟩
    · have hv := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
      dsimp only at hv
      omega
    · dsimp only
      change Int.natAbs ((0 : ℤ) - (c.1.val : ℤ)) ≤ 1
      omega
    · dsimp only
      change Int.natAbs ((1 : ℤ) - (c.2.val : ℤ)) ≤ 1
      omega

/-- **Erratum 2 (Counterexample to Theorem 4.4(1))**: In `ngopm 8` (`Even 8`), cell `(1, 3)`
is non-boundary, holds the odd number `13`, does NOT have `2` as any of its eight Moore neighbors,
and yet gets excited on day `1` because it has three odd prime neighbors (`3, 5, 19`)
(Section 4, Theorem 4.4(1)). -/
theorem theorem_4_4_part1_counterexample_dim8 :
    let c : Fin 8 × Fin 8 := (⟨1, by omega⟩, ⟨3, by omega⟩)
    Even (ngopm 8).dim ∧
    ¬ IsBoundaryCell 8 c ∧
    (ngopm 8).val c = 13 ∧
    Odd ((ngopm 8).val c) ∧
    (∀ q ∈ mooreNeighbors 8 c, (ngopm 8).val q ≠ 2) ∧
    (ngopm 8).primeNeighborCount c = 3 ∧
    (ngopm 8).state 1 c = true := by
  intro c
  have hcnt : (ngopm 8).primeNeighborCount c = 3 := by
    rw [← maskPrimeNeighborCount_eq_primeNeighborCount (ngopm 8) c]
    decide
  refine ⟨by decide, by decide, ?_, ?_, ?_, hcnt, ?_⟩
  · rw [ngopm_val_eq_formula]; decide
  · rw [ngopm_val_eq_formula]; decide
  · intro q hq
    rw [mem_mooreNeighbors_iff] at hq
    rw [ngopm_val_eq_formula]
    revert q
    decide
  · rw [GopmGrid.state_one_apply (ngopm 8) c, hcnt]
    decide

/-- **Erratum 2 (Positive Uniform Day-1 Excitation Probability in `ngopm 8`)**: Among the
non-boundary odd cells of `ngopm 8` not adjacent to `2`, strictly more than zero (`c = (1, 3)`
at least) become excited on day `1`, so the uniform probability is strictly positive rather than
zero (Section 4, Theorem 4.4(1)). -/
theorem theorem_4_4_part1_dim8_positive_fraction :
    let eligible : Set (Fin 8 × Fin 8) :=
      {c | ¬ IsBoundaryCell 8 c ∧ Odd ((ngopm 8).val c) ∧
        ∀ q ∈ mooreNeighbors 8 c, (ngopm 8).val q ≠ 2}
    0 < eligible.ncard ∧
      0 < (({c ∈ eligible | (ngopm 8).state 1 c = true}).ncard : ℝ) / eligible.ncard := by
  intro eligible
  obtain ⟨_, hnb, _, hodd, hno2, _, hst⟩ := theorem_4_4_part1_counterexample_dim8
  let c : Fin 8 × Fin 8 := (⟨1, by omega⟩, ⟨3, by omega⟩)
  have hmem_el : c ∈ eligible := ⟨hnb, hodd, hno2⟩
  have hmem_ex : c ∈ {q ∈ eligible | (ngopm 8).state 1 q = true} := ⟨hmem_el, hst⟩
  have hel_pos : 0 < eligible.ncard :=
    (Set.ncard_pos (Set.toFinite eligible)).mpr ⟨c, hmem_el⟩
  have hex_pos : 0 < ({q ∈ eligible | (ngopm 8).state 1 q = true}).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hmem_ex⟩
  exact ⟨hel_pos, div_pos (Nat.cast_pos.mpr hex_pos) (Nat.cast_pos.mpr hel_pos)⟩

/-! ### Section 4: Theorem 4.4(2) — Odd-Prime PNT Density and Cramér Day-1 Model -/

/-- Number of odd primes `p ≤ x` (Section 4, proof of Theorem 4.4(2)). -/
@[expose] noncomputable def oddPrimeCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ Odd p).card

lemma oddPrimeCount_def (x : ℝ) :
    oddPrimeCount x = ((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ ↦ p.Prime ∧ Odd p).card :=
  rfl

lemma oddPrimeCount_eq_primeTupleCount (x : ℝ) :
    oddPrimeCount x = PrimeTuples.primeTupleCount (![2] : Fin 1 → ℕ) (![1] : Fin 1 → ℤ)
      ((x - 1) / 2) := by
  rw [oddPrimeCount_def, PrimeTuples.primeTupleCount_eq_card_natPrime]
  by_cases hx : x < 1
  · have h1 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
    have h2 : ⌊(x - 1) / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp [h1, h2]
  · push Not at hx
    refine Finset.card_bij (fun m _ ↦ 2 * m + 1) ?_ ?_ ?_ |>.symm
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm0 := hm.2 0
      simp only [Matrix.cons_val_zero] at hm0
      have hp : (2 * m + 1).Prime := by
        have hprime := hm0.2
        push_cast at hprime
        have hcast : ((2 : ℤ) * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
        rwa [hcast] at hprime
      have hm_le : (m : ℝ) ≤ (x - 1) / 2 :=
        (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by linarith))
      have hp_le : 2 * m + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact ⟨⟨by omega, hp_le⟩, hp, ⟨m, rfl⟩⟩
    · intro m₁ _ m₂ _ h
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp.2.2 with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        have := hp.2.1.two_le
        omega
      have hp_le : (2 * m + 1 : ℝ) ≤ x := by
        exact_mod_cast (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (by linarith))
      refine ⟨m, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hm1, Nat.le_floor (by linarith)⟩, fun i ↦ ?_⟩
      fin_cases i
      dsimp only [Matrix.cons_val_zero]
      push_cast
      have hcast : ((2 : ℤ) * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
      rw [hcast]
      exact ⟨by omega, hp.2.1⟩

private lemma isAdmissibleLinearTuple_two_one :
    PrimeTuples.IsAdmissibleLinearTuple (![2] : Fin 1 → ℕ) (![1] : Fin 1 → ℤ) := by
  refine ⟨fun i ↦ by fin_cases i; decide, fun i j _ ↦ by fin_cases i; fin_cases j; rfl, ?_⟩
  refine PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const _ _ fun p hp hdvd ↦ ?_
  have hprod : (∏ i : Fin 1, (![1] : Fin 1 → ℤ) i) = 1 := by simp
  rw [hprod] at hdvd
  have hp1 := Int.eq_one_of_dvd_one (Nat.cast_nonneg p) hdvd
  have hp2 := hp.two_le
  omega

/-- **PNT Density of Odd Primes**: Normalized by `x / 2` odd numbers in `[1, x]`, the density of
odd primes is asymptotic to `2 / Real.log x` as `x → ∞` (Section 4, proof of Theorem 4.4(2)). -/
theorem oddPrimeCount_density_tendsto :
    Tendsto (fun x : ℝ ↦ ((oddPrimeCount x : ℝ) / (x / 2)) / (2 / Real.log x))
      atTop (𝓝 1) := by
  have hequiv := PrimeTuples.satisfiesPrimeTupleAsymptotic_fin_one isAdmissibleLinearTuple_two_one
  let Y : ℝ → ℝ := fun x ↦ (x - 1) / 2
  have hY_atTop : Tendsto Y atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
  have hratio_Y :
      Tendsto (fun y : ℝ ↦
        (PrimeTuples.primeTupleCount (![2] : Fin 1 → ℕ) (![1] : Fin 1 → ℤ) y : ℝ) /
          (((![2] : Fin 1 → ℕ) 0 : ℝ) / (Nat.totient ((![2] : Fin 1 → ℕ) 0) : ℝ) *
            y / (Real.log y) ^ 1))
        atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      simp only [Matrix.cons_val_zero, Nat.cast_ofNat, Nat.totient_two, Nat.cast_one,
        div_one, pow_one]
      exact (div_pos (mul_pos zero_lt_two (by linarith)) (Real.log_pos hy)).ne')).mp hequiv
  have hcomp :
      Tendsto (fun x : ℝ ↦ (oddPrimeCount x : ℝ) / ((x - 1) / Real.log ((x - 1) / 2)))
        atTop (𝓝 1) := by
    refine (hratio_Y.comp hY_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
    dsimp only [Function.comp_apply, Pi.div_apply, Y]
    rw [oddPrimeCount_eq_primeTupleCount]
    simp only [Matrix.cons_val_zero, Nat.cast_ofNat, Nat.totient_two, Nat.cast_one, div_one,
      pow_one]
    have hlog0 : Real.log ((x - 1) / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hx1 : x - 1 ≠ 0 := by linarith
    field_simp
  have hlin : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - 1 / x) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log x / Real.log ((x - 1) / 2)) atTop (𝓝 1) := by
    have hhalf : Tendsto (fun x : ℝ ↦ Real.log ((x - 1) / 2) / Real.log x) atTop (𝓝 1) := by
      have harg : Tendsto (fun x : ℝ ↦ ((x - 1) / 2) / x) atTop (𝓝 (1 / 2)) := by
        have := hlin.div_const (2 : ℝ)
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      have hlog_q :
          Tendsto (fun x : ℝ ↦ Real.log (((x - 1) / 2) / x)) atTop (𝓝 (Real.log (1 / 2))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp harg
      have hdiv : Tendsto (fun x : ℝ ↦ Real.log (((x - 1) / 2) / x) / Real.log x) atTop (𝓝 0) :=
        hlog_q.div_atTop Real.tendsto_log_atTop
      have hsum : Tendsto (fun x : ℝ ↦ (1 : ℝ) + Real.log (((x - 1) / 2) / x) / Real.log x)
          atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hdiv
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
      have hx0 : x ≠ 0 := by linarith
      have hx1_pos : 0 < x - 1 := by linarith
      have hq0 : ((x - 1) / 2) / x ≠ 0 := by positivity
      have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hlog_prod : Real.log ((x - 1) / 2) = Real.log x + Real.log (((x - 1) / 2) / x) := by
        rw [← Real.log_mul hx0 hq0, mul_div_cancel₀ _ hx0]
      rw [hlog_prod, add_div, div_self hlogx]
    simpa using (hhalf.inv₀ one_ne_zero).congr fun _ ↦ inv_div _ _
  have hprod :
      Tendsto (fun x : ℝ ↦
        ((oddPrimeCount x : ℝ) / ((x - 1) / Real.log ((x - 1) / 2))) *
          ((x - 1) / x) * (Real.log x / Real.log ((x - 1) / 2)))
        atTop (𝓝 (1 * 1 * 1)) :=
    (hcomp.mul hlin).mul hlog_ratio
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogy : Real.log ((x - 1) / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp

/-- Cramér independent-Bernoulli day-1 excitation probability `4 p^3 (1 - p) + p^4` for a
non-boundary cell with `4` odd neighbors each prime independently with probability `p`
(Section 4, proof of Theorem 4.4(2)). -/
def cramerExciteProb (p : ℝ) : ℝ :=
  4 * p ^ 3 * (1 - p) + p ^ 4

lemma cramerExciteProb_def (p : ℝ) :
    cramerExciteProb p = 4 * p ^ 3 * (1 - p) + p ^ 4 := by
  unfold cramerExciteProb; rfl

@[simp]
lemma cramerExciteProb_apply (p : ℝ) :
    cramerExciteProb p = 4 * p ^ 3 * (1 - p) + p ^ 4 := by
  rw [cramerExciteProb_def]

lemma cramerExciteProb_eq_sub (p : ℝ) :
    cramerExciteProb p = 4 * p ^ 3 - 3 * p ^ 4 := by
  rw [cramerExciteProb_def]
  ring

lemma cramerExciteProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ cramerExciteProb p := by
  rw [cramerExciteProb_def]
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

lemma cramerExciteProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cramerExciteProb p ≤ 1 := by
  have hfac : 1 - cramerExciteProb p = (1 - p) ^ 2 * (1 + 2 * p + 3 * p ^ 2) := by
    rw [cramerExciteProb_def]
    ring
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ 1 + 2 * p + 3 * p ^ 2 := by positivity
  have hpos : 0 ≤ (1 - p) ^ 2 * (1 + 2 * p + 3 * p ^ 2) := by positivity
  linarith

private lemma sum_fin_succ_bool {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    ∑ f : Fin (n + 1) → Bool, h f =
      ∑ b : Bool, ∑ f' : Fin n → Bool, h (Fin.cons b f') := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool) h, Fintype.sum_prod_type]
  rfl

private lemma sum_fin4_bool (g : (Fin 4 → Bool) → ℝ) :
    ∑ f : Fin 4 → Bool, g f =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, g ![b0, b1, b2, b3] := by
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun b0 _ ↦ ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun b1 _ ↦ ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun b2 _ ↦ ?_
  rw [sum_fin_succ_bool]
  refine Finset.sum_congr rfl fun b3 _ ↦ ?_
  rw [Fintype.sum_unique]
  congr 1

/-- Summing the independent Bernoulli(`p`) joint probability over all configurations in
`Fin 4 → Bool` with at least `3` true entries yields `cramerExciteProb p = 4 p^3 (1 - p) + p^4`
(Section 4, proof of Theorem 4.4(2)). -/
theorem sum_bernoulli_ge_three_eq_cramerExciteProb (p : ℝ) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin 4 → Bool ↦
        3 ≤ (Finset.univ.filter fun i ↦ f i = true).card),
      ∏ i : Fin 4, (if f i then p else 1 - p) = cramerExciteProb p := by
  rw [Finset.sum_filter, sum_fin4_bool]
  simp only [Fintype.sum_bool, Fin.prod_univ_four, Finset.card_filter, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    ite_true]
  norm_num
  ring

/-- For `3 ≤ n`, cell `(0, 1)` carries `2` in `ngopm n`, so every cell `c` not adjacent to
`(0, 1)` has all its prime Moore neighbors among its odd-valued Moore neighbors (Section 4,
Theorem 4.4(2)). -/
theorem primeNeighbors_subset_odd_mooreNeighbors_of_not_adj_two {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n × Fin n} (hno2 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∉ mooreNeighbors n c) :
    (ngopm n).primeNeighbors c ⊆ (mooreNeighbors n c).filter fun q ↦ Odd ((ngopm n).val q) := by
  intro q hq
  have hq' : q ∈ mooreNeighbors n c ∧ ((ngopm n).val q).Prime :=
    (GopmGrid.mem_primeNeighbors_iff (ngopm n) c q).mp hq
  refine Finset.mem_filter.mpr ⟨hq'.1, ?_⟩
  rcases hq'.2.eq_two_or_odd with h2 | hodd
  · exfalso
    let twoCell : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hval2 : (ngopm n).val twoCell = 2 := by
      rw [ngopm_val, snakeIndex_even_row twoCell (⟨0, rfl⟩)]
      simp [twoCell]
    have hq_eq : q = twoCell := ngopm_val_injective n (h2.trans hval2.symm)
    exact hno2 (by simpa [twoCell, hq_eq] using hq'.1)
  · exact Nat.odd_iff.mpr hodd

/-- Under the Cramér model assigning independent Bernoulli(`p`) primality to each of the `4`
odd Moore neighbors of a non-boundary cell `c` in `ngopm n`, the day-1 excitation probability
equals `cramerExciteProb p = 4 p^3 (1 - p) + p^4` (Section 4, proof of Theorem 4.4(2)). -/
theorem cramerExciteProb_cell_eq {n : ℕ} {c : Fin n × Fin n} (hc : ¬ IsBoundaryCell n c)
    (p : ℝ) :
    let oddNbrs := (mooreNeighbors n c).filter fun q ↦ Odd ((ngopm n).val q)
    ∑ f ∈ Finset.univ.filter (fun f : oddNbrs → Bool ↦
        3 ≤ (Finset.univ.filter fun q ↦ f q = true).card),
      ∏ q : oddNbrs, (if f q then p else 1 - p) = cramerExciteProb p := by
  classical
  intro oddNbrs
  have hcard : oddNbrs.card = 4 := card_odd_mooreNeighbors_of_not_isBoundaryCell hc
  let e : oddNbrs ≃ Fin 4 := Finset.equivFinOfCardEq hcard
  let F : (Fin 4 → Bool) ≃ (oddNbrs → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hF_apply : ∀ (g : Fin 4 → Bool) (q : oddNbrs), F g q = g (e q) := by
    intro g q
    rfl
  have hF_card : ∀ g : Fin 4 → Bool,
      (Finset.univ.filter fun q : oddNbrs ↦ F g q = true).card =
        (Finset.univ.filter fun i : Fin 4 ↦ g i = true).card := by
    intro g
    refine Finset.card_bij (fun q _ ↦ e q) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF_apply] at hq ⊢
      exact hq
    · intro q₁ _ q₂ _ h
      exact e.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      rw [hF_apply, e.apply_symm_apply]
      exact hi
  have hF_prod : ∀ g : Fin 4 → Bool,
      ∏ q : oddNbrs, (if F g q then p else 1 - p) =
        ∏ i : Fin 4, (if g i then p else 1 - p) := by
    intro g
    refine Fintype.prod_equiv e _ _ fun q ↦ ?_
    rw [hF_apply]
  rw [← sum_bernoulli_ge_three_eq_cramerExciteProb p]
  symm
  refine Finset.sum_bij (fun g _ ↦ F g) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [hF_card g]
    exact hg
  · intro g₁ _ g₂ _ h
    exact F.injective h
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨F.symm f, ?_, F.apply_symm_apply f⟩
    rw [← hF_card (F.symm f), F.apply_symm_apply f]
    exact hf
  · intro g _
    exact (hF_prod g).symm

/-- For every `n ≥ 4`, `ngopm n` contains both a non-boundary odd cell and a non-boundary even
cell (Section 4, Theorem 4.4(2)). -/
theorem exists_nonBoundary_even_and_odd_cells {n : ℕ} (hn : 4 ≤ n) :
    ∃ c_even c_odd : Fin n × Fin n,
      ¬ IsBoundaryCell n c_even ∧ Even ((ngopm n).val c_even) ∧
      ¬ IsBoundaryCell n c_odd ∧ Odd ((ngopm n).val c_odd) := by
  let ce : Fin n × Fin n := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let co : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  refine ⟨ce, co, ?_, ?_, ?_, ?_⟩
  · rw [not_isBoundaryCell_iff]; dsimp [ce]; omega
  · rw [ngopm_val_even_iff]; dsimp [ce]; decide
  · rw [not_isBoundaryCell_iff]; dsimp [co]; omega
  · rw [ngopm_val_odd_iff]; dsimp [co]; decide

/-- **Theorem 4.4(2) (Cramér Day-1 Excitation Probability Equality)**: For any two non-boundary
cells `c₁` and `c₂` in `ngopm n` (in particular, any non-boundary even cell and non-boundary odd
cell in an odd-dimensional `ngopm n` with `n ≥ 5`), their Cramér independent-Bernoulli(`p`)
day-1 excitation probabilities over odd Moore neighbors coincide and equal `cramerExciteProb p`
(Section 4, Theorem 4.4(2)). -/
theorem theorem_4_4_part2_cramer_same_prob {n : ℕ} {c₁ c₂ : Fin n × Fin n}
    (hc₁ : ¬ IsBoundaryCell n c₁) (hc₂ : ¬ IsBoundaryCell n c₂) (p : ℝ) :
    (∑ f ∈ Finset.univ.filter (fun f :
        ((mooreNeighbors n c₁).filter fun q ↦ Odd ((ngopm n).val q)) → Bool ↦
          3 ≤ (Finset.univ.filter fun q ↦ f q = true).card),
      ∏ q, (if f q then p else 1 - p)) =
    (∑ f ∈ Finset.univ.filter (fun f :
        ((mooreNeighbors n c₂).filter fun q ↦ Odd ((ngopm n).val q)) → Bool ↦
          3 ≤ (Finset.univ.filter fun q ↦ f q = true).card),
      ∏ q, (if f q then p else 1 - p)) := by
  rw [cramerExciteProb_cell_eq hc₁ p, cramerExciteProb_cell_eq hc₂ p]

/-- **Deterministic Finite-Grid Mismatch on `5 × 5`**: Although the Cramér heuristic assigns the
same day-1 excitation probability to interior odd and even cells in odd dimensions, in `ngopm 5`
only `4` of the `5` interior odd cells get excited on day `1` (`(3, 1)` carries `19` with only `2`
prime neighbors `{11, 23}`), whereas all `4` interior even cells get excited on day `1`, giving
unequal deterministic day-1 excitation fractions `4 / 5 ≠ 4 / 4` (Section 4, Theorem 4.4(2)). -/
theorem dim5_interior_day1_fraction_mismatch :
    let interior := Finset.univ.filter fun c : Fin 5 × Fin 5 ↦ ¬ IsBoundaryCell 5 c
    let oddInterior := interior.filter fun c ↦ Odd ((ngopm 5).val c)
    let evenInterior := interior.filter fun c ↦ Even ((ngopm 5).val c)
    oddInterior.card = 5 ∧
    (oddInterior.filter fun c ↦ (ngopm 5).state 1 c = true).card = 4 ∧
    evenInterior.card = 4 ∧
    (evenInterior.filter fun c ↦ (ngopm 5).state 1 c = true).card = 4 ∧
    ((4 : ℝ) / 5 ≠ (4 : ℝ) / 4) := by
  dsimp only
  have hint :
      (Finset.univ.filter fun c : Fin 5 × Fin 5 ↦ ¬ IsBoundaryCell 5 c) =
        Finset.univ.filter fun c : Fin 5 × Fin 5 ↦
          ¬ (c.1.val = 0 ∨ c.1.val + 1 = 5 ∨ c.2.val = 0 ∨ c.2.val + 1 = 5) :=
    Finset.filter_congr fun c _ ↦ not_congr isBoundaryCell_iff
  have hodd :
      ((Finset.univ.filter fun c : Fin 5 × Fin 5 ↦ ¬ IsBoundaryCell 5 c).filter
          fun c ↦ Odd ((ngopm 5).val c)) =
        (Finset.univ.filter fun c : Fin 5 × Fin 5 ↦
          ¬ (c.1.val = 0 ∨ c.1.val + 1 = 5 ∨ c.2.val = 0 ∨ c.2.val + 1 = 5)).filter
          fun c : Fin 5 × Fin 5 ↦
            (1 + (c.1.val * 5 + if Even c.1.val then c.2.val else 5 - 1 - c.2.val)) % 2 = 1 := by
    rw [hint]
    apply Finset.filter_congr
    intro c _
    have hval : (ngopm 5).val c =
        1 + (c.1.val * 5 + if Even c.1.val then c.2.val else 5 - 1 - c.2.val) :=
      ngopm_val_eq_formula 5 c
    rw [Nat.odd_iff, hval]
  have heven :
      ((Finset.univ.filter fun c : Fin 5 × Fin 5 ↦ ¬ IsBoundaryCell 5 c).filter
          fun c ↦ Even ((ngopm 5).val c)) =
        (Finset.univ.filter fun c : Fin 5 × Fin 5 ↦
          ¬ (c.1.val = 0 ∨ c.1.val + 1 = 5 ∨ c.2.val = 0 ∨ c.2.val + 1 = 5)).filter
          fun c : Fin 5 × Fin 5 ↦
            (1 + (c.1.val * 5 + if Even c.1.val then c.2.val else 5 - 1 - c.2.val)) % 2 = 0 := by
    rw [hint]
    apply Finset.filter_congr
    intro c _
    have hval : (ngopm 5).val c =
        1 + (c.1.val * 5 + if Even c.1.val then c.2.val else 5 - 1 - c.2.val) :=
      ngopm_val_eq_formula 5 c
    rw [Nat.even_iff, hval]
  rw [hodd, heven]
  simp only [GopmGrid.state_one_apply, ← maskPrimeNeighborCount_eq_primeNeighborCount]
  refine ⟨by decide, by decide, by decide, by decide, by norm_num⟩

end Papers.arxiv_2111_01374
