module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Marc A. Schweitzer, Lukas
   Troska, "A Dimension-Oblivious Domain Decomposition Method Based on Space-Filling Curves",
   arXiv:2110.11211, https://arxiv.org/abs/2110.11211, DOI: https://doi.org/10.1137/21m1454481.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Grid Combination Technique, Anisotropic Subproblem Counts, and Doubly Parallel Load Balance

Formalizes Section 2 (`intro.tex`) and the combination-technique scaling identities of Section 4.3
(`experiments.tex`) from M. Griebel, M. A. Schweitzer, and L. Troska, *"A dimension-oblivious
domain decomposition method based on space-filling curves"*, SISC 2023 (`arXiv:2110.11211v3`) under
standard Lean axioms:

1. **Anisotropic level layers and combination formula**: positive multi-index level sets
   `Papers.arxiv_2110_11211.combiLayerLevels` with `|l|₁ = L + (d - 1) - i`, downward-closed
   sparse-grid index set `Papers.arxiv_2110_11211.sparseGridLevels`, exact stars-and-bars
   subproblem count `binom(L + d - 2 - i, d - 1)`, the combination operator
   `Papers.arxiv_2110_11211.combinationFormula`, inclusion–exclusion exactness on hierarchical
   surpluses, and constant reproduction (with `L = 0` sharpness).
2. **Grid degrees of freedom**: boundary-inclusive grid size
   `Papers.arxiv_2110_11211.boundaryGridDOF` (`∏_j (2^{l_j} + 1)`) and interior Dirichlet grid
   size `Papers.arxiv_2110_11211.interiorGridDOF` (`∏_j (2^{l_j} - 1)`), with sharp two-sided
   `O(2^{L + d - 1 - i})` bounds on each layer.
3. **Doubly parallel domain-decomposition load balance**: processor assignment
   `Papers.arxiv_2110_11211.layerProcessors` (`P = P̂ · 2^{d - 1 - i}`), `(d, i)`-independent
   approximate subdomain load `2^L / P̂`, sharp per-core load ratio bounds for `N(d, i) / P(d, i)`,
   the `256`-processor level cap `L ≤ 17 - d`, the closed-form falling-factorial polynomial
   identity for `Papers.arxiv_2110_11211.totalSubdomains`, exact evaluations at `L = 20` for
   `d = 1, ..., 6`, and comparison with the `d = 6, L = 19` value.

## Main declarations

- `Papers.arxiv_2110_11211.combiLayerLevels`, `Papers.arxiv_2110_11211.card_combiLayerLevels`
- `Papers.arxiv_2110_11211.sparseGridLevels`, `Papers.arxiv_2110_11211.positiveSublevels`,
  `Papers.arxiv_2110_11211.combinationFormula`,
  `Papers.arxiv_2110_11211.combinationFormula_hierarchical_surplus`,
  `Papers.arxiv_2110_11211.combinationFormula_const`,
  `Papers.arxiv_2110_11211.combinationFormula_zero_level`
- `Papers.arxiv_2110_11211.boundaryGridDOF`,
  `Papers.arxiv_2110_11211.boundaryGridDOF_bounds_of_mem_layer`,
  `Papers.arxiv_2110_11211.interiorGridDOF`,
  `Papers.arxiv_2110_11211.interiorGridDOF_bounds_of_mem_layer`
- `Papers.arxiv_2110_11211.layerProcessors`, `Papers.arxiv_2110_11211.approxSubdomainLoad_eq`,
  `Papers.arxiv_2110_11211.boundaryGridDOF_div_layerProcessors_bounds`,
  `Papers.arxiv_2110_11211.interiorGridDOF_div_layerProcessors_bounds`,
  `Papers.arxiv_2110_11211.forall_layerProcessors_le_two_pow_eight_iff`
- `Papers.arxiv_2110_11211.totalSubdomains`,
  `Papers.arxiv_2110_11211.totalSubdomains_eq_sum_choose`,
  `Papers.arxiv_2110_11211.totalSubdomains_cast_rat_eq_falling_factorial`,
  `Papers.arxiv_2110_11211.totalSubdomains_twenty_values`,
  `Papers.arxiv_2110_11211.totalSubdomains_six_twenty_ne_table_claim`,
  `Papers.arxiv_2110_11211.totalSubdomains_six_nineteen`

## Source correspondence

- `intro.tex`:
  - Lines 20–27, ``: `combiLayerLevels`, `combinationFormula`,
    `combinationFormula_hierarchical_surplus`, `combinationFormula_const`.
  - Lines 38–44, ``: `card_combiLayerLevels`, `boundaryGridDOF`,
    `boundaryGridDOF_bounds_of_mem_layer`.
  - Lines 45–52 & 77, ``: `layerProcessors`, `approxSubdomainLoad_eq`,
    `boundaryGridDOF_div_layerProcessors_bounds`, `interiorGridDOF_div_layerProcessors_bounds`,
    `totalSubdomains`, `totalSubdomains_eq_sum_choose`,
    `totalSubdomains_cast_rat_eq_falling_factorial`.
  - Lines 53–67, ``: `totalSubdomains_twenty_values`,
    `totalSubdomains_six_twenty_ne_table_claim`, `totalSubdomains_six_nineteen`.
- `method.tex`:
  - Lines 122–125, ``: `interiorGridDOF`, `interiorGridDOF_bounds_of_mem_layer`.
- `experiments.tex`:
  - Lines 237–239 (`P̂ = 2^{L - 8}` and `L_{max, d} = 17 - d`):
    `forall_layerProcessors_le_two_pow_eight_iff`.

## Formalization Notes

In `intro.tex` (line 64, ``, `arXiv:2110.11211v3`), for
`L = 20` (lines 53, 55), the `d = 6` column lists `1,754,744 · P̂`, whereas the closed-form formula
on line 50 evaluates at `d = 6, L = 20` to `2,233,216 · P̂` (`1,754,744 · P̂` is the exact value at
`d = 6, L = 19`). Verified in `Papers.arxiv_2110_11211.totalSubdomains_twenty_values`,
`Papers.arxiv_2110_11211.totalSubdomains_six_twenty_ne_table_claim`, and
`Papers.arxiv_2110_11211.totalSubdomains_six_nineteen`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2110_11211

/-! ### 1. Positive Level Simplices and Binomial Helpers -/

section CombinatorialHelpers

private def posSumSet (d S : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 S).filter fun l ↦ ∑ j, l j = S

private lemma mem_posSumSet {d S : ℕ} {l : Fin d → ℕ} :
    l ∈ posSumSet d S ↔ (∀ j, 1 ≤ l j) ∧ ∑ j, l j = S := by
  simp only [posSumSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ (h1 j).1, h2⟩, fun ⟨hpos, hsum⟩ ↦ ⟨fun j ↦ ⟨hpos j, ?_⟩, hsum⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun k _ ↦ Nat.zero_le (l k)) (Finset.mem_univ j)

private lemma sum_range_choose_hockey_stick (N k : ℕ) :
    (∑ m ∈ Finset.range N, m.choose k) = N.choose (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma card_posSumSet {d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S) :
    (posSumSet d S).card = (S - 1).choose (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction m generalizing S with
  | zero =>
    simp only [Nat.reduceAdd, Nat.sub_self, Nat.choose_zero_right]
    have heq : posSumSet 1 S = {fun _ ↦ S} := by
      ext l
      rw [mem_posSumSet, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩
        ext i
        rw [Fin.eq_zero i]
        simpa using hsum
      · rintro rfl
        exact ⟨fun _ ↦ hS, by simp⟩
    rw [heq, Finset.card_singleton]
  | succ m ih =>
    let d' := m + 1
    change (posSumSet (d' + 1) S).card = (S - 1).choose d'
    by_cases hS1 : S = 1
    · subst hS1
      have hempty : posSumSet (d' + 1) 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl
        rw [mem_posSumSet] at hl
        have hge : d' + 1 ≤ ∑ j : Fin (d' + 1), l j := by
          calc d' + 1 = ∑ _ : Fin (d' + 1), 1 := by simp
            _ ≤ ∑ j : Fin (d' + 1), l j := Finset.sum_le_sum fun j _ ↦ hl.1 j
        omega
      rw [hempty, Finset.card_empty]
      simp [d']
    · have hbij : (posSumSet (d' + 1) S).card =
          ((Finset.Icc 1 (S - 1)).sigma fun a ↦ posSumSet d' (S - a)).card := by
        refine Finset.card_bij (fun l _ ↦ ⟨l 0, fun j ↦ l j.succ⟩) ?_ ?_ ?_
        · intro l hl
          rw [mem_posSumSet] at hl
          rw [Finset.mem_sigma, Finset.mem_Icc, mem_posSumSet]
          have htail_pos : 1 ≤ ∑ j : Fin d', l j.succ := by
            have h0 : (0 : Fin d') ∈ Finset.univ := Finset.mem_univ _
            exact le_trans (hl.1 (Fin.succ 0))
              (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (l j.succ)) h0)
          have hsplit : l 0 + ∑ j : Fin d', l j.succ = S := by
            simpa [Fin.sum_univ_succ] using hl.2
          refine ⟨⟨hl.1 0, by dsimp only; omega⟩, fun j ↦ hl.1 j.succ, by dsimp only; omega⟩
        · intro l₁ _ l₂ _ heq
          rw [Sigma.mk.inj_iff] at heq
          rcases heq with ⟨h0, htail⟩
          have htail' : (fun j : Fin d' ↦ l₁ j.succ) = fun j : Fin d' ↦ l₂ j.succ :=
            eq_of_heq htail
          ext i
          exact Fin.cases h0 (fun j ↦ congr_fun htail' j) i
        · rintro ⟨a, t⟩ hmem
          rw [Finset.mem_sigma, Finset.mem_Icc, mem_posSumSet] at hmem
          rcases hmem with ⟨⟨ha1, ha2⟩, htpos, htsum⟩
          dsimp only at ha1 ha2 htpos htsum
          refine ⟨Fin.cons a t, ?_, ?_⟩
          · rw [mem_posSumSet]
            refine ⟨fun i ↦ Fin.cases ha1 htpos i, ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · simp
      rw [hbij, Finset.card_sigma]
      have hsum_eq : (∑ a ∈ Finset.Icc 1 (S - 1), (posSumSet d' (S - a)).card) =
          ∑ r ∈ Finset.range (S - 1), r.choose (d' - 1) := by
        refine Finset.sum_bij (fun a _ ↦ S - 1 - a) ?_ ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_Icc] at ha
          rw [Finset.mem_range]; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_Icc] at ha₁ ha₂; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          refine ⟨S - 1 - r, ?_, ?_⟩
          · rw [Finset.mem_Icc]; omega
          · omega
        · intro a ha
          rw [Finset.mem_Icc] at ha
          change (posSumSet (m + 1) (S - a)).card = (S - 1 - a).choose (m + 1 - 1)
          rw [ih (by omega : 1 ≤ S - a) (by omega : 1 ≤ m + 1)]
          have hsub : S - a - 1 = S - 1 - a := by omega
          rw [hsub]
      rw [hsum_eq, sum_range_choose_hockey_stick]
      simp [d']

private lemma alternating_choose_sum_eq_one (m R : ℕ) :
    (∑ i ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ i * (m.choose i : ℤ) * ((R + m - i).choose m : ℤ)) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (∑ i ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ i * ((m + 1).choose i : ℤ) * ((R + (m + 1) - i).choose (m + 1) : ℤ)) =
        (∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ i * (m.choose i : ℤ) * ((R + (m + 1) - i).choose (m + 1) : ℤ)) +
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (j + 1) * (m.choose j : ℤ) * ((R + m - j).choose (m + 1) : ℤ)) := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hpascal : ∀ j ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℤ) *
              ((R + (m + 1) - (j + 1)).choose (m + 1) : ℤ) =
          (-1 : ℤ) ^ (j + 1) * (m.choose (j + 1) : ℤ) * ((R + m - j).choose (m + 1) : ℤ) +
          (-1 : ℤ) ^ (j + 1) * (m.choose j : ℤ) * ((R + m - j).choose (m + 1) : ℤ) := by
        intro j _
        have hsub : R + (m + 1) - (j + 1) = R + m - j := by omega
        rw [hsub, Nat.choose_succ_succ m j]
        push_cast
        ring
      rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
      have hfirst :
          (∑ x ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (x + 1) * (m.choose (x + 1) : ℤ) * ((R + m - x).choose (m + 1) : ℤ)) +
            ((R + (m + 1)).choose (m + 1) : ℤ) =
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ i * (m.choose i : ℤ) * ((R + (m + 1) - i).choose (m + 1) : ℤ) := by
        conv_lhs => rw [Finset.sum_range_succ _ m]
        conv_rhs => rw [Finset.sum_range_succ' _ m]
        have hzero : m.choose (m + 1) = 0 := Nat.choose_succ_self m
        have h0 : (-1 : ℤ) ^ 0 * (m.choose 0 : ℤ) * ((R + (m + 1) - 0).choose (m + 1) : ℤ) =
            ((R + (m + 1)).choose (m + 1) : ℤ) := by simp
        rw [hzero, h0]
        have hcongr :
            (∑ k ∈ Finset.range m,
              (-1 : ℤ) ^ (k + 1) * (m.choose (k + 1) : ℤ) * ((R + m - k).choose (m + 1) : ℤ)) =
            ∑ k ∈ Finset.range m,
              (-1 : ℤ) ^ (k + 1) * (m.choose (k + 1) : ℤ) *
                ((R + (m + 1) - (k + 1)).choose (m + 1) : ℤ) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hk : R + (m + 1) - (k + 1) = R + m - k := by omega
            rw [hk]
        rw [hcongr]
        push_cast
        ring
      linarith
    rw [hsplit, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((R + (m + 1) - j).choose (m + 1) : ℤ) +
          (-1 : ℤ) ^ (j + 1) * (m.choose j : ℤ) * ((R + m - j).choose (m + 1) : ℤ) =
        (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((R + m - j).choose m : ℤ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hN : R + (m + 1) - j = (R + m - j) + 1 := by omega
      rw [hN, Nat.choose_succ_succ (R + m - j) m, pow_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm]
    exact ih

private lemma choose_mul_factorial_rat (m N : ℕ) :
    (N.choose m : ℚ) * (m.factorial : ℚ) = ∏ j ∈ Finset.range m, ((N : ℚ) - (j : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have hstep : (N.choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
        (N.choose m : ℚ) * ((N : ℚ) - (m : ℚ)) := by
      by_cases hNm : N < m
      · rw [Nat.choose_eq_zero_of_lt (by omega : N < m + 1), Nat.choose_eq_zero_of_lt hNm]
        simp
      · push Not at hNm
        have hq : ((N.choose (m + 1) * (m + 1) : ℕ) : ℚ) =
            ((N.choose m * (N - m) : ℕ) : ℚ) :=
          congrArg Nat.cast (Nat.choose_succ_right_eq N m)
        push_cast [Nat.cast_sub hNm] at hq ⊢
        exact hq
    calc (N.choose (m + 1) : ℚ) * (((m + 1) * m.factorial : ℕ) : ℚ)
        = ((N.choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ)) * (m.factorial : ℚ) := by
          push_cast; ring
      _ = (N.choose m : ℚ) * (m.factorial : ℚ) * ((N : ℚ) - (m : ℚ)) := by
          rw [hstep]; ring

end CombinatorialHelpers

/-! ### 2. Combination Technique Layers, Inclusion–Exclusion, and Constant Reproduction -/

/-- The finite set of positive multi-index level vectors `l : Fin d → ℕ` on layer `i` of the
`d`-dimensional combination technique at target level `L`, characterized by `∀ j, 1 ≤ l j` and
`∑ j, l j = L + d - 1 - i`. -/
def combiLayerLevels (d L i : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (L + d - 1 - i)).filter fun l ↦
    ∑ j, l j = L + d - 1 - i

theorem combiLayerLevels_def (d L i : ℕ) :
    combiLayerLevels d L i =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (L + d - 1 - i)).filter fun l ↦
        ∑ j, l j = L + d - 1 - i := by rfl

@[simp, grind =]
theorem mem_combiLayerLevels {d L i : ℕ} {l : Fin d → ℕ} :
    l ∈ combiLayerLevels d L i ↔ (∀ j, 1 ≤ l j) ∧ ∑ j, l j = L + d - 1 - i := by
  exact mem_posSumSet

/-- Exact stars-and-bars cardinality of layer `i` in the combination technique: for `1 ≤ d`,
`1 ≤ L`, and `i < d`, there are `Nat.choose (L + d - 2 - i) (d - 1)` anisotropic subproblems on
layer `i`. -/
theorem card_combiLayerLevels {d L i : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hi : i < d) :
    (combiLayerLevels d L i).card = (L + d - 2 - i).choose (d - 1) := by
  have hS : 1 ≤ L + d - 1 - i := by omega
  have hsub : L + d - 1 - i - 1 = L + d - 2 - i := by omega
  simpa only [combiLayerLevels, posSumSet, hsub] using card_posSumSet hd hS

/-- The downward-closed sparse-grid index simplex of positive multi-indices `k : Fin d → ℕ`
satisfying `∀ j, 1 ≤ k j` and `∑ j, k j ≤ L + d - 1`. -/
def sparseGridLevels (d L : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (L + d - 1)).filter fun k ↦
    ∑ j, k j ≤ L + d - 1

theorem sparseGridLevels_def (d L : ℕ) :
    sparseGridLevels d L =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (L + d - 1)).filter fun k ↦
        ∑ j, k j ≤ L + d - 1 := by rfl

@[simp, grind =]
theorem mem_sparseGridLevels {d L : ℕ} {k : Fin d → ℕ} :
    k ∈ sparseGridLevels d L ↔ (∀ j, 1 ≤ k j) ∧ ∑ j, k j ≤ L + d - 1 := by
  simp only [sparseGridLevels, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ (h1 j).1, h2⟩, fun ⟨hpos, hsum⟩ ↦ ⟨fun j ↦ ⟨hpos j, ?_⟩, hsum⟩⟩
  exact le_trans (Finset.single_le_sum (fun j' _ ↦ Nat.zero_le (k j')) (Finset.mem_univ j)) hsum

/-- The finite box `{k : Fin d → ℕ | ∀ j, 1 ≤ k j ∧ k j ≤ l j}` of positive multi-indices
dominated coordinatewise by `l`. -/
def positiveSublevels (d : ℕ) (l : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j : Fin d ↦ Finset.Icc 1 (l j)

theorem positiveSublevels_def (d : ℕ) (l : Fin d → ℕ) :
    positiveSublevels d l = Fintype.piFinset fun j : Fin d ↦ Finset.Icc 1 (l j) := by rfl

@[simp, grind =]
theorem mem_positiveSublevels {d : ℕ} {l k : Fin d → ℕ} :
    k ∈ positiveSublevels d l ↔ ∀ j, 1 ≤ k j ∧ k j ≤ l j := by
  simp [positiveSublevels]

/-- The sparse-grid combination operator
`u_L^{(c)} = ∑_{i = 0}^{d - 1} (-1)^i binom(d - 1, i) ∑_{|l|₁ = L + d - 1 - i} u_l`
valued in any additive commutative group `V`. -/
def combinationFormula {V : Type*} [AddCommGroup V] (d L : ℕ) (u : (Fin d → ℕ) → V) : V :=
  ∑ i ∈ Finset.range d,
    ((-1 : ℤ) ^ i * ((d - 1).choose i : ℤ)) • ∑ l ∈ combiLayerLevels d L i, u l

theorem combinationFormula_def {V : Type*} [AddCommGroup V] (d L : ℕ) (u : (Fin d → ℕ) → V) :
    combinationFormula d L u =
      ∑ i ∈ Finset.range d,
        ((-1 : ℤ) ^ i * ((d - 1).choose i : ℤ)) • ∑ l ∈ combiLayerLevels d L i, u l := by rfl

@[simp, grind =]
theorem combinationFormula_zero {V : Type*} [AddCommGroup V] (d L : ℕ) :
    combinationFormula d L (fun _ ↦ (0 : V)) = 0 := by
  simp [combinationFormula]

/-- Linearity of `combinationFormula` under pointwise addition. -/
theorem combinationFormula_add {V : Type*} [AddCommGroup V] (d L : ℕ)
    (u₁ u₂ : (Fin d → ℕ) → V) :
    combinationFormula d L (fun l ↦ u₁ l + u₂ l) =
      combinationFormula d L u₁ + combinationFormula d L u₂ := by
  simp only [combinationFormula, Finset.sum_add_distrib, zsmul_add]

private lemma card_layer_dominating {d L i : ℕ} {k : Fin d → ℕ} (hd : 1 ≤ d) (hi : i < d)
    (hk : k ∈ sparseGridLevels d L) :
    ((combiLayerLevels d L i).filter fun l ↦ ∀ j, k j ≤ l j).card =
      ((L + d - 1 - ∑ j, k j) + (d - 1) - i).choose (d - 1) := by
  rw [mem_sparseGridLevels] at hk
  rcases hk with ⟨hk_pos, hk_sum⟩
  let R := L + d - 1 - ∑ j, k j
  have hbij : ((combiLayerLevels d L i).filter fun l ↦ ∀ j, k j ≤ l j).card =
      (posSumSet d (R + d - i)).card := by
    refine Finset.card_bij (fun l _ j ↦ l j - k j + 1) ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter, mem_combiLayerLevels] at hl
      rw [mem_posSumSet]
      refine ⟨fun j ↦ by omega, ?_⟩
      have hterm : ∀ j : Fin d, (l j - k j + 1) + k j = l j + 1 := fun j ↦ by
        have := hl.2 j; omega
      have hsum1 : (∑ j : Fin d, (l j - k j + 1)) + ∑ j : Fin d, k j =
          (∑ j : Fin d, l j) + d := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin d, ((l j - k j + 1) + k j)
            = ∑ j : Fin d, (l j + 1) := Finset.sum_congr rfl fun j _ ↦ hterm j
          _ = (∑ j : Fin d, l j) + d := by simp [Finset.sum_add_distrib]
      have hl_sum := hl.1.2; omega
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_filter] at hl₁ hl₂; ext j
      have := congr_fun heq j; have := hl₁.2 j; have := hl₂.2 j; omega
    · intro m hm
      rw [mem_posSumSet] at hm
      refine ⟨fun j ↦ m j + k j - 1, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_combiLayerLevels]
        have hm_pos := hm.1
        refine ⟨⟨fun j ↦ by have := hm_pos j; have := hk_pos j; omega, ?_⟩,
          fun j ↦ by dsimp only; have := hm_pos j; omega⟩
        have hterm : ∀ j : Fin d, (m j + k j - 1) + 1 = m j + k j := fun j ↦ by
          have := hm_pos j; omega
        have hsum1 : (∑ j : Fin d, (m j + k j - 1)) + d =
            (∑ j : Fin d, m j) + ∑ j : Fin d, k j := by
          calc (∑ j : Fin d, (m j + k j - 1)) + d
              = ∑ j : Fin d, ((m j + k j - 1) + 1) := by simp [Finset.sum_add_distrib]
            _ = ∑ j : Fin d, (m j + k j) := Finset.sum_congr rfl fun j _ ↦ hterm j
            _ = (∑ j : Fin d, m j) + ∑ j : Fin d, k j := Finset.sum_add_distrib
        have hm_sum := hm.2; omega
      · ext j; dsimp only; have := hm.1 j; have := hk_pos j; omega
  rw [hbij, card_posSumSet hd (by omega)]
  have hsub : R + d - i - 1 = R + (d - 1) - i := by omega
  rw [hsub]

/-- **Hierarchical-surplus inclusion–exclusion exactness**: if each anisotropic subproblem solution
decomposes into hierarchical surpluses `u l = ∑_{1 ≤ k ≤ l} w k`, then for every `1 ≤ d` and `L : ℕ`
the combination formula equals the exact sparse-grid surplus sum
`∑_{k ∈ sparseGridLevels d L} w k`. -/
theorem combinationFormula_hierarchical_surplus {V : Type*} [AddCommGroup V] {d : ℕ}
    (hd : 1 ≤ d) (L : ℕ) (w : (Fin d → ℕ) → V) :
    combinationFormula d L (fun l ↦ ∑ k ∈ positiveSublevels d l, w k) =
      ∑ k ∈ sparseGridLevels d L, w k := by
  rw [combinationFormula_def]
  have hlayer_rew : ∀ i ∈ Finset.range d,
      ((-1 : ℤ) ^ i * ((d - 1).choose i : ℤ)) •
        (∑ l ∈ combiLayerLevels d L i, ∑ k ∈ positiveSublevels d l, w k) =
      ∑ k ∈ sparseGridLevels d L,
        ((-1 : ℤ) ^ i * ((d - 1).choose i : ℤ) *
          (((L + d - 1 - ∑ j, k j) + (d - 1) - i).choose (d - 1) : ℤ)) • w k := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsub : ∀ l ∈ combiLayerLevels d L i,
        (∑ k ∈ positiveSublevels d l, w k) =
        ∑ k ∈ sparseGridLevels d L, if ∀ j, k j ≤ l j then w k else 0 := by
      intro l hl
      rw [mem_combiLayerLevels] at hl
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      rw [mem_positiveSublevels, Finset.mem_filter, mem_sparseGridLevels]
      refine ⟨fun hk ↦ ⟨⟨fun j ↦ (hk j).1, ?_⟩, fun j ↦ (hk j).2⟩,
        fun ⟨⟨hk1, _⟩, hk2⟩ j ↦ ⟨hk1 j, hk2 j⟩⟩
      calc ∑ j, k j ≤ ∑ j, l j := Finset.sum_le_sum fun j _ ↦ (hk j).2
        _ = L + d - 1 - i := hl.2
        _ ≤ L + d - 1 := Nat.sub_le _ _
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, ← natCast_zsmul, smul_smul,
      card_layer_dominating hd hi hk]
  rw [Finset.sum_congr rfl hlayer_rew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]
  have hd1 : d - 1 + 1 = d := by omega
  have hcoef := alternating_choose_sum_eq_one (d - 1) (L + d - 1 - ∑ j, k j)
  rw [hd1] at hcoef
  rw [hcoef, one_smul]

/-- **Constant reproduction of the combination formula**: for all `1 ≤ d`, `1 ≤ L`, and `v : V`,
`combinationFormula d L (fun _ ↦ v) = v`. -/
theorem combinationFormula_const {V : Type*} [AddCommGroup V] {d L : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (v : V) :
    combinationFormula d L (fun _ ↦ v) = v := by
  let w : (Fin d → ℕ) → V := fun k ↦ if k = (fun _ ↦ 1) then v else 0
  have hu : ∀ i ∈ Finset.range d, ∀ l ∈ combiLayerLevels d L i,
      (∑ k ∈ positiveSublevels d l, w k) = v := by
    intro i _ l hl
    rw [mem_combiLayerLevels] at hl
    have hmem : (fun _ : Fin d ↦ 1) ∈ positiveSublevels d l := by
      rw [mem_positiveSublevels]
      exact fun j ↦ ⟨le_rfl, hl.1 j⟩
    simp [w, hmem]
  have hrew : combinationFormula d L (fun _ ↦ v) =
      combinationFormula d L (fun l ↦ ∑ k ∈ positiveSublevels d l, w k) := by
    rw [combinationFormula_def, combinationFormula_def]
    refine Finset.sum_congr rfl fun i hi ↦ congrArg _ ?_
    exact Finset.sum_congr rfl fun l hl ↦ (hu i hi l hl).symm
  rw [hrew, combinationFormula_hierarchical_surplus hd L w]
  have hmem_sg : (fun _ : Fin d ↦ 1) ∈ sparseGridLevels d L := by
    rw [mem_sparseGridLevels]
    exact ⟨fun _ ↦ le_rfl, by simp; omega⟩
  simp [w, hmem_sg]

/-- **Sharpness of `1 ≤ L` in constant reproduction**: at `L = 0` with `1 ≤ d`, every combination
layer is empty, so `combinationFormula d 0 u = 0` (and `combinationFormula d 0 (fun _ ↦ v) ≠ v`
for any `v ≠ 0` in a nontrivial additive group). -/
theorem combinationFormula_zero_level {V : Type*} [AddCommGroup V] {d : ℕ} (hd : 1 ≤ d)
    (u : (Fin d → ℕ) → V) :
    combinationFormula d 0 u = 0 := by
  rw [combinationFormula_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hempty : combiLayerLevels d 0 i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    rw [mem_combiLayerLevels] at hl
    have hge : d ≤ ∑ j : Fin d, l j := by
      calc d = ∑ _ : Fin d, 1 := by simp
        _ ≤ ∑ j : Fin d, l j := Finset.sum_le_sum fun j _ ↦ hl.1 j
    omega
  simp [hempty]

/-! ### 3. Anisotropic Grid Degrees of Freedom and Layer Bounds -/

/-- Boundary-inclusive degree-of-freedom count `N(d, i) = ∏_{j = 0}^{d - 1} (2^{l_j} + 1)` on an
anisotropic grid with level vector `l : Fin d → ℕ`. -/
def boundaryGridDOF {d : ℕ} (l : Fin d → ℕ) : ℕ :=
  ∏ j : Fin d, (2 ^ l j + 1)

theorem boundaryGridDOF_def {d : ℕ} (l : Fin d → ℕ) :
    boundaryGridDOF l = ∏ j : Fin d, (2 ^ l j + 1) := by rfl

@[simp]
theorem boundaryGridDOF_pos {d : ℕ} (l : Fin d → ℕ) : 0 < boundaryGridDOF l := by
  exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

/-- Interior Dirichlet degree-of-freedom count `N = ∏_{j = 0}^{d - 1} (2^{l_j} - 1)` on an
anisotropic grid with level vector `l : Fin d → ℕ`. -/
def interiorGridDOF {d : ℕ} (l : Fin d → ℕ) : ℕ :=
  ∏ j : Fin d, (2 ^ l j - 1)

theorem interiorGridDOF_def {d : ℕ} (l : Fin d → ℕ) :
    interiorGridDOF l = ∏ j : Fin d, (2 ^ l j - 1) := by rfl

private lemma prod_lt_prod_fin_nat {d : ℕ} (hd : 1 ≤ d) {f g : Fin d → ℕ}
    (hf_pos : ∀ j, 0 < f j) (hlt : ∀ j, f j < g j) :
    ∏ j : Fin d, f j < ∏ j : Fin d, g j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have htail_pos : 0 < ∏ j : Fin m, f j.succ := Finset.prod_pos fun j _ ↦ hf_pos j.succ
  have htail_le : ∏ j : Fin m, f j.succ ≤ ∏ j : Fin m, g j.succ :=
    Finset.prod_le_prod fun j _ ↦ (hlt j.succ).le
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hlt 0) htail_pos)
    (Nat.mul_le_mul_left (g 0) htail_le)

/-- Sharp two-sided `O(2^{L + d - 1 - i})` bounds for boundary-inclusive degrees of freedom on
combination layer `i`: for every `1 ≤ d` and `l ∈ combiLayerLevels d L i`,
`2 ^ (L + d - 1 - i) < boundaryGridDOF l` and
`2 ^ d * boundaryGridDOF l ≤ 3 ^ d * 2 ^ (L + d - 1 - i)`. -/
theorem boundaryGridDOF_bounds_of_mem_layer {d L i : ℕ} {l : Fin d → ℕ}
    (hd : 1 ≤ d) (hl : l ∈ combiLayerLevels d L i) :
    2 ^ (L + d - 1 - i) < boundaryGridDOF l ∧
      2 ^ d * boundaryGridDOF l ≤ 3 ^ d * 2 ^ (L + d - 1 - i) := by
  rw [mem_combiLayerLevels] at hl
  rcases hl with ⟨hl_pos, hl_sum⟩
  constructor
  · rw [← hl_sum, ← Finset.prod_pow_eq_pow_sum, boundaryGridDOF_def]
    exact prod_lt_prod_fin_nat hd (fun j ↦ Nat.two_pow_pos (l j)) fun j ↦ Nat.lt_succ_self _
  · calc 2 ^ d * boundaryGridDOF l
        = (∏ _ : Fin d, 2) * ∏ j : Fin d, (2 ^ l j + 1) := by simp [boundaryGridDOF_def]
      _ = ∏ j : Fin d, (2 * (2 ^ l j + 1)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ j : Fin d, (3 * 2 ^ l j) := by
          refine Finset.prod_le_prod fun j _ ↦ ?_
          have h2 : 2 ^ 1 ≤ 2 ^ l j := Nat.pow_le_pow_right (by decide) (hl_pos j)
          omega
      _ = (∏ _ : Fin d, 3) * ∏ j : Fin d, 2 ^ l j := Finset.prod_mul_distrib
      _ = 3 ^ d * 2 ^ (L + d - 1 - i) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, hl_sum]

/-- Sharp two-sided bounds for interior Dirichlet degrees of freedom on combination layer `i`:
for every `1 ≤ d` and `l ∈ combiLayerLevels d L i`, `interiorGridDOF l` is positive, bounded below
by `2 ^ (L - 1 - i)`, and strictly bounded above by `2 ^ (L + d - 1 - i)`. -/
theorem interiorGridDOF_bounds_of_mem_layer {d L i : ℕ} {l : Fin d → ℕ}
    (hd : 1 ≤ d) (hl : l ∈ combiLayerLevels d L i) :
    0 < interiorGridDOF l ∧
      2 ^ (L - 1 - i) ≤ interiorGridDOF l ∧
      interiorGridDOF l < 2 ^ (L + d - 1 - i) := by
  rw [mem_combiLayerLevels] at hl
  rcases hl with ⟨hl_pos, hl_sum⟩
  have hpos_factor : ∀ j : Fin d, 2 ^ (l j - 1) ≤ 2 ^ l j - 1 := fun j ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hl_pos j)
    rw [hm, Nat.add_sub_cancel, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  refine ⟨Finset.prod_pos fun j _ ↦ lt_of_lt_of_le (Nat.two_pow_pos _) (hpos_factor j), ?_, ?_⟩
  · have hsum_sub : ∑ j : Fin d, (l j - 1) = L - 1 - i := by
      have h1 : (∑ j : Fin d, (l j - 1)) + d = ∑ j : Fin d, l j := by
        calc (∑ j : Fin d, (l j - 1)) + d
            = ∑ j : Fin d, (l j - 1 + 1) := by simp [Finset.sum_add_distrib]
          _ = ∑ j : Fin d, l j := Finset.sum_congr rfl fun j _ ↦ by have := hl_pos j; omega
      omega
    rw [← hsum_sub, ← Finset.prod_pow_eq_pow_sum, interiorGridDOF_def]
    exact Finset.prod_le_prod fun j _ ↦ hpos_factor j
  · rw [← hl_sum, ← Finset.prod_pow_eq_pow_sum, interiorGridDOF_def]
    exact prod_lt_prod_fin_nat hd
      (fun j ↦ lt_of_lt_of_le (Nat.two_pow_pos _) (hpos_factor j))
      fun j ↦ Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

/-! ### 4. Doubly Parallel Subdomain Counts, Per-Core Load Balance, and Exact Evaluations -/

/-- Number of subdomains (processors/cores) `P = P̂ · 2^{d - 1 - i}` assigned to each combination
subproblem on layer `i`. -/
def layerProcessors (P_hat d i : ℕ) : ℕ :=
  P_hat * 2 ^ (d - 1 - i)

theorem layerProcessors_def (P_hat d i : ℕ) :
    layerProcessors P_hat d i = P_hat * 2 ^ (d - 1 - i) := by rfl

@[simp]
theorem layerProcessors_pos {P_hat : ℕ} (hP : 0 < P_hat) (d i : ℕ) :
    0 < layerProcessors P_hat d i := by
  exact Nat.mul_pos hP (Nat.two_pow_pos _)

/-- **Dimension- and layer-independent approximate subdomain load**: for `i < d` and `P_hat ≠ 0`,
`2^{L + d - 1 - i} / (P̂ · 2^{d - 1 - i}) = 2^L / P̂`. -/
theorem approxSubdomainLoad_eq {P_hat d L i : ℕ} (hP : P_hat ≠ 0) (hi : i < d) :
    ((2 : ℝ) ^ (L + d - 1 - i)) / (layerProcessors P_hat d i : ℝ) =
      ((2 : ℝ) ^ L) / (P_hat : ℝ) := by
  have hexp : L + d - 1 - i = L + (d - 1 - i) := by omega
  have hP_real : (P_hat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  have h2_real : (2 : ℝ) ^ (d - 1 - i) ≠ 0 := by positivity
  rw [layerProcessors_def, hexp, pow_add]; push_cast; field_simp

/-- Sharp per-core load bounds for boundary-inclusive grids on combination layer `i`: for `1 ≤ d`,
`i < d`, `P_hat ≠ 0`, and `l ∈ combiLayerLevels d L i`, the per-core load
`boundaryGridDOF l / layerProcessors P_hat d i` lies strictly above `2 ^ L / P_hat` and at most
`(3 / 2) ^ d * (2 ^ L / P_hat)`. -/
theorem boundaryGridDOF_div_layerProcessors_bounds {P_hat d L i : ℕ} {l : Fin d → ℕ}
    (hd : 1 ≤ d) (hi : i < d) (hP : P_hat ≠ 0) (hl : l ∈ combiLayerLevels d L i) :
    (2 : ℝ) ^ L / (P_hat : ℝ) < (boundaryGridDOF l : ℝ) / (layerProcessors P_hat d i : ℝ) ∧
      (boundaryGridDOF l : ℝ) / (layerProcessors P_hat d i : ℝ) ≤
        (3 / 2 : ℝ) ^ d * ((2 : ℝ) ^ L / (P_hat : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := boundaryGridDOF_bounds_of_mem_layer hd hl
  have hproc_pos : (0 : ℝ) < (layerProcessors P_hat d i : ℝ) := by
    exact_mod_cast layerProcessors_pos (Nat.pos_of_ne_zero hP) d i
  have hload := approxSubdomainLoad_eq (L := L) hP hi
  rw [← hload]
  refine ⟨div_lt_div_of_pos_right (by exact_mod_cast hlo) hproc_pos, ?_⟩
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hproc_pos.le
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d), mul_comm]
  exact_mod_cast hhi

/-- Sharp per-core load bounds for interior Dirichlet grids on combination layer `i`: for `1 ≤ d`,
`i < d`, `P_hat ≠ 0`, and `l ∈ combiLayerLevels d L i`, the per-core interior load
`interiorGridDOF l / layerProcessors P_hat d i` is at least `(1 / 2) ^ d * (2 ^ L / P_hat)` and
strictly below `2 ^ L / P_hat`. -/
theorem interiorGridDOF_div_layerProcessors_bounds {P_hat d L i : ℕ} {l : Fin d → ℕ}
    (hd : 1 ≤ d) (hi : i < d) (hP : P_hat ≠ 0) (hl : l ∈ combiLayerLevels d L i) :
    (1 / 2 : ℝ) ^ d * ((2 : ℝ) ^ L / (P_hat : ℝ)) ≤
        (interiorGridDOF l : ℝ) / (layerProcessors P_hat d i : ℝ) ∧
      (interiorGridDOF l : ℝ) / (layerProcessors P_hat d i : ℝ) <
        (2 : ℝ) ^ L / (P_hat : ℝ) := by
  obtain ⟨_, hlo, hhi⟩ := interiorGridDOF_bounds_of_mem_layer hd hl
  have hproc_pos : (0 : ℝ) < (layerProcessors P_hat d i : ℝ) := by
    exact_mod_cast layerProcessors_pos (Nat.pos_of_ne_zero hP) d i
  have hload := approxSubdomainLoad_eq (L := L) hP hi
  rw [← hload]
  refine ⟨?_, div_lt_div_of_pos_right (by exact_mod_cast hhi) hproc_pos⟩
  have hiL : d ≤ L + d - 1 - i := by
    rw [mem_combiLayerLevels] at hl
    calc d = ∑ _ : Fin d, 1 := by simp
      _ ≤ ∑ j : Fin d, l j := Finset.sum_le_sum fun j _ ↦ hl.1 j
      _ = L + d - 1 - i := hl.2
  have hexp : L + d - 1 - i = d + (L - 1 - i) := by omega
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hproc_pos.le
  rw [hexp, pow_add, one_div_pow, one_div, inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ d ≠ 0)]
  exact_mod_cast hlo

/-- **Finest admissible level under the `256`-core per-subproblem cap**: with `P̂ = 2^{L - 8}` for
`8 ≤ L` and `1 ≤ d`, every combination layer `i < d` uses at most `256 = 2^8` processors if and
only if `L ≤ 17 - d` (equivalently `L + d ≤ 17`). -/
theorem forall_layerProcessors_le_two_pow_eight_iff {d L : ℕ} (hd : 1 ≤ d) (hL : 8 ≤ L) :
    (∀ i < d, layerProcessors (2 ^ (L - 8)) d i ≤ 256) ↔ L + d ≤ 17 := by
  have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
  constructor
  · intro h
    have h0 := h 0 hd
    rw [layerProcessors_def, Nat.sub_zero, ← pow_add, h256,
      Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h0
    omega
  · intro hLd i hi
    rw [layerProcessors_def, ← pow_add, h256, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    omega

/-- Total number of subdomain problems across all subproblems of the `d`-dimensional combination
method at level `L` with parallelization factor `P_hat`. -/
def totalSubdomains (P_hat d L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, (combiLayerLevels d L i).card * layerProcessors P_hat d i

theorem totalSubdomains_def (P_hat d L : ℕ) :
    totalSubdomains P_hat d L =
      ∑ i ∈ Finset.range d, (combiLayerLevels d L i).card * layerProcessors P_hat d i := by rfl

/-- Explicit binomial-sum factorization of `totalSubdomains` for `1 ≤ d` and `1 ≤ L`. -/
theorem totalSubdomains_eq_sum_choose {P_hat d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    totalSubdomains P_hat d L =
      (∑ i ∈ Finset.range d, (L + d - 2 - i).choose (d - 1) * 2 ^ (d - 1 - i)) * P_hat := by
  rw [totalSubdomains_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [card_combiLayerLevels hd hL hi, layerProcessors_def]
  ring

/-- **Falling-factorial polynomial formula for total subdomain problems**: for all `1 ≤ d` and
`1 ≤ L`,
`(totalSubdomains P_hat d L : ℚ) = (P_hat / (d - 1)!) * ∑_{k = 0}^{d - 1} 2^{d - 1 - k}
  ∏_{i = 1}^{d - 1} (L + d - 1 - k - i)`. -/
theorem totalSubdomains_cast_rat_eq_falling_factorial {P_hat d L : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (totalSubdomains P_hat d L : ℚ) =
      ((P_hat : ℚ) / ((d - 1).factorial : ℚ)) *
        ∑ k ∈ Finset.range d,
          (2 : ℚ) ^ (d - 1 - k) *
            ∏ i ∈ Finset.Icc 1 (d - 1), ((L : ℚ) + (d : ℚ) - 1 - (k : ℚ) - (i : ℚ)) := by
  rw [totalSubdomains_eq_sum_choose hd hL]
  have hfac_ne : ((d - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hfac_ne]
  calc (∑ x ∈ Finset.range d,
          ((L + d - 2 - x).choose (d - 1) : ℚ) * (2 : ℚ) ^ (d - 1 - x)) *
          (P_hat : ℚ) * ((d - 1).factorial : ℚ)
      = (P_hat : ℚ) * ∑ k ∈ Finset.range d,
          (2 : ℚ) ^ (d - 1 - k) *
            (((L + d - 2 - k).choose (d - 1) : ℚ) * ((d - 1).factorial : ℚ)) := by
        rw [mul_assoc, mul_comm (P_hat : ℚ), ← mul_assoc, Finset.sum_mul]
        have hcongr :
            (∑ x ∈ Finset.range d,
              ((L + d - 2 - x).choose (d - 1) : ℚ) * (2 : ℚ) ^ (d - 1 - x) *
                ((d - 1).factorial : ℚ)) =
            ∑ k ∈ Finset.range d,
              (2 : ℚ) ^ (d - 1 - k) *
                (((L + d - 2 - k).choose (d - 1) : ℚ) * ((d - 1).factorial : ℚ)) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hcongr]; ring
    _ = (P_hat : ℚ) * ∑ k ∈ Finset.range d,
          (2 : ℚ) ^ (d - 1 - k) *
            ∏ i ∈ Finset.Icc 1 (d - 1), ((L : ℚ) + (d : ℚ) - 1 - (k : ℚ) - (i : ℚ)) := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [choose_mul_factorial_rat (d - 1) (L + d - 2 - k)]
        congr 1
        have hcast : ((L + d - 2 - k : ℕ) : ℚ) = (L : ℚ) + (d : ℚ) - 2 - (k : ℚ) := by
          have h1 : k ≤ L + d - 2 := by omega
          have h2 : 2 ≤ L + d := by omega
          rw [Nat.cast_sub h1, Nat.cast_sub h2]; push_cast; ring
        refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rw [hcast]; push_cast; ring

/-- Exact evaluations of `totalSubdomains` at `L = 20` for dimensions `d = 1, 2, 3, 4, 5, 6`,
yielding `1 · P̂`, `59 · P̂`, `1,391 · P̂`, `20,889 · P̂`, `237,706 · P̂` for `d = 1..5` and
`2,233,216 · P̂` for `d = 6`. -/
theorem totalSubdomains_twenty_values (P_hat : ℕ) :
    totalSubdomains P_hat 1 20 = 1 * P_hat ∧
      totalSubdomains P_hat 2 20 = 59 * P_hat ∧
      totalSubdomains P_hat 3 20 = 1391 * P_hat ∧
      totalSubdomains P_hat 4 20 = 20889 * P_hat ∧
      totalSubdomains P_hat 5 20 = 237706 * P_hat ∧
      totalSubdomains P_hat 6 20 = 2233216 * P_hat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [totalSubdomains_eq_sum_choose (by decide) (by decide)]
      norm_num [Finset.sum_range_succ, Nat.choose]

/-- Non-equality at `d = 6, L = 20`: for every `P_hat ≥ 1` (including `P_hat = 2 ^ 10 = 1024`),
`totalSubdomains P_hat 6 20 ≠ 1754744 * P_hat`. -/
theorem totalSubdomains_six_twenty_ne_table_claim {P_hat : ℕ} (hP : 1 ≤ P_hat) :
    totalSubdomains P_hat 6 20 ≠ 1754744 * P_hat := by
  rw [(totalSubdomains_twenty_values P_hat).2.2.2.2.2]
  omega

/-- Exact evaluation at `d = 6, L = 19`: `totalSubdomains P_hat 6 19 = 1754744 * P_hat`. -/
theorem totalSubdomains_six_nineteen (P_hat : ℕ) :
    totalSubdomains P_hat 6 19 = 1754744 * P_hat := by
  rw [totalSubdomains_eq_sum_choose (by decide) (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose]

end Papers.arxiv_2110_11211
