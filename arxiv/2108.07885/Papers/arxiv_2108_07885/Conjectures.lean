module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keller Blackwell, Mary Wootters, "A Note on
   the Permuted Puzzles Toy Conjecture", arXiv:2108.07885 (v2),
   https://arxiv.org/abs/2108.07885. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ComputationalIndistinguishability
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2108_07885.AttackAnalysis
public import Papers.arxiv_2108_07885.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.NumberTheory.Bertrand
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2108_07885.RankCircuit

/-!
# Refutation of the Permuted Puzzles Toy Conjecture and Replacement Conjecture

Formalization of the Permuted Puzzles Toy Conjecture, its unconditional non-uniform circuit
refutation via the matrix-rank distinguisher, concrete quadratic finite-field ensemble witnesses,
and the resampled-subset replacement toy conjecture of Keller Blackwell and Mary Wootters,
"A Note on the Permuted Puzzles Toy Conjecture" (`arXiv:2108.07885v2`), proved under standard Lean
axioms.

## Main declarations

- `IsQuadraticFieldEnsemble`, `IsQuadraticFieldEnsemble.of_tendsto_card_div_sq`,
  `IsQuadraticFieldEnsemble.eventually_bounds`: finite-field ensembles with quadratic cardinality
  `|F λ| ≈ λ^2`, derivation from `|F λ| / λ^2 → 1`, and eventual integer parameter bounds.
- `bertrandPrime`, `BertrandField`, `bertrandPrime_bounds`,
  `isQuadraticFieldEnsemble_bertrandField`: explicit prime-order quadratic field ensemble
  `ZMod (bertrandPrime λ)` constructed via Bertrand's postulate for all `λ : ℕ`.
- `PermutedPuzzlesToyConjectureFor`, `PermutedPuzzlesToyConjecture`,
  `distinguishingAdvantage_distinguisherBool_ge`,
  `half_le_distinguishingAdvantage_distinguisherBool`, `not_permutedPuzzlesToyConjectureFor`,
  `not_permutedPuzzlesToyConjecture`: formal statement of the Permuted Puzzles Toy Conjecture and
  its unconditional refutation.
- `ExactSqField`, `card_exactSqField_of_mem`, `not_computationallyIndistinguishableOn_exactSqField`:
  exact `|F λ| = λ^2` binary extension field ensemble `GaloisField 2 (2 * k)` along `λ = 2^k`
  (`k ≥ 1`), refuting computational indistinguishability with zero constant-factor slack.
- `NewPermutedPuzzlesToyConjectureFor`, `NewPermutedPuzzlesToyConjecture`,
  `eventually_mem_newToyDomain_of_isQuadraticFieldEnsemble`, `exists_subset_sum_id_ne_zero`,
  `mulVecLin_indicatorMatrix_permutedSubgraphSet`,
  `permuted_sndCoordVec_mem_ker_of_mem_support_case1Dist`,
  `exists_newCase1_support_sndCoordVec_not_mem_ker`,
  `eventually_exists_newCase1_support_sndCoordVec_not_mem_ker`: replacement permuted puzzles toy
  conjecture with independently resampled `100 λ`-subsets and failure of the second-coordinate
  kernel attack vector on resampled polynomial subgraphs.

## Source correspondence

- `note.tex` (`arXiv:2108.07885v2`):
  - Section 2 (``, lines 29--36, 38, 49--50, 97): `PermutedPuzzlesToyConjectureFor`,
    `PermutedPuzzlesToyConjecture`, `not_permutedPuzzlesToyConjectureFor`,
    `not_permutedPuzzlesToyConjecture`, `not_computationallyIndistinguishableOn_exactSqField`.
  - Section 3 (lines 101--112): `NewPermutedPuzzlesToyConjectureFor`,
    `NewPermutedPuzzlesToyConjecture`, `exists_newCase1_support_sndCoordVec_not_mem_ker`,
    `eventually_exists_newCase1_support_sndCoordVec_not_mem_ker`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2108_07885

open scoped BigOperators ENNReal

/-! ### Quadratic finite-field ensembles and Bertrand prime-field instantiation -/

/-- A family of finite types `F : ℕ → Type u` has quadratic cardinality `|F λ| ≈ λ^2` if
eventually `(1 / 2) * λ^2 ≤ |F λ| < 2 * λ^2`. -/
def IsQuadraticFieldEnsemble (F : ℕ → Type u) [∀ n, Fintype (F n)] : Prop :=
  ∀ᶠ (lam : ℕ) in Filter.atTop,
    (1 / 2 : ℝ) * (lam : ℝ) ^ 2 ≤ Fintype.card (F lam) ∧
      (Fintype.card (F lam) : ℝ) < 2 * (lam : ℝ) ^ 2

/-- Definitional unfolding of `IsQuadraticFieldEnsemble`. -/
theorem isQuadraticFieldEnsemble_def (F : ℕ → Type u) [∀ n, Fintype (F n)] :
    IsQuadraticFieldEnsemble F =
      (∀ᶠ (lam : ℕ) in Filter.atTop,
        (1 / 2 : ℝ) * (lam : ℝ) ^ 2 ≤ Fintype.card (F lam) ∧
          (Fintype.card (F lam) : ℝ) < 2 * (lam : ℝ) ^ 2) := by rfl

/-- Characterization of `IsQuadraticFieldEnsemble F`. -/
@[simp] theorem isQuadraticFieldEnsemble_iff {F : ℕ → Type u} [∀ n, Fintype (F n)] :
    IsQuadraticFieldEnsemble F ↔
      ∀ᶠ (lam : ℕ) in Filter.atTop,
        (1 / 2 : ℝ) * (lam : ℝ) ^ 2 ≤ Fintype.card (F lam) ∧
          (Fintype.card (F lam) : ℝ) < 2 * (lam : ℝ) ^ 2 := Iff.rfl

/-- Every finite-type family satisfying the strict asymptotic `|F λ| / λ^2 → 1` as `λ → ∞` has
quadratic cardinality scaling. -/
theorem IsQuadraticFieldEnsemble.of_tendsto_card_div_sq {F : ℕ → Type u}
    [∀ n, Fintype (F n)]
    (h : Filter.Tendsto (fun lam : ℕ ↦ (Fintype.card (F lam) : ℝ) / (lam : ℝ) ^ 2)
      Filter.atTop (nhds 1)) :
    IsQuadraticFieldEnsemble F := by
  rw [isQuadraticFieldEnsemble_iff]
  have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ((h.eventually hmem).and (Filter.eventually_ge_atTop (1 : ℕ))).mono ?_
  rintro lam ⟨⟨hlo, hhi⟩, hlam1⟩
  have hsq_pos : (0 : ℝ) < (lam : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  exact ⟨((lt_div_iff₀ hsq_pos).mp hlo).le, (div_lt_iff₀ hsq_pos).mp hhi⟩

/-- Eventual integer cardinality bounds for a quadratic ensemble: eventually
`lam + 1 < |F lam|`, `|F lam| < 2 * lam ^ 2`, and `100 * lam ≤ |F lam|`. -/
theorem IsQuadraticFieldEnsemble.eventually_bounds {F : ℕ → Type u}
    [∀ n, Fintype (F n)] (hF : IsQuadraticFieldEnsemble F) :
    ∀ᶠ (lam : ℕ) in Filter.atTop,
      lam + 1 < Fintype.card (F lam) ∧
        Fintype.card (F lam) < 2 * lam ^ 2 ∧
        100 * lam ≤ Fintype.card (F lam) := by
  refine ((isQuadraticFieldEnsemble_iff.mp hF).and
    (Filter.eventually_ge_atTop (201 : ℕ))).mono ?_
  rintro lam ⟨⟨hlo, hhi⟩, hlam⟩
  have hlam_r : (201 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have h1 : ((lam + 1 : ℕ) : ℝ) < (Fintype.card (F lam) : ℝ) := by push_cast; nlinarith
  have h2 : (Fintype.card (F lam) : ℝ) < ((2 * lam ^ 2 : ℕ) : ℝ) := by push_cast; exact hhi
  have h3 : ((100 * lam : ℕ) : ℝ) ≤ (Fintype.card (F lam) : ℝ) := by push_cast; nlinarith
  exact ⟨Nat.cast_lt.mp h1, Nat.cast_lt.mp h2, Nat.cast_le.mp h3⟩

/-- Prime number `p` satisfying `lam ^ 2 < p ≤ 2 * lam ^ 2` for `lam ≠ 0` (chosen via Bertrand's
postulate), and equal to `2` at `lam = 0`. -/
noncomputable def bertrandPrime (lam : ℕ) : ℕ :=
  if h : lam = 0 then 2
  else Classical.choose (Nat.exists_prime_lt_and_le_two_mul (lam ^ 2) (pow_ne_zero 2 h))

/-- At `lam = 0`, `bertrandPrime 0` equals `2`. -/
@[simp] theorem bertrandPrime_zero : bertrandPrime 0 = 2 := by simp [bertrandPrime]

/-- For every `lam : ℕ`, `bertrandPrime lam` is prime. -/
theorem bertrandPrime_prime (lam : ℕ) : Nat.Prime (bertrandPrime lam) := by
  dsimp only [bertrandPrime]
  split_ifs with h
  · exact Nat.prime_two
  · exact (Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (lam ^ 2) (pow_ne_zero 2 h))).1

/-- Scoped `Fact` witness that `bertrandPrime lam` is prime. -/
scoped instance instFactPrimeBertrandPrime (lam : ℕ) : Fact (Nat.Prime (bertrandPrime lam)) :=
  ⟨bertrandPrime_prime lam⟩

/-- For every nonzero `lam`, `lam ^ 2 < bertrandPrime lam ≤ 2 * lam ^ 2`. -/
theorem bertrandPrime_gt_sq_and_le_two_mul_sq {lam : ℕ} (h : lam ≠ 0) :
    lam ^ 2 < bertrandPrime lam ∧ bertrandPrime lam ≤ 2 * lam ^ 2 := by
  dsimp only [bertrandPrime]
  split_ifs with h0
  · exact absurd h0 h
  · exact (Classical.choose_spec
      (Nat.exists_prime_lt_and_le_two_mul (lam ^ 2) (pow_ne_zero 2 h0))).2

/-- For every `lam ≥ 2`, `bertrandPrime lam` satisfies the strict two-sided bounds
`lam ^ 2 < bertrandPrime lam < 2 * lam ^ 2`. -/
theorem bertrandPrime_bounds {lam : ℕ} (hlam : 2 ≤ lam) :
    lam ^ 2 < bertrandPrime lam ∧ bertrandPrime lam < 2 * lam ^ 2 := by
  obtain ⟨hgt, hle⟩ := bertrandPrime_gt_sq_and_le_two_mul_sq (by omega : lam ≠ 0)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact ⟨hgt, hlt⟩
  · exfalso
    rcases (bertrandPrime_prime lam).eq_one_or_self_of_dvd 2 ⟨lam ^ 2, heq⟩ with h1 | h2
    · omega
    · nlinarith

/-- Concrete prime-order finite-field ensemble `ZMod (bertrandPrime lam)` of quadratic size. -/
@[expose] def BertrandField (lam : ℕ) : Type := ZMod (bertrandPrime lam)

/-- Definitional unfolding of `BertrandField`. -/
theorem bertrandField_def (lam : ℕ) : BertrandField lam = ZMod (bertrandPrime lam) := by rfl

/-- Field structure on `BertrandField lam`. -/
noncomputable instance instFieldBertrandField (lam : ℕ) : Field (BertrandField lam) :=
  ZMod.instField (bertrandPrime lam)

/-- Finite enumeration of `BertrandField lam`. -/
noncomputable instance instFintypeBertrandField (lam : ℕ) : Fintype (BertrandField lam) :=
  ZMod.fintype (bertrandPrime lam)

/-- The cardinality of `BertrandField lam` equals `bertrandPrime lam`. -/
@[simp] theorem card_bertrandField (lam : ℕ) :
    Fintype.card (BertrandField lam) = bertrandPrime lam :=
  ZMod.card (bertrandPrime lam)

/-- `BertrandField` is a genuine quadratic finite-field ensemble (`IsQuadraticFieldEnsemble`). -/
theorem isQuadraticFieldEnsemble_bertrandField : IsQuadraticFieldEnsemble BertrandField := by
  rw [isQuadraticFieldEnsemble_iff]
  refine (Filter.eventually_ge_atTop (2 : ℕ)).mono fun lam hlam ↦ ?_
  obtain ⟨hgt, hlt⟩ := bertrandPrime_bounds hlam
  rw [card_bertrandField]
  have hgt_r : ((lam ^ 2 : ℕ) : ℝ) < (bertrandPrime lam : ℝ) := Nat.cast_lt.mpr hgt
  have hlt_r : (bertrandPrime lam : ℝ) < ((2 * lam ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
  push_cast at hgt_r hlt_r
  exact ⟨by nlinarith, hlt_r⟩

/-! ### Original Permuted Puzzles Toy Conjecture and unconditional refutation -/

/-- Permuted Puzzles Toy Conjecture specialized to a finite-field family `F`: non-uniform
computational indistinguishability of `λ^100` permuted degree-`≤ λ` polynomial graphs versus
`λ^100` permuted uniformly random function graphs. -/
def PermutedPuzzlesToyConjectureFor (F : ℕ → Type u) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] : Prop :=
  Computability.ComputationallyIndistinguishable
    (fun lam ↦ (case1Dist (F lam) lam (lam ^ 100)).map puzzleToBool)
    (fun lam ↦ (case2Dist (F lam) (lam ^ 100)).map puzzleToBool)

/-- Definitional unfolding of `PermutedPuzzlesToyConjectureFor`. -/
theorem permutedPuzzlesToyConjectureFor_def (F : ℕ → Type u) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] :
    PermutedPuzzlesToyConjectureFor F =
      Computability.ComputationallyIndistinguishable
        (fun lam ↦ (case1Dist (F lam) lam (lam ^ 100)).map puzzleToBool)
        (fun lam ↦ (case2Dist (F lam) (lam ^ 100)).map puzzleToBool) := by rfl

/-- Characterization of `PermutedPuzzlesToyConjectureFor F`. -/
@[simp] theorem permutedPuzzlesToyConjectureFor_iff {F : ℕ → Type u} [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] :
    PermutedPuzzlesToyConjectureFor F ↔
      Computability.ComputationallyIndistinguishable
        (fun lam ↦ (case1Dist (F lam) lam (lam ^ 100)).map puzzleToBool)
        (fun lam ↦ (case2Dist (F lam) (lam ^ 100)).map puzzleToBool) := Iff.rfl

/-- Universal statement of the Permuted Puzzles Toy Conjecture across all quadratic finite-field
ensembles. -/
def PermutedPuzzlesToyConjecture : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)],
    IsQuadraticFieldEnsemble F → PermutedPuzzlesToyConjectureFor F

/-- Definitional unfolding of `PermutedPuzzlesToyConjecture`. -/
theorem permutedPuzzlesToyConjecture_def :
    PermutedPuzzlesToyConjecture =
      ∀ (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)],
        IsQuadraticFieldEnsemble F → PermutedPuzzlesToyConjectureFor F := by rfl

/-- Characterization of `PermutedPuzzlesToyConjecture`. -/
@[simp] theorem permutedPuzzlesToyConjecture_iff :
    PermutedPuzzlesToyConjecture ↔
      ∀ (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)],
        IsQuadraticFieldEnsemble F → PermutedPuzzlesToyConjectureFor F := Iff.rfl

/-- Whenever `lam + 1 < |F| < 2 * lam ^ 2`, `distinguisherBool` achieves Boolean distinguishing
advantage at least `1 - exp (-lam ^ 97)` between `case1Dist` and `case2Dist` at `m = lam ^ 100`. -/
theorem distinguishingAdvantage_distinguisherBool_ge {F : Type*} [Field F] [Fintype F] {lam : ℕ}
    (hlo : lam + 1 < Fintype.card F) (hhi : Fintype.card F < 2 * lam ^ 2) :
    1 - Real.exp (-(lam : ℝ) ^ 97) ≤
      Computability.distinguishingAdvantage
        ((case1Dist F lam (lam ^ 100)).map puzzleToBool)
        ((case2Dist F (lam ^ 100)).map puzzleToBool)
        distinguisherBool := by
  obtain ⟨hc1, _, hc2⟩ := proposition_one hlo hhi
  refine Computability.le_distinguishingAdvantage_of_prob_bounds ?_ ?_
  · rwa [map_puzzleToBool_map_distinguisherBool_true]
  · rwa [map_puzzleToBool_map_distinguisherBool_false]

private lemma half_le_one_sub_exp_neg_pow97 {lam : ℕ} (hlam : 1 ≤ lam) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-(lam : ℝ) ^ 97) := by
  have hx : (1 : ℝ) ≤ (lam : ℝ) ^ 97 := one_le_pow₀ (by exact_mod_cast hlam)
  have hexp_ge : (2 : ℝ) ≤ Real.exp ((lam : ℝ) ^ 97) := by
    linarith [Real.add_one_le_exp ((lam : ℝ) ^ 97)]
  have hexp_le : Real.exp (-(lam : ℝ) ^ 97) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hexp_ge
  linarith

/-- Whenever `lam + 1 < |F| < 2 * lam ^ 2`, `distinguisherBool` achieves Boolean distinguishing
advantage at least `1 / 2` between `case1Dist` and `case2Dist` at `m = lam ^ 100`. -/
theorem half_le_distinguishingAdvantage_distinguisherBool {F : Type*} [Field F] [Fintype F]
    {lam : ℕ} (hlo : lam + 1 < Fintype.card F) (hhi : Fintype.card F < 2 * lam ^ 2) :
    (1 / 2 : ℝ) ≤
      Computability.distinguishingAdvantage
        ((case1Dist F lam (lam ^ 100)).map puzzleToBool)
        ((case2Dist F (lam ^ 100)).map puzzleToBool)
        distinguisherBool :=
  (half_le_one_sub_exp_neg_pow97 (by have := (quadratic_exp_exponent_le hlo hhi).1; omega)).trans
    (distinguishingAdvantage_distinguisherBool_ge hlo hhi)

private noncomputable def paddedDistinguisherBool (F : ℕ → Type u) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] (lam : ℕ) :
    ((Fin (lam ^ 100) × (F lam × F lam)) → Bool) → Bool :=
  if Fintype.card (F lam) ≤ 2 * lam ^ 2 then distinguisherBool (F := F lam) (m := lam ^ 100)
  else fun _ ↦ false

private lemma hasCircuitSize_paddedDistinguisherBool (F : ℕ → Type u) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] (lam : ℕ) :
    BooleanCircuit.HasCircuitSize (paddedDistinguisherBool F lam)
      (distinguisherSizePoly.eval lam) := by
  dsimp only [paddedDistinguisherBool]
  split_ifs with hq
  · exact hasCircuitSize_distinguisherBool_poly (F := F lam) lam hq
  · exact ⟨⟨0, fun k ↦ Fin.elim0 k, .const false⟩, Nat.zero_le _, fun _ ↦ rfl⟩

/-- Unconditional refutation of `PermutedPuzzlesToyConjectureFor F` for every quadratic
finite-field ensemble `F`. -/
theorem not_permutedPuzzlesToyConjectureFor {F : ℕ → Type u} [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] (hF : IsQuadraticFieldEnsemble F) :
    ¬ PermutedPuzzlesToyConjectureFor F := by
  rw [permutedPuzzlesToyConjectureFor_iff]
  refine Computability.not_computationallyIndistinguishable_of_distinguisher
    distinguisherSizePoly (paddedDistinguisherBool F)
    (hasCircuitSize_paddedDistinguisherBool F) ?_
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hF.eventually_bounds
  refine Computability.not_isNegligible_of_frequently_ge (by norm_num : (0 : ℝ) < 1 / 2)
    fun N ↦ ⟨max N M, le_max_left N M, ?_⟩
  obtain ⟨hlo, hhi, _⟩ := hM (max N M) (le_max_right N M)
  have hpad : paddedDistinguisherBool F (max N M) =
      distinguisherBool (F := F (max N M)) (m := (max N M) ^ 100) := by
    dsimp only [paddedDistinguisherBool]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hhi.le hnot
  rw [hpad, abs_of_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _)]
  exact half_le_distinguishingAdvantage_distinguisherBool hlo hhi

/-- Unconditional refutation of `PermutedPuzzlesToyConjecture`, witnessed on `BertrandField`. -/
theorem not_permutedPuzzlesToyConjecture : ¬ PermutedPuzzlesToyConjecture := fun h ↦
  not_permutedPuzzlesToyConjectureFor isQuadraticFieldEnsemble_bertrandField
    (h BertrandField isQuadraticFieldEnsemble_bertrandField)

/-! ### Exact `|F| = λ^2` subsequence refutation over binary Galois fields -/

/-- Even extension degree `2 * k` when `lam = 2 ^ k` (`k ≥ 1`), defaulting to `2` otherwise. -/
noncomputable def exactSqExp (lam : ℕ) : ℕ := by
  classical exact if h : ∃ k : ℕ, 1 ≤ k ∧ lam = 2 ^ k then 2 * h.choose else 2

private lemma exactSqExp_ne_zero (lam : ℕ) : exactSqExp lam ≠ 0 := by
  classical
  dsimp only [exactSqExp]
  split_ifs with h
  · have hk : 1 ≤ h.choose := h.choose_spec.1
    omega
  · decide

/-- Binary extension field family realizing exact quadratic cardinality `|ExactSqField λ| = λ^2`
for every power of two `λ = 2^k` (`k ≥ 1`). -/
@[expose] def ExactSqField (lam : ℕ) : Type := GaloisField 2 (exactSqExp lam)

/-- Definitional unfolding of `ExactSqField`. -/
theorem exactSqField_def (lam : ℕ) : ExactSqField lam = GaloisField 2 (exactSqExp lam) := by rfl

/-- Field structure on `ExactSqField lam`. -/
noncomputable instance instFieldExactSqField (lam : ℕ) : Field (ExactSqField lam) :=
  inferInstanceAs (Field (GaloisField 2 (exactSqExp lam)))

/-- Finite enumeration of `ExactSqField lam`. -/
noncomputable instance instFintypeExactSqField (lam : ℕ) : Fintype (ExactSqField lam) :=
  Fintype.ofFinite (GaloisField 2 (exactSqExp lam))

/-- Whenever `lam = 2 ^ k` with `1 ≤ k`, `ExactSqField lam` has cardinality `lam ^ 2` with zero
constant-factor slack. -/
theorem card_exactSqField_of_mem {lam : ℕ}
    (hlam : lam ∈ {lam : ℕ | ∃ k : ℕ, 1 ≤ k ∧ lam = 2 ^ k}) :
    Fintype.card (ExactSqField lam) = lam ^ 2 := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ lam = 2 ^ k := hlam
  rw [Fintype.card_eq_nat_card]
  change Nat.card (GaloisField 2 (exactSqExp lam)) = lam ^ 2
  rw [GaloisField.card 2 (exactSqExp lam) (exactSqExp_ne_zero lam)]
  dsimp only [exactSqExp]
  split_ifs
  calc 2 ^ (2 * hex.choose) = (2 ^ hex.choose) ^ 2 := by ring
    _ = lam ^ 2 := by rw [← hex.choose_spec.2]

/-- Refutation along the exact `|F| = λ^2` subsequence `S = {λ | ∃ k ≥ 1, λ = 2^k}`: the
polynomial-graph and random-function-graph ensembles over `ExactSqField` are not computationally
indistinguishable on `S`. -/
theorem not_computationallyIndistinguishableOn_exactSqField :
    ¬ Computability.ComputationallyIndistinguishableOn
        {lam : ℕ | ∃ k : ℕ, 1 ≤ k ∧ lam = 2 ^ k}
        (fun lam _ ↦ (case1Dist (ExactSqField lam) lam (lam ^ 100)).map puzzleToBool)
        (fun lam _ ↦ (case2Dist (ExactSqField lam) (lam ^ 100)).map puzzleToBool) := by
  let S : Set ℕ := {lam : ℕ | ∃ k : ℕ, 1 ≤ k ∧ lam = 2 ^ k}
  refine Computability.not_computationallyIndistinguishableOn_of_distinguisher (S := S)
    distinguisherSizePoly
    (fun lam _ ↦ distinguisherBool (F := ExactSqField lam) (m := lam ^ 100))
    (fun lam hlam ↦ by
      have hq := card_exactSqField_of_mem hlam
      exact hasCircuitSize_distinguisherBool_poly (F := ExactSqField lam) lam (by omega))
    ?_
  refine Computability.not_isNegligibleOn_of_frequently_ge (by norm_num : (0 : ℝ) < 1 / 2)
    fun N ↦ ?_
  have hmem : 2 ^ (N + 1) ∈ S := ⟨N + 1, by omega, rfl⟩
  have hle : N ≤ 2 ^ (N + 1) := by have := Nat.lt_two_pow_self (n := N + 1); omega
  refine ⟨2 ^ (N + 1), hmem, hle, ?_⟩
  rw [abs_of_nonneg (Computability.distinguishingAdvantage_nonneg _ _ _)]
  obtain ⟨hc1, _, hc2⟩ := proposition_one_of_card_eq_sq (card_exactSqField_of_mem hmem)
  have hadv : 1 - Real.exp (-((2 ^ (N + 1) : ℕ) : ℝ) ^ 97) ≤
      Computability.distinguishingAdvantage
        ((case1Dist (ExactSqField (2 ^ (N + 1))) (2 ^ (N + 1))
          ((2 ^ (N + 1)) ^ 100)).map puzzleToBool)
        ((case2Dist (ExactSqField (2 ^ (N + 1))) ((2 ^ (N + 1)) ^ 100)).map puzzleToBool)
        distinguisherBool := by
    refine Computability.le_distinguishingAdvantage_of_prob_bounds ?_ ?_
    · rwa [map_puzzleToBool_map_distinguisherBool_true]
    · rwa [map_puzzleToBool_map_distinguisherBool_false]
  exact (half_le_one_sub_exp_neg_pow97 (Nat.one_le_pow (N + 1) 2 (by decide))).trans hadv

/-! ### Replacement Permuted Puzzles Toy Conjecture and resampled-subset kernel non-vanishing -/

/-- Replacement Permuted Puzzles Toy Conjecture for a finite-field family `F`: computational
indistinguishability on `{λ | 100 * λ ≤ |F λ|}` of `λ^100` permuted subgraphs evaluated on
independently resampled `100 * λ`-subsets of `F λ`. -/
def NewPermutedPuzzlesToyConjectureFor (F : ℕ → Type u) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] : Prop :=
  Computability.ComputationallyIndistinguishableOn
    {lam : ℕ | 100 * lam ≤ Fintype.card (F lam)}
    (fun lam hlam ↦ (newCase1Dist (F lam) lam (lam ^ 100) (100 * lam) hlam).map puzzleToBool)
    (fun lam hlam ↦ (newCase2Dist (F lam) (lam ^ 100) (100 * lam) hlam).map puzzleToBool)

/-- Definitional unfolding of `NewPermutedPuzzlesToyConjectureFor`. -/
theorem newPermutedPuzzlesToyConjectureFor_def (F : ℕ → Type u) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] :
    NewPermutedPuzzlesToyConjectureFor F =
      Computability.ComputationallyIndistinguishableOn
        {lam : ℕ | 100 * lam ≤ Fintype.card (F lam)}
        (fun lam hlam ↦
          (newCase1Dist (F lam) lam (lam ^ 100) (100 * lam) hlam).map puzzleToBool)
        (fun lam hlam ↦
          (newCase2Dist (F lam) (lam ^ 100) (100 * lam) hlam).map puzzleToBool) := by rfl

/-- Characterization of `NewPermutedPuzzlesToyConjectureFor F`. -/
@[simp] theorem newPermutedPuzzlesToyConjectureFor_iff {F : ℕ → Type u} [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] :
    NewPermutedPuzzlesToyConjectureFor F ↔
      Computability.ComputationallyIndistinguishableOn
        {lam : ℕ | 100 * lam ≤ Fintype.card (F lam)}
        (fun lam hlam ↦
          (newCase1Dist (F lam) lam (lam ^ 100) (100 * lam) hlam).map puzzleToBool)
        (fun lam hlam ↦
          (newCase2Dist (F lam) (lam ^ 100) (100 * lam) hlam).map puzzleToBool) := Iff.rfl

/-- Universal statement of the replacement Permuted Puzzles Toy Conjecture across all quadratic
finite-field ensembles. -/
def NewPermutedPuzzlesToyConjecture : Prop :=
  ∀ (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)],
    IsQuadraticFieldEnsemble F → NewPermutedPuzzlesToyConjectureFor F

/-- Definitional unfolding of `NewPermutedPuzzlesToyConjecture`. -/
theorem newPermutedPuzzlesToyConjecture_def :
    NewPermutedPuzzlesToyConjecture =
      ∀ (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)],
        IsQuadraticFieldEnsemble F → NewPermutedPuzzlesToyConjectureFor F := by rfl

/-- Characterization of `NewPermutedPuzzlesToyConjecture`. -/
@[simp] theorem newPermutedPuzzlesToyConjecture_iff :
    NewPermutedPuzzlesToyConjecture ↔
      ∀ (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)],
        IsQuadraticFieldEnsemble F → NewPermutedPuzzlesToyConjectureFor F := Iff.rfl

/-- Every quadratic finite-type ensemble eventually lies in the domain
`{lam | 100 * lam ≤ |F lam|}` of `NewPermutedPuzzlesToyConjectureFor`. -/
theorem eventually_mem_newToyDomain_of_isQuadraticFieldEnsemble {F : ℕ → Type u}
    [∀ n, Fintype (F n)] (hF : IsQuadraticFieldEnsemble F) :
    ∀ᶠ (lam : ℕ) in Filter.atTop, 100 * lam ≤ Fintype.card (F lam) :=
  hF.eventually_bounds.mono fun _ h ↦ h.2.2

/-- Over any finite field `F`, for every subset size `1 ≤ k < |F|` there exists a `k`-element
subset `Ω ⊆ F` whose elements have nonzero sum `∑ x ∈ Ω, x ≠ 0`. -/
theorem exists_subset_sum_id_ne_zero {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk1 : 1 ≤ k) (hkq : k < Fintype.card F) :
    ∃ Ω : Finset F, Ω.card = k ∧ ∑ x ∈ Ω, x ≠ 0 := by
  classical
  obtain ⟨Ω₀, hΩ₀⟩ :=
    Finset.powersetCard_nonempty.mpr (by simpa using hkq.le : k ≤ (Finset.univ : Finset F).card)
  have hcard₀ : Ω₀.card = k := (Finset.mem_powersetCard.mp hΩ₀).2
  by_cases hsum₀ : ∑ x ∈ Ω₀, x ≠ 0
  · exact ⟨Ω₀, hcard₀, hsum₀⟩
  · push Not at hsum₀
    obtain ⟨a, ha⟩ : Ω₀.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : Ω₀.card < (Finset.univ : Finset F).card := by simpa [hcard₀] using hkq
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let Ω₁ : Finset F := insert b (Ω₀.erase a)
    have hb_er : b ∉ Ω₀.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
    have hcard₁ : Ω₁.card = k := by
      rw [Finset.card_insert_of_notMem hb_er, Finset.card_erase_of_mem ha, hcard₀]; omega
    have hsum₁ : ∑ x ∈ Ω₁, x = b - a := by
      have ha_add : a + ∑ x ∈ Ω₀.erase a, x = 0 := by
        simpa [hsum₀] using Finset.add_sum_erase Ω₀ (fun x : F ↦ x) ha
      have hlin : b + ∑ x ∈ Ω₀.erase a, x = (a + ∑ x ∈ Ω₀.erase a, x) + (b - a) := by ring
      rw [Finset.sum_insert hb_er, hlin, ha_add, zero_add]
    exact ⟨Ω₁, hcard₁, hsum₁ ▸ sub_ne_zero.mpr fun hba ↦ hb (hba ▸ ha)⟩

/-- Action of `(indicatorMatrix U).mulVecLin` on `v : F × F → F` when `U j = permutedSubgraphSet
π (Ω j) (f j)`: the `i`-th coordinate sums `v (π (x, f i x))` over `x ∈ Ω i`. -/
theorem mulVecLin_indicatorMatrix_permutedSubgraphSet {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (π : Equiv.Perm (F × F)) (Ω : Fin m → Finset F) (f : Fin m → F → F)
    (v : F × F → F) (i : Fin m) :
    (indicatorMatrix (fun j ↦ permutedSubgraphSet π (Ω j) (f j))).mulVecLin v i =
      ∑ x ∈ Ω i, v (π (x, f i x)) := by
  classical
  let emb : F → F × F := fun x ↦ π (x, f i x)
  have hemb : Function.Injective emb := fun x y hxy ↦ (Prod.mk.inj (π.injective hxy)).1
  have himg : ∀ p : F × F,
      p ∈ (Ω i).image emb ↔ p ∈ permutedSubgraphSet π (Ω i) (f i) := fun p ↦ by
    rw [Finset.mem_image, mem_permutedSubgraphSet_iff_exists]
  change (∑ p : F × F,
      indicatorMatrix (fun j ↦ permutedSubgraphSet π (Ω j) (f j)) i p * v p) =
    ∑ x ∈ Ω i, v (emb x)
  have hterm : ∀ p : F × F,
      indicatorMatrix (fun j ↦ permutedSubgraphSet π (Ω j) (f j)) i p * v p =
        if p ∈ (Ω i).image emb then v p else 0 := fun p ↦ by
    split_ifs with hp
    · rw [indicatorMatrix_apply_of_mem ((himg p).mp hp), one_mul]
    · rw [indicatorMatrix_apply_of_notMem (fun h ↦ hp ((himg p).mpr h)), zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image (fun x _ y _ hxy ↦ hemb hxy)]

/-- In the full-graph ensemble `case1Dist F d m` with `d < |F| - 1`, every draw
`U = fun i ↦ permutedGraphSet π (fun x ↦ (p i).eval x)` in the support annihilates the
`π`-permuted second-coordinate vector `fun q ↦ (π.symm q).2`. -/
theorem permuted_sndCoordVec_mem_ker_of_mem_support_case1Dist {F : Type*} [Field F] [Fintype F]
    {d m : ℕ} (hd : d < Fintype.card F - 1) {p : Fin m → Polynomial F}
    (hp : ∀ i, p i ∈ Polynomial.degreeLE F d) (π : Equiv.Perm (F × F)) :
    (fun q : F × F ↦ (π.symm q).2) ∈
      LinearMap.ker
        (indicatorMatrix (fun i ↦ permutedGraphSet π (fun x ↦ (p i).eval x))).mulVecLin := by
  have heq : (fun i ↦ permutedGraphSet π (fun x ↦ (p i).eval x)) =
      fun i ↦ permutedSubgraphSet π Finset.univ (fun x ↦ (p i).eval x) := by ext i q; simp
  rw [heq, LinearMap.mem_ker]
  ext i
  rw [mulVecLin_indicatorMatrix_permutedSubgraphSet, Pi.zero_apply]
  simp only [Equiv.symm_apply_apply]
  exact sum_eval_eq_zero_of_mem_degreeLE hd (hp i)

/-- Failure of the second-coordinate kernel attack vector on resampled subsets: whenever `1 ≤ d`,
`1 ≤ m`, and `1 ≤ k < |F|`, the support of `newCase1Dist F d m k` contains a polynomial-subgraph
tuple `U` (with `π = Equiv.refl (F × F)` and linear polynomials `X`) such that
`sndCoordVec F ∉ ker (indicatorMatrix U).mulVecLin`. -/
theorem exists_newCase1_support_sndCoordVec_not_mem_ker {F : Type*} [Field F] [Fintype F]
    {d m k : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkq : k < Fintype.card F) :
    ∃ U ∈ (newCase1Dist F d m k hkq.le).support,
      sndCoordVec F ∉ LinearMap.ker (indicatorMatrix U).mulVecLin := by
  obtain ⟨Ω₀, hcard₀, hsum₀⟩ := exists_subset_sum_id_ne_zero hk1 hkq
  let p : Fin m → Polynomial F := fun _ ↦ Polynomial.X
  let Ω : Fin m → Finset F := fun _ ↦ Ω₀
  let U : Fin m → Set (F × F) :=
    fun i ↦ permutedSubgraphSet (Equiv.refl (F × F)) (Ω i) (fun x ↦ (p i).eval x)
  have hp : ∀ i : Fin m, p i ∈ Polynomial.degreeLE F d := fun _ ↦ by
    rw [Polynomial.mem_degreeLE]; exact Polynomial.degree_X_le.trans (by exact_mod_cast hd)
  have hU : U ∈ (newCase1Dist F d m k hkq.le).support :=
    mem_support_newCase1Dist.mpr ⟨p, Equiv.refl (F × F), Ω, hp, fun _ ↦ hcard₀, rfl⟩
  refine ⟨U, hU, fun hker ↦ hsum₀ ?_⟩
  have hrow := congrFun (LinearMap.mem_ker.mp hker) ⟨0, by omega⟩
  rw [mulVecLin_indicatorMatrix_permutedSubgraphSet] at hrow
  simpa [p, Ω] using hrow

/-- For every quadratic finite-field ensemble `F`, eventually at `(d = λ, m = λ^100, k = 100 * λ)`
there exists `U` in the support of `newCase1Dist` with
`sndCoordVec (F λ) ∉ ker (indicatorMatrix U).mulVecLin`. -/
theorem eventually_exists_newCase1_support_sndCoordVec_not_mem_ker {F : ℕ → Type u}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] (hF : IsQuadraticFieldEnsemble F) :
    ∀ᶠ (lam : ℕ) in Filter.atTop,
      ∃ hlam : 100 * lam ≤ Fintype.card (F lam),
        ∃ U ∈ (newCase1Dist (F lam) lam (lam ^ 100) (100 * lam) hlam).support,
          sndCoordVec (F lam) ∉ LinearMap.ker (indicatorMatrix U).mulVecLin := by
  refine ((isQuadraticFieldEnsemble_iff.mp hF).and
    (Filter.eventually_ge_atTop (202 : ℕ))).mono ?_
  rintro lam ⟨⟨hlo, _⟩, hlam⟩
  have hlam_r : (202 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hkq_r : ((100 * lam : ℕ) : ℝ) < (Fintype.card (F lam) : ℝ) := by push_cast; nlinarith
  have hkq : 100 * lam < Fintype.card (F lam) := Nat.cast_lt.mp hkq_r
  exact ⟨hkq.le, exists_newCase1_support_sndCoordVec_not_mem_ker
    (by omega) (Nat.one_le_pow 100 lam (by omega)) (by omega) hkq⟩

end Papers.arxiv_2108_07885
