module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, Ueli Maurer, João Ribeiro,
   "Effects of Quantization on the Multiple-Round Secret-Key Capacity", arXiv:2105.01350 (v3),
   https://arxiv.org/abs/2105.01350. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01350.SatelliteModel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Closed-Form Evaluation and Positivity of `I(X_q; Y_q | Z_q)`

This module defines the base-2 binary entropy `H_b(p)` and the rational crossover probabilities
of Section III of Günlü, Maurer, and Ribeiro (`arXiv:2105.01350v3`), establishes the bit-flip
symmetry `I(X_q; Y_q | Z_q) = I(X_q; Y_q | Z_q = +w)` (Eq. (8), line 1), derives the exact
closed-form evaluation of `I(X_q; Y_q | Z_q)` (Eq. (8)), and proves strict positivity for all
`w > 0, Q > 0`, all under standard Lean axioms.

## Main declarations

- `binEntropyBits`, `crossoverSameProb`, `crossoverDiffProb`, `crossoverCondSame`,
  `crossoverCondDiff`, `quantizedMIBitsFormula`: Base-2 binary entropy `H_b(p)` and rational
  crossover expressions in Section III.
- `satelliteSingleMeasure_real_quantized_not`, `condMutualInfoBits_single_eq_cond_Zq_true`:
  Bit-flip symmetry of `(X_q, Y_q, Z_q)` and exact reduction
  `I(X_q; Y_q | Z_q) = I(X_q; Y_q | Z_q = +w)` (Eq. (8), line 1).
- `condEntropyBits_singleXq_singleZq_eq`, `condEntropyBits_singleXq_pair_eq`,
  `condMutualInfoBits_single_eq`, `condMutualInfoBits_single_eq_expanded`,
  `condMutualInfoBits_single_pos`: Exact closed form of `I(X_q; Y_q | Z_q)` (Eq. (8)) and strict
  positivity for `w > 0, Q > 0`.

## Source correspondence

- `arXiv:2105.01350v3`, Section III (``), Eq. (8)
  (``).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### 1. Base-2 Binary Entropy and Rational Crossover Helpers -/

/-- Binary Shannon entropy `H_b(p)` measured in bits (`log_2`). -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `binEntropyBits`. -/
lemma binEntropyBits_def (p : ℝ) :
    binEntropyBits p = Real.binEntropy p / Real.log 2 := by rfl

@[simp] lemma binEntropyBits_zero : binEntropyBits 0 = 0 := by simp [binEntropyBits_def]

@[simp] lemma binEntropyBits_one : binEntropyBits 1 = 0 := by simp [binEntropyBits_def]

@[simp] lemma binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  rw [binEntropyBits_def, Real.binEntropy_two_inv,
    div_self (ne_of_gt (Real.log_pos (by norm_num)))]

/-- Base-2 binary entropy at `1 / 2` equals `1`. -/
lemma binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by simp

/-- Symmetry `H_b(1 - p) = H_b(p)` of base-2 binary entropy. -/
lemma binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  rw [binEntropyBits_def, binEntropyBits_def, Real.binEntropy_one_sub]

/-- Probability `ε γ + (1 - ε)(1 - γ)` that two BSC outputs with parameters `(ε, γ)` agree. -/
def crossoverSameProb (ε γ : ℝ) : ℝ := ε * γ + (1 - ε) * (1 - γ)

/-- Definitional unfolding of `crossoverSameProb`. -/
lemma crossoverSameProb_def (ε γ : ℝ) :
    crossoverSameProb ε γ = ε * γ + (1 - ε) * (1 - γ) := by rfl

/-- Strict positivity of `crossoverSameProb ε γ` for `ε, γ ∈ (0, 1)`. -/
theorem crossoverSameProb_pos {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) : 0 < crossoverSameProb ε γ := by
  rw [crossoverSameProb_def]; nlinarith

/-- Strict upper bound `crossoverSameProb ε γ < 1` for `ε, γ ∈ (0, 1)`. -/
theorem crossoverSameProb_lt_one {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) : crossoverSameProb ε γ < 1 := by
  rw [crossoverSameProb_def]; nlinarith

/-- Probability `ε(1 - γ) + (1 - ε)γ` that two BSC outputs with parameters `(ε, γ)` differ. -/
def crossoverDiffProb (ε γ : ℝ) : ℝ := ε * (1 - γ) + (1 - ε) * γ

/-- Definitional unfolding of `crossoverDiffProb`. -/
lemma crossoverDiffProb_def (ε γ : ℝ) :
    crossoverDiffProb ε γ = ε * (1 - γ) + (1 - ε) * γ := by rfl

/-- `crossoverSameProb ε γ` and `crossoverDiffProb ε γ` sum to `1`. -/
theorem crossoverSameProb_add_crossoverDiffProb (ε γ : ℝ) :
    crossoverSameProb ε γ + crossoverDiffProb ε γ = 1 := by
  rw [crossoverSameProb_def, crossoverDiffProb_def]; ring

/-- Strict positivity of `crossoverDiffProb ε γ` for `ε, γ ∈ (0, 1)`. -/
theorem crossoverDiffProb_pos {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) : 0 < crossoverDiffProb ε γ := by
  rw [crossoverDiffProb_def]; nlinarith

/-- Strict upper bound `crossoverDiffProb ε γ < 1` for `ε, γ ∈ (0, 1)`. -/
theorem crossoverDiffProb_lt_one {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) : crossoverDiffProb ε γ < 1 := by
  rw [crossoverDiffProb_def]; nlinarith

/-- Posterior agreement parameter `(ε^2 γ + (1 - ε)^2 (1 - γ)) / (ε γ + (1 - ε)(1 - γ))`
when `(Y_q, Z_q)` agree. -/
noncomputable def crossoverCondSame (ε γ : ℝ) : ℝ :=
  (ε ^ 2 * γ + (1 - ε) ^ 2 * (1 - γ)) / crossoverSameProb ε γ

/-- Definitional unfolding of `crossoverCondSame`. -/
lemma crossoverCondSame_def (ε γ : ℝ) :
    crossoverCondSame ε γ =
      (ε ^ 2 * γ + (1 - ε) ^ 2 * (1 - γ)) / crossoverSameProb ε γ := by rfl

/-- Posterior disagreement parameter `ε(1 - ε) / (ε(1 - γ) + (1 - ε)γ)` when `(Y_q, Z_q)`
differ. -/
noncomputable def crossoverCondDiff (ε γ : ℝ) : ℝ :=
  (ε * (1 - ε)) / crossoverDiffProb ε γ

/-- Definitional unfolding of `crossoverCondDiff`. -/
lemma crossoverCondDiff_def (ε γ : ℝ) :
    crossoverCondDiff ε γ = (ε * (1 - ε)) / crossoverDiffProb ε γ := by rfl

/-- Closed-form conditional mutual information in bits for quantized BSC observations. -/
noncomputable def quantizedMIBitsFormula (ε γ : ℝ) : ℝ :=
  binEntropyBits (crossoverSameProb ε γ) -
    crossoverSameProb ε γ * binEntropyBits (crossoverCondSame ε γ) -
    crossoverDiffProb ε γ * binEntropyBits (crossoverCondDiff ε γ)

/-- Definitional unfolding of `quantizedMIBitsFormula`. -/
lemma quantizedMIBitsFormula_def (ε γ : ℝ) :
    quantizedMIBitsFormula ε γ =
      binEntropyBits (crossoverSameProb ε γ) -
        crossoverSameProb ε γ * binEntropyBits (crossoverCondSame ε γ) -
        crossoverDiffProb ε γ * binEntropyBits (crossoverCondDiff ε γ) := by rfl

/-! ### 2. Bit-Flip Symmetry and `Z_q = +w` Reduction (Eq. (8), line 1) -/

/-- Bit-flip symmetry of the quantized triple `(X_q, Y_q, Z_q)`: flipping all three bits leaves
the joint probability unchanged. -/
theorem satelliteSingleMeasure_real_quantized_not {w Q : ℝ} (hQ : 0 < Q) (x y z : Bool) :
    (satelliteSingleMeasure w Q).real
        {ω | singleXq ω = !x ∧ singleYq ω = !y ∧ singleZq ω = !z} =
      (satelliteSingleMeasure w Q).real
        {ω | singleXq ω = x ∧ singleYq ω = y ∧ singleZq ω = z} := by
  rw [satelliteSingleMeasure_real_quantized hQ, satelliteSingleMeasure_real_quantized hQ]
  cases x <;> cases y <;> cases z <;> simp [bscProb_def] <;> ring

/-! ### 3. Exact Single-Letter Evaluation of `I(X_q; Y_q | Z_q)` (Eq. (8)) and Positivity -/

private lemma mul_log_div_add_eq_binEntropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) =
      (a + b) * Real.binEntropy (a / (a + b)) := by
  by_cases hab : a + b = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩; simp
  · have hpart : ∀ u : ℝ,
        u * Real.log ((a + b) / u) = (a + b) * Real.negMulLog (u / (a + b)) := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.negMulLog, Real.log_div hab hu, Real.log_div hu hab]; field_simp; ring
    rw [hpart a, hpart b, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - a / (a + b) = b / (a + b) by field_simp; ring, mul_add]

private lemma condEntropyBits_bool_eq {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {U : Ω → Bool} {V : Ω → Y}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : Measurable U) (hV : Measurable V) :
    condEntropyBits U V P =
      ∑ y : Y,
        (P.real {ω | U ω = true ∧ V ω = y} + P.real {ω | U ω = false ∧ V ω = y}) *
          binEntropyBits
            (P.real {ω | U ω = true ∧ V ω = y} /
              (P.real {ω | U ω = true ∧ V ω = y} + P.real {ω | U ω = false ∧ V ω = y})) := by
  set ρ : Measure (Bool × Y) := P.map (fun ω ↦ (U ω, V ω))
  have hsing : ∀ (x : Bool) (y : Y), ρ.real {(x, y)} = P.real {ω | U ω = x ∧ V ω = y} :=
    fun x y ↦ by
      rw [Measure.real, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton (x, y)),
        ← Measure.real]
      congr 1; ext ω; simp
  have hsnd : ∀ y : Y,
      ρ.snd.real {y} = P.real {ω | U ω = true ∧ V ω = y} + P.real {ω | U ω = false ∧ V ω = y} :=
    fun y ↦ by
      have hsnd_eq : ρ.snd = P.map V := by
        rw [Measure.snd, Measure.map_map measurable_snd (hU.prodMk hV)]; rfl
      rw [hsnd_eq, Measure.real, Measure.map_apply hV (measurableSet_singleton y), ← Measure.real]
      have hunion : V ⁻¹' {y} = {ω | U ω = true ∧ V ω = y} ∪ {ω | U ω = false ∧ V ω = y} := by
        ext ω; change V ω = y ↔ (U ω = true ∧ V ω = y) ∨ (U ω = false ∧ V ω = y)
        cases U ω <;> simp
      have hdisj : Disjoint {ω | U ω = true ∧ V ω = y} {ω | U ω = false ∧ V ω = y} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.noConfusion (h1.1.symm.trans h2.1)
      rw [hunion, measureReal_union hdisj
        ((hU (measurableSet_singleton false)).inter (hV (measurableSet_singleton y)))]
  rw [condEntropyBits_def, condEntropyRVReal_def, condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool, hsing true y, hsing false y, hsnd y,
    mul_log_div_add_eq_binEntropy measureReal_nonneg measureReal_nonneg,
    mul_div_assoc, ← binEntropyBits_def]

private lemma bscProb_add_bool (p : ℝ) (r : Bool) : bscProb p r true + bscProb p r false = 1 := by
  cases r <;> simp [bscProb_def]

private lemma satelliteSingleMeasure_real_xz {w Q : ℝ} (hQ : 0 < Q) (x z : Bool) :
    (satelliteSingleMeasure w Q).real {ω | singleXq ω = x ∧ singleZq ω = z} =
      (1 / 2 : ℝ) * (bscProb (aliceCrossover w Q) true x * bscProb (eveCrossover w) true z +
        bscProb (aliceCrossover w Q) false x * bscProb (eveCrossover w) false z) := by
  have hunion : {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = x ∧ singleZq ω = z} =
      {ω | singleXq ω = x ∧ singleYq ω = true ∧ singleZq ω = z} ∪
        {ω | singleXq ω = x ∧ singleYq ω = false ∧ singleZq ω = z} := by
    ext ω; change (singleXq ω = x ∧ singleZq ω = z) ↔
      (singleXq ω = x ∧ singleYq ω = true ∧ singleZq ω = z) ∨
        (singleXq ω = x ∧ singleYq ω = false ∧ singleZq ω = z)
    cases singleYq ω <;> tauto
  have hdisj :
      Disjoint {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = x ∧ singleYq ω = true ∧ singleZq ω = z}
        {ω | singleXq ω = x ∧ singleYq ω = false ∧ singleZq ω = z} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.noConfusion (h1.2.1.symm.trans h2.2.1)
  rw [hunion, measureReal_union hdisj
    ((measurable_singleXq (measurableSet_singleton x)).inter
      ((measurable_singleYq (measurableSet_singleton false)).inter
        (measurable_singleZq (measurableSet_singleton z)))),
    satelliteSingleMeasure_real_quantized hQ x true z,
    satelliteSingleMeasure_real_quantized hQ x false z]
  linear_combination
    (1 / 2 : ℝ) * bscProb (aliceCrossover w Q) true x * bscProb (eveCrossover w) true z *
      bscProb_add_bool (aliceCrossover w Q) true +
    (1 / 2 : ℝ) * bscProb (aliceCrossover w Q) false x * bscProb (eveCrossover w) false z *
      bscProb_add_bool (aliceCrossover w Q) false

private lemma satelliteSingleMeasure_real_yz {w Q : ℝ} (hQ : 0 < Q) (y z : Bool) :
    (satelliteSingleMeasure w Q).real {ω | singleYq ω = y ∧ singleZq ω = z} =
      (1 / 2 : ℝ) * (bscProb (aliceCrossover w Q) true y * bscProb (eveCrossover w) true z +
        bscProb (aliceCrossover w Q) false y * bscProb (eveCrossover w) false z) := by
  have hunion : {ω : Bool × ℝ × ℝ × ℝ | singleYq ω = y ∧ singleZq ω = z} =
      {ω | singleXq ω = true ∧ singleYq ω = y ∧ singleZq ω = z} ∪
        {ω | singleXq ω = false ∧ singleYq ω = y ∧ singleZq ω = z} := by
    ext ω; change (singleYq ω = y ∧ singleZq ω = z) ↔
      (singleXq ω = true ∧ singleYq ω = y ∧ singleZq ω = z) ∨
        (singleXq ω = false ∧ singleYq ω = y ∧ singleZq ω = z)
    cases singleXq ω <;> tauto
  have hdisj :
      Disjoint {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = true ∧ singleYq ω = y ∧ singleZq ω = z}
        {ω | singleXq ω = false ∧ singleYq ω = y ∧ singleZq ω = z} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Bool.noConfusion (h1.1.symm.trans h2.1)
  rw [hunion, measureReal_union hdisj
    ((measurable_singleXq (measurableSet_singleton false)).inter
      ((measurable_singleYq (measurableSet_singleton y)).inter
        (measurable_singleZq (measurableSet_singleton z)))),
    satelliteSingleMeasure_real_quantized hQ true y z,
    satelliteSingleMeasure_real_quantized hQ false y z]
  linear_combination
    (1 / 2 : ℝ) * bscProb (aliceCrossover w Q) true y * bscProb (eveCrossover w) true z *
      bscProb_add_bool (aliceCrossover w Q) true +
    (1 / 2 : ℝ) * bscProb (aliceCrossover w Q) false y * bscProb (eveCrossover w) false z *
      bscProb_add_bool (aliceCrossover w Q) false

/-- Closed-form conditional entropy `H(X_q | Z_q)` in bits under `satelliteSingleMeasure`. -/
theorem condEntropyBits_singleXq_singleZq_eq {w Q : ℝ} (hQ : 0 < Q) :
    condEntropyBits singleXq singleZq (satelliteSingleMeasure w Q) =
      binEntropyBits (crossoverSameProb (aliceCrossover w Q) (eveCrossover w)) := by
  rw [condEntropyBits_bool_eq measurable_singleXq measurable_singleZq, Fintype.sum_bool,
    satelliteSingleMeasure_real_xz hQ true true, satelliteSingleMeasure_real_xz hQ false true,
    satelliteSingleMeasure_real_xz hQ true false, satelliteSingleMeasure_real_xz hQ false false]
  set ε := aliceCrossover w Q; set γ := eveCrossover w
  simp only [bscProb_self, bscProb_ne _ (by decide : true ≠ false),
    bscProb_ne _ (by decide : false ≠ true)]
  rw [show (1 / 2 : ℝ) * ((1 - ε) * (1 - γ) + ε * γ) = (1 / 2) * crossoverSameProb ε γ by
      rw [crossoverSameProb_def]; ring,
    show (1 / 2 : ℝ) * (ε * (1 - γ) + (1 - ε) * γ) = (1 / 2) * crossoverDiffProb ε γ by
      rw [crossoverDiffProb_def],
    show (1 / 2 : ℝ) * ((1 - ε) * γ + ε * (1 - γ)) = (1 / 2) * crossoverDiffProb ε γ by
      rw [crossoverDiffProb_def]; ring,
    show (1 / 2 : ℝ) * (ε * γ + (1 - ε) * (1 - γ)) = (1 / 2) * crossoverSameProb ε γ by
      rw [crossoverSameProb_def],
    show (1 / 2 : ℝ) * crossoverSameProb ε γ + (1 / 2) * crossoverDiffProb ε γ = 1 / 2 by
      linarith [crossoverSameProb_add_crossoverDiffProb ε γ],
    show (1 / 2 : ℝ) * crossoverDiffProb ε γ + (1 / 2) * crossoverSameProb ε γ = 1 / 2 by
      linarith [crossoverSameProb_add_crossoverDiffProb ε γ],
    show (1 / 2 : ℝ) * crossoverSameProb ε γ / (1 / 2) = crossoverSameProb ε γ by ring,
    show (1 / 2 : ℝ) * crossoverDiffProb ε γ / (1 / 2) = 1 - crossoverSameProb ε γ by
      linarith [crossoverSameProb_add_crossoverDiffProb ε γ],
    binEntropyBits_one_sub]
  ring

/-- Closed-form conditional entropy `H(X_q | Y_q, Z_q)` in bits under `satelliteSingleMeasure`. -/
theorem condEntropyBits_singleXq_pair_eq {w Q : ℝ} (hQ : 0 < Q) :
    condEntropyBits singleXq (fun ω ↦ (singleYq ω, singleZq ω)) (satelliteSingleMeasure w Q) =
      crossoverSameProb (aliceCrossover w Q) (eveCrossover w) *
          binEntropyBits (crossoverCondSame (aliceCrossover w Q) (eveCrossover w)) +
        crossoverDiffProb (aliceCrossover w Q) (eveCrossover w) *
          binEntropyBits (crossoverCondDiff (aliceCrossover w Q) (eveCrossover w)) := by
  rw [condEntropyBits_bool_eq measurable_singleXq
    (measurable_singleYq.prodMk measurable_singleZq), Fintype.sum_prod_type]
  have hset : ∀ x y z : Bool,
      {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = x ∧ (singleYq ω, singleZq ω) = (y, z)} =
        {ω | singleXq ω = x ∧ singleYq ω = y ∧ singleZq ω = z} := fun _ _ _ ↦ by ext ω; simp
  simp only [Fintype.sum_bool, hset, satelliteSingleMeasure_real_quantized hQ,
    bscProb_self, bscProb_ne _ (by decide : true ≠ false),
    bscProb_ne _ (by decide : false ≠ true)]
  set ε := aliceCrossover w Q; set γ := eveCrossover w
  have hs_ne : crossoverSameProb ε γ ≠ 0 := ne_of_gt (crossoverSameProb_pos
    (aliceCrossover_pos w Q) (aliceCrossover_lt_one w Q)
    (eveCrossover_pos w) (eveCrossover_lt_one w))
  have hd_ne : crossoverDiffProb ε γ ≠ 0 := ne_of_gt (crossoverDiffProb_pos
    (aliceCrossover_pos w Q) (aliceCrossover_lt_one w Q)
    (eveCrossover_pos w) (eveCrossover_lt_one w))
  rw [show (1 / 2 : ℝ) * ((1 - ε) * (1 - ε) * (1 - γ) + ε * ε * γ) +
        (1 / 2 : ℝ) * (ε * (1 - ε) * (1 - γ) + (1 - ε) * ε * γ) = (1 / 2) * crossoverSameProb ε γ by
      rw [crossoverSameProb_def]; ring,
    show (1 / 2 : ℝ) * ((1 - ε) * (1 - ε) * γ + ε * ε * (1 - γ)) +
        (1 / 2 : ℝ) * (ε * (1 - ε) * γ + (1 - ε) * ε * (1 - γ)) = (1 / 2) * crossoverDiffProb ε γ by
      rw [crossoverDiffProb_def]; ring,
    show (1 / 2 : ℝ) * ((1 - ε) * ε * (1 - γ) + ε * (1 - ε) * γ) +
        (1 / 2 : ℝ) * (ε * ε * (1 - γ) + (1 - ε) * (1 - ε) * γ) = (1 / 2) * crossoverDiffProb ε γ by
      rw [crossoverDiffProb_def]; ring,
    show (1 / 2 : ℝ) * ((1 - ε) * ε * γ + ε * (1 - ε) * (1 - γ)) +
        (1 / 2 : ℝ) * (ε * ε * γ + (1 - ε) * (1 - ε) * (1 - γ)) = (1 / 2) * crossoverSameProb ε γ by
      rw [crossoverSameProb_def]; ring,
    show (1 / 2 : ℝ) * ((1 - ε) * (1 - ε) * (1 - γ) + ε * ε * γ) /
        ((1 / 2) * crossoverSameProb ε γ) = crossoverCondSame ε γ by
      rw [crossoverCondSame_def]; field_simp; ring,
    show (1 / 2 : ℝ) * ((1 - ε) * (1 - ε) * γ + ε * ε * (1 - γ)) /
        ((1 / 2) * crossoverDiffProb ε γ) = 1 - crossoverCondDiff ε γ by
      rw [crossoverCondDiff_def, crossoverDiffProb_def] at *; field_simp; ring,
    show (1 / 2 : ℝ) * ((1 - ε) * ε * (1 - γ) + ε * (1 - ε) * γ) /
        ((1 / 2) * crossoverDiffProb ε γ) = crossoverCondDiff ε γ by
      rw [crossoverCondDiff_def]; field_simp; ring,
    show (1 / 2 : ℝ) * ((1 - ε) * ε * γ + ε * (1 - ε) * (1 - γ)) /
        ((1 / 2) * crossoverSameProb ε γ) = 1 - crossoverCondSame ε γ by
      rw [crossoverCondSame_def, crossoverSameProb_def] at *; field_simp; ring,
    binEntropyBits_one_sub, binEntropyBits_one_sub]
  ring

/-- Exact closed-form evaluation of single-letter `I(X_q; Y_q | Z_q)` in bits. -/
theorem condMutualInfoBits_single_eq {w Q : ℝ} (hQ : 0 < Q) :
    condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) =
      quantizedMIBitsFormula (aliceCrossover w Q) (eveCrossover w) := by
  rw [condMutualInfoBits_def,
    condMutualInfoRVReal_eq_cond_sub measurable_singleXq.aemeasurable
      measurable_singleYq.aemeasurable measurable_singleZq.aemeasurable,
    sub_div, ← condEntropyBits_def, ← condEntropyBits_def,
    condEntropyBits_singleXq_singleZq_eq hQ, condEntropyBits_singleXq_pair_eq hQ,
    quantizedMIBitsFormula_def]
  ring

/-- Expanded inline closed-form evaluation of `I(X_q; Y_q | Z_q)` in bits in terms of
`aliceCrossover w Q`, `eveCrossover w`, and `binEntropyBits`. -/
theorem condMutualInfoBits_single_eq_expanded {w Q : ℝ} (hQ : 0 < Q) :
    condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) =
      binEntropyBits (aliceCrossover w Q * eveCrossover w +
          (1 - aliceCrossover w Q) * (1 - eveCrossover w)) -
        (aliceCrossover w Q * eveCrossover w +
          (1 - aliceCrossover w Q) * (1 - eveCrossover w)) *
          binEntropyBits ((aliceCrossover w Q ^ 2 * eveCrossover w +
            (1 - aliceCrossover w Q) ^ 2 * (1 - eveCrossover w)) /
            (aliceCrossover w Q * eveCrossover w +
              (1 - aliceCrossover w Q) * (1 - eveCrossover w))) -
        (aliceCrossover w Q * (1 - eveCrossover w) +
          (1 - aliceCrossover w Q) * eveCrossover w) *
          binEntropyBits ((aliceCrossover w Q * (1 - aliceCrossover w Q)) /
            (aliceCrossover w Q * (1 - eveCrossover w) +
              (1 - aliceCrossover w Q) * eveCrossover w)) := by
  rw [condMutualInfoBits_single_eq hQ, quantizedMIBitsFormula_def, crossoverCondSame_def,
    crossoverCondDiff_def, crossoverSameProb_def, crossoverDiffProb_def]

/-- Exact symmetry reduction `I(X_q; Y_q | Z_q) = I(X_q; Y_q | Z_q = +w)` (Eq. (8), line 1):
the conditional probability measure `P(· | Z_q = +w) = 2 · P|_{Z_q = true}` satisfies
`H(X_q | Z_q = +w) - H(X_q | Y_q, Z_q = +w) = I(X_q; Y_q | Z_q)`. -/
theorem condMutualInfoBits_single_eq_cond_Zq_true {w Q : ℝ} (hQ : 0 < Q) :
    let Ptrue : Measure (Bool × ℝ × ℝ × ℝ) :=
      (2 : ℝ≥0∞) • (satelliteSingleMeasure w Q).restrict (singleZq ⁻¹' {true})
    condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) =
      shannonEntropyBits singleXq Ptrue - condEntropyBits singleXq singleYq Ptrue := by
  intro Ptrue
  have hPtrue_real : ∀ s : Set (Bool × ℝ × ℝ × ℝ),
      Ptrue.real s = 2 * (satelliteSingleMeasure w Q).real (s ∩ singleZq ⁻¹' {true}) := fun s ↦ by
    have hmZ : MeasurableSet (singleZq ⁻¹' ({true} : Set Bool)) :=
      measurable_singleZq (measurableSet_singleton true)
    simp only [Ptrue, Measure.real, smul_apply, Measure.restrict_apply' hmZ, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have hPtrue_prob : IsProbabilityMeasure Ptrue := by
    refine ⟨?_⟩
    have hZtrue : (satelliteSingleMeasure w Q).real (singleZq ⁻¹' {true}) = 1 / 2 := by
      have hunion : singleZq ⁻¹' ({true} : Set Bool) =
          {ω | singleXq ω = true ∧ singleZq ω = true} ∪
            {ω | singleXq ω = false ∧ singleZq ω = true} := by
        ext ω; change singleZq ω = true ↔
          (singleXq ω = true ∧ singleZq ω = true) ∨ (singleXq ω = false ∧ singleZq ω = true)
        cases singleXq ω <;> simp
      have hdisj : Disjoint {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = true ∧ singleZq ω = true}
          {ω | singleXq ω = false ∧ singleZq ω = true} :=
        Set.disjoint_left.mpr fun _ ha hb ↦ Bool.noConfusion (ha.1.symm.trans hb.1)
      rw [hunion, measureReal_union hdisj
        ((measurable_singleXq (measurableSet_singleton false)).inter
          (measurable_singleZq (measurableSet_singleton true))),
        satelliteSingleMeasure_real_xz hQ true true, satelliteSingleMeasure_real_xz hQ false true]
      simp only [bscProb_self, bscProb_ne _ (by decide : true ≠ false),
        bscProb_ne _ (by decide : false ≠ true)]; ring
    have hZmeas : satelliteSingleMeasure w Q (singleZq ⁻¹' {true}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (satelliteSingleMeasure w Q) _)]
      change ENNReal.ofReal ((satelliteSingleMeasure w Q).real (singleZq ⁻¹' {true})) = _
      rw [hZtrue, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    simp only [Ptrue, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hZmeas]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hH_X : shannonEntropyBits singleXq Ptrue =
      binEntropyBits (crossoverSameProb (aliceCrossover w Q) (eveCrossover w)) := by
    have hconst : condEntropyBits singleXq (fun _ : Bool × ℝ × ℝ × ℝ ↦ ()) Ptrue =
        shannonEntropyBits singleXq Ptrue := by
      rw [condEntropyBits_def, shannonEntropyBits_def,
        condEntropyRVReal_const_right () measurable_singleXq.aemeasurable]
    rw [← hconst, condEntropyBits_bool_eq measurable_singleXq measurable_const,
      Fintype.sum_unique]
    simp only [and_true, hPtrue_real]
    have ht : {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = true} ∩ singleZq ⁻¹' {true} =
        {ω | singleXq ω = true ∧ singleZq ω = true} := by ext ω; simp
    have hf : {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = false} ∩ singleZq ⁻¹' {true} =
        {ω | singleXq ω = false ∧ singleZq ω = true} := by ext ω; simp
    rw [ht, hf, satelliteSingleMeasure_real_xz hQ true true,
      satelliteSingleMeasure_real_xz hQ false true]
    set ε := aliceCrossover w Q; set γ := eveCrossover w
    simp only [bscProb_self, bscProb_ne _ (by decide : true ≠ false),
      bscProb_ne _ (by decide : false ≠ true)]
    rw [show 2 * ((1 / 2 : ℝ) * ((1 - ε) * (1 - γ) + ε * γ)) = crossoverSameProb ε γ by
        rw [crossoverSameProb_def]; ring,
      show 2 * ((1 / 2 : ℝ) * (ε * (1 - γ) + (1 - ε) * γ)) = crossoverDiffProb ε γ by
        rw [crossoverDiffProb_def]; ring,
      crossoverSameProb_add_crossoverDiffProb, one_mul, div_one]
  have hH_XY : condEntropyBits singleXq singleYq Ptrue =
      crossoverSameProb (aliceCrossover w Q) (eveCrossover w) *
          binEntropyBits (crossoverCondSame (aliceCrossover w Q) (eveCrossover w)) +
        crossoverDiffProb (aliceCrossover w Q) (eveCrossover w) *
          binEntropyBits (crossoverCondDiff (aliceCrossover w Q) (eveCrossover w)) := by
    rw [condEntropyBits_bool_eq measurable_singleXq measurable_singleYq, Fintype.sum_bool]
    simp only [hPtrue_real]
    have hset (x y : Bool) :
        {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = x ∧ singleYq ω = y} ∩ singleZq ⁻¹' {true} =
          {ω | singleXq ω = x ∧ singleYq ω = y ∧ singleZq ω = true} := by
      ext ω; simp [and_assoc]
    simp only [hset, satelliteSingleMeasure_real_quantized hQ,
      bscProb_self, bscProb_ne _ (by decide : true ≠ false),
      bscProb_ne _ (by decide : false ≠ true)]
    set ε := aliceCrossover w Q; set γ := eveCrossover w
    have hs_ne : crossoverSameProb ε γ ≠ 0 := ne_of_gt (crossoverSameProb_pos
      (aliceCrossover_pos w Q) (aliceCrossover_lt_one w Q)
      (eveCrossover_pos w) (eveCrossover_lt_one w))
    have hd_ne : crossoverDiffProb ε γ ≠ 0 := ne_of_gt (crossoverDiffProb_pos
      (aliceCrossover_pos w Q) (aliceCrossover_lt_one w Q)
      (eveCrossover_pos w) (eveCrossover_lt_one w))
    rw [show 2 * ((1 / 2 : ℝ) * ((1 - ε) * (1 - ε) * (1 - γ) + ε * ε * γ)) +
          2 * ((1 / 2 : ℝ) * (ε * (1 - ε) * (1 - γ) + (1 - ε) * ε * γ)) =
          crossoverSameProb ε γ by rw [crossoverSameProb_def]; ring,
      show 2 * ((1 / 2 : ℝ) * ((1 - ε) * ε * (1 - γ) + ε * (1 - ε) * γ)) +
          2 * ((1 / 2 : ℝ) * (ε * ε * (1 - γ) + (1 - ε) * (1 - ε) * γ)) =
          crossoverDiffProb ε γ by rw [crossoverDiffProb_def]; ring,
      show 2 * ((1 / 2 : ℝ) * ((1 - ε) * (1 - ε) * (1 - γ) + ε * ε * γ)) /
          crossoverSameProb ε γ = crossoverCondSame ε γ by
        rw [crossoverCondSame_def]; field_simp; ring,
      show 2 * ((1 / 2 : ℝ) * ((1 - ε) * ε * (1 - γ) + ε * (1 - ε) * γ)) /
          crossoverDiffProb ε γ = crossoverCondDiff ε γ by
        rw [crossoverCondDiff_def]; field_simp; ring]
  rw [condMutualInfoBits_single_eq hQ, quantizedMIBitsFormula_def, hH_X, hH_XY]
  ring

/-- Strict positivity of single-letter `I(X_q; Y_q | Z_q)` for `w > 0` and `Q > 0`. -/
theorem condMutualInfoBits_single_pos {w Q : ℝ} (hw : 0 < w) (hQ : 0 < Q) :
    0 < condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  refine lt_of_le_of_ne (condMutualInfoBits_nonneg measurable_singleXq.aemeasurable
    measurable_singleYq.aemeasurable measurable_singleZq.aemeasurable) fun hzero ↦ ?_
  have hrv_zero :
      condMutualInfoRVReal singleXq singleYq singleZq (satelliteSingleMeasure w Q) = 0 := by
    have hz := hzero.symm
    rw [condMutualInfoBits_def, div_eq_zero_iff] at hz
    exact hz.resolve_right (ne_of_gt (Real.log_pos (by norm_num)))
  have hind := (condMutualInfoRVReal_eq_zero_iff measurable_singleXq.aemeasurable
    measurable_singleYq.aemeasurable measurable_singleZq.aemeasurable).mp hrv_zero true true true
  set P := satelliteSingleMeasure w Q; set ε := aliceCrossover w Q; set γ := eveCrossover w
  have h1 : P.real (singleXq ⁻¹' {true} ∩ (singleYq ⁻¹' {true} ∩ singleZq ⁻¹' {true})) =
      (1 / 2 : ℝ) * (ε ^ 2 * γ + (1 - ε) ^ 2 * (1 - γ)) := by
    change P.real {ω | singleXq ω = true ∧ singleYq ω = true ∧ singleZq ω = true} = _
    rw [satelliteSingleMeasure_real_quantized hQ true true true]
    simp only [bscProb_self, bscProb_ne _ (by decide : false ≠ true)]; ring
  have h2 : P.real (singleXq ⁻¹' {true} ∩ singleZq ⁻¹' {true}) =
      (1 / 2 : ℝ) * (ε * γ + (1 - ε) * (1 - γ)) := by
    change P.real {ω | singleXq ω = true ∧ singleZq ω = true} = _
    rw [satelliteSingleMeasure_real_xz hQ true true]
    simp only [bscProb_self, bscProb_ne _ (by decide : false ≠ true)]; ring
  have h3 : P.real (singleYq ⁻¹' {true} ∩ singleZq ⁻¹' {true}) =
      (1 / 2 : ℝ) * (ε * γ + (1 - ε) * (1 - γ)) := by
    change P.real {ω | singleYq ω = true ∧ singleZq ω = true} = _
    rw [satelliteSingleMeasure_real_yz hQ true true]
    simp only [bscProb_self, bscProb_ne _ (by decide : false ≠ true)]; ring
  have h4 : P.real (singleZq ⁻¹' {true}) = 1 / 2 := by
    have hunion : singleZq ⁻¹' ({true} : Set Bool) =
        {ω | singleXq ω = true ∧ singleZq ω = true} ∪
          {ω | singleXq ω = false ∧ singleZq ω = true} := by
      ext ω; change singleZq ω = true ↔
        (singleXq ω = true ∧ singleZq ω = true) ∨ (singleXq ω = false ∧ singleZq ω = true)
      cases singleXq ω <;> simp
    have hdisj : Disjoint {ω : Bool × ℝ × ℝ × ℝ | singleXq ω = true ∧ singleZq ω = true}
        {ω | singleXq ω = false ∧ singleZq ω = true} :=
      Set.disjoint_left.mpr fun _ ha hb ↦ Bool.noConfusion (ha.1.symm.trans hb.1)
    rw [hunion, measureReal_union hdisj
      ((measurable_singleXq (measurableSet_singleton false)).inter
        (measurable_singleZq (measurableSet_singleton true))),
      satelliteSingleMeasure_real_xz hQ true true, satelliteSingleMeasure_real_xz hQ false true]
    simp only [bscProb_self, bscProb_ne _ (by decide : true ≠ false),
      bscProb_ne _ (by decide : false ≠ true)]; ring
  rw [h1, h2, h3, h4] at hind
  have hdiff : (1 / 4 : ℝ) * γ * (1 - γ) * (1 - 2 * ε) ^ 2 = 0 := by linear_combination hind
  have hγ0 : 0 < γ := eveCrossover_pos w
  have hγ1 : 0 < 1 - γ := sub_pos.mpr (eveCrossover_lt_one w)
  have hε : 0 < 1 - 2 * ε := by linarith [aliceCrossover_lt_half hw hQ]
  linarith [(by positivity : 0 < (1 / 4 : ℝ) * γ * (1 - γ) * (1 - 2 * ε) ^ 2)]

end

end Papers.arxiv_2105_01350
