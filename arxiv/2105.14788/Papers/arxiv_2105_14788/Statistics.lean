module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Songfeng Lu, "Hash function
   based on controlled alternate quantum walks with memory", arXiv:2105.14788v2,
   https://arxiv.org/abs/2105.14788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Performance Indicators for QW-Based Hash Functions

This module formalizes the mathematical definitions, identities, and distributions in Section 4
(`main.tex:220-413`, Subsections 4.2–4.4, Equations (9)–(13)) of Qing Zhou and Songfeng Lu,
*Hash function based on controlled alternate quantum walks with memory* (`arXiv:2105.14788v2`).

## Main definitions

- `Papers.arxiv_2105_14788.changedBits`, `meanChangedBits`, `meanChangedProb`,
  `stdChangedBits`, `stdChangedProb`, `idcIndex`: diffusion and confusion indicators
  ($\overline{B}, P, \Delta B, \Delta P, I_{\mathrm{DC}}$; Section 4.2).
- `Papers.arxiv_2105_14788.flipCountAt`, `meanFlipCount`, `meanFlipProb`,
  `stdFlipCount`, `stdFlipProb`: uniform distribution indicators
  ($T_j, \overline{T}, Q, \Delta T, \Delta Q$; Section 4.3).
- `Papers.arxiv_2105_14788.numBytes`, `padToBytes`, `byteVal`, `byteHits`, `expHitCount`,
  `expHitProb`, `theoHitMeasure`, `theoHitProb`, `theoHitCount`, `klDivBits`, `byteAbsDiff`:
  collision-resistance byte-hit counts, binomial distribution, base-2 Kullback–Leibler divergence,
  and byte-wise absolute difference (Section 4.4, Equations (9)–(13)).

## Main results

- `Papers.arxiv_2105_14788.meanChangedBits_eq_mul_meanChangedProb`,
  `Papers.arxiv_2105_14788.stdChangedBits_eq_mul_stdChangedProb`: proportionality of
  $\overline{B}, \Delta B$ to $P, \Delta P$ (Section 4.2, line 284).
- `Papers.arxiv_2105_14788.sum_changedBits_eq_sum_flipCountAt`,
  `Papers.arxiv_2105_14788.meanChangedProb_eq_meanFlipProb`,
  `Papers.arxiv_2105_14788.mul_meanChangedProb_eq_meanFlipCount`: double-counting identity
  $\sum_i B_i = \sum_j T_j$ yielding $P = Q$ and $N P = \overline{T}$ (Section 4.3, lines 326,
  338).
- `Papers.arxiv_2105_14788.meanFlipCount_eq_half_draws_of_meanFlipProb_eq_half` and
  `Papers.arxiv_2105_14788.meanFlipCount_ideal_ne_half_length`: sharp repair and counterexample
  for the typographical formula `(n × m)/2` for the theoretical value of $\overline{T}$ at
  `main.tex:324` (the true value under $Q = 1/2$ is $N/2$).
- `Papers.arxiv_2105_14788.sum_expHitCount`, `Papers.arxiv_2105_14788.sum_theoHitProb`,
  `Papers.arxiv_2105_14788.theoHitProb_eq_measure`: normalization of experimental and theoretical
  hit distributions (Equations (9)–(10)).
- `Papers.arxiv_2105_14788.klDivBits_nonneg`, `Papers.arxiv_2105_14788.klDivBits_eq_zero_iff`:
  Gibbs' inequality for base-2 KL divergence (Equation (12)).
- `Papers.arxiv_2105_14788.expected_abs_sub_uniform`,
  `Papers.arxiv_2105_14788.expected_singleByteAbsDiff_exact`,
  `Papers.arxiv_2105_14788.expected_byteAbsDiff_exact`,
  `Papers.arxiv_2105_14788.expected_byteAbsDiff_approx`: exact theoretical mean absolute difference
  per byte `E[byteAbsDiff e e'] = (256^2 - 1)/(3 · 256) = 21845/256 ≈ 85.33` for uniform
  `g`-byte vectors (Equation (13), line 410).
-/

public section

namespace Papers.arxiv_2105_14788

/-! ### Section 4.2: Diffusion and confusion indicators -/

/-- Number of flipped hash bits `B_i` (Hamming distance) on the `i`-th message pair
(`main.tex:274`). -/
def changedBits {N L : ℕ} (h₀ h₁ : Fin N → Cslib.BitString L) (i : Fin N) : ℕ :=
  hammingDist (h₀ i) (h₁ i)

/-- Mean changed bit number `B̄ = (1 / N) ∑_{i=1}^N B_i` (`main.tex:276`). -/
noncomputable def meanChangedBits {N : ℕ} (B : Fin N → ℕ) : ℝ :=
  (∑ i : Fin N, (B i : ℝ)) / (N : ℝ)

/-- Mean changed probability `P = B̄ / L` as a unitless proportion in `[0, 1]` (`main.tex:277`;
multiply by `100` for percentage form). -/
noncomputable def meanChangedProb {N : ℕ} (L : ℕ) (B : Fin N → ℕ) : ℝ :=
  meanChangedBits B / (L : ℝ)

/-- Standard deviation of the changed bit number
`ΔB = √((1 / (N - 1)) ∑_{i=1}^N (B_i - B̄)²)` (`main.tex:279`). -/
noncomputable def stdChangedBits {N : ℕ} (B : Fin N → ℕ) : ℝ :=
  Real.sqrt ((1 / ((N : ℝ) - 1)) * ∑ i : Fin N, ((B i : ℝ) - meanChangedBits B) ^ 2)

/-- Standard deviation of the changed probability
`ΔP = √((1 / (N - 1)) ∑_{i=1}^N (B_i / L - P)²)` as a unitless proportion (`main.tex:281`). -/
noncomputable def stdChangedProb {N : ℕ} (L : ℕ) (B : Fin N → ℕ) : ℝ :=
  Real.sqrt ((1 / ((N : ℝ) - 1)) * ∑ i : Fin N, ((B i : ℝ) / (L : ℝ) - meanChangedProb L B) ^ 2)

/-- Combined diffusion-and-confusion index `I_DC = (ΔP + |P - 1/2|) / 2` (`main.tex:284`). -/
noncomputable def idcIndex {N : ℕ} (L : ℕ) (B : Fin N → ℕ) : ℝ :=
  (stdChangedProb L B + |meanChangedProb L B - 1 / 2|) / 2

/-- Proportionality `B̄ = L · P` (`main.tex:284`). -/
theorem meanChangedBits_eq_mul_meanChangedProb {N L : ℕ} (hL : 0 < L) (B : Fin N → ℕ) :
    meanChangedBits B = (L : ℝ) * meanChangedProb L B := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  unfold meanChangedProb
  field_simp [hL']

/-- Proportionality `ΔB = L · ΔP` (`main.tex:284`). -/
theorem stdChangedBits_eq_mul_stdChangedProb {N L : ℕ} (hL : 0 < L) (B : Fin N → ℕ) :
    stdChangedBits B = (L : ℝ) * stdChangedProb L B := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  unfold stdChangedBits stdChangedProb meanChangedProb
  have hsum :
      ∑ i : Fin N, ((B i : ℝ) - meanChangedBits B) ^ 2 =
        (L : ℝ) ^ 2 * ∑ i : Fin N, ((B i : ℝ) / (L : ℝ) - meanChangedBits B / (L : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hLne]
  rw [hsum, ← mul_assoc, mul_comm (1 / ((N : ℝ) - 1)), mul_assoc,
    Real.sqrt_mul (sq_nonneg (L : ℝ)), Real.sqrt_sq (le_of_lt hLpos)]

/-- Nonnegativity of `I_DC`. -/
theorem idcIndex_nonneg {N L : ℕ} (B : Fin N → ℕ) : 0 ≤ idcIndex L B := by
  unfold idcIndex stdChangedProb
  positivity

/-! ### Section 4.3: Uniform distribution indicators and double-counting equivalence -/

/-- Number of draws `T_j` on which the `j`-th hash bit flips (`main.tex:324`). -/
def flipCountAt {N L : ℕ} (h₀ h₁ : Fin N → Cslib.BitString L) (j : Fin L) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ h₀ i j ≠ h₁ i j).card

/-- Mean number of draws with a flipped hash bit `T̄ = (1 / L) ∑_{j=1}^L T_j` (`main.tex:317`). -/
noncomputable def meanFlipCount {L : ℕ} (T : Fin L → ℕ) : ℝ :=
  (∑ j : Fin L, (T j : ℝ)) / (L : ℝ)

/-- Mean proportion of draws with a flipped hash bit `Q = T̄ / N` (`main.tex:318`). -/
noncomputable def meanFlipProb {L : ℕ} (N : ℕ) (T : Fin L → ℕ) : ℝ :=
  meanFlipCount T / (N : ℝ)

/-- Standard deviation `ΔT = √((1 / (L - 1)) ∑_{j=1}^L (T_j - T̄)²)` (`main.tex:320`). -/
noncomputable def stdFlipCount {L : ℕ} (T : Fin L → ℕ) : ℝ :=
  Real.sqrt ((1 / ((L : ℝ) - 1)) * ∑ j : Fin L, ((T j : ℝ) - meanFlipCount T) ^ 2)

/-- Standard deviation `ΔQ = √((1 / (L - 1)) ∑_{j=1}^L (T_j / N - Q)²)` (`main.tex:322`). -/
noncomputable def stdFlipProb {L : ℕ} (N : ℕ) (T : Fin L → ℕ) : ℝ :=
  Real.sqrt ((1 / ((L : ℝ) - 1)) * ∑ j : Fin L, ((T j : ℝ) / (N : ℝ) - meanFlipProb N T) ^ 2)

/-- Proportionality `T̄ = N · Q` (`main.tex:326`). -/
theorem meanFlipCount_eq_mul_meanFlipProb {N L : ℕ} (hN : 0 < N) (T : Fin L → ℕ) :
    meanFlipCount T = (N : ℝ) * meanFlipProb N T := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold meanFlipProb
  field_simp [hN']

/-- Proportionality `ΔT = N · ΔQ` (`main.tex:326`). -/
theorem stdFlipCount_eq_mul_stdFlipProb {N L : ℕ} (hN : 0 < N) (T : Fin L → ℕ) :
    stdFlipCount T = (N : ℝ) * stdFlipProb N T := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  unfold stdFlipCount stdFlipProb meanFlipProb
  have hsum :
      ∑ j : Fin L, ((T j : ℝ) - meanFlipCount T) ^ 2 =
        (N : ℝ) ^ 2 * ∑ j : Fin L, ((T j : ℝ) / (N : ℝ) - meanFlipCount T / (N : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hNne]
  rw [hsum, ← mul_assoc, mul_comm (1 / ((L : ℝ) - 1)), mul_assoc,
    Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq (le_of_lt hNpos)]

/-- Double-counting identity (`main.tex:326`): summing flipped bits per draw `∑_i B_i` equals
summing flip draws per bit position `∑_j T_j`. -/
theorem sum_changedBits_eq_sum_flipCountAt {N L : ℕ} (h₀ h₁ : Fin N → Cslib.BitString L) :
    ∑ i : Fin N, changedBits h₀ h₁ i = ∑ j : Fin L, flipCountAt h₀ h₁ j := by
  classical
  simp only [changedBits, flipCountAt, hammingDist, Finset.card_filter]
  rw [Finset.sum_comm]

/-- Equivalence `P = Q` when the same `N` message pairs are used in the diffusion-confusion and
uniform-distribution tests (`main.tex:326, 338`). -/
theorem meanChangedProb_eq_meanFlipProb {N L : ℕ} (h₀ h₁ : Fin N → Cslib.BitString L) :
    meanChangedProb L (changedBits h₀ h₁) = meanFlipProb N (flipCountAt h₀ h₁) := by
  unfold meanChangedProb meanChangedBits meanFlipProb meanFlipCount
  have hsum : (∑ i : Fin N, (changedBits h₀ h₁ i : ℝ)) =
      ∑ j : Fin L, (flipCountAt h₀ h₁ j : ℝ) := by
    exact_mod_cast sum_changedBits_eq_sum_flipCountAt h₀ h₁
  rw [hsum, div_div, div_div, mul_comm (N : ℝ) (L : ℝ)]

/-- Identity `N · P = T̄` on shared test data (`main.tex:338`). -/
theorem mul_meanChangedProb_eq_meanFlipCount {N L : ℕ} (hN : 0 < N)
    (h₀ h₁ : Fin N → Cslib.BitString L) :
    (N : ℝ) * meanChangedProb L (changedBits h₀ h₁) = meanFlipCount (flipCountAt h₀ h₁) := by
  rw [meanChangedProb_eq_meanFlipProb, ← meanFlipCount_eq_mul_meanFlipProb hN]

/-- Identity `|P - 1/2| = |Q - 1/2|` on shared test data (`main.tex:338`). -/
theorem abs_meanChangedProb_sub_half_eq {N L : ℕ} (h₀ h₁ : Fin N → Cslib.BitString L) :
    |meanChangedProb L (changedBits h₀ h₁) - 1 / 2| =
      |meanFlipProb N (flipCountAt h₀ h₁) - 1 / 2| := by
  rw [meanChangedProb_eq_meanFlipProb]

/-- Sharp repair for `main.tex:324`: when `Q = 1/2` (50% flip rate over `N` draws), the
theoretical value of `T̄` is `N / 2`, not `L / 2`. -/
theorem meanFlipCount_eq_half_draws_of_meanFlipProb_eq_half {N L : ℕ} (hN : 0 < N)
    {T : Fin L → ℕ} (hQ : meanFlipProb N T = 1 / 2) :
    meanFlipCount T = (N : ℝ) / 2 := by
  rw [meanFlipCount_eq_mul_meanFlipProb hN, hQ]
  ring

/-- Counterexample to the literal formula `T̄ = (n × m) / 2` at `main.tex:324`: for the paper's
QHFM-195 benchmark parameters (`N = 10000`, `L = 15 * 13 = 195`) with ideal `Q = 1/2`
(realized concretely by `T_j = 5000` for every bit position `j`), `T̄ = 5000 ≠ 195 / 2`. -/
theorem meanFlipCount_ideal_ne_half_length :
    ∃ T : Fin 195 → ℕ,
      (∀ j, T j ≤ 10000) ∧
      meanFlipProb 10000 T = 1 / 2 ∧
      meanFlipCount T = (10000 : ℝ) / 2 ∧
      meanFlipCount T ≠ (195 : ℝ) / 2 := by
  have hmean : meanFlipCount (fun _ : Fin 195 ↦ 5000) = 5000 := by
    unfold meanFlipCount
    simp only [Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨fun _ ↦ 5000, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · unfold meanFlipProb
    rw [hmean]
    norm_num
  · rw [hmean]
    norm_num
  · rw [hmean]
    norm_num

/-! ### Section 4.4: Byte padding, hit counts, binomial distribution, KL divergence, byte diff -/

/-- Number of bytes `g = ⌈L / 8⌉` covering an `L`-bit hash digest (`main.tex:379`). -/
def numBytes (L : ℕ) : ℕ := (L + 7) / 8

/-- Number of leading zero padding bits `c` needed to reach `8 * numBytes L` (`main.tex:381`). -/
def padLen (L : ℕ) : ℕ := if L % 8 = 0 then 0 else 8 - L % 8

/-- Padding length plus bit length equals `8 * numBytes L`. -/
theorem padLen_add_eq_eight_mul_numBytes (L : ℕ) : padLen L + L = 8 * numBytes L := by
  unfold padLen numBytes
  split_ifs <;> omega

/-- Zero-prefix padding of a bitstring `w` to a multiple of 8 bits (`main.tex:381`). -/
def padToBytes (w : List Bool) : List Bool :=
  List.replicate (padLen w.length) false ++ w

/-- Padded bitstring length is `8 * numBytes w.length`. -/
theorem length_padToBytes (w : List Bool) :
    (padToBytes w).length = 8 * numBytes w.length := by
  simp [padToBytes, padLen_add_eq_eight_mul_numBytes]

/-- Zero-prefix padding preserves the integer value of a bitstring. -/
theorem binaryValue_padToBytes (w : List Bool) :
    Cslib.BitString.binaryValue (padToBytes w) = Cslib.BitString.binaryValue w :=
  Cslib.BitString.binaryValue_replicate_false_append (padLen w.length) w

/-- The `j`-th 8-bit slice of `padToBytes w`. -/
def byteBits (w : List Bool) (j : Fin (numBytes w.length)) : List Bool :=
  ((padToBytes w).drop (8 * j.val)).take 8

/-- Every extracted byte slice has length 8. -/
theorem length_byteBits (w : List Bool) (j : Fin (numBytes w.length)) :
    (byteBits w j).length = 8 := by
  unfold byteBits
  rw [List.length_take, List.length_drop, length_padToBytes]
  have hj : j.val < numBytes w.length := j.isLt
  omega

/-- Decimal value `t(e_j) ∈ Fin 256` of the `j`-th byte of a bitstring `w` (`main.tex:385`). -/
def byteVal (w : List Bool) (j : Fin (numBytes w.length)) : Fin 256 :=
  ⟨Cslib.BitString.binaryValue (byteBits w j), by
    have hlt := Cslib.BitString.binaryValue_lt_two_pow (byteBits w j)
    rw [length_byteBits] at hlt
    simpa using hlt⟩

/-- Number of byte hits `ω = ∑_{j=1}^g δ[t(e_j), t(e'_j)]` between two `g`-byte vectors
(`main.tex:382-385`, Equation (9)). -/
def byteHits {g : ℕ} (e e' : Fin g → Fin 256) : ℕ :=
  ∑ j : Fin g, if e j = e' j then 1 else 0

/-- Byte hits plus byte Hamming distance equals `g`. -/
theorem byteHits_add_hammingDist {g : ℕ} (e e' : Fin g → Fin 256) :
    byteHits e e' + hammingDist e e' = g := by
  classical
  unfold byteHits
  rw [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin g,
      (if e j = e' j then 1 else 0) + (if e j ≠ e' j then 1 else 0) = 1 := by
    intro j
    by_cases h : e j = e' j <;> simp [h]
  calc ∑ j : Fin g, ((if e j = e' j then 1 else 0) + if e j ≠ e' j then 1 else 0)
      = ∑ _j : Fin g, 1 := Finset.sum_congr rfl fun j _ ↦ h1 j
    _ = g := by simp

/-- Byte hits satisfy `0 ≤ ω ≤ g` (`main.tex:379`). -/
theorem byteHits_le {g : ℕ} (e e' : Fin g → Fin 256) : byteHits e e' ≤ g := by
  have h := byteHits_add_hammingDist e e'
  omega

/-- Experimental number of draws `W_N^e(ω)` with exactly `ω` byte hits (`main.tex:379`). -/
def expHitCount {N g : ℕ} (hits : Fin N → Fin (g + 1)) (ω : Fin (g + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ hits i = ω).card

/-- Experimental hit counts sum to `N`: `W_N^e(0) + ⋯ + W_N^e(g) = N` (`main.tex:379`). -/
theorem sum_expHitCount {N g : ℕ} (hits : Fin N → Fin (g + 1)) :
    ∑ ω : Fin (g + 1), expHitCount hits ω = N := by
  classical
  simp only [expHitCount, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Experimental hit probability distribution `P^e(ω) = W_N^e(ω) / N` (`main.tex:397`). -/
noncomputable def expHitProb {N g : ℕ} (hits : Fin N → Fin (g + 1)) (ω : Fin (g + 1)) : ℝ :=
  (expHitCount hits ω : ℝ) / (N : ℝ)

/-- Nonnegativity of `P^e(ω)`. -/
theorem expHitProb_nonneg {N g : ℕ} (hits : Fin N → Fin (g + 1)) (ω : Fin (g + 1)) :
    0 ≤ expHitProb hits ω := by
  unfold expHitProb
  positivity

/-- Experimental hit probabilities sum to `1` for `N > 0`. -/
theorem sum_expHitProb {N g : ℕ} (hN : 0 < N) (hits : Fin N → Fin (g + 1)) :
    ∑ ω : Fin (g + 1), expHitProb hits ω = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold expHitProb
  rw [← Finset.sum_div]
  have hsum : (∑ ω : Fin (g + 1), (expHitCount hits ω : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_expHitCount hits
  rw [hsum, div_self hN']

/-- Theoretical binomial hit measure `Binomial(g, 1/256)` via Mathlib's
`ProbabilityTheory.binomial` (`main.tex:388-390`, Equation (10)). -/
noncomputable def theoHitMeasure (g : ℕ) : MeasureTheory.Measure ℕ :=
  ProbabilityTheory.binomial g ⟨(1 : ℝ) / 256, by norm_num, by norm_num⟩

/-- Theoretical hit probability `P^t(ω) = C(g, ω) (1/2^8)^ω (1 - 1/2^8)^{g - ω}`
(`main.tex:388-390`, Equation (10)). -/
noncomputable def theoHitProb (g : ℕ) (ω : Fin (g + 1)) : ℝ :=
  (g.choose ω.val : ℝ) * ((1 : ℝ) / (2 ^ 8 : ℝ)) ^ ω.val *
    (1 - (1 : ℝ) / (2 ^ 8 : ℝ)) ^ (g - ω.val)

/-- Bridge theorem: `ENNReal.ofReal (theoHitProb g ω)` equals Mathlib's
`theoHitMeasure g {ω.val}`. -/
theorem theoHitProb_eq_measure (g : ℕ) (ω : Fin (g + 1)) :
    ENNReal.ofReal (theoHitProb g ω) = theoHitMeasure g {ω.val} := by
  unfold theoHitProb theoHitMeasure
  rw [ProbabilityTheory.binomial_singleton]
  congr 1
  norm_num

/-- Strict positivity `P^t(ω) > 0` for every `0 ≤ ω ≤ g`. -/
theorem theoHitProb_pos (g : ℕ) (ω : Fin (g + 1)) : 0 < theoHitProb g ω := by
  unfold theoHitProb
  have hchoose : 0 < (g.choose ω.val : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp ω.isLt)
  have : (0 : ℝ) < (1 : ℝ) / (2 ^ 8 : ℝ) := by norm_num
  have : (0 : ℝ) < 1 - (1 : ℝ) / (2 ^ 8 : ℝ) := by norm_num
  exact mul_pos (mul_pos hchoose (by positivity)) (by positivity)

/-- Theoretical binomial hit probabilities sum to `1`. -/
theorem sum_theoHitProb (g : ℕ) : ∑ ω : Fin (g + 1), theoHitProb g ω = 1 := by
  unfold theoHitProb
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (g.choose k : ℝ) * ((1 : ℝ) / (2 ^ 8 : ℝ)) ^ k *
      (1 - (1 : ℝ) / (2 ^ 8 : ℝ)) ^ (g - k))]
  have hbin := add_pow ((1 : ℝ) / (2 ^ 8 : ℝ)) (1 - (1 : ℝ) / (2 ^ 8 : ℝ)) g
  have hone : (1 : ℝ) / (2 ^ 8 : ℝ) + (1 - (1 : ℝ) / (2 ^ 8 : ℝ)) = 1 := by ring
  rw [hone, one_pow] at hbin
  calc ∑ i ∈ Finset.range (g + 1),
        (g.choose i : ℝ) * ((1 : ℝ) / (2 ^ 8 : ℝ)) ^ i *
          (1 - (1 : ℝ) / (2 ^ 8 : ℝ)) ^ (g - i)
      = ∑ m ∈ Finset.range (g + 1),
          ((1 : ℝ) / (2 ^ 8 : ℝ)) ^ m * (1 - (1 : ℝ) / (2 ^ 8 : ℝ)) ^ (g - m) *
            (g.choose m : ℝ) := Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 := hbin.symm

/-- Theoretical rounded hit count `W_N^t(ω) = int[N · P^t(ω)]` (`main.tex:393`, Equation (11)). -/
noncomputable def theoHitCount (N g : ℕ) (ω : Fin (g + 1)) : ℤ :=
  round ((N : ℝ) * theoHitProb g ω)

/-- Base-2 Kullback–Leibler divergence `D_KL(p ‖ q) = ∑_x p(x) log₂(p(x) / q(x))`
(`main.tex:398-403`, Equation (12)). -/
noncomputable def klDivBits {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ x : ι, p x * Real.logb 2 (p x / q x)

/-- Representation of `klDivBits p q` via Mathlib's `InformationTheory.klFun`:
`D_KL(p ‖ q) = (1 / ln 2) ∑_x q(x) klFun(p(x) / q(x))`. -/
theorem klDivBits_eq_sum_klFun {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    klDivBits p q =
      (1 / Real.log 2) * ∑ x : ι, q x * InformationTheory.klFun (p x / q x) := by
  have hterm : ∀ x : ι,
      q x * InformationTheory.klFun (p x / q x) + (p x - q x) =
        p x * Real.log (p x / q x) := by
    intro x
    have hqx : q x ≠ 0 := ne_of_gt (hq x)
    rw [InformationTheory.klFun_apply]
    field_simp [hqx]
    ring
  have hsum :
      ∑ x : ι, p x * Real.log (p x / q x) =
        ∑ x : ι, q x * InformationTheory.klFun (p x / q x) := by
    calc ∑ x : ι, p x * Real.log (p x / q x)
        = ∑ x : ι, (q x * InformationTheory.klFun (p x / q x) + (p x - q x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ (hterm x).symm
      _ = (∑ x : ι, q x * InformationTheory.klFun (p x / q x)) +
            ((∑ x : ι, p x) - ∑ x : ι, q x) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ x : ι, q x * InformationTheory.klFun (p x / q x) := by
          rw [hp1, hq1, sub_self, add_zero]
  unfold klDivBits
  simp_rw [Real.logb, mul_div_assoc', ← Finset.sum_div, hsum, one_div_mul_eq_div]

/-- Gibbs' inequality: `D_KL(p ‖ q) ≥ 0` for finite probability distributions with `q > 0`. -/
theorem klDivBits_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    0 ≤ klDivBits p q := by
  rw [klDivBits_eq_sum_klFun hq hp1 hq1]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
  exact mul_nonneg (le_of_lt (hq x))
    (InformationTheory.klFun_nonneg (div_nonneg (hp x) (le_of_lt (hq x))))

/-- Exact equality characterization of Gibbs' inequality: `D_KL(p ‖ q) = 0 ↔ p = q`. -/
theorem klDivBits_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    klDivBits p q = 0 ↔ p = q := by
  rw [klDivBits_eq_sum_klFun hq hp1 hq1]
  have hlog2 : (1 / Real.log 2 : ℝ) ≠ 0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  rw [mul_eq_zero, or_iff_right hlog2]
  have hnonneg : ∀ x ∈ (Finset.univ : Finset ι),
      0 ≤ q x * InformationTheory.klFun (p x / q x) := fun x _ ↦
    mul_nonneg (le_of_lt (hq x))
      (InformationTheory.klFun_nonneg (div_nonneg (hp x) (le_of_lt (hq x))))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h
    ext x
    have hx := h x (Finset.mem_univ x)
    have hqx : q x ≠ 0 := ne_of_gt (hq x)
    rw [mul_eq_zero, or_iff_right hqx] at hx
    have hrat := (InformationTheory.klFun_eq_zero_iff
      (div_nonneg (hp x) (le_of_lt (hq x)))).mp hx
    exact (div_eq_one_iff_eq hqx).mp hrat
  · intro heq x _
    subst heq
    rw [div_self (ne_of_gt (hq x)), InformationTheory.klFun_one, mul_zero]

/-- Specialization of Gibbs' inequality to experimental and theoretical hit distributions
(`main.tex:398-404`, Equation (12)). -/
theorem klDivBits_exp_theo_nonneg {N g : ℕ} (hN : 0 < N) (hits : Fin N → Fin (g + 1)) :
    0 ≤ klDivBits (expHitProb hits) (theoHitProb g) :=
  klDivBits_nonneg (expHitProb_nonneg hits) (theoHitProb_pos g)
    (sum_expHitProb hN hits) (sum_theoHitProb g)

/-- Absolute difference per byte `d_byte = (1/g) ∑_{j=1}^g |t(e_j) - t(e'_j)|`
(`main.tex:407-409`, Equation (13)). -/
noncomputable def byteAbsDiff {g : ℕ} (e e' : Fin g → Fin 256) : ℝ :=
  (1 / (g : ℝ)) * ∑ j : Fin g, |((e j : ℕ) : ℝ) - ((e' j : ℕ) : ℝ)|

private theorem sum_abs_sub_fin_real (K : ℕ) :
    ∑ a : Fin K, ∑ b : Fin K, |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| =
      (K : ℝ) * ((K : ℝ) ^ 2 - 1) / 3 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib]
    simp only [Fin.val_castSucc, Fin.val_last, sub_self, abs_zero, add_zero]
    have hle : ∀ a : Fin k, |((a : ℕ) : ℝ) - (k : ℝ)| = (k : ℝ) - (a : ℝ) := by
      intro a
      have ha : ((a : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt a.isLt)
      rw [abs_of_nonpos (by linarith)]
      ring
    have hge : ∀ b : Fin k, |(k : ℝ) - ((b : ℕ) : ℝ)| = (k : ℝ) - (b : ℝ) := by
      intro b
      have hb : ((b : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt b.isLt)
      exact abs_of_nonneg (by linarith)
    simp_rw [hle, hge]
    have hsum_k : ∑ a : Fin k, ((k : ℝ) - (a : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have htri : ∑ a : Fin k, ((a : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        have hnat : 2 * ∑ a : Fin k, (a : ℕ) = k * (k - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ n)]
          have h := Finset.sum_range_id_mul_two k
          linarith
        have hcast : (2 : ℝ) * ∑ a : Fin k, ((a : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
          cases k with
          | zero => simp
          | succ m =>
            have h' : (2 * ∑ a : Fin (m + 1), (a : ℕ) : ℝ) = ((m + 1) * m : ℝ) := by
              exact_mod_cast hnat
            push_cast at h' ⊢
            linarith
        linarith
      rw [htri]
      ring
    rw [ih, hsum_k]
    push_cast
    ring

/-- Exact expected absolute difference between two independent uniform draws from `{0, …, K - 1}`:
`E[|X - Y|] = (K² - 1) / (3 K)`. -/
theorem expected_abs_sub_uniform (K : ℕ) (hK : 0 < K) :
    (∑ a : Fin K, ∑ b : Fin K, |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)|) / (K : ℝ) ^ 2 =
      ((K : ℝ) ^ 2 - 1) / (3 * (K : ℝ)) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  rw [sum_abs_sub_fin_real]
  field_simp [hK']

/-- Exact theoretical mean absolute difference for a single pair of uniform bytes in
`{0, …, 255}`: `E[|t(e_j) - t(e'_j)|] = 21845 / 256 = 85.33203125`. -/
theorem expected_singleByteAbsDiff_exact :
    (∑ a : Fin 256, ∑ b : Fin 256, |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)|) / (256 : ℝ) ^ 2 =
      21845 / 256 := by
  calc (∑ a : Fin 256, ∑ b : Fin 256, |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)|) / (256 : ℝ) ^ 2
      = (((256 : ℕ) : ℝ) ^ 2 - 1) / (3 * ((256 : ℕ) : ℝ)) :=
        expected_abs_sub_uniform 256 (by norm_num)
    _ = 21845 / 256 := by norm_num

private def splitAtEquiv {α : Type*} {g : ℕ} (j : Fin g) :
    (Fin g → α) ≃ α × ({k : Fin g // k ≠ j} → α) where
  toFun e := (e j, fun k ↦ e k.1)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv e := by
    ext i
    dsimp only
    split_ifs with h
    · rw [h]
    · rfl
  right_inv p := by
    ext x
    · simp
    · simp [x.2]

private theorem sum_pi_coord {K g : ℕ} (j : Fin g) (h : Fin K → ℝ) :
    ∑ e : Fin g → Fin K, h (e j) = (K : ℝ) ^ (g - 1) * ∑ a : Fin K, h a := by
  rw [← Equiv.sum_comp (splitAtEquiv j).symm, Fintype.sum_prod_type]
  have heval : ∀ (a : Fin K) (r : {k : Fin g // k ≠ j} → Fin K),
      h (((splitAtEquiv j).symm (a, r)) j) = h a := by
    intro a r
    simp [splitAtEquiv]
  simp_rw [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsub : Fintype.card {k : Fin g // k ≠ j} = g - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase j) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hcard : Fintype.card ({k : Fin g // k ≠ j} → Fin K) = K ^ (g - 1) := by
    rw [Fintype.card_fun, hsub, Fintype.card_fin]
  rw [hcard, ← Finset.mul_sum]
  push_cast
  rfl

/-- Exact theoretical mean absolute difference per byte `d̄_byte^t` for independent uniform
`g`-byte vectors `e, e' : Fin g → Fin 256` (`main.tex:407-410`, Equation (13)):
`E[byteAbsDiff e e'] = 21845 / 256 = 85.33203125`. -/
theorem expected_byteAbsDiff_exact (g : ℕ) (hg : 0 < g) :
    (∑ e : Fin g → Fin 256, ∑ e' : Fin g → Fin 256, byteAbsDiff e e') /
        ((256 : ℝ) ^ g) ^ 2 =
      21845 / 256 := by
  have hgne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have hcoord : ∀ j : Fin g,
      ∑ e : Fin g → Fin 256, ∑ e' : Fin g → Fin 256,
        |((e j : ℕ) : ℝ) - ((e' j : ℕ) : ℝ)| =
      ((256 : ℝ) ^ (g - 1)) ^ 2 *
        ∑ a : Fin 256, ∑ b : Fin 256, |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| := by
    intro j
    rw [sum_pi_coord j (fun a ↦ ∑ e' : Fin g → Fin 256,
      |((a : ℕ) : ℝ) - ((e' j : ℕ) : ℝ)|)]
    have hinner : ∀ a : Fin 256,
        ∑ e' : Fin g → Fin 256, |((a : ℕ) : ℝ) - ((e' j : ℕ) : ℝ)| =
          (256 : ℝ) ^ (g - 1) * ∑ b : Fin 256, |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| := by
      intro a
      exact sum_pi_coord j (fun b ↦ |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)|)
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  have hsum :
      ∑ e : Fin g → Fin 256, ∑ e' : Fin g → Fin 256, byteAbsDiff e e' =
        ((256 : ℝ) ^ (g - 1)) ^ 2 *
          ∑ a : Fin 256, ∑ b : Fin 256, |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| := by
    unfold byteAbsDiff
    simp_rw [← Finset.mul_sum]
    have hswap :
        (∑ e : Fin g → Fin 256, ∑ e' : Fin g → Fin 256, ∑ j : Fin g,
          |((e j : ℕ) : ℝ) - ((e' j : ℕ) : ℝ)|) =
        ∑ j : Fin g, ∑ e : Fin g → Fin 256, ∑ e' : Fin g → Fin 256,
          |((e j : ℕ) : ℝ) - ((e' j : ℕ) : ℝ)| := by
      conv_lhs =>
        arg 2; ext e
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel hgne, one_mul]
  have hpow : (256 : ℝ) ^ g = (256 : ℝ) ^ (g - 1) * (256 : ℝ) := by
    conv_lhs => rw [show g = (g - 1) + 1 by omega]
    rw [pow_succ]
  have h256 : ((256 : ℝ) ^ (g - 1)) ^ 2 ≠ 0 := by positivity
  rw [hsum, hpow, mul_pow, mul_div_mul_left _ _ h256]
  exact expected_singleByteAbsDiff_exact

/-- Two-decimal justification of `d̄_byte^t = 85.33` (`main.tex:410`):
`|21845 / 256 - 85.33| < 0.005`. -/
theorem expected_byteAbsDiff_approx :
    |(21845 : ℝ) / 256 - 85.33| < 0.005 := by
  norm_num

/-- Non-degenerate intended-domain witness inhabiting the diffusion/confusion, uniform
distribution, and collision-resistance indicator theorems on `N = 4` draws of 16-bit digests. -/
theorem statistical_indicators_nondegenerate_witness :
    ∃ (h₀ h₁ : Fin 4 → Cslib.BitString 16) (hits : Fin 4 → Fin 3),
      meanChangedProb 16 (changedBits h₀ h₁) = meanFlipProb 4 (flipCountAt h₀ h₁) ∧
      0 < meanChangedProb 16 (changedBits h₀ h₁) ∧
      meanChangedProb 16 (changedBits h₀ h₁) < 1 ∧
      ∑ ω : Fin 3, expHitCount hits ω = 4 ∧
      0 < klDivBits (expHitProb hits) (theoHitProb 2) := by
  let h₀ : Fin 4 → Cslib.BitString 16 := fun _ _ ↦ false
  let h₁ : Fin 4 → Cslib.BitString 16 := fun _ j ↦ decide (j.val < 8)
  let hits : Fin 4 → Fin 3 := fun _ ↦ 0
  refine ⟨h₀, h₁, hits, meanChangedProb_eq_meanFlipProb h₀ h₁, ?_, ?_, sum_expHitCount hits, ?_⟩
  · have hcb : ∀ i : Fin 4, changedBits h₀ h₁ i = 8 := by
      intro i
      change hammingDist (fun _ : Fin 16 ↦ false) (fun j : Fin 16 ↦ decide (j.val < 8)) = 8
      decide
    unfold meanChangedProb meanChangedBits
    simp [hcb]
  · have hcb : ∀ i : Fin 4, changedBits h₀ h₁ i = 8 := by
      intro i
      change hammingDist (fun _ : Fin 16 ↦ false) (fun j : Fin 16 ↦ decide (j.val < 8)) = 8
      decide
    unfold meanChangedProb meanChangedBits
    simp only [hcb, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  · have hge := klDivBits_exp_theo_nonneg (N := 4) (g := 2) (by norm_num) hits
    have hne : expHitProb hits ≠ theoHitProb 2 := by
      intro heq
      have h1 := congrFun heq 1
      have hexp : expHitProb hits 1 = 0 := by
        unfold expHitProb expHitCount
        simp [hits]
      have hpos : 0 < theoHitProb 2 1 := theoHitProb_pos 2 1
      linarith
    have hkl_ne : klDivBits (expHitProb hits) (theoHitProb 2) ≠ 0 := by
      intro h0
      exact hne ((klDivBits_eq_zero_iff (expHitProb_nonneg hits) (theoHitProb_pos 2)
        (sum_expHitProb (by norm_num) hits) (sum_theoHitProb 2)).mp h0)
    exact lt_of_le_of_ne hge hkl_ne.symm

end Papers.arxiv_2105_14788
