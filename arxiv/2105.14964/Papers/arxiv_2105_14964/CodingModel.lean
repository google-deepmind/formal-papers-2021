module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Astrid Barreiro,
   Gabriele Liga, Alex Alvarado, "A Capacity Region Outer Bound for the Two-User Perturbative
   Nonlinear Fiber Optical Channel", arXiv:2105.14964 (v3), https://arxiv.org/abs/2105.14964.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14964.ChannelModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Two-User Interference Channel Block Codes, ASE Noise Law, and Capacity Region

This module formalizes the two-user interference channel block coding model (Figure 1, Section II,
Equation (3), and Section III, Equation (4)), the circularly symmetric complex Gaussian amplified
spontaneous emission (ASE) noise law, the operational average block error probability, achievable
rate pairs, and the operational capacity region $\mathcal{C}$ of the memoryless approximated
two-user WDM channel (Equations (5)–(6)) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_14964.TwoUserBlockCode`: length-$n$ two-user interference channel block code.
* `Papers.arxiv_2105_14964.CodeSatisfiesPerCodewordPower`: strict per-codeword average power
  constraint (Equation (3)) and its implication for `HasBlockPowerConstraint`.
* `Papers.arxiv_2105_14964.jointErrorEvent`, `Papers.arxiv_2105_14964.blockErrorProb`,
  `Papers.arxiv_2105_14964.user1ErrorProb`, `Papers.arxiv_2105_14964.user2ErrorProb`,
  `Papers.arxiv_2105_14964.fanoEpsilon`: decoding error events, probabilities, and Fano remainder.
* `Papers.arxiv_2105_14964.complexGaussianNoise`, `Papers.arxiv_2105_14964.blockNoiseLaw`:
  i.i.d. circularly symmetric complex Gaussian noise $\mathcal{CN}(0, 2\sigma^2)$ with per-component
  variance $\sigma^2$.
* `Papers.arxiv_2105_14964.memlessCodewordError`,
  `Papers.arxiv_2105_14964.memlessAvgBlockError`,
  `Papers.arxiv_2105_14964.IsAchievableRatePair`,
  `Papers.arxiv_2105_14964.capacityRegion`: operational achievability and capacity region
  $\mathcal{C}(g_{(x)}, g_{(w)}, P_1, P_2, \sigma)$.

## Source correspondence

* Section II, Equation (3): `CodeSatisfiesPerCodewordPower`.
* Section II & III, Figure 1 and Equation (4): `TwoUserBlockCode`,
  `jointErrorEvent`, `blockErrorProb`, `user1ErrorProb`, `user2ErrorProb`, `complexGaussianNoise`,
  `blockNoiseLaw`, `memlessCodewordError`, `memlessAvgBlockError`, `IsAchievableRatePair`,
  `capacityRegion`.
* Appendix A, line 231: `fanoEpsilon`, `tendsto_fanoEpsilon_zero`.

## Formalization Notes

None in the block coding, noise law, or operational capacity region definitions.
-/

public section

namespace Papers.arxiv_2105_14964

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real ENNReal

noncomputable section

/-! ### Section III & Figure 1: Two-User Interference Channel Block Codes -/

/-- A length-$n$ block code with message cardinalities $(M_1, M_2)$ for the two-user WDM
interference channel (Section III and Figure 1), consisting of two independent encoders mapping
messages in $\mathrm{Fin}\, M_1$ and $\mathrm{Fin}\, M_2$ to length-$n$ complex codewords
$X^n, W^n$, and two independent decoders mapping received sequences $Y^n, Z^n \in \mathbb{C}^n$ to
message estimates $\hat{M}_1, \hat{M}_2$. -/
@[ext]
structure TwoUserBlockCode (n M₁ M₂ : ℕ) where
  /-- Encoder 1 mapping a message $M_1 \in \mathrm{Fin}\, M_1$ to a codeword $X^n(M_1)$. -/
  enc1 : Fin M₁ → Fin n → ℂ
  /-- Encoder 2 mapping a message $M_2 \in \mathrm{Fin}\, M_2$ to a codeword $W^n(M_2)$. -/
  enc2 : Fin M₂ → Fin n → ℂ
  /-- Decoder 1 mapping a received sequence $Y^n$ to a message estimate $\hat{M}_1(Y^n)$. -/
  dec1 : (Fin n → ℂ) → Fin M₁
  /-- Decoder 2 mapping a received sequence $Z^n$ to a message estimate $\hat{M}_2(Z^n)$. -/
  dec2 : (Fin n → ℂ) → Fin M₂

/-- Strict per-codeword average power constraint (Section II, Equation (3)): every individual
codeword of user 1 has block-average power at most $P_1$, and every individual codeword of user 2
has block-average power at most $P_2$. -/
def CodeSatisfiesPerCodewordPower {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (P₁ P₂ : ℝ) : Prop :=
  (∀ m₁ : Fin M₁, (∑ k : Fin n, ‖C.enc1 m₁ k‖ ^ 2) / (n : ℝ) ≤ P₁) ∧
    (∀ m₂ : Fin M₂, (∑ k : Fin n, ‖C.enc2 m₂ k‖ ^ 2) / (n : ℝ) ≤ P₂)

/-- Characterization of `CodeSatisfiesPerCodewordPower`. -/
@[simp, grind =]
theorem codeSatisfiesPerCodewordPower_iff {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (P₁ P₂ : ℝ) :
    CodeSatisfiesPerCodewordPower C P₁ P₂ ↔
      (∀ m₁ : Fin M₁, (∑ k : Fin n, ‖C.enc1 m₁ k‖ ^ 2) / (n : ℝ) ≤ P₁) ∧
        (∀ m₂ : Fin M₂, (∑ k : Fin n, ‖C.enc2 m₂ k‖ ^ 2) / (n : ℝ) ≤ P₂) := by rfl

private theorem integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) P := ha_int.add hs_int
    simpa [Finset.sum_insert ha] using hadd

private theorem integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∑ i ∈ s, ∫ ω, f i ω ∂P) = ∫ ω, (∑ i ∈ s, f i ω) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ← integral_add ha_int hs_int]
    congr 1; ext ω; rw [Finset.sum_insert ha]

/-- Any code satisfying the deterministic per-codeword power constraint
`CodeSatisfiesPerCodewordPower C P₁ P₂` automatically satisfies the expectation-form block power
constraint `HasBlockPowerConstraint` under any probability distribution on message pairs
$(M_1, M_2)$. -/
theorem CodeSatisfiesPerCodewordPower.hasBlockPowerConstraint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n M₁ M₂ : ℕ} {C : TwoUserBlockCode n M₁ M₂}
    {P₁ P₂ : ℝ} (hpow : CodeSatisfiesPerCodewordPower C P₁ P₂)
    {m₁ : Ω → Fin M₁} {m₂ : Ω → Fin M₂}
    (hm₁ : ∀ k : Fin n, Integrable (fun ω ↦ ‖C.enc1 (m₁ ω) k‖ ^ 2) P)
    (hm₂ : ∀ k : Fin n, Integrable (fun ω ↦ ‖C.enc2 (m₂ ω) k‖ ^ 2) P) :
    HasBlockPowerConstraint n P
      (fun k ω ↦ C.enc1 (m₁ ω) k) (fun k ω ↦ C.enc2 (m₂ ω) k) P₁ P₂ := by
  rw [hasBlockPowerConstraint_iff, blockAvgPower_def, blockAvgPower_def]
  constructor
  · have hsum : (∑ k : Fin n, symbolPower P (fun ω ↦ C.enc1 (m₁ ω) k)) =
        ∫ ω, (∑ k : Fin n, ‖C.enc1 (m₁ ω) k‖ ^ 2) ∂P := by
      simp only [symbolPower_def]
      exact integral_finset_sum_local Finset.univ fun k _ ↦ hm₁ k
    rw [hsum, ← integral_div]
    calc
      ∫ ω, (∑ k : Fin n, ‖C.enc1 (m₁ ω) k‖ ^ 2) / (n : ℝ) ∂P ≤ ∫ _ω, P₁ ∂P :=
        integral_mono ((integrable_finset_sum_local Finset.univ fun k _ ↦ hm₁ k).div_const _)
          (integrable_const P₁) (fun ω ↦ hpow.1 (m₁ ω))
      _ = P₁ := by simp
  · have hsum : (∑ k : Fin n, symbolPower P (fun ω ↦ C.enc2 (m₂ ω) k)) =
        ∫ ω, (∑ k : Fin n, ‖C.enc2 (m₂ ω) k‖ ^ 2) ∂P := by
      simp only [symbolPower_def]
      exact integral_finset_sum_local Finset.univ fun k _ ↦ hm₂ k
    rw [hsum, ← integral_div]
    calc
      ∫ ω, (∑ k : Fin n, ‖C.enc2 (m₂ ω) k‖ ^ 2) / (n : ℝ) ∂P ≤ ∫ _ω, P₂ ∂P :=
        integral_mono ((integrable_finset_sum_local Finset.univ fun k _ ↦ hm₂ k).div_const _)
          (integrable_const P₂) (fun ω ↦ hpow.2 (m₂ ω))
      _ = P₂ := by simp

/-! ### Decoding Error Events, Probabilities, and Fano Remainder -/

/-- Joint decoding error event $\{(\hat{M}_1(Y^n), \hat{M}_2(Z^n)) \ne (M_1, M_2)\}$ for a
two-user block code `C`. -/
def jointErrorEvent {Ω : Type*} {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) : Set Ω :=
  {ω | (C.dec1 (Y_n ω), C.dec2 (Z_n ω)) ≠ (m₁ ω, m₂ ω)}

/-- User 1 individual decoding error event $\{\hat{M}_1(Y^n) \ne M_1\}$. -/
def user1ErrorEvent {Ω : Type*} {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (Y_n : Ω → Fin n → ℂ) : Set Ω :=
  {ω | C.dec1 (Y_n ω) ≠ m₁ ω}

/-- User 2 individual decoding error event $\{\hat{M}_2(Z^n) \ne M_2\}$. -/
def user2ErrorEvent {Ω : Type*} {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₂ : Ω → Fin M₂) (Z_n : Ω → Fin n → ℂ) : Set Ω :=
  {ω | C.dec2 (Z_n ω) ≠ m₂ ω}

/-- The joint decoding error event is the union of the individual user decoding error events. -/
theorem jointErrorEvent_eq_union {Ω : Type*} {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) :
    jointErrorEvent C m₁ m₂ Y_n Z_n =
      user1ErrorEvent C m₁ Y_n ∪ user2ErrorEvent C m₂ Z_n := by
  ext ω
  simp only [jointErrorEvent, user1ErrorEvent, user2ErrorEvent, Set.mem_ofPred_eq, Set.mem_union,
    ne_eq, Prod.mk.injEq, not_and_or]

/-- Block decoding error probability
$P_e^{(n)} = \mathrm{Pr}((\hat{M}_1(Y^n), \hat{M}_2(Z^n)) \ne (M_1, M_2))$. -/
def blockErrorProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) : ℝ :=
  P.real (jointErrorEvent C m₁ m₂ Y_n Z_n)

/-- Definitional unfolding of `blockErrorProb`. -/
theorem blockErrorProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) :
    blockErrorProb P C m₁ m₂ Y_n Z_n = P.real (jointErrorEvent C m₁ m₂ Y_n Z_n) := by rfl

/-- Individual decoding error probability $\mathrm{Pr}(\hat{M}_1(Y^n) \ne M_1)$ for user 1. -/
def user1ErrorProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (Y_n : Ω → Fin n → ℂ) : ℝ :=
  P.real {ω | C.dec1 (Y_n ω) ≠ m₁ ω}

/-- Definitional unfolding of `user1ErrorProb`. -/
theorem user1ErrorProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (Y_n : Ω → Fin n → ℂ) :
    user1ErrorProb P C m₁ Y_n = P.real {ω | C.dec1 (Y_n ω) ≠ m₁ ω} := by rfl

/-- Individual decoding error probability $\mathrm{Pr}(\hat{M}_2(Z^n) \ne M_2)$ for user 2. -/
def user2ErrorProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₂ : Ω → Fin M₂) (Z_n : Ω → Fin n → ℂ) : ℝ :=
  P.real {ω | C.dec2 (Z_n ω) ≠ m₂ ω}

/-- Definitional unfolding of `user2ErrorProb`. -/
theorem user2ErrorProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₂ : Ω → Fin M₂) (Z_n : Ω → Fin n → ℂ) :
    user2ErrorProb P C m₂ Z_n = P.real {ω | C.dec2 (Z_n ω) ≠ m₂ ω} := by rfl

/-- The block decoding error probability is nonnegative. -/
theorem blockErrorProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) :
    0 ≤ blockErrorProb P C m₁ m₂ Y_n Z_n :=
  measureReal_nonneg

/-- User 1's individual decoding error probability is bounded above by $P_e^{(n)}$. -/
theorem user1ErrorProb_le_blockErrorProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) :
    user1ErrorProb P C m₁ Y_n ≤ blockErrorProb P C m₁ m₂ Y_n Z_n := by
  unfold user1ErrorProb blockErrorProb
  rw [jointErrorEvent_eq_union]
  exact measureReal_mono Set.subset_union_left

/-- User 2's individual decoding error probability is bounded above by $P_e^{(n)}$. -/
theorem user2ErrorProb_le_blockErrorProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) :
    user2ErrorProb P C m₂ Z_n ≤ blockErrorProb P C m₁ m₂ Y_n Z_n := by
  unfold user2ErrorProb blockErrorProb
  rw [jointErrorEvent_eq_union]
  exact measureReal_mono Set.subset_union_right

/-- Union bound relating the joint block decoding error probability to the sum of the two
individual user decoding error probabilities. -/
theorem blockErrorProb_le_add_userErrorProb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n M₁ M₂ : ℕ} (C : TwoUserBlockCode n M₁ M₂)
    (m₁ : Ω → Fin M₁) (m₂ : Ω → Fin M₂) (Y_n Z_n : Ω → Fin n → ℂ) :
    blockErrorProb P C m₁ m₂ Y_n Z_n ≤
      user1ErrorProb P C m₁ Y_n + user2ErrorProb P C m₂ Z_n := by
  unfold blockErrorProb user1ErrorProb user2ErrorProb
  rw [jointErrorEvent_eq_union]
  exact measureReal_union_le (user1ErrorEvent C m₁ Y_n) (user2ErrorEvent C m₂ Z_n)

/-- Fano per-symbol remainder term $\epsilon_n = 1/n + P_e^{(n)} R$ appearing in the converse
derivation of Appendix A. -/
def fanoEpsilon (n : ℕ) (pe R : ℝ) : ℝ :=
  1 / (n : ℝ) + pe * R

/-- Definitional unfolding of `fanoEpsilon`. -/
theorem fanoEpsilon_def (n : ℕ) (pe R : ℝ) : fanoEpsilon n pe R = 1 / (n : ℝ) + pe * R := by rfl

/-- For nonnegative error probability $P_e^{(n)} \ge 0$ and rate $R \ge 0$, `fanoEpsilon` is
nonnegative. -/
theorem fanoEpsilon_nonneg (n : ℕ) {pe R : ℝ} (hpe : 0 ≤ pe) (hR : 0 ≤ R) :
    0 ≤ fanoEpsilon n pe R := by unfold fanoEpsilon; positivity

/-- As the blocklength $n \to \infty$ and the block error probability $P_e^{(n)} \to 0$, the Fano
remainder sequence $\epsilon_n = 1/n + P_e^{(n)} R$ converges to $0$. -/
theorem tendsto_fanoEpsilon_zero {pe : ℕ → ℝ} (R : ℝ) (hpe : Tendsto pe atTop (nhds 0)) :
    Tendsto (fun n ↦ fanoEpsilon n (pe n) R) atTop (nhds 0) := by
  unfold fanoEpsilon
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ pe n * R) atTop (nhds 0) := by
    simpa [zero_mul] using hpe.mul_const R
  simpa [add_zero] using h1.add h2

/-! ### Operational Noise Law, Achievability, and Capacity Region of Channel (5)–(6) -/

/-- Circularly symmetric complex Gaussian ASE noise law $\mathcal{CN}(0, 2\sigma^2)$ on
$\mathbb{C}$ whose real and imaginary components are independent $\mathcal{N}(0, \sigma^2)$ random
variables (so $\mathrm{cov}(N^R, N^I) = \sigma^2 I_2$ and $\mathbb{E}[|N|^2] = 2\sigma^2$, matching
Section II and Appendix A Equations (17)–(22)). -/
def complexGaussianNoise (σ : ℝ) : Measure ℂ :=
  ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))).map
    Complex.equivRealProdCLM.symm

/-- Definitional unfolding of `complexGaussianNoise`. -/
theorem complexGaussianNoise_def (σ : ℝ) :
    complexGaussianNoise σ =
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).prod (gaussianReal 0 (Real.toNNReal (σ ^ 2)))).map
        Complex.equivRealProdCLM.symm := by rfl

/-- `complexGaussianNoise σ` is a probability measure on $\mathbb{C}$. -/
instance instIsProbabilityMeasureComplexGaussianNoise (σ : ℝ) :
    IsProbabilityMeasure (complexGaussianNoise σ) := by
  unfold complexGaussianNoise
  exact ⟨by
    rw [Measure.map_apply Complex.equivRealProdCLM.symm.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Pushforward of `complexGaussianNoise σ` by `Complex.re` is `gaussianReal 0 ⟨σ ^ 2, _⟩`. -/
theorem map_re_complexGaussianNoise (σ : ℝ) :
    (complexGaussianNoise σ).map Complex.re = gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
  unfold complexGaussianNoise
  rw [Measure.map_map Complex.continuous_re.measurable
    Complex.equivRealProdCLM.symm.continuous.measurable]
  have hcomp : Complex.re ∘ ⇑Complex.equivRealProdCLM.symm = Prod.fst := by
    ext p
    change (Complex.equivRealProdCLM.symm p).re = p.1
    rw [Complex.equivRealProdCLM_symm_apply]
    simp
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

/-- Joint i.i.d. complex Gaussian noise law on `(Fin n → ℂ) × (Fin n → ℂ)` for the two receivers
over a length-$n$ transmission block. -/
def blockNoiseLaw (n : ℕ) (σ : ℝ) : Measure ((Fin n → ℂ) × (Fin n → ℂ)) :=
  (Measure.pi fun _ : Fin n ↦ complexGaussianNoise σ).prod
    (Measure.pi fun _ : Fin n ↦ complexGaussianNoise σ)

/-- Definitional unfolding of `blockNoiseLaw`. -/
theorem blockNoiseLaw_def (n : ℕ) (σ : ℝ) :
    blockNoiseLaw n σ =
      (Measure.pi fun _ : Fin n ↦ complexGaussianNoise σ).prod
        (Measure.pi fun _ : Fin n ↦ complexGaussianNoise σ) := by rfl

/-- `blockNoiseLaw n σ` is a probability measure on `(Fin n → ℂ) × (Fin n → ℂ)`. -/
instance instIsProbabilityMeasureBlockNoiseLaw (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (blockNoiseLaw n σ) := by
  unfold blockNoiseLaw
  infer_instance

/-- Conditional joint decoding error probability given transmitted message pair $(m_1, m_2)$ for
the memoryless two-user WDM channel (Equations (5)–(6)) under i.i.d. noise `blockNoiseLaw n σ`. -/
def memlessCodewordError (g_x g_w : ℂ) (σ : ℝ) {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
  blockErrorProb (blockNoiseLaw n σ) C (fun _ ↦ m₁) (fun _ ↦ m₂)
    (fun nw k ↦ memlessOutputY g_x (C.enc1 m₁ k) (C.enc2 m₂ k) (nw.1 k))
    (fun nw k ↦ memlessOutputZ g_w (C.enc1 m₁ k) (C.enc2 m₂ k) (nw.2 k))

/-- Definitional unfolding of `memlessCodewordError`. -/
theorem memlessCodewordError_def (g_x g_w : ℂ) (σ : ℝ) {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    memlessCodewordError g_x g_w σ C m₁ m₂ =
      blockErrorProb (blockNoiseLaw n σ) C (fun _ ↦ m₁) (fun _ ↦ m₂)
        (fun nw k ↦ memlessOutputY g_x (C.enc1 m₁ k) (C.enc2 m₂ k) (nw.1 k))
        (fun nw k ↦ memlessOutputZ g_w (C.enc1 m₁ k) (C.enc2 m₂ k) (nw.2 k)) := by rfl

/-- `memlessCodewordError` is nonnegative. -/
theorem memlessCodewordError_nonneg (g_x g_w : ℂ) (σ : ℝ) {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    0 ≤ memlessCodewordError g_x g_w σ C m₁ m₂ :=
  blockErrorProb_nonneg _ _ _ _ _ _

/-- Average joint block error probability $P_e^{(n)} = \Pr((\hat{M}_1(\tilde{Y}^n),
\hat{M}_2(\tilde{Z}^n)) \ne (M_1, M_2))$ (Equation (4)) under independent uniform messages
$(M_1, M_2) \in \mathrm{Fin}\, M_1 \times \mathrm{Fin}\, M_2$ and i.i.d. complex Gaussian noise
`blockNoiseLaw n σ`. -/
def memlessAvgBlockError (g_x g_w : ℂ) (σ : ℝ) {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode n M₁ M₂) : ℝ :=
  (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, memlessCodewordError g_x g_w σ C m₁ m₂) /
    ((M₁ : ℝ) * (M₂ : ℝ))

/-- Definitional unfolding of `memlessAvgBlockError`. -/
theorem memlessAvgBlockError_def (g_x g_w : ℂ) (σ : ℝ) {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode n M₁ M₂) :
    memlessAvgBlockError g_x g_w σ C =
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, memlessCodewordError g_x g_w σ C m₁ m₂) /
        ((M₁ : ℝ) * (M₂ : ℝ)) := by rfl

/-- `memlessAvgBlockError` is nonnegative. -/
theorem memlessAvgBlockError_nonneg (g_x g_w : ℂ) (σ : ℝ) {n M₁ M₂ : ℕ}
    (C : TwoUserBlockCode n M₁ M₂) :
    0 ≤ memlessAvgBlockError g_x g_w σ C :=
  div_nonneg
    (Finset.sum_nonneg fun m₁ _ ↦ Finset.sum_nonneg fun m₂ _ ↦
      memlessCodewordError_nonneg g_x g_w σ C m₁ m₂)
    (by positivity)

/-- If every codeword pair has error probability at most $\delta$, then `memlessAvgBlockError` is
at most $\delta$ (when $M_1, M_2 \ge 1$). -/
theorem memlessAvgBlockError_le_of_forall_le {g_x g_w : ℂ} {σ δ : ℝ} {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {C : TwoUserBlockCode n M₁ M₂}
    (h : ∀ m₁ m₂, memlessCodewordError g_x g_w σ C m₁ m₂ ≤ δ) :
    memlessAvgBlockError g_x g_w σ C ≤ δ := by
  rw [memlessAvgBlockError_def]
  have hden : (0 : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  calc
    ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, memlessCodewordError g_x g_w σ C m₁ m₂ ≤
        ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, δ :=
      Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ h m₁ m₂
    _ = δ * ((M₁ : ℝ) * (M₂ : ℝ)) := by simp [mul_comm, mul_left_comm]

/-- Operational achievability of a rate pair $(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$ for the
memoryless approximated two-user WDM channel (Equations (5)–(6)) under per-codeword average power
constraints $(P_1, P_2)$ (Equation (3)) and ASE noise variance $\sigma^2$ per real dimension
(Section III, lines 117–121). -/
def IsAchievableRatePair (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
    ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode n (M₁ n) (M₂ n)),
      (∀ n, 1 ≤ n →
        1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
        (2 : ℝ) ^ ((n : ℝ) * R.1) ≤ (M₁ n : ℝ) ∧
        (2 : ℝ) ^ ((n : ℝ) * R.2) ≤ (M₂ n : ℝ) ∧
        Measurable (C n).dec1 ∧ Measurable (C n).dec2 ∧
        CodeSatisfiesPerCodewordPower (C n) P₁ P₂) ∧
      Tendsto (fun n ↦ memlessAvgBlockError g_x g_w σ (C n)) atTop (nhds 0)

/-- Characterization of `IsAchievableRatePair`. -/
theorem isAchievableRatePair_def (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) (R : ℝ × ℝ) :
    IsAchievableRatePair g_x g_w P₁ P₂ σ R =
      (0 ≤ R.1 ∧ 0 ≤ R.2 ∧
        ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, TwoUserBlockCode n (M₁ n) (M₂ n)),
          (∀ n, 1 ≤ n →
            1 ≤ M₁ n ∧ 1 ≤ M₂ n ∧
            (2 : ℝ) ^ ((n : ℝ) * R.1) ≤ (M₁ n : ℝ) ∧
            (2 : ℝ) ^ ((n : ℝ) * R.2) ≤ (M₂ n : ℝ) ∧
            Measurable (C n).dec1 ∧ Measurable (C n).dec2 ∧
            CodeSatisfiesPerCodewordPower (C n) P₁ P₂) ∧
          Tendsto (fun n ↦ memlessAvgBlockError g_x g_w σ (C n)) atTop (nhds 0)) := by rfl

/-- Capacity region $\mathcal{C}(g_{(x)}, g_{(w)}, P_1, P_2, \sigma) \subseteq \mathbb{R}^2$ of
the memoryless approximated two-user WDM channel (Equations (5)–(6)), defined as the topological
closure of the set of achievable rate pairs (Section III, line 121). -/
def capacityRegion (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) : Set (ℝ × ℝ) :=
  closure {R : ℝ × ℝ | IsAchievableRatePair g_x g_w P₁ P₂ σ R}

/-- Definitional unfolding of `capacityRegion`. -/
theorem capacityRegion_def (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) :
    capacityRegion g_x g_w P₁ P₂ σ =
      closure {R : ℝ × ℝ | IsAchievableRatePair g_x g_w P₁ P₂ σ R} := by rfl

/-- Every achievable rate pair belongs to the capacity region $\mathcal{C}$. -/
theorem IsAchievableRatePair.mem_capacityRegion {g_x g_w : ℂ} {P₁ P₂ σ : ℝ} {R : ℝ × ℝ}
    (hR : IsAchievableRatePair g_x g_w P₁ P₂ σ R) :
    R ∈ capacityRegion g_x g_w P₁ P₂ σ :=
  subset_closure hR

/-- For nonnegative transmit power budgets $P_1, P_2 \ge 0$, the zero rate pair $(0, 0)$ is
achievable (via singleton all-zero codebooks), so `capacityRegion` is nonempty. -/
theorem isAchievableRatePair_zero {g_x g_w : ℂ} {P₁ P₂ σ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    IsAchievableRatePair g_x g_w P₁ P₂ σ (0, 0) := by
  refine ⟨le_rfl, le_rfl, fun _ ↦ 1, fun _ ↦ 1,
    fun n ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩, ?_, ?_⟩
  · intro n _
    refine ⟨le_rfl, le_rfl, by simp, by simp, measurable_const, measurable_const, ?_⟩
    rw [codeSatisfiesPerCodewordPower_iff]
    exact ⟨fun _ ↦ by simpa using hP₁, fun _ ↦ by simpa using hP₂⟩
  · have hzero : ∀ n, memlessAvgBlockError g_x g_w σ
        (⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ : TwoUserBlockCode n 1 1) = 0 := by
      intro n
      rw [memlessAvgBlockError_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
        mul_one, div_one, memlessCodewordError_def, blockErrorProb, jointErrorEvent]
      have hempty : {nw : (Fin n → ℂ) × (Fin n → ℂ) | ((0 : Fin 1), (0 : Fin 1)) ≠ (0, 0)} = ∅ := by
        ext nw; simp
      rw [hempty, measureReal_empty]
    simp [hzero]

/-- For nonnegative transmit power budgets $P_1, P_2 \ge 0$, $(0, 0) \in \mathcal{C}$. -/
theorem zero_mem_capacityRegion {g_x g_w : ℂ} {P₁ P₂ σ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0 : ℝ × ℝ) ∈ capacityRegion g_x g_w P₁ P₂ σ :=
  (isAchievableRatePair_zero hP₁ hP₂).mem_capacityRegion

end

end Papers.arxiv_2105_14964
