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

/-!
# Interactive Secret-Key Agreement Protocol Definitions

This module defines the `ℓ`-round interactive secret-key (SK) agreement protocol structure
`SKProtocol`, its joint sample space `ProtocolSpace` and product probability measure
`protocolMeasure`, and the round-by-round public transcripts and final secret keys for
Günlü, Maurer, and Ribeiro (`arXiv:2105.01350v3`, Section II, Fig. 1 and Definition 1).

## Main declarations

- `SKProtocol`: `ℓ`-round interactive SK agreement protocol operating on `n`-bit quantized
  observations `(X_q^n, Y_q^n)` with independent local randomness `(RandA, μA)` and
  `(RandB, μB)`, finite message alphabet `Msg`, and finite key alphabet `Key`.
- `ProtocolSpace`, `protocolMeasure`, `instIsProbabilityMeasureProtocolMeasure`: Joint
  probability space `(source, M_A, M_B)` for running a protocol `P : SKProtocol n ℓ`.
- `SKProtocol.transcriptRound`, `SKProtocol.transcriptHalf`, `SKProtocol.transcriptRoundRV`,
  `SKProtocol.transcriptHalfRV`, `SKProtocol.transcript`, `SKProtocol.outputKeyA`,
  `SKProtocol.outputKeyB`: Public communication transcripts and final output keys.

## Source correspondence

- `arXiv:2105.01350v3`, Section II (lines 278, 358–369, Fig. 1 ``,
  Definition 1 ``).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### Multi-Round Interactive SK Agreement Protocols (Section II & Definition 1) -/

/-- An `ℓ`-round interactive secret-key agreement protocol operating on `n`-bit quantized
observations `(X_q^n, Y_q^n)` with independent local randomness spaces `(RandA, μA)` and
`(RandB, μB)`, finite public message alphabet `Msg`, and finite key alphabet `Key`.

In round `k` (`0 ≤ k < ℓ`), Alice generates message `F_{2k+1}` from `(X_q^n, M_A, F^{2k})` and
Bob generates message `F_{2k+2}` from `(Y_q^n, M_B, F^{2k+1})`. After `ℓ` rounds, Alice outputs
`K_A` from `(X_q^n, M_A, F^{2ℓ})` and Bob outputs `K_B` from `(Y_q^n, M_B, F^{2ℓ})`. -/
structure SKProtocol (n ℓ : ℕ) where
  /-- Alice's local randomness sample space. -/
  RandA : Type
  /-- Measurable space on Alice's local randomness. -/
  [instMeasRandA : MeasurableSpace RandA]
  /-- Probability distribution of Alice's local randomness. -/
  μA : Measure RandA
  /-- `μA` is a probability measure. -/
  [instProbRandA : IsProbabilityMeasure μA]
  /-- Bob's local randomness sample space. -/
  RandB : Type
  /-- Measurable space on Bob's local randomness. -/
  [instMeasRandB : MeasurableSpace RandB]
  /-- Probability distribution of Bob's local randomness. -/
  μB : Measure RandB
  /-- `μB` is a probability measure. -/
  [instProbRandB : IsProbabilityMeasure μB]
  /-- Finite public message alphabet. -/
  Msg : Type
  /-- Finiteness of `Msg`. -/
  [instFintypeMsg : Fintype Msg]
  /-- Measurable space on `Msg`. -/
  [instMeasMsg : MeasurableSpace Msg]
  /-- Discrete measurability of `Msg`. -/
  [instDiscMsg : DiscreteMeasurableSpace Msg]
  /-- Finite secret-key alphabet `𝒦_A = 𝒦_B`. -/
  Key : Type
  /-- Finiteness of `Key`. -/
  [instFintypeKey : Fintype Key]
  /-- Measurable space on `Key`. -/
  [instMeasKey : MeasurableSpace Key]
  /-- Discrete measurability of `Key`. -/
  [instDiscKey : DiscreteMeasurableSpace Key]
  /-- Alice's encoder at round `k`: maps `(X_q^n, M_A, F^{2k})` to `F_{2k+1}`. -/
  aliceSend : (k : Fin ℓ) → (Fin n → Bool) → RandA → (Fin (2 * k.val) → Msg) → Msg
  /-- Measurability of Alice's encoder in her local randomness `M_A`. -/
  aliceSend_measurable : ∀ (k : Fin ℓ) (x : Fin n → Bool) (hist : Fin (2 * k.val) → Msg),
    Measurable (fun rA ↦ aliceSend k x rA hist)
  /-- Bob's encoder at round `k`: maps `(Y_q^n, M_B, F^{2k+1})` to `F_{2k+2}`. -/
  bobSend : (k : Fin ℓ) → (Fin n → Bool) → RandB → (Fin (2 * k.val + 1) → Msg) → Msg
  /-- Measurability of Bob's encoder in his local randomness `M_B`. -/
  bobSend_measurable : ∀ (k : Fin ℓ) (y : Fin n → Bool) (hist : Fin (2 * k.val + 1) → Msg),
    Measurable (fun rB ↦ bobSend k y rB hist)
  /-- Alice's key decoder: maps `(X_q^n, M_A, F^{2ℓ})` to `K_A`. -/
  keyA : (Fin n → Bool) → RandA → (Fin (2 * ℓ) → Msg) → Key
  /-- Measurability of Alice's key decoder in her local randomness `M_A`. -/
  keyA_measurable : ∀ (x : Fin n → Bool) (hist : Fin (2 * ℓ) → Msg),
    Measurable (fun rA ↦ keyA x rA hist)
  /-- Bob's key decoder: maps `(Y_q^n, M_B, F^{2ℓ})` to `K_B`. -/
  keyB : (Fin n → Bool) → RandB → (Fin (2 * ℓ) → Msg) → Key
  /-- Measurability of Bob's key decoder in his local randomness `M_B`. -/
  keyB_measurable : ∀ (y : Fin n → Bool) (hist : Fin (2 * ℓ) → Msg),
    Measurable (fun rB ↦ keyB y rB hist)

attribute [scoped instance] SKProtocol.instMeasRandA SKProtocol.instProbRandA
  SKProtocol.instMeasRandB SKProtocol.instProbRandB
  SKProtocol.instFintypeMsg SKProtocol.instMeasMsg SKProtocol.instDiscMsg
  SKProtocol.instFintypeKey SKProtocol.instMeasKey SKProtocol.instDiscKey

/-- Joint sample space `(source, M_A, M_B)` for running a protocol `P : SKProtocol n ℓ`. -/
abbrev ProtocolSpace {n ℓ : ℕ} (P : SKProtocol n ℓ) : Type :=
  (Fin n → Bool × ℝ × ℝ × ℝ) × P.RandA × P.RandB

/-- Joint probability measure `satelliteBlockMeasure n w Q ⊗ μA ⊗ μB` on `ProtocolSpace P`. -/
noncomputable def protocolMeasure {n ℓ : ℕ} (w Q : ℝ) (P : SKProtocol n ℓ) :
    Measure (ProtocolSpace P) :=
  (satelliteBlockMeasure n w Q).prod (P.μA.prod P.μB)

lemma protocolMeasure_def {n ℓ : ℕ} (w Q : ℝ) (P : SKProtocol n ℓ) :
    protocolMeasure w Q P = (satelliteBlockMeasure n w Q).prod (P.μA.prod P.μB) := by rfl

/-- `protocolMeasure w Q P` is a probability measure. -/
instance instIsProbabilityMeasureProtocolMeasure {n ℓ : ℕ} (w Q : ℝ) (P : SKProtocol n ℓ) :
    IsProbabilityMeasure (protocolMeasure w Q P) := by
  unfold protocolMeasure; infer_instance

namespace SKProtocol

/-- Public transcript `F^{2k}` after `k` completed rounds (`k ≤ ℓ`). -/
def transcriptRound {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    (k : ℕ) → k ≤ ℓ → (Fin n → Bool) → (Fin n → Bool) → P.RandA → P.RandB →
      (Fin (2 * k) → P.Msg)
  | 0, _, _, _, _, _ => fun j ↦ Fin.elim0 j
  | k + 1, hk, x, y, rA, rB =>
    let prev := P.transcriptRound k (Nat.le_of_succ_le hk) x y rA rB
    let mA := P.aliceSend ⟨k, hk⟩ x rA prev
    let half := Fin.snoc (α := fun _ ↦ P.Msg) prev mA
    let mB := P.bobSend ⟨k, hk⟩ y rB half
    Fin.snoc (α := fun _ ↦ P.Msg) half mB

/-- Public transcript `F^{2k+1}` immediately after Alice's message in round `k` (`k < ℓ`). -/
def transcriptHalf {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k < ℓ)
    (x y : Fin n → Bool) (rA : P.RandA) (rB : P.RandB) : Fin (2 * k + 1) → P.Msg :=
  let prev := P.transcriptRound k (Nat.le_of_lt hk) x y rA rB
  Fin.snoc (α := fun _ ↦ P.Msg) prev (P.aliceSend ⟨k, hk⟩ x rA prev)

@[simp] lemma transcriptRound_zero {n ℓ : ℕ} (P : SKProtocol n ℓ)
    (x y : Fin n → Bool) (rA : P.RandA) (rB : P.RandB) :
    P.transcriptRound 0 (Nat.zero_le ℓ) x y rA rB = fun j ↦ Fin.elim0 j := by rfl

lemma transcriptHalf_eq_snoc {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k < ℓ)
    (x y : Fin n → Bool) (rA : P.RandA) (rB : P.RandB) :
    P.transcriptHalf k hk x y rA rB =
      Fin.snoc (α := fun _ ↦ P.Msg) (P.transcriptRound k (Nat.le_of_lt hk) x y rA rB)
        (P.aliceSend ⟨k, hk⟩ x rA (P.transcriptRound k (Nat.le_of_lt hk) x y rA rB)) := by rfl

lemma transcriptRound_succ_eq_snoc {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k + 1 ≤ ℓ)
    (x y : Fin n → Bool) (rA : P.RandA) (rB : P.RandB) :
    P.transcriptRound (k + 1) hk x y rA rB =
      Fin.snoc (α := fun _ ↦ P.Msg) (P.transcriptHalf k hk x y rA rB)
        (P.bobSend ⟨k, hk⟩ y rB (P.transcriptHalf k hk x y rA rB)) := by rfl

/-- Random variable `F^{2k}` on `ProtocolSpace P` after `k` rounds. -/
noncomputable def transcriptRoundRV {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k ≤ ℓ) :
    ProtocolSpace P → Fin (2 * k) → P.Msg :=
  fun ω ↦ P.transcriptRound k hk (sourceXq ω.1) (sourceYq ω.1) ω.2.1 ω.2.2

/-- Random variable `F^{2k+1}` on `ProtocolSpace P` after Alice's `k`-th message. -/
noncomputable def transcriptHalfRV {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k < ℓ) :
    ProtocolSpace P → Fin (2 * k + 1) → P.Msg :=
  fun ω ↦ P.transcriptHalf k hk (sourceXq ω.1) (sourceYq ω.1) ω.2.1 ω.2.2

/-- Full public transcript `F^{2ℓ}` on `ProtocolSpace P`. -/
noncomputable def transcript {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    ProtocolSpace P → Fin (2 * ℓ) → P.Msg :=
  P.transcriptRoundRV ℓ le_rfl

/-- Alice's output secret key `K_A` on `ProtocolSpace P`. -/
noncomputable def outputKeyA {n ℓ : ℕ} (P : SKProtocol n ℓ) : ProtocolSpace P → P.Key :=
  fun ω ↦ P.keyA (sourceXq ω.1) ω.2.1 (P.transcript ω)

/-- Bob's output secret key `K_B` on `ProtocolSpace P`. -/
noncomputable def outputKeyB {n ℓ : ℕ} (P : SKProtocol n ℓ) : ProtocolSpace P → P.Key :=
  fun ω ↦ P.keyB (sourceYq ω.1) ω.2.2 (P.transcript ω)

lemma transcriptRoundRV_apply {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k ≤ ℓ)
    (ω : ProtocolSpace P) :
    P.transcriptRoundRV k hk ω =
      P.transcriptRound k hk (sourceXq ω.1) (sourceYq ω.1) ω.2.1 ω.2.2 := by rfl

lemma transcriptHalfRV_apply {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k < ℓ)
    (ω : ProtocolSpace P) :
    P.transcriptHalfRV k hk ω =
      P.transcriptHalf k hk (sourceXq ω.1) (sourceYq ω.1) ω.2.1 ω.2.2 := by rfl

lemma transcript_eq_transcriptRoundRV {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    P.transcript = P.transcriptRoundRV ℓ le_rfl := by rfl

lemma outputKeyA_apply {n ℓ : ℕ} (P : SKProtocol n ℓ) (ω : ProtocolSpace P) :
    P.outputKeyA ω = P.keyA (sourceXq ω.1) ω.2.1 (P.transcript ω) := by rfl

lemma outputKeyB_apply {n ℓ : ℕ} (P : SKProtocol n ℓ) (ω : ProtocolSpace P) :
    P.outputKeyB ω = P.keyB (sourceYq ω.1) ω.2.2 (P.transcript ω) := by rfl

end SKProtocol

end

end Papers.arxiv_2105_01350
