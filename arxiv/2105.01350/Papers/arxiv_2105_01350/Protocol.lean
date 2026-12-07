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

public import Papers.arxiv_2105_01350.Defs

/-!
# Protocol Measurability, Capacity Definitions, and Data-Processing Reduction

This module establishes measurability of multi-round interactive secret-key (SK) agreement
transcripts and output keys, defines the reliability, uniformity, and strong-secrecy metrics
(Eqs. (1)–(3)), the quantized SK capacities `S^q(w, Q)` and `S^q_W(Q)` (Definition 1, Eq. (4)),
the unquantized-Eve SK capacities (Corollary 1), and the data-processing reduction between them
for Günlü, Maurer, and Ribeiro (`arXiv:2105.01350v3`, Section II), proved under standard Lean
axioms.

## Main declarations

- `SKProtocol.measurable_transcriptRoundRV`, `SKProtocol.measurable_transcriptHalfRV`,
  `SKProtocol.measurable_transcript`, `SKProtocol.measurable_outputKeyA`,
  `SKProtocol.measurable_outputKeyB`: Measurability of transcripts and final keys.
- `SKProtocol.rate`, `SKProtocol.reliabilityError`, `SKProtocol.keyEntropyBits`,
  `SKProtocol.quantizedEveLeakage`, `SKProtocol.unquantizedEveLeakage`: Protocol rate,
  reliability, uniformity, and strong secrecy metrics, plus the data-processing bound
  `SKProtocol.quantizedEveLeakage_le_unquantizedEveLeakage`.
- `IsAchievableQuantizedRate`, `quantizedSKCapacity`, `quantizedSKCapacitySet`: Quantized SK
  capacity (Definition 1, Eq. (4)).
- `IsAchievableUnquantizedEveRate`, `unquantizedEveSKCapacity`, `unquantizedEveSKCapacitySet`:
  Unquantized-Eve SK capacity (Corollary 1), `isAchievableQuantizedRate_of_unquantizedEve`,
  and achievability of rate `0`.
- `SKProtocol.nonempty_key`, `SKProtocol.card_key_pos`, `SKProtocol.rate_nonneg`,
  `condMutualInfoRVReal_source_eq_mul`, `condMutualInfoBits_source_eq_mul`: Key nonemptiness,
  rate nonnegativity, and exact `n`-letter i.i.d. single-letterization
  `I(X_q^n; Y_q^n | Z_q^n) = n · I(X_q; Y_q | Z_q)`.

## Source correspondence

- `arXiv:2105.01350v3`, Section II (Fig. 1 ``, Definition 1
  ``, Eq. (4) ``), Section II.A (Corollary 1
  ``).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_01350

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-! ### 1. Protocol Measurability and Performance Metrics (Section II & Definition 1) -/

namespace SKProtocol

private lemma measurable_of_discrete_args {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    (f : α → β → γ) (hf : ∀ a, Measurable (f a))
    {u : Ω → α} (hu : Measurable u) {v : Ω → β} (hv : Measurable v) :
    Measurable (fun ω ↦ f (u ω) (v ω)) := by
  intro s _
  have hpre : (fun ω ↦ f (u ω) (v ω)) ⁻¹' s =
      ⋃ a : α, (u ⁻¹' {a}) ∩ (v ⁻¹' (f a ⁻¹' s)) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    (hu (measurableSet_singleton a)).inter (hv ((hf a) MeasurableSet.of_discrete))

/-- Measurability of the `k`-round transcript `F^{2k}` on `ProtocolSpace P`. -/
theorem measurable_transcriptRoundRV {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    ∀ (k : ℕ) (hk : k ≤ ℓ), Measurable (P.transcriptRoundRV k hk)
  | 0, _ => Measurable.of_eval fun j ↦ Fin.elim0 j
  | k + 1, hk => by
    have hprev := P.measurable_transcriptRoundRV k (Nat.le_of_succ_le hk)
    have hXq : Measurable (fun ω : ProtocolSpace P ↦ sourceXq ω.1) :=
      measurable_sourceXq.comp measurable_fst
    have hYq : Measurable (fun ω : ProtocolSpace P ↦ sourceYq ω.1) :=
      measurable_sourceYq.comp measurable_fst
    have hrA : Measurable (fun ω : ProtocolSpace P ↦ ω.2.1) :=
      measurable_fst.comp measurable_snd
    have hrB : Measurable (fun ω : ProtocolSpace P ↦ ω.2.2) :=
      measurable_snd.comp measurable_snd
    have hmA : Measurable (fun ω : ProtocolSpace P ↦
        P.aliceSend ⟨k, hk⟩ (sourceXq ω.1) ω.2.1
          (P.transcriptRoundRV k (Nat.le_of_succ_le hk) ω)) :=
      measurable_of_discrete_args
        (fun p : (Fin n → Bool) × (Fin (2 * k) → P.Msg) ↦ fun rA ↦ P.aliceSend ⟨k, hk⟩ p.1 rA p.2)
        (fun p ↦ P.aliceSend_measurable ⟨k, hk⟩ p.1 p.2)
        (hXq.prodMk hprev) hrA
    have hhalf : Measurable (P.transcriptHalfRV k hk) := by
      have hsnoc : Measurable (fun q : (Fin (2 * k) → P.Msg) × P.Msg ↦
          Fin.snoc (α := fun _ ↦ P.Msg) q.1 q.2) := measurable_of_countable _
      have heq : P.transcriptHalfRV k hk =
          (fun q : (Fin (2 * k) → P.Msg) × P.Msg ↦ Fin.snoc (α := fun _ ↦ P.Msg) q.1 q.2) ∘
            (fun ω ↦ (P.transcriptRoundRV k (Nat.le_of_succ_le hk) ω,
              P.aliceSend ⟨k, hk⟩ (sourceXq ω.1) ω.2.1
                (P.transcriptRoundRV k (Nat.le_of_succ_le hk) ω))) := by
        funext ω
        simp only [Function.comp_apply, P.transcriptHalfRV_apply, P.transcriptHalf_eq_snoc,
          P.transcriptRoundRV_apply]
      rw [heq]
      exact hsnoc.comp (hprev.prodMk hmA)
    have hmB : Measurable (fun ω : ProtocolSpace P ↦
        P.bobSend ⟨k, hk⟩ (sourceYq ω.1) ω.2.2 (P.transcriptHalfRV k hk ω)) :=
      measurable_of_discrete_args
        (fun p : (Fin n → Bool) × (Fin (2 * k + 1) → P.Msg) ↦
          fun rB ↦ P.bobSend ⟨k, hk⟩ p.1 rB p.2)
        (fun p ↦ P.bobSend_measurable ⟨k, hk⟩ p.1 p.2)
        (hYq.prodMk hhalf) hrB
    have hsnoc2 : Measurable (fun q : (Fin (2 * k + 1) → P.Msg) × P.Msg ↦
        Fin.snoc (α := fun _ ↦ P.Msg) q.1 q.2) := measurable_of_countable _
    have heq2 : P.transcriptRoundRV (k + 1) hk =
        (fun q : (Fin (2 * k + 1) → P.Msg) × P.Msg ↦ Fin.snoc (α := fun _ ↦ P.Msg) q.1 q.2) ∘
          (fun ω ↦ (P.transcriptHalfRV k hk ω,
            P.bobSend ⟨k, hk⟩ (sourceYq ω.1) ω.2.2 (P.transcriptHalfRV k hk ω))) := by
      funext ω
      simp only [Function.comp_apply, P.transcriptRoundRV_apply, P.transcriptRound_succ_eq_snoc,
        P.transcriptHalfRV_apply]
    rw [heq2]
    exact hsnoc2.comp (hhalf.prodMk hmB)

/-- Measurability of the half-round transcript `F^{2k+1}` on `ProtocolSpace P`. -/
theorem measurable_transcriptHalfRV {n ℓ : ℕ} (P : SKProtocol n ℓ) (k : ℕ) (hk : k < ℓ) :
    Measurable (P.transcriptHalfRV k hk) := by
  have hprev := P.measurable_transcriptRoundRV k (Nat.le_of_lt hk)
  have hXq : Measurable (fun ω : ProtocolSpace P ↦ sourceXq ω.1) :=
    measurable_sourceXq.comp measurable_fst
  have hrA : Measurable (fun ω : ProtocolSpace P ↦ ω.2.1) :=
    measurable_fst.comp measurable_snd
  have hmA : Measurable (fun ω : ProtocolSpace P ↦
      P.aliceSend ⟨k, hk⟩ (sourceXq ω.1) ω.2.1 (P.transcriptRoundRV k (Nat.le_of_lt hk) ω)) :=
    measurable_of_discrete_args
      (fun p : (Fin n → Bool) × (Fin (2 * k) → P.Msg) ↦ fun rA ↦ P.aliceSend ⟨k, hk⟩ p.1 rA p.2)
      (fun p ↦ P.aliceSend_measurable ⟨k, hk⟩ p.1 p.2)
      (hXq.prodMk hprev) hrA
  have hsnoc : Measurable (fun q : (Fin (2 * k) → P.Msg) × P.Msg ↦
      Fin.snoc (α := fun _ ↦ P.Msg) q.1 q.2) := measurable_of_countable _
  have heq : P.transcriptHalfRV k hk =
      (fun q : (Fin (2 * k) → P.Msg) × P.Msg ↦ Fin.snoc (α := fun _ ↦ P.Msg) q.1 q.2) ∘
        (fun ω ↦ (P.transcriptRoundRV k (Nat.le_of_lt hk) ω,
          P.aliceSend ⟨k, hk⟩ (sourceXq ω.1) ω.2.1
            (P.transcriptRoundRV k (Nat.le_of_lt hk) ω))) := by
    funext ω
    simp only [Function.comp_apply, P.transcriptHalfRV_apply, P.transcriptHalf_eq_snoc,
      P.transcriptRoundRV_apply]
  rw [heq]
  exact hsnoc.comp (hprev.prodMk hmA)

/-- Measurability of the full transcript `F^{2ℓ}`. -/
theorem measurable_transcript {n ℓ : ℕ} (P : SKProtocol n ℓ) : Measurable P.transcript := by
  rw [P.transcript_eq_transcriptRoundRV]
  exact P.measurable_transcriptRoundRV ℓ le_rfl

/-- Measurability of Alice's key `K_A`. -/
theorem measurable_outputKeyA {n ℓ : ℕ} (P : SKProtocol n ℓ) : Measurable P.outputKeyA := by
  have heq : P.outputKeyA = fun ω ↦ P.keyA (sourceXq ω.1) ω.2.1 (P.transcript ω) :=
    funext P.outputKeyA_apply
  rw [heq]
  exact measurable_of_discrete_args
    (fun p : (Fin n → Bool) × (Fin (2 * ℓ) → P.Msg) ↦ fun rA ↦ P.keyA p.1 rA p.2)
    (fun p ↦ P.keyA_measurable p.1 p.2)
    ((measurable_sourceXq.comp measurable_fst).prodMk P.measurable_transcript)
    (measurable_fst.comp measurable_snd)

/-- Measurability of Bob's key `K_B`. -/
theorem measurable_outputKeyB {n ℓ : ℕ} (P : SKProtocol n ℓ) : Measurable P.outputKeyB := by
  have heq : P.outputKeyB = fun ω ↦ P.keyB (sourceYq ω.1) ω.2.2 (P.transcript ω) :=
    funext P.outputKeyB_apply
  rw [heq]
  exact measurable_of_discrete_args
    (fun p : (Fin n → Bool) × (Fin (2 * ℓ) → P.Msg) ↦ fun rB ↦ P.keyB p.1 rB p.2)
    (fun p ↦ P.keyB_measurable p.1 p.2)
    ((measurable_sourceYq.comp measurable_fst).prodMk P.measurable_transcript)
    (measurable_snd.comp measurable_snd)

/-- Secret-key rate `log_2(|𝒦_A|) / n` of protocol `P`. -/
noncomputable def rate {n ℓ : ℕ} (P : SKProtocol n ℓ) : ℝ :=
  Real.log (Fintype.card P.Key) / ((n : ℝ) * Real.log 2)

lemma rate_def {n ℓ : ℕ} (P : SKProtocol n ℓ) :
    P.rate = Real.log (Fintype.card P.Key) / ((n : ℝ) * Real.log 2) := by rfl

/-- Reliability error `Pr[K_A ≠ K_B]` of protocol `P` under `(w, Q)`. -/
noncomputable def reliabilityError {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) : ℝ :=
  (protocolMeasure w Q P).real {ω | P.outputKeyA ω ≠ P.outputKeyB ω}

lemma reliabilityError_def {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    P.reliabilityError w Q =
      (protocolMeasure w Q P).real {ω | P.outputKeyA ω ≠ P.outputKeyB ω} := by rfl

/-- Secret-key entropy `H(K_A)` in bits under `(w, Q)`. -/
noncomputable def keyEntropyBits {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) : ℝ :=
  shannonEntropyBits P.outputKeyA (protocolMeasure w Q P)

lemma keyEntropyBits_def {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    P.keyEntropyBits w Q = shannonEntropyBits P.outputKeyA (protocolMeasure w Q P) := by rfl

/-- Strong secrecy leakage `I(K_A; F^{2ℓ}, Z_q^n)` in nats (`ℝ≥0∞`) when Eve applies 1-bit
uniform quantization. -/
noncomputable def quantizedEveLeakage {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) : ℝ≥0∞ :=
  mutualInfoRV P.outputKeyA (fun ω ↦ (P.transcript ω, sourceZq ω.1)) (protocolMeasure w Q P)

lemma quantizedEveLeakage_def {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    P.quantizedEveLeakage w Q =
      mutualInfoRV P.outputKeyA (fun ω ↦ (P.transcript ω, sourceZq ω.1))
        (protocolMeasure w Q P) := by rfl

/-- Strong secrecy leakage `I(K_A; F^{2ℓ}, Z^n)` in nats (`ℝ≥0∞`) when Eve retains her
unquantized Gaussian observations `Z^n`. -/
noncomputable def unquantizedEveLeakage {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) : ℝ≥0∞ :=
  mutualInfoRV P.outputKeyA (fun ω ↦ (P.transcript ω, sourceZ ω.1)) (protocolMeasure w Q P)

lemma unquantizedEveLeakage_def {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    P.unquantizedEveLeakage w Q =
      mutualInfoRV P.outputKeyA (fun ω ↦ (P.transcript ω, sourceZ ω.1))
        (protocolMeasure w Q P) := by rfl

/-- Applying the 1-bit uniform quantizer to Eve's observation `Z^n` cannot increase her mutual
information with `K_A`. -/
theorem quantizedEveLeakage_le_unquantizedEveLeakage {n ℓ : ℕ} (P : SKProtocol n ℓ) (w Q : ℝ) :
    P.quantizedEveLeakage w Q ≤ P.unquantizedEveLeakage w Q := by
  rw [quantizedEveLeakage_def, unquantizedEveLeakage_def]
  have hcomp : (fun ω : ProtocolSpace P ↦ (P.transcript ω, sourceZq ω.1)) =
      (Prod.map id quantizeVec) ∘ (fun ω : ProtocolSpace P ↦ (P.transcript ω, sourceZ ω.1)) := by
    funext ω
    simp [sourceZq_eq_quantizeVec_comp]
  rw [hcomp]
  exact mutualInfoRV_comp_le (f := id) (g := Prod.map id quantizeVec)
    P.measurable_outputKeyA.aemeasurable
    (P.measurable_transcript.prodMk (measurable_sourceZ.comp measurable_fst)).aemeasurable
    measurable_id (measurable_id.prodMap measurable_quantizeVec)

end SKProtocol

/-! ### 2. Achievable Secret-Key Rates and Capacities (Definition 1 & Corollary 1) -/

/-- A rate `R` is achievable at `(w, Q)` in the quantized satellite model if for every `δ > 0`
there exist `n ≥ 1`, `ℓ ≥ 1`, and an `ℓ`-round protocol `P : SKProtocol n ℓ` with rate `R`,
reliability error `≤ δ`, uniformity `H(K_A) ≥ nR - δ` (in bits), and strong secrecy
`I(K_A; F^{2ℓ}, Z_q^n) ≤ δ` (in bits, stated in `ℝ≥0∞` as `≤ ENNReal.ofReal (δ * log 2)`). -/
def IsAchievableQuantizedRate (w Q R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (n ℓ : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ ℓ) (P : SKProtocol n ℓ),
      R = P.rate ∧
      P.reliabilityError w Q ≤ δ ∧
      (n : ℝ) * R - δ ≤ P.keyEntropyBits w Q ∧
      P.quantizedEveLeakage w Q ≤ ENNReal.ofReal (δ * Real.log 2)

@[simp]
lemma isAchievableQuantizedRate_iff (w Q R : ℝ) :
    IsAchievableQuantizedRate w Q R ↔
      ∀ δ : ℝ, 0 < δ →
        ∃ (n ℓ : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ ℓ) (P : SKProtocol n ℓ),
          R = P.rate ∧
          P.reliabilityError w Q ≤ δ ∧
          (n : ℝ) * R - δ ≤ P.keyEntropyBits w Q ∧
          P.quantizedEveLeakage w Q ≤ ENNReal.ofReal (δ * Real.log 2) :=
  Iff.rfl

/-- Quantized SK capacity `S^q(w, Q)` at fixed amplitude `w` and channel quality ratio `Q`. -/
noncomputable def quantizedSKCapacity (w Q : ℝ) : ℝ :=
  sSup {R : ℝ | IsAchievableQuantizedRate w Q R}

lemma quantizedSKCapacity_def (w Q : ℝ) :
    quantizedSKCapacity w Q = sSup {R : ℝ | IsAchievableQuantizedRate w Q R} := by rfl

/-- Quantized SK capacity `S^q_W(Q) = sup_{w ∈ W} S^q(w, Q)` over a set `W ⊆ ℝ⁺` of satellite
amplitudes. -/
noncomputable def quantizedSKCapacitySet (W : Set ℝ) (Q : ℝ) : ℝ :=
  sSup ((fun w ↦ quantizedSKCapacity w Q) '' W)

lemma quantizedSKCapacitySet_def (W : Set ℝ) (Q : ℝ) :
    quantizedSKCapacitySet W Q = sSup ((fun w ↦ quantizedSKCapacity w Q) '' W) := by rfl

/-- Achievable rate at `(w, Q)` when Alice and Bob quantize `X^n, Y^n` while Eve retains her
unquantized observations `Z^n`. -/
def IsAchievableUnquantizedEveRate (w Q R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (n ℓ : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ ℓ) (P : SKProtocol n ℓ),
      R = P.rate ∧
      P.reliabilityError w Q ≤ δ ∧
      (n : ℝ) * R - δ ≤ P.keyEntropyBits w Q ∧
      P.unquantizedEveLeakage w Q ≤ ENNReal.ofReal (δ * Real.log 2)

@[simp]
lemma isAchievableUnquantizedEveRate_iff (w Q R : ℝ) :
    IsAchievableUnquantizedEveRate w Q R ↔
      ∀ δ : ℝ, 0 < δ →
        ∃ (n ℓ : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ ℓ) (P : SKProtocol n ℓ),
          R = P.rate ∧
          P.reliabilityError w Q ≤ δ ∧
          (n : ℝ) * R - δ ≤ P.keyEntropyBits w Q ∧
          P.unquantizedEveLeakage w Q ≤ ENNReal.ofReal (δ * Real.log 2) :=
  Iff.rfl

/-- Unquantized-Eve SK capacity at fixed amplitude `w` and channel quality ratio `Q`. -/
noncomputable def unquantizedEveSKCapacity (w Q : ℝ) : ℝ :=
  sSup {R : ℝ | IsAchievableUnquantizedEveRate w Q R}

lemma unquantizedEveSKCapacity_def (w Q : ℝ) :
    unquantizedEveSKCapacity w Q = sSup {R : ℝ | IsAchievableUnquantizedEveRate w Q R} := by rfl

/-- Unquantized-Eve SK capacity over a set `W ⊆ ℝ⁺` of satellite amplitudes. -/
noncomputable def unquantizedEveSKCapacitySet (W : Set ℝ) (Q : ℝ) : ℝ :=
  sSup ((fun w ↦ unquantizedEveSKCapacity w Q) '' W)

lemma unquantizedEveSKCapacitySet_def (W : Set ℝ) (Q : ℝ) :
    unquantizedEveSKCapacitySet W Q =
      sSup ((fun w ↦ unquantizedEveSKCapacity w Q) '' W) := by rfl

/-- Every rate achievable against an unquantized Eve is also achievable against a quantized Eve. -/
theorem isAchievableQuantizedRate_of_unquantizedEve {w Q R : ℝ}
    (h : IsAchievableUnquantizedEveRate w Q R) : IsAchievableQuantizedRate w Q R := by
  intro δ hδ
  obtain ⟨n, ℓ, hn, hℓ, P, hrate, hrel, hunif, hsec⟩ := h δ hδ
  exact ⟨n, ℓ, hn, hℓ, P, hrate, hrel, hunif,
    (P.quantizedEveLeakage_le_unquantizedEveLeakage w Q).trans hsec⟩

/-- Trivial constant protocol with `Key = Unit`, `Msg = Unit`, achieving rate `0`. -/
noncomputable def trivialSKProtocol (n ℓ : ℕ) : SKProtocol n ℓ where
  RandA := Unit
  μA := Measure.dirac ()
  RandB := Unit
  μB := Measure.dirac ()
  Msg := Unit
  Key := Unit
  aliceSend _ _ _ _ := ()
  aliceSend_measurable _ _ _ := measurable_const
  bobSend _ _ _ _ := ()
  bobSend_measurable _ _ _ := measurable_const
  keyA _ _ _ := ()
  keyA_measurable _ _ := measurable_const
  keyB _ _ _ := ()
  keyB_measurable _ _ := measurable_const

/-- Rate `0` is always achievable in the unquantized-Eve model
(witnessed by `trivialSKProtocol`). -/
theorem zero_isAchievableUnquantizedEveRate (w Q : ℝ) :
    IsAchievableUnquantizedEveRate w Q 0 := by
  intro δ hδ
  let P : SKProtocol 1 1 := trivialSKProtocol 1 1
  refine ⟨1, 1, le_rfl, le_rfl, P, ?_, ?_, ?_, ?_⟩
  · have hcard : Fintype.card P.Key = 1 := by
      change Fintype.card Unit = 1; exact Fintype.card_unit
    rw [SKProtocol.rate_def, hcard]
    simp
  · rw [SKProtocol.reliabilityError_def]
    have hempty : {ω : ProtocolSpace P | P.outputKeyA ω ≠ P.outputKeyB ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rfl
    rw [hempty, measureReal_empty]
    exact le_of_lt hδ
  · rw [SKProtocol.keyEntropyBits_def, shannonEntropyBits_def]
    have hconst : P.outputKeyA = fun _ ↦ (P.keyA (fun _ ↦ false) () (fun _ ↦ ())) := rfl
    have h0 : shannonEntropyRVReal P.outputKeyA (protocolMeasure w Q P) = 0 := by
      rw [hconst]
      exact shannonEntropyRVReal_const _ _
    rw [h0, zero_div]
    linarith
  · rw [SKProtocol.unquantizedEveLeakage_def]
    have hconst : P.outputKeyA = fun _ ↦ (P.keyA (fun _ ↦ false) () (fun _ ↦ ())) := rfl
    rw [hconst]
    have hind : (fun _ : ProtocolSpace P ↦ P.keyA (fun _ ↦ false) () (fun _ ↦ ())) ⟂ᵢ[
        protocolMeasure w Q P]
        (fun ω ↦ (P.transcript ω, sourceZ ω.1)) :=
      indepFun_const_left _ _
    have hzero : mutualInfoRV
        (fun _ : ProtocolSpace P ↦ P.keyA (fun _ ↦ false) () (fun _ ↦ ()))
        (fun ω ↦ (P.transcript ω, sourceZ ω.1))
        (protocolMeasure w Q P) = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable
        (P.measurable_transcript.prodMk
          (measurable_sourceZ.comp measurable_fst)).aemeasurable).mpr hind
    rw [hzero]
    exact bot_le

/-- Rate `0` is always achievable in the quantized satellite model. -/
theorem zero_isAchievableQuantizedRate (w Q : ℝ) : IsAchievableQuantizedRate w Q 0 :=
  isAchievableQuantizedRate_of_unquantizedEve (zero_isAchievableUnquantizedEveRate w Q)

/-! ### 3. Basic Protocol Key Properties and i.i.d. Single-Letterization -/

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  rw [← not_isEmpty_iff]
  intro h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

namespace SKProtocol

/-- Every interactive SK agreement protocol has a nonempty secret-key alphabet. -/
theorem nonempty_key {n ℓ : ℕ} (P : SKProtocol n ℓ) : Nonempty P.Key := by
  obtain ⟨rA⟩ := nonempty_of_isProbabilityMeasure P.μA
  obtain ⟨rB⟩ := nonempty_of_isProbabilityMeasure P.μB
  exact ⟨P.outputKeyA (fun _ ↦ (false, 0, 0, 0), rA, rB)⟩

/-- The cardinality of the secret-key alphabet of any `SKProtocol` is at least `1`. -/
theorem card_key_pos {n ℓ : ℕ} (P : SKProtocol n ℓ) : 1 ≤ Fintype.card P.Key := by
  have := P.nonempty_key
  exact Fintype.card_pos

/-- The secret-key rate `log_2(|Key|) / n` of any `SKProtocol` is nonnegative. -/
theorem rate_nonneg {n ℓ : ℕ} (P : SKProtocol n ℓ) : 0 ≤ P.rate := by
  rw [P.rate_def]
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr P.card_key_pos))
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num)))

end SKProtocol

private lemma shannonEntropyRVReal_equiv_discrete {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (e : α ≃ β) {U : Ω → α} {μ : Measure Ω} (hU : AEMeasurable U μ) :
    shannonEntropyRVReal (fun ω ↦ e (U ω)) μ = shannonEntropyRVReal U μ :=
  shannonEntropyRVReal_comp_equiv ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩ hU

private lemma shannonEntropyRVReal_pi_map {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) {f : Bool × ℝ × ℝ × ℝ → α} (hf : Measurable f)
    (μ : Measure (Bool × ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ] :
    shannonEntropyRVReal (fun (ω : Fin n → Bool × ℝ × ℝ × ℝ) (i : Fin n) ↦ f (ω i))
        (Measure.pi fun _ : Fin n ↦ μ) =
      (n : ℝ) * shannonEntropyRVReal f μ := by
  induction n with
  | zero =>
    have hconst : (fun (ω : Fin 0 → Bool × ℝ × ℝ × ℝ) (i : Fin 0) ↦ f (ω i)) =
        fun _ i ↦ i.elim0 := by funext _ i; exact i.elim0
    rw [hconst, shannonEntropyRVReal_const, Nat.cast_zero, zero_mul]
  | succ m ih =>
    set πm := Measure.pi fun _ : Fin m ↦ μ
    set πs := Measure.pi fun _ : Fin (m + 1) ↦ μ
    let eΩ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Bool × ℝ × ℝ × ℝ) 0
    let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    let Fm : (Fin m → Bool × ℝ × ℝ × ℝ) → (Fin m → α) := fun ω i ↦ f (ω i)
    let Fs : (Fin (m + 1) → Bool × ℝ × ℝ × ℝ) → (Fin (m + 1) → α) := fun ω i ↦ f (ω i)
    have hFm : Measurable Fm := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
    have hFs : Measurable Fs := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
    have hstep1 : shannonEntropyRVReal Fs πs = shannonEntropyRVReal (eα ∘ Fs) πs :=
      (shannonEntropyRVReal_comp_equiv eα hFs.aemeasurable).symm
    have hstep2 : shannonEntropyRVReal (eα ∘ Fs) πs =
        shannonEntropyRVReal (Prod.map f Fm) (μ.prod πm) := by
      have hcomm : eα ∘ Fs = (Prod.map f Fm) ∘ eΩ := rfl
      rw [hcomm, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        ← Measure.map_map (hf.prodMap hFm) eΩ.measurable,
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).map_eq]
    have hstep3 : shannonEntropyRVReal (Prod.map f Fm) (μ.prod πm) =
        shannonEntropyRVReal (fun p ↦ f p.1) (μ.prod πm) +
          shannonEntropyRVReal (fun p ↦ Fm p.2) (μ.prod πm) :=
      (shannonEntropyRVReal_prod_eq_add_iff (hf.comp measurable_fst).aemeasurable
        (hFm.comp measurable_snd).aemeasurable).mpr (indepFun_prod hf hFm)
    have hfst : shannonEntropyRVReal
        (fun p : (Bool × ℝ × ℝ × ℝ) × (Fin m → Bool × ℝ × ℝ × ℝ) ↦ f p.1) (μ.prod πm) =
          shannonEntropyRVReal f μ := by
      rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        show (fun p : (Bool × ℝ × ℝ × ℝ) × (Fin m → Bool × ℝ × ℝ × ℝ) ↦ f p.1) = f ∘ Prod.fst
          from rfl, ← Measure.map_map hf measurable_fst, show (μ.prod πm).map Prod.fst = μ from
          Measure.fst_prod]
    have hsnd : shannonEntropyRVReal
        (fun p : (Bool × ℝ × ℝ × ℝ) × (Fin m → Bool × ℝ × ℝ × ℝ) ↦ Fm p.2) (μ.prod πm) =
          shannonEntropyRVReal Fm πm := by
      rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        show (fun p : (Bool × ℝ × ℝ × ℝ) × (Fin m → Bool × ℝ × ℝ × ℝ) ↦ Fm p.2) = Fm ∘ Prod.snd
          from rfl, ← Measure.map_map hFm measurable_snd, show (μ.prod πm).map Prod.snd = πm from
          Measure.snd_prod]
    change shannonEntropyRVReal Fs πs = ((m + 1 : ℕ) : ℝ) * shannonEntropyRVReal f μ
    rw [hstep1, hstep2, hstep3, hfst, hsnd, ih]
    push_cast; ring

/-- The `n`-letter conditional mutual information `I(X_q^n; Y_q^n | Z_q^n)` in nats under the
i.i.d. satellite block measure equals `n` times the single-letter `I(X_q; Y_q | Z_q)`. -/
theorem condMutualInfoRVReal_source_eq_mul (n : ℕ) (w Q : ℝ) :
    condMutualInfoRVReal (sourceXq (n := n)) (sourceYq (n := n)) (sourceZq (n := n))
        (satelliteBlockMeasure n w Q) =
      (n : ℝ) * condMutualInfoRVReal singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  set μ := satelliteSingleMeasure w Q
  rw [satelliteBlockMeasure_def]
  set μn := Measure.pi fun _ : Fin n ↦ μ
  rw [condMutualInfoRVReal_eq_joint measurable_sourceXq.aemeasurable
      measurable_sourceYq.aemeasurable measurable_sourceZq.aemeasurable,
    condMutualInfoRVReal_eq_joint measurable_singleXq.aemeasurable
      measurable_singleYq.aemeasurable measurable_singleZq.aemeasurable]
  let e2 : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool × Bool) :=
    ⟨fun p i ↦ (p.1 i, p.2 i), fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e3 : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) ≃ (Fin n → (Bool × Bool) × Bool) :=
    ⟨fun p i ↦ ((p.1.1 i, p.1.2 i), p.2 i),
      fun g ↦ ((fun i ↦ (g i).1.1, fun i ↦ (g i).1.2), fun i ↦ (g i).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hXZ : shannonEntropyRVReal (fun ω ↦ (sourceXq ω, sourceZq ω)) μn =
      (n : ℝ) * shannonEntropyRVReal (fun ω ↦ (singleXq ω, singleZq ω)) μ := by
    rw [← shannonEntropyRVReal_equiv_discrete e2
      (measurable_sourceXq.prodMk measurable_sourceZq).aemeasurable,
      show (fun ω ↦ e2 (sourceXq ω, sourceZq ω)) = fun ω i ↦ (singleXq (ω i), singleZq (ω i))
        by funext ω i; simp [e2]]
    exact shannonEntropyRVReal_pi_map n (measurable_singleXq.prodMk measurable_singleZq) μ
  have hYZ : shannonEntropyRVReal (fun ω ↦ (sourceYq ω, sourceZq ω)) μn =
      (n : ℝ) * shannonEntropyRVReal (fun ω ↦ (singleYq ω, singleZq ω)) μ := by
    rw [← shannonEntropyRVReal_equiv_discrete e2
      (measurable_sourceYq.prodMk measurable_sourceZq).aemeasurable,
      show (fun ω ↦ e2 (sourceYq ω, sourceZq ω)) = fun ω i ↦ (singleYq (ω i), singleZq (ω i))
        by funext ω i; simp [e2]]
    exact shannonEntropyRVReal_pi_map n (measurable_singleYq.prodMk measurable_singleZq) μ
  have hXYZ : shannonEntropyRVReal (fun ω ↦ ((sourceXq ω, sourceYq ω), sourceZq ω)) μn =
      (n : ℝ) * shannonEntropyRVReal (fun ω ↦ ((singleXq ω, singleYq ω), singleZq ω)) μ := by
    rw [← shannonEntropyRVReal_equiv_discrete e3
      ((measurable_sourceXq.prodMk measurable_sourceYq).prodMk measurable_sourceZq).aemeasurable,
      show (fun ω ↦ e3 ((sourceXq ω, sourceYq ω), sourceZq ω)) =
        fun ω i ↦ ((singleXq (ω i), singleYq (ω i)), singleZq (ω i)) by funext ω i; simp [e3]]
    exact shannonEntropyRVReal_pi_map n
      ((measurable_singleXq.prodMk measurable_singleYq).prodMk measurable_singleZq) μ
  have hZ : shannonEntropyRVReal (sourceZq (n := n)) μn =
      (n : ℝ) * shannonEntropyRVReal singleZq μ := by
    have heq : (sourceZq (n := n)) = fun ω i ↦ singleZq (ω i) := by funext ω i; simp
    rw [heq]; exact shannonEntropyRVReal_pi_map n measurable_singleZq μ
  rw [hXZ, hYZ, hXYZ, hZ]; ring

/-- The `n`-letter conditional mutual information `I(X_q^n; Y_q^n | Z_q^n)` in bits under the
i.i.d. satellite block measure equals `n` times the single-letter `I(X_q; Y_q | Z_q)` in bits. -/
theorem condMutualInfoBits_source_eq_mul (n : ℕ) (w Q : ℝ) :
    condMutualInfoBits (sourceXq (n := n)) (sourceYq (n := n)) (sourceZq (n := n))
        (satelliteBlockMeasure n w Q) =
      (n : ℝ) * condMutualInfoBits singleXq singleYq singleZq (satelliteSingleMeasure w Q) := by
  rw [condMutualInfoBits_def, condMutualInfoBits_def, condMutualInfoRVReal_source_eq_mul,
    mul_div_assoc]

end

end Papers.arxiv_2105_01350
