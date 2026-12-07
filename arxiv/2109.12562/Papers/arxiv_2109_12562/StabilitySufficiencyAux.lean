module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.StabilityDefs
public import Papers.arxiv_2109_12562.StabilitySufficiency

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration

/-!
# Stabilizability Sufficiency Auxiliary Bounds (Theorem 1(a))

Channel-only factorization, cyclic Lyapunov tail bound (`cyc_lyap_bound`), persistent scheduler
invariants, data-shock prefix factorization, and wait-phase second-moment combination bounds used
by `StabilitySufficiencyMain.lean` to prove Theorem 1(a) of `arXiv:2109.12562v5` under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.12562».cyc_lyap_bound`
- `Papers.«arxiv-2109.12562».persBeta`, `Papers.«arxiv-2109.12562».persGamma`
- `Papers.«arxiv-2109.12562».lastTrueOpt`
- `Papers.«arxiv-2109.12562».waitComb_bound`

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`, Section III, Theorem 1(a);
  detailed proof deferred to [28] in `Manuscript.tex:414`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Section 4: Channel-only factorization, Lyapunov supermartingale, and tail bounds -/

private lemma chanTimeRangeIndices_mono {net : WncsNetwork} {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    chanTimeRangeIndices net a₁ b₁ ⊆ chanTimeRangeIndices net a₂ b₂ := by
  intro x hx; rw [mem_chanTimeRangeIndices_iff] at hx ⊢
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩ <;> try exact hx
  · exact ⟨ha.trans hx.1, hx.2.trans_le hb⟩
  · exact ⟨ha.trans hx.1, hx.2.trans_le hb⟩

lemma factors_chan_mono {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) {α : Type*} [MeasurableSpace α] {f : Ω → α}
    (hf : ∃ g : ((idx : chanTimeRangeIndices net a₁ b₁) → WncsShockType net idx.1) → α,
      Measurable g ∧ ∀ ω, f ω = g (fun idx ↦ localShockFun R idx.1 ω)) :
    ∃ g' : ((idx : chanTimeRangeIndices net a₂ b₂) → WncsShockType net idx.1) → α,
      Measurable g' ∧ ∀ ω, f ω = g' (fun idx ↦ localShockFun R idx.1 ω) := by
  obtain ⟨g, hg, hEq⟩ := hf
  let proj : ((idx : chanTimeRangeIndices net a₂ b₂) → WncsShockType net idx.1) →
      ((idx : chanTimeRangeIndices net a₁ b₁) → WncsShockType net idx.1) :=
    fun p idx ↦ p ⟨idx.1, chanTimeRangeIndices_mono ha hb idx.2⟩
  exact ⟨g ∘ proj, hg.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _), hEq⟩

lemma set_factors_chan_mono {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) {a₁ b₁ a₂ b₂ : ℕ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) {E : Set Ω}
    (hE : ∃ A : Set ((idx : chanTimeRangeIndices net a₁ b₁) → WncsShockType net idx.1),
      MeasurableSet A ∧
      E = (fun ω (idx : chanTimeRangeIndices net a₁ b₁) ↦ localShockFun R idx.1 ω) ⁻¹' A) :
    ∃ A' : Set ((idx : chanTimeRangeIndices net a₂ b₂) → WncsShockType net idx.1),
      MeasurableSet A' ∧
      E = (fun ω (idx : chanTimeRangeIndices net a₂ b₂) ↦ localShockFun R idx.1 ω) ⁻¹' A' := by
  obtain ⟨A, hA, rfl⟩ := hE
  let proj : ((idx : chanTimeRangeIndices net a₂ b₂) → WncsShockType net idx.1) →
      ((idx : chanTimeRangeIndices net a₁ b₁) → WncsShockType net idx.1) :=
    fun p idx ↦ p ⟨idx.1, chanTimeRangeIndices_mono ha hb idx.2⟩
  exact ⟨proj ⁻¹' A, (Measurable.of_eval fun _ ↦ measurable_pi_apply _) hA, rfl⟩

lemma nullMeasurableSet_chan {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : WncsRealization net Ω P} {a b : ℕ} {E : Set Ω}
    (hE : ∃ A : Set ((idx : chanTimeRangeIndices net a b) → WncsShockType net idx.1),
      MeasurableSet A ∧
      E = (fun ω (idx : chanTimeRangeIndices net a b) ↦ localShockFun R idx.1 ω) ⁻¹' A) :
    NullMeasurableSet E P := by
  obtain ⟨A, hA, rfl⟩ := hE
  exact (AEMeasurable.of_eval fun idx ↦
    aemeasurable_localShockFun R idx.1).nullMeasurableSet_preimage hA

lemma measureReal_inter_chan {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) {a₁ b₁ a₂ b₂ : ℕ} (h : b₁ ≤ a₂)
    {E₁ E₂ : Set Ω}
    (hE₁ : ∃ A₁ : Set ((idx : chanTimeRangeIndices net a₁ b₁) → WncsShockType net idx.1),
      MeasurableSet A₁ ∧
      E₁ = (fun ω (idx : chanTimeRangeIndices net a₁ b₁) ↦ localShockFun R idx.1 ω) ⁻¹' A₁)
    (hE₂ : ∃ A₂ : Set ((idx : chanTimeRangeIndices net a₂ b₂) → WncsShockType net idx.1),
      MeasurableSet A₂ ∧
      E₂ = (fun ω (idx : chanTimeRangeIndices net a₂ b₂) ↦ localShockFun R idx.1 ω) ⁻¹' A₂) :
    P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ := by
  have := R.hProb
  obtain ⟨A₁, hA₁, rfl⟩ := hE₁; obtain ⟨A₂, hA₂, rfl⟩ := hE₂
  let f₁ := fun ω (idx : chanTimeRangeIndices net a₁ b₁) ↦ localShockFun R idx.1 ω
  let f₂ := fun ω (idx : chanTimeRangeIndices net a₂ b₂) ↦ localShockFun R idx.1 ω
  have hf₁ : AEMeasurable f₁ P := AEMeasurable.of_eval fun idx ↦ aemeasurable_localShockFun R idx.1
  have hf₂ : AEMeasurable f₂ P := AEMeasurable.of_eval fun idx ↦ aemeasurable_localShockFun R idx.1
  have hind := (indepFun_chanTimeRange R h).comp₀ hf₁ hf₂
    (Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const hA₁).aemeasurable
    (Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const hA₂).aemeasurable
  have heq : ∫ ω, (f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω, (A₁.indicator (fun _ ↦ (1 : ℝ)) ∘ f₁) ω *
        (A₂.indicator (fun _ ↦ (1 : ℝ)) ∘ f₂) ω ∂P := by
    congr 1; ext ω; by_cases h1 : f₁ ω ∈ A₁ <;> by_cases h2 : f₂ ω ∈ A₂ <;> simp [h1, h2]
  rw [show P.real (f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂) =
        ∫ ω, (f₁ ⁻¹' A₁ ∩ f₂ ⁻¹' A₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
      rw [integral_indicator₀ ((hf₁.nullMeasurableSet_preimage hA₁).inter
        (hf₂.nullMeasurableSet_preimage hA₂)), setIntegral_const, smul_eq_mul, mul_one],
    heq, hind.integral_fun_mul_eq_mul_integral
      ((Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const
        hA₁).aestronglyMeasurable.comp_aemeasurable hf₁)
      ((Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const
        hA₂).aestronglyMeasurable.comp_aemeasurable hf₂)]
  have hi1 : ∫ ω, (A₁.indicator (fun _ ↦ (1 : ℝ)) ∘ f₁) ω ∂P = P.real (f₁ ⁻¹' A₁) := by
    change ∫ ω, (f₁ ⁻¹' A₁).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
    rw [integral_indicator₀ (hf₁.nullMeasurableSet_preimage hA₁), setIntegral_const, smul_eq_mul,
      mul_one]
  have hi2 : ∫ ω, (A₂.indicator (fun _ ↦ (1 : ℝ)) ∘ f₂) ω ∂P = P.real (f₂ ⁻¹' A₂) := by
    change ∫ ω, (f₂ ⁻¹' A₂).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
    rw [integral_indicator₀ (hf₂.nullMeasurableSet_preimage hA₂), setIntegral_const, smul_eq_mul,
      mul_one]
  rw [hi1, hi2]

private lemma chan_pair_factors {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (m : Fin net.M) (t : ℕ) :
    ∃ h : ((idx : chanTimeRangeIndices net t (t + 1)) → WncsShockType net idx.1) →
        (Fin net.N → Bool) × (Fin net.N → Bool),
      Measurable h ∧
      ∀ ω, (fun j ↦ R.chS m j t ω, fun j ↦ R.chC m j t ω) =
        h (fun idx ↦ localShockFun R idx.1 ω) := by
  have hS : ∀ j, (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j, t)))) :
      WncsShockIdx net.N net.M) ∈ chanTimeRangeIndices net t (t + 1) := fun j ↦
    (mem_chanTimeRangeIndices_iff net t (t + 1) _).mpr ⟨le_rfl, Nat.lt_succ_self t⟩
  have hC : ∀ j, (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, j, t)))) :
      WncsShockIdx net.N net.M) ∈ chanTimeRangeIndices net t (t + 1) := fun j ↦
    (mem_chanTimeRangeIndices_iff net t (t + 1) _).mpr ⟨le_rfl, Nat.lt_succ_self t⟩
  refine ⟨fun p ↦ (fun j ↦ p ⟨_, hS j⟩, fun j ↦ p ⟨_, hC j⟩),
    Measurable.prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply _)
      (Measurable.of_eval fun j ↦ measurable_pi_apply _), fun ω ↦
    Prod.ext (funext fun j ↦ by simp) (funext fun j ↦ by simp)⟩

private lemma chan_eval_step_measurable {S α β γ : Type*} [Countable α] [Finite β]
    [Countable γ] {g₁ : S → α} {g₂ : S → β} (F : α → β → γ)
    [MeasurableSpace S] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hg₁ : let _ : MeasurableSpace α := ⊤; Measurable g₁) (hg₂ : Measurable g₂) :
    let _ : MeasurableSpace γ := ⊤
    Measurable (fun s ↦ F (g₁ s) (g₂ s)) := by
  classical
  have := Fintype.ofFinite β
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤
  refine measurable_to_countable fun s₀ ↦ ?_
  let y := F (g₁ s₀) (g₂ s₀)
  have hset : (fun s ↦ F (g₁ s) (g₂ s)) ⁻¹' {y} =
      ⋃ a : α, (g₁ ⁻¹' {a}) ∩
        ⋃ b ∈ Finset.univ.filter (fun b : β ↦ F a b = y), g₂ ⁻¹' {b} := by
    ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hs; exact ⟨g₁ s, rfl, g₂ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
    · rintro ⟨a, ha, b, hab, hb⟩
      rw [Finset.mem_filter] at hab; simp only [ha, hb] at hab ⊢; exact hab.2
  rw [hset]
  refine MeasurableSet.iUnion fun a ↦ (hg₁ (measurableSet_singleton a)).inter ?_
  refine MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦
    hg₂ (measurableSet_singleton b)

lemma freqRunFrom_add (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) (a d : ℕ) :
    freqRunFrom net F m st₀ b c (a + d) =
      freqRunFrom net F m (freqRunFrom net F m st₀ b c a)
        (fun t ↦ b (a + t)) (fun t ↦ c (a + t)) d := by
  induction d with
  | zero => simp [freqRunFrom_zero net]
  | succ d ih => rw [← add_assoc, freqRunFrom_succ net, freqRunFrom_succ net, ih]

/-- Boolean indicator that plant `i` receives no downlink packet on frequency `m` over `[a, a+d)`.
-/
def noHitFrom (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (a d : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) : Bool :=
  decide (∀ t < d,
    let st := freqRunFrom net F m st₀ (fun r ↦ b (a + r)) (fun r ↦ c (a + r)) t
    ¬ ((plantList net F m)[st.idx] = i ∧ st.stage = .downlink ∧ c (a + t) i = true))

lemma noHitFrom_zero (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (a : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) : noHitFrom net F m i a 0 st₀ b c = true := by
  rw [show noHitFrom net F m i a 0 st₀ b c = decide (∀ t < 0, _) from rfl]; simp

lemma noHitFrom_succ (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (a d : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) :
    noHitFrom net F m i a (d + 1) st₀ b c =
      (noHitFrom net F m i a d st₀ b c &&
        let st := freqRunFrom net F m st₀ (fun r ↦ b (a + r)) (fun r ↦ c (a + r)) d
        !(decide ((plantList net F m)[st.idx] = i ∧ st.stage = .downlink ∧
          c (a + d) i = true))) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true']
  simp only [noHitFrom, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro hall
    exact ⟨fun t ht ↦ hall t (Nat.lt_succ_of_lt ht), hall d (Nat.lt_succ_self d)⟩
  · rintro ⟨h1, h2⟩ t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact h1 t hlt
    · exact h2

lemma noHitFrom_iff (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (a d : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) :
    noHitFrom net F m i a d st₀ b c = true ↔
      ∀ t < d,
        let st := freqRunFrom net F m st₀ (fun r ↦ b (a + r)) (fun r ↦ c (a + r)) t
        ¬ ((plantList net F m)[st.idx] = i ∧ st.stage = .downlink ∧ c (a + t) i = true) := by
  simp [noHitFrom]

private lemma freqPair_factors {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a d : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)) :
    let _ : MeasurableSpace
      (PersistentFreqState (plantList net F m).length (maxWait net) × Bool) := ⊤
    ∃ g : ((idx : chanTimeRangeIndices net a (a + d)) → WncsShockType net idx.1) →
        PersistentFreqState (plantList net F m).length (maxWait net) × Bool,
      Measurable g ∧
      ∀ ω, (freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
          (fun r j ↦ R.chC m j (a + r) ω) d,
          noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
            (fun r j ↦ R.chC m j r ω)) =
        g (fun idx ↦ localShockFun R idx.1 ω) := by
  let T := PersistentFreqState (plantList net F m).length (maxWait net) × Bool
  let _ : MeasurableSpace T := ⊤
  induction d with
  | zero =>
    refine ⟨fun _ ↦ (st₀, true), measurable_const, fun ω ↦ ?_⟩
    simp [noHitFrom_zero]
  | succ d ih =>
    obtain ⟨g₀, hg₀, hEq₀⟩ := ih
    obtain ⟨g₁, hg₁, hEq₁⟩ := factors_chan_mono R (a₁ := a) (b₁ := a + d) (a₂ := a)
      (b₂ := a + (d + 1)) (le_refl a) (by omega) ⟨g₀, hg₀, hEq₀⟩
    obtain ⟨g₂, hg₂, hEq₂⟩ := factors_chan_mono R (a₁ := a + d) (b₁ := a + d + 1) (a₂ := a)
      (b₂ := a + (d + 1)) (Nat.le_add_right a d) (by omega) (chan_pair_factors R m (a + d))
    let Fstep : T → (Fin net.N → Bool) × (Fin net.N → Bool) → T := fun p ch ↦
      (freqStep net F m p.1 ch.1 ch.2,
        p.2 && !(decide ((plantList net F m)[p.1.idx] = i ∧
          p.1.stage = .downlink ∧ ch.2 i = true)))
    refine ⟨fun s ↦ Fstep (g₁ s) (g₂ s), chan_eval_step_measurable Fstep hg₁ hg₂, fun ω ↦ ?_⟩
    have h1 : (g₁ fun idx ↦ localShockFun R idx.1 ω) = _ := (hEq₁ ω).symm
    have h2 : (g₂ fun idx ↦ localShockFun R idx.1 ω) = _ := (hEq₂ ω).symm
    dsimp only; rw [h1, h2]
    dsimp only [Fstep]; rw [freqRunFrom_succ, noHitFrom_succ]

private lemma freqPair_preimage_factors {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a d : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (S : Set (PersistentFreqState (plantList net F m).length (maxWait net) × Bool)) :
    ∃ A : Set ((idx : chanTimeRangeIndices net a (a + d)) → WncsShockType net idx.1),
      MeasurableSet A ∧
      {ω | (freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
          (fun r j ↦ R.chC m j (a + r) ω) d,
          noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
            (fun r j ↦ R.chC m j r ω)) ∈ S} =
        (fun ω (idx : chanTimeRangeIndices net a (a + d)) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
  let _ : MeasurableSpace
    (PersistentFreqState (plantList net F m).length (maxWait net) × Bool) := ⊤
  obtain ⟨g, hg, hEq⟩ := freqPair_factors F m i R a d st₀
  refine ⟨g ⁻¹' S, hg trivial, ?_⟩
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← hEq ω]

private lemma freqRunFrom_factors_at {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a d : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (st : PersistentFreqState (plantList net F m).length (maxWait net)) (flag : Bool) :
    ∃ A : Set ((idx : chanTimeRangeIndices net a (a + d)) → WncsShockType net idx.1),
      MeasurableSet A ∧
      {ω | freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
          (fun r j ↦ R.chC m j (a + r) ω) d = st ∧
          noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
            (fun r j ↦ R.chC m j r ω) = flag} =
        (fun ω (idx : chanTimeRangeIndices net a (a + d)) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
  obtain ⟨A, hA, hEq⟩ := freqPair_preimage_factors F m i R a d st₀ {(st, flag)}
  refine ⟨A, hA, ?_⟩
  ext ω; rw [← hEq]; simp [Prod.ext_iff]

lemma noHitFrom_factors_set {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a d : ℕ)
    (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)) :
    ∃ A : Set ((idx : chanTimeRangeIndices net a (a + d)) → WncsShockType net idx.1),
      MeasurableSet A ∧
      {ω | noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
          (fun r j ↦ R.chC m j r ω) = true} =
        (fun ω (idx : chanTimeRangeIndices net a (a + d)) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
  obtain ⟨A, hA, hEq⟩ := freqPair_preimage_factors F m i R a d st₀ (Set.univ ×ˢ {true})
  refine ⟨A, hA, ?_⟩
  ext ω; rw [← hEq]; simp

lemma freqRunFrom_factors_set {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (a d : ℕ)
    (st₀ st : PersistentFreqState (plantList net F m).length (maxWait net)) :
    ∃ A : Set ((idx : chanTimeRangeIndices net a (a + d)) → WncsShockType net idx.1),
      MeasurableSet A ∧
      {ω | freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
          (fun r j ↦ R.chC m j (a + r) ω) d = st} =
        (fun ω (idx : chanTimeRangeIndices net a (a + d)) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
  obtain ⟨A, hA, hEq⟩ := freqPair_preimage_factors F m i R a d st₀ ({st} ×ˢ Set.univ)
  refine ⟨A, hA, ?_⟩
  ext ω; rw [← hEq]; simp

private lemma cycRem_next {len : ℕ} (idx_i idx : Fin len) (hne : idx ≠ idx_i) :
    (idx_i.1 + len - (nextPlantIdx idx).1) % len + 1 = (idx_i.1 + len - idx.1) % len := by
  have h1 := idx.isLt; have h2 := idx_i.isLt
  have hne_val : idx.1 ≠ idx_i.1 := fun h ↦ hne (Fin.ext h)
  rw [nextPlantIdx_val]
  by_cases hlt : idx.1 + 1 < len
  · rw [Nat.mod_eq_of_lt hlt]
    by_cases hcmp : idx.1 < idx_i.1
    · have hA : (idx_i.1 + len - (idx.1 + 1)) % len = idx_i.1 - (idx.1 + 1) := by
        rw [show idx_i.1 + len - (idx.1 + 1) = (idx_i.1 - (idx.1 + 1)) + len by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hB : (idx_i.1 + len - idx.1) % len = idx_i.1 - idx.1 := by
        rw [show idx_i.1 + len - idx.1 = (idx_i.1 - idx.1) + len by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgt : idx_i.1 < idx.1 := by omega
      have hA : (idx_i.1 + len - (idx.1 + 1)) % len = idx_i.1 + len - (idx.1 + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hB : (idx_i.1 + len - idx.1) % len = idx_i.1 + len - idx.1 :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · have hlast : idx.1 + 1 = len := by omega
    rw [hlast, Nat.mod_self, Nat.sub_zero]
    have hA : (idx_i.1 + len) % len = idx_i.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hB : (idx_i.1 + len - idx.1) % len = idx_i.1 + 1 := by
      rw [show idx_i.1 + len - idx.1 = idx_i.1 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma probReal_bool_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Ω → Bool} (hb : Measurable b) (c₁ c₂ : ℝ) :
    ∫ ω, (if b ω = true then c₁ else c₂) ∂P =
      P.real {ω | b ω = true} * c₁ + P.real {ω | b ω = false} * c₂ := by
  have h1 : MeasurableSet {ω | b ω = true} := hb (measurableSet_singleton true)
  have h2 : MeasurableSet {ω | b ω = false} := hb (measurableSet_singleton false)
  have hpw : ∀ ω, (if b ω = true then c₁ else c₂) =
      {ω | b ω = true}.indicator (fun _ ↦ c₁) ω +
        {ω | b ω = false}.indicator (fun _ ↦ c₂) ω := fun ω ↦ by
    cases h : b ω <;> simp [h]
  simp_rw [hpw]
  rw [integral_add ((integrable_const c₁).indicator h1) ((integrable_const c₂).indicator h2),
    integral_indicator h1, integral_indicator h2, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul]

/-- Index of plant `i ∈ F m` inside the ordered list `plantList net F m`. -/
def plantListIdx (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M)
    (i : Fin net.N) (hi : i ∈ F m) : Fin (plantList net F m).length :=
  ⟨(plantList net F m).idxOf i,
    List.idxOf_lt_length_iff.mpr ((mem_plantList_iff net F m i).mpr hi)⟩

lemma plantList_getElem_plantListIdx (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m) :
    (plantList net F m)[plantListIdx net F m i hi] = i :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_plantList_iff net F m i).mpr hi))

lemma cyc_lyap_bound (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m) {ξ r₁ : ℝ}
    (hξ_le : ∀ j ∈ F m, max (net.xiSBar m j) (net.xiCBar m j) ≤ ξ)
    (hr₁_gt : 1 < r₁) (hr₁ξ : r₁ * ξ < 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) :
    ∃ W : PersistentFreqState (plantList net F m).length (maxWait net) → ℝ,
      (∀ st, 1 ≤ W st) ∧ W ⟨plantListIdx net F m i hi, .downlink⟩ = 1 ∧
      ∀ (a d : ℕ) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)),
        P.real {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
          (fun t j ↦ R.chC m j t ω) = true} ≤ W st₀ * (r₁⁻¹) ^ d := by
  classical
  have := R.hProb
  let idx_i := plantListIdx net F m i hi
  have hidx_i : (plantList net F m)[idx_i] = i := plantList_getElem_plantListIdx net F m i hi
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt
  have hξ_nn : 0 ≤ ξ :=
    le_trans (net.xiSBar_mem_Icc m i).1 (le_trans (le_max_left _ _) (hξ_le i hi))
  have hr₁ξ' : ξ < r₁⁻¹ := by
    rw [← one_div, lt_div_iff₀ hr₁_pos]; linarith [mul_comm r₁ ξ]
  let K : ℝ := (r₁⁻¹ - ξ)⁻¹
  have hdiff_pos : 0 < r₁⁻¹ - ξ := sub_pos.mpr hr₁ξ'
  have hdiff_lt1 : r₁⁻¹ - ξ < 1 := by linarith [inv_lt_one_of_one_lt₀ hr₁_gt]
  have hK_gt1 : 1 < K := one_lt_inv₀ hdiff_pos |>.mpr hdiff_lt1
  let dCyc (idx : Fin (plantList net F m).length) : ℕ :=
    (idx_i.1 + (plantList net F m).length - idx.1) % (plantList net F m).length
  let upA (idx : Fin (plantList net F m).length) : ℕ := 2 * dCyc idx + 1
  let upB (idx : Fin (plantList net F m).length) : ℕ := dCyc idx * maxWait net
  let expA (st : PersistentFreqState (plantList net F m).length (maxWait net)) : ℕ :=
    match st.stage with
    | .uplink => upA st.idx
    | .downlink => 2 * dCyc st.idx
    | .wait _ => upA (nextPlantIdx st.idx)
  let expB (st : PersistentFreqState (plantList net F m).length (maxWait net)) : ℕ :=
    match st.stage with
    | .uplink => upB st.idx
    | .downlink => upB st.idx
    | .wait rem => upB (nextPlantIdx st.idx) + (rem.1 + 1)
  let W (st : PersistentFreqState (plantList net F m).length (maxWait net)) : ℝ :=
    K ^ expA st * r₁ ^ expB st
  have hW_ge1 : ∀ st, 1 ≤ W st := fun st ↦ by
    nlinarith [one_le_pow₀ hK_gt1.le (n := expA st), one_le_pow₀ hr₁_gt.le (n := expB st)]
  have hdCyc_self : dCyc idx_i = 0 := by
    simp [dCyc, Nat.mod_self]
  have hW_target : W ⟨idx_i, .downlink⟩ = 1 := by
    simp [W, expA, expB, upB, hdCyc_self]
  let Wmax : ℝ := Finset.univ.sup' ⟨⟨idx_i, .uplink⟩, Finset.mem_univ _⟩ W
  have hW_le_max : ∀ st, W st ≤ Wmax := fun st ↦ Finset.le_sup' W (Finset.mem_univ st)
  have hWmax_ge1 : 1 ≤ Wmax := (hW_ge1 ⟨idx_i, .uplink⟩).trans (hW_le_max ⟨idx_i, .uplink⟩)
  have hstep_uplink : ∀ p : ℝ, 0 ≤ p → p ≤ ξ → ∀ a b : ℕ,
      (1 - p) * (K ^ a * r₁ ^ b) + p * (K ^ (a + 1) * r₁ ^ b) ≤
        r₁⁻¹ * (K ^ (a + 1) * r₁ ^ b) := fun p hp hpξ a b ↦ by
    have hkey : 1 - p ≤ (r₁⁻¹ - p) * K := calc
      1 - p ≤ 1 := by linarith
      _ = (r₁⁻¹ - ξ) * K := (mul_inv_cancel₀ hdiff_pos.ne').symm
      _ ≤ (r₁⁻¹ - p) * K := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hK_gt1.le)
    calc (1 - p) * (K ^ a * r₁ ^ b) + p * (K ^ (a + 1) * r₁ ^ b)
        = ((1 - p) + p * K) * (K ^ a * r₁ ^ b) := by rw [pow_succ]; ring
      _ ≤ (r₁⁻¹ * K) * (K ^ a * r₁ ^ b) := mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (pow_nonneg (zero_le_one.trans hK_gt1.le) a)
            (pow_nonneg (zero_le_one.trans hr₁_gt.le) b))
      _ = r₁⁻¹ * (K ^ (a + 1) * r₁ ^ b) := by rw [pow_succ]; ring
  let stepFactor (st : PersistentFreqState (plantList net F m).length (maxWait net))
      (ch : (Fin net.N → Bool) × (Fin net.N → Bool)) : ℝ :=
    let j := (plantList net F m)[st.idx]
    if j = i ∧ st.stage = .downlink ∧ ch.2 i = true then 0
    else W (freqStep net F m st ch.1 ch.2)
  have hstep_int : ∀ (t : ℕ) (st : PersistentFreqState (plantList net F m).length (maxWait net)),
      ∫ ω, stepFactor st (fun j ↦ R.chS m j t ω, fun j ↦ R.chC m j t ω) ∂P ≤
        r₁⁻¹ * W st := by
    intro t st
    let j := (plantList net F m)[st.idx]
    have hj_mem : j ∈ F m := (mem_plantList_iff net F m j).mp (List.getElem_mem st.idx.isLt)
    have hp_false : ∀ (ch : Ω → Bool) (p : ℝ), 0 ≤ p → Measurable ch →
        P {ω | ch ω = true} = ENNReal.ofReal p →
        P.real {ω | ch ω = true} = p ∧ P.real {ω | ch ω = false} = 1 - p := by
      intro ch p hp hm hprob
      have ht : P.real {ω | ch ω = true} = p := by
        rw [measureReal_def, hprob, ENNReal.toReal_ofReal hp]
      have hc : {ω | ch ω = false} = ({ω | ch ω = true} : Set Ω)ᶜ := by
        ext ω; simp [Bool.not_eq_true]
      have hset : MeasurableSet {ω | ch ω = true} := hm (measurableSet_singleton true)
      refine ⟨ht, ?_⟩
      rw [hc, measureReal_compl hset, probReal_univ, ht]
    cases hst : st.stage with
    | uplink =>
      have hpw : ∀ ω, stepFactor st (fun j' ↦ R.chS m j' t ω, fun j' ↦ R.chC m j' t ω) =
          if R.chS m j t ω = true then W ⟨st.idx, .downlink⟩ else W st := fun ω ↦ by
        dsimp only [stepFactor]; rw [freqStep_def]; dsimp only
        simp only [hst, reduceCtorEq, and_false, false_and, ↓reduceIte]
        dsimp only [j]; split_ifs
        · rfl
        · cases st; simp only at hst; simp [hst]
      simp_rw [hpw]
      rw [probReal_bool_ite (R.hchS_meas m j t)]
      obtain ⟨hT, hF⟩ := hp_false _ _ (net.hxiS m j).1 (R.hchS_meas m j t) (R.hchS_prob m j t)
      rw [hT, hF, ← WncsNetwork.xiSBar_apply,
        show net.xiS m j = 1 - net.xiSBar m j by rw [WncsNetwork.xiSBar_apply]; ring]
      have hA : expA st = expA ⟨st.idx, .downlink⟩ + 1 := by simp [expA, hst, upA]
      have hB : expB st = expB ⟨st.idx, .downlink⟩ := by simp [expB, hst]
      dsimp only [W]; rw [hA, hB]
      exact hstep_uplink (net.xiSBar m j) (net.xiSBar_mem_Icc m j).1
        (le_trans (le_max_left _ _) (hξ_le j hj_mem)) _ _
    | downlink =>
      by_cases hji : j = i
      · have hpw : ∀ ω, stepFactor st (fun j' ↦ R.chS m j' t ω, fun j' ↦ R.chC m j' t ω) =
            if R.chC m i t ω = true then 0 else W st := fun ω ↦ by
          dsimp only [stepFactor, j]
          by_cases hc : R.chC m i t ω = true
          · dsimp only [j] at hji; simp only [hji, hst, hc, and_self, ↓reduceIte]
          · simp only [hc]
            rw [freqStep_def]; dsimp only
            dsimp only [j] at hji
            have hcf : R.chC m (plantList net F m)[st.idx] t ω = false :=
              Bool.eq_false_iff.mpr fun h ↦ hc (hji ▸ h)
            simp only [hst, hcf, Bool.false_eq_true, ↓reduceIte]
            cases st; simp only at hst; simp [hst]
        simp_rw [hpw]
        rw [probReal_bool_ite (R.hchC_meas m i t), mul_zero, zero_add]
        obtain ⟨_, hF⟩ := hp_false _ _ (net.hxiC m i).1 (R.hchC_meas m i t) (R.hchC_prob m i t)
        rw [hF, ← WncsNetwork.xiCBar_apply]
        have hxi_c : net.xiCBar m i ≤ ξ := le_trans (le_max_right _ _) (hξ_le i hi)
        exact mul_le_mul_of_nonneg_right (hxi_c.trans hr₁ξ'.le) (zero_le_one.trans (hW_ge1 st))
      · have hidx_ne : st.idx ≠ idx_i := fun heq ↦ hji (by simpa [j, heq] using hidx_i)
        let stNext : PersistentFreqState (plantList net F m).length (maxWait net) :=
          if hv : 2 ≤ (net.plants j).v then
            ⟨st.idx, .wait ⟨(net.plants j).v - 2, by have := le_maxWait net j; omega⟩⟩
          else ⟨nextPlantIdx st.idx, .uplink⟩
        have hpw : ∀ ω, stepFactor st (fun j' ↦ R.chS m j' t ω, fun j' ↦ R.chC m j' t ω) =
            if R.chC m j t ω = true then W stNext else W st := fun ω ↦ by
          dsimp only [stepFactor]; rw [freqStep_def]; dsimp only
          dsimp only [j] at hji
          simp only [hst, hji, false_and, ↓reduceIte]
          dsimp only [j, stNext]; split_ifs <;> try rfl
          cases st; simp only at hst; simp [hst]
        simp_rw [hpw]
        rw [probReal_bool_ite (R.hchC_meas m j t)]
        obtain ⟨hT, hF⟩ := hp_false _ _ (net.hxiC m j).1 (R.hchC_meas m j t) (R.hchC_prob m j t)
        rw [hT, hF, ← WncsNetwork.xiCBar_apply,
          show net.xiC m j = 1 - net.xiCBar m j by rw [WncsNetwork.xiCBar_apply]; ring]
        have hcyc := cycRem_next idx_i st.idx hidx_ne
        have hA_next : expA st = expA stNext + 1 := by
          dsimp only [stNext]
          split_ifs <;> simp only [expA, hst, upA, dCyc] <;> rw [← hcyc] <;> ring
        have hB_next : expB stNext ≤ expB st := by
          dsimp only [stNext]; split_ifs with hv
          · simp only [expB, hst, upB, dCyc]
            rw [← hcyc, add_mul, one_mul]
            exact Nat.add_le_add_left (Nat.le_trans (by omega) (le_maxWait net j)) _
          · simp only [expB, hst, upB, dCyc]
            rw [← hcyc, add_mul, one_mul]; exact Nat.le_add_right _ _
        have hW_next : W stNext ≤ K ^ expA stNext * r₁ ^ expB st :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁_gt.le hB_next)
            (pow_nonneg (zero_le_one.trans hK_gt1.le) _)
        have hstep1 : (1 - net.xiCBar m j) * W stNext + net.xiCBar m j * W st ≤
            (1 - net.xiCBar m j) * (K ^ expA stNext * r₁ ^ expB st) +
              net.xiCBar m j * (K ^ (expA stNext + 1) * r₁ ^ expB st) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hW_next ?_) ?_
          · exact sub_nonneg.mpr (net.xiCBar_mem_Icc m j).2
          · dsimp only [W]; rw [hA_next]
        exact hstep1.trans (by
          dsimp only [W]; rw [hA_next]
          exact hstep_uplink (net.xiCBar m j) (net.xiCBar_mem_Icc m j).1
            (le_trans (le_max_right _ _) (hξ_le j hj_mem)) _ _)
    | wait rem =>
      let stNext : PersistentFreqState (plantList net F m).length (maxWait net) :=
        if _ : rem.1 = 0 then ⟨nextPlantIdx st.idx, .uplink⟩
        else ⟨st.idx, .wait ⟨rem.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) rem.isLt⟩⟩
      have hpw : ∀ ω, stepFactor st (fun j' ↦ R.chS m j' t ω, fun j' ↦ R.chC m j' t ω) =
          W stNext := fun ω ↦ by
        dsimp only [stepFactor]; rw [freqStep_def]; dsimp only
        simp only [hst, reduceCtorEq, and_false, false_and, ↓reduceIte]; rfl
      simp_rw [hpw, integral_const, probReal_univ, one_smul]
      have hA_eq : expA stNext = expA st := by
        dsimp only [stNext]; split_ifs <;> simp [expA, hst]
      have hB_eq : expB st = expB stNext + 1 := by
        dsimp only [stNext]; split_ifs with hrem
        · simp [expB, hst, hrem]
        · simp only [expB, hst]; omega
      dsimp only [W]; rw [hA_eq, hB_eq, pow_succ]
      have heq : r₁⁻¹ * (K ^ expA st * (r₁ ^ expB stNext * r₁)) =
          K ^ expA st * r₁ ^ expB stNext := by
        field_simp [hr₁_pos.ne']
      rw [heq]
  refine ⟨W, hW_ge1, by simpa using hW_target, fun a d st₀ ↦ ?_⟩
  let M : ℕ → Ω → ℝ := fun d ω ↦
    if noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω) (fun t j ↦ R.chC m j t ω) = true
    then W (freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
      (fun r j ↦ R.chC m j (a + r) ω) d)
    else 0
  have hM_bound : ∀ d, ∫ ω, M d ω ∂P ≤ W st₀ * (r₁⁻¹) ^ d := by
    intro d; induction d with
    | zero =>
      simp [M, noHitFrom_zero, freqRunFrom_zero, integral_const, probReal_univ]
    | succ d ih =>
      let Eset (st : PersistentFreqState (plantList net F m).length (maxWait net)) : Set Ω :=
        {ω | freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
            (fun r j ↦ R.chC m j (a + r) ω) d = st ∧
            noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
              (fun r j ↦ R.chC m j r ω) = true}
      have hpw : ∀ ω, M (d + 1) ω =
          ∑ st : PersistentFreqState (plantList net F m).length (maxWait net),
            (Eset st).indicator (fun _ ↦ (1 : ℝ)) ω *
              stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω) := by
        intro ω
        let stCur := freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
          (fun r j ↦ R.chC m j (a + r) ω) d
        rw [Finset.sum_eq_single stCur]
        · dsimp only [M]; rw [noHitFrom_succ]
          by_cases hhit : noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
              (fun r j ↦ R.chC m j r ω) = true
          · rw [Set.indicator_of_mem (⟨rfl, hhit⟩ : ω ∈ Eset stCur), one_mul]
            dsimp only [stCur]; rw [hhit, Bool.true_and]
            by_cases hnow :
                (plantList net F m)[(freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
                  (fun r j ↦ R.chC m j (a + r) ω) d).idx] = i ∧
                (freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
                  (fun r j ↦ R.chC m j (a + r) ω) d).stage = .downlink ∧
                R.chC m i (a + d) ω = true
            · simp only [stepFactor, hnow, and_self, decide_true, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [stepFactor, hnow, decide_false, Bool.not_false, ↓reduceIte,
                freqRunFrom_succ]
          · have hfb : noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
                (fun r j ↦ R.chC m j r ω) = false := Bool.eq_false_iff.mpr hhit
            rw [Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hhit h.2), zero_mul, hfb]
            simp
        · intro st' _ hne
          rw [Set.indicator_of_notMem (fun (h : _ ∧ _) ↦ hne h.1.symm), zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hterm_calc : ∀ st : PersistentFreqState (plantList net F m).length (maxWait net),
          Integrable (fun ω ↦ (Eset st).indicator (fun _ ↦ (1 : ℝ)) ω *
            stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω)) P ∧
          ∫ ω, (Eset st).indicator (fun _ ↦ (1 : ℝ)) ω *
              stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω) ∂P =
            P.real (Eset st) *
              ∫ ω, stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω) ∂P := by
        intro st
        obtain ⟨A, hA, hA_eq⟩ := freqRunFrom_factors_at F m i R a d st₀ st true
        obtain ⟨h, hh, hh_eq⟩ := chan_pair_factors R m (a + d)
        let f₁ := fun ω (idx : chanTimeRangeIndices net a (a + d)) ↦ localShockFun R idx.1 ω
        let f₂ := fun ω (idx : chanTimeRangeIndices net (a + d) (a + d + 1)) ↦
          localShockFun R idx.1 ω
        have hf₁ : AEMeasurable f₁ P :=
          AEMeasurable.of_eval fun idx ↦ aemeasurable_localShockFun R idx.1
        have hf₂ : AEMeasurable f₂ P :=
          AEMeasurable.of_eval fun idx ↦ aemeasurable_localShockFun R idx.1
        have hstep_m : Measurable (stepFactor st ∘ h) := Measurable.of_discrete.comp hh
        have hind := (indepFun_chanTimeRange R (a₁ := a) (b₁ := a + d) (a₂ := a + d)
          (b₂ := a + d + 1) le_rfl).comp₀ hf₁ hf₂
          (Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const hA).aemeasurable
          hstep_m.aemeasurable
        have hind_eq : (fun ω ↦ (Eset st).indicator (fun _ ↦ (1 : ℝ)) ω *
            stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω)) =
            fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ∘ f₁) ω * ((stepFactor st ∘ h) ∘ f₂) ω := by
          ext ω; rw [show Eset st = f₁ ⁻¹' A from hA_eq, hh_eq ω]
          dsimp only [f₁, f₂]
          by_cases h1 : (fun idx : chanTimeRangeIndices net a (a + d) ↦
              localShockFun R idx.1 ω) ∈ A <;> simp [h1]
        have h1_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ)) ∘ f₁) P := by
          change Integrable ((f₁ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) P
          exact (integrable_const 1).indicator₀ (hf₁.nullMeasurableSet_preimage hA)
        have h2_int : Integrable ((stepFactor st ∘ h) ∘ f₂) P := by
          refine (integrable_const Wmax).mono' (hstep_m.aestronglyMeasurable.comp_aemeasurable hf₂)
            (Eventually.of_forall fun ω ↦ ?_)
          change ‖stepFactor st (h (f₂ ω))‖ ≤ Wmax
          rw [← hh_eq ω, Real.norm_eq_abs]
          dsimp only [stepFactor]; split_ifs
          · rw [abs_zero]; exact zero_le_one.trans hWmax_ge1
          · rw [abs_of_nonneg (zero_le_one.trans (hW_ge1 _))]; exact hW_le_max _
        rw [hind_eq]
        refine ⟨hind.integrable_mul h1_int h2_int, ?_⟩
        rw [hind.integral_fun_mul_eq_mul_integral
          ((Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const
            hA).aestronglyMeasurable.comp_aemeasurable hf₁)
          (hstep_m.aestronglyMeasurable.comp_aemeasurable hf₂)]
        have hi1 : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ∘ f₁) ω ∂P = P.real (Eset st) := by
          rw [show Eset st = f₁ ⁻¹' A from hA_eq]
          change ∫ ω, (f₁ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
          rw [integral_indicator₀ (hf₁.nullMeasurableSet_preimage hA), setIntegral_const,
            smul_eq_mul, mul_one]
        have hi2 : (fun ω ↦ ((stepFactor st ∘ h) ∘ f₂) ω) =
            fun ω ↦ stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω) := by
          ext ω; exact congrArg (stepFactor st) (hh_eq ω).symm
        rw [hi1, hi2]
      simp_rw [hpw]
      rw [integral_finsetSum _ fun st _ ↦ (hterm_calc st).1]
      have hsum_le : (∑ st : PersistentFreqState (plantList net F m).length (maxWait net),
          ∫ ω, (Eset st).indicator (fun _ ↦ (1 : ℝ)) ω *
            stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω) ∂P) ≤
          ∑ st : PersistentFreqState (plantList net F m).length (maxWait net),
            P.real (Eset st) * (r₁⁻¹ * W st) := by
        refine Finset.sum_le_sum fun st _ ↦ ?_
        rw [(hterm_calc st).2]
        exact mul_le_mul_of_nonneg_left (hstep_int (a + d) st) measureReal_nonneg
      have hMd_eq : ∫ ω, M d ω ∂P =
          ∑ st : PersistentFreqState (plantList net F m).length (maxWait net),
            P.real (Eset st) * W st := by
        have hpw_d : ∀ ω, M d ω =
            ∑ st : PersistentFreqState (plantList net F m).length (maxWait net),
              (Eset st).indicator (fun _ ↦ W st) ω := fun ω ↦ by
          let stCur := freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
            (fun r j ↦ R.chC m j (a + r) ω) d
          rw [Finset.sum_eq_single stCur]
          · dsimp only [M]
            by_cases hhit : noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
                (fun r j ↦ R.chC m j r ω) = true
            · simp [Eset, stCur, hhit]
            · simp [Eset, stCur, hhit]
          · intro st' _ hne; simp [Eset, stCur, hne.symm]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        simp_rw [hpw_d]
        have h_int : ∀ st, Integrable ((Eset st).indicator (fun _ ↦ W st)) P := fun st ↦ by
          obtain ⟨A, hA, hA_eq⟩ := freqRunFrom_factors_at F m i R a d st₀ st true
          exact (integrable_const (W st)).indicator₀ (nullMeasurableSet_chan (hE := ⟨A, hA, hA_eq⟩))
        rw [integral_finsetSum _ fun st _ ↦ h_int st]
        refine Finset.sum_congr rfl fun st _ ↦ ?_
        obtain ⟨A, hA, hA_eq⟩ := freqRunFrom_factors_at F m i R a d st₀ st true
        rw [integral_indicator₀ (nullMeasurableSet_chan (hE := ⟨A, hA, hA_eq⟩)),
          setIntegral_const, smul_eq_mul]
      calc ∑ st, ∫ ω, (Eset st).indicator (fun _ ↦ (1 : ℝ)) ω *
              stepFactor st (fun j ↦ R.chS m j (a + d) ω, fun j ↦ R.chC m j (a + d) ω) ∂P
          ≤ ∑ st, P.real (Eset st) * (r₁⁻¹ * W st) := hsum_le
        _ = r₁⁻¹ * ∑ st, P.real (Eset st) * W st := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun st _ ↦ by ring
        _ = r₁⁻¹ * ∫ ω, M d ω ∂P := by rw [hMd_eq]
        _ ≤ r₁⁻¹ * (W st₀ * (r₁⁻¹) ^ d) := mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hr₁_pos.le)
        _ = W st₀ * (r₁⁻¹) ^ (d + 1) := by rw [pow_succ]; ring
  obtain ⟨A, hA, hA_eq⟩ := noHitFrom_factors_set F m i R a d st₀
  have hS_null : NullMeasurableSet {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
      (fun t j ↦ R.chC m j t ω) = true} P :=
    nullMeasurableSet_chan (hE := ⟨A, hA, hA_eq⟩)
  have hM_int : Integrable (M d) P := by
    refine (integrable_const Wmax).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · rw [show M d = fun ω ↦ ∑ st, ({ω' | freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω')
            (fun r j ↦ R.chC m j (a + r) ω') d = st ∧
            noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω')
              (fun r j ↦ R.chC m j r ω') = true}.indicator (fun _ ↦ W st) ω) by
          ext ω; let stCur := freqRunFrom net F m st₀ (fun r j ↦ R.chS m j (a + r) ω)
            (fun r j ↦ R.chC m j (a + r) ω) d
          rw [Finset.sum_eq_single stCur]
          · by_cases hhit : noHitFrom net F m i a d st₀ (fun r j ↦ R.chS m j r ω)
                (fun r j ↦ R.chC m j r ω) = true <;> simp [M, stCur, hhit]
          · intro st' _ hne; simp [stCur, hne.symm]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim]
      exact (integrable_finsetSum Finset.univ fun st _ ↦ by
        obtain ⟨A', hA', hA'_eq⟩ := freqRunFrom_factors_at F m i R a d st₀ st true
        exact (integrable_const (W st)).indicator₀
          (nullMeasurableSet_chan (hE := ⟨A', hA', hA'_eq⟩))).aestronglyMeasurable
    · dsimp only [M]; split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hW_ge1 _))]; exact hW_le_max _
      · rw [Real.norm_eq_abs, abs_zero]; exact zero_le_one.trans hWmax_ge1
  have hle : ∫ ω, {ω' | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω')
      (fun t j ↦ R.chC m j t ω') = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤ ∫ ω, M d ω ∂P := by
    refine integral_mono ((integrable_const 1).indicator₀ hS_null) hM_int fun ω ↦ ?_
    dsimp only [M]
    by_cases hhit : noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
        (fun t j ↦ R.chC m j t ω) = true
    · simp [hhit, hW_ge1]
    · simp [hhit]
  rw [integral_indicator₀ hS_null, setIntegral_const, smul_eq_mul, mul_one] at hle
  exact hle.trans (hM_bound d)

/-! ### Deterministic persistent scheduler invariants and channel-event partition -/

/-- Deterministic uplink reception indicator for plant `i` under persistent frequency `m`. -/
def persBeta (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M)
    (i : Fin net.N) (hi : i ∈ F m) (b c : ℕ → Fin net.N → Bool) (t : ℕ) : Bool :=
  let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  let st := freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t
  decide ((plantList net F m)[st.idx] = i ∧ st.stage = .uplink ∧ b t i = true)

/-- Deterministic downlink reception indicator for plant `i` under persistent frequency `m`. -/
def persGamma (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M)
    (i : Fin net.N) (hi : i ∈ F m) (b c : ℕ → Fin net.N → Bool) (t : ℕ) : Bool :=
  let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  let st := freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t
  decide ((plantList net F m)[st.idx] = i ∧ st.stage = .downlink ∧ c t i = true)

@[simp]
lemma persBeta_apply (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M)
    (i : Fin net.N) (hi : i ∈ F m) (b c : ℕ → Fin net.N → Bool) (t : ℕ) :
    persBeta net F m i hi b c t =
      let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
      let st := freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t
      decide ((plantList net F m)[st.idx] = i ∧ st.stage = .uplink ∧ b t i = true) := by
  unfold persBeta; rfl

@[simp]
lemma persGamma_apply (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M)
    (i : Fin net.N) (hi : i ∈ F m) (b c : ℕ → Fin net.N → Bool) (t : ℕ) :
    persGamma net F m i hi b c t =
      let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
      let st := freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t
      decide ((plantList net F m)[st.idx] = i ∧ st.stage = .downlink ∧ c t i = true) := by
  unfold persGamma; rfl

lemma clBeta_eq_persBeta (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {m : Fin net.M} {i : Fin net.N} (hi : i ∈ F m) (t : ℕ) (ω : Ω) :
    clBeta (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i t ω =
      persBeta net F m i hi (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) t := by
  have hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  rw [Bool.eq_iff_iff, clBeta_persistent_iff_mem net F hF R xhat0 buf0 hi t ω]
  simp only [persBeta, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hlen, h⟩⟩

lemma clGamma_eq_persGamma (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {m : Fin net.M} {i : Fin net.N} (hi : i ∈ F m) (t : ℕ) (ω : Ω) :
    clGamma (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i t ω =
      persGamma net F m i hi (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) t := by
  have hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  rw [Bool.eq_iff_iff, clGamma_persistent_iff_mem net F hF R xhat0 buf0 hi t ω]
  simp only [persGamma, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hlen, h⟩⟩

lemma persGamma_factors (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (t : ℕ) :
    ∃ g : ((idx : chanTimeRangeIndices net 0 (t + 1)) → WncsShockType net idx.1) → Bool,
      Measurable g ∧
      ∀ ω, persGamma net F m i hi (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) t =
        g (fun idx ↦ localShockFun R idx.1 ω) := by
  have hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  let _ : MeasurableSpace
    (PersistentFreqState (plantList net F m).length (maxWait net) × Bool) := ⊤
  obtain ⟨g₀, hg₀, hEq₀⟩ := freqPair_factors F m i R 0 t ⟨⟨0, hlen⟩, .uplink⟩
  obtain ⟨g₁, hg₁, hEq₁⟩ := factors_chan_mono R (a₁ := 0) (b₁ := 0 + t) (a₂ := 0)
    (b₂ := t + 1) (le_refl 0) (by omega) ⟨g₀, hg₀, hEq₀⟩
  obtain ⟨g₂, hg₂, hEq₂⟩ := factors_chan_mono R (Nat.zero_le t) (le_refl (t + 1))
    (chan_pair_factors R m t)
  let _ : MeasurableSpace Bool := ⊤
  let Fg : PersistentFreqState (plantList net F m).length (maxWait net) × Bool →
      (Fin net.N → Bool) × (Fin net.N → Bool) → Bool := fun p ch ↦
    decide ((plantList net F m)[p.1.idx] = i ∧ p.1.stage = .downlink ∧ ch.2 i = true)
  refine ⟨fun s ↦ Fg (g₁ s) (g₂ s), chan_eval_step_measurable Fg hg₁ hg₂, fun ω ↦ ?_⟩
  have h1 : (g₁ fun idx ↦ localShockFun R idx.1 ω).1 =
      freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
        (fun r j ↦ R.chC m j r ω) t := by
    simpa only [zero_add] using congrArg Prod.fst (hEq₁ ω).symm
  have h2 : (g₂ fun idx ↦ localShockFun R idx.1 ω) =
      (fun j ↦ R.chS m j t ω, fun j ↦ R.chC m j t ω) := (hEq₂ ω).symm
  dsimp only [Fg]; simp only [h1, h2]; rfl

lemma persBeta_factors (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (t : ℕ) :
    ∃ g : ((idx : chanTimeRangeIndices net 0 (t + 1)) → WncsShockType net idx.1) → Bool,
      Measurable g ∧
      ∀ ω, persBeta net F m i hi (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) t =
        g (fun idx ↦ localShockFun R idx.1 ω) := by
  have hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  let _ : MeasurableSpace
    (PersistentFreqState (plantList net F m).length (maxWait net) × Bool) := ⊤
  obtain ⟨g₀, hg₀, hEq₀⟩ := freqPair_factors F m i R 0 t ⟨⟨0, hlen⟩, .uplink⟩
  obtain ⟨g₁, hg₁, hEq₁⟩ := factors_chan_mono R (a₁ := 0) (b₁ := 0 + t) (a₂ := 0)
    (b₂ := t + 1) (le_refl 0) (by omega) ⟨g₀, hg₀, hEq₀⟩
  obtain ⟨g₂, hg₂, hEq₂⟩ := factors_chan_mono R (Nat.zero_le t) (le_refl (t + 1))
    (chan_pair_factors R m t)
  let _ : MeasurableSpace Bool := ⊤
  let Fb : PersistentFreqState (plantList net F m).length (maxWait net) × Bool →
      (Fin net.N → Bool) × (Fin net.N → Bool) → Bool := fun p ch ↦
    decide ((plantList net F m)[p.1.idx] = i ∧ p.1.stage = .uplink ∧ ch.1 i = true)
  refine ⟨fun s ↦ Fb (g₁ s) (g₂ s), chan_eval_step_measurable Fb hg₁ hg₂, fun ω ↦ ?_⟩
  have h1 : (g₁ fun idx ↦ localShockFun R idx.1 ω).1 =
      freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
        (fun r j ↦ R.chC m j r ω) t := by
    simpa only [zero_add] using congrArg Prod.fst (hEq₁ ω).symm
  have h2 : (g₂ fun idx ↦ localShockFun R idx.1 ω) =
      (fun j ↦ R.chS m j t ω, fun j ↦ R.chC m j t ω) := (hEq₂ ω).symm
  dsimp only [Fb]; simp only [h1, h2]; rfl

lemma persDownlink_has_uplink (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m) (b c : ℕ → Fin net.N → Bool) :
    let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
    ∀ t : ℕ,
      freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t = ⟨plantListIdx net F m i hi, .downlink⟩ →
      ∃ s < t, persBeta net F m i hi b c s = true ∧
        (∀ r, s < r → r < t → persBeta net F m i hi b c r = false) ∧
        freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c (s + 1) =
          ⟨plantListIdx net F m i hi, .downlink⟩ ∧
        (∀ r, s < r → r < t →
          freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c r =
            ⟨plantListIdx net F m i hi, .downlink⟩ ∧ c r i = false) := by
  dsimp only
  have hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  let idx_i := plantListIdx net F m i hi
  have hidx_i : (plantList net F m)[idx_i] = i := plantList_getElem_plantListIdx net F m i hi
  intro t ht
  induction t with
  | zero => simp at ht
  | succ t ih =>
    let st := freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t
    have hstep : freqStep net F m st (b t) (c t) = ⟨idx_i, .downlink⟩ := by
      rw [← freqRunFrom_succ]; exact ht
    cases hst : st.stage with
    | uplink =>
      rw [freqStep_def, hst] at hstep; dsimp only at hstep
      split_ifs at hstep with hb
      · simp only [PersistentFreqState.mk.injEq, and_true] at hstep
        have hst_eq : st = ⟨idx_i, .uplink⟩ := congrArg₂ PersistentFreqState.mk hstep hst
        refine ⟨t, Nat.lt_succ_self t, ?_, fun r hr1 hr2 ↦ by omega, ht,
          fun r hr1 hr2 ↦ by omega⟩
        simp only [persBeta, decide_eq_true_eq]
        change (plantList net F m)[st.idx] = i ∧ st.stage = .uplink ∧ b t i = true
        simp only [hst_eq, hidx_i, true_and]
        exact (by simpa [hst_eq, hidx_i] using hb)
      · simp only [PersistentFreqState.mk.injEq, reduceCtorEq, and_false] at hstep
    | downlink =>
      rw [freqStep_def, hst] at hstep; dsimp only at hstep
      split_ifs at hstep with hc hv
      · simp only [PersistentFreqState.mk.injEq, reduceCtorEq, and_false] at hstep
      · simp only [PersistentFreqState.mk.injEq, reduceCtorEq, and_false] at hstep
      · simp only [PersistentFreqState.mk.injEq, and_true] at hstep
        have hst_eq : st = ⟨idx_i, .downlink⟩ := congrArg₂ PersistentFreqState.mk hstep hst
        obtain ⟨s, hst_lt, hsβ, hnoβ, hs1, hstay⟩ := ih hst_eq
        refine ⟨s, Nat.lt_succ_of_lt hst_lt, hsβ, fun r hr1 hr2 ↦ ?_, hs1, fun r hr1 hr2 ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | hr_eq
          · exact hnoβ r hr1 hlt
          · rw [hr_eq]; simp only [persBeta, decide_eq_false_iff_not]
            change ¬ ((plantList net F m)[st.idx] = i ∧ st.stage = .uplink ∧ b t i = true)
            rw [hst]; simp
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | hr_eq
          · exact hstay r hr1 hlt
          · rw [hr_eq]
            exact ⟨hst_eq, Bool.eq_false_iff.mpr (by simpa [hst_eq, hidx_i] using hc)⟩
    | wait rem =>
      rw [freqStep_def, hst] at hstep; dsimp only at hstep
      split_ifs at hstep <;>
        simp only [PersistentFreqState.mk.injEq, reduceCtorEq, and_false] at hstep

lemma pers_after_downlink_no_gamma (net : WncsNetwork)
    (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m)
    (b c : ℕ → Fin net.N → Bool) {t : ℕ} (ht : persGamma net F m i hi b c t = true) :
    ∀ r, t < r → r ≤ t + (net.plants i).v → persGamma net F m i hi b c r = false := by
  have hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  simp only [persGamma, decide_eq_true_eq] at ht
  obtain ⟨hidx, hst, hc⟩ := ht
  have hv1 : 1 ≤ (net.plants i).v := (net.plants i).hv
  by_cases hv2 : 2 ≤ (net.plants i).v
  · have hrun_wait : ∀ d ≤ (net.plants i).v - 2,
        freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c (t + 1 + d) =
          ⟨(freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t).idx,
            .wait ⟨(net.plants i).v - 2 - d, by have := le_maxWait net i; omega⟩⟩ := by
      intro d; induction d with
      | zero =>
        intro _; rw [add_zero, freqRunFrom_succ, freqStep_def]
        simp only [hst, hidx, hc, hv2, ↓reduceIte, ↓reduceDIte, Nat.sub_zero]
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        rw [← add_assoc, freqRunFrom_succ, ih', freqStep_def]; dsimp only
        have hnz : (net.plants i).v - 2 - d ≠ 0 := by omega
        simp only [hnz, ↓reduceDIte]
        simp only [PersistentFreqState.mk.injEq, PersistentStage.wait.injEq, Fin.ext_iff,
          true_and]
        omega
    intro r hr1 hr2
    simp only [persGamma, decide_eq_false_iff_not]
    by_cases hlast : r = t + (net.plants i).v
    · have hrun1 := hrun_wait ((net.plants i).v - 2) le_rfl
      have hr_eq : t + (net.plants i).v = (t + 1 + ((net.plants i).v - 2)) + 1 := by omega
      subst hlast
      simp only [hr_eq, freqRunFrom_succ, hrun1, freqStep_def, Nat.sub_self, ↓reduceDIte]
      simp
    · have hlt : r - (t + 1) ≤ (net.plants i).v - 2 := by omega
      have hrun1 := hrun_wait (r - (t + 1)) hlt
      have hr_eq : t + 1 + (r - (t + 1)) = r := by omega
      rw [hr_eq] at hrun1
      have hst_wait := congrArg PersistentFreqState.stage hrun1
      intro hcon
      have hbad : (freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c r).stage = .downlink := hcon.2.1
      rw [hst_wait] at hbad; cases hbad
  · have hv_eq : (net.plants i).v = 1 := by omega
    intro r hr1 hr2
    have hr_eq : r = t + 1 := by omega
    subst hr_eq
    simp only [persGamma, decide_eq_false_iff_not, freqRunFrom_succ, freqStep_def,
      hst, hidx, hc, hv2, ↓reduceDIte]
    simp

lemma persGamma_postState_eq (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m) (b c : ℕ → Fin net.N → Bool) {t : ℕ}
    (ht : persGamma net F m i hi b c t = true) :
    let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
    freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c (t + 1) =
      if hv : 2 ≤ (net.plants i).v then
        ⟨plantListIdx net F m i hi,
          .wait ⟨(net.plants i).v - 2, by have := le_maxWait net i; omega⟩⟩
      else ⟨nextPlantIdx (plantListIdx net F m i hi), .uplink⟩ := by
  dsimp only
  have hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  let idx_i := plantListIdx net F m i hi
  have hidx_i : (plantList net F m)[idx_i] = i := plantList_getElem_plantListIdx net F m i hi
  simp only [persGamma, decide_eq_true_eq] at ht
  obtain ⟨hj, hst, hc⟩ := ht
  have hidx_eq : (freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ b c t).idx = idx_i :=
    Fin.ext ((nodup_plantList net F m).getElem_inj_iff.mp (hj.trans hidx_i.symm))
  simp only [freqRunFrom_succ, freqStep_def, hst, hidx_eq, hidx_i, hc, ↓reduceIte]
  rfl

/-- Latest index strictly below `k` at which Boolean predicate `f` evaluates to `true`. -/
def lastTrueOpt (f : ℕ → Bool) (k : ℕ) : Option ℕ :=
  let S := (Finset.range k).filter fun t ↦ f t = true
  if h : S.Nonempty then some (S.max' h) else none

lemma lastTrueOpt_none_iff (f : ℕ → Bool) (k : ℕ) :
    lastTrueOpt f k = none ↔ ∀ t < k, f t = false := by
  dsimp only [lastTrueOpt]
  split_ifs with h
  · simp only [false_iff, not_forall, Bool.not_eq_false]
    obtain ⟨t, ht⟩ := h
    rw [Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨t, ht.1, ht.2⟩
  · simp only [true_iff]
    intro t ht
    by_contra htrue
    exact h ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, Bool.eq_true_of_not_eq_false htrue⟩⟩

lemma lastTrueOpt_some_iff (f : ℕ → Bool) (k t : ℕ) :
    lastTrueOpt f k = some t ↔ t < k ∧ f t = true ∧ ∀ r, t < r → r < k → f r = false := by
  dsimp only [lastTrueOpt]
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
      refine ⟨Finset.mem_range.mp hm.1, hm.2, fun r hr1 hr2 ↦ ?_⟩
      by_contra htrue
      have hr_mem : r ∈ (Finset.range k).filter fun x ↦ f x = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, Bool.eq_true_of_not_eq_false htrue⟩
      have := Finset.le_max' _ r hr_mem
      omega
    · rintro ⟨htk, ht, hno⟩
      have hmem : t ∈ (Finset.range k).filter fun x ↦ f x = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, ht⟩
      refine le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ ?_) (Finset.le_max' _ t hmem)
      rw [Finset.mem_filter, Finset.mem_range] at hr
      by_contra hgt
      exact absurd (hno r (by omega) hr.1) (by simp [hr.2])
  · simp only [false_iff, not_and]
    intro htk ht _
    exact h ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, ht⟩⟩

/-! ### Data-shock matrix bounds and integral helpers -/

lemma mulVec_dotProduct_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ a : ι, ∑ b : κ, M a b ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ a : ι, (∑ b : κ, M a b * x b) * (∑ b : κ, M a b * x b)
      ≤ ∑ a : ι, (∑ b : κ, M a b ^ 2) * (∑ b : κ, x b ^ 2) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ M a b) x
    _ = (∑ a : ι, ∑ b : κ, M a b ^ 2) * ∑ b : κ, x b * x b := by
        rw [← Finset.sum_mul]; simp only [sq]

lemma dotProduct_add3_le {n : Type*} [Fintype n] (a b c : n → ℝ) :
    (a + b + c) ⬝ᵥ (a + b + c) ≤ 3 * (a ⬝ᵥ a) + 3 * (b ⬝ᵥ b) + 3 * (c ⬝ᵥ c) := by
  have h1 : 0 ≤ ∑ j : n, ((a j - b j) ^ 2 + (b j - c j) ^ 2 + (c j - a j) ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  simp only [dotProduct, Pi.add_apply]
  have hid : ∑ j : n, ((a j + b j + c j) * (a j + b j + c j) +
      ((a j - b j) ^ 2 + (b j - c j) ^ 2 + (c j - a j) ^ 2)) =
      ∑ j : n, (3 * (a j * a j) + 3 * (b j * b j) + 3 * (c j * c j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [Finset.sum_add_distrib] at hid
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hid h1
  linarith

lemma setIntegral_eq_measureReal_mul_chan_data {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P) (k : ℕ) {E : Set Ω}
    (hE : ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
      MeasurableSet A ∧
      E = (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A)
    {G : Ω → ℝ}
    (hG : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable f ∧ ∀ ω, G ω = f (fun idx ↦ localShockFun R idx.1 ω)) :
    ∫ ω in E, G ω ∂P = P.real E * ∫ ω, G ω ∂P := by
  have := R.hProb
  obtain ⟨A, hA, rfl⟩ := hE; obtain ⟨f, hf, hf_eq⟩ := hG
  let f₁ := fun ω (idx : dataShockIndices net k) ↦ localShockFun R idx.1 ω
  let f₂ := fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω
  have hf₁ : AEMeasurable f₁ P := AEMeasurable.of_eval fun idx ↦ aemeasurable_localShockFun R idx.1
  have hf₂ : AEMeasurable f₂ P := AEMeasurable.of_eval fun idx ↦ aemeasurable_localShockFun R idx.1
  have hind := (indepFun_dataShock_chanTimeRange R k 0 k).comp₀ hf₁ hf₂ hf.aemeasurable
    (Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const hA).aemeasurable
  have hE_null : NullMeasurableSet (f₂ ⁻¹' A) P := hf₂.nullMeasurableSet_preimage hA
  rw [← integral_indicator₀ hE_null]
  have hpw : (f₂ ⁻¹' A).indicator G = fun ω ↦ (f ∘ f₁) ω *
      (A.indicator (fun _ ↦ (1 : ℝ)) ∘ f₂) ω := by
    ext ω; rw [Function.comp_apply, Function.comp_apply, ← hf_eq ω]
    by_cases h1 : f₂ ω ∈ A <;> simp [h1]
  rw [hpw, hind.integral_fun_mul_eq_mul_integral (hf.aestronglyMeasurable.comp_aemeasurable hf₁)
    ((Measurable.indicator (f := fun _ ↦ (1 : ℝ)) measurable_const
      hA).aestronglyMeasurable.comp_aemeasurable hf₂)]
  have hi1 : (f ∘ f₁) = G := funext fun ω ↦ (hf_eq ω).symm
  have hi2 : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ∘ f₂) ω ∂P = P.real (f₂ ⁻¹' A) := by
    change ∫ ω, (f₂ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
    rw [integral_indicator₀ hE_null, setIntegral_const, smul_eq_mul, mul_one]
  rw [hi1, hi2, mul_comm]

lemma shockFreeFwd_clSensorErr_prop {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {s k : ℕ} (hsk : s ≤ k) {r₀ : ℝ} (hr₀1 : 1 ≤ r₀)
    (hr₀ρ : plantSpectralRadius (net.plants i) < r₀) :
    let Pl := net.plants i
    let X ω := shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω
    (∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable f ∧ ∀ ω, X ω ⬝ᵥ X ω = f (fun idx ↦ localShockFun R idx.1 ω)) ∧
    Integrable (fun ω ↦ X ω ⬝ᵥ X ω) P ∧
    ∃ ζ > 0, ∀ s k, s ≤ k →
      ∫ ω, shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω ⬝ᵥ
          shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω ∂P ≤
        ζ * (r₀ ^ 2) ^ (k - s + 1) := by
  have := R.hProb
  let Pl := net.plants i
  have : Nonempty (Fin Pl.n) := Fin.pos_iff_nonempty.mp Pl.hn
  have hρ_mat : matSpectralRadius Pl.A < r₀ := by rwa [← plantSpectralRadius_apply]
  obtain ⟨ζ, hζ, htr⟩ := trace_lyapIter_lt_of_ge_one Pl.A Pl.Qw Pl.steadyErrCov
    Pl.posSemidef_steadyErrCov Pl.hQw r₀ hr₀1 hρ_mat
  have hmem_s : ∀ s', ∃ f : ((idx : dataShockIndices net s') → WncsShockType net idx.1) →
      Fin Pl.n → ℝ, Measurable f ∧
      ∀ ω, clSensorErr π R xhat0 buf0 i s' ω = f (fun idx ↦ localShockFun R idx.1 ω) := by
    intro s'
    obtain ⟨f, hf, hEq⟩ := pureSensorErr_eq_fromPrefix R i s'
    exact ⟨f, hf, fun ω ↦ (clSensorErr_eq_pureSensorErr π R xhat0 buf0 i s' ω).trans (hEq ω)⟩
  obtain ⟨g, hg, hg_eq⟩ := shockFreeFwd_fromPrefix R i s (k - s) (hmem_s s)
  let proj : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
      ((idx : dataShockIndices net (s + (k - s))) → WncsShockType net idx.1) :=
    fun p idx ↦ p ⟨idx.1, dataShockIndices_mono net (by omega) idx.2⟩
  have hfac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable f ∧ ∀ ω, shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω ⬝ᵥ
        shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω =
        f (fun idx ↦ localShockFun R idx.1 ω) := by
    refine ⟨fun p ↦ g (proj p) ⬝ᵥ g (proj p), ?_, fun ω ↦ ?_⟩
    · simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.mul
          ((measurable_pi_apply j).comp (hg.comp (Measurable.of_eval fun _ ↦
            measurable_pi_apply _)))
          ((measurable_pi_apply j).comp (hg.comp (Measurable.of_eval fun _ ↦
            measurable_pi_apply _)))
    · rw [hg_eq ω]
  have hint : Integrable (fun ω ↦
      shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω ⬝ᵥ
      shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω) P := by
    simp only [dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_shockFreeFwd R i s (k - s) (memLp_clSensorErr π R xhat0 buf0 i s) j).integrable_mul
      (memLp_shockFreeFwd R i s (k - s) (memLp_clSensorErr π R xhat0 buf0 i s) j)
  refine ⟨hfac, hint, ζ, hζ, fun s' k' _ ↦ ?_⟩
  rw [integral_dotProduct_shockFreeFwd R i s' (k' - s') (memLp_clSensorErr π R xhat0 buf0 i s')
    (hmem_s s')]
  have hsec : secMomentMat P (clSensorErr π R xhat0 buf0 i s') = Pl.steadyErrCov := by
    rw [secMomentMat_apply, vecCov_clSensorErr, vecMean_clSensorErr]
    ext a b; simp [Pl]
  rw [hsec]
  exact (htr (k' - s')).le

lemma openLoop_fromPrefix {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) :
    ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable f ∧ ∀ ω,
        openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k =
          f (fun idx ↦ localShockFun R idx.1 ω) := by
  induction k with
  | zero =>
    let idx0 : dataShockIndices net 0 := ⟨Sum.inl (), mem_dataShockIndices_init net 0⟩
    exact ⟨fun p ↦ (p idx0 i).1,
      measurable_fst.comp ((measurable_pi_apply i).comp (measurable_pi_apply idx0)),
      fun ω ↦ by simp [idx0]⟩
  | succ k ih =>
    obtain ⟨g, hg, hg_eq⟩ := ih
    let inc : ((idx : dataShockIndices net (k + 1)) → WncsShockType net idx.1) →
        ((idx : dataShockIndices net k) → WncsShockType net idx.1) :=
      fun p idx ↦ p ⟨idx.1, dataShockIndices_mono net (Nat.le_succ k) idx.2⟩
    have hinc : Measurable inc := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    let idxW : dataShockIndices net (k + 1) :=
      ⟨Sum.inr (Sum.inl (i, k)), mem_dataShockIndices_w i (Nat.lt_succ_self k)⟩
    refine ⟨fun p ↦ (net.plants i).A *ᵥ g (inc p) +
        (net.plants i).B *ᵥ openLoopCtrl (net.plants i) (buf0 i) k + p idxW,
      ((measurable_mulVec _ (hg.comp hinc)).add measurable_const).add (measurable_pi_apply idxW),
      fun ω ↦ ?_⟩
    rw [openLoopPlant_succ, hg_eq ω]; dsimp only [inc, idxW]; rw [localShockFun_w]

lemma openLoop_prop {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) :
    (∀ j, MemLp (fun ω ↦ openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i)
      (fun t ↦ R.w i t ω) k j) 2 P) ∧
    Integrable (fun ω ↦ openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i)
      (fun t ↦ R.w i t ω) k ⬝ᵥ
      openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k) P := by
  have := R.hProb
  have hmem : ∀ j, MemLp (fun ω ↦ openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i)
      (fun t ↦ R.w i t ω) k j) 2 P := by
    induction k with
    | zero => intro j; simpa only [openLoopPlant_zero] using memLp_x0_of_init R hInit i j
    | succ k ih =>
      intro j; simp only [openLoopPlant_succ, Pi.add_apply]
      exact ((memLp_mulVec _ ih j).add (memLp_const _)).add (R.memLp_w i k j)
  refine ⟨hmem, ?_⟩
  simp only [dotProduct]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hmem j).integrable_mul (hmem j)

lemma wTail_prop {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (i : Fin net.N) {t k : ℕ} (_htk : t ≤ k)
    (_hdk : k - t < (net.plants i).v) :
    let Pl := net.plants i
    let Wtail ω := ∑ q ∈ Finset.range (k - t), Pl.A ^ q *ᵥ R.w i (k - 1 - q) ω
    (∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → Fin Pl.n → ℝ,
      Measurable f ∧ ∀ ω, Wtail ω = f (fun idx ↦ localShockFun R idx.1 ω)) ∧
    (∀ j, MemLp (fun ω ↦ Wtail ω j) 2 P) ∧
    ∃ Cw > 0, ∀ (t' k' : ℕ), t' ≤ k' → k' - t' < Pl.v →
      ∫ ω, (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P ≤ Cw := by
  have := R.hProb
  let Pl := net.plants i
  have hmem_term : ∀ k' q, q < k' → ∀ j,
      MemLp (fun ω ↦ (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j) 2 P := fun k' q _ j ↦
    memLp_mulVec _ (R.memLp_w i (k' - 1 - q)) j
  have hfac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → Fin Pl.n → ℝ,
      Measurable f ∧ ∀ ω,
        (∑ q ∈ Finset.range (k - t), Pl.A ^ q *ᵥ R.w i (k - 1 - q) ω) =
          f (fun idx ↦ localShockFun R idx.1 ω) := by
    refine ⟨fun p ↦ ∑ q ∈ Finset.range (k - t),
        if h : q < k then Pl.A ^ q *ᵥ p ⟨Sum.inr (Sum.inl (i, k - 1 - q)),
          mem_dataShockIndices_w i (by omega)⟩
        else 0, ?_, fun ω ↦ Finset.sum_congr rfl fun q hq ↦ ?_⟩
    · refine Finset.measurable_fun_sum _ fun q _ ↦ ?_
      split_ifs
      · exact measurable_mulVec _ (measurable_pi_apply _)
      · exact measurable_const
    · have hqk : q < k := (Finset.mem_range.mp hq).trans_le (Nat.sub_le k t)
      simp [hqk]
  have hmem : ∀ j, MemLp (fun ω ↦ (∑ q ∈ Finset.range (k - t),
      Pl.A ^ q *ᵥ R.w i (k - 1 - q) ω) j) 2 P := fun j ↦ by
    simp only [Finset.sum_apply]
    exact memLp_finsetSum _ fun q hq ↦
      hmem_term k q ((Finset.mem_range.mp hq).trans_le (Nat.sub_le k t)) j
  let normSqMat (M : Matrix (Fin Pl.n) (Fin Pl.n) ℝ) : ℝ :=
    ∑ a : Fin Pl.n, ∑ b : Fin Pl.n, M a b ^ 2
  let Cw : ℝ := (Pl.v : ℝ) * (∑ q ∈ Finset.range Pl.v, normSqMat (Pl.A ^ q) * Pl.Qw.trace) + 1
  have hCw_pos : 0 < Cw := by
    have hs : 0 ≤ ∑ q ∈ Finset.range Pl.v, normSqMat (Pl.A ^ q) * Pl.Qw.trace :=
      Finset.sum_nonneg fun q _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) Pl.hQw.trace_nonneg
    dsimp only [Cw]; positivity
  refine ⟨hfac, hmem, Cw, hCw_pos, fun t' k' htk' hdk' ↦ ?_⟩
  have hsum_dot_le : ∀ ω, (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
      (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ≤
      (Pl.v : ℝ) * ∑ q ∈ Finset.range (k' - t'),
        (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) := by
    intro ω; simp only [dotProduct, Finset.sum_apply]
    have hcs : ∀ j : Fin Pl.n,
        (∑ q ∈ Finset.range (k' - t'), (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j) ^ 2 ≤
          ((k' - t' : ℕ) : ℝ) * ∑ q ∈ Finset.range (k' - t'),
            ((Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j) ^ 2 := fun j ↦ by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k' - t')) (fun _ ↦ (1 : ℝ))
        (fun q ↦ (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j)
      simpa [sq, one_mul, Finset.card_range] using h
    calc ∑ j : Fin Pl.n, (∑ q ∈ Finset.range (k' - t'), (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j) *
          (∑ q ∈ Finset.range (k' - t'), (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j)
        ≤ ∑ j : Fin Pl.n, ((k' - t' : ℕ) : ℝ) * ∑ q ∈ Finset.range (k' - t'),
            ((Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by simpa only [sq] using hcs j
      _ ≤ (Pl.v : ℝ) * ∑ j : Fin Pl.n, ∑ q ∈ Finset.range (k' - t'),
            (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j * (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j := by
          simp_rw [sq]; rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdk'.le)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      _ = (Pl.v : ℝ) * ∑ q ∈ Finset.range (k' - t'),
            ∑ j : Fin Pl.n, (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j *
              (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j := by
          congr 1; exact Finset.sum_comm
  have hterm_int : ∀ q ∈ Finset.range (k' - t'),
      Integrable (fun ω ↦ (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω)) P := fun q hq ↦ by
    have hqk' : q < k' := (Finset.mem_range.mp hq).trans_le (Nat.sub_le k' t')
    simp only [dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (hmem_term k' q hqk' j).integrable_mul (hmem_term k' q hqk' j)
  have hsum_int : Integrable (fun ω ↦
      (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω)) P := by
    simp only [dotProduct, Finset.sum_apply]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hm : MemLp (fun ω ↦ ∑ q ∈ Finset.range (k' - t'),
        (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) j) 2 P :=
      memLp_finsetSum _ fun q hq ↦ hmem_term k' q
        ((Finset.mem_range.mp hq).trans_le (Nat.sub_le k' t')) j
    exact hm.integrable_mul hm
  have hmono := integral_mono hsum_int ((integrable_finsetSum _ hterm_int).const_mul (Pl.v : ℝ))
    hsum_dot_le
  rw [integral_const_mul, integral_finsetSum _ hterm_int] at hmono
  have hq_le : ∀ q ∈ Finset.range (k' - t'),
      ∫ ω, (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P ≤
        normSqMat (Pl.A ^ q) * Pl.Qw.trace := fun q hq ↦ by
    have hqk' : q < k' := (Finset.mem_range.mp hq).trans_le (Nat.sub_le k' t')
    have hw_int : Integrable (fun ω ↦ R.w i (k' - 1 - q) ω ⬝ᵥ R.w i (k' - 1 - q) ω) P := by
      simp only [dotProduct]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        (R.memLp_w i (k' - 1 - q) j).integrable_mul (R.memLp_w i (k' - 1 - q) j)
    have h1 := integral_mono (hterm_int q hq) (hw_int.const_mul (normSqMat (Pl.A ^ q)))
      (fun ω ↦ mulVec_dotProduct_le (Pl.A ^ q) (R.w i (k' - 1 - q) ω))
    have htr0 : (Pl.Qw + Matrix.of fun a b : Fin Pl.n ↦
        vecMean P (R.w i (k' - 1 - q)) a * vecMean P (R.w i (k' - 1 - q)) b).trace =
        Pl.Qw.trace := by
      rw [R.vecMean_w]; simp [Matrix.trace]
    rw [integral_const_mul, ← secMomentMat_trace (R.memLp_w i (k' - 1 - q)),
      secMomentMat_apply, R.vecCov_w, htr0] at h1
    simpa only [normSqMat] using h1
  have hsum_range : ∑ q ∈ Finset.range (k' - t'), normSqMat (Pl.A ^ q) * Pl.Qw.trace ≤
      ∑ q ∈ Finset.range Pl.v, normSqMat (Pl.A ^ q) * Pl.Qw.trace :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdk'.le)
      fun _ _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        Pl.hQw.trace_nonneg
  calc ∫ ω, (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (∑ q ∈ Finset.range (k' - t'), Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P
      ≤ (Pl.v : ℝ) * ∑ q ∈ Finset.range (k' - t'),
          ∫ ω, (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ (Pl.A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P :=
        hmono
    _ ≤ (Pl.v : ℝ) * ∑ q ∈ Finset.range (k' - t'), normSqMat (Pl.A ^ q) * Pl.Qw.trace :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq_le) (Nat.cast_nonneg _)
    _ ≤ (Pl.v : ℝ) * ∑ q ∈ Finset.range Pl.v, normSqMat (Pl.A ^ q) * Pl.Qw.trace :=
        mul_le_mul_of_nonneg_left hsum_range (Nat.cast_nonneg _)
    _ ≤ Cw := by dsimp only [Cw]; linarith


/-- Squared Frobenius norm $\sum_{a, b} M_{ab}^2$ of a real square matrix. -/
def normSqMat {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  ∑ a : n, ∑ b : n, M a b ^ 2

@[simp]
lemma normSqMat_apply {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    normSqMat M = ∑ a : n, ∑ b : n, M a b ^ 2 := by
  unfold normSqMat; rfl

lemma normSqMat_nonneg {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    0 ≤ normSqMat M := by
  rw [normSqMat_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma waitComb_bound {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ)
    (M₁ M₂ : Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    {Xt Et Wt : Ω → Fin (net.plants i).n → ℝ}
    (hX_fac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable f ∧ ∀ ω, Xt ω = f (fun idx ↦ localShockFun R idx.1 ω))
    (hE_fac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable f ∧ ∀ ω, Et ω = f (fun idx ↦ localShockFun R idx.1 ω))
    (hW_fac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable f ∧ ∀ ω, Wt ω = f (fun idx ↦ localShockFun R idx.1 ω))
    (hX_L2 : ∀ j, MemLp (fun ω ↦ Xt ω j) 2 P)
    (hE_L2 : ∀ j, MemLp (fun ω ↦ Et ω j) 2 P)
    (hW_L2 : ∀ j, MemLp (fun ω ↦ Wt ω j) 2 P)
    {CM BX BE BW : ℝ} (hM₁ : normSqMat M₁ ≤ CM) (hM₂ : normSqMat M₂ ≤ CM)
    (hX_bd : ∫ ω, Xt ω ⬝ᵥ Xt ω ∂P ≤ BX)
    (hE_bd : ∫ ω, Et ω ⬝ᵥ Et ω ∂P ≤ BE)
    (hW_bd : ∫ ω, Wt ω ⬝ᵥ Wt ω ∂P ≤ BW) :
    let G ω := M₁ *ᵥ Xt ω + M₂ *ᵥ Et ω + Wt ω
    (∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable f ∧ ∀ ω, G ω ⬝ᵥ G ω = f (fun idx ↦ localShockFun R idx.1 ω)) ∧
    Integrable (fun ω ↦ G ω ⬝ᵥ G ω) P ∧
    ∫ ω, G ω ⬝ᵥ G ω ∂P ≤ 3 * CM * BX + 3 * CM * BE + 3 * BW := by
  intro G
  obtain ⟨f1, hf1, hf1_eq⟩ := hX_fac
  obtain ⟨f2, hf2, hf2_eq⟩ := hE_fac
  obtain ⟨f3, hf3, hf3_eq⟩ := hW_fac
  have hG_fac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable f ∧ ∀ ω, G ω ⬝ᵥ G ω = f (fun idx ↦ localShockFun R idx.1 ω) := by
    refine ⟨fun q ↦ (M₁ *ᵥ f1 q + M₂ *ᵥ f2 q + f3 q) ⬝ᵥ (M₁ *ᵥ f1 q + M₂ *ᵥ f2 q + f3 q),
      ?_, fun ω ↦ by simp only [G, hf1_eq ω, hf2_eq ω, hf3_eq ω]⟩
    have hm := ((measurable_mulVec M₁ hf1).add (measurable_mulVec M₂ hf2)).add hf3
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.mul ((measurable_pi_apply j).comp hm) ((measurable_pi_apply j).comp hm)
  have hG_L2 : ∀ j, MemLp (fun ω ↦ G ω j) 2 P := fun j ↦ by
    simp only [G, Pi.add_apply]
    exact ((memLp_mulVec _ hX_L2 j).add (memLp_mulVec _ hE_L2 j)).add (hW_L2 j)
  have hdot_int : ∀ {Z : Ω → Fin (net.plants i).n → ℝ},
      (∀ j, MemLp (fun ω ↦ Z ω j) 2 P) → Integrable (fun ω ↦ Z ω ⬝ᵥ Z ω) P := fun hZ ↦ by
    simp only [dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hZ j).integrable_mul (hZ j)
  have hG_int := hdot_int hG_L2
  have hX_int := hdot_int hX_L2
  have hE_int := hdot_int hE_L2
  have hW_int := hdot_int hW_L2
  have hpw_le : ∀ ω, G ω ⬝ᵥ G ω ≤
      (3 * normSqMat M₁) * (Xt ω ⬝ᵥ Xt ω) + (3 * normSqMat M₂) * (Et ω ⬝ᵥ Et ω) +
        3 * (Wt ω ⬝ᵥ Wt ω) := fun ω ↦ by
    calc G ω ⬝ᵥ G ω
        ≤ 3 * ((M₁ *ᵥ Xt ω) ⬝ᵥ (M₁ *ᵥ Xt ω)) + 3 * ((M₂ *ᵥ Et ω) ⬝ᵥ (M₂ *ᵥ Et ω)) +
            3 * (Wt ω ⬝ᵥ Wt ω) := dotProduct_add3_le _ _ _
      _ ≤ (3 * normSqMat M₁) * (Xt ω ⬝ᵥ Xt ω) + (3 * normSqMat M₂) * (Et ω ⬝ᵥ Et ω) +
            3 * (Wt ω ⬝ᵥ Wt ω) := by
          have hM1 : 3 * ((M₁ *ᵥ Xt ω) ⬝ᵥ (M₁ *ᵥ Xt ω)) ≤
              (3 * normSqMat M₁) * (Xt ω ⬝ᵥ Xt ω) := by
            rw [normSqMat, mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mulVec_dotProduct_le M₁ (Xt ω)) (by norm_num)
          have hM2 : 3 * ((M₂ *ᵥ Et ω) ⬝ᵥ (M₂ *ᵥ Et ω)) ≤
              (3 * normSqMat M₂) * (Et ω ⬝ᵥ Et ω) := by
            rw [normSqMat, mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mulVec_dotProduct_le M₂ (Et ω)) (by norm_num)
          exact add_le_add (add_le_add hM1 hM2) le_rfl
  have hsum_int : Integrable (fun ω ↦ (3 * normSqMat M₁) * (Xt ω ⬝ᵥ Xt ω) +
      (3 * normSqMat M₂) * (Et ω ⬝ᵥ Et ω) + 3 * (Wt ω ⬝ᵥ Wt ω)) P :=
    ((hX_int.const_mul (3 * normSqMat M₁)).add (hE_int.const_mul (3 * normSqMat M₂))).add
      (hW_int.const_mul 3)
  have hint_mono := integral_mono hG_int hsum_int hpw_le
  have hrhs_eq : ∫ ω, ((3 * normSqMat M₁) * (Xt ω ⬝ᵥ Xt ω) +
      (3 * normSqMat M₂) * (Et ω ⬝ᵥ Et ω) + 3 * (Wt ω ⬝ᵥ Wt ω)) ∂P =
      (3 * normSqMat M₁) * ∫ ω, Xt ω ⬝ᵥ Xt ω ∂P +
        (3 * normSqMat M₂) * ∫ ω, Et ω ⬝ᵥ Et ω ∂P + 3 * ∫ ω, Wt ω ⬝ᵥ Wt ω ∂P := by
    rw [integral_add
        (f := fun ω ↦ (3 * normSqMat M₁) * (Xt ω ⬝ᵥ Xt ω) + (3 * normSqMat M₂) * (Et ω ⬝ᵥ Et ω))
        (g := fun ω ↦ 3 * (Wt ω ⬝ᵥ Wt ω))
        ((hX_int.const_mul (3 * normSqMat M₁)).add (hE_int.const_mul (3 * normSqMat M₂)))
        (hW_int.const_mul 3),
      integral_add
        (f := fun ω ↦ (3 * normSqMat M₁) * (Xt ω ⬝ᵥ Xt ω))
        (g := fun ω ↦ (3 * normSqMat M₂) * (Et ω ⬝ᵥ Et ω))
        (hX_int.const_mul (3 * normSqMat M₁)) (hE_int.const_mul (3 * normSqMat M₂)),
      integral_const_mul (3 * normSqMat M₁), integral_const_mul (3 * normSqMat M₂),
      integral_const_mul 3]
  rw [hrhs_eq] at hint_mono
  have hCM : 0 ≤ CM := (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).trans hM₁
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hM₁ (by norm_num : (0 : ℝ) ≤ 3)) hX_bd
    (integral_nonneg fun _ ↦ dotProduct_self_star_nonneg _) (by positivity)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ (by norm_num : (0 : ℝ) ≤ 3)) hE_bd
    (integral_nonneg fun _ ↦ dotProduct_self_star_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hW_bd (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨hG_fac, hG_int, ?_⟩
  calc ∫ ω, G ω ⬝ᵥ G ω ∂P
      ≤ (3 * normSqMat M₁) * ∫ ω, Xt ω ⬝ᵥ Xt ω ∂P +
          (3 * normSqMat M₂) * ∫ ω, Et ω ⬝ᵥ Et ω ∂P + 3 * ∫ ω, Wt ω ⬝ᵥ Wt ω ∂P := hint_mono
    _ ≤ (3 * CM) * BX + (3 * CM) * BE + 3 * BW := add_le_add (add_le_add h1 h2) h3
    _ = 3 * CM * BX + 3 * CM * BE + 3 * BW := by ring

end Papers.arxiv_2109_12562
