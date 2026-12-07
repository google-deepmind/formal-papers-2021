module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2107_10492.Defs

/-!
# Bandit Quickest Changepoint Detection: Causal Detectors and Trajectory Measures

This module formalizes causal randomized sequential bandit changepoint detection algorithms,
the canonical infinite-horizon trajectory sample space `TrajSpace`, the history filtration
$(\mathcal{F}_t)$, stopping times $\tau$, excess detection delays $(\tau - \nu)^+$, action play
counts, and the trajectory probability measures $\mathbb{P}^{(\infty)}$ and
$\mathbb{P}^{(\nu, \theta)}$ of Gopalan, Saligrama, and Lakshminarayanan,
*Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`).

## Main declarations

- `Papers.arxiv_2107_10492.BanditChangeDetector`: causal randomized sequential bandit
  changepoint detection algorithm on general measurable spaces.
- `Papers.arxiv_2107_10492.trajFiltration`, `stoppedSteps`, `stoppingTime`, `excessDelay`,
  `playCount`, `postChangePlayCountFin`: causal history filtration, stopping time $\tau$, excess
  delay $(\tau - \nu)^+$, and action play counts.
- `Papers.arxiv_2107_10492.noChangeMeasure`, `changeMeasure`, `IsFalseAlarmAdmissible`:
  canonical trajectory probability measures $\mathbb{P}^{(\infty)}$, $\mathbb{P}^{(\nu, \theta)}$,
  and false-alarm constrained class $\mathcal{D}_{m, \alpha}$.
- `Papers.arxiv_2107_10492.indep_trajFiltration_armObsAt`,
  `map_stepHist_changeMeasure_eq_noChangeMeasure`,
  `changeMeasure_eq_noChangeMeasure_of_measurableSet`: causal independence and pre-change
  measure agreement on $\sigma(I_\eta)$.

## Source correspondence

- `bqcd_arxiv.tex:183-208`: discrete-time BQCD setup, trajectory measures
  $\mathbb{P}^{(\nu, \theta)}$ and $\mathbb{P}^{(\infty)}$, stopping time $\tau$, detection delay
  $(\tau - \nu)^+$, and admissible class $\mathcal{D}_{m, \alpha}$.
- `bqcd_arxiv.tex:830-835`: trajectory history $I_t$ and causal bandit algorithm specification.
- `bqcd_arxiv.tex:950`: identity $\mathbb{P}^{(\eta, \theta)}[E] = \mathbb{P}^{(\infty)}[E]$ for
  $E \in \sigma(I_\eta)$.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe u v

public section

/-! ### Causal bandit changepoint detectors and canonical trajectory probability space -/

/-- Causal history type `I_{n+1}` available to a bandit changepoint algorithm at the start of
decision round `n + 1`: the prefix of `(V_1, X_1), …, (V_n, X_n)` together with fresh round
randomness `V_{n+1}`. -/
abbrev StepHist (V X : Type*) (n : ℕ) : Type _ := (Fin n → V × X) × V

/-- Fiber family of independent primitive coordinates indexed by `ℕ ⊕ ℕ`:
`Sum.inl n` carries the round-`(n + 1)` internal randomness `V_{n+1} : V`, and `Sum.inr n`
carries the round-`(n + 1)` potential arm observation table `Y_{n+1} : A → X`. -/
@[expose]
def TrajCoord (V A X : Type u) (p : ℕ ⊕ ℕ) : Type u :=
  Sum.casesOn p (fun _ ↦ V) (fun _ ↦ A → X)

instance instMeasurableSpaceTrajCoord (V A X : Type u) [hV : MeasurableSpace V]
    [MeasurableSpace X] (p : ℕ ⊕ ℕ) : MeasurableSpace (TrajCoord V A X p) :=
  Sum.casesOn p (fun _ ↦ hV) (fun _ ↦ inferInstanceAs (MeasurableSpace (A → X)))

/-- Canonical infinite-horizon sample space storing independent internal randomness `V_{n+1}` at
`Sum.inl n` and arm observation vectors `Y_{n+1} : A → X` at `Sum.inr n`. -/
abbrev TrajSpace (V A X : Type u) : Type u := ∀ p : ℕ ⊕ ℕ, TrajCoord V A X p

/-- A causal randomized sequential bandit changepoint detection algorithm (`bqcd_arxiv.tex:184`,
`832-835`). At each round `n + 1`, the stopping decision `stopRule n` and sensing action
`actionRule n` are measurable functions of past observations and internal randomness. -/
@[ext]
structure BanditChangeDetector (V A X : Type u) [MeasurableSpace V] [MeasurableSpace A]
    [MeasurableSpace X] where
  /-- Probability law of the independent per-round internal randomness `V_{n+1}`. -/
  randLaw : Measure V
  /-- Internal randomness law is a probability measure. -/
  isProbabilityMeasure_randLaw : IsProbabilityMeasure randLaw := by infer_instance
  /-- Causal stopping indicator `U_{n+1} ∈ {false, true}` at the start of round `n + 1`. -/
  stopRule : (n : ℕ) → StepHist V X n → Bool
  /-- Measurability of the stopping rule at every round. -/
  measurable_stopRule : ∀ n, Measurable (stopRule n)
  /-- Causal sensing action rule `A_{n+1} ∈ A` played at round `n + 1` if continuing. -/
  actionRule : (n : ℕ) → StepHist V X n → A
  /-- Measurability of the sensing action rule at every round. -/
  measurable_actionRule : ∀ n, Measurable (actionRule n)

instance instIsProbabilityMeasureRandLaw {V A X : Type u} [MeasurableSpace V] [MeasurableSpace A]
    [MeasurableSpace X] (D : BanditChangeDetector V A X) :
    IsProbabilityMeasure D.randLaw :=
  D.isProbabilityMeasure_randLaw

/-- Measurability of evaluating a measurable action-indexed function family at a measurable
action selector on a countable measurable-singleton action space. -/
theorem measurable_eval_action {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {f : Ω → A → Y} {g : Ω → A} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ f ω (g ω)) := by
  intro s hs
  have h_eq : (fun ω ↦ f ω (g ω)) ⁻¹' s = ⋃ a : A, (g ⁻¹' {a}) ∩ ((fun ω ↦ f ω a) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨g ω, rfl, h⟩, fun ⟨a, ha, h⟩ ↦ ha.symm ▸ h⟩
  rw [h_eq]
  exact MeasurableSet.iUnion fun a ↦
    (hg (measurableSet_singleton a)).inter (((measurable_pi_apply a).comp hf) hs)

section PrimitiveCoords

variable {V A X : Type u}

/-- Internal randomness `V_{n+1}` at round `n + 1`. -/
def randAt (n : ℕ) (ω : TrajSpace V A X) : V := ω (Sum.inl n)

theorem randAt_def (n : ℕ) (ω : TrajSpace V A X) : randAt n ω = ω (Sum.inl n) := by
  rw [randAt]

/-- Potential arm observation vector `Y_{n+1} : A → X` at round `n + 1`. -/
def armObsAt (n : ℕ) (ω : TrajSpace V A X) : A → X := ω (Sum.inr n)

theorem armObsAt_def (n : ℕ) (ω : TrajSpace V A X) : armObsAt n ω = ω (Sum.inr n) := by
  rw [armObsAt]

end PrimitiveCoords

section TrajectoryDynamics

variable {Θ : Type v} {V A X : Type u} [MeasurableSpace V] [MeasurableSpace A] [MeasurableSpace X]

/-- Prefix sequence of realized pairs `((V_1, X_1), …, (V_n, X_n))` prior to round `n + 1`. -/
def pastPairs (D : BanditChangeDetector V A X) :
    (n : ℕ) → TrajSpace V A X → Fin n → V × X
  | 0, _ => Fin.elim0
  | n + 1, ω =>
      let prev := pastPairs D n ω
      let v := randAt n ω
      let a := D.actionRule n (prev, v)
      Fin.snoc prev (v, armObsAt n ω a)

@[simp]
theorem pastPairs_zero (D : BanditChangeDetector V A X) (ω : TrajSpace V A X) :
    pastPairs D 0 ω = Fin.elim0 := by
  rw [pastPairs]

theorem pastPairs_succ (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    pastPairs D (n + 1) ω =
      Fin.snoc (pastPairs D n ω)
        (randAt n ω, armObsAt n ω (D.actionRule n (pastPairs D n ω, randAt n ω))) := by
  rw [pastPairs]

/-- Realized history `I_{n+1}` at the start of round `n + 1`. -/
def stepHist (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) : StepHist V X n :=
  (pastPairs D n ω, randAt n ω)

theorem stepHist_def (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    stepHist D n ω = (pastPairs D n ω, randAt n ω) := by
  rw [stepHist]

@[simp]
theorem stepHist_fst (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    (stepHist D n ω).1 = pastPairs D n ω := by
  rw [stepHist]

@[simp]
theorem stepHist_snd (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    (stepHist D n ω).2 = randAt n ω := by
  rw [stepHist]

/-- Stopping decision `U_{n+1}` at the start of round `n + 1`. -/
def stopDecision (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) : Bool :=
  D.stopRule n (stepHist D n ω)

theorem stopDecision_def (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    stopDecision D n ω = D.stopRule n (stepHist D n ω) := by
  rw [stopDecision]

/-- Sensing action `A_{n+1}` selected at round `n + 1`. -/
def actionAt (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) : A :=
  D.actionRule n (stepHist D n ω)

theorem actionAt_def (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    actionAt D n ω = D.actionRule n (stepHist D n ω) := by
  rw [actionAt]

/-- Realized bandit observation `X_{n+1} = Y_{n+1}(A_{n+1})` obtained in round `n + 1`. -/
def obsAt (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) : X :=
  armObsAt n ω (actionAt D n ω)

theorem obsAt_def (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    obsAt D n ω = armObsAt n ω (actionAt D n ω) := by
  rw [obsAt]

@[simp]
theorem pastPairs_castSucc (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X)
    (i : Fin n) :
    pastPairs D (n + 1) ω (Fin.castSucc i) = pastPairs D n ω i := by
  simp [pastPairs_succ]

@[simp]
theorem pastPairs_last (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    pastPairs D (n + 1) ω (Fin.last n) = (randAt n ω, obsAt D n ω) := by
  simp [pastPairs_succ, obsAt, actionAt, stepHist]

/-- Forgetful projection from `StepHist V X (n + 1)` back to `StepHist V X n`. -/
def prevStepHist (n : ℕ) (h : StepHist V X (n + 1)) : StepHist V X n :=
  (Fin.init h.1, (h.1 (Fin.last n)).1)

@[simp]
theorem prevStepHist_stepHist (D : BanditChangeDetector V A X) (n : ℕ) (ω : TrajSpace V A X) :
    prevStepHist n (stepHist D (n + 1) ω) = stepHist D n ω := by
  ext i
  · simp [prevStepHist, stepHist, Fin.init]
  · simp [prevStepHist, stepHist, Fin.init]
  · simp [prevStepHist, stepHist]

theorem measurable_prevStepHist (n : ℕ) : Measurable (prevStepHist (V := V) (X := X) n) := by
  unfold prevStepHist
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Fin.castSucc i)).comp measurable_fst
  · exact measurable_fst.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)

omit [MeasurableSpace A] in
theorem measurable_randAt (n : ℕ) : Measurable (randAt (V := V) (A := A) (X := X) n) := by
  unfold randAt
  exact measurable_pi_apply (Sum.inl n)

omit [MeasurableSpace A] in
theorem measurable_armObsAt (n : ℕ) : Measurable (armObsAt (V := V) (A := A) (X := X) n) := by
  unfold armObsAt
  exact measurable_pi_apply (Sum.inr n)

theorem measurable_pastPairs [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable (pastPairs D n) := by
  induction n with
  | zero =>
      rw [funext (pastPairs_zero D)]
      exact measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
  | succ n ih =>
      refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i
      · simp only [pastPairs_last]
        refine Measurable.prodMk (measurable_randAt n) ?_
        unfold obsAt actionAt stepHist
        exact measurable_eval_action (measurable_armObsAt n)
          ((D.measurable_actionRule n).comp (ih.prodMk (measurable_randAt n)))
      · intro j
        have hj : (fun ω ↦ pastPairs D (n + 1) ω (Fin.castSucc j)) =
            (fun f : Fin n → V × X ↦ f j) ∘ pastPairs D n :=
          funext fun ω ↦ pastPairs_castSucc D n ω j
        rw [hj]
        exact (measurable_pi_apply j).comp ih

theorem measurable_stepHist [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable (stepHist D n) := by
  unfold stepHist
  exact (measurable_pastPairs D n).prodMk (measurable_randAt n)

theorem measurable_stopDecision [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable (stopDecision D n) := by
  unfold stopDecision
  exact (D.measurable_stopRule n).comp (measurable_stepHist D n)

theorem measurable_actionAt [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable (actionAt D n) := by
  unfold actionAt
  exact (D.measurable_actionRule n).comp (measurable_stepHist D n)

theorem measurable_obsAt [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable (obsAt D n) := by
  unfold obsAt
  exact measurable_eval_action (measurable_armObsAt n) (measurable_actionAt D n)

/-- Causal trajectory filtration $(\mathcal{G}_n)_{n \in \mathbb{N}}$ where
$\mathcal{G}_n = \sigma(I_{n+1})$ is generated by `stepHist D n`. -/
def trajFiltration [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) :
    Filtration ℕ (inferInstance : MeasurableSpace (TrajSpace V A X)) where
  seq n := MeasurableSpace.comap (stepHist D n) inferInstance
  mono' := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [← funext (prevStepHist_stepHist D n)]
    exact MeasurableSpace.comap_comp.symm.trans_le
      (MeasurableSpace.comap_mono (measurable_prevStepHist n).comap_le)
  le' n := (measurable_stepHist D n).comap_le

theorem trajFiltration_def [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    trajFiltration D n = MeasurableSpace.comap (stepHist D n) inferInstance := by
  rw [trajFiltration]

theorem measurable_stepHist_trajFiltration [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable[trajFiltration D n] (stepHist D n) := by
  rw [trajFiltration_def]
  exact comap_measurable (stepHist D n)

theorem measurable_randAt_trajFiltration [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable[trajFiltration D n] (randAt n) := by
  have h : randAt (A := A) n = Prod.snd ∘ stepHist D n := by
    ext ω; simp [stepHist]
  rw [h]
  exact measurable_snd.comp (measurable_stepHist_trajFiltration D n)

theorem measurable_stopDecision_trajFiltration [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable[trajFiltration D n] (stopDecision D n) := by
  unfold stopDecision
  exact (D.measurable_stopRule n).comp (measurable_stepHist_trajFiltration D n)

theorem measurable_actionAt_trajFiltration [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable[trajFiltration D n] (actionAt D n) := by
  unfold actionAt
  exact (D.measurable_actionRule n).comp (measurable_stepHist_trajFiltration D n)

theorem measurable_obsAt_trajFiltration_succ [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable[trajFiltration D (n + 1)] (obsAt D n) := by
  have h : obsAt D n = fun ω ↦ ((stepHist D (n + 1) ω).1 (Fin.last n)).2 := by
    ext ω; simp [stepHist]
  rw [h]
  exact measurable_snd.comp
    ((measurable_pi_apply (Fin.last n)).comp
      (measurable_fst.comp (measurable_stepHist_trajFiltration D (n + 1))))

/-! ### Stopping time, detection delay, and action play counts -/

/-- Number of completed sensing rounds $\tau - 1 \in \mathbb{N} \cup \{\infty\}$ prior to
stopping. -/
noncomputable def stoppedSteps (D : BanditChangeDetector V A X) (ω : TrajSpace V A X) :
    WithTop ℕ :=
  sInf ((WithTop.some : ℕ → WithTop ℕ) '' {n : ℕ | stopDecision D n ω = true})

theorem stoppedSteps_def (D : BanditChangeDetector V A X) (ω : TrajSpace V A X) :
    stoppedSteps D ω =
      sInf ((WithTop.some : ℕ → WithTop ℕ) '' {n : ℕ | stopDecision D n ω = true}) := by
  rw [stoppedSteps]

@[simp]
theorem stoppedSteps_le_coe_iff {D : BanditChangeDetector V A X} {ω : TrajSpace V A X} {n : ℕ} :
    stoppedSteps D ω ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, stopDecision D k ω = true := by
  rw [stoppedSteps]
  constructor
  · intro h
    have hne :
        ((WithTop.some : ℕ → WithTop ℕ) '' {k : ℕ | stopDecision D k ω = true}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty] at h
      exact absurd h (by simp)
    have hlt : sInf ((WithTop.some : ℕ → WithTop ℕ) '' {k : ℕ | stopDecision D k ω = true}) <
        ((n + 1 : ℕ) : WithTop ℕ) :=
      lt_of_le_of_lt h (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))
    obtain ⟨_, ⟨m, hm, rfl⟩, hmy⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨m, Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hmy), hm⟩
  · rintro ⟨k, hkn, hk⟩
    exact (csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hk)).trans
      (WithTop.coe_le_coe.mpr hkn)

@[simp]
theorem stoppedSteps_eq_top_iff {D : BanditChangeDetector V A X} {ω : TrajSpace V A X} :
    stoppedSteps D ω = ⊤ ↔ ∀ k : ℕ, stopDecision D k ω = false := by
  constructor
  · intro htop k
    cases hdec : stopDecision D k ω with
    | false => rfl
    | true =>
        have hle : stoppedSteps D ω ≤ (k : WithTop ℕ) :=
          stoppedSteps_le_coe_iff.mpr ⟨k, le_rfl, hdec⟩
        rw [htop] at hle
        exact absurd hle (by simp)
  · intro hfalse
    simp [stoppedSteps, hfalse]

theorem stopDecision_of_lt_stoppedSteps {D : BanditChangeDetector V A X} {ω : TrajSpace V A X}
    {k : ℕ} (hk : (k : WithTop ℕ) < stoppedSteps D ω) :
    stopDecision D k ω = false := by
  cases hdec : stopDecision D k ω with
  | false => rfl
  | true =>
      have hle : stoppedSteps D ω ≤ (k : WithTop ℕ) :=
        stoppedSteps_le_coe_iff.mpr ⟨k, le_rfl, hdec⟩
      exact absurd (lt_of_lt_of_le hk hle) (lt_irrefl _)

theorem isStoppingTime_stoppedSteps [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) :
    IsStoppingTime (trajFiltration D) (stoppedSteps D) := by
  intro n
  change MeasurableSet[trajFiltration D n] {ω | stoppedSteps D ω ≤ (n : WithTop ℕ)}
  have heq : {ω | stoppedSteps D ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.range (n + 1), {ω | stopDecision D k ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, stoppedSteps_le_coe_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (trajFiltration D).mono hkn _
    ((measurable_stopDecision_trajFiltration D k) (measurableSet_singleton true))

/-- Learner stopping round $\tau = \mathrm{stoppedSteps} + 1 \in \{1, 2, \ldots\} \cup \{\infty\}$
(`bqcd_arxiv.tex:187`, `826`). -/
noncomputable def stoppingTime (D : BanditChangeDetector V A X) (ω : TrajSpace V A X) :
    WithTop ℕ :=
  stoppedSteps D ω + 1

theorem stoppingTime_def (D : BanditChangeDetector V A X) (ω : TrajSpace V A X) :
    stoppingTime D ω = stoppedSteps D ω + 1 := by
  rw [stoppingTime]

theorem one_le_stoppingTime (D : BanditChangeDetector V A X) (ω : TrajSpace V A X) :
    (1 : WithTop ℕ) ≤ stoppingTime D ω := by
  rw [stoppingTime]
  exact le_add_self

@[simp]
theorem stoppingTime_eq_top_iff {D : BanditChangeDetector V A X} {ω : TrajSpace V A X} :
    stoppingTime D ω = ⊤ ↔ stoppedSteps D ω = ⊤ := by
  rw [stoppingTime]
  cases stoppedSteps D ω <;> simp

theorem stoppingTime_lt_coe_iff {D : BanditChangeDetector V A X} {ω : TrajSpace V A X} {m : ℕ} :
    stoppingTime D ω < (m : WithTop ℕ) ↔ ∃ k : ℕ, k + 1 < m ∧ stopDecision D k ω = true := by
  cases m with
  | zero => simp
  | succ m =>
      cases m with
      | zero =>
          constructor
          · intro h
            exact absurd ((one_le_stoppingTime D ω).trans_lt h) (lt_irrefl _)
          · rintro ⟨k, hk, _⟩; omega
      | succ m' =>
          have h1 : stoppingTime D ω < ((m' + 2 : ℕ) : WithTop ℕ) ↔
              stoppedSteps D ω ≤ (m' : WithTop ℕ) := by
            rw [stoppingTime]
            rcases eq_or_ne (stoppedSteps D ω) ⊤ with hs | hne
            · simp [hs]
            · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
              rw [← hs, ← WithTop.coe_one, ← WithTop.coe_add,
                Nat.cast_withTop, Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe]
              omega
          rw [h1, stoppedSteps_le_coe_iff]
          exact ⟨fun ⟨k, hk, hd⟩ ↦ ⟨k, by omega, hd⟩, fun ⟨k, hk, hd⟩ ↦ ⟨k, by omega, hd⟩⟩

theorem measurableSet_stoppingTime_lt [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (m : ℕ) :
    MeasurableSet {ω | stoppingTime D ω < (m : WithTop ℕ)} := by
  have heq : {ω | stoppingTime D ω < (m : WithTop ℕ)} =
      ⋃ k ∈ Finset.range (m - 1), {ω | stopDecision D k ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, stoppingTime_lt_coe_iff, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨k, hk, hd⟩ ↦ ⟨k, by omega, hd⟩, fun ⟨k, hk, hd⟩ ↦ ⟨k, by omega, hd⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    (measurable_stopDecision D k) (measurableSet_singleton true)

theorem measurableSet_coe_le_stoppingTime_trajFiltration
    [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) {ν : ℕ} (hν : 1 ≤ ν) :
    MeasurableSet[trajFiltration D (ν - 1)] {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω} := by
  rcases eq_or_lt_of_le hν with rfl | hgt
  · have huniv : {ω | ((1 : ℕ) : WithTop ℕ) ≤ stoppingTime D ω} = Set.univ :=
      Set.eq_univ_of_forall (one_le_stoppingTime D)
    rw [huniv]
    exact @MeasurableSet.univ _ (trajFiltration D 0)
  · have hcompl : {ω | (ν : WithTop ℕ) ≤ stoppingTime D ω} =
        {ω | stoppedSteps D ω ≤ ((ν - 2 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, stoppingTime_def]
      rcases eq_or_ne (stoppedSteps D ω) ⊤ with hs | hne
      · simp [hs]
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hs, ← WithTop.coe_one, ← WithTop.coe_add,
          Nat.cast_withTop, Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_le_coe]
        omega
    rw [hcompl]
    exact ((trajFiltration D).mono (by omega : ν - 2 ≤ ν - 1) _
      (isStoppingTime_stoppedSteps D (ν - 2))).compl

/-- Excess detection delay $(\tau - \nu)^+ \in \mathbb{N} \cup \{\infty\}$
(`bqcd_arxiv.tex:187`). -/
noncomputable def excessDelay (D : BanditChangeDetector V A X) (ν : ℕ)
    (ω : TrajSpace V A X) : WithTop ℕ :=
  stoppingTime D ω - (ν : WithTop ℕ)

theorem excessDelay_def (D : BanditChangeDetector V A X) (ν : ℕ) (ω : TrajSpace V A X) :
    excessDelay D ν ω = stoppingTime D ω - (ν : WithTop ℕ) := by
  rw [excessDelay]

@[simp]
theorem excessDelay_one (D : BanditChangeDetector V A X) (ω : TrajSpace V A X) :
    excessDelay D 1 ω = stoppedSteps D ω := by
  rw [excessDelay, stoppingTime]
  rcases eq_or_ne (stoppedSteps D ω) ⊤ with hs | hne
  · simp [hs]
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hs, ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_natCast 1, ← WithTop.coe_sub]
    simp

/-- Pre-round cumulative play count $N_t(a) = \sum_{s=1}^{t-1} \mathbf{1}\{A_s = a\}$ of sensing
action `a` before round `t`. -/
def playCount [DecidableEq A] (D : BanditChangeDetector V A X) (t : ℕ) (a : A)
    (ω : TrajSpace V A X) : ℕ :=
  ∑ n ∈ Finset.range (t - 1), if actionAt D n ω = a then 1 else 0

theorem playCount_def [DecidableEq A] (D : BanditChangeDetector V A X) (t : ℕ) (a : A)
    (ω : TrajSpace V A X) :
    playCount D t a ω = ∑ n ∈ Finset.range (t - 1), if actionAt D n ω = a then 1 else 0 := by
  rw [playCount]

/-- Post-change play count $\sum_{s=\eta}^{\tau-1} \mathbf{1}\{A_s = a\}$ of action `a` on
trajectories with finite stopping time (`bqcd_arxiv.tex:932`, `959-962`, `983`). -/
noncomputable def postChangePlayCountFin [DecidableEq A] (D : BanditChangeDetector V A X)
    (η : ℕ) (a : A) (ω : TrajSpace V A X) : ℕ :=
  ∑ n ∈ Finset.Ico (η - 1) (stoppedSteps D ω).untopA, if actionAt D n ω = a then 1 else 0

theorem postChangePlayCountFin_def [DecidableEq A] (D : BanditChangeDetector V A X)
    (η : ℕ) (a : A) (ω : TrajSpace V A X) :
    postChangePlayCountFin D η a ω =
      ∑ n ∈ Finset.Ico (η - 1) (stoppedSteps D ω).untopA,
        if actionAt D n ω = a then 1 else 0 := by
  rw [postChangePlayCountFin]

theorem sum_postChangePlayCountFin [Fintype A] [DecidableEq A]
    (D : BanditChangeDetector V A X) {η : ℕ} (hη : 1 ≤ η)
    {ω : TrajSpace V A X} (hfin : stoppedSteps D ω ≠ ⊤) :
    ∑ a : A, postChangePlayCountFin D η a ω = (excessDelay D η ω).untopA := by
  rw [excessDelay, stoppingTime]
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hfin
  simp only [postChangePlayCountFin, ← hT]
  rw [Finset.sum_comm]
  have h_one : ∀ n : ℕ, (∑ a : A, if actionAt D n ω = a then 1 else 0) = 1 := fun _ ↦ by
    simp
  simp only [h_one, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_natCast η, ← WithTop.coe_sub]
  change T - (η - 1) = T + 1 - η
  omega

/-! ### Trajectory probability measures $\mathbb{P}^{(\infty)}$ and $\mathbb{P}^{(\nu, \theta)}$ -/

/-- Primitive coordinate measure family for a round-indexed parameter sequence `θseq : ℕ → Θ`. -/
noncomputable def coordMeasureFamily [Fintype A] (Pobs : Θ → A → Measure X)
    (D : BanditChangeDetector V A X) (θseq : ℕ → Θ) :
    (p : ℕ ⊕ ℕ) → Measure (TrajCoord V A X p)
  | Sum.inl _ => D.randLaw
  | Sum.inr n => Measure.pi fun a : A ↦ Pobs (θseq n) a

instance instIsProbabilityMeasureCoordMeasureFamily [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (D : BanditChangeDetector V A X)
    (θseq : ℕ → Θ) (p : ℕ ⊕ ℕ) :
    IsProbabilityMeasure (coordMeasureFamily Pobs D θseq p) := by
  rcases p with _ | n
  · exact D.isProbabilityMeasure_randLaw
  · exact Measure.pi.instIsProbabilityMeasure (fun a : A ↦ Pobs (θseq n) a)

/-- Canonical no-change trajectory probability measure $\mathbb{P}^{(\infty)}$
(`bqcd_arxiv.tex:202`). -/
noncomputable def noChangeMeasure [Fintype A] (Pobs : Θ → A → Measure X) (θ₀ : Θ)
    (D : BanditChangeDetector V A X) : Measure (TrajSpace V A X) :=
  Measure.infinitePi (coordMeasureFamily Pobs D fun _ ↦ θ₀)

theorem noChangeMeasure_def [Fintype A] (Pobs : Θ → A → Measure X) (θ₀ : Θ)
    (D : BanditChangeDetector V A X) :
    noChangeMeasure Pobs θ₀ D =
      Measure.infinitePi (coordMeasureFamily Pobs D fun _ ↦ θ₀) := by
  rw [noChangeMeasure]

instance instIsProbabilityMeasureNoChangeMeasure [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) (D : BanditChangeDetector V A X) :
    IsProbabilityMeasure (noChangeMeasure Pobs θ₀ D) := by
  unfold noChangeMeasure; infer_instance

/-- Active environment parameter at step `n` (decision round `n + 1`) when change from `θ₀` to `θ`
occurs at round `ν`: `θ₀` for `n + 1 < ν` and `θ` for `n + 1 ≥ ν` (`bqcd_arxiv.tex:184`). -/
def changeParam (θ₀ : Θ) (ν : ℕ) (θ : Θ) (n : ℕ) : Θ :=
  if n + 1 < ν then θ₀ else θ

@[simp]
theorem changeParam_of_lt {θ₀ : Θ} {ν : ℕ} {θ : Θ} {n : ℕ} (h : n + 1 < ν) :
    changeParam θ₀ ν θ n = θ₀ := by
  simp [changeParam, h]

@[simp]
theorem changeParam_of_ge {θ₀ : Θ} {ν : ℕ} {θ : Θ} {n : ℕ} (h : ν ≤ n + 1) :
    changeParam θ₀ ν θ n = θ := by
  simp [changeParam, not_lt.mpr h]

theorem changeParam_one (θ₀ θ : Θ) (n : ℕ) : changeParam θ₀ 1 θ n = θ :=
  changeParam_of_ge (Nat.succ_pos n)

/-- Canonical post-change trajectory probability measure $\mathbb{P}^{(\nu, \theta)}$ when the
parameter switches from `θ₀` to `θ` at round `ν` (`bqcd_arxiv.tex:202`). -/
noncomputable def changeMeasure [Fintype A] (Pobs : Θ → A → Measure X) (θ₀ : Θ)
    (D : BanditChangeDetector V A X) (ν : ℕ) (θ : Θ) : Measure (TrajSpace V A X) :=
  Measure.infinitePi (coordMeasureFamily Pobs D (changeParam θ₀ ν θ))

theorem changeMeasure_def [Fintype A] (Pobs : Θ → A → Measure X) (θ₀ : Θ)
    (D : BanditChangeDetector V A X) (ν : ℕ) (θ : Θ) :
    changeMeasure Pobs θ₀ D ν θ =
      Measure.infinitePi (coordMeasureFamily Pobs D (changeParam θ₀ ν θ)) := by
  rw [changeMeasure]

instance instIsProbabilityMeasureChangeMeasure [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) (D : BanditChangeDetector V A X)
    (ν : ℕ) (θ : Θ) :
    IsProbabilityMeasure (changeMeasure Pobs θ₀ D ν θ) := by
  unfold changeMeasure; infer_instance

/-- False-alarm admissibility predicate $\mathcal{D}_{m, \alpha}$ (`bqcd_arxiv.tex:206-207`):
$\mathbb{P}^{(\infty)}[\tau < m] \leq \alpha$. -/
def IsFalseAlarmAdmissible [Fintype A] (Pobs : Θ → A → Measure X) (θ₀ : Θ)
    (D : BanditChangeDetector V A X) (m : ℕ) (α : ℝ) : Prop :=
  (noChangeMeasure Pobs θ₀ D).real {ω | stoppingTime D ω < (m : WithTop ℕ)} ≤ α

@[simp]
theorem isFalseAlarmAdmissible_iff [Fintype A] {Pobs : Θ → A → Measure X} {θ₀ : Θ}
    {D : BanditChangeDetector V A X} {m : ℕ} {α : ℝ} :
    IsFalseAlarmAdmissible Pobs θ₀ D m α ↔
      (noChangeMeasure Pobs θ₀ D).real {ω | stoppingTime D ω < (m : WithTop ℕ)} ≤ α := by
  rw [IsFalseAlarmAdmissible]

theorem iIndepFun_coord_infinitePi [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (D : BanditChangeDetector V A X) (θseq : ℕ → Θ) :
    iIndepFun (fun (p : ℕ ⊕ ℕ) (ω : TrajSpace V A X) ↦ ω p)
      (Measure.infinitePi (coordMeasureFamily Pobs D θseq)) :=
  iIndepFun_infinitePi fun _ ↦ measurable_id

theorem map_randAt_infinitePi [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (D : BanditChangeDetector V A X)
    (θseq : ℕ → Θ) (n : ℕ) :
    (Measure.infinitePi (coordMeasureFamily Pobs D θseq)).map (randAt n) = D.randLaw := by
  exact Measure.infinitePi_map_eval (coordMeasureFamily Pobs D θseq) (Sum.inl n)

theorem map_armObsAt_infinitePi [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (D : BanditChangeDetector V A X)
    (θseq : ℕ → Θ) (n : ℕ) :
    (Measure.infinitePi (coordMeasureFamily Pobs D θseq)).map (armObsAt n) =
      Measure.pi fun a : A ↦ Pobs (θseq n) a := by
  exact Measure.infinitePi_map_eval (coordMeasureFamily Pobs D θseq) (Sum.inr n)

theorem map_armObsAt_eval_infinitePi [Fintype A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (D : BanditChangeDetector V A X)
    (θseq : ℕ → Θ) (n : ℕ) (a : A) :
    (Measure.infinitePi (coordMeasureFamily Pobs D θseq)).map (fun ω ↦ armObsAt n ω a) =
      Pobs (θseq n) a := by
  have h1 : (fun ω : TrajSpace V A X ↦ armObsAt n ω a) = (fun y : A → X ↦ y a) ∘ armObsAt n := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply a) (measurable_armObsAt n),
    map_armObsAt_infinitePi]
  simpa using (MeasureTheory.measurePreserving_eval (fun b : A ↦ Pobs (θseq n) b) a).map_eq

/-- Finite set of primitive coordinates determining `stepHist D n`. -/
def histCoordFinset (n : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.range (n + 1)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.range n).map ⟨Sum.inr, Sum.inr_injective⟩

theorem notMem_histCoordFinset_inr (n : ℕ) : Sum.inr n ∉ histCoordFinset n := by
  simp [histCoordFinset]

private theorem histCoordFinset_subset_succ {n : ℕ} {p : ℕ ⊕ ℕ} (hp : p ∈ histCoordFinset n) :
    p ∈ histCoordFinset (n + 1) := by
  simp only [histCoordFinset] at hp ⊢
  rcases Finset.mem_union.mp hp with hl | hr
  · exact Finset.mem_union_left _ (by
      rcases Finset.mem_map.mp hl with ⟨k, hk, rfl⟩
      exact Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), rfl⟩)
  · exact Finset.mem_union_right _ (by
      rcases Finset.mem_map.mp hr with ⟨k, hk, rfl⟩
      exact Finset.mem_map.mpr ⟨k, Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), rfl⟩)

/-- Reconstruction of `stepHist D n` from the restriction of `ω` to `histCoordFinset n`. -/
def stepHistOfRestrict (D : BanditChangeDetector V A X) :
    (n : ℕ) → (∀ p : histCoordFinset n, TrajCoord V A X p) → StepHist V X n
  | 0, z =>
      (Fin.elim0, z ⟨Sum.inl 0, by simp [histCoordFinset]⟩)
  | n + 1, z =>
      let prev := stepHistOfRestrict D n (fun p ↦ z ⟨p.1, histCoordFinset_subset_succ p.2⟩)
      let a := D.actionRule n prev
      let vn : V := z ⟨Sum.inl n, by simp [histCoordFinset]⟩
      let yn : A → X := z ⟨Sum.inr n, by simp [histCoordFinset]⟩
      let vn1 : V := z ⟨Sum.inl (n + 1), by simp [histCoordFinset]⟩
      (Fin.snoc prev.1 (vn, yn a), vn1)

theorem stepHistOfRestrict_restrict (D : BanditChangeDetector V A X) (n : ℕ)
    (ω : TrajSpace V A X) :
    stepHistOfRestrict D n ((histCoordFinset n).restrict ω) = stepHist D n ω := by
  induction n with
  | zero =>
      ext i
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · rfl
  | succ n ih =>
      dsimp only [stepHistOfRestrict]
      have hprev : (fun p : histCoordFinset n ↦
          (histCoordFinset (n + 1)).restrict ω ⟨p.1, histCoordFinset_subset_succ p.2⟩) =
          (histCoordFinset n).restrict ω := rfl
      rw [hprev, ih]
      rfl

theorem measurable_stepHistOfRestrict [Countable A] [MeasurableSingletonClass A]
    (D : BanditChangeDetector V A X) (n : ℕ) :
    Measurable (stepHistOfRestrict D n) := by
  induction n with
  | zero =>
      dsimp only [stepHistOfRestrict]
      exact (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i).prodMk
        (measurable_pi_apply (⟨Sum.inl 0, by simp [histCoordFinset]⟩ : histCoordFinset 0))
  | succ n ih =>
      dsimp only [stepHistOfRestrict]
      have h_res : Measurable (fun (z : ∀ p : histCoordFinset (n + 1), TrajCoord V A X p)
          (p : histCoordFinset n) ↦ z ⟨p.1, histCoordFinset_subset_succ p.2⟩) :=
        measurable_pi_iff.mpr fun p ↦
          measurable_pi_apply (⟨p.1, histCoordFinset_subset_succ p.2⟩ : histCoordFinset (n + 1))
      have h_prev := ih.comp h_res
      refine Measurable.prodMk ?_
        (measurable_pi_apply
          (⟨Sum.inl (n + 1), by simp [histCoordFinset]⟩ : histCoordFinset (n + 1)))
      refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        refine Measurable.prodMk
          (measurable_pi_apply
            (⟨Sum.inl n, by simp [histCoordFinset]⟩ : histCoordFinset (n + 1))) ?_
        exact measurable_eval_action
          (measurable_pi_apply
            (⟨Sum.inr n, by simp [histCoordFinset]⟩ : histCoordFinset (n + 1)))
          ((D.measurable_actionRule n).comp h_prev)
      · intro j
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp (measurable_fst.comp h_prev)

/-- Independence of the causal filtration `trajFiltration D n` from the current round's potential
arm observation table `armObsAt n`. -/
theorem indep_trajFiltration_armObsAt [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (D : BanditChangeDetector V A X) (θseq : ℕ → Θ) (n : ℕ) :
    Indep (trajFiltration D n)
      (MeasurableSpace.comap (armObsAt (V := V) (A := A) (X := X) n) inferInstance)
      (Measure.infinitePi (coordMeasureFamily Pobs D θseq)) := by
  have hind := (iIndepFun_coord_infinitePi Pobs D θseq).indepFun_finset
    (histCoordFinset n) {Sum.inr n}
    (Finset.disjoint_singleton_right.mpr (notMem_histCoordFinset_inr n))
    (fun p ↦ measurable_pi_apply p)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · refine Measurable.comap_le ?_
    have heq : armObsAt (V := V) (A := A) (X := X) n =
        (fun g : ∀ p : ({Sum.inr n} : Finset (ℕ ⊕ ℕ)), TrajCoord V A X p ↦
          g ⟨Sum.inr n, Finset.mem_singleton_self _⟩) ∘
        (fun (ω : TrajSpace V A X) (p : ({Sum.inr n} : Finset (ℕ ⊕ ℕ))) ↦ ω p.1) := rfl
    rw [heq]
    exact (measurable_pi_apply
      (⟨Sum.inr n, Finset.mem_singleton_self _⟩ : ({Sum.inr n} : Finset (ℕ ⊕ ℕ)))).comp
      (comap_measurable _)
  · rw [trajFiltration_def]
    have hcomp : stepHist D n = stepHistOfRestrict D n ∘ (histCoordFinset n).restrict :=
      (funext (stepHistOfRestrict_restrict D n)).symm
    rw [hcomp]
    exact Measurable.comap_le
      ((measurable_stepHistOfRestrict D n).comp (comap_measurable _))

/-- Before the changepoint round `η ≥ 1`, $\mathbb{P}^{(\eta, \theta)}$ and $\mathbb{P}^{(\infty)}$
induce identical distributions on `stepHist D (η - 1)` (`I_η`). -/
theorem map_stepHist_changeMeasure_eq_noChangeMeasure [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {η : ℕ} (hη : 1 ≤ η) (θ : Θ) :
    (changeMeasure Pobs θ₀ D η θ).map (stepHist D (η - 1)) =
      (noChangeMeasure Pobs θ₀ D).map (stepHist D (η - 1)) := by
  have hcomp : stepHist D (η - 1) =
      stepHistOfRestrict D (η - 1) ∘ (histCoordFinset (η - 1)).restrict :=
    (funext (stepHistOfRestrict_restrict D (η - 1))).symm
  rw [hcomp, ← Measure.map_map (measurable_stepHistOfRestrict D (η - 1))
      (Finset.measurable_restrict _),
    ← Measure.map_map (measurable_stepHistOfRestrict D (η - 1))
      (Finset.measurable_restrict _)]
  congr 1
  rw [changeMeasure_def, noChangeMeasure_def,
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  congr 1
  ext ⟨p, hp⟩
  rcases p with k | k
  · rfl
  · simp only [histCoordFinset, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      reduceCtorEq, and_false, exists_false, false_or, Finset.mem_range] at hp
    rcases hp with ⟨j, hj, hjk⟩
    cases Sum.inr_injective hjk
    have hlt : k + 1 < η := by omega
    dsimp [coordMeasureFamily]
    rw [changeParam_of_lt hlt]

/-- Agreement of $\mathbb{P}^{(\eta, \theta)}$ and $\mathbb{P}^{(\infty)}$ on every event
$E \in \sigma(I_\eta)$ (`bqcd_arxiv.tex:950`). -/
theorem changeMeasure_eq_noChangeMeasure_of_measurableSet [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (θ₀ : Θ) (D : BanditChangeDetector V A X) {η : ℕ} (hη : 1 ≤ η) (θ : Θ)
    {E : Set (TrajSpace V A X)} (hE : MeasurableSet[trajFiltration D (η - 1)] E) :
    changeMeasure Pobs θ₀ D η θ E = noChangeMeasure Pobs θ₀ D E := by
  rcases hE with ⟨S, hS, rfl⟩
  rw [← Measure.map_apply (measurable_stepHist D (η - 1)) hS,
    map_stepHist_changeMeasure_eq_noChangeMeasure Pobs θ₀ D hη θ,
    Measure.map_apply (measurable_stepHist D (η - 1)) hS]

end TrajectoryDynamics

end

end Papers.arxiv_2107_10492
