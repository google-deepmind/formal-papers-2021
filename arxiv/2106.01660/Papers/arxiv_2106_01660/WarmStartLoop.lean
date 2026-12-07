module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01660.Defs
public import Papers.arxiv_2106_01660.SphericalMoments
public import Papers.arxiv_2106_01660.WarmStart
public import Papers.arxiv_2106_01660.WarmStartSubspace

/-!
# Bandit Phase Retrieval: Warm-Start Loop Transition and Environment Stopping Time

This module formalizes the warm-start transition operator, Borel measurability invariants,
environment execution sequence, stopping time `warmStoppingTime`, output action
`warmOutputAction`, and noise-prefix locality lemmas for Algorithm 1 (``) in
Section 5 of *Bandit Phase Retrieval* (`arXiv:2106.01660v2`) under standard Lean axioms.

## Main declarations

- `warmObsStep`, `IsMeasurableWarmLoop`: single-trial transition map over `(round, E, halted)`
  triples and inductive Borel measurability invariant.
- `warmEnvBlockAvg`, `warmEnvStateAt`, `warmStoppingTime`, `warmOutputAction`: environment
  execution trajectory, warm-start stopping round $T \le n$, and output unit vector
  $\widehat{A}_w \in \mathbb{S}^{d-1}_1$.
- `warmStoppingTime_le`, `warmOutputAction_mem_euclideanSphere`,
  `measurable_warmStoppingTime`, `measurable_warmOutputAction`,
  `warmStoppingTime_eq_iff_agree_lt`: bounds, measurability, and prefix locality.

## Source correspondence

- `rank-1.tex`, Section 5 (``, ``,
  lines 434–606).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Warm-Start Loop Predicates and Single-Trial Transition -/

/-- Bounds-checked seed vector lookup returning `ζ₁ ⟨k, hk⟩` when $k < n$ and `0` otherwise. -/
def safeSeedAt {d n : ℕ} (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  if hk : k < n then ζ₁ ⟨k, hk⟩ else 0

/-- Definitional equality for `safeSeedAt`. -/
lemma safeSeedAt_def {d n : ℕ} (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    safeSeedAt ζ₁ k = if hk : k < n then ζ₁ ⟨k, hk⟩ else 0 := rfl

/-- Evaluation of `safeSeedAt` when $k < n$. -/
lemma safeSeedAt_of_lt {d n : ℕ} (ζ₁ : Fin n → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < n) :
    safeSeedAt ζ₁ k = ζ₁ ⟨k, hk⟩ := by
  simp [safeSeedAt, hk]

/-- Measurability helper for random index selection into a sequence of measurable maps. -/
lemma measurable_of_nat_index {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {a : Ω → ℕ} (ha : Measurable a) {f : ℕ → Ω → E} (hf : ∀ m : ℕ, Measurable (f m)) :
    Measurable (fun ω ↦ f (a ω) ω) := by
  intro U hU
  have h_eq : (fun ω ↦ f (a ω) ω) ⁻¹' U = ⋃ m : ℕ, (a ⁻¹' {m}) ∩ (f m ⁻¹' U) := by
    ext ω; simp
  rw [h_eq]
  exact MeasurableSet.iUnion fun m ↦ (ha (MeasurableSet.singleton m)).inter (hf m hU)

/-- Measurability of `ω ↦ safeSeedAt (ζ₁ ω) (k ω)`. -/
lemma measurable_safeSeedAt {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {ζ₁ : Ω → Fin n → EuclideanSpace ℝ (Fin d)} (hζ : Measurable ζ₁)
    {k : Ω → ℕ} (hk : Measurable k) :
    Measurable (fun ω ↦ safeSeedAt (ζ₁ ω) (k ω)) := by
  let F : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ safeSeedAt (ζ₁ ω) m
  change Measurable (fun ω ↦ F (k ω) ω)
  refine measurable_of_nat_index hk fun m ↦ ?_
  by_cases hm : m < n
  · have h_eq : F m = fun ω ↦ ζ₁ ω ⟨m, hm⟩ := by
      funext ω; exact safeSeedAt_of_lt (ζ₁ ω) hm
    rw [h_eq]
    exact (measurable_pi_apply ⟨m, hm⟩).comp hζ
  · have h_eq : F m = fun _ ↦ 0 := by
      funext ω; simp [F, safeSeedAt_def, hm]
    rw [h_eq]
    exact measurable_const

/-- Pre-trial halting condition on a loop triple `(round, E, halted)`. -/
def isWarmPreHalted (r : ℝ) (d n : ℕ) (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) : Prop :=
  st.2.2 = true ∨ r ≤ 0 ∨ d = 0 ∨ n ≤ st.1 ∨ d ≤ st.2.1.length ∨
    r ^ 2 / 16 ≤ warmListNormSqSum st.2.1

/-- Logical equivalence for `isWarmPreHalted`. -/
lemma isWarmPreHalted_iff (r : ℝ) (d n : ℕ)
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) :
    isWarmPreHalted r d n st ↔
      st.2.2 = true ∨ r ≤ 0 ∨ d = 0 ∨ n ≤ st.1 ∨ d ≤ st.2.1.length ∨
        r ^ 2 / 16 ≤ warmListNormSqSum st.2.1 :=
  Iff.rfl

/-- Projected coefficient $c$ used when deciding acceptance of a trial vector $v$. -/
noncomputable def warmObsCoeff {d : ℕ} (k : ℕ) (u v : EuclideanSpace ℝ (Fin d))
    (X_avg : Fin 3 → ℝ) : ℝ :=
  if k = 0 then Real.sqrt (X_avg 0) else ⟪v, warmSubspaceEstimator u v X_avg⟫_ℝ

/-- Definitional equality for `warmObsCoeff`. -/
lemma warmObsCoeff_def {d : ℕ} (k : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    warmObsCoeff k u v X_avg =
      if k = 0 then Real.sqrt (X_avg 0) else ⟪v, warmSubspaceEstimator u v X_avg⟫_ℝ := rfl

/-- Acceptance predicate on candidate unit direction $v$ and projected coefficient $c$. -/
def isWarmAccepted (r : ℝ) (d : ℕ) {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) : Prop :=
  1 / 2 ≤ ‖v‖ ∧ warmEffTau r d ^ 2 ≤ c ^ 2

/-- Logical equivalence for `isWarmAccepted`. -/
lemma isWarmAccepted_iff (r : ℝ) (d : ℕ) {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    isWarmAccepted r d v c ↔ 1 / 2 ≤ ‖v‖ ∧ warmEffTau r d ^ 2 ≤ c ^ 2 := Iff.rfl

/-- Post-acceptance halting condition on the updated list $E'$ and round $t'$. -/
def isWarmPostHalted (r : ℝ) (d n : ℕ) (E' : List (EuclideanSpace ℝ (Fin d))) (t' : ℕ) : Prop :=
  r ^ 2 / 16 ≤ warmListNormSqSum E' ∨ d ≤ E'.length ∨ n ≤ t'

/-- Logical equivalence for `isWarmPostHalted`. -/
lemma isWarmPostHalted_iff (r : ℝ) (d n : ℕ) (E' : List (EuclideanSpace ℝ (Fin d))) (t' : ℕ) :
    isWarmPostHalted r d n E' t' ↔
      r ^ 2 / 16 ≤ warmListNormSqSum E' ∨ d ≤ E'.length ∨ n ≤ t' := Iff.rfl

/-- Single-trial state transition mapping `(round, E, halted)` to its successor triple given
Gaussian sample $z$ and empirical block-average triple $X_{\mathrm{avg}}$. -/
noncomputable def warmObsStep (r : ℝ) (d n : ℕ)
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool := by
  classical
  let k := st.2.1.length
  let B := warmStageBatchLen r d n k
  exact if isWarmPreHalted r d n st then (st.1, st.2.1, true)
  else if n < st.1 + B then (n, st.2.1, true)
  else
    let v := warmSampleDir st.2.1 z
    let u := warmListNormalizedVec st.2.1
    let c := warmObsCoeff k u v X_avg
    if isWarmAccepted r d v c then
      let E' := (c • v) :: st.2.1
      (st.1 + B, E', decide (isWarmPostHalted r d n E' (st.1 + B)))
    else (st.1 + B, st.2.1, decide (n ≤ st.1 + B))

/-- Equation lemma for `warmObsStep` when pre-halted. -/
lemma warmObsStep_of_pre {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hpre : isWarmPreHalted r d n st) (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    warmObsStep r d n st z X_avg = (st.1, st.2.1, true) := by
  classical
  unfold warmObsStep
  dsimp only
  simp only [hpre, ↓reduceIte]

/-- Equation lemma for `warmObsStep` when not pre-halted and the stage overflows horizon $n$. -/
lemma warmObsStep_of_over {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hpre : ¬ isWarmPreHalted r d n st)
    (hover : n < st.1 + warmStageBatchLen r d n st.2.1.length)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    warmObsStep r d n st z X_avg = (n, st.2.1, true) := by
  classical
  unfold warmObsStep
  dsimp only
  simp only [hpre, hover, ↓reduceIte]

/-- Round advance equality under `warmObsStep` when not pre-halted and fitting within horizon $n$.
-/
lemma warmObsStep_of_fit_round {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hpre : ¬ isWarmPreHalted r d n st)
    (hfit : st.1 + warmStageBatchLen r d n st.2.1.length ≤ n)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    (warmObsStep r d n st z X_avg).1 = st.1 + warmStageBatchLen r d n st.2.1.length := by
  classical
  unfold warmObsStep
  dsimp only
  simp only [hpre, not_lt.mpr hfit, ↓reduceIte]
  split_ifs <;> rfl

/-- Acceptance outcome characterization under `warmObsStep` when fitting within horizon $n$. -/
lemma warmObsStep_of_acc {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hpre : ¬ isWarmPreHalted r d n st)
    (hfit : st.1 + warmStageBatchLen r d n st.2.1.length ≤ n)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ)
    (hacc : isWarmAccepted r d (warmSampleDir st.2.1 z)
      (warmObsCoeff st.2.1.length (warmListNormalizedVec st.2.1)
        (warmSampleDir st.2.1 z) X_avg)) :
    let B := warmStageBatchLen r d n st.2.1.length
    let v := warmSampleDir st.2.1 z
    let c := warmObsCoeff st.2.1.length (warmListNormalizedVec st.2.1) v X_avg
    let E' := (c • v) :: st.2.1
    (warmObsStep r d n st z X_avg).1 = st.1 + B ∧
      (warmObsStep r d n st z X_avg).2.1 = E' ∧
      ((warmObsStep r d n st z X_avg).2.2 = true ↔ isWarmPostHalted r d n E' (st.1 + B)) := by
  classical
  unfold warmObsStep
  dsimp only
  simp only [hpre, not_lt.mpr hfit, hacc, ↓reduceIte, decide_eq_true_eq, and_self]

/-- Rejection equation for `warmObsStep` when fitting within horizon $n$. -/
lemma warmObsStep_of_rej {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hpre : ¬ isWarmPreHalted r d n st)
    (hfit : st.1 + warmStageBatchLen r d n st.2.1.length ≤ n)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ)
    (hrej : ¬ isWarmAccepted r d (warmSampleDir st.2.1 z)
      (warmObsCoeff st.2.1.length (warmListNormalizedVec st.2.1)
        (warmSampleDir st.2.1 z) X_avg)) :
    let B := warmStageBatchLen r d n st.2.1.length
    warmObsStep r d n st z X_avg = (st.1 + B, st.2.1, decide (n ≤ st.1 + B)) := by
  classical
  unfold warmObsStep
  dsimp only
  simp only [hpre, not_lt.mpr hfit, hrej, ↓reduceIte]

/-- Congruence of `warmObsStep` with respect to block-average inputs. -/
lemma warmObsStep_congr_blockAvg (r : ℝ) (d n : ℕ)
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) {X₁ X₂ : Fin 3 → ℝ}
    (h0 : st.2.1.length = 0 → X₁ 0 = X₂ 0) (hpos : 0 < st.2.1.length → X₁ = X₂) :
    warmObsStep r d n st z X₁ = warmObsStep r d n st z X₂ := by
  classical
  have hc : warmObsCoeff st.2.1.length (warmListNormalizedVec st.2.1) (warmSampleDir st.2.1 z) X₁ =
      warmObsCoeff st.2.1.length (warmListNormalizedVec st.2.1) (warmSampleDir st.2.1 z) X₂ := by
    by_cases hk : st.2.1.length = 0
    · simp only [warmObsCoeff, hk, ↓reduceIte, h0 hk]
    · simp only [warmObsCoeff, hk, ↓reduceIte, hpos (Nat.pos_of_ne_zero hk)]
  unfold warmObsStep
  dsimp only
  rw [hc]

/-- Round index stays bounded by $n$ under `warmObsStep`. -/
lemma warmObsStep_round_le {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool} (hst : st.1 ≤ n)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    (warmObsStep r d n st z X_avg).1 ≤ n := by
  classical
  unfold warmObsStep
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- Round index under `warmObsStep` never exceeds `max st.1 (st.1 + B)`. -/
lemma warmObsStep_round_le_max {r : ℝ} {d n : ℕ}
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    (warmObsStep r d n st z X_avg).1 ≤
      max st.1 (st.1 + warmStageBatchLen r d n st.2.1.length) := by
  classical
  unfold warmObsStep
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- Monotonicity and step-size bound under `warmObsStep`. -/
lemma warmObsStep_mono {r : ℝ} {d n : ℕ}
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    (st.1 ≤ (warmObsStep r d n st z X_avg).1) ∧
      (st.2.1.length ≤ (warmObsStep r d n st z X_avg).2.1.length) ∧
      (st.2.2 = true → (warmObsStep r d n st z X_avg).2.2 = true) ∧
      ((warmObsStep r d n st z X_avg).1 - st.1 ≤
        if st.2.2 = false ∧ st.2.1.length < d then
          warmStageBatchLen r d n st.2.1.length else 0) := by
  classical
  unfold warmObsStep isWarmPreHalted
  dsimp only
  split_ifs <;> dsimp only [List.length_cons] at * <;> cases h : st.2.2 <;> simp_all
  omega

/-- Consequences when the output of `warmObsStep` has `halted = false`. -/
lemma warmObsStep_not_halted {r : ℝ} {d n : ℕ} (hn : 1 ≤ n)
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ)
    (h : (warmObsStep r d n st z X_avg).2.2 = false) :
    st.2.2 = false ∧ 0 < r ∧ 0 < d ∧
      st.1 < (warmObsStep r d n st z X_avg).1 ∧
      (warmObsStep r d n st z X_avg).1 < n ∧
      (warmObsStep r d n st z X_avg).2.1.length < d ∧
      warmListNormSqSum (warmObsStep r d n st z X_avg).2.1 < r ^ 2 / 16 := by
  classical
  unfold warmObsStep at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hpre hover hacc <;> dsimp only at h ⊢
  · replace h := of_decide_eq_false h
    unfold isWarmPostHalted at h
    push Not at h
    unfold isWarmPreHalted at hpre
    push Not at hpre
    have := warmStageBatchLen_pos hpre.2.1 (Nat.pos_of_ne_zero hpre.2.2.1) hn st.2.1.length
    exact ⟨Bool.eq_false_iff.mpr hpre.1, hpre.2.1, Nat.pos_of_ne_zero hpre.2.2.1,
      by omega, h.2.2, h.2.1, h.1⟩
  · replace h := of_decide_eq_false h
    push Not at h
    unfold isWarmPreHalted at hpre
    push Not at hpre
    have := warmStageBatchLen_pos hpre.2.1 (Nat.pos_of_ne_zero hpre.2.2.1) hn st.2.1.length
    exact ⟨Bool.eq_false_iff.mpr hpre.1, hpre.2.1, Nat.pos_of_ne_zero hpre.2.2.1,
      by omega, h, hpre.2.2.2.2.1, hpre.2.2.2.2.2⟩

/-- Preservation of `IsWarmOrthoList` under `warmObsStep`. -/
lemma warmObsStep_ortho {r : ℝ} {d n : ℕ}
    {st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hE : IsWarmOrthoList (warmEffTau r d) st.2.1)
    (z : EuclideanSpace ℝ (Fin d)) (X_avg : Fin 3 → ℝ) :
    IsWarmOrthoList (warmEffTau r d) (warmObsStep r d n st z X_avg).2.1 := by
  classical
  unfold warmObsStep
  dsimp only
  split_ifs with hpre hover hacc
  · exact hE
  · exact hE
  · dsimp only
    unfold isWarmPreHalted at hpre
    push Not at hpre
    have hτ : 0 < warmEffTau r d := warmEffTau_pos hpre.2.1 (Nat.pos_of_ne_zero hpre.2.2.1)
    have hv_norm : ‖warmSampleDir st.2.1 z‖ = 1 :=
      mem_euclideanSphere_iff.mp (norm_sphereProj_eq_one_of_half_le hacc.1)
    let c := warmObsCoeff st.2.1.length (warmListNormalizedVec st.2.1)
      (warmSampleDir st.2.1 z) X_avg
    have hw_ge : warmEffTau r d ^ 2 ≤ ‖c • warmSampleDir st.2.1 z‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
      exact hacc.2
    have hw_ne : c • warmSampleDir st.2.1 z ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hw_ge
      linarith [sq_pos_of_pos hτ]
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, hE.2.2⟩⟩
    · rcases List.mem_cons.mp hw with rfl | hwE <;> [exact hw_ge; exact hE.1 w hwE]
    · rcases List.mem_cons.mp hw with rfl | hwE <;> [exact hw_ne; exact hE.2.1 w hwE]
    · rw [real_inner_smul_left, real_inner_comm, hE.inner_warmSampleDir_eq_zero z hw, mul_zero]
  · exact hE

/-! ### 2. Inductive Measurability Predicate for Warm-Start Loop Triples -/

/-- Measurability invariant on a random triple
`st : Ω → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool`. -/
def IsMeasurableWarmLoop {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (st : Ω → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) : Prop :=
  Measurable (fun ω ↦ (st ω).1) ∧
  Measurable (fun ω ↦ (st ω).2.1.length) ∧
  Measurable (fun ω ↦ (st ω).2.2) ∧
  Measurable (fun ω ↦ (st ω).2.1.sum) ∧
  Measurable (fun ω ↦ warmListNormSqSum (st ω).2.1) ∧
  ∀ g : Ω → EuclideanSpace ℝ (Fin d), Measurable g →
    Measurable (fun ω ↦ gramSchmidtProj (st ω).2.1 (g ω))

/-- Base measurability for a constant loop triple `(round₀, [], halted₀)`. -/
lemma isMeasurableWarmLoop_const_nil {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (round₀ : ℕ) (halted₀ : Bool) :
    IsMeasurableWarmLoop (fun _ : Ω ↦ (round₀, ([] : List (EuclideanSpace ℝ (Fin d))), halted₀)) :=
  ⟨measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
    fun g hg ↦ by simpa [gramSchmidtProj_nil] using hg⟩

/-- Measurability of a pointwise `if` over two measurable loop triples. -/
lemma IsMeasurableWarmLoop.ite {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {S : Set Ω} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {st₁ st₂ : Ω → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (h₁ : IsMeasurableWarmLoop st₁) (h₂ : IsMeasurableWarmLoop st₂) :
    IsMeasurableWarmLoop (fun ω ↦ if ω ∈ S then st₁ ω else st₂ ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun g hg ↦ ?_⟩
  · have h_eq : (fun ω ↦ (if ω ∈ S then st₁ ω else st₂ ω).1) =
        fun ω ↦ if ω ∈ S then (st₁ ω).1 else (st₂ ω).1 := by
      ext ω; split_ifs <;> rfl
    rw [h_eq]; exact Measurable.ite hS h₁.1 h₂.1
  · have h_eq : (fun ω ↦ (if ω ∈ S then st₁ ω else st₂ ω).2.1.length) =
        fun ω ↦ if ω ∈ S then (st₁ ω).2.1.length else (st₂ ω).2.1.length := by
      ext ω; split_ifs <;> rfl
    rw [h_eq]; exact Measurable.ite hS h₁.2.1 h₂.2.1
  · have h_eq : (fun ω ↦ (if ω ∈ S then st₁ ω else st₂ ω).2.2) =
        fun ω ↦ if ω ∈ S then (st₁ ω).2.2 else (st₂ ω).2.2 := by
      ext ω; split_ifs <;> rfl
    rw [h_eq]; exact Measurable.ite hS h₁.2.2.1 h₂.2.2.1
  · have h_eq : (fun ω ↦ (if ω ∈ S then st₁ ω else st₂ ω).2.1.sum) =
        fun ω ↦ if ω ∈ S then (st₁ ω).2.1.sum else (st₂ ω).2.1.sum := by
      ext ω; split_ifs <;> rfl
    rw [h_eq]; exact Measurable.ite hS h₁.2.2.2.1 h₂.2.2.2.1
  · have h_eq : (fun ω ↦ warmListNormSqSum (if ω ∈ S then st₁ ω else st₂ ω).2.1) =
        fun ω ↦ if ω ∈ S then warmListNormSqSum (st₁ ω).2.1
          else warmListNormSqSum (st₂ ω).2.1 := by
      ext ω; split_ifs <;> rfl
    rw [h_eq]; exact Measurable.ite hS h₁.2.2.2.2.1 h₂.2.2.2.2.1
  · have h_eq : (fun ω ↦ gramSchmidtProj (if ω ∈ S then st₁ ω else st₂ ω).2.1 (g ω)) =
        fun ω ↦ if ω ∈ S then gramSchmidtProj (st₁ ω).2.1 (g ω)
          else gramSchmidtProj (st₂ ω).2.1 (g ω) := by
      ext ω; split_ifs <;> rfl
    rw [h_eq]; exact Measurable.ite hS (h₁.2.2.2.2.2 g hg) (h₂.2.2.2.2.2 g hg)

/-- Preserving `IsMeasurableWarmLoop` when setting `halted := true`. -/
lemma IsMeasurableWarmLoop.set_halted_true {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {st : Ω → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool} (hst : IsMeasurableWarmLoop st) :
    IsMeasurableWarmLoop (fun ω ↦ ((st ω).1, (st ω).2.1, true)) :=
  ⟨hst.1, hst.2.1, measurable_const, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩

/-- Measurability of `ω ↦ isWarmPreHalted r d n (st ω)`. -/
lemma IsMeasurableWarmLoop.measurableSet_preHalted {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (r : ℝ) (n : ℕ) {st : Ω → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hst : IsMeasurableWarmLoop st) :
    MeasurableSet {ω | isWarmPreHalted r d n (st ω)} :=
  (hst.2.2.1 (MeasurableSet.singleton true)).union
    (MeasurableSet.const _ |>.union (MeasurableSet.const _ |>.union
      ((measurableSet_le measurable_const hst.1).union
        ((measurableSet_le measurable_const hst.2.1).union
          (measurableSet_le measurable_const hst.2.2.2.2.1)))))

private lemma measurable_comp_warmObsStep_E {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {d : ℕ} {r : ℝ} {n : ℕ} {st : Ω → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    {z : Ω → EuclideanSpace ℝ (Fin d)} {X_avg : Ω → Fin 3 → ℝ}
    {S_add : Set Ω} [DecidablePred (· ∈ S_add)] (hS : MeasurableSet S_add)
    {w_new : Ω → EuclideanSpace ℝ (Fin d)}
    (hE : ∀ ω, (warmObsStep r d n (st ω) (z ω) (X_avg ω)).2.1 =
      if ω ∈ S_add then w_new ω :: (st ω).2.1 else (st ω).2.1)
    (F : List (EuclideanSpace ℝ (Fin d)) → Ω → α)
    (h1 : Measurable (fun ω ↦ F (w_new ω :: (st ω).2.1) ω))
    (h2 : Measurable (fun ω ↦ F (st ω).2.1 ω)) :
    Measurable (fun ω ↦ F (warmObsStep r d n (st ω) (z ω) (X_avg ω)).2.1 ω) := by
  have h_eq : (fun ω ↦ F (warmObsStep r d n (st ω) (z ω) (X_avg ω)).2.1 ω) =
      fun ω ↦ if ω ∈ S_add then F (w_new ω :: (st ω).2.1) ω else F (st ω).2.1 ω := by
    ext ω; rw [hE ω]; split_ifs <;> rfl
  rw [h_eq]
  exact Measurable.ite hS h1 h2

/-- Preservation of `IsMeasurableWarmLoop` under `warmObsStep`. -/
lemma IsMeasurableWarmLoop.obsStep {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (r : ℝ) (n : ℕ) {st : Ω → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool}
    (hst : IsMeasurableWarmLoop st) {z : Ω → EuclideanSpace ℝ (Fin d)} (hz : Measurable z)
    {X_avg : Ω → Fin 3 → ℝ} (hX : Measurable X_avg) :
    IsMeasurableWarmLoop (fun ω ↦ warmObsStep r d n (st ω) (z ω) (X_avg ω)) := by
  classical
  let st' := fun ω ↦ warmObsStep r d n (st ω) (z ω) (X_avg ω)
  let B := fun ω ↦ warmStageBatchLen r d n (st ω).2.1.length
  have hB : Measurable B := (measurable_of_countable (warmStageBatchLen r d n)).comp hst.2.1
  have h_round_add : Measurable (fun ω ↦ (st ω).1 + B ω) :=
    (measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 + p.2)).comp (hst.1.prodMk hB)
  let u := fun ω ↦ warmListNormalizedVec (st ω).2.1
  have hu : Measurable u := (measurable_sphereProj d 1).comp hst.2.2.2.1
  let v := fun ω ↦ warmSampleDir (st ω).2.1 (z ω)
  have hv : Measurable v := (measurable_sphereProj d 1).comp (hst.2.2.2.2.2 z hz)
  have hφ : Measurable (fun ω ↦ warmRefEstimator (X_avg ω)) := measurable_warmRefEstimator.comp hX
  have h_c0 : Measurable (fun ω ↦ ⟪e0_fin2, warmRefEstimator (X_avg ω)⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hφ
  have h_c1 : Measurable (fun ω ↦ ⟪e1_fin2, warmRefEstimator (X_avg ω)⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hφ
  have h_est : Measurable (fun ω ↦ warmSubspaceEstimator (u ω) (v ω) (X_avg ω)) :=
    (h_c0.smul hu).add (h_c1.smul hv)
  let c := fun ω ↦ warmObsCoeff (st ω).2.1.length (u ω) (v ω) (X_avg ω)
  have hc : Measurable c := Measurable.ite (hst.2.1 (MeasurableSet.singleton 0))
    (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply 0).comp hX))
    ((Continuous.inner continuous_fst continuous_snd).measurable.comp (hv.prodMk h_est))
  let w_new := fun ω ↦ c ω • v ω
  have hw : Measurable w_new := hc.smul hv
  let S_pre : Set Ω := {ω | isWarmPreHalted r d n (st ω)}
  have hS_pre : MeasurableSet S_pre := hst.measurableSet_preHalted r n
  let S_over : Set Ω := {ω | n < (st ω).1 + B ω}
  have hS_over : MeasurableSet S_over := measurableSet_lt measurable_const h_round_add
  let S_acc : Set Ω := {ω | isWarmAccepted r d (v ω) (c ω)}
  have hS_acc : MeasurableSet S_acc :=
    (measurableSet_le measurable_const (continuous_norm.measurable.comp hv)).inter
      (measurableSet_le measurable_const (hc.pow_const 2))
  let S_add : Set Ω := S_preᶜ ∩ (S_overᶜ ∩ S_acc)
  have hS_add : MeasurableSet S_add := hS_pre.compl.inter (hS_over.compl.inter hS_acc)
  have hE_eq : ∀ ω, (st' ω).2.1 = if ω ∈ S_add then w_new ω :: (st ω).2.1 else (st ω).2.1 :=
    fun ω ↦ by
      dsimp only [st', warmObsStep, S_add, S_pre, S_over, S_acc, B, u, v, c, w_new]
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs <;> dsimp only <;> tauto
  have h_round : Measurable (fun ω ↦ (st' ω).1) := by
    have h_eq : (fun ω ↦ (st' ω).1) = fun ω ↦
        if ω ∈ S_pre then (st ω).1 else if ω ∈ S_over then n else (st ω).1 + B ω := by
      ext ω
      dsimp only [st', warmObsStep, S_pre, S_over, B]
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> rfl
    rw [h_eq]
    exact Measurable.ite hS_pre hst.1 (Measurable.ite hS_over measurable_const h_round_add)
  have h_halted : Measurable (fun ω ↦ (st' ω).2.2) := by
    let S_h1 : Set Ω := {ω | isWarmPostHalted r d n (w_new ω :: (st ω).2.1) ((st ω).1 + B ω)}
    have hns : ∀ ω, warmListNormSqSum (w_new ω :: (st ω).2.1) =
        ‖w_new ω‖ ^ 2 + warmListNormSqSum (st ω).2.1 := fun _ ↦ rfl
    have hS_h1 : MeasurableSet S_h1 := by
      unfold S_h1 isWarmPostHalted
      simp only [hns, List.length_cons]
      exact (measurableSet_le measurable_const
          (((continuous_norm.measurable.comp hw).pow_const 2).add hst.2.2.2.2.1)).union
        ((measurableSet_le measurable_const
          ((measurable_of_countable (fun k : ℕ ↦ k + 1)).comp hst.2.1)).union
        (measurableSet_le measurable_const h_round_add))
    let S_h2 : Set Ω := {ω | n ≤ (st ω).1 + B ω}
    have hS_h2 : MeasurableSet S_h2 := measurableSet_le measurable_const h_round_add
    have h_eq : (fun ω ↦ (st' ω).2.2) = fun ω ↦
        if ω ∈ S_pre then true else if ω ∈ S_over then true
        else if ω ∈ S_acc then (if ω ∈ S_h1 then true else false)
        else (if ω ∈ S_h2 then true else false) := by
      ext ω
      dsimp only [st', warmObsStep, S_pre, S_over, S_acc, S_h1, S_h2, B, u, v, c, w_new]
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [h_eq]
    exact Measurable.ite hS_pre measurable_const (Measurable.ite hS_over measurable_const
      (Measurable.ite hS_acc (Measurable.ite hS_h1 measurable_const measurable_const)
        (Measurable.ite hS_h2 measurable_const measurable_const)))
  refine ⟨h_round,
    measurable_comp_warmObsStep_E hS_add hE_eq (fun L _ ↦ L.length)
      ((measurable_of_countable (fun k : ℕ ↦ k + 1)).comp hst.2.1) hst.2.1,
    h_halted,
    measurable_comp_warmObsStep_E hS_add hE_eq (fun L _ ↦ L.sum)
      (hw.add hst.2.2.2.1) hst.2.2.2.1,
    measurable_comp_warmObsStep_E hS_add hE_eq (fun L _ ↦ warmListNormSqSum L)
      (((continuous_norm.measurable.comp hw).pow_const 2).add hst.2.2.2.2.1) hst.2.2.2.2.1,
    fun g hg ↦ measurable_comp_warmObsStep_E hS_add hE_eq (fun L ω ↦ gramSchmidtProj L (g ω))
      (by
        simp only [gramSchmidtProj_cons]
        exact (hst.2.2.2.2.2 g hg).sub
          ((((Continuous.inner continuous_fst continuous_snd).measurable.comp (hw.prodMk hg)).div
            ((continuous_norm.measurable.comp hw).pow_const 2)).smul hw))
      (hst.2.2.2.2.2 g hg)⟩

/-! ### 3. Environment Execution Sequence, Stopping Time, and Output Action -/

/-- Block-average reward vector induced by environment noise $\eta$ at loop triple `st` and
Gaussian sample $z$. -/
noncomputable def warmEnvBlockAvg (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (η : Fin n → ℝ)
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool)
    (z : EuclideanSpace ℝ (Fin d)) (b : Fin 3) : ℝ :=
  let v := warmSampleDir st.2.1 z
  let u := warmListNormalizedVec st.2.1
  let a := if st.2.1.length = 0 then v else warmBatchDesign 1 u v b
  ⟪a, θ_star⟫_ℝ ^ 2 + warmExtractBlockAvg r d n st.2.1.length st.1 η b

/-- Definitional equality for `warmEnvBlockAvg`. -/
lemma warmEnvBlockAvg_def (r : ℝ) {d n : ℕ} (θ_star : EuclideanSpace ℝ (Fin d)) (η : Fin n → ℝ)
    (st : ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool) (z : EuclideanSpace ℝ (Fin d))
    (b : Fin 3) :
    warmEnvBlockAvg r θ_star η st z b =
      (⟪if st.2.1.length = 0 then warmSampleDir st.2.1 z
        else warmBatchDesign 1 (warmListNormalizedVec st.2.1) (warmSampleDir st.2.1 z) b,
        θ_star⟫_ℝ ^ 2) + warmExtractBlockAvg r d n st.2.1.length st.1 η b := rfl

/-- Environment execution sequence after $l$ warm-start trials. -/
noncomputable def warmEnvStateAt (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    ℕ → ℕ × List (EuclideanSpace ℝ (Fin d)) × Bool
  | 0 => (0, [], decide (r ≤ 0 ∨ d = 0 ∨ n = 0))
  | l + 1 =>
    let st := warmEnvStateAt r θ_star ω l
    let z := safeSeedAt ω.1.1 l
    warmObsStep r d n st z (warmEnvBlockAvg r θ_star ω.2 st z)

/-- Base equation for `warmEnvStateAt` at trial `0`. -/
lemma warmEnvStateAt_zero (r : ℝ) {d n : ℕ} (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    warmEnvStateAt r θ_star ω 0 = (0, [], decide (r ≤ 0 ∨ d = 0 ∨ n = 0)) := rfl

/-- Step equation for `warmEnvStateAt` at trial `l + 1`. -/
lemma warmEnvStateAt_succ (r : ℝ) {d n : ℕ} (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) (l : ℕ) :
    warmEnvStateAt r θ_star ω (l + 1) =
      let st := warmEnvStateAt r θ_star ω l
      let z := safeSeedAt ω.1.1 l
      warmObsStep r d n st z (warmEnvBlockAvg r θ_star ω.2 st z) := rfl

/-- Stopping time $T(\omega) \le n$ of the warm-start phase. -/
noncomputable def warmStoppingTime (r : ℝ) (d n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) : ℕ :=
  (warmEnvStateAt r θ_star ω n).1

/-- Definitional equality for `warmStoppingTime`. -/
lemma warmStoppingTime_def (r : ℝ) (d n : ℕ) (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    warmStoppingTime r d n θ_star ω = (warmEnvStateAt r θ_star ω n).1 := rfl

/-- Output action $\widehat{A}_w(\omega) \in \mathbb{S}^{d-1}_1$ (for $d > 0$) of the warm-start
phase. -/
noncomputable def warmOutputAction (r : ℝ) (d n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  let E := (warmEnvStateAt r θ_star ω n).2.1
  if hd : 0 < d then if E.sum ≠ 0 then warmListNormalizedVec E else stdBasisVec d ⟨0, hd⟩ else 0

/-- Definitional equality for `warmOutputAction`. -/
lemma warmOutputAction_def (r : ℝ) (d n : ℕ) (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) :
    warmOutputAction r d n θ_star ω =
      let E := (warmEnvStateAt r θ_star ω n).2.1
      if hd : 0 < d then if E.sum ≠ 0 then warmListNormalizedVec E else stdBasisVec d ⟨0, hd⟩
      else 0 := rfl

/-- Round index of `warmEnvStateAt` never exceeds $n$. -/
lemma warmEnvStateAt_round_le (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) (l : ℕ) :
    (warmEnvStateAt r θ_star ω l).1 ≤ n := by
  induction l with
  | zero => simp [warmEnvStateAt]
  | succ l ih => exact warmObsStep_round_le ih _ _

/-- `warmStoppingTime` never exceeds the horizon $n$. -/
theorem warmStoppingTime_le (r : ℝ) (d n : ℕ) (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) : warmStoppingTime r d n θ_star ω ≤ n :=
  warmEnvStateAt_round_le r θ_star ω n

/-- For $d > 0$, `warmOutputAction` always lies on the unit sphere $\mathbb{S}^{d-1}_1$. -/
theorem warmOutputAction_mem_euclideanSphere (r : ℝ) {d : ℕ} (hd : 0 < d) (n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    warmOutputAction r d n θ_star ω ∈ euclideanSphere d 1 := by
  unfold warmOutputAction
  simp only [hd, ↓reduceDIte]
  split_ifs with hsum
  · exact sphereProj_mem_euclideanSphere_of_ne_zero zero_le_one hsum
  · exact stdBasisVec_mem_euclideanSphere d ⟨0, hd⟩

/-- Orthogonality invariant holds at every trial along `warmEnvStateAt`. -/
lemma isWarmOrthoList_warmEnvStateAt (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) (l : ℕ) :
    IsWarmOrthoList (warmEffTau r d) (warmEnvStateAt r θ_star ω l).2.1 := by
  induction l with
  | zero => rw [warmEnvStateAt_zero, isWarmOrthoList_iff]; simp
  | succ l ih => exact warmObsStep_ortho ih _ _

/-- Invariants while `warmEnvStateAt` has `halted = false`. -/
lemma warmEnvStateAt_not_halted {r : ℝ} {d n : ℕ} (hn : 1 ≤ n)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) (l : ℕ)
    (h : (warmEnvStateAt r θ_star ω l).2.2 = false) :
    let st := warmEnvStateAt r θ_star ω l
    0 < r ∧ 0 < d ∧ l ≤ st.1 ∧ st.1 < n ∧ st.2.1.length < d ∧
      warmListNormSqSum st.2.1 < r ^ 2 / 16 := by
  induction l with
  | zero =>
    dsimp only [warmEnvStateAt] at h ⊢
    simp only [decide_eq_false_iff_not, not_or, not_le] at h
    have hr_pos : 0 < r := h.1
    exact ⟨hr_pos, Nat.pos_of_ne_zero h.2.1, le_rfl, Nat.pos_of_ne_zero h.2.2,
      Nat.pos_of_ne_zero h.2.1, by change (0 : ℝ) < r ^ 2 / 16; positivity⟩
  | succ l ih =>
    dsimp only [warmEnvStateAt] at h ⊢
    have hstep := warmObsStep_not_halted hn (warmEnvStateAt r θ_star ω l) _ _ h
    have hprev := ih hstep.1
    exact ⟨hstep.2.1, hstep.2.2.1, by omega, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
      hstep.2.2.2.2.2.2⟩

/-- By trial $n$, `warmEnvStateAt` is guaranteed to have halted when $1 \le n$. -/
lemma warmEnvStateAt_halted_at_n {r : ℝ} {d n : ℕ} (hn : 1 ≤ n)
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) :
    (warmEnvStateAt r θ_star ω n).2.2 = true := by
  by_contra h
  have := warmEnvStateAt_not_halted hn θ_star ω n (Bool.eq_false_iff.mpr h)
  omega

/-- Single-step monotonicity along `warmEnvStateAt`. -/
lemma warmEnvStateAt_succ_mono (r : ℝ) {d n : ℕ} (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) (m : ℕ) :
    ((warmEnvStateAt r θ_star ω m).1 ≤ (warmEnvStateAt r θ_star ω (m + 1)).1) ∧
      ((warmEnvStateAt r θ_star ω m).2.1.length ≤
        (warmEnvStateAt r θ_star ω (m + 1)).2.1.length) ∧
      ((warmEnvStateAt r θ_star ω m).2.2 = true →
        (warmEnvStateAt r θ_star ω (m + 1)).2.2 = true) ∧
      ((warmEnvStateAt r θ_star ω (m + 1)).1 - (warmEnvStateAt r θ_star ω m).1 ≤
        if (warmEnvStateAt r θ_star ω m).2.2 = false ∧
            (warmEnvStateAt r θ_star ω m).2.1.length < d
        then warmStageBatchLen r d n (warmEnvStateAt r θ_star ω m).2.1.length else 0) :=
  warmObsStep_mono (warmEnvStateAt r θ_star ω m) _ _

/-- Multi-step monotonicity along `warmEnvStateAt`. -/
lemma warmEnvStateAt_mono_ge (r : ℝ) {d n : ℕ} (θ_star : EuclideanSpace ℝ (Fin d))
    (ω : PolicySeed d n × (Fin n → ℝ)) {l m : ℕ} (hlm : l ≤ m) :
    (warmEnvStateAt r θ_star ω l).1 ≤ (warmEnvStateAt r θ_star ω m).1 ∧
      (warmEnvStateAt r θ_star ω l).2.1.length ≤ (warmEnvStateAt r θ_star ω m).2.1.length ∧
      ((warmEnvStateAt r θ_star ω l).2.2 = true →
        (warmEnvStateAt r θ_star ω m).2.2 = true) := by
  induction m, hlm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, id⟩
  | succ m _ ih =>
    have hstep := warmEnvStateAt_succ_mono r θ_star ω m
    exact ⟨ih.1.trans hstep.1, ih.2.1.trans hstep.2.1, fun h ↦ hstep.2.2.1 (ih.2.2 h)⟩

/-- Persistence of `warmEnvStateAt` once `halted = true`. -/
lemma warmEnvStateAt_halted_persist (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (ω : PolicySeed d n × (Fin n → ℝ)) {l : ℕ}
    (h : (warmEnvStateAt r θ_star ω l).2.2 = true) :
    ∀ m ≥ l, warmEnvStateAt r θ_star ω m = warmEnvStateAt r θ_star ω l := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    rw [warmEnvStateAt_succ, ih, warmObsStep_of_pre (Or.inl h)]
    cases h_eq : warmEnvStateAt r θ_star ω l with
    | mk rd rest =>
      cases rest with
      | mk E hlt =>
        simp only [h_eq] at h
        simp [h]

/-- Inductive Borel measurability along `warmEnvStateAt`. -/
lemma isMeasurableWarmLoop_warmEnvStateAt (r : ℝ) {d n : ℕ}
    (θ_star : EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    IsMeasurableWarmLoop
      (fun ω : PolicySeed d n × (Fin n → ℝ) ↦ warmEnvStateAt r θ_star ω l) := by
  induction l with
  | zero => exact isMeasurableWarmLoop_const_nil 0 (decide (r ≤ 0 ∨ d = 0 ∨ n = 0))
  | succ l ih =>
    let st := fun ω : PolicySeed d n × (Fin n → ℝ) ↦ warmEnvStateAt r θ_star ω l
    let z := fun ω : PolicySeed d n × (Fin n → ℝ) ↦ safeSeedAt ω.1.1 l
    have hz : Measurable z :=
      measurable_safeSeedAt (measurable_fst.comp measurable_fst) measurable_const
    refine ih.obsStep r n hz (Measurable.of_eval fun b ↦ ?_)
    have hv : Measurable (fun ω ↦ warmSampleDir (st ω).2.1 (z ω)) :=
      (measurable_sphereProj d 1).comp (ih.2.2.2.2.2 z hz)
    have hu : Measurable (fun ω ↦ warmListNormalizedVec (st ω).2.1) :=
      (measurable_sphereProj d 1).comp ih.2.2.2.1
    have hdesign : Measurable (fun ω ↦ warmBatchDesign 1 (warmListNormalizedVec (st ω).2.1)
        (warmSampleDir (st ω).2.1 (z ω)) b) := by
      simp only [warmBatchDesign_def, warmPlusAction_def, warmMinusAction_def]
      split_ifs
      · exact (hu.add hv).const_smul (1 / Real.sqrt 2)
      · exact (hu.sub hv).const_smul (1 / Real.sqrt 2)
      · exact hv
    have ha : Measurable (fun ω ↦ if (st ω).2.1.length = 0 then warmSampleDir (st ω).2.1 (z ω)
        else warmBatchDesign 1 (warmListNormalizedVec (st ω).2.1)
          (warmSampleDir (st ω).2.1 (z ω)) b) :=
      Measurable.ite (ih.2.1 (MeasurableSet.singleton 0)) hv hdesign
    have h_ip : Measurable (fun ω ↦ ⟪if (st ω).2.1.length = 0 then warmSampleDir (st ω).2.1 (z ω)
        else warmBatchDesign 1 (warmListNormalizedVec (st ω).2.1)
          (warmSampleDir (st ω).2.1 (z ω)) b, θ_star⟫_ℝ ^ 2) :=
      ((Continuous.inner continuous_id continuous_const).measurable.comp ha).pow_const 2
    have h_eta : Measurable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦
        warmExtractBlockAvg r d n (st ω).2.1.length (st ω).1 ω.2 b) :=
      measurable_of_nat_index ih.2.1 fun k ↦
        measurable_of_nat_index ih.1 fun t₀ ↦
          ((measurable_pi_apply b).comp (measurable_warmExtractBlockAvg r d n k t₀)).comp
            measurable_snd
    exact h_ip.add h_eta

/-- `warmStoppingTime` is Borel measurable on `PolicySeed d n × (Fin n → ℝ)`. -/
@[fun_prop] theorem measurable_warmStoppingTime (r : ℝ) (d n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) : Measurable (warmStoppingTime r d n θ_star) :=
  (isMeasurableWarmLoop_warmEnvStateAt r θ_star n).1

/-- `warmOutputAction` is Borel measurable on `PolicySeed d n × (Fin n → ℝ)`. -/
@[fun_prop] theorem measurable_warmOutputAction (r : ℝ) (d n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) : Measurable (warmOutputAction r d n θ_star) := by
  classical
  unfold warmOutputAction
  dsimp only
  split_ifs with hd
  · have hst := isMeasurableWarmLoop_warmEnvStateAt r θ_star (n := n) n
    exact Measurable.ite (hst.2.2.2.1 (MeasurableSet.singleton 0)).compl
      ((measurable_sphereProj d 1).comp hst.2.2.2.1) measurable_const
  · exact measurable_const

private lemma warmEnvStateAt_eq_of_stop_lt_agree {r : ℝ} {d n t₀ : ℕ} (ht₀ : t₀ < n)
    (θ_star : EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : PolicySeed d n × (Fin n → ℝ)}
    (hseed : ω₁.1.1 = ω₂.1.1) (hnoise : ∀ s : Fin n, s.val < t₀ → ω₁.2 s = ω₂.2 s)
    (hstop : warmStoppingTime r d n θ_star ω₁ = t₀) :
    ∀ l ≤ n, warmEnvStateAt r θ_star ω₂ l = warmEnvStateAt r θ_star ω₁ l := by
  classical
  intro l hl_n
  induction l with
  | zero => rfl
  | succ l ih =>
    have hprev := ih (Nat.le_of_succ_le hl_n)
    rw [warmEnvStateAt_succ, warmEnvStateAt_succ, hprev, ← hseed]
    let st := warmEnvStateAt r θ_star ω₁ l
    by_cases hpre : isWarmPreHalted r d n st
    · rw [warmObsStep_of_pre hpre, warmObsStep_of_pre hpre]
    · have hst_round_le : (warmEnvStateAt r θ_star ω₁ (l + 1)).1 ≤ t₀ := by
        rw [← hstop, warmStoppingTime]
        exact (warmEnvStateAt_mono_ge r θ_star ω₁ hl_n).1
      have hfit_lt : st.1 + warmStageBatchLen r d n st.2.1.length ≤ t₀ := by
        by_cases hover : n < st.1 + warmStageBatchLen r d n st.2.1.length
        · have hround_n : (warmEnvStateAt r θ_star ω₁ (l + 1)).1 = n := by
            rw [warmEnvStateAt_succ, warmObsStep_of_over hpre hover]
          omega
        · push Not at hover
          have hround_eq : (warmEnvStateAt r θ_star ω₁ (l + 1)).1 =
              st.1 + warmStageBatchLen r d n st.2.1.length := by
            rw [warmEnvStateAt_succ]
            exact warmObsStep_of_fit_round hpre hover _ _
          linarith
      refine warmObsStep_congr_blockAvg r d n st _ ?_ ?_
      · intro hk0
        dsimp only [warmEnvBlockAvg]
        congr 1
        simp only [warmExtractBlockAvg_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hB0 : warmStageBatchLen r d n 0 = warmStageSubBlockLen r d n 0 := by
          simp [warmStageBatchLen_def]
        have hsub_eq : warmStageSubBlockLen r d n st.2.1.length =
            warmStageSubBlockLen r d n 0 :=
          congrArg (warmStageSubBlockLen r d n) hk0
        have hi_isLt : i.val < warmStageSubBlockLen r d n 0 := hsub_eq ▸ i.isLt
        have hi_lt : st.1 + 0 * warmStageSubBlockLen r d n st.2.1.length + i.val < t₀ := by
          rw [hk0, hB0] at hfit_lt
          omega
        have hi_n : st.1 + 0 * warmStageSubBlockLen r d n st.2.1.length + i.val < n :=
          lt_trans hi_lt ht₀
        dsimp only [st] at hi_n hi_lt
        simp only [rewardAt_def, Fin.val_zero, hi_n, ↓reduceDIte]
        exact (hnoise ⟨_, hi_n⟩ hi_lt).symm
      · intro hkpos
        ext b
        dsimp only [warmEnvBlockAvg]
        congr 1
        simp only [warmExtractBlockAvg_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hBk : warmStageBatchLen r d n st.2.1.length =
            3 * warmStageSubBlockLen r d n st.2.1.length := by
          simp [warmStageBatchLen_def, hkpos.ne']
        have hbm : b.val * warmStageSubBlockLen r d n st.2.1.length +
            warmStageSubBlockLen r d n st.2.1.length ≤
            3 * warmStageSubBlockLen r d n st.2.1.length := by
          rw [← add_one_mul]
          exact Nat.mul_le_mul_right _ b.isLt
        have hi_isLt : i.val < warmStageSubBlockLen r d n st.2.1.length := i.isLt
        have hi_lt : st.1 + b.val * warmStageSubBlockLen r d n st.2.1.length + i.val < t₀ := by
          rw [hBk] at hfit_lt
          omega
        have hi_n : st.1 + b.val * warmStageSubBlockLen r d n st.2.1.length + i.val < n :=
          lt_trans hi_lt ht₀
        dsimp only [st] at hi_n hi_lt
        simp only [rewardAt_def, hi_n, ↓reduceDIte]
        exact (hnoise ⟨_, hi_n⟩ hi_lt).symm

/-- Noise-prefix invariance of the stopping event $T(\omega) = t_0 < n$ and output $\widehat{A}_w$.
-/
theorem warmStoppingTime_eq_iff_agree_lt {r : ℝ} {d n t₀ : ℕ} (ht₀ : t₀ < n)
    (θ_star : EuclideanSpace ℝ (Fin d)) {ω₁ ω₂ : PolicySeed d n × (Fin n → ℝ)}
    (hseed : ω₁.1.1 = ω₂.1.1) (hnoise : ∀ s : Fin n, s.val < t₀ → ω₁.2 s = ω₂.2 s) :
    (warmStoppingTime r d n θ_star ω₁ = t₀ ↔ warmStoppingTime r d n θ_star ω₂ = t₀) ∧
    (warmStoppingTime r d n θ_star ω₁ = t₀ →
      warmOutputAction r d n θ_star ω₁ = warmOutputAction r d n θ_star ω₂) := by
  have hfwd : warmStoppingTime r d n θ_star ω₁ = t₀ →
      warmStoppingTime r d n θ_star ω₂ = t₀ ∧
      warmOutputAction r d n θ_star ω₁ = warmOutputAction r d n θ_star ω₂ := fun h1 ↦ by
    have heq := warmEnvStateAt_eq_of_stop_lt_agree ht₀ θ_star hseed hnoise h1 n le_rfl
    refine ⟨?_, ?_⟩
    · change (warmEnvStateAt r θ_star ω₂ n).1 = t₀
      rw [heq]; exact h1
    · unfold warmOutputAction
      rw [heq]
  have hbwd : warmStoppingTime r d n θ_star ω₂ = t₀ →
      warmStoppingTime r d n θ_star ω₁ = t₀ := fun h2 ↦ by
    have heq := warmEnvStateAt_eq_of_stop_lt_agree ht₀ θ_star hseed.symm
      (fun s hs ↦ (hnoise s hs).symm) h2 n le_rfl
    change (warmEnvStateAt r θ_star ω₁ n).1 = t₀
    rw [heq]; exact h2
  exact ⟨⟨fun h ↦ (hfwd h).1, hbwd⟩, fun h ↦ (hfwd h).2⟩

end Papers.arxiv_2106_01660
