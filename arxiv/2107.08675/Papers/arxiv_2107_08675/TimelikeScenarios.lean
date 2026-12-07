module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gopalkrishna Naik, Edwin Peter Lobo,
   Samrat Sen, Ramkrishna Patra, Mir Alimuddin, Tamal Guha, Some Sankar Bhattacharya, Manik
   Banik, "Composition of multipartite quantum systems: perspective from time-like paradigm",
   arXiv:2107.08675 (v2), https://arxiv.org/abs/2107.08675. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2107_08675.SepBitSetup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Like Paradigm: Scenario-I, Scenario-II, and Non-Unique ICP Entropy

Supplemental section *Time-like paradigm: two different scenarios* (`Manuscript.tex` lines
634–655 and 682–689) of Naik *et al.* (`arXiv:2107.08675v2`), formalized under standard Lean
axioms:

1. **Scenario-I (H-FW), Definition 1, and NHP**: conditional probability polytope
   $\mathbb{P}_S^{m \to n}$, Scenario-I payoffs, signaling dimension $\kappa(S)$
   (`HasSignalingDim`, `signalingDim`), lower bound from operational dimension, exact value
   $\kappa(C_d) = d$, and the guarded No-Hypersignaling Principle (`IsNoHypersignaling`).
2. **Scenario-II (W-ANTV) and $\mathcal{P}_D^{[k]}$ embedding**: query-dependent correlation
   polytope `scenario2Correlations`, Scenario-II payoffs, and embedding of any winning
   $\mathcal{P}_D^{[k]}$ strategy (`CanWinPairwiseGameN`) with winning probability `1`.
3. **Information Content Principle (ICP)**: explicit mixed state
   $\rho_{AB} = \frac{1}{2}\ket{00}\bra{00} + \frac{1}{2}\ket{++}\bra{++}$ whose spectral
   eigenstates $\ket{\psi_1}, \ket{\psi_2}$ are entangled (`icpPsi1State_not_mem_sepProperCone`,
   `icpPsi2State_not_mem_sepProperCone`), so both distinguishable decompositions $\{\ket{00},
   \ket{++}\}$ and $\{\ket{\psi_1}, \ket{\psi_2}\}$ coexist in the single intermediate theory
   `icpIntermediateTheory` ($SEP + \{\ket{\psi_1}\bra{\psi_1}, \ket{\psi_2}\bra{\psi_2}\}$)
   rather than in $SEP$ itself, with distinct Shannon entropies
   $H(3/4, 1/4, 0, 0) < H(1/2, 1/2, 0, 0)$.

## Main declarations

- `IsCondProbTable`, `rawPrepareMeasureSet`, `mem_rawPrepareMeasureSet_iff`,
  `prepareMeasureCorrelations`, `prepareMeasureCorrelations_def`,
  `prepareMeasureCorrelations_subset_condProbTable`, `classicalChannelCorrelations`,
  `classicalChannelCorrelations_def`, `Scenario1Payoff`, `expectedScenario1Payoff`,
  `expectedScenario1Payoff_def`, `expectedScenario1Payoff_bddAbove`,
  `exists_classical_expectedScenario1Payoff_of_hasSignalingDim`,
  `sSup_expectedScenario1Payoff_le_classical_of_hasSignalingDim`.
- `HasSignalingDim`, `hasSignalingDim_iff`, `signalingDim`, `HasSignalingDim.signalingDim_eq`,
  `operationalDim_le_of_subset_classical`, `operationalDim_le_of_hasSignalingDim`,
  `classicalSimplex_hasSignalingDim`, `IsNoHypersignaling`, `isNoHypersignaling_def`,
  `IsNoHypersignaling.signalingDim_le`.
- `scenario2RawSet`, `scenario2Correlations`, `scenario2Correlations_isCondProb`,
  `Scenario2Payoff`, `expectedScenario2Payoff`, `expectedScenario2Payoff_def`,
  `pairwiseQuestionEquiv`, `pairwiseScenario2Payoff`, `pairwiseScenario2Payoff_def`,
  `uniformPairwisePrior`, `uniformPairwisePrior_valid`, `canWinPairwiseGameN_embeds_scenario2`.
- `icpState00`, `icpStatePP`, `icpMixedState`, `icpPsi1Vec`, `icpPsi2Vec`, `icpPsi1State`,
  `icpPsi2State`, `icpPsiVec_orthonormal`, `icpMixedState_spectral_eq`,
  `icpMixedState_isNormalizedState_sep`, `icp_sep_pair_isDistinguishable`,
  `icp_sep_pair_not_quantum_distinguishable`, `icp_spectral_pair_isDistinguishable_quantum`,
  `icpPsi1State_mem_hermPsdCone`, `icpPsi2State_mem_hermPsdCone`,
  `icpPsi1State_not_mem_sepProperCone`, `icpPsi2State_not_mem_sepProperCone`,
  `icpPsiSet_subset_maxSepProperCone`, `icpIntermediateTheory`, `icpIntermediateTheory_def`,
  `icpMixedState_isNormalizedState_intermediate`,
  `icpIntermediateTheory_sep_pair_isDistinguishable`,
  `icpIntermediateTheory_spectral_pair_isDistinguishable`, `icp_shannon_entropy_lt`,
  `icp_shannon_entropy_ne`, `icpIntermediateTheory_nonunique_entropy_decompositions`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`):
  - Scenario-I (H-FW), Definition 1, and No-Hypersignaling Principle (lines 634–649,
    Fig. 2 `` left).
  - Scenario-II (W-ANTV) and relation to $\mathcal{P}_D^{[k]}$ (lines 652–655, Fig. 2
    `` right).
  - Information Content Principle (ICP) non-unique entropy decomposition for $\rho_{AB}$,
    repaired in `icpIntermediateTheory` (lines 682–689).

## Formalization Notes

- In `Manuscript.tex` lines 682–689 (`arXiv:2107.08675v2`), the mixed state
  $\rho_{AB} = \frac{1}{2}\ket{00}\bra{00} + \frac{1}{2}\ket{++}\bra{++} =
  \frac{3}{4}\ket{\psi_1}\bra{\psi_1} + \frac{1}{4}\ket{\psi_2}\bra{\psi_2}$ is used to argue
  for non-unique distinguishable Shannon entropy decompositions when local systems are quantum
  and bipartite systems are composed via $SEP$. However, both spectral eigenstates
  `icpPsi1State` and `icpPsi2State` are entangled (`icpPsi1State_not_mem_sepProperCone`,
  `icpPsi2State_not_mem_sepProperCone`), so the spectral decomposition does not lie in
  `sepTheory (Fin 2) (Fin 2)` (while `icp_sep_pair_not_quantum_distinguishable` shows
  $\{\ket{00}, \ket{++}\}$ is not distinguishable in `quantumTheory`). Both decompositions are
  valid and distinguishable inside the enlarged intermediate theory `icpIntermediateTheory`
  ($SEP + \{\ket{\psi_1}\bra{\psi_1}, \ket{\psi_2}\bra{\psi_2}\}$), proved in
  `icpIntermediateTheory_nonunique_entropy_decompositions`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08675

open Complex Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Scenario-I (H-FW), Definition 1 (signaling dimension), and NHP -/

/-- Row-stochastic conditional probability table on `Fin m × Fin n`. -/
def IsCondProbTable (m n : ℕ) (P : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ x b, 0 ≤ P x b) ∧ ∀ x, ∑ b, P x b = 1

/-- Unshared-randomness prepare-and-measure conditional probability tables of `S`. -/
def rawPrepareMeasureSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {P | ∃ (ω : Fin m → V) (e : Fin n → V),
    (∀ x, S.IsNormalizedState (ω x)) ∧ S.IsMeasurement e ∧ ∀ x b, P x b = ⟪e b, ω x⟫_ℝ}

/-- Membership characterization for `rawPrepareMeasureSet`. -/
theorem mem_rawPrepareMeasureSet_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : StateEffectSpace V} {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ} :
    P ∈ rawPrepareMeasureSet S m n ↔ ∃ (ω : Fin m → V) (e : Fin n → V),
      (∀ x, S.IsNormalizedState (ω x)) ∧ S.IsMeasurement e ∧ ∀ x b, P x b = ⟪e b, ω x⟫_ℝ := by rfl

/-- Prepare-and-measure correlation polytope $\mathbb{P}_S^{m \to n}$. -/
def prepareMeasureCorrelations {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  convexHull ℝ (rawPrepareMeasureSet S m n)

/-- Unfolding formula for `prepareMeasureCorrelations`. -/
theorem prepareMeasureCorrelations_def {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : StateEffectSpace V) (m n : ℕ) :
    prepareMeasureCorrelations S m n = convexHull ℝ (rawPrepareMeasureSet S m n) := by rfl

/-- Every table in $\mathbb{P}_S^{m \to n}$ is a valid conditional probability distribution. -/
theorem prepareMeasureCorrelations_subset_condProbTable {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : StateEffectSpace V) (m n : ℕ) :
    prepareMeasureCorrelations S m n ⊆ {P | IsCondProbTable m n P} := by
  refine convexHull_min (fun P hP_mem => ?_) (fun P₁ h₁ P₂ h₂ a b ha hb hab =>
    ⟨fun x y => add_nonneg (mul_nonneg ha (h₁.1 x y)) (mul_nonneg hb (h₂.1 x y)), fun x => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.2 x, h₂.2 x, mul_one, hab]⟩)
  rcases hP_mem with ⟨ω, e, hω, he, hP⟩; have he_eff := ((S.isMeasurement_iff e).mp he).1
  refine ⟨fun x b => hP x b ▸ S.inner_nonneg_of_isEffect (he_eff b)
    (((S.isNormalizedState_iff _).mp (hω x)).1), fun x => ?_⟩
  simp_rw [hP x]; exact S.sum_inner_eq_one_of_isMeasurement he (hω x)

/-- Classical $d$-level channel correlation polytope $\mathbb{P}_{C_d}^{m \to n}$. -/
def classicalChannelCorrelations (d m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  prepareMeasureCorrelations (StateEffectSpace.classicalSimplexStateEffectSpace d) m n

/-- Unfolding formula for `classicalChannelCorrelations`. -/
theorem classicalChannelCorrelations_def (d m n : ℕ) :
    classicalChannelCorrelations d m n = prepareMeasureCorrelations
      (StateEffectSpace.classicalSimplexStateEffectSpace d) m n := by rfl

/-- Classical Scenario-I payoff matrix $\mathcal{P}_I : X \times B \to \mathbb{R}$. -/
abbrev Scenario1Payoff (m n : ℕ) : Type := Matrix (Fin m) (Fin n) ℝ

/-- Expected Scenario-I payoff achieved by a table `P` under input distribution `prior` and
payoff matrix `payoff`. -/
def expectedScenario1Payoff {m n : ℕ} (prior : Fin m → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (payoff : Scenario1Payoff m n) : ℝ :=
  ∑ x : Fin m, ∑ b : Fin n, prior x * P x b * payoff x b

/-- Unfolding formula for `expectedScenario1Payoff`. -/
theorem expectedScenario1Payoff_def {m n : ℕ} (prior : Fin m → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (payoff : Scenario1Payoff m n) :
    expectedScenario1Payoff prior P payoff =
      ∑ x : Fin m, ∑ b : Fin n, prior x * P x b * payoff x b := by rfl

private lemma expectedScenario1Payoff_le_bound_of_isCondProbTable {m n : ℕ}
    (prior : Fin m → ℝ) {P : Matrix (Fin m) (Fin n) ℝ} (hP : IsCondProbTable m n P)
    (payoff : Scenario1Payoff m n) :
    expectedScenario1Payoff prior P payoff ≤
      ∑ x : Fin m, ∑ b : Fin n, |prior x| * |payoff x b| :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => by
    have h1 : P x b ≤ 1 :=
      hP.2 x ▸ Finset.single_le_sum (fun b' _ => hP.1 x b') (Finset.mem_univ b)
    calc prior x * P x b * payoff x b ≤ |prior x * P x b * payoff x b| := le_abs_self _
      _ = |prior x| * P x b * |payoff x b| := by simp only [abs_mul, abs_of_nonneg (hP.1 x b)]
      _ ≤ |prior x| * 1 * |payoff x b| := by gcongr
      _ = |prior x| * |payoff x b| := by ring

/-- The set of expected Scenario-I payoffs achievable on `prepareMeasureCorrelations S m n` is
bounded above. -/
theorem expectedScenario1Payoff_bddAbove {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : StateEffectSpace V) (m n : ℕ) (prior : Fin m → ℝ)
    (payoff : Scenario1Payoff m n) :
    BddAbove ((fun P => expectedScenario1Payoff prior P payoff) ''
      prepareMeasureCorrelations S m n) := by
  refine ⟨∑ x : Fin m, ∑ b : Fin n, |prior x| * |payoff x b|, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact expectedScenario1Payoff_le_bound_of_isCondProbTable prior
    (prepareMeasureCorrelations_subset_condProbTable S m n hP) payoff

/-- Signaling dimension $\kappa(S) = d$: the least integer $d$ such that
$\mathbb{P}_S^{m \to n} \subseteq \mathbb{P}_{C_d}^{m \to n}$ for all $m$ and $n$. -/
def HasSignalingDim {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (d : ℕ) : Prop :=
  IsLeast {k : ℕ | ∀ m n : ℕ, prepareMeasureCorrelations S m n ⊆
    classicalChannelCorrelations k m n} d

/-- Characterization of `HasSignalingDim S d`. -/
theorem hasSignalingDim_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : StateEffectSpace V} {d : ℕ} :
    HasSignalingDim S d ↔ IsLeast {k : ℕ | ∀ m n : ℕ, prepareMeasureCorrelations S m n ⊆
      classicalChannelCorrelations k m n} d := by rfl

/-- Signaling dimension $\kappa(S)$ as an `sInf` in `ℕ`. -/
def signalingDim {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) : ℕ :=
  sInf {k : ℕ | ∀ m n : ℕ, prepareMeasureCorrelations S m n ⊆ classicalChannelCorrelations k m n}

/-- Whenever `HasSignalingDim S d` holds, `signalingDim S = d`. -/
theorem HasSignalingDim.signalingDim_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : StateEffectSpace V} {d : ℕ} (h : HasSignalingDim S d) :
    signalingDim S = d := h.csInf_eq

/-- If `S` has signaling dimension `d`, every Scenario-I expected payoff achievable by `S` is
achievable by the $d$-level classical channel $C_d$. -/
theorem exists_classical_expectedScenario1Payoff_of_hasSignalingDim {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : StateEffectSpace V} {d : ℕ}
    (hsig : HasSignalingDim S d) (m n : ℕ) (prior : Fin m → ℝ) (payoff : Scenario1Payoff m n)
    {P : Matrix (Fin m) (Fin n) ℝ} (hP : P ∈ prepareMeasureCorrelations S m n) :
    ∃ Q ∈ classicalChannelCorrelations d m n,
      expectedScenario1Payoff prior Q payoff = expectedScenario1Payoff prior P payoff :=
  ⟨P, hsig.1 m n hP, rfl⟩

/-- If `S` has signaling dimension `d` and admits at least one `m → n` table, the supremum of
expected Scenario-I payoffs over `S` is at most that over the $d$-level channel $C_d$. -/
theorem sSup_expectedScenario1Payoff_le_classical_of_hasSignalingDim {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : StateEffectSpace V} {d : ℕ}
    (hsig : HasSignalingDim S d) {m n : ℕ}
    (hne : (prepareMeasureCorrelations S m n).Nonempty)
    (prior : Fin m → ℝ) (payoff : Scenario1Payoff m n) :
    sSup ((fun P => expectedScenario1Payoff prior P payoff) ''
        prepareMeasureCorrelations S m n) ≤
      sSup ((fun Q => expectedScenario1Payoff prior Q payoff) ''
        classicalChannelCorrelations d m n) :=
  csSup_le_csSup
    (expectedScenario1Payoff_bddAbove (StateEffectSpace.classicalSimplexStateEffectSpace d)
      m n prior payoff)
    (hne.image _) (Set.image_mono (hsig.1 m n))

private lemma trace_le_of_mem_classicalChannelCorrelations {k d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ∈ classicalChannelCorrelations k d d) :
    (∑ i : Fin d, P i i) ≤ k := by
  let S := StateEffectSpace.classicalSimplexStateEffectSpace k
  have hconv : Convex ℝ {Q : Matrix (Fin d) (Fin d) ℝ | (∑ i : Fin d, Q i i) ≤ k} := by
    intro Q₁ (hQ₁ : (∑ i : Fin d, Q₁ i i) ≤ k) Q₂ (hQ₂ : (∑ i : Fin d, Q₂ i i) ≤ k)
      a b ha hb hab
    change (∑ i : Fin d, (a • Q₁ + b • Q₂) i i) ≤ k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]; nlinarith
  refine convexHull_min (fun Q hQ_mem => ?_) hconv hP
  rcases hQ_mem with ⟨ω, e, hω, he, hQ⟩; change (∑ i : Fin d, Q i i) ≤ k
  have he_iff := (S.isMeasurement_iff e).mp he
  have he0 : ∀ i j, 0 ≤ e i j := fun i j =>
    StateEffectSpace.mem_classicalSimplex_effectCone_iff.mp ((S.isEffect_iff (e i)).mp
      (he_iff.1 i)).1 j
  have he_sum : ∀ j : Fin k, (∑ i : Fin d, e i j) = 1 := fun j => by
    simpa [S, StateEffectSpace.classicalSimplex_unit_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin k) => v j) he_iff.2
  have hω_le : ∀ i j, ω i j ≤ 1 := fun i j => by
    have hn := (S.isNormalizedState_iff (ω i)).mp (hω i)
    have h1 := hn.2; rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    have hsum : (∑ l : Fin k, ω i l) = 1 := by
      simpa [S, dotProduct, StateEffectSpace.classicalSimplex_unit_apply] using h1
    exact hsum ▸ Finset.single_le_sum (fun l _ =>
      StateEffectSpace.mem_classicalSimplex_stateCone_iff.mp hn.1 l) (Finset.mem_univ j)
  calc (∑ i : Fin d, Q i i) = ∑ j : Fin k, ∑ i : Fin d, e i j * ω i j := by
        rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [hQ i i, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    _ ≤ ∑ j : Fin k, ∑ i : Fin d, e i j * 1 := Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hω_le i j) (he0 i j)
    _ = k := by simp [he_sum]

/-- Operational (measurement) dimension bounds from below any classical channel dimension `k`
simulating all `d → d` prepare-and-measure correlations of `S`. -/
theorem operationalDim_le_of_subset_classical {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : StateEffectSpace V} {d k : ℕ} (hop : S.HasOperationalDim d)
    (hk : prepareMeasureCorrelations S d d ⊆ classicalChannelCorrelations k d d) : d ≤ k := by
  obtain ⟨⟨ω, hω⟩, _⟩ := (S.hasOperationalDim_iff d).mp hop
  obtain ⟨hnorm, e, he, hδ⟩ := (S.isDistinguishable_iff ω).mp hω
  have hmem : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ prepareMeasureCorrelations S d d := by
    refine subset_convexHull ℝ _ ⟨ω, e, hnorm, he, fun x b => ?_⟩
    rw [hδ b x, Matrix.one_apply]; by_cases hxb : x = b <;> simp [hxb, eq_comm]
  simpa using trace_le_of_mem_classicalChannelCorrelations (hk hmem)

/-- Operational (measurement) dimension bounds signaling dimension from below. -/
theorem operationalDim_le_of_hasSignalingDim {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : StateEffectSpace V} {d₁ d₂ : ℕ}
    (hop : S.HasOperationalDim d₁) (hsig : HasSignalingDim S d₂) : d₁ ≤ d₂ :=
  operationalDim_le_of_subset_classical hop (hsig.1 d₁ d₁)

/-- The $d$-level classical channel $C_d$ has signaling dimension $\kappa(C_d) = d$. -/
theorem classicalSimplex_hasSignalingDim (d : ℕ) :
    HasSignalingDim (StateEffectSpace.classicalSimplexStateEffectSpace d) d :=
  ⟨fun _ _ => Set.Subset.rfl, fun _ hk => operationalDim_le_of_subset_classical
    (StateEffectSpace.hasOperationalDim_classicalSimplex d) (hk d d)⟩

/-- **No-Hypersignaling Principle (NHP)**: whenever every subsystem `S i` has signaling
dimension `d i`, the composite system `Scomp` admits a finite signaling dimension `dcomp`
satisfying $\kappa(S_{\mathrm{comp}}) \le \prod_i \kappa(S_i)$. -/
def IsNoHypersignaling {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : ∀ i, StateEffectSpace (V i)) (Scomp : StateEffectSpace W) : Prop :=
  ∀ d : ι → ℕ, (∀ i, HasSignalingDim (S i) (d i)) →
    ∃ dcomp : ℕ, HasSignalingDim Scomp dcomp ∧ dcomp ≤ ∏ i, d i

/-- Unfolding formula for `IsNoHypersignaling`. -/
theorem isNoHypersignaling_def {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (S : ∀ i, StateEffectSpace (V i)) (Scomp : StateEffectSpace W) :
    IsNoHypersignaling S Scomp ↔
      ∀ d : ι → ℕ, (∀ i, HasSignalingDim (S i) (d i)) →
        ∃ dcomp : ℕ, HasSignalingDim Scomp dcomp ∧ dcomp ≤ ∏ i, d i := by rfl

/-- Under `IsNoHypersignaling S Scomp`, if every subsystem `S i` admits a signaling dimension,
then `signalingDim Scomp ≤ ∏ i, signalingDim (S i)`. -/
theorem IsNoHypersignaling.signalingDim_le {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {S : ∀ i, StateEffectSpace (V i)} {Scomp : StateEffectSpace W}
    (hnhp : IsNoHypersignaling S Scomp) (hsub : ∀ i, ∃ d, HasSignalingDim (S i) d) :
    signalingDim Scomp ≤ ∏ i, signalingDim (S i) := by
  classical
  choose d hd using hsub
  obtain ⟨dcomp, hdcomp, hle⟩ := hnhp d hd
  simpa [hdcomp.signalingDim_eq, fun i => (hd i).signalingDim_eq] using hle

/-! ### 2. Scenario-II (W-ANTV) and embedding of $\mathcal{P}_D^{[k]}$ -/

/-- Unshared-randomness Scenario-II (W-ANTV) conditional probability tables $p(b \mid x, y)$
of system `S`: Alice prepares `ω x` and Bob measures `M y` depending on query `y`. -/
def scenario2RawSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (m₁ m₂ n : ℕ) : Set (Fin m₁ → Fin m₂ → Fin n → ℝ) :=
  {P | ∃ (ω : Fin m₁ → V) (M : Fin m₂ → Fin n → V),
    (∀ x, S.IsNormalizedState (ω x)) ∧ (∀ y, S.IsMeasurement (M y)) ∧
      ∀ x y b, P x y b = ⟪M y b, ω x⟫_ℝ}

/-- Scenario-II correlation polytope allowing shared classical randomness between Alice and
Bob. -/
def scenario2Correlations {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : StateEffectSpace V) (m₁ m₂ n : ℕ) : Set (Fin m₁ → Fin m₂ → Fin n → ℝ) :=
  convexHull ℝ (scenario2RawSet S m₁ m₂ n)

/-- Every table in `scenario2Correlations S m₁ m₂ n` defines a valid conditional probability
distribution over `Fin n` for each input pair `(x, y)`. -/
theorem scenario2Correlations_isCondProb {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : StateEffectSpace V) (m₁ m₂ n : ℕ) :
    scenario2Correlations S m₁ m₂ n ⊆
      {P | ∀ x y, (∀ b, 0 ≤ P x y b) ∧ ∑ b, P x y b = 1} := by
  refine convexHull_min (fun P hP => ?_) (fun P₁ h₁ P₂ h₂ a b ha hb hab x y =>
    ⟨fun c => add_nonneg (mul_nonneg ha ((h₁ x y).1 c)) (mul_nonneg hb ((h₂ x y).1 c)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, (h₁ x y).2, (h₂ x y).2, mul_one, hab]⟩)
  rcases hP with ⟨ω, M, hω, hM, hP⟩
  refine fun x y => ⟨fun b => ?_, ?_⟩
  · rw [hP x y b]
    exact S.inner_nonneg_of_isEffect (((S.isMeasurement_iff (M y)).mp (hM y)).1 b)
      (((S.isNormalizedState_iff (ω x)).mp (hω x)).1)
  · simp_rw [hP x y]; exact S.sum_inner_eq_one_of_isMeasurement (hM y) (hω x)

/-- Classical Scenario-II payoff function $\mathcal{P}_{II} : X \times Y \times B \to
\mathbb{R}$. -/
abbrev Scenario2Payoff (m₁ m₂ n : ℕ) : Type := Fin m₁ → Fin m₂ → Fin n → ℝ

/-- Expected Scenario-II payoff under joint referee distribution `prior` over `(x, y)`. -/
def expectedScenario2Payoff {m₁ m₂ n : ℕ} (prior : Fin m₁ → Fin m₂ → ℝ)
    (P : Fin m₁ → Fin m₂ → Fin n → ℝ) (payoff : Scenario2Payoff m₁ m₂ n) : ℝ :=
  ∑ x : Fin m₁, ∑ y : Fin m₂, ∑ b : Fin n, prior x y * P x y b * payoff x y b

/-- Unfolding formula for `expectedScenario2Payoff`. -/
theorem expectedScenario2Payoff_def {m₁ m₂ n : ℕ} (prior : Fin m₁ → Fin m₂ → ℝ)
    (P : Fin m₁ → Fin m₂ → Fin n → ℝ) (payoff : Scenario2Payoff m₁ m₂ n) :
    expectedScenario2Payoff prior P payoff =
      ∑ x : Fin m₁, ∑ y : Fin m₂, ∑ b : Fin n, prior x y * P x y b * payoff x y b := by rfl

/-- Canonical enumeration of unordered distinct-pair questions on `Fin k` by
`Fin (Nat.choose k 2)`. -/
def pairwiseQuestionEquiv (k : ℕ) : Fin (Nat.choose k 2) ≃ PairwiseQuestion (Fin k) :=
  (Fintype.equivFinOfCardEq (by rw [card_pairwiseQuestion, Fintype.card_fin])).symm

/-- Scenario-II payoff encoding exact identification in $\mathcal{P}_D^{[k]}$: for query `y`
encoding `{η, η'}`, Bob scores `1` iff output `b` matches Alice's message `x`. -/
def pairwiseScenario2Payoff (k : ℕ) (x : Fin k) (y : Fin (Nat.choose k 2)) (b : Fin 2) : ℝ :=
  let q := pairwiseQuestionEquiv k y
  let iso := q.1.orderIsoOfFin q.2
  if (iso b).1 = x then 1 else 0

/-- Unfolding formula for `pairwiseScenario2Payoff`. -/
theorem pairwiseScenario2Payoff_def (k : ℕ) (x : Fin k) (y : Fin (Nat.choose k 2))
    (b : Fin 2) :
    pairwiseScenario2Payoff k x y b =
      let q := pairwiseQuestionEquiv k y
      let iso := q.1.orderIsoOfFin q.2
      if (iso b).1 = x then 1 else 0 := by rfl

/-- Uniform referee input distribution over valid query pairs `(x, y)` with
`x ∈ (pairwiseQuestionEquiv k y).1`, whenever `2 ≤ k`. -/
def uniformPairwisePrior (k : ℕ) (x : Fin k) (y : Fin (Nat.choose k 2)) : ℝ :=
  if x ∈ (pairwiseQuestionEquiv k y).1 then (1 : ℝ) / (2 * Nat.choose k 2) else 0

/-- For `2 ≤ k`, `uniformPairwisePrior k` is nonnegative, supported on valid query pairs, and sums
to `1`. -/
theorem uniformPairwisePrior_valid {k : ℕ} (hk : 2 ≤ k) :
    (∀ x y, 0 ≤ uniformPairwisePrior k x y) ∧
      (∀ x y, x ∉ (pairwiseQuestionEquiv k y).1 → uniformPairwisePrior k x y = 0) ∧
      ∑ x : Fin k, ∑ y : Fin (Nat.choose k 2), uniformPairwisePrior k x y = 1 := by
  refine ⟨fun x y => by dsimp [uniformPairwisePrior]; split_ifs <;> positivity,
    fun x y hx => by dsimp [uniformPairwisePrior]; rw [ite_eq_right_iff.mpr fun h => absurd h hx],
    ?_⟩
  rw [Finset.sum_comm]
  have hsum_y : ∀ y : Fin (Nat.choose k 2), ∑ x : Fin k, uniformPairwisePrior k x y =
      2 * ((1 : ℝ) / (2 * Nat.choose k 2)) := fun y => by
    simp only [uniformPairwisePrior, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      (pairwiseQuestionEquiv k y).2, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [hsum_y, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hpos : (Nat.choose k 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hk))
  field_simp

/-- Any winning strategy for $\mathcal{P}_D^{[k]}$ (`CanWinPairwiseGameN S k`) embeds into a
Scenario-II correlation table achieving winning probability `1` on every valid query `(x, y)`
and expected payoff `1` for every valid referee distribution. -/
theorem canWinPairwiseGameN_embeds_scenario2 {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : StateEffectSpace V} {k : ℕ} (hwin : CanWinPairwiseGameN S k) :
    ∃ P ∈ scenario2Correlations S k (Nat.choose k 2) 2,
      (∀ (x : Fin k) (y : Fin (Nat.choose k 2)), x ∈ (pairwiseQuestionEquiv k y).1 →
        (∑ b : Fin 2, P x y b * pairwiseScenario2Payoff k x y b) = 1) ∧
      ∀ prior : Fin k → Fin (Nat.choose k 2) → ℝ,
        (∀ x y, x ∉ (pairwiseQuestionEquiv k y).1 → prior x y = 0) →
        (∑ x : Fin k, ∑ y : Fin (Nat.choose k 2), prior x y) = 1 →
        expectedScenario2Payoff prior P (pairwiseScenario2Payoff k) = 1 := by
  obtain ⟨ω, hω⟩ := (prop1_canWinPairwiseGameN_iff_exists_pairwiseDistinguishable S k).mp hwin
  obtain ⟨hω_norm, hω_pair⟩ := (S.isPairwiseDistinguishable_iff ω).mp hω
  have heff : ∀ y : Fin (Nat.choose k 2), ∃ e : V, S.IsEffect e ∧
      ⟪e, ω ((pairwiseQuestionEquiv k y).1.orderIsoOfFin
        (pairwiseQuestionEquiv k y).2 0).1⟫_ℝ = 1 ∧
      ⟪e, ω ((pairwiseQuestionEquiv k y).1.orderIsoOfFin
        (pairwiseQuestionEquiv k y).2 1).1⟫_ℝ = 0 := fun y => by
    let iso := (pairwiseQuestionEquiv k y).1.orderIsoOfFin (pairwiseQuestionEquiv k y).2
    exact hω_pair (fun h => absurd (iso.injective (Subtype.ext h)) (by decide))
  choose eff heff_valid heff1 heff0 using heff
  let M : Fin (Nat.choose k 2) → Fin 2 → V := fun y => ![eff y, S.unit - eff y]
  let P : Fin k → Fin (Nat.choose k 2) → Fin 2 → ℝ := fun x y b => ⟪M y b, ω x⟫_ℝ
  have hM : ∀ y, S.IsMeasurement (M y) := fun y => (S.isMeasurement_iff (M y)).mpr
    ⟨fun b => by fin_cases b <;>
        [exact heff_valid y; exact (S.isEffect_unit_sub_iff (eff y)).mpr (heff_valid y)],
     by simp [M, Fin.sum_univ_two]⟩
  have hvalid : ∀ (x : Fin k) (y : Fin (Nat.choose k 2)),
      x ∈ (pairwiseQuestionEquiv k y).1 →
      (∑ b : Fin 2, P x y b * pairwiseScenario2Payoff k x y b) = 1 := by
    intro x y hx
    let q := pairwiseQuestionEquiv k y; let iso := q.1.orderIsoOfFin q.2
    let b₀ : Fin 2 := iso.symm ⟨x, hx⟩
    have hiso : (iso b₀).1 = x := congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
    have hpay : ∀ b : Fin 2,
        pairwiseScenario2Payoff k x y b = if b = b₀ then 1 else 0 := fun b => by
      rw [pairwiseScenario2Payoff_def]; by_cases hbb : b = b₀
      · subst hbb; rw [ite_eq_left_iff.mpr fun h => absurd hiso h, ite_eq_left_iff.mpr (by tauto)]
      · have hne : (iso b).1 ≠ x := fun h => hbb (iso.injective (Subtype.ext h |>.trans
          (iso.apply_symm_apply ⟨x, hx⟩).symm))
        rw [ite_eq_right_iff.mpr fun h => absurd h hne,
          ite_eq_right_iff.mpr fun h => absurd h hbb]
    simp_rw [hpay, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rcases (by omega : b₀ = 0 ∨ b₀ = 1) with hb | hb <;>
      rw [← hiso, hb] <;> dsimp only [P, M, iso]
    · simpa using heff1 y
    · change ⟪S.unit - eff y, ω _⟫_ℝ = 1
      rw [inner_sub_left, ((S.isNormalizedState_iff _).mp (hω_norm _)).2, heff0 y, sub_zero]
  refine ⟨P, subset_convexHull ℝ _ ⟨ω, M, hω_norm, hM, fun _ _ _ => rfl⟩,
    hvalid, fun prior hsupp hsum => ?_⟩
  rw [expectedScenario2Payoff_def]
  have hterm : ∀ x y,
      (∑ b : Fin 2, prior x y * P x y b * pairwiseScenario2Payoff k x y b) = prior x y := by
    intro x y; by_cases hx : x ∈ (pairwiseQuestionEquiv k y).1
    · calc ∑ b : Fin 2, prior x y * P x y b * pairwiseScenario2Payoff k x y b
          = prior x y * ∑ b : Fin 2, P x y b * pairwiseScenario2Payoff k x y b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = prior x y := by rw [hvalid x y hx, mul_one]
    · simp [hsupp x y hx]
  simp_rw [hterm, hsum]

/-! ### 3. Information Content Principle (ICP) non-unique entropy in `icpIntermediateTheory` -/

/-- Pure separable state $\ket{00}_{AB}\bra{00}$. -/
def icpState00 : Matrix.HermFrobenius (Fin 2 × Fin 2) := omega12State (.z, true, true)

/-- Pure separable state $\ket{++}_{AB}\bra{++}$. -/
def icpStatePP : Matrix.HermFrobenius (Fin 2 × Fin 2) := omega12State (.x, true, true)

/-- Mixed state $\rho_{AB} = \frac{1}{2}\ket{00}\bra{00} + \frac{1}{2}\ket{++}\bra{++}$. -/
def icpMixedState : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  (1 / 2 : ℝ) • icpState00 + (1 / 2 : ℝ) • icpStatePP

/-- First spectral eigenvector $\ket{\psi_1}$ of $\rho_{AB}$. -/
def icpPsi1Vec : Fin 2 × Fin 2 → ℂ := fun p =>
  (((Real.sqrt 12)⁻¹ : ℝ) : ℂ) * match p with | (0, 0) => 3 | _ => 1

/-- Second spectral eigenvector $\ket{\psi_2}$ of $\rho_{AB}$. -/
def icpPsi2Vec : Fin 2 × Fin 2 → ℂ := fun p =>
  ((1 / 2 : ℝ) : ℂ) * match p with | (0, 0) => -1 | _ => 1

/-- Rank-one projector $\ket{\psi_1}\bra{\psi_1}$ in `Matrix.HermFrobenius (Fin 2 × Fin 2)`. -/
def icpPsi1State : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian (Matrix.vecMulVec icpPsi1Vec (star icpPsi1Vec))
    (Matrix.posSemidef_vecMulVec_self_star icpPsi1Vec).isHermitian

/-- Rank-one projector $\ket{\psi_2}\bra{\psi_2}$ in `Matrix.HermFrobenius (Fin 2 × Fin 2)`. -/
def icpPsi2State : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian (Matrix.vecMulVec icpPsi2Vec (star icpPsi2Vec))
    (Matrix.posSemidef_vecMulVec_self_star icpPsi2Vec).isHermitian

private lemma sq_inv_sqrt12_complex : (((Real.sqrt 12)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 12 : ℂ) := by
  rw [sq]; norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma toMatrix_pauliSingleState_z_true (i j : Fin 2) :
    (pauliSingleState .z true).toMatrix i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [← vecMulVec_pauliEigenVec, pauliEigenVec_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]

private lemma toMatrix_pauliSingleState_x_true (i j : Fin 2) :
    (pauliSingleState .x true).toMatrix i j = 1 / 2 := by
  rw [← vecMulVec_pauliEigenVec, pauliEigenVec_def]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases i <;> fin_cases j <;> simpa [Matrix.vecMulVec_apply] using h2

/-- Orthonormality of $\ket{\psi_1}$ and $\ket{\psi_2}$. -/
theorem icpPsiVec_orthonormal :
    star icpPsi1Vec ⬝ᵥ icpPsi1Vec = 1 ∧
      star icpPsi2Vec ⬝ᵥ icpPsi2Vec = 1 ∧
      star icpPsi1Vec ⬝ᵥ icpPsi2Vec = 0 := by
  refine ⟨by
      simp only [icpPsi1Vec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
        star_mul', RCLike.star_def, Complex.conj_ofReal, map_ofNat, map_one]
      ring_nf; rw [sq_inv_sqrt12_complex]; norm_num,
    by simp only [icpPsi2Vec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.star_apply]; norm_num,
    by simp only [icpPsi1Vec, icpPsi2Vec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Pi.star_apply, star_mul', RCLike.star_def, Complex.conj_ofReal, map_ofNat, map_one]; ring⟩

/-- Spectral decomposition of $\rho_{AB}$. -/
theorem icpMixedState_spectral_eq :
    icpMixedState = (3 / 4 : ℝ) • icpPsi1State + (1 / 4 : ℝ) • icpPsi2State := by
  apply Matrix.HermFrobenius.toMatrix_injective; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [icpMixedState, icpState00, icpStatePP, omega12State_def, icpPsi1State, icpPsi2State,
    map_add, map_smul, toMatrix_hermKronecker, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    toMatrix_pauliSingleState_z_true, toMatrix_pauliSingleState_x_true, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.real_smul]
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, icpPsi1Vec, icpPsi2Vec, star_mul',
       star_one, star_neg, RCLike.star_def, Complex.conj_ofReal, map_ofNat, ↓reduceIte, and_self]
     ring_nf; rw [sq_inv_sqrt12_complex]; norm_num)

/-- `icpMixedState` is a normalized state of `sepTheory (Fin 2) (Fin 2)`. -/
theorem icpMixedState_isNormalizedState_sep :
    (sepTheory (Fin 2) (Fin 2)).IsNormalizedState icpMixedState :=
  (StateEffectSpace.mem_normalizedStates _ _).mp <|
    (sepTheory (Fin 2) (Fin 2)).convex_normalizedStates
      ((StateEffectSpace.mem_normalizedStates _ _).mpr (omega12State_isNormalizedState _))
      ((StateEffectSpace.mem_normalizedStates _ _).mpr (omega12State_isNormalizedState _))
      (by norm_num) (by norm_num) (by norm_num)

/-- $\{\ket{00}, \ket{++}\}$ is distinguishable in `sepTheory (Fin 2) (Fin 2)`. -/
theorem icp_sep_pair_isDistinguishable :
    (sepTheory (Fin 2) (Fin 2)).IsDistinguishable ![icpState00, icpStatePP] := by
  rw [StateEffectSpace.isDistinguishable_iff]
  refine ⟨fun i => by fin_cases i <;> exact omega12State_isNormalizedState _,
    ![sepBaseE2, sepBaseE1], ?_, fun i j => ?_⟩
  · rw [StateEffectSpace.isMeasurement_iff, sepTheory_unit]
    refine ⟨fun i => by fin_cases i <;> [exact sepBaseE2_isEffect; exact sepBaseE1_isEffect], ?_⟩
    rw [Fin.sum_univ_two]; simpa [add_comm] using sepBaseE1_add_sepBaseE2
  · obtain ⟨h1x, h1z, h2x, h2z⟩ := sepBaseE1_E2_omega_xx_zz
    fin_cases i <;> fin_cases j <;> simp [icpState00, icpStatePP, h1x, h1z, h2x, h2z]

/-- $\{\ket{00}, \ket{++}\}$ is not distinguishable in `quantumTheory (Fin 2 × Fin 2)`. -/
theorem icp_sep_pair_not_quantum_distinguishable :
    ¬ (quantumTheory (Fin 2 × Fin 2)).IsPairwiseDistinguishable ![icpState00, icpStatePP] := by
  rw [StateEffectSpace.isPairwiseDistinguishable_iff]; rintro ⟨hnorm, hpair⟩
  obtain ⟨E, hE, h1, h0⟩ := hpair (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨hE_psd, h1E_psd⟩ := quantumTheory_isEffect_iff.mp hE
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul] at h1 h0
  have h00 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
      (M (0, 0) (0, 0)).re)
    (quantum_pairwiseDistinguishable_mul_eq_zero
      (quantumTheory_isNormalizedState_iff.mp (hnorm 0))
      (quantumTheory_isNormalizedState_iff.mp (hnorm 1)) hE_psd h1E_psd h1 h0)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, Complex.zero_re] at h00
  have hval : ((icpState00.toMatrix * icpStatePP.toMatrix) (0, 0) (0, 0)).re = 1 / 4 := by
    simp only [icpState00, icpStatePP, omega12State_def, toMatrix_hermKronecker, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      toMatrix_pauliSingleState_z_true, toMatrix_pauliSingleState_x_true]; norm_num
  linarith

private lemma rankOne_psd_and_unit {ψ : Fin 2 × Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {P : Matrix.HermFrobenius (Fin 2 × Fin 2)}
    (hP : P = Matrix.HermFrobenius.ofIsHermitian (Matrix.vecMulVec ψ (star ψ))
      (Matrix.posSemidef_vecMulVec_self_star ψ).isHermitian) :
    (Matrix.vecMulVec ψ (star ψ)).trace = 1 ∧
      P ∈ ProperCone.hermPsdCone (Fin 2 × Fin 2) ∧ ⟪hermUnit (Fin 2 × Fin 2), P⟫_ℝ = 1 := by
  subst hP
  have htr : (Matrix.vecMulVec ψ (star ψ)).trace = 1 := by
    rw [← hψ]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm]
  exact ⟨htr, ProperCone.mem_hermPsdCone_iff.mpr (Matrix.posSemidef_vecMulVec_self_star ψ),
    by rw [inner_hermUnit_left, Matrix.HermFrobenius.toMatrix_ofIsHermitian, htr, Complex.one_re]⟩

/-- $\{\ket{\psi_1}, \ket{\psi_2}\}$ is distinguishable in `quantumTheory (Fin 2 × Fin 2)`. -/
theorem icp_spectral_pair_isDistinguishable_quantum :
    (quantumTheory (Fin 2 × Fin 2)).IsDistinguishable ![icpPsi1State, icpPsi2State] := by
  obtain ⟨hn1, hn2, horth⟩ := icpPsiVec_orthonormal
  obtain ⟨htr1, hpsd1, hu1⟩ := rankOne_psd_and_unit hn1 (rfl : icpPsi1State = _)
  obtain ⟨_, hpsd2, hu2⟩ := rankOne_psd_and_unit hn2 (rfl : icpPsi2State = _)
  have h11 : ⟪icpPsi1State, icpPsi1State⟫_ℝ = 1 := by
    simp only [Matrix.HermFrobenius.inner_eq_re_trace_mul, icpPsi1State,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.vecMulVec_mul_vecMulVec, hn1, one_smul,
      htr1, Complex.one_re]
  have h12 : ⟪icpPsi1State, icpPsi2State⟫_ℝ = 0 := by
    simp only [Matrix.HermFrobenius.inner_eq_re_trace_mul, icpPsi1State, icpPsi2State,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.vecMulVec_mul_vecMulVec, horth,
      zero_smul, Matrix.vecMulVec_zero, Matrix.trace_zero, Complex.zero_re]
  rw [StateEffectSpace.isDistinguishable_iff]
  refine ⟨fun i => ((quantumTheory _).isNormalizedState_iff _).mpr (by
      fin_cases i <;> [exact ⟨by simpa [quantumTheory_stateCone] using hpsd1,
        by simpa [quantumTheory_unit] using hu1⟩;
       exact ⟨by simpa [quantumTheory_stateCone] using hpsd2,
        by simpa [quantumTheory_unit] using hu2⟩]),
    ![icpPsi1State, hermUnit (Fin 2 × Fin 2) - icpPsi1State],
    (quantumTheory _).isMeasurement_of_mem_effectCone_sum_eq (fun i => by
      rw [quantumTheory_effectCone_eq_stateCone, quantumTheory_stateCone]; fin_cases i
      · exact hpsd1
      · have hdom := inner_hermUnit_smul_sub_mem_hermPsdCone hpsd1; rwa [hu1, one_smul] at hdom)
      (by rw [Fin.sum_univ_two, quantumTheory_unit]; simp),
    fun i j => by
      fin_cases i <;> fin_cases j
      · simpa using h11
      · simpa using h12
      · change ⟪hermUnit (Fin 2 × Fin 2) - icpPsi1State, icpPsi1State⟫_ℝ = _
        rw [inner_sub_left, hu1, h11]; simp
      · change ⟪hermUnit (Fin 2 × Fin 2) - icpPsi1State, icpPsi2State⟫_ℝ = _
        rw [inner_sub_left, hu2, h12]; simp⟩

/-- `icpPsi1State` lies in the positive semidefinite cone. -/
theorem icpPsi1State_mem_hermPsdCone : icpPsi1State ∈ ProperCone.hermPsdCone (Fin 2 × Fin 2) :=
  ProperCone.mem_hermPsdCone_iff.mpr (Matrix.posSemidef_vecMulVec_self_star icpPsi1Vec)

/-- `icpPsi2State` lies in the positive semidefinite cone. -/
theorem icpPsi2State_mem_hermPsdCone : icpPsi2State ∈ ProperCone.hermPsdCone (Fin 2 × Fin 2) :=
  ProperCone.mem_hermPsdCone_iff.mpr (Matrix.posSemidef_vecMulVec_self_star icpPsi2Vec)

private def ptWitnessMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => M p.1 q.2 * star (M q.1 p.2)

private lemma ptWitnessMatrix_isHermitian (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (ptWitnessMatrix M).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [ptWitnessMatrix, mul_comm]

private def ptWitness (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian (ptWitnessMatrix M) (ptWitnessMatrix_isHermitian M)

private lemma ptWitness_mem_maxSepProperCone (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ptWitness M ∈ maxSepProperCone (Fin 2) (Fin 2) := by
  rw [mem_maxSepProperCone_iff_forall_vecMulVec]
  intro x y
  let z : ℂ := ∑ i : Fin 2, ∑ j : Fin 2, M i j * star (x i) * y j
  have htr : ((ptWitness M).toMatrix *
      (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec y (star y))).trace = z * star z := by
    simp only [ptWitness, Matrix.HermFrobenius.toMatrix_ofIsHermitian, ptWitnessMatrix,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, z, star_add, star_mul', star_star]
    ring
  rw [htr, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg z

/-- `icpPsi1State` is entangled (`icpPsi1State ∉ sepProperCone (Fin 2) (Fin 2)`), witnessed by a
partial-transpose block-positive operator pairing to `-1 / 3`. -/
theorem icpPsi1State_not_mem_sepProperCone : icpPsi1State ∉ sepProperCone (Fin 2) (Fin 2) := by
  intro hsep
  let W := ptWitness ![![0, 1], ![-1, 0]]
  have hnn : 0 ≤ ⟪icpPsi1State, W⟫_ℝ :=
    mem_maxSepProperCone_iff.mp (ptWitness_mem_maxSepProperCone _) hsep
  have hval : ⟪icpPsi1State, W⟫_ℝ = -1 / 3 := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
    simp only [W, ptWitness, icpPsi1State, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      ptWitnessMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      icpPsi1Vec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul',
      RCLike.star_def, Complex.conj_ofReal, map_ofNat, map_one, map_neg, map_zero,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

/-- `icpPsi2State` is entangled (`icpPsi2State ∉ sepProperCone (Fin 2) (Fin 2)`), witnessed by a
partial-transpose block-positive operator pairing to `-2`. -/
theorem icpPsi2State_not_mem_sepProperCone : icpPsi2State ∉ sepProperCone (Fin 2) (Fin 2) := by
  intro hsep
  let W := ptWitness ![![-1, -1], ![-1, 1]]
  have hnn : 0 ≤ ⟪icpPsi2State, W⟫_ℝ :=
    mem_maxSepProperCone_iff.mp (ptWitness_mem_maxSepProperCone _) hsep
  have hval : ⟪icpPsi2State, W⟫_ℝ = -2 := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
    simp only [W, ptWitness, icpPsi2State, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      ptWitnessMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      icpPsi2Vec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  linarith

/-- Both spectral projectors lie in `maxSepProperCone (Fin 2) (Fin 2)`. -/
theorem icpPsiSet_subset_maxSepProperCone :
    ({icpPsi1State, icpPsi2State} : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) ⊆
      maxSepProperCone (Fin 2) (Fin 2) := by
  rintro X (rfl | rfl) <;> exact hermPsdCone_le_maxSepProperCone (Fin 2) (Fin 2)
    (by first | exact icpPsi1State_mem_hermPsdCone | exact icpPsi2State_mem_hermPsdCone)

/-- Intermediate state-effect space $SEP + \{\ket{\psi_1}\bra{\psi_1}, \ket{\psi_2}\bra{\psi_2}\}$
adjoining the two spectral eigenstates of $\rho_{AB}$ to the two-qubit separable theory. -/
def icpIntermediateTheory : StateEffectSpace (Matrix.HermFrobenius (Fin 2 × Fin 2)) :=
  intermediateSepTheory (Fin 2) (Fin 2) {icpPsi1State, icpPsi2State}
    icpPsiSet_subset_maxSepProperCone

/-- Unfolding formula for `icpIntermediateTheory`. -/
theorem icpIntermediateTheory_def :
    icpIntermediateTheory =
      intermediateSepTheory (Fin 2) (Fin 2) {icpPsi1State, icpPsi2State}
        icpPsiSet_subset_maxSepProperCone := by rfl

private lemma inner_icpPsi_sepBaseE1 :
    ⟪icpPsi1State, sepBaseE1⟫_ℝ = 1 / 2 ∧ ⟪icpPsi2State, sepBaseE1⟫_ℝ = 1 / 2 := by
  constructor
  all_goals
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_sepBaseE1]
    simp only [icpPsi1State, icpPsi2State, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.vecMulVec_apply, Pi.star_apply, sepBaseE1Matrix_apply, Fin.isValue, icpPsi1Vec,
      icpPsi2Vec, star_mul', RCLike.star_def, Complex.conj_ofReal, map_ofNat, map_one,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  · norm_num; ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · norm_num

private lemma mem_icpIntermediate_stateCone_of_union {X : Matrix.HermFrobenius (Fin 2 × Fin 2)}
    (hX : X ∈ sepProperCone (Fin 2) (Fin 2) ∨
      X ∈ ({icpPsi1State, icpPsi2State} : Set (Matrix.HermFrobenius (Fin 2 × Fin 2)))) :
    X ∈ icpIntermediateTheory.stateCone := by
  rw [icpIntermediateTheory_def, intermediateSepTheory_stateCone,
    ← ProperCone.innerDual_innerDual (intermediateSepCone (Fin 2) (Fin 2)
      {icpPsi1State, icpPsi2State})]
  change X ∈ ProperCone.innerDual _; rw [ProperCone.mem_innerDual]; intro E hE
  change E ∈ ProperCone.innerDual _ at hE
  rw [mem_innerDual_intermediateSepCone_iff] at hE; rw [real_inner_comm]
  rcases hX with hsep | hδ
  · exact mem_maxSepProperCone_iff.mp hE.1 hsep
  · exact hE.2 X hδ

private lemma sepTheory_isNormalizedState_to_icpIntermediate
    {X : Matrix.HermFrobenius (Fin 2 × Fin 2)}
    (hX : (sepTheory (Fin 2) (Fin 2)).IsNormalizedState X) :
    icpIntermediateTheory.IsNormalizedState X := by
  rw [StateEffectSpace.isNormalizedState_iff, sepTheory_stateCone, sepTheory_unit] at hX
  rw [StateEffectSpace.isNormalizedState_iff, icpIntermediateTheory_def,
    intermediateSepTheory_unit]
  exact ⟨mem_icpIntermediate_stateCone_of_union (Or.inl hX.1), hX.2⟩

/-- `icpMixedState` is a normalized state of `icpIntermediateTheory`. -/
theorem icpMixedState_isNormalizedState_intermediate :
    icpIntermediateTheory.IsNormalizedState icpMixedState :=
  sepTheory_isNormalizedState_to_icpIntermediate icpMixedState_isNormalizedState_sep

/-- $\{\ket{00}, \ket{++}\}$ is distinguishable inside `icpIntermediateTheory`. -/
theorem icpIntermediateTheory_sep_pair_isDistinguishable :
    icpIntermediateTheory.IsDistinguishable ![icpState00, icpStatePP] := by
  obtain ⟨hn1, hn2, _⟩ := icpPsiVec_orthonormal
  obtain ⟨_, _, hu1⟩ := rankOne_psd_and_unit hn1 (rfl : icpPsi1State = _)
  obtain ⟨_, _, hu2⟩ := rankOne_psd_and_unit hn2 (rfl : icpPsi2State = _)
  obtain ⟨hE1_1, hE1_2⟩ := inner_icpPsi_sepBaseE1
  have hE2_eq : sepBaseE2 = hermUnit (Fin 2 × Fin 2) - sepBaseE1 :=
    eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2
  have hE2 : ⟪icpPsi1State, sepBaseE2⟫_ℝ = 1 / 2 ∧ ⟪icpPsi2State, sepBaseE2⟫_ℝ = 1 / 2 := by
    constructor <;> rw [hE2_eq, inner_sub_right, real_inner_comm] <;>
      [rw [hu1, hE1_1]; rw [hu2, hE1_2]] <;> norm_num
  have hE_cone : sepBaseE1 ∈ icpIntermediateTheory.effectCone ∧
      sepBaseE2 ∈ icpIntermediateTheory.effectCone := by
    rw [icpIntermediateTheory_def, mem_intermediateSepTheory_effectCone_iff,
      mem_intermediateSepTheory_effectCone_iff]
    exact ⟨⟨sepBaseE1_mem_maxSepProperCone, fun X hX => by rcases hX with rfl | rfl <;> linarith⟩,
      ⟨sepBaseE2_mem_maxSepProperCone, fun X hX => by
        rcases hX with rfl | rfl <;> linarith [hE2.1, hE2.2]⟩⟩
  rw [StateEffectSpace.isDistinguishable_iff]
  refine ⟨fun i => sepTheory_isNormalizedState_to_icpIntermediate
      (by fin_cases i <;> exact omega12State_isNormalizedState _),
    ![sepBaseE2, sepBaseE1], icpIntermediateTheory.isMeasurement_of_mem_effectCone_sum_eq
      (fun i => by fin_cases i <;> [exact hE_cone.2; exact hE_cone.1])
      (by rw [Fin.sum_univ_two, icpIntermediateTheory_def, intermediateSepTheory_unit]
          simpa [add_comm] using sepBaseE1_add_sepBaseE2),
    fun i j => ?_⟩
  obtain ⟨h1x, h1z, h2x, h2z⟩ := sepBaseE1_E2_omega_xx_zz
  fin_cases i <;> fin_cases j <;> simp [icpState00, icpStatePP, h1x, h1z, h2x, h2z]

/-- $\{\ket{\psi_1}, \ket{\psi_2}\}$ is distinguishable inside `icpIntermediateTheory`. -/
theorem icpIntermediateTheory_spectral_pair_isDistinguishable :
    icpIntermediateTheory.IsDistinguishable ![icpPsi1State, icpPsi2State] := by
  obtain ⟨hnorm_q, M, hM_q, hδ⟩ := (StateEffectSpace.isDistinguishable_iff
    (quantumTheory (Fin 2 × Fin 2)) ![icpPsi1State, icpPsi2State]).mp
    icp_spectral_pair_isDistinguishable_quantum
  have hM_iff := ((quantumTheory (Fin 2 × Fin 2)).isMeasurement_iff M).mp hM_q
  refine (StateEffectSpace.isDistinguishable_iff icpIntermediateTheory _).mpr ⟨fun i => ?_, M,
    icpIntermediateTheory.isMeasurement_of_mem_effectCone_sum_eq (fun i => ?_) ?_, hδ⟩
  · have hi := ((quantumTheory (Fin 2 × Fin 2)).isNormalizedState_iff _).mp (hnorm_q i)
    rw [quantumTheory_unit] at hi
    rw [StateEffectSpace.isNormalizedState_iff, icpIntermediateTheory_def,
      intermediateSepTheory_unit]
    exact ⟨mem_icpIntermediate_stateCone_of_union (Or.inr (by fin_cases i <;> simp)), hi.2⟩
  · have hi := ((quantumTheory (Fin 2 × Fin 2)).isEffect_iff (M i)).mp (hM_iff.1 i)
    rw [mem_quantumTheory_effectCone_iff, ← ProperCone.mem_hermPsdCone_iff] at hi
    rw [icpIntermediateTheory_def, mem_intermediateSepTheory_effectCone_iff]
    refine ⟨hermPsdCone_le_maxSepProperCone (Fin 2) (Fin 2) hi.1, fun X hX => ?_⟩
    have hE_dual : M i ∈ ProperCone.innerDual
        (ProperCone.hermPsdCone (Fin 2 × Fin 2) : Set (Matrix.HermFrobenius (Fin 2 × Fin 2))) :=
      (ProperCone.innerDual_hermPsdCone (Fin 2 × Fin 2)).symm ▸ hi.1
    rcases hX with rfl | rfl <;> exact ProperCone.mem_innerDual.mp hE_dual
      (by first | exact icpPsi1State_mem_hermPsdCone | exact icpPsi2State_mem_hermPsdCone)
  · simpa [icpIntermediateTheory_def, intermediateSepTheory_unit, quantumTheory_unit] using
      hM_iff.2

/-- Strict Shannon entropy discrepancy $H(3/4, 1/4, 0, 0) < H(1/2, 1/2, 0, 0)$. -/
theorem icp_shannon_entropy_lt :
    InformationTheory.finiteShannonEntropy ![(3 / 4 : ℝ), 1 / 4, 0, 0] <
      InformationTheory.finiteShannonEntropy ![(1 / 2 : ℝ), 1 / 2, 0, 0] := by
  simp only [InformationTheory.finiteShannonEntropy_def, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_mul, Real.log_zero, add_zero]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (4 : ℕ))
    (by norm_num : (2 : ℝ) ^ (4 : ℕ) < (3 : ℝ) ^ (3 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlt
  have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h12, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, hlog4]; norm_num at hlt; linarith

/-- Non-uniqueness of decomposition Shannon entropy
$H(1/2, 1/2, 0, 0) \neq H(3/4, 1/4, 0, 0)$. -/
theorem icp_shannon_entropy_ne :
    InformationTheory.finiteShannonEntropy ![(1 / 2 : ℝ), 1 / 2, 0, 0] ≠
      InformationTheory.finiteShannonEntropy ![(3 / 4 : ℝ), 1 / 4, 0, 0] :=
  ne_of_gt icp_shannon_entropy_lt

/-- Within the single theory `icpIntermediateTheory`, `icpMixedState` admits two distinguishable
normalized convex decompositions with strictly different Shannon entropies. -/
theorem icpIntermediateTheory_nonunique_entropy_decompositions :
    icpIntermediateTheory.IsNormalizedState icpMixedState ∧
      (icpMixedState = (1 / 2 : ℝ) • icpState00 + (1 / 2 : ℝ) • icpStatePP ∧
        icpIntermediateTheory.IsDistinguishable ![icpState00, icpStatePP]) ∧
      (icpMixedState = (3 / 4 : ℝ) • icpPsi1State + (1 / 4 : ℝ) • icpPsi2State ∧
        icpIntermediateTheory.IsDistinguishable ![icpPsi1State, icpPsi2State]) ∧
      InformationTheory.finiteShannonEntropy ![(3 / 4 : ℝ), 1 / 4, 0, 0] <
        InformationTheory.finiteShannonEntropy ![(1 / 2 : ℝ), 1 / 2, 0, 0] :=
  ⟨icpMixedState_isNormalizedState_intermediate,
    ⟨rfl, icpIntermediateTheory_sep_pair_isDistinguishable⟩,
    ⟨icpMixedState_spectral_eq, icpIntermediateTheory_spectral_pair_isDistinguishable⟩,
    icp_shannon_entropy_lt⟩

end Papers.arxiv_2107_08675
