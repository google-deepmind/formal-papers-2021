module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarper Aydın, Sina Arefizadeh, Ceyhun
   Eksin, "Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication
   Networks", arXiv:2103.09845v1, https://arxiv.org/abs/2103.09845v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NearPotentialGame

/-!
# Definitions, Network Assumptions, and DFP Dynamics for Near-Potential Games

Formalizes the game-theoretic model, time-varying communication network assumptions, decentralized
fictitious play (DFP) update equations, and approximate equilibrium target sets from
Sarper Aydın, Sina Arefizadeh, and Ceyhun Eksin, *Decentralized Fictitious Play in Near-Potential
Games with Time-Varying Communication Networks* (`arXiv:2103.09845v1`, Sections 2–4 and Appendix).

## Main declarations

- `MixedStrategy`, `MixedProfile`, `stratDist`, `profileDist`: mixed strategy simplices and
  $\ell^1$ profile metric with boundedness and continuity properties.
- `IsPotentialGame`, `IsNearPotentialGame`: potential games and $\delta$-near-potential games
  delegating to `GameTheory`.
- `IsEmpiricalFrequencySeq`, `IsEmpiricalFrequencySeq.stratDist_succ_le`,
  `IsEmpiricalFrequencySeq.profileDist_succ_le`: empirical frequency recursion and $O(1/t)$
  step bounds.
- `TimeVaryingGraph`, `neighbors`, `persistentEdges`, `HasConnectedPersistentGraph`,
  `HasBoundedCommInterval`, `HasValidCommWeights`, `HasBoundedPotential`,
  `hasBoundedPotential_of_finite`: communication graph assumptions and potential boundedness.
- `IsDFPTrajectory`: decentralized fictitious play trajectories.
- `approxNashSet`, `maxDeviationNeg`, `potentialLevelSet`, `openNeighborhood`,
  `exists_nontrivial_dfp_instance`: approximate Nash sets $\Delta_\varepsilon$, potential target
  sets $C_{N\delta + \varepsilon}$, open neighborhoods $S_\xi$, and a joint satisfiability witness.

## Source correspondence

- Section 2, Definition 1, Definition 2 (`main.tex:136-167`):
  `IsPotentialGame`, `IsNearPotentialGame`.
- Section 3, eq. (3), eq. (5), eq. (6), eq. (7), Algorithm 1 (`main.tex:179-254`):
  `MixedStrategy`, `MixedProfile`, `IsEmpiricalFrequencySeq`, `IsDFPTrajectory`.
- Definition 4, eq. (8) (`main.tex:261-270`): `approxNashSet`.
- Assumptions 1–4 (`main.tex:276-315`): `HasConnectedPersistentGraph`,
  `HasBoundedCommInterval`, `HasValidCommWeights`, `HasBoundedPotential`.
- Eq. (18) (`main.tex:394`), eq. (27) (`appendix.tex:17`),
  eq. (29) (`appendix.tex:53`): `potentialLevelSet`, `maxDeviationNeg`,
  `openNeighborhood`.

## Formalization notes

- In Assumption 3(i) (`main.tex:292`), the uniform lower bound $w_{jl,t}^i \ge \eta$ is scoped to
  $j \neq i$ in `HasValidCommWeights`, avoiding incompatibility with $w_{ii,t}^i = 1$ and row
  stochasticity whenever an agent has a neighbor (see `ErrataExamples.lean`).
- In eq. (6) (`main.tex:221`), `IsDFPTrajectory.neighbor_succ` uses the causal time-lagged
  consensus recursion $\upsilon_{j,t+1}^i = \sum_l w_{jl,t+1}^i \upsilon_{j,t}^l$ rather than the
  printed simultaneous relation (see `ErrataExamples.lean`).
- See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_09845

section MixedStrategiesAndMetrics

variable {ι : Type*} [Fintype ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Mixed strategy space $\Delta(X)$ of probability distributions over a finite action set $X$. -/
abbrev MixedStrategy (X : Type*) := Convexity.StdSimplex ℝ X

/-- Joint mixed strategy profile space $\prod_{i \in \iota} \Delta(A_i)$. -/
abbrev MixedProfile (ι : Type*) (A : ι → Type*) := ∀ i : ι, Convexity.StdSimplex ℝ (A i)

/-- The $\ell^1$ distance $\sum_{a \in X} |s_1(a) - s_2(a)|$ between two mixed strategies on a
finite action set $X$. -/
noncomputable def stratDist {X : Type*} [Fintype X]
    (s₁ s₂ : Convexity.StdSimplex ℝ X) : ℝ :=
  ∑ a : X, |s₁.weights a - s₂.weights a|

/-- Definitional formula for `stratDist`. -/
theorem stratDist_def {X : Type*} [Fintype X] (s₁ s₂ : Convexity.StdSimplex ℝ X) :
    stratDist s₁ s₂ = ∑ a : X, |s₁.weights a - s₂.weights a| := by
  rfl

/-- Nonnegativity of `stratDist`. -/
theorem stratDist_nonneg {X : Type*} [Fintype X] (s₁ s₂ : Convexity.StdSimplex ℝ X) :
    0 ≤ stratDist s₁ s₂ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Self-distance vanishes for `stratDist`. -/
@[simp]
theorem stratDist_self {X : Type*} [Fintype X] (s : Convexity.StdSimplex ℝ X) :
    stratDist s s = 0 := by
  simp [stratDist_def]

/-- Symmetry of `stratDist`. -/
theorem stratDist_symm {X : Type*} [Fintype X] (s₁ s₂ : Convexity.StdSimplex ℝ X) :
    stratDist s₁ s₂ = stratDist s₂ s₁ := by
  simp only [stratDist_def, abs_sub_comm]

/-- Triangle inequality for `stratDist`. -/
theorem stratDist_triangle {X : Type*} [Fintype X]
    (s₁ s₂ s₃ : Convexity.StdSimplex ℝ X) :
    stratDist s₁ s₃ ≤ stratDist s₁ s₂ + stratDist s₂ s₃ := by
  simp only [stratDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact abs_sub_le (s₁.weights a) (s₂.weights a) (s₃.weights a)

/-- `stratDist s₁ s₂ = 0` if and only if `s₁ = s₂`. -/
theorem stratDist_eq_zero_iff {X : Type*} [Fintype X]
    {s₁ s₂ : Convexity.StdSimplex ℝ X} :
    stratDist s₁ s₂ = 0 ↔ s₁ = s₂ := by
  rw [stratDist_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext a
  have ha := h a (Finset.mem_univ a)
  exact sub_eq_zero.mp (abs_eq_zero.mp ha)

/-- Uniform upper bound `stratDist s₁ s₂ ≤ 2` on the probability simplex. -/
theorem stratDist_le_two {X : Type*} [Fintype X] (s₁ s₂ : Convexity.StdSimplex ℝ X) :
    stratDist s₁ s₂ ≤ 2 := by
  calc
    stratDist s₁ s₂ = ∑ a : X, |s₁.weights a - s₂.weights a| := rfl
    _ ≤ ∑ a : X, (s₁.weights a + s₂.weights a) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        calc
          |s₁.weights a - s₂.weights a| ≤ |s₁.weights a| + |s₂.weights a| := abs_sub _ _
          _ = s₁.weights a + s₂.weights a := by
              rw [abs_of_nonneg (s₁.nonneg a), abs_of_nonneg (s₂.nonneg a)]
    _ = (∑ a : X, s₁.weights a) + ∑ a : X, s₂.weights a := Finset.sum_add_distrib
    _ = 1 + 1 := by simp
    _ = 2 := by norm_num

/-- Every coordinate difference $|s_1(a) - s_2(a)|$ is bounded by `stratDist s₁ s₂`. -/
theorem abs_weights_sub_le_stratDist {X : Type*} [Fintype X]
    (s₁ s₂ : Convexity.StdSimplex ℝ X) (a : X) :
    |s₁.weights a - s₂.weights a| ≤ stratDist s₁ s₂ :=
  Finset.single_le_sum (fun b _ ↦ abs_nonneg (s₁.weights b - s₂.weights b)) (Finset.mem_univ a)

/-- Sum of per-player $\ell^1$ distances between two joint mixed strategy profiles. -/
noncomputable def profileDist (σ₁ σ₂ : MixedProfile ι A) : ℝ :=
  ∑ i : ι, stratDist (σ₁ i) (σ₂ i)

/-- Definitional formula for `profileDist`. -/
theorem profileDist_def (σ₁ σ₂ : MixedProfile ι A) :
    profileDist σ₁ σ₂ = ∑ i : ι, stratDist (σ₁ i) (σ₂ i) := by
  rfl

/-- Nonnegativity of `profileDist`. -/
theorem profileDist_nonneg (σ₁ σ₂ : MixedProfile ι A) :
    0 ≤ profileDist σ₁ σ₂ :=
  Finset.sum_nonneg fun i _ ↦ stratDist_nonneg (σ₁ i) (σ₂ i)

/-- Self-distance vanishes for `profileDist`. -/
@[simp]
theorem profileDist_self (σ : MixedProfile ι A) :
    profileDist σ σ = 0 := by
  simp [profileDist_def]

/-- Symmetry of `profileDist`. -/
theorem profileDist_symm (σ₁ σ₂ : MixedProfile ι A) :
    profileDist σ₁ σ₂ = profileDist σ₂ σ₁ := by
  simp only [profileDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ stratDist_symm (σ₁ i) (σ₂ i)

/-- Triangle inequality for `profileDist`. -/
theorem profileDist_triangle (σ₁ σ₂ σ₃ : MixedProfile ι A) :
    profileDist σ₁ σ₃ ≤ profileDist σ₁ σ₂ + profileDist σ₂ σ₃ := by
  simp only [profileDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ stratDist_triangle (σ₁ i) (σ₂ i) (σ₃ i)

/-- `profileDist σ₁ σ₂ = 0` if and only if `σ₁ = σ₂`. -/
theorem profileDist_eq_zero_iff {σ₁ σ₂ : MixedProfile ι A} :
    profileDist σ₁ σ₂ = 0 ↔ σ₁ = σ₂ := by
  rw [profileDist_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ stratDist_nonneg (σ₁ i) (σ₂ i))]
  refine ⟨fun h ↦ funext fun i ↦ stratDist_eq_zero_iff.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by subst h; simp⟩

/-- Uniform upper bound `profileDist σ₁ σ₂ ≤ 2 * Fintype.card ι`. -/
theorem profileDist_le_two_mul_card (σ₁ σ₂ : MixedProfile ι A) :
    profileDist σ₁ σ₂ ≤ 2 * (Fintype.card ι : ℝ) := by
  calc
    profileDist σ₁ σ₂ = ∑ i : ι, stratDist (σ₁ i) (σ₂ i) := rfl
    _ ≤ ∑ _i : ι, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ stratDist_le_two (σ₁ i) (σ₂ i)
    _ = 2 * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Every coordinate difference $|\sigma_{1,i}(a) - \sigma_{2,i}(a)|$ is bounded by
`profileDist σ₁ σ₂`. -/
theorem abs_weights_sub_le_profileDist (σ₁ σ₂ : MixedProfile ι A) (i : ι) (a : A i) :
    |(σ₁ i).weights a - (σ₂ i).weights a| ≤ profileDist σ₁ σ₂ :=
  (abs_weights_sub_le_stratDist (σ₁ i) (σ₂ i) a).trans
    (Finset.single_le_sum (fun j _ ↦ stratDist_nonneg (σ₁ j) (σ₂ j)) (Finset.mem_univ i))

/-- Continuity of `profileDist σ₀` in the second argument. -/
theorem continuous_profileDist_right (σ₀ : MixedProfile ι A) :
    Continuous (fun σ : MixedProfile ι A ↦ profileDist σ₀ σ) := by
  unfold profileDist stratDist
  fun_prop

end MixedStrategiesAndMetrics

section GameDefinitions

/-- Potential game (Definition 1, eq. (1)): $u$ admits an exact potential $\Phi$. -/
def IsPotentialGame {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ) : Prop :=
  GameTheory.IsExactPotential u Φ

/-- Definitional equality for `IsPotentialGame`. -/
theorem isPotentialGame_def {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ) :
    IsPotentialGame u Φ = GameTheory.IsExactPotential u Φ := by
  rfl

/-- Logical characterization of `IsPotentialGame`. -/
@[simp, grind =]
theorem isPotentialGame_iff {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} :
    IsPotentialGame u Φ ↔ GameTheory.IsExactPotential u Φ :=
  Iff.rfl

/-- $\delta$-Near-potential game (Definition 3): $u$ is within maximum pairwise difference $\delta$
of an exact potential game $\hat{u}$ with potential $\Phi$. -/
def IsNearPotentialGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    (u : ι → (∀ j, A j) → ℝ) (δ : ℝ) : Prop :=
  GameTheory.IsNearPotential u δ

/-- Definitional equality for `IsNearPotentialGame`. -/
theorem isNearPotentialGame_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    (u : ι → (∀ j, A j) → ℝ) (δ : ℝ) :
    IsNearPotentialGame u δ = GameTheory.IsNearPotential u δ := by
  rfl

/-- Logical characterization of `IsNearPotentialGame`. -/
@[simp, grind =]
theorem isNearPotentialGame_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {u : ι → (∀ j, A j) → ℝ} {δ : ℝ} :
    IsNearPotentialGame u δ ↔ GameTheory.IsNearPotential u δ :=
  Iff.rfl

end GameDefinitions

section EmpiricalFrequencies

/-- Empirical frequency recursion (eq. (5)):
$f_{i,t+1} = \frac{t}{t+1} f_{i,t} + \frac{1}{t+1} \sigma_{i,t+1}$ for every $t \ge 0$. -/
def IsEmpiricalFrequencySeq {ι : Type*} {A : ι → Type*}
    (f σ : ℕ → MixedProfile ι A) : Prop :=
  ∀ (t : ℕ) (i : ι) (a : A i),
    (f (t + 1) i).weights a =
      ((t : ℝ) / ((t : ℝ) + 1)) * (f t i).weights a +
        (1 / ((t : ℝ) + 1)) * (σ (t + 1) i).weights a

/-- Definitional equality for `IsEmpiricalFrequencySeq`. -/
theorem isEmpiricalFrequencySeq_def {ι : Type*} {A : ι → Type*}
    (f σ : ℕ → MixedProfile ι A) :
    IsEmpiricalFrequencySeq f σ =
      (∀ (t : ℕ) (i : ι) (a : A i),
        (f (t + 1) i).weights a =
          ((t : ℝ) / ((t : ℝ) + 1)) * (f t i).weights a +
            (1 / ((t : ℝ) + 1)) * (σ (t + 1) i).weights a) := by
  rfl

/-- Logical characterization of `IsEmpiricalFrequencySeq`. -/
@[grind =]
theorem isEmpiricalFrequencySeq_iff {ι : Type*} {A : ι → Type*}
    {f σ : ℕ → MixedProfile ι A} :
    IsEmpiricalFrequencySeq f σ ↔
      ∀ (t : ℕ) (i : ι) (a : A i),
        (f (t + 1) i).weights a =
          ((t : ℝ) / ((t : ℝ) + 1)) * (f t i).weights a +
            (1 / ((t : ℝ) + 1)) * (σ (t + 1) i).weights a :=
  Iff.rfl

/-- Coordinate increment identity
$f_{i,t+1}(a) - f_{i,t}(a) = \frac{1}{t+1}(\sigma_{i,t+1}(a) - f_{i,t}(a))$. -/
theorem IsEmpiricalFrequencySeq.sub_weights {ι : Type*} {A : ι → Type*}
    {f σ : ℕ → MixedProfile ι A}
    (hf : IsEmpiricalFrequencySeq f σ) (t : ℕ) (i : ι) (a : A i) :
    (f (t + 1) i).weights a - (f t i).weights a =
      (1 / ((t : ℝ) + 1)) * ((σ (t + 1) i).weights a - (f t i).weights a) := by
  have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [hf t i a]
  field_simp [ht1]
  ring

/-- Per-agent $\ell^1$ step bound $\mathrm{stratDist}(f_{i,t+1}, f_{i,t}) \le \frac{2}{t+1}$. -/
theorem IsEmpiricalFrequencySeq.stratDist_succ_le {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] {f σ : ℕ → MixedProfile ι A}
    (hf : IsEmpiricalFrequencySeq f σ) (t : ℕ) (i : ι) :
    stratDist (f (t + 1) i) (f t i) ≤ 2 / ((t : ℝ) + 1) := by
  have ht1 : 0 < (t : ℝ) + 1 := by positivity
  calc
    stratDist (f (t + 1) i) (f t i)
      = ∑ a : A i, |(1 / ((t : ℝ) + 1)) * ((σ (t + 1) i).weights a - (f t i).weights a)| := by
          simp only [stratDist_def, hf.sub_weights t i]
    _ = (1 / ((t : ℝ) + 1)) * stratDist (σ (t + 1) i) (f t i) := by
          simp only [abs_mul, abs_of_pos (one_div_pos.mpr ht1), stratDist_def, Finset.mul_sum]
    _ ≤ (1 / ((t : ℝ) + 1)) * 2 :=
          mul_le_mul_of_nonneg_left (stratDist_le_two _ _) (one_div_nonneg.mpr ht1.le)
    _ = 2 / ((t : ℝ) + 1) := by ring

/-- Joint profile $\ell^1$ step bound $\mathrm{profileDist}(f_{t+1}, f_t) \le \frac{2 N}{t+1}$. -/
theorem IsEmpiricalFrequencySeq.profileDist_succ_le {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {f σ : ℕ → MixedProfile ι A}
    (hf : IsEmpiricalFrequencySeq f σ) (t : ℕ) :
    profileDist (f (t + 1)) (f t) ≤ (2 * (Fintype.card ι : ℝ)) / ((t : ℝ) + 1) := by
  calc
    profileDist (f (t + 1)) (f t)
      = ∑ i : ι, stratDist (f (t + 1) i) (f t i) := rfl
    _ ≤ ∑ _i : ι, (2 / ((t : ℝ) + 1)) :=
        Finset.sum_le_sum fun i _ ↦ hf.stratDist_succ_le t i
    _ = (2 * (Fintype.card ι : ℝ)) / ((t : ℝ) + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Equivalence between the recursive empirical frequency update (eq. (5))
and the Cesàro average $f_{i,t}(a) = \frac{1}{t}\sum_{\tau=1}^t \sigma_{i,\tau}(a)$ for all
$t \ge 1$. -/
theorem isEmpiricalFrequencySeq_iff_cesaro {ι : Type*} {A : ι → Type*}
    {f σ : ℕ → MixedProfile ι A} :
    IsEmpiricalFrequencySeq f σ ↔
      ∀ (t : ℕ), 1 ≤ t → ∀ (i : ι) (a : A i),
        (f t i).weights a =
          (1 / (t : ℝ)) * ∑ τ ∈ Finset.Icc 1 t, (σ τ i).weights a := by
  refine ⟨fun hf t ht i a ↦ ?_, fun hces t i a ↦ ?_⟩
  · induction t, ht using Nat.le_induction with
    | base =>
      have h0 := hf 0 i a
      simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, one_div, inv_one, one_mul,
        Nat.cast_one, Finset.Icc_self, Finset.sum_singleton] at h0 ⊢
      exact h0
    | succ t ht ih =>
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp ht)
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext τ
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : t + 1 ∉ Finset.Icc 1 t := by simp
      rw [hf t i a, ih, hIcc, Finset.sum_insert hnotmem]
      push_cast
      field_simp [ht_pos.ne', ht1_pos.ne']
      ring
  · cases t with
    | zero =>
      have h1 := hces 1 le_rfl i a
      simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, one_div, inv_one, one_mul,
        Nat.cast_one, Finset.Icc_self, Finset.sum_singleton] at h1 ⊢
      exact h1
    | succ t =>
      have ht1 : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
      have ht2 : 1 ≤ t + 2 := Nat.succ_le_succ (Nat.zero_le (t + 1))
      have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr ht1
      have ht2_pos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr ht2
      have hIcc : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
        ext τ
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : t + 2 ∉ Finset.Icc 1 (t + 1) := by simp
      rw [hces (t + 2) ht2 i a, hces (t + 1) ht1 i a, hIcc, Finset.sum_insert hnotmem]
      push_cast
      field_simp [ht1_pos.ne', ht2_pos.ne']
      ring

/-- Explicit Cesàro average formula $f_{i,t}(a) = \frac{1}{t}\sum_{\tau=1}^t \sigma_{i,\tau}(a)$
for $t \ge 1$. -/
theorem IsEmpiricalFrequencySeq.weights_eq_div_sum_Icc {ι : Type*} {A : ι → Type*}
    {f σ : ℕ → MixedProfile ι A} (hf : IsEmpiricalFrequencySeq f σ)
    {t : ℕ} (ht : 1 ≤ t) (i : ι) (a : A i) :
    (f t i).weights a =
      (1 / (t : ℝ)) * ∑ τ ∈ Finset.Icc 1 t, (σ τ i).weights a :=
  isEmpiricalFrequencySeq_iff_cesaro.mp hf t ht i a

end EmpiricalFrequencies

section NetworkAndDFP

/-- Sequence of directed communication edge sets $\mathcal{E}_t \subseteq \iota \times \iota$. -/
abbrev TimeVaryingGraph (ι : Type*) := ℕ → Set (ι × ι)

/-- Time-$t$ neighborhood $\mathcal{N}_{i,t} = \{l \mid (i, l) \in \mathcal{E}_t\}$. -/
def neighbors {ι : Type*} (E : TimeVaryingGraph ι) (i : ι) (t : ℕ) : Set ι :=
  {l : ι | (i, l) ∈ E t}

/-- Membership in `neighbors E i t`. -/
@[simp, grind =]
theorem mem_neighbors_iff {ι : Type*} {E : TimeVaryingGraph ι} {i l : ι} {t : ℕ} :
    l ∈ neighbors E i t ↔ (i, l) ∈ E t :=
  Iff.rfl

/-- Persistent edge set
$\mathcal{E}_\infty = \{(i, j) \mid (i, j) \in \mathcal{E}_t \text{ for infinitely many } t\}$. -/
def persistentEdges {ι : Type*} (E : TimeVaryingGraph ι) : Set (ι × ι) :=
  {e : ι × ι | {t : ℕ | e ∈ E t}.Infinite}

/-- Membership in `persistentEdges E`. -/
@[simp, grind =]
theorem mem_persistentEdges_iff {ι : Type*} {E : TimeVaryingGraph ι} {e : ι × ι} :
    e ∈ persistentEdges E ↔ {t : ℕ | e ∈ E t}.Infinite :=
  Iff.rfl

/-- Assumption 1 (`main.tex:276-278`): the persistent communication graph
$(\iota, \mathcal{E}_\infty)$ is strongly connected (every agent $j$ has a directed path to
every agent $i$ in $\mathcal{E}_\infty$). -/
def HasConnectedPersistentGraph {ι : Type*} (E : TimeVaryingGraph ι) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ persistentEdges E) i j

/-- Definitional equality for `HasConnectedPersistentGraph`. -/
theorem hasConnectedPersistentGraph_def {ι : Type*} (E : TimeVaryingGraph ι) :
    HasConnectedPersistentGraph E =
      (∀ i j : ι, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ persistentEdges E) i j) := by
  rfl

/-- Logical characterization of `HasConnectedPersistentGraph`. -/
theorem hasConnectedPersistentGraph_iff {ι : Type*} {E : TimeVaryingGraph ι} :
    HasConnectedPersistentGraph E ↔
      ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ persistentEdges E) i j :=
  Iff.rfl

/-- Assumption 2 (`main.tex:282-284`): every persistent edge $(i, j) \in \mathcal{E}_\infty$
appears at least once in every window $\{t, \dots, t + T_B - 1\}$ for $t \ge 1$ ($T_B > 0$). -/
def HasBoundedCommInterval {ι : Type*} (E : TimeVaryingGraph ι) (TB : ℕ) : Prop :=
  0 < TB ∧ ∀ e ∈ persistentEdges E, ∀ t : ℕ, 1 ≤ t → ∃ τ < TB, e ∈ E (t + τ)

/-- Definitional equality for `HasBoundedCommInterval`. -/
theorem hasBoundedCommInterval_def {ι : Type*} (E : TimeVaryingGraph ι) (TB : ℕ) :
    HasBoundedCommInterval E TB =
      (0 < TB ∧ ∀ e ∈ persistentEdges E, ∀ t : ℕ, 1 ≤ t → ∃ τ < TB, e ∈ E (t + τ)) := by
  rfl

/-- Logical characterization of `HasBoundedCommInterval`. -/
theorem hasBoundedCommInterval_iff {ι : Type*} {E : TimeVaryingGraph ι} {TB : ℕ} :
    HasBoundedCommInterval E TB ↔
      0 < TB ∧ ∀ e ∈ persistentEdges E, ∀ t : ℕ, 1 ≤ t → ∃ τ < TB, e ∈ E (t + τ) :=
  Iff.rfl

/-- Assumption 3 (`main.tex:289-296`): for $j \neq i$, communication weights $w_{jl,t}^i$
are supported on $\mathcal{N}_{i,t} \cup \{i\}$ with uniform positive lower bound $\eta \in (0, 1)$,
while for $j = i$, $w_{il,t}^i = \mathbf{1}_{l = i}$; all rows sum to $1$. -/
def HasValidCommWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : TimeVaryingGraph ι) (w : ℕ → ι → ι → ι → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ η < 1 ∧
    ∀ (t : ℕ) (j i : ι),
      (∀ l : ι, j ≠ i → (l ∈ neighbors E i t ∨ l = i) → η ≤ w t j i l) ∧
      (∀ l : ι, j ≠ i → ¬ (l ∈ neighbors E i t ∨ l = i) → w t j i l = 0) ∧
      (∀ l : ι, j = i → w t j i l = if l = i then 1 else 0) ∧
      (∑ l : ι, w t j i l = 1)

/-- Definitional equality for `HasValidCommWeights`. -/
theorem hasValidCommWeights_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : TimeVaryingGraph ι) (w : ℕ → ι → ι → ι → ℝ) (η : ℝ) :
    HasValidCommWeights E w η =
      (0 < η ∧ η < 1 ∧
        ∀ (t : ℕ) (j i : ι),
          (∀ l : ι, j ≠ i → (l ∈ neighbors E i t ∨ l = i) → η ≤ w t j i l) ∧
          (∀ l : ι, j ≠ i → ¬ (l ∈ neighbors E i t ∨ l = i) → w t j i l = 0) ∧
          (∀ l : ι, j = i → w t j i l = if l = i then 1 else 0) ∧
          (∑ l : ι, w t j i l = 1)) := by
  rfl

/-- Logical characterization of `HasValidCommWeights`. -/
theorem hasValidCommWeights_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ} :
    HasValidCommWeights E w η ↔
      0 < η ∧ η < 1 ∧
        ∀ (t : ℕ) (j i : ι),
          (∀ l : ι, j ≠ i → (l ∈ neighbors E i t ∨ l = i) → η ≤ w t j i l) ∧
          (∀ l : ι, j ≠ i → ¬ (l ∈ neighbors E i t ∨ l = i) → w t j i l = 0) ∧
          (∀ l : ι, j = i → w t j i l = if l = i then 1 else 0) ∧
          (∑ l : ι, w t j i l = 1) :=
  Iff.rfl

/-- Assumption 4 (`main.tex:313-315`): the mixed potential function
$\Phi_{\mathrm{mix}} : \Delta\mathcal{A}^N \to \mathbb{R}$ is bounded below and above. -/
def HasBoundedPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (Φ : (∀ j, A j) → ℝ) : Prop :=
  BddBelow (Set.range (GameTheory.mixedPotential Φ)) ∧
    BddAbove (Set.range (GameTheory.mixedPotential Φ))

/-- Definitional equality for `HasBoundedPotential`. -/
theorem hasBoundedPotential_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (Φ : (∀ j, A j) → ℝ) :
    HasBoundedPotential Φ =
      (BddBelow (Set.range (GameTheory.mixedPotential Φ)) ∧
        BddAbove (Set.range (GameTheory.mixedPotential Φ))) := by
  rfl

/-- Logical characterization of `HasBoundedPotential`. -/
theorem hasBoundedPotential_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {Φ : (∀ j, A j) → ℝ} :
    HasBoundedPotential Φ ↔
      BddBelow (Set.range (GameTheory.mixedPotential Φ)) ∧
        BddAbove (Set.range (GameTheory.mixedPotential Φ)) :=
  Iff.rfl

/-- On any finite game, `GameTheory.mixedPotential Φ` is automatically bounded below and above. -/
theorem hasBoundedPotential_of_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (Φ : (∀ j, A j) → ℝ) :
    HasBoundedPotential Φ := by
  classical
  let M : ℝ := ∑ a : ∀ j, A j, |Φ a|
  have hbound : ∀ σ : MixedProfile ι A, |GameTheory.mixedPotential Φ σ| ≤ M := by
    intro σ
    calc
      |GameTheory.mixedPotential Φ σ|
        = |∑ a : ∀ j, A j, (∏ j, (σ j).weights (a j)) * Φ a| := rfl
      _ ≤ ∑ a : ∀ j, A j, |(∏ j, (σ j).weights (a j)) * Φ a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : ∀ j, A j, |Φ a| := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hprod0 : 0 ≤ ∏ j, (σ j).weights (a j) :=
            Finset.prod_nonneg fun j _ ↦ (σ j).nonneg (a j)
          have hprod1 : ∏ j, (σ j).weights (a j) ≤ 1 := by
            have hsub : ∀ s : Finset ι, ∏ j ∈ s, (σ j).weights (a j) ≤ 1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert j s hj ih =>
                rw [Finset.prod_insert hj]
                have hj1 : (σ j).weights (a j) ≤ 1 := by
                  calc
                    (σ j).weights (a j) ≤ ∑ b : A j, (σ j).weights b :=
                      Finset.single_le_sum (fun b _ ↦ (σ j).nonneg b) (Finset.mem_univ _)
                    _ = 1 := by simp
                exact (mul_le_mul_of_nonneg_right hj1
                  (Finset.prod_nonneg fun k _ ↦ (σ k).nonneg (a k))).trans (by simpa using ih)
            exact hsub Finset.univ
          rw [abs_mul, abs_of_nonneg hprod0]
          exact mul_le_of_le_one_left (abs_nonneg _) hprod1
  refine ⟨⟨-M, ?_⟩, ⟨M, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact neg_le.mp ((neg_le_abs _).trans (hbound σ))
  · rintro _ ⟨σ, rfl⟩
    exact (le_abs_self _).trans (hbound σ)

/-- Decentralized Fictitious Play (DFP) trajectory predicate (Algorithm 1):
1. Empirical frequencies evolve via eq. (5);
2. Each agent's local self-estimate equals its true frequency ($\upsilon_{i,t}^i = f_{i,t}$);
3. For $j \neq i$, local estimates update via weighted averaging (eq. (6));
4. Each agent's action $\sigma_{i,t+1}$ maximizes its expected utility given its local estimates
   $\upsilon_{-i,t+1}^i = \{\upsilon_{j,t}^i\}_{j \neq i}$ (eq. (7)). -/
structure IsDFPTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (w : ℕ → ι → ι → ι → ℝ)
    (f : ℕ → MixedProfile ι A) (υ : ℕ → ι → MixedProfile ι A)
    (σ : ℕ → MixedProfile ι A) : Prop where
  /-- Empirical frequencies obey the Cesàro recursion (eq. (5)). -/
  empirical : IsEmpiricalFrequencySeq f σ
  /-- Initial self-estimates match initial empirical frequencies ($\upsilon_{i,0}^i = f_{i,0}$). -/
  self_zero : ∀ i : ι, υ 0 i i = f 0 i
  /-- At every step $t + 1$, agent $i$'s local estimate of its own frequency equals $f_{i,t+1}$. -/
  self_succ : ∀ (t : ℕ) (i : ι), υ (t + 1) i i = f (t + 1) i
  /-- For $j \neq i$, agent $i$ updates $\upsilon_{j,t+1}^i$ as a weighted average of neighbors'
  estimates (eq. (6)). -/
  neighbor_succ : ∀ (t : ℕ) (i j : ι) (a : A j),
    j ≠ i → (υ (t + 1) i j).weights a = ∑ l : ι, w (t + 1) j i l * (υ t l j).weights a
  /-- At step $t + 1$, agent $i$ selects a best response $\sigma_{i,t+1}$ against its local
  estimates (eq. (7)). -/
  bestResponse : ∀ (t : ℕ) (i : ι),
    GameTheory.IsBestResponse (GameTheory.mixedPayoff u) i (υ t i) (σ (t + 1) i)

end NetworkAndDFP

section TargetSets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Set of $\varepsilon$-mixed Nash equilibria $\Delta_\varepsilon \subseteq \Delta\mathcal{A}^N$
(Definition 4, eq. (8)). -/
def approxNashSet (u : ι → (∀ j, A j) → ℝ) (ε : ℝ) : Set (MixedProfile ι A) :=
  {σ : MixedProfile ι A | GameTheory.IsEpsMixedNashEquilibrium u ε σ}

/-- Membership in `approxNashSet u ε`. -/
@[simp, grind =]
theorem mem_approxNashSet_iff {u : ι → (∀ j, A j) → ℝ} {ε : ℝ} {σ : MixedProfile ι A} :
    σ ∈ approxNashSet u ε ↔ GameTheory.IsEpsMixedNashEquilibrium u ε σ :=
  Iff.rfl

/-- Monotonicity of `approxNashSet u ε` in $\varepsilon$. -/
theorem approxNashSet_mono {u : ι → (∀ j, A j) → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    approxNashSet u ε₁ ⊆ approxNashSet u ε₂ :=
  fun _ hσ ↦ hσ.mono hε

/-- Compactness of `approxNashSet u ε`. -/
theorem isCompact_approxNashSet (u : ι → (∀ j, A j) → ℝ) (ε : ℝ) :
    IsCompact (approxNashSet u ε) :=
  GameTheory.isCompact_setOf_isEpsMixedNashEquilibrium u ε

/-- Nonemptiness of `approxNashSet u ε` for every $\varepsilon \ge 0$ when every action set is
nonempty. -/
theorem nonempty_approxNashSet [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (approxNashSet u ε).Nonempty :=
  GameTheory.nonempty_setOf_isEpsMixedNashEquilibrium u hε

/-- Negative maximum unilateral deviation gain $\psi(\sigma)$ (eq. (27)). -/
noncomputable def maxDeviationNeg (u : ι → (∀ j, A j) → ℝ) (σ : MixedProfile ι A) : ℝ :=
  GameTheory.regretDeviationFunction u σ

/-- Definitional equality for `maxDeviationNeg`. -/
theorem maxDeviationNeg_def (u : ι → (∀ j, A j) → ℝ) (σ : MixedProfile ι A) :
    maxDeviationNeg u σ = GameTheory.regretDeviationFunction u σ := by
  rfl

/-- Characterization of $\Delta_\varepsilon$ via $\psi(\sigma) \ge -\varepsilon$. -/
theorem mem_approxNashSet_iff_maxDeviationNeg_ge_neg [Nonempty (Σ i : ι, A i)]
    {u : ι → (∀ j, A j) → ℝ} {ε : ℝ} {σ : MixedProfile ι A} :
    σ ∈ approxNashSet u ε ↔ -ε ≤ maxDeviationNeg u σ :=
  GameTheory.isEpsMixedNashEquilibrium_iff_regretDeviationFunction_ge_neg

/-- Potential level set $C_{N\delta + \varepsilon}$ (eq. (18)): profiles whose mixed
potential is at least $\inf_{y \in \Delta_{N\delta + \varepsilon}} \Phi_{\mathrm{mix}}(y)$. -/
def potentialLevelSet (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ)
    (δ ε : ℝ) : Set (MixedProfile ι A) :=
  {σ : MixedProfile ι A |
    sInf (GameTheory.mixedPotential Φ '' approxNashSet u ((Fintype.card ι : ℝ) * δ + ε)) ≤
      GameTheory.mixedPotential Φ σ}

/-- Membership in `potentialLevelSet u Φ δ ε`. -/
@[simp, grind =]
theorem mem_potentialLevelSet_iff {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ}
    {δ ε : ℝ} {σ : MixedProfile ι A} :
    σ ∈ potentialLevelSet u Φ δ ε ↔
      sInf (GameTheory.mixedPotential Φ '' approxNashSet u ((Fintype.card ι : ℝ) * δ + ε)) ≤
        GameTheory.mixedPotential Φ σ :=
  Iff.rfl

/-- Closedness of the potential level set $C_{N\delta + \varepsilon}$ (`appendix.tex:51`). -/
theorem isClosed_potentialLevelSet (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ)
    (δ ε : ℝ) :
    IsClosed (potentialLevelSet u Φ δ ε) :=
  isClosed_le continuous_const (GameTheory.continuous_mixedPotential Φ)

/-- Every $(N\delta + \varepsilon)$-approximate Nash equilibrium belongs to
$C_{N\delta + \varepsilon}$. -/
theorem approxNashSet_subset_potentialLevelSet
    (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ) (δ ε : ℝ) :
    approxNashSet u ((Fintype.card ι : ℝ) * δ + ε) ⊆ potentialLevelSet u Φ δ ε := by
  intro σ hσ
  have hcomp : IsCompact
      (GameTheory.mixedPotential Φ '' approxNashSet u ((Fintype.card ι : ℝ) * δ + ε)) :=
    (isCompact_approxNashSet u _).image (GameTheory.continuous_mixedPotential Φ)
  exact csInf_le hcomp.bddBelow (Set.mem_image_of_mem _ hσ)

/-- Nonemptiness of $C_{N\delta + \varepsilon}$ whenever $0 \le N\delta + \varepsilon$ and every
player has at least one action. -/
theorem nonempty_potentialLevelSet [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ) {δ ε : ℝ}
    (hnonneg : 0 ≤ (Fintype.card ι : ℝ) * δ + ε) :
    (potentialLevelSet u Φ δ ε).Nonempty :=
  (nonempty_approxNashSet u hnonneg).mono (approxNashSet_subset_potentialLevelSet u Φ δ ε)

/-- Open $\xi$-neighborhood
$S_\xi := \{\sigma \in \Delta\mathcal{A}^N \mid \exists y \in C_{N\delta},\,
\mathrm{profileDist}(\sigma, y) < \xi\}$ (eq. (29)). -/
def openNeighborhood (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ)
    (δ ξ : ℝ) : Set (MixedProfile ι A) :=
  {σ : MixedProfile ι A | ∃ y ∈ potentialLevelSet u Φ δ 0, profileDist σ y < ξ}

/-- Membership in `openNeighborhood u Φ δ ξ`. -/
@[simp, grind =]
theorem mem_openNeighborhood_iff {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ}
    {δ ξ : ℝ} {σ : MixedProfile ι A} :
    σ ∈ openNeighborhood u Φ δ ξ ↔
      ∃ y ∈ potentialLevelSet u Φ δ 0, profileDist σ y < ξ :=
  Iff.rfl

end TargetSets

section NonVacuityWitness

/-- Joint satisfiability witness on a non-degenerate two-player, two-action coordination game
over a bidirectional two-node network: all standing network, weight, near-potential, boundedness,
and DFP trajectory hypotheses hold simultaneously. -/
theorem exists_nontrivial_dfp_instance :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ)
      (E : TimeVaryingGraph (Fin 2)) (w : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (f : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2))
      (υ : ℕ → Fin 2 → MixedProfile (Fin 2) (fun _ ↦ Fin 2))
      (σ : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2)),
      IsNearPotentialGame u 0 ∧
      HasConnectedPersistentGraph E ∧
      HasBoundedCommInterval E 1 ∧
      HasValidCommWeights E w (1 / 2) ∧
      HasBoundedPotential Φ ∧
      IsDFPTrajectory u w f υ σ := by
  let Φ : (Fin 2 → Fin 2) → ℝ := fun a ↦ if a 0 = a 1 then 1 else 0
  let u : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun _ ↦ Φ
  let E : TimeVaryingGraph (Fin 2) := fun _ ↦ {(0, 1), (1, 0)}
  let w : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun _ j i l ↦ if j = i then (if l = i then 1 else 0) else 1 / 2
  let s₀ : MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ ↦ Convexity.StdSimplex.single 0
  let f : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ ↦ s₀
  let υ : ℕ → Fin 2 → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ _ ↦ s₀
  let σ : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ ↦ s₀
  refine ⟨u, Φ, E, w, f, υ, σ, ?_, ?_, ?_, ?_, hasBoundedPotential_of_finite Φ, ?_⟩
  · rw [isNearPotentialGame_iff]
    refine ⟨u, Φ, fun _ _ _ ↦ rfl, by simp⟩
  · have hpers : ∀ e ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)), e ∈ persistentEdges E := by
      intro e he
      rw [mem_persistentEdges_iff]
      have heq : {t : ℕ | e ∈ E t} = Set.univ := by
        ext t; simp [E, he]
      rw [heq]
      exact Set.infinite_univ
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (hpers (0, 1) (by simp))
    · exact Relation.ReflTransGen.single (hpers (1, 0) (by simp))
    · exact Relation.ReflTransGen.refl
  · refine ⟨Nat.zero_lt_one, fun e he t _ ↦ ⟨0, Nat.zero_lt_one, ?_⟩⟩
    rw [mem_persistentEdges_iff] at he
    obtain ⟨t₀, ht₀⟩ := he.nonempty
    simpa [E] using ht₀
  · refine ⟨by norm_num, by norm_num, fun t j i ↦ ?_⟩
    fin_cases j <;> fin_cases i
    · refine ⟨fun l hne _ ↦ (hne rfl).elim, fun l hne _ ↦ (hne rfl).elim,
        fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
    · refine ⟨fun l _ _ ↦ by fin_cases l <;> simp [w],
        fun l _ hl ↦ by fin_cases l <;> simp [E, neighbors] at hl,
        fun _ hji ↦ by simp at hji, by simp [w]⟩
    · refine ⟨fun l _ _ ↦ by fin_cases l <;> simp [w],
        fun l _ hl ↦ by fin_cases l <;> simp [E, neighbors] at hl,
        fun _ hji ↦ by simp at hji, by simp [w]⟩
    · refine ⟨fun l hne _ ↦ (hne rfl).elim, fun l hne _ ↦ (hne rfl).elim,
        fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
  · refine
      { empirical := fun t i a ↦ ?_
        self_zero := fun _ ↦ rfl
        self_succ := fun _ _ ↦ rfl
        neighbor_succ := fun t i j a hji ↦ ?_
        bestResponse := fun t i z ↦ ?_ }
    · have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
      simp only [f, σ]
      field_simp [ht1]
    · fin_cases i <;> fin_cases j <;> simp at hji
      · simp [υ, w, s₀]
      · simp [υ, w, s₀]
    · have hbase : Function.update (υ t i) i (σ (t + 1) i) =
          fun j ↦ Convexity.StdSimplex.single (0 : Fin 2) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [σ, s₀]
        · simp [υ, s₀, Function.update_of_ne hji]
      have hpure : ∀ b : Fin 2,
          Function.update (υ t i) i (.single b) =
            fun j ↦ Convexity.StdSimplex.single
              (Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) i b j) := by
        intro b
        ext j
        by_cases hjk : j = i
        · subst hjk; simp
        · simp [υ, s₀, Function.update_of_ne hjk]
      rw [GameTheory.mixedPayoff_update_eq_sum]
      have hle_b : ∀ b : Fin 2,
          GameTheory.mixedPayoff u i (Function.update (υ t i) i (.single b)) ≤
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) := by
        intro b
        rw [hpure b, hbase, GameTheory.mixedPayoff_single, GameTheory.mixedPayoff_single]
        fin_cases i <;> fin_cases b <;> simp [u, Φ]
      calc
        ∑ b : Fin 2, z.weights b *
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (.single b))
          ≤ ∑ b : Fin 2, z.weights b *
              GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hle_b b) (z.nonneg b)
        _ = (∑ b : Fin 2, z.weights b) *
              GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) :=
            (Finset.sum_mul _ _ _).symm
        _ = GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) := by
            simp

end NonVacuityWitness

end Papers.arxiv_2103_09845
