module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Mammarella, Victor Mirasierra,
   Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene, "Chance constrained sets approximation: A
   probabilistic scaling approach -- EXTENDED VERSION", arXiv:2101.06052 (v2),
   https://arxiv.org/abs/2101.06052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Uncertain Linear Inequalities, Chance-Constrained Sets, and Scalable Approximating Sets

Core definitions and API for uncertain linear inequality systems $F(w)\theta \le g(w)$, scenario
and robust feasible sets, joint and individual chance-constrained sets, multi-sample intersection
polytopes, finite and extended-real scalable simple approximating sets
$\theta_c \oplus \gamma \mathbb{S}$, maximal scaling factors in $[0, \infty]$, and $\ell_p$
norm-based shapes $H \mathbb{B}_p^s$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_06052.scenarioSet`, `Papers.arxiv_2101_06052.robustSet`,
  `Papers.arxiv_2101_06052.sampledConstraintSet`: scenario, worst-case robust, and multi-sample
  feasible sets for $F(w)\theta \le g(w)$.
- `Papers.arxiv_2101_06052.violationProb`, `Papers.arxiv_2101_06052.chanceConstrainedSet`,
  `Papers.arxiv_2101_06052.individualChanceSet`: violation probability $\mathrm{Viol}(\theta)$,
  joint $\varepsilon$-CCS $\mathbb{X}_\varepsilon$, and individual chance sets.
- `Papers.arxiv_2101_06052.scalableSAS`, `Papers.arxiv_2101_06052.extScalableSAS`,
  `Papers.arxiv_2101_06052.setScalingFactor`, `Papers.arxiv_2101_06052.scalingFactor`:
  scalable approximating sets and maximal scaling factors with `IsGreatest` attainment.
- `Papers.arxiv_2101_06052.lpUnitBall`, `Papers.arxiv_2101_06052.normBasedShape`: closed
  $\ell_p$ unit ball $\mathbb{B}_p^s$ and norm-based shape $H \mathbb{B}_p^s$.

## Source correspondence

Anchored to `Prob_scaling_Automatica.tex` (`arXiv:2101.06052v2`):
Subsection 1.1 (`175-198`), Section 2 (`200-283`, `\eqref{eq:ineq}`, `\eqref{Xq}`,
``, ``, `\eqref{Xe_joint}`, ``),
Subsection 3.3 & Section 5 (`578, 788`, `\eqref{eq:XN}`, `\eqref{eq:sampledSAS}`),
Section 4 (`645, 659-667`, `\eqref{SASgamma}`, ``), and Section 6 (`838`,
`\eqref{eq:normSAS}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06052

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### Scenario and Robust Feasible Sets -/

private lemma convex_linearPolyhedron {nθ nℓ : ℕ} (F : Fin nℓ → Fin nθ → ℝ) (g : Fin nℓ → ℝ) :
    Convex ℝ {θ : Fin nθ → ℝ | ∀ ℓ : Fin nℓ, dotProduct (F ℓ) θ ≤ g ℓ} := by
  intro x hx y hy a b ha hb hab ℓ
  simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx ℓ) ha)
    (mul_le_mul_of_nonneg_left (hy ℓ) hb)).trans_eq (by linear_combination g ℓ * hab)

private lemma isClosed_linearPolyhedron {nθ nℓ : ℕ} (F : Fin nℓ → Fin nθ → ℝ) (g : Fin nℓ → ℝ) :
    IsClosed {θ : Fin nθ → ℝ | ∀ ℓ : Fin nℓ, dotProduct (F ℓ) θ ≤ g ℓ} := by
  have heq : {θ : Fin nθ → ℝ | ∀ ℓ : Fin nℓ, dotProduct (F ℓ) θ ≤ g ℓ} =
      ⋂ ℓ : Fin nℓ, {θ : Fin nθ → ℝ | dotProduct (F ℓ) θ ≤ g ℓ} := by ext θ; simp
  rw [heq]; refine isClosed_iInter fun ℓ ↦ isClosed_le ?_ continuous_const
  change Continuous fun θ : Fin nθ → ℝ ↦ ∑ j : Fin nθ, F ℓ j * θ j; fun_prop

private lemma measurable_dotProduct_apply {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ nℓ : ℕ}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    (ℓ : Fin nℓ) (θ : Fin nθ → ℝ) : Measurable fun w ↦ dotProduct (F w ℓ) θ :=
  Finset.measurable_sum Finset.univ fun j _ ↦ (hF ℓ j).mul measurable_const

private lemma measurableSet_jointLinear {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ nℓ : ℕ}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    {g : 𝒲 → Fin nℓ → ℝ} (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) (θ : Fin nθ → ℝ) :
    MeasurableSet {w : 𝒲 | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} := by
  have heq : {w : 𝒲 | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} =
      ⋂ ℓ : Fin nℓ, {w : 𝒲 | dotProduct (F w ℓ) θ ≤ g w ℓ} := by ext w; simp
  exact heq ▸ MeasurableSet.iInter fun ℓ ↦
    measurableSet_le (measurable_dotProduct_apply hF ℓ θ) (hg ℓ)

private lemma probReal_compl_eq {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    [IsProbabilityMeasure P] {S : Set 𝒲} (hS : MeasurableSet S) : P.real Sᶜ = 1 - P.real S := by
  rw [measureReal_compl₀ hS.nullMeasurableSet, probReal_univ]

/-- Scenario feasible set $\mathbb{X}(w) = \{\theta \in \Theta : F(w)\theta \le g(w)\}$. -/
def scenarioSet {𝒲 : Type*} {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ}

/-- Definitional expansion of `scenarioSet`. -/
theorem scenarioSet_def {𝒲 : Type*} {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scenarioSet Θ F g w = {θ ∈ Θ | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} := by rfl

/-- Membership characterization for `scenarioSet`. -/
@[simp, grind =] theorem mem_scenarioSet_iff {𝒲 : Type*} {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {w : 𝒲} {θ : Fin nθ → ℝ} :
    θ ∈ scenarioSet Θ F g w ↔ θ ∈ Θ ∧ ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ := by rfl

/-- Every scenario feasible set is convex whenever `Θ` is convex. -/
theorem convex_scenarioSet {𝒲 : Type*} {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)} (hΘ : Convex ℝ Θ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    Convex ℝ (scenarioSet Θ F g w) := hΘ.inter (convex_linearPolyhedron (F w) (g w))

/-- Every scenario feasible set is closed whenever `Θ` is closed. -/
theorem isClosed_scenarioSet {𝒲 : Type*} {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)} (hΘ : IsClosed Θ)
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    IsClosed (scenarioSet Θ F g w) := hΘ.inter (isClosed_linearPolyhedron (F w) (g w))

/-- Measurability of `{w | θ ∈ scenarioSet Θ F g w}` under entrywise measurable `F` and `g`. -/
theorem measurableSet_scenarioSet_mem {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    {g : 𝒲 → Fin nℓ → ℝ} (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) (θ : Fin nθ → ℝ) :
    MeasurableSet {w : 𝒲 | θ ∈ scenarioSet Θ F g w} := by
  by_cases hθ : θ ∈ Θ
  · have heq : {w : 𝒲 | θ ∈ scenarioSet Θ F g w} =
        {w : 𝒲 | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} := by ext w; simp [hθ]
    exact heq ▸ measurableSet_jointLinear hF hg θ
  · have heq : {w : 𝒲 | θ ∈ scenarioSet Θ F g w} = ∅ := by ext w; simp [hθ]
    exact heq ▸ MeasurableSet.empty

/-- Worst-case robust feasible set $\{\theta \in \Theta : \forall w,\; F(w)\theta \le g(w)\}$. -/
def robustSet {𝒲 : Type*} {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | ∀ w : 𝒲, ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ}

/-- Definitional expansion of `robustSet`. -/
theorem robustSet_def {𝒲 : Type*} {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) :
    robustSet Θ F g = {θ ∈ Θ | ∀ w : 𝒲, ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} := by rfl

/-- Membership characterization for `robustSet`. -/
@[simp, grind =] theorem mem_robustSet_iff {𝒲 : Type*} {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {θ : Fin nθ → ℝ} :
    θ ∈ robustSet Θ F g ↔ θ ∈ Θ ∧ ∀ w : 𝒲, ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ := by rfl

/-- Over a nonempty uncertainty space, `robustSet` equals the intersection of all `scenarioSet`s. -/
theorem robustSet_eq_iInter {𝒲 : Type*} [Nonempty 𝒲] {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) :
    robustSet Θ F g = ⋂ w : 𝒲, scenarioSet Θ F g w := by
  obtain ⟨w₀⟩ := ‹Nonempty 𝒲›; ext θ; simp only [mem_robustSet_iff, mem_iInter, mem_scenarioSet_iff]
  exact ⟨fun ⟨hΘ, hw⟩ w ↦ ⟨hΘ, hw w⟩, fun hw ↦ ⟨(hw w₀).1, fun w ↦ (hw w).2⟩⟩

/-! ### Probability of Violation and Joint Chance-Constrained Set -/

/-- Violation probability $\mathrm{Viol}(\theta) = \mathbb{P}\{w : \neg (F(w)\theta \le g(w))\}$. -/
noncomputable def violationProb {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) : ℝ :=
  P.real {w : 𝒲 | ¬ ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ}

/-- Definitional expansion of `violationProb`. -/
theorem violationProb_def {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) :
    violationProb P F g θ = P.real {w : 𝒲 | ¬ ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} := by rfl

/-- Existential strict-inequality representation of `violationProb`. -/
theorem violationProb_eq_exists_lt {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) :
    violationProb P F g θ = P.real {w : 𝒲 | ∃ ℓ : Fin nℓ, g w ℓ < dotProduct (F w ℓ) θ} := by
  rw [violationProb_def]; congr 1; ext w; simp [not_forall]

/-- The violation probability is always nonnegative. -/
theorem violationProb_nonneg {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (θ : Fin nθ → ℝ) :
    0 ≤ violationProb P F g θ := by rw [violationProb_def]; exact measureReal_nonneg

/-- Under a probability measure, the violation probability is at most `1`. -/
theorem violationProb_le_one {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    [IsProbabilityMeasure P] {nθ nℓ : ℕ} (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (θ : Fin nθ → ℝ) : violationProb P F g θ ≤ 1 := by
  rw [violationProb_def]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Measurability of the strict violation event `{w | ∃ ℓ, g w ℓ < F w ℓ ⬝ᵥ θ}`. -/
theorem measurableSet_violationEvent {𝒲 : Type*} [MeasurableSpace 𝒲] {nθ nℓ : ℕ}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    {g : 𝒲 → Fin nℓ → ℝ} (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) (θ : Fin nθ → ℝ) :
    MeasurableSet {w : 𝒲 | ∃ ℓ : Fin nℓ, g w ℓ < dotProduct (F w ℓ) θ} := by
  have heq : {w : 𝒲 | ∃ ℓ : Fin nℓ, g w ℓ < dotProduct (F w ℓ) θ} =
      ⋃ ℓ : Fin nℓ, {w : 𝒲 | g w ℓ < dotProduct (F w ℓ) θ} := by ext w; simp
  exact heq ▸ MeasurableSet.iUnion fun ℓ ↦
    measurableSet_lt (hg ℓ) (measurable_dotProduct_apply hF ℓ θ)

/-- Complement identity relating `violationProb` to the joint satisfaction probability. -/
theorem violationProb_eq_one_sub_joint {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    [IsProbabilityMeasure P] {nθ nℓ : ℕ} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ}
    (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j) {g : 𝒲 → Fin nℓ → ℝ}
    (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) (θ : Fin nθ → ℝ) :
    violationProb P F g θ = 1 - P.real {w : 𝒲 | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} := by
  rw [violationProb_def]; exact probReal_compl_eq P (measurableSet_jointLinear hF hg θ)

/-- Joint chance-constrained set
$\mathbb{X}_\varepsilon = \{\theta \in \Theta : \mathrm{Viol}(\theta) \le \varepsilon\}$. -/
def chanceConstrainedSet {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (ε : ℝ) :
    Set (Fin nθ → ℝ) := {θ ∈ Θ | violationProb P F g θ ≤ ε}

/-- Definitional expansion of `chanceConstrainedSet`. -/
theorem chanceConstrainedSet_def {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (ε : ℝ) :
    chanceConstrainedSet P Θ F g ε = {θ ∈ Θ | violationProb P F g θ ≤ ε} := by rfl

/-- Membership characterization for `chanceConstrainedSet`. -/
@[simp, grind =] theorem mem_chanceConstrainedSet_iff {𝒲 : Type*} [MeasurableSpace 𝒲]
    {P : Measure 𝒲} {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ}
    {g : 𝒲 → Fin nℓ → ℝ} {ε : ℝ} {θ : Fin nθ → ℝ} :
    θ ∈ chanceConstrainedSet P Θ F g ε ↔ θ ∈ Θ ∧ violationProb P F g θ ≤ ε := by rfl

/-- Existential strict-violation characterization of membership in `chanceConstrainedSet`. -/
theorem mem_chanceConstrainedSet_iff_exists_lt {𝒲 : Type*} [MeasurableSpace 𝒲] {P : Measure 𝒲}
    {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ}
    {ε : ℝ} {θ : Fin nθ → ℝ} : θ ∈ chanceConstrainedSet P Θ F g ε ↔
      θ ∈ Θ ∧ P.real {w : 𝒲 | ∃ ℓ : Fin nℓ, g w ℓ < dotProduct (F w ℓ) θ} ≤ ε := by
  rw [mem_chanceConstrainedSet_iff, violationProb_eq_exists_lt]

/-- Joint-satisfaction characterization of `chanceConstrainedSet`. -/
theorem mem_chanceConstrainedSet_iff_joint {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    [IsProbabilityMeasure P] {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)}
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    {g : 𝒲 → Fin nℓ → ℝ} (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) {ε : ℝ} {θ : Fin nθ → ℝ} :
    θ ∈ chanceConstrainedSet P Θ F g ε ↔
      θ ∈ Θ ∧ 1 - ε ≤ P.real {w : 𝒲 | ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} := by
  rw [mem_chanceConstrainedSet_iff, violationProb_eq_one_sub_joint P hF hg θ, sub_le_comm]

/-- Monotonicity of `chanceConstrainedSet` in the risk threshold `ε`. -/
theorem chanceConstrainedSet_mono_eps {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    chanceConstrainedSet P Θ F g ε₁ ⊆ chanceConstrainedSet P Θ F g ε₂ :=
  fun _ hθ ↦ ⟨hθ.1, hθ.2.trans hε⟩

/-- Containment of `robustSet` in `chanceConstrainedSet` whenever `0 ≤ ε`. -/
theorem robustSet_subset_chanceConstrainedSet {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲)
    {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) : robustSet Θ F g ⊆ chanceConstrainedSet P Θ F g ε := by
  intro θ hθ; rw [mem_robustSet_iff] at hθ; rw [mem_chanceConstrainedSet_iff, violationProb_def]
  have hemp : {w : 𝒲 | ¬ ∀ ℓ : Fin nℓ, dotProduct (F w ℓ) θ ≤ g w ℓ} = ∅ := by ext w; simp [hθ.2 w]
  rw [hemp, measureReal_empty]; exact ⟨hθ.1, hε⟩

/-! ### Individual Chance Constraint Sets -/

/-- Individual chance-constrained set for the $\ell$-th scalar inequality. -/
def individualChanceSet {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (ℓ : Fin nℓ) (εℓ : ℝ) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | 1 - εℓ ≤ P.real {w : 𝒲 | dotProduct (F w ℓ) θ ≤ g w ℓ}}

/-- Definitional expansion of `individualChanceSet`. -/
theorem individualChanceSet_def {𝒲 : Type*} [MeasurableSpace 𝒲] (P : Measure 𝒲) {nθ nℓ : ℕ}
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (ℓ : Fin nℓ) (εℓ : ℝ) : individualChanceSet P Θ F g ℓ εℓ =
      {θ ∈ Θ | 1 - εℓ ≤ P.real {w : 𝒲 | dotProduct (F w ℓ) θ ≤ g w ℓ}} := by rfl

/-- Membership characterization for `individualChanceSet`. -/
@[simp, grind =] theorem mem_individualChanceSet_iff {𝒲 : Type*} [MeasurableSpace 𝒲]
    {P : Measure 𝒲} {nθ nℓ : ℕ} {Θ : Set (Fin nθ → ℝ)} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ}
    {g : 𝒲 → Fin nℓ → ℝ} {ℓ : Fin nℓ} {εℓ : ℝ} {θ : Fin nθ → ℝ} :
    θ ∈ individualChanceSet P Θ F g ℓ εℓ ↔
      θ ∈ Θ ∧ 1 - εℓ ≤ P.real {w : 𝒲 | dotProduct (F w ℓ) θ ≤ g w ℓ} := by rfl

/-- Inclusion of the joint `chanceConstrainedSet` into each `individualChanceSet` at level `ε`. -/
theorem chanceConstrainedSet_subset_individualChanceSet {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    {g : 𝒲 → Fin nℓ → ℝ} (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) (ℓ : Fin nℓ) (ε : ℝ) :
    chanceConstrainedSet P Θ F g ε ⊆ individualChanceSet P Θ F g ℓ ε := by
  intro θ hθ; rw [mem_chanceConstrainedSet_iff_joint P hF hg] at hθ
  exact ⟨hθ.1, hθ.2.trans (measureReal_mono fun w hw ↦ hw ℓ)⟩

/-- Boole union-bound inclusion of intersected individual chance sets into the joint set. -/
theorem iInter_individualChanceSet_subset_chanceConstrainedSet {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {nθ nℓ : ℕ} (Θ : Set (Fin nθ → ℝ))
    {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} (hF : ∀ ℓ j, Measurable fun w ↦ F w ℓ j)
    {g : 𝒲 → Fin nℓ → ℝ} (hg : ∀ ℓ, Measurable fun w ↦ g w ℓ) (εℓ : Fin nℓ → ℝ) :
    {θ ∈ Θ | ∀ ℓ : Fin nℓ, θ ∈ individualChanceSet P Θ F g ℓ (εℓ ℓ)} ⊆
      chanceConstrainedSet P Θ F g (∑ ℓ : Fin nℓ, εℓ ℓ) := by
  rintro θ ⟨hΘ, hind⟩; rw [mem_chanceConstrainedSet_iff_exists_lt]; refine ⟨hΘ, ?_⟩
  let V : Fin nℓ → Set 𝒲 := fun ℓ ↦ {w : 𝒲 | g w ℓ < dotProduct (F w ℓ) θ}
  have heq : {w : 𝒲 | ∃ ℓ : Fin nℓ, g w ℓ < dotProduct (F w ℓ) θ} =
      ⋃ ℓ ∈ (Finset.univ : Finset (Fin nℓ)), V ℓ := by ext w; simp [V]
  have hle_each : ∀ ℓ : Fin nℓ, P.real (V ℓ) ≤ εℓ ℓ := fun ℓ ↦ by
    have hV : V ℓ = {w : 𝒲 | dotProduct (F w ℓ) θ ≤ g w ℓ}ᶜ := by ext w; simp [V]
    rw [hV, probReal_compl_eq P (measurableSet_le (measurable_dotProduct_apply hF ℓ θ) (hg ℓ)),
      sub_le_comm]
    exact (mem_individualChanceSet_iff.mp (hind ℓ)).2
  exact heq ▸ (measureReal_biUnion_finset_le Finset.univ V).trans
    (Finset.sum_le_sum fun ℓ _ ↦ hle_each ℓ)

/-! ### Sampled Constraints Set and Sampled-Polytope Candidate Set -/

/-- Sampled constraint set $\mathbb{X}_N = \bigcap_{i=1}^N \mathbb{X}(w^{(i)})$. -/
def sampledConstraintSet {𝒲 : Type*} {nθ nℓ N : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : Fin N → 𝒲) : Set (Fin nθ → ℝ) :=
  {θ ∈ Θ | ∀ (i : Fin N) (ℓ : Fin nℓ), dotProduct (F (w i) ℓ) θ ≤ g (w i) ℓ}

/-- Definitional expansion of `sampledConstraintSet`. -/
theorem sampledConstraintSet_def {𝒲 : Type*} {nθ nℓ N : ℕ} (Θ : Set (Fin nθ → ℝ))
    (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : Fin N → 𝒲) :
    sampledConstraintSet Θ F g w =
      {θ ∈ Θ | ∀ (i : Fin N) (ℓ : Fin nℓ), dotProduct (F (w i) ℓ) θ ≤ g (w i) ℓ} := by rfl

/-- Membership characterization for `sampledConstraintSet`. -/
@[simp, grind =] theorem mem_sampledConstraintSet_iff {𝒲 : Type*} {nθ nℓ N : ℕ}
    {Θ : Set (Fin nθ → ℝ)} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ}
    {w : Fin N → 𝒲} {θ : Fin nθ → ℝ} : θ ∈ sampledConstraintSet Θ F g w ↔
      θ ∈ Θ ∧ ∀ (i : Fin N) (ℓ : Fin nℓ), dotProduct (F (w i) ℓ) θ ≤ g (w i) ℓ := by rfl

/-- For `0 < N`, `sampledConstraintSet` equals the intersection of the sampled `scenarioSet`s. -/
theorem sampledConstraintSet_eq_iInter {𝒲 : Type*} {nθ nℓ N : ℕ} (hN : 0 < N)
    (Θ : Set (Fin nθ → ℝ)) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ)
    (w : Fin N → 𝒲) : sampledConstraintSet Θ F g w = ⋂ i : Fin N, scenarioSet Θ F g (w i) := by
  let i₀ : Fin N := ⟨0, hN⟩; ext θ
  simp only [mem_sampledConstraintSet_iff, mem_iInter, mem_scenarioSet_iff]
  exact ⟨fun ⟨hΘ, hw⟩ i ↦ ⟨hΘ, hw i⟩, fun hw ↦ ⟨(hw i₀).1, fun i ↦ (hw i).2⟩⟩

/-- `sampledConstraintSet` is convex whenever `Θ` is convex. -/
theorem convex_sampledConstraintSet {𝒲 : Type*} {nθ nℓ N : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘ : Convex ℝ Θ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : Fin N → 𝒲) :
    Convex ℝ (sampledConstraintSet Θ F g w) := by
  have heq : sampledConstraintSet Θ F g w =
      Θ ∩ ⋂ i : Fin N, {θ : Fin nθ → ℝ | ∀ ℓ : Fin nℓ, dotProduct (F (w i) ℓ) θ ≤ g (w i) ℓ} := by
    ext θ; simp
  exact heq ▸ hΘ.inter (convex_iInter fun i ↦ convex_linearPolyhedron (F (w i)) (g (w i)))

/-- `sampledConstraintSet` is closed whenever `Θ` is closed. -/
theorem isClosed_sampledConstraintSet {𝒲 : Type*} {nθ nℓ N : ℕ} {Θ : Set (Fin nθ → ℝ)}
    (hΘ : IsClosed Θ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : Fin N → 𝒲) :
    IsClosed (sampledConstraintSet Θ F g w) := by
  have heq : sampledConstraintSet Θ F g w =
      Θ ∩ ⋂ i : Fin N, {θ : Fin nθ → ℝ | ∀ ℓ : Fin nℓ, dotProduct (F (w i) ℓ) θ ≤ g (w i) ℓ} := by
    ext θ; simp
  exact heq ▸ hΘ.inter (isClosed_iInter fun i ↦ isClosed_linearPolyhedron (F (w i)) (g (w i)))

/-! ### Scalable Simple Approximating Sets and Maximal Scaling Factors -/

/-- Finite scalable approximating set $\mathbb{S}(\gamma) = \theta_c \oplus \gamma \mathbb{S}$. -/
def scalableSAS {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ)) (γ : ℝ≥0) : Set (Fin nθ → ℝ) :=
  (fun s ↦ θc + (γ : ℝ) • s) '' 𝕊

/-- Definitional expansion of `scalableSAS`. -/
theorem scalableSAS_def {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ)) (γ : ℝ≥0) :
    scalableSAS θc 𝕊 γ = (fun s ↦ θc + (γ : ℝ) • s) '' 𝕊 := by rfl

/-- Membership characterization for `scalableSAS`. -/
@[simp, grind =] theorem mem_scalableSAS_iff {nθ : ℕ} {θc : Fin nθ → ℝ} {𝕊 : Set (Fin nθ → ℝ)}
    {γ : ℝ≥0} {θ : Fin nθ → ℝ} : θ ∈ scalableSAS θc 𝕊 γ ↔ ∃ s ∈ 𝕊, θc + (γ : ℝ) • s = θ := by rfl

/-- Scaling the empty shape set gives `∅`. -/
@[simp, grind =] theorem scalableSAS_empty {nθ : ℕ} (θc : Fin nθ → ℝ) (γ : ℝ≥0) :
    scalableSAS θc ∅ γ = ∅ := by ext θ; simp

/-- Scaling a nonempty shape set by `0` collapses to `{θc}`. -/
@[simp, grind =] theorem scalableSAS_zero {nθ : ℕ} (θc : Fin nθ → ℝ) {𝕊 : Set (Fin nθ → ℝ)}
    (h𝕊 : 𝕊.Nonempty) : scalableSAS θc 𝕊 0 = {θc} := by
  obtain ⟨s₀, hs₀⟩ := h𝕊; ext θ
  simp only [mem_scalableSAS_iff, NNReal.coe_zero, zero_smul, add_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨s₀, hs₀, h.symm⟩⟩

/-- Scaling by `0` is always contained in `{θc}`. -/
theorem scalableSAS_zero_subset {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ)) :
    scalableSAS θc 𝕊 0 ⊆ {θc} := by
  intro θ hθ; rw [mem_scalableSAS_iff] at hθ; rcases hθ with ⟨_, _, rfl⟩; simp

/-- Unit scaling of a centered translate satisfies
$\theta_c \oplus 1 \cdot (A \ominus \theta_c) = A$. -/
@[simp, grind =] theorem scalableSAS_one_sub {nθ : ℕ} (θc : Fin nθ → ℝ) (A : Set (Fin nθ → ℝ)) :
    scalableSAS θc ((fun x ↦ x - θc) '' A) 1 = A := by
  ext θ; simp only [mem_scalableSAS_iff, NNReal.coe_one, one_smul, mem_image]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [add_sub_cancel],
    fun hθ ↦ ⟨θ - θc, ⟨θ, hθ, rfl⟩, add_sub_cancel θc θ⟩⟩

/-- Downward containment of `scalableSAS` into any convex target set `X` containing `θc`. -/
theorem scalableSAS_mono_of_convex {nθ : ℕ} {θc : Fin nθ → ℝ} {𝕊 X : Set (Fin nθ → ℝ)}
    (hθc : θc ∈ X) (hX : Convex ℝ X) {γ₁ γ₂ : ℝ≥0} (hγ : γ₁ ≤ γ₂)
    (hsub : scalableSAS θc 𝕊 γ₂ ⊆ X) : scalableSAS θc 𝕊 γ₁ ⊆ X := by
  rcases eq_or_ne γ₂ 0 with rfl | hγ2_ne
  · exact le_antisymm hγ bot_le ▸ hsub
  · have hγ2_pos : (0 : ℝ) < γ₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ2_ne)
    intro θ hθ; rw [mem_scalableSAS_iff] at hθ; rcases hθ with ⟨s, hs, rfl⟩
    have hconv : θc + (γ₁ : ℝ) • s =
        (1 - (γ₁ : ℝ) / (γ₂ : ℝ)) • θc + ((γ₁ : ℝ) / (γ₂ : ℝ)) • (θc + (γ₂ : ℝ) • s) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    exact hconv ▸ hX hθc (hsub (mem_scalableSAS_iff.mpr ⟨s, hs, rfl⟩))
      (sub_nonneg.mpr ((div_le_one hγ2_pos).mpr (NNReal.coe_le_coe.mpr hγ)))
      (div_nonneg (NNReal.coe_nonneg γ₁) hγ2_pos.le) (sub_add_cancel _ _)

/-- Monotonicity of `scalableSAS` in `γ` whenever `𝕊` is star-shaped at the origin. -/
theorem scalableSAS_mono_of_starShaped {nθ : ℕ} {θc : Fin nθ → ℝ} {𝕊 : Set (Fin nθ → ℝ)}
    (h0 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊) {γ₁ γ₂ : ℝ≥0} (hγ : γ₁ ≤ γ₂) :
    scalableSAS θc 𝕊 γ₁ ⊆ scalableSAS θc 𝕊 γ₂ := by
  rcases eq_or_ne γ₂ 0 with rfl | hγ2_ne
  · exact le_antisymm hγ bot_le ▸ Subset.rfl
  · have hγ2_pos : (0 : ℝ) < γ₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ2_ne)
    intro θ hθ; rw [mem_scalableSAS_iff] at hθ ⊢; rcases hθ with ⟨s, hs, rfl⟩
    refine ⟨((γ₁ : ℝ) / (γ₂ : ℝ)) • s, h0 _ (div_nonneg (NNReal.coe_nonneg γ₁) hγ2_pos.le)
      ((div_le_one hγ2_pos).mpr (NNReal.coe_le_coe.mpr hγ)) s hs, ?_⟩
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp

/-- Extended-real scalable approximating set $\theta_c \oplus \gamma \mathbb{S}$. -/
def extScalableSAS {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ)) : ℝ≥0∞ → Set (Fin nθ → ℝ)
  | (r : ℝ≥0) => scalableSAS θc 𝕊 r
  | ⊤ => ⋃ r : ℝ≥0, scalableSAS θc 𝕊 r

/-- Definitional expansion of `extScalableSAS`. -/
theorem extScalableSAS_def {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ)) (γ : ℝ≥0∞) :
    extScalableSAS θc 𝕊 γ = match γ with
      | (r : ℝ≥0) => scalableSAS θc 𝕊 r
      | ⊤ => ⋃ r : ℝ≥0, scalableSAS θc 𝕊 r := by rfl

/-- Evaluation of `extScalableSAS` at finite nonnegative scalars. -/
@[simp, grind =] theorem extScalableSAS_coe {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ))
    (r : ℝ≥0) : extScalableSAS θc 𝕊 (r : ℝ≥0∞) = scalableSAS θc 𝕊 r := by rfl

/-- Evaluation of `extScalableSAS` at `⊤`. -/
@[simp, grind =] theorem extScalableSAS_top {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ)) :
    extScalableSAS θc 𝕊 ⊤ = ⋃ r : ℝ≥0, scalableSAS θc 𝕊 r := by rfl

/-- Scaling the empty shape set gives `∅` for every `γ : ℝ≥0∞`. -/
@[simp, grind =] theorem extScalableSAS_empty {nθ : ℕ} (θc : Fin nθ → ℝ) (γ : ℝ≥0∞) :
    extScalableSAS θc ∅ γ = ∅ := by cases γ <;> simp

/-- Scaling a nonempty shape set by `0` in `ℝ≥0∞` gives `{θc}`. -/
@[simp, grind =] theorem extScalableSAS_zero {nθ : ℕ} (θc : Fin nθ → ℝ) {𝕊 : Set (Fin nθ → ℝ)}
    (h𝕊 : 𝕊.Nonempty) : extScalableSAS θc 𝕊 0 = {θc} := by
  rw [← ENNReal.coe_zero, extScalableSAS_coe, scalableSAS_zero θc h𝕊]

/-- Scaling by `0` in `ℝ≥0∞` is always contained in `{θc}`. -/
theorem extScalableSAS_zero_subset {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 : Set (Fin nθ → ℝ)) :
    extScalableSAS θc 𝕊 0 ⊆ {θc} := by
  rw [← ENNReal.coe_zero, extScalableSAS_coe]; exact scalableSAS_zero_subset θc 𝕊

/-- Downward containment of `extScalableSAS` into any convex target set `X` containing `θc`. -/
theorem extScalableSAS_mono_of_convex {nθ : ℕ} {θc : Fin nθ → ℝ} {𝕊 X : Set (Fin nθ → ℝ)}
    (hθc : θc ∈ X) (hX : Convex ℝ X) {γ₁ γ₂ : ℝ≥0∞} (hγ : γ₁ ≤ γ₂)
    (hsub : extScalableSAS θc 𝕊 γ₂ ⊆ X) : extScalableSAS θc 𝕊 γ₁ ⊆ X := by
  cases γ₂ with
  | top =>
    cases γ₁ with
    | top => exact hsub
    | coe r =>
      exact extScalableSAS_coe θc 𝕊 r ▸
        (Set.subset_iUnion (scalableSAS θc 𝕊) r).trans (extScalableSAS_top θc 𝕊 ▸ hsub)
  | coe r₂ =>
    lift γ₁ to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hγ
    rw [extScalableSAS_coe] at hsub ⊢
    exact scalableSAS_mono_of_convex hθc hX (ENNReal.coe_le_coe.mp hγ) hsub

/-- Monotonicity of `extScalableSAS` in `γ : ℝ≥0∞` whenever `𝕊` is star-shaped at the origin. -/
theorem extScalableSAS_mono_of_starShaped {nθ : ℕ} {θc : Fin nθ → ℝ} {𝕊 : Set (Fin nθ → ℝ)}
    (h0 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊) {γ₁ γ₂ : ℝ≥0∞} (hγ : γ₁ ≤ γ₂) :
    extScalableSAS θc 𝕊 γ₁ ⊆ extScalableSAS θc 𝕊 γ₂ := by
  cases γ₂ with
  | top =>
    cases γ₁ with
    | top => exact Subset.rfl
    | coe r => rw [extScalableSAS_coe, extScalableSAS_top]; exact Set.subset_iUnion _ r
  | coe r₂ =>
    lift γ₁ to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hγ
    rw [extScalableSAS_coe, extScalableSAS_coe]
    exact scalableSAS_mono_of_starShaped h0 (ENNReal.coe_le_coe.mp hγ)

/-- Extended-real maximal scaling factor of $\theta_c \oplus \gamma \mathbb{S}$ inside $X$. -/
noncomputable def setScalingFactor {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 X : Set (Fin nθ → ℝ)) : ℝ≥0∞ :=
  ⨆ (_ : θc ∈ X), ⨆ (r : ℝ≥0) (_ : scalableSAS θc 𝕊 r ⊆ X), (r : ℝ≥0∞)

/-- Definitional expansion of `setScalingFactor`. -/
theorem setScalingFactor_def {nθ : ℕ} (θc : Fin nθ → ℝ) (𝕊 X : Set (Fin nθ → ℝ)) :
    setScalingFactor θc 𝕊 X =
      ⨆ (_ : θc ∈ X), ⨆ (r : ℝ≥0) (_ : scalableSAS θc 𝕊 r ⊆ X), (r : ℝ≥0∞) := by rfl

/-- When `θc ∉ X`, `setScalingFactor` evaluates to `0`. -/
theorem setScalingFactor_eq_zero_of_notMem {nθ : ℕ} {θc : Fin nθ → ℝ}
    {𝕊 X : Set (Fin nθ → ℝ)} (hnot : θc ∉ X) : setScalingFactor θc 𝕊 X = 0 := by
  have : IsEmpty (θc ∈ X) := ⟨hnot⟩; rw [setScalingFactor_def, iSup_of_empty, bot_eq_zero]

/-- When `θc ∈ X`, `setScalingFactor` equals the supremum of feasible finite scaling factors. -/
theorem setScalingFactor_eq_iSup_of_mem {nθ : ℕ} {θc : Fin nθ → ℝ}
    {𝕊 X : Set (Fin nθ → ℝ)} (hθc : θc ∈ X) :
    setScalingFactor θc 𝕊 X = ⨆ (r : ℝ≥0) (_ : scalableSAS θc 𝕊 r ⊆ X), (r : ℝ≥0∞) := by
  rw [setScalingFactor_def, iSup_pos hθc]

/-- Every feasible finite scaling radius bounds `setScalingFactor` from below when `θc ∈ X`. -/
theorem le_setScalingFactor_of_subset {nθ : ℕ} {θc : Fin nθ → ℝ}
    {𝕊 X : Set (Fin nθ → ℝ)} (hθc : θc ∈ X) {r : ℝ≥0} (hr : scalableSAS θc 𝕊 r ⊆ X) :
    (r : ℝ≥0∞) ≤ setScalingFactor θc 𝕊 X := by
  rw [setScalingFactor_eq_iSup_of_mem hθc]; exact le_iSup_of_le r (le_iSup (fun _ ↦ (r : ℝ≥0∞)) hr)

/-- For closed `X`, any positive finite `r` equal to `setScalingFactor θc 𝕊 X` satisfies
`scalableSAS θc 𝕊 r ⊆ X` and is the greatest feasible finite scaling factor. -/
theorem scalableSAS_subset_of_eq_setScalingFactor {nθ : ℕ} {θc : Fin nθ → ℝ}
    {𝕊 X : Set (Fin nθ → ℝ)} (hX : IsClosed X) {r : ℝ≥0} (hr_pos : 0 < r)
    (hr_eq : (r : ℝ≥0∞) = setScalingFactor θc 𝕊 X) :
    scalableSAS θc 𝕊 r ⊆ X ∧ IsGreatest {t : ℝ≥0 | scalableSAS θc 𝕊 t ⊆ X} r := by
  have hpos : 0 < setScalingFactor θc 𝕊 X := hr_eq ▸ ENNReal.coe_pos.mpr hr_pos
  have hθc : θc ∈ X := by
    by_contra hnot; exact lt_irrefl 0 (setScalingFactor_eq_zero_of_notMem hnot ▸ hpos)
  have hsub : scalableSAS θc 𝕊 r ⊆ X := by
    intro θ hθ; rw [mem_scalableSAS_iff] at hθ; rcases hθ with ⟨s, hs, rfl⟩
    let φ : ℝ≥0 → Fin nθ → ℝ := fun t ↦ θc + (t : ℝ) • s
    have hφ_cont : Continuous φ :=
      continuous_const.add (NNReal.continuous_coe.smul continuous_const)
    have hmem_clos : r ∈ closure {t : ℝ≥0 | scalableSAS θc 𝕊 t ⊆ X} := by
      rw [Metric.mem_closure_iff]; intro δ hδ
      obtain ⟨t, ht_lt, htr⟩ := exists_between (sub_lt_self (r : ℝ) (half_pos hδ))
      let t₀ : ℝ≥0 := ⟨max t 0, le_max_right t 0⟩
      have ht₀_lt : (t₀ : ℝ≥0∞) < setScalingFactor θc 𝕊 X := hr_eq ▸
        ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (max_lt htr (NNReal.coe_pos.mpr hr_pos)))
      rw [setScalingFactor_eq_iSup_of_mem hθc, lt_iSup_iff] at ht₀_lt
      obtain ⟨r', hr'_lt⟩ := ht₀_lt; obtain ⟨hr'_sat, ht₀_r'⟩ := lt_iSup_iff.mp hr'_lt
      have hr'_le : r' ≤ r :=
        ENNReal.coe_le_coe.mp (hr_eq ▸ le_setScalingFactor_of_subset hθc hr'_sat)
      refine ⟨r', hr'_sat, ?_⟩
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr'_le))]
      have ht_le_t₀ : t ≤ (t₀ : ℝ) := le_max_left t 0
      have ht₀_r'_real : (t₀ : ℝ) ≤ (r' : ℝ) :=
        NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp ht₀_r').le
      linarith
    have himg_sub : φ '' {t : ℝ≥0 | scalableSAS θc 𝕊 t ⊆ X} ⊆ X := by
      rintro _ ⟨t, ht, rfl⟩; exact ht (mem_scalableSAS_iff.mpr ⟨s, hs, rfl⟩)
    exact hX.closure_subset
      ((closure_mono himg_sub) (image_closure_subset_closure_image hφ_cont ⟨r, hmem_clos, rfl⟩))
  exact ⟨hsub, hsub,
    fun t ht ↦ ENNReal.coe_le_coe.mp (hr_eq ▸ le_setScalingFactor_of_subset hθc ht)⟩

private lemma extScalableSAS_subset_of_mono {nθ : ℕ} {θc : Fin nθ → ℝ} {𝕊 X : Set (Fin nθ → ℝ)}
    (hX_closed : IsClosed X) (hmono : θc ∈ X → ∀ {r₁ r₂ : ℝ≥0},
      r₁ ≤ r₂ → scalableSAS θc 𝕊 r₂ ⊆ X → scalableSAS θc 𝕊 r₁ ⊆ X)
    {γ : ℝ≥0∞} (hγ_pos : 0 < γ) (hγ_le : γ ≤ setScalingFactor θc 𝕊 X) :
    extScalableSAS θc 𝕊 γ ⊆ X := by
  have hpos : 0 < setScalingFactor θc 𝕊 X := hγ_pos.trans_le hγ_le
  have hθc : θc ∈ X := by
    by_contra hnot; exact lt_irrefl 0 (setScalingFactor_eq_zero_of_notMem hnot ▸ hpos)
  have hlt_sub : ∀ {r : ℝ≥0}, (r : ℝ≥0∞) < setScalingFactor θc 𝕊 X → scalableSAS θc 𝕊 r ⊆ X := by
    intro r hr_lt; rw [setScalingFactor_eq_iSup_of_mem hθc, lt_iSup_iff] at hr_lt
    obtain ⟨r', hr'_lt⟩ := hr_lt; obtain ⟨hr'_sat, hr_r'⟩ := lt_iSup_iff.mp hr'_lt
    exact hmono hθc (ENNReal.coe_lt_coe.mp hr_r').le hr'_sat
  cases γ with
  | top =>
    rw [extScalableSAS_top, Set.iUnion_subset_iff]
    exact fun r ↦ hlt_sub (ENNReal.coe_lt_top.trans_eq (top_le_iff.mp hγ_le).symm)
  | coe r =>
    rw [extScalableSAS_coe]; rcases lt_or_eq_of_le hγ_le with hlt | heq
    · exact hlt_sub hlt
    · exact (scalableSAS_subset_of_eq_setScalingFactor hX_closed (ENNReal.coe_pos.mp hγ_pos) heq).1

/-- For closed convex `X`, every positive `γ ≤ setScalingFactor θc 𝕊 X` satisfies
`extScalableSAS θc 𝕊 γ ⊆ X`. -/
theorem extScalableSAS_subset_of_le_setScalingFactor_convex {nθ : ℕ} {θc : Fin nθ → ℝ}
    {𝕊 X : Set (Fin nθ → ℝ)} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {γ : ℝ≥0∞} (hγ_pos : 0 < γ) (hγ_le : γ ≤ setScalingFactor θc 𝕊 X) :
    extScalableSAS θc 𝕊 γ ⊆ X :=
  extScalableSAS_subset_of_mono hX_closed
    (fun hθc _ _ hr hsub ↦ scalableSAS_mono_of_convex hθc hX_conv hr hsub) hγ_pos hγ_le

/-- For closed `X` and star-shaped `𝕊` at the origin, every positive `γ ≤ setScalingFactor θc 𝕊 X`
satisfies `extScalableSAS θc 𝕊 γ ⊆ X`. -/
theorem extScalableSAS_subset_of_le_setScalingFactor_starShaped {nθ : ℕ} {θc : Fin nθ → ℝ}
    {𝕊 X : Set (Fin nθ → ℝ)} (hX_closed : IsClosed X)
    (h0 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊)
    {γ : ℝ≥0∞} (hγ_pos : 0 < γ) (hγ_le : γ ≤ setScalingFactor θc 𝕊 X) :
    extScalableSAS θc 𝕊 γ ⊆ X :=
  extScalableSAS_subset_of_mono hX_closed
    (fun _ _ _ hr hsub ↦ (scalableSAS_mono_of_starShaped h0 hr).trans hsub) hγ_pos hγ_le

/-- Realization scaling factor $\gamma(w) \in [0, \infty]$ relative to $\mathbb{X}(w)$. -/
noncomputable def scalingFactor {𝒲 : Type*} {nθ nℓ : ℕ} (Θ 𝕊 : Set (Fin nθ → ℝ))
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) : ℝ≥0∞ :=
  setScalingFactor θc 𝕊 (scenarioSet Θ F g w)

/-- Definitional expansion of `scalingFactor` via `setScalingFactor` and `scenarioSet`. -/
theorem scalingFactor_def {𝒲 : Type*} {nθ nℓ : ℕ} (Θ 𝕊 : Set (Fin nθ → ℝ))
    (θc : Fin nθ → ℝ) (F : 𝒲 → Fin nℓ → Fin nθ → ℝ) (g : 𝒲 → Fin nℓ → ℝ) (w : 𝒲) :
    scalingFactor Θ 𝕊 θc F g w = setScalingFactor θc 𝕊 (scenarioSet Θ F g w) := by rfl

/-- If `θc` is infeasible for realization `w`, `scalingFactor` evaluates to `0`. -/
theorem scalingFactor_eq_zero_of_notMem {𝒲 : Type*} {nθ nℓ : ℕ} {Θ 𝕊 : Set (Fin nθ → ℝ)}
    {θc : Fin nθ → ℝ} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {w : 𝒲}
    (hnot : θc ∉ scenarioSet Θ F g w) : scalingFactor Θ 𝕊 θc F g w = 0 := by
  rw [scalingFactor_def]; exact setScalingFactor_eq_zero_of_notMem hnot

/-- When `θc ∈ scenarioSet Θ F g w`, `scalingFactor` equals the supremum of feasible radii. -/
theorem scalingFactor_eq_iSup_of_mem {𝒲 : Type*} {nθ nℓ : ℕ} {Θ 𝕊 : Set (Fin nθ → ℝ)}
    {θc : Fin nθ → ℝ} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {w : 𝒲}
    (hθc : θc ∈ scenarioSet Θ F g w) : scalingFactor Θ 𝕊 θc F g w =
      ⨆ (r : ℝ≥0) (_ : scalableSAS θc 𝕊 r ⊆ scenarioSet Θ F g w), (r : ℝ≥0∞) := by
  rw [scalingFactor_def]; exact setScalingFactor_eq_iSup_of_mem hθc

/-- Any feasible finite scaling radius bounds `scalingFactor` from below when `θc` is feasible. -/
theorem le_scalingFactor_of_subset {𝒲 : Type*} {nθ nℓ : ℕ} {Θ 𝕊 : Set (Fin nθ → ℝ)}
    {θc : Fin nθ → ℝ} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {w : 𝒲}
    (hθc : θc ∈ scenarioSet Θ F g w) {r : ℝ≥0}
    (hr : scalableSAS θc 𝕊 r ⊆ scenarioSet Θ F g w) :
    (r : ℝ≥0∞) ≤ scalingFactor Θ 𝕊 θc F g w := by
  rw [scalingFactor_def]; exact le_setScalingFactor_of_subset hθc hr

/-- For closed `Θ`, any positive finite `r` equal to `scalingFactor Θ 𝕊 θc F g w` is feasible and
attains the maximum over feasible finite radii. -/
theorem scalableSAS_subset_of_eq_scalingFactor {𝒲 : Type*} {nθ nℓ : ℕ} {Θ 𝕊 : Set (Fin nθ → ℝ)}
    (hΘ : IsClosed Θ) {θc : Fin nθ → ℝ} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ}
    {w : 𝒲} {r : ℝ≥0} (hr_pos : 0 < r) (hr_eq : (r : ℝ≥0∞) = scalingFactor Θ 𝕊 θc F g w) :
    scalableSAS θc 𝕊 r ⊆ scenarioSet Θ F g w ∧
      IsGreatest {t : ℝ≥0 | scalableSAS θc 𝕊 t ⊆ scenarioSet Θ F g w} r := by
  rw [scalingFactor_def] at hr_eq
  exact scalableSAS_subset_of_eq_setScalingFactor (isClosed_scenarioSet hΘ F g w) hr_pos hr_eq

/-- For closed convex `Θ`, every positive `γ ≤ scalingFactor Θ 𝕊 θc F g w` satisfies
`extScalableSAS θc 𝕊 γ ⊆ scenarioSet Θ F g w`. -/
theorem extScalableSAS_subset_of_le_scalingFactor {𝒲 : Type*} {nθ nℓ : ℕ}
    {Θ 𝕊 : Set (Fin nθ → ℝ)} (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    {θc : Fin nθ → ℝ} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {w : 𝒲}
    {γ : ℝ≥0∞} (hγ_pos : 0 < γ) (hγ_le : γ ≤ scalingFactor Θ 𝕊 θc F g w) :
    extScalableSAS θc 𝕊 γ ⊆ scenarioSet Θ F g w := by
  rw [scalingFactor_def] at hγ_le
  exact extScalableSAS_subset_of_le_setScalingFactor_convex
    (isClosed_scenarioSet hΘ_closed F g w) (convex_scenarioSet hΘ_conv F g w) hγ_pos hγ_le

/-- For closed `Θ` and star-shaped `𝕊` at the origin, every positive
`γ ≤ scalingFactor Θ 𝕊 θc F g w` satisfies `extScalableSAS θc 𝕊 γ ⊆ scenarioSet Θ F g w`. -/
theorem extScalableSAS_subset_of_le_scalingFactor_starShaped {𝒲 : Type*} {nθ nℓ : ℕ}
    {Θ 𝕊 : Set (Fin nθ → ℝ)} (hΘ_closed : IsClosed Θ)
    (h0 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ s ∈ 𝕊, a • s ∈ 𝕊)
    {θc : Fin nθ → ℝ} {F : 𝒲 → Fin nℓ → Fin nθ → ℝ} {g : 𝒲 → Fin nℓ → ℝ} {w : 𝒲}
    {γ : ℝ≥0∞} (hγ_pos : 0 < γ) (hγ_le : γ ≤ scalingFactor Θ 𝕊 θc F g w) :
    extScalableSAS θc 𝕊 γ ⊆ scenarioSet Θ F g w := by
  rw [scalingFactor_def] at hγ_le
  exact extScalableSAS_subset_of_le_setScalingFactor_starShaped
    (isClosed_scenarioSet hΘ_closed F g w) h0 hγ_pos hγ_le

/-! ### Closed $\ell_p$ Unit Ball and Norm-Based Shapes -/

/-- Closed $\ell_p$ unit ball $\mathbb{B}_p^s = \{z \in \mathbb{R}^s : \|z\|_p \le 1\}$. -/
def lpUnitBall (s : ℕ) (p : ℝ≥0∞) : Set (Fin s → ℝ) := {z : Fin s → ℝ | ‖WithLp.toLp p z‖ ≤ 1}

/-- Definitional expansion of `lpUnitBall`. -/
theorem lpUnitBall_def (s : ℕ) (p : ℝ≥0∞) :
    lpUnitBall s p = {z : Fin s → ℝ | ‖WithLp.toLp p z‖ ≤ 1} := by rfl

/-- Membership characterization for `lpUnitBall`. -/
@[simp, grind =] theorem mem_lpUnitBall_iff {s : ℕ} {p : ℝ≥0∞} {z : Fin s → ℝ} :
    z ∈ lpUnitBall s p ↔ ‖WithLp.toLp p z‖ ≤ 1 := by rfl

/-- The origin belongs to `lpUnitBall s p` for every dimension `s` and exponent `p`. -/
theorem zero_mem_lpUnitBall (s : ℕ) (p : ℝ≥0∞) : (0 : Fin s → ℝ) ∈ lpUnitBall s p := by
  rw [mem_lpUnitBall_iff]; rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; simp
  · rw [PiLp.norm_eq_ciSup]; simp
  · rw [PiLp.norm_eq_sum hp]; simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.2 hp).ne']

/-- For `1 ≤ p`, the closed $\ell_p$ unit ball `lpUnitBall s p` is convex. -/
theorem convex_lpUnitBall (s : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Convex ℝ (lpUnitBall s p) := by
  intro x hx y hy a b ha hb hab; rw [mem_lpUnitBall_iff] at hx hy ⊢
  calc
    ‖WithLp.toLp p (a • x + b • y)‖ ≤ ‖a • WithLp.toLp p x‖ + ‖b • WithLp.toLp p y‖ :=
      norm_add_le (a • WithLp.toLp p x) (b • WithLp.toLp p y)
    _ = a * ‖WithLp.toLp p x‖ + b * ‖WithLp.toLp p y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- Norm-based shape set $H \mathbb{B}_p^s = \{H z : z \in \mathbb{B}_p^s\}$. -/
def normBasedShape {nθ s : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (p : ℝ≥0∞) : Set (Fin nθ → ℝ) :=
  (fun z ↦ H *ᵥ z) '' lpUnitBall s p

/-- Definitional expansion of `normBasedShape`. -/
theorem normBasedShape_def {nθ s : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (p : ℝ≥0∞) :
    normBasedShape H p = (fun z ↦ H *ᵥ z) '' lpUnitBall s p := by rfl

/-- Membership characterization for `normBasedShape`. -/
@[simp, grind =] theorem mem_normBasedShape_iff {nθ s : ℕ} {H : Matrix (Fin nθ) (Fin s) ℝ}
    {p : ℝ≥0∞} {v : Fin nθ → ℝ} :
    v ∈ normBasedShape H p ↔ ∃ z : Fin s → ℝ, ‖WithLp.toLp p z‖ ≤ 1 ∧ H *ᵥ z = v := by rfl

/-- The origin belongs to `normBasedShape H p`. -/
theorem zero_mem_normBasedShape {nθ s : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (p : ℝ≥0∞) :
    (0 : Fin nθ → ℝ) ∈ normBasedShape H p := by
  rw [mem_normBasedShape_iff]
  exact ⟨0, mem_lpUnitBall_iff.mp (zero_mem_lpUnitBall s p), Matrix.mulVec_zero H⟩

/-- For `1 ≤ p`, `normBasedShape H p` is convex. -/
theorem convex_normBasedShape {nθ s : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Convex ℝ (normBasedShape H p) := by
  intro u hu v hv a b ha hb hab; rw [mem_normBasedShape_iff] at hu hv ⊢
  rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
  refine ⟨a • x + b • y, mem_lpUnitBall_iff.mp (convex_lpUnitBall s p hx hy ha hb hab), ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- `normBasedShape H p` is star-shaped at the origin for every exponent `p : ℝ≥0∞`. -/
theorem starShaped_normBasedShape {nθ s : ℕ} (H : Matrix (Fin nθ) (Fin s) ℝ) (p : ℝ≥0∞) :
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ v ∈ normBasedShape H p, a • v ∈ normBasedShape H p := by
  intro a ha0 ha1 v hv; rcases eq_or_lt_of_le ha0 with rfl | hapos
  · rw [zero_smul]; exact zero_mem_normBasedShape H p
  · rw [mem_normBasedShape_iff] at hv ⊢; rcases hv with ⟨z, hz, rfl⟩
    refine ⟨a • z, ?_, Matrix.mulVec_smul H a z⟩
    rcases p.trichotomy with rfl | rfl | hp
    · rw [PiLp.norm_eq_card] at hz ⊢
      refine (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)).trans hz
      rw [Set.Finite.mem_toFinset] at hi ⊢; simpa [hapos.ne'] using hi
    · have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
      calc
        ‖WithLp.toLp ⊤ (a • z)‖ = a * ‖WithLp.toLp ⊤ z‖ := by
          change ‖a • WithLp.toLp ⊤ z‖ = _; rw [norm_smul, Real.norm_of_nonneg ha0]
        _ ≤ 1 * 1 := mul_le_mul ha1 hz (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [PiLp.norm_eq_sum hp] at hz ⊢
      have hterm : ∑ i : Fin s, ‖(a • z) i‖ ^ p.toReal =
          a ^ p.toReal * ∑ i : Fin s, ‖z i‖ ^ p.toReal := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg ha0,
          Real.mul_rpow ha0 (norm_nonneg _)]
      rw [hterm, Real.mul_rpow (Real.rpow_nonneg ha0 _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul ha0, mul_one_div_cancel hp.ne', Real.rpow_one]
      exact (mul_le_mul ha1 hz (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) zero_le_one).trans_eq
        (one_mul 1)

end Papers.arxiv_2101_06052
