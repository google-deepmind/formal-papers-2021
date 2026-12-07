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
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Bandit Quickest Changepoint Detection: Divergences, Standing Assumptions, and Parameter Gaps

This module formalizes the parametric observation model, marginal Kullback–Leibler divergences,
most informative oracle actions, the standing identifiability and sub-Gaussian likelihood-ratio
assumptions, and the exploration information-divergence gaps of Gopalan, Saligrama, and
Lakshminarayanan, *Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`).

## Main declarations

- `Papers.arxiv_2107_10492.marginalKL`, `marginalKLReal`, `maxMarginalKL`, `maxMarginalKLReal`,
  `IsMostInformativeAction`: marginal Kullback–Leibler divergences $D(\theta_1(a) \| \theta_2(a))$
  and oracle sensing actions $a^*(\theta) \in \arg\max_a D(\theta(a) \| \theta_0(a))$.
- `Papers.arxiv_2107_10492.IsSeparableChangeSet`, `HasBoundedMarginalKL`, `HasSubgaussianLLR`:
  Assumptions 2–4.
- `Papers.arxiv_2107_10492.avgExploreKL`, `paramGap`: average exploration divergence
  $\bar{D}_{\theta_1, \theta_2}$ and parameter elimination gap $\Delta_\theta$.

## Source correspondence

- `bqcd_arxiv.tex:202`: oracle most informative action $a^*(\theta)$ and marginal KL notation.
- `bqcd_arxiv.tex:556-590`: Assumptions 1–4.
- `bqcd_arxiv.tex:637`, `1099-1107`: average exploration divergence $\bar{D}_{\theta^*, \theta}$
  and parameter gap $\Delta_\theta$.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

universe u v

public section

/-! ### Parametric observation distributions and marginal Kullback–Leibler divergences -/

section MarginalKL

variable {Θ A X : Type*} [MeasurableSpace X]

/-- Marginal Kullback–Leibler divergence $D(\theta_1(a) \,\|\, \theta_2(a))$ in `ℝ≥0∞` between
the observation distributions under parameters `θ₁` and `θ₂` at sensing action `a`. -/
noncomputable def marginalKL (Pobs : Θ → A → Measure X) (θ₁ θ₂ : Θ) (a : A) : ℝ≥0∞ :=
  klDiv (Pobs θ₁ a) (Pobs θ₂ a)

theorem marginalKL_def (Pobs : Θ → A → Measure X) (θ₁ θ₂ : Θ) (a : A) :
    marginalKL Pobs θ₁ θ₂ a = klDiv (Pobs θ₁ a) (Pobs θ₂ a) := by
  rw [marginalKL]

@[simp]
theorem marginalKL_self (Pobs : Θ → A → Measure X) (θ : Θ) (a : A)
    [SigmaFinite (Pobs θ a)] : marginalKL Pobs θ θ a = 0 := by
  rw [marginalKL]
  exact klDiv_self (Pobs θ a)

/-- Real-valued marginal Kullback–Leibler divergence `(D(θ₁(a) ‖ θ₂(a))).toReal`. -/
noncomputable def marginalKLReal (Pobs : Θ → A → Measure X) (θ₁ θ₂ : Θ) (a : A) : ℝ :=
  (marginalKL Pobs θ₁ θ₂ a).toReal

theorem marginalKLReal_def (Pobs : Θ → A → Measure X) (θ₁ θ₂ : Θ) (a : A) :
    marginalKLReal Pobs θ₁ θ₂ a = (klDiv (Pobs θ₁ a) (Pobs θ₂ a)).toReal := by
  rw [marginalKLReal, marginalKL]

theorem marginalKLReal_nonneg (Pobs : Θ → A → Measure X) (θ₁ θ₂ : Θ) (a : A) :
    0 ≤ marginalKLReal Pobs θ₁ θ₂ a := by
  rw [marginalKLReal]
  exact ENNReal.toReal_nonneg

@[simp]
theorem marginalKLReal_self (Pobs : Θ → A → Measure X) (θ : Θ) (a : A)
    [SigmaFinite (Pobs θ a)] : marginalKLReal Pobs θ θ a = 0 := by
  simp [marginalKLReal]

/-- Oracle maximum marginal KL divergence
$\max_{a \in \mathcal{A}} D(\theta_1(a) \,\|\, \theta_2(a))$ in `ℝ≥0∞`. -/
noncomputable def maxMarginalKL [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X)
    (θ₁ θ₂ : Θ) : ℝ≥0∞ :=
  Finset.univ.sup' Finset.univ_nonempty (marginalKL Pobs θ₁ θ₂)

theorem maxMarginalKL_def [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X) (θ₁ θ₂ : Θ) :
    maxMarginalKL Pobs θ₁ θ₂ =
      Finset.univ.sup' Finset.univ_nonempty (marginalKL Pobs θ₁ θ₂) := by
  rw [maxMarginalKL]

theorem le_maxMarginalKL [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X)
    (θ₁ θ₂ : Θ) (a : A) :
    marginalKL Pobs θ₁ θ₂ a ≤ maxMarginalKL Pobs θ₁ θ₂ := by
  rw [maxMarginalKL]
  exact Finset.le_sup' (marginalKL Pobs θ₁ θ₂) (Finset.mem_univ a)

@[simp]
theorem maxMarginalKL_le_iff [Fintype A] [Nonempty A] {Pobs : Θ → A → Measure X}
    {θ₁ θ₂ : Θ} {c : ℝ≥0∞} :
    maxMarginalKL Pobs θ₁ θ₂ ≤ c ↔ ∀ a : A, marginalKL Pobs θ₁ θ₂ a ≤ c := by
  simp [maxMarginalKL]

theorem exists_eq_maxMarginalKL [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X)
    (θ₁ θ₂ : Θ) :
    ∃ a : A, marginalKL Pobs θ₁ θ₂ a = maxMarginalKL Pobs θ₁ θ₂ := by
  rw [maxMarginalKL]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (marginalKL Pobs θ₁ θ₂)
  exact ⟨a, ha.symm⟩

/-- Real-valued oracle maximum marginal KL divergence
$\max_{a \in \mathcal{A}} (D(\theta_1(a) \,\|\, \theta_2(a))).\mathrm{toReal}$. -/
noncomputable def maxMarginalKLReal [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X)
    (θ₁ θ₂ : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (marginalKLReal Pobs θ₁ θ₂)

theorem maxMarginalKLReal_def [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X)
    (θ₁ θ₂ : Θ) :
    maxMarginalKLReal Pobs θ₁ θ₂ =
      Finset.univ.sup' Finset.univ_nonempty (marginalKLReal Pobs θ₁ θ₂) := by
  rw [maxMarginalKLReal]

theorem le_maxMarginalKLReal [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X)
    (θ₁ θ₂ : Θ) (a : A) :
    marginalKLReal Pobs θ₁ θ₂ a ≤ maxMarginalKLReal Pobs θ₁ θ₂ := by
  rw [maxMarginalKLReal]
  exact Finset.le_sup' (marginalKLReal Pobs θ₁ θ₂) (Finset.mem_univ a)

@[simp]
theorem maxMarginalKLReal_le_iff [Fintype A] [Nonempty A] {Pobs : Θ → A → Measure X}
    {θ₁ θ₂ : Θ} {c : ℝ} :
    maxMarginalKLReal Pobs θ₁ θ₂ ≤ c ↔ ∀ a : A, marginalKLReal Pobs θ₁ θ₂ a ≤ c := by
  simp [maxMarginalKLReal]

theorem maxMarginalKLReal_nonneg [Fintype A] [Nonempty A] (Pobs : Θ → A → Measure X)
    (θ₁ θ₂ : Θ) :
    0 ≤ maxMarginalKLReal Pobs θ₁ θ₂ := by
  inhabit A
  exact (marginalKLReal_nonneg Pobs θ₁ θ₂ default).trans (le_maxMarginalKLReal Pobs θ₁ θ₂ default)

theorem toReal_maxMarginalKL [Fintype A] [Nonempty A] {Pobs : Θ → A → Measure X}
    {θ₁ θ₂ : Θ} (hfin : maxMarginalKL Pobs θ₁ θ₂ ≠ ⊤) :
    (maxMarginalKL Pobs θ₁ θ₂).toReal = maxMarginalKLReal Pobs θ₁ θ₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := exists_eq_maxMarginalKL Pobs θ₁ θ₂
    rw [← ha, ← marginalKLReal]
    exact le_maxMarginalKLReal Pobs θ₁ θ₂ a
  · rw [maxMarginalKLReal_le_iff]
    intro a
    rw [marginalKLReal]
    exact ENNReal.toReal_mono hfin (le_maxMarginalKL Pobs θ₁ θ₂ a)

/-- Predicate stating that `a` is a most informative action for post-change parameter `θ`
relative to pre-change parameter `θ₀`:
$a \in \arg\max_{b \in \mathcal{A}} D(\theta(b) \| \theta_0(b))$. -/
def IsMostInformativeAction (Pobs : Θ → A → Measure X) (θ₀ θ : Θ) (a : A) : Prop :=
  ∀ b : A, marginalKL Pobs θ θ₀ b ≤ marginalKL Pobs θ θ₀ a

@[simp]
theorem isMostInformativeAction_iff {Pobs : Θ → A → Measure X} {θ₀ θ : Θ} {a : A} :
    IsMostInformativeAction Pobs θ₀ θ a ↔
      ∀ b : A, marginalKL Pobs θ θ₀ b ≤ marginalKL Pobs θ θ₀ a := by
  rw [IsMostInformativeAction]

theorem IsMostInformativeAction.marginalKL_eq_maxMarginalKL [Fintype A] [Nonempty A]
    {Pobs : Θ → A → Measure X} {θ₀ θ : Θ} {a : A}
    (ha : IsMostInformativeAction Pobs θ₀ θ a) :
    marginalKL Pobs θ θ₀ a = maxMarginalKL Pobs θ θ₀ :=
  le_antisymm (le_maxMarginalKL Pobs θ θ₀ a) (maxMarginalKL_le_iff.mpr ha)

theorem IsMostInformativeAction.marginalKLReal_eq_maxMarginalKLReal [Fintype A] [Nonempty A]
    {Pobs : Θ → A → Measure X} {θ₀ θ : Θ} {a : A}
    (ha : IsMostInformativeAction Pobs θ₀ θ a) (hfin : maxMarginalKL Pobs θ θ₀ ≠ ⊤) :
    marginalKLReal Pobs θ θ₀ a = maxMarginalKLReal Pobs θ θ₀ := by
  rw [marginalKLReal, ha.marginalKL_eq_maxMarginalKL, toReal_maxMarginalKL hfin]

end MarginalKL

/-! ### Standing Assumptions 1–4 and exploration information gaps -/

section Assumptions

variable {Θ : Type v} {A X : Type u} [MeasurableSpace X]

/-- Detectability and mutual separability of candidate post-change parameter laws `Θ₁` relative
to `θ₀`: every `θ ∈ Θ₁` has a sensing action with positive marginal KL against `θ₀`, and every
pair of distinct parameters in `Θ₁` has a separating action. -/
def IsSeparableChangeSet (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) : Prop :=
  (∀ θ ∈ Θ₁, ∃ a : A, 0 < marginalKL Pobs θ θ₀ a) ∧
  (∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, θ ≠ θ' → ∃ a : A, 0 < marginalKL Pobs θ θ' a)

@[simp]
theorem isSeparableChangeSet_iff {Pobs : Θ → A → Measure X} {θ₀ : Θ} {Θ₁ : Finset Θ} :
    IsSeparableChangeSet Pobs θ₀ Θ₁ ↔
      (∀ θ ∈ Θ₁, ∃ a : A, 0 < marginalKL Pobs θ θ₀ a) ∧
      (∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, θ ≠ θ' → ∃ a : A, 0 < marginalKL Pobs θ θ' a) := by
  rw [IsSeparableChangeSet]

/-- Uniform finite upper bound `Dmax` (`0 ≤ Dmax`) on all marginal Kullback–Leibler divergences
$D(\theta_1(a) \| \theta_2(a)) \leq D_{\max}$ across parameters $\theta_1, \theta_2 \in
\Theta^{(1)} \cup \{\theta_0\}$ and actions $a \in \mathcal{A}$. -/
def HasBoundedMarginalKL (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (Dmax : ℝ) : Prop :=
  0 ≤ Dmax ∧
  ∀ θ₁ ∈ insert θ₀ (Θ₁ : Set Θ), ∀ θ₂ ∈ insert θ₀ (Θ₁ : Set Θ), ∀ a : A,
    marginalKL Pobs θ₁ θ₂ a ≤ ENNReal.ofReal Dmax

@[simp]
theorem hasBoundedMarginalKL_iff {Pobs : Θ → A → Measure X} {θ₀ : Θ} {Θ₁ : Finset Θ} {Dmax : ℝ} :
    HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax ↔
      0 ≤ Dmax ∧
      ∀ θ₁ ∈ insert θ₀ (Θ₁ : Set Θ), ∀ θ₂ ∈ insert θ₀ (Θ₁ : Set Θ), ∀ a : A,
        marginalKL Pobs θ₁ θ₂ a ≤ ENNReal.ofReal Dmax := by
  rw [HasBoundedMarginalKL]

/-- Mutual absolute continuity of all observation distributions in `insert θ₀ Θ₁` together with
an `r`-sub-Gaussian (`0 < r`) centered moment generating function bound for every
log-likelihood ratio `llr (Pobs θ' a) (Pobs θ'' a)` under `Pobs θ a`. -/
def HasSubgaussianLLR (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (r : ℝ) : Prop :=
  0 < r ∧
  (∀ θ' ∈ insert θ₀ (Θ₁ : Set Θ), ∀ θ'' ∈ insert θ₀ (Θ₁ : Set Θ), ∀ a : A,
    Pobs θ' a ≪ Pobs θ'' a) ∧
  (∀ θ ∈ insert θ₀ (Θ₁ : Set Θ), ∀ θ' ∈ insert θ₀ (Θ₁ : Set Θ),
    ∀ θ'' ∈ insert θ₀ (Θ₁ : Set Θ), ∀ a : A,
      HasSubgaussianMGF
        (fun x ↦ llr (Pobs θ' a) (Pobs θ'' a) x -
          ∫ y, llr (Pobs θ' a) (Pobs θ'' a) y ∂Pobs θ a)
        (Real.toNNReal r) (Pobs θ a))

@[simp]
theorem hasSubgaussianLLR_iff {Pobs : Θ → A → Measure X} {θ₀ : Θ} {Θ₁ : Finset Θ} {r : ℝ} :
    HasSubgaussianLLR Pobs θ₀ Θ₁ r ↔
      0 < r ∧
      (∀ θ' ∈ insert θ₀ (Θ₁ : Set Θ), ∀ θ'' ∈ insert θ₀ (Θ₁ : Set Θ), ∀ a : A,
        Pobs θ' a ≪ Pobs θ'' a) ∧
      (∀ θ ∈ insert θ₀ (Θ₁ : Set Θ), ∀ θ' ∈ insert θ₀ (Θ₁ : Set Θ),
        ∀ θ'' ∈ insert θ₀ (Θ₁ : Set Θ), ∀ a : A,
          HasSubgaussianMGF
            (fun x ↦ llr (Pobs θ' a) (Pobs θ'' a) x -
              ∫ y, llr (Pobs θ' a) (Pobs θ'' a) y ∂Pobs θ a)
            (Real.toNNReal r) (Pobs θ a)) := by
  rw [HasSubgaussianLLR]

/-- Average exploration KL divergence
$\bar{D}_{\theta_1, \theta_2} := \sum_{a \in \mathcal{A}} \pi(a) D(\theta_1(a) \| \theta_2(a))$
under the exploration distribution $\pi$ (`bqcd_arxiv.tex:637`, `1100`). -/
noncomputable def avgExploreKL [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A)
    (θ₁ θ₂ : Θ) : ℝ :=
  ∑ a : A, (π a).toReal * marginalKLReal Pobs θ₁ θ₂ a

theorem avgExploreKL_def [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₁ θ₂ : Θ) :
    avgExploreKL Pobs π θ₁ θ₂ = ∑ a : A, (π a).toReal * marginalKLReal Pobs θ₁ θ₂ a := by
  rw [avgExploreKL]

theorem avgExploreKL_nonneg [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₁ θ₂ : Θ) :
    0 ≤ avgExploreKL Pobs π θ₁ θ₂ := by
  rw [avgExploreKL]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (marginalKLReal_nonneg Pobs θ₁ θ₂ a)

@[simp]
theorem avgExploreKL_self [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A) (θ : Θ)
    [∀ a, SigmaFinite (Pobs θ a)] :
    avgExploreKL Pobs π θ θ = 0 := by
  simp [avgExploreKL]

/-- Parameter elimination gap $\Delta_\theta$ relative to the ground-truth post-change parameter
`θStar` and pre-change parameter `θ₀` (`bqcd_arxiv.tex:637`, `1106`):
$\Delta_\theta := \bar{D}_{\theta^*, \theta_0} - \frac{1}{2}(\bar{D}_{\theta^*, \theta_0} +
(\bar{D}_{\theta^*, \theta_0} - \bar{D}_{\theta^*, \theta})^+)$. -/
noncomputable def paramGap [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A)
    (θ₀ θStar θ : Θ) : ℝ :=
  avgExploreKL Pobs π θStar θ₀ -
    (avgExploreKL Pobs π θStar θ₀ +
      max (avgExploreKL Pobs π θStar θ₀ - avgExploreKL Pobs π θStar θ) 0) / 2

theorem paramGap_def [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A) (θ₀ θStar θ : Θ) :
    paramGap Pobs π θ₀ θStar θ =
      avgExploreKL Pobs π θStar θ₀ -
        (avgExploreKL Pobs π θStar θ₀ +
          max (avgExploreKL Pobs π θStar θ₀ - avgExploreKL Pobs π θStar θ) 0) / 2 := by
  rw [paramGap]

/-- Algebraic identity $\Delta_\theta = \frac{1}{2} \min(\bar{D}_{\theta^*, \theta_0},
\bar{D}_{\theta^*, \theta})$ (`bqcd_arxiv.tex:1106`). -/
theorem paramGap_eq_half_min [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A)
    (θ₀ θStar θ : Θ) :
    paramGap Pobs π θ₀ θStar θ =
      min (avgExploreKL Pobs π θStar θ₀) (avgExploreKL Pobs π θStar θ) / 2 := by
  rw [paramGap]
  rcases le_or_gt (avgExploreKL Pobs π θStar θ) (avgExploreKL Pobs π θStar θ₀) with hle | hgt
  · rw [max_eq_left (sub_nonneg.mpr hle), min_eq_right hle]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hgt.le), min_eq_left hgt.le]
    ring

theorem paramGap_nonneg [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A)
    (θ₀ θStar θ : Θ) :
    0 ≤ paramGap Pobs π θ₀ θStar θ := by
  rw [paramGap_eq_half_min]
  exact div_nonneg (le_min (avgExploreKL_nonneg _ _ _ _) (avgExploreKL_nonneg _ _ _ _))
    (by norm_num)

theorem paramGap_le_half_avgExploreKL [Fintype A] (Pobs : Θ → A → Measure X) (π : PMF A)
    (θ₀ θStar θ : Θ) :
    paramGap Pobs π θ₀ θStar θ ≤ avgExploreKL Pobs π θStar θ₀ / 2 := by
  rw [paramGap_eq_half_min]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

end Assumptions

end

end Papers.arxiv_2107_10492
