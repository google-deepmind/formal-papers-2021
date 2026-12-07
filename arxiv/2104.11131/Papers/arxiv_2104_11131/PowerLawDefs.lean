module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Law Hyperelastic Stored Energy Functions and Constitutive Identities

Formalization of Section 1 constitutive definitions (eqs. `(1.2)`–`(1.3)`) and Section 2
Definition 1 (``) and constitutive relations (`(2.3)`–`(2.8)`) of
`arXiv:2104.11131v2`.

## Main declarations

- `PowerLawExponents`: exponent tuple $(n_1,\dots,n_m)$ with $(\theta_j)$ and $(\beta_{ij})$
  satisfying conditions `(i)`–`(iv)` of Definition 1.
- `PowerLawLinearSystem`: the compatibility and isotropy linear system `(2.1a)`–`(2.1b)`.
- `IsIntervalInPoissonRange`, `IsAdmissiblePowerLaw`, `IsAdmissiblePowerLawOn`: admissibility
  over a non-degenerate Poisson-ratio interval $V \subseteq (-1, 1/2]$.
- `generalPrad`, `generalPtan`, `generalAHat`, `generalBHat`: constitutive functions `(1.2)` and
  `(1.3b)` for a stored energy function $\widehat{w}$.
- `powerStoredEnergy`, `powerPrad`, `powerPtan`, `powerAHat`, `powerBHat`, `paperPowerBHat`:
  explicit power-law formulas `(2.2)`–`(2.5a)`, the corrected `(2.5b)`, and the source formula
  `(2.5b)` (which omits nonzero contributions from $\beta_{ij} \in \{0, -1\}$ when
  $\varnothing \ne I_j \subsetneq \{1,\dots,n_j\}$).
- `generalPrad_powerStoredEnergy_eq`, `generalPtan_powerStoredEnergy_eq`,
  `generalAHat_powerStoredEnergy_eq`, `generalBHat_powerStoredEnergy_eq`,
  `paperPowerBHat_sub_powerBHat`, `powerBHat_diag`, `powerLaw_cond3_iff_isotropic`,
  `powerLaw_cond2_iff_linearCompatibility`.

## Source correspondence

- `Power_law_revision.tex` (`arXiv:2104.11131v2`):
  ``, ``, ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, ``, ``.

## Formalization Notes

- Equation `(2.5b)` (``, lines 167–173) restricts the sum for $\widehat{b}$ to
  $j \in J$, $i \in I_j = \{i : \beta_{ij} \ne -1, 0\}$ while keeping the numerator
  $(\delta/\eta)^{1+\beta_{ij}} - 1$. Because the bracket evaluates to $-1$ rather than $0$ at
  $\beta_{ij} \in \{-1, 0\}$, dropping $i \notin I_j$ omits
  $3 \eta^{\theta_j} \sum_{i \in I_j} \alpha_{ij}(\theta_j - \beta_{ij})$ whenever
  $\varnothing \ne I_j \subsetneq \{1,\dots,n_j\}$. Replacing $-1$ with $-(\delta/\eta)$ in the
  numerator yields an exact identity (`generalBHat_powerStoredEnergy_eq`).
-/

public section

namespace Papers.arxiv_2104_11131

open Real Finset

/-! ### 1. Definition 1: Power-Law Exponents and Linear Compatibility System -/

/-- Exponent data $(m, (n_1,\dots,n_m), (\theta_j), (\beta_{ij}))$ satisfying conditions
`(i)`–`(iv)` of Definition 1 (``). -/
structure PowerLawExponents where
  /-- Number of $\eta$-power blocks, satisfying $m \ge 2$. -/
  m : ℕ
  hm : 2 ≤ m
  /-- Number of $\delta/\eta$-power terms in block $j$, each positive. -/
  n : Fin m → ℕ
  hn_pos : ∀ j, 1 ≤ n j
  /-- Ordered outer exponents $\theta_1 < \dots < \theta_m$. -/
  θ : Fin m → ℝ
  hθ_mono : StrictMono θ
  /-- Ordered inner exponents $\beta_{1j} < \dots < \beta_{n_j j}$ within each block $j$. -/
  β : (j : Fin m) → Fin (n j) → ℝ
  hβ_mono : ∀ j, StrictMono (β j)
  /-- Condition `(ii)`: if $n_j = 1$, then $\theta_j \ne 0$ and $\beta_{1j} = \theta_j$. -/
  h_singleton : ∀ j (hj : n j = 1), θ j ≠ 0 ∧ β j ⟨0, by omega⟩ = θ j
  /-- Condition `(iii)`: at least one $\beta_{ij}$ differs from both $0$ and $-1$. -/
  h_nontriv_β : ∃ j i, β j i ≠ 0 ∧ β j i ≠ -1
  /-- Condition `(iv)`: at least one block has $n_j > 1$. -/
  h_gt_one : ∃ j, 1 < n j

/-- For any singleton block ($n_j = 1$), every inner exponent equals $\theta_j$. -/
theorem PowerLawExponents.beta_eq_theta_of_n_eq_one (e : PowerLawExponents)
    {j : Fin e.m} (hj : e.n j = 1) (i : Fin (e.n j)) : e.β j i = e.θ j := by
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hi
  exact (e.h_singleton j hj).2

/-- If $n_j = 1$, then $\theta_j \ne 0$. -/
theorem PowerLawExponents.theta_ne_zero_of_n_eq_one (e : PowerLawExponents)
    {j : Fin e.m} (hj : e.n j = 1) : e.θ j ≠ 0 :=
  (e.h_singleton j hj).1

/-- Linear compatibility and isotropy system `(2.1a)`–`(2.1b)` for coefficients
$\alpha_{ij} \in \mathbb{R}$ at Poisson ratio $\nu$. -/
structure PowerLawLinearSystem (e : PowerLawExponents) (ν : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) : Prop where
  /-- First equation of `(2.1a)`: $\sum_{j,i} \alpha_{ij}\theta_j = 0$. -/
  sum_theta : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j = 0
  /-- Second equation of `(2.1a)`: $\sum_{j,i} \alpha_{ij}\theta_j^2 = 1$. -/
  sum_theta_sq : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j ^ 2 = 1
  /-- Third equation of `(2.1a)`: $\sum_{j,i} \alpha_{ij}\beta_{ij}^2 = 3(1-\nu)/(1+\nu)$. -/
  sum_beta_sq :
    ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i ^ 2 = 3 * (1 - ν) / (1 + ν)
  /-- Isotropy equations `(2.1b)`: $\sum_i \alpha_{ij}(\theta_j - \beta_{ij}) = 0$ for each $j$. -/
  iso_block : ∀ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0

/-- A non-degenerate interval $V \subseteq (-1, 1/2]$ of admissible Poisson ratios. -/
def IsIntervalInPoissonRange (V : Set ℝ) : Prop :=
  V.Nontrivial ∧ Set.OrdConnected V ∧ V ⊆ Set.Ioc (-1 : ℝ) (1 / 2)

theorem isIntervalInPoissonRange_def (V : Set ℝ) :
    IsIntervalInPoissonRange V =
      (V.Nontrivial ∧ Set.OrdConnected V ∧ V ⊆ Set.Ioc (-1 : ℝ) (1 / 2)) := by rfl

theorem isIntervalInPoissonRange_iff {V : Set ℝ} :
    IsIntervalInPoissonRange V ↔
      V.Nontrivial ∧ Set.OrdConnected V ∧ V ⊆ Set.Ioc (-1 : ℝ) (1 / 2) := by exact Iff.rfl

/-- Every non-degenerate Poisson-ratio interval contains two distinct points and the open interval
between them. -/
theorem IsIntervalInPoissonRange.exists_Ioo {V : Set ℝ} (hV : IsIntervalInPoissonRange V) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ V ∧ a ∈ V ∧ b ∈ V := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hV.1
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact ⟨x, y, hlt, fun z hz ↦ hV.2.1.out hx hy ⟨hz.1.le, hz.2.le⟩, hx, hy⟩
  · exact ⟨y, x, hlt, fun z hz ↦ hV.2.1.out hy hx ⟨hz.1.le, hz.2.le⟩, hy, hx⟩

/-- Every open interval $(a, b) \subseteq (-1, 1/2]$ with $a < b$ satisfies
`IsIntervalInPoissonRange`. -/
theorem isIntervalInPoissonRange_Ioo {a b : ℝ} (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 1 / 2) :
    IsIntervalInPoissonRange (Set.Ioo a b) := by
  refine ⟨?_, Set.ordConnected_Ioo, fun x hx ↦ ⟨lt_of_le_of_lt ha hx.1, hx.2.le.trans hb⟩⟩
  refine ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩,
    (a + 2 * b) / 3, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Every half-open interval $(a, b] \subseteq (-1, 1/2]$ with $a < b$ satisfies
`IsIntervalInPoissonRange`. -/
theorem isIntervalInPoissonRange_Ioc {a b : ℝ} (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 1 / 2) :
    IsIntervalInPoissonRange (Set.Ioc a b) := by
  refine ⟨?_, Set.ordConnected_Ioc, fun x hx ↦ ⟨lt_of_le_of_lt ha hx.1, hx.2.trans hb⟩⟩
  exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, b, ⟨hab, le_rfl⟩, by linarith⟩

/-- Admissibility of exponent data `e` per Definition 1: there is a non-degenerate interval
$V \subseteq (-1, 1/2]$ on which `(2.1a)`–`(2.1b)` admits nonzero solutions $\alpha_{ij} \ne 0$. -/
def IsAdmissiblePowerLaw (e : PowerLawExponents) : Prop :=
  ∃ V : Set ℝ, IsIntervalInPoissonRange V ∧
    ∀ ν ∈ V, ∃ α : (j : Fin e.m) → Fin (e.n j) → ℝ,
      (∀ j i, α j i ≠ 0) ∧ PowerLawLinearSystem e ν α

theorem isAdmissiblePowerLaw_def (e : PowerLawExponents) :
    IsAdmissiblePowerLaw e =
      (∃ V : Set ℝ, IsIntervalInPoissonRange V ∧
        ∀ ν ∈ V, ∃ α : (j : Fin e.m) → Fin (e.n j) → ℝ,
          (∀ j i, α j i ≠ 0) ∧ PowerLawLinearSystem e ν α) := by rfl

theorem isAdmissiblePowerLaw_iff {e : PowerLawExponents} :
    IsAdmissiblePowerLaw e ↔
      ∃ V : Set ℝ, IsIntervalInPoissonRange V ∧
        ∀ ν ∈ V, ∃ α : (j : Fin e.m) → Fin (e.n j) → ℝ,
          (∀ j i, α j i ≠ 0) ∧ PowerLawLinearSystem e ν α := by exact Iff.rfl

/-- Explicit witness predicate certifying admissibility of `e` with coefficient family `α` on
a Poisson-ratio interval `V`. -/
def IsAdmissiblePowerLawOn (e : PowerLawExponents) (V : Set ℝ)
    (α : ℝ → (j : Fin e.m) → Fin (e.n j) → ℝ) : Prop :=
  IsIntervalInPoissonRange V ∧ ∀ ν ∈ V, (∀ j i, α ν j i ≠ 0) ∧ PowerLawLinearSystem e ν (α ν)

theorem isAdmissiblePowerLawOn_def (e : PowerLawExponents) (V : Set ℝ)
    (α : ℝ → (j : Fin e.m) → Fin (e.n j) → ℝ) :
    IsAdmissiblePowerLawOn e V α =
      (IsIntervalInPoissonRange V ∧
        ∀ ν ∈ V, (∀ j i, α ν j i ≠ 0) ∧ PowerLawLinearSystem e ν (α ν)) := by rfl

theorem IsAdmissiblePowerLawOn.isAdmissible {e : PowerLawExponents} {V : Set ℝ}
    {α : ℝ → (j : Fin e.m) → Fin (e.n j) → ℝ} (h : IsAdmissiblePowerLawOn e V α) :
    IsAdmissiblePowerLaw e :=
  ⟨V, h.1, fun ν hν ↦ ⟨α ν, h.2 ν hν⟩⟩

/-! ### 2. General Constitutive Functions and Power-Law Formulas -/

/-- General radial pressure constitutive function $\widehat{p}_{\mathrm{rad}}(\delta,\eta) =
\delta^2 \partial_\delta \widehat{w}(\delta,\eta)$ from `(1.2)`. -/
noncomputable def generalPrad (w : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  δ ^ 2 * deriv (fun x ↦ w x η) δ

theorem generalPrad_def (w : ℝ → ℝ → ℝ) (δ η : ℝ) :
    generalPrad w δ η = δ ^ 2 * deriv (fun x ↦ w x η) δ := by rfl

/-- General tangential pressure constitutive function $\widehat{p}_{\mathrm{tan}}(\delta,\eta) =
\widehat{p}_{\mathrm{rad}}(\delta,\eta) + \frac{3}{2}\delta\eta\,\partial_\eta
\widehat{w}(\delta,\eta)$ from `(1.2)`. -/
noncomputable def generalPtan (w : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  generalPrad w δ η + (3 / 2 : ℝ) * δ * η * deriv (fun y ↦ w δ y) η

theorem generalPtan_def (w : ℝ → ℝ → ℝ) (δ η : ℝ) :
    generalPtan w δ η =
      generalPrad w δ η + (3 / 2 : ℝ) * δ * η * deriv (fun y ↦ w δ y) η := by rfl

/-- General coefficient $\widehat{a}(\delta,\eta) = \partial_\delta
\widehat{p}_{\mathrm{rad}}(\delta,\eta)$ from `(1.3b)`. -/
noncomputable def generalAHat (pRad : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  deriv (fun x ↦ pRad x η) δ

theorem generalAHat_def (pRad : ℝ → ℝ → ℝ) (δ η : ℝ) :
    generalAHat pRad δ η = deriv (fun x ↦ pRad x η) δ := by rfl

/-- General coefficient $\widehat{b}(\delta,\eta) =
2\frac{\widehat{p}_{\mathrm{tan}} - \widehat{p}_{\mathrm{rad}}}{\eta - \delta} +
3\partial_\eta \widehat{p}_{\mathrm{rad}}(\delta,\eta)$ from `(1.3b)` (for $\delta \ne \eta$). -/
noncomputable def generalBHat (pRad pTan : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  2 * (pTan δ η - pRad δ η) / (η - δ) + 3 * deriv (fun y ↦ pRad δ y) η

theorem generalBHat_def (pRad pTan : ℝ → ℝ → ℝ) (δ η : ℝ) :
    generalBHat pRad pTan δ η =
      2 * (pTan δ η - pRad δ η) / (η - δ) + 3 * deriv (fun y ↦ pRad δ y) η := by rfl

/-- Active inner index set $I_j = \{i : \beta_{ij} \ne -1 \land \beta_{ij} \ne 0\}$ from `(2.5)`. -/
noncomputable def activeInner (e : PowerLawExponents) (j : Fin e.m) : Finset (Fin (e.n j)) :=
  Finset.univ.filter fun i ↦ e.β j i ≠ -1 ∧ e.β j i ≠ 0

theorem activeInner_def (e : PowerLawExponents) (j : Fin e.m) :
    activeInner e j = Finset.univ.filter fun i ↦ e.β j i ≠ -1 ∧ e.β j i ≠ 0 := by rfl

theorem mem_activeInner_iff {e : PowerLawExponents} {j : Fin e.m} {i : Fin (e.n j)} :
    i ∈ activeInner e j ↔ e.β j i ≠ -1 ∧ e.β j i ≠ 0 := by
  simp [activeInner_def]

/-- Active outer block set $J = \{j : I_j \ne \varnothing\}$ from `(2.5)`. -/
noncomputable def activeOuter (e : PowerLawExponents) : Finset (Fin e.m) :=
  Finset.univ.filter fun j ↦ (activeInner e j).Nonempty

theorem activeOuter_def (e : PowerLawExponents) :
    activeOuter e = Finset.univ.filter fun j ↦ (activeInner e j).Nonempty := by rfl

@[simp]
theorem mem_activeOuter_iff {e : PowerLawExponents} {j : Fin e.m} :
    j ∈ activeOuter e ↔ (activeInner e j).Nonempty := by
  simp [activeOuter_def]

/-- By condition `(iii)` of Definition 1, $J$ is nonempty. -/
theorem activeOuter_nonempty (e : PowerLawExponents) : (activeOuter e).Nonempty := by
  obtain ⟨j, i, hi0, hi1⟩ := e.h_nontriv_β
  exact ⟨j, mem_activeOuter_iff.mpr ⟨i, mem_activeInner_iff.mpr ⟨hi1, hi0⟩⟩⟩

/-- Power-law stored energy function $\widehat{w}(\delta,\eta)$ given by `(2.2)` on
$(0, \infty)^2$. -/
noncomputable def powerStoredEnergy (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) : ℝ :=
  κ * (∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j), α j i * (δ / η) ^ (e.β j i) -
    ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i)

theorem powerStoredEnergy_def (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    powerStoredEnergy e κ α δ η =
      κ * (∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j), α j i * (δ / η) ^ (e.β j i) -
        ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i) := by rfl

/-- Normalization at the reference configuration: $\widehat{w}(1, 1) = 0$. -/
@[simp]
theorem powerStoredEnergy_one_one (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) :
    powerStoredEnergy e κ α 1 1 = 0 := by
  simp [powerStoredEnergy_def]

/-- Power-law radial pressure $\widehat{p}_{\mathrm{rad}}(\delta,\eta)$ from `(2.3)`. -/
noncomputable def powerPrad (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) : ℝ :=
  κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
    ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i)

theorem powerPrad_def (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    powerPrad e κ α δ η =
      κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i) := by rfl

/-- Power-law tangential pressure $\widehat{p}_{\mathrm{tan}}(\delta,\eta)$ from `(2.4)`. -/
noncomputable def powerPtan (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) : ℝ :=
  κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
    ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i)

theorem powerPtan_def (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    powerPtan e κ α δ η =
      κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) := by rfl

/-- Power-law coefficient $\widehat{a}(\delta,\eta)$ from `(2.5a)`. -/
noncomputable def powerAHat (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) : ℝ :=
  κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
    ∑ i ∈ activeInner e j, α j i * e.β j i * (1 + e.β j i) * (δ / η) ^ (e.β j i)

theorem powerAHat_def (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    powerAHat e κ α δ η =
      κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
        ∑ i ∈ activeInner e j, α j i * e.β j i * (1 + e.β j i) * (δ / η) ^ (e.β j i) := by rfl

/-- Corrected power-law coefficient $\widehat{b}(\delta,\eta)$ matching `(1.3b)` for all
$\delta, \eta > 0$ with $\delta \ne \eta$ (and vanishing at $\delta = \eta$), obtained from `(2.5b)`
by replacing $1$ with $\delta/\eta$ in the difference numerator so terms with
$\beta_{ij} \in \{0,-1\}$ vanish identically. -/
noncomputable def powerBHat (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) : ℝ :=
  if δ = η then 0
  else
    3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
      ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
        (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) + e.β j i * (δ / η) ^ (1 + e.β j i))

theorem powerBHat_def (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    powerBHat e κ α δ η =
      if δ = η then 0
      else
        3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
          ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
            (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
              e.β j i * (δ / η) ^ (1 + e.β j i)) := by rfl

/-- The formula written in `(2.5b)` of `arXiv:2104.11131v2`, which restricts to $j \in J, i \in I_j$
while subtracting $1$ instead of $\delta/\eta$. -/
noncomputable def paperPowerBHat (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) : ℝ :=
  3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
    ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
      (((δ / η) ^ (1 + e.β j i) - 1) / (1 - δ / η) + e.β j i * (δ / η) ^ (1 + e.β j i))

theorem paperPowerBHat_def (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    paperPowerBHat e κ α δ η =
      3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
        ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - 1) / (1 - δ / η) +
            e.β j i * (δ / η) ^ (1 + e.β j i)) := by rfl

@[simp]
theorem powerBHat_diag (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ : ℝ) :
    powerBHat e κ α δ δ = 0 := by
  simp [powerBHat_def]

/-! ### 3. Derivative Identities for Eqs. `(2.3)`–`(2.5)` -/

private lemma hasDerivAt_rpow_div_fst {η δ b : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun x ↦ (x / η) ^ b) (b * (δ / η) ^ b / δ) δ := by
  have hq : 0 < δ / η := div_pos hδ hη
  have hd : HasDerivAt (fun x ↦ x / η) (1 / η) δ := (hasDerivAt_id δ).div_const η
  have hr : HasDerivAt (fun x ↦ x ^ b) (b * (δ / η) ^ (b - 1)) (δ / η) :=
    Real.hasDerivAt_rpow_const (Or.inl hq.ne')
  have hc : HasDerivAt ((fun x ↦ x ^ b) ∘ fun x ↦ x / η)
      (b * (δ / η) ^ (b - 1) * (1 / η)) δ := hr.comp δ hd
  refine hc.congr_deriv ?_
  rw [Real.rpow_sub hq, Real.rpow_one]
  field_simp [hδ.ne', hη.ne']

private lemma hasDerivAt_eta_rpow_div_snd {δ η t b : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun y ↦ y ^ t * (δ / y) ^ b)
      ((t - b) * η ^ (t - 1) * (δ / η) ^ b) η := by
  have hq : 0 < δ / η := div_pos hδ hη
  have h1 : HasDerivAt (fun y ↦ y ^ t) (t * η ^ (t - 1)) η :=
    Real.hasDerivAt_rpow_const (Or.inl hη.ne')
  have h2 : HasDerivAt (fun y ↦ δ / y) (-(δ / η ^ 2)) η := by
    have := (hasDerivAt_inv hη.ne').const_mul δ
    convert this using 1
    · ext y; ring
    · field_simp [hη.ne']
  have h3 : HasDerivAt (fun y ↦ (δ / y) ^ b) (b * (δ / η) ^ (b - 1) * (-(δ / η ^ 2))) η :=
    (Real.hasDerivAt_rpow_const (Or.inl hq.ne')).comp η h2
  convert h1.mul h3 using 1
  rw [Real.rpow_sub hq, Real.rpow_one, Real.rpow_sub hη, Real.rpow_one]
  field_simp [hδ.ne', hη.ne']
  ring

private lemma powerStoredEnergy_eq_sum_term (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    powerStoredEnergy e κ α δ η =
      κ * (∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (η ^ (e.θ j) * (δ / η) ^ (e.β j i)) -
        ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i) := by
  rw [powerStoredEnergy_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact $\delta$-derivative of `powerStoredEnergy` for $\delta, \eta > 0$. -/
theorem hasDerivAt_powerStoredEnergy_fst (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun x ↦ powerStoredEnergy e κ α x η)
      (powerPrad e κ α δ η / δ ^ 2) δ := by
  have hfun : (fun x ↦ powerStoredEnergy e κ α x η) =
      fun x ↦ κ * (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (η ^ (e.θ j) * (x / η) ^ (e.β j i)) -
        ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i) := by
    ext x; exact powerStoredEnergy_eq_sum_term e κ α x η
  rw [hfun]
  have hsum : HasDerivAt
      (fun x ↦ ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (η ^ (e.θ j) * (x / η) ^ (e.β j i)))
      (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (η ^ (e.θ j) * (e.β j i * (δ / η) ^ (e.β j i) / δ))) δ := by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_rpow_div_fst hδ hη).const_mul (η ^ (e.θ j))).const_mul (α j i)
  have hfull := (hsum.sub_const (∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i)).const_mul κ
  refine hfull.congr_deriv ?_
  rw [powerPrad_def]
  have hq : 0 < δ / η := div_pos hδ hη
  have h_eq : ∑ j : Fin e.m, η ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i) =
      δ ^ 2 * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (η ^ (e.θ j) * (e.β j i * (δ / η) ^ (e.β j i) / δ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_add hη, Real.rpow_one, Real.rpow_add hq, Real.rpow_one]
    field_simp [hδ.ne', hη.ne']
  rw [h_eq]
  field_simp [hδ.ne']

/-- Exact $\eta$-derivative of `powerStoredEnergy` for $\delta, \eta > 0$. -/
theorem hasDerivAt_powerStoredEnergy_snd (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun y ↦ powerStoredEnergy e κ α δ y)
      (κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * ((e.θ j - e.β j i) * η ^ (e.θ j - 1) * (δ / η) ^ (e.β j i))) η := by
  have hfun : (fun y ↦ powerStoredEnergy e κ α δ y) =
      fun y ↦ κ * (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (y ^ (e.θ j) * (δ / y) ^ (e.β j i)) -
        ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i) := by
    ext y; exact powerStoredEnergy_eq_sum_term e κ α δ y
  rw [hfun]
  have hsum : HasDerivAt
      (fun y ↦ ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (y ^ (e.θ j) * (δ / y) ^ (e.β j i)))
      (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * ((e.θ j - e.β j i) * η ^ (e.θ j - 1) * (δ / η) ^ (e.β j i))) η := by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_eta_rpow_div_snd hδ hη).const_mul (α j i)
  exact (hsum.sub_const _).const_mul κ

/-- Verification of `(2.3)`: `generalPrad (powerStoredEnergy e κ α) δ η = powerPrad e κ α δ η`
for $\delta, \eta > 0$. -/
theorem generalPrad_powerStoredEnergy_eq (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    generalPrad (powerStoredEnergy e κ α) δ η = powerPrad e κ α δ η := by
  rw [generalPrad_def, (hasDerivAt_powerStoredEnergy_fst e κ α hδ hη).deriv]
  field_simp [hδ.ne']

/-- Verification of `(2.4)`: `generalPtan (powerStoredEnergy e κ α) δ η = powerPtan e κ α δ η`
for $\delta, \eta > 0$. -/
theorem generalPtan_powerStoredEnergy_eq (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    generalPtan (powerStoredEnergy e κ α) δ η = powerPtan e κ α δ η := by
  rw [generalPtan_def, generalPrad_powerStoredEnergy_eq e κ α hδ hη,
    (hasDerivAt_powerStoredEnergy_snd e κ α hδ hη).deriv, powerPrad_def, powerPtan_def]
  have hq : 0 < δ / η := div_pos hδ hη
  have h_eq : (3 / 2 : ℝ) * δ * η * (κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * ((e.θ j - e.β j i) * η ^ (e.θ j - 1) * (δ / η) ^ (e.β j i))) =
      κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) * ∑ i : Fin (e.n j),
        α j i * (3 * (e.θ j - e.β j i)) * (δ / η) ^ (1 + e.β j i) := by
    rw [← mul_assoc, mul_comm ((3 / 2 : ℝ) * δ * η) κ, mul_assoc κ]
    have hmul : (3 / 2 : ℝ) * δ * η * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
          α j i * ((e.θ j - e.β j i) * η ^ (e.θ j - 1) * (δ / η) ^ (e.β j i)) =
        (1 / 2 : ℝ) * ∑ j : Fin e.m, η ^ (1 + e.θ j) * ∑ i : Fin (e.n j),
          α j i * (3 * (e.θ j - e.β j i)) * (δ / η) ^ (1 + e.β j i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_add hη, Real.rpow_one, Real.rpow_sub hη, Real.rpow_one,
        Real.rpow_add hq, Real.rpow_one]
      field_simp [hδ.ne', hη.ne']
    rw [hmul]; ring
  rw [h_eq]
  have hcomb : κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i) +
      κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * (3 * (e.θ j - e.β j i)) * (δ / η) ^ (1 + e.β j i) =
      κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) := by
    have h1 : κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
          ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i) =
        κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
          ∑ i : Fin (e.n j), α j i * (2 * e.β j i) * (δ / η) ^ (1 + e.β j i) := by
      have hi : ∀ j : Fin e.m,
          2 * ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i) =
          ∑ i : Fin (e.n j), α j i * (2 * e.β j i) * (δ / η) ^ (1 + e.β j i) := fun j ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      calc
        κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
            ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i)
          = κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
            (2 * ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by simp_rw [hi]
    rw [h1, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact hcomb

private lemma powerPrad_eq_sum_term (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) (δ η : ℝ) :
    powerPrad e κ α δ η =
      κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i * (η ^ (1 + e.θ j) * (δ / η) ^ (1 + e.β j i)) := by
  rw [powerPrad_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact $\delta$-derivative of `powerPrad`, proving `(2.5a)` for all $\delta, \eta > 0$. -/
theorem hasDerivAt_powerPrad_fst (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun x ↦ powerPrad e κ α x η) (powerAHat e κ α δ η) δ := by
  have hfun : (fun x ↦ powerPrad e κ α x η) =
      fun x ↦ κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i * (η ^ (1 + e.θ j) * (x / η) ^ (1 + e.β j i)) := by
    ext x; exact powerPrad_eq_sum_term e κ α x η
  rw [hfun]
  have hsum : HasDerivAt
      (fun x ↦ ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i * (η ^ (1 + e.θ j) * (x / η) ^ (1 + e.β j i)))
      (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i *
          (η ^ (1 + e.θ j) * ((1 + e.β j i) * (δ / η) ^ (1 + e.β j i) / δ))) δ := by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_rpow_div_fst hδ hη).const_mul (η ^ (1 + e.θ j))).const_mul
      (α j i * e.β j i)
  refine (hsum.const_mul κ).congr_deriv ?_
  rw [powerAHat_def]
  have hq : 0 < δ / η := div_pos hδ hη
  have h_full : ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i *
          (η ^ (1 + e.θ j) * ((1 + e.β j i) * (δ / η) ^ (1 + e.β j i) / δ)) =
      ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
        α j i * e.β j i * (1 + e.β j i) * (δ / η) ^ (e.β j i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_add hη, Real.rpow_one, Real.rpow_add hq, Real.rpow_one]
    field_simp [hδ.ne', hη.ne']
  rw [h_full]
  congr 1
  have h_inner : ∀ j : Fin e.m,
      ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) * (δ / η) ^ (e.β j i) =
      ∑ i ∈ activeInner e j, α j i * e.β j i * (1 + e.β j i) * (δ / η) ^ (e.β j i) := by
    intro j
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ e.β j i ≠ -1 ∧ e.β j i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(e.β j i ≠ -1 ∧ e.β j i ≠ 0)),
        α j i * e.β j i * (1 + e.β j i) * (δ / η) ^ (e.β j i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi
      by_cases hneg : e.β j i = -1
      · simp [hneg]
      · simp [hi hneg]
    rw [hzero, add_zero]; rfl
  simp_rw [h_inner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j ↦ (activeInner e j).Nonempty)]
  have hzero_out : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬(activeInner e j).Nonempty),
      η ^ (e.θ j) *
        ∑ i ∈ activeInner e j, α j i * e.β j i * (1 + e.β j i) * (δ / η) ^ (e.β j i) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_nonempty_iff_eq_empty] at hj
    simp [hj]
  rw [hzero_out, add_zero]; rfl

/-- Verification of `(2.5a)`: `generalAHat (powerPrad e κ α) δ η = powerAHat e κ α δ η`
for $\delta, \eta > 0$. -/
theorem generalAHat_powerStoredEnergy_eq (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    generalAHat (powerPrad e κ α) δ η = powerAHat e κ α δ η := by
  rw [generalAHat_def, (hasDerivAt_powerPrad_fst e κ α hδ hη).deriv]

/-- Exact $\eta$-derivative of `powerPrad` for $\delta, \eta > 0$. -/
theorem hasDerivAt_powerPrad_snd (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun y ↦ powerPrad e κ α δ y)
      (κ * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
        α j i * e.β j i * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i)) η := by
  have hfun : (fun y ↦ powerPrad e κ α δ y) =
      fun y ↦ κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i * (y ^ (1 + e.θ j) * (δ / y) ^ (1 + e.β j i)) := by
    ext y; exact powerPrad_eq_sum_term e κ α δ y
  rw [hfun]
  have hsum : HasDerivAt
      (fun y ↦ ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i * (y ^ (1 + e.θ j) * (δ / y) ^ (1 + e.β j i)))
      (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * e.β j i *
          (((1 + e.θ j) - (1 + e.β j i)) * η ^ ((1 + e.θ j) - 1) *
            (δ / η) ^ (1 + e.β j i))) η := by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_eta_rpow_div_snd hδ hη).const_mul (α j i * e.β j i)
  refine (hsum.const_mul κ).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : (1 + e.θ j) - 1 = e.θ j := by ring
  have hsub : (1 + e.θ j) - (1 + e.β j i) = e.θ j - e.β j i := by ring
  rw [hexp, hsub]
  ring

/-- Verification of the corrected `(2.5b)`: under the isotropy equation `(2.1b)`,
`generalBHat (powerPrad e κ α) (powerPtan e κ α) δ η = powerBHat e κ α δ η` for all
$\delta, \eta > 0$ with $\delta \ne \eta$. -/
theorem generalBHat_powerStoredEnergy_eq (e : PowerLawExponents) (κ : ℝ)
    {α : (j : Fin e.m) → Fin (e.n j) → ℝ}
    (hiso : ∀ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hne : δ ≠ η) :
    generalBHat (powerPrad e κ α) (powerPtan e κ α) δ η = powerBHat e κ α δ η := by
  rw [generalBHat_def, (hasDerivAt_powerPrad_snd e κ α hδ hη).deriv,
    powerPrad_def, powerPtan_def, powerBHat_def]
  simp only [hne, ↓reduceIte]
  have h1y : 1 - δ / η ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (by
    calc δ = δ / η * η := by field_simp [hη.ne']
      _ = 1 * η := by rw [← h]
      _ = η := one_mul η))
  have hdiff_eta : η - δ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h_ptan_sub :
      2 * (κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
        ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) -
        κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
          ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i)) / (η - δ) =
      3 * κ * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
        α j i * (e.θ j - e.β j i) * (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η)) := by
    have h_inner_diff : ∀ j : Fin e.m,
        ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) -
          2 * ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i) =
        3 * ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) := by
      intro j
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h_iso_sub : ∀ j : Fin e.m,
        ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) =
        ∑ i : Fin (e.n j),
          α j i * (e.θ j - e.β j i) * ((δ / η) ^ (1 + e.β j i) - δ / η) := by
      intro j
      have hterm : ∀ i : Fin (e.n j),
          α j i * (e.θ j - e.β j i) * ((δ / η) ^ (1 + e.β j i) - δ / η) =
            α j i * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) -
            α j i * (e.θ j - e.β j i) * (δ / η) := fun i ↦ by ring
      have hsub : ∑ i : Fin (e.n j),
            α j i * (e.θ j - e.β j i) * ((δ / η) ^ (1 + e.β j i) - δ / η) =
          (∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i)) -
          (∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i)) * (δ / η) := by
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsub, hiso j, zero_mul, sub_zero]
    have h_combine :
        2 * (κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
          ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) -
          κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
            ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i)) =
        3 * κ * η * ∑ j : Fin e.m, η ^ (e.θ j) *
          ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) * ((δ / η) ^ (1 + e.β j i) - δ / η) := by
      calc
        2 * (κ / 2 * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
            ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) -
            κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
              ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i))
          = κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
            (∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i) -
              2 * ∑ i : Fin (e.n j), α j i * e.β j i * (δ / η) ^ (1 + e.β j i)) := by
              rw [mul_sub]
              conv_lhs =>
                arg 1
                rw [← mul_assoc, Finset.mul_sum]
              conv_lhs =>
                arg 2
                rw [← mul_assoc, Finset.mul_sum]
              rw [← Finset.sum_sub_distrib]
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 3 * κ * ∑ j : Fin e.m, η ^ (1 + e.θ j) *
            ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) *
              ((δ / η) ^ (1 + e.β j i) - δ / η) := by
              simp_rw [h_inner_diff, h_iso_sub]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 3 * κ * η * ∑ j : Fin e.m, η ^ (e.θ j) *
            ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) *
              ((δ / η) ^ (1 + e.β j i) - δ / η) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Real.rpow_add hη, Real.rpow_one]
              ring
    rw [h_combine]
    have hη_div : η / (η - δ) = (1 - δ / η)⁻¹ := by
      field_simp [hη.ne', hdiff_eta, h1y]
    calc
      3 * κ * η * (∑ j : Fin e.m, η ^ (e.θ j) *
          ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) * ((δ / η) ^ (1 + e.β j i) - δ / η)) /
          (η - δ)
        = 3 * κ * (η / (η - δ)) * ∑ j : Fin e.m, η ^ (e.θ j) *
            ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) * ((δ / η) ^ (1 + e.β j i) - δ / η) := by
            ring
      _ = 3 * κ * ∑ j : Fin e.m, η ^ (e.θ j) *
            ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) *
              (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η)) := by
            rw [hη_div, mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_ptan_sub]
  have h_all :
      3 * κ * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
          α j i * (e.θ j - e.β j i) * (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η)) +
        3 * (κ * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
          α j i * e.β j i * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i)) =
      3 * κ * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
        α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
            e.β j i * (δ / η) ^ (1 + e.β j i)) := by
    have h3 : 3 * (κ * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
          α j i * e.β j i * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i)) =
        3 * κ * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
          α j i * (e.θ j - e.β j i) * (e.β j i * (δ / η) ^ (1 + e.β j i)) := by
      rw [← mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h3, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_all]
  congr 1
  have h_inner_filt : ∀ j : Fin e.m,
      ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
            e.β j i * (δ / η) ^ (1 + e.β j i)) =
      ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
            e.β j i * (δ / η) ^ (1 + e.β j i)) := by
    intro j
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ e.β j i ≠ -1 ∧ e.β j i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(e.β j i ≠ -1 ∧ e.β j i ≠ 0)),
        α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
            e.β j i * (δ / η) ^ (1 + e.β j i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi
      by_cases hneg : e.β j i = -1
      · rw [hneg]
        have hexp : (1 : ℝ) + -1 = 0 := by norm_num
        rw [hexp, Real.rpow_zero]
        have hbr : (1 - δ / η) / (1 - δ / η) + (-1) * 1 = 0 := by
          rw [div_self h1y]; ring
        rw [hbr, mul_zero]
      · have h0 : e.β j i = 0 := hi hneg
        rw [h0]
        have hexp : (1 : ℝ) + 0 = 1 := by norm_num
        rw [hexp, Real.rpow_one]
        simp
    rw [hzero, add_zero]; rfl
  simp_rw [h_inner_filt]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j ↦ (activeInner e j).Nonempty)]
  have hzero_out : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬(activeInner e j).Nonempty),
      η ^ (e.θ j) * ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
        (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
          e.β j i * (δ / η) ^ (1 + e.β j i)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_nonempty_iff_eq_empty] at hj
    simp [hj]
  rw [hzero_out, add_zero]; rfl

/-- Exact discrepancy between the source formula `(2.5b)` (`paperPowerBHat`) and the true
coefficient `powerBHat` for $\eta \ne 0$ and $\delta \ne \eta$. -/
theorem paperPowerBHat_sub_powerBHat (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hη : η ≠ 0) (hne : δ ≠ η) :
    paperPowerBHat e κ α δ η - powerBHat e κ α δ η =
      -(3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
        ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i)) := by
  rw [paperPowerBHat_def, powerBHat_def]
  simp only [hne, ↓reduceIte]
  have h1y : 1 - δ / η ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (by
    calc δ = δ / η * η := by field_simp [hη]
      _ = 1 * η := by rw [← h]
      _ = η := one_mul η))
  have hsub_in : ∀ j : Fin e.m,
      ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - 1) / (1 - δ / η) + e.β j i * (δ / η) ^ (1 + e.β j i)) -
        ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
            e.β j i * (δ / η) ^ (1 + e.β j i)) =
      -(∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i)) := by
    intro j
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbr :
        (((δ / η) ^ (1 + e.β j i) - 1) / (1 - δ / η) + e.β j i * (δ / η) ^ (1 + e.β j i)) -
          (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
            e.β j i * (δ / η) ^ (1 + e.β j i)) = -1 := by
      field_simp [h1y]
      ring
    linear_combination α j i * (e.θ j - e.β j i) * hbr
  calc
    3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
        ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - 1) / (1 - δ / η) + e.β j i * (δ / η) ^ (1 + e.β j i)) -
      3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
        ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
          (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) + e.β j i * (δ / η) ^ (1 + e.β j i))
      = 3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
          (∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
            (((δ / η) ^ (1 + e.β j i) - 1) / (1 - δ / η) +
              e.β j i * (δ / η) ^ (1 + e.β j i)) -
          ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i) *
            (((δ / η) ^ (1 + e.β j i) - δ / η) / (1 - δ / η) +
              e.β j i * (δ / η) ^ (1 + e.β j i))) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
          -(∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i)) := by
          simp_rw [hsub_in]
    _ = -(3 * κ * ∑ j ∈ activeOuter e, η ^ (e.θ j) *
          ∑ i ∈ activeInner e j, α j i * (e.θ j - e.β j i)) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]

/-! ### 4. Equivalence of `(2.1a)`–`(2.1b)` with `(2.6)`–`(2.8)` -/

private lemma sum_rpow_eq_zero_of_strictMono {m : ℕ} {γ : Fin m → ℝ} (hγ : StrictMono γ)
    {c : Fin m → ℝ} (h : ∀ δ : ℝ, 0 < δ → ∑ j : Fin m, c j * δ ^ (γ j) = 0) :
    ∀ j : Fin m, c j = 0 := by
  induction m with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    let jlast : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hlast : c jlast = 0 := by
      have h_tend : Filter.Tendsto
          (fun x : ℝ ↦ ∑ j : Fin (k + 1), c j * Real.exp ((γ j - γ jlast) * x))
          Filter.atTop (nhds (c jlast)) := by
        have hsplit : ∀ x : ℝ,
            ∑ j : Fin (k + 1), c j * Real.exp ((γ j - γ jlast) * x) =
            c jlast + ∑ j ∈ Finset.univ.erase jlast,
              c j * Real.exp ((γ j - γ jlast) * x) := by
          intro x
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jlast)]
          simp [jlast]
        simp_rw [hsplit]
        have hzero : Filter.Tendsto
            (fun x : ℝ ↦ ∑ j ∈ Finset.univ.erase jlast, c j * Real.exp ((γ j - γ jlast) * x))
            Filter.atTop (nhds 0) := by
          have hterm : ∀ j ∈ Finset.univ.erase jlast,
              Filter.Tendsto (fun x : ℝ ↦ c j * Real.exp ((γ j - γ jlast) * x))
                Filter.atTop (nhds 0) := by
            intro j hj
            have hjlt : j < jlast :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun heq ↦ by
                exact (Finset.mem_erase.mp hj).1 (Fin.ext heq))
            have hneg : γ j - γ jlast < 0 := sub_neg.mpr (hγ hjlt)
            have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp ((γ j - γ jlast) * x))
                Filter.atTop (nhds 0) :=
              Real.tendsto_exp_atBot.comp
                (Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id)
            simpa using hexp.const_mul (c j)
          simpa using tendsto_finsetSum _ hterm
        simpa only [add_zero] using tendsto_const_nhds.add hzero
      have h_eq0 : ∀ x : ℝ,
          ∑ j : Fin (k + 1), c j * Real.exp ((γ j - γ jlast) * x) = 0 := by
        intro x
        have hdx := h (Real.exp x) (Real.exp_pos x)
        have hdiv :
            (∑ j : Fin (k + 1), c j * (Real.exp x) ^ (γ j)) * Real.exp (-γ jlast * x) = 0 := by
          rw [hdx, zero_mul]
        rw [Finset.sum_mul] at hdiv
        rw [← hdiv]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      exact tendsto_nhds_unique h_tend (tendsto_const_nhds.congr fun x ↦ (h_eq0 x).symm)
    have h_ih : ∀ j : Fin k, c (Fin.castSucc j) = 0 := by
      refine ih (fun a b hab ↦ hγ (Fin.castSucc_lt_castSucc_iff.mpr hab)) ?_
      intro δ hδ
      have := h δ hδ
      rw [Fin.sum_univ_castSucc] at this
      have hjlast_eq : (Fin.last k) = jlast := rfl
      rw [hjlast_eq, hlast, zero_mul, add_zero] at this
      exact this
    intro j
    exact Fin.lastCases hlast h_ih j

/-- Equivalence `(2.1b) ↔ (2.8)`: the isotropy condition `(2.1b)` holds if and only if
$\widehat{p}_{\mathrm{rad}}(\delta,\delta) = \widehat{p}_{\mathrm{tan}}(\delta,\delta)$ for all
$\delta > 0$. -/
theorem powerLaw_cond3_iff_isotropic (e : PowerLawExponents) {κ : ℝ} (hκ : κ ≠ 0)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) :
    (∀ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0) ↔
      (∀ δ : ℝ, 0 < δ → powerPrad e κ α δ δ = powerPtan e κ α δ δ) := by
  have hdiff : ∀ δ : ℝ, 0 < δ →
      powerPtan e κ α δ δ - powerPrad e κ α δ δ =
      (3 / 2 * κ) * ∑ j : Fin e.m,
        (∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i)) * δ ^ (1 + e.θ j) := by
    intro δ hδ
    rw [powerPtan_def, powerPrad_def, div_self hδ.ne']
    simp only [Real.one_rpow, mul_one]
    have h_split : ∑ j : Fin e.m, δ ^ (1 + e.θ j) *
          ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) -
        2 * ∑ j : Fin e.m, δ ^ (1 + e.θ j) *
          ∑ i : Fin (e.n j), α j i * e.β j i =
        3 * ∑ j : Fin e.m, (∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i)) * δ ^ (1 + e.θ j) := by
      conv_lhs => arg 2; rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      conv_lhs => arg 2; rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      κ / 2 * ∑ j : Fin e.m, δ ^ (1 + e.θ j) *
          ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) -
        κ * ∑ j : Fin e.m, δ ^ (1 + e.θ j) * ∑ i : Fin (e.n j), α j i * e.β j i
        = κ / 2 * (∑ j : Fin e.m, δ ^ (1 + e.θ j) *
            ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) -
          2 * ∑ j : Fin e.m, δ ^ (1 + e.θ j) *
            ∑ i : Fin (e.n j), α j i * e.β j i) := by ring
      _ = κ / 2 * (3 * ∑ j : Fin e.m,
          (∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i)) * δ ^ (1 + e.θ j)) := by rw [h_split]
      _ = _ := by ring
  constructor
  · intro hiso δ hδ
    have hd := hdiff δ hδ
    simp only [hiso, zero_mul, Finset.sum_const_zero, mul_zero] at hd
    linarith
  · intro heq
    refine sum_rpow_eq_zero_of_strictMono
      (fun a b hab ↦ by linarith [e.hθ_mono hab] : StrictMono fun j ↦ 1 + e.θ j) ?_
    intro δ hδ
    have hd := hdiff δ hδ
    rw [heq δ hδ, sub_self] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (by norm_num) hκ)

/-- Compatibility with linear elasticity `(2.6)` and natural reference state `(2.7)` at
$(\delta, \eta) = (1, 1)$ for a power-law constitutive function. -/
def SatisfiesLinearCompatibility (e : PowerLawExponents) (κ ν : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) : Prop :=
  powerPrad e κ α 1 1 = 0 ∧
  powerPtan e κ α 1 1 = 0 ∧
  deriv (fun x ↦ powerPrad e κ α x 1) 1 = κ * (3 * (1 - ν) / (1 + ν)) ∧
  deriv (fun y ↦ powerPrad e κ α 1 y) 1 = κ * (-(2 * (1 - 2 * ν) / (1 + ν))) ∧
  deriv (fun x ↦ powerPtan e κ α x 1) 1 = κ * (3 * ν / (1 + ν)) ∧
  deriv (fun y ↦ powerPtan e κ α 1 y) 1 = κ * ((1 - 2 * ν) / (1 + ν))

theorem satisfiesLinearCompatibility_def (e : PowerLawExponents) (κ ν : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) :
    SatisfiesLinearCompatibility e κ ν α =
      (powerPrad e κ α 1 1 = 0 ∧
      powerPtan e κ α 1 1 = 0 ∧
      deriv (fun x ↦ powerPrad e κ α x 1) 1 = κ * (3 * (1 - ν) / (1 + ν)) ∧
      deriv (fun y ↦ powerPrad e κ α 1 y) 1 = κ * (-(2 * (1 - 2 * ν) / (1 + ν))) ∧
      deriv (fun x ↦ powerPtan e κ α x 1) 1 = κ * (3 * ν / (1 + ν)) ∧
      deriv (fun y ↦ powerPtan e κ α 1 y) 1 = κ * ((1 - 2 * ν) / (1 + ν))) := by rfl

private lemma hasDerivAt_powerPtan_fst (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun x ↦ powerPtan e κ α x η)
      (κ / 2 * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (1 + e.β j i) * (δ / η) ^ (e.β j i)) δ := by
  have hfun : (fun x ↦ powerPtan e κ α x η) =
      fun x ↦ κ / 2 * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (η ^ (1 + e.θ j) * (x / η) ^ (1 + e.β j i)) := by
    ext x
    rw [powerPtan_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun x ↦ ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (η ^ (1 + e.θ j) * (x / η) ^ (1 + e.β j i)))
      (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) *
          (η ^ (1 + e.θ j) * ((1 + e.β j i) * (δ / η) ^ (1 + e.β j i) / δ))) δ := by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_rpow_div_fst hδ hη).const_mul (η ^ (1 + e.θ j))).const_mul
      (α j i * (3 * e.θ j - e.β j i))
  refine (hsum.const_mul (κ / 2)).congr_deriv ?_
  have hq : 0 < δ / η := div_pos hδ hη
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_add hη, Real.rpow_one, Real.rpow_add hq, Real.rpow_one]
  field_simp [hδ.ne', hη.ne']

private lemma hasDerivAt_powerPtan_snd (e : PowerLawExponents) (κ : ℝ)
    (α : (j : Fin e.m) → Fin (e.n j) → ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (fun y ↦ powerPtan e κ α δ y)
      (κ / 2 * ∑ j : Fin e.m, η ^ (e.θ j) * ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (e.θ j - e.β j i) * (δ / η) ^ (1 + e.β j i)) η := by
  have hfun : (fun y ↦ powerPtan e κ α δ y) =
      fun y ↦ κ / 2 * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (y ^ (1 + e.θ j) * (δ / y) ^ (1 + e.β j i)) := by
    ext y
    rw [powerPtan_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  have hsum : HasDerivAt
      (fun y ↦ ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (y ^ (1 + e.θ j) * (δ / y) ^ (1 + e.β j i)))
      (∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) *
          (((1 + e.θ j) - (1 + e.β j i)) * η ^ ((1 + e.θ j) - 1) *
            (δ / η) ^ (1 + e.β j i))) η := by
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_eta_rpow_div_snd hδ hη).const_mul (α j i * (3 * e.θ j - e.β j i))
  refine (hsum.const_mul (κ / 2)).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : (1 + e.θ j) - 1 = e.θ j := by ring
  have hsub : (1 + e.θ j) - (1 + e.β j i) = e.θ j - e.β j i := by ring
  rw [hexp, hsub]
  ring

/-- Equivalence `(2.1a) ↔ (2.6) ∧ (2.7)` under `(2.1b)`: compatibility with linear elasticity and
natural reference state holds iff `(2.1a)` holds (assuming `(2.1b)` for the forward direction). -/
theorem powerLaw_cond2_iff_linearCompatibility (e : PowerLawExponents) {κ ν : ℝ}
    (hκ : κ ≠ 0) (hν : 1 + ν ≠ 0) (α : (j : Fin e.m) → Fin (e.n j) → ℝ)
    (hiso : ∀ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0) :
    (∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j = 0 ∧
      ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j ^ 2 = 1 ∧
      ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i ^ 2 = 3 * (1 - ν) / (1 + ν)) ↔
      SatisfiesLinearCompatibility e κ ν α := by
  have hS12 :
      ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j * e.β j i =
      ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j ^ 2 := by
    have h0 : ∑ j : Fin e.m, e.θ j * ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0 := by
      simp [hiso]
    rw [← sub_eq_zero]
    have hneg : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j * e.β j i -
        ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j ^ 2 =
        -(∑ j : Fin e.m, e.θ j * ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg, h0, neg_zero]
  have hS0 :
      ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i =
      ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j := by
    have h0 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i) = 0 := by
      simp [hiso]
    rw [← sub_eq_zero]
    have hneg : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i -
        ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j =
        -(∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (e.θ j - e.β j i)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hneg, h0, neg_zero]
  have hprad_11 : powerPrad e κ α 1 1 =
      κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i := by
    simp [powerPrad_def]
  have hptan_11 : powerPtan e κ α 1 1 =
      κ / 2 * ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) := by
    simp [powerPtan_def]
  have hd_prad_x : deriv (fun x ↦ powerPrad e κ α x 1) 1 =
      κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) := by
    rw [(hasDerivAt_powerPrad_fst e κ α one_pos one_pos).deriv, powerAHat_def]
    simp only [div_one, Real.one_rpow, mul_one, one_mul, activeOuter_def]
    congr 1
    have hzero_out : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬(activeInner e j).Nonempty),
        ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.not_nonempty_iff_eq_empty] at hj
      have hi_not : i ∉ activeInner e j := by rw [hj]; exact Finset.notMem_empty i
      rw [mem_activeInner_iff, not_and, not_not] at hi_not
      by_cases hneg : e.β j i = -1
      · simp [hneg]
      · simp [hi_not hneg]
    have h_in : ∀ j : Fin e.m,
        ∑ i ∈ activeInner e j, α j i * e.β j i * (1 + e.β j i) =
        ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) := by
      intro j
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ e.β j i ≠ -1 ∧ e.β j i ≠ 0)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(e.β j i ≠ -1 ∧ e.β j i ≠ 0)),
          α j i * e.β j i * (1 + e.β j i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi
        by_cases hneg : e.β j i = -1
        · simp [hneg]
        · simp [hi hneg]
      rw [hz, add_zero]; rfl
    calc
      ∑ j ∈ Finset.univ.filter (fun j ↦ (activeInner e j).Nonempty),
          ∑ i ∈ activeInner e j, α j i * e.β j i * (1 + e.β j i)
        = ∑ j ∈ Finset.univ.filter (fun j ↦ (activeInner e j).Nonempty),
            ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) := by
            refine Finset.sum_congr rfl fun j _ ↦ h_in j
      _ = ∑ j ∈ Finset.univ.filter (fun j ↦ ¬(activeInner e j).Nonempty),
            ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ (activeInner e j).Nonempty),
            ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) := by rw [hzero_out, zero_add]
      _ = ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) := by
          rw [add_comm]
          exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin e.m))
            (fun j ↦ (activeInner e j).Nonempty)
            (fun j ↦ ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i))
  have hd_prad_y : deriv (fun y ↦ powerPrad e κ α 1 y) 1 =
      κ * ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i * (e.θ j - e.β j i) := by
    rw [(hasDerivAt_powerPrad_snd e κ α one_pos one_pos).deriv]
    simp
  have hd_ptan_x : deriv (fun x ↦ powerPtan e κ α x 1) 1 =
      κ / 2 * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (1 + e.β j i) := by
    rw [(hasDerivAt_powerPtan_fst e κ α one_pos one_pos).deriv]
    simp
  have hd_ptan_y : deriv (fun y ↦ powerPtan e κ α 1 y) 1 =
      κ / 2 * ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (e.θ j - e.β j i) := by
    rw [(hasDerivAt_powerPtan_snd e κ α one_pos one_pos).deriv]
    simp
  rw [satisfiesLinearCompatibility_def]
  set S₀ := ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j
  set S₁ := ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.θ j ^ 2
  set S₂ := ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i ^ 2
  have h1 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) =
      3 * S₀ - (∑ j, ∑ i, α j i * e.β j i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp_rw [S₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i * (1 + e.β j i) =
      (∑ j, ∑ i, α j i * e.β j i) + S₂ := by
    have hi : ∀ j i, α j i * e.β j i * (1 + e.β j i) = α j i * e.β j i + α j i * e.β j i ^ 2 :=
      fun j i ↦ by ring
    simp_rw [hi, Finset.sum_add_distrib]; rfl
  have h3 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * e.β j i * (e.θ j - e.β j i) =
      (∑ j, ∑ i, α j i * e.θ j * e.β j i) - S₂ := by
    have hi : ∀ j i, α j i * e.β j i * (e.θ j - e.β j i) =
        α j i * e.θ j * e.β j i - α j i * e.β j i ^ 2 := fun j i ↦ by ring
    simp_rw [hi, Finset.sum_sub_distrib]; rfl
  have h4 : ∑ j : Fin e.m, ∑ i : Fin (e.n j), α j i * (3 * e.θ j - e.β j i) * (1 + e.β j i) =
      3 * S₀ - (∑ j, ∑ i, α j i * e.β j i) + 3 * (∑ j, ∑ i, α j i * e.θ j * e.β j i) - S₂ := by
    have hi : ∀ j i, α j i * (3 * e.θ j - e.β j i) * (1 + e.β j i) =
        (3 * (α j i * e.θ j) - α j i * e.β j i) + 3 * (α j i * e.θ j * e.β j i) -
          α j i * e.β j i ^ 2 := fun j i ↦ by ring
    simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rfl
  have h5 : ∑ j : Fin e.m, ∑ i : Fin (e.n j),
        α j i * (3 * e.θ j - e.β j i) * (e.θ j - e.β j i) =
      3 * S₁ - 4 * (∑ j, ∑ i, α j i * e.θ j * e.β j i) + S₂ := by
    have hi : ∀ j i, α j i * (3 * e.θ j - e.β j i) * (e.θ j - e.β j i) =
        3 * (α j i * e.θ j ^ 2) - 4 * (α j i * e.θ j * e.β j i) + α j i * e.β j i ^ 2 :=
      fun j i ↦ by ring
    simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [hprad_11, hptan_11, hd_prad_x, hd_prad_y, hd_ptan_x, hd_ptan_y,
    h1, h2, h3, h4, h5, hS0, hS12]
  constructor
  · rintro ⟨hS0_eq, hS1_eq, hS2_eq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · try rw [hS0_eq]
      try rw [hS1_eq]
      try rw [hS2_eq]
      field_simp [hν]
      ring
  · rintro ⟨hp1, hp2, hpx, hpy, htx, hty⟩
    have hp1' := (mul_eq_zero.mp hp1).resolve_left hκ
    have hpx' := mul_left_cancel₀ hκ hpx
    have hty' := mul_left_cancel₀ (div_ne_zero hκ two_ne_zero) (by linarith [hty] :
      κ / 2 * (3 * S₁ - 4 * S₁ + S₂) = κ / 2 * (2 * ((1 - 2 * ν) / (1 + ν))))
    refine ⟨hp1', ?_, ?_⟩
    · have h1 : S₂ = 3 * (1 - ν) / (1 + ν) := by linarith
      rw [h1] at hty'
      have h2 : S₁ = 3 * (1 - ν) / (1 + ν) - 2 * ((1 - 2 * ν) / (1 + ν)) := by linarith
      rw [h2]; field_simp [hν]; ring
    · linarith

end Papers.arxiv_2104_11131
