module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Julian Sahasrabudhe,
   "Anti-concentration of random variables from zero-free regions", arXiv:2102.07699,
   https://arxiv.org/abs/2102.07699. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.GeneratingFunction
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Core Definitions for Anti-Concentration from Zero-Free Regions

This module defines the complex angular sectors, probability generating polynomials, logarithmic
potentials, symmetry and weak-positivity predicates, normalized cumulant coefficients, companion
harmonic differences, polar rectangles, planar Brownian displacements, truncated Mellin
transforms, upper-half-plane and sector Poisson kernels, and logarithmic root-factor kernels from
Michelen and Sahasrabudhe (`arXiv:2102.07699`, *Discrete Analysis* 2022:13).

## Main declarations

* `Papers.arxiv_2102_07699.sector` and `Papers.arxiv_2102_07699.symmSector` — closed angular
  sectors $\{z \in \mathbb{C} \setminus \{0\} : \arg(z) \in [\alpha, \beta]\}$ and
  $S(-\delta, \delta)$.
* `Papers.arxiv_2102_07699.IsSymmetricOnSet`, `Papers.arxiv_2102_07699.IsSymmetricOnSector`,
  `Papers.arxiv_2102_07699.IsWeaklyPositiveOnSet`,
  `Papers.arxiv_2102_07699.IsWeaklyPositiveOnSector`,
  `Papers.arxiv_2102_07699.IsRotationallyDecreasingOn`,
  `Papers.arxiv_2102_07699.IsRotationallyDecreasingOnSet`, and
  `Papers.arxiv_2102_07699.HasLogGrowthOnSector` — structural properties of real-valued
  potentials on complex sets and sectors.
* `Papers.arxiv_2102_07699.pgfPoly`, `Papers.arxiv_2102_07699.logPotential`, and
  `Papers.arxiv_2102_07699.normalizedCumulant` — the probability generating polynomial
  $f_X(z) = \sum_{k=0}^n \mathbb{P}(X = k) z^k$, its logarithmic potential
  $u_X(z) = \log \|f_X(z)\|$, and the normalized cumulant sequence
  $a_j(u) = \frac{1}{j!} \frac{d^j}{dt^j} u(e^t)\big|_{t=0}$.
* `Papers.arxiv_2102_07699.phiGamma` and `Papers.arxiv_2102_07699.truncatedMellin` — the
  angular difference $\varphi_\gamma(z) = u(z) - u(e^{i\gamma} z)$ and truncated Mellin transform
  $H_{M,\tau,u}(s)$.
* `Papers.arxiv_2102_07699.planarDisplacedBM`, `Papers.arxiv_2102_07699.polarRect`,
  `Papers.arxiv_2102_07699.upperHalfPlaneSet`, `Papers.arxiv_2102_07699.truncSector`,
  `Papers.arxiv_2102_07699.truncSectorArcs`, `Papers.arxiv_2102_07699.poissonUHPKernel`,
  `Papers.arxiv_2102_07699.poissonSectorKernel`, and
  `Papers.arxiv_2102_07699.poissonSectorUpperKernel` — planar Brownian motion started at
  $z \in \mathbb{C}$, polar rectangles, sector truncations, and Poisson kernels.
* `Papers.arxiv_2102_07699.mellinPeriodicCos`, `Papers.arxiv_2102_07699.logKernelRoot`,
  `Papers.arxiv_2102_07699.logKernelAngle`, `Papers.arxiv_2102_07699.polyA`, and
  `Papers.arxiv_2102_07699.polyB` — the $2\pi$-periodic Mellin cosine $\phi_s(\theta)$, the
  logarithmic root-factor kernels $L_{\zeta,\tau}(t)$ and $L_{\theta,\tau}(t)$, and their rational
  representation polynomials.

## Source correspondence

Formalizes the definitions in Section 2, Section 3, Section 4, Section 5, Section 6, Appendix A,
and Appendix B of Michelen and Sahasrabudhe, *Anti-concentration of random variables from
zero-free regions*, `arXiv:2102.07699` (*Discrete Analysis* 2022:13, `DOI: 10.19086/da.38590`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2102_07699

/-! ### Sectors and Structural Predicates on Potentials -/

/-- The closed angular sector $\{z \in \mathbb{C} \setminus \{0\} : \arg(z) \in [\alpha, \beta]\}$.
Excluding $0$ avoids Mathlib's totalized convention $\arg(0) = 0$. -/
def sector (α β : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ Complex.arg z ∈ Set.Icc α β}

theorem sector_def (α β : ℝ) :
    sector α β = {z : ℂ | z ≠ 0 ∧ Complex.arg z ∈ Set.Icc α β} := by
  rfl

@[simp]
theorem mem_sector_iff {α β : ℝ} {z : ℂ} :
    z ∈ sector α β ↔ z ≠ 0 ∧ α ≤ Complex.arg z ∧ Complex.arg z ≤ β := by
  simp [sector, Set.mem_Icc]

/-- The symmetric closed sector $S(\delta) = S(-\delta, \delta)$. -/
def symmSector (δ : ℝ) : Set ℂ :=
  sector (-δ) δ

theorem symmSector_def (δ : ℝ) : symmSector δ = sector (-δ) δ := by
  rfl

@[simp]
theorem mem_symmSector_iff {δ : ℝ} {z : ℂ} :
    z ∈ symmSector δ ↔ z ≠ 0 ∧ |Complex.arg z| ≤ δ := by
  simp [symmSector, abs_le]

/-- A real-valued function on $\mathbb{C}$ is conjugate-symmetric on a set $U \subseteq \mathbb{C}$
if $u(z) = u(\bar{z})$ whenever both $z$ and $\bar{z}$ belong to $U$. -/
def IsSymmetricOnSet (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z : ℂ, z ∈ U → starRingEnd ℂ z ∈ U → u z = u (starRingEnd ℂ z)

@[simp]
theorem isSymmetricOnSet_iff {u : ℂ → ℝ} {U : Set ℂ} :
    IsSymmetricOnSet u U ↔
      ∀ z : ℂ, z ∈ U → starRingEnd ℂ z ∈ U → u z = u (starRingEnd ℂ z) := by
  rfl

/-- Restriction of conjugate symmetry to a subset. -/
theorem IsSymmetricOnSet.mono {u : ℂ → ℝ} {U V : Set ℂ}
    (h : IsSymmetricOnSet u U) (hV : V ⊆ U) : IsSymmetricOnSet u V := by
  exact fun z hz hz' ↦ h z (hV hz) (hV hz')

/-- A real-valued function on $\mathbb{C}$ is symmetric on $S(\alpha, \beta)$ if
$u(z) = u(\bar{z})$ whenever both $z$ and $\bar{z}$ lie in $S(\alpha, \beta)$. -/
def IsSymmetricOnSector (u : ℂ → ℝ) (α β : ℝ) : Prop :=
  ∀ z : ℂ, z ∈ sector α β → starRingEnd ℂ z ∈ sector α β → u z = u (starRingEnd ℂ z)

theorem isSymmetricOnSector_iff {u : ℂ → ℝ} {α β : ℝ} :
    IsSymmetricOnSector u α β ↔
      ∀ z : ℂ, z ∈ sector α β → starRingEnd ℂ z ∈ sector α β → u z = u (starRingEnd ℂ z) := by
  rfl

theorem isSymmetricOnSector_iff_isSymmetricOnSet {u : ℂ → ℝ} {α β : ℝ} :
    IsSymmetricOnSector u α β ↔ IsSymmetricOnSet u (sector α β) := by
  rfl

/-- Restriction of sector symmetry to a sub-sector. -/
theorem IsSymmetricOnSector.mono {u : ℂ → ℝ} {α β α' β' : ℝ}
    (h : IsSymmetricOnSector u α β) (hα : α ≤ α') (hβ : β' ≤ β) :
    IsSymmetricOnSector u α' β' := by
  intro z hz hz'
  refine h z ?_ ?_
  · obtain ⟨h0, h1, h2⟩ := mem_sector_iff.mp hz
    exact mem_sector_iff.mpr ⟨h0, le_trans hα h1, le_trans h2 hβ⟩
  · obtain ⟨h0, h1, h2⟩ := mem_sector_iff.mp hz'
    exact mem_sector_iff.mpr ⟨h0, le_trans hα h1, le_trans h2 hβ⟩

/-- A real-valued function on $\mathbb{C}$ is weakly positive on $U \subseteq \mathbb{C}$ if
$u(\|z\|) \geq u(z)$ for all $z \in U$. -/
def IsWeaklyPositiveOnSet (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z : ℂ, z ∈ U → u z ≤ u (‖z‖ : ℂ)

@[simp]
theorem isWeaklyPositiveOnSet_iff {u : ℂ → ℝ} {U : Set ℂ} :
    IsWeaklyPositiveOnSet u U ↔ ∀ z : ℂ, z ∈ U → u z ≤ u (‖z‖ : ℂ) := by
  rfl

/-- Restriction of weak positivity to a subset. -/
theorem IsWeaklyPositiveOnSet.mono {u : ℂ → ℝ} {U V : Set ℂ}
    (h : IsWeaklyPositiveOnSet u U) (hV : V ⊆ U) : IsWeaklyPositiveOnSet u V := by
  exact fun z hz ↦ h z (hV hz)

/-- A real-valued function on $\mathbb{C}$ is weakly positive on $S(\alpha, \beta)$ if
$u(\|z\|) \geq u(z)$ for all $z \in S(\alpha, \beta)$. -/
def IsWeaklyPositiveOnSector (u : ℂ → ℝ) (α β : ℝ) : Prop :=
  ∀ z : ℂ, z ∈ sector α β → u z ≤ u (‖z‖ : ℂ)

theorem isWeaklyPositiveOnSector_iff {u : ℂ → ℝ} {α β : ℝ} :
    IsWeaklyPositiveOnSector u α β ↔ ∀ z : ℂ, z ∈ sector α β → u z ≤ u (‖z‖ : ℂ) := by
  rfl

theorem isWeaklyPositiveOnSector_iff_isWeaklyPositiveOnSet {u : ℂ → ℝ} {α β : ℝ} :
    IsWeaklyPositiveOnSector u α β ↔ IsWeaklyPositiveOnSet u (sector α β) := by
  rfl

/-- Restriction of weak positivity to a sub-sector. -/
theorem IsWeaklyPositiveOnSector.mono {u : ℂ → ℝ} {α β α' β' : ℝ}
    (h : IsWeaklyPositiveOnSector u α β) (hα : α ≤ α') (hβ : β' ≤ β) :
    IsWeaklyPositiveOnSector u α' β' := by
  intro z hz
  obtain ⟨h0, h1, h2⟩ := mem_sector_iff.mp hz
  exact h z (mem_sector_iff.mpr ⟨h0, le_trans hα h1, le_trans h2 hβ⟩)

/-- A real-valued function on $\mathbb{C}$ is rotationally decreasing on $[0, \delta]$ if
$\theta \mapsto u(\rho e^{i\theta})$ is antitone on $[0, \delta]$ for every $\rho > 0$. -/
def IsRotationallyDecreasingOn (u : ℂ → ℝ) (δ : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    AntitoneOn (fun θ : ℝ ↦ u ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Set.Icc 0 δ)

theorem isRotationallyDecreasingOn_iff {u : ℂ → ℝ} {δ : ℝ} :
    IsRotationallyDecreasingOn u δ ↔
      ∀ ρ : ℝ, 0 < ρ →
        AntitoneOn (fun θ : ℝ ↦ u ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Set.Icc 0 δ) := by
  rfl

/-- Restriction of rotational monotonicity to a smaller angle interval $[0, \delta']$. -/
theorem IsRotationallyDecreasingOn.mono {u : ℂ → ℝ} {δ δ' : ℝ}
    (h : IsRotationallyDecreasingOn u δ) (hδ : δ' ≤ δ) :
    IsRotationallyDecreasingOn u δ' := by
  exact fun ρ hρ0 ↦ (h ρ hρ0).mono (Set.Icc_subset_Icc_right hδ)

/-- A real-valued function on $\mathbb{C}$ is rotationally decreasing on a set $U \subseteq
\mathbb{C}$ if for every radius $\rho > 0$, $\theta \mapsto u(\rho e^{i\theta})$ is antitone on
$\{\theta \in [0, \pi] : \rho e^{i\theta} \in U\}$. -/
def IsRotationallyDecreasingOnSet (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    AntitoneOn (fun θ : ℝ ↦ u ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ U}

theorem isRotationallyDecreasingOnSet_iff {u : ℂ → ℝ} {U : Set ℂ} :
    IsRotationallyDecreasingOnSet u U ↔
      ∀ ρ : ℝ, 0 < ρ →
        AntitoneOn (fun θ : ℝ ↦ u ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
          {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ U} := by
  rfl

/-- Restriction of setwise rotational monotonicity to a subset. -/
theorem IsRotationallyDecreasingOnSet.mono {u : ℂ → ℝ} {U V : Set ℂ}
    (h : IsRotationallyDecreasingOnSet u U) (hV : V ⊆ U) :
    IsRotationallyDecreasingOnSet u V := by
  exact fun ρ hρ0 ↦ (h ρ hρ0).mono fun _ hθ ↦ ⟨hθ.1, hV hθ.2⟩

/-- A real-valued function on $\mathbb{C}$ has logarithmic growth on $S(\alpha, \beta)$ if
$|u(z)| = O(\log \|z\|)$ as $\|z\| \to \infty$ and $|u(z)| = O(\log \|z\|^{-1})$ as
$\|z\| \to 0$ within $S(\alpha, \beta)$. -/
def HasLogGrowthOnSector (u : ℂ → ℝ) (α β : ℝ) : Prop :=
  (∃ C R₀ : ℝ, 0 < C ∧ 1 < R₀ ∧
    ∀ z : ℂ, z ∈ sector α β → R₀ ≤ ‖z‖ → |u z| ≤ C * Real.log ‖z‖) ∧
  (∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ z : ℂ, z ∈ sector α β → ‖z‖ ≤ r₀ → |u z| ≤ C * Real.log (‖z‖⁻¹))

theorem hasLogGrowthOnSector_def (u : ℂ → ℝ) (α β : ℝ) :
    HasLogGrowthOnSector u α β ↔
      (∃ C R₀ : ℝ, 0 < C ∧ 1 < R₀ ∧
        ∀ z : ℂ, z ∈ sector α β → R₀ ≤ ‖z‖ → |u z| ≤ C * Real.log ‖z‖) ∧
      (∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
        ∀ z : ℂ, z ∈ sector α β → ‖z‖ ≤ r₀ → |u z| ≤ C * Real.log (‖z‖⁻¹)) := by
  rfl

/-- Restriction of logarithmic sector growth to a sub-sector. -/
theorem HasLogGrowthOnSector.mono {u : ℂ → ℝ} {α β α' β' : ℝ}
    (h : HasLogGrowthOnSector u α β) (hα : α ≤ α') (hβ : β' ≤ β) :
    HasLogGrowthOnSector u α' β' := by
  obtain ⟨⟨C₁, R₀, hC₁, hR₀, hhi⟩, ⟨C₂, r₀, hC₂, hr₀, hr₀1, hlo⟩⟩ := h
  refine ⟨⟨C₁, R₀, hC₁, hR₀, fun z hz hR ↦ ?_⟩, ⟨C₂, r₀, hC₂, hr₀, hr₀1, fun z hz hr ↦ ?_⟩⟩
  · obtain ⟨h0, h1, h2⟩ := mem_sector_iff.mp hz
    exact hhi z (mem_sector_iff.mpr ⟨h0, le_trans hα h1, le_trans h2 hβ⟩) hR
  · obtain ⟨h0, h1, h2⟩ := mem_sector_iff.mp hz
    exact hlo z (mem_sector_iff.mpr ⟨h0, le_trans hα h1, le_trans h2 hβ⟩) hr

/-! ### Generating Polynomial, Logarithmic Potential, and Normalized Cumulants -/

/-- The probability generating polynomial $f_X(z) = \sum_{k=0}^n \mathbb{P}(X = k) z^k$ of a
natural-number-valued random variable $X$ truncated at degree $n$. -/
def pgfPoly {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (μ.real {ω : Ω | X ω = k})

theorem pgfPoly_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ) :
    pgfPoly X μ n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (μ.real {ω : Ω | X ω = k}) := by
  rfl

@[simp]
theorem coeff_pgfPoly_of_le {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω)
    {n k : ℕ} (hk : k ≤ n) :
    (pgfPoly X μ n).coeff k = μ.real {ω : Ω | X ω = k} := by
  simp [pgfPoly, Finsupp.single_apply, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

@[simp]
theorem coeff_pgfPoly_of_gt {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω)
    {n k : ℕ} (hk : n < k) :
    (pgfPoly X μ n).coeff k = 0 := by
  simp [pgfPoly, Finsupp.single_apply, show ¬ k < n + 1 by omega]

/-- The logarithmic potential $u_X(z) = \log \|f_X(z)\|$ of a random variable $X$ supported on
$\{0, \ldots, n\}$. -/
def logPotential {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ)
    (z : ℂ) : ℝ :=
  Real.log ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖

theorem logPotential_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℕ) (μ : Measure Ω) (n : ℕ)
    (z : ℂ) :
    logPotential X μ n z =
      Real.log ‖Polynomial.eval z ((pgfPoly X μ n).map (algebraMap ℝ ℂ))‖ := by
  rfl

/-- The $j$-th normalized cumulant $a_j(u) = \frac{1}{j!} \frac{d^j}{dt^j} u(e^t)\big|_{t=0}$
associated to a real-valued function $u : \mathbb{C} \to \mathbb{R}$ near $1 \in \mathbb{C}$. -/
def normalizedCumulant (u : ℂ → ℝ) (j : ℕ) : ℝ :=
  iteratedDeriv j (fun t : ℝ ↦ u (Real.exp t : ℂ)) 0 / (j.factorial : ℝ)

theorem normalizedCumulant_def (u : ℂ → ℝ) (j : ℕ) :
    normalizedCumulant u j =
      iteratedDeriv j (fun t : ℝ ↦ u (Real.exp t : ℂ)) 0 / (j.factorial : ℝ) := by
  rfl

/-! ### Planar Brownian Displacement, Domains, and Poisson / Mellin Kernels -/

/-- Planar Brownian motion in $\mathbb{C}$ started at $z \in \mathbb{C}$ driven by two independent
one-dimensional Brownian motions $W_0, W_1$. -/
def planarDisplacedBM {Ω : Type*} (z : ℂ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  z + (W 0 t ω : ℂ) + Complex.I * (W 1 t ω : ℂ)

theorem planarDisplacedBM_def {Ω : Type*} (z : ℂ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) :
    planarDisplacedBM z W = fun t ω ↦ z + (W 0 t ω : ℂ) + Complex.I * (W 1 t ω : ℂ) := by
  rfl

@[simp]
theorem planarDisplacedBM_apply {Ω : Type*} (z : ℂ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    planarDisplacedBM z W t ω = z + (W 0 t ω : ℂ) + Complex.I * (W 1 t ω : ℂ) := by
  rfl

/-- The closed polar rectangle
$R(\delta, \gamma) = \{\rho e^{i\theta} : \rho \in [e^{-\delta}, e^\delta],\ \theta \in
[-\gamma/2, (\delta - \gamma)/2]\}$. -/
def polarRect (δ γ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ ρ ∈ Set.Icc (Real.exp (-δ)) (Real.exp δ),
    ∃ θ ∈ Set.Icc (-γ / 2) ((δ - γ) / 2),
      z = (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))}

theorem polarRect_def (δ γ : ℝ) :
    polarRect δ γ =
      {z : ℂ | ∃ ρ ∈ Set.Icc (Real.exp (-δ)) (Real.exp δ),
        ∃ θ ∈ Set.Icc (-γ / 2) ((δ - γ) / 2),
          z = (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))} := by
  rfl

@[simp]
theorem mem_polarRect_iff {δ γ : ℝ} {z : ℂ} :
    z ∈ polarRect δ γ ↔
      ∃ ρ ∈ Set.Icc (Real.exp (-δ)) (Real.exp δ),
        ∃ θ ∈ Set.Icc (-γ / 2) ((δ - γ) / 2),
          z = (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- The open upper half-plane $\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}(z) > 0\}$. -/
def upperHalfPlaneSet : Set ℂ :=
  {z : ℂ | 0 < z.im}

@[simp]
theorem mem_upperHalfPlaneSet_iff {z : ℂ} :
    z ∈ upperHalfPlaneSet ↔ 0 < z.im := by
  rfl

/-- The upper-half-plane Poisson kernel
$P_{\mathbb{H}, z}(s) = \frac{\mathrm{Im}(z)}{\pi \|z - s\|^2}$. -/
def poissonUHPKernel (z : ℂ) (s : ℝ) : ℝ :=
  z.im / (Real.pi * ‖z - (s : ℂ)‖ ^ 2)

theorem poissonUHPKernel_def (z : ℂ) (s : ℝ) :
    poissonUHPKernel z s = z.im / (Real.pi * ‖z - (s : ℂ)‖ ^ 2) := by
  rfl

/-- The radially truncated sector
$S_R(0, \delta) = \{z \in S(0, \delta) : R^{-1} \leq \|z\| \leq R\}$. -/
def truncSector (R δ : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ sector 0 δ ∧ R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R}

@[simp]
theorem mem_truncSector_iff {R δ : ℝ} {z : ℂ} :
    z ∈ truncSector R δ ↔ z ∈ sector 0 δ ∧ R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R := by
  rfl

/-- The circular-arc boundary portion
$S_R^*(0, \delta) = \{z \in \partial \mathrm{int}(S_R(0, \delta)) : \|z\| \in \{R, R^{-1}\}\}$. -/
def truncSectorArcs (R δ : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ frontier (interior (truncSector R δ)) ∧ (‖z‖ = R ∨ ‖z‖ = R⁻¹)}

@[simp]
theorem mem_truncSectorArcs_iff {R δ : ℝ} {z : ℂ} :
    z ∈ truncSectorArcs R δ ↔
      z ∈ frontier (interior (truncSector R δ)) ∧ (‖z‖ = R ∨ ‖z‖ = R⁻¹) := by
  rfl

/-- The angular difference companion function $\varphi_\gamma(z) = u(z) - u(e^{i\gamma} z)$. -/
def phiGamma (u : ℂ → ℝ) (γ : ℝ) (z : ℂ) : ℝ :=
  u z - u (Complex.exp (Complex.I * (γ : ℂ)) * z)

theorem phiGamma_def (u : ℂ → ℝ) (γ : ℝ) (z : ℂ) :
    phiGamma u γ z = u z - u (Complex.exp (Complex.I * (γ : ℂ)) * z) := by
  rfl

/-- The truncated Mellin transform
$H_{M,\tau,u}(s) = \int_{1/M}^M (u(t) - u(e^{i\tau} t)) t^{-(s+1)}\,dt$. -/
def truncatedMellin (u : ℂ → ℝ) (M τ s : ℝ) : ℝ :=
  ∫ t in Set.Ioc (1 / M) M,
    (u (t : ℂ) - u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ))) * t ^ (-(s + 1))

theorem truncatedMellin_def (u : ℂ → ℝ) (M τ s : ℝ) :
    truncatedMellin u M τ s =
      ∫ t in Set.Ioc (1 / M) M,
        (u (t : ℂ) - u (Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ))) * t ^ (-(s + 1)) := by
  rfl

/-- The sector Poisson kernel along the lower boundary ray $(0, \infty)$:
$P_{z,\tau}(t) = \frac{g t^{g-1} \mathrm{Im}(z^g)}{\pi \|z^g - t^g\|^2}$ with $g = \pi / \tau$. -/
def poissonSectorKernel (z : ℂ) (τ t : ℝ) : ℝ :=
  let g : ℝ := Real.pi / τ
  (g * t ^ (g - 1) * (z ^ (g : ℂ)).im) / (Real.pi * ‖z ^ (g : ℂ) - (t : ℂ) ^ (g : ℂ)‖ ^ 2)

theorem poissonSectorKernel_def (z : ℂ) (τ t : ℝ) :
    poissonSectorKernel z τ t =
      let g : ℝ := Real.pi / τ
      (g * t ^ (g - 1) * (z ^ (g : ℂ)).im) / (Real.pi * ‖z ^ (g : ℂ) - (t : ℂ) ^ (g : ℂ)‖ ^ 2) := by
  rfl

/-- The sector Poisson kernel along the upper boundary ray $e^{i\tau} (0, \infty)$:
$P_{z,\tau}(e^{i\tau} t) = \frac{g t^{g-1} \mathrm{Im}(z^g)}{\pi \|z^g + t^g\|^2}$ with
$g = \pi / \tau$. -/
def poissonSectorUpperKernel (z : ℂ) (τ t : ℝ) : ℝ :=
  let g : ℝ := Real.pi / τ
  (g * t ^ (g - 1) * (z ^ (g : ℂ)).im) / (Real.pi * ‖z ^ (g : ℂ) + (t : ℂ) ^ (g : ℂ)‖ ^ 2)

theorem poissonSectorUpperKernel_def (z : ℂ) (τ t : ℝ) :
    poissonSectorUpperKernel z τ t =
      let g : ℝ := Real.pi / τ
      (g * t ^ (g - 1) * (z ^ (g : ℂ)).im) / (Real.pi * ‖z ^ (g : ℂ) + (t : ℂ) ^ (g : ℂ)‖ ^ 2) := by
  rfl

/-- The $2\pi$-periodic Mellin cosine function $\phi_s(\theta) = \cos(s(\theta - \pi - 2\pi k))$
for $\theta \in [2\pi k, 2\pi(k+1)]$. -/
def mellinPeriodicCos (s θ : ℝ) : ℝ :=
  Real.cos (s * (θ - Real.pi - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)))

theorem mellinPeriodicCos_def (s θ : ℝ) :
    mellinPeriodicCos s θ =
      Real.cos (s * (θ - Real.pi - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ))) := by
  rfl

/-- The root-factor logarithmic kernel
$L_{\zeta,\tau}(t) = 2\log\|1 - t\zeta^{-1}\| - \log\|1 - e^{i\tau}t\zeta^{-1}\| -
\log\|1 - e^{-i\tau}t\zeta^{-1}\|$. -/
def logKernelRoot (ζ : ℂ) (τ t : ℝ) : ℝ :=
  2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖
    - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ) * ζ⁻¹‖
    - Real.log ‖(1 : ℂ) - Complex.exp (-Complex.I * (τ : ℂ)) * (t : ℂ) * ζ⁻¹‖

theorem logKernelRoot_def (ζ : ℂ) (τ t : ℝ) :
    logKernelRoot ζ τ t =
      2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖
        - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (τ : ℂ)) * (t : ℂ) * ζ⁻¹‖
        - Real.log ‖(1 : ℂ) - Complex.exp (-Complex.I * (τ : ℂ)) * (t : ℂ) * ζ⁻¹‖ := by
  rfl

/-- The angular logarithmic kernel
$L_{\theta,\tau}(t) = 2\log\|1 - e^{i\theta} t\| - \log\|1 - e^{i(\theta+\tau)} t\| -
\log\|1 - e^{i(-\theta+\tau)} t\|$. -/
def logKernelAngle (θ τ t : ℝ) : ℝ :=
  2 * Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖
    - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ + τ : ℝ) : ℂ)) * (t : ℂ)‖
    - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-θ + τ : ℝ) : ℂ)) * (t : ℂ)‖

theorem logKernelAngle_def (θ τ t : ℝ) :
    logKernelAngle θ τ t =
      2 * Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖
        - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((θ + τ : ℝ) : ℂ)) * (t : ℂ)‖
        - Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-θ + τ : ℝ) : ℂ)) * (t : ℂ)‖ := by
  rfl

/-- Numerator polynomial $A_{\theta,\tau}(t) = 4(1 - \cos\tau)\cos\theta \cdot t -
4\sin^2\tau \cdot t^2 + 4(1 - \cos\tau)\cos\theta \cdot t^3$ in the representation
$L_{\theta,\tau}(t) = \frac{1}{2}\log(1 - A_{\theta,\tau}(t)/B_{\theta,\tau}(t))$. -/
def polyA (θ τ t : ℝ) : ℝ :=
  4 * (1 - Real.cos τ) * Real.cos θ * t
    - 4 * (Real.sin τ) ^ 2 * t ^ 2
    + 4 * (1 - Real.cos τ) * Real.cos θ * t ^ 3

theorem polyA_def (θ τ t : ℝ) :
    polyA θ τ t =
      4 * (1 - Real.cos τ) * Real.cos θ * t
        - 4 * (Real.sin τ) ^ 2 * t ^ 2
        + 4 * (1 - Real.cos τ) * Real.cos θ * t ^ 3 := by
  rfl

/-- Denominator polynomial $B_{\theta,\tau}(t) = (1 - 2t\cos(\theta+\tau) + t^2)
(1 - 2t\cos(\theta-\tau) + t^2)$ in the rational representation of $L_{\theta,\tau}(t)$. -/
def polyB (θ τ t : ℝ) : ℝ :=
  (1 - 2 * t * Real.cos (θ + τ) + t ^ 2) * (1 - 2 * t * Real.cos (θ - τ) + t ^ 2)

theorem polyB_def (θ τ t : ℝ) :
    polyB θ τ t =
      (1 - 2 * t * Real.cos (θ + τ) + t ^ 2) * (1 - 2 * t * Real.cos (θ - τ) + t ^ 2) := by
  rfl

end Papers.arxiv_2102_07699
