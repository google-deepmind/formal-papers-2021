module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Core Definitions, Regularity, Similarity Variables, and Energy Functionals

Core analytical objects for the non-scaling-invariant semilinear heat equation
$$\partial_t u = \Delta u + |u|^{p-1} u \log^a(2 + u^2)$$
on $\mathbb{R}^N \times [0, T)$ from Hamza–Zaag (`arXiv:2102.00768v2`):

- Focusing logarithmic nonlinearity $f$, primitive $F$, asymptotic corrections $F_1, F_2$,
  explicit $C^1$ regularity of $f$, and local $\alpha$-Hölder continuity of $f'$;
- Similarity scaling factor $\phi(s)$, ODE blow-up rate $\psi_T(t)$, repaired leading constant
  $\kappa_a$, Gaussian weight $\rho(y)$, and Sobolev subcriticality predicates;
- Classical/mild finite-time blow-up solution predicate `IsSemilinearHeatBlowUpSol`, similarity
  transformation `similarityTransform`, and Type I / Type II blow-up classifications in `ℝ≥0∞`;
- Similarity-variable energy and Lyapunov functionals $E$, $J$, $H_m$, $N_m$, $\mathcal{E}_\psi$,
  $L_0$, and $L$.

## Main declarations

- **Nonlinearity and potentials**: `nonlinearity`, `potential`, `potentialFirstCorr`,
  `potentialSecondCorr`, `hasDerivAt_nonlinearity`, `deriv_nonlinearity`,
  `contDiff_one_nonlinearity`, `exists_lipschitzOnWith_nonlinearity`,
  `exists_holderOnWith_deriv_nonlinearity`.
- **Scaling, rates, and Gaussian weight**: `scalingPhi`, `odeRatePsi`, `odeKappa`, `odeKappa_pos`,
  `gaussianWeight`, `subcriticalExp`, `IsSubcritical`, `sobolevConj`, `IsBelowSobolevConj`,
  `scalingPhi_rpow`, `log_scalingPhi`, `scaling_nonlinearity_identity`,
  `scaling_abs_nonlinearity_identity`, `hasGradientAt_gaussianWeight`, `gradient_gaussianWeight`,
  `integrable_gaussianWeight`, `integral_gaussianWeight_eq`, `integral_gaussianWeight_pos`.
- **PDE, similarity variables, and Type I/II rates**: `IsSemilinearHeatBlowUpSol`,
  `similarityTransform`, `mul_similarityTransform_eq`, `eq_odeRatePsi_mul_similarityTransform`,
  `similarityTransform_add_right`, `IsTypeIBlowUp`, `IsTypeIIBlowUp`,
  `IsTypeIBlowUp.not_isTypeIIBlowUp`, `isTypeIBlowUp_iff_not_isTypeIIBlowUp`.
- **Energy and Lyapunov functionals**: `naturalEnergy`, `quadraticFunctional`, `perturbedEnergy`,
  `dampedFunctional`, `localEnergy`, `lyapunovBase`, `lyapunovFunctional`,
  `lyapunovBase_eq_naturalEnergy_add_quadraticFunctional`.

## Source correspondence

Formalizes Sections 1–3 (`\eqref{gen}`, `\eqref{deff}`, `\eqref{subc}`, `\eqref{equivv}`,
`\eqref{psi}`, `\eqref{BlowupIII}`, `\eqref{scaling}`, `\eqref{rho}`, `\eqref{defphi}`,
`\eqref{18jan1111}`, `\eqref{5jan1111}`, `\eqref{10dec2}`, `\eqref{defF}`, `\eqref{5jan1}`,
`\eqref{F0}`, `\eqref{defF2}`, `\eqref{defF123}`, `\eqref{id1}`, `\eqref{lyap1}`, `\eqref{Eloc}`,
`\eqref{def00}`) in `main.tex`.

## Formalization notes

- `\eqref{equivv}`: for $v_T'(t) = |v_T(t)|^{p-1} v_T(t) \log^a(2 + v_T(t)^2)$, since
  $\log(2 + v^2) \sim 2 \log v \sim \frac{2}{p - 1} (-\log(T - t))$, the leading asymptotic
  constant is $\kappa_a = \big(2^{-a} / (p - 1)^{1 - a}\big)^{1/(p - 1)}$ (`odeKappa`), rather
  than the printed factor with $2^a$ in the numerator.
-/

public section
noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

/-! ### Core definitions and unfolding lemmas -/

/-- Focusing logarithmic nonlinearity $f(u) = |u|^{p-1} u \log^a(2 + u^2)$ (`\eqref{deff}`). -/
def nonlinearity (p a u : ℝ) : ℝ := |u| ^ (p - 1) * u * (Real.log (2 + u ^ 2)) ^ a

/-- Potential (primitive) $F(u) = \int_0^u f(v)\,dv$ of `nonlinearity` (`\eqref{defF}`). -/
def potential (p a u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, nonlinearity p a v

/-- First logarithmic correction $F_1(u) = -\frac{2a}{(p+1)^2} |u|^{p+1} \log^{a-1}(2 + u^2)$
(`\eqref{defF2}`). -/
def potentialFirstCorr (p a u : ℝ) : ℝ :=
  -(2 * a / (p + 1) ^ 2) * |u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ (a - 1)

/-- Second-order remainder $F_2(u) = F(u) - \frac{u f(u)}{p+1} - F_1(u)$ (`\eqref{defF123}`). -/
def potentialSecondCorr (p a u : ℝ) : ℝ :=
  potential p a u - u * nonlinearity p a u / (p + 1) - potentialFirstCorr p a u

/-- Similarity scaling factor $\phi(s) = e^{s/(p-1)} s^{-a/(p-1)}$ (`\eqref{defphi}`). -/
def scalingPhi (p a s : ℝ) : ℝ := Real.exp (s / (p - 1)) * s ^ (-a / (p - 1))

/-- Explicit ODE blow-up rate $\psi_T(t) = (T - t)^{-1/(p-1)} (-\log(T - t))^{-a/(p-1)}$
(`\eqref{psi}`). -/
def odeRatePsi (p a T t : ℝ) : ℝ :=
  (T - t) ^ (-(1 / (p - 1))) * (-Real.log (T - t)) ^ (-(a / (p - 1)))

/-- Repaired leading ODE blow-up constant $\kappa_a = (2^{-a} / (p - 1)^{1 - a})^{1/(p-1)}$
for `\eqref{equivv}` (note the $2^{-a}$ factor arising from $\log(2 + v^2) \sim 2 \log v$, whereas
the printed formula in `main.tex` writes $2^a$). -/
def odeKappa (p a : ℝ) : ℝ := (2 ^ (-a) / (p - 1) ^ (1 - a)) ^ (1 / (p - 1))

/-- Gaussian similarity weight $\rho(y) = e^{-\|y\|^2 / 4}$ on $\mathbb{R}^N$ (`\eqref{rho}`). -/
def gaussianWeight {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : ℝ := Real.exp (-‖y‖ ^ 2 / 4)

/-- Critical Sobolev exponent $p_S(N) = \infty$ ($N \le 2$) or $(N + 2)/(N - 2)$ ($N \ge 3$)
(`\eqref{subc}`). -/
def subcriticalExp (N : ℕ) : WithTop ℝ :=
  if N ≤ 2 then ⊤ else (((N : ℝ) + 2) / ((N : ℝ) - 2) : ℝ)

/-- Subcriticality condition $1 < p$ and, when $N \ge 3$, $p < (N + 2)/(N - 2)$ (`\eqref{subc}`). -/
def IsSubcritical (N : ℕ) (p : ℝ) : Prop :=
  1 < p ∧ (3 ≤ N → p < ((N : ℝ) + 2) / ((N : ℝ) - 2))

/-- Sobolev conjugate $2^*(N) = \infty$ for $N \le 2$ and $2N/(N - 2)$ for $N \ge 3$. -/
def sobolevConj (N : ℕ) : WithTop ℝ :=
  if N ≤ 2 then ⊤ else (2 * (N : ℝ) / ((N : ℝ) - 2) : ℝ)

/-- Condition $2 \le r$ and, when $N \ge 3$, $r < 2N/(N - 2)$. -/
def IsBelowSobolevConj (N : ℕ) (r : ℝ) : Prop :=
  2 ≤ r ∧ (3 ≤ N → r < 2 * (N : ℝ) / ((N : ℝ) - 2))

theorem nonlinearity_def (p a u : ℝ) :
    nonlinearity p a u = |u| ^ (p - 1) * u * (Real.log (2 + u ^ 2)) ^ a := by rfl

theorem potential_def (p a u : ℝ) :
    potential p a u = ∫ v in (0 : ℝ)..u, nonlinearity p a v := by rfl

theorem potentialFirstCorr_def (p a u : ℝ) : potentialFirstCorr p a u =
    -(2 * a / (p + 1) ^ 2) * |u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ (a - 1) := by rfl

theorem potentialSecondCorr_def (p a u : ℝ) : potentialSecondCorr p a u =
    potential p a u - u * nonlinearity p a u / (p + 1) - potentialFirstCorr p a u := by rfl

theorem scalingPhi_def (p a s : ℝ) :
    scalingPhi p a s = Real.exp (s / (p - 1)) * s ^ (-a / (p - 1)) := by rfl

theorem odeRatePsi_def (p a T t : ℝ) : odeRatePsi p a T t =
    (T - t) ^ (-(1 / (p - 1))) * (-Real.log (T - t)) ^ (-(a / (p - 1))) := by rfl

theorem odeKappa_def (p a : ℝ) :
    odeKappa p a = (2 ^ (-a) / (p - 1) ^ (1 - a)) ^ (1 / (p - 1)) := by rfl

/-- Positivity of the repaired ODE blow-up constant $\kappa_a$ for $p > 1$. -/
theorem odeKappa_pos {p : ℝ} (hp : 1 < p) (a : ℝ) : 0 < odeKappa p a := by
  rw [odeKappa_def]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  positivity

theorem gaussianWeight_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    gaussianWeight y = Real.exp (-‖y‖ ^ 2 / 4) := by rfl

theorem subcriticalExp_def (N : ℕ) : subcriticalExp N =
    if N ≤ 2 then (⊤ : WithTop ℝ) else (((N : ℝ) + 2) / ((N : ℝ) - 2) : ℝ) := by rfl

@[simp, grind =]
theorem isSubcritical_iff (N : ℕ) (p : ℝ) :
    IsSubcritical N p ↔ 1 < p ∧ (3 ≤ N → p < ((N : ℝ) + 2) / ((N : ℝ) - 2)) := by rfl

/-- Characterization of `IsSubcritical` via `subcriticalExp`. -/
theorem isSubcritical_iff_lt_subcriticalExp (N : ℕ) (p : ℝ) :
    IsSubcritical N p ↔ 1 < p ∧ (p : WithTop ℝ) < subcriticalExp N := by
  rw [isSubcritical_iff, subcriticalExp_def]
  split_ifs with hN
  · simp [show ¬ 3 ≤ N by omega]
  · simp [show 3 ≤ N by omega]

theorem sobolevConj_def (N : ℕ) : sobolevConj N =
    if N ≤ 2 then (⊤ : WithTop ℝ) else (2 * (N : ℝ) / ((N : ℝ) - 2) : ℝ) := by rfl

@[simp, grind =]
theorem isBelowSobolevConj_iff (N : ℕ) (r : ℝ) :
    IsBelowSobolevConj N r ↔ 2 ≤ r ∧ (3 ≤ N → r < 2 * (N : ℝ) / ((N : ℝ) - 2)) := by rfl

/-- Characterization of `IsBelowSobolevConj` via `sobolevConj`. -/
theorem isBelowSobolevConj_iff_lt_sobolevConj (N : ℕ) (r : ℝ) :
    IsBelowSobolevConj N r ↔ 2 ≤ r ∧ (r : WithTop ℝ) < sobolevConj N := by
  rw [isBelowSobolevConj_iff, sobolevConj_def]
  split_ifs with hN
  · simp [show ¬ 3 ≤ N by omega]
  · simp [show 3 ≤ N by omega]

/-- If $p$ is Sobolev subcritical in dimension $N$, then $p + 1 \in [2, 2^*(N))$. -/
theorem IsSubcritical.isBelowSobolevConj_add_one {N : ℕ} {p : ℝ} (h : IsSubcritical N p) :
    IsBelowSobolevConj N (p + 1) := by
  rw [isSubcritical_iff] at h
  rw [isBelowSobolevConj_iff]
  refine ⟨by linarith [h.1], fun hN ↦ ?_⟩
  have hNm : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hadd : ((N : ℝ) + 2) / ((N : ℝ) - 2) + 1 = 2 * (N : ℝ) / ((N : ℝ) - 2) := by
    field_simp [hNm.ne']; ring
  linarith [h.2 hN]

/-! ### Nonlinearity/potential calculus, $C^1$ and local Hölder regularity -/

private lemma log_two_add_sq_pos (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma contDiff_log_two_add_sq_rpow (c : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ ↦ (Real.log (2 + v ^ 2)) ^ c) := by
  have hpoly : ContDiff ℝ ∞ (fun v : ℝ ↦ 2 + v ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have hlog : ContDiff ℝ ∞ (fun v : ℝ ↦ Real.log (2 + v ^ 2)) :=
    hpoly.log fun v ↦ (by nlinarith [sq_nonneg v] : 0 < 2 + v ^ 2).ne'
  exact hlog.rpow_const_of_ne fun v ↦ (log_two_add_sq_pos v).ne'

private lemma continuous_log_two_add_sq_rpow (c : ℝ) :
    Continuous (fun v : ℝ ↦ (Real.log (2 + v ^ 2)) ^ c) :=
  (contDiff_log_two_add_sq_rpow c).continuous

@[simp]
theorem nonlinearity_zero (p a : ℝ) : nonlinearity p a 0 = 0 := by simp [nonlinearity]

@[simp]
theorem nonlinearity_neg (p a u : ℝ) : nonlinearity p a (-u) = -nonlinearity p a u := by
  simp only [nonlinearity, abs_neg, neg_sq]; ring

/-- Algebraic identity $u f(u) = |u|^{p+1} \log^a(2 + u^2)$ for $p > 1$. -/
theorem mul_nonlinearity_eq {p : ℝ} (hp : 1 < p) (a u : ℝ) :
    u * nonlinearity p a u = |u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ a := by
  by_cases hu : u = 0
  · subst hu; simp [nonlinearity, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · calc u * nonlinearity p a u
        = |u| ^ (p - 1) * |u| ^ (2 : ℝ) * (Real.log (2 + u ^ 2)) ^ a := by
          simp only [nonlinearity, Real.rpow_two, sq_abs]; ring
      _ = |u| ^ (p + 1) * (Real.log (2 + u ^ 2)) ^ a := by
          rw [← Real.rpow_add (abs_pos.mpr hu)]; ring_nf

/-- Focusing sign property $u f(u) \ge 0$ for all $p, a, u \in \mathbb{R}$. -/
theorem mul_nonlinearity_nonneg (p a u : ℝ) : 0 ≤ u * nonlinearity p a u := by
  rw [show u * nonlinearity p a u = |u| ^ (p - 1) * u ^ 2 * (Real.log (2 + u ^ 2)) ^ a by
    simp only [nonlinearity]; ring]
  have := (log_two_add_sq_pos u).le; positivity

/-- Absolute value identity $|f(u)| = |u|^p \log^a(2 + u^2)$ for $p > 1$. -/
theorem abs_nonlinearity_eq {p : ℝ} (hp : 1 < p) (a u : ℝ) :
    |nonlinearity p a u| = |u| ^ p * (Real.log (2 + u ^ 2)) ^ a := by
  by_cases hu : u = 0
  · subst hu; simp [nonlinearity, Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [nonlinearity, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
      abs_of_nonneg (Real.rpow_nonneg (log_two_add_sq_pos u).le _),
      show |u| ^ (p - 1) * |u| = |u| ^ p by
        calc |u| ^ (p - 1) * |u| = |u| ^ (p - 1) * |u| ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = |u| ^ p := by rw [← Real.rpow_add (abs_pos.mpr hu)]; ring_nf]

/-- Continuity of `nonlinearity p a` on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_nonlinearity {p : ℝ} (hp : 1 < p) (a : ℝ) : Continuous (nonlinearity p a) :=
  ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id).mul
    (continuous_log_two_add_sq_rpow a)

private lemma hasDerivAt_abs_rpow_mul_self {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ |v| ^ (p - 1) * v) (p * |u| ^ (p - 1)) u := by
  have hpos : ∀ w : ℝ, 0 < w → HasDerivAt (fun v : ℝ ↦ |v| ^ (p - 1) * v) (p * |w| ^ (p - 1)) w :=
    fun w hw ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ v ^ p) (p * w ^ (p - 1)) w := by
        simpa using (hasDerivAt_id w).rpow_const (p := p) (Or.inl hw.ne')
      rw [abs_of_pos hw]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hw] with v hv
      rw [abs_of_pos hv, ← Real.rpow_add_one hv.ne', sub_add_cancel]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hneg := (hpos (-u) (neg_pos.mpr hu)).comp u (hasDerivAt_id u).neg
    have h2 := hneg.neg
    rw [abs_neg] at h2
    refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
    change |v| ^ (p - 1) * v = -(|(-v)| ^ (p - 1) * (-v))
    rw [abs_neg]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hzero : p * |(0 : ℝ)| ^ (p - 1) = |(0 : ℝ)| ^ (p - 1) := by
      simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    rw [hzero]
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_iff, mem_singleton_iff] at ht
    simp [smul_eq_mul, inv_mul_eq_div, mul_div_cancel_right₀ _ ht]
  · exact hpos u hu

/-- Pointwise derivative of `nonlinearity p a` at every $u \in \mathbb{R}$ for $p > 1$. -/
theorem hasDerivAt_nonlinearity {p : ℝ} (hp : 1 < p) (a u : ℝ) :
    HasDerivAt (nonlinearity p a)
      (p * |u| ^ (p - 1) * (Real.log (2 + u ^ 2)) ^ a +
        2 * a * |u| ^ (p - 1) * u ^ 2 * (2 + u ^ 2)⁻¹ * (Real.log (2 + u ^ 2)) ^ (a - 1)) u := by
  have h2u : (2 + u ^ 2 : ℝ) ≠ 0 := (by nlinarith [sq_nonneg u] : 0 < 2 + u ^ 2).ne'
  have hlog : Real.log (2 + u ^ 2) ≠ 0 := (log_two_add_sq_pos u).ne'
  have hg := hasDerivAt_abs_rpow_mul_self hp u
  have hh : HasDerivAt (fun v : ℝ ↦ (Real.log (2 + v ^ 2)) ^ a)
      (a * (Real.log (2 + u ^ 2)) ^ (a - 1) * (2 * u * (2 + u ^ 2)⁻¹)) u := by
    have hpoly : HasDerivAt (fun v : ℝ ↦ 2 + v ^ 2) (2 * u) u := by
      convert (hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_pow 2 u) using 1; ring
    convert (hpoly.log h2u).rpow_const (p := a) (Or.inl hlog) using 1
    rw [div_eq_mul_inv]; ring
  have hprod : HasDerivAt (fun v : ℝ ↦ (|v| ^ (p - 1) * v) * (Real.log (2 + v ^ 2)) ^ a)
      (p * |u| ^ (p - 1) * (Real.log (2 + u ^ 2)) ^ a +
        (|u| ^ (p - 1) * u) * (a * (Real.log (2 + u ^ 2)) ^ (a - 1) * (2 * u * (2 + u ^ 2)⁻¹))) u :=
    hg.mul hh
  exact hprod.congr_deriv (by ring)

/-- Explicit formula for `deriv (nonlinearity p a)` on $\mathbb{R}$ when $p > 1$. -/
theorem deriv_nonlinearity {p : ℝ} (hp : 1 < p) (a u : ℝ) :
    deriv (nonlinearity p a) u =
      p * |u| ^ (p - 1) * (Real.log (2 + u ^ 2)) ^ a +
        2 * a * |u| ^ (p - 1) * u ^ 2 * (2 + u ^ 2)⁻¹ * (Real.log (2 + u ^ 2)) ^ (a - 1) :=
  (hasDerivAt_nonlinearity hp a u).deriv

/-- For $p > 1$ and $a \in \mathbb{R}$, `nonlinearity p a` is of class $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_nonlinearity {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ContDiff ℝ 1 (nonlinearity p a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_nonlinearity hp a u).differentiableAt, ?_⟩
  have h_eq : deriv (nonlinearity p a) = fun u ↦
      p * |u| ^ (p - 1) * (Real.log (2 + u ^ 2)) ^ a +
        2 * a * |u| ^ (p - 1) * u ^ 2 * (2 + u ^ 2)⁻¹ * (Real.log (2 + u ^ 2)) ^ (a - 1) :=
    funext (deriv_nonlinearity hp a)
  rw [h_eq]
  have hpow : Continuous (fun u : ℝ ↦ |u| ^ (p - 1)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hinv : Continuous (fun u : ℝ ↦ (2 + u ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀
      fun u ↦ (by nlinarith [sq_nonneg u] : 0 < 2 + u ^ 2).ne'
  exact ((continuous_const.mul hpow).mul (continuous_log_two_add_sq_rpow a)).add
    ((((continuous_const.mul hpow).mul (continuous_pow 2)).mul hinv).mul
      (continuous_log_two_add_sq_rpow (a - 1)))

/-- Local Lipschitz continuity of `nonlinearity p a` on every bounded symmetric interval
`Icc (-M) M` for $p > 1$. -/
theorem exists_lipschitzOnWith_nonlinearity {p : ℝ} (hp : 1 < p) (a M : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (nonlinearity p a) (Icc (-M) M) :=
  (contDiff_one_nonlinearity hp a).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-M) M) isCompact_Icc

private lemma exists_holderOnWith_abs_rpow {q : ℝ} (hq : 0 < q) {α : ℝ≥0}
    (hαq : (α : ℝ) ≤ q) (hα1 : α ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun u : ℝ ↦ |u| ^ q) (Icc (-M) M) := by
  rcases le_or_gt q 1 with hq1 | hq1
  · let qnn : ℝ≥0 := ⟨q, hq.le⟩
    have h1 : HolderOnWith 1 qnn (fun u : ℝ ↦ |u| ^ q) (Icc (-M) M) := by
      have hglob := TauCeti.holderWith_norm_rpow (E := ℝ) (α := qnn) (by exact_mod_cast hq1)
      refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
      have hd := hglob.dist_le x y
      simpa only [Real.norm_eq_abs, show (qnn : ℝ) = q from rfl] using hd
    let D : ℝ≥0 := ⟨2 * M, by positivity⟩
    have hdiam : ∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M, edist x y ≤ (D : ℝ≥0∞) :=
      fun x hx y hy ↦ by
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal]
        have hD : (D : ℝ) = 2 * M := rfl
        rw [hD]
        exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hx.1, hy.2],
          by linarith [hx.2, hy.1]⟩)
    exact ⟨_, h1.of_le hdiam (by exact_mod_cast hαq)⟩
  · let L : ℝ≥0 := ⟨q * (M + 1) ^ (q - 1), by positivity⟩
    have hlip : LipschitzOnWith L (fun u : ℝ ↦ |u| ^ q) (Icc (-M) M) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      have hnonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M → b ^ q - a ^ q ≤ L * (b - a) := by
        intro a b ha hab hbM
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc a b) :=
          continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le
        have hder : ∀ t ∈ Ioo a b, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
          fun t ht ↦ by
            simpa using (hasDerivAt_id t).rpow_const (p := q) (Or.inl (lt_of_le_of_lt ha ht.1).ne')
        obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ q)
          (fun t ↦ q * t ^ (q - 1)) hlt hcont fun t ht ↦ hder t ht
        have hcL : q * c ^ (q - 1) ≤ L := by
          dsimp only [L]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (lt_of_le_of_lt ha hc.1).le (by linarith [hc.2]) (by linarith)) hq.le
        have hslope := (div_eq_iff (sub_pos.mpr hlt).ne').mp hcmvt.symm
        nlinarith [sub_pos.mpr hlt]
      intro x hx y hy
      rw [Real.dist_eq, Real.dist_eq]
      have hxy : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
      rcases le_total |y| |x| with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg y) h hq.le))]
        exact (hnonneg |y| |x| (abs_nonneg y) h (abs_le.mpr hx)).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hxy) L.coe_nonneg)
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg x) h hq.le)), neg_sub]
        rw [abs_sub_comm] at hxy
        exact (hnonneg |x| |y| (abs_nonneg x) h (abs_le.mpr hy)).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hxy) L.coe_nonneg)
    let B : ℝ≥0 := ⟨(M + 1) ^ q, by positivity⟩
    have hbd : ∀ x ∈ Icc (-M) M, ‖|x| ^ q‖ ≤ B := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
      exact Real.rpow_le_rpow (abs_nonneg x) (by linarith [abs_le.mpr hx]) hq.le
    exact ⟨_, hlip.holderOnWith_of_norm_le hbd hα1⟩

/-- Local $\alpha$-Hölder continuity of `deriv (nonlinearity p a)` on `Icc (-M) M` for every
$M \ge 0$ when $p > 1$, with $\alpha = \min((p - 1)/2, 1/2) \in (0, 1)$ depending only on $p$. -/
theorem exists_holderOnWith_deriv_nonlinearity {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      ∀ M ≥ (0 : ℝ), ∃ C : ℝ≥0,
        HolderOnWith C α (deriv (nonlinearity p a)) (Icc (-M) M) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  let α : ℝ≥0 := ⟨min ((p - 1) / 2) (1 / 2), le_min (by positivity) (by norm_num)⟩
  have hα0 : 0 < α := by
    rw [← NNReal.coe_pos]; exact lt_min (half_pos hpm) (by norm_num)
  have hα1 : α < 1 := by
    rw [← NNReal.coe_lt_coe]; exact (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨α, hα0, hα1, fun M hM ↦ ?_⟩
  obtain ⟨Kf, hHf⟩ := exists_holderOnWith_abs_rpow hpm
    ((min_le_left _ _).trans (by linarith)) hα1.le hM
  let g : ℝ → ℝ := fun u ↦ p * (Real.log (2 + u ^ 2)) ^ a +
    2 * a * u ^ 2 * (2 + u ^ 2)⁻¹ * (Real.log (2 + u ^ 2)) ^ (a - 1)
  have hg_cd : ContDiff ℝ 1 g := by
    have hinv : ContDiff ℝ ∞ (fun u : ℝ ↦ (2 + u ^ 2)⁻¹) :=
      (contDiff_const.add (contDiff_id.pow 2)).inv
        fun u ↦ (by nlinarith [sq_nonneg u] : 0 < 2 + u ^ 2).ne'
    exact ((contDiff_const.mul (contDiff_log_two_add_sq_rpow a)).add
      (((contDiff_const.mul (contDiff_id.pow 2)).mul hinv).mul
        (contDiff_log_two_add_sq_rpow (a - 1)))).of_le (by simp)
  obtain ⟨Lg, hLg⟩ := hg_cd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-M) M) isCompact_Icc
  obtain ⟨Mg_raw, hMg_raw⟩ :=
    (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg_cd.continuous.continuousOn
  have hMg : ∀ x ∈ Icc (-M) M, ‖g x‖ ≤ Mg_raw.toNNReal :=
    fun x hx ↦ (hMg_raw x hx).trans (Real.le_coe_toNNReal Mg_raw)
  have hHg := hLg.holderOnWith_of_norm_le hMg hα1.le
  let Mf : ℝ≥0 := ⟨(M + 1) ^ (p - 1), by positivity⟩
  have hMf : ∀ x ∈ Icc (-M) M, ‖|x| ^ (p - 1)‖ ≤ Mf := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    exact Real.rpow_le_rpow (abs_nonneg x) (by linarith [abs_le.mpr hx]) hpm.le
  have hprod := (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂ hHf hHg hMf hMg
  have heq : deriv (nonlinearity p a) =
      fun x ↦ (ContinuousLinearMap.mul ℝ ℝ) (|x| ^ (p - 1)) (g x) := by
    ext u
    simp only [ContinuousLinearMap.mul_apply', g, deriv_nonlinearity hp a u]
    ring
  exact ⟨_, heq ▸ hprod⟩

/-- Derivative of `potential p a` is `nonlinearity p a` for $p > 1$. -/
theorem hasDerivAt_potential {p : ℝ} (hp : 1 < p) (a u : ℝ) :
    HasDerivAt (potential p a) (nonlinearity p a u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_nonlinearity hp a).intervalIntegrable 0 u)
    ((continuous_nonlinearity hp a).stronglyMeasurableAtFilter volume (𝓝 u))
    (continuous_nonlinearity hp a).continuousAt

@[simp]
theorem potential_zero (p a : ℝ) : potential p a 0 = 0 := by simp [potential]

@[simp]
theorem potential_neg (p a u : ℝ) : potential p a (-u) = potential p a u := by
  unfold potential
  have h := intervalIntegral.integral_comp_neg (f := nonlinearity p a) (a := (0 : ℝ)) (b := u)
  simp only [nonlinearity_neg, neg_zero, intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm 0 (-u)] at h; linarith

/-- Nonnegativity $F(u) \ge 0$ of `potential` for all $p, a, u \in \mathbb{R}$. -/
theorem potential_nonneg (p a u : ℝ) : 0 ≤ potential p a u := by
  suffices h : ∀ w : ℝ, 0 ≤ w → 0 ≤ potential p a w by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · rw [← potential_neg]; exact h (-u) (neg_nonneg.mpr hu)
  refine fun w hw ↦ intervalIntegral.integral_nonneg hw fun v hv ↦ ?_
  unfold nonlinearity; have := (log_two_add_sq_pos v).le; have := hv.1; positivity

/-- Continuity of `potential p a` on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_potential {p : ℝ} (hp : 1 < p) (a : ℝ) : Continuous (potential p a) :=
  Differentiable.continuous fun u ↦ (hasDerivAt_potential hp a u).differentiableAt

@[simp]
theorem potentialFirstCorr_zero {p : ℝ} (hp : 1 < p) (a : ℝ) :
    potentialFirstCorr p a 0 = 0 := by
  simp [potentialFirstCorr, Real.zero_rpow (by linarith : p + 1 ≠ 0)]

@[simp]
theorem potentialFirstCorr_neg (p a u : ℝ) :
    potentialFirstCorr p a (-u) = potentialFirstCorr p a u := by simp [potentialFirstCorr]

/-- Continuity of `potentialFirstCorr p a` on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_potentialFirstCorr {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Continuous (potentialFirstCorr p a) :=
  (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
    (continuous_log_two_add_sq_rpow (a - 1))

@[simp]
theorem potentialSecondCorr_zero {p : ℝ} (hp : 1 < p) (a : ℝ) :
    potentialSecondCorr p a 0 = 0 := by simp [potentialSecondCorr, potentialFirstCorr_zero hp]

@[simp]
theorem potentialSecondCorr_neg (p a u : ℝ) :
    potentialSecondCorr p a (-u) = potentialSecondCorr p a u := by
  simp only [potentialSecondCorr, potential_neg, nonlinearity_neg, potentialFirstCorr_neg]; ring

/-- Continuity of `potentialSecondCorr p a` on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_potentialSecondCorr {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Continuous (potentialSecondCorr p a) :=
  ((continuous_potential hp a).sub
    ((continuous_id.mul (continuous_nonlinearity hp a)).div_const (p + 1))).sub
    (continuous_potentialFirstCorr hp a)

/-! ### Scaling identities and Gaussian similarity weight -/

/-- Positivity of $\phi(s)$ for $s > 0$. -/
theorem scalingPhi_pos (p a : ℝ) {s : ℝ} (hs : 0 < s) : 0 < scalingPhi p a s :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hs _)

/-- Logarithm of $\phi(s)$ for $s > 0$. -/
theorem log_scalingPhi (p a : ℝ) {s : ℝ} (hs : 0 < s) :
    Real.log (scalingPhi p a s) = s / (p - 1) - (a / (p - 1)) * Real.log s := by
  rw [scalingPhi, Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hs _).ne',
    Real.log_exp, Real.log_rpow hs]; ring

/-- Real power of $\phi(s)$ for $s > 0$. -/
theorem scalingPhi_rpow (p a r : ℝ) {s : ℝ} (hs : 0 < s) :
    (scalingPhi p a s) ^ r = Real.exp (r * s / (p - 1)) * s ^ (-a * r / (p - 1)) := by
  rw [scalingPhi, Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hs.le _),
    ← Real.exp_mul, ← Real.rpow_mul hs.le]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- Derivative of $\phi(s)$ for $p > 1$ and $s > 0$. -/
theorem hasDerivAt_scalingPhi {p : ℝ} (hp : 1 < p) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (scalingPhi p a) ((1 / (p - 1)) * (1 - a / s) * scalingPhi p a s) s := by
  have hpm : p - 1 ≠ 0 := by linarith
  have h1 := ((hasDerivAt_id s).div_const (p - 1)).exp
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-a / (p - 1)))
      ((-a / (p - 1)) * s ^ (-a / (p - 1) - 1)) s := by
    simpa using (hasDerivAt_id s).rpow_const (p := -a / (p - 1)) (Or.inl hs.ne')
  have hmul : HasDerivAt (scalingPhi p a)
      (Real.exp (s / (p - 1)) * (1 / (p - 1)) * s ^ (-a / (p - 1)) +
        Real.exp (s / (p - 1)) * ((-a / (p - 1)) * s ^ (-a / (p - 1) - 1))) s := h1.mul h2
  convert hmul using 1
  rw [Real.rpow_sub hs, Real.rpow_one, scalingPhi]; field_simp [hpm, hs.ne']; ring

/-- Relation $\phi(-\log(T - t)) = \psi_T(t)$ for $t < T$. -/
theorem scalingPhi_eq_odeRatePsi (p a T t : ℝ) (ht : t < T) :
    scalingPhi p a (-Real.log (T - t)) = odeRatePsi p a T t := by
  unfold scalingPhi odeRatePsi; rw [Real.rpow_def_of_pos (sub_pos.mpr ht)]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- Positivity of $\psi_T(t)$ when $t < T$ and $T - t < 1$. -/
theorem odeRatePsi_pos (p a : ℝ) {T t : ℝ} (ht : t < T) (ht1 : T - t < 1) :
    0 < odeRatePsi p a T t := by
  rw [← scalingPhi_eq_odeRatePsi p a T t ht]
  exact scalingPhi_pos p a (neg_pos.mpr (Real.log_neg (sub_pos.mpr ht) ht1))

/-- Divergence $\phi(s) \to +\infty$ as $s \to +\infty$ for $p > 1$. -/
theorem tendsto_scalingPhi_atTop {p : ℝ} (hp : 1 < p) (a : ℝ) :
    Tendsto (scalingPhi p a) atTop atTop := by
  refine (tendsto_exp_mul_div_rpow_atTop (a / (p - 1)) (1 / (p - 1))
    (div_pos one_pos (by linarith))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  unfold scalingPhi
  rw [show (1 / (p - 1)) * s = s / (p - 1) by ring,
    show -a / (p - 1) = -(a / (p - 1)) by ring, Real.rpow_neg hs.le, div_eq_mul_inv]

/-- Threshold $S_0 \ge 1$ above which $\phi(s) \ge 1$ when $p > 1$. -/
theorem exists_one_le_scalingPhi {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ S₀ ≥ (1 : ℝ), ∀ s ≥ S₀, 1 ≤ scalingPhi p a s := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp ((tendsto_scalingPhi_atTop hp a).eventually_ge_atTop 1)
  exact ⟨max 1 S, le_max_left 1 S, fun s hs ↦ hS s (le_trans (le_max_right 1 S) hs)⟩

/-- Scaling identity `\eqref{id1}` for $\phi(s) z f(\phi(s) z)$ when $p > 1$ and $s > 0$. -/
theorem scaling_nonlinearity_identity {p : ℝ} (hp : 1 < p) (a : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        (scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z)) =
      s ^ (-a) * |z| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  have hpm : p - 1 ≠ 0 := by linarith
  have hphi := scalingPhi_pos p a hs
  rw [mul_nonlinearity_eq hp, abs_mul, abs_of_pos hphi, Real.mul_rpow hphi.le (abs_nonneg z),
    mul_pow, scalingPhi_rpow p a (p + 1) hs]
  have hexp : Real.exp (-(p + 1) * s / (p - 1)) * Real.exp ((p + 1) * s / (p - 1)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  have hs_pow : s ^ (2 * a / (p - 1)) * s ^ (-a * (p + 1) / (p - 1)) = s ^ (-a) := by
    rw [← Real.rpow_add hs]; congr 1; field_simp [hpm]; ring
  linear_combination s ^ (2 * a / (p - 1)) * s ^ (-a * (p + 1) / (p - 1)) * |z| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a * hexp +
    |z| ^ (p + 1) * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a * hs_pow

/-- Scaling identity for $|f(\phi(s) z)|$ when $p > 1$ and $s > 0$. -/
theorem scaling_abs_nonlinearity_identity {p : ℝ} (hp : 1 < p) (a : ℝ) {s : ℝ} (hs : 0 < s)
    (z : ℝ) :
    Real.exp (-p * s / (p - 1)) * s ^ (a / (p - 1)) *
        |nonlinearity p a (scalingPhi p a s * z)| =
      s ^ (-a) * |z| ^ p * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a := by
  have hpm : p - 1 ≠ 0 := by linarith
  have hphi := scalingPhi_pos p a hs
  rw [abs_nonlinearity_eq hp, abs_mul, abs_of_pos hphi, Real.mul_rpow hphi.le (abs_nonneg z),
    mul_pow, scalingPhi_rpow p a p hs]
  have hexp : Real.exp (-p * s / (p - 1)) * Real.exp (p * s / (p - 1)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  have hs_pow : s ^ (a / (p - 1)) * s ^ (-a * p / (p - 1)) = s ^ (-a) := by
    rw [← Real.rpow_add hs]; congr 1; field_simp [hpm]; ring
  linear_combination s ^ (a / (p - 1)) * s ^ (-a * p / (p - 1)) * |z| ^ p *
      (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a * hexp +
    |z| ^ p * (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a * hs_pow

/-- Positivity $\rho(y) > 0$ of the Gaussian similarity weight. -/
theorem gaussianWeight_pos {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : 0 < gaussianWeight y :=
  Real.exp_pos _

/-- Upper bound $\rho(y) \le 1$ of the Gaussian similarity weight. -/
theorem gaussianWeight_le_one {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : gaussianWeight y ≤ 1 := by
  unfold gaussianWeight; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖y‖]

/-- Smoothness ($C^\infty$) of `gaussianWeight`. -/
theorem contDiff_gaussianWeight {N : ℕ} : ContDiff ℝ ∞ (gaussianWeight (N := N)) :=
  (((contDiff_norm_sq ℝ).neg).div_const 4).exp

/-- Gradient of `gaussianWeight`: $\nabla \rho(y) = -\frac{1}{2} \rho(y) y$. -/
theorem hasGradientAt_gaussianWeight {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt gaussianWeight (-(1 / 2 : ℝ) • gaussianWeight y • y) y := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ -‖x‖ ^ 2 / 4)
      ((-(1 / 4 : ℝ)) • (2 • innerSL ℝ y)) y := by
    convert ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_smul (-(1 / 4 : ℝ))) using 1
    ext x; simp [div_eq_mul_inv, mul_comm]
  have h2 : HasFDerivAt gaussianWeight
      (gaussianWeight y • ((-(1 / 4 : ℝ)) • (2 • innerSL ℝ y))) y :=
    (Real.hasDerivAt_exp (-‖y‖ ^ 2 / 4)).comp_hasFDerivAt y h1
  rw [hasGradientAt_iff_hasFDerivAt]; convert h2 using 1; ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring

/-- Explicit formula for `gradient gaussianWeight`. -/
theorem gradient_gaussianWeight {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    gradient gaussianWeight y = -(1 / 2 : ℝ) • gaussianWeight y • y :=
  (hasGradientAt_gaussianWeight y).gradient

/-- Integrability of `gaussianWeight` on $\mathbb{R}^N$. -/
theorem integrable_gaussianWeight {N : ℕ} : Integrable (gaussianWeight (N := N)) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin N)) (b := (1 / 4 : ℂ)) (by norm_num) 0 0).norm.congr
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hcoe : -(1 / 4 : ℂ) * (‖y‖ : ℂ) ^ 2 + 0 * (⟪(0 : EuclideanSpace ℝ (Fin N)), y⟫ : ℂ) =
      ((-‖y‖ ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.norm_exp, hcoe, Complex.ofReal_re, gaussianWeight]

/-- Exact Gaussian integral $\int_{\mathbb{R}^N} e^{-\|y\|^2 / 4}\,dy = (4\pi)^{N/2}$. -/
theorem integral_gaussianWeight_eq {N : ℕ} :
    ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y = (4 * Real.pi) ^ ((N : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin N)) (b := (1 / 4 : ℝ)) (by norm_num)
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N by simp,
    show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring] at h
  rw [show (gaussianWeight (N := N)) = fun v ↦ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) by
    ext v; unfold gaussianWeight; rw [show -‖v‖ ^ 2 / 4 = -(1 / 4 : ℝ) * ‖v‖ ^ 2 by ring]]; exact h

/-- Positivity of $\int_{\mathbb{R}^N} \rho(y)\,dy$. -/
theorem integral_gaussianWeight_pos {N : ℕ} :
    0 < ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y := by
  rw [integral_gaussianWeight_eq]; positivity

/-! ### Semilinear heat blow-up solutions, similarity variables, and Type I / Type II rates -/

/-- Classical/mild solution $u : \mathbb{R} \to \mathbb{R}^N \to \mathbb{R}$ of the Cauchy problem
$\partial_t u = \Delta u + |u|^{p-1} u \log^a(2 + u^2)$ on $(0, T) \times \mathbb{R}^N$ with
initial datum $u_0 = u(0) \in L^\infty(\mathbb{R}^N)$ blowing up in $L^\infty(\mathbb{R}^N)$ at
finite time $T > 0$ (`\eqref{gen}`). -/
def IsSemilinearHeatBlowUpSol (N : ℕ) (p a T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  0 < T ∧
  MemLp (u 0) ⊤ volume ∧
  ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
  (∀ t₁ ∈ Ioo 0 T, ∃ M ≥ 0, ∀ t ∈ Ioc 0 t₁, ∀ x, |u t x| ≤ M) ∧
  (∀ t ∈ Ioo 0 T, ∀ x,
    u t x = TauCeti.heatCauchyPotential (u 0) t x +
      TauCeti.heatDuhamelPotential (fun s y ↦ nonlinearity p a (u s y)) t x) ∧
  (∀ t ∈ Ioo 0 T, ∀ x,
    HasDerivAt (fun s ↦ u s x) (Δ (u t) x + nonlinearity p a (u t x)) t) ∧
  Tendsto (fun t ↦ eLpNorm (u t) ⊤ volume) (𝓝[<] T) (𝓝 ⊤)

@[simp, grind =]
theorem isSemilinearHeatBlowUpSol_iff (N : ℕ) (p a T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsSemilinearHeatBlowUpSol N p a T u ↔
      0 < T ∧
      MemLp (u 0) ⊤ volume ∧
      ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
      (∀ t₁ ∈ Ioo 0 T, ∃ M ≥ 0, ∀ t ∈ Ioc 0 t₁, ∀ x, |u t x| ≤ M) ∧
      (∀ t ∈ Ioo 0 T, ∀ x,
        u t x = TauCeti.heatCauchyPotential (u 0) t x +
          TauCeti.heatDuhamelPotential (fun s y ↦ nonlinearity p a (u s y)) t x) ∧
      (∀ t ∈ Ioo 0 T, ∀ x,
        HasDerivAt (fun s ↦ u s x) (Δ (u t) x + nonlinearity p a (u t x)) t) ∧
      Tendsto (fun t ↦ eLpNorm (u t) ⊤ volume) (𝓝[<] T) (𝓝 ⊤) := by rfl

theorem IsSemilinearHeatBlowUpSol.blowUpTime_pos {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) : 0 < T :=
  h.1

theorem IsSemilinearHeatBlowUpSol.memLp_zero {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) :
    MemLp (u 0) ⊤ volume :=
  h.2.1

theorem IsSemilinearHeatBlowUpSol.continuousOn {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) :
    ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) :=
  h.2.2.1

theorem IsSemilinearHeatBlowUpSol.contDiff_two {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) :
    ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t) :=
  h.2.2.2.1

theorem IsSemilinearHeatBlowUpSol.bounded_on_Ioc {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) :
    ∀ t₁ ∈ Ioo 0 T, ∃ M ≥ 0, ∀ t ∈ Ioc 0 t₁, ∀ x, |u t x| ≤ M :=
  h.2.2.2.2.1

theorem IsSemilinearHeatBlowUpSol.mild_eq {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) :
    ∀ t ∈ Ioo 0 T, ∀ x,
      u t x = TauCeti.heatCauchyPotential (u 0) t x +
        TauCeti.heatDuhamelPotential (fun s y ↦ nonlinearity p a (u s y)) t x :=
  h.2.2.2.2.2.1

theorem IsSemilinearHeatBlowUpSol.hasDerivAt {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) :
    ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun s ↦ u s x) (Δ (u t) x + nonlinearity p a (u t x)) t :=
  h.2.2.2.2.2.2.1

theorem IsSemilinearHeatBlowUpSol.tendsto_eLpNorm_top {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSemilinearHeatBlowUpSol N p a T u) :
    Tendsto (fun t ↦ eLpNorm (u t) ⊤ volume) (𝓝[<] T) (𝓝 ⊤) :=
  h.2.2.2.2.2.2.2

/-- Similarity-variable rescaling $w_{x_0, T}(y, s) = \phi(s)^{-1} u(T - e^{-s}, x_0 + e^{-s/2} y)$
(`\eqref{scaling}`). -/
def similarityTransform {N : ℕ} (p a T : ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (scalingPhi p a s)⁻¹ * u (T - Real.exp (-s)) (x₀ + Real.exp (-s / 2) • y)

theorem similarityTransform_def {N : ℕ} (p a T : ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    similarityTransform p a T x₀ u s y =
      (scalingPhi p a s)⁻¹ * u (T - Real.exp (-s)) (x₀ + Real.exp (-s / 2) • y) := by rfl

/-- Rescaling identity $\phi(s) w_{x_0, T}(y, s) = u(T - e^{-s}, x_0 + e^{-s/2} y)$ for $s > 0$. -/
theorem mul_similarityTransform_eq {N : ℕ} (p a T : ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin N)) :
    scalingPhi p a s * similarityTransform p a T x₀ u s y =
      u (T - Real.exp (-s)) (x₀ + Real.exp (-s / 2) • y) := by
  rw [similarityTransform_def, mul_inv_cancel_left₀ (scalingPhi_pos p a hs).ne']

/-- Reconstruction identity $u(t, x) = \psi_T(t) w_{x_0, T}((x - x_0)/\sqrt{T - t}, -\log(T - t))$
for $t < T$ with $T - t < 1$ (`\eqref{scaling}`). -/
theorem eq_odeRatePsi_mul_similarityTransform {N : ℕ} (p a T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    {t : ℝ} (ht : t < T) (ht1 : T - t < 1) (x : EuclideanSpace ℝ (Fin N)) :
    u t x = odeRatePsi p a T t *
      similarityTransform p a T x₀ u (-Real.log (T - t)) ((Real.sqrt (T - t))⁻¹ • (x - x₀)) := by
  have hsub : 0 < T - t := sub_pos.mpr ht
  have hs : 0 < -Real.log (T - t) := neg_pos.mpr (Real.log_neg hsub ht1)
  rw [← scalingPhi_eq_odeRatePsi p a T t ht, mul_similarityTransform_eq p a T x₀ u hs]
  have hexp_t : T - Real.exp (-(-Real.log (T - t))) = t := by
    rw [neg_neg, Real.exp_log hsub]; ring
  have hexp_x : Real.exp (-(-Real.log (T - t)) / 2) = Real.sqrt (T - t) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hsub]; congr 1; ring
  rw [hexp_t, hexp_x, smul_inv_smul₀ (Real.sqrt_pos.mpr hsub).ne', add_sub_cancel]

/-- Spatial shift identity $w_{x_0}(y + z, s) = w_{x_0 + e^{-s/2} z}(y, s)$ (`\eqref{def00}`). -/
theorem similarityTransform_add_right {N : ℕ} (p a T : ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (s : ℝ) (y z : EuclideanSpace ℝ (Fin N)) :
    similarityTransform p a T x₀ u s (y + z) =
      similarityTransform p a T (x₀ + Real.exp (-s / 2) • z) u s y := by
  simp only [similarityTransform_def, smul_add]
  congr 2; abel

/-- Type I blow-up rate condition (`\eqref{BlowupIII}`): there exist $t_0 \in [0, T)$ with
$T - t_0 < 1$ and $C > 0$ such that
$(T - t)^{1/(p-1)} (-\log(T - t))^{a/(p-1)} \|u(t)\|_{L^\infty(\mathbb{R}^N)} \le C$
on $[t_0, T)$, expressed in `ℝ≥0∞`. -/
def IsTypeIBlowUp (N : ℕ) (p a T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ t₀ ∈ Ico 0 T, T - t₀ < 1 ∧ ∃ C > 0, ∀ t ∈ Ico t₀ T,
    ENNReal.ofReal ((T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1))) *
      eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal C

/-- Type II blow-up rate condition (`\eqref{BlowupIII}`):
$\limsup_{t \to T^-} (T - t)^{1/(p-1)} (-\log(T - t))^{a/(p-1)} \|u(t)\|_{L^\infty(\mathbb{R}^N)}
= \infty$, expressed in `ℝ≥0∞`. -/
def IsTypeIIBlowUp (N : ℕ) (p a T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  limsup (fun t ↦
    ENNReal.ofReal ((T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1))) *
      eLpNorm (u t) ⊤ volume) (𝓝[<] T) = ⊤

@[simp, grind =]
theorem isTypeIBlowUp_iff (N : ℕ) (p a T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsTypeIBlowUp N p a T u ↔
      ∃ t₀ ∈ Ico 0 T, T - t₀ < 1 ∧ ∃ C > 0, ∀ t ∈ Ico t₀ T,
        ENNReal.ofReal ((T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1))) *
          eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal C := by rfl

@[simp, grind =]
theorem isTypeIIBlowUp_iff (N : ℕ) (p a T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsTypeIIBlowUp N p a T u ↔
      limsup (fun t ↦
        ENNReal.ofReal ((T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1))) *
          eLpNorm (u t) ⊤ volume) (𝓝[<] T) = ⊤ := by rfl

/-- Reformulation of `IsTypeIBlowUp` as $\|u(t)\|_{L^\infty} \le C \psi_T(t)$ on $[t_0, T)$. -/
theorem isTypeIBlowUp_iff_exists_eLpNorm_le_odeRatePsi (N : ℕ) (p a T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsTypeIBlowUp N p a T u ↔
      ∃ t₀ ∈ Ico 0 T, T - t₀ < 1 ∧ ∃ C > 0, ∀ t ∈ Ico t₀ T,
        eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal (C * odeRatePsi p a T t) := by
  rw [isTypeIBlowUp_iff]
  refine exists_congr fun t₀ ↦ and_congr_right fun ht₀ ↦ and_congr_right fun ht₀1 ↦
    exists_congr fun C ↦ and_congr_right fun hC ↦ forall₂_congr fun t ht ↦ ?_
  have hsub : 0 < T - t := sub_pos.mpr ht.2
  have hsub1 : T - t < 1 := by linarith [ht.1]
  have hlog : 0 < -Real.log (T - t) := neg_pos.mpr (Real.log_neg hsub hsub1)
  have hpsi : 0 < odeRatePsi p a T t := odeRatePsi_pos p a ht.2 hsub1
  have hinv : (T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1)) =
      (odeRatePsi p a T t)⁻¹ := by
    rw [odeRatePsi_def, Real.rpow_neg hsub.le, Real.rpow_neg hlog.le, mul_inv, inv_inv, inv_inv]
  rw [hinv, ENNReal.ofReal_mul hC.le, mul_comm (ENNReal.ofReal C), ENNReal.ofReal_inv_of_pos hpsi]
  have hne0 : ENNReal.ofReal (odeRatePsi p a T t) ≠ 0 := ENNReal.ofReal_pos.mpr hpsi |>.ne'
  exact ENNReal.inv_mul_le_iff hne0 ENNReal.ofReal_ne_top

/-- Type I and Type II blow-up are mutually exclusive. -/
theorem IsTypeIBlowUp.not_isTypeIIBlowUp {N : ℕ} {p a T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsTypeIBlowUp N p a T u) :
    ¬ IsTypeIIBlowUp N p a T u := by
  obtain ⟨t₀, ht₀, _, C, _, hC⟩ := h
  rw [isTypeIIBlowUp_iff]
  have hev : ∀ᶠ t in 𝓝[<] T,
      ENNReal.ofReal ((T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1))) *
        eLpNorm (u t) ⊤ volume ≤ ENNReal.ofReal C :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀.2) fun t ht ↦ hC t ⟨ht.1.le, ht.2⟩
  have hle : limsup (fun t ↦
      ENNReal.ofReal ((T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1))) *
        eLpNorm (u t) ⊤ volume) (𝓝[<] T) ≤ ENNReal.ofReal C :=
    Filter.limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ hev
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- For any positive blow-up time $T > 0$, `IsTypeIBlowUp` and `IsTypeIIBlowUp` form an exact
dichotomy. -/
theorem isTypeIBlowUp_iff_not_isTypeIIBlowUp {N : ℕ} (p a : ℝ) {T : ℝ} (hT : 0 < T)
    (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) :
    IsTypeIBlowUp N p a T u ↔ ¬ IsTypeIIBlowUp N p a T u := by
  refine ⟨IsTypeIBlowUp.not_isTypeIIBlowUp, fun hnot ↦ ?_⟩
  rw [isTypeIIBlowUp_iff] at hnot
  set f : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal ((T - t) ^ (1 / (p - 1)) * (-Real.log (T - t)) ^ (a / (p - 1))) *
      eLpNorm (u t) ⊤ volume
  let L := limsup f (𝓝[<] T)
  have hL_lt : L < ⊤ := lt_top_iff_ne_top.mpr hnot
  let C : ℝ := L.toReal + 1
  have hC_pos : 0 < C := by positivity
  have hLC : L < ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hL_lt.ne]
    exact ENNReal.ofReal_lt_ofReal_iff hC_pos |>.mpr (lt_add_one L.toReal)
  have hev : {t | f t < ENNReal.ofReal C} ∈ 𝓝[<] T := Filter.eventually_lt_of_limsup_lt hLC
  rw [mem_nhdsLT_iff_exists_Ioo_subset] at hev
  obtain ⟨s, hsT, hs_sub⟩ := hev
  have hsT' : s < T := hsT
  let t₀ : ℝ := max 0 (max (T - 1 / 2) ((s + T) / 2))
  have ht₀_T : t₀ < T := max_lt hT (max_lt (by linarith) (by linarith))
  refine ⟨t₀, ⟨le_max_left _ _, ht₀_T⟩, ?_, C, hC_pos, fun t ht ↦ ?_⟩
  · have : T - 1 / 2 ≤ t₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  · have hst : s < t := by
      have : (s + T) / 2 ≤ t₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith [ht.1]
    exact (hs_sub ⟨hst, ht.2⟩).le

/-! ### Similarity-variable energy and Lyapunov functionals -/

/-- Natural weighted energy $E(w, s)$ in similarity variables (`\eqref{18jan1111}`). -/
def naturalEnergy {N : ℕ} (p a s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ y, (1 / 2 * ‖gradient w y‖ ^ 2 + 1 / (2 * (p - 1)) * (w y) ^ 2 -
    Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
      potential p a (scalingPhi p a s * w y)) * gaussianWeight y

/-- Auxiliary weighted quadratic functional $J(w, s) = -\frac{1}{2s} \int w^2 \rho\,dy$
(`\eqref{5jan1}`). -/
def quadraticFunctional {N : ℕ} (s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  -(1 / (2 * s)) * ∫ y, (w y) ^ 2 * gaussianWeight y

/-- Perturbed energy functional $H_m(w, s) = E(w, s) + m J(w, s)$ (`\eqref{F0}`). -/
def perturbedEnergy {N : ℕ} (p a m s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  naturalEnergy p a s w + m * quadraticFunctional s w

/-- Damped decreasing functional $N_m(w, s) = s^{-m(p + 3)/2} H_m(w, s) + A e^{-s}$
(`\eqref{lyap1}`). -/
def dampedFunctional {N : ℕ} (p a m A s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  s ^ (-(m * (p + 3) / 2)) * perturbedEnergy p a m s w + A * Real.exp (-s)

/-- Localized weighted energy functional $\mathcal{E}_\psi(w, s)$ (`\eqref{Eloc}`). -/
def localEnergy {N : ℕ} (p a s : ℝ) (ψ w : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ y, (1 / 2 * ‖gradient w y‖ ^ 2 + 1 / (2 * (p - 1)) * (w y) ^ 2 -
    Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
      potential p a (scalingPhi p a s * w y)) * (ψ y) ^ 2 * gaussianWeight y

/-- Base Lyapunov functional $L_0(w, s) = E(w, s) - \frac{1}{s \sqrt{s}} \int w^2 \rho\,dy$
(`\eqref{5jan1111}`). -/
def lyapunovBase {N : ℕ} (p a s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  naturalEnergy p a s w - 1 / (s * Real.sqrt s) * ∫ y, (w y) ^ 2 * gaussianWeight y

/-- Full Lyapunov functional $L(w, s) = \exp\big(\frac{p + 3}{\sqrt{s}}\big) L_0(w, s) +
\frac{\theta}{s^{3/4}}$ (`\eqref{10dec2}`). -/
def lyapunovFunctional {N : ℕ} (p a θ s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  Real.exp ((p + 3) / Real.sqrt s) * lyapunovBase p a s w + θ / s ^ (3 / 4 : ℝ)

theorem naturalEnergy_def {N : ℕ} (p a s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    naturalEnergy p a s w =
      ∫ y, (1 / 2 * ‖gradient w y‖ ^ 2 + 1 / (2 * (p - 1)) * (w y) ^ 2 -
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * w y)) * gaussianWeight y := by rfl

theorem quadraticFunctional_def {N : ℕ} (s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    quadraticFunctional s w = -(1 / (2 * s)) * ∫ y, (w y) ^ 2 * gaussianWeight y := by rfl

theorem perturbedEnergy_def {N : ℕ} (p a m s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    perturbedEnergy p a m s w = naturalEnergy p a s w + m * quadraticFunctional s w := by rfl

theorem dampedFunctional_def {N : ℕ} (p a m A s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    dampedFunctional p a m A s w =
      s ^ (-(m * (p + 3) / 2)) * perturbedEnergy p a m s w + A * Real.exp (-s) := by rfl

theorem localEnergy_def {N : ℕ} (p a s : ℝ) (ψ w : EuclideanSpace ℝ (Fin N) → ℝ) :
    localEnergy p a s ψ w =
      ∫ y, (1 / 2 * ‖gradient w y‖ ^ 2 + 1 / (2 * (p - 1)) * (w y) ^ 2 -
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * w y)) * (ψ y) ^ 2 * gaussianWeight y := by rfl

theorem lyapunovBase_def {N : ℕ} (p a s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    lyapunovBase p a s w =
      naturalEnergy p a s w - 1 / (s * Real.sqrt s) * ∫ y, (w y) ^ 2 * gaussianWeight y := by rfl

theorem lyapunovFunctional_def {N : ℕ} (p a θ s : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    lyapunovFunctional p a θ s w =
      Real.exp ((p + 3) / Real.sqrt s) * lyapunovBase p a s w + θ / s ^ (3 / 4 : ℝ) := by rfl

/-- Decomposition $L_0(w, s) = E(w, s) + \frac{2}{\sqrt{s}} J(w, s)$ for $s > 0$. -/
theorem lyapunovBase_eq_naturalEnergy_add_quadraticFunctional {N : ℕ} (p a : ℝ) {s : ℝ}
    (hs : 0 < s) (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    lyapunovBase p a s w = naturalEnergy p a s w + 2 / Real.sqrt s * quadraticFunctional s w := by
  rw [lyapunovBase_def, quadraticFunctional_def]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hs.ne', hsq]; ring

end Papers.arxiv_2102_00768

end
