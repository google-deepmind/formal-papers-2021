module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovic Righetti, Jonas Buchli, Auke J.
   Ijspeert, "Slow-fast dynamics of strongly coupled adaptive frequency oscillators",
   arXiv:2108.07423, https://arxiv.org/abs/2108.07423, DOI: https://doi.org/10.1137/20m1357755.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SingularPerturbation.Asymptotics
public import PaperLib.Dynamics.SingularPerturbation.Basic
public import PaperLib.Dynamics.SingularPerturbation.Charts
public import PaperLib.Dynamics.SingularPerturbation.Persistence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Geometric Structure of Frequency Adaptation for a Single Adaptive Phase Oscillator

Formalization of Sections 2.1–2.2 of Ludovic Righetti, Jonas Buchli, and Auke J. Ijspeert,
*Slow-fast dynamics of strongly coupled adaptive frequency oscillators* (`arXiv:2108.07423v1`,
DOI `10.1137/20m1357755`):

1. **Original phase oscillator & non-hyperbolicity in $(\phi, \omega, \theta)$**:
   `phaseOscField`, `phaseOscFast`, `phaseOscSlow`, and `phaseOsc_not_isNormallyHyperbolicFast`.
2. **Coordinate transformation $\Omega = \phi - \omega$ & time rescaling**:
   `singleOscFast`, `singleOscSlow`, `hasDerivAt_phaseOscField_iff_singleOsc`, and
   `hasDerivAt_singleOsc_slow_iff_fast`.
3. **Critical manifolds, Jacobians, eigenvectors, & normal hyperbolicity**:
   `singleOscCriticalGraph`, `singleOscFirstOrder`, `singleOscFast_eq_zero_iff`,
   `singleOsc_fderiv_fast_at_critical`, `singleOsc_fullJacobian_eigenvectors`,
   `singleOsc_not_normallyHyperbolic_of_F_eq_zero`, `singleOsc_isNormallyHyperbolicFast`,
   `singleOsc_isAttractingSlowFastCritical`, and `singleOsc_isRepellingSlowFastCritical`.
4. **Persisting slow manifolds, infinite family, relative position, & slow-flow counterexample**:
   `singleOsc_slowManifold_theorem` (via `Dynamics.fenichel_slowManifold_persistence`),
   `singleOsc_exists_infinitely_many_slowManifolds` (uniform-$\epsilon_1$ pairwise-disjoint
   family via $2\pi\mathbb{Z}$ translation symmetry in $\Omega$),
   `singleOsc_firstOrder_abs_gt_of_attracting`, `singleOsc_firstOrder_abs_lt_of_repelling`, and
   `theorem1_slowFlow_formula_counterexample`.
5. **Fast layer heteroclinic dynamics & non-vacuity witness**:
   `singleOsc_fastLayer_heteroclinic` ($\pm\pi$ exact heteroclinic jump) and
   `singleOsc_cosine_intendedDomain_witness` ($F(\theta) = \cos(100\theta)$).

All declarations in this module (including the Fenichel persistence applications
`singleOsc_slowManifold_theorem`, `singleOsc_exists_infinitely_many_slowManifolds`, and
`singleOsc_cosine_intendedDomain_witness`, proved via `Dynamics.fenichel_slowManifold_persistence`
from `PaperLib.Dynamics.SingularPerturbation.Persistence`) are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `pooloscill.tex` (`arXiv:2108.07423v1`):
  - Eqs. (5)–(8), line 205: `phaseOscField`, `phaseOscFast`, `phaseOscSlow`,
    `phaseOsc_not_isNormallyHyperbolicFast`.
  - Eqs. (10)–(15): `singleOscFast`, `singleOscSlow`,
    `hasDerivAt_phaseOscField_iff_singleOsc`, `hasDerivAt_singleOsc_slow_iff_fast`.
  - Section 2.1, lines 241–267: `singleOscCriticalGraph`, `singleOscFirstOrder`,
    `singleOscFast_eq_zero_iff`, `singleOsc_fderiv_fast_at_critical`,
    `singleOsc_fullJacobian_eigenvectors`, `singleOsc_not_normallyHyperbolic_of_F_eq_zero`,
    `singleOsc_isNormallyHyperbolicFast`, `singleOsc_isAttractingSlowFastCritical`,
    `singleOsc_isRepellingSlowFastCritical`.
  - Theorem 1:
    `singleOsc_slowManifold_theorem`, `singleOsc_exists_infinitely_many_slowManifolds`,
    `theorem1_slowFlow_formula_counterexample`.
  - Section 2.1, lines 291–295: `singleOsc_firstOrder_abs_gt_of_attracting`,
    `singleOsc_firstOrder_abs_lt_of_repelling`.
  - Section 2.2, lines 313–334: `singleOsc_fastLayer_heteroclinic`.
-/

public section

namespace Papers.arxiv_2108_07423

open Set Filter Topology Metric Asymptotics Dynamics

/-! ### Private arithmetic, calculus, and topology helpers -/

private lemma neg_one_zpow_succ (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num

private lemma neg_one_zpow_add_two_mul (k n : ℤ) : (-1 : ℝ) ^ (k + 2 * n) = (-1 : ℝ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num

private lemma sin_two_mul_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  rw [Real.sq_sqrt hpos.le]

private lemma hasDerivAt_fst_of_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s, g s)) (a, b) t) : HasDerivAt f a t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_snd_of_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s, g s)) (a, b) t) : HasDerivAt g b t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h

private lemma eq_add_of_hasDerivAt_one {θ : ℝ → ℝ} {T : ℝ}
    (hθ : ∀ t ∈ Icc 0 T, HasDerivAt θ 1 t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    θ t = θ 0 + t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hconst := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero (f := fun s ↦ θ s - s)
    (fun s hs ↦ by
      simpa only [sub_self] using ((hθ s hs).fun_sub (hasDerivAt_id' s)).hasDerivWithinAt)
    ht h0
  linarith

private def omegaShiftHomeo (c : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun y := (y.1 + c, y.2)
  invFun y := (y.1 - c, y.2)
  left_inv y := by ext <;> simp
  right_inv y := by ext <;> simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk continuous_snd

private lemma omegaShiftHomeo_apply (c : ℝ) (y : ℝ × ℝ) :
    omegaShiftHomeo c y = (y.1 + c, y.2) := rfl

private lemma omegaShiftHomeo_symm_apply (c : ℝ) (y : ℝ × ℝ) :
    (omegaShiftHomeo c).symm y = (y.1 - c, y.2) := rfl

private lemma isSimplyConnected_image_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set X} (hs : IsSimplyConnected s) :
    IsSimplyConnected (e '' s) := by
  have hto : ∀ x : s, e x.1 ∈ e '' s := fun x ↦ ⟨x.1, x.2, rfl⟩
  have hinv : ∀ y : e '' s, e.symm y.1 ∈ s := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
  let e' : s ≃ₜ e '' s :=
    { toFun := fun x ↦ ⟨e x.1, hto x⟩
      invFun := fun y ↦ ⟨e.symm y.1, hinv y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hinv }
  exact e'.toHomotopyEquiv.simplyConnectedSpace_iff.mp hs

/-! ### Original phase oscillator and non-hyperbolicity in $(\phi, \omega, \theta)$ -/

section OriginalPhaseOscillator

/-- Vector field of the adaptive frequency phase oscillator
$\dot\phi = \lambda\omega - K\sin(\phi)F(t)$, $\dot\omega = -K\sin(\phi)F(t)$. -/
@[expose] noncomputable def phaseOscField (F : ℝ → ℝ) (lam K : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam * p.2 - K * Real.sin p.1 * F t, -K * Real.sin p.1 * F t)

/-- Definitional equality for `phaseOscField`. -/
lemma phaseOscField_def (F : ℝ → ℝ) (lam K : ℝ) :
    phaseOscField F lam K =
      fun t p ↦ (lam * p.2 - K * Real.sin p.1 * F t, -K * Real.sin p.1 * F t) := rfl

/-- Pointwise evaluation of `phaseOscField`. -/
@[simp, grind =]
lemma phaseOscField_apply (F : ℝ → ℝ) (lam K t φ ω : ℝ) :
    phaseOscField F lam K t (φ, ω) =
      (lam * ω - K * Real.sin φ * F t, -K * Real.sin φ * F t) := rfl

/-- Fast vector field in the original coordinates $(\phi, \omega, \theta)$ with
$K = \epsilon^{-1}$. -/
@[expose] noncomputable def phaseOscFast (F : ℝ → ℝ) (lam : ℝ) : (ℝ × ℝ) → ℝ → ℝ → (ℝ × ℝ) :=
  fun p θ ε ↦ (ε * lam * p.2 - Real.sin p.1 * F θ, -Real.sin p.1 * F θ)

/-- Definitional equality for `phaseOscFast`. -/
lemma phaseOscFast_def (F : ℝ → ℝ) (lam : ℝ) :
    phaseOscFast F lam =
      fun p θ ε ↦ (ε * lam * p.2 - Real.sin p.1 * F θ, -Real.sin p.1 * F θ) := rfl

/-- Pointwise evaluation of `phaseOscFast`. -/
@[simp, grind =]
lemma phaseOscFast_apply (F : ℝ → ℝ) (lam φ ω θ ε : ℝ) :
    phaseOscFast F lam (φ, ω) θ ε =
      (ε * lam * ω - Real.sin φ * F θ, -Real.sin φ * F θ) := rfl

/-- Slow vector field $\dot\theta = 1$ in the autonomous original phase-oscillator system. -/
@[expose] def phaseOscSlow : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1

/-- Definitional equality for `phaseOscSlow`. -/
lemma phaseOscSlow_def : phaseOscSlow = fun _ _ _ ↦ (1 : ℝ) := rfl

/-- Pointwise evaluation of `phaseOscSlow`. -/
@[simp, grind =]
lemma phaseOscSlow_apply (p : ℝ × ℝ) (θ ε : ℝ) : phaseOscSlow p θ ε = 1 := rfl

/-- At $\epsilon = 0$, the fast Fréchet derivative of `phaseOscFast` on $\mathbb{R}^2$
annihilates $(0, 1)$ at every point $((\phi, \omega), \theta)$. -/
theorem phaseOscFast_fderiv_apply_zero_one (F : ℝ → ℝ) (lam : ℝ) (p : ℝ × ℝ) (θ : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ phaseOscFast F lam q θ 0) p (0, 1) = 0 := by
  have hfn : (fun q : ℝ × ℝ ↦ phaseOscFast F lam q θ 0) =
      fun q : ℝ × ℝ ↦ (-Real.sin q.1 * F θ, -Real.sin q.1 * F θ) := by
    ext q <;> simp [phaseOscFast]
  rw [hfn]
  have hsin : HasDerivAt (fun x : ℝ ↦ -Real.sin x * F θ) (-Real.cos p.1 * F θ) p.1 := by
    simpa using ((Real.hasDerivAt_sin p.1).fun_neg).mul_const (F θ)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ -Real.sin q.1 * F θ)
      ((-Real.cos p.1 * F θ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hsin.comp_hasFDerivAt p hasFDerivAt_fst
  rw [(h1.prodMk h1).fderiv]
  simp

/-- Zero belongs to the complexified spectrum of the fast linearization of `phaseOscFast`
at $\epsilon = 0$ at every point. -/
theorem zero_mem_complexifiedSpectrum_phaseOscFast (F : ℝ → ℝ) (lam : ℝ) (p : ℝ × ℝ) (θ : ℝ) :
    (0 : ℂ) ∈
      complexifiedSpectrum
        (fderiv ℝ (fun q : ℝ × ℝ ↦ phaseOscFast F lam q θ 0) p).toLinearMap := by
  have hLv : (fderiv ℝ (fun q : ℝ × ℝ ↦ phaseOscFast F lam q θ 0) p).toLinearMap (0, 1) =
      (0 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    simp [phaseOscFast_fderiv_apply_zero_one]
  simpa using mem_complexifiedSpectrum_of_smul (by simp : ((0 : ℝ), (1 : ℝ)) ≠ 0) hLv

/-- In the original coordinates $(\phi, \omega, \theta)$, no critical manifold over a nonempty
base set is fast normally hyperbolic because the fast Jacobian always has eigenvalue $0$. -/
theorem phaseOsc_not_isNormallyHyperbolicFast (F : ℝ → ℝ) (lam : ℝ) (Uf : Set (ℝ × ℝ))
    {Us : Set ℝ} (hUs : Us.Nonempty) (h0 : ℝ → ℝ × ℝ) :
    ¬ IsNormallyHyperbolicFast (phaseOscFast F lam) Uf Us h0 := by
  intro hnh
  rcases hUs with ⟨θ, hθ⟩
  have h0_mem := zero_mem_complexifiedSpectrum_phaseOscFast F lam (h0 θ) θ
  exact (hnh.2 θ hθ).2 0 h0_mem Complex.zero_re

end OriginalPhaseOscillator

/-! ### Coordinate transformation $\Omega = \phi - \omega$ and time rescaling -/

section CoordinateChange

/-- Fast vector field $f(\omega, (\Omega, \theta), \epsilon) = -\sin(\Omega + \omega) F(\theta)$
in the transformed coordinates $(\omega, (\Omega, \theta)) \in \mathbb{R} \times \mathbb{R}^2$. -/
@[expose] noncomputable def singleOscFast (F : ℝ → ℝ) : ℝ → (ℝ × ℝ) → ℝ → ℝ :=
  fun ω y _ ↦ -Real.sin (y.1 + ω) * F y.2

/-- Definitional equality for `singleOscFast`. -/
lemma singleOscFast_def (F : ℝ → ℝ) :
    singleOscFast F = fun ω y _ ↦ -Real.sin (y.1 + ω) * F y.2 := rfl

/-- Pointwise evaluation of `singleOscFast`. -/
@[simp, grind =]
lemma singleOscFast_apply (F : ℝ → ℝ) (ω Ω θ ε : ℝ) :
    singleOscFast F ω (Ω, θ) ε = -Real.sin (Ω + ω) * F θ := rfl

/-- Slow vector field $g(\omega, (\Omega, \theta), \epsilon) = (\lambda\omega, 1)$
in the transformed coordinates $(\omega, (\Omega, \theta)) \in \mathbb{R} \times \mathbb{R}^2$. -/
@[expose] def singleOscSlow (lam : ℝ) : ℝ → (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun ω _ _ ↦ (lam * ω, 1)

/-- Definitional equality for `singleOscSlow`. -/
lemma singleOscSlow_def (lam : ℝ) : singleOscSlow lam = fun ω _ _ ↦ (lam * ω, 1) := rfl

/-- Pointwise evaluation of `singleOscSlow`. -/
@[simp, grind =]
lemma singleOscSlow_apply (lam ω Ω θ ε : ℝ) :
    singleOscSlow lam ω (Ω, θ) ε = (lam * ω, 1) := rfl

/-- Exact equivalence under $\Omega = \phi - \omega$ and $K = \epsilon^{-1}$ ($\epsilon K = 1$):
$t \mapsto (\phi(t), \omega(t))$ solves `phaseOscField F lam K` at $t$ if and only if
$t \mapsto (\omega(t), (\phi(t) - \omega(t), t))$ solves
`Dynamics.slowFastField (singleOscFast F) (singleOscSlow lam) ε` at $t$. -/
theorem hasDerivAt_phaseOscField_iff_singleOsc {F : ℝ → ℝ} {lam K ε : ℝ} (hεK : ε * K = 1)
    {φ ω : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ (φ s, ω s)) (phaseOscField F lam K t (φ t, ω t)) t ↔
      HasDerivAt (fun s ↦ (ω s, (φ s - ω s, s)))
        (slowFastField (singleOscFast F) (singleOscSlow lam) ε
          (ω t, (φ t - ω t, t))) t := by
  have hK : K = ε⁻¹ := eq_inv_of_mul_eq_one_right hεK
  simp only [phaseOscField_apply, slowFastField_apply, singleOscFast_apply, singleOscSlow_apply,
    sub_add_cancel, smul_eq_mul, hK]
  constructor
  · intro h
    have hφ := hasDerivAt_fst_of_prod h
    have hω := hasDerivAt_snd_of_prod h
    have hω' : HasDerivAt ω (ε⁻¹ * (-Real.sin (φ t) * F t)) t := by convert hω using 1; ring
    have hΩ : HasDerivAt (fun s ↦ φ s - ω s) (lam * ω t) t := by
      convert hφ.fun_sub hω using 1; ring
    exact hω'.prodMk (hΩ.prodMk (hasDerivAt_id' t))
  · intro h
    have hω : HasDerivAt ω (-ε⁻¹ * Real.sin (φ t) * F t) t := by
      convert hasDerivAt_fst_of_prod h using 1; ring
    have hΩ : HasDerivAt (fun s ↦ φ s - ω s) (lam * ω t) t :=
      hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod h)
    have hφ : HasDerivAt φ (lam * ω t - ε⁻¹ * Real.sin (φ t) * F t) t := by
      have hadd := hΩ.fun_add hω
      have hfun : (fun s ↦ φ s - ω s + ω s) = φ := by ext s; ring
      rw [hfun] at hadd
      convert hadd using 1; ring
    exact hφ.prodMk hω

/-- Time-rescaling equivalence ($t = \epsilon \tau$, $\epsilon \neq 0$) between the slow-time
system `Dynamics.slowFastField` and the fast-time system `Dynamics.slowFastRescale`. -/
theorem hasDerivAt_singleOsc_slow_iff_fast {F : ℝ → ℝ} {lam ε τ : ℝ} (hε : ε ≠ 0)
    {ω Ω θ : ℝ → ℝ} :
    HasDerivAt (fun t ↦ (ω t, (Ω t, θ t)))
        (slowFastField (singleOscFast F) (singleOscSlow lam) ε
          (ω (ε * τ), (Ω (ε * τ), θ (ε * τ)))) (ε * τ) ↔
      HasDerivAt (fun s ↦ (ω (ε * s), (Ω (ε * s), θ (ε * s))))
        (slowFastRescale (singleOscFast F) (singleOscSlow lam) ε
          (ω (ε * τ), (Ω (ε * τ), θ (ε * τ)))) τ :=
  hasDerivAt_slowFastField_iff_slowFastRescale (y := fun t ↦ (Ω t, θ t)) hε

end CoordinateChange

/-! ### Critical manifolds, Jacobians, eigenvectors, and normal hyperbolicity -/

section CriticalManifolds

/-- The $k$-th critical manifold graph $\omega = k\pi - \Omega$ over $y = (\Omega, \theta)$. -/
@[expose] noncomputable def singleOscCriticalGraph (k : ℤ) (y : ℝ × ℝ) : ℝ :=
  k * Real.pi - y.1

/-- Definitional equality for `singleOscCriticalGraph`. -/
lemma singleOscCriticalGraph_def (k : ℤ) :
    singleOscCriticalGraph k = fun y : ℝ × ℝ ↦ k * Real.pi - y.1 := rfl

/-- Pointwise evaluation of `singleOscCriticalGraph`. -/
@[simp, grind =]
lemma singleOscCriticalGraph_apply (k : ℤ) (Ω θ : ℝ) :
    singleOscCriticalGraph k (Ω, θ) = k * Real.pi - Ω := rfl

/-- First-order $\epsilon$-correction
$h_1(\Omega, \theta) = (k\pi - \Omega) \frac{(-1)^k \lambda}{F(\theta)}$. -/
@[expose] noncomputable def singleOscFirstOrder (F : ℝ → ℝ) (lam : ℝ) (k : ℤ) (y : ℝ × ℝ) : ℝ :=
  (k * Real.pi - y.1) * ((-1 : ℝ) ^ k * lam / F y.2)

/-- Definitional equality for `singleOscFirstOrder`. -/
lemma singleOscFirstOrder_def (F : ℝ → ℝ) (lam : ℝ) (k : ℤ) :
    singleOscFirstOrder F lam k =
      fun y : ℝ × ℝ ↦ (k * Real.pi - y.1) * ((-1 : ℝ) ^ k * lam / F y.2) := rfl

/-- Pointwise evaluation of `singleOscFirstOrder`. -/
@[simp, grind =]
lemma singleOscFirstOrder_apply (F : ℝ → ℝ) (lam : ℝ) (k : ℤ) (Ω θ : ℝ) :
    singleOscFirstOrder F lam k (Ω, θ) = (k * Real.pi - Ω) * ((-1 : ℝ) ^ k * lam / F θ) := rfl

/-- Characterization of the critical set $\{-\sin(\Omega + \omega) F(\theta) = 0\}$: either
$\Omega + \omega = k\pi$ for some $k \in \mathbb{Z}$, or $F(\theta) = 0$. -/
theorem singleOscFast_eq_zero_iff (F : ℝ → ℝ) (ω Ω θ : ℝ) :
    singleOscFast F ω (Ω, θ) 0 = 0 ↔ (∃ k : ℤ, Ω + ω = k * Real.pi) ∨ F θ = 0 := by
  simp only [singleOscFast_apply, mul_eq_zero, neg_eq_zero, Real.sin_eq_zero_iff]
  exact or_congr (exists_congr fun _ ↦ eq_comm) Iff.rfl

/-- Explicit fast derivative $\mathrm{d}_\omega f(k\pi - \Omega, (\Omega, \theta), 0) =
((-1)^{k+1} F(\theta)) \cdot \mathrm{id}_{\mathbb{R}}$ along the $k$-th critical manifold. -/
theorem singleOsc_fderiv_fast_at_critical (F : ℝ → ℝ) (k : ℤ) (y : ℝ × ℝ) :
    fderiv ℝ (fun ω ↦ singleOscFast F ω y 0) (singleOscCriticalGraph k y) =
      ((-1 : ℝ) ^ (k + 1) * F y.2) • ContinuousLinearMap.id ℝ ℝ := by
  have hadd : HasDerivAt (fun ω : ℝ ↦ y.1 + ω) 1 (singleOscCriticalGraph k y) := by
    simpa using (hasDerivAt_id' (singleOscCriticalGraph k y)).const_add y.1
  have hsin : HasDerivAt (fun ω : ℝ ↦ -Real.sin (y.1 + ω) * F y.2)
      (-(Real.cos (y.1 + singleOscCriticalGraph k y) * 1) * F y.2)
      (singleOscCriticalGraph k y) :=
    (((Real.hasDerivAt_sin _).comp _ hadd).fun_neg).mul_const (F y.2)
  have harg : y.1 + singleOscCriticalGraph k y = k * Real.pi := by simp [singleOscCriticalGraph]
  have hderiv : HasDerivAt (fun ω ↦ singleOscFast F ω y 0)
      ((-1 : ℝ) ^ (k + 1) * F y.2) (singleOscCriticalGraph k y) := by
    refine hsin.congr_deriv ?_
    rw [harg, mul_one, Real.cos_int_mul_pi, neg_one_zpow_succ]
  rw [hderiv.hasFDerivAt.fderiv]
  ext
  simp

/-- The $3$-dimensional Fréchet derivative of `Dynamics.slowFastRescale (singleOscFast F)
(singleOscSlow lam) 0` at $(k\pi - \Omega, (\Omega, \theta))$ maps $(-1, (1, 0)) \mapsto 0$,
$(0, (0, 1)) \mapsto 0$, and
$(1, (0, 0)) \mapsto ((-1)^{k+1} F(\theta)) \cdot (1, (0, 0))$. -/
theorem singleOsc_fullJacobian_eigenvectors {F : ℝ → ℝ} (lam : ℝ) (k : ℤ) (Ω θ : ℝ)
    (hF : DifferentiableAt ℝ F θ) :
    let J := fderiv ℝ (slowFastRescale (singleOscFast F) (singleOscSlow lam) 0)
      (k * Real.pi - Ω, (Ω, θ))
    J (-1, (1, 0)) = 0 ∧
    J (0, (0, 1)) = 0 ∧
    J (1, (0, 0)) = ((-1 : ℝ) ^ (k + 1) * F θ) • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by
  intro J
  let p₀ : ℝ × (ℝ × ℝ) := (k * Real.pi - Ω, (Ω, θ))
  let Lω : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let LΩ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Lθ : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hsum : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 + p.1) (LΩ + Lω) p₀ :=
    (hasFDerivAt_fst.comp p₀ hasFDerivAt_snd).add hasFDerivAt_fst
  have hsin : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ -Real.sin (p.2.1 + p.1))
      (-(Real.cos (p₀.2.1 + p₀.1) • (LΩ + Lω))) p₀ := by
    simpa only [Function.comp_def] using
      ((Real.hasDerivAt_sin (p₀.2.1 + p₀.1)).comp_hasFDerivAt p₀ hsum).fun_neg
  have hFp : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ F p.2.2) (deriv F θ • Lθ) p₀ :=
    hF.hasDerivAt.comp_hasFDerivAt p₀ (hasFDerivAt_snd.comp p₀ hasFDerivAt_snd)
  have harg : p₀.2.1 + p₀.1 = k * Real.pi := by simp [p₀]
  have hmul : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ -Real.sin (p.2.1 + p.1) * F p.2.2)
      (((-1 : ℝ) ^ (k + 1) * F θ) • (LΩ + Lω)) p₀ := by
    refine (hsin.mul hFp).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, harg,
      Real.sin_int_mul_pi, Real.cos_int_mul_pi, neg_zero, zero_mul, zero_add, p₀]
    rw [neg_one_zpow_succ]
    ring
  have hfull : HasFDerivAt (slowFastRescale (singleOscFast F) (singleOscSlow lam) 0)
      (((((-1 : ℝ) ^ (k + 1) * F θ) • (LΩ + Lω))).prod 0) p₀ := by
    have heq : slowFastRescale (singleOscFast F) (singleOscSlow lam) 0 =
        fun p : ℝ × (ℝ × ℝ) ↦ (-Real.sin (p.2.1 + p.1) * F p.2.2, ((0 : ℝ), (0 : ℝ))) := by
      ext ⟨ω, Ω, θ'⟩ <;> simp [slowFastRescale_apply, singleOscFast_apply]
    rw [heq]
    exact hmul.prodMk (hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) p₀)
  have hJ : J = ((((-1 : ℝ) ^ (k + 1) * F θ) • (LΩ + Lω))).prod 0 := hfull.fderiv
  rw [hJ]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Lω, LΩ]

/-- Wherever $F(\theta) = 0$, the fast derivative of `singleOscFast` vanishes identically, so $0$
belongs to its complexified spectrum and fast normal hyperbolicity fails. -/
theorem singleOsc_not_normallyHyperbolic_of_F_eq_zero {F : ℝ → ℝ} {Uf : Set ℝ}
    {Us : Set (ℝ × ℝ)} {h0 : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hy : y ∈ Us) (hFy : F y.2 = 0) :
    ¬ IsNormallyHyperbolicFast (singleOscFast F) Uf Us h0 := by
  intro hnh
  have hfderiv : fderiv ℝ (fun ω : ℝ ↦ singleOscFast F ω y 0) (h0 y) = 0 := by
    have hfn : (fun ω : ℝ ↦ singleOscFast F ω y 0) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp [singleOscFast, hFy]
    rw [hfn]
    exact (hasFDerivAt_const (0 : ℝ) (h0 y)).fderiv
  have h0_mem : (0 : ℂ) ∈
      complexifiedSpectrum
        (fderiv ℝ (fun ω ↦ singleOscFast F ω y 0) (h0 y)).toLinearMap := by
    rw [hfderiv]
    exact mem_complexifiedSpectrum_of_smul (one_ne_zero : (1 : ℝ) ≠ 0) (by simp)
  exact (hnh.2 y hy).2 0 h0_mem Complex.zero_re

private lemma singleOsc_critical_spectral_step {F : ℝ → ℝ} {k : ℤ} {Us : Set (ℝ × ℝ)}
    (hUs : IsOpen Us) :
    IsSlowFastCriticalManifold (singleOscFast F) Set.univ Us (singleOscCriticalGraph k) ∧
      ∀ y ∈ Us, DifferentiableAt ℝ (fun ω ↦ singleOscFast F ω y 0) (singleOscCriticalGraph k y) ∧
        ∀ z ∈ complexifiedSpectrum
            (fderiv ℝ (fun ω ↦ singleOscFast F ω y 0) (singleOscCriticalGraph k y)).toLinearMap,
          z.re = (-1 : ℝ) ^ (k + 1) * F y.2 := by
  refine ⟨⟨isOpen_univ, hUs, fun _ _ ↦ mem_univ _, fun y _ ↦ ?_⟩, fun y _ ↦ ⟨?_, fun z hz ↦ ?_⟩⟩
  · simp [singleOscFast, singleOscCriticalGraph, Real.sin_int_mul_pi]
  · have hadd : HasDerivAt (fun ω' : ℝ ↦ y.1 + ω') 1 (singleOscCriticalGraph k y) := by
      simpa using (hasDerivAt_id' (singleOscCriticalGraph k y)).const_add y.1
    exact ((((Real.hasDerivAt_sin _).comp _ hadd).fun_neg).mul_const (F y.2)).differentiableAt
  · rw [singleOsc_fderiv_fast_at_critical] at hz
    have hz_eq := eq_coe_of_mem_complexifiedSpectrum_smul_id
      (c := (-1 : ℝ) ^ (k + 1) * F y.2) (by simpa using hz)
    rw [hz_eq, Complex.ofReal_re]

/-- On any open set $U_s \subseteq \{(\Omega, \theta) \mid F(\theta) \neq 0\}$, the $k$-th
critical manifold $\omega = k\pi - \Omega$ is fast normally hyperbolic. -/
theorem singleOsc_isNormallyHyperbolicFast {F : ℝ → ℝ} {k : ℤ} {Us : Set (ℝ × ℝ)}
    (hUs : IsOpen Us) (hFne : ∀ y ∈ Us, F y.2 ≠ 0) :
    IsNormallyHyperbolicFast (singleOscFast F) Set.univ Us (singleOscCriticalGraph k) := by
  obtain ⟨hcrit, hspec⟩ := singleOsc_critical_spectral_step (F := F) (k := k) hUs
  exact ⟨hcrit, fun y hy ↦ ⟨(hspec y hy).1, fun z hz ↦ by
    rw [(hspec y hy).2 z hz]
    exact mul_ne_zero (zpow_ne_zero (k + 1) (by norm_num)) (hFne y hy)⟩⟩

/-- On any open set $U_s$ where $(-1)^{k+1} F(\theta) < 0$, the $k$-th critical manifold
$\omega = k\pi - \Omega$ is fast-attracting. -/
theorem singleOsc_isAttractingSlowFastCritical {F : ℝ → ℝ} {k : ℤ} {Us : Set (ℝ × ℝ)}
    (hUs : IsOpen Us) (hsign : ∀ y ∈ Us, (-1 : ℝ) ^ (k + 1) * F y.2 < 0) :
    IsAttractingSlowFastCritical (singleOscFast F) Set.univ Us (singleOscCriticalGraph k) := by
  obtain ⟨hcrit, hspec⟩ := singleOsc_critical_spectral_step (F := F) (k := k) hUs
  exact ⟨hcrit, fun y hy ↦ ⟨(hspec y hy).1, fun z hz ↦ by
    rw [(hspec y hy).2 z hz]; exact hsign y hy⟩⟩

/-- On any open set $U_s$ where $(-1)^{k+1} F(\theta) > 0$, the $k$-th critical manifold
$\omega = k\pi - \Omega$ is fast-repelling. -/
theorem singleOsc_isRepellingSlowFastCritical {F : ℝ → ℝ} {k : ℤ} {Us : Set (ℝ × ℝ)}
    (hUs : IsOpen Us) (hsign : ∀ y ∈ Us, 0 < (-1 : ℝ) ^ (k + 1) * F y.2) :
    IsRepellingSlowFastCritical (singleOscFast F) Set.univ Us (singleOscCriticalGraph k) := by
  obtain ⟨hcrit, hspec⟩ := singleOsc_critical_spectral_step (F := F) (k := k) hUs
  exact ⟨hcrit, fun y hy ↦ ⟨(hspec y hy).1, fun z hz ↦ by
    rw [(hspec y hy).2 z hz]; exact hsign y hy⟩⟩

end CriticalManifolds

/-! ### Slow invariant manifolds, asymptotic expansion, and slow flow -/

section SlowManifoldTheorem

private lemma singleOsc_contDiffOn_fast {F : ℝ → ℝ} {r : ℕ}
    (hF : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) F) (Us : Set (ℝ × ℝ)) :
    ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ) × ℝ ↦ singleOscFast F q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Us ×ˢ Set.univ) := by
  have hsin : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ) × ℝ ↦ -Real.sin (q.2.1.1 + q.1)) :=
    ((Real.contDiff_sin.of_le le_top).comp
      ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).add contDiff_fst)).neg
  have hFc : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ) × ℝ ↦ F q.2.1.2) :=
    hF.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  exact (hsin.mul hFc).contDiffOn

private lemma singleOsc_firstOrder_invariance {F : ℝ → ℝ} {lam : ℝ} {k : ℤ} {y : ℝ × ℝ}
    (hFy : F y.2 ≠ 0) :
    fderiv ℝ (fun ω ↦ singleOscFast F ω y 0) (singleOscCriticalGraph k y)
        (singleOscFirstOrder F lam k y) +
      deriv (fun ε ↦ singleOscFast F (singleOscCriticalGraph k y) y ε) 0 =
      fderiv ℝ (singleOscCriticalGraph k) y
        (singleOscSlow lam (singleOscCriticalGraph k y) y 0) := by
  rcases y with ⟨Ω, θ⟩
  have hconst_deriv :
      deriv (fun ε ↦ singleOscFast F (singleOscCriticalGraph k (Ω, θ)) (Ω, θ) ε) 0 = 0 :=
    deriv_const 0 _
  have hh0_fd : HasFDerivAt (singleOscCriticalGraph k) (-(ContinuousLinearMap.fst ℝ ℝ ℝ))
      (Ω, θ) := by
    simpa only [singleOscCriticalGraph_def, zero_sub] using
      (hasFDerivAt_const (k * Real.pi) (Ω, θ)).fun_sub hasFDerivAt_fst
  rw [singleOsc_fderiv_fast_at_critical, hconst_deriv, add_zero, hh0_fd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, neg_apply,
    ContinuousLinearMap.coe_fst', singleOscSlow_apply, singleOscCriticalGraph_apply,
    singleOscFirstOrder_apply]
  rw [neg_one_zpow_succ]
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [sq, neg_one_zpow_mul_self]
  field_simp [hFy]
  rw [hsq]
  ring

private lemma singleOsc_slowFlow_tracking {F : ℝ → ℝ} {lam : ℝ} {k : ℤ} {Ks : Set (ℝ × ℝ)}
    {h : (ℝ × ℝ) → ℝ → ℝ} {ε C₀ T : ℝ} (hlam : 0 < lam) (hC₀ : 0 ≤ C₀)
    (hh_dist : ∀ y ∈ Ks, |h y ε - singleOscCriticalGraph k y| ≤ C₀ * |ε|)
    {ω Ω θ : ℝ → ℝ}
    (hsol : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ (ω s, (Ω s, θ s)))
        (slowFastField (singleOscFast F) (singleOscSlow lam) ε (ω t, (Ω t, θ t))) t ∧
      (Ω t, θ t) ∈ Ks ∧ ω t = h (Ω t, θ t) ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |Ω t - (k * Real.pi + (Ω 0 - k * Real.pi) * Real.exp (-lam * t))| ≤ C₀ * |ε| ∧
    |ω t - (k * Real.pi - Ω 0) * Real.exp (-lam * t)| ≤ (2 * C₀) * |ε| ∧
    θ t = θ 0 + t := by
  have hΩ_at : ∀ s ∈ Icc 0 T, HasDerivAt Ω (lam * ω s) s := fun s hs ↦ by
    have h1 := (hsol s hs).1
    rw [slowFastField_apply, singleOscSlow_apply] at h1
    exact hasDerivAt_fst_of_prod (hasDerivAt_snd_of_prod h1)
  have hθ_at : ∀ s ∈ Icc 0 T, HasDerivAt θ 1 s := fun s hs ↦ by
    have h1 := (hsol s hs).1
    rw [slowFastField_apply, singleOscSlow_apply] at h1
    exact hasDerivAt_snd_of_prod (hasDerivAt_snd_of_prod h1)
  let r : ℝ → ℝ := fun s ↦ lam * (h (Ω s, θ s) ε - (k * Real.pi - Ω s))
  have hΩ_cont : ContinuousOn Ω (Icc 0 T) := fun s hs ↦
    (hΩ_at s hs).continuousAt.continuousWithinAt
  have hΩ_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt Ω (-lam • (Ω s - k * Real.pi) + r s) (Ici s) s := fun s hs ↦ by
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    have hrew : -lam • (Ω s - k * Real.pi) + r s = lam * ω s := by
      rw [(hsol s hs_mem).2.2]; simp only [r, smul_eq_mul]; ring
    rw [hrew]
    exact (hΩ_at s hs_mem).hasDerivWithinAt
  have hr_bd : ∀ s ∈ Ico 0 T, ‖r s‖ ≤ lam * (C₀ * |ε|) := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hh_dist (Ω s, θ s) (hsol s ⟨hs.1, hs.2.le⟩).2.1) hlam.le
  have hM : 0 ≤ lam * (C₀ * |ε|) := mul_nonneg hlam.le (mul_nonneg hC₀ (abs_nonneg ε))
  have htrack := (norm_sub_linearDecay_le_of_perturbation hlam hM hΩ_cont hΩ_deriv hr_bd ht).2
  rw [mul_div_cancel_left₀ _ hlam.ne', Real.norm_eq_abs, smul_eq_mul,
    mul_comm (Real.exp (-lam * t))] at htrack
  have hω_bd : |ω t - (k * Real.pi - Ω 0) * Real.exp (-lam * t)| ≤ (2 * C₀) * |ε| := by
    have hsplit : ω t - (k * Real.pi - Ω 0) * Real.exp (-lam * t) =
        (h (Ω t, θ t) ε - (k * Real.pi - Ω t)) -
          (Ω t - (k * Real.pi + (Ω 0 - k * Real.pi) * Real.exp (-lam * t))) := by
      rw [(hsol t ht).2.2]; ring
    rw [hsplit]
    calc _ ≤ |h (Ω t, θ t) ε - (k * Real.pi - Ω t)| +
            |Ω t - (k * Real.pi + (Ω 0 - k * Real.pi) * Real.exp (-lam * t))| := abs_sub _ _
      _ ≤ C₀ * |ε| + C₀ * |ε| := add_le_add (hh_dist (Ω t, θ t) (hsol t ht).2.1) htrack
      _ = (2 * C₀) * |ε| := by ring
  exact ⟨htrack, hω_bd, eq_add_of_hasDerivAt_one hθ_at ht⟩

/-- **Slow invariant manifold theorem for a single adaptive phase oscillator**: for any
$C^{r+2}$ input $F \in C^{r+2}(\mathbb{R})$, rate $\lambda > 0$, branch $k \in \mathbb{Z}$,
smoothness order $r \ge 1$, open domain $U_s \subseteq \{(\Omega, \theta) \mid F(\theta) \neq 0\}$,
and compact base $K_s \subseteq U_s$, Fenichel persistence
(`Dynamics.fenichel_slowManifold_persistence`) yields a single $C^{r+1}$ slow manifold graph
$h \colon V_s \times B(0, \epsilon_1) \to \mathbb{R}$ over open $K_s \subseteq V_s \subseteq U_s$
satisfying $C^{r+1}$-invariance, compactness, homeomorphism and simple-connectedness equivalence,
uniform $O(\epsilon^2)$ Taylor expansion, fast attracting/repelling contraction, and
uniform-in-time $O(\epsilon)$ slow-flow tracking. -/
theorem singleOsc_slowManifold_theorem {F : ℝ → ℝ} {lam : ℝ} {k : ℤ} {r : ℕ}
    {Us Ks : Set (ℝ × ℝ)} (hF : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) F) (hlam : 0 < lam)
    (hr : 1 ≤ r) (hUs : IsOpen Us) (hFne : ∀ y ∈ Us, F y.2 ≠ 0) (hKs_comp : IsCompact Ks)
    (hKs_sub : Ks ⊆ Us) :
    ∃ (Vs : Set (ℝ × ℝ)) (ε₁ C₀ C₁ μ Cattr δ : ℝ) (h : (ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (singleOscFast F) (singleOscSlow lam)
        Set.univ Us Ks Set.univ (singleOscCriticalGraph k) r Vs ε₁ C₀ h ∧
      0 ≤ C₁ ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) (Module.finrank ℝ (ℝ × ℝ))
          (slowFastRescale (singleOscFast F) (singleOscSlow lam) ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ε ≠ 0 →
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) (Module.finrank ℝ (ℝ × ℝ))
          (slowFastField (singleOscFast F) (singleOscSlow lam) ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (∃ e : partialGraphSet Ks (singleOscCriticalGraph k) ≃ₜ
            partialGraphSet Ks (fun y ↦ h y ε),
          ∀ p, (e p : ℝ × (ℝ × ℝ)) = (h p.1.2 ε, p.1.2)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |h y ε - (k * Real.pi - y.1) * (1 + ε * (-1 : ℝ) ^ k * lam / F y.2)| ≤ C₁ * ε ^ 2) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ h y ε - (k * Real.pi - y.1) * (1 + ε * (-1 : ℝ) ^ k * lam / F y.2))
          =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2) ∧
      ((∀ y ∈ Us, (-1 : ℝ) ^ (k + 1) * F y.2 < 0) →
        HasFastAttractingDecay (singleOscFast F) (singleOscSlow lam)
          Set.univ Vs h ε₁ μ Cattr δ) ∧
      ((∀ y ∈ Us, 0 < (-1 : ℝ) ^ (k + 1) * F y.2) →
        HasFastRepellingDecay (singleOscFast F) (singleOscSlow lam)
          Set.univ Vs h ε₁ μ Cattr δ) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ∀ {ω Ω θ : ℝ → ℝ} {T : ℝ},
        (∀ t ∈ Icc 0 T,
          HasDerivAt (fun s ↦ (ω s, (Ω s, θ s)))
            (slowFastField (singleOscFast F) (singleOscSlow lam) ε (ω t, (Ω t, θ t))) t ∧
          (Ω t, θ t) ∈ Ks ∧ ω t = h (Ω t, θ t) ε) →
        ∀ t ∈ Icc 0 T,
          |Ω t - (k * Real.pi + (Ω 0 - k * Real.pi) * Real.exp (-lam * t))| ≤ C₀ * |ε| ∧
          |ω t - (k * Real.pi - Ω 0) * Real.exp (-lam * t)| ≤ (2 * C₀) * |ε| ∧
          θ t = θ 0 + t ∧ (θ 0 = 0 → θ t = t)) := by
  have hf_cd := singleOsc_contDiffOn_fast hF Us
  have hg_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ) × ℝ ↦ singleOscSlow lam q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Us ×ˢ Set.univ) :=
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_const).contDiffOn
  have hh0_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (singleOscCriticalGraph k) Us :=
    (contDiff_const.sub contDiff_fst).contDiffOn
  have hnh := singleOsc_isNormallyHyperbolicFast (k := k) hUs hFne
  obtain ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, hattr_imp, hrep_imp, _⟩ :=
    fenichel_slowManifold_persistence hr isOpen_univ hUs isOpen_univ (mem_univ 0)
      hKs_comp hKs_sub hf_cd hg_cd hh0_cd hnh
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₀_pos, _, hC₀_nn,
    hh_cd, hh_zero, hh_mem, hh_pde, hh_dist⟩
  have hh_cd2 : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ h p.1 p.2)
      (Vs ×ˢ Metric.ball (0 : ℝ) ε₀) :=
    hh_cd.of_le (by exact_mod_cast Nat.succ_le_succ hr)
  have hf_diff : ∀ y ∈ Vs, DifferentiableAt ℝ
      (fun q : ℝ × ℝ ↦ singleOscFast F q.1 y q.2) (singleOscCriticalGraph k y, 0) := fun y hy ↦ by
    have hP : IsOpen ((Set.univ : Set ℝ) ×ˢ Us ×ˢ (Set.univ : Set ℝ)) :=
      isOpen_univ.prod (hUs.prod isOpen_univ)
    have hpt : (singleOscCriticalGraph k y, y, (0 : ℝ)) ∈
        (Set.univ : Set ℝ) ×ˢ Us ×ˢ (Set.univ : Set ℝ) := ⟨mem_univ _, hVs_subU hy, mem_univ _⟩
    have hf3 := (hf_cd.contDiffAt (hP.mem_nhds hpt)).differentiableAt (by positivity)
    have hmap : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ (q.1, y, q.2)) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    exact hf3.comp (singleOscCriticalGraph k y, (0 : ℝ))
      ((hmap.differentiable (by simp)) (singleOscCriticalGraph k y, (0 : ℝ)))
  have hg_cont : ∀ y ∈ Vs, ContinuousAt
      (fun q : ℝ × ℝ ↦ singleOscSlow lam q.1 y q.2) (singleOscCriticalGraph k y, 0) :=
    fun _ _ ↦ (continuous_const.mul continuous_fst).continuousAt.prodMk continuousAt_const
  have h0_notMem : ∀ y ∈ Vs, (0 : ℂ) ∉ complexifiedSpectrum
      (fderiv ℝ (fun x ↦ singleOscFast F x y 0) (singleOscCriticalGraph k y)).toLinearMap :=
    fun y hy h0m ↦ (hnh.2 y (hVs_subU hy)).2 0 h0m Complex.zero_re
  have hh_deriv1 : ∀ y ∈ Vs, deriv (fun ε ↦ h y ε) 0 = singleOscFirstOrder F lam k y :=
    fun y hy ↦ eq_of_firstOrderInvariance_of_zero_notMem_spectrum hVs_open hε₀_pos hh_cd2 hh_zero
      hh_pde hy (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy)
      (singleOsc_firstOrder_invariance (hFne y (hVs_subU hy)))
  obtain ⟨ε₁, hε₁, C₁, hC₁, hbd_sq⟩ := exists_uniform_firstOrder_sq_bound_of_isCompact
    hVs_open hKs_comp hKs_subV hε₀_pos hh_cd2 hh_zero hh_deriv1
  have hball_sub : Metric.ball (0 : ℝ) ε₁ ⊆ Metric.ball (0 : ℝ) ε₀ :=
    Metric.ball_subset_ball hε₁.2.le
  have hk1 : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
  have hslice_cd : ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      ContDiffOn ℝ (r + 1 : ℕ∞) (fun y ↦ h y ε) Vs := fun ε hε ↦
    (hh_cd.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
      (fun y hy ↦ ⟨hy, hball_sub hε⟩)).of_le (le_of_eq (by push_cast; rfl))
  have hslice_cont : ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ContinuousOn (fun y ↦ h y ε) Ks :=
    fun ε hε ↦ (hslice_cd ε hε).continuousOn.mono hKs_subV
  have hh0_cont : ContinuousOn (singleOscCriticalGraph k) Ks := (hh0_cd.mono hKs_sub).continuousOn
  have hlin_eq : ∀ y : ℝ × ℝ, ∀ ε : ℝ,
      singleOscCriticalGraph k y + ε • singleOscFirstOrder F lam k y =
        (k * Real.pi - y.1) * (1 + ε * (-1 : ℝ) ^ k * lam / F y.2) := fun y ε ↦ by
    simp only [singleOscCriticalGraph, singleOscFirstOrder, smul_eq_mul]; ring
  refine ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, ?_, hC₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hVs_open, hKs_subV, hVs_subU, hε₁.1, subset_univ _, hC₀_nn,
      hh_cd.mono (Set.prod_mono Subset.rfl hball_sub), hh_zero,
      fun y hy ε hε ↦ hh_mem y hy ε (hball_sub hε),
      fun y hy ε hε ↦ hh_pde y hy ε (hball_sub hε),
      fun y hy ε hε ↦ hh_dist y hy ε (hball_sub hε)⟩
  · exact fun ε hε ↦ (isCkInvariantSubmanifold_slowFastRescale_iff hk1 isOpen_univ hVs_open ε
      (hslice_cd ε hε) (fun _ _ ↦ mem_univ _)).mpr (fun y hy ↦ hh_pde y hy ε (hball_sub hε))
  · exact fun ε hε hε_ne ↦ (isCkInvariantSubmanifold_slowFastField_iff hk1 isOpen_univ hVs_open
      hε_ne (hslice_cd ε hε) (fun _ _ ↦ mem_univ _)).mpr (fun y hy ↦ hh_pde y hy ε (hball_sub hε))
  · exact fun ε hε ↦ ⟨isCompact_partialGraphSet hKs_comp (hslice_cont ε hε),
      ⟨partialGraphHomeomorphBetween hh0_cont (hslice_cont ε hε), fun _ ↦ rfl⟩,
      isSimplyConnected_partialGraphSet_iff (hslice_cont ε hε)⟩
  · exact fun y hy ε hε ↦ by simpa only [Real.norm_eq_abs, hlin_eq y ε] using hbd_sq y hy ε hε
  · exact fun y hy ↦ by
      simpa only [hlin_eq y] using isBigO_sub_firstOrder_sq hVs_open hε₀_pos hh_cd2 hh_zero hh_pde
        hy (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy)
        (singleOsc_firstOrder_invariance (hFne y (hVs_subU hy)))
  · intro hsign
    rcases hattr_imp (singleOsc_isAttractingSlowFastCritical hUs hsign) with ⟨hμ, hCa, hδ, hdec⟩
    exact ⟨hμ, hCa, hδ, fun ε hε {x y T} hsol ↦ hdec ε (hball_sub hε) hsol⟩
  · intro hsign
    rcases hrep_imp (singleOsc_isRepellingSlowFastCritical hUs hsign) with ⟨hμ, hCa, hδ, hdec⟩
    exact ⟨hμ, hCa, hδ, fun ε hε {x y T} hsol ↦ hdec ε (hball_sub hε) hsol⟩
  · intro ε hε ω Ω θ T hsol t ht
    have hdist_Ks : ∀ y ∈ Ks, |h y ε - singleOscCriticalGraph k y| ≤ C₀ * |ε| := fun y hy ↦ by
      simpa only [Real.norm_eq_abs] using hh_dist y (hKs_subV hy) ε (hball_sub hε)
    obtain ⟨hΩ, hω, hθ⟩ := singleOsc_slowFlow_tracking hlam hC₀_nn hdist_Ks hsol ht
    exact ⟨hΩ, hω, hθ, fun h0 ↦ by rw [hθ, h0, zero_add]⟩

/-- **Uniform-$\epsilon_1$ infinite pairwise-disjoint family of slow invariant manifolds**:
using the $2\pi\mathbb{Z}$ translation symmetry in $\Omega$, there exist a single
$\epsilon_1 > 0$, step $S \ge 1$, shifted compact simply connected bases
$K_m \subseteq V_m \subseteq U_s$, and slow-manifold graphs $h_m$ ($m \in \mathbb{Z}$) whose
partial graphs are pairwise disjoint, compact, simply connected, $C^{r+1}$-invariant under
`Dynamics.slowFastField` for every $\epsilon \in B(0, \epsilon_1) \setminus \{0\}$, and satisfy
the uniform $O(\epsilon^2)$ Taylor expansion on branch $k + 2Sm$. -/
theorem singleOsc_exists_infinitely_many_slowManifolds {F : ℝ → ℝ} {lam : ℝ} {k : ℤ} {r : ℕ}
    {Us K₀ : Set (ℝ × ℝ)} (hF : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) F) (hlam : 0 < lam)
    (hr : 1 ≤ r) (hUs : IsOpen Us) (hFne : ∀ y ∈ Us, F y.2 ≠ 0)
    (hUs_shift : ∀ y ∈ Us, ∀ n : ℤ, (y.1 + (2 * n : ℤ) * Real.pi, y.2) ∈ Us)
    (hK₀_comp : IsCompact K₀) (hK₀_sc : IsSimplyConnected K₀) (hK₀_sub : K₀ ⊆ Us) :
    ∃ (S : ℕ) (ε₁ C₀ C₁ : ℝ) (V K : ℤ → Set (ℝ × ℝ)) (h : ℤ → (ℝ × ℝ) → ℝ → ℝ),
      1 ≤ S ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ m : ℤ, IsOpen (V m) ∧ K m ⊆ V m ∧ V m ⊆ Us ∧
        IsCompact (K m) ∧ IsSimplyConnected (K m)) ∧
      (∀ m : ℤ, IsPersistingSlowManifold (singleOscFast F) (singleOscSlow lam)
        Set.univ Us (K m) Set.univ (singleOscCriticalGraph (k + 2 * (S : ℤ) * m))
        r (V m) ε₁ C₀ (h m)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ε ≠ 0 →
        Pairwise (fun m₁ m₂ : ℤ ↦
          Disjoint (partialGraphSet (K m₁) (fun y ↦ h m₁ y ε))
            (partialGraphSet (K m₂) (fun y ↦ h m₂ y ε))) ∧
        (∀ m : ℤ,
          IsCompact (partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
          IsSimplyConnected (partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
          IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
            (partialGraphSet (V m) (fun y ↦ h m y ε)) (Module.finrank ℝ (ℝ × ℝ))
            (slowFastField (singleOscFast F) (singleOscSlow lam) ε)) ∧
        (∀ m : ℤ, ∀ y ∈ K m,
          |h m y ε - ((k + 2 * (S : ℤ) * m : ℤ) * Real.pi - y.1) *
            (1 + ε * (-1 : ℝ) ^ (k + 2 * (S : ℤ) * m) * lam / F y.2)| ≤ C₁ * ε ^ 2)) := by
  obtain ⟨V₀, ε₁, C₀, C₁, _, _, _, h₀, hpers₀, hC₁, _, _, _, hbd_sq₀, _, _, _, _⟩ :=
    singleOsc_slowManifold_theorem (k := k) hF hlam hr hUs hFne hK₀_comp hK₀_sub
  rcases hpers₀ with ⟨hV₀_open, hK₀_subV, hV₀_subU, hε₁_pos, _, hC₀_nn,
    hh₀_cd, hh₀_zero, _, hh₀_pde, hh₀_dist⟩
  obtain ⟨R₀, hR₀⟩ := hK₀_comp.exists_bound_of_continuousOn continuous_fst.continuousOn
  let R : ℝ := max R₀ 0
  have hK₀_bd : ∀ y ∈ K₀, |y.1| ≤ R := fun y hy ↦ by
    have hle : |y.1| ≤ R₀ := by simpa only [Real.norm_eq_abs] using hR₀ y hy
    exact hle.trans (le_max_left R₀ 0)
  let S : ℕ := Nat.floor (R / Real.pi) + 1
  have hR_lt : R < (S : ℝ) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (by dsimp only [S]; push_cast; exact Nat.lt_floor_add_one _)
  let sh : ℤ → ((ℝ × ℝ) ≃ₜ (ℝ × ℝ)) := fun m ↦
    omegaShiftHomeo (((2 * (S : ℤ) * m : ℤ) : ℝ) * Real.pi)
  let V : ℤ → Set (ℝ × ℝ) := fun m ↦ sh m '' V₀
  let K : ℤ → Set (ℝ × ℝ) := fun m ↦ sh m '' K₀
  let h : ℤ → (ℝ × ℝ) → ℝ → ℝ := fun m y ε ↦ h₀ ((sh m).symm y) ε
  have hmem_iff : ∀ (m : ℤ) (A : Set (ℝ × ℝ)) (y : ℝ × ℝ), y ∈ sh m '' A ↔ (sh m).symm y ∈ A :=
    fun m A y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hx ↦ ⟨(sh m).symm y, hx, (sh m).apply_symm_apply y⟩⟩
  have hV_subU : ∀ m : ℤ, V m ⊆ Us := fun m y ⟨x, hx, hxy⟩ ↦ by
    rw [← hxy]
    simpa [sh, omegaShiftHomeo_apply, mul_assoc] using hUs_shift x (hV₀_subU hx) ((S : ℤ) * m)
  have hcrit_shift : ∀ m : ℤ, ∀ y : ℝ × ℝ,
      singleOscCriticalGraph k ((sh m).symm y) =
        singleOscCriticalGraph (k + 2 * (S : ℤ) * m) y := fun m y ↦ by
    simp only [singleOscCriticalGraph, sh, omegaShiftHomeo_symm_apply]; push_cast; ring
  have hfast_shift : ∀ m : ℤ, ∀ ω : ℝ, ∀ y : ℝ × ℝ, ∀ ε : ℝ,
      singleOscFast F ω y ε = singleOscFast F ω ((sh m).symm y) ε := fun m ω y ε ↦ by
    simp only [singleOscFast, sh, omegaShiftHomeo_symm_apply]
    congr 2
    have heq : y.1 + ω = (y.1 - ((2 * (S : ℤ) * m : ℤ) : ℝ) * Real.pi + ω) +
        ((2 * (S : ℤ) * m : ℤ) : ℝ) * Real.pi := by ring
    rw [heq, Real.sin_add_int_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * (S : ℤ) * m) = 1 := by
      simpa [mul_assoc] using neg_one_zpow_add_two_mul 0 ((S : ℤ) * m)
    rw [hpow, one_mul]
  have hpers_m : ∀ m : ℤ, IsPersistingSlowManifold (singleOscFast F) (singleOscSlow lam)
      Set.univ Us (K m) Set.univ (singleOscCriticalGraph (k + 2 * (S : ℤ) * m))
      r (V m) ε₁ C₀ (h m) := fun m ↦ by
    have hpair_cd : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun p : (ℝ × ℝ) × ℝ ↦ ((sh m).symm p.1, p.2)) :=
      (((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).comp contDiff_fst).prodMk
        contDiff_snd
    have hhm_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun p : (ℝ × ℝ) × ℝ ↦ h m p.1 p.2) (V m ×ˢ Metric.ball (0 : ℝ) ε₁) :=
      hh₀_cd.comp hpair_cd.contDiffOn (fun p hp ↦ ⟨(hmem_iff m V₀ p.1).mp hp.1, hp.2⟩)
    refine ⟨(sh m).isOpenMap _ hV₀_open, Set.image_mono hK₀_subV, hV_subU m, hε₁_pos,
      subset_univ _, hC₀_nn, hhm_cd, fun y hy ↦ ?_, fun _ _ _ _ ↦ mem_univ _,
      fun y hy ε hε ↦ ?_, fun y hy ε hε ↦ ?_⟩
    · rw [← hcrit_shift m y]; exact hh₀_zero _ ((hmem_iff m V₀ y).mp hy)
    · have hsymm_mem : (sh m).symm y ∈ V₀ := (hmem_iff m V₀ y).mp hy
      have hh₀_diff : DifferentiableAt ℝ (fun y' ↦ h₀ y' ε) ((sh m).symm y) :=
        ((hh₀_cd.contDiffAt ((hV₀_open.prod Metric.isOpen_ball).mem_nhds
          ⟨hsymm_mem, hε⟩)).differentiableAt (by positivity)).comp ((sh m).symm y)
          ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ε _)).differentiableAt
      have hsh_fd : HasFDerivAt (fun y' : ℝ × ℝ ↦ (sh m).symm y')
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) y := by
        have h1 : HasFDerivAt (fun y' : ℝ × ℝ ↦ y'.1 - ((2 * (S : ℤ) * m : ℤ) : ℝ) * Real.pi)
            (ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
          simpa only [sub_zero] using
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)).fun_sub
              (hasFDerivAt_const (((2 * (S : ℤ) * m : ℤ) : ℝ) * Real.pi) y)
        exact (h1.prodMk hasFDerivAt_snd).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl)
      have hfd_eq : fderiv ℝ (fun y' ↦ h m y' ε) y =
          fderiv ℝ (fun y' ↦ h₀ y' ε) ((sh m).symm y) := by
        have hcomp := (hh₀_diff.hasFDerivAt.comp y hsh_fd).fderiv
        simpa [h, Function.comp_def] using hcomp
      have hpde₀ := hh₀_pde ((sh m).symm y) hsymm_mem ε hε
      simp only [invarianceResidualPDE_apply] at hpde₀ ⊢
      rw [hfd_eq, hfast_shift m]
      simpa [h, singleOscSlow] using hpde₀
    · rw [← hcrit_shift m y]
      exact hh₀_dist ((sh m).symm y) ((hmem_iff m V₀ y).mp hy) ε hε
  refine ⟨S, ε₁, C₀, C₁, V, K, h, Nat.succ_le_succ (Nat.zero_le _), hε₁_pos, hC₀_nn, hC₁,
    fun m ↦ ⟨(sh m).isOpenMap _ hV₀_open, Set.image_mono hK₀_subV, hV_subU m,
      hK₀_comp.image (sh m).continuous, isSimplyConnected_image_homeomorph (sh m) hK₀_sc⟩,
    hpers_m, fun ε hε hε_ne ↦ ⟨?_, ?_, ?_⟩⟩
  · intro m₁ m₂ hne
    rw [Set.disjoint_left]
    rintro p ⟨⟨y₁, hy₁, hpy₁⟩, _⟩ ⟨⟨y₂, hy₂, hpy₂⟩, _⟩
    have hfst : y₁.1 + ((2 * (S : ℤ) * m₁ : ℤ) : ℝ) * Real.pi =
        y₂.1 + ((2 * (S : ℤ) * m₂ : ℤ) : ℝ) * Real.pi :=
      congrArg Prod.fst (hpy₁.trans hpy₂.symm)
    have hdiff : y₁.1 - y₂.1 = ((2 * (S : ℤ) * (m₂ - m₁) : ℤ) : ℝ) * Real.pi := by
      push_cast at hfst ⊢; linarith
    have hle_2R : |y₁.1 - y₂.1| ≤ 2 * R := by
      calc |y₁.1 - y₂.1| ≤ |y₁.1| + |y₂.1| := abs_sub _ _
        _ ≤ R + R := add_le_add (hK₀_bd y₁ hy₁) (hK₀_bd y₂ hy₂)
        _ = 2 * R := by ring
    have habs_ge1 : (1 : ℝ) ≤ |(m₂ - m₁ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne.symm)
    have hge : 2 * (S : ℝ) * Real.pi ≤ |y₁.1 - y₂.1| := by
      rw [hdiff, abs_mul, abs_of_pos Real.pi_pos]
      push_cast
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Nat.cast_nonneg S)]
      calc 2 * (S : ℝ) * Real.pi = 2 * (S : ℝ) * 1 * Real.pi := by ring
        _ ≤ 2 * (S : ℝ) * |(m₂ - m₁ : ℝ)| * Real.pi := by gcongr
    linarith
  · intro m
    rcases hpers_m m with ⟨hVm_open, hKm_subV, _, _, _, _, hhm_cd, _, _, hhm_pde, _⟩
    have hk1 : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
    have hslice_cd : ContDiffOn ℝ (r + 1 : ℕ∞) (fun y ↦ h m y ε) (V m) :=
      (hhm_cd.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
        (fun y hy ↦ ⟨hy, hε⟩)).of_le (le_of_eq (by push_cast; rfl))
    have hslice_cont : ContinuousOn (fun y ↦ h m y ε) (K m) :=
      hslice_cd.continuousOn.mono hKm_subV
    exact ⟨isCompact_partialGraphSet (hK₀_comp.image (sh m).continuous) hslice_cont,
      (isSimplyConnected_partialGraphSet_iff hslice_cont).mpr
        (isSimplyConnected_image_homeomorph (sh m) hK₀_sc),
      (isCkInvariantSubmanifold_slowFastField_iff hk1 isOpen_univ hVm_open hε_ne
        hslice_cd (fun _ _ ↦ mem_univ _)).mpr (fun y hy ↦ hhm_pde y hy ε hε)⟩
  · intro m y hy
    have hbd := hbd_sq₀ ((sh m).symm y) ((hmem_iff m K₀ y).mp hy) ε hε
    have hpow : (-1 : ℝ) ^ (k + 2 * (S : ℤ) * m) = (-1 : ℝ) ^ k := by
      simpa [mul_assoc] using neg_one_zpow_add_two_mul k ((S : ℤ) * m)
    have hrew : ((k + 2 * (S : ℤ) * m : ℤ) * Real.pi - y.1) =
        (k * Real.pi - ((sh m).symm y).1) := by
      simp only [sh, omegaShiftHomeo_symm_apply]; push_cast; ring
    rw [hpow, hrew]
    exact hbd

/-- Relative-position inequality on an attracting branch: when $(-1)^{k+1} F(\theta) < 0$,
$\lambda > 0$, $\epsilon > 0$, and $k\pi - \Omega \neq 0$, the first-order slow manifold
approximation lies strictly farther from $\omega = 0$ than $k\pi - \Omega$. -/
theorem singleOsc_firstOrder_abs_gt_of_attracting {F : ℝ → ℝ} {lam ε : ℝ} {k : ℤ} {y : ℝ × ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hne : k * Real.pi - y.1 ≠ 0)
    (hattr : (-1 : ℝ) ^ (k + 1) * F y.2 < 0) :
    |k * Real.pi - y.1| < |singleOscCriticalGraph k y + ε * singleOscFirstOrder F lam k y| := by
  have hpos_prod : 0 < (-1 : ℝ) ^ k * F y.2 := by rw [neg_one_zpow_succ] at hattr; linarith
  have hFy_ne : F y.2 ≠ 0 := fun h0 ↦ by simp [h0] at hpos_prod
  have hterm_pos : 0 < ε * (-1 : ℝ) ^ k * lam / F y.2 := by
    have heq : ε * (-1 : ℝ) ^ k * lam / F y.2 =
        (ε * lam) * (((-1 : ℝ) ^ k * F y.2) / (F y.2) ^ 2) := by field_simp [hFy_ne]
    rw [heq]
    exact mul_pos (mul_pos hε hlam) (div_pos hpos_prod (sq_pos_of_ne_zero hFy_ne))
  have hfac : singleOscCriticalGraph k y + ε * singleOscFirstOrder F lam k y =
      (k * Real.pi - y.1) * (1 + ε * (-1 : ℝ) ^ k * lam / F y.2) := by
    simp only [singleOscCriticalGraph, singleOscFirstOrder]; ring
  rw [hfac, abs_mul, abs_of_pos (show 0 < 1 + ε * (-1 : ℝ) ^ k * lam / F y.2 by linarith)]
  exact lt_mul_of_one_lt_right (abs_pos.mpr hne) (by linarith)

/-- Relative-position inequality on a repelling branch: when $(-1)^{k+1} F(\theta) > 0$,
$\lambda > 0$, $\epsilon > 0$, $\epsilon\lambda < 2|F(\theta)|$, and $k\pi - \Omega \neq 0$,
the first-order slow manifold approximation lies strictly closer to $\omega = 0$ than
$k\pi - \Omega$. -/
theorem singleOsc_firstOrder_abs_lt_of_repelling {F : ℝ → ℝ} {lam ε : ℝ} {k : ℤ} {y : ℝ × ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hne : k * Real.pi - y.1 ≠ 0)
    (hrep : 0 < (-1 : ℝ) ^ (k + 1) * F y.2) (hsmall : ε * lam < 2 * |F y.2|) :
    |singleOscCriticalGraph k y + ε * singleOscFirstOrder F lam k y| < |k * Real.pi - y.1| := by
  have hneg_prod : (-1 : ℝ) ^ k * F y.2 < 0 := by rw [neg_one_zpow_succ] at hrep; linarith
  have hFy_ne : F y.2 ≠ 0 := fun h0 ↦ by simp [h0] at hneg_prod
  let a : ℝ := ε * (-1 : ℝ) ^ k * lam / F y.2
  have ha_neg : a < 0 := by
    have heq : a = (ε * lam) * (((-1 : ℝ) ^ k * F y.2) / (F y.2) ^ 2) := by
      dsimp only [a]; field_simp [hFy_ne]
    rw [heq]
    exact mul_neg_of_pos_of_neg (mul_pos hε hlam)
      (div_neg_of_neg_of_pos hneg_prod (sq_pos_of_ne_zero hFy_ne))
  have ha_abs_lt : |a| < 2 := by
    have heq : |a| = ε * lam / |F y.2| := by
      dsimp only [a]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hε, abs_zpow, abs_neg, abs_one, one_zpow,
        abs_of_pos hlam, mul_one]
    rw [heq, div_lt_iff₀ (abs_pos.mpr hFy_ne)]
    exact hsmall
  have habs_one_add : |1 + a| < 1 := by
    rw [abs_of_neg ha_neg] at ha_abs_lt; rw [abs_lt]; constructor <;> linarith
  have hfac : singleOscCriticalGraph k y + ε * singleOscFirstOrder F lam k y =
      (k * Real.pi - y.1) * (1 + a) := by
    simp only [singleOscCriticalGraph, singleOscFirstOrder, a]; ring
  rw [hfac, abs_mul]
  exact mul_lt_of_lt_one_right (abs_pos.mpr hne) habs_one_add

/-- **Counterexample to the unshifted slow-flow formula** at $k = 1$, $F \equiv 1$, $\lambda = 1$,
$\Omega(0) = 0$, $t = 0$: both the exact singular-limit orbit $(\pi e^{-t}, \pi(1 - e^{-t}), t)$,
every persisting slow manifold containing $(0, 0)$, and the exact full-ODE trajectory
$(0, (\pi, t))$ ($\epsilon \neq 0$) violate the unshifted formulas
$\Omega(t) = k\pi + \Omega(0)e^{-\lambda t} + O(\epsilon)$ and
$\omega(t) = -\Omega(0)e^{-\lambda t} + O(\epsilon)$ by an $\epsilon$-independent error $\pi > 0$.
-/
theorem theorem1_slowFlow_formula_counterexample :
    let F : ℝ → ℝ := fun _ ↦ 1
    let lam : ℝ := 1
    let k : ℤ := 1
    let Ω₀ : ℝ → ℝ := fun t ↦ Real.pi * (1 - Real.exp (-t))
    let ω₀ : ℝ → ℝ := fun t ↦ Real.pi * Real.exp (-t)
    (ContDiff ℝ (⊤ : ℕ∞) F ∧ 0 < lam ∧ (∀ y : ℝ × ℝ, F y.2 ≠ 0)) ∧
    (Ω₀ 0 = 0 ∧
      (∀ t : ℝ, singleOscFast F (ω₀ t) (Ω₀ t, t) 0 = 0 ∧
        HasDerivAt (fun s ↦ (Ω₀ s, s)) (singleOscSlow lam (ω₀ t) (Ω₀ t, t) 0) t) ∧
      |Ω₀ 0 - ((k : ℝ) * Real.pi + Ω₀ 0 * Real.exp (-lam * 0))| = Real.pi ∧
      |ω₀ 0 - (-Ω₀ 0 * Real.exp (-lam * 0))| = Real.pi) ∧
    (∀ {r : ℕ} {Vs : Set (ℝ × ℝ)} {ε₀ C₀ : ℝ} {h : (ℝ × ℝ) → ℝ → ℝ},
      IsPersistingSlowManifold (singleOscFast F) (singleOscSlow lam)
        Set.univ Set.univ {((0 : ℝ), (0 : ℝ))} Set.univ
        (singleOscCriticalGraph k) r Vs ε₀ C₀ h →
      (¬ ∃ C ≥ 0, ∃ ε₁ > 0, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ε ≠ 0 →
        |(0 : ℝ) - ((k : ℝ) * Real.pi + (0 : ℝ) * Real.exp (-lam * 0))| ≤ C * |ε|) ∧
      (¬ ∃ C ≥ 0, ∃ ε₁ > 0, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ε ≠ 0 →
        |h (0, 0) ε - (-(0 : ℝ) * Real.exp (-lam * 0))| ≤ C * |ε|)) ∧
    (∀ ε : ℝ, ε ≠ 0 → ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), (Real.pi, s)))
        (slowFastField (singleOscFast F) (singleOscSlow lam) ε (0, (Real.pi, t))) t ∧
      |Real.pi - ((k : ℝ) * Real.pi + Real.pi * Real.exp (-lam * t))| =
        Real.pi * Real.exp (-t) ∧
      |(0 : ℝ) - (-Real.pi * Real.exp (-lam * t))| = Real.pi * Real.exp (-t)) := by
  intro F lam k Ω₀ ω₀
  refine ⟨⟨contDiff_const, zero_lt_one, fun _ ↦ one_ne_zero⟩, ?_, ?_, ?_⟩
  · refine ⟨by simp [Ω₀], fun t ↦ ⟨?_, ?_⟩,
      by simp [Ω₀, k, lam, abs_of_pos Real.pi_pos],
      by simp [Ω₀, ω₀, lam, abs_of_pos Real.pi_pos]⟩
    · have hsum : Ω₀ t + ω₀ t = Real.pi := by dsimp only [Ω₀, ω₀]; ring
      simp [singleOscFast, F, hsum, Real.sin_pi]
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have hΩ : HasDerivAt Ω₀ (lam * ω₀ t) t := by
        have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).const_mul Real.pi
        convert h1 using 1; dsimp only [lam, ω₀]; ring
      exact hΩ.prodMk (hasDerivAt_id' t)
  · intro r Vs ε₀ C₀ h hpers
    rcases hpers with ⟨_, h0_sub, _, hε₀_pos, _, hC₀_nn, _, _, _, _, hh_dist⟩
    constructor
    · rintro ⟨C, hC_nn, ε₁, hε₁_pos, hbd⟩
      let ε : ℝ := min (ε₁ / 2) (Real.pi / (2 * (C + 1)))
      have hε_pos : 0 < ε := lt_min (half_pos hε₁_pos) (div_pos Real.pi_pos (by linarith))
      have hε_ball : ε ∈ Metric.ball (0 : ℝ) ε₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε₁_pos)
      have hle := hbd ε hε_ball hε_pos.ne'
      simp only [k, lam, Int.cast_one, one_mul, zero_mul, add_zero, zero_sub, abs_neg,
        abs_of_pos Real.pi_pos, abs_of_pos hε_pos] at hle
      have hlt : C * ε < Real.pi := by
        calc C * ε ≤ C * (Real.pi / (2 * (C + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nn
          _ < (C + 1) * (Real.pi / (2 * (C + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one C) (div_pos Real.pi_pos (by linarith))
          _ = Real.pi / 2 := by field_simp
          _ < Real.pi := half_lt_self Real.pi_pos
      linarith
    · rintro ⟨C, hC_nn, ε₁, hε₁_pos, hbd⟩
      let ε : ℝ := min (min (ε₀ / 2) (ε₁ / 2)) (Real.pi / (2 * (C + C₀ + 1)))
      have hε_pos : 0 < ε :=
        lt_min (lt_min (half_pos hε₀_pos) (half_pos hε₁_pos)) (div_pos Real.pi_pos (by linarith))
      have hε_b0 : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀_pos)
      have hε_b1 : ε ∈ Metric.ball (0 : ℝ) ε₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₁_pos)
      have h1 := hh_dist (0, 0) (h0_sub rfl) ε hε_b0
      simp only [Real.norm_eq_abs, singleOscCriticalGraph_apply, k, Int.cast_one, one_mul,
        sub_zero, abs_of_pos hε_pos] at h1
      have h2 := hbd ε hε_b1 hε_pos.ne'
      simp only [lam, neg_zero, zero_mul, sub_zero, abs_of_pos hε_pos] at h2
      have htri := abs_sub_le (0 : ℝ) (h (0, 0) ε) Real.pi
      simp only [zero_sub, abs_neg, abs_of_pos Real.pi_pos] at htri
      have hlt : (C + C₀) * ε < Real.pi := by
        calc (C + C₀) * ε ≤ (C + C₀) * (Real.pi / (2 * (C + C₀ + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          _ < (C + C₀ + 1) * (Real.pi / (2 * (C + C₀ + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one _) (div_pos Real.pi_pos (by linarith))
          _ = Real.pi / 2 := by field_simp
          _ < Real.pi := half_lt_self Real.pi_pos
      linarith
  · intro ε _ t
    refine ⟨?_, ?_, ?_⟩
    · simp only [slowFastField_apply, singleOscFast_apply, singleOscSlow_apply, F, lam,
        add_zero, Real.sin_pi, neg_zero, zero_mul, smul_zero, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).prodMk
        ((hasDerivAt_const t Real.pi).prodMk (hasDerivAt_id' t))
    · have heq : Real.pi - ((k : ℝ) * Real.pi + Real.pi * Real.exp (-lam * t)) =
          -(Real.pi * Real.exp (-t)) := by
        simp only [k, lam, Int.cast_one, one_mul, neg_one_mul]; ring
      rw [heq, abs_neg, abs_of_pos (mul_pos Real.pi_pos (Real.exp_pos _))]
    · have heq : (0 : ℝ) - (-Real.pi * Real.exp (-lam * t)) = Real.pi * Real.exp (-t) := by
        simp only [lam, neg_one_mul]; ring
      rw [heq, abs_of_pos (mul_pos Real.pi_pos (Real.exp_pos _))]

end SlowManifoldTheorem

/-! ### Fast layer heteroclinic dynamics -/

section FastLayerDynamics

/-- **Exact heteroclinic fast layer orbits**: for any branch $k \in \mathbb{Z}$, fixed slow
coordinates $(\Omega, \theta)$, and $c \in \mathbb{R}$, the explicit orbit
$\omega(\tau) = k\pi - \Omega + 2\arctan(c e^{-((-1)^k F(\theta))\tau})$
solves the critical fast layer ODE $\omega'(\tau) = -\sin(\Omega + \omega(\tau)) F(\theta)$
and `Dynamics.slowFastRescale ... 0` for all $\tau \in \mathbb{R}$. When $k$ is fast-repelling
($(-1)^{k+1} F(\theta) > 0$) and $c \neq 0$, the orbit is strictly monotone, connects
$k\pi - \Omega$ as $\tau \to -\infty$ to the adjacent attracting critical manifold
$(k \pm 1)\pi - \Omega$ as $\tau \to +\infty$, and produces an exact net phase jump $\pm\pi$. -/
theorem singleOsc_fastLayer_heteroclinic (F : ℝ → ℝ) (lam : ℝ) (k : ℤ) (Ω θ c : ℝ) :
    let ω : ℝ → ℝ :=
      fun τ ↦ k * Real.pi - Ω + 2 * Real.arctan (c * Real.exp (-((-1 : ℝ) ^ k * F θ) * τ))
    (∀ τ : ℝ, HasDerivAt ω (-Real.sin (Ω + ω τ) * F θ) τ) ∧
    (∀ τ : ℝ, HasDerivAt (fun s ↦ (ω s, (Ω, θ)))
      (slowFastRescale (singleOscFast F) (singleOscSlow lam) 0 (ω τ, (Ω, θ))) τ) ∧
    (0 < (-1 : ℝ) ^ (k + 1) * F θ →
      Tendsto ω atBot (𝓝 (singleOscCriticalGraph k (Ω, θ))) ∧
      (0 < c →
        StrictMono ω ∧
        (-1 : ℝ) ^ ((k + 1) + 1) * F θ < 0 ∧
        Tendsto ω atTop (𝓝 (singleOscCriticalGraph (k + 1) (Ω, θ))) ∧
        (Ω + singleOscCriticalGraph (k + 1) (Ω, θ)) -
          (Ω + singleOscCriticalGraph k (Ω, θ)) = Real.pi) ∧
      (c < 0 →
        StrictAnti ω ∧
        (-1 : ℝ) ^ ((k - 1) + 1) * F θ < 0 ∧
        Tendsto ω atTop (𝓝 (singleOscCriticalGraph (k - 1) (Ω, θ))) ∧
        (Ω + singleOscCriticalGraph (k - 1) (Ω, θ)) -
          (Ω + singleOscCriticalGraph k (Ω, θ)) = -Real.pi)) := by
  intro ω
  let α : ℝ := (-1 : ℝ) ^ k * F θ
  have hderiv : ∀ τ : ℝ, HasDerivAt ω (-Real.sin (Ω + ω τ) * F θ) τ := fun τ ↦ by
    let u : ℝ := c * Real.exp (-α * τ)
    have hexp : HasDerivAt (fun s ↦ c * Real.exp (-α * s)) (-α * u) τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) τ := by
        simpa using (hasDerivAt_id' τ).const_mul (-α)
      convert (hlin.exp).const_mul c using 1; dsimp only [u]; ring
    have harctan : HasDerivAt (fun s ↦ Real.arctan (c * Real.exp (-α * s)))
        ((1 / (1 + u ^ 2)) * (-α * u)) τ := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan u).comp τ hexp
    have hω : HasDerivAt ω (2 * ((1 / (1 + u ^ 2)) * (-α * u))) τ := by
      simpa only [ω, α] using (harctan.const_mul 2).const_add (k * Real.pi - Ω)
    refine hω.congr_deriv ?_
    have harg : Ω + ω τ = 2 * Real.arctan u + k * Real.pi := by dsimp only [ω, u, α]; ring
    rw [harg, Real.sin_add_int_mul_pi, sin_two_mul_arctan]
    dsimp only [α]
    ring
  refine ⟨hderiv, fun τ ↦ ?_, fun hrep ↦ ?_⟩
  · simp only [slowFastRescale_apply, singleOscFast_apply, zero_smul]
    exact (hderiv τ).prodMk (hasDerivAt_const τ (Ω, θ))
  · have hnegα_pos : 0 < -α := by dsimp only [α]; rw [neg_one_zpow_succ] at hrep; linarith
    have hbot : Tendsto ω atBot (𝓝 (singleOscCriticalGraph k (Ω, θ))) := by
      have hmul : Tendsto (fun τ : ℝ ↦ -α * τ) atBot atBot :=
        tendsto_id.const_mul_atBot hnegα_pos
      have hu : Tendsto (fun τ : ℝ ↦ c * Real.exp (-α * τ)) atBot (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp hmul).const_mul c
      have harc : Tendsto (fun τ : ℝ ↦ Real.arctan (c * Real.exp (-α * τ))) atBot (𝓝 0) := by
        simpa only [Function.comp_def, Real.arctan_zero] using
          (Real.continuous_arctan.tendsto 0).comp hu
      simpa only [ω, α, singleOscCriticalGraph_apply, mul_zero, add_zero] using
        (harc.const_mul 2).const_add (k * Real.pi - Ω)
    have htop_exp : Tendsto (fun τ : ℝ ↦ Real.exp (-α * τ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hnegα_pos)
    refine ⟨hbot, fun hc_pos ↦ ?_, fun hc_neg ↦ ?_⟩
    · refine ⟨fun τ₁ τ₂ hlt ↦ ?_, by rw [neg_one_zpow_succ]; linarith, ?_,
        by simp only [singleOscCriticalGraph_apply]; push_cast; ring⟩
      · have h1 := Real.arctan_strictMono (mul_lt_mul_of_pos_left
          (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hnegα_pos)) hc_pos)
        dsimp only [ω, α]; linarith
      · have harc : Tendsto (fun τ : ℝ ↦ Real.arctan (c * Real.exp (-α * τ))) atTop
            (𝓝 (Real.pi / 2)) := by
          simpa only [Function.comp_def] using
            (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
              (htop_exp.const_mul_atTop hc_pos)
        have htarget : k * Real.pi - Ω + 2 * (Real.pi / 2) =
            singleOscCriticalGraph (k + 1) (Ω, θ) := by
          simp only [singleOscCriticalGraph_apply]; push_cast; ring
        simpa only [ω, α, htarget] using (harc.const_mul 2).const_add (k * Real.pi - Ω)
    · refine ⟨fun τ₁ τ₂ hlt ↦ ?_, ?_, ?_,
        by simp only [singleOscCriticalGraph_apply]; push_cast; ring⟩
      · have h1 := Real.arctan_strictMono (mul_lt_mul_of_neg_left
          (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hnegα_pos)) hc_neg)
        dsimp only [ω, α]; linarith
      · rw [sub_add_cancel]; rw [neg_one_zpow_succ] at hrep; linarith
      · have harc : Tendsto (fun τ : ℝ ↦ Real.arctan (c * Real.exp (-α * τ))) atTop
            (𝓝 (-(Real.pi / 2))) := by
          simpa only [Function.comp_def] using
            (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
              (htop_exp.const_mul_atTop_of_neg hc_neg)
        have htarget : k * Real.pi - Ω + 2 * -(Real.pi / 2) =
            singleOscCriticalGraph (k - 1) (Ω, θ) := by
          simp only [singleOscCriticalGraph_apply]; push_cast; ring
        simpa only [ω, α, htarget] using (harc.const_mul 2).const_add (k * Real.pi - Ω)

end FastLayerDynamics

/-! ### Non-vacuity intended-domain witness -/

section IntendedDomainWitness

/-- **Intended-domain non-vacuity witness**: instantiates `singleOsc_slowManifold_theorem` on
$F(\theta) = \cos(100\theta)$, $\lambda = 1$, $k = 0$, $r = 1$,
$U_s = \mathbb{R} \times (-\pi/200, \pi/200)$, and compact convex (hence simply connected)
$K_s = [-1, 1] \times [-\pi/400, \pi/400]$, yielding a persisting attracting $C^2$-invariant
compact simply connected slow manifold with explicit $O(\epsilon^2)$ Taylor expansion. -/
theorem singleOsc_cosine_intendedDomain_witness :
    let F : ℝ → ℝ := fun θ ↦ Real.cos (100 * θ)
    let Us : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo (-(Real.pi / 200)) (Real.pi / 200)
    let Ks : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-(Real.pi / 400)) (Real.pi / 400)
    ∃ (Vs : Set (ℝ × ℝ)) (ε₁ C₀ C₁ μ Cattr δ : ℝ) (h : (ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (singleOscFast F) (singleOscSlow 1)
        Set.univ Us Ks Set.univ (singleOscCriticalGraph 0) 1 Vs ε₁ C₀ h ∧
      HasFastAttractingDecay (singleOscFast F) (singleOscSlow 1)
        Set.univ Vs h ε₁ μ Cattr δ ∧
      0 ≤ C₁ ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (ε ≠ 0 →
          IsCkInvariantSubmanifold (2 : ℕ∞) (Set.univ ×ˢ Vs)
            (partialGraphSet Vs (fun y ↦ h y ε)) (Module.finrank ℝ (ℝ × ℝ))
            (slowFastField (singleOscFast F) (singleOscSlow 1) ε))) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |h y ε - (-y.1) * (1 + ε / Real.cos (100 * y.2))| ≤ C₁ * ε ^ 2) := by
  intro F Us Ks
  have hF : ContDiff ℝ ((1 + 2 : ℕ) : WithTop ℕ∞) F :=
    (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hFpos : ∀ y ∈ Us, 0 < F y.2 := fun y hy ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hattr : ∀ y ∈ Us, (-1 : ℝ) ^ ((0 : ℤ) + 1) * F y.2 < 0 := fun y hy ↦ by
    simpa only [zero_add, zpow_one, neg_one_mul, neg_lt_zero] using hFpos y hy
  have hKs_sub : Ks ⊆ Us := fun y hy ↦
    ⟨mem_univ _, by linarith [hy.2.1, Real.pi_pos], by linarith [hy.2.2, Real.pi_pos]⟩
  have hKs_sc : IsSimplyConnected Ks :=
    Convex.isSimplyConnected ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc _ _))
      ⟨(0, 0), ⟨by norm_num, by norm_num⟩,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  obtain ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hC₁, _, hfield, htop, hbd, _, hattr_imp, _, _⟩ :=
    singleOsc_slowManifold_theorem (k := 0) (r := 1) hF zero_lt_one le_rfl
      (isOpen_univ.prod isOpen_Ioo) (fun y hy ↦ (hFpos y hy).ne')
      (isCompact_Icc.prod isCompact_Icc) hKs_sub
  refine ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hattr_imp hattr, hC₁, fun ε hε ↦ ?_,
    fun y hy ε hε ↦ ?_⟩
  · rcases htop ε hε with ⟨hcomp, _, hsc_iff⟩
    exact ⟨hcomp, hsc_iff.mpr hKs_sc, fun hε_ne ↦ by
      simpa only [Nat.cast_one, one_add_one_eq_two] using hfield ε hε hε_ne⟩
  · simpa only [Int.cast_zero, zero_mul, zero_sub, zpow_zero, mul_one, F] using hbd y hy ε hε

end IntendedDomainWitness

end Papers.arxiv_2108_07423
