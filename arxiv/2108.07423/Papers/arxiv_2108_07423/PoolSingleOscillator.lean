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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Single Adaptive Frequency Oscillator with Negative Feedback and Amplitude Adaptation

Formalization of Section 4.2 of Ludovic Righetti, Jonas Buchli, and Auke J. Ijspeert,
*Slow-fast dynamics of strongly coupled adaptive frequency oscillators* (`arXiv:2108.07423`,
DOI `10.1137/20m1357755`):

1. **ODE and slow-fast transformation** (`poolSinglePhaseField`, `poolSingleFast`,
   `poolSingleSlow`, `finrank_poolSingle_phaseSpace`,
   `hasDerivAt_poolSinglePhaseField_iff_poolSingle`): coordinate change $\Omega = \phi - \omega$
   with $K = \epsilon^{-1}$ in $\mathbb{R}^4$.
2. **Critical manifolds and 4D spectrum** (`poolSinglePiGraph`, `poolSinglePiFirstOrder`,
   `poolSingleFGraph`, `poolSingle_fderiv_fast_at_pi`, `poolSingle_fderiv_fast_at_F`,
   `poolSingle_fullJacobian_F_eigenvector`): fast-layer fixed points, exact derivatives, 4D
   spectrum $\{0, -\alpha \sin^2(\Omega + \omega)\}$, and normal hyperbolicity criteria.
3. **Persistence and infinite families** (`poolSingle_slowManifold_pi_attracting`,
   `poolSingle_slowManifold_pi_repelling`, `poolSingle_slowManifold_F_attracting`,
   `poolSingle_slowManifold_F_repelling`, `poolSingle_exists_infinitely_many_pi`,
   `poolSingle_exists_infinitely_many_F`): persistence via Fenichel persistence
   (`Dynamics.fenichel_slowManifold_persistence`), uniform $O(\epsilon^2)$ expansions on
   $M_{\pi,\epsilon}^\pm$, uniform $\alpha \cos(\Omega + \omega) = I(\theta) + O(\epsilon)$ on
   $M_{F,\epsilon}$, exponential decay, and uniform-$\epsilon_1$ infinite disjoint families.
4. **Critical orbits and witness** (`poolSingle_pi_reduced_alpha_deriv`,
   `poolSingle_pi_slowFlow_tracking`, `poolSingle_F_reduced_flow`, `poolSingle_cosine_witness`):
   reduced flows, repaired $O(\epsilon)$ tracking, and $I(\theta) = 2\cos(30\theta)$ witness.

All declarations in this module—including the persistence theorems proved via
`Dynamics.fenichel_slowManifold_persistence` from
`PaperLib.Dynamics.SingularPerturbation.Persistence`—depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Source: `pooloscill.tex` (`arXiv:2108.07423`, Section 4.2,
  lines 631–715): Eqs. (48)–(51), Theorem 2, Sections 4.2.1–4.2.4.
* Formalization notes: lines 665–666 repeat the unshifted integration constant
  $\Omega(t) = k\pi + \Omega(0) e^{-\lambda t} + O(\epsilon)$ and
  $\omega(t) = -\Omega(0) e^{-\lambda t} + O(\epsilon)$ (false at $t = 0$ when $k \ne 0$);
  `poolSingle_pi_slowFlow_tracking` proves the repaired shifted formula. Line 682 writes
  $-n 2\pi$ where line 679 writes $+n 2\pi$; `poolSingle_F_reduced_flow` follows the $+2n\pi$
  convention of line 679 consistently.
-/

public section

namespace Papers.arxiv_2108_07423

open Set Filter Topology Metric Asymptotics Dynamics

/-! ### Private arithmetic, projection, and shift-symmetry helpers -/

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_zpow]; norm_num

private lemma neg_one_zpow_add_two_mul (k m : ℤ) : (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num

private lemma hasDerivAt_proj_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s, g s)) (a, b) t) : HasDerivAt f a t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_proj_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s, g s)) (a, b) t) : HasDerivAt g b t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h

private def shiftOmega (c : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (y.1 + c, y.2.1, y.2.2)

private def shiftOmegaHomeomorph (c : ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun := shiftOmega c
  invFun := shiftOmega (-c)
  left_inv y := by ext <;> simp [shiftOmega]
  right_inv y := by ext <;> simp [shiftOmega]
  continuous_toFun :=
    (continuous_fst.add continuous_const).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun :=
    (continuous_fst.add continuous_const).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))

private lemma hasFDerivAt_shiftOmega (c : ℝ) (y : ℝ × ℝ × ℝ) :
    HasFDerivAt (shiftOmega c) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) y := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1 + c)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) y :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).add_const c
  refine (h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := y))).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b, d⟩; simp

private lemma contDiff_shiftOmega (c : ℝ) : ContDiff ℝ ⊤ (shiftOmega c) :=
  (contDiff_fst.add contDiff_const).prodMk contDiff_snd

/-! ### Single-oscillator feedback ODE and slow-fast system -/

section Definitions

/-- Feedback error signal $F(t) = I(t) - \alpha \cos\phi$ for a single oscillator with feedback. -/
@[expose] noncomputable def poolSingleError (I : ℝ → ℝ) (φ α t : ℝ) : ℝ := I t - α * Real.cos φ

lemma poolSingleError_def (I : ℝ → ℝ) (φ α t : ℝ) :
    poolSingleError I φ α t = I t - α * Real.cos φ := rfl

@[simp, grind =]
lemma poolSingleError_apply (I : ℝ → ℝ) (φ α t : ℝ) :
    poolSingleError I φ α t = I t - α * Real.cos φ := rfl

/-- Phase-space vector field on $(\phi, \omega, \alpha) \in \mathbb{R}^3$ for a single adaptive
frequency oscillator with negative feedback and amplitude adaptation. -/
@[expose] noncomputable def poolSinglePhaseField (I : ℝ → ℝ) (lam K eta t : ℝ)
    (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (lam * s.2.1 - K * poolSingleError I s.1 s.2.2 t * Real.sin s.1,
    -K * poolSingleError I s.1 s.2.2 t * Real.sin s.1,
    eta * poolSingleError I s.1 s.2.2 t * Real.cos s.1)

lemma poolSinglePhaseField_def (I : ℝ → ℝ) (lam K eta t : ℝ) (s : ℝ × ℝ × ℝ) :
    poolSinglePhaseField I lam K eta t s =
      (lam * s.2.1 - K * poolSingleError I s.1 s.2.2 t * Real.sin s.1,
        -K * poolSingleError I s.1 s.2.2 t * Real.sin s.1,
        eta * poolSingleError I s.1 s.2.2 t * Real.cos s.1) := rfl

@[simp, grind =]
lemma poolSinglePhaseField_apply (I : ℝ → ℝ) (lam K eta t φ ω α : ℝ) :
    poolSinglePhaseField I lam K eta t (φ, ω, α) =
      (lam * ω - K * (I t - α * Real.cos φ) * Real.sin φ,
        -K * (I t - α * Real.cos φ) * Real.sin φ,
        eta * (I t - α * Real.cos φ) * Real.cos φ) := rfl

/-- Fast vector field $f(\omega, (\Omega, \alpha, \theta), \epsilon) =
-\sin(\Omega + \omega)(I(\theta) - \alpha \cos(\Omega + \omega))$. -/
@[expose] noncomputable def poolSingleFast (I : ℝ → ℝ) : ℝ → (ℝ × ℝ × ℝ) → ℝ → ℝ :=
  fun ω y _ ↦ -Real.sin (y.1 + ω) * (I y.2.2 - y.2.1 * Real.cos (y.1 + ω))

lemma poolSingleFast_def (I : ℝ → ℝ) :
    poolSingleFast I =
      fun ω y _ ↦ -Real.sin (y.1 + ω) * (I y.2.2 - y.2.1 * Real.cos (y.1 + ω)) := rfl

@[simp, grind =]
lemma poolSingleFast_apply (I : ℝ → ℝ) (ω Ω α θ ε : ℝ) :
    poolSingleFast I ω (Ω, α, θ) ε = -Real.sin (Ω + ω) * (I θ - α * Real.cos (Ω + ω)) := rfl

/-- Slow vector field $g(\omega, (\Omega, \alpha, \theta), \epsilon) =
(\lambda \omega,\, \eta \cos(\Omega + \omega)(I(\theta) - \alpha \cos(\Omega + \omega)),\, 1)$. -/
@[expose] noncomputable def poolSingleSlow (I : ℝ → ℝ) (lam eta : ℝ) :
    ℝ → (ℝ × ℝ × ℝ) → ℝ → (ℝ × ℝ × ℝ) :=
  fun ω y _ ↦ (lam * ω, eta * Real.cos (y.1 + ω) * (I y.2.2 - y.2.1 * Real.cos (y.1 + ω)), 1)

lemma poolSingleSlow_def (I : ℝ → ℝ) (lam eta : ℝ) :
    poolSingleSlow I lam eta =
      fun ω y _ ↦
        (lam * ω, eta * Real.cos (y.1 + ω) * (I y.2.2 - y.2.1 * Real.cos (y.1 + ω)), 1) := rfl

@[simp, grind =]
lemma poolSingleSlow_apply (I : ℝ → ℝ) (lam eta ω Ω α θ ε : ℝ) :
    poolSingleSlow I lam eta ω (Ω, α, θ) ε =
      (lam * ω, eta * Real.cos (Ω + ω) * (I θ - α * Real.cos (Ω + ω)), 1) := rfl

/-- Critical manifold graph $h_{\pi,k}(\Omega, \alpha, \theta) = k\pi - \Omega$ on
$M_{\pi,0}^\pm$. -/
@[expose] noncomputable def poolSinglePiGraph (k : ℤ) (y : ℝ × ℝ × ℝ) : ℝ := k * Real.pi - y.1

lemma poolSinglePiGraph_def (k : ℤ) :
    poolSinglePiGraph k = fun y : ℝ × ℝ × ℝ ↦ k * Real.pi - y.1 := rfl

@[simp, grind =]
lemma poolSinglePiGraph_apply (k : ℤ) (Ω α θ : ℝ) :
    poolSinglePiGraph k (Ω, α, θ) = k * Real.pi - Ω := rfl

/-- First-order $O(\epsilon)$ graph term
$h_{1,k}(\Omega, \alpha, \theta) = (k\pi - \Omega) \frac{\lambda}{(-1)^k I(\theta) - \alpha}$. -/
@[expose] noncomputable def poolSinglePiFirstOrder (I : ℝ → ℝ) (lam : ℝ) (k : ℤ)
    (y : ℝ × ℝ × ℝ) : ℝ :=
  (k * Real.pi - y.1) * (lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1))

lemma poolSinglePiFirstOrder_def (I : ℝ → ℝ) (lam : ℝ) (k : ℤ) :
    poolSinglePiFirstOrder I lam k =
      fun y : ℝ × ℝ × ℝ ↦ (k * Real.pi - y.1) * (lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1)) := rfl

@[simp, grind =]
lemma poolSinglePiFirstOrder_apply (I : ℝ → ℝ) (lam : ℝ) (k : ℤ) (Ω α θ : ℝ) :
    poolSinglePiFirstOrder I lam k (Ω, α, θ) =
      (k * Real.pi - Ω) * (lam / ((-1 : ℝ) ^ k * I θ - α)) := rfl

/-- Critical manifold graph
$h_{F,\pm,n}(\Omega, \alpha, \theta) = \pm \arccos(I(\theta)/\alpha) - \Omega + 2 n \pi$
for the feedback-induced critical manifold branches $M_{F,0}$. -/
@[expose] noncomputable def poolSingleFGraph (I : ℝ → ℝ) (sgn : Bool) (n : ℤ)
    (y : ℝ × ℝ × ℝ) : ℝ :=
  (if sgn then Real.arccos (I y.2.2 / y.2.1) else -Real.arccos (I y.2.2 / y.2.1)) -
    y.1 + 2 * n * Real.pi

lemma poolSingleFGraph_def (I : ℝ → ℝ) (sgn : Bool) (n : ℤ) :
    poolSingleFGraph I sgn n =
      fun y : ℝ × ℝ × ℝ ↦
        (if sgn then Real.arccos (I y.2.2 / y.2.1) else -Real.arccos (I y.2.2 / y.2.1)) -
          y.1 + 2 * n * Real.pi := rfl

@[simp, grind =]
lemma poolSingleFGraph_apply (I : ℝ → ℝ) (sgn : Bool) (n : ℤ) (Ω α θ : ℝ) :
    poolSingleFGraph I sgn n (Ω, α, θ) =
      (if sgn then Real.arccos (I θ / α) else -Real.arccos (I θ / α)) - Ω + 2 * n * Real.pi := rfl

/-- The single-oscillator feedback state space $\mathbb{R} \times \mathbb{R}^3$ has dimension
$4$. -/
theorem finrank_poolSingle_phaseSpace :
    Module.finrank ℝ (ℝ × (ℝ × ℝ × ℝ)) = 4 := by simp [Module.finrank_prod]

/-- Coordinate-change equivalence ($\Omega = \phi - \omega$, $K = \epsilon^{-1}$) between
`poolSinglePhaseField` and
`Dynamics.slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε`. -/
theorem hasDerivAt_poolSinglePhaseField_iff_poolSingle {I : ℝ → ℝ} {lam eta ε t : ℝ}
    {φ ω α : ℝ → ℝ} :
    HasDerivAt (fun s ↦ (φ s, ω s, α s))
        (poolSinglePhaseField I lam ε⁻¹ eta t (φ t, ω t, α t)) t ↔
      HasDerivAt (fun s ↦ (ω s, (φ s - ω s, α s, s)))
        (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε
          (ω t, (φ t - ω t, α t, t))) t := by
  have hcancel : φ t - ω t + ω t = φ t := sub_add_cancel (φ t) (ω t)
  simp only [poolSinglePhaseField_apply, slowFastField_apply, poolSingleFast_apply,
    poolSingleSlow_apply, hcancel, smul_eq_mul]
  constructor
  · intro h
    have hφ := hasDerivAt_proj_fst h
    have hω := hasDerivAt_proj_fst (hasDerivAt_proj_snd h)
    have hα := hasDerivAt_proj_snd (hasDerivAt_proj_snd h)
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_id' t)))
    · convert hω using 1; ring
    · convert hφ.fun_sub hω using 1; ring
    · convert hα using 1; ring
  · intro h
    have hω := hasDerivAt_proj_fst h
    have hΩ := hasDerivAt_proj_fst (hasDerivAt_proj_snd h)
    have hα := hasDerivAt_proj_fst (hasDerivAt_proj_snd (hasDerivAt_proj_snd h))
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
    · have hsum := hΩ.fun_add hω
      rw [show (fun s ↦ φ s - ω s + ω s) = φ by ext s; exact sub_add_cancel _ _] at hsum
      convert hsum using 1; ring
    · convert hω using 1; ring
    · convert hα using 1; ring

/-- Time-rescaling equivalence ($t = \epsilon \tau$, $\epsilon \neq 0$) between slow-time and
fast-time single-oscillator feedback trajectories. -/
theorem hasDerivAt_poolSingle_slow_iff_fast {I : ℝ → ℝ} {lam eta ε τ : ℝ} (hε : ε ≠ 0)
    {ω : ℝ → ℝ} {y : ℝ → ℝ × ℝ × ℝ} :
    HasDerivAt (fun t ↦ (ω t, y t))
        (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε (ω (ε * τ), y (ε * τ)))
        (ε * τ) ↔
      HasDerivAt (fun s ↦ (ω (ε * s), y (ε * s)))
        (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε (ω (ε * τ), y (ε * τ)))
        τ :=
  hasDerivAt_slowFastField_iff_slowFastRescale hε

/-- Complete characterization of critical fast-layer fixed points:
$f(\omega, (\Omega, \alpha, \theta), 0) = 0$ iff $\Omega + \omega = k\pi$ ($k \in \mathbb{Z}$) or
$\alpha \cos(\Omega + \omega) = I(\theta)$. -/
theorem poolSingleFast_eq_zero_iff (I : ℝ → ℝ) (ω Ω α θ : ℝ) :
    poolSingleFast I ω (Ω, α, θ) 0 = 0 ↔
      (∃ k : ℤ, Ω + ω = k * Real.pi) ∨ α * Real.cos (Ω + ω) = I θ := by
  simp only [poolSingleFast_apply, mul_eq_zero, neg_eq_zero, Real.sin_eq_zero_iff, sub_eq_zero]
  exact or_congr (exists_congr fun _ ↦ eq_comm) eq_comm

end Definitions

/-! ### Critical fast Jacobians, 4D spectrum on $M_{F,0}$, and normal hyperbolicity -/

section JacobiansAndHyperbolicity

private lemma poolSingleFast_contDiff {I : ℝ → ℝ} {n : WithTop ℕ∞} (hI : ContDiff ℝ n I) :
    ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ poolSingleFast I q.1 q.2.1 q.2.2) := by
  have hsum : ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ q.2.1.1 + q.1) :=
    (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).add contDiff_fst
  have hIθ : ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ I q.2.1.2.2) :=
    hI.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  have hα : ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ q.2.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  exact ((Real.contDiff_sin.of_le le_top).comp hsum).neg.mul
    (hIθ.sub (hα.mul ((Real.contDiff_cos.of_le le_top).comp hsum)))

private lemma poolSingleSlow_contDiff {I : ℝ → ℝ} {n : WithTop ℕ∞} (hI : ContDiff ℝ n I)
    (lam eta : ℝ) :
    ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ poolSingleSlow I lam eta q.1 q.2.1 q.2.2) := by
  have hsum : ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ q.2.1.1 + q.1) :=
    (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).add contDiff_fst
  have hIθ : ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ I q.2.1.2.2) :=
    hI.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  have hα : ContDiff ℝ n (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ q.2.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
  exact (contDiff_const.mul contDiff_fst).prodMk
    (((contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp hsum)).mul
      (hIθ.sub (hα.mul ((Real.contDiff_cos.of_le le_top).comp hsum)))).prodMk contDiff_const)

private lemma hasDerivAt_poolSingleFast_omega (I : ℝ → ℝ) (y : ℝ × ℝ × ℝ) (ω : ℝ) :
    HasDerivAt (fun x ↦ poolSingleFast I x y 0)
      (-Real.cos (y.1 + ω) * (I y.2.2 - y.2.1 * Real.cos (y.1 + ω)) -
        y.2.1 * Real.sin (y.1 + ω) ^ 2) ω := by
  have harg : HasDerivAt (fun x : ℝ ↦ y.1 + x) 1 ω := (hasDerivAt_id' ω).const_add y.1
  have hsin : HasDerivAt (fun x ↦ -Real.sin (y.1 + x)) (-Real.cos (y.1 + ω)) ω := by
    have hs : HasDerivAt (fun x ↦ Real.sin (y.1 + x)) (Real.cos (y.1 + ω)) ω := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_sin (y.1 + ω)).comp ω harg
    exact hs.fun_neg
  have hcos : HasDerivAt (fun x ↦ I y.2.2 - y.2.1 * Real.cos (y.1 + x))
      (y.2.1 * Real.sin (y.1 + ω)) ω := by
    have hc : HasDerivAt (fun x ↦ Real.cos (y.1 + x)) (-Real.sin (y.1 + ω)) ω := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_cos (y.1 + ω)).comp ω harg
    have hcm := (hc.const_mul y.2.1).const_sub (I y.2.2)
    rwa [show -(y.2.1 * -Real.sin (y.1 + ω)) = y.2.1 * Real.sin (y.1 + ω) by ring] at hcm
  have hmul := hsin.fun_mul hcos
  rwa [show -Real.cos (y.1 + ω) * (I y.2.2 - y.2.1 * Real.cos (y.1 + ω)) +
      -Real.sin (y.1 + ω) * (y.2.1 * Real.sin (y.1 + ω)) =
      -Real.cos (y.1 + ω) * (I y.2.2 - y.2.1 * Real.cos (y.1 + ω)) -
        y.2.1 * Real.sin (y.1 + ω) ^ 2 by ring] at hmul

private lemma poolSingleFGraph_angle_cos {I : ℝ → ℝ} {sgn : Bool} {n : ℤ} {y : ℝ × ℝ × ℝ}
    (hdom : |I y.2.2| < |y.2.1|) :
    Real.cos (y.1 + poolSingleFGraph I sgn n y) = I y.2.2 / y.2.1 := by
  have hα_pos : 0 < |y.2.1| := lt_of_le_of_lt (abs_nonneg _) hdom
  have hrat : |I y.2.2 / y.2.1| < 1 := by rw [abs_div, div_lt_one hα_pos]; exact hdom
  have hratio_le := abs_lt.mp hrat
  have hang : y.1 + poolSingleFGraph I sgn n y =
      (if sgn then Real.arccos (I y.2.2 / y.2.1) else -Real.arccos (I y.2.2 / y.2.1)) +
        (n : ℝ) * (2 * Real.pi) := by simp only [poolSingleFGraph]; ring
  rw [hang, Real.cos_add_int_mul_two_pi]
  cases sgn <;> simp [Real.cos_arccos hratio_le.1.le hratio_le.2.le]

private lemma poolSingleFGraph_angle_sin_sq {I : ℝ → ℝ} {sgn : Bool} {n : ℤ} {y : ℝ × ℝ × ℝ}
    (hdom : |I y.2.2| < |y.2.1|) :
    Real.sin (y.1 + poolSingleFGraph I sgn n y) ^ 2 = 1 - (I y.2.2 / y.2.1) ^ 2 ∧
      0 < Real.sin (y.1 + poolSingleFGraph I sgn n y) ^ 2 := by
  have hα_pos : 0 < |y.2.1| := lt_of_le_of_lt (abs_nonneg _) hdom
  have hsq_lt : (I y.2.2 / y.2.1) ^ 2 < 1 := by
    have h := abs_lt.mp (by rw [abs_div, div_lt_one hα_pos]; exact hdom : |I y.2.2 / y.2.1| < 1)
    nlinarith
  have hid := Real.sin_sq_add_cos_sq (y.1 + poolSingleFGraph I sgn n y)
  rw [poolSingleFGraph_angle_cos (sgn := sgn) (n := n) hdom] at hid
  exact ⟨by linarith, by linarith⟩

/-- Exact fast Fréchet derivative on $M_{\pi,0}$:
$\mathrm{d}_\omega f(k\pi - \Omega, y, 0) = (\alpha - (-1)^k I(\theta)) \mathrm{id}$. -/
theorem poolSingle_fderiv_fast_at_pi (I : ℝ → ℝ) (k : ℤ) (y : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (fun ω ↦ poolSingleFast I ω y 0) (poolSinglePiGraph k y) ∧
      fderiv ℝ (fun ω ↦ poolSingleFast I ω y 0) (poolSinglePiGraph k y) =
        (y.2.1 - (-1 : ℝ) ^ k * I y.2.2) • ContinuousLinearMap.id ℝ ℝ := by
  have hd := hasDerivAt_poolSingleFast_omega I y (poolSinglePiGraph k y)
  have hang : y.1 + poolSinglePiGraph k y = k * Real.pi := by simp [poolSinglePiGraph]
  have hval : -Real.cos (y.1 + poolSinglePiGraph k y) *
        (I y.2.2 - y.2.1 * Real.cos (y.1 + poolSinglePiGraph k y)) -
      y.2.1 * Real.sin (y.1 + poolSinglePiGraph k y) ^ 2 =
      y.2.1 - (-1 : ℝ) ^ k * I y.2.2 := by
    rw [hang, Real.sin_int_mul_pi, Real.cos_int_mul_pi]
    ring_nf; linear_combination y.2.1 * neg_one_zpow_mul_self k
  rw [hval] at hd
  exact ⟨hd.differentiableAt, by ext; simp [hd.hasFDerivAt.fderiv]⟩

/-- Exact fast Fréchet derivative on $M_{F,0}$ when $|I(\theta)| < |\alpha|$:
$\mathrm{d}_\omega f(h_{F,\pm,n}(y), y, 0) = -\alpha \sin^2(\Omega + h_{F,\pm,n}(y)) \cdot
\mathrm{id}_{\mathbb{R}}$. -/
theorem poolSingle_fderiv_fast_at_F {I : ℝ → ℝ} {sgn : Bool} {n : ℤ} {y : ℝ × ℝ × ℝ}
    (hdom : |I y.2.2| < |y.2.1|) :
    DifferentiableAt ℝ (fun ω ↦ poolSingleFast I ω y 0) (poolSingleFGraph I sgn n y) ∧
      fderiv ℝ (fun ω ↦ poolSingleFast I ω y 0) (poolSingleFGraph I sgn n y) =
        (-y.2.1 * Real.sin (y.1 + poolSingleFGraph I sgn n y) ^ 2) •
          ContinuousLinearMap.id ℝ ℝ := by
  have hα_ne : y.2.1 ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) hdom)
  have hd := hasDerivAt_poolSingleFast_omega I y (poolSingleFGraph I sgn n y)
  have herr : I y.2.2 - y.2.1 * Real.cos (y.1 + poolSingleFGraph I sgn n y) = 0 := by
    rw [poolSingleFGraph_angle_cos (sgn := sgn) (n := n) hdom, mul_div_cancel₀ _ hα_ne, sub_self]
  rw [herr, mul_zero, zero_sub, ← neg_mul] at hd
  exact ⟨hd.differentiableAt, by ext; simp [hd.hasFDerivAt.fderiv]⟩

/-- Full 4-dimensional fast-system Jacobian at $\epsilon = 0$ on $M_{F,0}$: $(1, (0, 0, 0))$ is
an eigenvector with eigenvalue $-\alpha \sin^2(\Omega + h_{F,\pm,n}(y))$, and the complexified
4D spectrum is $\{0, -\alpha \sin^2(\Omega + h_{F,\pm,n}(y))\}$. -/
theorem poolSingle_fullJacobian_F_eigenvector {I : ℝ → ℝ}
    (lam eta : ℝ) {sgn : Bool} {n : ℤ} {y : ℝ × ℝ × ℝ} (hI : DifferentiableAt ℝ I y.2.2)
    (hdom : |I y.2.2| < |y.2.1|) :
    fderiv ℝ (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) 0)
        (poolSingleFGraph I sgn n y, y) ((1 : ℝ), (0, 0, 0)) =
      (-y.2.1 * Real.sin (y.1 + poolSingleFGraph I sgn n y) ^ 2) • ((1 : ℝ), (0, 0, 0)) ∧
    ∀ z : ℂ, z ∈ complexifiedSpectrum
        (fderiv ℝ (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) 0)
          (poolSingleFGraph I sgn n y, y)).toLinearMap ↔
      z = 0 ∨ z = ((-y.2.1 * Real.sin (y.1 + poolSingleFGraph I sgn n y) ^ 2 : ℝ) : ℂ) := by
  set p : ℝ × (ℝ × ℝ × ℝ) := (poolSingleFGraph I sgn n y, y)
  set e₀ : ℝ × (ℝ × ℝ × ℝ) := ((1 : ℝ), (0, 0, 0))
  set eig : ℝ := -y.2.1 * Real.sin (y.1 + poolSingleFGraph I sgn n y) ^ 2
  let F : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun q ↦ poolSingleFast I q.1 q.2 0
  have hF_diff : DifferentiableAt ℝ F p := by
    have hsum : DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ q.2.1 + q.1) p :=
      (differentiableAt_fst.comp p differentiableAt_snd).add differentiableAt_fst
    have hIθ : DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ I q.2.2.2) p :=
      hI.comp p (differentiableAt_snd.comp p (differentiableAt_snd.comp p differentiableAt_snd))
    have hα : DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ q.2.2.1) p :=
      differentiableAt_fst.comp p (differentiableAt_snd.comp p differentiableAt_snd)
    exact (Real.differentiable_sin.differentiableAt.comp p hsum).neg.mul
      (hIθ.sub (hα.mul (Real.differentiable_cos.differentiableAt.comp p hsum)))
  have hres_eq : slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) 0 =
      fun q ↦ (F q, (0 : ℝ × ℝ × ℝ)) := by ext q <;> simp [slowFastRescale_def, F]
  have hL_eq : fderiv ℝ (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) 0) p =
      (fderiv ℝ F p).prod 0 := by
    rw [hres_eq]
    exact (hF_diff.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ × ℝ × ℝ) p)).fderiv
  have hφ_e0 : fderiv ℝ F p e₀ = eig := by
    have hinl : HasFDerivAt (fun ω : ℝ ↦ (ω, y))
        (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ × ℝ)) (poolSingleFGraph I sgn n y) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const y _)
    have hcomp := (hF_diff.hasFDerivAt.comp (poolSingleFGraph I sgn n y) hinl).fderiv
    have heval := ContinuousLinearMap.ext_iff.mp hcomp 1
    change fderiv ℝ (fun ω ↦ poolSingleFast I ω y 0) (poolSingleFGraph I sgn n y) 1 =
      fderiv ℝ F p e₀ at heval
    rw [(poolSingle_fderiv_fast_at_F (sgn := sgn) (n := n) hdom).2] at heval
    simpa [eig] using heval.symm
  rw [hL_eq]
  refine ⟨by ext <;> simp [e₀, hφ_e0], fun z ↦ ?_⟩
  let φ : (ℝ × (ℝ × ℝ × ℝ)) →ₗ[ℝ] ℝ := (fderiv ℝ F p).toLinearMap
  have hsmul : ((fderiv ℝ F p).prod (0 : (ℝ × (ℝ × ℝ × ℝ)) →L[ℝ] (ℝ × ℝ × ℝ))).toLinearMap =
      φ.smulRight e₀ := by
    apply LinearMap.ext; intro v; ext <;> simp [φ, e₀]
  have he0_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg Prod.fst h
  have hdim : 2 ≤ Module.finrank ℝ (ℝ × (ℝ × ℝ × ℝ)) := by
    rw [finrank_poolSingle_phaseSpace]; omega
  rw [hsmul, mem_complexifiedSpectrum_smulRight_iff hdim φ he0_ne]
  have hφval : φ e₀ = eig := hφ_e0
  rw [hφval]

/-- Fast attraction criterion on $M_{\pi,0}^-$ ($\alpha < (-1)^k I(\theta)$). -/
theorem poolSingle_pi_isAttractingSlowFastCritical {I : ℝ → ℝ} {k : ℤ} {Us : Set (ℝ × ℝ × ℝ)}
    (hUs : IsOpen Us) (hattr : ∀ y ∈ Us, y.2.1 < (-1 : ℝ) ^ k * I y.2.2) :
    IsAttractingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSinglePiGraph k) := by
  refine ⟨⟨isOpen_univ, hUs, fun _ _ ↦ trivial, fun y _ ↦ ?_⟩, fun y hy ↦ ?_⟩
  · simp [poolSingleFast, show y.1 + poolSinglePiGraph k y = k * Real.pi by
      simp [poolSinglePiGraph], Real.sin_int_mul_pi]
  · obtain ⟨hdiff, hfd⟩ := poolSingle_fderiv_fast_at_pi I k y
    refine ⟨hdiff, fun z hz ↦ ?_⟩
    rw [hfd] at hz; rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    linarith [hattr y hy]

/-- Fast repulsion criterion on $M_{\pi,0}^+$ ($\alpha > (-1)^k I(\theta)$). -/
theorem poolSingle_pi_isRepellingSlowFastCritical {I : ℝ → ℝ} {k : ℤ} {Us : Set (ℝ × ℝ × ℝ)}
    (hUs : IsOpen Us) (hrep : ∀ y ∈ Us, (-1 : ℝ) ^ k * I y.2.2 < y.2.1) :
    IsRepellingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSinglePiGraph k) := by
  refine ⟨⟨isOpen_univ, hUs, fun _ _ ↦ trivial, fun y _ ↦ ?_⟩, fun y hy ↦ ?_⟩
  · simp [poolSingleFast, show y.1 + poolSinglePiGraph k y = k * Real.pi by
      simp [poolSinglePiGraph], Real.sin_int_mul_pi]
  · obtain ⟨hdiff, hfd⟩ := poolSingle_fderiv_fast_at_pi I k y
    refine ⟨hdiff, fun z hz ↦ ?_⟩
    rw [hfd] at hz; rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    linarith [hrep y hy]

/-- Fast attraction criterion on $M_{F,0}$ ($\alpha > 0$, $|I(\theta)| < \alpha$). -/
theorem poolSingle_F_isAttractingSlowFastCritical {I : ℝ → ℝ} {sgn : Bool} {n : ℤ}
    {Us : Set (ℝ × ℝ × ℝ)} (hUs : IsOpen Us)
    (hdom : ∀ y ∈ Us, 0 < y.2.1 ∧ |I y.2.2| < y.2.1) :
    IsAttractingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSingleFGraph I sgn n) := by
  refine ⟨⟨isOpen_univ, hUs, fun _ _ ↦ trivial, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hα_pos := (hdom y hy).1
    have habs : |I y.2.2| < |y.2.1| := by rw [abs_of_pos hα_pos]; exact (hdom y hy).2
    simp [poolSingleFast, poolSingleFGraph_angle_cos (sgn := sgn) (n := n) habs,
      mul_div_cancel₀ _ hα_pos.ne']
  · have hα_pos := (hdom y hy).1
    have habs : |I y.2.2| < |y.2.1| := by rw [abs_of_pos hα_pos]; exact (hdom y hy).2
    obtain ⟨hdiff, hfd⟩ := poolSingle_fderiv_fast_at_F (sgn := sgn) (n := n) habs
    have hsin_pos := (poolSingleFGraph_angle_sin_sq (sgn := sgn) (n := n) habs).2
    refine ⟨hdiff, fun z hz ↦ ?_⟩
    rw [hfd] at hz; rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    nlinarith

/-- Fast repulsion criterion on $M_{F,0}$ ($\alpha < 0$, $|I(\theta)| < -\alpha$). -/
theorem poolSingle_F_isRepellingSlowFastCritical {I : ℝ → ℝ} {sgn : Bool} {n : ℤ}
    {Us : Set (ℝ × ℝ × ℝ)} (hUs : IsOpen Us)
    (hdom : ∀ y ∈ Us, y.2.1 < 0 ∧ |I y.2.2| < -y.2.1) :
    IsRepellingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSingleFGraph I sgn n) := by
  refine ⟨⟨isOpen_univ, hUs, fun _ _ ↦ trivial, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hα_neg := (hdom y hy).1
    have habs : |I y.2.2| < |y.2.1| := by rw [abs_of_neg hα_neg]; exact (hdom y hy).2
    simp [poolSingleFast, poolSingleFGraph_angle_cos (sgn := sgn) (n := n) habs,
      mul_div_cancel₀ _ hα_neg.ne]
  · have hα_neg := (hdom y hy).1
    have habs : |I y.2.2| < |y.2.1| := by rw [abs_of_neg hα_neg]; exact (hdom y hy).2
    obtain ⟨hdiff, hfd⟩ := poolSingle_fderiv_fast_at_F (sgn := sgn) (n := n) habs
    have hsin_pos := (poolSingleFGraph_angle_sin_sq (sgn := sgn) (n := n) habs).2
    refine ⟨hdiff, fun z hz ↦ ?_⟩
    rw [hfd] at hz; rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    nlinarith

end JacobiansAndHyperbolicity

/-! ### Critical orbits and uniform-in-time slow-flow tracking -/

section CriticalOrbits

/-- Reduced amplitude dynamics on $M_{\pi,0}^\pm$: $\dot\alpha = \eta((-1)^k I(\theta) - \alpha)$,
strictly positive on $M_{\pi,0}^-$ and strictly negative on $M_{\pi,0}^+$ for $\eta > 0$. -/
theorem poolSingle_pi_reduced_alpha_deriv (I : ℝ → ℝ) (lam eta : ℝ) (k : ℤ) (Ω α θ : ℝ) :
    (poolSingleSlow I lam eta (poolSinglePiGraph k (Ω, α, θ)) (Ω, α, θ) 0).2.1 =
        eta * ((-1 : ℝ) ^ k * I θ - α) ∧
      (0 < eta → α < (-1 : ℝ) ^ k * I θ →
        0 < (poolSingleSlow I lam eta (poolSinglePiGraph k (Ω, α, θ)) (Ω, α, θ) 0).2.1) ∧
      (0 < eta → (-1 : ℝ) ^ k * I θ < α →
        (poolSingleSlow I lam eta (poolSinglePiGraph k (Ω, α, θ)) (Ω, α, θ) 0).2.1 < 0) := by
  have heq : (poolSingleSlow I lam eta (poolSinglePiGraph k (Ω, α, θ)) (Ω, α, θ) 0).2.1 =
      eta * ((-1 : ℝ) ^ k * I θ - α) := by
    have hang : Ω + (k * Real.pi - Ω) = k * Real.pi := by ring
    simp only [poolSingleSlow_apply, poolSinglePiGraph_apply, hang, Real.cos_int_mul_pi]
    ring_nf; linear_combination -eta * α * neg_one_zpow_mul_self k
  refine ⟨heq, fun hη hlt ↦ by rw [heq]; exact mul_pos hη (sub_pos.mpr hlt),
    fun hη hgt ↦ by rw [heq]; exact mul_neg_of_pos_of_neg hη (sub_neg.mpr hgt)⟩

/-- Uniform-in-time $O(\epsilon)$ slow-flow tracking on $M_{\pi,\epsilon}^\pm$ (repaired shifted
integration constant): for $\lambda > 0$, $\Omega(t)$ tracks
$k\pi + e^{-\lambda t}(\Omega(0) - k\pi)$ within $C_0 |\epsilon|$, $\omega(t)$ tracks
$(k\pi - \Omega(0)) e^{-\lambda t}$ within $2 C_0 |\epsilon|$, and $\theta(t) = \theta(0) + t$. -/
theorem poolSingle_pi_slowFlow_tracking {I : ℝ → ℝ} {lam eta ε C₀ T : ℝ} {k : ℤ}
    {Vs : Set (ℝ × ℝ × ℝ)} {h : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hlam : 0 < lam) (hC₀ : 0 ≤ C₀)
    (hh_bd : ∀ y ∈ Vs, |h y ε - poolSinglePiGraph k y| ≤ C₀ * |ε|)
    {ω Ω α θ : ℝ → ℝ}
    (htraj : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ (ω s, (Ω s, α s, θ s)))
        (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε
          (ω t, (Ω t, α t, θ t))) t ∧
      (Ω t, α t, θ t) ∈ Vs ∧ ω t = h (Ω t, α t, θ t) ε)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |Ω t - (k * Real.pi + Real.exp (-lam * t) * (Ω 0 - k * Real.pi))| ≤ C₀ * |ε| ∧
      |ω t - (k * Real.pi - Ω 0) * Real.exp (-lam * t)| ≤ 2 * C₀ * |ε| ∧
      θ t = θ 0 + t := by
  have hΩ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt Ω (lam * ω s) s := fun s hs ↦
    hasDerivAt_proj_fst (hasDerivAt_proj_snd (htraj s hs).1)
  have hθ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt θ 1 s := fun s hs ↦
    hasDerivAt_proj_snd (hasDerivAt_proj_snd (hasDerivAt_proj_snd (htraj s hs).1))
  let r : ℝ → ℝ := fun s ↦ lam * (ω s - (k * Real.pi - Ω s))
  have hΩ_eq : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt Ω (-lam • (Ω s - k * Real.pi) + r s) (Set.Ici s) s := fun s hs ↦ by
    rw [show -lam • (Ω s - k * Real.pi) + r s = lam * ω s by simp only [r, smul_eq_mul]; ring]
    exact (hΩ_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt
  have hr_bd : ∀ s ∈ Set.Ico 0 T, ‖r s‖ ≤ lam * C₀ * |ε| := fun s hs ↦ by
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le⟩
    have h1 := hh_bd (Ω s, α s, θ s) (htraj s hs').2.1
    rw [← (htraj s hs').2.2, poolSinglePiGraph_apply] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hlam.le
  have htr := (norm_sub_linearDecay_le_of_perturbation hlam
    (mul_nonneg (mul_nonneg hlam.le hC₀) (abs_nonneg ε)) (zStar := k * Real.pi)
    (fun s hs ↦ (hΩ_deriv s hs).continuousAt.continuousWithinAt) hΩ_eq hr_bd ht).2
  rw [show lam * C₀ * |ε| / lam = C₀ * |ε| by field_simp [hlam.ne'],
    Real.norm_eq_abs, smul_eq_mul] at htr
  have hω_bd : |ω t - (k * Real.pi - Ω 0) * Real.exp (-lam * t)| ≤ 2 * C₀ * |ε| := by
    have hdist := hh_bd (Ω t, α t, θ t) (htraj t ht).2.1
    rw [← (htraj t ht).2.2, poolSinglePiGraph_apply] at hdist
    rw [show ω t - (k * Real.pi - Ω 0) * Real.exp (-lam * t) =
      (ω t - (k * Real.pi - Ω t)) -
        (Ω t - (k * Real.pi + Real.exp (-lam * t) * (Ω 0 - k * Real.pi))) by ring]
    exact (abs_sub _ _).trans (by linarith [add_le_add hdist htr])
  have hθ_eq : θ t = θ 0 + t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · let ψ : ℝ → ℝ := fun s ↦ θ s - s
      have hψ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt ψ 0 s := fun s hs ↦ by
        simpa [ψ] using (hθ_deriv s hs).fun_sub (hasDerivAt_id' s)
      have hconst := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hψ_deriv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc (lt_of_lt_of_le ht_pos ht.2) s hs)]; simp)
        ⟨le_rfl, le_trans ht.1 ht.2⟩ ht
      have h0 : θ t - t = θ 0 - 0 := hconst.symm; linarith
  exact ⟨htr, hω_bd, hθ_eq⟩

/-- Reduced slow dynamics on $M_{F,0}$: whenever $|I(\theta)| < |\alpha|$,
$\dot\Omega = \lambda ((\pm \arccos(I(\theta)/\alpha) + 2 n \pi) - \Omega)$, $\dot\alpha = 0$,
and $\dot\theta = 1$. -/
theorem poolSingle_F_reduced_flow {I : ℝ → ℝ} (lam eta : ℝ) (sgn : Bool) (n : ℤ)
    {Ω α θ : ℝ} (hdom : |I θ| < |α|) :
    poolSingleSlow I lam eta (poolSingleFGraph I sgn n (Ω, α, θ)) (Ω, α, θ) 0 =
      (lam * ((if sgn then Real.arccos (I θ / α) else -Real.arccos (I θ / α)) +
        2 * n * Real.pi - Ω), 0, 1) := by
  have hα_ne : α ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) hdom)
  have hcos := poolSingleFGraph_angle_cos (I := I) (sgn := sgn) (n := n) (y := (Ω, α, θ)) hdom
  simp only [poolSingleSlow_apply, poolSingleFGraph_apply]
  have herr : I θ - α * Real.cos (Ω +
      ((if sgn then Real.arccos (I θ / α) else -Real.arccos (I θ / α)) -
        Ω + 2 * ↑n * Real.pi)) = 0 := by
    simpa [poolSingleFGraph_apply, mul_div_cancel₀ _ hα_ne] using
      congrArg (fun u ↦ I θ - α * u) hcos
  rw [herr, mul_zero]; ext <;> ring_nf

end CriticalOrbits

/-! ### Persistence of $M_{\pi,\epsilon}^\pm$ and $M_{F,\epsilon}$ and infinite families -/

section SlowManifoldPersistence

private lemma poolSingle_graph_invariance_and_top {I : ℝ → ℝ} {lam eta ε₁ C₀ : ℝ} {r : ℕ}
    {Us Ks Vs : Set (ℝ × ℝ × ℝ)} {h0 : (ℝ × ℝ × ℝ) → ℝ} {h : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hKs_comp : IsCompact Ks) (hh0_cont : ContinuousOn h0 Ks)
    (hpers : IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
      Set.univ Us Ks Set.univ h0 r Vs ε₁ C₀ h) :
    (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
        (partialGraphSet Vs (fun y ↦ h y ε)) 3
        (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
    (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ε ≠ 0 →
      IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
        (partialGraphSet Vs (fun y ↦ h y ε)) 3
        (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
    (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
      Nonempty (partialGraphSet Ks h0 ≃ₜ partialGraphSet Ks (fun y ↦ h y ε)) ∧
      (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) := by
  rcases hpers with ⟨hVs_open, hKs_subV, _, _, _, _, hh_cd, _, _, hh_pde, _⟩
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hk1 : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
  have hslice_cd : ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
      ContDiffOn ℝ (r + 1 : ℕ∞) (fun y ↦ h y ε) Vs := fun ε hε ↦
    (hh_cd.comp ((contDiff_id.prodMk contDiff_const).of_le le_top).contDiffOn
      (fun y hy ↦ ⟨hy, hε⟩)).of_le (le_of_eq (by push_cast; rfl))
  refine ⟨fun ε hε ↦ ?_, fun ε hε hε_ne ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [← hfin]
    exact (isCkInvariantSubmanifold_slowFastRescale_iff hk1 isOpen_univ hVs_open ε
      (hslice_cd ε hε) (fun _ _ ↦ trivial)).mpr (fun y hy ↦ hh_pde y hy ε hε)
  · rw [← hfin]
    exact (isCkInvariantSubmanifold_slowFastField_iff hk1 isOpen_univ hVs_open hε_ne
      (hslice_cd ε hε) (fun _ _ ↦ trivial)).mpr (fun y hy ↦ hh_pde y hy ε hε)
  · let hh_contK := (hslice_cd ε hε).continuousOn.mono hKs_subV
    exact ⟨isCompact_partialGraphSet hKs_comp hh_contK,
      ⟨partialGraphHomeomorphBetween hh0_cont hh_contK⟩,
      isSimplyConnected_partialGraphSet_iff hh_contK⟩

private lemma poolSinglePi_persisting_core {I : ℝ → ℝ} {lam eta : ℝ} {k : ℤ} {r : ℕ}
    {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hne : ∀ y ∈ Us, y.2.1 ≠ (-1 : ℝ) ^ k * I y.2.2)
    (hnh : IsNormallyHyperbolicFast (poolSingleFast I) Set.univ Us (poolSinglePiGraph k)) :
    ∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₁ C₀ C₁ μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Us Ks Set.univ (poolSinglePiGraph k) r Vs ε₁ C₀ h ∧
      0 ≤ C₁ ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, ε ≠ 0 →
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        Nonempty (partialGraphSet Ks (poolSinglePiGraph k) ≃ₜ
          partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |h y ε - (k * Real.pi - y.1) *
          (1 + ε * lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1))| ≤ C₁ * ε ^ 2) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ h y ε - (k * Real.pi - y.1) *
          (1 + ε * lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1))) =O[𝓝 (0 : ℝ)]
          fun ε : ℝ ↦ ε ^ 2) ∧
      (IsAttractingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSinglePiGraph k) →
        HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Vs h ε₁ μ Cattr δ) ∧
      (IsRepellingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSinglePiGraph k) →
        HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Vs h ε₁ μ Cattr δ) := by
  have hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ poolSingleFast I q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Us ×ˢ Set.univ) :=
    (poolSingleFast_contDiff hI).contDiffOn
  have hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ poolSingleSlow I lam eta q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Us ×ˢ Set.univ) :=
    (poolSingleSlow_contDiff hI lam eta).contDiffOn
  have hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (poolSinglePiGraph k) Us :=
    ((contDiff_const.sub contDiff_fst).of_le le_top).contDiffOn
  obtain ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, hattr_imp, hrep_imp, _⟩ :=
    fenichel_slowManifold_persistence hr isOpen_univ hUs isOpen_univ trivial hKs_comp hKs_sub
      hf hg hh0 hnh
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₀_pos, hε₀_subI, hC₀_nn,
    hh_cd, hh_zero, hh_mem, hh_pde, hh_dist⟩
  have hh_cd2 := hh_cd.of_le (by exact_mod_cast Nat.succ_le_succ hr : (2 : WithTop ℕ∞) ≤ _)
  have hf_diff : ∀ y ∈ Vs, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ poolSingleFast I q.1 y q.2)
      (poolSinglePiGraph k y, 0) := fun y _ ↦
    ((poolSingleFast_contDiff hI).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).differentiable (by positivity) _
  have hg_cont : ∀ y ∈ Vs, ContinuousAt (fun q : ℝ × ℝ ↦ poolSingleSlow I lam eta q.1 y q.2)
      (poolSinglePiGraph k y, 0) := fun y _ ↦
    ((poolSingleSlow_contDiff hI lam eta).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).continuous.continuousAt
  have h0_notMem : ∀ y ∈ Vs, (0 : ℂ) ∉ complexifiedSpectrum
      (fderiv ℝ (fun x ↦ poolSingleFast I x y 0) (poolSinglePiGraph k y)).toLinearMap :=
    fun y hy h0m ↦ (hnh.2 y (hVs_subU hy)).2 0 h0m Complex.zero_re
  have hh1_eq : ∀ y ∈ Vs,
      fderiv ℝ (fun x ↦ poolSingleFast I x y 0) (poolSinglePiGraph k y)
        (poolSinglePiFirstOrder I lam k y) +
      deriv (fun ε ↦ poolSingleFast I (poolSinglePiGraph k y) y ε) 0 =
      fderiv ℝ (poolSinglePiGraph k) y
        (poolSingleSlow I lam eta (poolSinglePiGraph k y) y 0) := fun y hy ↦ by
    have hfd_h0 : fderiv ℝ (poolSinglePiGraph k) y = -(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) :=
      ((hasFDerivAt_const (k * Real.pi) y).sub
        (hasFDerivAt_fst (𝕜 := ℝ) (p := y))).congr_fderiv (zero_sub _) |>.fderiv
    have hden : (-1 : ℝ) ^ k * I y.2.2 - y.2.1 ≠ 0 := sub_ne_zero.mpr (hne y (hVs_subU hy)).symm
    have hde : deriv (fun ε ↦ poolSingleFast I (poolSinglePiGraph k y) y ε) 0 = 0 :=
      deriv_const 0 _
    rw [(poolSingle_fderiv_fast_at_pi I k y).2, hfd_h0, hde]
    change (y.2.1 - (-1 : ℝ) ^ k * I y.2.2) * poolSinglePiFirstOrder I lam k y + 0 =
      -(poolSingleSlow I lam eta (poolSinglePiGraph k y) y 0).1
    simp only [poolSinglePiFirstOrder, poolSingleSlow, poolSinglePiGraph, add_zero]
    field_simp [hden]; ring
  have hh_deriv1 : ∀ y ∈ Vs, deriv (fun ε ↦ h y ε) 0 = poolSinglePiFirstOrder I lam k y :=
    fun y hy ↦ eq_of_firstOrderInvariance_of_zero_notMem_spectrum hVs_open hε₀_pos hh_cd2
      hh_zero hh_pde hy (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy) (hh1_eq y hy)
  obtain ⟨ε₁, hε₁, C₁, hC₁, hbd_sq⟩ := exists_uniform_firstOrder_sq_bound_of_isCompact
    hVs_open hKs_comp hKs_subV hε₀_pos hh_cd2 hh_zero hh_deriv1
  have hball_sub := Metric.ball_subset_ball (x := (0 : ℝ)) hε₁.2.le
  have hpers₁ : IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
      Set.univ Us Ks Set.univ (poolSinglePiGraph k) r Vs ε₁ C₀ h :=
    ⟨hVs_open, hKs_subV, hVs_subU, hε₁.1, hball_sub.trans hε₀_subI, hC₀_nn,
      hh_cd.mono (Set.prod_mono Subset.rfl hball_sub), hh_zero,
      fun y hy ε hε ↦ hh_mem y hy ε (hball_sub hε),
      fun y hy ε hε ↦ hh_pde y hy ε (hball_sub hε),
      fun y hy ε hε ↦ hh_dist y hy ε (hball_sub hε)⟩
  obtain ⟨hres, hfld, htop⟩ :=
    poolSingle_graph_invariance_and_top hKs_comp (hh0.mono hKs_sub).continuousOn hpers₁
  have hlin_eq : ∀ (y : ℝ × ℝ × ℝ) (ε : ℝ),
      poolSinglePiGraph k y + ε • poolSinglePiFirstOrder I lam k y =
        (k * Real.pi - y.1) * (1 + ε * lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1)) := fun y ε ↦ by
    simp only [poolSinglePiGraph, poolSinglePiFirstOrder, smul_eq_mul]; ring
  exact ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers₁, hC₁, hres, hfld, htop,
    fun y hy ε hε ↦ by simpa only [Real.norm_eq_abs, hlin_eq] using hbd_sq y hy ε hε,
    fun y hy ↦ by
      simpa only [hlin_eq] using isBigO_sub_firstOrder_sq hVs_open hε₀_pos hh_cd2
        hh_zero hh_pde hy (hf_diff y hy) (hg_cont y hy) (h0_notMem y hy) (hh1_eq y hy),
    fun ha ↦ let ⟨hμ, hCa, hδ, hd⟩ := hattr_imp ha; ⟨hμ, hCa, hδ, fun ε hε ↦ hd ε (hball_sub hε)⟩,
    fun hrp ↦ let ⟨hμ, hCa, hδ, hd⟩ := hrep_imp hrp; ⟨hμ, hCa, hδ, fun ε hε ↦ hd ε (hball_sub hε)⟩⟩

/-- Persistence of the attracting slow manifold family $M_{\pi,\epsilon}^-$
($\alpha < (-1)^k I(\theta)$): $C^{r+1}$-invariant persisting slow manifold with compactness,
homeomorphism and simple-connectedness equivalence, uniform $O(\epsilon^2)$ Taylor expansion, and
fast-time forward exponential contraction. -/
theorem poolSingle_slowManifold_pi_attracting {I : ℝ → ℝ} {lam eta : ℝ} {k : ℤ} {r : ℕ}
    {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hattr : ∀ y ∈ Us, y.2.1 < (-1 : ℝ) ^ k * I y.2.2) :
    ∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₁ C₀ C₁ μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Us Ks Set.univ (poolSinglePiGraph k) r Vs ε₁ C₀ h ∧ 0 ≤ C₁ ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        Nonempty (partialGraphSet Ks (poolSinglePiGraph k) ≃ₜ
          partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |h y ε - (k * Real.pi - y.1) *
          (1 + ε * lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1))| ≤ C₁ * ε ^ 2) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ h y ε - (k * Real.pi - y.1) *
          (1 + ε * lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1))) =O[𝓝 (0 : ℝ)]
          fun ε : ℝ ↦ ε ^ 2) ∧
      HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Vs h ε₁ μ Cattr δ := by
  have hc := poolSingle_pi_isAttractingSlowFastCritical hUs hattr
  obtain ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hC₁, hres, hfld, htop, hsq, hbo, hd, _⟩ :=
    poolSinglePi_persisting_core (lam := lam) (eta := eta) hI hr hUs hKs_comp hKs_sub
      (fun y hy ↦ (hattr y hy).ne) hc.isNormallyHyperbolicFast
  exact ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hC₁,
    fun ε hε ↦ ⟨hres ε hε, hfld ε hε, htop ε hε⟩, hsq, hbo, hd hc⟩

/-- Persistence of the repelling slow manifold family $M_{\pi,\epsilon}^+$
($\alpha > (-1)^k I(\theta)$): $C^{r+1}$-invariant persisting slow manifold with compactness,
homeomorphism and simple-connectedness equivalence, uniform $O(\epsilon^2)$ Taylor expansion, and
fast-time backward exponential contraction. -/
theorem poolSingle_slowManifold_pi_repelling {I : ℝ → ℝ} {lam eta : ℝ} {k : ℤ} {r : ℕ}
    {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hrep : ∀ y ∈ Us, (-1 : ℝ) ^ k * I y.2.2 < y.2.1) :
    ∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₁ C₀ C₁ μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Us Ks Set.univ (poolSinglePiGraph k) r Vs ε₁ C₀ h ∧ 0 ≤ C₁ ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        Nonempty (partialGraphSet Ks (poolSinglePiGraph k) ≃ₜ
          partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |h y ε - (k * Real.pi - y.1) *
          (1 + ε * lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1))| ≤ C₁ * ε ^ 2) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ h y ε - (k * Real.pi - y.1) *
          (1 + ε * lam / ((-1 : ℝ) ^ k * I y.2.2 - y.2.1))) =O[𝓝 (0 : ℝ)]
          fun ε : ℝ ↦ ε ^ 2) ∧
      HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Vs h ε₁ μ Cattr δ := by
  have hc := poolSingle_pi_isRepellingSlowFastCritical hUs hrep
  obtain ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hC₁, hres, hfld, htop, hsq, hbo, _, hd⟩ :=
    poolSinglePi_persisting_core (lam := lam) (eta := eta) hI hr hUs hKs_comp hKs_sub
      (fun y hy ↦ (hrep y hy).ne') hc.isNormallyHyperbolicFast
  exact ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hC₁,
    fun ε hε ↦ ⟨hres ε hε, hfld ε hε, htop ε hε⟩, hsq, hbo, hd hc⟩

private lemma poolSingleFGraph_contDiffOn {I : ℝ → ℝ} {m : WithTop ℕ∞} (hI : ContDiff ℝ m I)
    (sgn : Bool) (n : ℤ) {Us : Set (ℝ × ℝ × ℝ)} (hUs : IsOpen Us)
    (hdom : ∀ y ∈ Us, |I y.2.2| < |y.2.1|) :
    ContDiffOn ℝ m (poolSingleFGraph I sgn n) Us := by
  have hratio : ContDiffOn ℝ m (fun y : ℝ × ℝ × ℝ ↦ I y.2.2 / y.2.1) Us :=
    (hI.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.div
      (contDiff_fst.comp contDiff_snd).contDiffOn
      (fun y hy ↦ abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hdom y hy)))
  have harccos : ContDiffOn ℝ m (fun y : ℝ × ℝ × ℝ ↦ Real.arccos (I y.2.2 / y.2.1)) Us := by
    intro y hy
    have hα_pos : 0 < |y.2.1| := lt_of_le_of_lt (abs_nonneg _) (hdom y hy)
    have hlt : |I y.2.2 / y.2.1| < 1 := by rw [abs_div, div_lt_one hα_pos]; exact hdom y hy
    exact (((Real.contDiffAt_arccos (by linarith [(abs_lt.mp hlt).1])
      (by linarith [(abs_lt.mp hlt).2])).of_le le_top).comp y
      (hratio.contDiffAt (hUs.mem_nhds hy))).contDiffWithinAt
  have hbr : ContDiffOn ℝ m (fun y : ℝ × ℝ × ℝ ↦
      if sgn then Real.arccos (I y.2.2 / y.2.1) else -Real.arccos (I y.2.2 / y.2.1)) Us := by
    cases sgn
    · simpa using harccos.neg
    · simpa using harccos
  exact (hbr.sub contDiff_fst.contDiffOn).add contDiffOn_const

private lemma poolSingleF_persisting_core {I : ℝ → ℝ} {lam eta : ℝ} {sgn : Bool} {n : ℤ}
    {r : ℕ} {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hdom : ∀ y ∈ Us, |I y.2.2| < |y.2.1|)
    (hnh : IsNormallyHyperbolicFast (poolSingleFast I) Set.univ Us (poolSingleFGraph I sgn n)) :
    ∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₀ C₀ CF μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Us Ks Set.univ (poolSingleFGraph I sgn n) r Vs ε₀ C₀ h ∧ 0 ≤ CF ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        Nonempty (partialGraphSet Ks (poolSingleFGraph I sgn n) ≃ₜ
          partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        |y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2| ≤ CF * |ε|) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε) ∧
      (IsAttractingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSingleFGraph I sgn n) →
        HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Vs h ε₀ μ Cattr δ) ∧
      (IsRepellingSlowFastCritical (poolSingleFast I) Set.univ Us (poolSingleFGraph I sgn n) →
        HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Vs h ε₀ μ Cattr δ) := by
  have hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ poolSingleFast I q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Us ×ˢ Set.univ) :=
    (poolSingleFast_contDiff hI).contDiffOn
  have hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ poolSingleSlow I lam eta q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Us ×ˢ Set.univ) :=
    (poolSingleSlow_contDiff hI lam eta).contDiffOn
  have hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (poolSingleFGraph I sgn n) Us :=
    poolSingleFGraph_contDiffOn hI sgn n hUs hdom
  obtain ⟨Vs, ε₀, C₀, μ, Cattr, δ, h, hpers, hattr_imp, hrep_imp, _⟩ :=
    fenichel_slowManifold_persistence hr isOpen_univ hUs isOpen_univ trivial hKs_comp hKs_sub
      hf hg hh0 hnh
  obtain ⟨hres, hfld, htop⟩ :=
    poolSingle_graph_invariance_and_top hKs_comp (hh0.mono hKs_sub).continuousOn hpers
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₀_pos, hε₀_subI, hC₀_nn,
    hh_cd, hh_zero, hh_mem, hh_pde, hh_dist⟩
  obtain ⟨M₀, hM₀⟩ := hKs_comp.exists_bound_of_continuousOn
    (f := fun y : ℝ × ℝ × ℝ ↦ y.2.1) (continuous_fst.comp continuous_snd).continuousOn
  let M : ℝ := max M₀ 0
  have hα_bd : ∀ y ∈ Ks, |y.2.1| ≤ M := fun y hy ↦ by
    have hb : |y.2.1| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ y hy
    exact hb.trans (le_max_left _ _)
  have herr_pt : ∀ y ∈ Vs, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
      |y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2| ≤ |y.2.1| * (C₀ * |ε|) := fun y hy ε hε ↦ by
    have hα_ne : y.2.1 ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hdom y (hVs_subU hy)))
    have hI_eq : I y.2.2 = y.2.1 * Real.cos (y.1 + poolSingleFGraph I sgn n y) := by
      rw [poolSingleFGraph_angle_cos (sgn := sgn) (n := n) (hdom y (hVs_subU hy)),
        mul_div_cancel₀ _ hα_ne]
    rw [hI_eq, ← mul_sub, abs_mul]
    have hdiff : |(y.1 + h y ε) - (y.1 + poolSingleFGraph I sgn n y)| ≤ C₀ * |ε| := by
      simpa [Real.norm_eq_abs] using hh_dist y hy ε hε
    exact mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans hdiff) (abs_nonneg _)
  exact ⟨Vs, ε₀, C₀, M * C₀, μ, Cattr, δ, h,
    ⟨hVs_open, hKs_subV, hVs_subU, hε₀_pos, hε₀_subI, hC₀_nn, hh_cd, hh_zero, hh_mem, hh_pde,
      hh_dist⟩,
    mul_nonneg (le_max_right _ _) hC₀_nn,
    fun ε hε ↦ ⟨hres ε hε, hfld ε hε, htop ε hε⟩,
    fun y hy ε hε ↦ by
      calc |y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2|
        _ ≤ |y.2.1| * (C₀ * |ε|) := herr_pt y (hKs_subV hy) ε hε
        _ ≤ M * (C₀ * |ε|) := mul_le_mul_of_nonneg_right (hα_bd y hy)
          (mul_nonneg hC₀_nn (abs_nonneg ε))
        _ = M * C₀ * |ε| := (mul_assoc _ _ _).symm,
    fun y hy ↦ Asymptotics.isBigO_iff.mpr ⟨|y.2.1| * C₀, by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₀_pos)] with ε hε
      simpa only [Real.norm_eq_abs, mul_assoc] using herr_pt y hy ε hε⟩,
    hattr_imp, hrep_imp⟩

/-- Persistence of the attracting feedback-induced slow manifold family $M_{F,\epsilon}$
($\alpha > 0$, $|I(\theta)| < \alpha$): yields a $C^{r+1}$-invariant slow manifold graph
satisfying $\alpha \cos(\Omega + h(y, \epsilon)) = I(\theta) + O(\epsilon)$ uniformly on $K_s$
and fast-time forward exponential contraction. -/
theorem poolSingle_slowManifold_F_attracting {I : ℝ → ℝ} {lam eta : ℝ} {sgn : Bool} {n : ℤ}
    {r : ℕ} {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hdom : ∀ y ∈ Us, 0 < y.2.1 ∧ |I y.2.2| < y.2.1) :
    ∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₀ C₀ CF μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Us Ks Set.univ (poolSingleFGraph I sgn n) r Vs ε₀ C₀ h ∧ 0 ≤ CF ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        Nonempty (partialGraphSet Ks (poolSingleFGraph I sgn n) ≃ₜ
          partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        |y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2| ≤ CF * |ε|) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε) ∧
      HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Vs h ε₀ μ Cattr δ := by
  have hc := poolSingle_F_isAttractingSlowFastCritical (sgn := sgn) (n := n) hUs hdom
  obtain ⟨Vs, ε₀, C₀, CF, μ, Cattr, δ, h, hpers, hCF, htop, hbd, hbo, hd, _⟩ :=
    poolSingleF_persisting_core (lam := lam) (eta := eta) hI hr hUs hKs_comp hKs_sub
      (fun y hy ↦ by rw [abs_of_pos (hdom y hy).1]; exact (hdom y hy).2) hc.isNormallyHyperbolicFast
  exact ⟨Vs, ε₀, C₀, CF, μ, Cattr, δ, h, hpers, hCF, htop, hbd, hbo, hd hc⟩

/-- Persistence of the repelling feedback-induced slow manifold family $M_{F,\epsilon}$
($\alpha < 0$, $|I(\theta)| < -\alpha$): yields a $C^{r+1}$-invariant slow manifold graph
satisfying $\alpha \cos(\Omega + h(y, \epsilon)) = I(\theta) + O(\epsilon)$ uniformly on $K_s$
and fast-time backward exponential contraction. -/
theorem poolSingle_slowManifold_F_repelling {I : ℝ → ℝ} {lam eta : ℝ} {sgn : Bool} {n : ℤ}
    {r : ℕ} {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hdom : ∀ y ∈ Us, y.2.1 < 0 ∧ |I y.2.2| < -y.2.1) :
    ∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₀ C₀ CF μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Us Ks Set.univ (poolSingleFGraph I sgn n) r Vs ε₀ C₀ h ∧ 0 ≤ CF ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ Vs)
          (partialGraphSet Vs (fun y ↦ h y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet Ks (fun y ↦ h y ε)) ∧
        Nonempty (partialGraphSet Ks (poolSingleFGraph I sgn n) ≃ₜ
          partialGraphSet Ks (fun y ↦ h y ε)) ∧
        (IsSimplyConnected (partialGraphSet Ks (fun y ↦ h y ε)) ↔ IsSimplyConnected Ks)) ∧
      (∀ y ∈ Ks, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        |y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2| ≤ CF * |ε|) ∧
      (∀ y ∈ Vs,
        (fun ε : ℝ ↦ y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε) ∧
      HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ Vs h ε₀ μ Cattr δ := by
  have hc := poolSingle_F_isRepellingSlowFastCritical (sgn := sgn) (n := n) hUs hdom
  obtain ⟨Vs, ε₀, C₀, CF, μ, Cattr, δ, h, hpers, hCF, htop, hbd, hbo, _, hd⟩ :=
    poolSingleF_persisting_core (lam := lam) (eta := eta) hI hr hUs hKs_comp hKs_sub
      (fun y hy ↦ by rw [abs_of_neg (hdom y hy).1]; exact (hdom y hy).2) hc.isNormallyHyperbolicFast
  exact ⟨Vs, ε₀, C₀, CF, μ, Cattr, δ, h, hpers, hCF, htop, hbd, hbo, hd hc⟩

private lemma poolSingle_shift_rescaled_traj {I : ℝ → ℝ} {lam eta ε δ : ℝ} {c : ℤ}
    {Vs : Set (ℝ × ℝ × ℝ)} {h : (ℝ × ℝ × ℝ) → ℝ → ℝ} {x : ℝ → ℝ} {y : ℝ → ℝ × ℝ × ℝ} {T : ℝ}
    (hsol : ∀ τ ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ (x s, y s))
        (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε (x τ, y τ)) τ ∧
      x τ ∈ Set.univ ∧ y τ ∈ shiftOmega (2 * (c : ℝ) * Real.pi) '' Vs ∧
      ‖x τ - h (shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y τ)) ε‖ ≤ δ) :
    ∀ τ ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ (x s, shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y s)))
        (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε
          (x τ, shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y τ))) τ ∧
      x τ ∈ Set.univ ∧ shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y τ) ∈ Vs ∧
      ‖x τ - h (shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y τ)) ε‖ ≤ δ := by
  intro s hs
  obtain ⟨hd, _, ⟨y₀, hy₀, hy0_eq⟩, hnorm⟩ := hsol s hs
  have hy'_eq : shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y s) = y₀ := by
    rw [← hy0_eq]; ext <;> simp [shiftOmega]
  have hys_shift : HasDerivAt (fun u ↦ shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y u))
      (ε • poolSingleSlow I lam eta (x s) (y s) ε) s := by
    simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using
      (hasFDerivAt_shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y s)).comp_hasDerivAt s
        (hasDerivAt_proj_snd hd)
  have hsin_eq : Real.sin (y₀.1 + 2 * (c : ℝ) * Real.pi + x s) = Real.sin (y₀.1 + x s) := by
    rw [show y₀.1 + 2 * (c : ℝ) * Real.pi + x s = (y₀.1 + x s) + (c : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi _ c
  have hcos_eq : Real.cos (y₀.1 + 2 * (c : ℝ) * Real.pi + x s) = Real.cos (y₀.1 + x s) := by
    rw [show y₀.1 + 2 * (c : ℝ) * Real.pi + x s = (y₀.1 + x s) + (c : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_int_mul_two_pi _ c
  have hvec : slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε (x s, y s) =
      slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε
        (x s, shiftOmega (-(2 * (c : ℝ) * Real.pi)) (y s)) := by
    rw [hy'_eq, ← hy0_eq]
    simp only [slowFastRescale_apply, poolSingleFast, poolSingleSlow, shiftOmega, hsin_eq, hcos_eq]
  exact ⟨by rw [← hvec]; exact (hasDerivAt_proj_fst hd).prodMk hys_shift,
    trivial, hy'_eq ▸ hy₀, hnorm⟩

private lemma poolSingle_shift_family_core {I : ℝ → ℝ} {lam eta ε₁ C₀ μ Cattr δ : ℝ} {r : ℕ}
    {Us Ks Vs : Set (ℝ × ℝ × ℝ)} {h0 : (ℝ × ℝ × ℝ) → ℝ} {h : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks)
    (hpers : IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
      Set.univ Us Ks Set.univ h0 r Vs ε₁ C₀ h)
    (hh0_cont : ContinuousOn h0 Ks) :
    ∃ (S : ℕ), 0 < S ∧
      let U (m : ℤ) := shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) '' Us
      let V (m : ℤ) := shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) '' Vs
      let K (m : ℤ) := shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) '' Ks
      let h0m (m : ℤ) (y : ℝ × ℝ × ℝ) := h0 (shiftOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) y)
      let hm (m : ℤ) (y : ℝ × ℝ × ℝ) (ε : ℝ) :=
        h (shiftOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) y) ε
      (∀ m : ℤ, IsOpen (U m) ∧ IsOpen (V m) ∧ K m ⊆ V m ∧ V m ⊆ U m ∧ IsCompact (K m) ∧
        Nonempty (K m ≃ₜ Ks) ∧ ((K m).Nonempty ↔ Ks.Nonempty) ∧
        (IsSimplyConnected (K m) ↔ IsSimplyConnected Ks)) ∧
      (∀ m : ℤ, IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ (U m) (K m) Set.univ (h0m m) r (V m) ε₁ C₀ (hm m)) ∧
      (∀ m : ℤ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ hm m y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ hm m y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet (K m) (fun y ↦ hm m y ε)) ∧
        Nonempty (partialGraphSet (K m) (h0m m) ≃ₜ
          partialGraphSet (K m) (fun y ↦ hm m y ε)) ∧
        (IsSimplyConnected (partialGraphSet (K m) (fun y ↦ hm m y ε)) ↔
          IsSimplyConnected Ks)) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, Pairwise fun m₁ m₂ : ℤ ↦
        Disjoint (partialGraphSet (K m₁) (fun y ↦ hm m₁ y ε))
          (partialGraphSet (K m₂) (fun y ↦ hm m₂ y ε))) ∧
      (HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Vs h ε₁ μ Cattr δ →
        ∀ m : ℤ, HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ (V m) (hm m) ε₁ μ Cattr δ) ∧
      (HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Vs h ε₁ μ Cattr δ →
        ∀ m : ℤ, HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ (V m) (hm m) ε₁ μ Cattr δ) := by
  rcases hpers with ⟨hVs_open, hKs_subV, hVs_subU, hε₁_pos, hε₁_subI, hC₀_nn,
    hh_cd, hh_zero, hh_mem, hh_pde, hh_dist⟩
  obtain ⟨R₀, hR₀⟩ := hKs_comp.exists_bound_of_continuousOn continuous_fst.continuousOn
  let R : ℝ := max R₀ 0 + 1
  have hR_lt : ∀ y ∈ Ks, |y.1| < R := fun y hy ↦ by
    have hb : |y.1| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ y hy
    linarith [le_max_left R₀ 0, le_max_right R₀ 0]
  let S : ℕ := ⌈R / Real.pi⌉₊ + 1
  have hS_pos : 0 < S := Nat.succ_pos _
  have hR_lt_Spi : R < (S : ℝ) * Real.pi := by
    have hc := Nat.le_ceil (R / Real.pi)
    have hcast : (S : ℝ) = (⌈R / Real.pi⌉₊ : ℝ) + 1 := by simp [S]
    exact (div_lt_iff₀ Real.pi_pos).mp (by linarith)
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hk1 : (1 : ℕ∞) ≤ (r + 1 : ℕ∞) := by simp
  have hpers_shift : ∀ m : ℤ,
      let c : ℝ := 2 * ((S * m : ℤ) : ℝ) * Real.pi
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
        Set.univ (shiftOmega c '' Us) (shiftOmega c '' Ks) Set.univ
        (fun y ↦ h0 (shiftOmega (-c) y)) r (shiftOmega c '' Vs) ε₁ C₀
        (fun y ε ↦ h (shiftOmega (-c) y) ε) := fun m ↦ by
    let kshift : ℤ := S * m; let c : ℝ := 2 * (kshift : ℝ) * Real.pi
    have hVm_open : IsOpen (shiftOmega c '' Vs) := (shiftOmegaHomeomorph c).isOpenMap _ hVs_open
    have hhm_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
        (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ h (shiftOmega (-c) p.1) p.2)
        ((shiftOmega c '' Vs) ×ˢ Metric.ball 0 ε₁) :=
      hh_cd.comp ((((contDiff_shiftOmega (-c)).comp contDiff_fst).prodMk
        contDiff_snd).of_le le_top).contDiffOn
        (by rintro ⟨_, ε⟩ ⟨⟨y, hy, rfl⟩, hε⟩
            exact ⟨by simpa [shiftOmega] using hy, hε⟩)
    refine ⟨hVm_open, Set.image_mono hKs_subV, Set.image_mono hVs_subU, hε₁_pos, hε₁_subI,
      hC₀_nn, hhm_cd, ?_, fun _ _ _ _ ↦ trivial, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hinv : shiftOmega (-c) (shiftOmega c y) = y := by ext <;> simp [shiftOmega]
      dsimp only; rw [hinv]; exact hh_zero y hy
    · rintro _ ⟨y, hy, rfl⟩ ε hε
      have hinv : shiftOmega (-c) (shiftOmega c y) = y := by ext <;> simp [shiftOmega]
      have hdiff_h : DifferentiableAt ℝ (fun y' ↦ h y' ε) (shiftOmega (-c) (shiftOmega c y)) := by
        rw [hinv]
        exact ((hh_cd.contDiffAt ((hVs_open.prod Metric.isOpen_ball).mem_nhds ⟨hy, hε⟩)).comp y
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by positivity)
      have hfd_comp : fderiv ℝ (fun y' ↦ h (shiftOmega (-c) y') ε) (shiftOmega c y) =
          fderiv ℝ (fun y' ↦ h y' ε) y := by
        have hcomp := (hdiff_h.hasFDerivAt.comp (shiftOmega c y)
          (hasFDerivAt_shiftOmega (-c) (shiftOmega c y))).fderiv
        have hfun : (fun y' ↦ h (shiftOmega (-c) y') ε) = (fun y' ↦ h y' ε) ∘ shiftOmega (-c) :=
          rfl
        rw [hfun]; simpa only [hinv, ContinuousLinearMap.comp_id] using hcomp
      have hsin : Real.sin (y.1 + c + h y ε) = Real.sin (y.1 + h y ε) := by
        rw [show y.1 + c + h y ε = (y.1 + h y ε) + (kshift : ℝ) * (2 * Real.pi) by simp [c]; ring]
        exact Real.sin_add_int_mul_two_pi _ kshift
      have hcos : Real.cos (y.1 + c + h y ε) = Real.cos (y.1 + h y ε) := by
        rw [show y.1 + c + h y ε = (y.1 + h y ε) + (kshift : ℝ) * (2 * Real.pi) by simp [c]; ring]
        exact Real.cos_add_int_mul_two_pi _ kshift
      have hf_eq : poolSingleFast I (h y ε) (shiftOmega c y) ε =
          poolSingleFast I (h y ε) y ε := by
        simp only [poolSingleFast_def, shiftOmega, hsin, hcos]
      have hg_eq : poolSingleSlow I lam eta (h y ε) (shiftOmega c y) ε =
          poolSingleSlow I lam eta (h y ε) y ε := by
        simp only [poolSingleSlow_def, shiftOmega, hcos]
      rw [invarianceResidualPDE_apply, hfd_comp, hinv, hf_eq, hg_eq]
      exact hh_pde y hy ε hε
    · rintro _ ⟨y, hy, rfl⟩ ε hε
      have hinv : shiftOmega (-c) (shiftOmega c y) = y := by ext <;> simp [shiftOmega]
      dsimp only; rw [hinv]; exact hh_dist y hy ε hε
  refine ⟨S, hS_pos, fun m ↦ ?_, hpers_shift, fun m ε hε ↦ ?_, fun ε _ m₁ m₂ hne ↦ ?_,
    fun ⟨hμ, hCa, hδ, hdec⟩ m ↦ ⟨hμ, hCa, hδ, fun ε hε _ _ _ hsol τ hτ ↦
      hdec ε hε (poolSingle_shift_rescaled_traj hsol) τ hτ⟩,
    fun ⟨hμ, hCa, hδ, hdec⟩ m ↦ ⟨hμ, hCa, hδ, fun ε hε _ _ _ hsol τ hτ ↦
      hdec ε hε (poolSingle_shift_rescaled_traj hsol) τ hτ⟩⟩
  · let c : ℝ := 2 * ((S * m : ℤ) : ℝ) * Real.pi
    exact ⟨(shiftOmegaHomeomorph c).isOpenMap _ hUs,
      (shiftOmegaHomeomorph c).isOpenMap _ hVs_open,
      Set.image_mono hKs_subV, Set.image_mono hVs_subU,
      hKs_comp.image (shiftOmegaHomeomorph c).continuous,
      ⟨((shiftOmegaHomeomorph c).image Ks).symm⟩, Set.image_nonempty,
      (shiftOmegaHomeomorph c).isSimplyConnected_image⟩
  · let c : ℝ := 2 * ((S * m : ℤ) : ℝ) * Real.pi
    have hVm_open : IsOpen (shiftOmega c '' Vs) := (shiftOmegaHomeomorph c).isOpenMap _ hVs_open
    have hhm_cd : ContDiffOn ℝ (r + 1 : ℕ∞) (fun y ↦ h (shiftOmega (-c) y) ε)
        (shiftOmega c '' Vs) :=
      (hh_cd.comp (((contDiff_shiftOmega (-c)).prodMk contDiff_const).of_le le_top).contDiffOn
        (by rintro _ ⟨y, hy, rfl⟩; exact ⟨by simpa [shiftOmega] using hy, hε⟩)).of_le
        (le_of_eq (by push_cast; rfl))
    have hh0_contK : ContinuousOn (fun y ↦ h0 (shiftOmega (-c) y)) (shiftOmega c '' Ks) := by
      refine hh0_cont.comp ((shiftOmegaHomeomorph (-c)).continuous.continuousOn) ?_
      rintro _ ⟨y, hy, rfl⟩; simpa [shiftOmega] using hy
    have hhm_contK := hhm_cd.continuousOn.mono (Set.image_mono hKs_subV)
    obtain ⟨_, _, _, _, _, _, _, _, _, hpde_all, _⟩ := hpers_shift m
    have hpde_m : ∀ y ∈ shiftOmega c '' Vs,
        invarianceResidualPDE (poolSingleFast I) (poolSingleSlow I lam eta)
          (fun y' ε' ↦ h (shiftOmega (-c) y') ε') y ε = 0 := fun y hy ↦ hpde_all y hy ε hε
    exact ⟨by rw [← hfin]; exact (isCkInvariantSubmanifold_slowFastRescale_iff hk1 isOpen_univ
        hVm_open ε hhm_cd (fun _ _ ↦ trivial)).mpr hpde_m,
      fun hε_ne ↦ by rw [← hfin]; exact (isCkInvariantSubmanifold_slowFastField_iff hk1 isOpen_univ
        hVm_open hε_ne hhm_cd (fun _ _ ↦ trivial)).mpr hpde_m,
      isCompact_partialGraphSet (hKs_comp.image (shiftOmegaHomeomorph c).continuous) hhm_contK,
      ⟨partialGraphHomeomorphBetween hh0_contK hhm_contK⟩,
      by rw [isSimplyConnected_partialGraphSet_iff hhm_contK]
         exact (shiftOmegaHomeomorph c).isSimplyConnected_image⟩
  · dsimp only
    rw [Set.disjoint_left]
    rintro ⟨ω, y⟩ ⟨⟨y₁, hy₁, hy1_eq⟩, _⟩ ⟨⟨y₂, hy₂, hy2_eq⟩, _⟩
    have h1 := congrArg Prod.fst (hy1_eq.trans hy2_eq.symm)
    simp only [shiftOmega] at h1
    have hdiff_eq : (2 : ℝ) * ((S : ℝ) * ((m₁ - m₂ : ℤ) : ℝ)) * Real.pi = y₂.1 - y₁.1 := by
      push_cast at h1 ⊢; linarith
    have hm_abs : (1 : ℝ) ≤ |((m₁ - m₂ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hS_le : (S : ℝ) ≤ (S : ℝ) * |((m₁ - m₂ : ℤ) : ℝ)| :=
      le_mul_of_one_le_right (Nat.cast_nonneg S) hm_abs
    have hbound1 : 2 * R < |y₂.1 - y₁.1| := by
      rw [← hdiff_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Nat.cast_pos.mpr hS_pos), abs_of_pos Real.pi_pos]
      nlinarith [hR_lt_Spi, Real.pi_pos, hS_le]
    have hbound2 : |y₂.1 - y₁.1| < 2 * R :=
      (abs_sub _ _).trans_lt (by linarith [hR_lt y₂ hy₂, hR_lt y₁ hy₁])
    linarith

/-- Uniform-$\epsilon_1$ infinite pairwise-disjoint family of slow invariant manifolds of type
$M_{\pi,\epsilon}^-$ (attracting) or $M_{\pi,\epsilon}^+$ (repelling) via $2\pi\mathbb{Z}$
translation symmetry in $\Omega$. -/
theorem poolSingle_exists_infinitely_many_pi {I : ℝ → ℝ} {lam eta : ℝ} {k : ℤ} {r : ℕ}
    {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hne : ∀ y ∈ Us, y.2.1 ≠ (-1 : ℝ) ^ k * I y.2.2) :
    ∃ (S : ℕ) (ε₁ C₀ C₁ μ Cattr δ : ℝ) (V K : ℤ → Set (ℝ × ℝ × ℝ))
      (h : ℤ → (ℝ × ℝ × ℝ) → ℝ → ℝ),
      0 < S ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ m : ℤ,
        let km : ℤ := k + 2 * (S * m : ℤ)
        let Um : Set (ℝ × ℝ × ℝ) :=
          (fun y : ℝ × ℝ × ℝ ↦ (y.1 + 2 * ((S * m : ℤ) : ℝ) * Real.pi, y.2)) '' Us
        K m = (fun y : ℝ × ℝ × ℝ ↦ (y.1 + 2 * ((S * m : ℤ) : ℝ) * Real.pi, y.2)) '' Ks ∧
        IsOpen (V m) ∧ K m ⊆ V m ∧ V m ⊆ Um ∧ IsCompact (K m) ∧
        Nonempty (K m ≃ₜ Ks) ∧ ((K m).Nonempty ↔ Ks.Nonempty) ∧
        (IsSimplyConnected (K m) ↔ IsSimplyConnected Ks) ∧
        (∀ y ∈ V m, (-1 : ℝ) ^ km * I y.2.2 - y.2.1 ≠ 0) ∧
        IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Um (K m) Set.univ (poolSinglePiGraph km) r (V m) ε₁ C₀ (h m)) ∧
      (∀ m : ℤ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ h m y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ h m y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
        Nonempty (partialGraphSet (K m) (poolSinglePiGraph (k + 2 * (S * m : ℤ))) ≃ₜ
          partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
        (IsSimplyConnected (partialGraphSet (K m) (fun y ↦ h m y ε)) ↔
          IsSimplyConnected Ks)) ∧
      (∀ m : ℤ, ∀ y ∈ K m, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |h m y ε - ((k + 2 * (S * m : ℤ)) * Real.pi - y.1) *
          (1 + ε * lam / ((-1 : ℝ) ^ (k + 2 * (S * m : ℤ)) * I y.2.2 - y.2.1))| ≤
          C₁ * ε ^ 2) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, Pairwise fun m₁ m₂ : ℤ ↦
        Disjoint (partialGraphSet (K m₁) (fun y ↦ h m₁ y ε))
          (partialGraphSet (K m₂) (fun y ↦ h m₂ y ε))) ∧
      ((∀ y ∈ Us, y.2.1 < (-1 : ℝ) ^ k * I y.2.2) →
        ∀ m : ℤ, HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ (V m) (h m) ε₁ μ Cattr δ) ∧
      ((∀ y ∈ Us, (-1 : ℝ) ^ k * I y.2.2 < y.2.1) →
        ∀ m : ℤ, HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ (V m) (h m) ε₁ μ Cattr δ) := by
  have hnh : IsNormallyHyperbolicFast (poolSingleFast I) Set.univ Us (poolSinglePiGraph k) := by
    refine ⟨⟨isOpen_univ, hUs, fun _ _ ↦ trivial, fun y _ ↦ ?_⟩, fun y hy ↦ ?_⟩
    · simp [poolSingleFast, show y.1 + poolSinglePiGraph k y = k * Real.pi by
        simp [poolSinglePiGraph], Real.sin_int_mul_pi]
    · obtain ⟨hdiff, hfd⟩ := poolSingle_fderiv_fast_at_pi I k y
      refine ⟨hdiff, fun z hz ↦ ?_⟩
      rw [hfd] at hz; rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
      exact sub_ne_zero.mpr (hne y hy)
  obtain ⟨Vs, ε₁, C₀, C₁, μ, Cattr, δ, h, hpers, hC₁, _, _, _, hsq, _, hattr_dec, hrep_dec⟩ :=
    poolSinglePi_persisting_core (lam := lam) (eta := eta) hI hr hUs hKs_comp hKs_sub hne hnh
  have hh0_cont : ContinuousOn (poolSinglePiGraph k) Ks :=
    (continuous_const.sub continuous_fst).continuousOn
  obtain ⟨S, hS_pos, hdoms, hpers_m, hinv, hdisj, hdec_a, hdec_r⟩ :=
    poolSingle_shift_family_core hUs hKs_comp hpers hh0_cont
  have hgraph_eq : ∀ m : ℤ,
      (fun y : ℝ × ℝ × ℝ ↦
        poolSinglePiGraph k (shiftOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) y)) =
        poolSinglePiGraph (k + 2 * (S * m : ℤ)) := fun m ↦ by
    ext y; simp only [poolSinglePiGraph, shiftOmega]; push_cast; ring
  refine ⟨S, ε₁, C₀, C₁, μ, Cattr, δ, _, _, _, hS_pos, hpers.2.2.2.1, hpers.2.2.2.2.2.1, hC₁,
    fun m ↦ ?_, fun m ε hε ↦ ?_, ?_, hdisj,
    fun ha ↦ hdec_a (hattr_dec (poolSingle_pi_isAttractingSlowFastCritical hUs ha)),
    fun hrp ↦ hdec_r (hrep_dec (poolSingle_pi_isRepellingSlowFastCritical hUs hrp))⟩
  · obtain ⟨_, hVm_open, hKm_sub, hVm_sub, hKm_comp, hKm_homeo, hKm_ne, hKm_sc⟩ := hdoms m
    obtain ⟨a, b, c, d, e, f, g, hz, hmem, hpde, hdist⟩ := hpers_m m
    refine ⟨rfl, hVm_open, hKm_sub, hVm_sub, hKm_comp, hKm_homeo, hKm_ne, hKm_sc, ?_,
      ⟨a, b, c, d, e, f, g, fun y hy ↦ (hz y hy).trans (congrFun (hgraph_eq m) y),
        hmem, hpde, fun y hy ε hε ↦ by
          simpa only [← congrFun (hgraph_eq m) y] using hdist y hy ε hε⟩⟩
    rintro _ ⟨y₀, hy₀, rfl⟩
    have hy₀_mem : y₀ ∈ Us := hpers.2.2.1 hy₀
    rw [neg_one_zpow_add_two_mul k (S * m)]
    exact sub_ne_zero.mpr (hne y₀ hy₀_mem).symm
  · obtain ⟨h1, h2, h3, ⟨eh⟩, h4⟩ := hinv m ε hε
    exact ⟨h1, h2, h3,
      ⟨(Homeomorph.setCongr (congrArg (partialGraphSet _) (hgraph_eq m).symm)).trans eh⟩, h4⟩
  · intro m y hy ε hε; rcases hy with ⟨y₀, hy₀, rfl⟩
    have hinv_pt : shiftOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi))
        (shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀) = y₀ := by ext <;> simp [shiftOmega]
    have hang : ((k : ℝ) + 2 * ((S * m : ℤ) : ℝ)) * Real.pi -
        (shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀).1 = (k : ℝ) * Real.pi - y₀.1 := by
      simp only [shiftOmega]; ring
    rw [hinv_pt, neg_one_zpow_add_two_mul k (S * m), hang]
    exact hsq y₀ hy₀ ε hε

/-- Uniform-$\epsilon_1$ infinite pairwise-disjoint family of feedback-induced slow invariant
manifolds of type $M_{F,\epsilon}$ (attracting when $\alpha > 0$, repelling when $\alpha < 0$)
via $2\pi\mathbb{Z}$ translation symmetry in $\Omega$. -/
theorem poolSingle_exists_infinitely_many_F {I : ℝ → ℝ} {lam eta : ℝ} {sgn : Bool} {n : ℤ}
    {r : ℕ} {Us Ks : Set (ℝ × ℝ × ℝ)} (hI : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) I) (hr : 1 ≤ r)
    (hUs : IsOpen Us) (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hdom : ∀ y ∈ Us, |I y.2.2| < |y.2.1|) :
    ∃ (S : ℕ) (ε₁ C₀ CF μ Cattr δ : ℝ) (V K : ℤ → Set (ℝ × ℝ × ℝ))
      (h : ℤ → (ℝ × ℝ × ℝ) → ℝ → ℝ),
      0 < S ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧ 0 ≤ CF ∧
      (∀ m : ℤ,
        let nm : ℤ := n + S * m
        let Um : Set (ℝ × ℝ × ℝ) :=
          (fun y : ℝ × ℝ × ℝ ↦ (y.1 + 2 * ((S * m : ℤ) : ℝ) * Real.pi, y.2)) '' Us
        K m = (fun y : ℝ × ℝ × ℝ ↦ (y.1 + 2 * ((S * m : ℤ) : ℝ) * Real.pi, y.2)) '' Ks ∧
        IsOpen (V m) ∧ K m ⊆ V m ∧ V m ⊆ Um ∧ IsCompact (K m) ∧
        Nonempty (K m ≃ₜ Ks) ∧ ((K m).Nonempty ↔ Ks.Nonempty) ∧
        (IsSimplyConnected (K m) ↔ IsSimplyConnected Ks) ∧
        (∀ y ∈ V m, |I y.2.2| < |y.2.1|) ∧
        IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ Um (K m) Set.univ (poolSingleFGraph I sgn nm) r (V m) ε₁ C₀ (h m)) ∧
      (∀ m : ℤ, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ h m y ε)) 3
          (slowFastRescale (poolSingleFast I) (poolSingleSlow I lam eta) ε) ∧
        (ε ≠ 0 → IsCkInvariantSubmanifold (r + 1 : ℕ∞) (Set.univ ×ˢ V m)
          (partialGraphSet (V m) (fun y ↦ h m y ε)) 3
          (slowFastField (poolSingleFast I) (poolSingleSlow I lam eta) ε)) ∧
        IsCompact (partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
        Nonempty (partialGraphSet (K m) (poolSingleFGraph I sgn (n + S * m)) ≃ₜ
          partialGraphSet (K m) (fun y ↦ h m y ε)) ∧
        (IsSimplyConnected (partialGraphSet (K m) (fun y ↦ h m y ε)) ↔
          IsSimplyConnected Ks)) ∧
      (∀ m : ℤ, ∀ y ∈ K m, h m y 0 = poolSingleFGraph I sgn (n + S * m) y) ∧
      (∀ m : ℤ, ∀ y ∈ K m, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |y.2.1 * Real.cos (y.1 + h m y ε) - I y.2.2| ≤ CF * |ε|) ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁, Pairwise fun m₁ m₂ : ℤ ↦
        Disjoint (partialGraphSet (K m₁) (fun y ↦ h m₁ y ε))
          (partialGraphSet (K m₂) (fun y ↦ h m₂ y ε))) ∧
      ((∀ y ∈ Us, 0 < y.2.1) →
        ∀ m : ℤ, HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ (V m) (h m) ε₁ μ Cattr δ) ∧
      ((∀ y ∈ Us, y.2.1 < 0) →
        ∀ m : ℤ, HasFastRepellingDecay (poolSingleFast I) (poolSingleSlow I lam eta)
          Set.univ (V m) (h m) ε₁ μ Cattr δ) := by
  have hnh : IsNormallyHyperbolicFast (poolSingleFast I) Set.univ Us
      (poolSingleFGraph I sgn n) := by
    refine ⟨⟨isOpen_univ, hUs, fun _ _ ↦ trivial, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
    · have hα_ne : y.2.1 ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hdom y hy))
      simp [poolSingleFast, poolSingleFGraph_angle_cos (sgn := sgn) (n := n) (hdom y hy),
        mul_div_cancel₀ _ hα_ne]
    · obtain ⟨hdiff, hfd⟩ := poolSingle_fderiv_fast_at_F (sgn := sgn) (n := n) (hdom y hy)
      have hα_ne : y.2.1 ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) (hdom y hy))
      have hsin_pos := (poolSingleFGraph_angle_sin_sq (sgn := sgn) (n := n) (hdom y hy)).2
      refine ⟨hdiff, fun z hz ↦ ?_⟩
      rw [hfd] at hz; rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
      exact mul_ne_zero (neg_ne_zero.mpr hα_ne) hsin_pos.ne'
  obtain ⟨Vs, ε₁, C₀, CF, μ, Cattr, δ, h, hpers, hCF, _, hbd, _, hattr_dec, hrep_dec⟩ :=
    poolSingleF_persisting_core (lam := lam) (eta := eta) hI hr hUs hKs_comp hKs_sub hdom hnh
  have hh0_cont : ContinuousOn (poolSingleFGraph I sgn n) Ks :=
    ((poolSingleFGraph_contDiffOn hI sgn n hUs hdom).mono hKs_sub).continuousOn
  obtain ⟨S, hS_pos, hdoms, hpers_m, hinv, hdisj, hdec_a, hdec_r⟩ :=
    poolSingle_shift_family_core hUs hKs_comp hpers hh0_cont
  have hgraph_eq : ∀ m : ℤ,
      (fun y : ℝ × ℝ × ℝ ↦
        poolSingleFGraph I sgn n (shiftOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi)) y)) =
        poolSingleFGraph I sgn (n + S * m) := fun m ↦ by
    ext y; simp only [poolSingleFGraph, shiftOmega]; push_cast; ring
  refine ⟨S, ε₁, C₀, CF, μ, Cattr, δ, _, _, _, hS_pos, hpers.2.2.2.1, hpers.2.2.2.2.2.1, hCF,
    fun m ↦ ?_, fun m ε hε ↦ ?_, ?_, ?_, hdisj,
    fun ha ↦ hdec_a (hattr_dec (poolSingle_F_isAttractingSlowFastCritical (sgn := sgn) (n := n)
      hUs fun y hy ↦ ⟨ha y hy, by rw [← abs_of_pos (ha y hy)]; exact hdom y hy⟩)),
    fun hrp ↦ hdec_r (hrep_dec (poolSingle_F_isRepellingSlowFastCritical (sgn := sgn) (n := n)
      hUs fun y hy ↦ ⟨hrp y hy, by rw [← abs_of_neg (hrp y hy)]; exact hdom y hy⟩))⟩
  · obtain ⟨_, hVm_open, hKm_sub, hVm_sub, hKm_comp, hKm_homeo, hKm_ne, hKm_sc⟩ := hdoms m
    obtain ⟨a, b, c, d, e, f, g, hz, hmem, hpde, hdist⟩ := hpers_m m
    refine ⟨rfl, hVm_open, hKm_sub, hVm_sub, hKm_comp, hKm_homeo, hKm_ne, hKm_sc, ?_,
      ⟨a, b, c, d, e, f, g, fun y hy ↦ (hz y hy).trans (congrFun (hgraph_eq m) y),
        hmem, hpde, fun y hy ε hε ↦ by
          simpa only [← congrFun (hgraph_eq m) y] using hdist y hy ε hε⟩⟩
    rintro _ ⟨y₀, hy₀, rfl⟩
    exact hdom y₀ (hpers.2.2.1 hy₀)
  · obtain ⟨h1, h2, h3, ⟨eh⟩, h4⟩ := hinv m ε hε
    exact ⟨h1, h2, h3,
      ⟨(Homeomorph.setCongr (congrArg (partialGraphSet _) (hgraph_eq m).symm)).trans eh⟩, h4⟩
  · intro m y hy; rcases hy with ⟨y₀, hy₀, rfl⟩
    have hinv_pt : shiftOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi))
        (shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀) = y₀ := by ext <;> simp [shiftOmega]
    rw [hinv_pt, hpers.2.2.2.2.2.2.2.1 y₀ (hpers.2.1 hy₀)]
    simp only [poolSingleFGraph, shiftOmega]; push_cast; ring
  · intro m y hy ε hε; rcases hy with ⟨y₀, hy₀, rfl⟩
    have hinv_pt : shiftOmega (-(2 * ((S * m : ℤ) : ℝ) * Real.pi))
        (shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀) = y₀ := by ext <;> simp [shiftOmega]
    have hcos : Real.cos ((shiftOmega (2 * ((S * m : ℤ) : ℝ) * Real.pi) y₀).1 + h y₀ ε) =
        Real.cos (y₀.1 + h y₀ ε) := by
      simp only [shiftOmega, show y₀.1 + 2 * ((S * m : ℤ) : ℝ) * Real.pi + h y₀ ε =
        (y₀.1 + h y₀ ε) + ((S * m : ℤ) : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_add_int_mul_two_pi _ _
    rw [hinv_pt, hcos]; exact hbd y₀ hy₀ ε hε

end SlowManifoldPersistence

/-! ### Intended-domain witness on $I(\theta) = 2 \cos(30 \theta)$ -/

section IntendedDomainWitness

/-- Intended-domain non-vacuity witness on $I(\theta) = 2 \cos(30 \theta)$, $\lambda = 1$,
$\eta = 2$: instantiates both the attracting $M_{\pi,\epsilon}^-$ persistence theorem (containing
$\alpha = 0$) and the attracting $M_{F,\epsilon}$ persistence theorem (at $\alpha \in [3, 4]$) on
compact, simply-connected 3-dimensional boxes. -/
theorem poolSingle_cosine_witness :
    let I : ℝ → ℝ := fun θ ↦ 2 * Real.cos (30 * θ)
    let Kpi : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (-1) 1 ×ˢ Set.Icc 0 (1 / 2) ×ˢ Set.Icc (-(Real.pi / 120)) (Real.pi / 120)
    let KF : Set (ℝ × ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc 3 4 ×ˢ Set.Icc (-1) 1
    (∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₁ C₀ C₁ μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I 1 2)
        Set.univ (Set.univ ×ˢ Set.Iio 1 ×ˢ Set.Ioo (-(Real.pi / 90)) (Real.pi / 90))
        Kpi Set.univ (poolSinglePiGraph 0) 1 Vs ε₁ C₀ h ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        IsCompact (partialGraphSet Kpi (fun y ↦ h y ε)) ∧
        IsSimplyConnected (partialGraphSet Kpi (fun y ↦ h y ε))) ∧
      (∀ y ∈ Kpi, ∀ ε ∈ Metric.ball (0 : ℝ) ε₁,
        |h y ε - (-y.1) * (1 + ε / (I y.2.2 - y.2.1))| ≤ C₁ * ε ^ 2) ∧
      HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I 1 2)
        Set.univ Vs h ε₁ μ Cattr δ) ∧
    (∃ (Vs : Set (ℝ × ℝ × ℝ)) (ε₀ C₀ CF μ Cattr δ : ℝ) (h : (ℝ × ℝ × ℝ) → ℝ → ℝ),
      IsPersistingSlowManifold (poolSingleFast I) (poolSingleSlow I 1 2)
        Set.univ (Set.univ ×ˢ Set.Ioi (5 / 2) ×ˢ Set.univ)
        KF Set.univ (poolSingleFGraph I true 0) 1 Vs ε₀ C₀ h ∧
      (∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        IsCompact (partialGraphSet KF (fun y ↦ h y ε)) ∧
        IsSimplyConnected (partialGraphSet KF (fun y ↦ h y ε))) ∧
      (∀ y ∈ KF, ∀ ε ∈ Metric.ball (0 : ℝ) ε₀,
        |y.2.1 * Real.cos (y.1 + h y ε) - I y.2.2| ≤ CF * |ε|) ∧
      HasFastAttractingDecay (poolSingleFast I) (poolSingleSlow I 1 2)
        Set.univ Vs h ε₀ μ Cattr δ) := by
  intro I Kpi KF
  have hI : ContDiff ℝ ((1 + 2 : ℕ) : WithTop ℕ∞) I :=
    contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id))
  have hKpi_sc : IsSimplyConnected Kpi := by
    have _ : ContractibleSpace Kpi :=
      ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).contractibleSpace
        ⟨(0, 0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    exact (inferInstance : SimplyConnectedSpace Kpi)
  have hattr_pi : ∀ y : ℝ × ℝ × ℝ,
      y ∈ Set.univ ×ˢ Set.Iio (1 : ℝ) ×ˢ Set.Ioo (-(Real.pi / 90)) (Real.pi / 90) →
      y.2.1 < (-1 : ℝ) ^ (0 : ℤ) * I y.2.2 := by
    rintro ⟨Ω, α, θ⟩ ⟨_, hα, hθ1, hθ2⟩
    have habs : |30 * θ| < Real.pi / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hcos_gt : 1 / 2 < Real.cos (30 * θ) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (30 * θ)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [habs, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
    have hα_lt : α < 1 := hα
    simp only [I, zpow_zero, one_mul]; linarith
  obtain ⟨Vs₁, ε₁, C₀₁, C₁, μ₁, Cattr₁, δ₁, h₁, hpers₁, _, htop₁, hsq₁, _, hdec₁⟩ :=
    poolSingle_slowManifold_pi_attracting (lam := 1) (eta := 2) (k := 0) (r := 1) (Ks := Kpi)
      hI le_rfl (isOpen_univ.prod (isOpen_Iio.prod isOpen_Ioo))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (by rintro ⟨Ω, α, θ⟩ ⟨_, hα, hθ⟩
          exact ⟨trivial, show α < 1 by linarith [hα.2],
            show -(Real.pi / 90) < θ by linarith [hθ.1, Real.pi_pos],
            show θ < Real.pi / 90 by linarith [hθ.2, Real.pi_pos]⟩)
      hattr_pi
  have hKF_sc : IsSimplyConnected KF := by
    have _ : ContractibleSpace KF :=
      ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).contractibleSpace
        ⟨(0, 3, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩⟩
    exact (inferInstance : SimplyConnectedSpace KF)
  have hdom_F : ∀ y : ℝ × ℝ × ℝ, y ∈ Set.univ ×ˢ Set.Ioi (5 / 2 : ℝ) ×ˢ Set.univ →
      0 < y.2.1 ∧ |I y.2.2| < y.2.1 := by
    rintro ⟨Ω, α, θ⟩ ⟨_, hα, _⟩
    have hα_gt : 5 / 2 < α := hα
    have hI_le : |I θ| ≤ 2 := by
      simp only [I, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.abs_cos_le_one (30 * θ)]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Vs₂, ε₂, C₀₂, CF, μ₂, Cattr₂, δ₂, h₂, hpers₂, _, htop₂, hbd₂, _, hdec₂⟩ :=
    poolSingle_slowManifold_F_attracting (lam := 1) (eta := 2) (sgn := true) (n := 0) (r := 1)
      (Ks := KF) hI le_rfl (isOpen_univ.prod (isOpen_Ioi.prod isOpen_univ))
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      (by rintro ⟨Ω, α, θ⟩ ⟨_, hα, _⟩; exact ⟨trivial, show 5 / 2 < α by linarith [hα.1], trivial⟩)
      hdom_F
  exact ⟨⟨Vs₁, ε₁, C₀₁, C₁, μ₁, Cattr₁, δ₁, h₁, hpers₁,
      fun ε hε ↦ ⟨(htop₁ ε hε).2.2.1, (htop₁ ε hε).2.2.2.2.mpr hKpi_sc⟩,
      fun y hy ε hε ↦ by
        simpa only [Int.cast_zero, zero_mul, zero_sub, zpow_zero, one_mul, mul_one] using
          hsq₁ y hy ε hε,
      hdec₁⟩,
    ⟨Vs₂, ε₂, C₀₂, CF, μ₂, Cattr₂, δ₂, h₂, hpers₂,
      fun ε hε ↦ ⟨(htop₂ ε hε).2.2.1, (htop₂ ε hε).2.2.2.2.mpr hKF_sc⟩, hbd₂, hdec₂⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2108_07423
