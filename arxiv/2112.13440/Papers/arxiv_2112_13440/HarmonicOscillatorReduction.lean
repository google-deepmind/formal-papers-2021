module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13440.HarmonicOscillator

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Harmonic Oscillator Cyclic Reduction (Section 4.1)

Cyclic-coordinate reduction for the `c₂ = 1` exponential symmetry of the higher-derivative
harmonic oscillator (`varsym.tex:287–317`), transformed and equivalent cyclic Lagrangians,
primed conjugate momentum recovering `hoIntegral2`, and a joint non-vacuity witness.

## Main declarations

* Coordinate transformation & curve maps: `Papers.arxiv_2112_13440.hoCoordX`,
  `Papers.arxiv_2112_13440.hoCoordT`, `Papers.arxiv_2112_13440.hoCoord_generators`,
  `Papers.arxiv_2112_13440.hoPushCurve`, `Papers.arxiv_2112_13440.hoPullCurve`,
  `Papers.arxiv_2112_13440.hoPushCurve_pullCurve`,
  `Papers.arxiv_2112_13440.hoPullCurve_pushCurve`,
  `Papers.arxiv_2112_13440.contDiffAt_hoPushCurve`,
  `Papers.arxiv_2112_13440.contDiffAt_hoPullCurve`.
* Cyclic Lagrangian & E–L equivalence: `Papers.arxiv_2112_13440.hoTransformedLagrangian`,
  `Papers.arxiv_2112_13440.hoCyclicGaugeF`,
  `Papers.arxiv_2112_13440.neg_jetPartial_hoCyclicGaugeF_eq_hoGauge`,
  `Papers.arxiv_2112_13440.hoCyclicLagrangian`,
  `Papers.arxiv_2112_13440.hoCyclicLagrangian_eq_transformed_add_deriv`,
  `Papers.arxiv_2112_13440.eulerLagrange2_hoCyclicLagrangian_eq`,
  `Papers.arxiv_2112_13440.isEulerLagrange2On_hoCyclicLagrangian_iff`.
* Cyclic momentum & witness: `Papers.arxiv_2112_13440.hoCyclicMomentum`,
  `Papers.arxiv_2112_13440.hoCyclicMomentum_eq`,
  `Papers.arxiv_2112_13440.hoCyclicMomentum_pushCurve_eq_hoIntegral2`,
  `Papers.arxiv_2112_13440.hoCyclicMomentum_pullCurve_eq_hoIntegral2`,
  `Papers.arxiv_2112_13440.hoCyclicMomentum_const`,
  `Papers.arxiv_2112_13440.ho_nonvacuity_witness`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
Section 4.1, lines 287–317): lines 289–293 (`c₂ = 1` symmetry and `t = t'`, `x = x' e^{t'}`),
line 297 (`L'`), lines 301–306 (`\tilde{L}'` and gauge `F`), line 310 (`p'`), and line 314
(recovering `I_2`).

## Formalization Notes

* `varsym.tex:308` writes "where `x` is clearly cyclic" and "corresponding to the coordinate `x`"
  for the primed cyclic coordinate `x'`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma red_hasDerivAt_iter {k m : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t) (hm : k + 1 ≤ m) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt
    (hf.of_le (by exact_mod_cast hm))).hasDerivAt

private lemma red_hasDerivAt_deriv {m : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t) (hm : 2 ≤ m) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using red_hasDerivAt_iter (k := 1) hf hm

private lemma red_contDiffAt_curve1D_iff {m : WithTop ℕ∞} {x : ℝ → ℝ} {t : ℝ} :
    ContDiffAt ℝ m (curve1D x) t ↔ ContDiffAt ℝ m x t :=
  ⟨fun h ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt.comp
    t h).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (curve1D_apply x s 0).symm),
    contDiffAt_curve1D⟩

private lemma red_exp2_eq (t : ℝ) : Real.exp (2 * t) = Real.exp t * Real.exp t := by
  rw [← Real.exp_add, two_mul]

private lemma red_hoWave_derivs :
    let x : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) + Real.cos t + Real.sin t
    deriv x = (fun t ↦ Real.exp t - Real.exp (-t) - Real.sin t + Real.cos t) ∧
    iteratedDeriv 2 x = (fun t ↦ Real.exp t + Real.exp (-t) - Real.cos t - Real.sin t) ∧
    iteratedDeriv 3 x = (fun t ↦ Real.exp t - Real.exp (-t) + Real.sin t - Real.cos t) ∧
    iteratedDeriv 4 x = (fun t ↦ Real.exp t + Real.exp (-t) + Real.cos t + Real.sin t) := by
  have hd (a b c d : ℝ) : deriv (fun s ↦ a * Real.exp s + b * Real.exp (-s) + c * Real.cos s +
      d * Real.sin s) = fun t ↦ a * Real.exp t + (-b) * Real.exp (-t) + d * Real.cos t +
      (-c) * Real.sin t := funext fun t ↦
    ((((((Real.hasDerivAt_exp t).const_mul a).add ((hasDerivAt_neg t).exp.const_mul b)).add
      ((Real.hasDerivAt_cos t).const_mul c)).add
      ((Real.hasDerivAt_sin t).const_mul d)).congr_deriv (by ring)).deriv
  have hx0 : (fun t ↦ Real.exp t + Real.exp (-t) + Real.cos t + Real.sin t) =
      fun t ↦ 1 * Real.exp t + 1 * Real.exp (-t) + 1 * Real.cos t + 1 * Real.sin t := by
    ext; ring
  dsimp only
  rw [hx0]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]
  refine ⟨by ext; ring, by ext; ring, by ext; ring, by ext; ring⟩

/-! ### 1. Cyclic-Coordinate Reduction for `c₂ = 1` -/
section CyclicReduction

/-- Transformed spatial coordinate `x(x', t') = x' exp t'`. -/
noncomputable def hoCoordX (q' t' : ℝ) : ℝ := q' * Real.exp t'

/-- Pointwise evaluation of `hoCoordX`. -/
@[simp] theorem hoCoordX_apply (q' t' : ℝ) : hoCoordX q' t' = q' * Real.exp t' := (rfl)

/-- Transformed time coordinate `t(x', t') = t'`. -/
def hoCoordT (_ t' : ℝ) : ℝ := t'

/-- Pointwise evaluation of `hoCoordT`. -/
@[simp] theorem hoCoordT_apply (q' t' : ℝ) : hoCoordT q' t' = t' := (rfl)

/-- Generator verification for `t = t'`, `x = x' exp t'`. -/
theorem hoCoord_generators (q' t' : ℝ) :
    partialFst (fun p : ℝ × ℝ ↦ hoCoordX p.1 p.2) (q', t') =
        hoEta 1 0 0 0 (fun _ ↦ hoCoordX q' t') (hoCoordT q' t') 0 ∧
      partialFst (fun p : ℝ × ℝ ↦ hoCoordT p.1 p.2) (q', t') =
        hoZeta 0 (fun _ ↦ hoCoordX q' t') (hoCoordT q' t') :=
  ⟨by rw [partialFst_def, hoEta_apply, hoCoordT_apply]
      exact (((hasDerivAt_id' q').mul_const (Real.exp t')).deriv).trans (by ring),
   by simp [hoZeta_apply, hoCoordT_apply]⟩

/-- Pushforward of a trajectory `x' : ℝ → ℝ` under `x(t) = x'(t) exp t`. -/
noncomputable def hoPushCurve (x' : ℝ → ℝ) (t : ℝ) : ℝ := x' t * Real.exp t

/-- Pointwise evaluation of `hoPushCurve`. -/
@[simp] theorem hoPushCurve_apply (x' : ℝ → ℝ) (t : ℝ) :
    hoPushCurve x' t = x' t * Real.exp t := (rfl)

/-- Pullback of a trajectory `x : ℝ → ℝ` under `x'(t) = x(t) exp (-t)`. -/
noncomputable def hoPullCurve (x : ℝ → ℝ) (t : ℝ) : ℝ := x t * Real.exp (-t)

/-- Pointwise evaluation of `hoPullCurve`. -/
@[simp] theorem hoPullCurve_apply (x : ℝ → ℝ) (t : ℝ) :
    hoPullCurve x t = x t * Real.exp (-t) := (rfl)

/-- Left-inverse identity for `hoPushCurve` and `hoPullCurve`. -/
@[simp] theorem hoPushCurve_pullCurve (x : ℝ → ℝ) : hoPushCurve (hoPullCurve x) = x :=
  funext fun t ↦ by simp [hoPushCurve_apply, hoPullCurve_apply, mul_assoc, ← Real.exp_add]

/-- Right-inverse identity for `hoPushCurve` and `hoPullCurve`. -/
@[simp] theorem hoPullCurve_pushCurve (x' : ℝ → ℝ) : hoPullCurve (hoPushCurve x') = x' :=
  funext fun t ↦ by simp [hoPushCurve_apply, hoPullCurve_apply, mul_assoc, ← Real.exp_add]

/-- Regularity preservation for `hoPushCurve`. -/
theorem contDiffAt_hoPushCurve {m : WithTop ℕ∞} {x' : ℝ → ℝ} {t : ℝ} (hx' : ContDiffAt ℝ m x' t) :
    ContDiffAt ℝ m (hoPushCurve x') t := hx'.mul Real.contDiff_exp.contDiffAt

/-- Regularity preservation for `hoPullCurve`. -/
theorem contDiffAt_hoPullCurve {m : WithTop ℕ∞} {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ m x t) :
    ContDiffAt ℝ m (hoPullCurve x) t := hx.mul (Real.contDiff_exp.comp contDiff_neg).contDiffAt

private lemma hoPushCurve_iter {k : ℕ} {x' : ℝ → ℝ} {t : ℝ}
    (hx' : ContDiffAt ℝ (k : WithTop ℕ∞) x' t) : iteratedDeriv k (hoPushCurve x') t =
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * iteratedDeriv i x' t) * Real.exp t := by
  rw [show hoPushCurve x' = fun s ↦ x' s * Real.exp s from funext (hoPushCurve_apply x'),
    iteratedDeriv_fun_mul hx' Real.contDiff_exp.contDiffAt]
  simp_rw [show ∀ j, iteratedDeriv j Real.exp t = Real.exp t from fun j ↦ by
    simpa using congrFun (iteratedDeriv_exp_const_mul j 1) t]; rw [← Finset.sum_mul]

private lemma hoPushCurve_deriv1 {x' : ℝ → ℝ} {t : ℝ} (hx' : ContDiffAt ℝ 1 x' t) :
    deriv (hoPushCurve x') t = (deriv x' t + x' t) * Real.exp t := by
  rw [← iteratedDeriv_one, hoPushCurve_iter hx']; simp [Finset.sum_range_succ]; ring

private lemma hoPushCurve_deriv2 {x' : ℝ → ℝ} {t : ℝ} (hx' : ContDiffAt ℝ 2 x' t) :
    iteratedDeriv 2 (hoPushCurve x') t = (iteratedDeriv 2 x' t + 2 * deriv x' t + x' t) *
      Real.exp t := by rw [hoPushCurve_iter hx']; simp [Finset.sum_range_succ, Nat.choose]; ring

private lemma hoPushCurve_deriv3 {x' : ℝ → ℝ} {t : ℝ} (hx' : ContDiffAt ℝ 3 x' t) :
    iteratedDeriv 3 (hoPushCurve x') t = (iteratedDeriv 3 x' t + 3 * iteratedDeriv 2 x' t +
      3 * deriv x' t + x' t) * Real.exp t := by
  rw [hoPushCurve_iter hx']; simp [Finset.sum_range_succ, Nat.choose]; ring

private lemma hoPushCurve_deriv4 {x' : ℝ → ℝ} {t : ℝ} (hx' : ContDiffAt ℝ 4 x' t) :
    iteratedDeriv 4 (hoPushCurve x') t = (iteratedDeriv 4 x' t + 4 * iteratedDeriv 3 x' t +
      6 * iteratedDeriv 2 x' t + 4 * deriv x' t + x' t) * Real.exp t := by
  rw [hoPushCurve_iter hx']; simp [Finset.sum_range_succ, Nat.choose]; ring

private lemma deriv_exp2_mul {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    deriv (fun s ↦ Real.exp (2 * s) * g s) t = Real.exp (2 * t) * (2 * g t + g') :=
  ((((hasDerivAt_id' t).const_mul 2).exp).fun_mul hg).deriv.trans (by ring)

/-- Transformed second-order Lagrangian `L'` under `x = x' exp t'`, `t = t'`. -/
noncomputable def hoTransformedLagrangian (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) : ℝ :=
  ((J' 2 0 * Real.exp t' + 2 * J' 1 0 * Real.exp t' + J' 0 0 * Real.exp t') ^ 2 -
    J' 0 0 ^ 2 * Real.exp (2 * t')) / 2

/-- Pointwise evaluation of `hoTransformedLagrangian`. -/
@[simp] theorem hoTransformedLagrangian_apply (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) :
    hoTransformedLagrangian J' t' = ((J' 2 0 * Real.exp t' + 2 * J' 1 0 * Real.exp t' +
      J' 0 0 * Real.exp t') ^ 2 - J' 0 0 ^ 2 * Real.exp (2 * t')) / 2 := (rfl)

/-- Equivalence between `hoTransformedLagrangian` and `hoLagrangian` along `hoPushCurve x'`. -/
theorem hoTransformedLagrangian_eq_hoLagrangian {x' : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 2 x' t') : hoTransformedLagrangian (jetVec 2 (curve1D x') t') t' =
      hoLagrangian (jetVec 2 (curve1D (hoPushCurve x')) t') t' := by
  rw [hoTransformedLagrangian_apply, hoLagrangian_apply]; simp only [jetVec_apply, Fin.val_zero,
    Fin.val_one, Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one, curve1D_apply]
  rw [hoPushCurve_deriv2 hx', hoPushCurve_apply, red_exp2_eq]; ring

/-- Gauge function `F(x', ẋ'; t') = -x' ẋ' exp (2 t')` realizing `G = -∂F/∂x'`. -/
noncomputable def hoCyclicGaugeF (J' : Fin 2 → Fin 1 → ℝ) (t' : ℝ) : ℝ :=
  -J' 0 0 * J' 1 0 * Real.exp (2 * t')

/-- Pointwise evaluation of `hoCyclicGaugeF`. -/
@[simp] theorem hoCyclicGaugeF_apply (J' : Fin 2 → Fin 1 → ℝ) (t' : ℝ) :
    hoCyclicGaugeF J' t' = -J' 0 0 * J' 1 0 * Real.exp (2 * t') := (rfl)

/-- Verification of the cyclic gauge PDE `-∂F/∂x' = G` in primed coordinates. -/
theorem neg_jetPartial_hoCyclicGaugeF_eq_hoGauge {x' : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 1 x' t') :
    -jetPartial hoCyclicGaugeF 0 0 (jetTrunc 2 (jetVec 2 (curve1D x') t')) t' =
      hoGauge 1 0 0 0 (jetTrunc 2 (jetVec 2 (curve1D (hoPushCurve x')) t')) t' := by
  let J' := jetTrunc 2 (jetVec 2 (curve1D x') t')
  rw [jetPartial_def, show (fun u : ℝ ↦ hoCyclicGaugeF (patchJet J' 0 0 u) t') = fun u ↦
      u * (-deriv x' t' * Real.exp (2 * t')) from funext fun u ↦ by
        simp [J', patchJet_apply, jetTrunc_apply, jetVec_apply, curve1D_apply]; ring,
    ((hasDerivAt_id' (J' 0 0)).mul_const (-deriv x' t' * Real.exp (2 * t'))).deriv,
    hoGauge_apply]
  simp only [jetTrunc_apply, jetVec_apply, Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero,
    Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, curve1D_apply]
  rw [hoPushCurve_deriv1 hx', hoPushCurve_apply, red_exp2_eq]; ring

/-- Equivalent cyclic Lagrangian `\tilde{L}' = exp(2 t') / 2 * (x''^2 + 2 x'^2 + 4 x'' x')`. -/
noncomputable def hoCyclicLagrangian (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) : ℝ :=
  Real.exp (2 * t') / 2 * (J' 2 0 ^ 2 + 2 * J' 1 0 ^ 2 + 4 * J' 2 0 * J' 1 0)

/-- Pointwise evaluation of `hoCyclicLagrangian`. -/
@[simp] theorem hoCyclicLagrangian_apply (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) : hoCyclicLagrangian J'
    t' = Real.exp (2 * t') / 2 * (J' 2 0 ^ 2 + 2 * J' 1 0 ^ 2 + 4 * J' 2 0 * J' 1 0) := (rfl)

/-- Cyclic coordinate check: `∂\tilde{L}'/∂x' = 0`. -/
@[simp] theorem jetPartial_hoCyclicLagrangian_zero (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) :
    jetPartial hoCyclicLagrangian 0 0 J' t' = 0 := by simp [jetPartial_def, patchJet_apply]

/-- Velocity partial of `hoCyclicLagrangian`. -/
@[simp] theorem jetPartial_hoCyclicLagrangian_one (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) :
    jetPartial hoCyclicLagrangian 1 0 J' t' = Real.exp (2 * t') * (2 * J' 1 0 + 2 * J' 2 0) := by
  have hd := (((((hasDerivAt_pow 2 (J' 1 0)).const_mul 2).const_add (J' 2 0 ^ 2)).add
    ((hasDerivAt_id' (J' 1 0)).const_mul (4 * J' 2 0))).const_mul (Real.exp (2 * t') / 2))
  simpa [jetPartial_def, patchJet_apply] using hd.deriv.trans (by ring)

/-- Acceleration partial of `hoCyclicLagrangian`. -/
@[simp] theorem jetPartial_hoCyclicLagrangian_two (J' : Fin 3 → Fin 1 → ℝ) (t' : ℝ) :
    jetPartial hoCyclicLagrangian 2 0 J' t' = Real.exp (2 * t') * (J' 2 0 + 2 * J' 1 0) := by
  have hd := (((((hasDerivAt_pow 2 (J' 2 0)).add_const (2 * J' 1 0 ^ 2)).add
    (((hasDerivAt_id' (J' 2 0)).const_mul 4).mul_const (J' 1 0))).const_mul
    (Real.exp (2 * t') / 2)))
  simpa [jetPartial_def, patchJet_apply] using hd.deriv.trans (by ring)

/-- Total-derivative equivalence `\tilde{L}' = L' + dF/dt'` along any `C^2` curve `x'`. -/
theorem hoCyclicLagrangian_eq_transformed_add_deriv {x' : ℝ → ℝ} {t' : ℝ}
    (hx' : ContDiffAt ℝ 2 x' t') : hoCyclicLagrangian (jetVec 2 (curve1D x') t') t' =
      hoTransformedLagrangian (jetVec 2 (curve1D x') t') t' +
        deriv (fun s ↦ hoCyclicGaugeF (jetTrunc 2 (jetVec 2 (curve1D x') s)) s) t' := by
  have hx0 := (hx'.differentiableAt (by norm_num)).hasDerivAt
  rw [show (fun s ↦ hoCyclicGaugeF (jetTrunc 2 (jetVec 2 (curve1D x') s)) s) = fun s ↦
      Real.exp (2 * s) * (-x' s * deriv x' s) from funext fun s ↦ by
        simp [jetTrunc_apply, jetVec_apply, curve1D_apply]; ring,
    deriv_exp2_mul (hx0.fun_neg.fun_mul (red_hasDerivAt_deriv hx' le_rfl)),
    hoCyclicLagrangian_apply, hoTransformedLagrangian_apply]
  simp only [jetVec_apply, Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero,
    iteratedDeriv_one, curve1D_apply, red_exp2_eq]; ring

private lemma deriv_jetPartial2_hoCyclic {x' : ℝ → ℝ} {t : ℝ} (hx' : ContDiffAt ℝ 3 x' t) :
    deriv (fun s ↦ jetPartial hoCyclicLagrangian 2 0 (jetVec 2 (curve1D x') s) s) t =
      Real.exp (2 * t) * (iteratedDeriv 3 x' t + 4 * iteratedDeriv 2 x' t + 4 * deriv x' t) := by
  rw [show (fun s ↦ jetPartial hoCyclicLagrangian 2 0 (jetVec 2 (curve1D x') s) s) = fun s ↦
    Real.exp (2 * s) * (iteratedDeriv 2 x' s + 2 * deriv x' s) from funext fun s ↦ by
      rw [jetPartial_hoCyclicLagrangian_two]; simp [jetVec_apply, curve1D_apply]]
  exact (deriv_exp2_mul ((red_hasDerivAt_iter (k := 2) hx' le_rfl).fun_add
    ((red_hasDerivAt_deriv hx' (by norm_num)).const_mul 2))).trans (by ring)

/-- Second-order E–L equivalence between `hoCyclicLagrangian` and `hoLagrangian`. -/
theorem eulerLagrange2_hoCyclicLagrangian_eq {x' : ℝ → ℝ} {t' : ℝ} (hx' : ContDiffAt ℝ 4 x' t') :
    eulerLagrange2 hoCyclicLagrangian (curve1D x') t' 0 =
      Real.exp t' * eulerLagrange2 hoLagrangian (curve1D (hoPushCurve x')) t' 0 := by
  have h1 : deriv (fun s ↦ jetPartial hoCyclicLagrangian 1 0 (jetVec 2 (curve1D x') s) s) t' =
      Real.exp (2 * t') * (6 * iteratedDeriv 2 x' t' + 4 * deriv x' t' +
        2 * iteratedDeriv 3 x' t') := by
    rw [show (fun s ↦ jetPartial hoCyclicLagrangian 1 0 (jetVec 2 (curve1D x') s) s) = fun s ↦
      Real.exp (2 * s) * (2 * deriv x' s + 2 * iteratedDeriv 2 x' s) from funext fun s ↦ by
        rw [jetPartial_hoCyclicLagrangian_one]; simp [jetVec_apply, curve1D_apply]]
    exact (deriv_exp2_mul (((red_hasDerivAt_deriv hx' (by norm_num)).const_mul 2).fun_add
      ((red_hasDerivAt_iter (k := 2) hx' (by norm_num)).const_mul 2))).trans (by ring)
  have hev : (deriv fun r ↦ jetPartial hoCyclicLagrangian 2 0 (jetVec 2 (curve1D x') r) r) =ᶠ[𝓝
      t'] fun s ↦ Real.exp (2 * s) * (iteratedDeriv 3 x' s + 4 * iteratedDeriv 2 x' s +
        4 * deriv x' s) :=
    (hx'.eventually (by simp)).mono fun s hs ↦ deriv_jetPartial2_hoCyclic (hs.of_le (by norm_num))
  rw [eulerLagrange2_def, jetPartial_hoCyclicLagrangian_zero, iteratedDeriv_succ,
    iteratedDeriv_one, h1, hev.deriv_eq, (deriv_exp2_mul (((red_hasDerivAt_iter (k := 3) hx'
      le_rfl).fun_add ((red_hasDerivAt_iter (k := 2) hx' (by norm_num)).const_mul 4)).fun_add
      ((red_hasDerivAt_deriv hx' (by norm_num)).const_mul 4))), eulerLagrange2_hoLagrangian,
    hoPushCurve_deriv4 hx', hoPushCurve_apply, red_exp2_eq]; ring

/-- Equivalence of `C^4` E–L solutions between `hoCyclicLagrangian` and `hoLagrangian`. -/
theorem isEulerLagrange2On_hoCyclicLagrangian_iff (I : Set ℝ) (x' : ℝ → ℝ) :
    IsEulerLagrange2On hoCyclicLagrangian I (curve1D x') ↔
      IsEulerLagrange2On hoLagrangian I (curve1D (hoPushCurve x')) := by
  rw [isEulerLagrange2On_hoLagrangian_iff, isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
  refine ⟨fun ⟨hreg, hel⟩ ↦ ⟨fun t ht ↦ contDiffAt_hoPushCurve
      (red_contDiffAt_curve1D_iff.mp (hreg t ht)), fun t ht ↦ by
      have h0 := hel t ht 0
      rw [← eulerLagrange2_eq_high, eulerLagrange2_hoCyclicLagrangian_eq
        (red_contDiffAt_curve1D_iff.mp (hreg t ht)), eulerLagrange2_hoLagrangian,
        mul_eq_zero] at h0
      exact h0.resolve_left (Real.exp_ne_zero t)⟩,
    fun ⟨hreg, hel⟩ ↦ ⟨fun t ht ↦ by
      have h4 : ContDiffAt ℝ 4 x' t := by
        simpa only [hoPullCurve_pushCurve] using contDiffAt_hoPullCurve (hreg t ht)
      exact contDiffAt_curve1D (h4.of_le (by norm_num)), fun t ht i ↦ by
      fin_cases i; dsimp
      have h4 : ContDiffAt ℝ 4 x' t := by
        simpa only [hoPullCurve_pushCurve] using contDiffAt_hoPullCurve (hreg t ht)
      rw [← eulerLagrange2_eq_high, eulerLagrange2_hoCyclicLagrangian_eq h4,
        eulerLagrange2_hoLagrangian, hel t ht, mul_zero]⟩⟩

/-- Conjugate momentum `p'` associated with the cyclic coordinate `x'` of `hoCyclicLagrangian`. -/
noncomputable def hoCyclicMomentum (x' : ℝ → ℝ) (t' : ℝ) : ℝ :=
  jetPartial hoCyclicLagrangian 1 0 (jetVec 2 (curve1D x') t') t' -
    deriv (fun s ↦ jetPartial hoCyclicLagrangian 2 0 (jetVec 2 (curve1D x') s) s) t'

/-- Pointwise evaluation of `hoCyclicMomentum`. -/
@[simp] theorem hoCyclicMomentum_apply (x' : ℝ → ℝ) (t' : ℝ) : hoCyclicMomentum x' t' =
    jetPartial hoCyclicLagrangian 1 0 (jetVec 2 (curve1D x') t') t' -
      deriv (fun s ↦ jetPartial hoCyclicLagrangian 2 0 (jetVec 2 (curve1D x') s) s) t' := (rfl)

/-- Explicit formula for the primed conjugate momentum: `-exp(2 t') (x''' + 2 x'' + 2 x')`. -/
theorem hoCyclicMomentum_eq {x' : ℝ → ℝ} {t' : ℝ} (hx' : ContDiffAt ℝ 3 x' t') :
    hoCyclicMomentum x' t' = -Real.exp (2 * t') *
      (iteratedDeriv 3 x' t' + 2 * iteratedDeriv 2 x' t' + 2 * deriv x' t') := by
  rw [hoCyclicMomentum_apply, jetPartial_hoCyclicLagrangian_one, deriv_jetPartial2_hoCyclic hx']
  simp only [jetVec_apply, Fin.val_one, Fin.val_two, iteratedDeriv_one, curve1D_apply]; ring

/-- The cyclic momentum equals `conservedCharge2` of shift symmetry `(1, 0, 0)`. -/
theorem hoCyclicMomentum_eq_conservedCharge2 (x' : ℝ → ℝ) (t' : ℝ) : hoCyclicMomentum x' t' =
    conservedCharge2 hoCyclicLagrangian (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (curve1D x') t' := by
  rw [hoCyclicMomentum_apply, conservedCharge2_def, Fin.sum_univ_one]
  simp [evoChar_def, deriv_const]

/-- Returning to initial coordinates: the primed momentum `p'` recovers `I_2`. -/
theorem hoCyclicMomentum_pushCurve_eq_hoIntegral2 {x' : ℝ → ℝ} {t : ℝ}
    (hx' : ContDiffAt ℝ 3 x' t) : hoCyclicMomentum x' t = hoIntegral2 (hoPushCurve x') t := by
  rw [hoCyclicMomentum_eq hx', hoIntegral2_apply, hoPushCurve_apply,
    hoPushCurve_deriv1 (hx'.of_le (by norm_num)), hoPushCurve_deriv2 (hx'.of_le (by norm_num)),
    hoPushCurve_deriv3 hx', red_exp2_eq]; ring

/-- Pullback form of the cyclic momentum identity: `hoCyclicMomentum (hoPullCurve x) t = I_2`. -/
theorem hoCyclicMomentum_pullCurve_eq_hoIntegral2 {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) : hoCyclicMomentum (hoPullCurve x) t = hoIntegral2 x t := by
  simpa only [hoPushCurve_pullCurve] using
    hoCyclicMomentum_pushCurve_eq_hoIntegral2 (contDiffAt_hoPullCurve hx)

/-- Conservation of `hoCyclicMomentum` along any `C^4` E–L trajectory of `hoCyclicLagrangian`. -/
theorem hoCyclicMomentum_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x' : ℝ → ℝ} (hEL : IsEulerLagrange2On hoCyclicLagrangian I (curve1D x'))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    hoCyclicMomentum x' t₁ = hoCyclicMomentum x' t₂ := by
  have hSym : VariationalSymmetryCond2 hoCyclicLagrangian (fun _ _ _ ↦ 1) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) I (curve1D x') := by
    rw [variationalSymmetryCond2_iff]; intro t _; rw [variationalSymmetryLHS2_def, Fin.sum_univ_one]
    simp [deriv_const, iteratedDeriv_const]
  have hLcd : ContDiff ℝ ⊤ (Function.uncurry hoCyclicLagrangian) := by
    simp only [Function.uncurry_def, hoCyclicLagrangian_apply]; fun_prop
  have hc := conservedCharge2_const hI hIc hEL hSym (fun _ _ ↦ hLcd.contDiffAt.of_le le_top)
    (fun _ _ ↦ contDiff_const.contDiffAt) (fun _ _ ↦ contDiff_const.contDiffAt)
    (fun _ _ ↦ contDiff_const.contDiffAt) ht₁ ht₂
  rwa [← hoCyclicMomentum_eq_conservedCharge2 x' t₁,
    ← hoCyclicMomentum_eq_conservedCharge2 x' t₂] at hc

end CyclicReduction

/-! ### 2. Joint Non-Vacuity Witness -/
section NonVacuity

/-- Joint non-vacuity witness on `x(t) = exp t + exp (-t) + cos t + sin t`: satisfies the original
and reduced Euler–Lagrange equations, the 5-parameter symmetry condition, nonzero values of all
five integrals `I_1..I_5`, and the cyclic momentum identity `p'(x') = I_2(x)`. -/
theorem ho_nonvacuity_witness :
    let x : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) + Real.cos t + Real.sin t
    IsEulerLagrange2On hoLagrangian Set.univ (curve1D x) ∧
      IsEulerLagrange2On hoCyclicLagrangian Set.univ (curve1D (hoPullCurve x)) ∧
      VariationalSymmetryCond2 hoLagrangian (hoEta 1 1 1 1) (hoZeta 1) (hoGauge 1 1 1 1)
        Set.univ (curve1D x) ∧
      (∀ t : ℝ, hoIntegral1 x t ≠ 0 ∧ hoIntegral2 x t ≠ 0 ∧ hoIntegral3 x t ≠ 0 ∧
        hoIntegral4 x t ≠ 0 ∧ hoIntegral5 x t ≠ 0) ∧
      ∀ t : ℝ, hoCyclicMomentum (hoPullCurve x) t = hoIntegral2 x t := by
  intro x
  obtain ⟨hd1, hd2, hd3, hd4⟩ := red_hoWave_derivs
  have hx_cd (t : ℝ) : ContDiffAt ℝ 4 x t := by dsimp [x]; fun_prop
  have hEL : IsEulerLagrange2On hoLagrangian Set.univ (curve1D x) :=
    (isEulerLagrange2On_hoLagrangian_iff Set.univ x).mpr
      ⟨fun t _ ↦ hx_cd t, fun t _ ↦ by rw [hd4]; dsimp [x]; ring⟩
  have hELc : IsEulerLagrange2On hoCyclicLagrangian Set.univ (curve1D (hoPullCurve x)) :=
    (isEulerLagrange2On_hoCyclicLagrangian_iff Set.univ (hoPullCurve x)).mpr (by
      simpa only [hoPushCurve_pullCurve] using hEL)
  have hSym : VariationalSymmetryCond2 hoLagrangian (hoEta 1 1 1 1) (hoZeta 1)
      (hoGauge 1 1 1 1) Set.univ (curve1D x) :=
    variationalSymmetryCond2_hoFamily 1 1 1 1 1 Set.univ fun t _ ↦ (hx_cd t).of_le (by norm_num)
  refine ⟨hEL, hELc, hSym, fun t ↦ ?_, fun t ↦
    hoCyclicMomentum_pullCurve_eq_hoIntegral2 ((hx_cd t).of_le (by norm_num))⟩
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : hoIntegral1 x t = -6 := by
    rw [hoIntegral1_apply, hd1, hd2, hd3]; dsimp [x]
    linear_combination -4 * hexp - 2 * Real.sin_sq_add_cos_sq t
  have h2 : hoIntegral2 x t = 4 := by
    rw [hoIntegral2_apply, hd1, hd2, hd3]; dsimp [x]; linear_combination 4 * hexp
  have h3 : hoIntegral3 x t = 4 := by
    rw [hoIntegral3_apply, hd1, hd2, hd3]; dsimp [x]; linear_combination 4 * hexp
  have h4 : hoIntegral4 x t = 2 := by
    rw [hoIntegral4_apply, hd1, hd2, hd3]; dsimp [x]
    linear_combination 2 * Real.sin_sq_add_cos_sq t
  have h5 : hoIntegral5 x t = -2 := by
    rw [hoIntegral5_apply, hd1, hd2, hd3]; dsimp [x]
    linear_combination -2 * Real.sin_sq_add_cos_sq t
  rw [h1, h2, h3, h4, h5]; norm_num

end NonVacuity

end Papers.arxiv_2112_13440
