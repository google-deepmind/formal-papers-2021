module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Integrable time-dependent central potentials", arXiv:2111.08624 (v2),
   https://arxiv.org/abs/2111.08624, DOI: https://doi.org/10.1016/j.physleta.2021.127825.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.FDeriv.Prod

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Foundations for Time-Dependent Quadratic First Integrals

Foundational definitions and general-dimension (`n`-DOF) direct-method results for conservative
time-dependent Newtonian systems on `ℝⁿ` (`arXiv:2111.08624v2`):

1. Coordinate partial derivatives (`timeDeriv`, `coordDeriv`, and velocity-space jet partials
   `jetTimeDeriv`, `jetPosDeriv`, `jetVelDeriv`), trajectory chain rules, and `C²` mixed-partial
   symmetry (`coordDeriv_timeDeriv_comm`, `coordDeriv_coordDeriv_comm`).
2. Time-dependent Newtonian equations of motion (`IsNewtonianSol`), regular Newtonian Lagrangians
   (`newtonianLagrangian`), and quadratic first integrals (`qfiValue`) in `n` degrees of freedom.
3. The direct-method partial differential equations (`qfiSymmetrizedCurlEq`, `qfiTimeMixedEq`,
   `qfiLinearEq`, `qfiScalarEq`), sufficiency and velocity-polynomial necessity for conservation
   (`isQfiPdeSol_iff_forall_qfiTotalDerivPoly_eq_zero`,
   `qfiValue_const_along_solution_of_pdes`), and the `C²` integrability conditions
   (`qfiIntegrabilityVecEq_of_pdes`, `qfiIntegrabilityCurlEq_of_pdes`).

## Main declarations

* Partials & chain rules: `timeDeriv`, `coordDeriv`, `jetTimeDeriv`, `jetPosDeriv`, `jetVelDeriv`,
  `hasDerivAt_comp_time_state`, `coordDeriv_timeDeriv_comm`, `coordDeriv_coordDeriv_comm`.
* Dynamics & QFIs: `newtonianLagrangian`, `IsNewtonianSol`, `qfiValue`, `qfiTotalDerivPoly`,
  `hasDerivAt_qfiValue_along_solution`.
* Direct-method PDEs: `qfiSymmetrizedCurlEq`, `qfiTimeMixedEq`, `qfiLinearEq`, `qfiScalarEq`,
  `IsQfiPdeSol`, `isQfiPdeSol_iff_forall_qfiTotalDerivPoly_eq_zero`,
  `qfiValue_const_along_solution_of_pdes`, `qfiIntegrabilityVecEq_of_pdes`,
  `qfiIntegrabilityCurlEq_of_pdes`.

## Source correspondence

* `NP.0`, `NP.1`: `IsNewtonianSol`, `newtonianLagrangian`, `qfiValue`,
  `hasDerivAt_qfiValue_along_solution`.
* `eq.cp8a`–`eq.cp8f`: `qfiSymmetrizedCurlEq`, `qfiTimeMixedEq`, `qfiLinearEq`, `qfiScalarEq`,
  `qfiIntegrabilityVecEq`, `qfiIntegrabilityCurlEq`.

## Formalization Notes

None in the sections formalized here.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology
open scoped ContDiff

namespace Papers.arxiv_2111_08624

/-! ### 1. Coordinate Partial Derivatives and Chain Rules on `ℝ × (Fin n → ℝ)` -/

section Partials

variable {n : ℕ}

/-- Time partial derivative $\partial_t F(t, q)$ of a scalar function `F : ℝ → (Fin n → ℝ) → ℝ`. -/
def timeDeriv (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q : Fin n → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F τ q) t

/-- Definitional expansion of `timeDeriv`. -/
theorem timeDeriv_def (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q : Fin n → ℝ) :
    timeDeriv F t q = deriv (fun τ : ℝ ↦ F τ q) t :=
  rfl

/-- Spatial coordinate partial derivative $\partial_{q^a} F(t, q)$. -/
def coordDeriv (a : Fin n) (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q : Fin n → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F t (q + τ • Pi.single a (1 : ℝ))) 0

/-- Definitional expansion of `coordDeriv`. -/
theorem coordDeriv_def (a : Fin n) (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q : Fin n → ℝ) :
    coordDeriv a F t q = deriv (fun τ : ℝ ↦ F t (q + τ • Pi.single a (1 : ℝ))) 0 :=
  rfl

/-- Time partial derivative $\partial_t H(t, q, v)$ on the velocity phase space. -/
def jetTimeDeriv (H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ H τ q v) t

/-- Definitional expansion of `jetTimeDeriv`. -/
theorem jetTimeDeriv_def (H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) :
    jetTimeDeriv H t q v = deriv (fun τ : ℝ ↦ H τ q v) t :=
  rfl

/-- Spatial coordinate partial derivative $\partial_{q^a} H(t, q, v)$ on the phase space. -/
def jetPosDeriv (a : Fin n) (H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ H t (q + τ • Pi.single a (1 : ℝ)) v) 0

/-- Definitional expansion of `jetPosDeriv`. -/
theorem jetPosDeriv_def (a : Fin n) (H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) :
    jetPosDeriv a H t q v = deriv (fun τ : ℝ ↦ H t (q + τ • Pi.single a (1 : ℝ)) v) 0 :=
  rfl

/-- Velocity coordinate partial derivative $\partial_{v^a} H(t, q, v)$ on the phase space. -/
def jetVelDeriv (a : Fin n) (H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ H t q (v + τ • Pi.single a (1 : ℝ))) 0

/-- Definitional expansion of `jetVelDeriv`. -/
theorem jetVelDeriv_def (a : Fin n) (H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) :
    jetVelDeriv a H t q v = deriv (fun τ : ℝ ↦ H t q (v + τ • Pi.single a (1 : ℝ))) 0 :=
  rfl

private lemma hasDerivAt_coordLine (a : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ x + τ • Pi.single a (1 : ℝ)) (Pi.single a (1 : ℝ)) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))).const_add x

/-- Expression of `timeDeriv` via `fderiv` on `ℝ × (Fin n → ℝ)`. -/
theorem timeDeriv_eq_fderiv {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    timeDeriv F t q = fderiv ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q) (1, 0) := by
  rw [timeDeriv_def]
  exact (hF.hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_prodMk_left t q)).deriv

/-- Expression of `coordDeriv` via `fderiv` on `ℝ × (Fin n → ℝ)`. -/
theorem coordDeriv_eq_fderiv {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ} (a : Fin n)
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    coordDeriv a F t q =
      fderiv ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q) (0, Pi.single a (1 : ℝ)) := by
  rw [coordDeriv_def]
  have h := (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_coordLine a q)
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)).deriv

/-- One-dimensional derivative along the time slice `τ ↦ F τ q` equals `timeDeriv F t q`. -/
theorem hasDerivAt_timeSlice {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    HasDerivAt (fun τ : ℝ ↦ F τ q) (timeDeriv F t q) t := by
  rw [timeDeriv_eq_fderiv hF]
  exact hF.hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_prodMk_left t q)

/-- One-dimensional derivative along the `a`-th coordinate ray equals `coordDeriv a F t q`. -/
theorem hasDerivAt_coordSlice (a : Fin n) {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    HasDerivAt (fun τ : ℝ ↦ F t (q + τ • Pi.single a (1 : ℝ))) (coordDeriv a F t q) 0 := by
  rw [coordDeriv_eq_fderiv a hF]
  have h := (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_coordLine a q)
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h (by simp)

/-- Coordinate expansion of the Fréchet derivative of `(t, q) ↦ F t q` at `(t, q)`. -/
theorem fderiv_time_state_apply {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q))
    (dt : ℝ) (dq : Fin n → ℝ) :
    fderiv ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q) (dt, dq) =
      timeDeriv F t q * dt + ∑ a : Fin n, coordDeriv a F t q * dq a := by
  have hdec : (dt, dq) = dt • ((1 : ℝ), (0 : Fin n → ℝ)) +
      ∑ a : Fin n, dq a • ((0 : ℝ), Pi.single a (1 : ℝ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum, Pi.smul_apply,
        smul_eq_mul, Finset.sum_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ]
      simp
  conv_lhs => rw [hdec]
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul, timeDeriv_eq_fderiv hF, coordDeriv_eq_fderiv _ hF, mul_comm]

/-- Chain rule along a curve `t ↦ F t (q t)`. -/
theorem hasDerivAt_comp_time_state {F : ℝ → (Fin n → ℝ) → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    {v : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q t))
    (hq : HasDerivAt q v t) :
    HasDerivAt (fun τ ↦ F τ (q τ))
      (timeDeriv F t (q t) + ∑ a : Fin n, coordDeriv a F t (q t) * v a) t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hq)
  refine hcomp.congr_deriv ?_
  rw [fderiv_time_state_apply hF, mul_one]

/-- Linearity of `timeDeriv` under scalar multiplication. -/
theorem timeDeriv_const_mul (c : ℝ) (F : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q : Fin n → ℝ) :
    timeDeriv (fun τ x ↦ c * F τ x) t q = c * timeDeriv F t q :=
  deriv_const_mul_field c

/-- Linearity of `coordDeriv` under scalar multiplication. -/
theorem coordDeriv_const_mul (a : Fin n) (c : ℝ) (F : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q : Fin n → ℝ) :
    coordDeriv a (fun τ x ↦ c * F τ x) t q = c * coordDeriv a F t q :=
  deriv_const_mul_field c

/-- Additivity of `timeDeriv`. -/
theorem timeDeriv_add {F G : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q))
    (hG : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ G p.1 p.2) (t, q)) :
    timeDeriv (fun τ x ↦ F τ x + G τ x) t q = timeDeriv F t q + timeDeriv G t q := by
  rw [timeDeriv_eq_fderiv (hF.fun_add hG), timeDeriv_eq_fderiv hF, timeDeriv_eq_fderiv hG,
    fderiv_fun_add hF hG, add_apply]

/-- Additivity of `coordDeriv`. -/
theorem coordDeriv_add (a : Fin n) {F G : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q))
    (hG : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ G p.1 p.2) (t, q)) :
    coordDeriv a (fun τ x ↦ F τ x + G τ x) t q =
      coordDeriv a F t q + coordDeriv a G t q := by
  rw [coordDeriv_eq_fderiv a (hF.fun_add hG), coordDeriv_eq_fderiv a hF,
    coordDeriv_eq_fderiv a hG, fderiv_fun_add hF hG, add_apply]

/-- Local congruence of `timeDeriv` on a neighborhood of `(t, q)`. -/
theorem timeDeriv_congr_nhds {F G : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (h : (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) =ᶠ[𝓝 (t, q)] fun p ↦ G p.1 p.2) :
    timeDeriv F t q = timeDeriv G t q :=
  (h.comp_tendsto (TauCeti.hasDerivAt_prodMk_left t q).continuousAt.tendsto).deriv_eq

/-- Local congruence of `coordDeriv` on a neighborhood of `(t, q)`. -/
theorem coordDeriv_congr_nhds (a : Fin n) {F G : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (h : (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) =ᶠ[𝓝 (t, q)] fun p ↦ G p.1 p.2) :
    coordDeriv a F t q = coordDeriv a G t q := by
  have hg : ContinuousAt (fun τ : ℝ ↦ (t, q + τ • Pi.single a (1 : ℝ))) 0 :=
    ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_coordLine a q)).continuousAt
  exact (h.comp_tendsto (by simpa using hg.tendsto)).deriv_eq

private lemma timeDeriv_eventuallyEq_fderiv {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    (fun p : ℝ × (Fin n → ℝ) ↦ timeDeriv F p.1 p.2) =ᶠ[𝓝 (t, q)]
      fun p ↦ fderiv ℝ (fun r : ℝ × (Fin n → ℝ) ↦ F r.1 r.2) p (1, 0) :=
  (hF.eventually (by norm_num)).mono fun _ hp ↦
    timeDeriv_eq_fderiv (hp.differentiableAt (by norm_num))

private lemma coordDeriv_eventuallyEq_fderiv (a : Fin n) {F : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ} (hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    (fun p : ℝ × (Fin n → ℝ) ↦ coordDeriv a F p.1 p.2) =ᶠ[𝓝 (t, q)]
      fun p ↦ fderiv ℝ (fun r : ℝ × (Fin n → ℝ) ↦ F r.1 r.2) p (0, Pi.single a (1 : ℝ)) :=
  (hF.eventually (by norm_num)).mono fun _ hp ↦
    coordDeriv_eq_fderiv a (hp.differentiableAt (by norm_num))

private lemma sndFDeriv_eval_dir {F g : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    {d w : ℝ × (Fin n → ℝ)}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q))
    (hev : (fun p : ℝ × (Fin n → ℝ) ↦ g p.1 p.2) =ᶠ[𝓝 (t, q)]
      fun p ↦ fderiv ℝ (fun r : ℝ × (Fin n → ℝ) ↦ F r.1 r.2) p d) :
    fderiv ℝ (fun p : ℝ × (Fin n → ℝ) ↦ g p.1 p.2) (t, q) w =
      fderiv ℝ (fderiv ℝ (fun r : ℝ × (Fin n → ℝ) ↦ F r.1 r.2)) (t, q) w d := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ (fun r : ℝ × (Fin n → ℝ) ↦ F r.1 r.2)) (t, q) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hev.fderiv_eq, (hfderiv.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp

private lemma differentiableAt_timeDeriv {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ timeDeriv F p.1 p.2) (t, q) :=
  (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq (timeDeriv_eventuallyEq_fderiv hF)

private lemma differentiableAt_coordDeriv (a : Fin n) {F : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ coordDeriv a F p.1 p.2) (t, q) :=
  (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq (coordDeriv_eventuallyEq_fderiv a hF)

/-- Symmetry of mixed time and spatial partial derivatives for `C²` functions. -/
theorem coordDeriv_timeDeriv_comm {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (a : Fin n) (hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    coordDeriv a (timeDeriv F) t q = timeDeriv (coordDeriv a F) t q := by
  rw [coordDeriv_eq_fderiv a (differentiableAt_timeDeriv hF),
    sndFDeriv_eval_dir hF (timeDeriv_eventuallyEq_fderiv hF),
    timeDeriv_eq_fderiv (differentiableAt_coordDeriv a hF),
    sndFDeriv_eval_dir hF (coordDeriv_eventuallyEq_fderiv a hF),
    (hF.isSymmSndFDerivAt (by norm_num)).eq]

/-- Symmetry of mixed second spatial partial derivatives for `C²` functions. -/
theorem coordDeriv_coordDeriv_comm {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (a b : Fin n) (hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) (t, q)) :
    coordDeriv b (coordDeriv a F) t q = coordDeriv a (coordDeriv b F) t q := by
  rw [coordDeriv_eq_fderiv b (differentiableAt_coordDeriv a hF),
    sndFDeriv_eval_dir hF (coordDeriv_eventuallyEq_fderiv a hF),
    coordDeriv_eq_fderiv a (differentiableAt_coordDeriv b hF),
    sndFDeriv_eval_dir hF (coordDeriv_eventuallyEq_fderiv b hF),
    (hF.isSymmSndFDerivAt (by norm_num)).eq]

/-- Expression of `jetTimeDeriv` via `fderiv`. -/
theorem jetTimeDeriv_eq_fderiv {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q v : Fin n → ℝ}
    (hH : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.1 p.2.1 p.2.2)
      (t, q, v)) :
    jetTimeDeriv H t q v =
      fderiv ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.1 p.2.1 p.2.2) (t, q, v)
        (1, 0, 0) := by
  rw [jetTimeDeriv_def]
  have hline : HasDerivAt (fun τ : ℝ ↦ (τ, q, v))
      ((1 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t q).prodMk (hasDerivAt_const t v))
  exact (hH.hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- Expression of `jetPosDeriv` via `fderiv`. -/
theorem jetPosDeriv_eq_fderiv {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q v : Fin n → ℝ} (a : Fin n)
    (hH : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.1 p.2.1 p.2.2)
      (t, q, v)) :
    jetPosDeriv a H t q v =
      fderiv ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.1 p.2.1 p.2.2) (t, q, v)
        (0, Pi.single a (1 : ℝ), 0) := by
  rw [jetPosDeriv_def]
  have hline : HasDerivAt (fun τ : ℝ ↦ (t, q + τ • Pi.single a (1 : ℝ), v))
      ((0 : ℝ), Pi.single a (1 : ℝ), (0 : Fin n → ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk
      ((hasDerivAt_coordLine a q).prodMk (hasDerivAt_const (0 : ℝ) v))
  exact (hH.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).deriv

/-- Expression of `jetVelDeriv` via `fderiv`. -/
theorem jetVelDeriv_eq_fderiv {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q v : Fin n → ℝ} (a : Fin n)
    (hH : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.1 p.2.1 p.2.2)
      (t, q, v)) :
    jetVelDeriv a H t q v =
      fderiv ℝ (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ H p.1 p.2.1 p.2.2) (t, q, v)
        (0, 0, Pi.single a (1 : ℝ)) := by
  rw [jetVelDeriv_def]
  have hline : HasDerivAt (fun τ : ℝ ↦ (t, q, v + τ • Pi.single a (1 : ℝ)))
      ((0 : ℝ), (0 : Fin n → ℝ), Pi.single a (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk
      ((hasDerivAt_const (0 : ℝ) q).prodMk (hasDerivAt_coordLine a v))
  exact (hH.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).deriv

end Partials

/-! ### 2. Newtonian Dynamical Equations, Lagrangians, and Quadratic First Integrals -/

section Dynamics

variable {n : ℕ}

/-- Regular Newtonian Lagrangian $L(t, q, v) = \frac{1}{2} \sum_a (v^a)^2 - U(t, q)$ in `n`
degrees of freedom with unit Euclidean kinetic metric. -/
def newtonianLagrangian (U : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin n, (v a) ^ 2 - U t q

/-- Definitional expansion of `newtonianLagrangian`. -/
@[simp]
theorem newtonianLagrangian_def (U : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (q v : Fin n → ℝ) :
    newtonianLagrangian U t q v = (1 / 2 : ℝ) * ∑ a : Fin n, (v a) ^ 2 - U t q :=
  rfl

/-- Time-dependent conservative Newtonian equations of motion:
$\ddot{q}^a(t) = -\partial_{q^a} U(t, q(t))$ for all $t \in s$. -/
def IsNewtonianSol (U : ℝ → (Fin n → ℝ) → ℝ) (q : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q (deriv q t) t ∧
    HasDerivAt (deriv q) (fun j : Fin n ↦ -coordDeriv j U t (q t)) t

/-- Characterization of `IsNewtonianSol`. -/
theorem isNewtonianSol_iff {U : ℝ → (Fin n → ℝ) → ℝ} {q : ℝ → Fin n → ℝ} {s : Set ℝ} :
    IsNewtonianSol U q s ↔
      ∀ t ∈ s, HasDerivAt q (deriv q t) t ∧
        HasDerivAt (deriv q) (fun j : Fin n ↦ -coordDeriv j U t (q t)) t :=
  Iff.rfl

/-- Quadratic first integral (QFI) expression:
$I(t, q, v) = \sum_{a,b} K_{ab}(t, q) v^a v^b + \sum_a K_a(t, q) v^a + K(t, q)$. -/
def qfiValue (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, K2 t q a b * v a * v b +
    ∑ a : Fin n, K1 t q a * v a + K0 t q

/-- Definitional expansion of `qfiValue`. -/
@[simp]
theorem qfiValue_def (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) :
    qfiValue K2 K1 K0 t q v =
      ∑ a : Fin n, ∑ b : Fin n, K2 t q a b * v a * v b +
        ∑ a : Fin n, K1 t q a * v a + K0 t q :=
  rfl

/-- The velocity polynomial equal to $\frac{dI}{dt}$ along Newtonian solutions. -/
def qfiTotalDerivPoly (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 U : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      coordDeriv c (fun τ x ↦ K2 τ x a b) t q * v a * v b * v c +
    ∑ a : Fin n, ∑ b : Fin n,
      (timeDeriv (fun τ x ↦ K2 τ x a b) t q + coordDeriv b (fun τ x ↦ K1 τ x a) t q) *
        v a * v b +
    ∑ a : Fin n,
      (timeDeriv (fun τ x ↦ K1 τ x a) t q + coordDeriv a K0 t q -
        2 * ∑ b : Fin n, K2 t q a b * coordDeriv b U t q) * v a +
    (timeDeriv K0 t q - ∑ a : Fin n, K1 t q a * coordDeriv a U t q)

/-- Definitional expansion of `qfiTotalDerivPoly`. -/
theorem qfiTotalDerivPoly_def (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 U : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q v : Fin n → ℝ) :
    qfiTotalDerivPoly K2 K1 K0 U t q v =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          coordDeriv c (fun τ x ↦ K2 τ x a b) t q * v a * v b * v c +
        ∑ a : Fin n, ∑ b : Fin n,
          (timeDeriv (fun τ x ↦ K2 τ x a b) t q + coordDeriv b (fun τ x ↦ K1 τ x a) t q) *
            v a * v b +
        ∑ a : Fin n,
          (timeDeriv (fun τ x ↦ K1 τ x a) t q + coordDeriv a K0 t q -
            2 * ∑ b : Fin n, K2 t q a b * coordDeriv b U t q) * v a +
        (timeDeriv K0 t q - ∑ a : Fin n, K1 t q a * coordDeriv a U t q) :=
  rfl

/-- Exact time derivative of `qfiValue` along any trajectory `q` satisfying the Newtonian
equations of motion. -/
theorem hasDerivAt_qfiValue_along_solution
    {U : ℝ → (Fin n → ℝ) → ℝ}
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {K0 : ℝ → (Fin n → ℝ) → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq1 : HasDerivAt q (deriv q t) t)
    (hq2 : HasDerivAt (deriv q) (fun j : Fin n ↦ -coordDeriv j U t (q t)) t)
    (hK2_sym : ∀ a b, K2 t (q t) a b = K2 t (q t) b a)
    (hK2 : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K2 p.1 p.2 a b) (t, q t))
    (hK1 : ∀ a, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K1 p.1 p.2 a) (t, q t))
    (hK0 : DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K0 p.1 p.2) (t, q t)) :
    HasDerivAt (fun τ ↦ qfiValue K2 K1 K0 τ (q τ) (deriv q τ))
      (qfiTotalDerivPoly K2 K1 K0 U t (q t) (deriv q t)) t := by
  let v := deriv q t
  have hvc : ∀ a : Fin n, HasDerivAt (fun τ ↦ deriv q τ a) (-coordDeriv a U t (q t)) t :=
    fun a ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt
        t hq2
  have hsum2 : HasDerivAt
      (fun τ ↦ ∑ a : Fin n, ∑ b : Fin n, K2 τ (q τ) a b * deriv q τ a * deriv q τ b)
      (∑ a : Fin n, ∑ b : Fin n, ((timeDeriv (fun τ x ↦ K2 τ x a b) t (q t) +
          ∑ c : Fin n, coordDeriv c (fun τ x ↦ K2 τ x a b) t (q t) * v c) * v a * v b +
        K2 t (q t) a b * (-coordDeriv a U t (q t)) * v b +
        K2 t (q t) a b * v a * (-coordDeriv b U t (q t)))) t :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (((hasDerivAt_comp_time_state (F := fun τ x ↦ K2 τ x a b) (hK2 a b) hq1).fun_mul
        (hvc a)).fun_mul (hvc b)).congr_deriv (by ring)
  have hsum1 : HasDerivAt (fun τ ↦ ∑ a : Fin n, K1 τ (q τ) a * deriv q τ a)
      (∑ a : Fin n, ((timeDeriv (fun τ x ↦ K1 τ x a) t (q t) +
          ∑ b : Fin n, coordDeriv b (fun τ x ↦ K1 τ x a) t (q t) * v b) * v a +
        K1 t (q t) a * (-coordDeriv a U t (q t)))) t :=
    HasDerivAt.fun_sum fun a _ ↦
      ((hasDerivAt_comp_time_state (F := fun τ x ↦ K1 τ x a) (hK1 a) hq1).fun_mul
        (hvc a)).congr_deriv (by ring)
  refine ((hsum2.fun_add hsum1).fun_add
    (hasDerivAt_comp_time_state (F := K0) hK0 hq1)).congr_deriv ?_
  dsimp only [v]
  have hsym_acc : (∑ a : Fin n, ∑ b : Fin n, K2 t (q t) a b * (-coordDeriv a U t (q t)) *
        deriv q t b) =
      ∑ a : Fin n, ∑ b : Fin n, K2 t (q t) a b * deriv q t a * (-coordDeriv b U t (q t)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      by rw [hK2_sym b a]; ring
  rw [qfiTotalDerivPoly_def]
  simp only [add_mul, sub_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_neg_distrib] at hsym_acc ⊢
  rw [hsym_acc]
  have hlin2 : (∑ a : Fin n, ∑ b : Fin n, 2 * (K2 t (q t) a b * coordDeriv b U t (q t)) *
        deriv q t a) =
      2 * ∑ a : Fin n, ∑ b : Fin n, K2 t (q t) a b * deriv q t a * coordDeriv b U t (q t) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcubic : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordDeriv c (fun τ x ↦ K2 τ x a b) t (q t) * deriv q t c * deriv q t a * deriv q t b) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordDeriv c (fun τ x ↦ K2 τ x a b) t (q t) * deriv q t a * deriv q t b * deriv q t c :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad12 : (∑ a : Fin n, ∑ b : Fin n,
        coordDeriv b (fun τ x ↦ K1 τ x a) t (q t) * deriv q t b * deriv q t a) =
      ∑ a : Fin n, ∑ b : Fin n,
        coordDeriv b (fun τ x ↦ K1 τ x a) t (q t) * deriv q t a * deriv q t b :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin2, hcubic, hquad12]; ring

end Dynamics

/-! ### 3. Direct Method PDEs (`eq.cp8a`–`eq.cp8f`) and Equivalences -/

section DirectMethodPDEs

variable {n : ℕ}

/-- First direct-method PDE: cyclic symmetrization $K_{(ab,c)} = 0$, i.e.
$K_{ab,c} + K_{bc,a} + K_{ca,b} = 0$ at `(t, q)`. -/
def qfiSymmetrizedCurlEq (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (t : ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ a b c : Fin n,
    coordDeriv c (fun τ x ↦ K2 τ x a b) t q +
      coordDeriv a (fun τ x ↦ K2 τ x b c) t q +
      coordDeriv b (fun τ x ↦ K2 τ x c a) t q = 0

/-- Characterization of `qfiSymmetrizedCurlEq`. -/
theorem qfiSymmetrizedCurlEq_iff {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {t : ℝ} {q : Fin n → ℝ} :
    qfiSymmetrizedCurlEq K2 t q ↔
      ∀ a b c : Fin n, coordDeriv c (fun τ x ↦ K2 τ x a b) t q +
        coordDeriv a (fun τ x ↦ K2 τ x b c) t q +
        coordDeriv b (fun τ x ↦ K2 τ x c a) t q = 0 :=
  Iff.rfl

/-- Second direct-method PDE: $K_{ab,t} + K_{(a,b)} = 0$, i.e.
$K_{ab,t} + \frac{1}{2}(K_{a,b} + K_{b,a}) = 0$ at `(t, q)`. -/
def qfiTimeMixedEq (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ a b : Fin n,
    timeDeriv (fun τ x ↦ K2 τ x a b) t q +
      (1 / 2 : ℝ) * (coordDeriv b (fun τ x ↦ K1 τ x a) t q +
        coordDeriv a (fun τ x ↦ K1 τ x b) t q) = 0

/-- Characterization of `qfiTimeMixedEq`. -/
theorem qfiTimeMixedEq_iff {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {t : ℝ} {q : Fin n → ℝ} :
    qfiTimeMixedEq K2 K1 t q ↔
      ∀ a b : Fin n, timeDeriv (fun τ x ↦ K2 τ x a b) t q +
        (1 / 2 : ℝ) * (coordDeriv b (fun τ x ↦ K1 τ x a) t q +
          coordDeriv a (fun τ x ↦ K1 τ x b) t q) = 0 :=
  Iff.rfl

/-- Third direct-method PDE: $K_{a,t} + K_{,a} - 2 \sum_b K_{ab} U^{,b} = 0$ at
`(t, q)`. -/
def qfiLinearEq (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 U : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ a : Fin n,
    timeDeriv (fun τ x ↦ K1 τ x a) t q + coordDeriv a K0 t q -
      2 * ∑ b : Fin n, K2 t q a b * coordDeriv b U t q = 0

/-- Characterization of `qfiLinearEq`. -/
theorem qfiLinearEq_iff {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ} :
    qfiLinearEq K2 K1 K0 U t q ↔
      ∀ a : Fin n, timeDeriv (fun τ x ↦ K1 τ x a) t q + coordDeriv a K0 t q -
        2 * ∑ b : Fin n, K2 t q a b * coordDeriv b U t q = 0 :=
  Iff.rfl

/-- Fourth direct-method PDE: $K_{,t} - \sum_a K_a U^{,a} = 0$ at `(t, q)`. -/
def qfiScalarEq (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 U : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q : Fin n → ℝ) : Prop :=
  timeDeriv K0 t q - ∑ a : Fin n, K1 t q a * coordDeriv a U t q = 0

/-- Characterization of `qfiScalarEq`. -/
theorem qfiScalarEq_iff {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ} :
    qfiScalarEq K1 K0 U t q ↔
      timeDeriv K0 t q - ∑ a : Fin n, K1 t q a * coordDeriv a U t q = 0 :=
  Iff.rfl

/-- Combined direct-method PDEs at `(t, q)`. -/
def IsQfiPdeSol (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (K0 U : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q : Fin n → ℝ) : Prop :=
  qfiSymmetrizedCurlEq K2 t q ∧ qfiTimeMixedEq K2 K1 t q ∧
    qfiLinearEq K2 K1 K0 U t q ∧ qfiScalarEq K1 K0 U t q

/-- Characterization of `IsQfiPdeSol`. -/
theorem isQfiPdeSol_iff {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ} :
    IsQfiPdeSol K2 K1 K0 U t q ↔
      qfiSymmetrizedCurlEq K2 t q ∧ qfiTimeMixedEq K2 K1 t q ∧
        qfiLinearEq K2 K1 K0 U t q ∧ qfiScalarEq K1 K0 U t q :=
  Iff.rfl

/-- Fifth direct-method PDE, first integrability condition for $K$:
$K_{a,tt} - 2 (\sum_b K_{ab} U^{,b})_{,t} + (\sum_b K_b U^{,b})_{,a} = 0$. -/
def qfiIntegrabilityVecEq (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (U : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ a : Fin n,
    timeDeriv (timeDeriv (fun τ x ↦ K1 τ x a)) t q -
      2 * timeDeriv (fun τ x ↦ ∑ b : Fin n, K2 τ x a b * coordDeriv b U τ x) t q +
      coordDeriv a (fun τ x ↦ ∑ b : Fin n, K1 τ x b * coordDeriv b U τ x) t q = 0

/-- Characterization of `qfiIntegrabilityVecEq`. -/
theorem qfiIntegrabilityVecEq_iff {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ} :
    qfiIntegrabilityVecEq K2 K1 U t q ↔
      ∀ a : Fin n, timeDeriv (timeDeriv (fun τ x ↦ K1 τ x a)) t q -
        2 * timeDeriv (fun τ x ↦ ∑ b : Fin n, K2 τ x a b * coordDeriv b U τ x) t q +
        coordDeriv a (fun τ x ↦ ∑ b : Fin n, K1 τ x b * coordDeriv b U τ x) t q = 0 :=
  Iff.rfl

/-- Sixth direct-method PDE, second integrability condition for $K$:
$((\sum_c K_{ac} U^{,c})_{,b} - (\sum_c K_{bc} U^{,c})_{,a})
  - \frac{1}{2}(K_{a,bt} - K_{b,at}) = 0$. -/
def qfiIntegrabilityCurlEq (K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ) (U : ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ a b : Fin n,
    (coordDeriv b (fun τ x ↦ ∑ c : Fin n, K2 τ x a c * coordDeriv c U τ x) t q -
        coordDeriv a (fun τ x ↦ ∑ c : Fin n, K2 τ x b c * coordDeriv c U τ x) t q) -
      (1 / 2 : ℝ) * (timeDeriv (coordDeriv b (fun τ x ↦ K1 τ x a)) t q -
        timeDeriv (coordDeriv a (fun τ x ↦ K1 τ x b)) t q) = 0

/-- Characterization of `qfiIntegrabilityCurlEq`. -/
theorem qfiIntegrabilityCurlEq_iff {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ} :
    qfiIntegrabilityCurlEq K2 K1 U t q ↔
      ∀ a b : Fin n,
        (coordDeriv b (fun τ x ↦ ∑ c : Fin n, K2 τ x a c * coordDeriv c U τ x) t q -
            coordDeriv a (fun τ x ↦ ∑ c : Fin n, K2 τ x b c * coordDeriv c U τ x) t q) -
          (1 / 2 : ℝ) * (timeDeriv (coordDeriv b (fun τ x ↦ K1 τ x a)) t q -
            timeDeriv (coordDeriv a (fun τ x ↦ K1 τ x b)) t q) = 0 :=
  Iff.rfl

private lemma single_sum3 (C : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        C i j k * (Pi.single a (1 : ℝ) : Fin n → ℝ) i *
          (Pi.single b (1 : ℝ) : Fin n → ℝ) j * (Pi.single c (1 : ℝ) : Fin n → ℝ) k) =
      C a b c := by
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma single_sum2 (M : Fin n → Fin n → ℝ) (a b : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n,
        M i j * (Pi.single a (1 : ℝ) : Fin n → ℝ) i * (Pi.single b (1 : ℝ) : Fin n → ℝ) j) =
      M a b := by
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma qfiSymmetrizedCurlEq_iff_cubic_zero
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hK2_deriv_sym : ∀ c a b,
      coordDeriv c (fun τ x ↦ K2 τ x a b) t q = coordDeriv c (fun τ x ↦ K2 τ x b a) t q) :
    qfiSymmetrizedCurlEq K2 t q ↔
      ∀ v : Fin n → ℝ, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordDeriv c (fun τ x ↦ K2 τ x a b) t q * v a * v b * v c = 0 := by
  let C : Fin n → Fin n → Fin n → ℝ := fun a b c ↦ coordDeriv c (fun τ x ↦ K2 τ x a b) t q
  let T : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u w r ↦
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * u i * w j * r k
  constructor
  · intro h v
    have hs1 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, C b c a * v a * v b * v c) = T v v v := by
      dsimp only [T]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, C c a b * v a * v b * v c) = T v v v := by
      dsimp only [T]; conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have htriple : 3 * T v v v = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (C a b c + C b c a + C c a b) * v a * v b * v c := by
      simp only [add_mul, Finset.sum_add_distrib]; rw [hs1, hs2]; dsimp only [T]; ring
    have hz : 3 * T v v v = 0 := htriple ▸ Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        rw [show C a b c + C b c a + C c a b = 0 from h a b c]; ring
    linarith
  · intro hv a b c
    let u : Fin n → ℝ := Pi.single a (1 : ℝ)
    let w : Fin n → ℝ := Pi.single b (1 : ℝ)
    let r : Fin n → ℝ := Pi.single c (1 : ℝ)
    have hpol : T (u + w + r) (u + w + r) (u + w + r) - T (u + w) (u + w) (u + w) -
          T (w + r) (w + r) (w + r) - T (r + u) (r + u) (r + u) + T u u u + T w w w + T r r r =
        T u w r + T u r w + T w u r + T w r u + T r u w + T r w u := by
      dsimp only [T]; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring
    have hv' : ∀ x : Fin n → ℝ, T x x x = 0 := hv
    have hz : T u w r + T u r w + T w u r + T w r u + T r u w + T r w u = 0 := by
      rw [← hpol, hv', hv', hv', hv', hv', hv', hv']; ring
    simp only [T, C, u, w, r, single_sum3] at hz
    rw [hK2_deriv_sym b a c, hK2_deriv_sym c b a, hK2_deriv_sym a c b] at hz; linarith

private lemma qfiTimeMixedEq_iff_quad_zero
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {t : ℝ} {q : Fin n → ℝ}
    (hK2_time_sym : ∀ a b,
      timeDeriv (fun τ x ↦ K2 τ x a b) t q = timeDeriv (fun τ x ↦ K2 τ x b a) t q) :
    qfiTimeMixedEq K2 K1 t q ↔
      ∀ v : Fin n → ℝ, ∑ a : Fin n, ∑ b : Fin n,
        (timeDeriv (fun τ x ↦ K2 τ x a b) t q +
          coordDeriv b (fun τ x ↦ K1 τ x a) t q) * v a * v b = 0 := by
  let M : Fin n → Fin n → ℝ := fun a b ↦
    timeDeriv (fun τ x ↦ K2 τ x a b) t q + coordDeriv b (fun τ x ↦ K1 τ x a) t q
  let B : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u w ↦ ∑ a : Fin n, ∑ b : Fin n, M a b * u a * w b
  constructor
  · intro h v
    have hs : (∑ a : Fin n, ∑ b : Fin n, M b a * v a * v b) = B v v := by
      dsimp only [B]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : 2 * B v v = ∑ a : Fin n, ∑ b : Fin n, (M a b + M b a) * v a * v b := by
      simp only [add_mul, Finset.sum_add_distrib]; rw [hs]; dsimp only [B]; ring
    have hz : 2 * B v v = 0 := h2 ▸ Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun b _ ↦ by
        rw [show M a b + M b a = 0 by
          have hab := h a b; dsimp only [M]; rw [hK2_time_sym b a]; linarith]; ring
    linarith
  · intro hv a b
    let u : Fin n → ℝ := Pi.single a (1 : ℝ)
    let w : Fin n → ℝ := Pi.single b (1 : ℝ)
    have hpol : B (u + w) (u + w) - B u u - B w w = B u w + B w u := by
      dsimp only [B]; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring
    have hv' : ∀ x : Fin n → ℝ, B x x = 0 := hv
    have hz : B u w + B w u = 0 := by rw [← hpol, hv', hv', hv']; ring
    simp only [B, M, u, w, single_sum2] at hz; rw [hK2_time_sym b a] at hz; linarith

/-- The four direct-method PDEs hold at `(t, q)` iff `qfiTotalDerivPoly` vanishes
for every velocity `v : Fin n → ℝ`. -/
theorem isQfiPdeSol_iff_forall_qfiTotalDerivPoly_eq_zero
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ}
    (hK2_deriv_sym : ∀ c a b,
      coordDeriv c (fun τ x ↦ K2 τ x a b) t q = coordDeriv c (fun τ x ↦ K2 τ x b a) t q)
    (hK2_time_sym : ∀ a b,
      timeDeriv (fun τ x ↦ K2 τ x a b) t q = timeDeriv (fun τ x ↦ K2 τ x b a) t q) :
    IsQfiPdeSol K2 K1 K0 U t q ↔
      ∀ v : Fin n → ℝ, qfiTotalDerivPoly K2 K1 K0 U t q v = 0 := by
  let C3 : (Fin n → ℝ) → ℝ := fun v ↦ ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    coordDeriv c (fun τ x ↦ K2 τ x a b) t q * v a * v b * v c
  let C2 : (Fin n → ℝ) → ℝ := fun v ↦ ∑ a : Fin n, ∑ b : Fin n,
    (timeDeriv (fun τ x ↦ K2 τ x a b) t q + coordDeriv b (fun τ x ↦ K1 τ x a) t q) * v a * v b
  let C1 : (Fin n → ℝ) → ℝ := fun v ↦ ∑ a : Fin n,
    (timeDeriv (fun τ x ↦ K1 τ x a) t q + coordDeriv a K0 t q -
      2 * ∑ b : Fin n, K2 t q a b * coordDeriv b U t q) * v a
  let C0 : ℝ := timeDeriv K0 t q - ∑ a : Fin n, K1 t q a * coordDeriv a U t q
  have hscale : ∀ (s : ℝ) (v : Fin n → ℝ),
      qfiTotalDerivPoly K2 K1 K0 U t q (s • v) =
        s ^ 3 * C3 v + s ^ 2 * C2 v + s * C1 v + C0 := fun s v ↦ by
    rw [qfiTotalDerivPoly_def]
    have h3 : C3 (s • v) = s ^ 3 * C3 v := by
      dsimp only [C3]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h2 : C2 (s • v) = s ^ 2 * C2 v := by
      dsimp only [C2]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h1 : C1 (s • v) = s * C1 v := by
      dsimp only [C1]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    change C3 (s • v) + C2 (s • v) + C1 (s • v) + C0 = _; rw [h3, h2, h1]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩ v
    rw [qfiTotalDerivPoly_def]
    have h3 : C3 v = 0 := (qfiSymmetrizedCurlEq_iff_cubic_zero hK2_deriv_sym).mp ha v
    have h2 : C2 v = 0 := (qfiTimeMixedEq_iff_quad_zero hK2_time_sym).mp hb v
    have h1 : C1 v = 0 := Finset.sum_eq_zero fun a _ ↦ by rw [hc a, zero_mul]
    have h0 : C0 = 0 := hd
    change C3 v + C2 v + C1 v + C0 = 0
    rw [h3, h2, h1, h0]; ring
  · intro hv
    have h0 : C0 = 0 := by
      have hz := hv (0 : Fin n → ℝ)
      rw [← zero_smul ℝ (0 : Fin n → ℝ), hscale] at hz; simpa using hz
    have hsplit : ∀ v : Fin n → ℝ, C3 v = 0 ∧ C2 v = 0 ∧ C1 v = 0 := fun v ↦ by
      have hp1 := hscale 1 v ▸ hv (1 • v); have hm1 := hscale (-1) v ▸ hv ((-1) • v)
      have hp2 := hscale 2 v ▸ hv (2 • v); have hm2 := hscale (-2) v ▸ hv ((-2) • v)
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨(qfiSymmetrizedCurlEq_iff_cubic_zero hK2_deriv_sym).mpr fun v ↦ (hsplit v).1,
      (qfiTimeMixedEq_iff_quad_zero hK2_time_sym).mpr fun v ↦ (hsplit v).2.1, fun a ↦ ?_, h0⟩
    have ha := (hsplit (Pi.single a (1 : ℝ))).2.2
    dsimp only [C1] at ha
    simpa only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using ha

/-- Conservation of `qfiValue` along every Newtonian solution when `IsQfiPdeSol` holds on `s`. -/
theorem qfiValue_const_along_solution_of_pdes
    {U : ℝ → (Fin n → ℝ) → ℝ}
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 : ℝ → (Fin n → ℝ) → ℝ}
    {q : ℝ → Fin n → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hsol : IsNewtonianSol U q s)
    (hK2_sym : ∀ t ∈ s, ∀ a b, K2 t (q t) a b = K2 t (q t) b a)
    (hK2_deriv_sym : ∀ t ∈ s, ∀ c a b,
      coordDeriv c (fun τ x ↦ K2 τ x a b) t (q t) =
        coordDeriv c (fun τ x ↦ K2 τ x b a) t (q t))
    (hK2_time_sym : ∀ t ∈ s, ∀ a b,
      timeDeriv (fun τ x ↦ K2 τ x a b) t (q t) =
        timeDeriv (fun τ x ↦ K2 τ x b a) t (q t))
    (hK2 : ∀ t ∈ s, ∀ a b,
      DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K2 p.1 p.2 a b) (t, q t))
    (hK1 : ∀ t ∈ s, ∀ a,
      DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K1 p.1 p.2 a) (t, q t))
    (hK0 : ∀ t ∈ s, DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) ↦ K0 p.1 p.2) (t, q t))
    (hpde : ∀ t ∈ s, IsQfiPdeSol K2 K1 K0 U t (q t))
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    qfiValue K2 K1 K0 t₀ (q t₀) (deriv q t₀) = qfiValue K2 K1 K0 t₁ (q t₁) (deriv q t₁) := by
  have hderiv : ∀ t ∈ s,
      HasDerivAt (fun τ ↦ qfiValue K2 K1 K0 τ (q τ) (deriv q τ)) 0 t := fun t ht ↦ by
    have hd := hasDerivAt_qfiValue_along_solution (hsol t ht).1 (hsol t ht).2
      (hK2_sym t ht) (hK2 t ht) (hK1 t ht) (hK0 t ht)
    have hpoly := (isQfiPdeSol_iff_forall_qfiTotalDerivPoly_eq_zero
      (hK2_deriv_sym t ht) (hK2_time_sym t ht)).mp (hpde t ht) (deriv q t)
    exact hd.congr_deriv hpoly
  exact hs_open.is_const_of_deriv_eq_zero hs_conn
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) ht₀ ht₁

/-- First integrability condition follows from `qfiLinearEq` and `qfiScalarEq` on a
neighborhood of `(t, q)` when `K` is `C²` and `K₁` has differentiable time partials. -/
theorem qfiIntegrabilityVecEq_of_pdes
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ}
    (hK0 : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ K0 p.1 p.2) (t, q))
    (hK1t : ∀ a, DifferentiableAt ℝ
      (fun p : ℝ × (Fin n → ℝ) ↦ timeDeriv (fun τ x ↦ K1 τ x a) p.1 p.2) (t, q))
    (hc : ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (t, q), qfiLinearEq K2 K1 K0 U p.1 p.2)
    (hd : ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (t, q), qfiScalarEq K1 K0 U p.1 p.2) :
    qfiIntegrabilityVecEq K2 K1 U t q := fun a ↦ by
  have h1 : timeDeriv (fun τ x ↦ timeDeriv (fun σ y ↦ K1 σ y a) τ x + coordDeriv a K0 τ x) t q =
      timeDeriv (fun τ x ↦ 2 * ∑ b : Fin n, K2 τ x a b * coordDeriv b U τ x) t q :=
    timeDeriv_congr_nhds (hc.mono fun p hp ↦ by linarith [hp a])
  have h2 : coordDeriv a (fun τ x ↦ timeDeriv K0 τ x) t q =
      coordDeriv a (fun τ x ↦ ∑ b : Fin n, K1 τ x b * coordDeriv b U τ x) t q :=
    coordDeriv_congr_nhds a (hd.mono fun p hp ↦ sub_eq_zero.mp hp)
  rw [timeDeriv_add (hK1t a) (differentiableAt_coordDeriv a hK0), timeDeriv_const_mul] at h1
  rw [coordDeriv_timeDeriv_comm a hK0] at h2
  linarith

/-- Second integrability condition follows from `qfiLinearEq` on a neighborhood of
`(t, q)` when `K` and `K₁` are `C²`. -/
theorem qfiIntegrabilityCurlEq_of_pdes
    {K2 : ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {K1 : ℝ → (Fin n → ℝ) → Fin n → ℝ} {K0 U : ℝ → (Fin n → ℝ) → ℝ}
    {t : ℝ} {q : Fin n → ℝ}
    (hK0 : ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ K0 p.1 p.2) (t, q))
    (hK1 : ∀ a, ContDiffAt ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ K1 p.1 p.2 a) (t, q))
    (hc : ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (t, q), qfiLinearEq K2 K1 K0 U p.1 p.2) :
    qfiIntegrabilityCurlEq K2 K1 U t q := fun a b ↦ by
  have hcab : coordDeriv b (fun τ x ↦ timeDeriv (fun σ y ↦ K1 σ y a) τ x + coordDeriv a K0 τ x)
      t q = coordDeriv b (fun τ x ↦ 2 * ∑ c : Fin n, K2 τ x a c * coordDeriv c U τ x) t q :=
    coordDeriv_congr_nhds b (hc.mono fun p hp ↦ by linarith [hp a])
  have hcba : coordDeriv a (fun τ x ↦ timeDeriv (fun σ y ↦ K1 σ y b) τ x + coordDeriv b K0 τ x)
      t q = coordDeriv a (fun τ x ↦ 2 * ∑ c : Fin n, K2 τ x b c * coordDeriv c U τ x) t q :=
    coordDeriv_congr_nhds a (hc.mono fun p hp ↦ by linarith [hp b])
  rw [coordDeriv_add b (differentiableAt_timeDeriv (hK1 a)) (differentiableAt_coordDeriv a hK0),
    coordDeriv_const_mul b 2, coordDeriv_timeDeriv_comm b (hK1 a)] at hcab
  rw [coordDeriv_add a (differentiableAt_timeDeriv (hK1 b)) (differentiableAt_coordDeriv b hK0),
    coordDeriv_const_mul a 2, coordDeriv_timeDeriv_comm a (hK1 b)] at hcba
  have hcomm := coordDeriv_coordDeriv_comm a b hK0
  linarith

end DirectMethodPDEs

end Papers.arxiv_2111_08624
