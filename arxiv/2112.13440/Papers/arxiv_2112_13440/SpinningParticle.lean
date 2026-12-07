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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.ODE.ConstCoeffODE.Companion
public import PaperLib.Analysis.ODE.ConstCoeffODE.ExponentialBasis
public import PaperLib.Analysis.ODE.ConstCoeffODE.Operator
public import Papers.arxiv_2112_13440.HighOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Classical Spinning Particle (Section 2.1)

1D and 2D classical spinning particle Lagrangians, Euler–Lagrange equations, symmetry PDE
splitting, ODE solution via `ODE.sinusoidalBasisOn`, integrals `I₁..I₆`, and non-vacuity.

## Main declarations

* 1D & PDEs (`Papers.arxiv_2112_13440`): `spinningLagrangian1D`, `SpinningSymmetryPDEs`,
  `eulerLagrange2_spinningLagrangian1D`, `spinning_variationalSymmetryLHS2_eq`,
  `spinning_variationalSymmetryCond2_of_PDEs`, `spinning_PDEs_of_variationalSymmetryCond2`,
  `solve_fourthOrderOscillatorOn`, `spinning_solve_PDEs`.
* Integrals & 2D (`Papers.arxiv_2112_13440`): `spinningIntegral1`..`6`,
  `conservedCharge2_spinning1D`, `spinningIntegral1_const`..`6_const`,
  `spinningLagrangian2D`, `spinningRotEta`, `spinning_nonvacuity_witness`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
lines 116–205): eqs. `(120)`, `(124)` (1D E–L), `(130)`, `(135)–(141)` (PDEs), `(145)–(180)`
(5-parameter solution), `(186)`, `(191)–(195)` (`I₁..I₅`), and `(199)–(203)` (2D + `I₆`).

## Formalization Notes

None in Section 2.1.
-/

public section
open Filter PaperLib Set
open scoped ContDiff Topology
namespace Papers.arxiv_2112_13440

private lemma hd_it (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (k + 1 : ℕ) f) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t :=
  by rw [iteratedDeriv_succ]; exact (hf.differentiable_iteratedDeriv' k t).hasDerivAt
private lemma hd_d1_at {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := by simpa [iteratedDeriv_succ,
  iteratedDeriv_one] using (differentiableAt_iteratedDeriv_of_contDiffAt (k := 1) hx).hasDerivAt
private lemma cd_add {k m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hdk : ContDiff ℝ m (iteratedDeriv k f)) : ContDiff ℝ (k + m : ℕ) f := by
  have hk := contDiff_nat_iff_iteratedDeriv.mp hf
  have hm := contDiff_nat_iff_iteratedDeriv.mp hdk
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply] at hm
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun n hn ↦ (le_or_gt n k).elim (hk.1 n) fun _ ↦ ?_,
    fun n hn ↦ (lt_or_ge n k).elim (hk.2 n) fun _ ↦ ?_⟩ <;>
    [simpa [iteratedDeriv_eq_iterate, show n - k + k = n by omega] using hm.1 (n - k) (by omega);
     simpa [iteratedDeriv_eq_iterate, show n - k + k = n by omega] using hm.2 (n - k) (by omega)]
private lemma const_of_hd0 {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (x y : ℝ) : f x = f y :=
  isOpen_univ.is_const_of_deriv_eq_zero convex_univ.isPreconnected (fun t _ ↦
    (hf t).differentiableAt.differentiableWithinAt) (fun t _ ↦ (hf t).deriv) trivial trivial
private lemma cd4_proj {n : ℕ} {x : ℝ → Fin n → ℝ} {t : ℝ} (h : ContDiffAt ℝ 4 x t)
    (i : Fin n) : ContDiffAt ℝ 4 (fun s ↦ x s i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp t h
private lemma el2_osc_coord {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ} {i : Fin n}
    (h0 : ∀ J t, jetPartial L 0 i J t = 0) (h1 : ∀ J t, jetPartial L 1 i J t = -J 1 i)
    (h2 : ∀ J t, jetPartial L 2 i J t = J 2 i) {x : ℝ → Fin n → ℝ} {f : ℝ → ℝ}
    (hf : ∀ s, x s i = f s) (t : ℝ) :
    eulerLagrange2 L x t i = iteratedDeriv 4 f t + iteratedDeriv 2 f t := by
  rw [eulerLagrange2_def, h0, show (fun s ↦ jetPartial L 1 i (jetVec 2 x s) s) = (-deriv f ·) from
      funext fun s ↦ by simp [h1, jetVec_apply, hf, iteratedDeriv_one],
    show (fun s ↦ jetPartial L 2 i (jetVec 2 x s) s) = iteratedDeriv 2 f from
      funext fun s ↦ by simp [h2, jetVec_apply, hf], deriv.fun_neg, ← iteratedDeriv_one,
    ← iteratedDeriv_succ', show iteratedDeriv 2 (iteratedDeriv 2 f) t = iteratedDeriv 4 f t by
      simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]]; ring

/-! ### 1. 1D Spinning Particle Lagrangian and Euler–Lagrange Equation -/
/-- 1D spinning particle Lagrangian `L(x, x', x''; t) = (x''² - x'²) / 2`. -/
noncomputable def spinningLagrangian1D (J : Fin 3 → Fin 1 → ℝ) (_ : ℝ) : ℝ :=
  (J 2 0 ^ 2 - J 1 0 ^ 2) / 2
/-- Definitional unfolding of `spinningLagrangian1D`. -/
theorem spinningLagrangian1D_def : spinningLagrangian1D =
    fun (J : Fin 3 → Fin 1 → ℝ) (_ : ℝ) ↦ (J 2 0 ^ 2 - J 1 0 ^ 2) / 2 := (rfl)
/-- Pointwise evaluation of `spinningLagrangian1D`. -/
@[simp] theorem spinningLagrangian1D_apply (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    spinningLagrangian1D J t = (J 2 0 ^ 2 - J 1 0 ^ 2) / 2 := (rfl)
/-- Smoothness of `Function.uncurry spinningLagrangian1D`. -/
theorem contDiff_spinningLagrangian1D : ContDiff ℝ ⊤ (Function.uncurry spinningLagrangian1D) := by
  simp only [Function.uncurry_def, spinningLagrangian1D_def]; fun_prop
/-- Position jet partial of `spinningLagrangian1D` vanishes. -/
@[simp] theorem jetPartial_spinningLagrangian1D_zero (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial spinningLagrangian1D 0 0 J t = 0 :=
  by rw [jetPartial_def, spinningLagrangian1D_def]; simp [patchJet_apply]
/-- Velocity jet partial of `spinningLagrangian1D`. -/
@[simp] theorem jetPartial_spinningLagrangian1D_one (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial spinningLagrangian1D 1 0 J t = -J 1 0 :=
  by rw [jetPartial_def, spinningLagrangian1D_def]; simp [patchJet_apply]; ring
/-- Acceleration jet partial of `spinningLagrangian1D`. -/
@[simp] theorem jetPartial_spinningLagrangian1D_two (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    jetPartial spinningLagrangian1D 2 0 J t = J 2 0 :=
  by rw [jetPartial_def, spinningLagrangian1D_def]; simp [patchJet_apply]
/-- Time partial of `spinningLagrangian1D` vanishes. -/
@[simp] theorem timePartial_spinningLagrangian1D (J : Fin 3 → Fin 1 → ℝ) (t : ℝ) :
    timePartial spinningLagrangian1D J t = 0 :=
  by rw [timePartial_def, spinningLagrangian1D_def]; simp
/-- Second-order Euler–Lagrange operator on `spinningLagrangian1D`: `x⁽⁴⁾ + x''`. -/
theorem eulerLagrange2_spinningLagrangian1D (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrange2 spinningLagrangian1D (curve1D x) t 0 = iteratedDeriv 4 x t +
      iteratedDeriv 2 x t := el2_osc_coord jetPartial_spinningLagrangian1D_zero
  jetPartial_spinningLagrangian1D_one jetPartial_spinningLagrangian1D_two (curve1D_apply x · 0) t
/-- Equivalence for `IsEulerLagrange2On spinningLagrangian1D I (curve1D x)`. -/
theorem isEulerLagrange2On_spinningLagrangian1D_iff (I : Set ℝ) (x : ℝ → ℝ) :
    IsEulerLagrange2On spinningLagrangian1D I (curve1D x) ↔ (∀ t ∈ I, ContDiffAt ℝ 4 x t) ∧
      ∀ t ∈ I, iteratedDeriv 4 x t + iteratedDeriv 2 x t = 0 := by
  rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
  refine and_congr (forall₂_congr fun t _ ↦ ⟨fun h ↦ ?_, contDiffAt_curve1D⟩)
    (forall₂_congr fun t _ ↦ by
      rw [Fin.forall_fin_one, ← eulerLagrange2_eq_high, eulerLagrange2_spinningLagrangian1D])
  rw [show x = fun s ↦ curve1D x s 0 from funext fun s ↦ (curve1D_apply x s 0).symm]
  exact cd4_proj (by simpa using h) 0

/-! ### 2. 1D Variational Symmetry PDE Splitting -/
/-- Lift `η : ℝ × ℝ → ℝ` to `Fin 1 → ℝ`. -/
def eta1D (η : ℝ × ℝ → ℝ) (q : Fin 1 → ℝ) (t : ℝ) : Fin 1 → ℝ := fun _ ↦ η (q 0, t)
/-- Definitional unfolding of `eta1D`. -/
theorem eta1D_def (η) : eta1D η = fun q t (_ : Fin 1) ↦ η (q 0, t) := (rfl)
/-- Pointwise evaluation of `eta1D`. -/
@[simp] theorem eta1D_apply (η) (q) (t : ℝ) (i : Fin 1) : eta1D η q t i = η (q 0, t) := (rfl)
/-- Lift `ζ : ℝ × ℝ → ℝ` to `Fin 1 → ℝ`. -/
def zeta1D (ζ : ℝ × ℝ → ℝ) (q : Fin 1 → ℝ) (t : ℝ) : ℝ := ζ (q 0, t)
/-- Definitional unfolding of `zeta1D`. -/
theorem zeta1D_def (ζ) : zeta1D ζ = fun q t ↦ ζ (q 0, t) := (rfl)
/-- Pointwise evaluation of `zeta1D`. -/
@[simp] theorem zeta1D_apply (ζ) (q) (t : ℝ) : zeta1D ζ q t = ζ (q 0, t) := (rfl)
/-- Lift 1D gauge `G(x, v, t)` to `(Fin 2 → Fin 1 → ℝ) → ℝ → ℝ`. -/
def gauge1D (G : ℝ → ℝ → ℝ → ℝ) (J : Fin 2 → Fin 1 → ℝ) (t : ℝ) : ℝ := G (J 0 0) (J 1 0) t
/-- Definitional unfolding of `gauge1D`. -/
theorem gauge1D_def (G) : gauge1D G = fun J t ↦ G (J 0 0) (J 1 0) t := (rfl)
/-- Pointwise evaluation of `gauge1D`. -/
@[simp] theorem gauge1D_apply (G) (J) (t : ℝ) : gauge1D G J t = G (J 0 0) (J 1 0) t := (rfl)
/-- Spatial partial `∂G/∂x` of `G(x, v, t)`. -/
noncomputable def gPartX (G : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ := deriv (fun q ↦ G q v t) x
/-- Definitional unfolding of `gPartX`. -/
theorem gPartX_def (G) (x v t : ℝ) : gPartX G x v t = deriv (fun q ↦ G q v t) x := (rfl)
/-- Velocity partial `∂G/∂v` of `G(x, v, t)`. -/
noncomputable def gPartV (G : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ := deriv (fun w ↦ G x w t) v
/-- Definitional unfolding of `gPartV`. -/
theorem gPartV_def (G) (x v t : ℝ) : gPartV G x v t = deriv (fun w ↦ G x w t) v := (rfl)
/-- Time partial `∂G/∂t` of `G(x, v, t)`. -/
noncomputable def gPartT (G : ℝ → ℝ → ℝ → ℝ) (x v t : ℝ) : ℝ := deriv (fun s ↦ G x v s) t
/-- Definitional unfolding of `gPartT`. -/
theorem gPartT_def (G) (x v t : ℝ) : gPartT G x v t = deriv (fun s ↦ G x v s) t := (rfl)
private lemma hd_planar {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f univ) {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) : HasDerivAt (fun s ↦ f (x s, s)) (partialFst f (x t, t) *
      deriv x t + partialSnd f (x t, t)) t := by
  simpa [smul_eq_mul, one_mul, mul_comm] using hasDerivAt_comp_curve isOpen_univ hf
    (mem_univ (x t, t)) hx.hasDerivAt (hasDerivAt_id' t)
private lemma id2_planar {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (fun s ↦ f (x s, s)) t = partialFst f (x t, t) * iteratedDeriv 2 x t +
      deriv x t ^ 2 * partialFst (partialFst f) (x t, t) + 2 * deriv x t *
      partialSnd (partialFst f) (x t, t) + partialSnd (partialSnd f) (x t, t) := by
  have hev : deriv (fun r ↦ f (x r, r)) =ᶠ[𝓝 t] fun s ↦ partialFst f (x s, s) * deriv x s +
      partialSnd f (x s, s) := (hx.eventually (by simp)).mono fun s hs ↦
    (hd_planar (hf.contDiffOn.of_le one_le_two) (hs.differentiableAt (by norm_num))).deriv
  have hdx := hx.differentiableAt (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, (((hd_planar (hf.contDiffOn.partialFst
    isOpen_univ) hdx).fun_mul (hd_d1_at hx)).fun_add (hd_planar (hf.contDiffOn.partialSnd
    isOpen_univ) hdx)).deriv, partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ
    hf.contDiffOn (mem_univ _)]; ring
private lemma hd_gauge {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) : HasDerivAt (fun s ↦ gauge1D G (jetTrunc 2 (jetVec 2
      (curve1D x) s)) s) (gPartX G (x t) (deriv x t) t * deriv x t + gPartV G (x t)
        (deriv x t) t * iteratedDeriv 2 x t + gPartT G (x t) (deriv x t) t) t := by
  rw [show (fun s ↦ gauge1D G (jetTrunc 2 (jetVec 2 (curve1D x) s)) s) = fun s ↦
      G (x s) (deriv x s) s from funext fun s ↦ by simp [jetVec_apply, iteratedDeriv_one]]
  set q := x t; set v := deriv x t
  set D := fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (q, v, t)
  have hGf : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) D (q, v, t) :=
    ((hG.contDiffAt (x := (q, v, t))).differentiableAt one_ne_zero).hasFDerivAt
  have hpx : gPartX G q v t = D (1, 0, 0) := by rw [gPartX_def]; exact (hGf.comp_hasDerivAt q
    ((hasDerivAt_id' q).prodMk ((hasDerivAt_const q v).prodMk (hasDerivAt_const q t)))).deriv
  have hpv : gPartV G q v t = D (0, 1, 0) := by rw [gPartV_def]; exact (hGf.comp_hasDerivAt v
    ((hasDerivAt_const v q).prodMk ((hasDerivAt_id' v).prodMk (hasDerivAt_const v t)))).deriv
  have hpt : gPartT G q v t = D (0, 0, 1) := by rw [gPartT_def]; exact (hGf.comp_hasDerivAt t
    ((hasDerivAt_const t q).prodMk ((hasDerivAt_const t v).prodMk (hasDerivAt_id' t)))).deriv
  refine (hGf.comp_hasDerivAt t ((hx.differentiableAt (by norm_num)).hasDerivAt.prodMk
    ((hd_d1_at hx).prodMk (hasDerivAt_id' t)))).congr_deriv ?_
  rw [show (v, (iteratedDeriv 2 x t, (1 : ℝ))) = v • ((1 : ℝ), (0 : ℝ), 0) +
      iteratedDeriv 2 x t • ((0 : ℝ), 1, 0) + (1 : ℝ) • ((0 : ℝ), 0, 1) from by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul, ← hpx, ← hpv, ← hpt]; ring
/-- Polynomial splitting in `x''(t)` of the second-order variational symmetry LHS. -/
theorem spinning_variationalSymmetryLHS2_eq {η ζ : ℝ × ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ) {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    variationalSymmetryLHS2 spinningLagrangian1D (eta1D η) (zeta1D ζ) (curve1D x) t =
      iteratedDeriv 2 x t ^ 2 * (partialFst η (x t, t) - (5 / 2 : ℝ) * deriv x t *
        partialFst ζ (x t, t) - (3 / 2 : ℝ) * partialSnd ζ (x t, t)) + iteratedDeriv 2 x t *
        (deriv x t ^ 2 * partialFst (partialFst η) (x t, t) + 2 * deriv x t *
        partialSnd (partialFst η) (x t, t) + partialSnd (partialSnd η) (x t, t) - deriv x t ^ 3 *
        partialFst (partialFst ζ) (x t, t) - 2 * deriv x t ^ 2 * partialSnd (partialFst ζ)
        (x t, t) - deriv x t * partialSnd (partialSnd ζ) (x t, t)) +
        ((1 / 2 : ℝ) * deriv x t ^ 3 * partialFst ζ (x t, t) + deriv x t ^ 2 *
        (-partialFst η (x t, t) + (1 / 2 : ℝ) * partialSnd ζ (x t, t)) - deriv x t *
        partialSnd η (x t, t)) := by
  rw [variationalSymmetryLHS2_def, Fin.sum_univ_one, jetPartial_spinningLagrangian1D_zero,
    jetPartial_spinningLagrangian1D_one, jetPartial_spinningLagrangian1D_two,
    timePartial_spinningLagrangian1D, spinningLagrangian1D_apply]
  simp only [eta1D_apply, zeta1D_apply, curve1D_apply, jetVec_apply, Fin.val_one, Fin.val_two,
    iteratedDeriv_one]
  have hdx := hx.differentiableAt (by norm_num)
  rw [(hd_planar (hη.contDiffOn.of_le one_le_two) hdx).deriv, (hd_planar
    (hζ.contDiffOn.of_le one_le_two) hdx).deriv, id2_planar hη hx, id2_planar hζ hx]; ring
/-- The three determining PDEs for 1D spinning particle symmetries. -/
def SpinningSymmetryPDEs (η ζ : ℝ × ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x v t, partialFst η (x, t) - (5 / 2 : ℝ) * v * partialFst ζ (x, t) -
    (3 / 2 : ℝ) * partialSnd ζ (x, t) = 0) ∧ (∀ x v t, gPartV G x v t = v ^ 2 *
    partialFst (partialFst η) (x, t) + 2 * v * partialSnd (partialFst η) (x, t) +
    partialSnd (partialSnd η) (x, t) - v ^ 3 * partialFst (partialFst ζ) (x, t) - 2 * v ^ 2 *
    partialSnd (partialFst ζ) (x, t) - v * partialSnd (partialSnd ζ) (x, t)) ∧ (∀ x v t, v *
    gPartX G x v t + gPartT G x v t = (1 / 2 : ℝ) * v ^ 3 * partialFst ζ (x, t) + v ^ 2 *
    (-partialFst η (x, t) + (1 / 2 : ℝ) * partialSnd ζ (x, t)) - v * partialSnd η (x, t))
/-- Characterization of `SpinningSymmetryPDEs`. -/
@[simp] theorem spinningSymmetryPDEs_iff (η ζ : ℝ × ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ) :
    SpinningSymmetryPDEs η ζ G ↔ (∀ x v t, partialFst η (x, t) - (5 / 2 : ℝ) * v *
      partialFst ζ (x, t) - (3 / 2 : ℝ) * partialSnd ζ (x, t) = 0) ∧ (∀ x v t, gPartV G x v t =
      v ^ 2 * partialFst (partialFst η) (x, t) + 2 * v * partialSnd (partialFst η) (x, t) +
      partialSnd (partialSnd η) (x, t) - v ^ 3 * partialFst (partialFst ζ) (x, t) - 2 * v ^ 2 *
      partialSnd (partialFst ζ) (x, t) - v * partialSnd (partialSnd ζ) (x, t)) ∧ (∀ x v t, v *
      gPartX G x v t + gPartT G x v t = (1 / 2 : ℝ) * v ^ 3 * partialFst ζ (x, t) + v ^ 2 *
      (-partialFst η (x, t) + (1 / 2 : ℝ) * partialSnd ζ (x, t)) - v * partialSnd η (x, t)) :=
  Iff.rfl
/-- Sufficiency: `SpinningSymmetryPDEs` implies `VariationalSymmetryCond2` on `C²` curves. -/
theorem spinning_variationalSymmetryCond2_of_PDEs {η ζ : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2))
    (hpde : SpinningSymmetryPDEs η ζ G) (I : Set ℝ) {x : ℝ → ℝ}
    (hx : ∀ t ∈ I, ContDiffAt ℝ 2 x t) : VariationalSymmetryCond2 spinningLagrangian1D
      (eta1D η) (zeta1D ζ) (gauge1D G) I (curve1D x) := by
  rw [variationalSymmetryCond2_iff]; intro t ht
  obtain ⟨h1, h2, h3⟩ := (spinningSymmetryPDEs_iff η ζ G).mp hpde
  rw [spinning_variationalSymmetryLHS2_eq hη hζ (hx t ht), (hd_gauge hG (hx t ht)).deriv,
    h1 (x t) (deriv x t) t, ← h2 (x t) (deriv x t) t, ← h3 (x t) (deriv x t) t]; ring
/-- Necessity: `VariationalSymmetryCond2` along all `C³` curves implies `SpinningSymmetryPDEs`. -/
theorem spinning_PDEs_of_variationalSymmetryCond2 {η ζ : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ)
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2))
    (hsym : ∀ x : ℝ → ℝ, ContDiff ℝ 3 x → VariationalSymmetryCond2 spinningLagrangian1D
      (eta1D η) (zeta1D ζ) (gauge1D G) Set.univ (curve1D x)) : SpinningSymmetryPDEs η ζ G := by
  have ev (x v t a : ℝ) := by
    let q : ℝ → ℝ := fun s ↦ x + v * (s - t) + a * (s - t) ^ 2 / 2
    have hdq (s) : HasDerivAt q (v + a * (s - t)) s := (((hasDerivAt_const s x).fun_add
      (((hasDerivAt_id' s).sub_const t).const_mul v)).fun_add (((((hasDerivAt_id' s).sub_const
      t).fun_pow 2).const_mul a).div_const 2)).congr_deriv (by ring)
    have hq : ContDiff ℝ 3 q := by dsimp [q]; fun_prop
    have hc := (variationalSymmetryCond2_iff _ _ _ _ _ _).mp (hsym q hq) t (mem_univ t)
    rw [spinning_variationalSymmetryLHS2_eq hη hζ (hq.contDiffAt.of_le (by norm_num)),
      (hd_gauge hG (hq.contDiffAt.of_le (by norm_num))).deriv, show q t = x by simp [q],
      show deriv q t = v by simpa using (hdq t).deriv, show iteratedDeriv 2 q t = a by
        rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ (hdq s).deriv]; simp] at hc
    exact hc
  exact (spinningSymmetryPDEs_iff η ζ G).mpr
    ⟨fun x v t ↦ by linarith [ev x v t 1, ev x v t (-1), ev x v t 0],
     fun x v t ↦ by linarith [ev x v t 1, ev x v t (-1)], fun x v t ↦ by linarith [ev x v t 0]⟩

/-! ### 3. Solving the PDE System via ODEs and `ODE.sinusoidalBasisOn` -/
/-- Coefficient tuple `![0, 0, 1, 0, 1]` representing `y⁽⁴⁾ + y'' = 0`. -/
def spinningODECoeffs : Fin 5 → ℝ := ![0, 0, 1, 0, 1]
/-- Definitional unfolding of `spinningODECoeffs`. -/
theorem spinningODECoeffs_def : spinningODECoeffs = ![0, 0, 1, 0, 1] := (rfl)
/-- Action of `ODE.constCoeffDiffOp 4 spinningODECoeffs`: `f''(t) + f⁽⁴⁾(t)`. -/
theorem constCoeffDiffOp_spinningODECoeffs (f : ℝ → ℝ) (t : ℝ) :
    ODE.constCoeffDiffOp 4 spinningODECoeffs f t = iteratedDeriv 2 f t + iteratedDeriv 4 f t := by
  rw [ODE.constCoeffDiffOp_apply, spinningODECoeffs_def, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add, add_zero]; rfl
private lemma spinningCharPoly_split : ODE.constCoeffCharPoly 4 spinningODECoeffs =
    Polynomial.C (spinningODECoeffs (Fin.last 4)) * (∏ r : Fin 1, (Polynomial.X - Polynomial.C
      ((![0] : Fin 1 → ℝ) r)) ^ ((![2] : Fin 1 → ℕ) r)) * ∏ s : Fin 1, ((Polynomial.X -
        Polynomial.C ((![0] : Fin 1 → ℝ) s)) ^ 2 + Polynomial.C ((![1] : Fin 1 → ℝ) s ^ 2)) ^
          ((![1] : Fin 1 → ℕ) s) := by
  rw [show spinningODECoeffs (Fin.last 4) = 1 from rfl, ODE.constCoeffCharPoly_def,
    spinningODECoeffs_def, Fin.sum_univ_five, Fin.prod_univ_one, Fin.prod_univ_one]
  simp [Fin.isValue]; ring
private lemma hd_osc (a b c d t : ℝ) : HasDerivAt (fun s ↦ a * Real.sin s + b * Real.cos s +
    c * s + d) (a * Real.cos t - b * Real.sin t + c) t := (((((Real.hasDerivAt_sin t).const_mul
  a).fun_add ((Real.hasDerivAt_cos t).const_mul b)).fun_add ((hasDerivAt_id' t).const_mul
  c)).fun_add (hasDerivAt_const t d)).congr_deriv (by ring)
private lemma osc_iteratedDeriv (c₂ c₃ c₄ c₅ : ℝ) :
    let f : ℝ → ℝ := fun t ↦ c₂ * Real.sin t + c₃ * Real.cos t + c₄ * t + c₅
    deriv f = (fun t ↦ c₂ * Real.cos t - c₃ * Real.sin t + c₄) ∧
    iteratedDeriv 2 f = (fun t ↦ -c₂ * Real.sin t - c₃ * Real.cos t) ∧
    iteratedDeriv 3 f = (fun t ↦ -c₂ * Real.cos t + c₃ * Real.sin t) ∧
    iteratedDeriv 4 f = (fun t ↦ c₂ * Real.sin t + c₃ * Real.cos t) := by
  have dr (a b c d : ℝ) : deriv (fun s ↦ a * Real.sin s + b * Real.cos s + c * s + d) =
      fun t ↦ (-b) * Real.sin t + a * Real.cos t + 0 * t + c :=
    funext fun t ↦ ((hd_osc a b c d t).congr_deriv (by ring)).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, dr]
  refine ⟨by ext; ring, by ext; ring, by ext; ring, by ext; ring⟩
private lemma partials_affine_3half {η : ℝ × ℝ → ℝ} {ζ₀ A : ℝ → ℝ}
    (hζ₀ : ContDiff ℝ 3 ζ₀) (hA : ContDiff ℝ 2 A)
    (hη : ∀ x t, η (x, t) = (3 / 2 : ℝ) * x * deriv ζ₀ t + A t) :
    (∀ x t, partialFst η (x, t) = (3 / 2 : ℝ) * deriv ζ₀ t) ∧
    (∀ x t, partialSnd η (x, t) = (3 / 2 : ℝ) * x * iteratedDeriv 2 ζ₀ t + deriv A t) ∧
    (∀ x t, partialFst (partialFst η) (x, t) = 0) ∧
    (∀ x t, partialSnd (partialFst η) (x, t) = (3 / 2 : ℝ) * iteratedDeriv 2 ζ₀ t) ∧
    (∀ x t, partialSnd (partialSnd η) (x, t) =
      (3 / 2 : ℝ) * x * iteratedDeriv 3 ζ₀ t + iteratedDeriv 2 A t) := by
  have heq : η = fun p ↦ (3 / 2 : ℝ) * p.1 * deriv ζ₀ p.2 + A p.2 := funext fun ⟨x, t⟩ ↦ hη x t
  have hf (x t) : partialFst η (x, t) = (3 / 2 : ℝ) * deriv ζ₀ t := by
    rw [heq, partialFst_def]; simp
  have hs (x t) : partialSnd η (x, t) = (3 / 2 : ℝ) * x * iteratedDeriv 2 ζ₀ t + deriv A t := by
    rw [heq, partialSnd_def]
    exact (((hd_d1_at (hζ₀.contDiffAt.of_le (by norm_num))).const_mul ((3 / 2 : ℝ) * x)).fun_add
      ((hA.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt).deriv
  refine ⟨hf, hs, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · rw [partialFst_def, show (fun q ↦ partialFst η (q, t)) = _ from funext (hf · t)]; simp
  · rw [partialSnd_def, show (fun s ↦ partialFst η (x, s)) = _ from funext (hf x),
      deriv_const_mul_field, ← iteratedDeriv_one, ← iteratedDeriv_succ']
  · rw [partialSnd_def, show (fun s ↦ partialSnd η (x, s)) = _ from funext (hs x)]
    exact (((hd_it 2 hζ₀ t).const_mul _).fun_add (hd_d1_at hA.contDiffAt)).deriv
private lemma sum_spinning_idx (g : ((r : Fin 1) × Fin (![2] r)) ⊕
    ((s : Fin 1) × Fin (![1] s)) ⊕ ((s : Fin 1) × Fin (![1] s)) → ℝ) :
    (∑ idx, g idx) = g (Sum.inr (Sum.inr ⟨0, ⟨0, by norm_num⟩⟩)) +
      g (Sum.inr (Sum.inl ⟨0, ⟨0, by norm_num⟩⟩)) +
      g (Sum.inl ⟨0, ⟨1, by norm_num⟩⟩) + g (Sum.inl ⟨0, ⟨0, by norm_num⟩⟩) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
    Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  change (∑ j : Fin 2, g (Sum.inl ⟨0, ⟨j.1, by simp [j.isLt]⟩⟩)) + ((∑ j : Fin 1, g (Sum.inr
    (Sum.inl ⟨0, ⟨j.1, by simp⟩⟩))) + ∑ j : Fin 1, g (Sum.inr (Sum.inr ⟨0, ⟨j.1, by simp⟩⟩))) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]; simp only [Fin.val_zero,
    Fin.val_one]; ring
/-- Local general solution of `f⁽⁴⁾ + f'' = 0` on `I` via `ODE.sinusoidalBasisOn`. -/
theorem solve_fourthOrderOscillatorOn {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (f : ℝ → ℝ) :
    ODE.IsConstCoeffSolOn 4 spinningODECoeffs I f ↔
      ∃ c₂ c₃ c₄ c₅ : ℝ, ∀ t ∈ I, f t = c₂ * Real.sin t + c₃ * Real.cos t + c₄ * t + c₅ := by
  constructor
  · intro hsol
    have hc : spinningODECoeffs (Fin.last 4) ≠ 0 := by simp [spinningODECoeffs_def]
    have hρ : Function.Injective (![0] : Fin 1 → ℝ) := fun x y _ ↦ Subsingleton.elim x y
    have hβ : ∀ s : Fin 1, (0 : ℝ) < (![1] : Fin 1 → ℝ) s := fun _ ↦ by norm_num
    have hαβ : Function.Injective (fun s : Fin 1 ↦ ((![0] : Fin 1 → ℝ) s, (![1] : Fin 1 → ℝ) s))
      := fun x y _ ↦ Subsingleton.elim x y
    let B := ODE.sinusoidalBasisOn (by decide) hc hρ ![2] hβ hαβ ![1] spinningCharPoly_split
      hI_open hI_conv hI_ne
    let g : ODE.constCoeffSolSpaceOn 4 spinningODECoeffs I := ⟨I.domRestrict f,
      (ODE.mem_constCoeffSolSpaceOn_restrict_iff 4 spinningODECoeffs hI_open f).mpr hsol⟩
    refine ⟨B.repr g (Sum.inr (Sum.inr ⟨0, ⟨0, by norm_num⟩⟩)), B.repr g (Sum.inr (Sum.inl ⟨0,
      ⟨0, by norm_num⟩⟩)), B.repr g (Sum.inl ⟨0, ⟨1, by norm_num⟩⟩),
      B.repr g (Sum.inl ⟨0, ⟨0, by norm_num⟩⟩), fun t ht ↦ ?_⟩
    have hsum := congrArg (fun u : ODE.constCoeffSolSpaceOn 4 spinningODECoeffs I ↦
      (u : I → ℝ) ⟨t, ht⟩) (B.sum_repr g)
    rw [Submodule.coe_sum, Finset.sum_apply, sum_spinning_idx] at hsum; dsimp only [g, B] at hsum
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ODE.sinusoidalBasisOn_apply,
      Set.domRestrict_apply, ODE.sinusoidalFamily_inl, ODE.sinusoidalFamily_inr_inl,
      ODE.sinusoidalFamily_inr_inr, ODE.expMonomial_real, Matrix.cons_val_zero, zero_mul,
      Real.exp_zero, pow_zero, pow_one, mul_one, one_mul] at hsum; exact hsum.symm
  · rintro ⟨c₂, c₃, c₄, c₅, hform⟩
    refine ((ODE.isConstCoeffSol_iff 4 spinningODECoeffs _).mpr ⟨by fun_prop, fun t ↦ ?_⟩ |>.on
      I).congr_of_isOpen hI_open (fun t ht ↦ (hform t ht).symm)
    obtain ⟨_, hd2, _, hd4⟩ := osc_iteratedDeriv c₂ c₃ c₄ c₅
    rw [constCoeffDiffOp_spinningODECoeffs, hd2, hd4]; ring
/-- Global general solution of `f⁽⁴⁾ + f'' = 0` via `ODE.sinusoidalBasisOn`. -/
theorem solve_fourthOrderOscillator (f : ℝ → ℝ) :
    ODE.IsConstCoeffSol 4 spinningODECoeffs f ↔
      ∃ c₂ c₃ c₄ c₅ : ℝ, ∀ t : ℝ, f t = c₂ * Real.sin t + c₃ * Real.cos t + c₄ * t + c₅ := by
  rw [ODE.isConstCoeffSol_iff_on_univ, solve_fourthOrderOscillatorOn isOpen_univ convex_univ
    Set.univ_nonempty]; simp only [mem_univ, true_implies]
/-- Reduction of `(η, ζ)` from the first PDE: `ζ = ζ₀(t)`, `η = (3/2) x ζ₀' + A`. -/
theorem spinning_eta_zeta_form {η ζ : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ) (hpde : SpinningSymmetryPDEs η ζ G) :
    let ζ₀ := fun t ↦ ζ (0, t); let A := fun t ↦ η (0, t)
    ContDiff ℝ 3 ζ₀ ∧ ContDiff ℝ 2 A ∧ (∀ x t, ζ (x, t) = ζ₀ t) ∧
      (∀ x t, η (x, t) = (3 / 2 : ℝ) * x * deriv ζ₀ t + A t) := by
  intro ζ₀ A; have h1 := ((spinningSymmetryPDEs_iff η ζ G).mp hpde).1
  have hζ_eq (x t : ℝ) : ζ (x, t) = ζ₀ t := eq_of_partialFst_eq_zero isOpen_univ convex_univ
    isOpen_univ (hζ.contDiffOn.of_le one_le_two)
    (fun p _ ↦ by linarith [h1 p.1 0 p.2, h1 p.1 1 p.2]) (mem_univ x) (mem_univ 0) (mem_univ t)
  have hη_eq (x t : ℝ) : η (x, t) = (3 / 2 : ℝ) * x * deriv ζ₀ t + A t := by
    linarith [const_of_hd0 (f := fun u ↦ η (u, t) - (3 / 2 : ℝ) * u * deriv ζ₀ t) (fun q ↦
      ((hη.contDiffOn.differentiableAt_fst isOpen_univ one_le_two (mem_univ
        (q, t))).hasDerivAt.fun_sub (((hasDerivAt_id' q).const_mul _).mul_const
        _)).congr_deriv (by rw [← partialFst_def]; have ha := h1 q 0 t; rw [partialSnd_def,
          show (fun s ↦ ζ (q, s)) = ζ₀ from funext (hζ_eq q)] at ha; linarith)) x 0]
  have hA_cd2 : ContDiff ℝ 2 A := hη.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨cd_add (k := 1) (m := 2) ((hζ.comp (contDiff_const.prodMk contDiff_id)).of_le
      one_le_two) ?_, hA_cd2, hζ_eq, hη_eq⟩
  rw [iteratedDeriv_one, show deriv ζ₀ = fun t ↦ (2 / 3 : ℝ) * (η (1, t) - A t) from
    funext fun t ↦ by linarith [hη_eq 1 t]]
  exact contDiff_const.mul ((hη.comp (contDiff_const.prodMk contDiff_id)).sub hA_cd2)
private lemma G_eq_quad_of_gPartV {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2)) {a b : ℝ → ℝ → ℝ}
    (hGv : ∀ x v t, gPartV G x v t = 2 * v * a x t + b x t) (x v t : ℝ) :
    G x v t = v ^ 2 * a x t + v * b x t + G x 0 t := by
  linarith [const_of_hd0 (f := fun u ↦ G x u t - (u ^ 2 * a x t + u * b x t)) (fun w ↦
    ((show HasDerivAt (fun u ↦ G x u t) (gPartV G x w t) w from by rw [gPartV_def]; exact
      ((hG.comp ((contDiff_const (c := x)).prodMk (contDiff_id.prodMk (contDiff_const
        (c := t))))).differentiable one_ne_zero w).hasDerivAt).fun_sub
      (((hasDerivAt_pow 2 w).mul_const (a x t)).fun_add ((hasDerivAt_id' w).mul_const
        (b x t)))).congr_deriv (by rw [hGv x w t]; ring)) v 0]
/-- Gauge partial derivatives and reduced ODE system for `(ζ₀, A)`. -/
theorem spinning_gauge_partials_and_odes {η ζ : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ)
    (hG : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2))
    (hpde : SpinningSymmetryPDEs η ζ G) :
    let ζ₀ := fun t ↦ ζ (0, t); let A := fun t ↦ η (0, t)
    ContDiff ℝ 5 ζ₀ ∧ ContDiff ℝ 4 A ∧ (∀ x v t, gPartX G x v t = -2 * v * deriv ζ₀ t -
      (3 / 2 : ℝ) * x * iteratedDeriv 2 ζ₀ t - deriv A t - (7 / 2 : ℝ) * v *
      iteratedDeriv 3 ζ₀ t - (3 / 2 : ℝ) * x * iteratedDeriv 4 ζ₀ t - iteratedDeriv 3 A t) ∧
      (∀ x v t, gPartV G x v t = 2 * v * iteratedDeriv 2 ζ₀ t + (3 / 2 : ℝ) * x *
        iteratedDeriv 3 ζ₀ t + iteratedDeriv 2 A t) ∧ (∀ x v t, gPartT G x v t = v ^ 2 *
        deriv ζ₀ t + (7 / 2 : ℝ) * v ^ 2 * iteratedDeriv 3 ζ₀ t + (3 / 2 : ℝ) * x * v *
        iteratedDeriv 4 ζ₀ t + v * iteratedDeriv 3 A t) ∧
      (∀ t, 2 * deriv ζ₀ t + 5 * iteratedDeriv 3 ζ₀ t = 0) ∧ (∀ t, 2 * iteratedDeriv 2 ζ₀ t +
        5 * iteratedDeriv 4 ζ₀ t = 0) ∧ (∀ t, iteratedDeriv 3 ζ₀ t + iteratedDeriv 5 ζ₀ t = 0)
      ∧ (∀ t, iteratedDeriv 2 A t + iteratedDeriv 4 A t = 0) := by
  intro ζ₀ A
  obtain ⟨hζ_cd3, hA_cd2, hζ_eq, hη_eq⟩ := spinning_eta_zeta_form hη hζ hpde
  obtain ⟨_, h2, h3⟩ := (spinningSymmetryPDEs_iff η ζ G).mp hpde
  obtain ⟨hη_fst, hη_snd, hη_ff, hη_sf, hη_ss⟩ := partials_affine_3half hζ_cd3 hA_cd2 hη_eq
  have hζ_p : ζ = fun p ↦ ζ₀ p.2 := funext fun ⟨x, t⟩ ↦ hζ_eq x t
  have hGv_eq (x v t : ℝ) : gPartV G x v t = 2 * v * iteratedDeriv 2 ζ₀ t + ((3 / 2 : ℝ) * x *
      iteratedDeriv 3 ζ₀ t + iteratedDeriv 2 A t) := by
    rw [h2 x v t, hη_ff, hη_sf, hη_ss, hζ_p]; simp only [partialFst_def, partialSnd_def,
      deriv_const]; rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; ring
  have hG_poly := G_eq_quad_of_gPartV (hG.of_le one_le_two) hGv_eq
  have hζ_cd4 : ContDiff ℝ 4 ζ₀ := cd_add (k := 2) (m := 2) (hζ_cd3.of_le (by norm_num)) (by
    rw [show iteratedDeriv 2 ζ₀ = fun t ↦ (G 0 1 t + G 0 (-1) t - 2 * G 0 0 t) / 2 from
      funext fun t ↦ by linarith [hG_poly 0 1 t, hG_poly 0 (-1) t]]; fun_prop)
  have hA_cd4 : ContDiff ℝ 4 A := cd_add (k := 2) (m := 2) hA_cd2 (by
    rw [show iteratedDeriv 2 A = fun t ↦ (G 0 1 t - G 0 (-1) t) / 2 from
      funext fun t ↦ by linarith [hG_poly 0 1 t, hG_poly 0 (-1) t]]; fun_prop)
  let C : ℝ × ℝ → ℝ := fun p ↦ G p.1 0 p.2; have hC_cd2 : ContDiff ℝ 2 C := by fun_prop
  have hGx_eq (x v t : ℝ) : gPartX G x v t = (3 / 2 : ℝ) * v * iteratedDeriv 3 ζ₀ t +
      partialFst C (x, t) := by
    rw [gPartX_def, show (fun q ↦ G q v t) = fun q ↦ (v ^ 2 * iteratedDeriv 2 ζ₀ t + v *
        iteratedDeriv 2 A t) + ((3 / 2 : ℝ) * v * iteratedDeriv 3 ζ₀ t) * q + C (q, t) from
      funext fun q ↦ by linarith [hG_poly q v t], deriv_fun_add (by fun_prop)
        (hC_cd2.contDiffOn.differentiableAt_fst isOpen_univ one_le_two (mem_univ (x, t))),
      deriv_const_add]; simp [partialFst_def]
  have hGt_eq (x v t : ℝ) : gPartT G x v t = v ^ 2 * iteratedDeriv 3 ζ₀ t + v * ((3 / 2 : ℝ) *
      x * iteratedDeriv 4 ζ₀ t + iteratedDeriv 3 A t) + partialSnd C (x, t) := by
    rw [gPartT_def, show (fun s ↦ G x v s) = fun s ↦ v ^ 2 * iteratedDeriv 2 ζ₀ s + v *
        ((3 / 2 : ℝ) * x * iteratedDeriv 3 ζ₀ s + iteratedDeriv 2 A s) + C (x, s) from
      funext fun s ↦ hG_poly x v s]
    exact (((((hd_it 2 (hζ_cd4.of_le (by norm_num)) t).const_mul _).fun_add ((((hd_it 3 hζ_cd4
      t).const_mul _).fun_add (hd_it 2 (hA_cd4.of_le (by norm_num)) t)).const_mul _)).fun_add
      (hC_cd2.contDiffOn.differentiableAt_snd isOpen_univ one_le_two
        (mem_univ (x, t))).hasDerivAt).congr_deriv (by rw [← partialSnd_def])).deriv
  have hcomb (x v t : ℝ) : v ^ 2 * ((5 / 2 : ℝ) * iteratedDeriv 3 ζ₀ t + deriv ζ₀ t) + v *
      (partialFst C (x, t) + (3 / 2 : ℝ) * x * (iteratedDeriv 2 ζ₀ t + iteratedDeriv 4 ζ₀ t) +
      (deriv A t + iteratedDeriv 3 A t)) + partialSnd C (x, t) = 0 := by
    have h := h3 x v t; rw [hGx_eq, hGt_eq, hζ_p, partialFst_comp_snd, partialSnd_comp_snd,
      hη_fst, hη_snd] at h; linear_combination h
  have hCsnd (x t) : partialSnd C (x, t) = 0 := by simpa using hcomb x 0 t
  have hode1 (t) : 2 * deriv ζ₀ t + 5 * iteratedDeriv 3 ζ₀ t = 0 := by
    linarith [hcomb 0 1 t, hcomb 0 (-1) t, hCsnd 0 t]
  have hCx (x t) : partialFst C (x, t) = -(3 / 2 : ℝ) * x * (iteratedDeriv 2 ζ₀ t +
      iteratedDeriv 4 ζ₀ t) - (deriv A t + iteratedDeriv 3 A t) := by
    linarith [hcomb x 1 t, hcomb x (-1) t, hCsnd x t]
  have hζ3 : iteratedDeriv 3 ζ₀ = (-(2 / 5 : ℝ) * deriv ζ₀ ·) :=
    funext fun t ↦ by linarith [hode1 t]
  have hζ_cd5 : ContDiff ℝ 5 ζ₀ := cd_add (k := 3) (m := 2) (hζ_cd4.of_le (by norm_num)) (by
    rw [hζ3]; exact contDiff_const.mul ((contDiff_succ_iff_deriv (n := 2)).mp hζ_cd3).2.2)
  have hode2 (t) : 2 * iteratedDeriv 2 ζ₀ t + 5 * iteratedDeriv 4 ζ₀ t = 0 := by
    rw [iteratedDeriv_succ (n := 3), hζ3, deriv_const_mul_field, ← iteratedDeriv_one,
      ← iteratedDeriv_succ']; ring
  have hdiff_Cx (x t) : -(3 / 2 : ℝ) * x * (iteratedDeriv 3 ζ₀ t + iteratedDeriv 5 ζ₀ t) -
      (iteratedDeriv 2 A t + iteratedDeriv 4 A t) = 0 := by
    have h0 : partialSnd (partialFst C) (x, t) = 0 := by
      rw [← partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ hC_cd2.contDiffOn
        (mem_univ _), partialFst_def]; simp [funext (hCsnd · t)]
    rw [partialSnd_def, show (fun s ↦ partialFst C (x, s)) = _ from funext (hCx x)] at h0
    rwa [((((hd_it 2 (hζ_cd5.of_le (by norm_num)) t).fun_add (hd_it 4 hζ_cd5 t)).const_mul
      _).fun_sub ((hd_d1_at (hA_cd4.contDiffAt.of_le (by norm_num))).fun_add
        (hd_it 3 hA_cd4 t))).deriv] at h0
  have hode4 (t) : iteratedDeriv 2 A t + iteratedDeriv 4 A t = 0 := by linarith [hdiff_Cx 0 t]
  refine ⟨hζ_cd5, hA_cd4, fun x v t ↦ by
      rw [hGx_eq x v t, hCx x t]; linear_combination v * hode1 t,
    fun x v t ↦ by rw [hGv_eq x v t]; ring, fun x v t ↦ by
      rw [hGt_eq x v t, hCsnd x t]; linear_combination -(v ^ 2 / 2) * hode1 t,
    hode1, hode2, fun t ↦ by linarith [hdiff_Cx 1 t, hode4 t], hode4⟩
/-- Complete 5-parameter solution of the spinning particle symmetry PDEs. -/
theorem spinning_solve_PDEs {η ζ : ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hη : ContDiff ℝ 2 η) (hζ : ContDiff ℝ 2 ζ)
    (hG : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2))
    (hpde : SpinningSymmetryPDEs η ζ G) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, (∀ x t : ℝ, ζ (x, t) = c₁) ∧
      (∀ x t : ℝ, η (x, t) = c₂ * Real.sin t + c₃ * Real.cos t + c₄ * t + c₅) ∧
      (∀ x v t : ℝ, G x v t = -c₂ * v * Real.sin t - c₃ * v * Real.cos t - c₄ * x + c₀) := by
  obtain ⟨_, _, hζ_eq, hη_eq⟩ := spinning_eta_zeta_form hη hζ hpde
  obtain ⟨hζ_cd5, hA_cd4, hGx, hGv, hGt, hode1, hode2, hode3, hode4⟩ :=
    spinning_gauge_partials_and_odes hη hζ hG hpde
  set ζ₀ := fun t ↦ ζ (0, t); set A := fun t ↦ η (0, t)
  have hdζ₀ (t : ℝ) : deriv ζ₀ t = 0 := by
    have h5 : iteratedDeriv 5 ζ₀ t = -(2 / 5 : ℝ) * iteratedDeriv 3 ζ₀ t := by
      rw [iteratedDeriv_succ, show iteratedDeriv 4 ζ₀ = (-(2 / 5 : ℝ) * iteratedDeriv 2 ζ₀ ·)
        from funext fun s ↦ by linarith [hode2 s], deriv_const_mul_field, ← iteratedDeriv_succ]
    linarith [hode1 t, hode3 t]
  have hζ_const (t : ℝ) : ζ₀ t = ζ₀ 0 := const_of_hd0 (fun s ↦ by
    have hd := (hζ_cd5.differentiable (by norm_num) s).hasDerivAt; rwa [hdζ₀ s] at hd) t 0
  have hζk (k : ℕ) : iteratedDeriv (k + 1) ζ₀ = 0 := by
    ext t; simp [iteratedDeriv_succ', funext hdζ₀]
  obtain ⟨c₂, c₃, c₄, c₅, hA_form⟩ := (solve_fourthOrderOscillator A).mp
    ((ODE.isConstCoeffSol_iff 4 spinningODECoeffs A).mpr
      ⟨hA_cd4, fun t ↦ by rw [constCoeffDiffOp_spinningODECoeffs]; exact hode4 t⟩)
  obtain ⟨hdA1, hdA2, hdA3, _⟩ := osc_iteratedDeriv c₂ c₃ c₄ c₅
  have hA_fun : A = fun t ↦ c₂ * Real.sin t + c₃ * Real.cos t + c₄ * t + c₅ := funext hA_form
  have hG_v0 (x v t : ℝ) : G x v t = -c₂ * v * Real.sin t - c₃ * v * Real.cos t + G x 0 t := by
    linarith [G_eq_quad_of_gPartV (hG.of_le one_le_two) (a := fun _ _ ↦ 0)
      (b := fun _ t ↦ -c₂ * Real.sin t - c₃ * Real.cos t) (fun x w t ↦ by
        have h := hGv x w t; simp [hζk, hA_fun, hdA2] at h ⊢; linarith) x v t]
  have hC : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ G p.1 0 p.2) :=
    (hG.of_le one_le_two).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hCx (x t : ℝ) : G x 0 t + c₄ * x = G 0 0 t := (const_of_hd0 (f := fun u ↦ G u 0 t + c₄ * u)
    (fun q ↦ ((hC.contDiffOn.differentiableAt_fst isOpen_univ le_rfl (mem_univ (q, t))
      ).hasDerivAt.fun_add ((hasDerivAt_id' q).const_mul c₄)).congr_deriv (by
        have hx := hGx q 0 t; simp only [hζk, hdζ₀, hA_fun, hdA1, hdA3] at hx
        rw [← gPartX_def]; simp only [Pi.zero_apply] at hx; linarith)) x 0).trans (by ring)
  have hCt (t : ℝ) : G 0 0 t = G 0 0 0 := const_of_hd0 (fun s ↦
    (hC.contDiffOn.differentiableAt_snd isOpen_univ le_rfl (mem_univ (0, s))
      ).hasDerivAt.congr_deriv (by rw [← gPartT_def]; simp [hGt 0 0 s])) t 0
  refine ⟨G 0 0 0, ζ₀ 0, c₂, c₃, c₄, c₅, fun x t ↦ by rw [hζ_eq x t, hζ_const t],
    fun x t ↦ by rw [hη_eq x t, hdζ₀ t, hA_form t]; ring,
    fun x v t ↦ by linarith [hG_v0 x v t, hCx x t, hCt t]⟩

/-! ### 4. Conserved Integrals `I₁ .. I₅` via `conservedCharge2` -/
/-- First conserved integral `I₁ = x''² - 2 x' x''' - x'²`. -/
noncomputable def spinningIntegral1 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 x t ^ 2 - 2 * deriv x t * iteratedDeriv 3 x t - deriv x t ^ 2
/-- Definitional unfolding of `spinningIntegral1`. -/
theorem spinningIntegral1_def (x : ℝ → ℝ) (t : ℝ) : spinningIntegral1 x t =
    iteratedDeriv 2 x t ^ 2 - 2 * deriv x t * iteratedDeriv 3 x t - deriv x t ^ 2 := (rfl)
/-- Second conserved integral `I₂ = x'' cos t - x''' sin t`. -/
noncomputable def spinningIntegral2 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 x t * Real.cos t - iteratedDeriv 3 x t * Real.sin t
/-- Definitional unfolding of `spinningIntegral2`. -/
theorem spinningIntegral2_def (x : ℝ → ℝ) (t : ℝ) : spinningIntegral2 x t =
    iteratedDeriv 2 x t * Real.cos t - iteratedDeriv 3 x t * Real.sin t := (rfl)
/-- Third conserved integral `I₃ = x'' sin t + x''' cos t`. -/
noncomputable def spinningIntegral3 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 x t * Real.sin t + iteratedDeriv 3 x t * Real.cos t
/-- Definitional unfolding of `spinningIntegral3`. -/
theorem spinningIntegral3_def (x : ℝ → ℝ) (t : ℝ) : spinningIntegral3 x t =
    iteratedDeriv 2 x t * Real.sin t + iteratedDeriv 3 x t * Real.cos t := (rfl)
/-- Fourth conserved integral `I₄ = x + x'' - t(x' + x''')`. -/
noncomputable def spinningIntegral4 (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t + iteratedDeriv 2 x t - t * (deriv x t + iteratedDeriv 3 x t)
/-- Definitional unfolding of `spinningIntegral4`. -/
theorem spinningIntegral4_def (x : ℝ → ℝ) (t : ℝ) : spinningIntegral4 x t =
    x t + iteratedDeriv 2 x t - t * (deriv x t + iteratedDeriv 3 x t) := (rfl)
/-- Fifth conserved integral `I₅ = x' + x'''`. -/
noncomputable def spinningIntegral5 (x : ℝ → ℝ) (t : ℝ) : ℝ := deriv x t + iteratedDeriv 3 x t
/-- Definitional unfolding of `spinningIntegral5`. -/
theorem spinningIntegral5_def (x : ℝ → ℝ) (t : ℝ) :
    spinningIntegral5 x t = deriv x t + iteratedDeriv 3 x t := (rfl)
/-- The 5-parameter symmetry family satisfies `VariationalSymmetryCond2`. -/
theorem spinning_general_variationalSymmetryCond2 (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (I : Set ℝ)
    {x : ℝ → ℝ} (hx : ∀ t ∈ I, ContDiffAt ℝ 2 x t) : VariationalSymmetryCond2
      spinningLagrangian1D (eta1D fun p ↦ c₂ * Real.sin p.2 + c₃ * Real.cos p.2 + c₄ * p.2 +
        c₅) (zeta1D fun _ ↦ c₁) (gauge1D fun x v t ↦ -c₂ * v * Real.sin t -
        c₃ * v * Real.cos t - c₄ * x + c₀) I (curve1D x) := by
  rw [variationalSymmetryCond2_iff]; intro t ht
  obtain ⟨hd1, hd2, _, _⟩ := osc_iteratedDeriv c₂ c₃ c₄ c₅
  have hG_d := (((((hd_d1_at (hx t ht)).const_mul (-c₂)).fun_mul (Real.hasDerivAt_sin t)).fun_sub
    (((hd_d1_at (hx t ht)).const_mul c₃).fun_mul (Real.hasDerivAt_cos t))).fun_sub
    (((hx t ht).differentiableAt (by norm_num)).hasDerivAt.const_mul c₄)).add_const c₀
  rw [variationalSymmetryLHS2_def, Fin.sum_univ_one, jetPartial_spinningLagrangian1D_zero,
    jetPartial_spinningLagrangian1D_one, jetPartial_spinningLagrangian1D_two,
    timePartial_spinningLagrangian1D, spinningLagrangian1D_apply]
  simp only [eta1D_apply, zeta1D_apply, gauge1D_apply, jetTrunc_apply, jetVec_apply,
    curve1D_apply, Fin.val_castSucc, Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero,
    iteratedDeriv_one, deriv_const, iteratedDeriv_const, two_ne_zero, ↓reduceIte, hd1, hd2,
    hG_d.deriv]; ring
/-- Evaluation of `conservedCharge2` for the 5-parameter symmetry. -/
theorem conservedCharge2_spinning1D (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) : conservedCharge2 spinningLagrangian1D
      (eta1D fun p ↦ c₂ * Real.sin p.2 + c₃ * Real.cos p.2 + c₄ * p.2 + c₅)
      (zeta1D fun _ ↦ c₁) (gauge1D fun x v t ↦ -c₂ * v * Real.sin t - c₃ * v * Real.cos t -
        c₄ * x + c₀) (curve1D x) t = c₁ * (-spinningIntegral1 x t / 2) +
      c₂ * spinningIntegral2 x t - c₃ * spinningIntegral3 x t + c₄ * spinningIntegral4 x t -
      c₅ * spinningIntegral5 x t - c₀ := by
  rw [conservedCharge2_def, Fin.sum_univ_one, jetPartial_spinningLagrangian1D_one,
    jetPartial_spinningLagrangian1D_two, spinningLagrangian1D_apply]
  have hevo : (fun s ↦ evoChar (eta1D fun p ↦ c₂ * Real.sin p.2 + c₃ * Real.cos p.2 + c₄ * p.2
      + c₅) (zeta1D fun _ ↦ c₁) (curve1D x) s 0) = fun s ↦ c₂ * Real.sin s + c₃ * Real.cos s
      + c₄ * s + c₅ - c₁ * deriv x s := funext fun s ↦ by rw [evoChar_def]; simp; ring
  rw [hevo, congrFun hevo t, ((hd_osc c₂ c₃ c₄ c₅ t).fun_sub ((hd_d1_at hx).const_mul c₁)).deriv,
    show (fun s ↦ jetPartial spinningLagrangian1D 2 0 (jetVec 2 (curve1D x) s) s) =
      iteratedDeriv 2 x from funext fun s ↦ by simp [jetVec_apply], ← iteratedDeriv_succ]
  simp only [curve1D_apply, jetVec_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    iteratedDeriv_zero, iteratedDeriv_one, zeta1D_apply, gauge1D_apply, jetTrunc_apply,
    Fin.val_castSucc, spinningIntegral1_def, spinningIntegral2_def, spinningIntegral3_def,
    spinningIntegral4_def, spinningIntegral5_def]; ring
private lemma spinning_charge_const (c₁ c₂ c₃ c₄ c₅ : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {x : ℝ → ℝ} (hEL : IsEulerLagrange2On spinningLagrangian1D I
      (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    let Q := fun t ↦ c₁ * (-spinningIntegral1 x t / 2) + c₂ * spinningIntegral2 x t -
      c₃ * spinningIntegral3 x t + c₄ * spinningIntegral4 x t - c₅ * spinningIntegral5 x t
    Q t₁ = Q t₂ := by
  have hx4 := ((isEulerLagrange2On_spinningLagrangian1D_iff I x).mp hEL).1
  have hc := conservedCharge2_const hI hIc hEL (spinning_general_variationalSymmetryCond2 0 c₁
      c₂ c₃ c₄ c₅ I fun t ht ↦ (hx4 t ht).of_le (by norm_num))
    (fun _ _ ↦ contDiff_spinningLagrangian1D.contDiffAt.of_le le_top)
    (fun _ _ ↦ (contDiff_pi.2 fun _ ↦ by
      simp only [Function.uncurry_def, eta1D_apply]; fun_prop).contDiffAt)
    (fun _ _ ↦ contDiff_const.contDiffAt) (fun _ _ ↦ (by
      simp only [Function.uncurry_def, gauge1D_apply]; fun_prop : ContDiff ℝ 1 _).contDiffAt)
    ht₁ ht₂
  rw [conservedCharge2_spinning1D 0 c₁ c₂ c₃ c₄ c₅ ((hx4 t₁ ht₁).of_le (by norm_num)),
    conservedCharge2_spinning1D 0 c₁ c₂ c₃ c₄ c₅ ((hx4 t₂ ht₂).of_le (by norm_num))] at hc
  dsimp; linarith
/-- Conservation of `I₁` (`Γ₁ = ∂/∂t`) along 1D Euler–Lagrange solutions. -/
theorem spinningIntegral1_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On spinningLagrangian1D I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : spinningIntegral1 x t₁ = spinningIntegral1 x t₂ :=
  by linarith [spinning_charge_const (-2) 0 0 0 0 hI hIc hEL ht₁ ht₂]
/-- Conservation of `I₂` (`Γ₂ = sin t ∂/∂x`) along 1D Euler–Lagrange solutions. -/
theorem spinningIntegral2_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On spinningLagrangian1D I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : spinningIntegral2 x t₁ = spinningIntegral2 x t₂ :=
  by linarith [spinning_charge_const 0 1 0 0 0 hI hIc hEL ht₁ ht₂]
/-- Conservation of `I₃` (`Γ₃ = cos t ∂/∂x`) along 1D Euler–Lagrange solutions. -/
theorem spinningIntegral3_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On spinningLagrangian1D I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : spinningIntegral3 x t₁ = spinningIntegral3 x t₂ :=
  by linarith [spinning_charge_const 0 0 (-1) 0 0 hI hIc hEL ht₁ ht₂]
/-- Conservation of `I₄` (`Γ₄ = t ∂/∂x`) along 1D Euler–Lagrange solutions. -/
theorem spinningIntegral4_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On spinningLagrangian1D I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : spinningIntegral4 x t₁ = spinningIntegral4 x t₂ :=
  by linarith [spinning_charge_const 0 0 0 1 0 hI hIc hEL ht₁ ht₂]
/-- Conservation of `I₅` (`Γ₅ = ∂/∂x`) along 1D Euler–Lagrange solutions. -/
theorem spinningIntegral5_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x : ℝ → ℝ}
    (hEL : IsEulerLagrange2On spinningLagrangian1D I (curve1D x)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : spinningIntegral5 x t₁ = spinningIntegral5 x t₂ :=
  by linarith [spinning_charge_const 0 0 0 0 (-1) hI hIc hEL ht₁ ht₂]

/-! ### 5. 2D Spinning Particle and Angular Momentum `I₆` -/
/-- 2D spinning particle Lagrangian `L = (x''² - x'² + y''² - y'²) / 2`. -/
noncomputable def spinningLagrangian2D (J : Fin 3 → Fin 2 → ℝ) (_ : ℝ) : ℝ :=
  (J 2 0 ^ 2 - J 1 0 ^ 2 + J 2 1 ^ 2 - J 1 1 ^ 2) / 2
/-- Definitional unfolding of `spinningLagrangian2D`. -/
theorem spinningLagrangian2D_def : spinningLagrangian2D = fun (J : Fin 3 → Fin 2 → ℝ) (_ : ℝ) ↦
    (J 2 0 ^ 2 - J 1 0 ^ 2 + J 2 1 ^ 2 - J 1 1 ^ 2) / 2 := (rfl)
/-- Pointwise evaluation of `spinningLagrangian2D`. -/
@[simp] theorem spinningLagrangian2D_apply (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) :
    spinningLagrangian2D J t = (J 2 0 ^ 2 - J 1 0 ^ 2 + J 2 1 ^ 2 - J 1 1 ^ 2) / 2 := (rfl)
/-- Smoothness of `Function.uncurry spinningLagrangian2D`. -/
theorem contDiff_spinningLagrangian2D : ContDiff ℝ ⊤ (Function.uncurry spinningLagrangian2D) := by
  simp only [Function.uncurry_def, spinningLagrangian2D_def]; fun_prop
/-- Position jet partial of `spinningLagrangian2D` vanishes. -/
@[simp] theorem jetPartial_spinningLagrangian2D_zero (i : Fin 2)
    (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) : jetPartial spinningLagrangian2D 0 i J t = 0 :=
  by rw [jetPartial_def, spinningLagrangian2D_def]; fin_cases i <;> simp [patchJet_apply]
/-- Velocity jet partial of `spinningLagrangian2D`. -/
@[simp] theorem jetPartial_spinningLagrangian2D_one (i : Fin 2)
    (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) : jetPartial spinningLagrangian2D 1 i J t = -J 1 i :=
  by rw [jetPartial_def, spinningLagrangian2D_def]; fin_cases i <;> simp [patchJet_apply] <;> ring
/-- Acceleration jet partial of `spinningLagrangian2D`. -/
@[simp] theorem jetPartial_spinningLagrangian2D_two (i : Fin 2)
    (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) : jetPartial spinningLagrangian2D 2 i J t = J 2 i :=
  by rw [jetPartial_def, spinningLagrangian2D_def]; fin_cases i <;> simp [patchJet_apply]
/-- Time partial of `spinningLagrangian2D` vanishes. -/
@[simp] theorem timePartial_spinningLagrangian2D (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) :
    timePartial spinningLagrangian2D J t = 0 :=
  by rw [timePartial_def, spinningLagrangian2D_def]; simp
/-- Characterization of `IsEulerLagrange2On spinningLagrangian2D I (curve2D x y)`. -/
theorem isEulerLagrange2On_spinningLagrangian2D_iff (I : Set ℝ) (x y : ℝ → ℝ) :
    IsEulerLagrange2On spinningLagrangian2D I (curve2D x y) ↔ (∀ t ∈ I, ContDiffAt ℝ 4 x t ∧
      ContDiffAt ℝ 4 y t) ∧ ∀ t ∈ I, iteratedDeriv 4 x t + iteratedDeriv 2 x t = 0 ∧
      iteratedDeriv 4 y t + iteratedDeriv 2 y t = 0 := by
  rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
  refine and_congr (forall₂_congr fun t _ ↦ ⟨fun h ↦ ?_, fun h ↦ contDiffAt_curve2D h.1 h.2⟩)
    (forall₂_congr fun t _ ↦ ?_)
  · rw [show x = fun s ↦ curve2D x y s 0 from funext fun s ↦ (curve2D_apply_zero x y s).symm,
      show y = fun s ↦ curve2D x y s 1 from funext fun s ↦ (curve2D_apply_one x y s).symm]
    exact ⟨cd4_proj (by simpa using h) 0, cd4_proj (by simpa using h) 1⟩
  · have hz (i : Fin 2) {f : ℝ → ℝ} (hf : ∀ s, curve2D x y s i = f s) := el2_osc_coord
      (jetPartial_spinningLagrangian2D_zero i) (jetPartial_spinningLagrangian2D_one i)
      (jetPartial_spinningLagrangian2D_two i) hf t
    rw [Fin.forall_fin_two, ← eulerLagrange2_eq_high, ← eulerLagrange2_eq_high,
      hz 0 (curve2D_apply_zero x y), hz 1 (curve2D_apply_one x y)]
/-- Rotational symmetry generator `Γ₆ = x ∂/∂y - y ∂/∂x` in 2D. -/
def spinningRotEta (q : Fin 2 → ℝ) (_ : ℝ) : Fin 2 → ℝ := ![-q 1, q 0]
/-- Definitional unfolding of `spinningRotEta`. -/
theorem spinningRotEta_def : spinningRotEta = fun (q : Fin 2 → ℝ) (_ : ℝ) ↦ ![-q 1, q 0] := (rfl)
/-- Zero-th component evaluation of `spinningRotEta`. -/
@[simp] theorem spinningRotEta_apply_zero (q) (t : ℝ) : spinningRotEta q t 0 = -q 1 := (rfl)
/-- First component evaluation of `spinningRotEta`. -/
@[simp] theorem spinningRotEta_apply_one (q) (t : ℝ) : spinningRotEta q t 1 = q 0 := (rfl)
/-- `spinningRotEta` is a variational symmetry of `spinningLagrangian2D` with `ζ = 0, G = 0`. -/
theorem spinningRot_variationalSymmetryCond2 (I : Set ℝ) (x y : ℝ → ℝ) :
    VariationalSymmetryCond2 spinningLagrangian2D spinningRotEta (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      I (curve2D x y) := by
  rw [variationalSymmetryCond2_iff]; intro t _; rw [variationalSymmetryLHS2_def, Fin.sum_univ_two]
  simp only [jetPartial_spinningLagrangian2D_zero, jetPartial_spinningLagrangian2D_one,
    jetPartial_spinningLagrangian2D_two, timePartial_spinningLagrangian2D, zero_mul, add_zero,
    spinningRotEta_apply_zero, spinningRotEta_apply_one, curve2D_apply_zero, curve2D_apply_one,
    deriv.fun_neg, iteratedDeriv_fun_neg, deriv_const, iteratedDeriv_const, two_ne_zero,
    ↓reduceIte, jetVec_apply, Fin.val_one, Fin.val_two, iteratedDeriv_one]; ring
/-- Sixth conserved integral `I₆ = y(x' + x''') - x(y' + y''') + y'' x' - x'' y'`. -/
noncomputable def spinningIntegral6 (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y t * (deriv x t + iteratedDeriv 3 x t) - x t * (deriv y t + iteratedDeriv 3 y t) +
    iteratedDeriv 2 y t * deriv x t - iteratedDeriv 2 x t * deriv y t
/-- Definitional unfolding of `spinningIntegral6`. -/
theorem spinningIntegral6_def (x y : ℝ → ℝ) (t : ℝ) : spinningIntegral6 x y t =
    y t * (deriv x t + iteratedDeriv 3 x t) - x t * (deriv y t + iteratedDeriv 3 y t) +
      iteratedDeriv 2 y t * deriv x t - iteratedDeriv 2 x t * deriv y t := (rfl)
/-- Evaluation of `conservedCharge2` for the 2D rotational symmetry equals `I₆`. -/
theorem conservedCharge2_spinning2D_rot {x y : ℝ → ℝ} {t : ℝ} :
    conservedCharge2 spinningLagrangian2D spinningRotEta (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (curve2D x y) t = spinningIntegral6 x y t := by
  rw [conservedCharge2_def, Fin.sum_univ_two]; simp only [jetPartial_spinningLagrangian2D_one,
    jetPartial_spinningLagrangian2D_two, zero_mul, zero_add, sub_zero, evoChar_def,
    spinningRotEta_apply_zero, spinningRotEta_apply_one, curve2D_apply_zero,
    curve2D_apply_one, mul_zero, deriv.fun_neg, jetVec_apply, Fin.val_one, Fin.val_two,
    iteratedDeriv_one, ← iteratedDeriv_succ, spinningIntegral6_def]; ring
/-- Conservation of the 2D angular momentum integral `I₆` along 2D Euler–Lagrange solutions. -/
theorem spinningIntegral6_const {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I) {x y : ℝ → ℝ}
    (hEL : IsEulerLagrange2On spinningLagrangian2D I (curve2D x y)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : spinningIntegral6 x y t₁ = spinningIntegral6 x y t₂ := by
  rw [← conservedCharge2_spinning2D_rot, ← conservedCharge2_spinning2D_rot]
  have hη : ContDiff ℝ 2 (Function.uncurry fun q s ↦ spinningRotEta q s) := contDiff_pi.2 fun i ↦
    by fin_cases i <;> [exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
      contDiff_fst).neg; exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst]
  exact conservedCharge2_const hI hIc hEL (spinningRot_variationalSymmetryCond2 I x y)
    (fun _ _ ↦ contDiff_spinningLagrangian2D.contDiffAt.of_le le_top) (fun _ _ ↦ hη.contDiffAt)
    (fun _ _ ↦ contDiff_const.contDiffAt) (fun _ _ ↦ contDiff_const.contDiffAt) ht₁ ht₂

/-- Joint non-vacuity witness on `x(t) = 2 sin t + cos t + t + 1` and `y(t) = 1`. -/
theorem spinning_nonvacuity_witness :
    let x : ℝ → ℝ := fun t ↦ 2 * Real.sin t + Real.cos t + t + 1; let y : ℝ → ℝ := fun _ ↦ 1
    IsEulerLagrange2On spinningLagrangian1D Set.univ (curve1D x) ∧ IsEulerLagrange2On
      spinningLagrangian2D Set.univ (curve2D x y) ∧ VariationalSymmetryCond2 spinningLagrangian1D
        (eta1D fun p ↦ Real.sin p.2 + Real.cos p.2 + p.2 + 1) (zeta1D fun _ ↦ 1)
        (gauge1D fun q v t ↦ -v * Real.sin t - v * Real.cos t - q + 1) Set.univ (curve1D x) ∧
      VariationalSymmetryCond2 spinningLagrangian2D spinningRotEta (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        Set.univ (curve2D x y) ∧ ∀ t : ℝ, spinningIntegral1 x t ≠ 0 ∧ spinningIntegral2 x t ≠ 0 ∧
        spinningIntegral3 x t ≠ 0 ∧ spinningIntegral4 x t ≠ 0 ∧ spinningIntegral5 x t ≠ 0 ∧
        spinningIntegral6 x y t ≠ 0 := by
  intro x y
  have hx : x = fun t ↦ 2 * Real.sin t + 1 * Real.cos t + 1 * t + 1 := funext fun _ ↦ by ring
  obtain ⟨hd1, hd2, hd3, hd4⟩ := osc_iteratedDeriv 2 1 1 1; rw [← hx] at hd1 hd2 hd3 hd4
  have hy (k : ℕ) (t : ℝ) : iteratedDeriv (k + 1) y t = 0 := by simp [y, iteratedDeriv_const]
  have hsym := spinning_general_variationalSymmetryCond2 1 1 1 1 1 1 Set.univ (x := x)
    fun t _ ↦ by dsimp [x]; fun_prop
  simp only [one_mul, neg_one_mul] at hsym
  refine ⟨(isEulerLagrange2On_spinningLagrangian1D_iff _ _).mpr ⟨fun t _ ↦ by dsimp [x]; fun_prop,
      fun t _ ↦ by rw [hd4, hd2]; ring⟩,
    (isEulerLagrange2On_spinningLagrangian2D_iff _ _ _).mpr ⟨fun t _ ↦ ⟨by dsimp [x]; fun_prop,
      contDiffAt_const⟩, fun t _ ↦ ⟨by rw [hd4, hd2]; ring, by rw [hy 3, hy 1]; ring⟩⟩,
    hsym, spinningRot_variationalSymmetryCond2 Set.univ x y, fun t ↦ ?_⟩
  rw [spinningIntegral1_def, spinningIntegral2_def, spinningIntegral3_def,
    spinningIntegral4_def, spinningIntegral5_def, spinningIntegral6_def, hd1, hd2, hd3, hy 1,
    hy 2]; dsimp [x, y]; have hsc := Real.sin_sq_add_cos_sq t
  refine ⟨fun h ↦ by linarith [show (4 : ℝ) = 0 by linear_combination h - 5 * hsc],
    fun h ↦ by linarith [show (-1 : ℝ) = 0 by linear_combination h + hsc],
    fun h ↦ by linarith [show (-2 : ℝ) = 0 by linear_combination h + 2 * hsc],
    ?_, ?_, ?_⟩ <;> (ring_nf; norm_num)

end Papers.arxiv_2112_13440
