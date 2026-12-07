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

public import PaperLib.Analysis.ODE.ConstCoeffODE.Operator
public import Papers.arxiv_2112_13440.HighOrder

import PaperLib.Analysis.ODE.ConstCoeffODE.Companion
import PaperLib.Analysis.ODE.ConstCoeffODE.ExponentialBasis
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2112_13440.ExtendedTransform

/-!
# Free Particle with a Chern–Simons-like Term (Section 4.3, Part I)

Lagrangian, Euler–Lagrange equations, 8-parameter symmetry family, determining 3-PDE system, sign
erratum in eq. `(408)`, ODE solution via `ODE.sinusoidalBasis`, and complete symmetry
classification (`varsym.tex:388–427`). Integrals and polar reduction live in
`Papers.arxiv_2112_13440.ChernSimonsReduction`.

## Main declarations

* `Papers.arxiv_2112_13440.csLagrangian`, `csZeta`, `csEta`, `csGauge`, `csEq408LitLHS`,
  `isEulerLagrange2On_csLagrangian_iff`, `cs_variationalSymmetryCond2_family`,
  `ChernSimonsSymmetryPDEs`, `cs_variationalSymmetryCond2_iff_PDEs`, `cs_eq408_lit_ne_actual`,
  `csODE_sol_decomp`, `csSymmetry_classification`.

## Source correspondence & errata

`varsym.tex` (`arXiv:2112.13440v2`, lines `388–427`): eqs. `(392)`,
`(396)–(397)`, `(401)`, `(404)`, `(408)`, `(414)–(425)`. Erratum (`408`): printed
`+(m/2)(\dot{x}^2+\dot{y}^2)\mathrm{d}\zeta/\mathrm{d}t` has wrong sign
(`cs_eq408_lit_ne_actual`).
-/

public section
open Filter PaperLib Set
open scoped ContDiff Topology
namespace Papers.arxiv_2112_13440

private lemma cs_hd_it {k m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : k + 1 ≤ m) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]; exact (differentiableAt_iteratedDeriv_of_contDiffAt
    (hf.of_le (by exact_mod_cast hm))).hasDerivAt
private lemma cs_hd_deriv {m : ℕ} {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t)
    (hm : 2 ≤ m) : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using cs_hd_it (k := 1) hf hm
private lemma cs_hd1 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiff ℝ 2 f) : HasDerivAt f (deriv f t) t :=
  ((hf.contDiffAt.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
private lemma cs_deriv_eq {f g : ℝ → ℝ} {f' g' : ℝ} (t : ℝ) (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (h : ∀ s, f s = g s) : f' = g' :=
  (hf.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (h s).symm)).unique hg
private lemma cs_deriv_eq_const {f : ℝ → ℝ} {f' : ℝ} (c t : ℝ) (hf : HasDerivAt f f' t)
    (h : ∀ s, f s = c) : f' = 0 := cs_deriv_eq t hf (hasDerivAt_const t c) h
private lemma cs_cd_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {m : WithTop ℕ∞} {x : E → Fin n → ℝ} {p : E} (h : ContDiffAt ℝ m x p) (i : Fin n) :
    ContDiffAt ℝ m (fun s ↦ x s i) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt.comp p h
private lemma cs_cd_of_it2 (m : ℕ) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h : ∀ t, iteratedDeriv 2 f t = g t) (hg : ContDiff ℝ m g) : ContDiff ℝ (2 + m : ℕ) f := by
  have hk := contDiff_nat_iff_iteratedDeriv.mp hf; have hm := contDiff_nat_iff_iteratedDeriv.mp
    (show ContDiff ℝ m (iteratedDeriv 2 f) by rwa [show iteratedDeriv 2 f = g from funext h])
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply] at hm
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun n hn ↦ (le_or_gt n 2).elim (hk.1 n) fun _ ↦ ?_,
    fun n hn ↦ (lt_or_ge n 2).elim (hk.2 n) fun _ ↦ ?_⟩ <;> [simpa [iteratedDeriv_eq_iterate,
    show n - 2 + 2 = n by omega] using hm.1 (n - 2) (by omega); simpa [iteratedDeriv_eq_iterate,
    show n - 2 + 2 = n by omega] using hm.2 (n - 2) (by omega)]
private lemma cs_const_of_hd0 {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (x y : ℝ) : f x = f y :=
  isOpen_univ.is_const_of_deriv_eq_zero convex_univ.isPreconnected (fun t _ ↦
    (hf t).differentiableAt.differentiableWithinAt) (fun t _ ↦ (hf t).deriv) trivial trivial
private lemma fin2_eta (q : Fin 2 → ℝ) : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
private lemma cs_upd0 (p : Fin 2 → ℝ) (u : ℝ) :
    Function.update p 0 u = ![u, p 1] := by ext i; fin_cases i <;> simp
private lemma cs_upd1 (p : Fin 2 → ℝ) (u : ℝ) :
    Function.update p 1 u = ![p 0, u] := by ext i; fin_cases i <;> simp
private lemma cs_pj10 (q p : Fin 2 → ℝ) (u : ℝ) :
    patchJet ![q, p] 1 0 u = ![q, ![u, p 1]] := by ext j i; fin_cases j <;> fin_cases i <;> simp
private lemma cs_pj11 (q p : Fin 2 → ℝ) (u : ℝ) :
    patchJet ![q, p] 1 1 u = ![q, ![p 0, u]] := by ext j i; fin_cases j <;> fin_cases i <;> simp
private lemma cs_jt (x y : ℝ → ℝ) (s : ℝ) :
    jetTrunc 2 (jetVec 2 (curve2D x y) s) = ![![x s, y s], ![deriv x s, deriv y s]] := by
  ext k i; fin_cases k <;> fin_cases i <;>
    simp [jetTrunc_apply, jetVec_apply, curve2D_apply_zero, curve2D_apply_one, iteratedDeriv_one]
private lemma cs_quad_deriv (a b c x : ℝ) : deriv (fun u ↦ u * a + b * u ^ 2 + c) x = a + 2 * b *
    x := ((((hasDerivAt_id' x).mul_const a).fun_add ((hasDerivAt_pow 2 x).const_mul b)).add_const
  c).deriv.trans (by ring)
private lemma cs_spaceDeriv_eq_of_affine {a b c : ℝ → ℝ} {f : (Fin 2 → ℝ) → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (h0 : ∀ q t, spacePartial f 0 q t = a t)
    (h1 : ∀ q t, spacePartial f 1 q t = b t) (hc : ∀ t, f 0 t = c t) (q : Fin 2 → ℝ) (t : ℝ) :
    f q t = a t * q 0 + b t * q 1 + c t := by
  have hx := cs_const_of_hd0 (f := fun u ↦ f ![u, q 1] t - a t * u - b t * q 1) (fun u ↦ by
    have hu := hasDerivAt_spacePartial_update (hf.contDiffAt (x := (![u, q 1], t))) 0
    rw [h0, show (fun v ↦ f (Function.update ![u, q 1] 0 v) t) = fun v ↦ f ![v, q 1] t from
      funext fun v ↦ by simp [cs_upd0]] at hu
    exact ((hu.sub ((hasDerivAt_id' u).const_mul (a t))).sub_const _).congr_deriv (by ring)) (q 0) 0
  have hy := cs_const_of_hd0 (f := fun v ↦ f ![0, v] t - b t * v) (fun v ↦ by
    have hv := hasDerivAt_spacePartial_update (hf.contDiffAt (x := (![0, v], t))) 1
    rw [h1, show (fun w ↦ f (Function.update ![0, v] 1 w) t) = fun w ↦ f ![0, w] t from
      funext fun w ↦ by simp [cs_upd1]] at hv
    exact (hv.sub ((hasDerivAt_id' v).const_mul (b t))).congr_deriv (by ring)) (q 1) 0
  rw [fin2_eta] at hx; rw [show (![0, 0] : Fin 2 → ℝ) = 0 from fin2_eta 0, hc t] at hy; linarith
private lemma cs_affine_decomp {f : (Fin 2 → ℝ) → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (h2 : ∀ k₁ k₂ q t, spacePartial (spacePartial f k₁) k₂ q t = 0) :
    let a := fun t ↦ f ![1, 0] t - f 0 t; let b := fun t ↦ f ![0, 1] t - f 0 t
    let f₀ := fun t ↦ f 0 t; ContDiff ℝ 2 a ∧ ContDiff ℝ 2 b ∧ ContDiff ℝ 2 f₀ ∧
      (∀ t, spacePartial f 0 0 t = a t) ∧ (∀ t, spacePartial f 1 0 t = b t) ∧
      (∀ q t, f q t = q 0 * a t + q 1 * b t + f₀ t) ∧ (∀ q t, deriv (f q ·) t = q 0 * deriv a t
      + q 1 * deriv b t + deriv f₀ t) ∧ (∀ q t, iteratedDeriv 2 (f q ·) t = q 0 * iteratedDeriv
      2 a t + q 1 * iteratedDeriv 2 b t + iteratedDeriv 2 f₀ t) := by
  intro a b f₀; have hsl (p : Fin 2 → ℝ) := hf.comp (contDiff_const (c := p).prodMk contDiff_id)
  have ha : ContDiff ℝ 2 a := (hsl ![1, 0]).sub (hsl 0)
  have hb : ContDiff ℝ 2 b := (hsl ![0, 1]).sub (hsl 0)
  have hf₀ : ContDiff ℝ 2 f₀ := hsl 0
  have hsp (k : Fin 2) p s : spacePartial f k p s = spacePartial f k 0 s := by
    simpa using cs_spaceDeriv_eq_of_affine
      (contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_spacePartial (m := 1) hf.contDiffAt k)
      (h2 k 0) (h2 k 1) (fun _ ↦ rfl) p s
  have hraw q t := cs_spaceDeriv_eq_of_affine (hf.of_le one_le_two) (hsp 0) (hsp 1) (fun _ ↦ rfl)
    q t
  have hsp0 t : spacePartial f 0 0 t = a t := by have h := hraw ![1, 0] t; dsimp [a] at h; linarith
  have hsp1 t : spacePartial f 1 0 t = b t := by have h := hraw ![0, 1] t; dsimp [b] at h; linarith
  have heq q t : f q t = q 0 * a t + q 1 * b t + f₀ t := by rw [hraw q t, hsp0, hsp1]; ring
  refine ⟨ha, hb, hf₀, hsp0, hsp1, heq, fun q t ↦ ?_, fun q t ↦ ?_⟩ <;>
    rw [show (f q ·) = fun s ↦ q 0 * a s + q 1 * b s + f₀ s from funext (heq q)]
  · exact ((((cs_hd1 ha).const_mul _).fun_add ((cs_hd1 hb).const_mul _)).fun_add (cs_hd1
      hf₀)).deriv
  · rw [iteratedDeriv_fun_add ((contDiffAt_const.mul ha.contDiffAt).add (contDiffAt_const.mul
      hb.contDiffAt)) hf₀.contDiffAt, iteratedDeriv_fun_add (contDiffAt_const.mul ha.contDiffAt)
      (contDiffAt_const.mul hb.contDiffAt), iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]

/-! ### 1. Lagrangian and Euler–Lagrange Equations -/
section ChernSimonsEL
/-- Second-order Chern–Simons-like Lagrangian. -/
noncomputable def csLagrangian (lam m : ℝ) (J : Fin 3 → Fin 2 → ℝ) (_ : ℝ) : ℝ :=
  (lam / 2) * (J 1 1 * J 2 0 - J 1 0 * J 2 1) + (m / 2) * (J 1 0 ^ 2 + J 1 1 ^ 2)
/-- Definitional unfolding of `csLagrangian`. -/
theorem csLagrangian_def (lam m : ℝ) : csLagrangian lam m = fun J _ ↦ (lam / 2) *
    (J 1 1 * J 2 0 - J 1 0 * J 2 1) + (m / 2) * (J 1 0 ^ 2 + J 1 1 ^ 2) := (rfl)
/-- Pointwise evaluation of `csLagrangian`. -/
@[simp] theorem csLagrangian_apply (lam m : ℝ) (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) : csLagrangian lam
    m J t = (lam / 2) * (J 1 1 * J 2 0 - J 1 0 * J 2 1) + (m / 2) * (J 1 0 ^ 2 + J 1 1 ^ 2) :=
  (rfl)
/-- Smoothness of `Function.uncurry (csLagrangian lam m)`. -/
theorem contDiff_csLagrangian (lam m : ℝ) : ContDiff ℝ ⊤ (Function.uncurry (csLagrangian lam
    m)) := by simp only [Function.uncurry_def, csLagrangian_def]; fun_prop
private lemma cs_jp_quad {lam m : ℝ} {J : Fin 3 → Fin 2 → ℝ} {k : Fin 3} {i : Fin 2} {t : ℝ}
    (a b c : ℝ) (h : ∀ u, csLagrangian lam m (patchJet J k i u) t = a * u ^ 2 + b * u + c) :
    jetPartial (csLagrangian lam m) k i J t = 2 * a * J k i + b := by
  rw [jetPartial_def, funext h]; exact (((((hasDerivAt_pow 2 (J k i)).const_mul a).fun_add
    ((hasDerivAt_id' (J k i)).const_mul b)).add_const c).congr_deriv (by ring)).deriv
/-- Position jet partials of `csLagrangian` vanish. -/
@[simp] theorem jetPartial_csLagrangian_zero (lam m : ℝ) (i : Fin 2) (J : Fin 3 → Fin 2 → ℝ)
    (t : ℝ) : jetPartial (csLagrangian lam m) 0 i J t = 0 := by
  rw [jetPartial_def, csLagrangian_def]; fin_cases i <;> simp [patchJet_apply]
/-- First velocity jet partial of `csLagrangian`. -/
@[simp] theorem jetPartial_csLagrangian_one_zero (lam m : ℝ) (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) :
    jetPartial (csLagrangian lam m) 1 0 J t = -(lam / 2) * J 2 1 + m * J 1 0 :=
  (cs_jp_quad (m / 2) (-(lam / 2) * J 2 1) ((lam / 2) * (J 1 1 * J 2 0) + (m / 2) * J 1 1 ^ 2)
    fun _ ↦ by simp [patchJet_apply]; ring).trans (by ring)
/-- Second velocity jet partial of `csLagrangian`. -/
@[simp] theorem jetPartial_csLagrangian_one_one (lam m : ℝ) (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) :
    jetPartial (csLagrangian lam m) 1 1 J t = (lam / 2) * J 2 0 + m * J 1 1 :=
  (cs_jp_quad (m / 2) ((lam / 2) * J 2 0) (-(lam / 2) * (J 1 0 * J 2 1) + (m / 2) * J 1 0 ^ 2)
    fun _ ↦ by simp [patchJet_apply]; ring).trans (by ring)
/-- First acceleration jet partial of `csLagrangian`. -/
@[simp] theorem jetPartial_csLagrangian_two_zero (lam m : ℝ) (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) :
    jetPartial (csLagrangian lam m) 2 0 J t = (lam / 2) * J 1 1 :=
  (cs_jp_quad 0 ((lam / 2) * J 1 1) (-(lam / 2) * (J 1 0 * J 2 1) + (m / 2) * (J 1 0 ^ 2 + J 1 1
    ^ 2)) fun _ ↦ by simp [patchJet_apply]; ring).trans (by ring)
/-- Second acceleration jet partial of `csLagrangian`. -/
@[simp] theorem jetPartial_csLagrangian_two_one (lam m : ℝ) (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) :
    jetPartial (csLagrangian lam m) 2 1 J t = -(lam / 2) * J 1 0 :=
  (cs_jp_quad 0 (-(lam / 2) * J 1 0) ((lam / 2) * (J 1 1 * J 2 0) + (m / 2) * (J 1 0 ^ 2 + J 1 1
    ^ 2)) fun _ ↦ by simp [patchJet_apply]; ring).trans (by ring)
/-- Time partial of `csLagrangian` vanishes. -/
@[simp] theorem timePartial_csLagrangian (lam m : ℝ) (J : Fin 3 → Fin 2 → ℝ) (t : ℝ) :
    timePartial (csLagrangian lam m) J t = 0 := by rw [timePartial_def, csLagrangian_def]; simp
/-- Zero-th component of `eulerLagrange2 (csLagrangian lam m) (curve2D x y) t`. -/
theorem eulerLagrange2_csLagrangian_zero {lam m : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 3 y t) : eulerLagrange2 (csLagrangian lam m)
    (curve2D x y) t 0 = -(m * iteratedDeriv 2 x t - lam * iteratedDeriv 3 y t) := by
  rw [eulerLagrange2_def, jetPartial_csLagrangian_zero, show (fun s ↦ jetPartial (csLagrangian lam
    m) 1 0 (jetVec 2 (curve2D x y) s) s) = fun s ↦ -(lam / 2) * iteratedDeriv 2 y s + m * deriv x
    s from funext fun s ↦ by simp, show (fun s ↦ jetPartial (csLagrangian lam m) 2 0
    (jetVec 2 (curve2D x y) s) s) = fun s ↦ (lam / 2) * deriv y s from funext fun s ↦ by simp,
    (((cs_hd_it hy le_rfl).const_mul (-(lam / 2))).fun_add ((cs_hd_deriv hx
    le_rfl).const_mul m)).deriv, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']; ring
/-- First component of `eulerLagrange2 (csLagrangian lam m) (curve2D x y) t`. -/
theorem eulerLagrange2_csLagrangian_one {lam m : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 2 y t) : eulerLagrange2 (csLagrangian lam m)
    (curve2D x y) t 1 = -(m * iteratedDeriv 2 y t + lam * iteratedDeriv 3 x t) := by
  rw [eulerLagrange2_def, jetPartial_csLagrangian_zero, show (fun s ↦ jetPartial (csLagrangian lam
    m) 1 1 (jetVec 2 (curve2D x y) s) s) = fun s ↦ (lam / 2) * iteratedDeriv 2 x s + m * deriv y
    s from funext fun s ↦ by simp, show (fun s ↦ jetPartial (csLagrangian lam m) 2 1
    (jetVec 2 (curve2D x y) s) s) = fun s ↦ -(lam / 2) * deriv x s from funext fun s ↦ by simp,
    (((cs_hd_it hx le_rfl).const_mul (lam / 2)).fun_add ((cs_hd_deriv hy
    le_rfl).const_mul m)).deriv, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']; ring
/-- Characterization of `IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y)`. -/
theorem isEulerLagrange2On_csLagrangian_iff (lam m : ℝ) (I : Set ℝ) (x y : ℝ → ℝ) :
    IsEulerLagrange2On (csLagrangian lam m) I (curve2D x y) ↔ (∀ t ∈ I, ContDiffAt ℝ 4 x t ∧
      ContDiffAt ℝ 4 y t) ∧ ∀ t ∈ I, m * iteratedDeriv 2 x t - lam * iteratedDeriv 3 y t = 0 ∧
      m * iteratedDeriv 2 y t + lam * iteratedDeriv 3 x t = 0 := by
  rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
  have h24 : (2 : WithTop ℕ∞) ≤ 4 := by norm_num
  have h34 : (3 : WithTop ℕ∞) ≤ 4 := by norm_num
  refine ⟨fun ⟨hr, hel⟩ ↦ ?_, fun ⟨hr, hel⟩ ↦ ⟨fun t ht ↦ contDiffAt_curve2D (hr t ht).1
    (hr t ht).2, fun t ht i ↦ ?_⟩⟩
  · have hreg t (ht : t ∈ I) : ContDiffAt ℝ 4 x t ∧ ContDiffAt ℝ 4 y t :=
      have hc : ContDiffAt ℝ 4 (curve2D x y) t := by simpa using hr t ht
      ⟨(cs_cd_proj hc 0).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (curve2D_apply_zero
        x y s).symm), (cs_cd_proj hc 1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        (curve2D_apply_one x y s).symm)⟩
    refine ⟨hreg, fun t ht ↦ ?_⟩; obtain ⟨hx4, hy4⟩ := hreg t ht
    have h0 := hel t ht 0; have h1 := hel t ht 1
    rw [← eulerLagrange2_eq_high, eulerLagrange2_csLagrangian_zero (hx4.of_le h24)
      (hy4.of_le h34), neg_eq_zero] at h0
    rw [← eulerLagrange2_eq_high, eulerLagrange2_csLagrangian_one (hx4.of_le h34)
      (hy4.of_le h24), neg_eq_zero] at h1; exact ⟨h0, h1⟩
  · obtain ⟨hx4, hy4⟩ := hr t ht; fin_cases i <;> dsimp <;> rw [← eulerLagrange2_eq_high] <;> [
      rw [eulerLagrange2_csLagrangian_zero (hx4.of_le h24) (hy4.of_le h34), (hel t ht).1,
        neg_zero]; rw [eulerLagrange2_csLagrangian_one (hx4.of_le h34) (hy4.of_le h24),
        (hel t ht).2, neg_zero]]
end ChernSimonsEL

/-! ### 2. Eight-Parameter Symmetry Family, PDEs, Erratum, and Classification -/
section ChernSimonsSymmetry
/-- Time-translation generator `ζ = c₁` for the Chern–Simons-like system. -/
def csZeta (c₁ : ℝ) : (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ ↦ c₁
/-- Definitional unfolding of `csZeta`. -/
theorem csZeta_def (c₁ : ℝ) : csZeta c₁ = fun _ _ ↦ c₁ := (rfl)
/-- Pointwise evaluation of `csZeta`. -/
@[simp] theorem csZeta_apply (c₁ : ℝ) (q : Fin 2 → ℝ) (t : ℝ) : csZeta c₁ q t = c₁ := (rfl)
/-- Eight-parameter spatial generator `η`. -/
noncomputable def csEta (lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) : (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ :=
  fun q t ↦ ![c₂ * q 1 + c₃ * Real.sin (m / lam * t) + c₄ * Real.cos (m / lam * t) + c₅ * t + c₆,
    -c₂ * q 0 - c₃ * Real.cos (m / lam * t) + c₄ * Real.sin (m / lam * t) + c₇ * t + c₈]
/-- Definitional unfolding of `csEta`. -/
theorem csEta_def (lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) : csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ = fun q t ↦
    ![c₂ * q 1 + c₃ * Real.sin (m / lam * t) + c₄ * Real.cos (m / lam * t) + c₅ * t + c₆,
      -c₂ * q 0 - c₃ * Real.cos (m / lam * t) + c₄ * Real.sin (m / lam * t) + c₇ * t + c₈] := (rfl)
/-- Zero-th component evaluation of `csEta`. -/
@[simp] theorem csEta_apply_zero (lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) (q : Fin 2 → ℝ) (t : ℝ) :
    csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ q t 0 = c₂ * q 1 + c₃ * Real.sin (m / lam * t) + c₄ *
      Real.cos (m / lam * t) + c₅ * t + c₆ := (rfl)
/-- First component evaluation of `csEta`. -/
@[simp] theorem csEta_apply_one (lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) (q : Fin 2 → ℝ) (t : ℝ) :
    csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ q t 1 = -c₂ * q 0 - c₃ * Real.cos (m / lam * t) + c₄ *
      Real.sin (m / lam * t) + c₇ * t + c₈ := (rfl)
/-- Gauge function `G` for the eight-parameter symmetry family. -/
noncomputable def csGauge (lam m c₃ c₄ c₅ c₇ : ℝ) : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ := fun J t ↦
  c₃ * ((m / 2) * J 1 0 * Real.sin (m / lam * t) - (m / 2) * J 1 1 * Real.cos (m / lam * t)) +
  c₄ * ((m / 2) * J 1 1 * Real.sin (m / lam * t) + (m / 2) * J 1 0 * Real.cos (m / lam * t)) +
  c₅ * (m * J 0 0 - (lam / 2) * J 1 1) + c₇ * (m * J 0 1 + (lam / 2) * J 1 0)
/-- Definitional unfolding of `csGauge`. -/
theorem csGauge_def (lam m c₃ c₄ c₅ c₇ : ℝ) : csGauge lam m c₃ c₄ c₅ c₇ = fun J t ↦
    c₃ * ((m / 2) * J 1 0 * Real.sin (m / lam * t) - (m / 2) * J 1 1 * Real.cos (m / lam * t)) +
    c₄ * ((m / 2) * J 1 1 * Real.sin (m / lam * t) + (m / 2) * J 1 0 * Real.cos (m / lam * t)) +
    c₅ * (m * J 0 0 - (lam / 2) * J 1 1) + c₇ * (m * J 0 1 + (lam / 2) * J 1 0) := (rfl)
/-- Pointwise evaluation of `csGauge`. -/
@[simp] theorem csGauge_apply (lam m c₃ c₄ c₅ c₇ : ℝ) (J : Fin 2 → Fin 2 → ℝ) (t : ℝ) : csGauge
    lam m c₃ c₄ c₅ c₇ J t = c₃ * ((m / 2) * J 1 0 * Real.sin (m / lam * t) - (m / 2) * J 1 1 *
    Real.cos (m / lam * t)) + c₄ * ((m / 2) * J 1 1 * Real.sin (m / lam * t) + (m / 2) * J 1 0 *
    Real.cos (m / lam * t)) + c₅ * (m * J 0 0 - (lam / 2) * J 1 1) + c₇ * (m * J 0 1 + (lam / 2)
    * J 1 0) := (rfl)
private lemma cs_hasDerivAt_trig_lin (om a b c d t : ℝ) : HasDerivAt (fun s ↦ a * Real.sin (om *
    s) + b * Real.cos (om * s) + c * s + d) (a * om * Real.cos (om * t) - b * om * Real.sin (om
    * t) + c) t := ((((((Real.hasDerivAt_sin (om * t)).comp t ((hasDerivAt_id' t).const_mul
  om)).const_mul a).fun_add (((Real.hasDerivAt_cos (om * t)).comp t ((hasDerivAt_id' t).const_mul
  om)).const_mul b)).fun_add ((hasDerivAt_id' t).const_mul c)).add_const d).congr_deriv (by ring)
private lemma cs_trig_lin_derivs (om a b c d : ℝ) :
    let f := fun s ↦ a * Real.sin (om * s) + b * Real.cos (om * s) + c * s + d
    deriv f = (fun s ↦ a * om * Real.cos (om * s) - b * om * Real.sin (om * s) + c) ∧
    iteratedDeriv 2 f = (fun s ↦ -a * om ^ 2 * Real.sin (om * s) - b * om ^ 2 * Real.cos (om * s))
    ∧ iteratedDeriv 3 f = (fun s ↦ -a * om ^ 3 * Real.cos (om * s) + b * om ^ 3 *
      Real.sin (om * s)) ∧ iteratedDeriv 4 f = (fun s ↦ a * om ^ 4 * Real.sin (om * s) + b * om ^
      4 * Real.cos (om * s)) := by
  have hd a' b' c' d' : deriv (fun s ↦ a' * Real.sin (om * s) + b' * Real.cos (om * s) + c' * s
      + d') = fun s ↦ (-b' * om) * Real.sin (om * s) + (a' * om) * Real.cos (om * s) + 0 * s +
      c' := funext fun s ↦ ((cs_hasDerivAt_trig_lin om a' b' c' d' s).congr_deriv (by ring)).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]; exact ⟨by ext; ring, by ext; ring,
    by ext; ring, by ext; ring⟩

/-- Sufficiency: the 8-parameter family `(csEta, csZeta, csGauge + c₀)` satisfies
`VariationalSymmetryCond2 (csLagrangian lam m)` along any `C²` curve `(x, y)` when `lam ≠ 0`. -/
theorem cs_variationalSymmetryCond2_family {lam : ℝ} (hlam : lam ≠ 0)
    (m c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ) (I : Set ℝ) {x y : ℝ → ℝ}
    (hx : ∀ t ∈ I, ContDiffAt ℝ 2 x t) (hy : ∀ t ∈ I, ContDiffAt ℝ 2 y t) :
    VariationalSymmetryCond2 (csLagrangian lam m) (csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈)
      (csZeta c₁) (fun J t ↦ csGauge lam m c₃ c₄ c₅ c₇ J t + c₀) I (curve2D x y) := by
  rw [variationalSymmetryCond2_iff]; intro t ht; set om := m / lam
  have hx0 := ((hx t ht).differentiableAt (by norm_num)).hasDerivAt
  have hy0 := ((hy t ht).differentiableAt (by norm_num)).hasDerivAt
  have hx1 := cs_hd_deriv (hx t ht) le_rfl; have hy1 := cs_hd_deriv (hy t ht) le_rfl
  have hs : HasDerivAt (fun s ↦ Real.sin (om * s)) (Real.cos (om * t) * (om * 1)) t :=
    (Real.hasDerivAt_sin (om * t)).comp t ((hasDerivAt_id' t).const_mul om)
  have hc : HasDerivAt (fun s ↦ Real.cos (om * s)) (-Real.sin (om * t) * (om * 1)) t :=
    (Real.hasDerivAt_cos (om * t)).comp t ((hasDerivAt_id' t).const_mul om)
  have hGd := ((((((hx1.const_mul (m / 2)).fun_mul hs).fun_sub ((hy1.const_mul (m / 2)).fun_mul
    hc)).const_mul c₃).fun_add ((((hy1.const_mul (m / 2)).fun_mul hs).fun_add ((hx1.const_mul
    (m / 2)).fun_mul hc)).const_mul c₄)).fun_add ((((hx0.const_mul m).fun_sub (hy1.const_mul
    (lam / 2))).const_mul c₅).fun_add (((hy0.const_mul m).fun_add (hx1.const_mul
    (lam / 2))).const_mul c₇))).add_const c₀
  have hη0 : (fun s ↦ csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ (curve2D x y s) s 0) = fun s ↦ c₂ * y s +
      (c₃ * Real.sin (om * s) + c₄ * Real.cos (om * s) + c₅ * s + c₆) := funext fun s ↦ by
    simp [om]; ring
  have hη1 : (fun s ↦ csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ (curve2D x y s) s 1) = fun s ↦ -c₂ * x s +
      (c₄ * Real.sin (om * s) + (-c₃) * Real.cos (om * s) + c₇ * s + c₈) := funext fun s ↦ by
    simp [om]; ring
  have hGd' : HasDerivAt (fun s ↦ csGauge lam m c₃ c₄ c₅ c₇ (jetTrunc 2 (jetVec 2 (curve2D x y) s))
      s + c₀) _ t := hGd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [cs_jt, om]; ring)
  obtain ⟨_, hd2, _, _⟩ := cs_trig_lin_derivs om c₃ c₄ c₅ c₆
  obtain ⟨_, hd2', _, _⟩ := cs_trig_lin_derivs om c₄ (-c₃) c₇ c₈
  rw [hGd'.deriv, variationalSymmetryLHS2_def, Fin.sum_univ_two, hη0, hη1, ((hy0.const_mul
    c₂).fun_add (cs_hasDerivAt_trig_lin om c₃ c₄ c₅ c₆ t)).deriv, ((hx0.const_mul (-c₂)).fun_add
    (cs_hasDerivAt_trig_lin om c₄ (-c₃) c₇ c₈ t)).deriv, iteratedDeriv_fun_add
    (contDiffAt_const.mul (hy t ht)) (by fun_prop), iteratedDeriv_fun_add (contDiffAt_const.mul
    (hx t ht)) (by fun_prop), iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hd2,
    hd2']
  simp only [jetPartial_csLagrangian_zero, jetPartial_csLagrangian_one_zero,
    jetPartial_csLagrangian_one_one, jetPartial_csLagrangian_two_zero,
    jetPartial_csLagrangian_two_one, timePartial_csLagrangian, csZeta_apply, zero_mul, zero_add,
    deriv_const, iteratedDeriv_const, mul_zero, sub_zero, add_zero, jetVec_apply, Fin.val_one,
    Fin.val_two, iteratedDeriv_one, curve2D_apply_zero, curve2D_apply_one, om]
  generalize Real.sin (m / lam * t) = S, Real.cos (m / lam * t) = C; field_simp [hlam]; ring

/-- First-order total time derivative `v ∂_x f + w ∂_y f + ∂_t f` on `(Fin 2 → ℝ) × ℝ`. -/
noncomputable def csTotalDeriv (f : (Fin 2 → ℝ) → ℝ → ℝ) (q : Fin 2 → ℝ) (v w t : ℝ) : ℝ :=
  v * spacePartial f 0 q t + w * spacePartial f 1 q t + deriv (fun s ↦ f q s) t
/-- Definitional unfolding of `csTotalDeriv`. -/
theorem csTotalDeriv_def (f : (Fin 2 → ℝ) → ℝ → ℝ) (q : Fin 2 → ℝ) (v w t : ℝ) : csTotalDeriv f q
    v w t = v * spacePartial f 0 q t + w * spacePartial f 1 q t + deriv (fun s ↦ f q s) t := (rfl)
/-- Pointwise evaluation of `csTotalDeriv`. -/
@[simp] theorem csTotalDeriv_apply (f : (Fin 2 → ℝ) → ℝ → ℝ) (q : Fin 2 → ℝ) (v w t : ℝ) :
    csTotalDeriv f q v w t =
      v * spacePartial f 0 q t + w * spacePartial f 1 q t + deriv (fun s ↦ f q s) t := (rfl)
/-- Acceleration-free second-order derivative bracket appearing in the third PDE. -/
noncomputable def csJet2Deriv (f : (Fin 2 → ℝ) → ℝ → ℝ) (q : Fin 2 → ℝ) (v w t : ℝ) : ℝ :=
  v ^ 2 * spacePartial (spacePartial f 0) 0 q t + 2 * v * w * spacePartial (spacePartial f 0) 1
    q t + 2 * v * deriv (fun s ↦ spacePartial f 0 q s) t + w ^ 2 * spacePartial (spacePartial f 1)
    1 q t + 2 * w * deriv (fun s ↦ spacePartial f 1 q s) t + iteratedDeriv 2 (fun s ↦ f q s) t
/-- Definitional unfolding of `csJet2Deriv`. -/
theorem csJet2Deriv_def (f : (Fin 2 → ℝ) → ℝ → ℝ) (q : Fin 2 → ℝ) (v w t : ℝ) : csJet2Deriv f q
    v w t = v ^ 2 * spacePartial (spacePartial f 0) 0 q t + 2 * v * w * spacePartial
    (spacePartial f 0) 1 q t + 2 * v * deriv (fun s ↦ spacePartial f 0 q s) t + w ^ 2 *
    spacePartial (spacePartial f 1) 1 q t + 2 * w * deriv (fun s ↦ spacePartial f 1 q s) t +
    iteratedDeriv 2 (f q ·) t := (rfl)
/-- Pointwise evaluation of `csJet2Deriv`. -/
@[simp] theorem csJet2Deriv_apply (f : (Fin 2 → ℝ) → ℝ → ℝ) (q : Fin 2 → ℝ) (v w t : ℝ) :
    csJet2Deriv f q v w t = v ^ 2 * spacePartial (spacePartial f 0) 0 q t + 2 * v * w *
      spacePartial (spacePartial f 0) 1 q t + 2 * v * deriv (fun s ↦ spacePartial f 0 q s) t +
      w ^ 2 * spacePartial (spacePartial f 1) 1 q t + 2 * w * deriv (fun s ↦ spacePartial f 1 q
      s) t + iteratedDeriv 2 (fun s ↦ f q s) t := (rfl)
/-- Determining 3-PDE system for variational symmetries of `csLagrangian lam m`. -/
def ChernSimonsSymmetryPDEs (lam m : ℝ) (η₁ η₂ ζ : (Fin 2 → ℝ) → ℝ → ℝ)
    (G : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ) : Prop :=
  (∀ x₀ y₀ v w t : ℝ, let q := ![x₀, y₀]; let J := ![q, ![v, w]]; (lam / 2) * w * spacePartial
    η₂ 1 q t + (lam / 2) * deriv (η₂ q ·) t + (lam / 2) * w * spacePartial η₁ 0 q t - lam * w *
    csTotalDeriv ζ q v w t = jetPartial G 1 0 J t) ∧
  (∀ x₀ y₀ v w t : ℝ, let q := ![x₀, y₀]; let J := ![q, ![v, w]]; -(lam / 2) * v * spacePartial
    η₁ 0 q t - (lam / 2) * deriv (η₁ q ·) t + lam * v * csTotalDeriv ζ q v w t - (lam / 2) * v *
    spacePartial η₂ 1 q t = jetPartial G 1 1 J t) ∧
  (∀ x₀ y₀ v w t : ℝ, let q := ![x₀, y₀]; let J := ![q, ![v, w]]; m * v * csTotalDeriv η₁ q v w t
    + m * w * csTotalDeriv η₂ q v w t + (lam / 2) * w * csJet2Deriv η₁ q v w t - (lam / 2) * v *
    csJet2Deriv η₂ q v w t - (m / 2) * (v ^ 2 + w ^ 2) * csTotalDeriv ζ q v w t =
    jetPartial G 0 0 J t * v + jetPartial G 0 1 J t * w + timePartial G J t)
/-- Characterization of `ChernSimonsSymmetryPDEs`. -/
@[simp] theorem chernSimonsSymmetryPDEs_iff (lam m : ℝ) (η₁ η₂ ζ : (Fin 2 → ℝ) → ℝ → ℝ)
    (G : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ) : ChernSimonsSymmetryPDEs lam m η₁ η₂ ζ G ↔
  (∀ x₀ y₀ v w t : ℝ, let q := ![x₀, y₀]; let J := ![q, ![v, w]]; (lam / 2) * w * spacePartial
    η₂ 1 q t + (lam / 2) * deriv (η₂ q ·) t + (lam / 2) * w * spacePartial η₁ 0 q t - lam * w *
    csTotalDeriv ζ q v w t = jetPartial G 1 0 J t) ∧
  (∀ x₀ y₀ v w t : ℝ, let q := ![x₀, y₀]; let J := ![q, ![v, w]]; -(lam / 2) * v * spacePartial
    η₁ 0 q t - (lam / 2) * deriv (η₁ q ·) t + lam * v * csTotalDeriv ζ q v w t - (lam / 2) * v *
    spacePartial η₂ 1 q t = jetPartial G 1 1 J t) ∧
  (∀ x₀ y₀ v w t : ℝ, let q := ![x₀, y₀]; let J := ![q, ![v, w]]; m * v * csTotalDeriv η₁ q v w t
    + m * w * csTotalDeriv η₂ q v w t + (lam / 2) * w * csJet2Deriv η₁ q v w t - (lam / 2) * v *
    csJet2Deriv η₂ q v w t - (m / 2) * (v ^ 2 + w ^ 2) * csTotalDeriv ζ q v w t =
    jetPartial G 0 0 J t * v + jetPartial G 0 1 J t * w + timePartial G J t) := Iff.rfl

private lemma cs_hasDerivAt_space_comp {f : (Fin 2 → ℝ) → ℝ → ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (curve2D x y t, t)) (hx : ContDiffAt ℝ 1 x t)
    (hy : ContDiffAt ℝ 1 y t) : HasDerivAt (fun s ↦ f (curve2D x y s) s) (csTotalDeriv f
      (curve2D x y t) (deriv x t) (deriv y t) t) t := by
  have hd := hasDerivAt_space_comp (hf.differentiableAt one_ne_zero).hasFDerivAt
    (show HasDerivAt (curve2D x y) ![deriv x t, deriv y t] t by
      rw [curve2D_def]
      exact hasDerivAt_pi.2 (fun i ↦ by
        fin_cases i <;> [exact (hx.differentiableAt one_ne_zero).hasDerivAt;
          exact (hy.differentiableAt one_ne_zero).hasDerivAt]))
  rw [Fin.sum_univ_two] at hd; exact hd.congr_deriv (by simp; ring)
private lemma cs_iteratedDeriv2_space_comp {f : (Fin 2 → ℝ) → ℝ → ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (curve2D x y t, t)) (hx : ContDiffAt ℝ 2 x t)
    (hy : ContDiffAt ℝ 2 y t) : iteratedDeriv 2 (fun s ↦ f (curve2D x y s) s) t = iteratedDeriv 2
    x t * spacePartial f 0 (curve2D x y t) t + iteratedDeriv 2 y t * spacePartial f 1 (curve2D x y
    t) t + csJet2Deriv f (curve2D x y t) (deriv x t) (deriv y t) t := by
  have hev : deriv (fun r ↦ f (curve2D x y r) r) =ᶠ[𝓝 t] fun s ↦ deriv x s * spacePartial f 0
      (curve2D x y s) s + deriv y s * spacePartial f 1 (curve2D x y s) s + deriv (f (curve2D x y
      s) ·) s := by
    filter_upwards [((contDiffAt_curve2D hx hy).continuousAt.prodMk continuousAt_id).eventually
      (hf.eventually (by simp)), hx.eventually (by simp), hy.eventually (by simp)] with s hfs hxs
      hys; exact ((cs_hasDerivAt_space_comp (hfs.of_le one_le_two) (hxs.of_le one_le_two)
      (hys.of_le one_le_two)).congr_deriv (by simp)).deriv
  have hx1 := hx.of_le one_le_two; have hy1 := hy.of_le one_le_two
  have htot := (((cs_hd_deriv hx le_rfl).fun_mul (cs_hasDerivAt_space_comp (contDiffAt_spacePartial
    (m := 1) hf 0) hx1 hy1)).fun_add ((cs_hd_deriv hy le_rfl).fun_mul (cs_hasDerivAt_space_comp
    (contDiffAt_spacePartial (m := 1) hf 1) hx1 hy1))).fun_add (cs_hasDerivAt_space_comp
    (contDiffAt_timeDeriv_space (m := 1) hf) hx1 hy1)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, htot.deriv, csTotalDeriv_def,
    csTotalDeriv_def, csTotalDeriv_def, csJet2Deriv_def, spacePartial_comm hf 1 0,
    spacePartial_timeDeriv hf 0, spacePartial_timeDeriv hf 1, show deriv (fun s ↦ deriv (f
    (curve2D x y t) ·) s) t = iteratedDeriv 2 (f (curve2D x y t) ·) t by rw [iteratedDeriv_succ,
    iteratedDeriv_one]]; ring
private lemma cs_sym_lhs_sub_gauge {lam m : ℝ} {η : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)}
    {ζ : (Fin 2 → ℝ) → ℝ → ℝ} {G : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ} {x y : ℝ → ℝ} (t : ℝ)
    (hη : ContDiffAt ℝ 2 (Function.uncurry fun q s ↦ η q s) (curve2D x y t, t))
    (hζ : ContDiffAt ℝ 2 (Function.uncurry ζ) (curve2D x y t, t)) (hG : ContDiffAt ℝ 1
    (Function.uncurry G) (jetTrunc 2 (jetVec 2 (curve2D x y) t), t)) (hx : ContDiffAt ℝ 2 x t)
    (hy : ContDiffAt ℝ 2 y t) : let q := curve2D x y t; let v := deriv x t; let w := deriv y t
    let J := jetTrunc 2 (jetVec 2 (curve2D x y) t)
    let η₁ := fun q' s ↦ η q' s 0; let η₂ := fun q' s ↦ η q' s 1
    variationalSymmetryLHS2 (csLagrangian lam m) η ζ (curve2D x y) t - deriv (fun s ↦ G (jetTrunc
      2 (jetVec 2 (curve2D x y) s)) s) t = iteratedDeriv 2 x t * ((lam / 2) * w * spacePartial η₂
      1 q t + (lam / 2) * deriv (η₂ q ·) t + (lam / 2) * w * spacePartial η₁ 0 q t - lam * w *
      csTotalDeriv ζ q v w t - jetPartial G 1 0 J t) + iteratedDeriv 2 y t * (-(lam / 2) * v *
      spacePartial η₁ 0 q t - (lam / 2) * deriv (η₁ q ·) t + lam * v * csTotalDeriv ζ q v w t -
      (lam / 2) * v * spacePartial η₂ 1 q t - jetPartial G 1 1 J t) + (m * v * csTotalDeriv η₁ q v
      w t + m * w * csTotalDeriv η₂ q v w t + (lam / 2) * w * csJet2Deriv η₁ q v w t - (lam / 2) *
      v * csJet2Deriv η₂ q v w t - (m / 2) * (v ^ 2 + w ^ 2) * csTotalDeriv ζ q v w t - (jetPartial
      G 0 0 J t * v + jetPartial G 0 1 J t * w + timePartial G J t)) := by
  have hη₁ : ContDiffAt ℝ 2 (Function.uncurry fun q' s ↦ η q' s 0) (curve2D x y t, t) :=
    cs_cd_proj hη 0
  have hη₂ : ContDiffAt ℝ 2 (Function.uncurry fun q' s ↦ η q' s 1) (curve2D x y t, t) :=
    cs_cd_proj hη 1
  have hGd := hasDerivAt_jet_comp (hG.differentiableAt one_ne_zero).hasFDerivAt
    (show HasDerivAt (fun s ↦ jetTrunc 2 (jetVec 2 (curve2D x y) s))
        ![![deriv x t, deriv y t], ![iteratedDeriv 2 x t, iteratedDeriv 2 y t]] t by
      rw [funext (cs_jt x y)]
      exact hasDerivAt_pi.2 (fun k ↦ hasDerivAt_pi.2 (fun i ↦ by
        fin_cases k <;> fin_cases i <;>
          [exact (hx.differentiableAt (by norm_num)).hasDerivAt;
           exact (hy.differentiableAt (by norm_num)).hasDerivAt;
           exact cs_hd_deriv hx le_rfl;
           exact cs_hd_deriv hy le_rfl])))
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hGd
  rw [hGd.deriv, variationalSymmetryLHS2_def, Fin.sum_univ_two]
  simp only [jetPartial_csLagrangian_zero, jetPartial_csLagrangian_one_zero,
    jetPartial_csLagrangian_one_one, jetPartial_csLagrangian_two_zero,
    jetPartial_csLagrangian_two_one, timePartial_csLagrangian, csLagrangian_apply, zero_mul,
    zero_add, jetVec_apply, Fin.val_one, Fin.val_two, iteratedDeriv_one, curve2D_apply_zero,
    curve2D_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsp1 (g : (Fin 2 → ℝ) → ℝ → ℝ) (hg : ContDiffAt ℝ 2 (Function.uncurry g) (curve2D x y t,
      t)) := (cs_hasDerivAt_space_comp (hg.of_le one_le_two) (hx.of_le one_le_two)
    (hy.of_le one_le_two)).deriv
  rw [hsp1 _ hη₁, hsp1 _ hη₂, hsp1 _ hζ, cs_iteratedDeriv2_space_comp hη₁ hx hy,
    cs_iteratedDeriv2_space_comp hη₂ hx hy, cs_iteratedDeriv2_space_comp hζ hx hy]
  simp only [csTotalDeriv_def, csJet2Deriv_def]; ring

/-- Sufficiency: `ChernSimonsSymmetryPDEs` implies `VariationalSymmetryCond2` on `C²` curves. -/
theorem cs_variationalSymmetryCond2_of_PDEs {lam m : ℝ} {η : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)}
    {ζ : (Fin 2 → ℝ) → ℝ → ℝ} {G : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ}
    (hη : ContDiff ℝ 2 (Function.uncurry fun q s ↦ η q s))
    (hζ : ContDiff ℝ 2 (Function.uncurry ζ)) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hpde : ChernSimonsSymmetryPDEs lam m (fun q s ↦ η q s 0) (fun q s ↦ η q s 1) ζ G)
    (I : Set ℝ) {x y : ℝ → ℝ} (hx : ∀ t ∈ I, ContDiffAt ℝ 2 x t)
    (hy : ∀ t ∈ I, ContDiffAt ℝ 2 y t) :
    VariationalSymmetryCond2 (csLagrangian lam m) η ζ G I (curve2D x y) := by
  rw [variationalSymmetryCond2_iff]; intro t ht
  obtain ⟨h1, h2, h3⟩ := (chernSimonsSymmetryPDEs_iff _ _ _ _ _ _).mp hpde
  have h1' := h1 (x t) (y t) (deriv x t) (deriv y t) t
  have h2' := h2 (x t) (y t) (deriv x t) (deriv y t) t
  have h3' := h3 (x t) (y t) (deriv x t) (deriv y t) t; dsimp only at h1' h2' h3'
  rw [← cs_jt, show ![x t, y t] = curve2D x y t from by rw [curve2D_def]] at h1' h2' h3'
  have hd := cs_sym_lhs_sub_gauge (lam := lam) (m := m) t hη.contDiffAt hζ.contDiffAt
    hG.contDiffAt (hx t ht) (hy t ht); dsimp only at hd; rw [h1', h2', h3'] at hd; linarith

private lemma cs_test_poly (c₀ c₁ c₂ t : ℝ) : let p := fun s ↦ c₀ + c₁ * (s - t) + c₂ * (s - t) ^
    2 / 2; ContDiff ℝ 3 p ∧ p t = c₀ ∧ deriv p t = c₁ ∧ iteratedDeriv 2 p t = c₂ := by
  intro p; have hd (s : ℝ) : HasDerivAt p (c₁ + c₂ * (s - t)) s := (((hasDerivAt_const s
    c₀).fun_add (((hasDerivAt_id' s).sub_const t).const_mul c₁)).fun_add (((((hasDerivAt_id'
    s).sub_const t).fun_pow 2).const_mul c₂).div_const 2)).congr_deriv (by ring)
  refine ⟨by dsimp [p]; fun_prop, by simp [p], by simpa using (hd t).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ (hd s).deriv]; simp

/-- Necessity: `VariationalSymmetryCond2` along all `C³` curves implies
`ChernSimonsSymmetryPDEs`. -/
theorem cs_PDEs_of_variationalSymmetryCond2 {lam m : ℝ} {η : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)}
    {ζ : (Fin 2 → ℝ) → ℝ → ℝ} {G : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ}
    (hη : ContDiff ℝ 2 (Function.uncurry fun q s ↦ η q s))
    (hζ : ContDiff ℝ 2 (Function.uncurry ζ)) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hsym : ∀ x y : ℝ → ℝ, ContDiff ℝ 3 x → ContDiff ℝ 3 y →
      VariationalSymmetryCond2 (csLagrangian lam m) η ζ G Set.univ (curve2D x y)) :
    ChernSimonsSymmetryPDEs lam m (fun q s ↦ η q s 0) (fun q s ↦ η q s 1) ζ G := by
  have hev (x₀ y₀ v w t a b : ℝ) := by
    let px : ℝ → ℝ := fun s ↦ x₀ + v * (s - t) + a * (s - t) ^ 2 / 2
    let py : ℝ → ℝ := fun s ↦ y₀ + w * (s - t) + b * (s - t) ^ 2 / 2
    obtain ⟨hp_cd, hp0, hp1, hp2⟩ := cs_test_poly x₀ v a t
    obtain ⟨hq_cd, hq0, hq1, hq2⟩ := cs_test_poly y₀ w b t
    have hc := (variationalSymmetryCond2_iff _ _ _ _ _ _).mp (hsym px py hp_cd hq_cd) t (mem_univ
      t); have hd := cs_sym_lhs_sub_gauge (lam := lam) (m := m) t hη.contDiffAt hζ.contDiffAt
      hG.contDiffAt (hp_cd.contDiffAt.of_le (by norm_num)) (hq_cd.contDiffAt.of_le (by norm_num))
    dsimp only at hd
    rw [show curve2D px py t = ![x₀, y₀] from by simp [curve2D_def, px, py],
      show jetTrunc 2 (jetVec 2 (curve2D px py) t) = ![![x₀, y₀], ![v, w]] from by
        rw [cs_jt, show px t = x₀ from hp0, show py t = y₀ from hq0,
          show deriv px t = v from hp1, show deriv py t = w from hq1],
      hp1, hq1, hp2, hq2, hc, sub_self] at hd; exact hd.symm
  exact (chernSimonsSymmetryPDEs_iff _ _ _ _ _ _).mpr
    ⟨fun x₀ y₀ v w t ↦ by linarith [hev x₀ y₀ v w t 1 0, hev x₀ y₀ v w t 0 0],
     fun x₀ y₀ v w t ↦ by linarith [hev x₀ y₀ v w t 0 1, hev x₀ y₀ v w t 0 0],
     fun x₀ y₀ v w t ↦ by linarith [hev x₀ y₀ v w t 0 0]⟩

/-- Equivalence between `VariationalSymmetryCond2` for all `C³` curves and
`ChernSimonsSymmetryPDEs`. -/
theorem cs_variationalSymmetryCond2_iff_PDEs {lam m : ℝ}
    {η : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)} {ζ : (Fin 2 → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry fun q s ↦ η q s))
    (hζ : ContDiff ℝ 2 (Function.uncurry ζ)) (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    (∀ x y : ℝ → ℝ, ContDiff ℝ 3 x → ContDiff ℝ 3 y →
      VariationalSymmetryCond2 (csLagrangian lam m) η ζ G Set.univ (curve2D x y)) ↔
      ChernSimonsSymmetryPDEs lam m (fun q s ↦ η q s 0) (fun q s ↦ η q s 1) ζ G :=
  ⟨cs_PDEs_of_variationalSymmetryCond2 hη hζ hG, fun hpde x y hx hy ↦
    cs_variationalSymmetryCond2_of_PDEs hη hζ hG hpde Set.univ
      (fun t _ ↦ hx.contDiffAt.of_le (by norm_num)) (fun t _ ↦ hy.contDiffAt.of_le (by norm_num))⟩

/-- Printed left-hand side of the third determining PDE along `(x, y)` at `t`. -/
noncomputable def csEq408LitLHS (lam m : ℝ) (η₁ η₂ ζ : (Fin 2 → ℝ) → ℝ → ℝ) (x y : ℝ → ℝ)
    (t : ℝ) : ℝ := let q := curve2D x y t; let v := deriv x t; let w := deriv y t; m * v * deriv
  (fun s ↦ η₁ (curve2D x y s) s) t + m * w * deriv (fun s ↦ η₂ (curve2D x y s) s) t + (lam / 2)
  * w * csJet2Deriv η₁ q v w t - (lam / 2) * v * csJet2Deriv η₂ q v w t + (m / 2) * (v ^ 2 +
  w ^ 2) * deriv (fun s ↦ ζ (curve2D x y s) s) t
/-- Definitional unfolding of `csEq408LitLHS`. -/
theorem csEq408LitLHS_def (lam m : ℝ) (η₁ η₂ ζ : (Fin 2 → ℝ) → ℝ → ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    csEq408LitLHS lam m η₁ η₂ ζ x y t = let q := curve2D x y t; let v := deriv x t
    let w := deriv y t; m * v * deriv (fun s ↦ η₁ (curve2D x y s) s) t + m * w * deriv (fun s ↦
    η₂ (curve2D x y s) s) t + (lam / 2) * w * csJet2Deriv η₁ q v w t - (lam / 2) * v *
    csJet2Deriv η₂ q v w t + (m / 2) * (v ^ 2 + w ^ 2) * deriv (fun s ↦ ζ (curve2D x y s) s) t :=
  (rfl)
/-- **Erratum**: for `m ≠ 0`, along `(x, y)(t) = (t, 0)` with `ζ = t, η = 0`, the printed third-PDE
left-hand side equals `+m / 2 ≠ -m / 2 = variationalSymmetryLHS2`. -/
theorem cs_eq408_lit_ne_actual {lam m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    csEq408LitLHS lam m (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ s ↦ s) id 0 t = m / 2 ∧
      variationalSymmetryLHS2 (csLagrangian lam m) 0 (fun _ s ↦ s) (curve2D id 0) t = -(m / 2) ∧
      csEq408LitLHS lam m (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ s ↦ s) id 0 t ≠
        variationalSymmetryLHS2 (csLagrangian lam m) 0 (fun _ s ↦ s) (curve2D id 0) t := by
  have h1 : csEq408LitLHS lam m (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ s ↦ s) id 0 t = m / 2 := by
    simp [csEq408LitLHS_def, spacePartial_def]
  have h2 : variationalSymmetryLHS2 (csLagrangian lam m) 0 (fun _ s ↦ s) (curve2D id 0) t =
      -(m / 2) := by
    rw [variationalSymmetryLHS2_def, Fin.sum_univ_two]
    simp [jetVec_apply, curve2D_apply_zero, curve2D_apply_one, iteratedDeriv_one]; ring
  refine ⟨h1, h2, ?_⟩; rw [h1, h2]; intro h; apply hm; linarith

private noncomputable def csODECoeffs (lam m : ℝ) : Fin 5 → ℝ := ![0, 0, (m / lam) ^ 2, 0, 1]
private lemma csDiffOp_eq (lam m : ℝ) (f : ℝ → ℝ) (t : ℝ) : ODE.constCoeffDiffOp 4 (csODECoeffs
    lam m) f t = (m / lam) ^ 2 * iteratedDeriv 2 f t + iteratedDeriv 4 f t := by
  rw [ODE.constCoeffDiffOp_apply, csODECoeffs, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
    Fin.val_one, Fin.val_two, zero_mul, one_mul, zero_add, add_zero]; rfl
private lemma csCharPoly_split (lam m : ℝ) : ODE.constCoeffCharPoly 4 (csODECoeffs lam m) =
    Polynomial.C (csODECoeffs lam m (Fin.last 4)) * (∏ r : Fin 1, (Polynomial.X -
      Polynomial.C ((![0] : Fin 1 → ℝ) r)) ^ ((![2] : Fin 1 → ℕ) r)) *
      ∏ s : Fin 1, ((Polynomial.X - Polynomial.C ((![0] : Fin 1 → ℝ) s)) ^ 2 +
        Polynomial.C ((![|m / lam|] : Fin 1 → ℝ) s ^ 2)) ^ ((![1] : Fin 1 → ℕ) s) := by
  rw [show csODECoeffs lam m (Fin.last 4) = 1 from rfl, ODE.constCoeffCharPoly_def,
    csODECoeffs, Fin.sum_univ_five, Fin.prod_univ_one, Fin.prod_univ_one]
  simp [Fin.isValue, sq_abs]; ring
private lemma cs_sum_idx (g : ((r : Fin 1) × Fin (![2] r)) ⊕ ((s : Fin 1) × Fin (![1] s)) ⊕
    ((s : Fin 1) × Fin (![1] s)) → ℝ) : (∑ idx, g idx) = g (Sum.inr (Sum.inr ⟨0, ⟨0, by
    norm_num⟩⟩)) + g (Sum.inr (Sum.inl ⟨0, ⟨0, by norm_num⟩⟩)) + g (Sum.inl ⟨0, ⟨1, by
    norm_num⟩⟩) + g (Sum.inl ⟨0, ⟨0, by norm_num⟩⟩) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma,
    Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  change (∑ j : Fin 2, g (Sum.inl ⟨0, ⟨j.1, by simp [j.isLt]⟩⟩)) + ((∑ j : Fin 1, g (Sum.inr
    (Sum.inl ⟨0, ⟨j.1, by simp⟩⟩))) + ∑ j : Fin 1, g (Sum.inr (Sum.inr ⟨0, ⟨j.1, by simp⟩⟩))) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]; simp only [Fin.val_zero, Fin.val_one]
  ring

/-- General solution of `f⁽⁴⁾ + (m / λ)² f'' = 0` via `ODE.sinusoidalBasis`. -/
theorem csODE_sol_decomp {lam m : ℝ} (hlam : lam ≠ 0) (hm : m ≠ 0) (f : ℝ → ℝ) :
    ODE.IsConstCoeffSol 4 ![0, 0, (m / lam) ^ 2, 0, 1] f ↔ ∃ a b c d : ℝ, ∀ t : ℝ,
      f t = a * Real.sin (m / lam * t) + b * Real.cos (m / lam * t) + c * t + d := by
  constructor
  · intro hsol; have hc : csODECoeffs lam m (Fin.last 4) ≠ 0 := by simp [csODECoeffs]
    have hρ : Function.Injective (![0] : Fin 1 → ℝ) := fun x y _ ↦ Subsingleton.elim x y
    have hβ : ∀ s : Fin 1, (0 : ℝ) < (![|m / lam|] : Fin 1 → ℝ) s := fun s ↦ by
      fin_cases s; exact abs_pos.mpr (div_ne_zero hm hlam)
    have hαβ : Function.Injective (fun s : Fin 1 ↦ ((![0] : Fin 1 → ℝ) s, (![|m / lam|] :
      Fin 1 → ℝ) s)) := fun x y _ ↦ Subsingleton.elim x y
    let B := ODE.sinusoidalBasis (by decide) hc hρ ![2] hβ hαβ ![1] (csCharPoly_split lam m)
    let g : ODE.constCoeffSolSpace 4 (csODECoeffs lam m) :=
      ⟨f, (ODE.mem_constCoeffSolSpace_iff 4 (csODECoeffs lam m) f).mpr hsol⟩
    let A := B.repr g (Sum.inr (Sum.inr ⟨0, ⟨0, by norm_num⟩⟩))
    let B₀ := B.repr g (Sum.inr (Sum.inl ⟨0, ⟨0, by norm_num⟩⟩))
    let C := B.repr g (Sum.inl ⟨0, ⟨1, by norm_num⟩⟩)
    let D := B.repr g (Sum.inl ⟨0, ⟨0, by norm_num⟩⟩)
    have hsum t : f t = A * Real.sin (|m / lam| * t) + B₀ * Real.cos (|m / lam| * t) + C * t +
        D := by
      have hs := congrArg (fun u : ODE.constCoeffSolSpace 4 (csODECoeffs lam m) ↦
        (u : ℝ → ℝ) t) (B.sum_repr g)
      rw [Submodule.coe_sum, Finset.sum_apply, cs_sum_idx] at hs
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ODE.sinusoidalBasis_apply,
        ODE.sinusoidalFamily_inl, ODE.sinusoidalFamily_inr_inl, ODE.sinusoidalFamily_inr_inr,
        ODE.expMonomial_real, Matrix.cons_val_zero, zero_mul, Real.exp_zero, pow_zero, pow_one,
        mul_one, one_mul, B, g] at hs; exact hs.symm
    rcases le_or_gt 0 (m / lam) with hpos | hneg
    · exact ⟨A, B₀, C, D, fun t ↦ by simpa only [abs_of_nonneg hpos] using hsum t⟩
    · refine ⟨-A, B₀, C, D, fun t ↦ ?_⟩; rw [hsum t, abs_of_neg hneg, show -(m / lam) * t =
        -(m / lam * t) by ring, Real.sin_neg, Real.cos_neg]; ring
  · rintro ⟨a, b, c, d, hform⟩
    rw [show f = _ from funext hform, ODE.isConstCoeffSol_iff]; refine ⟨by fun_prop, fun t ↦ ?_⟩
    obtain ⟨_, hd2, _, hd4⟩ := cs_trig_lin_derivs (m / lam) a b c d
    change ODE.constCoeffDiffOp 4 (csODECoeffs lam m) _ t = 0; rw [csDiffOp_eq, hd2, hd4]; ring

private lemma cs_cubic_coeffs (c₀₀ c₁₀ c₀₁ c₂₀ c₁₁ c₀₂ c₃₀ c₂₁ c₁₂ c₀₃ : ℝ)
    (h : ∀ v w : ℝ, c₀₀ + c₁₀ * v + c₀₁ * w + c₂₀ * v ^ 2 + c₁₁ * v * w + c₀₂ * w ^ 2 +
      c₃₀ * v ^ 3 + c₂₁ * v ^ 2 * w + c₁₂ * v * w ^ 2 + c₀₃ * w ^ 3 = 0) : c₀₀ = 0 ∧ c₁₀ = 0 ∧
    c₀₁ = 0 ∧ c₂₀ = 0 ∧ c₁₁ = 0 ∧ c₀₂ = 0 ∧ c₃₀ = 0 ∧ c₂₁ = 0 ∧ c₁₂ = 0 ∧ c₀₃ = 0 := by
  have h00 := h 0 0; have h10 := h 1 0; have hm0 := h (-1) 0; have h20 := h 2 0; have h01 := h 0 1
  have h0m := h 0 (-1); have h02 := h 0 2; have h11 := h 1 1; have hm1 := h (-1) 1
  have h1m := h 1 (-1); norm_num at h00 h10 hm0 h20 h01 h0m h02 h11 hm1 h1m; exact ⟨h00,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩
private lemma cs_solve_linear_coeffs {lam m α₁ α₂ β₁ : ℝ} (hm : m ≠ 0)
    {a₁ b₁ a₂ b₂ Z : ℝ → ℝ} (ha₁ : ContDiff ℝ 2 a₁) (hb₁ : ContDiff ℝ 2 b₁)
    (ha₂ : ContDiff ℝ 2 a₂) (hb₂ : ContDiff ℝ 2 b₂) (hZ : ContDiff ℝ 2 Z)
    (hE1 : ∀ t, a₁ t + b₂ t = 2 * deriv Z t)
    (hE2 : ∀ t, m * a₁ t - (3 / 2 : ℝ) * lam * deriv a₂ t - (m / 2) * deriv Z t = 0)
    (hE3 : ∀ t, m * b₂ t + (3 / 2 : ℝ) * lam * deriv b₁ t - (m / 2) * deriv Z t = 0)
    (hE4 : ∀ t, m * (b₁ t + a₂ t) + (3 / 2 : ℝ) * lam * (deriv a₁ t - deriv b₂ t) = 0)
    (hB2 : ∀ t, m * deriv a₂ t + lam * iteratedDeriv 2 a₁ t = α₂)
    (hB3 : ∀ t, m * deriv b₁ t - lam * iteratedDeriv 2 b₂ t = β₁)
    (hB1 : ∀ t, m * deriv a₁ t - lam * iteratedDeriv 2 a₂ t = α₁) (hS : β₁ = α₂) :
    (∀ t, Z t = Z 0) ∧ (∀ t, a₁ t = 0) ∧ (∀ t, b₂ t = 0) ∧ (∀ t, a₂ t = a₂ 0) ∧
      (∀ t, b₁ t = -a₂ 0) := by
  have hdE4 t : m * (deriv b₁ t + deriv a₂ t) + (3 / 2 : ℝ) * lam * (iteratedDeriv 2 a₁ t -
      iteratedDeriv 2 b₂ t) = 0 := cs_deriv_eq_const 0 t ((((cs_hd1 hb₁).fun_add
    (cs_hd1 ha₂)).const_mul m).fun_add (((cs_hd_deriv ha₁.contDiffAt le_rfl).fun_sub
    (cs_hd_deriv hb₂.contDiffAt le_rfl)).const_mul ((3 / 2 : ℝ) * lam))) hE4
  have hsum t : m * (deriv a₂ t + deriv b₁ t) = 6 * α₂ := by linarith [hB2 t, hB3 t, hdE4 t]
  have hu t : m ^ 2 * (a₁ t - b₂ t) = 9 * lam * α₂ := by
    have h12 : m * (a₁ t - b₂ t) - (3 / 2 : ℝ) * lam * (deriv a₂ t + deriv b₁ t) = 0 := by
      linarith [hE2 t, hE3 t]
    linear_combination m * h12 + (3 / 2 * lam) * hsum t
  have hdiff2 t : iteratedDeriv 2 a₁ t - iteratedDeriv 2 b₂ t = 0 := by
    rw [← iteratedDeriv_fun_sub ha₁.contDiffAt hb₂.contDiffAt, (show (fun s ↦ a₁ s - b₂ s) =
      fun _ ↦ (9 * lam * α₂) / m ^ 2 from funext fun s ↦ eq_div_of_mul_eq (pow_ne_zero 2 hm) (by
      linarith [hu s])), iteratedDeriv_const]; simp
  have hα₂ : α₂ = 0 := by
    have hb2 := hB2 0; rw [sub_eq_zero.mp (hdiff2 0)] at hb2; linarith [hsum 0, hb2, hB3 0, hS]
  have ha₁b₂ t : a₁ t = b₂ t := sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hu t, hα₂,
    mul_zero])).resolve_left (pow_ne_zero 2 hm))
  have hd_a₂ t : 3 * lam * deriv a₂ t = m * a₁ t := by
    have hZ' : deriv Z t = a₁ t := by linarith [hE1 t, ha₁b₂ t]
    have h2 := hE2 t; rw [hZ'] at h2; linarith
  have hdd_a₂ t : 3 * lam * iteratedDeriv 2 a₂ t = m * deriv a₁ t := cs_deriv_eq t
    ((cs_hd_deriv ha₂.contDiffAt le_rfl).const_mul (3 * lam)) ((cs_hd1 ha₁).const_mul m) hd_a₂
  have hd_a₁_const : deriv a₁ = fun _ ↦ 3 * α₁ / (2 * m) := funext fun t ↦ by
    have h : 2 * m * deriv a₁ t = 3 * α₁ := by linarith [hB1 t, hdd_a₂ t]
    field_simp [hm]; linarith
  have hdd_a₁ t : iteratedDeriv 2 a₁ t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_a₁_const, deriv_const]
  have hda20 t : deriv a₂ t = 0 := (mul_eq_zero.mp (by
    have h := hB2 t; rw [hdd_a₁ t, hα₂, mul_zero, add_zero] at h; exact h)).resolve_left hm
  have ha₁0 t : a₁ t = 0 := (mul_eq_zero.mp (by
    have h := hd_a₂ t; rw [hda20 t, mul_zero] at h; exact h.symm)).resolve_left hm
  have hb₂0 t : b₂ t = 0 := by rw [← ha₁b₂ t, ha₁0 t]
  have hZ0 t : Z t = Z 0 := cs_const_of_hd0 (fun s ↦ (cs_hd1 hZ).congr_deriv (by
    linarith [hE1 s, ha₁0 s, hb₂0 s])) t 0
  have ha₂0 t : a₂ t = a₂ 0 := cs_const_of_hd0 (fun s ↦ (cs_hd1 ha₂).congr_deriv (hda20 s)) t 0
  refine ⟨hZ0, ha₁0, hb₂0, ha₂0, fun t ↦ ?_⟩; have hE4' := hE4 t
  rw [show deriv a₁ t = 0 from by rw [show a₁ = fun _ ↦ 0 from funext ha₁0, deriv_const],
    show deriv b₂ t = 0 from by rw [show b₂ = fun _ ↦ 0 from funext hb₂0, deriv_const], ha₂0 t]
    at hE4'; linarith [(mul_eq_zero.mp (by linarith : m * (b₁ t + a₂ 0) = 0)).resolve_left hm]
private lemma cs_solve_f_ode {lam m γ₁ γ₂ : ℝ} (hlam : lam ≠ 0) (hm : m ≠ 0) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hF1 : ∀ t, m * deriv f₁ t - lam * iteratedDeriv 2 f₂ t = γ₁)
    (hF2 : ∀ t, m * deriv f₂ t + lam * iteratedDeriv 2 f₁ t = γ₂) :
    ∃ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ, γ₁ = m * c₅ ∧ γ₂ = m * c₇ ∧
      (∀ t, f₁ t = c₃ * Real.sin (m / lam * t) + c₄ * Real.cos (m / lam * t) + c₅ * t + c₆) ∧
      ∀ t, f₂ t = -c₃ * Real.cos (m / lam * t) + c₄ * Real.sin (m / lam * t) + c₇ * t + c₈ := by
  have heq₁ t : iteratedDeriv 2 f₁ t = (γ₂ - m * deriv f₂ t) / lam := by
    have h := hF2 t; field_simp [hlam]; linarith
  have heq₂ t : iteratedDeriv 2 f₂ t = (m * deriv f₁ t - γ₁) / lam := by
    have h := hF1 t; field_simp [hlam]; linarith
  have hdf₂ : ContDiff ℝ 1 (deriv f₂) := ((contDiff_succ_iff_deriv (n := 1)).mp hf₂).2.2
  have hf₁_cd3 : ContDiff ℝ 3 f₁ := cs_cd_of_it2 1 hf₁ heq₁ (by fun_prop)
  have hdf₁_2 : ContDiff ℝ 2 (deriv f₁) := ((contDiff_succ_iff_deriv (n := 2)).mp hf₁_cd3).2.2
  have hf₂_cd4 : ContDiff ℝ 4 f₂ := cs_cd_of_it2 2 hf₂ heq₂ (by fun_prop)
  have hdf₂_2 : ContDiff ℝ 2 (deriv f₂) :=
    ((contDiff_succ_iff_deriv (n := 3)).mp hf₂_cd4).2.2.of_le (by norm_num)
  have hf₁_cd4 : ContDiff ℝ 4 f₁ := cs_cd_of_it2 2 hf₁ heq₁ (by fun_prop)
  have hdF1 t : m * iteratedDeriv 2 f₁ t - lam * iteratedDeriv 3 f₂ t = 0 := cs_deriv_eq_const
    γ₁ t (((cs_hd_deriv (hf₁_cd4.contDiffAt (x := t)) (by norm_num)).const_mul m).fun_sub
    ((cs_hd_it (hf₂_cd4.contDiffAt (x := t)) (by norm_num)).const_mul lam)) hF1
  have hdF2 t : m * iteratedDeriv 2 f₂ t + lam * iteratedDeriv 3 f₁ t = 0 := cs_deriv_eq_const
    γ₂ t (((cs_hd_deriv (hf₂_cd4.contDiffAt (x := t)) (by norm_num)).const_mul m).fun_add
    ((cs_hd_it (hf₁_cd4.contDiffAt (x := t)) (by norm_num)).const_mul lam)) hF2
  have hddF2 t : m * iteratedDeriv 3 f₂ t + lam * iteratedDeriv 4 f₁ t = 0 := cs_deriv_eq_const 0
    t (((cs_hd_it (hf₂_cd4.contDiffAt (x := t)) (by norm_num)).const_mul m).fun_add ((cs_hd_it
    (hf₁_cd4.contDiffAt (x := t)) le_rfl).const_mul lam)) hdF2
  obtain ⟨c₃, c₄, c₅, c₆, hf₁_eq⟩ := (csODE_sol_decomp hlam hm f₁).mp ((ODE.isConstCoeffSol_iff 4
    ![0, 0, (m / lam) ^ 2, 0, 1] f₁).mpr ⟨hf₁_cd4.of_le (by norm_num), fun t ↦ by
      change ODE.constCoeffDiffOp 4 (csODECoeffs lam m) f₁ t = 0; rw [csDiffOp_eq]
      have hc : m ^ 2 * iteratedDeriv 2 f₁ t + lam ^ 2 * iteratedDeriv 4 f₁ t = 0 := by
        linear_combination m * hdF1 t + lam * hddF2 t
      field_simp [hlam]; rw [mul_zero]; exact hc⟩)
  set om := m / lam; obtain ⟨hf₁d1, hf₁d2, _, _⟩ := cs_trig_lin_derivs om c₃ c₄ c₅ c₆
  rw [show (fun s ↦ c₃ * Real.sin (om * s) + c₄ * Real.cos (om * s) + c₅ * s + c₆) = f₁ from
    (funext hf₁_eq).symm] at hf₁d1 hf₁d2
  let c₇ := γ₂ / m; let c₈ := f₂ 0 + c₃
  have hf₂_eq t : f₂ t = -c₃ * Real.cos (om * t) + c₄ * Real.sin (om * t) + c₇ * t + c₈ := by
    have hdiff := cs_const_of_hd0 (f := fun s ↦ f₂ s - (c₄ * Real.sin (om * s) + (-c₃) * Real.cos
      (om * s) + c₇ * s + c₈)) (fun s ↦ by
      have hd2 : deriv f₂ s = c₃ * om * Real.sin (om * s) + c₄ * om * Real.cos (om * s) + c₇ := by
        have h := hF2 s; rw [congrFun hf₁d2 s] at h; refine mul_left_cancel₀ hm ?_
        dsimp only [c₇, om] at h ⊢; field_simp [hm, hlam] at h ⊢; linarith
      exact ((cs_hd1 hf₂).sub (cs_hasDerivAt_trig_lin om c₄ (-c₃) c₇ c₈ s)).congr_deriv
        (by rw [hd2]; ring)) t 0
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, add_zero, zero_add, c₈] at hdiff; linarith
  obtain ⟨_, hf₂d2, _, _⟩ := cs_trig_lin_derivs om c₄ (-c₃) c₇ c₈
  rw [show (fun s ↦ c₄ * Real.sin (om * s) + (-c₃) * Real.cos (om * s) + c₇ * s + c₈) = f₂ from
    funext fun s ↦ by rw [hf₂_eq s]; ring] at hf₂d2
  refine ⟨c₃, c₄, c₅, c₆, c₇, c₈, ?_, by dsimp only [c₇]; field_simp [hm], hf₁_eq, hf₂_eq⟩
  have h := hF1 0; rw [congrFun hf₁d1 0, congrFun hf₂d2 0] at h; simp only [mul_zero, Real.cos_zero,
    Real.sin_zero, mul_one, sub_zero] at h; dsimp only [om] at h; field_simp [hlam] at h
  exact mul_left_cancel₀ hlam (by linear_combination -h)
private lemma cs_deriv_lin0 (f : ℝ → ℝ) (a b : ℝ) (h : ∀ u, f u = u * a + b) : deriv f 0 = a := by
  rw [funext h]; exact (((hasDerivAt_id' 0).mul_const a).add_const b).deriv.trans (by ring)
private lemma cs_hd_sp_dt {f : (Fin 2 → ℝ) → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (k : Fin 2) (q : Fin 2 → ℝ) (t : ℝ) : HasDerivAt (fun u ↦ deriv (f (Function.update q k u) ·)
    t) (deriv (spacePartial f k q ·) t) (q k) := (hasDerivAt_spacePartial_update
  (contDiffAt_timeDeriv_space (m := 1) (hf.contDiffAt (x := (q, t)))) k).congr_deriv
  (spacePartial_timeDeriv hf.contDiffAt k)

/-- Full necessity classification of variational symmetries for `csLagrangian lam m` (`lam ≠ 0`,
`m ≠ 0`): every `C²` variational symmetry `(η, ζ, G)` on all `C³` curves lies in the
8-parameter family `(csEta, csZeta, csGauge + c₀)`. -/
theorem csSymmetry_classification {lam m : ℝ} (hlam : lam ≠ 0) (hm : m ≠ 0)
    {η : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)} {ζ : (Fin 2 → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin 2 → ℝ) → ℝ → ℝ} (hη : ContDiff ℝ 2 (Function.uncurry fun q s ↦ η q s))
    (hζ : ContDiff ℝ 2 (Function.uncurry ζ)) (hG : ContDiff ℝ 2 (Function.uncurry G))
    (hsym : ∀ x y : ℝ → ℝ, ContDiff ℝ 3 x → ContDiff ℝ 3 y →
      VariationalSymmetryCond2 (csLagrangian lam m) η ζ G Set.univ (curve2D x y)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ, ζ = csZeta c₁ ∧ η = csEta lam m c₂ c₃ c₄ c₅ c₆ c₇ c₈ ∧
      ∀ (J : Fin 2 → Fin 2 → ℝ) (t : ℝ), G J t = csGauge lam m c₃ c₄ c₅ c₇ J t + c₀ := by
  let η₁ : (Fin 2 → ℝ) → ℝ → ℝ := fun q s ↦ η q s 0
  let η₂ : (Fin 2 → ℝ) → ℝ → ℝ := fun q s ↦ η q s 1
  have hη₁ : ContDiff ℝ 2 (Function.uncurry η₁) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hη
  have hη₂ : ContDiff ℝ 2 (Function.uncurry η₂) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp hη
  obtain ⟨hp1, hp2, hp3⟩ := (chernSimonsSymmetryPDEs_iff _ _ _ _ _ _).mp
    (cs_PDEs_of_variationalSymmetryCond2 hη hζ (hG.of_le one_le_two) hsym)
  have hS_G (x₀ y₀ v w t : ℝ) : let q := ![x₀, y₀]; lam * (spacePartial η₁ 0 q t + spacePartial
      η₂ 1 q t - 2 * deriv (ζ q ·) t) - 3 * lam * spacePartial ζ 0 q t * v - 3 * lam *
      spacePartial ζ 1 q t * w = 0 := by
    intro q; have hcm := jetPartial_comm (hG.contDiffAt (x := (![q, ![v, w]], t))) 1 1 0 1
    have hLf u : jetPartial G 1 0 (patchJet ![q, ![v, w]] 1 1 u) t = u * ((lam / 2) *
        (spacePartial η₂ 1 q t + spacePartial η₁ 0 q t) - lam * (v * spacePartial ζ 0 q t +
        deriv (ζ q ·) t)) + (-lam * spacePartial ζ 1 q t) * u ^ 2 + (lam / 2) * deriv (η₂ q ·)
        t := by rw [cs_pj11]; dsimp; rw [← hp1 x₀ y₀ v u t, csTotalDeriv_def]; ring
    have hRf u : jetPartial G 1 1 (patchJet ![q, ![v, w]] 1 0 u) t = u * (-(lam / 2) *
        (spacePartial η₁ 0 q t + spacePartial η₂ 1 q t) + lam * (w * spacePartial ζ 1 q t +
        deriv (ζ q ·) t)) + (lam * spacePartial ζ 0 q t) * u ^ 2 +
        (-(lam / 2) * deriv (η₁ q ·) t) := by
      rw [cs_pj10]; dsimp; rw [← hp2 x₀ y₀ u w t, csTotalDeriv_def]; ring
    rw [jetPartial_def, funext hLf, cs_quad_deriv, jetPartial_def, funext hRf, cs_quad_deriv]
      at hcm; dsimp at hcm; linarith
  have hζ0 q t : spacePartial ζ 0 q t = 0 := by
    have h0 := hS_G (q 0) (q 1) 0 0 t; have h1 := hS_G (q 0) (q 1) 1 0 t; rw [fin2_eta] at h0 h1
    exact mul_left_cancel₀ (a := 3 * lam) (mul_ne_zero (by norm_num) hlam)
      (by linear_combination h0 - h1)
  have hζ1 q t : spacePartial ζ 1 q t = 0 := by
    have h0 := hS_G (q 0) (q 1) 0 0 t; have h1 := hS_G (q 0) (q 1) 0 1 t; rw [fin2_eta] at h0 h1
    exact mul_left_cancel₀ (a := 3 * lam) (mul_ne_zero (by norm_num) hlam)
      (by linear_combination h0 - h1)
  let Z : ℝ → ℝ := fun t ↦ ζ 0 t
  have hZ_cd : ContDiff ℝ 2 Z := hζ.comp (contDiff_const.prodMk contDiff_id)
  have hζ_eq q t : ζ q t = Z t := by
    simpa using cs_spaceDeriv_eq_of_affine (hζ.of_le one_le_two) hζ0 hζ1 (fun _ ↦ rfl) q t
  have hdiv q t : spacePartial η₁ 0 q t + spacePartial η₂ 1 q t = 2 * deriv Z t := by
    have h := hS_G (q 0) (q 1) 0 0 t; dsimp only at h; rw [fin2_eta, hζ0, hζ1, show (ζ q ·) = Z
      from funext (hζ_eq q)] at h; exact mul_left_cancel₀ hlam (by linear_combination h)
  let B : (Fin 2 → ℝ) → ℝ → ℝ := fun q t ↦ G ![q, ![0, 0]] t
  have hB_cd : ContDiff ℝ 2 (Function.uncurry B) := hG.comp ((contDiff_pi.2 fun k ↦ by
    fin_cases k <;> [exact contDiff_fst; exact contDiff_const]).prodMk contDiff_snd)
  have hG_eq q v w t : G ![q, ![v, w]] t = (lam / 2) * deriv (η₂ q ·) t * v - (lam / 2) *
      deriv (η₁ q ·) t * w + B q t := by
    let g : (Fin 2 → ℝ) → ℝ → ℝ := fun p _ ↦ G ![q, p] t
    have hg_cd : ContDiff ℝ 1 (Function.uncurry g) := (hG.of_le one_le_two).comp ((contDiff_pi.2
      fun k ↦ by fin_cases k <;> [exact contDiff_const; exact contDiff_fst]).prodMk contDiff_const)
    have h0 p s : spacePartial g 0 p s = (lam / 2) * deriv (η₂ q ·) t := by
      have h1 := hp1 (q 0) (q 1) (p 0) (p 1) t; dsimp only at h1; rw [fin2_eta, fin2_eta] at h1
      rw [spacePartial_def, show (fun u ↦ g (Function.update p 0 u) s) = fun u ↦ G (patchJet
        ![q, p] 1 0 u) t from funext fun u ↦ by dsimp [g]; rw [cs_upd0, cs_pj10], show p 0 =
        ![q, p] 1 0 from rfl, ← jetPartial_def, ← h1, csTotalDeriv_def, hζ0, hζ1, show (ζ q ·) = Z
        from funext (hζ_eq q)]; linear_combination ((lam / 2) * p 1) * hdiv q t
    have h1 p s : spacePartial g 1 p s = -(lam / 2) * deriv (η₁ q ·) t := by
      have h2 := hp2 (q 0) (q 1) (p 0) (p 1) t; dsimp only at h2; rw [fin2_eta, fin2_eta] at h2
      rw [spacePartial_def, show (fun u ↦ g (Function.update p 1 u) s) = fun u ↦ G (patchJet
        ![q, p] 1 1 u) t from funext fun u ↦ by dsimp [g]; rw [cs_upd1, cs_pj11], show p 1 =
        ![q, p] 1 1 from rfl, ← jetPartial_def, ← h2, csTotalDeriv_def, hζ0, hζ1, show (ζ q ·) = Z
        from funext (hζ_eq q)]; linear_combination (-(lam / 2) * p 0) * hdiv q t
    exact (cs_spaceDeriv_eq_of_affine hg_cd h0 h1 (fun _ ↦ rfl) ![v, w] 0).trans (by
      simp [g, B, show (![0, 0] : Fin 2 → ℝ) = 0 from fin2_eta 0]; ring)
  have hGx (k : Fin 2) q v w t : jetPartial G 0 k ![q, ![v, w]] t = (lam / 2) * deriv
      (spacePartial η₂ k q ·) t * v - (lam / 2) * deriv (spacePartial η₁ k q ·) t * w +
      spacePartial B k q t := by
    have hpj u : patchJet ![q, ![v, w]] 0 k u = ![Function.update q k u, ![v, w]] := by
      ext j i; fin_cases j <;> simp [patchJet_apply, Function.update_apply, eq_comm]
    rw [jetPartial_def, show (fun u ↦ G (patchJet ![q, ![v, w]] 0 k u) t) = fun u ↦ (lam / 2) *
      deriv (fun s ↦ η₂ (Function.update q k u) s) t * v - (lam / 2) * deriv (fun s ↦ η₁
      (Function.update q k u) s) t * w + B (Function.update q k u) t from funext fun u ↦ by
      rw [hpj u, hG_eq]]
    exact ((((cs_hd_sp_dt hη₂ k q t).const_mul (lam / 2)).mul_const v).fun_sub (((cs_hd_sp_dt
      hη₁ k q t).const_mul (lam / 2)).mul_const w)).fun_add (hasDerivAt_spacePartial_update
      ((hB_cd.of_le one_le_two).contDiffAt (x := (q, t))) k) |>.deriv
  have hGt q v w t : timePartial G ![q, ![v, w]] t = (lam / 2) * iteratedDeriv 2 (η₂ q ·) t * v -
      (lam / 2) * iteratedDeriv 2 (η₁ q ·) t * w + deriv (B q ·) t := by
    rw [timePartial_def, show (fun s ↦ G ![q, ![v, w]] s) = fun s ↦ (lam / 2) * deriv (η₂ q ·) s
      * v - (lam / 2) * deriv (η₁ q ·) s * w + B q s from funext (hG_eq q v w)]
    exact (((((cs_hd_deriv (hη₂.contDiffAt.comp t (contDiffAt_const.prodMk contDiffAt_id))
      le_rfl).const_mul (lam / 2)).mul_const v).fun_sub (((cs_hd_deriv (hη₁.contDiffAt.comp t
      (contDiffAt_const.prodMk contDiffAt_id)) le_rfl).const_mul (lam / 2)).mul_const w)).fun_add
      (((hB_cd.of_le one_le_two).contDiffAt.comp t (contDiffAt_const.prodMk
      contDiffAt_id)).differentiableAt one_ne_zero).hasDerivAt).deriv
  have hPoly q t := cs_cubic_coeffs (-deriv (B q ·) t) (m * deriv (η₁ q ·) t - lam * iteratedDeriv
    2 (η₂ q ·) t - spacePartial B 0 q t) (m * deriv (η₂ q ·) t + lam * iteratedDeriv 2 (η₁ q ·) t
    - spacePartial B 1 q t) (m * spacePartial η₁ 0 q t - (3 / 2 : ℝ) * lam * deriv (spacePartial
    η₂ 0 q ·) t - (m / 2) * deriv Z t) (m * (spacePartial η₁ 1 q t + spacePartial η₂ 0 q t) + (3 /
    2 : ℝ) * lam * (deriv (spacePartial η₁ 0 q ·) t - deriv (spacePartial η₂ 1 q ·) t)) (m *
    spacePartial η₂ 1 q t + (3 / 2 : ℝ) * lam * deriv (spacePartial η₁ 1 q ·) t - (m / 2) * deriv
    Z t) (-(lam / 2) * spacePartial (spacePartial η₂ 0) 0 q t) ((lam / 2) * (spacePartial
    (spacePartial η₁ 0) 0 q t - 2 * spacePartial (spacePartial η₂ 0) 1 q t)) ((lam / 2) * (2 *
    spacePartial (spacePartial η₁ 0) 1 q t - spacePartial (spacePartial η₂ 1) 1 q t)) ((lam / 2) *
    spacePartial (spacePartial η₁ 1) 1 q t) (fun v w ↦ by
      have h := hp3 (q 0) (q 1) v w t; dsimp only at h; rw [fin2_eta, hGx 0, hGx 1, hGt] at h
      rw [show csTotalDeriv ζ q v w t = deriv Z t from by
          rw [csTotalDeriv_def, hζ0, hζ1, show (ζ q ·) = Z from funext (hζ_eq q)]; ring,
        csTotalDeriv_def, csTotalDeriv_def, csJet2Deriv_def, csJet2Deriv_def] at h
      linear_combination h)
  have h2nd q t : (∀ k₁ k₂ : Fin 2, spacePartial (spacePartial η₁ k₁) k₂ q t = 0) ∧
      ∀ k₁ k₂ : Fin 2, spacePartial (spacePartial η₂ k₁) k₂ q t = 0 := by
    obtain ⟨_, _, _, _, _, _, h30, h21, h12, h03⟩ := hPoly q t
    have hlam2 : lam / 2 ≠ 0 := div_ne_zero hlam two_ne_zero
    have he2xx := mul_left_cancel₀ (neg_ne_zero.mpr hlam2) (h30.trans (mul_zero _).symm)
    have he1yy := mul_left_cancel₀ hlam2 (h03.trans (mul_zero _).symm)
    have h21' := mul_left_cancel₀ hlam2 (h21.trans (mul_zero _).symm)
    have h12' := mul_left_cancel₀ hlam2 (h12.trans (mul_zero _).symm)
    have hE (k : Fin 2) : spacePartial (spacePartial η₁ 0) k q t + spacePartial (spacePartial η₂
        1) k q t = 0 := cs_deriv_eq_const (2 * deriv Z t) (q k) ((hasDerivAt_spacePartial_update
      (contDiffAt_spacePartial (m := 1) (hη₁.contDiffAt (x := (q, t))) 0) k).fun_add
      (hasDerivAt_spacePartial_update (contDiffAt_spacePartial (m := 1) (hη₂.contDiffAt (x := (q,
      t))) 1) k)) (fun u ↦ hdiv (Function.update q k u) t)
    have hE0 := hE 0; have hE1 := hE 1; rw [← spacePartial_comm hη₂.contDiffAt 0 1] at hE0
    refine ⟨fun k₁ k₂ ↦ ?_, fun k₁ k₂ ↦ ?_⟩ <;> fin_cases k₁ <;> fin_cases k₂ <;> dsimp
    · linarith [h21', hE0]
    · linarith [h12', hE1]
    · rw [spacePartial_comm hη₁.contDiffAt 1 0]; linarith [h12', hE1]
    · exact he1yy
    · exact he2xx
    · linarith [h21', hE0]
    · rw [spacePartial_comm hη₂.contDiffAt 1 0]; linarith [h21', hE0]
    · linarith [h12', hE1]
  let a₁ := fun t ↦ η₁ ![1, 0] t - η₁ 0 t; let b₁ := fun t ↦ η₁ ![0, 1] t - η₁ 0 t
  let f₁ := fun t ↦ η₁ 0 t; let a₂ := fun t ↦ η₂ ![1, 0] t - η₂ 0 t
  let b₂ := fun t ↦ η₂ ![0, 1] t - η₂ 0 t; let f₂ := fun t ↦ η₂ 0 t
  obtain ⟨ha₁_cd, hb₁_cd, hf₁_cd, hsp10, hsp11, hη₁_eq, hη₁_d, hη₁_d2⟩ :=
    cs_affine_decomp hη₁ (fun k₁ k₂ p s ↦ (h2nd p s).1 k₁ k₂)
  obtain ⟨ha₂_cd, hb₂_cd, hf₂_cd, hsp20, hsp21, hη₂_eq, hη₂_d, hη₂_d2⟩ :=
    cs_affine_decomp hη₂ (fun k₁ k₂ p s ↦ (h2nd p s).2 k₁ k₂)
  have hB_t q t : B q t = B q 0 := cs_const_of_hd0 (fun s ↦ (cs_hd1 (hB_cd.comp
    (contDiff_const.prodMk contDiff_id))).congr_deriv (by
      change deriv (fun x ↦ B q x) s = 0; linarith [(hPoly q s).1])) t 0
  have hBx_t (k : Fin 2) q t : spacePartial B k q t = spacePartial B k q 0 := by
    rw [spacePartial_def, spacePartial_def]
    exact congrArg (deriv · (q k)) (funext fun u ↦ hB_t (Function.update q k u) t)
  let γ₁ := spacePartial B 0 0 0; let α₁ := spacePartial B 0 ![1, 0] 0 - γ₁
  let β₁ := spacePartial B 0 ![0, 1] 0 - γ₁
  let γ₂ := spacePartial B 1 0 0; let α₂ := spacePartial B 1 ![1, 0] 0 - γ₂
  have hP1 q t : q 0 * (m * deriv a₁ t - lam * iteratedDeriv 2 a₂ t) + q 1 * (m * deriv b₁ t -
      lam * iteratedDeriv 2 b₂ t) + (m * deriv f₁ t - lam * iteratedDeriv 2 f₂ t) =
      spacePartial B 0 q 0 := by
    have h := (hPoly q t).2.1; rw [hη₁_d, hη₂_d2, hBx_t] at h; linarith
  have hP2 q t : q 0 * (m * deriv a₂ t + lam * iteratedDeriv 2 a₁ t) + q 1 * (m * deriv b₂ t +
      lam * iteratedDeriv 2 b₁ t) + (m * deriv f₂ t + lam * iteratedDeriv 2 f₁ t) =
      spacePartial B 1 q 0 := by
    have h := (hPoly q t).2.2.1; rw [hη₂_d, hη₁_d2, hBx_t] at h; linarith
  have hF1 t : m * deriv f₁ t - lam * iteratedDeriv 2 f₂ t = γ₁ := by simpa [γ₁] using hP1 0 t
  have hB1 t : m * deriv a₁ t - lam * iteratedDeriv 2 a₂ t = α₁ := by
    have h := hP1 ![1, 0] t; dsimp at h; linarith [hF1 t]
  have hB3 t : m * deriv b₁ t - lam * iteratedDeriv 2 b₂ t = β₁ := by
    have h := hP1 ![0, 1] t; dsimp at h; linarith [hF1 t]
  have hF2 t : m * deriv f₂ t + lam * iteratedDeriv 2 f₁ t = γ₂ := by simpa [γ₂] using hP2 0 t
  have hB2 t : m * deriv a₂ t + lam * iteratedDeriv 2 a₁ t = α₂ := by
    have h := hP2 ![1, 0] t; dsimp at h; linarith [hF2 t]
  have hS : β₁ = α₂ := by
    have hL : spacePartial (spacePartial B 0) 1 0 0 = β₁ := by
      rw [spacePartial_def]; refine cs_deriv_lin0 _ β₁ γ₁ fun u ↦ ?_; have h := hP1 ![0, u] 0
      rw [show Function.update (0 : Fin 2 → ℝ) 1 u = ![0, u] by rw [cs_upd1]; simp] at *
      dsimp at h; rw [hB3 0, hF1 0] at h; linarith
    have hR : spacePartial (spacePartial B 1) 0 0 0 = α₂ := by
      rw [spacePartial_def]; refine cs_deriv_lin0 _ α₂ γ₂ fun u ↦ ?_; have h := hP2 ![u, 0] 0
      rw [show Function.update (0 : Fin 2 → ℝ) 0 u = ![u, 0] by rw [cs_upd0]; simp] at *
      dsimp at h; rw [hB2 0, hF2 0] at h; linarith
    rw [← hL, ← hR, spacePartial_comm hB_cd.contDiffAt 0 1]
  obtain ⟨hZ0, ha₁0, hb₂0, ha₂0, hb₁0⟩ := cs_solve_linear_coeffs hm ha₁_cd hb₁_cd ha₂_cd hb₂_cd
    hZ_cd (fun t ↦ by have h := hdiv 0 t; rw [hsp10, hsp21] at h; exact h) (fun t ↦ by
      have h := (hPoly 0 t).2.2.2.1; rw [hsp10, funext hsp20] at h; exact h) (fun t ↦ by
      have h := (hPoly 0 t).2.2.2.2.2.1; rw [hsp21, funext hsp11] at h; exact h) (fun t ↦ by
      have h := (hPoly 0 t).2.2.2.2.1; rw [hsp11, hsp20, funext hsp10, funext hsp21] at h; exact h)
    hB2 hB3 hB1 hS
  obtain ⟨c₃, c₄, c₅, c₆, c₇, c₈, hγ₁, hγ₂, hf₁_eq, hf₂_eq⟩ :=
    cs_solve_f_ode hlam hm hf₁_cd hf₂_cd hF1 hF2
  have ha₁f : a₁ = fun _ ↦ 0 := funext ha₁0
  have hb₁f : b₁ = fun _ ↦ -(η₂ ![1, 0] 0 - η₂ 0 0) := funext hb₁0
  have ha₂f : a₂ = fun _ ↦ η₂ ![1, 0] 0 - η₂ 0 0 := funext ha₂0
  have hb₂f : b₂ = fun _ ↦ 0 := funext hb₂0
  have hB0_eq q t : spacePartial B 0 q t = m * c₅ := by
    rw [hBx_t 0 q t]; have h := hP1 q t; rw [ha₁f, hb₁f, ha₂f, hb₂f] at h
    simp only [deriv_const, iteratedDeriv_const, two_ne_zero, ↓reduceIte, mul_zero] at h
    linarith [hF1 t, hγ₁]
  have hB1_eq q t : spacePartial B 1 q t = m * c₇ := by
    rw [hBx_t 1 q t]; have h := hP2 q t; rw [ha₁f, hb₁f, ha₂f, hb₂f] at h
    simp only [deriv_const, iteratedDeriv_const, two_ne_zero, ↓reduceIte, mul_zero] at h
    linarith [hF2 t, hγ₂]
  have hB_eq q t : B q t = m * c₅ * q 0 + m * c₇ * q 1 + B 0 0 :=
    cs_spaceDeriv_eq_of_affine (hB_cd.of_le one_le_two) hB0_eq hB1_eq (fun s ↦ hB_t 0 s) q t
  refine ⟨B 0 0, Z 0, -(η₂ ![1, 0] 0 - η₂ 0 0), c₃, c₄, c₅, c₆, c₇, c₈, ?_, ?_, fun J t ↦ ?_⟩
  · ext q t; simp [hζ_eq q t, hZ0 t]
  · ext q t i; fin_cases i <;> dsimp <;> [change η₁ q t = _; change η₂ q t = _]
    · rw [hη₁_eq q t]; dsimp only; rw [ha₁0 t, hb₁0 t, hf₁_eq t, csEta_apply_zero]; ring
    · rw [hη₂_eq q t]; dsimp only; rw [ha₂0 t, hb₂0 t, hf₂_eq t, csEta_apply_one]; ring
  · dsimp only [a₁, b₁, a₂, b₂] at ha₁f hb₁f ha₂f hb₂f; rw [show J = ![J 0, ![J 1 0, J 1 1]] from
      by ext k i; fin_cases k <;> fin_cases i <;> rfl, hG_eq (J 0) (J 1 0) (J 1 1) t, csGauge_apply,
      hη₁_d, hη₂_d, hB_eq (J 0) t, ha₁f, hb₁f, ha₂f, hb₂f]
    simp only [deriv_const, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show η₁ 0 = fun s ↦ c₃ * Real.sin (m / lam * s) + c₄ * Real.cos (m / lam * s) + c₅ * s +
        c₆ from funext hf₁_eq,
      (cs_hasDerivAt_trig_lin (m / lam) c₃ c₄ c₅ c₆ t).deriv,
      show η₂ 0 = fun s ↦ c₄ * Real.sin (m / lam * s) + (-c₃) * Real.cos (m / lam * s) + c₇ * s +
        c₈ from funext fun s ↦ by rw [hf₂_eq s]; ring,
      (cs_hasDerivAt_trig_lin (m / lam) c₄ (-c₃) c₇ c₈ t).deriv]; field_simp [hlam]; ring
end ChernSimonsSymmetry

end Papers.arxiv_2112_13440
