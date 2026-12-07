module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, "Learning in Markets: Greed Leads to Chaos but Following the Price is
   Right", arXiv:2103.08529 (v2), https://arxiv.org/abs/2103.08529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08529.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Two-Firm Best Response Dynamics, Unique Equilibrium, and Local Stability Trichotomy

Formalization of the two-firm isoelastic best response (BR) dynamics results in
`arXiv:2103.08529v2` (`liyorke.tex:35-45`, `appendix_liyorke.tex:101-141`), proved under standard
Lean axioms: payoff maximization (`eq:br_dynamics`), unique positive resting point
(`brEquilibrium`), Fréchet derivative `brJacobianLin`, characteristic polynomial, complex
eigenvalues, critical-ratio equivalences at `brCriticalRatio = 3 + 2 * √2`, and Proposition 15
(`prop:stability`) stability trichotomy with concrete witnesses at `(1, 1)`, `(3 + 2 * √2, 1)`,
and `(6, 1)`.
-/

public section

namespace Papers.arxiv_2103_08529

open Set Filter Topology
open scoped Matrix

/-! ### Derivation of the Two-Firm Isoelastic Best Response Rule -/

/-- Two-firm Tullock / isoelastic Cournot payoff $v \frac{x}{x + y} - c x$. -/
noncomputable def twoFirmPayoff (v c x y : ℝ) : ℝ := v * (x / (x + y)) - c * x

/-- Definitional equality for `twoFirmPayoff`. -/
theorem twoFirmPayoff_def (v c x y : ℝ) :
    twoFirmPayoff v c x y = v * (x / (x + y)) - c * x := by rfl

/-- Completing-the-square payoff deficit relative to $x^* = \sqrt{vy/c} - y$. -/
theorem twoFirmPayoff_br_sub {v c x y : ℝ} (hv : 0 < v) (hc : 0 < c) (hy : 0 < y)
    (hx : 0 ≤ x) :
    twoFirmPayoff v c (Real.sqrt (v * y / c) - y) y - twoFirmPayoff v c x y =
      c * (x - (Real.sqrt (v * y / c) - y)) ^ 2 / (x + y) := by
  set u := Real.sqrt (v * y / c)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos (mul_pos hv hy) hc)
  have hvy : v * y = c * u ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hv.le hy.le) hc.le)]; field_simp [hc.ne']
  rw [twoFirmPayoff_def, twoFirmPayoff_def, sub_add_cancel u y]
  field_simp [hu.ne', (add_pos_of_nonneg_of_pos hx hy).ne']
  linear_combination (u - x - y) * hvy

/-- Derivation of `eq:br_dynamics`: for $v, c, y > 0$ and $c y \le v$, $x^* = \sqrt{vy/c} - y$
lies in $[0, \infty)$ and uniquely maximizes $x \mapsto \mathrm{twoFirmPayoff}(v, c, x, y)$ on
$[0, \infty)$. -/
theorem isMaxOn_twoFirmPayoff_br {v c y : ℝ} (hv : 0 < v) (hc : 0 < c) (hy : 0 < y)
    (hcy : c * y ≤ v) :
    Real.sqrt (v * y / c) - y ∈ Ici (0 : ℝ) ∧
      IsMaxOn (fun x ↦ twoFirmPayoff v c x y) (Ici 0) (Real.sqrt (v * y / c) - y) ∧
      ∀ x ∈ Ici (0 : ℝ),
        twoFirmPayoff v c x y = twoFirmPayoff v c (Real.sqrt (v * y / c) - y) y ↔
          x = Real.sqrt (v * y / c) - y := by
  have hy_le : y ≤ Real.sqrt (v * y / c) := by
    nth_rw 1 [← Real.sqrt_sq hy.le]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr (by nlinarith [hy, hcy]))
  refine ⟨sub_nonneg.mpr hy_le, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact sub_nonneg.mp ((twoFirmPayoff_br_sub hv hc hy hx).symm ▸
      div_nonneg (mul_nonneg hc.le (sq_nonneg _)) (add_pos_of_nonneg_of_pos hx hy).le)
  · have hdiff := twoFirmPayoff_br_sub hv hc hy hx
    refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
    have hmul := (div_eq_zero_iff.mp (by linarith :
      c * (x - (Real.sqrt (v * y / c) - y)) ^ 2 / (x + y) = 0)).resolve_right
      (add_pos_of_nonneg_of_pos hx hy).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hc.ne'))

/-- Simultaneous best-response optimality of `brStep v α β`. -/
theorem isMaxOn_brStep {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β) {p : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hαp : α * p.2 ≤ v) (hβp : β * p.1 ≤ v) :
    ((brStep v α β p).1 ∈ Ici (0 : ℝ) ∧
        IsMaxOn (fun x ↦ twoFirmPayoff v α x p.2) (Ici 0) (brStep v α β p).1) ∧
      ((brStep v α β p).2 ∈ Ici (0 : ℝ) ∧
        IsMaxOn (fun y ↦ twoFirmPayoff v β y p.1) (Ici 0) (brStep v α β p).2) := by
  have h1 := isMaxOn_twoFirmPayoff_br hv hα hp2 hαp
  have h2 := isMaxOn_twoFirmPayoff_br hv hβ hp1 hβp
  rw [brStep_fst, brStep_snd]; exact ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩

/-- Normalized ($v = 1$) best-response optimality of `brUnitStep α β` (`eq:br_dynamics`). -/
theorem isMaxOn_brUnitStep {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hαp : α * p.2 ≤ 1) (hβp : β * p.1 ≤ 1) :
    ((brUnitStep α β p).1 ∈ Ici (0 : ℝ) ∧
        IsMaxOn (fun x ↦ twoFirmPayoff 1 α x p.2) (Ici 0) (brUnitStep α β p).1) ∧
      ((brUnitStep α β p).2 ∈ Ici (0 : ℝ) ∧
        IsMaxOn (fun y ↦ twoFirmPayoff 1 β y p.1) (Ici 0) (brUnitStep α β p).2) := by
  rw [brUnitStep_def]; exact isMaxOn_brStep zero_lt_one hα hβ hp1 hp2 hαp hβp

/-- Two-player asymmetric isoelastic Cournot game payoff profile on `Fin 2`. -/
noncomputable def twoFirmGamePayoff (v α β : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  match i with | 0 => twoFirmPayoff v α (x 0) (x 1) | 1 => twoFirmPayoff v β (x 1) (x 0)

/-- Definitional equality for `twoFirmGamePayoff`. -/
theorem twoFirmGamePayoff_def (v α β : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    twoFirmGamePayoff v α β i x =
      match i with | 0 => twoFirmPayoff v α (x 0) (x 1) | 1 => twoFirmPayoff v β (x 1) (x 0) :=
  by rfl

/-! ### Unique Positive Resting Point -/

/-- For $v, \alpha, \beta > 0$, `brEquilibrium v α β` has strictly positive coordinates. -/
theorem brEquilibrium_pos {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β) :
    0 < (brEquilibrium v α β).1 ∧ 0 < (brEquilibrium v α β).2 := by
  rw [brEquilibrium_fst, brEquilibrium_snd]; exact ⟨by positivity, by positivity⟩

/-- `brEquilibrium v α β` is a fixed point of `brStep v α β`. -/
theorem brStep_brEquilibrium {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β) :
    brStep v α β (brEquilibrium v α β) = brEquilibrium v α β := by
  have hsum : 0 < α + β := add_pos hα hβ
  have hq := Real.sqrt_sq (div_nonneg hv.le hsum.le)
  ext
  · rw [brStep_fst, brEquilibrium_fst, brEquilibrium_snd, show v * (v * α / (α + β) ^ 2) / α =
      (v / (α + β)) ^ 2 by field_simp [hα.ne', hsum.ne'], hq]; field_simp [hsum.ne']; ring
  · rw [brStep_snd, brEquilibrium_fst, brEquilibrium_snd, show v * (v * β / (α + β) ^ 2) / β =
      (v / (α + β)) ^ 2 by field_simp [hβ.ne', hsum.ne'], hq]; field_simp [hsum.ne']; ring

/-- Any positive fixed point of `brStep v α β` coincides with `brEquilibrium v α β`
(`appendix_liyorke.tex:120-121`). -/
theorem eq_brEquilibrium_of_fixedPt_pos {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β)
    {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    brStep v α β p = p ↔ p = brEquilibrium v α β := by
  refine ⟨fun hfix ↦ ?_, fun hpeq ↦ hpeq ▸ brStep_brEquilibrium hv hα hβ⟩
  have h1 : Real.sqrt (v * p.2 / α) = p.1 + p.2 := by
    have h := congr_arg Prod.fst hfix; rw [brStep_fst] at h; linarith
  have h2 : Real.sqrt (v * p.1 / β) = p.1 + p.2 := by
    have h := congr_arg Prod.snd hfix; rw [brStep_snd] at h; linarith
  have hvp2 : v * p.2 = α * (p.1 + p.2) ^ 2 := by
    have hs := congr_arg (· ^ 2) h1
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hv.le hp.2.le) hα.le)] at hs
    rw [← hs]; field_simp [hα.ne']
  have hvp1 : v * p.1 = β * (p.1 + p.2) ^ 2 := by
    have hs := congr_arg (· ^ 2) h2
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hv.le hp.1.le) hβ.le)] at hs
    rw [← hs]; field_simp [hβ.ne']
  have hsum_eq : p.1 + p.2 = v / (α + β) := by
    refine eq_div_of_mul_eq (add_pos hα hβ).ne' (mul_right_cancel₀ (add_pos hp.1 hp.2).ne' ?_)
    linear_combination -hvp1 - hvp2
  rw [hsum_eq] at hvp1 hvp2
  ext
  · rw [brEquilibrium_fst]
    exact mul_left_cancel₀ hv.ne' (by rw [hvp1]; field_simp [(add_pos hα hβ).ne'])
  · rw [brEquilibrium_snd]
    exact mul_left_cancel₀ hv.ne' (by rw [hvp2]; field_simp [(add_pos hα hβ).ne'])

/-- `brEquilibrium v α β` induces a constrained Nash equilibrium `GameTheory.IsNashEquilibriumOn`
of `twoFirmGamePayoff v α β` on $[0, \infty)^2$. -/
theorem isNashEquilibriumOn_brEquilibrium {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β) :
    GameTheory.IsNashEquilibriumOn (fun _ ↦ Ici (0 : ℝ)) (twoFirmGamePayoff v α β)
      ![(brEquilibrium v α β).1, (brEquilibrium v α β).2] := by
  have hpos := brEquilibrium_pos hv hα hβ
  have hsum : 0 < (α + β) ^ 2 := sq_pos_of_pos (add_pos hα hβ)
  have hαy : α * (brEquilibrium v α β).2 ≤ v := by
    rw [brEquilibrium_snd, show α * (v * α / (α + β) ^ 2) = v * (α ^ 2 / (α + β) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hsum).mpr
      (by nlinarith [sq_nonneg β, hα.le, hβ.le])) hv.le).trans_eq (mul_one v)
  have hβx : β * (brEquilibrium v α β).1 ≤ v := by
    rw [brEquilibrium_fst, show β * (v * β / (α + β) ^ 2) = v * (β ^ 2 / (α + β) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hsum).mpr
      (by nlinarith [sq_nonneg α, hα.le, hβ.le])) hv.le).trans_eq (mul_one v)
  have hopt := isMaxOn_brStep hv hα hβ hpos.1 hpos.2 hαy hβx
  rw [brStep_brEquilibrium hv hα hβ] at hopt
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  intro i; fin_cases i
  · exact ⟨hopt.1.1, fun z hz ↦ by simpa [twoFirmGamePayoff_def] using hopt.1.2 hz⟩
  · exact ⟨hopt.2.1, fun z hz ↦ by simpa [twoFirmGamePayoff_def] using hopt.2.2 hz⟩

/-! ### Fréchet Derivative, Characteristic Polynomial, and Complex Eigenvalues -/

/-- Continuous linear map $(\xi_1, \xi_2) \mapsto (-\frac{r - 1}{2r}\xi_2, \frac{r - 1}{2}\xi_1)$
representing `brJacobianMatrix r`. -/
noncomputable def brJacobianLin (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-((r - 1) / (2 * r))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (((r - 1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Definitional equality for `brJacobianLin`. -/
theorem brJacobianLin_def (r : ℝ) :
    brJacobianLin r = ((-((r - 1) / (2 * r))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (((r - 1) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by rfl

/-- Pointwise evaluation of `brJacobianLin`. -/
@[simp] theorem brJacobianLin_apply (r : ℝ) (ξ : ℝ × ℝ) :
    brJacobianLin r ξ = (-((r - 1) / (2 * r)) * ξ.2, ((r - 1) / 2) * ξ.1) := by rfl

/-- `brJacobianLin r` acts via `brJacobianMatrix r` under `Matrix.mulVec` on `![ξ.1, ξ.2]`. -/
theorem brJacobianLin_eq_mulVec (r : ℝ) (ξ : ℝ × ℝ) :
    brJacobianLin r ξ =
      ((brJacobianMatrix r *ᵥ ![ξ.1, ξ.2]) 0, (brJacobianMatrix r *ᵥ ![ξ.1, ξ.2]) 1) := by
  ext <;> simp [brJacobianLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    brJacobianMatrix_zero_zero, brJacobianMatrix_zero_one, brJacobianMatrix_one_zero,
    brJacobianMatrix_one_one]

private lemma hasDerivAt_brComp {v a b : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (v * y / a) - y) (-(a - b) / (2 * a))
      (v * a / (a + b) ^ 2) := by
  have hsum : 0 < a + b := add_pos ha hb
  have hsq : Real.sqrt (v * (v * a / (a + b) ^ 2) / a) = v / (a + b) := by
    rw [show v * (v * a / (a + b) ^ 2) / a = (v / (a + b)) ^ 2 by field_simp [ha.ne', hsum.ne']]
    exact Real.sqrt_sq (div_nonneg hv.le hsum.le)
  have hd := ((((hasDerivAt_id (v * a / (a + b) ^ 2)).const_mul v).div_const a).sqrt
    (by positivity : v * (v * a / (a + b) ^ 2) / a ≠ 0)).sub (hasDerivAt_id _)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  simp only [id_eq, hsq]; field_simp [ha.ne', hv.ne', hsum.ne']; ring

/-- Fréchet derivative of `brStep v α β` at `brEquilibrium v α β`
(`appendix_liyorke.tex:123-125`). -/
theorem hasFDerivAt_brStep_brEquilibrium {v α β : ℝ} (hv : 0 < v) (hα : 0 < α)
    (hβ : 0 < β) :
    HasFDerivAt (brStep v α β) (brJacobianLin (α / β)) (brEquilibrium v α β) := by
  have hg1 : HasDerivAt (fun y : ℝ ↦ Real.sqrt (v * y / α) - y)
      (-((α / β - 1) / (2 * (α / β)))) (brEquilibrium v α β).2 := by
    rw [brEquilibrium_snd]
    exact (hasDerivAt_brComp hv hα hβ).congr_deriv (by field_simp [hα.ne', hβ.ne'])
  have hg2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (v * x / β) - x)
      ((α / β - 1) / 2) (brEquilibrium v α β).1 := by
    rw [brEquilibrium_fst, add_comm α β]
    exact (hasDerivAt_brComp hv hβ hα).congr_deriv (by field_simp [hβ.ne']; ring)
  rw [show brStep v α β = fun p : ℝ × ℝ ↦
    (Real.sqrt (v * p.2 / α) - p.2, Real.sqrt (v * p.1 / β) - p.1) by
      funext p; rw [brStep_def]]
  exact (hg1.comp_hasFDerivAt (brEquilibrium v α β) hasFDerivAt_snd).prodMk
    (hg2.comp_hasFDerivAt (brEquilibrium v α β) hasFDerivAt_fst)

/-- Characteristic polynomial $\det(J(r) - \lambda I) = \lambda^2 + \frac{(r - 1)^2}{4r}$
(`appendix_liyorke.tex:127`) over $\mathbb{R}$. -/
theorem det_brJacobianMatrix_sub_smul {r : ℝ} (hr : r ≠ 0) (lam : ℝ) :
    Matrix.det (brJacobianMatrix r - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      lam ^ 2 + (r - 1) ^ 2 / (4 * r) := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne
    (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub,
    brJacobianMatrix_zero_zero, brJacobianMatrix_zero_one, brJacobianMatrix_one_zero,
    brJacobianMatrix_one_one]
  field_simp [hr]; ring

/-- Characteristic polynomial $\det(J(r) - z I) = z^2 + \frac{(r - 1)^2}{4r}$ over $\mathbb{C}$.
-/
theorem det_brJacobianMatrix_map_ofReal_sub_smul {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    Matrix.det ((brJacobianMatrix r).map Complex.ofReal -
        z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      z ^ 2 + (((r - 1) ^ 2 / (4 * r) : ℝ) : ℂ) := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero,
    sub_zero, zero_sub, brJacobianMatrix_zero_zero, brJacobianMatrix_zero_one,
    brJacobianMatrix_one_zero, brJacobianMatrix_one_one, Complex.ofReal_zero]
  rw [show (((-((r - 1) / (2 * r)) : ℝ) : ℂ) * (((r - 1) / 2 : ℝ) : ℂ)) =
    -(((r - 1) ^ 2 / (4 * r) : ℝ) : ℂ) by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]; ring]
  ring

/-- Spectral modulus $\frac{|r - 1|}{2\sqrt{r}}$ of the Jacobian eigenvalues. -/
noncomputable def brEigenModulus (r : ℝ) : ℝ := |r - 1| / (2 * Real.sqrt r)

/-- Definitional equality for `brEigenModulus`. -/
theorem brEigenModulus_def (r : ℝ) : brEigenModulus r = |r - 1| / (2 * Real.sqrt r) := by rfl

/-- Positive imaginary-axis Jacobian eigenvalue $i \frac{|r - 1|}{2\sqrt{r}}$. -/
noncomputable def brEigenvaluePos (r : ℝ) : ℂ :=
  Complex.I * ((|r - 1| / (2 * Real.sqrt r) : ℝ) : ℂ)

/-- Definitional equality for `brEigenvaluePos`. -/
theorem brEigenvaluePos_def (r : ℝ) :
    brEigenvaluePos r = Complex.I * ((|r - 1| / (2 * Real.sqrt r) : ℝ) : ℂ) := by rfl

/-- Negative imaginary-axis Jacobian eigenvalue $-i \frac{|r - 1|}{2\sqrt{r}}$. -/
noncomputable def brEigenvalueNeg (r : ℝ) : ℂ := -brEigenvaluePos r

/-- Definitional equality for `brEigenvalueNeg`. -/
theorem brEigenvalueNeg_def (r : ℝ) : brEigenvalueNeg r = -brEigenvaluePos r := by rfl

private lemma brEigenModulus_nonneg (r : ℝ) : 0 ≤ brEigenModulus r := by
  rw [brEigenModulus_def]; positivity

private lemma brEigenModulus_sq {r : ℝ} (hr : 0 < r) :
    brEigenModulus r ^ 2 = (r - 1) ^ 2 / (4 * r) := by
  rw [brEigenModulus_def, div_pow, sq_abs, mul_pow, Real.sq_sqrt hr.le]; ring

/-- Modulus of `brEigenvaluePos r`. -/
theorem norm_brEigenvaluePos (r : ℝ) : ‖brEigenvaluePos r‖ = brEigenModulus r := by
  rw [brEigenvaluePos_def, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, ← brEigenModulus_def, abs_of_nonneg (brEigenModulus_nonneg r)]

/-- Modulus of `brEigenvalueNeg r`. -/
theorem norm_brEigenvalueNeg (r : ℝ) : ‖brEigenvalueNeg r‖ = brEigenModulus r := by
  rw [brEigenvalueNeg_def, norm_neg, norm_brEigenvaluePos]

/-- For $r > 0$, `brEigenvaluePos r` and `brEigenvalueNeg r` are the exact roots of
$z^2 + \frac{(r - 1)^2}{4r} = 0$ in $\mathbb{C}$. -/
theorem charPoly_eq_zero_iff_eq_brEigenvalue {r : ℝ} (hr : 0 < r) (z : ℂ) :
    z ^ 2 + (((r - 1) ^ 2 / (4 * r) : ℝ) : ℂ) = 0 ↔
      z = brEigenvaluePos r ∨ z = brEigenvalueNeg r := by
  have hpos_sq : brEigenvaluePos r ^ 2 = -(((r - 1) ^ 2 / (4 * r) : ℝ) : ℂ) := by
    rw [brEigenvaluePos_def, mul_pow, Complex.I_sq, ← brEigenModulus_def, ← Complex.ofReal_pow,
      brEigenModulus_sq hr]; ring
  rw [show z ^ 2 + (((r - 1) ^ 2 / (4 * r) : ℝ) : ℂ) =
      (z - brEigenvaluePos r) * (z - brEigenvalueNeg r) by
    rw [brEigenvalueNeg_def, sub_neg_eq_add, show z ^ 2 + (((r - 1) ^ 2 / (4 * r) : ℝ) : ℂ) =
      z ^ 2 - brEigenvaluePos r ^ 2 by rw [hpos_sq, sub_neg_eq_add]]; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For $r > 0$, `brEigenvaluePos r` and `brEigenvalueNeg r` are the exact eigenvalues of
`brJacobianMatrix r`. -/
theorem det_brJacobianMatrix_map_ofReal_eq_zero_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Matrix.det ((brJacobianMatrix r).map Complex.ofReal -
        z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ↔
      z = brEigenvaluePos r ∨ z = brEigenvalueNeg r := by
  rw [det_brJacobianMatrix_map_ofReal_sub_smul hr.ne', charPoly_eq_zero_iff_eq_brEigenvalue hr]

/-- The critical ratio $r_0 = 3 + 2\sqrt{2}$ is strictly positive. -/
theorem brCriticalRatio_pos : 0 < brCriticalRatio := by rw [brCriticalRatio_def]; positivity

/-- Reciprocal of the critical ratio: $r_0^{-1} = 3 - 2\sqrt{2}$. -/
theorem brCriticalRatio_inv : brCriticalRatio⁻¹ = 3 - 2 * Real.sqrt 2 := by
  rw [brCriticalRatio_def]; apply inv_eq_of_mul_eq_one_right
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Ordering $0 < r_0^{-1} < 1 < r_0$ for the critical cost-asymmetry thresholds. -/
theorem brCriticalRatio_inv_lt_one_lt :
    0 < brCriticalRatio⁻¹ ∧ brCriticalRatio⁻¹ < 1 ∧ 1 < brCriticalRatio := by
  have h1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h2 : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [brCriticalRatio_inv, brCriticalRatio_def]; exact ⟨by linarith, by linarith, by linarith⟩

private lemma poly_factor_brCriticalRatio (r : ℝ) :
    r ^ 2 - 6 * r + 1 = (r - brCriticalRatio⁻¹) * (r - brCriticalRatio) := by
  rw [brCriticalRatio_inv, brCriticalRatio_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (r - (3 - 2 * Real.sqrt 2)) * (r - (3 + 2 * Real.sqrt 2)) =
    r ^ 2 - 6 * r + 9 - 4 * Real.sqrt 2 ^ 2 by ring]

/-- Spectral modulus `< 1` iff $r_0^{-1} < r < r_0$ (`appendix_liyorke.tex:129-132`). -/
theorem brEigenModulus_lt_one_iff {r : ℝ} (hr : 0 < r) :
    brEigenModulus r < 1 ↔ brCriticalRatio⁻¹ < r ∧ r < brCriticalRatio := by
  have hord := brCriticalRatio_inv_lt_one_lt; have hnn := brEigenModulus_nonneg r
  rw [show brEigenModulus r < 1 ↔ brEigenModulus r ^ 2 < 1 from
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    brEigenModulus_sq hr, div_lt_one (by positivity),
    show (r - 1) ^ 2 < 4 * r ↔ (r - brCriticalRatio⁻¹) * (r - brCriticalRatio) < 0 from by
      rw [← poly_factor_brCriticalRatio]; constructor <;> intro h <;> linarith, mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨sub_pos.mp h1, sub_neg.mp h2⟩)
    (fun ⟨h1, h2⟩ ↦ by linarith), fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_pos.mpr h1, sub_neg.mpr h2⟩⟩

/-- Spectral modulus `= 1` iff $r = r_0^{-1}$ or $r = r_0$ (`appendix_liyorke.tex:130`). -/
theorem brEigenModulus_eq_one_iff {r : ℝ} (hr : 0 < r) :
    brEigenModulus r = 1 ↔ r = brCriticalRatio⁻¹ ∨ r = brCriticalRatio := by
  have hnn := brEigenModulus_nonneg r
  rw [show brEigenModulus r = 1 ↔ brEigenModulus r ^ 2 = 1 from
      ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith⟩,
    brEigenModulus_sq hr, div_eq_one_iff_eq (by positivity),
    show (r - 1) ^ 2 = 4 * r ↔ (r - brCriticalRatio⁻¹) * (r - brCriticalRatio) = 0 from by
      rw [← poly_factor_brCriticalRatio]; constructor <;> intro h <;> linarith,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Spectral modulus `> 1` iff $r < r_0^{-1}$ or $r_0 < r$ (`appendix_liyorke.tex:129-132`). -/
theorem one_lt_brEigenModulus_iff {r : ℝ} (hr : 0 < r) :
    1 < brEigenModulus r ↔ r < brCriticalRatio⁻¹ ∨ brCriticalRatio < r := by
  have hord := brCriticalRatio_inv_lt_one_lt; have hnn := brEigenModulus_nonneg r
  rw [show 1 < brEigenModulus r ↔ 1 < brEigenModulus r ^ 2 from
      ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩,
    brEigenModulus_sq hr, one_lt_div (by positivity),
    show 4 * r < (r - 1) ^ 2 ↔ 0 < (r - brCriticalRatio⁻¹) * (r - brCriticalRatio) from by
      rw [← poly_factor_brCriticalRatio]; constructor <;> intro h <;> linarith, mul_pos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ Or.inr (sub_pos.mp h2))
    (fun ⟨h1, _⟩ ↦ Or.inl (sub_neg.mp h1)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨sub_neg.mpr h1, sub_neg.mpr (by linarith)⟩)
      (fun h2 ↦ Or.inl ⟨sub_pos.mpr (by linarith), sub_pos.mpr h2⟩)⟩

/-- Exact two-step homothety identity $J(r)^2 \xi = -\rho(r)^2 \xi$ for $r > 0$. -/
theorem iterate_two_brJacobianLin {r : ℝ} (hr : 0 < r) (ξ : ℝ × ℝ) :
    (brJacobianLin r)^[2] ξ = -(brEigenModulus r ^ 2) • ξ := by
  rw [Function.iterate_succ_apply', Function.iterate_one, brEigenModulus_sq hr]
  ext <;> simp only [brJacobianLin_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    · field_simp [hr.ne']; ring

/-! ### Lyapunov Quadratic Form and Proposition 15 Stability Trichotomy -/

/-- Weighted quadratic Lyapunov form $V_r(\xi_1, \xi_2) = r \xi_1^2 + \xi_2^2$. -/
def brLyapunov (r : ℝ) (ξ : ℝ × ℝ) : ℝ := r * ξ.1 ^ 2 + ξ.2 ^ 2

/-- Definitional equality for `brLyapunov`. -/
theorem brLyapunov_def (r : ℝ) (ξ : ℝ × ℝ) : brLyapunov r ξ = r * ξ.1 ^ 2 + ξ.2 ^ 2 := by rfl

private lemma brLyapunov_nonneg {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ × ℝ) : 0 ≤ brLyapunov r ξ := by
  rw [brLyapunov_def]; exact add_nonneg (mul_nonneg hr (sq_nonneg _)) (sq_nonneg _)

private lemma brLyapunov_pos_of_ne_zero {r : ℝ} (hr : 0 < r) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) :
    0 < brLyapunov r ξ := by
  rw [brLyapunov_def]; by_cases h1 : ξ.1 = 0 <;> by_cases h2 : ξ.2 = 0
  · exact absurd (Prod.ext h1 h2) hξ
  all_goals positivity

private lemma brLyapunov_bounds {r : ℝ} (hr : 0 < r) (ξ : ℝ × ℝ) :
    min r 1 * ‖ξ‖ ^ 2 ≤ brLyapunov r ξ ∧ brLyapunov r ξ ≤ (r + 1) * ‖ξ‖ ^ 2 := by
  rw [brLyapunov_def]
  have hnorm : ‖ξ‖ ^ 2 = max (ξ.1 ^ 2) (ξ.2 ^ 2) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |ξ.1| |ξ.2| with h | h
    · rw [max_eq_right h, sq_abs, max_eq_right (sq_le_sq.mpr (by simpa using h))]
    · rw [max_eq_left h, sq_abs, max_eq_left (sq_le_sq.mpr (by simpa using h))]
  rw [hnorm]
  refine ⟨?_, by nlinarith [le_max_left (ξ.1 ^ 2) (ξ.2 ^ 2), le_max_right (ξ.1 ^ 2) (ξ.2 ^ 2)]⟩
  rcases le_total (ξ.1 ^ 2) (ξ.2 ^ 2) with h | h
  · rw [max_eq_right h]; nlinarith [min_le_right r 1, mul_nonneg hr.le (sq_nonneg ξ.1)]
  · rw [max_eq_left h]; nlinarith [min_le_left r 1, sq_nonneg ξ.2]

private lemma mul_norm_le_sqrt_brLyapunov {r : ℝ} (hr : 0 < r) (ξ : ℝ × ℝ) :
    Real.sqrt (min r 1) * ‖ξ‖ ≤ Real.sqrt (brLyapunov r ξ) := by
  have hs := Real.sqrt_le_sqrt (brLyapunov_bounds hr ξ).1
  rwa [Real.sqrt_mul (lt_min hr zero_lt_one).le, Real.sqrt_sq (norm_nonneg _)] at hs

private lemma sqrt_brLyapunov_le_mul_norm {r : ℝ} (hr : 0 < r) (ξ : ℝ × ℝ) :
    Real.sqrt (brLyapunov r ξ) ≤ Real.sqrt (r + 1) * ‖ξ‖ := by
  have hs := Real.sqrt_le_sqrt (brLyapunov_bounds hr ξ).2
  rwa [Real.sqrt_mul (show (0 : ℝ) ≤ r + 1 by linarith), Real.sqrt_sq (norm_nonneg _)] at hs

/-- One-step scaling of `brLyapunov r` under `brJacobianLin r`. -/
theorem brLyapunov_brJacobianLin {r : ℝ} (hr : 0 < r) (ξ : ℝ × ℝ) :
    brLyapunov r (brJacobianLin r ξ) = brEigenModulus r ^ 2 * brLyapunov r ξ := by
  rw [brLyapunov_def, brLyapunov_def, brJacobianLin_apply, brEigenModulus_sq hr]
  field_simp [hr.ne']; ring

/-- Multi-step scaling of `brLyapunov r` along `(brJacobianLin r)^[t] ξ`. -/
theorem brLyapunov_iterate_brJacobianLin {r : ℝ} (hr : 0 < r) (ξ : ℝ × ℝ) (t : ℕ) :
    brLyapunov r ((brJacobianLin r)^[t] ξ) = (brEigenModulus r ^ 2) ^ t * brLyapunov r ξ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', brLyapunov_brJacobianLin hr, ih, pow_succ']; ring

private lemma brStep_lyapunov_bounds {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Metric.ball (brEquilibrium v α β) δ,
      (brEigenModulus (α / β) - ε) * Real.sqrt (brLyapunov (α / β) (p - brEquilibrium v α β)) ≤
        Real.sqrt (brLyapunov (α / β) (brStep v α β p - brEquilibrium v α β)) ∧
      Real.sqrt (brLyapunov (α / β) (brStep v α β p - brEquilibrium v α β)) ≤
        (brEigenModulus (α / β) + ε) * Real.sqrt (brLyapunov (α / β) (p - brEquilibrium v α β)) :=
  by
  set r := α / β; have hr : 0 < r := div_pos hα hβ
  have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
  set K : ℝ := Real.sqrt ((r + 1) / min r 1)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (div_pos (by linarith) hmin_pos)
  set η : ℝ := ε / K; set pStar := brEquilibrium v α β
  have hlittle := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO.mp (hasFDerivAt_brStep_brEquilibrium hv hα hβ)) (div_pos hε hK_pos)
  rw [brStep_brEquilibrium hv hα hβ] at hlittle
  rcases Metric.mem_nhds_iff.mp hlittle with ⟨δ, hδ_pos, hball⟩
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  set ξ := p - pStar; set w := brJacobianLin r ξ; set e := brStep v α β p - pStar - w
  have he_eq : brStep v α β p - pStar = w + e := by dsimp [e]; abel
  have he_sqrt : Real.sqrt (brLyapunov r e) ≤ ε * Real.sqrt (brLyapunov r ξ) := by
    have hK_eq : Real.sqrt (r + 1) = K * Real.sqrt (min r 1) := by
      dsimp [K]
      rw [Real.sqrt_div (by linarith), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hmin_pos).ne']
    calc Real.sqrt (brLyapunov r e) ≤ Real.sqrt (r + 1) * ‖e‖ := sqrt_brLyapunov_le_mul_norm hr e
      _ ≤ Real.sqrt (r + 1) * (η * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (hball hp) (Real.sqrt_nonneg _)
      _ = (K * η) * (Real.sqrt (min r 1) * ‖ξ‖) := by rw [hK_eq]; ring
      _ ≤ ε * Real.sqrt (brLyapunov r ξ) := by
        rw [show K * η = ε by dsimp [η]; field_simp [hK_pos.ne']]
        exact mul_le_mul_of_nonneg_left (mul_norm_le_sqrt_brLyapunov hr ξ) hε.le
  have hw := brLyapunov_nonneg hr.le w; have he := brLyapunov_nonneg hr.le e
  have hcs : |r * w.1 * e.1 + w.2 * e.2| ≤
      Real.sqrt (brLyapunov r w) * Real.sqrt (brLyapunov r e) := by
    rw [← Real.sqrt_mul hw, ← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
    rw [brLyapunov_def, brLyapunov_def]
    nlinarith [mul_nonneg hr.le (sq_nonneg (w.1 * e.2 - w.2 * e.1))]
  have hexp : brLyapunov r (brStep v α β p - pStar) =
      brLyapunov r w + 2 * (r * w.1 * e.1 + w.2 * e.2) + brLyapunov r e := by
    rw [he_eq]; simp only [brLyapunov_def, Prod.fst_add, Prod.snd_add]; ring
  have hw_sqrt :
      Real.sqrt (brLyapunov r w) = brEigenModulus r * Real.sqrt (brLyapunov r ξ) := by
    rw [brLyapunov_brJacobianLin hr, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (brEigenModulus_nonneg r)]
  have hsq_lo : (Real.sqrt (brLyapunov r w) - Real.sqrt (brLyapunov r e)) ^ 2 ≤
      brLyapunov r (brStep v α β p - pStar) := by
    rw [hexp, sub_sq, Real.sq_sqrt hw, Real.sq_sqrt he]; linarith [(abs_le.mp hcs).1]
  have hsq_hi : brLyapunov r (brStep v α β p - pStar) ≤
      (Real.sqrt (brLyapunov r w) + Real.sqrt (brLyapunov r e)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hw, Real.sq_sqrt he]; linarith [(abs_le.mp hcs).2]
  refine ⟨by have h := Real.le_sqrt_of_sq_le hsq_lo; rw [hw_sqrt] at h; nlinarith, ?_⟩
  have h := Real.sqrt_le_sqrt hsq_hi
  rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hw_sqrt] at h
  linarith

/-- Bullet 1 of Proposition 15 (`prop:stability`): when $r_0^{-1} < \alpha/\beta < r_0$,
`brEquilibrium v α β` is a stable spiral focus (eigenvalue modulus $< 1$, linearized convergence
to $0$, forward-invariant open Lyapunov neighborhood with convergence, and $(\varepsilon, \delta)$
Lyapunov stability plus local attractivity on metric balls). -/
theorem brStability_stableFocus {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β)
    (hlo : brCriticalRatio⁻¹ < α / β) (hhi : α / β < brCriticalRatio) :
    brEigenModulus (α / β) < 1 ∧
      (∀ ξ : ℝ × ℝ, Tendsto (fun t : ℕ ↦ (brJacobianLin (α / β))^[t] ξ) atTop (𝓝 0)) ∧
      (∃ U : Set (ℝ × ℝ), IsOpen U ∧ brEquilibrium v α β ∈ U ∧ MapsTo (brStep v α β) U U ∧
        ∀ p ∈ U, Tendsto (fun t : ℕ ↦ (brStep v α β)^[t] p) atTop
          (𝓝 (brEquilibrium v α β))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ p ∈ Metric.ball (brEquilibrium v α β) δ, ∀ t : ℕ,
        (brStep v α β)^[t] p ∈ Metric.ball (brEquilibrium v α β) ε) ∧
      (∃ δ₀ > 0, ∀ p ∈ Metric.ball (brEquilibrium v α β) δ₀,
        Tendsto (fun t : ℕ ↦ (brStep v α β)^[t] p) atTop (𝓝 (brEquilibrium v α β))) := by
  set r := α / β; have hr : 0 < r := div_pos hα hβ
  have hmod_lt : brEigenModulus r < 1 := (brEigenModulus_lt_one_iff hr).mpr ⟨hlo, hhi⟩
  have hmin_pos : 0 < min r 1 := lt_min hr zero_lt_one
  have hlin : ∀ ξ : ℝ × ℝ, Tendsto (fun t : ℕ ↦ (brJacobianLin r)^[t] ξ) atTop (𝓝 0) :=
    fun ξ ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]; have hnn := brEigenModulus_nonneg r
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (brEigenModulus r))
        (by nlinarith)).mul_const (brLyapunov r ξ)
      have hnsq : Tendsto (fun t : ℕ ↦ ‖(brJacobianLin r)^[t] ξ‖ ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hpow.div_const (min r 1)) (fun _ ↦ sq_nonneg _) fun t ↦ ?_
        rw [le_div_iff₀ hmin_pos, mul_comm, ← brLyapunov_iterate_brJacobianLin hr ξ t]
        exact (brLyapunov_bounds hr _).1
      simpa [Real.sqrt_sq (norm_nonneg _)] using hnsq.sqrt
  set q : ℝ := (brEigenModulus r + 1) / 2
  have hq_gt : brEigenModulus r < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hq_pos : 0 < q := (brEigenModulus_nonneg r).trans_lt hq_gt
  rcases brStep_lyapunov_bounds hv hα hβ (show 0 < q - brEigenModulus r by linarith) with
    ⟨δ₁, hδ₁_pos, hbound⟩
  set pStar := brEquilibrium v α β; set ρ₀ : ℝ := δ₁ * Real.sqrt (min r 1)
  have hρ₀_pos : 0 < ρ₀ := mul_pos hδ₁_pos (Real.sqrt_pos.mpr hmin_pos)
  have hiter : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ p, Real.sqrt (brLyapunov r (p - pStar)) < ρ →
      ∀ t : ℕ, Real.sqrt (brLyapunov r ((brStep v α β)^[t] p - pStar)) ≤
        q ^ t * Real.sqrt (brLyapunov r (p - pStar)) ∧
        Real.sqrt (brLyapunov r ((brStep v α β)^[t] p - pStar)) < ρ :=
    fun ρ _ hρ_le p hp_lt t ↦ by
      induction t with
      | zero => simp [hp_lt]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hball : (brStep v α β)^[t] p ∈ Metric.ball pStar δ₁ := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_mul_lt_mul_left ((mul_norm_le_sqrt_brLyapunov hr _).trans_lt
            (ih.2.trans_le (hρ_le.trans_eq (mul_comm _ _)))) (Real.sqrt_nonneg _)
        have h1 : Real.sqrt (brLyapunov r (brStep v α β ((brStep v α β)^[t] p) - pStar)) ≤
            q * Real.sqrt (brLyapunov r ((brStep v α β)^[t] p - pStar)) := by
          have hb := (hbound _ hball).2
          change Real.sqrt (brLyapunov r _) ≤ (brEigenModulus r + (q - brEigenModulus r)) *
            Real.sqrt (brLyapunov r _) at hb
          rwa [add_sub_cancel] at hb
        exact ⟨(h1.trans (mul_le_mul_of_nonneg_left ih.1 hq_pos.le)).trans_eq
          (by rw [pow_succ']; ring),
          lt_of_le_of_lt (h1.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hq_lt.le)) ih.2⟩
  have htend_ell : ∀ p, Real.sqrt (brLyapunov r (p - pStar)) < ρ₀ →
      Tendsto (fun t : ℕ ↦ (brStep v α β)^[t] p) atTop (𝓝 pStar) := fun p hp_lt ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).mul_const
      (Real.sqrt (brLyapunov r (p - pStar)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hpow.div_const (Real.sqrt (min r 1))) (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    refine (le_div_iff₀ (Real.sqrt_pos.mpr hmin_pos)).mpr ?_; rw [mul_comm]
    exact (mul_norm_le_sqrt_brLyapunov hr _).trans (hiter ρ₀ hρ₀_pos le_rfl p hp_lt t).1
  have hball_ell : ∀ ρ > 0, ∀ p ∈ Metric.ball pStar (ρ / Real.sqrt (r + 1)),
      Real.sqrt (brLyapunov r (p - pStar)) < ρ := fun ρ _ p hp ↦ by
    have hsq : 0 < Real.sqrt (r + 1) := Real.sqrt_pos.mpr (by linarith)
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hsq, mul_comm] at hp
    exact (sqrt_brLyapunov_le_mul_norm hr (p - pStar)).trans_lt hp
  let U : Set (ℝ × ℝ) := {p | brLyapunov r (p - pStar) < ρ₀ ^ 2}
  have hU_lt : ∀ p ∈ U, Real.sqrt (brLyapunov r (p - pStar)) < ρ₀ := fun p hp ↦
    (Real.sqrt_lt_sqrt (brLyapunov_nonneg hr.le _) hp).trans_eq (Real.sqrt_sq hρ₀_pos.le)
  refine ⟨hmod_lt, hlin, ⟨U, isOpen_lt (by
      simp only [brLyapunov_def, Prod.fst_sub, Prod.snd_sub]
      exact (continuous_const.mul ((continuous_fst.sub continuous_const).pow 2)).add
        ((continuous_snd.sub continuous_const).pow 2)) continuous_const,
    by change brLyapunov r (pStar - pStar) < ρ₀ ^ 2; simp [brLyapunov_def, hρ₀_pos],
    fun p hp ↦ by
      have h1 := (hiter ρ₀ hρ₀_pos le_rfl p (hU_lt p hp) 1).2; rw [Function.iterate_one] at h1
      change brLyapunov r (brStep v α β p - pStar) < ρ₀ ^ 2
      rwa [← Real.sqrt_lt_sqrt_iff (brLyapunov_nonneg hr.le _), Real.sqrt_sq hρ₀_pos.le],
    fun p hp ↦ htend_ell p (hU_lt p hp)⟩, fun ε hε ↦ ?_,
    ⟨ρ₀ / Real.sqrt (r + 1), div_pos hρ₀_pos (Real.sqrt_pos.mpr (by linarith)),
      fun p hp ↦ htend_ell p (hball_ell ρ₀ hρ₀_pos p hp)⟩⟩
  set ρ : ℝ := min ρ₀ (ε * Real.sqrt (min r 1))
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos (mul_pos hε (Real.sqrt_pos.mpr hmin_pos))
  refine ⟨ρ / Real.sqrt (r + 1), div_pos hρ_pos (Real.sqrt_pos.mpr (by linarith)),
    fun p hp t ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 := (mul_norm_le_sqrt_brLyapunov hr _).trans_lt
    (hiter ρ hρ_pos (min_le_left _ _) p (hball_ell ρ hρ_pos p hp) t).2
  exact lt_of_mul_lt_mul_left (h1.trans_le ((min_le_right _ _).trans_eq (mul_comm _ _)))
    (Real.sqrt_nonneg _)

/-- Bullet 2 of Proposition 15 (`prop:stability`): at $r = r_0^{-1}$ or $r = r_0$, the Jacobian
has unit spectral modulus, satisfies $J(r)^2 = -I$ and $J(r)^4 = I$, every nonzero perturbation
has minimal period $4$, and every linearized trajectory preserves $r \xi_1^2 + \xi_2^2$. -/
theorem brStability_neutralCenter {r : ℝ} (hr : 0 < r)
    (hcrit : r = brCriticalRatio⁻¹ ∨ r = brCriticalRatio) :
    brEigenModulus r = 1 ∧
      (brJacobianLin r)^[2] = ⇑(-ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
      (brJacobianLin r)^[4] = ⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
      ∀ ξ : ℝ × ℝ, ξ ≠ 0 →
        Function.minimalPeriod (brJacobianLin r) ξ = 4 ∧
        ∀ t : ℕ, r * ((brJacobianLin r)^[t] ξ).1 ^ 2 + ((brJacobianLin r)^[t] ξ).2 ^ 2 =
          r * ξ.1 ^ 2 + ξ.2 ^ 2 := by
  have hmod : brEigenModulus r = 1 := (brEigenModulus_eq_one_iff hr).mpr hcrit
  have h2 : (brJacobianLin r)^[2] = ⇑(-ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    funext ξ; rw [iterate_two_brJacobianLin hr, hmod, one_pow, neg_smul, one_smul]; rfl
  have h4 : (brJacobianLin r)^[4] = ⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    funext ξ; rw [show (4 : ℕ) = 2 + 2 by norm_num, Function.iterate_add_apply, h2]; simp
  refine ⟨hmod, h2, h4, fun ξ hξ ↦ ⟨?_, fun t ↦ ?_⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hper4 : Function.IsPeriodicPt (brJacobianLin r) (2 ^ (1 + 1)) ξ := by
      change (brJacobianLin r)^[4] ξ = ξ; rw [h4]; rfl
    have hnper2 : ¬ Function.IsPeriodicPt (brJacobianLin r) (2 ^ 1) ξ := by
      change (brJacobianLin r)^[2] ξ ≠ ξ; rw [h2]; intro hneg; apply hξ
      have h2ξ : (2 : ℝ) • ξ = 0 := by
        rw [two_smul]; nth_rw 1 [← show -ξ = ξ from hneg]; exact neg_add_cancel ξ
      exact (smul_eq_zero.mp h2ξ).resolve_left two_ne_zero
    exact Function.minimalPeriod_eq_prime_pow hnper2 hper4
  · simpa only [brLyapunov_def, hmod, one_pow, one_mul] using
      brLyapunov_iterate_brJacobianLin hr ξ t

/-- Bullet 3 of Proposition 15 (`prop:stability`): when $\alpha/\beta < r_0^{-1}$ or
$\alpha/\beta > r_0$, `brEquilibrium v α β` is an unstable spiral focus (eigenvalue modulus $> 1$,
norm divergence of every nonzero linearized trajectory, and nonlinear Lyapunov instability). -/
theorem brStability_unstableFocus {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β)
    (hout : α / β < brCriticalRatio⁻¹ ∨ brCriticalRatio < α / β) :
    1 < brEigenModulus (α / β) ∧
      (∀ ξ : ℝ × ℝ, ξ ≠ 0 →
        Tendsto (fun t : ℕ ↦ ‖(brJacobianLin (α / β))^[t] ξ‖) atTop atTop) ∧
      (∃ ε₀ > 0, ∀ δ > 0, ∃ p ∈ Metric.ball (brEquilibrium v α β) δ, ∃ t : ℕ,
        ε₀ ≤ dist ((brStep v α β)^[t] p) (brEquilibrium v α β)) := by
  set r := α / β; have hr : 0 < r := div_pos hα hβ
  have hmod_gt : 1 < brEigenModulus r := (one_lt_brEigenModulus_iff hr).mpr hout
  have hlin_div : ∀ ξ : ℝ × ℝ, ξ ≠ 0 →
      Tendsto (fun t : ℕ ↦ ‖(brJacobianLin r)^[t] ξ‖) atTop atTop := fun ξ hξ ↦ by
    have hpow := (tendsto_pow_atTop_atTop_of_one_lt
      (by nlinarith : 1 < brEigenModulus r ^ 2)).atTop_mul_const
      (brLyapunov_pos_of_ne_zero hr hξ)
    have hnsq : Tendsto (fun t : ℕ ↦ ‖(brJacobianLin r)^[t] ξ‖ ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun t ↦ ?_)
        (hpow.atTop_div_const (by linarith : (0 : ℝ) < r + 1))
      rw [div_le_iff₀ (show (0 : ℝ) < r + 1 by linarith), mul_comm _ (r + 1),
        ← brLyapunov_iterate_brJacobianLin hr ξ t]; exact (brLyapunov_bounds hr _).2
    exact (Real.tendsto_sqrt_atTop.comp hnsq).congr (fun t ↦ Real.sqrt_sq (norm_nonneg _))
  set q : ℝ := (1 + brEigenModulus r) / 2; have hq_gt : 1 < q := by dsimp [q]; linarith
  rcases brStep_lyapunov_bounds hv hα hβ (show 0 < brEigenModulus r - q by dsimp [q]; linarith)
    with ⟨ε₀, hε₀_pos, hbound⟩
  refine ⟨hmod_gt, hlin_div, ⟨ε₀, hε₀_pos, fun δ hδ ↦ ?_⟩⟩
  set pStar := brEquilibrium v α β; set m : ℝ := min δ ε₀
  have hm_pos : 0 < m := lt_min hδ hε₀_pos
  let p : ℝ × ℝ := (pStar.1 + m / 2, pStar.2)
  have hp_ball : p ∈ Metric.ball pStar δ := by
    rw [Metric.mem_ball, dist_eq_norm, show p - pStar = (m / 2, 0) by ext <;> simp [p],
      Prod.norm_def, Real.norm_eq_abs, norm_zero, abs_of_pos (half_pos hm_pos),
      max_eq_left (half_pos hm_pos).le]; linarith [min_le_left δ ε₀]
  refine ⟨p, hp_ball, ?_⟩
  by_contra hstay; push Not at hstay
  have hstep_grow : ∀ t : ℕ, q ^ t * Real.sqrt (brLyapunov r (p - pStar)) ≤
      Real.sqrt (brLyapunov r ((brStep v α β)^[t] p - pStar)) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hlo := (hbound _ (by rw [Metric.mem_ball]; exact hstay t)).1
      change (brEigenModulus r - (brEigenModulus r - q)) *
          Real.sqrt (brLyapunov r ((brStep v α β)^[t] p - pStar)) ≤
        Real.sqrt (brLyapunov r (brStep v α β ((brStep v α β)^[t] p) - pStar)) at hlo
      rw [sub_sub_cancel] at hlo
      exact ((mul_le_mul_of_nonneg_left ih (by linarith)).trans hlo).trans_eq'
        (by rw [pow_succ']; ring)
  have hp_ne : p - pStar ≠ 0 := fun h ↦ by
    have h1 := congr_arg Prod.fst h; simp [p] at h1; linarith
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hq_gt).atTop_mul_const
    (Real.sqrt_pos.mpr (brLyapunov_pos_of_ne_zero hr hp_ne))
  rcases (Filter.tendsto_atTop.mp hpow (Real.sqrt (r + 1) * ε₀ + 1)).exists with ⟨t, ht⟩
  have hupper : Real.sqrt (brLyapunov r ((brStep v α β)^[t] p - pStar)) ≤
      Real.sqrt (r + 1) * ε₀ := (sqrt_brLyapunov_le_mul_norm hr _).trans
    (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hstay t).le) (Real.sqrt_nonneg _))
  linarith [hstep_grow t]

/-- Proposition 15 (`prop:stability`, `appendix_liyorke.tex:108-115`): full three-regime local
stability trichotomy for the two-firm isoelastic best-response dynamics around `brEquilibrium`,
whose three cases partition all positive marginal cost pairs $\alpha, \beta > 0$. -/
theorem brStability_trichotomy {v α β : ℝ} (hv : 0 < v) (hα : 0 < α) (hβ : 0 < β) :
    ((brCriticalRatio⁻¹ < α / β ∧ α / β < brCriticalRatio) ∨
        (α / β = brCriticalRatio⁻¹ ∨ α / β = brCriticalRatio) ∨
        (α / β < brCriticalRatio⁻¹ ∨ brCriticalRatio < α / β)) ∧
      ((brCriticalRatio⁻¹ < α / β ∧ α / β < brCriticalRatio) → brEigenModulus (α / β) < 1 ∧
        (∀ ξ : ℝ × ℝ, Tendsto (fun t : ℕ ↦ (brJacobianLin (α / β))^[t] ξ) atTop (𝓝 0)) ∧
        (∃ U : Set (ℝ × ℝ), IsOpen U ∧ brEquilibrium v α β ∈ U ∧ MapsTo (brStep v α β) U U ∧
          ∀ p ∈ U, Tendsto (fun t : ℕ ↦ (brStep v α β)^[t] p) atTop
            (𝓝 (brEquilibrium v α β))) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ p ∈ Metric.ball (brEquilibrium v α β) δ, ∀ t : ℕ,
          (brStep v α β)^[t] p ∈ Metric.ball (brEquilibrium v α β) ε) ∧
        (∃ δ₀ > 0, ∀ p ∈ Metric.ball (brEquilibrium v α β) δ₀,
          Tendsto (fun t : ℕ ↦ (brStep v α β)^[t] p) atTop (𝓝 (brEquilibrium v α β)))) ∧
      ((α / β = brCriticalRatio⁻¹ ∨ α / β = brCriticalRatio) → brEigenModulus (α / β) = 1 ∧
        (brJacobianLin (α / β))^[2] = ⇑(-ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
        (brJacobianLin (α / β))^[4] = ⇑(ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
        ∀ ξ : ℝ × ℝ, ξ ≠ 0 → Function.minimalPeriod (brJacobianLin (α / β)) ξ = 4 ∧
          ∀ t : ℕ, (α / β) * ((brJacobianLin (α / β))^[t] ξ).1 ^ 2 +
            ((brJacobianLin (α / β))^[t] ξ).2 ^ 2 = (α / β) * ξ.1 ^ 2 + ξ.2 ^ 2) ∧
      ((α / β < brCriticalRatio⁻¹ ∨ brCriticalRatio < α / β) → 1 < brEigenModulus (α / β) ∧
        (∀ ξ : ℝ × ℝ, ξ ≠ 0 → Tendsto (fun t : ℕ ↦ ‖(brJacobianLin (α / β))^[t] ξ‖) atTop
          atTop) ∧
        (∃ ε₀ > 0, ∀ δ > 0, ∃ p ∈ Metric.ball (brEquilibrium v α β) δ, ∃ t : ℕ,
          ε₀ ≤ dist ((brStep v α β)^[t] p) (brEquilibrium v α β))) := by
  have hr : 0 < α / β := div_pos hα hβ
  have hexhaust : (brCriticalRatio⁻¹ < α / β ∧ α / β < brCriticalRatio) ∨
      (α / β = brCriticalRatio⁻¹ ∨ α / β = brCriticalRatio) ∨
      (α / β < brCriticalRatio⁻¹ ∨ brCriticalRatio < α / β) := by
    rcases lt_trichotomy (brEigenModulus (α / β)) 1 with hlt | heq | hgt
    · exact Or.inl ((brEigenModulus_lt_one_iff hr).mp hlt)
    · exact Or.inr (Or.inl ((brEigenModulus_eq_one_iff hr).mp heq))
    · exact Or.inr (Or.inr ((one_lt_brEigenModulus_iff hr).mp hgt))
  exact ⟨hexhaust, fun h ↦ brStability_stableFocus hv hα hβ h.1 h.2,
    fun h ↦ brStability_neutralCenter hr h, fun h ↦ brStability_unstableFocus hv hα hβ h⟩

/-! ### Non-Vacuity Witnesses in All Three Stability Regimes -/

/-- Non-vacuity witness for Regime 1 (stable focus) at $(\alpha, \beta) = (1, 1), v = 1$. -/
theorem brWitness_stableFocus_one_one :
    brEquilibrium 1 1 1 = (1 / 4, 1 / 4) ∧ brStep 1 1 1 (1 / 4, 1 / 4) = (1 / 4, 1 / 4) ∧
      brEigenModulus (1 / 1) = 0 ∧ ∃ δ₀ > 0, ∀ p ∈ Metric.ball (brEquilibrium 1 1 1) δ₀,
        Tendsto (fun t : ℕ ↦ (brStep 1 1 1)^[t] p) atTop (𝓝 (brEquilibrium 1 1 1)) := by
  have heq : brEquilibrium 1 1 1 = (1 / 4, 1 / 4) := by rw [brEquilibrium_def]; norm_num
  have hord := brCriticalRatio_inv_lt_one_lt
  have hst := brStability_stableFocus zero_lt_one zero_lt_one zero_lt_one
    (by simpa using hord.2.1) (by simpa using hord.2.2)
  exact ⟨heq, by simpa [heq] using brStep_brEquilibrium zero_lt_one zero_lt_one zero_lt_one,
    by rw [brEigenModulus_def]; norm_num, hst.2.2.2.2⟩

/-- Non-vacuity witness for Regime 2 (neutral center) at $(\alpha, \beta) = (3 + 2\sqrt{2}, 1)$.
-/
theorem brWitness_neutralCenter_critical :
    0 < 3 + 2 * Real.sqrt 2 ∧ (3 + 2 * Real.sqrt 2) / 1 = brCriticalRatio ∧
      brEigenModulus ((3 + 2 * Real.sqrt 2) / 1) = 1 ∧
      Function.minimalPeriod (brJacobianLin ((3 + 2 * Real.sqrt 2) / 1)) (1, 0) = 4 := by
  have hpos : 0 < 3 + 2 * Real.sqrt 2 := by positivity
  have hcrit : (3 + 2 * Real.sqrt 2) / 1 = brCriticalRatio := by rw [div_one, brCriticalRatio_def]
  have hnc := brStability_neutralCenter (div_pos hpos zero_lt_one) (Or.inr hcrit)
  exact ⟨hpos, hcrit, hnc.1, (hnc.2.2.2 (1, 0) (by simp)).1⟩

/-- Non-vacuity witness for Regime 3 (unstable focus) at $(\alpha, \beta) = (6, 1), v = 1$. -/
theorem brWitness_unstableFocus_six_one :
    brCriticalRatio < (6 : ℝ) / 1 ∧ 1 < brEigenModulus ((6 : ℝ) / 1) ∧
      ∃ ε₀ > 0, ∀ δ > 0, ∃ p ∈ Metric.ball (brEquilibrium 1 6 1) δ, ∃ t : ℕ,
        ε₀ ≤ dist ((brStep 1 6 1)^[t] p) (brEquilibrium 1 6 1) := by
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgt : brCriticalRatio < (6 : ℝ) / 1 := by rw [brCriticalRatio_def, div_one]; linarith
  have hus := brStability_unstableFocus zero_lt_one (by norm_num) zero_lt_one (Or.inr hgt)
  exact ⟨hgt, hus.1, hus.2.2⟩

end Papers.arxiv_2103_08529
