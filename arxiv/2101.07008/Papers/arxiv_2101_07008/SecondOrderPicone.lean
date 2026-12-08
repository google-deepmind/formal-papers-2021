module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Second-Order Picone Identity and Smooth Regularization

Formalization of the second-order Picone identity for the Laplacian on a finite-dimensional real
inner product space `E`, together with its smooth complex-valued regularization avoiding the zero
locus of `u`.

## Main declarations

* `Papers.arxiv_2101_07008.piconeSecondR`: right-hand second-order Picone expression
  `|\Delta |u||^p - \Delta(|u|^p / v^{p-1}) |\Delta v|^{p-2} \Delta v`.
* `Papers.arxiv_2101_07008.piconeSecondL`: expanded left-hand second-order Picone expression.
* `Papers.arxiv_2101_07008.piconeSecondR_eq_piconeSecondL`: pointwise identity
  `piconeSecondR p u v x = piconeSecondL p u v x` for `1 < p`, `C^2` `u` with `u x ≠ 0`, and `C^2`
  positive `v`.
* `Papers.arxiv_2101_07008.piconeSecondL_nonneg`,
  `Papers.arxiv_2101_07008.piconeSecondR_nonneg`: pointwise nonnegativity under `1 < p`,
  `0 < v x`, and `Δ v x < 0`.
* `Papers.arxiv_2101_07008.regModSq`, `Papers.arxiv_2101_07008.regMod`,
  `Papers.arxiv_2101_07008.piconeSecondRegR`: smooth regularized modulus
  `\sqrt{\|u\|^2 + \varepsilon^2}` and regularized second-order Picone expression.
* `Papers.arxiv_2101_07008.piconeSecondRegR_ge`,
  `Papers.arxiv_2101_07008.piconeSecondRegAbs_ge`: global lower bounds everywhere on `E` (without
  `u x ≠ 0`) when `1 < p`, `0 < \varepsilon`, `0 < v x`, and `Δ v x < 0` (against both `‖Δ u‖^p`
  and `|Δ |u||^p`).
* `Papers.arxiv_2101_07008.contDiffOn_regMod_quot`,
  `Papers.arxiv_2101_07008.regModQuotTestFunction`: `C^2` regularity on `Ω` and construction of
  `((regMod ε u)^p - ε^p) / v^{p-1}` in `𝓓^{2}(Ω, ℝ)` when `u` is `C^2` with compact support
  inside `Ω`.
* `Papers.arxiv_2101_07008.piconeSecond_witness_three`,
  `Papers.arxiv_2101_07008.regModQuotTestFunction_witness_three`: non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 3)` with `p = 3` and `v x = 10 - ‖x‖ ^ 2`.

## Source correspondence

* `main.tex`, Section 3, lines 581--617, Lemma 3.3: `piconeSecondR`, `piconeSecondL`,
  `piconeSecondR_eq_piconeSecondL`, `piconeSecondL_nonneg`, `piconeSecondR_nonneg`.
* Smooth regularized complex-valued extension for Section 3 integration by parts without requiring
  `u x ≠ 0` or `1 < p` singularities of `|u|`: `regModSq`, `regMod`, `piconeSecondRegR`,
  `piconeSecondRegR_ge`, `contDiffOn_regMod_quot`, `regModQuotTestFunction`.

## Formalization Notes

* In `main.tex` (Lemma 3.3), `L_1(u, v) = R_1(u, v) ≥ 0` is
  stated for `u` twice differentiable a.e. without explicitly excluding the zero locus `{u = 0}`;
  when `1 < p < 2` or where `u` crosses `0`, `‖u‖` need not be classically twice differentiable and
  `‖u‖ ^ (p - 2)` is singular at `u x = 0`. Here `piconeSecondR_eq_piconeSecondL` assumes `u x ≠ 0`
  (with `C^2` regularity), while `piconeSecondRegR_ge` and `regModQuotTestFunction` provide the
  everywhere-`C^2` regularized counterpart without nonvanishing hypotheses on `u`.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open InnerProductSpace Laplacian
open scoped ContDiff Distributions Gradient RealInnerProductSpace Topology

section RegMod

variable {E : Type*}

/-- Squared regularized complex modulus `‖u y‖ ^ 2 + ε ^ 2`. -/
noncomputable def regModSq (ε : ℝ) (u : E → ℂ) (y : E) : ℝ :=
  ‖u y‖ ^ 2 + ε ^ 2

/-- Function-level unfolding of `regModSq`. -/
theorem regModSq_def (ε : ℝ) (u : E → ℂ) :
    regModSq ε u = fun y ↦ ‖u y‖ ^ 2 + ε ^ 2 :=
  rfl

/-- Evaluation of `regModSq` at a point. -/
@[simp, grind =]
theorem regModSq_apply (ε : ℝ) (u : E → ℂ) (y : E) :
    regModSq ε u y = ‖u y‖ ^ 2 + ε ^ 2 :=
  rfl

/-- `regModSq` is always nonnegative. -/
theorem regModSq_nonneg (ε : ℝ) (u : E → ℂ) (y : E) : 0 ≤ regModSq ε u y := by
  rw [regModSq_apply]
  positivity

/-- `regModSq` is strictly positive whenever `0 < ε`. -/
theorem regModSq_pos {ε : ℝ} (hε : 0 < ε) (u : E → ℂ) (y : E) :
    0 < regModSq ε u y := by
  rw [regModSq_apply]
  positivity

/-- Smooth regularized complex modulus `√(‖u y‖ ^ 2 + ε ^ 2)`. -/
noncomputable def regMod (ε : ℝ) (u : E → ℂ) (y : E) : ℝ :=
  Real.sqrt (regModSq ε u y)

/-- Function-level unfolding of `regMod`. -/
theorem regMod_def (ε : ℝ) (u : E → ℂ) :
    regMod ε u = fun y ↦ Real.sqrt (regModSq ε u y) :=
  rfl

/-- Evaluation of `regMod` at a point. -/
@[simp, grind =]
theorem regMod_apply (ε : ℝ) (u : E → ℂ) (y : E) :
    regMod ε u y = Real.sqrt (regModSq ε u y) :=
  rfl

/-- `regMod` is always nonnegative. -/
theorem regMod_nonneg (ε : ℝ) (u : E → ℂ) (y : E) : 0 ≤ regMod ε u y :=
  Real.sqrt_nonneg _

/-- `regMod` is strictly positive whenever `0 < ε`. -/
theorem regMod_pos {ε : ℝ} (hε : 0 < ε) (u : E → ℂ) (y : E) : 0 < regMod ε u y :=
  Real.sqrt_pos.mpr (regModSq_pos hε u y)

/-- Squaring `regMod` recovers `regModSq`. -/
theorem regMod_sq (ε : ℝ) (u : E → ℂ) (y : E) :
    regMod ε u y ^ 2 = regModSq ε u y :=
  Real.sq_sqrt (regModSq_nonneg ε u y)

/-- Where `u` vanishes and `0 ≤ ε`, `regMod` equals `ε`. -/
theorem regMod_of_eq_zero {ε : ℝ} (hε : 0 ≤ ε) {u : E → ℂ} {y : E} (hy : u y = 0) :
    regMod ε u y = ε := by
  simp [regMod_apply, regModSq_apply, hy, Real.sqrt_sq hε]

/-- The regularized modulus bounds `‖u y‖` from above. -/
theorem norm_le_regMod (ε : ℝ) (u : E → ℂ) (y : E) : ‖u y‖ ≤ regMod ε u y := by
  rw [regMod_apply, regModSq_apply]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))

end RegMod

section PiconeDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Right-hand side of the second-order Picone identity:
`|Δ ‖u‖ x| ^ p - Δ (‖u‖ ^ p / v ^ (p - 1)) x * (|Δ v x| ^ (p - 2) * Δ v x)`. -/
noncomputable def piconeSecondR (p : ℝ) (u : E → ℂ) (v : E → ℝ) (x : E) : ℝ :=
  |Δ (fun y ↦ ‖u y‖) x| ^ p -
    Δ (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x * (|Δ v x| ^ (p - 2) * Δ v x)

/-- Function-level unfolding of `piconeSecondR`. -/
theorem piconeSecondR_def (p : ℝ) (u : E → ℂ) (v : E → ℝ) :
    piconeSecondR p u v = fun x ↦
      |Δ (fun y ↦ ‖u y‖) x| ^ p -
        Δ (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x * (|Δ v x| ^ (p - 2) * Δ v x) :=
  rfl

/-- Evaluation of `piconeSecondR` at a point. -/
@[simp, grind =]
theorem piconeSecondR_apply (p : ℝ) (u : E → ℂ) (v : E → ℝ) (x : E) :
    piconeSecondR p u v x =
      |Δ (fun y ↦ ‖u y‖) x| ^ p -
        Δ (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x * (|Δ v x| ^ (p - 2) * Δ v x) :=
  rfl

/-- Expanded left-hand side of the second-order Picone identity. -/
noncomputable def piconeSecondL (p : ℝ) (u : E → ℂ) (v : E → ℝ) (x : E) : ℝ :=
  |Δ (fun y ↦ ‖u y‖) x| ^ p -
    p * (‖u x‖ / v x) ^ (p - 1) * Δ (fun y ↦ ‖u y‖) x * (|Δ v x| ^ (p - 2) * Δ v x) +
    (p - 1) * (‖u x‖ / v x) ^ p * |Δ v x| ^ p -
    p * (p - 1) * (‖u x‖ ^ (p - 2) / v x ^ (p - 1)) * (|Δ v x| ^ (p - 2) * Δ v x) *
      ‖gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x‖ ^ 2

/-- Function-level unfolding of `piconeSecondL`. -/
theorem piconeSecondL_def (p : ℝ) (u : E → ℂ) (v : E → ℝ) :
    piconeSecondL p u v = fun x ↦
      |Δ (fun y ↦ ‖u y‖) x| ^ p -
        p * (‖u x‖ / v x) ^ (p - 1) * Δ (fun y ↦ ‖u y‖) x * (|Δ v x| ^ (p - 2) * Δ v x) +
        (p - 1) * (‖u x‖ / v x) ^ p * |Δ v x| ^ p -
        p * (p - 1) * (‖u x‖ ^ (p - 2) / v x ^ (p - 1)) * (|Δ v x| ^ (p - 2) * Δ v x) *
          ‖gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x‖ ^ 2 :=
  rfl

/-- Evaluation of `piconeSecondL` at a point. -/
@[simp, grind =]
theorem piconeSecondL_apply (p : ℝ) (u : E → ℂ) (v : E → ℝ) (x : E) :
    piconeSecondL p u v x =
      |Δ (fun y ↦ ‖u y‖) x| ^ p -
        p * (‖u x‖ / v x) ^ (p - 1) * Δ (fun y ↦ ‖u y‖) x * (|Δ v x| ^ (p - 2) * Δ v x) +
        (p - 1) * (‖u x‖ / v x) ^ p * |Δ v x| ^ p -
        p * (p - 1) * (‖u x‖ ^ (p - 2) / v x ^ (p - 1)) * (|Δ v x| ^ (p - 2) * Δ v x) *
          ‖gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x‖ ^ 2 :=
  rfl

/-- Smooth regularized second-order Picone expression for complex-valued `u`:
`‖Δ u x‖ ^ p - Δ (((regMod ε u) ^ p - ε ^ p) / v ^ (p - 1)) x * (|Δ v x| ^ (p - 2) * Δ v x)`. -/
noncomputable def piconeSecondRegR (p ε : ℝ) (u : E → ℂ) (v : E → ℝ) (x : E) : ℝ :=
  ‖Δ u x‖ ^ p -
    Δ (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) x * (|Δ v x| ^ (p - 2) * Δ v x)

/-- Function-level unfolding of `piconeSecondRegR`. -/
theorem piconeSecondRegR_def (p ε : ℝ) (u : E → ℂ) (v : E → ℝ) :
    piconeSecondRegR p ε u v = fun x ↦
      ‖Δ u x‖ ^ p -
        Δ (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) x *
          (|Δ v x| ^ (p - 2) * Δ v x) :=
  rfl

/-- Evaluation of `piconeSecondRegR` at a point. -/
@[simp, grind =]
theorem piconeSecondRegR_apply (p ε : ℝ) (u : E → ℂ) (v : E → ℝ) (x : E) :
    piconeSecondRegR p ε u v x =
      ‖Δ u x‖ ^ p -
        Δ (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) x *
          (|Δ v x| ^ (p - 2) * Δ v x) :=
  rfl

end PiconeDefs

section PiconeTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Expansion of `Δ (w ^ p / v ^ (p - 1))` at a point where `w` and `v` are `C^2` and positive. -/
private theorem laplacian_rpow_div_rpow {w v : E → ℝ} {x : E} {p : ℝ}
    (hw : ContDiffAt ℝ 2 w x) (hwx : 0 < w x) (hv : ContDiffAt ℝ 2 v x) (hvx : 0 < v x) :
    Δ (fun y ↦ w y ^ p / v y ^ (p - 1)) x =
      p * (w x / v x) ^ (p - 1) * Δ w x -
        (p - 1) * (w x / v x) ^ p * Δ v x +
        p * (p - 1) * (w x ^ (p - 2) / v x ^ (p - 1)) *
          ‖gradient w x - (w x / v x) • gradient v x‖ ^ 2 := by
  let F : ℝ → ℝ := fun r ↦ r ^ p
  let G : ℝ → ℝ := fun s ↦ s ^ (-(p - 1))
  have hF : ContDiffAt ℝ 2 F (w x) := Real.contDiffAt_rpow_const_of_ne hwx.ne'
  have hG : ContDiffAt ℝ 2 G (v x) := Real.contDiffAt_rpow_const_of_ne hvx.ne'
  have hFw : ContDiffAt ℝ 2 (F ∘ w) x := hF.comp x hw
  have hGv : ContDiffAt ℝ 2 (G ∘ v) x := hG.comp x hv
  have hcongr : (fun y ↦ w y ^ p / v y ^ (p - 1)) =ᶠ[𝓝 x] fun y ↦ (F ∘ w) y * (G ∘ v) y := by
    filter_upwards [hv.continuousAt.eventually (isOpen_Ioi.mem_nhds hvx)] with y hy
    dsimp [F, G]
    rw [Real.rpow_neg hy.le, div_eq_mul_inv]
  rw [laplacian_congr_nhds hcongr |>.eq_of_nhds, hFw.laplacian_fun_mul hGv]
  have hΔFw : Δ (F ∘ w) x =
      p * (p - 1) * w x ^ (p - 2) * ‖gradient w x‖ ^ 2 + p * w x ^ (p - 1) * Δ w x := by
    rw [hF.laplacian_comp hw]
    have hd1 : deriv F (w x) = p * w x ^ (p - 1) := Real.deriv_rpow_const (w x) p
    have hd2 : deriv (deriv F) (w x) = p * (p - 1) * w x ^ (p - 2) := by
      have hderiv : deriv F = fun r ↦ p * r ^ (p - 1) := Real.deriv_rpow_const' p
      rw [hderiv, deriv_const_mul_field, Real.deriv_rpow_const]
      ring_nf
    rw [hd1, hd2]
  have hΔGv : Δ (G ∘ v) x =
      p * (p - 1) * v x ^ (-p - 1) * ‖gradient v x‖ ^ 2 - (p - 1) * v x ^ (-p) * Δ v x := by
    rw [hG.laplacian_comp hv]
    have hd1 : deriv G (v x) = -(p - 1) * v x ^ (-p) := by
      rw [Real.deriv_rpow_const]
      ring_nf
    have hd2 : deriv (deriv G) (v x) = p * (p - 1) * v x ^ (-p - 1) := by
      have hderiv : deriv G = fun s ↦ -(p - 1) * s ^ (-(p - 1) - 1) :=
        Real.deriv_rpow_const' (-(p - 1))
      rw [hderiv, deriv_const_mul_field, Real.deriv_rpow_const]
      ring_nf
    rw [hd1, hd2]
    ring
  have hgradFw : gradient (F ∘ w) x = (p * w x ^ (p - 1)) • gradient w x := by
    have hdw := (hw.differentiableAt (by norm_num)).hasGradientAt
    exact ((Real.hasDerivAt_rpow_const (Or.inl hwx.ne')).comp_hasGradientAt hdw).gradient
  have hgradGv : gradient (G ∘ v) x = (-(p - 1) * v x ^ (-p)) • gradient v x := by
    have hdv := (hv.differentiableAt (by norm_num)).hasGradientAt
    have h := ((Real.hasDerivAt_rpow_const (p := -(p - 1))
      (Or.inl hvx.ne')).comp_hasGradientAt hdv).gradient
    rwa [show -(p - 1) - 1 = -p by ring] at h
  rw [hΔFw, hΔGv, hgradFw, hgradGv, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, Function.comp_apply, F, G]
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hwx.le hvx.le)]
  have hw2 : w x ^ p = w x ^ (p - 2) * w x ^ (2 : ℝ) := by
    rw [← Real.rpow_add hwx]
    ring_nf
  have hw1 : w x ^ (p - 1) = w x ^ (p - 2) * w x := by
    rw [← Real.rpow_add_one hwx.ne']
    ring_nf
  have hv1 : v x ^ (-p) = (v x ^ (p - 1))⁻¹ * (v x)⁻¹ := by
    rw [← Real.rpow_neg hvx.le, ← Real.rpow_neg_one, ← Real.rpow_add hvx]
    ring_nf
  have hv2 : v x ^ (-p - 1) = (v x ^ (p - 1))⁻¹ * (v x ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hvx.le, ← Real.rpow_neg hvx.le, ← Real.rpow_add hvx]
    ring_nf
  have hvp1 : v x ^ p = v x ^ (p - 1) * v x := by
    rw [← Real.rpow_add_one hvx.ne']
    ring_nf
  have hvn : v x ^ (-(p - 1)) = (v x ^ (p - 1))⁻¹ := Real.rpow_neg hvx.le (p - 1)
  rw [Real.div_rpow hwx.le hvx.le, Real.div_rpow hwx.le hvx.le, hvn, hw2, hw1, hvp1, hv1, hv2]
  simp only [Real.rpow_two]
  have hwne : w x ≠ 0 := hwx.ne'
  have hvne : v x ≠ 0 := hvx.ne'
  have hvpow : v x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hvx _).ne'
  field_simp
  ring

/-- Young's inequality in the Picone form `0 ≤ a ^ p - p * a * b ^ (p - 1) + (p - 1) * b ^ p`. -/
private theorem young_picone_ineq {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    0 ≤ a ^ p - p * a * b ^ (p - 1) + (p - 1) * b ^ p := by
  let q : ℝ := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]
    field_simp
    ring
  have hy := Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb (p - 1)) hpq
  have hmul : (b ^ (p - 1)) ^ q = b ^ p := by
    rw [← Real.rpow_mul hb]
    congr 1
    dsimp [q]
    field_simp
  rw [hmul] at hy
  have hy' := mul_le_mul_of_nonneg_left hy hp0.le
  have hdivq : p * (b ^ p / q) = (p - 1) * b ^ p := by
    dsimp [q]
    field_simp
  have hdivp : p * (a ^ p / p) = a ^ p := by field_simp
  rw [mul_add, hdivp, hdivq] at hy'
  linarith

/-- For `Δ v x < 0`, `|Δ v x| ^ (p - 2) * Δ v x = - |Δ v x| ^ (p - 1)`. -/
private theorem abs_rpow_sub_two_mul_of_neg {d p : ℝ} (hd : d < 0) :
    |d| ^ (p - 2) * d = -(|d| ^ (p - 1)) := by
  have habs : |d| = -d := abs_of_neg hd
  have hpos : 0 < |d| := abs_pos.mpr hd.ne
  calc |d| ^ (p - 2) * d
      = -(|d| ^ (p - 2) * |d|) := by rw [habs]; ring
    _ = -(|d| ^ (p - 1)) := by
      congr 1
      rw [← Real.rpow_add_one hpos.ne']
      ring_nf

/-- Second-order Picone identity: at any point `x` where `u` is `C^2` with `u x ≠ 0` and `v` is
`C^2` with `0 < v x`, `piconeSecondR p u v x = piconeSecondL p u v x` for `1 < p`. -/
theorem piconeSecondR_eq_piconeSecondL {p : ℝ} (hp : 1 < p) {u : E → ℂ} {v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hux : u x ≠ 0) (hv : ContDiffAt ℝ 2 v x) (hvx : 0 < v x) :
    piconeSecondR p u v x = piconeSecondL p u v x := by
  have hw : ContDiffAt ℝ 2 (fun y ↦ ‖u y‖) x := hu.norm ℝ hux
  have hwx : 0 < ‖u x‖ := norm_pos_iff.mpr hux
  have hΔ := laplacian_rpow_div_rpow (p := p) hw hwx hv hvx
  simp only [piconeSecondR_apply, piconeSecondL_apply]
  rw [hΔ]
  have hdv : Δ v x * (|Δ v x| ^ (p - 2) * Δ v x) = |Δ v x| ^ p := by
    by_cases hd : Δ v x = 0
    · simp [hd, Real.zero_rpow (zero_lt_one.trans hp).ne']
    · have habs : 0 < |Δ v x| := abs_pos.mpr hd
      calc Δ v x * (|Δ v x| ^ (p - 2) * Δ v x)
          = |Δ v x| ^ (p - 2) * (Δ v x ^ 2) := by ring
        _ = |Δ v x| ^ (p - 2) * |Δ v x| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
        _ = |Δ v x| ^ ((p - 2) + 2) := (Real.rpow_add habs _ _).symm
        _ = |Δ v x| ^ p := by ring_nf
  have hstep :
      (p * (‖u x‖ / v x) ^ (p - 1) * Δ (fun y ↦ ‖u y‖) x -
          (p - 1) * (‖u x‖ / v x) ^ p * Δ v x +
          p * (p - 1) * (‖u x‖ ^ (p - 2) / v x ^ (p - 1)) *
            ‖gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x‖ ^ 2) *
        (|Δ v x| ^ (p - 2) * Δ v x) =
      p * (‖u x‖ / v x) ^ (p - 1) * Δ (fun y ↦ ‖u y‖) x * (|Δ v x| ^ (p - 2) * Δ v x) -
        (p - 1) * (‖u x‖ / v x) ^ p * |Δ v x| ^ p +
        p * (p - 1) * (‖u x‖ ^ (p - 2) / v x ^ (p - 1)) * (|Δ v x| ^ (p - 2) * Δ v x) *
          ‖gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x‖ ^ 2 := by
    calc _ = p * (‖u x‖ / v x) ^ (p - 1) * Δ (fun y ↦ ‖u y‖) x * (|Δ v x| ^ (p - 2) * Δ v x) -
          (p - 1) * (‖u x‖ / v x) ^ p * (Δ v x * (|Δ v x| ^ (p - 2) * Δ v x)) +
          p * (p - 1) * (‖u x‖ ^ (p - 2) / v x ^ (p - 1)) * (|Δ v x| ^ (p - 2) * Δ v x) *
            ‖gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x‖ ^ 2 := by ring
      _ = _ := by rw [hdv]
  rw [hstep]
  ring

/-- Pointwise nonnegativity of the expanded second-order Picone functional `piconeSecondL` when
`1 < p`, `0 < v x`, and `Δ v x < 0`. -/
theorem piconeSecondL_nonneg {p : ℝ} (hp : 1 < p) {u : E → ℂ} {v : E → ℝ} {x : E}
    (hvx : 0 < v x) (hΔv : Δ v x < 0) :
    0 ≤ piconeSecondL p u v x := by
  rw [piconeSecondL_apply, abs_rpow_sub_two_mul_of_neg hΔv]
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hgrad : 0 ≤ p * (p - 1) * (‖u x‖ ^ (p - 2) / v x ^ (p - 1)) *
      |Δ v x| ^ (p - 1) * ‖gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x‖ ^ 2 := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp0 hp1) ?_) ?_) (sq_nonneg _)
    · exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hvx.le _)
    · exact Real.rpow_nonneg (abs_nonneg _) _
  have hr : 0 ≤ ‖u x‖ / v x := div_nonneg (norm_nonneg _) hvx.le
  have hYoung := young_picone_ineq (abs_nonneg (Δ (fun y ↦ ‖u y‖) x))
    (mul_nonneg hr (abs_nonneg (Δ v x))) hp
  rw [Real.mul_rpow hr (abs_nonneg _), Real.mul_rpow hr (abs_nonneg _)] at hYoung
  have hA : -(p * (‖u x‖ / v x) ^ (p - 1) * |Δ v x| ^ (p - 1) * |Δ (fun y ↦ ‖u y‖) x|) ≤
      p * (‖u x‖ / v x) ^ (p - 1) * |Δ v x| ^ (p - 1) * Δ (fun y ↦ ‖u y‖) x := by
    have hle : -|Δ (fun y ↦ ‖u y‖) x| ≤ Δ (fun y ↦ ‖u y‖) x := neg_abs_le _
    have hc : 0 ≤ p * (‖u x‖ / v x) ^ (p - 1) * |Δ v x| ^ (p - 1) :=
      mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hr _)) (Real.rpow_nonneg (abs_nonneg _) _)
    nlinarith
  linarith

/-- Pointwise nonnegativity of `piconeSecondR` when `1 < p`, `u` is `C^2` at `x` with `u x ≠ 0`,
`v` is `C^2` at `x`, `0 < v x`, and `Δ v x < 0`. -/
theorem piconeSecondR_nonneg {p : ℝ} (hp : 1 < p) {u : E → ℂ} {v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hux : u x ≠ 0) (hv : ContDiffAt ℝ 2 v x) (hvx : 0 < v x)
    (hΔv : Δ v x < 0) :
    0 ≤ piconeSecondR p u v x := by
  rw [piconeSecondR_eq_piconeSecondL hp hu hux hv hvx]
  exact piconeSecondL_nonneg hp hvx hΔv

/-- Key Bochner-type lower bound for the Laplacian of the regularized modulus:
`- ‖Δ u x‖ ≤ Δ (regMod ε u) x` everywhere for `C^2` complex-valued `u` and `0 < ε`. -/
private theorem neg_norm_laplacian_le_laplacian_regMod {ε : ℝ} (hε : 0 < ε)
    {u : E → ℂ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    -‖Δ u x‖ ≤ Δ (regMod ε u) x := by
  let w : E → ℝ := regMod ε u
  have hsq : ContDiffAt ℝ 2 (regModSq ε u) x := (hu.norm_sq ℝ).add contDiffAt_const
  have hw : ContDiffAt ℝ 2 w x := hsq.sqrt (regModSq_pos hε u x).ne'
  have hwx : 0 < w x := regMod_pos hε u x
  have hw_sq_eq : (fun y ↦ w y * w y) = fun y ↦ ‖u y‖ ^ 2 + ε ^ 2 := by
    funext y
    rw [← sq, regMod_sq, regModSq_apply]
  have hΔ_left : Δ (fun y ↦ w y * w y) x = 2 * w x * Δ w x + 2 * ‖gradient w x‖ ^ 2 := by
    rw [hw.laplacian_fun_mul hw, real_inner_self_eq_norm_sq]
    ring
  let b := stdOrthonormalBasis ℝ E
  have hΔ_right : Δ (fun y ↦ w y * w y) x =
      2 * ∑ i, ‖fderiv ℝ u x (b i)‖ ^ 2 + 2 * ⟪u x, Δ u x⟫_ℝ := by
    have hadd : (fun y ↦ ‖u y‖ ^ 2 + ε ^ 2) = (fun y ↦ ‖u y‖ ^ 2) + fun _ ↦ ε ^ 2 := rfl
    rw [hw_sq_eq, hadd, (hu.norm_sq ℝ).laplacian_add contDiffAt_const]
    simp only [laplacian_const, Pi.zero_apply, add_zero]
    exact hu.laplacian_norm_sq b
  have hgrad_le : ‖gradient w x‖ ^ 2 ≤ ∑ i, ‖fderiv ℝ u x (b i)‖ ^ 2 := by
    have hnorm : ‖gradient w x‖ ^ 2 = ∑ i, ⟪gradient w x, b i⟫_ℝ ^ 2 := by
      rw [← b.sum_sq_inner_left (gradient w x)]
    rw [hnorm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfd_eq : fderiv ℝ (fun y ↦ w y * w y) x (b i) =
        fderiv ℝ (fun y ↦ ‖u y‖ ^ 2 + ε ^ 2) x (b i) := by
      rw [hw_sq_eq]
    have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
    have hud : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
    have hfd1 : fderiv ℝ (fun y ↦ w y * w y) x (b i) = 2 * w x * ⟪gradient w x, b i⟫_ℝ := by
      rw [fderiv_fun_mul hwd hwd]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_left]
      ring
    have hfd2 : fderiv ℝ (fun y ↦ ‖u y‖ ^ 2 + ε ^ 2) x (b i) =
        2 * ⟪u x, fderiv ℝ u x (b i)⟫_ℝ := by
      rw [fderiv_add_const, hud.hasFDerivAt.norm_sq.fderiv]
      simp
      ring
    rw [hfd1, hfd2] at hfd_eq
    have hmul : w x * ⟪gradient w x, b i⟫_ℝ = ⟪u x, fderiv ℝ u x (b i)⟫_ℝ := by linarith
    have hsq_le : w x ^ 2 * ⟪gradient w x, b i⟫_ℝ ^ 2 ≤ w x ^ 2 * ‖fderiv ℝ u x (b i)‖ ^ 2 := by
      calc w x ^ 2 * ⟪gradient w x, b i⟫_ℝ ^ 2
          = (w x * ⟪gradient w x, b i⟫_ℝ) ^ 2 := by ring
        _ = ⟪u x, fderiv ℝ u x (b i)⟫_ℝ ^ 2 := by rw [hmul]
        _ ≤ (‖u x‖ * ‖fderiv ℝ u x (b i)‖) ^ 2 := by
          rw [← sq_abs]
          gcongr
          exact abs_real_inner_le_norm _ _
        _ = ‖u x‖ ^ 2 * ‖fderiv ℝ u x (b i)‖ ^ 2 := by ring
        _ ≤ (‖u x‖ ^ 2 + ε ^ 2) * ‖fderiv ℝ u x (b i)‖ ^ 2 := by
          gcongr
          exact le_add_of_nonneg_right (sq_nonneg ε)
        _ = w x ^ 2 * ‖fderiv ℝ u x (b i)‖ ^ 2 := by rw [← regModSq_apply, regMod_sq]
    exact le_of_mul_le_mul_left hsq_le (sq_pos_of_pos hwx)
  have hinner_ge : -(w x * ‖Δ u x‖) ≤ ⟪u x, Δ u x⟫_ℝ := by
    have hcs : -(‖u x‖ * ‖Δ u x‖) ≤ ⟪u x, Δ u x⟫_ℝ := by
      linarith [neg_abs_le ⟪u x, Δ u x⟫_ℝ, abs_real_inner_le_norm (u x) (Δ u x)]
    have hnorm_le : ‖u x‖ * ‖Δ u x‖ ≤ w x * ‖Δ u x‖ :=
      mul_le_mul_of_nonneg_right (norm_le_regMod ε u x) (norm_nonneg _)
    linarith
  have hprod : -(w x * ‖Δ u x‖) ≤ w x * Δ w x := by linarith
  have hmul : w x * (-‖Δ u x‖) ≤ w x * Δ w x := by linarith
  exact le_of_mul_le_mul_left hmul hwx

/-- At a zero of a `C^2` complex-valued function `u`, `regMod ε u` attains a global minimum, hence
`0 ≤ Δ (regMod ε u) x` for `0 < ε`. -/
private theorem zero_le_laplacian_regMod_of_eq_zero {ε : ℝ} (hε : 0 < ε)
    {u : E → ℂ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hux : u x = 0) :
    0 ≤ Δ (regMod ε u) x := by
  let w : E → ℝ := regMod ε u
  have hsq : ContDiffAt ℝ 2 (regModSq ε u) x := (hu.norm_sq ℝ).add contDiffAt_const
  have hw : ContDiffAt ℝ 2 w x := hsq.sqrt (regModSq_pos hε u x).ne'
  have hwx : 0 < w x := regMod_pos hε u x
  have hw_sq_eq : (fun y ↦ w y * w y) = fun y ↦ ‖u y‖ ^ 2 + ε ^ 2 := by
    funext y
    rw [← sq, regMod_sq, regModSq_apply]
  have hΔ_left : Δ (fun y ↦ w y * w y) x = 2 * w x * Δ w x + 2 * ‖gradient w x‖ ^ 2 := by
    rw [hw.laplacian_fun_mul hw, real_inner_self_eq_norm_sq]
    ring
  let b := stdOrthonormalBasis ℝ E
  have hΔ_right : Δ (fun y ↦ w y * w y) x =
      2 * ∑ i, ‖fderiv ℝ u x (b i)‖ ^ 2 + 2 * ⟪u x, Δ u x⟫_ℝ := by
    have hadd : (fun y ↦ ‖u y‖ ^ 2 + ε ^ 2) = (fun y ↦ ‖u y‖ ^ 2) + fun _ ↦ ε ^ 2 := rfl
    rw [hw_sq_eq, hadd, (hu.norm_sq ℝ).laplacian_add contDiffAt_const]
    simp only [laplacian_const, Pi.zero_apply, add_zero]
    exact hu.laplacian_norm_sq b
  have hgrad_zero : ‖gradient w x‖ ^ 2 = 0 := by
    have hnorm : ‖gradient w x‖ ^ 2 = ∑ i, ⟪gradient w x, b i⟫_ℝ ^ 2 := by
      rw [← b.sum_sq_inner_left (gradient w x)]
    rw [hnorm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfd_eq : fderiv ℝ (fun y ↦ w y * w y) x (b i) =
        fderiv ℝ (fun y ↦ ‖u y‖ ^ 2 + ε ^ 2) x (b i) := by
      rw [hw_sq_eq]
    have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
    have hud : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
    have hfd1 : fderiv ℝ (fun y ↦ w y * w y) x (b i) = 2 * w x * ⟪gradient w x, b i⟫_ℝ := by
      rw [fderiv_fun_mul hwd hwd]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_left]
      ring
    have hfd2 : fderiv ℝ (fun y ↦ ‖u y‖ ^ 2 + ε ^ 2) x (b i) =
        2 * ⟪u x, fderiv ℝ u x (b i)⟫_ℝ := by
      rw [fderiv_add_const, hud.hasFDerivAt.norm_sq.fderiv]
      simp
      ring
    rw [hfd1, hfd2, hux, inner_zero_left, mul_zero] at hfd_eq
    have hinner0 : ⟪gradient w x, b i⟫_ℝ = 0 := by
      rcases mul_eq_zero.mp hfd_eq with h2w | h0
      · linarith
      · exact h0
    simp [hinner0]
  have hsum_nn : 0 ≤ ∑ i, ‖fderiv ℝ u x (b i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hux, inner_zero_left, mul_zero, add_zero] at hΔ_right
  have hprod : 0 ≤ w x * Δ w x := by linarith
  exact nonneg_of_mul_nonneg_right hprod hwx

/-- Pointwise comparison `- |Δ |u| x| ≤ Δ (regMod ε u) x` at any point where `u` is `C^2` and
`u x ≠ 0`, proved via `Δ (regMod ε u ^ 2) = Δ (‖u‖ ^ 2)` and `‖∇(regMod ε u)‖ ≤ ‖∇‖u‖‖`. -/
private theorem neg_abs_laplacian_norm_le_laplacian_regMod {ε : ℝ} (hε : 0 < ε)
    {u : E → ℂ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hux : u x ≠ 0) :
    -|Δ (fun y ↦ ‖u y‖) x| ≤ Δ (regMod ε u) x := by
  let w : E → ℝ := regMod ε u
  let r : E → ℝ := fun y ↦ ‖u y‖
  have hsq : ContDiffAt ℝ 2 (regModSq ε u) x := (hu.norm_sq ℝ).add contDiffAt_const
  have hw : ContDiffAt ℝ 2 w x := hsq.sqrt (regModSq_pos hε u x).ne'
  have hr : ContDiffAt ℝ 2 r x := by
    have hnsq : ContDiffAt ℝ 2 (fun y ↦ ‖u y‖ ^ 2) x := hu.norm_sq ℝ
    have hsqrt : ContDiffAt ℝ 2 (fun y ↦ Real.sqrt (‖u y‖ ^ 2)) x :=
      hnsq.sqrt (sq_pos_of_pos (norm_pos_iff.mpr hux)).ne'
    refine hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact (Real.sqrt_sq (norm_nonneg (u y))).symm
  have hwx : 0 < w x := regMod_pos hε u x
  have hrx_nn : 0 ≤ r x := norm_nonneg (u x)
  have hw_sq_eq : (fun y ↦ w y * w y) = (fun y ↦ r y * r y) + fun _ ↦ ε ^ 2 := by
    funext y
    simp only [Pi.add_apply, ← sq, w, r, regMod_sq, regModSq_apply]
  have hΔ_left : Δ (fun y ↦ w y * w y) x = 2 * w x * Δ w x + 2 * ‖gradient w x‖ ^ 2 := by
    rw [hw.laplacian_fun_mul hw, real_inner_self_eq_norm_sq]
    ring
  have hΔ_right : Δ (fun y ↦ w y * w y) x = 2 * r x * Δ r x + 2 * ‖gradient r x‖ ^ 2 := by
    rw [hw_sq_eq, (hr.mul hr).laplacian_add contDiffAt_const]
    simp only [laplacian_const, Pi.zero_apply, add_zero]
    rw [hr.laplacian_fun_mul hr, real_inner_self_eq_norm_sq]
    ring
  let b := stdOrthonormalBasis ℝ E
  have hgrad_le : ‖gradient w x‖ ^ 2 ≤ ‖gradient r x‖ ^ 2 := by
    rw [← b.sum_sq_inner_left (gradient w x), ← b.sum_sq_inner_left (gradient r x)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hfd_eq : fderiv ℝ (fun y ↦ w y * w y) x (b i) =
        fderiv ℝ (fun y ↦ r y * r y + ε ^ 2) x (b i) := by
      change fderiv ℝ (fun y ↦ w y * w y) x (b i) =
        fderiv ℝ ((fun y ↦ r y * r y) + fun _ ↦ ε ^ 2) x (b i)
      rw [hw_sq_eq]
    have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
    have hrd : DifferentiableAt ℝ r x := hr.differentiableAt (by norm_num)
    have hfd1 : fderiv ℝ (fun y ↦ w y * w y) x (b i) = 2 * w x * ⟪gradient w x, b i⟫_ℝ := by
      rw [fderiv_fun_mul hwd hwd]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_left]
      ring
    have hfd2 : fderiv ℝ (fun y ↦ r y * r y + ε ^ 2) x (b i) =
        2 * r x * ⟪gradient r x, b i⟫_ℝ := by
      rw [fderiv_add_const, fderiv_fun_mul hrd hrd]
      simp only [add_apply, smul_apply, smul_eq_mul, inner_gradient_left]
      ring
    rw [hfd1, hfd2] at hfd_eq
    have hmul : w x * ⟪gradient w x, b i⟫_ℝ = r x * ⟪gradient r x, b i⟫_ℝ := by linarith
    have hsq_le : w x ^ 2 * ⟪gradient w x, b i⟫_ℝ ^ 2 ≤
        w x ^ 2 * ⟪gradient r x, b i⟫_ℝ ^ 2 := by
      calc w x ^ 2 * ⟪gradient w x, b i⟫_ℝ ^ 2
          = (w x * ⟪gradient w x, b i⟫_ℝ) ^ 2 := by ring
        _ = (r x * ⟪gradient r x, b i⟫_ℝ) ^ 2 := by rw [hmul]
        _ = r x ^ 2 * ⟪gradient r x, b i⟫_ℝ ^ 2 := by ring
        _ ≤ (r x ^ 2 + ε ^ 2) * ⟪gradient r x, b i⟫_ℝ ^ 2 := by
          gcongr
          exact le_add_of_nonneg_right (sq_nonneg ε)
        _ = w x ^ 2 * ⟪gradient r x, b i⟫_ℝ ^ 2 := by
          simp only [w, r, regMod_sq, regModSq_apply]
    exact le_of_mul_le_mul_left hsq_le (sq_pos_of_pos hwx)
  have hr_le_w : r x ≤ w x := norm_le_regMod ε u x
  have hrx_Δr : -(w x * |Δ r x|) ≤ r x * Δ r x := by
    have h1 : -(r x * |Δ r x|) ≤ r x * Δ r x := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (Δ r x)) hrx_nn
      linarith
    have h2 : r x * |Δ r x| ≤ w x * |Δ r x| :=
      mul_le_mul_of_nonneg_right hr_le_w (abs_nonneg _)
    linarith
  have hprod : w x * (-|Δ r x|) ≤ w x * Δ w x := by linarith
  exact le_of_mul_le_mul_left hprod hwx

/-- Shared regularized second-order Picone lower bound given any nonnegative `a` satisfying
`-a ≤ Δ (regMod ε u) x`. -/
private theorem piconeSecondReg_ge_of_lower_bound {p ε a : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (ha : 0 ≤ a) {u : E → ℂ} {v : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (hvx : 0 < v x) (hΔv : Δ v x < 0)
    (hΔ : -a ≤ Δ (regMod ε u) x) :
    -(ε ^ p * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x) ≤
      a ^ p - Δ (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) x *
        |Δ v x| ^ (p - 2) * Δ v x := by
  let w : E → ℝ := regMod ε u
  have hw : ContDiffAt ℝ 2 w x :=
    ((hu.norm_sq ℝ).add contDiffAt_const).sqrt (regModSq_pos hε u x).ne'
  have hwx : 0 < w x := regMod_pos hε u x
  have hvp : ContDiffAt ℝ 2 (fun y ↦ v y ^ (-(p - 1))) x := hv.rpow_const_of_ne hvx.ne'
  have hnum : ContDiffAt ℝ 2 (fun y ↦ w y ^ p / v y ^ (p - 1)) x :=
    (hw.rpow_const_of_ne hwx.ne').div (hv.rpow_const_of_ne hvx.ne')
      (Real.rpow_pos_of_pos hvx _).ne'
  have hcongr : (fun y ↦ (w y ^ p - ε ^ p) / v y ^ (p - 1)) =ᶠ[𝓝 x]
      fun y ↦ w y ^ p / v y ^ (p - 1) - ε ^ p * v y ^ (-(p - 1)) := by
    filter_upwards [hv.continuousAt.eventually (isOpen_Ioi.mem_nhds hvx)] with y hy
    simp_rw [sub_div, div_eq_mul_inv, Real.rpow_neg hy.le]
  have hΔsplit : Δ (fun y ↦ (w y ^ p - ε ^ p) / v y ^ (p - 1)) x =
      Δ (fun y ↦ w y ^ p / v y ^ (p - 1)) x - ε ^ p * Δ (fun y ↦ v y ^ (-(p - 1))) x := by
    have hsub : (fun y ↦ w y ^ p / v y ^ (p - 1) - ε ^ p * v y ^ (-(p - 1))) =
        (fun y ↦ w y ^ p / v y ^ (p - 1)) - fun y ↦ ε ^ p • v y ^ (-(p - 1)) := rfl
    rw [(laplacian_congr_nhds hcongr).eq_of_nhds, hsub,
      hnum.laplacian_sub (hvp.const_smul (ε ^ p))]
    change Δ (fun y ↦ w y ^ p / v y ^ (p - 1)) x - Δ (ε ^ p • fun y ↦ v y ^ (-(p - 1))) x = _
    rw [laplacian_smul (𝕜 := ℝ) (ε ^ p) hvp, smul_eq_mul]
  rw [hΔsplit]
  have hprod_dv :
      (Δ (fun y ↦ w y ^ p / v y ^ (p - 1)) x - ε ^ p * Δ (fun y ↦ v y ^ (-(p - 1))) x) *
          |Δ v x| ^ (p - 2) * Δ v x =
        -((Δ (fun y ↦ w y ^ p / v y ^ (p - 1)) x - ε ^ p * Δ (fun y ↦ v y ^ (-(p - 1))) x) *
          |Δ v x| ^ (p - 1)) := by
    rw [mul_assoc, abs_rpow_sub_two_mul_of_neg hΔv, mul_neg]
  rw [hprod_dv]
  have hΔw := laplacian_rpow_div_rpow (p := p) hw hwx hv hvx
  have hdv_pos : -Δ v x * |Δ v x| ^ (p - 1) = |Δ v x| ^ p := by
    have habs : |Δ v x| = -Δ v x := abs_of_neg hΔv
    have hpos : 0 < |Δ v x| := abs_pos.mpr hΔv.ne
    rw [← habs, ← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
    ring_nf
  have hmain : 0 ≤ a ^ p + Δ (fun y ↦ w y ^ p / v y ^ (p - 1)) x * |Δ v x| ^ (p - 1) := by
    rw [hΔw]
    have hp0 : 0 ≤ p := zero_le_one.trans hp.le
    have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
    have hr : 0 ≤ w x / v x := div_nonneg hwx.le hvx.le
    have hgrad : 0 ≤ p * (p - 1) * (w x ^ (p - 2) / v x ^ (p - 1)) * |Δ v x| ^ (p - 1) *
        ‖gradient w x - (w x / v x) • gradient v x‖ ^ 2 := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp0 hp1) ?_) ?_) (sq_nonneg _)
      · exact div_nonneg (Real.rpow_nonneg hwx.le _) (Real.rpow_nonneg hvx.le _)
      · exact Real.rpow_nonneg (abs_nonneg _) _
    have hYoung := young_picone_ineq ha (mul_nonneg hr (abs_nonneg (Δ v x))) hp
    rw [Real.mul_rpow hr (abs_nonneg _), Real.mul_rpow hr (abs_nonneg _)] at hYoung
    have hc : 0 ≤ p * (w x / v x) ^ (p - 1) * |Δ v x| ^ (p - 1) :=
      mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hr _)) (Real.rpow_nonneg (abs_nonneg _) _)
    have hΔu := mul_le_mul_of_nonneg_left hΔ hc
    have hcomb :
        (p * (w x / v x) ^ (p - 1) * Δ w x - (p - 1) * (w x / v x) ^ p * Δ v x +
            p * (p - 1) * (w x ^ (p - 2) / v x ^ (p - 1)) *
              ‖gradient w x - (w x / v x) • gradient v x‖ ^ 2) * |Δ v x| ^ (p - 1) =
          p * (w x / v x) ^ (p - 1) * |Δ v x| ^ (p - 1) * Δ w x +
            (p - 1) * (w x / v x) ^ p * (-Δ v x * |Δ v x| ^ (p - 1)) +
            p * (p - 1) * (w x ^ (p - 2) / v x ^ (p - 1)) * |Δ v x| ^ (p - 1) *
              ‖gradient w x - (w x / v x) • gradient v x‖ ^ 2 := by
      ring
    rw [hcomb, hdv_pos]
    linarith
  linarith

/-- Smooth regularized complex-valued second-order Picone inequality: for `1 < p`, `0 < ε`,
`ContDiffAt ℝ 2 u x`, `ContDiffAt ℝ 2 v x`, `0 < v x`, and `Δ v x < 0`, we have
`-(ε ^ p * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x) ≤ piconeSecondRegR p ε u v x`
everywhere on `E`, without assuming `u x ≠ 0`. -/
theorem piconeSecondRegR_ge {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) {u : E → ℂ} {v : E → ℝ}
    {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hvx : 0 < v x)
    (hΔv : Δ v x < 0) :
    -(ε ^ p * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x) ≤
      piconeSecondRegR p ε u v x := by
  rw [piconeSecondRegR_apply]
  have h := piconeSecondReg_ge_of_lower_bound hp hε (norm_nonneg (Δ u x)) hu hv hvx hΔv
    (neg_norm_laplacian_le_laplacian_regMod hε hu)
  linarith

/-- Smooth regularized second-order Picone lower bound against `|Δ |u||^p` (zeroed on `{u = 0}`),
valid at every `x : E` without assuming `u x ≠ 0` or `C^2` regularity of `‖u‖`. -/
theorem piconeSecondRegAbs_ge {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) {u : E → ℂ} {v : E → ℝ}
    {x : E} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hvx : 0 < v x)
    (hΔv : Δ v x < 0) :
    -(ε ^ p * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x) ≤
      (if u x ≠ 0 then |Δ (fun y ↦ ‖u y‖) x| ^ p else 0) -
        Δ (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) x *
          |Δ v x| ^ (p - 2) * Δ v x := by
  split_ifs with hux
  · exact piconeSecondReg_ge_of_lower_bound hp hε (abs_nonneg _) hu hv hvx hΔv
      (neg_abs_laplacian_norm_le_laplacian_regMod hε hu hux)
  · have h0 := piconeSecondReg_ge_of_lower_bound (a := 0) hp hε le_rfl hu hv hvx hΔv
      (by simpa using zero_le_laplacian_regMod_of_eq_zero hε hu (not_ne_iff.mp hux))
    simpa [Real.zero_rpow (zero_lt_one.trans hp).ne'] using h0

end PiconeTheorems

section RegularizedSupport

variable {E : Type*} [TopologicalSpace E]

/-- When `0 ≤ ε`, the topological support of the regularized quotient lies inside `tsupport u`. -/
theorem tsupport_regMod_quot_subset (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (u : E → ℂ) (v : E → ℝ) :
    tsupport (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) ⊆ tsupport u := by
  refine closure_minimal (Set.Subset.trans ?_ subset_closure) (isClosed_tsupport u)
  intro y hy
  by_contra huy
  simp only [Function.mem_support, ne_eq, not_not] at huy hy
  apply hy
  simp [huy, Real.sqrt_sq hε]

/-- When `0 ≤ ε` and `u` has compact support, the regularized quotient has compact support. -/
theorem hasCompactSupport_regMod_quot (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {u : E → ℂ}
    (huc : HasCompactSupport u) (v : E → ℝ) :
    HasCompactSupport (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) :=
  huc.mono' ((subset_tsupport _).trans (tsupport_regMod_quot_subset p hε u v))

end RegularizedSupport

section RegularizedTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any domain `s` where `u` and `v` are `C^2` and `0 < v`, the regularized quotient
`y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)` is `C^2` on `s` whenever `0 < ε`. -/
theorem contDiffOn_regMod_quot (p : ℝ) {ε : ℝ} (hε : 0 < ε) {s : Set E}
    {u : E → ℂ} {v : E → ℝ} (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 2 v s)
    (hvpos : ∀ x ∈ s, 0 < v x) :
    ContDiffOn ℝ 2 (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) s := by
  have hsq : ContDiffOn ℝ 2 (regModSq ε u) s := (hu.norm_sq ℝ).add contDiffOn_const
  have hw : ContDiffOn ℝ 2 (regMod ε u) s := hsq.sqrt fun x _ ↦ (regModSq_pos hε u x).ne'
  have hnum : ContDiffOn ℝ 2 (fun y ↦ (regMod ε u y) ^ p - ε ^ p) s :=
    (hw.rpow_const_of_ne fun x _ ↦ (regMod_pos hε u x).ne').sub contDiffOn_const
  have hden : ContDiffOn ℝ 2 (fun y ↦ v y ^ (p - 1)) s :=
    hv.rpow_const_of_ne fun x hx ↦ (hvpos x hx).ne'
  exact hnum.div hden fun x hx ↦ (Real.rpow_pos_of_pos (hvpos x hx) _).ne'

/-- When `u` is `C^2` on an open set `Ω` with `tsupport u ⊆ Ω`, `v` is `C^2` and positive on `Ω`,
and `0 < ε`, the regularized quotient is globally `C^2` on `E`. -/
theorem contDiff_regMod_quot (p : ℝ) {ε : ℝ} (hε : 0 < ε) {Ω : TopologicalSpace.Opens E}
    {u : E → ℂ} {v : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hsupp : tsupport u ⊆ Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hvpos : ∀ x ∈ Ω, 0 < v x) :
    ContDiff ℝ 2 (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact (contDiffOn_regMod_quot p hε hu hv hvpos).contDiffAt (Ω.isOpen.mem_nhds hx)
  · have hnx : x ∈ (tsupport u)ᶜ := fun h ↦ hx (hsupp h)
    have heq : (fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnx] with y hy
      have huy : u y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [huy, Real.sqrt_sq hε.le]
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- Bundled `C^2` compactly supported test function `((regMod ε u) ^ p - ε ^ p) / v ^ (p - 1)` in
`𝓓^{2}(Ω, ℝ)` associated to a `C^2` complex-valued function `u` with compact support inside `Ω`
and a positive `C^2` function `v` on `Ω`. -/
noncomputable def regModQuotTestFunction (p ε : ℝ) (hε : 0 < ε)
    {Ω : TopologicalSpace.Opens E} {u : E → ℂ} {v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (huc : HasCompactSupport u) (hsupp : tsupport u ⊆ Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hvpos : ∀ x ∈ Ω, 0 < v x) : 𝓓^{2}(Ω, ℝ) where
  toFun y := ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1)
  contDiff' := contDiff_regMod_quot p hε hu hsupp hv hvpos
  hasCompactSupport' := hasCompactSupport_regMod_quot p hε.le huc v
  tsupport_subset' := (tsupport_regMod_quot_subset p hε.le u v).trans hsupp

/-- Function-level unfolding of `regModQuotTestFunction`. -/
theorem regModQuotTestFunction_def (p ε : ℝ) (hε : 0 < ε)
    {Ω : TopologicalSpace.Opens E} {u : E → ℂ} {v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (huc : HasCompactSupport u) (hsupp : tsupport u ⊆ Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hvpos : ∀ x ∈ Ω, 0 < v x) :
    (regModQuotTestFunction p ε hε hu huc hsupp hv hvpos : E → ℝ) =
      fun y ↦ ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1) :=
  rfl

/-- Evaluation of `regModQuotTestFunction` at a point. -/
@[simp, grind =]
theorem regModQuotTestFunction_apply (p ε : ℝ) (hε : 0 < ε)
    {Ω : TopologicalSpace.Opens E} {u : E → ℂ} {v : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (huc : HasCompactSupport u) (hsupp : tsupport u ⊆ Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hvpos : ∀ x ∈ Ω, 0 < v x) (y : E) :
    regModQuotTestFunction p ε hε hu huc hsupp hv hvpos y =
      ((regMod ε u y) ^ p - ε ^ p) / v y ^ (p - 1) :=
  rfl

end RegularizedTestFunction

section NonVacuityWitness

private theorem laplacian_ten_sub_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (10 : ℝ) - ‖y‖ ^ 2) x = -6 := by
  have hsub := contDiffAt_const (c := (10 : ℝ)).laplacian_sub
    (contDiff_norm_sq ℝ).contDiffAt (x := x)
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (10 : ℝ) - ‖y‖ ^ 2) =
      (fun _ ↦ 10) - fun y ↦ ‖y‖ ^ 2 := rfl
  rw [heq, hsub]
  simp [TauCeti.laplacian_norm_sq]
  norm_num

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` with `p = 3`,
`v x = 10 - ‖x‖ ^ 2`, and `u x = 1 + ‖x‖ ^ 2`: on the ball `‖x‖ < 3`, all hypotheses of
`piconeSecondR_eq_piconeSecondL`, `piconeSecondL_nonneg`, `piconeSecondR_nonneg`, and
`piconeSecondRegR_ge` are jointly satisfied, with `Δ v x = -6 < 0` and strict positivity at `0`. -/
theorem piconeSecond_witness_three :
    let u : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)
    let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 10 - ‖x‖ ^ 2
    let p : ℝ := 3
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3,
      ContDiffAt ℝ 2 u x ∧ u x ≠ 0 ∧ ContDiffAt ℝ 2 v x ∧ 0 < v x ∧ Δ v x = -6 ∧
        piconeSecondR p u v x = piconeSecondL p u v x ∧ 0 ≤ piconeSecondR p u v x ∧
        -(1 ^ p * |Δ v x| ^ (p - 1) * Δ (fun y ↦ v y ^ (-(p - 1))) x) ≤
          piconeSecondRegR p 1 u v x) ∧
      0 < piconeSecondR p u v 0 := by
  intro u v p
  have hp : (1 : ℝ) < p := by norm_num [p]
  have hu : ContDiff ℝ 2 u :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_norm_sq ℝ))
  have hv : ContDiff ℝ 2 v := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hΔv : ∀ x, Δ v x = -6 := laplacian_ten_sub_norm_sq
  have hux_ne : ∀ x, u x ≠ 0 := fun x ↦ by
    dsimp [u]
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hxlt : ‖x‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hvpos : 0 < v x := by
      dsimp [v]
      nlinarith [norm_nonneg x]
    have hΔvx : Δ v x < 0 := by rw [hΔv x]; norm_num
    refine ⟨hu.contDiffAt, hux_ne x, hv.contDiffAt, hvpos, hΔv x,
      piconeSecondR_eq_piconeSecondL hp hu.contDiffAt (hux_ne x) hv.contDiffAt hvpos,
      piconeSecondR_nonneg hp hu.contDiffAt (hux_ne x) hv.contDiffAt hvpos hΔvx,
      piconeSecondRegR_ge hp one_pos hu.contDiffAt hv.contDiffAt hvpos hΔvx⟩
  · have hv0 : 0 < v 0 := by norm_num [v]
    have hΔv0 : Δ v 0 = -6 := hΔv 0
    have heq := piconeSecondR_eq_piconeSecondL hp (hu.contDiffAt (x := 0)) (hux_ne 0)
      (hv.contDiffAt (x := 0)) hv0
    rw [heq, piconeSecondL_apply, hΔv0]
    have hΔu0 : Δ (fun y ↦ ‖u y‖) 0 = 6 := by
      have hnorm : (fun y ↦ ‖u y‖) = fun y ↦ 1 + ‖y‖ ^ 2 := by
        funext y
        dsimp [u]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm, show (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ 2) =
        (fun _ ↦ 1) + fun y ↦ ‖y‖ ^ 2 from rfl,
        (contDiffAt_const (c := (1 : ℝ))).laplacian_add (contDiff_norm_sq ℝ).contDiffAt]
      simp [TauCeti.laplacian_norm_sq]
      norm_num
    rw [hΔu0]
    have hgrad_sq : 0 ≤ ‖gradient (fun y ↦ ‖u y‖) 0 - (‖u 0‖ / v 0) • gradient v 0‖ ^ 2 :=
      sq_nonneg _
    norm_num [p, u, v] at hgrad_sq ⊢
    nlinarith [hgrad_sq]

/-- Non-vacuity witness for `regModQuotTestFunction` on `EuclideanSpace ℝ (Fin 3)` over
`Ω = Metric.ball 0 3` with `p = 3`, `ε = 1`, `v x = 10 - ‖x‖ ^ 2`, and a smooth compactly
supported bump `u x = (Real.smoothTransition (2 - ‖x‖ ^ 2) : ℂ)` that vanishes near `‖x‖ = 2`
and equals `1` at `0`. -/
theorem regModQuotTestFunction_witness_three :
    ∃ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
      (u : EuclideanSpace ℝ (Fin 3) → ℂ) (v : EuclideanSpace ℝ (Fin 3) → ℝ)
      (φ : 𝓓^{2}(Ω, ℝ)),
      φ 0 = (Real.sqrt 2 ^ (3 : ℝ) - 1) / 10 ^ (2 : ℝ) ∧
        (∃ x ∈ Ω, u x = 0 ∧
          -(1 ^ (3 : ℝ) * |Δ v x| ^ ((3 : ℝ) - 1) * Δ (fun y ↦ v y ^ (-((3 : ℝ) - 1))) x) ≤
            piconeSecondRegR 3 1 u v x) := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 3, Metric.isOpen_ball⟩
  let u : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ (Real.smoothTransition (2 - ‖x‖ ^ 2) : ℂ)
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 10 - ‖x‖ ^ 2
  have hu : ContDiff ℝ 2 u :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hv : ContDiff ℝ 2 v := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hts : tsupport u ⊆ Metric.closedBall 0 2 := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support, ne_eq] at hx
    have hpos : 0 < 2 - ‖x‖ ^ 2 := by
      by_contra hle
      exact hx (by simp [u, Real.smoothTransition.zero_of_nonpos (not_lt.mp hle)])
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x]
  have huc : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
      (subset_tsupport u |>.trans hts)
  have hsupp : tsupport u ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    hts.trans (Metric.closedBall_subset_ball (by norm_num))
  have hvpos : ∀ x ∈ Ω, 0 < v x := fun x hx ↦ by
    have hxlt : ‖x‖ < 3 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    dsimp [v]
    nlinarith [norm_nonneg x]
  let φ : 𝓓^{2}(Ω, ℝ) :=
    regModQuotTestFunction 3 1 one_pos hu.contDiffOn huc hsupp hv.contDiffOn hvpos
  refine ⟨Ω, u, v, φ, ?_, ?_⟩
  · have hu0 : u 0 = 1 := by simp [u]
    simp [φ, regModQuotTestFunction_apply, regMod_apply, regModSq_apply, hu0, v]
    norm_num
  · let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 2
    have hx₀_norm : ‖x₀‖ = 2 := by
      simp [x₀, PiLp.norm_single]
    have hx₀_mem : x₀ ∈ Ω := by
      change x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3
      rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
      norm_num
    have hx₀_u : u x₀ = 0 := by
      simp [u, hx₀_norm]
      norm_num
    have hΔvx₀ : Δ v x₀ < 0 := by
      rw [laplacian_ten_sub_norm_sq x₀]
      norm_num
    exact ⟨x₀, hx₀_mem, hx₀_u,
      piconeSecondRegR_ge (by norm_num) one_pos hu.contDiffAt hv.contDiffAt (hvpos x₀ hx₀_mem)
        hΔvx₀⟩

end NonVacuityWitness

end Papers.arxiv_2101_07008
