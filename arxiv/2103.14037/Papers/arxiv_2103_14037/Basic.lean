module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, Ramkrishna M. Dhaigude,
   "Alternative proofs of Shafer's inequality for inverse hyperbolic tangent", arXiv:2103.14037
   (v1), https://arxiv.org/abs/2103.14037, DOI: https://doi.org/10.7153/jmi-2022-16-61. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Basic Definitions and Hyperbolic Reduction for Shafer's `artanh` Inequality

Core definitions and hyperbolic transformations for Yogesh J. Bagul and Ramkrishna M. Dhaigude,
*Alternative proofs of Shafer's inequality for inverse hyperbolic tangent*, `arXiv:2103.14037v2`.

## Main declarations

- `Papers.arxiv_2103_14037.zhuH`: the auxiliary function
  $H(x) = (25 - (8 x / \mathrm{artanh} x - 3)^2) / x^2$ on $(0, \sqrt{15}/4)$.
- `Papers.arxiv_2103_14037.zhuNumer`, `Papers.arxiv_2103_14037.zhuDenom`,
  `Papers.arxiv_2103_14037.zhuQuot`: the numerator $A(t)$, corrected denominator
  $B(t) = t^2 \sinh^2 t$, and quotient $I(t) = A(t) / B(t)$ under $t = \mathrm{artanh} x$.
- `Papers.arxiv_2103_14037.zhuH_eq_sixteen_mul_zhuQuot`: the identity $H(\tanh t) = 16 I(t)$
  for $t \ne 0$.
- `Papers.arxiv_2103_14037.shafer_ineq_iff_zhuH_lt`: equivalence between Shafer's inequality
  on $(0, \sqrt{15}/4)$ and $H(x) < 80 / 3$.

## Source correspondence

- `main.tex` (`arXiv:2103.14037v2`):
  - Theorem (``, ``, lines 69–74): target inequality
    on $(0, \sqrt{15}/4)$.
  - Section 1 (lines 77–88): definitions of $H(x)$, $A(t)$, corrected $B(t) = t^2 \sinh^2 t$,
    $I(t) = A(t)/B(t)$, and the relation $H(x) = 16 I(t)$ for $t = \tanh^{-1} x$.
  - Section 2 (lines 116–121, 158–159): hyperbolic substitution $t = \tanh^{-1} x$ and boundary
    value $H(0^+) = 80/3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_14037

/-- The auxiliary function
$H(x) = \left(25 - \left(\frac{8x}{\mathrm{artanh} x} - 3\right)^2\right) / x^2$
studied on $(0, \sqrt{15}/4)$. -/
@[expose] noncomputable def zhuH (x : ℝ) : ℝ :=
  (25 - (8 * x / Real.artanh x - 3) ^ 2) / x ^ 2

theorem zhuH_def (x : ℝ) :
    zhuH x = (25 - (8 * x / Real.artanh x - 3) ^ 2) / x ^ 2 := rfl

/-- The hyperbolic numerator
$A(t) = -4 \sinh^2 t + 3 t \sinh t \cosh t + t^2 \cosh^2 t$ of $I(t)$. -/
@[expose] noncomputable def zhuNumer (t : ℝ) : ℝ :=
  -4 * Real.sinh t ^ 2 + 3 * t * Real.sinh t * Real.cosh t + t ^ 2 * Real.cosh t ^ 2

theorem zhuNumer_def (t : ℝ) :
    zhuNumer t = -4 * Real.sinh t ^ 2 + 3 * t * Real.sinh t * Real.cosh t +
      t ^ 2 * Real.cosh t ^ 2 := rfl

/-- The corrected hyperbolic denominator $B(t) = t^2 \sinh^2 t$ of $I(t)$. -/
@[expose] noncomputable def zhuDenom (t : ℝ) : ℝ :=
  t ^ 2 * Real.sinh t ^ 2

theorem zhuDenom_def (t : ℝ) : zhuDenom t = t ^ 2 * Real.sinh t ^ 2 := rfl

/-- The hyperbolic quotient $I(t) = A(t) / B(t)$. -/
@[expose] noncomputable def zhuQuot (t : ℝ) : ℝ :=
  zhuNumer t / zhuDenom t

theorem zhuQuot_def (t : ℝ) : zhuQuot t = zhuNumer t / zhuDenom t := rfl

private lemma sqrt_fifteen_div_four_pos : 0 < Real.sqrt 15 / 4 := by
  positivity

/-- The upper endpoint $\sqrt{15}/4$ is strictly less than $1$. -/
theorem sqrt_fifteen_div_four_lt_one : Real.sqrt 15 / 4 < 1 := by
  rw [div_lt_one (by norm_num)]
  have h : Real.sqrt 15 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- For $0 < x < \sqrt{15}/4$, the radicand $25 - \frac{80}{3} x^2$ is strictly positive. -/
theorem twenty_five_sub_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.sqrt 15 / 4) :
    0 < 25 - 80 / 3 * x ^ 2 := by
  have hx_sq : x ^ 2 < (Real.sqrt 15 / 4) ^ 2 := pow_lt_pow_left₀ hx1 hx0.le (by norm_num)
  have hsq : (Real.sqrt 15 / 4) ^ 2 = 15 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith

/-- Mapping $(0, \sqrt{15}/4)$ into $(0, \mathrm{artanh}(\sqrt{15}/4))$ via `Real.artanh`. -/
theorem artanh_mem_Ioo_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.sqrt 15 / 4) :
    Real.artanh x ∈ Set.Ioo 0 (Real.artanh (Real.sqrt 15 / 4)) := by
  refine ⟨Real.artanh_pos ⟨hx0, hx1.trans sqrt_fifteen_div_four_lt_one⟩, ?_⟩
  exact Real.artanh_lt_artanh (by linarith) sqrt_fifteen_div_four_lt_one hx1

/-- Mapping $(0, \mathrm{artanh}(\sqrt{15}/4))$ into $(0, \sqrt{15}/4)$ via `Real.tanh`. -/
theorem tanh_mem_Ioo_of_mem_Ioo {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < Real.artanh (Real.sqrt 15 / 4)) :
    Real.tanh t ∈ Set.Ioo 0 (Real.sqrt 15 / 4) := by
  refine ⟨by rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff]; exact ht0, ?_⟩
  have hmem : Real.sqrt 15 / 4 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [sqrt_fifteen_div_four_pos], sqrt_fifteen_div_four_lt_one⟩
  calc
    Real.tanh t < Real.tanh (Real.artanh (Real.sqrt 15 / 4)) :=
      Real.tanh_lt_tanh_iff.mpr ht1
    _ = Real.sqrt 15 / 4 := Real.tanh_artanh hmem

/-- For all $t \in \mathbb{R}$, $\sinh t < \cosh t$. -/
theorem sinh_lt_cosh (t : ℝ) : Real.sinh t < Real.cosh t := by
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

/-- For $t > 0$, $\sinh t < t \cosh t$. -/
theorem sinh_lt_mul_cosh {t : ℝ} (ht : 0 < t) : Real.sinh t < t * Real.cosh t := by
  let g : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * Real.sinh u) u := by
    intro u
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.cosh s)
        (1 * Real.cosh u + u * Real.sinh u) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
    have hd2 : HasDerivAt Real.sinh (Real.cosh u) u := Real.hasDerivAt_sinh u
    convert hd1.sub hd2 using 1
    ring
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hg_deriv u).deriv]
      exact mul_pos hu (Real.sinh_pos_iff.mpr hu)
  have h0 : g 0 = 0 := by simp [g]
  have hgt : g 0 < g t := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  dsimp [g] at h0 hgt
  linarith

/-- For $t \ne 0$, the corrected denominator $B(t) = t^2 \sinh^2 t$ is strictly positive. -/
theorem zhuDenom_pos {t : ℝ} (ht : t ≠ 0) : 0 < zhuDenom t := by
  rw [zhuDenom_def]
  have hsinh : Real.sinh t ≠ 0 := fun h ↦ ht (Real.sinh_eq_zero.mp h)
  positivity

/-- For every $t \ne 0$, the corrected denominator $B(t) = t^2 \sinh^2 t$ differs strictly from
$t^4 \cosh^2 t$. -/
theorem zhuDenom_ne_mistaken {t : ℝ} (ht : t ≠ 0) :
    zhuDenom t ≠ t ^ 4 * Real.cosh t ^ 2 := by
  rw [zhuDenom_def]
  have hsinh_lt : Real.sinh t ^ 2 < t ^ 2 * Real.cosh t ^ 2 := by
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have h1 : Real.sinh (-t) < (-t) * Real.cosh (-t) :=
        sinh_lt_mul_cosh (neg_pos.mpr ht_neg)
      rw [Real.sinh_neg, Real.cosh_neg] at h1
      have hpos : 0 < -Real.sinh t := neg_pos.mpr (Real.sinh_neg_iff.mpr ht_neg)
      have hsq : (-Real.sinh t) ^ 2 < ((-t) * Real.cosh t) ^ 2 :=
        pow_lt_pow_left₀ h1 hpos.le (by norm_num)
      linarith [show (-Real.sinh t) ^ 2 = Real.sinh t ^ 2 by ring,
        show ((-t) * Real.cosh t) ^ 2 = t ^ 2 * Real.cosh t ^ 2 by ring]
    · exact absurd rfl ht
    · have h1 : Real.sinh t < t * Real.cosh t := sinh_lt_mul_cosh ht_pos
      have hpos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
      have hsq : Real.sinh t ^ 2 < (t * Real.cosh t) ^ 2 :=
        pow_lt_pow_left₀ h1 hpos.le (by norm_num)
      linarith [show (t * Real.cosh t) ^ 2 = t ^ 2 * Real.cosh t ^ 2 by ring]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  nlinarith

/-- The transformation identity $H(\tanh t) = 16 I(t)$ for $t \ne 0$. -/
theorem zhuH_eq_sixteen_mul_zhuQuot {t : ℝ} (ht : t ≠ 0) :
    zhuH (Real.tanh t) = 16 * zhuQuot t := by
  rw [zhuH_def, zhuQuot_def, zhuNumer_def, zhuDenom_def, Real.artanh_tanh,
    Real.tanh_eq_sinh_div_cosh]
  have hsinh : Real.sinh t ≠ 0 := fun h ↦ ht (Real.sinh_eq_zero.mp h)
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp
  ring

/-- The transformation identity $H(x) = 16 I(\mathrm{artanh} x)$ for $x \in (0, 1)$. -/
theorem zhuH_eq_sixteen_mul_zhuQuot_artanh {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    zhuH x = 16 * zhuQuot (Real.artanh x) := by
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hx1⟩
  have ht_ne : Real.artanh x ≠ 0 := (Real.artanh_pos ⟨hx0, hx1⟩).ne'
  calc
    zhuH x = zhuH (Real.tanh (Real.artanh x)) := by rw [Real.tanh_artanh hx_mem]
    _ = 16 * zhuQuot (Real.artanh x) := zhuH_eq_sixteen_mul_zhuQuot ht_ne

private lemma exp_lower_bound_64 {a : ℝ} (ha : 0 ≤ a) :
    (1 + a / 64) ^ 64 ≤ Real.exp a := by
  have h1 : 1 + a / 64 ≤ Real.exp (a / 64) := by linarith [Real.add_one_le_exp (a / 64)]
  have h2 : (1 + a / 64) ^ 64 ≤ (Real.exp (a / 64)) ^ 64 :=
    pow_le_pow_left₀ (by linarith) h1 64
  rw [← Real.exp_nat_mul] at h2
  convert h2 using 2
  ring

private lemma artanh_sqrt_fifteen_div_four_lt :
    Real.artanh (Real.sqrt 15 / 4) < 11 / 5 := by
  have hpos : 0 < Real.sqrt 15 / 4 := sqrt_fifteen_div_four_pos
  have hexp1 : (1 + (22 / 5 : ℝ) / 64) ^ 64 ≤ Real.exp (22 / 5) :=
    exp_lower_bound_64 (by norm_num)
  have hexp2 : (68 : ℝ) < Real.exp (22 / 5) := by
    have hnum : (68 : ℝ) < (1 + (22 / 5 : ℝ) / 64) ^ 64 := by norm_num
    linarith
  have htanh_gt : Real.sqrt 15 / 4 < Real.tanh (11 / 5) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (11 / 5) := Real.exp_pos (11 / 5)
    rw [Real.exp_neg (11 / 5)]
    have hsq_exp : Real.exp (11 / 5) ^ 2 = Real.exp (22 / 5) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have hden_pos : 0 < (Real.exp (11 / 5) + (Real.exp (11 / 5))⁻¹) / 2 := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hbound : (Real.sqrt 15 / 4) ^ 2 < (67 / 69 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hratio : Real.sqrt 15 / 4 < 67 / 69 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) hbound
    have hkey : 67 / 69 * ((Real.exp (11 / 5) + (Real.exp (11 / 5))⁻¹) / 2) <
        (Real.exp (11 / 5) - (Real.exp (11 / 5))⁻¹) / 2 := by
      have hmul : (68 : ℝ) < Real.exp (11 / 5) ^ 2 := by linarith
      have hinv : Real.exp (11 / 5) * (Real.exp (11 / 5))⁻¹ = 1 :=
        mul_inv_cancel₀ hexp_pos.ne'
      have hpos2 : 0 < 2 * Real.exp (11 / 5) ^ 2 - 136 := by linarith
      have h1 : 0 < Real.exp (11 / 5) * (2 * Real.exp (11 / 5) ^ 2 - 136) :=
        mul_pos hexp_pos hpos2
      nlinarith
    nlinarith
  have hlt := Real.artanh_lt_artanh (by linarith) (Real.tanh_lt_one (11 / 5)) htanh_gt
  rwa [Real.artanh_tanh] at hlt

private lemma three_mul_cosh_lt_eight_sinh_of_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 5 / 4) :
    3 * t * Real.cosh t < 8 * Real.sinh t := by
  let h : ℝ → ℝ := fun u ↦ 8 * Real.sinh u - 3 * u * Real.cosh u
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (5 * Real.cosh u - 3 * u * Real.sinh u) u := by
    intro u
    have hd1 : HasDerivAt (fun s : ℝ ↦ 8 * Real.sinh s) (8 * Real.cosh u) u :=
      (Real.hasDerivAt_sinh u).const_mul 8
    have hd2 : HasDerivAt (fun s : ℝ ↦ 3 * s * Real.cosh s)
        (3 * Real.cosh u + 3 * u * Real.sinh u) u := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 u := by
        simpa using (hasDerivAt_id u).const_mul 3
      convert hlin.mul (Real.hasDerivAt_cosh u) using 1
    convert hd1.sub hd2 using 1
    ring
  have hh_mono : StrictMonoOn h (Set.Icc 0 (5 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (5 / 4)) ?_ ?_
    · exact fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hh_deriv u).deriv]
      have hsc : Real.sinh u < Real.cosh u := sinh_lt_cosh u
      have hsinh_nonneg : 0 ≤ Real.sinh u := (Real.sinh_pos_iff.mpr hu.1).le
      have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
      nlinarith [hu.1, hu.2]
  have h0 : h 0 = 0 := by simp [h]
  have hgt : h 0 < h t := hh_mono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
  dsimp [h] at h0 hgt
  linarith

private lemma three_lt_eight_mul_div_artanh {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < Real.sqrt 15 / 4) :
    3 < 8 * x / Real.artanh x := by
  set t := Real.artanh x
  have ht_pos : 0 < t := Real.artanh_pos ⟨hx0, hx1.trans sqrt_fifteen_div_four_lt_one⟩
  have hx_eq : x = Real.tanh t :=
    (Real.tanh_artanh ⟨by linarith, hx1.trans sqrt_fifteen_div_four_lt_one⟩).symm
  rw [hx_eq, lt_div_iff₀ ht_pos, Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh t := Real.cosh_pos t
  rw [← mul_div_assoc, lt_div_iff₀ hcosh]
  by_cases ht1 : t ≤ 5 / 4
  · exact three_mul_cosh_lt_eight_sinh_of_le ht_pos ht1
  · push Not at ht1
    have ht_lt : t < 11 / 5 :=
      (Real.artanh_lt_artanh (by linarith) sqrt_fifteen_div_four_lt_one hx1).trans
        artanh_sqrt_fifteen_div_four_lt
    have htanh_mono : Real.tanh (5 / 4) < Real.tanh t := Real.tanh_lt_tanh_iff.mpr ht1
    have h54 : (33 / 40 : ℝ) < Real.tanh (5 / 4) := by
      have hexp1 : (1 + (5 / 2 : ℝ) / 64) ^ 64 ≤ Real.exp (5 / 2) :=
        exp_lower_bound_64 (by norm_num)
      have hexp2 : (11 : ℝ) < Real.exp (5 / 2) := by
        have hnum : (11 : ℝ) < (1 + (5 / 2 : ℝ) / 64) ^ 64 := by norm_num
        linarith
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hexp_pos : 0 < Real.exp (5 / 4) := Real.exp_pos (5 / 4)
      rw [Real.exp_neg (5 / 4)]
      have hsq_exp : Real.exp (5 / 4) ^ 2 = Real.exp (5 / 2) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have hden_pos : 0 < (Real.exp (5 / 4) + (Real.exp (5 / 4))⁻¹) / 2 := by positivity
      rw [lt_div_iff₀ hden_pos]
      have hinv : Real.exp (5 / 4) * (Real.exp (5 / 4))⁻¹ = 1 :=
        mul_inv_cancel₀ hexp_pos.ne'
      have hpos2 : 0 < 7 * Real.exp (5 / 4) ^ 2 - 73 := by linarith
      have h1 : 0 < Real.exp (5 / 4) * (7 * Real.exp (5 / 4) ^ 2 - 73) :=
        mul_pos hexp_pos hpos2
      nlinarith
    rw [Real.tanh_eq_sinh_div_cosh (x := t), lt_div_iff₀ hcosh] at htanh_mono
    nlinarith

/-- On $(0, \sqrt{15}/4)$, Shafer's inequality
$\frac{\mathrm{artanh} x}{x} < \frac{8}{3 + \sqrt{25 - \frac{80}{3} x^2}}$
is equivalent to $H(x) < 80 / 3$. -/
theorem shafer_ineq_iff_zhuH_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.sqrt 15 / 4) :
    Real.artanh x / x < 8 / (3 + Real.sqrt (25 - 80 / 3 * x ^ 2)) ↔ zhuH x < 80 / 3 := by
  have hx1' : x < 1 := hx1.trans sqrt_fifteen_div_four_lt_one
  have ht_pos : 0 < Real.artanh x := Real.artanh_pos ⟨hx0, hx1'⟩
  have hrad_pos : 0 < 25 - 80 / 3 * x ^ 2 := twenty_five_sub_pos hx0 hx1
  set s := Real.sqrt (25 - 80 / 3 * x ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = 25 - 80 / 3 * x ^ 2 := Real.sq_sqrt hrad_pos.le
  have hpos_rhs : 0 < 8 * x / Real.artanh x - 3 :=
    sub_pos.mpr (three_lt_eight_mul_div_artanh hx0 hx1)
  have h1 : Real.artanh x / x < 8 / (3 + s) ↔ s < 8 * x / Real.artanh x - 3 := by
    rw [div_lt_div_iff₀ hx0 (by linarith), lt_sub_iff_add_lt', lt_div_iff₀ ht_pos]
    constructor <;> intro h <;> linarith
  have h2 : s < 8 * x / Real.artanh x - 3 ↔ s ^ 2 < (8 * x / Real.artanh x - 3) ^ 2 :=
    ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_pos hs_pos, abs_of_pos hpos_rhs]),
     fun h ↦ lt_of_pow_lt_pow_left₀ 2 hpos_rhs.le h⟩
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0.ne'
  have h3 : s ^ 2 < (8 * x / Real.artanh x - 3) ^ 2 ↔ zhuH x < 80 / 3 := by
    rw [hs_sq, zhuH_def, div_lt_iff₀ hx2_pos]
    constructor <;> intro h <;> linarith
  exact h1.trans (h2.trans h3)

/-- On $(0, \sqrt{15}/4)$, Shafer's inequality holds whenever
$I(\mathrm{artanh} x) < 5 / 3$. -/
theorem shafer_ineq_of_zhuQuot_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.sqrt 15 / 4)
    (hq : zhuQuot (Real.artanh x) < 5 / 3) :
    Real.artanh x / x < 8 / (3 + Real.sqrt (25 - 80 / 3 * x ^ 2)) := by
  rw [shafer_ineq_iff_zhuH_lt hx0 hx1,
    zhuH_eq_sixteen_mul_zhuQuot_artanh hx0 (hx1.trans sqrt_fifteen_div_four_lt_one)]
  linarith

end Papers.arxiv_2103_14037
