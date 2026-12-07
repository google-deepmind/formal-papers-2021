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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_14037.Basic
public import Papers.arxiv_2103_14037.PowerSeriesProof
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Elementary Calculus Proofs of Shafer's `artanh` Inequality

Formalization of the two alternative elementary calculus proofs from Section 2 and the main
theorem of Yogesh J. Bagul and Ramkrishna M. Dhaigude, *Alternative proofs of Shafer's inequality
for inverse hyperbolic tangent*, `arXiv:2103.14037v2`.

## Main declarations

- `Papers.arxiv_2103_14037.auxPolyHyp`, `Papers.arxiv_2103_14037.auxPolyHypDeriv1`,
  `Papers.arxiv_2103_14037.auxPolyHypDeriv2`, `Papers.arxiv_2103_14037.auxPolyHypDeriv3`,
  `Papers.arxiv_2103_14037.auxPolyHypDeriv4`: the auxiliary hyperbolic polynomial
  $f(t) = 12 \sinh^2 t + 2 t^2 \sinh^2 t - 9 t \sinh t \cosh t - 3 t^2$ and its first four
  derivatives.
- `Papers.arxiv_2103_14037.shafer_artanh_ineq_of_fourthDeriv`: first simple proof of Shafer's
  inequality via $f^{(4)}(t) > 0$ on $(0, \infty)$.
- `Papers.arxiv_2103_14037.derivSeriesCore`, `Papers.arxiv_2103_14037.derivSeriesCoeff`:
  the numerator $i(t)$ in $I'(t) = -i(t) / (4 t^3 \sinh^3 t)$ and its Taylor coefficients
  $d_n = 3^{2n+1}(2n - 7) + 64 n^3 + 48 n^2 + 2 n + 21$ for $n \ge 4$.
- `Papers.arxiv_2103_14037.shafer_artanh_ineq_of_derivativeSeries`: second simple proof of
  Shafer's inequality via $I'(t) < 0$ and $H(0^+) = 80 / 3$.
- `Papers.arxiv_2103_14037.shafer_artanh_ineq`: Shafer's inequality
  $\mathrm{artanh}(x) / x < 8 / (3 + \sqrt{25 - \frac{80}{3} x^2})$ for $0 < x < \sqrt{15}/4$.

## Source correspondence

- `main.tex` (`arXiv:2103.14037v2`):
  - Theorem (``, ``, lines 69–74): main inequality on $(0, \sqrt{15}/4)$.
  - Section 2, First simple proof of Theorem (lines 116–131): positivity of $f(t)$ via
    $f^{(4)}(t) = 16 t^2 \sinh^2 t + 16 t \cosh t (t \cosh t - \sinh t) > 0$.
  - Section 2, Second simple proof of Theorem (lines 136–159): derivative formula
    $I'(t) = -\frac{1}{4 t^3 \sinh^3 t} i(t)$, series expansion $i(t) = \sum_{n=4}^\infty
    \frac{d_n}{(2n+1)!} t^{2n+1} > 0$, decrease of $H(x)$, and $H(0^+) = 80/3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_14037

/-! ### First simple proof via fourth-order differentiation -/

/-- The auxiliary function
$f(t) = 12 \sinh^2 t + 2 t^2 \sinh^2 t - 9 t \sinh t \cosh t - 3 t^2$. -/
@[expose] noncomputable def auxPolyHyp (t : ℝ) : ℝ :=
  12 * Real.sinh t ^ 2 + 2 * t ^ 2 * Real.sinh t ^ 2 -
    9 * t * Real.sinh t * Real.cosh t - 3 * t ^ 2

theorem auxPolyHyp_def (t : ℝ) :
    auxPolyHyp t = 12 * Real.sinh t ^ 2 + 2 * t ^ 2 * Real.sinh t ^ 2 -
      9 * t * Real.sinh t * Real.cosh t - 3 * t ^ 2 := rfl

/-- First derivative $f'(t)$ of `auxPolyHyp`. -/
@[expose] noncomputable def auxPolyHypDeriv1 (t : ℝ) : ℝ :=
  15 * Real.sinh t * Real.cosh t - 5 * t * Real.sinh t ^ 2 +
    4 * t ^ 2 * Real.sinh t * Real.cosh t - 9 * t * Real.cosh t ^ 2 - 6 * t

theorem auxPolyHypDeriv1_def (t : ℝ) :
    auxPolyHypDeriv1 t = 15 * Real.sinh t * Real.cosh t - 5 * t * Real.sinh t ^ 2 +
      4 * t ^ 2 * Real.sinh t * Real.cosh t - 9 * t * Real.cosh t ^ 2 - 6 * t := rfl

/-- Second derivative $f''(t)$ of `auxPolyHyp`. -/
@[expose] noncomputable def auxPolyHypDeriv2 (t : ℝ) : ℝ :=
  10 * Real.sinh t ^ 2 + 15 * Real.cosh t ^ 2 - 20 * t * Real.sinh t * Real.cosh t +
    4 * t ^ 2 * Real.sinh t ^ 2 + 4 * t ^ 2 * Real.cosh t ^ 2 - 9 * Real.cosh t ^ 2 - 6

theorem auxPolyHypDeriv2_def (t : ℝ) :
    auxPolyHypDeriv2 t =
      10 * Real.sinh t ^ 2 + 15 * Real.cosh t ^ 2 - 20 * t * Real.sinh t * Real.cosh t +
        4 * t ^ 2 * Real.sinh t ^ 2 + 4 * t ^ 2 * Real.cosh t ^ 2 - 9 * Real.cosh t ^ 2 - 6 := rfl

/-- Third derivative $f'''(t)$ of `auxPolyHyp`. -/
@[expose] noncomputable def auxPolyHypDeriv3 (t : ℝ) : ℝ :=
  12 * Real.sinh t * Real.cosh t - 12 * t * Real.sinh t ^ 2 -
    12 * t * Real.cosh t ^ 2 + 16 * t ^ 2 * Real.sinh t * Real.cosh t

theorem auxPolyHypDeriv3_def (t : ℝ) :
    auxPolyHypDeriv3 t = 12 * Real.sinh t * Real.cosh t - 12 * t * Real.sinh t ^ 2 -
      12 * t * Real.cosh t ^ 2 + 16 * t ^ 2 * Real.sinh t * Real.cosh t := rfl

/-- Fourth derivative $f^{(4)}(t)$ of `auxPolyHyp`. -/
@[expose] noncomputable def auxPolyHypDeriv4 (t : ℝ) : ℝ :=
  16 * t ^ 2 * Real.sinh t ^ 2 + 16 * t ^ 2 * Real.cosh t ^ 2 -
    16 * t * Real.sinh t * Real.cosh t

theorem auxPolyHypDeriv4_def (t : ℝ) :
    auxPolyHypDeriv4 t = 16 * t ^ 2 * Real.sinh t ^ 2 + 16 * t ^ 2 * Real.cosh t ^ 2 -
      16 * t * Real.sinh t * Real.cosh t := rfl

/-- Factored form $f^{(4)}(t) = 16 t^2 \sinh^2 t + 16 t \cosh t (t \cosh t - \sinh t)$. -/
theorem auxPolyHypDeriv4_eq (t : ℝ) :
    auxPolyHypDeriv4 t =
      16 * t ^ 2 * Real.sinh t ^ 2 + 16 * t * Real.cosh t * (t * Real.cosh t - Real.sinh t) := by
  rw [auxPolyHypDeriv4_def]
  ring

private lemma hasDerivAt_sinh_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sinh s ^ 2) (2 * Real.sinh t * Real.cosh t) t := by
  convert (Real.hasDerivAt_sinh t).pow 2 using 1
  ring

private lemma hasDerivAt_cosh_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh s ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
  convert (Real.hasDerivAt_cosh t).pow 2 using 1
  ring

private lemma hasDerivAt_sinh_mul_cosh (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sinh s * Real.cosh s)
      (Real.cosh t ^ 2 + Real.sinh t ^ 2) t := by
  convert (Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t) using 1
  ring

/-- Derivative of `auxPolyHyp` is `auxPolyHypDeriv1`. -/
theorem hasDerivAt_auxPolyHyp (t : ℝ) :
    HasDerivAt auxPolyHyp (auxPolyHypDeriv1 t) t := by
  have hd1 := (hasDerivAt_sinh_sq t).const_mul 12
  have hd2 := ((hasDerivAt_id t).pow 2 |>.const_mul 2).mul (hasDerivAt_sinh_sq t)
  have hd3 := ((hasDerivAt_id t).const_mul 9).mul (hasDerivAt_sinh_mul_cosh t)
  have hd4 := ((hasDerivAt_id t).pow 2).const_mul 3
  convert ((hd1.add hd2).sub hd3).sub hd4 using 1
  · ext y; simp [auxPolyHyp_def]; ring
  · rw [auxPolyHypDeriv1_def]
    simp only [Pi.pow_apply, id_eq]
    ring

/-- Derivative of `auxPolyHypDeriv1` is `auxPolyHypDeriv2`. -/
theorem hasDerivAt_auxPolyHypDeriv1 (t : ℝ) :
    HasDerivAt auxPolyHypDeriv1 (auxPolyHypDeriv2 t) t := by
  have hd1 := (hasDerivAt_sinh_mul_cosh t).const_mul 15
  have hd2 := ((hasDerivAt_id t).const_mul 5).mul (hasDerivAt_sinh_sq t)
  have hd3 := ((hasDerivAt_id t).pow 2 |>.const_mul 4).mul (hasDerivAt_sinh_mul_cosh t)
  have hd4 := ((hasDerivAt_id t).const_mul 9).mul (hasDerivAt_cosh_sq t)
  have hd5 := (hasDerivAt_id t).const_mul 6
  convert (((hd1.sub hd2).add hd3).sub hd4).sub hd5 using 1
  · ext y; simp [auxPolyHypDeriv1_def]; ring
  · rw [auxPolyHypDeriv2_def]
    simp only [Pi.pow_apply, id_eq]
    ring

/-- Derivative of `auxPolyHypDeriv2` is `auxPolyHypDeriv3`. -/
theorem hasDerivAt_auxPolyHypDeriv2 (t : ℝ) :
    HasDerivAt auxPolyHypDeriv2 (auxPolyHypDeriv3 t) t := by
  have hd1 := (hasDerivAt_sinh_sq t).const_mul 10
  have hd2 := (hasDerivAt_cosh_sq t).const_mul 15
  have hd3 := ((hasDerivAt_id t).const_mul 20).mul (hasDerivAt_sinh_mul_cosh t)
  have hd4 := ((hasDerivAt_id t).pow 2 |>.const_mul 4).mul (hasDerivAt_sinh_sq t)
  have hd5 := ((hasDerivAt_id t).pow 2 |>.const_mul 4).mul (hasDerivAt_cosh_sq t)
  have hd6 := (hasDerivAt_cosh_sq t).const_mul 9
  have hd7 : HasDerivAt (fun _ : ℝ ↦ (6 : ℝ)) 0 t := hasDerivAt_const t 6
  convert (((((hd1.add hd2).sub hd3).add hd4).add hd5).sub hd6).sub hd7 using 1
  · ext y; simp [auxPolyHypDeriv2_def]; ring
  · rw [auxPolyHypDeriv3_def]
    simp only [Pi.pow_apply, id_eq]
    ring

/-- Derivative of `auxPolyHypDeriv3` is `auxPolyHypDeriv4`. -/
theorem hasDerivAt_auxPolyHypDeriv3 (t : ℝ) :
    HasDerivAt auxPolyHypDeriv3 (auxPolyHypDeriv4 t) t := by
  have hd1 := (hasDerivAt_sinh_mul_cosh t).const_mul 12
  have hd2 := ((hasDerivAt_id t).const_mul 12).mul (hasDerivAt_sinh_sq t)
  have hd3 := ((hasDerivAt_id t).const_mul 12).mul (hasDerivAt_cosh_sq t)
  have hd4 := ((hasDerivAt_id t).pow 2 |>.const_mul 16).mul (hasDerivAt_sinh_mul_cosh t)
  convert ((hd1.sub hd2).sub hd3).add hd4 using 1
  · ext y; simp [auxPolyHypDeriv3_def]; ring
  · rw [auxPolyHypDeriv4_def]
    simp only [Pi.pow_apply, id_eq]
    ring

/-- For every $t > 0$, $f^{(4)}(t) > 0$. -/
theorem auxPolyHypDeriv4_pos {t : ℝ} (ht : 0 < t) : 0 < auxPolyHypDeriv4 t := by
  rw [auxPolyHypDeriv4_eq]
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hcosh : 0 < Real.cosh t := Real.cosh_pos t
  have hdiff : 0 < t * Real.cosh t - Real.sinh t := sub_pos.mpr (sinh_lt_mul_cosh ht)
  positivity

private lemma strictMonoOn_Ici_of_hasDerivAt_pos {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hpos : ∀ t : ℝ, 0 < t → 0 < g' t) :
    StrictMonoOn g (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact fun t _ ↦ (hg t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hg t).deriv]
    exact hpos t ht

/-- For every $t > 0$, $f(t) > 0$. -/
theorem auxPolyHyp_pos {t : ℝ} (ht : 0 < t) : 0 < auxPolyHyp t := by
  have hm3 : StrictMonoOn auxPolyHypDeriv3 (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos hasDerivAt_auxPolyHypDeriv3
      (fun _ hs ↦ auxPolyHypDeriv4_pos hs)
  have hp3 : ∀ s : ℝ, 0 < s → 0 < auxPolyHypDeriv3 s := by
    intro s hs
    have h0 : auxPolyHypDeriv3 0 = 0 := by simp [auxPolyHypDeriv3_def]
    linarith [hm3 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs]
  have hm2 : StrictMonoOn auxPolyHypDeriv2 (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos hasDerivAt_auxPolyHypDeriv2 hp3
  have hp2 : ∀ s : ℝ, 0 < s → 0 < auxPolyHypDeriv2 s := by
    intro s hs
    have h0 : auxPolyHypDeriv2 0 = 0 := by simp [auxPolyHypDeriv2_def]; norm_num
    linarith [hm2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs]
  have hm1 : StrictMonoOn auxPolyHypDeriv1 (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos hasDerivAt_auxPolyHypDeriv1 hp2
  have hp1 : ∀ s : ℝ, 0 < s → 0 < auxPolyHypDeriv1 s := by
    intro s hs
    have h0 : auxPolyHypDeriv1 0 = 0 := by simp [auxPolyHypDeriv1_def]
    linarith [hm1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs]
  have hm0 : StrictMonoOn auxPolyHyp (Set.Ici 0) :=
    strictMonoOn_Ici_of_hasDerivAt_pos hasDerivAt_auxPolyHyp hp1
  have h0 : auxPolyHyp 0 = 0 := by simp [auxPolyHyp_def]
  linarith [hm0 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht]

/-- Algebraic identity $f(t) = 5 B(t) - 3 A(t)$. -/
theorem auxPolyHyp_eq_five_denom_sub_three_numer (t : ℝ) :
    auxPolyHyp t = 5 * zhuDenom t - 3 * zhuNumer t := by
  rw [auxPolyHyp_def, zhuDenom_def, zhuNumer_def]
  have hid := Real.cosh_sq_sub_sinh_sq t
  nlinarith [sq_nonneg t]

/-- **First simple proof of Shafer's inequality**: via $f^{(4)}(t) > 0$ and $f(t) > 0$ for
$t = \mathrm{artanh}(x) > 0$. -/
theorem shafer_artanh_ineq_of_fourthDeriv {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < Real.sqrt 15 / 4) :
    Real.artanh x / x < 8 / (3 + Real.sqrt (25 - 80 / 3 * x ^ 2)) := by
  refine shafer_ineq_of_zhuQuot_lt hx0 hx1 ?_
  set t := Real.artanh x
  have ht_pos : 0 < t := Real.artanh_pos ⟨hx0, hx1.trans sqrt_fifteen_div_four_lt_one⟩
  have hf_pos : 0 < auxPolyHyp t := auxPolyHyp_pos ht_pos
  rw [auxPolyHyp_eq_five_denom_sub_three_numer] at hf_pos
  rw [zhuQuot_def, div_lt_div_iff₀ (zhuDenom_pos ht_pos.ne') (by norm_num)]
  linarith

/-! ### Second simple proof via derivative power series -/

/-- The numerator function
$i(t) = 24 \sinh t - 8 \sinh 3t - 3 t \cosh t + 3 t \cosh 3t + 8 t^3 \cosh t + 12 t^2 \sinh t$
appearing in $I'(t) = -\frac{1}{4 t^3 \sinh^3 t} i(t)$. -/
@[expose] noncomputable def derivSeriesCore (t : ℝ) : ℝ :=
  24 * Real.sinh t - 8 * Real.sinh (3 * t) - 3 * t * Real.cosh t +
    3 * t * Real.cosh (3 * t) + 8 * t ^ 3 * Real.cosh t + 12 * t ^ 2 * Real.sinh t

theorem derivSeriesCore_def (t : ℝ) :
    derivSeriesCore t =
      24 * Real.sinh t - 8 * Real.sinh (3 * t) - 3 * t * Real.cosh t +
        3 * t * Real.cosh (3 * t) + 8 * t ^ 3 * Real.cosh t + 12 * t ^ 2 * Real.sinh t := rfl

private lemma sinh_three_mul (t : ℝ) :
    Real.sinh (3 * t) = 3 * Real.sinh t + 4 * Real.sinh t ^ 3 := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp (3 * t) = Real.exp t ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-(3 * t)) = Real.exp (-t) ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ha2b : Real.exp t ^ 2 * Real.exp (-t) = Real.exp t := by
    calc Real.exp t ^ 2 * Real.exp (-t) = Real.exp t * (Real.exp t * Real.exp (-t)) := by ring
      _ = Real.exp t := by rw [h3, mul_one]
  have hab2 : Real.exp t * Real.exp (-t) ^ 2 = Real.exp (-t) := by
    calc Real.exp t * Real.exp (-t) ^ 2 = (Real.exp t * Real.exp (-t)) * Real.exp (-t) := by ring
      _ = Real.exp (-t) := by rw [h3, one_mul]
  rw [h1, h2]
  ring_nf
  rw [ha2b, hab2]
  ring

private lemma cosh_three_mul (t : ℝ) :
    Real.cosh (3 * t) = 4 * Real.cosh t ^ 3 - 3 * Real.cosh t := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (3 * t) = Real.exp t ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-(3 * t)) = Real.exp (-t) ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ha2b : Real.exp t ^ 2 * Real.exp (-t) = Real.exp t := by
    calc Real.exp t ^ 2 * Real.exp (-t) = Real.exp t * (Real.exp t * Real.exp (-t)) := by ring
      _ = Real.exp t := by rw [h3, mul_one]
  have hab2 : Real.exp t * Real.exp (-t) ^ 2 = Real.exp (-t) := by
    calc Real.exp t * Real.exp (-t) ^ 2 = (Real.exp t * Real.exp (-t)) * Real.exp (-t) := by ring
      _ = Real.exp (-t) := by rw [h3, one_mul]
  rw [h1, h2]
  ring_nf
  rw [ha2b, hab2]
  ring

/-- Derivative of $I(t)$ for $t \ne 0$: $I'(t) = -\frac{1}{4 t^3 \sinh^3 t} i(t)$. -/
theorem hasDerivAt_zhuQuot {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt zhuQuot (-(1 / (4 * t ^ 3 * Real.sinh t ^ 3)) * derivSeriesCore t) t := by
  have hd_num : HasDerivAt zhuNumer
      (-5 * Real.sinh t * Real.cosh t + 5 * t * Real.cosh t ^ 2 +
        3 * t * Real.sinh t ^ 2 + 2 * t ^ 2 * Real.sinh t * Real.cosh t) t := by
    have h1 := (hasDerivAt_sinh_sq t).const_mul (-4)
    have h2 := ((hasDerivAt_id t).const_mul 3).mul (hasDerivAt_sinh_mul_cosh t)
    have h3 := ((hasDerivAt_id t).pow 2).mul (hasDerivAt_cosh_sq t)
    convert (h1.add h2).add h3 using 1
    · ext y; simp [zhuNumer_def]; ring
    · simp only [Pi.pow_apply, id_eq]; ring
  have hd_den : HasDerivAt zhuDenom
      (2 * t * Real.sinh t ^ 2 + 2 * t ^ 2 * Real.sinh t * Real.cosh t) t := by
    have h1 := ((hasDerivAt_id t).pow 2).mul (hasDerivAt_sinh_sq t)
    convert h1 using 1
    · ext y; simp [zhuDenom_def]
    · simp only [Pi.pow_apply, id_eq]; ring
  have hden_ne : zhuDenom t ≠ 0 := (zhuDenom_pos ht).ne'
  have hq := hd_num.div hd_den hden_ne
  convert hq using 1
  · ext y; rfl
  · rw [zhuNumer_def, zhuDenom_def, derivSeriesCore_def, sinh_three_mul, cosh_three_mul]
    have hsinh_ne : Real.sinh t ≠ 0 := fun h ↦ ht (Real.sinh_eq_zero.mp h)
    have hcosh_sq : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hcosh_cub : Real.cosh t ^ 3 = Real.cosh t * (1 + Real.sinh t ^ 2) := by
      calc Real.cosh t ^ 3 = Real.cosh t * Real.cosh t ^ 2 := by ring
        _ = Real.cosh t * (1 + Real.sinh t ^ 2) := by rw [hcosh_sq]
    rw [hcosh_cub]
    field_simp
    ring_nf
    simp only [hcosh_sq, hcosh_cub]
    ring

/-- The Taylor coefficient $d_n = 3^{2n+1}(2n - 7) + 64 n^3 + 48 n^2 + 2 n + 21$ of
$(2n+1)!$ in $i(t) = \sum_{n=4}^\infty \frac{d_n}{(2n+1)!} t^{2n+1}$. -/
@[expose] noncomputable def derivSeriesCoeff (n : ℕ) : ℝ :=
  3 ^ (2 * n + 1) * (2 * (n : ℝ) - 7) + 64 * (n : ℝ) ^ 3 +
    48 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 21

theorem derivSeriesCoeff_def (n : ℕ) :
    derivSeriesCoeff n =
      3 ^ (2 * n + 1) * (2 * (n : ℝ) - 7) + 64 * (n : ℝ) ^ 3 +
        48 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 21 := rfl

/-- Expanded factorial-numerator formula for $d_n$. -/
theorem derivSeriesCoeff_eq (n : ℕ) :
    derivSeriesCoeff n =
      24 - 8 * 3 ^ (2 * n + 1) - 3 * (2 * (n : ℝ) + 1) + 3 ^ (2 * n + 1) * (2 * (n : ℝ) + 1) +
        8 * (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) +
        12 * (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) := by
  rw [derivSeriesCoeff_def]
  ring

/-- For every $n \ge 4$, $d_n > 0$. -/
theorem derivSeriesCoeff_pos {n : ℕ} (hn : 4 ≤ n) : 0 < derivSeriesCoeff n := by
  rw [derivSeriesCoeff_def]
  have hn' : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpow : (0 : ℝ) < 3 ^ (2 * n + 1) := by positivity
  nlinarith

private noncomputable def rawDerivSeriesTerm (t : ℝ) (m : ℕ) : ℝ :=
  24 * (t ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) +
    (-8) * ((3 * t) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) +
    (-3 * t) * (t ^ (2 * m) / ((2 * m).factorial : ℝ)) +
    (3 * t) * ((3 * t) ^ (2 * m) / ((2 * m).factorial : ℝ)) +
    (if m = 0 then 0 else (8 * t ^ 3) * (t ^ (2 * (m - 1)) / ((2 * (m - 1)).factorial : ℝ))) +
    (if m = 0 then 0 else (12 * t ^ 2) *
      (t ^ (2 * (m - 1) + 1) / ((2 * (m - 1) + 1).factorial : ℝ)))

private lemma hasSum_rawDerivSeriesTerm (t : ℝ) :
    HasSum (rawDerivSeriesTerm t) (derivSeriesCore t) := by
  have h1 : HasSum (fun m : ℕ ↦ 24 * (t ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)))
      (24 * Real.sinh t) := (Real.hasSum_sinh t).mul_left 24
  have h2 : HasSum (fun m : ℕ ↦ (-8) * ((3 * t) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)))
      ((-8) * Real.sinh (3 * t)) := (Real.hasSum_sinh (3 * t)).mul_left (-8)
  have h3 : HasSum (fun m : ℕ ↦ (-3 * t) * (t ^ (2 * m) / ((2 * m).factorial : ℝ)))
      ((-3 * t) * Real.cosh t) := (Real.hasSum_cosh t).mul_left (-3 * t)
  have h4 : HasSum (fun m : ℕ ↦ (3 * t) * ((3 * t) ^ (2 * m) / ((2 * m).factorial : ℝ)))
      ((3 * t) * Real.cosh (3 * t)) := (Real.hasSum_cosh (3 * t)).mul_left (3 * t)
  have h5 : HasSum (fun m : ℕ ↦
      if m = 0 then 0 else (8 * t ^ 3) * (t ^ (2 * (m - 1)) / ((2 * (m - 1)).factorial : ℝ)))
      (8 * t ^ 3 * Real.cosh t) := by
    have h5_0 : HasSum (fun m : ℕ ↦
        if m + 1 = 0 then 0 else (8 * t ^ 3) *
          (t ^ (2 * (m + 1 - 1)) / ((2 * (m + 1 - 1)).factorial : ℝ)))
        (8 * t ^ 3 * Real.cosh t) := by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (Real.hasSum_cosh t).mul_left (8 * t ^ 3)
    have h5_1 := (hasSum_nat_add_iff 1 (f := fun m : ℕ ↦
      if m = 0 then 0 else (8 * t ^ 3) *
        (t ^ (2 * (m - 1)) / ((2 * (m - 1)).factorial : ℝ)))).mp h5_0
    simpa using h5_1
  have h6 : HasSum (fun m : ℕ ↦
      if m = 0 then 0 else (12 * t ^ 2) *
        (t ^ (2 * (m - 1) + 1) / ((2 * (m - 1) + 1).factorial : ℝ)))
      (12 * t ^ 2 * Real.sinh t) := by
    have h6_0 : HasSum (fun m : ℕ ↦
        if m + 1 = 0 then 0 else (12 * t ^ 2) *
          (t ^ (2 * (m + 1 - 1) + 1) / ((2 * (m + 1 - 1) + 1).factorial : ℝ)))
        (12 * t ^ 2 * Real.sinh t) := by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (Real.hasSum_sinh t).mul_left (12 * t ^ 2)
    have h6_1 := (hasSum_nat_add_iff 1 (f := fun m : ℕ ↦
      if m = 0 then 0 else (12 * t ^ 2) *
        (t ^ (2 * (m - 1) + 1) / ((2 * (m - 1) + 1).factorial : ℝ)))).mp h6_0
    simpa using h6_1
  have hsum := ((((h1.add h2).add h3).add h4).add h5).add h6
  have hcore : 24 * Real.sinh t + -8 * Real.sinh (3 * t) + -3 * t * Real.cosh t +
      3 * t * Real.cosh (3 * t) + 8 * t ^ 3 * Real.cosh t + 12 * t ^ 2 * Real.sinh t =
      derivSeriesCore t := by
    rw [derivSeriesCore_def]
    ring
  rw [hcore] at hsum
  exact hsum

private lemma rawDerivSeriesTerm_succ_eq (n : ℕ) (t : ℝ) :
    rawDerivSeriesTerm t (n + 1) =
      derivSeriesCoeff (n + 1) / ((2 * (n + 1) + 1).factorial : ℝ) * t ^ (2 * (n + 1) + 1) := by
  rw [rawDerivSeriesTerm, derivSeriesCoeff_eq]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hfac1 : ((2 * (n + 1) + 1).factorial : ℝ) =
      (2 * (n : ℝ) + 3) * ((2 * (n + 1)).factorial : ℝ) := by
    have h1 : (2 * (n + 1) + 1).factorial = (2 * n + 3) * (2 * (n + 1)).factorial := by
      rw [show 2 * (n + 1) + 1 = (2 * (n + 1)) + 1 by omega, Nat.factorial_succ]
      ring
    exact_mod_cast h1
  have hfac_even : ((2 * (n + 1)).factorial : ℝ) =
      (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    have h1 : (2 * (n + 1)).factorial =
        (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast h1
  have hfac_odd : ((2 * n + 1).factorial : ℝ) =
      (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
    have h1 : (2 * n + 1).factorial = (2 * n + 1) * (2 * n).factorial := Nat.factorial_succ _
    exact_mod_cast h1
  have hpow1 : (3 * t) ^ (2 * (n + 1) + 1) = 3 ^ (2 * (n + 1) + 1) * t ^ (2 * (n + 1) + 1) :=
    mul_pow 3 t _
  have hpow2 : (3 * t) ^ (2 * (n + 1)) = 3 ^ (2 * (n + 1)) * t ^ (2 * (n + 1)) :=
    mul_pow 3 t _
  have hpow3 : (3 : ℝ) ^ (2 * (n + 1) + 1) = 3 * (3 : ℝ) ^ (2 * (n + 1)) := by
    rw [pow_succ]; ring
  rw [hpow1, hpow2]
  have hne0 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  have hne3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  rw [hfac1, hfac_even, hfac_odd]
  have ht_exp1 : t * t ^ (2 * (n + 1)) = t ^ (2 * (n + 1) + 1) := by rw [pow_succ]; ring
  have ht_exp2 : t ^ 3 * t ^ (2 * n) = t ^ (2 * (n + 1) + 1) := by
    rw [← pow_add]; congr 1; omega
  have ht_exp3 : t ^ 2 * t ^ (2 * n + 1) = t ^ (2 * (n + 1) + 1) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [hpow3]
  field_simp
  ring

private lemma rawDerivSeriesTerm_zero (t : ℝ) : rawDerivSeriesTerm t 0 = 0 := by
  simp [rawDerivSeriesTerm, Nat.factorial]
  ring

private lemma rawDerivSeriesTerm_one (t : ℝ) : rawDerivSeriesTerm t 1 = 0 := by
  rw [rawDerivSeriesTerm_succ_eq 0 t, derivSeriesCoeff_def]
  norm_num

private lemma rawDerivSeriesTerm_two (t : ℝ) : rawDerivSeriesTerm t 2 = 0 := by
  rw [rawDerivSeriesTerm_succ_eq 1 t, derivSeriesCoeff_def]
  norm_num

private lemma rawDerivSeriesTerm_three (t : ℝ) : rawDerivSeriesTerm t 3 = 0 := by
  rw [rawDerivSeriesTerm_succ_eq 2 t, derivSeriesCoeff_def]
  norm_num

/-- Power series expansion $i(t) = \sum_{n=4}^\infty \frac{d_n}{(2n+1)!} t^{2n+1}$ for all
$t \in \mathbb{R}$. -/
theorem hasSum_derivSeriesCore (t : ℝ) :
    HasSum (fun k : ℕ ↦
      derivSeriesCoeff (k + 4) / ((2 * (k + 4) + 1).factorial : ℝ) * t ^ (2 * (k + 4) + 1))
      (derivSeriesCore t) := by
  have hsum := (hasSum_nat_add_iff' 4 (f := rawDerivSeriesTerm t)).mpr (hasSum_rawDerivSeriesTerm t)
  have hprefix : ∑ i ∈ Finset.range 4, rawDerivSeriesTerm t i = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [rawDerivSeriesTerm_zero, rawDerivSeriesTerm_one, rawDerivSeriesTerm_two,
      rawDerivSeriesTerm_three]
    ring
  rw [hprefix, sub_zero] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hidx : k + 4 = (k + 3) + 1 := by omega
  rw [hidx, rawDerivSeriesTerm_succ_eq]

/-- For every $t > 0$, $i(t) > 0$. -/
theorem derivSeriesCore_pos {t : ℝ} (ht : 0 < t) : 0 < derivSeriesCore t := by
  rw [← (hasSum_derivSeriesCore t).tsum_eq]
  refine Summable.tsum_pos (hasSum_derivSeriesCore t).summable (fun k ↦ ?_) 0 ?_
  · have hc : 0 < derivSeriesCoeff (k + 4) := derivSeriesCoeff_pos (by omega)
    positivity
  · have hc : 0 < derivSeriesCoeff (0 + 4) := derivSeriesCoeff_pos (by omega)
    positivity

/-- For every $t > 0$, $I'(t) < 0$. -/
theorem deriv_zhuQuot_neg {t : ℝ} (ht : 0 < t) : deriv zhuQuot t < 0 := by
  rw [(hasDerivAt_zhuQuot ht.ne').deriv]
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hi : 0 < derivSeriesCore t := derivSeriesCore_pos ht
  have hfac : 0 < 1 / (4 * t ^ 3 * Real.sinh t ^ 3) := by positivity
  nlinarith

/-- By the derivative sign test, $I(t)$ is strictly decreasing on
$(0, \mathrm{artanh}(\sqrt{15}/4))$. -/
theorem strictAntiOn_zhuQuot_of_deriv :
    StrictAntiOn zhuQuot (Set.Ioo 0 (Real.artanh (Real.sqrt 15 / 4))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 _) ?_ ?_
  · intro t ht
    exact (hasDerivAt_zhuQuot ht.1.ne').continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    exact deriv_zhuQuot_neg ht.1

/-- Composition with $\mathrm{artanh}$ shows that $H(x)$ is strictly decreasing on
$(0, \sqrt{15}/4)$. -/
theorem strictAntiOn_zhuH_of_deriv :
    StrictAntiOn zhuH (Set.Ioo 0 (Real.sqrt 15 / 4)) := by
  intro x hx y hy hxy
  rw [zhuH_eq_sixteen_mul_zhuQuot_artanh hx.1 (hx.2.trans sqrt_fifteen_div_four_lt_one),
    zhuH_eq_sixteen_mul_zhuQuot_artanh hy.1 (hy.2.trans sqrt_fifteen_div_four_lt_one)]
  have hlt := strictAntiOn_zhuQuot_of_deriv
    (artanh_mem_Ioo_of_mem_Ioo hx.1 hx.2) (artanh_mem_Ioo_of_mem_Ioo hy.1 hy.2)
    (Real.artanh_lt_artanh (by linarith [hx.1]) (hy.2.trans sqrt_fifteen_div_four_lt_one) hxy)
  linarith

/-- **Second simple proof of Shafer's inequality**: via $I'(t) < 0$, strict decrease of $H(x)$ on
$(0, \sqrt{15}/4)$, and $H(0^+) = 80 / 3$. -/
theorem shafer_artanh_ineq_of_derivativeSeries {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < Real.sqrt 15 / 4) :
    Real.artanh x / x < 8 / (3 + Real.sqrt (25 - 80 / 3 * x ^ 2)) := by
  rw [shafer_ineq_iff_zhuH_lt hx0 hx1]
  have hx_mem : x ∈ Set.Ioo 0 (Real.sqrt 15 / 4) := ⟨hx0, hx1⟩
  set y := x / 2
  have hy_pos : 0 < y := half_pos hx0
  have hyx : y < x := half_lt_self hx0
  have hy_mem : y ∈ Set.Ioo 0 (Real.sqrt 15 / 4) := ⟨hy_pos, hyx.trans hx1⟩
  have hlt_y : zhuH x < zhuH y := strictAntiOn_zhuH_of_deriv hy_mem hx_mem hyx
  have hle_lim : zhuH y ≤ 80 / 3 := by
    refine ge_of_tendsto tendsto_zhuH_nhdsGT_zero ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hy_pos)] with w hw
    have hw_mem : w ∈ Set.Ioo 0 (Real.sqrt 15 / 4) := ⟨hw.1, hw.2.trans hy_mem.2⟩
    exact (strictAntiOn_zhuH_of_deriv hw_mem hy_mem hw.2).le
  linarith

/-! ### Main theorem and concrete domain instantiation -/

/-- **Shafer's inequality for the inverse hyperbolic tangent**: for every $0 < x < \sqrt{15}/4$,
$$\frac{\mathrm{artanh} x}{x} < \frac{8}{3 + \sqrt{25 - \frac{80}{3} x^2}}.$$ -/
theorem shafer_artanh_ineq {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.sqrt 15 / 4) :
    Real.artanh x / x < 8 / (3 + Real.sqrt (25 - 80 / 3 * x ^ 2)) :=
  shafer_artanh_ineq_of_fourthDeriv hx0 hx1

/-- Concrete intended-domain evaluation of Shafer's inequality at $x = 1/2 \in (0, \sqrt{15}/4)$. -/
theorem shafer_artanh_ineq_half :
    Real.artanh (1 / 2) / (1 / 2) < 8 / (3 + Real.sqrt (25 - 80 / 3 * (1 / 2 : ℝ) ^ 2)) := by
  refine shafer_artanh_ineq (by norm_num) ?_
  have h1 : (2 : ℝ) < Real.sqrt 15 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2103_14037
