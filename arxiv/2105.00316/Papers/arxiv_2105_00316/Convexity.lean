module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Debolina Paul,
   Swagatam Das, "t-Entropy: A New Measure of Uncertainty with Some Applications",
   arXiv:2105.00316 (v2), https://arxiv.org/abs/2105.00316. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Convexity and Calculus Lemmas for $t$-Entropy and $t$-Divergence

Analytic convexity, concavity, derivative monotonicity, Lipschitz, and tangent-line inequalities
underlying Saptarshi Chakraborty, Debolina Paul, and Swagatam Das, *"t-Entropy: A New Measure of
Uncertainty with Some Applications"* (`arXiv:2105.00316v2`).

## Main declarations

- `convexOn_arctan_inv`, `convexOn_arctan_inv_ext`: Lemma 1 (``), convexity of
  $\tan^{-1}(1/x)$ on $(0, \infty)$ and of its continuous extension to $[0, \infty)$.
- `strictConcaveOn_mul_arctan_inv_rpow`, `concaveOn_mul_arctan_inv_rpow`: Lemma 2 (``),
  strict concavity (and concavity) of $x \mapsto x \tan^{-1}(x^{-c})$ on $[0, 1]$ for $c > 0$.
- `tEntropyTermDeriv`, `hasDerivAt_mul_arctan_inv_rpow`, `tEntropyTermDeriv_strictAntiOn`,
  `tEntropyTerm_tangent_le`: exact first derivative of $x \tan^{-1}(x^{-c})$ on $(0, \infty)$,
  strict monotonicity of its derivative, and sharp tangent-line upper bound on $[0, 1]$.
- `concaveOn_convexComb`: Lemma 3 (``), finite convex combinations of concave
  functions are concave.
- `strictConvexOn_mul_arctan`, `tDivKern_ge_affine`, `tDivKern_ge_affine_eq_iff`,
  `abs_tDivKern_sub_le`: strict convexity of $u \tan^{-1}(u)$, supporting affine lower bound
  for the $t$-divergence kernel, and uniform total-variation Lipschitz bound $|C(p_1, q) -
  C(p_2, q)| \le 2 |p_1 - p_2|$ (in fact $\le (\pi / 2) |p_1 - p_2|$).
- `breakdownLowerBound`, `breakdownUpperBound`, `breakdownUpperBound_lt_lowerBound_iff`:
  monotonicity and $\epsilon < 1/2$ threshold comparison for $a_1(\epsilon)$ and $a_3(\epsilon)$.

## Source correspondence

- `main.tex:297-300` (``), `main.tex:1038-1042`: `convexOn_arctan_inv`,
  `convexOn_arctan_inv_ext`.
- `main.tex:302-305` (``), `main.tex:1043-1055`: `concaveOn_mul_arctan_inv_rpow`,
  `strictConcaveOn_mul_arctan_inv_rpow`.
- `main.tex:437-439` (``), `main.tex:1178-1182`: `concaveOn_convexComb`.
- `main.tex:745`, `main.tex:786-791`: `strictConvexOn_mul_arctan`, `abs_tDivKern_sub_le`.
- `main.tex:854-884`: `breakdownLowerBound`, `breakdownUpperBound`,
  `breakdownUpperBound_lt_lowerBound_iff`.

## Implementation notes

- At $x = 0$, Mathlib's totalized division gives $\tan^{-1}(1/0) = 0$ rather than
  $\lim_{x \to 0^+} \tan^{-1}(1/x) = \pi/2$; `convexOn_arctan_inv` states convexity on `(0, ∞)`
  while `convexOn_arctan_inv_ext` establishes convexity on `[0, ∞)` for the continuous
  extension `if x = 0 then π / 2 else arctan (1 / x)` matching `main.tex:299`.
-/

public section

noncomputable section

open scoped BigOperators
open Real Set

namespace Papers.arxiv_2105_00316

section LemmaOne

/-- **Lemma 1** (``, extended continuously at `0`): the continuous extension of
$\tan^{-1}(1/x)$ to $[0, \infty)$ given by $\pi/2 - \tan^{-1}(x)$ is convex on $[0, \infty)$. -/
theorem convexOn_arctan_inv_ext :
    ConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun x ↦ if x = 0 then Real.pi / 2 else Real.arctan (1 / x)) := by
  have h_eq : Set.EqOn (fun x : ℝ ↦ if x = 0 then Real.pi / 2 else Real.arctan (1 / x))
      (fun x : ℝ ↦ Real.pi / 2 - Real.arctan x) (Set.Ici 0) := by
    intro x hx
    dsimp only
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · rw [ite_eq_right hx_pos.ne', one_div, Real.arctan_inv_of_pos hx_pos]
  refine (MonotoneOn.convexOn_of_deriv (convex_Ici 0) ?_ ?_ ?_).congr h_eq.symm
  · exact (continuous_const.sub Real.continuous_arctan).continuousOn
  · exact fun x _ ↦ (Real.hasDerivAt_arctan x).const_sub (Real.pi / 2)
      |>.differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici, Set.mem_Ioi] at hx hy
    have hdx : deriv (fun t : ℝ ↦ Real.pi / 2 - Real.arctan t) x = -(1 / (1 + x ^ 2)) :=
      ((Real.hasDerivAt_arctan x).const_sub (Real.pi / 2)).deriv
    have hdy : deriv (fun t : ℝ ↦ Real.pi / 2 - Real.arctan t) y = -(1 / (1 + y ^ 2)) :=
      ((Real.hasDerivAt_arctan y).const_sub (Real.pi / 2)).deriv
    rw [hdx, hdy, neg_le_neg_iff]
    rw [one_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith

/-- **Lemma 1** (``): the function $x \mapsto \tan^{-1}(1/x)$ is convex on
$(0, \infty)$. -/
theorem convexOn_arctan_inv :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ Real.arctan (1 / x)) := by
  have hsub := convexOn_arctan_inv_ext.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  refine hsub.congr fun x hx ↦ ?_
  dsimp only
  rw [ite_eq_right (Set.mem_Ioi.mp hx).ne']

end LemmaOne

section LemmaTwo

/-- First derivative of $f_c(x) = x \tan^{-1}(x^{-c})$ on $(0, \infty)$:
$f_c'(x) = \tan^{-1}(x^{-c}) - c x^c / (1 + x^{2c})$. -/
def tEntropyTermDeriv (c x : ℝ) : ℝ :=
  Real.arctan (1 / x ^ c) - c * x ^ c / (1 + x ^ (2 * c))

/-- Definitional unfolding of `tEntropyTermDeriv`. -/
theorem tEntropyTermDeriv_def (c x : ℝ) :
    tEntropyTermDeriv c x = Real.arctan (1 / x ^ c) - c * x ^ c / (1 + x ^ (2 * c)) := by
  rfl

/-- Exact first derivative formula for $x \mapsto x \tan^{-1}(x^{-c})$ on $(0, \infty)$. -/
theorem hasDerivAt_mul_arctan_inv_rpow (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.arctan (1 / t ^ c)) (tEntropyTermDeriv c x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hpx_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t ^ c) (-(c * x ^ (c - 1)) / (x ^ c) ^ 2) x := by
    simpa only [one_div, neg_div] using h1.fun_inv hpx_pos.ne'
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (1 / t ^ c))
      (1 / (1 + (1 / x ^ c) ^ 2) * (-(c * x ^ (c - 1)) / (x ^ c) ^ 2)) x :=
    hinv.arctan
  have hmul := HasDerivAt.fun_mul (hasDerivAt_id' x) harc
  have hval : 1 * Real.arctan (1 / x ^ c) +
      x * (1 / (1 + (1 / x ^ c) ^ 2) * (-(c * x ^ (c - 1)) / (x ^ c) ^ 2)) =
      tEntropyTermDeriv c x := by
    rw [tEntropyTermDeriv_def]
    have h2c : x ^ (2 * c) = (x ^ c) ^ 2 := by
      rw [show (2 : ℝ) * c = c * 2 by ring, Real.rpow_mul hx.le, Real.rpow_two]
    have hxc1 : x * x ^ (c - 1) = x ^ c := by
      calc x * x ^ (c - 1) = x ^ (1 : ℝ) * x ^ (c - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (c - 1)) := (Real.rpow_add hx 1 (c - 1)).symm
        _ = x ^ c := by ring_nf
    have hden1 : 1 + (x ^ c) ^ 2 ≠ 0 := by positivity
    rw [h2c]
    have hden0 : 1 + (1 / x ^ c) ^ 2 ≠ 0 := by positivity
    calc 1 * Real.arctan (1 / x ^ c) +
          x * (1 / (1 + (1 / x ^ c) ^ 2) * (-(c * x ^ (c - 1)) / (x ^ c) ^ 2))
        = Real.arctan (1 / x ^ c) -
            c * (x * x ^ (c - 1)) / ((1 + (1 / x ^ c) ^ 2) * (x ^ c) ^ 2) := by
          field_simp [hden0, hpx_pos.ne']
          ring
      _ = Real.arctan (1 / x ^ c) - c * x ^ c / (1 + (x ^ c) ^ 2) := by
          rw [hxc1]
          congr 2
          field_simp [hpx_pos.ne']
          ring
  exact hmul.congr_deriv hval

/-- Exact second derivative formula for `tEntropyTermDeriv c`: for $x > 0$, the derivative of
`tEntropyTermDeriv c` at $x$ is $-c x^{c-1} (1 + x^{2c} + c(1 - x^{2c})) / (1 + x^{2c})^2$. -/
theorem hasDerivAt_tEntropyTermDeriv (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tEntropyTermDeriv c)
      (-c * x ^ (c - 1) * (1 + x ^ (2 * c) + c * (1 - x ^ (2 * c))) /
        (1 + x ^ (2 * c)) ^ 2) x := by
  have hpx_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t ^ c) (-(c * x ^ (c - 1)) / (x ^ c) ^ 2) x := by
    simpa only [one_div, neg_div] using h1.fun_inv hpx_pos.ne'
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (1 / t ^ c))
      (1 / (1 + (1 / x ^ c) ^ 2) * (-(c * x ^ (c - 1)) / (x ^ c) ^ 2)) x :=
    hinv.arctan
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * c)) ((2 * c) * x ^ (2 * c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hnum : HasDerivAt (fun t : ℝ ↦ c * t ^ c) (c * (c * x ^ (c - 1))) x :=
    h1.const_mul c
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (2 * c)) ((2 * c) * x ^ (2 * c - 1)) x := by
    simpa only [zero_add] using (hasDerivAt_const x (1 : ℝ)).fun_add h2
  have hden_pos : 0 < 1 + x ^ (2 * c) := by positivity
  have hdiv := hnum.fun_div hden hden_pos.ne'
  have hsub := harc.fun_sub hdiv
  have h2c : x ^ (2 * c) = (x ^ c) ^ 2 := by
    rw [show (2 : ℝ) * c = c * 2 by ring, Real.rpow_mul hx.le, Real.rpow_two]
  have hpow_mul : x ^ c * x ^ (2 * c - 1) = x ^ (c - 1) * x ^ (2 * c) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1; ring
  have hval : 1 / (1 + (1 / x ^ c) ^ 2) * (-(c * x ^ (c - 1)) / (x ^ c) ^ 2) -
      (c * (c * x ^ (c - 1)) * (1 + x ^ (2 * c)) - c * x ^ c * (2 * c * x ^ (2 * c - 1))) /
        (1 + x ^ (2 * c)) ^ 2 =
      -c * x ^ (c - 1) * (1 + x ^ (2 * c) + c * (1 - x ^ (2 * c))) /
        (1 + x ^ (2 * c)) ^ 2 := by
    have hterm1 : 1 / (1 + (1 / x ^ c) ^ 2) * (-(c * x ^ (c - 1)) / (x ^ c) ^ 2) =
        -c * x ^ (c - 1) / (1 + x ^ (2 * c)) := by
      rw [h2c]
      field_simp [hpx_pos.ne']
      ring
    rw [hterm1]
    have hnum_eq : c * (c * x ^ (c - 1)) * (1 + x ^ (2 * c)) -
        c * x ^ c * (2 * c * x ^ (2 * c - 1)) =
        c ^ 2 * x ^ (c - 1) * (1 - x ^ (2 * c)) := by
      calc c * (c * x ^ (c - 1)) * (1 + x ^ (2 * c)) -
            c * x ^ c * (2 * c * x ^ (2 * c - 1))
          = c ^ 2 * x ^ (c - 1) * (1 + x ^ (2 * c)) -
              2 * c ^ 2 * (x ^ c * x ^ (2 * c - 1)) := by ring
        _ = c ^ 2 * x ^ (c - 1) * (1 + x ^ (2 * c)) -
              2 * c ^ 2 * (x ^ (c - 1) * x ^ (2 * c)) := by rw [hpow_mul]
        _ = c ^ 2 * x ^ (c - 1) * (1 - x ^ (2 * c)) := by ring
    rw [hnum_eq]
    field_simp [hden_pos.ne']
    ring
  rw [show tEntropyTermDeriv c =
      fun t : ℝ ↦ Real.arctan (1 / t ^ c) - c * t ^ c / (1 + t ^ (2 * c)) from rfl]
  exact hsub.congr_deriv hval

/-- For `c > 0`, `tEntropyTermDeriv c` is strictly decreasing on `(0, 1]`. -/
theorem tEntropyTermDeriv_strictAntiOn {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (tEntropyTermDeriv c) (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_tEntropyTermDeriv c hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc, Set.mem_Ioo] at hx
    have hx_pos : 0 < x := hx.1
    have hx_lt1 : x < 1 := hx.2
    rw [(hasDerivAt_tEntropyTermDeriv c hx_pos).deriv]
    have h2c_lt1 : x ^ (2 * c) < 1 := Real.rpow_lt_one hx_pos.le hx_lt1 (by positivity)
    have hpow_pos : 0 < x ^ (c - 1) := Real.rpow_pos_of_pos hx_pos _
    have hpow2c_pos : 0 < x ^ (2 * c) := Real.rpow_pos_of_pos hx_pos _
    have hnum_neg :
        -c * x ^ (c - 1) * (1 + x ^ (2 * c) + c * (1 - x ^ (2 * c))) < 0 := by
      have hfactor : 0 < 1 + x ^ (2 * c) + c * (1 - x ^ (2 * c)) := by nlinarith
      nlinarith [mul_pos hc hpow_pos]
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)

private lemma continuousOn_mul_arctan_inv_rpow {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun x : ℝ ↦ x * Real.arctan (1 / x ^ c)) (Set.Ici 0) := by
  have h_eq : Set.EqOn (fun x : ℝ ↦ x * Real.arctan (1 / x ^ c))
      (fun x : ℝ ↦ x * (Real.pi / 2 - Real.arctan (x ^ c))) (Set.Ici 0) := by
    intro x hx
    dsimp only
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · rw [one_div, Real.arctan_inv_of_pos (Real.rpow_pos_of_pos hx_pos c)]
  refine ContinuousOn.congr ?_ h_eq
  refine continuousOn_id.mul (continuousOn_const.sub ?_)
  exact Real.continuous_arctan.comp_continuousOn
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hc.le)

/-- **Lemma 2** (``, strict form): for any `c > 0`, $x \mapsto x \tan^{-1}(x^{-c})$
is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_mul_arctan_inv_rpow {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ x * Real.arctan (1 / x ^ c)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
    ((continuousOn_mul_arctan_inv_rpow hc).mono Set.Icc_subset_Ici_self) ?_
  rw [interior_Icc]
  have h_eq : Set.EqOn (deriv (fun x : ℝ ↦ x * Real.arctan (1 / x ^ c)))
      (tEntropyTermDeriv c) (Set.Ioo 0 1) := fun x hx ↦
    (hasDerivAt_mul_arctan_inv_rpow c hx.1).deriv
  exact (tEntropyTermDeriv_strictAntiOn hc).mono Set.Ioo_subset_Ioc_self |>.congr h_eq.symm

/-- **Lemma 2** (``): for any `c > 0`, $x \mapsto x \tan^{-1}(x^{-c})$ is concave
on $[0, 1]$. -/
theorem concaveOn_mul_arctan_inv_rpow {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ x * Real.arctan (1 / x ^ c)) :=
  (strictConcaveOn_mul_arctan_inv_rpow hc).concaveOn

/-- Sharp tangent-line upper bound for $f_c(x) = x \tan^{-1}(x^{-c})$ on $[0, 1]$ around
any interior point $u \in (0, 1]$: for $x \in [0, 1]$,
$f_c(x) \le f_c(u) + f_c'(u) (x - u)$, with equality iff $x = u$. -/
theorem tEntropyTerm_tangent_le {c u x : ℝ} (hc : 0 < c) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.arctan (1 / x ^ c) ≤
      u * Real.arctan (1 / u ^ c) + tEntropyTermDeriv c u * (x - u) := by
  set f : ℝ → ℝ := fun t ↦ t * Real.arctan (1 / t ^ c)
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (continuousOn_mul_arctan_inv_rpow hc).mono Set.Icc_subset_Ici_self
  rcases lt_trichotomy x u with hxu | rfl | hux
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (tEntropyTermDeriv c) hxu
      (hcont.mono (Set.Icc_subset_Icc hx0 hu1))
      fun t ht ↦ hasDerivAt_mul_arctan_inv_rpow c (lt_of_le_of_lt hx0 ht.1)
    have hanti : tEntropyTermDeriv c u < tEntropyTermDeriv c ξ :=
      (tEntropyTermDeriv_strictAntiOn hc) ⟨lt_of_le_of_lt hx0 hξ.1, hξ.2.le.trans hu1⟩
        ⟨hu0, hu1⟩ hξ.2
    have hdiff : f u - f x = tEntropyTermDeriv c ξ * (u - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hxu).ne']
    have hpos : 0 < u - x := sub_pos.mpr hxu
    dsimp [f] at hdiff
    nlinarith
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (tEntropyTermDeriv c) hux
      (hcont.mono (Set.Icc_subset_Icc hu0.le hx1))
      fun t ht ↦ hasDerivAt_mul_arctan_inv_rpow c (hu0.trans ht.1)
    have hanti : tEntropyTermDeriv c ξ < tEntropyTermDeriv c u :=
      (tEntropyTermDeriv_strictAntiOn hc) ⟨hu0, hu1⟩
        ⟨hu0.trans hξ.1, hξ.2.le.trans hx1⟩ hξ.1
    have hdiff : f x - f u = tEntropyTermDeriv c ξ * (x - u) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hux).ne']
    have hpos : 0 < x - u := sub_pos.mpr hux
    dsimp [f] at hdiff
    nlinarith

/-- Equality characterization in `tEntropyTerm_tangent_le`: equality holds iff `x = u`. -/
theorem tEntropyTerm_tangent_eq_iff {c u x : ℝ} (hc : 0 < c) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.arctan (1 / x ^ c) =
      u * Real.arctan (1 / u ^ c) + tEntropyTermDeriv c u * (x - u) ↔ x = u := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  set f : ℝ → ℝ := fun t ↦ t * Real.arctan (1 / t ^ c)
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (continuousOn_mul_arctan_inv_rpow hc).mono Set.Icc_subset_Ici_self
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxu | hux
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (tEntropyTermDeriv c) hxu
      (hcont.mono (Set.Icc_subset_Icc hx0 hu1))
      fun t ht ↦ hasDerivAt_mul_arctan_inv_rpow c (lt_of_le_of_lt hx0 ht.1)
    have hanti : tEntropyTermDeriv c u < tEntropyTermDeriv c ξ :=
      (tEntropyTermDeriv_strictAntiOn hc) ⟨lt_of_le_of_lt hx0 hξ.1, hξ.2.le.trans hu1⟩
        ⟨hu0, hu1⟩ hξ.2
    have hdiff : f u - f x = tEntropyTermDeriv c ξ * (u - x) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hxu).ne']
    have hpos : 0 < u - x := sub_pos.mpr hxu
    dsimp [f] at hdiff
    nlinarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (tEntropyTermDeriv c) hux
      (hcont.mono (Set.Icc_subset_Icc hu0.le hx1))
      fun t ht ↦ hasDerivAt_mul_arctan_inv_rpow c (hu0.trans ht.1)
    have hanti : tEntropyTermDeriv c ξ < tEntropyTermDeriv c u :=
      (tEntropyTermDeriv_strictAntiOn hc) ⟨hu0, hu1⟩
        ⟨hu0.trans hξ.1, hξ.2.le.trans hx1⟩ hξ.1
    have hdiff : f x - f u = tEntropyTermDeriv c ξ * (x - u) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hux).ne']
    have hpos : 0 < x - u := sub_pos.mpr hux
    dsimp [f] at hdiff
    nlinarith

end LemmaTwo

section LemmaThree

/-- **Lemma 3** (``): a finite nonnegative linear combination (in particular any convex
combination) of concave functions on a convex set `s` is concave on `s`. -/
theorem concaveOn_convexComb {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} {α : ι → ℝ} {f : ι → E → ℝ}
    (hα : ∀ i ∈ t, 0 ≤ α i) (hf : ∀ i ∈ t, ConcaveOn ℝ s (f i)) :
    ConcaveOn ℝ s (fun x ↦ ∑ i ∈ t, α i * f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hfi := (hf i hi).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hfi
  calc a * (α i * f i x) + b * (α i * f i y)
      = α i * (a * f i x + b * f i y) := by ring
    _ ≤ α i * f i (a • x + b • y) := mul_le_mul_of_nonneg_left hfi (hα i hi)

end LemmaThree

section DivergenceCalculus

/-- Exact first derivative of $u \mapsto u \tan^{-1}(u)$ on $\mathbb{R}$. -/
theorem hasDerivAt_mul_arctan (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.arctan t) (Real.arctan u + u / (1 + u ^ 2)) u := by
  have h := (hasDerivAt_id u).fun_mul (Real.hasDerivAt_arctan u)
  simpa only [id_eq, one_mul, mul_one_div] using h

/-- Exact first derivative of $u \mapsto \tan^{-1}(u) + u / (1 + u^2)$ on $\mathbb{R}$, equal
to $2 / (1 + u^2)^2 > 0$. -/
theorem hasDerivAt_mul_arctan_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan t + t / (1 + t ^ 2)) (2 / (1 + u ^ 2) ^ 2) u := by
  have h1 := Real.hasDerivAt_arctan u
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).congr_deriv (by ring : ((2 : ℕ) : ℝ) * u ^ (2 - 1) = 2 * u)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
    simpa only [zero_add] using (hasDerivAt_const u (1 : ℝ)).fun_add hpow
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have h2 := (hasDerivAt_id u).fun_div hden hpos.ne'
  have hsum := h1.fun_add h2
  have hval : 1 / (1 + u ^ 2) + (1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2 =
      2 / (1 + u ^ 2) ^ 2 := by
    field_simp [hpos.ne']; ring
  simpa only [id_eq] using hsum.congr_deriv hval

/-- The function $u \mapsto u \tan^{-1}(u)$ is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_mul_arctan :
    StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ u * Real.arctan u) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (continuous_id.mul Real.continuous_arctan).continuousOn ?_
  rw [interior_univ]
  have h_eq : Set.EqOn (deriv (fun u : ℝ ↦ u * Real.arctan u))
      (fun u : ℝ ↦ Real.arctan u + u / (1 + u ^ 2)) Set.univ := fun u _ ↦
    (hasDerivAt_mul_arctan u).deriv
  refine StrictMonoOn.congr ?_ h_eq.symm
  refine strictMonoOn_of_deriv_pos convex_univ ?_ ?_
  · refine (Real.continuous_arctan.add (continuous_id.div ?_ fun u ↦ by positivity)).continuousOn
    exact continuous_const.add (continuous_pow 2)
  · intro u _
    rw [(hasDerivAt_mul_arctan_deriv u).deriv]
    positivity

/-- The derivative $\phi(u) = \tan^{-1}(u) + u/(1+u^2)$ satisfies $0 \le \phi(u) < \pi/2$ on
$[0, \infty)$. -/
lemma mul_arctan_deriv_mem_Ico {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.arctan u + u / (1 + u ^ 2) ∧ Real.arctan u + u / (1 + u ^ 2) < Real.pi / 2 := by
  constructor
  · exact add_nonneg (Real.arctan_nonneg.mpr hu) (div_nonneg hu (by positivity))
  · rcases hu.eq_or_lt with rfl | hu_pos
    · simpa using Real.pi_div_two_pos
    · set v : ℝ := 1 / u
      have hv_pos : 0 < v := one_div_pos.mpr hu_pos
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
        (fun t ↦ 1 / (1 + t ^ 2)) hv_pos Real.continuous_arctan.continuousOn
        fun t _ ↦ Real.hasDerivAt_arctan t
      have harc : Real.arctan v = v / (1 + ξ ^ 2) := by
        have h : (Real.arctan v - Real.arctan 0) / (v - 0) = 1 / (1 + ξ ^ 2) := hslope.symm
        simp only [Real.arctan_zero, sub_zero] at h
        calc Real.arctan v = (Real.arctan v / v) * v := (div_mul_cancel₀ _ hv_pos.ne').symm
          _ = (1 / (1 + ξ ^ 2)) * v := by rw [h]
          _ = v / (1 + ξ ^ 2) := by ring
      have hden_lt : 1 + ξ ^ 2 < 1 + v ^ 2 := by
        nlinarith [hξ.1, hξ.2]
      have hdiv_lt : v / (1 + v ^ 2) < Real.arctan v := by
        rw [harc]
        exact div_lt_div_of_pos_left hv_pos (by positivity) hden_lt
      have hv_eq : v / (1 + v ^ 2) = u / (1 + u ^ 2) := by
        dsimp [v]; field_simp [hu_pos.ne']; ring
      have harc_eq : Real.arctan v = Real.pi / 2 - Real.arctan u := by
        dsimp [v]; rw [one_div, Real.arctan_inv_of_pos hu_pos]
      linarith

private lemma deriv_mul_arctan_strictMono :
    StrictMono (fun u : ℝ ↦ Real.arctan u + u / (1 + u ^ 2)) := by
  intro a b hab
  have hcont : Continuous (fun u : ℝ ↦ Real.arctan u + u / (1 + u ^ 2)) :=
    Real.continuous_arctan.add (continuous_id.div (continuous_const.add (continuous_pow 2))
      fun u ↦ by positivity)
  exact strictMonoOn_of_deriv_pos convex_univ hcont.continuousOn
    (fun t _ ↦ by rw [(hasDerivAt_mul_arctan_deriv t).deriv]; positivity)
    trivial trivial hab

private lemma mul_arctan_sub_affine_pos {u : ℝ} (hu : u ≠ 1) :
    0 < u * Real.arctan u - ((Real.pi / 4 + 1 / 2) * u - 1 / 2) := by
  set g : ℝ → ℝ := fun t ↦ t * Real.arctan t - ((Real.pi / 4 + 1 / 2) * t - 1 / 2)
  have hg1 : g 1 = 0 := by dsimp [g]; rw [Real.arctan_one]; ring
  have h1val : Real.arctan 1 + 1 / (1 + (1 : ℝ) ^ 2) = Real.pi / 4 + 1 / 2 := by
    rw [Real.arctan_one]; norm_num
  have hcont : ContinuousOn g Set.univ :=
    ((continuous_id.mul Real.continuous_arctan).sub (by fun_prop)).continuousOn
  have hderiv : ∀ t : ℝ, HasDerivAt g
      (Real.arctan t + t / (1 + t ^ 2) - (Real.pi / 4 + 1 / 2)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (Real.pi / 4 + 1 / 2) * s - 1 / 2)
        (Real.pi / 4 + 1 / 2) t := by
      simpa only [mul_one] using
        ((hasDerivAt_id' t).const_mul (Real.pi / 4 + 1 / 2)).sub_const (1 / 2)
    exact (hasDerivAt_mul_arctan t).fun_sub hlin
  change 0 < g u
  rcases lt_or_gt_of_ne hu with hu1 | hu1
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ Real.arctan t + t / (1 + t ^ 2) - (Real.pi / 4 + 1 / 2)) hu1
      (hcont.mono (Set.subset_univ _)) fun t _ ↦ hderiv t
    have hd_lt : Real.arctan ξ + ξ / (1 + ξ ^ 2) < Real.pi / 4 + 1 / 2 :=
      h1val ▸ deriv_mul_arctan_strictMono hξ.2
    have hdiff : g 1 - g u =
        (Real.arctan ξ + ξ / (1 + ξ ^ 2) - (Real.pi / 4 + 1 / 2)) * (1 - u) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hu1).ne']
    have hpos : 0 < 1 - u := sub_pos.mpr hu1
    nlinarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ Real.arctan t + t / (1 + t ^ 2) - (Real.pi / 4 + 1 / 2)) hu1
      (hcont.mono (Set.subset_univ _)) fun t _ ↦ hderiv t
    have hd_gt : Real.pi / 4 + 1 / 2 < Real.arctan ξ + ξ / (1 + ξ ^ 2) :=
      h1val ▸ deriv_mul_arctan_strictMono hξ.1
    have hdiff : g u - g 1 =
        (Real.arctan ξ + ξ / (1 + ξ ^ 2) - (Real.pi / 4 + 1 / 2)) * (u - 1) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hu1).ne']
    have hpos : 0 < u - 1 := sub_pos.mpr hu1
    nlinarith

/-- Pointwise affine lower bound for the $t$-divergence kernel: for all `p, q ≥ 0`,
`tDivKern p q ≥ (Real.pi / 4 + 1 / 2) * p - (1 / 2) * q`. -/
theorem tDivKern_ge_affine {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.pi / 4 + 1 / 2) * p - (1 / 2) * q ≤ p * (Real.pi / 2 - Real.arctan (q / p)) := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp only [zero_div, Real.arctan_zero, sub_zero, mul_zero]
    nlinarith [Real.pi_gt_three]
  · have hgu : 0 ≤ (p / q) * Real.arctan (p / q) - ((Real.pi / 4 + 1 / 2) * (p / q) - 1 / 2) := by
      by_cases h1 : p / q = 1
      · rw [h1, Real.arctan_one]; norm_num
      · exact (mul_arctan_sub_affine_pos h1).le
    have hmul := mul_le_mul_of_nonneg_left hgu hq_pos.le
    rcases hp.eq_or_lt with rfl | hp_pos
    · simp only [zero_div, Real.arctan_zero, zero_mul] at hmul ⊢
      linarith
    · have hid_r : q * ((p / q) * Real.arctan (p / q)) =
          p * (Real.pi / 2 - Real.arctan (q / p)) := by
        rw [← Real.arctan_inv_of_pos (div_pos hq_pos hp_pos), inv_div]
        field_simp [hq_pos.ne']
      have hid_l : q * ((Real.pi / 4 + 1 / 2) * (p / q) - 1 / 2) =
          (Real.pi / 4 + 1 / 2) * p - 1 / 2 * q := by
        field_simp [hq_pos.ne']
      linarith

/-- Equality characterization in `tDivKern_ge_affine` for `p, q ≥ 0`. -/
theorem tDivKern_ge_affine_eq_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.pi / 4 + 1 / 2) * p - (1 / 2) * q = p * (Real.pi / 2 - Real.arctan (q / p)) ↔
      p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    subst h
    rcases hp.eq_or_lt with rfl | hp_pos
    · simp
    · rw [div_self hp_pos.ne', Real.arctan_one]; ring⟩
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp only [zero_div, Real.arctan_zero, sub_zero, mul_zero] at heq
    have hlt : Real.pi / 4 + 1 / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    nlinarith
  · rcases hp.eq_or_lt with rfl | hp_pos
    · simp only [zero_mul] at heq
      linarith
    · by_contra hne
      have hne1 : p / q ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hq_pos.ne').mp h)
      have hstrict := mul_arctan_sub_affine_pos hne1
      have hid_r : q * ((p / q) * Real.arctan (p / q)) =
          p * (Real.pi / 2 - Real.arctan (q / p)) := by
        rw [← Real.arctan_inv_of_pos (div_pos hq_pos hp_pos), inv_div]
        field_simp [hq_pos.ne']
      have hid_l : q * ((Real.pi / 4 + 1 / 2) * (p / q) - 1 / 2) =
          (Real.pi / 4 + 1 / 2) * p - 1 / 2 * q := by
        field_simp [hq_pos.ne']
      have := mul_pos hq_pos hstrict
      linarith

/-- Uniform Lipschitz bound on the first argument of the $t$-divergence kernel (`main.tex:790`):
for all `p₁, p₂, q ≥ 0`,
`|p₁ * (π/2 - arctan (q / p₁)) - p₂ * (π/2 - arctan (q / p₂))| ≤ 2 * |p₁ - p₂|`. -/
theorem abs_tDivKern_sub_le {p₁ p₂ q : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq : 0 ≤ q) :
    |p₁ * (Real.pi / 2 - Real.arctan (q / p₁)) - p₂ * (Real.pi / 2 - Real.arctan (q / p₂))| ≤
      2 * |p₁ - p₂| := by
  have hpi : |p₁ * (Real.pi / 2 - Real.arctan (q / p₁)) -
      p₂ * (Real.pi / 2 - Real.arctan (q / p₂))| ≤ (Real.pi / 2) * |p₁ - p₂| := by
    rcases hq.eq_or_lt with rfl | hq_pos
    · simp only [zero_div, Real.arctan_zero, sub_zero]
      rw [← sub_mul, abs_mul, abs_of_pos Real.pi_div_two_pos, mul_comm]
    · set φ : ℝ → ℝ := fun u ↦ u * Real.arctan u
      have hlip : ∀ {a b : ℝ}, 0 ≤ a → a < b → |φ b - φ a| ≤ (Real.pi / 2) * (b - a) := by
        intro a b ha hab
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
          (fun t ↦ Real.arctan t + t / (1 + t ^ 2)) hab
          (continuous_id.mul Real.continuous_arctan).continuousOn
          fun t _ ↦ hasDerivAt_mul_arctan t
        have hbd := mul_arctan_deriv_mem_Ico (ha.trans hξ.1.le)
        have hdiff : φ b - φ a = (Real.arctan ξ + ξ / (1 + ξ ^ 2)) * (b - a) := by
          rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
        rw [hdiff, abs_mul, abs_of_nonneg hbd.1, abs_of_pos (sub_pos.mpr hab)]
        exact mul_le_mul_of_nonneg_right hbd.2.le (sub_pos.mpr hab).le
      have h_eq_term : ∀ {p : ℝ}, 0 ≤ p →
          p * (Real.pi / 2 - Real.arctan (q / p)) = q * φ (p / q) := fun {p} hp ↦ by
        rcases hp.eq_or_lt with rfl | hp_pos
        · simp [φ]
        · dsimp [φ]
          rw [← Real.arctan_inv_of_pos (div_pos hq_pos hp_pos), inv_div]
          field_simp [hq_pos.ne']
      rw [h_eq_term hp₁, h_eq_term hp₂, ← mul_sub, abs_mul, abs_of_pos hq_pos]
      rcases lt_trichotomy (p₁ / q) (p₂ / q) with hlt | heq | hlt
      · rw [abs_sub_comm]
        have hsub := hlip (div_nonneg hp₁ hq_pos.le) hlt
        calc q * |φ (p₂ / q) - φ (p₁ / q)|
            ≤ q * ((Real.pi / 2) * (p₂ / q - p₁ / q)) := mul_le_mul_of_nonneg_left hsub hq_pos.le
          _ = (Real.pi / 2) * (p₂ - p₁) := by field_simp [hq_pos.ne']
          _ ≤ (Real.pi / 2) * |p₂ - p₁| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_div_two_pos.le
          _ = (Real.pi / 2) * |p₁ - p₂| := by rw [abs_sub_comm]
      · rw [heq, sub_self, abs_zero, mul_zero]; positivity
      · have hsub := hlip (div_nonneg hp₂ hq_pos.le) hlt
        calc q * |φ (p₁ / q) - φ (p₂ / q)|
            ≤ q * ((Real.pi / 2) * (p₁ / q - p₂ / q)) := mul_le_mul_of_nonneg_left hsub hq_pos.le
          _ = (Real.pi / 2) * (p₁ - p₂) := by field_simp [hq_pos.ne']
          _ ≤ (Real.pi / 2) * |p₁ - p₂| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_div_two_pos.le
  have hpi_le : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  exact hpi.trans (mul_le_mul_of_nonneg_right hpi_le (abs_nonneg _))

/-- Lower bound function $a_1(\epsilon) = (1 - \epsilon) \pi / 2 + \epsilon \tan^{-1}(\epsilon)
- \pi / 4$ in the breakdown-point analysis (`main.tex:856`). -/
def breakdownLowerBound (ε : ℝ) : ℝ :=
  (1 - ε) * (Real.pi / 2) + ε * Real.arctan ε - Real.pi / 4

/-- Definitional unfolding of `breakdownLowerBound`. -/
theorem breakdownLowerBound_def (ε : ℝ) :
    breakdownLowerBound ε = (1 - ε) * (Real.pi / 2) + ε * Real.arctan ε - Real.pi / 4 := by
  rfl

/-- Upper bound function $a_3(\epsilon) = \epsilon \pi / 2 + (1 - \epsilon) \tan^{-1}(1 - \epsilon)
- \pi / 4 = a_1(1 - \epsilon)$ in the breakdown-point analysis (`main.tex:877`). -/
def breakdownUpperBound (ε : ℝ) : ℝ :=
  ε * (Real.pi / 2) + (1 - ε) * Real.arctan (1 - ε) - Real.pi / 4

/-- Definitional unfolding of `breakdownUpperBound`. -/
theorem breakdownUpperBound_def (ε : ℝ) :
    breakdownUpperBound ε = ε * (Real.pi / 2) + (1 - ε) * Real.arctan (1 - ε) - Real.pi / 4 := by
  rfl

lemma breakdownUpperBound_eq (ε : ℝ) :
    breakdownUpperBound ε = breakdownLowerBound (1 - ε) := by
  rw [breakdownUpperBound_def, breakdownLowerBound_def]
  ring_nf

/-- $a_1(\epsilon)$ is strictly decreasing on $[0, \infty)$. -/
theorem breakdownLowerBound_strictAntiOn :
    StrictAntiOn breakdownLowerBound (Set.Ici (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · rw [show breakdownLowerBound =
        fun ε : ℝ ↦ (1 - ε) * (Real.pi / 2) + ε * Real.arctan ε - Real.pi / 4 from rfl]
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul Real.continuous_arctan) |>.sub continuous_const).continuousOn
  · intro ε hε
    rw [interior_Ici, Set.mem_Ioi] at hε
    have hd : HasDerivAt breakdownLowerBound
        (-(Real.pi / 2) + (Real.arctan ε + ε / (1 + ε ^ 2))) ε := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * (Real.pi / 2)) (-(Real.pi / 2)) ε := by
        simpa using ((hasDerivAt_const ε (1 : ℝ)).sub (hasDerivAt_id ε)).mul_const (Real.pi / 2)
      have h2 := hasDerivAt_mul_arctan ε
      rw [show breakdownLowerBound =
          fun t : ℝ ↦ (1 - t) * (Real.pi / 2) + t * Real.arctan t - Real.pi / 4 from rfl]
      exact (h1.fun_add h2).sub_const (Real.pi / 4)
    rw [hd.deriv]
    linarith [(mul_arctan_deriv_mem_Ico hε.le).2]

/-- Comparison $a_3(\epsilon) < a_1(\epsilon) \iff \epsilon < 1 / 2$ for $\epsilon \in [0, 1]$
(`main.tex:884`). -/
theorem breakdownUpperBound_lt_lowerBound_iff {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    breakdownUpperBound ε < breakdownLowerBound ε ↔ ε < 1 / 2 := by
  rw [breakdownUpperBound_eq]
  have h1ε : 1 - ε ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hε1
  have hε : ε ∈ Set.Ici (0 : ℝ) := hε0
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ breakdownLowerBound_strictAntiOn hε h1ε (by linarith)⟩
  by_contra! hge
  have hle : 1 - ε ≤ ε := by linarith
  rcases hle.eq_or_lt with heq | hlt'
  · have heq' : 1 - ε = ε := heq
    rw [heq'] at hlt
    exact lt_irrefl _ hlt
  · exact absurd (breakdownLowerBound_strictAntiOn h1ε hε hlt') (not_lt.mpr hlt.le)

end DivergenceCalculus

end Papers.arxiv_2105_00316
