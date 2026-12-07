module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Hitting distribution of a correlated planar Brownian motion in a disk", arXiv:2109.00144
   (v1), https://arxiv.org/abs/2109.00144, DOI: https://doi.org/10.3390/math10040536. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate Inversion and Elliptic-Annulus Equivalence

This module formalizes Section 5 of Manfred Marvin Marchione and Enzo Orsingher,
*"Hitting distribution of a correlated planar Brownian motion in a disk"* (`arXiv:2109.00144v3`),
inverting both Ghizzetti's Joukowsky-type annulus transformation and the elliptic coordinate
parametrization of the canonical ellipse $w^2 / a^2 + z^2 / b^2 < 1$ ($0 < b < a$), and
establishing the explicit correspondence between annulus coordinates $(r, \theta)$ and elliptic
coordinates $(\eta, \varphi)$.

## Main declarations

- `Papers.arxiv_2109_00144.ghizzettiInvM`, `ghizzettiInvM_def`, `ghizzettiInvM_apply`:
  closed-form inversion formula for $m = A^2 r^2 + B^2 / r^2$ in terms of $(w, z)$.
- `Papers.arxiv_2109_00144.ghizzettiInvR`, `ghizzettiInvR_def`, `ghizzettiInvR_apply`:
  closed-form radial inversion formula for $r \ge q = \sqrt{(a - b) / (a + b)}$.
- `Papers.arxiv_2109_00144.ghizzettiInvSinAbs`, `ghizzettiInvSinAbs_def`,
  `ghizzettiInvSinAbs_apply`: closed-form expression for $|\sin\theta|$ from $(w, z)$.
- `Papers.arxiv_2109_00144.ellipticInvSinhSq`, `ellipticInvSinhSq_def`,
  `ellipticInvSinhSq_apply`: closed-form inversion formula for $\sinh^2\eta$ in elliptic
  coordinates.
- `Papers.arxiv_2109_00144.ghizzetti_sum_sq`, `ghizzetti_diff_sq`, `ghizzetti_elim_eq`,
  `ghizzetti_m_quadratic`, `ghizzettiInvM_eq`, `ghizzettiInvM_ge_two_mul`,
  `ghizzetti_m_neg_root_eq`: algebraic elimination of $\theta$, quadratic equation for $m$, root
  selection $m \ge 2AB \ge 2AB\cos(2\theta)$, and evaluation on Ghizzetti coordinates.
- `Papers.arxiv_2109_00144.ghizzetti_r_sq_biquadratic`, `ghizzetti_r_sq_eq_pos_root`,
  `ghizzetti_neg_root_lt_q_sq_on_y_axis`, `ghizzettiInvR_eq_sqrt_m`,
  `ghizzettiInvR_ghizzettiMap`: biquadratic equation for $r^2$, positive-branch selection via
  $r \ge q$ (with strict violation $< q^2$ of the negative branch along $(0, z)$, $0 < |z| < b$),
  and radial left-inversion on $r \ge q$.
- `Papers.arxiv_2109_00144.ghizzettiInvSinAbs_sq_eq`, `ghizzettiInvSinAbs_ghizzettiMap`,
  `sin_eq_sign_z_mul_ghizzettiInvSinAbs`, `erratum_thetafinal_counterexample`,
  `erratum_thetafinal_counterexample_correlated`: angular inversion $|\sin\theta|$, signed
  recovery $\sin\theta = \mathrm{sign}(z) |\sin\theta|$ for $r > q$, and explicit counterexamples
  at $\theta = 3\pi/2$ to the unsigned $\sin\theta$ formula.
- `Papers.arxiv_2109_00144.elliptic_sin_sq_phi`, `elliptic_sinh_sq_quadratic`,
  `ellipticInvSinhSq_eq`, `ghizzettiInvM_elliptic_eq`, `r_sq_eq_q_sq_mul_exp_two_eta`,
  `ghizzettiInvR_elliptic_eq`, `ghizzettiMap_eq_elliptic_iff`,
  `ghizzettiMap_eq_elliptic_full_iff`: elliptic-coordinate inversion and exact equivalence
  $(r, \theta) \equiv (q e^\eta, \varphi) \pmod{2\pi}$ on the non-focal annulus (together with the
  full two-branch characterization for all $r > 0, \eta \ge 0$).

## Source correspondence

- Source file: `MarchioneOrsingherManuscript.tex`
  (`arXiv:2109.00144v3`, Section 5):
  - ``, ``, ``: parameter definitions $A = (a+b)/2$,
    $B = (a-b)/2$ and Ghizzetti coordinates $(w, z)$.
  - ``: `ghizzetti_sum_sq`.
  - ``: `ghizzetti_diff_sq`.
  - ``: `ghizzetti_elim_eq`.
  - ``: `ghizzetti_m_quadratic`.
  - ``: `ghizzettiInvM`, `ghizzettiInvM_eq`, `ghizzettiInvM_ge_two_mul`.
  - ``: `ghizzetti_r_sq_biquadratic`, `ghizzetti_r_sq_eq_pos_root`,
    `ghizzetti_neg_root_lt_q_sq_on_y_axis`.
  - ``: `ghizzettiInvR`, `ghizzettiInvR_eq_sqrt_m`, `ghizzettiInvR_ghizzettiMap`.
  - ``: `ghizzettiInvSinAbs`, `ghizzettiInvSinAbs_sq_eq`,
    `ghizzettiInvSinAbs_ghizzettiMap`, `sin_eq_sign_z_mul_ghizzettiInvSinAbs`,
    `erratum_thetafinal_counterexample`.
  - ``: `elliptic_sin_sq_phi`, `elliptic_sinh_sq_quadratic`.
  - ``: `ellipticInvSinhSq`, `ellipticInvSinhSq_eq`.
  - ``: `ghizzettiInvM_elliptic_eq`.
  - Line 345 identity $r^2 = q^2 e^{2\eta}$: `r_sq_eq_q_sq_mul_exp_two_eta`,
    `ghizzettiInvR_elliptic_eq`.
  - ``: `ghizzettiMap_eq_elliptic_iff`, `ghizzettiMap_eq_elliptic_full_iff`.

## Formalization Notes

- **Sign discrepancy in `` (`arXiv:2109.00144v3`, Section 5, line 332)**:
  Equation `` states $\sin\theta = \sqrt{\cdots}$ with a non-negative principal
  square root on the right-hand side. Because the right-hand side is always $\ge 0$, it actually
  equals $|\sin\theta|$ (`ghizzettiInvSinAbs_ghizzettiMap`), so the stated equality fails whenever
  $\theta \in (\pi, 2\pi)$ and $r \in [q, 1]$. For instance, at $a = 2, b = 1$ (and likewise for
  the correlated disk parameters $R = 1, \rho = 3/5$), $r = 1 \in [q, 1]$, and $\theta = 3\pi/2$,
  we have $\sin(3\pi/2) = -1$ whereas the square-root expression evaluates to $+1$
  (`erratum_thetafinal_counterexample`). For $r > q$, the exact signed identity is
  $\sin\theta = \mathrm{sign}(z) \cdot \mathrm{ghizzettiInvSinAbs}(a, b, w, z)$
  (`sin_eq_sign_z_mul_ghizzettiInvSinAbs`).
-/

@[expose] public section

namespace Papers.arxiv_2109_00144

/-! ### Explicit Inversion Formulas -/

/-- Closed-form expression for the auxiliary radial parameter $m = A^2 r^2 + B^2 / r^2$ in terms
of the ellipse parameters $(a, b)$ and Cartesian coordinates $(w, z)$. -/
noncomputable def ghizzettiInvM (a b w z : ℝ) : ℝ :=
  (w ^ 2 + z ^ 2 +
    Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
      (a ^ 2 - b ^ 2) ^ 2)) / 2

/-- Definitional unfolding of `ghizzettiInvM`. -/
theorem ghizzettiInvM_def :
    ghizzettiInvM = fun a b w z ↦
      (w ^ 2 + z ^ 2 +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / 2 :=
  rfl

@[simp, grind =]
theorem ghizzettiInvM_apply (a b w z : ℝ) :
    ghizzettiInvM a b w z =
      (w ^ 2 + z ^ 2 +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / 2 :=
  rfl

/-- Explicit closed-form radial coordinate $r(w, z)$ inverting Ghizzetti's Joukowsky
transformation on the annulus $q \le r \le 1$. -/
noncomputable def ghizzettiInvR (a b w z : ℝ) : ℝ :=
  Real.sqrt (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) +
    Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
      (a ^ 2 - b ^ 2) ^ 2)) / (Real.sqrt 2 * (a + b)) +
  Real.sqrt (w ^ 2 + z ^ 2 + (a ^ 2 - b ^ 2) +
    Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
      (a ^ 2 - b ^ 2) ^ 2)) / (Real.sqrt 2 * (a + b))

/-- Definitional unfolding of `ghizzettiInvR`. -/
theorem ghizzettiInvR_def :
    ghizzettiInvR = fun a b w z ↦
      Real.sqrt (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / (Real.sqrt 2 * (a + b)) +
      Real.sqrt (w ^ 2 + z ^ 2 + (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / (Real.sqrt 2 * (a + b)) :=
  rfl

@[simp, grind =]
theorem ghizzettiInvR_apply (a b w z : ℝ) :
    ghizzettiInvR a b w z =
      Real.sqrt (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / (Real.sqrt 2 * (a + b)) +
      Real.sqrt (w ^ 2 + z ^ 2 + (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / (Real.sqrt 2 * (a + b)) :=
  rfl

/-- Principal square-root expression for $|\sin\theta|$ in terms of $(a, b, w, z)$. -/
noncomputable def ghizzettiInvSinAbs (a b w z : ℝ) : ℝ :=
  Real.sqrt ((-(w ^ 2 + z ^ 2) + (a ^ 2 - b ^ 2) +
    Real.sqrt ((w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2)) /
    (2 * (a ^ 2 - b ^ 2)))

/-- Definitional unfolding of `ghizzettiInvSinAbs`. -/
theorem ghizzettiInvSinAbs_def :
    ghizzettiInvSinAbs = fun a b w z ↦
      Real.sqrt ((-(w ^ 2 + z ^ 2) + (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2)) /
        (2 * (a ^ 2 - b ^ 2))) :=
  rfl

@[simp, grind =]
theorem ghizzettiInvSinAbs_apply (a b w z : ℝ) :
    ghizzettiInvSinAbs a b w z =
      Real.sqrt ((-(w ^ 2 + z ^ 2) + (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2)) /
        (2 * (a ^ 2 - b ^ 2))) :=
  rfl

/-- Closed-form inversion formula for $\sinh^2\eta$ in elliptic coordinates $(w, z)$. -/
noncomputable def ellipticInvSinhSq (a b w z : ℝ) : ℝ :=
  (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) +
    Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
      (a ^ 2 - b ^ 2) ^ 2)) / (2 * (a ^ 2 - b ^ 2))

/-- Definitional unfolding of `ellipticInvSinhSq`. -/
theorem ellipticInvSinhSq_def :
    ellipticInvSinhSq = fun a b w z ↦
      (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / (2 * (a ^ 2 - b ^ 2)) :=
  rfl

@[simp, grind =]
theorem ellipticInvSinhSq_apply (a b w z : ℝ) :
    ellipticInvSinhSq a b w z =
      (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
          (a ^ 2 - b ^ 2) ^ 2)) / (2 * (a ^ 2 - b ^ 2)) :=
  rfl

/-! ### Private Algebraic Helpers -/

private noncomputable def discrim (a b w z : ℝ) : ℝ :=
  (w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) + (a ^ 2 - b ^ 2) ^ 2

private lemma discrim_eq_sub_sq (a b w z : ℝ) :
    discrim a b w z = (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2)) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2 := by
  unfold discrim
  ring

private lemma discrim_eq_add_sq (a b w z : ℝ) :
    discrim a b w z = (w ^ 2 + z ^ 2 + (a ^ 2 - b ^ 2)) ^ 2 - 4 * (a ^ 2 - b ^ 2) * w ^ 2 := by
  unfold discrim
  ring

private lemma discrim_eq_sin_form (a b w z : ℝ) :
    discrim a b w z = (w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2 := by
  unfold discrim
  ring

private lemma discrim_nonneg {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    0 ≤ discrim a b w z := by
  rw [discrim_eq_sub_sq]
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  positivity

private lemma sqrt_discrim_ge_sub {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    0 ≤ w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) + Real.sqrt (discrim a b w z) := by
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have h1 : (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2)) ^ 2 ≤ discrim a b w z := by
    rw [discrim_eq_sub_sq]
    nlinarith [sq_nonneg z]
  have h2 : |w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2)| ≤ Real.sqrt (discrim a b w z) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  linarith [neg_abs_le (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2))]

private lemma sqrt_discrim_add_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    0 < w ^ 2 + z ^ 2 + (a ^ 2 - b ^ 2) + Real.sqrt (discrim a b w z) := by
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hs : 0 ≤ Real.sqrt (discrim a b w z) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg w, sq_nonneg z]

private lemma ghizzetti_sqrt_discrim {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : r ≠ 0) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    Real.sqrt (discrim a b w z) =
      A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 - 2 * A * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  dsimp only
  set A := (a + b) / 2
  set B := (a - b) / 2
  set w := (A * r + B / r) * Real.cos θ
  set z := (A * r - B / r) * Real.sin θ
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hAB : 0 < A * B := by
    have : 4 * (A * B) = a ^ 2 - b ^ 2 := by dsimp only [A, B]; ring
    nlinarith
  have hnonneg :
      0 ≤ A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 - 2 * A * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    have hid :
        A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 - 2 * A * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) =
          (A * r - B / r) ^ 2 + 4 * A * B * Real.sin θ ^ 2 := by
      have hrr : r * (1 / r) = 1 := mul_one_div_cancel hr
      calc
        A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 - 2 * A * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
            = A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 -
                2 * A * B * ((1 - Real.sin θ ^ 2) - Real.sin θ ^ 2) := by
              rw [← htrig]; ring
        _ = (A * r - B / r) ^ 2 + 4 * A * B * Real.sin θ ^ 2 := by
              have hdiv : B / r = B * (1 / r) := div_eq_mul_one_div B r
              have hdiv2 : B ^ 2 / r ^ 2 = B ^ 2 * (1 / r) ^ 2 := by ring
              rw [hdiv, hdiv2]
              linear_combination 2 * A * B * hrr
    rw [hid, mul_assoc 4 A B]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hAB.le) (sq_nonneg _))
  have hsq :
      discrim a b w z =
        (A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 - 2 * A * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) ^ 2 := by
    unfold discrim
    dsimp only [w, z]
    have h4AB : a ^ 2 - b ^ 2 = 4 * A * B := by dsimp only [A, B]; ring
    have hdiv : B / r = B * (1 / r) := div_eq_mul_one_div B r
    have hdiv2 : B ^ 2 / r ^ 2 = B ^ 2 * (1 / r) ^ 2 := by ring
    have hrr : r * (1 / r) = 1 := mul_one_div_cancel hr
    rw [h4AB, hdiv, hdiv2]
    set M := A ^ 2 * r ^ 2 + B ^ 2 * (1 / r) ^ 2
    set C := Real.cos θ ^ 2 + Real.sin θ ^ 2
    set D := Real.cos θ ^ 2 - Real.sin θ ^ 2
    linear_combination
      (4 * M * A * B * D - 16 * A ^ 2 * B ^ 2) * (C * hrr) +
      (4 * A ^ 2 * B ^ 2 * D ^ 2 * (r * (1 / r) + 1)) * hrr +
      (M ^ 2 * (C + 1) + 4 * M * A * B * D - 16 * A ^ 2 * B ^ 2) * htrig
  rw [hsq, Real.sqrt_sq hnonneg]

/-! ### Elimination of Angle and Quadratic Equation for `m` -/

/-- Sum of squares of the Ghizzetti coordinates in terms of $A = (a+b)/2$ and $B = (a-b)/2$. -/
theorem ghizzetti_sum_sq {r : ℝ} (hr : r ≠ 0) (a b θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    ((A * r + B / r) * Real.cos θ) ^ 2 + ((A * r - B / r) * Real.sin θ) ^ 2 =
      A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 + 2 * A * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  dsimp only
  set A := (a + b) / 2
  set B := (a - b) / 2
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hrr : r * (1 / r) = 1 := mul_one_div_cancel hr
  have hdiv : B / r = B * (1 / r) := div_eq_mul_one_div B r
  have hdiv2 : B ^ 2 / r ^ 2 = B ^ 2 * (1 / r) ^ 2 := by ring
  rw [hdiv, hdiv2]
  linear_combination
    (A ^ 2 * r ^ 2 + B ^ 2 * (1 / r) ^ 2) * htrig +
    2 * A * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) * hrr

/-- Difference of squares of the Ghizzetti coordinates in terms of $A$ and $B$. -/
theorem ghizzetti_diff_sq {r : ℝ} (hr : r ≠ 0) (a b θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    ((A * r + B / r) * Real.cos θ) ^ 2 - ((A * r - B / r) * Real.sin θ) ^ 2 =
      (A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * A * B := by
  dsimp only
  set A := (a + b) / 2
  set B := (a - b) / 2
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hrr : r * (1 / r) = 1 := mul_one_div_cancel hr
  have hdiv : B / r = B * (1 / r) := div_eq_mul_one_div B r
  have hdiv2 : B ^ 2 / r ^ 2 = B ^ 2 * (1 / r) ^ 2 := by ring
  rw [hdiv, hdiv2]
  linear_combination 2 * A * B * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * hrr + htrig)

/-- Algebraic elimination of $\cos^2\theta - \sin^2\theta$ between the sum and difference of
squares of the Ghizzetti coordinates. -/
theorem ghizzetti_elim_eq {a b r : ℝ} (hb : 0 < b) (hab : b < a) (hr : r ≠ 0) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    w ^ 2 - z ^ 2 =
      (A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2) * (w ^ 2 + z ^ 2 - A ^ 2 * r ^ 2 - B ^ 2 / r ^ 2) /
        (2 * A * B) + 2 * A * B := by
  dsimp only
  have hAB : 2 * ((a + b) / 2) * ((a - b) / 2) ≠ 0 := by
    have : 2 * ((a + b) / 2) * ((a - b) / 2) = (a ^ 2 - b ^ 2) / 2 := by ring
    nlinarith
  have hsum := ghizzetti_sum_sq hr a b θ
  have hdiff := ghizzetti_diff_sq hr a b θ
  dsimp only at hsum hdiff
  have hsub :
      (((a + b) / 2 * r + (a - b) / 2 / r) * Real.cos θ) ^ 2 +
          (((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ) ^ 2 -
        ((a + b) / 2) ^ 2 * r ^ 2 - ((a - b) / 2) ^ 2 / r ^ 2 =
      2 * ((a + b) / 2) * ((a - b) / 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    linarith
  rw [hsub, mul_div_assoc, mul_div_cancel_left₀ _ hAB]
  exact hdiff

/-- Quadratic equation satisfied by $m = A^2 r^2 + B^2 / r^2$ in terms of $(w, z)$. -/
theorem ghizzetti_m_quadratic {r : ℝ} (hr : r ≠ 0) (a b θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    let m := A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2
    m ^ 2 - (w ^ 2 + z ^ 2) * m + 2 * A * B * (w ^ 2 - z ^ 2 - 2 * A * B) = 0 := by
  dsimp only
  have hsum := ghizzetti_sum_sq hr a b θ
  have hdiff := ghizzetti_diff_sq hr a b θ
  dsimp only at hsum hdiff
  linear_combination
    -(((a + b) / 2) ^ 2 * r ^ 2 + ((a - b) / 2) ^ 2 / r ^ 2) * hsum +
    2 * ((a + b) / 2) * ((a - b) / 2) * hdiff

private lemma ghizzettiInvM_eq_of_ne_zero {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : r ≠ 0) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    ghizzettiInvM a b w z = A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 := by
  dsimp only
  rw [ghizzettiInvM_apply]
  change (((((a + b) / 2) * r + ((a - b) / 2) / r) * Real.cos θ) ^ 2 +
    ((((a + b) / 2) * r - ((a - b) / 2) / r) * Real.sin θ) ^ 2 +
    Real.sqrt (discrim a b _ _)) / 2 = _
  have hsum := ghizzetti_sum_sq hr a b θ
  have hsqrt := ghizzetti_sqrt_discrim hb hab hr θ
  dsimp only at hsum hsqrt
  rw [hsum, hsqrt]
  ring

/-- Evaluation of `ghizzettiInvM` on Ghizzetti coordinates for $r \ge q$. -/
theorem ghizzettiInvM_eq {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : Real.sqrt ((a - b) / (a + b)) ≤ r) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    ghizzettiInvM a b w z = A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 := by
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  exact ghizzettiInvM_eq_of_ne_zero hb hab (by linarith) θ

/-- Evaluation of the conjugate root of the quadratic equation for $m$ as $2AB\cos(2\theta)$. -/
theorem ghizzetti_m_neg_root_eq {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : r ≠ 0) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    (w ^ 2 + z ^ 2 -
      Real.sqrt ((w ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2) +
        (a ^ 2 - b ^ 2) ^ 2)) / 2 = 2 * A * B * Real.cos (2 * θ) := by
  dsimp only
  change (((((a + b) / 2) * r + ((a - b) / 2) / r) * Real.cos θ) ^ 2 +
    ((((a + b) / 2) * r - ((a - b) / 2) / r) * Real.sin θ) ^ 2 -
    Real.sqrt (discrim a b _ _)) / 2 = _
  have hsum := ghizzetti_sum_sq hr a b θ
  have hsqrt := ghizzetti_sqrt_discrim hb hab hr θ
  dsimp only at hsum hsqrt
  rw [hsum, hsqrt, Real.cos_two_mul']
  ring

/-- Root separation for the $m$-quadratic: $m \ge 2AB$ whereas the conjugate root satisfies
$2AB\cos(2\theta) \le 2AB$. -/
theorem ghizzettiInvM_ge_two_mul {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : Real.sqrt ((a - b) / (a + b)) ≤ r) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    2 * A * B ≤ ghizzettiInvM a b w z ∧ 2 * A * B * Real.cos (2 * θ) ≤ 2 * A * B := by
  dsimp only
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hr0 : r ≠ 0 := by linarith
  have hAB : 0 < 2 * ((a + b) / 2) * ((a - b) / 2) := by
    have : 2 * ((a + b) / 2) * ((a - b) / 2) = (a ^ 2 - b ^ 2) / 2 := by ring
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [ghizzettiInvM_eq hb hab hr θ]
    have hrr : r * (1 / r) = 1 := mul_one_div_cancel hr0
    have hdiv : (a - b) / 2 / r = (a - b) / 2 * (1 / r) := div_eq_mul_one_div _ r
    have hdiv2 : ((a - b) / 2) ^ 2 / r ^ 2 = ((a - b) / 2) ^ 2 * (1 / r) ^ 2 := by ring
    have hsq : 0 ≤ ((a + b) / 2 * r - (a - b) / 2 * (1 / r)) ^ 2 := sq_nonneg _
    rw [hdiv2]
    linear_combination hsq - 2 * ((a + b) / 2) * ((a - b) / 2) * hrr
  · nlinarith [Real.cos_le_one (2 * θ)]

/-! ### Biquadratic Radial Equation and Branch Selection -/

/-- Biquadratic equation $A^2 r^4 - m r^2 + B^2 = 0$ satisfied by $r$ and
$m = A^2 r^2 + B^2 / r^2$. -/
theorem ghizzetti_r_sq_biquadratic {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let m := A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2
    A ^ 2 * r ^ 4 - m * r ^ 2 + B ^ 2 = 0 := by
  dsimp only
  have hrr : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp [hrr]
  ring

/-- Positive-sign branch selection for $r^2$ when $r \ge q = \sqrt{(a - b) / (a + b)}$. -/
theorem ghizzetti_r_sq_eq_pos_root {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : Real.sqrt ((a - b) / (a + b)) ≤ r) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    let m := ghizzettiInvM a b w z
    r ^ 2 = (m + Real.sqrt (m ^ 2 - 4 * A ^ 2 * B ^ 2)) / (2 * A ^ 2) := by
  dsimp only
  set A := (a + b) / 2
  set B := (a - b) / 2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hrpos : 0 < r := lt_of_lt_of_le hq hr
  have hr0 : r ≠ 0 := hrpos.ne'
  have hm := ghizzettiInvM_eq hb hab hr θ
  dsimp only at hm
  rw [hm]
  have hdiff_nonneg : 0 ≤ A ^ 2 * r ^ 2 - B ^ 2 / r ^ 2 := by
    have hqsq : (a - b) / (a + b) ≤ r ^ 2 := by
      calc
        (a - b) / (a + b) = Real.sqrt ((a - b) / (a + b)) ^ 2 :=
          (Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) (by linarith))).symm
        _ ≤ r ^ 2 := by nlinarith [hq.le]
    have hab_pos : 0 < a + b := by linarith
    have hBA : B ^ 2 ≤ A ^ 2 * r ^ 2 * r ^ 2 := by
      have h1 : a - b ≤ (a + b) * r ^ 2 := by linarith [(div_le_iff₀ hab_pos).mp hqsq]
      have h2 : B ≤ A * r ^ 2 := by dsimp only [A, B]; linarith
      have hB : 0 ≤ B := by dsimp only [B]; linarith
      nlinarith
    exact sub_nonneg.mpr ((div_le_iff₀ (pow_pos hrpos 2)).mpr hBA)
  have hsq :
      (A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2) ^ 2 - 4 * A ^ 2 * B ^ 2 =
        (A ^ 2 * r ^ 2 - B ^ 2 / r ^ 2) ^ 2 := by
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
    field_simp [hr2]
    ring
  rw [hsq, Real.sqrt_sq hdiff_nonneg]
  have hA2 : 2 * A ^ 2 ≠ 0 := by positivity
  field_simp [hA2]
  ring

/-- Along the vertical semiaxis $(0, z) \in E$ with $0 < |z| < b$, the negative-sign root of the
biquadratic for $r^2$ is strictly less than $q^2$, violating $r \ge q$. -/
theorem ghizzetti_neg_root_lt_q_sq_on_y_axis {a b z : ℝ} (hb : 0 < b) (hab : b < a)
    (hz0 : 0 < |z|) (hzb : |z| < b) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let q := Real.sqrt ((a - b) / (a + b))
    let m := ghizzettiInvM a b 0 z
    (0 : ℝ) ^ 2 / a ^ 2 + z ^ 2 / b ^ 2 < 1 ∧
      (m - Real.sqrt (m ^ 2 - 4 * A ^ 2 * B ^ 2)) / (2 * A ^ 2) =
        (2 * z ^ 2 + (a ^ 2 - b ^ 2) - 2 * Real.sqrt (z ^ 4 + z ^ 2 * (a ^ 2 - b ^ 2))) /
          (a + b) ^ 2 ∧
      (m - Real.sqrt (m ^ 2 - 4 * A ^ 2 * B ^ 2)) / (2 * A ^ 2) < q ^ 2 := by
  dsimp only
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hab_pos : 0 < a + b := by linarith
  have hm_val : ghizzettiInvM a b 0 z = z ^ 2 + (a ^ 2 - b ^ 2) / 2 := by
    rw [ghizzettiInvM_apply]
    have hrad :
        (0 ^ 2 + z ^ 2) ^ 2 - 2 * (a ^ 2 - b ^ 2) * (0 ^ 2 - z ^ 2) + (a ^ 2 - b ^ 2) ^ 2 =
          (z ^ 2 + (a ^ 2 - b ^ 2)) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    ring
  have hformula :
      (ghizzettiInvM a b 0 z -
          Real.sqrt (ghizzettiInvM a b 0 z ^ 2 - 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2)) /
        (2 * ((a + b) / 2) ^ 2) =
      (2 * z ^ 2 + (a ^ 2 - b ^ 2) - 2 * Real.sqrt (z ^ 4 + z ^ 2 * (a ^ 2 - b ^ 2))) /
        (a + b) ^ 2 := by
    rw [hm_val]
    have hrad2 :
        (z ^ 2 + (a ^ 2 - b ^ 2) / 2) ^ 2 - 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2 =
          z ^ 4 + z ^ 2 * (a ^ 2 - b ^ 2) := by ring
    rw [hrad2]
    have hab2 : (a + b) ^ 2 ≠ 0 := pow_ne_zero 2 hab_pos.ne'
    field_simp [hab2]
  refine ⟨?_, hformula, ?_⟩
  · have hz2 : z ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hb])
    rw [zero_pow two_ne_zero, zero_div, zero_add]
    exact (div_lt_one (pow_pos hb 2)).mpr hz2
  · rw [hformula, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) (by linarith))]
    have hz_ne : z ≠ 0 := abs_pos.mp hz0
    have hz_pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz_ne
    have hsqrt_gt : z ^ 2 < Real.sqrt (z ^ 4 + z ^ 2 * (a ^ 2 - b ^ 2)) := by
      calc
        z ^ 2 = Real.sqrt ((z ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg z)).symm
        _ < Real.sqrt (z ^ 4 + z ^ 2 * (a ^ 2 - b ^ 2)) :=
          Real.sqrt_lt_sqrt (sq_nonneg (z ^ 2)) (by nlinarith)
    have hq_eq : (a - b) / (a + b) = (a ^ 2 - b ^ 2) / (a + b) ^ 2 := by
      have hab_ne : a + b ≠ 0 := hab_pos.ne'
      field_simp [hab_ne]
      ring
    rw [hq_eq]
    exact div_lt_div_of_pos_right (by linarith) (pow_pos hab_pos 2)

private lemma ghizzettiInvM_sq_sub {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let m := ghizzettiInvM a b w z
    m ^ 2 - 4 * A ^ 2 * B ^ 2 =
      ((w ^ 2 + z ^ 2) ^ 2 + (w ^ 2 + z ^ 2) * Real.sqrt (discrim a b w z) -
        (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2)) / 2 := by
  dsimp only
  rw [ghizzettiInvM_apply]
  change ((w ^ 2 + z ^ 2 + Real.sqrt (discrim a b w z)) / 2) ^ 2 -
    4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2 = _
  have hsq : Real.sqrt (discrim a b w z) ^ 2 = discrim a b w z :=
    Real.sq_sqrt (discrim_nonneg hb hab w z)
  have h4AB : 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 / 4 := by ring
  rw [h4AB]
  unfold discrim at hsq ⊢
  linear_combination hsq / 4

private lemma ghizzettiInvR_nonneg {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    0 ≤ ghizzettiInvR a b w z := by
  rw [ghizzettiInvR_apply]
  have hab_pos : 0 < a + b := by linarith
  have hden : 0 < Real.sqrt 2 * (a + b) := by positivity
  exact add_nonneg (div_nonneg (Real.sqrt_nonneg _) hden.le)
    (div_nonneg (Real.sqrt_nonneg _) hden.le)

private lemma ghizzettiInvR_sq {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let m := ghizzettiInvM a b w z
    ghizzettiInvR a b w z ^ 2 = (m + Real.sqrt (m ^ 2 - 4 * A ^ 2 * B ^ 2)) / (2 * A ^ 2) := by
  dsimp only
  rw [ghizzettiInvR_apply]
  set D := Real.sqrt (discrim a b w z)
  set U := w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2) + D
  set V := w ^ 2 + z ^ 2 + (a ^ 2 - b ^ 2) + D
  change (Real.sqrt U / (Real.sqrt 2 * (a + b)) + Real.sqrt V / (Real.sqrt 2 * (a + b))) ^ 2 = _
  have hU : 0 ≤ U := sqrt_discrim_ge_sub hb hab w z
  have hV : 0 ≤ V := (sqrt_discrim_add_pos hb hab w z).le
  have hab_pos : 0 < a + b := by linarith
  have hden_sq : (Real.sqrt 2 * (a + b)) ^ 2 = 2 * (a + b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hUV :
      U * V =
        4 * (ghizzettiInvM a b w z ^ 2 - 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2) := by
    rw [ghizzettiInvM_sq_sub hb hab w z]
    have hDsq : D ^ 2 = discrim a b w z := Real.sq_sqrt (discrim_nonneg hb hab w z)
    have h1 :
        U * V =
          2 * ((w ^ 2 + z ^ 2) ^ 2 + (w ^ 2 + z ^ 2) * D - (a ^ 2 - b ^ 2) * (w ^ 2 - z ^ 2)) := by
      dsimp only [U, V]
      unfold discrim at hDsq
      linear_combination hDsq
    linarith
  have hm_quad_nonneg :
      0 ≤ ghizzettiInvM a b w z ^ 2 - 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2 := by
    have : 0 ≤ U * V := mul_nonneg hU hV
    linarith
  have hsqrtUV :
      Real.sqrt U * Real.sqrt V =
        2 *
          Real.sqrt (ghizzettiInvM a b w z ^ 2 - 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2) := by
    rw [← Real.sqrt_mul hU, hUV, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsumUV : U + V = 4 * ghizzettiInvM a b w z := by
    rw [ghizzettiInvM_apply]
    dsimp only [U, V, D, discrim]
    ring
  calc
    (Real.sqrt U / (Real.sqrt 2 * (a + b)) + Real.sqrt V / (Real.sqrt 2 * (a + b))) ^ 2
        = (Real.sqrt U ^ 2 + Real.sqrt V ^ 2 + 2 * (Real.sqrt U * Real.sqrt V)) /
            (Real.sqrt 2 * (a + b)) ^ 2 := by
          rw [← add_div, div_pow]
          ring
    _ = (U + V + 2 * (Real.sqrt U * Real.sqrt V)) / (2 * (a + b) ^ 2) := by
          rw [Real.sq_sqrt hU, Real.sq_sqrt hV, hden_sq]
    _ = (4 * ghizzettiInvM a b w z +
            4 *
              Real.sqrt
                (ghizzettiInvM a b w z ^ 2 - 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2)) /
          (2 * (a + b) ^ 2) := by
          rw [hsumUV, hsqrtUV]; ring
    _ = (ghizzettiInvM a b w z +
            Real.sqrt (ghizzettiInvM a b w z ^ 2 - 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2)) /
          (2 * ((a + b) / 2) ^ 2) := by
          have hab2 : (a + b) ^ 2 ≠ 0 := pow_ne_zero 2 hab_pos.ne'
          field_simp [hab2]
          ring

/-- Equivalence of the two radial inversion formulas in terms of $m$ and in closed form. -/
theorem ghizzettiInvR_eq_sqrt_m {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let m := ghizzettiInvM a b w z
    ghizzettiInvR a b w z =
      Real.sqrt ((m + Real.sqrt (m ^ 2 - 4 * A ^ 2 * B ^ 2)) / (2 * A ^ 2)) := by
  dsimp only
  rw [← Real.sqrt_sq (ghizzettiInvR_nonneg hb hab w z), ghizzettiInvR_sq hb hab w z]

/-- Left-inversion of the radial coordinate on Ghizzetti coordinates for $r \ge q$. -/
theorem ghizzettiInvR_ghizzettiMap {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : Real.sqrt ((a - b) / (a + b)) ≤ r) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    ghizzettiInvR a b w z = r := by
  dsimp only
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  rw [ghizzettiInvR_eq_sqrt_m hb hab, ← ghizzetti_r_sq_eq_pos_root hb hab hr θ,
    Real.sqrt_sq (le_trans hq.le hr)]

/-! ### Angular Inversion and Counterexample to Unsigned Sine Formula -/

/-- Square of `ghizzettiInvSinAbs` for $0 < b < a$. -/
theorem ghizzettiInvSinAbs_sq_eq {a b : ℝ} (hb : 0 < b) (hab : b < a) (w z : ℝ) :
    ghizzettiInvSinAbs a b w z ^ 2 =
      (-(w ^ 2 + z ^ 2) + (a ^ 2 - b ^ 2) +
        Real.sqrt ((w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2)) /
        (2 * (a ^ 2 - b ^ 2)) := by
  rw [ghizzettiInvSinAbs_apply]
  apply Real.sq_sqrt
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have h1 : (w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 ≤
      (w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2 := by
    nlinarith [sq_nonneg z]
  have h2 : |w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2| ≤
      Real.sqrt ((w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  have hnum : 0 ≤ -(w ^ 2 + z ^ 2) + (a ^ 2 - b ^ 2) +
      Real.sqrt ((w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2) := by
    linarith [le_abs_self (w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2)]
  exact div_nonneg hnum (by linarith)

/-- `ghizzettiInvSinAbs` recovers $|\sin\theta|$ on Ghizzetti coordinates for $r \ge q$. -/
theorem ghizzettiInvSinAbs_ghizzettiMap {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : Real.sqrt ((a - b) / (a + b)) ≤ r) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    |Real.sin θ| = ghizzettiInvSinAbs a b w z := by
  dsimp only
  set w := ((a + b) / 2 * r + (a - b) / 2 / r) * Real.cos θ
  set z := ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hr0 : r ≠ 0 := by linarith
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hsq : ghizzettiInvSinAbs a b w z ^ 2 = Real.sin θ ^ 2 := by
    rw [ghizzettiInvSinAbs_sq_eq hb hab]
    have hdisc :
        Real.sqrt ((w ^ 2 + z ^ 2 - a ^ 2 + b ^ 2) ^ 2 + 4 * (a ^ 2 - b ^ 2) * z ^ 2) =
          ((a + b) / 2) ^ 2 * r ^ 2 + ((a - b) / 2) ^ 2 / r ^ 2 -
            2 * ((a + b) / 2) * ((a - b) / 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
      rw [← discrim_eq_sin_form]
      exact ghizzetti_sqrt_discrim hb hab hr0 θ
    have hsum := ghizzetti_sum_sq hr0 a b θ
    dsimp only at hsum
    rw [hdisc]
    change (-(w ^ 2 + z ^ 2) + (a ^ 2 - b ^ 2) + _) / _ = _
    rw [hsum]
    have h4AB : 2 * ((a + b) / 2) * ((a - b) / 2) = (a ^ 2 - b ^ 2) / 2 := by ring
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hc2 : 2 * (a ^ 2 - b ^ 2) ≠ 0 := by linarith
    field_simp [hc2]
    linear_combination -(4 * (a ^ 2 - b ^ 2) * r ^ 2) * htrig
  have hnonneg : 0 ≤ ghizzettiInvSinAbs a b w z := by
    rw [ghizzettiInvSinAbs_apply]
    exact Real.sqrt_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq hnonneg]

/-- Signed recovery of $\sin\theta$ on the open annulus $r > q$: $\sin\theta = \mathrm{sign}(z)
\cdot \mathrm{ghizzettiInvSinAbs}(a, b, w, z)$. -/
theorem sin_eq_sign_z_mul_ghizzettiInvSinAbs {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : Real.sqrt ((a - b) / (a + b)) < r) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    Real.sin θ = Real.sign z * ghizzettiInvSinAbs a b w z := by
  dsimp only
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hrpos : 0 < r := lt_trans hq hr
  have hab_pos : 0 < a + b := by linarith
  have hrad_pos : 0 < (a + b) / 2 * r - (a - b) / 2 / r := by
    have hqsq : (a - b) / (a + b) < r ^ 2 := by
      calc
        (a - b) / (a + b) = Real.sqrt ((a - b) / (a + b)) ^ 2 :=
          (Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) (by linarith))).symm
        _ < r ^ 2 := by nlinarith [hq.le]
    have h1 : a - b < (a + b) * r ^ 2 := by linarith [(div_lt_iff₀ hab_pos).mp hqsq]
    have h2 : (a - b) / 2 < (a + b) / 2 * r ^ 2 := by linarith
    have h3 : (a - b) / 2 / r < (a + b) / 2 * r := by
      rw [div_lt_iff₀ hrpos]
      linarith
    linarith
  rw [← ghizzettiInvSinAbs_ghizzettiMap hb hab hr.le θ]
  rcases lt_trichotomy (Real.sin θ) 0 with hneg | hzero | hpos
  · have hz_neg : ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ < 0 :=
      mul_neg_of_pos_of_neg hrad_pos hneg
    rw [Real.sign_of_neg hz_neg, abs_of_neg hneg]
    ring
  · rw [hzero, mul_zero, Real.sign_zero, abs_zero, zero_mul]
  · have hz_pos : 0 < ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ :=
      mul_pos hrad_pos hpos
    rw [Real.sign_of_pos hz_pos, abs_of_pos hpos, one_mul]

/-- Explicit counterexample at $(a, b) = (2, 1)$, $r = 1 \in [q, 1]$, and $\theta = 3\pi/2$:
$\sin(3\pi/2) = -1$ whereas `ghizzettiInvSinAbs` evaluates to $+1$. -/
theorem erratum_thetafinal_counterexample :
    let a : ℝ := 2
    let b : ℝ := 1
    let q := Real.sqrt ((a - b) / (a + b))
    let r : ℝ := 1
    let θ : ℝ := 3 * Real.pi / 2
    let w := ((a + b) / 2 * r + (a - b) / 2 / r) * Real.cos θ
    let z := ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ
    (q ≤ r ∧ r ≤ 1) ∧
      (0 ≤ θ ∧ θ ≤ 2 * Real.pi) ∧
      Real.sin θ = -1 ∧
      ghizzettiInvSinAbs a b w z = 1 ∧
      Real.sin θ ≠ ghizzettiInvSinAbs a b w z := by
  dsimp only
  set w := (((2 : ℝ) + 1) / 2 * 1 + ((2 : ℝ) - 1) / 2 / 1) * Real.cos (3 * Real.pi / 2)
  set z := (((2 : ℝ) + 1) / 2 * 1 - ((2 : ℝ) - 1) / 2 / 1) * Real.sin (3 * Real.pi / 2)
  have hq : Real.sqrt (((2 : ℝ) - 1) / (2 + 1)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  have habs := ghizzettiInvSinAbs_ghizzettiMap (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) hq (3 * Real.pi / 2)
  dsimp only at habs
  have hval : ghizzettiInvSinAbs 2 1 w z = 1 := by
    rw [← habs, hsin]
    norm_num
  refine ⟨⟨hq, le_rfl⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩, hsin, hval, ?_⟩
  rw [hsin, hval]
  norm_num

/-- Counterexample instantiated directly from the correlated Brownian motion parameters $R = 1$
and $\rho = 3/5$, giving $a = 1 / \sqrt{1 - |\rho|}$ and $b = 1 / \sqrt{1 + |\rho|}$. -/
theorem erratum_thetafinal_counterexample_correlated :
    let R : ℝ := 1
    let ρ : ℝ := 3 / 5
    let a := R / Real.sqrt (1 - |ρ|)
    let b := R / Real.sqrt (1 + |ρ|)
    let q := Real.sqrt ((a - b) / (a + b))
    let r : ℝ := 1
    let θ : ℝ := 3 * Real.pi / 2
    let w := ((a + b) / 2 * r + (a - b) / 2 / r) * Real.cos θ
    let z := ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ
    (0 < b ∧ b < a) ∧
      (q ≤ r ∧ r ≤ 1) ∧
      (0 ≤ θ ∧ θ ≤ 2 * Real.pi) ∧
      Real.sin θ = -1 ∧
      ghizzettiInvSinAbs a b w z = 1 ∧
      Real.sin θ ≠ ghizzettiInvSinAbs a b w z := by
  dsimp only
  set a : ℝ := 1 / Real.sqrt (1 - |(3 / 5 : ℝ)|)
  set b : ℝ := 1 / Real.sqrt (1 + |(3 / 5 : ℝ)|)
  set w := ((a + b) / 2 * 1 + (a - b) / 2 / 1) * Real.cos (3 * Real.pi / 2)
  set z := ((a + b) / 2 * 1 - (a - b) / 2 / 1) * Real.sin (3 * Real.pi / 2)
  have habs_rho : |(3 / 5 : ℝ)| = 3 / 5 := abs_of_pos (by norm_num)
  have hs1 : 0 < Real.sqrt (1 - |(3 / 5 : ℝ)|) := Real.sqrt_pos.mpr (by norm_num [habs_rho])
  have hs2 : 0 < Real.sqrt (1 + |(3 / 5 : ℝ)|) := Real.sqrt_pos.mpr (by norm_num [habs_rho])
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hba : b < a := by
    dsimp only [a, b]
    rw [habs_rho]
    exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hq : Real.sqrt ((a - b) / (a + b)) ≤ 1 := by
    have hnum_le : a - b ≤ a + b := by linarith
    calc
      Real.sqrt ((a - b) / (a + b)) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr hnum_le)
      _ = 1 := Real.sqrt_one
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  have habs := ghizzettiInvSinAbs_ghizzettiMap hb_pos hba hq (3 * Real.pi / 2)
  dsimp only at habs
  have hval : ghizzettiInvSinAbs a b w z = 1 := by
    rw [← habs, hsin]
    norm_num
  refine ⟨⟨hb_pos, hba⟩, ⟨hq, le_rfl⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩, hsin, hval, ?_⟩
  rw [hsin, hval]
  norm_num

/-! ### Elliptic Coordinate Inversion and Equivalence -/

/-- Expression for $\sin^2\varphi$ in terms of $w$ and $\cosh\eta$ in elliptic coordinates. -/
theorem elliptic_sin_sq_phi {a b : ℝ} (hb : 0 < b) (hab : b < a) (η φ : ℝ) :
    let w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
    Real.sin φ ^ 2 = 1 - w ^ 2 / ((a ^ 2 - b ^ 2) * Real.cosh η ^ 2) := by
  dsimp only
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hcosh : 0 < Real.cosh η := Real.cosh_pos η
  have hden : (a ^ 2 - b ^ 2) * Real.cosh η ^ 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hc.le
  have hnum :
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ) ^ 2 =
        (a ^ 2 - b ^ 2) * Real.cosh η ^ 2 * Real.cos φ ^ 2 := by
    calc
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ) ^ 2
          = Real.sqrt (a ^ 2 - b ^ 2) ^ 2 * Real.cosh η ^ 2 * Real.cos φ ^ 2 := by ring
      _ = (a ^ 2 - b ^ 2) * Real.cosh η ^ 2 * Real.cos φ ^ 2 := by rw [hsq]
  rw [hnum, mul_div_cancel_left₀ _ hden]
  exact Real.sin_sq φ

/-- Biquadratic equation satisfied by $\sinh^2\eta$ in elliptic coordinates. -/
theorem elliptic_sinh_sq_quadratic {a b : ℝ} (hb : 0 < b) (hab : b < a) (η φ : ℝ) :
    let w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
    let z := Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ
    (a ^ 2 - b ^ 2) * Real.sinh η ^ 4 -
      (w ^ 2 + z ^ 2 - (a ^ 2 - b ^ 2)) * Real.sinh η ^ 2 - z ^ 2 = 0 := by
  dsimp only
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hsq : Real.sqrt (a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hc.le
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hhyp : Real.cosh η ^ 2 = Real.sinh η ^ 2 + 1 := Real.cosh_sq η
  have hw2 :
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ) ^ 2 =
        (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + 1) * Real.cos φ ^ 2 := by
    calc
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ) ^ 2
          = Real.sqrt (a ^ 2 - b ^ 2) ^ 2 * Real.cosh η ^ 2 * Real.cos φ ^ 2 := by ring
      _ = (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + 1) * Real.cos φ ^ 2 := by rw [hsq, hhyp]
  have hz2 :
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ) ^ 2 =
        (a ^ 2 - b ^ 2) * Real.sinh η ^ 2 * Real.sin φ ^ 2 := by
    calc
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ) ^ 2
          = Real.sqrt (a ^ 2 - b ^ 2) ^ 2 * Real.sinh η ^ 2 * Real.sin φ ^ 2 := by ring
      _ = (a ^ 2 - b ^ 2) * Real.sinh η ^ 2 * Real.sin φ ^ 2 := by rw [hsq]
  rw [hw2, hz2]
  linear_combination -((a ^ 2 - b ^ 2) * Real.sinh η ^ 2 * (Real.sinh η ^ 2 + 1)) * htrig

private lemma elliptic_sum_sq_and_discrim {a b : ℝ} (hb : 0 < b) (hab : b < a) (η φ : ℝ) :
    let w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
    let z := Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ
    w ^ 2 + z ^ 2 = (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + Real.cos φ ^ 2) ∧
      Real.sqrt (discrim a b w z) = (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + Real.sin φ ^ 2) := by
  dsimp only
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hsq : Real.sqrt (a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hc.le
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hhyp : Real.cosh η ^ 2 = Real.sinh η ^ 2 + 1 := Real.cosh_sq η
  have hw2 :
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ) ^ 2 =
        (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + 1) * Real.cos φ ^ 2 := by
    calc
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ) ^ 2
          = Real.sqrt (a ^ 2 - b ^ 2) ^ 2 * Real.cosh η ^ 2 * Real.cos φ ^ 2 := by ring
      _ = (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + 1) * Real.cos φ ^ 2 := by rw [hsq, hhyp]
  have hz2 :
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ) ^ 2 =
        (a ^ 2 - b ^ 2) * Real.sinh η ^ 2 * Real.sin φ ^ 2 := by
    calc
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ) ^ 2
          = Real.sqrt (a ^ 2 - b ^ 2) ^ 2 * Real.sinh η ^ 2 * Real.sin φ ^ 2 := by ring
      _ = (a ^ 2 - b ^ 2) * Real.sinh η ^ 2 * Real.sin φ ^ 2 := by rw [hsq]
  have hsum :
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ) ^ 2 +
          (Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ) ^ 2 =
        (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + Real.cos φ ^ 2) := by
    rw [hw2, hz2]
    linear_combination (a ^ 2 - b ^ 2) * Real.sinh η ^ 2 * htrig
  refine ⟨hsum, ?_⟩
  rw [discrim_eq_sub_sq, hsum, hz2]
  have hdisc :
      ((a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + Real.cos φ ^ 2) - (a ^ 2 - b ^ 2)) ^ 2 +
          4 * (a ^ 2 - b ^ 2) * ((a ^ 2 - b ^ 2) * Real.sinh η ^ 2 * Real.sin φ ^ 2) =
        ((a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + Real.sin φ ^ 2)) ^ 2 := by
    have hcos : Real.cos φ ^ 2 - 1 = -Real.sin φ ^ 2 := by linarith
    have h1 : (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + Real.cos φ ^ 2) - (a ^ 2 - b ^ 2) =
        (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 - Real.sin φ ^ 2) := by
      calc
        (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + Real.cos φ ^ 2) - (a ^ 2 - b ^ 2)
            = (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + (Real.cos φ ^ 2 - 1)) := by ring
        _ = (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 - Real.sin φ ^ 2) := by rw [hcos]; ring
    rw [h1]
    ring
  rw [hdisc, Real.sqrt_sq (by positivity)]

/-- Evaluation of `ellipticInvSinhSq` on elliptic coordinates. -/
theorem ellipticInvSinhSq_eq {a b : ℝ} (hb : 0 < b) (hab : b < a) (η φ : ℝ) :
    let w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
    let z := Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ
    ellipticInvSinhSq a b w z = Real.sinh η ^ 2 := by
  dsimp only
  rw [ellipticInvSinhSq_apply]
  change (_ + Real.sqrt (discrim a b _ _)) / (2 * (a ^ 2 - b ^ 2)) = _
  obtain ⟨hsum, hdisc⟩ := elliptic_sum_sq_and_discrim hb hab η φ
  rw [hsum, hdisc]
  have hc : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  field_simp [hc]
  linear_combination htrig

/-- Expression for `ghizzettiInvM` in elliptic coordinates:
$m = (a^2 - b^2)(\sinh^2\eta + 1/2)$. -/
theorem ghizzettiInvM_elliptic_eq {a b : ℝ} (hb : 0 < b) (hab : b < a) (η φ : ℝ) :
    let w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
    let z := Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ
    ghizzettiInvM a b w z = (a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + 1 / 2) := by
  dsimp only
  rw [ghizzettiInvM_apply]
  change (_ + Real.sqrt (discrim a b _ _)) / 2 = _
  obtain ⟨hsum, hdisc⟩ := elliptic_sum_sq_and_discrim hb hab η φ
  rw [hsum, hdisc]
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linear_combination (a ^ 2 - b ^ 2) / 2 * htrig

/-- Radial square identity $r^2 = q^2 e^{2\eta}$ in elliptic coordinates for $\eta \ge 0$. -/
theorem r_sq_eq_q_sq_mul_exp_two_eta {a b η : ℝ} (hb : 0 < b) (hab : b < a)
    (hη : 0 ≤ η) (φ : ℝ) :
    let q := Real.sqrt ((a - b) / (a + b))
    let w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
    let z := Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ
    ghizzettiInvR a b w z ^ 2 = q ^ 2 * Real.exp (2 * η) := by
  dsimp only
  rw [ghizzettiInvR_sq hb hab, ghizzettiInvM_elliptic_eq hb hab η φ]
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hab_pos : 0 < a + b := by linarith
  have hrad :
      ((a ^ 2 - b ^ 2) * (Real.sinh η ^ 2 + 1 / 2)) ^ 2 -
          4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2 =
        ((a ^ 2 - b ^ 2) * Real.sinh η * Real.cosh η) ^ 2 := by
    have hhyp : Real.cosh η ^ 2 = Real.sinh η ^ 2 + 1 := Real.cosh_sq η
    have h4AB : 4 * ((a + b) / 2) ^ 2 * ((a - b) / 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 / 4 := by ring
    rw [h4AB]
    linear_combination -((a ^ 2 - b ^ 2) ^ 2 * Real.sinh η ^ 2) * hhyp
  have hsinh : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.mpr hη
  have hcosh : 0 < Real.cosh η := Real.cosh_pos η
  rw [hrad, Real.sqrt_sq (by positivity)]
  have hqsq : Real.sqrt ((a - b) / (a + b)) ^ 2 = (a - b) / (a + b) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) (by linarith))
  have hexp : Real.exp (2 * η) = (Real.cosh η + Real.sinh η) ^ 2 := by
    rw [Real.cosh_add_sinh, sq, ← Real.exp_add, two_mul]
  have hhyp : Real.cosh η ^ 2 = Real.sinh η ^ 2 + 1 := Real.cosh_sq η
  rw [hqsq, hexp]
  have hab2 : (a + b) ^ 2 ≠ 0 := pow_ne_zero 2 hab_pos.ne'
  field_simp [hab2]
  linear_combination -(a ^ 2 - b ^ 2) * hhyp

/-- Radial coordinate $r = q e^\eta$ in elliptic coordinates for $\eta \ge 0$. -/
theorem ghizzettiInvR_elliptic_eq {a b η : ℝ} (hb : 0 < b) (hab : b < a)
    (hη : 0 ≤ η) (φ : ℝ) :
    let q := Real.sqrt ((a - b) / (a + b))
    let w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
    let z := Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ
    ghizzettiInvR a b w z = q * Real.exp η := by
  dsimp only
  set w := Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ
  set z := Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ
  have hnonneg : 0 ≤ ghizzettiInvR a b w z := ghizzettiInvR_nonneg hb hab w z
  have hrhs : 0 ≤ Real.sqrt ((a - b) / (a + b)) * Real.exp η := by positivity
  have hexp : Real.exp (2 * η) = Real.exp η ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [← Real.sqrt_sq hnonneg, r_sq_eq_q_sq_mul_exp_two_eta hb hab hη φ,
    show Real.sqrt ((a - b) / (a + b)) ^ 2 * Real.exp (2 * η) =
      (Real.sqrt ((a - b) / (a + b)) * Real.exp η) ^ 2 by rw [mul_pow, hexp],
    Real.sqrt_sq hrhs]

private lemma aq_eq_half_sqrt {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    (a + b) / 2 * Real.sqrt ((a - b) / (a + b)) = Real.sqrt (a ^ 2 - b ^ 2) / 2 ∧
      (a - b) / 2 / Real.sqrt ((a - b) / (a + b)) = Real.sqrt (a ^ 2 - b ^ 2) / 2 := by
  have hab_pos : 0 < a + b := by linarith
  have hc : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hqsq : Real.sqrt ((a - b) / (a + b)) ^ 2 = (a - b) / (a + b) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) (by linarith))
  have h1 : (a + b) / 2 * Real.sqrt ((a - b) / (a + b)) = Real.sqrt (a ^ 2 - b ^ 2) / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (a + b) / 2 * Real.sqrt ((a - b) / (a + b)))]
    have hsq1 :
        ((a + b) / 2 * Real.sqrt ((a - b) / (a + b))) ^ 2 = (a ^ 2 - b ^ 2) / 4 := by
      rw [mul_pow, hqsq]
      have hab_ne : a + b ≠ 0 := hab_pos.ne'
      field_simp [hab_ne]
      ring
    rw [hsq1, Real.sqrt_div hc.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨h1, ?_⟩
  have hq_ne : Real.sqrt ((a - b) / (a + b)) ≠ 0 := hq.ne'
  rw [div_eq_iff hq_ne]
  calc
    (a - b) / 2 = ((a + b) / 2 * Real.sqrt ((a - b) / (a + b))) *
        Real.sqrt ((a - b) / (a + b)) := by
      rw [mul_assoc, ← sq, hqsq]
      have hab_ne : a + b ≠ 0 := hab_pos.ne'
      field_simp [hab_ne]
    _ = Real.sqrt (a ^ 2 - b ^ 2) / 2 * Real.sqrt ((a - b) / (a + b)) := by rw [h1]

private lemma ghizzetti_coeff_exp {a b : ℝ} (hb : 0 < b) (hab : b < a) (t : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let q := Real.sqrt ((a - b) / (a + b))
    A * (q * Real.exp t) + B / (q * Real.exp t) = Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh t ∧
      A * (q * Real.exp t) - B / (q * Real.exp t) = Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh t := by
  dsimp only
  obtain ⟨hAq, hBq⟩ := aq_eq_half_sqrt hb hab
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hexp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hq_ne : Real.sqrt ((a - b) / (a + b)) ≠ 0 := hq.ne'
  have hdiv :
      (a - b) / 2 / (Real.sqrt ((a - b) / (a + b)) * Real.exp t) =
        ((a - b) / 2 / Real.sqrt ((a - b) / (a + b))) * Real.exp (-t) := by
    rw [Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv]
  rw [hdiv, ← mul_assoc, hAq, hBq, Real.cosh_eq, Real.sinh_eq]
  exact ⟨by ring, by ring⟩

private lemma ghizzettiInvR_lt_q {a b r : ℝ} (hb : 0 < b) (hab : b < a)
    (hr0 : 0 < r) (hrq : r < Real.sqrt ((a - b) / (a + b))) (θ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let q := Real.sqrt ((a - b) / (a + b))
    let w := (A * r + B / r) * Real.cos θ
    let z := (A * r - B / r) * Real.sin θ
    ghizzettiInvR a b w z = q ^ 2 / r := by
  dsimp only
  set A := (a + b) / 2
  set B := (a - b) / 2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hab_pos : 0 < a + b := by linarith
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hm := ghizzettiInvM_eq_of_ne_zero hb hab hr0.ne' θ
  dsimp only at hm
  rw [ghizzettiInvR_eq_sqrt_m hb hab, hm]
  have hqsq : Real.sqrt ((a - b) / (a + b)) ^ 2 = (a - b) / (a + b) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hab.le) (by linarith))
  have hdiff_nonneg : 0 ≤ B ^ 2 / r ^ 2 - A ^ 2 * r ^ 2 := by
    have hr2_lt : r ^ 2 < (a - b) / (a + b) := by
      calc
        r ^ 2 < Real.sqrt ((a - b) / (a + b)) ^ 2 := by nlinarith [hr0.le]
        _ = (a - b) / (a + b) := hqsq
    have h1 : (a + b) * r ^ 2 < a - b := by linarith [(lt_div_iff₀ hab_pos).mp hr2_lt]
    have h2 : A * r ^ 2 < B := by dsimp only [A, B]; linarith
    have hA_r2 : 0 ≤ A * r ^ 2 := by positivity
    have hAB_r4 : A ^ 2 * r ^ 2 * r ^ 2 ≤ B ^ 2 := by nlinarith
    exact sub_nonneg.mpr ((le_div_iff₀ (pow_pos hr0 2)).mpr hAB_r4)
  have hsq :
      (A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2) ^ 2 - 4 * A ^ 2 * B ^ 2 =
        (B ^ 2 / r ^ 2 - A ^ 2 * r ^ 2) ^ 2 := by
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0.ne'
    field_simp [hr2]
    ring
  rw [hsq, Real.sqrt_sq hdiff_nonneg, hqsq]
  have hinside :
      (A ^ 2 * r ^ 2 + B ^ 2 / r ^ 2 + (B ^ 2 / r ^ 2 - A ^ 2 * r ^ 2)) / (2 * A ^ 2) =
        ((a - b) / (a + b) / r) ^ 2 := by
    dsimp only [A, B]
    have hab_ne : a + b ≠ 0 := hab_pos.ne'
    have hr_ne : r ≠ 0 := hr0.ne'
    field_simp [hab_ne, hr_ne]
    ring
  rw [hinside, Real.sqrt_sq (by positivity)]

private lemma cos_sin_eq_iff_exists_int (θ ψ : ℝ) :
    Real.cos θ = Real.cos ψ ∧ Real.sin θ = Real.sin ψ ↔
      ∃ k : ℤ, θ = ψ + 2 * Real.pi * k := by
  constructor
  · rintro ⟨hc, hs⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · have : ψ + 2 * Real.pi * k = ψ + k * (2 * Real.pi) := by ring
      rw [this]
      exact (Real.cos_periodic.int_mul k) ψ
    · have : ψ + 2 * Real.pi * k = ψ + k * (2 * Real.pi) := by ring
      rw [this]
      exact (Real.sin_periodic.int_mul k) ψ

/-- Complete characterization of when Ghizzetti annulus coordinates $(r, \theta)$ ($r > 0$) and
elliptic coordinates $(\eta, \varphi)$ ($\eta \ge 0$) define the same point $(w, z)$, capturing
both the principal branch $r = q e^\eta, \theta \equiv \varphi \pmod{2\pi}$ and the Joukowsky
reflection branch $r = q e^{-\eta}, \theta \equiv -\varphi \pmod{2\pi}$ (which coincide on the
focal segment $\eta = 0, r = q$). -/
theorem ghizzettiMap_eq_elliptic_full_iff {a b r η : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : 0 < r) (hη : 0 ≤ η) (θ φ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let q := Real.sqrt ((a - b) / (a + b))
    ((A * r + B / r) * Real.cos θ, (A * r - B / r) * Real.sin θ) =
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ,
       Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ) ↔
      (r = q * Real.exp η ∧ ∃ k : ℤ, θ = φ + 2 * Real.pi * k) ∨
        (r = q * Real.exp (-η) ∧ ∃ k : ℤ, θ = -φ + 2 * Real.pi * k) := by
  dsimp only
  set q := Real.sqrt ((a - b) / (a + b))
  set c := Real.sqrt (a ^ 2 - b ^ 2)
  set w := ((a + b) / 2 * r + (a - b) / 2 / r) * Real.cos θ
  set z := ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ
  have hc : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hcosh : 0 < Real.cosh η := Real.cosh_pos η
  constructor
  · intro hp
    have hw : w = c * Real.cosh η * Real.cos φ := congr_arg Prod.fst hp
    have hz : z = c * Real.sinh η * Real.sin φ := congr_arg Prod.snd hp
    have hR_ellip := ghizzettiInvR_elliptic_eq hb hab hη φ
    dsimp only at hR_ellip
    rcases le_or_gt q r with hqr | hrq
    · have hR_ghiz := ghizzettiInvR_ghizzettiMap hb hab hqr θ
      dsimp only at hR_ghiz
      have hr_eq : r = q * Real.exp η := by
        calc
          r = ghizzettiInvR a b w z := hR_ghiz.symm
          _ = ghizzettiInvR a b (c * Real.cosh η * Real.cos φ) (c * Real.sinh η * Real.sin φ) := by
                rw [hw, hz]
          _ = q * Real.exp η := hR_ellip
      obtain ⟨hadd, hsub⟩ := ghizzetti_coeff_exp hb hab η
      have hcos : Real.cos θ = Real.cos φ := by
        have hw' : c * Real.cosh η * Real.cos θ = c * Real.cosh η * Real.cos φ := by
          have hw0 : ((a + b) / 2 * r + (a - b) / 2 / r) * Real.cos θ =
              c * Real.cosh η * Real.cos φ := hw
          rwa [hr_eq, hadd] at hw0
        exact mul_left_cancel₀ (mul_ne_zero hc.ne' hcosh.ne') hw'
      rcases eq_or_lt_of_le hη with rfl | hη_pos
      · rw [Real.exp_zero, mul_one] at hr_eq
        rcases Real.Angle.cos_eq_iff_coe_eq_or_eq_neg.mp hcos with hang | hang
        · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
          exact Or.inl ⟨by simp [hr_eq], k, by linarith⟩
        · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
          exact Or.inr ⟨by simp [hr_eq], k, by linarith⟩
      · have hsinh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη_pos
        have hsin : Real.sin θ = Real.sin φ := by
          have hz' : c * Real.sinh η * Real.sin θ = c * Real.sinh η * Real.sin φ := by
            have hz0 : ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ =
                c * Real.sinh η * Real.sin φ := hz
            rwa [hr_eq, hsub] at hz0
          exact mul_left_cancel₀ (mul_ne_zero hc.ne' hsinh.ne') hz'
        exact Or.inl ⟨hr_eq, (cos_sin_eq_iff_exists_int θ φ).mp ⟨hcos, hsin⟩⟩
    · have hR_ghiz := ghizzettiInvR_lt_q hb hab hr hrq θ
      dsimp only at hR_ghiz
      have hq2r : q ^ 2 / r = q * Real.exp η := by
        calc
          q ^ 2 / r = ghizzettiInvR a b w z := hR_ghiz.symm
          _ = ghizzettiInvR a b (c * Real.cosh η * Real.cos φ) (c * Real.sinh η * Real.sin φ) := by
                rw [hw, hz]
          _ = q * Real.exp η := hR_ellip
      have hr_eq : r = q * Real.exp (-η) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        have hr_ne : r ≠ 0 := hr.ne'
        have hq_ne : q ≠ 0 := hq.ne'
        have hexp_ne : Real.exp η ≠ 0 := Real.exp_ne_zero η
        rw [div_eq_iff hr_ne] at hq2r
        rw [eq_div_iff hexp_ne]
        nlinarith
      have hη_pos : 0 < η := by
        rcases eq_or_lt_of_le hη with rfl | hpos
        · simp [hr_eq] at hrq
        · exact hpos
      have hsinh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη_pos
      obtain ⟨hadd, hsub⟩ := ghizzetti_coeff_exp hb hab (-η)
      rw [Real.cosh_neg] at hadd
      rw [Real.sinh_neg] at hsub
      have hcos : Real.cos θ = Real.cos (-φ) := by
        rw [Real.cos_neg]
        have hw' : c * Real.cosh η * Real.cos θ = c * Real.cosh η * Real.cos φ := by
          have hw0 : ((a + b) / 2 * r + (a - b) / 2 / r) * Real.cos θ =
              c * Real.cosh η * Real.cos φ := hw
          rwa [hr_eq, hadd] at hw0
        exact mul_left_cancel₀ (mul_ne_zero hc.ne' hcosh.ne') hw'
      have hsin : Real.sin θ = Real.sin (-φ) := by
        rw [Real.sin_neg]
        have hz' : c * Real.sinh η * (-Real.sin θ) = c * Real.sinh η * Real.sin φ := by
          have hz1 : c * (-Real.sinh η) * Real.sin θ = c * Real.sinh η * Real.sin φ := by
            have hz0 : ((a + b) / 2 * r - (a - b) / 2 / r) * Real.sin θ =
                c * Real.sinh η * Real.sin φ := hz
            rwa [hr_eq, hsub] at hz0
          linarith
        have hneg : -Real.sin θ = Real.sin φ :=
          mul_left_cancel₀ (mul_ne_zero hc.ne' hsinh.ne') hz'
        linarith
      exact Or.inr ⟨hr_eq, (cos_sin_eq_iff_exists_int θ (-φ)).mp ⟨hcos, hsin⟩⟩
  · rintro (⟨hr_eq, hk⟩ | ⟨hr_eq, hk⟩)
    · obtain ⟨hcos, hsin⟩ := (cos_sin_eq_iff_exists_int θ φ).mpr hk
      obtain ⟨hadd, hsub⟩ := ghizzetti_coeff_exp hb hab η
      ext <;> dsimp only [w, z]
      · rw [hr_eq, hadd, hcos]
      · rw [hr_eq, hsub, hsin]
    · obtain ⟨hcos, hsin⟩ := (cos_sin_eq_iff_exists_int θ (-φ)).mpr hk
      obtain ⟨hadd, hsub⟩ := ghizzetti_coeff_exp hb hab (-η)
      rw [Real.cosh_neg] at hadd
      rw [Real.sinh_neg] at hsub
      rw [Real.cos_neg] at hcos
      rw [Real.sin_neg] at hsin
      ext <;> dsimp only [w, z]
      · rw [hr_eq, hadd, hcos]
      · rw [hr_eq, hsub, hsin]
        ring

/-- Equivalence between Ghizzetti annulus coordinates $(r, \theta)$ on the non-focal annulus
$r > q$ and elliptic coordinates $(\eta, \varphi)$ ($\eta \ge 0$): $(w_{\mathrm{ghiz}}(r, \theta),
z_{\mathrm{ghiz}}(r, \theta)) = (w_{\mathrm{ellip}}(\eta, \varphi), z_{\mathrm{ellip}}(\eta,
\varphi))$ holds if and only if $r = q e^\eta$ and $\theta = \varphi + 2\pi k$ for some
$k \in \mathbb{Z}$. -/
theorem ghizzettiMap_eq_elliptic_iff {a b r η : ℝ} (hb : 0 < b) (hab : b < a)
    (hr : Real.sqrt ((a - b) / (a + b)) < r) (hη : 0 ≤ η) (θ φ : ℝ) :
    let A := (a + b) / 2
    let B := (a - b) / 2
    let q := Real.sqrt ((a - b) / (a + b))
    ((A * r + B / r) * Real.cos θ, (A * r - B / r) * Real.sin θ) =
      (Real.sqrt (a ^ 2 - b ^ 2) * Real.cosh η * Real.cos φ,
       Real.sqrt (a ^ 2 - b ^ 2) * Real.sinh η * Real.sin φ) ↔
      r = q * Real.exp η ∧ ∃ k : ℤ, θ = φ + 2 * Real.pi * k := by
  dsimp only
  have hq : 0 < Real.sqrt ((a - b) / (a + b)) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by linarith))
  have hfull := ghizzettiMap_eq_elliptic_full_iff hb hab (lt_trans hq hr) hη θ φ
  dsimp only at hfull
  rw [hfull]
  refine ⟨fun h ↦ h.elim id fun ⟨hr_eq, _⟩ ↦ ?_, Or.inl⟩
  have hexp : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hle : Real.sqrt ((a - b) / (a + b)) * Real.exp (-η) ≤ Real.sqrt ((a - b) / (a + b)) :=
    mul_le_of_le_one_right hq.le hexp
  linarith

end Papers.arxiv_2109_00144
