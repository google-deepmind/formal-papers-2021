module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril and Sergey Kirgizov,
   "Lattice paths with a first return decomposition constrained by the maximal height of a
   pattern", arXiv:2110.02831 (v1), https://arxiv.org/abs/2110.02831. Original paper copyright
   (c) 2021 Jean-Luc Baril and Sergey Kirgizov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2110_02831.ConstrainedPaths

/-!
# Closed-Form Generating Series for Pattern-Height Constrained Lattice Paths

This module formalizes the closed-form quadratic and formal-square-root generating-function
corollaries of Section 3 of Jean-Luc Baril and Sergey Kirgizov, *Lattice paths with a first return
decomposition constrained by the maximal height of a pattern* (`arXiv:2110.02831v2`), across all
four lattice path families (Dyck, Motzkin, skew Dyck, and skew Motzkin paths), together with
explicit counterexamples documenting the `r_π = 0` boundary condition for skew Dyck paths and the
`q(x) = x A_0(x) + 1 ≠ 1` correction for skew Motzkin paths.

## Main declarations

- **Explicit discriminants and Möbius coefficients**:
  - `dyckClosedDiscriminant`, `dyckClosedDiscriminant_eq_mobiusDiscriminant`,
    `neg_mobiusC_sub_mobiusB_zero`, `two_mul_mobiusD_zero`: the 10-term polynomial discriminant
    $\Delta_{\mathrm{D}}(p, u, v)$ of Equation (6) and its agreement with
    `mobiusDiscriminant p 0 u v`.
  - `skewDyckClosedDiscriminant`, `skewDyckClosedDiscriminant_eq_mobiusDiscriminant`,
    `neg_mobiusC_sub_mobiusB_one`, `two_mul_mobiusD_one`: the 25-term polynomial discriminant
    $\Delta_{\mathrm{SD}}(p, u, v)$ of Equation (7) and its agreement with
    `mobiusDiscriminant p 1 u v`.
  - `four_mul_mobiusD_mul_quadratic_eq_zero_of_posSqrt_eq`: converse squaring identity recovering
    the cleared Möbius quadratic equation from any formal square-root closed form.
- **Pre-anchor partial sums and constant terms**:
  - `partialSeriesSum_dyckConstrainedFiberSeries_max_sub`,
    `partialSeriesSum_dyckConstrainedFiberSeries_sub_of_one_le` (and Motzkin, skew Dyck, and skew
    Motzkin counterparts): $B_r - A_r = A_0$ for $r = \max(r_\pi, 1)$ unconditionally and for
    $r = r_\pi$ whenever $1 \le r_\pi$.
  - `constantCoeff_dyckConstrainedSeries`, `constantCoeff_dyckConstrainedFiberSeries` (and Motzkin,
    skew Dyck, and skew Motzkin counterparts): constant-term evaluations establishing unit
    invertibility of the non-monomial denominator factors in $R\llbracket X \rrbracket$.
- **Dyck and Motzkin closed forms**:
  - `dyckConstrainedSeries_quadratic_of_one_le`, `dyckConstrainedSeries_quadratic`,
    `two_mul_X_sq_mul_dyckConstrainedSeries_eq_of_one_le`,
    `two_mul_X_sq_mul_dyckConstrainedSeries_eq`: Equation (6) for Dyck paths.
  - `motzkinConstrainedSeries_quadratic_of_one_le`, `motzkinConstrainedSeries_quadratic`,
    `two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq_of_one_le`,
    `two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq`: Equation (6) evaluated at $p = X^2$ for
    Motzkin paths (with $u$ and $v$ un-substituted).
- **Skew Dyck closed forms and `r_π = 0` counterexamples**:
  - `skewDyckConstrainedSeries_quadratic_of_one_le`, `skewDyckConstrainedSeries_quadratic`,
    `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_one_le`,
    `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_flat_free`,
    `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq`: Equation (7) for skew Dyck paths.
  - `not_isAnchoredMobiusRecurrence_zero_skewDyck_flat`, `skewDyck_flat_quadratic_zero_ne_zero`,
    `skewDyck_flat_ne_eq7_zero`: counterexamples at $\pi = F$ ($r_\pi = 0$) showing failure of the
    $r = 0, k = 1$ recurrence and of the $r = 0$ ($u = A_0, v = 0$) specialization of Equation (7).
- **Skew Motzkin closed forms and `eq7(X^2)` counterexamples**:
  - `skewMotzkinConstrainedSeries_quadratic_of_one_le`, `skewMotzkinConstrainedSeries_quadratic`,
    `two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq_of_one_le`,
    `two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq`: exact quadratic and radical closed
    forms for skew Motzkin paths with $p = X^2$ and $q = X A_0(X) + 1$.
  - `skewMotzkin_up_quadratic_at_X_sq_ne_zero`, `skewMotzkin_up_ne_eq7_at_X_sq`: counterexamples at
    $\pi = U$ ($r_U = 1$) refuting the prose claim that skew Motzkin paths satisfy Equation (7)
    evaluated at $X^2$.

## Source correspondence

- `arXiv:2110.02831v2`:
  - Section 3.1, Corollary (``, lines 388–395): `dyckClosedDiscriminant`,
    `dyckClosedDiscriminant_eq_mobiusDiscriminant`, `dyckConstrainedSeries_quadratic_of_one_le`,
    `two_mul_X_sq_mul_dyckConstrainedSeries_eq_of_one_le`,
    `two_mul_X_sq_mul_dyckConstrainedSeries_eq`.
  - Section 3.1, Motzkin closed form (lines 465–467):
    `motzkinConstrainedSeries_quadratic_of_one_le`,
    `two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq_of_one_le`,
    `two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq`.
  - Section 3.2, Corollary (``, lines 569–578): `skewDyckClosedDiscriminant`,
    `skewDyckClosedDiscriminant_eq_mobiusDiscriminant`,
    `skewDyckConstrainedSeries_quadratic_of_one_le`,
    `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_one_le`,
    `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_flat_free`,
    `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq`.
  - Section 3.2, Skew Motzkin closed form (lines 598–605):
    `skewMotzkinConstrainedSeries_quadratic_of_one_le`,
    `two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq_of_one_le`,
    `two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq`.

## Formalization Notes

- **`r_π = 0` boundary across Dyck, Motzkin, skew Dyck, and skew Motzkin closed forms (`main.tex`
  lines 382–395, 461–467, 562–578, 598–605)**: The paper applies System `` at
  $k \ge r_\pi + 1$ with $r = r_\pi$, $u = A_{r_\pi}$, and $v = A_0$ ($v = 0$ when $r_\pi = 0$ for
  skew Motzkin). For amplitude-`0` patterns such as $\pi = F$ (which appears explicitly in Tables 2
  and 4), $r = 0$ fails for both $v = 0$ and literal $v = A_0$: in Dyck (``) and
  Motzkin (`p = X^2`) Eq. (6) fails at `coeff 1 = 1` / `coeff 2 = 1` (`v = 0`) and `coeff 0 = 1`
  (`v = A_0`); in skew Dyck (``) it fails at `coeff 1 = 2` (`v = 0`) and `coeff 0 = 1`
  (`v = A_0`); and in skew Motzkin `(r = 0, v = 0)` it fails at `coeff 2 = 2`. See also
  `ClosedFormErrata.lean` for the complete suite of `r_π = 0` (`u = A_0, v = 0` and literal
  `v = A_0`) closed-form counterexamples across all four families. Anchoring at `r = max r_π 1`
  holds unconditionally across all four classes.
- **Skew Motzkin closed-form prose (`main.tex` lines 602–605)**: Section 3.2 rightly identifies the
  skew Motzkin recurrence parameters as $p(x) = x^2$ and $q(x) = x A_0(x) + 1$, but then states
  that $A(x)$ is given by Equation (7) applied at $x^2$ (keeping $u$ and $v$ in $x$). Because
  Equation (7) corresponds to $q = 1$ rather than $q = x A_0(x) + 1$, substituting $x^2$ into
  Equation (7) disagrees with the true skew Motzkin generating series starting at length `5` for
  $\pi = U$ (giving $a_5 = 19$ instead of the true value $a_5 = 20$ listed in the Section 3.2
  table). The exact closed form is given by `` at $p = X^2, q = X A_0(X) + 1$.
-/

public section

namespace Papers.arxiv_2110_02831

open Combinatorics PowerSeries
open scoped PowerSeries

/-! ### Explicit discriminants, Möbius numerators, and radical-to-quadratic converse -/

section Discriminants

variable {R : Type*} [CommRing R]

/-- Explicit 10-term polynomial discriminant $\Delta_{\mathrm{D}}(p, u, v) \in R\llbracket X
\rrbracket$ for the $q = 0$ Möbius closed form:
$$\Delta_{\mathrm{D}}(p, u, v) = u^2 v^2 p^4 + 2 u v^3 p^4 + v^4 p^4 - 2 u^2 v p^3 - 2 u v^2 p^3
  - 3 u^2 p^2 - 6 p^2 u v - 2 p^2 v^2 - 2 u p + 1.$$ -/
noncomputable def dyckClosedDiscriminant (p u v : R⟦X⟧) : R⟦X⟧ :=
  u ^ 2 * v ^ 2 * p ^ 4 + 2 * u * v ^ 3 * p ^ 4 + v ^ 4 * p ^ 4 -
    2 * u ^ 2 * v * p ^ 3 - 2 * u * v ^ 2 * p ^ 3 - 3 * u ^ 2 * p ^ 2 -
    6 * p ^ 2 * u * v - 2 * p ^ 2 * v ^ 2 - 2 * u * p + 1

/-- Definitional expansion of `dyckClosedDiscriminant`. -/
theorem dyckClosedDiscriminant_def (p u v : R⟦X⟧) :
    dyckClosedDiscriminant p u v =
      u ^ 2 * v ^ 2 * p ^ 4 + 2 * u * v ^ 3 * p ^ 4 + v ^ 4 * p ^ 4 -
        2 * u ^ 2 * v * p ^ 3 - 2 * u * v ^ 2 * p ^ 3 - 3 * u ^ 2 * p ^ 2 -
        6 * p ^ 2 * u * v - 2 * p ^ 2 * v ^ 2 - 2 * u * p + 1 := by
  rfl

/-- `dyckClosedDiscriminant p u v` agrees identically with `mobiusDiscriminant p 0 u v`. -/
theorem dyckClosedDiscriminant_eq_mobiusDiscriminant (p u v : R⟦X⟧) :
    dyckClosedDiscriminant p u v = mobiusDiscriminant p 0 u v := by
  rw [dyckClosedDiscriminant_def, mobiusDiscriminant_def, mobiusA_def, mobiusB_def, mobiusC_def,
    mobiusD_def]
  ring

/-- Ring homomorphisms on coefficients commute with `dyckClosedDiscriminant`. -/
@[simp]
theorem map_dyckClosedDiscriminant {S : Type*} [CommRing S] (φ : R →+* S) (p u v : R⟦X⟧) :
    map φ (dyckClosedDiscriminant p u v) =
      dyckClosedDiscriminant (map φ p) (map φ u) (map φ v) := by
  rw [dyckClosedDiscriminant_eq_mobiusDiscriminant, dyckClosedDiscriminant_eq_mobiusDiscriminant,
    map_mobiusDiscriminant, map_zero]

/-- Whenever `constantCoeff p = 0`, `dyckClosedDiscriminant p u v` has constant coefficient `1`. -/
theorem constantCoeff_dyckClosedDiscriminant {p : R⟦X⟧} (hp : constantCoeff p = 0)
    (u v : R⟦X⟧) :
    constantCoeff (dyckClosedDiscriminant p u v) = 1 := by
  rw [dyckClosedDiscriminant_eq_mobiusDiscriminant]
  exact constantCoeff_mobiusDiscriminant hp 0 u v

/-- Explicit polynomial expansion of `-(mobiusC p 0 u v - mobiusB p 0 u v)` at `q = 0`. -/
theorem neg_mobiusC_sub_mobiusB_zero (p u v : R⟦X⟧) :
    -(mobiusC p 0 u v - mobiusB p 0 u v) = p ^ 2 * u * v + p ^ 2 * v ^ 2 - u * p + 1 := by
  rw [mobiusB_def, mobiusC_def]
  ring

/-- Explicit polynomial expansion of `2 * mobiusD p 0 u v` at `q = 0`. -/
theorem two_mul_mobiusD_zero (p u v : R⟦X⟧) :
    2 * mobiusD p 0 u v = 2 * p ^ 2 * (v + u) := by
  rw [mobiusD_def]
  ring

/-- Explicit 25-term polynomial discriminant $\Delta_{\mathrm{SD}}(p, u, v) \in R\llbracket X
\rrbracket$ for the $q = 1$ Möbius closed form. -/
noncomputable def skewDyckClosedDiscriminant (p u v : R⟦X⟧) : R⟦X⟧ :=
  u ^ 2 * v ^ 2 * p ^ 4 + 2 * u * v ^ 3 * p ^ 4 + v ^ 4 * p ^ 4 +
    2 * u ^ 2 * v * p ^ 4 + 6 * u * v ^ 2 * p ^ 4 + 4 * v ^ 3 * p ^ 4 -
    2 * u ^ 2 * v * p ^ 3 + u ^ 2 * p ^ 4 - 2 * u * v ^ 2 * p ^ 3 +
    6 * u * v * p ^ 4 + 6 * v ^ 2 * p ^ 4 - 2 * p ^ 3 * u ^ 2 -
    4 * u * v * p ^ 3 + 2 * u * p ^ 4 + 4 * v * p ^ 4 - 3 * u ^ 2 * p ^ 2 -
    6 * u * v * p ^ 2 - 2 * u * p ^ 3 - 2 * v ^ 2 * p ^ 2 + p ^ 4 -
    6 * p ^ 2 * u - 4 * v * p ^ 2 - 2 * p * u - 2 * p ^ 2 + 1

/-- Definitional expansion of `skewDyckClosedDiscriminant`. -/
theorem skewDyckClosedDiscriminant_def (p u v : R⟦X⟧) :
    skewDyckClosedDiscriminant p u v =
      u ^ 2 * v ^ 2 * p ^ 4 + 2 * u * v ^ 3 * p ^ 4 + v ^ 4 * p ^ 4 +
        2 * u ^ 2 * v * p ^ 4 + 6 * u * v ^ 2 * p ^ 4 + 4 * v ^ 3 * p ^ 4 -
        2 * u ^ 2 * v * p ^ 3 + u ^ 2 * p ^ 4 - 2 * u * v ^ 2 * p ^ 3 +
        6 * u * v * p ^ 4 + 6 * v ^ 2 * p ^ 4 - 2 * p ^ 3 * u ^ 2 -
        4 * u * v * p ^ 3 + 2 * u * p ^ 4 + 4 * v * p ^ 4 - 3 * u ^ 2 * p ^ 2 -
        6 * u * v * p ^ 2 - 2 * u * p ^ 3 - 2 * v ^ 2 * p ^ 2 + p ^ 4 -
        6 * p ^ 2 * u - 4 * v * p ^ 2 - 2 * p * u - 2 * p ^ 2 + 1 := by
  rfl

/-- `skewDyckClosedDiscriminant p u v` agrees identically with `mobiusDiscriminant p 1 u v`. -/
theorem skewDyckClosedDiscriminant_eq_mobiusDiscriminant (p u v : R⟦X⟧) :
    skewDyckClosedDiscriminant p u v = mobiusDiscriminant p 1 u v := by
  rw [skewDyckClosedDiscriminant_def, mobiusDiscriminant_def, mobiusA_def, mobiusB_def,
    mobiusC_def, mobiusD_def]
  ring

/-- Ring homomorphisms on coefficients commute with `skewDyckClosedDiscriminant`. -/
@[simp]
theorem map_skewDyckClosedDiscriminant {S : Type*} [CommRing S] (φ : R →+* S) (p u v : R⟦X⟧) :
    map φ (skewDyckClosedDiscriminant p u v) =
      skewDyckClosedDiscriminant (map φ p) (map φ u) (map φ v) := by
  rw [skewDyckClosedDiscriminant_eq_mobiusDiscriminant,
    skewDyckClosedDiscriminant_eq_mobiusDiscriminant, map_mobiusDiscriminant, map_one]

/-- Whenever `constantCoeff p = 0`, `skewDyckClosedDiscriminant p u v` has constant coefficient
`1`. -/
theorem constantCoeff_skewDyckClosedDiscriminant {p : R⟦X⟧} (hp : constantCoeff p = 0)
    (u v : R⟦X⟧) :
    constantCoeff (skewDyckClosedDiscriminant p u v) = 1 := by
  rw [skewDyckClosedDiscriminant_eq_mobiusDiscriminant]
  exact constantCoeff_mobiusDiscriminant hp 1 u v

/-- Explicit polynomial expansion of `-(mobiusC p 1 u v - mobiusB p 1 u v)` at `q = 1`. -/
theorem neg_mobiusC_sub_mobiusB_one (p u v : R⟦X⟧) :
    -(mobiusC p 1 u v - mobiusB p 1 u v) =
      u * v * p ^ 2 + v ^ 2 * p ^ 2 - p ^ 2 * u - p * u - p ^ 2 + 1 := by
  rw [mobiusB_def, mobiusC_def]
  ring

/-- Explicit polynomial expansion of `2 * mobiusD p 1 u v` at `q = 1`. -/
theorem two_mul_mobiusD_one (p u v : R⟦X⟧) :
    2 * mobiusD p 1 u v = 2 * p ^ 2 * (1 + v + u) := by
  rw [mobiusD_def]
  ring

/-- Converse squaring identity for the Möbius formal-square-root closed form: if `constantCoeff p =
0` and `2 * d * S = -(c - b) - posSqrt (mobiusDiscriminant p q u v)`, then
`4 * d * (d * S ^ 2 + (c - b) * S - a) = 0`. -/
theorem four_mul_mobiusD_mul_quadratic_eq_zero_of_posSqrt_eq [Invertible (2 : R)]
    {p q u v S : R⟦X⟧} (hp : constantCoeff p = 0)
    (hsqrt : 2 * mobiusD p q u v * S =
      -(mobiusC p q u v - mobiusB p q u v) - posSqrt (mobiusDiscriminant p q u v)) :
    4 * mobiusD p q u v *
        (mobiusD p q u v * S ^ 2 + (mobiusC p q u v - mobiusB p q u v) * S -
          mobiusA p q u v) = 0 := by
  have hiso : posSqrt (mobiusDiscriminant p q u v) =
      -(mobiusC p q u v - mobiusB p q u v) - 2 * mobiusD p q u v * S := by
    linear_combination hsqrt
  have hsq : (-(mobiusC p q u v - mobiusB p q u v) - 2 * mobiusD p q u v * S) ^ 2 =
      mobiusDiscriminant p q u v := by
    rw [← hiso]
    exact posSqrt_sq (constantCoeff_mobiusDiscriminant hp q u v)
  rw [mobiusDiscriminant_def] at hsq
  linear_combination hsq

end Discriminants

/-! ### Pre-anchor partial sums and constant coefficients -/

section PreAnchorSums

private lemma partialSeriesSum_sub_last_eq_zero_of_vanish {M : Type*} [AddCommGroup M]
    {A : ℕ → M} {r : ℕ} (hr : 1 ≤ r) (hzero : ∀ k, 1 ≤ k → k < r → A k = 0) :
    partialSeriesSum A r - A r = A 0 := by
  rw [partialSeriesSum_sub_last]
  refine Finset.sum_eq_single 0 (fun k hk hk0 ↦ ?_)
    (fun h0 ↦ absurd (Finset.mem_range.mpr hr) h0)
  exact hzero k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk)

variable (R : Type*) [CommRing R]

/-- For every pattern `π`, subtracting the `max (patternAmplitude π) 1` fiber from its partial sum
recovers `dyckConstrainedFiberSeries R π 0`. -/
@[simp]
theorem partialSeriesSum_dyckConstrainedFiberSeries_max_sub (π : List SkewMotzkinStep) :
    partialSeriesSum (dyckConstrainedFiberSeries R π) (max (patternAmplitude π) 1) -
        dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) =
      dyckConstrainedFiberSeries R π 0 :=
  partialSeriesSum_sub_last_eq_zero_of_vanish (le_max_right _ 1) fun _ hk1 hkr ↦
    dyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude R hk1 (by omega)

/-- When `1 ≤ patternAmplitude π`, subtracting the `patternAmplitude π` fiber from its partial sum
recovers `dyckConstrainedFiberSeries R π 0`. -/
theorem partialSeriesSum_dyckConstrainedFiberSeries_sub_of_one_le {π : List SkewMotzkinStep}
    (hr : 1 ≤ patternAmplitude π) :
    partialSeriesSum (dyckConstrainedFiberSeries R π) (patternAmplitude π) -
        dyckConstrainedFiberSeries R π (patternAmplitude π) =
      dyckConstrainedFiberSeries R π 0 := by
  simpa [max_eq_left hr] using partialSeriesSum_dyckConstrainedFiberSeries_max_sub R π

/-- For every pattern `π`, subtracting the `max (patternAmplitude π) 1` fiber from its partial sum
recovers `motzkinConstrainedFiberSeries R π 0`. -/
@[simp]
theorem partialSeriesSum_motzkinConstrainedFiberSeries_max_sub (π : List SkewMotzkinStep) :
    partialSeriesSum (motzkinConstrainedFiberSeries R π) (max (patternAmplitude π) 1) -
        motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1) =
      motzkinConstrainedFiberSeries R π 0 :=
  partialSeriesSum_sub_last_eq_zero_of_vanish (le_max_right _ 1) fun _ hk1 hkr ↦
    motzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude R hk1 (by omega)

/-- When `1 ≤ patternAmplitude π`, subtracting the `patternAmplitude π` fiber from its partial sum
recovers `motzkinConstrainedFiberSeries R π 0`. -/
theorem partialSeriesSum_motzkinConstrainedFiberSeries_sub_of_one_le {π : List SkewMotzkinStep}
    (hr : 1 ≤ patternAmplitude π) :
    partialSeriesSum (motzkinConstrainedFiberSeries R π) (patternAmplitude π) -
        motzkinConstrainedFiberSeries R π (patternAmplitude π) =
      motzkinConstrainedFiberSeries R π 0 := by
  simpa [max_eq_left hr] using partialSeriesSum_motzkinConstrainedFiberSeries_max_sub R π

/-- For every pattern `π`, subtracting the `max (patternAmplitude π) 1` fiber from its partial sum
recovers `skewDyckConstrainedFiberSeries R π 0`. -/
@[simp]
theorem partialSeriesSum_skewDyckConstrainedFiberSeries_max_sub (π : List SkewMotzkinStep) :
    partialSeriesSum (skewDyckConstrainedFiberSeries R π) (max (patternAmplitude π) 1) -
        skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) =
      skewDyckConstrainedFiberSeries R π 0 :=
  partialSeriesSum_sub_last_eq_zero_of_vanish (le_max_right _ 1) fun _ hk1 hkr ↦
    skewDyckConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude R hk1 (by omega)

/-- When `1 ≤ patternAmplitude π`, subtracting the `patternAmplitude π` fiber from its partial sum
recovers `skewDyckConstrainedFiberSeries R π 0`. -/
theorem partialSeriesSum_skewDyckConstrainedFiberSeries_sub_of_one_le {π : List SkewMotzkinStep}
    (hr : 1 ≤ patternAmplitude π) :
    partialSeriesSum (skewDyckConstrainedFiberSeries R π) (patternAmplitude π) -
        skewDyckConstrainedFiberSeries R π (patternAmplitude π) =
      skewDyckConstrainedFiberSeries R π 0 := by
  simpa [max_eq_left hr] using partialSeriesSum_skewDyckConstrainedFiberSeries_max_sub R π

/-- For every pattern `π`, subtracting the `max (patternAmplitude π) 1` fiber from its partial sum
recovers `skewMotzkinConstrainedFiberSeries R π 0`. -/
@[simp]
theorem partialSeriesSum_skewMotzkinConstrainedFiberSeries_max_sub (π : List SkewMotzkinStep) :
    partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) (max (patternAmplitude π) 1) -
        skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1) =
      skewMotzkinConstrainedFiberSeries R π 0 :=
  partialSeriesSum_sub_last_eq_zero_of_vanish (le_max_right _ 1) fun _ hk1 hkr ↦
    skewMotzkinConstrainedFiberSeries_eq_zero_of_lt_patternAmplitude R hk1 (by omega)

/-- When `1 ≤ patternAmplitude π`, subtracting the `patternAmplitude π` fiber from its partial sum
recovers `skewMotzkinConstrainedFiberSeries R π 0`. -/
theorem partialSeriesSum_skewMotzkinConstrainedFiberSeries_sub_of_one_le {π : List SkewMotzkinStep}
    (hr : 1 ≤ patternAmplitude π) :
    partialSeriesSum (skewMotzkinConstrainedFiberSeries R π) (patternAmplitude π) -
        skewMotzkinConstrainedFiberSeries R π (patternAmplitude π) =
      skewMotzkinConstrainedFiberSeries R π 0 := by
  simpa [max_eq_left hr] using partialSeriesSum_skewMotzkinConstrainedFiberSeries_max_sub R π

private lemma toFinset_dyckConstrainedPath_zero (π : List SkewMotzkinStep) :
    (finite_dyckConstrainedPath π 0).toFinset =
      {⟨0, SkewMotzkinPath.isDyck_zero, isPatternHeightConstrained_zero π⟩} := by
  ext P
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
  constructor
  · intro hsemi
    ext1
    have hlen : P.1.length = 0 := by
      rw [← P.2.1.isSkewDyck.two_mul_semilength_eq_length, hsemi]
    exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
  · rintro rfl
    exact SkewMotzkinPath.semilength_zero

private lemma toFinset_motzkinConstrainedPath_zero (π : List SkewMotzkinStep) :
    (finite_motzkinConstrainedPath π 0).toFinset =
      {⟨0, SkewMotzkinPath.isMotzkin_zero, isPatternHeightConstrained_zero π⟩} := by
  ext P
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
  exact ⟨fun hlen ↦ Subtype.ext ((SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen),
    fun h ↦ h ▸ SkewMotzkinPath.length_zero⟩

private lemma toFinset_skewDyckConstrainedPath_zero (π : List SkewMotzkinStep) :
    (finite_skewDyckConstrainedPath π 0).toFinset =
      {⟨0, SkewMotzkinPath.isSkewDyck_zero, isPatternHeightConstrained_zero π⟩} := by
  ext P
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
  constructor
  · intro hsemi
    ext1
    have hlen : P.1.length = 0 := by
      rw [← P.2.1.two_mul_semilength_eq_length, hsemi]
    exact (SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen
  · rintro rfl
    exact SkewMotzkinPath.semilength_zero

private lemma toFinset_skewMotzkinConstrainedPath_zero (π : List SkewMotzkinStep) :
    (finite_skewMotzkinConstrainedPath π 0).toFinset =
      {⟨0, isPatternHeightConstrained_zero π⟩} := by
  ext P
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
  exact ⟨fun hlen ↦ Subtype.ext ((SkewMotzkinPath.length_eq_zero_iff P.1).mp hlen),
    fun h ↦ h ▸ SkewMotzkinPath.length_zero⟩

/-- The constant coefficient of `dyckConstrainedSeries R π` is `1`. -/
@[simp]
theorem constantCoeff_dyckConstrainedSeries {S : Type*} [Semiring S] (π : List SkewMotzkinStep) :
    constantCoeff (dyckConstrainedSeries S π) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dyckConstrainedSeries,
    toFinset_dyckConstrainedPath_zero]
  simp

/-- The constant coefficient of `dyckConstrainedFiberSeries R π k` is `1` if `k = 0` and `0`
otherwise. -/
@[simp]
theorem constantCoeff_dyckConstrainedFiberSeries {S : Type*} [Semiring S]
    (π : List SkewMotzkinStep) (k : ℕ) :
    constantCoeff (dyckConstrainedFiberSeries S π k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dyckConstrainedFiberSeries,
    toFinset_dyckConstrainedPath_zero, Finset.filter_singleton]
  cases k <;> simp [SkewMotzkinPath.patternHeight_zero]

/-- The constant coefficient of `motzkinConstrainedSeries R π` is `1`. -/
@[simp]
theorem constantCoeff_motzkinConstrainedSeries {S : Type*} [Semiring S]
    (π : List SkewMotzkinStep) :
    constantCoeff (motzkinConstrainedSeries S π) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motzkinConstrainedSeries,
    toFinset_motzkinConstrainedPath_zero]
  simp

/-- The constant coefficient of `motzkinConstrainedFiberSeries R π k` is `1` if `k = 0` and `0`
otherwise. -/
@[simp]
theorem constantCoeff_motzkinConstrainedFiberSeries {S : Type*} [Semiring S]
    (π : List SkewMotzkinStep) (k : ℕ) :
    constantCoeff (motzkinConstrainedFiberSeries S π k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motzkinConstrainedFiberSeries,
    toFinset_motzkinConstrainedPath_zero, Finset.filter_singleton]
  cases k <;> simp [SkewMotzkinPath.patternHeight_zero]

/-- The constant coefficient of `skewDyckConstrainedSeries R π` is `1`. -/
@[simp]
theorem constantCoeff_skewDyckConstrainedSeries {S : Type*} [Semiring S]
    (π : List SkewMotzkinStep) :
    constantCoeff (skewDyckConstrainedSeries S π) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewDyckConstrainedSeries,
    toFinset_skewDyckConstrainedPath_zero]
  simp

/-- The constant coefficient of `skewDyckConstrainedFiberSeries R π k` is `1` if `k = 0` and `0`
otherwise. -/
@[simp]
theorem constantCoeff_skewDyckConstrainedFiberSeries {S : Type*} [Semiring S]
    (π : List SkewMotzkinStep) (k : ℕ) :
    constantCoeff (skewDyckConstrainedFiberSeries S π k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewDyckConstrainedFiberSeries,
    toFinset_skewDyckConstrainedPath_zero, Finset.filter_singleton]
  cases k <;> simp [SkewMotzkinPath.patternHeight_zero]

/-- The constant coefficient of `skewMotzkinConstrainedSeries R π` is `1`. -/
@[simp]
theorem constantCoeff_skewMotzkinConstrainedSeries {S : Type*} [Semiring S]
    (π : List SkewMotzkinStep) :
    constantCoeff (skewMotzkinConstrainedSeries S π) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewMotzkinConstrainedSeries,
    toFinset_skewMotzkinConstrainedPath_zero]
  simp

/-- The constant coefficient of `skewMotzkinConstrainedFiberSeries R π k` is `1` if `k = 0` and `0`
otherwise. -/
@[simp]
theorem constantCoeff_skewMotzkinConstrainedFiberSeries {S : Type*} [Semiring S]
    (π : List SkewMotzkinStep) (k : ℕ) :
    constantCoeff (skewMotzkinConstrainedFiberSeries S π k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewMotzkinConstrainedFiberSeries,
    toFinset_skewMotzkinConstrainedPath_zero, Finset.filter_singleton]
  cases k <;> simp [SkewMotzkinPath.patternHeight_zero]

end PreAnchorSums

/-! ### Dyck and Motzkin closed-form generating series -/

section DyckAndMotzkinClosedForms

/-- General-anchor quadratic functional equation for `dyckConstrainedSeries R π` over any
commutative ring `R`, valid for every pattern `π` at anchor `r = max (patternAmplitude π) 1`. -/
theorem dyckConstrainedSeries_quadratic (R : Type*) [CommRing R] (π : List SkewMotzkinStep) :
    X ^ 2 *
        (dyckConstrainedFiberSeries R π 0 +
          dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1)) *
        dyckConstrainedSeries R π ^ 2 -
      (X ^ 2 * dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) *
          dyckConstrainedFiberSeries R π 0 +
        X ^ 2 * dyckConstrainedFiberSeries R π 0 ^ 2 -
        dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) * X + 1) *
        dyckConstrainedSeries R π +
      (dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) +
        dyckConstrainedFiberSeries R π 0) = 0 := by
  have hquad := mobius_quadratic_eq_zero (S := dyckConstrainedSeries R π) constantCoeff_X
    (isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries R π)
    (exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R π)
  rw [partialSeriesSum_dyckConstrainedFiberSeries_max_sub, mobiusA_def, mobiusB_def, mobiusC_def,
    mobiusD_def] at hquad
  linear_combination hquad

/-- Quadratic functional equation for `dyckConstrainedSeries R π` when `1 ≤ patternAmplitude π`,
in terms of `u = dyckConstrainedFiberSeries R π (patternAmplitude π)` and
`v = dyckConstrainedFiberSeries R π 0`. -/
theorem dyckConstrainedSeries_quadratic_of_one_le (R : Type*) [CommRing R]
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    X ^ 2 *
        (dyckConstrainedFiberSeries R π 0 +
          dyckConstrainedFiberSeries R π (patternAmplitude π)) *
        dyckConstrainedSeries R π ^ 2 -
      (X ^ 2 * dyckConstrainedFiberSeries R π (patternAmplitude π) *
          dyckConstrainedFiberSeries R π 0 +
        X ^ 2 * dyckConstrainedFiberSeries R π 0 ^ 2 -
        dyckConstrainedFiberSeries R π (patternAmplitude π) * X + 1) *
        dyckConstrainedSeries R π +
      (dyckConstrainedFiberSeries R π (patternAmplitude π) +
        dyckConstrainedFiberSeries R π 0) = 0 := by
  simpa [max_eq_left hr] using dyckConstrainedSeries_quadratic R π

/-- General-anchor formal-square-root closed form for `dyckConstrainedSeries R π` over any
commutative ring `R` in which `2` is invertible, valid for every pattern `π`. -/
theorem two_mul_X_sq_mul_dyckConstrainedSeries_eq (R : Type*) [CommRing R] [Invertible (2 : R)]
    (π : List SkewMotzkinStep) :
    2 * X ^ 2 *
        (dyckConstrainedFiberSeries R π 0 +
          dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1)) *
        dyckConstrainedSeries R π =
      X ^ 2 * dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) *
          dyckConstrainedFiberSeries R π 0 +
        X ^ 2 * dyckConstrainedFiberSeries R π 0 ^ 2 -
        dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) * X + 1 -
        posSqrt
          (dyckClosedDiscriminant X
            (dyckConstrainedFiberSeries R π (max (patternAmplitude π) 1))
            (dyckConstrainedFiberSeries R π 0)) := by
  have hrad := two_mul_mobiusD_mul_eq_sub_posSqrt (S := dyckConstrainedSeries R π) constantCoeff_X
    (isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries R π)
    (exists_coeff_partialSeriesSum_dyckConstrainedFiberSeries_eq R π)
  rw [partialSeriesSum_dyckConstrainedFiberSeries_max_sub, two_mul_mobiusD_zero,
    neg_mobiusC_sub_mobiusB_zero, ← dyckClosedDiscriminant_eq_mobiusDiscriminant] at hrad
  exact hrad

/-- Closed-form generating-series identity for constrained Dyck paths when
`1 ≤ patternAmplitude π`:
$$2 X^2 (v + u) A(X) = X^2 u v + X^2 v^2 - u X + 1 -
  \mathrm{posSqrt}(\Delta_{\mathrm{D}}(X, u, v))$$
with $u = A_{r_\pi}(X)$ and $v = A_0(X)$. -/
theorem two_mul_X_sq_mul_dyckConstrainedSeries_eq_of_one_le (R : Type*) [CommRing R]
    [Invertible (2 : R)] {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    2 * X ^ 2 *
        (dyckConstrainedFiberSeries R π 0 +
          dyckConstrainedFiberSeries R π (patternAmplitude π)) *
        dyckConstrainedSeries R π =
      X ^ 2 * dyckConstrainedFiberSeries R π (patternAmplitude π) *
          dyckConstrainedFiberSeries R π 0 +
        X ^ 2 * dyckConstrainedFiberSeries R π 0 ^ 2 -
        dyckConstrainedFiberSeries R π (patternAmplitude π) * X + 1 -
        posSqrt
          (dyckClosedDiscriminant X
            (dyckConstrainedFiberSeries R π (patternAmplitude π))
            (dyckConstrainedFiberSeries R π 0)) := by
  simpa [max_eq_left hr] using two_mul_X_sq_mul_dyckConstrainedSeries_eq R π

/-- Closed-form generating-series identity for constrained Dyck paths with respect to any nonempty
`flat`-free pattern `π`. -/
theorem two_mul_X_sq_mul_dyckConstrainedSeries_eq_of_flat_free (R : Type*) [CommRing R]
    [Invertible (2 : R)] {π : List SkewMotzkinStep} (hπ : π ≠ [])
    (hflat : ∀ s ∈ π, s ≠ .flat) :
    2 * X ^ 2 *
        (dyckConstrainedFiberSeries R π 0 +
          dyckConstrainedFiberSeries R π (patternAmplitude π)) *
        dyckConstrainedSeries R π =
      X ^ 2 * dyckConstrainedFiberSeries R π (patternAmplitude π) *
          dyckConstrainedFiberSeries R π 0 +
        X ^ 2 * dyckConstrainedFiberSeries R π 0 ^ 2 -
        dyckConstrainedFiberSeries R π (patternAmplitude π) * X + 1 -
        posSqrt
          (dyckClosedDiscriminant X
            (dyckConstrainedFiberSeries R π (patternAmplitude π))
            (dyckConstrainedFiberSeries R π 0)) :=
  two_mul_X_sq_mul_dyckConstrainedSeries_eq_of_one_le R
    (one_le_patternAmplitude_of_forall_ne_flat hπ hflat)

/-- In `R⟦X⟧`, the factor `dyckConstrainedFiberSeries R π 0 + dyckConstrainedFiberSeries R π r` is
a unit whenever `1 ≤ r`. -/
theorem isUnit_dyckConstrainedFiberSeries_zero_add {R : Type*} [CommRing R]
    (π : List SkewMotzkinStep) {r : ℕ} (hr : 1 ≤ r) :
    IsUnit (dyckConstrainedFiberSeries R π 0 + dyckConstrainedFiberSeries R π r) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hr0 : r ≠ 0 := by omega
  simp [hr0]

private lemma constantCoeff_X_sq {R : Type*} [Semiring R] :
    constantCoeff (X ^ 2 : R⟦X⟧) = 0 := by
  simp

/-- General-anchor quadratic functional equation for `motzkinConstrainedSeries R π` over any
commutative ring `R`, valid for every pattern `π` at anchor `r = max (patternAmplitude π) 1`. -/
theorem motzkinConstrainedSeries_quadratic (R : Type*) [CommRing R] (π : List SkewMotzkinStep) :
    X ^ 4 *
        (motzkinConstrainedFiberSeries R π 0 +
          motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1)) *
        motzkinConstrainedSeries R π ^ 2 -
      (X ^ 4 * motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1) *
          motzkinConstrainedFiberSeries R π 0 +
        X ^ 4 * motzkinConstrainedFiberSeries R π 0 ^ 2 -
        motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1) * X ^ 2 + 1) *
        motzkinConstrainedSeries R π +
      (motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1) +
        motzkinConstrainedFiberSeries R π 0) = 0 := by
  have hquad := mobius_quadratic_eq_zero (S := motzkinConstrainedSeries R π) constantCoeff_X_sq
    (isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries R π)
    (exists_coeff_partialSeriesSum_motzkinConstrainedFiberSeries_eq R π)
  rw [partialSeriesSum_motzkinConstrainedFiberSeries_max_sub, mobiusA_def, mobiusB_def,
    mobiusC_def, mobiusD_def] at hquad
  linear_combination hquad

/-- Quadratic functional equation for `motzkinConstrainedSeries R π` when
`1 ≤ patternAmplitude π`, obtained by substituting `p = X ^ 2` while keeping `u = A_{r_π}(X)` and
`v = A_0(X)` in `X`. -/
theorem motzkinConstrainedSeries_quadratic_of_one_le (R : Type*) [CommRing R]
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    X ^ 4 *
        (motzkinConstrainedFiberSeries R π 0 +
          motzkinConstrainedFiberSeries R π (patternAmplitude π)) *
        motzkinConstrainedSeries R π ^ 2 -
      (X ^ 4 * motzkinConstrainedFiberSeries R π (patternAmplitude π) *
          motzkinConstrainedFiberSeries R π 0 +
        X ^ 4 * motzkinConstrainedFiberSeries R π 0 ^ 2 -
        motzkinConstrainedFiberSeries R π (patternAmplitude π) * X ^ 2 + 1) *
        motzkinConstrainedSeries R π +
      (motzkinConstrainedFiberSeries R π (patternAmplitude π) +
        motzkinConstrainedFiberSeries R π 0) = 0 := by
  simpa [max_eq_left hr] using motzkinConstrainedSeries_quadratic R π

/-- General-anchor formal-square-root closed form for `motzkinConstrainedSeries R π` over any
commutative ring `R` in which `2` is invertible, valid for every pattern `π` (including
amplitude-`0` patterns such as `π = [.flat]` where `u = A_1` and `v = A_0`). -/
theorem two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq (R : Type*) [CommRing R]
    [Invertible (2 : R)] (π : List SkewMotzkinStep) :
    2 * X ^ 4 *
        (motzkinConstrainedFiberSeries R π 0 +
          motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1)) *
        motzkinConstrainedSeries R π =
      X ^ 4 * motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1) *
          motzkinConstrainedFiberSeries R π 0 +
        X ^ 4 * motzkinConstrainedFiberSeries R π 0 ^ 2 -
        motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1) * X ^ 2 + 1 -
        posSqrt
          (dyckClosedDiscriminant (X ^ 2)
            (motzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
            (motzkinConstrainedFiberSeries R π 0)) := by
  have hrad := two_mul_mobiusD_mul_eq_sub_posSqrt (S := motzkinConstrainedSeries R π)
    constantCoeff_X_sq
    (isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries R π)
    (exists_coeff_partialSeriesSum_motzkinConstrainedFiberSeries_eq R π)
  rw [partialSeriesSum_motzkinConstrainedFiberSeries_max_sub, two_mul_mobiusD_zero,
    neg_mobiusC_sub_mobiusB_zero, ← dyckClosedDiscriminant_eq_mobiusDiscriminant] at hrad
  linear_combination hrad

/-- Closed-form generating-series identity for constrained Motzkin paths when
`1 ≤ patternAmplitude π`, matching the Dyck closed form evaluated at `p = X ^ 2` with `u = A_{r_π}`
and `v = A_0` un-substituted:
$$2 X^4 (v + u) A(X) = X^4 u v + X^4 v^2 - u X^2 + 1 -
  \mathrm{posSqrt}(\Delta_{\mathrm{D}}(X^2, u, v)).$$ -/
theorem two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq_of_one_le (R : Type*) [CommRing R]
    [Invertible (2 : R)] {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    2 * X ^ 4 *
        (motzkinConstrainedFiberSeries R π 0 +
          motzkinConstrainedFiberSeries R π (patternAmplitude π)) *
        motzkinConstrainedSeries R π =
      X ^ 4 * motzkinConstrainedFiberSeries R π (patternAmplitude π) *
          motzkinConstrainedFiberSeries R π 0 +
        X ^ 4 * motzkinConstrainedFiberSeries R π 0 ^ 2 -
        motzkinConstrainedFiberSeries R π (patternAmplitude π) * X ^ 2 + 1 -
        posSqrt
          (dyckClosedDiscriminant (X ^ 2)
            (motzkinConstrainedFiberSeries R π (patternAmplitude π))
            (motzkinConstrainedFiberSeries R π 0)) := by
  simpa [max_eq_left hr] using two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq R π

end DyckAndMotzkinClosedForms

/-! ### Skew Dyck closed-form generating series and `r_π = 0` counterexamples -/

section SkewDyckClosedForms

/-- General-anchor quadratic functional equation for `skewDyckConstrainedSeries R π` over any
commutative ring `R`, valid for every pattern `π` at anchor `r = max (patternAmplitude π) 1`. -/
theorem skewDyckConstrainedSeries_quadratic (R : Type*) [CommRing R] (π : List SkewMotzkinStep) :
    X ^ 2 *
        (1 + skewDyckConstrainedFiberSeries R π 0 +
          skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1)) *
        skewDyckConstrainedSeries R π ^ 2 -
      (skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) *
          skewDyckConstrainedFiberSeries R π 0 * X ^ 2 +
        skewDyckConstrainedFiberSeries R π 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) -
        X * skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) - X ^ 2 + 1) *
        skewDyckConstrainedSeries R π -
      (X ^ 2 * skewDyckConstrainedFiberSeries R π 0 *
          (1 + skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) +
            skewDyckConstrainedFiberSeries R π 0) -
        X * skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) -
        skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) -
        skewDyckConstrainedFiberSeries R π 0) = 0 := by
  have hquad := mobius_quadratic_eq_zero (S := skewDyckConstrainedSeries R π) constantCoeff_X
    (isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_general R π)
    (exists_coeff_partialSeriesSum_skewDyckConstrainedFiberSeries_eq R π)
  rw [partialSeriesSum_skewDyckConstrainedFiberSeries_max_sub, mobiusA_def, mobiusB_def,
    mobiusC_def, mobiusD_def] at hquad
  linear_combination hquad

/-- Quadratic functional equation for `skewDyckConstrainedSeries R π` when
`1 ≤ patternAmplitude π`. -/
theorem skewDyckConstrainedSeries_quadratic_of_one_le (R : Type*) [CommRing R]
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    X ^ 2 *
        (1 + skewDyckConstrainedFiberSeries R π 0 +
          skewDyckConstrainedFiberSeries R π (patternAmplitude π)) *
        skewDyckConstrainedSeries R π ^ 2 -
      (skewDyckConstrainedFiberSeries R π (patternAmplitude π) *
          skewDyckConstrainedFiberSeries R π 0 * X ^ 2 +
        skewDyckConstrainedFiberSeries R π 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        X * skewDyckConstrainedFiberSeries R π (patternAmplitude π) - X ^ 2 + 1) *
        skewDyckConstrainedSeries R π -
      (X ^ 2 * skewDyckConstrainedFiberSeries R π 0 *
          (1 + skewDyckConstrainedFiberSeries R π (patternAmplitude π) +
            skewDyckConstrainedFiberSeries R π 0) -
        X * skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        skewDyckConstrainedFiberSeries R π 0) = 0 := by
  simpa [max_eq_left hr] using skewDyckConstrainedSeries_quadratic R π

/-- Quadratic functional equation for `skewDyckConstrainedSeries R π` for any nonempty `flat`-free
pattern `π`. -/
theorem skewDyckConstrainedSeries_quadratic_of_flat_free (R : Type*) [CommRing R]
    {π : List SkewMotzkinStep} (hπ : π ≠ []) (hflat : ∀ s ∈ π, s ≠ .flat) :
    X ^ 2 *
        (1 + skewDyckConstrainedFiberSeries R π 0 +
          skewDyckConstrainedFiberSeries R π (patternAmplitude π)) *
        skewDyckConstrainedSeries R π ^ 2 -
      (skewDyckConstrainedFiberSeries R π (patternAmplitude π) *
          skewDyckConstrainedFiberSeries R π 0 * X ^ 2 +
        skewDyckConstrainedFiberSeries R π 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        X * skewDyckConstrainedFiberSeries R π (patternAmplitude π) - X ^ 2 + 1) *
        skewDyckConstrainedSeries R π -
      (X ^ 2 * skewDyckConstrainedFiberSeries R π 0 *
          (1 + skewDyckConstrainedFiberSeries R π (patternAmplitude π) +
            skewDyckConstrainedFiberSeries R π 0) -
        X * skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        skewDyckConstrainedFiberSeries R π 0) = 0 :=
  skewDyckConstrainedSeries_quadratic_of_one_le R
    (one_le_patternAmplitude_of_forall_ne_flat hπ hflat)

/-- General-anchor formal-square-root closed form for `skewDyckConstrainedSeries R π` over any
commutative ring `R` in which `2` is invertible, valid for every pattern `π`. -/
theorem two_mul_X_sq_mul_skewDyckConstrainedSeries_eq (R : Type*) [CommRing R]
    [Invertible (2 : R)] (π : List SkewMotzkinStep) :
    2 * X ^ 2 *
        (1 + skewDyckConstrainedFiberSeries R π 0 +
          skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1)) *
        skewDyckConstrainedSeries R π =
      skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) *
          skewDyckConstrainedFiberSeries R π 0 * X ^ 2 +
        skewDyckConstrainedFiberSeries R π 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) -
        X * skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1) - X ^ 2 + 1 -
        posSqrt
          (skewDyckClosedDiscriminant X
            (skewDyckConstrainedFiberSeries R π (max (patternAmplitude π) 1))
            (skewDyckConstrainedFiberSeries R π 0)) := by
  have hrad := two_mul_mobiusD_mul_eq_sub_posSqrt (S := skewDyckConstrainedSeries R π)
    constantCoeff_X
    (isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries_general R π)
    (exists_coeff_partialSeriesSum_skewDyckConstrainedFiberSeries_eq R π)
  rw [partialSeriesSum_skewDyckConstrainedFiberSeries_max_sub, two_mul_mobiusD_one,
    neg_mobiusC_sub_mobiusB_one, ← skewDyckClosedDiscriminant_eq_mobiusDiscriminant] at hrad
  exact hrad

/-- Closed-form generating-series identity for constrained skew Dyck paths when
`1 ≤ patternAmplitude π`:
$$2 X^2 (1 + v + u) A(X) = u v X^2 + v^2 X^2 - X^2 u - X u - X^2 + 1 -
  \mathrm{posSqrt}(\Delta_{\mathrm{SD}}(X, u, v))$$
with $u = A_{r_\pi}(X)$ and $v = A_0(X)$. -/
theorem two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_one_le (R : Type*) [CommRing R]
    [Invertible (2 : R)] {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    2 * X ^ 2 *
        (1 + skewDyckConstrainedFiberSeries R π 0 +
          skewDyckConstrainedFiberSeries R π (patternAmplitude π)) *
        skewDyckConstrainedSeries R π =
      skewDyckConstrainedFiberSeries R π (patternAmplitude π) *
          skewDyckConstrainedFiberSeries R π 0 * X ^ 2 +
        skewDyckConstrainedFiberSeries R π 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        X * skewDyckConstrainedFiberSeries R π (patternAmplitude π) - X ^ 2 + 1 -
        posSqrt
          (skewDyckClosedDiscriminant X
            (skewDyckConstrainedFiberSeries R π (patternAmplitude π))
            (skewDyckConstrainedFiberSeries R π 0)) := by
  simpa [max_eq_left hr] using two_mul_X_sq_mul_skewDyckConstrainedSeries_eq R π

/-- Closed-form generating-series identity for constrained skew Dyck paths with respect to any
nonempty `flat`-free pattern `π` (covering all nonempty patterns over `{U, D, L}`). -/
theorem two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_flat_free (R : Type*) [CommRing R]
    [Invertible (2 : R)] {π : List SkewMotzkinStep} (hπ : π ≠ [])
    (hflat : ∀ s ∈ π, s ≠ .flat) :
    2 * X ^ 2 *
        (1 + skewDyckConstrainedFiberSeries R π 0 +
          skewDyckConstrainedFiberSeries R π (patternAmplitude π)) *
        skewDyckConstrainedSeries R π =
      skewDyckConstrainedFiberSeries R π (patternAmplitude π) *
          skewDyckConstrainedFiberSeries R π 0 * X ^ 2 +
        skewDyckConstrainedFiberSeries R π 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries R π (patternAmplitude π) -
        X * skewDyckConstrainedFiberSeries R π (patternAmplitude π) - X ^ 2 + 1 -
        posSqrt
          (skewDyckClosedDiscriminant X
            (skewDyckConstrainedFiberSeries R π (patternAmplitude π))
            (skewDyckConstrainedFiberSeries R π 0)) :=
  two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_one_le R
    (one_le_patternAmplitude_of_forall_ne_flat hπ hflat)

private lemma not_infix_of_amplitude_zero_of_isSkewDyck {π : List SkewMotzkinStep}
    (hπ : π ≠ []) (hr : patternAmplitude π = 0) {P : SkewMotzkinPath} (hP : P.IsSkewDyck) :
    ¬ π <:+: P.toList := by
  have hflat : ∀ s ∈ π, s = .flat := (patternAmplitude_eq_zero_iff π).mp hr
  cases π with
  | nil => exact absurd rfl hπ
  | cons s₀ tail =>
    rintro ⟨u, v, heq⟩
    have hs₀ : s₀ = .flat := hflat s₀ List.mem_cons_self
    have hmem : SkewMotzkinStep.flat ∈ P.toList := by
      rw [← heq]
      simp [hs₀]
    exact hP .flat hmem rfl

/-- For any nonempty pattern `π` of amplitude `0`, every positive-height fiber of
`skewDyckConstrainedFiberSeries R π` vanishes because skew Dyck paths contain no `.flat` steps. -/
theorem skewDyckConstrainedFiberSeries_eq_zero_of_amplitude_zero (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hπ : π ≠ []) (hr : patternAmplitude π = 0) {k : ℕ}
    (hk : 1 ≤ k) :
    skewDyckConstrainedFiberSeries R π k = 0 := by
  ext n
  rw [coeff_skewDyckConstrainedFiberSeries, map_zero]
  have hempty : ((finite_skewDyckConstrainedPath π n).toFinset).filter
      (fun P ↦ P.1.patternHeight π = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro P _ hPk
    have h0 := SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
      (not_infix_of_amplitude_zero_of_isSkewDyck hπ hr P.2.1)
    omega
  simp [hempty]

/-- For any nonempty pattern `π` of amplitude `0`, `skewDyckConstrainedSeries R π` coincides with
`skewDyckConstrainedFiberSeries R π 0`. -/
theorem skewDyckConstrainedSeries_eq_fiber_zero_of_amplitude_zero (R : Type*) [Semiring R]
    {π : List SkewMotzkinStep} (hπ : π ≠ []) (hr : patternAmplitude π = 0) :
    skewDyckConstrainedSeries R π = skewDyckConstrainedFiberSeries R π 0 := by
  ext n
  rw [coeff_skewDyckConstrainedSeries, coeff_skewDyckConstrainedFiberSeries]
  congr 2
  symm
  rw [Finset.filter_eq_self]
  intro P _
  exact SkewMotzkinPath.patternHeight_eq_zero_of_not_infix
    (not_infix_of_amplitude_zero_of_isSkewDyck hπ hr P.2.1)

/-- At semilength `1`, there is a unique constrained skew Dyck path for `π = [.flat]` (namely
`U D`), so `coeff 1 (skewDyckConstrainedSeries R [.flat]) = 1`. -/
theorem coeff_one_skewDyckConstrainedSeries_flat (R : Type*) [Semiring R] :
    coeff 1 (skewDyckConstrainedSeries R [.flat]) = 1 := by
  rw [coeff_skewDyckConstrainedSeries]
  have hcard : (finite_skewDyckConstrainedPath [.flat] 1).toFinset.card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨⟨SkewMotzkinPath.archUD 0 0,
      (SkewMotzkinPath.isSkewDyck_archUD 0 0).mpr
        ⟨SkewMotzkinPath.isSkewDyck_zero, SkewMotzkinPath.isSkewDyck_zero⟩,
      (isPatternHeightConstrained_archUD [.flat] 0 0).mpr
        ⟨by simp [SkewMotzkinPath.patternHeight_zero],
          isPatternHeightConstrained_zero [.flat], isPatternHeightConstrained_zero [.flat]⟩⟩, ?_⟩
    ext P
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    constructor
    · intro hsemi
      rcases (SkewMotzkinPath.isSkewDyck_iff_firstReturn P.1).mp P.2.1 with
        h0 | ⟨α, β, hαd, hβd, hPeq⟩ | ⟨α, hαne, hαd, hPeq⟩
      · rw [h0, SkewMotzkinPath.semilength_zero] at hsemi
        omega
      · rw [hPeq, SkewMotzkinPath.semilength_archUD] at hsemi
        have hα0 : α = 0 := (SkewMotzkinPath.length_eq_zero_iff α).mp
          (by rw [← hαd.two_mul_semilength_eq_length]; omega)
        have hβ0 : β = 0 := (SkewMotzkinPath.length_eq_zero_iff β).mp
          (by rw [← hβd.two_mul_semilength_eq_length]; omega)
        subst hα0; subst hβ0
        exact Subtype.ext hPeq
      · rw [hPeq, SkewMotzkinPath.semilength_archUL] at hsemi
        have hα0 : α = 0 := (SkewMotzkinPath.length_eq_zero_iff α).mp
          (by rw [← hαd.two_mul_semilength_eq_length]; omega)
        exact absurd hα0 hαne
    · rintro rfl
      simp [SkewMotzkinPath.semilength_archUD, SkewMotzkinPath.semilength_zero]
  simp [hcard]

/-- Explicit `r_π = 0, k = 1` counterexample for skew Dyck paths with `π = [.flat]`: at `k = 1`,
`coeff 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 1) = 0`, whereas
`coeff 1 (X * skewDyckConstrainedFiberSeries ℤ [.flat] 0 *
  (1 + partialSeriesSum (skewDyckConstrainedFiberSeries ℤ [.flat]) 1)) = 2`. -/
theorem not_isAnchoredMobiusRecurrence_zero_skewDyck_flat :
    ¬ IsAnchoredMobiusRecurrence 0 X 1 (skewDyckConstrainedFiberSeries ℤ [.flat]) := by
  intro hrec
  have h1 := congrArg (coeff 1) (hrec 1 (le_refl 1))
  have hlhs : coeff 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 1) = 0 := by
    rw [skewDyckConstrainedFiberSeries_eq_zero_of_amplitude_zero ℤ (by decide) rfl (le_refl 1),
      map_zero]
  have hrhs : coeff 1 (X * skewDyckConstrainedFiberSeries ℤ [.flat] 0 *
      (1 + partialSeriesSum (skewDyckConstrainedFiberSeries ℤ [.flat]) 1)) = 2 := by
    have hsum1 : partialSeriesSum (skewDyckConstrainedFiberSeries ℤ [.flat]) 1 =
        skewDyckConstrainedFiberSeries ℤ [.flat] 0 := by
      rw [partialSeriesSum_succ,
        skewDyckConstrainedFiberSeries_eq_zero_of_amplitude_zero ℤ (by decide) rfl (le_refl 1),
        add_zero, partialSeriesSum_zero]
    rw [hsum1, mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul, map_add,
      map_one, constantCoeff_skewDyckConstrainedFiberSeries]
    norm_num
  rw [hlhs, hrhs] at h1
  norm_num at h1

/-- For `π = [.flat]` (`patternAmplitude [.flat] = 0`), the `r = 0` (`u = A_0, v = 0`) skew Dyck
Möbius quadratic expression has linear coefficient `2 ≠ 0` over `ℤ`. -/
theorem skewDyck_flat_quadratic_zero_ne_zero :
    mobiusD X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0) 0 *
        skewDyckConstrainedSeries ℤ [.flat] ^ 2 +
      (mobiusC X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0) 0 -
        mobiusB X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0) 0) *
        skewDyckConstrainedSeries ℤ [.flat] -
      mobiusA X 1 (skewDyckConstrainedFiberSeries ℤ [.flat] 0) 0 ≠ 0 := by
  intro hzero
  set u := skewDyckConstrainedFiberSeries ℤ [.flat] 0
  have hAu : skewDyckConstrainedSeries ℤ [.flat] = u :=
    skewDyckConstrainedSeries_eq_fiber_zero_of_amplitude_zero ℤ (by decide) rfl
  rw [hAu, mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def] at hzero
  have hsimp : X ^ 2 * ((1 + u) * u ^ 2 + (1 + u) * u) + X * (u * (u + 1)) = 0 := by
    linear_combination hzero
  have hc1 := congrArg (coeff 1) hsimp
  rw [map_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_add, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_one] at hc1
  have hu0 : constantCoeff u = 1 := by
    simp [u]
  rw [hu0] at hc1
  norm_num at hc1

/-- Over `ℚ`, for `π = [.flat]` (`patternAmplitude [.flat] = 0`), the `r = 0` (`u = A_0, v = 0`)
specialization of the skew Dyck radical closed form fails. -/
theorem skewDyck_flat_ne_eq7_zero :
    2 * X ^ 2 * (1 + 0 + skewDyckConstrainedFiberSeries ℚ [.flat] 0) *
        skewDyckConstrainedSeries ℚ [.flat] ≠
      skewDyckConstrainedFiberSeries ℚ [.flat] 0 * 0 * X ^ 2 + 0 ^ 2 * X ^ 2 -
        X ^ 2 * skewDyckConstrainedFiberSeries ℚ [.flat] 0 -
        X * skewDyckConstrainedFiberSeries ℚ [.flat] 0 - X ^ 2 + 1 -
        posSqrt
          (skewDyckClosedDiscriminant X (skewDyckConstrainedFiberSeries ℚ [.flat] 0) 0) := by
  intro heq
  set u := skewDyckConstrainedFiberSeries ℚ [.flat] 0
  set A := skewDyckConstrainedSeries ℚ [.flat]
  rw [← two_mul_mobiusD_one X u 0, ← neg_mobiusC_sub_mobiusB_one X u 0,
    skewDyckClosedDiscriminant_eq_mobiusDiscriminant] at heq
  have hprod := four_mul_mobiusD_mul_quadratic_eq_zero_of_posSqrt_eq constantCoeff_X heq
  rcases mul_eq_zero.mp hprod with h4d | hquad
  · rcases mul_eq_zero.mp h4d with h4 | hd
    · have hc := congrArg constantCoeff h4
      rw [map_ofNat, map_zero] at hc
      norm_num at hc
    · have hc2 := congrArg (coeff 2) hd
      rw [mobiusD_def, coeff_X_pow_mul', ite_eq_left (le_refl 2), Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply] at hc2
      simp [u] at hc2
  · have hAu : A = u :=
      skewDyckConstrainedSeries_eq_fiber_zero_of_amplitude_zero ℚ (by decide) rfl
    rw [hAu, mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def] at hquad
    have hsimp : X ^ 2 * ((1 + u) * u ^ 2 + (1 + u) * u) + X * (u * (u + 1)) = 0 := by
      linear_combination hquad
    have hc1 := congrArg (coeff 1) hsimp
    rw [map_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_add, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_one] at hc1
    simp [u] at hc1

end SkewDyckClosedForms

/-! ### Skew Motzkin closed-form generating series and `eq7(X^2)` counterexample -/

section SkewMotzkinClosedForms

/-- General-anchor quadratic functional equation for `skewMotzkinConstrainedSeries R π` over any
commutative ring `R`, valid for every pattern `π` at anchor `r = max (patternAmplitude π) 1` with
`p = X ^ 2` and `q = X * A_0(X) + 1`. -/
theorem skewMotzkinConstrainedSeries_quadratic (R : Type*) [CommRing R]
    (π : List SkewMotzkinStep) :
    mobiusD (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
        (skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
        (skewMotzkinConstrainedFiberSeries R π 0) *
        skewMotzkinConstrainedSeries R π ^ 2 +
      (mobiusC (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
          (skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
          (skewMotzkinConstrainedFiberSeries R π 0) -
        mobiusB (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
          (skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
          (skewMotzkinConstrainedFiberSeries R π 0)) *
        skewMotzkinConstrainedSeries R π -
      mobiusA (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
        (skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
        (skewMotzkinConstrainedFiberSeries R π 0) = 0 := by
  have hquad := mobius_quadratic_eq_zero (S := skewMotzkinConstrainedSeries R π)
    constantCoeff_X_sq
    (isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries R π)
    (exists_coeff_partialSeriesSum_skewMotzkinConstrainedFiberSeries_eq R π)
  rwa [partialSeriesSum_skewMotzkinConstrainedFiberSeries_max_sub] at hquad

/-- Quadratic functional equation for `skewMotzkinConstrainedSeries R π` when
`1 ≤ patternAmplitude π`, with `p = X ^ 2`, `q = X * A_0(X) + 1`, `u = A_{r_π}(X)`, and
`v = A_0(X)`. -/
theorem skewMotzkinConstrainedSeries_quadratic_of_one_le (R : Type*) [CommRing R]
    {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    mobiusD (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
        (skewMotzkinConstrainedFiberSeries R π (patternAmplitude π))
        (skewMotzkinConstrainedFiberSeries R π 0) *
        skewMotzkinConstrainedSeries R π ^ 2 +
      (mobiusC (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
          (skewMotzkinConstrainedFiberSeries R π (patternAmplitude π))
          (skewMotzkinConstrainedFiberSeries R π 0) -
        mobiusB (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
          (skewMotzkinConstrainedFiberSeries R π (patternAmplitude π))
          (skewMotzkinConstrainedFiberSeries R π 0)) *
        skewMotzkinConstrainedSeries R π -
      mobiusA (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
        (skewMotzkinConstrainedFiberSeries R π (patternAmplitude π))
        (skewMotzkinConstrainedFiberSeries R π 0) = 0 := by
  simpa [max_eq_left hr] using skewMotzkinConstrainedSeries_quadratic R π

/-- General-anchor formal-square-root closed form for `skewMotzkinConstrainedSeries R π` over any
commutative ring `R` in which `2` is invertible, valid for every pattern `π` at anchor
`r = max (patternAmplitude π) 1` with `p = X ^ 2` and `q = X * A_0(X) + 1`. -/
theorem two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq (R : Type*) [CommRing R]
    [Invertible (2 : R)] (π : List SkewMotzkinStep) :
    2 * X ^ 4 *
        (X * skewMotzkinConstrainedFiberSeries R π 0 + 1 +
          skewMotzkinConstrainedFiberSeries R π 0 +
          skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1)) *
        skewMotzkinConstrainedSeries R π =
      -(mobiusC (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
            (skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
            (skewMotzkinConstrainedFiberSeries R π 0) -
          mobiusB (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
            (skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
            (skewMotzkinConstrainedFiberSeries R π 0)) -
        posSqrt
          (mobiusDiscriminant (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
            (skewMotzkinConstrainedFiberSeries R π (max (patternAmplitude π) 1))
            (skewMotzkinConstrainedFiberSeries R π 0)) := by
  have hrad := two_mul_mobiusD_mul_eq_sub_posSqrt (S := skewMotzkinConstrainedSeries R π)
    constantCoeff_X_sq
    (isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries R π)
    (exists_coeff_partialSeriesSum_skewMotzkinConstrainedFiberSeries_eq R π)
  rw [partialSeriesSum_skewMotzkinConstrainedFiberSeries_max_sub, mobiusD_def] at hrad
  linear_combination hrad

/-- Exact formal-square-root closed form for `skewMotzkinConstrainedSeries R π` when
`1 ≤ patternAmplitude π`, with `p = X ^ 2`, `q = X * A_0(X) + 1`, `u = A_{r_π}(X)`, and
`v = A_0(X)`. -/
theorem two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq_of_one_le (R : Type*) [CommRing R]
    [Invertible (2 : R)] {π : List SkewMotzkinStep} (hr : 1 ≤ patternAmplitude π) :
    2 * X ^ 4 *
        (X * skewMotzkinConstrainedFiberSeries R π 0 + 1 +
          skewMotzkinConstrainedFiberSeries R π 0 +
          skewMotzkinConstrainedFiberSeries R π (patternAmplitude π)) *
        skewMotzkinConstrainedSeries R π =
      -(mobiusC (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
            (skewMotzkinConstrainedFiberSeries R π (patternAmplitude π))
            (skewMotzkinConstrainedFiberSeries R π 0) -
          mobiusB (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
            (skewMotzkinConstrainedFiberSeries R π (patternAmplitude π))
            (skewMotzkinConstrainedFiberSeries R π 0)) -
        posSqrt
          (mobiusDiscriminant (X ^ 2) (X * skewMotzkinConstrainedFiberSeries R π 0 + 1)
            (skewMotzkinConstrainedFiberSeries R π (patternAmplitude π))
            (skewMotzkinConstrainedFiberSeries R π 0)) := by
  simpa [max_eq_left hr] using two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq R π

private lemma coeff_one_skewMotzkinConstrainedFiberSeries_up_one (R : Type*) [Semiring R] :
    coeff 1 (skewMotzkinConstrainedFiberSeries R [.up] 1) = 0 := by
  rw [coeff_skewMotzkinConstrainedFiberSeries]
  have hempty : ((finite_skewMotzkinConstrainedPath [.up] 1).toFinset).filter
      (fun P ↦ P.1.patternHeight [.up] = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro P hP hPh
    have hlen : P.1.length = 1 := by simpa using hP
    refine SkewMotzkinPath.firstReturnCases
      (motive := fun Q ↦ Q.length = 1 → Q.patternHeight [.up] = 1 → False)
      (fun h0 _ ↦ by rw [SkewMotzkinPath.length_zero] at h0; omega)
      (fun γ hγ h1 ↦ by
        rw [SkewMotzkinPath.length_flatCons] at hγ
        have hγ0 : γ = 0 := (SkewMotzkinPath.length_eq_zero_iff γ).mp (by omega)
        rw [hγ0, SkewMotzkinPath.patternHeight_flatCons_zero] at h1
        omega)
      (fun α β hlen' _ ↦ by rw [SkewMotzkinPath.length_archUD] at hlen'; omega)
      (fun α _ hlen' _ ↦ by rw [SkewMotzkinPath.length_archUL] at hlen'; omega)
      (fun α _ γ hlen' _ ↦ by rw [SkewMotzkinPath.length_archULF] at hlen'; omega)
      P.1 hlen hPh
  simp [hempty]

private lemma patternHeight_archUD_zero_zero_up :
    (SkewMotzkinPath.archUD 0 0).patternHeight [.up] = 1 := by
  have hno : ¬ [.up] <:+: (0 : SkewMotzkinPath).toList := by
    simp [SkewMotzkinPath.toList_zero]
  have hinf : [.up] <:+: (SkewMotzkinPath.archUD 0 0).toList :=
    ⟨[], [.down], by simp⟩
  rw [SkewMotzkinPath.patternHeight_archUD_of_not_infix hno hno, ite_eq_left hinf,
    patternAmplitude_up]

private lemma coeff_two_skewMotzkinConstrainedFiberSeries_up_one (R : Type*) [Semiring R] :
    coeff 2 (skewMotzkinConstrainedFiberSeries R [.up] 1) = 1 := by
  rw [coeff_skewMotzkinConstrainedFiberSeries]
  have hcard : (((finite_skewMotzkinConstrainedPath [.up] 2).toFinset).filter
      fun P ↦ P.1.patternHeight [.up] = 1).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨⟨SkewMotzkinPath.archUD 0 0,
      (isPatternHeightConstrained_archUD [.up] 0 0).mpr
        ⟨by simp [SkewMotzkinPath.patternHeight_zero],
          isPatternHeightConstrained_zero [.up], isPatternHeightConstrained_zero [.up]⟩⟩, ?_⟩
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hPh⟩
      refine SkewMotzkinPath.firstReturnCases
        (motive := fun Q ↦ ∀ hQ : IsPatternHeightConstrained [.up] Q,
          Q.length = 2 → Q.patternHeight [.up] = 1 →
            (⟨Q, hQ⟩ : SkewMotzkinConstrainedPath [.up]) =
              ⟨SkewMotzkinPath.archUD 0 0, _⟩)
        (fun _ h0 _ ↦ by rw [SkewMotzkinPath.length_zero] at h0; omega)
        (fun γ _ hγ h1 ↦ by
          rw [SkewMotzkinPath.length_flatCons] at hγ
          have hlen1 : γ.length = 1 := by omega
          have hγF : γ = SkewMotzkinPath.flatCons 0 :=
            SkewMotzkinPath.firstReturnCases
              (motive := fun R₀ ↦ R₀.length = 1 → R₀ = SkewMotzkinPath.flatCons 0)
              (fun h0 ↦ by rw [SkewMotzkinPath.length_zero] at h0; omega)
              (fun δ hδ ↦ by
                rw [SkewMotzkinPath.length_flatCons] at hδ
                rw [(SkewMotzkinPath.length_eq_zero_iff δ).mp (by omega)])
              (fun α β h ↦ by rw [SkewMotzkinPath.length_archUD] at h; omega)
              (fun α _ h ↦ by rw [SkewMotzkinPath.length_archUL] at h; omega)
              (fun α _ δ h ↦ by rw [SkewMotzkinPath.length_archULF] at h; omega)
              γ hlen1
          have hno : ¬ [.up] <:+: (SkewMotzkinPath.flatCons (SkewMotzkinPath.flatCons 0)).toList :=
            by
              rintro ⟨u, v, heq⟩
              have hmem : SkewMotzkinStep.up ∈
                  (SkewMotzkinPath.flatCons (SkewMotzkinPath.flatCons 0)).toList := by
                rw [← heq]
                simp
              simp at hmem
          rw [hγF, SkewMotzkinPath.patternHeight_eq_zero_of_not_infix hno] at h1
          omega)
        (fun α β _ hlen' _ ↦ by
          rw [SkewMotzkinPath.length_archUD] at hlen'
          have hα0 : α = 0 := (SkewMotzkinPath.length_eq_zero_iff α).mp (by omega)
          have hβ0 : β = 0 := (SkewMotzkinPath.length_eq_zero_iff β).mp (by omega)
          subst hα0; subst hβ0
          rfl)
        (fun α hα _ hlen' _ ↦ by
          rw [SkewMotzkinPath.length_archUL] at hlen'
          exact absurd ((SkewMotzkinPath.length_eq_zero_iff α).mp (by omega)) hα)
        (fun α _ γ _ hlen' _ ↦ by rw [SkewMotzkinPath.length_archULF] at hlen'; omega)
        P.1 P.2 hlen hPh
    · rintro rfl
      exact ⟨by simp [SkewMotzkinPath.length_archUD, SkewMotzkinPath.length_zero],
        patternHeight_archUD_zero_zero_up⟩
  simp [hcard]

private lemma coeff_five_skewMotzkin_up_q_one_quadratic :
    coeff 5
      (mobiusD (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
          (skewMotzkinConstrainedFiberSeries ℤ [.up] 0) *
          skewMotzkinConstrainedSeries ℤ [.up] ^ 2 +
        (mobiusC (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
            (skewMotzkinConstrainedFiberSeries ℤ [.up] 0) -
          mobiusB (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
            (skewMotzkinConstrainedFiberSeries ℤ [.up] 0)) *
          skewMotzkinConstrainedSeries ℤ [.up] -
        mobiusA (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
          (skewMotzkinConstrainedFiberSeries ℤ [.up] 0)) = -1 := by
  set A := skewMotzkinConstrainedSeries ℤ [.up]
  set u := skewMotzkinConstrainedFiberSeries ℤ [.up] 1
  set v := skewMotzkinConstrainedFiberSeries ℤ [.up] 0
  have hr : 1 ≤ patternAmplitude [.up] := by simp
  have htrue := skewMotzkinConstrainedSeries_quadratic_of_one_le ℤ hr
  rw [patternAmplitude_up] at htrue
  change mobiusD (X ^ 2) (X * v + 1) u v * A ^ 2 +
      (mobiusC (X ^ 2) (X * v + 1) u v - mobiusB (X ^ 2) (X * v + 1) u v) * A -
      mobiusA (X ^ 2) (X * v + 1) u v = 0 at htrue
  set Q₁ := mobiusD (X ^ 2) 1 u v * A ^ 2 + (mobiusC (X ^ 2) 1 u v - mobiusB (X ^ 2) 1 u v) * A -
    mobiusA (X ^ 2) 1 u v
  have hdiff : Q₁ =
      -(X ^ 5 * (v * A ^ 2 + v * (2 + u + X * v) * A - v ^ 2 * (2 + u + v + X * v)) +
        X ^ 3 * (v * u)) := by
    dsimp only [Q₁]
    rw [mobiusA_def, mobiusB_def, mobiusC_def, mobiusD_def] at htrue ⊢
    linear_combination htrue
  rw [hdiff, map_neg, map_add, coeff_X_pow_mul', ite_eq_left (le_refl 5), Nat.sub_self,
    coeff_X_pow_mul', ite_eq_left (by omega), coeff_zero_eq_constantCoeff_apply]
  have hc0 : constantCoeff (v * A ^ 2 + v * (2 + u + X * v) * A -
      v ^ 2 * (2 + u + v + X * v)) = 0 := by
    simp only [A, u, v, map_sub, map_add, map_mul, map_pow, constantCoeff_X, zero_mul, add_zero,
      constantCoeff_skewMotzkinConstrainedSeries, constantCoeff_skewMotzkinConstrainedFiberSeries,
      ↓reduceIte, Nat.one_ne_zero]
    ring
  have hc2 : coeff (5 - 3) (v * u) = 1 := by
    change coeff 2 (v * u) = 1
    have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have hv0 : coeff 0 v = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply]
      simp [v]
    have hu0 : coeff 0 u = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply]
      simp [u]
    have hu1 : coeff 1 u = 0 := coeff_one_skewMotzkinConstrainedFiberSeries_up_one ℤ
    have hu2 : coeff 2 u = 1 := coeff_two_skewMotzkinConstrainedFiberSeries_up_one ℤ
    rw [coeff_mul, hanti]
    simp [hv0, hu0, hu1, hu2]
  rw [hc0, hc2]
  norm_num

/-- Counterexample over `ℤ` for `π = [.up]` (`patternAmplitude [.up] = 1`):
`skewMotzkinConstrainedSeries ℤ [.up]` does NOT satisfy the `p = X ^ 2, q = 1` Möbius quadratic
equation (whose degree-`5` residual is `-1`, corresponding to `coeff 5 A = 20` vs `19`). -/
theorem skewMotzkin_up_quadratic_at_X_sq_ne_zero :
    mobiusD (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
        (skewMotzkinConstrainedFiberSeries ℤ [.up] 0) *
        skewMotzkinConstrainedSeries ℤ [.up] ^ 2 +
      (mobiusC (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
          (skewMotzkinConstrainedFiberSeries ℤ [.up] 0) -
        mobiusB (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
          (skewMotzkinConstrainedFiberSeries ℤ [.up] 0)) *
        skewMotzkinConstrainedSeries ℤ [.up] -
      mobiusA (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
        (skewMotzkinConstrainedFiberSeries ℤ [.up] 0) ≠ 0 := by
  intro hzero
  have hc5 := coeff_five_skewMotzkin_up_q_one_quadratic
  rw [hzero, map_zero] at hc5
  norm_num at hc5

/-- Counterexample over `ℚ` for `π = [.up]` (`patternAmplitude [.up] = 1`): substituting `X ^ 2`
into the skew Dyck radical closed form (while keeping `u = A_1(X)` and `v = A_0(X)` in `X`) does
NOT equal `2 * X ^ 4 * (1 + v + u) * skewMotzkinConstrainedSeries ℚ [.up]`. -/
theorem skewMotzkin_up_ne_eq7_at_X_sq :
    2 * X ^ 4 *
        (1 + skewMotzkinConstrainedFiberSeries ℚ [.up] 0 +
          skewMotzkinConstrainedFiberSeries ℚ [.up] 1) *
        skewMotzkinConstrainedSeries ℚ [.up] ≠
      skewMotzkinConstrainedFiberSeries ℚ [.up] 1 *
          skewMotzkinConstrainedFiberSeries ℚ [.up] 0 * X ^ 4 +
        skewMotzkinConstrainedFiberSeries ℚ [.up] 0 ^ 2 * X ^ 4 -
        X ^ 4 * skewMotzkinConstrainedFiberSeries ℚ [.up] 1 -
        X ^ 2 * skewMotzkinConstrainedFiberSeries ℚ [.up] 1 - X ^ 4 + 1 -
        posSqrt
          (skewDyckClosedDiscriminant (X ^ 2)
            (skewMotzkinConstrainedFiberSeries ℚ [.up] 1)
            (skewMotzkinConstrainedFiberSeries ℚ [.up] 0)) := by
  intro heq
  set A := skewMotzkinConstrainedSeries ℚ [.up]
  set u := skewMotzkinConstrainedFiberSeries ℚ [.up] 1
  set v := skewMotzkinConstrainedFiberSeries ℚ [.up] 0
  have heq' : 2 * mobiusD (X ^ 2) 1 u v * A =
      -(mobiusC (X ^ 2) 1 u v - mobiusB (X ^ 2) 1 u v) -
        posSqrt (mobiusDiscriminant (X ^ 2) 1 u v) := by
    rw [two_mul_mobiusD_one, neg_mobiusC_sub_mobiusB_one,
      ← skewDyckClosedDiscriminant_eq_mobiusDiscriminant]
    linear_combination heq
  have hprod := four_mul_mobiusD_mul_quadratic_eq_zero_of_posSqrt_eq constantCoeff_X_sq heq'
  rcases mul_eq_zero.mp hprod with h4d | hquad
  · rcases mul_eq_zero.mp h4d with h4 | hd
    · have hc := congrArg constantCoeff h4
      rw [map_ofNat, map_zero] at hc
      norm_num at hc
    · have hc4 := congrArg (coeff 4) hd
      have hd4 : mobiusD (X ^ 2) 1 u v = X ^ 4 * (1 + v + u) := by
        rw [mobiusD_def]
        ring
      rw [hd4, coeff_X_pow_mul', ite_eq_left (le_refl 4), Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply] at hc4
      simp [u, v] at hc4
  · have hmap : map (Int.castRingHom ℚ)
        (mobiusD (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
            (skewMotzkinConstrainedFiberSeries ℤ [.up] 0) *
            skewMotzkinConstrainedSeries ℤ [.up] ^ 2 +
          (mobiusC (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
              (skewMotzkinConstrainedFiberSeries ℤ [.up] 0) -
            mobiusB (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
              (skewMotzkinConstrainedFiberSeries ℤ [.up] 0)) *
            skewMotzkinConstrainedSeries ℤ [.up] -
          mobiusA (X ^ 2) 1 (skewMotzkinConstrainedFiberSeries ℤ [.up] 1)
            (skewMotzkinConstrainedFiberSeries ℤ [.up] 0)) = 0 := by
      simpa [A, u, v] using hquad
    have hc5 := congrArg (coeff 5) hmap
    rw [coeff_map, coeff_five_skewMotzkin_up_q_one_quadratic] at hc5
    norm_num at hc5

end SkewMotzkinClosedForms

end Papers.arxiv_2110_02831
