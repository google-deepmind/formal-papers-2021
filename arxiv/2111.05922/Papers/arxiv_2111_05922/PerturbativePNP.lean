module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05922.PerturbativeCycles
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Non-Perturbative Functions and Constructive P-NP Relations (arXiv:2111.05922v4)

Formalization of Section V.D of Kamata–Misumi–Sueishi–Ünsal under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-perturbative functions $\bar{G}(E, \hbar)$ and $\bar{G}(\bar{F}, \hbar)$**: defines
   $\bar{G}_{-1}, \bar{G}_0, \dots, \bar{G}_4$ in `Polynomial (Polynomial ℚ)` for the double-well
   and triple-well potentials with explicit evaluations over any commutative `ℚ`-algebra.
2. **Formal series variable change $(E, \hbar) \mapsto (\bar{F}, \hbar)$**: verifies modulo
   $\hbar^5$ that substituting $E(\bar{F}, \hbar)$, $E_{\mathrm{out}}(\bar{F}, \hbar)$, and
   $E_{\mathrm{in}}(\bar{F}, \hbar)$ into $\bar{G}(E, \hbar)$ yields $\bar{G}(\bar{F}, \hbar)$
   and $\bar{G}(\bar{F}/2, \hbar)$.
3. **Constructive P-NP PDE relations**: verifies the double-well and triple-well inner/outer
   P-NP PDEs through $O(\hbar^4)$, proves all-orders equivalence between the inner and outer
   triple-well P-NP PDEs under $E_{\mathrm{in}}(2\bar{F}, \hbar) = E_{\mathrm{out}}(\bar{F},
   \hbar)$, and proves all-orders uniqueness of $\bar{G}_{-1}$ and $\bar{G}_m$ ($m \ge 1$).

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`, §V.D):
  - Double-well $\bar{G}_{-1..4}(E)$ (lines 1341–1347): `dwGbarOfEPoly`, `dwGbarOfEPoly_eval`.
  - Triple-well $\bar{G}_{-1..4}(E)$ (lines 1351–1358): `twGbarOfEPoly`, `twGbarOfEPoly_eval`.
  - Double-well $\bar{G}_{-1..4}(\bar{F})$ (lines 1377–1382): `dwGbarOfFbarPoly`,
    `dwGbarOfFbarPoly_eval`, `dwGbar_comp_dwE_eq_mod`.
  - Triple-well $\bar{G}_{-1..4}(\bar{F})$ (lines 1392–1398): `twGbarOfFbarPoly`,
    `twGbarOfFbarPoly_eval`, `twGbar_comp_twEout_eq_mod`, `twGbar_comp_twEin_two_mul_mod`.
  - P-NP PDEs `\eqref{DU2}`–`\eqref{DU3}` (lines 1421–1428): `pnpRhsCoeff`, `dwPNP_pde_mod`,
    `twOutPNP_pde_mod`, `twInPNP_pde_mod`, `twPNP_in_iff_out`, `pnp_gbar_unique`.

## Formalization Notes

None for the Section V.D non-perturbative expansions and P-NP relations in this module.
-/

public section

namespace Papers.arxiv_2111_05922

open scoped BigOperators Nat
open Polynomial (C X)

noncomputable section

/-! ### Non-Perturbative Expansion Polynomials -/

/-- Double-well non-perturbative function coefficients `Ḡ_n(E)` as polynomials in `E` over `ℚ[p]`,
supported on `-1 ≤ n ≤ 4` with leading bion action `Ḡ_{-1} = 1 / 3` and `Ḡ_0 = 0`. -/
def dwGbarOfEPoly : ℤ → Polynomial (Polynomial ℚ)
  | .negSucc 0 => C (C (1 / 3 : ℚ))
  | .ofNat 0 => 0
  | .ofNat 1 => (17 : ℚ) • X ^ 2 - (3 / 4 : ℚ) • C polyParamP ^ 2 + (19 / 12 : ℚ) • 1
  | .ofNat 2 => (227 : ℚ) • X ^ 3 - (77 / 4 : ℚ) • (X * C polyParamP ^ 2) + (187 / 4 : ℚ) • X
  | .ofNat 3 => (47431 / 12 : ℚ) • X ^ 4 - (3717 / 8 : ℚ) • (X ^ 2 * C polyParamP ^ 2) +
      (34121 / 24 : ℚ) • X ^ 2 + (341 / 64 : ℚ) • C polyParamP ^ 4 -
      (1281 / 32 : ℚ) • C polyParamP ^ 2 + (28829 / 576 : ℚ) • 1
  | .ofNat 4 => (317629 / 4 : ℚ) • X ^ 5 - (35560 / 3 : ℚ) • (X ^ 3 * C polyParamP ^ 2) +
      (264725 / 6 : ℚ) • X ^ 3 + (19215 / 64 : ℚ) • (X * C polyParamP ^ 4) -
      (253045 / 96 : ℚ) • (X * C polyParamP ^ 2) + (842909 / 192 : ℚ) • X
  | _ => 0

/-- Definitional unfolding of `dwGbarOfEPoly`. -/
theorem dwGbarOfEPoly_def (n : ℤ) :
    dwGbarOfEPoly n = match n with
      | .negSucc 0 => C (C (1 / 3 : ℚ))
      | .ofNat 0 => 0
      | .ofNat 1 => (17 : ℚ) • X ^ 2 - (3 / 4 : ℚ) • C polyParamP ^ 2 + (19 / 12 : ℚ) • 1
      | .ofNat 2 => (227 : ℚ) • X ^ 3 - (77 / 4 : ℚ) • (X * C polyParamP ^ 2) + (187 / 4 : ℚ) • X
      | .ofNat 3 => (47431 / 12 : ℚ) • X ^ 4 - (3717 / 8 : ℚ) • (X ^ 2 * C polyParamP ^ 2) +
          (34121 / 24 : ℚ) • X ^ 2 + (341 / 64 : ℚ) • C polyParamP ^ 4 -
          (1281 / 32 : ℚ) • C polyParamP ^ 2 + (28829 / 576 : ℚ) • 1
      | .ofNat 4 => (317629 / 4 : ℚ) • X ^ 5 - (35560 / 3 : ℚ) • (X ^ 3 * C polyParamP ^ 2) +
          (264725 / 6 : ℚ) • X ^ 3 + (19215 / 64 : ℚ) • (X * C polyParamP ^ 4) -
          (253045 / 96 : ℚ) • (X * C polyParamP ^ 2) + (842909 / 192 : ℚ) • X
      | _ => 0 := (rfl)

/-- Triple-well non-perturbative function coefficients `Ḡ_n(E)` as polynomials in `E` over `ℚ[p]`,
supported on `-1 ≤ n ≤ 4` with leading bion action `Ḡ_{-1} = 1 / 4` and `Ḡ_0 = 0`. -/
def twGbarOfEPoly : ℤ → Polynomial (Polynomial ℚ)
  | .negSucc 0 => C (C (1 / 4 : ℚ))
  | .ofNat 0 => 0
  | .ofNat 1 => (36 : ℚ) • X ^ 2 - (9 / 8 : ℚ) • C polyParamP ^ 2 + (21 / 8 : ℚ) • 1
  | .ofNat 2 => (852 : ℚ) • X ^ 3 - (207 / 4 : ℚ) • (X * C polyParamP ^ 2) + (519 / 4 : ℚ) • X -
      (21 / 16 : ℚ) • C polyParamP ^ 3 + (21 / 16 : ℚ) • C polyParamP
  | .ofNat 3 => (25536 : ℚ) • X ^ 4 - (2106 : ℚ) • (X ^ 2 * C polyParamP ^ 2) +
      (6606 : ℚ) • X ^ 2 - (78 : ℚ) • (X * C polyParamP ^ 3) + (78 : ℚ) • (X * C polyParamP) +
      (531 / 32 : ℚ) • C polyParamP ^ 4 - (2043 / 16 : ℚ) • C polyParamP ^ 2 + (5139 / 32 : ℚ) • 1
  | .ofNat 4 => (875304 : ℚ) • X ^ 5 - (90603 : ℚ) • (X ^ 3 * C polyParamP ^ 2) +
      (344475 : ℚ) • X ^ 3 - (15237 / 4 : ℚ) • (X ^ 2 * C polyParamP ^ 3) +
      (15237 / 4 : ℚ) • (X ^ 2 * C polyParamP) + (49653 / 32 : ℚ) • (X * C polyParamP ^ 4) -
      (222669 / 16 : ℚ) • (X * C polyParamP ^ 2) + (750501 / 32 : ℚ) • X +
      (6633 / 128 : ℚ) • C polyParamP ^ 5 - (22599 / 64 : ℚ) • C polyParamP ^ 3 +
      (38565 / 128 : ℚ) • C polyParamP
  | _ => 0

/-- Definitional unfolding of `twGbarOfEPoly`. -/
theorem twGbarOfEPoly_def (n : ℤ) :
    twGbarOfEPoly n = match n with
      | .negSucc 0 => C (C (1 / 4 : ℚ))
      | .ofNat 0 => 0
      | .ofNat 1 => (36 : ℚ) • X ^ 2 - (9 / 8 : ℚ) • C polyParamP ^ 2 + (21 / 8 : ℚ) • 1
      | .ofNat 2 => (852 : ℚ) • X ^ 3 - (207 / 4 : ℚ) • (X * C polyParamP ^ 2) +
          (519 / 4 : ℚ) • X - (21 / 16 : ℚ) • C polyParamP ^ 3 + (21 / 16 : ℚ) • C polyParamP
      | .ofNat 3 => (25536 : ℚ) • X ^ 4 - (2106 : ℚ) • (X ^ 2 * C polyParamP ^ 2) +
          (6606 : ℚ) • X ^ 2 - (78 : ℚ) • (X * C polyParamP ^ 3) +
          (78 : ℚ) • (X * C polyParamP) + (531 / 32 : ℚ) • C polyParamP ^ 4 -
          (2043 / 16 : ℚ) • C polyParamP ^ 2 + (5139 / 32 : ℚ) • 1
      | .ofNat 4 => (875304 : ℚ) • X ^ 5 - (90603 : ℚ) • (X ^ 3 * C polyParamP ^ 2) +
          (344475 : ℚ) • X ^ 3 - (15237 / 4 : ℚ) • (X ^ 2 * C polyParamP ^ 3) +
          (15237 / 4 : ℚ) • (X ^ 2 * C polyParamP) + (49653 / 32 : ℚ) • (X * C polyParamP ^ 4) -
          (222669 / 16 : ℚ) • (X * C polyParamP ^ 2) + (750501 / 32 : ℚ) • X +
          (6633 / 128 : ℚ) • C polyParamP ^ 5 - (22599 / 64 : ℚ) • C polyParamP ^ 3 +
          (38565 / 128 : ℚ) • C polyParamP
      | _ => 0 := (rfl)

/-- Double-well non-perturbative function coefficients `Ḡ_n(F̄)` in `F̄` over `ℚ[p]`, supported
on `-1 ≤ n ≤ 4` with leading bion action `Ḡ_{-1} = 1 / 3` and `Ḡ_0 = 0`. -/
def dwGbarOfFbarPoly : ℤ → Polynomial (Polynomial ℚ)
  | .negSucc 0 => C (C (1 / 3 : ℚ))
  | .ofNat 0 => 0
  | .ofNat 1 => (17 : ℚ) • X ^ 2 - (3 / 4 : ℚ) • C polyParamP ^ 2 + (19 / 12 : ℚ) • 1
  | .ofNat 2 => (-125 : ℚ) • X ^ 3 + (43 / 4 : ℚ) • (X * C polyParamP ^ 2) - (153 / 4 : ℚ) • X
  | .ofNat 3 => (17815 / 12 : ℚ) • X ^ 4 - (1485 / 8 : ℚ) • (X ^ 2 * C polyParamP ^ 2) +
      (23405 / 24 : ℚ) • X ^ 2 + (101 / 64 : ℚ) • C polyParamP ^ 4 -
      (821 / 32 : ℚ) • C polyParamP ^ 2 + (22709 / 576 : ℚ) • 1
  | .ofNat 4 => (-87549 / 4 : ℚ) • X ^ 5 + (7105 / 2 : ℚ) • (X ^ 3 * C polyParamP ^ 2) -
      (50715 / 2 : ℚ) • X ^ 3 - (4775 / 64 : ℚ) • (X * C polyParamP ^ 4) +
      (47675 / 32 : ℚ) • (X * C polyParamP ^ 2) - (217663 / 64 : ℚ) • X
  | _ => 0

/-- Definitional unfolding of `dwGbarOfFbarPoly`. -/
theorem dwGbarOfFbarPoly_def (n : ℤ) :
    dwGbarOfFbarPoly n = match n with
      | .negSucc 0 => C (C (1 / 3 : ℚ))
      | .ofNat 0 => 0
      | .ofNat 1 => (17 : ℚ) • X ^ 2 - (3 / 4 : ℚ) • C polyParamP ^ 2 + (19 / 12 : ℚ) • 1
      | .ofNat 2 => (-125 : ℚ) • X ^ 3 + (43 / 4 : ℚ) • (X * C polyParamP ^ 2) - (153 / 4 : ℚ) • X
      | .ofNat 3 => (17815 / 12 : ℚ) • X ^ 4 - (1485 / 8 : ℚ) • (X ^ 2 * C polyParamP ^ 2) +
          (23405 / 24 : ℚ) • X ^ 2 + (101 / 64 : ℚ) • C polyParamP ^ 4 -
          (821 / 32 : ℚ) • C polyParamP ^ 2 + (22709 / 576 : ℚ) • 1
      | .ofNat 4 => (-87549 / 4 : ℚ) • X ^ 5 + (7105 / 2 : ℚ) • (X ^ 3 * C polyParamP ^ 2) -
          (50715 / 2 : ℚ) • X ^ 3 - (4775 / 64 : ℚ) • (X * C polyParamP ^ 4) +
          (47675 / 32 : ℚ) • (X * C polyParamP ^ 2) - (217663 / 64 : ℚ) • X
      | _ => 0 := (rfl)

/-- Triple-well non-perturbative function coefficients `Ḡ_n(F̄)` in `F̄` over `ℚ[p]`, supported
on `-1 ≤ n ≤ 4` with leading bion action `Ḡ_{-1} = 1 / 4` and `Ḡ_0 = 0`. -/
def twGbarOfFbarPoly : ℤ → Polynomial (Polynomial ℚ)
  | .negSucc 0 => C (C (1 / 4 : ℚ))
  | .ofNat 0 => 0
  | .ofNat 1 => (36 : ℚ) • X ^ 2 - (9 / 8 : ℚ) • C polyParamP ^ 2 + (21 / 8 : ℚ) • 1
  | .ofNat 2 => (-420 : ℚ) • X ^ 3 + (99 / 4 : ℚ) • (X * C polyParamP ^ 2) - (411 / 4 : ℚ) • X -
      (21 / 16 : ℚ) • C polyParamP ^ 3 + (21 / 16 : ℚ) • C polyParamP
  | .ofNat 3 => (8040 : ℚ) • X ^ 4 - (675 : ℚ) • (X ^ 2 * C polyParamP ^ 2) + (4275 : ℚ) • X ^ 2 +
      (51 : ℚ) • (X * C polyParamP ^ 3) - (51 : ℚ) • (X * C polyParamP) +
      (9 / 4 : ℚ) • C polyParamP ^ 4 - (279 / 4 : ℚ) • C polyParamP ^ 2 + (117 : ℚ) • 1
  | .ofNat 4 => (-192024 : ℚ) • X ^ 5 + (20655 : ℚ) • (X ^ 3 * C polyParamP ^ 2) -
      (181575 : ℚ) • X ^ 3 - (7155 / 4 : ℚ) • (X ^ 2 * C polyParamP ^ 3) +
      (7155 / 4 : ℚ) • (X ^ 2 * C polyParamP) - (6399 / 32 : ℚ) • (X * C polyParamP ^ 4) +
      (107055 / 16 : ℚ) • (X * C polyParamP ^ 2) - (547551 / 32 : ℚ) • X +
      (1701 / 128 : ℚ) • C polyParamP ^ 5 - (15795 / 64 : ℚ) • C polyParamP ^ 3 +
      (29889 / 128 : ℚ) • C polyParamP
  | _ => 0

/-- Definitional unfolding of `twGbarOfFbarPoly`. -/
theorem twGbarOfFbarPoly_def (n : ℤ) :
    twGbarOfFbarPoly n = match n with
      | .negSucc 0 => C (C (1 / 4 : ℚ))
      | .ofNat 0 => 0
      | .ofNat 1 => (36 : ℚ) • X ^ 2 - (9 / 8 : ℚ) • C polyParamP ^ 2 + (21 / 8 : ℚ) • 1
      | .ofNat 2 => (-420 : ℚ) • X ^ 3 + (99 / 4 : ℚ) • (X * C polyParamP ^ 2) -
          (411 / 4 : ℚ) • X - (21 / 16 : ℚ) • C polyParamP ^ 3 + (21 / 16 : ℚ) • C polyParamP
      | .ofNat 3 => (8040 : ℚ) • X ^ 4 - (675 : ℚ) • (X ^ 2 * C polyParamP ^ 2) +
          (4275 : ℚ) • X ^ 2 + (51 : ℚ) • (X * C polyParamP ^ 3) - (51 : ℚ) • (X * C polyParamP) +
          (9 / 4 : ℚ) • C polyParamP ^ 4 - (279 / 4 : ℚ) • C polyParamP ^ 2 + (117 : ℚ) • 1
      | .ofNat 4 => (-192024 : ℚ) • X ^ 5 + (20655 : ℚ) • (X ^ 3 * C polyParamP ^ 2) -
          (181575 : ℚ) • X ^ 3 - (7155 / 4 : ℚ) • (X ^ 2 * C polyParamP ^ 3) +
          (7155 / 4 : ℚ) • (X ^ 2 * C polyParamP) - (6399 / 32 : ℚ) • (X * C polyParamP ^ 4) +
          (107055 / 16 : ℚ) • (X * C polyParamP ^ 2) - (547551 / 32 : ℚ) • X +
          (1701 / 128 : ℚ) • C polyParamP ^ 5 - (15795 / 64 : ℚ) • C polyParamP ^ 3 +
          (29889 / 128 : ℚ) • C polyParamP
      | _ => 0 := (rfl)

/-! ### Private Algebraic Helpers -/

section Helpers

private def evalPoly2Hom {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    Polynomial (Polynomial ℚ) →+* R where
  toFun P := evalPoly2 x pVal P
  map_one' := by simp [evalPoly2_apply]
  map_mul' _ _ := by simp [evalPoly2_apply]
  map_zero' := by simp [evalPoly2_apply]
  map_add' _ _ := by simp [evalPoly2_apply]

private theorem evalPoly2_eq_hom {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R)
    (P : Polynomial (Polynomial ℚ)) : evalPoly2 x pVal P = evalPoly2Hom x pVal P := (rfl)
private theorem evalPoly2Hom_X {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    evalPoly2Hom x pVal X = x := by simp [evalPoly2Hom, evalPoly2_apply]
private theorem evalPoly2Hom_C_polyParamP {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) :
    evalPoly2Hom x pVal (C polyParamP) = pVal := by
  simp [evalPoly2Hom, evalPoly2_apply, polyParamP_def]
private theorem evalPoly2Hom_C_C {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) (q : ℚ) :
    evalPoly2Hom x pVal (C (C q)) = q • (1 : R) := by
  simp only [evalPoly2Hom, evalPoly2_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Algebra.smul_def, mul_one]
private theorem evalPoly2Hom_smul_rat {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R)
    (q : ℚ) (P : Polynomial (Polynomial ℚ)) :
    evalPoly2Hom x pVal (q • P) = q • evalPoly2Hom x pVal P := by
  have h : q • P = C (C q) * P := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ),
      Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  rw [h, map_mul, evalPoly2Hom_C_C, smul_mul_assoc, one_mul]
private theorem poly2_eq_of_eval_rat {P Q : Polynomial (Polynomial ℚ)}
    (h : ∀ x p : ℚ, evalPoly2 x p P = evalPoly2 x p Q) : P = Q := by
  ext i j
  have hx : ∀ p : ℚ, P.map (Polynomial.evalRingHom p) = Q.map (Polynomial.evalRingHom p) := by
    intro p
    have hm : Polynomial.evalRingHom p = Polynomial.eval₂RingHom (algebraMap ℚ ℚ) p := by
      ext <;> simp
    exact Polynomial.funext fun x ↦ by simpa [hm, evalPoly2_apply] using h x p
  have hi : ∀ p : ℚ, (P.coeff i).eval p = (Q.coeff i).eval p := fun p ↦ by
    simpa [Polynomial.coeff_map] using congrArg (fun f ↦ f.coeff i) (hx p)
  exact congrArg (fun f ↦ f.coeff j) (Polynomial.funext hi)

private theorem coeff_pow_zero {A : Type*} [CommRing A] (E : PowerSeries A) (d : ℕ) :
    PowerSeries.coeff 0 (E ^ d) = PowerSeries.coeff 0 E ^ d := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
private theorem coeff_one_mul {A : Type*} [CommRing A] (f g : PowerSeries A) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]
private theorem coeff_two_mul {A : Type*} [CommRing A] (f g : PowerSeries A) :
    PowerSeries.coeff 2 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]
private theorem coeff_three_mul {A : Type*} [CommRing A] (f g : PowerSeries A) :
    PowerSeries.coeff 3 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 3 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 3 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]
private theorem coeff_one_pow_two {A : Type*} [CommRing A] (E : PowerSeries A) :
    PowerSeries.coeff 1 (E ^ 2) = 2 * PowerSeries.coeff 0 E * PowerSeries.coeff 1 E := by
  rw [sq, coeff_one_mul]; ring
private theorem coeff_one_pow_three {A : Type*} [CommRing A] (E : PowerSeries A) :
    PowerSeries.coeff 1 (E ^ 3) = 3 * PowerSeries.coeff 0 E ^ 2 * PowerSeries.coeff 1 E := by
  rw [pow_succ, coeff_one_mul, coeff_pow_zero, coeff_one_pow_two]; ring
private theorem coeff_one_pow_four {A : Type*} [CommRing A] (E : PowerSeries A) :
    PowerSeries.coeff 1 (E ^ 4) = 4 * PowerSeries.coeff 0 E ^ 3 * PowerSeries.coeff 1 E := by
  rw [pow_succ, coeff_one_mul, coeff_pow_zero, coeff_one_pow_three]; ring
private theorem coeff_two_pow_two {A : Type*} [CommRing A] (E : PowerSeries A) :
    PowerSeries.coeff 2 (E ^ 2) = 2 * PowerSeries.coeff 0 E * PowerSeries.coeff 2 E +
      PowerSeries.coeff 1 E ^ 2 := by rw [sq, coeff_two_mul]; ring
private theorem coeff_two_pow_three {A : Type*} [CommRing A] (E : PowerSeries A) :
    PowerSeries.coeff 2 (E ^ 3) = 3 * PowerSeries.coeff 0 E ^ 2 * PowerSeries.coeff 2 E +
      3 * PowerSeries.coeff 0 E * PowerSeries.coeff 1 E ^ 2 := by
  rw [pow_succ, coeff_two_mul, coeff_pow_zero, coeff_one_pow_two, coeff_two_pow_two]; ring
private theorem coeff_three_pow_two {A : Type*} [CommRing A] (E : PowerSeries A) :
    PowerSeries.coeff 3 (E ^ 2) = 2 * PowerSeries.coeff 0 E * PowerSeries.coeff 3 E +
      2 * PowerSeries.coeff 1 E * PowerSeries.coeff 2 E := by rw [sq, coeff_three_mul]; ring
private theorem coeff_mul_C_pow {A : Type*} [CommRing A] (k d : ℕ) (f : PowerSeries A) (a : A) :
    PowerSeries.coeff k (f * PowerSeries.C a ^ d) = PowerSeries.coeff k f * a ^ d := by
  rw [← map_pow, mul_comm, PowerSeries.coeff_C_mul, mul_comm]
private theorem coeff_mul_C {A : Type*} [CommRing A] (k : ℕ) (f : PowerSeries A) (a : A) :
    PowerSeries.coeff k (f * PowerSeries.C a) = PowerSeries.coeff k f * a := by
  rw [mul_comm, PowerSeries.coeff_C_mul, mul_comm]
private theorem coeff_C_pow_pos {A : Type*} [CommRing A] {k : ℕ} (hk : k ≠ 0) (d : ℕ) (a : A) :
    PowerSeries.coeff k (PowerSeries.C a ^ d) = 0 := by simp [← map_pow, PowerSeries.coeff_C, hk]
private theorem coeff_C_zero {A : Type*} [CommRing A] (a : A) :
    PowerSeries.coeff 0 (PowerSeries.C a) = a := by simp [PowerSeries.coeff_C]
private theorem coeff_C_pos {A : Type*} [CommRing A] {k : ℕ} (hk : k ≠ 0) (a : A) :
    PowerSeries.coeff k (PowerSeries.C a) = 0 := by simp [PowerSeries.coeff_C, hk]
private theorem coeff_one_zero {A : Type*} [CommRing A] :
    PowerSeries.coeff 0 (1 : PowerSeries A) = 1 := by simp [PowerSeries.coeff_one]
private theorem coeff_one_pos {A : Type*} [CommRing A] {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.coeff k (1 : PowerSeries A) = 0 := by simp [PowerSeries.coeff_one, hk]

private def scaleXHom (a : ℚ) : Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) where
  toFun P := P.comp (a • X)
  map_one' := Polynomial.one_comp
  map_mul' _ _ := Polynomial.mul_comp _ _ _
  map_zero' := Polynomial.zero_comp
  map_add' _ _ := Polynomial.add_comp
private theorem scaleXHom_C (a : ℚ) (p) : scaleXHom a (C p) = C p := Polynomial.C_comp
private theorem scaleXHom_smul_rat (a q : ℚ) (P : Polynomial (Polynomial ℚ)) :
    scaleXHom a (q • P) = q • scaleXHom a P := by
  have h : ∀ Q : Polynomial (Polynomial ℚ), q • Q = C (C q) * Q := fun Q ↦ by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ),
      Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  rw [h P, map_mul, scaleXHom_C, ← h (scaleXHom a P)]
private theorem evalSeriesPoly2_map_scaleX (a : ℚ)
    (E : PowerSeries (Polynomial (Polynomial ℚ))) (P : Polynomial (Polynomial ℚ)) :
    PowerSeries.map (scaleXHom a) (evalSeriesPoly2 E P) =
      evalSeriesPoly2 (PowerSeries.map (scaleXHom a) E) P := by
  induction P using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial _ _ => simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      evalSeriesPoly2_C, evalSeriesPoly2_X, PowerSeries.map_C, scaleXHom_C]
private theorem composeSeriesCoeff_scaleX (a : ℚ) (G : ℕ → Polynomial (Polynomial ℚ))
    (E : PowerSeries (Polynomial (Polynomial ℚ))) (n : ℕ) :
    (composeSeriesCoeff G E n).comp (a • X) =
      composeSeriesCoeff G (PowerSeries.map (scaleXHom a) E) n := by
  change scaleXHom a (composeSeriesCoeff G E n) = _
  simp only [composeSeriesCoeff_apply, map_sum, ← PowerSeries.coeff_map, evalSeriesPoly2_map_scaleX]
private theorem derivative_comp_scaleX (a : ℚ) (P : Polynomial (Polynomial ℚ)) :
    Polynomial.derivative (P.comp (a • X)) = a • (Polynomial.derivative P).comp (a • X) := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_smul, Polynomial.derivative_X,
    smul_mul_assoc, one_mul]
private theorem comp_scaleX_cancel {a b : ℚ} (hab : a * b = 1) (P : Polynomial (Polynomial ℚ)) :
    (P.comp (a • X)).comp (b • X) = P := by
  rw [Polynomial.comp_assoc, show (a • X).comp (b • X) = (a * b) • X by
    change scaleXHom b (a • X) = _; rw [scaleXHom_smul_rat]; simp [scaleXHom, smul_smul],
    hab, one_smul, Polynomial.comp_X]

end Helpers

/-! ### Explicit Evaluations of `Ḡ(E)` and `Ḡ(F̄)` over Commutative `ℚ`-Algebras -/

/-- Evaluation of the double-well bion action coefficient `Ḡ_{-1}(E)` over any `ℚ`-algebra. -/
theorem dwGbarOfEPoly_eval_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) :
    evalPoly2 E p (dwGbarOfEPoly (-1)) = (1 / 3 : ℚ) • (1 : R) := by
  rw [show dwGbarOfEPoly (-1) = C (C (1 / 3 : ℚ)) from rfl, evalPoly2_eq_hom, evalPoly2Hom_C_C]

/-- Explicit evaluation of double-well `Ḡ_n(E)` (`0 ≤ n ≤ 4`) over any `ℚ`-algebra. -/
theorem dwGbarOfEPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) (n : Fin 5) :
    evalPoly2 E p (dwGbarOfEPoly n.1) = match n.1 with
      | 0 => 0
      | 1 => (17 : ℚ) • E ^ 2 - (3 / 4 : ℚ) • p ^ 2 + (19 / 12 : ℚ) • 1
      | 2 => (227 : ℚ) • E ^ 3 - (77 / 4 : ℚ) • (E * p ^ 2) + (187 / 4 : ℚ) • E
      | 3 => (47431 / 12 : ℚ) • E ^ 4 - (3717 / 8 : ℚ) • (E ^ 2 * p ^ 2) +
          (34121 / 24 : ℚ) • E ^ 2 + (341 / 64 : ℚ) • p ^ 4 - (1281 / 32 : ℚ) • p ^ 2 +
          (28829 / 576 : ℚ) • 1
      | 4 => (317629 / 4 : ℚ) • E ^ 5 - (35560 / 3 : ℚ) • (E ^ 3 * p ^ 2) +
          (264725 / 6 : ℚ) • E ^ 3 + (19215 / 64 : ℚ) • (E * p ^ 4) -
          (253045 / 96 : ℚ) • (E * p ^ 2) + (842909 / 192 : ℚ) • E
      | _ => 0 := by
  fin_cases n <;> simp only [← Int.ofNat_eq_natCast, dwGbarOfEPoly, evalPoly2_eq_hom, map_add,
    map_sub, map_mul, map_pow, map_one, map_zero, evalPoly2Hom_smul_rat, evalPoly2Hom_X,
    evalPoly2Hom_C_polyParamP]

/-- Evaluation of the triple-well bion action coefficient `Ḡ_{-1}(E)` over any `ℚ`-algebra. -/
theorem twGbarOfEPoly_eval_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) :
    evalPoly2 E p (twGbarOfEPoly (-1)) = (1 / 4 : ℚ) • (1 : R) := by
  rw [show twGbarOfEPoly (-1) = C (C (1 / 4 : ℚ)) from rfl, evalPoly2_eq_hom, evalPoly2Hom_C_C]

/-- Explicit evaluation of triple-well `Ḡ_n(E)` (`0 ≤ n ≤ 4`) over any `ℚ`-algebra. -/
theorem twGbarOfEPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (E p : R) (n : Fin 5) :
    evalPoly2 E p (twGbarOfEPoly n.1) = match n.1 with
      | 0 => 0
      | 1 => (36 : ℚ) • E ^ 2 - (9 / 8 : ℚ) • p ^ 2 + (21 / 8 : ℚ) • 1
      | 2 => (852 : ℚ) • E ^ 3 - (207 / 4 : ℚ) • (E * p ^ 2) + (519 / 4 : ℚ) • E -
          (21 / 16 : ℚ) • p ^ 3 + (21 / 16 : ℚ) • p
      | 3 => (25536 : ℚ) • E ^ 4 - (2106 : ℚ) • (E ^ 2 * p ^ 2) + (6606 : ℚ) • E ^ 2 -
          (78 : ℚ) • (E * p ^ 3) + (78 : ℚ) • (E * p) + (531 / 32 : ℚ) • p ^ 4 -
          (2043 / 16 : ℚ) • p ^ 2 + (5139 / 32 : ℚ) • 1
      | 4 => (875304 : ℚ) • E ^ 5 - (90603 : ℚ) • (E ^ 3 * p ^ 2) + (344475 : ℚ) • E ^ 3 -
          (15237 / 4 : ℚ) • (E ^ 2 * p ^ 3) + (15237 / 4 : ℚ) • (E ^ 2 * p) +
          (49653 / 32 : ℚ) • (E * p ^ 4) - (222669 / 16 : ℚ) • (E * p ^ 2) +
          (750501 / 32 : ℚ) • E + (6633 / 128 : ℚ) • p ^ 5 - (22599 / 64 : ℚ) • p ^ 3 +
          (38565 / 128 : ℚ) • p
      | _ => 0 := by
  fin_cases n <;> simp only [← Int.ofNat_eq_natCast, twGbarOfEPoly, evalPoly2_eq_hom, map_add,
    map_sub, map_mul, map_pow, map_one, map_zero, evalPoly2Hom_smul_rat, evalPoly2Hom_X,
    evalPoly2Hom_C_polyParamP]

/-- Evaluation of the double-well bion action coefficient `Ḡ_{-1}(F̄)` over any `ℚ`-algebra. -/
theorem dwGbarOfFbarPoly_eval_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (Fbar p : R) :
    evalPoly2 Fbar p (dwGbarOfFbarPoly (-1)) = (1 / 3 : ℚ) • (1 : R) := by
  rw [show dwGbarOfFbarPoly (-1) = C (C (1 / 3 : ℚ)) from rfl, evalPoly2_eq_hom, evalPoly2Hom_C_C]

/-- Explicit evaluation of double-well `Ḡ_n(F̄)` (`0 ≤ n ≤ 4`) over any `ℚ`-algebra. -/
theorem dwGbarOfFbarPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (Fbar p : R) (n : Fin 5) :
    evalPoly2 Fbar p (dwGbarOfFbarPoly n.1) = match n.1 with
      | 0 => 0
      | 1 => (17 : ℚ) • Fbar ^ 2 - (3 / 4 : ℚ) • p ^ 2 + (19 / 12 : ℚ) • 1
      | 2 => (-125 : ℚ) • Fbar ^ 3 + (43 / 4 : ℚ) • (Fbar * p ^ 2) - (153 / 4 : ℚ) • Fbar
      | 3 => (17815 / 12 : ℚ) • Fbar ^ 4 - (1485 / 8 : ℚ) • (Fbar ^ 2 * p ^ 2) +
          (23405 / 24 : ℚ) • Fbar ^ 2 + (101 / 64 : ℚ) • p ^ 4 - (821 / 32 : ℚ) • p ^ 2 +
          (22709 / 576 : ℚ) • 1
      | 4 => (-87549 / 4 : ℚ) • Fbar ^ 5 + (7105 / 2 : ℚ) • (Fbar ^ 3 * p ^ 2) -
          (50715 / 2 : ℚ) • Fbar ^ 3 - (4775 / 64 : ℚ) • (Fbar * p ^ 4) +
          (47675 / 32 : ℚ) • (Fbar * p ^ 2) - (217663 / 64 : ℚ) • Fbar
      | _ => 0 := by
  fin_cases n <;> simp only [← Int.ofNat_eq_natCast, dwGbarOfFbarPoly, evalPoly2_eq_hom, map_add,
    map_sub, map_mul, map_pow, map_one, map_zero, evalPoly2Hom_smul_rat, evalPoly2Hom_X,
    evalPoly2Hom_C_polyParamP]

/-- Evaluation of the triple-well bion action coefficient `Ḡ_{-1}(F̄)` over any `ℚ`-algebra. -/
theorem twGbarOfFbarPoly_eval_neg_one {R : Type*} [CommRing R] [Algebra ℚ R] (Fbar p : R) :
    evalPoly2 Fbar p (twGbarOfFbarPoly (-1)) = (1 / 4 : ℚ) • (1 : R) := by
  rw [show twGbarOfFbarPoly (-1) = C (C (1 / 4 : ℚ)) from rfl, evalPoly2_eq_hom, evalPoly2Hom_C_C]

/-- Explicit evaluation of triple-well `Ḡ_n(F̄)` (`0 ≤ n ≤ 4`) over any `ℚ`-algebra. -/
theorem twGbarOfFbarPoly_eval {R : Type*} [CommRing R] [Algebra ℚ R] (Fbar p : R) (n : Fin 5) :
    evalPoly2 Fbar p (twGbarOfFbarPoly n.1) = match n.1 with
      | 0 => 0
      | 1 => (36 : ℚ) • Fbar ^ 2 - (9 / 8 : ℚ) • p ^ 2 + (21 / 8 : ℚ) • 1
      | 2 => (-420 : ℚ) • Fbar ^ 3 + (99 / 4 : ℚ) • (Fbar * p ^ 2) - (411 / 4 : ℚ) • Fbar -
          (21 / 16 : ℚ) • p ^ 3 + (21 / 16 : ℚ) • p
      | 3 => (8040 : ℚ) • Fbar ^ 4 - (675 : ℚ) • (Fbar ^ 2 * p ^ 2) + (4275 : ℚ) • Fbar ^ 2 +
          (51 : ℚ) • (Fbar * p ^ 3) - (51 : ℚ) • (Fbar * p) + (9 / 4 : ℚ) • p ^ 4 -
          (279 / 4 : ℚ) • p ^ 2 + (117 : ℚ) • 1
      | 4 => (-192024 : ℚ) • Fbar ^ 5 + (20655 : ℚ) • (Fbar ^ 3 * p ^ 2) -
          (181575 : ℚ) • Fbar ^ 3 - (7155 / 4 : ℚ) • (Fbar ^ 2 * p ^ 3) +
          (7155 / 4 : ℚ) • (Fbar ^ 2 * p) - (6399 / 32 : ℚ) • (Fbar * p ^ 4) +
          (107055 / 16 : ℚ) • (Fbar * p ^ 2) - (547551 / 32 : ℚ) • Fbar +
          (1701 / 128 : ℚ) • p ^ 5 - (15795 / 64 : ℚ) • p ^ 3 + (29889 / 128 : ℚ) • p
      | _ => 0 := by
  fin_cases n <;> simp only [← Int.ofNat_eq_natCast, twGbarOfFbarPoly, evalPoly2_eq_hom, map_add,
    map_sub, map_mul, map_pow, map_one, map_zero, evalPoly2Hom_smul_rat, evalPoly2Hom_X,
    evalPoly2Hom_C_polyParamP]

/-! ### Formal Series Variable Change `Ḡ(E(F̄, ℏ), ℏ) = Ḡ(F̄, ℏ)` -/

/-- Agreement of the leading `ℏ⁻¹` double-well bion action under variable change. -/
theorem dwGbarOfEPoly_neg_one_eq_fbar : dwGbarOfEPoly (-1) = dwGbarOfFbarPoly (-1) := (rfl)

/-- Agreement of the leading `ℏ⁻¹` triple-well bion action under variable change. -/
theorem twGbarOfEPoly_neg_one_eq_fbar : twGbarOfEPoly (-1) = twGbarOfFbarPoly (-1) := (rfl)

/-- Substituting the double-well perturbative energy series `E(F̄, ℏ)` into `Ḡ(E, ℏ)` reproduces
`Ḡ(F̄, ℏ)` identically modulo `ℏ ^ 5`. -/
theorem dwGbar_comp_dwE_eq_mod (n : Fin 5) :
    let E : PowerSeries (Polynomial (Polynomial ℚ)) := PowerSeries.mk dwEOfFbarPoly
    composeSeriesCoeff (fun j : ℕ ↦ dwGbarOfEPoly j) E n.1 = dwGbarOfFbarPoly n.1 := by
  intro E
  have hE : ∀ k, PowerSeries.coeff k E = dwEOfFbarPoly k := fun k ↦ PowerSeries.coeff_mk k _
  fin_cases n
  · simp only [← Int.ofNat_eq_natCast, composeSeriesCoeff_apply, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self, dwGbarOfEPoly, dwGbarOfFbarPoly,
      map_zero]
  all_goals
    simp only [← Int.ofNat_eq_natCast, composeSeriesCoeff_apply, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
      dwGbarOfEPoly, dwGbarOfFbarPoly, map_add, map_sub, map_mul, map_pow, map_one, map_zero,
      evalSeriesPoly2_smul_rat, evalSeriesPoly2_C, evalSeriesPoly2_X, PowerSeries.coeff_smul,
      coeff_mul_C_pow, coeff_pow_zero, coeff_one_pow_two, coeff_one_pow_three, coeff_one_pow_four,
      coeff_two_pow_two, coeff_two_pow_three, coeff_three_pow_two, coeff_C_zero, coeff_one_zero,
      coeff_C_pow_pos Nat.one_ne_zero, coeff_C_pow_pos (OfNat.ofNat_ne_zero 2),
      coeff_C_pow_pos (OfNat.ofNat_ne_zero 3), coeff_one_pos Nat.one_ne_zero,
      coeff_one_pos (OfNat.ofNat_ne_zero 2), coeff_one_pos (OfNat.ofNat_ne_zero 3), hE]
    refine poly2_eq_of_eval_rat fun x p ↦ ?_
    simp only [evalPoly2_eq_hom, dwEOfFbarPoly_def, map_add, map_sub, map_neg, map_mul, map_pow,
      map_one, map_zero, map_ofNat, evalPoly2Hom_smul_rat, evalPoly2Hom_X,
      evalPoly2Hom_C_polyParamP, evalPoly2Hom_C_C, smul_eq_mul]
    ring

/-- Substituting the triple-well outer perturbative energy series `E_{out}(F̄, ℏ)` into `Ḡ(E, ℏ)`
reproduces `Ḡ(F̄, ℏ)` identically modulo `ℏ ^ 5`. -/
theorem twGbar_comp_twEout_eq_mod (n : Fin 5) :
    let E : PowerSeries (Polynomial (Polynomial ℚ)) := PowerSeries.mk twEoutOfFbarPoly
    composeSeriesCoeff (fun j : ℕ ↦ twGbarOfEPoly j) E n.1 = twGbarOfFbarPoly n.1 := by
  intro E
  have hE : ∀ k, PowerSeries.coeff k E = twEoutOfFbarPoly k := fun k ↦ PowerSeries.coeff_mk k _
  fin_cases n
  · simp only [← Int.ofNat_eq_natCast, composeSeriesCoeff_apply, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self, twGbarOfEPoly, twGbarOfFbarPoly,
      map_zero]
  all_goals
    simp only [← Int.ofNat_eq_natCast, composeSeriesCoeff_apply, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
      twGbarOfEPoly, twGbarOfFbarPoly, map_add, map_sub, map_mul, map_pow, map_one, map_zero,
      evalSeriesPoly2_smul_rat, evalSeriesPoly2_C, evalSeriesPoly2_X, PowerSeries.coeff_smul,
      coeff_mul_C_pow, coeff_mul_C, coeff_pow_zero, coeff_one_pow_two, coeff_one_pow_three,
      coeff_one_pow_four, coeff_two_pow_two, coeff_two_pow_three, coeff_three_pow_two,
      coeff_C_zero, coeff_one_zero, coeff_C_pow_pos Nat.one_ne_zero,
      coeff_C_pow_pos (OfNat.ofNat_ne_zero 2), coeff_C_pow_pos (OfNat.ofNat_ne_zero 3),
      coeff_C_pos Nat.one_ne_zero, coeff_C_pos (OfNat.ofNat_ne_zero 2),
      coeff_one_pos Nat.one_ne_zero, coeff_one_pos (OfNat.ofNat_ne_zero 2),
      coeff_one_pos (OfNat.ofNat_ne_zero 3), hE]
    refine poly2_eq_of_eval_rat fun x p ↦ ?_
    simp only [evalPoly2_eq_hom, twEoutOfFbarPoly_def, map_add, map_sub, map_neg, map_mul, map_pow,
      map_one, map_zero, map_ofNat, evalPoly2Hom_smul_rat, evalPoly2Hom_X,
      evalPoly2Hom_C_polyParamP, evalPoly2Hom_C_C, smul_eq_mul]
    ring

/-- Substituting the triple-well inner perturbative energy series `E_{in}(F̄, ℏ)` into `Ḡ(E, ℏ)`
reproduces `Ḡ(F̄ / 2, ℏ)` identically modulo `ℏ ^ 5`. -/
theorem twGbar_comp_twEin_two_mul_mod (n : Fin 5) :
    let E : PowerSeries (Polynomial (Polynomial ℚ)) := PowerSeries.mk twEinOfFbarPoly
    composeSeriesCoeff (fun j : ℕ ↦ twGbarOfEPoly j) E n.1 =
      (twGbarOfFbarPoly n.1).comp ((1 / 2 : ℚ) • X) := by
  have hmap : PowerSeries.map (scaleXHom (1 / 2 : ℚ)) (PowerSeries.mk twEoutOfFbarPoly) =
      PowerSeries.mk twEinOfFbarPoly := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    change (twEoutOfFbarPoly k).comp ((1 / 2 : ℚ) • X) = twEinOfFbarPoly k
    rw [← twEin_two_mul_eq_twEout k, comp_scaleX_cancel (by norm_num : (2 : ℚ) * (1 / 2) = 1)]
  rw [← twGbar_comp_twEout_eq_mod n, composeSeriesCoeff_scaleX, hmap]

/-! ### Constructive P-NP PDE Relations -/

/-- Coefficient of `ℏ ^ n` in the formal P-NP right-hand side
`(ℏ / S_B) (-c F̄ + ℏ ∂Ḡ(F̄, ℏ)/∂ℏ)` for a formal Laurent series
`Ḡ(F̄, ℏ) = G_{-1} ℏ⁻¹ + ∑_{m ≥ 0} G_m(F̄) ℏ ^ m`. -/
def pnpRhsCoeff (c S_B : ℚ) (G : ℤ → Polynomial (Polynomial ℚ)) :
    ℕ → Polynomial (Polynomial ℚ)
  | 0 => (-1 / S_B) • G (-1)
  | 1 => (-(c / S_B)) • X
  | n + 2 => (((n + 1 : ℕ) : ℚ) / S_B) • G (n + 1 : ℤ)

/-- Definitional unfolding of `pnpRhsCoeff`. -/
theorem pnpRhsCoeff_def (c S_B : ℚ) (G : ℤ → Polynomial (Polynomial ℚ)) (n : ℕ) :
    pnpRhsCoeff c S_B G n = match n with
      | 0 => (-1 / S_B) • G (-1)
      | 1 => (-(c / S_B)) • X
      | m + 2 => (((m + 1 : ℕ) : ℚ) / S_B) • G (m + 1 : ℤ) := by
  cases n with | zero => rfl | succ n => cases n <;> rfl

/-- Double-well P-NP differential equation `∂E/∂F̄ = (ℏ / S_B) (-2 F̄ + ℏ ∂Ḡ/∂ℏ)` (`S_B = 1 / 3`)
verified at every order `0 ≤ n < 5`. -/
theorem dwPNP_pde_mod (n : Fin 5) :
    Polynomial.derivative (dwEOfFbarPoly n.1) = pnpRhsCoeff 2 (1 / 3) dwGbarOfFbarPoly n.1 := by
  fin_cases n <;>
    simp only [dwEOfFbarPoly_def, pnpRhsCoeff, map_add, map_neg, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X] <;>
    refine poly2_eq_of_eval_rat fun x p ↦ ?_ <;>
    (simp only [evalPoly2_eq_hom, map_add, map_neg, map_mul, map_pow, map_one, map_zero,
      map_natCast, evalPoly2Hom_smul_rat, evalPoly2Hom_X, evalPoly2Hom_C_polyParamP,
      evalPoly2Hom_C_C];
     simp only [← evalPoly2_eq_hom, ← Nat.cast_succ, dwGbarOfFbarPoly_eval_neg_one,
      dwGbarOfFbarPoly_eval x p ⟨1, by decide⟩, dwGbarOfFbarPoly_eval x p ⟨2, by decide⟩,
      dwGbarOfFbarPoly_eval x p ⟨3, by decide⟩, smul_eq_mul];
     ring)

/-- Triple-well outer P-NP differential equation `∂E_{out}/∂F̄ = (ℏ / S_B) (-3 F̄ + ℏ ∂Ḡ/∂ℏ)`
(`S_B = 1 / 4`) verified at every order `0 ≤ n < 5`. -/
theorem twOutPNP_pde_mod (n : Fin 5) :
    Polynomial.derivative (twEoutOfFbarPoly n.1) = pnpRhsCoeff 3 (1 / 4) twGbarOfFbarPoly n.1 := by
  fin_cases n <;>
    simp only [twEoutOfFbarPoly_def, pnpRhsCoeff, map_add, map_neg, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X] <;>
    refine poly2_eq_of_eval_rat fun x p ↦ ?_ <;>
    (simp only [evalPoly2_eq_hom, map_add, map_neg, map_mul, map_pow, map_one, map_zero,
      map_natCast, evalPoly2Hom_smul_rat, evalPoly2Hom_X, evalPoly2Hom_C_polyParamP,
      evalPoly2Hom_C_C];
     simp only [← evalPoly2_eq_hom, ← Nat.cast_succ, twGbarOfFbarPoly_eval_neg_one,
      twGbarOfFbarPoly_eval x p ⟨1, by decide⟩, twGbarOfFbarPoly_eval x p ⟨2, by decide⟩,
      twGbarOfFbarPoly_eval x p ⟨3, by decide⟩, smul_eq_mul];
     ring)

/-- All-orders equivalence between the triple-well inner and outer P-NP differential equations under
the perturbative scaling relation `E_{in}(2 F̄, ℏ) = E_{out}(F̄, ℏ)` for any nonzero bion action
`S_B`. -/
theorem twPNP_in_iff_out {Ein Eout : ℕ → Polynomial (Polynomial ℚ)}
    {G : ℤ → Polynomial (Polynomial ℚ)} {S_B : ℚ} (hSB : S_B ≠ 0)
    (hrel : ∀ n : ℕ, (Ein n).comp ((2 : ℚ) • X) = Eout n) :
    (∀ n : ℕ, Polynomial.derivative (Ein n) =
        pnpRhsCoeff (3 / 2) (2 * S_B) (fun j ↦ (G j).comp ((1 / 2 : ℚ) • X)) n) ↔
      (∀ n : ℕ, Polynomial.derivative (Eout n) = pnpRhsCoeff 3 S_B G n) := by
  have hcomp : ∀ n : ℕ, (2 : ℚ) • (pnpRhsCoeff (3 / 2) (2 * S_B)
      (fun j ↦ (G j).comp ((1 / 2 : ℚ) • X)) n).comp ((2 : ℚ) • X) = pnpRhsCoeff 3 S_B G n := by
    intro n; rcases n with _ | _ | m
    · change (2 : ℚ) • scaleXHom 2 ((-1 / (2 * S_B)) • (G (-1)).comp ((1 / 2 : ℚ) • X)) = _
      rw [scaleXHom_smul_rat, smul_smul]; change _ • ((G (-1)).comp _).comp _ = (-1 / S_B) • G (-1)
      rw [comp_scaleX_cancel (by norm_num : (1 / 2 : ℚ) * 2 = 1)]; congr 1; field_simp
    · change (2 : ℚ) • scaleXHom 2 ((-((3 / 2) / (2 * S_B))) • X) = (-(3 / S_B)) • X
      rw [scaleXHom_smul_rat]
      simp only [scaleXHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.X_comp,
        smul_smul]; congr 1; field_simp
    · change (2 : ℚ) • scaleXHom 2 ((((m + 1 : ℕ) : ℚ) / (2 * S_B)) •
          (G (m + 1 : ℤ)).comp ((1 / 2 : ℚ) • X)) = _
      rw [scaleXHom_smul_rat, smul_smul]
      change _ • ((G (m + 1 : ℤ)).comp _).comp _ = (((m + 1 : ℕ) : ℚ) / S_B) • G (m + 1 : ℤ)
      rw [comp_scaleX_cancel (by norm_num : (1 / 2 : ℚ) * 2 = 1)]; congr 1; field_simp
  constructor
  · intro hin n; rw [← hrel n, derivative_comp_scaleX, hin n, hcomp n]
  · intro hout n
    have hstep := hout n; rw [← hrel n, derivative_comp_scaleX, ← hcomp n] at hstep
    have hcancel := congrArg ((1 / 2 : ℚ) • ·) hstep
    rw [smul_smul, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul, one_smul] at hcancel
    have hback := congrArg (fun P ↦ P.comp ((1 / 2 : ℚ) • X)) hcancel
    rw [comp_scaleX_cancel (by norm_num : (2 : ℚ) * (1 / 2) = 1),
      comp_scaleX_cancel (by norm_num : (2 : ℚ) * (1 / 2) = 1)] at hback; exact hback

/-- Triple-well inner P-NP differential equation
`∂E_{in}/∂F̄ = (ℏ / (2 S_B)) (-3/2 F̄ + ℏ ∂Ḡ(F̄/2, ℏ)/∂ℏ)` (`S_B = 1 / 4`) verified at every order
`0 ≤ n < 5`. -/
theorem twInPNP_pde_mod (n : Fin 5) :
    Polynomial.derivative (twEinOfFbarPoly n.1) =
      pnpRhsCoeff (3 / 2) (2 * (1 / 4))
        (fun j ↦ (twGbarOfFbarPoly j).comp ((1 / 2 : ℚ) • X)) n.1 := by
  have hiff := twPNP_in_iff_out (Ein := twEinOfFbarPoly) (Eout := twEoutOfFbarPoly)
    (G := fun j ↦ if j < 4 then twGbarOfFbarPoly j else 0) (S_B := 1 / 4) (by norm_num)
    twEin_two_mul_eq_twEout
  have hout : ∀ k : ℕ, Polynomial.derivative (twEoutOfFbarPoly k) =
      pnpRhsCoeff 3 (1 / 4) (fun j ↦ if j < 4 then twGbarOfFbarPoly j else 0) k := by
    intro k; rcases Nat.lt_or_ge k 5 with hk | hk
    · rw [twOutPNP_pde_mod ⟨k, hk⟩]; rcases k with _ | _ | m <;> simp [pnpRhsCoeff]
      simp [show (m : ℤ) + 1 < 4 by omega]
    · rcases k with _ | _ | _ | _ | _ | m; all_goals try omega
      simp [twEoutOfFbarPoly_def, pnpRhsCoeff]; omega
  rw [hiff.mpr hout n.1]; rcases n with ⟨k, hk⟩; rcases k with _ | _ | m <;> simp [pnpRhsCoeff]
  simp [show (m : ℤ) + 1 < 4 by omega]

/-- All-orders uniqueness of the non-perturbative function coefficients `G_{-1}` and `G_m`
(`m ≥ 1`) solving a P-NP differential equation for a given perturbative energy series `E` and
nonzero bion action `S_B`. -/
theorem pnp_gbar_unique {c S_B : ℚ} (hSB : S_B ≠ 0) {E : ℕ → Polynomial (Polynomial ℚ)}
    {G G' : ℤ → Polynomial (Polynomial ℚ)}
    (hG : ∀ n : ℕ, Polynomial.derivative (E n) = pnpRhsCoeff c S_B G n)
    (hG' : ∀ n : ℕ, Polynomial.derivative (E n) = pnpRhsCoeff c S_B G' n) :
    G (-1) = G' (-1) ∧ ∀ m : ℕ, 1 ≤ m → G (m : ℤ) = G' (m : ℤ) := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · have h0 : (-1 / S_B) • G (-1) = (-1 / S_B) • G' (-1) := (hG 0).symm.trans (hG' 0)
    have hc : -S_B * (-1 / S_B) = 1 := by field_simp
    simpa only [smul_smul, hc, one_smul] using congrArg ((-S_B) • ·) h0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hk : (((k + 1 : ℕ) : ℚ) / S_B) • G (k + 1 : ℤ) =
        (((k + 1 : ℕ) : ℚ) / S_B) • G' (k + 1 : ℤ) := (hG (k + 2)).symm.trans (hG' (k + 2))
    have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hc : S_B / ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) / S_B) = 1 := by field_simp
    have hres := congrArg ((S_B / ((k + 1 : ℕ) : ℚ)) • ·) hk
    rw [smul_smul, smul_smul, hc, one_smul, one_smul] at hres
    simpa only [Nat.cast_add, Nat.cast_one] using hres

end

end Papers.arxiv_2111_05922
