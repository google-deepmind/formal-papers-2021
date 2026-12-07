module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald S. Passman, "On the counterexamples
   to the unit conjecture for group rings", arXiv:2108.06570, https://arxiv.org/abs/2108.06570.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_06570.PromislowGroup
public import Papers.arxiv_2108_06570.SubgroupMatrixEmbedding
import Mathlib.Tactic.Ring

/-!
# Murray and Gardam Group-Ring Elements and Endomorphism Factorization

This module defines the group-ring elements in $\mathbb{F}_d[\mathfrak{G}]$ constructed by
Gardam ($d = 2$) and Murray (arbitrary prime $d$) together with their explicit two-sided
inverses $u'$, the three-parameter $(n, t, w)$ generalization, and Passman's Proposition 2
factorization $u = z^t \sigma_{t,w}(u_0)$ in `arXiv:2108.06570v2`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2108_06570.elemH0`, `elemP0`, `elemQ0`, `elemR0`, `elemS0`, `murrayUnit0`,
  `gardamUnit`: the base ($t = 0$, $w = 0$) unit $u_0 \in \mathbb{F}_d[\mathfrak{G}]$ and Gardam's
  unit at $d = 2$.
* `Papers.arxiv_2108_06570.elemH`, `elemP`, `elemQ`, `elemR`, `elemS`, `murrayUnit`: the
  two-parameter family $u_{t,w} \in \mathbb{F}_d[\mathfrak{G}]$ ($t, w \in \mathbb{Z}$).
* `Papers.arxiv_2108_06570.elemH0Gen`, `elemHGen`, `elemPGen`, `elemQGen`, `elemRGen`, `elemSGen`,
  `murrayUnitGen`, `murrayUnit0Gen`: the three-parameter generalized family $u_{n,t,w}$
  ($n \ge 1$, $t, w \in \mathbb{Z}$).
* `Papers.arxiv_2108_06570.elemPInvGen`, `elemQInvGen`, `elemRInvGen`, `elemSInvGen`,
  `murrayUnitInvGen`, `murrayUnit0InvGen`, `elemPInv`, `elemQInv`, `elemRInv`, `elemSInv`,
  `murrayUnitInv`, `murrayUnit0Inv`: explicit two-sided inverses $u'$ in
  $\mathbb{F}_d[\mathfrak{G}]$.
* `Papers.arxiv_2108_06570.promislowAlgEndo`, `murrayUnitGen_eq_z_pow_mul_endo_base`,
  `murrayUnit_eq_z_pow_mul_endo_base`, `murrayUnitInvGen_eq_endo_base_mul_z_pow`,
  `murrayUnitInv_eq_endo_base_mul_z_pow`: the algebra endomorphism $\sigma_{t,w}$ on
  $\mathbb{F}_d[\mathfrak{G}]$ and Passman's factorization $u = z^t \sigma_{t,w}(u_0)$.

## Source correspondence

All references are to D. S. Passman, *On the Counterexamples to the Unit Conjecture for Group
Rings*, `arXiv:2108.06570v2` (`main.tex`):
* Lines 62–66 and 89–101: `gardamUnit`, `murrayUnit`, and `murrayUnitInv`.
* Lines 145–150: base elements `elemH0`, `elemP0`, `elemQ0`, `elemR0`, `elemS0`, `murrayUnit0`.
* Lines 155–189: `promislowAlgEndo`, `murrayUnit_eq_z_pow_mul_endo_base`, and companion inverse
  factorization `murrayUnitInv_eq_endo_base_mul_z_pow`.
* Lines 194–201: generalized three-parameter family `murrayUnitGen` and
  `murrayUnitGen_eq_z_pow_mul_endo_base`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06570

/-! ### 1. Group-Ring Building Blocks and Murray/Gardam Elements -/

section Definitions

/-- The base $(t = 0, w = 0)$ characteristic polynomial factor $h_0 = (1 - z)^{d - 2}$ in
$\mathbb{F}_d[\mathfrak{G}]$. -/
noncomputable def elemH0 (d : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 - MonoidAlgebra.single genZ 1) ^ (d - 2)

/-- Definitional expansion of `elemH0`. -/
theorem elemH0_def (d : ℕ) :
    elemH0 d = (1 - MonoidAlgebra.single genZ 1) ^ (d - 2) := by
  rfl

/-- Base $(t = 0, w = 0)$ identity-coset coefficient $p_0 = (1 + x)(1 + y)(1 + z) h_0$. -/
noncomputable def elemP0 (d : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genY 1) *
    (1 + MonoidAlgebra.single genZ 1) * elemH0 d

/-- Base $(t = 0, w = 0)$ $\mathfrak{H} a$-coset coefficient $q_0$. -/
noncomputable def elemQ0 (d : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  ((1 + MonoidAlgebra.single genX 1) *
      (MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY⁻¹ 1) +
    (1 + MonoidAlgebra.single genY⁻¹ 1) * (1 + MonoidAlgebra.single genZ⁻¹ 1)) * elemH0 d

/-- Base $(t = 0, w = 0)$ $\mathfrak{H} b$-coset coefficient $r_0$. -/
noncomputable def elemR0 (d : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  ((1 + MonoidAlgebra.single genY⁻¹ 1) *
      (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) +
    (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genZ 1)) * elemH0 d

/-- Base $(t = 0, w = 0)$ $\mathfrak{H} c$-coset coefficient $s_0$. -/
noncomputable def elemS0 (d : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single genZ⁻¹ 1 +
    ((4 : MonoidAlgebra (ZMod d) PromislowGroup) + MonoidAlgebra.single genX 1 +
      MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY 1 +
      MonoidAlgebra.single genY⁻¹ 1) * elemH0 d

/-- The base Murray unit $u_0 = p_0 + q_0 a + r_0 b + s_0 c \in \mathbb{F}_d[\mathfrak{G}]$. -/
noncomputable def murrayUnit0 (d : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  elemP0 d + elemQ0 d * MonoidAlgebra.single genA 1 + elemR0 d * MonoidAlgebra.single genB 1 +
    elemS0 d * MonoidAlgebra.single genC 1

/-- Definitional expansion of `murrayUnit0`. -/
theorem murrayUnit0_def (d : ℕ) :
    murrayUnit0 d = elemP0 d + elemQ0 d * MonoidAlgebra.single genA 1 +
      elemR0 d * MonoidAlgebra.single genB 1 + elemS0 d * MonoidAlgebra.single genC 1 := by
  rfl

/-- Gardam's unit in $\mathbb{F}_2[\mathfrak{G}]$, obtained at $d = 2, t = 0, w = 0$. -/
noncomputable def gardamUnit : MonoidAlgebra (ZMod 2) PromislowGroup :=
  murrayUnit0 2

/-- Definitional expansion of `gardamUnit`. -/
theorem gardamUnit_def : gardamUnit = murrayUnit0 2 := by rfl

/-- Two-parameter $(t, w)$ factor $h = (1 - z^{1 - 2 t})^{d - 2}$ in
$\mathbb{F}_d[\mathfrak{G}]$. -/
noncomputable def elemH (d : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 - MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1) ^ (d - 2)

/-- Two-parameter identity-coset coefficient $p$. -/
noncomputable def elemP (d : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genY 1) *
    (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1) * elemH d t

/-- Two-parameter $\mathfrak{H} a$-coset coefficient $q$. -/
noncomputable def elemQ (d : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single (genZ ^ w) 1 *
    ((1 + MonoidAlgebra.single genX 1) *
        (MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY⁻¹ 1) +
      (1 + MonoidAlgebra.single genY⁻¹ 1) *
        (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1)) * elemH d t

/-- Two-parameter $\mathfrak{H} b$-coset coefficient $r$. -/
noncomputable def elemR (d : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single (genZ ^ w) 1 *
    ((1 + MonoidAlgebra.single genY⁻¹ 1) *
        (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) *
        MonoidAlgebra.single (genZ ^ t) 1 +
      (1 + MonoidAlgebra.single genX 1) *
        (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1)) *
    elemH d t

/-- Two-parameter $\mathfrak{H} c$-coset coefficient $s$. -/
noncomputable def elemS (d : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1 +
    ((4 : MonoidAlgebra (ZMod d) PromislowGroup) + MonoidAlgebra.single genX 1 +
      MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY 1 +
      MonoidAlgebra.single genY⁻¹ 1) * elemH d t

/-- Murray's two-parameter unit $u_{t,w} = p + q a + r b + s c$ in
$\mathbb{F}_d[\mathfrak{G}]$. -/
noncomputable def murrayUnit (d : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  elemP d t + elemQ d t w * MonoidAlgebra.single genA 1 +
    elemR d t w * MonoidAlgebra.single genB 1 + elemS d t * MonoidAlgebra.single genC 1

/-- Definitional expansion of `murrayUnit`. -/
theorem murrayUnit_def (d : ℕ) (t w : ℤ) :
    murrayUnit d t w = elemP d t + elemQ d t w * MonoidAlgebra.single genA 1 +
      elemR d t w * MonoidAlgebra.single genB 1 + elemS d t * MonoidAlgebra.single genC 1 := by
  rfl

/-- Generalized $(n, t = 0)$ factor $h_0^{(n)} = (1 - z)^{d - 2} \sum_{m < n} z^{m d}$. -/
noncomputable def elemH0Gen (d n : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 - MonoidAlgebra.single genZ 1) ^ (d - 2) *
    ∑ m ∈ Finset.range n, MonoidAlgebra.single (genZ ^ ((m : ℤ) * (d : ℤ))) 1

/-- Generalized $(n, t)$ factor $h^{(n)}(t) = h_0^{(n)}(z^{1 - 2 t})$. -/
noncomputable def elemHGen (d n : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 - MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1) ^ (d - 2) *
    ∑ m ∈ Finset.range n, MonoidAlgebra.single (genZ ^ ((m : ℤ) * (d : ℤ) * (1 - 2 * t))) 1

/-- Generalized three-parameter identity-coset coefficient $p^{(n)}$. -/
noncomputable def elemPGen (d n : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genY 1) *
    (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1) *
    elemHGen d n t

/-- Generalized three-parameter $\mathfrak{H} a$-coset coefficient $q^{(n)}$. -/
noncomputable def elemQGen (d n : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single (genZ ^ w) 1 *
    ((1 + MonoidAlgebra.single genX 1) *
        (MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY⁻¹ 1) +
      (1 + MonoidAlgebra.single genY⁻¹ 1) *
        (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1)) * elemHGen d n t

/-- Generalized three-parameter $\mathfrak{H} b$-coset coefficient $r^{(n)}$. -/
noncomputable def elemRGen (d n : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single (genZ ^ w) 1 *
    ((1 + MonoidAlgebra.single genY⁻¹ 1) *
        (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) *
        MonoidAlgebra.single (genZ ^ t) 1 +
      (1 + MonoidAlgebra.single genX 1) *
        (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1)) *
    elemHGen d n t

/-- Generalized three-parameter $\mathfrak{H} c$-coset coefficient $s^{(n)}$. -/
noncomputable def elemSGen (d n : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1 +
    ((4 : MonoidAlgebra (ZMod d) PromislowGroup) + MonoidAlgebra.single genX 1 +
      MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY 1 +
      MonoidAlgebra.single genY⁻¹ 1) * elemHGen d n t

/-- Generalized three-parameter unit $u_{n,t,w}$ in $\mathbb{F}_d[\mathfrak{G}]$. -/
noncomputable def murrayUnitGen (d n : ℕ) (t w : ℤ) :
    MonoidAlgebra (ZMod d) PromislowGroup :=
  elemPGen d n t + elemQGen d n t w * MonoidAlgebra.single genA 1 +
    elemRGen d n t w * MonoidAlgebra.single genB 1 +
    elemSGen d n t * MonoidAlgebra.single genC 1

/-- Base ($t = 0, w = 0$) specialization of `murrayUnitGen`. -/
noncomputable def murrayUnit0Gen (d n : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  murrayUnitGen d n 0 0

/-- Identity-coset coefficient $p'$ of the explicit inverse of `murrayUnitGen d n t w`. -/
noncomputable def elemPInvGen (d n : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  (1 + MonoidAlgebra.single genX⁻¹ 1) * (1 + MonoidAlgebra.single genY⁻¹ 1) *
    (MonoidAlgebra.single (genZ ^ (-t)) 1 + MonoidAlgebra.single (genZ ^ (t - 1)) 1) *
    elemHGen d n (1 - t)

/-- $\mathfrak{H} a$-coset coefficient $q'$ of the explicit inverse of `murrayUnitGen d n t w`. -/
noncomputable def elemQInvGen (d n : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  -(MonoidAlgebra.single genX⁻¹ 1 * elemQGen d n t w)

/-- $\mathfrak{H} b$-coset coefficient $r'$ of the explicit inverse of `murrayUnitGen d n t w`. -/
noncomputable def elemRInvGen (d n : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  -(MonoidAlgebra.single genY⁻¹ 1 * elemRGen d n t w)

/-- $\mathfrak{H} c$-coset coefficient $s'$ of the explicit inverse of `murrayUnitGen d n t w`. -/
noncomputable def elemSInvGen (d n : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.single (genZ ^ (-2 * t)) 1 +
    MonoidAlgebra.single (genZ ^ (-1 : ℤ)) 1 *
      ((4 : MonoidAlgebra (ZMod d) PromislowGroup) + MonoidAlgebra.single genX 1 +
        MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY 1 +
        MonoidAlgebra.single genY⁻¹ 1) * elemHGen d n (1 - t)

/-- Explicit two-sided inverse $u' = p' + q' a + r' b + s' c$ of `murrayUnitGen d n t w`. -/
noncomputable def murrayUnitInvGen (d n : ℕ) (t w : ℤ) :
    MonoidAlgebra (ZMod d) PromislowGroup :=
  elemPInvGen d n t + elemQInvGen d n t w * MonoidAlgebra.single genA 1 +
    elemRInvGen d n t w * MonoidAlgebra.single genB 1 +
    elemSInvGen d n t * MonoidAlgebra.single genC 1

/-- Base ($t = 0, w = 0$) specialization of `murrayUnitInvGen`. -/
noncomputable def murrayUnit0InvGen (d n : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  murrayUnitInvGen d n 0 0

/-- Identity-coset coefficient $p'$ of the explicit inverse of `murrayUnit d t w`. -/
noncomputable def elemPInv (d : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  elemPInvGen d 1 t

/-- $\mathfrak{H} a$-coset coefficient $q'$ of the explicit inverse of `murrayUnit d t w`. -/
noncomputable def elemQInv (d : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  elemQInvGen d 1 t w

/-- $\mathfrak{H} b$-coset coefficient $r'$ of the explicit inverse of `murrayUnit d t w`. -/
noncomputable def elemRInv (d : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  elemRInvGen d 1 t w

/-- $\mathfrak{H} c$-coset coefficient $s'$ of the explicit inverse of `murrayUnit d t w`. -/
noncomputable def elemSInv (d : ℕ) (t : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  elemSInvGen d 1 t

/-- Explicit two-sided inverse of `murrayUnit d t w`. -/
noncomputable def murrayUnitInv (d : ℕ) (t w : ℤ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  murrayUnitInvGen d 1 t w

/-- Explicit two-sided inverse of `murrayUnit0 d`. -/
noncomputable def murrayUnit0Inv (d : ℕ) : MonoidAlgebra (ZMod d) PromislowGroup :=
  murrayUnitInvGen d 1 0 0

theorem elemH0Gen_def (d n : ℕ) :
    elemH0Gen d n =
      (1 - MonoidAlgebra.single genZ 1) ^ (d - 2) *
        ∑ m ∈ Finset.range n, MonoidAlgebra.single (genZ ^ ((m : ℤ) * (d : ℤ))) 1 := by
  rfl

theorem elemHGen_def (d n : ℕ) (t : ℤ) :
    elemHGen d n t =
      (1 - MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1) ^ (d - 2) *
        ∑ m ∈ Finset.range n,
          MonoidAlgebra.single (genZ ^ ((m : ℤ) * (d : ℤ) * (1 - 2 * t))) 1 := by
  rfl

theorem elemPGen_def (d n : ℕ) (t : ℤ) :
    elemPGen d n t =
      (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genY 1) *
        (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1) *
        elemHGen d n t := by
  rfl

theorem elemQGen_def (d n : ℕ) (t w : ℤ) :
    elemQGen d n t w =
      MonoidAlgebra.single (genZ ^ w) 1 *
        ((1 + MonoidAlgebra.single genX 1) *
            (MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY⁻¹ 1) +
          (1 + MonoidAlgebra.single genY⁻¹ 1) *
            (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1)) * elemHGen d n t := by
  rfl

theorem elemRGen_def (d n : ℕ) (t w : ℤ) :
    elemRGen d n t w =
      MonoidAlgebra.single (genZ ^ w) 1 *
        ((1 + MonoidAlgebra.single genY⁻¹ 1) *
            (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) *
            MonoidAlgebra.single (genZ ^ t) 1 +
          (1 + MonoidAlgebra.single genX 1) *
            (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1)) *
        elemHGen d n t := by
  rfl

theorem elemSGen_def (d n : ℕ) (t : ℤ) :
    elemSGen d n t =
      MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1 +
        ((4 : MonoidAlgebra (ZMod d) PromislowGroup) + MonoidAlgebra.single genX 1 +
          MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY 1 +
          MonoidAlgebra.single genY⁻¹ 1) * elemHGen d n t := by
  rfl

theorem murrayUnitGen_def (d n : ℕ) (t w : ℤ) :
    murrayUnitGen d n t w =
      elemPGen d n t + elemQGen d n t w * MonoidAlgebra.single genA 1 +
        elemRGen d n t w * MonoidAlgebra.single genB 1 +
        elemSGen d n t * MonoidAlgebra.single genC 1 := by
  rfl

theorem murrayUnit0Gen_def (d n : ℕ) :
    murrayUnit0Gen d n = murrayUnitGen d n 0 0 := by
  rfl

theorem elemPInvGen_def (d n : ℕ) (t : ℤ) :
    elemPInvGen d n t =
      (1 + MonoidAlgebra.single genX⁻¹ 1) * (1 + MonoidAlgebra.single genY⁻¹ 1) *
        (MonoidAlgebra.single (genZ ^ (-t)) 1 + MonoidAlgebra.single (genZ ^ (t - 1)) 1) *
        elemHGen d n (1 - t) := by
  rfl

theorem elemQInvGen_def (d n : ℕ) (t w : ℤ) :
    elemQInvGen d n t w = -(MonoidAlgebra.single genX⁻¹ 1 * elemQGen d n t w) := by
  rfl

theorem elemRInvGen_def (d n : ℕ) (t w : ℤ) :
    elemRInvGen d n t w = -(MonoidAlgebra.single genY⁻¹ 1 * elemRGen d n t w) := by
  rfl

theorem elemSInvGen_def (d n : ℕ) (t : ℤ) :
    elemSInvGen d n t =
      MonoidAlgebra.single (genZ ^ (-2 * t)) 1 +
        MonoidAlgebra.single (genZ ^ (-1 : ℤ)) 1 *
          ((4 : MonoidAlgebra (ZMod d) PromislowGroup) + MonoidAlgebra.single genX 1 +
            MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY 1 +
            MonoidAlgebra.single genY⁻¹ 1) * elemHGen d n (1 - t) := by
  rfl

theorem murrayUnitInvGen_def (d n : ℕ) (t w : ℤ) :
    murrayUnitInvGen d n t w =
      elemPInvGen d n t + elemQInvGen d n t w * MonoidAlgebra.single genA 1 +
        elemRInvGen d n t w * MonoidAlgebra.single genB 1 +
        elemSInvGen d n t * MonoidAlgebra.single genC 1 := by
  rfl

theorem murrayUnit0InvGen_def (d n : ℕ) :
    murrayUnit0InvGen d n = murrayUnitInvGen d n 0 0 := by
  rfl

@[simp]
theorem elemH0Gen_one (d : ℕ) : elemH0Gen d 1 = elemH0 d := by
  simp [elemH0Gen, elemH0, ← MonoidAlgebra.one_def]

@[simp]
theorem elemHGen_one (d : ℕ) (t : ℤ) : elemHGen d 1 t = elemH d t := by
  simp [elemHGen, elemH, ← MonoidAlgebra.one_def]

@[simp]
theorem elemPGen_one (d : ℕ) (t : ℤ) : elemPGen d 1 t = elemP d t := by
  simp [elemPGen, elemP]

@[simp]
theorem elemQGen_one (d : ℕ) (t w : ℤ) : elemQGen d 1 t w = elemQ d t w := by
  simp [elemQGen, elemQ]

@[simp]
theorem elemRGen_one (d : ℕ) (t w : ℤ) : elemRGen d 1 t w = elemR d t w := by
  simp [elemRGen, elemR]

@[simp]
theorem elemSGen_one (d : ℕ) (t : ℤ) : elemSGen d 1 t = elemS d t := by
  simp [elemSGen, elemS]

@[simp]
theorem murrayUnitGen_one (d : ℕ) (t w : ℤ) : murrayUnitGen d 1 t w = murrayUnit d t w := by
  simp [murrayUnitGen, murrayUnit]

@[simp]
theorem murrayUnit0Gen_one (d : ℕ) : murrayUnit0Gen d 1 = murrayUnit0 d := by
  have hz0 : (genZ ^ (0 : ℤ)) = 1 := zpow_zero genZ
  have hz1 : (genZ ^ (1 : ℤ)) = genZ := zpow_one genZ
  have hzneg1 : (genZ ^ (-1 : ℤ)) = genZ⁻¹ := zpow_neg_one genZ
  simp [murrayUnit0Gen, murrayUnit, elemP, elemQ, elemR, elemS, elemH, murrayUnit0, elemP0,
    elemQ0, elemR0, elemS0, elemH0, hz0, hz1, hzneg1, ← MonoidAlgebra.one_def]

@[simp]
theorem murrayUnit_zero_zero (d : ℕ) : murrayUnit d 0 0 = murrayUnit0 d := by
  rw [← murrayUnitGen_one, ← murrayUnit0Gen_one]
  rfl

@[simp]
theorem elemHGen_zero (d n : ℕ) : elemHGen d n 0 = elemH0Gen d n := by
  simp [elemHGen, elemH0Gen]

@[simp]
theorem elemH_zero (d : ℕ) : elemH d 0 = elemH0 d := by
  simp [elemH, elemH0]

@[simp]
theorem elemP_zero (d : ℕ) : elemP d 0 = elemP0 d := by
  simp [elemP, elemP0, ← MonoidAlgebra.one_def]

@[simp]
theorem elemQ_zero_zero (d : ℕ) : elemQ d 0 0 = elemQ0 d := by
  simp [elemQ, elemQ0, ← MonoidAlgebra.one_def]

@[simp]
theorem elemR_zero_zero (d : ℕ) : elemR d 0 0 = elemR0 d := by
  simp [elemR, elemR0, ← MonoidAlgebra.one_def]

@[simp]
theorem elemS_zero (d : ℕ) : elemS d 0 = elemS0 d := by
  simp [elemS, elemS0]

@[simp]
theorem murrayUnitInvGen_one (d : ℕ) (t w : ℤ) :
    murrayUnitInvGen d 1 t w = murrayUnitInv d t w := by
  rfl

@[simp]
theorem murrayUnitInv_zero_zero (d : ℕ) : murrayUnitInv d 0 0 = murrayUnit0Inv d := by
  rfl

end Definitions

/-! ### 2. Group-Ring Endomorphism Factorization -/

section Proposition2

/-- The $\mathbb{F}_d$-algebra endomorphism of $\mathbb{F}_d[\mathfrak{G}]$ induced by the
injective group endomorphism `promislowEndo t w`. -/
noncomputable def promislowAlgEndo (d : ℕ) (t w : ℤ) :
    MonoidAlgebra (ZMod d) PromislowGroup →ₐ[ZMod d] MonoidAlgebra (ZMod d) PromislowGroup :=
  MonoidAlgebra.mapDomainAlgHom (ZMod d) (ZMod d) (promislowEndo t w)

@[simp]
theorem promislowAlgEndo_single (d : ℕ) (t w : ℤ) (g : PromislowGroup) (r : ZMod d) :
    promislowAlgEndo d t w (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (promislowEndo t w g) r := by
  simp [promislowAlgEndo]

/-- The group-ring endomorphism `promislowAlgEndo d t w` is injective for every `d, t, w`. -/
theorem promislowAlgEndo_injective (d : ℕ) (t w : ℤ) :
    Function.Injective (promislowAlgEndo d t w) := by
  exact MonoidAlgebra.mapDomain_injective (promislowEndo_injective t w)

/-- Applying `promislowAlgEndo d t w` sends every nontrivial unit of
$\mathbb{F}_d[\mathfrak{G}]$ to a nontrivial unit. -/
theorem IsNontrivialGroupRingUnit.promislowAlgEndo (d : ℕ) (t w : ℤ)
    {u : MonoidAlgebra (ZMod d) PromislowGroup} (hu : IsNontrivialGroupRingUnit u) :
    IsNontrivialGroupRingUnit (promislowAlgEndo d t w u) := by
  exact hu.mapDomainAlgHom (promislowEndo_injective t w)

private theorem commute_single_genZ_zpow_genX (s : ℤ) (d : ℕ) :
    Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) (MonoidAlgebra.single genX 1) := by
  change MonoidAlgebra.single (genZ ^ s) 1 * MonoidAlgebra.single genX 1 =
    MonoidAlgebra.single genX 1 * MonoidAlgebra.single (genZ ^ s) 1
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    ← (commute_genX_genZ.zpow_right s).eq]

private theorem commute_single_genZ_zpow_genXInv (s : ℤ) (d : ℕ) :
    Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) (MonoidAlgebra.single genX⁻¹ 1) := by
  change MonoidAlgebra.single (genZ ^ s) 1 * MonoidAlgebra.single genX⁻¹ 1 =
    MonoidAlgebra.single genX⁻¹ 1 * MonoidAlgebra.single (genZ ^ s) 1
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    ← (commute_genX_genZ.inv_left.zpow_right s).eq]

private theorem commute_single_genZ_zpow_genY (s : ℤ) (d : ℕ) :
    Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) (MonoidAlgebra.single genY 1) := by
  change MonoidAlgebra.single (genZ ^ s) 1 * MonoidAlgebra.single genY 1 =
    MonoidAlgebra.single genY 1 * MonoidAlgebra.single (genZ ^ s) 1
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    ← (commute_genY_genZ.zpow_right s).eq]

private theorem commute_single_genZ_zpow_genYInv (s : ℤ) (d : ℕ) :
    Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) (MonoidAlgebra.single genY⁻¹ 1) := by
  change MonoidAlgebra.single (genZ ^ s) 1 * MonoidAlgebra.single genY⁻¹ 1 =
    MonoidAlgebra.single genY⁻¹ 1 * MonoidAlgebra.single (genZ ^ s) 1
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    ← (commute_genY_genZ.inv_left.zpow_right s).eq]

private theorem commute_single_genZ_zpow_genZ_zpow (s k : ℤ) (d : ℕ) :
    Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) (MonoidAlgebra.single (genZ ^ k) 1) := by
  change MonoidAlgebra.single (genZ ^ s) 1 * MonoidAlgebra.single (genZ ^ k) 1 =
    MonoidAlgebra.single (genZ ^ k) 1 * MonoidAlgebra.single (genZ ^ s) 1
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    ← zpow_add, ← zpow_add, add_comm]

private theorem commute_single_genZ_zpow_elemHGen (s : ℤ) (d n : ℕ) (u : ℤ) :
    Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) (elemHGen d n u) := by
  have hc1 : Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d))
      (1 - MonoidAlgebra.single (genZ ^ (1 - 2 * u)) 1) :=
    (Commute.one_right _).sub_right (commute_single_genZ_zpow_genZ_zpow s _ d)
  have hc2 : Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d))
      (∑ m ∈ Finset.range n,
        MonoidAlgebra.single (genZ ^ ((m : ℤ) * (d : ℤ) * (1 - 2 * u))) 1) :=
    Commute.sum_right _ _ _ fun m _ ↦ commute_single_genZ_zpow_genZ_zpow s _ d
  exact (hc1.pow_right (d - 2)).mul_right hc2

private theorem single_genZ_zpow_mul (t₁ t₂ : ℤ) (d : ℕ) :
    MonoidAlgebra.single (genZ ^ t₁) (1 : ZMod d) * MonoidAlgebra.single (genZ ^ t₂) 1 =
      MonoidAlgebra.single (genZ ^ (t₁ + t₂)) 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, zpow_add]

private theorem promislowAlgEndo_elemH0Gen (d n : ℕ) (t w : ℤ) :
    promislowAlgEndo d t w (elemH0Gen d n) = elemHGen d n t := by
  have hz : ∀ m : ℕ,
      promislowEndo t w (genZ ^ ((m : ℤ) * (d : ℤ))) =
        genZ ^ ((m : ℤ) * (d : ℤ) * (1 - 2 * t)) := fun m ↦ by
    rw [map_zpow, promislowEndo_genZ, ← zpow_mul, mul_comm (1 - 2 * t)]
  simp only [elemH0Gen, elemHGen, map_mul, map_pow, map_sub, map_one, map_sum,
    promislowAlgEndo_single, promislowEndo_genZ, hz]

private theorem promislowAlgEndo_elemHGen_one (d n : ℕ) (t w : ℤ) :
    promislowAlgEndo d t w (elemHGen d n 1) = elemHGen d n (1 - t) := by
  have h1 : (1 - 2 * (1 : ℤ)) = -1 := by decide
  have h1t : (1 - 2 * t) * -1 = 1 - 2 * (1 - t) := by ring
  have hz : ∀ m : ℕ,
      (1 - 2 * t) * ((m : ℤ) * (d : ℤ) * -1) = (m : ℤ) * (d : ℤ) * (1 - 2 * (1 - t)) :=
    fun m ↦ by ring
  simp only [elemHGen, map_mul, map_pow, map_sub, map_one, map_sum, promislowAlgEndo_single,
    map_zpow, promislowEndo_genZ, ← zpow_mul, h1, h1t, hz]

private theorem promislowAlgEndo_elemPGen_zero (d n : ℕ) (t w : ℤ) :
    MonoidAlgebra.single (genZ ^ t) 1 * promislowAlgEndo d t w (elemPGen d n 0) =
      elemPGen d n t := by
  have hadd : t + (1 - 2 * t) = 1 - t := by ring
  have hx : Commute (MonoidAlgebra.single (genZ ^ t) (1 : ZMod d))
      (1 + MonoidAlgebra.single genX 1) :=
    (Commute.one_right _).add_right (commute_single_genZ_zpow_genX t d)
  have hy : Commute (MonoidAlgebra.single (genZ ^ t) (1 : ZMod d))
      (1 + MonoidAlgebra.single genY 1) :=
    (Commute.one_right _).add_right (commute_single_genZ_zpow_genY t d)
  have hz : MonoidAlgebra.single (genZ ^ t) (1 : ZMod d) *
      (1 + MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1) =
      MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1 := by
    rw [mul_add, mul_one, single_genZ_zpow_mul, hadd]
  have hp0 : elemPGen d n 0 =
      (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genY 1) *
        (1 + MonoidAlgebra.single genZ 1) * elemH0Gen d n := by
    simp only [elemPGen, elemHGen_zero, zpow_zero, ← MonoidAlgebra.one_def, zpow_one, sub_zero]
  rw [hp0]
  simp only [map_mul, map_add, map_one, promislowAlgEndo_single, promislowEndo_genX,
    promislowEndo_genY, promislowEndo_genZ, promislowAlgEndo_elemH0Gen]
  calc MonoidAlgebra.single (genZ ^ t) 1 *
        ((1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genY 1) *
          (1 + MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1) * elemHGen d n t)
      = (MonoidAlgebra.single (genZ ^ t) 1 * (1 + MonoidAlgebra.single genX 1)) *
          (1 + MonoidAlgebra.single genY 1) *
          (1 + MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1) * elemHGen d n t := by
        simp only [mul_assoc]
    _ = (1 + MonoidAlgebra.single genX 1) *
          (MonoidAlgebra.single (genZ ^ t) 1 * (1 + MonoidAlgebra.single genY 1)) *
          (1 + MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1) * elemHGen d n t := by
        rw [hx.eq]; simp only [mul_assoc]
    _ = (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single genY 1) *
          (MonoidAlgebra.single (genZ ^ t) 1 *
            (1 + MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1)) * elemHGen d n t := by
        rw [hy.eq]; simp only [mul_assoc]
    _ = elemPGen d n t := by rw [hz]; rfl

private theorem promislowAlgEndo_elemQGen_zero (d n : ℕ) (t w : ℤ) :
    MonoidAlgebra.single (genZ ^ t) 1 *
        (promislowAlgEndo d t w (elemQGen d n 0 0) *
          promislowAlgEndo d t w (MonoidAlgebra.single genA 1)) =
      elemQGen d n t w * MonoidAlgebra.single genA 1 := by
  have h1 : -(1 - 2 * t) = 2 * t - 1 := by ring
  have h2 : t + w + -t = w := by ring
  have hinv_z : promislowEndo t w genZ⁻¹ = genZ ^ (2 * t - 1) := by
    rw [map_inv, promislowEndo_genZ, ← zpow_neg, h1]
  have hxi : promislowEndo t w genX⁻¹ = genX⁻¹ := by rw [map_inv, promislowEndo_genX]
  have hyi : promislowEndo t w genY⁻¹ = genY⁻¹ := by rw [map_inv, promislowEndo_genY]
  have hprod :
      MonoidAlgebra.single (genZ ^ t) (1 : ZMod d) *
          MonoidAlgebra.single (promislowEndo t w genA) 1 =
        MonoidAlgebra.single (genZ ^ w) 1 * MonoidAlgebra.single genA 1 := by
    rw [promislowEndo_genA, MonoidAlgebra.single_mul_single, one_mul, ← mul_assoc, ← mul_assoc,
      ← zpow_add, ← zpow_add, h2, MonoidAlgebra.single_mul_single, one_mul]
  let qmid :=
    ((1 + MonoidAlgebra.single genX (1 : ZMod d)) *
        (MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY⁻¹ 1) +
      (1 + MonoidAlgebra.single genY⁻¹ 1) *
        (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1)) * elemHGen d n t
  have hcomm_mid : Commute (MonoidAlgebra.single (genZ ^ t) (1 : ZMod d)) qmid :=
    (((((Commute.one_right _).add_right (commute_single_genZ_zpow_genX t d)).mul_right
        ((commute_single_genZ_zpow_genXInv t d).add_right
          (commute_single_genZ_zpow_genYInv t d))).add_right
      (((Commute.one_right _).add_right (commute_single_genZ_zpow_genYInv t d)).mul_right
        ((Commute.one_right _).add_right
          (commute_single_genZ_zpow_genZ_zpow t _ d)))).mul_right
      (commute_single_genZ_zpow_elemHGen t d n t))
  have hq : promislowAlgEndo d t w (elemQGen d n 0 0) = qmid := by
    simp only [elemQGen, zpow_zero, ← MonoidAlgebra.one_def, one_mul, mul_zero, zero_sub,
      zpow_neg_one, elemHGen_zero, map_mul, map_add, map_one, promislowAlgEndo_single,
      promislowEndo_genX, hxi, hyi, hinv_z, promislowAlgEndo_elemH0Gen, qmid]
  rw [hq, promislowAlgEndo_single]
  have hcomm_w : Commute (MonoidAlgebra.single (genZ ^ w) (1 : ZMod d)) qmid :=
    (((((Commute.one_right _).add_right (commute_single_genZ_zpow_genX w d)).mul_right
        ((commute_single_genZ_zpow_genXInv w d).add_right
          (commute_single_genZ_zpow_genYInv w d))).add_right
      (((Commute.one_right _).add_right (commute_single_genZ_zpow_genYInv w d)).mul_right
        ((Commute.one_right _).add_right
          (commute_single_genZ_zpow_genZ_zpow w _ d)))).mul_right
      (commute_single_genZ_zpow_elemHGen w d n t))
  calc MonoidAlgebra.single (genZ ^ t) 1 * (qmid * MonoidAlgebra.single (promislowEndo t w genA) 1)
      = (MonoidAlgebra.single (genZ ^ t) 1 * qmid) *
          MonoidAlgebra.single (promislowEndo t w genA) 1 := by simp only [mul_assoc]
    _ = qmid * (MonoidAlgebra.single (genZ ^ t) 1 *
          MonoidAlgebra.single (promislowEndo t w genA) 1) := by
        rw [hcomm_mid.eq]; simp only [mul_assoc]
    _ = (qmid * MonoidAlgebra.single (genZ ^ w) 1) * MonoidAlgebra.single genA 1 := by
        rw [hprod]; simp only [mul_assoc]
    _ = elemQGen d n t w * MonoidAlgebra.single genA 1 := by
        rw [hcomm_w.symm.eq, elemQGen]; simp only [mul_assoc, qmid]

private theorem promislowAlgEndo_elemRGen_zero (d n : ℕ) (t w : ℤ) :
    MonoidAlgebra.single (genZ ^ t) 1 *
        (promislowAlgEndo d t w (elemRGen d n 0 0) *
          promislowAlgEndo d t w (MonoidAlgebra.single genB 1)) =
      elemRGen d n t w * MonoidAlgebra.single genB 1 := by
  have hyi : promislowEndo t w genY⁻¹ = genY⁻¹ := by rw [map_inv, promislowEndo_genY]
  have hzb : MonoidAlgebra.single (genZ ^ t) (1 : ZMod d) *
      MonoidAlgebra.single (promislowEndo t w genB) 1 =
      MonoidAlgebra.single (genZ ^ w) 1 * MonoidAlgebra.single (genZ ^ t) 1 *
        MonoidAlgebra.single genB 1 := by
    rw [promislowEndo_genB, MonoidAlgebra.single_mul_single, one_mul, ← mul_assoc, ← zpow_add,
      add_comm t w, zpow_add, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.single_mul_single, one_mul]
  let body := (1 + MonoidAlgebra.single genY⁻¹ (1 : ZMod d)) *
      (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) +
    (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1)
  have hcomm_body : ∀ s : ℤ, Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) body :=
    fun s ↦
      (((Commute.one_right _).add_right (commute_single_genZ_zpow_genYInv s d)).mul_right
          ((commute_single_genZ_zpow_genX s d).add_right
            (commute_single_genZ_zpow_genY s d))).add_right
        (((Commute.one_right _).add_right (commute_single_genZ_zpow_genX s d)).mul_right
          ((Commute.one_right _).add_right (commute_single_genZ_zpow_genZ_zpow s _ d)))
  have hadd : (1 - 2 * t) + t = 1 - t := by ring
  have hmid :
      body * MonoidAlgebra.single (genZ ^ t) 1 =
        (1 + MonoidAlgebra.single genY⁻¹ 1) *
            (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) *
            MonoidAlgebra.single (genZ ^ t) 1 +
          (1 + MonoidAlgebra.single genX 1) *
            (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1) := by
    simp only [body, add_mul, mul_assoc, one_mul, single_genZ_zpow_mul, hadd]
  have hr : promislowAlgEndo d t w (elemRGen d n 0 0) = body * elemHGen d n t := by
    simp only [elemRGen, zpow_zero, ← MonoidAlgebra.one_def, one_mul, mul_one, sub_zero, zpow_one,
      elemHGen_zero, map_mul, map_add, map_one, promislowAlgEndo_single, promislowEndo_genX,
      promislowEndo_genY, promislowEndo_genZ, hyi, promislowAlgEndo_elemH0Gen, body]
  rw [hr, promislowAlgEndo_single]
  calc MonoidAlgebra.single (genZ ^ t) 1 *
        (body * elemHGen d n t * MonoidAlgebra.single (promislowEndo t w genB) 1)
      = (MonoidAlgebra.single (genZ ^ t) 1 * body) * elemHGen d n t *
          MonoidAlgebra.single (promislowEndo t w genB) 1 := by simp only [mul_assoc]
    _ = body * (MonoidAlgebra.single (genZ ^ t) 1 * elemHGen d n t) *
          MonoidAlgebra.single (promislowEndo t w genB) 1 := by
        rw [(hcomm_body t).eq]; simp only [mul_assoc]
    _ = body * elemHGen d n t *
          (MonoidAlgebra.single (genZ ^ t) 1 *
            MonoidAlgebra.single (promislowEndo t w genB) 1) := by
        rw [(commute_single_genZ_zpow_elemHGen t d n t).eq]; simp only [mul_assoc]
    _ = body * (elemHGen d n t * MonoidAlgebra.single (genZ ^ w) 1) *
          MonoidAlgebra.single (genZ ^ t) 1 * MonoidAlgebra.single genB 1 := by
        rw [hzb]; simp only [mul_assoc]
    _ = (body * MonoidAlgebra.single (genZ ^ w) 1) * elemHGen d n t *
          MonoidAlgebra.single (genZ ^ t) 1 * MonoidAlgebra.single genB 1 := by
        rw [← (commute_single_genZ_zpow_elemHGen w d n t).eq]; simp only [mul_assoc]
    _ = MonoidAlgebra.single (genZ ^ w) 1 * body *
          (elemHGen d n t * MonoidAlgebra.single (genZ ^ t) 1) * MonoidAlgebra.single genB 1 := by
        rw [← (hcomm_body w).eq]; simp only [mul_assoc]
    _ = MonoidAlgebra.single (genZ ^ w) 1 * (body * MonoidAlgebra.single (genZ ^ t) 1) *
          elemHGen d n t * MonoidAlgebra.single genB 1 := by
        rw [(commute_single_genZ_zpow_elemHGen t d n t).symm.eq]; simp only [mul_assoc]
    _ = elemRGen d n t w * MonoidAlgebra.single genB 1 := by
        rw [hmid]; rfl

private theorem promislowAlgEndo_elemSGen_zero (d n : ℕ) (t w : ℤ) :
    MonoidAlgebra.single (genZ ^ t) 1 *
        (promislowAlgEndo d t w (elemSGen d n 0) *
          promislowAlgEndo d t w (MonoidAlgebra.single genC 1)) =
      elemSGen d n t * MonoidAlgebra.single genC 1 := by
  have h1 : -(1 - 2 * t) = 2 * t - 1 := by ring
  have hinv_z : promislowEndo t w genZ⁻¹ = genZ ^ (2 * t - 1) := by
    rw [map_inv, promislowEndo_genZ, ← zpow_neg, h1]
  have hxi : promislowEndo t w genX⁻¹ = genX⁻¹ := by rw [map_inv, promislowEndo_genX]
  have hyi : promislowEndo t w genY⁻¹ = genY⁻¹ := by rw [map_inv, promislowEndo_genY]
  have hzc : MonoidAlgebra.single (genZ ^ t) (1 : ZMod d) *
      MonoidAlgebra.single (promislowEndo t w genC) 1 = MonoidAlgebra.single genC 1 := by
    rw [promislowEndo_genC, MonoidAlgebra.single_mul_single, one_mul, ← mul_assoc, ← zpow_add,
      add_neg_cancel, zpow_zero, one_mul]
  have hcomm_s : Commute (MonoidAlgebra.single (genZ ^ t) (1 : ZMod d)) (elemSGen d n t) :=
    (commute_single_genZ_zpow_genZ_zpow t _ d).add_right
      ((((((Commute.ofNat_right _ _).add_right
              (commute_single_genZ_zpow_genX t d)).add_right
            (commute_single_genZ_zpow_genXInv t d)).add_right
          (commute_single_genZ_zpow_genY t d)).add_right
        (commute_single_genZ_zpow_genYInv t d)).mul_right
        (commute_single_genZ_zpow_elemHGen t d n t))
  have hs : promislowAlgEndo d t w (elemSGen d n 0) = elemSGen d n t := by
    have h2 : (2 * (0 : ℤ) - 1) = -1 := by decide
    simp only [elemSGen, h2, zpow_neg_one, elemHGen_zero, map_add, map_mul, map_ofNat,
      promislowAlgEndo_single, promislowEndo_genX, promislowEndo_genY, hxi, hyi, hinv_z,
      promislowAlgEndo_elemH0Gen]
  rw [hs, promislowAlgEndo_single, ← mul_assoc, hcomm_s.eq, mul_assoc, hzc]

/-- **Generalized Proposition 2**: For all `d, n : ℕ` and `t, w : ℤ`, the generalized
three-parameter Murray unit satisfies $u_{n,t,w} = z^t \sigma_{t,w}(u_{n,0,0})$. -/
theorem murrayUnitGen_eq_z_pow_mul_endo_base (d n : ℕ) (t w : ℤ) :
    murrayUnitGen d n t w =
      MonoidAlgebra.single (genZ ^ t) 1 * promislowAlgEndo d t w (murrayUnit0Gen d n) := by
  simp only [murrayUnit0Gen, murrayUnitGen, map_add, map_mul, mul_add]
  rw [promislowAlgEndo_elemPGen_zero, promislowAlgEndo_elemQGen_zero,
    promislowAlgEndo_elemRGen_zero, promislowAlgEndo_elemSGen_zero]

/-- **Proposition 2**: For all `d : ℕ` and `t, w : ℤ`, Murray's unit satisfies
$u_{t,w} = z^t \sigma_{t,w}(u_0)$. -/
theorem murrayUnit_eq_z_pow_mul_endo_base (d : ℕ) (t w : ℤ) :
    murrayUnit d t w =
      MonoidAlgebra.single (genZ ^ t) 1 * promislowAlgEndo d t w (murrayUnit0 d) := by
  simpa [murrayUnitGen_one, murrayUnit0Gen_one] using
    murrayUnitGen_eq_z_pow_mul_endo_base d 1 t w

private theorem promislowAlgEndo_elemPInvGen_zero (d n : ℕ) (t w : ℤ) :
    promislowAlgEndo d t w (elemPInvGen d n 0) * MonoidAlgebra.single (genZ ^ (-t)) 1 =
      elemPInvGen d n t := by
  have h1 : (2 * t - 1) + (-t) = t - 1 := by ring
  have h01 : (1 - (0 : ℤ)) = 1 := by decide
  have hz1 : promislowEndo t w (genZ ^ (-(0 : ℤ))) = 1 := by simp
  have hz2 : promislowEndo t w (genZ ^ ((0 : ℤ) - 1)) = genZ ^ (2 * t - 1) := by
    rw [zero_sub, zpow_neg_one, map_inv, promislowEndo_genZ, ← zpow_neg]
    congr 1; ring
  have hxi : promislowEndo t w genX⁻¹ = genX⁻¹ := by rw [map_inv, promislowEndo_genX]
  have hyi : promislowEndo t w genY⁻¹ = genY⁻¹ := by rw [map_inv, promislowEndo_genY]
  have hp :
      promislowAlgEndo d t w (elemPInvGen d n 0) =
        (1 + MonoidAlgebra.single genX⁻¹ 1) * (1 + MonoidAlgebra.single genY⁻¹ 1) *
          (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1) * elemHGen d n (1 - t) := by
    simp only [elemPInvGen, map_mul, map_add, map_one, promislowAlgEndo_single, hxi, hyi,
      hz1, hz2, MonoidAlgebra.one_def, h01, promislowAlgEndo_elemHGen_one]
  have hmid : (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1) *
      MonoidAlgebra.single (genZ ^ (-t)) (1 : ZMod d) =
      MonoidAlgebra.single (genZ ^ (-t)) 1 + MonoidAlgebra.single (genZ ^ (t - 1)) 1 := by
    rw [add_mul, one_mul, single_genZ_zpow_mul, h1]
  rw [hp]
  calc (1 + MonoidAlgebra.single genX⁻¹ 1) * (1 + MonoidAlgebra.single genY⁻¹ 1) *
        (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1) * elemHGen d n (1 - t) *
        MonoidAlgebra.single (genZ ^ (-t)) 1
      = (1 + MonoidAlgebra.single genX⁻¹ 1) * (1 + MonoidAlgebra.single genY⁻¹ 1) *
          (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1) *
          (elemHGen d n (1 - t) * MonoidAlgebra.single (genZ ^ (-t)) 1) := by
        simp only [mul_assoc]
    _ = (1 + MonoidAlgebra.single genX⁻¹ 1) * (1 + MonoidAlgebra.single genY⁻¹ 1) *
          ((1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1) *
            MonoidAlgebra.single (genZ ^ (-t)) 1) * elemHGen d n (1 - t) := by
        rw [(commute_single_genZ_zpow_elemHGen (-t) d n (1 - t)).symm.eq]; simp only [mul_assoc]
    _ = elemPInvGen d n t := by rw [hmid, elemPInvGen]

private theorem promislowAlgEndo_elemQInvGen_zero (d n : ℕ) (t w : ℤ) :
    promislowAlgEndo d t w (elemQInvGen d n 0 0) *
        (promislowAlgEndo d t w (MonoidAlgebra.single genA 1) *
          MonoidAlgebra.single (genZ ^ (-t)) 1) =
      elemQInvGen d n t w * MonoidAlgebra.single genA 1 := by
  have h1 : -(1 - 2 * t) = 2 * t - 1 := by ring
  have hinv_z : promislowEndo t w genZ⁻¹ = genZ ^ (2 * t - 1) := by
    rw [map_inv, promislowEndo_genZ, ← zpow_neg, h1]
  have hxi : promislowEndo t w genX⁻¹ = genX⁻¹ := by rw [map_inv, promislowEndo_genX]
  have hyi : promislowEndo t w genY⁻¹ = genY⁻¹ := by rw [map_inv, promislowEndo_genY]
  have hg : genZ ^ w * genZ ^ (-t) * genA * genZ ^ (-t) = genZ ^ w * genA := by
    calc genZ ^ w * genZ ^ (-t) * genA * genZ ^ (-t)
        = genZ ^ w * genZ ^ (-t) * (genA * genZ ^ (-t)) := by simp only [mul_assoc]
      _ = genZ ^ w * (genZ ^ (-t) * genZ ^ t) * genA := by
          rw [genA_mul_genZ_zpow, neg_neg]; simp only [mul_assoc]
      _ = genZ ^ w * genA := by rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hprod :
      promislowAlgEndo d t w (MonoidAlgebra.single genA 1) *
          MonoidAlgebra.single (genZ ^ (-t)) (1 : ZMod d) =
        MonoidAlgebra.single (genZ ^ w) 1 * MonoidAlgebra.single genA 1 := by
    rw [promislowAlgEndo_single, promislowEndo_genA, MonoidAlgebra.single_mul_single, one_mul,
      hg, MonoidAlgebra.single_mul_single, one_mul]
  let qmid :=
    ((1 + MonoidAlgebra.single genX (1 : ZMod d)) *
        (MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY⁻¹ 1) +
      (1 + MonoidAlgebra.single genY⁻¹ 1) *
        (1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1)) * elemHGen d n t
  have hcomm_mid : Commute (MonoidAlgebra.single (genZ ^ w) (1 : ZMod d)) qmid :=
    (((((Commute.one_right _).add_right (commute_single_genZ_zpow_genX w d)).mul_right
        ((commute_single_genZ_zpow_genXInv w d).add_right
          (commute_single_genZ_zpow_genYInv w d))).add_right
      (((Commute.one_right _).add_right (commute_single_genZ_zpow_genYInv w d)).mul_right
        ((Commute.one_right _).add_right
          (commute_single_genZ_zpow_genZ_zpow w _ d)))).mul_right
      (commute_single_genZ_zpow_elemHGen w d n t))
  have hq0 : promislowAlgEndo d t w (elemQInvGen d n 0 0) =
      -(MonoidAlgebra.single genX⁻¹ 1 * qmid) := by
    simp only [elemQInvGen, elemQGen, zpow_zero, ← MonoidAlgebra.one_def, one_mul, mul_zero,
      zero_sub, zpow_neg_one, elemHGen_zero, map_neg, map_mul, map_add, map_one,
      promislowAlgEndo_single, promislowEndo_genX, hxi, hyi, hinv_z, promislowAlgEndo_elemH0Gen,
      qmid]
  rw [hq0, hprod, elemQInvGen]
  simp only [neg_mul]
  congr 1
  calc MonoidAlgebra.single genX⁻¹ 1 * qmid *
        (MonoidAlgebra.single (genZ ^ w) 1 * MonoidAlgebra.single genA 1)
      = MonoidAlgebra.single genX⁻¹ 1 *
          (qmid * MonoidAlgebra.single (genZ ^ w) 1) * MonoidAlgebra.single genA 1 := by
        simp only [mul_assoc]
    _ = (MonoidAlgebra.single genX⁻¹ 1 * MonoidAlgebra.single (genZ ^ w) 1) *
          qmid * MonoidAlgebra.single genA 1 := by
        rw [← hcomm_mid.eq]; simp only [mul_assoc]
    _ = MonoidAlgebra.single genX⁻¹ 1 * elemQGen d n t w * MonoidAlgebra.single genA 1 := by
        rw [elemQGen]; simp only [mul_assoc, qmid]

private theorem promislowAlgEndo_elemRInvGen_zero (d n : ℕ) (t w : ℤ) :
    promislowAlgEndo d t w (elemRInvGen d n 0 0) *
        (promislowAlgEndo d t w (MonoidAlgebra.single genB 1) *
          MonoidAlgebra.single (genZ ^ (-t)) 1) =
      elemRInvGen d n t w * MonoidAlgebra.single genB 1 := by
  have hyi : promislowEndo t w genY⁻¹ = genY⁻¹ := by rw [map_inv, promislowEndo_genY]
  have hg : genZ ^ w * genB * genZ ^ (-t) = genZ ^ w * genZ ^ t * genB := by
    calc genZ ^ w * genB * genZ ^ (-t)
        = genZ ^ w * (genB * genZ ^ (-t)) := by simp only [mul_assoc]
      _ = genZ ^ w * genZ ^ t * genB := by rw [genB_mul_genZ_zpow, neg_neg]; simp only [mul_assoc]
  have hprod :
      promislowAlgEndo d t w (MonoidAlgebra.single genB 1) *
          MonoidAlgebra.single (genZ ^ (-t)) (1 : ZMod d) =
        MonoidAlgebra.single (genZ ^ w) 1 * MonoidAlgebra.single (genZ ^ t) 1 *
          MonoidAlgebra.single genB 1 := by
    rw [promislowAlgEndo_single, promislowEndo_genB, MonoidAlgebra.single_mul_single, one_mul,
      hg, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_mul_single, one_mul]
  let body := (1 + MonoidAlgebra.single genY⁻¹ (1 : ZMod d)) *
      (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) +
    (1 + MonoidAlgebra.single genX 1) * (1 + MonoidAlgebra.single (genZ ^ (1 - 2 * t)) 1)
  have hcomm_body : ∀ s : ℤ, Commute (MonoidAlgebra.single (genZ ^ s) (1 : ZMod d)) body :=
    fun s ↦
      (((Commute.one_right _).add_right (commute_single_genZ_zpow_genYInv s d)).mul_right
          ((commute_single_genZ_zpow_genX s d).add_right
            (commute_single_genZ_zpow_genY s d))).add_right
        (((Commute.one_right _).add_right (commute_single_genZ_zpow_genX s d)).mul_right
          ((Commute.one_right _).add_right (commute_single_genZ_zpow_genZ_zpow s _ d)))
  have hadd : (1 - 2 * t) + t = 1 - t := by ring
  have hmid :
      body * MonoidAlgebra.single (genZ ^ t) 1 =
        (1 + MonoidAlgebra.single genY⁻¹ 1) *
            (MonoidAlgebra.single genX 1 + MonoidAlgebra.single genY 1) *
            MonoidAlgebra.single (genZ ^ t) 1 +
          (1 + MonoidAlgebra.single genX 1) *
            (MonoidAlgebra.single (genZ ^ t) 1 + MonoidAlgebra.single (genZ ^ (1 - t)) 1) := by
    simp only [body, add_mul, mul_assoc, one_mul, single_genZ_zpow_mul, hadd]
  have hr0 : promislowAlgEndo d t w (elemRInvGen d n 0 0) =
      -(MonoidAlgebra.single genY⁻¹ 1 * (body * elemHGen d n t)) := by
    simp only [elemRInvGen, elemRGen, zpow_zero, ← MonoidAlgebra.one_def, one_mul, mul_one,
      sub_zero, zpow_one, elemHGen_zero, map_neg, map_mul, map_add, map_one,
      promislowAlgEndo_single, promislowEndo_genX, promislowEndo_genY, promislowEndo_genZ, hyi,
      promislowAlgEndo_elemH0Gen, body]
  rw [hr0, hprod, elemRInvGen]
  simp only [neg_mul]
  congr 1
  calc MonoidAlgebra.single genY⁻¹ 1 * (body * elemHGen d n t) *
        (MonoidAlgebra.single (genZ ^ w) 1 * MonoidAlgebra.single (genZ ^ t) 1 *
          MonoidAlgebra.single genB 1)
      = MonoidAlgebra.single genY⁻¹ 1 *
          (body * (elemHGen d n t * MonoidAlgebra.single (genZ ^ w) 1)) *
          MonoidAlgebra.single (genZ ^ t) 1 * MonoidAlgebra.single genB 1 := by
        simp only [mul_assoc]
    _ = MonoidAlgebra.single genY⁻¹ 1 *
          ((body * MonoidAlgebra.single (genZ ^ w) 1) * elemHGen d n t) *
          MonoidAlgebra.single (genZ ^ t) 1 * MonoidAlgebra.single genB 1 := by
        rw [← (commute_single_genZ_zpow_elemHGen w d n t).eq]; simp only [mul_assoc]
    _ = MonoidAlgebra.single genY⁻¹ 1 *
          (MonoidAlgebra.single (genZ ^ w) 1 * body *
            (elemHGen d n t * MonoidAlgebra.single (genZ ^ t) 1)) *
          MonoidAlgebra.single genB 1 := by
        rw [← (hcomm_body w).eq]; simp only [mul_assoc]
    _ = MonoidAlgebra.single genY⁻¹ 1 *
          (MonoidAlgebra.single (genZ ^ w) 1 * (body * MonoidAlgebra.single (genZ ^ t) 1) *
            elemHGen d n t) * MonoidAlgebra.single genB 1 := by
        rw [(commute_single_genZ_zpow_elemHGen t d n t).symm.eq]; simp only [mul_assoc]
    _ = MonoidAlgebra.single genY⁻¹ 1 * elemRGen d n t w * MonoidAlgebra.single genB 1 := by
        rw [hmid]; rfl

private theorem promislowAlgEndo_elemSInvGen_zero (d n : ℕ) (t w : ℤ) :
    promislowAlgEndo d t w (elemSInvGen d n 0) *
        (promislowAlgEndo d t w (MonoidAlgebra.single genC 1) *
          MonoidAlgebra.single (genZ ^ (-t)) 1) =
      elemSInvGen d n t * MonoidAlgebra.single genC 1 := by
  have h1 : -(1 - 2 * t) = 2 * t - 1 := by ring
  have h2t : -t + -t = -2 * t := by ring
  have hexp : (2 * t - 1) + (-2 * t) = -1 := by ring
  have hxi : promislowEndo t w genX⁻¹ = genX⁻¹ := by rw [map_inv, promislowEndo_genX]
  have hyi : promislowEndo t w genY⁻¹ = genY⁻¹ := by rw [map_inv, promislowEndo_genY]
  have hzi : promislowEndo t w genZ⁻¹ = genZ ^ (2 * t - 1) := by
    rw [map_inv, promislowEndo_genZ, ← zpow_neg, h1]
  have hprod :
      promislowAlgEndo d t w (MonoidAlgebra.single genC 1) *
          MonoidAlgebra.single (genZ ^ (-t)) (1 : ZMod d) =
        MonoidAlgebra.single (genZ ^ (-2 * t)) 1 * MonoidAlgebra.single genC 1 := by
    rw [promislowAlgEndo_single, promislowEndo_genC, MonoidAlgebra.single_mul_single, one_mul,
      mul_assoc, genC_mul_genZ_zpow, ← mul_assoc, ← zpow_add, h2t,
      MonoidAlgebra.single_mul_single, one_mul]
  let wterm :=
    ((4 : MonoidAlgebra (ZMod d) PromislowGroup) + MonoidAlgebra.single genX 1 +
      MonoidAlgebra.single genX⁻¹ 1 + MonoidAlgebra.single genY 1 +
      MonoidAlgebra.single genY⁻¹ 1) * elemHGen d n (1 - t)
  have hcomm_w : Commute wterm (MonoidAlgebra.single (genZ ^ (-2 * t)) 1) :=
    (((((Commute.ofNat_right _ _).add_right
            (commute_single_genZ_zpow_genX (-2 * t) d)).add_right
          (commute_single_genZ_zpow_genXInv (-2 * t) d)).add_right
        (commute_single_genZ_zpow_genY (-2 * t) d)).add_right
      (commute_single_genZ_zpow_genYInv (-2 * t) d)).symm.mul_left
      (commute_single_genZ_zpow_elemHGen (-2 * t) d n (1 - t)).symm
  have hs0 : promislowAlgEndo d t w (elemSInvGen d n 0) =
      1 + MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1 * wterm := by
    simp only [elemSInvGen, mul_zero, zpow_zero, zpow_neg_one, sub_zero,
      ← MonoidAlgebra.one_def, map_add, map_one, map_mul, map_ofNat, promislowAlgEndo_single,
      promislowEndo_genX, promislowEndo_genY, hxi, hyi, hzi, promislowAlgEndo_elemHGen_one,
      wterm, mul_assoc]
  rw [hs0, hprod, ← mul_assoc, add_mul, one_mul,
    mul_assoc (MonoidAlgebra.single (genZ ^ (2 * t - 1)) 1), hcomm_w.eq, ← mul_assoc,
    single_genZ_zpow_mul, hexp, elemSInvGen]
  simp only [mul_assoc, wterm]

/-- Companion Proposition 2 identity for the explicit inverse:
$u'_{n,t,w} = \sigma_{t,w}(u'_{n,0,0}) z^{-t}$. -/
theorem murrayUnitInvGen_eq_endo_base_mul_z_pow (d n : ℕ) (t w : ℤ) :
    murrayUnitInvGen d n t w =
      promislowAlgEndo d t w (murrayUnit0InvGen d n) * MonoidAlgebra.single (genZ ^ (-t)) 1 := by
  simp only [murrayUnit0InvGen, murrayUnitInvGen, map_add, map_mul, add_mul, mul_assoc]
  rw [promislowAlgEndo_elemPInvGen_zero, promislowAlgEndo_elemQInvGen_zero,
    promislowAlgEndo_elemRInvGen_zero, promislowAlgEndo_elemSInvGen_zero]

/-- Companion Proposition 2 identity for the explicit inverse at $n = 1$:
$u'_{t,w} = \sigma_{t,w}(u'_0) z^{-t}$. -/
theorem murrayUnitInv_eq_endo_base_mul_z_pow (d : ℕ) (t w : ℤ) :
    murrayUnitInv d t w =
      promislowAlgEndo d t w (murrayUnit0Inv d) * MonoidAlgebra.single (genZ ^ (-t)) 1 := by
  rw [murrayUnitInv, murrayUnit0Inv, murrayUnitInvGen_eq_endo_base_mul_z_pow]
  rfl

end Proposition2

end Papers.arxiv_2108_06570
