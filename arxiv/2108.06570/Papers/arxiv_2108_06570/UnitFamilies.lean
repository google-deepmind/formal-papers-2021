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

public import Papers.arxiv_2108_06570.MurrayUnits
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Two-Sided Invertibility, Nontriviality, and Infinite Families of Counterexamples

This module establishes two-sided invertibility in characteristic $d$, nontriviality, and
parameter injectivity for the doubly infinite Murray family $u_{t,w}$ and the triply infinite
generalized family $u_{n,t,w}$ in $\mathbb{F}_d[\mathfrak{G}]$, together with additional
nontrivial units obtained from coset-permuting automorphisms and odd-power coset-fixing
endomorphisms of $\mathfrak{G}$ (`arXiv:2108.06570v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06570.laurentHFactor`, `laurentH0`, `laurentH0Inv`,
  `laurentHFactor_mul_sq`, `laurent_cancel_poly_eq_zero`: characteristic-$d$ Laurent polynomial
  factors and fundamental cancellation identity.
* `Papers.arxiv_2108_06570.murrayUnitGen_mul_inv`, `murrayUnitInvGen_mul_self`,
  `isUnit_murrayUnitGen`, `murrayUnit_mul_inv`, `murrayUnitInv_mul_self`,
  `isUnit_murrayUnit`, `isUnit_murrayUnit0`: two-sided invertibility in $\mathbb{F}_d[\mathfrak{G}]$
  for every prime $d$.
* `Papers.arxiv_2108_06570.isNontrivialGroupRingUnit_murrayUnit0Gen`,
  `isNontrivialGroupRingUnit_murrayUnitGen`, `isNontrivialGroupRingUnit_murrayUnit`,
  `isNontrivialGroupRingUnit_murrayUnit0`, `isNontrivialGroupRingUnit_gardamUnit`: nontriviality of
  Gardam's unit ($d = 2$) and all generalized Murray units ($d$ prime, $n \ge 1$, $t, w \in
  \mathbb{Z}$).
* `Papers.arxiv_2108_06570.murrayUnitGen_injective`, `murrayUnit_injective`: injectivity of
  $(n, t, w) \mapsto u_{n,t,w}$ and $(t, w) \mapsto u_{t,w}$ (triply and doubly infinite families).
* `Papers.arxiv_2108_06570.isNontrivialGroupRingUnit_mapDomain_aut`,
  `promislowOddPowEndo_injective`,
  `isNontrivialGroupRingUnit_mapDomain_promislowOddPowEndo`: additional nontrivial units obtained
  via coset-permuting automorphisms and coset-fixing endomorphisms of $\mathfrak{G}$.

## Source correspondence

All references are to D. S. Passman, *On the Counterexamples to the Unit Conjecture for Group
Rings*, `arXiv:2108.06570v2` (`main.tex`):
* Lines 62–66 and 98–101: two-sided invertibility and nontriviality of Gardam's and Murray's
  units.
* Lines 151–153 and 174–176: doubly infinite family `murrayUnit_injective` and pushforward of
  nontrivial units along injective endomorphisms.
* Lines 191–201: coset-permuting automorphism images `isNontrivialGroupRingUnit_mapDomain_aut`,
  odd-power endomorphism images `isNontrivialGroupRingUnit_mapDomain_promislowOddPowEndo`, and the
  triply infinite family `murrayUnitGen_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06570

/-! ### 1. Two-Sided Invertibility in Characteristic $d$ -/

section Invertibility

/-- Generalized Laurent $z$-factor
$h_0^{(n)}(z^k) = (1 - z^k)^{d - 2} \sum_{m < n} z^{m d k}$ in `Laurent3 (ZMod d)`. -/
noncomputable def laurentHFactor (d n : ℕ) (k : ℤ) : Laurent3 (ZMod d) :=
  (1 - laurentMonomial (ZMod d) 0 0 k) ^ (d - 2) *
    ∑ m ∈ Finset.range n, laurentMonomial (ZMod d) 0 0 ((m : ℤ) * (d : ℤ) * k)

/-- The base Laurent factor $h_0(z) = (1 - z)^{d - 2} \sum_{m < n} z^{m d}$ in
`Laurent3 (ZMod d)`. -/
noncomputable def laurentH0 (d n : ℕ) : Laurent3 (ZMod d) :=
  laurentHFactor d n 1

/-- The inverted-variable Laurent factor
$h_0(z^{-1}) = (1 - z^{-1})^{d - 2} \sum_{m < n} z^{-m d}$ in `Laurent3 (ZMod d)`. -/
noncomputable def laurentH0Inv (d n : ℕ) : Laurent3 (ZMod d) :=
  laurentHFactor d n (-1)

private theorem laurentMonomial_z_pow (R : Type*) [CommRing R] (k : ℤ) (m : ℕ) :
    (laurentMonomial R 0 0 k) ^ m = laurentMonomial R 0 0 ((m : ℤ) * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, laurentMonomial_mul]
    simp [Nat.cast_succ, add_mul, add_comm]

/-- Key characteristic-$d$ polynomial identity in `Laurent3 (ZMod d)`:
$(1 - z^k)^2 h_0^{(n)}(z^k) = 1 - z^{n d k}$. -/
theorem laurentHFactor_mul_sq (d n : ℕ) [Fact d.Prime] (k : ℤ) :
    (1 - laurentMonomial (ZMod d) 0 0 k) ^ 2 * laurentHFactor d n k =
      1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ) * k) := by
  have hd : 2 ≤ d := (Fact.out : d.Prime).two_le
  have : CharP (Laurent3 (ZMod d)) d :=
    ⟨fun m ↦ by
      rw [← map_natCast (algebraMap (ZMod d) (Laurent3 (ZMod d))),
        map_eq_zero_iff _ (algebraMap (ZMod d) (Laurent3 (ZMod d))).injective,
        CharP.cast_eq_zero_iff (ZMod d) d]⟩
  have hchar : (1 - laurentMonomial (ZMod d) 0 0 k) ^ d =
      1 - laurentMonomial (ZMod d) 0 0 ((d : ℤ) * k) := by
    rw [sub_pow_char, one_pow, laurentMonomial_z_pow]
  calc (1 - laurentMonomial (ZMod d) 0 0 k) ^ 2 * laurentHFactor d n k
      = ((1 - laurentMonomial (ZMod d) 0 0 k) ^ 2 *
            (1 - laurentMonomial (ZMod d) 0 0 k) ^ (d - 2)) *
          ∑ m ∈ Finset.range n, laurentMonomial (ZMod d) 0 0 ((m : ℤ) * (d : ℤ) * k) := by
        simp only [laurentHFactor, mul_assoc]
    _ = (1 - laurentMonomial (ZMod d) 0 0 k) ^ d *
          ∑ m ∈ Finset.range n, (laurentMonomial (ZMod d) 0 0 ((d : ℤ) * k)) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hd]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [laurentMonomial_z_pow, mul_assoc]
    _ = (∑ m ∈ Finset.range n, (laurentMonomial (ZMod d) 0 0 ((d : ℤ) * k)) ^ m) *
          (1 - laurentMonomial (ZMod d) 0 0 ((d : ℤ) * k)) := by
        rw [hchar, mul_comm]
    _ = 1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ) * k) := by
        rw [geom_sum_mul_neg, laurentMonomial_z_pow, mul_assoc]

/-- Base characteristic-$d$ identity $(1 - z)^2 h_0(z) = 1 - z^{n d}$. -/
theorem laurentH0_mul_sq (d n : ℕ) [Fact d.Prime] :
    (1 - laurentZ (ZMod d)) ^ 2 * laurentH0 d n =
      1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ)) := by
  simpa [laurentH0, laurentZ_def] using laurentHFactor_mul_sq d n 1

/-- Inverted characteristic-$d$ identity $(1 - z^{-1})^2 h_0(z^{-1}) = 1 - z^{-n d}$. -/
theorem laurentH0Inv_mul_sq (d n : ℕ) [Fact d.Prime] :
    (1 - laurentZInv (ZMod d)) ^ 2 * laurentH0Inv d n =
      1 - laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ))) := by
  simpa [laurentH0Inv, laurentZInv_def] using laurentHFactor_mul_sq d n (-1)

private theorem one_sub_laurentZ_ne_zero (d : ℕ) [Fact d.Prime] :
    1 - laurentZ (ZMod d) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (0, 0, 1)) h
  have h1 : (1 : Laurent3 (ZMod d)).coeff (0, 0, 1) = 0 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]; simp
  have hz : (laurentZ (ZMod d)).coeff (0, 0, 1) = 1 := by
    rw [laurentZ_def, laurentMonomial_def, AddMonoidAlgebra.coeff_single]; simp
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, h1, hz, zero_sub,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, neg_eq_zero] at hc
  exact one_ne_zero hc

private theorem one_sub_laurentZInv_ne_zero (d : ℕ) [Fact d.Prime] :
    1 - laurentZInv (ZMod d) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (0, 0, -1)) h
  have h1 : (1 : Laurent3 (ZMod d)).coeff (0, 0, -1) = 0 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]; simp
  have hz : (laurentZInv (ZMod d)).coeff (0, 0, -1) = 1 := by
    rw [laurentZInv_def, laurentMonomial_def, AddMonoidAlgebra.coeff_single]; simp
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, h1, hz, zero_sub,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, neg_eq_zero] at hc
  exact one_ne_zero hc

/-- Key cancellation polynomial
$F_0 = z^{-1} h_0(z^{-1}) + z h_0(z) + (2 - z - z^{-1}) h_0(z) h_0(z^{-1})$ vanishes identically
in `Laurent3 (ZMod d)` for prime `d`. -/
theorem laurent_cancel_poly_eq_zero (d n : ℕ) [Fact d.Prime] :
    laurentZInv (ZMod d) * laurentH0Inv d n + laurentZ (ZMod d) * laurentH0 d n +
        (2 - laurentZ (ZMod d) - laurentZInv (ZMod d)) * laurentH0 d n * laurentH0Inv d n = 0 := by
  set z : Laurent3 (ZMod d) := laurentZ (ZMod d)
  set zi : Laurent3 (ZMod d) := laurentZInv (ZMod d)
  set hp : Laurent3 (ZMod d) := laurentH0 d n
  set hm : Laurent3 (ZMod d) := laurentH0Inv d n
  set F0 : Laurent3 (ZMod d) := zi * hm + z * hp + (2 - z - zi) * hp * hm
  have hzzi : z * zi = 1 := laurentZ_mul_laurentZInv (ZMod d)
  have h1 : zi * (1 - z) * (1 - zi) = -((1 - zi) ^ 2) := by
    calc zi * (1 - z) * (1 - zi) = (zi - zi * z) * (1 - zi) := by ring
      _ = (zi - 1) * (1 - zi) := by rw [mul_comm zi z, hzzi]
      _ = -((1 - zi) ^ 2) := by ring
  have h2 : z * (1 - z) * (1 - zi) = -((1 - z) ^ 2) := by
    calc z * (1 - z) * (1 - zi) = (1 - z) * (z - z * zi) := by ring
      _ = (1 - z) * (z - 1) := by rw [hzzi]
      _ = -((1 - z) ^ 2) := by ring
  have h3 : (2 - z - zi) = (1 - z) * (1 - zi) := by
    calc 2 - z - zi = 1 - z - zi + 1 := by ring
      _ = 1 - z - zi + z * zi := by rw [hzzi]
      _ = (1 - z) * (1 - zi) := by ring
  have hM :
      (1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ))) *
          (1 - laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ)))) =
        (1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ))) +
          (1 - laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ)))) := by
    have hmul : laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ)) *
        laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ))) = 1 := by
      simp
    calc (1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ))) *
          (1 - laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ))))
        = 1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ)) -
            laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ))) +
            laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ)) *
              laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ))) := by ring
      _ = (1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ))) +
            (1 - laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ)))) := by
          rw [hmul]; ring
  have hprod : (1 - z) * (1 - zi) * F0 = 0 := by
    calc (1 - z) * (1 - zi) * F0
        = (zi * (1 - z) * (1 - zi)) * hm + (z * (1 - z) * (1 - zi)) * hp +
            (2 - z - zi) * ((1 - z) * (1 - zi)) * hp * hm := by
          dsimp [F0]; ring
      _ = -((1 - zi) ^ 2 * hm) - ((1 - z) ^ 2 * hp) +
            ((1 - z) ^ 2 * hp) * ((1 - zi) ^ 2 * hm) := by
          rw [h1, h2, h3]; ring
      _ = -(1 - laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ)))) -
            (1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ))) +
            (1 - laurentMonomial (ZMod d) 0 0 ((n : ℤ) * (d : ℤ))) *
              (1 - laurentMonomial (ZMod d) 0 0 (-((n : ℤ) * (d : ℤ)))) := by
          rw [laurentH0_mul_sq, laurentH0Inv_mul_sq]
      _ = 0 := by rw [hM]; ring
  rcases mul_eq_zero.mp hprod with h12 | hF0
  · rcases mul_eq_zero.mp h12 with hz1 | hzi1
    · exact False.elim (one_sub_laurentZ_ne_zero d hz1)
    · exact False.elim (one_sub_laurentZInv_ne_zero d hzi1)
  · exact hF0

private noncomputable def laurentToPromislow (d : ℕ) :
    Laurent3 (ZMod d) →ₐ[ZMod d] MonoidAlgebra (ZMod d) PromislowGroup :=
  (MonoidAlgebra.mapDomainAlgHom (ZMod d) (ZMod d) abelianSubgroup.subtype).comp
    (AlgEquiv.toAlgHom
      { toRingEquiv := (laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm).symm
        commutes' := fun r ↦ by
          change (laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm).symm
            (algebraMap (ZMod d) (Laurent3 (ZMod d)) r) =
            algebraMap (ZMod d) (MonoidAlgebra (ZMod d) abelianSubgroup) r
          rw [RingEquiv.symm_apply_eq, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, MonoidAlgebra.one_def,
            AddMonoidAlgebra.smul_single, MonoidAlgebra.smul_single, laurent3RingEquiv_single]
          simp })

@[simp]
private theorem laurentToPromislow_single (d : ℕ) (i j k : ℤ) (r : ZMod d) :
    laurentToPromislow d (AddMonoidAlgebra.single (i, j, k) r) =
      MonoidAlgebra.single (abelianElem i j k) r := by
  have h1 : (laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm).symm
      (AddMonoidAlgebra.single (i, j, k) r) =
      MonoidAlgebra.single (abelianSubgroupEquiv (Multiplicative.ofAdd (i, j, k))) r := by
    rw [RingEquiv.symm_apply_eq, laurent3RingEquiv_single, MulEquiv.symm_apply_apply]
    rfl
  change MonoidAlgebra.mapDomainAlgHom (ZMod d) (ZMod d) abelianSubgroup.subtype
      ((laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm).symm
        (AddMonoidAlgebra.single (i, j, k) r)) = _
  rw [h1]
  simp

@[simp]
private theorem laurentToPromislow_laurentMonomial (d : ℕ) (i j k : ℤ) :
    laurentToPromislow d (laurentMonomial (ZMod d) i j k) =
      MonoidAlgebra.single (abelianElem i j k) 1 := by
  simp [laurentMonomial_def]

@[simp]
private theorem laurentToPromislow_laurentX (d : ℕ) :
    laurentToPromislow d (laurentX (ZMod d)) = MonoidAlgebra.single genX 1 := by
  simp [laurentX_def, abelianElem_one_zero_zero]

@[simp]
private theorem laurentToPromislow_laurentXInv (d : ℕ) :
    laurentToPromislow d (laurentXInv (ZMod d)) = MonoidAlgebra.single genX⁻¹ 1 := by
  have h : abelianElem (-1) 0 0 = genX⁻¹ := by simp [abelianElem_def]
  simp [laurentXInv_def, h]

@[simp]
private theorem laurentToPromislow_laurentY (d : ℕ) :
    laurentToPromislow d (laurentY (ZMod d)) = MonoidAlgebra.single genY 1 := by
  simp [laurentY_def, abelianElem_zero_one_zero]

@[simp]
private theorem laurentToPromislow_laurentYInv (d : ℕ) :
    laurentToPromislow d (laurentYInv (ZMod d)) = MonoidAlgebra.single genY⁻¹ 1 := by
  have h : abelianElem 0 (-1) 0 = genY⁻¹ := by simp [abelianElem_def]
  simp [laurentYInv_def, h]

@[simp]
private theorem laurentToPromislow_laurentZ (d : ℕ) :
    laurentToPromislow d (laurentZ (ZMod d)) = MonoidAlgebra.single genZ 1 := by
  simp [laurentZ_def, abelianElem_zero_zero_one]

@[simp]
private theorem laurentToPromislow_laurentZInv (d : ℕ) :
    laurentToPromislow d (laurentZInv (ZMod d)) = MonoidAlgebra.single genZ⁻¹ 1 := by
  have h : abelianElem 0 0 (-1) = genZ⁻¹ := by simp [abelianElem_def]
  simp [laurentZInv_def, h]

@[simp]
private theorem laurentToPromislow_laurentHFactor (d n : ℕ) (k : ℤ) :
    laurentToPromislow d (laurentHFactor d n k) =
      (1 - MonoidAlgebra.single (genZ ^ k) 1) ^ (d - 2) *
        ∑ m ∈ Finset.range n, MonoidAlgebra.single (genZ ^ ((m : ℤ) * (d : ℤ) * k)) 1 := by
  simp [laurentHFactor, abelianElem_def]

@[simp]
private theorem laurentToPromislow_laurentH0 (d n : ℕ) :
    laurentToPromislow d (laurentH0 d n) = elemH0Gen d n := by
  simp [laurentH0, elemH0Gen_def]

@[simp]
private theorem laurentToPromislow_laurentH0Inv (d n : ℕ) :
    laurentToPromislow d (laurentH0Inv d n) = elemHGen d n 1 := by
  simp [laurentH0Inv, elemHGen_def]

private def actAAddHom : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun p := (p.1, -p.2.1, -p.2.2)
  map_zero' := by simp
  map_add' p q := by ext <;> dsimp <;> ring

private def actBAddHom : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun p := (-p.1, p.2.1, -p.2.2)
  map_zero' := by simp
  map_add' p q := by ext <;> dsimp <;> ring

private def actCAddHom : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun p := (-p.1, -p.2.1, p.2.2)
  map_zero' := by simp
  map_add' p q := by ext <;> dsimp <;> ring

private noncomputable def actA (d : ℕ) : Laurent3 (ZMod d) →ₐ[ZMod d] Laurent3 (ZMod d) :=
  AddMonoidAlgebra.mapDomainAlgHom (ZMod d) (ZMod d) actAAddHom

private noncomputable def actB (d : ℕ) : Laurent3 (ZMod d) →ₐ[ZMod d] Laurent3 (ZMod d) :=
  AddMonoidAlgebra.mapDomainAlgHom (ZMod d) (ZMod d) actBAddHom

private noncomputable def actC (d : ℕ) : Laurent3 (ZMod d) →ₐ[ZMod d] Laurent3 (ZMod d) :=
  AddMonoidAlgebra.mapDomainAlgHom (ZMod d) (ZMod d) actCAddHom

@[simp] private theorem actA_single (d : ℕ) (i j k : ℤ) (r : ZMod d) :
    actA d (AddMonoidAlgebra.single (i, j, k) r) = AddMonoidAlgebra.single (i, -j, -k) r := by
  simp [actA, actAAddHom]

@[simp] private theorem actB_single (d : ℕ) (i j k : ℤ) (r : ZMod d) :
    actB d (AddMonoidAlgebra.single (i, j, k) r) = AddMonoidAlgebra.single (-i, j, -k) r := by
  simp [actB, actBAddHom]

@[simp] private theorem actC_single (d : ℕ) (i j k : ℤ) (r : ZMod d) :
    actC d (AddMonoidAlgebra.single (i, j, k) r) = AddMonoidAlgebra.single (-i, -j, k) r := by
  simp [actC, actCAddHom]

@[simp] private theorem actA_laurentX (d : ℕ) : actA d (laurentX (ZMod d)) = laurentX (ZMod d) := by
  simp [laurentX_def, laurentMonomial_def]

@[simp] private theorem actA_laurentXInv (d : ℕ) :
    actA d (laurentXInv (ZMod d)) = laurentXInv (ZMod d) := by
  simp [laurentXInv_def, laurentMonomial_def]

@[simp] private theorem actA_laurentY (d : ℕ) :
    actA d (laurentY (ZMod d)) = laurentYInv (ZMod d) := by
  simp [laurentY_def, laurentYInv_def, laurentMonomial_def]

@[simp] private theorem actA_laurentYInv (d : ℕ) :
    actA d (laurentYInv (ZMod d)) = laurentY (ZMod d) := by
  simp [laurentY_def, laurentYInv_def, laurentMonomial_def]

@[simp] private theorem actA_laurentZ (d : ℕ) :
    actA d (laurentZ (ZMod d)) = laurentZInv (ZMod d) := by
  simp [laurentZ_def, laurentZInv_def, laurentMonomial_def]

@[simp] private theorem actA_laurentZInv (d : ℕ) :
    actA d (laurentZInv (ZMod d)) = laurentZ (ZMod d) := by
  simp [laurentZ_def, laurentZInv_def, laurentMonomial_def]

@[simp] private theorem actA_laurentH0 (d n : ℕ) : actA d (laurentH0 d n) = laurentH0Inv d n := by
  simp [laurentH0, laurentH0Inv, laurentHFactor, laurentMonomial_def, mul_neg]

@[simp] private theorem actA_laurentH0Inv (d n : ℕ) :
    actA d (laurentH0Inv d n) = laurentH0 d n := by
  simp [laurentH0, laurentH0Inv, laurentHFactor, laurentMonomial_def, mul_neg]

@[simp] private theorem actB_laurentX (d : ℕ) :
    actB d (laurentX (ZMod d)) = laurentXInv (ZMod d) := by
  simp [laurentX_def, laurentXInv_def, laurentMonomial_def]

@[simp] private theorem actB_laurentXInv (d : ℕ) :
    actB d (laurentXInv (ZMod d)) = laurentX (ZMod d) := by
  simp [laurentX_def, laurentXInv_def, laurentMonomial_def]

@[simp] private theorem actB_laurentY (d : ℕ) : actB d (laurentY (ZMod d)) = laurentY (ZMod d) := by
  simp [laurentY_def, laurentMonomial_def]

@[simp] private theorem actB_laurentYInv (d : ℕ) :
    actB d (laurentYInv (ZMod d)) = laurentYInv (ZMod d) := by
  simp [laurentYInv_def, laurentMonomial_def]

@[simp] private theorem actB_laurentZ (d : ℕ) :
    actB d (laurentZ (ZMod d)) = laurentZInv (ZMod d) := by
  simp [laurentZ_def, laurentZInv_def, laurentMonomial_def]

@[simp] private theorem actB_laurentZInv (d : ℕ) :
    actB d (laurentZInv (ZMod d)) = laurentZ (ZMod d) := by
  simp [laurentZ_def, laurentZInv_def, laurentMonomial_def]

@[simp] private theorem actB_laurentH0 (d n : ℕ) : actB d (laurentH0 d n) = laurentH0Inv d n := by
  simp [laurentH0, laurentH0Inv, laurentHFactor, laurentMonomial_def, mul_neg]

@[simp] private theorem actB_laurentH0Inv (d n : ℕ) :
    actB d (laurentH0Inv d n) = laurentH0 d n := by
  simp [laurentH0, laurentH0Inv, laurentHFactor, laurentMonomial_def, mul_neg]

@[simp] private theorem actC_laurentX (d : ℕ) :
    actC d (laurentX (ZMod d)) = laurentXInv (ZMod d) := by
  simp [laurentX_def, laurentXInv_def, laurentMonomial_def]

@[simp] private theorem actC_laurentXInv (d : ℕ) :
    actC d (laurentXInv (ZMod d)) = laurentX (ZMod d) := by
  simp [laurentX_def, laurentXInv_def, laurentMonomial_def]

@[simp] private theorem actC_laurentY (d : ℕ) :
    actC d (laurentY (ZMod d)) = laurentYInv (ZMod d) := by
  simp [laurentY_def, laurentYInv_def, laurentMonomial_def]

@[simp] private theorem actC_laurentYInv (d : ℕ) :
    actC d (laurentYInv (ZMod d)) = laurentY (ZMod d) := by
  simp [laurentY_def, laurentYInv_def, laurentMonomial_def]

@[simp] private theorem actC_laurentZ (d : ℕ) : actC d (laurentZ (ZMod d)) = laurentZ (ZMod d) := by
  simp [laurentZ_def, laurentMonomial_def]

@[simp] private theorem actC_laurentZInv (d : ℕ) :
    actC d (laurentZInv (ZMod d)) = laurentZInv (ZMod d) := by
  simp [laurentZInv_def, laurentMonomial_def]

@[simp] private theorem actC_laurentH0 (d n : ℕ) : actC d (laurentH0 d n) = laurentH0 d n := by
  simp [laurentH0, laurentHFactor, laurentMonomial_def]

@[simp] private theorem actC_laurentH0Inv (d n : ℕ) :
    actC d (laurentH0Inv d n) = laurentH0Inv d n := by
  simp [laurentH0Inv, laurentHFactor, laurentMonomial_def]

private theorem genA_mul_laurentToPromislow (d : ℕ) (f : Laurent3 (ZMod d)) :
    MonoidAlgebra.single genA 1 * laurentToPromislow d f =
      laurentToPromislow d (actA d f) * MonoidAlgebra.single genA 1 := by
  induction f using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨i, j, k⟩
    simp [AddMonoidAlgebra.of_apply, actA, actAAddHom,
      MonoidAlgebra.single_mul_single, genA_mul_abelianElem]
  | add f g hf hg => simp [mul_add, add_mul, hf, hg]
  | smul r f hf =>
    have hsm : (MonoidAlgebra.single genA (1 : ZMod d)) * (r • laurentToPromislow d f) =
        r • (MonoidAlgebra.single genA (1 : ZMod d) * laurentToPromislow d f) :=
      Algebra.mul_smul_comm r _ _
    simp [map_smul, hsm, Algebra.smul_mul_assoc, hf]

private theorem genB_mul_laurentToPromislow (d : ℕ) (f : Laurent3 (ZMod d)) :
    MonoidAlgebra.single genB 1 * laurentToPromislow d f =
      laurentToPromislow d (actB d f) * MonoidAlgebra.single genB 1 := by
  induction f using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨i, j, k⟩
    simp [AddMonoidAlgebra.of_apply, actB, actBAddHom,
      MonoidAlgebra.single_mul_single, genB_mul_abelianElem]
  | add f g hf hg => simp [mul_add, add_mul, hf, hg]
  | smul r f hf =>
    have hsm : (MonoidAlgebra.single genB (1 : ZMod d)) * (r • laurentToPromislow d f) =
        r • (MonoidAlgebra.single genB (1 : ZMod d) * laurentToPromislow d f) :=
      Algebra.mul_smul_comm r _ _
    simp [map_smul, hsm, Algebra.smul_mul_assoc, hf]

private theorem genC_mul_laurentToPromislow (d : ℕ) (f : Laurent3 (ZMod d)) :
    MonoidAlgebra.single genC 1 * laurentToPromislow d f =
      laurentToPromislow d (actC d f) * MonoidAlgebra.single genC 1 := by
  induction f using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨i, j, k⟩
    simp [AddMonoidAlgebra.of_apply, actC, actCAddHom,
      MonoidAlgebra.single_mul_single, genC_mul_abelianElem]
  | add f g hf hg => simp [mul_add, add_mul, hf, hg]
  | smul r f hf =>
    have hsm : (MonoidAlgebra.single genC (1 : ZMod d)) * (r • laurentToPromislow d f) =
        r • (MonoidAlgebra.single genC (1 : ZMod d) * laurentToPromislow d f) :=
      Algebra.mul_smul_comm r _ _
    simp [map_smul, hsm, Algebra.smul_mul_assoc, hf]

private theorem mul_genA_mul_laurentToPromislow (d : ℕ) (a : MonoidAlgebra (ZMod d) PromislowGroup)
    (f : Laurent3 (ZMod d)) :
    a * MonoidAlgebra.single genA 1 * laurentToPromislow d f =
      a * laurentToPromislow d (actA d f) * MonoidAlgebra.single genA 1 := by
  rw [mul_assoc, genA_mul_laurentToPromislow, ← mul_assoc]

private theorem mul_genB_mul_laurentToPromislow (d : ℕ) (a : MonoidAlgebra (ZMod d) PromislowGroup)
    (f : Laurent3 (ZMod d)) :
    a * MonoidAlgebra.single genB 1 * laurentToPromislow d f =
      a * laurentToPromislow d (actB d f) * MonoidAlgebra.single genB 1 := by
  rw [mul_assoc, genB_mul_laurentToPromislow, ← mul_assoc]

private theorem mul_genC_mul_laurentToPromislow (d : ℕ) (a : MonoidAlgebra (ZMod d) PromislowGroup)
    (f : Laurent3 (ZMod d)) :
    a * MonoidAlgebra.single genC 1 * laurentToPromislow d f =
      a * laurentToPromislow d (actC d f) * MonoidAlgebra.single genC 1 := by
  rw [mul_assoc, genC_mul_laurentToPromislow, ← mul_assoc]

private theorem mul_genA_mul_laurentToPromislow_mul (d : ℕ)
    (a b : MonoidAlgebra (ZMod d) PromislowGroup) (f : Laurent3 (ZMod d)) :
    (a * MonoidAlgebra.single genA 1) * (laurentToPromislow d f * b) =
      a * laurentToPromislow d (actA d f) * (MonoidAlgebra.single genA 1 * b) := by
  rw [mul_assoc, ← mul_assoc (MonoidAlgebra.single genA 1), genA_mul_laurentToPromislow,
    mul_assoc, ← mul_assoc a]

private theorem mul_genB_mul_laurentToPromislow_mul (d : ℕ)
    (a b : MonoidAlgebra (ZMod d) PromislowGroup) (f : Laurent3 (ZMod d)) :
    (a * MonoidAlgebra.single genB 1) * (laurentToPromislow d f * b) =
      a * laurentToPromislow d (actB d f) * (MonoidAlgebra.single genB 1 * b) := by
  rw [mul_assoc, ← mul_assoc (MonoidAlgebra.single genB 1), genB_mul_laurentToPromislow,
    mul_assoc, ← mul_assoc a]

private theorem mul_genC_mul_laurentToPromislow_mul (d : ℕ)
    (a b : MonoidAlgebra (ZMod d) PromislowGroup) (f : Laurent3 (ZMod d)) :
    (a * MonoidAlgebra.single genC 1) * (laurentToPromislow d f * b) =
      a * laurentToPromislow d (actC d f) * (MonoidAlgebra.single genC 1 * b) := by
  rw [mul_assoc, ← mul_assoc (MonoidAlgebra.single genC 1), genC_mul_laurentToPromislow,
    mul_assoc, ← mul_assoc a]

private theorem groupRing_coset_mul (d : ℕ) (P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : Laurent3 (ZMod d)) :
    (laurentToPromislow d P₁ + laurentToPromislow d Q₁ * MonoidAlgebra.single genA 1 +
        laurentToPromislow d R₁ * MonoidAlgebra.single genB 1 +
        laurentToPromislow d S₁ * MonoidAlgebra.single genC 1) *
      (laurentToPromislow d P₂ + laurentToPromislow d Q₂ * MonoidAlgebra.single genA 1 +
        laurentToPromislow d R₂ * MonoidAlgebra.single genB 1 +
        laurentToPromislow d S₂ * MonoidAlgebra.single genC 1) =
      laurentToPromislow d (P₁ * P₂ + Q₁ * actA d Q₂ * laurentX (ZMod d) +
          R₁ * actB d R₂ * laurentY (ZMod d) + S₁ * actC d S₂ * laurentZ (ZMod d)) +
        laurentToPromislow d (P₁ * Q₂ + Q₁ * actA d P₂ +
            R₁ * actB d S₂ * laurentXInv (ZMod d) * laurentZInv (ZMod d) +
            S₁ * actC d R₂ * laurentYInv (ZMod d)) * MonoidAlgebra.single genA 1 +
        laurentToPromislow d (P₁ * R₂ + Q₁ * actA d S₂ * laurentX (ZMod d) +
            R₁ * actB d P₂ +
            S₁ * actC d Q₂ * laurentYInv (ZMod d) * laurentZ (ZMod d)) *
          MonoidAlgebra.single genB 1 +
        laurentToPromislow d (P₁ * S₂ + Q₁ * actA d R₂ +
            R₁ * actB d Q₂ * laurentXInv (ZMod d) * laurentY (ZMod d) * laurentZInv (ZMod d) +
            S₁ * actC d P₂) * MonoidAlgebra.single genC 1 := by
  let sA : MonoidAlgebra (ZMod d) PromislowGroup := MonoidAlgebra.single genA 1
  let sB : MonoidAlgebra (ZMod d) PromislowGroup := MonoidAlgebra.single genB 1
  let sC : MonoidAlgebra (ZMod d) PromislowGroup := MonoidAlgebra.single genC 1
  have haa : sA * sA = laurentToPromislow d (laurentX (ZMod d)) := by
    rw [MonoidAlgebra.single_mul_single, one_mul, genA_mul_genA, laurentToPromislow_laurentX]
  have hab : sA * sB = sC := by rw [MonoidAlgebra.single_mul_single, one_mul, genA_mul_genB]
  have hac : sA * sC = laurentToPromislow d (laurentX (ZMod d)) * sB := by
    rw [MonoidAlgebra.single_mul_single, one_mul, genA_mul_genC, laurentToPromislow_laurentX,
      MonoidAlgebra.single_mul_single, one_mul]
  have hba : sB * sA =
      laurentToPromislow d (laurentXInv (ZMod d) * laurentY (ZMod d) * laurentZInv (ZMod d)) *
        sC := by
    rw [map_mul, map_mul, laurentToPromislow_laurentXInv, laurentToPromislow_laurentY,
      laurentToPromislow_laurentZInv]
    simp only [sA, sB, sC, MonoidAlgebra.single_mul_single, one_mul, genB_mul_genA]
  have hbb : sB * sB = laurentToPromislow d (laurentY (ZMod d)) := by
    rw [MonoidAlgebra.single_mul_single, one_mul, genB_mul_genB, laurentToPromislow_laurentY]
  have hbc : sB * sC = laurentToPromislow d (laurentXInv (ZMod d) * laurentZInv (ZMod d)) * sA := by
    rw [map_mul, laurentToPromislow_laurentXInv, laurentToPromislow_laurentZInv]
    simp only [sA, sB, sC, MonoidAlgebra.single_mul_single, one_mul, genB_mul_genC]
  have hca : sC * sA = laurentToPromislow d (laurentYInv (ZMod d) * laurentZ (ZMod d)) * sB := by
    rw [map_mul, laurentToPromislow_laurentYInv, laurentToPromislow_laurentZ]
    simp only [sA, sB, sC, MonoidAlgebra.single_mul_single, one_mul, genC_mul_genA]
  have hcb : sC * sB = laurentToPromislow d (laurentYInv (ZMod d)) * sA := by
    rw [laurentToPromislow_laurentYInv]
    simp only [sA, sB, sC, MonoidAlgebra.single_mul_single, one_mul, genC_mul_genB]
  have hcc : sC * sC = laurentToPromislow d (laurentZ (ZMod d)) := by
    rw [MonoidAlgebra.single_mul_single, one_mul, genC_mul_genC, laurentToPromislow_laurentZ]
  simp only [add_mul, mul_add]
  simp only [mul_genA_mul_laurentToPromislow, mul_genB_mul_laurentToPromislow,
    mul_genC_mul_laurentToPromislow, mul_genA_mul_laurentToPromislow_mul,
    mul_genB_mul_laurentToPromislow_mul, mul_genC_mul_laurentToPromislow_mul]
  rw [haa, hab, hac, hba, hbb, hbc, hca, hcb, hcc]
  simp only [← map_mul, map_add, add_mul, ← mul_assoc]
  abel

private noncomputable def laurentP0 (d n : ℕ) : Laurent3 (ZMod d) :=
  (1 + laurentX (ZMod d)) * (1 + laurentY (ZMod d)) * (1 + laurentZ (ZMod d)) * laurentH0 d n

private noncomputable def laurentQ0 (d n : ℕ) : Laurent3 (ZMod d) :=
  ((1 + laurentX (ZMod d)) * (laurentXInv (ZMod d) + laurentYInv (ZMod d)) +
    (1 + laurentYInv (ZMod d)) * (1 + laurentZInv (ZMod d))) * laurentH0 d n
private noncomputable def laurentR0 (d n : ℕ) : Laurent3 (ZMod d) :=
  ((1 + laurentYInv (ZMod d)) * (laurentX (ZMod d) + laurentY (ZMod d)) +
    (1 + laurentX (ZMod d)) * (1 + laurentZ (ZMod d))) * laurentH0 d n
private noncomputable def laurentS0 (d n : ℕ) : Laurent3 (ZMod d) :=
  laurentZInv (ZMod d) +
    ((4 : Laurent3 (ZMod d)) + laurentX (ZMod d) + laurentXInv (ZMod d) +
      laurentY (ZMod d) + laurentYInv (ZMod d)) * laurentH0 d n
private noncomputable def laurentP0Inv (d n : ℕ) : Laurent3 (ZMod d) :=
  (1 + laurentXInv (ZMod d)) * (1 + laurentYInv (ZMod d)) * (1 + laurentZInv (ZMod d)) *
    laurentH0Inv d n
private noncomputable def laurentQ0Inv (d n : ℕ) : Laurent3 (ZMod d) :=
  -(laurentXInv (ZMod d) * laurentQ0 d n)
private noncomputable def laurentR0Inv (d n : ℕ) : Laurent3 (ZMod d) :=
  -(laurentYInv (ZMod d) * laurentR0 d n)
private noncomputable def laurentS0Inv (d n : ℕ) : Laurent3 (ZMod d) :=
  1 + laurentZInv (ZMod d) *
    ((4 : Laurent3 (ZMod d)) + laurentX (ZMod d) + laurentXInv (ZMod d) +
      laurentY (ZMod d) + laurentYInv (ZMod d)) * laurentH0Inv d n

private theorem murrayUnit0Gen_eq_laurent (d n : ℕ) :
    murrayUnit0Gen d n =
      laurentToPromislow d (laurentP0 d n) +
        laurentToPromislow d (laurentQ0 d n) * MonoidAlgebra.single genA 1 +
        laurentToPromislow d (laurentR0 d n) * MonoidAlgebra.single genB 1 +
        laurentToPromislow d (laurentS0 d n) * MonoidAlgebra.single genC 1 := by
  simp only [murrayUnit0Gen_def, murrayUnitGen_def, elemPGen_def, elemQGen_def, elemRGen_def,
    elemSGen_def, elemHGen_zero, zpow_zero, zpow_one, zpow_neg_one, mul_zero, mul_one, sub_zero,
    zero_sub, ← MonoidAlgebra.one_def, one_mul, laurentP0, laurentQ0, laurentR0, laurentS0,
    map_add, map_mul, map_one, map_ofNat, laurentToPromislow_laurentX,
    laurentToPromislow_laurentXInv, laurentToPromislow_laurentY, laurentToPromislow_laurentYInv,
    laurentToPromislow_laurentZ, laurentToPromislow_laurentZInv, laurentToPromislow_laurentH0]

private theorem murrayUnit0InvGen_eq_laurent (d n : ℕ) :
    murrayUnit0InvGen d n =
      laurentToPromislow d (laurentP0Inv d n) +
        laurentToPromislow d (laurentQ0Inv d n) * MonoidAlgebra.single genA 1 +
        laurentToPromislow d (laurentR0Inv d n) * MonoidAlgebra.single genB 1 +
        laurentToPromislow d (laurentS0Inv d n) * MonoidAlgebra.single genC 1 := by
  have hzneg0 : (genZ ^ (-0 : ℤ)) = 1 := by simp
  have h1sub0 : (1 - (0 : ℤ)) = 1 := by decide
  simp only [murrayUnit0InvGen_def, murrayUnitInvGen_def, elemPInvGen_def, elemQInvGen_def,
    elemRInvGen_def, elemSInvGen_def, elemQGen_def, elemRGen_def, elemHGen_zero, zpow_zero,
    zpow_one, zpow_neg_one, mul_zero, mul_one, zero_sub, hzneg0, h1sub0,
    ← MonoidAlgebra.one_def, one_mul, laurentP0Inv, laurentQ0Inv, laurentR0Inv, laurentS0Inv,
    laurentQ0, laurentR0, map_add, map_mul, map_neg, map_one, map_ofNat,
    laurentToPromislow_laurentX, laurentToPromislow_laurentXInv, laurentToPromislow_laurentY,
    laurentToPromislow_laurentYInv, laurentToPromislow_laurentZ, laurentToPromislow_laurentZInv,
    laurentToPromislow_laurentH0, laurentToPromislow_laurentH0Inv]

private theorem laurent_eq_of_fractionRing (d : ℕ) [Fact d.Prime] {f g : Laurent3 (ZMod d)}
    (h : algebraMap (Laurent3 (ZMod d)) (FractionRing (Laurent3 (ZMod d))) f =
      algebraMap (Laurent3 (ZMod d)) (FractionRing (Laurent3 (ZMod d))) g) : f = g :=
  IsFractionRing.injective (Laurent3 (ZMod d)) (FractionRing (Laurent3 (ZMod d))) h

private theorem laurent_mul_u0_u0Inv (d n : ℕ) [Fact d.Prime] :
    murrayUnit0Gen d n * murrayUnit0InvGen d n = 1 := by
  rw [murrayUnit0Gen_eq_laurent, murrayUnit0InvGen_eq_laurent, groupRing_coset_mul]
  let L := Laurent3 (ZMod d)
  let K := FractionRing L
  let φ : L →+* K := algebraMap L K
  have hxi : φ (laurentXInv (ZMod d)) = (φ (laurentX (ZMod d)))⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← map_mul, laurentX_mul_laurentXInv, map_one])
  have hyi : φ (laurentYInv (ZMod d)) = (φ (laurentY (ZMod d)))⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← map_mul, laurentY_mul_laurentYInv, map_one])
  have hzi : φ (laurentZInv (ZMod d)) = (φ (laurentZ (ZMod d)))⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← map_mul, laurentZ_mul_laurentZInv, map_one])
  have hxne : φ (laurentX (ZMod d)) ≠ 0 := by
    rw [← val_laurentUnitX]; exact (IsUnit.map φ (laurentUnitX (ZMod d)).isUnit).ne_zero
  have hyne : φ (laurentY (ZMod d)) ≠ 0 := by
    rw [← val_laurentUnitY]; exact (IsUnit.map φ (laurentUnitY (ZMod d)).isUnit).ne_zero
  have hzne : φ (laurentZ (ZMod d)) ≠ 0 := by
    rw [← val_laurentUnitZ]; exact (IsUnit.map φ (laurentUnitZ (ZMod d)).isUnit).ne_zero
  let F0 : L := laurentZInv (ZMod d) * laurentH0Inv d n + laurentZ (ZMod d) * laurentH0 d n +
    (2 - laurentZ (ZMod d) - laurentZInv (ZMod d)) * laurentH0 d n * laurentH0Inv d n
  have hF0 : F0 = 0 := laurent_cancel_poly_eq_zero d n
  let W : L := (4 : L) + laurentX (ZMod d) + laurentXInv (ZMod d) + laurentY (ZMod d) +
    laurentYInv (ZMod d)
  have hP : laurentP0 d n * laurentP0Inv d n + laurentQ0 d n * actA d (laurentQ0Inv d n) *
        laurentX (ZMod d) +
      laurentR0 d n * actB d (laurentR0Inv d n) * laurentY (ZMod d) +
      laurentS0 d n * actC d (laurentS0Inv d n) * laurentZ (ZMod d) = 1 + W * F0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ _
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, W, F0, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat,
      actA_laurentX, actA_laurentXInv, actA_laurentYInv, actA_laurentZInv, actA_laurentH0,
      actB_laurentX, actB_laurentY, actB_laurentYInv, actB_laurentZ, actB_laurentH0,
      actC_laurentX, actC_laurentXInv, actC_laurentY, actC_laurentYInv,
      actC_laurentZInv, actC_laurentH0Inv, hxi, hyi, hzi]
    field_simp; ring
  have hQ : laurentP0 d n * laurentQ0Inv d n + laurentQ0 d n * actA d (laurentP0Inv d n) +
      laurentR0 d n * actB d (laurentS0Inv d n) * laurentXInv (ZMod d) * laurentZInv (ZMod d) +
      laurentS0 d n * actC d (laurentR0Inv d n) * laurentYInv (ZMod d) = 0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ 0
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, map_add, map_mul, map_neg, map_one, map_zero, map_ofNat,
      actA_laurentXInv, actA_laurentYInv, actA_laurentZInv, actA_laurentH0Inv,
      actB_laurentX, actB_laurentXInv, actB_laurentY, actB_laurentYInv, actB_laurentZInv,
      actB_laurentH0Inv, actC_laurentX, actC_laurentY, actC_laurentYInv,
      actC_laurentZ, actC_laurentH0, hxi, hyi, hzi]
    field_simp; ring
  have hR : laurentP0 d n * laurentR0Inv d n +
      laurentQ0 d n * actA d (laurentS0Inv d n) * laurentX (ZMod d) +
      laurentR0 d n * actB d (laurentP0Inv d n) +
      laurentS0 d n * actC d (laurentQ0Inv d n) * laurentYInv (ZMod d) * laurentZ (ZMod d) = 0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ 0
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, map_add, map_mul, map_neg, map_one, map_zero, map_ofNat,
      actA_laurentX, actA_laurentXInv, actA_laurentY, actA_laurentYInv, actA_laurentZInv,
      actA_laurentH0Inv, actB_laurentXInv, actB_laurentYInv, actB_laurentZInv, actB_laurentH0Inv,
      actC_laurentX, actC_laurentXInv, actC_laurentYInv, actC_laurentZInv, actC_laurentH0,
      hxi, hyi, hzi]
    field_simp; ring
  have hS : laurentP0 d n * laurentS0Inv d n + laurentQ0 d n * actA d (laurentR0Inv d n) +
      laurentR0 d n * actB d (laurentQ0Inv d n) * laurentXInv (ZMod d) * laurentY (ZMod d) *
        laurentZInv (ZMod d) +
      laurentS0 d n * actC d (laurentP0Inv d n) =
      (1 + laurentX (ZMod d)) * (1 + laurentY (ZMod d)) * (1 + laurentZInv (ZMod d)) * F0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ _
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, F0, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat,
      actA_laurentX, actA_laurentY, actA_laurentYInv, actA_laurentZ, actA_laurentH0,
      actB_laurentX, actB_laurentXInv, actB_laurentYInv, actB_laurentZInv, actB_laurentH0,
      actC_laurentXInv, actC_laurentYInv, actC_laurentZInv, actC_laurentH0Inv, hxi, hyi, hzi]
    field_simp; ring
  rw [hP, hQ, hR, hS, hF0]; simp

private theorem laurent_mul_u0Inv_u0 (d n : ℕ) [Fact d.Prime] :
    murrayUnit0InvGen d n * murrayUnit0Gen d n = 1 := by
  rw [murrayUnit0InvGen_eq_laurent, murrayUnit0Gen_eq_laurent, groupRing_coset_mul]
  let L := Laurent3 (ZMod d)
  let K := FractionRing L
  let φ : L →+* K := algebraMap L K
  have hxi : φ (laurentXInv (ZMod d)) = (φ (laurentX (ZMod d)))⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← map_mul, laurentX_mul_laurentXInv, map_one])
  have hyi : φ (laurentYInv (ZMod d)) = (φ (laurentY (ZMod d)))⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← map_mul, laurentY_mul_laurentYInv, map_one])
  have hzi : φ (laurentZInv (ZMod d)) = (φ (laurentZ (ZMod d)))⁻¹ := eq_inv_of_mul_eq_one_right
    (by rw [← map_mul, laurentZ_mul_laurentZInv, map_one])
  have hxne : φ (laurentX (ZMod d)) ≠ 0 := by
    rw [← val_laurentUnitX]; exact (IsUnit.map φ (laurentUnitX (ZMod d)).isUnit).ne_zero
  have hyne : φ (laurentY (ZMod d)) ≠ 0 := by
    rw [← val_laurentUnitY]; exact (IsUnit.map φ (laurentUnitY (ZMod d)).isUnit).ne_zero
  have hzne : φ (laurentZ (ZMod d)) ≠ 0 := by
    rw [← val_laurentUnitZ]; exact (IsUnit.map φ (laurentUnitZ (ZMod d)).isUnit).ne_zero
  let F0 : L := laurentZInv (ZMod d) * laurentH0Inv d n + laurentZ (ZMod d) * laurentH0 d n +
    (2 - laurentZ (ZMod d) - laurentZInv (ZMod d)) * laurentH0 d n * laurentH0Inv d n
  have hF0 : F0 = 0 := laurent_cancel_poly_eq_zero d n
  let W : L := (4 : L) + laurentX (ZMod d) + laurentXInv (ZMod d) + laurentY (ZMod d) +
    laurentYInv (ZMod d)
  have hP : laurentP0Inv d n * laurentP0 d n + laurentQ0Inv d n * actA d (laurentQ0 d n) *
        laurentX (ZMod d) +
      laurentR0Inv d n * actB d (laurentR0 d n) * laurentY (ZMod d) +
      laurentS0Inv d n * actC d (laurentS0 d n) * laurentZ (ZMod d) = 1 + W * F0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ _
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, W, F0, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat,
      actA_laurentX, actA_laurentXInv, actA_laurentYInv, actA_laurentZInv, actA_laurentH0,
      actB_laurentX, actB_laurentY, actB_laurentYInv, actB_laurentZ, actB_laurentH0,
      actC_laurentX, actC_laurentXInv, actC_laurentY, actC_laurentYInv, actC_laurentZInv,
      actC_laurentH0, hxi, hyi, hzi]
    field_simp; ring
  have hQ : laurentP0Inv d n * laurentQ0 d n + laurentQ0Inv d n * actA d (laurentP0 d n) +
      laurentR0Inv d n * actB d (laurentS0 d n) * laurentXInv (ZMod d) * laurentZInv (ZMod d) +
      laurentS0Inv d n * actC d (laurentR0 d n) * laurentYInv (ZMod d) = 0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ 0
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, map_add, map_mul, map_neg, map_one, map_zero, map_ofNat,
      actA_laurentX, actA_laurentY, actA_laurentZ, actA_laurentH0,
      actB_laurentX, actB_laurentXInv, actB_laurentY, actB_laurentYInv, actB_laurentZInv,
      actB_laurentH0, actC_laurentX, actC_laurentY, actC_laurentYInv, actC_laurentZ,
      actC_laurentH0, hxi, hyi, hzi]
    field_simp; ring
  have hR : laurentP0Inv d n * laurentR0 d n +
      laurentQ0Inv d n * actA d (laurentS0 d n) * laurentX (ZMod d) +
      laurentR0Inv d n * actB d (laurentP0 d n) +
      laurentS0Inv d n * actC d (laurentQ0 d n) * laurentYInv (ZMod d) * laurentZ (ZMod d) = 0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ 0
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, map_add, map_mul, map_neg, map_one, map_zero, map_ofNat,
      actA_laurentX, actA_laurentXInv, actA_laurentY, actA_laurentYInv, actA_laurentZInv,
      actA_laurentH0, actB_laurentX, actB_laurentY, actB_laurentZ, actB_laurentH0,
      actC_laurentX, actC_laurentXInv, actC_laurentYInv, actC_laurentZInv, actC_laurentH0,
      hxi, hyi, hzi]
    field_simp; ring
  have hS : laurentP0Inv d n * laurentS0 d n + laurentQ0Inv d n * actA d (laurentR0 d n) +
      laurentR0Inv d n * actB d (laurentQ0 d n) * laurentXInv (ZMod d) * laurentY (ZMod d) *
        laurentZInv (ZMod d) +
      laurentS0Inv d n * actC d (laurentP0 d n) =
      (1 + laurentXInv (ZMod d)) * (1 + laurentYInv (ZMod d)) * (1 + laurentZInv (ZMod d)) *
        F0 := by
    apply laurent_eq_of_fractionRing d
    change φ _ = φ _
    simp only [laurentP0, laurentQ0, laurentR0, laurentS0, laurentP0Inv, laurentQ0Inv,
      laurentR0Inv, laurentS0Inv, F0, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat,
      actA_laurentX, actA_laurentY, actA_laurentYInv, actA_laurentZ, actA_laurentH0,
      actB_laurentX, actB_laurentXInv, actB_laurentYInv, actB_laurentZInv, actB_laurentH0,
      actC_laurentX, actC_laurentY, actC_laurentZ, actC_laurentH0, hxi, hyi, hzi]
    field_simp; ring
  rw [hP, hQ, hR, hS, hF0]
  simp

/-- Right invertibility of the generalized three-parameter Murray unit:
$u_{n,t,w} \cdot u'_{n,t,w} = 1$ in $\mathbb{F}_d[\mathfrak{G}]$. -/
theorem murrayUnitGen_mul_inv (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    murrayUnitGen d n t w * murrayUnitInvGen d n t w = 1 := by
  rw [murrayUnitGen_eq_z_pow_mul_endo_base, murrayUnitInvGen_eq_endo_base_mul_z_pow]
  calc MonoidAlgebra.single (genZ ^ t) 1 * promislowAlgEndo d t w (murrayUnit0Gen d n) *
        (promislowAlgEndo d t w (murrayUnit0InvGen d n) * MonoidAlgebra.single (genZ ^ (-t)) 1)
      = MonoidAlgebra.single (genZ ^ t) 1 *
          (promislowAlgEndo d t w (murrayUnit0Gen d n) *
            promislowAlgEndo d t w (murrayUnit0InvGen d n)) *
          MonoidAlgebra.single (genZ ^ (-t)) 1 := by simp only [mul_assoc]
    _ = MonoidAlgebra.single (genZ ^ t) 1 *
          promislowAlgEndo d t w (murrayUnit0Gen d n * murrayUnit0InvGen d n) *
          MonoidAlgebra.single (genZ ^ (-t)) 1 := by rw [← map_mul]
    _ = 1 := by
        rw [laurent_mul_u0_u0Inv, map_one, mul_one, MonoidAlgebra.single_mul_single, one_mul,
          ← zpow_add, add_neg_cancel, zpow_zero, MonoidAlgebra.one_def]

/-- Left invertibility of the generalized three-parameter Murray unit:
$u'_{n,t,w} \cdot u_{n,t,w} = 1$ in $\mathbb{F}_d[\mathfrak{G}]$. -/
theorem murrayUnitInvGen_mul_self (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    murrayUnitInvGen d n t w * murrayUnitGen d n t w = 1 := by
  rw [murrayUnitGen_eq_z_pow_mul_endo_base, murrayUnitInvGen_eq_endo_base_mul_z_pow]
  have hz : MonoidAlgebra.single (genZ ^ (-t)) (1 : ZMod d) *
      MonoidAlgebra.single (genZ ^ t) 1 = 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      MonoidAlgebra.one_def]
  calc promislowAlgEndo d t w (murrayUnit0InvGen d n) * MonoidAlgebra.single (genZ ^ (-t)) 1 *
        (MonoidAlgebra.single (genZ ^ t) 1 * promislowAlgEndo d t w (murrayUnit0Gen d n))
      = promislowAlgEndo d t w (murrayUnit0InvGen d n) *
          (MonoidAlgebra.single (genZ ^ (-t)) 1 * MonoidAlgebra.single (genZ ^ t) 1) *
          promislowAlgEndo d t w (murrayUnit0Gen d n) := by simp only [mul_assoc]
    _ = promislowAlgEndo d t w (murrayUnit0InvGen d n * murrayUnit0Gen d n) := by
        rw [hz, mul_one, ← map_mul]
    _ = 1 := by rw [laurent_mul_u0Inv_u0, map_one]

/-- Every `murrayUnitGen d n t w` is a unit of $\mathbb{F}_d[\mathfrak{G}]$ for prime `d`. -/
theorem isUnit_murrayUnitGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    IsUnit (murrayUnitGen d n t w) :=
  isUnit_iff_exists.mpr
    ⟨murrayUnitInvGen d n t w, murrayUnitGen_mul_inv d n t w, murrayUnitInvGen_mul_self d n t w⟩

/-- Right invertibility of Murray's two-parameter unit: $u_{t,w} \cdot u'_{t,w} = 1$. -/
theorem murrayUnit_mul_inv (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    murrayUnit d t w * murrayUnitInv d t w = 1 := by
  simpa [murrayUnitGen_one, murrayUnitInvGen_one] using murrayUnitGen_mul_inv d 1 t w

/-- Left invertibility of Murray's two-parameter unit: $u'_{t,w} \cdot u_{t,w} = 1$. -/
theorem murrayUnitInv_mul_self (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    murrayUnitInv d t w * murrayUnit d t w = 1 := by
  simpa [murrayUnitGen_one, murrayUnitInvGen_one] using murrayUnitInvGen_mul_self d 1 t w

/-- Every `murrayUnit d t w` is a unit of $\mathbb{F}_d[\mathfrak{G}]$ for prime `d`. -/
theorem isUnit_murrayUnit (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    IsUnit (murrayUnit d t w) := by
  simpa [murrayUnitGen_one] using isUnit_murrayUnitGen d 1 t w

/-- The base Murray unit `murrayUnit0 d` is a unit of $\mathbb{F}_d[\mathfrak{G}]$ for prime `d`. -/
theorem isUnit_murrayUnit0 (d : ℕ) [Fact d.Prime] : IsUnit (murrayUnit0 d) := by
  simpa [murrayUnit_zero_zero] using isUnit_murrayUnit d 0 0

end Invertibility

/-! ### 2. Nontriviality, Doubly/Triply Infinite Families, and Automorphism Orbits -/

section FamiliesAndOrbits

private noncomputable def zEmbed (d : ℕ) : Laurent1 (ZMod d) →ₐ[ZMod d] Laurent3 (ZMod d) :=
  AddMonoidAlgebra.mapDomainAlgHom (ZMod d) (ZMod d)
    { toFun := fun k ↦ (0, 0, k)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

@[simp]
private theorem zEmbed_single (d : ℕ) (k : ℤ) (r : ZMod d) :
    zEmbed d (AddMonoidAlgebra.single k r) = AddMonoidAlgebra.single (0, 0, k) r := by
  simp [zEmbed]

private theorem zEmbed_coeff_zero (d : ℕ) (g : Laurent1 (ZMod d)) (i j k : ℤ)
    (hij : i ≠ 0 ∨ j ≠ 0) :
    (zEmbed d g).coeff (i, j, k) = 0 := by
  induction g using AddMonoidAlgebra.induction_on with
  | of m =>
    have hne : (0, 0, m) ≠ (i, j, k) := fun h ↦ by
      rcases Prod.mk.inj h with ⟨rfl, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, _⟩
      omega
    change (zEmbed d (AddMonoidAlgebra.single m 1)).coeff (i, j, k) = 0
    simp [hne]
  | add g₁ g₂ hg₁ hg₂ => simp [hg₁, hg₂]
  | smul r g hg => simp [hg]

private theorem zEmbed_coeff_zero_zero (d : ℕ) (g : Laurent1 (ZMod d)) (k : ℤ) :
    (zEmbed d g).coeff (0, 0, k) = g.coeff k := by
  have hinj : Function.Injective (fun m : ℤ ↦ ((0, 0, m) : ℤ × ℤ × ℤ)) := fun a b h ↦ by
    simpa using h
  change (AddMonoidAlgebra.mapDomain (fun m : ℤ ↦ (0, 0, m)) g).coeff (0, 0, k) = g.coeff k
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hinj]

private theorem laurentHFactor_mem_range_zEmbed (d n : ℕ) (k : ℤ) :
    ∃ g : Laurent1 (ZMod d), laurentHFactor d n k = zEmbed d g := by
  refine ⟨(1 - AddMonoidAlgebra.single k 1) ^ (d - 2) *
    ∑ m ∈ Finset.range n, AddMonoidAlgebra.single ((m : ℤ) * (d : ℤ) * k) 1, ?_⟩
  simp only [laurentHFactor, laurentMonomial_def, map_mul, map_pow, map_sub, map_one, map_sum,
    zEmbed_single]

private theorem laurentHFactor_coeff_zero_of_ne (d n : ℕ) (k i j k' : ℤ)
    (hij : i ≠ 0 ∨ j ≠ 0) :
    (laurentHFactor d n k).coeff (i, j, k') = 0 := by
  obtain ⟨g, hg⟩ := laurentHFactor_mem_range_zEmbed d n k
  rw [hg]
  exact zEmbed_coeff_zero d g i j k' hij

private theorem one_sub_laurentMonomial_z_ne_zero (d : ℕ) [Fact d.Prime] {m : ℤ} (hm : m ≠ 0) :
    1 - laurentMonomial (ZMod d) 0 0 m ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (0, 0, 0)) h
  have h1 : (1 : Laurent3 (ZMod d)).coeff (0, 0, 0) = 1 := by
    change (AddMonoidAlgebra.single (0, 0, 0) (1 : ZMod d)).coeff (0, 0, 0) = 1
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hm0 : (laurentMonomial (ZMod d) 0 0 m).coeff (0, 0, 0) = 0 := by
    have hne : ((0, 0, 0) : ℤ × ℤ × ℤ) ≠ (0, 0, m) := fun h' ↦ hm (by simpa using h'.symm)
    rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, h1, hm0, sub_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  exact one_ne_zero hc

/-- For prime `d`, `1 ≤ n`, and `k ≠ 0`, `laurentHFactor d n k` is nonzero. -/
theorem laurentHFactor_ne_zero {d n : ℕ} [Fact d.Prime] (hn : 1 ≤ n) {k : ℤ} (hk : k ≠ 0) :
    laurentHFactor d n k ≠ 0 := by
  intro h
  have hmul := congrArg ((1 - laurentMonomial (ZMod d) 0 0 k) ^ 2 * ·) h
  rw [laurentHFactor_mul_sq, mul_zero] at hmul
  have hd : 0 < d := (Fact.out : d.Prime).pos
  have hndk : (n : ℤ) * (d : ℤ) * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hd.ne')) hk
  exact one_sub_laurentMonomial_z_ne_zero d hndk hmul

private theorem coeff_laurentMonomial_mul (d : ℕ) (i₀ j₀ k₀ i j k : ℤ) (f : Laurent3 (ZMod d)) :
    (laurentMonomial (ZMod d) i₀ j₀ k₀ * f).coeff (i, j, k) =
      f.coeff (i - i₀, j - j₀, k - k₀) := by
  induction f using AddMonoidAlgebra.induction_on with
  | of p =>
    rcases p with ⟨i', j', k'⟩
    rw [laurentMonomial_def]
    change (AddMonoidAlgebra.single (i₀, j₀, k₀) (1 : ZMod d) *
        AddMonoidAlgebra.single (i', j', k') 1).coeff (i, j, k) =
      (AddMonoidAlgebra.single (i', j', k') (1 : ZMod d)).coeff (i - i₀, j - j₀, k - k₀)
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single]
    have heq : (i₀ + i', j₀ + j', k₀ + k') = (i, j, k) ↔
        (i', j', k') = (i - i₀, j - j₀, k - k₀) := by
      simp only [Prod.mk.injEq]
      omega
    simp only [Finsupp.single_apply, Prod.mk_add_mk, heq]
  | add f₁ f₂ hf₁ hf₂ => simp [mul_add, hf₁, hf₂]
  | smul r f hf => simp [hf]

private theorem coeff_laurentP0_zero_zero (d n : ℕ) (k : ℤ) :
    (laurentP0 d n).coeff (0, 0, k) = ((1 + laurentZ (ZMod d)) * laurentH0 d n).coeff (0, 0, k) :=
  by
  set f := (1 + laurentZ (ZMod d)) * laurentH0 d n
  obtain ⟨g, hg⟩ : ∃ g : Laurent1 (ZMod d), f = zEmbed d g := by
    obtain ⟨g0, hg0⟩ := laurentHFactor_mem_range_zEmbed d n 1
    refine ⟨(1 + AddMonoidAlgebra.single 1 1) * g0, ?_⟩
    simp only [f, laurentH0, hg0, map_mul, map_add, map_one, zEmbed_single, laurentZ_def,
      laurentMonomial_def]
  have hf_zero : ∀ i j k' : ℤ, i ≠ 0 ∨ j ≠ 0 → f.coeff (i, j, k') = 0 := fun i j k' hij ↦ by
    rw [hg]; exact zEmbed_coeff_zero d g i j k' hij
  have hexp : laurentP0 d n = f + laurentX (ZMod d) * f + laurentY (ZMod d) * f +
      (laurentX (ZMod d) * laurentY (ZMod d)) * f := by
    dsimp [laurentP0, f]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, laurentX_def, laurentY_def,
    laurentMonomial_mul, coeff_laurentMonomial_mul]
  have h1 : f.coeff (0 - 1, 0 - 0, k - 0) = 0 := by
    simpa using hf_zero (-1) 0 k (Or.inl (by omega))
  have h2 : f.coeff (0 - 0, 0 - 1, k - 0) = 0 := by
    simpa using hf_zero 0 (-1) k (Or.inr (by omega))
  have h3 : f.coeff (0 - (1 + 0), 0 - (0 + 1), k - (0 + 0)) = 0 := by
    simpa using hf_zero (-1) (-1) k (Or.inl (by omega))
  rw [h1, h2, h3]
  simp

private theorem coeff_laurentP0_one_zero (d n : ℕ) (k : ℤ) :
    (laurentP0 d n).coeff (1, 0, k) = ((1 + laurentZ (ZMod d)) * laurentH0 d n).coeff (0, 0, k) :=
  by
  set f := (1 + laurentZ (ZMod d)) * laurentH0 d n
  obtain ⟨g, hg⟩ : ∃ g : Laurent1 (ZMod d), f = zEmbed d g := by
    obtain ⟨g0, hg0⟩ := laurentHFactor_mem_range_zEmbed d n 1
    refine ⟨(1 + AddMonoidAlgebra.single 1 1) * g0, ?_⟩
    simp only [f, laurentH0, hg0, map_mul, map_add, map_one, zEmbed_single, laurentZ_def,
      laurentMonomial_def]
  have hf_zero : ∀ i j k' : ℤ, i ≠ 0 ∨ j ≠ 0 → f.coeff (i, j, k') = 0 := fun i j k' hij ↦ by
    rw [hg]; exact zEmbed_coeff_zero d g i j k' hij
  have hexp : laurentP0 d n = f + laurentX (ZMod d) * f + laurentY (ZMod d) * f +
      (laurentX (ZMod d) * laurentY (ZMod d)) * f := by
    dsimp [laurentP0, f]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, laurentX_def, laurentY_def,
    laurentMonomial_mul, coeff_laurentMonomial_mul]
  have h1 : f.coeff (1, 0, k) = 0 := hf_zero 1 0 k (Or.inl (by omega))
  have h2 : f.coeff (1 - 0, 0 - 1, k - 0) = 0 := by
    simpa using hf_zero 1 (-1) k (Or.inl (by omega))
  have h3 : f.coeff (1 - (1 + 0), 0 - (0 + 1), k - (0 + 0)) = 0 := by
    simpa using hf_zero 0 (-1) k (Or.inr (by omega))
  rw [h1, h2, h3]
  simp

private theorem isRightCosetTransversal_promislowCosetRep :
    IsRightCosetTransversal abelianSubgroup promislowCosetRep := by
  rw [isRightCosetTransversal_def]
  exact promislowCosetRep_mul_bijective

private theorem rightCosetCoord_coset_form (d : ℕ) (P Q R S : Laurent3 (ZMod d)) :
    let x : MonoidAlgebra (ZMod d) PromislowGroup :=
      laurentToPromislow d P + laurentToPromislow d Q * MonoidAlgebra.single genA 1 +
        laurentToPromislow d R * MonoidAlgebra.single genB 1 +
        laurentToPromislow d S * MonoidAlgebra.single genC 1
    laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm
        (rightCosetCoord isRightCosetTransversal_promislowCosetRep x 0) = P ∧
      laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm
        (rightCosetCoord isRightCosetTransversal_promislowCosetRep x 1) = Q ∧
      laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm
        (rightCosetCoord isRightCosetTransversal_promislowCosetRep x 2) = R ∧
      laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm
        (rightCosetCoord isRightCosetTransversal_promislowCosetRep x 3) = S := by
  intro x
  let E : MonoidAlgebra (ZMod d) abelianSubgroup ≃+* Laurent3 (ZMod d) :=
    laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm
  let c : Fin 4 → MonoidAlgebra (ZMod d) abelianSubgroup :=
    ![E.symm P, E.symm Q, E.symm R, E.symm S]
  have hx : x = ∑ j : Fin 4, MonoidAlgebra.mapDomain abelianSubgroup.subtype (c j) *
      MonoidAlgebra.single (promislowCosetRep j) 1 := by
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, promislowCosetRep_zero, promislowCosetRep_one,
      promislowCosetRep_two, promislowCosetRep_three, ← MonoidAlgebra.one_def, mul_one,
      ← add_assoc]
    rfl
  have hcoord : ∀ j : Fin 4, E (rightCosetCoord isRightCosetTransversal_promislowCosetRep x j) =
      E (c j) := fun j ↦ by
    rw [hx, rightCosetCoord_sum_mapDomain_mul_single isRightCosetTransversal_promislowCosetRep c j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [c] using hcoord 0
  · simpa [c] using hcoord 1
  · simpa [c] using hcoord 2
  · simpa [c] using hcoord 3

private theorem coeff_abelianElem_coset_form (d : ℕ) (P Q R S : Laurent3 (ZMod d))
    (i j k : ℤ) :
    (laurentToPromislow d P + laurentToPromislow d Q * MonoidAlgebra.single genA 1 +
        laurentToPromislow d R * MonoidAlgebra.single genB 1 +
        laurentToPromislow d S * MonoidAlgebra.single genC 1).coeff (abelianElem i j k) =
      P.coeff (i, j, k) := by
  have h0 := (rightCosetCoord_coset_form d P Q R S).1
  have hab : ((abelianSubgroupEquiv (Multiplicative.ofAdd (i, j, k)) : abelianSubgroup) :
      PromislowGroup) * promislowCosetRep 0 = abelianElem i j k := by
    simp
  have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (i, j, k)) h0
  rw [← hc]
  have hmap : ∀ f : MonoidAlgebra (ZMod d) abelianSubgroup,
      (laurent3RingEquiv (ZMod d) abelianSubgroupEquiv.symm f).coeff (i, j, k) =
        f.coeff (abelianSubgroupEquiv (Multiplicative.ofAdd (i, j, k))) := fun f ↦ by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ hf₁ hf₂ => simp [hf₁, hf₂]
    | single h r =>
      rw [laurent3RingEquiv_single, AddMonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
      have heq : (abelianSubgroupEquiv.symm h).toAdd = (i, j, k) ↔
          h = abelianSubgroupEquiv (Multiplicative.ofAdd (i, j, k)) := by
        constructor
        · intro hh
          have hh' : abelianSubgroupEquiv.symm h = Multiplicative.ofAdd (i, j, k) :=
            Multiplicative.toAdd.injective hh
          exact abelianSubgroupEquiv.symm.injective (by simpa using hh')
        · rintro rfl; simp
      by_cases hh : h = abelianSubgroupEquiv (Multiplicative.ofAdd (i, j, k))
      · subst hh
        simp [Finsupp.single_eq_same]
      · have hne : (abelianSubgroupEquiv.symm h).toAdd ≠ (i, j, k) := fun h' ↦ hh (heq.mp h')
        rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm hh)]
  rw [hmap, coeff_rightCosetCoord isRightCosetTransversal_promislowCosetRep, hab]

/-- For every prime `d` and `1 ≤ n`, the base generalized Murray unit `murrayUnit0Gen d n` is a
nontrivial unit of $\mathbb{F}_d[\mathfrak{G}]$. -/
theorem isNontrivialGroupRingUnit_murrayUnit0Gen {d n : ℕ} [Fact d.Prime] (hn : 1 ≤ n) :
    IsNontrivialGroupRingUnit (murrayUnit0Gen d n) := by
  have hunit : IsUnit (murrayUnit0Gen d n) := by
    rw [murrayUnit0Gen_def]
    exact isUnit_murrayUnitGen d n 0 0
  have h1z : (1 + laurentZ (ZMod d)) ≠ 0 := by
    intro h
    have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (0, 0, 1)) h
    have h1 : (1 : Laurent3 (ZMod d)).coeff (0, 0, 1) = 0 := by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]; simp
    have hz : (laurentZ (ZMod d)).coeff (0, 0, 1) = 1 := by
      rw [laurentZ_def, laurentMonomial_def, AddMonoidAlgebra.coeff_single]; simp
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, h1, hz, zero_add,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact one_ne_zero hc
  have hne : (1 + laurentZ (ZMod d)) * laurentH0 d n ≠ 0 :=
    mul_ne_zero h1z (laurentHFactor_ne_zero hn one_ne_zero)
  obtain ⟨g0, hg0⟩ := laurentHFactor_mem_range_zEmbed d n 1
  let g : Laurent1 (ZMod d) := (1 + AddMonoidAlgebra.single 1 1) * g0
  have hfg : (1 + laurentZ (ZMod d)) * laurentH0 d n = zEmbed d g := by
    simp only [laurentH0, hg0, g, map_mul, map_add, map_one, zEmbed_single, laurentZ_def,
      laurentMonomial_def]
  have hgne : g ≠ 0 := fun h ↦ hne (by rw [hfg, h, map_zero])
  have hex : ∃ k : ℤ, g.coeff k ≠ 0 := by
    by_contra! hall
    exact hgne (by ext k; exact hall k)
  obtain ⟨k, hk⟩ := hex
  have hcoeff_z : ((1 + laurentZ (ZMod d)) * laurentH0 d n).coeff (0, 0, k) ≠ 0 := by
    rw [hfg, zEmbed_coeff_zero_zero]
    exact hk
  have hc0 : (murrayUnit0Gen d n).coeff (abelianElem 0 0 k) ≠ 0 := by
    rw [murrayUnit0Gen_eq_laurent, coeff_abelianElem_coset_form, coeff_laurentP0_zero_zero]
    exact hcoeff_z
  have hc1 : (murrayUnit0Gen d n).coeff (abelianElem 1 0 k) ≠ 0 := by
    rw [murrayUnit0Gen_eq_laurent, coeff_abelianElem_coset_form, coeff_laurentP0_one_zero]
    exact hcoeff_z
  have hdiff : abelianElem 0 0 k ≠ abelianElem 1 0 k := fun h ↦ by
    have hinj := @abelianElem_injective (0, 0, k) (1, 0, k) h
    simp only [Prod.mk.injEq] at hinj
    omega
  exact isNontrivialGroupRingUnit_of_ne_coeff_ne_zero hunit hdiff hc0 hc1

/-- For every prime `d`, `1 ≤ n`, and `t, w : ℤ`, `murrayUnitGen d n t w` is a nontrivial unit of
$\mathbb{F}_d[\mathfrak{G}]$. -/
theorem isNontrivialGroupRingUnit_murrayUnitGen {d n : ℕ} [Fact d.Prime] (hn : 1 ≤ n)
    (t w : ℤ) : IsNontrivialGroupRingUnit (murrayUnitGen d n t w) := by
  rw [murrayUnitGen_eq_z_pow_mul_endo_base]
  exact ((isNontrivialGroupRingUnit_murrayUnit0Gen hn).promislowAlgEndo d t w).single_one_mul _

/-- For every prime `d` and `t, w : ℤ`, Murray's unit `murrayUnit d t w` is a nontrivial unit of
$\mathbb{F}_d[\mathfrak{G}]$. -/
theorem isNontrivialGroupRingUnit_murrayUnit (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    IsNontrivialGroupRingUnit (murrayUnit d t w) := by
  simpa [murrayUnitGen_one] using isNontrivialGroupRingUnit_murrayUnitGen (d := d) (n := 1)
    le_rfl t w

/-- The base Murray unit `murrayUnit0 d` is a nontrivial unit of $\mathbb{F}_d[\mathfrak{G}]$
for every prime `d`. -/
theorem isNontrivialGroupRingUnit_murrayUnit0 (d : ℕ) [Fact d.Prime] :
    IsNontrivialGroupRingUnit (murrayUnit0 d) := by
  simpa [murrayUnit_zero_zero] using isNontrivialGroupRingUnit_murrayUnit d 0 0

/-- Gardam's unit `gardamUnit` in $\mathbb{F}_2[\mathfrak{G}]$ is a nontrivial unit. -/
theorem isNontrivialGroupRingUnit_gardamUnit : IsNontrivialGroupRingUnit gardamUnit := by
  simpa [gardamUnit_def] using isNontrivialGroupRingUnit_murrayUnit0 2

private noncomputable def laurentPGen (d n : ℕ) (t : ℤ) : Laurent3 (ZMod d) :=
  (1 + laurentX (ZMod d)) * (1 + laurentY (ZMod d)) *
    (laurentMonomial (ZMod d) 0 0 t + laurentMonomial (ZMod d) 0 0 (1 - t)) *
    laurentHFactor d n (1 - 2 * t)

private noncomputable def laurentQGen (d n : ℕ) (t w : ℤ) : Laurent3 (ZMod d) :=
  laurentMonomial (ZMod d) 0 0 w *
    ((1 + laurentX (ZMod d)) * (laurentXInv (ZMod d) + laurentYInv (ZMod d)) +
      (1 + laurentYInv (ZMod d)) * (1 + laurentMonomial (ZMod d) 0 0 (2 * t - 1))) *
    laurentHFactor d n (1 - 2 * t)

private noncomputable def laurentRGen (d n : ℕ) (t w : ℤ) : Laurent3 (ZMod d) :=
  laurentMonomial (ZMod d) 0 0 w *
    ((1 + laurentYInv (ZMod d)) * (laurentX (ZMod d) + laurentY (ZMod d)) *
        laurentMonomial (ZMod d) 0 0 t +
      (1 + laurentX (ZMod d)) *
        (laurentMonomial (ZMod d) 0 0 t + laurentMonomial (ZMod d) 0 0 (1 - t))) *
    laurentHFactor d n (1 - 2 * t)

private noncomputable def laurentSGen (d n : ℕ) (t : ℤ) : Laurent3 (ZMod d) :=
  laurentMonomial (ZMod d) 0 0 (2 * t - 1) +
    ((4 : Laurent3 (ZMod d)) + laurentX (ZMod d) + laurentXInv (ZMod d) +
      laurentY (ZMod d) + laurentYInv (ZMod d)) * laurentHFactor d n (1 - 2 * t)

private theorem murrayUnitGen_eq_laurent (d n : ℕ) (t w : ℤ) :
    murrayUnitGen d n t w =
      laurentToPromislow d (laurentPGen d n t) +
        laurentToPromislow d (laurentQGen d n t w) * MonoidAlgebra.single genA 1 +
        laurentToPromislow d (laurentRGen d n t w) * MonoidAlgebra.single genB 1 +
        laurentToPromislow d (laurentSGen d n t) * MonoidAlgebra.single genC 1 := by
  simp only [murrayUnitGen_def, elemPGen_def, elemQGen_def, elemRGen_def, elemSGen_def,
    elemHGen_def, laurentPGen, laurentQGen, laurentRGen, laurentSGen, map_add, map_mul, map_one,
    map_ofNat, laurentToPromislow_laurentX, laurentToPromislow_laurentXInv,
    laurentToPromislow_laurentY, laurentToPromislow_laurentYInv,
    laurentToPromislow_laurentHFactor, laurentToPromislow_laurentMonomial, abelianElem_def,
    zpow_zero, one_mul]

private theorem coeff_laurentSGen_one_zero (d n : ℕ) (t k : ℤ) :
    (laurentSGen d n t).coeff (1, 0, k) = (laurentHFactor d n (1 - 2 * t)).coeff (0, 0, k) := by
  set h := laurentHFactor d n (1 - 2 * t)
  have hzero : ∀ i j k' : ℤ, i ≠ 0 ∨ j ≠ 0 → h.coeff (i, j, k') = 0 := fun i j k' hij ↦
    laurentHFactor_coeff_zero_of_ne d n (1 - 2 * t) i j k' hij
  have hexp : laurentSGen d n t =
      (laurentMonomial (ZMod d) 0 0 (2 * t - 1) + (h + h + h + h)) +
        laurentX (ZMod d) * h + laurentXInv (ZMod d) * h + laurentY (ZMod d) * h +
        laurentYInv (ZMod d) * h := by
    dsimp [laurentSGen]
    ring
  have h4 : (h + h + h + h).coeff (1, 0, k) = 0 := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      hzero 1 0 k (Or.inl (by omega)), add_zero]
  have hm : (laurentMonomial (ZMod d) 0 0 (2 * t - 1)).coeff (1, 0, k) = 0 := by
    have hne : ((1, 0, k) : ℤ × ℤ × ℤ) ≠ (0, 0, 2 * t - 1) := fun h' ↦ by
      simp only [Prod.mk.injEq] at h'
      omega
    rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  rw [hexp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Finsupp.coe_add,
    Finsupp.coe_add, Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, hm, h4, add_zero, zero_add]
  simp only [laurentX_def, laurentXInv_def, laurentY_def, laurentYInv_def,
    coeff_laurentMonomial_mul]
  have hx1 : h.coeff (1 - 1, 0 - 0, k - 0) = h.coeff (0, 0, k) := by simp
  have hx2 : h.coeff (1 - -1, 0 - 0, k - 0) = 0 := by
    simpa using hzero 2 0 k (Or.inl (by omega))
  have hy1 : h.coeff (1 - 0, 0 - 1, k - 0) = 0 := by
    simpa using hzero 1 (-1) k (Or.inl (by omega))
  have hy2 : h.coeff (1 - 0, 0 - -1, k - 0) = 0 := by
    simpa using hzero 1 1 k (Or.inl (by omega))
  rw [hx1, hx2, hy1, hy2]
  simp

/-- **Triply infinite counterexample family**: for every prime `d`, the map
`(⟨n, hn⟩, t, w) ↦ murrayUnitGen d n t w` is injective on `{n : ℕ // 1 ≤ n} × ℤ × ℤ`. -/
theorem murrayUnitGen_injective (d : ℕ) [Fact d.Prime] :
    Function.Injective
      (fun p : {n : ℕ // 1 ≤ n} × ℤ × ℤ ↦ murrayUnitGen d p.1.1 p.2.1 p.2.2) := by
  rintro ⟨⟨n₁, hn₁⟩, t₁, w₁⟩ ⟨⟨n₂, hn₂⟩, t₂, w₂⟩ heq
  dsimp only at heq
  have hq1 : laurentQGen d n₁ t₁ w₁ = laurentQGen d n₂ t₂ w₂ := by
    have h1 := (rightCosetCoord_coset_form d (laurentPGen d n₁ t₁) (laurentQGen d n₁ t₁ w₁)
      (laurentRGen d n₁ t₁ w₁) (laurentSGen d n₁ t₁)).2.1
    have h2 := (rightCosetCoord_coset_form d (laurentPGen d n₂ t₂) (laurentQGen d n₂ t₂ w₂)
      (laurentRGen d n₂ t₂ w₂) (laurentSGen d n₂ t₂)).2.1
    rw [← murrayUnitGen_eq_laurent] at h1 h2
    rw [← h1, ← h2, heq]
  have hs1 : laurentSGen d n₁ t₁ = laurentSGen d n₂ t₂ := by
    have h1 := (rightCosetCoord_coset_form d (laurentPGen d n₁ t₁) (laurentQGen d n₁ t₁ w₁)
      (laurentRGen d n₁ t₁ w₁) (laurentSGen d n₁ t₁)).2.2.2
    have h2 := (rightCosetCoord_coset_form d (laurentPGen d n₂ t₂) (laurentQGen d n₂ t₂ w₂)
      (laurentRGen d n₂ t₂ w₂) (laurentSGen d n₂ t₂)).2.2.2
    rw [← murrayUnitGen_eq_laurent] at h1 h2
    rw [← h1, ← h2, heq]
  have hH_eq : laurentHFactor d n₁ (1 - 2 * t₁) = laurentHFactor d n₂ (1 - 2 * t₂) := by
    ext ⟨i, j, k⟩
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      have hsc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (1, 0, k)) hs1
      rwa [coeff_laurentSGen_one_zero, coeff_laurentSGen_one_zero] at hsc
    · have hij' : i ≠ 0 ∨ j ≠ 0 := not_and_or.mp hij
      rw [laurentHFactor_coeff_zero_of_ne d n₁ (1 - 2 * t₁) i j k hij',
        laurentHFactor_coeff_zero_of_ne d n₂ (1 - 2 * t₂) i j k hij']
  have hz_eq : laurentMonomial (ZMod d) 0 0 (2 * t₁ - 1) =
      laurentMonomial (ZMod d) 0 0 (2 * t₂ - 1) := by
    have hsub := congrArg (· - ((4 : Laurent3 (ZMod d)) + laurentX (ZMod d) +
      laurentXInv (ZMod d) + laurentY (ZMod d) + laurentYInv (ZMod d)) *
        laurentHFactor d n₁ (1 - 2 * t₁)) hs1
    rw [laurentSGen, laurentSGen, hH_eq, add_sub_cancel_right, add_sub_cancel_right] at hsub
    exact hsub
  have ht_eq : t₁ = t₂ := by
    have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (0, 0, 2 * t₁ - 1)) hz_eq
    have h1 : (laurentMonomial (ZMod d) 0 0 (2 * t₁ - 1)).coeff (0, 0, 2 * t₁ - 1) = 1 := by
      rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [h1, laurentMonomial_def, AddMonoidAlgebra.coeff_single] at hc
    by_cases h : ((0, 0, 2 * t₂ - 1) : ℤ × ℤ × ℤ) = (0, 0, 2 * t₁ - 1)
    · simp only [Prod.mk.injEq] at h
      omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)] at hc
      exact False.elim (one_ne_zero hc)
  subst ht_eq
  have hn_eq : n₁ = n₂ := by
    have hmul := congrArg ((1 - laurentMonomial (ZMod d) 0 0 (1 - 2 * t₁)) ^ 2 * ·) hH_eq
    rw [laurentHFactor_mul_sq, laurentHFactor_mul_sq] at hmul
    have hsub := congrArg (1 - ·) hmul
    simp only [sub_sub_cancel] at hsub
    have hc := congrArg
      (fun f : Laurent3 (ZMod d) ↦ f.coeff (0, 0, (n₁ : ℤ) * (d : ℤ) * (1 - 2 * t₁))) hsub
    have h1 : (laurentMonomial (ZMod d) 0 0 ((n₁ : ℤ) * (d : ℤ) * (1 - 2 * t₁))).coeff
        (0, 0, (n₁ : ℤ) * (d : ℤ) * (1 - 2 * t₁)) = 1 := by
      rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [h1, laurentMonomial_def, AddMonoidAlgebra.coeff_single] at hc
    by_cases h : ((0, 0, (n₂ : ℤ) * (d : ℤ) * (1 - 2 * t₁)) : ℤ × ℤ × ℤ) =
        (0, 0, (n₁ : ℤ) * (d : ℤ) * (1 - 2 * t₁))
    · simp only [Prod.mk.injEq, mul_eq_mul_right_iff] at h
      rcases h.2.2 with hnd | h0
      · rcases hnd with hnd' | hd0
        · exact (Int.ofNat.inj hnd').symm
        · exact False.elim ((Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero) hd0)
      · omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)] at hc
      exact False.elim (one_ne_zero hc)
  subst hn_eq
  have hw_eq : w₁ = w₂ := by
    let M : Laurent3 (ZMod d) :=
      ((1 + laurentX (ZMod d)) * (laurentXInv (ZMod d) + laurentYInv (ZMod d)) +
        (1 + laurentYInv (ZMod d)) * (1 + laurentMonomial (ZMod d) 0 0 (2 * t₁ - 1)))
    have hM_ne : M ≠ 0 := by
      intro hM
      have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (1, -1, 0)) hM
      have hexp : M = laurentXInv (ZMod d) + laurentYInv (ZMod d) + 1 +
          laurentX (ZMod d) * laurentYInv (ZMod d) +
          (1 + laurentYInv (ZMod d)) * (1 + laurentMonomial (ZMod d) 0 0 (2 * t₁ - 1)) := by
        dsimp [M]
        rw [add_mul, one_mul, mul_add, laurentX_mul_laurentXInv]
        ring
      have h0coeff : ∀ a b c : ℤ, (a, b, c) ≠ (1, -1, 0) →
          (laurentMonomial (ZMod d) a b c).coeff (1, -1, 0) = 0 := fun a b c hne ↦ by
        rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Ne.symm hne)]
      have hterm1 : (1 : Laurent3 (ZMod d)).coeff (1, -1, 0) = 0 := by
        simpa [laurentMonomial_zero_zero_zero] using h0coeff 0 0 0 (by decide)
      have hterm2 : (laurentMonomial (ZMod d) 0 (-1) 0 *
          laurentMonomial (ZMod d) 0 0 (2 * t₁ - 1)).coeff (1, -1, 0) = 0 := by
        rw [laurentMonomial_mul]
        simpa using h0coeff 0 (-1) (2 * t₁ - 1) (by intro h; simp at h)
      have hterm3 : (laurentMonomial (ZMod d) 0 0 (2 * t₁ - 1)).coeff (1, -1, 0) = 0 :=
        h0coeff 0 0 (2 * t₁ - 1) (by intro h; simp at h)
      have hmain : (laurentMonomial (ZMod d) 1 (-1) 0).coeff (1, -1, 0) = 1 := by
        rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      rw [hexp] at hc
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, laurentX_def,
        laurentXInv_def, laurentYInv_def, add_mul, mul_add, one_mul, mul_one,
        laurentMonomial_mul, add_zero, zero_add, h0coeff (-1) 0 0 (by decide),
        h0coeff 0 (-1) 0 (by decide), hterm1, hmain, hterm3,
        h0coeff 0 (-1) (2 * t₁ - 1) (by intro h; simp at h),
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      exact one_ne_zero hc
    have hH_ne : laurentHFactor d n₁ (1 - 2 * t₁) ≠ 0 :=
      laurentHFactor_ne_zero hn₁ (by omega)
    have hMH_ne : M * laurentHFactor d n₁ (1 - 2 * t₁) ≠ 0 := mul_ne_zero hM_ne hH_ne
    have hq' : laurentMonomial (ZMod d) 0 0 w₁ * (M * laurentHFactor d n₁ (1 - 2 * t₁)) =
        laurentMonomial (ZMod d) 0 0 w₂ * (M * laurentHFactor d n₁ (1 - 2 * t₁)) := by
      simpa [laurentQGen, M, mul_assoc] using hq1
    have hzw := mul_right_cancel₀ hMH_ne hq'
    have hc := congrArg (fun f : Laurent3 (ZMod d) ↦ f.coeff (0, 0, w₁)) hzw
    have h1 : (laurentMonomial (ZMod d) 0 0 w₁).coeff (0, 0, w₁) = 1 := by
      rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [h1, laurentMonomial_def, AddMonoidAlgebra.coeff_single] at hc
    by_cases h : ((0, 0, w₂) : ℤ × ℤ × ℤ) = (0, 0, w₁)
    · simp only [Prod.mk.injEq] at h
      exact h.2.2.symm
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)] at hc
      exact False.elim (one_ne_zero hc)
  subst hw_eq
  rfl

/-- **Doubly infinite counterexample family**: for every prime `d`, the map
`(t, w) ↦ murrayUnit d t w` is injective on `ℤ × ℤ`. -/
theorem murrayUnit_injective (d : ℕ) [Fact d.Prime] :
    Function.Injective (fun p : ℤ × ℤ ↦ murrayUnit d p.1 p.2) := by
  intro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
  have hinj := @murrayUnitGen_injective d _ ⟨⟨1, le_rfl⟩, t₁, w₁⟩ ⟨⟨1, le_rfl⟩, t₂, w₂⟩
    (by simpa [murrayUnitGen_one] using h)
  rcases Prod.mk.inj hinj with ⟨_, htw⟩
  exact htw

/-- Every group automorphism `τ : MulAut PromislowGroup` (including `swapABAut`, `swapBCAut`, and
`cycleCosetsAut`) pushes nontrivial units of $\mathbb{F}_d[\mathfrak{G}]$ forward to nontrivial
units via `MonoidAlgebra.mapDomain τ`. -/
theorem isNontrivialGroupRingUnit_mapDomain_aut (d : ℕ) (τ : MulAut PromislowGroup)
    {u : MonoidAlgebra (ZMod d) PromislowGroup} (hu : IsNontrivialGroupRingUnit u) :
    IsNontrivialGroupRingUnit (MonoidAlgebra.mapDomain τ u) := by
  exact hu.mapDomain (σ := τ.toMonoidHom) τ.injective

private theorem promislowOddPowEndo_genC (r s : ℤ) :
    promislowOddPowEndo r s genC = genX ^ r * genY ^ (-s) * genC := by
  have hyi : genA * genY ^ s = genY ^ (-s) * genA := genA_mul_genY_zpow s
  calc promislowOddPowEndo r s genC
      = promislowOddPowEndo r s genA * promislowOddPowEndo r s genB := by rw [genC_def, map_mul]
    _ = genX ^ r * (genA * genY ^ s) * genB := by
        rw [promislowOddPowEndo_genA, promislowOddPowEndo_genB]; group
    _ = genX ^ r * genY ^ (-s) * genC := by
        rw [hyi, genC_def]; group

private theorem promislowOddPowEndo_genX (r s : ℤ) :
    promislowOddPowEndo r s genX = genX ^ (2 * r + 1) := by
  calc promislowOddPowEndo r s genX = (genX ^ r * genA) ^ 2 := by
        conv_lhs => rw [genX_def, map_pow, promislowOddPowEndo_genA]
    _ = genX ^ r * (genA * genX ^ r) * genA := by simp only [sq]; group
    _ = (genX ^ r * genX ^ r) * (genA * genA) := by rw [genA_mul_genX_zpow]; group
    _ = genX ^ (r + r) * genX ^ (1 : ℤ) := by rw [genA_mul_genA, ← zpow_add, zpow_one]
    _ = genX ^ (2 * r + 1) := by rw [← zpow_add]; congr 1; omega

private theorem promislowOddPowEndo_genY (r s : ℤ) :
    promislowOddPowEndo r s genY = genY ^ (2 * s + 1) := by
  calc promislowOddPowEndo r s genY = (genY ^ s * genB) ^ 2 := by
        conv_lhs => rw [genY_def, map_pow, promislowOddPowEndo_genB]
    _ = genY ^ s * (genB * genY ^ s) * genB := by simp only [sq]; group
    _ = (genY ^ s * genY ^ s) * (genB * genB) := by rw [genB_mul_genY_zpow]; group
    _ = genY ^ (s + s) * genY ^ (1 : ℤ) := by rw [genB_mul_genB, ← zpow_add, zpow_one]
    _ = genY ^ (2 * s + 1) := by rw [← zpow_add]; congr 1; omega

private theorem promislowOddPowEndo_genZ (r s : ℤ) :
    promislowOddPowEndo r s genZ = genZ := by
  have hc1 : genC * genX ^ r = genX ^ (-r) * genC := genC_mul_genX_zpow r
  have hc2 : genC * genY ^ (-s) = genY ^ s * genC := by
    simpa using genC_mul_genY_zpow (-s)
  have hxy' : genX ^ (-r) * genY ^ s = genY ^ s * genX ^ (-r) :=
    ((commute_genX_genY.zpow_left (-r)).zpow_right s).eq
  calc promislowOddPowEndo r s genZ
      = (genX ^ r * genY ^ (-s) * genC) ^ 2 := by
        conv_lhs => rw [genZ_def, map_pow, promislowOddPowEndo_genC]
    _ = genX ^ r * genY ^ (-s) * ((genC * genX ^ r) * genY ^ (-s) * genC) := by
        simp only [sq]; group
    _ = genX ^ r * genY ^ (-s) * (genX ^ (-r) * (genC * genY ^ (-s)) * genC) := by
        rw [hc1]; group
    _ = genX ^ r * (genY ^ (-s) * (genX ^ (-r) * genY ^ s)) * (genC * genC) := by
        rw [hc2]; group
    _ = (genX ^ r * genX ^ (-r)) * (genY ^ (-s) * genY ^ s) * genZ := by
        rw [hxy', genC_mul_genC]; group
    _ = genZ := by simp

private theorem promislowOddPowEndo_abelianElem (r s i j k : ℤ) :
    promislowOddPowEndo r s (abelianElem i j k) =
      abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j) k := by
  simp only [abelianElem_def, map_mul, map_zpow, promislowOddPowEndo_genX,
    promislowOddPowEndo_genY, promislowOddPowEndo_genZ, ← zpow_mul, mul_comm _ i, mul_comm _ j]

private theorem promislowOddPowEndo_normalFormMap (r s i j k : ℤ) (m : Fin 4) :
    promislowOddPowEndo r s (normalFormMap ⟨⟨i, j, k⟩, m⟩) =
      normalFormMap ⟨⟨(2 * r + 1) * i + ![0, r, 0, r] m,
        (2 * s + 1) * j + ![0, 0, s, -s] m, k⟩, m⟩ := by
  fin_cases m
  · simp [promislowOddPowEndo_abelianElem]
  · change promislowOddPowEndo r s (normalFormMap ⟨⟨i, j, k⟩, 1⟩) =
      normalFormMap ⟨⟨(2 * r + 1) * i + ![0, r, 0, r] 1,
        (2 * s + 1) * j + ![0, 0, s, -s] 1, k⟩, 1⟩
    have hm1 : (![0, r, 0, r] : Fin 4 → ℤ) 1 = r := rfl
    have hm2 : (![0, 0, s, -s] : Fin 4 → ℤ) 1 = 0 := rfl
    rw [normalFormMap_apply, normalFormMap_apply, promislowCosetRep_one, map_mul,
      promislowOddPowEndo_abelianElem, promislowOddPowEndo_genA, hm1, hm2, add_zero]
    calc abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j) k * (genX ^ r * genA)
        = abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j) k * abelianElem r 0 0 * genA := by
            simp [abelianElem_def, mul_assoc]
      _ = abelianElem ((2 * r + 1) * i + r) ((2 * s + 1) * j) k * genA := by
            rw [abelianElem_mul, add_zero, add_zero]
  · change promislowOddPowEndo r s (normalFormMap ⟨⟨i, j, k⟩, 2⟩) =
      normalFormMap ⟨⟨(2 * r + 1) * i + ![0, r, 0, r] 2,
        (2 * s + 1) * j + ![0, 0, s, -s] 2, k⟩, 2⟩
    have hm1 : (![0, r, 0, r] : Fin 4 → ℤ) 2 = 0 := rfl
    have hm2 : (![0, 0, s, -s] : Fin 4 → ℤ) 2 = s := rfl
    rw [normalFormMap_apply, normalFormMap_apply, promislowCosetRep_two, map_mul,
      promislowOddPowEndo_abelianElem, promislowOddPowEndo_genB, hm1, hm2, add_zero]
    calc abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j) k * (genY ^ s * genB)
        = abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j) k * abelianElem 0 s 0 * genB := by
            simp [abelianElem_def, mul_assoc]
      _ = abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j + s) k * genB := by
            rw [abelianElem_mul, add_zero, add_zero]
  · change promislowOddPowEndo r s (normalFormMap ⟨⟨i, j, k⟩, 3⟩) =
      normalFormMap ⟨⟨(2 * r + 1) * i + ![0, r, 0, r] 3,
        (2 * s + 1) * j + ![0, 0, s, -s] 3, k⟩, 3⟩
    have hm1 : (![0, r, 0, r] : Fin 4 → ℤ) 3 = r := rfl
    have hm2 : (![0, 0, s, -s] : Fin 4 → ℤ) 3 = -s := rfl
    rw [normalFormMap_apply, normalFormMap_apply, promislowCosetRep_three, map_mul,
      promislowOddPowEndo_abelianElem, promislowOddPowEndo_genC, hm1, hm2]
    calc abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j) k * (genX ^ r * genY ^ (-s) * genC)
        = abelianElem ((2 * r + 1) * i) ((2 * s + 1) * j) k * abelianElem r (-s) 0 * genC := by
            simp [abelianElem_def, mul_assoc]
      _ = abelianElem ((2 * r + 1) * i + r) ((2 * s + 1) * j + -s) k * genC := by
            rw [abelianElem_mul, add_zero]

/-- For every pair of integers `r, s`, the coset-fixing endomorphism `promislowOddPowEndo r s`
is injective. -/
theorem promislowOddPowEndo_injective (r s : ℤ) :
    Function.Injective (promislowOddPowEndo r s) := by
  intro g₁ g₂ h
  rcases normalFormMap_surjective g₁ with ⟨⟨⟨i₁, j₁, k₁⟩, m₁⟩, rfl⟩
  rcases normalFormMap_surjective g₂ with ⟨⟨⟨i₂, j₂, k₂⟩, m₂⟩, rfl⟩
  rw [promislowOddPowEndo_normalFormMap, promislowOddPowEndo_normalFormMap] at h
  rcases Prod.mk.inj (normalFormMap_injective h) with ⟨hijk, rfl⟩
  rcases Prod.mk.inj hijk with ⟨hi, hjk⟩
  rcases Prod.mk.inj hjk with ⟨hj, rfl⟩
  have hr : (2 * r + 1 : ℤ) ≠ 0 := by omega
  have hs : (2 * s + 1 : ℤ) ≠ 0 := by omega
  rw [mul_left_cancel₀ hr (add_right_cancel hi), mul_left_cancel₀ hs (add_right_cancel hj)]

/-- Every odd-power coset-fixing endomorphism `promislowOddPowEndo r s` pushes nontrivial units
of $\mathbb{F}_d[\mathfrak{G}]$ forward to nontrivial units. -/
theorem isNontrivialGroupRingUnit_mapDomain_promislowOddPowEndo (d : ℕ) (r s : ℤ)
    {u : MonoidAlgebra (ZMod d) PromislowGroup} (hu : IsNontrivialGroupRingUnit u) :
    IsNontrivialGroupRingUnit (MonoidAlgebra.mapDomain (promislowOddPowEndo r s) u) := by
  exact hu.mapDomain (promislowOddPowEndo_injective r s)

end FamiliesAndOrbits

end Papers.arxiv_2108_06570
