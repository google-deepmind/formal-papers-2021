module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edileno de Almeida Santos, Sergio
   Rodrigues, "Positive characteristic Darboux-Jouanolou integrability of differential forms",
   arXiv:2102.00520v1, https://arxiv.org/abs/2102.00520v1, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00520.BitmaskIrreducibles
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Characteristic-2 Exterior Helpers and Refutation Witnesses

Provides exterior-algebra calculations in characteristic `2`, the polynomial `1`-form builder
`polyForm1`, the `B₄` logarithmic dependence witness, and non-integrability properties of
`form3 B = z₂ dz₀ + B(z₀) dz₁ + B(z₀) z₁ dz₂` over `ZMod 2` (`Papers.arxiv_2102_00520`).
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial
open scoped Polynomial

section CharTwoExterior

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

/-- `2 = 0` in `MvPolynomial (Fin n) (ZMod 2)`. -/
theorem two_eq_zero_mvPoly (n : ℕ) : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) 2,
    show (2 : ZMod 2) = 0 by decide, map_zero]

/-- `2 = 0` in `FractionRing (MvPolynomial (Fin n) (ZMod 2))`. -/
theorem two_eq_zero_rat (n : ℕ) :
    (2 : FractionRing (MvPolynomial (Fin n) (ZMod 2))) = 0 := by
  rw [← map_ofNat (algebraMap (MvPolynomial (Fin n) (ZMod 2))
    (FractionRing (MvPolynomial (Fin n) (ZMod 2)))) 2, two_eq_zero_mvPoly, map_zero]

/-- In a module over a ring where `2 = 0`, negation is the identity. -/
theorem neg_eq_self_of_two_eq_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (h2 : (2 : R) = 0) (x : M) : -x = x :=
  neg_eq_of_add_eq_zero_left
    (by rw [← one_smul R x, ← add_smul, one_add_one_eq_two, h2, zero_smul])

/-- When `2 = 0`, exterior multiplication of `1`-forms commutes. -/
theorem ι_mul_comm_of_two_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : (2 : R) = 0) (a b : M) :
    ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b =
      ExteriorAlgebra.ι R b * ExteriorAlgebra.ι R a := by
  rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b),
    neg_eq_self_of_two_eq_zero h2]

/-- Embedding of a polynomial into its fraction ring preserves nonzeroness over `ZMod 2`. -/
theorem rat_algebraMap_ne_zero {n : ℕ} {F : MvPolynomial (Fin n) (ZMod 2)} (hF : F ≠ 0) :
    algebraMap (MvPolynomial (Fin n) (ZMod 2))
      (FractionRing (MvPolynomial (Fin n) (ZMod 2))) F ≠ 0 :=
  fun h ↦ hF (IsFractionRing.injective (MvPolynomial (Fin n) (ZMod 2))
    (FractionRing (MvPolynomial (Fin n) (ZMod 2))) (by simpa using h))

/-- Singleton basis element in `b.ExteriorAlgebra` equals `ExteriorAlgebra.ι R (b i)`. -/
theorem exteriorAlgebra_basis_single {R M : Type*} {n : ℕ} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis (Fin n) R M) (i : Fin n) :
    b.ExteriorAlgebra {i} = ExteriorAlgebra.ι R (b i) := by
  have hc : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  change b.ExteriorAlgebra ((⟨{i}, hc⟩ : Set.powersetCard (Fin n) 1) : Finset (Fin n)) = _
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  change ExteriorAlgebra.ιMulti R 1 (⇑b ∘ Finset.orderEmbOfFin {i} hc) = ExteriorAlgebra.ι R (b i)
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
    Function.comp_apply, Finset.orderEmbOfFin_singleton]

/-- Disjoint union product in `b.ExteriorAlgebra` when `2 = 0`. -/
theorem exteriorAlgebra_basis_mul_disjoint {R M : Type*} {n : ℕ} [CommRing R]
    [AddCommGroup M] [Module R M] (h2 : (2 : R) = 0) (b : Module.Basis (Fin n) R M)
    {s t : Finset (Fin n)} (hd : Disjoint s t) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t = b.ExteriorAlgebra (s ∪ t) := by
  let s' : Set.powersetCard (Fin n) s.card := ⟨s, rfl⟩
  let t' : Set.powersetCard (Fin n) t.card := ⟨t, rfl⟩
  have hd' : Disjoint s'.1 t'.1 := hd
  have hm := ExteriorAlgebra.basis_mul_of_disjoint b s' t' hd'
  have hu : ((Set.powersetCard.disjUnion hd' :
      Set.powersetCard (Fin n) (s.card + t.card)) : Finset (Fin n)) = s ∪ t :=
    Finset.disjUnion_eq_union s t hd
  rw [hu] at hm
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hd')) with
    hs | hs <;> rw [hs] at hm
  · simpa [s', t'] using hm
  · rwa [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
      neg_eq_self_of_two_eq_zero h2] at hm

/-- Pair exterior basis identity `ι(b i) * ι(b j) = b.ExteriorAlgebra {i, j}` when `2 = 0`. -/
theorem exteriorAlgebra_basis_pair {R M : Type*} {n : ℕ} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : (2 : R) = 0) (b : Module.Basis (Fin n) R M) {i j : Fin n} (hij : i ≠ j) :
    ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.ι R (b j) = b.ExteriorAlgebra {i, j} := by
  rw [← exteriorAlgebra_basis_single, ← exteriorAlgebra_basis_single,
    exteriorAlgebra_basis_mul_disjoint h2 b (Finset.disjoint_singleton.mpr hij)]
  rfl

private lemma exteriorAlgebra_basis_pair_mul_of_mem {R M : Type*} {n : ℕ} [CommRing R]
    [AddCommGroup M] [Module R M] (h2 : (2 : R) = 0) (b : Module.Basis (Fin n) R M)
    {i j k : Fin n} (hij : i ≠ j) (hk : k = i ∨ k = j) :
    b.ExteriorAlgebra {i, j} * ExteriorAlgebra.ι R (b k) = 0 := by
  rw [← exteriorAlgebra_basis_pair h2 b hij]
  rcases hk with rfl | rfl
  · rw [mul_assoc, ι_mul_comm_of_two_eq_zero h2 (b j), ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul]
  · rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]

private lemma exteriorAlgebra_basis_pair_mul_disjoint {R M : Type*} {n : ℕ} [CommRing R]
    [AddCommGroup M] [Module R M] (h2 : (2 : R) = 0) (b : Module.Basis (Fin n) R M)
    {s t : Finset (Fin n)} {k : Fin n} (hd : Disjoint s {k}) (hu : s ∪ {k} = t) :
    b.ExteriorAlgebra s * ExteriorAlgebra.ι R (b k) = b.ExteriorAlgebra t := by
  rw [← exteriorAlgebra_basis_single, exteriorAlgebra_basis_mul_disjoint h2 b hd, hu]

private lemma mul_exteriorAlgebra_pair_comm {R M : Type*} {n : ℕ} [CommRing R]
    [AddCommGroup M] [Module R M] (h2 : (2 : R) = 0) (b : Module.Basis (Fin n) R M)
    {i j k : Fin n} (hjk : j ≠ k) :
    ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra {j, k} =
      b.ExteriorAlgebra {j, k} * ExteriorAlgebra.ι R (b i) := by
  rw [← exteriorAlgebra_basis_pair h2 b hjk, ← mul_assoc,
    ι_mul_comm_of_two_eq_zero h2 (b i) (b j), mul_assoc,
    ι_mul_comm_of_two_eq_zero h2 (b i) (b k), ← mul_assoc]

/-- Two-dimensional exterior product of two `1`-forms in characteristic `2`. -/
theorem ext2_mul_one_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : (2 : R) = 0) (b : Module.Basis (Fin 2) R M) (a₀ a₁ c₀ c₁ : R) :
    (a₀ • ExteriorAlgebra.ι R (b 0) + a₁ • ExteriorAlgebra.ι R (b 1)) *
        (c₀ • ExteriorAlgebra.ι R (b 0) + c₁ • ExteriorAlgebra.ι R (b 1)) =
      (a₀ * c₁ + a₁ * c₀) • b.ExteriorAlgebra {0, 1} := by
  have hp := exteriorAlgebra_basis_pair h2 b (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ExteriorAlgebra.ι R (b 1) * ExteriorAlgebra.ι R (b 0) =
      b.ExteriorAlgebra {0, 1} := by rw [ι_mul_comm_of_two_eq_zero h2, hp]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    ExteriorAlgebra.ι_sq_zero, smul_zero, zero_add, add_zero, hp, h10, ← add_smul]
  rw [mul_comm c₀ a₁, mul_comm c₁ a₀, add_comm]

private lemma ext3_mul_one_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : (2 : R) = 0) (b : Module.Basis (Fin 3) R M) (a₀ a₁ a₂ c₀ c₁ c₂ : R) :
    let dx : Fin 3 → ExteriorAlgebra R M := fun i ↦ ExteriorAlgebra.ι R (b i)
    (a₀ • dx 0 + a₁ • dx 1 + a₂ • dx 2) * (c₀ • dx 0 + c₁ • dx 1 + c₂ • dx 2) =
      (a₀ * c₁ + a₁ * c₀) • b.ExteriorAlgebra {0, 1} +
      (a₀ * c₂ + a₂ * c₀) • b.ExteriorAlgebra {0, 2} +
      (a₁ * c₂ + a₂ * c₁) • b.ExteriorAlgebra {1, 2} := by
  intro dx
  have hsq : ∀ i, dx i * dx i = 0 := fun i ↦ ExteriorAlgebra.ι_sq_zero _
  have hcomm : ∀ i j, dx i * dx j = dx j * dx i := fun i j ↦ ι_mul_comm_of_two_eq_zero h2 _ _
  have h01 : dx 0 * dx 1 = b.ExteriorAlgebra {0, 1} := exteriorAlgebra_basis_pair h2 b (by decide)
  have h02 : dx 0 * dx 2 = b.ExteriorAlgebra {0, 2} := exteriorAlgebra_basis_pair h2 b (by decide)
  have h12 : dx 1 * dx 2 = b.ExteriorAlgebra {1, 2} := exteriorAlgebra_basis_pair h2 b (by decide)
  have h10 : dx 1 * dx 0 = b.ExteriorAlgebra {0, 1} := by rw [hcomm 1 0, h01]
  have h20 : dx 2 * dx 0 = b.ExteriorAlgebra {0, 2} := by rw [hcomm 2 0, h02]
  have h21 : dx 2 * dx 1 = b.ExteriorAlgebra {1, 2} := by rw [hcomm 2 1, h12]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hsq, smul_zero,
    zero_add, add_zero, h01, h02, h12, h10, h20, h21, add_smul, add_assoc]
  rw [mul_comm c₀ a₁, mul_comm c₀ a₂, mul_comm c₁ a₀, mul_comm c₁ a₂, mul_comm c₂ a₀,
    mul_comm c₂ a₁]
  abel_nf

private lemma ext3_mul_one_two {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h2 : (2 : R) = 0) (b : Module.Basis (Fin 3) R M) (a₀ a₁ a₂ u₀₁ u₀₂ u₁₂ : R) :
    let dx : Fin 3 → ExteriorAlgebra R M := fun i ↦ ExteriorAlgebra.ι R (b i)
    (a₀ • dx 0 + a₁ • dx 1 + a₂ • dx 2) *
        (u₀₁ • b.ExteriorAlgebra {0, 1} + u₀₂ • b.ExteriorAlgebra {0, 2} +
          u₁₂ • b.ExteriorAlgebra {1, 2}) =
      (a₀ * u₁₂ + a₁ * u₀₂ + a₂ * u₀₁) • b.ExteriorAlgebra {0, 1, 2} := by
  intro dx
  have kz : ∀ {i j k : Fin 3}, j ≠ k → (i = j ∨ i = k) → dx i * b.ExteriorAlgebra {j, k} = 0 :=
    fun hjk hi ↦ by
      rw [mul_exteriorAlgebra_pair_comm h2 b hjk,
        exteriorAlgebra_basis_pair_mul_of_mem h2 b hjk hi]
  have hm : ∀ (i : Fin 3) (s : Finset (Fin 3)), Disjoint {i} s → insert i s = {0, 1, 2} →
      dx i * b.ExteriorAlgebra s = b.ExteriorAlgebra {0, 1, 2} := fun i s hd hu ↦ by
    dsimp [dx]; rw [← exteriorAlgebra_basis_single, exteriorAlgebra_basis_mul_disjoint h2 b hd,
      Finset.singleton_union, hu]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    kz (by decide : (0 : Fin 3) ≠ 1) (Or.inl rfl), kz (by decide : (0 : Fin 3) ≠ 2) (Or.inl rfl),
    kz (by decide : (0 : Fin 3) ≠ 1) (Or.inr rfl), kz (by decide : (1 : Fin 3) ≠ 2) (Or.inl rfl),
    kz (by decide : (0 : Fin 3) ≠ 2) (Or.inr rfl), kz (by decide : (1 : Fin 3) ≠ 2) (Or.inr rfl),
    hm 0 {1, 2} (by decide) (by decide), hm 1 {0, 2} (by decide) (by decide),
    hm 2 {0, 1} (by decide) (by decide), smul_zero, add_zero, zero_add, ← add_smul]
  congr 1; ring

private lemma ext3_repr_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 3) R M) {u₀₁ u₀₂ u₁₂ : R}
    (h : u₀₁ • b.ExteriorAlgebra {0, 1} + u₀₂ • b.ExteriorAlgebra {0, 2} +
      u₁₂ • b.ExteriorAlgebra {1, 2} = 0) : u₀₁ = 0 ∧ u₀₂ = 0 := by
  have e : ∀ s, b.ExteriorAlgebra.repr (u₀₁ • b.ExteriorAlgebra {0, 1} +
      u₀₂ • b.ExteriorAlgebra {0, 2} + u₁₂ • b.ExteriorAlgebra {1, 2}) s = 0 := fun s ↦ by
    rw [h, map_zero, Finsupp.zero_apply]
  exact ⟨by simpa [show ({0, 2} : Finset (Fin 3)) ≠ {0, 1} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0, 1} by decide] using e {0, 1},
    by simpa [show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
      show ({1, 2} : Finset (Fin 3)) ≠ {0, 2} by decide] using e {0, 2}⟩

/-- Symplectic nondegeneracy in dimension `4` when `2 = 0`. -/
theorem ext4_symplectic_nondeg {R M : Type*} [CommRing R] [NoZeroDivisors R]
    [AddCommGroup M] [Module R M] (h2 : (2 : R) = 0) (b : Module.Basis (Fin 4) R M)
    {b1 b2 : R} (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (c : Fin 4 → R)
    (hw : (b1 • (ExteriorAlgebra.ι R (b 0) * ExteriorAlgebra.ι R (b 1)) +
        b2 • (ExteriorAlgebra.ι R (b 2) * ExteriorAlgebra.ι R (b 3))) *
        (c 0 • ExteriorAlgebra.ι R (b 0) + c 1 • ExteriorAlgebra.ι R (b 1) +
         c 2 • ExteriorAlgebra.ι R (b 2) + c 3 • ExteriorAlgebra.ι R (b 3)) = 0) :
    ∀ j, c j = 0 := by
  let dx : Fin 4 → ExteriorAlgebra R M := fun i ↦ ExteriorAlgebra.ι R (b i)
  rw [exteriorAlgebra_basis_pair h2 b (by decide : (0 : Fin 4) ≠ 1),
    exteriorAlgebra_basis_pair h2 b (by decide : (2 : Fin 4) ≠ 3)] at hw
  change (b1 • b.ExteriorAlgebra {0, 1} + b2 • b.ExteriorAlgebra {2, 3}) *
    (c 0 • dx 0 + c 1 • dx 1 + c 2 • dx 2 + c 3 • dx 3) = 0 at hw
  dsimp only [dx] at hw
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    exteriorAlgebra_basis_pair_mul_of_mem h2 b (by decide : (0 : Fin 4) ≠ 1) (Or.inl rfl),
    exteriorAlgebra_basis_pair_mul_of_mem h2 b (by decide : (0 : Fin 4) ≠ 1) (Or.inr rfl),
    exteriorAlgebra_basis_pair_mul_of_mem h2 b (by decide : (2 : Fin 4) ≠ 3) (Or.inl rfl),
    exteriorAlgebra_basis_pair_mul_of_mem h2 b (by decide : (2 : Fin 4) ≠ 3) (Or.inr rfl),
    smul_zero, add_zero, zero_add] at hw
  have hm012 := exteriorAlgebra_basis_pair_mul_disjoint h2 b
    (by decide : Disjoint ({0, 1} : Finset (Fin 4)) {2})
    (by decide : ({0, 1} : Finset (Fin 4)) ∪ {2} = {0, 1, 2})
  have hm013 := exteriorAlgebra_basis_pair_mul_disjoint h2 b
    (by decide : Disjoint ({0, 1} : Finset (Fin 4)) {3})
    (by decide : ({0, 1} : Finset (Fin 4)) ∪ {3} = {0, 1, 3})
  have hm230 := exteriorAlgebra_basis_pair_mul_disjoint h2 b
    (by decide : Disjoint ({2, 3} : Finset (Fin 4)) {0})
    (by decide : ({2, 3} : Finset (Fin 4)) ∪ {0} = {0, 2, 3})
  have hm231 := exteriorAlgebra_basis_pair_mul_disjoint h2 b
    (by decide : Disjoint ({2, 3} : Finset (Fin 4)) {1})
    (by decide : ({2, 3} : Finset (Fin 4)) ∪ {1} = {1, 2, 3})
  rw [hm012, hm013, hm230, hm231] at hw
  have ext0 : ∀ s, b.ExteriorAlgebra.repr ((b1 * c 2) • b.ExteriorAlgebra {0, 1, 2} +
      (b1 * c 3) • b.ExteriorAlgebra {0, 1, 3} + (b2 * c 0) • b.ExteriorAlgebra {0, 2, 3} +
      (b2 * c 1) • b.ExteriorAlgebra {1, 2, 3}) s = 0 := fun s ↦ by
    have h0 : (b1 * c 2) • b.ExteriorAlgebra {0, 1, 2} +
        (b1 * c 3) • b.ExteriorAlgebra {0, 1, 3} + (b2 * c 0) • b.ExteriorAlgebra {0, 2, 3} +
        (b2 * c 1) • b.ExteriorAlgebra {1, 2, 3} = 0 := by
      rw [← hw, mul_comm (c 0), mul_comm (c 1), mul_comm (c 2), mul_comm (c 3)]; abel_nf
    rw [h0, map_zero, Finsupp.zero_apply]
  have d0 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
  have d1 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 2, 3} := by decide
  have d2 : ({0, 1, 2} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
  have d3 : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 2, 3} := by decide
  have d4 : ({0, 1, 3} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
  have d5 : ({0, 2, 3} : Finset (Fin 4)) ≠ {1, 2, 3} := by decide
  have hc2 := (mul_eq_zero.mp (by
    simpa [d0.symm, d1.symm, d2.symm] using ext0 {0, 1, 2})).resolve_left hb1
  have hc3 := (mul_eq_zero.mp (by
    simpa [d0, d3.symm, d4.symm] using ext0 {0, 1, 3})).resolve_left hb1
  have hc0 := (mul_eq_zero.mp (by
    simpa [d1, d3, d5.symm] using ext0 {0, 2, 3})).resolve_left hb2
  have hc1 := (mul_eq_zero.mp (by
    simpa [d2, d4, d5] using ext0 {1, 2, 3})).resolve_left hb2
  intro j; fin_cases j <;> assumption

private lemma deRhamDiff_smul_ratKaehlerBasis (n : ℕ)
    (g : FractionRing (MvPolynomial (Fin n) (ZMod 2))) (i : Fin n) :
    KaehlerDifferential.deRhamDiff (ZMod 2) (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
      (g • ExteriorAlgebra.ι _ (ratKaehlerBasis (ZMod 2) n i)) =
      ExteriorAlgebra.ι _ (KaehlerDifferential.D (ZMod 2) _ g) *
        ExteriorAlgebra.ι _ (ratKaehlerBasis (ZMod 2) n i) := by
  rw [KaehlerDifferential.deRhamDiff_smul, ratKaehlerBasis_apply,
    KaehlerDifferential.deRhamDiff_ι_D, smul_zero, add_zero]

private lemma deRhamDiff_ι_polyDlog {K : Type*} [Field K] (n : ℕ)
    {F : MvPolynomial (Fin n) K} (hF : F ≠ 0) :
    KaehlerDifferential.deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (polyDlog K n F)) = 0 := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  let u : S := algebraMap (MvPolynomial (Fin n) K) S F
  have hu0 : u ≠ 0 := fun h ↦ hF (IsFractionRing.injective _ S (by simpa [u] using h))
  have hleib := congrArg (KaehlerDifferential.D K S) (mul_inv_cancel₀ hu0)
  rw [Derivation.map_one_eq_zero, Derivation.leibniz] at hleib
  have hDuinv : KaehlerDifferential.D K S u⁻¹ = -(u⁻¹ * u⁻¹) • KaehlerDifferential.D K S u := by
    have hsm := congrArg (u⁻¹ • ·) (eq_neg_of_add_eq_zero_left hleib)
    rw [smul_smul, inv_mul_cancel₀ hu0, one_smul, smul_neg, smul_smul] at hsm
    exact hsm.trans (neg_smul _ _).symm
  rw [polyDlog_def, map_smul, KaehlerDifferential.deRhamDiff_smul, hDuinv, map_smul,
    smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero, zero_add,
    KaehlerDifferential.deRhamDiff_ι_D, smul_zero]

/-- Every `∂`-logarithmic `1`-form in prime characteristic is de Rham closed. -/
theorem deRhamDiff_ι_of_isLogarithmicOneForm {K : Type*} [Field K] {n p : ℕ}
    [Fact p.Prime] [CharP K p] {η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]}
    (hη : IsLogarithmicOneForm K n p η) :
    KaehlerDifferential.deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ η) = 0 := by
  rcases (isLogarithmicOneForm_iff K n).mp hη with ⟨m, F, lam, hF, hlam, rfl⟩
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, KaehlerDifferential.deRhamDiff_smul,
    D_rat_eq_zero_of_mem_ratDiffConstants K n p (hlam i), map_zero, zero_mul, zero_add,
    deRhamDiff_ι_polyDlog n (hF i).ne_zero, smul_zero]

end CharTwoExterior

section PolyFormAndB4

/-- Polynomial `1`-form `∑ i, c i • dzᵢ` over `ZMod 2`. -/
noncomputable def polyForm1 (n : ℕ) (c : Fin n → MvPolynomial (Fin n) (ZMod 2)) :
    ↥(⋀[MvPolynomial (Fin n) (ZMod 2)]^1 Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]) :=
  ∑ i : Fin n, c i •
    ((polyKaehlerBasis (ZMod 2) n).exteriorPower 1 ⟨{i}, Finset.card_singleton i⟩)

/-- Unfolding lemma for `polyForm1`. -/
lemma polyForm1_def (n : ℕ) (c : Fin n → MvPolynomial (Fin n) (ZMod 2)) :
    polyForm1 n c =
      ∑ i : Fin n, c i •
        ((polyKaehlerBasis (ZMod 2) n).exteriorPower 1 ⟨{i}, Finset.card_singleton i⟩) := by
  rfl

/-- Coercion of `polyForm1` to the exterior algebra. -/
theorem coe_polyForm1 (n : ℕ) (c : Fin n → MvPolynomial (Fin n) (ZMod 2)) :
    (polyForm1 n c : ExteriorAlgebra (MvPolynomial (Fin n) (ZMod 2))
      Ω[MvPolynomial (Fin n) (ZMod 2)⁄ZMod 2]) =
      ∑ i : Fin n, c i • ExteriorAlgebra.ι _ (polyKaehlerBasis (ZMod 2) n i) := by
  rw [polyForm1, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul, ← ExteriorAlgebra.basis_eq_coe_basis, exteriorAlgebra_basis_single]

/-- Image of `polyForm1` under `toRatForm`. -/
theorem toRatForm_polyForm1 (n : ℕ) (c : Fin n → MvPolynomial (Fin n) (ZMod 2)) :
    (toRatForm (ZMod 2) n 1 (polyForm1 n c) :
      ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) (ZMod 2)))
        Ω[FractionRing (MvPolynomial (Fin n) (ZMod 2))⁄ZMod 2]) =
      ∑ i : Fin n, algebraMap (MvPolynomial (Fin n) (ZMod 2))
        (FractionRing (MvPolynomial (Fin n) (ZMod 2))) (c i) •
        ExteriorAlgebra.ι _ (ratKaehlerBasis (ZMod 2) n i) := by
  rw [coe_toRatForm_apply, coe_polyForm1, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [KaehlerDifferential.mapExterior_smul, KaehlerDifferential.mapExterior_ι,
    mapSemilinear_polyKaehlerBasis]; rfl

/-- Degree bound for `polyForm1`. -/
theorem polyForm1_mem_polyFormsOfDegree {n d : ℕ}
    {c : Fin n → MvPolynomial (Fin n) (ZMod 2)} (hc : ∀ i, (c i).totalDegree ≤ d) :
    polyForm1 n c ∈ polyFormsOfDegree (ZMod 2) n 1 d := by
  rw [mem_polyFormsOfDegree_iff]; intro s
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp s.2
  have hs : s = ⟨{j}, Finset.card_singleton j⟩ := Subtype.ext hj
  rw [polyForm1, map_sum, finsupp_sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, hs, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, MvPolynomial.mem_restrictTotalDegree]; exact hc j
  · intro i _ hij
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    have hne : (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard (Fin n) 1) ≠ s :=
      fun heq ↦ hij (Finset.singleton_injective (hj ▸ congrArg Subtype.val heq))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Nonvanishing criterion for `polyForm1`. -/
theorem polyForm1_ne_zero {n : ℕ} {c : Fin n → MvPolynomial (Fin n) (ZMod 2)} (i : Fin n)
    (hi : c i ≠ 0) : polyForm1 n c ≠ 0 := fun h0 ↦ by
  let s : Set.powersetCard (Fin n) 1 := ⟨{i}, Finset.card_singleton i⟩
  have hr := congrArg (fun ξ ↦ ((polyKaehlerBasis (ZMod 2) n).exteriorPower 1).repr ξ s) h0
  rw [polyForm1, map_sum, finsupp_sum_apply, Finset.sum_eq_single i] at hr
  · simp only [s, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hr; exact hi hr
  · intro j _ hji
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    have hne : (⟨{j}, Finset.card_singleton j⟩ : Set.powersetCard (Fin n) 1) ≠ s :=
      fun heq ↦ hji (Finset.singleton_injective (congrArg Subtype.val heq))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Univariate polynomial along `z₀` is invariant by `polyForm1 n c` if it divides `c j` for all
`j ≠ 0`. -/
theorem polyForm1_isInvariantPoly_x0 {n : ℕ} [NeZero n]
    (c : Fin n → MvPolynomial (Fin n) (ZMod 2)) {P : (ZMod 2)[X]}
    (hP : Polynomial.derivative P ≠ 0) (hdvd : ∀ j : Fin n, j ≠ 0 → P.toMvPolynomial 0 ∣ c j) :
    IsInvariantPoly (ZMod 2) n (polyForm1 n c) (P.toMvPolynomial 0) := by
  obtain ⟨hDF, hD⟩ := D_toMvPolynomial_zero (n := n) P hP
  choose q hq using hdvd
  let R := MvPolynomial (Fin n) (ZMod 2)
  let Θ : ↥(⋀[R]^2 Ω[R⁄ZMod 2]) := ∑ j : Fin n, if hj : j = 0 then 0 else
    (q j hj * MvPolynomial.pderiv 0 (P.toMvPolynomial 0)) •
      ⟨ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) n j) *
        ExteriorAlgebra.ι R (polyKaehlerBasis (ZMod 2) n 0),
        SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
          (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
  refine (isInvariantPoly_iff (ZMod 2) n).mpr ⟨hD, Θ, ?_⟩
  rw [coe_polyForm1, hDF, map_smul, Finset.sum_mul, Submodule.coe_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = 0
  · subst hj; simp
  · simp only [hj, ↓reduceDIte, Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1; rw [hq j hj]; ring

/-- Three-factor `B₄` logarithmic dependence identity over `ZMod 2` in `n ≥ 1` variables. -/
theorem rat_sum_lam_dlog_B4 (n : ℕ) [NeZero n] :
    let R := MvPolynomial (Fin n) (ZMod 2)
    let F : Fin 3 → R := ![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1]
    let lam : Fin 3 → FractionRing R := ![algebraMap R _ (X 0 ^ 4),
      algebraMap R _ (X 0 ^ 4 + 1), algebraMap R _ (X 0 ^ 4 + X 0 ^ 2 + 1)]
    (∀ i, Irreducible (F i)) ∧ Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) ∧
      (∀ i, lam i ∈ ratDiffConstants (ZMod 2) n 2 ∧ lam i ≠ 0) ∧
      (∀ i, F i ∣ (X (0 : Fin n) ^ 4 + X 0 : R)) ∧
      (∑ i : Fin 3, lam i • polyDlog (ZMod 2) n (F i)) = 0 := by
  intro R F lam
  obtain ⟨hirr_x, hirr_x1, hirr_x2, _, _, _⟩ := zmod2_low_irreds
  have hFP : F 0 = (Polynomial.X : (ZMod 2)[X]).toMvPolynomial 0 ∧
      F 1 = (Polynomial.X + 1 : (ZMod 2)[X]).toMvPolynomial 0 ∧
      F 2 = (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).toMvPolynomial 0 := by
    simp [F]
  have hIrr : ∀ i, Irreducible (F i) := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [hFP.1]; exact irreducible_toMvPolynomial 0 hirr_x
    · rw [hFP.2.1]; exact irreducible_toMvPolynomial 0 hirr_x1
    · rw [hFP.2.2]; exact irreducible_toMvPolynomial 0 hirr_x2
  have hDist : Pairwise (fun i j ↦ DistinctIrreds (ZMod 2) n (F i) (F j)) := fun i j hij ↦
    distinctIrreds_zmod2_iff.mpr fun heq ↦ by
      have hev0 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : ZMod 2))) heq
      have hev1 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ZMod 2))) heq
      fin_cases i <;> fin_cases j <;> simp [F] at hij hev0 hev1
  have eval0_ne : ∀ Q : R, MvPolynomial.eval (fun _ : Fin n ↦ (0 : ZMod 2)) Q = 1 →
      algebraMap R (FractionRing R) Q ≠ 0 := fun Q hQ ↦
    rat_algebraMap_ne_zero fun h0 ↦ by rw [h0, map_zero] at hQ; exact zero_ne_one hQ
  have h22 : 2 * 2 = 4 := rfl
  have hlam : ∀ i, lam i ∈ ratDiffConstants (ZMod 2) n 2 ∧ lam i ≠ 0 := fun i ↦ by
    fin_cases i
    · refine ⟨(mem_ratDiffConstants_iff (ZMod 2) n 2).mpr ⟨algebraMap R _ (X 0 ^ 2), ?_⟩,
        rat_algebraMap_ne_zero (pow_ne_zero 4 (X_ne_zero (R := ZMod 2) (0 : Fin n)))⟩
      rw [ratExpandHom_algebraMap]; dsimp [lam]
      rw [map_pow, expand_X, ← pow_mul, h22]
    · refine ⟨(mem_ratDiffConstants_iff (ZMod 2) n 2).mpr ⟨algebraMap R _ (X 0 ^ 2 + 1), ?_⟩,
        eval0_ne _ (by simp [zero_pow])⟩
      rw [ratExpandHom_algebraMap]; dsimp [lam]
      rw [map_add, map_pow, expand_X, map_one, ← pow_mul, h22]
    · refine ⟨(mem_ratDiffConstants_iff (ZMod 2) n 2).mpr
        ⟨algebraMap R _ (X 0 ^ 2 + X 0 + 1), ?_⟩, eval0_ne _ (by simp [zero_pow])⟩
      rw [ratExpandHom_algebraMap]; dsimp [lam]
      simp only [map_add, map_pow, expand_X, map_one, ← pow_mul, h22]; rfl
  have h2m := two_eq_zero_mvPoly n
  have hF0 : (X (0 : Fin n) ^ 4 + X 0 : R) = X 0 * ((X 0 + 1) * (X 0 ^ 2 + X 0 + 1)) := by
    calc (X (0 : Fin n) ^ 4 + X 0 : R)
        = X 0 * ((X 0 + 1) * (X 0 ^ 2 + X 0 + 1)) - 2 * (X 0 ^ 3 + X 0 ^ 2) := by ring
      _ = _ := by rw [h2m, zero_mul, sub_zero]
  have hdvd : ∀ i, F i ∣ (X (0 : Fin n) ^ 4 + X 0 : R) := fun i ↦ by
    fin_cases i <;> dsimp [F]
    · exact ⟨(X 0 + 1) * (X 0 ^ 2 + X 0 + 1), hF0⟩
    · exact ⟨X 0 * (X 0 ^ 2 + X 0 + 1), by rw [hF0]; ring⟩
    · exact ⟨X 0 * (X 0 + 1), by rw [hF0]; ring⟩
  have hdlog : (∑ i : Fin 3, lam i • polyDlog (ZMod 2) n (F i)) = 0 := by
    let alg := algebraMap R (FractionRing R)
    have hD : ∀ i, KaehlerDifferential.D (ZMod 2) _ (alg (F i)) =
        KaehlerDifferential.D (ZMod 2) _ (alg (X 0)) := fun i ↦ by
      fin_cases i
      · rfl
      · dsimp [F, alg]; rw [map_add, map_one, map_add, Derivation.map_one_eq_zero, add_zero]
      · dsimp [F, alg]
        simp only [map_add, map_pow, map_one, Derivation.map_one_eq_zero, add_zero]
        rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (FractionRing R) 2,
          Nat.cast_ofNat, two_eq_zero_rat n, zero_smul, zero_add]
    have hfac1 : (X (0 : Fin n) ^ 4 + 1 : R) = (X 0 + 1) * (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) := by
      calc (X (0 : Fin n) ^ 4 + 1 : R)
          = (X 0 + 1) * (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) - 2 * (X 0 ^ 3 + X 0 ^ 2 + X 0) := by ring
        _ = _ := by rw [h2m, zero_mul, sub_zero]
    have hfac2 : (X (0 : Fin n) ^ 4 + X 0 ^ 2 + 1 : R) =
        (X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 + 1) := by
      calc (X (0 : Fin n) ^ 4 + X 0 ^ 2 + 1 : R)
          = (X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 + 1) - 2 * (X 0 ^ 3 + X 0 ^ 2 + X 0) := by ring
        _ = _ := by rw [h2m, zero_mul, sub_zero]
    have hpoly0 : (X (0 : Fin n) ^ 3 + (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) +
        (X 0 ^ 2 + X 0 + 1) : R) = 0 := by
      calc _ = (2 : R) * (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) := by ring
        _ = 0 := by rw [h2m, zero_mul]
    have hFne : ∀ i, alg (F i) ≠ 0 := fun i ↦ rat_algebraMap_ne_zero (hIrr i).ne_zero
    have hsum_coef : ∑ i : Fin 3, lam i * (alg (F i))⁻¹ = 0 := by
      have hs0 : lam 0 * (alg (F 0))⁻¹ = alg (X 0 ^ 3) := by
        have h0 : alg (X 0) ≠ 0 := hFne 0
        rw [show lam 0 = alg (X 0 ^ 4) from rfl, show F 0 = X 0 from rfl,
          show (X (0 : Fin n) ^ 4 : R) = X 0 ^ 3 * X 0 by ring, map_mul, mul_assoc,
          mul_inv_cancel₀ h0, mul_one]
      have hs1 : lam 1 * (alg (F 1))⁻¹ = alg (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) := by
        have h1 : alg (X 0 + 1) ≠ 0 := hFne 1
        rw [show lam 1 = alg (X 0 ^ 4 + 1) from rfl, show F 1 = X 0 + 1 from rfl,
          hfac1, map_mul, mul_right_comm, mul_inv_cancel₀ h1, one_mul]
      have hs2 : lam 2 * (alg (F 2))⁻¹ = alg (X 0 ^ 2 + X 0 + 1) := by
        have h2' : alg (X 0 ^ 2 + X 0 + 1) ≠ 0 := hFne 2
        rw [show lam 2 = alg (X 0 ^ 4 + X 0 ^ 2 + 1) from rfl,
          show F 2 = X 0 ^ 2 + X 0 + 1 from rfl, hfac2, map_mul, mul_assoc,
          mul_inv_cancel₀ h2', mul_one]
      rw [Fin.sum_univ_three, hs0, hs1, hs2, ← map_add, ← map_add, hpoly0, map_zero]
    calc (∑ i : Fin 3, lam i • polyDlog (ZMod 2) n (F i))
        = ∑ i : Fin 3, (lam i * (alg (F i))⁻¹) • KaehlerDifferential.D (ZMod 2) _ (alg (X 0)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [polyDlog_def, hD i, smul_smul]
      _ = (∑ i : Fin 3, lam i * (alg (F i))⁻¹) • _ := (Finset.sum_smul).symm
      _ = 0 := by rw [hsum_coef, zero_smul]
  exact ⟨hIrr, hDist, hlam, hdvd, hdlog⟩

end PolyFormAndB4

section Form3

local notation "S3" => FractionRing (MvPolynomial (Fin 3) (ZMod 2))

/-- Polynomial `1`-form `z₂ dz₀ + B dz₁ + (B z₁) dz₂` over `ZMod 2`. -/
noncomputable def form3 (B : MvPolynomial (Fin 3) (ZMod 2)) :
    ↥(⋀[MvPolynomial (Fin 3) (ZMod 2)]^1 Ω[MvPolynomial (Fin 3) (ZMod 2)⁄ZMod 2]) :=
  polyForm1 3 ![(X 2 : MvPolynomial (Fin 3) (ZMod 2)), B, B * X 1]

/-- Unfolding lemma for `form3`. -/
lemma form3_def (B : MvPolynomial (Fin 3) (ZMod 2)) :
    form3 B = polyForm1 3 ![(X 2 : MvPolynomial (Fin 3) (ZMod 2)), B, B * X 1] := by
  rfl

/-- `form3 B` is nonzero. -/
theorem form3_ne_zero (B : MvPolynomial (Fin 3) (ZMod 2)) : form3 B ≠ 0 :=
  polyForm1_ne_zero (0 : Fin 3) (X_ne_zero (R := ZMod 2) (2 : Fin 3))

/-- Degree bound for `form3 B`. -/
theorem form3_mem_polyFormsOfDegree (B : MvPolynomial (Fin 3) (ZMod 2)) :
    form3 B ∈ polyFormsOfDegree (ZMod 2) 3 1 (max 1 B.totalDegree + 1) := by
  refine polyForm1_mem_polyFormsOfDegree fun i ↦ ?_; fin_cases i
  · simp [totalDegree_X]
  · exact Nat.le_trans (le_max_right _ _) (Nat.le_succ _)
  · exact le_trans (MvPolynomial.totalDegree_mul B (X 1)) (by rw [totalDegree_X]; omega)

private lemma toRatForm_form3 (B : MvPolynomial (Fin 3) (ZMod 2)) :
    (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) =
      algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 2) •
        ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 0) +
      algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B •
        ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 1) +
      (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B *
        algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 1)) •
        ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 2) := by
  rw [form3, toRatForm_polyForm1, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_mul, add_assoc]

private lemma form3_hcoef_alg {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x2 x1 b bp : R) :
    x2 * b + b * (1 + bp * x1) + b * x1 * bp = b * (x2 + 1) := by
  calc _ = b * (x2 + 1) + 2 * (b * x1 * bp) := by ring
    _ = b * (x2 + 1) := by rw [h2, zero_mul, add_zero]

private lemma form3_D_eq (B : MvPolynomial (Fin 3) (ZMod 2))
    (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0) :
    KaehlerDifferential.D (ZMod 2) S3 (algebraMap _ S3 B) =
      algebraMap _ S3 (MvPolynomial.pderiv 0 B) • ratKaehlerBasis (ZMod 2) 3 0 := by
  have hrep := ((ratKaehlerBasis (ZMod 2) 3).sum_repr
    (KaehlerDifferential.D (ZMod 2) S3 (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B))).symm
  rw [Fin.sum_univ_three, ratKaehlerBasis_repr_D_algebraMap, ratKaehlerBasis_repr_D_algebraMap,
    ratKaehlerBasis_repr_D_algebraMap, hBp1, hBp2, (algebraMap _ S3).map_zero, zero_smul,
    zero_smul, add_zero, add_zero] at hrep
  exact hrep

private lemma form3_deRham_t0 :
    KaehlerDifferential.deRhamDiff (ZMod 2) S3
        (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 2) •
          ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 0)) =
      (ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra {0, 2} := by
  rw [deRhamDiff_smul_ratKaehlerBasis,
    show KaehlerDifferential.D (ZMod 2) S3
        (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 2)) = ratKaehlerBasis (ZMod 2) 3 2 from
      (ratKaehlerBasis_apply (ZMod 2) 3 2).symm,
    ι_mul_comm_of_two_eq_zero (two_eq_zero_rat 3),
    exteriorAlgebra_basis_pair (two_eq_zero_rat 3) (ratKaehlerBasis (ZMod 2) 3)
      (by decide : (0 : Fin 3) ≠ 2)]

private lemma form3_deRham_t1 (B : MvPolynomial (Fin 3) (ZMod 2))
    (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0) :
    KaehlerDifferential.deRhamDiff (ZMod 2) S3
        (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B •
          ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 1)) =
      algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (MvPolynomial.pderiv 0 B) •
        (ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra {0, 1} := by
  rw [deRhamDiff_smul_ratKaehlerBasis, form3_D_eq B hBp1 hBp2, map_smul, smul_mul_assoc,
    exteriorAlgebra_basis_pair (two_eq_zero_rat 3) (ratKaehlerBasis (ZMod 2) 3)
      (by decide : (0 : Fin 3) ≠ 1)]

private lemma form3_deRham_t2 (B : MvPolynomial (Fin 3) (ZMod 2))
    (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0) :
    KaehlerDifferential.deRhamDiff (ZMod 2) S3
        ((algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B *
            algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 1)) •
          ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 2)) =
      (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (MvPolynomial.pderiv 0 B) *
          algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 1)) •
        (ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra {0, 2} +
        algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B •
          (ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra {1, 2} := by
  have h2S : (2 : S3) = 0 := two_eq_zero_rat 3
  have hDx1 : ExteriorAlgebra.ι S3 (KaehlerDifferential.D (ZMod 2) S3
        (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 1))) =
      ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 1) := by
    rw [ratKaehlerBasis_apply]
  rw [deRhamDiff_smul_ratKaehlerBasis, Derivation.leibniz, map_add, map_smul, map_smul,
    form3_D_eq B hBp1 hBp2, map_smul, hDx1, add_mul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, smul_smul,
    mul_comm (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 1)) _,
    exteriorAlgebra_basis_pair h2S (ratKaehlerBasis (ZMod 2) 3) (by decide : (0 : Fin 3) ≠ 2),
    exteriorAlgebra_basis_pair h2S (ratKaehlerBasis (ZMod 2) 3) (by decide : (1 : Fin 3) ≠ 2),
    add_comm]

private lemma form3_deRham_eq (B : MvPolynomial (Fin 3) (ZMod 2))
    (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0) :
    KaehlerDifferential.deRhamDiff (ZMod 2) S3
        (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) =
      algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (MvPolynomial.pderiv 0 B) •
          (ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra {0, 1} +
        (1 + algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (MvPolynomial.pderiv 0 B) *
            algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 1)) •
          (ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra {0, 2} +
        algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B •
          (ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra {1, 2} := by
  have deRham_add : ∀ u v : ExteriorAlgebra S3 Ω[S3⁄ZMod 2],
      KaehlerDifferential.deRhamDiff (ZMod 2) S3 (u + v) =
        KaehlerDifferential.deRhamDiff (ZMod 2) S3 u +
          KaehlerDifferential.deRhamDiff (ZMod 2) S3 v :=
    fun u v ↦ (KaehlerDifferential.deRhamDiff (ZMod 2) S3).map_add u v
  rw [toRatForm_form3, deRham_add, deRham_add, form3_deRham_t0,
    form3_deRham_t1 B hBp1 hBp2, form3_deRham_t2 B hBp1 hBp2, add_smul, one_smul]
  abel

private lemma form3_wedge_deRhamDiff_ne_zero (B : MvPolynomial (Fin 3) (ZMod 2))
    (hB0 : B ≠ 0) (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0) :
    (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) *
      KaehlerDifferential.deRhamDiff (ZMod 2) S3
        (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) ≠ 0 := by
  let x : Fin 3 → S3 := fun i ↦ algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X i)
  let dx : Fin 3 → ExteriorAlgebra S3 Ω[S3⁄ZMod 2] :=
    fun i ↦ ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 i)
  let b : S3 := algebraMap _ S3 B
  have h2S : (2 : S3) = 0 := two_eq_zero_rat 3
  rw [form3_deRham_eq B hBp1 hBp2, toRatForm_form3]
  change (x 2 • dx 0 + b • dx 1 + (b * x 1) • dx 2) * _ ≠ 0
  rw [ext3_mul_one_two h2S (ratKaehlerBasis (ZMod 2) 3)]
  dsimp only [x, b]
  rw [form3_hcoef_alg h2S]
  have hx21 : x 2 + 1 ≠ 0 := by
    dsimp [x]; rw [← map_one (algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3), ← map_add]
    exact rat_algebraMap_ne_zero fun h0 ↦ by
      have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (0 : ZMod 2))) h0
      rw [map_add, map_one, eval_X, zero_add, map_zero] at h1
      exact one_ne_zero h1
  exact smul_ne_zero (mul_ne_zero (rat_algebraMap_ne_zero hB0) hx21)
    ((ratKaehlerBasis (ZMod 2) 3).ExteriorAlgebra.ne_zero _)

private lemma form3_coe_ι (B : MvPolynomial (Fin 3) (ZMod 2)) :
    ∃ ω1 : Ω[S3⁄ZMod 2],
      (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) =
        ExteriorAlgebra.ι S3 ω1 := by
  refine ⟨algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X 2) • ratKaehlerBasis (ZMod 2) 3 0 +
    algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 B • ratKaehlerBasis (ZMod 2) 3 1 +
    algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (B * X 1) • ratKaehlerBasis (ZMod 2) 3 2, ?_⟩
  rw [toRatForm_form3]
  simp only [map_add, map_smul, map_mul, add_assoc]

/-- When `B ≠ 0` depends only on `z₀`, no `1`-form `η` satisfies `form3 B ∧ η = d(form3 B)`. -/
theorem form3_no_deRham_eq (B : MvPolynomial (Fin 3) (ZMod 2))
    (hB0 : B ≠ 0) (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0) :
    ¬ ∃ η : Ω[S3⁄ZMod 2],
      (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) *
          ExteriorAlgebra.ι S3 η =
        KaehlerDifferential.deRhamDiff (ZMod 2) S3
          (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) := by
  rintro ⟨η, hη⟩; obtain ⟨ω1, hω1⟩ := form3_coe_ι B
  have hmul := congrArg
    ((toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) * ·) hη
  rw [← mul_assoc, hω1, ExteriorAlgebra.ι_sq_zero, zero_mul, ← hω1] at hmul
  exact form3_wedge_deRhamDiff_ne_zero B hB0 hBp1 hBp2 hmul.symm

/-- When `B ≠ 0` depends only on `z₀`, `form3 B` admits no rational integrating factor. -/
theorem form3_no_integratingFactor (B : MvPolynomial (Fin 3) (ZMod 2))
    (hB0 : B ≠ 0) (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0) :
    ¬ ∃ f : S3, IsIntegratingFactor (ZMod 2) 3 (toRatForm (ZMod 2) 3 1 (form3 B)) f := by
  rintro ⟨f, hf⟩; obtain ⟨hf0, hdf⟩ := (isIntegratingFactor_iff (ZMod 2) 3).mp hf
  obtain ⟨ω1, hω1⟩ := form3_coe_ι B; rw [KaehlerDifferential.deRhamDiff_smul] at hdf
  have hmul := congrArg
    ((toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) * ·) hdf
  rw [mul_zero, mul_add, hω1, ← mul_assoc, ι_mul_comm_of_two_eq_zero (two_eq_zero_rat 3),
    mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero, zero_add, mul_smul_comm, ← hω1] at hmul
  exact form3_wedge_deRhamDiff_ne_zero B hB0 hBp1 hBp2 ((smul_eq_zero.mp hmul).resolve_left hf0)

private lemma form3_smul_closed_eq_zero (B : MvPolynomial (Fin 3) (ZMod 2))
    (hB0 : B ≠ 0) (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0)
    {h : S3}
    (hd : KaehlerDifferential.deRhamDiff (ZMod 2) S3
      (h • (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2])) = 0) :
    h = 0 := by
  obtain ⟨ω1, hω1⟩ := form3_coe_ι B
  rw [KaehlerDifferential.deRhamDiff_smul] at hd
  have hmul := congrArg
    ((toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) * ·) hd
  rw [mul_zero, mul_add, hω1, ← mul_assoc, ι_mul_comm_of_two_eq_zero (two_eq_zero_rat 3),
    mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero, zero_add, mul_smul_comm, ← hω1] at hmul
  exact (smul_eq_zero.mp hmul).resolve_right (form3_wedge_deRhamDiff_ne_zero B hB0 hBp1 hBp2)

/-- Every closed tangent `1`-form to `form3 B` vanishes when `B ≠ 0` depends only on `z₀`. -/
theorem form3_closed_wedge_eq_zero (B : MvPolynomial (Fin 3) (ZMod 2))
    (hB0 : B ≠ 0) (hBp1 : MvPolynomial.pderiv 1 B = 0) (hBp2 : MvPolynomial.pderiv 2 B = 0)
    {η : Ω[S3⁄ZMod 2]}
    (hd : KaehlerDifferential.deRhamDiff (ZMod 2) S3 (ExteriorAlgebra.ι S3 η) = 0)
    (hw : (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) *
      ExteriorAlgebra.ι S3 η = 0) : η = 0 := by
  let x : Fin 3 → S3 := fun i ↦ algebraMap (MvPolynomial (Fin 3) (ZMod 2)) S3 (X i)
  let dx : Fin 3 → ExteriorAlgebra S3 Ω[S3⁄ZMod 2] :=
    fun i ↦ ExteriorAlgebra.ι S3 (ratKaehlerBasis (ZMod 2) 3 i)
  let c : Fin 3 → S3 := fun j ↦ (ratKaehlerBasis (ZMod 2) 3).repr η j
  have hη_sum : η = ∑ j : Fin 3, c j • ratKaehlerBasis (ZMod 2) 3 j :=
    ((ratKaehlerBasis (ZMod 2) 3).sum_repr η).symm
  let b : S3 := algebraMap _ S3 B
  have hιη : ExteriorAlgebra.ι S3 η = c 0 • dx 0 + c 1 • dx 1 + c 2 • dx 2 := by
    rw [hη_sum, map_sum, Fin.sum_univ_three]
    simp only [dx, map_smul, add_assoc]
  have h2S : (2 : S3) = 0 := two_eq_zero_rat 3
  rw [toRatForm_form3, hιη] at hw
  change (x 2 • dx 0 + b • dx 1 + (b * x 1) • dx 2) * (c 0 • dx 0 + c 1 • dx 1 + c 2 • dx 2) =
    0 at hw
  rw [ext3_mul_one_one h2S (ratKaehlerBasis (ZMod 2) 3)] at hw
  obtain ⟨hc1_rel, hc2_rel⟩ := ext3_repr_eq_zero (ratKaehlerBasis (ZMod 2) 3) hw
  have hx2 : x 2 ≠ 0 := rat_algebraMap_ne_zero (X_ne_zero (2 : Fin 3))
  let h : S3 := c 0 / x 2
  have hc0 : c 0 = h * x 2 := (div_mul_cancel₀ (c 0) hx2).symm
  have hc1 : c 1 = h * b := by
    have heq := eq_neg_of_add_eq_zero_left hc1_rel
    rw [neg_eq_self_of_two_eq_zero h2S, mul_comm (x 2) (c 1)] at heq
    have hd1 := congrArg (· / x 2) heq; rw [mul_div_cancel_right₀ _ hx2] at hd1
    dsimp [h]; rw [hd1, mul_comm b (c 0), mul_div_right_comm]
  have hc2 : c 2 = h * (b * x 1) := by
    have heq := eq_neg_of_add_eq_zero_left hc2_rel
    rw [neg_eq_self_of_two_eq_zero h2S, mul_comm (x 2) (c 2)] at heq
    have hd2 := congrArg (· / x 2) heq; rw [mul_div_cancel_right₀ _ hx2] at hd2
    dsimp [h]; rw [hd2, mul_comm (b * x 1) (c 0), mul_div_right_comm]
  have hι_hω : ExteriorAlgebra.ι S3 η =
      h • (toRatForm (ZMod 2) 3 1 (form3 B) : ExteriorAlgebra S3 Ω[S3⁄ZMod 2]) := by
    rw [hιη, toRatForm_form3]
    change c 0 • dx 0 + c 1 • dx 1 + c 2 • dx 2 =
      h • (x 2 • dx 0 + b • dx 1 + (b * x 1) • dx 2)
    rw [hc0, hc1, hc2, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  rw [hι_hω] at hd
  have hh0 : h = 0 := form3_smul_closed_eq_zero B hB0 hBp1 hBp2 hd
  rw [hη_sum, Fin.sum_univ_three, hc0, hc1, hc2, hh0]
  simp only [zero_mul, zero_smul, add_zero]

end Form3

end Papers.arxiv_2102_00520
