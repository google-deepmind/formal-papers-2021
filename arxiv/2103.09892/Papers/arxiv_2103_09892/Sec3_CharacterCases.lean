module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen P. Humphries, Nathan L. Nicholson,
   "Difference sets disjoint from a subgroup II: groups of order $4p^2$", arXiv:2103.09892,
   https://arxiv.org/abs/2103.09892, DOI: https://doi.org/10.1007/s00373-021-02355-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MenonDifferenceSet.Drad
public import PaperLib.Combinatorics.MenonDifferenceSet.PresentedGroups

import Papers.arxiv_2103_09892.Defs
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Section 3: Linear Character Obstructions and the Cases $G_{11}$ and $G_{14}$

Formalization of Section 3 (`main.tex:186-310`) of Humphries–Nicholson (`arXiv:2103.09892`)
under standard Lean axioms: linear character obstruction (Lemma 3.1), cyclotomic
independence and `i ∉ ℚ(ζ_p)`, normal subgroups and elimination of $G_{11}(p)$ (every odd prime
`p`), and involution closure and elimination of $G_{14}(p, f)$ (`f^2 ≡ -1 mod p`).

## Main declarations

- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_of_linear_char_subfield`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_of_linear_char_field`
- `Papers.arxiv_2103_09892.cyclotomic_rat_coeff_all_eq`
- `Papers.arxiv_2103_09892.not_mem_cyclotomic_subfield_I`
- `Papers.arxiv_2103_09892.iiamsG11_normal_subgroup_eq_Z_or_Y`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG11_Z`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG11_Y`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG11`
- `Papers.arxiv_2103_09892.not_isDradGroup_iiamsG11`
- `Papers.arxiv_2103_09892.iiamsG14_closure_involutions_eq`
- `Papers.arxiv_2103_09892.iiamsG14_drad_subgroup_eq`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG14`
- `Papers.arxiv_2103_09892.not_isDradGroup_iiamsG14`

## Source correspondence

- `main.tex` (`arXiv:2103.09892`):
  - Lemma 3.1 (`main.tex:190-202`): `not_isDradDifferenceSet_of_linear_char_subfield`,
    `not_isDradDifferenceSet_of_linear_char_field`.
  - `main.tex:206-295`: Case $G_{11}(p)$ (`iiamsG11_normal_subgroup_eq_Z_or_Y`,
    `not_isDradDifferenceSet_iiamsG11_Z`, `not_isDradDifferenceSet_iiamsG11_Y`,
    `not_isDradDifferenceSet_iiamsG11`, `not_isDradGroup_iiamsG11`, proved for all odd primes `p`).
  - `main.tex:298-305`: Case $G_{14}(p, f)$ (`iiamsG14_closure_involutions_eq`,
    `iiamsG14_drad_subgroup_eq`, `not_isDradDifferenceSet_iiamsG14`, `not_isDradGroup_iiamsG14`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09892

open PresentedGroup PaperLib.Combinatorics.MenonDifferenceSet PaperLib.GroupTheory

/-! ### 1. Linear character obstruction (Lemma 3.1, `main.tex:190-202`) -/

/-- Linear character DRAD obstruction over a complex subfield `K` not containing `Complex.I`
(Lemma 3.1, `main.tex:190-202`). -/
theorem not_isDradDifferenceSet_of_linear_char_subfield {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {v k l : ℕ} {H : Subgroup G} [Fintype H] {D : Finset G}
    (K : Subfield ℂ) (hI : Complex.I ∉ K) {χ : G →* ℂˣ} (hval : ∀ g : G, (χ g : ℂ) ∈ K)
    (hχ : ∃ g : G, χ g ≠ 1) (hχH : ∑ h : H, (χ h : ℂ) = 0) :
    ¬ D.IsDradDifferenceSet v k l H :=
  Finset.not_isDradDifferenceSet_of_subfield_complex K hI hval hχ hχH

/-- Linear character DRAD obstruction over any characteristic-zero field `K` in which `-1` is not
a square (Lemma 3.1, `main.tex:190-202`). -/
theorem not_isDradDifferenceSet_of_linear_char_field {G K : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Field K] [CharZero K] {v k l : ℕ} {H : Subgroup G} [Fintype H]
    {D : Finset G} (hno : ¬ ∃ i : K, i ^ 2 = -1) {χ : G →* Kˣ}
    (hχ : ∃ g : G, χ g ≠ 1) (hχH : ∑ h : H, (χ h : K) = 0) : ¬ D.IsDradDifferenceSet v k l H :=
  Finset.not_isDradDifferenceSet_of_not_exists_sq_eq_neg_one hno hχ hχH

private lemma sum_subgroup_char_eq_zero {G : Type*} [Group G] {H : Subgroup G} [Fintype H]
    (χ : G →* ℂˣ) {h₀ : G} (hh₀ : h₀ ∈ H) (hχ : χ h₀ ≠ 1) : ∑ h : H, (χ h : ℂ) = 0 := by
  have hmul : (χ h₀ : ℂ) * ∑ h : H, (χ h : ℂ) = ∑ h : H, (χ h : ℂ) := by
    rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft (⟨h₀, hh₀⟩ : H)) _ _ fun h ↦ by
      simp [map_mul]
  exact (mul_eq_zero.mp (by linear_combination hmul : ((χ h₀ : ℂ) - 1) * _ = 0)).resolve_left
    fun h0 ↦ hχ (Units.ext (sub_eq_zero.mp h0))

/-! ### 2. Cyclotomic rational-coefficient and `I ∉ ℚ(ζ_p)` lemmas (`main.tex:219, 275, 281`) -/

/-- Rational linear dependence of the `p` powers of a primitive `p`-th root (`main.tex:281`). -/
theorem cyclotomic_rat_coeff_all_eq {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (a : Fin p → ℚ) (hsum : ∑ u : Fin p, (a u : ℂ) * ζ ^ (u : ℕ) = 0) :
    ∀ u v : Fin p, a u = a v := by
  have : Fact p.Prime := ⟨hp⟩
  let f : Polynomial ℚ := ∑ u : Fin p, Polynomial.C (a u) * Polynomial.X ^ (u : ℕ)
  have hf_coeff (u : Fin p) : f.coeff (u : ℕ) = a u := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single u] <;>
      simp +contextual [Fin.val_ne_of_ne, eq_comm]
  obtain ⟨q, hfq⟩ := (hζ.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat hp.pos)) ▸
    minpoly.dvd ℚ ζ (by simpa [f] using hsum : Polynomial.aeval ζ f = 0)
  have hqC : q = Polynomial.C (q.coeff 0) := if hq : q = 0 then by simp [hq] else by
    have hfd : f.natDegree ≤ p - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N _ ↦
      (Polynomial.finsetSum_coeff _ _ _).trans
        (Finset.sum_eq_zero fun u _ ↦ by simp [show N ≠ (u : ℕ) by omega])
    have hdm := congrArg Polynomial.natDegree hfq
    rw [Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero p ℚ) hq,
      Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at hdm
    exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hf_const (u : Fin p) : a u = q.coeff 0 := by
    rw [← hf_coeff u, hfq, hqC, Polynomial.coeff_mul_C, Polynomial.cyclotomic_prime,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (u : ℕ)] <;> simp +contextual [eq_comm, Finset.mem_range.mpr u.isLt]
  intro u v; rw [hf_const u, hf_const v]

/-- For odd prime `p` and primitive `p`-th root `ζ : ℂ`, `I ∉ ℚ(ζ)` (`main.tex:219, 275`). -/
theorem not_mem_cyclotomic_subfield_I {p : ℕ} (hp : p.Prime) (hodd : Odd p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) : Complex.I ∉ IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hζ₀ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  let e := hζ₀.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat hp.pos)
  let φ : CyclotomicField p ℚ →ₐ[ℚ] ℂ := e.symm ⟨ζ, (mem_primitiveRoots hp.pos).mpr hζ⟩
  have hφζ : φ (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) = ζ :=
    (hζ₀.embeddingsEquivPrimitiveRoots_apply_coe ℂ _ φ).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨ζ, (mem_primitiveRoots hp.pos).mpr hζ⟩))
  intro hI; obtain ⟨r, hr⟩ := (IntermediateField.adjoin_le_iff.mpr (by
    rintro x rfl; exact ⟨_, hφζ⟩) : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) ≤ φ.fieldRange) hI
  exact CyclotomicField.not_isSquare_neg_one_of_odd hodd ⟨r, by
    rw [← sq]; exact φ.toRingHom.injective (by rw [map_pow, hr, Complex.I_sq, map_neg, map_one])⟩

/-! ### 3. Shared semidirect normal-form helpers and character-sum elimination -/

private noncomputable def unitI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩

private lemma unitI_pow_four : unitI ^ 4 = 1 := Units.ext (by simp [unitI])

private lemma zmodFour_zero_or_two_of_sq {w : Multiplicative (ZMod 4)} (hw : w ^ 2 = 1) :
    Multiplicative.toAdd w = 0 ∨ Multiplicative.toAdd w = 2 :=
  (by decide : ∀ r : ZMod 4, (2 : ℕ) • r = 0 → r = 0 ∨ r = 2) _ (Multiplicative.ofAdd.injective
    (by simpa only [ofAdd_nsmul, ofAdd_toAdd, ofAdd_zero] using hw))

private lemma zmodFour_zero_or_two_of_pow_two_mul_odd {w : Multiplicative (ZMod 4)} {p : ℕ}
    (hodd : Odd p) (hw : w ^ (2 * p) = 1) :
    Multiplicative.toAdd w = 0 ∨ Multiplicative.toAdd w = 2 := by
  apply zmodFour_zero_or_two_of_sq; rcases hodd with ⟨t, rfl⟩
  have hw4 : w ^ 4 = 1 := Multiplicative.toAdd.injective
    (by rw [toAdd_pow, toAdd_one]; exact (by decide : ∀ r : ZMod 4, (4 : ℕ) • r = 0) _)
  rwa [show 2 * (2 * t + 1) = 4 * t + 2 by ring, pow_add, pow_mul, hw4, one_pow, one_mul] at hw

private lemma zmodTwo_ne_zero {p : ℕ} (hp : p.Prime) (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩; intro h; have hp2 : p = 2 := by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    have := hp.two_le; omega
  rw [hp2] at hodd; exact absurd hodd (by decide)

private lemma zmodProd_pow_eq_one {p : ℕ} (a : Multiplicative (ZMod p × ZMod p)) : a ^ p = 1 := by
  induction a using Multiplicative.rec with
  | ofAdd v => rw [← ofAdd_nsmul, show p • v = 0 by ext <;> simp, ofAdd_zero]

private lemma semidirect_inl_mul_inr {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (a : N) (b : G) : (SemidirectProduct.inl a : N ⋊[φ] G) * SemidirectProduct.inr b = ⟨a, b⟩ :=
  by ext <;> simp

private lemma subgroup_second_gen_eq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (hpres : ∀ b : ZMod p, (α (0, b)).1 = 0) (e : G ≃* SemidirectThreeGen p α hα)
    {gy gz : G} (hgy : e gy = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)))
    (hgz : e gz = SemidirectProduct.inr (Multiplicative.ofAdd 1)) :
    (∀ g : G, g ∈ Subgroup.closure {gy, gz ^ 2} ↔
      (Multiplicative.toAdd (e g).left).1 = 0 ∧
        (Multiplicative.toAdd (e g).right = 0 ∨ Multiplicative.toAdd (e g).right = 2)) ∧
      Nat.card (Subgroup.closure {gy, gz ^ 2}) = 2 * p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hα_fst (v : ZMod p × ZMod p) (ha : v.1 = 0) : (α v).1 = 0 :=
    (Prod.ext ha rfl : v = (0, v.2)).symm ▸ hpres v.2
  have hαs_fst (v : ZMod p × ZMod p) (hv : v.1 = 0) : (α.symm v).1 = 0 :=
    (show α.symm v = α (α (α v)) by simpa using (hα (α.symm v)).symm) ▸
      hα_fst _ (hα_fst _ (hα_fst _ hv))
  have hact (w : Multiplicative (ZMod 4)) (a : Multiplicative (ZMod p × ZMod p))
      (ha : (Multiplicative.toAdd a).1 = 0) :
      (Multiplicative.toAdd (zmodFourAction α hα w a)).1 = 0 := by
    induction w using Multiplicative.rec with | ofAdd r =>
    induction a using Multiplicative.rec with | ofAdd v =>
    rcases (by revert r; decide : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · exact ha
    · rw [zmodFourAction_ofAdd_one]; exact hαs_fst v ha
    · rw [zmodFourAction_ofAdd_two_apply, toAdd_ofAdd]; exact hαs_fst _ (hαs_fst v ha)
    · rw [zmodFourAction_ofAdd_three_apply, toAdd_ofAdd]; exact hα_fst v ha
  let S : Subgroup G :=
    { carrier := {g | (Multiplicative.toAdd (e g).left).1 = 0 ∧
        (Multiplicative.toAdd (e g).right = 0 ∨ Multiplicative.toAdd (e g).right = 2)}
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ ⟨by
        rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, Prod.fst_add, h₁.1, zero_add]
        exact hact _ _ h₂.1, by
        rw [map_mul, SemidirectProduct.mul_right, toAdd_mul]
        rcases h₁.2 with a | a <;> rcases h₂.2 with b | b <;> rw [a, b] <;> decide⟩
      one_mem' := ⟨by simp, Or.inl (by simp)⟩
      inv_mem' := fun {g} h ↦ ⟨by
        rw [map_inv, SemidirectProduct.inv_left]
        exact hact _ _ (by rw [toAdd_inv, Prod.fst_neg, h.1, neg_zero]), by
        rw [map_inv, SemidirectProduct.inv_right, toAdd_inv]
        rcases h.2 with a | a <;> rw [a] <;> decide⟩ }
  have hz2 : e (gz ^ 2) = SemidirectProduct.inr (Multiplicative.ofAdd 2) := by
    rw [map_pow, hgz, ← map_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_ofNat]
  have he_gen (b : ZMod p) (t : Bool) : e (gy ^ b.val * (if t then gz ^ 2 else 1)) =
      ⟨Multiplicative.ofAdd (0, b), if t then Multiplicative.ofAdd 2 else 1⟩ := by
    have hy : e (gy ^ b.val) = SemidirectProduct.inl (Multiplicative.ofAdd (0, b)) := by
      rw [map_pow, hgy, ← map_pow SemidirectProduct.inl, ← ofAdd_nsmul]; congr 2; ext <;> simp
    cases t
    · simp [hy]
    · change e (gy ^ b.val * gz ^ 2) = ⟨Multiplicative.ofAdd (0, b), Multiplicative.ofAdd 2⟩
      rw [map_mul, hy, hz2, semidirect_inl_mul_inr]
  let eqv : ZMod p × Bool ≃ S :=
    { toFun := fun ⟨b, t⟩ ↦ ⟨gy ^ b.val * (if t then gz ^ 2 else 1),
        ⟨by rw [he_gen]; rfl, by rw [he_gen]; cases t <;> simp⟩⟩
      invFun := fun g ↦ ((Multiplicative.toAdd (e g.1).left).2,
        decide (Multiplicative.toAdd (e g.1).right = 2))
      left_inv := fun ⟨b, t⟩ ↦ Prod.ext (by dsimp only; rw [he_gen]; simp) (by
        dsimp only; rw [he_gen]; dsimp only
        cases t
        · simp only [Bool.false_eq_true, ↓reduceIte, toAdd_one, decide_eq_false_iff_not]; decide
        · simp)
      right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext (e.injective (by
        rw [he_gen]; refine SemidirectProduct.ext
          (Multiplicative.toAdd.injective (Prod.ext hg.1.symm rfl)) ?_
        dsimp only; split_ifs with hdec <;> simp only [decide_eq_true_eq] at hdec <;>
          exact Multiplicative.toAdd.injective
            (by first | exact hdec.symm | exact (hg.2.resolve_right hdec).symm))) }
  have hcl : Subgroup.closure {gy, gz ^ 2} = S := le_antisymm ((Subgroup.closure_le _).mpr (by
      rintro g (rfl | rfl)
      · exact ⟨by rw [hgy]; rfl, Or.inl (by rw [hgy]; rfl)⟩
      · exact ⟨by rw [hz2]; rfl, Or.inr (by rw [hz2]; rfl)⟩)) fun g hg ↦ by
    have hmem : ∀ x : ZMod p × Bool, (eqv x).1 ∈ Subgroup.closure {gy, gz ^ 2} := fun ⟨b, t⟩ ↦
      mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _) (by
        cases t <;> [exact Subgroup.one_mem _;
          exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))])
    have heq : (eqv (eqv.symm ⟨g, hg⟩)).1 = g := congrArg Subtype.val (eqv.right_inv ⟨g, hg⟩)
    rw [← heq]; exact hmem (eqv.symm ⟨g, hg⟩)
  refine ⟨fun g ↦ by rw [hcl]; rfl, ?_⟩; rw [hcl, Nat.card_congr eqv.symm, Nat.card_prod,
    Nat.card_zmod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; decide, mul_comm]

private lemma not_isDradDifferenceSet_of_threeGen_second_gen {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {p v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hcard : Fintype.card G = 4 * p ^ 2) (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p))
    (hα : ∀ v, α (α (α (α v))) = v) (hpres : ∀ b : ZMod p, (α (0, b)).1 = 0)
    (e : G ≃* SemidirectThreeGen p α hα) {gx gy gz : G}
    (hgx : e gx = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)))
    (hgy : e gy = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)))
    (hgz : e gz = SemidirectProduct.inr (Multiplicative.ofAdd 1))
    (hsymm : ∀ s : SemidirectThreeGen p α hα, e.symm s =
      gx ^ (Multiplicative.toAdd s.left).1.val * gy ^ (Multiplicative.toAdd s.left).2.val *
        gz ^ (Multiplicative.toAdd s.right).val)
    {D : Finset G} (hD : D.IsDradDifferenceSet v k l (Subgroup.closure {gy, gz ^ 2}))
    (χ₀ : ∀ uζ : ℂˣ, uζ ^ p = 1 → Fin p → G →* ℂˣ)
    (hχx₀ : ∀ uζ hu (m : Fin p), (χ₀ uζ hu m gx : ℂ) = (uζ : ℂ) ^ (m : ℕ))
    (hχy₀ : ∀ uζ hu (m : Fin p), (χ₀ uζ hu m gy : ℂ) = 1)
    (hχz₀ : ∀ uζ hu (m : Fin p), (χ₀ uζ hu m gz : ℂ) = Complex.I) : False := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩
  let H := Subgroup.closure {gy, gz ^ 2}
  have he_img (j k : Fin p) (w : Fin 4) : e (gx ^ (j : ℕ) * gy ^ (k : ℕ) * gz ^ (w : ℕ)) =
      ⟨Multiplicative.ofAdd ((j : ZMod p), (k : ZMod p)),
        Multiplicative.ofAdd ((w : ℕ) : ZMod 4)⟩ := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, hgx, hgy, hgz,
      ← map_pow SemidirectProduct.inl, ← map_pow SemidirectProduct.inl,
      ← map_pow SemidirectProduct.inr, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul, ← map_mul,
      ← ofAdd_add, semidirect_inl_mul_inr]; congr 2 <;> [ext <;> simp; simp]
  let neqv : Fin p × Fin p × Fin 4 ≃ G :=
    { toFun := fun ⟨j, k, w⟩ ↦ gx ^ (j : ℕ) * gy ^ (k : ℕ) * gz ^ (w : ℕ)
      invFun := fun g ↦ ⟨⟨(Multiplicative.toAdd (e g).left).1.val, ZMod.val_lt _⟩,
        ⟨(Multiplicative.toAdd (e g).left).2.val, ZMod.val_lt _⟩,
        ⟨(Multiplicative.toAdd (e g).right).val, ZMod.val_lt _⟩⟩
      left_inv := fun ⟨j, k, w⟩ ↦ by have h := he_img j k w; ext <;> simp [h,
        ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt k.isLt,
        ZMod.val_natCast_of_lt w.isLt]
      right_inv := fun g ↦ by simpa only [hsymm] using e.symm_apply_apply g }
  have hsub := (subgroup_second_gen_eq hp α hα hpres e hgy hgz).1
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let uζ : ℂˣ := Units.mk0 ζ (hζ.ne_zero hp.ne_zero)
  let χ := χ₀ uζ (Units.ext (by simpa [uζ] using hζ.pow_eq_one))
  have hH_card : Nat.card H = 2 * p := (drad_four_mul_prime_sq_params hp hcard hD).1
  let j₀ : Fin p := ⟨0, hp.pos⟩; let j₁ : Fin p := ⟨1, hp.one_lt⟩
  have hj₁_ne : j₁ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₀] at this; omega
  have hgx_notH : gx ∉ H := fun hg ↦ by
    have h1 := ((hsub gx).mp hg).1; rw [hgx, SemidirectProduct.left_inl, toAdd_ofAdd] at h1
    exact absurd (congrArg ZMod.val h1) (by rw [ZMod.val_one, ZMod.val_zero]; decide)
  have hgz2_H : gz ^ 2 ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hδ_exists (m : Fin p) : ∑ d ∈ D, (χ m d : ℂ) = (p : ℂ) * Complex.I ∨
      ∑ d ∈ D, (χ m d : ℂ) = -((p : ℂ) * Complex.I) := by
    have hIm : (χ m gz : ℂ) = Complex.I := hχz₀ uζ _ m
    have hsq := hD.sum_char_sq_eq ⟨gz, fun h1 ↦ by
        have := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h1; rw [hIm] at this; norm_num at this⟩
      (sum_subgroup_char_eq_zero (χ m) hgz2_H fun h1 ↦ by
        have := congrArg (Units.val : ℂˣ → ℂ) h1
        rw [map_pow, Units.val_pow_eq_pow_val, hIm, Complex.I_sq] at this; norm_num at this)
    rw [hH_card, show (2 * p) / 2 = p by omega] at hsq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq, mul_pow, Complex.I_sq]; ring)
  let δ : Fin p → ℤ := fun m ↦ if ∑ d ∈ D, (χ m d : ℂ) = (p : ℂ) * Complex.I then 1 else -1
  have hδ_spec (m : Fin p) : ∑ d ∈ D, (χ m d : ℂ) = (δ m : ℂ) * (p : ℂ) * Complex.I := by
    dsimp only [δ]; split_ifs with h <;> [simp [h]; simp [(hδ_exists m).resolve_left h]]
  let ε : Fin p → Fin p → Fin 4 → ℚ := fun j k w ↦ if neqv (j, k, w) ∈ D then 1 else 0
  have hsum_exp (m : Fin p) : (δ m : ℂ) * (p : ℂ) * Complex.I =
      (∑ k : Fin p, ∑ w : Fin 4, (ε j₀ k w : ℂ) * Complex.I ^ (w : ℕ)) +
      ∑ j ∈ Finset.univ.erase j₀, ∑ k : Fin p, ∑ w : Fin 4,
        (ε j k w : ℂ) * ζ ^ ((j : ℕ) * (m : ℕ)) * Complex.I ^ (w : ℕ) := by
    rw [← hδ_spec m, show ∑ d ∈ D, (χ m d : ℂ) = ∑ g : G, if g ∈ D then (χ m g : ℂ) else 0 by
      rw [← Finset.sum_filter]; simp, ← Fintype.sum_equiv neqv _ _ fun _ ↦ rfl]
    simp only [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrw (j k : Fin p) (w : Fin 4) : (if neqv (j, k, w) ∈ D then (χ m (neqv (j, k, w)) : ℂ)
        else 0) = (ε j k w : ℂ) * ζ ^ ((j : ℕ) * (m : ℕ)) * Complex.I ^ (w : ℕ) := by
      have hev : (χ m (neqv (j, k, w)) : ℂ) = ζ ^ ((j : ℕ) * (m : ℕ)) * Complex.I ^ (w : ℕ) := by
        rw [show neqv (j, k, w) = gx ^ (j : ℕ) * gy ^ (k : ℕ) * gz ^ (w : ℕ) from rfl]
        simp only [χ, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hχx₀, hχy₀, hχz₀,
          one_pow, mul_one, uζ, Units.val_mk0, ← pow_mul, mul_comm (m : ℕ) (j : ℕ)]
      rw [hev]; dsimp only [ε]; split_ifs <;> simp
    simp_rw [hrw]; congr 1; simp [j₀]
  have hgeom (j : Fin p) (hj : j ≠ j₀) : ∑ m : Fin p, ζ ^ ((j : ℕ) * (m : ℕ)) = 0 := by
    have hpowp : (ζ ^ (j : ℕ)) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [show ∑ m : Fin p, ζ ^ ((j : ℕ) * (m : ℕ)) = ∑ i ∈ Finset.range p, (ζ ^ (j : ℕ)) ^ i by
      simp_rw [pow_mul]; exact Fin.sum_univ_eq_sum_range _ p]
    exact (mul_eq_zero.mp (by rw [mul_geom_sum, hpowp, sub_self])).resolve_left
      (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (fun h ↦ hj (Fin.ext h)) j.isLt))
  have hj0_val : ∑ k : Fin p, ∑ w : Fin 4, (ε j₀ k w : ℂ) * Complex.I ^ (w : ℕ) =
      (∑ m : Fin p, (δ m : ℂ)) * Complex.I := by
    have hsum_m := Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ hsum_exp m
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_m
    have hsecond : ∑ m : Fin p, ∑ j ∈ Finset.univ.erase j₀, ∑ k : Fin p, ∑ w : Fin 4,
        (ε j k w : ℂ) * ζ ^ ((j : ℕ) * (m : ℕ)) * Complex.I ^ (w : ℕ) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j hj ↦ by
        simp_rw [mul_right_comm _ (ζ ^ _), ← Finset.sum_mul, ← Finset.mul_sum,
          hgeom j (Finset.mem_erase.mp hj).1, mul_zero]
    rw [hsecond, add_zero] at hsum_m
    refine (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) ?_).symm
    rw [← hsum_m, ← mul_assoc, mul_comm (p : ℂ), mul_assoc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm1 := hsum_exp j₁; rw [hj0_val] at hm1
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hζ_mem : ζ ∈ K := IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)
  let A : ℂ := ∑ j ∈ Finset.univ.erase j₀,
    (∑ k : Fin p, ((ε j k 0 - ε j k 2 : ℚ) : ℂ)) * ζ ^ (j : ℕ)
  let B : ℂ := ((∑ m : Fin p, (δ m : ℂ)) - (δ j₁ : ℂ) * p) +
    ∑ j ∈ Finset.univ.erase j₀, (∑ k : Fin p, ((ε j k 1 - ε j k 3 : ℚ) : ℂ)) * ζ ^ (j : ℕ)
  have hAB : A + B * Complex.I = 0 := by
    have hI3 : Complex.I ^ (3 : Fin 4).val = -Complex.I := by
      rw [show (3 : Fin 4).val = 2 + 1 by rfl, pow_succ, Complex.I_sq]; ring
    have hterm (j : Fin p) : ∑ k : Fin p, ∑ w : Fin 4,
        (ε j k w : ℂ) * ζ ^ ((j : ℕ) * (j₁ : ℕ)) * Complex.I ^ (w : ℕ) =
        (∑ k : Fin p, ((ε j k 0 - ε j k 2 : ℚ) : ℂ)) * ζ ^ (j : ℕ) +
        (∑ k : Fin p, ((ε j k 1 - ε j k 3 : ℚ) : ℂ)) * ζ ^ (j : ℕ) * Complex.I := by
      simp_rw [show (j₁ : ℕ) = 1 from rfl, mul_one, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
        Fin.val_two, pow_zero, pow_one, Complex.I_sq, hI3]
      simp only [mul_one, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, Rat.cast_sub, Finset.sum_sub_distrib]; ring
    simp_rw [hterm, Finset.sum_add_distrib] at hm1
    dsimp only [A, B]; rw [add_mul, Finset.sum_mul]; linear_combination hm1.symm
  have hB0 : B = 0 := by_contra fun hBne ↦ not_mem_cyclotomic_subfield_I hp hodd hζ (by
    have hq (r : ℚ) : (r : ℂ) ∈ K := K.algebraMap_mem r
    have hA_mem : A ∈ K := K.sum_mem fun j _ ↦ K.mul_mem
      (K.sum_mem fun k _ ↦ hq _) (K.pow_mem hζ_mem (j : ℕ))
    have hB_mem : B ∈ K := K.add_mem (K.sub_mem (K.sum_mem fun m _ ↦ intCast_mem K (δ m))
      (K.mul_mem (intCast_mem K (δ j₁)) (natCast_mem K p))) (K.sum_mem fun j _ ↦
        K.mul_mem (K.sum_mem fun k _ ↦ hq _) (K.pow_mem hζ_mem (j : ℕ)))
    have hI : Complex.I = (-A) / B := by field_simp [hBne]; linear_combination hAB
    have hmem : (-A) / B ∈ K := K.div_mem (K.neg_mem hA_mem) hB_mem; rwa [← hI] at hmem)
  have hA0 : A = 0 := by rwa [hB0, zero_mul, add_zero] at hAB
  let a : Fin p → ℚ := fun j ↦ if j = j₀ then 0 else ∑ k : Fin p, (ε j k 0 - ε j k 2)
  have ha_sum : ∑ j : Fin p, (a j : ℂ) * ζ ^ (j : ℕ) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      show (a j₀ : ℂ) * ζ ^ (j₀ : ℕ) = 0 by simp [a], zero_add, ← hA0]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [a, (Finset.mem_erase.mp hj).1]
  have hj1_diff : ∑ k : Fin p, (ε j₁ k 0 - ε j₁ k 2) = 0 := by
    simpa [a, hj₁_ne] using cyclotomic_rat_coeff_all_eq hp hζ a ha_sum j₁ j₀
  have hcoset := drad_card_filter_leftCoset_eq hD hgx_notH
  rw [hH_card, show (2 * p) / 2 = p by omega] at hcoset
  have hgx_inv_mul (j k : Fin p) (w : Fin 4) :
      gx⁻¹ * neqv (j, k, w) ∈ H ↔ j = j₁ ∧ (w = 0 ∨ w = 2) := by
    have he_mul : e (gx⁻¹ * neqv (j, k, w)) = ⟨Multiplicative.ofAdd (-1 + (j : ZMod p),
        (k : ZMod p)), Multiplicative.ofAdd ((w : ℕ) : ZMod 4)⟩ := by
      rw [map_mul, map_inv, hgx, show e (neqv (j, k, w)) = _ from he_img j k w,
        ← map_inv SemidirectProduct.inl, ← ofAdd_neg]
      refine SemidirectProduct.ext ?_ (by simp); simp [SemidirectProduct.mul_left, ← ofAdd_add]
    rw [hsub, he_mul, toAdd_ofAdd, toAdd_ofAdd]
    exact and_congr ⟨fun h ↦ Fin.ext (by
        have h1 : (j : ZMod p) = 1 := by linear_combination h
        simpa [j₁, ZMod.val_natCast_of_lt j.isLt, ZMod.val_one] using congrArg ZMod.val h1),
      fun h ↦ by subst h; simp [j₁]⟩ ((by decide : ∀ w : Fin 4, ((w : ℕ) : ZMod 4) = 0 ∨
        ((w : ℕ) : ZMod 4) = 2 ↔ w = 0 ∨ w = 2) w)
  have hcoset_sum : (p : ℚ) = ∑ k : Fin p, (ε j₁ k 0 + ε j₁ k 2) := by
    rw [← show ((D.filter fun x ↦ gx⁻¹ * x ∈ H).card : ℚ) = p by exact_mod_cast hcoset,
      Finset.card_filter, Nat.cast_sum]; push_cast
    rw [show (∑ i ∈ D, if gx⁻¹ * i ∈ H then (1 : ℚ) else 0) = ∑ i : G, if i ∈ D then
        if gx⁻¹ * i ∈ H then 1 else 0 else 0 by rw [← Finset.sum_filter]; simp,
      ← Fintype.sum_equiv neqv _ _ fun _ ↦ rfl]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j₁ (fun j _ hjj1 ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun w _ ↦ by simp [hgx_inv_mul, hjj1]) (by simp)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Fin.sum_univ_four, hgx_inv_mul, hgx_inv_mul, hgx_inv_mul, hgx_inv_mul]; simp [ε]
  rw [Finset.sum_sub_distrib] at hj1_diff; rw [Finset.sum_add_distrib] at hcoset_sum
  let n₀ : ℕ := ∑ k : Fin p, if neqv (j₁, k, 0) ∈ D then 1 else 0
  have hnat : 2 * n₀ = p := by
    have hn₀ : (n₀ : ℚ) = ∑ k : Fin p, ε j₁ k 0 := by simp [n₀, ε]
    exact_mod_cast (by linarith : (2 * (n₀ : ℚ)) = p)
  rcases hodd with ⟨t, rfl⟩; omega

/-! ### 4. Case $G_{11}$ (`main.tex:206-295`, proved for all odd primes $p$) -/

private lemma zmod_add_generator {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    ∃ c : ℕ, c • a = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨(a⁻¹).val, by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]⟩

/-- In `IiamsG11 p` for an odd prime `p`, every normal subgroup `H` of order `2 * p` equals
$Z = \langle x, z^2 \rangle$ or $Y = \langle y, z^2 \rangle$ (`main.tex:208-209`). -/
theorem iiamsG11_normal_subgroup_eq_Z_or_Y {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {H : Subgroup (IiamsG11 p)} (hH_norm : H.Normal) (hH_card : Nat.card H = 2 * p) :
    H = Subgroup.closure {IiamsG11.x p, IiamsG11.z p ^ 2} ∨
      H = Subgroup.closure {IiamsG11.y p, IiamsG11.z p ^ 2} := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  have : Finite (IiamsG11 p) := IiamsG11.finite hp
  let e := iiamsG11MulEquiv hp
  let π : IiamsG11 p →* Multiplicative (ZMod 4) := SemidirectProduct.rightHom.comp e.toMonoidHom
  have hπz2 : π (IiamsG11.z p ^ 2) = Multiplicative.ofAdd (2 : ZMod 4) := by
    rw [map_pow, show π (IiamsG11.z p) = Multiplicative.ofAdd 1 from by simp [π, e],
      ← ofAdd_nsmul, nsmul_one]; rfl
  have hright_cases (g : IiamsG11 p) (hg : g ∈ H) :
      Multiplicative.toAdd (π g) = 0 ∨ Multiplicative.toAdd (π g) = 2 :=
    zmodFour_zero_or_two_of_pow_two_mul_odd hodd (by
      simpa [map_pow] using congrArg (fun x : H ↦ π x.1)
        (hH_card ▸ pow_card_eq_one' : (⟨g, hg⟩ : H) ^ (2 * p) = 1))
  have hker_card : Nat.card π.ker = p ^ 2 := by
    let heqv : π.ker ≃ Multiplicative (ZMod p × ZMod p) :=
      { toFun := fun g ↦ (e g.1).left
        invFun := fun a ↦ ⟨e.symm (SemidirectProduct.inl a), by simp [π]⟩
        left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext (e.injective (by
          rw [e.apply_symm_apply]
          exact SemidirectProduct.ext rfl
            (by simpa [π] using (show (e g).right = 1 from hg).symm)))
        right_inv := fun a ↦ by simp }
    rw [Nat.card_congr (heqv.trans Multiplicative.toAdd), Nat.card_prod, Nat.card_zmod, sq]
  have hz2_memH : IiamsG11.z p ^ 2 ∈ H := by
    have hnot : ¬ H ≤ π.ker := fun hle ↦ hodd.pow.not_two_dvd_nat
      (dvd_trans (dvd_mul_right 2 p) (hH_card ▸ hker_card ▸ Subgroup.card_dvd_of_le hle))
    obtain ⟨g₀, hg₀H, hg₀ker⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    have hr2 : (e g₀).right = Multiplicative.ofAdd 2 := Multiplicative.toAdd.injective
      ((hright_cases g₀ hg₀H).resolve_left fun h0 ↦
        hg₀ker (Multiplicative.toAdd.injective (by simpa using h0)))
    have hact : zmodFourAction (iiamsG11Aut p) (iiamsG11Aut_iter_four p)
        (Multiplicative.ofAdd 2) = 1 := MulEquiv.ext fun a ↦ by
      induction a using Multiplicative.rec with
      | ofAdd v => simp [zmodFourAction_ofAdd_two_apply, iiamsG11Aut_symm_apply]
    have hcomm : Commute (SemidirectProduct.inl (e g₀).left : SemidirectG11 p)
        (SemidirectProduct.inr (Multiplicative.ofAdd 2)) := by
      change _ * _ = _ * _; rw [semidirect_inl_mul_inr]; ext <;> simp [hact]
    have hg₀_pow : g₀ ^ p = IiamsG11.z p ^ 2 := e.injective (by
      have he_g₀ : e g₀ = SemidirectProduct.inl (e g₀).left * SemidirectProduct.inr
          (Multiplicative.ofAdd 2) := by
        rw [semidirect_inl_mul_inr]; exact SemidirectProduct.ext rfl hr2
      rw [map_pow, he_g₀, hcomm.mul_pow, ← map_pow SemidirectProduct.inl, zmodProd_pow_eq_one,
        map_one, one_mul, map_pow, iiamsG11MulEquiv_apply_z, ← map_pow SemidirectProduct.inr,
        ← map_pow SemidirectProduct.inr, ← ofAdd_nsmul, ← ofAdd_nsmul]
      congr 2; rcases hodd with ⟨t, rfl⟩
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linear_combination (t : ZMod 4) * (by decide : (4 : ZMod 4) = 0))
    exact hg₀_pow ▸ pow_mem hg₀H p
  let K : Subgroup (IiamsG11 p) := H ⊓ π.ker
  have hK_card : Nat.card K = p := by
    let φ := π.domRestrict H
    have hrange : Nat.card φ.range = 2 := by
      let re : φ.range ≃ Bool :=
        { toFun := fun y ↦ decide (Multiplicative.toAdd y.1 = 2)
          invFun := fun b ↦ ⟨if b then Multiplicative.ofAdd 2 else 1,
            by cases b <;> [exact φ.range.one_mem; exact ⟨⟨IiamsG11.z p ^ 2, hz2_memH⟩, hπz2⟩]⟩
          left_inv := by
            rintro ⟨y, ⟨⟨h, hh⟩, rfl⟩⟩; apply Subtype.ext; apply Multiplicative.toAdd.injective
            rcases hright_cases h hh with h0 | h0
            · simp only [MonoidHom.domRestrict_apply, h0, decide_eq_true_eq, toAdd_eq_zero,
                ite_eq_right_iff, ofAdd_eq_one, φ]
              decide
            · simp [φ, h0]
          right_inv := fun b ↦ by cases b <;> rfl }
      rw [Nat.card_congr re, Nat.card_eq_fintype_card]; decide
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange, hH_card,
      show φ.ker = K.subgroupOf H by ext ⟨x, hx⟩; simp [φ, K],
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv] at hmul
    have hk_eq : Nat.card K = Nat.card ↥(H ⊓ π.ker) := rfl; omega
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨u, hu_ne⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card, hK_card]; exact hp.one_lt) (1 : K)
  let j : ZMod p := (Multiplicative.toAdd (e u.1).left).1
  let k : ZMod p := (Multiplicative.toAdd (e u.1).left).2
  have heu : e u.1 = SemidirectProduct.inl (Multiplicative.ofAdd (j, k)) :=
    SemidirectProduct.ext rfl u.2.2
  have hjk_ne : j ≠ 0 ∨ k ≠ 0 := by_contra fun hboth ↦ by
    push Not at hboth
    exact hu_ne (Subtype.ext (e.injective (by rw [heu, hboth.1, hboth.2]; rfl)))
  have hconj_mem : (IiamsG11.z p)⁻¹ * u.1 * IiamsG11.z p ∈ K := ⟨hH_norm.conj_mem' u.1 u.2.1 _, by
    change π _ = 1; rw [map_mul, map_mul, map_inv, u.2.2, mul_one, inv_mul_cancel]⟩
  have he_conj : e ((IiamsG11.z p)⁻¹ * u.1 * IiamsG11.z p) =
      SemidirectProduct.inl (Multiplicative.ofAdd (j, -k)) := by
    rw [map_mul, map_mul, map_inv, heu, iiamsG11MulEquiv_apply_z,
      inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one, iiamsG11Aut_apply]
  have hgen_of_nz {g : IiamsG11 p} {u₀ : ZMod p × ZMod p}
      (hg : e g = SemidirectProduct.inl (Multiplicative.ofAdd u₀)) {s : ZMod p} (hs : s ≠ 0)
      (hmem : e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (s * u₀.1, s * u₀.2))) ∈ K) :
      g ∈ H := by
    obtain ⟨c, hc⟩ := zmod_add_generator hp hs
    exact (e.injective (by
      rw [map_pow, e.apply_symm_apply, ← map_pow, ← ofAdd_nsmul, hg]; congr 2; ext <;>
        simp [nsmul_eq_mul, ← mul_assoc, show (c : ZMod p) * s = 1 by
          simpa [nsmul_eq_mul] using hc]) :
      g = (e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (s * u₀.1, s * u₀.2)))) ^ c) ▸
      (pow_mem hmem c).1
  by_cases hk0 : k = 0
  · have hxH := hgen_of_nz (iiamsG11MulEquiv_apply_x hp) (hjk_ne.resolve_right (not_not.mpr hk0))
      (by simp [show e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (j, 0))) = u.1 from
        e.injective (by rw [e.apply_symm_apply, heu, hk0])])
    let Z := Subgroup.closure {IiamsG11.x p, IiamsG11.z p ^ 2}
    have hZ_le : Z ≤ H := (Subgroup.closure_le _).mpr (by rintro g (rfl | rfl) <;> assumption)
    let fZ : ZMod p × Bool → Z := fun ⟨a, b⟩ ↦
      ⟨IiamsG11.x p ^ a.val * (if b then IiamsG11.z p ^ 2 else 1), mul_mem
        (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
        (by
          cases b
          · exact Subgroup.one_mem _
          · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
    have heZ (a : ZMod p) (b : Bool) : e (fZ (a, b)).1 =
        ⟨Multiplicative.ofAdd (a, 0), if b then Multiplicative.ofAdd 2 else 1⟩ := by
      have hx : e (IiamsG11.x p ^ a.val) =
          SemidirectProduct.inl (Multiplicative.ofAdd (a, 0)) := by
        rw [map_pow, iiamsG11MulEquiv_apply_x, ← map_pow SemidirectProduct.inl, ← ofAdd_nsmul]
        congr 2; ext <;> simp
      cases b
      · simp [fZ, hx]
      · change e (IiamsG11.x p ^ a.val * IiamsG11.z p ^ 2) = _
        rw [map_mul, hx, map_pow, iiamsG11MulEquiv_apply_z, ← map_pow SemidirectProduct.inr,
          ← ofAdd_nsmul, semidirect_inl_mul_inr]; rfl
    have hfZ : Function.Injective fZ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      have h' := congrArg (fun z : Z ↦ e z.1) h; rw [heZ, heZ] at h'
      have ha : a₁ = a₂ := by simpa using congrArg (fun s ↦ (Multiplicative.toAdd s.left).1) h'
      have hr : (if b₁ then Multiplicative.ofAdd (2 : ZMod 4) else 1) =
          if b₂ then Multiplicative.ofAdd 2 else 1 := congrArg SemidirectProduct.right h'
      exact Prod.ext ha (by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hr (by decide))
    have hZ_card : 2 * p ≤ Nat.card Z := by
      have : Fintype Z := Fintype.ofFinite Z
      simpa [Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm p 2,
        Nat.card_eq_fintype_card] using Fintype.card_le_of_injective fZ hfZ
    exact Or.inl (Subgroup.eq_of_le_of_card_ge hZ_le (hH_card ▸ hZ_card)).symm
  · by_cases hj0 : j = 0
    · have hyH := hgen_of_nz (iiamsG11MulEquiv_apply_y hp) hk0 (by
        simp [show e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (0, k))) = u.1 from
          e.injective (by rw [e.apply_symm_apply, heu, hj0])])
      exact Or.inr (Subgroup.eq_of_le_of_card_ge ((Subgroup.closure_le _).mpr (by
        rintro g (rfl | rfl) <;> assumption)) (by
        rw [(subgroup_second_gen_eq hp (iiamsG11Aut p) (iiamsG11Aut_iter_four p) (fun b ↦ by simp)
          e (iiamsG11MulEquiv_apply_y hp) (iiamsG11MulEquiv_apply_z hp)).2, hH_card])).symm
    · have h2j_mem : e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (2 * j, 0))) ∈ K := by
        rw [show e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (2 * j, 0))) =
            u.1 * ((IiamsG11.z p)⁻¹ * u.1 * IiamsG11.z p) from e.injective (by
          rw [e.apply_symm_apply, map_mul, heu, he_conj, ← map_mul, ← ofAdd_add]
          congr 2; ext <;> simp [two_mul])]
        exact mul_mem u.2 hconj_mem
      have h2k_mem : e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (0, 2 * k))) ∈ K := by
        rw [show e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (0, 2 * k))) =
            u.1 * ((IiamsG11.z p)⁻¹ * u.1 * IiamsG11.z p)⁻¹ from e.injective (by
          rw [e.apply_symm_apply, map_mul, map_inv, heu, he_conj, ← map_inv, ← ofAdd_neg,
            ← map_mul, ← ofAdd_add]
          congr 2; ext <;> simp [two_mul])]
        exact mul_mem u.2 (inv_mem hconj_mem)
      have h2nz := zmodTwo_ne_zero hp hodd
      have hxK : IiamsG11.x p ∈ K := ⟨hgen_of_nz (iiamsG11MulEquiv_apply_x hp)
        (mul_ne_zero h2nz hj0) (by simpa using h2j_mem),
        by change (e (IiamsG11.x p)).right = 1; rw [iiamsG11MulEquiv_apply_x]; rfl⟩
      have hyK : IiamsG11.y p ∈ K := ⟨hgen_of_nz (iiamsG11MulEquiv_apply_y hp)
        (mul_ne_zero h2nz hk0) (by simpa using h2k_mem),
        by change (e (IiamsG11.y p)).right = 1; rw [iiamsG11MulEquiv_apply_y]; rfl⟩
      have hker_le : π.ker ≤ K := fun g hg ↦ by
        have hs := iiamsG11MulEquiv_symm_apply hp (e g); rw [e.symm_apply_apply] at hs
        rw [show g = IiamsG11.x p ^ (Multiplicative.toAdd (e g).left).1.val *
            IiamsG11.y p ^ (Multiplicative.toAdd (e g).left).2.val by
          simpa [show (e g).right = 1 from hg] using hs]
        exact mul_mem (pow_mem hxK _) (pow_mem hyK _)
      exact absurd (Subgroup.card_le_of_le hker_le)
        (by rw [hker_card, hK_card]; have := hp.two_le; nlinarith)

/-- Elimination of $H = Z = \langle x, z^2 \rangle$ in `IiamsG11 p` (`main.tex:213-220`). -/
theorem not_isDradDifferenceSet_iiamsG11_Z {p v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    [Fintype (IiamsG11 p)] [DecidableEq (IiamsG11 p)] {D : Finset (IiamsG11 p)} :
    ¬ D.IsDradDifferenceSet v k l (Subgroup.closure {IiamsG11.x p, IiamsG11.z p ^ 2}) := by
  classical
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let χ : IiamsG11 p →* ℂˣ := IiamsG11.lift (Units.mk0 ζ (hζ.ne_zero hp.ne_zero)) 1 (-1)
    (Units.ext (by simpa using hζ.pow_eq_one)) (one_pow p)
    ((mul_one _).trans (one_mul _).symm) (Units.ext (by norm_num)) (by simp [mul_comm]) (by simp)
  let K := (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)).toSubfield
  have hval (g : IiamsG11 p) : (χ g : ℂ) ∈ K := by
    conv_rhs => rw [← (iiamsG11MulEquiv hp).symm_apply_apply g, iiamsG11MulEquiv_symm_apply]
    simp only [χ, map_mul, map_pow, IiamsG11.lift_x, IiamsG11.lift_y, IiamsG11.lift_z, one_pow,
      mul_one, Units.val_mul, Units.val_pow_eq_pow_val]
    exact K.mul_mem (K.pow_mem (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)) _)
      (K.pow_mem (K.neg_mem K.one_mem) _)
  exact not_isDradDifferenceSet_of_linear_char_subfield K (not_mem_cyclotomic_subfield_I hp hodd hζ)
    hval ⟨IiamsG11.z p, by simp [χ]⟩ (sum_subgroup_char_eq_zero χ
      (H := Subgroup.closure {IiamsG11.x p, IiamsG11.z p ^ 2}) (Subgroup.subset_closure
        (Set.mem_insert _ _)) fun h1 ↦ hζ.ne_one hp.one_lt (by
          simpa [χ] using congrArg (Units.val : ℂˣ → ℂ) h1))

/-- Elimination of $H = Y = \langle y, z^2 \rangle$ in `IiamsG11 p` (`main.tex:222-295`). -/
theorem not_isDradDifferenceSet_iiamsG11_Y {p v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    [Fintype (IiamsG11 p)] [DecidableEq (IiamsG11 p)] {D : Finset (IiamsG11 p)} :
    ¬ D.IsDradDifferenceSet v k l (Subgroup.closure {IiamsG11.y p, IiamsG11.z p ^ 2}) := fun hD ↦
  not_isDradDifferenceSet_of_threeGen_second_gen hp hodd
    (Nat.card_eq_fintype_card.symm.trans (IiamsG11.natCard_eq hp))
    (iiamsG11Aut p) (iiamsG11Aut_iter_four p) (fun b ↦ by simp) (iiamsG11MulEquiv hp)
    (iiamsG11MulEquiv_apply_x hp) (iiamsG11MulEquiv_apply_y hp)
    (iiamsG11MulEquiv_apply_z hp) (iiamsG11MulEquiv_symm_apply hp) hD
    (fun uζ hu m ↦ IiamsG11.lift (uζ ^ (m : ℕ)) 1 unitI
      (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]) (one_pow p)
      (by rw [mul_one, one_mul]) unitI_pow_four (inv_mul_cancel_comm _ _) (by simp))
    (fun _ _ m ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [unitI])

/-- `IiamsG11 p` admits no DRAD difference set for any odd prime `p` (`main.tex:206-295`). -/
theorem not_isDradDifferenceSet_iiamsG11 {p v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    [Fintype (IiamsG11 p)] [DecidableEq (IiamsG11 p)]
    {H : Subgroup (IiamsG11 p)} {D : Finset (IiamsG11 p)} :
    ¬ D.IsDradDifferenceSet v k l H := fun hD ↦ by
  have hp1 := (drad_four_mul_prime_sq_params hp
    (Nat.card_eq_fintype_card.symm.trans (IiamsG11.natCard_eq hp)) hD).1
  rcases iiamsG11_normal_subgroup_eq_Z_or_Y hp hodd hD.subgroup_normal hp1 with rfl | rfl
  exacts [not_isDradDifferenceSet_iiamsG11_Z hp hodd hD,
    not_isDradDifferenceSet_iiamsG11_Y hp hodd hD]

/-- `IiamsG11 p` is not a DRAD difference set group for any odd prime `p` (`main.tex:206-295`). -/
theorem not_isDradGroup_iiamsG11 {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    [Fintype (IiamsG11 p)] [DecidableEq (IiamsG11 p)] (v k l : ℕ) :
    ¬ Group.IsDradGroup v k l (IiamsG11 p) := fun ⟨_, _, hD⟩ ↦
  not_isDradDifferenceSet_iiamsG11 hp hodd hD

/-! ### 5. Case $G_{14}$ (`main.tex:298-305`) -/

/-- In `IiamsG14 p f` (`p` odd prime, `(f^2 + 1) % p = 0`), the elements of order `2` generate
$\langle y, z^2 \rangle$ (`main.tex:301-302`). -/
theorem iiamsG14_closure_involutions_eq {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    Subgroup.closure {g : IiamsG14 p f | orderOf g = 2} =
      Subgroup.closure {IiamsG14.y p f, IiamsG14.z p f ^ 2} := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  let e := iiamsG14MulEquiv hp hf
  have hsub := (subgroup_second_gen_eq hp (iiamsG14Aut p f hf) (iiamsG14Aut_iter_four p f hf)
    (fun b ↦ by simp) e (iiamsG14MulEquiv_apply_y hp hf) (iiamsG14MulEquiv_apply_z hp hf)).1
  have hf_sq : ((f : ZMod p) ^ 2) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (f ^ 2 + 1) p).mpr (Nat.dvd_of_mod_eq_zero hf)
    push_cast at h0; linear_combination h0
  have hact2 (v : ZMod p × ZMod p) : zmodFourAction (iiamsG14Aut p f hf)
      (iiamsG14Aut_iter_four p f hf) (Multiplicative.ofAdd 2) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (v.1, -v.2) := by
    rw [zmodFourAction_ofAdd_two_apply, iiamsG14Aut_symm_apply, iiamsG14Aut_symm_apply]
    congr 1; ext <;> [simp; (dsimp only; linear_combination v.2 * hf_sq)]
  have hord_yk_z2 (k : ℕ) : orderOf (IiamsG14.y p f ^ k * IiamsG14.z p f ^ 2) = 2 := by
    have he_el : e (IiamsG14.y p f ^ k * IiamsG14.z p f ^ 2) =
        ⟨Multiplicative.ofAdd (0, (k : ZMod p)), Multiplicative.ofAdd 2⟩ := by
      rw [map_mul, map_pow, map_pow, iiamsG14MulEquiv_apply_y, iiamsG14MulEquiv_apply_z,
        ← map_pow SemidirectProduct.inl, ← map_pow SemidirectProduct.inr, ← ofAdd_nsmul,
        ← ofAdd_nsmul, semidirect_inl_mul_inr]; congr 2; ext <;> simp
    have hsq : (IiamsG14.y p f ^ k * IiamsG14.z p f ^ 2) ^ 2 = 1 := e.injective (by
      rw [map_pow, sq, he_el, map_one]; refine SemidirectProduct.ext ?_ (by
        rw [SemidirectProduct.mul_right, ← ofAdd_add]
        exact congrArg Multiplicative.ofAdd (by decide : (2 : ZMod 4) + 2 = 0))
      rw [SemidirectProduct.mul_left, hact2, ← ofAdd_add]; simp)
    exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hsq)).resolve_left
      fun h1 ↦ absurd (congrArg (fun g ↦ Multiplicative.toAdd (e g).right)
        (orderOf_eq_one_iff.mp h1)) (by rw [he_el, map_one]; exact (by decide : (2 : ZMod 4) ≠ 0))
  refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
  · have hg2 : g ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hg])
    have hr_cases := zmodFour_zero_or_two_of_sq (by
      simpa only [map_pow, map_one, SemidirectProduct.rightHom_eq_right] using
        congrArg (fun u ↦ SemidirectProduct.rightHom (e u)) hg2)
    have hfst : (Multiplicative.toAdd (zmodFourAction (iiamsG14Aut p f hf)
        (iiamsG14Aut_iter_four p f hf) (e g).right (e g).left)).1 =
        (Multiplicative.toAdd (e g).left).1 := by
      rcases hr_cases with h0 | h2
      · rw [Multiplicative.toAdd.injective (h0.trans toAdd_one.symm), map_one, MulAut.one_apply]
      · rw [Multiplicative.toAdd.injective (h2.trans (toAdd_ofAdd 2).symm),
          ← ofAdd_toAdd (e g).left, hact2, toAdd_ofAdd, toAdd_ofAdd]
    have ha0 : (Multiplicative.toAdd (e g).left).1 = 0 := by
      have hl := congrArg (fun x ↦ (Multiplicative.toAdd (e x).left).1) hg2
      rw [map_pow, sq, SemidirectProduct.mul_left, toAdd_mul, Prod.fst_add, hfst,
        map_one, SemidirectProduct.one_left, toAdd_one, Prod.fst_zero] at hl
      exact mul_left_cancel₀ (zmodTwo_ne_zero hp hodd) (by linear_combination hl)
    exact (hsub g).mpr ⟨ha0, hr_cases⟩
  · have hmem (k : ℕ) : IiamsG14.y p f ^ k * IiamsG14.z p f ^ 2 ∈
        Subgroup.closure {g : IiamsG14 p f | orderOf g = 2} :=
      Subgroup.subset_closure (hord_yk_z2 k)
    rintro g (rfl | rfl)
    · exact (show IiamsG14.y p f = (IiamsG14.y p f ^ 1 * IiamsG14.z p f ^ 2) *
        (IiamsG14.y p f ^ 0 * IiamsG14.z p f ^ 2) by rw [pow_one, pow_zero, one_mul, mul_assoc,
          ← sq, ← pow_mul, IiamsG14.z_pow_four, mul_one]) ▸ mul_mem (hmem 1) (hmem 0)
    · simpa using hmem 0

/-- Any DRAD subgroup `H` in `IiamsG14 p f` equals $\langle y, z^2 \rangle$ (`main.tex:302`). -/
theorem iiamsG14_drad_subgroup_eq {p f v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG14 p f)] [DecidableEq (IiamsG14 p f)]
    {H : Subgroup (IiamsG14 p f)} {D : Finset (IiamsG14 p f)}
    (hD : D.IsDradDifferenceSet v k l H) :
    H = Subgroup.closure {IiamsG14.y p f, IiamsG14.z p f ^ 2} :=
  (Subgroup.eq_of_le_of_card_ge ((iiamsG14_closure_involutions_eq hp hodd hf) ▸
    drad_closure_involutions_le hD) (by
    rw [(subgroup_second_gen_eq hp (iiamsG14Aut p f hf) (iiamsG14Aut_iter_four p f hf)
      (fun b ↦ by simp) (iiamsG14MulEquiv hp hf) (iiamsG14MulEquiv_apply_y hp hf)
      (iiamsG14MulEquiv_apply_z hp hf)).2, (drad_four_mul_prime_sq_params hp
      (Nat.card_eq_fintype_card.symm.trans (IiamsG14.natCard_eq hp hf)) hD).1])).symm

/-- `IiamsG14 p f` admits no DRAD difference set (`main.tex:298-305`). -/
theorem not_isDradDifferenceSet_iiamsG14 {p f v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG14 p f)] [DecidableEq (IiamsG14 p f)]
    {H : Subgroup (IiamsG14 p f)} {D : Finset (IiamsG14 p f)} :
    ¬ D.IsDradDifferenceSet v k l H := fun hD ↦ by
  rw [iiamsG14_drad_subgroup_eq hp hodd hf hD] at hD
  exact not_isDradDifferenceSet_of_threeGen_second_gen hp hodd
    (Nat.card_eq_fintype_card.symm.trans (IiamsG14.natCard_eq hp hf))
    (iiamsG14Aut p f hf) (iiamsG14Aut_iter_four p f hf) (fun b ↦ by simp)
    (iiamsG14MulEquiv hp hf) (iiamsG14MulEquiv_apply_x hp hf)
    (iiamsG14MulEquiv_apply_y hp hf) (iiamsG14MulEquiv_apply_z hp hf)
    (iiamsG14MulEquiv_symm_apply hp hf) hD
    (fun uζ hu m ↦ IiamsG14.lift (uζ ^ (m : ℕ)) 1 unitI
      (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]) (one_pow p)
      (by rw [mul_one, one_mul]) unitI_pow_four (inv_mul_cancel_comm _ _) (by simp))
    (fun _ _ m ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [unitI])

/-- `IiamsG14 p f` is not a DRAD difference set group (`main.tex:298-305`). -/
theorem not_isDradGroup_iiamsG14 {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG14 p f)] [DecidableEq (IiamsG14 p f)]
    (v k l : ℕ) : ¬ Group.IsDradGroup v k l (IiamsG14 p f) := fun ⟨_, _, hD⟩ ↦
  not_isDradDifferenceSet_iiamsG14 hp hodd hf hD

end Papers.arxiv_2103_09892
