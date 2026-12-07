module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reemon Spector, "On the Smallest
   Non-trivial Action of SAut(Fn) for Small n", arXiv:2108.13152,
   https://arxiv.org/abs/2108.13152. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Papers.arxiv_2108_13152.RankFiveMonomorphism

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# $D_5'$-Orbit Classification on $17$ Points and Elimination of Regular $E_5$-Orbits

This module establishes the $D_5'$-orbit dichotomy on sets of cardinality at most $17$ and
eliminates $16$-element regular $E_5$-orbits for homomorphisms $\mathrm{SAut}(F_5) \to A_{17}$ in
Reemon Spector, *"On the Smallest Non-trivial Action of $\mathrm{SAut}(F_n)$ for Small $n$"*
(`arXiv:2108.13152v2`), proved under standard Lean axioms:

- **Order-$5$ irreducibility and orbit-index dichotomy**: every nontrivial subgroup of $E_5$
  invariant under an element of $A_5$ of order $5$ equals $E_5$, forcing every $D_5'$-orbit on
  a finite set of cardinality $\le 17$ moved by $E_5$ to have cardinality either $16$ or $10$,
  while every orbit of size $< 10$ is fixed pointwise by $E_5$.
- **Vanishing of $H^1(A_5, E_5)$ and regular-orbit elimination**: on any $16$-element $D_5'$-orbit
  with regular $E_5$-action, $A_5$ fixes a point; centralizer commutation with the subgroup fixing
  the first two free-group generators and Gersten's relation $(r_2)$ then force
  $\psi(\rho_{01}) = 1$ and $\psi = 1$.

## Main declarations

- `Papers.arxiv_2108_13152.orbit_evenSignedPerm_five_dichotomy`
- `Papers.arxiv_2108_13152.exists_alt_fixed_point_of_regular_evenSign_orbit`
- `Papers.arxiv_2108_13152.eq_one_of_orbit_card_sixteen_specialAut_five`

## Source correspondence

- `main.tex`: Theorem 3.10 (``, lines 223–238),
  phases $(\mathrm{P}_2)$ and $(\mathrm{P}_3)$ classifying $D_5'$-orbits on $17$ points and ruling
  out $16$-element regular $E_5$-orbits.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Explicit Sign Coordinates on $D_5'$ and $E_5$ -/

/-- Sign coordinate vector $\varepsilon : \mathrm{Fin}\,n \to \mathrm{Bool}$ of an element of
$D_n'$. -/
noncomputable def evenSignedPermSign {n : ℕ}
    (g : FreeGroup.evenSignedPermSubgroup n) (i : Fin n) : Bool :=
  decide (FreeGroup.expSum ((evenSignedPermProj n g).1 i) (g.1.1 (FreeGroup.of i)) = 1)

theorem evenSignedPermSign_of_signedPermAut {n : ℕ}
    {g : FreeGroup.evenSignedPermSubgroup n} {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool}
    (hσ : σ ∈ alternatingGroup (Fin n)) (hg : g.1.1 = FreeGroup.signedPermAut σ ε) :
    evenSignedPermSign g = ε := by
  ext i
  have hproj : (evenSignedPermProj n g).1 = σ :=
    congrArg Subtype.val (evenSignedPermProj_signedPermAut hσ hg)
  simp only [evenSignedPermSign, hproj, hg, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
  cases ε i <;> simp

theorem evenSignedPerm_eq_signedPermAut {n : ℕ}
    (g : FreeGroup.evenSignedPermSubgroup n) :
    g.1.1 = FreeGroup.signedPermAut (evenSignedPermProj n g).1 (evenSignedPermSign g) := by
  obtain ⟨σ, ε, hσ, _, hg⟩ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g.2
  have hproj : (evenSignedPermProj n g).1 = σ :=
    congrArg Subtype.val (evenSignedPermProj_signedPermAut hσ hg)
  rw [hproj, evenSignedPermSign_of_signedPermAut hσ hg, hg]

theorem evenSignedPermSign_even {n : ℕ} (g : FreeGroup.evenSignedPermSubgroup n) :
    Even (Finset.univ.filter fun i : Fin n ↦ evenSignedPermSign g i = false).card := by
  obtain ⟨σ, ε, hσ, hε, hg⟩ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g.2
  rwa [evenSignedPermSign_of_signedPermAut hσ hg]

theorem evenSignedPerm_ext {n : ℕ} {g₁ g₂ : FreeGroup.evenSignedPermSubgroup n}
    (hp : evenSignedPermProj n g₁ = evenSignedPermProj n g₂)
    (hs : evenSignedPermSign g₁ = evenSignedPermSign g₂) : g₁ = g₂ := by
  ext1; ext1
  rw [evenSignedPerm_eq_signedPermAut g₁, evenSignedPerm_eq_signedPermAut g₂, hp, hs]

theorem evenSignedPermSign_mul {n : ℕ}
    (g₁ g₂ : FreeGroup.evenSignedPermSubgroup n) (i : Fin n) :
    evenSignedPermSign (g₁ * g₂) i =
      (evenSignedPermSign g₂ i == evenSignedPermSign g₁ ((evenSignedPermProj n g₂).1 i)) := by
  have hmul : (g₁ * g₂).1.1 =
      FreeGroup.signedPermAut ((evenSignedPermProj n g₁).1 * (evenSignedPermProj n g₂).1)
        (fun k ↦ evenSignedPermSign g₂ k ==
          evenSignedPermSign g₁ ((evenSignedPermProj n g₂).1 k)) := by
    change g₁.1.1 * g₂.1.1 = _
    rw [evenSignedPerm_eq_signedPermAut g₁, evenSignedPerm_eq_signedPermAut g₂,
      FreeGroup.signedPermAut_mul_signedPermAut]
  have hσ : (evenSignedPermProj n g₁).1 * (evenSignedPermProj n g₂).1 ∈
      alternatingGroup (Fin n) :=
    (alternatingGroup (Fin n)).mul_mem (evenSignedPermProj n g₁).2 (evenSignedPermProj n g₂).2
  exact congrFun (evenSignedPermSign_of_signedPermAut hσ hmul) i

@[simp, grind =]
theorem evenSignedPermSign_one {n : ℕ} (i : Fin n) :
    evenSignedPermSign (1 : FreeGroup.evenSignedPermSubgroup n) i = true := by
  have h1 : (1 : FreeGroup.evenSignedPermSubgroup n).1.1 =
      FreeGroup.signedPermAut (1 : Equiv.Perm (Fin n)) (fun _ ↦ true) :=
    (FreeGroup.signedPermAut_refl n).symm
  exact congrFun (evenSignedPermSign_of_signedPermAut (Subgroup.one_mem _) h1) i

@[simp, grind =]
theorem evenSignedPermSign_alt {n : ℕ} (σ : alternatingGroup (Fin n)) (i : Fin n) :
    evenSignedPermSign (altToEvenSignedPerm n σ) i = true :=
  congrFun (evenSignedPermSign_of_signedPermAut σ.2
    (rfl : (altToEvenSignedPerm n σ).1.1 = FreeGroup.signedPermAut σ.1 (fun _ ↦ true))) i

@[simp, grind =]
theorem evenSignedPermSign_flipPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    evenSignedPermSign (flipPair hab) i = decide (i ≠ a ∧ i ≠ b) :=
  congrFun (evenSignedPermSign_of_signedPermAut (Subgroup.one_mem _)
    (rfl : (flipPair hab).1.1 =
      FreeGroup.signedPermAut (Equiv.refl (Fin n)) (fun r ↦ decide (r ≠ a ∧ r ≠ b)))) i

theorem evenSignedPermSign_conj_alt {n : ℕ} (σ : alternatingGroup (Fin n))
    {e : FreeGroup.evenSignedPermSubgroup n} (he : evenSignedPermProj n e = 1) (i : Fin n) :
    evenSignedPermSign (altToEvenSignedPerm n σ * e * (altToEvenSignedPerm n σ)⁻¹) i =
      evenSignedPermSign e (σ.1⁻¹ i) := by
  have hinv_proj : (evenSignedPermProj n (altToEvenSignedPerm n σ)⁻¹).1 = σ.1⁻¹ := by
    rw [map_inv, evenSignedPermProj_altToEvenSignedPerm]; rfl
  have hinv_sign : ∀ k, evenSignedPermSign (altToEvenSignedPerm n σ)⁻¹ k = true := fun k ↦ by
    have h := evenSignedPermSign_mul (altToEvenSignedPerm n σ) (altToEvenSignedPerm n σ)⁻¹ k
    rw [mul_inv_cancel, evenSignedPermSign_one, evenSignedPermSign_alt] at h
    simpa using h.symm
  have he_proj : (evenSignedPermProj n e).1 = 1 := congrArg Subtype.val he
  rw [evenSignedPermSign_mul, evenSignedPermSign_mul, hinv_proj, hinv_sign, he_proj]
  simp [evenSignedPermSign_alt]

/-- The even-sign subgroup $E_5 \le D_5'$ viewed as a subgroup of $D_5'$. -/
noncomputable abbrev EvenSignFive :=
  (FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5)

/-- Conjugation action of $A_5$ on the even-sign subgroup $E_5 \le D_5'$. -/
@[expose] noncomputable def conjEvenSignFive (σ : alternatingGroup (Fin 5)) (e : EvenSignFive) :
    EvenSignFive :=
  ⟨altToEvenSignedPerm 5 σ * e.1 * (altToEvenSignedPerm 5 σ)⁻¹, by
    have hproj : evenSignedPermProj 5 e.1 = 1 := (evenSignedPermProj_eq_one_iff e.1).mpr e.2
    have h1 : evenSignedPermProj 5
        (altToEvenSignedPerm 5 σ * e.1 * (altToEvenSignedPerm 5 σ)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, evenSignedPermProj_altToEvenSignedPerm, hproj, mul_one,
        mul_inv_cancel]
    exact (evenSignedPermProj_eq_one_iff _).mp h1⟩

/-- Extension of $4$ sign coordinates to an even-parity $5$-tuple of `Bool`s. -/
@[expose] def extSign (b : Fin 4 → Bool) : Fin 5 → Bool
  | 0 => b 0
  | 1 => b 1
  | 2 => b 2
  | 3 => b 3
  | 4 => (b 0 == b 1) == (b 2 == b 3)

theorem extSign_true (i : Fin 5) : extSign (fun _ ↦ true) i = true := by
  fin_cases i <;> rfl

theorem extSign_even :
    ∀ b : Fin 4 → Bool, Even (Finset.univ.filter fun i : Fin 5 ↦ extSign b i = false).card := by
  decide

theorem extSign_castSucc (b : Fin 4 → Bool) (j : Fin 4) :
    extSign b j.castSucc = b j := by
  fin_cases j <;> rfl

theorem extSign_restrict :
    ∀ ε : Fin 5 → Bool,
      Even (Finset.univ.filter fun i : Fin 5 ↦ ε i = false).card →
      extSign (fun j : Fin 4 ↦ ε j.castSucc) = ε := by
  decide

/-- Coordinatewise XNOR group law on `Fin 4 → Bool` parameterizing $E_5$. -/
@[expose] def mulBool4 (b₁ b₂ : Fin 4 → Bool) : Fin 4 → Bool :=
  fun j ↦ b₁ j == b₂ j

theorem mulBool4_apply (b₁ b₂ : Fin 4 → Bool) (j : Fin 4) :
    mulBool4 b₁ b₂ j = (b₁ j == b₂ j) := rfl

theorem mulBool4_self (b : Fin 4 → Bool) : mulBool4 b b = fun _ ↦ true := by
  ext j; simp [mulBool4]

theorem mulBool4_comm (b₁ b₂ : Fin 4 → Bool) : mulBool4 b₁ b₂ = mulBool4 b₂ b₁ := by
  ext j; exact Bool.beq_comm

theorem mulBool4_assoc (b₁ b₂ b₃ : Fin 4 → Bool) :
    mulBool4 (mulBool4 b₁ b₂) b₃ = mulBool4 b₁ (mulBool4 b₂ b₃) := by
  ext j; dsimp only [mulBool4]; cases b₁ j <;> cases b₂ j <;> cases b₃ j <;> rfl

theorem mulBool4_true_left (b : Fin 4 → Bool) : mulBool4 (fun _ ↦ true) b = b := by
  ext j; simp [mulBool4]

private lemma beq_eight_rearrange :
    ∀ x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Bool,
      (((y₀ == y₁) == (y₂ == y₃)) == ((x₀ == x₁) == (x₂ == x₃))) =
        (((x₀ == y₀) == (x₁ == y₁)) == ((x₂ == y₂) == (x₃ == y₃))) := by
  decide

private lemma extSign_mulBool4 (b₁ b₂ : Fin 4 → Bool) (i : Fin 5) :
    (extSign b₂ i == extSign b₁ i) = extSign (mulBool4 b₁ b₂) i := by
  fin_cases i
  · exact Bool.beq_comm
  · exact Bool.beq_comm
  · exact Bool.beq_comm
  · exact Bool.beq_comm
  · exact beq_eight_rearrange (b₁ 0) (b₁ 1) (b₁ 2) (b₁ 3) (b₂ 0) (b₂ 1) (b₂ 2) (b₂ 3)

/-- Induced permutation action of $S_5$ on `Fin 4 → Bool` via `extSign`. -/
@[expose] def actBool4 (σ : Equiv.Perm (Fin 5)) (b : Fin 4 → Bool) : Fin 4 → Bool :=
  fun j ↦ extSign b (σ⁻¹ j.castSucc)

theorem actBool4_one (b : Fin 4 → Bool) : actBool4 1 b = b := by
  ext j; simp [actBool4, extSign_castSucc]

theorem actBool4_true (σ : Equiv.Perm (Fin 5)) :
    actBool4 σ (fun _ ↦ true) = fun _ ↦ true := by
  ext j; exact extSign_true (σ⁻¹ j.castSucc)

/-- Element of $E_5$ constructed from its first $4$ `Bool` coordinates. -/
noncomputable def mkEvenSign5 (b : Fin 4 → Bool) : EvenSignFive :=
  have hmem_sp : FreeGroup.signedPermAut (Equiv.refl (Fin 5)) (extSign b) ∈
      FreeGroup.specialAut 5 := by
    rw [FreeGroup.signedPermAut_mem_specialAut_iff_even]
    exact iff_of_true (Subgroup.one_mem _) (extSign_even b)
  let g : FreeGroup.evenSignedPermSubgroup 5 :=
    ⟨⟨FreeGroup.signedPermAut (Equiv.refl (Fin 5)) (extSign b), hmem_sp⟩,
      FreeGroup.mem_evenSignedPermSubgroup_iff.mpr
        ⟨Equiv.refl (Fin 5), extSign b, Subgroup.one_mem _, extSign_even b, rfl⟩⟩
  ⟨g, FreeGroup.mem_evenSignSubgroup_iff.mpr ⟨extSign b, extSign_even b, rfl⟩⟩

/-- Restriction of an element of $E_5$ to its first $4$ `Bool` coordinates. -/
@[expose] noncomputable def toBool4 (e : EvenSignFive) : Fin 4 → Bool :=
  fun j ↦ evenSignedPermSign e.1 j.castSucc

@[simp, grind =]
theorem evenSignedPermProj_mkEvenSign5 (b : Fin 4 → Bool) :
    evenSignedPermProj 5 (mkEvenSign5 b).1 = 1 :=
  evenSignedPermProj_signedPermAut (Subgroup.one_mem _) rfl

@[simp, grind =]
theorem evenSignedPermSign_mkEvenSign5 (b : Fin 4 → Bool) :
    evenSignedPermSign (mkEvenSign5 b).1 = extSign b :=
  evenSignedPermSign_of_signedPermAut (Subgroup.one_mem _) rfl

@[simp, grind =]
theorem toBool4_mkEvenSign5 (b : Fin 4 → Bool) :
    toBool4 (mkEvenSign5 b) = b := by
  ext j
  simp [toBool4, evenSignedPermSign_mkEvenSign5, extSign_castSucc]

@[simp, grind =]
theorem mkEvenSign5_toBool4 (e : EvenSignFive) :
    mkEvenSign5 (toBool4 e) = e := by
  apply Subtype.ext
  apply evenSignedPerm_ext
  · rw [evenSignedPermProj_mkEvenSign5]
    exact ((evenSignedPermProj_eq_one_iff e.1).mpr e.2).symm
  · rw [evenSignedPermSign_mkEvenSign5]
    exact extSign_restrict (evenSignedPermSign e.1) (evenSignedPermSign_even e.1)

private noncomputable def evenSignFiveEquiv : (Fin 4 → Bool) ≃ EvenSignFive where
  toFun := mkEvenSign5
  invFun := toBool4
  left_inv := toBool4_mkEvenSign5
  right_inv := mkEvenSign5_toBool4

theorem mkEvenSign5_one : mkEvenSign5 (fun _ ↦ true) = 1 := by
  apply Subtype.ext
  apply evenSignedPerm_ext
  · rw [Subgroup.coe_one, evenSignedPermProj_mkEvenSign5, map_one]
  · ext i
    rw [Subgroup.coe_one, evenSignedPermSign_mkEvenSign5, evenSignedPermSign_one, extSign_true]

theorem mkEvenSign5_mul (b₁ b₂ : Fin 4 → Bool) :
    mkEvenSign5 (mulBool4 b₁ b₂) = mkEvenSign5 b₁ * mkEvenSign5 b₂ := by
  apply Subtype.ext
  apply evenSignedPerm_ext
  · rw [Subgroup.coe_mul, map_mul, evenSignedPermProj_mkEvenSign5,
      evenSignedPermProj_mkEvenSign5, evenSignedPermProj_mkEvenSign5, mul_one]
  · ext i
    rw [Subgroup.coe_mul, evenSignedPermSign_mul, evenSignedPermProj_mkEvenSign5,
      evenSignedPermSign_mkEvenSign5, evenSignedPermSign_mkEvenSign5,
      evenSignedPermSign_mkEvenSign5]
    exact (extSign_mulBool4 b₁ b₂ i).symm

theorem mkEvenSign5_conj_alt (σ : alternatingGroup (Fin 5)) (b : Fin 4 → Bool) :
    conjEvenSignFive σ (mkEvenSign5 b) = mkEvenSign5 (actBool4 σ.1 b) := by
  apply Subtype.ext
  apply evenSignedPerm_ext
  · change evenSignedPermProj 5 (altToEvenSignedPerm 5 σ * (mkEvenSign5 b).1 *
      (altToEvenSignedPerm 5 σ)⁻¹) = evenSignedPermProj 5 (mkEvenSign5 (actBool4 σ.1 b)).1
    rw [map_mul, map_mul, map_inv, evenSignedPermProj_altToEvenSignedPerm,
      evenSignedPermProj_mkEvenSign5, evenSignedPermProj_mkEvenSign5, mul_one, mul_inv_cancel]
  · ext i
    change evenSignedPermSign (altToEvenSignedPerm 5 σ * (mkEvenSign5 b).1 *
      (altToEvenSignedPerm 5 σ)⁻¹) i = evenSignedPermSign (mkEvenSign5 (actBool4 σ.1 b)).1 i
    rw [evenSignedPermSign_conj_alt σ (evenSignedPermProj_mkEvenSign5 b),
      evenSignedPermSign_mkEvenSign5, evenSignedPermSign_mkEvenSign5]
    have hpar : Even (Finset.univ.filter fun k : Fin 5 ↦
        extSign b (σ.1⁻¹ k) = false).card := by
      have hbij : (Finset.univ.filter fun k : Fin 5 ↦ extSign b (σ.1⁻¹ k) = false).card =
          (Finset.univ.filter fun k : Fin 5 ↦ extSign b k = false).card :=
        Finset.card_bij (fun k _ ↦ σ.1⁻¹ k) (by simp) (fun _ _ _ _ h ↦ σ.1⁻¹.injective h)
          (fun k hk ↦ ⟨σ.1 k, by simpa using hk, by simp⟩)
      rw [hbij]
      exact extSign_even b
    exact (congrFun (extSign_restrict (fun k ↦ extSign b (σ.1⁻¹ k)) hpar) i).symm

theorem natCard_evenSignFive : Nat.card EvenSignFive = 16 := by
  rw [← Nat.card_congr evenSignFiveEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  norm_num

theorem natCard_evenSignedPerm_five :
    Nat.card (FreeGroup.evenSignedPermSubgroup 5) = 960 := by
  rw [FreeGroup.natCard_evenSignedPermSubgroup (by omega : 2 ≤ 5)]
  decide

theorem natCard_alt_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have h := FreeGroup.natCard_altSubgroup (n := 5) (by omega)
  have heq : alternatingGroup (Fin 5) ≃ FreeGroup.altSubgroup 5 :=
    Equiv.ofBijective (fun σ ↦ ⟨FreeGroup.altSubgroupHom 5 σ,
      FreeGroup.mem_altSubgroup_iff.mpr ⟨σ.1, σ.2, rfl⟩⟩)
      ⟨fun _ _ h' ↦ FreeGroup.altSubgroupHom_injective 5 (congrArg Subtype.val h'),
        fun ⟨φ, hφ⟩ ↦ by
          obtain ⟨σ, hσ, hfeq⟩ := FreeGroup.mem_altSubgroup_iff.mp hφ
          exact ⟨⟨σ, hσ⟩, Subtype.ext (Subtype.ext hfeq.symm)⟩⟩
  rw [Nat.card_congr heq, h]
  decide

/-! ### Order-$5$ Irreducibility and Orbit-Index Dichotomy on $\le 17$ Points -/

private def stdFiveCycle : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1

private lemma stdFiveCycle_apply (k : Fin 5) :
    stdFiveCycle k = ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases k <;> decide

private def stdFiveSpanMap (b m : Fin 4 → Bool) : Fin 4 → Bool :=
  let t0 := if m 0 then b else fun _ ↦ true
  let t1 := if m 1 then actBool4 stdFiveCycle b else fun _ ↦ true
  let t2 := if m 2 then actBool4 (stdFiveCycle ^ 2) b else fun _ ↦ true
  let t3 := if m 3 then actBool4 (stdFiveCycle ^ 3) b else fun _ ↦ true
  mulBool4 (mulBool4 t0 t1) (mulBool4 t2 t3)

private lemma stdFiveSpanMap_ne_one :
    ∀ b m : Fin 4 → Bool,
      b ≠ (fun _ ↦ true) → m ≠ (fun _ ↦ false) →
      stdFiveSpanMap b m ≠ (fun _ ↦ true) := by
  decide

private lemma bool_cond_xor_pair :
    ∀ u₁ u₂ v : Bool,
      ((if u₁ then v else true) == (if u₂ then v else true)) =
        (if !(u₁ == u₂) then v else true) := by
  decide

private lemma stdFiveSpanMap_xor (b m₁ m₂ : Fin 4 → Bool) :
    stdFiveSpanMap b (fun k ↦ !(m₁ k == m₂ k)) =
      mulBool4 (stdFiveSpanMap b m₁) (stdFiveSpanMap b m₂) := by
  ext j
  dsimp only [stdFiveSpanMap, mulBool4]
  have hite : ∀ (u : Bool) (f : Fin 4 → Bool),
      (if u then f else fun _ ↦ true) j = (if u then f j else true) := fun u f ↦ by
    cases u <;> rfl
  simp only [hite]
  rw [beq_eight_rearrange
    (if m₂ 0 then b j else true)
    (if m₂ 1 then actBool4 stdFiveCycle b j else true)
    (if m₂ 2 then actBool4 (stdFiveCycle ^ 2) b j else true)
    (if m₂ 3 then actBool4 (stdFiveCycle ^ 3) b j else true)
    (if m₁ 0 then b j else true)
    (if m₁ 1 then actBool4 stdFiveCycle b j else true)
    (if m₁ 2 then actBool4 (stdFiveCycle ^ 2) b j else true)
    (if m₁ 3 then actBool4 (stdFiveCycle ^ 3) b j else true)]
  rw [bool_cond_xor_pair (m₂ 0) (m₁ 0), bool_cond_xor_pair (m₂ 1) (m₁ 1),
    bool_cond_xor_pair (m₂ 2) (m₁ 2), bool_cond_xor_pair (m₂ 3) (m₁ 3)]
  simp only [Bool.beq_comm (a := m₂ _)]

private lemma stdFiveSpanMap_injective {b : Fin 4 → Bool} (hb : b ≠ fun _ ↦ true) :
    Function.Injective (stdFiveSpanMap b) := by
  intro m₁ m₂ h
  by_contra hne
  let d : Fin 4 → Bool := fun k ↦ !(m₁ k == m₂ k)
  have hd : d ≠ (fun _ ↦ false) := by
    intro hd0
    apply hne
    ext k
    have hk := congrFun hd0 k
    dsimp only [d] at hk
    cases hm1 : m₁ k <;> cases hm2 : m₂ k <;> simp [hm1, hm2] at hk ⊢
  have hzero : stdFiveSpanMap b d = (fun _ ↦ true) := by
    rw [stdFiveSpanMap_xor, h, mulBool4_self]
  exact stdFiveSpanMap_ne_one b d hb hd hzero

private lemma actBool4_mul (τ₁ τ₂ : Equiv.Perm (Fin 5)) (b : Fin 4 → Bool) :
    actBool4 (τ₁ * τ₂) b = actBool4 τ₁ (actBool4 τ₂ b) := by
  ext j
  have hpar : Even (Finset.univ.filter fun k : Fin 5 ↦
      extSign b (τ₂⁻¹ k) = false).card := by
    have hbij : (Finset.univ.filter fun k : Fin 5 ↦ extSign b (τ₂⁻¹ k) = false).card =
        (Finset.univ.filter fun k : Fin 5 ↦ extSign b k = false).card :=
      Finset.card_bij (fun k _ ↦ τ₂⁻¹ k) (by simp) (fun _ _ _ _ h ↦ τ₂⁻¹.injective h)
        (fun k hk ↦ ⟨τ₂ k, by simpa using hk, by simp⟩)
    rw [hbij]
    exact extSign_even b
  change extSign b ((τ₁ * τ₂)⁻¹ j.castSucc) =
    extSign (fun k : Fin 4 ↦ extSign b (τ₂⁻¹ k.castSucc)) (τ₁⁻¹ j.castSucc)
  rw [extSign_restrict (fun k ↦ extSign b (τ₂⁻¹ k)) hpar, mul_inv_rev, Equiv.Perm.mul_apply]

private lemma actBool4_mulBool4 (τ : Equiv.Perm (Fin 5)) (b₁ b₂ : Fin 4 → Bool) :
    actBool4 τ (mulBool4 b₁ b₂) = mulBool4 (actBool4 τ b₁) (actBool4 τ b₂) := by
  ext j
  dsimp only [actBool4]
  rw [← extSign_mulBool4 b₁ b₂ (τ⁻¹ j.castSucc)]
  exact Bool.beq_comm

private lemma perm_order_five_conj_stdFiveCycle {σ : Equiv.Perm (Fin 5)} (hord : orderOf σ = 5) :
    ∃ τ : Equiv.Perm (Fin 5), τ * stdFiveCycle * τ⁻¹ = σ := by
  have hne1 : σ ≠ 1 := by intro h; simp [h] at hord
  have hpow5 : σ ^ 5 = 1 :=
    (congrArg (σ ^ ·) hord.symm).trans (pow_orderOf_eq_one σ)
  have hex : ∃ x₀ : Fin 5, σ x₀ ≠ x₀ := by
    by_contra hall; push Not at hall; exact hne1 (Equiv.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  let f : Fin 5 → Fin 5 := fun k ↦ (σ ^ k.val) x₀
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hfix_diff : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → (σ ^ d) x₀ = x₀ → False := by
      intro d hd1 hd4 hfix
      have hpow_mul : ∀ m : ℕ, (σ ^ (d * m)) x₀ = x₀ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
      have hcop : ∃ m u : ℕ, d * m = 5 * u + 1 := by
        interval_cases d
        · exact ⟨1, 0, rfl⟩
        · exact ⟨3, 1, rfl⟩
        · exact ⟨2, 1, rfl⟩
        · exact ⟨4, 3, rfl⟩
      obtain ⟨m, u, hmu⟩ := hcop
      have h1 := hpow_mul m
      rw [hmu, pow_add, pow_mul, hpow5, one_pow, pow_one, one_mul] at h1
      exact hx₀ h1
    rcases hlt_or with hlt | hlt
    · have hsub : (σ ^ (j.val - i.val)) x₀ = x₀ := by
        apply (σ ^ i.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hij.symm
      exact hfix_diff (j.val - i.val) (by omega) (by omega) hsub
    · have hsub : (σ ^ (i.val - j.val)) x₀ = x₀ := by
        apply (σ ^ j.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hij
      exact hfix_diff (i.val - j.val) (by omega) (by omega) hsub
  let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨τ, Equiv.ext fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := τ.surjective x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, τ.symm_apply_apply]
  rw [stdFiveCycle_apply]
  change f ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ = σ (f k)
  dsimp only [f]
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  by_cases hk4 : k.val < 4
  · rw [Nat.mod_eq_of_lt (by omega)]
  · have hk_eq : k.val = 4 := by omega
    rw [hk_eq, show (4 + 1) % 5 = 0 by decide, pow_zero, Equiv.Perm.one_apply, hpow5,
      Equiv.Perm.one_apply]

private theorem evenSignFive_eq_top_of_order_five_conj {M : Subgroup EvenSignFive}
    {σ : alternatingGroup (Fin 5)} (hord : orderOf σ = 5)
    (hinv : ∀ e ∈ M, conjEvenSignFive σ e ∈ M)
    (hnt : ∃ e ∈ M, e ≠ 1) : M = ⊤ := by
  rw [eq_top_iff]
  rintro target -
  obtain ⟨e₀, he₀M, he₀1⟩ := hnt
  have hord_perm : orderOf σ.1 = 5 := (Subgroup.orderOf_coe σ).trans hord
  obtain ⟨τ, hτ⟩ := perm_order_five_conj_stdFiveCycle hord_perm
  let b₀ : Fin 4 → Bool := actBool4 τ⁻¹ (toBool4 e₀)
  have hb₀ : b₀ ≠ (fun _ ↦ true) := by
    intro hb1
    apply he₀1
    have htb : toBool4 e₀ = fun _ ↦ true := by
      have h1 := congrArg (actBool4 τ) hb1
      rw [← actBool4_mul, mul_inv_cancel, actBool4_one, actBool4_true] at h1
      exact h1
    rw [← mkEvenSign5_toBool4 e₀, htb, mkEvenSign5_one]
  have hsurj : Function.Surjective (stdFiveSpanMap b₀) :=
    Finite.surjective_of_injective (stdFiveSpanMap_injective hb₀)
  obtain ⟨m, hm⟩ := hsurj (actBool4 τ⁻¹ (toBool4 target))
  have hpow_mem : ∀ k : ℕ, mkEvenSign5 (actBool4 τ (actBool4 (stdFiveCycle ^ k) b₀)) ∈ M := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, actBool4_one, ← actBool4_mul, mul_inv_cancel, actBool4_one, mkEvenSign5_toBool4]
      exact he₀M
    | succ k ih =>
      have hmul_eq : τ * stdFiveCycle ^ (k + 1) =
          (τ * stdFiveCycle * τ⁻¹) * (τ * stdFiveCycle ^ k) := by
        rw [pow_succ']
        group
      have hstep : actBool4 τ (actBool4 (stdFiveCycle ^ (k + 1)) b₀) =
          actBool4 σ.1 (actBool4 τ (actBool4 (stdFiveCycle ^ k) b₀)) := by
        rw [← actBool4_mul, hmul_eq,
          actBool4_mul (τ * stdFiveCycle * τ⁻¹) (τ * stdFiveCycle ^ k),
          actBool4_mul τ (stdFiveCycle ^ k), hτ]
      rw [hstep, ← mkEvenSign5_conj_alt]
      exact hinv _ ih
  have htarget_b : toBool4 target = actBool4 τ (stdFiveSpanMap b₀ m) := by
    rw [hm, ← actBool4_mul, mul_inv_cancel, actBool4_one]
  rw [← mkEvenSign5_toBool4 target, htarget_b]
  dsimp only [stdFiveSpanMap]
  rw [actBool4_mulBool4, actBool4_mulBool4, actBool4_mulBool4,
    mkEvenSign5_mul, mkEvenSign5_mul, mkEvenSign5_mul]
  refine M.mul_mem (M.mul_mem ?_ ?_) (M.mul_mem ?_ ?_)
  · split_ifs
    · have h0 := hpow_mem 0
      rwa [pow_zero, actBool4_one] at h0
    · rw [actBool4_true, mkEvenSign5_one]; exact M.one_mem
  · split_ifs
    · have h1 := hpow_mem 1
      rwa [pow_one] at h1
    · rw [actBool4_true, mkEvenSign5_one]; exact M.one_mem
  · split_ifs
    · exact hpow_mem 2
    · rw [actBool4_true, mkEvenSign5_one]; exact M.one_mem
  · split_ifs
    · exact hpow_mem 3
    · rw [actBool4_true, mkEvenSign5_one]; exact M.one_mem

/-- Orbit-index dichotomy for any action of $D_5'$ on a finite set $X$ of cardinality $\le 17$:
for every $x \in X$, either $E_5$ fixes $x$ pointwise, or $|D_5' \cdot x| = 16$ with trivial
$E_5$-stabilizer and surjective $A_5$-projection, or $|D_5' \cdot x| = 10$ with
$|(\mathrm{Stab}_{D_5'}(x)) \cap E_5| = 8$ and $|\pi(\mathrm{Stab}_{D_5'}(x))| = 12$. -/
theorem orbit_evenSignedPerm_five_dichotomy {X : Type*} [Finite X]
    [MulAction (FreeGroup.evenSignedPermSubgroup 5) X] (hX : Nat.card X ≤ 17) (x : X) :
    (∀ e : (FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5),
      e.1 • x = x) ∨
    (Nat.card (MulAction.orbit (FreeGroup.evenSignedPermSubgroup 5) x) = 16 ∧
      (MulAction.stabilizer (FreeGroup.evenSignedPermSubgroup 5) x).subgroupOf
        ((FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5)) = ⊥ ∧
      (MulAction.stabilizer (FreeGroup.evenSignedPermSubgroup 5) x).map
        (evenSignedPermProj 5) = ⊤) ∨
    (Nat.card (MulAction.orbit (FreeGroup.evenSignedPermSubgroup 5) x) = 10 ∧
      Nat.card ((MulAction.stabilizer (FreeGroup.evenSignedPermSubgroup 5) x).subgroupOf
        ((FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5))) = 8 ∧
      Nat.card ((MulAction.stabilizer (FreeGroup.evenSignedPermSubgroup 5) x).map
        (evenSignedPermProj 5)) = 12) := by
  classical
  let D := FreeGroup.evenSignedPermSubgroup 5
  have hfinD : Finite D := Nat.finite_of_card_ne_zero (by rw [natCard_evenSignedPerm_five]; omega)
  let E : Subgroup D := EvenSignFive
  let H := MulAction.stabilizer D x
  let O := MulAction.orbit D x
  let K := H.map (evenSignedPermProj 5)
  let M := H.subgroupOf E
  by_cases hMtop : M = ⊤
  · left
    intro e
    have he : e ∈ M := hMtop ▸ Subgroup.mem_top e
    exact he
  · right
    have horb_card : Nat.card O = H.index := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer D x)
    have horb_le : H.index ≤ 17 := by
      rw [← horb_card]
      exact (Nat.card_mono (Set.toFinite _) (Set.subset_univ _)).trans
        ((Nat.card_congr (Equiv.Set.univ X)).le.trans hX)
    let πH : H →* K :=
      ((evenSignedPermProj 5).comp H.subtype).codRestrict K fun h ↦ ⟨h.1, h.2, rfl⟩
    have hπH_surj : Function.Surjective πH := by
      rintro ⟨_, h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, rfl⟩
    have hker_card : Nat.card πH.ker = Nat.card M := by
      refine Nat.card_congr
        { toFun := fun z ↦ ⟨⟨z.1.1, (evenSignedPermProj_eq_one_iff z.1.1).mp
              (congrArg Subtype.val z.2)⟩, z.1.2⟩
          invFun := fun m ↦ ⟨⟨m.1.1, m.2⟩,
            Subtype.ext ((evenSignedPermProj_eq_one_iff m.1.1).mpr m.1.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hH_card : Nat.card H = Nat.card M * Nat.card K := by
      have hquot : πH.ker.index = Nat.card K := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj).toEquiv
      have hmul := Subgroup.index_mul_card πH.ker
      rw [hquot, hker_card, mul_comm] at hmul
      exact hmul.symm
    have hD_mul : H.index * Nat.card H = 960 :=
      (Subgroup.index_mul_card H).trans natCard_evenSignedPerm_five
    have hE_mul : M.index * Nat.card M = 16 :=
      (Subgroup.index_mul_card M).trans natCard_evenSignFive
    have hA_mul : K.index * Nat.card K = 60 :=
      (Subgroup.index_mul_card K).trans natCard_alt_five
    have hH_pos : 0 < Nat.card H := Nat.card_pos
    have hidx_prod : H.index = M.index * K.index := by
      have h960 : (M.index * K.index) * Nat.card H = H.index * Nat.card H := by
        calc (M.index * K.index) * Nat.card H
            = (M.index * Nat.card M) * (K.index * Nat.card K) := by rw [hH_card]; ring
          _ = 16 * 60 := by rw [hE_mul, hA_mul]
          _ = 960 := by norm_num
          _ = H.index * Nat.card H := hD_mul.symm
      exact Nat.eq_of_mul_eq_mul_right hH_pos h960.symm
    have hM_idx_ge : 2 ≤ M.index := by
      have hne1 : M.index ≠ 1 := mt Subgroup.index_eq_one.mp hMtop
      have hpos : 0 < M.index := by
        by_contra h0; push Not at h0
        have hz : M.index = 0 := by omega
        rw [hz, zero_mul] at hE_mul
        omega
      omega
    have hK_inv : ∀ σ ∈ K, ∀ e ∈ M, conjEvenSignFive σ e ∈ M := by
      rintro σ ⟨h, hhH, rfl⟩ e heM
      change altToEvenSignedPerm 5 (evenSignedPermProj 5 h) * e.1 *
        (altToEvenSignedPerm 5 (evenSignedPermProj 5 h))⁻¹ ∈ H
      let c : D := h⁻¹ * altToEvenSignedPerm 5 (evenSignedPermProj 5 h)
      have hcE : c.1 ∈ FreeGroup.evenSignSubgroup 5 := by
        rw [← evenSignedPermProj_eq_one_iff, map_mul, map_inv,
          evenSignedPermProj_altToEvenSignedPerm, inv_mul_cancel]
      have halt : altToEvenSignedPerm 5 (evenSignedPermProj 5 h) = h * c := by simp [c]
      have hcomm : c * e.1 * c⁻¹ = e.1 := by
        rw [(evenSignSubgroup_comm hcE e.2).eq, mul_inv_cancel_right]
      rw [halt, mul_inv_rev, show h * c * e.1 * (c⁻¹ * h⁻¹) = h * (c * e.1 * c⁻¹) * h⁻¹ by group,
        hcomm]
      exact H.mul_mem (H.mul_mem hhH heM) (H.inv_mem hhH)
    by_cases hdvd5 : 5 ∣ Nat.card K
    · left
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      let _ : Fintype K := Fintype.ofFinite K
      have hdvd5' : 5 ∣ Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨k, hk5⟩ := exists_prime_orderOf_dvd_card 5 hdvd5'
      have hord_σ : orderOf k.1 = 5 := (Subgroup.orderOf_coe k).trans hk5
      have hMbot : M = ⊥ := by
        by_contra hMne
        have hnt : ∃ e ∈ M, e ≠ 1 := by
          by_contra hall; push Not at hall
          exact hMne (eq_bot_iff.mpr fun e he ↦ Subgroup.mem_bot.mpr (hall e he))
        exact hMtop (evenSignFive_eq_top_of_order_five_conj hord_σ (hK_inv k.1 k.2) hnt)
      have hM_card1 : Nat.card M = 1 := by rw [hMbot]; exact Nat.card_unique
      rw [hM_card1, mul_one] at hE_mul
      rw [hE_mul] at hidx_prod
      have hK_pos : 1 ≤ K.index := by
        by_contra h0; push Not at h0
        have hz : K.index = 0 := by omega
        rw [hz, zero_mul] at hA_mul
        omega
      have hK_idx1 : K.index = 1 := by omega
      have hKtop : K = ⊤ := Subgroup.index_eq_one.mp hK_idx1
      exact ⟨horb_card.trans (by omega), hMbot, hKtop⟩
    · right
      have hp5 : Nat.Prime 5 := by decide
      have hdvd60 : 5 ∣ K.index * Nat.card K := by rw [hA_mul]; decide
      have hdvd_idx : 5 ∣ K.index := (hp5.dvd_mul.mp hdvd60).resolve_right hdvd5
      obtain ⟨q, hq⟩ := hdvd_idx
      have hq_pos : 1 ≤ q := by
        by_contra h0; push Not at h0
        have hz : q = 0 := by omega
        rw [hz, mul_zero] at hq
        rw [hq, zero_mul] at hA_mul
        omega
      have hle1 : 2 * (5 * q) ≤ H.index := by
        rw [hidx_prod, hq]
        exact Nat.mul_le_mul_right (5 * q) hM_idx_ge
      have hq1 : q = 1 := by omega
      have hK_idx5 : K.index = 5 := by omega
      rw [hK_idx5] at hA_mul hidx_prod
      have hM_le3 : M.index ≤ 3 := by omega
      have hM_idx2 : M.index = 2 := by
        have hcases : M.index = 2 ∨ M.index = 3 := by omega
        rcases hcases with h2 | h3
        · exact h2
        · rw [h3] at hE_mul; omega
      rw [hM_idx2] at hE_mul hidx_prod
      have hM8 : Nat.card M = 8 := by omega
      have hK12 : Nat.card K = 12 := by omega
      exact ⟨horb_card.trans (by omega), hM8, hK12⟩

/-! ### Cohomology Vanishing $H^1(A_5, E_5) = 0$ and Elimination of $16$-Orbits -/

private def altGenS : alternatingGroup (Fin 5) :=
  ⟨stdFiveCycle, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def altGenT : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma closure_altGenS_altGenT :
    Subgroup.closure ({altGenS, altGenT} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  let L := Subgroup.closure ({altGenS, altGenT} : Set (alternatingGroup (Fin 5)))
  have hfinA : Finite (alternatingGroup (Fin 5)) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_alt_five]; omega)
  have hs_mem : altGenS ∈ L := Subgroup.subset_closure (Set.mem_insert _ _)
  have ht_mem : altGenT ∈ L :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hst_mem : altGenS * altGenT ∈ L := L.mul_mem hs_mem ht_mem
  have hs_ord : orderOf altGenS = 5 := by
    have hp5 : Nat.Prime 5 := by decide
    have hdvd : orderOf altGenS ∣ 5 := orderOf_dvd_of_pow_eq_one (by decide : altGenS ^ 5 = 1)
    rcases hp5.eq_one_or_self_of_dvd _ hdvd with h1 | h5
    · exfalso; exact (by decide : altGenS ≠ 1) (orderOf_eq_one_iff.mp h1)
    · exact h5
  have ht_ord : orderOf altGenT = 2 := by
    have hp2 : Nat.Prime 2 := by decide
    have hdvd : orderOf altGenT ∣ 2 := orderOf_dvd_of_pow_eq_one (by decide : altGenT ^ 2 = 1)
    rcases hp2.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exfalso; exact (by decide : altGenT ≠ 1) (orderOf_eq_one_iff.mp h1)
    · exact h2
  have hst_ord : orderOf (altGenS * altGenT) = 3 := by
    have hp3 : Nat.Prime 3 := by decide
    have hdvd : orderOf (altGenS * altGenT) ∣ 3 :=
      orderOf_dvd_of_pow_eq_one (by decide : (altGenS * altGenT) ^ 3 = 1)
    rcases hp3.eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exfalso; exact (by decide : altGenS * altGenT ≠ 1) (orderOf_eq_one_iff.mp h1)
    · exact h3
  have hdvd5 : 5 ∣ Nat.card L := by
    have h1 : orderOf (⟨altGenS, hs_mem⟩ : L) = 5 :=
      (Subgroup.orderOf_coe (⟨altGenS, hs_mem⟩ : L)).symm.trans hs_ord
    have hd := orderOf_dvd_natCard (⟨altGenS, hs_mem⟩ : L)
    rwa [h1] at hd
  have hdvd2 : 2 ∣ Nat.card L := by
    have h1 : orderOf (⟨altGenT, ht_mem⟩ : L) = 2 :=
      (Subgroup.orderOf_coe (⟨altGenT, ht_mem⟩ : L)).symm.trans ht_ord
    have hd := orderOf_dvd_natCard (⟨altGenT, ht_mem⟩ : L)
    rwa [h1] at hd
  have hdvd3 : 3 ∣ Nat.card L := by
    have h1 : orderOf (⟨altGenS * altGenT, hst_mem⟩ : L) = 3 :=
      (Subgroup.orderOf_coe (⟨altGenS * altGenT, hst_mem⟩ : L)).symm.trans hst_ord
    have hd := orderOf_dvd_natCard (⟨altGenS * altGenT, hst_mem⟩ : L)
    rwa [h1] at hd
  have hmul : L.index * Nat.card L = 60 := (Subgroup.index_mul_card L).trans natCard_alt_five
  have hmod5 : Nat.card L % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd5
  have hmod2 : Nat.card L % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd2
  have hmod3 : Nat.card L % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd3
  have hL_pos : 0 < Nat.card L := Nat.card_pos
  have hL_le : Nat.card L ≤ 60 := Nat.le_of_dvd (by omega) ⟨L.index, by linarith⟩
  have hcard_cases : Nat.card L = 30 ∨ Nat.card L = 60 := by omega
  rcases hcard_cases with h30 | h60
  · have hidx2 : L.index = 2 := by rw [h30] at hmul; omega
    have hnorm : L.Normal := Subgroup.normal_of_index_eq_two hidx2
    have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp)
    rcases hnorm.eq_bot_or_eq_top with hbot | htop
    · exfalso
      exact (by decide : altGenS ≠ 1) (Subgroup.mem_bot.mp (hbot ▸ hs_mem))
    · exact htop
  · have hidx1 : L.index = 1 := by rw [h60] at hmul; omega
    exact Subgroup.index_eq_one.mp hidx1

private def coboundaryBool4 (bu : Fin 4 → Bool) : Fin 4 → Bool :=
  mulBool4 (actBool4 stdFiveCycle bu) (actBool4 (stdFiveCycle ^ 3) bu)

private lemma cocycle_coboundary_bool4 :
    ∀ bu bv : Fin 4 → Bool,
      mulBool4 bv (actBool4 (Equiv.swap 0 1 * Equiv.swap 2 3) bv) = (fun _ ↦ true) →
      (let w := mulBool4 bu (actBool4 stdFiveCycle bv)
       let st := stdFiveCycle * (Equiv.swap 0 1 * Equiv.swap 2 3)
       mulBool4 w (mulBool4 (actBool4 st w) (actBool4 (st ^ 2) w)) = (fun _ ↦ true)) →
      bu = mulBool4 (coboundaryBool4 bu) (actBool4 stdFiveCycle (coboundaryBool4 bu)) ∧
      bv = mulBool4 (coboundaryBool4 bu)
        (actBool4 (Equiv.swap 0 1 * Equiv.swap 2 3) (coboundaryBool4 bu)) := by
  decide

/-- Vanishing of $H^1(A_5, E_5)$ on regular $E_5$-orbits: if a $D_5'$-orbit $O$ has cardinality
$16$ and trivial $E_5$-stabilizer at $x_0$, then some point $y_0 \in O$ is fixed by all of
$A_5 \hookrightarrow D_5'$. -/
theorem exists_alt_fixed_point_of_regular_evenSign_orbit {X : Type*} [Finite X]
    [MulAction (FreeGroup.evenSignedPermSubgroup 5) X] {x₀ : X}
    (hcard : Nat.card (MulAction.orbit (FreeGroup.evenSignedPermSubgroup 5) x₀) = 16)
    (hreg : (MulAction.stabilizer (FreeGroup.evenSignedPermSubgroup 5) x₀).subgroupOf
      ((FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5)) = ⊥) :
    ∃ y₀ ∈ MulAction.orbit (FreeGroup.evenSignedPermSubgroup 5) x₀,
      ∀ σ : alternatingGroup (Fin 5), (altToEvenSignedPerm 5 σ) • y₀ = y₀ := by
  let D := FreeGroup.evenSignedPermSubgroup 5
  let O := MulAction.orbit D x₀
  let orbMap : (Fin 4 → Bool) → O := fun b ↦ ⟨(mkEvenSign5 b).1 • x₀, ⟨(mkEvenSign5 b).1, rfl⟩⟩
  have horb_inj : Function.Injective orbMap := by
    intro b₁ b₂ h
    have heq : (mkEvenSign5 b₁).1 • x₀ = (mkEvenSign5 b₂).1 • x₀ := congrArg Subtype.val h
    have hstab : ((mkEvenSign5 b₂)⁻¹ * mkEvenSign5 b₁).1 • x₀ = x₀ := by
      rw [Subgroup.coe_mul, mul_smul, heq, Subgroup.coe_inv, inv_smul_smul]
    have hmem : (mkEvenSign5 b₂)⁻¹ * mkEvenSign5 b₁ ∈
        (MulAction.stabilizer D x₀).subgroupOf EvenSignFive := hstab
    rw [hreg, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact evenSignFiveEquiv.injective hmem.symm
  have horb_bij : Function.Bijective orbMap := by
    let _ : Fintype O := Fintype.ofFinite O
    have hcard_eq : Fintype.card (Fin 4 → Bool) = Fintype.card O := by
      rw [(Nat.card_eq_fintype_card (α := O)).symm, hcard, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      norm_num
    exact (Fintype.bijective_iff_injective_and_card orbMap).mpr ⟨horb_inj, hcard_eq⟩
  obtain ⟨bu, hbu⟩ := horb_bij.2 ⟨altToEvenSignedPerm 5 altGenS • x₀, ⟨_, rfl⟩⟩
  obtain ⟨bv, hbv⟩ := horb_bij.2 ⟨altToEvenSignedPerm 5 altGenT • x₀, ⟨_, rfl⟩⟩
  have hbu_val : (mkEvenSign5 bu).1 • x₀ = altToEvenSignedPerm 5 altGenS • x₀ :=
    congrArg Subtype.val hbu
  have hbv_val : (mkEvenSign5 bv).1 • x₀ = altToEvenSignedPerm 5 altGenT • x₀ :=
    congrArg Subtype.val hbv
  have hstep_smul : ∀ (σ : alternatingGroup (Fin 5)) (bz b : Fin 4 → Bool),
      (mkEvenSign5 bz).1 • x₀ = altToEvenSignedPerm 5 σ • x₀ →
      altToEvenSignedPerm 5 σ • ((mkEvenSign5 b).1 • x₀) =
        (mkEvenSign5 (mulBool4 bz (actBool4 σ.1 b))).1 • x₀ := by
    intro σ bz b hbz
    have hconj : altToEvenSignedPerm 5 σ * (mkEvenSign5 b).1 =
        (mkEvenSign5 (actBool4 σ.1 b)).1 * altToEvenSignedPerm 5 σ := by
      have hc := congrArg Subtype.val (mkEvenSign5_conj_alt σ b)
      change altToEvenSignedPerm 5 σ * (mkEvenSign5 b).1 * (altToEvenSignedPerm 5 σ)⁻¹ =
        (mkEvenSign5 (actBool4 σ.1 b)).1 at hc
      rw [← hc, inv_mul_cancel_right]
    rw [← mul_smul, hconj, mul_smul, ← hbz, ← mul_smul, ← Subgroup.coe_mul, ← mkEvenSign5_mul,
      mulBool4_comm]
  have hbv_cocycle : mulBool4 bv (actBool4 altGenT.1 bv) = (fun _ ↦ true) := by
    apply horb_inj
    apply Subtype.ext
    change (mkEvenSign5 (mulBool4 bv (actBool4 altGenT.1 bv))).1 • x₀ =
      (mkEvenSign5 (fun _ ↦ true)).1 • x₀
    rw [← hstep_smul altGenT bv bv hbv_val, hbv_val, ← mul_smul, ← map_mul,
      (by decide : altGenT * altGenT = 1), map_one, one_smul, mkEvenSign5_one, Subgroup.coe_one,
      one_smul]
  let w := mulBool4 bu (actBool4 altGenS.1 bv)
  have hw_val : (mkEvenSign5 w).1 • x₀ = altToEvenSignedPerm 5 (altGenS * altGenT) • x₀ := by
    rw [map_mul, mul_smul, ← hbv_val, hstep_smul altGenS bu bv hbu_val]
  have hw_cocycle :
      mulBool4 w (mulBool4 (actBool4 (altGenS * altGenT).1 w)
        (actBool4 ((altGenS * altGenT).1 ^ 2) w)) = (fun _ ↦ true) := by
    apply horb_inj
    apply Subtype.ext
    let st := altGenS * altGenT
    have h1 := hstep_smul st w w hw_val
    have h2 := hstep_smul st w (mulBool4 w (actBool4 st.1 w)) hw_val
    rw [actBool4_mulBool4 st.1 w (actBool4 st.1 w), ← actBool4_mul, ← sq] at h2
    change (mkEvenSign5 (mulBool4 w (mulBool4 (actBool4 st.1 w)
      (actBool4 (st.1 ^ 2) w)))).1 • x₀ = (mkEvenSign5 (fun _ ↦ true)).1 • x₀
    have hst3 : st * st * (altGenS * altGenT) = 1 := by decide
    rw [← h2, ← h1, hw_val, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, hst3,
      map_one, one_smul, mkEvenSign5_one, Subgroup.coe_one, one_smul]
  obtain ⟨hbu_cob, hbv_cob⟩ := cocycle_coboundary_bool4 bu bv hbv_cocycle hw_cocycle
  let be := coboundaryBool4 bu
  let y₀ := (mkEvenSign5 be).1 • x₀
  refine ⟨y₀, ⟨(mkEvenSign5 be).1, rfl⟩, ?_⟩
  have hfix_S : altToEvenSignedPerm 5 altGenS • y₀ = y₀ := by
    change altToEvenSignedPerm 5 altGenS • ((mkEvenSign5 be).1 • x₀) = (mkEvenSign5 be).1 • x₀
    rw [hstep_smul altGenS bu be hbu_val]
    have hbu_cob' : bu = mulBool4 be (actBool4 altGenS.1 be) := hbu_cob
    have hsimpl : mulBool4 bu (actBool4 altGenS.1 be) = be := by
      rw [hbu_cob', mulBool4_assoc, mulBool4_self, mulBool4_comm be, mulBool4_true_left]
    rw [hsimpl]
  have hfix_T : altToEvenSignedPerm 5 altGenT • y₀ = y₀ := by
    change altToEvenSignedPerm 5 altGenT • ((mkEvenSign5 be).1 • x₀) = (mkEvenSign5 be).1 • x₀
    rw [hstep_smul altGenT bv be hbv_val]
    have hbv_cob' : bv = mulBool4 be (actBool4 altGenT.1 be) := hbv_cob
    have hsimpl : mulBool4 bv (actBool4 altGenT.1 be) = be := by
      rw [hbv_cob', mulBool4_assoc, mulBool4_self, mulBool4_comm be, mulBool4_true_left]
    rw [hsimpl]
  let FixA : Subgroup (alternatingGroup (Fin 5)) :=
    (MulAction.stabilizer D y₀).comap (altToEvenSignedPerm 5)
  have htop : (⊤ : Subgroup (alternatingGroup (Fin 5))) ≤ FixA := by
    rw [← closure_altGenS_altGenT, Subgroup.closure_le]
    rintro σ (rfl | rfl)
    · exact hfix_S
    · exact hfix_T
  intro σ
  exact htop (Subgroup.mem_top σ)

private def splitBool4 : (Bool × Bool) × (Bool × Bool) → (Fin 4 → Bool)
  | ((c₀, c₁), (d₂, d₃)) => ![c₀, c₁, (c₀ == c₁) == d₂, (c₀ == c₁) == d₃]

private def unsplitBool4 (b : Fin 4 → Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((b 0, b 1), ((b 0 == b 1) == b 2, (b 0 == b 1) == b 3))

private lemma unsplitBool4_splitBool4 :
    ∀ x : (Bool × Bool) × (Bool × Bool), unsplitBool4 (splitBool4 x) = x := by
  decide

private lemma splitBool4_unsplitBool4 :
    ∀ b : Fin 4 → Bool, splitBool4 (unsplitBool4 b) = b := by
  decide

private def splitBool4Equiv : ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 4 → Bool) where
  toFun := splitBool4
  invFun := unsplitBool4
  left_inv := unsplitBool4_splitBool4
  right_inv := splitBool4_unsplitBool4

/-- Even $3$-cycle $(2\;3\;4) \in S_5$ fixing $0$ and $1$. -/
@[expose] def perm234 : Equiv.Perm (Fin 5) :=
  Equiv.swap 2 3 * Equiv.swap 3 4

private lemma actBool4_perm234_fix_iff :
    ∀ x : (Bool × Bool) × (Bool × Bool),
      actBool4 perm234 (splitBool4 x) = splitBool4 x ↔ x.2 = (true, true) := by
  decide

private lemma mulBool4_lastTwo_splitBool4 :
    ∀ (c d : Bool × Bool),
      mulBool4 ![true, true, d.1, d.2] (splitBool4 (c, (true, true))) = splitBool4 (c, d) := by
  decide

private def actBool4Perm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 4 → Bool) where
  toFun := actBool4 σ
  invFun := actBool4 σ⁻¹
  left_inv b := by rw [← actBool4_mul, inv_mul_cancel, actBool4_one]
  right_inv b := by rw [← actBool4_mul, mul_inv_cancel, actBool4_one]

private def tauFromPerm (p : Equiv.Perm (Bool × Bool)) : Equiv.Perm (Fin 4 → Bool) :=
  splitBool4Equiv.permCongr (p.prodCongr (Equiv.refl (Bool × Bool)))

private def c012Pair : (Bool × Bool) × (Bool × Bool) → (Bool × Bool) × (Bool × Bool)
  | ((c₀, c₁), (d₂, d₃)) => (((c₀ == c₁) == d₂, c₀), (d₂, c₀ == (d₂ == d₃)))

private def c012InvPair : (Bool × Bool) × (Bool × Bool) → (Bool × Bool) × (Bool × Bool)
  | ((c₀, c₁), (d₂, d₃)) => ((c₁, (c₀ == c₁) == d₂), (d₂, c₁ == (d₂ == d₃)))

private def s12Pair : (Bool × Bool) × (Bool × Bool) → (Bool × Bool) × (Bool × Bool)
  | ((c₀, c₁), (d₂, d₃)) => ((c₀, (c₀ == c₁) == d₂), (d₂, c₀ == d₃))

private lemma unsplit_act_c012 :
    ∀ x : (Bool × Bool) × (Bool × Bool),
      unsplitBool4 (actBool4 (Equiv.swap 0 1 * Equiv.swap 1 2) (splitBool4 x)) = c012Pair x := by
  decide

private lemma unsplit_act_c012_inv :
    ∀ x : (Bool × Bool) × (Bool × Bool),
      unsplitBool4 (actBool4 (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ (splitBool4 x)) =
        c012InvPair x := by
  decide

private lemma unsplit_act_s12 :
    ∀ x : (Bool × Bool) × (Bool × Bool),
      unsplitBool4 (actBool4 (Equiv.swap 1 2 * Equiv.swap 3 4) (splitBool4 x)) = s12Pair x := by
  decide

private lemma unsplit_act_s12_inv :
    ∀ x : (Bool × Bool) × (Bool × Bool),
      unsplitBool4 (actBool4 (Equiv.swap 1 2 * Equiv.swap 3 4)⁻¹ (splitBool4 x)) = s12Pair x := by
  decide

private def tauPair (f : Bool × Bool → Bool × Bool) :
    (Bool × Bool) × (Bool × Bool) → (Bool × Bool) × (Bool × Bool)
  | (c, d) => (f c, d)

private def invBool2 (f : Bool × Bool → Bool × Bool) (y : Bool × Bool) : Bool × Bool :=
  if f (true, true) == y then (true, true)
  else if f (true, false) == y then (true, false)
  else if f (false, true) == y then (false, true)
  else (false, false)

private def mkBool2Fn (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : Bool) : Bool × Bool → Bool × Bool
  | (false, false) => (a₀, b₀)
  | (false, true) => (a₁, b₁)
  | (true, false) => (a₂, b₂)
  | (true, true) => (a₃, b₃)

private lemma pair_eq_id_of_gersten_r2 :
    ∀ a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : Bool,
      let f := mkBool2Fn a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃
      (∀ x : Bool × Bool, invBool2 f (f x) = x) →
      (let t := tauPair f
       let tinv := tauPair (invBool2 f)
       let t12 := fun x ↦ c012Pair (t (c012InvPair x))
       let t12inv := fun x ↦ c012Pair (tinv (c012InvPair x))
       let t02 := fun x ↦ s12Pair (t (s12Pair x))
       (∀ c : Bool × Bool,
         tinv (t12 (t (t12inv (c, (true, true))))) = t02 (c, (true, true)))) →
      ∀ x : Bool × Bool, f x = x := by
  decide

private lemma tauFromPerm_eq_one_of_gersten_r2 :
    ∀ p : Equiv.Perm (Bool × Bool),
      (let t := tauFromPerm p
       let t12 := actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2) * t *
         (actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2))⁻¹
       let t02 := actBool4Perm (Equiv.swap 1 2 * Equiv.swap 3 4) * t *
         (actBool4Perm (Equiv.swap 1 2 * Equiv.swap 3 4))⁻¹
       (∀ c : Bool × Bool,
         (⁅t⁻¹, t12⁆ : Equiv.Perm (Fin 4 → Bool)) (splitBool4 (c, (true, true))) =
           t02 (splitBool4 (c, (true, true))))) →
      p = 1 := by
  intro p hp
  have hp_mk : (p : Bool × Bool → Bool × Bool) =
      mkBool2Fn (p (false, false)).1 (p (false, false)).2
        (p (false, true)).1 (p (false, true)).2
        (p (true, false)).1 (p (true, false)).2
        (p (true, true)).1 (p (true, true)).2 := by
    funext x; rcases x with ⟨_ | _, _ | _⟩ <;> rfl
  have hinv_fn : invBool2 p = p⁻¹ := funext fun y ↦ by
    have hy : p (p⁻¹ y) = y := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rcases hx : p⁻¹ y with ⟨_ | _, _ | _⟩ <;> rw [hx] at hy
    · have h1 : p (true, true) ≠ y := fun h ↦ by have := p.injective (h.trans hy.symm); simp at this
      have h2 : p (true, false) ≠ y := fun h ↦ by
        have := p.injective (h.trans hy.symm); simp at this
      have h3 : p (false, true) ≠ y := fun h ↦ by
        have := p.injective (h.trans hy.symm); simp at this
      simp [invBool2, h1, h2, h3]
    · have h1 : p (true, true) ≠ y := fun h ↦ by have := p.injective (h.trans hy.symm); simp at this
      have h2 : p (true, false) ≠ y := fun h ↦ by
        have := p.injective (h.trans hy.symm); simp at this
      simp [invBool2, h1, h2, hy]
    · have h1 : p (true, true) ≠ y := fun h ↦ by have := p.injective (h.trans hy.symm); simp at this
      simp [invBool2, h1, hy]
    · simp [invBool2, hy]
  have hleft : ∀ x : Bool × Bool, invBool2 p (p x) = x := fun x ↦ by
    rw [hinv_fn, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have ht_split : ∀ x, tauFromPerm p (splitBool4 x) = splitBool4 (tauPair p x) := fun ⟨c, d⟩ ↦ by
    have h := unsplitBool4_splitBool4 (c, d)
    change splitBool4 ((p.prodCongr (Equiv.refl _)) (unsplitBool4 (splitBool4 (c, d)))) =
      splitBool4 (p c, d)
    rw [h]; rfl
  have htinv_split : ∀ x, (tauFromPerm p)⁻¹ (splitBool4 x) = splitBool4 (tauPair (invBool2 p) x) :=
    fun ⟨c, d⟩ ↦ by
      rw [hinv_fn]
      have h := unsplitBool4_splitBool4 (c, d)
      change splitBool4 ((p⁻¹.prodCongr (Equiv.refl _)) (unsplitBool4 (splitBool4 (c, d)))) =
        splitBool4 (p⁻¹ c, d)
      rw [h]; rfl
  have hc012_split : ∀ x,
      actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2) (splitBool4 x) = splitBool4 (c012Pair x) :=
    fun x ↦ by rw [← unsplit_act_c012 x, splitBool4_unsplitBool4]; rfl
  have hc012inv_split : ∀ x,
      (actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2))⁻¹ (splitBool4 x) =
        splitBool4 (c012InvPair x) :=
    fun x ↦ by rw [← unsplit_act_c012_inv x, splitBool4_unsplitBool4]; rfl
  have hs12_split : ∀ x,
      actBool4Perm (Equiv.swap 1 2 * Equiv.swap 3 4) (splitBool4 x) = splitBool4 (s12Pair x) :=
    fun x ↦ by rw [← unsplit_act_s12 x, splitBool4_unsplitBool4]; rfl
  have hs12inv_split : ∀ x,
      (actBool4Perm (Equiv.swap 1 2 * Equiv.swap 3 4))⁻¹ (splitBool4 x) =
        splitBool4 (s12Pair x) :=
    fun x ↦ by rw [← unsplit_act_s12_inv x, splitBool4_unsplitBool4]; rfl
  have hrel : ∀ c : Bool × Bool,
      tauPair (invBool2 p)
        (c012Pair (tauPair p (c012InvPair
          (tauPair p (c012Pair (tauPair (invBool2 p) (c012InvPair (c, (true, true))))))))) =
        s12Pair (tauPair p (s12Pair (c, (true, true)))) := fun c ↦ by
    have hc := hp c
    have hinv12 :
        (actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2) * tauFromPerm p *
            (actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2))⁻¹)⁻¹ =
          actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2) * (tauFromPerm p)⁻¹ *
            (actBool4Perm (Equiv.swap 0 1 * Equiv.swap 1 2))⁻¹ := by
      group
    simp only [commutatorElement_def, inv_inv] at hc
    rw [hinv12] at hc
    simp only [Equiv.Perm.mul_apply, hc012inv_split, htinv_split, hc012_split, ht_split,
      hs12inv_split, hs12_split] at hc
    have hc' := congrArg unsplitBool4 hc
    rwa [unsplitBool4_splitBool4, unsplitBool4_splitBool4] at hc'
  have hid := pair_eq_id_of_gersten_r2
    (p (false, false)).1 (p (false, false)).2
    (p (false, true)).1 (p (false, true)).2
    (p (true, false)).1 (p (true, false)).2
    (p (true, true)).1 (p (true, true)).2
    (hp_mk ▸ hleft) (hp_mk ▸ hrel)
  rw [← hp_mk] at hid
  exact Equiv.ext hid

/-- Multiplicative action of $D_n'$ on `Fin m` induced by $\psi : \mathrm{SAut}(F_n) \to A_m$. -/
@[expose, instance_reducible] noncomputable def evenSignedPermAction {n m : ℕ}
    (ψ : FreeGroup.specialAut n →* alternatingGroup (Fin m)) :
    MulAction (FreeGroup.evenSignedPermSubgroup n) (Fin m) :=
  MulAction.compHom (Fin m)
    ((alternatingGroup (Fin m)).subtype.comp
      (ψ.comp (FreeGroup.evenSignedPermSubgroup n).subtype))

/-- Elimination of regular $E_5$-orbits: if $\psi : \mathrm{SAut}(F_5) \to A_{17}$ induces a
$16$-element $D_5'$-orbit on `Fin 17` with trivial $E_5$-stabilizer, then $\psi = 1$. -/
theorem eq_one_of_orbit_card_sixteen_specialAut_five
    (ψ : FreeGroup.specialAut 5 →* alternatingGroup (Fin 17))
    (x₀ : Fin 17)
    (hcard :
      let _ := evenSignedPermAction ψ
      Nat.card (MulAction.orbit (FreeGroup.evenSignedPermSubgroup 5) x₀) = 16)
    (hreg :
      let _ := evenSignedPermAction ψ
      (MulAction.stabilizer (FreeGroup.evenSignedPermSubgroup 5) x₀).subgroupOf
        ((FreeGroup.evenSignSubgroup 5).subgroupOf (FreeGroup.evenSignedPermSubgroup 5)) = ⊥) :
    ψ = 1 := by
  classical
  let D := FreeGroup.evenSignedPermSubgroup 5
  let _ : MulAction (FreeGroup.evenSignedPermSubgroup 5) (Fin 17) := evenSignedPermAction ψ
  let α : D →* Equiv.Perm (Fin 17) :=
    (alternatingGroup (Fin 17)).subtype.comp (ψ.comp D.subtype)
  obtain ⟨y₀, hy₀_mem, hy₀_fix⟩ := exists_alt_fixed_point_of_regular_evenSign_orbit hcard hreg
  have horb_eq : MulAction.orbit D y₀ = MulAction.orbit D x₀ :=
    MulAction.orbit_eq_iff.mpr hy₀_mem
  have hreg_y₀ : (MulAction.stabilizer D y₀).subgroupOf EvenSignFive = ⊥ := by
    rw [eq_bot_iff]
    intro e he
    obtain ⟨g₀, hg₀⟩ := hy₀_mem
    dsimp only at hg₀
    obtain ⟨b, rfl⟩ := evenSignFiveEquiv.surjective e
    have hy₀_e : ∃ e₀ : EvenSignFive, y₀ = e₀.1 • x₀ := by
      let c : D := (altToEvenSignedPerm 5 (evenSignedPermProj 5 g₀))⁻¹ * g₀
      have hcE : c.1 ∈ FreeGroup.evenSignSubgroup 5 := by
        rw [← evenSignedPermProj_eq_one_iff, map_mul, map_inv,
          evenSignedPermProj_altToEvenSignedPerm, inv_mul_cancel]
      refine ⟨⟨c, hcE⟩, ?_⟩
      have h1 : g₀ = altToEvenSignedPerm 5 (evenSignedPermProj 5 g₀) * c := by simp [c]
      have hy1 : (altToEvenSignedPerm 5 (evenSignedPermProj 5 g₀))⁻¹ • y₀ = y₀ := by
        rw [← map_inv]; exact hy₀_fix _
      calc y₀ = (altToEvenSignedPerm 5 (evenSignedPermProj 5 g₀))⁻¹ • y₀ := hy1.symm
        _ = (altToEvenSignedPerm 5 (evenSignedPermProj 5 g₀))⁻¹ • (g₀ • x₀) := by rw [hg₀]
        _ = (altToEvenSignedPerm 5 (evenSignedPermProj 5 g₀))⁻¹ •
              ((altToEvenSignedPerm 5 (evenSignedPermProj 5 g₀) * c) • x₀) := by rw [← h1]
        _ = c • x₀ := by rw [mul_smul, inv_smul_smul]
    obtain ⟨e₀, rfl⟩ := hy₀_e
    change (mkEvenSign5 b).1 • (e₀.1 • x₀) = e₀.1 • x₀ at he
    rw [← mul_smul, (evenSignSubgroup_comm (mkEvenSign5 b).2 e₀.2).eq, mul_smul] at he
    have hstab : (mkEvenSign5 b).1 • x₀ = x₀ :=
      (MulAction.bijective e₀.1).1 he
    have hmem : mkEvenSign5 b ∈ (MulAction.stabilizer D x₀).subgroupOf EvenSignFive := hstab
    rwa [hreg] at hmem
  let O_fin : Finset (Fin 17) := Finset.univ.filter (· ∈ MulAction.orbit D y₀)
  have hO_card : O_fin.card = 16 := by
    have hc : Nat.card O_fin = 16 := by
      rw [← hcard, ← horb_eq]
      exact Nat.card_congr
        { toFun := fun z ↦ ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
          invFun := fun z ↦ ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  have hOc_card : O_finᶜ.card = 1 := by
    have hadd := Finset.card_add_card_compl O_fin
    rw [hO_card, Fintype.card_fin] at hadd
    omega
  obtain ⟨x_star, hx_star_set⟩ := Finset.card_eq_one.mp hOc_card
  have hx_star_not_mem : x_star ∉ MulAction.orbit D y₀ := by
    have hm : x_star ∈ O_finᶜ := hx_star_set ▸ Finset.mem_singleton_self x_star
    simpa [O_fin] using hm
  have hmem_orbit_iff : ∀ z : Fin 17, z ∈ MulAction.orbit D y₀ ↔ z ≠ x_star := by
    intro z
    have hm : z ∈ O_finᶜ ↔ z = x_star := by rw [hx_star_set]; simp
    simpa [O_fin] using hm.not
  have hD_fix_star : ∀ g : D, α g x_star = x_star := by
    intro g
    by_contra hne
    have hmem := (hmem_orbit_iff (α g x_star)).mpr hne
    have hmem' : x_star ∈ MulAction.orbit D y₀ := by
      obtain ⟨h, hh⟩ := hmem
      dsimp only at hh
      refine ⟨g⁻¹ * h, ?_⟩
      dsimp only
      rw [mul_smul, hh]
      exact inv_smul_smul g x_star
    exact hx_star_not_mem hmem'
  let φ : (Fin 4 → Bool) → Fin 17 := fun b ↦ (mkEvenSign5 b).1 • y₀
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ h
    change (mkEvenSign5 b₁).1 • y₀ = (mkEvenSign5 b₂).1 • y₀ at h
    have hstab : ((mkEvenSign5 b₂)⁻¹ * mkEvenSign5 b₁).1 • y₀ = y₀ := by
      rw [Subgroup.coe_mul, mul_smul, h, Subgroup.coe_inv, inv_smul_smul]
    have hmem : (mkEvenSign5 b₂)⁻¹ * mkEvenSign5 b₁ ∈
        (MulAction.stabilizer D y₀).subgroupOf EvenSignFive := hstab
    rw [hreg_y₀, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact evenSignFiveEquiv.injective hmem.symm
  have hφ_ne_star : ∀ b : Fin 4 → Bool, φ b ≠ x_star :=
    fun b ↦ (hmem_orbit_iff (φ b)).mp ⟨(mkEvenSign5 b).1, rfl⟩
  let optMap : Option (Fin 4 → Bool) → Fin 17
    | none => x_star
    | some b => φ b
  have hopt_inj : Function.Injective optMap := by
    rintro (_ | b₁) (_ | b₂) h
    · rfl
    · exact absurd h.symm (hφ_ne_star b₂)
    · exact absurd h (hφ_ne_star b₁)
    · exact congrArg some (hφ_inj h)
  have hopt_bij : Function.Bijective optMap := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hopt_inj, ?_⟩
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin]
    norm_num
  let optEquiv : Option (Fin 4 → Bool) ≃ Fin 17 := Equiv.ofBijective optMap hopt_bij
  have hφ_mul : ∀ b₁ b₂ : Fin 4 → Bool,
      α (mkEvenSign5 b₁).1 (φ b₂) = φ (mulBool4 b₁ b₂) := by
    intro b₁ b₂
    change (mkEvenSign5 b₁).1 • ((mkEvenSign5 b₂).1 • y₀) = (mkEvenSign5 (mulBool4 b₁ b₂)).1 • y₀
    rw [← mul_smul, ← Subgroup.coe_mul, ← mkEvenSign5_mul]
  have hφ_alt : ∀ (σ : alternatingGroup (Fin 5)) (b : Fin 4 → Bool),
      α (altToEvenSignedPerm 5 σ) (φ b) = φ (actBool4 σ.1 b) := by
    intro σ b
    change altToEvenSignedPerm 5 σ • ((mkEvenSign5 b).1 • y₀) =
      (mkEvenSign5 (actBool4 σ.1 b)).1 • y₀
    have hc := congrArg Subtype.val (mkEvenSign5_conj_alt σ b)
    change altToEvenSignedPerm 5 σ * (mkEvenSign5 b).1 * (altToEvenSignedPerm 5 σ)⁻¹ =
      (mkEvenSign5 (actBool4 σ.1 b)).1 at hc
    have hconj : altToEvenSignedPerm 5 σ * (mkEvenSign5 b).1 =
        (mkEvenSign5 (actBool4 σ.1 b)).1 * altToEvenSignedPerm 5 σ := by
      rw [← hc, inv_mul_cancel_right]
    rw [← mul_smul, hconj, mul_smul, hy₀_fix σ]
  let τ : Equiv.Perm (Fin 17) := (ψ (rhoZeroOne (by omega))).1
  have hτ_star : τ x_star = x_star := by
    let b₂₃ : Fin 4 → Bool := ![true, true, false, false]
    have hb₂₃_fix : (mkEvenSign5 b₂₃).1 ∈ fixFirstTwoSubgroup 5 (by omega) := by
      rw [mem_fixFirstTwoSubgroup_signedPermAut_iff (by omega) (rfl :
        (mkEvenSign5 b₂₃).1.1.1 = FreeGroup.signedPermAut (Equiv.refl (Fin 5)) (extSign b₂₃))]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hcomm := congrArg Subtype.val
      (commute_map_rhoZeroOne_of_mem_fixFirstTwo (by omega) ψ hb₂₃_fix)
    have hfix_τ : α (mkEvenSign5 b₂₃).1 (τ x_star) = τ x_star := by
      have h := DFunLike.congr_fun hcomm.symm x_star
      change α (mkEvenSign5 b₂₃).1 (τ x_star) = τ (α (mkEvenSign5 b₂₃).1 x_star) at h
      rwa [hD_fix_star] at h
    rcases optEquiv.surjective (τ x_star) with ⟨_ | b, hb⟩
    · exact hb.symm
    · exfalso
      change φ b = τ x_star at hb
      rw [← hb, hφ_mul] at hfix_τ
      have hbe := congrFun (hφ_inj hfix_τ) 2
      dsimp only [mulBool4, b₂₃] at hbe
      cases hb2 : b 2 <;> simp [hb2] at hbe
  have hτ_orb : ∀ b : Fin 4 → Bool, ∃ b' : Fin 4 → Bool, τ (φ b) = φ b' := fun b ↦ by
    rcases optEquiv.surjective (τ (φ b)) with ⟨_ | b', hb'⟩
    · exfalso
      exact hφ_ne_star b (τ.injective (hb'.symm.trans hτ_star.symm))
    · exact ⟨b', hb'.symm⟩
  let τBFun : (Fin 4 → Bool) → (Fin 4 → Bool) := fun b ↦ (hτ_orb b).choose
  have hτBFun_spec : ∀ b : Fin 4 → Bool, τ (φ b) = φ (τBFun b) :=
    fun b ↦ (hτ_orb b).choose_spec
  have hτBFun_inj : Function.Injective τBFun := fun b₁ b₂ h ↦
    hφ_inj (τ.injective (by rw [hτBFun_spec, hτBFun_spec, h]))
  let τB : Equiv.Perm (Fin 4 → Bool) :=
    Equiv.ofBijective τBFun (Finite.injective_iff_bijective.mp hτBFun_inj)
  have hτB_spec : ∀ b : Fin 4 → Bool, τ (φ b) = φ (τB b) := hτBFun_spec
  have hτB_comm_lastTwo : ∀ (d : Bool × Bool) (b : Fin 4 → Bool),
      τB (mulBool4 ![true, true, d.1, d.2] b) = mulBool4 ![true, true, d.1, d.2] (τB b) := by
    intro d b
    let bd : Fin 4 → Bool := ![true, true, d.1, d.2]
    have hbd_fix : (mkEvenSign5 bd).1 ∈ fixFirstTwoSubgroup 5 (by omega) := by
      rw [mem_fixFirstTwoSubgroup_signedPermAut_iff (by omega) (rfl :
        (mkEvenSign5 bd).1.1.1 = FreeGroup.signedPermAut (Equiv.refl (Fin 5)) (extSign bd))]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have hcomm := DFunLike.congr_fun
      (congrArg Subtype.val (commute_map_rhoZeroOne_of_mem_fixFirstTwo (by omega) ψ hbd_fix))
      (φ b)
    change τ (α (mkEvenSign5 bd).1 (φ b)) = α (mkEvenSign5 bd).1 (τ (φ b)) at hcomm
    rw [hφ_mul, hτB_spec, hτB_spec, hφ_mul] at hcomm
    exact hφ_inj hcomm
  have hτB_comm_234 : ∀ b : Fin 4 → Bool,
      τB (actBool4 perm234 b) = actBool4 perm234 (τB b) := by
    intro b
    let c₂₃₄ : alternatingGroup (Fin 5) :=
      ⟨perm234, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hc_fix : altToEvenSignedPerm 5 c₂₃₄ ∈ fixFirstTwoSubgroup 5 (by omega) := by
      rw [mem_fixFirstTwoSubgroup_signedPermAut_iff (by omega)
        (rfl : (altToEvenSignedPerm 5 c₂₃₄).1.1 =
          FreeGroup.signedPermAut c₂₃₄.1 (fun _ ↦ true))]
      change perm234 0 = 0 ∧ true = true ∧ perm234 1 = 1 ∧ true = true
      exact ⟨by decide, rfl, by decide, rfl⟩
    have hcomm := DFunLike.congr_fun
      (congrArg Subtype.val (commute_map_rhoZeroOne_of_mem_fixFirstTwo (by omega) ψ hc_fix))
      (φ b)
    change τ (α (altToEvenSignedPerm 5 c₂₃₄) (φ b)) =
      α (altToEvenSignedPerm 5 c₂₃₄) (τ (φ b)) at hcomm
    rw [hφ_alt, hτB_spec, hτB_spec, hφ_alt] at hcomm
    exact hφ_inj hcomm
  have hp_snd : ∀ c : Bool × Bool,
      (unsplitBool4 (τB (splitBool4 (c, (true, true))))).2 = (true, true) := by
    intro c
    let y := unsplitBool4 (τB (splitBool4 (c, (true, true))))
    have hy : splitBool4 y = τB (splitBool4 (c, (true, true))) :=
      splitBool4_unsplitBool4 _
    rw [← actBool4_perm234_fix_iff, hy, ← hτB_comm_234,
      (actBool4_perm234_fix_iff (c, (true, true))).mpr rfl]
  let pFun : Bool × Bool → Bool × Bool :=
    fun c ↦ (unsplitBool4 (τB (splitBool4 (c, (true, true))))).1
  have hp_eq : ∀ c : Bool × Bool,
      τB (splitBool4 (c, (true, true))) = splitBool4 (pFun c, (true, true)) := fun c ↦ by
    have h := (splitBool4_unsplitBool4 (τB (splitBool4 (c, (true, true))))).symm
    have hpair : unsplitBool4 (τB (splitBool4 (c, (true, true)))) = (pFun c, (true, true)) :=
      Prod.ext rfl (hp_snd c)
    rwa [hpair] at h
  have hpFun_inj : Function.Injective pFun := fun c₁ c₂ h ↦ by
    have h1 : splitBool4 (c₁, (true, true)) = splitBool4 (c₂, (true, true)) :=
      τB.injective (by rw [hp_eq, hp_eq, h])
    have h2 := congrArg unsplitBool4 h1
    rw [unsplitBool4_splitBool4, unsplitBool4_splitBool4] at h2
    exact congrArg Prod.fst h2
  let p : Equiv.Perm (Bool × Bool) :=
    Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hpFun_inj)
  have hτB_eq : τB = tauFromPerm p :=
    Equiv.ext fun b ↦ by
      obtain ⟨⟨c, d⟩, rfl⟩ := splitBool4Equiv.surjective b
      simp only [tauFromPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.prodCongr_apply, Equiv.coe_refl]
      change τB (splitBool4 (c, d)) = splitBool4 (pFun c, d)
      rw [← mulBool4_lastTwo_splitBool4 c d, hτB_comm_lastTwo, hp_eq,
        mulBool4_lastTwo_splitBool4]
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h12 : (1 : Fin 5) ≠ 2 := by decide
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have hrho01 : rhoZeroOne (by omega : 2 ≤ 5) = FreeGroup.rhoTransvection h01 :=
    rhoZeroOne_def (by omega)
  let c₀₁₂ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let s₁₂ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hconj_rho : ∀ (σ : alternatingGroup (Fin 5)),
      (altToEvenSignedPerm 5 σ).1 * FreeGroup.rhoTransvection h01 *
        ((altToEvenSignedPerm 5 σ).1)⁻¹ = FreeGroup.rhoTransvection (σ.1.injective.ne h01) :=
    fun σ ↦ Subtype.ext (FreeGroup.permSubgroupHom_conj_rhoTransvection σ.1 h01)
  have hρ12_eq : FreeGroup.rhoTransvection h12 =
      (altToEvenSignedPerm 5 c₀₁₂).1 * rhoZeroOne (by omega) *
        ((altToEvenSignedPerm 5 c₀₁₂).1)⁻¹ := by
    rw [hrho01, hconj_rho c₀₁₂]; congr 1
  have hρ02_eq : FreeGroup.rhoTransvection h02 =
      (altToEvenSignedPerm 5 s₁₂).1 * rhoZeroOne (by omega) *
        ((altToEvenSignedPerm 5 s₁₂).1)⁻¹ := by
    rw [hrho01, hconj_rho s₁₂]; congr 1
  have hτ_inv_spec : ∀ b : Fin 4 → Bool, τ⁻¹ (φ b) = φ (τB⁻¹ b) := fun b ↦
    τ.injective (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hτB_spec,
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
  have halt_inv_spec : ∀ (σ : alternatingGroup (Fin 5)) (b : Fin 4 → Bool),
      (α (altToEvenSignedPerm 5 σ))⁻¹ (φ b) = φ ((actBool4Perm σ.1)⁻¹ b) := fun σ b ↦ by
    rw [← map_inv, ← map_inv, hφ_alt]; rfl
  have hconj_spec : ∀ (σ : alternatingGroup (Fin 5)) (b : Fin 4 → Bool),
      (α (altToEvenSignedPerm 5 σ) * τ * (α (altToEvenSignedPerm 5 σ))⁻¹) (φ b) =
        φ ((actBool4Perm σ.1 * τB * (actBool4Perm σ.1)⁻¹) b) := fun σ b ↦ by
    simp only [Equiv.Perm.mul_apply, halt_inv_spec, hτB_spec, hφ_alt]; rfl
  have hconj_inv_spec : ∀ (σ : alternatingGroup (Fin 5)) (b : Fin 4 → Bool),
      (α (altToEvenSignedPerm 5 σ) * τ * (α (altToEvenSignedPerm 5 σ))⁻¹)⁻¹ (φ b) =
        φ ((actBool4Perm σ.1 * τB * (actBool4Perm σ.1)⁻¹)⁻¹ b) := fun σ b ↦ by
    let u := α (altToEvenSignedPerm 5 σ) * τ * (α (altToEvenSignedPerm 5 σ))⁻¹
    let v := actBool4Perm σ.1 * τB * (actBool4Perm σ.1)⁻¹
    refine u.injective ?_
    change (u * u⁻¹) (φ b) = u (φ (v⁻¹ b))
    rw [mul_inv_cancel, Equiv.Perm.one_apply, hconj_spec]
    exact congrArg φ (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
  have hr2 := congrArg (fun g ↦ (ψ g).1) (FreeGroup.transvection_r2_rho h01 h12 h02)
  rw [← hrho01] at hr2
  simp only [commutatorElement_def, inv_inv, map_mul, map_inv, Subgroup.coe_mul,
    Subgroup.coe_inv] at hr2
  have hρ12_perm : (ψ (FreeGroup.rhoTransvection h12)).1 =
      α (altToEvenSignedPerm 5 c₀₁₂) * τ * (α (altToEvenSignedPerm 5 c₀₁₂))⁻¹ := by
    rw [hρ12_eq, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    rfl
  have hρ02_perm : (ψ (FreeGroup.rhoTransvection h02)).1 =
      α (altToEvenSignedPerm 5 s₁₂) * τ * (α (altToEvenSignedPerm 5 s₁₂))⁻¹ := by
    rw [hρ02_eq, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    rfl
  have hp1 : p = 1 := tauFromPerm_eq_one_of_gersten_r2 p fun c ↦ by
    let b := splitBool4 (c, (true, true))
    have heval := DFunLike.congr_fun hr2 (φ b)
    rw [hρ12_perm, hρ02_perm] at heval
    change (τ⁻¹ * (α (altToEvenSignedPerm 5 c₀₁₂) * τ * (α (altToEvenSignedPerm 5 c₀₁₂))⁻¹) * τ *
        (α (altToEvenSignedPerm 5 c₀₁₂) * τ * (α (altToEvenSignedPerm 5 c₀₁₂))⁻¹)⁻¹) (φ b) =
      (α (altToEvenSignedPerm 5 s₁₂) * τ * (α (altToEvenSignedPerm 5 s₁₂))⁻¹) (φ b) at heval
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hconj_inv_spec, hτB_spec, hconj_spec, hτ_inv_spec, hconj_spec, hτB_eq] at heval
    simpa [commutatorElement_def, Equiv.Perm.mul_apply] using hφ_inj heval
  have hτB1 : τB = 1 := by
    rw [hτB_eq, hp1]
    refine Equiv.ext fun b ↦ ?_
    change splitBool4Equiv ((Equiv.refl _).prodCongr (Equiv.refl _) (splitBool4Equiv.symm b)) = b
    simp
  have hτ1 : ψ (rhoZeroOne (by omega)) = 1 := Subtype.ext (Equiv.ext fun x ↦ by
    change τ x = x
    rcases optEquiv.surjective x with ⟨_ | b, rfl⟩
    · exact hτ_star
    · change τ (φ b) = φ b; rw [hτB_spec, hτB1, Equiv.Perm.one_apply])
  rw [hrho01] at hτ1
  exact eq_one_of_rho_eq_one_pair (by omega : 3 ≤ 5) ψ h01 hτ1

end Papers.arxiv_2108_13152
