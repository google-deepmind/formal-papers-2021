module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Minimal
public import Papers.arxiv_2106_14217.EPPO
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Papers.arxiv_2106_14217.Symmetric
import Papers.arxiv_2106_14217.Examples
public import Papers.arxiv_2106_14217.Products
public import Papers.arxiv_2106_14217.PSL2
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Non-vacuity witnesses

The custom predicates and the joint hypotheses of the headline theorems are satisfiable by
non-degenerate examples:

- `isCographWitness_nonvacuous`: `S₆` has a Theorem 3.1 witness, so both sides of `thm_3_1` and
  `cor_3_3` occur (`S₆` is not a power-cograph group, `D₁₂` is: `isPCG_D12`).
- `isEPPO_nonvacuous`: the dihedral group of order `8` is EPPO and non-cyclic.
- `hasGKEdge_nonvacuous`: `C₁₂` has an edge in its Gruenberg–Kegel graph.
- `thm_4_1_hyps`: in `D₆` (`DihedralGroup 3`), there are distinct maximal cyclic subgroups
  (`⟨r 1⟩` of order `3` and `⟨sr 0⟩` of order `2`), any two distinct maximal cyclic subgroups
  intersect trivially, and `D₆` is a power-cograph group.
-/

public section

open Subgroup

namespace Papers.arxiv_2106_14217

/-- **Non-vacuity of `IsCographWitness`.** -/
theorem isCographWitness_nonvacuous :
    ∃ (g h : Equiv.Perm (Fin 6)) (p q r : ℕ), IsCographWitness g h p q r :=
  ⟨g6, h6, 2, 3, 3, isCographWitness_g6_h6⟩

/-- **Non-vacuity of `IsEPPO`.** The dihedral group of order `8` is EPPO and not cyclic. -/
theorem isEPPO_nonvacuous :
    IsEPPO (DihedralGroup 4) ∧ ¬IsCyclic (DihedralGroup 4) := by
  refine ⟨isEPPO_of_isPrimePow_card ?_, fun h ↦ ?_⟩
  · rw [DihedralGroup.nat_card]
    exact ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · have := (DihedralGroup.isCyclic_iff (n := 4)).mp h
    omega

/-- **Non-vacuity of `HasGKEdge`.** -/
theorem hasGKEdge_nonvacuous : HasGKEdge (Multiplicative (ZMod 12)) := by
  obtain ⟨h12, -⟩ := hasGKEdge_C12_D12
  exact hasGKEdge_iff.mpr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, h12⟩

private theorem not_isCyclic_dihedral3 : ¬IsCyclic (DihedralGroup 3) := by
  intro h
  have := (DihedralGroup.isCyclic_iff (n := 3)).mp h
  omega

private theorem isMaximalCyclicSubgroup_of_prime_order_dihedral3 {x : DihedralGroup 3}
    (hx : (orderOf x).Prime) : Group.IsMaximalCyclicSubgroup (zpowers x) := by
  refine Group.isMaximalCyclicSubgroup_def.mpr ⟨isCyclic_zpowers x, fun C hC hle ↦ ?_⟩
  have hcard3 : Nat.card (DihedralGroup 3) = 6 := by rw [DihedralGroup.nat_card]
  have hdvd : Nat.card C ∣ 6 := by
    rw [← hcard3]; exact Subgroup.card_subgroup_dvd_card C
  have hne : Nat.card C ≠ 6 := by
    intro h6
    have htop : C = ⊤ := Subgroup.eq_top_of_card_eq C (by rw [hcard3]; exact h6)
    rw [htop] at hC
    exact not_isCyclic_dihedral3 (isCyclic_of_surjective _ Subgroup.topEquiv.surjective)
  have hxdvd : orderOf x ∣ Nat.card C := by
    rw [← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hle
  have hle6 : Nat.card C ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hx6 : orderOf x ∣ 6 := by
    rw [← hcard3]; exact orderOf_dvd_natCard x
  have hxeq : Nat.card C = orderOf x := by
    have hCpos : 0 < Nat.card C := Nat.card_pos
    rcases hx.eq_two_or_odd with h2 | hodd
    · rw [h2] at hxdvd ⊢
      have : Nat.card C = 2 ∨ Nat.card C = 4 ∨ Nat.card C = 6 := by omega
      rcases this with h | h | h
      · exact h
      · exfalso; rw [h] at hdvd; revert hdvd; decide
      · exact absurd h hne
    · have hle_x : orderOf x ≤ 6 := Nat.le_of_dvd (by norm_num) hx6
      have hge_x : 2 ≤ orderOf x := hx.two_le
      have h3 : orderOf x = 3 := by
        rcases (show orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4 ∨ orderOf x = 5 ∨
            orderOf x = 6 by omega) with h | h | h | h | h
        · omega
        · exact h
        · exfalso; rw [h] at hx6; revert hx6; decide
        · exfalso; rw [h] at hx6; revert hx6; decide
        · exfalso; rw [h] at hx; revert hx; decide
      rw [h3] at hxdvd ⊢
      have : Nat.card C = 3 ∨ Nat.card C = 6 := by omega
      rcases this with h | h
      · exact h
      · exact absurd h hne
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle
    (by
      change Nat.card C ≤ Nat.card (zpowers x)
      rw [Nat.card_zpowers, hxeq])
    (Set.toFinite _))

/-- **Non-vacuity of `thm_4_1`.** In `D₆` (`DihedralGroup 3`), distinct maximal cyclic subgroups
exist (`⟨r 1⟩` and `⟨sr 0⟩`) and intersect trivially, and `D₆` is a power-cograph group. -/
theorem thm_4_1_hyps :
    (∃ M M' : Subgroup (DihedralGroup 3),
      Group.IsMaximalCyclicSubgroup M ∧ Group.IsMaximalCyclicSubgroup M' ∧ M ≠ M') ∧
    (∀ M M' : Subgroup (DihedralGroup 3), Group.IsMaximalCyclicSubgroup M →
      Group.IsMaximalCyclicSubgroup M' → M ≠ M' → M ⊓ M' = ⊥) ∧
    IsPCG (DihedralGroup 3) := by
  have hr1 : orderOf (DihedralGroup.r 1 : DihedralGroup 3) = 3 :=
    orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩
  have hsr0 : orderOf (DihedralGroup.sr 0 : DihedralGroup 3) = 2 :=
    orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩
  refine ⟨⟨zpowers (DihedralGroup.r 1), zpowers (DihedralGroup.sr 0),
    isMaximalCyclicSubgroup_of_prime_order_dihedral3 (by rw [hr1]; exact Nat.prime_three),
    isMaximalCyclicSubgroup_of_prime_order_dihedral3 (by rw [hsr0]; exact Nat.prime_two), ?_⟩,
    ?_, ?_⟩
  · intro heq
    have hmem : DihedralGroup.r 1 ∈ zpowers (DihedralGroup.sr 0 : DihedralGroup 3) := by
      rw [← heq]; exact mem_zpowers _
    have := orderOf_dvd_of_mem_zpowers hmem
    rw [hr1, hsr0] at this
    omega
  · intro M M' hM hM' hne
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    by_contra hx1
    obtain ⟨hxM, hxM'⟩ := hx
    have hcard3 : Nat.card (DihedralGroup 3) = 6 := by rw [DihedralGroup.nat_card]
    have hxo : 1 < orderOf x := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(orderOf_pos x).ne', mt orderOf_eq_one_iff.mp hx1⟩
    have hdvd6 : orderOf x ∣ 6 := by
      rw [← hcard3]; exact orderOf_dvd_natCard x
    have hne6 : orderOf x ≠ 6 := by
      intro h6
      have htop : zpowers x = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hcard3, Nat.card_zpowers]; exact h6)
      have hcyc := isCyclic_zpowers x
      rw [htop] at hcyc
      exact not_isCyclic_dihedral3 (isCyclic_of_surjective _ Subgroup.topEquiv.surjective)
    have hprime : (orderOf x).Prime := by
      have hle6 : orderOf x ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
      have : orderOf x = 2 ∨ orderOf x = 3 := by
        rcases (show orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4 ∨ orderOf x = 5 by omega) with
          h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; rw [h] at hdvd6; revert hdvd6; decide
        · exfalso; rw [h] at hdvd6; revert hdvd6; decide
      rcases this with h | h <;> rw [h]
      · exact Nat.prime_two
      · exact Nat.prime_three
    have hzx := isMaximalCyclicSubgroup_of_prime_order_dihedral3 hprime
    have hzxM : zpowers x = M :=
      (Group.isMaximalCyclicSubgroup_def.mp hzx).2 M (Group.isMaximalCyclicSubgroup_def.mp hM).1
        (zpowers_le.mpr hxM)
    have hzxM' : zpowers x = M' :=
      (Group.isMaximalCyclicSubgroup_def.mp hzx).2 M' (Group.isMaximalCyclicSubgroup_def.mp hM').1
        (zpowers_le.mpr hxM')
    exact hne (hzxM.symm.trans hzxM')
  · exact dihedral_isPCG_iff.mpr (Or.inr (Or.inl Nat.prime_three.isPrimePow))

/-- **Non-vacuity of `IsFaithfulPrimeSemidirect` and Case 3 of `thm_2_1`.** -/
theorem thm_2_1_case3_nonvacuous :
    ∃ (φ : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3))),
      Function.Injective φ ∧
      IsFaithfulPrimeSemidirect (Multiplicative (ZMod 3) ⋊[φ] Multiplicative (ZMod 2)) 3 2 1 ∧
      IsPCG (Multiplicative (ZMod 2) ×
        (Multiplicative (ZMod 3) ⋊[φ] Multiplicative (ZMod 2))) := by
  let invAut : MulAut (Multiplicative (ZMod 3)) :=
    { toFun := fun x ↦ x⁻¹
      invFun := fun x ↦ x⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y ↦ by rw [mul_inv, mul_comm] }
  let φ : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3)) :=
    { toFun := fun k ↦ if (Multiplicative.toAdd k).val = 0 then 1 else invAut
      map_one' := by simp
      map_mul' := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> ext x <;> fin_cases x <;> decide }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (congrArg (fun e : MulAut (Multiplicative (ZMod 3)) ↦
        Multiplicative.toAdd (e (Multiplicative.ofAdd 1))) hab) (by decide)
    · exact absurd (congrArg (fun e : MulAut (Multiplicative (ZMod 3)) ↦
        Multiplicative.toAdd (e (Multiplicative.ofAdd 1))) hab) (by decide)
    · rfl
  have hsemi : IsFaithfulPrimeSemidirect
      (Multiplicative (ZMod 3) ⋊[φ] Multiplicative (ZMod 2)) 3 2 1 :=
    isFaithfulPrimeSemidirect_iff.mpr ⟨φ, hφ_inj, ⟨MulEquiv.refl _⟩⟩
  have : Finite (Multiplicative (ZMod 3) ⋊[φ] Multiplicative (ZMod 2)) :=
    Finite.of_injective (fun x ↦ (x.left, x.right))
      (fun a b h ↦ SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have : Nontrivial (Multiplicative (ZMod 3) ⋊[φ] Multiplicative (ZMod 2)) :=
    ⟨⟨1, SemidirectProduct.inl (Multiplicative.ofAdd 1),
      fun h ↦ absurd (congrArg SemidirectProduct.left h) (by decide)⟩⟩
  refine ⟨φ, hφ_inj, hsemi, ?_⟩
  refine thm_2_1.mpr (Or.inr (Or.inr ⟨3, 2, 1, Nat.prime_three, Nat.prime_two, le_rfl, by decide,
    Or.inl ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card],
      inferInstance, hsemi⟩⟩))

/-- **Non-vacuity of `IsMinimalNonPCG` (Remark 3.2).** `C₁₂` is a minimal non-power-cograph
group: it is not a power-cograph group, while every proper subgroup has order dividing `12` and
strictly less than `12` (hence in `{1, 2, 3, 4, 6}`), so it is a power-cograph group. -/
theorem isMinimalNonPCG_nonvacuous : IsMinimalNonPCG (Multiplicative (ZMod 12)) := by
  refine isMinimalNonPCG_iff.mpr ⟨not_isPCG_C12, fun H hH ↦ ?_⟩
  have hcard12 : Nat.card (Multiplicative (ZMod 12)) = 12 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hdvd : Nat.card H ∣ 12 := by
    simpa [hcard12] using Subgroup.card_subgroup_dvd_card H
  have hlt : Nat.card H < 12 := by
    have hle := Nat.le_of_dvd (by decide) hdvd
    refine lt_of_le_of_ne hle fun heq ↦ hH.ne ?_
    exact Subgroup.eq_top_of_card_eq H (by rw [hcard12, heq])
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hpp : (Nat.card H).IsPrimePowOrSemiprime := by
    interval_cases h : Nat.card H
    · exact Nat.isPrimePowOrSemiprime_one
    · exact Nat.prime_two.isPrimePow.isPrimePowOrSemiprime
    · exact Nat.prime_three.isPrimePow.isPrimePowOrSemiprime
    · exact (show IsPrimePow 4 from ⟨2, 2, Nat.prime_two.prime, by decide, by decide⟩)
        |>.isPrimePowOrSemiprime
    · exact absurd hdvd (by decide)
    · exact Nat.isPrimePowOrSemiprime_iff.mpr
        (Or.inr (Or.inr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, by decide⟩))
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
  exact isPCG_of_isCyclic_iff.mpr hpp

/-- **Non-vacuity of `psl2_isPCG_iff` and `isPCG_psl3_4`.** Both sides of `psl2_isPCG_iff` occur:
`PSL(2, 4)` and `PSL(3, 4)` are power-cograph groups, whereas `PSL(2, 64)` is not
(since `(64 - 1) / gcd(63, 2) = 63 = 3² · 7`). -/
theorem psl_simple_nonvacuous :
    IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 2)) ∧
    ¬ IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 6)) ∧
    IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) := by
  refine ⟨(psl2_isPCG_iff (p := 2) (k := 2) (by decide) (by decide)).mpr ?_,
    fun h ↦ ?_, isPCG_psl3_4⟩
  · refine ⟨Nat.prime_two, by decide, by decide, ?_, ?_⟩
    · change (3 : ℕ).IsPrimePowOrSemiprime
      exact Nat.prime_three.isPrimePow.isPrimePowOrSemiprime
    · change (5 : ℕ).IsPrimePowOrSemiprime
      exact (by decide : Nat.Prime 5).isPrimePow.isPrimePowOrSemiprime
  · obtain ⟨_, _, _, h63, _⟩ := (psl2_isPCG_iff (p := 2) (k := 6) (by decide) (by decide)).mp h
    have hnot : ¬ (63 : ℕ).IsPrimePowOrSemiprime :=
      (Nat.not_isPrimePowOrSemiprime_iff (by decide)).mpr
        (Or.inr ⟨3, 7, Nat.prime_three, by decide, by decide, by decide⟩)
    exact hnot h63

end Papers.arxiv_2106_14217
