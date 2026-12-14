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

public import PaperLib.GroupTheory.PowerGraph.CographSimple
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Power-cograph groups: definitions and basic facts

Cameron–Manna–Mehatari, *On finite groups whose power graph is a cograph*, Section 1
(`main.tex:72–135`).

The power graph `Group.powerGraph G` joins distinct elements `x, y` when one is a power of the
other, and a graph is a *cograph* (`SimpleGraph.IsCograph`) if it has no induced path on four
vertices. Both are the canonical `PaperLib` carriers. A group is a *power-cograph group*
(`IsPCG`) if its power graph is a cograph, and an *EPPO group* (`IsEPPO`) if every non-identity
element has prime power order.

## Main declarations

- `IsPCG`, `IsEPPO`.
- `IsPCG.subgroup`, `IsPCG.of_injective`: the class of power-cograph groups is subgroup-closed
  (`main.tex:131–132`).
- `mem_zpowers_of_orderOf_dvd`: in a cyclic subgroup, `x` is a power of `y` as soon as
  `o(x) ∣ o(y)`.
-/

public section

open Subgroup

namespace Papers.arxiv_2106_14217

variable {G : Type*} [Group G]

variable (G) in
/-- `G` is a *power-cograph group* (PCG-group): its power graph is a cograph. -/
def IsPCG : Prop := (Group.powerGraph G).IsCograph

variable (G) in
/-- `G` is an *EPPO group*: every non-identity element has prime power order. -/
def IsEPPO : Prop := ∀ g : G, g ≠ 1 → IsPrimePow (orderOf g)

theorem isPCG_iff : IsPCG G ↔ (Group.powerGraph G).IsCograph := Iff.rfl

theorem isEPPO_iff : IsEPPO G ↔ ∀ g : G, g ≠ 1 → IsPrimePow (orderOf g) := Iff.rfl

/-- The class of power-cograph groups is subgroup-closed. -/
theorem IsPCG.subgroup (h : IsPCG G) (H : Subgroup G) : IsPCG H :=
  Subgroup.isCograph_powerGraph H h

/-- A group embedding into a power-cograph group is a power-cograph group. -/
theorem IsPCG.of_injective {K : Type*} [Group K] (f : K →* G) (hf : Function.Injective f)
    (h : IsPCG G) : IsPCG K :=
  (MulEquiv.isCograph_powerGraph_iff (MonoidHom.ofInjective hf)).mpr (h.subgroup f.range)

/-- In a cyclic subgroup `⟨c⟩` of a finite group, `x ∈ ⟨y⟩` as soon as `o(x) ∣ o(y)`. -/
theorem mem_zpowers_of_orderOf_dvd [Finite G] {c x y : G} (hx : x ∈ zpowers c)
    (hy : y ∈ zpowers c) (h : orderOf x ∣ orderOf y) : x ∈ zpowers y := by
  have : IsCyclic (zpowers c) := Subgroup.isCyclic_zpowers c
  have hXY : (⟨x, hx⟩ : zpowers c) ∈ zpowers (⟨y, hy⟩ : zpowers c) := by
    rw [Group.mem_zpowers_iff_orderOf_dvd_of_isCyclic, Subgroup.orderOf_mk,
      Subgroup.orderOf_mk]
    exact h
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hXY
  exact mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

theorem zpowers_le_of_mem {x y : G} (h : x ∈ zpowers y) : zpowers x ≤ zpowers y :=
  (zpowers_le (H := zpowers y)).mpr h

/-- In a cyclic group `⟨c⟩` of prime power order, any two elements are comparable for the power
relation. -/
theorem mem_zpowers_or_of_isPrimePow [Finite G] {c x y : G} (hc : IsPrimePow (orderOf c))
    (hx : x ∈ zpowers c) (hy : y ∈ zpowers c) : x ∈ zpowers y ∨ y ∈ zpowers x := by
  obtain ⟨p, k, hp, -, hpk⟩ := (isPrimePow_nat_iff _).mp hc
  have hx' : orderOf x ∣ p ^ k := by rw [hpk]; exact orderOf_dvd_of_mem_zpowers hx
  have hy' : orderOf y ∣ p ^ k := by rw [hpk]; exact orderOf_dvd_of_mem_zpowers hy
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hx'
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hy'
  rcases le_total i j with hij | hji
  · exact Or.inl (mem_zpowers_of_orderOf_dvd hx hy (by rw [hi, hj]; exact Nat.pow_dvd_pow p hij))
  · exact Or.inr (mem_zpowers_of_orderOf_dvd hy hx (by rw [hi, hj]; exact Nat.pow_dvd_pow p hji))

end Papers.arxiv_2106_14217
