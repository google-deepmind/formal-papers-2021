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

public import Papers.arxiv_2106_14217.Symmetric

/-!
# Non-vacuity witnesses

The custom predicates and the joint hypotheses of the headline theorems are satisfiable by
non-degenerate examples:

- `isCographWitness_nonvacuous`: `S₆` has a Theorem 3.1 witness, so both sides of `thm_3_1` and
  `cor_3_3` occur (`S₆` is not a power-cograph group, `D₁₂` is: `isPCG_D12`).
- `isEPPO_nonvacuous`: the dihedral group of order `8` is EPPO and non-cyclic.
- `hasGKEdge_nonvacuous`: `C₁₂` has an edge in its Gruenberg–Kegel graph.
- `thm_4_1_hyps`: in a finite cyclic group, distinct maximal cyclic subgroups intersect trivially
  (there is only one); for `C₆` the conclusion of `thm_4_1` is a power-cograph group.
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
theorem hasGKEdge_nonvacuous : HasGKEdge (Multiplicative (ZMod 12)) :=
  hasGKEdge_iff.mpr ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, hasGKEdge_C12_D12.1⟩

/-- In a finite cyclic group, every maximal cyclic subgroup is `⊤`. -/
theorem eq_top_of_isMaximalCyclicSubgroup {G : Type*} [Group G] [IsCyclic G] {M : Subgroup G}
    (hM : Group.IsMaximalCyclicSubgroup M) : M = ⊤ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have htop : zpowers g = ⊤ := eq_top_iff' _ |>.mpr hg
  rw [← htop]
  exact (Group.isMaximalCyclicSubgroup_def.mp hM).2 _ (isCyclic_zpowers g) (htop ▸ le_top)

/-- **Non-vacuity of `thm_4_1`.** In `C₆` the hypothesis of Theorem 4.1 holds, and its maximal
cyclic subgroup has order `6 = 2 · 3`, so `C₆` is a power-cograph group. -/
theorem thm_4_1_hyps :
    (∀ M M' : Subgroup (Multiplicative (ZMod 6)), Group.IsMaximalCyclicSubgroup M →
      Group.IsMaximalCyclicSubgroup M' → M ≠ M' → M ⊓ M' = ⊥) ∧
      IsPCG (Multiplicative (ZMod 6)) := by
  refine ⟨fun M M' hM hM' hne ↦ absurd ((eq_top_of_isMaximalCyclicSubgroup hM).trans
    (eq_top_of_isMaximalCyclicSubgroup hM').symm) hne, remark_2_2.2.1⟩

end Papers.arxiv_2106_14217
