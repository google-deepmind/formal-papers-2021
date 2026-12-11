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
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Symmetric and alternating groups (Theorems 4.2 and 5.1)

Cameron–Manna–Mehatari, *On finite groups whose power graph is a cograph*, Theorem 4.2
(`symm:cograph`, `main.tex:412–426`) and Theorem 5.1 (`alter:cograph`, `main.tex:494–508`).

Points are numbered from `0`, so the paper's symbols `1, …, 7` become `0, …, 6`.

## Main declarations

- `not_isPCG_perm`: **Theorem 4.2, "only if"**: `S_n` is not a power-cograph group for `n ≥ 6`.
- `not_isPCG_alternatingGroup`: **Theorem 5.1, "only if"**: `A_n` is not a power-cograph group for
  `n ≥ 7`, via the `4`-`6` test with the repaired witness `a = (0 1 2 3)(4 5)`,
  `b = (0 2)(1 3)(4 5 6)`.
- `cyc4_not_mem_alternatingGroup`: the paper's element `a = (1 2 3 4)` is odd, so it does not lie
  in `A_n`.
- `isPCG_alternatingGroup_of_le_five`: `A_n` is a power-cograph group for `n ≤ 5` (from
  `PaperLib`'s `A₅` result).
-/

public section

open Equiv Equiv.Perm

namespace Papers.arxiv_2106_14217

section Embedding

variable {m n : ℕ}

/-- The embedding `Perm (Fin m) →* Perm (Fin n)` for `m ≤ n`, fixing the points `≥ m`. -/
noncomputable def permEmb (h : m ≤ n) : Perm (Fin m) →* Perm (Fin n) :=
  extendDomainHom (Equiv.ofInjective _ (Fin.castLE_injective h))

theorem permEmb_injective (h : m ≤ n) : Function.Injective (permEmb h) :=
  extendDomainHom_injective _

theorem sign_permEmb (h : m ≤ n) (e : Perm (Fin m)) : sign (permEmb h e) = sign e := by
  rw [permEmb, extendDomainHom_apply]
  exact sign_extendDomain e _

/-- The embedding `A_m →* A_n` for `m ≤ n`. -/
noncomputable def altEmb (h : m ≤ n) : alternatingGroup (Fin m) →* alternatingGroup (Fin n) :=
  ((permEmb h).comp (alternatingGroup (Fin m)).subtype).codRestrict _ fun x ↦ by
    rw [MonoidHom.comp_apply, mem_alternatingGroup, sign_permEmb]
    exact x.2

theorem altEmb_injective (h : m ≤ n) : Function.Injective (altEmb h) := fun _ _ hxy ↦
  Subtype.ext (permEmb_injective h (congrArg Subtype.val hxy))

/-- The power-cograph property passes from `S_n` to `S_m` for `m ≤ n`. -/
theorem IsPCG.perm_of_le (h : m ≤ n) (hn : IsPCG (Perm (Fin n))) : IsPCG (Perm (Fin m)) :=
  IsPCG.of_injective _ (permEmb_injective h) hn

/-- The power-cograph property passes from `A_n` to `A_m` for `m ≤ n`. -/
theorem IsPCG.alternatingGroup_of_le (h : m ≤ n) (hn : IsPCG (alternatingGroup (Fin n))) :
    IsPCG (alternatingGroup (Fin m)) :=
  IsPCG.of_injective _ (altEmb_injective h) hn

end Embedding

/-- `g₆ = (0 1 2)(3 4)`, the element `(p q r)(x y)` of the proof of Theorem 4.2. -/
def g6 : Perm (Fin 6) := swap 0 1 * swap 1 2 * swap 3 4

/-- `h₆ = (1 2 5)(3 4)`, the element `(q r z)(x y)` of the proof of Theorem 4.2. -/
def h6 : Perm (Fin 6) := swap 1 2 * swap 2 5 * swap 3 4

theorem orderOf_g6 : orderOf g6 = 2 * 3 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

theorem orderOf_h6 : orderOf h6 = 2 * 3 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

/-- `(g₆, h₆)` is a Theorem 3.1 witness in `S₆` with `p = 2`, `q = r = 3`: the induced path
`(g₆, g₆³ = (3 4) = h₆³, h₆, h₆²)`. -/
theorem isCographWitness_g6_h6 : IsCographWitness g6 h6 2 3 3 := by
  refine isCographWitness_iff.mpr ⟨Nat.prime_two, Nat.prime_three, Nat.prime_three, by decide,
    orderOf_g6, orderOf_h6, by decide, fun _ hmem ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h0 : (h6 ^ 2 : Perm (Fin 6)) 0 = 0 := by decide
  have := zpow_apply_eq_self_of_apply_eq_self h0 k
  rw [hk] at this
  revert this
  decide

/-- **Theorem 4.2, "only if" direction.** For `n ≥ 6`, the symmetric group `S_n` is not a
power-cograph group. -/
theorem not_isPCG_perm {n : ℕ} (hn : 6 ≤ n) : ¬IsPCG (Perm (Fin n)) :=
  fun h ↦ isCographWitness_g6_h6.not_isPCG (h.perm_of_le hn)

/-- The repaired element `a = (0 1 2 3)(4 5)` of the `4`-`6` test for `A₇`. -/
def a7 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5

/-- The element `b = (0 2)(1 3)(4 5 6)` of the `4`-`6` test for `A₇`. -/
def b7 : Perm (Fin 7) := swap 0 2 * swap 1 3 * swap 4 5 * swap 5 6

/-- The paper's element `(0 1 2 3)` (its `(1, 2, 3, 4)`). -/
def cyc4 : Perm (Fin 7) := swap 0 1 * swap 1 2 * swap 2 3

theorem a7_mem : a7 ∈ alternatingGroup (Fin 7) := by
  simp [a7, mem_alternatingGroup, sign_swap']

theorem b7_mem : b7 ∈ alternatingGroup (Fin 7) := by
  simp [b7, mem_alternatingGroup, sign_swap']

/-- The paper's element `a = (1, 2, 3, 4)` in the proof of Theorem 5.1 is an odd permutation, so
it does not belong to `A_n`. -/
theorem cyc4_not_mem_alternatingGroup : cyc4 ∉ alternatingGroup (Fin 7) := by
  simp [cyc4, mem_alternatingGroup, sign_swap']

theorem orderOf_b7 : orderOf b7 = 6 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

/-- The paper's pair still satisfies the order and power conditions of the `4`-`6` test in `S₇`:
`o((0 1 2 3)) = 4`, `o(b) = 6` and `(0 1 2 3)² = b³`. -/
theorem cyc4_b7 : orderOf cyc4 = 4 ∧ orderOf b7 = 6 ∧ cyc4 ^ 2 = b7 ^ 3 :=
  ⟨orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩, orderOf_b7, by decide⟩

theorem orderOf_a7 : orderOf a7 = 4 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

theorem a7_sq_eq_b7_cube : a7 ^ 2 = b7 ^ 3 := by decide

/-- `A₇` is not a power-cograph group, by the `4`-`6` test. -/
theorem not_isPCG_alternatingGroup_seven : ¬IsPCG (alternatingGroup (Fin 7)) := by
  refine not_isPCG_of_four_six_eq (a := ⟨a7, a7_mem⟩) (b := ⟨b7, b7_mem⟩) ?_ ?_ ?_
  · rw [Subgroup.orderOf_mk, orderOf_a7]
  · rw [Subgroup.orderOf_mk, orderOf_b7]
  · exact Subtype.ext a7_sq_eq_b7_cube

/-- **Theorem 5.1, "only if" direction.** For `n ≥ 7`, the alternating group `A_n` is not a
power-cograph group. -/
theorem not_isPCG_alternatingGroup {n : ℕ} (hn : 7 ≤ n) : ¬IsPCG (alternatingGroup (Fin n)) :=
  fun h ↦ not_isPCG_alternatingGroup_seven (h.alternatingGroup_of_le hn)

/-- `A₅` is a power-cograph group (`PaperLib`). -/
theorem isPCG_alternatingGroup_five : IsPCG (alternatingGroup (Fin 5)) :=
  isPCG_iff.mpr Group.isCograph_powerGraph_alternatingGroup_fin_five

/-- **Theorem 5.1, "if" direction, for `n ≤ 5`.** -/
theorem isPCG_alternatingGroup_of_le_five {n : ℕ} (hn : n ≤ 5) :
    IsPCG (alternatingGroup (Fin n)) :=
  isPCG_alternatingGroup_five.alternatingGroup_of_le hn

end Papers.arxiv_2106_14217
