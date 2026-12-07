module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13906.ArchTreeEquiv
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Interval Cycle Splitting, Minimal Swap Partitions, and Bridge Gluing

This module develops the combinatorial and group-theoretic splitting machinery for peeling the
final transposition `(a b)` (`a < b`) from a minimal factorization of `fullCycle n` or from an
`ArchDiagram n`:

1. Extension of permutations along injective embeddings (`liftPerm`) and commutativity on disjoint
   supports.
2. Strictly monotone embeddings `innerEmb` onto `[a, b)` and `outerEmb` onto `[a, b)ᶜ`, together
   with the cycle-splitting identity `swap_mul_fullCycle_eq_liftPerm`.
3. Minimal-length swap invariance `isSwap_preserves_set_of_minimal_prod` and commuting-subsequence
   product factorization `permProdLR_split_subtypes`.
4. Counterclockwise order invariance under strictly monotone embeddings (`ccwLt_strictMono`) and
   bridge-edge tree gluing (`walk_same_side_of_notMem_bridge`, `isTree_glue_bridge`).

All results are proved under standard Lean axioms.

## Main declarations

* `IsKPlusOneCycle.leftEnd_lt_rightEnd`, `IsKPlusOneCycle.swap_leftEnd_rightEnd`: ordered
  transposition endpoint characterization.
* `liftPerm`, `innerEmb`, `outerEmb`, `swap_mul_fullCycle_eq_liftPerm`: interval splitting of
  `Equiv.swap a b * fullCycle N` into two disjoint full cycles.
* `isSwap_preserves_set_of_minimal_prod`, `permProdLR_split_subtypes`: orbit-count invariance of
  minimal swap factorizations and blockwise commuting factorization of `permProdLR`.
* `ccwLt_strictMono`, `walk_same_side_of_notMem_bridge`, `isTree_glue_bridge`: order-embedding
  invariance of `ccwLt` and bridge gluing of trees.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 1.2, Section 1.6, and Section 2.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Ordered Endpoints of Transpositions and Subdomain Permutations -/

/-- Every `2`-cycle `τ` (`IsKPlusOneCycle 1 τ`) satisfies `leftEnd τ < rightEnd τ`. -/
theorem IsKPlusOneCycle.leftEnd_lt_rightEnd {N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle 1 τ) : leftEnd τ < rightEnd τ := by
  have h0 : leftEnd τ = cycleEntry 1 τ 0 := by rw [leftEnd_def, cycleEntry_zero]
  have h1 : rightEnd τ = cycleEntry 1 τ 1 := by
    rw [cycleEntry_one le_rfl, rightEnd_def]
  rw [h0, h1]
  exact hτ.cycleEntry_zero_lt (by decide)

/-- Every `2`-cycle `τ` equals `Equiv.swap (leftEnd τ) (rightEnd τ)`. -/
theorem IsKPlusOneCycle.swap_leftEnd_rightEnd {N : ℕ} {τ : Equiv.Perm (Fin (N + 1))}
    (hτ : IsKPlusOneCycle 1 τ) : Equiv.swap (leftEnd τ) (rightEnd τ) = τ := by
  have hlow := hτ.permProdLR_lower_swaps
  rw [permProdLR_one] at hlow
  have h0 : cycleEntry 1 τ 0 = leftEnd τ := by rw [cycleEntry_zero, leftEnd_def]
  have h1 : cycleEntry 1 τ (0 : Fin 1).succ = rightEnd τ := by
    change cycleEntry 1 τ 1 = rightEnd τ
    rw [cycleEntry_one le_rfl, rightEnd_def]
  rwa [h0, h1] at hlow

private noncomputable def liftPermAux {β α : Type*} (emb : β → α) (σ : Equiv.Perm β) (x : α) :
    α := by
  classical
  exact if hx : ∃ k : β, emb k = x then emb (σ hx.choose) else x

private lemma liftPermAux_emb {β α : Type*} {emb : β → α} (hemb : Function.Injective emb)
    (σ : Equiv.Perm β) (k : β) : liftPermAux emb σ (emb k) = emb (σ k) := by
  classical
  dsimp only [liftPermAux]
  split_ifs with hx
  · exact congrArg (emb ∘ σ) (hemb hx.choose_spec)
  · exact absurd ⟨k, rfl⟩ hx

private lemma liftPermAux_of_notMem {β α : Type*} (emb : β → α) (σ : Equiv.Perm β)
    {x : α} (hx : x ∉ Set.range emb) : liftPermAux emb σ x = x := by
  classical
  dsimp only [liftPermAux]
  split_ifs with hex
  · exact absurd hex hx
  · rfl

/-- Extension of `σ : Equiv.Perm β` along an injective map `emb : β → α`, acting as `emb ∘ σ` on
`Set.range emb` and fixing points outside `Set.range emb`. -/
noncomputable def liftPerm {β α : Type*} (emb : β → α) (hemb : Function.Injective emb)
    (σ : Equiv.Perm β) : Equiv.Perm α where
  toFun := liftPermAux emb σ
  invFun := liftPermAux emb σ.symm
  left_inv x := by
    by_cases hx : x ∈ Set.range emb
    · rcases hx with ⟨k, rfl⟩
      rw [liftPermAux_emb hemb, liftPermAux_emb hemb, σ.symm_apply_apply]
    · rw [liftPermAux_of_notMem emb σ hx, liftPermAux_of_notMem emb σ.symm hx]
  right_inv x := by
    by_cases hx : x ∈ Set.range emb
    · rcases hx with ⟨k, rfl⟩
      rw [liftPermAux_emb hemb, liftPermAux_emb hemb, σ.apply_symm_apply]
    · rw [liftPermAux_of_notMem emb σ.symm hx, liftPermAux_of_notMem emb σ hx]

/-- Evaluating `liftPerm emb hemb σ` at `emb k` yields `emb (σ k)`. -/
theorem liftPerm_apply_emb {β α : Type*} {emb : β → α}
    (hemb : Function.Injective emb) (σ : Equiv.Perm β) (k : β) :
    liftPerm emb hemb σ (emb k) = emb (σ k) :=
  liftPermAux_emb hemb σ k

/-- `liftPerm emb hemb σ` fixes every element outside `Set.range emb`. -/
theorem liftPerm_apply_of_notMem {β α : Type*} {emb : β → α}
    (hemb : Function.Injective emb) (σ : Equiv.Perm β) {x : α} (hx : x ∉ Set.range emb) :
    liftPerm emb hemb σ x = x :=
  liftPermAux_of_notMem emb σ hx

/-- `liftPerm` maps `1` to `1`. -/
@[simp] theorem liftPerm_one {β α : Type*} {emb : β → α} (hemb : Function.Injective emb) :
    liftPerm emb hemb 1 = 1 := by
  ext x
  by_cases hx : x ∈ Set.range emb
  · rcases hx with ⟨k, rfl⟩; simp [liftPerm_apply_emb]
  · simp [liftPerm_apply_of_notMem hemb 1 hx]

/-- `liftPerm` preserves multiplication of permutations. -/
theorem liftPerm_mul {β α : Type*} {emb : β → α} (hemb : Function.Injective emb)
    (σ τ : Equiv.Perm β) :
    liftPerm emb hemb (σ * τ) = liftPerm emb hemb σ * liftPerm emb hemb τ := by
  ext x
  by_cases hx : x ∈ Set.range emb
  · rcases hx with ⟨k, rfl⟩
    simp [liftPerm_apply_emb]
  · have hx' : liftPerm emb hemb τ x = x := liftPerm_apply_of_notMem hemb τ hx
    rw [Equiv.Perm.mul_apply, hx', liftPerm_apply_of_notMem hemb σ hx,
      liftPerm_apply_of_notMem hemb (σ * τ) hx]

/-- `liftPerm` maps `Equiv.swap i j` to `Equiv.swap (emb i) (emb j)`. -/
theorem liftPerm_swap {β α : Type*} [DecidableEq β] [DecidableEq α] {emb : β → α}
    (hemb : Function.Injective emb) (i j : β) :
    liftPerm emb hemb (Equiv.swap i j) = Equiv.swap (emb i) (emb j) := by
  ext x
  by_cases hx : x ∈ Set.range emb
  · rcases hx with ⟨k, rfl⟩
    rw [liftPerm_apply_emb]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
          Equiv.swap_apply_of_ne_of_ne (hemb.ne hki) (hemb.ne hkj)]
  · have hxi : x ≠ emb i := fun h ↦ hx ⟨i, h.symm⟩
    have hxj : x ≠ emb j := fun h ↦ hx ⟨j, h.symm⟩
    rw [liftPerm_apply_of_notMem hemb _ hx, Equiv.swap_apply_of_ne_of_ne hxi hxj]

private lemma liftPerm_comm {β₁ β₂ α : Type*} {emb₁ : β₁ → α} {emb₂ : β₂ → α}
    (hemb₁ : Function.Injective emb₁) (hemb₂ : Function.Injective emb₂)
    (hdisj : ∀ i j, emb₁ i ≠ emb₂ j) (σ₁ : Equiv.Perm β₁) (σ₂ : Equiv.Perm β₂) :
    liftPerm emb₁ hemb₁ σ₁ * liftPerm emb₂ hemb₂ σ₂ =
      liftPerm emb₂ hemb₂ σ₂ * liftPerm emb₁ hemb₁ σ₁ := by
  ext x
  by_cases hx₁ : x ∈ Set.range emb₁
  · rcases hx₁ with ⟨i, rfl⟩
    have hnot₂ : ∀ k, emb₁ k ∉ Set.range emb₂ := fun k ⟨j, hj⟩ ↦ hdisj k j hj.symm
    rw [Equiv.Perm.mul_apply, liftPerm_apply_of_notMem hemb₂ σ₂ (hnot₂ i),
      liftPerm_apply_emb hemb₁ σ₁ i, Equiv.Perm.mul_apply,
      liftPerm_apply_emb hemb₁ σ₁ i, liftPerm_apply_of_notMem hemb₂ σ₂ (hnot₂ (σ₁ i))]
  · by_cases hx₂ : x ∈ Set.range emb₂
    · rcases hx₂ with ⟨j, rfl⟩
      have hnot₁ : ∀ k, emb₂ k ∉ Set.range emb₁ := fun k ⟨i, hi⟩ ↦ hdisj i k hi
      rw [Equiv.Perm.mul_apply, liftPerm_apply_emb hemb₂ σ₂ j,
        liftPerm_apply_of_notMem hemb₁ σ₁ (hnot₁ (σ₂ j)), Equiv.Perm.mul_apply,
        liftPerm_apply_of_notMem hemb₁ σ₁ (hnot₁ j), liftPerm_apply_emb hemb₂ σ₂ j]
    · rw [Equiv.Perm.mul_apply, liftPerm_apply_of_notMem hemb₂ σ₂ hx₂,
        liftPerm_apply_of_notMem hemb₁ σ₁ hx₁, Equiv.Perm.mul_apply,
        liftPerm_apply_of_notMem hemb₁ σ₁ hx₁, liftPerm_apply_of_notMem hemb₂ σ₂ hx₂]

/-! ### 2. Interval Cycle Splitting and Minimal Swap Partition -/

/-- Strictly monotone embedding `Fin (b - a) → Fin (N + 1)` onto the half-open interval `[a, b)`. -/
def innerEmb {N : ℕ} (a b : Fin (N + 1)) (hab : a < b) :
    Fin (b.1 - a.1 - 1 + 1) → Fin (N + 1) :=
  fun k ↦ ⟨a.1 + k.1, by have := Fin.lt_def.mp hab; have := b.2; have := k.2; omega⟩

/-- Value of `innerEmb a b hab k`. -/
@[simp, grind =] theorem innerEmb_val {N : ℕ} (a b : Fin (N + 1)) (hab : a < b)
    (k : Fin (b.1 - a.1 - 1 + 1)) : (innerEmb a b hab k).1 = a.1 + k.1 := by rfl

/-- `innerEmb a b hab` is strictly monotone. -/
theorem innerEmb_strictMono {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) :
    StrictMono (innerEmb a b hab) := by
  intro i j hij
  simp only [innerEmb, Fin.lt_def] at hij ⊢
  omega

/-- Range characterization of `innerEmb a b hab`. -/
theorem mem_range_innerEmb {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) (x : Fin (N + 1)) :
    x ∈ Set.range (innerEmb a b hab) ↔ a ≤ x ∧ x < b := by
  have hab' := Fin.lt_def.mp hab
  constructor
  · rintro ⟨k, rfl⟩
    simp only [innerEmb, Fin.le_def, Fin.lt_def]
    have := k.2; omega
  · rintro ⟨hax, hxb⟩
    have hax' := Fin.le_def.mp hax
    have hxb' := Fin.lt_def.mp hxb
    exact ⟨⟨x.1 - a.1, by omega⟩, Fin.ext (by dsimp [innerEmb]; omega)⟩

/-- Strictly monotone embedding `Fin (N + 1 - (b - a)) → Fin (N + 1)` onto `[0, a) ∪ [b, N]`. -/
def outerEmb {N : ℕ} (a b : Fin (N + 1)) (hab : a < b) :
    Fin (N - (b.1 - a.1) + 1) → Fin (N + 1) :=
  fun k ↦
    if hk : k.1 < a.1 then ⟨k.1, by have := a.2; omega⟩
    else ⟨k.1 + (b.1 - a.1), by have := Fin.lt_def.mp hab; have := b.2; have := k.2; omega⟩

private lemma outerEmb_val_of_lt {N : ℕ} {a b : Fin (N + 1)} (hab : a < b)
    {k : Fin (N - (b.1 - a.1) + 1)} (hk : k.1 < a.1) :
    (outerEmb a b hab k).1 = k.1 := by
  dsimp only [outerEmb]; split_ifs; rfl

private lemma outerEmb_val_of_ge {N : ℕ} {a b : Fin (N + 1)} (hab : a < b)
    {k : Fin (N - (b.1 - a.1) + 1)} (hk : ¬ k.1 < a.1) :
    (outerEmb a b hab k).1 = k.1 + (b.1 - a.1) := by
  dsimp only [outerEmb]; split_ifs; rfl

/-- `outerEmb a b hab` is strictly monotone. -/
theorem outerEmb_strictMono {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) :
    StrictMono (outerEmb a b hab) := by
  have hab' := Fin.lt_def.mp hab
  intro i j hij
  have hij' := Fin.lt_def.mp hij
  rw [Fin.lt_def]
  by_cases hi : i.1 < a.1 <;> by_cases hj : j.1 < a.1
  · rw [outerEmb_val_of_lt hab hi, outerEmb_val_of_lt hab hj]; omega
  · rw [outerEmb_val_of_lt hab hi, outerEmb_val_of_ge hab hj]; omega
  · omega
  · rw [outerEmb_val_of_ge hab hi, outerEmb_val_of_ge hab hj]; omega

/-- Range characterization of `outerEmb a b hab`. -/
theorem mem_range_outerEmb {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) (x : Fin (N + 1)) :
    x ∈ Set.range (outerEmb a b hab) ↔ ¬ (a ≤ x ∧ x < b) := by
  have hab' := Fin.lt_def.mp hab
  have hbN := b.2
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.1 < a.1
    · simp only [Fin.le_def, Fin.lt_def, outerEmb_val_of_lt hab hk]; omega
    · simp only [Fin.le_def, Fin.lt_def, outerEmb_val_of_ge hab hk]; omega
  · intro hnot
    rcases lt_or_ge x a with hxa | hax
    · have hxa' := Fin.lt_def.mp hxa
      exact ⟨⟨x.1, by omega⟩, Fin.ext (outerEmb_val_of_lt hab hxa')⟩
    · have hbx : b ≤ x := not_lt.mp fun hxb ↦ hnot ⟨hax, hxb⟩
      have hbx' := Fin.le_def.mp hbx
      have hxN := x.2
      refine ⟨⟨x.1 - (b.1 - a.1), by omega⟩, Fin.ext ?_⟩
      rw [outerEmb_val_of_ge hab (by dsimp; omega)]
      dsimp; omega

/-- Multiplying `fullCycle N` on the left by `Equiv.swap a b` (`a < b`) decomposes it into the
commuting product of `fullCycle (b - a - 1)` on `[a, b)` and `fullCycle (N - (b - a))` on `[a, b)ᶜ`.
-/
theorem swap_mul_fullCycle_eq_liftPerm {N : ℕ} {a b : Fin (N + 1)} (hab : a < b) :
    Equiv.swap a b * fullCycle N =
      liftPerm (innerEmb a b hab) (innerEmb_strictMono hab).injective
          (fullCycle (b.1 - a.1 - 1)) *
        liftPerm (outerEmb a b hab) (outerEmb_strictMono hab).injective
          (fullCycle (N - (b.1 - a.1))) := by
  have hab' := Fin.lt_def.mp hab
  have hbN := b.2
  let d₁ := b.1 - a.1 - 1
  let d₂ := N - (b.1 - a.1)
  have hnot_in_out : ∀ k : Fin (d₁ + 1),
      innerEmb a b hab k ∉ Set.range (outerEmb a b hab) := fun k hk ↦
    (mem_range_outerEmb hab _).mp hk ((mem_range_innerEmb hab _).mp ⟨k, rfl⟩)
  have hnot_out_in : ∀ k : Fin (d₂ + 1),
      outerEmb a b hab k ∉ Set.range (innerEmb a b hab) := fun k hk ↦
    (mem_range_outerEmb hab _).mp ⟨k, rfl⟩ ((mem_range_innerEmb hab _).mp hk)
  ext x
  by_cases hx : a ≤ x ∧ x < b
  · obtain ⟨k, rfl⟩ := (mem_range_innerEmb hab x).mpr hx
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      liftPerm_apply_of_notMem _ _ (hnot_in_out k),
      liftPerm_apply_emb _ _ k]
    by_cases hk : k.1 < d₁
    · have hltN : (innerEmb a b hab k).1 < N := by dsimp [innerEmb, d₁] at hk ⊢; omega
      rw [fullCycle_apply_lt _ hltN, fullCycle_apply_lt k hk]
      have hne_a : (⟨(innerEmb a b hab k).1 + 1, Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) ≠ a :=
        Fin.ne_of_val_ne (by dsimp [innerEmb]; omega)
      have hne_b : (⟨(innerEmb a b hab k).1 + 1, Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) ≠ b :=
        Fin.ne_of_val_ne (by dsimp [innerEmb, d₁] at hk ⊢; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
      dsimp [innerEmb]; omega
    · have hkl : k = Fin.last d₁ := Fin.ext (by simp [Fin.last]; have := k.2; omega)
      rw [hkl, fullCycle_apply_last]
      have hltN : (innerEmb a b hab (Fin.last d₁)).1 < N := by
        dsimp [innerEmb, d₁, Fin.last]; omega
      rw [fullCycle_apply_lt _ hltN]
      have heq_b : (⟨(innerEmb a b hab (Fin.last d₁)).1 + 1,
          Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) = b :=
        Fin.ext (by dsimp [innerEmb, d₁, Fin.last]; omega)
      rw [heq_b, Equiv.swap_apply_right]
      simp [innerEmb]
  · obtain ⟨k, rfl⟩ := (mem_range_outerEmb hab x).mpr hx
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      liftPerm_apply_emb _ _ k,
      liftPerm_apply_of_notMem _ _ (hnot_out_in _)]
    by_cases hk : k.1 < d₂
    · rw [fullCycle_apply_lt k hk]
      let k' : Fin (d₂ + 1) := ⟨k.1 + 1, Nat.add_lt_add_right hk 1⟩
      by_cases hka : k.1 + 1 < a.1
      · have hka0 : k.1 < a.1 := by omega
        have hval := outerEmb_val_of_lt hab hka0
        have hltN : (outerEmb a b hab k).1 < N := by rw [hval]; have := a.2; omega
        rw [fullCycle_apply_lt _ hltN]
        have hne_a : (⟨(outerEmb a b hab k).1 + 1,
            Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) ≠ a :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne_b : (⟨(outerEmb a b hab k).1 + 1,
            Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) ≠ b :=
          Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        change (outerEmb a b hab k).1 + 1 = (outerEmb a b hab k').1
        rw [outerEmb_val_of_lt hab (k := k') hka, hval]
      · by_cases hka_eq : k.1 + 1 = a.1
        · have hka0 : k.1 < a.1 := by omega
          have hval := outerEmb_val_of_lt hab hka0
          have hltN : (outerEmb a b hab k).1 < N := by rw [hval]; have := a.2; omega
          rw [fullCycle_apply_lt _ hltN]
          have heq_a : (⟨(outerEmb a b hab k).1 + 1,
              Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) = a :=
            Fin.ext (by dsimp; omega)
          rw [heq_a, Equiv.swap_apply_left]
          change b.1 = (outerEmb a b hab k').1
          rw [outerEmb_val_of_ge hab (k := k') (by dsimp [k']; omega)]
          dsimp [k']; omega
        · have hka0 : ¬ k.1 < a.1 := by omega
          have hval := outerEmb_val_of_ge hab hka0
          have hltN : (outerEmb a b hab k).1 < N := by dsimp [d₂] at hk; omega
          rw [fullCycle_apply_lt _ hltN]
          have hne_a : (⟨(outerEmb a b hab k).1 + 1,
              Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) ≠ a :=
            Fin.ne_of_val_ne (by dsimp; omega)
          have hne_b : (⟨(outerEmb a b hab k).1 + 1,
              Nat.add_lt_add_right hltN 1⟩ : Fin (N + 1)) ≠ b :=
            Fin.ne_of_val_ne (by dsimp; omega)
          rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
          change (outerEmb a b hab k).1 + 1 = (outerEmb a b hab k').1
          rw [outerEmb_val_of_ge hab (k := k') (by dsimp [k']; omega), hval]
          dsimp [k']; omega
    · have hkl : k = Fin.last d₂ := Fin.ext (by simp [Fin.last]; have := k.2; omega)
      rw [hkl, fullCycle_apply_last]
      have hout_last : outerEmb a b hab (Fin.last d₂) = Fin.last N := by
        apply Fin.ext
        by_cases hlt : (Fin.last d₂).1 < a.1
        · rw [outerEmb_val_of_lt hab hlt]; dsimp [d₂, Fin.last] at hlt ⊢; omega
        · rw [outerEmb_val_of_ge hab hlt]; dsimp [d₂, Fin.last] at hlt ⊢; omega
      rw [hout_last, fullCycle_apply_last]
      by_cases ha0 : a.1 = 0
      · have ha_eq : a = 0 := Fin.ext ha0
        rw [← ha_eq, Equiv.swap_apply_left]
        have h0val : (0 : Fin (d₂ + 1)).1 = 0 := rfl
        rw [outerEmb_val_of_ge hab (k := 0) (by rw [h0val]; omega), h0val]
        omega
      · have h0_ne_a : (0 : Fin (N + 1)) ≠ a := Fin.ne_of_val_ne (Ne.symm ha0)
        have h0_ne_b : (0 : Fin (N + 1)) ≠ b :=
          Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega)
        rw [Equiv.swap_apply_of_ne_of_ne h0_ne_a h0_ne_b]
        have h0val : (0 : Fin (d₂ + 1)).1 = 0 := rfl
        rw [outerEmb_val_of_lt hab (k := 0) (by rw [h0val]; omega), h0val]
        rfl

private lemma zpow_mem_iff_of_perm_mem_iff {α : Type*} {π : Equiv.Perm α} {U : Set α}
    (hU : ∀ z, π z ∈ U ↔ z ∈ U) : ∀ (k : ℤ) (z : α), (π ^ k) z ∈ U ↔ z ∈ U := by
  have hnat : ∀ (m : ℕ) (z : α), (π ^ m) z ∈ U ↔ z ∈ U := by
    intro m; induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hU, ih]
  intro k z
  cases k with
  | ofNat m => simpa using hnat m z
  | negSucc m =>
    have h1 := hnat (m + 1) ((π ^ Int.negSucc m) z)
    have hcancel : (π ^ (m + 1)) ((π ^ Int.negSucc m) z) = z := by
      change ((π ^ ((m + 1 : ℕ) : ℤ)) * (π ^ Int.negSucc m)) z = z
      rw [← zpow_add, show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero]
      rfl
    rw [hcancel] at h1
    exact h1.symm

/-- Every swap in a minimal-length transposition factorization of `L.prod` preserves any
`L.prod`-invariant subset `U`. -/
theorem isSwap_preserves_set_of_minimal_prod {α : Type*} [Finite α] [DecidableEq α]
    {L : List (Equiv.Perm α)} (hswap : ∀ τ ∈ L, τ.IsSwap)
    (hmin : TauCeti.orbitCount L.prod + L.length = Nat.card α)
    {U : Set α} (hU : ∀ z : α, L.prod z ∈ U ↔ z ∈ U) :
    ∀ τ ∈ L, ∀ z : α, τ z ∈ U ↔ z ∈ U := by
  cases nonempty_fintype α
  induction L with
  | nil => intro _ h; cases h
  | cons τ M ih =>
    obtain ⟨x, y, hxy, rfl⟩ := hswap τ List.mem_cons_self
    let π := (Equiv.swap x y :: M).prod
    have hπ_mul : Equiv.swap x y * π = M.prod := by
      dsimp [π]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hM_swap : ∀ g ∈ M, g.IsSwap := fun g hg ↦ hswap g (List.mem_cons_of_mem _ hg)
    have hM_le := TauCeti.card_le_orbitCount_add_length hM_swap
    have hsc : π.SameCycle x y := by
      by_contra hnot
      have horb := TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot
      rw [hπ_mul] at horb
      change TauCeti.orbitCount π + (M.length + 1) = Nat.card α at hmin
      omega
    obtain ⟨k, hk⟩ := hsc
    have hxyU : x ∈ U ↔ y ∈ U := by
      rw [← hk]
      exact (zpow_mem_iff_of_perm_mem_iff hU k x).symm
    have hτU : ∀ z : α, Equiv.swap x y z ∈ U ↔ z ∈ U := fun z ↦ by
      by_cases hzx : z = x
      · subst hzx; rw [Equiv.swap_apply_left]; exact hxyU.symm
      · by_cases hzy : z = y
        · subst hzy; rw [Equiv.swap_apply_right]; exact hxyU
        · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hMU : ∀ z : α, M.prod z ∈ U ↔ z ∈ U := fun z ↦ by
      rw [← hπ_mul, Equiv.Perm.mul_apply, hτU, hU]
    have horb_eq := TauCeti.orbitCount_swap_mul_of_sameCycle hxy ⟨k, hk⟩
    rw [hπ_mul] at horb_eq
    have hM_min : TauCeti.orbitCount M.prod + M.length = Nat.card α := by
      change TauCeti.orbitCount π + (M.length + 1) = Nat.card α at hmin
      omega
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hgM
    · exact hτU
    · exact ih hM_swap hM_min hMU g hgM

/-! ### 3. Commuting Subsequence Decomposition of `permProdLR` -/

/-- Partitioning `g : Fin m → Equiv.Perm α` by a Boolean predicate `P` into factors supported on
two disjoint embeddings `emb₁` and `emb₂` splits `permProdLR g` into the product of `permProdLR`
along the two order-compressed index subtypes. -/
theorem permProdLR_split_subtypes {α β₁ β₂ : Type*}
    {emb₁ : β₁ → α} {emb₂ : β₂ → α}
    (hemb₁ : Function.Injective emb₁) (hemb₂ : Function.Injective emb₂)
    (hdisj : ∀ i j, emb₁ i ≠ emb₂ j) :
    ∀ {m : ℕ} (P : Fin m → Bool)
      (g : Fin m → Equiv.Perm α)
      (g₁ : {i : Fin m // P i = true} → Equiv.Perm β₁)
      (g₂ : {i : Fin m // P i = false} → Equiv.Perm β₂)
      (_hg₁ : ∀ (i : Fin m) (hi : P i = true), g i = liftPerm emb₁ hemb₁ (g₁ ⟨i, hi⟩))
      (_hg₂ : ∀ (i : Fin m) (hi : P i = false), g i = liftPerm emb₂ hemb₂ (g₂ ⟨i, hi⟩))
      {m₁ m₂ : ℕ}
      (iso₁ : Fin m₁ ≃o {i : Fin m // P i = true})
      (iso₂ : Fin m₂ ≃o {i : Fin m // P i = false}),
      permProdLR g =
        liftPerm emb₁ hemb₁ (permProdLR (g₁ ∘ iso₁)) *
          liftPerm emb₂ hemb₂ (permProdLR (g₂ ∘ iso₂))
  | 0, P, g, g₁, g₂, _, _, m₁, m₂, iso₁, iso₂ => by
    have hm₁ : m₁ = 0 := by
      by_contra hne
      exact (iso₁ ⟨0, Nat.pos_of_ne_zero hne⟩).1.elim0
    have hm₂ : m₂ = 0 := by
      by_contra hne
      exact (iso₂ ⟨0, Nat.pos_of_ne_zero hne⟩).1.elim0
    subst hm₁ hm₂
    simp [liftPerm_one]
  | m + 1, P, g, g₁, g₂, hg₁, hg₂, m₁, m₂, iso₁, iso₂ => by
    rw [permProdLR_succ_right]
    let P' : Fin m → Bool := fun i ↦ P i.castSucc
    let g' : Fin m → Equiv.Perm α := fun i ↦ g i.castSucc
    let g₁' : {i : Fin m // P' i = true} → Equiv.Perm β₁ := fun x ↦ g₁ ⟨x.1.castSucc, x.2⟩
    let g₂' : {i : Fin m // P' i = false} → Equiv.Perm β₂ := fun x ↦ g₂ ⟨x.1.castSucc, x.2⟩
    cases hlast : P (Fin.last m) with
    | true =>
      have hm₁_pos : 0 < m₁ := by
        have hx : {i : Fin (m + 1) // P i = true} := ⟨Fin.last m, hlast⟩
        exact (iso₁.symm hx).pos
      obtain ⟨d₁, rfl⟩ : ∃ d₁, m₁ = d₁ + 1 := ⟨m₁ - 1, (Nat.sub_add_cancel hm₁_pos).symm⟩
      have htop₁ : iso₁ (Fin.last d₁) = ⟨Fin.last m, hlast⟩ := by
        apply le_antisymm
        · exact Fin.le_last (iso₁ (Fin.last d₁)).1
        · exact iso₁.apply_symm_apply ⟨Fin.last m, hlast⟩ ▸ iso₁.monotone (Fin.le_last _)
      let iso₁' : Fin d₁ ≃o {i : Fin m // P' i = true} :=
        { toFun := fun k ↦
            have hlt : iso₁ k.castSucc < iso₁ (Fin.last d₁) := iso₁.strictMono k.castSucc_lt_last
            have hlt' : (iso₁ k.castSucc).1 < Fin.last m := by rwa [htop₁] at hlt
            ⟨⟨(iso₁ k.castSucc).1.1, by simp only [Fin.lt_def, Fin.val_last] at hlt'; exact hlt'⟩,
              (iso₁ k.castSucc).2⟩
          invFun := fun x ↦
            have hlt : (⟨x.1.castSucc, x.2⟩ : {i : Fin (m + 1) // P i = true}) <
                ⟨Fin.last m, hlast⟩ := x.1.castSucc_lt_last
            have hlt' : iso₁.symm ⟨x.1.castSucc, x.2⟩ < Fin.last d₁ := by
              rw [← htop₁] at hlt
              simpa using iso₁.symm.strictMono hlt
            ⟨(iso₁.symm ⟨x.1.castSucc, x.2⟩).1,
              by simp only [Fin.lt_def, Fin.val_last] at hlt'; exact hlt'⟩
          left_inv := fun k ↦ Fin.ext <| congrArg (Fin.val (n := d₁ + 1)) <| iso₁.injective <|
            (iso₁.apply_symm_apply _).trans (Subtype.ext (Fin.ext rfl))
          right_inv := fun x ↦ by
            apply Subtype.ext; apply Fin.ext; dsimp only
            have hz : ∀ u : Fin (d₁ + 1), u = iso₁.symm ⟨x.1.castSucc, x.2⟩ →
                (iso₁ u).1.1 = x.1.1 := by
              rintro _ rfl; rw [iso₁.apply_symm_apply]; rfl
            exact hz _ (Fin.ext rfl)
          map_rel_iff' := fun {a b} ↦ by
            change iso₁ a.castSucc ≤ iso₁ b.castSucc ↔ a ≤ b
            exact iso₁.le_iff_le.trans Fin.castSucc_le_castSucc_iff }
      let iso₂' : Fin m₂ ≃o {i : Fin m // P' i = false} :=
        { toFun := fun k ↦
            have hne : (iso₂ k).1 ≠ Fin.last m := fun h ↦ by
              have h2 := (iso₂ k).2; rw [h, hlast] at h2; cases h2
            have hlt : (iso₂ k).1 < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hne
            ⟨⟨(iso₂ k).1.1, by simp only [Fin.lt_def, Fin.val_last] at hlt; exact hlt⟩,
              (iso₂ k).2⟩
          invFun := fun x ↦ iso₂.symm ⟨x.1.castSucc, x.2⟩
          left_inv := fun k ↦ iso₂.injective <|
            (iso₂.apply_symm_apply _).trans (Subtype.ext (Fin.ext rfl))
          right_inv := fun x ↦ by
            apply Subtype.ext; apply Fin.ext; dsimp only
            rw [iso₂.apply_symm_apply]; rfl
          map_rel_iff' := fun {a b} ↦ by
            change iso₂ a ≤ iso₂ b ↔ a ≤ b
            exact iso₂.le_iff_le }
      have ih := permProdLR_split_subtypes hemb₁ hemb₂ hdisj P' g' g₁' g₂'
        (fun i hi ↦ hg₁ i.castSucc hi) (fun i hi ↦ hg₂ i.castSucc hi) iso₁' iso₂'
      have hfn₁ : (fun i : Fin d₁ ↦ (g₁ ∘ iso₁) i.castSucc) = g₁' ∘ iso₁' :=
        funext fun k ↦ congrArg g₁ (Subtype.ext (Fin.ext rfl))
      have hfn₂ : g₂ ∘ iso₂ = g₂' ∘ iso₂' :=
        funext fun k ↦ congrArg g₂ (Subtype.ext (Fin.ext rfl))
      rw [ih, hg₁ (Fin.last m) hlast, permProdLR_succ_right (g₁ ∘ iso₁),
        Function.comp_apply, htop₁, hfn₁, hfn₂, liftPerm_mul, mul_assoc]
    | false =>
      have hm₂_pos : 0 < m₂ := by
        have hx : {i : Fin (m + 1) // P i = false} := ⟨Fin.last m, hlast⟩
        exact (iso₂.symm hx).pos
      obtain ⟨d₂, rfl⟩ : ∃ d₂, m₂ = d₂ + 1 := ⟨m₂ - 1, (Nat.sub_add_cancel hm₂_pos).symm⟩
      have htop₂ : iso₂ (Fin.last d₂) = ⟨Fin.last m, hlast⟩ := by
        apply le_antisymm
        · exact Fin.le_last (iso₂ (Fin.last d₂)).1
        · exact iso₂.apply_symm_apply ⟨Fin.last m, hlast⟩ ▸ iso₂.monotone (Fin.le_last _)
      let iso₁' : Fin m₁ ≃o {i : Fin m // P' i = true} :=
        { toFun := fun k ↦
            have hne : (iso₁ k).1 ≠ Fin.last m := fun h ↦ by
              have h2 := (iso₁ k).2; rw [h, hlast] at h2; cases h2
            have hlt : (iso₁ k).1 < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hne
            ⟨⟨(iso₁ k).1.1, by simp only [Fin.lt_def, Fin.val_last] at hlt; exact hlt⟩,
              (iso₁ k).2⟩
          invFun := fun x ↦ iso₁.symm ⟨x.1.castSucc, x.2⟩
          left_inv := fun k ↦ iso₁.injective <|
            (iso₁.apply_symm_apply _).trans (Subtype.ext (Fin.ext rfl))
          right_inv := fun x ↦ by
            apply Subtype.ext; apply Fin.ext; dsimp only
            rw [iso₁.apply_symm_apply]; rfl
          map_rel_iff' := fun {a b} ↦ by
            change iso₁ a ≤ iso₁ b ↔ a ≤ b
            exact iso₁.le_iff_le }
      let iso₂' : Fin d₂ ≃o {i : Fin m // P' i = false} :=
        { toFun := fun k ↦
            have hlt : iso₂ k.castSucc < iso₂ (Fin.last d₂) := iso₂.strictMono k.castSucc_lt_last
            have hlt' : (iso₂ k.castSucc).1 < Fin.last m := by rwa [htop₂] at hlt
            ⟨⟨(iso₂ k.castSucc).1.1, by simp only [Fin.lt_def, Fin.val_last] at hlt'; exact hlt'⟩,
              (iso₂ k.castSucc).2⟩
          invFun := fun x ↦
            have hlt : (⟨x.1.castSucc, x.2⟩ : {i : Fin (m + 1) // P i = false}) <
                ⟨Fin.last m, hlast⟩ := x.1.castSucc_lt_last
            have hlt' : iso₂.symm ⟨x.1.castSucc, x.2⟩ < Fin.last d₂ := by
              rw [← htop₂] at hlt
              simpa using iso₂.symm.strictMono hlt
            ⟨(iso₂.symm ⟨x.1.castSucc, x.2⟩).1,
              by simp only [Fin.lt_def, Fin.val_last] at hlt'; exact hlt'⟩
          left_inv := fun k ↦ Fin.ext <| congrArg (Fin.val (n := d₂ + 1)) <| iso₂.injective <|
            (iso₂.apply_symm_apply _).trans (Subtype.ext (Fin.ext rfl))
          right_inv := fun x ↦ by
            apply Subtype.ext; apply Fin.ext; dsimp only
            have hz : ∀ u : Fin (d₂ + 1), u = iso₂.symm ⟨x.1.castSucc, x.2⟩ →
                (iso₂ u).1.1 = x.1.1 := by
              rintro _ rfl; rw [iso₂.apply_symm_apply]; rfl
            exact hz _ (Fin.ext rfl)
          map_rel_iff' := fun {a b} ↦ by
            change iso₂ a.castSucc ≤ iso₂ b.castSucc ↔ a ≤ b
            exact iso₂.le_iff_le.trans Fin.castSucc_le_castSucc_iff }
      have ih := permProdLR_split_subtypes hemb₁ hemb₂ hdisj P' g' g₁' g₂'
        (fun i hi ↦ hg₁ i.castSucc hi) (fun i hi ↦ hg₂ i.castSucc hi) iso₁' iso₂'
      have hfn₁ : g₁ ∘ iso₁ = g₁' ∘ iso₁' :=
        funext fun k ↦ congrArg g₁ (Subtype.ext (Fin.ext rfl))
      have hfn₂ : (fun i : Fin d₂ ↦ (g₂ ∘ iso₂) i.castSucc) = g₂' ∘ iso₂' :=
        funext fun k ↦ congrArg g₂ (Subtype.ext (Fin.ext rfl))
      rw [ih, hg₂ (Fin.last m) hlast, permProdLR_succ_right (g₂ ∘ iso₂),
        Function.comp_apply, htop₂, hfn₁, hfn₂, liftPerm_mul, ← mul_assoc,
        liftPerm_comm hemb₂ hemb₁ (fun j i h ↦ hdisj i j h.symm), mul_assoc]

/-! ### 4. Bridge Lemma for Trees and `ccwLt` Monotonicity -/

/-- Any strictly monotone embedding `emb : Fin (m + 1) → Fin (n + 1)` preserves `ccwLt` on distinct
neighbors. -/
theorem ccwLt_strictMono {m n : ℕ} {emb : Fin (m + 1) → Fin (n + 1)} (hemb : StrictMono emb)
    {v w₁ w₂ : Fin (m + 1)} (hw₁ : w₁ ≠ v) (hw₂ : w₂ ≠ v) :
    ccwLt (emb v) (emb w₁) (emb w₂) ↔ ccwLt v w₁ w₂ := by
  rw [ccwLt_iff_of_ne (hemb.injective.ne hw₁) (hemb.injective.ne hw₂), ccwLt_iff_of_ne hw₁ hw₂]
  simp only [hemb.lt_iff_lt]

/-- Bridge-crossing parity along walks and simple paths: if `s(a, b)` (`a ∈ U`, `b ∉ U`) is the
unique edge crossing between `U` and `Uᶜ`, any walk avoiding `s(a, b)` stays on one side of `U`,
and any simple path traversing `s(a, b)` has endpoints on opposite sides of `U`. -/
theorem walk_same_side_of_notMem_bridge {V : Type*} {G : SimpleGraph V} {U : Set V}
    {a b : V} (ha : a ∈ U) (hb : b ∉ U)
    (hbridge : ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ≠ s(a, b) → (x ∈ U ↔ y ∈ U)) :
    ∀ {x y : V} (p : G.Walk x y),
      (s(a, b) ∉ p.edges → (x ∈ U ↔ y ∈ U)) ∧
        (p.IsPath → s(a, b) ∈ p.edges → ¬ (x ∈ U ↔ y ∈ U))
  | _, _, .nil => ⟨fun _ ↦ Iff.rfl, fun _ h ↦ nomatch h⟩
  | x, y, .cons (v := w) hxw rest => by
    obtain ⟨ih_out, ih_in⟩ := walk_same_side_of_notMem_bridge ha hb hbridge rest
    refine ⟨fun hnot ↦ ?_, fun hp hmem ↦ ?_⟩
    · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
      exact (hbridge hxw (Ne.symm hnot.1)).trans (ih_out hnot.2)
    · have hnd := List.nodup_cons.mp hp.edges_nodup
      have hp_rest : rest.IsPath := hp.of_cons
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      by_cases heq : s(x, w) = s(a, b)
      · have hnot_rest : s(a, b) ∉ rest.edges := heq ▸ hnd.1
        have hwy : w ∈ U ↔ y ∈ U := ih_out hnot_rest
        have hxw_diff : ¬ (x ∈ U ↔ w ∈ U) := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        tauto
      · have hin_rest : s(a, b) ∈ rest.edges := hmem.resolve_left (Ne.symm heq)
        have hxw_same : x ∈ U ↔ w ∈ U := hbridge hxw heq
        have hwy_diff : ¬ (w ∈ U ↔ y ∈ U) := ih_in hp_rest hin_rest
        tauto

/-- Gluing two trees `G.comap emb₁` (on `U`) and `G.comap emb₂` (on `Uᶜ`) across a single bridge
edge `s(a, b)` (`a ∈ U`, `b ∉ U`) produces a tree `G`. -/
theorem isTree_glue_bridge {V : Type*} {G : SimpleGraph V} {U : Set V}
    {a b : V} (hab : G.Adj a b) (ha : a ∈ U) (hb : b ∉ U)
    (hbridge : ∀ ⦃x y : V⦄, G.Adj x y → s(x, y) ≠ s(a, b) → (x ∈ U ↔ y ∈ U))
    {V₁ V₂ : Type*} {emb₁ : V₁ → V} {emb₂ : V₂ → V}
    (h₁ : Function.Injective emb₁) (h₂ : Function.Injective emb₂)
    (hr₁ : Set.range emb₁ = U) (hr₂ : Set.range emb₂ = Uᶜ)
    (hT₁ : (G.comap emb₁).IsTree) (hT₂ : (G.comap emb₂).IsTree) : G.IsTree := by
  obtain ⟨k_a, hka⟩ : a ∈ Set.range emb₁ := hr₁.symm ▸ ha
  obtain ⟨k_b, hkb⟩ : b ∈ Set.range emb₂ := hr₂.symm ▸ (hb : b ∈ Uᶜ)
  have : Nonempty V := ⟨a⟩
  have hreach₁ : ∀ i j : V₁, G.Reachable (emb₁ i) (emb₁ j) := fun i j ↦
    (hT₁.connected i j).map ⟨emb₁, fun h ↦ h⟩
  have hreach₂ : ∀ i j : V₂, G.Reachable (emb₂ i) (emb₂ j) := fun i j ↦
    (hT₂.connected i j).map ⟨emb₂, fun h ↦ h⟩
  have hconn : G.Connected := ⟨fun x y ↦ by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · obtain ⟨ix, rfl⟩ : x ∈ Set.range emb₁ := hr₁.symm ▸ hx
      obtain ⟨iy, rfl⟩ : y ∈ Set.range emb₁ := hr₁.symm ▸ hy
      exact hreach₁ ix iy
    · obtain ⟨ix, rfl⟩ : x ∈ Set.range emb₁ := hr₁.symm ▸ hx
      obtain ⟨iy, rfl⟩ : y ∈ Set.range emb₂ := hr₂.symm ▸ (hy : y ∈ Uᶜ)
      exact (hreach₁ ix k_a).trans ((hka.symm ▸ hkb.symm ▸ hab.reachable).trans (hreach₂ k_b iy))
    · obtain ⟨ix, rfl⟩ : x ∈ Set.range emb₂ := hr₂.symm ▸ (hx : x ∈ Uᶜ)
      obtain ⟨iy, rfl⟩ : y ∈ Set.range emb₁ := hr₁.symm ▸ hy
      exact (hreach₂ ix k_b).trans ((hkb.symm ▸ hka.symm ▸ hab.symm.reachable).trans
        (hreach₁ k_a iy))
    · obtain ⟨ix, rfl⟩ : x ∈ Set.range emb₂ := hr₂.symm ▸ (hx : x ∈ Uᶜ)
      obtain ⟨iy, rfl⟩ : y ∈ Set.range emb₂ := hr₂.symm ▸ (hy : y ∈ Uᶜ)
      exact hreach₂ ix iy⟩
  refine ⟨hconn, fun x c hc ↦ ?_⟩
  by_cases hmem : s(a, b) ∈ c.edges
  · cases c with
    | nil => simp at hmem
    | @cons _ y _ hxy p =>
      by_cases heq : s(x, y) = s(a, b)
      · have hnot_p : s(a, b) ∉ p.edges := by
          have hnd := List.nodup_cons.mp hc.edges_nodup
          exact heq ▸ hnd.1
        have hsame := (walk_same_side_of_notMem_bridge ha hb hbridge p).1 hnot_p
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      · have hp_path : p.IsPath := ((SimpleGraph.Walk.cons_isCycle_iff p hxy).mp hc).1
        have hin_p : s(a, b) ∈ p.edges := by
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
          exact hmem.resolve_left (Ne.symm heq)
        have hdiff := (walk_same_side_of_notMem_bridge ha hb hbridge p).2 hp_path hin_p
        have hsame := hbridge hxy heq
        tauto
  · let hom₁ : G.comap emb₁ →g G := ⟨emb₁, fun h ↦ h⟩
    let hom₂ : G.comap emb₂ →g G := ⟨emb₂, fun h ↦ h⟩
    have lift₁ : ∀ {u v : V} (w : G.Walk u v), s(a, b) ∉ w.edges →
        ∀ (iu iv : V₁) (hiu : emb₁ iu = u) (hiv : emb₁ iv = v),
        ∃ w₁ : (G.comap emb₁).Walk iu iv, w₁.map hom₁ = w.copy hiu.symm hiv.symm := by
      intro u v w
      induction w with
      | nil =>
        intro _ iu iv hiu hiv
        cases h₁ (hiu.trans hiv.symm)
        cases hiu
        exact ⟨.nil, rfl⟩
      | @cons u z v huz rest ih =>
        intro hnot iu iv hiu hiv
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
        have hz : z ∈ Set.range emb₁ :=
          hr₁.symm ▸ (hbridge huz (Ne.symm hnot.1)).mp (hr₁ ▸ ⟨iu, hiu⟩)
        obtain ⟨iz, hiz⟩ := hz
        obtain ⟨w₁, hw₁⟩ := ih hnot.2 iz iv hiz hiv
        have hadj₁ : (G.comap emb₁).Adj iu iz := by change G.Adj _ _; rwa [hiu, hiz]
        refine ⟨.cons hadj₁ w₁, ?_⟩
        cases hiu; cases hiz; cases hiv
        rw [SimpleGraph.Walk.map_cons, hw₁]; rfl
    have lift₂ : ∀ {u v : V} (w : G.Walk u v), s(a, b) ∉ w.edges →
        ∀ (iu iv : V₂) (hiu : emb₂ iu = u) (hiv : emb₂ iv = v),
        ∃ w₂ : (G.comap emb₂).Walk iu iv, w₂.map hom₂ = w.copy hiu.symm hiv.symm := by
      intro u v w
      induction w with
      | nil =>
        intro _ iu iv hiu hiv
        cases h₂ (hiu.trans hiv.symm)
        cases hiu
        exact ⟨.nil, rfl⟩
      | @cons u z v huz rest ih =>
        intro hnot iu iv hiu hiv
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
        have hu_not : u ∉ U := by
          have hu_c : u ∈ Uᶜ := hr₂ ▸ ⟨iu, hiu⟩
          exact hu_c
        have hz_not : z ∉ U := mt (hbridge huz (Ne.symm hnot.1)).mpr hu_not
        have hz : z ∈ Set.range emb₂ := hr₂.symm ▸ (hz_not : z ∈ Uᶜ)
        obtain ⟨iz, hiz⟩ := hz
        obtain ⟨w₂, hw₂⟩ := ih hnot.2 iz iv hiz hiv
        have hadj₂ : (G.comap emb₂).Adj iu iz := by change G.Adj _ _; rwa [hiu, hiz]
        refine ⟨.cons hadj₂ w₂, ?_⟩
        cases hiu; cases hiz; cases hiv
        rw [SimpleGraph.Walk.map_cons, hw₂]; rfl
    by_cases hx : x ∈ U
    · obtain ⟨ix, hix⟩ : x ∈ Set.range emb₁ := hr₁.symm ▸ hx
      obtain ⟨w₁, hw₁⟩ := lift₁ c hmem ix ix hix hix
      cases hix
      have hc' : (w₁.map hom₁).IsCycle := by simpa [hw₁] using hc
      exact hT₁.isAcyclic w₁ ((SimpleGraph.Walk.isCycle_map_iff_of_injective h₁).mp hc')
    · obtain ⟨ix, hix⟩ : x ∈ Set.range emb₂ := hr₂.symm ▸ (hx : x ∈ Uᶜ)
      obtain ⟨w₂, hw₂⟩ := lift₂ c hmem ix ix hix hix
      cases hix
      have hc' : (w₂.map hom₂).IsCycle := by simpa [hw₂] using hc
      exact hT₂.isAcyclic w₂ ((SimpleGraph.Walk.isCycle_map_iff_of_injective h₂).mp hc')

end Papers.arxiv_2110_13906
