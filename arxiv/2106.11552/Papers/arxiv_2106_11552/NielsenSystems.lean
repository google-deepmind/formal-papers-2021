module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import PaperLib.GroupTheory.FreeGroup.CentralTree
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Nielsen Systems and Free-Group Cancellation

Formalizes Section 4 (Nielsen systems of generators, cancellation bounds, the counterexample for the
literal Section 4 second condition, the Nielsen cancellation invariant, and free-basis injectivity)
of Darbinyan, Grigorchuk, and Shaikh (`arXiv:2106.11552v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_11552

open FreeGroup
open scoped Pointwise

/-! ### Section 4: Nielsen Systems and Cancellation Properties -/

section NielsenSystem

section Defs

variable {α : Type*} [DecidableEq α]

/-- Number of cancelled letters (counted in reduced words of both factors, i.e., twice the
common prefix length of `u⁻¹.toWord` and `v.toWord`) when multiplying `u` and `v`. -/
def cancelCount (u v : FreeGroup α) : ℕ :=
  FreeGroup.norm u + FreeGroup.norm v - FreeGroup.norm (u * v)

/-- Definitional formula for `cancelCount`. -/
theorem cancelCount_def (u v : FreeGroup α) :
    cancelCount u v = FreeGroup.norm u + FreeGroup.norm v - FreeGroup.norm (u * v) := by
  rfl

@[simp]
theorem cancelCount_eq_two_mul_lcp (u v : FreeGroup α) :
    cancelCount u v = 2 * FreeGroup.lcp u⁻¹ v := by
  have h := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h
  rw [cancelCount_def]
  omega

theorem cancelCount_le_left_of_le {u v : FreeGroup α}
    (h : FreeGroup.norm v ≤ FreeGroup.norm (u * v)) :
    cancelCount u v ≤ FreeGroup.norm u := by
  have h2 := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h2
  rw [cancelCount_eq_two_mul_lcp]
  omega

theorem cancelCount_le_right_of_le {u v : FreeGroup α}
    (h : FreeGroup.norm u ≤ FreeGroup.norm (u * v)) :
    cancelCount u v ≤ FreeGroup.norm v := by
  have h2 := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h2
  rw [cancelCount_eq_two_mul_lcp]
  omega

theorem cancelCount_eq_norm_sub_left {u v : FreeGroup α}
    (h : FreeGroup.norm u ≤ FreeGroup.norm (u * v)) :
    FreeGroup.norm (u * v) = FreeGroup.norm u + (FreeGroup.norm v - cancelCount u v) := by
  have h2 := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h2
  rw [cancelCount_eq_two_mul_lcp]
  omega

theorem lcp_le_half_left_of_le {u v : FreeGroup α}
    (h : FreeGroup.norm v ≤ FreeGroup.norm (u * v)) :
    2 * FreeGroup.lcp u⁻¹ v ≤ FreeGroup.norm u := by
  have h2 := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h2
  omega

theorem lcp_le_half_right_of_le {u v : FreeGroup α}
    (h : FreeGroup.norm u ≤ FreeGroup.norm (u * v)) :
    2 * FreeGroup.lcp u⁻¹ v ≤ FreeGroup.norm v := by
  have h2 := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h2
  omega

theorem norm_mul_add_cancelCount (u v : FreeGroup α) :
    FreeGroup.norm (u * v) + cancelCount u v = FreeGroup.norm u + FreeGroup.norm v := by
  have h := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h
  rw [cancelCount_eq_two_mul_lcp]
  exact h

end Defs

section Props

variable {α : Type*}

/-- Symmetric closure `S ∪ S⁻¹` of a set of free group elements. -/
def symmSet (S : Set (FreeGroup α)) : Set (FreeGroup α) := S ∪ S⁻¹

/-- Definitional formula for `symmSet`. -/
theorem symmSet_def (S : Set (FreeGroup α)) : symmSet S = S ∪ S⁻¹ := by rfl

@[simp]
theorem mem_symmSet_iff {S : Set (FreeGroup α)} {u : FreeGroup α} :
    u ∈ symmSet S ↔ u ∈ S ∨ u⁻¹ ∈ S := by rfl

theorem inv_mem_symmSet_iff {S : Set (FreeGroup α)} {u : FreeGroup α} :
    u⁻¹ ∈ symmSet S ↔ u ∈ symmSet S := by
  simp [or_comm]

variable [DecidableEq α]

/-- First Nielsen property: `1 ∉ S`, and in any non-cancelling product `u * v` of elements from
`S ∪ S⁻¹`, at most half of either factor cancels (`|u * v| ≥ |u|` and `|u * v| ≥ |v|`). -/
def HasNielsenProperty₁ (S : Set (FreeGroup α)) : Prop :=
  (1 : FreeGroup α) ∉ S ∧
    ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, u ≠ v⁻¹ →
      FreeGroup.norm u ≤ FreeGroup.norm (u * v) ∧
        FreeGroup.norm v ≤ FreeGroup.norm (u * v)

/-- Definitional formula for `HasNielsenProperty₁`. -/
theorem hasNielsenProperty₁_def (S : Set (FreeGroup α)) :
    HasNielsenProperty₁ S =
      ((1 : FreeGroup α) ∉ S ∧
        ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, u ≠ v⁻¹ →
          FreeGroup.norm u ≤ FreeGroup.norm (u * v) ∧
            FreeGroup.norm v ≤ FreeGroup.norm (u * v)) := by rfl

@[simp]
theorem hasNielsenProperty₁_iff (S : Set (FreeGroup α)) :
    HasNielsenProperty₁ S ↔
      (1 : FreeGroup α) ∉ S ∧
        ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, u ≠ v⁻¹ →
          FreeGroup.norm u ≤ FreeGroup.norm (u * v) ∧
            FreeGroup.norm v ≤ FreeGroup.norm (u * v) := by rfl

/-- Second Nielsen property: for any three consecutive non-cancelling factors `u, v, w ∈ S ∪ S⁻¹`
(`u ≠ v⁻¹` and `v ≠ w⁻¹`), at least one letter of `v` survives in `u * v * w`. -/
def HasNielsenProperty₂ (S : Set (FreeGroup α)) : Prop :=
  ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, ∀ w ∈ symmSet S,
    u ≠ v⁻¹ → v ≠ w⁻¹ →
      (FreeGroup.norm u : ℤ) + FreeGroup.norm w - FreeGroup.norm v <
        FreeGroup.norm (u * v * w)

/-- Definitional formula for `HasNielsenProperty₂`. -/
theorem hasNielsenProperty₂_def (S : Set (FreeGroup α)) :
    HasNielsenProperty₂ S =
      (∀ u ∈ symmSet S, ∀ v ∈ symmSet S, ∀ w ∈ symmSet S,
        u ≠ v⁻¹ → v ≠ w⁻¹ →
          (FreeGroup.norm u : ℤ) + FreeGroup.norm w - FreeGroup.norm v <
            FreeGroup.norm (u * v * w)) := by rfl

@[simp]
theorem hasNielsenProperty₂_iff (S : Set (FreeGroup α)) :
    HasNielsenProperty₂ S ↔
      ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, ∀ w ∈ symmSet S,
        u ≠ v⁻¹ → v ≠ w⁻¹ →
          (FreeGroup.norm u : ℤ) + FreeGroup.norm w - FreeGroup.norm v <
            FreeGroup.norm (u * v * w) := by rfl

/-- A set `S ⊆ FreeGroup α` is a Nielsen system if it satisfies `HasNielsenProperty₁` and
`HasNielsenProperty₂`. -/
def IsNielsenSystem (S : Set (FreeGroup α)) : Prop :=
  HasNielsenProperty₁ S ∧ HasNielsenProperty₂ S

/-- Definitional formula for `IsNielsenSystem`. -/
theorem isNielsenSystem_def (S : Set (FreeGroup α)) :
    IsNielsenSystem S = (HasNielsenProperty₁ S ∧ HasNielsenProperty₂ S) := by rfl

@[simp]
theorem isNielsenSystem_iff (S : Set (FreeGroup α)) :
    IsNielsenSystem S ↔ HasNielsenProperty₁ S ∧ HasNielsenProperty₂ S := by rfl

/-- Literal condition printed in §4 (line 343) of the source paper, which wrote `u ≠ w⁻¹` and
`v ≠ w⁻¹` instead of `u ≠ v⁻¹` and `v ≠ w⁻¹`. -/
def LiteralNielsenTwoCond (S : Set (FreeGroup α)) : Prop :=
  ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, ∀ w ∈ symmSet S,
    u ≠ w⁻¹ → v ≠ w⁻¹ →
      (FreeGroup.norm u : ℤ) + FreeGroup.norm w - FreeGroup.norm v <
        FreeGroup.norm (u * v * w)

/-- Definitional formula for `LiteralNielsenTwoCond`. -/
theorem literalNielsenTwoCond_def (S : Set (FreeGroup α)) :
    LiteralNielsenTwoCond S =
      (∀ u ∈ symmSet S, ∀ v ∈ symmSet S, ∀ w ∈ symmSet S,
        u ≠ w⁻¹ → v ≠ w⁻¹ →
          (FreeGroup.norm u : ℤ) + FreeGroup.norm w - FreeGroup.norm v <
            FreeGroup.norm (u * v * w)) := by rfl

@[simp]
theorem literalNielsenTwoCond_iff (S : Set (FreeGroup α)) :
    LiteralNielsenTwoCond S ↔
      ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, ∀ w ∈ symmSet S,
        u ≠ w⁻¹ → v ≠ w⁻¹ →
          (FreeGroup.norm u : ℤ) + FreeGroup.norm w - FreeGroup.norm v <
            FreeGroup.norm (u * v * w) := by rfl

/-- **Formalization Note #3**: The standard basis `S = {of 0, of 1}` of `F₂` is a genuine
Nielsen system, yet fails `LiteralNielsenTwoCond` for `u = of 0`, `v = (of 0)⁻¹`, `w = of 1`,
because `u ≠ w⁻¹` and `v ≠ w⁻¹` hold while `u * v * w = w` has length `1 = |u| + |w| - |v|`. -/
theorem erratum_nielsen2_counterexample :
    let S : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0, FreeGroup.of 1}
    IsNielsenSystem S ∧ ¬ LiteralNielsenTwoCond S := by
  intro S
  have h1S : (1 : FreeGroup (Fin 2)) ∉ S := by
    rintro (h | h) <;> exact (FreeGroup.one_ne_of _ h).elim
  have hsymm : ∀ x ∈ symmSet S, ∃ p : Fin 2 × Bool,
      x = FreeGroup.signedElem (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) p := by
    intro x hx
    rw [mem_symmSet_iff] at hx
    rcases hx with (rfl | rfl) | (h | h)
    · exact ⟨(0, true), rfl⟩
    · exact ⟨(1, true), rfl⟩
    · exact ⟨(0, false), (inv_eq_iff_eq_inv.mp h)⟩
    · exact ⟨(1, false), (inv_eq_iff_eq_inv.mp h)⟩
  have hctp : FreeGroup.HasCentralTreeProperty (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) :=
    FreeGroup.hasCentralTreeProperty_of
  have hlcp0 : ∀ p q : Fin 2 × Bool, p ≠ q →
      FreeGroup.lcp (FreeGroup.signedElem FreeGroup.of p)
        (FreeGroup.signedElem FreeGroup.of q) = 0 := by
    intro p q hpq
    have hlt := hctp p q hpq
    simp only [FreeGroup.toWord_of, List.length_singleton, min_self] at hlt
    omega
  have hnorm1 : ∀ x ∈ symmSet S, FreeGroup.norm x = 1 := by
    intro x hx
    obtain ⟨p, rfl⟩ := hsymm x hx
    simp [FreeGroup.norm_signedElem]
  have hnorm2 : ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, u ≠ v⁻¹ →
      FreeGroup.norm (u * v) = 2 := by
    intro u hu v hv huv
    obtain ⟨p, rfl⟩ := hsymm u hu
    obtain ⟨q, rfl⟩ := hsymm v hv
    have hpq : (p.1, !p.2) ≠ q := by
      intro h
      apply huv
      rw [← h, FreeGroup.signedElem_inv]
      cases p
      simp [Bool.not_not]
    have hmul := FreeGroup.norm_inv_mul_add_two_mul_lcp
      (FreeGroup.signedElem FreeGroup.of (p.1, !p.2))
      (FreeGroup.signedElem FreeGroup.of q)
    rw [hlcp0 _ _ hpq, ← FreeGroup.signedElem_inv, inv_inv] at hmul
    simpa [FreeGroup.norm_signedElem] using hmul
  have hnorm3 : ∀ u ∈ symmSet S, ∀ v ∈ symmSet S, ∀ w ∈ symmSet S,
      u ≠ v⁻¹ → v ≠ w⁻¹ → FreeGroup.norm (u * v * w) = 3 := by
    intro u hu v hv w hw huv hvw
    obtain ⟨p, rfl⟩ := hsymm u hu
    obtain ⟨q, rfl⟩ := hsymm v hv
    obtain ⟨r, rfl⟩ := hsymm w hw
    have hpq : (p.1, !p.2) ≠ q := by
      intro h
      apply huv
      rw [← h, FreeGroup.signedElem_inv]
      cases p
      simp [Bool.not_not]
    have hqr : (q.1, !q.2) ≠ r := by
      intro h
      apply hvw
      rw [← h, FreeGroup.signedElem_inv]
      cases q
      simp [Bool.not_not]
    have hword : ∀ s : Fin 2 × Bool,
        (FreeGroup.signedElem (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) s).toWord = [s] := by
      rintro ⟨i, _ | _⟩ <;>
        simp [FreeGroup.signedElem_true, FreeGroup.signedElem_false, FreeGroup.invRev]
    have h1 : FreeGroup.lcp (FreeGroup.signedElem FreeGroup.of p)⁻¹
        (FreeGroup.signedElem FreeGroup.of q) = 0 := by
      rw [FreeGroup.signedElem_inv]; exact hlcp0 _ _ hpq
    have huv_word : (FreeGroup.signedElem FreeGroup.of p *
        FreeGroup.signedElem FreeGroup.of q).toWord = [p, q] := by
      rw [FreeGroup.toWord_mul_eq_take_append_drop, h1]
      simp [hword]
    have h2 : FreeGroup.lcp (FreeGroup.signedElem FreeGroup.of p *
        FreeGroup.signedElem FreeGroup.of q)⁻¹
        (FreeGroup.signedElem FreeGroup.of r) = 0 := by
      by_contra hne
      have h1le : 1 ≤ FreeGroup.lcp (FreeGroup.signedElem FreeGroup.of p *
          FreeGroup.signedElem FreeGroup.of q)⁻¹
          (FreeGroup.signedElem FreeGroup.of r) := Nat.pos_of_ne_zero hne
      obtain ⟨_, _, htake⟩ := FreeGroup.le_lcp_iff.mp h1le
      rw [FreeGroup.toWord_inv, huv_word] at htake
      simp only [FreeGroup.invRev, List.reverse_cons, List.reverse_nil, List.map_cons,
        List.map_nil, List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero,
        hword, List.cons.injEq, and_true] at htake
      exact hqr (Prod.ext (congrArg Prod.fst htake) (congrArg Prod.snd htake))
    have hmul := FreeGroup.norm_inv_mul_add_two_mul_lcp
      ((FreeGroup.signedElem FreeGroup.of p * FreeGroup.signedElem FreeGroup.of q)⁻¹)
      (FreeGroup.signedElem FreeGroup.of r)
    rw [h2, inv_inv, mul_zero, add_zero] at hmul
    have huv_norm : FreeGroup.norm (FreeGroup.signedElem FreeGroup.of p *
        FreeGroup.signedElem FreeGroup.of q) = 2 := by
      rw [FreeGroup.norm, huv_word]
      rfl
    have hinv_norm : FreeGroup.norm ((FreeGroup.signedElem FreeGroup.of p *
        FreeGroup.signedElem FreeGroup.of q)⁻¹) = 2 := by
      rw [FreeGroup.norm_inv_eq, huv_norm]
    rw [hinv_norm, FreeGroup.norm_signedElem, FreeGroup.norm_of] at hmul
    exact hmul
  rw [isNielsenSystem_iff, hasNielsenProperty₁_iff, hasNielsenProperty₂_iff,
    literalNielsenTwoCond_iff]
  refine ⟨⟨⟨h1S, ?_⟩, ?_⟩, ?_⟩
  · intro u hu v hv huv
    rw [hnorm2 u hu v hv huv, hnorm1 u hu, hnorm1 v hv]
    omega
  · intro u hu v hv w hw huv hvw
    rw [hnorm3 u hu v hv w hw huv hvw, hnorm1 u hu, hnorm1 v hv, hnorm1 w hw]
    omega
  · intro hlit
    have hu : FreeGroup.of (0 : Fin 2) ∈ symmSet S := Or.inl (Or.inl rfl)
    have hv : (FreeGroup.of (0 : Fin 2))⁻¹ ∈ symmSet S := Or.inr (by simp [S])
    have hw : FreeGroup.of (1 : Fin 2) ∈ symmSet S := Or.inl (Or.inr rfl)
    have huw : FreeGroup.of (0 : Fin 2) ≠ (FreeGroup.of (1 : Fin 2))⁻¹ := by
      intro h
      have h' := congrArg FreeGroup.toWord h
      simp [FreeGroup.toWord_inv, FreeGroup.invRev] at h'
    have hvw : (FreeGroup.of (0 : Fin 2))⁻¹ ≠ (FreeGroup.of (1 : Fin 2))⁻¹ := by
      intro h
      exact Fin.zero_ne_one (FreeGroup.of_injective (inv_injective h))
    have hbad := hlit _ hu _ hv _ hw huw hvw
    simp at hbad

end Props

section CancellationAndBasis

section ListDefs

variable {α : Type*}

/-- An `S`-reduced list of factors from `S ∪ S⁻¹` is one where every element lies in `symmSet S`
and no two consecutive factors are mutual inverses. -/
def IsReducedNielsenList (S : Set (FreeGroup α)) (l : List (FreeGroup α)) : Prop :=
  (∀ u ∈ l, u ∈ symmSet S) ∧ l.IsChain fun u v ↦ u ≠ v⁻¹

/-- Definitional formula for `IsReducedNielsenList`. -/
theorem isReducedNielsenList_def (S : Set (FreeGroup α)) (l : List (FreeGroup α)) :
    IsReducedNielsenList S l =
      ((∀ u ∈ l, u ∈ symmSet S) ∧ l.IsChain fun u v ↦ u ≠ v⁻¹) := by rfl

@[simp]
theorem isReducedNielsenList_nil (S : Set (FreeGroup α)) :
    IsReducedNielsenList S [] := ⟨fun _ h ↦ by simp at h, List.IsChain.nil⟩

@[simp]
theorem isReducedNielsenList_singleton {S : Set (FreeGroup α)} {u : FreeGroup α} :
    IsReducedNielsenList S [u] ↔ u ∈ symmSet S := by
  simp [isReducedNielsenList_def]

theorem isReducedNielsenList_cons {S : Set (FreeGroup α)} {u : FreeGroup α}
    {l : List (FreeGroup α)} :
    IsReducedNielsenList S (u :: l) ↔
      u ∈ symmSet S ∧ IsReducedNielsenList S l ∧ ∀ v ∈ l.head?, u ≠ v⁻¹ := by
  simp only [isReducedNielsenList_def, List.mem_cons, forall_eq_or_imp, List.isChain_cons]
  exact ⟨fun ⟨⟨hu, hl⟩, hhead, hch⟩ ↦ ⟨hu, ⟨hl, hch⟩, hhead⟩,
    fun ⟨hu, ⟨hl, hch⟩, hhead⟩ ↦ ⟨⟨hu, hl⟩, hhead, hch⟩⟩

theorem isReducedNielsenList_cons_cons {S : Set (FreeGroup α)} {u v : FreeGroup α}
    {l : List (FreeGroup α)} :
    IsReducedNielsenList S (u :: v :: l) ↔
      u ∈ symmSet S ∧ u ≠ v⁻¹ ∧ IsReducedNielsenList S (v :: l) := by
  simp only [isReducedNielsenList_def, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  exact ⟨fun ⟨⟨hu, hv⟩, hne, hch⟩ ↦ ⟨hu, hne, hv, hch⟩,
    fun ⟨hu, hne, hv, hch⟩ ↦ ⟨⟨hu, hv⟩, hne, hch⟩⟩

theorem isReducedNielsenList_append_singleton {S : Set (FreeGroup α)}
    {l : List (FreeGroup α)} {v : FreeGroup α} :
    IsReducedNielsenList S (l ++ [v]) ↔
      IsReducedNielsenList S l ∧ v ∈ symmSet S ∧ ∀ u ∈ l.getLast?, u ≠ v⁻¹ := by
  simp only [isReducedNielsenList_def, List.mem_append, List.mem_singleton,
    List.isChain_append, List.isChain_singleton, List.head?_singleton,
    Option.mem_def, Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨hmem, hch, -, hlast⟩
    exact ⟨⟨fun u hu ↦ hmem u (Or.inl hu), hch⟩, hmem v (Or.inr rfl), hlast⟩
  · rintro ⟨⟨hmem, hch⟩, hv, hlast⟩
    refine ⟨fun u hu ↦ ?_, hch, trivial, hlast⟩
    rcases hu with hu | rfl
    exacts [hmem u hu, hv]

theorem isReducedNielsenList_map_signedElem {ι : Type*} {S : Set (FreeGroup α)}
    (w : ι → FreeGroup α) (hw_mem : ∀ i, w i ∈ S)
    (hw_inj : Function.Injective w) (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹)
    {L : List (ι × Bool)} (hL : FreeGroup.IsReduced L) :
    IsReducedNielsenList S (L.map (FreeGroup.signedElem w)) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [List.mem_map] at hu
    obtain ⟨p, _, rfl⟩ := hu
    rcases p with ⟨i, _ | _⟩
    · exact Or.inr (by simpa using hw_mem i)
    · exact Or.inl (hw_mem i)
  · induction L with
    | nil => exact List.IsChain.nil
    | cons p L ih =>
      cases L with
      | nil => simp
      | cons q L' =>
        have hL' : FreeGroup.IsReduced (q :: L') :=
          hL.infix (List.suffix_cons p (q :: L')).isInfix
        have hpq : q ≠ (p.1, !p.2) := FreeGroup.ne_inv_of_isReduced_cons_cons hL
        have hne : FreeGroup.signedElem w p ≠ (FreeGroup.signedElem w q)⁻¹ := by
          intro h
          rw [FreeGroup.signedElem_inv] at h
          rcases p with ⟨i, _ | _⟩ <;> rcases q with ⟨j, _ | _⟩ <;>
            simp only [Bool.not_false, Bool.not_true, FreeGroup.signedElem_true,
              FreeGroup.signedElem_false] at h
          · exact hw_ninv i j (by rw [← h, inv_inv])
          · exact hpq (Prod.ext (hw_inj (inv_injective h)).symm rfl)
          · exact hpq (Prod.ext (hw_inj h).symm rfl)
          · exact hw_ninv i j h
        rw [List.map_cons, List.map_cons]
        exact List.IsChain.cons_cons hne (ih hL')

private lemma take_invRev_eq_invRev_drop {l : List (α × Bool)} {k : ℕ} :
    (FreeGroup.invRev l).take k = FreeGroup.invRev (l.drop (l.length - k)) := by
  simp [FreeGroup.invRev, List.take_reverse, List.map_drop]

end ListDefs

section MetricProofs

variable {α : Type*} [DecidableEq α]

theorem symmSet_pos_norm {S : Set (FreeGroup α)} (hS : HasNielsenProperty₁ S)
    {u : FreeGroup α} (hu : u ∈ symmSet S) : 0 < FreeGroup.norm u := by
  by_contra h0
  have hzero : FreeGroup.norm u = 0 := by omega
  have hu1 : u = 1 := FreeGroup.norm_eq_zero.mp hzero
  rw [hasNielsenProperty₁_iff] at hS
  rw [mem_symmSet_iff] at hu
  rcases hu with h | h
  · exact hS.1 (hu1 ▸ h)
  · exact hS.1 (by simpa [hu1] using h)

/-- If a suffix of length `k` of `u.toWord` is also a suffix of `x.toWord`, and `lcp u⁻¹ v < k`,
then `lcp x⁻¹ v = lcp u⁻¹ v`. -/
theorem lcp_inv_mul_eq_of_suffix {x u v : FreeGroup α} {k : ℕ}
    (hk : k ≤ FreeGroup.norm u)
    (hsuf : u.toWord.drop (u.toWord.length - k) <:+ x.toWord)
    (hlcp_lt : FreeGroup.lcp u⁻¹ v < k) :
    FreeGroup.lcp x⁻¹ v = FreeGroup.lcp u⁻¹ v := by
  set c := FreeGroup.lcp u⁻¹ v
  have hc_le_u : c ≤ u⁻¹.toWord.length := FreeGroup.lcp_le_length_left u⁻¹ v
  have hc_le_v : c ≤ v.toWord.length := FreeGroup.lcp_le_length_right u⁻¹ v
  have htake_uv : u⁻¹.toWord.take c = v.toWord.take c := FreeGroup.take_lcp_eq u⁻¹ v
  obtain ⟨p, hp⟩ := hsuf
  have hinv_x : x⁻¹.toWord = FreeGroup.invRev (u.toWord.drop (u.toWord.length - k)) ++
      FreeGroup.invRev p := by
    rw [FreeGroup.toWord_inv, ← hp, FreeGroup.invRev_append]
  have hpref_len : (FreeGroup.invRev (u.toWord.drop (u.toWord.length - k))).length = k := by
    rw [FreeGroup.invRev_length, List.length_drop]
    have hnorm : u.toWord.length = FreeGroup.norm u := rfl
    omega
  have hpref_eq : FreeGroup.invRev (u.toWord.drop (u.toWord.length - k)) = u⁻¹.toWord.take k := by
    rw [FreeGroup.toWord_inv, take_invRev_eq_invRev_drop]
  have hle_c : c ≤ FreeGroup.lcp x⁻¹ v := by
    rw [FreeGroup.le_lcp_iff]
    have hc_le_x : c ≤ x⁻¹.toWord.length := by
      rw [hinv_x, List.length_append, hpref_len]
      omega
    refine ⟨hc_le_x, hc_le_v, ?_⟩
    rw [hinv_x, List.take_append_of_le_length (by rw [hpref_len]; omega), hpref_eq,
      List.take_take, Nat.min_eq_left (by omega)]
    exact htake_uv
  have hnot : ¬ c + 1 ≤ FreeGroup.lcp x⁻¹ v := by
    intro hle
    obtain ⟨_, hc1_v, htake_xv⟩ := FreeGroup.le_lcp_iff.mp hle
    have hc1_u : c + 1 ≤ u⁻¹.toWord.length := by
      rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
      have hnorm : u.toWord.length = FreeGroup.norm u := rfl
      omega
    have htake_xu : x⁻¹.toWord.take (c + 1) = u⁻¹.toWord.take (c + 1) := by
      rw [hinv_x, List.take_append_of_le_length (by rw [hpref_len]; omega), hpref_eq,
        List.take_take, Nat.min_eq_left (by omega)]
    exact absurd (FreeGroup.le_lcp_iff.mpr ⟨hc1_u, hc1_v, htake_xu.symm.trans htake_xv⟩)
      (by omega)
  omega

/-- When two consecutive cancellations into `v` satisfy `lcp u⁻¹ v + lcp v⁻¹ w < norm v`,
the right cancellation `lcp (u * v)⁻¹ w` equals `lcp v⁻¹ w`, and the triple product satisfies
the exact total-cancellation length identity. -/
theorem norm_mul_mul_of_lcp_add_lt {u v w : FreeGroup α}
    (hlt : FreeGroup.lcp u⁻¹ v + FreeGroup.lcp v⁻¹ w < FreeGroup.norm v) :
    FreeGroup.lcp (u * v)⁻¹ w = FreeGroup.lcp v⁻¹ w ∧
      FreeGroup.norm (u * v * w) + 2 * FreeGroup.lcp u⁻¹ v + 2 * FreeGroup.lcp v⁻¹ w =
        FreeGroup.norm u + FreeGroup.norm v + FreeGroup.norm w := by
  set c₁ := FreeGroup.lcp u⁻¹ v
  set c₂ := FreeGroup.lcp v⁻¹ w
  set k := FreeGroup.norm v - c₁
  have hk_le : k ≤ FreeGroup.norm v := Nat.sub_le _ _
  have hc1_le_v : c₁ ≤ v.toWord.length := FreeGroup.lcp_le_length_right u⁻¹ v
  have hnorm_v : v.toWord.length = FreeGroup.norm v := rfl
  have hsuf : v.toWord.drop (v.toWord.length - k) <:+ (u * v).toWord := by
    have hsub : v.toWord.length - k = c₁ := by omega
    rw [hsub, FreeGroup.toWord_mul_eq_take_append_drop u v]
    exact List.suffix_append _ _
  have hlcp_eq : FreeGroup.lcp (u * v)⁻¹ w = c₂ :=
    lcp_inv_mul_eq_of_suffix hk_le hsuf (by omega)
  have h12 := FreeGroup.norm_inv_mul_add_two_mul_lcp u⁻¹ v
  simp only [inv_inv, FreeGroup.norm_inv_eq] at h12
  have h23 := FreeGroup.norm_inv_mul_add_two_mul_lcp (u * v)⁻¹ w
  simp only [inv_inv, FreeGroup.norm_inv_eq, hlcp_eq] at h23
  exact ⟨hlcp_eq, by omega⟩

theorem nielsen_lcp_add_lt {S : Set (FreeGroup α)} (hS : IsNielsenSystem S)
    {u v w : FreeGroup α} (hu : u ∈ symmSet S) (hv : v ∈ symmSet S) (hw : w ∈ symmSet S)
    (huv : u ≠ v⁻¹) (hvw : v ≠ w⁻¹) :
    FreeGroup.lcp u⁻¹ v + FreeGroup.lcp v⁻¹ w < FreeGroup.norm v := by
  rw [isNielsenSystem_iff, hasNielsenProperty₁_iff, hasNielsenProperty₂_iff] at hS
  have h1 := hS.1.2 u hu v hv huv
  have h2 := hS.1.2 v hv w hw hvw
  have hc1 : 2 * FreeGroup.lcp u⁻¹ v ≤ FreeGroup.norm v := lcp_le_half_right_of_le h1.1
  have hc2 : 2 * FreeGroup.lcp v⁻¹ w ≤ FreeGroup.norm v := lcp_le_half_left_of_le h2.2
  have hsum_le : FreeGroup.lcp u⁻¹ v + FreeGroup.lcp v⁻¹ w ≤ FreeGroup.norm v := by omega
  by_contra hnot
  have heq_len : FreeGroup.lcp u⁻¹ v + FreeGroup.lcp v⁻¹ w = FreeGroup.norm v := by omega
  have hc1_half : 2 * FreeGroup.lcp u⁻¹ v = FreeGroup.norm v := by omega
  have hc2_half : 2 * FreeGroup.lcp v⁻¹ w = FreeGroup.norm v := by omega
  set c₁ := FreeGroup.lcp u⁻¹ v
  set c₂ := FreeGroup.lcp v⁻¹ w
  have huv_word : (u * v).toWord = u.toWord.take (u.toWord.length - c₁) ++ v.toWord.drop c₁ :=
    FreeGroup.toWord_mul_eq_take_append_drop u v
  have hv_len : v.toWord.length = FreeGroup.norm v := rfl
  have hv_split : v.toWord.drop c₁ = v.toWord.drop (v.toWord.length - c₂) := by
    congr 1; omega
  have htake_vw : (FreeGroup.invRev v.toWord).take c₂ = w.toWord.take c₂ := by
    simpa [FreeGroup.toWord_inv] using FreeGroup.take_lcp_eq v⁻¹ w
  have hdrop_v_eq : FreeGroup.invRev (v.toWord.drop c₁) = w.toWord.take c₂ := by
    rw [hv_split, ← htake_vw, ← take_invRev_eq_invRev_drop]
  have h_inv_uv_cancel : (u * v) * w =
      FreeGroup.mk (u.toWord.take (u.toWord.length - c₁)) *
        FreeGroup.mk (w.toWord.drop c₂) := by
    have hmul1 : u * v = FreeGroup.mk (u.toWord.take (u.toWord.length - c₁)) *
        FreeGroup.mk (v.toWord.drop c₁) := by
      rw [← FreeGroup.mk_toWord (x := u * v), huv_word, FreeGroup.mul_mk]
    have hmul2 : w = (FreeGroup.mk (v.toWord.drop c₁))⁻¹ *
        FreeGroup.mk (w.toWord.drop c₂) := by
      rw [FreeGroup.inv_mk, hdrop_v_eq, FreeGroup.mul_mk, List.take_append_drop,
        FreeGroup.mk_toWord]
    calc (u * v) * w
        = (FreeGroup.mk (u.toWord.take (u.toWord.length - c₁)) *
            FreeGroup.mk (v.toWord.drop c₁)) *
          ((FreeGroup.mk (v.toWord.drop c₁))⁻¹ * FreeGroup.mk (w.toWord.drop c₂)) :=
          congrArg₂ (· * ·) hmul1 hmul2
      _ = FreeGroup.mk (u.toWord.take (u.toWord.length - c₁)) *
            FreeGroup.mk (w.toWord.drop c₂) := by
          rw [mul_assoc, ← mul_assoc (FreeGroup.mk (v.toWord.drop c₁)), mul_inv_cancel, one_mul]
  have hnorm_le : FreeGroup.norm (u * v * w) ≤
      (FreeGroup.norm u - c₁) + (FreeGroup.norm w - c₂) := by
    rw [h_inv_uv_cancel]
    calc FreeGroup.norm (FreeGroup.mk (u.toWord.take (u.toWord.length - c₁)) *
          FreeGroup.mk (w.toWord.drop c₂))
        ≤ FreeGroup.norm (FreeGroup.mk (u.toWord.take (u.toWord.length - c₁))) +
            FreeGroup.norm (FreeGroup.mk (w.toWord.drop c₂)) := FreeGroup.norm_mul_le _ _
      _ ≤ (u.toWord.take (u.toWord.length - c₁)).length + (w.toWord.drop c₂).length :=
          add_le_add FreeGroup.norm_mk_le FreeGroup.norm_mk_le
      _ ≤ (FreeGroup.norm u - c₁) + (FreeGroup.norm w - c₂) := by
          rw [List.length_take, List.length_drop]
          have hnorm_u : u.toWord.length = FreeGroup.norm u := rfl
          have hnorm_w : w.toWord.length = FreeGroup.norm w := rfl
          omega
  have hc1_le_u : c₁ ≤ FreeGroup.norm u := by
    have := lcp_le_half_left_of_le h1.2
    omega
  have hc2_le_w : c₂ ≤ FreeGroup.norm w := by
    have := lcp_le_half_right_of_le h2.1
    omega
  have h2n := hS.2 u hu v hv w hw huv hvw
  omega

private theorem nielsen_suffix_invariant {S : Set (FreeGroup α)} (hS : IsNielsenSystem S)
    (l : List (FreeGroup α)) (hl : IsReducedNielsenList S l) (hne : l ≠ []) :
    let u := l.getLast hne
    FreeGroup.norm u ≤ FreeGroup.norm l.prod ∧
      ∀ v ∈ symmSet S, u ≠ v⁻¹ →
        FreeGroup.lcp l.prod⁻¹ v = FreeGroup.lcp u⁻¹ v ∧
          ∃ s : List (α × Bool), 0 < s.length ∧
            s ++ v.toWord.drop (FreeGroup.lcp u⁻¹ v) = (l.prod * v).toWord := by
  induction l using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton l₁ u ih =>
    have hl' := isReducedNielsenList_append_singleton.mp hl
    rcases hl' with ⟨hl₁, hu, hlast⟩
    cases l₁ with
    | nil =>
      intro u'
      have hu' : u' = u := by simp [u']
      rw [hu']
      have hnil_prod : ([] ++ [u]).prod = u := by simp
      refine ⟨by rw [hnil_prod], fun v hv huv ↦ ?_⟩
      rw [List.nil_append, List.prod_singleton]
      refine ⟨rfl, ?_⟩
      set c := FreeGroup.lcp u⁻¹ v
      have h1 := ((hasNielsenProperty₁_iff S).mp ((isNielsenSystem_iff S).mp hS).1).2 u hu v hv huv
      have hc : 2 * c ≤ FreeGroup.norm u := lcp_le_half_left_of_le h1.2
      have hpos_u : 0 < FreeGroup.norm u := symmSet_pos_norm ((isNielsenSystem_iff S).mp hS).1 hu
      have hc_lt_u : c < FreeGroup.norm u := by omega
      have hword := FreeGroup.toWord_mul_eq_take_append_drop u v
      refine ⟨u.toWord.take (u.toWord.length - c), ?_, ?_⟩
      · rw [List.length_take]
        have hnorm_u : u.toWord.length = FreeGroup.norm u := rfl
        omega
      · exact hword.symm
    | cons a l₀ =>
      set l₁ := a :: l₀
      have hl₁_ne : l₁ ≠ [] := List.cons_ne_nil a l₀
      have ih_res := ih hl₁ hl₁_ne
      set prev := l₁.getLast hl₁_ne
      have hprev_mem : prev ∈ symmSet S := hl₁.1 prev (List.getLast_mem hl₁_ne)
      have hprev_u : prev ≠ u⁻¹ := hlast prev (List.getLast?_eq_some_getLast hl₁_ne)
      obtain ⟨hih_norm, hih_step⟩ := ih_res
      obtain ⟨hlcp_pu, s_pu, hs_pu_pos, hs_pu_word⟩ := hih_step u hu hprev_u
      have hprod_eq : (l₁ ++ [u]).prod = l₁.prod * u := by simp
      have hgetLast : (l₁ ++ [u]).getLast hne = u := List.getLast_append_singleton l₁
      dsimp only
      rw [hgetLast, hprod_eq]
      set c₁ := FreeGroup.lcp prev⁻¹ u
      have h1_pu := ((hasNielsenProperty₁_iff S).mp ((isNielsenSystem_iff S).mp hS).1).2
        prev hprev_mem u hu hprev_u
      have hc1_le_prev : 2 * c₁ ≤ FreeGroup.norm prev := lcp_le_half_left_of_le h1_pu.2
      have hc1_le_u : 2 * c₁ ≤ FreeGroup.norm u := lcp_le_half_right_of_le h1_pu.1
      have hnorm_mul : FreeGroup.norm (l₁.prod * u) =
          FreeGroup.norm l₁.prod + FreeGroup.norm u - 2 * c₁ := by
        have h := FreeGroup.norm_inv_mul_add_two_mul_lcp l₁.prod⁻¹ u
        simp only [inv_inv, FreeGroup.norm_inv_eq, hlcp_pu] at h
        omega
      have hnorm_u_le : FreeGroup.norm u ≤ FreeGroup.norm (l₁.prod * u) := by omega
      refine ⟨hnorm_u_le, fun v hv huv ↦ ?_⟩
      set c₂ := FreeGroup.lcp u⁻¹ v
      have hc_lt : c₁ + c₂ < FreeGroup.norm u :=
        nielsen_lcp_add_lt hS hprev_mem hu hv hprev_u huv
      set k := FreeGroup.norm u - c₁
      have hk_le : k ≤ FreeGroup.norm u := Nat.sub_le _ _
      have hk_gt : c₂ < k := by omega
      have hsuf : u.toWord.drop (u.toWord.length - k) <:+ (l₁.prod * u).toWord := by
        have hsub : u.toWord.length - k = c₁ := by
          have hnorm_u : u.toWord.length = FreeGroup.norm u := rfl
          omega
        rw [hsub]
        exact ⟨s_pu, hs_pu_word⟩
      have hlcp_xv : FreeGroup.lcp (l₁.prod * u)⁻¹ v = c₂ :=
        lcp_inv_mul_eq_of_suffix hk_le hsuf hk_gt
      refine ⟨hlcp_xv, ?_⟩
      have hword := FreeGroup.toWord_mul_eq_take_append_drop (l₁.prod * u) v
      rw [hlcp_xv] at hword
      have h1_uv := ((hasNielsenProperty₁_iff S).mp ((isNielsenSystem_iff S).mp hS).1).2
        u hu v hv huv
      have hc2_le_u : 2 * c₂ ≤ FreeGroup.norm u := lcp_le_half_left_of_le h1_uv.2
      have hpos_u : 0 < FreeGroup.norm u :=
        symmSet_pos_norm ((isNielsenSystem_iff S).mp hS).1 hu
      have hpos_take : 0 < ((l₁.prod * u).toWord.take
          ((l₁.prod * u).toWord.length - c₂)).length := by
        rw [List.length_take]
        have hnorm_pu : (l₁.prod * u).toWord.length = FreeGroup.norm (l₁.prod * u) := rfl
        omega
      exact ⟨(l₁.prod * u).toWord.take ((l₁.prod * u).toWord.length - c₂), hpos_take, hword.symm⟩

/-- **Nielsen Cancellation Invariant**: for any nonempty `S`-reduced list `l` over a Nielsen
system `S`, letting `u := l.getLast`, we have:
1. `l.prod ≠ 1`;
2. `FreeGroup.norm u ≤ FreeGroup.norm l.prod`;
3. for every `v ∈ symmSet S` with `u ≠ v⁻¹`, `cancelCount l.prod v = cancelCount u v`,
   `FreeGroup.norm (l.prod * v) = FreeGroup.norm l.prod + (FreeGroup.norm v - cancelCount u v)`,
   and `FreeGroup.norm l.prod ≤ FreeGroup.norm (l.prod * v)`. -/
theorem nielsen_prod_suffix_and_cancelCount {S : Set (FreeGroup α)} (hS : IsNielsenSystem S)
    {l : List (FreeGroup α)} (hl : IsReducedNielsenList S l) (hne : l ≠ []) :
    let u := l.getLast hne
    l.prod ≠ 1 ∧
      FreeGroup.norm u ≤ FreeGroup.norm l.prod ∧
      ∀ v ∈ symmSet S, u ≠ v⁻¹ →
        cancelCount l.prod v = cancelCount u v ∧
          FreeGroup.norm (l.prod * v) =
            FreeGroup.norm l.prod + (FreeGroup.norm v - cancelCount u v) ∧
          FreeGroup.norm l.prod ≤ FreeGroup.norm (l.prod * v) := by
  intro u
  obtain ⟨hnorm_u_le, hstep⟩ := nielsen_suffix_invariant hS l hl hne
  have hu_mem : u ∈ symmSet S := hl.1 u (List.getLast_mem hne)
  have hpos_u : 0 < FreeGroup.norm u :=
    symmSet_pos_norm ((isNielsenSystem_iff S).mp hS).1 hu_mem
  have hne1 : l.prod ≠ 1 := by
    intro h1
    have h0 : FreeGroup.norm l.prod = 0 := by simp [h1]
    have hnorm_le : FreeGroup.norm u ≤ FreeGroup.norm l.prod := hnorm_u_le
    omega
  refine ⟨hne1, hnorm_u_le, fun v hv huv ↦ ?_⟩
  obtain ⟨hlcp, -⟩ := hstep v hv huv
  have hcancel : cancelCount l.prod v = cancelCount u v := by
    simp only [cancelCount_eq_two_mul_lcp]
    exact congrArg (2 * ·) hlcp
  have h1_uv := ((hasNielsenProperty₁_iff S).mp ((isNielsenSystem_iff S).mp hS).1).2
    u hu_mem v hv huv
  have hcc_le_v : cancelCount u v ≤ FreeGroup.norm v := cancelCount_le_right_of_le h1_uv.1
  have hnorm_sum : FreeGroup.norm (l.prod * v) + cancelCount l.prod v =
      FreeGroup.norm l.prod + FreeGroup.norm v := norm_mul_add_cancelCount l.prod v
  have hnorm_eq : FreeGroup.norm (l.prod * v) =
      FreeGroup.norm l.prod + (FreeGroup.norm v - cancelCount u v) := by omega
  have hle_prod : FreeGroup.norm l.prod ≤ FreeGroup.norm (l.prod * v) := by omega
  exact ⟨hcancel, hnorm_eq, hle_prod⟩

/-- **Nielsen Basis Injectivity**: if `w : ι → FreeGroup α` is an injective family into a Nielsen
system `S` with no mutual inverses (`∀ i j, w i ≠ (w j)⁻¹`), then `FreeGroup.lift w` is injective
(and hence `w` freely generates `Subgroup.closure (Set.range w)`). -/
theorem injective_lift_of_isNielsenSystem {ι : Type*} {S : Set (FreeGroup α)}
    (hS : IsNielsenSystem S) (w : ι → FreeGroup α)
    (hw_mem : ∀ i, w i ∈ S) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    Function.Injective (FreeGroup.lift w) := by
  classical
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  have hnil : x.toWord ≠ [] := by simpa using hne
  let L := x.toWord
  have hL_red : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hx_mk : FreeGroup.mk L = x := FreeGroup.mk_toWord
  have hmap_eq : (L.map (FreeGroup.signedElem w)).prod = FreeGroup.lift w x := by
    rw [← hx_mk, FreeGroup.lift_mk]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    rcases p with ⟨i, _ | _⟩ <;>
      simp [FreeGroup.signedElem_true, FreeGroup.signedElem_false]
  have hn_red : IsReducedNielsenList S (L.map (FreeGroup.signedElem w)) :=
    isReducedNielsenList_map_signedElem w hw_mem hw_inj hw_ninv hL_red
  have hmap_ne : L.map (FreeGroup.signedElem w) ≠ [] := by simp [L, hnil]
  have hprod_ne : (L.map (FreeGroup.signedElem w)).prod ≠ 1 :=
    (nielsen_prod_suffix_and_cancelCount hS hn_red hmap_ne).1
  exact hprod_ne (hmap_eq.trans hx)

theorem injective_lift_subtype_of_isNielsenSystem {S : Set (FreeGroup α)}
    (hS : IsNielsenSystem S) (hnoinv : ∀ u ∈ S, u⁻¹ ∉ S) :
    Function.Injective (FreeGroup.lift (Subtype.val : S → FreeGroup α)) :=
  injective_lift_of_isNielsenSystem hS Subtype.val (fun u ↦ u.2) Subtype.val_injective
    fun u v huv ↦ hnoinv v.1 v.2 (by simp [← huv])

/-- Any family `w : ι → FreeGroup α` satisfying `IsNielsenSystem` (with `Injective w` and
`∀ i j, w i ≠ (w j)⁻¹`) yields a `FreeGroupBasis ι (Subgroup.closure (Set.range w))`. -/
noncomputable def freeGroupBasisOfNielsen {ι : Type*} {S : Set (FreeGroup α)}
    (hS : IsNielsenSystem S) (w : ι → FreeGroup α)
    (hw_mem : ∀ i, w i ∈ S) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) :
    FreeGroupBasis ι (Subgroup.closure (Set.range w)) :=
  FreeGroupBasis.ofRepr <|
    (MulEquiv.subgroupCongr (FreeGroup.range_lift w)).symm.trans
      (MulEquiv.ofBijective (FreeGroup.lift w).rangeRestrict
        ⟨fun _ _ h ↦ injective_lift_of_isNielsenSystem hS w hw_mem hw_inj hw_ninv
            (congrArg Subtype.val h),
          (FreeGroup.lift w).rangeRestrict_surjective⟩).symm

@[simp]
theorem freeGroupBasisOfNielsen_apply {ι : Type*} {S : Set (FreeGroup α)}
    (hS : IsNielsenSystem S) (w : ι → FreeGroup α)
    (hw_mem : ∀ i, w i ∈ S) (hw_inj : Function.Injective w)
    (hw_ninv : ∀ i j, w i ≠ (w j)⁻¹) (i : ι) :
    (freeGroupBasisOfNielsen hS w hw_mem hw_inj hw_ninv i : FreeGroup α) = w i := by
  change ((freeGroupBasisOfNielsen hS w hw_mem hw_inj hw_ninv).repr.symm (FreeGroup.of i) :
    FreeGroup α) = w i
  simp only [freeGroupBasisOfNielsen, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    MulEquiv.subgroupCongr_apply]
  change ((FreeGroup.lift w).rangeRestrict (FreeGroup.of i) : FreeGroup α) = w i
  simp

end MetricProofs

end CancellationAndBasis

end NielsenSystem

end Papers.arxiv_2106_11552
