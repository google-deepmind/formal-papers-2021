module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Formalised Theorem
   in the Partition Calculus", arXiv:2104.11613 (v1), https://arxiv.org/abs/2104.11613. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11613.FiniteCuts

import Mathlib.Data.Nat.Pairing

/-!
# Section 5 Inductive Corrigendum Construction for Erdős–Milner (`arXiv:2104.11613v2`)

This module implements the countable inductive construction from Section 5 of Paulson's
formalization (`theorem-partition.tex`), following the Erdős–Milner
corrigendum: given `α → (k, γ)^2` with additively indecomposable `α > 1`, `0 < β < ω₁`, and a
$2$-coloring `c` of pairs on `β.ToType ×ₗ α.ToType` avoiding both $0$-monochromatic
$(2k)$-element `Finset`s and $1$-monochromatic subsets of order type `γ`, it constructs a
$1$-monochromatic subset `Z` of order type at least `ω * β`.

## Main declarations

- `Papers.arxiv_2104_11613.exists_monoOne_omega0_mul_of_no_zero_no_gamma`: constructs a
  $1$-monochromatic set `Z : Set (β.ToType ×ₗ α.ToType)` with `ω * β ≤ typeLT Z`.

## Source correspondence

- `theorem-partition.tex`, Section 5 (lines 267–275, 332,
  348–351): Corrigendum inductive construction of `Z` and the decreasing families `A^{(n)}_ν`,
  and order-type lower bound `ω * β ≤ tp Z`.

## Formalization Notes

Uses the published Erdős–Milner corrigendum replacing claims (12)–(17) of the original 1959
paper, as formalized by Paulson (`theorem-partition.tex`, line 332).
-/

public section

open Function Ordinal Set
open scoped Cardinal

universe u

namespace Papers.arxiv_2104_11613

section InductiveConstruction

/-- Vertical block `{(ν, z)}` inside the lexicographic product `Y ×ₗ Z`. -/
private def initialBlock {Y Z : Type u} (ν : Y) : Set (Y ×ₗ Z) :=
  {p : Y ×ₗ Z | (ofLex p).1 = ν}

private lemma typeLT_initialBlock {Y : Type u} [LinearOrder Y] [WellFoundedLT Y]
    {α : Ordinal.{u}} (ν : Y) :
    typeLT (initialBlock (Z := α.ToType) ν) = α := by
  let iso : α.ToType ≃o initialBlock (Z := α.ToType) ν :=
    { toFun := fun z ↦ ⟨toLex (ν, z), rfl⟩
      invFun := fun p ↦ (ofLex p.1).2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (by
        obtain ⟨q, hq⟩ := p
        change toLex (ν, (ofLex q).2) = q
        have hq1 : (ofLex q).1 = ν := hq
        exact ofLex.injective (Prod.ext hq1.symm rfl))
      map_rel_iff' := fun {a b} ↦ by
        change (toLex (ν, a) : Y ×ₗ α.ToType) ≤ toLex (ν, b) ↔ a ≤ b
        simp [Prod.Lex.toLex_le_toLex] }
  rw [← type_eq.mpr ⟨iso.toRelIsoLT⟩, type_toType]

private lemma initialBlock_strictMono {Y Z : Type u} [LinearOrder Y] [LinearOrder Z]
    {ν₁ ν₂ : Y} (hν : ν₁ < ν₂) :
    ∀ u ∈ initialBlock (Z := Z) ν₁, ∀ v ∈ initialBlock (Z := Z) ν₂, u < v := by
  intro u hu v hv
  rw [Prod.Lex.lt_iff]
  exact Or.inl (by rw [hu, hv]; exact hν)

/-- Existence of an enumeration `γ : ℕ → Y` repeating every element infinitely often, together
with strictly increasing occurrence indices `occ ν i` in `ℕ`. -/
private lemma exists_infRepeatEnum (Y : Type*) [Nonempty Y] [Countable Y] :
    ∃ (γ : ℕ → Y) (occ : Y → ℕ → ℕ),
      (∀ ν : Y, StrictMono (occ ν)) ∧ (∀ ν : Y, ∀ i : ℕ, γ (occ ν i) = ν) := by
  obtain ⟨e, he⟩ := exists_surjective_nat Y
  let γ : ℕ → Y := fun n ↦ e (Nat.unpair n).1
  have hinf : ∀ ν : Y, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ γ n = ν := by
    intro ν N
    obtain ⟨m, hm⟩ := he ν
    refine ⟨Nat.pair m N, Nat.right_le_pair m N, ?_⟩
    simp [γ, Nat.unpair_pair, hm]
  classical
  let occ : Y → ℕ → ℕ := fun ν ↦ Nat.rec
    (Nat.find (hinf ν 0))
    (fun _ prev ↦ Nat.find (hinf ν (prev + 1)))
  refine ⟨γ, occ, fun ν ↦ strictMono_nat_of_lt_succ fun i ↦ ?_, fun ν i ↦ ?_⟩
  · have hspec : occ ν i + 1 ≤ occ ν (i + 1) := (Nat.find_spec (hinf ν (occ ν i + 1))).1
    omega
  · cases i with
    | zero => exact (Nat.find_spec (hinf ν 0)).2
    | succ i => exact (Nat.find_spec (hinf ν (occ ν i + 1))).2

/-- Single inductive step of the corrigendum construction: extracts a good point `x ∈ A (γ n)`,
a strictly monotone map `g : Y → Y` fixing `{γ j | j ≤ n}`, and a refined strictly ordered family
`A' : Y → Set X` of blocks of order type `α` inside `monoNbr c 1 x ∩ A (g ν)` with `{x} < A' (γ n)`.
-/
private lemma step_good_family {X Y : Type u}
    [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hno0 : ¬ ∃ U : Finset X, U.card = 2 * k ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    (γSeq : ℕ → Y) (n : ℕ) (A : Y → Set X)
    (hA_tp : ∀ ν : Y, typeLT (A ν) = α)
    (hA_ord : ∀ ν₁ ν₂ : Y, ν₁ < ν₂ → ∀ u ∈ A ν₁, ∀ v ∈ A ν₂, u < v) :
    ∃ (x : X) (g : Y → Y) (A' : Y → Set X),
      x ∈ A (γSeq n) ∧
      StrictMono g ∧
      (∀ j ≤ n, g (γSeq j) = γSeq j) ∧
      (∀ ν : Y, typeLT (A' ν) = α) ∧
      (∀ ν₁ ν₂ : Y, ν₁ < ν₂ → ∀ u ∈ A' ν₁, ∀ v ∈ A' ν₂, u < v) ∧
      (∀ ν : Y, A' ν ⊆ monoNbr c 1 x ∩ A (g ν)) ∧
      (∀ y ∈ A' (γSeq n), x < y) := by
  classical
  let F : Finset Y := (Finset.range (n + 1)).image γSeq
  obtain ⟨x, hxA, g, hg_mono, hg_fix, hg_good⟩ :=
    claim10_good_point_and_mono_map hpart hα hα1 hno0 hno1 F (A := A (γSeq n))
      (hA_tp (γSeq n)).ge (fun ν ↦ (hA_tp ν).ge)
  have hg_fix_le : ∀ j ≤ n, g (γSeq j) = γSeq j := fun j hj ↦
    hg_fix (γSeq j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)
  have hgn : g (γSeq n) = γSeq n := hg_fix_le n le_rfl
  have htail : ∃ T ⊆ monoNbr c 1 x ∩ A (γSeq n), typeLT T = α ∧ ∀ y ∈ T, x < y := by
    have hge : α ≤ typeLT (monoNbr c 1 x ∩ A (γSeq n) : Set X) := by
      have hgood_n := hg_good (γSeq n)
      rwa [hgn] at hgood_n
    obtain ⟨B, hBsub, hBtp⟩ := exists_subset_typeLT_eq_of_le hge
    obtain ⟨T, hTB, hTtp, hTlt⟩ := IsPrincipal.exists_subset_typeLT_eq_and_forall_lt hα hα1
      (hA_tp (γSeq n)) hBtp (hBsub.trans Set.inter_subset_right) hxA
    exact ⟨T, hTB.trans hBsub, hTtp, hTlt⟩
  have hpick : ∀ ν : Y, ∃ T ⊆ monoNbr c 1 x ∩ A (g ν),
      typeLT T = α ∧ (ν = γSeq n → ∀ y ∈ T, x < y) := by
    intro ν
    by_cases hν : ν = γSeq n
    · obtain ⟨T, hTsub, hTtp, hTlt⟩ := htail
      refine ⟨T, ?_, hTtp, fun _ ↦ hTlt⟩
      rwa [hν, hgn]
    · obtain ⟨T, hTsub, hTtp⟩ := exists_subset_typeLT_eq_of_le (hg_good ν)
      exact ⟨T, hTsub, hTtp, fun h ↦ absurd h hν⟩
  let A' : Y → Set X := fun ν ↦ (hpick ν).choose
  have hA'_tp : ∀ ν : Y, typeLT (A' ν) = α := fun ν ↦ (hpick ν).choose_spec.2.1
  have hA'_sub : ∀ ν : Y, A' ν ⊆ monoNbr c 1 x ∩ A (g ν) := fun ν ↦ (hpick ν).choose_spec.1
  have hA'_ord : ∀ ν₁ ν₂ : Y, ν₁ < ν₂ → ∀ u ∈ A' ν₁, ∀ v ∈ A' ν₂, u < v := fun ν₁ ν₂ hν u hu v hv ↦
    hA_ord (g ν₁) (g ν₂) (hg_mono hν) u (hA'_sub ν₁ hu).2 v (hA'_sub ν₂ hv).2
  have hA'_gt : ∀ y ∈ A' (γSeq n), x < y := (hpick (γSeq n)).choose_spec.2.2 rfl
  exact ⟨x, g, A', hxA, hg_mono, hg_fix_le, hA'_tp, hA'_ord, hA'_sub, hA'_gt⟩

/-- Given `α → (k, γ)^2` with additively indecomposable `α > 1` and `0 < β < ω₁`, any
$2$-coloring `c` of pairs in `β.ToType ×ₗ α.ToType` that admits neither a $0$-monochromatic
$(2k)$-element `Finset` nor a $1$-monochromatic subset of order type `γ` admits a $1$-monochromatic
subset `Z` of order type at least `ω * β`. -/
theorem exists_monoOne_omega0_mul_of_no_zero_no_gamma
    {α β γ : Ordinal.{u}} {k : ℕ}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hβ0 : 0 < β) (hβ : β < ω₁)
    (c : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2} → Fin 2)
    (hno0 : ¬ ∃ U : Finset (β.ToType ×ₗ α.ToType), U.card = 2 * k ∧
      ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
        (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set (β.ToType ×ₗ α.ToType), typeLT H = γ ∧
      ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
        (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ H → c s = 1) :
    ∃ Z : Set (β.ToType ×ₗ α.ToType),
      ω * β ≤ typeLT Z ∧
        ∀ s : {s : Finset (β.ToType ×ₗ α.ToType) // s.card = 2},
          (s.1 : Set (β.ToType ×ₗ α.ToType)) ⊆ Z → c s = 1 := by
  classical
  have : Nonempty β.ToType := nonempty_toType_iff.mpr hβ0.ne'
  have : Countable β.ToType := Cardinal.countable_toType_of_lt_omega_one hβ
  obtain ⟨γSeq, occ, hocc_mono, hocc_eq⟩ := exists_infRepeatEnum β.ToType
  let Family := {A : β.ToType → Set (β.ToType ×ₗ α.ToType) //
    (∀ ν : β.ToType, typeLT (A ν) = α) ∧
    (∀ ν₁ ν₂ : β.ToType, ν₁ < ν₂ → ∀ u ∈ A ν₁, ∀ v ∈ A ν₂, u < v)}
  let f₀ : Family :=
    ⟨fun ν ↦ initialBlock (Z := α.ToType) ν,
      fun ν ↦ typeLT_initialBlock ν,
      fun _ _ hν u hu v hv ↦ initialBlock_strictMono hν u hu v hv⟩
  let stepEx (n : ℕ) (S : Family) :=
    step_good_family hpart hα hα1 hno0 hno1 γSeq n S.1 S.2.1 S.2.2
  let stepA (n : ℕ) (S : Family) : Family :=
    let h := stepEx n S
    let A' := h.choose_spec.choose_spec.choose
    ⟨A', h.choose_spec.choose_spec.choose_spec.2.2.2.1,
      h.choose_spec.choose_spec.choose_spec.2.2.2.2.1⟩
  let famSeq : ℕ → Family := Nat.rec f₀ stepA
  let A : ℕ → β.ToType → Set (β.ToType ×ₗ α.ToType) := fun n ↦ (famSeq n).1
  let xSeq : ℕ → β.ToType ×ₗ α.ToType := fun n ↦ (stepEx n (famSeq n)).choose
  let gSeq : ℕ → β.ToType → β.ToType := fun n ↦ (stepEx n (famSeq n)).choose_spec.choose
  have hA_ord : ∀ n ν₁ ν₂, ν₁ < ν₂ → ∀ u ∈ A n ν₁, ∀ v ∈ A n ν₂, u < v :=
    fun n ↦ (famSeq n).2.2
  have hx_mem : ∀ n, xSeq n ∈ A n (γSeq n) :=
    fun n ↦ (stepEx n (famSeq n)).choose_spec.choose_spec.choose_spec.1
  have hg_mono : ∀ n, StrictMono (gSeq n) :=
    fun n ↦ (stepEx n (famSeq n)).choose_spec.choose_spec.choose_spec.2.1
  have hg_fix : ∀ n j, j ≤ n → gSeq n (γSeq j) = γSeq j :=
    fun n ↦ (stepEx n (famSeq n)).choose_spec.choose_spec.choose_spec.2.2.1
  have hA_succ : ∀ n ν, A (n + 1) ν ⊆ monoNbr c 1 (xSeq n) ∩ A n (gSeq n ν) :=
    fun n ↦ (stepEx n (famSeq n)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hA_gt : ∀ n, ∀ y ∈ A (n + 1) (γSeq n), xSeq n < y :=
    fun n ↦ (stepEx n (famSeq n)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
  let G : ℕ → ℕ → β.ToType → β.ToType := fun n ↦ Nat.rec id (fun m prev ↦ prev ∘ gSeq (n + m))
  have hG_mono : ∀ n m, StrictMono (G n m) := by
    intro n m
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hg_mono (n + m))
  have hG_fix : ∀ n m j, j ≤ n → G n m (γSeq j) = γSeq j := by
    intro n m j hj
    induction m with
    | zero => rfl
    | succ m ih =>
      change G n m (gSeq (n + m) (γSeq j)) = γSeq j
      rw [hg_fix (n + m) j (by omega), ih]
  have hG_sub : ∀ n m ν, A (n + m) ν ⊆ A n (G n m ν) := by
    intro n m ν
    induction m generalizing ν with
    | zero => exact Subset.rfl
    | succ m ih =>
      have h1 : A ((n + m) + 1) ν ⊆ A (n + m) (gSeq (n + m) ν) :=
        (hA_succ (n + m) ν).trans Set.inter_subset_right
      exact h1.trans (ih (gSeq (n + m) ν))
  let Z : Set (β.ToType ×ₗ α.ToType) := Set.range xSeq
  refine ⟨Z, ?_, isMonochromatic_of_forall_mem_monoNbr fun x hx y hy hxy ↦ ?_⟩
  · have h_emb_mono : StrictMono (fun p : β.ToType ×ₗ ULift.{u} ℕ ↦
        (⟨xSeq (occ (ofLex p).1 (ofLex p).2.down),
          occ (ofLex p).1 (ofLex p).2.down, rfl⟩ : Z)) := by
      intro p₁ p₂ hp
      change xSeq (occ (ofLex p₁).1 (ofLex p₁).2.down) < xSeq (occ (ofLex p₂).1 (ofLex p₂).2.down)
      set ν₁ := (ofLex p₁).1
      set i₁ := (ofLex p₁).2.down
      set ν₂ := (ofLex p₂).1
      set i₂ := (ofLex p₂).2.down
      rw [Prod.Lex.lt_iff] at hp
      rcases hp with hν | ⟨hν_eq, hi⟩
      · let n := occ ν₁ i₁
        let k := occ ν₂ i₂
        have hγn : γSeq n = ν₁ := hocc_eq ν₁ i₁
        have hγk : γSeq k = ν₂ := hocc_eq ν₂ i₂
        have hne : n ≠ k := fun heq ↦ hν.ne ((hγn.symm.trans (congrArg γSeq heq)).trans hγk)
        rcases lt_or_gt_of_ne hne with hnk | hkn
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnk.le
          have hxm : xSeq k ∈ A n (G n m (γSeq k)) := by
            have hk_mem : xSeq k ∈ A (n + m) (γSeq k) := hm ▸ hx_mem k
            exact hG_sub n m (γSeq k) hk_mem
          have hGlt : γSeq n < G n m (γSeq k) := by
            calc γSeq n = G n m (γSeq n) := (hG_fix n m n le_rfl).symm
              _ < G n m (γSeq k) := hG_mono n m (by rw [hγn, hγk]; exact hν)
          exact hA_ord n (γSeq n) (G n m (γSeq k)) hGlt (xSeq n) (hx_mem n) (xSeq k) hxm
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn.le
          have hxn : xSeq n ∈ A k (G k m (γSeq n)) := by
            have hn_mem : xSeq n ∈ A (k + m) (γSeq n) := hm ▸ hx_mem n
            exact hG_sub k m (γSeq n) hn_mem
          have hGlt : G k m (γSeq n) < γSeq k := by
            calc G k m (γSeq n) < G k m (γSeq k) := hG_mono k m (by rw [hγn, hγk]; exact hν)
              _ = γSeq k := hG_fix k m k le_rfl
          exact hA_ord k (G k m (γSeq n)) (γSeq k) hGlt (xSeq n) hxn (xSeq k) (hx_mem k)
      · have hi_lt : i₁ < i₂ := hi
        let n := occ ν₁ i₁
        let k := occ ν₂ i₂
        have hnk : n < k := by
          dsimp [n, k]
          change occ (ofLex p₁).1 (ofLex p₁).2.down < occ (ofLex p₂).1 (ofLex p₂).2.down
          rw [← hν_eq]
          exact hocc_mono ν₁ hi_lt
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnk
        have hγn : γSeq n = ν₁ := hocc_eq ν₁ i₁
        have hγk : γSeq k = ν₁ := (hocc_eq ν₂ i₂).trans hν_eq.symm
        have hk_mem : xSeq k ∈ A (n + 1) (γSeq n) := by
          have hk0 : xSeq k ∈ A ((n + 1) + m) (γSeq k) := hm ▸ hx_mem k
          have hk1 : xSeq k ∈ A (n + 1) (G (n + 1) m (γSeq k)) := hG_sub (n + 1) m (γSeq k) hk0
          have hGeq : G (n + 1) m (γSeq k) = γSeq n := by
            rw [hγk, ← hγn]
            exact hG_fix (n + 1) m n (Nat.le_succ n)
          rwa [hGeq] at hk1
        exact hA_gt n (xSeq k) hk_mem
    let emb : (β.ToType ×ₗ ULift.{u} ℕ) ↪o Z :=
      OrderEmbedding.ofStrictMono _ h_emb_mono
    have hle := emb.ltEmbedding.ordinal_type_le
    rw [type_lt_prod_lex, type_lt_ulift, type_nat_lt, lift_omega0, type_toType] at hle
    exact hle
  · obtain ⟨n, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hy
    have hnk : n ≠ k := fun heq ↦ hxy (congrArg xSeq heq)
    have h_later : ∀ a b : ℕ, a < b → xSeq b ∈ monoNbr c 1 (xSeq a) := by
      intro a b hab
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hab
      have hb0 : xSeq b ∈ A ((a + 1) + m) (γSeq b) := hm ▸ hx_mem b
      have hb1 : xSeq b ∈ A (a + 1) (G (a + 1) m (γSeq b)) := hG_sub (a + 1) m (γSeq b) hb0
      exact (hA_succ a (G (a + 1) m (γSeq b)) hb1).1
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · exact h_later n k hlt
    · exact mem_monoNbr_symm (h_later k n hgt)

end InductiveConstruction

end Papers.arxiv_2104_11613
