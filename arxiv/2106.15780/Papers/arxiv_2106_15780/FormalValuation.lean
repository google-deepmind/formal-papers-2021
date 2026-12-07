module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew de Brecht, "Constructing the space
   of valuations of a quasi-Polish space as a space of ideals", arXiv:2106.15780 (v2),
   https://arxiv.org/abs/2106.15780. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15780.IdealSpace
public import Papers.arxiv_2106_15780.ValuationSpace
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.NNRat.BigOperators
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.NNRat.Encodable

/-!
# Formal Valuations, Restrictions, and Sums of Differences

This module formalizes the transitive relation $\prec_V$ on the countable basis $\mathcal{B}$ of
finitely supported nonnegative rational functions (`α →₀ ℚ≥0`), domain restrictions and ideal
closure, the candidate correspondence maps $f_V$ (`fVSet`) and $g_V$ (`gVFun`), and the
inclusion-exclusion / modularity identity on upper sets of nonempty finite subsets in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2106_15780.precV`: the formal-valuation relation $s \prec_V t$ on `α →₀ ℚ≥0`,
  with transitivity (`isTrans_precV`), zero bottom (`zero_precV`), support-successor witnessing
  (`exists_rel_of_precV`), and total-mass monotonicity (`sum_le_sum_of_precV`).
- `Papers.arxiv_2106_15780.restrict`, `Papers.arxiv_2106_15780.restrict_mem_of_mem`:
  domain restriction of `s : α →₀ ℚ≥0` to `A : Set α`, left monotonicity under `precV`, and
  closure of `IdealSpace (precV r)` under restriction.
- `Papers.arxiv_2106_15780.fVSet`, `Papers.arxiv_2106_15780.gVFun`: the underlying ideal set
  associated to a valuation `ν : ValuationSpace (IdealSpace r)` and the open-set valuation function
  associated to an ideal `I : IdealSpace (precV r)`.
- `Papers.arxiv_2106_15780.interBasicOpen`, `Papers.arxiv_2106_15780.diffBasicOpen`,
  `Papers.arxiv_2106_15780.sum_sub_eq_sup`: intersection and difference-collar basic open sets
  associated to subsets `G ⊆ D`, and the telescoping identity over upper sets `P`.

## Source correspondence

- Source preprint: Matthew de Brecht, "Constructing the space of valuations of a quasi-Polish
  space as a space of ideals", `arXiv:2106.15780v2`.
- `Arxiv_Valuations.tex`, lines 128–138: `precV`, `isTrans_precV`, `zero_precV`,
  `exists_rel_of_precV`, `sum_le_sum_of_precV`, `isQuasiPolishSpace_idealSpace_precV`.
- `Arxiv_Valuations.tex`, lines 141–148: `fVSet`, `gVFun`.
- `Arxiv_Valuations.tex`, Lemma 5 (``, lines 152–157):
  `restrict`, `precV_restrict_left`, `restrict_mem_of_mem`.
- `Arxiv_Valuations.tex`, Lemma 10 (``, lines 196–218):
  `interBasicOpen`, `diffBasicOpen`, `sum_sub_eq_sup`.

## Formalization Notes

None.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ENNReal NNRat

namespace Papers.arxiv_2106_15780

/-! ### The formal-valuation relation `precV` -/

section PrecV

/-- The formal-valuation approximation relation `precV r s t` on finitely supported nonnegative
rational functions `α →₀ ℚ≥0`: for every nonempty finite subset `F ⊆ s.support`, the sum of `s`
on `F` is strictly less than the sum of `t` over `{c ∈ t.support | ∃ b ∈ F, r b c}`. -/
def precV {α : Type*} (r : α → α → Prop) (s t : α →₀ ℚ≥0) : Prop :=
  let _ := Classical.propDecidable
  ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
    (∑ b ∈ F, s b) < ∑ c ∈ t.support.filter (fun c ↦ ∃ b ∈ F, r b c), t c

/-- Definitional unfolding of `precV`. -/
theorem precV_def {α : Type*} (r : α → α → Prop) (s t : α →₀ ℚ≥0) :
    precV r s t =
      (let _ := Classical.propDecidable
      ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
        (∑ b ∈ F, s b) < ∑ c ∈ t.support.filter (fun c ↦ ∃ b ∈ F, r b c), t c) := by
  rfl

/-- Decidable-parametric characterization of `precV`. -/
theorem precV_iff {α : Type*} {r : α → α → Prop} {s t : α →₀ ℚ≥0}
    [∀ F : Finset α, DecidablePred (fun c ↦ ∃ b ∈ F, r b c)] :
    precV r s t ↔ ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
      (∑ b ∈ F, s b) < ∑ c ∈ t.support.filter (fun c ↦ ∃ b ∈ F, r b c), t c := by
  dsimp only [precV]
  refine forall₃_congr fun F _ _ ↦ ?_
  congr! 3

/-- Existence-witness characterization of `precV` without `DecidablePred` hypotheses. -/
theorem precV_iff_exists {α : Type*} {r : α → α → Prop} {s t : α →₀ ℚ≥0} :
    precV r s t ↔ ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
      ∃ G : Finset α, G ⊆ t.support ∧ (∀ c ∈ G, ∃ b ∈ F, r b c) ∧
        (∑ b ∈ F, s b) < ∑ c ∈ G, t c := by
  classical
  rw [precV_iff]
  constructor
  · intro h F hF hFs
    refine ⟨t.support.filter (fun c ↦ ∃ b ∈ F, r b c), Finset.filter_subset _ _,
      fun c hc ↦ (Finset.mem_filter.mp hc).2, h F hF hFs⟩
  · intro h F hF hFs
    obtain ⟨G, hGt, hGr, hsum⟩ := h F hF hFs
    refine hsum.trans_le (Finset.sum_le_sum_of_subset ?_)
    intro c hc
    exact Finset.mem_filter.mpr ⟨hGt hc, hGr c hc⟩

private lemma finset_nonempty_of_sum_pos {α : Type*} {G : Finset α} {f : α → ℚ≥0}
    (h : 0 < ∑ x ∈ G, f x) : G.Nonempty := by
  by_contra hGe
  rw [Finset.not_nonempty_iff_eq_empty.mp hGe, Finset.sum_empty] at h
  exact lt_irrefl 0 h

/-- If `r` is transitive on `α`, then `precV r` is transitive on `α →₀ ℚ≥0`. -/
theorem isTrans_precV {α : Type*} {r : α → α → Prop} (hr : IsTrans α r) :
    IsTrans (α →₀ ℚ≥0) (precV r) := by
  classical
  refine ⟨fun s t u hst htu ↦ ?_⟩
  rw [precV_iff] at hst htu ⊢
  intro F hF hFs
  let G : Finset α := t.support.filter (fun c ↦ ∃ b ∈ F, r b c)
  have h1 : (∑ b ∈ F, s b) < ∑ c ∈ G, t c := hst F hF hFs
  have hG_ne : G.Nonempty :=
    finset_nonempty_of_sum_pos ((Finset.sum_nonneg fun _ _ ↦ zero_le).trans_lt h1)
  have h2 : (∑ c ∈ G, t c) < ∑ d ∈ u.support.filter (fun d ↦ ∃ c ∈ G, r c d), u d :=
    htu G hG_ne (Finset.filter_subset _ _)
  refine (h1.trans h2).trans_le (Finset.sum_le_sum_of_subset fun d hd ↦ ?_)
  obtain ⟨hdu, c, hcG, hcd⟩ := Finset.mem_filter.mp hd
  obtain ⟨b, hbF, hbc⟩ := (Finset.mem_filter.mp hcG).2
  exact Finset.mem_filter.mpr ⟨hdu, b, hbF, hr.trans b c d hbc hcd⟩

/-- Typeclass instance lifting transitivity of `r` to `precV r`. -/
instance instIsTransPrecV {α : Type*} {r : α → α → Prop} [hr : IsTrans α r] :
    IsTrans (α →₀ ℚ≥0) (precV r) :=
  isTrans_precV hr

/-- The zero finitely supported function precedes every `s : α →₀ ℚ≥0` under `precV r`. -/
theorem zero_precV {α : Type*} (r : α → α → Prop) (s : α →₀ ℚ≥0) : precV r 0 s := by
  classical
  rw [precV_iff]
  intro F ⟨b, hb⟩ hF
  have hmem := hF hb
  simp at hmem

/-- If `precV r s t` and `b ∈ s.support`, then some `c ∈ t.support` satisfies `r b c`. -/
theorem exists_rel_of_precV {α : Type*} {r : α → α → Prop} {s t : α →₀ ℚ≥0}
    (hst : precV r s t) {b : α} (hb : b ∈ s.support) : ∃ c ∈ t.support, r b c := by
  classical
  rw [precV_iff] at hst
  have hlt := hst {b} (Finset.singleton_nonempty b) (Finset.singleton_subset_iff.mpr hb)
  have hne : (t.support.filter (fun c ↦ ∃ x ∈ ({b} : Finset α), r x c)).Nonempty :=
    finset_nonempty_of_sum_pos ((Finset.sum_nonneg fun _ _ ↦ zero_le).trans_lt hlt)
  obtain ⟨c, hc⟩ := hne
  obtain ⟨hct, x, hx, hxc⟩ := Finset.mem_filter.mp hc
  rw [Finset.mem_singleton] at hx
  exact ⟨c, hct, hx ▸ hxc⟩

/-- Characterization of `precV r s 0`: only the zero function precedes `0`. -/
@[simp, grind =]
theorem precV_zero_iff {α : Type*} {r : α → α → Prop} {s : α →₀ ℚ≥0} :
    precV r s 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zero_precV r 0⟩
  by_contra hs
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hs
  obtain ⟨c, hc, _⟩ := exists_rel_of_precV h hb
  simp at hc

/-- If `precV r s t` and `s ≠ 0`, then the total sum of `s` is strictly less than that of `t`. -/
theorem sum_lt_sum_of_precV {α : Type*} {r : α → α → Prop} {s t : α →₀ ℚ≥0}
    (hst : precV r s t) (hs : s ≠ 0) : (∑ b ∈ s.support, s b) < ∑ c ∈ t.support, t c := by
  classical
  rw [precV_iff] at hst
  exact (hst s.support (Finsupp.support_nonempty_iff.mpr hs) Finset.Subset.rfl).trans_le
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- If `precV r s t`, then the total sum of `s` is at most the total sum of `t`. -/
theorem sum_le_sum_of_precV {α : Type*} {r : α → α → Prop} {s t : α →₀ ℚ≥0}
    (hst : precV r s t) : (∑ b ∈ s.support, s b) ≤ ∑ c ∈ t.support, t c := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · exact (sum_lt_sum_of_precV hst hs).le

/-- For any countable type `α` and binary relation `r`, `IdealSpace (precV r)` is quasi-Polish. -/
theorem isQuasiPolishSpace_idealSpace_precV {α : Type*} [Countable α] (r : α → α → Prop) :
    IsQuasiPolishSpace (IdealSpace (precV r)) :=
  inferInstance

end PrecV

/-! ### Domain restriction and closure of ideals -/

section Restrict

/-- Restriction of `s : α →₀ ℚ≥0` to a subset `A : Set α`, zero outside `A`. -/
def restrict {α : Type*} (s : α →₀ ℚ≥0) (A : Set α) : α →₀ ℚ≥0 :=
  let _ := Classical.propDecidable
  s.filter (· ∈ A)

/-- Pointwise evaluation formula for `restrict s A`. -/
@[simp, grind =]
theorem restrict_apply {α : Type*} (s : α →₀ ℚ≥0) (A : Set α) (a : α) [Decidable (a ∈ A)] :
    restrict s A a = if a ∈ A then s a else 0 := by
  dsimp only [restrict]
  rw [Finsupp.filter_apply]
  congr!

/-- Pointwise evaluation of `restrict s A` at an element `a ∈ A`. -/
theorem restrict_apply_of_mem {α : Type*} (s : α →₀ ℚ≥0) {A : Set α} {a : α} (ha : a ∈ A) :
    restrict s A a = s a := by
  classical
  simp [ha]

/-- Pointwise evaluation of `restrict s A` at an element `a ∉ A`. -/
theorem restrict_apply_of_notMem {α : Type*} (s : α →₀ ℚ≥0) {A : Set α} {a : α} (ha : a ∉ A) :
    restrict s A a = 0 := by
  classical
  simp [ha]

/-- Support characterization for `restrict s A` using a `DecidablePred` instance. -/
theorem support_restrict {α : Type*} (s : α →₀ ℚ≥0) (A : Set α) [DecidablePred (· ∈ A)] :
    (restrict s A).support = s.support.filter (· ∈ A) := by
  dsimp only [restrict]
  rw [Finsupp.support_filter]
  congr!

/-- Membership characterization for `(restrict s A).support`. -/
@[grind =]
theorem mem_support_restrict {α : Type*} {s : α →₀ ℚ≥0} {A : Set α} {a : α} :
    a ∈ (restrict s A).support ↔ a ∈ s.support ∧ a ∈ A := by
  classical
  rw [support_restrict, Finset.mem_filter]

/-- The support of `restrict s A` is contained in the support of `s`. -/
theorem support_restrict_subset {α : Type*} (s : α →₀ ℚ≥0) (A : Set α) :
    (restrict s A).support ⊆ s.support :=
  fun _ ha ↦ (mem_support_restrict.mp ha).1

/-- Restricting `s` to a superset of its support leaves `s` unchanged. -/
theorem restrict_eq_self {α : Type*} {s : α →₀ ℚ≥0} {A : Set α}
    (h : (s.support : Set α) ⊆ A) : restrict s A = s := by
  classical
  ext a
  by_cases ha : a ∈ s.support
  · simp [h ha]
  · simp [Finsupp.notMem_support_iff.mp ha]

/-- When `F ⊆ s.support`, restricting `s` to `(F : Set α)` has support equal to `F`. -/
theorem support_restrict_finset_of_subset {α : Type*} {s : α →₀ ℚ≥0} {F : Finset α}
    (hF : F ⊆ s.support) : (restrict s (F : Set α)).support = F := by
  ext a
  rw [mem_support_restrict, Finset.mem_coe]
  exact ⟨fun ⟨_, haF⟩ ↦ haF, fun haF ↦ ⟨hF haF, haF⟩⟩

/-- When `F ⊆ s.support`, the total sum of `restrict s (F : Set α)` equals the sum of `s`
on `F`. -/
theorem sum_restrict_finset_of_subset {α : Type*} {s : α →₀ ℚ≥0} {F : Finset α}
    (hF : F ⊆ s.support) :
    (∑ a ∈ (restrict s (F : Set α)).support, restrict s (F : Set α) a) = ∑ a ∈ F, s a := by
  rw [support_restrict_finset_of_subset hF]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [restrict_apply_of_mem s (Finset.mem_coe.mpr ha)]

/-- Left monotonicity under restriction: `precV r s t` implies `precV r (restrict s A) t`. -/
theorem precV_restrict_left {α : Type*} {r : α → α → Prop} {s t : α →₀ ℚ≥0}
    (hst : precV r s t) (A : Set α) : precV r (restrict s A) t := by
  classical
  rw [precV_iff] at hst ⊢
  intro F hF hFA
  have hFs : F ⊆ s.support := hFA.trans (support_restrict_subset s A)
  have hsum : (∑ b ∈ F, restrict s A b) = ∑ b ∈ F, s b :=
    Finset.sum_congr rfl fun b hb ↦ restrict_apply_of_mem s (mem_support_restrict.mp (hFA hb)).2
  rw [hsum]
  exact hst F hF hFs

/-- Any ideal of `precV r` is closed under domain restrictions `restrict s A`. -/
theorem restrict_mem_of_mem {α : Type*} {r : α → α → Prop} {I : IdealSpace (precV r)}
    {s : α →₀ ℚ≥0} (hs : s ∈ I) (A : Set α) : restrict s A ∈ I := by
  obtain ⟨t, htI, hst, _⟩ := I.directed hs hs
  exact I.lower htI (precV_restrict_left hst A)

end Restrict

/-! ### Casting helpers and finite joins/meets of basic opens -/

section CastAndOpenHelpers

private lemma nnrat_cast_sum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℚ≥0) :
    (∑ i ∈ s, (f i : ℝ≥0∞)) = ((∑ i ∈ s, f i : ℚ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.coe_nnratCast, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.coe_nnratCast]

private lemma nnrat_cast_lt_ennreal {p q : ℚ≥0} : (p : ℝ≥0∞) < (q : ℝ≥0∞) ↔ p < q := by
  rw [← ENNReal.coe_nnratCast p, ← ENNReal.coe_nnratCast q, ENNReal.coe_lt_coe, NNRat.cast_lt]

private lemma mem_finset_sup_opens_iff {X : Type*} [TopologicalSpace X] {ι : Type*}
    {s : Finset ι} {f : ι → Opens X} {x : X} : x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Opens.mem_sup, ih]
    constructor
    · rintro (hx | ⟨i, his, hxi⟩)
      · exact ⟨a, Finset.mem_insert_self a s, hx⟩
      · exact ⟨i, Finset.mem_insert_of_mem his, hxi⟩
    · rintro ⟨i, hi, hxi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hxi
      · exact Or.inr ⟨i, his, hxi⟩

/-- Membership characterization for a finite join `F.sup (IdealSpace.basicOpen r)`. -/
@[simp, grind =]
theorem mem_finset_sup_basicOpen_iff {α : Type*} {r : α → α → Prop} {F : Finset α}
    {I : IdealSpace r} : I ∈ F.sup (IdealSpace.basicOpen r) ↔ ∃ b ∈ F, b ∈ I := by
  rw [mem_finset_sup_opens_iff]
  simp only [IdealSpace.mem_basicOpen_iff]

/-- Inclusion characterization for a finite join `F.sup (IdealSpace.basicOpen r) ≤ U`. -/
theorem finset_sup_basicOpen_le_iff {α : Type*} {r : α → α → Prop} {F : Finset α}
    {U : Opens (IdealSpace r)} :
    F.sup (IdealSpace.basicOpen r) ≤ U ↔ ∀ b ∈ F, IdealSpace.basicOpen r b ≤ U :=
  Finset.sup_le_iff

end CastAndOpenHelpers

/-! ### Candidate maps `fVSet` and `gVFun` -/

section CandidateMaps

/-- The subset of `α →₀ ℚ≥0` associated to a valuation `ν : ValuationSpace (IdealSpace r)`. -/
def fVSet {α : Type*} (r : α → α → Prop) (ν : ValuationSpace (IdealSpace r)) :
    Set (α →₀ ℚ≥0) :=
  {s | ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
    (∑ b ∈ F, (s b : ℝ≥0∞)) < ν (F.sup (IdealSpace.basicOpen r))}

/-- Definitional unfolding of `fVSet`. -/
theorem fVSet_def {α : Type*} (r : α → α → Prop) (ν : ValuationSpace (IdealSpace r)) :
    fVSet r ν =
      {s : α →₀ ℚ≥0 | ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
        (∑ b ∈ F, (s b : ℝ≥0∞)) < ν (F.sup (IdealSpace.basicOpen r))} := by
  rfl

/-- Membership characterization for `fVSet`. -/
@[simp, grind =]
theorem mem_fVSet_iff {α : Type*} {r : α → α → Prop} {ν : ValuationSpace (IdealSpace r)}
    {s : α →₀ ℚ≥0} :
    s ∈ fVSet r ν ↔ ∀ F : Finset α, F.Nonempty → F ⊆ s.support →
      (∑ b ∈ F, (s b : ℝ≥0∞)) < ν (F.sup (IdealSpace.basicOpen r)) :=
  Iff.rfl

/-- The zero element `0 : α →₀ ℚ≥0` belongs to `fVSet r ν` for every valuation `ν`. -/
theorem zero_mem_fVSet {α : Type*} (r : α → α → Prop) (ν : ValuationSpace (IdealSpace r)) :
    (0 : α →₀ ℚ≥0) ∈ fVSet r ν := by
  intro F ⟨b, hb⟩ hF
  have hmem := hF hb
  simp at hmem

/-- `fVSet r ν` is downward-closed with respect to `precV r`. -/
theorem fVSet_lower {α : Type*} {r : α → α → Prop} {ν : ValuationSpace (IdealSpace r)}
    {s t : α →₀ ℚ≥0} (hst : precV r s t) (ht : t ∈ fVSet r ν) : s ∈ fVSet r ν := by
  classical
  intro F hF hFs
  rw [precV_iff] at hst
  let G : Finset α := t.support.filter (fun c ↦ ∃ b ∈ F, r b c)
  have hlt_q : (∑ b ∈ F, s b) < ∑ c ∈ G, t c := hst F hF hFs
  have hG_ne : G.Nonempty :=
    finset_nonempty_of_sum_pos ((Finset.sum_nonneg fun _ _ ↦ zero_le).trans_lt hlt_q)
  have hlt_e : (∑ b ∈ F, (s b : ℝ≥0∞)) < ∑ c ∈ G, (t c : ℝ≥0∞) := by
    rw [nnrat_cast_sum_ennreal, nnrat_cast_sum_ennreal, nnrat_cast_lt_ennreal]
    exact hlt_q
  have hsup_le : G.sup (IdealSpace.basicOpen r) ≤ F.sup (IdealSpace.basicOpen r) := by
    rw [Finset.sup_le_iff]
    intro c hc
    obtain ⟨b, hbF, hbc⟩ := (Finset.mem_filter.mp hc).2
    exact (IdealSpace.basicOpen_mono hbc).trans (Finset.le_sup hbF)
  exact hlt_e.trans ((ht G hG_ne (Finset.filter_subset _ _)).trans_le (ν.mono hsup_le))

/-- The open-set value function `gVFun r I : Opens (IdealSpace r) → ℝ≥0∞` associated to an
ideal `I : IdealSpace (precV r)`. -/
def gVFun {α : Type*} (r : α → α → Prop) (I : IdealSpace (precV r))
    (U : Opens (IdealSpace r)) : ℝ≥0∞ :=
  sSup ((fun s : α →₀ ℚ≥0 ↦ ∑ b ∈ s.support, (s b : ℝ≥0∞)) ''
    {s ∈ I | ∀ b ∈ s.support, IdealSpace.basicOpen r b ≤ U})

/-- Definitional unfolding of `gVFun`. -/
theorem gVFun_def {α : Type*} (r : α → α → Prop) (I : IdealSpace (precV r))
    (U : Opens (IdealSpace r)) :
    gVFun r I U = sSup ((fun s : α →₀ ℚ≥0 ↦ ∑ b ∈ s.support, (s b : ℝ≥0∞)) ''
      {s ∈ I | ∀ b ∈ s.support, IdealSpace.basicOpen r b ≤ U}) := by
  rfl

/-- Lower-bound introduction rule for `gVFun`. -/
theorem le_gVFun {α : Type*} {r : α → α → Prop} {I : IdealSpace (precV r)}
    {U : Opens (IdealSpace r)} {s : α →₀ ℚ≥0} (hsI : s ∈ I)
    (hsU : ∀ b ∈ s.support, IdealSpace.basicOpen r b ≤ U) :
    (∑ b ∈ s.support, (s b : ℝ≥0∞)) ≤ gVFun r I U :=
  le_sSup ⟨s, ⟨hsI, hsU⟩, rfl⟩

/-- Upper-bound characterization for `gVFun`. -/
theorem gVFun_le_iff {α : Type*} {r : α → α → Prop} {I : IdealSpace (precV r)}
    {U : Opens (IdealSpace r)} {q : ℝ≥0∞} :
    gVFun r I U ≤ q ↔
      ∀ s ∈ I, (∀ b ∈ s.support, IdealSpace.basicOpen r b ≤ U) →
        (∑ b ∈ s.support, (s b : ℝ≥0∞)) ≤ q := by
  rw [gVFun_def, sSup_le_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h s hsI hsU ↦ h _ s hsI hsU rfl, fun h _ s hsI hsU hx ↦ hx ▸ h s hsI hsU⟩

/-- Monotonicity of `gVFun r I` with respect to open-set inclusion. -/
@[gcongr]
theorem gVFun_mono {α : Type*} {r : α → α → Prop} {I : IdealSpace (precV r)}
    {U V : Opens (IdealSpace r)} (hUV : U ≤ V) : gVFun r I U ≤ gVFun r I V :=
  gVFun_le_iff.mpr fun _ hsI hsU ↦ le_gVFun hsI fun b hb ↦ (hsU b hb).trans hUV

/-- Bundled monotonicity statement for `gVFun r I`. -/
theorem gVFun_monotone {α : Type*} (r : α → α → Prop) (I : IdealSpace (precV r)) :
    Monotone (gVFun r I) :=
  fun _ _ hUV ↦ gVFun_mono hUV

/-- Strict lower-bound characterization for `gVFun`. -/
theorem lt_gVFun_iff {α : Type*} {r : α → α → Prop} {I : IdealSpace (precV r)}
    {U : Opens (IdealSpace r)} {q : ℝ≥0∞} :
    q < gVFun r I U ↔
      ∃ s ∈ I, (∀ b ∈ s.support, IdealSpace.basicOpen r b ≤ U) ∧
        q < ∑ b ∈ s.support, (s b : ℝ≥0∞) := by
  rw [gVFun_def, lt_sSup_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨s, ⟨hsI, hsU⟩, rfl⟩, hq⟩ ↦ ⟨s, hsI, hsU, hq⟩,
    fun ⟨s, hsI, hsU, hq⟩ ↦ ⟨_, ⟨s, ⟨hsI, hsU⟩, rfl⟩, hq⟩⟩

end CandidateMaps

/-! ### Intersections, differences, and telescoping sums on upper sets -/

section SumOfDifferences

/-- The finite intersection `U_G = ⋂ b ∈ G, [b]_r` bundled as an open subset of `IdealSpace r`. -/
def interBasicOpen {α : Type*} (r : α → α → Prop) (G : Finset α) : Opens (IdealSpace r) :=
  G.inf (IdealSpace.basicOpen r)

/-- The collar open subset `V_G = U_G ∩ ⋃ b ∈ D \ G, [b]_r` bundled in `Opens (IdealSpace r)`. -/
def diffBasicOpen {α : Type*} (r : α → α → Prop) (D G : Finset α) : Opens (IdealSpace r) :=
  let _ := Classical.decEq α
  interBasicOpen r G ⊓ (D \ G).sup (IdealSpace.basicOpen r)

/-- Definitional unfolding of `interBasicOpen`. -/
theorem interBasicOpen_def {α : Type*} (r : α → α → Prop) (G : Finset α) :
    interBasicOpen r G = G.inf (IdealSpace.basicOpen r) := by
  rfl

/-- Definitional unfolding of `diffBasicOpen`. -/
theorem diffBasicOpen_def {α : Type*} [DecidableEq α] (r : α → α → Prop) (D G : Finset α) :
    diffBasicOpen r D G = interBasicOpen r G ⊓ (D \ G).sup (IdealSpace.basicOpen r) := by
  dsimp only [diffBasicOpen]
  congr!

/-- `diffBasicOpen r D G` is always contained in `interBasicOpen r G`. -/
theorem diffBasicOpen_le_interBasicOpen {α : Type*} (r : α → α → Prop) (D G : Finset α) :
    diffBasicOpen r D G ≤ interBasicOpen r G := by
  dsimp only [diffBasicOpen]
  exact inf_le_left

/-- Membership characterization for `interBasicOpen r G`. -/
@[simp, grind =]
theorem mem_interBasicOpen_iff {α : Type*} {r : α → α → Prop} {G : Finset α}
    {I : IdealSpace r} : I ∈ interBasicOpen r G ↔ ∀ b ∈ G, b ∈ I := by
  classical
  rw [interBasicOpen_def]
  induction G using Finset.induction_on with
  | empty => simp
  | @insert a G ha ih =>
    rw [Finset.inf_insert, Opens.mem_inf, IdealSpace.mem_basicOpen_iff, ih]
    constructor
    · intro ⟨haI, hGI⟩ b hb
      rcases Finset.mem_insert.mp hb with rfl | hbG
      · exact haI
      · exact hGI b hbG
    · intro h
      exact ⟨h a (Finset.mem_insert_self a G), fun b hbG ↦ h b (Finset.mem_insert_of_mem hbG)⟩

/-- Membership characterization for `diffBasicOpen r D G`. -/
@[simp, grind =]
theorem mem_diffBasicOpen_iff {α : Type*} {r : α → α → Prop} {D G : Finset α}
    {I : IdealSpace r} :
    I ∈ diffBasicOpen r D G ↔ (∀ b ∈ G, b ∈ I) ∧ ∃ b ∈ D, b ∉ G ∧ b ∈ I := by
  classical
  rw [diffBasicOpen_def, Opens.mem_inf, mem_interBasicOpen_iff, mem_finset_sup_basicOpen_iff]
  simp only [Finset.mem_sdiff, and_assoc]

/-- Antitonicity of `interBasicOpen r`: `F ⊆ G` implies
`interBasicOpen r G ≤ interBasicOpen r F`. -/
theorem interBasicOpen_antitone {α : Type*} {r : α → α → Prop} {F G : Finset α}
    (hFG : F ⊆ G) : interBasicOpen r G ≤ interBasicOpen r F := by
  intro I hI
  rw [mem_interBasicOpen_iff] at hI ⊢
  exact fun b hbF ↦ hI b (hFG hbF)

private lemma diffBasicOpen_eq_inter_sup_erase {α : Type*} [DecidableEq α]
    {r : α → α → Prop} {D : Finset α} {P : Finset (Finset α)}
    (hP_sub : ∀ G ∈ P, G.Nonempty ∧ G ⊆ D)
    (hP_up : ∀ ⦃F G : Finset α⦄, F ∈ P → F ⊆ G → G ⊆ D → G ∈ P)
    {F : Finset α} (hFP : F ∈ P) (hF_min : ∀ G ∈ P, F.card ≤ G.card) :
    diffBasicOpen r D F = interBasicOpen r F ⊓ (P.erase F).sup (interBasicOpen r) := by
  refine le_antisymm ?_ ?_
  · intro I hI
    rw [mem_diffBasicOpen_iff] at hI
    obtain ⟨hIF, b, hbD, hbF, hbI⟩ := hI
    let G : Finset α := insert b F
    have hFG : F ⊆ G := Finset.subset_insert b F
    have hGD : G ⊆ D := Finset.insert_subset_iff.mpr ⟨hbD, (hP_sub F hFP).2⟩
    have hGP : G ∈ P := hP_up hFP hFG hGD
    have hGF : G ≠ F := fun h ↦ hbF (h ▸ Finset.mem_insert_self b F)
    have hG_erase : G ∈ P.erase F := Finset.mem_erase.mpr ⟨hGF, hGP⟩
    have hIG : I ∈ interBasicOpen r G := by
      rw [mem_interBasicOpen_iff]
      intro x hxG
      rcases Finset.mem_insert.mp hxG with rfl | hxF
      · exact hbI
      · exact hIF x hxF
    refine ⟨mem_interBasicOpen_iff.mpr hIF, ?_⟩
    exact (Finset.le_sup (f := interBasicOpen r) hG_erase) hIG
  · intro I hI
    rw [Opens.mem_inf, mem_finset_sup_opens_iff] at hI
    obtain ⟨hIF, G, hG_erase, hIG⟩ := hI
    obtain ⟨hGF, hGP⟩ := Finset.mem_erase.mp hG_erase
    have hnot_sub : ¬ G ⊆ F := fun hsub ↦
      hGF (Finset.eq_of_subset_of_card_le hsub (hF_min G hGP))
    obtain ⟨b, hbG, hbF⟩ := Finset.not_subset.mp hnot_sub
    have hbD : b ∈ D := (hP_sub G hGP).2 hbG
    have hbI : b ∈ I := mem_interBasicOpen_iff.mp hIG b hbG
    rw [mem_diffBasicOpen_iff]
    exact ⟨mem_interBasicOpen_iff.mp hIF, b, hbD, hbF, hbI⟩

/-- Telescoping sum-of-differences identity over an upper set `P` of nonempty subsets of `D`:
if every `G ∈ P` has `ν (interBasicOpen r G) < ⊤`, then
`∑ G ∈ P, (ν (interBasicOpen r G) - ν (diffBasicOpen r D G)) = ν (P.sup (interBasicOpen r))`. -/
theorem sum_sub_eq_sup {α : Type*} {r : α → α → Prop} (D : Finset α) (P : Finset (Finset α))
    (hP_sub : ∀ G ∈ P, G.Nonempty ∧ G ⊆ D)
    (hP_up : ∀ ⦃F G : Finset α⦄, F ∈ P → F ⊆ G → G ⊆ D → G ∈ P)
    (ν : ValuationSpace (IdealSpace r))
    (hν : ∀ G ∈ P, ν (interBasicOpen r G) < ⊤) :
    (∑ G ∈ P, (ν (interBasicOpen r G) - ν (diffBasicOpen r D G))) =
      ν (P.sup (interBasicOpen r)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ P : Finset (Finset α), P.card = n →
      (∀ G ∈ P, G.Nonempty ∧ G ⊆ D) →
      (∀ ⦃F G : Finset α⦄, F ∈ P → F ⊆ G → G ⊆ D → G ∈ P) →
      (∀ G ∈ P, ν (interBasicOpen r G) < ⊤) →
      (∑ G ∈ P, (ν (interBasicOpen r G) - ν (diffBasicOpen r D G))) =
        ν (P.sup (interBasicOpen r)) from
    h P.card P rfl hP_sub hP_up hν
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hcard hsub hup hfin
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · simp
    · obtain ⟨F, hFP, hF_min⟩ := P.exists_min_image Finset.card hPne
      have h_erase_card : (P.erase F).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hFP
      have h_erase_sub : ∀ G ∈ P.erase F, G.Nonempty ∧ G ⊆ D :=
        fun G hG ↦ hsub G (Finset.mem_of_mem_erase hG)
      have h_erase_up : ∀ ⦃F' G' : Finset α⦄,
          F' ∈ P.erase F → F' ⊆ G' → G' ⊆ D → G' ∈ P.erase F := by
        intro F' G' hF' hF'G' hG'D
        obtain ⟨hF'F, hF'P⟩ := Finset.mem_erase.mp hF'
        have hG'P : G' ∈ P := hup hF'P hF'G' hG'D
        have hG'F : G' ≠ F := fun h ↦
          hF'F (Finset.eq_of_subset_of_card_le (h ▸ hF'G') (hF_min F' hF'P))
        exact Finset.mem_erase.mpr ⟨hG'F, hG'P⟩
      have h_erase_fin : ∀ G ∈ P.erase F, ν (interBasicOpen r G) < ⊤ :=
        fun G hG ↦ hfin G (Finset.mem_of_mem_erase hG)
      have hIH := ih (P.erase F).card h_erase_card (P.erase F) rfl
        h_erase_sub h_erase_up h_erase_fin
      let W : Opens (IdealSpace r) := (P.erase F).sup (interBasicOpen r)
      have h_sup : P.sup (interBasicOpen r) = interBasicOpen r F ⊔ W := by
        rw [← Finset.insert_erase hFP, Finset.sup_insert]
      have h_diff : diffBasicOpen r D F = interBasicOpen r F ⊓ W :=
        diffBasicOpen_eq_inter_sup_erase hsub hup hFP hF_min
      have hd_le : ν (diffBasicOpen r D F) ≤ ν (interBasicOpen r F) :=
        ν.mono (diffBasicOpen_le_interBasicOpen r D F)
      have hd_ne : ν (diffBasicOpen r D F) ≠ ⊤ :=
        (hd_le.trans_lt (hfin F hFP)).ne
      rw [← Finset.add_sum_erase P _ hFP, hIH]
      change (ν (interBasicOpen r F) - ν (diffBasicOpen r D F)) + ν W =
        ν (P.sup (interBasicOpen r))
      rw [← ENNReal.add_left_inj hd_ne]
      calc
        (ν (interBasicOpen r F) - ν (diffBasicOpen r D F)) + ν W + ν (diffBasicOpen r D F)
            = (ν (interBasicOpen r F) - ν (diffBasicOpen r D F) +
                ν (diffBasicOpen r D F)) + ν W := by
              ac_rfl
        _ = ν (interBasicOpen r F) + ν W := by
              rw [tsub_add_cancel_of_le hd_le]
        _ = ν (interBasicOpen r F ⊔ W) + ν (interBasicOpen r F ⊓ W) :=
              ν.modular (interBasicOpen r F) W
        _ = ν (P.sup (interBasicOpen r)) + ν (diffBasicOpen r D F) := by
              rw [h_sup, h_diff]

end SumOfDifferences

/-! ### Non-degenerate witness on `IdealSpace.parityLt` -/

section Witness

/-- The singleton `{0}` is an ideal with respect to `precV r`. -/
theorem isIdeal_singleton_zero {α : Type*} (r : α → α → Prop) :
    IsIdeal (precV r) {(0 : α →₀ ℚ≥0)} := by
  rw [isIdeal_iff]
  refine ⟨⟨0, rfl⟩, fun a b ha hba ↦ ?_, fun a b ha hb ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at ha ⊢
    rw [ha, precV_zero_iff] at hba
    exact hba
  · rw [Set.mem_singleton_iff] at ha hb
    exact ⟨0, rfl, ha ▸ zero_precV r 0, hb ▸ zero_precV r 0⟩

/-- The trivial ideal `{0}` in `IdealSpace (precV r)` for any relation `r : α → α → Prop`. -/
def zeroIdeal {α : Type*} (r : α → α → Prop) : IdealSpace (precV r) where
  carrier := {(0 : α →₀ ℚ≥0)}
  isIdeal' := isIdeal_singleton_zero r

/-- Definitional unfolding of `zeroIdeal`. -/
theorem zeroIdeal_def {α : Type*} (r : α → α → Prop) :
    zeroIdeal r = ⟨{(0 : α →₀ ℚ≥0)}, isIdeal_singleton_zero r⟩ := by
  rfl

/-- Coercing `zeroIdeal r` to `Set (α →₀ ℚ≥0)` returns `{0}`. -/
@[simp, grind =]
theorem coe_zeroIdeal {α : Type*} (r : α → α → Prop) :
    ((zeroIdeal r : IdealSpace (precV r)) : Set (α →₀ ℚ≥0)) = {(0 : α →₀ ℚ≥0)} := by
  rw [zeroIdeal_def, IdealSpace.coe_mk]

/-- Membership characterization for `zeroIdeal r`: `s ∈ zeroIdeal r ↔ s = 0`. -/
@[simp, grind =]
theorem mem_zeroIdeal_iff {α : Type*} {r : α → α → Prop} {s : α →₀ ℚ≥0} :
    s ∈ zeroIdeal r ↔ s = 0 := by
  rw [← SetLike.mem_coe, coe_zeroIdeal, Set.mem_singleton_iff]

private lemma eq_singleton_of_nonempty_subset_single_support {α : Type*} {a : α} {q : ℚ≥0}
    (hq : q ≠ 0) {F : Finset α} (hF : F.Nonempty) (hFs : F ⊆ (Finsupp.single a q).support) :
    F = {a} := by
  rw [Finsupp.support_single a hq, Finset.subset_singleton_iff] at hFs
  rcases hFs with rfl | hF_eq
  · exact absurd rfl hF.ne_empty
  · exact hF_eq

private lemma parityLt_two_mul_succ (i : ℕ) :
    IdealSpace.parityLt (2 * i) (2 * (i + 1)) := by
  rw [IdealSpace.parityLt_def]
  exact ⟨by omega, by omega⟩

/-- On the parity-preserving order `IdealSpace.parityLt`, `precV` admits a nontrivial strictly
ascending pair inside `fVSet` of a Dirac valuation. -/
theorem witness_precV_chain_mem_fVSet :
    ∃ (I0 : IdealSpace IdealSpace.parityLt) (s0 s1 : ℕ →₀ ℚ≥0),
      s0 ≠ 0 ∧ precV IdealSpace.parityLt s0 s1 ∧
        s1 ∈ fVSet IdealSpace.parityLt (ValuationSpace.dirac I0) := by
  let I0 : IdealSpace IdealSpace.parityLt :=
    IdealSpace.chainIdeal IdealSpace.parityLt_isTrans (fun i ↦ 2 * i) parityLt_two_mul_succ
  let s0 : ℕ →₀ ℚ≥0 := Finsupp.single 0 (1 / 2)
  let s1 : ℕ →₀ ℚ≥0 := Finsupp.single 2 (3 / 4)
  refine ⟨I0, s0, s1, ?_, ?_, ?_⟩
  · intro h
    have h0 := DFunLike.congr_fun h 0
    simp [s0] at h0
  classical
  · rw [precV_iff]
    intro F hF hFs
    have hF_eq : F = {0} :=
      eq_singleton_of_nonempty_subset_single_support (by norm_num) hF hFs
    subst hF_eq
    have hs1_sup : s1.support = {2} := Finsupp.support_single 2 (by norm_num)
    have h02 : IdealSpace.parityLt 0 2 := by
      rw [IdealSpace.parityLt_def]
      exact ⟨by decide, by decide⟩
    have hfilt : s1.support.filter (fun c ↦ ∃ b ∈ ({0} : Finset ℕ), IdealSpace.parityLt b c) =
        {2} := by
      ext c
      simp only [Finset.mem_filter, hs1_sup, Finset.mem_singleton]
      exact ⟨fun ⟨hc, _⟩ ↦ hc, fun hc ↦ ⟨hc, 0, rfl, hc ▸ h02⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
    simp only [s0, s1, Finsupp.single_eq_same]
    norm_num
  · intro F hF hFs
    have hF_eq : F = {2} :=
      eq_singleton_of_nonempty_subset_single_support (by norm_num) hF hFs
    subst hF_eq
    have h2I0 : (2 : ℕ) ∈ I0 := by
      rw [IdealSpace.mem_chainIdeal_iff]
      refine ⟨2, ?_⟩
      rw [IdealSpace.parityLt_def]
      exact ⟨by decide, by decide⟩
    have hsup_mem : I0 ∈ ({2} : Finset ℕ).sup (IdealSpace.basicOpen IdealSpace.parityLt) :=
      mem_finset_sup_basicOpen_iff.mpr ⟨2, Finset.mem_singleton_self 2, h2I0⟩
    rw [Finset.sum_singleton, ValuationSpace.dirac_apply_of_mem hsup_mem]
    simp only [s1, Finsupp.single_eq_same]
    rw [← ENNReal.coe_nnratCast, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact_mod_cast (by norm_num : (3 / 4 : ℚ≥0) < 1)

end Witness

end Papers.arxiv_2106_15780
