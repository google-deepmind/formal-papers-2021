module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. Gray, Nik Ruškuc, "ON GROUPS OF
   UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS", arXiv:2103.02995v2,
   https://arxiv.org/abs/2103.02995, DOI: https://doi.org/10.1017/s1474748023000439. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02995.OmittedMarkers

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 3 (Part 2C): Poset-Marker Substitutions and Corollary 3.13

Formalizes the non-cyclically-reduced boundary counterexample for Theorem 3.8, the poset-marker
generalization Theorem 3.11, Remark 3.12 (L1340–1343), and Corollary 3.13
of Gray and Ruškuc, *On groups of units of special and one-relator
inverse monoids* (`arXiv:2103.02995v2`), under standard Lean axioms.

## Main declarations

- `markers_counterexample_not_cyclicallyReduced`: concrete counterexample on `Fin 2` and `Fin 3`
  showing that non-cyclically-reduced pieces can collapse when a relator omits a generator.
- `IsPosetMarkerType1`, `IsPosetMarkerType2`, `HasPosetMarkersRaw`, `HasPosetMarkers`:
  poset-marker conditions `(i)` and `(ii)` of Theorem 3.11, in both raw form and the repaired
  form requiring type-`(i)` markers to survive cyclic reduction.
- `hasPosetMarkersRaw_of_private_markers`, `hasPosetMarkers_of_private_markers`: Remark 3.12
  (L1340–1343) viewing private markers as the special case where every index satisfies `(i)`.
- `freeForSubstitutionFreeGroup_of_poset_markers_of_all_mem`,
  `freeForSubstitutionFreeGroup_of_poset_markers_of_nontrivial_support`,
  `freeForSubstitutionFreeGroup_of_poset_markers`, `freeForOneRelator_of_poset_markers`,
  `freeForOneRelator_of_poset_markers_raw_cyclicallyReduce`: Theorem 3.11.
- `units_mulEquiv_sandwiched_of_poset_markers`, `units_mulEquiv_presentedGroup_of_poset_markers`,
  `units_mulEquiv_presentedGroup_prod_of_poset_markers`, `isOneRelatorGroup_units_of_poset_markers`:
  Corollary 3.13.

## Source correspondence

- Theorem 3.8 (`main.tex` L1130–1139).
- Theorem 3.11 (L1322–1338, proof L1345–1389) and Remark 3.12 (L1340–1343).
  Note the harmless typos at L1337 (`$p_1, \dots, p_m$` for `$p_1, \dots, p_n$`) and L1347
  (`$1 \le m \le n$` for `$0 \le m \le n$`).
- Corollary 3.13 (L1392–1406).

## Formalization notes

- In Theorem 3.8 and condition `(i)` of Theorem 3.11, when a relator `r` omits some generator
  (e.g., `r = x₁` on `X = {x₁, x₂}`) and `p₁ = a c a⁻¹`, `p₂ = b c b⁻¹` over `A = {a, b, c}`,
  the private marker `a` cancels upon cyclic reduction of `r(p₁, p₂) = a c a⁻¹`, forcing
  `c = 1` and collapsing `p₂` to `1` (`markers_counterexample_not_cyclicallyReduced`). Both
  theorems hold unconditionally when all generators of `X` appear in `cyclicallyReduce r`, when
  `cyclicallyReduce r` has support of size `≥ 2`, or when type-`(i)` markers survive cyclic
  reduction of each `p i` (type-`(ii)` markers always survive cyclic reduction because their
  reduced-word count is `1`).
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib

universe u v w

/-! ## 1. Boundary Counterexample for Non-Cyclically-Reduced Pieces -/

/-- Counterexample showing that in Theorem 3.8 (and condition `(i)` of Theorem 3.11), private
markers do not guarantee `FreeForSubstitutionFreeGroup p {r}` when `r` omits a generator and `p i`
is not cyclically reduced: for `r = x₀` on `Fin 2` and `p 0 = a c a⁻¹`, `p 1 = b c b⁻¹` on
`Fin 3`, private markers `0, 1` exist, yet `p 1` collapses to `1` in
`PresentedGroup (FreeGroup.lift p '' {r})`. -/
theorem markers_counterexample_not_cyclicallyReduced :
    let r : FreeGroup (Fin 2) := FreeGroup.of 0
    let p : Fin 2 → FreeGroup (Fin 3)
      | 0 => FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹
      | 1 => FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 1)⁻¹
    let a_mark : Fin 2 → Fin 3
      | 0 => 0
      | 1 => 1
    (∀ i : Fin 2, a_mark i ∈ letterSet (p i)) ∧
      (∀ i j : Fin 2, j ≠ i → a_mark i ∉ letterSet (p j)) ∧
      ¬ FreeForSubstitutionFreeGroup p {r} := by
  intro r p a_mark
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [p, a_mark, mem_letterSet_iff] <;> decide
  · intro i j hne; fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · simp only [p, a_mark, mem_letterSet_iff]; decide
    · simp only [p, a_mark, mem_letterSet_iff]; decide
    · exact (hne rfl).elim
  · intro hfree
    have hinj := freeForSubstitutionFreeGroup_iff.mp hfree
    let ε : Fin 2 → Multiplicative ℤ
      | 0 => 1
      | 1 => Multiplicative.ofAdd 1
    have hε : ∀ w ∈ ({r} : Set (FreeGroup (Fin 2))), FreeGroup.lift ε w = 1 := by
      rintro w rfl; simp [r, ε]
    have hne1 : (PresentedGroup.of 1 : PresentedGroup {r}) ≠ 1 := by
      intro h1
      have h0 := congrArg (PresentedGroup.toGroup hε) h1
      simp [PresentedGroup.of, PresentedGroup.toGroup_mk, ε] at h0
    have hmem_a : FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ ∈
        Subgroup.normalClosure (FreeGroup.lift p '' ({r} : Set (FreeGroup (Fin 2)))) :=
      Subgroup.subset_normalClosure ⟨r, rfl, by simp [r, p]⟩
    have hc_mem : FreeGroup.of (2 : Fin 3) ∈
        Subgroup.normalClosure (FreeGroup.lift p '' ({r} : Set (FreeGroup (Fin 2)))) := by
      have hconj := Subgroup.normalClosure_normal.conj_mem _ hmem_a (FreeGroup.of (0 : Fin 3))⁻¹
      simpa [mul_assoc] using hconj
    have hb_mem : FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 1)⁻¹ ∈
        Subgroup.normalClosure (FreeGroup.lift p '' ({r} : Set (FreeGroup (Fin 2)))) :=
      Subgroup.normalClosure_normal.conj_mem _ hc_mem (FreeGroup.of (1 : Fin 3))
    have hmap1 : freeForSubstFreeGroupHom p {r} (PresentedGroup.of 1) = 1 := by
      rw [freeForSubstFreeGroupHom_of]
      exact (QuotientGroup.eq_one_iff (p 1)).mpr hb_mem
    exact hne1 (hinj (hmap1.trans (map_one _).symm))

/-! ## 2. Poset-Marker Conditions (Theorem 3.11 & Remark 3.12, L1322–1343) -/

/-- Condition `(i)` of Theorem 3.11 (L1329–1330): `c i` is the unique marker
letter of `Set.range c` appearing in `p i`. -/
def IsPosetMarkerType1 {α : Type u} [DecidableEq α] {β : Type v}
    (p : β → FreeGroup α) (c : β → α) (i : β) : Prop :=
  letterSet (p i) ∩ Set.range c = {c i}

/-- Definitional unfolding of `IsPosetMarkerType1`. -/
theorem isPosetMarkerType1_def {α : Type u} [DecidableEq α] {β : Type v}
    (p : β → FreeGroup α) (c : β → α) (i : β) :
    IsPosetMarkerType1 p c i = (letterSet (p i) ∩ Set.range c = {c i}) := by rfl

@[simp] theorem isPosetMarkerType1_iff {α : Type u} [DecidableEq α] {β : Type v}
    {p : β → FreeGroup α} {c : β → α} {i : β} :
    IsPosetMarkerType1 p c i ↔ letterSet (p i) ∩ Set.range c = {c i} := by
  rw [isPosetMarkerType1_def]

/-- Condition `(ii)` of Theorem 3.11 (L1331–1335): `c i` occurs precisely once
in `(p i).toWord`, and removing `⋃ j < i, c(p j)` from `c(p i)` leaves `{c i}`. -/
def IsPosetMarkerType2 {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) (c : β → α) (i : β) : Prop :=
  ((p i).toWord.map Prod.fst).count (c i) = 1 ∧
    (letterSet (p i) ∩ Set.range c) \
        (⋃ (j : β) (_ : j < i), letterSet (p j) ∩ Set.range c) =
      {c i}

/-- Definitional unfolding of `IsPosetMarkerType2`. -/
theorem isPosetMarkerType2_def {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) (c : β → α) (i : β) :
    IsPosetMarkerType2 p c i =
      (((p i).toWord.map Prod.fst).count (c i) = 1 ∧
        (letterSet (p i) ∩ Set.range c) \
            (⋃ (j : β) (_ : j < i), letterSet (p j) ∩ Set.range c) =
          {c i}) := by rfl

@[simp] theorem isPosetMarkerType2_iff {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} {c : β → α} {i : β} :
    IsPosetMarkerType2 p c i ↔
      ((p i).toWord.map Prod.fst).count (c i) = 1 ∧
        (letterSet (p i) ∩ Set.range c) \
            (⋃ (j : β) (_ : j < i), letterSet (p j) ∩ Set.range c) =
          {c i} := by
  rw [isPosetMarkerType2_def]

/-- Raw poset-marker hypothesis from Theorem 3.11 without requiring type-`(i)` markers to survive
cyclic reduction of `p i`. -/
def HasPosetMarkersRaw {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) : Prop :=
  ∃ c : β → α, Function.Injective c ∧
    ∀ i : β, IsPosetMarkerType1 p c i ∨ IsPosetMarkerType2 p c i

/-- Definitional unfolding of `HasPosetMarkersRaw`. -/
theorem hasPosetMarkersRaw_def {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) :
    HasPosetMarkersRaw p =
      (∃ c : β → α, Function.Injective c ∧
        ∀ i : β, IsPosetMarkerType1 p c i ∨ IsPosetMarkerType2 p c i) := by rfl

@[simp] theorem hasPosetMarkersRaw_iff {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} :
    HasPosetMarkersRaw p ↔
      ∃ c : β → α, Function.Injective c ∧
        ∀ i : β, IsPosetMarkerType1 p c i ∨ IsPosetMarkerType2 p c i := by
  rw [hasPosetMarkersRaw_def]

/-- Repaired poset-marker condition for arbitrary (possibly generator-omitting) one-relator
substitutions: every index satisfies condition `(i)` with marker surviving cyclic reduction of
`p i`, or condition `(ii)` (whose single-occurrence marker always survives cyclic reduction). -/
def HasPosetMarkers {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) : Prop :=
  ∃ c : β → α, Function.Injective c ∧
    ∀ i : β, (IsPosetMarkerType1 p c i ∧ c i ∈ letterSet (cyclicallyReduce (p i))) ∨
      IsPosetMarkerType2 p c i

/-- Definitional unfolding of `HasPosetMarkers`. -/
theorem hasPosetMarkers_def {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) :
    HasPosetMarkers p =
      (∃ c : β → α, Function.Injective c ∧
        ∀ i : β, (IsPosetMarkerType1 p c i ∧ c i ∈ letterSet (cyclicallyReduce (p i))) ∨
          IsPosetMarkerType2 p c i) := by rfl

@[simp] theorem hasPosetMarkers_iff {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} :
    HasPosetMarkers p ↔
      ∃ c : β → α, Function.Injective c ∧
        ∀ i : β, (IsPosetMarkerType1 p c i ∧ c i ∈ letterSet (cyclicallyReduce (p i))) ∨
          IsPosetMarkerType2 p c i := by
  rw [hasPosetMarkers_def]

/-- Every `HasPosetMarkers` family satisfies `HasPosetMarkersRaw`. -/
theorem HasPosetMarkers.raw {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} (hp : HasPosetMarkers p) : HasPosetMarkersRaw p := by
  rcases hp with ⟨c, hinj, hc⟩
  exact ⟨c, hinj, fun i ↦ (hc i).elim (fun h ↦ Or.inl h.1) Or.inr⟩

/-- Every `HasPosetMarkersRaw` family whose words `p i` are cyclically reduced satisfies
`HasPosetMarkers`. -/
theorem hasPosetMarkers_of_cyclicallyReduced {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} (hp_cr : ∀ i : β, FreeGroup.IsCyclicallyReduced (p i).toWord)
    (hp : HasPosetMarkersRaw p) : HasPosetMarkers p := by
  rcases hp with ⟨c, hinj, hc⟩
  refine ⟨c, hinj, fun i ↦ ?_⟩
  rcases hc i with h₁ | h₂
  · refine Or.inl ⟨h₁, ?_⟩
    rw [cyclicallyReduce_eq_self (hp_cr i)]
    have hmem : c i ∈ ({c i} : Set α) := rfl
    rw [← isPosetMarkerType1_iff.mp h₁] at hmem
    exact hmem.1
  · exact Or.inr h₂

/-- Remark 3.12 (L1340–1343): any private-marker family `p` satisfies `HasPosetMarkersRaw p` via
condition `(i)` (`IsPosetMarkerType1`) at every index. -/
theorem hasPosetMarkersRaw_of_private_markers {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    HasPosetMarkersRaw p := by
  refine ⟨a, injective_of_private_markers ha_mem ha_priv, fun i ↦ Or.inl ?_⟩
  rw [isPosetMarkerType1_iff]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, j, rfl⟩
    by_contra hne
    exact absurd hx (ha_priv j i (fun h ↦ hne (congrArg a h.symm)))
  · rintro rfl
    exact ⟨ha_mem i, i, rfl⟩

/-- Remark 3.12 (L1340–1343): when every private marker survives cyclic reduction of `p i`, `p`
satisfies `HasPosetMarkers p` via condition `(i)`. -/
theorem hasPosetMarkers_of_private_markers {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} {a : β → α}
    (ha_cr : ∀ i : β, a i ∈ letterSet (cyclicallyReduce (p i)))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    HasPosetMarkers p := by
  have ha_mem : ∀ i : β, a i ∈ letterSet (p i) :=
    fun i ↦ letterSet_cyclicallyReduce_subset (p i) (ha_cr i)
  refine ⟨a, injective_of_private_markers ha_mem ha_priv, fun i ↦ Or.inl ⟨?_, ha_cr i⟩⟩
  rw [isPosetMarkerType1_iff]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, j, rfl⟩
    by_contra hne
    exact absurd hx (ha_priv j i (fun h ↦ hne (congrArg a h.symm)))
  · rintro rfl
    exact ⟨ha_mem i, i, rfl⟩

/-! ## 3. Inductive Reduction and Proof of Theorem 3.11 -/

private lemma letterSet_cyclicallyReduce_map_of_injective {α₁ : Type*} {α₂ : Type*}
    [DecidableEq α₁] [DecidableEq α₂] {f : α₁ → α₂} (hf : Function.Injective f)
    (g : FreeGroup α₁) :
    letterSet (cyclicallyReduce (FreeGroup.map f g)) = f '' letterSet (cyclicallyReduce g) := by
  have hcr₁ := isCyclicallyReduced_cyclicallyReduce (FreeGroup.map f g)
  have hcr₂ : FreeGroup.IsCyclicallyReduced (FreeGroup.map f (cyclicallyReduce g)).toWord := by
    rw [FreeGroup.toWord_map_of_injective hf]
    exact FreeGroup.isCyclicallyReduced_map_prod_id hf (isCyclicallyReduced_cyclicallyReduce g)
  have hconj : IsConj (cyclicallyReduce (FreeGroup.map f g))
      (FreeGroup.map f (cyclicallyReduce g)) :=
    (isConj_cyclicallyReduce (FreeGroup.map f g)).symm.trans
      (MonoidHom.map_isConj (FreeGroup.map f) (isConj_cyclicallyReduce g))
  rw [letterSet_eq_of_isCyclicallyReduced_of_isConj hcr₁ hcr₂ hconj,
    letterSet_map_of_injective hf]

private lemma freeGroup_map_comp {α₁ α₂ α₃ : Type*} (g : α₂ → α₃) (f : α₁ → α₂)
    (w : FreeGroup α₁) :
    FreeGroup.map (g ∘ f) w = FreeGroup.map g (FreeGroup.map f w) := by
  change FreeGroup.map (g ∘ f) w = ((FreeGroup.map g).comp (FreeGroup.map f)) w
  congr 1; ext x; rfl

private lemma marker_le_of_mem_letterSet {α : Type u} [DecidableEq α] {β : Type v}
    [LinearOrder β] [WellFoundedLT β] {p : β → FreeGroup α} {c : β → α}
    (hc_inj : Function.Injective c)
    (hc : ∀ i : β, IsPosetMarkerType1 p c i ∨ IsPosetMarkerType2 p c i) :
    ∀ b z : β, c z ∈ letterSet (p b) → z ≤ b := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro z hz
    rcases hc b with h₁ | ⟨_, h₂⟩
    · have hmem : c z ∈ letterSet (p b) ∩ Set.range c := ⟨hz, z, rfl⟩
      rw [isPosetMarkerType1_iff.mp h₁, Set.mem_singleton_iff] at hmem
      exact (hc_inj hmem).le
    · by_cases hzb : c z = c b
      · exact (hc_inj hzb).le
      · have hnot : c z ∉ ({c b} : Set α) := hzb
        have hmem : c z ∈ letterSet (p b) ∩ Set.range c := ⟨hz, z, rfl⟩
        rw [← h₂, Set.mem_sdiff] at hnot
        have hex : c z ∈ ⋃ (j : β) (_ : j < b), letterSet (p j) ∩ Set.range c := by
          by_contra hnu; exact hnot ⟨hmem, hnu⟩
        simp only [Set.mem_iUnion] at hex
        rcases hex with ⟨j, hjb, hmemj⟩
        exact (ih j hjb z hmemj.1).trans hjb.le

private lemma count_map_of_injective {α : Type*} {γ : Type*} [BEq α] [LawfulBEq α]
    [BEq γ] [LawfulBEq γ] {f : α → γ} (hf : Function.Injective f) (L : List α) (a : α) :
    (L.map f).count (f a) = L.count a := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hfne : f x ≠ f a := fun h ↦ hxa (hf h)
      simp [beq_false_of_ne hxa, beq_false_of_ne hfne]

private lemma split_list_of_count_fst_eq_one {δ : Type*} [BEq δ] [LawfulBEq δ] (x₀ : δ) :
    ∀ L : List (δ × Bool), (L.map Prod.fst).count x₀ = 1 →
      ∃ (L₁ L₂ : List (δ × Bool)) (b : Bool),
        L = L₁ ++ (x₀, b) :: L₂ ∧ x₀ ∉ L₁.map Prod.fst ∧ x₀ ∉ L₂.map Prod.fst
  | [], h => by simp at h
  | (a, b) :: tl, h => by
    by_cases hax : a = x₀
    · subst hax
      have hct : (tl.map Prod.fst).count a = 0 := by
        simp only [List.map_cons, List.count_cons, beq_self_eq_true, ↓reduceIte] at h
        omega
      exact ⟨[], tl, b, rfl, by simp, List.count_eq_zero.mp hct⟩
    · have hct : (tl.map Prod.fst).count x₀ = 1 := by
        simp only [List.map_cons, List.count_cons, beq_eq_false_iff_ne.mpr hax] at h
        simpa using h
      obtain ⟨L₁, L₂, b₀, rfl, h1, h2⟩ := split_list_of_count_fst_eq_one x₀ tl hct
      refine ⟨(a, b) :: L₁, L₂, b₀, rfl, ?_, h2⟩
      simp [Ne.symm hax, h1]

private lemma split_word_of_count_fst_eq_one {δ₁ δ₂ : Type*} [DecidableEq δ₂]
    [BEq δ₂] [LawfulBEq δ₂]
    {ι : δ₁ → δ₂} {x₀ : δ₂} {w : FreeGroup δ₂}
    (hsurj : ∀ y ∈ w.toWord.map Prod.fst, y ≠ x₀ → ∃ x : δ₁, ι x = y)
    (hcnt : (w.toWord.map Prod.fst).count x₀ = 1) :
    ∃ (q r : FreeGroup δ₁) (b : Bool),
      w = FreeGroup.map ι q * cond b (FreeGroup.of x₀) (FreeGroup.of x₀)⁻¹ *
        FreeGroup.map ι r := by
  classical
  obtain ⟨L₁, L₂, b, hsplit, hnot₁, hnot₂⟩ := split_list_of_count_fst_eq_one x₀ w.toWord hcnt
  have liftList : ∀ L : List (δ₂ × Bool), (∀ p ∈ L, p.1 ≠ x₀) →
      (∀ y ∈ L.map Prod.fst, y ≠ x₀ → ∃ x : δ₁, ι x = y) →
      ∃ q : FreeGroup δ₁, FreeGroup.map ι q = FreeGroup.mk L := by
    intro L hne hs
    induction L with
    | nil => exact ⟨1, by simp [← FreeGroup.one_eq_mk]⟩
    | cons hd tl ih =>
      rcases hd with ⟨y, s⟩
      have hne_y : y ≠ x₀ := hne (y, s) List.mem_cons_self
      obtain ⟨x, rfl⟩ := hs y (by simp) hne_y
      obtain ⟨q_tl, hq_tl⟩ := ih (fun p hp ↦ hne p (List.mem_cons_of_mem _ hp))
        (fun z hz hzx ↦ hs z (by simp [hz]) hzx)
      refine ⟨cond s (FreeGroup.of x) (FreeGroup.of x)⁻¹ * q_tl, ?_⟩
      have hcons : FreeGroup.mk ((ι x, s) :: tl) =
          cond s (FreeGroup.of (ι x)) (FreeGroup.of (ι x))⁻¹ * FreeGroup.mk tl := by
        cases s <;> rfl
      rw [map_mul, hq_tl, hcons]
      cases s <;> simp
  obtain ⟨q, hq⟩ := liftList L₁ (fun p hp h0 ↦ hnot₁ (h0 ▸ List.mem_map_of_mem hp))
    (fun y hy ↦ hsurj y (by rw [hsplit, List.map_append, List.mem_append]; exact Or.inl hy))
  obtain ⟨r, hr⟩ := liftList L₂ (fun p hp h0 ↦ hnot₂ (h0 ▸ List.mem_map_of_mem hp))
    (fun y hy ↦ hsurj y (by
      rw [hsplit, List.map_append, List.mem_append]
      exact Or.inr (List.mem_cons_of_mem _ hy)))
  refine ⟨q, r, b, ?_⟩
  rw [hq, hr]
  have hmid : FreeGroup.mk ((x₀, b) :: L₂) =
      cond b (FreeGroup.of x₀) (FreeGroup.of x₀)⁻¹ * FreeGroup.mk L₂ := by
    cases b <;> rfl
  rw [← FreeGroup.mk_toWord (x := w), hsplit, ← FreeGroup.mul_mk, hmid, mul_assoc]

private lemma freeForSubstitutionFreeGroup_of_poset_markers_fin {α : Type u} [DecidableEq α]
    {β : Type v} [Finite β] [LinearOrder β] {p : β → FreeGroup α} {c : β → α}
    (hc_inj : Function.Injective c)
    (hc : ∀ i : β, IsPosetMarkerType1 p c i ∨ IsPosetMarkerType2 p c i)
    (r : FreeGroup β)
    (hanchor : ∀ {γ : Type u} [DecidableEq γ]
        (p₀ : β → FreeGroup γ) (a₀ : β → γ),
      (∀ i : β, a₀ i ∈ letterSet (p₀ i)) →
      (∀ i j : β, j ≠ i → a₀ i ∉ letterSet (p₀ j)) →
      (∀ i : β, IsPosetMarkerType1 p c i →
        c i ∈ letterSet (cyclicallyReduce (p i)) →
        a₀ i ∈ letterSet (cyclicallyReduce (p₀ i))) →
      (∀ i : β, ¬ IsPosetMarkerType1 p c i → FreeGroup.IsCyclicallyReduced (p₀ i).toWord) →
      FreeForSubstitutionFreeGroup p₀ {r}) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  let : Fintype β := Fintype.ofFinite β
  let β₁ := {i : β // IsPosetMarkerType1 p c i}
  let β₂ := {i : β // ¬ IsPosetMarkerType1 p c i}
  let k₁ := Fintype.card β₁
  let k₂ := Fintype.card β₂
  let e₁ : Fin k₁ ≃ β₁ := (Fintype.equivFin β₁).symm
  let e₂ : Fin k₂ ≃o β₂ :=
    ((Finset.univ : Finset β₂).orderIsoOfFin rfl).trans
      ⟨Equiv.subtypeUnivEquiv Finset.mem_univ, Iff.rfl⟩
  have he₂_mono : ∀ ⦃i j : Fin k₂⦄, i < j → (e₂ i).1 < (e₂ j).1 := fun _ _ hij ↦
    Subtype.coe_lt_coe.mpr (e₂.strictMono hij)
  let eOrd : Fin k₁ ⊕ Fin k₂ ≃ β :=
    { toFun := Sum.elim (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)
      invFun := fun b ↦
        if hb : IsPosetMarkerType1 p c b then Sum.inl (e₁.symm ⟨b, hb⟩)
        else Sum.inr (e₂.symm ⟨b, hb⟩)
      left_inv := fun x ↦ by
        rcases x with i | j <;> dsimp only <;> split_ifs with h
        · simp
        · exact (h (e₁ i).2).elim
        · exact ((e₂ j).2 h).elim
        · simp
      right_inv := fun b ↦ by
        dsimp only
        split_ifs <;> simp }
  let p' : (Fin k₁ ⊕ Fin k₂) → FreeGroup α := p ∘ eOrd
  let c' : (Fin k₁ ⊕ Fin k₂) → α := c ∘ eOrd
  have hc'_inj : Function.Injective c' := hc_inj.comp eOrd.injective
  have hmono : ∀ b z : β, c z ∈ letterSet (p b) → z ≤ b :=
    marker_le_of_mem_letterSet hc_inj hc
  have htype2 : ∀ j : Fin k₂, IsPosetMarkerType2 p c (e₂ j).1 := fun j ↦
    (hc (e₂ j).1).elim (fun h ↦ ((e₂ j).2 h).elim) id
  have hp_inl_no_inr : ∀ (i : Fin k₁) (j : Fin k₂),
      c' (Sum.inr j) ∉ letterSet (p' (Sum.inl i)) := by
    intro i j hmem
    have hmem' : c' (Sum.inr j) ∈ letterSet (p (e₁ i).1) ∩ Set.range c :=
      ⟨hmem, eOrd (Sum.inr j), rfl⟩
    rw [isPosetMarkerType1_iff.mp (e₁ i).2, Set.mem_singleton_iff] at hmem'
    exact absurd (hc'_inj (hmem'.trans (show c (e₁ i).1 = c' (Sum.inl i) from rfl))) (by simp)
  have hp_inr_no_ge : ∀ (j k : Fin k₂), j < k →
      c' (Sum.inr k) ∉ letterSet (p' (Sum.inr j)) := by
    intro j k hjk hmem
    exact not_lt_of_ge (hmono (e₂ j).1 (e₂ k).1 hmem) (he₂_mono hjk)
  let S (k : ℕ) := {x : α // ∀ j : Fin k₂, k ≤ j.1 → x ≠ c' (Sum.inr j)}
  let Tail (k : ℕ) := {j : Fin k₂ // k ≤ j.1}
  let Γ (k : ℕ) := S k ⊕ Tail k
  let hP_inl_ok (k : ℕ) (i : Fin k₁) :
      ∀ x ∈ letterSet (p' (Sum.inl i)), ∀ j : Fin k₂, k ≤ j.1 → x ≠ c' (Sum.inr j) :=
    fun _ hx j _ heq ↦ hp_inl_no_inr i j (heq ▸ hx)
  let hP_inr_ok (k : ℕ) (j : Fin k₂) (hjk : ¬ k ≤ j.1) :
      ∀ x ∈ letterSet (p' (Sum.inr j)), ∀ j' : Fin k₂, k ≤ j'.1 → x ≠ c' (Sum.inr j') :=
    fun _ hx j' hj' heq ↦
      hp_inr_no_ge j j' (Fin.lt_def.mpr (lt_of_lt_of_le (Nat.lt_of_not_le hjk) hj')) (heq ▸ hx)
  let liftInl (k : ℕ) (w : FreeGroup α)
      (hw : ∀ x ∈ letterSet w, ∀ j : Fin k₂, k ≤ j.1 → x ≠ c' (Sum.inr j)) : FreeGroup (Γ k) :=
    FreeGroup.map Sum.inl (liftToSubtype (fun x ↦ ∀ j : Fin k₂, k ≤ j.1 → x ≠ c' (Sum.inr j)) w
      fun x hx ↦ hw x ((mem_letterSet_iff (g := w)).mpr hx))
  let P (k : ℕ) : (Fin k₁ ⊕ Fin k₂) → FreeGroup (Γ k) :=
    Sum.elim (fun i ↦ liftInl k (p' (Sum.inl i)) (hP_inl_ok k i))
      (fun j ↦ if hjk : k ≤ j.1 then FreeGroup.of (Sum.inr ⟨j, hjk⟩)
        else liftInl k (p' (Sum.inr j)) (hP_inr_ok k j hjk))
  let P_beta (k : ℕ) : β → FreeGroup (Γ k) := P k ∘ eOrd.symm
  have hP0 : FreeForSubstitutionFreeGroup (P_beta 0) {r} := by
    let a₀_sum : (Fin k₁ ⊕ Fin k₂) → Γ 0
      | Sum.inl i => Sum.inl ⟨c' (Sum.inl i), fun j _ heq ↦ absurd (hc'_inj heq) (by simp)⟩
      | Sum.inr j => Sum.inr ⟨j, Nat.zero_le _⟩
    let a₀ : β → Γ 0 := a₀_sum ∘ eOrd.symm
    have ha₀_mem : ∀ x : (Fin k₁ ⊕ Fin k₂), a₀_sum x ∈ letterSet (P 0 x) := by
      rintro (i | j)
      · have hm : c' (Sum.inl i) ∈ letterSet (p' (Sum.inl i)) := by
          have h1 : letterSet (p (e₁ i).1) ∩ Set.range c = {c (e₁ i).1} :=
            isPosetMarkerType1_iff.mp (e₁ i).2
          have hm1 : c (e₁ i).1 ∈ ({c (e₁ i).1} : Set α) := rfl
          rw [← h1] at hm1
          exact hm1.1
        rw [show P 0 (Sum.inl i) = liftInl 0 (p' (Sum.inl i)) (hP_inl_ok 0 i) from rfl,
          show liftInl 0 (p' (Sum.inl i)) (hP_inl_ok 0 i) = FreeGroup.map Sum.inl _ from rfl,
          letterSet_map_of_injective Sum.inl_injective]
        have hsub := map_liftToSubtype (fun x ↦ ∀ j : Fin k₂, 0 ≤ j.1 → x ≠ c' (Sum.inr j))
          (p' (Sum.inl i))
          (fun _ hx j _ heq ↦ hp_inl_no_inr i j (heq ▸ (mem_letterSet_iff (g := _)).mpr hx))
        have hm' := hm
        rw [← hsub, letterSet_map_of_injective Subtype.val_injective] at hm'
        rcases hm' with ⟨z, hz, hzeq⟩
        exact ⟨z, hz, congrArg Sum.inl (Subtype.ext hzeq)⟩
      · simp [P, a₀_sum]
    have ha₀_priv : ∀ x y : (Fin k₁ ⊕ Fin k₂), y ≠ x → a₀_sum x ∉ letterSet (P 0 y) := by
      rintro (i | j) (i' | j') hne hmem
      · rw [show P 0 (Sum.inl i') = FreeGroup.map Sum.inl _ from rfl,
          letterSet_map_of_injective Sum.inl_injective] at hmem
        rcases hmem with ⟨z, hz, hzeq⟩
        have hz1 : z.1 = c' (Sum.inl i) := congrArg Subtype.val (Sum.inl.inj hzeq)
        have hmem' : c' (Sum.inl i) ∈ letterSet (p' (Sum.inl i')) := by
          have hsub := map_liftToSubtype (fun x ↦ ∀ j : Fin k₂, 0 ≤ j.1 → x ≠ c' (Sum.inr j))
            (p' (Sum.inl i'))
            (fun x hx j hj heq ↦ hp_inl_no_inr i' j (heq ▸ (mem_letterSet_iff (g := _)).mpr hx))
          rw [← hsub, letterSet_map_of_injective Subtype.val_injective]
          exact ⟨z, hz, hz1⟩
        change c' (Sum.inl i) ∈ letterSet (p (e₁ i').1) at hmem'
        have hmem_int : c' (Sum.inl i) ∈ letterSet (p (e₁ i').1) ∩ Set.range c :=
          ⟨hmem', eOrd (Sum.inl i), rfl⟩
        rw [isPosetMarkerType1_iff.mp (e₁ i').2, Set.mem_singleton_iff] at hmem_int
        have hsum_eq : (Sum.inl i : Fin k₁ ⊕ Fin k₂) = Sum.inl i' :=
          hc'_inj (hmem_int.trans (show c (e₁ i').1 = c' (Sum.inl i') from rfl))
        exact hne hsum_eq.symm
      · simp only [P, Sum.elim_inr, a₀_sum, Nat.zero_le, ↓reduceDIte, letterSet_of,
          Set.mem_singleton_iff] at hmem
        cases hmem
      · rw [show P 0 (Sum.inl i') = FreeGroup.map Sum.inl _ from rfl,
          letterSet_map_of_injective Sum.inl_injective] at hmem
        rcases hmem with ⟨_, _, hzeq⟩
        dsimp only [a₀_sum] at hzeq
        cases hzeq
      · simp only [P, Sum.elim_inr, a₀_sum, Nat.zero_le, ↓reduceDIte, letterSet_of,
          Set.mem_singleton_iff] at hmem
        exact hne (congrArg Sum.inr (congrArg Subtype.val (Sum.inr.inj hmem)).symm)
    refine hanchor (P_beta 0) a₀ (fun b ↦ ?_) (fun b₁ b₂ hne ↦ ?_) (fun b h1 hcr ↦ ?_)
      (fun b hn1 ↦ ?_)
    · simpa [P_beta, a₀] using ha₀_mem (eOrd.symm b)
    · simpa [P_beta, a₀] using
        ha₀_priv (eOrd.symm b₁) (eOrd.symm b₂) (fun h ↦ hne (eOrd.symm.injective h))
    · have hb_inl : ∃ i : Fin k₁, eOrd.symm b = Sum.inl i := by
        refine ⟨e₁.symm ⟨b, h1⟩, ?_⟩
        change eOrd.invFun b = _
        dsimp only [eOrd]
        split_ifs; simp_all
      rcases hb_inl with ⟨i, hi⟩
      have hb_eq : eOrd (Sum.inl i) = b := by rw [← hi]; exact eOrd.apply_symm_apply b
      have hcr' : c' (Sum.inl i) ∈ letterSet (cyclicallyReduce (p' (Sum.inl i))) := by
        change c (eOrd (Sum.inl i)) ∈ letterSet (cyclicallyReduce (p (eOrd (Sum.inl i))))
        rw [hb_eq]; exact hcr
      have hP0_eq : P_beta 0 b = FreeGroup.map Sum.inl (liftToSubtype
          (fun x ↦ ∀ j : Fin k₂, 0 ≤ j.1 → x ≠ c' (Sum.inr j)) (p' (Sum.inl i))
          (fun _ hx j _ heq ↦ hp_inl_no_inr i j (heq ▸ (mem_letterSet_iff (g := _)).mpr hx))) := by
        change P 0 (eOrd.symm b) = _
        rw [hi]; rfl
      rw [hP0_eq, letterSet_cyclicallyReduce_map_of_injective Sum.inl_injective]
      refine ⟨⟨c' (Sum.inl i), fun j _ heq ↦ absurd (hc'_inj heq) (by simp)⟩, ?_, ?_⟩
      · have hsub := map_liftToSubtype (fun x ↦ ∀ j : Fin k₂, 0 ≤ j.1 → x ≠ c' (Sum.inr j))
          (p' (Sum.inl i))
          (fun _ hx j _ heq ↦ hp_inl_no_inr i j (heq ▸ (mem_letterSet_iff (g := _)).mpr hx))
        have hcr_sub := hcr'
        rw [← hsub, letterSet_cyclicallyReduce_map_of_injective Subtype.val_injective] at hcr_sub
        rcases hcr_sub with ⟨z, hz, hzeq⟩
        have hzeq' : z = ⟨c' (Sum.inl i), fun j _ heq ↦ absurd (hc'_inj heq) (by simp)⟩ :=
          Subtype.ext hzeq
        exact hzeq' ▸ hz
      · simp [a₀, hi, a₀_sum]
    · have hb_inr : ∃ j : Fin k₂, eOrd.symm b = Sum.inr j := by
        refine ⟨e₂.symm ⟨b, hn1⟩, ?_⟩
        change eOrd.invFun b = _
        dsimp only [eOrd]
        split_ifs; simp_all
      rcases hb_inr with ⟨j, hj⟩
      change FreeGroup.IsCyclicallyReduced (P 0 (eOrd.symm b)).toWord
      rw [hj]
      simp only [P, Sum.elim_inr, Nat.zero_le, ↓reduceDIte, FreeGroup.toWord_of]
      exact FreeGroup.IsCyclicallyReduced.singleton
  have hstep : ∀ k : ℕ, k < k₂ →
      FreeForSubstitutionFreeGroup (P_beta k) {r} →
      FreeForSubstitutionFreeGroup (P_beta (k + 1)) {r} := by
    intro k hk hPk
    let k₀ : Fin k₂ := ⟨k, hk⟩
    have hc₀_mem : ∀ j : Fin k₂, k + 1 ≤ j.1 → c' (Sum.inr k₀) ≠ c' (Sum.inr j) :=
      fun j hj heq ↦ absurd (congrArg Fin.val (Sum.inr.inj (hc'_inj heq)))
        (by dsimp [k₀]; omega)
    let c₀ : S (k + 1) := ⟨c' (Sum.inr k₀), hc₀_mem⟩
    let inclS : S k → S (k + 1) := fun x ↦ ⟨x.1, fun j hj ↦ x.2 j (Nat.le_of_succ_le hj)⟩
    let p_k1 : FreeGroup (S (k + 1)) :=
      liftToSubtype (fun x ↦ ∀ j : Fin k₂, k + 1 ≤ j.1 → x ≠ c' (Sum.inr j))
        (p' (Sum.inr k₀)) fun x hx j hj heq ↦
          hp_inr_no_ge k₀ j (Fin.mk_lt_mk.mpr hj) (heq ▸ ((mem_letterSet_iff (g := _)).mpr hx))
    have hcnt_pk1 : (p_k1.toWord.map Prod.fst).count c₀ = 1 := by
      rw [← count_map_of_injective Subtype.val_injective (p_k1.toWord.map Prod.fst) c₀,
        map_fst_toWord_liftToSubtype]
      exact (htype2 k₀).1
    have hsurj_pk1 : ∀ y ∈ p_k1.toWord.map Prod.fst, y ≠ c₀ → ∃ x : S k, inclS x = y := by
      intro y _ hyne
      refine ⟨⟨y.1, fun j hj heq ↦ ?_⟩, Subtype.ext rfl⟩
      rcases Nat.eq_or_lt_of_le hj with hjk | hjk
      · exact hyne (Subtype.ext (heq.trans (congrArg (fun m ↦ c' (Sum.inr m)) (Fin.ext hjk.symm))))
      · exact y.2 j hjk heq
    obtain ⟨q, r_part, b, hpk1_split⟩ := split_word_of_count_fst_eq_one hsurj_pk1 hcnt_pk1
    let d₀ : Tail k := ⟨k₀, le_rfl⟩
    let Φ_gen : Γ k → FreeGroup (Γ (k + 1))
      | Sum.inl x => FreeGroup.of (Sum.inl (inclS x))
      | Sum.inr ⟨j, hj⟩ =>
        if hjk : j.1 = k then FreeGroup.map Sum.inl p_k1
        else FreeGroup.of (Sum.inr ⟨j, Nat.lt_of_le_of_ne hj (Ne.symm hjk)⟩)
    let Ψ_gen : Γ (k + 1) → FreeGroup (Γ k)
      | Sum.inl y =>
        if hy : y = c₀ then
          if b then (FreeGroup.map Sum.inl q)⁻¹ * FreeGroup.of (Sum.inr d₀) *
              (FreeGroup.map Sum.inl r_part)⁻¹
          else FreeGroup.map Sum.inl r_part * (FreeGroup.of (Sum.inr d₀))⁻¹ *
              FreeGroup.map Sum.inl q
        else
          FreeGroup.of (Sum.inl ⟨y.1, fun j hj heq ↦ by
            rcases Nat.eq_or_lt_of_le hj with hjk | hjk
            · exact hy (Subtype.ext (heq.trans
                (congrArg (fun m ↦ c' (Sum.inr m)) (Fin.ext hjk.symm))))
            · exact y.2 j hjk heq⟩)
      | Sum.inr ⟨j, hj⟩ => FreeGroup.of (Sum.inr ⟨j, Nat.le_of_succ_le hj⟩)
    let Φ : FreeGroup (Γ k) →* FreeGroup (Γ (k + 1)) := FreeGroup.lift Φ_gen
    let Ψ : FreeGroup (Γ (k + 1)) →* FreeGroup (Γ k) := FreeGroup.lift Ψ_gen
    have hΦ_inl : ∀ w : FreeGroup (S k),
        Φ (FreeGroup.map Sum.inl w) = FreeGroup.map (Sum.inl ∘ inclS) w := by
      intro w
      change (Φ.comp (FreeGroup.map Sum.inl)) w = _
      congr 1; apply FreeGroup.ext_hom; intro x; simp [Φ, Φ_gen]
    have hΨ_inclS : ∀ w : FreeGroup (S k),
        Ψ (FreeGroup.map (Sum.inl ∘ inclS) w) = FreeGroup.map Sum.inl w := by
      intro w
      change (Ψ.comp (FreeGroup.map (Sum.inl ∘ inclS))) w = _
      congr 1; apply FreeGroup.ext_hom; intro x
      have hxne : inclS x ≠ c₀ := fun h ↦
        x.2 k₀ le_rfl (congrArg Subtype.val h)
      change Ψ (FreeGroup.of (Sum.inl (inclS x))) = FreeGroup.of (Sum.inl x)
      simp only [Ψ, Ψ_gen, FreeGroup.lift_apply_of, hxne, ↓reduceDIte]
      congr 2
    have hΦ_Ψ : Φ.comp Ψ = MonoidHom.id (FreeGroup (Γ (k + 1))) := by
      apply FreeGroup.ext_hom; intro z
      rcases z with y | ⟨j, hj⟩
      · by_cases hy : y = c₀
        · subst hy
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of, Ψ, Ψ_gen,
            ↓reduceDIte]
          have hd₀_eq : Φ (FreeGroup.of (Sum.inr d₀)) = FreeGroup.map Sum.inl p_k1 := by
            simp [Φ, Φ_gen, d₀, k₀]
          have hmap_pk1 : FreeGroup.map (Sum.inl : S (k + 1) → Γ (k + 1)) p_k1 =
              FreeGroup.map (Sum.inl ∘ inclS) q *
                cond b (FreeGroup.of (Sum.inl c₀)) (FreeGroup.of (Sum.inl c₀))⁻¹ *
                FreeGroup.map (Sum.inl ∘ inclS) r_part := by
            rw [hpk1_split, map_mul, map_mul, freeGroup_map_comp, freeGroup_map_comp]
            cases b <;> simp
          cases b <;> simp [hΦ_inl, hd₀_eq, hmap_pk1]; group
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of,
            Φ, Ψ, Φ_gen, Ψ_gen, hy, ↓reduceDIte]
          congr 2
      · have hjne : j.1 ≠ k := by omega
        simp [Φ, Ψ, Φ_gen, Ψ_gen, hjne]
    have hΨ_Φ : Ψ.comp Φ = MonoidHom.id (FreeGroup (Γ k)) := by
      apply FreeGroup.ext_hom; intro z
      rcases z with x | ⟨j, hj⟩
      · have hxne : inclS x ≠ c₀ := fun h ↦ x.2 k₀ le_rfl (congrArg Subtype.val h)
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of, Φ, Φ_gen,
          Ψ, Ψ_gen, hxne, ↓reduceDIte]
        congr 2
      · by_cases hjk : j.1 = k
        · have hj_eq : (⟨j, hj⟩ : Tail k) = d₀ := Subtype.ext (Fin.ext hjk)
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of, Φ, Φ_gen,
            hjk, ↓reduceDIte]
          have hmap_pk1 : FreeGroup.map (Sum.inl : S (k + 1) → Γ (k + 1)) p_k1 =
              FreeGroup.map (Sum.inl ∘ inclS) q *
                cond b (FreeGroup.of (Sum.inl c₀)) (FreeGroup.of (Sum.inl c₀))⁻¹ *
                FreeGroup.map (Sum.inl ∘ inclS) r_part := by
            rw [hpk1_split, map_mul, map_mul, freeGroup_map_comp, freeGroup_map_comp]
            cases b <;> simp
          rw [hmap_pk1, map_mul, map_mul, hΨ_inclS, hΨ_inclS, hj_eq]
          cases b <;> simp [Ψ, Ψ_gen]; group
        · simp [Φ, Ψ, Φ_gen, Ψ_gen, hjk]
    let Θ : FreeGroup (Γ k) ≃* FreeGroup (Γ (k + 1)) :=
      MonoidHom.toMulEquiv Φ Ψ hΨ_Φ hΦ_Ψ
    have hP_step : ∀ x : (Fin k₁ ⊕ Fin k₂), Θ (P k x) = P (k + 1) x := by
      have liftInl_step : ∀ (w : FreeGroup α)
          (hwk : ∀ x ∈ letterSet w, ∀ j : Fin k₂, k ≤ j.1 → x ≠ c' (Sum.inr j))
          (hwk1 : ∀ x ∈ letterSet w, ∀ j : Fin k₂, k + 1 ≤ j.1 → x ≠ c' (Sum.inr j)),
          Θ (liftInl k w hwk) = liftInl (k + 1) w hwk1 := by
        intro w hwk hwk1
        change Φ (FreeGroup.map Sum.inl (liftToSubtype _ w _)) =
          FreeGroup.map Sum.inl (liftToSubtype _ w _)
        rw [hΦ_inl, freeGroup_map_comp]
        congr 1
        apply FreeGroup.map_injective Subtype.val_injective
        rw [← MonoidHom.comp_apply]
        have hsub : (FreeGroup.map (Subtype.val : S (k + 1) → α)).comp (FreeGroup.map inclS) =
            FreeGroup.map Subtype.val := by ext x; rfl
        rw [hsub, map_liftToSubtype, map_liftToSubtype]
      rintro (i | j)
      · dsimp only [P, Sum.elim_inl]
        exact liftInl_step (p' (Sum.inl i)) (hP_inl_ok k i) (hP_inl_ok (k + 1) i)
      · dsimp only [P, Sum.elim_inr]
        split_ifs with hjk hjk1 hjk1
        · have hjne : j.1 ≠ k := by omega
          simp [Θ, Φ, Φ_gen, hjne]
        · have hjk_eq : j.1 = k := by omega
          have hjk₀ : j = k₀ := Fin.ext hjk_eq
          subst hjk₀
          simp [Θ, Φ, Φ_gen, hjk_eq]
          rfl
        · omega
        · exact liftInl_step (p' (Sum.inr j)) (hP_inr_ok k j hjk) (hP_inr_ok (k + 1) j hjk1)
    have hP_beta_step : ∀ b : β, Θ (P_beta k b) = P_beta (k + 1) b := fun b ↦
      hP_step (eOrd.symm b)
    have heq : P_beta (k + 1) = fun b ↦ Θ (P_beta k b) := funext fun b ↦ (hP_beta_step b).symm
    rw [heq]
    exact (freeForSubstitutionFreeGroup_congr_alpha Θ (P_beta k) {r}).mpr hPk
  have hPk_all : ∀ k : ℕ, k ≤ k₂ → FreeForSubstitutionFreeGroup (P_beta k) {r} := by
    intro k hk
    induction k with
    | zero => exact hP0
    | succ m ih => exact hstep m hk (ih (Nat.le_of_succ_le hk))
  have hPk₂ := hPk_all k₂ le_rfl
  let eEnd : Γ k₂ ≃ α :=
    { toFun := Sum.elim Subtype.val (fun j ↦ absurd j.2 (not_le_of_gt j.1.isLt))
      invFun := fun x ↦ Sum.inl ⟨x, fun j hj ↦ absurd hj (not_le_of_gt j.isLt)⟩
      left_inv := by
        rintro (⟨x, hx⟩ | j)
        · rfl
        · exact absurd j.2 (not_le_of_gt j.1.isLt)
      right_inv := fun _ ↦ rfl }
  let ΘEnd := FreeGroup.freeGroupCongr eEnd
  have hEnd_eq : ∀ b : β, ΘEnd (P_beta k₂ b) = p b := by
    have hcomp_end : ∀ (w : FreeGroup α)
        (hw : ∀ x ∈ letterSet w, ∀ j : Fin k₂, k₂ ≤ j.1 → x ≠ c' (Sum.inr j)),
        ΘEnd (liftInl k₂ w hw) = w := by
      intro w hw
      change (FreeGroup.map (eEnd : Γ k₂ → α)).comp (FreeGroup.map Sum.inl)
        (liftToSubtype _ w _) = w
      have h1 : (FreeGroup.map (eEnd : Γ k₂ → α)).comp (FreeGroup.map Sum.inl) =
          FreeGroup.map Subtype.val := by ext x; rfl
      rw [h1, map_liftToSubtype]
    intro b
    change ΘEnd (P k₂ (eOrd.symm b)) = p b
    have hp'_eq : p' (eOrd.symm b) = p b := congrArg p (eOrd.apply_symm_apply b)
    rw [← hp'_eq]
    cases hx : eOrd.symm b with
    | inl i =>
      dsimp only [P, Sum.elim_inl]
      exact hcomp_end (p' (Sum.inl i)) (hP_inl_ok k₂ i)
    | inr j =>
      have hnot : ¬ k₂ ≤ j.1 := not_le_of_gt j.isLt
      dsimp only [P, Sum.elim_inr]
      split_ifs
      exact hcomp_end (p' (Sum.inr j)) (hP_inr_ok k₂ j hnot)
  have heq_end : p = fun b ↦ ΘEnd (P_beta k₂ b) := funext fun b ↦ (hEnd_eq b).symm
  rw [heq_end]
  exact (freeForSubstitutionFreeGroup_congr_alpha ΘEnd (P_beta k₂) {r}).mpr hPk₂

/-- **Theorem 3.11 (Full-Support Case)** (L1322–1389): if every generator of
`β` appears in `cyclicallyReduce r` and `p : β → FreeGroup α` satisfies `HasPosetMarkersRaw p`,
then `p` is free for substitution into `PresentedGroup {r}` without requiring cyclic reduction
of type-`(i)` words `p i`. -/
theorem freeForSubstitutionFreeGroup_of_poset_markers_of_all_mem
    {α : Type u} {β : Type v} [DecidableEq α] [LinearOrder β]
    {r : FreeGroup β} (hall : ∀ i : β, i ∈ letterSet (cyclicallyReduce r))
    {p : β → FreeGroup α} (hp : HasPosetMarkersRaw p) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  have hinj_fin : Function.Injective (fun i : β ↦
      (⟨i, (mem_letterSet_iff (g := cyclicallyReduce r)).mp (hall i)⟩ :
        {x : β // x ∈ (cyclicallyReduce r).toWord.map Prod.fst})) :=
    fun _ _ h ↦ congrArg Subtype.val h
  have hfin : Finite β := Finite.of_injective _ hinj_fin
  rcases hp with ⟨c, hc_inj, hc⟩
  exact @freeForSubstitutionFreeGroup_of_poset_markers_fin α _ β hfin _ p c hc_inj hc r
    fun p₀ a₀ ha_mem ha_priv _ _ ↦
      freeForSubstitutionFreeGroup_of_private_markers_of_all_mem hall ha_mem ha_priv

/-- **Theorem 3.11 (At-Least-Two-Generator Support Case)** (L1322–1389):
for finite linearly ordered `β`, whenever `cyclicallyReduce r` involves at least two distinct
letters of `β`, any `HasPosetMarkersRaw p` family is free for substitution into
`PresentedGroup {r}`. -/
theorem freeForSubstitutionFreeGroup_of_poset_markers_of_nontrivial_support
    {α : Type u} {β : Type v} [DecidableEq α] [Finite β] [LinearOrder β]
    {r : FreeGroup β}
    (h2 : ∃ i₁ i₂ : β, i₁ ≠ i₂ ∧
      i₁ ∈ letterSet (cyclicallyReduce r) ∧ i₂ ∈ letterSet (cyclicallyReduce r))
    {p : β → FreeGroup α} (hp : HasPosetMarkersRaw p) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  rcases hp with ⟨c, hc_inj, hc⟩
  exact freeForSubstitutionFreeGroup_of_poset_markers_fin hc_inj hc r
    fun p₀ a₀ ha_mem ha_priv _ _ ↦
      freeForSubstitutionFreeGroup_of_private_markers_of_nontrivial_support ha_mem ha_priv h2

/-- **Theorem 3.11 (General One-Relator Case)** (L1322–1389): for finite
linearly ordered `β`, any family `p : β → FreeGroup α` satisfying `HasPosetMarkers p` is free for
substitution into `PresentedGroup {r}` for every relator `r : FreeGroup β`. -/
theorem freeForSubstitutionFreeGroup_of_poset_markers
    {α : Type u} {β : Type v} [DecidableEq α] [Finite β] [LinearOrder β]
    {p : β → FreeGroup α} (hp : HasPosetMarkers p) (r : FreeGroup β) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  rcases hp with ⟨c, hc_inj, hc⟩
  have hc_raw : ∀ i : β, IsPosetMarkerType1 p c i ∨ IsPosetMarkerType2 p c i :=
    fun i ↦ (hc i).elim (fun h ↦ Or.inl h.1) Or.inr
  refine freeForSubstitutionFreeGroup_of_poset_markers_fin hc_inj hc_raw r
    fun p₀ a₀ ha_mem ha_priv hcr₁ hcr₂ ↦ ?_
  refine freeForSubstitutionFreeGroup_of_private_markers_of_mem_cyclicallyReduce ?_ ha_priv r
  intro i
  by_cases h1 : IsPosetMarkerType1 p c i
  · have hcr_p : c i ∈ letterSet (cyclicallyReduce (p i)) := by
      rcases hc i with ⟨_, hcr_p⟩ | h2
      · exact hcr_p
      · exact mem_letterSet_cyclicallyReduce_of_count_eq_one h2.1
    exact hcr₁ i h1 hcr_p
  · rw [cyclicallyReduce_eq_self (hcr₂ i h1)]
    exact ha_mem i

/-- **Theorem 3.11 (`FreeForOneRelator` Form)** (L1322–1389): for finite
linearly ordered `β`, any `HasPosetMarkers p` family satisfies `FreeForOneRelator p`. -/
theorem freeForOneRelator_of_poset_markers
    {α : Type u} {β : Type v} [DecidableEq α] [Finite β] [LinearOrder β]
    {p : β → FreeGroup α} (hp : HasPosetMarkers p) :
    FreeForOneRelator p :=
  freeForOneRelator_iff.mpr (freeForSubstitutionFreeGroup_of_poset_markers hp)

/-- **Theorem 3.11 (Cyclically Reduced Raw Form)** (L1322–1389): for finite
linearly ordered `β`, if all `p i` are cyclically reduced and `HasPosetMarkersRaw p`, then
`FreeForOneRelator p`. -/
theorem freeForOneRelator_of_poset_markers_raw_cyclicallyReduce
    {α : Type u} {β : Type v} [DecidableEq α] [Finite β] [LinearOrder β]
    {p : β → FreeGroup α} (hp_cr : ∀ i : β, FreeGroup.IsCyclicallyReduced (p i).toWord)
    (hp : HasPosetMarkersRaw p) :
    FreeForOneRelator p :=
  freeForOneRelator_of_poset_markers (hasPosetMarkers_of_cyclicallyReduced hp_cr hp)

/-! ## 4. Corollary 3.13: One-Relator Unit Group Presentations -/

/-- **Corollary 3.13 (Sandwiched Form)** (L1392–1406): if the
minimal-piece subgroup of `SpecialInverseMonoid {r}` admits a finite linearly ordered free basis `φ`
satisfying `HasPosetMarkers`, then `(SpecialInverseMonoid {r})ˣ` is isomorphic to
`SandwichedGroup (minimalPieceFactorisation (fun _ : Unit ↦ r)) φ`. -/
noncomputable def units_mulEquiv_sandwiched_of_poset_markers
    {α : Type u} [DecidableEq α] {β : Type v} [Finite β] [LinearOrder β]
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : HasPosetMarkers fun y : β ↦ (φ (FreeGroup.of y)).1) :
    SandwichedGroup (minimalPieceFactorisation (fun _ : Unit ↦ r)) φ ≃*
      (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ :=
  units_mulEquiv_sandwiched_of_freeForOneRelator r φ (freeForOneRelator_of_poset_markers hp)

/-- **Corollary 3.13 (`FreeForOneRelator` One-Relator Statement)** (L1392–1406):
if the minimal-piece subgroup of `SpecialInverseMonoid {r}` admits a finite linearly
ordered free basis `φ` satisfying `HasPosetMarkers`, then `(SpecialInverseMonoid {r})ˣ` is a
one-relator group. -/
theorem isOneRelatorGroup_units_of_poset_markers
    {α : Type u} [DecidableEq α] {β : Type v} [Finite β] [LinearOrder β]
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : HasPosetMarkers fun y : β ↦ (φ (FreeGroup.of y)).1) :
    Group.IsOneRelatorGroup (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ :=
  isOneRelatorGroup_units_of_freeForOneRelator r φ (freeForOneRelator_of_poset_markers hp)

/-- **Corollary 3.13 (Outer-Substitution Presentation)** (L1392–1406):
explicit one-relator presentation for `(SpecialInverseMonoid {r})ˣ` obtained by rewriting `r`
via `q : κ → FreeMonoid (α × Bool)` and basis expressions `q' : κ → FreeMonoid (β × Bool)` under
`HasPosetMarkers`. -/
noncomputable def units_mulEquiv_presentedGroup_of_poset_markers
    {α : Type u} [DecidableEq α] {β : Type v} [Finite β] [LinearOrder β] {κ : Type w}
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : HasPosetMarkers fun y : β ↦ (φ (FreeGroup.of y)).1)
    (q : κ → FreeMonoid (α × Bool)) (q' : κ → FreeMonoid (β × Bool))
    (hq' : ∀ j : κ,
      FreeGroup.lift (fun y : β ↦ (φ (FreeGroup.of y)).1) (FreeMonoid.toFreeGroup (q' j)) =
        FreeMonoid.toFreeGroup (q j))
    (rOuter : FreeMonoid (κ × Bool)) (hr : signedSubst q rOuter = r) :
    PresentedGroup ({FreeMonoid.toFreeGroup (signedSubst q' rOuter)} : Set (FreeGroup β)) ≃*
      (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ :=
  units_mulEquiv_presentedGroup_of_freeForOneRelator r φ (freeForOneRelator_of_poset_markers hp)
    q q' hq' rOuter hr

/-- **Corollary 3.13 (Minimal-Piece Product Presentation)** (L1396–1401):
if `r ≡ r₁ ⋯ rₖ` is the decomposition into minimal invertible pieces and each piece `q` is
expressed in the `HasPosetMarkers` free basis `φ` as `w' q`, then `(SpecialInverseMonoid {r})ˣ`
is isomorphic to `PresentedGroup {toFreeGroup (r₁' ⋯ rₖ')}`. -/
noncomputable def units_mulEquiv_presentedGroup_prod_of_poset_markers
    {α : Type u} [DecidableEq α] {β : Type v} [Finite β] [LinearOrder β]
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : HasPosetMarkers fun y : β ↦ (φ (FreeGroup.of y)).1)
    (w' : {q // q ∈ (minimalPieceFactorisation (fun _ : Unit ↦ r)).pieces ()} →
      FreeMonoid (β × Bool))
    (hw' : ∀ q : {q // q ∈ (minimalPieceFactorisation (fun _ : Unit ↦ r)).pieces ()},
      FreeGroup.lift (fun y : β ↦ (φ (FreeGroup.of y)).1) (FreeMonoid.toFreeGroup (w' q)) =
        FreeMonoid.toFreeGroup q.1) :
    PresentedGroup
        (Set.singleton (FreeMonoid.toFreeGroup
          (((minimalPieceFactorisation (fun _ : Unit ↦ r)).pieces ()).attach.map w').prod)) ≃*
      (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ r)
  let p : β → FreeGroup α := fun y ↦ (φ (FreeGroup.of y)).1
  have hlift_p : FreeGroup.lift p = F.freeSubgroup.subtype.comp φ.toMonoidHom := by ext y; simp [p]
  have hinj_p : Function.Injective (FreeGroup.lift p) := by
    rw [hlift_p, MonoidHom.coe_comp, Subgroup.coe_subtype]
    exact Subtype.val_injective.comp φ.injective
  have hrel_eq : FreeMonoid.toFreeGroup (((F.pieces ()).attach.map w').prod) =
      sandwichedRelator F φ () := by
    apply hinj_p
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    have hmap : ((F.pieces ()).attach.map fun q ↦ FreeGroup.lift p (FreeMonoid.toFreeGroup (w' q)))
        = (F.pieces ()).map FreeMonoid.toFreeGroup := by
      conv_lhs => arg 1; ext q; rw [hw' q]
      change List.map (FreeMonoid.toFreeGroup ∘ Subtype.val) (F.pieces ()).attach = _
      rw [← List.map_map, List.attach_map_subtype_val]
    change ((F.pieces ()).attach.map
      fun q ↦ FreeGroup.lift p (FreeMonoid.toFreeGroup (w' q))).prod =
      FreeGroup.lift p (sandwichedRelator F φ ())
    rw [hmap, ← map_list_prod, F.prod_eq (), hlift_p, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, apply_sandwichedRelator]
  have hset : Set.singleton (FreeMonoid.toFreeGroup (((F.pieces ()).attach.map w').prod)) =
      Set.range (sandwichedRelator F φ) := by
    rw [hrel_eq]; exact Set.ext fun x ↦ ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨⟨⟩, h⟩ ↦ h.symm⟩
  exact (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hset)).trans
    (units_mulEquiv_sandwiched_of_poset_markers r φ hp)

/-- Full-support variant of Corollary 3.13 (`HasPosetMarkersRaw` without requiring type-`(i)`
basis elements to be cyclically reduced) when every generator of `β` occurs in the cyclic
reduction of `sandwichedRelator`. -/
theorem isOneRelatorGroup_units_of_poset_markers_of_all_mem
    {α : Type u} [DecidableEq α] {β : Type v} [LinearOrder β]
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : HasPosetMarkersRaw fun y : β ↦ (φ (FreeGroup.of y)).1)
    (hall : ∀ i : β, i ∈ letterSet (cyclicallyReduce
      (sandwichedRelator (minimalPieceFactorisation (fun _ : Unit ↦ r)) φ ()))) :
    Group.IsOneRelatorGroup (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ r)
  let p : β → FreeGroup α := fun y ↦ (φ (FreeGroup.of y)).1
  let r₀ : FreeGroup β := sandwichedRelator F φ ()
  have hfree : FreeForSubstitutionFreeGroup p {r₀} :=
    freeForSubstitutionFreeGroup_of_poset_markers_of_all_mem hall hp
  have hlift_eq : FreeGroup.lift p = F.freeSubgroup.subtype.comp φ.toMonoidHom := by ext y; simp [p]
  have hcod : FreeMonoid.toFreeGroup '' F.relSet =
      FreeGroup.lift p '' ({r₀} : Set (FreeGroup β)) := by
    have hrelSet : F.relSet = {r} := Set.range_const
    rw [hrelSet, Set.image_singleton, Set.image_singleton, hlift_eq, MonoidHom.comp_apply,
      Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom]
    exact congrArg Set.singleton (apply_sandwichedRelator F φ ()).symm
  have hdom : Set.range (sandwichedRelator F φ) = ({r₀} : Set (FreeGroup β)) :=
    Set.ext fun x ↦ ⟨fun ⟨⟨⟩, h⟩ ↦ h.symm, fun h ↦ ⟨(), h.symm⟩⟩
  let eDom := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hdom)
  let eCod := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hcod)
  have hcomm : eCod.toMonoidHom.comp (sandwichedToGroupHom F φ) =
      (freeForSubstFreeGroupHom p {r₀}).comp eDom.toMonoidHom := by
    apply PresentedGroup.ext; intro y
    change eCod (sandwichedToGroupHom F φ (PresentedGroup.of y)) =
      freeForSubstFreeGroupHom p {r₀} (eDom (PresentedGroup.mk _ (FreeGroup.of y)))
    rw [sandwichedToGroupHom_of, PresentedGroup.equivOfNormalClosureEq_mk,
      PresentedGroup.equivOfNormalClosureEq_mk]
    exact (freeForSubstFreeGroupHom_of p {r₀} y).symm
  have hinj_subst : Function.Injective (freeForSubstFreeGroupHom p {r₀}) :=
    freeForSubstitutionFreeGroup_iff.mp hfree
  have hinj_hom : Function.Injective (sandwichedToGroupHom F φ) := by
    have h1 : Function.Injective ((freeForSubstFreeGroupHom p {r₀}).comp eDom.toMonoidHom) :=
      hinj_subst.comp eDom.injective
    rw [← hcomm, MonoidHom.coe_comp] at h1
    exact h1.of_comp
  have hcon : conGen (specialInverseRel (Set.range (fun _ : Unit ↦ r))) =
      conGen (specialInverseRel ({r} : Set _)) := by
    rw [Set.range_const]
  let eU : SandwichedGroup F φ ≃* (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ :=
    (sandwiched_mulEquiv_units_of_minimal (fun _ : Unit ↦ r) φ
      ((sandwichedToGroupHom_injective_iff F φ).mp hinj_hom)).trans
      (Units.mapEquiv (SpecialInverseMonoid.equivOfConEq hcon))
  let e₀ : PresentedGroup ({r₀} : Set (FreeGroup β)) ≃* SandwichedGroup F φ :=
    PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hdom.symm)
  exact @Group.IsOneRelatorGroup.of_mulEquiv _ _ _ _
    (Group.isOneRelatorGroup_presentedGroup_singleton r₀) (e₀.trans eU)

end Papers.arxiv_2103_02995
end

