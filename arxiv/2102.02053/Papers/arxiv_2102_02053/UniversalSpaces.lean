module

public import PaperLib.Topology.Coarse.GroupAction
public import Papers.arxiv_2102_02053.Orderings

/-!
# Universal Locally Finite and Finitary Coarse Spaces

This module formalizes locally finite and finitary entourages and coarse spaces, the universal
locally finite coarse structure $\Lambda$ (`Papers.arxiv_2102_02053.universalLocallyFinite`) and
universal finitary coarse structure $\mathcal{F}$ (`Papers.arxiv_2102_02053.universalFinitary`),
the equivalence of finitary and uniformly locally finite coarse spaces and Protasov's
permutation-group base characterization of $\mathcal{F}$ ([7, Theorem 3]), the existence of a
compatible well-order and global selector on $(\mathbb{N}, \Lambda)$, the non-existence of a
$2$-selector on $(\mathbb{N}, \mathcal{F})$, and the strict refinement and selector separation
witnesses on $\mathbb{N}$ from Igor Protasov, *Selectors and orderings of coarse spaces*
(`main.tex`, arXiv:2102.02053v3, Section 4).

## Main declarations

- **Locally finite and finitary entourages**:
  - `Papers.arxiv_2102_02053.IsLocallyFiniteEntourage`,
    `Papers.arxiv_2102_02053.IsFinitaryEntourage`, together with `_def`/`_iff` characterizations
    and closure under `SetRel.id`, `∅`, subset monotonicity, binary union, `SetRel.inv`, and
    `SetRel.comp`.
- **Locally finite, finitary, and universal coarse spaces**:
  - `Papers.arxiv_2102_02053.IsLocallyFiniteCoarse`,
    `Papers.arxiv_2102_02053.IsFinitaryCoarse`,
    `Papers.arxiv_2102_02053.universalLocallyFinite` ($\Lambda$),
    `Papers.arxiv_2102_02053.universalFinitary` ($\mathcal{F}$), connectivity, universality
    equivalences, and `Papers.arxiv_2102_02053.universalFinitary_le_universalLocallyFinite`.
- **Uniform local finiteness and permutation-group base of $\mathcal{F}$ ([7, Theorem 3])**:
  - `Papers.arxiv_2102_02053.isFinitaryCoarse_iff_isUniformlyLocallyFinite`,
    `Papers.arxiv_2102_02053.universalFinitary_eq_ofPermSubgroup_top`,
    `Papers.arxiv_2102_02053.isBase_universalFinitary_perm`.
- **Global selector on `(ℕ, universalLocallyFinite ℕ)`**:
  - `Papers.arxiv_2102_02053.isCompatibleOrder_universalLocallyFinite_nat`,
    `Papers.arxiv_2102_02053.isGlobalSelector_sInf_universalLocallyFinite_nat`,
    `Papers.arxiv_2102_02053.thm6_admitsGlobalSelector_universalLocallyFinite_nat`.
- **Non-existence of $2$-selectors on `(ℕ, universalFinitary ℕ)`**:
  - `Papers.arxiv_2102_02053.exists_strictMono_monochromatic_of_tournament`,
    `Papers.arxiv_2102_02053.thm7_not_admitsTwoSelector_universalFinitary_nat`.
- **Separation witnesses on `ℕ`**:
  - `Papers.arxiv_2102_02053.universalFinitary_lt_universalLocallyFinite_nat`,
    `Papers.arxiv_2102_02053.not_admitsBornologousSelector_universalFinitary_nat`,
    `Papers.arxiv_2102_02053.not_admitsGlobalSelector_universalFinitary_nat`,
    `Papers.arxiv_2102_02053.not_isCompatibleOrder_universalFinitary_nat`,
`Papers.arxiv_2102_02053.not_isCoarselyEquivalent_universalFinitary_universalLocallyFinite_nat`.

## Source correspondence

- Specification file: `main.tex` (arXiv:2102.02053v3,
  Section 4, *Selectors of universal spaces*):
  - Locally finite and finitary entourages: `Papers.arxiv_2102_02053.IsLocallyFiniteEntourage`,
    `Papers.arxiv_2102_02053.IsFinitaryEntourage`, closure under `SetRel.inv` and `SetRel.comp`.
  - Locally finite and finitary coarse spaces: `Papers.arxiv_2102_02053.IsLocallyFiniteCoarse`,
    `Papers.arxiv_2102_02053.IsFinitaryCoarse`.
  - Universal spaces $(\omega, \Lambda)$ and $(\omega, \mathcal{F})$:
    `Papers.arxiv_2102_02053.universalLocallyFinite`,
    `Papers.arxiv_2102_02053.universalFinitary`,
    `Papers.arxiv_2102_02053.isControlled_universalLocallyFinite_iff`,
    `Papers.arxiv_2102_02053.isControlled_universalFinitary_iff`.
  - Permutation-group base of $(\omega, \mathcal{F})$ ([7, Theorem 3], line 611):
    `Papers.arxiv_2102_02053.isFinitaryCoarse_iff_isUniformlyLocallyFinite`,
    `Papers.arxiv_2102_02053.universalFinitary_eq_ofPermSubgroup_top`,
    `Papers.arxiv_2102_02053.isBase_universalFinitary_perm`.
  - Theorem 6: `Papers.arxiv_2102_02053.isCompatibleOrder_universalLocallyFinite_nat`,
    `Papers.arxiv_2102_02053.isGlobalSelector_sInf_universalLocallyFinite_nat`,
    `Papers.arxiv_2102_02053.thm6_admitsGlobalSelector_universalLocallyFinite_nat`.
  - Theorem 7: `Papers.arxiv_2102_02053.exists_strictMono_monochromatic_of_tournament`,
    `Papers.arxiv_2102_02053.thm7_not_admitsTwoSelector_universalFinitary_nat`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02053

open Set Function
open scoped SetRel
open CoarseSpace

section Entourages

variable {X : Type*}

/-- A binary relation `E : SetRel X X` is a **locally finite entourage** if for every `x : X`,
both the ball `E.image {x}` and the inverse ball `E.inv.image {x}` are finite. -/
def IsLocallyFiniteEntourage (E : SetRel X X) : Prop :=
  ∀ x : X, (E.image {x}).Finite ∧ (E.inv.image {x}).Finite

theorem isLocallyFiniteEntourage_def (E : SetRel X X) :
    IsLocallyFiniteEntourage E ↔ ∀ x : X, (E.image {x}).Finite ∧ (E.inv.image {x}).Finite :=
  Iff.rfl

theorem isLocallyFiniteEntourage_iff {E : SetRel X X} :
    IsLocallyFiniteEntourage E ↔ ∀ x : X, (E.image {x}).Finite ∧ (E.inv.image {x}).Finite :=
  Iff.rfl

/-- Every point's ball `E.image {x}` under a locally finite relation `E` is finite. -/
theorem IsLocallyFiniteEntourage.image_finite {E : SetRel X X} (hE : IsLocallyFiniteEntourage E)
    (x : X) : (E.image {x}).Finite :=
  (hE x).1

/-- Every point's inverse ball `E.inv.image {x}` under a locally finite relation `E` is finite. -/
theorem IsLocallyFiniteEntourage.inv_image_finite {E : SetRel X X}
    (hE : IsLocallyFiniteEntourage E) (x : X) : (E.inv.image {x}).Finite :=
  (hE x).2

/-- The image of any finite set under a locally finite relation is finite. -/
theorem IsLocallyFiniteEntourage.finite_image {E : SetRel X X} (hE : IsLocallyFiniteEntourage E)
    {s : Set X} (hs : s.Finite) : (E.image s).Finite := by
  refine (hs.biUnion fun y _ ↦ hE.image_finite y).subset ?_
  rintro z ⟨y, hy, hyz⟩
  exact mem_biUnion hy ⟨y, mem_singleton y, hyz⟩

/-- The diagonal relation `SetRel.id` is locally finite. -/
@[simp, grind .] theorem isLocallyFiniteEntourage_id :
    IsLocallyFiniteEntourage (SetRel.id : SetRel X X) := fun x ↦ by
  rw [SetRel.inv_id, SetRel.image_id]
  exact ⟨finite_singleton x, finite_singleton x⟩

/-- The empty relation is locally finite. -/
@[simp, grind .] theorem isLocallyFiniteEntourage_empty :
    IsLocallyFiniteEntourage (∅ : SetRel X X) := fun _ ↦ by
  rw [SetRel.inv_empty, SetRel.image_empty_left]
  exact ⟨finite_empty, finite_empty⟩

/-- Subsets of locally finite relations are locally finite. -/
theorem IsLocallyFiniteEntourage.mono {E F : SetRel X X} (hE : IsLocallyFiniteEntourage E)
    (hFE : F ⊆ E) : IsLocallyFiniteEntourage F := fun x ↦
  ⟨(hE x).1.subset (SetRel.image_subset_image_left hFE),
    (hE x).2.subset (SetRel.image_subset_image_left (SetRel.inv_mono hFE))⟩

/-- Binary unions of locally finite relations are locally finite. -/
theorem IsLocallyFiniteEntourage.union {E F : SetRel X X} (hE : IsLocallyFiniteEntourage E)
    (hF : IsLocallyFiniteEntourage F) : IsLocallyFiniteEntourage (E ∪ F) := fun x ↦ by
  have himg : (E ∪ F).image {x} = E.image {x} ∪ F.image {x} := by
    ext y; simp
  have hinv : (E ∪ F).inv.image {x} = E.inv.image {x} ∪ F.inv.image {x} := by
    ext y; simp
  rw [himg, hinv]
  exact ⟨(hE x).1.union (hF x).1, (hE x).2.union (hF x).2⟩

@[simp, grind =] theorem isLocallyFiniteEntourage_union {E F : SetRel X X} :
    IsLocallyFiniteEntourage (E ∪ F) ↔
      IsLocallyFiniteEntourage E ∧ IsLocallyFiniteEntourage F :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun h ↦ h.1.union h.2⟩

/-- Relational inversion preserves local finiteness. -/
theorem IsLocallyFiniteEntourage.inv {E : SetRel X X} (hE : IsLocallyFiniteEntourage E) :
    IsLocallyFiniteEntourage E.inv := fun x ↦
  ⟨(hE x).2, by rw [SetRel.inv_inv]; exact (hE x).1⟩

@[simp, grind =] theorem isLocallyFiniteEntourage_inv {E : SetRel X X} :
    IsLocallyFiniteEntourage E.inv ↔ IsLocallyFiniteEntourage E :=
  ⟨fun h ↦ SetRel.inv_inv (R := E) ▸ h.inv, IsLocallyFiniteEntourage.inv⟩

/-- Relational composition preserves local finiteness. -/
theorem IsLocallyFiniteEntourage.comp {E₁ E₂ : SetRel X X} (h₁ : IsLocallyFiniteEntourage E₁)
    (h₂ : IsLocallyFiniteEntourage E₂) : IsLocallyFiniteEntourage (E₁ ○ E₂) := fun x ↦ by
  refine ⟨?_, ?_⟩
  · rw [SetRel.image_comp]
    exact h₂.finite_image (h₁.image_finite x)
  · rw [SetRel.inv_comp, SetRel.image_comp]
    exact h₁.inv.finite_image (h₂.inv.image_finite x)

/-- Every finite binary relation is locally finite. -/
theorem isLocallyFiniteEntourage_of_finite {E : SetRel X X} (hE : E.Finite) :
    IsLocallyFiniteEntourage E := fun _ ↦
  ⟨(hE.image Prod.snd).subset fun _ ⟨_, _, hxy⟩ ↦ ⟨_, hxy, rfl⟩,
    (hE.image Prod.fst).subset fun _ ⟨_, _, hxy⟩ ↦ ⟨_, hxy, rfl⟩⟩

/-- A binary relation `E : SetRel X X` is a **finitary entourage** if there exists `n : ℕ` such
that `(E.image {x}).encard < n` and `(E.inv.image {x}).encard < n` for every `x : X`. -/
def IsFinitaryEntourage (E : SetRel X X) : Prop :=
  ∃ n : ℕ, ∀ x : X, (E.image {x}).encard < n ∧ (E.inv.image {x}).encard < n

theorem isFinitaryEntourage_def (E : SetRel X X) :
    IsFinitaryEntourage E ↔
      ∃ n : ℕ, ∀ x : X, (E.image {x}).encard < n ∧ (E.inv.image {x}).encard < n :=
  Iff.rfl

theorem isFinitaryEntourage_iff {E : SetRel X X} :
    IsFinitaryEntourage E ↔
      ∃ n : ℕ, ∀ x : X, (E.image {x}).encard < n ∧ (E.inv.image {x}).encard < n :=
  Iff.rfl

/-- Every finitary relation is locally finite. -/
theorem IsFinitaryEntourage.isLocallyFiniteEntourage {E : SetRel X X}
    (hE : IsFinitaryEntourage E) : IsLocallyFiniteEntourage E := by
  rcases hE with ⟨n, hn⟩
  exact fun x ↦ ⟨finite_of_encard_le_coe (hn x).1.le, finite_of_encard_le_coe (hn x).2.le⟩

/-- The diagonal relation `SetRel.id` is finitary. -/
@[simp, grind .] theorem isFinitaryEntourage_id :
    IsFinitaryEntourage (SetRel.id : SetRel X X) :=
  ⟨2, fun x ↦ by
    rw [SetRel.inv_id, SetRel.image_id, encard_singleton]
    exact ⟨Nat.cast_lt.mpr Nat.one_lt_two, Nat.cast_lt.mpr Nat.one_lt_two⟩⟩

/-- The empty relation is finitary. -/
@[simp, grind .] theorem isFinitaryEntourage_empty :
    IsFinitaryEntourage (∅ : SetRel X X) :=
  ⟨1, fun _ ↦ by
    rw [SetRel.inv_empty, SetRel.image_empty_left, encard_empty]
    exact ⟨Nat.cast_lt.mpr Nat.zero_lt_one, Nat.cast_lt.mpr Nat.zero_lt_one⟩⟩

/-- Subsets of finitary relations are finitary. -/
theorem IsFinitaryEntourage.mono {E F : SetRel X X} (hE : IsFinitaryEntourage E) (hFE : F ⊆ E) :
    IsFinitaryEntourage F :=
  let ⟨n, hn⟩ := hE
  ⟨n, fun x ↦
    ⟨(encard_le_encard (SetRel.image_subset_image_left hFE)).trans_lt (hn x).1,
      (encard_le_encard (SetRel.image_subset_image_left (SetRel.inv_mono hFE))).trans_lt (hn x).2⟩⟩

private lemma encard_add_lt_coe {s t : Set X} {n₁ n₂ : ℕ}
    (hs : s.encard < n₁) (ht : t.encard < n₂) : (s ∪ t).encard < ((n₁ + n₂ : ℕ) : ℕ∞) := by
  obtain ⟨m₁, hm₁⟩ := (finite_of_encard_le_coe hs.le).exists_encard_eq_coe
  obtain ⟨m₂, hm₂⟩ := (finite_of_encard_le_coe ht.le).exists_encard_eq_coe
  rw [hm₁, Nat.cast_lt] at hs
  rw [hm₂, Nat.cast_lt] at ht
  refine (encard_union_le s t).trans_lt ?_
  rw [hm₁, hm₂, ← Nat.cast_add, Nat.cast_lt]
  exact Nat.add_lt_add hs ht

/-- Binary unions of finitary relations are finitary. -/
theorem IsFinitaryEntourage.union {E F : SetRel X X} (hE : IsFinitaryEntourage E)
    (hF : IsFinitaryEntourage F) : IsFinitaryEntourage (E ∪ F) := by
  rcases hE with ⟨n₁, h₁⟩
  rcases hF with ⟨n₂, h₂⟩
  refine ⟨n₁ + n₂, fun x ↦ ?_⟩
  have himg : (E ∪ F).image {x} = E.image {x} ∪ F.image {x} := by
    ext y; simp
  have hinv : (E ∪ F).inv.image {x} = E.inv.image {x} ∪ F.inv.image {x} := by
    ext y; simp
  rw [himg, hinv]
  exact ⟨encard_add_lt_coe (h₁ x).1 (h₂ x).1, encard_add_lt_coe (h₁ x).2 (h₂ x).2⟩

@[simp, grind =] theorem isFinitaryEntourage_union {E F : SetRel X X} :
    IsFinitaryEntourage (E ∪ F) ↔ IsFinitaryEntourage E ∧ IsFinitaryEntourage F :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun h ↦ h.1.union h.2⟩

/-- Relational inversion preserves the finitary property. -/
theorem IsFinitaryEntourage.inv {E : SetRel X X} (hE : IsFinitaryEntourage E) :
    IsFinitaryEntourage E.inv :=
  let ⟨n, hn⟩ := hE
  ⟨n, fun x ↦ ⟨(hn x).2, by rw [SetRel.inv_inv]; exact (hn x).1⟩⟩

@[simp, grind =] theorem isFinitaryEntourage_inv {E : SetRel X X} :
    IsFinitaryEntourage E.inv ↔ IsFinitaryEntourage E :=
  ⟨fun h ↦ SetRel.inv_inv (R := E) ▸ h.inv, IsFinitaryEntourage.inv⟩

private lemma encard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (encard_union_le _ _).trans (add_le_add le_rfl ih)

private lemma encard_comp_image_lt {E₁ E₂ : SetRel X X} {n₁ n₂ : ℕ}
    (h₁ : ∀ x : X, (E₁.image {x}).encard < n₁) (h₂ : ∀ y : X, (E₂.image {y}).encard < n₂)
    (x : X) : ((E₁ ○ E₂).image {x}).encard < ((n₁ * n₂ + 1 : ℕ) : ℕ∞) := by
  have hfin : (E₁.image {x}).Finite := finite_of_encard_le_coe (h₁ x).le
  let F : Finset X := hfin.toFinset
  have hF_card : F.card ≤ n₁ - 1 := by
    have hlt : (F.card : ℕ∞) < n₁ := by
      rw [← hfin.encard_eq_coe_toFinset_card]
      exact h₁ x
    exact Nat.le_sub_one_of_lt (Nat.cast_lt.mp hlt)
  have hsub : (E₁ ○ E₂).image {x} ⊆ ⋃ y ∈ F, E₂.image {y} := by
    rw [SetRel.image_comp]
    rintro z ⟨y, hy, hyz⟩
    exact mem_biUnion (hfin.mem_toFinset.mpr hy) ⟨y, mem_singleton y, hyz⟩
  have hterm : ∀ y ∈ F, (E₂.image {y}).encard ≤ ((n₂ - 1 : ℕ) : ℕ∞) := fun y _ ↦ by
    obtain ⟨m, hm⟩ := (finite_of_encard_le_coe (h₂ y).le).exists_encard_eq_coe
    rw [hm, Nat.cast_le]
    exact Nat.le_sub_one_of_lt (Nat.cast_lt.mp (hm ▸ h₂ y))
  calc
    ((E₁ ○ E₂).image {x}).encard ≤ (⋃ y ∈ F, E₂.image {y}).encard := encard_le_encard hsub
    _ ≤ ∑ y ∈ F, (E₂.image {y}).encard := encard_biUnion_finset_le F _
    _ ≤ ∑ _y ∈ F, ((n₂ - 1 : ℕ) : ℕ∞) := Finset.sum_le_sum hterm
    _ = ((F.card * (n₂ - 1) : ℕ) : ℕ∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (((n₁ - 1) * (n₂ - 1) : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hF_card)
    _ < ((n₁ * n₂ + 1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_lt]
      have hmul : (n₁ - 1) * (n₂ - 1) ≤ n₁ * n₂ :=
        Nat.mul_le_mul (Nat.sub_le n₁ 1) (Nat.sub_le n₂ 1)
      exact Nat.lt_succ_of_le hmul

/-- Relational composition preserves the finitary property. -/
theorem IsFinitaryEntourage.comp {E₁ E₂ : SetRel X X} (h₁ : IsFinitaryEntourage E₁)
    (h₂ : IsFinitaryEntourage E₂) : IsFinitaryEntourage (E₁ ○ E₂) := by
  rcases h₁ with ⟨n₁, hn₁⟩
  rcases h₂ with ⟨n₂, hn₂⟩
  refine ⟨n₁ * n₂ + 1, fun x ↦ ⟨encard_comp_image_lt (fun y ↦ (hn₁ y).1) (fun y ↦ (hn₂ y).1) x, ?_⟩⟩
  rw [SetRel.inv_comp, Nat.mul_comm n₁ n₂]
  exact encard_comp_image_lt (fun y ↦ (hn₂ y).2) (fun y ↦ (hn₁ y).2) x

/-- Every singleton pair relation `{(x, y)}` is finitary. -/
theorem isFinitaryEntourage_singleton (x y : X) : IsFinitaryEntourage ({(x, y)} : SetRel X X) :=
  ⟨2, fun z ↦ by
    refine ⟨?_, ?_⟩
    · refine (encard_le_encard (t := {y}) ?_).trans_lt ?_
      · rintro w ⟨_, _, hzw⟩
        exact mem_singleton_iff.mpr (Prod.ext_iff.mp (mem_singleton_iff.mp hzw)).2
      · rw [encard_singleton]; exact Nat.cast_lt.mpr Nat.one_lt_two
    · refine (encard_le_encard (t := {x}) ?_).trans_lt ?_
      · rintro w ⟨_, _, hzw⟩
        exact mem_singleton_iff.mpr (Prod.ext_iff.mp (mem_singleton_iff.mp hzw)).1
      · rw [encard_singleton]; exact Nat.cast_lt.mpr Nat.one_lt_two⟩

end Entourages

section UniversalCoarseSpaces

variable (X : Type*)

/-- A coarse space `X` is **locally finite** if every controlled entourage is locally finite. -/
def IsLocallyFiniteCoarse [CoarseSpace X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → IsLocallyFiniteEntourage E

theorem isLocallyFiniteCoarse_def [CoarseSpace X] :
    IsLocallyFiniteCoarse X ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → IsLocallyFiniteEntourage E :=
  Iff.rfl

theorem isLocallyFiniteCoarse_iff [CoarseSpace X] :
    IsLocallyFiniteCoarse X ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → IsLocallyFiniteEntourage E :=
  Iff.rfl

/-- A coarse space `X` is **finitary** if every controlled entourage is finitary. -/
def IsFinitaryCoarse [CoarseSpace X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → IsFinitaryEntourage E

theorem isFinitaryCoarse_def [CoarseSpace X] :
    IsFinitaryCoarse X ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → IsFinitaryEntourage E :=
  Iff.rfl

theorem isFinitaryCoarse_iff [CoarseSpace X] :
    IsFinitaryCoarse X ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → IsFinitaryEntourage E :=
  Iff.rfl

/-- Every finitary coarse space is locally finite. -/
theorem IsFinitaryCoarse.isLocallyFiniteCoarse [CoarseSpace X] (h : IsFinitaryCoarse X) :
    IsLocallyFiniteCoarse X :=
  fun _ hE ↦ (h hE).isLocallyFiniteEntourage

/-- The **universal locally finite coarse structure** $\Lambda$ on `X`, in which a binary
relation is controlled iff it is locally finite. -/
@[instance_reducible] def universalLocallyFinite : CoarseSpace X :=
  ofIsControlled {E : SetRel X X | IsLocallyFiniteEntourage E}
    isLocallyFiniteEntourage_id
    (fun _ _ hE hFE ↦ hE.mono hFE)
    (fun _ _ hE hF ↦ hE.union hF)
    (fun _ hE ↦ hE.inv)
    (fun _ _ hE hF ↦ hE.comp hF)

@[simp, grind norm] theorem isControlled_universalLocallyFinite_iff {X : Type*}
    {E : SetRel X X} :
    @IsControlled X (universalLocallyFinite X) E ↔ IsLocallyFiniteEntourage E := Iff.rfl

/-- `universalLocallyFinite X` is coarsely connected. -/
theorem isConnected_universalLocallyFinite : @IsConnected X (universalLocallyFinite X) :=
  @IsConnected.mk X (universalLocallyFinite X) fun x y ↦
    (isFinitaryEntourage_singleton x y).isLocallyFiniteEntourage

/-- `universalLocallyFinite X` is a locally finite coarse space. -/
theorem isLocallyFiniteCoarse_universalLocallyFinite :
    @IsLocallyFiniteCoarse X (universalLocallyFinite X) :=
  fun _ hE ↦ hE

/-- The **universal finitary coarse structure** $\mathcal{F}$ on `X`, in which a binary relation
is controlled iff it is finitary. -/
@[instance_reducible] def universalFinitary : CoarseSpace X :=
  ofIsControlled {E : SetRel X X | IsFinitaryEntourage E}
    isFinitaryEntourage_id
    (fun _ _ hE hFE ↦ hE.mono hFE)
    (fun _ _ hE hF ↦ hE.union hF)
    (fun _ hE ↦ hE.inv)
    (fun _ _ hE hF ↦ hE.comp hF)

@[simp, grind norm] theorem isControlled_universalFinitary_iff {X : Type*} {E : SetRel X X} :
    @IsControlled X (universalFinitary X) E ↔ IsFinitaryEntourage E := Iff.rfl

/-- `universalFinitary X` is coarsely connected. -/
theorem isConnected_universalFinitary : @IsConnected X (universalFinitary X) :=
  @IsConnected.mk X (universalFinitary X) fun x y ↦ isFinitaryEntourage_singleton x y

/-- `universalFinitary X` is a finitary coarse space. -/
theorem isFinitaryCoarse_universalFinitary : @IsFinitaryCoarse X (universalFinitary X) :=
  fun _ hE ↦ hE

/-- The universal finitary coarse structure refines the universal locally finite coarse
structure. -/
theorem universalFinitary_le_universalLocallyFinite :
    universalFinitary X ≤ universalLocallyFinite X :=
  fun _ hE ↦ hE.isLocallyFiniteEntourage

/-- `universalLocallyFinite X` is the coarsest locally finite coarse structure on `X`. -/
theorem le_universalLocallyFinite_iff {X : Type*} {c : CoarseSpace X} :
    c ≤ universalLocallyFinite X ↔ @IsLocallyFiniteCoarse X c := Iff.rfl

/-- `universalFinitary X` is the coarsest finitary coarse structure on `X`. -/
theorem le_universalFinitary_iff {X : Type*} {c : CoarseSpace X} :
    c ≤ universalFinitary X ↔ @IsFinitaryCoarse X c := Iff.rfl

end UniversalCoarseSpaces

section PermutationGroupBase

/-- A coarse space is finitary if and only if it is uniformly locally finite: controlledness is
closed under relational inversion, so uniform bounds on forward slices `E.image {x}` are
equivalent to uniform bounds on both `E.image {x}` and `E.inv.image {x}`. -/
theorem isFinitaryCoarse_iff_isUniformlyLocallyFinite (X : Type*) [CoarseSpace X] :
    IsFinitaryCoarse X ↔ IsUniformlyLocallyFinite X := by
  rw [isFinitaryCoarse_iff, isUniformlyLocallyFinite_iff]
  refine ⟨fun h E hE ↦ ?_, fun h E hE ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h hE
    exact ⟨n, fun x ↦ by rw [Set.univ_inter]; exact (hn x).1.le⟩
  · obtain ⟨m₁, hm₁⟩ := h hE
    obtain ⟨m₂, hm₂⟩ := h hE.inv
    refine ⟨max m₁ m₂ + 1, fun x ↦ ⟨?_, ?_⟩⟩
    · have h₁ : (E.image {x}).encard ≤ ((max m₁ m₂ : ℕ) : ℕ∞) := by
        simpa [Set.univ_inter] using (hm₁ x).trans (Nat.cast_le.mpr (le_max_left m₁ m₂))
      exact h₁.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    · have h₂ : (E.inv.image {x}).encard ≤ ((max m₁ m₂ : ℕ) : ℕ∞) := by
        simpa [Set.univ_inter] using (hm₂ x).trans (Nat.cast_le.mpr (le_max_right m₁ m₂))
      exact h₂.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))

/-- The universal finitary coarse structure on `X` coincides with the coarse structure induced by
the full permutation group `⊤ : Subgroup (Equiv.Perm X)` (Protasov [7, Theorem 3]). -/
theorem universalFinitary_eq_ofPermSubgroup_top (X : Type*) :
    universalFinitary X = ofPermSubgroup (⊤ : Subgroup (Equiv.Perm X)) := by
  refine le_antisymm ?_ ?_
  · have hulf : @IsUniformlyLocallyFinite X (universalFinitary X) :=
      (@isFinitaryCoarse_iff_isUniformlyLocallyFinite X (universalFinitary X)).mp
        (isFinitaryCoarse_universalFinitary X)
    calc
      universalFinitary X = ofPermSubgroup (@compatiblePerm X (universalFinitary X)) :=
        @eq_ofPermSubgroup_compatiblePerm X (universalFinitary X) hulf
      _ ≤ ofPermSubgroup (⊤ : Subgroup (Equiv.Perm X)) :=
        ofPermSubgroup_mono le_top
  · rw [le_universalFinitary_iff, isFinitaryCoarse_iff_isUniformlyLocallyFinite]
    exact isUniformlyLocallyFinite_ofPermSubgroup (⊤ : Subgroup (Equiv.Perm X))

/-- Protasov's permutation-group base for the universal finitary coarse structure (`main.tex`
line 611, [7, Theorem 3]): the relations `{(x, y) | ∃ g ∈ F, x = g y}` as `F` ranges over
finite subsets of `Equiv.Perm X` containing `1` form a coarse base for `universalFinitary X`.
(Since `g ∈ F ↔ g⁻¹ ∈ F.image Inv.inv` and `1⁻¹ = 1`, this family coincides with the family
`{(x, y) | ∃ g ∈ F, y = g x}`.) -/
theorem isBase_universalFinitary_perm (X : Type*) :
    @IsBase X (universalFinitary X)
      {E : SetRel X X | ∃ F : Finset (Equiv.Perm X), (1 : Equiv.Perm X) ∈ F ∧
        E = {p : X × X | ∃ g ∈ F, p.1 = g p.2}} := by
  classical
  rw [universalFinitary_eq_ofPermSubgroup_top X]
  refine ⟨?_, fun E hE ↦ ?_⟩
  · rintro _ ⟨F, _, rfl⟩
    rw [isControlled_ofPermSubgroup_iff_subset]
    refine ⟨F.image (·⁻¹), Set.subset_univ _, fun ⟨x, y⟩ ⟨g, hg, hxy⟩ ↦ ?_⟩
    refine ⟨g⁻¹, Finset.mem_image_of_mem _ hg, ?_⟩
    dsimp only at hxy ⊢
    rw [hxy]
    exact g.symm_apply_apply y
  · obtain ⟨F₀, _, hF₀⟩ := isControlled_ofPermSubgroup_iff_subset.mp hE
    let F : Finset (Equiv.Perm X) := insert 1 (F₀.image (·⁻¹))
    refine ⟨{p : X × X | ∃ g ∈ F, p.1 = g p.2},
      ⟨F, Finset.mem_insert_self 1 _, rfl⟩, fun ⟨x, y⟩ hxy ↦ ?_⟩
    obtain ⟨g, hg, hgx⟩ := hF₀ (x, y) hxy
    refine ⟨g⁻¹, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg), ?_⟩
    dsimp only at hgx ⊢
    rw [← hgx]
    exact (g.symm_apply_apply x).symm

end PermutationGroupBase

section UniversalLocallyFiniteSelector

/-- The standard well-order on `ℕ` is compatible with the universal locally finite coarse
structure `universalLocallyFinite ℕ`. -/
theorem isCompatibleOrder_universalLocallyFinite_nat :
    @IsCompatibleOrder ℕ (universalLocallyFinite ℕ) _ := by
  classical
  refine @IsCompatibleOrder.mk ℕ (universalLocallyFinite ℕ) _ fun E hE ↦ ?_
  have hE_lf : IsLocallyFiniteEntourage E := hE
  let S : ℕ → Finset ℕ := fun x ↦ insert x (hE_lf.image_finite x).toFinset
  have hS_ne : ∀ x : ℕ, (S x).Nonempty := fun x ↦ Finset.insert_nonempty x _
  let lo : ℕ → ℕ := fun x ↦ (S x).min' (hS_ne x)
  let hi : ℕ → ℕ := fun x ↦ (S x).max' (hS_ne x)
  have hlo_le_self : ∀ x : ℕ, lo x ≤ x := fun x ↦ Finset.min'_le _ _ (Finset.mem_insert_self x _)
  have hself_le_hi : ∀ x : ℕ, x ≤ hi x := fun x ↦ Finset.le_max' _ _ (Finset.mem_insert_self x _)
  have hmem_S : ∀ {x z : ℕ}, z ∈ E.image {x} → z ∈ S x := fun {x z} hz ↦
    Finset.mem_insert_of_mem ((hE_lf.image_finite x).mem_toFinset.mpr hz)
  let Ebar : SetRel ℕ ℕ := {p : ℕ × ℕ | lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}
  have hEEbar : E ⊆ Ebar := fun ⟨x, z⟩ hxz ↦ by
    have hzS : z ∈ S x := hmem_S ⟨x, mem_singleton x, hxz⟩
    exact ⟨Finset.min'_le _ _ hzS, Finset.le_max' _ _ hzS⟩
  have hEbar_lf : IsLocallyFiniteEntourage Ebar := fun x ↦ by
    refine ⟨(finite_Icc (lo x) (hi x)).subset ?_,
      ((finite_Iic x).union (hE_lf.inv.finite_image (finite_Iic x))).subset ?_⟩
    · rintro y ⟨w, hw, hwy⟩
      rw [mem_singleton_iff.mp hw] at hwy
      exact hwy
    · rintro z ⟨w, hw, hzw⟩
      rw [mem_singleton_iff.mp hw] at hzw
      rcases le_or_gt z x with hzx | hxz
      · exact Or.inl hzx
      · refine Or.inr ⟨lo z, hzw.1, ?_⟩
        have hlo_ne : lo z ≠ z := (hzw.1.trans_lt hxz).ne
        have hlo_S : lo z ∈ S z := Finset.min'_mem _ _
        rcases Finset.mem_insert.mp hlo_S with hEq | hmem
        · exact absurd hEq hlo_ne
        · rcases (hE_lf.image_finite z).mem_toFinset.mp hmem with ⟨u, hu, huz⟩
          exact mem_singleton_iff.mp hu ▸ huz
  refine ⟨Ebar, hEbar_lf, hEEbar, fun x y hyEbar ↦ ?_⟩
  have hnot : ¬ (lo x ≤ y ∧ y ≤ hi x) := fun h ↦ hyEbar ⟨x, mem_singleton x, h⟩
  refine ⟨fun hxy x' hx' ↦ ?_, fun hyx x' hx' ↦ ?_⟩
  · have hy_gt : hi x < y := lt_of_not_ge fun hyhi ↦ hnot ⟨(hlo_le_self x).trans hxy.le, hyhi⟩
    exact (Finset.le_max' _ _ (hmem_S hx')).trans_lt hy_gt
  · have hy_lt : y < lo x := lt_of_not_ge fun hloy ↦ hnot ⟨hloy, hyx.le.trans (hself_le_hi x)⟩
    exact hy_lt.trans_le (Finset.min'_le _ _ (hmem_S hx'))

/-- `A ↦ sInf (A : Set ℕ)` is a global selector on `(ℕ, universalLocallyFinite ℕ)`. -/
theorem isGlobalSelector_sInf_universalLocallyFinite_nat :
    @IsGlobalSelector ℕ (universalLocallyFinite ℕ) (fun A : Hyperballean ℕ ↦ sInf (A : Set ℕ)) := by
  have heq : (fun A : Hyperballean ℕ ↦ sInf (A : Set ℕ)) = wellOrderMinSelector ℕ := by
    funext A
    exact le_antisymm (Nat.sInf_le (wellOrderMinSelector_mem A))
      (wellOrderMinSelector_le (Nat.sInf_mem A.nonempty))
  rw [heq]
  exact @IsCompatibleOrder.isGlobalSelector_wellOrderMinSelector ℕ (universalLocallyFinite ℕ) _ _
    isCompatibleOrder_universalLocallyFinite_nat

/-- The universal locally finite coarse space `(ℕ, universalLocallyFinite ℕ)` admits a global
selector. -/
theorem thm6_admitsGlobalSelector_universalLocallyFinite_nat :
    @AdmitsGlobalSelector ℕ (universalLocallyFinite ℕ) :=
  (@admitsGlobalSelector_iff ℕ (universalLocallyFinite ℕ)).mpr
    ⟨_, isGlobalSelector_sInf_universalLocallyFinite_nat⟩

end UniversalLocallyFiniteSelector

section UniversalFinitaryNoTwoSelector

private def flipBlockIdx (t : ℕ) : ℕ :=
  2 * (t.sqrt * t.sqrt) + 2 * t.sqrt - t

private lemma flipBlockIdx_involutive (t : ℕ) : flipBlockIdx (flipBlockIdx t) = t := by
  let n : ℕ := t.sqrt
  have hn₁ : n * n ≤ t := Nat.sqrt_le t
  have hn₂ : t < (n + 1) * (n + 1) := Nat.lt_succ_sqrt t
  have hmul : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
  let m : ℕ := flipBlockIdx t
  have hm_eq : m = 2 * (n * n) + 2 * n - t := rfl
  have hm_sq : n * n ≤ m ∧ m < (n + 1) * (n + 1) := by omega
  have hsqrt : m.sqrt = n := (Nat.eq_sqrt.mpr hm_sq).symm
  change 2 * (m.sqrt * m.sqrt) + 2 * m.sqrt - m = t
  rw [hsqrt]
  omega

private lemma flipBlockIdx_sq_add {n i : ℕ} (hi : i ≤ 2 * n) :
    flipBlockIdx (n * n + i) = n * n + (2 * n - i) := by
  have hsqrt : (n * n + i).sqrt = n := (Nat.eq_sqrt.mpr ⟨Nat.le_add_right _ _, by nlinarith⟩).symm
  dsimp only [flipBlockIdx]
  rw [hsqrt]
  omega

/-- Infinite Ramsey theorem for tournaments on `ℕ`: any binary relation `r : ℕ → ℕ → Prop` that is
total on distinct pairs admits a strictly increasing monochromatic sequence `a : ℕ → ℕ`
satisfying either `∀ i < j, r (a i) (a j)` or `∀ i < j, r (a j) (a i)`. -/
theorem exists_strictMono_monochromatic_of_tournament (r : ℕ → ℕ → Prop)
    (htot : ∀ x y : ℕ, x ≠ y → r x y ∨ r y x) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ((∀ ⦃i j : ℕ⦄, i < j → r (a i) (a j)) ∨ (∀ ⦃i j : ℕ⦄, i < j → r (a j) (a i))) := by
  classical
  let step : {S : Set ℕ // S.Infinite} → {S : Set ℕ // S.Infinite} × Bool := fun T ↦
    let b₀ := sInf T.1
    let T₁ := {y ∈ T.1 | y ≠ b₀ ∧ r b₀ y}
    let T₂ := {y ∈ T.1 | y ≠ b₀ ∧ r y b₀}
    have hsub : T.1 \ {b₀} ⊆ T₁ ∪ T₂ := fun y ⟨hyT, hyb⟩ ↦
      (htot b₀ y (fun heq ↦ hyb (mem_singleton_iff.mpr heq.symm))).elim
        (fun hr ↦ Or.inl ⟨hyT, fun heq ↦ hyb (mem_singleton_iff.mpr heq), hr⟩)
        (fun hr ↦ Or.inr ⟨hyT, fun heq ↦ hyb (mem_singleton_iff.mpr heq), hr⟩)
    have hunion : T₁.Infinite ∨ T₂.Infinite :=
      Set.infinite_union.mp ((T.2.sdiff (finite_singleton b₀)).mono hsub)
    if h : T₁.Infinite then (⟨T₁, h⟩, true) else (⟨T₂, hunion.resolve_left h⟩, false)
  let seq : ℕ → {S : Set ℕ // S.Infinite} :=
    Nat.rec ⟨Set.univ, infinite_univ⟩ (fun _ T ↦ (step T).1)
  let col : ℕ → Bool := fun n ↦ (step (seq n)).2
  let b : ℕ → ℕ := fun n ↦ sInf (seq n).1
  have hseq_succ : ∀ n : ℕ, (seq (n + 1)).1 ⊆ (seq n).1 \ {b n} := fun n ↦ by
    change (step (seq n)).1.1 ⊆ (seq n).1 \ {b n}
    dsimp only [step]
    split_ifs
    · exact fun y ⟨hy₁, hy₂, _⟩ ↦ ⟨hy₁, fun heq ↦ hy₂ (mem_singleton_iff.mp heq)⟩
    · exact fun y ⟨hy₁, hy₂, _⟩ ↦ ⟨hy₁, fun heq ↦ hy₂ (mem_singleton_iff.mp heq)⟩
  have hseq_sub : ∀ {m n : ℕ}, m < n → (seq n).1 ⊆ (seq (m + 1)).1 := by
    intro m n hmn
    induction n with
    | zero => exact absurd hmn (Nat.not_lt_zero m)
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact (hseq_succ k).trans (sdiff_subset.trans (ih hlt))
      · exact Subset.rfl
  have hb_mem : ∀ n : ℕ, b n ∈ (seq n).1 := fun n ↦ Nat.sInf_mem (seq n).2.nonempty
  have hb_mono : StrictMono b := fun m n hmn ↦ by
    have hbn : b n ∈ (seq m).1 \ {b m} := hseq_succ m (hseq_sub hmn (hb_mem n))
    exact lt_of_le_of_ne (Nat.sInf_le hbn.1) (Ne.symm hbn.2)
  have hrel_true : ∀ {m n : ℕ}, m < n → col m = true → r (b m) (b n) := fun {m n} hmn hcm ↦ by
    have hbn : b n ∈ (seq (m + 1)).1 := hseq_sub hmn (hb_mem n)
    change b n ∈ (step (seq m)).1.1 at hbn
    dsimp only [step] at hbn
    split_ifs at hbn with hcond
    · exact hbn.2.2
    · have hfalse : col m = false := by
        change (step (seq m)).2 = false
        dsimp only [step]
        simp only [hcond, ↓reduceDIte]
      exact absurd (hcm.symm.trans hfalse) Bool.false_ne_true.symm
  have hrel_false : ∀ {m n : ℕ}, m < n → col m = false → r (b n) (b m) := fun {m n} hmn hcm ↦ by
    have hbn : b n ∈ (seq (m + 1)).1 := hseq_sub hmn (hb_mem n)
    change b n ∈ (step (seq m)).1.1 at hbn
    dsimp only [step] at hbn
    split_ifs at hbn with hcond
    · have htrue : col m = true := by
        change (step (seq m)).2 = true
        dsimp only [step]
        simp only [hcond, ↓reduceDIte]
      exact absurd (hcm.symm.trans htrue) Bool.false_ne_true
    · exact hbn.2.2
  have huniv_cov : (Set.univ : Set ℕ) = {n : ℕ | col n = true} ∪ {n : ℕ | col n = false} := by
    ext n; simp only [mem_univ, mem_union, mem_ofPred_eq, Bool.eq_false_or_eq_true]
  have hcol_inf : ({n : ℕ | col n = true}).Infinite ∨ ({n : ℕ | col n = false}).Infinite :=
    Set.infinite_union.mp (huniv_cov ▸ infinite_univ)
  have mk_subseq : ∀ {I : Set ℕ}, I.Infinite →
      ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ n : ℕ, idx n ∈ I := fun {I} hI ↦ by
    have hI_next : ∀ k : ℕ, (I ∩ Set.Ioi k).Nonempty := by
      intro k
      have hdiff : (I \ Set.Iic k).Infinite := hI.sdiff (finite_Iic k)
      rcases hdiff.nonempty with ⟨y, hyI, hyk⟩
      exact ⟨y, hyI, mem_Ioi.mpr (lt_of_not_ge (mt mem_Iic.mpr hyk))⟩
    let idx : ℕ → ℕ := Nat.rec (sInf I) (fun _ prev ↦ sInf (I ∩ Set.Ioi prev))
    have hidx_mem : ∀ n : ℕ, idx n ∈ I := fun n ↦ by
      induction n with
      | zero => exact Nat.sInf_mem hI.nonempty
      | succ k _ => exact (Nat.sInf_mem (hI_next (idx k))).1
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦
      (Nat.sInf_mem (hI_next (idx k))).2
    exact ⟨idx, hidx_mono, hidx_mem⟩
  rcases hcol_inf with hT | hF
  · rcases mk_subseq hT with ⟨idx, hidx_mono, hidx_mem⟩
    exact ⟨b ∘ idx, hb_mono.comp hidx_mono, Or.inl fun _ _ hij ↦
      hrel_true (hidx_mono hij) (hidx_mem _)⟩
  · rcases mk_subseq hF with ⟨idx, hidx_mono, hidx_mem⟩
    exact ⟨b ∘ idx, hb_mono.comp hidx_mono, Or.inr fun _ _ hij ↦
      hrel_false (hidx_mono hij) (hidx_mem _)⟩

/-- The universal finitary coarse space `(ℕ, universalFinitary ℕ)` does not admit a
$2$-selector. -/
theorem thm7_not_admitsTwoSelector_universalFinitary_nat :
    ¬ @AdmitsTwoSelector ℕ (universalFinitary ℕ) := by
  classical
  let _ : CoarseSpace ℕ := universalFinitary ℕ
  rintro ⟨f, hf⟩
  let r : ℕ → ℕ → Prop := fun x y ↦
    ∃ hne : x ≠ y, f ⟨pairSet x y, pairSet_mem_pairFamily hne⟩ = x
  have htot : ∀ x y : ℕ, x ≠ y → r x y ∨ r y x := fun x y hne ↦ by
    let P : pairFamily ℕ := ⟨pairSet x y, pairSet_mem_pairFamily hne⟩
    rcases mem_insert_iff.mp (hf.mem P) with hfx | hfy
    · exact Or.inl ⟨hne, hfx⟩
    · have hP : P = ⟨pairSet y x, pairSet_mem_pairFamily hne.symm⟩ :=
        Subtype.ext (pairSet_comm x y)
      exact Or.inr ⟨hne.symm, hP ▸ mem_singleton_iff.mp hfy⟩
  rcases exists_strictMono_monochromatic_of_tournament r htot with ⟨a, ha, hmono⟩
  let h : ℕ → ℕ := fun x ↦
    if hx : ∃ t : ℕ, a t = x then a (flipBlockIdx (Classical.choose hx)) else x
  have hh_apply : ∀ t : ℕ, h (a t) = a (flipBlockIdx t) := fun t ↦ by
    have hx : ∃ s : ℕ, a s = a t := ⟨t, rfl⟩
    dsimp only [h]
    simp only [hx, ↓reduceDIte]
    rw [ha.injective (Classical.choose_spec hx)]
  have hh_inv : ∀ x : ℕ, h (h x) = x := fun x ↦ by
    by_cases hx : ∃ t : ℕ, a t = x
    · rcases hx with ⟨t, rfl⟩
      rw [hh_apply t, hh_apply (flipBlockIdx t), flipBlockIdx_involutive t]
    · dsimp only [h]
      simp only [hx, ↓reduceDIte]
  let E : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 = p.1 ∨ p.2 = h p.1}
  have hE_fin : IsFinitaryEntourage E := ⟨3, fun x ↦ by
    have himg : E.image {x} ⊆ {x, h x} := by
      rintro y ⟨w, hw, hwy⟩
      rw [mem_singleton_iff.mp hw] at hwy
      change y = x ∨ y = h x at hwy
      rcases hwy with h1 | h2
      · exact h1 ▸ mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton_iff.mpr h2)
    have hinv : E.inv.image {x} ⊆ {x, h x} := by
      rintro y ⟨w, hw, hwy⟩
      rw [mem_singleton_iff.mp hw] at hwy
      change x = y ∨ x = h y at hwy
      rcases hwy with h1 | h2
      · exact h1.symm ▸ mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton_iff.mpr (by rw [h2, hh_inv]))
    have hcard_le : ({x, h x} : Set ℕ).encard < (3 : ℕ∞) := by
      refine (encard_insert_le {h x} x).trans_lt ?_
      rw [encard_singleton]
      exact Nat.cast_lt.mpr (by decide)
    exact ⟨(encard_le_encard himg).trans_lt hcard_le,
      (encard_le_encard hinv).trans_lt hcard_le⟩⟩
  let R : SetRel (pairFamily ℕ) (pairFamily ℕ) :=
    Prod.map Subtype.val Subtype.val ⁻¹' expRel E
  have hR_ctrl : IsControlled R := isControlled_comap_preimage (isControlled_expRel hE_fin)
  let H : SetRel ℕ ℕ := Prod.map f f '' R
  have hH_fin : IsFinitaryEntourage H := hf.isBornologous hR_ctrl
  rcases hH_fin with ⟨k, hk⟩
  let n : ℕ := k + 1
  let m : ℕ := n * n
  let A : Fin n → pairFamily ℕ := fun i ↦
    ⟨pairSet (a (m + i.1)) (a (m + n)),
      pairSet_mem_pairFamily (ha.injective.ne (by omega))⟩
  let A' : Fin n → pairFamily ℕ := fun i ↦
    ⟨pairSet (a (m + n)) (a (m + (2 * n - i.1))),
      pairSet_mem_pairFamily (ha.injective.ne (by omega))⟩
  have hAA'_H : ∀ i : Fin n, (f (A i), f (A' i)) ∈ H := fun i ↦ by
    refine ⟨(A i, A' i), mem_expRel_iff.mpr ⟨?_, ?_⟩, rfl⟩
    · intro w hw
      rcases mem_insert_iff.mp hw with rfl | hwm
      · refine ⟨a (m + (2 * n - i.1)), mem_insert_of_mem _ (mem_singleton _), Or.inr ?_⟩
        rw [hh_apply (m + (2 * n - i.1)), flipBlockIdx_sq_add (by omega)]
        exact congr_arg a (by dsimp only [m]; omega)
      · rw [mem_singleton_iff.mp hwm]
        exact ⟨a (m + n), mem_insert _ _, Or.inl rfl⟩
    · intro w hw
      rcases mem_insert_iff.mp hw with rfl | hwm
      · exact ⟨a (m + n), mem_insert_of_mem _ (mem_singleton _), Or.inl rfl⟩
      · rw [mem_singleton_iff.mp hwm]
        refine ⟨a (m + i.1), mem_insert _ _, Or.inr ?_⟩
        rw [hh_apply (m + i.1), flipBlockIdx_sq_add (by omega)]
  rcases hmono with hlt | hgt
  · have hg_mem : ∀ i : Fin n, a (m + i.1) ∈ H.inv.image {a (m + n)} := fun i ↦ by
      rcases hlt (show m + i.1 < m + n by omega) with ⟨hne₁, hfA⟩
      rcases hlt (show m + n < m + (2 * n - i.1) by omega) with ⟨hne₂, hfA'⟩
      have hAi : f (A i) = a (m + i.1) := hfA
      have hA'i : f (A' i) = a (m + n) := hfA'
      refine ⟨a (m + n), mem_singleton _, ?_⟩
      rw [← hAi, ← hA'i]
      exact hAA'_H i
    have hg_inj : Function.Injective (fun i : Fin n ↦ a (m + i.1)) := fun i j hij ↦
      Fin.ext (Nat.add_left_cancel (ha.injective hij))
    have hle : (n : ℕ∞) ≤ (H.inv.image {a (m + n)}).encard :=
      (le_encard_iff_exists_fin_injective _ n).mpr ⟨fun i ↦ a (m + i.1), hg_mem, hg_inj⟩
    have hlt_k : (n : ℕ∞) < k := hle.trans_lt (hk (a (m + n))).2
    exact absurd (Nat.cast_lt.mp hlt_k) (by omega)
  · have hg_mem : ∀ i : Fin n, a (m + (2 * n - i.1)) ∈ H.image {a (m + n)} := fun i ↦ by
      rcases hgt (show m + i.1 < m + n by omega) with ⟨hne₁, hfA⟩
      rcases hgt (show m + n < m + (2 * n - i.1) by omega) with ⟨hne₂, hfA'⟩
      have hAi : f (A i) = a (m + n) := by
        have hP : A i = ⟨pairSet (a (m + n)) (a (m + i.1)), pairSet_mem_pairFamily hne₁⟩ :=
          Subtype.ext (pairSet_comm _ _)
        rw [hP, hfA]
      have hA'i : f (A' i) = a (m + (2 * n - i.1)) := by
        have hP : A' i =
            ⟨pairSet (a (m + (2 * n - i.1))) (a (m + n)), pairSet_mem_pairFamily hne₂⟩ :=
          Subtype.ext (pairSet_comm _ _)
        rw [hP, hfA']
      refine ⟨a (m + n), mem_singleton _, ?_⟩
      rw [← hAi, ← hA'i]
      exact hAA'_H i
    have hg_inj : Function.Injective (fun i : Fin n ↦ a (m + (2 * n - i.1))) := fun i j hij ↦ by
      have heq : 2 * n - i.1 = 2 * n - j.1 := Nat.add_left_cancel (ha.injective hij)
      exact Fin.ext (by omega)
    have hle : (n : ℕ∞) ≤ (H.image {a (m + n)}).encard :=
      (le_encard_iff_exists_fin_injective _ n).mpr
        ⟨fun i ↦ a (m + (2 * n - i.1)), hg_mem, hg_inj⟩
    have hlt_k : (n : ℕ∞) < k := hle.trans_lt (hk (a (m + n))).1
    exact absurd (Nat.cast_lt.mp hlt_k) (by omega)

end UniversalFinitaryNoTwoSelector

section Witnesses

/-- On `ℕ`, the universal finitary coarse structure is strictly finer than the universal locally
finite coarse structure, separated by `{(n, m) : ℕ × ℕ | n ≤ m ∧ m ≤ 2 * n}`. -/
theorem universalFinitary_lt_universalLocallyFinite_nat :
    universalFinitary ℕ < universalLocallyFinite ℕ := by
  refine lt_of_le_not_ge (universalFinitary_le_universalLocallyFinite ℕ) fun hle ↦ ?_
  let E : SetRel ℕ ℕ := {p : ℕ × ℕ | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1}
  have hE_lf : IsLocallyFiniteEntourage E := fun x ↦ by
    refine ⟨(finite_Icc x (2 * x)).subset ?_, (finite_Iic x).subset ?_⟩
    · rintro y ⟨w, hw, hwy⟩
      rw [mem_singleton_iff.mp hw] at hwy
      exact hwy
    · rintro y ⟨w, hw, hwy⟩
      rw [mem_singleton_iff.mp hw] at hwy
      exact hwy.1
  have hE_fin : IsFinitaryEntourage E := hle hE_lf
  rcases hE_fin with ⟨k, hk⟩
  have hle_encard : ((k + 1 : ℕ) : ℕ∞) ≤ (E.image {k}).encard := by
    refine (le_encard_iff_exists_fin_injective _ (k + 1)).mpr ⟨fun i ↦ k + i.1, fun i ↦ ?_, ?_⟩
    · dsimp only
      exact ⟨k, mem_singleton k, ⟨Nat.le_add_right k i.1, by omega⟩⟩
    · exact fun i j hij ↦ Fin.ext (Nat.add_left_cancel hij)
  exact absurd (Nat.cast_lt.mp (hle_encard.trans_lt (hk k).1)) (by omega)

/-- `(ℕ, universalFinitary ℕ)` does not admit a bornologous selector. -/
theorem not_admitsBornologousSelector_universalFinitary_nat :
    ¬ @AdmitsBornologousSelector ℕ (universalFinitary ℕ) := fun h ↦
  thm7_not_admitsTwoSelector_universalFinitary_nat
    (@AdmitsBornologousSelector.admitsTwoSelector ℕ (universalFinitary ℕ) h)

/-- `(ℕ, universalFinitary ℕ)` does not admit a global selector. -/
theorem not_admitsGlobalSelector_universalFinitary_nat :
    ¬ @AdmitsGlobalSelector ℕ (universalFinitary ℕ) := fun h ↦
  thm7_not_admitsTwoSelector_universalFinitary_nat
    (@AdmitsGlobalSelector.admitsTwoSelector ℕ (universalFinitary ℕ) h)

/-- No linear order on `ℕ` is compatible with `universalFinitary ℕ`. -/
theorem not_isCompatibleOrder_universalFinitary_nat (lo : LinearOrder ℕ) :
    ¬ @IsCompatibleOrder ℕ (universalFinitary ℕ) lo := fun h ↦
  thm7_not_admitsTwoSelector_universalFinitary_nat
    (@IsCompatibleOrder.admitsTwoSelector ℕ (universalFinitary ℕ) lo h)

/-- `(ℕ, universalFinitary ℕ)` and `(ℕ, universalLocallyFinite ℕ)` are not coarsely
equivalent. -/
theorem not_isCoarselyEquivalent_universalFinitary_universalLocallyFinite_nat :
    ¬ @IsCoarselyEquivalent ℕ ℕ (universalFinitary ℕ) (universalLocallyFinite ℕ) := fun heq ↦
  thm7_not_admitsTwoSelector_universalFinitary_nat <|
    (@IsCoarselyEquivalent.admitsTwoSelector_iff ℕ ℕ (universalFinitary ℕ)
      (universalLocallyFinite ℕ) heq).mpr
      (@AdmitsGlobalSelector.admitsTwoSelector ℕ (universalLocallyFinite ℕ)
        thm6_admitsGlobalSelector_universalLocallyFinite_nat)

end Witnesses

end Papers.arxiv_2102_02053
