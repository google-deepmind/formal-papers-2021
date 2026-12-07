module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Bordg, Lawrence Paulson, Wenda Li,
   "Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types",
   arXiv:2104.09366, https://arxiv.org/abs/2104.09366, DOI:
   https://doi.org/10.1080/10586458.2022.2062073. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2104_09366.CarrierAlgebra
public import Papers.arxiv_2104_09366.Topology

/-!
# The Zariski Topology on the Prime Spectrum of a Carrier-Set Commutative Ring

This module formalizes the prime spectrum `specCarrier`, the Zariski closed subsets
`closedSubsets`, and the Zariski topology `isZariskiOpen` on an explicit-carrier commutative ring
`(R, add, mul, zero, one)` from Section 3 (*The Zariski Topology*) of Anthony Bordg, Lawrence
Paulson, and Wenda Li, *Simple Type Theory is not too Simple: Grothendieck's Schemes without
Dependent Types* (`arXiv:2104.09366v3`).

In addition to the ideal-vanishing identities for `{zero}`, `R`, binary ideal products
`idealGenByProd`, and indexed ideal sums `idealSum` (yielding the single-complement
characterization `isZariskiOpen_iff_exists_ideal`), we develop principal ideals `principalIdeal`,
distinguished basic open sets `basicOpenCarrier`, the open-neighborhood basis theorem for basic
opens, and the canonical bundled Mathlib homeomorphism `specHomeomorphPrimeSpectrum` between
`↥(specCarrier R add mul zero one)` and `PrimeSpectrum ↥R`.

## Main declarations

- `specCarrier`: carrier set of all prime ideals `IsPrimeIdeal R I add mul zero one`, with
  `specCarrier_def` and `mem_specCarrier_iff`.
- `closedSubsets`: Zariski closed locus `𝒱 𝔞` of prime ideals containing `𝔞`, together with
  `closedSubsets_singleton_zero`, `closedSubsets_self`, `closedSubsets_union_eq_idealGenByProd`,
  and `closedSubsets_iInter_eq_idealSum`.
- `isZariskiOpen`, `zariski_isTopSpace`, `isZariskiOpen_iff_exists_ideal`: Zariski open sets on
  `specCarrier` defined via `GeneratedTopology` and characterized as complements of `closedSubsets`
  of ideals.
- `principalIdeal`, `isIdeal_principalIdeal`, `basicOpenCarrier`, `isZariskiOpen_basicOpenCarrier`,
  `basicOpenCarrier_one`, `basicOpenCarrier_zero`, `basicOpenCarrier_mul`,
  `exists_basicOpenCarrier_subset_of_isZariskiOpen`: principal ideals and distinguished basic open
  subsets `D(f)` forming a topological basis of `specCarrier`.
- `specHomeomorphPrimeSpectrum`: canonical bundled `Homeomorph` between `↥(specCarrier ...)` with
  its Zariski `TopologicalSpace` and Mathlib's `PrimeSpectrum ↥R` with
  `PrimeSpectrum.zariskiTopology`, compatible with `basicOpenCarrier` and
  `PrimeSpectrum.basicOpen`.

## Source correspondence

- `article.tex`, `\label{zariskitop}`:
  - `Spec` abbreviation (lines 371–372): `specCarrier`.
  - `definition closed_subsets` (`𝒱 𝔞`, lines 366–369): `closedSubsets`.
  - `lemma closed_subsets_zero` (line 374): `closedSubsets_singleton_zero`.
  - `lemma closed_subsets_R` (line 378): `closedSubsets_self`.
  - `definition is_zariski_open` (lines 384–388): `isZariskiOpen`.
  - `lemma zariski_is_topological_space` (lines 391–393): `zariski_isTopSpace`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u v

/-! ### Prime spectrum carrier and Zariski closed loci -/

/-- The carrier set of all prime ideals of an explicit-carrier commutative ring
`(R, add, mul, zero, one)`. -/
def specCarrier {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) :
    Set (Set α) :=
  {I : Set α | IsPrimeIdeal R I add mul zero one}

/-- Definitional unfolding of `specCarrier`. -/
theorem specCarrier_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) :
    specCarrier R add mul zero one =
      {I : Set α | IsPrimeIdeal R I add mul zero one} :=
  rfl

/-- Membership characterization for `specCarrier`. -/
@[simp, grind =]
theorem mem_specCarrier_iff {α : Type u} {R : Set α} {add mul : α → α → α}
    {zero one : α} {I : Set α} :
    I ∈ specCarrier R add mul zero one ↔ IsPrimeIdeal R I add mul zero one :=
  Iff.rfl

/-- The Zariski closed subset associated to a subset `𝔞 : Set α`, consisting of all prime ideals
of `(R, add, mul, zero, one)` that contain `𝔞`. -/
def closedSubsets {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (𝔞 : Set α) : Set (Set α) :=
  {I : Set α | IsPrimeIdeal R I add mul zero one ∧ 𝔞 ⊆ I}

/-- Definitional unfolding of `closedSubsets`. -/
theorem closedSubsets_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (𝔞 : Set α) :
    closedSubsets R add mul zero one 𝔞 =
      {I : Set α | IsPrimeIdeal R I add mul zero one ∧ 𝔞 ⊆ I} :=
  rfl

/-- Membership characterization for `closedSubsets`. -/
@[simp, grind =]
theorem mem_closedSubsets_iff {α : Type u} {R : Set α} {add mul : α → α → α}
    {zero one : α} {𝔞 I : Set α} :
    I ∈ closedSubsets R add mul zero one 𝔞 ↔
      IsPrimeIdeal R I add mul zero one ∧ 𝔞 ⊆ I :=
  Iff.rfl

section ClosedSubsetsAPI

variable {α : Type u} {R 𝔞 𝔟 : Set α} {add mul : α → α → α} {zero one : α}

/-- Every Zariski closed locus `closedSubsets R add mul zero one 𝔞` is contained in
`specCarrier R add mul zero one`. -/
theorem closedSubsets_subset_specCarrier (R : Set α) (add mul : α → α → α)
    (zero one : α) (𝔞 : Set α) :
    closedSubsets R add mul zero one 𝔞 ⊆ specCarrier R add mul zero one :=
  fun _ h ↦ h.1

/-- Antitonicity of `closedSubsets`: if `𝔞 ⊆ 𝔟`, then every prime ideal containing `𝔟` also
contains `𝔞`. -/
theorem closedSubsets_anti_mono (h : 𝔞 ⊆ 𝔟) :
    closedSubsets R add mul zero one 𝔟 ⊆ closedSubsets R add mul zero one 𝔞 :=
  fun _ ⟨hI, h𝔟⟩ ↦ ⟨hI, h.trans h𝔟⟩

/-- The Zariski closed locus of the empty set is the entire prime spectrum `specCarrier`. -/
@[simp]
theorem closedSubsets_empty (R : Set α) (add mul : α → α → α) (zero one : α) :
    closedSubsets R add mul zero one ∅ = specCarrier R add mul zero one := by
  ext I
  simp

/-- The Zariski closed locus of `{zero}` is the entire prime spectrum `specCarrier`, since every
prime ideal contains `zero`. -/
@[simp]
theorem closedSubsets_singleton_zero (R : Set α) (add mul : α → α → α) (zero one : α) :
    closedSubsets R add mul zero one {zero} = specCarrier R add mul zero one := by
  ext I
  simp only [mem_closedSubsets_iff, mem_specCarrier_iff, Set.singleton_subset_iff,
    and_iff_left_iff_imp]
  intro hI
  rw [isPrimeIdeal_def, isIdeal_def, isAddSubgroup_def] at hI
  exact hI.2.1.2.1.2.2.1

/-- The Zariski closed locus of the full ring carrier `R` is empty, since every prime ideal is a
proper subset of `R`. -/
@[simp]
theorem closedSubsets_self (R : Set α) (add mul : α → α → α) (zero one : α) :
    closedSubsets R add mul zero one R = ∅ := by
  ext I
  simp only [mem_closedSubsets_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hI hRI
  rw [isPrimeIdeal_def, isIdeal_def, isAddSubgroup_def] at hI
  exact hI.2.2.1 (Set.Subset.antisymm hI.2.1.2.1.2.1 hRI)

/-- Binary union of Zariski closed loci of two ideals equals the closed locus of their product
ideal `idealGenByProd`. -/
theorem closedSubsets_union_eq_idealGenByProd
    (h𝔞 : IsIdeal 𝔞 R add mul zero one) (h𝔟 : IsIdeal 𝔟 R add mul zero one) :
    closedSubsets R add mul zero one 𝔞 ∪ closedSubsets R add mul zero one 𝔟 =
      closedSubsets R add mul zero one (idealGenByProd R add mul zero 𝔞 𝔟) := by
  have h𝔞R : 𝔞 ⊆ R := by
    rw [isIdeal_def, isAddSubgroup_def] at h𝔞
    exact h𝔞.2.1.2.1
  have h𝔟R : 𝔟 ⊆ R := by
    rw [isIdeal_def, isAddSubgroup_def] at h𝔟
    exact h𝔟.2.1.2.1
  ext I
  simp only [Set.mem_union, mem_closedSubsets_iff]
  constructor
  · rintro (⟨hI, h𝔞I⟩ | ⟨hI, h𝔟I⟩)
    · refine ⟨hI, fun x hx ↦ ?_⟩
      have hI_ideal := hI
      rw [isPrimeIdeal_def, isIdeal_def] at hI_ideal
      refine hx.2 I hI_ideal.2.1.2.1 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hI_ideal.2.1.2.2.2 (h𝔟R hb) (h𝔞I ha)
    · refine ⟨hI, fun x hx ↦ ?_⟩
      have hI_ideal := hI
      rw [isPrimeIdeal_def, isIdeal_def] at hI_ideal
      refine hx.2 I hI_ideal.2.1.2.1 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hI_ideal.2.1.2.2.1 (h𝔞R ha) (h𝔟I hb)
  · rintro ⟨hI, hprod⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hnot𝔞, hnot𝔟⟩ := hnot
    obtain ⟨a, ha𝔞, haI⟩ := Set.not_subset.mp (hnot𝔞 hI)
    obtain ⟨b, hb𝔟, hbI⟩ := Set.not_subset.mp (hnot𝔟 hI)
    have hI_prime := hI
    rw [isPrimeIdeal_def, isCommRing_def, isRing_def, isMonoid_def] at hI_prime
    have habR : mul a b ∈ R := hI_prime.1.1.2.1.2.1 (h𝔞R ha𝔞) (h𝔟R hb𝔟)
    have hab_gen : mul a b ∈ idealGenByProd R add mul zero 𝔞 𝔟 :=
      ⟨habR, fun _ _ hsub ↦ hsub ⟨a, ha𝔞, b, hb𝔟, rfl⟩⟩
    exact (hI_prime.2.2.2 (h𝔞R ha𝔞) (h𝔟R hb𝔟) (hprod hab_gen)).elim haI hbI

/-- Arbitrary indexed intersection of Zariski closed loci inside `specCarrier` equals the closed
locus of the indexed ideal sum `idealSum`. -/
theorem closedSubsets_iInter_eq_idealSum {ι : Type v} {s : Set ι} {𝔞 : ι → Set α}
    (h𝔞 : ∀ i ∈ s, IsIdeal (𝔞 i) R add mul zero one) :
    specCarrier R add mul zero one ∩ (⋂ i ∈ s, closedSubsets R add mul zero one (𝔞 i)) =
      closedSubsets R add mul zero one (idealSum R add zero s 𝔞) := by
  ext I
  simp only [Set.mem_inter_iff, mem_specCarrier_iff, Set.mem_iInter, mem_closedSubsets_iff]
  constructor
  · rintro ⟨hI, hsub⟩
    refine ⟨hI, fun x hx ↦ ?_⟩
    have hI_ideal := hI
    rw [isPrimeIdeal_def, isIdeal_def] at hI_ideal
    exact hx.2 I hI_ideal.2.1.2.1 (Set.iUnion₂_subset fun i hi ↦ (hsub i hi).2)
  · rintro ⟨hI, hsum⟩
    refine ⟨hI, fun i hi ↦ ⟨hI, fun x hxi ↦ hsum ?_⟩⟩
    have hi_ideal := h𝔞 i hi
    rw [isIdeal_def, isAddSubgroup_def] at hi_ideal
    exact ⟨hi_ideal.2.1.2.1 hxi, fun _ _ hGH ↦ hGH (Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩)⟩

end ClosedSubsetsAPI

/-! ### The Zariski topology on `specCarrier` -/

/-- A subset `U : Set (Set α)` is Zariski open in `specCarrier R add mul zero one` when it belongs
to the `GeneratedTopology` generated by complements of `closedSubsets` of ideals of `R`. -/
def isZariskiOpen {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (U : Set (Set α)) : Prop :=
  GeneratedTopology (specCarrier R add mul zero one)
    {U : Set (Set α) | ∃ 𝔞 : Set α,
      IsIdeal 𝔞 R add mul zero one ∧
        U = specCarrier R add mul zero one \ closedSubsets R add mul zero one 𝔞} U

/-- Definitional unfolding of `isZariskiOpen`. -/
theorem isZariskiOpen_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (U : Set (Set α)) :
    isZariskiOpen R add mul zero one U =
      GeneratedTopology (specCarrier R add mul zero one)
        {U : Set (Set α) | ∃ 𝔞 : Set α,
          IsIdeal 𝔞 R add mul zero one ∧
            U = specCarrier R add mul zero one \ closedSubsets R add mul zero one 𝔞} U :=
  rfl

/-- The prime spectrum `specCarrier R add mul zero one` equipped with `isZariskiOpen` forms an
explicit-carrier topological space `IsTopSpace`. -/
theorem zariski_isTopSpace {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α) :
    IsTopSpace (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one) :=
  generatedTopology_isTopSpace _ _

/-- Over a carrier-set commutative ring `(R, add, mul, zero, one)`, a subset `U` is Zariski open
iff it is the complement in `specCarrier` of `closedSubsets` for a single ideal `𝔞` of `R`. -/
theorem isZariskiOpen_iff_exists_ideal {α : Type u}
    {R : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) {U : Set (Set α)} :
    isZariskiOpen R add mul zero one U ↔
      ∃ 𝔞 : Set α, IsIdeal 𝔞 R add mul zero one ∧
        U = specCarrier R add mul zero one \ closedSubsets R add mul zero one 𝔞 := by
  have hRing : IsRing R add mul zero one := by
    rw [isCommRing_def] at hR
    exact hR.1
  constructor
  · intro hU
    induction hU with
    | univ =>
      refine ⟨R, ideal_self hRing, ?_⟩
      rw [closedSubsets_self, Set.sdiff_empty]
    | inter _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨𝔞, h𝔞, rfl⟩
      rcases ih₂ with ⟨𝔟, h𝔟, rfl⟩
      refine ⟨idealGenByProd R add mul zero 𝔞 𝔟, ideal_idealGenByProd h𝔞 h𝔟, ?_⟩
      rw [← closedSubsets_union_eq_idealGenByProd h𝔞 h𝔟]
      ext I
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
      tauto
    | @sUnion K _ ih =>
      classical
      let 𝔞 : Set (Set α) → Set α := fun W ↦
        if hW : W ∈ K then (ih W hW).choose else {zero}
      have h𝔞_spec : ∀ {W : Set (Set α)} (hW : W ∈ K),
          IsIdeal (𝔞 W) R add mul zero one ∧
            W = specCarrier R add mul zero one \
              closedSubsets R add mul zero one (𝔞 W) := by
        intro W hW
        have heq : 𝔞 W = (ih W hW).choose := dite_eq_left_of_eq_true (eq_true hW)
        rw [heq]
        exact (ih W hW).choose_spec
      refine ⟨idealSum R add zero K 𝔞, ideal_idealSum hRing (fun W hW ↦ (h𝔞_spec hW).1), ?_⟩
      rw [← closedSubsets_iInter_eq_idealSum (fun W hW ↦ (h𝔞_spec hW).1)]
      ext I
      simp only [Set.mem_sUnion, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨W, hW, hIW⟩
        rw [(h𝔞_spec hW).2] at hIW
        exact ⟨hIW.1, fun h ↦ hIW.2 (h.2 W hW)⟩
      · rintro ⟨hIspec, hnot⟩
        push Not at hnot
        obtain ⟨W, hW, hIW⟩ := hnot hIspec
        refine ⟨W, hW, ?_⟩
        rw [(h𝔞_spec hW).2]
        exact ⟨hIspec, hIW⟩
    | basis hb _ => exact hb
  · rintro ⟨𝔞, h𝔞, rfl⟩
    exact GeneratedTopology.basis ⟨𝔞, h𝔞, rfl⟩ Set.sdiff_subset

/-! ### Principal ideals and distinguished basic open sets `D(f)` -/

/-- The principal ideal `{r * f | r ∈ R}` generated by `f : α` in `(R, mul)`. -/
def principalIdeal {α : Type u} (R : Set α) (mul : α → α → α) (f : α) : Set α :=
  {x : α | ∃ r ∈ R, x = mul r f}

/-- Definitional unfolding of `principalIdeal`. -/
theorem principalIdeal_def {α : Type u} (R : Set α) (mul : α → α → α) (f : α) :
    principalIdeal R mul f = {x : α | ∃ r ∈ R, x = mul r f} :=
  rfl

/-- Membership characterization for `principalIdeal`. -/
@[simp, grind =]
theorem mem_principalIdeal_iff {α : Type u} {R : Set α} {mul : α → α → α} {f x : α} :
    x ∈ principalIdeal R mul f ↔ ∃ r ∈ R, x = mul r f :=
  Iff.rfl

/-- For `f ∈ R` in a carrier-set ring `(R, add, mul, zero, one)`, the generator `f` belongs to
`principalIdeal R mul f`. -/
theorem self_mem_principalIdeal {α : Type u} {R : Set α} {add mul : α → α → α} {zero one f : α}
    (hR : IsRing R add mul zero one) (hf : f ∈ R) :
    f ∈ principalIdeal R mul f := by
  rw [isRing_def, isMonoid_def] at hR
  exact ⟨one, hR.2.1.1, (hR.2.1.2.2.2.1 hf).symm⟩

/-- For `f ∈ R` in a carrier-set commutative ring, `principalIdeal R mul f` is a two-sided
carrier-set ideal `IsIdeal`. -/
theorem isIdeal_principalIdeal {α : Type u} {R : Set α} {add mul : α → α → α} {zero one f : α}
    (hR : IsCommRing R add mul zero one) (hf : f ∈ R) :
    IsIdeal (principalIdeal R mul f) R add mul zero one := by
  have hComm := hR
  rw [isCommRing_def] at hComm
  obtain ⟨hRing, hmul_comm⟩ := hComm
  have hRing' := hRing
  rw [isRing_def, isAddAbGroup_def, isMonoid_def] at hRing'
  rw [isIdeal_def, isAddSubgroup_def]
  have hleft : ∀ ⦃a b : α⦄, a ∈ R → b ∈ principalIdeal R mul f →
      mul a b ∈ principalIdeal R mul f := by
    rintro a _ ha ⟨r, hr, rfl⟩
    exact ⟨mul a r, hRing'.2.1.2.1 ha hr, (hRing'.2.1.2.2.1 ha hr hf).symm⟩
  refine ⟨hRing, ⟨hRing'.1, ?_, ⟨zero, hRing'.1.1, (hRing.zero_mul hf).symm⟩, ?_, ?_⟩,
    hleft, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hRing'.2.1.2.1 hr hf
  · rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
    exact ⟨add r₁ r₂, hRing'.1.2.1 hr₁ hr₂, (hRing'.2.2.2 hr₁ hr₂ hf).symm⟩
  · rintro _ b ⟨r, hr, rfl⟩ hb hab
    have hrf : mul r f ∈ R := hRing'.2.1.2.1 hr hf
    have hb_eq : b = negOn R add zero (mul r f) :=
      hRing.1.eq_negOn_of_add_eq_zero hrf hb hab
    rw [hb_eq, ← hRing.negOn_mul hr hf]
    exact ⟨negOn R add zero r, hRing.negOn_mem_of_mem hr, rfl⟩
  · rintro a b ha hb
    have hbR : b ∈ R := by
      rcases hb with ⟨r, hr, rfl⟩
      exact hRing'.2.1.2.1 hr hf
    rw [hmul_comm hbR ha]
    exact hleft ha hb

/-- The distinguished basic open subset `D(f)` of `specCarrier R add mul zero one`, consisting of
all prime ideals `𝔭` of `R` with `f ∉ 𝔭`. -/
def basicOpenCarrier {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (f : α) : Set (Set α) :=
  {𝔭 : Set α | IsPrimeIdeal R 𝔭 add mul zero one ∧ f ∉ 𝔭}

/-- Definitional unfolding of `basicOpenCarrier`. -/
theorem basicOpenCarrier_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (f : α) :
    basicOpenCarrier R add mul zero one f =
      {𝔭 : Set α | IsPrimeIdeal R 𝔭 add mul zero one ∧ f ∉ 𝔭} :=
  rfl

/-- Membership characterization for `basicOpenCarrier`. -/
@[simp, grind =]
theorem mem_basicOpenCarrier_iff {α : Type u} {R : Set α} {add mul : α → α → α}
    {zero one f : α} {𝔭 : Set α} :
    𝔭 ∈ basicOpenCarrier R add mul zero one f ↔
      IsPrimeIdeal R 𝔭 add mul zero one ∧ f ∉ 𝔭 :=
  Iff.rfl

section BasicOpenCarrierAPI

variable {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}

/-- Every basic open set `basicOpenCarrier R add mul zero one f` is contained in
`specCarrier R add mul zero one`. -/
theorem basicOpenCarrier_subset_specCarrier (R : Set α) (add mul : α → α → α)
    (zero one f : α) :
    basicOpenCarrier R add mul zero one f ⊆ specCarrier R add mul zero one :=
  fun _ h ↦ h.1

/-- `basicOpenCarrier R add mul zero one f` is the complement in `specCarrier` of the closed
locus of `{f}`. -/
theorem basicOpenCarrier_eq_diff_closedSubsets_singleton (R : Set α) (add mul : α → α → α)
    (zero one f : α) :
    basicOpenCarrier R add mul zero one f =
      specCarrier R add mul zero one \ closedSubsets R add mul zero one {f} := by
  ext 𝔭
  simp only [mem_basicOpenCarrier_iff, Set.mem_sdiff, mem_specCarrier_iff,
    mem_closedSubsets_iff, Set.singleton_subset_iff]
  tauto

/-- For `f ∈ R`, `basicOpenCarrier R add mul zero one f` equals the complement in `specCarrier`
of the closed locus of `principalIdeal R mul f`. -/
theorem basicOpenCarrier_eq_diff_closedSubsets {f : α} (hf : f ∈ R) :
    basicOpenCarrier R add mul zero one f =
      specCarrier R add mul zero one \
        closedSubsets R add mul zero one (principalIdeal R mul f) := by
  ext 𝔭
  simp only [mem_basicOpenCarrier_iff, Set.mem_sdiff, mem_specCarrier_iff, mem_closedSubsets_iff]
  constructor
  · rintro ⟨h𝔭, hf𝔭⟩
    refine ⟨h𝔭, fun hsub ↦ hf𝔭 ?_⟩
    have hRing : IsRing R add mul zero one := by
      rw [isPrimeIdeal_def, isCommRing_def] at h𝔭
      exact h𝔭.1.1
    exact hsub.2 (self_mem_principalIdeal hRing hf)
  · rintro ⟨h𝔭, hnot⟩
    refine ⟨h𝔭, fun hf𝔭 ↦ hnot ⟨h𝔭, ?_⟩⟩
    rintro _ ⟨r, hr, rfl⟩
    rw [isPrimeIdeal_def, isIdeal_def] at h𝔭
    exact h𝔭.2.1.2.2.1 hr hf𝔭

/-- For `f ∈ R` in a carrier-set commutative ring, `basicOpenCarrier R add mul zero one f` is
Zariski open. -/
theorem isZariskiOpen_basicOpenCarrier (hR : IsCommRing R add mul zero one) {f : α} (hf : f ∈ R) :
    isZariskiOpen R add mul zero one (basicOpenCarrier R add mul zero one f) := by
  rw [basicOpenCarrier_eq_diff_closedSubsets hf]
  exact GeneratedTopology.basis ⟨principalIdeal R mul f, isIdeal_principalIdeal hR hf, rfl⟩
    Set.sdiff_subset

/-- The basic open set `D(one)` is the entire prime spectrum `specCarrier`. -/
@[simp]
theorem basicOpenCarrier_one (R : Set α) (add mul : α → α → α) (zero one : α) :
    basicOpenCarrier R add mul zero one one = specCarrier R add mul zero one := by
  ext 𝔭
  simp only [mem_basicOpenCarrier_iff, mem_specCarrier_iff, and_iff_left_iff_imp]
  exact fun h𝔭 ↦ h𝔭.one_notMem

/-- The basic open set `D(zero)` is empty. -/
@[simp]
theorem basicOpenCarrier_zero (R : Set α) (add mul : α → α → α) (zero one : α) :
    basicOpenCarrier R add mul zero one zero = ∅ := by
  ext 𝔭
  simp only [mem_basicOpenCarrier_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro h𝔭
  rw [isPrimeIdeal_def, isIdeal_def, isAddSubgroup_def] at h𝔭
  exact h𝔭.2.1.2.1.2.2.1

/-- For `f, g ∈ R`, the basic open set `D(mul f g)` equals the intersection `D(f) ∩ D(g)`. -/
theorem basicOpenCarrier_mul {f g : α} (hf : f ∈ R) (hg : g ∈ R) :
    basicOpenCarrier R add mul zero one (mul f g) =
      basicOpenCarrier R add mul zero one f ∩ basicOpenCarrier R add mul zero one g := by
  ext 𝔭
  simp only [mem_basicOpenCarrier_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨h𝔭, hfg⟩
    have h𝔭' := h𝔭
    rw [isPrimeIdeal_def, isIdeal_def] at h𝔭'
    exact ⟨⟨h𝔭, fun hf𝔭 ↦ hfg (h𝔭'.2.1.2.2.2 hg hf𝔭)⟩,
      ⟨h𝔭, fun hg𝔭 ↦ hfg (h𝔭'.2.1.2.2.1 hf hg𝔭)⟩⟩
  · rintro ⟨⟨h𝔭, hf𝔭⟩, ⟨_, hg𝔭⟩⟩
    have h𝔭' := h𝔭
    rw [isPrimeIdeal_def] at h𝔭'
    exact ⟨h𝔭, fun hfg ↦ (h𝔭'.2.2.2 hf hg hfg).elim hf𝔭 hg𝔭⟩

/-- Basic open sets form a neighborhood basis for the Zariski topology: for every Zariski open set
`U` and every point `𝔭 ∈ U`, there exists `f ∈ R` with `f ∉ 𝔭` and `D(f) ⊆ U`. -/
theorem exists_basicOpenCarrier_subset_of_isZariskiOpen
    (hR : IsCommRing R add mul zero one) {U : Set (Set α)}
    (hU : isZariskiOpen R add mul zero one U) {𝔭 : Set α} (h𝔭 : 𝔭 ∈ U) :
    ∃ f ∈ R, f ∉ 𝔭 ∧ basicOpenCarrier R add mul zero one f ⊆ U := by
  obtain ⟨𝔞, h𝔞, rfl⟩ := (isZariskiOpen_iff_exists_ideal hR).mp hU
  rcases h𝔭 with ⟨h𝔭_pr, h𝔭_not⟩
  have hnot_sub : ¬ 𝔞 ⊆ 𝔭 := fun hsub ↦ h𝔭_not ⟨h𝔭_pr, hsub⟩
  obtain ⟨f, hf𝔞, hf𝔭⟩ := Set.not_subset.mp hnot_sub
  have hfR : f ∈ R := by
    rw [isIdeal_def, isAddSubgroup_def] at h𝔞
    exact h𝔞.2.1.2.1 hf𝔞
  refine ⟨f, hfR, hf𝔭, fun 𝔮 h𝔮 ↦ ?_⟩
  rw [mem_basicOpenCarrier_iff] at h𝔮
  exact ⟨h𝔮.1, fun h𝔮_cl ↦ h𝔮.2 (h𝔮_cl.2 hf𝔞)⟩

/-- Characterization of Zariski open subsets via basic open neighborhoods: `U` is Zariski open iff
`U ⊆ specCarrier` and every point `𝔭 ∈ U` admits a basic open neighborhood `D(f) ⊆ U`. -/
theorem isZariskiOpen_iff_forall_exists_basicOpenCarrier
    (hR : IsCommRing R add mul zero one) {U : Set (Set α)} :
    isZariskiOpen R add mul zero one U ↔
      U ⊆ specCarrier R add mul zero one ∧
        ∀ 𝔭 ∈ U, ∃ f ∈ R, f ∉ 𝔭 ∧ basicOpenCarrier R add mul zero one f ⊆ U := by
  constructor
  · intro hU
    exact ⟨(zariski_isTopSpace R add mul zero one).subset_carrier hU,
      fun _ h𝔭 ↦ exists_basicOpenCarrier_subset_of_isZariskiOpen hR hU h𝔭⟩
  · rintro ⟨hU_spec, hbasis⟩
    classical
    let fSel : Set α → α := fun 𝔭 ↦ if h𝔭 : 𝔭 ∈ U then (hbasis 𝔭 h𝔭).choose else zero
    have hfSel_spec : ∀ {𝔭 : Set α} (h𝔭 : 𝔭 ∈ U),
        fSel 𝔭 ∈ R ∧ fSel 𝔭 ∉ 𝔭 ∧ basicOpenCarrier R add mul zero one (fSel 𝔭) ⊆ U := by
      intro 𝔭 h𝔭
      have heq : fSel 𝔭 = (hbasis 𝔭 h𝔭).choose := dite_eq_left_of_eq_true (eq_true h𝔭)
      rw [heq]
      exact (hbasis 𝔭 h𝔭).choose_spec
    have heq : U = ⋃ 𝔭 ∈ U, basicOpenCarrier R add mul zero one (fSel 𝔭) := by
      ext 𝔮
      simp only [Set.mem_iUnion]
      constructor
      · intro h𝔮
        exact ⟨𝔮, h𝔮, hU_spec h𝔮, (hfSel_spec h𝔮).2.1⟩
      · rintro ⟨𝔭, h𝔭, h𝔮_mem⟩
        exact (hfSel_spec h𝔭).2.2 h𝔮_mem
    rw [heq]
    exact (zariski_isTopSpace R add mul zero one).isOpen_biUnion fun 𝔭 h𝔭 ↦
      isZariskiOpen_basicOpenCarrier hR (hfSel_spec h𝔭).1

end BasicOpenCarrierAPI

/-! ### Canonical Mathlib `PrimeSpectrum` homeomorphism bridge -/

section PrimeSpectrumBridge

variable {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}

private lemma primeSpectrum_ext_aux {A : Type u} [CommSemiring A] {P Q : PrimeSpectrum A}
    (h : P.asIdeal = Q.asIdeal) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private lemma primeSpectrum_isOpen_iff_exists_ideal {A : Type u} [CommSemiring A]
    (W : Set (PrimeSpectrum A)) :
    IsOpen W ↔ ∃ J : Ideal A, W = (PrimeSpectrum.zeroLocus (J : Set A))ᶜ := by
  rw [← isClosed_compl_iff, PrimeSpectrum.isClosed_iff_zeroLocus_ideal]
  exact ⟨fun ⟨J, hJ⟩ ↦ ⟨J, by rw [← hJ, compl_compl]⟩,
    fun ⟨J, hJ⟩ ↦ ⟨J, by rw [hJ, compl_compl]⟩⟩

private lemma primeSpectrum_mem_compl_zeroLocus {A : Type u} [CommSemiring A]
    (J : Ideal A) (P : PrimeSpectrum A) :
    P ∈ (PrimeSpectrum.zeroLocus (J : Set A))ᶜ ↔ ¬ (J : Set A) ⊆ (P.asIdeal : Set A) := by
  rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus]

private lemma primeSpectrum_mem_basicOpen_iff {A : Type u} [CommSemiring A]
    (f : A) (P : PrimeSpectrum A) :
    P ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ↔ f ∉ P.asIdeal :=
  PrimeSpectrum.mem_basicOpen f P

/-- Canonical bijection between `↥(specCarrier R add mul zero one)` and Mathlib's
`PrimeSpectrum ↥R`. -/
noncomputable def specEquivPrimeSpectrum (hR : IsCommRing R add mul zero one) :
    ↥(specCarrier R add mul zero one) ≃ @PrimeSpectrum ↥R hR.toCommRing.toCommSemiring where
  toFun 𝔭 :=
    let hp : @Ideal.IsPrime ↥R hR.toCommRing.toSemiring 𝔭.2.2.1.toIdeal :=
      ((isPrimeIdeal_iff_isPrime hR).mp 𝔭.2).2
    @PrimeSpectrum.mk ↥R hR.toCommRing.toCommSemiring 𝔭.2.2.1.toIdeal hp
  invFun P :=
    let I : Set α :=
      Subtype.val ''
        (@SetLike.coe (@Ideal ↥R hR.toCommRing.toSemiring) ↥R
          (@Submodule.setLike ↥R ↥R hR.toCommRing.toSemiring
            hR.toCommRing.toAddCommGroup.toAddCommMonoid
            (@Semiring.toModule ↥R hR.toCommRing.toSemiring))
          (@PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring P))
    let hI : IsIdeal I R add mul zero one :=
      isIdeal_coe_image hR (@PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring P)
    have htoIdeal : hI.toIdeal = @PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring P := by
      have extIdeal : ∀ {A : Type u} [CommSemiring A] (J₁ J₂ : Ideal A),
          (∀ x : A, x ∈ J₁ ↔ x ∈ J₂) → J₁ = J₂ := fun _ _ h ↦ SetLike.ext h
      exact @extIdeal ↥R hR.toCommRing.toCommSemiring hI.toIdeal
        (@PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring P)
        fun x ↦ Subtype.coe_injective.mem_set_image
    ⟨I, (isPrimeIdeal_iff_isPrime hR).mpr
      ⟨hI, htoIdeal ▸ @PrimeSpectrum.isPrime ↥R hR.toCommRing.toCommSemiring P⟩⟩
  left_inv 𝔭 := by
    apply Subtype.ext
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ha
      have haR : a ∈ R := by
        have h : IsPrimeIdeal R 𝔭.1 add mul zero one := 𝔭.2
        rw [isPrimeIdeal_def, isIdeal_def, isAddSubgroup_def] at h
        exact h.2.1.2.1.2.1 ha
      exact ⟨⟨a, haR⟩, ha, rfl⟩
  right_inv P := by
    refine @primeSpectrum_ext_aux ↥R hR.toCommRing.toCommSemiring _ P ?_
    have extIdeal : ∀ {A : Type u} [CommSemiring A] (J₁ J₂ : Ideal A),
        (∀ x : A, x ∈ J₁ ↔ x ∈ J₂) → J₁ = J₂ := fun _ _ h ↦ SetLike.ext h
    exact @extIdeal ↥R hR.toCommRing.toCommSemiring _ _
      fun _ ↦ Subtype.coe_injective.mem_set_image

/-- Under `specEquivPrimeSpectrum hR`, preimages of Zariski-open subsets of `PrimeSpectrum ↥R`
coincide with open subsets of `↥(specCarrier R add mul zero one)`. -/
theorem specEquivPrimeSpectrum_isOpen_preimage_iff (hR : IsCommRing R add mul zero one)
    (W : Set (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) :
    @IsOpen ↥(specCarrier R add mul zero one)
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (specEquivPrimeSpectrum hR ⁻¹' W) ↔
    @IsOpen (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
      (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring) W := by
  rw [(zariski_isTopSpace R add mul zero one).isOpen_toTopologicalSpace_iff,
    isZariskiOpen_iff_exists_ideal hR,
    @primeSpectrum_isOpen_iff_exists_ideal ↥R hR.toCommRing.toCommSemiring W]
  constructor
  · rintro ⟨𝔞, h𝔞, hW⟩
    refine ⟨h𝔞.toIdeal, ?_⟩
    ext P
    rw [@primeSpectrum_mem_compl_zeroLocus ↥R hR.toCommRing.toCommSemiring h𝔞.toIdeal P]
    have hmem : ((specEquivPrimeSpectrum hR).symm P : Set α) ∈
        Subtype.val '' (specEquivPrimeSpectrum hR ⁻¹' W) ↔ P ∈ W := by
      constructor
      · rintro ⟨𝔭, h𝔭W, h𝔭eq⟩
        have h𝔭_sub : 𝔭 = (specEquivPrimeSpectrum hR).symm P := Subtype.ext h𝔭eq
        simpa [h𝔭_sub] using h𝔭W
      · intro hPW
        refine ⟨(specEquivPrimeSpectrum hR).symm P, ?_, rfl⟩
        simpa using hPW
    rw [← hmem, hW, Set.mem_sdiff, mem_specCarrier_iff, mem_closedSubsets_iff]
    have hP_spec : IsPrimeIdeal R ((specEquivPrimeSpectrum hR).symm P : Set α)
        add mul zero one := ((specEquivPrimeSpectrum hR).symm P).2
    have hsub_iff : (∀ ⦃x : ↥R⦄, x.1 ∈ 𝔞 →
        x ∈ @PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring P) ↔
        𝔞 ⊆ ((specEquivPrimeSpectrum hR).symm P : Set α) := by
      constructor
      · intro h a ha
        have haR : a ∈ R := by
          rw [isIdeal_def, isAddSubgroup_def] at h𝔞
          exact h𝔞.2.1.2.1 ha
        exact ⟨⟨a, haR⟩, h ha, rfl⟩
      · intro h x hx
        exact Subtype.coe_injective.mem_set_image.mp (h hx)
    exact ⟨fun ⟨_, hnot⟩ hle ↦ hnot ⟨hP_spec, hsub_iff.mp hle⟩,
      fun hnot ↦ ⟨hP_spec, fun ⟨_, hsub⟩ ↦ hnot (hsub_iff.mpr hsub)⟩⟩
  · rintro ⟨J, rfl⟩
    let 𝔞 : Set α :=
      Subtype.val ''
        (@SetLike.coe (@Ideal ↥R hR.toCommRing.toSemiring) ↥R
          (@Submodule.setLike ↥R ↥R hR.toCommRing.toSemiring
            hR.toCommRing.toAddCommGroup.toAddCommMonoid
            (@Semiring.toModule ↥R hR.toCommRing.toSemiring)) J)
    refine ⟨𝔞, isIdeal_coe_image hR J, ?_⟩
    ext I
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, mem_specCarrier_iff,
      mem_closedSubsets_iff]
    constructor
    · rintro ⟨𝔭, h𝔭, rfl⟩
      rw [@primeSpectrum_mem_compl_zeroLocus ↥R hR.toCommRing.toCommSemiring J] at h𝔭
      refine ⟨𝔭.2, fun ⟨_, hsub⟩ ↦ h𝔭 fun x hx ↦ ?_⟩
      exact hsub ⟨x, hx, rfl⟩
    · rintro ⟨hI, hnot⟩
      refine ⟨⟨I, hI⟩, ?_, rfl⟩
      rw [@primeSpectrum_mem_compl_zeroLocus ↥R hR.toCommRing.toCommSemiring J]
      intro hsub
      apply hnot
      refine ⟨hI, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hsub hx

/-- Canonical bundled `Homeomorph` between `↥(specCarrier R add mul zero one)` equipped with its
Zariski `TopologicalSpace` and Mathlib's `PrimeSpectrum ↥R` equipped with
`PrimeSpectrum.zariskiTopology`. -/
noncomputable def specHomeomorphPrimeSpectrum (hR : IsCommRing R add mul zero one) :
    @Homeomorph ↥(specCarrier R add mul zero one)
      (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring) :=
  @Homeomorph.mk ↥(specCarrier R add mul zero one)
    (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
    (zariski_isTopSpace R add mul zero one).toTopologicalSpace
    (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring)
    (specEquivPrimeSpectrum hR)
    ((@continuous_def ↥(specCarrier R add mul zero one)
      (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring)
      (specEquivPrimeSpectrum hR)).mpr fun W hW ↦
        (specEquivPrimeSpectrum_isOpen_preimage_iff hR W).mpr hW)
    ((@continuous_def (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
      ↥(specCarrier R add mul zero one)
      (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring)
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (specEquivPrimeSpectrum hR).symm).mpr fun V hV ↦ by
        have himg : (specEquivPrimeSpectrum hR).symm ⁻¹' V =
            specEquivPrimeSpectrum hR '' V := by
          ext P
          exact ⟨fun h ↦ ⟨(specEquivPrimeSpectrum hR).symm P, h,
            (specEquivPrimeSpectrum hR).apply_symm_apply P⟩,
            by rintro ⟨𝔭, h𝔭, rfl⟩; simpa using h𝔭⟩
        rw [himg]
        refine (specEquivPrimeSpectrum_isOpen_preimage_iff hR
          (specEquivPrimeSpectrum hR '' V)).mp ?_
        rwa [Set.preimage_image_eq V (specEquivPrimeSpectrum hR).injective])

/-- The underlying `Equiv` of `specHomeomorphPrimeSpectrum hR` is `specEquivPrimeSpectrum hR`. -/
@[simp]
theorem toEquiv_specHomeomorphPrimeSpectrum (hR : IsCommRing R add mul zero one) :
    @Homeomorph.toEquiv ↥(specCarrier R add mul zero one)
      (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
      (zariski_isTopSpace R add mul zero one).toTopologicalSpace
      (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring)
      (specHomeomorphPrimeSpectrum hR) = specEquivPrimeSpectrum hR :=
  rfl

/-- The underlying `Ideal ↥R` of `specEquivPrimeSpectrum hR 𝔭` is `𝔭.2.2.1.toIdeal`. -/
@[simp]
theorem asIdeal_specEquivPrimeSpectrum_apply (hR : IsCommRing R add mul zero one)
    (𝔭 : ↥(specCarrier R add mul zero one)) :
    @PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring
      (specEquivPrimeSpectrum hR 𝔭) = 𝔭.2.2.1.toIdeal :=
  rfl

/-- The underlying `Ideal ↥R` of `specHomeomorphPrimeSpectrum hR 𝔭` is `𝔭.2.2.1.toIdeal`. -/
@[simp]
theorem asIdeal_specHomeomorphPrimeSpectrum_apply (hR : IsCommRing R add mul zero one)
    (𝔭 : ↥(specCarrier R add mul zero one)) :
    @PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring
      (specHomeomorphPrimeSpectrum hR 𝔭) = 𝔭.2.2.1.toIdeal :=
  rfl

/-- Membership in `(specHomeomorphPrimeSpectrum hR 𝔭).asIdeal` reduces to `x.1 ∈ 𝔭.1`. -/
theorem mem_asIdeal_specHomeomorphPrimeSpectrum_apply (hR : IsCommRing R add mul zero one)
    (𝔭 : ↥(specCarrier R add mul zero one)) (x : ↥R) :
    @Membership.mem ↥R (@Ideal ↥R hR.toCommRing.toSemiring)
      (@SetLike.instMembership (@Ideal ↥R hR.toCommRing.toSemiring) ↥R
        (@Submodule.setLike ↥R ↥R hR.toCommRing.toSemiring
          hR.toCommRing.toAddCommGroup.toAddCommMonoid
          (@Semiring.toModule ↥R hR.toCommRing.toSemiring)))
      (@PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring
        (specHomeomorphPrimeSpectrum hR 𝔭)) x ↔ x.1 ∈ 𝔭.1 :=
  Iff.rfl

/-- Applying `(specEquivPrimeSpectrum hR).symm` to `P : PrimeSpectrum ↥R` recovers the image
`Subtype.val '' (P.asIdeal : Set ↥R)` inside `R`. -/
@[simp]
theorem coe_specEquivPrimeSpectrum_symm_apply (hR : IsCommRing R add mul zero one)
    (P : @PrimeSpectrum ↥R hR.toCommRing.toCommSemiring) :
    (((specEquivPrimeSpectrum hR).symm P : ↥(specCarrier R add mul zero one)) : Set α) =
      Subtype.val ''
        (@SetLike.coe (@Ideal ↥R hR.toCommRing.toSemiring) ↥R
          (@Submodule.setLike ↥R ↥R hR.toCommRing.toSemiring
            hR.toCommRing.toAddCommGroup.toAddCommMonoid
            (@Semiring.toModule ↥R hR.toCommRing.toSemiring))
          (@PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring P)) :=
  rfl

/-- For `x : ↥R`, `x.1` belongs to `((specEquivPrimeSpectrum hR).symm P : Set α)` iff
`x ∈ P.asIdeal`. -/
theorem mem_coe_specEquivPrimeSpectrum_symm_apply (hR : IsCommRing R add mul zero one)
    (P : @PrimeSpectrum ↥R hR.toCommRing.toCommSemiring) (x : ↥R) :
    x.1 ∈ (((specEquivPrimeSpectrum hR).symm P :
      ↥(specCarrier R add mul zero one)) : Set α) ↔
      @Membership.mem ↥R (@Ideal ↥R hR.toCommRing.toSemiring)
        (@SetLike.instMembership (@Ideal ↥R hR.toCommRing.toSemiring) ↥R
          (@Submodule.setLike ↥R ↥R hR.toCommRing.toSemiring
            hR.toCommRing.toAddCommGroup.toAddCommMonoid
            (@Semiring.toModule ↥R hR.toCommRing.toSemiring)))
        (@PrimeSpectrum.asIdeal ↥R hR.toCommRing.toCommSemiring P) x :=
  Subtype.coe_injective.mem_set_image

/-- Pulling back `PrimeSpectrum.basicOpen f` along `specHomeomorphPrimeSpectrum hR` and projecting
to `Set (Set α)` recovers `basicOpenCarrier R add mul zero one f.1`. -/
theorem preimage_specHomeomorphPrimeSpectrum_basicOpen (hR : IsCommRing R add mul zero one)
    (f : ↥R) :
    Subtype.val ''
      (specHomeomorphPrimeSpectrum hR ⁻¹'
        ((@PrimeSpectrum.basicOpen ↥R hR.toCommRing.toCommSemiring f :
          @TopologicalSpace.Opens (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
            (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring)) :
          Set (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring))) =
      basicOpenCarrier R add mul zero one f.1 := by
  ext I
  simp only [Set.mem_image, Set.mem_preimage, mem_basicOpenCarrier_iff]
  constructor
  · rintro ⟨𝔭, h𝔭, rfl⟩
    rw [@primeSpectrum_mem_basicOpen_iff ↥R hR.toCommRing.toCommSemiring f] at h𝔭
    rw [mem_asIdeal_specHomeomorphPrimeSpectrum_apply hR 𝔭 f] at h𝔭
    exact ⟨𝔭.2, h𝔭⟩
  · rintro ⟨hI, hfI⟩
    refine ⟨⟨I, hI⟩, ?_, rfl⟩
    rw [@primeSpectrum_mem_basicOpen_iff ↥R hR.toCommRing.toCommSemiring f]
    rwa [mem_asIdeal_specHomeomorphPrimeSpectrum_apply hR ⟨I, hI⟩ f]

/-- Pushing `Subtype.val ⁻¹' basicOpenCarrier R add mul zero one f.1` forward along
`specHomeomorphPrimeSpectrum hR` yields `PrimeSpectrum.basicOpen f`. -/
theorem image_specHomeomorphPrimeSpectrum_basicOpenCarrier (hR : IsCommRing R add mul zero one)
    (f : ↥R) :
    specHomeomorphPrimeSpectrum hR ''
        (Subtype.val ⁻¹' basicOpenCarrier R add mul zero one f.1) =
      ((@PrimeSpectrum.basicOpen ↥R hR.toCommRing.toCommSemiring f :
        @TopologicalSpace.Opens (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)
          (@PrimeSpectrum.zariskiTopology ↥R hR.toCommRing.toCommSemiring)) :
        Set (@PrimeSpectrum ↥R hR.toCommRing.toCommSemiring)) := by
  ext P
  simp only [Set.mem_image, Set.mem_preimage, mem_basicOpenCarrier_iff]
  rw [@primeSpectrum_mem_basicOpen_iff ↥R hR.toCommRing.toCommSemiring f P]
  constructor
  · rintro ⟨𝔭, ⟨_, hf𝔭⟩, rfl⟩
    rwa [mem_asIdeal_specHomeomorphPrimeSpectrum_apply hR 𝔭 f]
  · intro hfP
    refine ⟨(specEquivPrimeSpectrum hR).symm P, ⟨((specEquivPrimeSpectrum hR).symm P).2, ?_⟩,
      (specEquivPrimeSpectrum hR).apply_symm_apply P⟩
    rwa [mem_coe_specEquivPrimeSpectrum_symm_apply hR P f]

end PrimeSpectrumBridge

end Papers.arxiv_2104_09366

