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

public import Papers.arxiv_2104_09366.CarrierLocalization
public import Papers.arxiv_2104_09366.PresheafAndSheaf
public import Papers.arxiv_2104_09366.ZariskiTopology

/-!
# The Structure Sheaf of the Prime Spectrum of a Commutative Ring

This module formalizes the structure sheaf `sheafSpec` (`𝒪` on `Spec R`) of an explicit-carrier
commutative ring `(R, add, mul, zero, one)` from Section 3 (*The Spectrum of a Ring*) of Bordg,
Paulson, and Li, *Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent
Types* (`arXiv:2104.09366v3`).

## Main declarations

- `localRingAtNeg_frac`, `localRingAtNeg_mem`, `localRingAtAdd_neg`: negation API for `R_I`.
- `sheafSpecBot`, `restrictSection`, `piExtSection`: empty section, restriction, and `Π_E` carrier.
- `isLocallyFrac`, `isRegularSection`, `sheafSpec`, `addSheafSpec`, `mulSheafSpec`, `zeroSheafSpec`,
  `oneSheafSpec`, `sheafSpecMorphisms`: structure-sheaf carriers, ring operations, and restrictions.
- `constFracSection`, `constFracSection_mem_sheafSpec`, `globalSectionOfElem`,
  `constFracSection_basicOpenCarrier_mem_sheafSpec`, `isRingHom_globalSectionOfElem`:
  constant-fraction sections and global-element ring homomorphism.
- `sheafSpec_empty`, `sheafSpec_isCommRing`, `sheafSpec_isRing`, `sheafSpec_isPresheafOfRings`,
  `sheafSpec_isSheaf`, `int_basicOpen_two_constFrac_benchmark`: sheaf theorem and `Spec ℤ` check.

## Source correspondence

- `article.tex`, `\label{sec:schemes}`: `uminus_local_ring_at`
  (lines 731–732), `is_locally_frac` through `sheaf_spec_morphisms` (lines 758–797), and
  `lemma sheaf_spec_is_sheaf` (lines 799–803).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u
variable {α : Type u}

/-! ### Negation API for local rings at prime ideals -/

section LocalRingAtAPI
variable {R I : Set α} {add mul : α → α → α} {zero one : α}

private lemma localRingAtAdd_frac (hI : IsPrimeIdeal R I add mul zero one)
    {r r' s s' : α} (hr : r ∈ R) (hs : s ∈ R \ I) (hr' : r' ∈ R) (hs' : s' ∈ R \ I) :
    localRingAtAdd R I add mul zero (localRingAtFrac R I add mul zero r s)
      (localRingAtFrac R I add mul zero r' s') =
      localRingAtFrac R I add mul zero (add (mul r s') (mul r' s)) (mul s s') :=
  locAdd_frac hI.1 hI.isSubmonoid_diff hr hs hr' hs'

private lemma localRingAtMul_frac (hI : IsPrimeIdeal R I add mul zero one)
    {r r' s s' : α} (hr : r ∈ R) (hs : s ∈ R \ I) (hr' : r' ∈ R) (hs' : s' ∈ R \ I) :
    localRingAtMul R I add mul zero (localRingAtFrac R I add mul zero r s)
      (localRingAtFrac R I add mul zero r' s') =
      localRingAtFrac R I add mul zero (mul r r') (mul s s') :=
  locMul_frac hI.1 hI.isSubmonoid_diff hr hs hr' hs'

private lemma localization_mk_neg_compat {A : Type u} [_root_.CommRing A] (M : Submonoid A)
    (a₁ a₂ : A) (b₁ b₂ : M) (heq : Localization.mk a₁ b₁ = Localization.mk a₂ b₂) :
    Localization.mk (-a₁) b₁ = Localization.mk (-a₂) b₂ := by
  have hneg : ∀ (a : A) (b : M), Localization.mk (-a) b = -Localization.mk a b := fun a b ↦
    eq_neg_of_add_eq_zero_left <| by
      rw [Localization.add_mk, ← mul_add, add_neg_cancel, mul_zero, Localization.mk_zero]
  rw [hneg, hneg, heq]

/-- Negating `r / s` in `localRingAtCarrier R I add mul zero` negates its numerator. -/
theorem localRingAtNeg_frac (hI : IsPrimeIdeal R I add mul zero one)
    {r s : α} (hr : r ∈ R) (hs : s ∈ R \ I) :
    localRingAtNeg R I add mul zero (localRingAtFrac R I add mul zero r s) =
      localRingAtFrac R I add mul zero (negOn R add zero r) s := by
  have hS := hI.isSubmonoid_diff
  have hne : (localRingAtFrac R I add mul zero r s).Nonempty :=
    ⟨(r, s), locRel_refl hI.1 hS ⟨hr, hs⟩⟩
  rw [show localRingAtNeg R I add mul zero (localRingAtFrac R I add mul zero r s) =
    locFrac R add mul zero (R \ I) (negOn R add zero hne.some.1) hne.some.2 from
      dite_eq_left_of_eq_true (eq_true hne)]
  have hx : locRel R add mul zero (R \ I) (r, s) hne.some := hne.some_mem
  have hmk := ((locFrac_eq_iff_mk hI.1 hS hr hs hx.2.1.1 hx.2.1.2).mp
    ((locFrac_eq_iff hI.1 hS hr hs hx.2.1.1 hx.2.1.2).mpr hx)).symm
  exact (locFrac_eq_iff_mk hI.1 hS (hI.1.1.negOn_mem_of_mem hx.2.1.1) hx.2.1.2
    (hI.1.1.negOn_mem_of_mem hr) hs).mpr (@localization_mk_neg_compat ↥R hI.1.toCommRing
      (hS.toSubmonoid hI.1.1) ⟨hne.some.1, hx.2.1.1⟩ ⟨r, hr⟩
      ⟨⟨hne.some.2, hx.2.1.2.1⟩, hx.2.1.2⟩ ⟨⟨s, hs.1⟩, hs⟩ hmk)

/-- `localRingAtCarrier R I add mul zero` is closed under `localRingAtNeg`. -/
theorem localRingAtNeg_mem (hI : IsPrimeIdeal R I add mul zero one)
    {X : Set (α × α)} (hX : X ∈ localRingAtCarrier R I add mul zero) :
    localRingAtNeg R I add mul zero X ∈ localRingAtCarrier R I add mul zero := by
  rcases hX with ⟨r, hr, s, hs, rfl⟩
  change localRingAtNeg R I add mul zero (localRingAtFrac R I add mul zero r s) ∈ _
  rw [localRingAtNeg_frac hI hr hs]; exact locFrac_mem_locCarrier (hI.1.1.negOn_mem_of_mem hr) hs

/-- Right additive inverse law `X + (-X) = 0` in `localRingAtCarrier R I add mul zero`. -/
theorem localRingAtAdd_neg (hI : IsPrimeIdeal R I add mul zero one)
    {X : Set (α × α)} (hX : X ∈ localRingAtCarrier R I add mul zero) :
    localRingAtAdd R I add mul zero X (localRingAtNeg R I add mul zero X) =
      localRingAtZero R I add mul zero one := by
  rcases hX with ⟨r, hr, s, hs, rfl⟩; have hS := hI.isSubmonoid_diff
  change localRingAtAdd R I add mul zero (localRingAtFrac R I add mul zero r s)
    (localRingAtNeg R I add mul zero (localRingAtFrac R I add mul zero r s)) = _
  rw [localRingAtNeg_frac hI hr hs, localRingAtAdd_frac hI hr hs (hI.1.1.negOn_mem_of_mem hr) hs]
  have hnum : add (mul r s) (mul (negOn R add zero r) s) = zero := by
    rw [hI.1.1.negOn_mul hr hs.1]; exact congrArg Subtype.val
      (@add_neg_cancel ↥R hI.1.1.toRing.toAddGroup ⟨mul r s, hI.1.1.2.1.2.1 hr hs.1⟩)
  change locFrac R add mul zero (R \ I) _ _ = _; rw [hnum]
  refine (locFrac_eq_iff_mk hI.1 hS hI.1.1.1.1 (hS.2.2.1 hs hs) hI.1.1.1.1 hS.2.2.2).mpr ?_
  have hmk0 : ∀ {A : Type u} [_root_.CommRing A] (M : Submonoid A) (m₁ m₂ : M),
      Localization.mk (0 : A) m₁ = Localization.mk (0 : A) m₂ := fun _ _ _ ↦ by
    rw [Localization.mk_zero, Localization.mk_zero]
  exact @hmk0 ↥R hI.1.toCommRing (hS.toSubmonoid hI.1.1)
    ⟨⟨mul s s, (hS.2.2.1 hs hs).1⟩, hS.2.2.1 hs hs⟩ ⟨⟨one, hS.2.2.2.1⟩, hS.2.2.2⟩
end LocalRingAtAPI

/-! ### Extensional section carrier `piExtSection` and restriction `restrictSection` -/

/-- Default empty section sending every ideal `𝔭 : Set α` to `∅`. -/
def sheafSpecBot : Set α → Set (α × α) := fun _ ↦ ∅
/-- Definitional unfolding of `sheafSpecBot`. -/
theorem sheafSpecBot_def : (sheafSpecBot : Set α → Set (α × α)) = fun _ ↦ ∅ := rfl
/-- Pointwise evaluation of `sheafSpecBot`. -/
@[simp, grind =] theorem sheafSpecBot_apply (𝔭 : Set α) : sheafSpecBot 𝔭 = (∅ : Set (α × α)) := rfl

/-- Restriction of `s : Set α → Set (α × α)` to `V`, taking value `∅` outside `V`. -/
noncomputable def restrictSection (s : Set α → Set (α × α)) (V : Set (Set α)) :
    Set α → Set (α × α) :=
  fun 𝔭 ↦ @dite (Set (α × α)) (𝔭 ∈ V) (Classical.propDecidable _) (fun _ ↦ s 𝔭) (fun _ ↦ ∅)
/-- Definitional unfolding of `restrictSection`. -/
theorem restrictSection_def (s : Set α → Set (α × α)) (V : Set (Set α)) :
    restrictSection s V = fun 𝔭 ↦
      @dite (Set (α × α)) (𝔭 ∈ V) (Classical.propDecidable _) (fun _ ↦ s 𝔭) (fun _ ↦ ∅) := rfl

/-- Extensional dependent-function carrier `Π_E 𝔭 ∈ U, B 𝔭` with default value `∅` off `U`. -/
def piExtSection (U : Set (Set α)) (B : Set α → Set (Set (α × α))) : Set (Set α → Set (α × α)) :=
  {s | (∀ 𝔭 ∈ U, s 𝔭 ∈ B 𝔭) ∧ ∀ 𝔭, 𝔭 ∉ U → s 𝔭 = ∅}
/-- Definitional unfolding of `piExtSection`. -/
theorem piExtSection_def (U : Set (Set α)) (B : Set α → Set (Set (α × α))) :
    piExtSection U B = {s | (∀ 𝔭 ∈ U, s 𝔭 ∈ B 𝔭) ∧ ∀ 𝔭, 𝔭 ∉ U → s 𝔭 = ∅} := rfl
/-- Membership characterization for `piExtSection`. -/
@[simp, grind =] theorem mem_piExtSection_iff {U : Set (Set α)} {B : Set α → Set (Set (α × α))}
    {s : Set α → Set (α × α)} :
    s ∈ piExtSection U B ↔ (∀ 𝔭 ∈ U, s 𝔭 ∈ B 𝔭) ∧ ∀ 𝔭, 𝔭 ∉ U → s 𝔭 = ∅ := Iff.rfl

section PiExtSectionAPI
/-- Evaluation of `restrictSection s V` at `𝔭 ∈ V`. -/
@[simp, grind =] theorem restrictSection_of_mem {s : Set α → Set (α × α)} {V : Set (Set α)}
    {𝔭 : Set α} (h𝔭 : 𝔭 ∈ V) : restrictSection s V 𝔭 = s 𝔭 :=
  dite_eq_left_of_eq_true (eq_true h𝔭)
/-- Evaluation of `restrictSection s V` at `𝔭 ∉ V`. -/
@[simp, grind =] theorem restrictSection_of_notMem {s : Set α → Set (α × α)} {V : Set (Set α)}
    {𝔭 : Set α} (h𝔭 : 𝔭 ∉ V) : restrictSection s V 𝔭 = ∅ :=
  dite_eq_right_of_eq_false (eq_false h𝔭)
/-- Restricting any section to `∅` yields `sheafSpecBot`. -/
@[simp] theorem restrictSection_empty (s : Set α → Set (α × α)) :
    restrictSection s ∅ = sheafSpecBot := by funext 𝔭; simp

private lemma restrictSection_inter (s : Set α → Set (α × α)) (V W : Set (Set α)) :
    restrictSection (restrictSection s V) W = restrictSection s (V ∩ W) := by
  funext 𝔭; by_cases hW : 𝔭 ∈ W <;> [by_cases hV : 𝔭 ∈ V <;> simp [hV, hW]; simp [hW]]

/-- Idempotence of `restrictSection`. -/
@[simp] theorem restrictSection_idem (s : Set α → Set (α × α)) (V : Set (Set α)) :
    restrictSection (restrictSection s V) V = restrictSection s V := by
  rw [restrictSection_inter, Set.inter_self]
/-- Restricting `s` to `V` and then to `W ⊆ V` equals restricting `s` directly to `W`. -/
theorem restrictSection_comp_of_subset {W V : Set (Set α)} (hWV : W ⊆ V)
    (s : Set α → Set (α × α)) : restrictSection (restrictSection s V) W = restrictSection s W := by
  rw [restrictSection_inter, Set.inter_eq_self_of_subset_right hWV]
/-- Restricting `s ∈ piExtSection U B` to `U` returns `s`. -/
theorem restrictSection_self_of_mem_piExtSection {U : Set (Set α)}
    {B : Set α → Set (Set (α × α))} {s : Set α → Set (α × α)} (hs : s ∈ piExtSection U B) :
    restrictSection s U = s := by funext 𝔭; by_cases h𝔭 : 𝔭 ∈ U <;> simp [h𝔭, hs.2 𝔭]
/-- Over `∅`, `piExtSection ∅ B` is `{sheafSpecBot}`. -/
@[simp] theorem piExtSection_empty (B : Set α → Set (Set (α × α))) :
    piExtSection ∅ B = {sheafSpecBot} := by
  ext s; simp only [mem_piExtSection_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, true_and,
    not_false_eq_true, forall_const, Set.mem_singleton_iff]
  exact ⟨fun hs ↦ funext hs, fun hs 𝔭 ↦ by rw [hs, sheafSpecBot_apply]⟩
/-- Two sections in `piExtSection U B` are equal iff they agree at every `𝔭 ∈ U`. -/
theorem piExtSection.ext {U : Set (Set α)} {B : Set α → Set (Set (α × α))}
    {s s' : Set α → Set (α × α)} (hs : s ∈ piExtSection U B) (hs' : s' ∈ piExtSection U B) :
    s = s' ↔ ∀ 𝔭 ∈ U, s 𝔭 = s' 𝔭 :=
  ⟨fun h 𝔭 _ ↦ congrFun h 𝔭, fun heq ↦ funext fun 𝔭 ↦ by
    by_cases h𝔭 : 𝔭 ∈ U; exacts [heq 𝔭 h𝔭, by rw [hs.2 𝔭 h𝔭, hs'.2 𝔭 h𝔭]]⟩
end PiExtSectionAPI

/-! ### Regular sections and the structure sheaf `sheafSpec` -/

/-- A section `s` is represented by a single fraction `r / f` (`r, f ∈ R`, `f ∉ 𝔮`) across `V`. -/
def isLocallyFrac (R : Set α) (add mul : α → α → α) (zero : α)
    (s : Set α → Set (α × α)) (V : Set (Set α)) : Prop :=
  ∃ r ∈ R, ∃ f ∈ R, ∀ 𝔮 ∈ V, f ∉ 𝔮 ∧ s 𝔮 = localRingAtFrac R 𝔮 add mul zero r f
/-- Logical characterization of `isLocallyFrac`. -/
@[simp, grind =] theorem isLocallyFrac_iff {R : Set α} {add mul : α → α → α} {zero : α}
    {s : Set α → Set (α × α)} {V : Set (Set α)} :
    isLocallyFrac R add mul zero s V ↔
      ∃ r ∈ R, ∃ f ∈ R, ∀ 𝔮 ∈ V, f ∉ 𝔮 ∧ s 𝔮 = localRingAtFrac R 𝔮 add mul zero r f := Iff.rfl

/-- A section `s` is regular on `U` when it satisfies `isLocallyFrac` near every `𝔭 ∈ U`. -/
def isRegularSection (R : Set α) (add mul : α → α → α) (zero one : α)
    (s : Set α → Set (α × α)) (U : Set (Set α)) : Prop :=
  ∀ 𝔭 ∈ U, ∃ V : Set (Set α),
    isZariskiOpen R add mul zero one V ∧ V ⊆ U ∧ 𝔭 ∈ V ∧ isLocallyFrac R add mul zero s V
/-- Logical characterization of `isRegularSection`. -/
@[simp, grind =] theorem isRegularSection_iff {R : Set α} {add mul : α → α → α} {zero one : α}
    {s : Set α → Set (α × α)} {U : Set (Set α)} :
    isRegularSection R add mul zero one s U ↔ ∀ 𝔭 ∈ U, ∃ V : Set (Set α),
      isZariskiOpen R add mul zero one V ∧ V ⊆ U ∧ 𝔭 ∈ V ∧ isLocallyFrac R add mul zero s V :=
  Iff.rfl

/-- Structure-sheaf section carrier `𝒪 U` of regular sections in `Π_E 𝔭 ∈ U, R_𝔭`. -/
def sheafSpec (R : Set α) (add mul : α → α → α) (zero one : α)
    (U : Set (Set α)) : Set (Set α → Set (α × α)) :=
  {s ∈ piExtSection U (fun 𝔭 ↦ localRingAtCarrier R 𝔭 add mul zero) |
    isRegularSection R add mul zero one s U}
/-- Membership characterization for `sheafSpec`. -/
@[simp, grind =] theorem mem_sheafSpec_iff {R : Set α} {add mul : α → α → α} {zero one : α}
    {U : Set (Set α)} {s : Set α → Set (α × α)} :
    s ∈ sheafSpec R add mul zero one U ↔
      s ∈ piExtSection U (fun 𝔭 ↦ localRingAtCarrier R 𝔭 add mul zero) ∧
        isRegularSection R add mul zero one s U := Iff.rfl

/-- Pointwise addition of sections of `sheafSpec` over `U`, taking value `∅` outside `U`. -/
noncomputable def addSheafSpec (R : Set α) (add mul : α → α → α) (zero : α)
    (U : Set (Set α)) (s s' : Set α → Set (α × α)) : Set α → Set (α × α) :=
  fun 𝔭 ↦ @dite (Set (α × α)) (𝔭 ∈ U) (Classical.propDecidable _)
    (fun _ ↦ localRingAtAdd R 𝔭 add mul zero (s 𝔭) (s' 𝔭)) (fun _ ↦ ∅)
/-- Pointwise multiplication of sections of `sheafSpec` over `U`, taking value `∅` outside `U`. -/
noncomputable def mulSheafSpec (R : Set α) (add mul : α → α → α) (zero : α)
    (U : Set (Set α)) (s s' : Set α → Set (α × α)) : Set α → Set (α × α) :=
  fun 𝔭 ↦ @dite (Set (α × α)) (𝔭 ∈ U) (Classical.propDecidable _)
    (fun _ ↦ localRingAtMul R 𝔭 add mul zero (s 𝔭) (s' 𝔭)) (fun _ ↦ ∅)
/-- Additive identity section of `sheafSpec` over `U`, sending `𝔭 ∈ U` to `0 / 1` in `R_𝔭`. -/
noncomputable def zeroSheafSpec (R : Set α) (add mul : α → α → α) (zero one : α)
    (U : Set (Set α)) : Set α → Set (α × α) :=
  fun 𝔭 ↦ @dite (Set (α × α)) (𝔭 ∈ U) (Classical.propDecidable _)
    (fun _ ↦ localRingAtZero R 𝔭 add mul zero one) (fun _ ↦ ∅)
/-- Multiplicative identity section of `sheafSpec` over `U`, sending `𝔭 ∈ U` to `1 / 1` in `R_𝔭`. -/
noncomputable def oneSheafSpec (R : Set α) (add mul : α → α → α) (zero one : α)
    (U : Set (Set α)) : Set α → Set (α × α) :=
  fun 𝔭 ↦ @dite (Set (α × α)) (𝔭 ∈ U) (Classical.propDecidable _)
    (fun _ ↦ localRingAtOne R 𝔭 add mul zero one) (fun _ ↦ ∅)
/-- Restriction morphism of `sheafSpec` from `U` to `V`, defaulting to `sheafSpecBot` off `𝒪 U`. -/
noncomputable def sheafSpecMorphisms (R : Set α) (add mul : α → α → α) (zero one : α)
    (U V : Set (Set α)) (s : Set α → Set (α × α)) : Set α → Set (α × α) :=
  @dite (Set α → Set (α × α)) (s ∈ sheafSpec R add mul zero one U) (Classical.propDecidable _)
    (fun _ ↦ restrictSection s V) (fun _ ↦ sheafSpecBot)

section SheafSpecEvalAPI
variable {R : Set α} {add mul : α → α → α} {zero one : α}
  {U V : Set (Set α)} {s s' : Set α → Set (α × α)} {𝔭 : Set α}

/-- Evaluation of `addSheafSpec` inside `U`. -/
@[simp, grind =] theorem addSheafSpec_of_mem (h𝔭 : 𝔭 ∈ U) :
    addSheafSpec R add mul zero U s s' 𝔭 = localRingAtAdd R 𝔭 add mul zero (s 𝔭) (s' 𝔭) :=
  dite_eq_left_of_eq_true (eq_true h𝔭)
/-- Evaluation of `addSheafSpec` outside `U`. -/
@[simp, grind =] theorem addSheafSpec_of_notMem (h𝔭 : 𝔭 ∉ U) :
    addSheafSpec R add mul zero U s s' 𝔭 = ∅ := dite_eq_right_of_eq_false (eq_false h𝔭)
/-- Evaluation of `mulSheafSpec` inside `U`. -/
@[simp, grind =] theorem mulSheafSpec_of_mem (h𝔭 : 𝔭 ∈ U) :
    mulSheafSpec R add mul zero U s s' 𝔭 = localRingAtMul R 𝔭 add mul zero (s 𝔭) (s' 𝔭) :=
  dite_eq_left_of_eq_true (eq_true h𝔭)
/-- Evaluation of `mulSheafSpec` outside `U`. -/
@[simp, grind =] theorem mulSheafSpec_of_notMem (h𝔭 : 𝔭 ∉ U) :
    mulSheafSpec R add mul zero U s s' 𝔭 = ∅ := dite_eq_right_of_eq_false (eq_false h𝔭)
/-- Evaluation of `zeroSheafSpec` inside `U`. -/
@[simp, grind =] theorem zeroSheafSpec_of_mem (h𝔭 : 𝔭 ∈ U) :
    zeroSheafSpec R add mul zero one U 𝔭 = localRingAtZero R 𝔭 add mul zero one :=
  dite_eq_left_of_eq_true (eq_true h𝔭)
/-- Evaluation of `zeroSheafSpec` outside `U`. -/
@[simp, grind =] theorem zeroSheafSpec_of_notMem (h𝔭 : 𝔭 ∉ U) :
    zeroSheafSpec R add mul zero one U 𝔭 = ∅ := dite_eq_right_of_eq_false (eq_false h𝔭)
/-- Evaluation of `oneSheafSpec` inside `U`. -/
@[simp, grind =] theorem oneSheafSpec_of_mem (h𝔭 : 𝔭 ∈ U) :
    oneSheafSpec R add mul zero one U 𝔭 = localRingAtOne R 𝔭 add mul zero one :=
  dite_eq_left_of_eq_true (eq_true h𝔭)
/-- Evaluation of `oneSheafSpec` outside `U`. -/
@[simp, grind =] theorem oneSheafSpec_of_notMem (h𝔭 : 𝔭 ∉ U) :
    oneSheafSpec R add mul zero one U 𝔭 = ∅ := dite_eq_right_of_eq_false (eq_false h𝔭)
/-- Evaluation of `sheafSpecMorphisms` on `s ∈ sheafSpec R add mul zero one U`. -/
@[simp, grind =] theorem sheafSpecMorphisms_of_mem (hs : s ∈ sheafSpec R add mul zero one U) :
    sheafSpecMorphisms R add mul zero one U V s = restrictSection s V :=
  dite_eq_left_of_eq_true (eq_true hs)
/-- Evaluation of `sheafSpecMorphisms` outside `sheafSpec R add mul zero one U`. -/
@[simp, grind =] theorem sheafSpecMorphisms_of_notMem (hs : s ∉ sheafSpec R add mul zero one U) :
    sheafSpecMorphisms R add mul zero one U V s = sheafSpecBot :=
  dite_eq_right_of_eq_false (eq_false hs)

/-- Over `∅`, `sheafSpec R add mul zero one ∅` is `{sheafSpecBot}`. -/
@[simp] theorem sheafSpec_empty (R : Set α) (add mul : α → α → α) (zero one : α) :
    sheafSpec R add mul zero one ∅ = {sheafSpecBot} := by
  ext s; simp only [mem_sheafSpec_iff, piExtSection_empty, Set.mem_singleton_iff,
    isRegularSection_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, forall_const, and_true]

end SheafSpecEvalAPI

/-! ### Constant-fraction sections, global elements, and sheaf theorems -/

/-- Constant-fraction section on `U`, sending `𝔭 ∈ U` to `r / f` in `R_𝔭` and `𝔭 ∉ U` to `∅`. -/
noncomputable def constFracSection (R : Set α) (add mul : α → α → α) (zero : α)
    (U : Set (Set α)) (r f : α) : Set α → Set (α × α) :=
  fun 𝔭 ↦ @dite (Set (α × α)) (𝔭 ∈ U) (Classical.propDecidable _)
    (fun _ ↦ localRingAtFrac R 𝔭 add mul zero r f) (fun _ ↦ ∅)

/-- Canonical global section associated to `r : α`, sending `𝔭 ∈ Spec R` to `r / 1` in `R_𝔭`. -/
noncomputable def globalSectionOfElem (R : Set α) (add mul : α → α → α) (zero one r : α) :
    Set α → Set (α × α) :=
  constFracSection R add mul zero (specCarrier R add mul zero one) r one

section StructureSheafTheorems
variable {R : Set α} {add mul : α → α → α} {zero one : α}

/-- Evaluation of `constFracSection` inside `U`. -/
@[simp, grind =] theorem constFracSection_of_mem {U : Set (Set α)} {r f : α} {𝔭 : Set α}
    (h𝔭 : 𝔭 ∈ U) : constFracSection R add mul zero U r f 𝔭 = localRingAtFrac R 𝔭 add mul zero r f :=
  dite_eq_left_of_eq_true (eq_true h𝔭)
/-- Evaluation of `constFracSection` outside `U`. -/
@[simp, grind =] theorem constFracSection_of_notMem {U : Set (Set α)} {r f : α} {𝔭 : Set α}
    (h𝔭 : 𝔭 ∉ U) : constFracSection R add mul zero U r f 𝔭 = ∅ :=
  dite_eq_right_of_eq_false (eq_false h𝔭)

/-- Whenever `U` is Zariski open, `r, f ∈ R`, and `f ∉ 𝔮` on `U`, `constFracSection` lies in
`sheafSpec R add mul zero one U`. -/
theorem constFracSection_mem_sheafSpec {U : Set (Set α)}
    (hU : isZariskiOpen R add mul zero one U) {r f : α} (hr : r ∈ R) (hf : f ∈ R)
    (hfnz : ∀ 𝔮 ∈ U, f ∉ 𝔮) :
    constFracSection R add mul zero U r f ∈ sheafSpec R add mul zero one U :=
  ⟨⟨fun 𝔭 h𝔭 ↦ by rw [constFracSection_of_mem h𝔭]; exact locFrac_mem_locCarrier hr ⟨hf, hfnz 𝔭 h𝔭⟩,
    fun _ h𝔭 ↦ constFracSection_of_notMem h𝔭⟩,
   fun 𝔭 h𝔭 ↦ ⟨U, hU, Set.Subset.rfl, h𝔭, r, hr, f, hf,
     fun _ h𝔮 ↦ ⟨hfnz _ h𝔮, constFracSection_of_mem h𝔮⟩⟩⟩

/-- Over a carrier-set commutative ring, `constFracSection` for `r / f` on `D(f)` belongs to
`sheafSpec`. -/
theorem constFracSection_basicOpenCarrier_mem_sheafSpec
    (hR : IsCommRing R add mul zero one) {r f : α} (hr : r ∈ R) (hf : f ∈ R) :
    constFracSection R add mul zero (basicOpenCarrier R add mul zero one f) r f ∈
      sheafSpec R add mul zero one (basicOpenCarrier R add mul zero one f) :=
  constFracSection_mem_sheafSpec (isZariskiOpen_basicOpenCarrier hR hf) hr hf fun _ h𝔮 ↦ h𝔮.2

private lemma sheafSpec_ext {U : Set (Set α)} {s s' : Set α → Set (α × α)}
    (hs : s ∈ sheafSpec R add mul zero one U) (hs' : s' ∈ sheafSpec R add mul zero one U)
    (heq : ∀ 𝔭 ∈ U, s 𝔭 = s' 𝔭) : s = s' := (piExtSection.ext hs.1 hs'.1).mpr heq
private lemma zeroSheafSpec_mem_sheafSpec (hR : IsCommRing R add mul zero one)
    {U : Set (Set α)} (hU : isZariskiOpen R add mul zero one U) :
    zeroSheafSpec R add mul zero one U ∈ sheafSpec R add mul zero one U :=
  constFracSection_mem_sheafSpec hU hR.1.1.1 hR.1.2.1.1 fun _ h𝔮 ↦
    ((zariski_isTopSpace R add mul zero one).subset_carrier hU h𝔮).one_notMem
private lemma oneSheafSpec_mem_sheafSpec (hR : IsCommRing R add mul zero one)
    {U : Set (Set α)} (hU : isZariskiOpen R add mul zero one U) :
    oneSheafSpec R add mul zero one U ∈ sheafSpec R add mul zero one U :=
  constFracSection_mem_sheafSpec hU hR.1.2.1.1 hR.1.2.1.1 fun _ h𝔮 ↦
    ((zariski_isTopSpace R add mul zero one).subset_carrier hU h𝔮).one_notMem
private noncomputable def negSheafSpec (R : Set α) (add mul : α → α → α) (zero : α)
    (U : Set (Set α)) (s : Set α → Set (α × α)) : Set α → Set (α × α) :=
  fun 𝔭 ↦ @dite (Set (α × α)) (𝔭 ∈ U) (Classical.propDecidable _)
    (fun _ ↦ localRingAtNeg R 𝔭 add mul zero (s 𝔭)) (fun _ ↦ ∅)
private lemma negSheafSpec_of_mem {U : Set (Set α)} {s : Set α → Set (α × α)} {𝔭 : Set α}
    (h𝔭 : 𝔭 ∈ U) : negSheafSpec R add mul zero U s 𝔭 = localRingAtNeg R 𝔭 add mul zero (s 𝔭) :=
  dite_eq_left_of_eq_true (eq_true h𝔭)

private lemma addSheafSpec_mem_sheafSpec (hR : IsCommRing R add mul zero one)
    {U : Set (Set α)} (hU : isZariskiOpen R add mul zero one U)
    {s s' : Set α → Set (α × α)} (hs : s ∈ sheafSpec R add mul zero one U)
    (hs' : s' ∈ sheafSpec R add mul zero one U) :
    addSheafSpec R add mul zero U s s' ∈ sheafSpec R add mul zero one U := by
  have hU_sub := (zariski_isTopSpace R add mul zero one).subset_carrier hU
  refine ⟨⟨fun 𝔭 h𝔭 ↦ addSheafSpec_of_mem h𝔭 ▸ locCarrier_add_mem hR
      (hU_sub h𝔭).isSubmonoid_diff (hs.1.1 𝔭 h𝔭) (hs'.1.1 𝔭 h𝔭),
    fun _ h𝔭 ↦ addSheafSpec_of_notMem h𝔭⟩, fun 𝔭 h𝔭 ↦ ?_⟩
  obtain ⟨V₁, hV₁, hV₁U, h𝔭₁, r₁, hr₁, f₁, hf₁, hfrac₁⟩ := hs.2 𝔭 h𝔭
  obtain ⟨V₂, hV₂, _, h𝔭₂, r₂, hr₂, f₂, hf₂, hfrac₂⟩ := hs'.2 𝔭 h𝔭
  refine ⟨V₁ ∩ V₂, (zariski_isTopSpace R add mul zero one).isOpen_inter hV₁ hV₂,
    Set.inter_subset_left.trans hV₁U, ⟨h𝔭₁, h𝔭₂⟩, add (mul r₁ f₂) (mul r₂ f₁),
    hR.1.1.2.1 (hR.1.2.1.2.1 hr₁ hf₂) (hR.1.2.1.2.1 hr₂ hf₁),
    mul f₁ f₂, hR.1.2.1.2.1 hf₁ hf₂, fun 𝔮 h𝔮 ↦ ?_⟩
  have h𝔮_pr := hU_sub (hV₁U h𝔮.1); have hf₁𝔮 := (hfrac₁ 𝔮 h𝔮.1).1; have hf₂𝔮 := (hfrac₂ 𝔮 h𝔮.2).1
  refine ⟨(h𝔮_pr.isSubmonoid_diff.2.2.1 ⟨hf₁, hf₁𝔮⟩ ⟨hf₂, hf₂𝔮⟩).2, ?_⟩
  rw [addSheafSpec_of_mem (hV₁U h𝔮.1), (hfrac₁ 𝔮 h𝔮.1).2, (hfrac₂ 𝔮 h𝔮.2).2,
    localRingAtAdd_frac h𝔮_pr hr₁ ⟨hf₁, hf₁𝔮⟩ hr₂ ⟨hf₂, hf₂𝔮⟩]

private lemma mulSheafSpec_mem_sheafSpec (hR : IsCommRing R add mul zero one)
    {U : Set (Set α)} (hU : isZariskiOpen R add mul zero one U)
    {s s' : Set α → Set (α × α)} (hs : s ∈ sheafSpec R add mul zero one U)
    (hs' : s' ∈ sheafSpec R add mul zero one U) :
    mulSheafSpec R add mul zero U s s' ∈ sheafSpec R add mul zero one U := by
  have hU_sub := (zariski_isTopSpace R add mul zero one).subset_carrier hU
  refine ⟨⟨fun 𝔭 h𝔭 ↦ mulSheafSpec_of_mem h𝔭 ▸ locCarrier_mul_mem hR
      (hU_sub h𝔭).isSubmonoid_diff (hs.1.1 𝔭 h𝔭) (hs'.1.1 𝔭 h𝔭),
    fun _ h𝔭 ↦ mulSheafSpec_of_notMem h𝔭⟩, fun 𝔭 h𝔭 ↦ ?_⟩
  obtain ⟨V₁, hV₁, hV₁U, h𝔭₁, r₁, hr₁, f₁, hf₁, hfrac₁⟩ := hs.2 𝔭 h𝔭
  obtain ⟨V₂, hV₂, _, h𝔭₂, r₂, hr₂, f₂, hf₂, hfrac₂⟩ := hs'.2 𝔭 h𝔭
  refine ⟨V₁ ∩ V₂, (zariski_isTopSpace R add mul zero one).isOpen_inter hV₁ hV₂,
    Set.inter_subset_left.trans hV₁U, ⟨h𝔭₁, h𝔭₂⟩, mul r₁ r₂, hR.1.2.1.2.1 hr₁ hr₂,
    mul f₁ f₂, hR.1.2.1.2.1 hf₁ hf₂, fun 𝔮 h𝔮 ↦ ?_⟩
  have h𝔮_pr := hU_sub (hV₁U h𝔮.1); have hf₁𝔮 := (hfrac₁ 𝔮 h𝔮.1).1; have hf₂𝔮 := (hfrac₂ 𝔮 h𝔮.2).1
  refine ⟨(h𝔮_pr.isSubmonoid_diff.2.2.1 ⟨hf₁, hf₁𝔮⟩ ⟨hf₂, hf₂𝔮⟩).2, ?_⟩
  rw [mulSheafSpec_of_mem (hV₁U h𝔮.1), (hfrac₁ 𝔮 h𝔮.1).2, (hfrac₂ 𝔮 h𝔮.2).2,
    localRingAtMul_frac h𝔮_pr hr₁ ⟨hf₁, hf₁𝔮⟩ hr₂ ⟨hf₂, hf₂𝔮⟩]

private lemma negSheafSpec_mem_sheafSpec (hR : IsCommRing R add mul zero one)
    {U : Set (Set α)} (hU : isZariskiOpen R add mul zero one U)
    {s : Set α → Set (α × α)} (hs : s ∈ sheafSpec R add mul zero one U) :
    negSheafSpec R add mul zero U s ∈ sheafSpec R add mul zero one U := by
  have hU_sub := (zariski_isTopSpace R add mul zero one).subset_carrier hU
  refine ⟨⟨fun 𝔭 h𝔭 ↦ negSheafSpec_of_mem h𝔭 ▸ localRingAtNeg_mem (hU_sub h𝔭) (hs.1.1 𝔭 h𝔭),
    fun _ h𝔭 ↦ dite_eq_right_of_eq_false (eq_false h𝔭)⟩, fun 𝔭 h𝔭 ↦ ?_⟩
  obtain ⟨V, hV, hVU, h𝔭V, r, hr, f, hf, hfrac⟩ := hs.2 𝔭 h𝔭
  refine ⟨V, hV, hVU, h𝔭V, negOn R add zero r, hR.1.negOn_mem_of_mem hr, f, hf,
    fun 𝔮 h𝔮 ↦ ⟨(hfrac 𝔮 h𝔮).1, ?_⟩⟩
  rw [negSheafSpec_of_mem (hVU h𝔮), (hfrac 𝔮 h𝔮).2,
    localRingAtNeg_frac (hU_sub (hVU h𝔮)) hr ⟨hf, (hfrac 𝔮 h𝔮).1⟩]

/-- For every Zariski open subset `U` of `Spec R`, `sheafSpec R add mul zero one U` is a
carrier-set commutative ring under pointwise operations. -/
theorem sheafSpec_isCommRing (hR : IsCommRing R add mul zero one)
    {U : Set (Set α)} (hU : isZariskiOpen R add mul zero one U) :
    IsCommRing (sheafSpec R add mul zero one U)
      (addSheafSpec R add mul zero U) (mulSheafSpec R add mul zero U)
      (zeroSheafSpec R add mul zero one U) (oneSheafSpec R add mul zero one U) := by
  have hU_sub := (zariski_isTopSpace R add mul zero one).subset_carrier hU
  have cr := fun 𝔭 (h𝔭 : 𝔭 ∈ U) ↦ localRingAt_isCommRing (hU_sub h𝔭)
  have h0 := zeroSheafSpec_mem_sheafSpec hR hU; have h1 := oneSheafSpec_mem_sheafSpec hR hU
  have hadd := @addSheafSpec_mem_sheafSpec α R add mul zero one hR U hU
  have hmul := @mulSheafSpec_mem_sheafSpec α R add mul zero one hR U hU
  refine ⟨⟨⟨h0, fun _ _ ha hb ↦ hadd ha hb,
    fun _ _ _ ha hb hc ↦ sheafSpec_ext (hadd (hadd ha hb) hc) (hadd ha (hadd hb hc)) fun 𝔭 h𝔭 ↦ by
      simp only [addSheafSpec_of_mem h𝔭]
      exact (cr 𝔭 h𝔭).1.1.2.2.1 (ha.1.1 𝔭 h𝔭) (hb.1.1 𝔭 h𝔭) (hc.1.1 𝔭 h𝔭),
    fun _ _ ha hb ↦ sheafSpec_ext (hadd ha hb) (hadd hb ha) fun 𝔭 h𝔭 ↦ by
      simp only [addSheafSpec_of_mem h𝔭]; exact (cr 𝔭 h𝔭).1.1.2.2.2.1 (ha.1.1 𝔭 h𝔭) (hb.1.1 𝔭 h𝔭),
    fun _ ha ↦ sheafSpec_ext (hadd h0 ha) ha fun 𝔭 h𝔭 ↦ by
      simp only [addSheafSpec_of_mem h𝔭, zeroSheafSpec_of_mem h𝔭]
      exact (cr 𝔭 h𝔭).1.1.2.2.2.2.1 (ha.1.1 𝔭 h𝔭),
    fun a ha ↦ ⟨negSheafSpec R add mul zero U a, negSheafSpec_mem_sheafSpec hR hU ha,
      sheafSpec_ext (hadd ha (negSheafSpec_mem_sheafSpec hR hU ha)) h0 fun 𝔭 h𝔭 ↦ by
        rw [addSheafSpec_of_mem h𝔭, negSheafSpec_of_mem h𝔭, zeroSheafSpec_of_mem h𝔭]
        exact localRingAtAdd_neg (hU_sub h𝔭) (ha.1.1 𝔭 h𝔭)⟩⟩,
    ⟨h1, fun _ _ ha hb ↦ hmul ha hb,
    fun _ _ _ ha hb hc ↦ sheafSpec_ext (hmul (hmul ha hb) hc) (hmul ha (hmul hb hc)) fun 𝔭 h𝔭 ↦ by
      simp only [mulSheafSpec_of_mem h𝔭]
      exact (cr 𝔭 h𝔭).1.2.1.2.2.1 (ha.1.1 𝔭 h𝔭) (hb.1.1 𝔭 h𝔭) (hc.1.1 𝔭 h𝔭),
    fun _ ha ↦ sheafSpec_ext (hmul h1 ha) ha fun 𝔭 h𝔭 ↦ by
      simp only [mulSheafSpec_of_mem h𝔭, oneSheafSpec_of_mem h𝔭]
      exact (cr 𝔭 h𝔭).1.2.1.2.2.2.1 (ha.1.1 𝔭 h𝔭),
    fun _ ha ↦ sheafSpec_ext (hmul ha h1) ha fun 𝔭 h𝔭 ↦ by
      simp only [mulSheafSpec_of_mem h𝔭, oneSheafSpec_of_mem h𝔭]
      exact (cr 𝔭 h𝔭).1.2.1.2.2.2.2 (ha.1.1 𝔭 h𝔭)⟩,
    fun _ _ _ ha hb hc ↦ sheafSpec_ext (hmul ha (hadd hb hc)) (hadd (hmul ha hb) (hmul ha hc))
      fun 𝔭 h𝔭 ↦ by
        simp only [mulSheafSpec_of_mem h𝔭, addSheafSpec_of_mem h𝔭]
        exact (cr 𝔭 h𝔭).1.2.2.1 (ha.1.1 𝔭 h𝔭) (hb.1.1 𝔭 h𝔭) (hc.1.1 𝔭 h𝔭),
    fun _ _ _ ha hb hc ↦ sheafSpec_ext (hmul (hadd ha hb) hc) (hadd (hmul ha hc) (hmul hb hc))
      fun 𝔭 h𝔭 ↦ by
        simp only [mulSheafSpec_of_mem h𝔭, addSheafSpec_of_mem h𝔭]
        exact (cr 𝔭 h𝔭).1.2.2.2 (ha.1.1 𝔭 h𝔭) (hb.1.1 𝔭 h𝔭) (hc.1.1 𝔭 h𝔭)⟩,
    fun _ _ ha hb ↦ sheafSpec_ext (hmul ha hb) (hmul hb ha) fun 𝔭 h𝔭 ↦ by
      simp only [mulSheafSpec_of_mem h𝔭]; exact (cr 𝔭 h𝔭).2 (ha.1.1 𝔭 h𝔭) (hb.1.1 𝔭 h𝔭)⟩

/-- Underlying carrier-set ring structure `IsRing` on `sheafSpec R add mul zero one U`. -/
theorem sheafSpec_isRing (hR : IsCommRing R add mul zero one)
    {U : Set (Set α)} (hU : isZariskiOpen R add mul zero one U) :
    IsRing (sheafSpec R add mul zero one U)
      (addSheafSpec R add mul zero U) (mulSheafSpec R add mul zero U)
      (zeroSheafSpec R add mul zero one U) (oneSheafSpec R add mul zero one U) :=
  (sheafSpec_isCommRing hR hU).1

/-- The canonical map `globalSectionOfElem` sending `r ∈ R` to `r / 1` over `specCarrier` is a
carrier-set ring homomorphism. -/
theorem isRingHom_globalSectionOfElem (hR : IsCommRing R add mul zero one) :
    IsRingHom (globalSectionOfElem R add mul zero one) R add mul zero one
      (sheafSpec R add mul zero one (specCarrier R add mul zero one))
      (addSheafSpec R add mul zero (specCarrier R add mul zero one))
      (mulSheafSpec R add mul zero (specCarrier R add mul zero one))
      (zeroSheafSpec R add mul zero one (specCarrier R add mul zero one))
      (oneSheafSpec R add mul zero one (specCarrier R add mul zero one)) := by
  have hS := (zariski_isTopSpace R add mul zero one).isOpen_carrier
  have hmem : ∀ {r : α}, r ∈ R → globalSectionOfElem R add mul zero one r ∈
      sheafSpec R add mul zero one (specCarrier R add mul zero one) :=
    fun hr ↦ constFracSection_mem_sheafSpec hS hr hR.1.2.1.1 fun _ h𝔮 ↦ h𝔮.one_notMem
  refine ⟨hR.1, sheafSpec_isRing hR hS, fun _ hr ↦ hmem hr, fun x y hx hy ↦ ?_, rfl,
    fun x y hx hy ↦ ?_, rfl⟩
  · refine sheafSpec_ext (hmem (hR.1.1.2.1 hx hy))
      (addSheafSpec_mem_sheafSpec hR hS (hmem hx) (hmem hy)) fun 𝔭 h𝔭 ↦ ?_
    have hone : one ∈ R \ 𝔭 := ⟨hR.1.2.1.1, h𝔭.one_notMem⟩
    simp only [globalSectionOfElem, constFracSection_of_mem h𝔭, addSheafSpec_of_mem h𝔭]
    rw [localRingAtAdd_frac h𝔭 hx hone hy hone,
      hR.1.2.1.2.2.2.2 hx, hR.1.2.1.2.2.2.2 hy, hR.1.2.1.2.2.2.2 hR.1.2.1.1]
  · refine sheafSpec_ext (hmem (hR.1.2.1.2.1 hx hy))
      (mulSheafSpec_mem_sheafSpec hR hS (hmem hx) (hmem hy)) fun 𝔭 h𝔭 ↦ ?_
    have hone : one ∈ R \ 𝔭 := ⟨hR.1.2.1.1, h𝔭.one_notMem⟩
    simp only [globalSectionOfElem, constFracSection_of_mem h𝔭, mulSheafSpec_of_mem h𝔭]
    rw [localRingAtMul_frac h𝔭 hx hone hy hone, hR.1.2.1.2.2.2.2 hR.1.2.1.1]

private lemma restrictSection_mem_sheafSpec {U V : Set (Set α)}
    (hV : isZariskiOpen R add mul zero one V) (hVU : V ⊆ U)
    {s : Set α → Set (α × α)} (hs : s ∈ sheafSpec R add mul zero one U) :
    restrictSection s V ∈ sheafSpec R add mul zero one V := by
  refine ⟨⟨fun 𝔭 h𝔭 ↦ restrictSection_of_mem h𝔭 ▸ hs.1.1 𝔭 (hVU h𝔭),
    fun _ h𝔭 ↦ restrictSection_of_notMem h𝔭⟩, fun 𝔭 h𝔭 ↦ ?_⟩
  obtain ⟨W, hW, _, h𝔭W, r, hr, f, hf, hfrac⟩ := hs.2 𝔭 (hVU h𝔭)
  refine ⟨W ∩ V, (zariski_isTopSpace R add mul zero one).isOpen_inter hW hV,
    Set.inter_subset_right, ⟨h𝔭W, h𝔭⟩, r, hr, f, hf, fun 𝔮 h𝔮 ↦ ⟨(hfrac 𝔮 h𝔮.1).1, ?_⟩⟩
  rw [restrictSection_of_mem h𝔮.2, (hfrac 𝔮 h𝔮.1).2]
private lemma restrictSection_eq_of_on {V : Set (Set α)} {f g : Set α → Set (α × α)}
    (hin : ∀ 𝔭 ∈ V, f 𝔭 = g 𝔭) (hout : ∀ 𝔭 ∉ V, g 𝔭 = ∅) : restrictSection f V = g :=
  funext fun 𝔭 ↦ by
    by_cases h : 𝔭 ∈ V
    · rw [restrictSection_of_mem h, hin 𝔭 h]
    · rw [restrictSection_of_notMem h, hout 𝔭 h]

/-- Over a carrier-set commutative ring, `sheafSpec` with `sheafSpecMorphisms` and pointwise ring
operations forms a presheaf of rings on `specCarrier` with the Zariski topology. -/
theorem sheafSpec_isPresheafOfRings (hR : IsCommRing R add mul zero one) :
    IsPresheafOfRings (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one) := by
  refine ⟨zariski_isTopSpace R add mul zero one, fun U V hU hV hVU ↦ ?_,
    sheafSpec_empty R add mul zero one,
    fun _ _ _ hs ↦ by
      rw [sheafSpecMorphisms_of_mem hs]; exact restrictSection_self_of_mem_piExtSection hs.1,
    fun _ _ _ _ _ hV _ hVU hWV hs ↦ by
      rw [sheafSpecMorphisms_of_mem hs, sheafSpecMorphisms_of_mem hs,
        sheafSpecMorphisms_of_mem (restrictSection_mem_sheafSpec hV hVU hs),
        restrictSection_comp_of_subset hWV]⟩
  refine ⟨sheafSpec_isRing hR hU, sheafSpec_isRing hR hV,
    fun _ hs ↦ by rw [sheafSpecMorphisms_of_mem hs]; exact restrictSection_mem_sheafSpec hV hVU hs,
    fun _ _ hx hy ↦ ?_, ?_, fun _ _ hx hy ↦ ?_, ?_⟩
  · rw [sheafSpecMorphisms_of_mem (addSheafSpec_mem_sheafSpec hR hU hx hy),
      sheafSpecMorphisms_of_mem hx, sheafSpecMorphisms_of_mem hy]
    exact restrictSection_eq_of_on (fun _ h ↦ by simp [h, hVU h]) fun _ h ↦ addSheafSpec_of_notMem h
  · rw [sheafSpecMorphisms_of_mem (zeroSheafSpec_mem_sheafSpec hR hU)]
    exact restrictSection_eq_of_on (fun _ h ↦ by simp [h, hVU h])
      fun _ h ↦ zeroSheafSpec_of_notMem h
  · rw [sheafSpecMorphisms_of_mem (mulSheafSpec_mem_sheafSpec hR hU hx hy),
      sheafSpecMorphisms_of_mem hx, sheafSpecMorphisms_of_mem hy]
    exact restrictSection_eq_of_on (fun _ h ↦ by simp [h, hVU h]) fun _ h ↦ mulSheafSpec_of_notMem h
  · rw [sheafSpecMorphisms_of_mem (oneSheafSpec_mem_sheafSpec hR hU)]
    exact restrictSection_eq_of_on (fun _ h ↦ by simp [h, hVU h]) fun _ h ↦ oneSheafSpec_of_notMem h

/-- The structure presheaf `sheafSpec` on `specCarrier R add mul zero one` is a sheaf of rings
(`lemma sheaf_spec_is_sheaf` in `article.tex`). -/
theorem sheafSpec_isSheaf (hR : IsCommRing R add mul zero one) :
    IsSheafOfRings (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one) := by
  refine ⟨sheafSpec_isPresheafOfRings hR, fun _ _ _ _ s hcov _ hs hzero ↦ ?_,
    fun ι U I V s hcov hmem hcompat ↦ ?_⟩
  · refine sheafSpec_ext hs (zeroSheafSpec_mem_sheafSpec hR hcov.2) fun 𝔭 h𝔭 ↦ ?_
    obtain ⟨i, hi, h𝔭i⟩ := Set.mem_iUnion₂.mp (hcov.1.2.1.subset_biUnion h𝔭)
    have hi_eq := congrFun (hzero i hi) 𝔭
    rw [sheafSpecMorphisms_of_mem hs, restrictSection_of_mem h𝔭i,
      zeroSheafSpec_of_mem h𝔭i] at hi_eq; rw [hi_eq, zeroSheafSpec_of_mem h𝔭]
  · classical
    let t : Set α → Set (α × α) := fun 𝔭 ↦ if hex : ∃ i ∈ I, 𝔭 ∈ V i then s hex.choose 𝔭 else ∅
    have ht_eq : ∀ {i : ι} (hi : i ∈ I) {𝔭 : Set α} (h𝔭i : 𝔭 ∈ V i), t 𝔭 = s i 𝔭 := by
      intro i hi 𝔭 h𝔭i; have hex : ∃ k ∈ I, 𝔭 ∈ V k := ⟨i, hi, h𝔭i⟩
      have hdite : t 𝔭 = s hex.choose 𝔭 := dite_eq_left_of_eq_true (eq_true hex)
      have h𝔭ki : 𝔭 ∈ V hex.choose ∩ V i := ⟨hex.choose_spec.2, h𝔭i⟩
      have hcomp := congrFun (hcompat hex.choose hex.choose_spec.1 i hi) 𝔭
      rw [sheafSpecMorphisms_of_mem (hmem hex.choose hex.choose_spec.1).2,
        sheafSpecMorphisms_of_mem (hmem i hi).2,
        restrictSection_of_mem h𝔭ki, restrictSection_of_mem h𝔭ki] at hcomp
      exact hdite.trans hcomp
    have ht_mem : t ∈ sheafSpec R add mul zero one U := by
      refine ⟨⟨fun 𝔭 h𝔭 ↦ ?_, fun 𝔭 h𝔭 ↦ dite_eq_right_of_eq_false
        (eq_false fun ⟨i, hi, h𝔭i⟩ ↦ h𝔭 ((hmem i hi).1 h𝔭i))⟩, fun 𝔭 h𝔭 ↦ ?_⟩
      · obtain ⟨i, hi, h𝔭i⟩ := Set.mem_iUnion₂.mp (hcov.1.2.1.subset_biUnion h𝔭)
        rw [ht_eq hi h𝔭i]; exact (hmem i hi).2.1.1 𝔭 h𝔭i
      · obtain ⟨i, hi, h𝔭i⟩ := Set.mem_iUnion₂.mp (hcov.1.2.1.subset_biUnion h𝔭)
        obtain ⟨W, hW, hWV, h𝔭W, r, hr, f, hf, hfrac⟩ := (hmem i hi).2.2 𝔭 h𝔭i
        refine ⟨W, hW, hWV.trans (hmem i hi).1, h𝔭W, r, hr, f, hf,
          fun 𝔮 h𝔮 ↦ ⟨(hfrac 𝔮 h𝔮).1, ?_⟩⟩
        rw [ht_eq hi (hWV h𝔮), (hfrac 𝔮 h𝔮).2]
    refine ⟨t, ht_mem, fun i hi ↦ ?_⟩; rw [sheafSpecMorphisms_of_mem ht_mem]
    refine sheafSpec_ext (restrictSection_mem_sheafSpec (hcov.1.2.2 i hi) (hmem i hi).1 ht_mem)
      (hmem i hi).2 fun 𝔭 h𝔭i ↦ by rw [restrictSection_of_mem h𝔭i, ht_eq hi h𝔭i]
end StructureSheafTheorems

/-! ### Concrete benchmark on `Spec ℤ` over the basic open set `D(2)` -/

section SpecIntBenchmark
private lemma int_isPrimeIdeal_two_or_three {p : ℤ} (hp : p = 2 ∨ p = 3) :
    IsPrimeIdeal (Set.univ : Set ℤ) {k : ℤ | p ∣ k} (· + ·) (· * ·) 0 1 := by
  have heq_prin : {k : ℤ | p ∣ k} = principalIdeal (Set.univ : Set ℤ) (· * ·) p := by
    ext k; simp only [Set.mem_ofPred_eq, mem_principalIdeal_iff, Set.mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, mul_comm]⟩, fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, mul_comm]⟩⟩
  refine ⟨isCommRing_univ ℤ, heq_prin ▸ isIdeal_principalIdeal (isCommRing_univ ℤ) (Set.mem_univ p),
    fun heq ↦ ?_, fun x y _ _ hxy ↦ ?_⟩
  · have h1 : (1 : ℤ) ∈ {k : ℤ | p ∣ k} := by rw [heq]; exact Set.mem_univ 1
    obtain ⟨c, hc⟩ := h1; rcases hp with rfl | rfl <;> omega
  · simp only [Set.mem_ofPred_eq, Int.dvd_iff_emod_eq_zero] at hxy ⊢
    rw [Int.mul_emod] at hxy; by_contra hnot; push Not at hnot
    have hp_pos : 0 < p := by rcases hp with rfl | rfl <;> omega
    have := Int.emod_lt_of_pos x hp_pos; have := Int.emod_nonneg x hp_pos.ne'
    have := Int.emod_lt_of_pos y hp_pos; have := Int.emod_nonneg y hp_pos.ne'
    rcases hp with rfl | rfl
    · rw [show x % 2 = 1 by omega, show y % 2 = 1 by omega] at hxy; omega
    · rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with hx' | hx' <;>
        rcases (by omega : y % 3 = 1 ∨ y % 3 = 2) with hy' | hy' <;> · rw [hx', hy'] at hxy; omega

/-- Concrete benchmark on `Spec ℤ`: the constant-fraction section `1 / 2` over `D(2)` belongs to
`sheafSpec`, is nonzero (`(3) ∈ D(2)` where `1 / 2 ≠ 0`), and vanishes to `∅` at `(2) ∉ D(2)`. -/
theorem int_basicOpen_two_constFrac_benchmark :
    let U2 := basicOpenCarrier (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1 2
    let sHalf := constFracSection (Set.univ : Set ℤ) (· + ·) (· * ·) 0 U2 1 2
    sHalf ∈ sheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1 U2 ∧
      {k : ℤ | (3 : ℤ) ∣ k} ∈ U2 ∧
      {k : ℤ | (2 : ℤ) ∣ k} ∈ specCarrier (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1 \ U2 ∧
      sHalf {k : ℤ | (2 : ℤ) ∣ k} = ∅ ∧
      sHalf ≠ zeroSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1 U2 := by
  dsimp only; set U2 := basicOpenCarrier (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1 2
  have hp2 := int_isPrimeIdeal_two_or_three (Or.inl rfl)
  have hp3 := int_isPrimeIdeal_two_or_three (Or.inr rfl)
  have hmem3 : {k : ℤ | (3 : ℤ) ∣ k} ∈ U2 := ⟨hp3, by simp⟩
  have hnot2 : {k : ℤ | (2 : ℤ) ∣ k} ∉ U2 := fun h ↦ h.2 ⟨1, by omega⟩
  refine ⟨constFracSection_basicOpenCarrier_mem_sheafSpec (isCommRing_univ ℤ)
      (Set.mem_univ 1) (Set.mem_univ 2),
    hmem3, ⟨hp2, hnot2⟩, constFracSection_of_notMem hnot2, fun heq ↦ ?_⟩
  have hval := congrFun heq {k : ℤ | (3 : ℤ) ∣ k}
  rw [constFracSection_of_mem hmem3, zeroSheafSpec_of_mem hmem3] at hval
  change locFrac (Set.univ : Set ℤ) (· + ·) (· * ·) 0 _ 1 2 =
    locFrac (Set.univ : Set ℤ) (· + ·) (· * ·) 0 _ 0 1 at hval
  obtain ⟨_, _, t, ht, htz⟩ := (locFrac_eq_iff (isCommRing_univ ℤ) hp3.isSubmonoid_diff
    (Set.mem_univ 1) ⟨Set.mem_univ 2, by simp⟩
    (Set.mem_univ 0) ⟨Set.mem_univ 1, by simp⟩).mp hval
  rw [subOn_univ] at htz; simp only [mul_one, mul_zero, sub_zero] at htz; exact ht.2 ⟨0, by omega⟩
end SpecIntBenchmark

end Papers.arxiv_2104_09366
