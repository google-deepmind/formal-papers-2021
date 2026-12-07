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

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2104_09366.CarrierAlgebra

/-!
# Carrier-Set Localizations and Local Rings at Prime Ideals

This module formalizes carrier-set localizations `S⁻¹ R` (`locCarrier`) and localizations
`R_I` at prime ideals (`localRingAtCarrier`) for `arXiv:2104.09366v3`, together with bundled
ring isomorphisms to Mathlib's `Localization` and `Localization.AtPrime` and proofs that `R_I`
is a carrier-set local ring.

## Main declarations

* `locRel`, `locFrac`, `locCarrier`, `locAdd`, `locMul`, `locZero`, `locOne`.
* `localRingAtCarrier`, `localRingAtFrac`, `localRingAtAdd`, `localRingAtMul`, `localRingAtNeg`,
  `localRingAtZero`, `localRingAtOne`.
* `locRel_refl`, `locRel_symm`, `locRel_trans`, `locFrac_eq_iff`, `locAdd_frac`, `locMul_frac`,
  `locCarrierEquivLocalization`, `loc_isCommRing`, `locRingEquivLocalization`,
  `localRingAt_isCommRing`, `localRingAtEquivAtPrime`, `localRingAt_isLocalCarrierRing`.

## Source correspondence

* `article.tex` lines 639–742, 1028–1030.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u

/-! ### Localizations of commutative rings and local rings at prime ideals -/

/-- Equivalence relation `(r, s) ~ (r', s')` on `R ×ˢ S` (`article.tex` lines 644–666). -/
noncomputable def locRel {α : Type u} (R : Set α) (add mul : α → α → α) (zero : α)
    (S : Set α) (x y : α × α) : Prop :=
  x ∈ R ×ˢ S ∧ y ∈ R ×ˢ S ∧
    ∃ s₁ ∈ S, mul s₁ (subOn R add zero (mul y.2 x.1) (mul x.2 y.1)) = zero

/-- Equivalence class `r / s` of `(r, s)` under `locRel` (`article.tex` line 670). -/
def locFrac {α : Type u} (R : Set α) (add mul : α → α → α) (zero : α)
    (S : Set α) (r s : α) : Set (α × α) := {y : α × α | locRel R add mul zero S (r, s) y}

/-- Carrier set `S⁻¹ R` of fraction classes (`article.tex` lines 689–691). -/
def locCarrier {α : Type u} (R : Set α) (add mul : α → α → α) (zero : α)
    (S : Set α) : Set (Set (α × α)) :=
  {C : Set (α × α) | ∃ r ∈ R, ∃ s ∈ S, C = locFrac R add mul zero S r s}

/-- Addition on `locCarrier R add mul zero S` (`article.tex` lines 649, 673–675). -/
noncomputable def locAdd {α : Type u} (R : Set α) (add mul : α → α → α) (zero : α)
    (S : Set α) (X Y : Set (α × α)) : Set (α × α) :=
  @dite (Set (α × α)) (X.Nonempty ∧ Y.Nonempty) (Classical.propDecidable _)
    (fun h ↦ let x := h.1.some; let y := h.2.some
      locFrac R add mul zero S (add (mul x.1 y.2) (mul y.1 x.2)) (mul x.2 y.2)) (fun _ ↦ ∅)

/-- Multiplication on `locCarrier R add mul zero S` (`article.tex` lines 653, 678–680). -/
noncomputable def locMul {α : Type u} (R : Set α) (add mul : α → α → α) (zero : α)
    (S : Set α) (X Y : Set (α × α)) : Set (α × α) :=
  @dite (Set (α × α)) (X.Nonempty ∧ Y.Nonempty) (Classical.propDecidable _)
    (fun h ↦ let x := h.1.some; let y := h.2.some
      locFrac R add mul zero S (mul x.1 y.1) (mul x.2 y.2)) (fun _ ↦ ∅)

/-- Additive identity `0 / 1` of `locCarrier` (`article.tex` lines 683–684). -/
def locZero {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (S : Set α) : Set (α × α) := locFrac R add mul zero S zero one

/-- Multiplicative identity `1 / 1` of `locCarrier` (`article.tex` lines 686–687). -/
def locOne {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (S : Set α) : Set (α × α) := locFrac R add mul zero S one one

/-- Carrier set of the local ring `R_I` at a prime ideal `I` (`article.tex` line 722). -/
def localRingAtCarrier {α : Type u} (R I : Set α) (add mul : α → α → α) (zero : α) :
    Set (Set (α × α)) := locCarrier R add mul zero (R \ I)

/-- Fraction `r / s` in `R_I` (`article.tex` line 722). -/
def localRingAtFrac {α : Type u} (R I : Set α) (add mul : α → α → α) (zero : α)
    (r s : α) : Set (α × α) := locFrac R add mul zero (R \ I) r s

/-- Addition in `R_I` (`article.tex` line 725). -/
noncomputable def localRingAtAdd {α : Type u} (R I : Set α) (add mul : α → α → α) (zero : α) :
    Set (α × α) → Set (α × α) → Set (α × α) := locAdd R add mul zero (R \ I)

/-- Multiplication in `R_I` (`article.tex` line 728). -/
noncomputable def localRingAtMul {α : Type u} (R I : Set α) (add mul : α → α → α) (zero : α) :
    Set (α × α) → Set (α × α) → Set (α × α) := locMul R add mul zero (R \ I)

/-- Negation in `R_I` (`article.tex` line 731). -/
noncomputable def localRingAtNeg {α : Type u} (R I : Set α) (add mul : α → α → α) (zero : α)
    (X : Set (α × α)) : Set (α × α) :=
  @dite (Set (α × α)) X.Nonempty (Classical.propDecidable _)
    (fun h ↦ let x := h.some; locFrac R add mul zero (R \ I) (negOn R add zero x.1) x.2)
    (fun _ ↦ ∅)

/-- Additive identity `0 / 1` of `R_I` (`article.tex` line 734). -/
def localRingAtZero {α : Type u} (R I : Set α) (add mul : α → α → α) (zero one : α) :
    Set (α × α) := locZero R add mul zero one (R \ I)

/-- Multiplicative identity `1 / 1` of `R_I` (`article.tex` line 737). -/
def localRingAtOne {α : Type u} (R I : Set α) (add mul : α → α → α) (zero one : α) :
    Set (α × α) := locOne R add mul zero one (R \ I)

section LocalizationAPI

variable {α : Type u} {R S : Set α} {add mul : α → α → α} {zero one : α}

private lemma loc_bridge_eq {R S : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {r₁ r₂ s₁ s₂ : α} (hr₁ : r₁ ∈ R) (hs₁ : s₁ ∈ S) (hr₂ : r₂ ∈ R) (hs₂ : s₂ ∈ S) :
    (∃ t ∈ S, mul t (subOn R add zero (mul s₂ r₁) (mul s₁ r₂)) = zero) ↔
      @Localization.mk ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1)
        ⟨r₁, hr₁⟩ ⟨⟨s₁, hS.2.1 hs₁⟩, hs₁⟩ =
      @Localization.mk ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1)
        ⟨r₂, hr₂⟩ ⟨⟨s₂, hS.2.1 hs₂⟩, hs₂⟩ := by
  have helper : ∀ {A : Type u} [_root_.CommRing A] (M : Submonoid A) (a b : A) (c d : M),
      Localization.mk a c = Localization.mk b d ↔ ∃ t ∈ M, (t : A) * (d * a - c * b) = 0 := by
    intro A _ M a b c d
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, t.2, ?_⟩, fun ⟨t, ht, hteq⟩ ↦ ⟨⟨t, ht⟩, ?_⟩⟩
    · have h1 : (t : A) * ((d : A) * a) = (t : A) * ((c : A) * b) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using ht
      rw [mul_sub, sub_eq_zero]; exact h1
    · have h1 : (t : A) * ((d : A) * a) = (t : A) * ((c : A) * b) := by
        rwa [mul_sub, sub_eq_zero] at hteq
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1
  rw [@helper ↥R hR.toCommRing (hS.toSubmonoid hR.1) ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    ⟨⟨s₁, hS.2.1 hs₁⟩, hs₁⟩ ⟨⟨s₂, hS.2.1 hs₂⟩, hs₂⟩]
  exact ⟨fun ⟨t, htS, hteq⟩ ↦ ⟨⟨t, hS.2.1 htS⟩, htS, Subtype.ext hteq⟩,
    fun ⟨t, htS, hteq⟩ ↦ ⟨t.1, htS, congrArg Subtype.val hteq⟩⟩

theorem locRel_refl (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {x : α × α} (hx : x ∈ R ×ˢ S) : locRel R add mul zero S x x := by
  refine ⟨hx, hx, one, hS.2.2.2, ?_⟩
  rw [hR.1.subOn_self (hR.1.2.1.2.1 (hS.2.1 hx.2) hx.1), hR.1.mul_zero (hS.2.1 hS.2.2.2)]

theorem locRel_symm (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {x y : α × α} (hxy : locRel R add mul zero S x y) : locRel R add mul zero S y x :=
  ⟨hxy.2.1, hxy.1, (loc_bridge_eq hR hS hxy.2.1.1 hxy.2.1.2 hxy.1.1 hxy.1.2).mpr
    ((loc_bridge_eq hR hS hxy.1.1 hxy.1.2 hxy.2.1.1 hxy.2.1.2).mp hxy.2.2).symm⟩

theorem locRel_trans (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {x y z : α × α} (hxy : locRel R add mul zero S x y) (hyz : locRel R add mul zero S y z) :
    locRel R add mul zero S x z :=
  ⟨hxy.1, hyz.2.1, (loc_bridge_eq hR hS hxy.1.1 hxy.1.2 hyz.2.1.1 hyz.2.1.2).mpr
    (((loc_bridge_eq hR hS hxy.1.1 hxy.1.2 hxy.2.1.1 hxy.2.1.2).mp hxy.2.2).trans
      ((loc_bridge_eq hR hS hyz.1.1 hyz.1.2 hyz.2.1.1 hyz.2.1.2).mp hyz.2.2))⟩

theorem locFrac_mem_locCarrier {r s : α} (hr : r ∈ R) (hs : s ∈ S) :
    locFrac R add mul zero S r s ∈ locCarrier R add mul zero S := ⟨r, hr, s, hs, rfl⟩

theorem locFrac_eq_iff (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {r₁ r₂ s₁ s₂ : α} (_hr₁ : r₁ ∈ R) (_hs₁ : s₁ ∈ S) (hr₂ : r₂ ∈ R) (hs₂ : s₂ ∈ S) :
    locFrac R add mul zero S r₁ s₁ = locFrac R add mul zero S r₂ s₂ ↔
      locRel R add mul zero S (r₁, s₁) (r₂, s₂) := by
  refine ⟨fun heq ↦ ?_, fun hrel ↦ Set.ext fun _ ↦
    ⟨fun h ↦ locRel_trans hR hS (locRel_symm hR hS hrel) h, fun h ↦ locRel_trans hR hS hrel h⟩⟩
  have hmem : (r₂, s₂) ∈ locFrac R add mul zero S r₂ s₂ := locRel_refl hR hS ⟨hr₂, hs₂⟩
  rwa [← heq] at hmem

theorem locFrac_eq_iff_mk {R S : Set α} {add mul : α → α → α} {zero one : α}
    (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {r₁ r₂ s₁ s₂ : α} (hr₁ : r₁ ∈ R) (hs₁ : s₁ ∈ S) (hr₂ : r₂ ∈ R) (hs₂ : s₂ ∈ S) :
    locFrac R add mul zero S r₁ s₁ = locFrac R add mul zero S r₂ s₂ ↔
      @Localization.mk ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1)
        ⟨r₁, hr₁⟩ ⟨⟨s₁, hS.2.1 hs₁⟩, hs₁⟩ =
      @Localization.mk ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1)
        ⟨r₂, hr₂⟩ ⟨⟨s₂, hS.2.1 hs₂⟩, hs₂⟩ := by
  rw [locFrac_eq_iff hR hS hr₁ hs₁ hr₂ hs₂, locRel]
  exact ⟨fun ⟨_, _, h⟩ ↦ (loc_bridge_eq hR hS hr₁ hs₁ hr₂ hs₂).mp h,
    fun h ↦ ⟨⟨hr₁, hs₁⟩, ⟨hr₂, hs₂⟩, (loc_bridge_eq hR hS hr₁ hs₁ hr₂ hs₂).mpr h⟩⟩

theorem locAdd_frac (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {r r' s s' : α} (hr : r ∈ R) (hs : s ∈ S) (hr' : r' ∈ R) (hs' : s' ∈ S) :
    locAdd R add mul zero S (locFrac R add mul zero S r s) (locFrac R add mul zero S r' s') =
      locFrac R add mul zero S (add (mul r s') (mul r' s)) (mul s s') := by
  have hne1 : (locFrac R add mul zero S r s).Nonempty := ⟨(r, s), locRel_refl hR hS ⟨hr, hs⟩⟩
  have hne2 : (locFrac R add mul zero S r' s').Nonempty :=
    ⟨(r', s'), locRel_refl hR hS ⟨hr', hs'⟩⟩
  rw [locAdd, dite_eq_left_of_eq_true (eq_true ⟨hne1, hne2⟩)]
  have hx := hne1.some_mem; have hy := hne2.some_mem
  refine (locFrac_eq_iff_mk hR hS (hR.1.1.2.1 (hR.1.2.1.2.1 hx.2.1.1 (hS.2.1 hy.2.1.2))
    (hR.1.2.1.2.1 hy.2.1.1 (hS.2.1 hx.2.1.2))) (hS.2.2.1 hx.2.1.2 hy.2.1.2)
    (hR.1.1.2.1 (hR.1.2.1.2.1 hr (hS.2.1 hs')) (hR.1.2.1.2.1 hr' (hS.2.1 hs)))
    (hS.2.2.1 hs hs')).mpr ?_
  have addCompat : ∀ {A : Type u} [_root_.CommRing A] (M : Submonoid A)
      (a₁ a₂ c₁ c₂ : A) (b₁ b₂ d₁ d₂ : M),
      Localization.mk a₁ b₁ = Localization.mk a₂ b₂ →
      Localization.mk c₁ d₁ = Localization.mk c₂ d₂ →
      Localization.mk (a₁ * d₁ + c₁ * b₁) (b₁ * d₁) =
        Localization.mk (a₂ * d₂ + c₂ * b₂) (b₂ * d₂) := by
    intro A _ M a₁ a₂ c₁ c₂ b₁ b₂ d₁ d₂ ha hc
    have hL : Localization.mk a₁ b₁ + Localization.mk c₁ d₁ =
        Localization.mk (a₁ * d₁ + c₁ * b₁) (b₁ * d₁) := by
      rw [Localization.add_mk, mul_comm (b₁ : A) c₁, mul_comm (d₁ : A) a₁, add_comm]
    have hR' : Localization.mk a₂ b₂ + Localization.mk c₂ d₂ =
        Localization.mk (a₂ * d₂ + c₂ * b₂) (b₂ * d₂) := by
      rw [Localization.add_mk, mul_comm (b₂ : A) c₂, mul_comm (d₂ : A) a₂, add_comm]
    rw [← hL, ← hR', ha, hc]
  exact @addCompat ↥R hR.toCommRing (hS.toSubmonoid hR.1) _ ⟨r, hr⟩ _ ⟨r', hr'⟩
    ⟨⟨hne1.some.2, hS.2.1 hx.2.1.2⟩, hx.2.1.2⟩ ⟨⟨s, hS.2.1 hs⟩, hs⟩
    ⟨⟨hne2.some.2, hS.2.1 hy.2.1.2⟩, hy.2.1.2⟩ ⟨⟨s', hS.2.1 hs'⟩, hs'⟩
    ((loc_bridge_eq hR hS hr hs hx.2.1.1 hx.2.1.2).mp hx.2.2).symm
    ((loc_bridge_eq hR hS hr' hs' hy.2.1.1 hy.2.1.2).mp hy.2.2).symm

theorem locMul_frac (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one)
    {r r' s s' : α} (hr : r ∈ R) (hs : s ∈ S) (hr' : r' ∈ R) (hs' : s' ∈ S) :
    locMul R add mul zero S (locFrac R add mul zero S r s) (locFrac R add mul zero S r' s') =
      locFrac R add mul zero S (mul r r') (mul s s') := by
  have hne1 : (locFrac R add mul zero S r s).Nonempty := ⟨(r, s), locRel_refl hR hS ⟨hr, hs⟩⟩
  have hne2 : (locFrac R add mul zero S r' s').Nonempty :=
    ⟨(r', s'), locRel_refl hR hS ⟨hr', hs'⟩⟩
  rw [locMul, dite_eq_left_of_eq_true (eq_true ⟨hne1, hne2⟩)]
  have hx := hne1.some_mem; have hy := hne2.some_mem
  refine (locFrac_eq_iff_mk hR hS (hR.1.2.1.2.1 hx.2.1.1 hy.2.1.1) (hS.2.2.1 hx.2.1.2 hy.2.1.2)
    (hR.1.2.1.2.1 hr hr') (hS.2.2.1 hs hs')).mpr ?_
  have mulCompat : ∀ {A : Type u} [_root_.CommRing A] (M : Submonoid A)
      (a₁ a₂ c₁ c₂ : A) (b₁ b₂ d₁ d₂ : M),
      Localization.mk a₁ b₁ = Localization.mk a₂ b₂ →
      Localization.mk c₁ d₁ = Localization.mk c₂ d₂ →
      Localization.mk (a₁ * c₁) (b₁ * d₁) = Localization.mk (a₂ * c₂) (b₂ * d₂) := by
    intro A _ M a₁ a₂ c₁ c₂ b₁ b₂ d₁ d₂ ha hc
    rw [← Localization.mk_mul, ← Localization.mk_mul, ha, hc]
  exact @mulCompat ↥R hR.toCommRing (hS.toSubmonoid hR.1) _ ⟨r, hr⟩ _ ⟨r', hr'⟩
    ⟨⟨hne1.some.2, hS.2.1 hx.2.1.2⟩, hx.2.1.2⟩ ⟨⟨s, hS.2.1 hs⟩, hs⟩
    ⟨⟨hne2.some.2, hS.2.1 hy.2.1.2⟩, hy.2.1.2⟩ ⟨⟨s', hS.2.1 hs'⟩, hs'⟩
    ((loc_bridge_eq hR hS hr hs hx.2.1.1 hx.2.1.2).mp hx.2.2).symm
    ((loc_bridge_eq hR hS hr' hs' hy.2.1.1 hy.2.1.2).mp hy.2.2).symm

/-- Canonical equivalence between `↥(locCarrier R add mul zero S)` and `Localization`. -/
noncomputable def locCarrierEquivLocalization (hR : IsCommRing R add mul zero one)
    (hS : IsSubmonoid S R mul one) :
    ↥(locCarrier R add mul zero S) ≃
      @Localization ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1) := by
  classical
  let toFun : ↥(locCarrier R add mul zero S) →
      @Localization ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1) := fun X ↦
    @Localization.mk ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1)
      ⟨X.2.choose, X.2.choose_spec.1⟩
      ⟨⟨X.2.choose_spec.2.choose, hS.2.1 X.2.choose_spec.2.choose_spec.1⟩,
        X.2.choose_spec.2.choose_spec.1⟩
  refine Equiv.ofBijective toFun ⟨fun X Y heq ↦ Subtype.ext ?_, fun q ↦ ?_⟩
  · have hfrac := (locFrac_eq_iff_mk hR hS X.2.choose_spec.1 X.2.choose_spec.2.choose_spec.1
      Y.2.choose_spec.1 Y.2.choose_spec.2.choose_spec.1).mpr heq
    rw [X.2.choose_spec.2.choose_spec.2, Y.2.choose_spec.2.choose_spec.2, hfrac]
  · have surj : ∀ {A : Type u} [_root_.CommRing A] (M : Submonoid A) (z : Localization M),
        ∃ a : A, ∃ b : M, z = Localization.mk a b := fun _ z ↦
      Localization.induction_on z fun ⟨a, b⟩ ↦ ⟨a, b, rfl⟩
    obtain ⟨r, s, rfl⟩ := @surj ↥R hR.toCommRing (hS.toSubmonoid hR.1) q
    refine ⟨⟨locFrac R add mul zero S r.1 s.1.1, locFrac_mem_locCarrier r.2 s.2⟩, ?_⟩
    set X : ↥(locCarrier R add mul zero S) :=
      ⟨locFrac R add mul zero S r.1 s.1.1, locFrac_mem_locCarrier r.2 s.2⟩
    exact (locFrac_eq_iff_mk hR hS X.2.choose_spec.1 X.2.choose_spec.2.choose_spec.1
      r.2 s.2).mp X.2.choose_spec.2.choose_spec.2.symm

/-- Canonical `CommRing` instance on `Localization M` for a `CommRing`. -/
@[instance_reducible]
noncomputable def localizationCommRing {A : Type u} [_root_.CommRing A] (M : Submonoid A) :
    _root_.CommRing (Localization M) := inferInstance

private lemma commRing_of_equiv {β L : Type u} {T : Set β} [_root_.CommRing L] (φ : ↥T ≃ L)
    {z o : β} (hzT : z ∈ T) (hoT : o ∈ T) {addT mulT : β → β → β}
    (hadd_mem : ∀ ⦃x y : β⦄, x ∈ T → y ∈ T → addT x y ∈ T)
    (hmul_mem : ∀ ⦃x y : β⦄, x ∈ T → y ∈ T → mulT x y ∈ T)
    (hz : φ ⟨z, hzT⟩ = 0) (ho : φ ⟨o, hoT⟩ = 1)
    (hadd : ∀ x y : ↥T, φ ⟨addT x.1 y.1, hadd_mem x.2 y.2⟩ = φ x + φ y)
    (hmul : ∀ x y : ↥T, φ ⟨mulT x.1 y.1, hmul_mem x.2 y.2⟩ = φ x * φ y) :
    IsCommRing T addT mulT z o := by
  have inj : ∀ {x y : β} (hx : x ∈ T) (hy : y ∈ T), φ ⟨x, hx⟩ = φ ⟨y, hy⟩ → x = y :=
    fun _ _ h ↦ congrArg Subtype.val (φ.injective h)
  have hadd' : ∀ {x y : β} (hx : x ∈ T) (hy : y ∈ T),
      φ ⟨addT x y, hadd_mem hx hy⟩ = φ ⟨x, hx⟩ + φ ⟨y, hy⟩ :=
    fun {x y} hx hy ↦ hadd ⟨x, hx⟩ ⟨y, hy⟩
  have hmul' : ∀ {x y : β} (hx : x ∈ T) (hy : y ∈ T),
      φ ⟨mulT x y, hmul_mem hx hy⟩ = φ ⟨x, hx⟩ * φ ⟨y, hy⟩ :=
    fun {x y} hx hy ↦ hmul ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨⟨⟨hzT, hadd_mem,
    fun a b c ha hb hc ↦ inj (hadd_mem (hadd_mem ha hb) hc) (hadd_mem ha (hadd_mem hb hc))
      (by rw [hadd' (hadd_mem ha hb) hc, hadd' ha hb, hadd' ha (hadd_mem hb hc),
        hadd' hb hc, add_assoc]),
    fun a b ha hb ↦ inj (hadd_mem ha hb) (hadd_mem hb ha)
      (by rw [hadd' ha hb, hadd' hb ha, add_comm]),
    fun a ha ↦ inj (hadd_mem hzT ha) ha (by rw [hadd' hzT ha, hz, zero_add]),
    fun a ha ↦ ⟨(φ.symm (-φ ⟨a, ha⟩)).1, (φ.symm (-φ ⟨a, ha⟩)).2,
      inj (hadd_mem ha (φ.symm (-φ ⟨a, ha⟩)).2) hzT (by rw [hadd' ha (φ.symm (-φ ⟨a, ha⟩)).2,
        Subtype.coe_eta, φ.apply_symm_apply, add_neg_cancel, hz])⟩⟩,
    ⟨hoT, hmul_mem,
    fun a b c ha hb hc ↦ inj (hmul_mem (hmul_mem ha hb) hc) (hmul_mem ha (hmul_mem hb hc))
      (by rw [hmul' (hmul_mem ha hb) hc, hmul' ha hb, hmul' ha (hmul_mem hb hc),
        hmul' hb hc, mul_assoc]),
    fun a ha ↦ inj (hmul_mem hoT ha) ha (by rw [hmul' hoT ha, ho, one_mul]),
    fun a ha ↦ inj (hmul_mem ha hoT) ha (by rw [hmul' ha hoT, ho, mul_one])⟩,
    fun a b c ha hb hc ↦ inj (hmul_mem ha (hadd_mem hb hc))
      (hadd_mem (hmul_mem ha hb) (hmul_mem ha hc))
      (by rw [hmul' ha (hadd_mem hb hc), hadd' hb hc, hadd' (hmul_mem ha hb) (hmul_mem ha hc),
        hmul' ha hb, hmul' ha hc, mul_add]),
    fun a b c ha hb hc ↦ inj (hmul_mem (hadd_mem ha hb) hc)
      (hadd_mem (hmul_mem ha hc) (hmul_mem hb hc))
      (by rw [hmul' (hadd_mem ha hb) hc, hadd' ha hb, hadd' (hmul_mem ha hc) (hmul_mem hb hc),
        hmul' ha hc, hmul' hb hc, add_mul])⟩,
    fun a b ha hb ↦ inj (hmul_mem ha hb) (hmul_mem hb ha)
      (by rw [hmul' ha hb, hmul' hb ha, mul_comm])⟩

lemma locCarrier_add_mem (hR : IsCommRing R add mul zero one)
    (hS : IsSubmonoid S R mul one) {X Y : Set (α × α)}
    (hX : X ∈ locCarrier R add mul zero S) (hY : Y ∈ locCarrier R add mul zero S) :
    locAdd R add mul zero S X Y ∈ locCarrier R add mul zero S := by
  rcases hX with ⟨r, hr, s, hs, rfl⟩; rcases hY with ⟨r', hr', s', hs', rfl⟩
  rw [locAdd_frac hR hS hr hs hr' hs']
  exact locFrac_mem_locCarrier (hR.1.1.2.1 (hR.1.2.1.2.1 hr (hS.2.1 hs'))
    (hR.1.2.1.2.1 hr' (hS.2.1 hs))) (hS.2.2.1 hs hs')

lemma locCarrier_mul_mem (hR : IsCommRing R add mul zero one)
    (hS : IsSubmonoid S R mul one) {X Y : Set (α × α)}
    (hX : X ∈ locCarrier R add mul zero S) (hY : Y ∈ locCarrier R add mul zero S) :
    locMul R add mul zero S X Y ∈ locCarrier R add mul zero S := by
  rcases hX with ⟨r, hr, s, hs, rfl⟩; rcases hY with ⟨r', hr', s', hs', rfl⟩
  rw [locMul_frac hR hS hr hs hr' hs']
  exact locFrac_mem_locCarrier (hR.1.2.1.2.1 hr hr') (hS.2.2.1 hs hs')

private lemma locCarrierEquiv_spec (hR : IsCommRing R add mul zero one)
    (hS : IsSubmonoid S R mul one) :
    let e := locCarrierEquivLocalization hR hS
    let cr := @localizationCommRing ↥R hR.toCommRing (hS.toSubmonoid hR.1)
    e ⟨locZero R add mul zero one S, locFrac_mem_locCarrier hR.1.1.1 hS.2.2.2⟩ =
      @Zero.zero _ cr.toZero ∧
    e ⟨locOne R add mul zero one S, locFrac_mem_locCarrier hR.1.2.1.1 hS.2.2.2⟩ =
      @One.one _ cr.toOne ∧
    (∀ X Y : ↥(locCarrier R add mul zero S),
      e ⟨locAdd R add mul zero S X.1 Y.1, locCarrier_add_mem hR hS X.2 Y.2⟩ =
        @HAdd.hAdd _ _ _ (@instHAdd _ cr.toAdd) (e X) (e Y)) ∧
    (∀ X Y : ↥(locCarrier R add mul zero S),
      e ⟨locMul R add mul zero S X.1 Y.1, locCarrier_mul_mem hR hS X.2 Y.2⟩ =
        @HMul.hMul _ _ _ (@instHMul _ cr.toMul) (e X) (e Y)) := by
  have helper : ∀ {A : Type u} [instA : _root_.CommRing A] (M : Submonoid A),
      (@Localization.mk A _ M 0 1 = @Zero.zero _ (@localizationCommRing A instA M).toZero) ∧
      (@Localization.mk A _ M 1 1 = @One.one _ (@localizationCommRing A instA M).toOne) ∧
      (∀ (a c : A) (b d : M), @Localization.mk A _ M (a * d + c * b) (b * d) =
        @HAdd.hAdd _ _ _ (@instHAdd _ (@localizationCommRing A instA M).toAdd)
          (@Localization.mk A _ M a b) (@Localization.mk A _ M c d)) ∧
      (∀ (a c : A) (b d : M), @Localization.mk A _ M (a * c) (b * d) =
        @HMul.hMul _ _ _ (@instHMul _ (@localizationCommRing A instA M).toMul)
          (@Localization.mk A _ M a b) (@Localization.mk A _ M c d)) := by
    intro A _ M
    refine ⟨Localization.mk_zero 1, Localization.mk_one, ?_,
      fun a c b d ↦ (Localization.mk_mul a c b d).symm⟩
    intro a c b d; rw [Localization.add_mk, mul_comm (b : A) c, mul_comm (d : A) a, add_comm]
  obtain ⟨h0, h1, hadd, hmul⟩ := @helper ↥R hR.toCommRing (hS.toSubmonoid hR.1)
  let e := locCarrierEquivLocalization hR hS
  have e_frac : ∀ {r s : α} (hr : r ∈ R) (hs : s ∈ S),
      e ⟨locFrac R add mul zero S r s, locFrac_mem_locCarrier hr hs⟩ =
        @Localization.mk ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1)
          ⟨r, hr⟩ ⟨⟨s, hS.2.1 hs⟩, hs⟩ := fun hr hs ↦
    (locFrac_eq_iff_mk hR hS (locFrac_mem_locCarrier hr hs).choose_spec.1
      (locFrac_mem_locCarrier hr hs).choose_spec.2.choose_spec.1 hr hs).mp
      (locFrac_mem_locCarrier hr hs).choose_spec.2.choose_spec.2.symm
  refine ⟨(e_frac hR.1.1.1 hS.2.2.2).trans h0, (e_frac hR.1.2.1.1 hS.2.2.2).trans h1, ?_, ?_⟩
  · rintro ⟨X, r, hr, s, hs, rfl⟩ ⟨Y, r', hr', s', hs', rfl⟩
    rw [e_frac hr hs, e_frac hr' hs',
      show (⟨locAdd R add mul zero S (locFrac R add mul zero S r s)
        (locFrac R add mul zero S r' s'), _⟩ : ↥(locCarrier R add mul zero S)) =
        ⟨locFrac R add mul zero S (add (mul r s') (mul r' s)) (mul s s'),
          locFrac_mem_locCarrier (hR.1.1.2.1 (hR.1.2.1.2.1 hr (hS.2.1 hs'))
            (hR.1.2.1.2.1 hr' (hS.2.1 hs))) (hS.2.2.1 hs hs')⟩ from
        Subtype.ext (locAdd_frac hR hS hr hs hr' hs'), e_frac _ (hS.2.2.1 hs hs')]
    exact hadd ⟨r, hr⟩ ⟨r', hr'⟩ ⟨⟨s, hS.2.1 hs⟩, hs⟩ ⟨⟨s', hS.2.1 hs'⟩, hs'⟩
  · rintro ⟨X, r, hr, s, hs, rfl⟩ ⟨Y, r', hr', s', hs', rfl⟩
    rw [e_frac hr hs, e_frac hr' hs',
      show (⟨locMul R add mul zero S (locFrac R add mul zero S r s)
        (locFrac R add mul zero S r' s'), _⟩ : ↥(locCarrier R add mul zero S)) =
        ⟨locFrac R add mul zero S (mul r r') (mul s s'),
          locFrac_mem_locCarrier (hR.1.2.1.2.1 hr hr') (hS.2.2.1 hs hs')⟩ from
        Subtype.ext (locMul_frac hR hS hr hs hr' hs'), e_frac _ (hS.2.2.1 hs hs')]
    exact hmul ⟨r, hr⟩ ⟨r', hr'⟩ ⟨⟨s, hS.2.1 hs⟩, hs⟩ ⟨⟨s', hS.2.1 hs'⟩, hs'⟩

/-- The localization `locCarrier R add mul zero S` is a carrier-set commutative ring
(`article.tex` line 694). -/
theorem loc_isCommRing (hR : IsCommRing R add mul zero one) (hS : IsSubmonoid S R mul one) :
    IsCommRing (locCarrier R add mul zero S) (locAdd R add mul zero S) (locMul R add mul zero S)
      (locZero R add mul zero one S) (locOne R add mul zero one S) := by
  obtain ⟨h0, h1, hadd, hmul⟩ := locCarrierEquiv_spec hR hS
  exact @commRing_of_equiv (Set (α × α)) _ (locCarrier R add mul zero S)
    (@localizationCommRing ↥R hR.toCommRing (hS.toSubmonoid hR.1))
    (locCarrierEquivLocalization hR hS) _ _
    (locFrac_mem_locCarrier hR.1.1.1 hS.2.2.2) (locFrac_mem_locCarrier hR.1.2.1.1 hS.2.2.2) _ _
    (fun _ _ ha hb ↦ locCarrier_add_mem hR hS ha hb)
    (fun _ _ ha hb ↦ locCarrier_mul_mem hR hS ha hb) h0 h1 hadd hmul

/-- Canonical bundled ring isomorphism between `↥(locCarrier R add mul zero S)` and Mathlib's
`Localization (hS.toSubmonoid hR.1)`. -/
noncomputable def locRingEquivLocalization (hR : IsCommRing R add mul zero one)
    (hS : IsSubmonoid S R mul one) :
    @RingEquiv ↥(locCarrier R add mul zero S)
      (@Localization ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1))
      (loc_isCommRing hR hS).toCommRing.toMul
      (@localizationCommRing ↥R hR.toCommRing (hS.toSubmonoid hR.1)).toMul
      (loc_isCommRing hR hS).toCommRing.toAdd
      (@localizationCommRing ↥R hR.toCommRing (hS.toSubmonoid hR.1)).toAdd :=
  @RingEquiv.mk ↥(locCarrier R add mul zero S)
    (@Localization ↥R hR.toCommRing.toCommMonoid (hS.toSubmonoid hR.1))
    (loc_isCommRing hR hS).toCommRing.toMul
    (@localizationCommRing ↥R hR.toCommRing (hS.toSubmonoid hR.1)).toMul
    (loc_isCommRing hR hS).toCommRing.toAdd
    (@localizationCommRing ↥R hR.toCommRing (hS.toSubmonoid hR.1)).toAdd
    (locCarrierEquivLocalization hR hS)
    (by exact (locCarrierEquiv_spec hR hS).2.2.2)
    (by exact (locCarrierEquiv_spec hR hS).2.2.1)

/-- For a prime ideal `I` of `R`, the localization `R_I` is a carrier-set commutative ring. -/
theorem localRingAt_isCommRing {I : Set α} (hI : IsPrimeIdeal R I add mul zero one) :
    IsCommRing (localRingAtCarrier R I add mul zero) (localRingAtAdd R I add mul zero)
      (localRingAtMul R I add mul zero) (localRingAtZero R I add mul zero one)
      (localRingAtOne R I add mul zero one) :=
  loc_isCommRing hI.1 hI.isSubmonoid_diff

/-- Canonical bundled ring isomorphism between `↥(localRingAtCarrier R I add mul zero)` and
Mathlib's `Localization.AtPrime hI.2.1.toIdeal`. -/
noncomputable def localRingAtEquivAtPrime {I : Set α}
    (hI : IsPrimeIdeal R I add mul zero one) :
    @RingEquiv ↥(localRingAtCarrier R I add mul zero)
      (@Localization.AtPrime ↥R hI.1.toCommRing.toCommSemiring hI.2.1.toIdeal
        ((isPrimeIdeal_iff_isPrime hI.1).mp hI).2)
      (localRingAt_isCommRing hI).toCommRing.toMul
      (@localizationCommRing ↥R hI.1.toCommRing
        (@Ideal.primeCompl ↥R hI.1.toCommRing.toSemiring hI.2.1.toIdeal
          ((isPrimeIdeal_iff_isPrime hI.1).mp hI).2)).toMul
      (localRingAt_isCommRing hI).toCommRing.toAdd
      (@localizationCommRing ↥R hI.1.toCommRing
        (@Ideal.primeCompl ↥R hI.1.toCommRing.toSemiring hI.2.1.toIdeal
          ((isPrimeIdeal_iff_isPrime hI.1).mp hI).2)).toAdd := by
  have hsub : hI.isSubmonoid_diff.toSubmonoid hI.1.1 =
      @Ideal.primeCompl ↥R hI.1.toCommRing.toSemiring hI.2.1.toIdeal
        ((isPrimeIdeal_iff_isPrime hI.1).mp hI).2 := by
    have extSub : ∀ {A : Type u} [_root_.CommRing A] (M₁ M₂ : Submonoid A),
        (∀ x : A, x ∈ M₁ ↔ x ∈ M₂) → M₁ = M₂ := fun _ _ h ↦ SetLike.ext h
    exact @extSub ↥R hI.1.toCommRing _ _ fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
  have transEq : ∀ {A X : Type u} [instA : _root_.CommRing A] [_root_.Ring X]
      {M₁ M₂ : Submonoid A} (hM : M₁ = M₂),
      @RingEquiv X (Localization M₁) _ (@localizationCommRing A instA M₁).toMul
        _ (@localizationCommRing A instA M₁).toAdd →
      @RingEquiv X (Localization M₂) _ (@localizationCommRing A instA M₂).toMul
        _ (@localizationCommRing A instA M₂).toAdd := by
    rintro A X _ _ M₁ _ rfl e; exact e
  exact @transEq ↥R ↥(localRingAtCarrier R I add mul zero) hI.1.toCommRing
    (localRingAt_isCommRing hI).1.toRing _ _ hsub
    (locRingEquivLocalization hI.1 hI.isSubmonoid_diff)

/-- For a prime ideal `I` of `R`, the local ring `R_I` is a carrier-set local ring
(`article.tex` lines 1028–1030). -/
theorem localRingAt_isLocalCarrierRing {I : Set α} (hI : IsPrimeIdeal R I add mul zero one) :
    IsLocalCarrierRing (localRingAtCarrier R I add mul zero) (localRingAtAdd R I add mul zero)
      (localRingAtMul R I add mul zero) (localRingAtZero R I add mul zero one)
      (localRingAtOne R I add mul zero one) := by
  refine isLocalCarrierRing_iff_isLocalRing.mpr ⟨(localRingAt_isCommRing hI).1, ?_⟩
  have hp : @Ideal.IsPrime ↥R hI.1.toCommRing.toSemiring hI.2.1.toIdeal :=
    ((isPrimeIdeal_iff_isPrime hI.1).mp hI).2
  have helper : ∀ {A : Type u} [instA : _root_.CommRing A] (P : Ideal A) [P.IsPrime]
      {X : Type u} [_root_.Ring X]
      (e : @RingEquiv X (Localization.AtPrime P) _
        (@localizationCommRing A instA P.primeCompl).toMul
        _ (@localizationCommRing A instA P.primeCompl).toAdd),
      _root_.IsLocalRing X := by
    intro A _ P _ X _ e
    have : _root_.IsLocalRing (Localization.AtPrime P) := Localization.AtPrime.isLocalRing P
    exact e.symm.isLocalRing
  exact @helper ↥R hI.1.toCommRing hI.2.1.toIdeal hp _ (localRingAt_isCommRing hI).1.toRing
    (localRingAtEquivAtPrime hI)

end LocalizationAPI

end Papers.arxiv_2104_09366
