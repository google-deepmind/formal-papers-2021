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

public import Papers.arxiv_2103_02995.BenoisAlgorithm

/-!
# Section 4 (Parts 3 & 4): Partial Free Reduction Closure, Adjan Refinement, and O'Hare Monoid

Formalizes the second half of Section 4 (L1772–2142) of Gray and Ruškuc,
*On groups of units of special and one-relator inverse monoids* (`arXiv:2103.02995v2`):

## Main declarations

- **Partial free reduction closure and comparison with Adjan's algorithm** (L1772–2006):
  - `benoisSclo`, `mk_mem_rightUnits_of_mem_benoisSclo`, `isRegular_benoisSclo`
    (Remark 4.6, L1796–1803), `benoisU`, `benoisUSubmonoid`;
  - `benoisU_prefix_mem_benoisV` (Lemma 4.7),
    `rewriteStep_freeGroupCancelRel_mul_split` (Lemma 4.9),
    `rewritesTo_freeGroupCancelRel_mul_split` (Corollary 4.10),
    `benoisSclo_prefix_closed` (Lemma 4.11),
    `benoisSclo_mul` (Lemma 4.12),
    `mem_benoisU_of_mem` (Lemma 4.13),
    `wordInv_mem_benoisU` (Lemma 4.14),
    `benoisU_mul` (Lemma 4.15),
    `benoisU_of_rewritesTo` (Lemma 4.16),
    `hasPropertyA_benoisUSubmonoid` (Lemma 4.17);
  - `adjanClosure_le_benoisUSubmonoid`, `benois_refines_adjan_prefix`, and
    `benoisDecompose_refines_adjan` (Theorem 4.5, L1772–1774, L1989–2006).
- **`i`-overlap-freeness and the O'Hare monoid** (L2010–2142):
  - `IsIOverlapFree`, `benoisPieceSet`, `benoisPieceSet_subset_benoisU_of_isReduced`,
    `isIOverlapFree_benoisPieceSet_of_isReduced` (Remark 4.20, L2027–2039);
  - `ohareA`, `ohareB`, `ohareC`, `ohareD`, `ohareAlpha`, `ohareBeta`, `ohareGamma`, `ohareDelta`,
    `ohareRel`, `ohareRelSet`, `isOverlapFree_ohareRelSet`, `adjanCode_ohareRelSet`,
    `ohare_benois_prefixes_mem_benoisV`, `ohareToBicyclic`, `surjective_ohareToBicyclic`,
    `ohare_minPieces`, `isUnit_ohare_pieces`, and `ohare_benoisDecompose`
    (Example 4.21, L2041–2142).

Every declaration in this module is proved under standard Lean axioms only.

## Source correspondence

- Theorem 4.5 and Lemmas 4.7, 4.9–4.17 (L1772–2006):
  `benoisU_prefix_mem_benoisV` through `benoisDecompose_refines_adjan`.
- Remark 4.20 (L2027–2039): `isIOverlapFree_benoisPieceSet_of_isReduced`.
- Example 4.21 (L2041–2142): `isOverlapFree_ohareRelSet`, `adjanCode_ohareRelSet`,
  `ohare_benois_prefixes_mem_benoisV`, `ohareToBicyclic`, `surjective_ohareToBicyclic`,
  `ohare_minPieces`, `ohare_benoisDecompose`.
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib

universe u

private local instance instDecidableEqFreeMonoidBenoisClosure {β : Type*} [DecidableEq β] :
    DecidableEq (FreeMonoid β) :=
  FreeMonoid.toListEquiv.decidableEq

/-! ## 3. Partial Free Reduction Closure and Refinement of Adjan's Algorithm -/

/-- Closure `S(Σ) = cancelClosure (Σ^*)` of `Submonoid.closure (benoisSigma Q)` under partial free
reductions `x x⁻¹ → 1` and `x⁻¹ x → 1`. -/
def benoisSclo {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    Set (FreeMonoid (α × Bool)) :=
  FreeMonoid.cancelClosure (Submonoid.closure (benoisSigma Q) : Set (FreeMonoid (α × Bool)))

/-- Definitional unfolding of `benoisSclo`. -/
theorem benoisSclo_def {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    benoisSclo Q =
      FreeMonoid.cancelClosure
        (Submonoid.closure (benoisSigma Q) : Set (FreeMonoid (α × Bool))) := by
  rfl

/-- Membership characterization for `benoisSclo`. -/
@[simp] theorem mem_benoisSclo_iff {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {w : FreeMonoid (α × Bool)} :
    w ∈ benoisSclo Q ↔
      ∃ u ∈ Submonoid.closure (benoisSigma Q),
        FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) u w := by
  simp only [benoisSclo_def, FreeMonoid.mem_cancelClosure_iff, SetLike.mem_coe]

/-- Every word in `benoisSclo Q` represents a right-invertible element of
`SpecialInverseMonoid Q`. -/
theorem mk_mem_rightUnits_of_mem_benoisSclo {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {w : FreeMonoid (α × Bool)} (hw : w ∈ benoisSclo Q) :
    SpecialInverseMonoid.mkWord Q w ∈ Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) := by
  rcases mem_benoisSclo_iff.mp hw with ⟨u, hu, huw⟩
  have hu_right : FreeInverseMonoid.evalSignedWord (SpecialInverseMonoid.of Q) u ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) := by
    rw [SpecialInverseMonoid.evalSignedWord_of]
    exact mk_mem_rightUnits_of_mem_closure_benoisSigma hu
  have heq := InverseMonoid.evalSignedWord_eq_of_rewritesTo_freeGroupCancelRel
    (SpecialInverseMonoid.of Q) hu_right huw
  rw [SpecialInverseMonoid.evalSignedWord_of, SpecialInverseMonoid.evalSignedWord_of] at heq
  rw [SpecialInverseMonoid.evalSignedWord_of] at hu_right
  exact heq ▸ hu_right

/-- For any finite presentation `R`, the partial free-reduction closure `benoisSclo {w | w ∈ R}` is
a regular language over `α × Bool`. -/
theorem isRegular_benoisSclo {α : Type u}
    (R : List (FreeMonoid (α × Bool))) :
    Language.IsRegular
      ({l : List (α × Bool) | FreeMonoid.ofList l ∈ benoisSclo {w | w ∈ R}} :
        Language (α × Bool)) := by
  classical
  simp only [benoisSclo_def, ← coe_benoisSigmaList R]
  exact FreeMonoid.isRegular_cancelClosure_submonoid_closure (benoisSigmaList R)

/-- Symmetrized subset `U = {β ∈ S(Σ) | β⁻¹ ∈ S(Σ)}` of `benoisSclo Q`. -/
def benoisU {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    Set (FreeMonoid (α × Bool)) :=
  {w | w ∈ benoisSclo Q ∧ FreeMonoid.wordInv w ∈ benoisSclo Q}

/-- Definitional unfolding of `benoisU`. -/
theorem benoisU_def {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    benoisU Q = {w | w ∈ benoisSclo Q ∧ FreeMonoid.wordInv w ∈ benoisSclo Q} := by
  rfl

/-- Membership characterization for `benoisU`. -/
@[simp] theorem mem_benoisU_iff {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {w : FreeMonoid (α × Bool)} :
    w ∈ benoisU Q ↔ w ∈ benoisSclo Q ∧ FreeMonoid.wordInv w ∈ benoisSclo Q := by
  rw [benoisU_def]
  rfl

/-- Every word `u ∈ benoisU Q` represents an invertible element of `SpecialInverseMonoid Q`. -/
theorem isUnit_mk_of_mem_benoisU {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {u : FreeMonoid (α × Bool)} (hu : u ∈ benoisU Q) :
    IsUnit (SpecialInverseMonoid.mkWord Q u) := by
  have hright : SpecialInverseMonoid.mkWord Q u ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) :=
    mk_mem_rightUnits_of_mem_benoisSclo hu.1
  have hinv_right : star (SpecialInverseMonoid.mkWord Q u) ∈
      Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q) := by
    rw [← SpecialInverseMonoid.mkWord_wordInv]
    exact mk_mem_rightUnits_of_mem_benoisSclo hu.2
  have hmul_right : SpecialInverseMonoid.mkWord Q u * star (SpecialInverseMonoid.mkWord Q u) = 1 :=
    Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hright
  have hmul_left :
      star (SpecialInverseMonoid.mkWord Q u) * SpecialInverseMonoid.mkWord Q u = 1 := by
    simpa only [star_star] using
      Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp hinv_right
  exact
    ⟨⟨SpecialInverseMonoid.mkWord Q u, star (SpecialInverseMonoid.mkWord Q u),
        hmul_right, hmul_left⟩,
      rfl⟩

/-- If `p` is a prefix of a relator `r ∈ Q` and `p ∈ benoisU Q`, then `(toFreeGroup p)⁻¹` lies in
`benoisV Q` (so `p` is marked as an invertible prefix by the Benois algorithm). -/
theorem benoisU_prefix_mem_benoisV {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {r p : FreeMonoid (α × Bool)} (_hr : r ∈ Q) (_hp_pref : p.toList <+: r.toList)
    (hpU : p ∈ benoisU Q) :
    (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV Q := by
  classical
  have hpinv : FreeMonoid.wordInv p ∈ benoisSclo Q := hpU.2
  have htoWord : FreeMonoid.ofList (FreeMonoid.toFreeGroup (FreeMonoid.wordInv p)).toWord ∈
      FreeMonoid.cancelClosure (Submonoid.closure (benoisSigma Q) : Set _) :=
    FreeMonoid.mem_cancelClosure_of_rewritesTo hpinv
      (FreeMonoid.rewritesTo_freeGroupCancelRel_toWord (FreeMonoid.wordInv p))
  have hmemV : FreeMonoid.toFreeGroup (FreeMonoid.wordInv p) ∈ benoisV Q := by
    rw [benoisV_def]
    exact FreeMonoid.toFreeGroup_mem_submonoid_iff_mem_cancelClosure.mpr htoWord
  rwa [FreeMonoid.toFreeGroup_wordInv] at hmemV

/-- Splitting a single free-group cancellation step `γ → δ` across a product `δ = δ₁ * δ₂`. -/
theorem rewriteStep_freeGroupCancelRel_mul_split {α : Type u}
    {γ δ δ₁ δ₂ : FreeMonoid (α × Bool)}
    (hstep : FreeMonoid.RewriteStep (FreeMonoid.freeGroupCancelRel α) γ δ)
    (hδ : δ = δ₁ * δ₂) :
    ∃ γ₁ γ₂ : FreeMonoid (α × Bool),
      γ = γ₁ * γ₂ ∧
        FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) γ₁ δ₁ ∧
        FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) γ₂ δ₂ := by
  rcases FreeMonoid.rewriteStep_iff.mp hstep with ⟨p, q, l, r, hlr, rfl, hδ_eq⟩
  rcases FreeMonoid.freeGroupCancelRel_iff.mp hlr with ⟨rfl, x, rfl⟩
  rw [mul_one] at hδ_eq
  have hlist : p.toList ++ q.toList = δ₁.toList ++ δ₂.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList (hδ_eq.symm.trans hδ)
  rcases List.append_eq_append_iff.mp hlist with ⟨μ, hδ₁, hq⟩ | ⟨μ, hp, hδ₂⟩
  · let m := FreeMonoid.ofList μ
    have hδ₁_eq : δ₁ = p * m := FreeMonoid.ext (by simpa [m, FreeMonoid.toList_mul] using hδ₁)
    have hq_eq : q = m * δ₂ := FreeMonoid.ext (by simpa [m, FreeMonoid.toList_mul] using hq)
    refine ⟨p * (FreeMonoid.of x * FreeMonoid.of (FreeMonoid.signedInv x)) * m, δ₂, ?_, ?_,
      .refl δ₂⟩
    · simp [hq_eq, mul_assoc]
    · refine FreeMonoid.RewritesTo.single ⟨p, m, _, 1, FreeMonoid.freeGroupCancelRel_of x, rfl, ?_⟩
      simp [hδ₁_eq]
  · let m := FreeMonoid.ofList μ
    have hp_eq : p = δ₁ * m := FreeMonoid.ext (by simpa [m, FreeMonoid.toList_mul] using hp)
    have hδ₂_eq : δ₂ = m * q := FreeMonoid.ext (by simpa [m, FreeMonoid.toList_mul] using hδ₂)
    refine ⟨δ₁, m * (FreeMonoid.of x * FreeMonoid.of (FreeMonoid.signedInv x)) * q, ?_, .refl δ₁,
      ?_⟩
    · simp [hp_eq, mul_assoc]
    · refine FreeMonoid.RewritesTo.single ⟨m, q, _, 1, FreeMonoid.freeGroupCancelRel_of x, rfl, ?_⟩
      simp [hδ₂_eq]

/-- Splitting a multi-step partial free reduction `γ →* δ` across a product `δ = δ₁ * δ₂`. -/
theorem rewritesTo_freeGroupCancelRel_mul_split {α : Type u}
    {γ δ δ₁ δ₂ : FreeMonoid (α × Bool)}
    (hred : FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) γ δ)
    (hδ : δ = δ₁ * δ₂) :
    ∃ γ₁ γ₂ : FreeMonoid (α × Bool),
      γ = γ₁ * γ₂ ∧
        FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) γ₁ δ₁ ∧
        FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) γ₂ δ₂ := by
  rw [FreeMonoid.rewritesTo_iff_reflTransGen] at hred
  induction hred generalizing δ₁ δ₂ with
  | refl => exact ⟨δ₁, δ₂, hδ, .refl δ₁, .refl δ₂⟩
  | tail _ hstep ih =>
    obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := rewriteStep_freeGroupCancelRel_mul_split hstep hδ
    obtain ⟨γ₁, γ₂, hγ, hγ₁, hγ₂⟩ := ih hw
    exact ⟨γ₁, γ₂, hγ, hγ₁.trans hw₁, hγ₂.trans hw₂⟩

private lemma closure_benoisSigma_prefix_closed {α : Type u}
    {Q : Set (FreeMonoid (α × Bool))} {w u v : FreeMonoid (α × Bool)}
    (hw : w ∈ Submonoid.closure (benoisSigma Q)) (huv : w = u * v) :
    u ∈ Submonoid.closure (benoisSigma Q) := by
  induction hw using Submonoid.closure_induction generalizing u v with
  | mem x hx =>
    subst huv
    rcases mem_benoisSigma_iff.mp hx with ⟨r, hr, hpref | hpref⟩
    · have hu_pref : u.toList <+: r.toList :=
        List.IsPrefix.trans ⟨v.toList, (FreeMonoid.toList_mul u v).symm⟩ hpref
      exact Submonoid.subset_closure (mem_benoisSigma_iff.mpr ⟨r, hr, Or.inl hu_pref⟩)
    · have hu_pref : u.toList <+: (FreeMonoid.wordInv r).toList :=
        List.IsPrefix.trans ⟨v.toList, (FreeMonoid.toList_mul u v).symm⟩ hpref
      exact Submonoid.subset_closure (mem_benoisSigma_iff.mpr ⟨r, hr, Or.inr hu_pref⟩)
  | one =>
    have hlen := congrArg (fun z : FreeMonoid (α × Bool) ↦ z.toList.length) huv
    simp only [FreeMonoid.toList_one, List.length_nil, FreeMonoid.toList_mul,
      List.length_append] at hlen
    have hu1 : u = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    rw [hu1]
    exact Submonoid.one_mem _
  | mul x y hx _ ihx ihy =>
    have hlist : u.toList ++ v.toList = x.toList ++ y.toList := by
      simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList huv.symm
    rcases List.append_eq_append_iff.mp hlist with ⟨μ, hx_eq, _⟩ | ⟨μ, hu_eq, hy_eq⟩
    · exact ihx (FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using hx_eq))
    · let m := FreeMonoid.ofList μ
      have hu_m : u = x * m := FreeMonoid.ext (by simpa [m, FreeMonoid.toList_mul] using hu_eq)
      have hy_m : y = m * v := FreeMonoid.ext (by simpa [m, FreeMonoid.toList_mul] using hy_eq)
      rw [hu_m]
      exact Submonoid.mul_mem _ hx (ihy hy_m)

/-- `benoisSclo Q` is prefix-closed: if `w ∈ benoisSclo Q` and `p` is a prefix of `w`, then
`p ∈ benoisSclo Q`. -/
theorem benoisSclo_prefix_closed {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {w p : FreeMonoid (α × Bool)} (hw : w ∈ benoisSclo Q) (hp : p.toList <+: w.toList) :
    p ∈ benoisSclo Q := by
  rcases hp with ⟨t, ht⟩
  have hw_eq : w = p * FreeMonoid.ofList t :=
    FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using ht.symm)
  rcases mem_benoisSclo_iff.mp hw with ⟨γ, hγ, hγw⟩
  obtain ⟨γ₁, _, hγ_eq, hγ₁p, _⟩ := rewritesTo_freeGroupCancelRel_mul_split hγw hw_eq
  exact mem_benoisSclo_iff.mpr ⟨γ₁, closure_benoisSigma_prefix_closed hγ hγ_eq, hγ₁p⟩

/-- Multiplicative prefix-closure of `benoisSclo Q`: `u * v ∈ benoisSclo Q → u ∈ benoisSclo Q`. -/
theorem benoisSclo_of_mul_left {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {u v : FreeMonoid (α × Bool)} (huv : u * v ∈ benoisSclo Q) :
    u ∈ benoisSclo Q :=
  benoisSclo_prefix_closed huv ⟨v.toList, (FreeMonoid.toList_mul u v).symm⟩

/-- `benoisSclo Q` is closed under word multiplication. -/
theorem benoisSclo_mul {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {u v : FreeMonoid (α × Bool)} (hu : u ∈ benoisSclo Q) (hv : v ∈ benoisSclo Q) :
    u * v ∈ benoisSclo Q := by
  rcases mem_benoisSclo_iff.mp hu with ⟨u₀, hu₀, hu₀u⟩
  rcases mem_benoisSclo_iff.mp hv with ⟨v₀, hv₀, hv₀v⟩
  exact mem_benoisSclo_iff.mpr ⟨u₀ * v₀, Submonoid.mul_mem _ hu₀ hv₀, hu₀u.mul hv₀v⟩

/-- The empty word `1` belongs to `benoisSclo Q`. -/
theorem one_mem_benoisSclo {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    (1 : FreeMonoid (α × Bool)) ∈ benoisSclo Q :=
  mem_benoisSclo_iff.mpr ⟨1, Submonoid.one_mem _, .refl 1⟩

/-- Every relator `r ∈ Q` belongs to `benoisU Q`. -/
theorem mem_benoisU_of_mem {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {r : FreeMonoid (α × Bool)} (hr : r ∈ Q) :
    r ∈ benoisU Q := by
  have hr_sig : r ∈ benoisSigma Q := mem_benoisSigma_iff.mpr ⟨r, hr, Or.inl (List.prefix_refl _)⟩
  have hrinv_sig : FreeMonoid.wordInv r ∈ benoisSigma Q :=
    mem_benoisSigma_iff.mpr ⟨r, hr, Or.inr (List.prefix_refl _)⟩
  rw [mem_benoisU_iff, benoisSclo_def]
  exact ⟨FreeMonoid.subset_cancelClosure _ (Submonoid.subset_closure hr_sig),
    FreeMonoid.subset_cancelClosure _ (Submonoid.subset_closure hrinv_sig)⟩

/-- `benoisU Q` is closed under formal inversion `FreeMonoid.wordInv`. -/
theorem wordInv_mem_benoisU {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {w : FreeMonoid (α × Bool)} (hw : w ∈ benoisU Q) :
    FreeMonoid.wordInv w ∈ benoisU Q :=
  mem_benoisU_iff.mpr ⟨(mem_benoisU_iff.mp hw).2,
    by simpa [FreeMonoid.wordInv_wordInv] using (mem_benoisU_iff.mp hw).1⟩

/-- `benoisU Q` is closed under word multiplication. -/
theorem benoisU_mul {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {u v : FreeMonoid (α × Bool)} (hu : u ∈ benoisU Q) (hv : v ∈ benoisU Q) :
    u * v ∈ benoisU Q := by
  rcases mem_benoisU_iff.mp hu with ⟨hu1, hu2⟩
  rcases mem_benoisU_iff.mp hv with ⟨hv1, hv2⟩
  refine mem_benoisU_iff.mpr ⟨benoisSclo_mul hu1 hv1, ?_⟩
  rw [FreeMonoid.wordInv_mul]
  exact benoisSclo_mul hv2 hu2

/-- The empty word `1` belongs to `benoisU Q`. -/
theorem one_mem_benoisU {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    (1 : FreeMonoid (α × Bool)) ∈ benoisU Q :=
  mem_benoisU_iff.mpr ⟨one_mem_benoisSclo Q, by simpa using one_mem_benoisSclo Q⟩

/-- `benoisU Q` packaged as a `Submonoid` of `FreeMonoid (α × Bool)`. -/
def benoisUSubmonoid {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    Submonoid (FreeMonoid (α × Bool)) where
  carrier := benoisU Q
  mul_mem' := benoisU_mul
  one_mem' := one_mem_benoisU Q

/-- Carrier of `benoisUSubmonoid Q`. -/
theorem benoisUSubmonoid_def {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    (benoisUSubmonoid Q : Set (FreeMonoid (α × Bool))) = benoisU Q := by
  rfl

/-- Membership in `benoisUSubmonoid Q` coincides with membership in `benoisU Q`. -/
@[simp] theorem mem_benoisUSubmonoid_iff {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {w : FreeMonoid (α × Bool)} :
    w ∈ benoisUSubmonoid Q ↔ w ∈ benoisU Q := by
  rw [← SetLike.mem_coe, benoisUSubmonoid_def]

private lemma rewritesTo_wordInv_of_rewritesTo {α : Type u} {u v : FreeMonoid (α × Bool)}
    (h : FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) u v) :
    FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
      (FreeMonoid.wordInv u) (FreeMonoid.wordInv v) := by
  rw [FreeMonoid.rewritesTo_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    rcases FreeMonoid.rewriteStep_iff.mp hstep with ⟨p, q, l, r, hlr, rfl, rfl⟩
    rcases FreeMonoid.freeGroupCancelRel_iff.mp hlr with ⟨rfl, a, rfl⟩
    have hstep_inv : FreeMonoid.RewriteStep (FreeMonoid.freeGroupCancelRel α)
        (FreeMonoid.wordInv (p * (FreeMonoid.of a * FreeMonoid.of (FreeMonoid.signedInv a)) * q))
        (FreeMonoid.wordInv (p * 1 * q)) := by
      refine ⟨FreeMonoid.wordInv q, FreeMonoid.wordInv p,
        FreeMonoid.of a * FreeMonoid.of (FreeMonoid.signedInv a), 1,
        FreeMonoid.freeGroupCancelRel_of a, ?_, ?_⟩
      · simp [FreeMonoid.wordInv_mul, FreeMonoid.wordInv_of, FreeMonoid.signedInv_signedInv,
          mul_assoc]
      · simp [FreeMonoid.wordInv_mul]
    exact ih.tail hstep_inv

/-- `benoisU Q` is closed under partial free reductions `u →* v`. -/
theorem benoisU_of_rewritesTo {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {u v : FreeMonoid (α × Bool)} (hu : u ∈ benoisU Q)
    (huv : FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) u v) :
    v ∈ benoisU Q := by
  rcases mem_benoisU_iff.mp hu with ⟨hu1, hu2⟩
  rw [mem_benoisU_iff, benoisSclo_def]
  rw [benoisSclo_def] at hu1 hu2
  exact ⟨FreeMonoid.mem_cancelClosure_of_rewritesTo hu1 huv,
    FreeMonoid.mem_cancelClosure_of_rewritesTo hu2 (rewritesTo_wordInv_of_rewritesTo huv)⟩

private lemma rewritesTo_wordInv_mul_self {α : Type u} (b : FreeMonoid (α × Bool)) :
    FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) (FreeMonoid.wordInv b * b) 1 := by
  induction b using FreeMonoid.inductionOn' with
  | one => simpa using FreeMonoid.RewritesTo.refl 1
  | of_mul x u ih =>
    have hstep : FreeMonoid.RewriteStep (FreeMonoid.freeGroupCancelRel α)
        (FreeMonoid.wordInv (FreeMonoid.of x * u) * (FreeMonoid.of x * u))
        (FreeMonoid.wordInv u * u) := by
      refine ⟨FreeMonoid.wordInv u, u,
        FreeMonoid.of (FreeMonoid.signedInv x) *
          FreeMonoid.of (FreeMonoid.signedInv (FreeMonoid.signedInv x)), 1,
        FreeMonoid.freeGroupCancelRel_of (FreeMonoid.signedInv x), ?_, ?_⟩
      · simp [FreeMonoid.wordInv_mul, FreeMonoid.wordInv_of, FreeMonoid.signedInv_signedInv,
          mul_assoc]
      · simp
    exact FreeMonoid.RewritesTo.head hstep ih

private lemma rewritesTo_mul_wordInv_self {α : Type u} (b : FreeMonoid (α × Bool)) :
    FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) (b * FreeMonoid.wordInv b) 1 := by
  simpa [FreeMonoid.wordInv_wordInv] using rewritesTo_wordInv_mul_self (FreeMonoid.wordInv b)

/-- Key closure lemma: `benoisUSubmonoid Q` satisfies Adjan's overlap property `(𝒜)`
(`FreeMonoid.HasPropertyA`). -/
theorem hasPropertyA_benoisUSubmonoid {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    FreeMonoid.HasPropertyA (benoisUSubmonoid Q) := by
  rw [FreeMonoid.hasPropertyA_iff]
  intro a b c hab hbc
  rw [mem_benoisUSubmonoid_iff] at hab hbc
  simp only [mem_benoisUSubmonoid_iff]
  have hb_sclo : b ∈ benoisSclo Q := benoisSclo_of_mul_left (mem_benoisU_iff.mp hbc).1
  have hbinv_sclo : FreeMonoid.wordInv b ∈ benoisSclo Q := by
    have hinv_ab : FreeMonoid.wordInv b * FreeMonoid.wordInv a ∈ benoisSclo Q := by
      simpa [FreeMonoid.wordInv_mul] using (mem_benoisU_iff.mp hab).2
    exact benoisSclo_of_mul_left hinv_ab
  have hb : b ∈ benoisU Q := mem_benoisU_iff.mpr ⟨hb_sclo, hbinv_sclo⟩
  have hbinv : FreeMonoid.wordInv b ∈ benoisU Q := wordInv_mem_benoisU hb
  have hc : c ∈ benoisU Q := by
    have hprod : FreeMonoid.wordInv b * b * c ∈ benoisU Q := by
      simpa [mul_assoc] using benoisU_mul hbinv hbc
    have hred : FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
        (FreeMonoid.wordInv b * b * c) c := by
      simpa using (rewritesTo_wordInv_mul_self b).mul_right c
    exact benoisU_of_rewritesTo hprod hred
  have ha : a ∈ benoisU Q := by
    have hprod : a * (b * FreeMonoid.wordInv b) ∈ benoisU Q := by
      simpa [mul_assoc] using benoisU_mul hab hbinv
    have hred : FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
        (a * (b * FreeMonoid.wordInv b)) a := by
      simpa using (rewritesTo_mul_wordInv_self b).mul_left a
    exact benoisU_of_rewritesTo hprod hred
  exact ⟨ha, hb, hc⟩

/-- The Adjan overlap closure `FreeMonoid.adjanClosure Q` is contained in `benoisUSubmonoid Q`. -/
theorem adjanClosure_le_benoisUSubmonoid {α : Type u} (Q : Set (FreeMonoid (α × Bool))) :
    FreeMonoid.adjanClosure Q ≤ benoisUSubmonoid Q :=
  (FreeMonoid.adjanClosure_le_iff (hasPropertyA_benoisUSubmonoid Q)).mpr
    fun _ hr ↦ mem_benoisUSubmonoid_iff.mpr (mem_benoisU_of_mem hr)

/-- Every prefix `p` of a relator `r ∈ Q` belonging to `FreeMonoid.adjanClosure Q` lies in
`benoisU Q` and satisfies `(toFreeGroup p)⁻¹ ∈ benoisV Q`. -/
theorem benois_refines_adjan_prefix {α : Type u} {Q : Set (FreeMonoid (α × Bool))}
    {r p : FreeMonoid (α × Bool)} (hr : r ∈ Q) (hp_pref : p.toList <+: r.toList)
    (hp_adj : p ∈ FreeMonoid.adjanClosure Q) :
    p ∈ benoisU Q ∧ (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV Q := by
  have hpU : p ∈ benoisU Q :=
    mem_benoisUSubmonoid_iff.mp (adjanClosure_le_benoisUSubmonoid Q hp_adj)
  exact ⟨hpU, benoisU_prefix_mem_benoisV hr hp_pref hpU⟩

/-- For every relator `r ∈ R`, the decomposition `benoisDecompose R r` computed by the Benois
algorithm is a refinement of the decomposition of `r` over the Adjan biprefix code
`adjanCode {w | w ∈ R}`: every nonempty prefix product of an `adjanCode`-factorisation of `r`
occurs as a prefix product of `benoisDecompose R r`. -/
theorem benoisDecompose_refines_adjan {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} {r : FreeMonoid (α × Bool)} (hr : r ∈ R)
    {L_adj L₁ L₂ : List (FreeMonoid (α × Bool))}
    (hcode : ∀ u ∈ L_adj, u ∈ FreeMonoid.adjanCode {w | w ∈ R})
    (hprod : L_adj.prod = r)
    (hsplit : L_adj = L₁ ++ L₂) (hL₁ : L₁ ≠ []) :
    ∃ B₁ B₂ : List (FreeMonoid (α × Bool)),
      benoisDecompose R r = B₁ ++ B₂ ∧ B₁ ≠ [] ∧ B₁.prod = L₁.prod := by
  have h1_not_code : (1 : FreeMonoid (α × Bool)) ∉ FreeMonoid.adjanCode {w | w ∈ R} :=
    (FreeMonoid.isBiprefixCode_adjanCode {w | w ∈ R}).1.1
  have hL₁_ne_one : L₁.prod ≠ 1 := by
    cases L₁ with
    | nil => exact False.elim (hL₁ rfl)
    | cons u us =>
      have hu_code : u ∈ FreeMonoid.adjanCode {w | w ∈ R} := by
        apply hcode
        rw [hsplit]
        exact List.mem_append_left _ List.mem_cons_self
      have hu_ne : u ≠ 1 := fun h ↦ h1_not_code (h ▸ hu_code)
      intro h1
      have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length) h1
      simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append,
        FreeMonoid.toList_one, List.length_nil] at hlen
      exact hu_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  have hL₁_adj : L₁.prod ∈ FreeMonoid.adjanClosure {w | w ∈ R} := by
    rw [← FreeMonoid.closure_adjanCode_eq]
    have hmem : ∀ M : List (FreeMonoid (α × Bool)),
        (∀ u ∈ M, u ∈ FreeMonoid.adjanCode {w | w ∈ R}) →
        M.prod ∈ Submonoid.closure (FreeMonoid.adjanCode {w | w ∈ R}) := by
      intro M hM
      induction M with
      | nil => simp
      | cons v vs ih =>
        rw [List.prod_cons]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (hM v List.mem_cons_self))
          (ih fun w hw ↦ hM w (List.mem_cons_of_mem _ hw))
    exact hmem L₁ fun u hu ↦ hcode u (hsplit ▸ List.mem_append_left _ hu)
  have hL₁_pref : L₁.prod.toList <+: r.toList := by
    refine ⟨L₂.prod.toList, ?_⟩
    rw [← FreeMonoid.toList_mul, ← List.prod_append, ← hsplit, hprod]
  have hV := (benois_refines_adjan_prefix (Q := {w | w ∈ R}) hr hL₁_pref hL₁_adj).2
  exact (benoisDecompose_prefix_iff hr hL₁_pref hL₁_ne_one).mp hV

/-! ## 4. `i`-Overlap-Freeness on Reduced Relators and the O'Hare Monoid -/

/-- A set of signed words `W ⊆ FreeMonoid (α × Bool)` is **`i`-overlap free** if `W ∪ wordInv '' W`
is overlap free (`FreeMonoid.IsOverlapFree`). -/
def IsIOverlapFree {α : Type u} (W : Set (FreeMonoid (α × Bool))) : Prop :=
  FreeMonoid.IsOverlapFree (W ∪ FreeMonoid.wordInv '' W)

/-- Definitional unfolding of `IsIOverlapFree`. -/
theorem isIOverlapFree_def {α : Type u} (W : Set (FreeMonoid (α × Bool))) :
    IsIOverlapFree W = FreeMonoid.IsOverlapFree (W ∪ FreeMonoid.wordInv '' W) := by
  rfl

/-- Characterization of `IsIOverlapFree` via `FreeMonoid.IsOverlapFree`. -/
@[simp] theorem isIOverlapFree_iff {α : Type u} {W : Set (FreeMonoid (α × Bool))} :
    IsIOverlapFree W ↔ FreeMonoid.IsOverlapFree (W ∪ FreeMonoid.wordInv '' W) := by
  rw [isIOverlapFree_def]

/-- Set of all Benois pieces produced across all relators `r ∈ R`. -/
def benoisPieceSet {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) : Set (FreeMonoid (α × Bool)) :=
  {u | ∃ r ∈ R, u ∈ benoisDecompose R r}

/-- Definitional unfolding of `benoisPieceSet`. -/
theorem benoisPieceSet_def {α : Type u} [DecidableEq α]
    (R : List (FreeMonoid (α × Bool))) :
    benoisPieceSet R = {u | ∃ r ∈ R, u ∈ benoisDecompose R r} := by
  rfl

/-- Membership characterization for `benoisPieceSet`. -/
@[simp] theorem mem_benoisPieceSet_iff {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} {u : FreeMonoid (α × Bool)} :
    u ∈ benoisPieceSet R ↔ ∃ r ∈ R, u ∈ benoisDecompose R r := by
  rw [benoisPieceSet_def]
  rfl

private lemma mem_benoisU_of_reduced_prefix_benoisV {α : Type u}
    {R : List (FreeMonoid (α × Bool))} {r p : FreeMonoid (α × Bool)}
    (hr : r ∈ R) (hred_r : FreeGroup.IsReduced r.toList)
    (hp_pref : p.toList <+: r.toList)
    (hpV : (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV {w | w ∈ R}) :
    p ∈ benoisU {w | w ∈ R} := by
  classical
  have hp_sclo : p ∈ benoisSclo {w | w ∈ R} := by
    rw [benoisSclo_def]
    exact FreeMonoid.subset_cancelClosure _
      (Submonoid.subset_closure (mem_benoisSigma_iff.mpr ⟨r, hr, Or.inl hp_pref⟩))
  rcases hp_pref with ⟨t, ht⟩
  have hr_eq : r = p * FreeMonoid.ofList t :=
    FreeMonoid.ext (by simpa [FreeMonoid.toList_mul] using ht.symm)
  have hirr_r : FreeMonoid.IsRewriteIrreducible (FreeMonoid.freeGroupCancelRel α) r :=
    FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff.mpr hred_r
  rw [hr_eq] at hirr_r
  have hirr_p : FreeMonoid.IsRewriteIrreducible (FreeMonoid.freeGroupCancelRel α) p :=
    hirr_r.of_mul_left
  have hred_pinv : FreeGroup.IsReduced (FreeMonoid.wordInv p).toList := by
    rw [← FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_iff,
      FreeMonoid.isRewriteIrreducible_freeGroupCancelRel_wordInv_iff]
    exact hirr_p
  have htoWord_eq :
      FreeMonoid.ofList (FreeMonoid.toFreeGroup (FreeMonoid.wordInv p)).toWord =
        FreeMonoid.wordInv p := by
    simpa only [redWord_def, freeGroupToWord_def] using redWord_eq_self_of_isReduced hred_pinv
  have hmemV : FreeMonoid.toFreeGroup (FreeMonoid.wordInv p) ∈ benoisV {w | w ∈ R} := by
    rwa [FreeMonoid.toFreeGroup_wordInv]
  have hpinv_sclo : FreeMonoid.wordInv p ∈ benoisSclo {w | w ∈ R} := by
    rw [← htoWord_eq, benoisSclo_def]
    rw [benoisV_def] at hmemV
    exact FreeMonoid.toFreeGroup_mem_submonoid_iff_mem_cancelClosure.mp hmemV
  exact mem_benoisU_iff.mpr ⟨hp_sclo, hpinv_sclo⟩

/-- When all relators `r ∈ R` are freely reduced words, every Benois piece `u ∈ benoisPieceSet R`
belongs to `benoisU {w | w ∈ R}`. -/
theorem benoisPieceSet_subset_benoisU_of_isReduced {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} (hred : ∀ r ∈ R, FreeGroup.IsReduced r.toList) :
    benoisPieceSet R ⊆ benoisU {w | w ∈ R} := by
  intro u hu_set
  rcases mem_benoisPieceSet_iff.mp hu_set with ⟨r, hr, hu⟩
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hu
  have hP_U : L₁.prod ∈ benoisU {w | w ∈ R} := by
    by_cases hL₁ : L₁ = []
    · subst hL₁
      rw [List.prod_nil]
      exact one_mem_benoisU _
    · have ha_ne : L₁.prod ≠ 1 := by
        cases L₁ with
        | nil => exact False.elim (hL₁ rfl)
        | cons a as =>
          have ha : a ≠ 1 := ne_one_of_mem_benoisDecompose
            (by rw [hsplit]; exact List.mem_append_left _ List.mem_cons_self)
          intro h1
          have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length) h1
          simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append,
            FreeMonoid.toList_one, List.length_nil] at hlen
          exact ha (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
      have hP_pref : L₁.prod.toList <+: r.toList := by
        refine ⟨(u :: L₂).prod.toList, ?_⟩
        rw [← FreeMonoid.toList_mul, ← List.prod_append, ← hsplit, benoisDecompose_prod]
      have hPV := (benoisDecompose_prefix_iff hr hP_pref ha_ne).mpr ⟨L₁, u :: L₂, hsplit, hL₁, rfl⟩
      exact mem_benoisU_of_reduced_prefix_benoisV hr (hred r hr) hP_pref hPV
  have hPu_U : (L₁.prod * u) ∈ benoisU {w | w ∈ R} := by
    have hu_ne : u ≠ 1 := ne_one_of_mem_benoisDecompose hu
    have hPu_ne : (L₁ ++ [u]).prod ≠ 1 := by
      intro h1
      have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length) h1
      simp only [List.prod_append, List.prod_singleton, FreeMonoid.toList_mul,
        List.length_append, FreeMonoid.toList_one, List.length_nil] at hlen
      exact hu_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
    have hPu_pref : (L₁ ++ [u]).prod.toList <+: r.toList := by
      refine ⟨L₂.prod.toList, ?_⟩
      rw [← FreeMonoid.toList_mul, ← List.prod_append, List.append_assoc, List.singleton_append,
        ← hsplit, benoisDecompose_prod]
    have hPu_split : benoisDecompose R r = (L₁ ++ [u]) ++ L₂ := by simp [hsplit]
    have hPuV := (benoisDecompose_prefix_iff hr hPu_pref hPu_ne).mpr
      ⟨L₁ ++ [u], L₂, hPu_split, by simp, rfl⟩
    simpa using mem_benoisU_of_reduced_prefix_benoisV hr (hred r hr) hPu_pref hPuV
  have hpropA := FreeMonoid.hasPropertyA_iff.mp (hasPropertyA_benoisUSubmonoid {w | w ∈ R})
  exact mem_benoisUSubmonoid_iff.mp
    ((hpropA 1 L₁.prod u (by simpa using hP_U) (mem_benoisUSubmonoid_iff.mpr hPu_U)).2.2)

private lemma benoisPiece_no_proper_prefix_benoisU {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} (hred : ∀ r ∈ R, FreeGroup.IsReduced r.toList)
    {u x y : FreeMonoid (α × Bool)} (hu : u ∈ benoisPieceSet R)
    (hxy : u = x * y) (hxU : x ∈ benoisU {w | w ∈ R}) (hx_ne : x ≠ 1) (hy_ne : y ≠ 1) :
    False := by
  rcases mem_benoisPieceSet_iff.mp hu with ⟨r, hr, hu_mem⟩
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hu_mem
  have hP_U : L₁.prod ∈ benoisU {w | w ∈ R} := by
    induction L₁ with
    | nil => exact one_mem_benoisU _
    | cons v vs ih =>
      have hv_piece : v ∈ benoisPieceSet R :=
        mem_benoisPieceSet_iff.mpr
          ⟨r, hr, by rw [hsplit]; exact List.mem_append_left _ List.mem_cons_self⟩
      have hvs_U : vs.prod ∈ benoisU {w | w ∈ R} := by
        have hmem_vs : ∀ w ∈ vs, w ∈ benoisU {w | w ∈ R} := fun w hw ↦
          benoisPieceSet_subset_benoisU_of_isReduced hred
            (mem_benoisPieceSet_iff.mpr
              ⟨r, hr, by rw [hsplit]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw)⟩)
        clear ih hsplit hu_mem
        induction vs with
        | nil => exact one_mem_benoisU _
        | cons z zs ihz =>
          rw [List.prod_cons]
          exact benoisU_mul (hmem_vs z List.mem_cons_self)
            (ihz fun w hw ↦ hmem_vs w (List.mem_cons_of_mem _ hw))
      rw [List.prod_cons]
      exact benoisU_mul (benoisPieceSet_subset_benoisU_of_isReduced hred hv_piece) hvs_U
  have hPx_U : L₁.prod * x ∈ benoisU {w | w ∈ R} := benoisU_mul hP_U hxU
  have hr_eq : r = (L₁.prod * x) * (y * L₂.prod) := by
    calc r = (benoisDecompose R r).prod := (benoisDecompose_prod R r).symm
      _ = L₁.prod * u * L₂.prod := by simp [hsplit, mul_assoc]
      _ = (L₁.prod * x) * (y * L₂.prod) := by simp [hxy, mul_assoc]
  have hPx_pref : (L₁.prod * x).toList <+: r.toList :=
    ⟨(y * L₂.prod).toList, by rw [← FreeMonoid.toList_mul, ← hr_eq]⟩
  have hPx_ne : L₁.prod * x ≠ 1 := by
    intro h1
    have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length) h1
    simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
      List.length_nil] at hlen
    exact hx_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  have hPx_lt : L₁.prod * x ≠ r := by
    intro heq
    have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length) (heq.trans hr_eq)
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    exact hy_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  have hPxV := benoisU_prefix_mem_benoisV (Q := {w | w ∈ R}) hr hPx_pref hPx_U
  obtain ⟨B₁, B₂, hB_split, _, hB₁_prod⟩ :=
    (benoisDecompose_proper_prefix_iff R hPx_pref hPx_ne hPx_lt).mp hPxV
  have hlist_eq : L₁ ++ u :: L₂ = B₁ ++ B₂ := hsplit.symm.trans hB_split
  rcases le_or_gt B₁.length L₁.length with hle | hgt
  · have htake := congrArg (List.take B₁.length) hlist_eq
    rw [List.take_append_of_le_length hle, List.take_left] at htake
    have hL₁_split : L₁ = B₁ ++ L₁.drop B₁.length := by
      nth_rw 1 [← htake]
      exact (List.take_append_drop B₁.length L₁).symm
    have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length)
      (congrArg List.prod hL₁_split)
    rw [List.prod_append, hB₁_prod] at hlen
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    exact hx_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
  · have hle' : (L₁ ++ [u]).length ≤ B₁.length := by
      simp only [List.length_append, List.length_singleton]; omega
    have hlist_eq' : (L₁ ++ [u]) ++ L₂ = B₁ ++ B₂ := by simpa using hlist_eq
    have htake := congrArg (List.take (L₁ ++ [u]).length) hlist_eq'
    rw [List.take_left, List.take_append_of_le_length hle'] at htake
    have hB₁_split : B₁ = (L₁ ++ [u]) ++ B₁.drop (L₁ ++ [u]).length := by
      nth_rw 1 [htake]
      exact (List.take_append_drop (L₁ ++ [u]).length B₁).symm
    have hlen := congrArg (fun w : FreeMonoid (α × Bool) ↦ w.toList.length)
      (hB₁_prod.symm.trans (congrArg List.prod hB₁_split))
    rw [List.prod_append, List.prod_append, List.prod_singleton, hxy] at hlen
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    exact hy_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))

/-- When all relators `r ∈ R` are freely reduced words, the set `benoisPieceSet R` of pieces
computed by the Benois algorithm is `i`-overlap free (`IsIOverlapFree`). -/
theorem isIOverlapFree_benoisPieceSet_of_isReduced {α : Type u} [DecidableEq α]
    {R : List (FreeMonoid (α × Bool))} (hred : ∀ r ∈ R, FreeGroup.IsReduced r.toList) :
    IsIOverlapFree (benoisPieceSet R) := by
  rw [isIOverlapFree_iff, FreeMonoid.isOverlapFree_iff]
  intro w₁ hw₁ w₂ hw₂ a b c hw₁_eq hw₂_eq hb_ne
  have hsubU : benoisPieceSet R ∪ FreeMonoid.wordInv '' benoisPieceSet R ⊆
      benoisU {w | w ∈ R} := by
    rintro w (hw | ⟨u, hu, rfl⟩)
    · exact benoisPieceSet_subset_benoisU_of_isReduced hred hw
    · exact wordInv_mem_benoisU (benoisPieceSet_subset_benoisU_of_isReduced hred hu)
  have hw₁U : a * b ∈ benoisU {w | w ∈ R} := hw₁_eq ▸ hsubU hw₁
  have hw₂U : b * c ∈ benoisU {w | w ∈ R} := hw₂_eq ▸ hsubU hw₂
  have hpropA :=
    (FreeMonoid.hasPropertyA_iff.mp (hasPropertyA_benoisUSubmonoid {w | w ∈ R}))
      a b c (mem_benoisUSubmonoid_iff.mpr hw₁U) (mem_benoisUSubmonoid_iff.mpr hw₂U)
  have haU : a ∈ benoisU {w | w ∈ R} := mem_benoisUSubmonoid_iff.mp hpropA.1
  have hbU : b ∈ benoisU {w | w ∈ R} := mem_benoisUSubmonoid_iff.mp hpropA.2.1
  have hcU : c ∈ benoisU {w | w ∈ R} := mem_benoisUSubmonoid_iff.mp hpropA.2.2
  have ha1 : a = 1 := by
    by_contra ha_ne
    rcases hw₁ with hw₁_p | ⟨u, hu_p, rfl⟩
    · exact benoisPiece_no_proper_prefix_benoisU hred hw₁_p hw₁_eq haU ha_ne hb_ne
    · have hu_eq : u = FreeMonoid.wordInv b * FreeMonoid.wordInv a := by
        simpa [FreeMonoid.wordInv_wordInv, FreeMonoid.wordInv_mul] using
          congrArg FreeMonoid.wordInv hw₁_eq
      exact benoisPiece_no_proper_prefix_benoisU hred hu_p hu_eq (wordInv_mem_benoisU hbU)
        (FreeMonoid.wordInv_eq_one_iff.not.mpr hb_ne)
        (FreeMonoid.wordInv_eq_one_iff.not.mpr ha_ne)
  have hc1 : c = 1 := by
    by_contra hc_ne
    rcases hw₂ with hw₂_p | ⟨v, hv_p, rfl⟩
    · exact benoisPiece_no_proper_prefix_benoisU hred hw₂_p hw₂_eq hbU hb_ne hc_ne
    · have hv_eq : v = FreeMonoid.wordInv c * FreeMonoid.wordInv b := by
        simpa [FreeMonoid.wordInv_wordInv, FreeMonoid.wordInv_mul] using
          congrArg FreeMonoid.wordInv hw₂_eq
      exact benoisPiece_no_proper_prefix_benoisU hred hv_p hv_eq (wordInv_mem_benoisU hcU)
        (FreeMonoid.wordInv_eq_one_iff.not.mpr hc_ne)
        (FreeMonoid.wordInv_eq_one_iff.not.mpr hb_ne)
  exact ⟨ha1, hc1⟩

/-! ### The O'Hare Monoid (`Inv⟨a, b, c, d | abcdacdadabbcdacd = 1⟩`) -/

/-- Generator `a` (`0 : Fin 4`) of the O'Hare inverse monoid. -/
@[expose] def ohareA : FreeMonoid (Fin 4 × Bool) := FreeMonoid.of (0, true)

/-- Generator `b` (`1 : Fin 4`) of the O'Hare inverse monoid. -/
@[expose] def ohareB : FreeMonoid (Fin 4 × Bool) := FreeMonoid.of (1, true)

/-- Generator `c` (`2 : Fin 4`) of the O'Hare inverse monoid. -/
@[expose] def ohareC : FreeMonoid (Fin 4 × Bool) := FreeMonoid.of (2, true)

/-- Generator `d` (`3 : Fin 4`) of the O'Hare inverse monoid. -/
@[expose] def ohareD : FreeMonoid (Fin 4 × Bool) := FreeMonoid.of (3, true)

/-- First O'Hare piece `α ≡ abcd`. -/
@[expose] def ohareAlpha : FreeMonoid (Fin 4 × Bool) :=
  ohareA * ohareB * ohareC * ohareD

/-- Second and fifth O'Hare piece `β ≡ acd`. -/
@[expose] def ohareBeta : FreeMonoid (Fin 4 × Bool) :=
  ohareA * ohareC * ohareD

/-- Third O'Hare piece `γ ≡ ad`. -/
@[expose] def ohareGamma : FreeMonoid (Fin 4 × Bool) :=
  ohareA * ohareD

/-- Fourth O'Hare piece `δ ≡ abbcd`. -/
@[expose] def ohareDelta : FreeMonoid (Fin 4 × Bool) :=
  ohareA * ohareB * ohareB * ohareC * ohareD

/-- Defining relator `r ≡ abcd · acd · ad · abbcd · acd` of the O'Hare inverse monoid. -/
@[expose] def ohareRel : FreeMonoid (Fin 4 × Bool) :=
  ohareAlpha * ohareBeta * ohareGamma * ohareDelta * ohareBeta

/-- Singleton relator set `{ohareRel}` of the O'Hare inverse monoid. -/
@[expose] def ohareRelSet : Set (FreeMonoid (Fin 4 × Bool)) := {ohareRel}

/-- The O'Hare relator `{ohareRel}` has no nontrivial overlaps with itself. -/
theorem isOverlapFree_ohareRelSet : FreeMonoid.IsOverlapFree ohareRelSet := by
  rw [FreeMonoid.isOverlapFree_iff]
  intro w₁ hw₁ w₂ hw₂ a b c hw₁_eq hw₂_eq hb_ne
  rw [ohareRelSet, Set.mem_singleton_iff] at hw₁ hw₂
  subst hw₁ hw₂
  have hlen1 : ohareRel.toList.length = a.toList.length + b.toList.length := by
    rw [hw₁_eq, FreeMonoid.toList_mul, List.length_append]
  have hlen2 : ohareRel.toList.length = b.toList.length + c.toList.length := by
    rw [hw₂_eq, FreeMonoid.toList_mul, List.length_append]
  have h17 : ohareRel.toList.length = 17 := rfl
  have hb_pos : 0 < b.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hb_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have hb_le : b.toList.length ≤ 17 := by omega
  have hdrop : ohareRel.toList.drop (17 - b.toList.length) = b.toList := by
    have ha_len : 17 - b.toList.length = a.toList.length := by omega
    rw [ha_len, hw₁_eq, FreeMonoid.toList_mul, List.drop_left]
  have htake : ohareRel.toList.take b.toList.length = b.toList := by
    rw [hw₂_eq, FreeMonoid.toList_mul, List.take_left]
  have hborder : ohareRel.toList.drop (17 - b.toList.length) =
      ohareRel.toList.take b.toList.length := hdrop.trans htake.symm
  have hcheck : ∀ k : Fin 18, 0 < k.1 → k.1 < 17 →
      ohareRel.toList.drop (17 - k.1) ≠ ohareRel.toList.take k.1 := by
    decide
  have hlen_eq : b.toList.length = 17 := by
    by_contra hne
    exact hcheck ⟨b.toList.length, Nat.lt_succ_of_le hb_le⟩ hb_pos
      (Nat.lt_of_le_of_ne hb_le hne) hborder
  rw [h17, hlen_eq] at hlen1 hlen2
  exact ⟨FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)),
    FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))⟩

/-- Adjan's overlap algorithm terminates immediately on the O'Hare relator, returning the unsplit
singleton `{ohareRel}`. -/
theorem adjanCode_ohareRelSet :
    FreeMonoid.adjanCode ohareRelSet = {ohareRel} ∧
      (FreeMonoid.lallementCode [ohareRel] : Set (FreeMonoid (Fin 4 × Bool))) = {ohareRel} := by
  have hr_ne : ohareRel ≠ 1 := by decide
  exact ⟨SpecialMonoid.adjanCode_singleton_of_isOverlapFree hr_ne isOverlapFree_ohareRelSet,
    SpecialMonoid.lallementCode_singleton_of_isOverlapFree hr_ne isOverlapFree_ohareRelSet⟩

/-- All four proper piece-boundary prefixes `α`, `αβ`, `αβγ`, `αβγδ` of `ohareRel` have their
free-group inverses in `benoisV ohareRelSet`. -/
theorem ohare_benois_prefixes_mem_benoisV :
    (FreeMonoid.toFreeGroup ohareAlpha)⁻¹ ∈ benoisV ohareRelSet ∧
      (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta))⁻¹ ∈ benoisV ohareRelSet ∧
      (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma))⁻¹ ∈ benoisV ohareRelSet ∧
      (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma * ohareDelta))⁻¹ ∈
        benoisV ohareRelSet := by
  have hmem_pref : ∀ p q : FreeMonoid (Fin 4 × Bool), p * q = ohareRel →
      FreeMonoid.toFreeGroup p ∈ benoisV ohareRelSet := by
    intro p q hpq
    rw [benoisV_def]
    refine Submonoid.subset_closure ⟨p, mem_benoisSigma_iff.mpr
      ⟨ohareRel, Set.mem_singleton _, Or.inl ?_⟩, rfl⟩
    exact ⟨q.toList, by rw [← hpq, FreeMonoid.toList_mul]⟩
  have hmem_suff_inv : ∀ p q : FreeMonoid (Fin 4 × Bool), q * p = ohareRel →
      (FreeMonoid.toFreeGroup p)⁻¹ ∈ benoisV ohareRelSet := by
    intro p q hqp
    rw [← FreeMonoid.toFreeGroup_wordInv, benoisV_def]
    refine Submonoid.subset_closure
      ⟨FreeMonoid.wordInv p, mem_benoisSigma_iff.mpr
        ⟨ohareRel, Set.mem_singleton _, Or.inr ?_⟩, rfl⟩
    exact ⟨(FreeMonoid.wordInv q).toList, by
      rw [← hqp, FreeMonoid.wordInv_mul, FreeMonoid.toList_mul]⟩
  have hα : FreeMonoid.toFreeGroup ohareAlpha ∈ benoisV ohareRelSet :=
    hmem_pref ohareAlpha (ohareBeta * ohareGamma * ohareDelta * ohareBeta)
      (by simp [ohareRel, mul_assoc])
  have hαβ : FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta) ∈ benoisV ohareRelSet :=
    hmem_pref (ohareAlpha * ohareBeta) (ohareGamma * ohareDelta * ohareBeta)
      (by simp [ohareRel, mul_assoc])
  have hαβγ : FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma) ∈ benoisV ohareRelSet :=
    hmem_pref (ohareAlpha * ohareBeta * ohareGamma) (ohareDelta * ohareBeta)
      (by simp [ohareRel, mul_assoc])
  have hβ_inv : (FreeMonoid.toFreeGroup ohareBeta)⁻¹ ∈ benoisV ohareRelSet :=
    hmem_suff_inv ohareBeta (ohareAlpha * ohareBeta * ohareGamma * ohareDelta) rfl
  have hδβ_inv : (FreeMonoid.toFreeGroup (ohareDelta * ohareBeta))⁻¹ ∈ benoisV ohareRelSet :=
    hmem_suff_inv (ohareDelta * ohareBeta) (ohareAlpha * ohareBeta * ohareGamma)
      (by simp [ohareRel, mul_assoc])
  have hr_inv : (FreeMonoid.toFreeGroup ohareRel)⁻¹ ∈ benoisV ohareRelSet :=
    hmem_suff_inv ohareRel 1 (by simp)
  have hid1 :
      (FreeMonoid.toFreeGroup ohareBeta)⁻¹ *
        FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta) *
        (FreeMonoid.toFreeGroup ohareRel)⁻¹ *
        FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma) =
      (FreeMonoid.toFreeGroup ohareAlpha)⁻¹ := by
    apply FreeGroup.toWord_injective
    decide
  have hc1 : (FreeMonoid.toFreeGroup ohareAlpha)⁻¹ ∈ benoisV ohareRelSet := by
    rw [← hid1]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hβ_inv hαβ) hr_inv) hαβγ
  have hid2 :
      (FreeMonoid.toFreeGroup ohareBeta)⁻¹ * (FreeMonoid.toFreeGroup ohareAlpha)⁻¹ =
        (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta))⁻¹ := by
    simp [map_mul]
  have hc2 : (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta))⁻¹ ∈ benoisV ohareRelSet := by
    rw [← hid2]
    exact Submonoid.mul_mem _ hβ_inv hc1
  have hid3 :
      FreeMonoid.toFreeGroup ohareAlpha *
        (FreeMonoid.toFreeGroup ohareBeta)⁻¹ *
        FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta) *
        (FreeMonoid.toFreeGroup ohareRel)⁻¹ =
      (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma))⁻¹ := by
    apply FreeGroup.toWord_injective
    decide
  have hc3 :
      (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma))⁻¹ ∈ benoisV ohareRelSet := by
    rw [← hid3]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hα hβ_inv) hαβ) hr_inv
  have hid4 :
      FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta) *
        (FreeMonoid.toFreeGroup (ohareDelta * ohareBeta))⁻¹ *
        FreeMonoid.toFreeGroup ohareAlpha *
        (FreeMonoid.toFreeGroup ohareRel)⁻¹ =
      (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma * ohareDelta))⁻¹ := by
    apply FreeGroup.toWord_injective
    decide
  have hc4 :
      (FreeMonoid.toFreeGroup (ohareAlpha * ohareBeta * ohareGamma * ohareDelta))⁻¹ ∈
        benoisV ohareRelSet := by
    rw [← hid4]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ hαβ hδβ_inv) hα) hr_inv
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- Homomorphism `SpecialInverseMonoid ohareRelSet →* Semigroup.BicyclicMonoid` sending
`a ↦ p`, `b, c ↦ 1`, and `d ↦ q`. -/
def ohareToBicyclic :
    SpecialInverseMonoid ohareRelSet →* Semigroup.BicyclicMonoid :=
  SpecialInverseMonoid.lift ohareRelSet
    (f := fun i : Fin 4 ↦ match i with
      | 0 => Semigroup.BicyclicMonoid.p
      | 1 => 1
      | 2 => 1
      | 3 => Semigroup.BicyclicMonoid.q)
    fun r hr ↦ by
      change r ∈ {ohareRel} at hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simp [ohareRel, ohareAlpha, ohareBeta, ohareGamma, ohareDelta,
        ohareA, ohareB, ohareC, ohareD, Semigroup.BicyclicMonoid.p_mul_q]

/-- Definitional unfolding of `ohareToBicyclic`. -/
theorem ohareToBicyclic_def :
    ohareToBicyclic =
      SpecialInverseMonoid.lift ohareRelSet
        (f := fun i : Fin 4 ↦ match i with
          | 0 => Semigroup.BicyclicMonoid.p
          | 1 => 1
          | 2 => 1
          | 3 => Semigroup.BicyclicMonoid.q)
        (fun r hr ↦ by
          change r ∈ {ohareRel} at hr
          rw [Set.mem_singleton_iff] at hr
          subst hr
          simp [ohareRel, ohareAlpha, ohareBeta, ohareGamma, ohareDelta,
            ohareA, ohareB, ohareC, ohareD, Semigroup.BicyclicMonoid.p_mul_q]) := by
  rfl

/-- Evaluation of `ohareToBicyclic` on generators `SpecialInverseMonoid.of ohareRelSet i`. -/
@[simp] theorem ohareToBicyclic_of (i : Fin 4) :
    ohareToBicyclic (SpecialInverseMonoid.of ohareRelSet i) =
      match i with
      | 0 => Semigroup.BicyclicMonoid.p
      | 1 => 1
      | 2 => 1
      | 3 => Semigroup.BicyclicMonoid.q := by
  rw [ohareToBicyclic_def, SpecialInverseMonoid.lift_of]

private lemma not_isUnit_bicyclic_p_ohare : ¬ IsUnit Semigroup.BicyclicMonoid.p := by
  rintro ⟨u, hup⟩
  have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
    rw [← hup]; exact u.inv_mul
  have h1 := congrArg Semigroup.BicyclicMonoid.left hmul
  have h2 := congrArg Semigroup.BicyclicMonoid.right hmul
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
    Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right,
    Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.one_right] at h1 h2
  omega

/-- `ohareToBicyclic` is surjective onto `Semigroup.BicyclicMonoid`, and the O'Hare generator `a`
is not invertible in `SpecialInverseMonoid ohareRelSet` (so the O'Hare monoid is not a group). -/
theorem surjective_ohareToBicyclic :
    Function.Surjective ohareToBicyclic ∧
      ¬ IsUnit (SpecialInverseMonoid.of ohareRelSet 0) := by
  refine ⟨fun x ↦ ?_, fun hu ↦ not_isUnit_bicyclic_p_ohare ?_⟩
  · refine ⟨SpecialInverseMonoid.mkWord ohareRelSet (ohareD ^ x.left * ohareA ^ x.right), ?_⟩
    have hd : ohareToBicyclic (SpecialInverseMonoid.mkWord ohareRelSet ohareD) =
        Semigroup.BicyclicMonoid.q := by simp [ohareD]
    have ha : ohareToBicyclic (SpecialInverseMonoid.mkWord ohareRelSet ohareA) =
        Semigroup.BicyclicMonoid.p := by simp [ohareA]
    rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hd, ha,
      Semigroup.BicyclicMonoid.q_pow_mul_p_pow]
  · simpa [ohareToBicyclic_of] using hu.map ohareToBicyclic

private lemma isMinimalInvertible_of_prefix_bicyclic {w : FreeMonoid (Fin 4 × Bool)}
    (hw_unit : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet w)) (hw_ne : w ≠ 1)
    (hpref : ∀ k : ℕ, 0 < k → k < w.toList.length →
      ohareToBicyclic
        (SpecialInverseMonoid.mkWord ohareRelSet (FreeMonoid.ofList (w.toList.take k))) =
          Semigroup.BicyclicMonoid.p) :
    FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord ohareRelSet) w := by
  refine ⟨hw_ne, hw_unit, fun p q hpq hp1 hq1 hp_unit ↦ ?_⟩
  have hlen : w.toList.length = p.toList.length + q.toList.length := by
    rw [hpq, FreeMonoid.toList_mul, List.length_append]
  have hp_pos : 0 < p.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hp1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have hq_pos : 0 < q.toList.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hq1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
  have htake : FreeMonoid.ofList (w.toList.take p.toList.length) = p := by
    rw [hpq, FreeMonoid.toList_mul, List.take_left, FreeMonoid.ofList_toList]
  have hp_img := hpref p.toList.length hp_pos (by omega)
  rw [htake] at hp_img
  exact not_isUnit_bicyclic_p_ohare (hp_img ▸ hp_unit.map ohareToBicyclic)

/-- Each of the four O'Hare pieces `abcd`, `acd`, `ad`, `abbcd` is a minimal invertible piece in
`SpecialInverseMonoid ohareRelSet`, and `[abcd, acd, ad, abbcd, acd]` is the unique minimal
invertible piece decomposition of `ohareRel`. -/
theorem ohare_minPieces :
    relatorMinPieceList ohareRelSet ohareRel (Set.mem_singleton ohareRel) =
      [ohareAlpha, ohareBeta, ohareGamma, ohareDelta, ohareBeta] := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := ohare_benois_prefixes_mem_benoisV
  let L := [ohareAlpha, ohareBeta, ohareGamma, ohareDelta, ohareBeta]
  have hprod : L.prod = ohareRel := by simp [L, ohareRel, mul_assoc]
  have hcuts : ∀ L₁ L₂ : List (FreeMonoid (Fin 4 × Bool)),
      L = L₁ ++ L₂ → L₁ ≠ [] → L₂ ≠ [] →
      (FreeMonoid.toFreeGroup L₁.prod)⁻¹ ∈ benoisV ohareRelSet := by
    intro L₁ L₂ hsplit hL₁ hL₂
    have hlen := congrArg List.length hsplit
    have h1 : 0 < L₁.length := List.length_pos_iff.mpr hL₁
    have h2 : 0 < L₂.length := List.length_pos_iff.mpr hL₂
    have hLlen : L.length = 5 := rfl
    rw [List.length_append, hLlen] at hlen
    have hlt5 : L₁.length < 5 := by omega
    have htake : L.take L₁.length = L₁ := by
      rw [hsplit, List.take_left]
    rw [← htake]
    interval_cases hlen1 : L₁.length
    · simpa [L, hlen1] using hc1
    · simpa [L, hlen1, mul_assoc] using hc2
    · simpa [L, hlen1, mul_assoc] using hc3
    · simpa [L, hlen1, mul_assoc] using hc4
  have hu_α : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAlpha) :=
    benois_pieces_isUnit (Set.mem_singleton ohareRel) hprod hcuts (by simp [L])
  have hu_β : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareBeta) :=
    benois_pieces_isUnit (Set.mem_singleton ohareRel) hprod hcuts (by simp [L])
  have hu_γ : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareGamma) :=
    benois_pieces_isUnit (Set.mem_singleton ohareRel) hprod hcuts (by simp [L])
  have hu_δ : IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareDelta) :=
    benois_pieces_isUnit (Set.mem_singleton ohareRel) hprod hcuts (by simp [L])
  have hmin_α :
      FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord ohareRelSet) ohareAlpha := by
    refine isMinimalInvertible_of_prefix_bicyclic hu_α (by decide) fun k hk0 hklt ↦ ?_
    have hlen : ohareAlpha.toList.length = 4 := rfl
    rw [hlen] at hklt
    interval_cases k <;>
      simp [ohareAlpha, ohareA, ohareB, ohareC, ohareD]
  have hmin_β :
      FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord ohareRelSet) ohareBeta := by
    refine isMinimalInvertible_of_prefix_bicyclic hu_β (by decide) fun k hk0 hklt ↦ ?_
    have hlen : ohareBeta.toList.length = 3 := rfl
    rw [hlen] at hklt
    interval_cases k <;>
      simp [ohareBeta, ohareA, ohareC, ohareD]
  have hmin_γ :
      FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord ohareRelSet) ohareGamma := by
    refine isMinimalInvertible_of_prefix_bicyclic hu_γ (by decide) fun k hk0 hklt ↦ ?_
    have hlen : ohareGamma.toList.length = 2 := rfl
    rw [hlen] at hklt
    interval_cases k
    simp [ohareGamma, ohareA, ohareD]
  have hmin_δ :
      FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord ohareRelSet) ohareDelta := by
    refine isMinimalInvertible_of_prefix_bicyclic hu_δ (by decide) fun k hk0 hklt ↦ ?_
    have hlen : ohareDelta.toList.length = 5 := rfl
    rw [hlen] at hklt
    interval_cases k <;>
      simp [ohareDelta, ohareA, ohareB, ohareC, ohareD]
  symm
  refine relatorMinPieceList_unique (Set.mem_singleton ohareRel) (fun u hu ↦ ?_) hprod
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact hmin_α
  · exact hmin_β
  · exact hmin_γ
  · exact hmin_δ
  · exact hmin_β

/-- Each of the four O'Hare pieces `ohareAlpha`, `ohareBeta`, `ohareGamma`, and `ohareDelta`
represents an invertible element in `SpecialInverseMonoid ohareRelSet`. -/
theorem isUnit_ohare_pieces :
    IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareAlpha) ∧
      IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareBeta) ∧
      IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareGamma) ∧
      IsUnit (SpecialInverseMonoid.mkWord ohareRelSet ohareDelta) := by
  have hmin : ∀ v ∈ [ohareAlpha, ohareBeta, ohareGamma, ohareDelta, ohareBeta],
      IsUnit (SpecialInverseMonoid.mkWord ohareRelSet v) := by
    intro v hv
    rw [← ohare_minPieces] at hv
    exact (isMinimalInvertible_of_mem_relatorMinPieceList (Set.mem_singleton ohareRel) hv).2.1
  exact ⟨hmin _ (by simp), hmin _ (by simp), hmin _ (by simp), hmin _ (by simp)⟩

private lemma eq_of_refines_minimalPieces {β M : Type*} [Monoid M] (π : FreeMonoid β →* M)
    {B K : List (FreeMonoid β)}
    (hB : ∀ u ∈ B, u ≠ 1 ∧ IsUnit (π u))
    (hK : ∀ v ∈ K, FreeMonoid.IsMinimalInvertible π v)
    (hprod : B.prod = K.prod)
    (href : ∀ K₁ K₂ : List (FreeMonoid β), K = K₁ ++ K₂ → K₁ ≠ [] →
      ∃ B₁ B₂ : List (FreeMonoid β), B = B₁ ++ B₂ ∧ B₁ ≠ [] ∧ B₁.prod = K₁.prod) :
    B = K := by
  induction K generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      have hb_ne := (hB b List.mem_cons_self).1
      have hlen := congrArg (fun w : FreeMonoid β ↦ w.toList.length) hprod
      simp only [List.prod_cons, List.prod_nil, FreeMonoid.toList_mul, List.length_append,
        FreeMonoid.toList_one, List.length_nil] at hlen
      exact False.elim (hb_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))))
  | cons m ms ih =>
    obtain ⟨B₁, B₂, hB_split, hB₁_ne, hB₁_prod⟩ := href [m] ms rfl (List.cons_ne_nil _ _)
    rw [List.prod_singleton] at hB₁_prod
    have hm_min : FreeMonoid.IsMinimalInvertible π m := hK m List.mem_cons_self
    cases B₁ with
    | nil => exact False.elim (hB₁_ne rfl)
    | cons b bs =>
      have hbs_nil : bs = [] := by
        cases bs with
        | nil => rfl
        | cons b₂ bs₂ =>
          have hb_info := hB b (by rw [hB_split]; exact List.mem_append_left _ List.mem_cons_self)
          have hb₂_ne := (hB b₂ (by
            rw [hB_split]
            exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have htail_ne : (b₂ :: bs₂).prod ≠ 1 := fun h1 ↦ by
            have hlen := congrArg (fun w : FreeMonoid β ↦ w.toList.length) h1
            simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append,
              FreeMonoid.toList_one, List.length_nil] at hlen
            exact hb₂_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
          rw [List.prod_cons] at hB₁_prod
          exact False.elim
            (hm_min.2.2 b (b₂ :: bs₂).prod hB₁_prod.symm hb_info.1 htail_ne hb_info.2)
      subst hbs_nil; rw [List.prod_singleton] at hB₁_prod; subst hB₁_prod
      simp only [List.singleton_append] at hB_split; subst hB_split
      have hprod' : B₂.prod = ms.prod := by
        have hlist := congrArg FreeMonoid.toList hprod
        simp only [List.prod_cons, FreeMonoid.toList_mul] at hlist
        exact FreeMonoid.ext (List.append_cancel_left hlist)
      congr 1
      refine ih (fun u hu ↦ hB u (List.mem_cons_of_mem _ hu))
        (fun v hv ↦ hK v (List.mem_cons_of_mem _ hv)) hprod' fun K₁ K₂ hms_split hK₁_ne ↦ ?_
      obtain ⟨C₁, C₂, hC_split, hC₁_ne, hC₁_prod⟩ :=
        href (b :: K₁) K₂ (by simp [hms_split]) (List.cons_ne_nil _ _)
      cases C₁ with
      | nil => exact False.elim (hC₁_ne rfl)
      | cons c cs =>
        obtain ⟨rfl, htail_eq⟩ := List.cons.inj hC_split
        have hcs_prod : cs.prod = K₁.prod := by
          have hlist := congrArg FreeMonoid.toList hC₁_prod
          simp only [List.prod_cons, FreeMonoid.toList_mul] at hlist
          exact FreeMonoid.ext (List.append_cancel_left hlist)
        have hcs_ne : cs ≠ [] := fun hnil ↦ by
          rw [hnil, List.prod_nil] at hcs_prod
          cases K₁ with
          | nil => exact hK₁_ne rfl
          | cons k ks =>
            have hk_ne := (hK k (List.mem_cons_of_mem _
              (by rw [hms_split]; exact List.mem_append_left _ List.mem_cons_self))).1
            have hlen := congrArg (fun w : FreeMonoid β ↦ w.toList.length) hcs_prod.symm
            simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append,
              FreeMonoid.toList_one, List.length_nil] at hlen
            exact hk_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
        exact ⟨cs, C₂, htail_eq, hcs_ne, hcs_prod⟩

/-- Applied to the O'Hare presentation `[ohareRel]`, the computable Benois algorithm
`benoisDecompose [ohareRel] ohareRel` returns `[abcd, acd, ad, abbcd, acd]`, coinciding with the
exact minimal invertible piece decomposition of `ohareRel`. -/
theorem ohare_benoisDecompose :
    benoisDecompose [ohareRel] ohareRel =
      [ohareAlpha, ohareBeta, ohareGamma, ohareDelta, ohareBeta] ∧
    benoisDecompose [ohareRel] ohareRel =
      relatorMinPieceList ohareRelSet ohareRel (Set.mem_singleton ohareRel) := by
  have hset : ({w : FreeMonoid (Fin 4 × Bool) | w ∈ [ohareRel]} : Set _) = ohareRelSet := by
    ext w; simp [ohareRelSet]
  let K := [ohareAlpha, ohareBeta, ohareGamma, ohareDelta, ohareBeta]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := ohare_benois_prefixes_mem_benoisV
  have hB : ∀ u ∈ benoisDecompose [ohareRel] ohareRel,
      u ≠ 1 ∧ IsUnit (SpecialInverseMonoid.mkWord ohareRelSet u) := fun u hu ↦ by
    rw [← hset]
    exact ⟨ne_one_of_mem_benoisDecompose hu, benoisDecompose_isUnit (by simp) hu⟩
  have hK : ∀ v ∈ K, FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord ohareRelSet) v :=
    fun v hv ↦ isMinimalInvertible_of_mem_relatorMinPieceList (Q := ohareRelSet)
      (Set.mem_singleton ohareRel) (by rw [ohare_minPieces]; exact hv)
  have hprod : (benoisDecompose [ohareRel] ohareRel).prod = K.prod := by
    rw [benoisDecompose_prod]; simp [K, ohareRel, mul_assoc]
  have href : ∀ K₁ K₂ : List (FreeMonoid (Fin 4 × Bool)), K = K₁ ++ K₂ → K₁ ≠ [] →
      ∃ B₁ B₂ : List (FreeMonoid (Fin 4 × Bool)),
        benoisDecompose [ohareRel] ohareRel = B₁ ++ B₂ ∧ B₁ ≠ [] ∧ B₁.prod = K₁.prod := by
    intro K₁ K₂ hK_split hK₁_ne
    have hK₁_pref : K₁.prod.toList <+: ohareRel.toList := by
      refine ⟨K₂.prod.toList, ?_⟩
      have hKp : K.prod = ohareRel := by simp [K, ohareRel, mul_assoc]
      rw [← FreeMonoid.toList_mul, ← List.prod_append, ← hK_split, hKp]
    have hK₁_ne_one : K₁.prod ≠ 1 := by
      cases K₁ with
      | nil => exact False.elim (hK₁_ne rfl)
      | cons k ks =>
        have hk_ne := (hK k (by rw [hK_split]; exact List.mem_append_left _ List.mem_cons_self)).1
        intro h1
        have hlen := congrArg (fun w : FreeMonoid (Fin 4 × Bool) ↦ w.toList.length) h1
        simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append,
          FreeMonoid.toList_one, List.length_nil] at hlen
        exact hk_ne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
    have hK₁_V : (FreeMonoid.toFreeGroup K₁.prod)⁻¹ ∈ benoisV {w | w ∈ [ohareRel]} := by
      rw [hset]
      have hlen := congrArg List.length hK_split
      have h1 : 0 < K₁.length := List.length_pos_iff.mpr hK₁_ne
      have hKlen : K.length = 5 := rfl
      rw [List.length_append, hKlen] at hlen
      have hle5 : K₁.length ≤ 5 := by omega
      have htake : K.take K₁.length = K₁ := by rw [hK_split, List.take_left]
      rw [← htake]
      interval_cases hlen1 : K₁.length
      · simpa [K, hlen1] using hc1
      · simpa [K, hlen1, mul_assoc] using hc2
      · simpa [K, hlen1, mul_assoc] using hc3
      · simpa [K, hlen1, mul_assoc] using hc4
      · have hr_inv : (FreeMonoid.toFreeGroup ohareRel)⁻¹ ∈ benoisV ohareRelSet := by
          rw [← FreeMonoid.toFreeGroup_wordInv, benoisV_def]
          exact Submonoid.subset_closure ⟨FreeMonoid.wordInv ohareRel, mem_benoisSigma_iff.mpr
            ⟨ohareRel, Set.mem_singleton _, Or.inr (List.prefix_refl _)⟩, rfl⟩
        simpa [K, hlen1, ohareRel, mul_assoc] using hr_inv
    exact (benoisDecompose_prefix_iff (by simp) hK₁_pref hK₁_ne_one).mp hK₁_V
  have heq : benoisDecompose [ohareRel] ohareRel = K :=
    eq_of_refines_minimalPieces (SpecialInverseMonoid.mkWord ohareRelSet) hB hK hprod href
  exact ⟨heq, heq.trans ohare_minPieces.symm⟩

end Papers.arxiv_2103_02995
end
