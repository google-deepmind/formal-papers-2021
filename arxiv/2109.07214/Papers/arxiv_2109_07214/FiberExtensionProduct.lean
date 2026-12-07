/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Instances.BrouwerCantor
import Papers.arxiv_2109_07214.FiberExtension

/-!
# Fiberwise Homeomorphism Extension for Countable Cantor Products (Lemma 4.2)

Specializations of `exists_fiberwise_homeomorph_extend_cantor` to arbitrary fiber spaces
homeomorphic to `ℕ → Bool` (including the ternary Cantor set `cantorSet`, yielding the exact
statement of Lemma 4.2 in `arXiv:2109.07214`), countable nonempty products `S → (ℕ → Bool)`, and
countably infinite binary cubes `B → Bool`.

## Main declarations

- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_of_homeomorph_cantor`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_of_homeomorph_cantor_of_compact`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_cantorSet`
- `Papers.arxiv_2109_07214.nonempty_homeomorph_pi_bool_of_countable_infinite`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_countable_pi`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_countable_pi_of_compact`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_countable_bool_pi`
- `Papers.arxiv_2109_07214.exists_fiberwise_homeomorph_extend_countable_bool_pi_of_compact`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 4,
  Lemma 4.2 (lines 393–422) and Theorem 4.1 (lines 450–459).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Topology

namespace Papers.arxiv_2109_07214

/-- Generalization of fiberwise homeomorphism extension to any fiber space `Z` homeomorphic to
`ℕ → Bool`. -/
theorem exists_fiberwise_homeomorph_extend_of_homeomorph_cantor
    {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : HasCoveringDimLE X 0) [TopologicalSpace Y] [TopologicalSpace Z]
    (heZ : Nonempty (Z ≃ₜ (ℕ → Bool)))
    {P' : Set (X × Z)} {K' : Set (Y × Z)}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {z : Z | (x, z) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {z : Z | (y, z) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × Z) ≃ₜ (Y × Z),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x z, (F (x, z)).1 = g x) := by
  obtain ⟨e⟩ := heZ
  let eX : (X × Z) ≃ₜ (X × (ℕ → Bool)) := (Homeomorph.refl X).prodCongr e
  let eY : (Y × Z) ≃ₜ (Y × (ℕ → Bool)) := (Homeomorph.refl Y).prodCongr e
  let P'' : Set (X × (ℕ → Bool)) := eX '' P'
  let K'' : Set (Y × (ℕ → Bool)) := eY '' K'
  have hP''c : IsClosed P'' := eX.isClosed_image.mpr hP'c
  have hK''c : IsClosed K'' := eY.isClosed_image.mpr hK'c
  have hP''nd (x : X) : IsNowhereDense {c : ℕ → Bool | (x, c) ∈ P''} := by
    have heq : {c : ℕ → Bool | (x, c) ∈ P''} = e '' {z : Z | (x, z) ∈ P'} := by
      ext c
      simp only [P'', mem_ofPred_eq, mem_image, eX, Homeomorph.coe_prodCongr, Prod.ext_iff]
      constructor
      · rintro ⟨⟨x', z⟩, hzP, rfl, rfl⟩
        exact ⟨z, hzP, rfl⟩
      · rintro ⟨z, hzP, rfl⟩
        exact ⟨(x, z), hzP, rfl, rfl⟩
    rw [heq]
    exact e.isInducing.isNowhereDense_image (hP'nd x)
  have hK''nd (y : Y) : IsNowhereDense {c : ℕ → Bool | (y, c) ∈ K''} := by
    have heq : {c : ℕ → Bool | (y, c) ∈ K''} = e '' {z : Z | (y, z) ∈ K'} := by
      ext c
      simp only [K'', mem_ofPred_eq, mem_image, eY, Homeomorph.coe_prodCongr, Prod.ext_iff]
      constructor
      · rintro ⟨⟨y', z⟩, hzK, rfl, rfl⟩
        exact ⟨z, hzK, rfl⟩
      · rintro ⟨z, hzK, rfl⟩
        exact ⟨(y, z), hzK, rfl, rfl⟩
    rw [heq]
    exact e.isInducing.isNowhereDense_image (hK'nd y)
  let f'' : P'' ≃ₜ K'' := ((eX.image P').symm.trans f).trans (eY.image K')
  have hf''_comm (p : P'') : g p.1.1 = (f'' p).1.1 := by
    obtain ⟨p₀, hp₀, hp₀eq⟩ := p.2
    have hpeq : p = eX.image P' ⟨p₀, hp₀⟩ := Subtype.ext hp₀eq.symm
    rw [hpeq]
    change g p₀.1 = (eY (f ((eX.image P').symm (eX.image P' ⟨p₀, hp₀⟩))).1).1
    rw [(eX.image P').symm_apply_apply]
    exact hfg ⟨p₀, hp₀⟩
  obtain ⟨F'', hF''_ext, hF''_fst⟩ := exists_fiberwise_homeomorph_extend_cantor
    hX hP''c hK''c hP''nd hK''nd f'' g hf''_comm
  refine ⟨(eX.trans F'').trans eY.symm, fun p ↦ ?_, fun x z ↦ ?_⟩
  · have himg : F'' (eX p.1) = (eY (f ((eX.image P').symm (eX.image P' p))).1) :=
      hF''_ext (eX.image P' p)
    rw [(eX.image P').symm_apply_apply] at himg
    change eY.symm (F'' (eX p.1)) = (f p).1
    rw [himg, eY.symm_apply_apply]
  · change (eY.symm (F'' (eX (x, z)))).1 = g x
    have hfst : (F'' (eX (x, z))).1 = g x := hF''_fst x (e z)
    dsimp only [eY, Homeomorph.prodCongr_symm, Homeomorph.refl_symm]
    change (F'' (eX (x, z))).1 = g x
    exact hfst

/-- Compact Hausdorff zero-dimensional specialization for any fiber space `Z` homeomorphic to
`ℕ → Bool`. -/
theorem exists_fiberwise_homeomorph_extend_of_homeomorph_cantor_of_compact
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (heZ : Nonempty (Z ≃ₜ (ℕ → Bool)))
    {P' : Set (X × Z)} {K' : Set (Y × Z)}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {z : Z | (x, z) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {z : Z | (y, z) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × Z) ≃ₜ (Y × Z),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x z, (F (x, z)).1 = g x) :=
  exists_fiberwise_homeomorph_extend_of_homeomorph_cantor
    (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X)
    heZ hP'c hK'c hP'nd hK'nd f g hfg

/-- **Lemma 4.2** on the ternary Cantor set `cantorSet`: fiberwise homeomorphism extension over
zero-dimensional paracompact Hausdorff bases. -/
theorem exists_fiberwise_homeomorph_extend_cantorSet
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : HasCoveringDimLE X 0) [TopologicalSpace Y]
    {P' : Set (X × cantorSet)} {K' : Set (Y × cantorSet)}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {c : cantorSet | (x, c) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {c : cantorSet | (y, c) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × cantorSet) ≃ₜ (Y × cantorSet),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x c, (F (x, c)).1 = g x) :=
  exists_fiberwise_homeomorph_extend_of_homeomorph_cantor
    hX ⟨cantorSetHomeomorphNatToBool⟩ hP'c hK'c hP'nd hK'nd f g hfg

private lemma not_isOpen_singleton_pi_cantor {S : Type*} [Nonempty S]
    (x : S → (ℕ → Bool)) : ¬ IsOpen ({x} : Set (S → (ℕ → Bool))) := by
  classical
  intro hopen
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hopen x rfl
  let s₀ : S := Classical.arbitrary S
  have hy_ex : ∃ y : ℕ → Bool, y ≠ x s₀ ∧ (s₀ ∈ I → y ∈ u s₀) := by
    by_cases hs₀ : s₀ ∈ I
    · have hnot_sub : ¬ (u s₀).Subsingleton := by
        intro hsub
        have heq : u s₀ = {x s₀} := hsub.eq_singleton_of_mem (hu s₀ hs₀).2
        exact not_isOpen_singleton_nat_bool (x s₀) (heq ▸ (hu s₀ hs₀).1)
      rw [Set.not_subsingleton_iff] at hnot_sub
      obtain ⟨a, ha, b, hb, hab⟩ := hnot_sub
      by_cases hax : a = x s₀
      · exact ⟨b, hax ▸ hab.symm, fun _ ↦ hb⟩
      · exact ⟨a, hax, fun _ ↦ ha⟩
    · refine ⟨fun n ↦ !(x s₀ n), fun heq ↦ ?_, fun hmem ↦ (hs₀ hmem).elim⟩
      exact Bool.not_ne_self (x s₀ 0) (congrFun heq 0)
  obtain ⟨y, hy_ne, hy_mem⟩ := hy_ex
  have hmem : Function.update x s₀ y ∈ ({x} : Set (S → (ℕ → Bool))) := by
    refine hIu fun s hs ↦ ?_
    by_cases hss₀ : s = s₀
    · subst hss₀
      simpa using hy_mem hs
    · simpa [Function.update_of_ne hss₀] using (hu s hs).2
  exact hy_ne (by simpa using congrFun (mem_singleton_iff.mp hmem) s₀)

private lemma nonempty_homeomorph_pi_cantor_of_countable_nonempty
    (S : Type*) [Countable S] [Nonempty S] :
    Nonempty ((S → (ℕ → Bool)) ≃ₜ (ℕ → Bool)) :=
  nonempty_homeomorph_nat_bool_of_no_isolated (S → (ℕ → Bool)) not_isOpen_singleton_pi_cantor

/-- Every countably infinite product `B → Bool` is homeomorphic to `ℕ → Bool`. -/
theorem nonempty_homeomorph_pi_bool_of_countable_infinite
    (B : Type*) [Countable B] [Infinite B] :
    Nonempty ((B → Bool) ≃ₜ (ℕ → Bool)) :=
  nonempty_homeomorph_nat_bool_of_no_isolated (B → Bool) not_isOpen_singleton_pi

/-- Fiberwise homeomorphism extension with fiber `S → (ℕ → Bool)` for any nonempty countable
coordinate set `S`. -/
theorem exists_fiberwise_homeomorph_extend_countable_pi
    {X Y S : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : HasCoveringDimLE X 0) [TopologicalSpace Y] [Countable S] [Nonempty S]
    {P' : Set (X × (S → (ℕ → Bool)))} {K' : Set (Y × (S → (ℕ → Bool)))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {z : S → (ℕ → Bool) | (x, z) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {z : S → (ℕ → Bool) | (y, z) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × (S → (ℕ → Bool))) ≃ₜ (Y × (S → (ℕ → Bool))),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x z, (F (x, z)).1 = g x) :=
  exists_fiberwise_homeomorph_extend_of_homeomorph_cantor hX
    (nonempty_homeomorph_pi_cantor_of_countable_nonempty S)
    hP'c hK'c hP'nd hK'nd f g hfg

/-- Compact Hausdorff zero-dimensional specialization of fiberwise homeomorphism extension with
fiber `S → (ℕ → Bool)`. -/
theorem exists_fiberwise_homeomorph_extend_countable_pi_of_compact
    {X Y S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [TopologicalSpace Y] [Countable S] [Nonempty S]
    {P' : Set (X × (S → (ℕ → Bool)))} {K' : Set (Y × (S → (ℕ → Bool)))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {z : S → (ℕ → Bool) | (x, z) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {z : S → (ℕ → Bool) | (y, z) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × (S → (ℕ → Bool))) ≃ₜ (Y × (S → (ℕ → Bool))),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x z, (F (x, z)).1 = g x) :=
  exists_fiberwise_homeomorph_extend_countable_pi
    (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X)
    hP'c hK'c hP'nd hK'nd f g hfg

/-- Fiberwise homeomorphism extension with fiber `B → Bool` for any countably infinite coordinate
set `B`. -/
theorem exists_fiberwise_homeomorph_extend_countable_bool_pi
    {X Y B : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (hX : HasCoveringDimLE X 0) [TopologicalSpace Y] [Countable B] [Infinite B]
    {P' : Set (X × (B → Bool))} {K' : Set (Y × (B → Bool))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {z : B → Bool | (x, z) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {z : B → Bool | (y, z) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × (B → Bool)) ≃ₜ (Y × (B → Bool)),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x z, (F (x, z)).1 = g x) :=
  exists_fiberwise_homeomorph_extend_of_homeomorph_cantor hX
    (nonempty_homeomorph_pi_bool_of_countable_infinite B)
    hP'c hK'c hP'nd hK'nd f g hfg

/-- Compact Hausdorff zero-dimensional specialization of fiberwise homeomorphism extension with
fiber `B → Bool`. -/
theorem exists_fiberwise_homeomorph_extend_countable_bool_pi_of_compact
    {X Y B : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [TopologicalSpace Y] [Countable B] [Infinite B]
    {P' : Set (X × (B → Bool))} {K' : Set (Y × (B → Bool))}
    (hP'c : IsClosed P') (hK'c : IsClosed K')
    (hP'nd : ∀ x : X, IsNowhereDense {z : B → Bool | (x, z) ∈ P'})
    (hK'nd : ∀ y : Y, IsNowhereDense {z : B → Bool | (y, z) ∈ K'})
    (f : P' ≃ₜ K') (g : X ≃ₜ Y) (hfg : ∀ p : P', g p.1.1 = (f p).1.1) :
    ∃ F : (X × (B → Bool)) ≃ₜ (Y × (B → Bool)),
      (∀ p : P', F p.1 = (f p).1) ∧ (∀ x z, (F (x, z)).1 = g x) :=
  exists_fiberwise_homeomorph_extend_countable_bool_pi
    (hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace X)
    hP'c hK'c hP'nd hK'nd f g hfg

end Papers.arxiv_2109_07214
