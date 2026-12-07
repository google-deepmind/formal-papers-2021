/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Dimension.MichaelSelection
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Papers.arxiv_2109_07214.Negligible

import PaperLib.Topology.Dimension.ShchepinCantorCube
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Metrizable.CardinalInvariants
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Homeomorph.Lemmas
import Papers.arxiv_2109_07214.CantorCubeExtension

/-!
# Theorem 1.1 (``) via Shchepin's Characterization of Cantor Cubes

This module proves **Theorem 1.1 (``)** of `arXiv:2109.07214`:
1. `exists_homeomorph_extend_of_isAbsoluteExtensorForCompactZeroDim`: if $X$ and $Y$ are compact
   Hausdorff zero-dimensional absolute extensors for zero-dimensional compacta of the same weight
   $w(X) = w(Y)$ with negligible singletons, and $P \subseteq X$, $K \subseteq Y$ are closed
   negligible subsets, then every homeomorphism $f : P \simeqₜ K$ extends to a homeomorphism
   $F : X \simeqₜ Y$ (deduced from
   `exists_homeomorph_cantorCube_of_isAbsoluteExtensorForCompactZeroDim` and Theorem 1.2
   `exists_homeomorph_cantorCube_extend_of_isNegligible`).
2. `exists_homeomorph_extend_of_isAbsoluteExtensorForZeroDim`: the $\mathrm{AE}(0)$ formulation.
3. **Joint non-vacuity** (`exists_nontrivial_ae_zeroDim_extension_witness`): explicit inhabited
   witness on distinct uncountable zero-dimensional `AE(0)` spaces.

## Main declarations

- `Papers.arxiv_2109_07214.exists_homeomorph_extend_of_isAbsoluteExtensorForCompactZeroDim`,
  `Papers.arxiv_2109_07214.exists_homeomorph_extend_of_isAbsoluteExtensorForZeroDim`
  (Theorem 1.1)
- `Papers.arxiv_2109_07214.exists_nontrivial_ae_zeroDim_extension_witness`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 1
  (Theorem 1.1 `` and its deduction via Shchepin's `\cite[Theorem 1]{sc}` and
  Theorem 1.2 ``, lines 165–179).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Ordinal Topology

namespace Papers.arxiv_2109_07214

universe u

section MainCharacterizationAndAnalogue

/-- **Theorem 1.1 (``)**: Let $X$ and $Y$ be compact Hausdorff zero-dimensional
absolute extensors for zero-dimensional compacta of the same weight $w(X) = w(Y)$ with negligible
singletons, and let $P \subseteq X$ and $K \subseteq Y$ be closed negligible subsets. Then every
homeomorphism $f : P \simeqₜ K$ extends to a homeomorphism $F : X \simeqₜ Y$. -/
theorem exists_homeomorph_extend_of_isAbsoluteExtensorForCompactZeroDim
    {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    (hX_AE : IsAbsoluteExtensorForCompactZeroDim.{u, u} X)
    (hY_AE : IsAbsoluteExtensorForCompactZeroDim.{u, u} Y)
    (hw_eq : topologicalWeight X = topologicalWeight Y)
    (hX_pts : ∀ x : X, IsNegligible ({x} : Set X))
    (hY_pts : ∀ y : Y, IsNegligible ({y} : Set Y))
    {P : Set X} {K : Set Y} (hP : IsClosed P) (hK : IsClosed K)
    (hP_neg : IsNegligible P) (hK_neg : IsNegligible K)
    (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ Y, ∀ x : P, F x.1 = (f x).1 := by
  rcases isEmpty_or_nonempty X with hX_emp | hX_ne
  · have hw0 : topologicalWeight Y = 0 := hw_eq ▸ topologicalWeight_of_isEmpty X
    have _ : IsEmpty Y := (topologicalWeight_eq_zero_iff Y).mp hw0
    refine ⟨Homeomorph.empty, fun x ↦ isEmptyElim x.1⟩
  · have _ : Nonempty X := hX_ne
    obtain ⟨x₀⟩ := hX_ne
    have hwX_inf : Cardinal.aleph0 ≤ topologicalWeight X := by
      by_contra! hfin
      have hntX : Nontrivial X := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        have hsing : ({x₀} : Set X) = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀
        have hw1 : 0 < topologicalWeight X := by
          by_contra! hle0
          have hw_z : topologicalWeight X = 0 := le_bot_iff.mp hle0
          exact not_isEmpty_of_nonempty X ((topologicalWeight_eq_zero_iff X).mp hw_z)
        exact hX_pts x₀ ∅ (fun _ h ↦ h.elim) (by simpa using hw1)
          ⟨x₀, Set.sInter_empty.symm ▸ Set.mem_univ x₀⟩ (by rw [Set.sInter_empty, hsing])
      obtain ⟨ℬ, hℬ, hℬ_c⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
      have hℬ_fin : ℬ.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hℬ_c ▸ hfin)
      let 𝒰 : Set (Set X) := {U ∈ ℬ | x₀ ∈ U}
      have h𝒰_fin : 𝒰.Finite := hℬ_fin.subset fun _ h ↦ h.1
      have hx₀_open : IsOpen ({x₀} : Set X) := by
        have heq : ⋂₀ 𝒰 = ({x₀} : Set X) := by
          refine Subset.antisymm (fun y hy ↦ ?_)
            (Set.singleton_subset_iff.mpr fun U hU ↦ hU.2)
          by_contra hne
          obtain ⟨U, hUℬ, hx₀U, hy_not⟩ :=
            hℬ.exists_subset_of_mem_open (Set.mem_compl_singleton_iff.mpr (Ne.symm hne))
              isClosed_singleton.isOpen_compl
          exact Set.mem_compl_singleton_iff.mp (hy_not (Set.mem_sInter.mp hy U ⟨hUℬ, hx₀U⟩)) rfl
        rw [← heq]
        exact h𝒰_fin.isOpen_sInter fun U hU ↦ hℬ.isOpen hU.1
      have hw_gt1 : 1 < topologicalWeight X := by
        by_contra! hle1
        rcases lt_or_eq_of_le hle1 with hlt1 | heq1
        · have hw0 : topologicalWeight X = 0 := by
            have hlt_succ : topologicalWeight X < Order.succ 0 := by simp [hlt1]
            exact le_bot_iff.mp (Order.le_of_lt_succ hlt_succ)
          exact not_isEmpty_of_nonempty X ((topologicalWeight_eq_zero_iff X).mp hw0)
        · obtain ⟨y₀, hy₀⟩ := exists_ne x₀
          have hℬ_ne : ℬ.Nonempty := by
            obtain ⟨U, hUℬ, _, _⟩ := hℬ.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
            exact ⟨U, hUℬ⟩
          obtain ⟨U₀, hU₀ℬ⟩ := hℬ_ne
          have hℬ_single : ℬ = {U₀} := by
            have hcard1 : #↥ℬ = 1 := hℬ_c.trans heq1
            obtain ⟨e1⟩ := Cardinal.eq.mp (hcard1.trans Cardinal.mk_punit.symm)
            ext U
            simp only [Set.mem_singleton_iff]
            refine ⟨fun hU ↦ congrArg Subtype.val
              (e1.injective (Subsingleton.elim (e1 ⟨U, hU⟩) (e1 ⟨U₀, hU₀ℬ⟩))),
              fun h ↦ h ▸ hU₀ℬ⟩
          obtain ⟨V, hVℬ, hx₀V, hy₀_not⟩ :=
            hℬ.exists_subset_of_mem_open (Set.mem_compl_singleton_iff.mpr (Ne.symm hy₀))
              isClosed_singleton.isOpen_compl
          obtain ⟨W, hWℬ, hy₀W, _⟩ :=
            hℬ.exists_subset_of_mem_open (Set.mem_univ y₀) isOpen_univ
          rw [hℬ_single] at hVℬ hWℬ
          have hVW : V = W := hVℬ.trans hWℬ.symm
          rw [← hVW] at hy₀W
          exact Set.mem_compl_singleton_iff.mp (hy₀_not hy₀W) rfl
      exact hX_pts x₀ {{x₀}} (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hx₀_open)
        (by simpa using hw_gt1) ⟨x₀, by simp⟩ (by simp)
    have hwY_inf : Cardinal.aleph0 ≤ topologicalWeight Y := hw_eq ▸ hwX_inf
    have hX_char (x : X) : pointCharacter x = topologicalWeight X :=
      (isNegligible_singleton_iff_pointCharacter_eq hwX_inf x).mp (hX_pts x)
    have hY_char (y : Y) : pointCharacter y = topologicalWeight Y :=
      (isNegligible_singleton_iff_pointCharacter_eq hwY_inf y).mp (hY_pts y)
    obtain ⟨IX, hIX_card, ⟨eX⟩⟩ :=
      exists_homeomorph_cantorCube_of_isAbsoluteExtensorForCompactZeroDim X hX_AE hwX_inf hX_char
    obtain ⟨IY, hIY_card, ⟨eY⟩⟩ :=
      exists_homeomorph_cantorCube_of_isAbsoluteExtensorForCompactZeroDim Y hY_AE hwY_inf hY_char
    obtain ⟨eI⟩ := Cardinal.eq.mp ((hIY_card.trans hw_eq.symm).trans hIX_card.symm)
    let eY' : Y ≃ₜ (IX → Bool) :=
      eY.trans (Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) eI)
    have _ : Infinite IX := Cardinal.infinite_iff.mpr (hIX_card ▸ hwX_inf)
    let P' : Set (IX → Bool) := eX '' P
    let K' : Set (IX → Bool) := eY' '' K
    have hP'_closed : IsClosed P' := eX.isClosed_image.mpr hP
    have hK'_closed : IsClosed K' := eY'.isClosed_image.mpr hK
    have hP'_neg : IsNegligible P' := (homeomorph_isNegligible_image_iff eX).mpr hP_neg
    have hK'_neg : IsNegligible K' := (homeomorph_isNegligible_image_iff eY').mpr hK_neg
    let f' : P' ≃ₜ K' := ((eX.image P).symm.trans f).trans (eY'.image K)
    obtain ⟨F', hF'⟩ := exists_homeomorph_cantorCube_extend_of_isNegligible
      hP'_closed hK'_closed hP'_neg hK'_neg f'
    refine ⟨(eX.trans F').trans eY'.symm, fun x ↦ ?_⟩
    have hval := hF' (eX.image P x)
    change eY'.symm (F' ((eX.image P x : P') : IX → Bool)) = (f x).1
    rw [hval]
    change eY'.symm (eY' (f ((eX.image P).symm (eX.image P x))).1) = (f x).1
    rw [(eX.image P).symm_apply_apply x, eY'.symm_apply_apply]

/-- **Theorem 1.1 (``) for general zero-dimensional extensors ($\mathrm{AE}(0)$)**:
if $X$ and $Y$ are compact Hausdorff zero-dimensional absolute extensors for spaces of covering
dimension at most $0$ with $w(X) = w(Y)$ and negligible singletons, and $P \subseteq X$,
$K \subseteq Y$ are closed negligible subsets, then every homeomorphism $f : P \simeqₜ K$ extends
to a homeomorphism $F : X \simeqₜ Y$. -/
theorem exists_homeomorph_extend_of_isAbsoluteExtensorForZeroDim
    {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    (hX_AE : IsAbsoluteExtensorForZeroDim.{u, u} X)
    (hY_AE : IsAbsoluteExtensorForZeroDim.{u, u} Y)
    (hw_eq : topologicalWeight X = topologicalWeight Y)
    (hX_pts : ∀ x : X, IsNegligible ({x} : Set X))
    (hY_pts : ∀ y : Y, IsNegligible ({y} : Set Y))
    {P : Set X} {K : Set Y} (hP : IsClosed P) (hK : IsClosed K)
    (hP_neg : IsNegligible P) (hK_neg : IsNegligible K) (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ Y, ∀ x : P, F x.1 = (f x).1 :=
  exists_homeomorph_extend_of_isAbsoluteExtensorForCompactZeroDim
    hX_AE.to_compact hY_AE.to_compact hw_eq hX_pts hY_pts hP hK hP_neg hK_neg f

/-- **Joint non-vacuity witness** for Theorem 1.1 (``) on two uncountable compact
zero-dimensional absolute extensors $X = (\omega_1 \to \mathrm{Bool})$ and
$Y = (\mathbb{N} \oplus \omega_1 \to \mathrm{Bool})$ of equal weight $\aleph_1$, with
nontrivial closed negligible Cantor subspaces $P \subseteq X$ and $K \subseteq Y$. -/
theorem exists_nontrivial_ae_zeroDim_extension_witness :
    let W₁ := (Order.succ Cardinal.aleph0.{0}).ord.ToType
    let X := W₁ → Bool
    let Y := (ℕ ⊕ W₁) → Bool
    IsAbsoluteExtensorForZeroDim.{0, 0} X ∧ IsAbsoluteExtensorForZeroDim.{0, 0} Y ∧
    topologicalWeight X = topologicalWeight Y ∧
    (∀ x : X, IsNegligible ({x} : Set X)) ∧ (∀ y : Y, IsNegligible ({y} : Set Y)) ∧
    ∃ (P : Set X) (K : Set Y),
      P.Nonempty ∧ K.Nonempty ∧ Nontrivial P ∧ Nontrivial K ∧
      IsClosed P ∧ IsClosed K ∧ IsNegligible P ∧ IsNegligible K ∧
      ∃ (f : P ≃ₜ K) (F : X ≃ₜ Y), ∀ x : P, F x.1 = (f x).1 := by
  classical
  let W₁ := (Order.succ Cardinal.aleph0.{0}).ord.ToType
  have hW₁_unc : Cardinal.aleph0.{0} < #W₁ :=
    (Cardinal.mk_ord_toType (Order.succ Cardinal.aleph0.{0})) ▸ Order.lt_succ Cardinal.aleph0.{0}
  have _ : Infinite W₁ := Cardinal.infinite_iff.mpr hW₁_unc.le
  have _ : Infinite (ℕ ⊕ W₁) := inferInstance
  have hw_eq : topologicalWeight (W₁ → Bool) = topologicalWeight ((ℕ ⊕ W₁) → Bool) := by
    rw [topologicalWeight_cantorCube, topologicalWeight_cantorCube,
      Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    exact (Cardinal.add_eq_right hW₁_unc.le hW₁_unc.le).symm
  let ι : ℕ ↪ W₁ := Infinite.natEmbedding W₁
  let P : Set (W₁ → Bool) := {x | ∀ w : W₁, w ∉ Set.range ι → x w = false}
  let K : Set ((ℕ ⊕ W₁) → Bool) := {y | ∀ w : W₁, y (Sum.inr w) = true}
  have hP_closed : IsClosed P := by
    have heq : P = ⋂ w : {w : W₁ // w ∉ Set.range ι},
        (fun x : W₁ → Bool ↦ x w.1) ⁻¹' ({false} : Set Bool) := by
      ext x; simp [P]
    rw [heq]
    exact isClosed_iInter fun w ↦ isClosed_singleton.preimage (continuous_apply w.1)
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ w : W₁,
        (fun y : (ℕ ⊕ W₁) → Bool ↦ y (Sum.inr w)) ⁻¹' ({true} : Set Bool) := by
      ext y; simp [K]
    rw [heq]
    exact isClosed_iInter fun w ↦ isClosed_singleton.preimage (continuous_apply (Sum.inr w))
  let p₀ : W₁ → Bool := fun _ ↦ false
  let p₁ : W₁ → Bool := fun w ↦ decide (w = ι 0)
  let k₀ : (ℕ ⊕ W₁) → Bool := fun _ ↦ true
  let k₁ : (ℕ ⊕ W₁) → Bool := fun z ↦ match z with | Sum.inl n => decide (n ≠ 0) | Sum.inr _ => true
  have hp₀ : p₀ ∈ P := fun _ _ ↦ rfl
  have hp₁ : p₁ ∈ P := fun w hw ↦ decide_eq_false (fun h ↦ hw ⟨0, h.symm⟩)
  have hk₀ : k₀ ∈ K := fun _ ↦ rfl
  have hk₁ : k₁ ∈ K := fun _ ↦ rfl
  have hp₀₁ : (⟨p₀, hp₀⟩ : P) ≠ ⟨p₁, hp₁⟩ := fun h ↦ by
    have h0 := congr_fun (congr_arg Subtype.val h) (ι 0)
    simp [p₀, p₁] at h0
  have hk₀₁ : (⟨k₀, hk₀⟩ : K) ≠ ⟨k₁, hk₁⟩ := fun h ↦ by
    have h0 := congr_fun (congr_arg Subtype.val h) (Sum.inl 0)
    simp [k₀, k₁] at h0
  let hP_homeo : (ℕ → Bool) ≃ₜ P :=
    { toFun := fun s ↦ ⟨fun w ↦ if h : ∃ n : ℕ, ι n = w then s h.choose else false, fun _ ha ↦
        dite_eq_right ha⟩
      invFun := fun x n ↦ x.1 (ι n)
      left_inv := fun s ↦ by
        ext n
        have hex : ∃ m : ℕ, ι m = ι n := ⟨n, rfl⟩
        dsimp; rw [dite_eq_left hex, ι.injective hex.choose_spec]
      right_inv := fun x ↦ by
        apply Subtype.ext; ext w; dsimp
        by_cases hw : ∃ n : ℕ, ι n = w
        · rw [dite_eq_left hw, hw.choose_spec]
        · rw [dite_eq_right hw, x.2 w hw]
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun w ↦ by
        by_cases hw : ∃ n : ℕ, ι n = w
        · simp only [dite_eq_left hw]; exact continuous_apply hw.choose
        · simp only [dite_eq_right hw]; exact continuous_const) _
      continuous_invFun :=
        continuous_pi fun n ↦ (continuous_apply (ι n)).comp continuous_subtype_val }
  let hK_homeo : (ℕ → Bool) ≃ₜ K :=
    { toFun := fun s ↦ ⟨fun z ↦ match z with | Sum.inl n => s n | Sum.inr _ => true, fun _ ↦ rfl⟩
      invFun := fun y n ↦ y.1 (Sum.inl n)
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        apply Subtype.ext; ext z; rcases z with n | w
        · rfl
        · exact (y.2 w).symm
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun z ↦ by
        rcases z with n | w
        · exact continuous_apply n
        · exact continuous_const) _
      continuous_invFun :=
        continuous_pi fun n ↦ (continuous_apply (Sum.inl n)).comp continuous_subtype_val }
  have hwP : topologicalWeight ↥P < #W₁ := by
    rw [hP_homeo.symm.topologicalWeight_eq, topologicalWeight_cantorCube ℕ, Cardinal.mk_nat]
    exact hW₁_unc
  have hwK : topologicalWeight ↥K < #(ℕ ⊕ W₁) := by
    rw [hK_homeo.symm.topologicalWeight_eq, topologicalWeight_cantorCube ℕ, Cardinal.mk_nat]
    exact hW₁_unc.trans_le (Cardinal.mk_le_of_injective Sum.inr_injective)
  have hP_neg : IsNegligible P := isNegligible_of_topologicalWeight_lt hwP
  have hK_neg : IsNegligible K := isNegligible_of_topologicalWeight_lt hwK
  let f : P ≃ₜ K := hP_homeo.symm.trans hK_homeo
  obtain ⟨F, hF⟩ := exists_homeomorph_extend_of_isAbsoluteExtensorForZeroDim
    (isAbsoluteExtensorForZeroDim_pi_bool W₁) (isAbsoluteExtensorForZeroDim_pi_bool (ℕ ⊕ W₁))
    hw_eq isNegligible_singleton_cantorCube isNegligible_singleton_cantorCube
    hP_closed hK_closed hP_neg hK_neg f
  exact ⟨isAbsoluteExtensorForZeroDim_pi_bool W₁, isAbsoluteExtensorForZeroDim_pi_bool (ℕ ⊕ W₁),
    hw_eq, isNegligible_singleton_cantorCube, isNegligible_singleton_cantorCube,
    P, K, ⟨p₀, hp₀⟩, ⟨k₀, hk₀⟩, ⟨⟨⟨p₀, hp₀⟩, ⟨p₁, hp₁⟩, hp₀₁⟩⟩,
    ⟨⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩, hk₀₁⟩⟩, hP_closed, hK_closed, hP_neg, hK_neg, f, F, hF⟩

end MainCharacterizationAndAnalogue

end Papers.arxiv_2109_07214
