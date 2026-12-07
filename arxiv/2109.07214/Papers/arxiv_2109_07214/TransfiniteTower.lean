/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2109_07214.Negligible

import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Homeomorph.KnasterReichbach
import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Papers.arxiv_2109_07214.FiberExtensionProduct
import Papers.arxiv_2109_07214.HomeoAdmissible
import Papers.arxiv_2109_07214.HomeomorphExtensor
import Papers.arxiv_2109_07214.HomeomorphProductSpace
import Papers.arxiv_2109_07214.HomeomorphTowerRec
import Papers.arxiv_2109_07214.TransfiniteAdmissibleCover

/-!
# Transfinite Tower Homeomorphism Extension on Cantor Cubes (Section 4)

This module formalizes the uncountable top-cardinal ($\lambda = \tau = \#A > \aleph_0$) step in
the proof of Theorem 4.1 of `arXiv:2109.07214`: using the continuous $f$-admissible filtration
$\{A(\alpha) : \alpha \in \omega(\#A)\}$ from `exists_transfinite_admissible_cover_bool`, we
recursively build coherent autohomeomorphisms $\widetilde f_\alpha$ on $A(\alpha) \to \mathrm{Bool}$
via Knaster–Reichbach at $\alpha = 0$, Lemma 4.2 + Corollary 3.5 at successor stages $\alpha + 1$,
and projective-limit gluing at limit stages, yielding an autohomeomorphism of $A \to \mathrm{Bool}$
extending $f$.

## Main declarations

- `Papers.arxiv_2109_07214.exists_homeomorph_cantorCube_extend_of_uncountable`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 4
  (Proof of Theorem 4.1, case $\lambda = \tau > \aleph_0$, lines 429–460).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Ordinal Topology

namespace Papers.arxiv_2109_07214

universe u

section TransfiniteExtension

private lemma ord_succ_lt_of_uncountable {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    (α : τ.ord.ToType) : α < Order.succ α := by
  have hsucc_lt : Order.succ (Ordinal.ToType.mk.symm α).1 < τ.ord :=
    (Cardinal.isSuccLimit_ord hunc.le).succ_lt (Ordinal.ToType.mk.symm α).2
  let β : τ.ord.ToType := Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm α).1, hsucc_lt⟩
  have hαβ : α < β := by
    rw [← Ordinal.ToType.mk.apply_symm_apply α]
    exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ _))
  exact Order.lt_succ_of_not_isMax (not_isMax_of_lt hαβ)

private lemma ord_zero_le {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ) (α : τ.ord.ToType) :
    towerZeroIdx hunc ≤ α := by
  rw [← Ordinal.ToType.mk.apply_symm_apply α]
  exact Ordinal.ToType.mk.le_iff_le.mpr (Subtype.mk_le_mk.mpr bot_le)

private lemma ord_succ_eq_of_eq {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    {γ β : τ.ord.ToType} (h : Order.succ γ = Order.succ β) : γ = β := by
  have hlt := ord_succ_lt_of_uncountable hunc
  rcases lt_trichotomy γ β with hlt' | heq | hgt
  · exfalso; exact not_lt_of_ge ((le_of_eq h.symm).trans (Order.succ_le_of_lt hlt')) (hlt β)
  · exact heq
  · exfalso; exact not_lt_of_ge ((le_of_eq h).trans (Order.succ_le_of_lt hgt)) (hlt γ)

private lemma isNowhereDense_fiber_domRestrict_bool {A : Type u}
    {P : Set (A → Bool)} {B C : Set A} (hBC : B ⊆ C)
    (hnd : IsNowhereDense ((C \ B).domRestrict '' P))
    (u : B.domRestrict '' P) :
    IsNowhereDense {z : ∀ _ : ↥(C \ B), Bool |
      (u.1, z) ∈ prodRestrictHomeomorph (fun _ : A ↦ Bool) hBC '' (C.domRestrict '' P)} := by
  let s := prodRestrictHomeomorph (fun _ : A ↦ Bool) hBC
  have hsub : {z : ∀ _ : ↥(C \ B), Bool | (u.1, z) ∈ s '' (C.domRestrict '' P)} ⊆
      (C \ B).domRestrict '' P := by
    rintro z ⟨_, ⟨x, hxP, rfl⟩, hzx⟩
    refine ⟨x, hxP, ?_⟩
    exact congrArg Prod.snd hzx
  exact hnd.mono hsub

private lemma exists_succ_extension_bool {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K) (f : P ≃ₜ K)
    {B C : Set A} (hBC : B ⊆ C) (hCB_cnt : (C \ B).Countable) (hCB_inf : (C \ B).Infinite)
    (hP_nd : IsNowhereDense ((C \ B).domRestrict '' P))
    (hK_nd : IsNowhereDense ((C \ B).domRestrict '' K))
    (fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K))
    (hfB_comm : ∀ x : P, (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ↥B → Bool) =
      B.domRestrict (f x).1)
    (fC : (C.domRestrict '' P) ≃ₜ (C.domRestrict '' K))
    (hfC_comm : ∀ x : P, (fC ⟨C.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ↥C → Bool) =
      C.domRestrict (f x).1)
    (fB_ext : (↥B → Bool) ≃ₜ (↥B → Bool))
    (hfB_ext : ∀ u : B.domRestrict '' P, fB_ext u.1 = (fB u).1) :
    ∃ fC_ext : (↥C → Bool) ≃ₜ (↥C → Bool),
      (∀ z : C.domRestrict '' P, fC_ext z.1 = (fC z).1) ∧
      (∀ w : ↥C → Bool,
        Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC (fC_ext w) =
          fB_ext (Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC w)) := by
  classical
  let s := prodRestrictHomeomorph (fun _ : A ↦ Bool) hBC
  let PB := B.domRestrict '' P
  let KB := B.domRestrict '' K
  let PC := C.domRestrict '' P
  let KC := C.domRestrict '' K
  let P' : Set (PB × (∀ _ : ↥(C \ B), Bool)) :=
    {q | s.symm (q.1.1, q.2) ∈ PC}
  let K' : Set (KB × (∀ _ : ↥(C \ B), Bool)) :=
    {q | s.symm (q.1.1, q.2) ∈ KC}
  have hPC_closed : IsClosed PC := (hP.isCompact.image (Pi.continuous_domRestrict C)).isClosed
  have hKC_closed : IsClosed KC := (hK.isCompact.image (Pi.continuous_domRestrict C)).isClosed
  have hP'_closed : IsClosed P' := hPC_closed.preimage
    (s.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hK'_closed : IsClosed K' := hKC_closed.preimage
    (s.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hP'_nd (u : PB) : IsNowhereDense {z : ∀ _ : ↥(C \ B), Bool | (u, z) ∈ P'} := by
    have heq : {z : ∀ _ : ↥(C \ B), Bool | (u, z) ∈ P'} =
        {z | (u.1, z) ∈ s '' PC} := by
      ext z
      simp only [P', Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨s.symm (u.1, z), h, s.apply_symm_apply _⟩,
        fun ⟨w, hw, hws⟩ ↦ by simpa [← hws] using hw⟩
    rw [heq]
    exact isNowhereDense_fiber_domRestrict_bool hBC hP_nd u
  have hK'_nd (v : KB) : IsNowhereDense {z : ∀ _ : ↥(C \ B), Bool | (v, z) ∈ K'} := by
    have heq : {z : ∀ _ : ↥(C \ B), Bool | (v, z) ∈ K'} =
        {z | (v.1, z) ∈ s '' KC} := by
      ext z
      simp only [K', Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨s.symm (v.1, z), h, s.apply_symm_apply _⟩,
        fun ⟨w, hw, hws⟩ ↦ by simpa [← hws] using hw⟩
    rw [heq]
    exact isNowhereDense_fiber_domRestrict_bool hBC hK_nd v
  let resBC : (∀ c : C, Bool) → (∀ b : B, Bool) := Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC
  have hresBC_cont : Continuous resBC :=
    Pi.continuous_domRestrict₂ (A := fun _ : A ↦ Bool) hBC
  have hs_symm_mem_fst_P {u : PB} {z : ∀ _ : ↥(C \ B), Bool}
      (_hz : s.symm (u.1, z) ∈ PC) :
      resBC (s.symm (u.1, z)) = u.1 :=
    congrArg Prod.fst (s.apply_symm_apply (u.1, z))
  have hfC_on_s (u : PB) (z : ∀ _ : ↥(C \ B), Bool) (hz : s.symm (u.1, z) ∈ PC) :
      resBC (fC ⟨s.symm (u.1, z), hz⟩).1 = (fB u).1 := by
    have hcomm := IsHomeoAdmissible.comm_restrict₂ hBC hfB_comm hfC_comm ⟨s.symm (u.1, z), hz⟩
    have hu_mem : resBC (s.symm (u.1, z)) ∈ PB := by
      obtain ⟨x, hxP, hzx⟩ := hz
      refine ⟨x, hxP, ?_⟩
      ext ⟨b, hb⟩
      exact congr_fun hzx ⟨b, hBC hb⟩
    have hu_eq : (⟨resBC (s.symm (u.1, z)), hu_mem⟩ : PB) = u :=
      Subtype.ext (hs_symm_mem_fst_P hz)
    rw [hu_eq] at hcomm
    exact hcomm
  let eP' : P' ≃ₜ PC :=
    { toFun := fun q ↦ ⟨s.symm (q.1.1.1, q.1.2), q.2⟩
      invFun := fun w ↦ ⟨(⟨resBC w.1, by
          obtain ⟨x, hxP, hwx⟩ := w.2
          refine ⟨x, hxP, ?_⟩
          ext ⟨b, hb⟩
          exact congr_fun hwx ⟨b, hBC hb⟩⟩,
        (s w.1).2), by
          change s.symm (s w.1) ∈ PC
          rw [s.symm_apply_apply]
          exact w.2⟩
      left_inv := fun q ↦ by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (s.apply_symm_apply (q.1.1.1, q.1.2))
        · exact congrArg (Prod.snd : (∀ b : B, Bool) × (∀ _ : ↥(C \ B), Bool) → _)
            (s.apply_symm_apply (q.1.1.1, q.1.2))
      right_inv := fun w ↦ Subtype.ext (s.symm_apply_apply w.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eK' : K' ≃ₜ KC :=
    { toFun := fun q ↦ ⟨s.symm (q.1.1.1, q.1.2), q.2⟩
      invFun := fun w ↦ ⟨(⟨resBC w.1, by
          obtain ⟨y, hyK, hwy⟩ := w.2
          refine ⟨y, hyK, ?_⟩
          ext ⟨b, hb⟩
          exact congr_fun hwy ⟨b, hBC hb⟩⟩,
        (s w.1).2), by
          change s.symm (s w.1) ∈ KC
          rw [s.symm_apply_apply]
          exact w.2⟩
      left_inv := fun q ↦ by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (s.apply_symm_apply (q.1.1.1, q.1.2))
        · exact congrArg (Prod.snd : (∀ b : B, Bool) × (∀ _ : ↥(C \ B), Bool) → _)
            (s.apply_symm_apply (q.1.1.1, q.1.2))
      right_inv := fun w ↦ Subtype.ext (s.symm_apply_apply w.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let f' : P' ≃ₜ K' := (eP'.trans fC).trans eK'.symm
  have hf'_comm (q : P') : fB q.1.1 = (f' q).1.1 := by
    apply Subtype.ext
    change (fB q.1.1).1 = resBC (fC ⟨s.symm (q.1.1.1, q.1.2), q.2⟩).1
    exact (hfC_on_s q.1.1 q.1.2 q.2).symm
  have _ : CompactSpace ↥PB :=
    isCompact_iff_compactSpace.mp (hP.isCompact.image (Pi.continuous_domRestrict B))
  have _ : ZeroDimensionalSpace ↥PB :=
    zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr inferInstance
  have _ : Countable ↥(C \ B) := hCB_cnt.to_subtype
  have _ : Infinite ↥(C \ B) := hCB_inf.to_subtype
  obtain ⟨F', hF'_ext, hF'_fst⟩ :=
    exists_fiberwise_homeomorph_extend_countable_bool_pi_of_compact
      hP'_closed hK'_closed hP'_nd hK'_nd f' fB hf'_comm
  let P_cyl : Set (∀ c : C, Bool) := resBC ⁻¹' PB
  let K_cyl : Set (∀ c : C, Bool) := resBC ⁻¹' KB
  have hP_cyl_closed : IsClosed P_cyl :=
    ((hP.isCompact.image (Pi.continuous_domRestrict B)).isClosed).preimage hresBC_cont
  have hPB_eq : resBC '' P_cyl = PB := by
    ext u
    simp only [Set.mem_image, P_cyl, Set.mem_preimage]
    refine ⟨fun ⟨w, hw, hwu⟩ ↦ hwu ▸ hw, fun hu ↦ ?_⟩
    refine ⟨fun c ↦ if h : c.1 ∈ B then u ⟨c.1, h⟩ else false, ?_, ?_⟩
    · have heq : resBC (fun c : C ↦ if h : c.1 ∈ B then u ⟨c.1, h⟩ else false) = u := by
        ext ⟨b, hb⟩; exact dite_eq_left hb
      rwa [heq]
    · ext ⟨b, hb⟩; exact dite_eq_left hb
  have hKB_eq : resBC '' K_cyl = KB := by
    ext v
    simp only [Set.mem_image, K_cyl, Set.mem_preimage]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hw, fun hv ↦ ?_⟩
    refine ⟨fun c ↦ if h : c.1 ∈ B then v ⟨c.1, h⟩ else false, ?_, ?_⟩
    · have heq : resBC (fun c : C ↦ if h : c.1 ∈ B then v ⟨c.1, h⟩ else false) = v := by
        ext ⟨b, hb⟩; exact dite_eq_left hb
      rwa [heq]
    · ext ⟨b, hb⟩; exact dite_eq_left hb
  let e_cylP : P_cyl ≃ₜ (PB × (∀ _ : ↥(C \ B), Bool)) :=
    { toFun := fun w ↦ (⟨resBC w.1, w.2⟩, (s w.1).2)
      invFun := fun p ↦ ⟨s.symm (p.1.1, p.2), by
        change resBC (s.symm (p.1.1, p.2)) ∈ PB
        have heq : resBC (s.symm (p.1.1, p.2)) = p.1.1 :=
          congrArg Prod.fst (s.apply_symm_apply (p.1.1, p.2))
        rw [heq]; exact p.1.2⟩
      left_inv := fun w ↦ Subtype.ext (s.symm_apply_apply w.1)
      right_inv := fun p ↦ by
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (s.apply_symm_apply (p.1.1, p.2))
        · exact congrArg (Prod.snd : (∀ b : B, Bool) × (∀ _ : ↥(C \ B), Bool) → _)
            (s.apply_symm_apply (p.1.1, p.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e_cylK : K_cyl ≃ₜ (KB × (∀ _ : ↥(C \ B), Bool)) :=
    { toFun := fun w ↦ (⟨resBC w.1, w.2⟩, (s w.1).2)
      invFun := fun p ↦ ⟨s.symm (p.1.1, p.2), by
        change resBC (s.symm (p.1.1, p.2)) ∈ KB
        have heq : resBC (s.symm (p.1.1, p.2)) = p.1.1 :=
          congrArg Prod.fst (s.apply_symm_apply (p.1.1, p.2))
        rw [heq]; exact p.1.2⟩
      left_inv := fun w ↦ Subtype.ext (s.symm_apply_apply w.1)
      right_inv := fun p ↦ by
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (s.apply_symm_apply (p.1.1, p.2))
        · exact congrArg (Prod.snd : (∀ b : B, Bool) × (∀ _ : ↥(C \ B), Bool) → _)
            (s.apply_symm_apply (p.1.1, p.2))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let f_cyl : P_cyl ≃ₜ K_cyl := (e_cylP.trans F').trans e_cylK.symm
  let B_sub : Set ↥C := {c : C | c.1 ∈ B}
  have hPB_sub : B_sub.domRestrict ⁻¹' (B_sub.domRestrict '' P_cyl) = P_cyl := by
    refine Set.Subset.antisymm (fun y ⟨w, hw, hyw⟩ ↦ ?_) (Set.subset_preimage_image _ _)
    change resBC y ∈ PB
    have hEq : resBC y = resBC w := by
      ext ⟨b, hb⟩
      exact (congr_fun hyw ⟨⟨b, hBC hb⟩, hb⟩).symm
    rw [hEq]
    exact hw
  have hKB_sub : B_sub.domRestrict ⁻¹' (B_sub.domRestrict '' K_cyl) = K_cyl := by
    refine Set.Subset.antisymm (fun y ⟨w, hw, hyw⟩ ↦ ?_) (Set.subset_preimage_image _ _)
    change resBC y ∈ KB
    have hEq : resBC y = resBC w := by
      ext ⟨b, hb⟩
      exact (congr_fun hyw ⟨⟨b, hBC hb⟩, hb⟩).symm
    rw [hEq]
    exact hw
  let eB_sub : (∀ b : B_sub, Bool) ≃ₜ (∀ b : B, Bool) :=
    { toFun := fun g b ↦ g ⟨⟨b.1, hBC b.2⟩, b.2⟩
      invFun := fun g c ↦ g ⟨c.1.1, c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
      continuous_invFun := continuous_pi fun _ ↦ continuous_apply _ }
  let eB_P : (B_sub.domRestrict '' P_cyl) ≃ₜ PB :=
    { toFun := fun z ↦ ⟨eB_sub z.1, by
        obtain ⟨w, hw, hwz⟩ := z.2
        have hEq : eB_sub z.1 = resBC w := by rw [← hwz]; rfl
        rw [hEq]; exact hw⟩
      invFun := fun u ↦ ⟨eB_sub.symm u.1, by
        have hu' : u.1 ∈ resBC '' P_cyl := by rw [hPB_eq]; exact u.2
        obtain ⟨w, hw, hwu⟩ := hu'
        exact ⟨w, hw, by ext ⟨⟨b, hbC⟩, hb⟩; exact congr_fun hwu ⟨b, hb⟩⟩⟩
      left_inv := fun z ↦ Subtype.ext (eB_sub.symm_apply_apply z.1)
      right_inv := fun u ↦ Subtype.ext (eB_sub.apply_symm_apply u.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eB_K : (B_sub.domRestrict '' K_cyl) ≃ₜ KB :=
    { toFun := fun z ↦ ⟨eB_sub z.1, by
        obtain ⟨w, hw, hwz⟩ := z.2
        have hEq : eB_sub z.1 = resBC w := by rw [← hwz]; rfl
        rw [hEq]; exact hw⟩
      invFun := fun v ↦ ⟨eB_sub.symm v.1, by
        have hv' : v.1 ∈ resBC '' K_cyl := by rw [hKB_eq]; exact v.2
        obtain ⟨w, hw, hwv⟩ := hv'
        exact ⟨w, hw, by ext ⟨⟨b, hbC⟩, hb⟩; exact congr_fun hwv ⟨b, hb⟩⟩⟩
      left_inv := fun z ↦ Subtype.ext (eB_sub.symm_apply_apply z.1)
      right_inv := fun v ↦ Subtype.ext (eB_sub.apply_symm_apply v.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let fB_sub : (B_sub.domRestrict '' P_cyl) ≃ₜ (B_sub.domRestrict '' K_cyl) :=
    (eB_P.trans fB).trans eB_K.symm
  let fB_sub_ext : (∀ b : B_sub, Bool) ≃ₜ (∀ b : B_sub, Bool) :=
    (eB_sub.trans fB_ext).trans eB_sub.symm
  have hfB_sub_comm (w : P_cyl) :
      (fB_sub ⟨B_sub.domRestrict w.1, ⟨w.1, w.2, rfl⟩⟩ : ∀ b : B_sub, Bool) =
        B_sub.domRestrict (f_cyl w).1 := by
    ext ⟨⟨b, hbC⟩, hb⟩
    change (fB_sub ⟨B_sub.domRestrict w.1, ⟨w.1, w.2, rfl⟩⟩).1 ⟨⟨b, hbC⟩, hb⟩ =
      (f_cyl w).1 ⟨b, hbC⟩
    have h1 : (f_cyl w).1 ⟨b, hbC⟩ =
        (s.symm ((F' (e_cylP w)).1.1, (F' (e_cylP w)).2)) ⟨b, hbC⟩ := rfl
    rw [h1, prodRestrictHomeomorph_symm_apply_mem (fun _ : A ↦ Bool) hBC
      ((F' (e_cylP w)).1.1, (F' (e_cylP w)).2) hb]
    have hfst := hF'_fst (⟨resBC w.1, w.2⟩ : PB) ((s w.1).2)
    have hfst_val : (F' (e_cylP w)).1.1 = (fB ⟨resBC w.1, w.2⟩).1 :=
      congrArg Subtype.val hfst
    rw [hfst_val]
    rfl
  have hfB_sub_ext (y : B_sub.domRestrict '' P_cyl) :
      fB_sub_ext y.1 = (fB_sub y).1 := by
    ext ⟨⟨b, hbC⟩, hb⟩
    exact congr_fun (hfB_ext (eB_P y)) ⟨b, hb⟩
  obtain ⟨fC_ext, hfC_ext, hB_sub_ext⟩ := exists_homeomorph_extend_of_prod_factor_bool
    hP_cyl_closed f_cyl hPB_sub hKB_sub hfB_sub_comm fB_sub_ext hfB_sub_ext
  refine ⟨fC_ext, fun z ↦ ?_, fun w ↦ ?_⟩
  · have hw_cyl : z.1 ∈ P_cyl := by
      obtain ⟨x, hxP, hzx⟩ := z.2
      refine ⟨x, hxP, ?_⟩
      ext ⟨b, hb⟩
      exact congr_fun hzx ⟨b, hBC hb⟩
    have heq_ext := hfC_ext ⟨z.1, hw_cyl⟩
    have hP'_mem : ((⟨resBC z.1, hw_cyl⟩ : PB), (s z.1).2) ∈ P' := by
      change s.symm (resBC z.1, (s z.1).2) ∈ PC
      have hs_eq : s.symm (resBC z.1, (s z.1).2) = z.1 := s.symm_apply_apply z.1
      rw [hs_eq]
      exact z.2
    let qP' : P' := ⟨(⟨resBC z.1, hw_cyl⟩, (s z.1).2), hP'_mem⟩
    have hF'_eq : F' (e_cylP ⟨z.1, hw_cyl⟩) = (f' qP').1 := hF'_ext qP'
    have hf'_fst : (f' qP').1.1.1 = resBC (fC ⟨s.symm (resBC z.1, (s z.1).2), hP'_mem⟩).1 := rfl
    have hf'_snd : (f' qP').1.2 = (s (fC ⟨s.symm (resBC z.1, (s z.1).2), hP'_mem⟩).1).2 := rfl
    rw [heq_ext]
    change s.symm ((F' (e_cylP ⟨z.1, hw_cyl⟩)).1.1, (F' (e_cylP ⟨z.1, hw_cyl⟩)).2) = (fC z).1
    rw [hF'_eq, hf'_fst, hf'_snd]
    have hz_arg : (⟨s.symm (resBC z.1, (s z.1).2), hP'_mem⟩ : PC) = z :=
      Subtype.ext (s.symm_apply_apply z.1)
    rw [hz_arg]
    exact s.symm_apply_apply (fC z).1
  · ext ⟨b, hb⟩
    have h1 := congr_fun (hB_sub_ext w) ⟨⟨b, hBC hb⟩, hb⟩
    exact h1

private noncomputable def projectiveHomeoGlue {A : Type u} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {I : Type*} [LinearOrder I]
    {B : I → Set A} (hmono : Monotone B)
    {T : Set A} (hcov : T = ⋃ γ : I, B γ)
    (g : ∀ γ : I, (∀ b : B γ, F b.1) ≃ₜ (∀ b : B γ, F b.1))
    (hcompat : ∀ (γ₁ γ₂ : I) (hle : γ₁ ≤ γ₂) (w : ∀ b : B γ₂, F b.1),
      Set.domRestrict₂ (hmono hle) (g γ₂ w) = g γ₁ (Set.domRestrict₂ (hmono hle) w)) :
    (∀ b : T, F b.1) ≃ₜ (∀ b : T, F b.1) := by
  classical
  let pick (b : T) : I := (Set.mem_iUnion.mp (hcov.subset b.2)).choose
  have hpick_mem (b : T) : b.1 ∈ B (pick b) :=
    (Set.mem_iUnion.mp (hcov.subset b.2)).choose_spec
  have hpick_sub (b : T) : B (pick b) ⊆ T := hcov ▸ Set.subset_iUnion B (pick b)
  have hcompat_symm : ∀ (γ₁ γ₂ : I) (hle : γ₁ ≤ γ₂) (w : ∀ b : B γ₂, F b.1),
      Set.domRestrict₂ (hmono hle) ((g γ₂).symm w) =
        (g γ₁).symm (Set.domRestrict₂ (hmono hle) w) := by
    intro γ₁ γ₂ hle w
    apply (g γ₁).injective
    rw [(g γ₁).apply_symm_apply, ← hcompat γ₁ γ₂ hle ((g γ₂).symm w), (g γ₂).apply_symm_apply]
  let fwd (z : ∀ b : T, F b.1) (b : T) : F b.1 :=
    g (pick b) (Set.domRestrict₂ (hpick_sub b) z) ⟨b.1, hpick_mem b⟩
  let bwd (w : ∀ b : T, F b.1) (b : T) : F b.1 :=
    (g (pick b)).symm (Set.domRestrict₂ (hpick_sub b) w) ⟨b.1, hpick_mem b⟩
  have hfwd_res (z : ∀ b : T, F b.1) (γ : I) (hγT : B γ ⊆ T) :
      Set.domRestrict₂ hγT (fwd z) = g γ (Set.domRestrict₂ hγT z) := by
    funext ⟨b, hbγ⟩
    let δ := pick ⟨b, hγT hbγ⟩
    change g δ (Set.domRestrict₂ (hpick_sub ⟨b, hγT hbγ⟩) z) ⟨b, hpick_mem ⟨b, hγT hbγ⟩⟩ =
      g γ (Set.domRestrict₂ hγT z) ⟨b, hbγ⟩
    rcases le_total γ δ with hle | hle
    · have h := hcompat γ δ hle (Set.domRestrict₂ (hpick_sub ⟨b, hγT hbγ⟩) z)
      exact congr_fun h ⟨b, hbγ⟩
    · have h := hcompat δ γ hle (Set.domRestrict₂ hγT z)
      exact (congr_fun h ⟨b, hpick_mem ⟨b, hγT hbγ⟩⟩).symm
  have hbwd_res (w : ∀ b : T, F b.1) (γ : I) (hγT : B γ ⊆ T) :
      Set.domRestrict₂ hγT (bwd w) = (g γ).symm (Set.domRestrict₂ hγT w) := by
    funext ⟨b, hbγ⟩
    let δ := pick ⟨b, hγT hbγ⟩
    change (g δ).symm (Set.domRestrict₂ (hpick_sub ⟨b, hγT hbγ⟩) w) ⟨b, hpick_mem ⟨b, hγT hbγ⟩⟩ =
      (g γ).symm (Set.domRestrict₂ hγT w) ⟨b, hbγ⟩
    rcases le_total γ δ with hle | hle
    · have h := hcompat_symm γ δ hle (Set.domRestrict₂ (hpick_sub ⟨b, hγT hbγ⟩) w)
      exact congr_fun h ⟨b, hbγ⟩
    · have h := hcompat_symm δ γ hle (Set.domRestrict₂ hγT w)
      exact (congr_fun h ⟨b, hpick_mem ⟨b, hγT hbγ⟩⟩).symm
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun z ↦ funext fun b ↦ by
        change (g (pick b)).symm (Set.domRestrict₂ (hpick_sub b) (fwd z))
          ⟨b.1, hpick_mem b⟩ = z b
        rw [hfwd_res z (pick b) (hpick_sub b), (g (pick b)).symm_apply_apply]
        rfl
      right_inv := fun w ↦ funext fun b ↦ by
        change g (pick b) (Set.domRestrict₂ (hpick_sub b) (bwd w))
          ⟨b.1, hpick_mem b⟩ = w b
        rw [hbwd_res w (pick b) (hpick_sub b), (g (pick b)).apply_symm_apply]
        rfl
      continuous_toFun := continuous_pi fun b ↦
        (continuous_apply (⟨b.1, hpick_mem b⟩ : B (pick b))).comp
          ((g (pick b)).continuous.comp (Pi.continuous_domRestrict₂ (hpick_sub b)))
      continuous_invFun := continuous_pi fun b ↦
        (continuous_apply (⟨b.1, hpick_mem b⟩ : B (pick b))).comp
          ((g (pick b)).symm.continuous.comp (Pi.continuous_domRestrict₂ (hpick_sub b))) }

private lemma projectiveHomeoGlue_apply_mem {A : Type u} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {I : Type*} [LinearOrder I]
    {B : I → Set A} (hmono : Monotone B)
    {T : Set A} (hcov : T = ⋃ γ : I, B γ)
    (g : ∀ γ : I, (∀ b : B γ, F b.1) ≃ₜ (∀ b : B γ, F b.1))
    (hcompat : ∀ (γ₁ γ₂ : I) (hle : γ₁ ≤ γ₂) (w : ∀ b : B γ₂, F b.1),
      Set.domRestrict₂ (hmono hle) (g γ₂ w) = g γ₁ (Set.domRestrict₂ (hmono hle) w))
    (z : ∀ b : T, F b.1) (γ : I) {b : A} (hbγ : b ∈ B γ) (hbT : b ∈ T) :
    projectiveHomeoGlue F hmono hcov g hcompat z ⟨b, hbT⟩ =
      g γ (Set.domRestrict₂ (hcov ▸ Set.subset_iUnion B γ) z) ⟨b, hbγ⟩ := by
  classical
  let pick (b : T) : I := (Set.mem_iUnion.mp (hcov.subset b.2)).choose
  have hpick_mem (b : T) : b.1 ∈ B (pick b) :=
    (Set.mem_iUnion.mp (hcov.subset b.2)).choose_spec
  let δ := pick ⟨b, hbT⟩
  change g δ (Set.domRestrict₂ (hcov ▸ Set.subset_iUnion B δ) z) ⟨b, hpick_mem ⟨b, hbT⟩⟩ =
    g γ (Set.domRestrict₂ (hcov ▸ Set.subset_iUnion B γ) z) ⟨b, hbγ⟩
  rcases le_total γ δ with hle | hle
  · have h := hcompat γ δ hle (Set.domRestrict₂ (hcov ▸ Set.subset_iUnion B δ) z)
    exact congr_fun h ⟨b, hbγ⟩
  · have h := hcompat δ γ hle (Set.domRestrict₂ (hcov ▸ Set.subset_iUnion B γ) z)
    exact (congr_fun h ⟨b, hpick_mem ⟨b, hbT⟩⟩).symm

private lemma projectiveHomeoGlue_domRestrict₂ {A : Type u} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {I : Type*} [LinearOrder I]
    {B : I → Set A} (hmono : Monotone B)
    {T : Set A} (hcov : T = ⋃ γ : I, B γ)
    (g : ∀ γ : I, (∀ b : B γ, F b.1) ≃ₜ (∀ b : B γ, F b.1))
    (hcompat : ∀ (γ₁ γ₂ : I) (hle : γ₁ ≤ γ₂) (w : ∀ b : B γ₂, F b.1),
      Set.domRestrict₂ (hmono hle) (g γ₂ w) = g γ₁ (Set.domRestrict₂ (hmono hle) w))
    (z : ∀ b : T, F b.1) (γ : I) :
    Set.domRestrict₂ (hcov ▸ Set.subset_iUnion B γ)
        (projectiveHomeoGlue F hmono hcov g hcompat z) =
      g γ (Set.domRestrict₂ (hcov ▸ Set.subset_iUnion B γ) z) := by
  funext ⟨b, hbγ⟩
  exact projectiveHomeoGlue_apply_mem F hmono hcov g hcompat z γ hbγ
    ((hcov ▸ Set.subset_iUnion B γ) hbγ)

/-- **Uncountable top-cardinal ($\lambda = \tau = \#A > \aleph_0$) step of Theorem 4.1**:
any homeomorphism $f : P \simeqₜ K$ between closed $\#A$-negligible subsets of an uncountable
Cantor cube $A \to \mathrm{Bool}$ extends to an autohomeomorphism of $A \to \mathrm{Bool}$. -/
theorem exists_homeomorph_cantorCube_extend_of_uncountable {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K)
    (hunc : Cardinal.aleph0 < #A)
    (hP_neg : IsCardNegligible (#A) P) (hK_neg : IsCardNegligible (#A) K)
    (f : P ≃ₜ K) :
    ∃ F : (A → Bool) ≃ₜ (A → Bool), ∀ x : P, F x.1 = (f x).1 := by
  classical
  obtain ⟨A_seq, hcov, hmono, _, hadm, hzero_cnt, hzero_inf, hzero_ndP, hzero_ndK, hsucc, hlim⟩ :=
    exists_transfinite_admissible_cover_bool hP hK f hunc hP_neg hK_neg
  let I : Type u := (#A).ord.ToType
  let α₀ : I := towerZeroIdx hunc
  have hP_cl (α : I) : IsClosed ((A_seq α).domRestrict '' P) :=
    (hP.isCompact.image (Pi.continuous_domRestrict (A_seq α))).isClosed
  have hK_cl (α : I) : IsClosed ((A_seq α).domRestrict '' K) :=
    (hK.isCompact.image (Pi.continuous_domRestrict (A_seq α))).isClosed
  let fAt (α : I) : ((A_seq α).domRestrict '' P) ≃ₜ ((A_seq α).domRestrict '' K) :=
    (hadm α).choose
  have hfAt_comm (α : I) (x : P) :
      (fAt α ⟨(A_seq α).domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : A_seq α, Bool) =
        (A_seq α).domRestrict (f x).1 :=
    (hadm α).choose_spec x
  let GType (α : I) := (∀ b : A_seq α, Bool) ≃ₜ (∀ b : A_seq α, Bool)
  have hex_base :
      ∃ g₀ : GType α₀, ∀ z : (A_seq α₀).domRestrict '' P, g₀ z.1 = (fAt α₀ z).1 := by
    have _ : Countable ↥(A_seq α₀) := hzero_cnt.to_subtype
    have _ : Infinite ↥(A_seq α₀) := hzero_inf.to_subtype
    obtain ⟨e₀⟩ := nonempty_homeomorph_pi_bool_of_countable_infinite ↥(A_seq α₀)
    let P₀' : Set (ℕ → Bool) := e₀ '' ((A_seq α₀).domRestrict '' P)
    let K₀' : Set (ℕ → Bool) := e₀ '' ((A_seq α₀).domRestrict '' K)
    have hP₀'c : IsClosed P₀' := e₀.isClosed_image.mpr (hP_cl α₀)
    have hK₀'c : IsClosed K₀' := e₀.isClosed_image.mpr (hK_cl α₀)
    have hP₀'nd : IsNowhereDense P₀' := e₀.isInducing.isNowhereDense_image hzero_ndP
    have hK₀'nd : IsNowhereDense K₀' := e₀.isInducing.isNowhereDense_image hzero_ndK
    let f₀' : P₀' ≃ₜ K₀' := ((e₀.image _).symm.trans (fAt α₀)).trans (e₀.image _)
    obtain ⟨F₀', hF₀'⟩ := exists_homeomorph_cantor_extend_of_isNowhereDense
      hP₀'c hP₀'nd hK₀'c hK₀'nd f₀'
    refine ⟨(e₀.trans F₀').trans e₀.symm, fun z ↦ ?_⟩
    have hF₀'_val := hF₀' (e₀.image _ z)
    change e₀.symm (F₀' ↑((e₀.image _) z)) = (fAt α₀ z).1
    rw [hF₀'_val]
    change e₀.symm (e₀ (fAt α₀ ((e₀.image _).symm (e₀.image _ z))).1) = (fAt α₀ z).1
    rw [(e₀.image _).symm_apply_apply z, e₀.symm_apply_apply]
  let succStep (β : I) (gβ : GType β) : GType (Order.succ β) :=
    if hext : ∀ z : (A_seq β).domRestrict '' P, gβ z.1 = (fAt β z).1 then
      let hs := hsucc β
      (exists_succ_extension_bool hP hK f
        (hmono (ord_succ_lt_of_uncountable hunc β).le) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
        (fAt β) (hfAt_comm β) (fAt (Order.succ β)) (hfAt_comm (Order.succ β)) gβ hext).choose
    else
      Homeomorph.refl _
  let step : ∀ α : I, (∀ γ : I, γ < α → GType γ) → GType α := fun α rec ↦
    if h0 : α = α₀ then
      h0 ▸ hex_base.choose
    else if hsucc' : ∃ β : I, Order.succ β = α then
      have hlt : hsucc'.choose < α := by
        have h1 := ord_succ_lt_of_uncountable hunc hsucc'.choose
        rwa [hsucc'.choose_spec] at h1
      hsucc'.choose_spec ▸ succStep hsucc'.choose (rec hsucc'.choose hlt)
    else
      let hlim' : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α := ⟨h0, fun β hβ ↦ hsucc' ⟨β, hβ⟩⟩
      if hcomp : ∀ (γ₁ γ₂ : Set.Iio α) (hle : γ₁ ≤ γ₂) (w : ∀ b : A_seq γ₂.1, Bool),
          Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hle) (rec γ₂.1 γ₂.2 w) =
            rec γ₁.1 γ₁.2 (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hle) w) then
        projectiveHomeoGlue (fun _ ↦ Bool) (B := fun γ : Set.Iio α ↦ A_seq γ.1)
          (fun {γ₁ γ₂ : Set.Iio α} (hle : γ₁ ≤ γ₂) ↦ hmono hle)
          (hlim α hlim') (fun γ ↦ rec γ.1 γ.2) hcomp
      else
        Homeomorph.refl _
  let g_seq : ∀ α : I, GType α := wellFounded_lt.fix step
  have hg_zero : g_seq α₀ = hex_base.choose := by
    have hfix : g_seq α₀ = step α₀ fun γ _ ↦ g_seq γ := WellFounded.fix_eq wellFounded_lt step α₀
    exact hfix.trans (dite_eq_left rfl)
  have hg_succ (β : I) : g_seq (Order.succ β) = succStep β (g_seq β) := by
    have hne0 : Order.succ β ≠ α₀ := fun h ↦ by
      have hlt' : β < α₀ := h ▸ ord_succ_lt_of_uncountable hunc β
      exact not_lt_of_ge (ord_zero_le hunc β) hlt'
    have hsucc' : ∃ γ : I, Order.succ γ = Order.succ β := ⟨β, rfl⟩
    have hfix : g_seq (Order.succ β) = step (Order.succ β) fun γ _ ↦ g_seq γ :=
      WellFounded.fix_eq wellFounded_lt step (Order.succ β)
    have hst : step (Order.succ β) (fun γ _ ↦ g_seq γ) =
        hsucc'.choose_spec ▸ succStep hsucc'.choose (g_seq hsucc'.choose) := by
      dsimp only [step]
      rw [dite_eq_right hne0, dite_eq_left hsucc']
    have hγβ : hsucc'.choose = β := ord_succ_eq_of_eq hunc hsucc'.choose_spec
    have htr : ∀ {γ : I} (h : γ = β) (hp : Order.succ γ = Order.succ β),
        hp ▸ succStep γ (g_seq γ) = succStep β (g_seq β) := by
      rintro γ rfl hp
      rfl
    exact hfix.trans (hst.trans (htr hγβ hsucc'.choose_spec))
  have hmain : ∀ α : I,
      (∀ z : (A_seq α).domRestrict '' P, g_seq α z.1 = (fAt α z).1) ∧
      (∀ (γ : I) (hγα : γ ≤ α) (w : ∀ b : A_seq α, Bool),
        Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hγα) (g_seq α w) =
          g_seq γ (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hγα) w)) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      by_cases h0 : α = α₀
      · subst h0
        refine ⟨fun z ↦ ?_, fun γ hγα w ↦ ?_⟩
        · rw [hg_zero]
          exact hex_base.choose_spec z
        · have hγα0 : γ = α₀ := le_antisymm hγα (ord_zero_le hunc γ)
          subst hγα0
          rfl
      · by_cases hsucc' : ∃ β : I, Order.succ β = α
        · obtain ⟨β, rfl⟩ := hsucc'
          have hβlt : β < Order.succ β := ord_succ_lt_of_uncountable hunc β
          obtain ⟨ih_ext, ih_res⟩ := ih β hβlt
          have hg_eq : g_seq (Order.succ β) =
              (exists_succ_extension_bool hP hK f
                (hmono hβlt.le) (hsucc β).1 (hsucc β).2.1 (hsucc β).2.2.1 (hsucc β).2.2.2
                (fAt β) (hfAt_comm β) (fAt (Order.succ β)) (hfAt_comm (Order.succ β))
                (g_seq β) ih_ext).choose := by
            rw [hg_succ β]
            dsimp only [succStep]
            exact dite_eq_left ih_ext
          have hg_spec :=
            (exists_succ_extension_bool hP hK f
              (hmono hβlt.le) (hsucc β).1 (hsucc β).2.1 (hsucc β).2.2.1 (hsucc β).2.2.2
              (fAt β) (hfAt_comm β) (fAt (Order.succ β)) (hfAt_comm (Order.succ β))
              (g_seq β) ih_ext).choose_spec
          refine ⟨fun z ↦ ?_, fun γ hγα w ↦ ?_⟩
          · rw [hg_eq]
            exact hg_spec.1 z
          · rcases eq_or_lt_of_le hγα with rfl | hlt
            · rfl
            · have hγβ : γ ≤ β := Order.le_of_lt_succ hlt
              have hstep_res :
                  Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hβlt.le)
                      (g_seq (Order.succ β) w) =
                    g_seq β (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hβlt.le) w) := by
                rw [hg_eq]
                exact hg_spec.2 w
              calc Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hγα) (g_seq (Order.succ β) w)
                  = Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hγβ)
                      (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hβlt.le)
                        (g_seq (Order.succ β) w)) := rfl
                _ = Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hγβ)
                      (g_seq β (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hβlt.le) w)) := by
                    rw [hstep_res]
                _ = g_seq γ (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hγβ)
                      (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hβlt.le) w)) :=
                    ih_res γ hγβ _
                _ = g_seq γ (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hγα) w) := rfl
        · have hlim' : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α := ⟨h0, fun β hβ ↦ hsucc' ⟨β, hβ⟩⟩
          have hcomp : ∀ (γ₁ γ₂ : Set.Iio α) (hle : γ₁ ≤ γ₂) (w : ∀ b : A_seq γ₂.1, Bool),
              Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hle) (g_seq γ₂.1 w) =
                g_seq γ₁.1 (Set.domRestrict₂ (π := fun _ : A ↦ Bool) (hmono hle) w) :=
            fun γ₁ γ₂ hle w ↦ (ih γ₂.1 γ₂.2).2 γ₁.1 hle w
          have hnot : ¬ ∃ β : I, Order.succ β = α := fun ⟨β, hβ⟩ ↦ hlim'.2 β hβ
          have hfix : g_seq α = step α fun γ _ ↦ g_seq γ := WellFounded.fix_eq wellFounded_lt step α
          have hg_lim : g_seq α =
              projectiveHomeoGlue (fun _ ↦ Bool) (B := fun γ : Set.Iio α ↦ A_seq γ.1)
                (fun {γ₁ γ₂ : Set.Iio α} (hle : γ₁ ≤ γ₂) ↦ hmono hle)
                (hlim α hlim') (fun γ ↦ g_seq γ.1) hcomp := by
            rw [hfix]
            dsimp only [step]
            rw [dite_eq_right h0, dite_eq_right hnot, dite_eq_left hcomp]
          refine ⟨fun z ↦ ?_, fun γ hγα w ↦ ?_⟩
          · obtain ⟨x, hxP, hzx⟩ := z.2
            have hz : z = ⟨(A_seq α).domRestrict x, ⟨x, hxP, rfl⟩⟩ := Subtype.ext hzx.symm
            rw [hz, hfAt_comm α ⟨x, hxP⟩]
            funext ⟨b, hbα⟩
            obtain ⟨γ, hbγ⟩ := Set.mem_iUnion.mp ((hlim α hlim').subset hbα)
            rw [hg_lim, projectiveHomeoGlue_apply_mem (fun _ ↦ Bool)
              (B := fun γ : Set.Iio α ↦ A_seq γ.1)
              (fun {γ₁ γ₂ : Set.Iio α} (hle : γ₁ ≤ γ₂) ↦ hmono hle)
              (hlim α hlim') (fun γ ↦ g_seq γ.1) hcomp _ γ hbγ hbα]
            have hres_x : Set.domRestrict₂ (π := fun _ : A ↦ Bool)
                ((hlim α hlim') ▸ Set.subset_iUnion (fun δ : Set.Iio α ↦ A_seq δ.1) γ)
                ((A_seq α).domRestrict x) = (A_seq γ.1).domRestrict x := rfl
            rw [hres_x, (ih γ.1 γ.2).1 ⟨(A_seq γ.1).domRestrict x, ⟨x, hxP, rfl⟩⟩,
              hfAt_comm γ.1 ⟨x, hxP⟩]
            rfl
          · rcases eq_or_lt_of_le hγα with rfl | hlt
            · rfl
            · rw [hg_lim]
              exact projectiveHomeoGlue_domRestrict₂ (fun _ ↦ Bool)
                (B := fun γ : Set.Iio α ↦ A_seq γ.1)
                (fun {γ₁ γ₂ : Set.Iio α} (hle : γ₁ ≤ γ₂) ↦ hmono hle)
                (hlim α hlim') (fun γ ↦ g_seq γ.1) hcomp w ⟨γ, hlt⟩
  let e_univ : (A → Bool) ≃ₜ (∀ b : (Set.univ : Set A), Bool) :=
    Homeomorph.piCongrLeft (Y := fun _ : (Set.univ : Set A) ↦ Bool) (Equiv.Set.univ A).symm
  let F_univ : (∀ b : (Set.univ : Set A), Bool) ≃ₜ (∀ b : (Set.univ : Set A), Bool) :=
    projectiveHomeoGlue (fun _ ↦ Bool) hmono hcov.symm g_seq
      fun γ₁ γ₂ hle w ↦ (hmain γ₂).2 γ₁ hle w
  refine ⟨(e_univ.trans F_univ).trans e_univ.symm, fun x ↦ ?_⟩
  funext a
  obtain ⟨α, haα⟩ := Set.mem_iUnion.mp (hcov.symm.subset (Set.mem_univ a))
  have hF_a : (e_univ.symm (F_univ (e_univ x.1))) a =
      F_univ (e_univ x.1) ⟨a, Set.mem_univ a⟩ := rfl
  change e_univ.symm (F_univ (e_univ x.1)) a = (f x).1 a
  rw [hF_a, projectiveHomeoGlue_apply_mem (fun _ ↦ Bool) hmono hcov.symm g_seq
    (fun γ₁ γ₂ hle w ↦ (hmain γ₂).2 γ₁ hle w) (e_univ x.1) α haα (Set.mem_univ a)]
  have hres_x : Set.domRestrict₂ (π := fun _ : A ↦ Bool)
      (hcov.symm ▸ Set.subset_iUnion A_seq α) (e_univ x.1) =
      (A_seq α).domRestrict x.1 := rfl
  rw [hres_x, (hmain α).1 ⟨(A_seq α).domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩, hfAt_comm α x]
  rfl

end TransfiniteExtension

end Papers.arxiv_2109_07214
