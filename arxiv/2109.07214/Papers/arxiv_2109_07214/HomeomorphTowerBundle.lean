/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Dimension.MichaelSelection
public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.CompactOpen.JacksonSubbasis
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Uniformity
import Papers.arxiv_2109_07214.HomeomorphProductSpace
import Papers.arxiv_2109_07214.HomeomorphTowerRec

/-!
# Transfinite Tower Homeomorphism Decomposition (Section 3)

Given a continuous well-ordered cover $\{A(\alpha) : \alpha \in \omega(\tau)\}$ of an uncountable
index set $A$ with countable initial slice $A(0)$ and countable increments $A(\alpha+1) \setminus
A(\alpha)$, the subgroup $\mathcal{H}_\xi(X)$ of autohomeomorphisms respecting every
$\pi_{A(\alpha)}$ is homeomorphic to $\mathcal{H}(X_{A(0)}) \times \prod_\alpha
C(X_{A(\alpha)}, \mathcal{H}(X_{A(\alpha+1) \setminus A(\alpha)}))$ and is therefore an
absolute extensor for zero-dimensional compact Hausdorff spaces.

## Main declarations

- `Papers.arxiv_2109_07214.isAbsoluteExtensorForCompactZeroDim_Hxi`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 3
  (Proof of Theorem 3.4, lines 336–359).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Ordinal Topology

namespace Papers.arxiv_2109_07214

universe u v w

section TowerBundle

private lemma ord_succ_lt_of_uncountable {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    (α : τ.ord.ToType) : α < Order.succ α := by
  have hsucc_lt : Order.succ (Ordinal.ToType.mk.symm α).1 < τ.ord :=
    (Cardinal.isSuccLimit_ord hunc.le).succ_lt (Ordinal.ToType.mk.symm α).2
  let β : τ.ord.ToType := Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm α).1, hsucc_lt⟩
  have hαβ : α < β := by
    rw [← Ordinal.ToType.mk.apply_symm_apply α]
    exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ _))
  exact Order.lt_succ_of_not_isMax (not_isMax_of_lt hαβ)

private lemma isCompletelyMetrizableSpace_continuousMap_of_compact
    (W : Type*) [TopologicalSpace W] [CompactSpace W]
    (M : Type*) [TopologicalSpace M] [IsCompletelyMetrizableSpace M] :
    IsCompletelyMetrizableSpace C(W, M) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable M
  exact (ContinuousMap.isometryEquivBoundedOfCompact W M).toHomeomorph
    |>.isClosedEmbedding.IsCompletelyMetrizableSpace

private lemma surjective_domRestrict_pi {A : Type*} {F : A → Type*} [∀ a, Nonempty (F a)]
    (B : Set A) : Function.Surjective (B.domRestrict : (∀ a, F a) → ∀ b : B, F b.1) := by
  classical
  intro y
  refine ⟨fun a ↦ if ha : a ∈ B then y ⟨a, ha⟩ else Classical.arbitrary (F a), ?_⟩
  funext ⟨b, hb⟩
  exact dite_eq_left hb

private noncomputable def fiberHomeoOfAdmissible {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] {B C : Set A} (hBC : B ⊆ C)
    (fC : (∀ c : C, F c.1) ≃ₜ (∀ c : C, F c.1))
    (fB : (∀ b : B, F b.1) ≃ₜ (∀ b : B, F b.1))
    (hcomm : ∀ z : ∀ c : C, F c.1,
      Set.domRestrict₂ hBC (fC z) = fB (Set.domRestrict₂ hBC z))
    (u : ∀ b : B, F b.1) :
    (∀ d : ↥(C \ B), F d.1) ≃ₜ (∀ d : ↥(C \ B), F d.1) :=
  let s := prodRestrictHomeomorph F hBC
  have hcomm_symm (w : ∀ c : C, F c.1) :
      Set.domRestrict₂ hBC (fC.symm w) = fB.symm (Set.domRestrict₂ hBC w) := by
    apply fB.injective
    rw [fB.apply_symm_apply, ← hcomm (fC.symm w), fC.apply_symm_apply]
  { toFun := fun v ↦ (s (fC (s.symm (u, v)))).2
    invFun := fun v' ↦ (s (fC.symm (s.symm (fB u, v')))).2
    left_inv := fun v ↦ by
      have hfst : (s (fC (s.symm (u, v)))).1 = fB u := by
        change Set.domRestrict₂ hBC (fC (s.symm (u, v))) = fB u
        rw [hcomm]
        exact congrArg fB (congrArg Prod.fst (s.apply_symm_apply (u, v)))
      have hpair : s (fC (s.symm (u, v))) = (fB u, (s (fC (s.symm (u, v)))).2) :=
        Prod.ext hfst rfl
      have hval : s.symm (fB u, (s (fC (s.symm (u, v)))).2) = fC (s.symm (u, v)) := by
        rw [← hpair, s.symm_apply_apply]
      change (s (fC.symm (s.symm (fB u, (s (fC (s.symm (u, v)))).2)))).2 = v
      rw [hval, fC.symm_apply_apply, s.apply_symm_apply]
    right_inv := fun v' ↦ by
      have hfst : (s (fC.symm (s.symm (fB u, v')))).1 = u := by
        change Set.domRestrict₂ hBC (fC.symm (s.symm (fB u, v'))) = u
        rw [hcomm_symm]
        have hfB : Set.domRestrict₂ hBC (s.symm (fB u, v')) = fB u :=
          congrArg Prod.fst (s.apply_symm_apply (fB u, v'))
        rw [hfB, fB.symm_apply_apply]
      have hpair : s (fC.symm (s.symm (fB u, v'))) =
          (u, (s (fC.symm (s.symm (fB u, v')))).2) := Prod.ext hfst rfl
      have hval : s.symm (u, (s (fC.symm (s.symm (fB u, v')))).2) =
          fC.symm (s.symm (fB u, v')) := by
        rw [← hpair, s.symm_apply_apply]
      change (s (fC (s.symm (u, (s (fC.symm (s.symm (fB u, v')))).2)))).2 = v'
      rw [hval, fC.apply_symm_apply, s.apply_symm_apply]
    continuous_toFun := continuous_snd.comp (s.continuous.comp (fC.continuous.comp
      (s.symm.continuous.comp (continuous_const.prodMk continuous_id))))
    continuous_invFun := continuous_snd.comp (s.continuous.comp (fC.symm.continuous.comp
      (s.symm.continuous.comp (continuous_const.prodMk continuous_id)))) }

private noncomputable def fiberHomeoContOfAdmissible {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {B C : Set A} (hBC : B ⊆ C)
    (fC : (∀ c : C, F c.1) ≃ₜ (∀ c : C, F c.1))
    (fB : (∀ b : B, F b.1) ≃ₜ (∀ b : B, F b.1))
    (hcomm : ∀ z : ∀ c : C, F c.1,
      Set.domRestrict₂ hBC (fC z) = fB (Set.domRestrict₂ hBC z)) :
    C(∀ b : B, F b.1, (∀ d : ↥(C \ B), F d.1) ≃ₜ (∀ d : ↥(C \ B), F d.1)) where
  toFun := fiberHomeoOfAdmissible hBC fC fB hcomm
  continuous_toFun := by
    let s := prodRestrictHomeomorph F hBC
    rw [(isInducing_toContinuousMap_of_compact_t2 (∀ d : ↥(C \ B), F d.1)).continuous_iff]
    let g : C((∀ b : B, F b.1) × (∀ d : ↥(C \ B), F d.1), ∀ d : ↥(C \ B), F d.1) :=
      ⟨fun p ↦ (s (fC (s.symm p))).2,
        continuous_snd.comp (s.continuous.comp (fC.continuous.comp s.symm.continuous))⟩
    have heq : (Homeomorph.toContinuousMap ∘ fiberHomeoOfAdmissible hBC fC fB hcomm) =
        ContinuousMap.curry g := by
      funext u
      apply ContinuousMap.ext; intro v
      simp only [Function.comp_apply, Homeomorph.toContinuousMap_apply,
        ContinuousMap.curry_apply, ContinuousMap.coe_mk, fiberHomeoOfAdmissible, g]
      rfl
    rw [heq]
    exact (ContinuousMap.curry g).continuous

private lemma continuous_towerFwd_pair {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A}
    (td : IsContinuousCoordCover F τ A_seq) (α : τ.ord.ToType) :
    Continuous fun q :
      (((∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
        (∀ b : A_seq (towerZeroIdx td.hunc), F b.1)) ×
      ∀ β : τ.ord.ToType, C(∀ b : A_seq β, F b.1,
        (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1))) × (∀ a : A, F a) ↦
      towerFwd td q.1.1 q.1.2 α ((A_seq α).domRestrict q.2) := by
  classical
  let α₀ : τ.ord.ToType := towerZeroIdx td.hunc
  let PSpace := ((∀ b : A_seq α₀, F b.1) ≃ₜ (∀ b : A_seq α₀, F b.1)) ×
    ∀ β : τ.ord.ToType, C(∀ b : A_seq β, F b.1,
      (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
        (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1))
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h0 : α = α₀
    · subst h0
      have heq : (fun q : PSpace × (∀ a : A, F a) ↦
          towerFwd td q.1.1 q.1.2 α₀ ((A_seq α₀).domRestrict q.2)) =
          fun q : PSpace × (∀ a : A, F a) ↦ q.1.1 ((A_seq α₀).domRestrict q.2) := by
        funext q; rw [towerFwd_zero]
      rw [heq]
      exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        ((Pi.continuous_domRestrict (A_seq α₀)).comp continuous_snd))
    · by_cases hsucc : ∃ β : τ.ord.ToType, Order.succ β = α
      · obtain ⟨β, rfl⟩ := hsucc
        have hβlt := ord_succ_lt_of_uncountable td.hunc β
        let s := prodRestrictHomeomorph F (td.subset_succ β)
        simp_rw [towerFwd_succ]
        have hih := ih β hβlt
        have hdom₁ : Continuous fun q : PSpace × (∀ a : A, F a) ↦
            (s ((A_seq (Order.succ β)).domRestrict q.2)).1 :=
          (Pi.continuous_domRestrict (A_seq β)).comp continuous_snd
        have hdom₂ : Continuous fun q : PSpace × (∀ a : A, F a) ↦
            (s ((A_seq (Order.succ β)).domRestrict q.2)).2 :=
          (Pi.continuous_domRestrict (A_seq (Order.succ β) \ A_seq β)).comp continuous_snd
        have hφ : Continuous fun q : PSpace × (∀ a : A, F a) ↦
            q.1.2 β (s ((A_seq (Order.succ β)).domRestrict q.2)).1 :=
          continuous_eval.comp
            (((continuous_apply β).comp (continuous_snd.comp continuous_fst)).prodMk hdom₁)
        have hcomp₂ : Continuous fun q : PSpace × (∀ a : A, F a) ↦
            q.1.2 β (s ((A_seq (Order.succ β)).domRestrict q.2)).1
              (s ((A_seq (Order.succ β)).domRestrict q.2)).2 :=
          continuous_eval.comp (hφ.prodMk hdom₂)
        exact s.symm.continuous.comp (hih.prodMk hcomp₂)
      · have hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α := ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
        refine continuous_pi fun b ↦ ?_
        have hmem := td.mem_iUnion_of_lim hlim b.2
        have heq : (fun q : PSpace × (∀ a : A, F a) ↦
            towerFwd td q.1.1 q.1.2 α ((A_seq α).domRestrict q.2) b) =
            fun q : PSpace × (∀ a : A, F a) ↦ towerFwd td q.1.1 q.1.2 hmem.choose.1
              ((A_seq hmem.choose.1).domRestrict q.2) ⟨b.1, hmem.choose_spec⟩ := by
          funext q
          exact towerFwd_lim td q.1.1 q.1.2 hlim ((A_seq α).domRestrict q.2) b
        rw [heq]
        exact (continuous_apply ⟨b.1, hmem.choose_spec⟩).comp (ih hmem.choose.1 hmem.choose.2)

private lemma continuous_towerBwd_pair {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A}
    (td : IsContinuousCoordCover F τ A_seq) (α : τ.ord.ToType) :
    Continuous fun q :
      (((∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
        (∀ b : A_seq (towerZeroIdx td.hunc), F b.1)) ×
      ∀ β : τ.ord.ToType, C(∀ b : A_seq β, F b.1,
        (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1))) × (∀ a : A, F a) ↦
      towerBwd td q.1.1 q.1.2 α ((A_seq α).domRestrict q.2) := by
  classical
  let α₀ : τ.ord.ToType := towerZeroIdx td.hunc
  let PSpace := ((∀ b : A_seq α₀, F b.1) ≃ₜ (∀ b : A_seq α₀, F b.1)) ×
    ∀ β : τ.ord.ToType, C(∀ b : A_seq β, F b.1,
      (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
        (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1))
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h0 : α = α₀
    · subst h0
      have heq : (fun q : PSpace × (∀ a : A, F a) ↦
          towerBwd td q.1.1 q.1.2 α₀ ((A_seq α₀).domRestrict q.2)) =
          fun q : PSpace × (∀ a : A, F a) ↦ q.1.1.symm ((A_seq α₀).domRestrict q.2) := by
        funext q; rw [towerBwd_zero]
      rw [heq]
      exact continuous_eval.comp ((Homeomorph.continuous_symm_bilateral.comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((Pi.continuous_domRestrict (A_seq α₀)).comp continuous_snd))
    · by_cases hsucc : ∃ β : τ.ord.ToType, Order.succ β = α
      · obtain ⟨β, rfl⟩ := hsucc
        have hβlt := ord_succ_lt_of_uncountable td.hunc β
        let s := prodRestrictHomeomorph F (td.subset_succ β)
        simp_rw [towerBwd_succ]
        have hih := ih β hβlt
        have hdom₂ : Continuous fun q : PSpace × (∀ a : A, F a) ↦
            (s ((A_seq (Order.succ β)).domRestrict q.2)).2 :=
          (Pi.continuous_domRestrict (A_seq (Order.succ β) \ A_seq β)).comp continuous_snd
        have hφ : Continuous fun q : PSpace × (∀ a : A, F a) ↦
            (q.1.2 β (towerBwd td q.1.1 q.1.2 β ((A_seq β).domRestrict q.2))).symm :=
          Homeomorph.continuous_symm_bilateral.comp (continuous_eval.comp
            (((continuous_apply β).comp (continuous_snd.comp continuous_fst)).prodMk hih))
        have hcomp₂ : Continuous fun q : PSpace × (∀ a : A, F a) ↦
            (q.1.2 β (towerBwd td q.1.1 q.1.2 β ((A_seq β).domRestrict q.2))).symm
              (s ((A_seq (Order.succ β)).domRestrict q.2)).2 :=
          continuous_eval.comp (hφ.prodMk hdom₂)
        exact s.symm.continuous.comp (hih.prodMk hcomp₂)
      · have hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α := ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
        refine continuous_pi fun b ↦ ?_
        have hmem := td.mem_iUnion_of_lim hlim b.2
        have heq : (fun q : PSpace × (∀ a : A, F a) ↦
            towerBwd td q.1.1 q.1.2 α ((A_seq α).domRestrict q.2) b) =
            fun q : PSpace × (∀ a : A, F a) ↦ towerBwd td q.1.1 q.1.2 hmem.choose.1
              ((A_seq hmem.choose.1).domRestrict q.2) ⟨b.1, hmem.choose_spec⟩ := by
          funext q
          exact towerBwd_lim td q.1.1 q.1.2 hlim ((A_seq α).domRestrict q.2) b
        rw [heq]
        exact (continuous_apply ⟨b.1, hmem.choose_spec⟩).comp (ih hmem.choose.1 hmem.choose.2)

private noncomputable def towerHomeo {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A}
    (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    (∀ a : A, F a) ≃ₜ (∀ a : A, F a) where
  toFun x a := towerFwd td f₀ φ (towerPickIdx td a)
    ((A_seq (towerPickIdx td a)).domRestrict x) ⟨a, towerPickIdx_mem td a⟩
  invFun y a := towerBwd td f₀ φ (towerPickIdx td a)
    ((A_seq (towerPickIdx td a)).domRestrict y) ⟨a, towerPickIdx_mem td a⟩
  left_inv x := funext fun a ↦ by
    have hF_res : (A_seq (towerPickIdx td a)).domRestrict (fun a' ↦
        towerFwd td f₀ φ (towerPickIdx td a')
          ((A_seq (towerPickIdx td a')).domRestrict x) ⟨a', towerPickIdx_mem td a'⟩) =
        towerFwd td f₀ φ (towerPickIdx td a)
          ((A_seq (towerPickIdx td a)).domRestrict x) := by
      funext ⟨a', ha'⟩
      rcases le_total (towerPickIdx td a) (towerPickIdx td a') with hle | hle
      · exact congr_fun (towerFwd_restrict td f₀ φ _ _ hle
          ((A_seq (towerPickIdx td a')).domRestrict x)) ⟨a', ha'⟩
      · exact (congr_fun (towerFwd_restrict td f₀ φ _ _ hle
          ((A_seq (towerPickIdx td a)).domRestrict x)) ⟨a', towerPickIdx_mem td a'⟩).symm
    dsimp only
    rw [hF_res, towerBwd_towerFwd]
    rfl
  right_inv y := funext fun a ↦ by
    have hFinv_res : (A_seq (towerPickIdx td a)).domRestrict (fun a' ↦
        towerBwd td f₀ φ (towerPickIdx td a')
          ((A_seq (towerPickIdx td a')).domRestrict y) ⟨a', towerPickIdx_mem td a'⟩) =
        towerBwd td f₀ φ (towerPickIdx td a)
          ((A_seq (towerPickIdx td a)).domRestrict y) := by
      funext ⟨a', ha'⟩
      rcases le_total (towerPickIdx td a) (towerPickIdx td a') with hle | hle
      · exact congr_fun (towerBwd_restrict td f₀ φ _ _ hle
          ((A_seq (towerPickIdx td a')).domRestrict y)) ⟨a', ha'⟩
      · exact (congr_fun (towerBwd_restrict td f₀ φ _ _ hle
          ((A_seq (towerPickIdx td a)).domRestrict y)) ⟨a', towerPickIdx_mem td a'⟩).symm
    dsimp only
    rw [hFinv_res, towerFwd_towerBwd]
    rfl
  continuous_toFun := continuous_pi fun a ↦
    (continuous_apply (⟨a, towerPickIdx_mem td a⟩ : A_seq (towerPickIdx td a))).comp
      ((continuous_towerFwd_pair td (towerPickIdx td a)).comp
        ((continuous_const (y := (f₀, φ))).prodMk continuous_id))
  continuous_invFun := continuous_pi fun a ↦
    (continuous_apply (⟨a, towerPickIdx_mem td a⟩ : A_seq (towerPickIdx td a))).comp
      ((continuous_towerBwd_pair td (towerPickIdx td a)).comp
        ((continuous_const (y := (f₀, φ))).prodMk continuous_id))

private lemma towerHomeo_domRestrict {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A}
    (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1)))
    (α : τ.ord.ToType) (x : ∀ a : A, F a) :
    (A_seq α).domRestrict (towerHomeo td f₀ φ x) =
      towerFwd td f₀ φ α ((A_seq α).domRestrict x) := by
  funext ⟨a, ha⟩
  change towerFwd td f₀ φ (towerPickIdx td a) ((A_seq (towerPickIdx td a)).domRestrict x)
    ⟨a, towerPickIdx_mem td a⟩ = towerFwd td f₀ φ α ((A_seq α).domRestrict x) ⟨a, ha⟩
  rcases le_total α (towerPickIdx td a) with hle | hle
  · exact congr_fun (towerFwd_restrict td f₀ φ _ _ hle
      ((A_seq (towerPickIdx td a)).domRestrict x)) ⟨a, ha⟩
  · exact (congr_fun (towerFwd_restrict td f₀ φ _ _ hle
      ((A_seq α).domRestrict x)) ⟨a, towerPickIdx_mem td a⟩).symm

/-- The subgroup $\mathcal{H}_\xi(X)$ of autohomeomorphisms respecting a continuous well-ordered
coordinate filtration $\{A(\alpha) : \alpha \in \omega(\tau)\}$ is an absolute extensor for
zero-dimensional compact Hausdorff spaces. -/
theorem isAbsoluteExtensorForCompactZeroDim_Hxi {A : Type u} {F : A → Type v}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    (hunc : Cardinal.aleph0 < #A) (A_seq : (#A).ord.ToType → Set A)
    (hcov : (⋃ α, A_seq α) = Set.univ) (hmono : Monotone A_seq)
    (hzero : (A_seq (Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr
      (Cardinal.aleph0_pos.trans hunc)⟩)).Countable)
    (hsucc : ∀ α, (A_seq (Order.succ α) \ A_seq α).Countable)
    (hlim : ∀ α, (α ≠ Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr
      (Cardinal.aleph0_pos.trans hunc)⟩ ∧ ∀ β, Order.succ β ≠ α) →
      A_seq α = ⋃ γ : Set.Iio α, A_seq γ.1) :
    let Hξ : Set ((∀ a : A, F a) ≃ₜ (∀ a : A, F a)) :=
      {f | ∀ α, ∃ fα : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1),
        ∀ x : ∀ a : A, F a, (A_seq α).domRestrict (f x) = fα ((A_seq α).domRestrict x)}
    IsAbsoluteExtensorForCompactZeroDim.{max u v, w} ↥Hξ := by
  classical
  let τ : Cardinal.{u} := #A
  let I : Type u := τ.ord.ToType
  let α₀ : I := towerZeroIdx hunc
  let td : IsContinuousCoordCover F τ A_seq := ⟨hunc, hcov, hmono, hlim⟩
  let Hξ : Set ((∀ a : A, F a) ≃ₜ (∀ a : A, F a)) :=
    {f | ∀ α : I, ∃ fα : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1),
      ∀ x : ∀ a : A, F a, (A_seq α).domRestrict (f x) = fα ((A_seq α).domRestrict x)}
  let ProdSpace := ((∀ b : A_seq α₀, F b.1) ≃ₜ (∀ b : A_seq α₀, F b.1)) ×
    ∀ β : I, C(∀ b : A_seq β, F b.1,
      (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
        (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1))
  let fAt (f : ↥Hξ) (α : I) : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1) :=
    (f.2 α).choose
  have hfAt_spec (f : ↥Hξ) (α : I) (x : ∀ a : A, F a) :
      (A_seq α).domRestrict (f.1 x) = fAt f α ((A_seq α).domRestrict x) :=
    (f.2 α).choose_spec x
  have hfAt_comm (f : ↥Hξ) {γ α : I} (hγα : γ ≤ α) (z : ∀ b : A_seq α, F b.1) :
      Set.domRestrict₂ (hmono hγα) (fAt f α z) = fAt f γ (Set.domRestrict₂ (hmono hγα) z) := by
    obtain ⟨x, rfl⟩ := surjective_domRestrict_pi (A_seq α) z
    calc Set.domRestrict₂ (hmono hγα) (fAt f α ((A_seq α).domRestrict x))
        = Set.domRestrict₂ (hmono hγα) ((A_seq α).domRestrict (f.1 x)) := by rw [← hfAt_spec]
      _ = (A_seq γ).domRestrict (f.1 x) := rfl
      _ = fAt f γ ((A_seq γ).domRestrict x) := hfAt_spec f γ x
  have hcont_fAt (α : I) : Continuous fun f : ↥Hξ ↦ fAt f α := by
    change @Continuous _ _ _ Homeomorph.bilateralCompactOpen (fun f : ↥Hξ ↦ fAt f α)
    rw [Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2,
      Homeomorph.forwardCompactOpen_eq_generateFrom, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hU, rfl⟩
    let π : (∀ a : A, F a) → ∀ b : A_seq α, F b.1 := (A_seq α).domRestrict
    have hπ_cont : Continuous π := Pi.continuous_domRestrict (A_seq α)
    have hK_comp : IsCompact (π ⁻¹' K) := (hK.isClosed.preimage hπ_cont).isCompact
    have hU_open : IsOpen (π ⁻¹' U) := hU.preimage hπ_cont
    have heq : (fun f : ↥Hξ ↦ fAt f α) ⁻¹'
        {h : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1) | MapsTo h K U} =
        Subtype.val ⁻¹' {h : (∀ a : A, F a) ≃ₜ (∀ a : A, F a) |
          MapsTo h (π ⁻¹' K) (π ⁻¹' U)} := by
      ext f
      simp only [mem_preimage, mem_ofPred_eq, MapsTo]
      constructor
      · intro hf x hx
        change (A_seq α).domRestrict (f.1 x) ∈ U
        rw [hfAt_spec f α x]
        exact hf hx
      · intro hf y hy
        obtain ⟨x, rfl⟩ := surjective_domRestrict_pi (A_seq α) y
        rw [← hfAt_spec f α x]
        exact hf hy
    rw [heq]
    exact (Homeomorph.isOpen_setOf_mapsTo hK_comp hU_open).preimage continuous_subtype_val
  let e_toFun (f : ↥Hξ) : ProdSpace :=
    (fAt f α₀, fun β : I ↦
      fiberHomeoContOfAdmissible (td.subset_succ β)
        (fAt f (Order.succ β)) (fAt f β)
        (hfAt_comm f (ord_succ_lt_of_uncountable hunc β).le))
  have he_toFun_cont : Continuous e_toFun := by
    refine Continuous.prodMk (hcont_fAt α₀) (continuous_pi fun β ↦ ?_)
    let B := A_seq β
    let C := A_seq (Order.succ β)
    let s := prodRestrictHomeomorph F (td.subset_succ β)
    let postMap : C(∀ b : B, F b.1, (∀ d : ↥(C \ B), F d.1) ≃ₜ (∀ d : ↥(C \ B), F d.1)) →
        C(∀ b : B, F b.1, C(∀ d : ↥(C \ B), F d.1, ∀ d : ↥(C \ B), F d.1)) :=
      ContinuousMap.comp ⟨Homeomorph.toContinuousMap, Homeomorph.continuous_toContinuousMap⟩
    have hind_post : IsInducing postMap := ContinuousMap.isInducing_postcomp _
      (isInducing_toContinuousMap_of_compact_t2 _)
    rw [hind_post.continuous_iff]
    let g_cm (f : ↥Hξ) :
        C((∀ b : B, F b.1) × (∀ d : ↥(C \ B), F d.1), ∀ d : ↥(C \ B), F d.1) :=
      (⟨Prod.snd, continuous_snd⟩ : C((∀ b : B, F b.1) × (∀ d : ↥(C \ B), F d.1), _)).comp
        ((s : C(∀ c : C, F c.1, _)).comp
          ((fAt f (Order.succ β)).toContinuousMap.comp (s.symm : C(_, ∀ c : C, F c.1))))
    have hg_cont : Continuous g_cm :=
      ((ContinuousMap.continuous_postcomp _).comp (ContinuousMap.continuous_postcomp _)).comp
        ((ContinuousMap.continuous_precomp _).comp
          (Homeomorph.continuous_toContinuousMap.comp (hcont_fAt (Order.succ β))))
    have hcurry_eq : (postMap ∘ fun f : ↥Hξ ↦ (e_toFun f).2 β) =
        fun f : ↥Hξ ↦ ContinuousMap.curry (g_cm f) := by
      funext f
      apply ContinuousMap.ext; intro u
      apply ContinuousMap.ext; intro v
      simp only [postMap, e_toFun, fiberHomeoContOfAdmissible, fiberHomeoOfAdmissible, g_cm,
        Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.curry_apply,
        ContinuousMap.coe_mk, Homeomorph.toContinuousMap_apply]
      rfl
    rw [hcurry_eq]
    exact Homeomorph.curry.continuous.comp hg_cont
  let e_invFun (p : ProdSpace) : ↥Hξ :=
    ⟨towerHomeo td p.1 p.2, fun α ↦
      ⟨{ toFun := towerFwd td p.1 p.2 α
         invFun := towerBwd td p.1 p.2 α
         left_inv := towerBwd_towerFwd td p.1 p.2 α
         right_inv := towerFwd_towerBwd td p.1 p.2 α
         continuous_toFun := by
           have hcont : Continuous (towerFwd td p.1 p.2 α ∘ (A_seq α).domRestrict) :=
             (continuous_towerFwd_pair td α).comp
               (continuous_const.prodMk (continuous_id (X := ∀ a : A, F a)))
           have hquot : Topology.IsQuotientMap ((A_seq α).domRestrict :
               (∀ a : A, F a) → ∀ b : A_seq α, F b.1) :=
             Topology.IsQuotientMap.of_surjective_continuous
               (surjective_domRestrict_pi (A_seq α)) (Pi.continuous_domRestrict (A_seq α))
           exact hquot.continuous_iff.mpr hcont
         continuous_invFun := by
           have hcont : Continuous (towerBwd td p.1 p.2 α ∘ (A_seq α).domRestrict) :=
             (continuous_towerBwd_pair td α).comp
               (continuous_const.prodMk (continuous_id (X := ∀ a : A, F a)))
           have hquot : Topology.IsQuotientMap ((A_seq α).domRestrict :
               (∀ a : A, F a) → ∀ b : A_seq α, F b.1) :=
             Topology.IsQuotientMap.of_surjective_continuous
               (surjective_domRestrict_pi (A_seq α)) (Pi.continuous_domRestrict (A_seq α))
           exact hquot.continuous_iff.mpr hcont },
       towerHomeo_domRestrict td p.1 p.2 α⟩⟩
  have he_invFun_cont : Continuous e_invFun := by
    rw [continuous_induced_rng, Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun a ↦ ?_)
      refine ((continuous_apply (⟨a, towerPickIdx_mem td a⟩ :
        A_seq (towerPickIdx td a))).comp
          (continuous_towerFwd_pair td (towerPickIdx td a))).congr fun ⟨p, x⟩ ↦ ?_
      simp only [Function.comp_apply, Function.uncurry_apply_pair,
        Homeomorph.bilateralEmbedding_def, Homeomorph.toContinuousMap_apply]
      rfl
    · refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun a ↦ ?_)
      refine ((continuous_apply (⟨a, towerPickIdx_mem td a⟩ :
        A_seq (towerPickIdx td a))).comp
          (continuous_towerBwd_pair td (towerPickIdx td a))).congr fun ⟨p, y⟩ ↦ ?_
      simp only [Function.comp_apply, Function.uncurry_apply_pair,
        Homeomorph.bilateralEmbedding_def, Homeomorph.toContinuousMap_apply]
      rfl
  have he_left_inv : Function.LeftInverse e_invFun e_toFun := by
    intro f
    have hfwd_eq (α : I) :
        towerFwd td (e_toFun f).1 (e_toFun f).2 α = fAt f α := by
      induction α using WellFoundedLT.induction with
      | ind α ih =>
        by_cases h0 : α = α₀
        · subst h0; exact towerFwd_zero td _ _
        · by_cases hsucc : ∃ β : I, Order.succ β = α
          · obtain ⟨β, rfl⟩ := hsucc
            have hβlt := ord_succ_lt_of_uncountable hunc β
            let s := prodRestrictHomeomorph F (td.subset_succ β)
            rw [towerFwd_succ, ih β hβlt]
            funext z
            have hpair : (fAt f β (s z).1,
                fiberHomeoOfAdmissible (td.subset_succ β) (fAt f (Order.succ β)) (fAt f β)
                  (hfAt_comm f (ord_succ_lt_of_uncountable hunc β).le) (s z).1 (s z).2) =
                s (fAt f (Order.succ β) z) := by
              refine Prod.ext (hfAt_comm f (ord_succ_lt_of_uncountable hunc β).le z).symm ?_
              change (s (fAt f (Order.succ β) (s.symm ((s z).1, (s z).2)))).2 =
                (s (fAt f (Order.succ β) z)).2
              rw [s.symm_apply_apply]
            change s.symm (fAt f β (s z).1,
              fiberHomeoOfAdmissible (td.subset_succ β) (fAt f (Order.succ β)) (fAt f β)
                (hfAt_comm f (ord_succ_lt_of_uncountable hunc β).le) (s z).1 (s z).2) =
              fAt f (Order.succ β) z
            rw [hpair, s.symm_apply_apply]
          · have hlim' : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α := ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
            funext z b
            rw [towerFwd_lim td _ _ hlim']
            have hmem := td.mem_iUnion_of_lim hlim' b.2
            rw [ih hmem.choose.1 hmem.choose.2]
            exact congr_fun (hfAt_comm f hmem.choose.2.le z).symm ⟨b.1, hmem.choose_spec⟩
    apply Subtype.ext
    ext x a
    let α := towerPickIdx td a
    have ha : a ∈ A_seq α := towerPickIdx_mem td a
    have h1 : (A_seq α).domRestrict ((e_invFun (e_toFun f)).1 x) =
        towerFwd td (e_toFun f).1 (e_toFun f).2 α ((A_seq α).domRestrict x) :=
      towerHomeo_domRestrict td (e_toFun f).1 (e_toFun f).2 α x
    have h2 : towerFwd td (e_toFun f).1 (e_toFun f).2 α ((A_seq α).domRestrict x) =
        (A_seq α).domRestrict (f.1 x) := by
      rw [hfwd_eq α, hfAt_spec f α x]
    exact congr_fun (h1.trans h2) ⟨a, ha⟩
  have he_right_inv : Function.RightInverse e_invFun e_toFun := by
    intro p
    have hfAt_eq (α : I) :
        (fAt (e_invFun p) α : (∀ b : A_seq α, F b.1) → (∀ b : A_seq α, F b.1)) =
          towerFwd td p.1 p.2 α := by
      funext z
      obtain ⟨x, rfl⟩ := surjective_domRestrict_pi (A_seq α) z
      rw [← hfAt_spec (e_invFun p) α x]
      exact towerHomeo_domRestrict td p.1 p.2 α x
    refine Prod.ext (Homeomorph.ext fun u ↦ ?_)
      (funext fun β ↦ ContinuousMap.ext fun u ↦ Homeomorph.ext fun v ↦ ?_)
    · exact (congr_fun (hfAt_eq α₀) u).trans (congr_fun (towerFwd_zero td p.1 p.2) u)
    · let s := prodRestrictHomeomorph F (td.subset_succ β)
      change (s (fAt (e_invFun p) (Order.succ β) (s.symm (u, v)))).2 = p.2 β u v
      have hsucc_eq : fAt (e_invFun p) (Order.succ β) (s.symm (u, v)) =
          s.symm (towerFwd td p.1 p.2 β u, p.2 β u v) := by
        calc fAt (e_invFun p) (Order.succ β) (s.symm (u, v))
            = towerFwd td p.1 p.2 (Order.succ β) (s.symm (u, v)) :=
              congr_fun (hfAt_eq (Order.succ β)) (s.symm (u, v))
          _ = s.symm (towerFwd td p.1 p.2 β (s (s.symm (u, v))).1,
                p.2 β (s (s.symm (u, v))).1 (s (s.symm (u, v))).2) :=
              congr_fun (towerFwd_succ td p.1 p.2 β) (s.symm (u, v))
          _ = s.symm (towerFwd td p.1 p.2 β u, p.2 β u v) := by
              rw [s.apply_symm_apply]
      rw [hsucc_eq, s.apply_symm_apply]
  let e : ↥Hξ ≃ₜ ProdSpace :=
    { toFun := e_toFun
      invFun := e_invFun
      left_inv := he_left_inv
      right_inv := he_right_inv
      continuous_toFun := he_toFun_cont
      continuous_invFun := he_invFun_cont }
  have _ : Countable ↥(A_seq α₀) := hzero.to_subtype
  have hAE₀ : IsAbsoluteExtensorForCompactZeroDim.{max u v, w}
      ((∀ b : A_seq α₀, F b.1) ≃ₜ (∀ b : A_seq α₀, F b.1)) :=
    isAbsoluteExtensorForCompactZeroDim_homeomorph_pi_countable
  have hAE_β (β : I) : IsAbsoluteExtensorForCompactZeroDim.{max u v, w}
      C(∀ b : A_seq β, F b.1,
        (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1)) := by
    have _ : Countable ↥(A_seq (Order.succ β) \ A_seq β) := (hsucc β).to_subtype
    have _ : IsCompletelyMetrizableSpace
        ((∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1)) :=
      isCompletelyMetrizableSpace_homeomorph_of_compact_metrizable _
    have _ : IsCompletelyMetrizableSpace
        C(∀ b : A_seq β, F b.1,
          (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
            (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1)) :=
      isCompletelyMetrizableSpace_continuousMap_of_compact _ _
    have _ : Nonempty
        C(∀ b : A_seq β, F b.1,
          (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1) ≃ₜ
            (∀ d : ↥(A_seq (Order.succ β) \ A_seq β), F d.1)) :=
      ⟨ContinuousMap.const _ (Homeomorph.refl _)⟩
    exact isAbsoluteExtensorForCompactZeroDim_of_isCompletelyMetrizableSpace _
  exact (hAE₀.prod (isAbsoluteExtensorForCompactZeroDim_pi hAE_β)).of_homeomorph e.symm

end TowerBundle

end Papers.arxiv_2109_07214
