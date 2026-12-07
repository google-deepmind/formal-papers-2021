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
public import Papers.arxiv_2109_07214.HomeomorphProductSpace
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Papers.arxiv_2109_07214.FiberExtension

/-!
# Transfinite Tower Recursion Core (Section 3)

Topological helpers for complete metrizability and `IsAbsoluteExtensorForCompactZeroDim`, together
with well-founded transfinite recursion (`towerFwd`, `towerBwd`) along a continuous well-ordered
coordinate cover $\{A(\alpha) : \alpha \in \omega(\tau)\}$ for the decomposition of
$\mathcal{H}_\xi(X)$ in Section 3 of `arXiv:2109.07214`.

## Main declarations

- `Papers.arxiv_2109_07214.isInducing_toContinuousMap_of_compact_t2`
- `Papers.arxiv_2109_07214.isCompletelyMetrizableSpace_homeomorph_of_compact_metrizable`
- `Papers.arxiv_2109_07214.isAbsoluteExtensorForCompactZeroDim_homeomorph_pi_countable`
- `Papers.arxiv_2109_07214.IsContinuousCoordCover`, `Papers.arxiv_2109_07214.towerFwd`,
  `Papers.arxiv_2109_07214.towerBwd`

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

section TopologicalHelpers

/-- For a compact Hausdorff space $W$, Arens's bilateral compact-open topology on $W \simeqₜ W$ is
induced by `Homeomorph.toContinuousMap` into `C(W, W)`. -/
theorem isInducing_toContinuousMap_of_compact_t2 (W : Type*) [TopologicalSpace W]
    [CompactSpace W] [T2Space W] :
    IsInducing (Homeomorph.toContinuousMap : (W ≃ₜ W) → C(W, W)) :=
  ⟨Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2.trans
    Homeomorph.forwardCompactOpen_def⟩

/-- The autohomeomorphism group of a compact metrizable space is completely metrizable. -/
theorem isCompletelyMetrizableSpace_homeomorph_of_compact_metrizable
    (Z : Type*) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z] :
    IsCompletelyMetrizableSpace (Z ≃ₜ Z) := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  exact isCompletelyMetrizableSpace_homeomorph_of_compact_metric Z

/-- Countable products of compact metric spaces have an autohomeomorphism group that is an
absolute extensor for zero-dimensional compact Hausdorff spaces. -/
theorem isAbsoluteExtensorForCompactZeroDim_homeomorph_pi_countable {A : Type u}
    {F : A → Type v} [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [Countable A] :
    IsAbsoluteExtensorForCompactZeroDim.{max u v, w} ((∀ a, F a) ≃ₜ (∀ a, F a)) := by
  have _ : IsCompletelyMetrizableSpace ((∀ a, F a) ≃ₜ (∀ a, F a)) :=
    isCompletelyMetrizableSpace_homeomorph_of_compact_metrizable (∀ a, F a)
  exact isAbsoluteExtensorForCompactZeroDim_of_isCompletelyMetrizableSpace _

end TopologicalHelpers

section OrdinalHelpers

/-- Canonical initial index $0 \in \omega(\tau)$ when $\aleph_0 < \tau$. -/
@[expose] noncomputable def towerZeroIdx {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ) :
    τ.ord.ToType :=
  Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hunc)⟩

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
  · exfalso
    exact not_lt_of_ge ((le_of_eq h.symm).trans (Order.succ_le_of_lt hlt')) (hlt β)
  · exact heq
  · exfalso
    exact not_lt_of_ge ((le_of_eq h).trans (Order.succ_le_of_lt hgt)) (hlt γ)

end OrdinalHelpers

section TowerRecursion

/-- Continuous well-ordered coordinate cover data along $\omega(\tau)$ for an uncountable
cardinal $\tau > \aleph_0$. -/
structure IsContinuousCoordCover {A : Type u} (F : A → Type v)
    (τ : Cardinal.{u}) (A_seq : τ.ord.ToType → Set A) : Prop where
  /-- Uncountability of the cardinal $\tau$. -/
  hunc : Cardinal.aleph0 < τ
  /-- Covering property $\bigcup_\alpha A(\alpha) = A$. -/
  hcov : (⋃ α, A_seq α) = Set.univ
  /-- Monotonicity of the filtration. -/
  hmono : Monotone A_seq
  /-- Continuity at limit ordinals. -/
  hlim : ∀ α, (α ≠ towerZeroIdx hunc ∧ ∀ β, Order.succ β ≠ α) →
    A_seq α = ⋃ γ : Set.Iio α, A_seq γ.1

/-- Successor inclusion $A(\beta) \subseteq A(\beta + 1)$ for a `IsContinuousCoordCover`. -/
theorem IsContinuousCoordCover.subset_succ {A : Type u} {F : A → Type v} {τ : Cardinal.{u}}
    {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq) (β : τ.ord.ToType) :
    A_seq β ⊆ A_seq (Order.succ β) :=
  td.hmono (ord_succ_lt_of_uncountable td.hunc β).le

/-- Membership decomposition at limit ordinals for a `IsContinuousCoordCover`. -/
theorem IsContinuousCoordCover.mem_iUnion_of_lim {A : Type u} {F : A → Type v} {τ : Cardinal.{u}}
    {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq) {α : τ.ord.ToType}
    (hlim : α ≠ towerZeroIdx td.hunc ∧ ∀ β : τ.ord.ToType, Order.succ β ≠ α)
    {a : A} (ha : a ∈ A_seq α) :
    ∃ γ : Set.Iio α, a ∈ A_seq γ.1 :=
  Set.mem_iUnion.mp ((td.hlim α hlim).subset ha)

/-- Choice of stage $\alpha \in \omega(\tau)$ containing coordinate $a \in A$. -/
noncomputable def towerPickIdx {A : Type u} {F : A → Type v} {τ : Cardinal.{u}}
    {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq) (a : A) : τ.ord.ToType :=
  (Set.mem_iUnion.mp (td.hcov ▸ Set.mem_univ a)).choose

/-- Membership $a \in A(\text{towerPickIdx}\;a)$. -/
theorem towerPickIdx_mem {A : Type u} {F : A → Type v} {τ : Cardinal.{u}}
    {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq) (a : A) :
    a ∈ A_seq (towerPickIdx td a) :=
  (Set.mem_iUnion.mp (td.hcov ▸ Set.mem_univ a)).choose_spec

private lemma domRestrict₂_prodRestrictHomeomorph_symm {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] {B C : Set A} (hBC : B ⊆ C)
    (u : ∀ b : B, F b.1) (v : ∀ d : ↥(C \ B), F d.1) :
    Set.domRestrict₂ hBC ((prodRestrictHomeomorph F hBC).symm (u, v)) = u :=
  funext fun ⟨_, hb⟩ ↦ prodRestrictHomeomorph_symm_apply_mem F hBC (u, v) hb

/-- Forward well-founded transfinite reconstruction of coordinate-level maps from
$(f_0, \varphi)$ along `td : IsContinuousCoordCover F τ A_seq`. -/
noncomputable def towerFwd {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A}
    (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    ∀ α : τ.ord.ToType, (∀ b : A_seq α, F b.1) → (∀ b : A_seq α, F b.1) := by
  classical
  let α₀ : τ.ord.ToType := towerZeroIdx td.hunc
  let step : ∀ α : τ.ord.ToType,
      (∀ γ : τ.ord.ToType, γ < α → (∀ b : A_seq γ, F b.1) → (∀ b : A_seq γ, F b.1)) →
      (∀ b : A_seq α, F b.1) → (∀ b : A_seq α, F b.1) := fun α rec ↦
    if h0 : α = α₀ then h0 ▸ (f₀ : (∀ b : A_seq α₀, F b.1) → (∀ b : A_seq α₀, F b.1))
    else if hsucc : ∃ β : τ.ord.ToType, Order.succ β = α then
      let β := hsucc.choose
      let hβ : Order.succ β = α := hsucc.choose_spec
      let hlt : β < α := hβ ▸ ord_succ_lt_of_uncountable td.hunc β
      let s := prodRestrictHomeomorph F (td.subset_succ β)
      let gβ : (∀ b : A_seq (Order.succ β), F b.1) → (∀ b : A_seq (Order.succ β), F b.1) :=
        fun z ↦ s.symm (rec β hlt (s z).1, φ β (s z).1 (s z).2)
      hβ ▸ gβ
    else fun z b ↦
      have hne_succ : ∀ β, Order.succ β ≠ α := fun β hβ ↦ hsucc ⟨β, hβ⟩
      let hmem := td.mem_iUnion_of_lim ⟨h0, hne_succ⟩ b.2
      let γ := hmem.choose
      rec γ.1 γ.2 (Set.domRestrict₂ (td.hmono γ.2.le) z) ⟨b.1, hmem.choose_spec⟩
  exact wellFounded_lt.fix step

/-- Backward well-founded transfinite reconstruction of coordinate-level inverse maps from
$(f_0, \varphi)$ along `td : IsContinuousCoordCover F τ A_seq`. -/
noncomputable def towerBwd {A : Type u} {F : A → Type v}
    [∀ a, TopologicalSpace (F a)] {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A}
    (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    ∀ α : τ.ord.ToType, (∀ b : A_seq α, F b.1) → (∀ b : A_seq α, F b.1) := by
  classical
  let α₀ : τ.ord.ToType := towerZeroIdx td.hunc
  let step : ∀ α : τ.ord.ToType,
      (∀ γ : τ.ord.ToType, γ < α → (∀ b : A_seq γ, F b.1) → (∀ b : A_seq γ, F b.1)) →
      (∀ b : A_seq α, F b.1) → (∀ b : A_seq α, F b.1) := fun α rec ↦
    if h0 : α = α₀ then h0 ▸ (f₀.symm : (∀ b : A_seq α₀, F b.1) → (∀ b : A_seq α₀, F b.1))
    else if hsucc : ∃ β : τ.ord.ToType, Order.succ β = α then
      let β := hsucc.choose
      let hβ : Order.succ β = α := hsucc.choose_spec
      let hlt : β < α := hβ ▸ ord_succ_lt_of_uncountable td.hunc β
      let s := prodRestrictHomeomorph F (td.subset_succ β)
      let gβ : (∀ b : A_seq (Order.succ β), F b.1) → (∀ b : A_seq (Order.succ β), F b.1) :=
        fun w ↦
          let u' := rec β hlt (s w).1
          s.symm (u', (φ β u').symm (s w).2)
      hβ ▸ gβ
    else fun w b ↦
      have hne_succ : ∀ β, Order.succ β ≠ α := fun β hβ ↦ hsucc ⟨β, hβ⟩
      let hmem := td.mem_iUnion_of_lim ⟨h0, hne_succ⟩ b.2
      let γ := hmem.choose
      rec γ.1 γ.2 (Set.domRestrict₂ (td.hmono γ.2.le) w) ⟨b.1, hmem.choose_spec⟩
  exact wellFounded_lt.fix step

/-- Base equation for `towerFwd` at `towerZeroIdx`. -/
theorem towerFwd_zero {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    towerFwd td f₀ φ (towerZeroIdx td.hunc) = f₀ := by
  classical
  unfold towerFwd
  rw [WellFounded.fix_eq]
  simp

/-- Base equation for `towerBwd` at `towerZeroIdx`. -/
theorem towerBwd_zero {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    towerBwd td f₀ φ (towerZeroIdx td.hunc) = f₀.symm := by
  classical
  unfold towerBwd
  rw [WellFounded.fix_eq]
  simp

private lemma tower_eq_rec_succ {A : Type u} {F : A → Type v} {τ : Cardinal.{u}}
    {A_seq : τ.ord.ToType → Set A} (hunc : Cardinal.aleph0 < τ)
    (G : ∀ (γ α : τ.ord.ToType), Order.succ γ = α →
      (∀ b : A_seq α, F b.1) → (∀ b : A_seq α, F b.1))
    (G' : ∀ γ : τ.ord.ToType, (∀ b : A_seq (Order.succ γ), F b.1) →
      (∀ b : A_seq (Order.succ γ), F b.1))
    (hG : ∀ γ, G γ (Order.succ γ) rfl = G' γ)
    {γ β : τ.ord.ToType} (h : Order.succ γ = Order.succ β) :
    G γ (Order.succ β) h = G' β := by
  have hγβ : γ = β := ord_succ_eq_of_eq hunc h
  subst hγβ
  exact hG γ

/-- Successor equation for `towerFwd` at `Order.succ β`. -/
theorem towerFwd_succ {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1)))
    (β : τ.ord.ToType) :
    towerFwd td f₀ φ (Order.succ β) = fun z ↦
      (prodRestrictHomeomorph F (td.subset_succ β)).symm
        (towerFwd td f₀ φ β ((prodRestrictHomeomorph F (td.subset_succ β)) z).1,
          φ β ((prodRestrictHomeomorph F (td.subset_succ β)) z).1
            ((prodRestrictHomeomorph F (td.subset_succ β)) z).2) := by
  classical
  have hne0 : Order.succ β ≠ towerZeroIdx td.hunc := fun h ↦
    not_lt_of_ge (ord_zero_le td.hunc β) (h ▸ ord_succ_lt_of_uncountable td.hunc β)
  have hsucc : ∃ γ : τ.ord.ToType, Order.succ γ = Order.succ β := ⟨β, rfl⟩
  unfold towerFwd
  rw [WellFounded.fix_eq]
  dsimp only
  rw [dite_eq_right hne0, dite_eq_left hsucc]
  exact tower_eq_rec_succ (F := F) (A_seq := A_seq) td.hunc
    (fun γ α hβ ↦ hβ ▸ fun z ↦
      let s := prodRestrictHomeomorph F (td.subset_succ γ)
      s.symm (towerFwd td f₀ φ γ (s z).1, φ γ (s z).1 (s z).2))
    (fun γ z ↦
      let s := prodRestrictHomeomorph F (td.subset_succ γ)
      s.symm (towerFwd td f₀ φ γ (s z).1, φ γ (s z).1 (s z).2))
    (fun _ ↦ rfl) hsucc.choose_spec

/-- Successor equation for `towerBwd` at `Order.succ β`. -/
theorem towerBwd_succ {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1)))
    (β : τ.ord.ToType) :
    towerBwd td f₀ φ (Order.succ β) = fun w ↦
      let s := prodRestrictHomeomorph F (td.subset_succ β)
      let u' := towerBwd td f₀ φ β (s w).1
      s.symm (u', (φ β u').symm (s w).2) := by
  classical
  have hne0 : Order.succ β ≠ towerZeroIdx td.hunc := fun h ↦
    not_lt_of_ge (ord_zero_le td.hunc β) (h ▸ ord_succ_lt_of_uncountable td.hunc β)
  have hsucc : ∃ γ : τ.ord.ToType, Order.succ γ = Order.succ β := ⟨β, rfl⟩
  unfold towerBwd
  rw [WellFounded.fix_eq]
  dsimp only
  rw [dite_eq_right hne0, dite_eq_left hsucc]
  exact tower_eq_rec_succ (F := F) (A_seq := A_seq) td.hunc
    (fun γ α hβ ↦ hβ ▸ fun w ↦
      let s := prodRestrictHomeomorph F (td.subset_succ γ)
      let u' := towerBwd td f₀ φ γ (s w).1
      s.symm (u', (φ γ u').symm (s w).2))
    (fun γ w ↦
      let s := prodRestrictHomeomorph F (td.subset_succ γ)
      let u' := towerBwd td f₀ φ γ (s w).1
      s.symm (u', (φ γ u').symm (s w).2))
    (fun _ ↦ rfl) hsucc.choose_spec

/-- Limit equation for `towerFwd` at a limit ordinal `α`. -/
theorem towerFwd_lim {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1)))
    {α : τ.ord.ToType}
    (hlim : α ≠ towerZeroIdx td.hunc ∧ ∀ β : τ.ord.ToType, Order.succ β ≠ α)
    (z : ∀ b : A_seq α, F b.1) (b : A_seq α) :
    let hmem := td.mem_iUnion_of_lim hlim b.2
    towerFwd td f₀ φ α z b =
      towerFwd td f₀ φ hmem.choose.1 (Set.domRestrict₂ (td.hmono hmem.choose.2.le) z)
        ⟨b.1, hmem.choose_spec⟩ := by
  classical
  have hnot : ¬ ∃ β : τ.ord.ToType, Order.succ β = α := fun ⟨β, hβ⟩ ↦ hlim.2 β hβ
  have hfix : towerFwd td f₀ φ α z b = _ :=
    congrFun (congrFun (WellFounded.fix_eq wellFounded_lt _ α) z) b
  dsimp only at hfix
  rw [dite_eq_right hlim.1, dite_eq_right hnot] at hfix
  exact hfix

/-- Limit equation for `towerBwd` at a limit ordinal `α`. -/
theorem towerBwd_lim {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1)))
    {α : τ.ord.ToType}
    (hlim : α ≠ towerZeroIdx td.hunc ∧ ∀ β : τ.ord.ToType, Order.succ β ≠ α)
    (w : ∀ b : A_seq α, F b.1) (b : A_seq α) :
    let hmem := td.mem_iUnion_of_lim hlim b.2
    towerBwd td f₀ φ α w b =
      towerBwd td f₀ φ hmem.choose.1 (Set.domRestrict₂ (td.hmono hmem.choose.2.le) w)
        ⟨b.1, hmem.choose_spec⟩ := by
  classical
  have hnot : ¬ ∃ β : τ.ord.ToType, Order.succ β = α := fun ⟨β, hβ⟩ ↦ hlim.2 β hβ
  have hfix : towerBwd td f₀ φ α w b = _ :=
    congrFun (congrFun (WellFounded.fix_eq wellFounded_lt _ α) w) b
  dsimp only at hfix
  rw [dite_eq_right hlim.1, dite_eq_right hnot] at hfix
  exact hfix

/-- Projection compatibility `Set.domRestrict₂` of `towerFwd` across stages `γ ≤ α`. -/
theorem towerFwd_restrict {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    ∀ (α γ : τ.ord.ToType) (hγα : γ ≤ α) (z : ∀ b : A_seq α, F b.1),
      Set.domRestrict₂ (td.hmono hγα) (towerFwd td f₀ φ α z) =
        towerFwd td f₀ φ γ (Set.domRestrict₂ (td.hmono hγα) z) := by
  classical
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro γ hγα z
    rcases eq_or_lt_of_le hγα with rfl | hlt
    · rfl
    · by_cases h0 : α = towerZeroIdx td.hunc
      · exact False.elim (not_lt_of_ge (ord_zero_le td.hunc γ) (h0 ▸ hlt))
      · by_cases hsucc : ∃ β : τ.ord.ToType, Order.succ β = α
        · obtain ⟨β, rfl⟩ := hsucc
          have hγβ : γ ≤ β := Order.le_of_lt_succ hlt
          have hβlt : β < Order.succ β := ord_succ_lt_of_uncountable td.hunc β
          have hs_eq : Set.domRestrict₂ (td.hmono hγα) (towerFwd td f₀ φ (Order.succ β) z) =
              Set.domRestrict₂ (td.hmono hγβ)
                (Set.domRestrict₂ (td.subset_succ β) (towerFwd td f₀ φ (Order.succ β) z)) := rfl
          rw [hs_eq, towerFwd_succ td f₀ φ β]
          dsimp only
          rw [domRestrict₂_prodRestrictHomeomorph_symm]
          exact ih β hβlt γ hγβ (Set.domRestrict₂ (td.subset_succ β) z)
        · have hlim : α ≠ towerZeroIdx td.hunc ∧ ∀ β, Order.succ β ≠ α :=
            ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
          funext ⟨b, hbγ⟩
          have hmem := td.mem_iUnion_of_lim hlim (td.hmono hγα hbγ)
          have hLHS : Set.domRestrict₂ (td.hmono hγα) (towerFwd td f₀ φ α z) ⟨b, hbγ⟩ =
              towerFwd td f₀ φ hmem.choose.1
                (Set.domRestrict₂ (td.hmono hmem.choose.2.le) z) ⟨b, hmem.choose_spec⟩ :=
            towerFwd_lim td f₀ φ hlim z ⟨b, td.hmono hγα hbγ⟩
          rw [hLHS]
          rcases le_total hmem.choose.1 γ with hle | hle
          · exact (congr_fun (ih γ hlt hmem.choose.1 hle
              (Set.domRestrict₂ (td.hmono hγα) z)) ⟨b, hmem.choose_spec⟩).symm
          · exact congr_fun (ih hmem.choose.1 hmem.choose.2 γ hle
              (Set.domRestrict₂ (td.hmono hmem.choose.2.le) z)) ⟨b, hbγ⟩

/-- Projection compatibility `Set.domRestrict₂` of `towerBwd` across stages `γ ≤ α`. -/
theorem towerBwd_restrict {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    ∀ (α γ : τ.ord.ToType) (hγα : γ ≤ α) (w : ∀ b : A_seq α, F b.1),
      Set.domRestrict₂ (td.hmono hγα) (towerBwd td f₀ φ α w) =
        towerBwd td f₀ φ γ (Set.domRestrict₂ (td.hmono hγα) w) := by
  classical
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro γ hγα w
    rcases eq_or_lt_of_le hγα with rfl | hlt
    · rfl
    · by_cases h0 : α = towerZeroIdx td.hunc
      · exact False.elim (not_lt_of_ge (ord_zero_le td.hunc γ) (h0 ▸ hlt))
      · by_cases hsucc : ∃ β : τ.ord.ToType, Order.succ β = α
        · obtain ⟨β, rfl⟩ := hsucc
          have hγβ : γ ≤ β := Order.le_of_lt_succ hlt
          have hβlt : β < Order.succ β := ord_succ_lt_of_uncountable td.hunc β
          have hs_eq : Set.domRestrict₂ (td.hmono hγα) (towerBwd td f₀ φ (Order.succ β) w) =
              Set.domRestrict₂ (td.hmono hγβ)
                (Set.domRestrict₂ (td.subset_succ β) (towerBwd td f₀ φ (Order.succ β) w)) := rfl
          rw [hs_eq, towerBwd_succ td f₀ φ β]
          dsimp only
          rw [domRestrict₂_prodRestrictHomeomorph_symm]
          exact ih β hβlt γ hγβ (Set.domRestrict₂ (td.subset_succ β) w)
        · have hlim : α ≠ towerZeroIdx td.hunc ∧ ∀ β, Order.succ β ≠ α :=
            ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
          funext ⟨b, hbγ⟩
          have hmem := td.mem_iUnion_of_lim hlim (td.hmono hγα hbγ)
          have hLHS : Set.domRestrict₂ (td.hmono hγα) (towerBwd td f₀ φ α w) ⟨b, hbγ⟩ =
              towerBwd td f₀ φ hmem.choose.1
                (Set.domRestrict₂ (td.hmono hmem.choose.2.le) w) ⟨b, hmem.choose_spec⟩ :=
            towerBwd_lim td f₀ φ hlim w ⟨b, td.hmono hγα hbγ⟩
          rw [hLHS]
          rcases le_total hmem.choose.1 γ with hle | hle
          · exact (congr_fun (ih γ hlt hmem.choose.1 hle
              (Set.domRestrict₂ (td.hmono hγα) w)) ⟨b, hmem.choose_spec⟩).symm
          · exact congr_fun (ih hmem.choose.1 hmem.choose.2 γ hle
              (Set.domRestrict₂ (td.hmono hmem.choose.2.le) w)) ⟨b, hbγ⟩

/-- Left-inverse identity `towerBwd ∘ towerFwd = id` at every ordinal stage `α`. -/
theorem towerBwd_towerFwd {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    ∀ (α : τ.ord.ToType) (z : ∀ b : A_seq α, F b.1),
      towerBwd td f₀ φ α (towerFwd td f₀ φ α z) = z := by
  classical
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro z
    by_cases h0 : α = towerZeroIdx td.hunc
    · subst h0; rw [towerFwd_zero, towerBwd_zero]; exact f₀.symm_apply_apply z
    · by_cases hsucc : ∃ β : τ.ord.ToType, Order.succ β = α
      · obtain ⟨β, rfl⟩ := hsucc
        have hβlt := ord_succ_lt_of_uncountable td.hunc β
        let s := prodRestrictHomeomorph F (td.subset_succ β)
        rw [towerFwd_succ, towerBwd_succ]
        dsimp only
        rw [s.apply_symm_apply, ih β hβlt (s z).1, Homeomorph.symm_apply_apply]
        exact s.symm_apply_apply z
      · have hlim : α ≠ towerZeroIdx td.hunc ∧ ∀ β, Order.succ β ≠ α :=
          ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
        funext b
        rw [towerBwd_lim td f₀ φ hlim]
        have hmem := td.mem_iUnion_of_lim hlim b.2
        rw [towerFwd_restrict td f₀ φ α hmem.choose.1 hmem.choose.2.le z]
        exact congr_fun (ih hmem.choose.1 hmem.choose.2 _) ⟨b.1, hmem.choose_spec⟩

/-- Right-inverse identity `towerFwd ∘ towerBwd = id` at every ordinal stage `α`. -/
theorem towerFwd_towerBwd {A : Type u} {F : A → Type v} [∀ a, TopologicalSpace (F a)]
    {τ : Cardinal.{u}} {A_seq : τ.ord.ToType → Set A} (td : IsContinuousCoordCover F τ A_seq)
    (f₀ : (∀ b : A_seq (towerZeroIdx td.hunc), F b.1) ≃ₜ
      (∀ b : A_seq (towerZeroIdx td.hunc), F b.1))
    (φ : ∀ α : τ.ord.ToType,
      C(∀ b : A_seq α, F b.1,
        (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1) ≃ₜ
          (∀ d : ↥(A_seq (Order.succ α) \ A_seq α), F d.1))) :
    ∀ (α : τ.ord.ToType) (w : ∀ b : A_seq α, F b.1),
      towerFwd td f₀ φ α (towerBwd td f₀ φ α w) = w := by
  classical
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro w
    by_cases h0 : α = towerZeroIdx td.hunc
    · subst h0; rw [towerBwd_zero, towerFwd_zero]; exact f₀.apply_symm_apply w
    · by_cases hsucc : ∃ β : τ.ord.ToType, Order.succ β = α
      · obtain ⟨β, rfl⟩ := hsucc
        have hβlt := ord_succ_lt_of_uncountable td.hunc β
        let s := prodRestrictHomeomorph F (td.subset_succ β)
        rw [towerBwd_succ, towerFwd_succ]
        dsimp only
        rw [s.apply_symm_apply, Homeomorph.apply_symm_apply, ih β hβlt (s w).1]
        exact s.symm_apply_apply w
      · have hlim : α ≠ towerZeroIdx td.hunc ∧ ∀ β, Order.succ β ≠ α :=
          ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
        funext b
        rw [towerFwd_lim td f₀ φ hlim]
        have hmem := td.mem_iUnion_of_lim hlim b.2
        rw [towerBwd_restrict td f₀ φ α hmem.choose.1 hmem.choose.2.le w]
        exact congr_fun (ih hmem.choose.1 hmem.choose.2 _) ⟨b.1, hmem.choose_spec⟩

end TowerRecursion

end Papers.arxiv_2109_07214
