/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.ContinuousMap.MibuFactorization
import Mathlib.Topology.ContinuousMap.Basic

/-!
# $f$-Admissible Coordinate Sets and Countable Factorization (Proposition 2.1)

For a homeomorphism $f : P \simeqₜ K$ between subsets of a product $\prod_{a \in A} F_a$, a
coordinate set $B \subseteq A$ is *$f$-admissible* (`IsHomeoAdmissible`) when $f$ descends to a
homeomorphism $f_B : \pi_B(P) \simeqₜ \pi_B(K)$. We establish uniqueness of $f_B$, the
fiber-agreement characterization, closure under arbitrary unions, restriction compatibility, and
Proposition 2.1 (every countable coordinate set $C \subseteq A$ enlarges to a countable
$f$-admissible set $B$).

## Main declarations

- `Papers.arxiv_2109_07214.IsHomeoAdmissible`, `Papers.arxiv_2109_07214.isHomeoAdmissible_def`,
  `Papers.arxiv_2109_07214.isHomeoAdmissible_iff`
- `Papers.arxiv_2109_07214.IsHomeoAdmissible.unique`,
  `Papers.arxiv_2109_07214.isHomeoAdmissible_refl`,
  `Papers.arxiv_2109_07214.IsHomeoAdmissible.symm`,
  `Papers.arxiv_2109_07214.IsHomeoAdmissible.trans`
- `Papers.arxiv_2109_07214.isHomeoAdmissible_iff_fiber_eq`,
  `Papers.arxiv_2109_07214.isHomeoAdmissible_iUnion`,
  `Papers.arxiv_2109_07214.isHomeoAdmissible_sUnion`,
  `Papers.arxiv_2109_07214.IsHomeoAdmissible.comm_restrict₂`
- `Papers.arxiv_2109_07214.exists_countable_isHomeoAdmissible`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 2
  (Proposition 2.1 ``, lines 195–215).

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2109_07214

/-- For a homeomorphism $f : P \simeqₜ K$ between subsets of a product $\prod_{a \in A} F_a$,
a subset $B \subseteq A$ is *$f$-admissible* if there exists a homeomorphism
$f_B : \pi_B(P) \simeqₜ \pi_B(K)$ satisfying $\pi_B \circ f = f_B \circ \pi_B$. -/
def IsHomeoAdmissible {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    {P K : Set (∀ a, F a)} (f : P ≃ₜ K) (B : Set A) : Prop :=
  ∃ fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K),
    ∀ x : P, (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B, F b) =
      B.domRestrict (f x).1

/-- Definitional equality unfolding `IsHomeoAdmissible`. -/
theorem isHomeoAdmissible_def {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    {P K : Set (∀ a, F a)} (f : P ≃ₜ K) (B : Set A) :
    IsHomeoAdmissible f B =
      ∃ fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K),
        ∀ x : P, (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B, F b) =
          B.domRestrict (f x).1 :=
  rfl

/-- Elementwise characterization of `IsHomeoAdmissible`. -/
@[simp, grind =]
theorem isHomeoAdmissible_iff {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    {P K : Set (∀ a, F a)} (f : P ≃ₜ K) (B : Set A) :
    IsHomeoAdmissible f B ↔
      ∃ fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K),
        ∀ x : P, (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B, F b) =
          B.domRestrict (f x).1 :=
  Iff.rfl

/-- Uniqueness of the induced homeomorphism $f_B : \pi_B(P) \simeqₜ \pi_B(K)$ witnessing
`IsHomeoAdmissible`. -/
theorem IsHomeoAdmissible.unique {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    {P K : Set (∀ a, F a)} {f : P ≃ₜ K} {B : Set A}
    {fB₁ fB₂ : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K)}
    (h₁ : ∀ x : P, (fB₁ ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B, F b) =
      B.domRestrict (f x).1)
    (h₂ : ∀ x : P, (fB₂ ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B, F b) =
      B.domRestrict (f x).1) :
    fB₁ = fB₂ := by
  ext z b
  obtain ⟨x, hxP, hzx⟩ := z.2
  have hz : z = ⟨B.domRestrict x, ⟨x, hxP, rfl⟩⟩ := Subtype.ext hzx.symm
  rw [hz]
  exact congr_fun ((h₁ ⟨x, hxP⟩).trans (h₂ ⟨x, hxP⟩).symm) b

/-- Every coordinate set is admissible for the identity homeomorphism `Homeomorph.refl P`. -/
theorem isHomeoAdmissible_refl {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    (P : Set (∀ a, F a)) (B : Set A) : IsHomeoAdmissible (Homeomorph.refl P) B :=
  ⟨Homeomorph.refl _, fun _ ↦ rfl⟩

/-- Symmetry of $f$-admissibility under inversion of the homeomorphism $f$. -/
theorem IsHomeoAdmissible.symm {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    {P K : Set (∀ a, F a)} {f : P ≃ₜ K} {B : Set A} (hB : IsHomeoAdmissible f B) :
    IsHomeoAdmissible f.symm B := by
  obtain ⟨fB, hfB⟩ := hB
  refine ⟨fB.symm, fun y ↦ ?_⟩
  have hEq : fB ⟨B.domRestrict (f.symm y).1, ⟨(f.symm y).1, (f.symm y).2, rfl⟩⟩ =
      ⟨B.domRestrict y.1, ⟨y.1, y.2, rfl⟩⟩ := by
    apply Subtype.ext
    rw [hfB (f.symm y), f.apply_symm_apply]
  have hSymm := congrArg fB.symm hEq
  rw [fB.symm_apply_apply] at hSymm
  exact congrArg Subtype.val hSymm.symm

/-- Transitivity of admissibility under composition of homeomorphisms. -/
theorem IsHomeoAdmissible.trans {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    {P K L : Set (∀ a, F a)} {f : P ≃ₜ K} {g : K ≃ₜ L} {B : Set A}
    (hf : IsHomeoAdmissible f B) (hg : IsHomeoAdmissible g B) :
    IsHomeoAdmissible (f.trans g) B := by
  obtain ⟨fB, hfB⟩ := hf
  obtain ⟨gB, hgB⟩ := hg
  refine ⟨fB.trans gB, fun x ↦ ?_⟩
  have h1 : fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ =
      ⟨B.domRestrict (f x).1, ⟨(f x).1, (f x).2, rfl⟩⟩ := Subtype.ext (hfB x)
  change (gB (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩) : ∀ b : B, F b) =
    B.domRestrict (g (f x)).1
  rw [h1, hgB (f x)]

private lemma exists_factor_of_compact_t2 {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {π : X → Y} (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (φ : C(X, Z))
    (hfib : ∀ x₁ x₂ : X, π x₁ = π x₂ → φ x₁ = φ x₂) :
    ∃ ψ : C(Y, Z), ∀ x : X, ψ (π x) = φ x := by
  have hquot : Topology.IsQuotientMap π :=
    Topology.IsQuotientMap.of_surjective_continuous hπ_surj hπ_cont
  let ψfun : Y → Z := fun y ↦ φ (Function.surjInv hπ_surj y)
  have hcomp : ψfun ∘ π = φ := by
    ext x
    exact hfib _ _ (Function.surjInv_eq hπ_surj (π x))
  have hcont : Continuous ψfun := by
    rw [hquot.continuous_iff, hcomp]
    exact φ.continuous
  exact ⟨⟨ψfun, hcont⟩, fun x ↦ congrArg (fun g : X → Z ↦ g x) hcomp⟩

/-- Fiber-agreement characterization of $f$-admissibility for closed subsets $P, K$ in a product of
compact Hausdorff spaces. -/
theorem isHomeoAdmissible_iff_fiber_eq {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {P K : Set (∀ a : A, F a)} (hP : IsClosed P) (hK : IsClosed K)
    {f : P ≃ₜ K} {B : Set A} :
    IsHomeoAdmissible f B ↔
      (∀ x y : P, B.domRestrict x.1 = B.domRestrict y.1 →
        B.domRestrict (f x).1 = B.domRestrict (f y).1) ∧
      (∀ x y : K, B.domRestrict x.1 = B.domRestrict y.1 →
        B.domRestrict (f.symm x).1 = B.domRestrict (f.symm y).1) := by
  constructor
  · rintro ⟨fB, hfB⟩
    refine ⟨fun x y hxy ↦ ?_, fun u v huv ↦ ?_⟩
    · rw [← hfB x, ← hfB y]
      exact congrArg (fun p ↦ (fB p : ∀ b : B, F b)) (Subtype.ext hxy)
    · have hu : fB ⟨B.domRestrict (f.symm u).1, ⟨(f.symm u).1, (f.symm u).2, rfl⟩⟩ =
          ⟨B.domRestrict u.1, ⟨u.1, u.2, rfl⟩⟩ := by
        apply Subtype.ext
        rw [hfB (f.symm u), f.apply_symm_apply]
      have hv : fB ⟨B.domRestrict (f.symm v).1, ⟨(f.symm v).1, (f.symm v).2, rfl⟩⟩ =
          ⟨B.domRestrict v.1, ⟨v.1, v.2, rfl⟩⟩ := by
        apply Subtype.ext
        rw [hfB (f.symm v), f.apply_symm_apply]
      have hfB_eq : fB ⟨B.domRestrict (f.symm u).1, ⟨(f.symm u).1, (f.symm u).2, rfl⟩⟩ =
          fB ⟨B.domRestrict (f.symm v).1, ⟨(f.symm v).1, (f.symm v).2, rfl⟩⟩ := by
        rw [hu, hv]
        exact Subtype.ext huv
      exact congrArg Subtype.val (fB.injective hfB_eq)
  · rintro ⟨hf, hg⟩
    let πP : P → (B.domRestrict '' P) := fun x ↦ ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩
    let πK : K → (B.domRestrict '' K) := fun y ↦ ⟨B.domRestrict y.1, ⟨y.1, y.2, rfl⟩⟩
    have hπP_cont : Continuous πP :=
      Continuous.subtype_mk ((Pi.continuous_domRestrict B).comp continuous_subtype_val) _
    have hπK_cont : Continuous πK :=
      Continuous.subtype_mk ((Pi.continuous_domRestrict B).comp continuous_subtype_val) _
    have hπP_surj : Function.Surjective πP := by
      rintro ⟨z, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hπK_surj : Function.Surjective πK := by
      rintro ⟨z, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
    have : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    obtain ⟨φ, hφ⟩ := exists_factor_of_compact_t2 hπP_cont hπP_surj
      ⟨fun x ↦ πK (f x), hπK_cont.comp f.continuous⟩
      fun x₁ x₂ h ↦ Subtype.ext (hf x₁ x₂ (congrArg Subtype.val h))
    obtain ⟨ψ, hψ⟩ := exists_factor_of_compact_t2 hπK_cont hπK_surj
      ⟨fun y ↦ πP (f.symm y), hπP_cont.comp f.symm.continuous⟩
      fun y₁ y₂ h ↦ Subtype.ext (hg y₁ y₂ (congrArg Subtype.val h))
    refine ⟨⟨⟨φ, ψ, fun u ↦ ?_, fun v ↦ ?_⟩, φ.continuous, ψ.continuous⟩, fun x ↦ ?_⟩
    · obtain ⟨x, hx, hux⟩ := u.2
      have hu : u = πP ⟨x, hx⟩ := Subtype.ext hux.symm
      rw [hu, hφ ⟨x, hx⟩]
      dsimp only [ContinuousMap.coe_mk]
      rw [hψ (f ⟨x, hx⟩)]
      dsimp only [ContinuousMap.coe_mk]
      rw [f.symm_apply_apply]
    · obtain ⟨y, hy, hvy⟩ := v.2
      have hv : v = πK ⟨y, hy⟩ := Subtype.ext hvy.symm
      rw [hv, hψ ⟨y, hy⟩]
      dsimp only [ContinuousMap.coe_mk]
      rw [hφ (f.symm ⟨y, hy⟩)]
      dsimp only [ContinuousMap.coe_mk]
      rw [f.apply_symm_apply]
    · exact congrArg Subtype.val (hφ x)

/-- Arbitrary indexed unions of $f$-admissible coordinate sets are $f$-admissible. -/
theorem isHomeoAdmissible_iUnion {ι : Type*} {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {P K : Set (∀ a : A, F a)} (hP : IsClosed P) (hK : IsClosed K) {f : P ≃ₜ K}
    {B : ι → Set A} (hB : ∀ i, IsHomeoAdmissible f (B i)) :
    IsHomeoAdmissible f (⋃ i, B i) := by
  rw [isHomeoAdmissible_iff_fiber_eq hP hK]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · ext ⟨b, hb⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
    have hBi : (B i).domRestrict x.1 = (B i).domRestrict y.1 := by
      ext ⟨a, ha⟩
      exact congr_fun hxy ⟨a, Set.mem_iUnion.mpr ⟨i, ha⟩⟩
    have hEq := ((isHomeoAdmissible_iff_fiber_eq hP hK).mp (hB i)).1 x y hBi
    exact congr_fun hEq ⟨b, hi⟩
  · ext ⟨b, hb⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
    have hBi : (B i).domRestrict x.1 = (B i).domRestrict y.1 := by
      ext ⟨a, ha⟩
      exact congr_fun hxy ⟨a, Set.mem_iUnion.mpr ⟨i, ha⟩⟩
    have hEq := ((isHomeoAdmissible_iff_fiber_eq hP hK).mp (hB i)).2 x y hBi
    exact congr_fun hEq ⟨b, hi⟩

/-- Arbitrary unions of families of $f$-admissible coordinate sets are $f$-admissible. -/
theorem isHomeoAdmissible_sUnion {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {P K : Set (∀ a : A, F a)} (hP : IsClosed P) (hK : IsClosed K) {f : P ≃ₜ K}
    {𝔖 : Set (Set A)} (h𝔖 : ∀ B ∈ 𝔖, IsHomeoAdmissible f B) :
    IsHomeoAdmissible f (⋃₀ 𝔖) := by
  rw [Set.sUnion_eq_iUnion]
  exact isHomeoAdmissible_iUnion hP hK fun B ↦ h𝔖 B.1 B.2

/-- Compatibility of the induced homeomorphisms $f_{B_1}, f_{B_2}$ with the intermediate projection
$\pi_{B_1}^{B_2}$ whenever $B_1 \subseteq B_2$ are $f$-admissible. -/
theorem IsHomeoAdmissible.comm_restrict₂ {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] {P K : Set (∀ a, F a)} {f : P ≃ₜ K}
    {B₁ B₂ : Set A} (hsub : B₁ ⊆ B₂)
    {fB₁ : (B₁.domRestrict '' P) ≃ₜ (B₁.domRestrict '' K)}
    {fB₂ : (B₂.domRestrict '' P) ≃ₜ (B₂.domRestrict '' K)}
    (hf₁ : ∀ x : P, (fB₁ ⟨B₁.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B₁, F b) =
      B₁.domRestrict (f x).1)
    (hf₂ : ∀ x : P, (fB₂ ⟨B₂.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B₂, F b) =
      B₂.domRestrict (f x).1)
    (z : B₂.domRestrict '' P) :
    Set.domRestrict₂ hsub (fB₂ z : ∀ b : B₂, F b) =
      (fB₁ ⟨Set.domRestrict₂ hsub z.1, by
        obtain ⟨x, hx, hzx⟩ := z.2
        exact ⟨x, hx, by rw [← hzx]; rfl⟩⟩ : ∀ b : B₁, F b) := by
  obtain ⟨x, hx, hzx⟩ := z.2
  have hz : z = ⟨B₂.domRestrict x, ⟨x, hx, rfl⟩⟩ := Subtype.ext hzx.symm
  rw [hz, hf₂ ⟨x, hx⟩]
  have harg : (⟨Set.domRestrict₂ hsub (⟨B₂.domRestrict x, ⟨x, hx, rfl⟩⟩ : B₂.domRestrict '' P).1,
      by obtain ⟨x', hx', hzx'⟩ :=
          (⟨B₂.domRestrict x, ⟨x, hx, rfl⟩⟩ : B₂.domRestrict '' P).2
         exact ⟨x', hx', by rw [← hzx']; rfl⟩⟩ : B₁.domRestrict '' P) =
      ⟨B₁.domRestrict x, ⟨x, hx, rfl⟩⟩ := Subtype.ext rfl
  rw [harg]
  exact (hf₁ ⟨x, hx⟩).symm

/-- **Proposition 2.1 (Countable $f$-admissible enlargement)**: for any homeomorphism
$f : P \simeqₜ K$ between closed subsets of a product of compact metric spaces and any countable
coordinate set $C \subseteq A$, there exists a countable $f$-admissible set $B \subseteq A$
containing $C$. -/
theorem exists_countable_isHomeoAdmissible {A : Type*} {F : A → Type*}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)]
    {P K : Set (∀ a : A, F a)} (hP : IsClosed P) (hK : IsClosed K)
    (f : P ≃ₜ K) {C : Set A} (hC : C.Countable) :
    ∃ B : Set A, B.Countable ∧ C ⊆ B ∧ IsHomeoAdmissible f B := by
  classical
  let step : {S : Set A // S.Countable} → {S : Set A // S.Countable} := fun ⟨S, hS⟩ ↦
    let h1 := TopologicalSpace.exists_countable_factor_pi_countable hP hS
      ⟨fun x ↦ S.domRestrict (f x).1,
        (Pi.continuous_domRestrict S).comp (continuous_subtype_val.comp f.continuous)⟩
    let h2 := TopologicalSpace.exists_countable_factor_pi_countable hK hS
      ⟨fun y ↦ S.domRestrict (f.symm y).1,
        (Pi.continuous_domRestrict S).comp (continuous_subtype_val.comp f.symm.continuous)⟩
    ⟨h1.choose ∪ h2.choose, h1.choose_spec.1.union h2.choose_spec.1⟩
  have hstep_fibP : ∀ (S : {S : Set A // S.Countable}) (x y : P),
      (step S).1.domRestrict x.1 = (step S).1.domRestrict y.1 →
      S.1.domRestrict (f x).1 = S.1.domRestrict (f y).1 := by
    rintro ⟨S, hS⟩ x y hxy
    let φ1 : C(P, ∀ s : S, F s) :=
      ⟨fun x ↦ S.domRestrict (f x).1,
        (Pi.continuous_domRestrict S).comp (continuous_subtype_val.comp f.continuous)⟩
    let h1 := TopologicalSpace.exists_countable_factor_pi_countable hP hS φ1
    obtain ⟨ψ1, hψ1⟩ := h1.choose_spec.2.2
    have hB1 : h1.choose.domRestrict x.1 = h1.choose.domRestrict y.1 := by
      ext ⟨a, ha⟩; exact congr_fun hxy ⟨a, Set.mem_union_left _ ha⟩
    change φ1 x = φ1 y; rw [hψ1 x, hψ1 y]; exact congrArg ψ1 (Subtype.ext hB1)
  have hstep_fibK : ∀ (S : {S : Set A // S.Countable}) (x y : K),
      (step S).1.domRestrict x.1 = (step S).1.domRestrict y.1 →
      S.1.domRestrict (f.symm x).1 = S.1.domRestrict (f.symm y).1 := by
    rintro ⟨S, hS⟩ x y hxy
    let φ2 : C(K, ∀ s : S, F s) :=
      ⟨fun y ↦ S.domRestrict (f.symm y).1,
        (Pi.continuous_domRestrict S).comp (continuous_subtype_val.comp f.symm.continuous)⟩
    let h2 := TopologicalSpace.exists_countable_factor_pi_countable hK hS φ2
    obtain ⟨ψ2, hψ2⟩ := h2.choose_spec.2.2
    have hB2 : h2.choose.domRestrict x.1 = h2.choose.domRestrict y.1 := by
      ext ⟨a, ha⟩; exact congr_fun hxy ⟨a, Set.mem_union_right _ ha⟩
    change φ2 x = φ2 y; rw [hψ2 x, hψ2 y]; exact congrArg ψ2 (Subtype.ext hB2)
  let seq : ℕ → {S : Set A // S.Countable} := fun n ↦ step^[n] ⟨C, hC⟩
  let B : Set A := ⋃ n : ℕ, (seq n).1
  refine ⟨B, Set.countable_iUnion fun n ↦ (seq n).2, Set.subset_iUnion_of_subset 0 Subset.rfl, ?_⟩
  rw [isHomeoAdmissible_iff_fiber_eq hP hK]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · ext ⟨b, hb⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    have hnext : (step (seq n)).1.domRestrict x.1 = (step (seq n)).1.domRestrict y.1 := by
      have hseq_eq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ⟨C, hC⟩
      ext ⟨a, ha⟩
      exact congr_fun hxy ⟨a, Set.mem_iUnion.mpr ⟨n + 1, hseq_eq ▸ ha⟩⟩
    exact congr_fun (hstep_fibP (seq n) x y hnext) ⟨b, hn⟩
  · ext ⟨b, hb⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    have hnext : (step (seq n)).1.domRestrict x.1 = (step (seq n)).1.domRestrict y.1 := by
      have hseq_eq : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n ⟨C, hC⟩
      ext ⟨a, ha⟩
      exact congr_fun hxy ⟨a, Set.mem_iUnion.mpr ⟨n + 1, hseq_eq ▸ ha⟩⟩
    exact congr_fun (hstep_fibK (seq n) x y hnext) ⟨b, hn⟩

end Papers.arxiv_2109_07214
