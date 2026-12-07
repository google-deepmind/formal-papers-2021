/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Dimension.MichaelSelection
public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Papers.arxiv_2109_07214.HomeomorphProductSpace
import Papers.arxiv_2109_07214.HomeomorphTowerBundle
import Papers.arxiv_2109_07214.HomeomorphTowerRec

/-!
# Homeomorphism Groups as Zero-Dimensional Absolute Extensors (Theorem 3.4 & Corollary 3.5)

For any product $X = \prod_{a \in A} F_a$ of compact metric spaces, we prove Theorem 3.4 of
`arXiv:2109.07214`: $\mathcal{H}(X) = (X \simeqₜ X)$ is an absolute extensor for zero-dimensional
compact Hausdorff spaces (`isAbsoluteExtensorForCompactZeroDim_homeomorph_pi`). We deduce
Corollary 3.5 (`exists_homeomorph_extend_of_prod_factor` and its `Bool`/`cantorSet`
specializations) and verify joint non-vacuity on $\mathbb{N} \to \mathrm{Bool}$.

## Main declarations

- `Papers.arxiv_2109_07214.isAbsoluteExtensorForCompactZeroDim_homeomorph_pi` (Theorem 3.4)
- `Papers.arxiv_2109_07214.exists_homeomorph_extend_of_prod_factor` (Corollary 3.5)
- `Papers.arxiv_2109_07214.exists_homeomorph_extend_of_prod_factor_bool`
- `Papers.arxiv_2109_07214.exists_homeomorph_extend_of_prod_factor_cantorSet`
- `Papers.arxiv_2109_07214.exists_nontrivial_homeomorph_extend_of_prod_factor_bool`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 3
  (Theorem 3.4 and Corollary 3.5, lines 327–383).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Ordinal Topology

namespace Papers.arxiv_2109_07214

universe u v w

private lemma isAbsoluteExtensorForCompactZeroDim_of_subsingleton_nonempty {Y : Type v}
    [TopologicalSpace Y] [Subsingleton Y] [Nonempty Y] :
    IsAbsoluteExtensorForCompactZeroDim.{v, w} Y := by
  rw [isAbsoluteExtensorForCompactZeroDim_iff]
  intro Z _ _ _ _ _ _ _
  exact ⟨ContinuousMap.const Z (Classical.arbitrary Y), ContinuousMap.ext fun _ ↦
    Subsingleton.elim _ _⟩

/-- **Theorem 3.4**: For any product $X = \prod_{a \in A} F_a$ of compact metric spaces, the
autohomeomorphism group $\mathcal{H}(X) = (X \simeqₜ X)$ (equipped with Arens's bilateral
compact-open topology, which coincides with the compact-open topology) is an absolute extensor for
zero-dimensional compact Hausdorff spaces. -/
theorem isAbsoluteExtensorForCompactZeroDim_homeomorph_pi {A : Type u} {F : A → Type v}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] :
    IsAbsoluteExtensorForCompactZeroDim.{max u v, w} ((∀ a, F a) ≃ₜ (∀ a, F a)) := by
  rcases isEmpty_or_nonempty (∀ a, F a) with hEmpty | hne
  · have : Subsingleton ((∀ a, F a) ≃ₜ (∀ a, F a)) :=
      ⟨fun h₁ h₂ ↦ by ext x; exact False.elim (hEmpty.false x)⟩
    exact isAbsoluteExtensorForCompactZeroDim_of_subsingleton_nonempty
  · have _ : ∀ a, Nonempty (F a) := fun a ↦ ⟨(Classical.arbitrary (∀ a, F a)) a⟩
    by_cases hcnt : #A ≤ Cardinal.aleph0
    · have _ : Countable A := Cardinal.mk_le_aleph0_iff.mp hcnt
      exact isAbsoluteExtensorForCompactZeroDim_homeomorph_pi_countable
    · rw [isAbsoluteExtensorForCompactZeroDim_iff]
      intro Z _ _ _ _ P hP g
      have hunc : Cardinal.aleph0 < #A := lt_of_not_ge hcnt
      have _ : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
      have hKLind : IsLindelof (Set.range g) := (isCompact_range g.continuous).isLindelof
      obtain ⟨A_seq, hcov, hmono, hzero, hsucc, hlim, hadm⟩ :=
        exists_transfinite_family_homeomorph_of_isLindelof_uncountable hKLind hunc
      let Hξ : Set ((∀ a : A, F a) ≃ₜ (∀ a : A, F a)) :=
        {f | ∀ α, ∃ fα : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1),
          ∀ x : ∀ a : A, F a, (A_seq α).domRestrict (f x) = fα ((A_seq α).domRestrict x)}
      have hg_mem : ∀ p : P, g p ∈ Hξ := fun p α ↦ hadm α (g p) ⟨p, rfl⟩
      let g' : C(P, ↥Hξ) := ⟨fun p ↦ ⟨g p, hg_mem p⟩, g.continuous.subtype_mk _⟩
      have hAE := isAbsoluteExtensorForCompactZeroDim_Hxi
        (F := F) hunc A_seq hcov hmono hzero hsucc hlim
      obtain ⟨G', hG'⟩ := (isAbsoluteExtensorForCompactZeroDim_iff _).mp hAE Z P hP g'
      refine ⟨⟨fun z ↦ (G' z).1, continuous_subtype_val.comp G'.continuous⟩,
        ContinuousMap.ext fun p ↦ ?_⟩
      simpa [ContinuousMap.restrict_apply, g'] using congrArg Subtype.val (DFunLike.congr_fun hG' p)

/-- **Corollary 3.5 (General zero-dimensional compact metric fiber form)**: if $P, K \subseteq
(A \to Z)$ depend only on coordinates in $B \subseteq A$ with $P$ closed (so $K \simeqₜ P$ is
automatically compact and closed), a homeomorphism $f : P \simeqₜ K$ covers
$f_B : \pi_B(P) \simeqₜ \pi_B(K)$, and $f_B$ extends to an autohomeomorphism $\widetilde{f}_B$
of $B \to Z$, then $f$ extends to an autohomeomorphism $\widetilde{f}$ of $A \to Z$ covering
$\widetilde{f}_B$. -/
theorem exists_homeomorph_extend_of_prod_factor {A : Type u} {Z : Type v}
    [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
    {P K : Set (A → Z)} (hP : IsClosed P) (f : P ≃ₜ K)
    {B : Set A} (hPB : B.domRestrict ⁻¹' (B.domRestrict '' P) = P)
    (hKB : B.domRestrict ⁻¹' (B.domRestrict '' K) = K)
    {fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K)}
    (hfB_comm : ∀ x : P, (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ _ : B, Z) =
      B.domRestrict (f x).1)
    (fB_ext : (∀ _ : B, Z) ≃ₜ (∀ _ : B, Z))
    (hfB_ext : ∀ y : B.domRestrict '' P, fB_ext y.1 = (fB y).1) :
    ∃ f_ext : (A → Z) ≃ₜ (A → Z),
      (∀ p : P, f_ext p.1 = (f p).1) ∧
      (∀ x : A → Z, B.domRestrict (f_ext x) = fB_ext (B.domRestrict x)) := by
  classical
  rcases isEmpty_or_nonempty Z with hEmpZ | hneZ
  · rcases isEmpty_or_nonempty A with hEmpA | hneA
    · refine ⟨Homeomorph.refl _, fun p ↦ ?_, fun x ↦ ?_⟩
      · ext a; exact False.elim (hEmpA.false a)
      · ext b; exact False.elim (hEmpA.false b.1)
    · obtain ⟨a₀⟩ := hneA
      have hEmpAZ : IsEmpty (A → Z) := ⟨fun x ↦ hEmpZ.false (x a₀)⟩
      exact ⟨Homeomorph.refl _, fun p ↦ False.elim (hEmpAZ.false p.1),
        fun x ↦ False.elim (hEmpAZ.false x)⟩
  · have _ : ∀ a : A, Nonempty Z := fun _ ↦ hneZ
    let s : (A → Z) ≃ₜ (∀ b : B, Z) × (∀ d : ↥(Bᶜ : Set A), Z) :=
      prodSplitHomeomorph (fun _ : A ↦ Z) B
    let PB : Set (∀ b : B, Z) := B.domRestrict '' P
    let KB : Set (∀ b : B, Z) := B.domRestrict '' K
    have hPB_closed : IsClosed PB := (hP.isCompact.image (Pi.continuous_domRestrict B)).isClosed
    have hmemP (u : PB) (y : ∀ d : ↥(Bᶜ : Set A), Z) : s.symm (u.1, y) ∈ P := by
      rw [← hPB]
      refine ⟨(u.2.choose : A → Z), u.2.choose_spec.1, ?_⟩
      refine u.2.choose_spec.2.trans (Eq.symm ?_)
      ext ⟨b, hb⟩
      exact prodSplitHomeomorph_symm_apply_mem (fun _ : A ↦ Z) B (u.1, y) hb
    have hmemK (v : KB) (y : ∀ d : ↥(Bᶜ : Set A), Z) : s.symm (v.1, y) ∈ K := by
      rw [← hKB]
      refine ⟨(v.2.choose : A → Z), v.2.choose_spec.1, ?_⟩
      refine v.2.choose_spec.2.trans (Eq.symm ?_)
      ext ⟨b, hb⟩
      exact prodSplitHomeomorph_symm_apply_mem (fun _ : A ↦ Z) B (v.1, y) hb
    have hfB_symm (x : K) :
        (fB.symm ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ b : B, Z) =
          B.domRestrict (f.symm x).1 := by
      have hsub : fB.symm ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ =
          ⟨B.domRestrict (f.symm x).1, ⟨(f.symm x).1, (f.symm x).2, rfl⟩⟩ := by
        apply fB.injective
        rw [fB.apply_symm_apply]
        apply Subtype.ext
        rw [hfB_comm (f.symm x), f.apply_symm_apply]
      exact congrArg Subtype.val hsub
    let fiberHomeo (u : PB) :
        (∀ d : ↥(Bᶜ : Set A), Z) ≃ₜ (∀ d : ↥(Bᶜ : Set A), Z) :=
      { toFun := fun y ↦ (Bᶜ).domRestrict (f ⟨s.symm (u.1, y), hmemP u y⟩).1
        invFun := fun y' ↦ (Bᶜ).domRestrict (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1
        left_inv := fun y ↦ by
          have hB_eq : B.domRestrict (f ⟨s.symm (u.1, y), hmemP u y⟩).1 = (fB u).1 := by
            rw [← hfB_comm ⟨s.symm (u.1, y), hmemP u y⟩]
            have harg : (⟨B.domRestrict (s.symm (u.1, y)),
                ⟨s.symm (u.1, y), hmemP u y, rfl⟩⟩ : PB) = u := by
              apply Subtype.ext
              ext ⟨b, hb⟩
              exact prodSplitHomeomorph_symm_apply_mem (fun _ : A ↦ Z) B (u.1, y) hb
            rw [harg]
          have hs_eq : s.symm ((fB u).1,
              (Bᶜ).domRestrict (f ⟨s.symm (u.1, y), hmemP u y⟩).1) =
              (f ⟨s.symm (u.1, y), hmemP u y⟩).1 := by
            have hs_full : s.symm (B.domRestrict (f ⟨s.symm (u.1, y), hmemP u y⟩).1,
                (Bᶜ).domRestrict (f ⟨s.symm (u.1, y), hmemP u y⟩).1) =
                (f ⟨s.symm (u.1, y), hmemP u y⟩).1 :=
              s.symm_apply_apply _
            rw [← hB_eq]
            exact hs_full
          have hsub_eq : (⟨s.symm ((fB u).1,
                (Bᶜ).domRestrict (f ⟨s.symm (u.1, y), hmemP u y⟩).1),
              hmemK (fB u) _⟩ : K) = f ⟨s.symm (u.1, y), hmemP u y⟩ := Subtype.ext hs_eq
          change (Bᶜ).domRestrict (f.symm ⟨s.symm ((fB u).1,
            (Bᶜ).domRestrict (f ⟨s.symm (u.1, y), hmemP u y⟩).1), hmemK (fB u) _⟩).1 = y
          rw [hsub_eq, f.symm_apply_apply]
          ext ⟨d, hd⟩
          exact prodSplitHomeomorph_symm_apply_notMem (fun _ : A ↦ Z) B (u.1, y) hd
        right_inv := fun y' ↦ by
          have hmem_s : B.domRestrict (s.symm ((fB u).1, y')) ∈ KB := by
            have heq : B.domRestrict (s.symm ((fB u).1, y')) = (fB u).1 := by
              ext ⟨b, hb⟩
              exact prodSplitHomeomorph_symm_apply_mem (fun _ : A ↦ Z) B ((fB u).1, y') hb
            rw [heq]
            exact (fB u).2
          have hB_eq : B.domRestrict (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1 =
              u.1 := by
            rw [← hfB_symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩]
            have harg : (⟨B.domRestrict (s.symm ((fB u).1, y')), hmem_s⟩ : KB) = fB u := by
              apply Subtype.ext
              ext ⟨b, hb⟩
              exact prodSplitHomeomorph_symm_apply_mem (fun _ : A ↦ Z) B ((fB u).1, y') hb
            rw [harg, fB.symm_apply_apply]
          have hs_eq : s.symm (u.1,
              (Bᶜ).domRestrict (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1) =
              (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1 := by
            have hs_full : s.symm
                (B.domRestrict (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1,
                (Bᶜ).domRestrict (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1) =
                (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1 :=
              s.symm_apply_apply _
            rw [← hB_eq]
            exact hs_full
          have hsub_eq : (⟨s.symm (u.1,
                (Bᶜ).domRestrict (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1),
              hmemP u _⟩ : P) = f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩ :=
            Subtype.ext hs_eq
          change (Bᶜ).domRestrict (f ⟨s.symm (u.1,
            (Bᶜ).domRestrict (f.symm ⟨s.symm ((fB u).1, y'), hmemK (fB u) y'⟩).1),
            hmemP u _⟩).1 = y'
          rw [hsub_eq, f.apply_symm_apply]
          ext ⟨d, hd⟩
          exact prodSplitHomeomorph_symm_apply_notMem (fun _ : A ↦ Z) B ((fB u).1, y') hd
        continuous_toFun :=
          (Pi.continuous_domRestrict Bᶜ).comp (continuous_subtype_val.comp (f.continuous.comp
            (Continuous.subtype_mk (s.symm.continuous.comp
              ((continuous_const.comp continuous_id).prodMk continuous_id)) _)))
        continuous_invFun :=
          (Pi.continuous_domRestrict Bᶜ).comp (continuous_subtype_val.comp (f.symm.continuous.comp
            (Continuous.subtype_mk (s.symm.continuous.comp
              ((continuous_const.comp continuous_id).prodMk continuous_id)) _))) }
    have hφ_cont : Continuous fiberHomeo := by
      rw [(isInducing_toContinuousMap_of_compact_t2 (∀ d : ↥(Bᶜ : Set A), Z)).continuous_iff]
      let g_cm : C(PB × (∀ d : ↥(Bᶜ : Set A), Z), ∀ d : ↥(Bᶜ : Set A), Z) :=
        ⟨fun q ↦ (Bᶜ).domRestrict (f ⟨s.symm (q.1.1, q.2), hmemP q.1 q.2⟩).1,
          (Pi.continuous_domRestrict Bᶜ).comp (continuous_subtype_val.comp (f.continuous.comp
            (Continuous.subtype_mk (s.symm.continuous.comp
              ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
              fun q ↦ hmemP q.1 q.2)))⟩
      have heq : (Homeomorph.toContinuousMap ∘ fiberHomeo) = ContinuousMap.curry g_cm := by
        funext u
        apply ContinuousMap.ext; intro y
        simp only [Function.comp_apply, Homeomorph.toContinuousMap_apply,
          ContinuousMap.curry_apply, ContinuousMap.coe_mk, fiberHomeo, g_cm]
        rfl
      rw [heq]
      exact (ContinuousMap.curry g_cm).continuous
    let φ : C(PB, (∀ d : ↥(Bᶜ : Set A), Z) ≃ₜ (∀ d : ↥(Bᶜ : Set A), Z)) :=
      ⟨fiberHomeo, hφ_cont⟩
    have _ : ZeroDimensionalSpace (∀ b : B, Z) :=
      zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr inferInstance
    obtain ⟨φ_ext, hφ_ext⟩ := (isAbsoluteExtensorForCompactZeroDim_iff _).mp
      (isAbsoluteExtensorForCompactZeroDim_homeomorph_pi
        (A := ↥(Bᶜ : Set A)) (F := fun _ ↦ Z))
      (∀ b : B, Z) PB hPB_closed φ
    let fwd : (A → Z) → (A → Z) := fun x ↦ s.symm (fB_ext (B.domRestrict x),
      φ_ext (B.domRestrict x) ((Bᶜ).domRestrict x))
    let bwd : (A → Z) → (A → Z) := fun z ↦ s.symm (fB_ext.symm (B.domRestrict z),
      (φ_ext (fB_ext.symm (B.domRestrict z))).symm ((Bᶜ).domRestrict z))
    have hfwd_B (x : A → Z) : B.domRestrict (fwd x) = fB_ext (B.domRestrict x) := by
      ext ⟨b, hb⟩
      exact prodSplitHomeomorph_symm_apply_mem (fun _ : A ↦ Z) B _ hb
    have hfwd_Bc (x : A → Z) :
        (Bᶜ).domRestrict (fwd x) = φ_ext (B.domRestrict x) ((Bᶜ).domRestrict x) := by
      ext ⟨d, hd⟩
      exact prodSplitHomeomorph_symm_apply_notMem (fun _ : A ↦ Z) B _ hd
    have hbwd_B (z : A → Z) : B.domRestrict (bwd z) = fB_ext.symm (B.domRestrict z) := by
      ext ⟨b, hb⟩
      exact prodSplitHomeomorph_symm_apply_mem (fun _ : A ↦ Z) B _ hb
    have hbwd_Bc (z : A → Z) :
        (Bᶜ).domRestrict (bwd z) =
          (φ_ext (fB_ext.symm (B.domRestrict z))).symm ((Bᶜ).domRestrict z) := by
      ext ⟨d, hd⟩
      exact prodSplitHomeomorph_symm_apply_notMem (fun _ : A ↦ Z) B _ hd
    let f_ext : (A → Z) ≃ₜ (A → Z) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun x ↦ by
          have hs_eq : s (bwd (fwd x)) = s x := by
            refine Prod.ext ?_ ?_
            · change B.domRestrict (bwd (fwd x)) = B.domRestrict x
              rw [hbwd_B, hfwd_B, fB_ext.symm_apply_apply]
            · change (Bᶜ).domRestrict (bwd (fwd x)) = (Bᶜ).domRestrict x
              rw [hbwd_Bc, hfwd_B, fB_ext.symm_apply_apply, hfwd_Bc, Homeomorph.symm_apply_apply]
          exact s.injective hs_eq
        right_inv := fun z ↦ by
          have h1 : B.domRestrict (fwd (bwd z)) = B.domRestrict z := by
            rw [hfwd_B, hbwd_B, fB_ext.apply_symm_apply]
          have h2 : (Bᶜ).domRestrict (fwd (bwd z)) = (Bᶜ).domRestrict z := by
            rw [hfwd_Bc, hbwd_B, hbwd_Bc, Homeomorph.apply_symm_apply]
          exact s.injective (Prod.ext h1 h2)
        continuous_toFun := s.symm.continuous.comp
          ((fB_ext.continuous.comp (Pi.continuous_domRestrict B)).prodMk
            (continuous_eval.comp ((φ_ext.continuous.comp
              (Pi.continuous_domRestrict B)).prodMk (Pi.continuous_domRestrict Bᶜ))))
        continuous_invFun := s.symm.continuous.comp
          ((fB_ext.symm.continuous.comp (Pi.continuous_domRestrict B)).prodMk
            (continuous_eval.comp ((Homeomorph.continuous_symm_bilateral.comp
              (φ_ext.continuous.comp (fB_ext.symm.continuous.comp
                (Pi.continuous_domRestrict B)))).prodMk
              (Pi.continuous_domRestrict Bᶜ)))) }
    refine ⟨f_ext, fun p ↦ ?_, fun x ↦ hfwd_B x⟩
    let u : PB := ⟨B.domRestrict p.1, ⟨p.1, p.2, rfl⟩⟩
    have hB_val : fB_ext (B.domRestrict p.1) = B.domRestrict (f p).1 := by
      rw [hfB_ext u, hfB_comm p]
    have hφ_val : φ_ext (B.domRestrict p.1) = φ u := by
      simpa [ContinuousMap.restrict_apply] using DFunLike.congr_fun hφ_ext u
    have hs_arg : s.symm (u.1, (Bᶜ).domRestrict p.1) = p.1 := s.symm_apply_apply p.1
    have hsub_arg : (⟨s.symm (u.1, (Bᶜ).domRestrict p.1), hmemP u ((Bᶜ).domRestrict p.1)⟩ :
        P) = p := Subtype.ext hs_arg
    have hBc_val : φ_ext (B.domRestrict p.1) ((Bᶜ).domRestrict p.1) =
        (Bᶜ).domRestrict (f p).1 := by
      rw [hφ_val]
      change (Bᶜ).domRestrict (f ⟨s.symm (u.1, (Bᶜ).domRestrict p.1),
        hmemP u ((Bᶜ).domRestrict p.1)⟩).1 = (Bᶜ).domRestrict (f p).1
      rw [hsub_arg]
    change fwd p.1 = (f p).1
    dsimp only [fwd]
    rw [hB_val, hBc_val]
    exact s.symm_apply_apply (f p).1

/-- **Corollary 3.5** specialized to binary Cantor cubes $A \to \mathrm{Bool}$. -/
theorem exists_homeomorph_extend_of_prod_factor_bool {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (f : P ≃ₜ K)
    {B : Set A} (hPB : B.domRestrict ⁻¹' (B.domRestrict '' P) = P)
    (hKB : B.domRestrict ⁻¹' (B.domRestrict '' K) = K)
    {fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K)}
    (hfB_comm : ∀ x : P, (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ _ : B, Bool) =
      B.domRestrict (f x).1)
    (fB_ext : (∀ _ : B, Bool) ≃ₜ (∀ _ : B, Bool))
    (hfB_ext : ∀ y : B.domRestrict '' P, fB_ext y.1 = (fB y).1) :
    ∃ f_ext : (A → Bool) ≃ₜ (A → Bool),
      (∀ p : P, f_ext p.1 = (f p).1) ∧
      (∀ x : A → Bool, B.domRestrict (f_ext x) = fB_ext (B.domRestrict x)) :=
  have _ : TopologicalSpace.MetrizableSpace Bool :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable Bool
  let _ : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
  exists_homeomorph_extend_of_prod_factor hP f hPB hKB hfB_comm fB_ext hfB_ext

/-- **Corollary 3.5** on ternary Cantor powers $A \to \mathfrak{C}$ (`cantorSet`). -/
theorem exists_homeomorph_extend_of_prod_factor_cantorSet {A : Type u}
    {P K : Set (A → ↥cantorSet)} (hP : IsClosed P) (f : P ≃ₜ K)
    {B : Set A} (hPB : B.domRestrict ⁻¹' (B.domRestrict '' P) = P)
    (hKB : B.domRestrict ⁻¹' (B.domRestrict '' K) = K)
    {fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K)}
    (hfB_comm : ∀ x : P, (fB ⟨B.domRestrict x.1, ⟨x.1, x.2, rfl⟩⟩ : ∀ _ : B, ↥cantorSet) =
      B.domRestrict (f x).1)
    (fB_ext : (∀ _ : B, ↥cantorSet) ≃ₜ (∀ _ : B, ↥cantorSet))
    (hfB_ext : ∀ y : B.domRestrict '' P, fB_ext y.1 = (fB y).1) :
    ∃ f_ext : (A → ↥cantorSet) ≃ₜ (A → ↥cantorSet),
      (∀ p : P, f_ext p.1 = (f p).1) ∧
      (∀ x : A → ↥cantorSet, B.domRestrict (f_ext x) = fB_ext (B.domRestrict x)) :=
  have _ : CompactSpace ↥cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have _ : TotallyDisconnectedSpace ↥cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  have _ : ZeroDimensionalSpace ↥cantorSet :=
    zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr inferInstance
  exists_homeomorph_extend_of_prod_factor hP f hPB hKB hfB_comm fB_ext hfB_ext

/-- Non-vacuity witness for Corollary 3.5 on $\mathbb{N} \to \mathrm{Bool}$: nontrivial proper
closed cylinder sets $P \neq K$ and a fiber-preserving homeomorphism $f : P \simeqₜ K$ extending
both a nontrivial base homeomorphism $f_B$ and fiber swaps. -/
theorem exists_nontrivial_homeomorph_extend_of_prod_factor_bool :
    ∃ (P K : Set (ℕ → Bool)) (B : Set ℕ),
      P.Nonempty ∧ P ≠ Set.univ ∧ K.Nonempty ∧ P ≠ K ∧
      IsClosed P ∧ IsClosed K ∧
      ∃ f_ext : (ℕ → Bool) ≃ₜ (ℕ → Bool),
        (∀ p : P, f_ext p.1 ∈ K) ∧
        ∃ y : ℕ → Bool, B.domRestrict (f_ext y) ≠ B.domRestrict y := by
  classical
  let B : Set ℕ := {0, 1}
  let P : Set (ℕ → Bool) := {x | x 0 = x 1}
  let K : Set (ℕ → Bool) := {x | x 0 = !(x 1)}
  have hP_closed : IsClosed P := isClosed_eq (continuous_apply 0) (continuous_apply 1)
  have hK_closed : IsClosed K := isClosed_eq (continuous_apply 0)
    ((continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply 1))
  let swap01 : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    { toFun := fun x n ↦ if n = 0 then !(x 0) else x (Equiv.swap 2 3 n)
      invFun := fun y n ↦ if n = 0 then !(y 0) else y (Equiv.swap 2 3 n)
      left_inv := fun x ↦ funext fun n ↦ by
        by_cases hn : n = 0
        · simp [hn]
        · have hsw : Equiv.swap (2 : ℕ) 3 n ≠ 0 := by
            intro h
            have := congrArg (Equiv.swap (2 : ℕ) 3) h
            simp only [Equiv.swap_apply_self] at this
            have h0 : Equiv.swap (2 : ℕ) 3 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
            exact hn (this ▸ h0)
          simp [hn, hsw]
      right_inv := fun y ↦ funext fun n ↦ by
        by_cases hn : n = 0
        · simp [hn]
        · have hsw : Equiv.swap (2 : ℕ) 3 n ≠ 0 := by
            intro h
            have := congrArg (Equiv.swap (2 : ℕ) 3) h
            simp only [Equiv.swap_apply_self] at this
            have h0 : Equiv.swap (2 : ℕ) 3 0 = 0 :=
              Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
            exact hn (this ▸ h0)
          simp [hn, hsw]
      continuous_toFun := continuous_pi fun n ↦ by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]
          exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply 0)
        · simp only [hn, ↓reduceIte]
          exact continuous_apply (Equiv.swap 2 3 n)
      continuous_invFun := continuous_pi fun n ↦ by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]
          exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply 0)
        · simp only [hn, ↓reduceIte]
          exact continuous_apply (Equiv.swap 2 3 n) }
  have hmem_map (x : ℕ → Bool) : x ∈ P ↔ swap01 x ∈ K := by
    have h1 : Equiv.swap (2 : ℕ) 3 1 = 1 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hsw0 : swap01 x 0 = !(x 0) := by simp [swap01]
    have hsw1 : swap01 x 1 = x 1 := by simp [swap01, h1]
    change (x 0 = x 1) ↔ (swap01 x 0 = !(swap01 x 1))
    rw [hsw0, hsw1]
    cases x 0 <;> cases x 1 <;> decide
  let f : P ≃ₜ K :=
    { toFun := fun x ↦ ⟨swap01 x.1, (hmem_map x.1).mp x.2⟩
      invFun := fun y ↦ ⟨swap01.symm y.1, (hmem_map (swap01.symm y.1)).mpr
        (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (swap01.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (swap01.apply_symm_apply y.1)
      continuous_toFun := (swap01.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (swap01.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let fB_ext : (∀ b : B, Bool) ≃ₜ (∀ b : B, Bool) :=
    { toFun := fun z b ↦ if b.1 = 0 then !(z b) else z b
      invFun := fun w b ↦ if b.1 = 0 then !(w b) else w b
      left_inv := fun z ↦ funext fun b ↦ by by_cases h : b.1 = 0 <;> simp [h]
      right_inv := fun w ↦ funext fun b ↦ by by_cases h : b.1 = 0 <;> simp [h]
      continuous_toFun := continuous_pi fun b ↦ by
        by_cases h : b.1 = 0
        · simp only [h, ↓reduceIte]
          exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply b)
        · simp only [h, ↓reduceIte]
          exact continuous_apply b
      continuous_invFun := continuous_pi fun b ↦ by
        by_cases h : b.1 = 0
        · simp only [h, ↓reduceIte]
          exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply b)
        · simp only [h, ↓reduceIte]
          exact continuous_apply b }
  have hPB : B.domRestrict ⁻¹' (B.domRestrict '' P) = P := by
    refine Subset.antisymm (fun y ⟨x, hxP, hxy⟩ ↦ ?_) (Set.subset_preimage_image _ _)
    have h0 : x 0 = y 0 := congr_fun hxy ⟨0, by simp [B]⟩
    have h1 : x 1 = y 1 := congr_fun hxy ⟨1, by simp [B]⟩
    change y 0 = y 1
    rw [← h0, ← h1]
    exact hxP
  have hKB : B.domRestrict ⁻¹' (B.domRestrict '' K) = K := by
    refine Subset.antisymm (fun y ⟨x, hxK, hxy⟩ ↦ ?_) (Set.subset_preimage_image _ _)
    have h0 : x 0 = y 0 := congr_fun hxy ⟨0, by simp [B]⟩
    have h1 : x 1 = y 1 := congr_fun hxy ⟨1, by simp [B]⟩
    change y 0 = !(y 1)
    rw [← h0, ← h1]
    exact hxK
  have hB_swap (x : ℕ → Bool) : B.domRestrict (swap01 x) = fB_ext (B.domRestrict x) := by
    ext ⟨b, hb⟩
    rcases Set.mem_insert_iff.mp hb with rfl | hb1
    · simp [swap01, fB_ext]
    · have hb1' : b = 1 := Set.mem_singleton_iff.mp hb1
      subst hb1'
      have hsw1 : Equiv.swap (2 : ℕ) 3 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp [swap01, fB_ext, hsw1]
  have hfB_map (u : B.domRestrict '' P) : fB_ext u.1 ∈ B.domRestrict '' K := by
    obtain ⟨x, hxP, hux⟩ := u.2
    rw [← hux]
    exact ⟨swap01 x, (hmem_map x).mp hxP, hB_swap x⟩
  have hfB_inv_map (v : B.domRestrict '' K) : fB_ext.symm v.1 ∈ B.domRestrict '' P := by
    obtain ⟨y, hyK, hvy⟩ := v.2
    rw [← hvy]
    refine ⟨swap01.symm y, (hmem_map (swap01.symm y)).mpr (by simpa using hyK), ?_⟩
    apply fB_ext.injective
    rw [fB_ext.apply_symm_apply, ← hB_swap (swap01.symm y), swap01.apply_symm_apply]
  let fB : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' K) :=
    { toFun := fun u ↦ ⟨fB_ext u.1, hfB_map u⟩
      invFun := fun v ↦ ⟨fB_ext.symm v.1, hfB_inv_map v⟩
      left_inv := fun u ↦ Subtype.ext (fB_ext.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (fB_ext.apply_symm_apply v.1)
      continuous_toFun := (fB_ext.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (fB_ext.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨f_ext, hf_ext, hB_ext⟩ := exists_homeomorph_extend_of_prod_factor_bool
    hP_closed f hPB hKB (fB := fB)
    (fun x ↦ (hB_swap x.1).symm) fB_ext (fun _ ↦ rfl)
  refine ⟨P, K, B, ⟨fun _ ↦ false, rfl⟩, fun h ↦ ?_, ⟨fun n ↦ decide (n = 0), by simp [K]⟩,
    fun h ↦ ?_, hP_closed, hK_closed, f_ext, fun p ↦ (hf_ext p).symm ▸ (f p).2,
    fun _ ↦ false, fun h ↦ ?_⟩
  · have : (fun n : ℕ ↦ decide (n = 0)) ∈ P := h.symm ▸ Set.mem_univ _
    simp [P] at this
  · have : (fun _ : ℕ ↦ false) ∈ K := h ▸ rfl
    simp [K] at this
  · have h0 := congr_fun ((hB_ext (fun _ ↦ false)).symm.trans h) ⟨0, by simp [B]⟩
    simp [fB_ext] at h0

end Papers.arxiv_2109_07214
