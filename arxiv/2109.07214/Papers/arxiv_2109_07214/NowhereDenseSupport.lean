/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2109_07214.HomeoAdmissible
public import Papers.arxiv_2109_07214.Negligible

import PaperLib.Topology.Cardinal.EfimovSupport
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Papers.arxiv_2109_07214.IrreducibleReduction

/-!
# Countable Nowhere-Dense Supports and Admissible Enlargements on `A → Bool`

For closed nowhere-dense subsets $P \subseteq (A \to \mathrm{Bool})$, we prove via Shanin's
$\Delta$-system lemma at $\aleph_1$ and finite pigeonhole that $P$ admits a countable coordinate
support $C \subseteq A$ whose projections $\pi_B(P)$ remain nowhere dense in $B \to \mathrm{Bool}$
for every $B \supseteq C$. We also provide `Bool`-specialized wrappers for Proposition 2.1 and
Corollary 2.3 via `ULift.{u} Bool`.

## Main declarations

- `Papers.arxiv_2109_07214.exists_countable_isNowhereDense_image_domRestrict_bool`
- `Papers.arxiv_2109_07214.exists_countable_isHomeoAdmissible_bool`
- `Papers.arxiv_2109_07214.exists_countable_diff_both_nowhereDense_isHomeoAdmissible_bool`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 2
  (Proposition 2.1, Corollary 2.3) and Section 4 (Proof of Theorem 4.1, lines 431–438).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Topology

namespace Papers.arxiv_2109_07214

universe u

section NowhereDenseCountableSupport

private def boolCyl {A : Type u} (I : Finset A) (c : A → Bool) : Set (A → Bool) :=
  {x : A → Bool | ∀ a ∈ I, x a = c a}

private noncomputable def evalFinsetElem {A : Type u}
    (p : Σ I : Finset A, (I → Bool)) (a : A) : Bool := by
  classical
  exact if h : a ∈ p.1 then p.2 ⟨a, h⟩ else false

private lemma evalFinsetElem_of_mem {A : Type u}
    (p : Σ I : Finset A, (I → Bool)) {a : A} (ha : a ∈ p.1) :
    evalFinsetElem p a = p.2 ⟨a, ha⟩ := by
  classical
  change (if h : a ∈ p.1 then p.2 ⟨a, h⟩ else false) = p.2 ⟨a, ha⟩
  exact dite_eq_left ha

private lemma evalFinsetElem_of_notMem {A : Type u}
    (p : Σ I : Finset A, (I → Bool)) {a : A} (ha : a ∉ p.1) :
    evalFinsetElem p a = false := by
  classical
  change (if h : a ∈ p.1 then p.2 ⟨a, h⟩ else false) = false
  exact dite_eq_right ha

private lemma exists_boolCyl_subset_of_isOpen {A : Type u} {U : Set (A → Bool)}
    (hU : IsOpen U) {x : A → Bool} (hx : x ∈ U) :
    ∃ I : Finset A, boolCyl I x ⊆ U := by
  obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset hU hx
  refine ⟨I, fun y hy ↦ hVsub fun a ha ↦ ?_⟩
  rw [hy a (Finset.mem_coe.mp ha)]
  exact (hV a).2

private lemma exists_countable_disjoint_boolCyl_compl {A : Type u}
    {P : Set (A → Bool)} (hPc : IsClosed P) :
    ∃ (S : Set (Σ I : Finset A, (I → Bool))), S.Countable ∧
      (∀ p ∈ S, Disjoint (boolCyl p.1 (evalFinsetElem p)) P) ∧
      ((⋃ p ∈ S, boolCyl p.1 (evalFinsetElem p)) ⊆ Pᶜ) ∧
      (Dense (⋃ p ∈ S, boolCyl p.1 (evalFinsetElem p)) ↔ IsNowhereDense P) := by
  classical
  let Elem := Σ I : Finset A, (I → Bool)
  let cyl : Elem → Set (A → Bool) := fun p ↦ boolCyl p.1 (evalFinsetElem p)
  let ℱ : Set (Set Elem) :=
    {S : Set Elem | (∀ p ∈ S, Disjoint (cyl p) P) ∧
      S.Pairwise fun p q ↦ Disjoint (cyl p) (cyl q)}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨fun p ⟨s, hs, hp⟩ ↦ (hc hs).1 p hp,
      fun p ⟨s₁, hs₁, hp⟩ q ⟨s₂, hs₂, hq⟩ hpq ↦ ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rcases hch.total hs₁ hs₂ with hle | hle
    · exact (hc hs₂).2 (hle hp) hq hpq
    · exact (hc hs₁).2 hp (hle hq) hpq
  obtain ⟨S, hSmax⟩ := zorn_subset ℱ hchain
  obtain ⟨hS_disjP, hS_pw⟩ := hSmax.prop
  have hS_cnt : S.Countable := by
    by_contra hunc
    have hge : Order.succ Cardinal.aleph0.{u} ≤ #↥S :=
      Order.succ_le_of_lt
        (lt_of_not_ge fun hle ↦ hunc (Cardinal.le_aleph0_iff_set_countable.mp hle))
    let κ : Cardinal.{u} := Order.succ Cardinal.aleph0.{u}
    have hκ_unc : Cardinal.aleph0 < κ := Order.lt_succ Cardinal.aleph0
    have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ le_rfl
    obtain ⟨T, hTS, hTκ⟩ := Cardinal.le_mk_iff_exists_subset.mp hge
    let E : ↥T → Finset A := fun t ↦ t.1.1
    obtain ⟨J, R, hJκ, hJpw⟩ := exists_deltaSystem_of_isRegular hκ_reg hκ_unc hTκ E
    have hJ_nontriv : J.Nontrivial := by
      by_contra hsub
      rw [Set.not_nontrivial_iff] at hsub
      have hle1 : #J ≤ 1 :=
        Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
      rw [hJκ] at hle1
      exact not_lt_of_ge hle1 (Cardinal.one_lt_aleph0.trans hκ_unc)
    let code : ↥J → (↥(R : Set A) → Bool) := fun t r ↦
      have hr : r.1 ∈ t.1.1.1 := by
        obtain ⟨s, hsJ, hst⟩ := hJ_nontriv.exists_ne t.1
        have hinter : E t.1 ∩ E s = R := hJpw t.2 hsJ hst.symm
        have hmem : r.1 ∈ E t.1 ∩ E s := by rw [hinter]; exact r.2
        exact (Finset.mem_inter.mp hmem).1
      t.1.1.2 ⟨r.1, hr⟩
    have hcode_lt : #(↥(R : Set A) → Bool) < κ.ord.cof := by
      rw [hκ_reg.cof_ord]
      have : Finite (↥(R : Set A) → Bool) := inferInstance
      exact (Cardinal.lt_aleph0_of_finite _).trans hκ_unc
    obtain ⟨c₀, J', hJ'J, hJ'κ, hJ'eq⟩ :=
      Cardinal.infinite_pigeonhole_set code κ hJκ.ge hκ_unc.le hcode_lt
    have hJ'_nontriv : J'.Nontrivial := by
      by_contra hsub
      rw [Set.not_nontrivial_iff] at hsub
      have hle1 : #J' ≤ 1 :=
        Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
      exact not_lt_of_ge (hJ'κ.trans hle1) (Cardinal.one_lt_aleph0.trans hκ_unc)
    obtain ⟨t₁, ht₁, t₂, ht₂, ht₁₂⟩ := hJ'_nontriv
    let p₁ : Elem := t₁.1
    let p₂ : Elem := t₂.1
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ ht₁₂ (Subtype.ext h)
    have hp₁S : p₁ ∈ S := hTS t₁.2
    have hp₂S : p₂ ∈ S := hTS t₂.2
    have hdisj : Disjoint (cyl p₁) (cyl p₂) := hS_pw hp₁S hp₂S hp₁₂
    have hE_eq : p₁.1 ∩ p₂.1 = R := hJpw (hJ'J ht₁) (hJ'J ht₂) ht₁₂
    let z : A → Bool := fun a ↦
      if a ∈ p₁.1 then evalFinsetElem p₁ a else evalFinsetElem p₂ a
    have hz1 : z ∈ cyl p₁ := fun a ha ↦ ite_eq_left ha
    have hz2 : z ∈ cyl p₂ := fun a ha ↦ by
      by_cases ha1 : a ∈ p₁.1
      · have haR : a ∈ R := hE_eq ▸ Finset.mem_inter.mpr ⟨ha1, ha⟩
        have hc1 : code ⟨t₁, hJ'J ht₁⟩ ⟨a, haR⟩ = c₀ ⟨a, haR⟩ := congr_fun (hJ'eq ht₁) ⟨a, haR⟩
        have hc2 : code ⟨t₂, hJ'J ht₂⟩ ⟨a, haR⟩ = c₀ ⟨a, haR⟩ := congr_fun (hJ'eq ht₂) ⟨a, haR⟩
        have heq : p₁.2 ⟨a, ha1⟩ = p₂.2 ⟨a, ha⟩ := hc1.trans hc2.symm
        dsimp only [z]
        rw [ite_eq_left ha1, evalFinsetElem_of_mem p₁ ha1, evalFinsetElem_of_mem p₂ ha]
        exact heq
      · dsimp only [z]
        rw [ite_eq_right ha1]
    exact Set.disjoint_left.mp hdisj hz1 hz2
  have hS_sub : (⋃ p ∈ S, cyl p) ⊆ Pᶜ :=
    Set.iUnion₂_subset fun p hp x hx ↦ Set.disjoint_left.mp (hS_disjP p hp) hx
  refine ⟨S, hS_cnt, hS_disjP, hS_sub, ⟨fun hdense ↦ ?_, fun hnd ↦ ?_⟩⟩
  · exact hPc.isNowhereDense_iff.mpr <| Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨y, hyint, hyU⟩ := hdense.inter_open_nonempty (interior P) isOpen_interior ⟨x, hx⟩
      exact hS_sub hyU (interior_subset hyint)
  · rw [dense_iff_inter_open]
    intro U hUo hUne
    have hPc_dense : Dense Pᶜ := (isClosed_isNowhereDense_iff_compl.mp ⟨hPc, hnd⟩).2
    obtain ⟨x, hxU, hxPc⟩ := hPc_dense.inter_open_nonempty U hUo hUne
    obtain ⟨I, hIU⟩ := exists_boolCyl_subset_of_isOpen (hUo.inter hPc.isOpen_compl) ⟨hxU, hxPc⟩
    let p₀ : Elem := ⟨I, fun a ↦ x a.1⟩
    have hp₀_cyl : cyl p₀ = boolCyl I x := by
      ext y
      simp only [cyl, boolCyl, mem_ofPred_eq]
      exact ⟨fun h a ha ↦ (h a ha).trans (evalFinsetElem_of_mem p₀ ha),
        fun h a ha ↦ (h a ha).trans (evalFinsetElem_of_mem p₀ ha).symm⟩
    have hp₀_disj : Disjoint (cyl p₀) P := by
      rw [hp₀_cyl, Set.disjoint_right]
      intro y hyP hycyl
      exact (hIU hycyl).2 hyP
    by_cases hp₀S : p₀ ∈ S
    · refine ⟨x, hxU, Set.mem_iUnion₂.mpr ⟨p₀, hp₀S, ?_⟩⟩
      change x ∈ cyl p₀
      rw [hp₀_cyl]
      exact fun _ _ ↦ rfl
    · have hnot_pw : ¬ ∀ q ∈ S, q ≠ p₀ → Disjoint (cyl q) (cyl p₀) := by
        intro hpw
        refine hp₀S (hSmax.le_of_ge ⟨fun q hq ↦ (Set.mem_insert_iff.mp hq).elim
            (· ▸ hp₀_disj) (hS_disjP q), ?_⟩ (Set.subset_insert _ _) (Set.mem_insert _ _))
        rw [Set.pairwise_insert]
        exact ⟨hS_pw, fun q hq hne ↦ ⟨(hpw q hq hne.symm).symm, hpw q hq hne.symm⟩⟩
      push Not at hnot_pw
      obtain ⟨q, hqS, _, hndisj⟩ := hnot_pw
      obtain ⟨y, hyq, hyp₀⟩ := Set.not_disjoint_iff.mp hndisj
      rw [hp₀_cyl] at hyp₀
      exact ⟨y, (hIU hyp₀).1, Set.mem_iUnion₂.mpr ⟨q, hqS, hyq⟩⟩

/-- Countable nowhere-dense support for closed nowhere-dense subsets of Cantor cubes
$A \to \mathrm{Bool}$: if $P \subseteq (A \to \mathrm{Bool})$ is closed and nowhere dense, there
exists a countable subset $C \subseteq A$ such that $\pi_B(P)$ is nowhere dense in
$B \to \mathrm{Bool}$ for every $B \supseteq C$. -/
theorem exists_countable_isNowhereDense_image_domRestrict_bool {A : Type u}
    {P : Set (A → Bool)} (hPc : IsClosed P) (hPnd : IsNowhereDense P) :
    ∃ C : Set A, C.Countable ∧
      ∀ B : Set A, C ⊆ B → IsNowhereDense (B.domRestrict '' P) := by
  classical
  let cyl : (Σ I : Finset A, (I → Bool)) → Set (A → Bool) := fun p ↦
    boolCyl p.1 (evalFinsetElem p)
  obtain ⟨S, hS_cnt, hS_disjP, _, hdense_iff⟩ := exists_countable_disjoint_boolCyl_compl hPc
  have hdense : Dense (⋃ p ∈ S, cyl p) := hdense_iff.mpr hPnd
  let C : Set A := ⋃ p ∈ S, (p.1 : Set A)
  have hC_cnt : C.Countable := hS_cnt.biUnion fun p _ ↦ p.1.finite_toSet.countable
  refine ⟨C, hC_cnt, fun B hCB ↦ ?_⟩
  have hPB_closed : IsClosed (B.domRestrict '' P) :=
    (hPc.isCompact.image (Pi.continuous_domRestrict B)).isClosed
  rw [hPB_closed.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy_int
  obtain ⟨I_B, hIB⟩ := exists_boolCyl_subset_of_isOpen isOpen_interior hy_int
  let I : Finset A := I_B.image Subtype.val
  let y₀ : A → Bool := fun a ↦ if h : a ∈ B then y ⟨a, h⟩ else false
  have hy₀_mem : (boolCyl I y₀).Nonempty := ⟨y₀, fun _ _ ↦ rfl⟩
  have hy₀_open : IsOpen (boolCyl I y₀) := by
    have heq : boolCyl I y₀ = ⋂ a ∈ I, (fun x : A → Bool ↦ x a) ⁻¹' ({y₀ a} : Set Bool) := by
      ext x; simp [boolCyl]
    rw [heq]
    exact isOpen_biInter_finset fun a _ ↦
      (isOpen_discrete ({y₀ a} : Set Bool)).preimage (continuous_apply a)
  obtain ⟨z, hz_cyl, hz_S⟩ := hdense.inter_open_nonempty (boolCyl I y₀) hy₀_open hy₀_mem
  obtain ⟨p, hpS, hzp⟩ := Set.mem_iUnion₂.mp hz_S
  let w : B → Bool := fun b ↦
    if b.1 ∈ p.1 then evalFinsetElem p b.1 else y b
  have hw_IB : w ∈ boolCyl I_B y := fun b hb ↦ by
    by_cases hbp : b.1 ∈ p.1
    · have hz_b : z b.1 = y b := by
        have hzbI := hz_cyl b.1 (Finset.mem_image_of_mem _ hb)
        simpa [y₀, b.2] using hzbI
      have hzp_b : z b.1 = evalFinsetElem p b.1 := hzp b.1 hbp
      dsimp only [w]
      rw [ite_eq_left hbp, ← hzp_b, hz_b]
    · dsimp only [w]
      exact ite_eq_right hbp
  obtain ⟨x, hxP, hxw⟩ := interior_subset (hIB hw_IB)
  have hxp : x ∈ cyl p := fun a ha ↦ by
    have haB : a ∈ B := hCB (Set.mem_iUnion₂.mpr ⟨p, hpS, Finset.mem_coe.mpr ha⟩)
    have hxa : x a = w ⟨a, haB⟩ := congr_fun hxw ⟨a, haB⟩
    rw [hxa]
    dsimp only [w]
    rw [ite_eq_left ha]
  exact Set.disjoint_left.mp (hS_disjP p hpS) hxp hxP

end NowhereDenseCountableSupport

section BoolCubeWrappers

private noncomputable def cantorULiftHomeomorph {A : Type u} :
    (A → Bool) ≃ₜ (A → ULift.{u} Bool) :=
  Homeomorph.piCongrRight fun _ ↦ Homeomorph.ulift.symm

private lemma isClosed_cantorULift {A : Type u} {P : Set (A → Bool)} (hP : IsClosed P) :
    IsClosed (cantorULiftHomeomorph '' P) :=
  cantorULiftHomeomorph.isClosed_image.mpr hP

private lemma isCardNegligible_cantorULift {A : Type u} {tau : Cardinal.{u}}
    {P : Set (A → Bool)} (hP : IsCardNegligible tau P) :
    IsCardNegligible tau (cantorULiftHomeomorph '' P) :=
  (homeomorph_isCardNegligible_image_iff cantorULiftHomeomorph).mpr hP

private lemma isNowhereDense_image_domRestrict_cantorULift {A : Type u}
    {P : Set (A → ULift.{u} Bool)} {S : Set A} :
    IsNowhereDense (S.domRestrict '' P) ↔
      IsNowhereDense (S.domRestrict '' (cantorULiftHomeomorph.symm '' P)) := by
  let eS : (∀ s : S, ULift.{u} Bool) ≃ₜ (∀ s : S, Bool) :=
    Homeomorph.piCongrRight fun _ ↦ Homeomorph.ulift
  have him : S.domRestrict '' (cantorULiftHomeomorph.symm '' P) = eS '' (S.domRestrict '' P) := by
    ext z
    simp only [Set.mem_image, eS, cantorULiftHomeomorph]
    constructor
    · rintro ⟨x, ⟨y, hyP, rfl⟩, rfl⟩
      exact ⟨S.domRestrict y, ⟨y, hyP, rfl⟩, funext fun _ ↦ rfl⟩
    · rintro ⟨w, ⟨y, hyP, rfl⟩, rfl⟩
      exact ⟨cantorULiftHomeomorph.symm y, ⟨y, hyP, rfl⟩, funext fun _ ↦ rfl⟩
  have him_symm : S.domRestrict '' P =
      eS.symm '' (S.domRestrict '' (cantorULiftHomeomorph.symm '' P)) := by
    rw [him]
    ext z
    simp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [him]
    exact eS.isInducing.isNowhereDense_image h
  · rw [him_symm]
    exact eS.symm.isInducing.isNowhereDense_image h

private lemma isHomeoAdmissible_cantorULift {A : Type u}
    {P K : Set (A → Bool)} (f : P ≃ₜ K) (B : Set A) :
    IsHomeoAdmissible f B ↔
      IsHomeoAdmissible
        (((cantorULiftHomeomorph.image P).symm.trans f).trans
          (cantorULiftHomeomorph.image K)) B := by
  let P' := cantorULiftHomeomorph '' P
  let K' := cantorULiftHomeomorph '' K
  let f' : P' ≃ₜ K' :=
    ((cantorULiftHomeomorph.image P).symm.trans f).trans
      (cantorULiftHomeomorph.image K)
  have hP_fwd (z : B.domRestrict '' P) : (fun b : B ↦ ULift.up (z.1 b)) ∈ B.domRestrict '' P' := by
    obtain ⟨x, hxP, hzx⟩ := z.2
    exact ⟨cantorULiftHomeomorph x, ⟨x, hxP, rfl⟩,
      funext fun b ↦ congrArg ULift.up (congr_fun hzx b)⟩
  have hP_bwd (z : B.domRestrict '' P') : (fun b : B ↦ (z.1 b).down) ∈ B.domRestrict '' P := by
    obtain ⟨y, ⟨x, hxP, rfl⟩, hzy⟩ := z.2
    exact ⟨x, hxP, funext fun b ↦ congrArg ULift.down (congr_fun hzy b)⟩
  have hK_fwd (z : B.domRestrict '' K) : (fun b : B ↦ ULift.up (z.1 b)) ∈ B.domRestrict '' K' := by
    obtain ⟨x, hxK, hzx⟩ := z.2
    exact ⟨cantorULiftHomeomorph x, ⟨x, hxK, rfl⟩,
      funext fun b ↦ congrArg ULift.up (congr_fun hzx b)⟩
  have hK_bwd (z : B.domRestrict '' K') : (fun b : B ↦ (z.1 b).down) ∈ B.domRestrict '' K := by
    obtain ⟨y, ⟨x, hxK, rfl⟩, hzy⟩ := z.2
    exact ⟨x, hxK, funext fun b ↦ congrArg ULift.down (congr_fun hzy b)⟩
  let eP : (B.domRestrict '' P) ≃ₜ (B.domRestrict '' P') :=
    { toFun := fun z ↦ ⟨fun b ↦ ULift.up (z.1 b), hP_fwd z⟩
      invFun := fun z ↦ ⟨fun b ↦ (z.1 b).down, hP_bwd z⟩
      left_inv := fun z ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun z ↦ Subtype.ext (funext fun _ ↦ rfl)
      continuous_toFun :=
        ((continuous_pi fun b ↦ Homeomorph.ulift.symm.continuous.comp (continuous_apply b)).comp
          continuous_subtype_val).subtype_mk hP_fwd
      continuous_invFun :=
        ((continuous_pi fun b ↦ Homeomorph.ulift.continuous.comp (continuous_apply b)).comp
          continuous_subtype_val).subtype_mk hP_bwd }
  let eK : (B.domRestrict '' K) ≃ₜ (B.domRestrict '' K') :=
    { toFun := fun z ↦ ⟨fun b ↦ ULift.up (z.1 b), hK_fwd z⟩
      invFun := fun z ↦ ⟨fun b ↦ (z.1 b).down, hK_bwd z⟩
      left_inv := fun z ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun z ↦ Subtype.ext (funext fun _ ↦ rfl)
      continuous_toFun :=
        ((continuous_pi fun b ↦ Homeomorph.ulift.symm.continuous.comp (continuous_apply b)).comp
          continuous_subtype_val).subtype_mk hK_fwd
      continuous_invFun :=
        ((continuous_pi fun b ↦ Homeomorph.ulift.continuous.comp (continuous_apply b)).comp
          continuous_subtype_val).subtype_mk hK_bwd }
  constructor
  · rintro ⟨fB, hfB⟩
    refine ⟨(eP.symm.trans fB).trans eK, fun y ↦ ?_⟩
    obtain ⟨x, hxP, hyx⟩ := y.2
    have hy : y = cantorULiftHomeomorph.image P ⟨x, hxP⟩ := Subtype.ext hyx.symm
    subst hy
    funext b
    exact congrArg ULift.up (congr_fun (hfB ⟨x, hxP⟩) b)
  · rintro ⟨f'B, hf'B⟩
    refine ⟨(eP.trans f'B).trans eK.symm, fun x ↦ ?_⟩
    funext b
    let y : P' := cantorULiftHomeomorph.image P x
    exact congrArg ULift.down (congr_fun (hf'B y) b)

/-- **Proposition 2.1** specialized to binary Cantor cubes $A \to \mathrm{Bool}$. -/
theorem exists_countable_isHomeoAdmissible_bool {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K) (f : P ≃ₜ K)
    {C : Set A} (hC : C.Countable) :
    ∃ B : Set A, B.Countable ∧ C ⊆ B ∧ IsHomeoAdmissible f B := by
  have _ : MetrizableSpace (ULift.{u} Bool) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (ULift.{u} Bool)
  let _ : MetricSpace (ULift.{u} Bool) := TopologicalSpace.metrizableSpaceMetric (ULift.{u} Bool)
  let P' := cantorULiftHomeomorph '' P
  let K' := cantorULiftHomeomorph '' K
  let f' : P' ≃ₜ K' :=
    ((cantorULiftHomeomorph.image P).symm.trans f).trans (cantorULiftHomeomorph.image K)
  obtain ⟨B, hBc, hCB, hBa⟩ :=
    exists_countable_isHomeoAdmissible (isClosed_cantorULift hP) (isClosed_cantorULift hK) f' hC
  exact ⟨B, hBc, hCB, (isHomeoAdmissible_cantorULift f B).mpr hBa⟩

/-- Simultaneous $f$-admissible countable nowhere-dense coordinate reduction specialized to
binary Cantor cubes $A \to \mathrm{Bool}$ (Corollary 2.3). -/
theorem exists_countable_diff_both_nowhereDense_isHomeoAdmissible_bool {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K) (f : P ≃ₜ K)
    {tau : Cardinal.{u}} (hgt : Cardinal.aleph0 < tau)
    (hP_neg : IsCardNegligible tau P) (hK_neg : IsCardNegligible tau K)
    {C : Set A} (hC : #C < tau) (hC_adm : IsHomeoAdmissible f C) :
    ∃ B : Set A, C ⊆ B ∧ (B \ C).Countable ∧ IsHomeoAdmissible f B ∧
      IsNowhereDense ((B \ C).domRestrict '' P) ∧ IsNowhereDense ((B \ C).domRestrict '' K) := by
  have _ : MetrizableSpace (ULift.{u} Bool) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (ULift.{u} Bool)
  let _ : MetricSpace (ULift.{u} Bool) := TopologicalSpace.metrizableSpaceMetric (ULift.{u} Bool)
  let P' := cantorULiftHomeomorph '' P
  let K' := cantorULiftHomeomorph '' K
  let f' : P' ≃ₜ K' :=
    ((cantorULiftHomeomorph.image P).symm.trans f).trans (cantorULiftHomeomorph.image K)
  have hP'c : IsClosed P' := isClosed_cantorULift hP
  have hK'c : IsClosed K' := isClosed_cantorULift hK
  have hP'n : IsCardNegligible tau P' := isCardNegligible_cantorULift hP_neg
  have hK'n : IsCardNegligible tau K' := isCardNegligible_cantorULift hK_neg
  have hC_adm' : IsHomeoAdmissible f' C := (isHomeoAdmissible_cantorULift f C).mp hC_adm
  obtain ⟨B, hCB, hBC, hB_adm', hndP', hndK'⟩ :=
    exists_countable_diff_both_nowhereDense_isHomeoAdmissible
      hP'c hK'c f' (Or.inl hgt) hP'n hK'n hC hC_adm'
  have hP_back : cantorULiftHomeomorph.symm '' P' = P := by
    ext x; simp [P']
  have hK_back : cantorULiftHomeomorph.symm '' K' = K := by
    ext x; simp [K']
  refine ⟨B, hCB, hBC, (isHomeoAdmissible_cantorULift f B).mpr hB_adm', ?_, ?_⟩
  · rwa [isNowhereDense_image_domRestrict_cantorULift, hP_back] at hndP'
  · rwa [isNowhereDense_image_domRestrict_cantorULift, hK_back] at hndK'

end BoolCubeWrappers

end Papers.arxiv_2109_07214
