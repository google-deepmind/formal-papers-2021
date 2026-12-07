/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.CompactOpen.JacksonSubbasis
import PaperLib.Topology.ContinuousMap.MibuFactorization
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Compactness.Lindelof

/-!
# Homeomorphism Groups of Compact Metric Products (Section 3)

For an arbitrary product $X = \prod_{a \in A} F_a$ of compact metric spaces, we formalize Section 3
of `arXiv:2109.07214`: product-splitting homeomorphisms, countable factorization of Lindelöf
families of homeomorphisms (Claims 1–2 and Proposition 3.1 ``).

## Main declarations

- `Papers.arxiv_2109_07214.prodRestrictHomeomorph`,
  `Papers.arxiv_2109_07214.prodSplitHomeomorph`
- `Papers.arxiv_2109_07214.exists_countable_factor_pair_of_isLindelof`
- `Papers.arxiv_2109_07214.exists_countable_admissible_homeomorph_of_isLindelof`
- `Papers.arxiv_2109_07214.exists_transfinite_family_homeomorph_of_isLindelof`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 3
  (Claims 1–2 ``, ``, and Proposition 3.1 ``, lines 267–325).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Ordinal Topology

namespace Papers.arxiv_2109_07214

universe u v

section ProductSplitting

/-- Topological splitting `(∀ c : C, F c) ≃ₜ (∀ b : B, F b) × (∀ d : ↥(C \ B), F d)` for
nested coordinate subsets `B ⊆ C`. -/
@[expose]
noncomputable def prodRestrictHomeomorph {A : Type*} (F : A → Type*) [∀ a, TopologicalSpace (F a)]
    {B C : Set A} (hBC : B ⊆ C) :
    (∀ c : C, F c.1) ≃ₜ (∀ b : B, F b.1) × (∀ d : ↥(C \ B), F d.1) := by
  classical
  exact
    { toFun := fun x ↦ (Set.domRestrict₂ hBC x, Set.domRestrict₂ Set.sdiff_subset x)
      invFun := fun p c ↦
        if hcB : c.1 ∈ B then p.1 ⟨c.1, hcB⟩ else p.2 ⟨c.1, ⟨c.2, hcB⟩⟩
      left_inv := fun x ↦ by
        funext ⟨c, hcC⟩
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun ⟨b, hb⟩ ↦ ?_) (funext fun ⟨d, hd⟩ ↦ ?_)
        · change (if hcB : b ∈ B then p.1 ⟨b, hcB⟩ else p.2 ⟨b, ⟨hBC hb, hcB⟩⟩) = p.1 ⟨b, hb⟩
          exact dite_eq_left hb
        · change (if hcB : d ∈ B then p.1 ⟨d, hcB⟩ else p.2 ⟨d, ⟨hd.1, hcB⟩⟩) = p.2 ⟨d, hd⟩
          exact dite_eq_right hd.2
      continuous_toFun :=
        (Pi.continuous_domRestrict₂ hBC).prodMk (Pi.continuous_domRestrict₂ Set.sdiff_subset)
      continuous_invFun := continuous_pi fun c ↦ by
        by_cases hcB : c.1 ∈ B
        · exact ((continuous_apply (⟨c.1, hcB⟩ : B)).comp continuous_fst).congr fun p ↦ by
            symm; exact dite_eq_left hcB
        · exact ((continuous_apply (⟨c.1, ⟨c.2, hcB⟩⟩ : ↥(C \ B))).comp continuous_snd).congr
            fun p ↦ by symm; exact dite_eq_right hcB }

@[simp]
theorem prodRestrictHomeomorph_apply {A : Type*} (F : A → Type*) [∀ a, TopologicalSpace (F a)]
    {B C : Set A} (hBC : B ⊆ C) (x : ∀ c : C, F c.1) :
    prodRestrictHomeomorph F hBC x =
      (Set.domRestrict₂ hBC x, Set.domRestrict₂ Set.sdiff_subset x) := rfl

@[simp]
theorem prodRestrictHomeomorph_symm_apply_mem {A : Type*} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {B C : Set A} (hBC : B ⊆ C)
    (p : (∀ b : B, F b.1) × (∀ d : ↥(C \ B), F d.1)) {c : C} (hcB : c.1 ∈ B) :
    (prodRestrictHomeomorph F hBC).symm p c = p.1 ⟨c.1, hcB⟩ := by
  classical
  change (if hc : c.1 ∈ B then p.1 ⟨c.1, hc⟩ else p.2 ⟨c.1, ⟨c.2, hc⟩⟩) = p.1 ⟨c.1, hcB⟩
  exact dite_eq_left hcB

@[simp]
theorem prodRestrictHomeomorph_symm_apply_notMem {A : Type*} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {B C : Set A} (hBC : B ⊆ C)
    (p : (∀ b : B, F b.1) × (∀ d : ↥(C \ B), F d.1)) {c : C} (hcB : c.1 ∉ B) :
    (prodRestrictHomeomorph F hBC).symm p c = p.2 ⟨c.1, ⟨c.2, hcB⟩⟩ := by
  classical
  change (if hc : c.1 ∈ B then p.1 ⟨c.1, hc⟩ else p.2 ⟨c.1, ⟨c.2, hcB⟩⟩) = p.2 ⟨c.1, ⟨c.2, hcB⟩⟩
  exact dite_eq_right hcB

/-- Topological splitting `(∀ a : A, F a) ≃ₜ (∀ b : B, F b) × (∀ d : ↥(Bᶜ : Set A), F d)` for
any coordinate subset `B : Set A`. -/
@[expose]
noncomputable def prodSplitHomeomorph {A : Type*} (F : A → Type*) [∀ a, TopologicalSpace (F a)]
    (B : Set A) :
    (∀ a : A, F a) ≃ₜ (∀ b : B, F b.1) × (∀ d : ↥(Bᶜ : Set A), F d.1) := by
  classical
  exact
    { toFun := fun x ↦ (B.domRestrict x, (Bᶜ).domRestrict x)
      invFun := fun p a ↦ if ha : a ∈ B then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
      left_inv := fun x ↦ by
        funext a
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun ⟨b, hb⟩ ↦ ?_) (funext fun ⟨d, hd⟩ ↦ ?_)
        · change (if ha : b ∈ B then p.1 ⟨b, ha⟩ else p.2 ⟨b, ha⟩) = p.1 ⟨b, hb⟩
          exact dite_eq_left hb
        · change (if ha : d ∈ B then p.1 ⟨d, ha⟩ else p.2 ⟨d, hd⟩) = p.2 ⟨d, hd⟩
          exact dite_eq_right hd
      continuous_toFun := (Pi.continuous_domRestrict B).prodMk (Pi.continuous_domRestrict Bᶜ)
      continuous_invFun := continuous_pi fun a ↦ by
        by_cases ha : a ∈ B
        · exact ((continuous_apply (⟨a, ha⟩ : B)).comp continuous_fst).congr fun p ↦ by
            symm; exact dite_eq_left ha
        · exact ((continuous_apply (⟨a, ha⟩ : ↥(Bᶜ : Set A))).comp continuous_snd).congr
            fun p ↦ by symm; exact dite_eq_right ha }

@[simp]
theorem prodSplitHomeomorph_apply {A : Type*} (F : A → Type*) [∀ a, TopologicalSpace (F a)]
    (B : Set A) (x : ∀ a : A, F a) :
    prodSplitHomeomorph F B x = (B.domRestrict x, (Bᶜ).domRestrict x) := rfl

@[simp]
theorem prodSplitHomeomorph_symm_apply_mem {A : Type*} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] (B : Set A)
    (p : (∀ b : B, F b.1) × (∀ d : ↥(Bᶜ : Set A), F d.1)) {a : A} (ha : a ∈ B) :
    (prodSplitHomeomorph F B).symm p a = p.1 ⟨a, ha⟩ := by
  classical
  change (if h : a ∈ B then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩) = p.1 ⟨a, ha⟩
  exact dite_eq_left ha

@[simp]
theorem prodSplitHomeomorph_symm_apply_notMem {A : Type*} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] (B : Set A)
    (p : (∀ b : B, F b.1) × (∀ d : ↥(Bᶜ : Set A), F d.1)) {a : A} (ha : a ∉ B) :
    (prodSplitHomeomorph F B).symm p a = p.2 ⟨a, ha⟩ := by
  classical
  change (if h : a ∈ B then p.1 ⟨a, h⟩ else p.2 ⟨a, h⟩) = p.2 ⟨a, ha⟩
  exact dite_eq_right ha

private theorem surjective_domRestrict_of_nonempty {A : Type*} {F : A → Type*}
    [∀ a, Nonempty (F a)] (B : Set A) :
    Function.Surjective (B.domRestrict : (∀ a, F a) → ∀ b : B, F b.1) := by
  classical
  intro y
  refine ⟨fun a ↦ if ha : a ∈ B then y ⟨a, ha⟩ else Classical.arbitrary (F a), ?_⟩
  funext ⟨b, hb⟩
  exact dite_eq_left hb

end ProductSplitting

section LindelofFactorization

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

private lemma exists_countable_forward_factor_of_isLindelof {A : Type u} {F : A → Type v}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {K : Set ((∀ a, F a) ≃ₜ (∀ a, F a))} (hK : IsLindelof K)
    {B : Set A} (hB : B.Countable) :
    ∃ Γ : Set A, B ⊆ Γ ∧ Γ.Countable ∧
      ∀ f ∈ K, ∀ x y : ∀ a, F a,
        Γ.domRestrict x = Γ.domRestrict y → B.domRestrict (f x) = B.domRestrict (f y) := by
  classical
  let X := ∀ a : A, F a
  have hcover_ball : ∀ (b : B) (n : ℕ), ∃ (m : ℕ) (z : Fin m → F b.1),
      (Set.univ : Set (F b.1)) ⊆ ⋃ i : Fin m, Metric.ball (z i) (1 / (4 * ((n : ℝ) + 1))) := by
    intro b n
    obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set (F b.1))).elim_finite_subcover
      (fun z : F b.1 ↦ Metric.ball z (1 / (4 * ((n : ℝ) + 1))))
      (fun _ ↦ Metric.isOpen_ball)
      fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩
    let e := t.equivFin
    refine ⟨t.card, fun i ↦ (e.symm i).1, fun w hw ↦ ?_⟩
    obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.mp (ht hw)
    refine Set.mem_iUnion.mpr ⟨e ⟨z, hzt⟩, ?_⟩
    simpa using hwz
  choose m z hz_cov using hcover_ball
  let C_set (b : B) (n : ℕ) (i : Fin (m b n)) : Set (F b.1) :=
    Metric.closedBall (z b n i) (1 / (4 * ((n : ℝ) + 1)))
  let U_set (b : B) (n : ℕ) (i : Fin (m b n)) : Set (F b.1) :=
    Metric.ball (z b n i) (1 / (2 * ((n : ℝ) + 1)))
  have hCU (b : B) (n : ℕ) (i : Fin (m b n)) : C_set b n i ⊆ U_set b n i :=
    Metric.closedBall_subset_ball (by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [div_lt_div_of_pos_left one_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))
        (by linarith : 2 * ((n : ℝ) + 1) < 4 * ((n : ℝ) + 1))])
  let preOpen (b : B) (n : ℕ) (f : X ≃ₜ X) : Set (X ≃ₜ X) :=
    ⋂ i : Fin (m b n),
      {h : X ≃ₜ X | Set.MapsTo h
        ((fun x : X ↦ f x b.1) ⁻¹' C_set b n i)
        ((fun y : X ↦ y b.1) ⁻¹' U_set b n i)}
  have hpre_open (b : B) (n : ℕ) (f : X ≃ₜ X) : IsOpen (preOpen b n f) := by
    refine isOpen_iInter_of_finite fun i ↦ Homeomorph.isOpen_setOf_mapsTo ?_ ?_
    · exact (Metric.isClosed_closedBall.preimage
        ((continuous_apply b.1).comp f.continuous)).isCompact
    · exact Metric.isOpen_ball.preimage (continuous_apply b.1)
  have hf_mem (b : B) (n : ℕ) (f : X ≃ₜ X) : f ∈ preOpen b n f :=
    Set.mem_iInter.mpr fun i _ hx ↦ hCU b n i hx
  have hsub_seq : ∀ (b : B) (n : ℕ), ∃ r : Set (X ≃ₜ X),
      r.Countable ∧ r ⊆ K ∧ K ⊆ ⋃ f ∈ r, preOpen b n f := by
    intro b n
    obtain ⟨r, hrK, hrcnt, hrcov⟩ := hK.elim_countable_subcover_image
      (fun f _ ↦ hpre_open b n f) fun f hfK ↦ Set.mem_iUnion₂.mpr ⟨f, hfK, hf_mem b n f⟩
    exact ⟨r, hrcnt, hrK, hrcov⟩
  choose r_cov hr_cnt hr_subK hr_cov using hsub_seq
  have hMibu : ∀ (b : B) (n : ℕ) (f : ↥(r_cov b n)),
      ∃ S : Set A, S.Countable ∧ ∃ ψ : C(∀ s : S, F s.1, F b.1),
        ∀ x : X, f.1 x b.1 = ψ (S.domRestrict x) := by
    intro b n f
    obtain ⟨S, hScnt, ψ, hψ⟩ := exists_countable_factor_of_isClosed_metric
      (A := A) (F := F) (Y := F b.1) isClosed_univ
      (⟨fun x : (Set.univ : Set X) ↦ f.1 x.1 b.1,
        (continuous_apply b.1).comp (f.1.continuous.comp continuous_subtype_val)⟩)
    let incl : (∀ s : S, F s.1) → S.domRestrict '' (Set.univ : Set X) :=
      fun w ↦ ⟨w, by
        obtain ⟨x, hx⟩ := surjective_domRestrict_of_nonempty S w
        exact ⟨x, Set.mem_univ x, hx⟩⟩
    have hincl_cont : Continuous incl := continuous_id.subtype_mk _
    refine ⟨S, hScnt, ψ.comp ⟨incl, hincl_cont⟩, fun x ↦ ?_⟩
    simpa [incl] using hψ ⟨x, Set.mem_univ x⟩
  choose S_fn hS_cnt ψ_fn hψ_fn using hMibu
  have : Countable ↥B := hB.to_subtype
  have hS_cnt_b : ∀ (b : B) (n : ℕ), Countable ↥(r_cov b n) :=
    fun b n ↦ (hr_cnt b n).to_subtype
  let Γ : Set A := B ∪ ⋃ (b : B) (n : ℕ) (f : ↥(r_cov b n)), S_fn b n f
  refine ⟨Γ, Set.subset_union_left, ?_, fun f hfK x y hxy ↦ ?_⟩
  · refine hB.union (Set.countable_iUnion fun b ↦ Set.countable_iUnion fun n ↦ ?_)
    have _ : Countable ↥(r_cov b n) := hS_cnt_b b n
    exact Set.countable_iUnion fun g ↦ hS_cnt b n g
  · funext ⟨b, hb⟩
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨g, hgr, hfg⟩ := Set.mem_iUnion₂.mp (hr_cov ⟨b, hb⟩ n hfK)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hz_cov ⟨b, hb⟩ n (Set.mem_univ (g x b)))
    have hC_x : f x b ∈ U_set ⟨b, hb⟩ n i :=
      (Set.mem_iInter.mp hfg i) (Metric.ball_subset_closedBall hi)
    have hSg_eq : (S_fn ⟨b, hb⟩ n ⟨g, hgr⟩).domRestrict x =
        (S_fn ⟨b, hb⟩ n ⟨g, hgr⟩).domRestrict y := by
      funext ⟨s, hs⟩
      exact congr_fun hxy ⟨s, Set.mem_union_right B
        (Set.mem_iUnion.mpr ⟨⟨b, hb⟩, Set.mem_iUnion.mpr ⟨n,
          Set.mem_iUnion.mpr ⟨⟨g, hgr⟩, hs⟩⟩⟩)⟩
    have hg_eq : g y b = g x b := by
      rw [hψ_fn ⟨b, hb⟩ n ⟨g, hgr⟩ y, hψ_fn ⟨b, hb⟩ n ⟨g, hgr⟩ x, hSg_eq]
    have hC_y : f y b ∈ U_set ⟨b, hb⟩ n i := by
      refine (Set.mem_iInter.mp hfg i) ?_
      change g y b ∈ C_set ⟨b, hb⟩ n i
      rw [hg_eq]
      exact Metric.ball_subset_closedBall hi
    have hdist_xy : dist (f x b) (f y b) < 1 / ((n : ℝ) + 1) := by
      have h1 : dist (f x b) (z ⟨b, hb⟩ n i) < 1 / (2 * ((n : ℝ) + 1)) := hC_x
      have h2 : dist (z ⟨b, hb⟩ n i) (f y b) < 1 / (2 * ((n : ℝ) + 1)) := by
        rw [dist_comm]; exact hC_y
      calc dist (f x b) (f y b)
          ≤ dist (f x b) (z ⟨b, hb⟩ n i) + dist (z ⟨b, hb⟩ n i) (f y b) := dist_triangle _ _ _
        _ < 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_lt_add h1 h2
        _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    exact (hdist_xy.trans hn).le

/-- **Claim 1 (``)**: Given a Lindelöf subset $K \subseteq (X \simeqₜ X)$ of homeomorphisms
on a product $X = \prod_{a \in A} F_a$ of compact metric spaces and a countable coordinate set
$B \subseteq A$, there exists a countable set $\Gamma \supseteq B$ such that for every $f \in K$,
both $\pi_B \circ f$ and $\pi_B \circ f^{-1}$ factor continuously through $\pi_\Gamma$. -/
theorem exists_countable_factor_pair_of_isLindelof {A : Type u} {F : A → Type v}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)]
    {K : Set ((∀ a, F a) ≃ₜ (∀ a, F a))} (hK : IsLindelof K)
    {B : Set A} (hB : B.Countable) :
    ∃ Γ : Set A, B ⊆ Γ ∧ Γ.Countable ∧
      ∀ f ∈ K,
        (∃ φ : C(∀ g : Γ, F g.1, ∀ b : B, F b.1),
          ∀ x : ∀ a, F a, B.domRestrict (f x) = φ (Γ.domRestrict x)) ∧
        (∃ ψ : C(∀ g : Γ, F g.1, ∀ b : B, F b.1),
          ∀ x : ∀ a, F a, B.domRestrict (f.symm x) = ψ (Γ.domRestrict x)) := by
  classical
  rcases isEmpty_or_nonempty (∀ a : A, F a) with hEmpty | hne
  · have hex_emp : ∃ a₀ : A, IsEmpty (F a₀) := by
      by_contra! hne_all
      exact hEmpty.false (fun a ↦ Classical.arbitrary (F a))
    obtain ⟨a₀, ha₀⟩ := hex_emp
    let Γ : Set A := insert a₀ B
    have hEmpΓ : IsEmpty (∀ g : Γ, F g.1) :=
      ⟨fun w ↦ ha₀.false (w ⟨a₀, Set.mem_insert a₀ B⟩)⟩
    refine ⟨Γ, Set.subset_insert a₀ B, hB.insert a₀, fun _ _ ↦ ?_⟩
    exact ⟨⟨⟨fun w ↦ False.elim (hEmpΓ.false w), continuous_of_discreteTopology⟩,
      fun x ↦ False.elim (hEmpty.false x)⟩,
      ⟨⟨fun w ↦ False.elim (hEmpΓ.false w), continuous_of_discreteTopology⟩,
      fun x ↦ False.elim (hEmpty.false x)⟩⟩
  · have _ : ∀ a, Nonempty (F a) := fun a ↦ ⟨(Classical.arbitrary (∀ a, F a)) a⟩
    obtain ⟨Γ₁, hBΓ₁, hΓ₁cnt, hΓ₁_fwd⟩ :=
      exists_countable_forward_factor_of_isLindelof hK hB
    have hKinv : IsLindelof (Homeomorph.symm '' K) :=
      hK.image Homeomorph.continuous_symm_bilateral
    obtain ⟨Γ₂, hBΓ₂, hΓ₂cnt, hΓ₂_bwd⟩ :=
      exists_countable_forward_factor_of_isLindelof hKinv hB
    let Γ : Set A := Γ₁ ∪ Γ₂
    refine ⟨Γ, hBΓ₁.trans Set.subset_union_left, hΓ₁cnt.union hΓ₂cnt, fun f hfK ↦ ?_⟩
    have hπ_cont : Continuous (Γ.domRestrict : (∀ a, F a) → ∀ g : Γ, F g.1) :=
      Pi.continuous_domRestrict Γ
    have hπ_surj := surjective_domRestrict_of_nonempty (F := F) Γ
    refine ⟨?_, ?_⟩
    · obtain ⟨φ, hφ⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj
        ⟨fun x ↦ B.domRestrict (f x), (Pi.continuous_domRestrict B).comp f.continuous⟩
        (fun x₁ x₂ hx ↦ hΓ₁_fwd f hfK x₁ x₂ (funext fun ⟨g, hg⟩ ↦ congr_fun hx ⟨g, Or.inl hg⟩))
      exact ⟨φ, fun x ↦ (hφ x).symm⟩
    · obtain ⟨ψ, hψ⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj
        ⟨fun x ↦ B.domRestrict (f.symm x), (Pi.continuous_domRestrict B).comp f.symm.continuous⟩
        (fun x₁ x₂ hx ↦ hΓ₂_bwd f.symm ⟨f, hfK, rfl⟩ x₁ x₂
          (funext fun ⟨g, hg⟩ ↦ congr_fun hx ⟨g, Or.inr hg⟩))
      exact ⟨ψ, fun x ↦ (hψ x).symm⟩

/-- **Claim 2 (``)**: For every Lindelöf subset $K \subseteq (X \simeqₜ X)$ and countable
coordinate set $B \subseteq A$, there exists a countable set $\Lambda \supseteq B$ such that every
$f \in K$ restricts to a homeomorphism $f_\Lambda \in \mathcal{H}(X_\Lambda)$ satisfying
$\pi_\Lambda \circ f = f_\Lambda \circ \pi_\Lambda$. -/
theorem exists_countable_admissible_homeomorph_of_isLindelof {A : Type u} {F : A → Type v}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)]
    {K : Set ((∀ a, F a) ≃ₜ (∀ a, F a))} (hK : IsLindelof K)
    {B : Set A} (hB : B.Countable) :
    ∃ Λ : Set A, B ⊆ Λ ∧ Λ.Countable ∧
      ∀ f ∈ K, ∃ fΛ : (∀ l : Λ, F l.1) ≃ₜ (∀ l : Λ, F l.1),
        ∀ x : ∀ a, F a, Λ.domRestrict (f x) = fΛ (Λ.domRestrict x) := by
  classical
  rcases isEmpty_or_nonempty (∀ a : A, F a) with hEmpty | hne
  · refine ⟨B, Subset.rfl, hB, fun _ _ ↦ ⟨Homeomorph.refl _, fun x ↦ False.elim (hEmpty.false x)⟩⟩
  · have _ : ∀ a, Nonempty (F a) := fun a ↦ ⟨(Classical.arbitrary (∀ a, F a)) a⟩
    let step : {S : Set A // S.Countable} → {S : Set A // S.Countable} := fun S ↦
      let h := exists_countable_factor_pair_of_isLindelof hK S.2
      ⟨h.choose, h.choose_spec.2.1⟩
    let Bn : ℕ → {S : Set A // S.Countable} := Nat.rec ⟨B, hB⟩ fun _ S ↦ step S
    have hBn_fac : ∀ (n : ℕ) (f : (∀ a, F a) ≃ₜ (∀ a, F a)), f ∈ K →
        (∃ φ : C(∀ g : (Bn (n + 1)).1, F g.1, ∀ b : (Bn n).1, F b.1),
          ∀ x, (Bn n).1.domRestrict (f x) = φ ((Bn (n + 1)).1.domRestrict x)) ∧
        (∃ ψ : C(∀ g : (Bn (n + 1)).1, F g.1, ∀ b : (Bn n).1, F b.1),
          ∀ x, (Bn n).1.domRestrict (f.symm x) = ψ ((Bn (n + 1)).1.domRestrict x)) :=
      fun n f hfK ↦
        (exists_countable_factor_pair_of_isLindelof hK (Bn n).2).choose_spec.2.2 f hfK
    let Λ : Set A := ⋃ n : ℕ, (Bn n).1
    refine ⟨Λ, Set.subset_iUnion (fun n ↦ (Bn n).1) 0,
      Set.countable_iUnion fun n ↦ (Bn n).2, fun f hfK ↦ ?_⟩
    have hfib_fwd : ∀ x₁ x₂ : ∀ a, F a, Λ.domRestrict x₁ = Λ.domRestrict x₂ →
        Λ.domRestrict (f x₁) = Λ.domRestrict (f x₂) := by
      intro x₁ x₂ hx
      funext ⟨a, ha⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      obtain ⟨φ, hφ⟩ := (hBn_fac n f hfK).1
      have hres : (Bn (n + 1)).1.domRestrict x₁ = (Bn (n + 1)).1.domRestrict x₂ :=
        funext fun ⟨c, hc⟩ ↦ congr_fun hx ⟨c, Set.mem_iUnion.mpr ⟨n + 1, hc⟩⟩
      have hBn_eq : (Bn n).1.domRestrict (f x₁) = (Bn n).1.domRestrict (f x₂) := by
        rw [hφ x₁, hφ x₂, hres]
      exact congr_fun hBn_eq ⟨a, hn⟩
    have hfib_bwd : ∀ x₁ x₂ : ∀ a, F a, Λ.domRestrict x₁ = Λ.domRestrict x₂ →
        Λ.domRestrict (f.symm x₁) = Λ.domRestrict (f.symm x₂) := by
      intro x₁ x₂ hx
      funext ⟨a, ha⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
      obtain ⟨ψ, hψ⟩ := (hBn_fac n f hfK).2
      have hres : (Bn (n + 1)).1.domRestrict x₁ = (Bn (n + 1)).1.domRestrict x₂ :=
        funext fun ⟨c, hc⟩ ↦ congr_fun hx ⟨c, Set.mem_iUnion.mpr ⟨n + 1, hc⟩⟩
      have hBn_eq : (Bn n).1.domRestrict (f.symm x₁) = (Bn n).1.domRestrict (f.symm x₂) := by
        rw [hψ x₁, hψ x₂, hres]
      exact congr_fun hBn_eq ⟨a, hn⟩
    have hπ_cont : Continuous (Λ.domRestrict : (∀ a, F a) → ∀ l : Λ, F l.1) :=
      Pi.continuous_domRestrict Λ
    have hπ_surj := surjective_domRestrict_of_nonempty (F := F) Λ
    obtain ⟨fΛ, hfΛ⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj
      ⟨fun x ↦ Λ.domRestrict (f x), hπ_cont.comp f.continuous⟩ hfib_fwd
    obtain ⟨gΛ, hgΛ⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj
      ⟨fun x ↦ Λ.domRestrict (f.symm x), hπ_cont.comp f.symm.continuous⟩ hfib_bwd
    have hfΛ' (x : ∀ a, F a) : fΛ (Λ.domRestrict x) = Λ.domRestrict (f x) := hfΛ x
    have hgΛ' (x : ∀ a, F a) : gΛ (Λ.domRestrict x) = Λ.domRestrict (f.symm x) := hgΛ x
    refine ⟨⟨⟨fΛ, gΛ, fun z ↦ ?_, fun z ↦ ?_⟩, fΛ.continuous, gΛ.continuous⟩,
      fun x ↦ (hfΛ' x).symm⟩
    · obtain ⟨x, rfl⟩ := hπ_surj z
      rw [hfΛ' x, hgΛ' (f x), f.symm_apply_apply]
    · obtain ⟨x, rfl⟩ := hπ_surj z
      rw [hgΛ' x, hfΛ' (f.symm x), f.apply_symm_apply]

private lemma isHomeoAdmissible_single_iUnion {A : Type u} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    [∀ a, Nonempty (F a)] (f : (∀ a, F a) ≃ₜ (∀ a, F a))
    {ι : Type*} (S : ι → Set A)
    (hS : ∀ i : ι, ∃ fi : (∀ s : S i, F s.1) ≃ₜ (∀ s : S i, F s.1),
      ∀ x : ∀ a, F a, (S i).domRestrict (f x) = fi ((S i).domRestrict x)) :
    ∃ fU : (∀ s : ↥(⋃ i, S i), F s.1) ≃ₜ (∀ s : ↥(⋃ i, S i), F s.1),
      ∀ x : ∀ a, F a, (⋃ i, S i).domRestrict (f x) = fU ((⋃ i, S i).domRestrict x) := by
  let U : Set A := ⋃ i, S i
  have hfib_fwd : ∀ x₁ x₂ : ∀ a, F a, U.domRestrict x₁ = U.domRestrict x₂ →
      U.domRestrict (f x₁) = U.domRestrict (f x₂) := by
    intro x₁ x₂ hx
    funext ⟨a, ha⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨fi, hfi⟩ := hS i
    have hx_i : (S i).domRestrict x₁ = (S i).domRestrict x₂ :=
      funext fun ⟨b, hb⟩ ↦ congr_fun hx ⟨b, Set.mem_iUnion.mpr ⟨i, hb⟩⟩
    have hfx_i : (S i).domRestrict (f x₁) = (S i).domRestrict (f x₂) := by
      rw [hfi x₁, hfi x₂, hx_i]
    exact congr_fun hfx_i ⟨a, hi⟩
  have hfib_bwd : ∀ x₁ x₂ : ∀ a, F a, U.domRestrict x₁ = U.domRestrict x₂ →
      U.domRestrict (f.symm x₁) = U.domRestrict (f.symm x₂) := by
    intro x₁ x₂ hx
    funext ⟨a, ha⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨fi, hfi⟩ := hS i
    have hfi_symm (x : ∀ a, F a) :
        (S i).domRestrict (f.symm x) = fi.symm ((S i).domRestrict x) := by
      apply fi.injective
      rw [fi.apply_symm_apply, ← hfi (f.symm x), f.apply_symm_apply]
    have hx_i : (S i).domRestrict x₁ = (S i).domRestrict x₂ :=
      funext fun ⟨b, hb⟩ ↦ congr_fun hx ⟨b, Set.mem_iUnion.mpr ⟨i, hb⟩⟩
    have hfx_i : (S i).domRestrict (f.symm x₁) = (S i).domRestrict (f.symm x₂) := by
      rw [hfi_symm x₁, hfi_symm x₂, hx_i]
    exact congr_fun hfx_i ⟨a, hi⟩
  have hπ_cont : Continuous (U.domRestrict : (∀ a, F a) → ∀ s : U, F s.1) :=
    Pi.continuous_domRestrict U
  have hπ_surj := surjective_domRestrict_of_nonempty (F := F) U
  obtain ⟨fU, hfU⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj
    ⟨fun x ↦ U.domRestrict (f x), hπ_cont.comp f.continuous⟩ hfib_fwd
  obtain ⟨gU, hgU⟩ := exists_factor_of_compact_t2 hπ_cont hπ_surj
    ⟨fun x ↦ U.domRestrict (f.symm x), hπ_cont.comp f.symm.continuous⟩ hfib_bwd
  have hfU' (x : ∀ a, F a) : fU (U.domRestrict x) = U.domRestrict (f x) := hfU x
  have hgU' (x : ∀ a, F a) : gU (U.domRestrict x) = U.domRestrict (f.symm x) := hgU x
  refine ⟨⟨⟨fU, gU, fun z ↦ ?_, fun z ↦ ?_⟩, fU.continuous, gU.continuous⟩,
    fun x ↦ (hfU' x).symm⟩
  · obtain ⟨x, rfl⟩ := hπ_surj z; rw [hfU' x, hgU' (f x), f.symm_apply_apply]
  · obtain ⟨x, rfl⟩ := hπ_surj z; rw [hgU' x, hfU' (f.symm x), f.apply_symm_apply]

/-- Uncountable-index form of **Proposition 3.1 (``)**: every Lindelöf subset
$K \subseteq (X \simeqₜ X)$ of homeomorphisms on a compact metric product $X = \prod_{a \in A} F_a$
with $\aleph_0 < \#A$ admits a continuous increasing well-ordered cover
$\{A(\alpha) : \alpha \in \omega(\tau)\}$ starting at a countable set $A(0)$, with countable
increments $A(\alpha + 1) \setminus A(\alpha)$, limit continuity, and every $f \in K$ restricting
to a homeomorphism $f_\alpha \in \mathcal{H}(X_{A(\alpha)})$. -/
theorem exists_transfinite_family_homeomorph_of_isLindelof_uncountable {A : Type u}
    {F : A → Type v} [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)]
    {K : Set ((∀ a, F a) ≃ₜ (∀ a, F a))} (hK : IsLindelof K) (hunc : Cardinal.aleph0 < #A) :
    ∃ A_seq : (#A).ord.ToType → Set A,
      (⋃ α : (#A).ord.ToType, A_seq α) = Set.univ ∧
      Monotone A_seq ∧
      (A_seq (Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr
        (Cardinal.aleph0_pos.trans hunc)⟩)).Countable ∧
      (∀ α : (#A).ord.ToType, (A_seq (Order.succ α) \ A_seq α).Countable) ∧
      (∀ α : (#A).ord.ToType,
        (α ≠ Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hunc)⟩ ∧
          ∀ β, Order.succ β ≠ α) →
        A_seq α = ⋃ γ : Set.Iio α, A_seq γ.1) ∧
      (∀ α : (#A).ord.ToType, ∀ f ∈ K,
        ∃ fα : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1),
          ∀ x : ∀ a, F a, (A_seq α).domRestrict (f x) = fα ((A_seq α).domRestrict x)) := by
  classical
  let τ : Cardinal.{u} := #A
  let I : Type u := τ.ord.ToType
  have hτ_pos : 0 < τ := Cardinal.aleph0_pos.trans hunc
  have hord_pos : 0 < τ.ord := Cardinal.ord_pos.mpr hτ_pos
  let α₀ : I := Ordinal.ToType.mk ⟨0, hord_pos⟩
  have hα₀_le : ∀ α : I, α₀ ≤ α := fun α ↦ by
    rw [← Ordinal.ToType.mk.apply_symm_apply α]
    exact Ordinal.ToType.mk.le_iff_le.mpr (Subtype.mk_le_mk.mpr bot_le)
  have hlt_succ : ∀ α : I, α < Order.succ α := fun α ↦ by
    have hsucc_lt : Order.succ (Ordinal.ToType.mk.symm α).1 < τ.ord :=
      (Cardinal.isSuccLimit_ord hunc.le).succ_lt (Ordinal.ToType.mk.symm α).2
    let β : I := Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm α).1, hsucc_lt⟩
    have hαβ : α < β := by
      rw [← Ordinal.ToType.mk.apply_symm_apply α]
      exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ _))
    exact Order.lt_succ_of_not_isMax (not_isMax_of_lt hαβ)
  have hI_card : #I = τ := (Cardinal.mk_toType τ.ord).trans (Cardinal.card_ord τ)
  obtain ⟨eA⟩ := Cardinal.eq.mp hI_card
  have hΛ_ex : ∀ α : I, ∃ Λ : Set A,
      eA α ∈ Λ ∧ Λ.Countable ∧
      ∀ f ∈ K, ∃ fΛ : (∀ l : Λ, F l.1) ≃ₜ (∀ l : Λ, F l.1),
        ∀ x : ∀ a, F a, Λ.domRestrict (f x) = fΛ (Λ.domRestrict x) := fun α ↦ by
    obtain ⟨Λ, hsub, hcnt, hadm⟩ :=
      exists_countable_admissible_homeomorph_of_isLindelof hK (Set.countable_singleton (eA α))
    exact ⟨Λ, hsub rfl, hcnt, hadm⟩
  choose Λ heA_mem hΛ_cnt hΛ_adm using hΛ_ex
  let step : ∀ α : I, (∀ γ : I, γ < α → Set A) → Set A := fun α rec ↦
    if α = α₀ then Λ α₀
    else if hsucc : ∃ β : I, Order.succ β = α then
      rec hsucc.choose (by
        have hlt := hlt_succ hsucc.choose
        rwa [hsucc.choose_spec] at hlt) ∪
        Λ hsucc.choose ∪ Λ α
    else ⋃ γ : Set.Iio α, rec γ.1 γ.2
  let A_seq : I → Set A := wellFounded_lt.fix step
  have hA_fix (α : I) : A_seq α = step α (fun γ _ ↦ A_seq γ) :=
    WellFounded.fix_eq wellFounded_lt step α
  have hA_zero : A_seq α₀ = Λ α₀ := by
    rw [hA_fix α₀]
    exact ite_eq_left rfl
  have hA_succ (β : I) : A_seq (Order.succ β) = A_seq β ∪ Λ β ∪ Λ (Order.succ β) := by
    have hne0 : Order.succ β ≠ α₀ := fun h ↦
      not_lt_of_ge (hα₀_le β) (h ▸ hlt_succ β)
    have hsucc : ∃ γ : I, Order.succ γ = Order.succ β := ⟨β, rfl⟩
    rw [hA_fix (Order.succ β)]
    simp only [step, hne0, ↓reduceDIte, ↓reduceIte, hsucc]
    have hch : hsucc.choose = β := by
      have h1 : Order.succ hsucc.choose = Order.succ β := hsucc.choose_spec
      rcases lt_trichotomy hsucc.choose β with hlt | heq | hgt
      · exfalso
        have hle : Order.succ hsucc.choose ≤ β := Order.succ_le_of_lt hlt
        exact not_lt_of_ge ((le_of_eq h1.symm).trans hle) (hlt_succ β)
      · exact heq
      · exfalso
        have hle : Order.succ β ≤ hsucc.choose := Order.succ_le_of_lt hgt
        exact not_lt_of_ge ((le_of_eq h1).trans hle) (hlt_succ hsucc.choose)
    have hA_eq : A_seq hsucc.choose = A_seq β := congrArg A_seq hch
    have hΛ_eq : Λ hsucc.choose = Λ β := congrArg Λ hch
    rw [hA_eq, hΛ_eq]
  have hA_lim (α : I) (hlim : α ≠ α₀ ∧ ∀ β : I, Order.succ β ≠ α) :
      A_seq α = ⋃ γ : Set.Iio α, A_seq γ.1 := by
    rw [hA_fix α]
    have hnot : ¬ ∃ β : I, Order.succ β = α := fun ⟨β, hβ⟩ ↦ hlim.2 β hβ
    simp only [step, hlim.1, ↓reduceIte, hnot, ↓reduceDIte]
  have hA_mono : Monotone A_seq := by
    suffices h : ∀ α γ : I, γ ≤ α → A_seq γ ⊆ A_seq α from fun γ α hγα ↦ h α γ hγα
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro γ hγα
      rcases eq_or_lt_of_le hγα with rfl | hlt
      · exact Subset.rfl
      · by_cases hα0 : α = α₀
        · exact False.elim (not_lt_of_ge (hα₀_le γ) (hα0 ▸ hlt))
        · by_cases hsucc : ∃ β : I, Order.succ β = α
          · obtain ⟨β, rfl⟩ := hsucc
            have hγβ : γ ≤ β := Order.le_of_lt_succ hlt
            refine Set.Subset.trans (ih β (hlt_succ β) γ hγβ) ?_
            rw [hA_succ β]
            exact Set.subset_union_left.trans Set.subset_union_left
          · rw [hA_lim α ⟨hα0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩]
            exact Set.subset_iUnion (fun x : Set.Iio α ↦ A_seq x.1) ⟨γ, hlt⟩
  have hA_cov : (⋃ α : I, A_seq α) = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ ?_
    let γ : I := eA.symm a
    have ha_mem : a ∈ A_seq (Order.succ γ) := by
      rw [hA_succ γ]
      exact Or.inl (Or.inr (by simpa [γ] using heA_mem γ))
    exact Set.mem_iUnion.mpr ⟨Order.succ γ, ha_mem⟩
  have hA_adm (α : I) : ∀ f ∈ K,
      ∃ fα : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1),
        ∀ x : ∀ a, F a, (A_seq α).domRestrict (f x) = fα ((A_seq α).domRestrict x) := by
    rcases isEmpty_or_nonempty (∀ a : A, F a) with hEmpty | hne
    · intro _ _
      exact ⟨Homeomorph.refl _, fun x ↦ False.elim (hEmpty.false x)⟩
    · have _ : ∀ a, Nonempty (F a) := fun a ↦ ⟨(Classical.arbitrary (∀ a, F a)) a⟩
      induction α using WellFoundedLT.induction with
      | ind α ih =>
        intro f hfK
        by_cases hα0 : α = α₀
        · subst hα0
          rw [hA_zero]
          exact hΛ_adm α₀ f hfK
        · by_cases hsucc : ∃ β : I, Order.succ β = α
          · obtain ⟨β, rfl⟩ := hsucc
            rw [hA_succ β]
            have heq : A_seq β ∪ Λ β ∪ Λ (Order.succ β) =
                ⋃ i : Fin 3, ![A_seq β, Λ β, Λ (Order.succ β)] i := by
              ext x
              simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ,
                IsEmpty.exists_iff, or_false, Fin.isValue, Matrix.cons_val_zero,
                Matrix.cons_val_succ]
              tauto
            rw [heq]
            refine isHomeoAdmissible_single_iUnion f _ fun i ↦ ?_
            fin_cases i
            · exact ih β (hlt_succ β) f hfK
            · exact hΛ_adm β f hfK
            · exact hΛ_adm (Order.succ β) f hfK
          · rw [hA_lim α ⟨hα0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩]
            exact isHomeoAdmissible_single_iUnion f (fun γ : Set.Iio α ↦ A_seq γ.1)
              fun γ ↦ ih γ.1 γ.2 f hfK
  refine ⟨A_seq, hA_cov, hA_mono, ?_, fun α ↦ ?_, hA_lim, hA_adm⟩
  · rw [hA_zero]
    exact hΛ_cnt α₀
  · rw [hA_succ α]
    have hsub : (A_seq α ∪ Λ α ∪ Λ (Order.succ α)) \ A_seq α ⊆ Λ α ∪ Λ (Order.succ α) := by
      rintro x ⟨(hxA | hx1) | hx2, hxn⟩
      · exact False.elim (hxn hxA)
      · exact Or.inl hx1
      · exact Or.inr hx2
    exact ((hΛ_cnt α).union (hΛ_cnt (Order.succ α))).mono hsub

/-- **Proposition 3.1 (``)**: For any product $X = \prod_{a \in A} F_a$ of compact
metric spaces (with arbitrary index type $A$, countable or uncountable) and any Lindelöf subset
$K \subseteq (X \simeqₜ X)$, $A$ is covered by a family $\{A(\alpha) : \alpha \in \omega(|A|)\}$
such that $A(\alpha)$ is monotone with $A(\alpha + 1) \setminus A(\alpha)$ countable,
$A(\alpha) = \bigcup_{\gamma < \alpha} A(\gamma)$ at every limit ordinal $\alpha$, and every
$f \in K$ restricts to a homeomorphism $f_\alpha \in \mathcal{H}(X_{A(\alpha)})$. -/
theorem exists_transfinite_family_homeomorph_of_isLindelof {A : Type u} {F : A → Type v}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)]
    {K : Set ((∀ a, F a) ≃ₜ (∀ a, F a))} (hK : IsLindelof K) :
    ∃ A_seq : (#A).ord.ToType → Set A,
      (⋃ α : (#A).ord.ToType, A_seq α) = Set.univ ∧
      Monotone A_seq ∧
      (∀ α : (#A).ord.ToType, (A_seq (Order.succ α) \ A_seq α).Countable) ∧
      (∀ α : (#A).ord.ToType,
        ((∃ γ : (#A).ord.ToType, γ < α) ∧
          ∀ β : (#A).ord.ToType, β < α → Order.succ β < α) →
        A_seq α = ⋃ γ : Set.Iio α, A_seq γ.1) ∧
      (∀ α : (#A).ord.ToType, ∀ f ∈ K,
        ∃ fα : (∀ b : A_seq α, F b.1) ≃ₜ (∀ b : A_seq α, F b.1),
          ∀ x : ∀ a, F a, (A_seq α).domRestrict (f x) = fα ((A_seq α).domRestrict x)) := by
  by_cases hcnt : #A ≤ Cardinal.aleph0
  · refine ⟨fun _ ↦ Set.univ, ?_, fun _ _ _ ↦ Subset.rfl,
      fun _ ↦ by simp, fun α ⟨⟨γ₀, hγ₀⟩, _⟩ ↦ ?_, fun _ f _ ↦ ?_⟩
    · rcases isEmpty_or_nonempty A with hEmp | hne
      · exact Set.ext fun a ↦ False.elim (hEmp.false a)
      · have hpos : 0 < (#A).ord :=
          Cardinal.ord_pos.mpr (pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero A))
        let α₀ : (#A).ord.ToType := Ordinal.ToType.mk ⟨0, hpos⟩
        exact Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ⟨α₀, trivial⟩
    · exact (Set.eq_univ_of_forall fun a ↦
        Set.mem_iUnion.mpr ⟨⟨γ₀, hγ₀⟩, trivial⟩).symm
    · let e_univ : (∀ a : A, F a) ≃ₜ (∀ b : (Set.univ : Set A), F b.1) :=
        { toFun := (Set.univ : Set A).domRestrict
          invFun := fun z a ↦ z ⟨a, trivial⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := Pi.continuous_domRestrict Set.univ
          continuous_invFun :=
            continuous_pi fun a ↦ continuous_apply (⟨a, trivial⟩ : (Set.univ : Set A)) }
      exact ⟨(e_univ.symm.trans f).trans e_univ, fun _ ↦ rfl⟩
  · have hunc : Cardinal.aleph0 < #A := lt_of_not_ge hcnt
    obtain ⟨A_seq, hcov, hmono, _, hsucc, hlim, hadm⟩ :=
      exists_transfinite_family_homeomorph_of_isLindelof_uncountable hK hunc
    refine ⟨A_seq, hcov, hmono, hsucc, fun α ⟨⟨γ₀, hγ₀⟩, hsucc_lt⟩ ↦ hlim α ⟨?_, ?_⟩, hadm⟩
    · intro h0
      have hle : Ordinal.ToType.mk
          ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans hunc)⟩ ≤ γ₀ := by
        rw [← Ordinal.ToType.mk.apply_symm_apply γ₀]
        exact Ordinal.ToType.mk.le_iff_le.mpr (Subtype.mk_le_mk.mpr bot_le)
      exact not_lt_of_ge hle (h0 ▸ hγ₀)
    · intro β hβ
      have hlt_β : β < α := by
        have hsucc_ord : Order.succ (Ordinal.ToType.mk.symm β).1 < (#A).ord :=
          (Cardinal.isSuccLimit_ord hunc.le).succ_lt (Ordinal.ToType.mk.symm β).2
        let δ : (#A).ord.ToType :=
          Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm β).1, hsucc_ord⟩
        have hβδ : β < δ := by
          rw [← Ordinal.ToType.mk.apply_symm_apply β]
          exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ _))
        exact hβ ▸ Order.lt_succ_of_not_isMax (not_isMax_of_lt hβδ)
      exact (hsucc_lt β hlt_β).ne hβ

end LindelofFactorization

end Papers.arxiv_2109_07214
