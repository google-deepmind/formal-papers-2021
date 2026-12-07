module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Ahmed Elkelesh, Moustafa
   Ebada, Sebastian Cammerer, Stephan ten Brink, "On the Automorphism Group of Polar Codes",
   arXiv:2101.09679 (v1), https://arxiv.org/abs/2101.09679. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09679.Stabilizer.CycleDecomp

/-!
# Variable-Permutation Stabilizer Theorem and Appendix A Characterization

This module formalizes **Theorem 1** and **Appendix A** of Geiselhart et al.,
*On the Automorphism Group of Polar Codes* (`arXiv:2101.09679v3`):

* The operating index union `operatingUnion π`, the Appendix A equivalence relation
  `sameDegAndResidual π` (`\label{eq:operating interval}`), and the conjugate-shift ("crazy
  paternoster") reachability proof establishing both **Theorem 1**
  (`stabilizer_interval_group_le`, `\label{eq:stabilizer_thm}`) and the Appendix A component-degree
  containment `mem_of_sameComponentDegrees` (`\label{eq:whatweshow}`).
* Exact equality in `\label{eq:whatweshow}` when `|(intervalDisjointDecomp π)| ≤ 1`
  (`sameComponentDegrees_of_sameDegAndResidual_singleton`), together with a concrete `n = 4`
  counterexample (`eq_whatweshow_strict_subset_counterexample`) showing strict containment when
  `|(intervalDisjointDecomp π)| ≥ 2`.

## Main declarations

* `Papers.«arxiv-2101.09679».operatingUnion`,
  `Papers.«arxiv-2101.09679».operatingUnion_eq_biUnion_intervalDisjointDecomp`,
  `Papers.«arxiv-2101.09679».sameDegAndResidual`,
  `Papers.«arxiv-2101.09679».sameDegAndResidual_equivalence`.
* `Papers.«arxiv-2101.09679».stabilizer_interval_group_le`,
  `Papers.«arxiv-2101.09679».mem_of_sameComponentDegrees`,
  `Papers.«arxiv-2101.09679».sameComponentDegrees_of_sameDegAndResidual_singleton`,
  `Papers.«arxiv-2101.09679».eq_whatweshow_strict_subset_counterexample`.

## Source correspondence

* `PolarAutomorphisms.tex` (`\label{eq:stabilizer_thm}`,
  `\label{appx:proof_thm1}`, `\label{eq:operating interval}`, `\label{eq:whatweshow}`).

## Formalization notes

* Appendix A Eq. (`\label{eq:whatweshow}`) writes `=` where the preceding sentence writes
  "contains *all* monomials"; equality holds when `|T(π)| ≤ 1`
  (`sameComponentDegrees_of_sameDegAndResidual_singleton`), whereas strict containment can occur
  when `|T(π)| ≥ 2` (`eq_whatweshow_strict_subset_counterexample`). Theorem 1 relies only on the
  proved containment (`mem_of_sameComponentDegrees`).
-/

public section

open Finset

namespace Papers.arxiv_2101_09679

/-! ### 1. Operating intervals, conjugate-shift reachability, and Theorem 1 -/

section Theorem1AndAppendixA

/-- The operating index set `Ω_π = ⋃_{σ ∈ C(π)} [min(σ), max(σ)]` of `π : Equiv.Perm (Fin n)`
(`\label{eq:operating interval}`). -/
@[expose] def operatingUnion {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  π.cycleFactorsFinset.biUnion permInterval

/-- Definitional formula for `operatingUnion`. -/
theorem operatingUnion_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    operatingUnion π = π.cycleFactorsFinset.biUnion permInterval :=
  rfl

/-- `operatingUnion π` coincides with the union of support intervals over
`intervalDisjointDecomp π`. -/
theorem operatingUnion_eq_biUnion_intervalDisjointDecomp {n : ℕ} (π : Equiv.Perm (Fin n)) :
    operatingUnion π = (intervalDisjointDecomp π).biUnion permInterval :=
  (biUnion_permInterval_intervalDisjointDecomp π).symm

/-- Appendix A equivalence relation `f ~ f'` on monomial supports: equal degree and identical
residual outside `operatingUnion π`. -/
@[expose] def sameDegAndResidual {n : ℕ} (π : Equiv.Perm (Fin n))
    (S T : Finset (Fin n)) : Prop :=
  #S = #T ∧ S \ operatingUnion π = T \ operatingUnion π

/-- Definitional formula for `sameDegAndResidual`. -/
theorem sameDegAndResidual_def {n : ℕ} (π : Equiv.Perm (Fin n)) (S T : Finset (Fin n)) :
    sameDegAndResidual π S T ↔ #S = #T ∧ S \ operatingUnion π = T \ operatingUnion π :=
  Iff.rfl

/-- `sameDegAndResidual π` is an equivalence relation on `Finset (Fin n)`. -/
theorem sameDegAndResidual_equivalence {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Equivalence (sameDegAndResidual π) where
  refl _ := ⟨rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

private def PaternosterStep {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) : Prop :=
  ∃ t : ℤ, (π ^ t) v < (π ^ t) u

private lemma paternoster_single_step {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) {π : Equiv.Perm (Fin n)} (hπ : π ∈ monomialStab I)
    {S : Finset (Fin n)} (hS : S ∈ I) {u v : Fin n} (hu : u ∈ S) (hv : v ∉ S)
    (hstep : PaternosterStep π u v) :
    S.erase u ∪ {v} ∈ I := by
  rcases hstep with ⟨t, hlt⟩
  have hπt : π ^ t ∈ monomialStab I := zpow_mem hπ t
  have hπt_inv : (π ^ t)⁻¹ ∈ monomialStab I := inv_mem hπt
  let U := permMonomial (π ^ t) S
  have hU : U ∈ I := mem_monomialStab_iff.mp hπt S hS
  have huU : (π ^ t) u ∈ U := Finset.mem_image_of_mem _ hu
  have hvU : (π ^ t) v ∉ U := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hwS, hw⟩
    exact hv ((π ^ t).injective hw ▸ hwS)
  have hv_erase : (π ^ t) v ∉ U.erase ((π ^ t) u) := fun hmem ↦
    hvU (Finset.mem_of_mem_erase hmem)
  let U' := U.erase ((π ^ t) u) ∪ {(π ^ t) v}
  have hle : monomialLE U' U := monomialLE_erase_union_singleton huU hv_erase (le_of_lt hlt)
  have hU' : U' ∈ I := hI hU hle
  have hback : permMonomial (π ^ t)⁻¹ U' ∈ I := mem_monomialStab_iff.mp hπt_inv U' hU'
  have heq : permMonomial (π ^ t)⁻¹ U' = S.erase u ∪ {v} := by
    ext x
    simp only [U', U, permMonomial_def, Finset.mem_image, Finset.mem_union, Finset.mem_erase,
      Finset.mem_singleton]
    constructor
    · rintro ⟨y, ⟨hy_ne, w, hwS, rfl⟩ | rfl, rfl⟩
      · left
        refine ⟨fun hwu ↦ hy_ne ?_, ?_⟩
        · simpa using congrArg (π ^ t) hwu
        · simpa using hwS
      · right
        simp
    · rintro (⟨hxu, hxS⟩ | rfl)
      · exact ⟨(π ^ t) x, Or.inl ⟨fun h ↦ hxu ((π ^ t).injective h), x, hxS, rfl⟩, by simp⟩
      · exact ⟨(π ^ t) x, Or.inr rfl, by simp⟩
  rwa [heq] at hback

private lemma paternoster_path_slide {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) {π : Equiv.Perm (Fin n)} (hπ : π ∈ monomialStab I)
    {u v : Fin n} (hreach : Relation.ReflTransGen (PaternosterStep π) u v) :
    ∀ {S : Finset (Fin n)}, S ∈ I → u ∈ S → v ∉ S → S.erase u ∪ {v} ∈ I := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _ hu hv
    exact (hv hu).elim
  | @head a b hab _ ih =>
    intro S hS ha hv
    by_cases hb : b ∈ S
    · by_cases hab_eq : a = b
      · subst hab_eq
        exact ih hS ha hv
      · let S' := S.erase b ∪ {v}
        have hS' : S' ∈ I := ih hS hb hv
        have ha_S' : a ∈ S' := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hab_eq, ha⟩)
        have hb_not_S' : b ∉ S' := by
          simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, ne_eq,
            not_true_eq_false, false_and, false_or]
          rintro rfl
          exact hv hb
        have hstep := paternoster_single_step hI hπ hS' ha_S' hb_not_S' hab
        have heq : S'.erase a ∪ {b} = S.erase a ∪ {v} := by
          ext x
          simp only [S', Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (⟨hxa, ⟨_, hxS⟩ | rfl⟩ | rfl)
            · exact Or.inl ⟨hxa, hxS⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨Ne.symm hab_eq, hb⟩
          · rintro (⟨hxa, hxS⟩ | rfl)
            · by_cases hxb : x = b
              · exact Or.inr hxb
              · exact Or.inl ⟨hxa, Or.inl ⟨hxb, hxS⟩⟩
            · exact Or.inl ⟨fun hva ↦ hv (hva ▸ ha), Or.inr rfl⟩
        rwa [heq] at hstep
    · by_cases hbv_eq : b = v
      · subst hbv_eq
        exact paternoster_single_step hI hπ hS ha hv hab
      · let S' := S.erase a ∪ {b}
        have hS' : S' ∈ I := paternoster_single_step hI hπ hS ha hb hab
        have hb_S' : b ∈ S' := Finset.mem_union_right _ (Finset.mem_singleton_self b)
        have hv_not_S' : v ∉ S' := by
          simp only [S', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hv h.2, Ne.symm hbv_eq⟩
        have hstep := ih hS' hb_S' hv_not_S'
        have heq : S'.erase b ∪ {v} = S.erase a ∪ {v} := by
          ext x
          simp only [S', Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (⟨hxb, ⟨hxa, hxS⟩ | rfl⟩ | rfl)
            · exact Or.inl ⟨hxa, hxS⟩
            · exact (hxb rfl).elim
            · exact Or.inr rfl
          · rintro (⟨hxa, hxS⟩ | rfl)
            · exact Or.inl ⟨fun hxb ↦ hb (hxb ▸ hxS), Or.inl ⟨hxa, hxS⟩⟩
            · exact Or.inr rfl
        rwa [heq] at hstep

private lemma paternoster_of_le {n : ℕ} (π : Equiv.Perm (Fin n)) {x y : Fin n} (hyx : y ≤ x) :
    Relation.ReflTransGen (PaternosterStep π) x y := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨0, by simpa using hlt⟩

private lemma cycleFactor_zpow_mem_and_eq {n : ℕ} {π τ : Equiv.Perm (Fin n)}
    (hτ : τ ∈ π.cycleFactorsFinset) :
    ∀ (t : ℤ) {x : Fin n}, x ∈ τ.support → (τ ^ t) x ∈ τ.support ∧ (π ^ t) x = (τ ^ t) x := by
  have hagree : ∀ y ∈ τ.support, τ y = π y :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).2
  have hstep_pos : ∀ {y : Fin n}, y ∈ τ.support → τ y ∈ τ.support ∧ π y = τ y := fun hy ↦
    ⟨Equiv.Perm.apply_mem_support.mpr hy, (hagree _ hy).symm⟩
  have hstep_neg : ∀ {y : Fin n}, y ∈ τ.support → τ⁻¹ y ∈ τ.support ∧ π⁻¹ y = τ⁻¹ y := by
    intro y hy
    have hτinv_y : τ (τ⁻¹ y) = y := by simp
    have hne : τ (τ⁻¹ y) ≠ τ⁻¹ y := by
      intro heq
      rw [hτinv_y] at heq
      have h1 : τ (τ⁻¹ y) = τ y := congrArg τ heq.symm
      rw [hτinv_y] at h1
      exact Equiv.Perm.mem_support.mp hy h1.symm
    have hsupp : τ⁻¹ y ∈ τ.support := Equiv.Perm.mem_support.mpr hne
    have hpi : π (τ⁻¹ y) = y := by
      rw [← hagree _ hsupp, hτinv_y]
    exact ⟨hsupp, Equiv.Perm.inv_eq_iff_eq.mpr hpi.symm⟩
  have hnat : ∀ (k : ℕ) {x : Fin n}, x ∈ τ.support →
      (τ ^ k) x ∈ τ.support ∧ (π ^ k) x = (τ ^ k) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact ⟨hx, rfl⟩
    | succ k ih =>
      intro x hx
      rcases ih hx with ⟨hsupp_k, heq_k⟩
      rcases hstep_pos hsupp_k with ⟨hsupp_s, heq_s⟩
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, heq_k]
      exact ⟨hsupp_s, heq_s⟩
  have hneg : ∀ (k : ℕ) {x : Fin n}, x ∈ τ.support →
      (τ ^ (-(k : ℤ))) x ∈ τ.support ∧ (π ^ (-(k : ℤ))) x = (τ ^ (-(k : ℤ))) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simpa using hx
    | succ k ih =>
      intro x hx
      rcases ih hx with ⟨hsupp_k, heq_k⟩
      rcases hstep_neg hsupp_k with ⟨hsupp_s, heq_s⟩
      have hdecomp : -(↑(k + 1) : ℤ) = -1 + -(k : ℤ) := by omega
      rw [hdecomp, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, heq_k]
      exact ⟨hsupp_s, heq_s⟩
  intro t x hx
  rcases Int.eq_nat_or_neg t with ⟨k, rfl | rfl⟩
  · simpa using hnat k hx
  · exact hneg k hx

private lemma paternoster_permMin_permMax_of_mem_cycleFactorsFinset {n : ℕ}
    {π τ : Equiv.Perm (Fin n)} (hτ : τ ∈ π.cycleFactorsFinset) :
    have hτ_ne : τ ≠ 1 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1.ne_one
    PaternosterStep π (permMin τ hτ_ne) (permMax τ hτ_ne) := by
  have hcyc : τ.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1
  have hτ_ne : τ ≠ 1 := hcyc.ne_one
  let l := permMin τ hτ_ne
  let r := permMax τ hτ_ne
  have hl_supp : l ∈ τ.support := permMin_mem_support τ hτ_ne
  have hr_supp : r ∈ τ.support := permMax_mem_support τ hτ_ne
  have hlr_ne : l ≠ r := by
    intro heq
    have hτl_ne : τ l ≠ l := Equiv.Perm.mem_support.mp hl_supp
    have hτl_supp : τ l ∈ τ.support := Equiv.Perm.apply_mem_support.mpr hl_supp
    have h1 : l ≤ τ l := permMin_le hτ_ne hτl_supp
    have h2 : τ l ≤ r := le_permMax hτ_ne hτl_supp
    rw [← heq] at h2
    exact hτl_ne (le_antisymm h2 h1)
  have hsame : τ.SameCycle r l :=
    hcyc.sameCycle (Equiv.Perm.mem_support.mp hr_supp) (Equiv.Perm.mem_support.mp hl_supp)
  rcases hsame with ⟨t, ht⟩
  rcases cycleFactor_zpow_mem_and_eq hτ t hl_supp with ⟨hπtl_supp, hπtl_eq⟩
  rcases cycleFactor_zpow_mem_and_eq hτ t hr_supp with ⟨_, hπtr_eq⟩
  have hπtr_l : (π ^ t) r = l := hπtr_eq.trans ht
  have hπtl_ne_l : (π ^ t) l ≠ l := fun h ↦
    hlr_ne ((π ^ t).injective (h.trans hπtr_l.symm))
  have hl_le_πtl : l ≤ (π ^ t) l := by
    rw [hπtl_eq]
    exact permMin_le hτ_ne hπtl_supp
  refine ⟨t, ?_⟩
  rw [hπtr_l]
  exact lt_of_le_of_ne hl_le_πtl hπtl_ne_l.symm

private lemma paternoster_of_mem_permInterval_cycleFactor {n : ℕ}
    {π τ : Equiv.Perm (Fin n)} (hτ : τ ∈ π.cycleFactorsFinset) {x y : Fin n}
    (hx : x ∈ permInterval τ) (hy : y ∈ permInterval τ) :
    Relation.ReflTransGen (PaternosterStep π) x y := by
  have hτ_ne : τ ≠ 1 := (permInterval_nonempty_iff τ).mp ⟨x, hx⟩
  rw [permInterval_of_ne_one hτ_ne, Finset.mem_Icc] at hx hy
  have h1 : Relation.ReflTransGen (PaternosterStep π) x (permMin τ hτ_ne) :=
    paternoster_of_le π hx.1
  have h2 : Relation.ReflTransGen (PaternosterStep π) (permMin τ hτ_ne) (permMax τ hτ_ne) :=
    Relation.ReflTransGen.single (paternoster_permMin_permMax_of_mem_cycleFactorsFinset hτ)
  have h3 : Relation.ReflTransGen (PaternosterStep π) (permMax τ hτ_ne) y :=
    paternoster_of_le π hy.2
  exact (h1.trans h2).trans h3

private lemma cycleOverlapEqv_symm_local {n : ℕ} {π σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : Relation.ReflTransGen (cycleOverlapRel π) σ₁ σ₂) :
    Relation.ReflTransGen (cycleOverlapRel π) σ₂ σ₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨hbc.2.1, hbc.1, fun h' ↦ hbc.2.2 h'.symm⟩) ih

private lemma paternoster_of_mem_permInterval_component {n : ℕ}
    {π ρ : Equiv.Perm (Fin n)} (hρ : ρ ∈ intervalDisjointDecomp π) {x y : Fin n}
    (hx : x ∈ permInterval ρ) (hy : y ∈ permInterval ρ) :
    Relation.ReflTransGen (PaternosterStep π) x y := by
  classical
  rcases mem_intervalDisjointDecomp_iff.mp hρ with ⟨σ, hσ, rfl⟩
  rw [permInterval_prodCycleComponent hσ, Finset.mem_biUnion] at hx hy
  rcases hx with ⟨τ₁, hτ₁, hx₁⟩
  rcases hy with ⟨τ₂, hτ₂, hy₂⟩
  have heqv : Relation.ReflTransGen (cycleOverlapRel π) τ₁ τ₂ :=
    Relation.ReflTransGen.trans (cycleOverlapEqv_symm_local (mem_cycleComponent_iff.mp hτ₁).2)
      (mem_cycleComponent_iff.mp hτ₂).2
  have hτ₂_cf : τ₂ ∈ π.cycleFactorsFinset := (mem_cycleComponent_iff.mp hτ₂).1
  clear hτ₁ hτ₂
  induction heqv using Relation.ReflTransGen.head_induction_on generalizing x with
  | refl =>
    exact paternoster_of_mem_permInterval_cycleFactor hτ₂_cf hx₁ hy₂
  | @head α β hab _ ih =>
    have hov := hab.2.2
    rw [isIntervalDisjoint_def, Finset.not_disjoint_iff] at hov
    rcases hov with ⟨z, hzα, hzβ⟩
    exact (paternoster_of_mem_permInterval_cycleFactor hab.1 hx₁ hzα).trans (ih hzβ)

private lemma swap_mem_monomialStab_of_mem_permInterval {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) {π : Equiv.Perm (Fin n)} (hπ : π ∈ monomialStab I)
    {ρ : Equiv.Perm (Fin n)} (hρ : ρ ∈ intervalDisjointDecomp π) {a b : Fin n}
    (ha : a ∈ permInterval ρ) (hb : b ∈ permInterval ρ) :
    Equiv.swap a b ∈ monomialStab I := by
  by_cases hab : a = b
  · subst hab
    rw [Equiv.swap_self]
    exact (monomialStab I).one_mem
  · intro S hS
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · have heq : permMonomial (Equiv.swap a b) S = S := by
          ext x
          simp only [permMonomial_def, Finset.mem_image]
          constructor
          · rintro ⟨y, hyS, rfl⟩
            by_cases hya : y = a
            · simpa [hya] using hbS
            · by_cases hyb : y = b
              · simpa [hyb] using haS
              · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
          · intro hxS
            refine ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self a b x⟩
            by_cases hxa : x = a
            · simpa [hxa] using hbS
            · by_cases hxb : x = b
              · simpa [hxb] using haS
              · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rwa [heq]
      · have heq : permMonomial (Equiv.swap a b) S = S.erase a ∪ {b} := by
          ext x
          simp only [permMonomial_def, Finset.mem_image, Finset.mem_union, Finset.mem_erase,
            Finset.mem_singleton]
          constructor
          · rintro ⟨y, hyS, rfl⟩
            by_cases hya : y = a
            · right; simp [hya]
            · have hyb : y ≠ b := fun h ↦ hbS (h ▸ hyS)
              left
              rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
              exact ⟨hya, hyS⟩
          · rintro (⟨hxa, hxS⟩ | hxb)
            · have hxb' : x ≠ b := fun h ↦ hbS (h ▸ hxS)
              exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxa hxb'⟩
            · rw [hxb]
              exact ⟨a, haS, Equiv.swap_apply_left a b⟩
        rw [heq]
        exact paternoster_path_slide hI hπ
          (paternoster_of_mem_permInterval_component hρ ha hb) hS haS hbS
    · by_cases hbS : b ∈ S
      · have heq : permMonomial (Equiv.swap a b) S = S.erase b ∪ {a} := by
          ext x
          simp only [permMonomial_def, Finset.mem_image, Finset.mem_union, Finset.mem_erase,
            Finset.mem_singleton]
          constructor
          · rintro ⟨y, hyS, rfl⟩
            by_cases hyb : y = b
            · right; simp [hyb]
            · have hya : y ≠ a := fun h ↦ haS (h ▸ hyS)
              left
              rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
              exact ⟨hyb, hyS⟩
          · rintro (⟨hxb, hxS⟩ | hxa)
            · have hxa' : x ≠ a := fun h ↦ haS (h ▸ hxS)
              exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxa' hxb⟩
            · rw [hxa]
              exact ⟨b, hbS, Equiv.swap_apply_right a b⟩
        rw [heq]
        exact paternoster_path_slide hI hπ
          (paternoster_of_mem_permInterval_component hρ hb ha) hS hbS haS
      · have heq : permMonomial (Equiv.swap a b) S = S := by
          ext x
          simp only [permMonomial_def, Finset.mem_image]
          constructor
          · rintro ⟨y, hyS, rfl⟩
            have hya : y ≠ a := fun h ↦ haS (h ▸ hyS)
            have hyb : y ≠ b := fun h ↦ hbS (h ▸ hyS)
            rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
          · intro hxS
            have hxa : x ≠ a := fun h ↦ haS (h ▸ hxS)
            have hxb : x ≠ b := fun h ↦ hbS (h ▸ hxS)
            exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
        rwa [heq]

/-- **Theorem 1** (`\label{eq:stabilizer_thm}`): if `π ∈ monomialStab I` for a decreasing
monomial set `I`, then the join of the interval symmetric subgroups `S([min(ρ), max(ρ)])` over all
interval-disjoint cycle components `ρ ∈ intervalDisjointDecomp π` is contained in
`monomialStab I`. -/
theorem stabilizer_interval_group_le {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) {π : Equiv.Perm (Fin n)} (hπ : π ∈ monomialStab I) :
    (⨆ ρ ∈ intervalDisjointDecomp π, intervalPermSubgroup (permInterval ρ)) ≤ monomialStab I := by
  refine iSup₂_le fun ρ hρ ↦ intervalPermSubgroup_le_of_swap_mem fun a ha b hb ↦ ?_
  exact swap_mem_monomialStab_of_mem_permInterval hI hπ hρ ha hb

private noncomputable def setDiffEquiv {n : ℕ} (A B : Finset (Fin n)) (hcard : #A = #B) :
    ↥(A \ B) ≃ ↥(B \ A) := by
  have hdiff_card : #(A \ B) = #(B \ A) := by
    have h1 : #(A \ B) + #(A ∩ B) = #A := Finset.card_sdiff_add_card_inter A B
    have h2 : #(B \ A) + #(A ∩ B) = #B := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter B A
    omega
  exact Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hdiff_card)

private noncomputable def setDiffSwap {n : ℕ} (A B : Finset (Fin n)) (hcard : #A = #B) :
    Equiv.Perm (Fin n) := by
  classical
  let e := setDiffEquiv A B hcard
  exact
    { toFun := fun x ↦
        if hx : x ∈ A \ B then (e ⟨x, hx⟩).1
        else if hy : x ∈ B \ A then (e.symm ⟨x, hy⟩).1
        else x
      invFun := fun x ↦
        if hx : x ∈ A \ B then (e ⟨x, hx⟩).1
        else if hy : x ∈ B \ A then (e.symm ⟨x, hy⟩).1
        else x
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A \ B
        · have hy : (e ⟨x, hx⟩).1 ∈ B \ A := (e ⟨x, hx⟩).2
          have hnot : (e ⟨x, hx⟩).1 ∉ A \ B := fun h ↦
            (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1
          simp [hx, hy, hnot]
        · by_cases hy : x ∈ B \ A
          · have hx' : (e.symm ⟨x, hy⟩).1 ∈ A \ B := (e.symm ⟨x, hy⟩).2
            simp [hx, hy, hx']
          · simp [hx, hy]
      right_inv := fun x ↦ by
        by_cases hx : x ∈ A \ B
        · have hy : (e ⟨x, hx⟩).1 ∈ B \ A := (e ⟨x, hx⟩).2
          have hnot : (e ⟨x, hx⟩).1 ∉ A \ B := fun h ↦
            (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1
          simp [hx, hy, hnot]
        · by_cases hy : x ∈ B \ A
          · have hx' : (e.symm ⟨x, hy⟩).1 ∈ A \ B := (e.symm ⟨x, hy⟩).2
            simp [hx, hy, hx']
          · simp [hx, hy] }

private lemma setDiffSwap_apply_of_mem {n : ℕ} (A B : Finset (Fin n)) (hcard : #A = #B)
    {x : Fin n} (hx : x ∈ A \ B) :
    setDiffSwap A B hcard x = (setDiffEquiv A B hcard ⟨x, hx⟩).1 := by
  dsimp [setDiffSwap]
  split_ifs
  rfl

private lemma setDiffSwap_apply_of_notMem {n : ℕ} (A B : Finset (Fin n)) (hcard : #A = #B)
    {x : Fin n} (hxAB : x ∉ A \ B) (hxBA : x ∉ B \ A) :
    setDiffSwap A B hcard x = x := by
  dsimp [setDiffSwap]
  split_ifs
  rfl

private lemma setDiffSwap_mem_intervalPermSubgroup {n : ℕ} {A B Ω' : Finset (Fin n)}
    (hA : A ⊆ Ω') (hB : B ⊆ Ω') (hcard : #A = #B) :
    setDiffSwap A B hcard ∈ intervalPermSubgroup Ω' := by
  intro i hi
  have hiA : i ∉ A \ B := fun h ↦ hi (hA (Finset.mem_sdiff.mp h).1)
  have hiB : i ∉ B \ A := fun h ↦ hi (hB (Finset.mem_sdiff.mp h).1)
  exact setDiffSwap_apply_of_notMem A B hcard hiA hiB

private lemma image_setDiffSwap {n : ℕ} {A B : Finset (Fin n)} (hcard : #A = #B) :
    A.image (setDiffSwap A B hcard) = B := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    by_cases hxAB : x ∈ A \ B
    · rw [setDiffSwap_apply_of_mem A B hcard hxAB]
      exact (Finset.mem_sdiff.mp ((setDiffEquiv A B hcard ⟨x, hxAB⟩).2)).1
    · have hxB : x ∈ B := by
        by_contra hnot
        exact hxAB (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
      have hxBA : x ∉ B \ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hxA
      rw [setDiffSwap_apply_of_notMem A B hcard hxAB hxBA]
      exact hxB
  · intro hyB
    by_cases hyA : y ∈ A
    · refine ⟨y, hyA, ?_⟩
      have hyAB : y ∉ A \ B := fun h ↦ (Finset.mem_sdiff.mp h).2 hyB
      have hyBA : y ∉ B \ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hyA
      exact setDiffSwap_apply_of_notMem A B hcard hyAB hyBA
    · have hyBA : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hyB, hyA⟩
      let x := (setDiffEquiv A B hcard).symm ⟨y, hyBA⟩
      have hxAB : x.1 ∈ A \ B := x.2
      refine ⟨x.1, (Finset.mem_sdiff.mp hxAB).1, ?_⟩
      rw [setDiffSwap_apply_of_mem A B hcard hxAB]
      have hxx : (⟨x.1, hxAB⟩ : ↥(A \ B)) = (setDiffEquiv A B hcard).symm ⟨y, hyBA⟩ :=
        Subtype.ext rfl
      rw [hxx, (setDiffEquiv A B hcard).apply_symm_apply]

/-- Appendix A containment (`\label{eq:whatweshow}`): if `I` is a decreasing monomial set,
`π ∈ monomialStab I`, and `S ∈ I`, then any monomial support `T` sharing the residual
`S \ operatingUnion π` and having the same degree as `S` inside every component interval
`permInterval ρ` (`ρ ∈ intervalDisjointDecomp π`) belongs to `I` and satisfies
`sameDegAndResidual π S T`. -/
theorem mem_of_sameComponentDegrees {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) {π : Equiv.Perm (Fin n)} (hπ : π ∈ monomialStab I)
    {S T : Finset (Fin n)} (hS : S ∈ I)
    (hres : T \ operatingUnion π = S \ operatingUnion π)
    (hdeg : ∀ ρ ∈ intervalDisjointDecomp π, #(T ∩ permInterval ρ) = #(S ∩ permInterval ρ)) :
    T ∈ I ∧ sameDegAndResidual π S T := by
  classical
  let localPerm : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun ρ ↦
    if hρ : ρ ∈ intervalDisjointDecomp π then
      setDiffSwap (S ∩ permInterval ρ) (T ∩ permInterval ρ) (hdeg ρ hρ).symm
    else 1
  have hlocal_mem : ∀ ρ ∈ intervalDisjointDecomp π,
      localPerm ρ ∈ intervalPermSubgroup (permInterval ρ) := by
    intro ρ hρ
    dsimp [localPerm]
    split_ifs
    exact setDiffSwap_mem_intervalPermSubgroup
      Finset.inter_subset_right Finset.inter_subset_right _
  have hlocal_pres : ∀ {ρ : Equiv.Perm (Fin n)}, ρ ∈ intervalDisjointDecomp π →
      ∀ {y : Fin n}, y ∈ permInterval ρ → localPerm ρ y ∈ permInterval ρ := by
    intro ρ hρ y hy
    by_contra hnot
    have hfix : (localPerm ρ)⁻¹ (localPerm ρ y) = localPerm ρ y :=
      inv_mem (hlocal_mem ρ hρ) (localPerm ρ y) hnot
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hfix
    exact hnot (hfix ▸ hy)
  have hcomm : (intervalDisjointDecomp π : Set (Equiv.Perm (Fin n))).Pairwise
      (Function.onFun Commute localPerm) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hne
    have hdisj := intervalDisjointDecomp_pairwise_intervalDisjoint π ρ₁ hρ₁ ρ₂ hρ₂ hne
    refine (Equiv.Perm.disjoint_iff_disjoint_support.mpr ?_).commute
    exact hdisj.mono
      (mem_intervalPermSubgroup_iff_support_subset.mp (hlocal_mem ρ₁ hρ₁))
      (mem_intervalPermSubgroup_iff_support_subset.mp (hlocal_mem ρ₂ hρ₂))
  let σ : Equiv.Perm (Fin n) := (intervalDisjointDecomp π).noncommProd localPerm hcomm
  have hσ_mem_join :
      σ ∈ ⨆ ρ ∈ intervalDisjointDecomp π, intervalPermSubgroup (permInterval ρ) := by
    have hsub : ∀ (E : Finset (Equiv.Perm (Fin n))) (hED : E ⊆ intervalDisjointDecomp π)
        (hc : (E : Set (Equiv.Perm (Fin n))).Pairwise (Function.onFun Commute localPerm)),
        E.noncommProd localPerm hc ∈
          ⨆ ρ ∈ intervalDisjointDecomp π, intervalPermSubgroup (permInterval ρ) := by
      intro E
      induction E using Finset.cons_induction_on with
      | empty =>
        intro _ _
        rw [Finset.noncommProd_empty]
        exact Subgroup.one_mem _
      | cons ρ E' hρE' ih =>
        intro hED hc
        rw [Finset.noncommProd_cons]
        have hρD : ρ ∈ intervalDisjointDecomp π := hED (Finset.mem_cons_self ρ E')
        have h1 : localPerm ρ ∈
            ⨆ ρ' ∈ intervalDisjointDecomp π, intervalPermSubgroup (permInterval ρ') :=
          le_iSup₂ (f := fun ρ' _ ↦ intervalPermSubgroup (permInterval ρ')) ρ hρD
            (hlocal_mem ρ hρD)
        exact Subgroup.mul_mem _ h1
          (ih ((Finset.subset_cons hρE').trans hED) (hc.mono (Finset.subset_cons hρE')))
    exact hsub (intervalDisjointDecomp π) (Finset.Subset.refl _) hcomm
  have hσ_stab : σ ∈ monomialStab I := stabilizer_interval_group_le hI hπ hσ_mem_join
  have hσ_outside : ∀ i ∉ operatingUnion π, σ i = i := by
    intro i hi
    rw [operatingUnion_eq_biUnion_intervalDisjointDecomp, Finset.mem_biUnion, not_exists] at hi
    have hprod_fix : ∀ (E : Finset (Equiv.Perm (Fin n))) (hED : E ⊆ intervalDisjointDecomp π)
        (hc : (E : Set (Equiv.Perm (Fin n))).Pairwise (Function.onFun Commute localPerm)),
        (E.noncommProd localPerm hc) i = i := by
      intro E
      induction E using Finset.cons_induction_on with
      | empty =>
        intro _ _
        simp
      | cons ρ E' hρE' ih =>
        intro hED hc
        rw [Finset.noncommProd_cons, Equiv.Perm.mul_apply,
          ih ((Finset.subset_cons hρE').trans hED) (hc.mono (Finset.subset_cons hρE'))]
        have hρD : ρ ∈ intervalDisjointDecomp π := hED (Finset.mem_cons_self ρ E')
        exact hlocal_mem ρ hρD i fun hiρ ↦ hi ρ ⟨hρD, hiρ⟩
    exact hprod_fix (intervalDisjointDecomp π) (Finset.Subset.refl _) hcomm
  have hσ_on_comp : ∀ {ρ : Equiv.Perm (Fin n)}, ρ ∈ intervalDisjointDecomp π →
      ∀ {i : Fin n}, i ∈ permInterval ρ → σ i = localPerm ρ i := by
    intro ρ hρ i hi
    have hprod_eq : ∀ (E : Finset (Equiv.Perm (Fin n))) (hED : E ⊆ intervalDisjointDecomp π)
        (hc : (E : Set (Equiv.Perm (Fin n))).Pairwise (Function.onFun Commute localPerm)),
        (E.noncommProd localPerm hc) i = if ρ ∈ E then localPerm ρ i else i := by
      intro E
      induction E using Finset.cons_induction_on with
      | empty =>
        intro _ _
        simp
      | cons ρ' E' hρ'E' ih =>
        intro hED hc
        have hρ'D : ρ' ∈ intervalDisjointDecomp π := hED (Finset.mem_cons_self ρ' E')
        have hih := ih ((Finset.subset_cons hρ'E').trans hED) (hc.mono (Finset.subset_cons hρ'E'))
        rw [Finset.noncommProd_cons, Equiv.Perm.mul_apply, hih]
        by_cases hρ_eq : ρ = ρ'
        · subst hρ_eq
          simp [hρ'E']
        · have hdisj := intervalDisjointDecomp_pairwise_intervalDisjoint π ρ hρ ρ' hρ'D hρ_eq
          have hi_not_ρ' : i ∉ permInterval ρ' := Finset.disjoint_left.mp hdisj hi
          have hfix_i : localPerm ρ' i = i := hlocal_mem ρ' hρ'D i hi_not_ρ'
          by_cases hρE' : ρ ∈ E'
          · have hloc_not_ρ' : localPerm ρ i ∉ permInterval ρ' :=
              Finset.disjoint_left.mp hdisj (hlocal_pres hρ hi)
            simp [hρE', hlocal_mem ρ' hρ'D (localPerm ρ i) hloc_not_ρ']
          · simp [hρE', hρ_eq, hfix_i]
    simpa [hρ] using hprod_eq (intervalDisjointDecomp π) (Finset.Subset.refl _) hcomm
  have himg_eq : permMonomial σ S = T := by
    ext x
    simp only [permMonomial_def, Finset.mem_image]
    by_cases hx_op : x ∈ operatingUnion π
    · rw [operatingUnion_eq_biUnion_intervalDisjointDecomp, Finset.mem_biUnion] at hx_op
      rcases hx_op with ⟨ρ, hρ, hxρ⟩
      have himg_ρ : (S ∩ permInterval ρ).image (localPerm ρ) = T ∩ permInterval ρ := by
        dsimp [localPerm]
        split_ifs
        exact image_setDiffSwap _
      constructor
      · rintro ⟨y, hyS, rfl⟩
        by_cases hyρ : y ∈ permInterval ρ
        · rw [hσ_on_comp hρ hyρ]
          have hmem : localPerm ρ y ∈ T ∩ permInterval ρ :=
            himg_ρ ▸ Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hyS, hyρ⟩)
          exact (Finset.mem_inter.mp hmem).1
        · exfalso
          by_cases hy_op : y ∈ operatingUnion π
          · rw [operatingUnion_eq_biUnion_intervalDisjointDecomp, Finset.mem_biUnion] at hy_op
            rcases hy_op with ⟨ρ', hρ', hyρ'⟩
            have hne : ρ' ≠ ρ := fun h ↦ hyρ (h ▸ hyρ')
            have hdisj := intervalDisjointDecomp_pairwise_intervalDisjoint π ρ' hρ' ρ hρ hne
            have hσy_mem : σ y ∈ permInterval ρ' := by
              rw [hσ_on_comp hρ' hyρ']
              exact hlocal_pres hρ' hyρ'
            exact Finset.disjoint_left.mp hdisj hσy_mem hxρ
          · rw [hσ_outside y hy_op] at hxρ
            exact hyρ hxρ
      · intro hxT
        have hx_inter : x ∈ (S ∩ permInterval ρ).image (localPerm ρ) :=
          himg_ρ.symm ▸ Finset.mem_inter.mpr ⟨hxT, hxρ⟩
        rcases Finset.mem_image.mp hx_inter with ⟨y, hy_inter, hyx⟩
        rcases Finset.mem_inter.mp hy_inter with ⟨hyS, hyρ⟩
        exact ⟨y, hyS, (hσ_on_comp hρ hyρ).trans hyx⟩
    · constructor
      · rintro ⟨y, hyS, rfl⟩
        by_cases hy_op : y ∈ operatingUnion π
        · exfalso
          rw [operatingUnion_eq_biUnion_intervalDisjointDecomp, Finset.mem_biUnion] at hy_op
          rcases hy_op with ⟨ρ, hρ, hyρ⟩
          have hσy_mem : σ y ∈ permInterval ρ := by
            rw [hσ_on_comp hρ hyρ]
            exact hlocal_pres hρ hyρ
          apply hx_op
          rw [operatingUnion_eq_biUnion_intervalDisjointDecomp, Finset.mem_biUnion]
          exact ⟨ρ, hρ, hσy_mem⟩
        · rw [hσ_outside y hy_op] at hx_op ⊢
          have hy_sdiff : y ∈ T \ operatingUnion π :=
            hres ▸ Finset.mem_sdiff.mpr ⟨hyS, hx_op⟩
          exact (Finset.mem_sdiff.mp hy_sdiff).1
      · intro hxT
        have hx_sdiff : x ∈ S \ operatingUnion π :=
          hres.symm ▸ Finset.mem_sdiff.mpr ⟨hxT, hx_op⟩
        exact ⟨x, (Finset.mem_sdiff.mp hx_sdiff).1, hσ_outside x hx_op⟩
  have hT_mem : T ∈ I := himg_eq ▸ mem_monomialStab_iff.mp hσ_stab S hS
  have hcard_eq : #S = #T := by
    rw [← himg_eq, permMonomial_def, Finset.card_image_of_injective _ σ.injective]
  exact ⟨hT_mem, hcard_eq, hres.symm⟩

/-- When `intervalDisjointDecomp π` has at most one component (`|T(π)| ≤ 1`), the equivalence
class `sameDegAndResidual π S T` forces equal component degrees, so equality holds in
`\label{eq:whatweshow}`. -/
theorem sameComponentDegrees_of_sameDegAndResidual_singleton {n : ℕ}
    {π : Equiv.Perm (Fin n)} (hcard : (intervalDisjointDecomp π).card ≤ 1)
    {S T : Finset (Fin n)} (hsame : sameDegAndResidual π S T) :
    ∀ ρ ∈ intervalDisjointDecomp π, #(T ∩ permInterval ρ) = #(S ∩ permInterval ρ) := by
  classical
  intro ρ hρ
  have hsingle : intervalDisjointDecomp π = {ρ} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hρ, fun x hx ↦ by
      by_contra hne
      have h2 : 1 < (intervalDisjointDecomp π).card := Finset.one_lt_card.mpr ⟨x, hx, ρ, hρ, hne⟩
      omega⟩
  have hop : operatingUnion π = permInterval ρ := by
    rw [operatingUnion_eq_biUnion_intervalDisjointDecomp, hsingle, Finset.singleton_biUnion]
  have hT_split := Finset.card_inter_add_card_sdiff T (permInterval ρ)
  have hS_split := Finset.card_inter_add_card_sdiff S (permInterval ρ)
  have hcard_eq : #S = #T := hsame.1
  have hsdiff : T \ permInterval ρ = S \ permInterval ρ := by
    rw [← hop]
    exact hsame.2.symm
  rw [hsdiff] at hT_split
  omega

private lemma orderEmb_pair_eq {a b : Fin 4} (hab : a < b) :
    ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨0, by
      rw [Finset.card_pair (ne_of_lt hab)]; omega⟩ = a ∧
      ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨1, by
        rw [Finset.card_pair (ne_of_lt hab)]; omega⟩ = b := by
  have hcard : #({a, b} : Finset (Fin 4)) = 2 := Finset.card_pair (ne_of_lt hab)
  let x := ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨0, by omega⟩
  let y := ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨1, by omega⟩
  have hlt : x < y := ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl |>.strictMono
    (by rw [Fin.lt_def]; exact Nat.zero_lt_one)
  have hx : x ∈ ({a, b} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem _ rfl _
  have hy : y ∈ ({a, b} : Finset (Fin 4)) := Finset.orderEmbOfFin_mem _ rfl _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
  · exact absurd (hx0 ▸ hy0 ▸ hlt) (lt_irrefl _)
  · exact ⟨hx0, hy1⟩
  · exact absurd (hab.trans (hx1 ▸ hy0 ▸ hlt)) (lt_irrefl _)
  · exact absurd (hx1 ▸ hy1 ▸ hlt) (lt_irrefl _)

private lemma mem_generated13_iff (f : Finset (Fin 4)) :
    f ∈ generatedMonomialSet {({1, 3} : Finset (Fin 4))} ↔ #f ≤ 2 ∧ f ≠ {2, 3} := by
  simp only [mem_generatedMonomialSet, Finset.mem_singleton, exists_eq_left]
  have h13 := orderEmb_pair_eq (by decide : (1 : Fin 4) < 3)
  constructor
  · intro h
    refine ⟨(card_le_of_monomialLE h).trans (by decide), fun h23 ↦ ?_⟩
    subst h23
    have hcard : #({2, 3} : Finset (Fin 4)) = #({1, 3} : Finset (Fin 4)) := by decide
    have h0 := (monomialLE_iff_of_card_eq hcard).mp h ⟨0, by decide⟩
    have h23 := orderEmb_pair_eq (by decide : (2 : Fin 4) < 3)
    have h0_2 : ({2, 3} : Finset (Fin 4)).orderEmbOfFin rfl ⟨0, by decide⟩ = 2 := h23.1
    have h0_1 : ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl
        ((⟨0, by decide⟩ : Fin #({2, 3} : Finset (Fin 4))).cast hcard) = 1 := h13.1
    rw [h0_2, h0_1] at h0
    exact absurd h0 (by decide)
  · rintro ⟨hc, hne⟩
    have hc_cases : #f = 0 ∨ #f = 1 ∨ #f = 2 := by omega
    rcases hc_cases with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0]
      exact monomialLE_of_subset (Finset.empty_subset _)
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      refine ⟨{3}, by decide, rfl, fun j ↦ ?_⟩
      have ha : ({a} : Finset (Fin 4)).orderEmbOfFin rfl j = a :=
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ rfl _)
      have h3 : ∀ k, ({3} : Finset (Fin 4)).orderEmbOfFin rfl k = 3 := fun k ↦
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ rfl k)
      rw [ha, h3]
      exact Fin.is_le a
    · refine ⟨{1, 3}, Finset.Subset.refl _, h2.trans (by decide), fun j ↦ ?_⟩
      let a := f.orderEmbOfFin rfl ⟨0, by omega⟩
      let b := f.orderEmbOfFin rfl ⟨1, by omega⟩
      have hab : a < b := (f.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
      have ha : a ∈ f := Finset.orderEmbOfFin_mem f rfl _
      have hb : b ∈ f := Finset.orderEmbOfFin_mem f rfl _
      have ha_le : a ≤ 1 := by
        by_contra ha_gt
        have ha2 : 2 ≤ a := by omega
        have hb3 : b ≤ 3 := Fin.is_le b
        have ha2_eq : a = 2 := by omega
        have hb3_eq : b = 3 := by omega
        have hsub : ({2, 3} : Finset (Fin 4)) ⊆ f := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha2_eq ▸ ha
          · exact hb3_eq ▸ hb
        exact hne (Finset.eq_of_subset_of_card_le hsub (by simp [h2])).symm
      have hj_cases : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj_cases with hj0 | hj1
      · have hj_eq : j = ⟨0, by rw [h2]; decide⟩ := Fin.ext hj0
        rw [hj_eq]
        change a ≤ ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl _
        have hr1 : ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl
            ((⟨0, by rw [h2]; decide⟩ : Fin #f).cast (h2.trans (by decide))) = 1 := h13.1
        rw [hr1]
        exact ha_le
      · have hj_eq : j = ⟨1, by rw [h2]; decide⟩ := Fin.ext hj1
        rw [hj_eq]
        change b ≤ ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl _
        have hr3 : ({1, 3} : Finset (Fin 4)).orderEmbOfFin rfl
            ((⟨1, by rw [h2]; decide⟩ : Fin #f).cast (h2.trans (by decide))) = 3 := h13.2
        rw [hr3]
        exact Fin.is_le b

/-- Genuine counterexample (`n = 4`, `(16, 10)` decreasing monomial code generated by `{1, 3}`)
showing that literal `=` in Appendix A Eq. (`\label{eq:whatweshow}`) fails when
`|T(π)| ≥ 2`: `T ∈ I` and `sameDegAndResidual π S T` (so `T ∈ [S]_~`), yet there exists a
component `ρ ∈ intervalDisjointDecomp π` with `#(T ∩ permInterval ρ) ≠ #(S ∩ permInterval ρ)`. -/
theorem eq_whatweshow_strict_subset_counterexample :
    let I : Finset (Finset (Fin 4)) := generatedMonomialSet {({1, 3} : Finset (Fin 4))}
    let π : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
    let S : Finset (Fin 4) := {0, 2}
    let T : Finset (Fin 4) := {0, 1}
    IsDecreasingMonomialSet I ∧
      π ∈ monomialStab I ∧
      S ∈ I ∧
      T ∈ I ∧
      sameDegAndResidual π S T ∧
      ∃ ρ ∈ intervalDisjointDecomp π, #(T ∩ permInterval ρ) ≠ #(S ∩ permInterval ρ) := by
  classical
  dsimp only
  let I : Finset (Finset (Fin 4)) := generatedMonomialSet {({1, 3} : Finset (Fin 4))}
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let π : Equiv.Perm (Fin 4) := σ₁ * σ₂
  let S : Finset (Fin 4) := {0, 2}
  let T : Finset (Fin 4) := {0, 1}
  have hπ_stab : π ∈ monomialStab I := by
    intro f hf
    rw [mem_generated13_iff] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [permMonomial_def, Finset.card_image_of_injective _ π.injective]
      exact hf.1
    · intro himg
      have h23 : permMonomial π ({2, 3} : Finset (Fin 4)) = {2, 3} := by
        ext i
        fin_cases i <;> decide
      have hinv := congrArg (permMonomial π⁻¹) (himg.trans h23.symm)
      rw [permMonomial_inv_permMonomial, permMonomial_inv_permMonomial] at hinv
      exact hf.2 hinv
  have hS : S ∈ I := (mem_generated13_iff S).mpr (by decide)
  have hT : T ∈ I := (mem_generated13_iff T).mpr (by decide)
  have hop : operatingUnion π = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro x
    have hx_ne : π x ≠ x := by fin_cases x <;> decide
    have hx_supp : x ∈ π.support := Equiv.Perm.mem_support.mpr hx_ne
    rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset] at hx_supp
    rcases hx_supp with ⟨τ, hτ, hxτ⟩
    exact Finset.mem_biUnion.mpr ⟨τ, hτ, support_subset_permInterval τ hxτ⟩
  have hsame : sameDegAndResidual π S T := by
    refine ⟨by decide, ?_⟩
    rw [hop]
    ext x
    simp
  have hne12 : σ₁ ≠ σ₂ := by decide
  have hdisj : Equiv.Perm.Disjoint σ₁ σ₂ := fun x ↦ by fin_cases x <;> decide
  have hcf : π.cycleFactorsFinset = {σ₁, σ₂} := by
    rw [Equiv.Perm.cycleFactorsFinset_eq_finset]
    refine ⟨?_, ?_, ?_⟩
    · intro τ hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl <;> exact Equiv.Perm.isCycle_swap (by decide)
    · intro τ₁ hτ₁ τ₂ hτ₂ hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hτ₁ hτ₂
      rcases hτ₁ with rfl | rfl <;> rcases hτ₂ with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hne
    · have hpair :
          (({σ₁, σ₂} : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))).Pairwise
            (Function.onFun Commute id) := by
        intro τ₁ hτ₁ τ₂ hτ₂ hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hτ₁ hτ₂
        rcases hτ₁ with rfl | rfl <;> rcases hτ₂ with rfl | rfl
        · exact absurd rfl hne
        · exact hdisj.commute
        · exact hdisj.symm.commute
        · exact absurd rfl hne
      rw [Finset.noncommProd_insert_of_notMem' {σ₂} σ₁ id hpair
          (Finset.notMem_singleton.mpr hne12),
        Finset.noncommProd_singleton, id_eq, id_eq]
      exact hdisj.symm.commute.eq
  have hσ₁_mem : σ₁ ∈ π.cycleFactorsFinset := by simp [hcf]
  have hIσ₁ : permInterval σ₁ = Finset.Icc (0 : Fin 4) 1 := permInterval_swap (by decide)
  have hIσ₂ : permInterval σ₂ = Finset.Icc (2 : Fin 4) 3 := permInterval_swap (by decide)
  have hdisj_int : IsIntervalDisjoint σ₁ σ₂ := by
    rw [isIntervalDisjoint_def, hIσ₁, hIσ₂]
    decide
  have hcomp : cycleComponent π σ₁ = {σ₁} := by
    apply Finset.Subset.antisymm
    · intro τ hτ
      rcases mem_cycleComponent_iff.mp hτ with ⟨_, heqv⟩
      suffices h : ∀ a b, Relation.ReflTransGen (cycleOverlapRel π) a b → a = σ₁ → b = σ₁ from
        Finset.mem_singleton.mpr (h σ₁ τ heqv rfl)
      intro a b hrt
      induction hrt with
      | refl => intro ha; exact ha
      | @tail x y _ hxy ih =>
        intro ha
        have hx : x = σ₁ := ih ha
        subst hx
        have hy : y ∈ ({σ₁, σ₂} : Finset (Equiv.Perm (Fin 4))) := hcf ▸ hxy.2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · rfl
        · exact (hxy.2.2 hdisj_int).elim
    · intro τ hτ
      rw [Finset.mem_singleton] at hτ
      subst hτ
      exact mem_cycleComponent_iff.mpr ⟨hσ₁_mem, Relation.ReflTransGen.refl⟩
  have hρ_mem : σ₁ ∈ intervalDisjointDecomp π := by
    rw [mem_intervalDisjointDecomp_iff]
    refine ⟨σ₁, hσ₁_mem, ?_⟩
    rw [prodCycleSubset_def,
      Finset.noncommProd_congr hcomp (fun _ _ ↦ rfl)
        (by rw [hcomp, Finset.coe_singleton]; exact Set.pairwise_singleton _ _),
      Finset.noncommProd_singleton, id_eq]
  refine ⟨isDecreasingMonomialSet_generatedMonomialSet _, hπ_stab, hS, hT, hsame, σ₁, hρ_mem, ?_⟩
  rw [hIσ₁]
  decide

end Theorem1AndAppendixA

end Papers.arxiv_2101_09679
