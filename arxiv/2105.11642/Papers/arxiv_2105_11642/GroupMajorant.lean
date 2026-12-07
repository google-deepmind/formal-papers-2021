/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11642.DiscreteConvolution

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2105_11642.GroupConvolution

/-!
# Majorant Theorem on Arbitrary Discrete Groups (`arXiv:2105.11642`, Remark 4.5)

This module formalizes Remark 4.5 of John J. F. Fournier,
*"Fourier majorants that match norms"* (`arXiv:2105.11642`), extending Theorem 4.2 to any
discrete group $\Gamma$, abelian or not:

* `theorem_light_group`: for any discrete group $\Gamma$, positive integer $j \ge 1$, and
  finitely supported $a \in \mathbb{C}[\Gamma]$, setting $c = (a * \tilde a)^{*(j-1)} * a$,
  there exists $b \in \mathbb{C}[\Gamma]$ with $b \ge 0$, $\mathrm{supp}(b) \subseteq
  \mathrm{supp}(c)$, $[(\tilde b * b)^{*j}](1) = [(\tilde a * a)^{*j}](1)$, and
  $(b * \tilde b)^{*(j-1)} * b \ge |c|$ pointwise on $\Gamma$.
-/

public section

namespace Papers.arxiv_2105_11642

section GroupLightTheorem

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_finset_sum {Γ ι : Type*} (T : Finset ι)
    (f : ι → MonoidAlgebra ℂ Γ) (γ : Γ) :
    (∑ i ∈ T, f i).coeff γ = ∑ i ∈ T, (f i).coeff γ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
      rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        Finset.sum_insert ha]

private noncomputable def powSupp {Γ : Type*} [Group Γ] (S : Finset Γ) : ℕ → Finset Γ
  | 0 => {1}
  | m + 1 => by
      classical
      let stepSupp : Finset Γ := (S.image Inv.inv).biUnion fun u ↦ S.image fun v ↦ u * v
      exact (powSupp S m).biUnion fun α ↦ stepSupp.image fun β ↦ α * β

private def IsNonnegCoeff {Γ : Type*} (u : MonoidAlgebra ℂ Γ) : Prop :=
  ∀ γ : Γ, (u.coeff γ).im = 0 ∧ 0 ≤ (u.coeff γ).re

private lemma isNonnegCoeff_zero {Γ : Type*} [Group Γ] :
    IsNonnegCoeff (0 : MonoidAlgebra ℂ Γ) := fun _ ↦ by simp

private lemma isNonnegCoeff_one {Γ : Type*} [Group Γ] :
    IsNonnegCoeff (1 : MonoidAlgebra ℂ Γ) := by
  classical
  intro γ
  simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

private lemma isNonnegCoeff_groupInvolution {Γ : Type*} [Group Γ] {u : MonoidAlgebra ℂ Γ}
    (hu : IsNonnegCoeff u) : IsNonnegCoeff (groupInvolution u) := by
  intro γ
  rw [coeff_groupInvolution, Complex.conj_im, Complex.conj_re]
  exact ⟨by simp [(hu γ⁻¹).1], (hu γ⁻¹).2⟩

private lemma isNonnegCoeff_mul {Γ : Type*} [Group Γ] {u v : MonoidAlgebra ℂ Γ}
    (hu : IsNonnegCoeff u) (hv : IsNonnegCoeff v) : IsNonnegCoeff (u * v) := by
  classical
  intro γ
  rw [MonoidAlgebra.coeff_mul]
  change (∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
    if x * y = γ then u.coeff x * v.coeff y else 0).im = 0 ∧
    0 ≤ (∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
      if x * y = γ then u.coeff x * v.coeff y else 0).re
  have hterm : ∀ x y : Γ,
      ((if x * y = γ then u.coeff x * v.coeff y else 0).im = 0) ∧
      (0 ≤ (if x * y = γ then u.coeff x * v.coeff y else 0).re) := by
    intro x y
    split_ifs
    · simp only [Complex.mul_im, Complex.mul_re, (hu x).1, (hv y).1]
      exact ⟨by ring, by nlinarith [(hu x).2, (hv y).2]⟩
    · simp
  refine ⟨?_, ?_⟩
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun y _ ↦ (hterm x y).1
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun y _ ↦ (hterm x y).2

private lemma isNonnegCoeff_pow {Γ : Type*} [Group Γ] {u : MonoidAlgebra ℂ Γ}
    (hu : IsNonnegCoeff u) (m : ℕ) : IsNonnegCoeff (u ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isNonnegCoeff_one
  | succ m ih => rw [pow_succ]; exact isNonnegCoeff_mul ih hu

private lemma isNonnegCoeff_groupGramPow {Γ : Type*} [Group Γ] (j : ℕ) {u : MonoidAlgebra ℂ Γ}
    (hu : IsNonnegCoeff u) : IsNonnegCoeff (groupGramPow j u) := by
  rw [groupGramPow_def]
  exact isNonnegCoeff_pow (isNonnegCoeff_mul (isNonnegCoeff_groupInvolution hu) hu) j

private lemma isNonnegCoeff_groupAltPow {Γ : Type*} [Group Γ] (j : ℕ) {u : MonoidAlgebra ℂ Γ}
    (hu : IsNonnegCoeff u) : IsNonnegCoeff (groupAltPow j u) := by
  rw [groupAltPow_def]
  exact isNonnegCoeff_mul
    (isNonnegCoeff_pow (isNonnegCoeff_mul hu (isNonnegCoeff_groupInvolution hu)) (j - 1)) hu

private lemma groupInvolution_mul_group {Γ : Type*} [Group Γ] (u v : MonoidAlgebra ℂ Γ) :
    groupInvolution (u * v) = groupInvolution v * groupInvolution u := by
  ext γ
  classical
  rw [coeff_groupInvolution, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  change starRingEnd ℂ (∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
    if x * y = γ⁻¹ then u.coeff x * v.coeff y else 0) =
    ∑ x ∈ (groupInvolution v).coeff.support, ∑ y ∈ (groupInvolution u).coeff.support,
      if x * y = γ then (groupInvolution v).coeff x * (groupInvolution u).coeff y else 0
  simp only [map_sum, map_mul, apply_ite (starRingEnd ℂ), map_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_bij (fun x _ ↦ x⁻¹)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ inv_inj.mp h) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
  · simp only [Finsupp.mem_support_iff, coeff_groupInvolution, inv_inv, ne_eq,
      map_eq_zero] at hx ⊢
    exact hx
  · refine ⟨x⁻¹, ?_, inv_inv x⟩
    simp only [Finsupp.mem_support_iff, coeff_groupInvolution, ne_eq, map_eq_zero] at hx ⊢
    exact hx
  · refine Finset.sum_bij (fun y _ ↦ y⁻¹)
      (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ inv_inj.mp h) (fun y hy ↦ ?_) (fun y _ ↦ ?_)
    · simp only [Finsupp.mem_support_iff, coeff_groupInvolution, inv_inv, ne_eq,
        map_eq_zero] at hy ⊢
      exact hy
    · refine ⟨y⁻¹, ?_, inv_inv y⟩
      simp only [Finsupp.mem_support_iff, coeff_groupInvolution, ne_eq, map_eq_zero] at hy ⊢
      exact hy
    · simp only [coeff_groupInvolution, inv_inv]
      have hiff : y * x = γ⁻¹ ↔ x⁻¹ * y⁻¹ = γ := by
        rw [← _root_.mul_inv_rev, inv_eq_iff_eq_inv]
      by_cases h : y * x = γ⁻¹
      · simp [h, hiff.mp h, mul_comm]
      · simp [h, mt hiff.mpr h]

private lemma groupInvolution_involutive_group {Γ : Type*} [Group Γ] (u : MonoidAlgebra ℂ Γ) :
    groupInvolution (groupInvolution u) = u := by
  ext γ; simp

private lemma coeff_groupInvolution_mul_one {Γ : Type*} [Group Γ] (v : MonoidAlgebra ℂ Γ) :
    (groupInvolution v * v).coeff 1 =
      ∑ γ ∈ v.coeff.support, ((‖v.coeff γ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  change (∑ x ∈ (groupInvolution v).coeff.support, ∑ y ∈ v.coeff.support,
    if x * y = 1 then (groupInvolution v).coeff x * v.coeff y else 0) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy_inv : y⁻¹ ∈ (groupInvolution v).coeff.support ↔ y ∈ v.coeff.support := by
    simp only [Finsupp.mem_support_iff, coeff_groupInvolution, inv_inv, ne_eq, map_eq_zero]
  by_cases hy : y ∈ v.coeff.support
  · rw [Finset.sum_eq_single y⁻¹]
    · simp [coeff_groupInvolution, Complex.conj_mul']
    · intro x _ hx
      have hne : x * y ≠ 1 := fun h ↦ hx (eq_inv_of_mul_eq_one_left h)
      simp [hne]
    · intro hnot; exact absurd (hy_inv.mpr hy) hnot
  · simp [Finsupp.notMem_support_iff.mp hy]

private lemma groupGramPow_coeff_one_im_and_nonneg {Γ : Type*} [Group Γ] (j : ℕ)
    (u : MonoidAlgebra ℂ Γ) :
    ((groupGramPow j u).coeff 1).im = 0 ∧ 0 ≤ ((groupGramPow j u).coeff 1).re := by
  have hinv_pow : ∀ (w : MonoidAlgebra ℂ Γ) (m : ℕ),
      groupInvolution w = w → groupInvolution (w ^ m) = w ^ m := by
    intro w m hw
    induction m with
    | zero =>
        classical
        rw [pow_zero]
        ext γ
        simp only [coeff_groupInvolution, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        by_cases h : (1 : Γ) = γ
        · subst h; simp
        · have h' : (1 : Γ) ≠ γ⁻¹ := fun heq ↦ h (by rw [← inv_inv γ, ← heq, inv_one])
          simp [h, h']
    | succ m ih =>
        calc groupInvolution (w ^ (m + 1))
            = groupInvolution (w ^ m * w) := by rw [pow_succ]
          _ = groupInvolution w * groupInvolution (w ^ m) := groupInvolution_mul_group _ _
          _ = w * w ^ m := by rw [hw, ih]
          _ = w ^ (m + 1) := (pow_succ' w m).symm
  let P := groupInvolution u * u
  have hP : groupInvolution P = P := by
    dsimp [P]
    rw [groupInvolution_mul_group, groupInvolution_involutive_group]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : P ^ (m + m) = groupInvolution (P ^ m) * P ^ m := by
      rw [hinv_pow P m hP, ← pow_add]
    rw [groupGramPow_def]
    change ((P ^ (m + m)).coeff 1).im = 0 ∧ 0 ≤ ((P ^ (m + m)).coeff 1).re
    rw [hpow, coeff_groupInvolution_mul_one, Complex.im_sum, Complex.re_sum]
    exact ⟨Finset.sum_eq_zero fun _ _ ↦ by norm_cast,
      Finset.sum_nonneg fun _ _ ↦ by norm_cast; simp⟩
  · have hpow : (P ^ (2 * m + 1)).coeff 1 =
        (groupInvolution (u * P ^ m) * (u * P ^ m)).coeff 1 := by
      calc (P ^ (2 * m + 1)).coeff 1
          = (P ^ m * (P * P ^ m)).coeff 1 := by
              rw [← pow_succ', ← pow_add]; congr 3; omega
        _ = ((P * P ^ m) * P ^ m).coeff 1 := coeff_mul_one_comm (P ^ m) (P * P ^ m)
        _ = (groupInvolution u * ((u * P ^ m) * P ^ m)).coeff 1 := by
              dsimp [P]; simp only [mul_assoc]
        _ = (((u * P ^ m) * P ^ m) * groupInvolution u).coeff 1 :=
              coeff_mul_one_comm (groupInvolution u) ((u * P ^ m) * P ^ m)
        _ = ((u * P ^ m) * (P ^ m * groupInvolution u)).coeff 1 := by
              simp only [mul_assoc]
        _ = (groupInvolution (u * P ^ m) * (u * P ^ m)).coeff 1 := by
              rw [coeff_mul_one_comm (u * P ^ m) (P ^ m * groupInvolution u),
                groupInvolution_mul_group, hinv_pow P m hP]
    rw [groupGramPow_def]
    change ((P ^ (2 * m + 1)).coeff 1).im = 0 ∧ 0 ≤ ((P ^ (2 * m + 1)).coeff 1).re
    rw [hpow, coeff_groupInvolution_mul_one, Complex.im_sum, Complex.re_sum]
    exact ⟨Finset.sum_eq_zero fun _ _ ↦ by norm_cast,
      Finset.sum_nonneg fun _ _ ↦ by norm_cast; simp⟩

private lemma wordProd_coeff_one_norm_le {Γ : Type*} [Group Γ]
    {k b : MonoidAlgebra ℂ Γ} (hb : IsNonnegCoeff b)
    (hdom : ∀ γ : Γ, ‖k.coeff γ‖ ≤ (b.coeff γ).re) (m : ℕ) :
    ‖((groupInvolution k * k) ^ m).coeff 1‖ ≤ (((groupInvolution b * b) ^ m).coeff 1).re := by
  have hpoint : ∀ (n : ℕ) (γ : Γ),
      ‖((groupInvolution k * k) ^ n).coeff γ‖ ≤
        (((groupInvolution b * b) ^ n).coeff γ).re := by
    intro n
    induction n with
    | zero =>
        classical
        intro γ
        simp only [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        split_ifs <;> simp
    | succ n ih =>
        intro γ
        classical
        simp only [pow_succ, MonoidAlgebra.coeff_mul]
        have hstep : ∀ x y : Γ,
            ‖(groupInvolution k * k).coeff x‖ ≤ ((groupInvolution b * b).coeff x).re := by
          intro x _
          classical
          have hsub1 : (groupInvolution k).coeff.support ⊆
              (groupInvolution b).coeff.support := by
            intro α hα
            rw [Finsupp.mem_support_iff, coeff_groupInvolution] at hα ⊢
            intro hb0
            simp only [map_eq_zero] at hb0
            have h0 := hdom α⁻¹
            rw [hb0, Complex.zero_re] at h0
            have hk0 : k.coeff α⁻¹ = 0 := norm_le_zero_iff.mp h0
            exact hα (by simp [hk0])
          have hsub2 : k.coeff.support ⊆ b.coeff.support := by
            intro β hβ
            rw [Finsupp.mem_support_iff] at hβ ⊢
            intro hb0
            have h0 := hdom β
            rw [hb0, Complex.zero_re] at h0
            exact hβ (norm_le_zero_iff.mp h0)
          have hnonneg : ∀ α β : Γ,
              0 ≤ (if α * β = x then
                (groupInvolution b).coeff α * b.coeff β else 0).re := by
            intro α β
            split_ifs
            · simp only [coeff_groupInvolution, Complex.mul_re, Complex.conj_re,
                Complex.conj_im, (hb α⁻¹).1, (hb β).1]
              nlinarith [(hb α⁻¹).2, (hb β).2]
            · simp
          rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
          calc ‖∑ α ∈ (groupInvolution k).coeff.support, ∑ β ∈ k.coeff.support,
                if α * β = x then (groupInvolution k).coeff α * k.coeff β else 0‖
              ≤ ∑ α ∈ (groupInvolution k).coeff.support, ‖∑ β ∈ k.coeff.support,
                  if α * β = x then (groupInvolution k).coeff α * k.coeff β else 0‖ :=
                norm_sum_le _ _
            _ ≤ ∑ α ∈ (groupInvolution k).coeff.support, ∑ β ∈ k.coeff.support,
                  ‖if α * β = x then (groupInvolution k).coeff α * k.coeff β else 0‖ :=
                Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
            _ ≤ ∑ α ∈ (groupInvolution k).coeff.support, ∑ β ∈ b.coeff.support,
                  (if α * β = x then
                    (groupInvolution b).coeff α * b.coeff β else 0).re := by
                refine Finset.sum_le_sum fun α _ ↦ ?_
                refine (Finset.sum_le_sum fun β _ ↦ ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun β _ _ ↦ hnonneg α β)
                split_ifs
                · rw [norm_mul, coeff_groupInvolution, RCLike.norm_conj, coeff_groupInvolution,
                    Complex.mul_re, Complex.conj_re, Complex.conj_im, (hb α⁻¹).1, (hb β).1]
                  nlinarith [hdom α⁻¹, hdom β, norm_nonneg (k.coeff α⁻¹), norm_nonneg (k.coeff β)]
                · simp
            _ ≤ ∑ α ∈ (groupInvolution b).coeff.support, ∑ β ∈ b.coeff.support,
                  (if α * β = x then
                    (groupInvolution b).coeff α * b.coeff β else 0).re :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun α _ _ ↦
                  Finset.sum_nonneg fun β _ ↦ hnonneg α β
            _ = (∑ α ∈ (groupInvolution b).coeff.support, ∑ β ∈ b.coeff.support,
                  if α * β = x then
                    (groupInvolution b).coeff α * b.coeff β else 0).re := by
                simp [Complex.re_sum]
        classical
        let Uk := ((groupInvolution k * k) ^ n).coeff.support
        let Vk := (groupInvolution k * k).coeff.support
        let Ub := ((groupInvolution b * b) ^ n).coeff.support
        let Vb := (groupInvolution b * b).coeff.support
        have hsubU : Uk ⊆ Ub := by
          intro x hx
          rw [Finsupp.mem_support_iff] at hx ⊢
          intro hb0
          have h0 := ih x
          rw [hb0, Complex.zero_re] at h0
          exact hx (norm_le_zero_iff.mp h0)
        have hsubV : Vk ⊆ Vb := by
          intro y hy
          rw [Finsupp.mem_support_iff] at hy ⊢
          intro hb0
          have h0 := hstep y y
          rw [hb0, Complex.zero_re] at h0
          exact hy (norm_le_zero_iff.mp h0)
        have hnb := isNonnegCoeff_pow (isNonnegCoeff_mul (isNonnegCoeff_groupInvolution hb) hb) n
        have h1b := isNonnegCoeff_mul (isNonnegCoeff_groupInvolution hb) hb
        have hnonneg2 : ∀ x y : Γ,
            0 ≤ (if x * y = γ then
              ((groupInvolution b * b) ^ n).coeff x *
                (groupInvolution b * b).coeff y else 0).re := by
          intro x y
          split_ifs
          · simp only [Complex.mul_re, (hnb x).1, (h1b y).1]
            nlinarith [(hnb x).2, (h1b y).2]
          · simp
        calc ‖∑ x ∈ Uk, ∑ y ∈ Vk,
              if x * y = γ then ((groupInvolution k * k) ^ n).coeff x *
                (groupInvolution k * k).coeff y else 0‖
            ≤ ∑ x ∈ Uk, ∑ y ∈ Vk,
                ‖if x * y = γ then ((groupInvolution k * k) ^ n).coeff x *
                  (groupInvolution k * k).coeff y else 0‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ x ∈ Uk, ∑ y ∈ Vb,
                (if x * y = γ then ((groupInvolution b * b) ^ n).coeff x *
                  (groupInvolution b * b).coeff y else 0).re := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              refine (Finset.sum_le_sum fun y _ ↦ ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsubV fun y _ _ ↦ hnonneg2 x y)
              split_ifs
              · rw [norm_mul, Complex.mul_re, (hnb x).1, (h1b y).1]
                nlinarith [ih x, hstep y y, norm_nonneg (((groupInvolution k * k) ^ n).coeff x),
                  norm_nonneg ((groupInvolution k * k).coeff y)]
              · simp
          _ ≤ ∑ x ∈ Ub, ∑ y ∈ Vb,
                (if x * y = γ then ((groupInvolution b * b) ^ n).coeff x *
                  (groupInvolution b * b).coeff y else 0).re :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubU fun x _ _ ↦
                Finset.sum_nonneg fun y _ ↦ hnonneg2 x y
          _ = (∑ x ∈ Ub, ∑ y ∈ Vb,
                if x * y = γ then ((groupInvolution b * b) ^ n).coeff x *
                  (groupInvolution b * b).coeff y else 0).re := by
              simp [Complex.re_sum]
  exact hpoint m 1

/-- **Remark 4.5**: extension of Theorem 4.2 to
any discrete group $\Gamma$, abelian or not. Given a positive integer $j \ge 1$ and a finitely
supported element $a \in \mathbb{C}[\Gamma]$, let $c = (a * \tilde a)^{*(j-1)} * a$. There exists
$b \in \mathbb{C}[\Gamma]$ such that:
1. $b \ge 0$ ($\mathrm{Im}\,b(\gamma) = 0$ and $\mathrm{Re}\,b(\gamma) \ge 0$
   for all $\gamma \in \Gamma$);
2. $b$ vanishes off $\mathrm{supp}(c)$;
3. $[(\tilde b * b)^{*j}](1) = [(\tilde a * a)^{*j}](1)$;
4. $(b * \tilde b)^{*(j-1)} * b \ge |c|$ pointwise on $\Gamma$. -/
theorem theorem_light_group {Γ : Type*} [Group Γ] {j : ℕ} (hj : 1 ≤ j)
    (a : MonoidAlgebra ℂ Γ) :
    let c : MonoidAlgebra ℂ Γ := groupAltPow j a
    ∃ b : MonoidAlgebra ℂ Γ,
      (∀ γ : Γ, (b.coeff γ).im = 0 ∧ 0 ≤ (b.coeff γ).re) ∧
      (∀ γ : Γ, c.coeff γ = 0 → b.coeff γ = 0) ∧
      (groupGramPow j b).coeff 1 = (groupGramPow j a).coeff 1 ∧
      (∀ γ : Γ, ((groupAltPow j b).coeff γ).im = 0 ∧
        ‖c.coeff γ‖ ≤ ((groupAltPow j b).coeff γ).re) := by
  classical
  intro c
  have hj_ne0 : j ≠ 0 := by omega
  by_cases hc_zero : c = 0
  · refine ⟨0, fun _ ↦ by simp, fun _ _ ↦ by simp, ?_, fun γ ↦ ?_⟩
    · have hgram0 : groupGramPow j (0 : MonoidAlgebra ℂ Γ) = 0 := by
        rw [groupGramPow_def]; simp [hj_ne0]
      have hgram_a : groupGramPow j a = groupInvolution a * c := by
        dsimp [c]
        rw [groupGramPow_def, groupAltPow_def]
        have hshift : ∀ k : ℕ,
            groupInvolution a * ((a * groupInvolution a) ^ k * a) =
              (groupInvolution a * a) ^ (k + 1) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              calc groupInvolution a * ((a * groupInvolution a) ^ (k + 1) * a)
                  = groupInvolution a * (((a * groupInvolution a) *
                      (a * groupInvolution a) ^ k) * a) := by rw [pow_succ']
                _ = (groupInvolution a * a) *
                      (groupInvolution a * ((a * groupInvolution a) ^ k * a)) := by
                      simp only [mul_assoc]
                _ = (groupInvolution a * a) * (groupInvolution a * a) ^ (k + 1) := by rw [ih]
                _ = (groupInvolution a * a) ^ (k + 2) := by rw [← pow_succ']
        have hj1 : j - 1 + 1 = j := by omega
        rw [hshift (j - 1), hj1]
      rw [hgram0, hgram_a, hc_zero, mul_zero]
    · have halt0 : groupAltPow j (0 : MonoidAlgebra ℂ Γ) = 0 := by
        rw [groupAltPow_def]; simp
      rw [halt0, hc_zero]; simp
  · have hS_nonempty : c.coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hc_zero
      ext γ
      have : γ ∉ c.coeff.support := by simp [hempty]
      exact Finsupp.notMem_support_iff.mp this
    let S : Finset Γ := c.coeff.support
    let M : ℝ := ((groupGramPow j a).coeff 1).re
    have hM_im : ((groupGramPow j a).coeff 1).im = 0 :=
      (groupGramPow_coeff_one_im_and_nonneg j a).1
    have hM_nonneg : 0 ≤ M := (groupGramPow_coeff_one_im_and_nonneg j a).2
    have hM_pos : 0 < M := by
      obtain ⟨γ₀, hγ₀⟩ := hS_nonempty
      have hc0_ne : c.coeff γ₀ ≠ 0 := Finsupp.mem_support_iff.mp hγ₀
      let δ₀ : MonoidAlgebra ℂ Γ := MonoidAlgebra.single γ₀ 1
      have hgram_δ : (groupGramPow j δ₀).coeff 1 = 1 := by
        have hprod : groupInvolution δ₀ * δ₀ = 1 := by
          dsimp [δ₀]
          rw [groupInvolution_single, MonoidAlgebra.single_mul_single, inv_mul_cancel,
            map_one, one_mul, MonoidAlgebra.one_def]
        rw [groupGramPow_def, hprod, one_pow, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
        simp
      have hh := convolution_hoelder_group hj a δ₀
      have hlhs : (groupInvolution δ₀ * c).coeff 1 = c.coeff γ₀ := by
        dsimp [δ₀]
        rw [groupInvolution_single]
        simp
      rw [hlhs, hgram_δ] at hh
      simp only [Complex.one_re, Real.one_rpow, one_mul] at hh
      by_contra hM_le
      push Not at hM_le
      have hM_eq0 : M = 0 := le_antisymm hM_le hM_nonneg
      have hexp_ne0 : (2 * (j : ℝ) - 1) / (2 * (j : ℝ)) ≠ 0 := by
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
        have hnum : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
        positivity
      change ‖c.coeff γ₀‖ ≤ M ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) at hh
      rw [hM_eq0, Real.zero_rpow hexp_ne0] at hh
      exact hc0_ne (norm_le_zero_iff.mp hh)
    let embed : (S → ℝ) → MonoidAlgebra ℂ Γ :=
      fun x ↦ ∑ s : S, MonoidAlgebra.single s.1 (x s : ℂ)
    have hembed_coeff : ∀ (x : S → ℝ) (γ : Γ),
        (embed x).coeff γ = if h : γ ∈ S then (x ⟨γ, h⟩ : ℂ) else 0 := by
      intro x γ
      dsimp [embed]
      rw [coeff_finset_sum]
      by_cases h : γ ∈ S
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨γ, h⟩]
        · simp [MonoidAlgebra.coeff_single]
        · intro s _ hs
          have hne : s.1 ≠ γ := fun heq ↦ hs (Subtype.ext heq)
          simp [MonoidAlgebra.coeff_single, hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : s.1 ≠ γ := fun heq ↦ h (heq ▸ s.2)
        simp [MonoidAlgebra.coeff_single, hne]
    have hembed_nonneg : ∀ x : S → ℝ, (∀ s : S, 0 ≤ x s) → IsNonnegCoeff (embed x) := by
      intro x hx γ
      rw [hembed_coeff]
      split_ifs with h
      · exact ⟨rfl, hx ⟨γ, h⟩⟩
      · simp
    let K : Set (S → ℝ) :=
      {x : S → ℝ | (∀ s : S, 0 ≤ x s) ∧ ((groupGramPow j (embed x)).coeff 1).re ≤ M}
    have hK_nonempty : K.Nonempty := by
      refine ⟨0, fun _ ↦ le_rfl, ?_⟩
      have he0 : embed 0 = 0 := by ext γ; simp [hembed_coeff]
      have hg0 : groupGramPow j (0 : MonoidAlgebra ℂ Γ) = 0 := by
        rw [groupGramPow_def]; simp [hj_ne0]
      rw [he0, hg0]
      simp [hM_nonneg]
    -- Continuity of polynomial coefficients of `embed x`
    let stepSupp : Finset Γ := (S.image Inv.inv).biUnion fun u ↦ S.image fun v ↦ u * v
    have hcoeff_cont : ∀ (m : ℕ) (γ : Γ),
        Continuous (fun x : S → ℝ ↦ (((groupInvolution (embed x) * embed x) ^ m).coeff γ)) := by
      have hsupp_sub : ∀ (m : ℕ) (x : S → ℝ),
          (((groupInvolution (embed x) * embed x) ^ m).coeff.support) ⊆ powSupp S m := by
        intro m x
        induction m with
        | zero =>
            rw [pow_zero]
            intro γ hγ
            rw [MonoidAlgebra.one_def, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single,
              Finsupp.single_apply] at hγ
            split_ifs at hγ with h1
            · subst h1; simp [powSupp]
            · exact absurd rfl hγ
        | succ m ih =>
            rw [pow_succ]
            intro γ hγ
            rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hγ
            by_contra hnot
            apply hγ
            change (∑ α ∈ (((groupInvolution (embed x) * embed x) ^ m).coeff.support),
              ∑ β ∈ (groupInvolution (embed x) * embed x).coeff.support,
                if α * β = γ then _ else 0) = 0
            refine Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦ ?_
            have hβ_sub : β ∈ stepSupp := by
              rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hβ
              by_contra hβ_not
              apply hβ
              change (∑ u ∈ (groupInvolution (embed x)).coeff.support,
                ∑ v ∈ (embed x).coeff.support, if u * v = β then _ else 0) = 0
              refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
              have huS : u ∈ S.image Inv.inv := by
                rw [Finsupp.mem_support_iff, coeff_groupInvolution, hembed_coeff] at hu
                split_ifs at hu with hu'
                · exact Finset.mem_image.mpr ⟨u⁻¹, hu', inv_inv u⟩
                · simp at hu
              have hvS : v ∈ S := by
                rw [Finsupp.mem_support_iff, hembed_coeff] at hv
                split_ifs at hv with hv'
                · exact hv'
                · simp at hv
              have hne : u * v ≠ β := fun heq ↦ hβ_not <|
                Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_image.mpr ⟨v, hvS, heq⟩⟩
              simp [hne]
            have hne : α * β ≠ γ := fun heq ↦ hnot <|
              Finset.mem_biUnion.mpr ⟨α, ih hα, Finset.mem_image.mpr ⟨β, hβ_sub, heq⟩⟩
            simp [hne]
      have hstep_cont : ∀ γ : Γ,
          Continuous (fun x : S → ℝ ↦ (groupInvolution (embed x) * embed x).coeff γ) := by
        intro γ
        have heq : ∀ x : S → ℝ,
            (groupInvolution (embed x) * embed x).coeff γ =
              ∑ u ∈ S.image Inv.inv, ∑ v ∈ S,
                if u * v = γ then
                  (groupInvolution (embed x)).coeff u * (embed x).coeff v else 0 := by
          intro x
          rw [MonoidAlgebra.coeff_mul]
          have hs1 : (groupInvolution (embed x)).coeff.support ⊆ S.image Inv.inv := by
            intro u hu
            rw [Finsupp.mem_support_iff, coeff_groupInvolution, hembed_coeff] at hu
            split_ifs at hu with hu'
            · exact Finset.mem_image.mpr ⟨u⁻¹, hu', inv_inv u⟩
            · simp at hu
          have hs2 : (embed x).coeff.support ⊆ S := by
            intro v hv
            rw [Finsupp.mem_support_iff, hembed_coeff] at hv
            split_ifs at hv with hv'
            · exact hv'
            · simp at hv
          change (∑ u ∈ (groupInvolution (embed x)).coeff.support,
            ∑ v ∈ (embed x).coeff.support,
              if u * v = γ then
                (groupInvolution (embed x)).coeff u * (embed x).coeff v else 0) = _
          have hsub1 : (∑ u ∈ S.image Inv.inv, ∑ v ∈ (embed x).coeff.support,
              if u * v = γ then (groupInvolution (embed x)).coeff u * (embed x).coeff v else 0) =
              ∑ u ∈ (groupInvolution (embed x)).coeff.support, ∑ v ∈ (embed x).coeff.support,
                if u * v = γ then (groupInvolution (embed x)).coeff u * (embed x).coeff v else 0 :=
            (Finset.sum_subset hs1 fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by
              rw [Finsupp.notMem_support_iff.mp hu]; simp).symm
          rw [← hsub1]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hsub2 : (∑ v ∈ S,
              if u * v = γ then (groupInvolution (embed x)).coeff u * (embed x).coeff v else 0) =
              ∑ v ∈ (embed x).coeff.support,
                if u * v = γ then (groupInvolution (embed x)).coeff u * (embed x).coeff v else 0 :=
            (Finset.sum_subset hs2 fun v _ hv ↦ by
              rw [Finsupp.notMem_support_iff.mp hv]; simp).symm
          exact hsub2.symm
        simp_rw [heq]
        refine continuous_finset_sum' _ _ fun u _ ↦ continuous_finset_sum' _ _ fun v _ ↦ ?_
        split_ifs
        · refine Continuous.mul ?_ ?_
          · simp_rw [coeff_groupInvolution, hembed_coeff]
            by_cases hu' : u⁻¹ ∈ S
            · simp only [hu', ↓reduceDIte]
              exact Complex.continuous_conj.comp
                (Complex.continuous_ofReal.comp (continuous_apply (⟨u⁻¹, hu'⟩ : S)))
            · simp only [hu', ↓reduceDIte]
              exact continuous_const
          · simp_rw [hembed_coeff]
            by_cases hv' : v ∈ S
            · simp only [hv', ↓reduceDIte]
              exact Complex.continuous_ofReal.comp (continuous_apply (⟨v, hv'⟩ : S))
            · simp only [hv', ↓reduceDIte]
              exact continuous_const
        · exact continuous_const
      intro m
      induction m with
      | zero =>
          intro γ
          simp only [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
          exact continuous_const
      | succ m ih =>
          intro γ
          have heq : ∀ x : S → ℝ,
              (((groupInvolution (embed x) * embed x) ^ (m + 1)).coeff γ) =
                ∑ α ∈ powSupp S m, ∑ β ∈ stepSupp,
                  if α * β = γ then
                    (((groupInvolution (embed x) * embed x) ^ m).coeff α) *
                      (groupInvolution (embed x) * embed x).coeff β else 0 := by
            intro x
            rw [pow_succ, MonoidAlgebra.coeff_mul]
            have hstep_sub : (groupInvolution (embed x) * embed x).coeff.support ⊆ stepSupp := by
              have h1 := hsupp_sub 1 x
              rw [pow_one] at h1
              intro δ hδ
              have hδ' := h1 hδ
              simpa [powSupp, stepSupp] using hδ'
            change (∑ α ∈ (((groupInvolution (embed x) * embed x) ^ m).coeff.support),
              ∑ β ∈ (groupInvolution (embed x) * embed x).coeff.support,
                if α * β = γ then _ else 0) = _
            have hsub1 : (∑ α ∈ powSupp S m,
                ∑ β ∈ (groupInvolution (embed x) * embed x).coeff.support,
                  if α * β = γ then (((groupInvolution (embed x) * embed x) ^ m).coeff α) *
                    (groupInvolution (embed x) * embed x).coeff β else 0) =
                ∑ α ∈ (((groupInvolution (embed x) * embed x) ^ m).coeff.support),
                  ∑ β ∈ (groupInvolution (embed x) * embed x).coeff.support,
                    if α * β = γ then (((groupInvolution (embed x) * embed x) ^ m).coeff α) *
                      (groupInvolution (embed x) * embed x).coeff β else 0 :=
              (Finset.sum_subset (hsupp_sub m x) fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by
                rw [Finsupp.notMem_support_iff.mp hα]; simp).symm
            rw [← hsub1]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hsub2 : (∑ β ∈ stepSupp,
                if α * β = γ then (((groupInvolution (embed x) * embed x) ^ m).coeff α) *
                  (groupInvolution (embed x) * embed x).coeff β else 0) =
                ∑ β ∈ (groupInvolution (embed x) * embed x).coeff.support,
                  if α * β = γ then (((groupInvolution (embed x) * embed x) ^ m).coeff α) *
                    (groupInvolution (embed x) * embed x).coeff β else 0 :=
              (Finset.sum_subset hstep_sub fun β _ hβ ↦ by
                rw [Finsupp.notMem_support_iff.mp hβ]; simp).symm
            exact hsub2.symm
          simp_rw [heq]
          refine continuous_finset_sum' _ _ fun α _ ↦ continuous_finset_sum' _ _ fun β _ ↦ ?_
          split_ifs
          · exact (ih α).mul (hstep_cont β)
          · exact continuous_const
    have hgram_cont : Continuous (fun x : S → ℝ ↦ ((groupGramPow j (embed x)).coeff 1).re) := by
      simp_rw [groupGramPow_def]
      exact Complex.continuous_re.comp (hcoeff_cont j 1)
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {x : S → ℝ | ∀ s : S, 0 ≤ x s} := by
        have heq : {x : S → ℝ | ∀ s : S, 0 ≤ x s} =
            ⋂ s : S, {x : S → ℝ | 0 ≤ x s} := by ext x; simp
        rw [heq]
        exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
      exact h1.inter (isClosed_le hgram_cont continuous_const)
    -- Bound each coordinate of `x ∈ K` via single-point majorization `|x s| ≤ (embed x)`
    have hcoord_bound : ∀ x ∈ K, ∀ s : S, ‖x s‖ ≤ (M + 1) ^ (1 / (2 * (j : ℝ))) := by
      intro x hx s
      have hx_nonneg := hx.1 s
      rw [Real.norm_eq_abs, abs_of_nonneg hx_nonneg]
      let k_s : MonoidAlgebra ℂ Γ := MonoidAlgebra.single s.1 (x s : ℂ)
      have hdom_s : ∀ γ : Γ, ‖k_s.coeff γ‖ ≤ ((embed x).coeff γ).re := by
        intro γ
        dsimp [k_s]
        rw [Finsupp.single_apply, hembed_coeff]
        by_cases h : s.1 = γ
        · subst h
          simp only [↓reduceIte, s.2, ↓reduceDIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hx_nonneg, Complex.ofReal_re, le_refl]
        · simp only [h, ↓reduceIte, norm_zero]
          split_ifs with hγ
          · exact hx.1 ⟨γ, hγ⟩
          · simp
      have hgram_ks : (((groupInvolution k_s * k_s) ^ j).coeff 1).re = (x s) ^ (2 * j) := by
        have hprod_ks : groupInvolution k_s * k_s =
            MonoidAlgebra.single 1 (((x s) ^ 2 : ℝ) : ℂ) := by
          dsimp [k_s]
          rw [groupInvolution_single, MonoidAlgebra.single_mul_single, inv_mul_cancel,
            Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
        rw [hprod_ks]
        have hpow_single : ∀ m : ℕ,
            (MonoidAlgebra.single (1 : Γ) (((x s) ^ 2 : ℝ) : ℂ)) ^ m =
              MonoidAlgebra.single (1 : Γ) (((x s) ^ (2 * m) : ℝ) : ℂ) := by
          intro m
          induction m with
          | zero => simp [MonoidAlgebra.one_def]
          | succ m ih =>
              rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← Complex.ofReal_mul,
                ← pow_add]
              congr 2
        rw [hpow_single j, MonoidAlgebra.coeff_single]
        simp only [Finsupp.single_eq_same, Complex.ofReal_re]
      have hle_M : (x s) ^ (2 * j) ≤ M := by
        have hx2 := hx.2
        rw [groupGramPow_def] at hx2
        rw [← hgram_ks]
        exact (le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans
            ((wordProd_coeff_one_norm_le (hembed_nonneg x hx.1) hdom_s j).trans hx2))
      have hle_M1 : (x s) ^ (2 * j) ≤ M + 1 := by linarith
      calc x s = ((x s) ^ (2 * j)) ^ (1 / (2 * (j : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nonneg, Nat.cast_mul, Nat.cast_ofNat,
              mul_one_div_cancel (by positivity), Real.rpow_one]
        _ ≤ (M + 1) ^ (1 / (2 * (j : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hle_M1 (by positivity)
    have hK_bounded : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : S → ℝ)]
      refine ⟨(M + 1) ^ (1 / (2 * (j : ℝ))), fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      exact hcoord_bound x hx
    have hK_compact : IsCompact K :=
      Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bounded⟩
    let obj : (S → ℝ) → ℝ := fun x ↦ ∑ s : S, x s * ‖c.coeff s.1‖
    have hobj_cont : Continuous obj :=
      continuous_finset_sum' _ _ fun s _ ↦ (continuous_apply s).mul continuous_const
    obtain ⟨x₀, hx₀_K, hx₀_max⟩ :=
      hK_compact.exists_isMaxOn hK_nonempty hobj_cont.continuousOn
    let b₀ : MonoidAlgebra ℂ Γ := embed x₀
    have hb₀_nonneg : IsNonnegCoeff b₀ := hembed_nonneg x₀ hx₀_K.1
    have hobj_pos : 0 < obj x₀ := by
      obtain ⟨γ₀, hγ₀⟩ := hS_nonempty
      let s₀ : S := ⟨γ₀, hγ₀⟩
      let t₀ : ℝ := M ^ (1 / (2 * (j : ℝ)))
      have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hM_pos _
      let x_test : S → ℝ := Pi.single s₀ t₀
      have hx_test_nonneg : ∀ s : S, 0 ≤ x_test s := by
        intro s
        dsimp [x_test]
        by_cases hs : s = s₀
        · subst hs; simp [ht₀_pos.le]
        · simp [Pi.single_eq_of_ne hs]
      have hemb_test : embed x_test = MonoidAlgebra.single γ₀ (t₀ : ℂ) := by
        ext γ
        rw [hembed_coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hγ : γ ∈ S
        · simp only [hγ, ↓reduceDIte]
          dsimp [x_test]
          by_cases h : γ₀ = γ
          · have hs : (⟨γ, hγ⟩ : S) = s₀ := Subtype.ext h.symm
            simp only [h, ↓reduceIte, hs, Pi.single_eq_same]
          · have hs : (⟨γ, hγ⟩ : S) ≠ s₀ := fun heq ↦ h (congrArg Subtype.val heq).symm
            simp only [h, ↓reduceIte, Pi.single_eq_of_ne hs, Complex.ofReal_zero]
        · have hne : γ₀ ≠ γ := fun h ↦ hγ (h ▸ hγ₀)
          simp [hγ, hne]
      have hgram_test : ((groupGramPow j (embed x_test)).coeff 1).re = M := by
        rw [hemb_test]
        have hprod : groupInvolution (MonoidAlgebra.single γ₀ (t₀ : ℂ)) *
            MonoidAlgebra.single γ₀ (t₀ : ℂ) =
            MonoidAlgebra.single 1 ((t₀ ^ 2 : ℝ) : ℂ) := by
          rw [groupInvolution_single, MonoidAlgebra.single_mul_single, inv_mul_cancel,
            Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
        rw [groupGramPow_def, hprod]
        have hpow_single : ∀ m : ℕ,
            (MonoidAlgebra.single (1 : Γ) ((t₀ ^ 2 : ℝ) : ℂ)) ^ m =
              MonoidAlgebra.single (1 : Γ) ((t₀ ^ (2 * m) : ℝ) : ℂ) := by
          intro m
          induction m with
          | zero => simp [MonoidAlgebra.one_def]
          | succ m ih =>
              rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, ← Complex.ofReal_mul,
                ← pow_add]
              congr 2
        rw [hpow_single j, MonoidAlgebra.coeff_single]
        simp only [Finsupp.single_eq_same, Complex.ofReal_re]
        dsimp [t₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, Nat.cast_mul, Nat.cast_ofNat,
          one_div_mul_cancel (by positivity), Real.rpow_one]
      have hx_test_K : x_test ∈ K := ⟨hx_test_nonneg, hgram_test.le⟩
      have hobj_test : obj x_test = t₀ * ‖c.coeff γ₀‖ := by
        dsimp [obj, x_test]
        rw [Finset.sum_eq_single s₀]
        · simp [s₀]
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
      have hc0_pos : 0 < ‖c.coeff γ₀‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hγ₀)
      calc 0 < t₀ * ‖c.coeff γ₀‖ := mul_pos ht₀_pos hc0_pos
        _ = obj x_test := hobj_test.symm
        _ ≤ obj x₀ := hx₀_max hx_test_K
    have hb₀_gram_eq : ((groupGramPow j b₀).coeff 1).re = M := by
      refine le_antisymm hx₀_K.2 ?_
      by_contra hlt
      push Not at hlt
      have hgram0_nonneg : 0 ≤ ((groupGramPow j b₀).coeff 1).re :=
        (groupGramPow_coeff_one_im_and_nonneg j b₀).2
      let g0 := ((groupGramPow j b₀).coeff 1).re
      have hg0_lt : g0 < M := hlt
      let target : ℝ := (M + g0) / 2
      have htarget_pos : 0 < target := by dsimp [target]; linarith
      have htarget_lt : target < M := by dsimp [target]; linarith
      have hg0_lt_target : g0 < target := by dsimp [target]; linarith
      let s_scale : ℝ := (target / g0) ^ (1 / (2 * (j : ℝ)))
      have hgram_smul : ∀ (α : ℝ) (u : MonoidAlgebra ℂ Γ),
          groupGramPow j ((α : ℂ) • u) = ((α ^ (2 * j) : ℝ) : ℂ) • groupGramPow j u := by
        intro α u
        rw [groupGramPow_def, groupGramPow_def]
        have hinv_s : groupInvolution ((α : ℂ) • u) = (α : ℂ) • groupInvolution u := by
          ext γ; simp
        rw [hinv_s, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_pow,
          ← Complex.ofReal_mul, ← sq, ← Complex.ofReal_pow, ← pow_mul]
      by_cases hg0_zero : g0 = 0
      · have hx2_nonneg : ∀ s : S, 0 ≤ ((2 : ℝ) • x₀) s := by
          intro s
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg zero_le_two (hx₀_K.1 s)
        have hemb2 : embed ((2 : ℝ) • x₀) = ((2 : ℝ) : ℂ) • b₀ := by
          ext γ; simp [b₀, hembed_coeff]
        have hgram2 : ((groupGramPow j (embed ((2 : ℝ) • x₀))).coeff 1).re = 0 := by
          rw [hemb2, hgram_smul 2 b₀, MonoidAlgebra.coeff_smul]
          simp only [Finsupp.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
          change 2 ^ (2 * j) * g0 = 0
          rw [hg0_zero, mul_zero]
        have hx2_K : ((2 : ℝ) • x₀) ∈ K := ⟨hx2_nonneg, by linarith⟩
        have hobj2 : obj ((2 : ℝ) • x₀) = 2 * obj x₀ := by
          dsimp [obj]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          change (2 * x₀ s) * ‖c.coeff s.1‖ = 2 * (x₀ s * ‖c.coeff s.1‖)
          ring
        have hle : obj ((2 : ℝ) • x₀) ≤ obj x₀ := hx₀_max hx2_K
        rw [hobj2] at hle
        linarith
      · have hg0_pos : 0 < g0 := lt_of_le_of_ne hgram0_nonneg (Ne.symm hg0_zero)
        have hs_gt1 : 1 < s_scale :=
          Real.one_lt_rpow ((one_lt_div hg0_pos).mpr hg0_lt_target) (by positivity)
        have hx_sc_nonneg : ∀ s : S, 0 ≤ (s_scale • x₀) s := by
          intro s
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (by positivity) (hx₀_K.1 s)
        have hemb_sc : embed (s_scale • x₀) = (s_scale : ℂ) • b₀ := by
          ext γ; simp [b₀, hembed_coeff]
        have hgram_sc : ((groupGramPow j (embed (s_scale • x₀))).coeff 1).re = target := by
          rw [hemb_sc, hgram_smul s_scale b₀, MonoidAlgebra.coeff_smul]
          simp only [Finsupp.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
          change s_scale ^ (2 * j) * g0 = target
          dsimp [s_scale]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat,
            one_div_mul_cancel (by positivity), Real.rpow_one, div_mul_cancel₀ _ hg0_pos.ne']
        have hx_sc_K : (s_scale • x₀) ∈ K := ⟨hx_sc_nonneg, hgram_sc.symm ▸ htarget_lt.le⟩
        have hobj_sc : obj (s_scale • x₀) = s_scale * obj x₀ := by
          dsimp [obj]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          change (s_scale * x₀ s) * ‖c.coeff s.1‖ = s_scale * (x₀ s * ‖c.coeff s.1‖)
          ring
        have hle : obj (s_scale • x₀) ≤ obj x₀ := hx₀_max hx_sc_K
        rw [hobj_sc] at hle
        nlinarith
    -- Upper bound `obj x₀ ≤ M` via `convolution_hoelder_group`
    have hobj_le_M : obj x₀ ≤ M := by
      have hcs_norm : ∀ z : ℂ, ‖complexSign z‖ ≤ 1 := norm_complexSign_le_one
      have hcs_mul : ∀ z : ℂ, starRingEnd ℂ (complexSign z) * z = (‖z‖ : ℂ) := by
        intro z
        rw [complexSign_def]
        split_ifs with hz
        · simp [hz]
        · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]
      let k : MonoidAlgebra ℂ Γ :=
        ∑ s : S, MonoidAlgebra.single s.1 (complexSign (c.coeff s.1) * b₀.coeff s.1)
      have hk_coeff : ∀ γ : Γ, k.coeff γ = complexSign (c.coeff γ) * b₀.coeff γ := by
        intro γ
        dsimp [k]
        rw [coeff_finset_sum]
        by_cases h : γ ∈ S
        · rw [Finset.sum_eq_single ⟨γ, h⟩]
          · simp [MonoidAlgebra.coeff_single]
          · intro s _ hs
            have hne : s.1 ≠ γ := fun heq ↦ hs (Subtype.ext heq)
            simp [MonoidAlgebra.coeff_single, hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hc0 : c.coeff γ = 0 := Finsupp.notMem_support_iff.mp h
          simp only [hc0, complexSign_zero, zero_mul]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hne : s.1 ≠ γ := fun heq ↦ h (heq ▸ s.2)
          simp [MonoidAlgebra.coeff_single, hne]
      have hdom_k : ∀ γ : Γ, ‖k.coeff γ‖ ≤ (b₀.coeff γ).re := by
        intro γ
        rw [hk_coeff, norm_mul]
        have hc_eq : (b₀.coeff γ) = ((b₀.coeff γ).re : ℂ) :=
          Complex.ext rfl (by simp [(hb₀_nonneg γ).1])
        conv_lhs => rw [hc_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hb₀_nonneg γ).2]
        exact mul_le_of_le_one_left (hb₀_nonneg γ).2 (hcs_norm _)
      have hgram_k_le : ((groupGramPow j k).coeff 1).re ≤ M := by
        rw [← hb₀_gram_eq, groupGramPow_def, groupGramPow_def]
        exact (le_abs_self _).trans
          ((Complex.abs_re_le_norm _).trans (wordProd_coeff_one_norm_le hb₀_nonneg hdom_k j))
      have hgram_k_nonneg : 0 ≤ ((groupGramPow j k).coeff 1).re :=
        (groupGramPow_coeff_one_im_and_nonneg j k).2
      have hlhs_eq : ((groupInvolution k * c).coeff 1).re = obj x₀ := by
        have hmul_c : (groupInvolution k * c).coeff 1 =
            ∑ u ∈ (groupInvolution k).coeff.support, ∑ v ∈ c.coeff.support,
              if u * v = 1 then (groupInvolution k).coeff u * c.coeff v else 0 :=
          MonoidAlgebra.coeff_mul _ _ _
        have hs1 : (groupInvolution k).coeff.support ⊆ S.image Inv.inv := by
          intro u hu
          rw [Finsupp.mem_support_iff, coeff_groupInvolution, hk_coeff] at hu
          by_contra hnot
          have hu' : u⁻¹ ∉ S := fun h ↦ hnot (Finset.mem_image.mpr ⟨u⁻¹, h, inv_inv u⟩)
          have hc0 : c.coeff u⁻¹ = 0 := Finsupp.notMem_support_iff.mp hu'
          simp [hc0] at hu
        have hsub_eq : (∑ u ∈ S.image Inv.inv, ∑ v ∈ c.coeff.support,
            if u * v = 1 then (groupInvolution k).coeff u * c.coeff v else 0) =
            ∑ u ∈ (groupInvolution k).coeff.support, ∑ v ∈ c.coeff.support,
              if u * v = 1 then (groupInvolution k).coeff u * c.coeff v else 0 :=
          (Finset.sum_subset hs1 fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by
            rw [Finsupp.notMem_support_iff.mp hu]; simp).symm
        rw [hmul_c, ← hsub_eq]
        rw [Finset.sum_image (fun x _ y _ h ↦ inv_inj.mp h), Complex.re_sum]
        dsimp [obj]
        rw [← Finset.sum_coe_sort S (fun γ ↦ _)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s.1]
        · simp only [inv_mul_cancel, ↓reduceIte]
          rw [coeff_groupInvolution, inv_inv, hk_coeff,
            starRingEnd_apply, star_mul, ← starRingEnd_apply, ← starRingEnd_apply]
          have hb_conj : starRingEnd ℂ (b₀.coeff s.1) = ((x₀ s : ℝ) : ℂ) := by
            have h1 : b₀.coeff s.1 = ((x₀ s : ℝ) : ℂ) := by
              simp [b₀, hembed_coeff]
            rw [h1, Complex.conj_ofReal]
          rw [hb_conj, mul_assoc (↑(x₀ s) : ℂ), hcs_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
        · intro v _ hv
          have hne : s.1⁻¹ * v ≠ 1 := fun h ↦ hv (inv_mul_eq_one.mp h).symm
          simp [hne]
        · intro hnot; exact absurd s.2 hnot
      have hh := convolution_hoelder_group hj a k
      have hre_le : ((groupInvolution k * c).coeff 1).re ≤
          ‖(groupInvolution k * c).coeff 1‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [hlhs_eq] at hre_le
      calc obj x₀ ≤ ‖(groupInvolution k * c).coeff 1‖ := hre_le
        _ ≤ (((groupGramPow j k).coeff 1).re) ^ (1 / (2 * (j : ℝ))) *
              M ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := hh
        _ ≤ M ^ (1 / (2 * (j : ℝ))) * M ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hgram_k_nonneg hgram_k_le (by positivity))
                (Real.rpow_nonneg hM_pos.le _)
        _ = M := by
              rw [← Real.rpow_add hM_pos]
              have hexp : 1 / (2 * (j : ℝ)) + (2 * (j : ℝ) - 1) / (2 * (j : ℝ)) = 1 := by
                field_simp; ring
              rw [hexp, Real.rpow_one]
    -- First-order variational inequality at `x₀` in direction `+t e_s` (`t ≥ 0`)
    let F₀ : MonoidAlgebra ℂ Γ := groupAltPow j b₀
    have hF₀_nonneg : IsNonnegCoeff F₀ := isNonnegCoeff_groupAltPow j hb₀_nonneg
    have hvar : ∀ s : S, ‖c.coeff s.1‖ ≤ (F₀.coeff s.1).re := by
      intro s
      let g : ℝ → ℝ := fun t ↦
        ((groupGramPow j (b₀ + MonoidAlgebra.single s.1 (t : ℂ))).coeff 1).re
      have hg0 : g 0 = M := by
        dsimp [g]; simp [hb₀_gram_eq]
      have hg_deriv : HasDerivAt g (2 * (j : ℝ) * (F₀.coeff s.1).re) 0 :=
        hasDerivAt_groupGramPow_one hj b₀ s.1
      have hg_cont : ContinuousAt g 0 := hg_deriv.continuousAt
      have hg_pos_nhds : ∀ᶠ t in nhds (0 : ℝ), 0 < g t :=
        hg_cont.eventually (lt_mem_nhds (hg0.symm ▸ hM_pos))
      have hgram_smul : ∀ (α : ℝ) (u : MonoidAlgebra ℂ Γ),
          groupGramPow j ((α : ℂ) • u) = ((α ^ (2 * j) : ℝ) : ℂ) • groupGramPow j u := by
        intro α u
        rw [groupGramPow_def, groupGramPow_def]
        have hinv_s : groupInvolution ((α : ℂ) • u) = (α : ℂ) • groupInvolution u := by
          ext γ; simp
        rw [hinv_s, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_pow,
          ← Complex.ofReal_mul, ← sq, ← Complex.ofReal_pow, ← pow_mul]
      let scale : ℝ → ℝ := fun t ↦ (M / g t) ^ (1 / (2 * (j : ℝ)))
      let φ : ℝ → ℝ := fun t ↦ scale t * (obj x₀ + t * ‖c.coeff s.1‖)
      have hφ_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), φ t ≤ φ 0 := by
        rw [eventually_nhdsWithin_iff]
        refine hg_pos_nhds.mono fun t hgt ht0 ↦ ?_
        have ht_ge : 0 ≤ t := ht0
        let y : S → ℝ := x₀ + t • Pi.single s (1 : ℝ)
        have hy_nonneg : ∀ s' : S, 0 ≤ y s' := by
          intro s'
          change 0 ≤ x₀ s' + t * ((Pi.single s (1 : ℝ) : S → ℝ) s')
          by_cases h : s' = s
          · subst h; simp; linarith [hx₀_K.1 s']
          · simp [Pi.single_eq_of_ne h, hx₀_K.1 s']
        have hemb_y : embed y = b₀ + MonoidAlgebra.single s.1 (t : ℂ) := by
          ext γ
          rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hembed_coeff,
            MonoidAlgebra.coeff_single, Finsupp.single_apply]
          dsimp [b₀]
          rw [hembed_coeff]
          by_cases hγ : γ ∈ S
          · simp only [hγ, ↓reduceDIte]
            dsimp [y]
            simp only [Complex.ofReal_add, Complex.ofReal_mul]
            by_cases h : s.1 = γ
            · have hs : (⟨γ, hγ⟩ : S) = s := Subtype.ext h.symm
              simp only [h, ↓reduceIte, hs, Pi.single_eq_same, Complex.ofReal_one, mul_one]
            · have hs : (⟨γ, hγ⟩ : S) ≠ s := fun heq ↦ h (congrArg Subtype.val heq).symm
              simp only [h, ↓reduceIte, Pi.single_eq_of_ne hs, Complex.ofReal_zero, mul_zero]
          · have hne : s.1 ≠ γ := fun h ↦ hγ (h ▸ s.2)
            simp [hγ, hne]
        let z : S → ℝ := scale t • y
        have hz_nonneg : ∀ s' : S, 0 ≤ z s' :=
          fun s' ↦ mul_nonneg (Real.rpow_nonneg (div_nonneg hM_pos.le hgt.le) _) (hy_nonneg s')
        have hemb_z : embed z = (scale t : ℂ) • embed y := by
          ext γ; simp [z, hembed_coeff]
        have hgram_z : ((groupGramPow j (embed z)).coeff 1).re = M := by
          rw [hemb_z, hgram_smul (scale t) (embed y), MonoidAlgebra.coeff_smul, hemb_y]
          simp only [Finsupp.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
          change (scale t) ^ (2 * j) * g t = M
          dsimp [scale]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hM_pos.le hgt.le), Nat.cast_mul,
            Nat.cast_ofNat, one_div_mul_cancel (by positivity), Real.rpow_one,
            div_mul_cancel₀ _ hgt.ne']
        have hz_K : z ∈ K := ⟨hz_nonneg, hgram_z.le⟩
        have hobj_y : obj y = obj x₀ + t * ‖c.coeff s.1‖ := by
          dsimp [obj, y]
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single s]
          · simp
          · intro s' _ hs'; simp [Pi.single_eq_of_ne hs']
          · intro hnot; exact absurd (Finset.mem_univ s) hnot
        have hobj_z : obj z = φ t := by
          dsimp [φ, z]
          rw [← hobj_y]
          dsimp [obj]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          change (scale t * y s') * ‖c.coeff s'.1‖ = scale t * (y s' * ‖c.coeff s'.1‖)
          ring
        have hφ0 : φ 0 = obj x₀ := by
          dsimp [φ, scale]
          rw [hg0, div_self hM_pos.ne', Real.one_rpow, one_mul, zero_mul, add_zero]
        rw [hφ0, ← hobj_z]
        exact hx₀_max hz_K
      have hscale_deriv : HasDerivAt scale
          (-(2 * (j : ℝ) * (F₀.coeff s.1).re) / (2 * (j : ℝ) * M)) 0 := by
        have hdiv : HasDerivAt (fun t ↦ M / g t)
            ((0 * g 0 - M * (2 * (j : ℝ) * (F₀.coeff s.1).re)) / g 0 ^ 2) 0 :=
          (hasDerivAt_const 0 M).div hg_deriv (hg0.symm ▸ hM_pos.ne')
        have hpos_div : 0 < M / g 0 := by rw [hg0, div_self hM_pos.ne']; exact zero_lt_one
        have hrpow := HasDerivAt.rpow_const hdiv (Or.inl hpos_div.ne') (p := 1 / (2 * (j : ℝ)))
        have heq_deriv : ((0 * g 0 - M * (2 * (j : ℝ) * (F₀.coeff s.1).re)) / g 0 ^ 2) *
            (1 / (2 * (j : ℝ))) * (M / g 0) ^ (1 / (2 * (j : ℝ)) - 1) =
            -(2 * (j : ℝ) * (F₀.coeff s.1).re) / (2 * (j : ℝ) * M) := by
          rw [hg0, div_self hM_pos.ne', Real.one_rpow, mul_one]
          field_simp [hM_pos.ne', (by positivity : (j : ℝ) ≠ 0)]
          ring
        rwa [heq_deriv] at hrpow
      have hlin_deriv : HasDerivAt (fun t ↦ obj x₀ + t * ‖c.coeff s.1‖) (‖c.coeff s.1‖) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖c.coeff s.1‖) |>.const_add (obj x₀)
      have hφ_deriv : HasDerivAt φ
          ((-(2 * (j : ℝ) * (F₀.coeff s.1).re) / (2 * (j : ℝ) * M)) * obj x₀ +
            ‖c.coeff s.1‖) 0 := by
        have hm := hscale_deriv.mul hlin_deriv
        have hsc0 : scale 0 = 1 := by
          dsimp [scale]; rw [hg0, div_self hM_pos.ne', Real.one_rpow]
        have hlin0 : obj x₀ + 0 * ‖c.coeff s.1‖ = obj x₀ := by ring
        rw [hsc0, hlin0, one_mul] at hm
        exact hm
      have hφ_deriv_nonpos :
          (-(2 * (j : ℝ) * (F₀.coeff s.1).re) / (2 * (j : ℝ) * M)) * obj x₀ +
            ‖c.coeff s.1‖ ≤ 0 := by
        have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ t - φ 0))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (nhds ((-(2 * (j : ℝ) * (F₀.coeff s.1).re) / (2 * (j : ℝ) * M)) * obj x₀ +
              ‖c.coeff s.1‖)) := by
          have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).mono_left
            (nhdsWithin_mono (0 : ℝ) fun (x : ℝ) (hx : x ∈ Set.Ioi 0) ↦ ne_of_gt hx)
          simpa only [zero_add] using h0
        have hnonpos_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            t⁻¹ • (φ t - φ 0) ≤ 0 := by
          have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
            nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
          refine (hφ_le.filter_mono hsub).and self_mem_nhdsWithin |>.mono fun t ⟨hle, hpos⟩ ↦ ?_
          rw [smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonpos.mpr hle)
        exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds hnonpos_ev
      have hsimp : (-(2 * (j : ℝ) * (F₀.coeff s.1).re) / (2 * (j : ℝ) * M)) * obj x₀ +
          ‖c.coeff s.1‖ = ‖c.coeff s.1‖ - (F₀.coeff s.1).re * (obj x₀ / M) := by
        have hj_r : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne0
        field_simp [hj_r, hM_pos.ne']
        ring
      rw [hsimp] at hφ_deriv_nonpos
      have h1 : ‖c.coeff s.1‖ ≤ (F₀.coeff s.1).re * (obj x₀ / M) := by linarith
      have hratio_le1 : obj x₀ / M ≤ 1 := (div_le_one hM_pos).mpr hobj_le_M
      exact h1.trans (mul_le_of_le_one_right (hF₀_nonneg s.1).2 hratio_le1)
    refine ⟨b₀, hb₀_nonneg, ?_, ?_, ?_⟩
    · intro γ hcn
      have hnotS : γ ∉ S := fun h ↦ (Finsupp.mem_support_iff.mp h) hcn
      dsimp [b₀]
      simp [hembed_coeff, hnotS]
    · exact Complex.ext
        (hb₀_gram_eq.trans rfl)
        ((groupGramPow_coeff_one_im_and_nonneg j b₀).1.trans hM_im.symm)
    · intro γ
      refine ⟨(hF₀_nonneg γ).1, ?_⟩
      by_cases hγ : γ ∈ S
      · exact hvar ⟨γ, hγ⟩
      · have hc0 : c.coeff γ = 0 := Finsupp.notMem_support_iff.mp hγ
        rw [hc0, norm_zero]
        exact (hF₀_nonneg γ).2

end GroupLightTheorem

end Papers.arxiv_2105_11642
