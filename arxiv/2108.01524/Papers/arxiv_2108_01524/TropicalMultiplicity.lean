module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Maxwell, "Generalising Kapranov's
   theorem for tropical geometry over hyperfields", arXiv:2108.01524,
   https://arxiv.org/abs/2108.01524, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.018.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01524.KrasnerMultiplicity

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Tropical Root-Multiplicity Bound and Valuation RAC Criterion

This module establishes the root-multiplicity bound over `MaxTropHyper G` for any linearly ordered
abelian group `G`, together with Proposition 4.2, Lemma 4.3, and the classical tropicalization RAC
criterion (Example 2.27) of James Maxwell, *Generalising Kapranov's theorem for tropical geometry
over hyperfields* (`arXiv:2108.01524v3`, *Journal of Algebra* 637 (2024)), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2108_01524.maxTropHyper_hasMultiplicityBound`: root-multiplicity bound
  `∑' b, p.rootMult b ≤ p.natDegree` over `MaxTropHyper G`.
- `Papers.arxiv_2108_01524.prop_b_field_rootMult_le`,
  `Papers.arxiv_2108_01524.prop_b_field_rootMult_eq_of_splits_local`,
  `Papers.arxiv_2108_01524.prop_b_field_rootMult_eq_of_splits`: Baker and Lorscheid's fiberwise
  root-multiplicity inequality and splitting equality for `f : DiscreteHyper K → H`.
- `Papers.arxiv_2108_01524.lemma_local_back_inclusion_of_bound`,
  `Papers.arxiv_2108_01524.lemma_local_back_inclusion`,
  `Papers.arxiv_2108_01524.isRelAlgClosed_of_isAlgClosed_of_hasMultiplicityBound`: local backward
  variety inclusion `V(f_*(p)) ⊆ f(V(p))` and RAC criterion from an algebraically closed field.
- `Papers.arxiv_2108_01524.isRelAlgClosed_toMaxTropHyperHom`: every additive valuation on an
  algebraically closed field induces a RAC tropicalization homomorphism `K → MaxTropHyper G`.

## Source correspondence

`main.tex` (`arXiv:2108.01524v3`):
- Section 2.4 (`\label{trop}`, lines 421–423): `isRelAlgClosed_toMaxTropHyperHom`.
- Section 4 (`\label{propB}` and `\label{localbackinclusion}`, lines 638–662):
  `maxTropHyper_hasMultiplicityBound`, `prop_b_field_rootMult_le`,
  `prop_b_field_rootMult_eq_of_splits_local`, `prop_b_field_rootMult_eq_of_splits`,
  `lemma_local_back_inclusion_of_bound`, `lemma_local_back_inclusion`,
  `isRelAlgClosed_of_isAlgClosed_of_hasMultiplicityBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_01524

open Hyperstructure Polynomial

/-! ### Section 1: Multiplicity Bound over `MaxTropHyper G` -/

section MaxTropMul

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma maxTrop_mul_lt_mul_left {z x y : MaxTropHyper G} (hz : z ≠ 0) :
    z * x < z * y ↔ x < y := by
  rcases (MaxTropHyper.eq_zero_or_exists_ofVal z).resolve_left hz with ⟨gz, rfl⟩
  rcases MaxTropHyper.eq_zero_or_exists_ofVal x with rfl | ⟨gx, rfl⟩
  · rcases MaxTropHyper.eq_zero_or_exists_ofVal y with rfl | ⟨gy, rfl⟩
    · simp
    · simp only [mul_zero, ← MaxTropHyper.ofVal_add]
      have hpos : (0 : MaxTropHyper G) < MaxTropHyper.ofVal gy :=
        lt_of_le_of_ne (MaxTropHyper.zero_le _) (MaxTropHyper.ofVal_ne_zero _).symm
      have hpos' : (0 : MaxTropHyper G) < MaxTropHyper.ofVal (gz + gy) :=
        lt_of_le_of_ne (MaxTropHyper.zero_le _) (MaxTropHyper.ofVal_ne_zero _).symm
      exact ⟨fun _ ↦ hpos, fun _ ↦ hpos'⟩
  · rcases MaxTropHyper.eq_zero_or_exists_ofVal y with rfl | ⟨gy, rfl⟩
    · simp only [mul_zero, not_lt_of_ge (MaxTropHyper.zero_le _)]
    · rw [← MaxTropHyper.ofVal_add, ← MaxTropHyper.ofVal_add, MaxTropHyper.ofVal_lt_ofVal,
        MaxTropHyper.ofVal_lt_ofVal]
      exact add_lt_add_iff_left gz

private lemma maxTrop_mul_le_mul_left {z x y : MaxTropHyper G} (hz : z ≠ 0) :
    z * x ≤ z * y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, maxTrop_mul_lt_mul_left hz]

private lemma maxTrop_mul_lt_mul_right {z x y : MaxTropHyper G} (hz : z ≠ 0) :
    x * z < y * z ↔ x < y := by
  rw [mul_comm x z, mul_comm y z, maxTrop_mul_lt_mul_left hz]

private lemma maxTrop_mul_le_mul_right {z x y : MaxTropHyper G} (hz : z ≠ 0) :
    x * z ≤ y * z ↔ x ≤ y := by
  rw [mul_comm x z, mul_comm y z, maxTrop_mul_le_mul_left hz]

private lemma maxTrop_pow_lt_pow_left {b₁ b₂ : MaxTropHyper G} {k : ℕ} (hb₁ : b₁ ≠ 0)
    (hlt : b₁ < b₂) (hk : 0 < k) : b₁ ^ k < b₂ ^ k := by
  rcases (MaxTropHyper.eq_zero_or_exists_ofVal b₁).resolve_left hb₁ with ⟨g₁, rfl⟩
  have hb₂ : b₂ ≠ 0 := fun h ↦ not_lt_of_ge (h ▸ MaxTropHyper.zero_le _) hlt
  rcases (MaxTropHyper.eq_zero_or_exists_ofVal b₂).resolve_left hb₂ with ⟨g₂, rfl⟩
  rw [MaxTropHyper.ofVal_lt_ofVal] at hlt
  rw [← MaxTropHyper.ofVal_nsmul, ← MaxTropHyper.ofVal_nsmul, MaxTropHyper.ofVal_lt_ofVal]
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · simpa using hlt
    · rw [succ_nsmul, succ_nsmul]
      exact add_lt_add (ih hm) hlt

end MaxTropMul

section MaxTropOrder

variable {G : Type*} [LinearOrder G]

private lemma maxTrop_le_max_of_mem_hadd {x y z : MaxTropHyper G} (hz : z ∈ HyperAdd.hadd x y) :
    z ≤ max x y := by
  rcases MaxTropHyper.mem_hadd_iff.mp hz with ⟨rfl, hle⟩ | ⟨_, rfl⟩
  · simpa using hle
  · exact le_rfl

variable [AddCommGroup G]

private noncomputable def tropMaxVal (r : HyperPoly (MaxTropHyper G)) (b : MaxTropHyper G) :
    MaxTropHyper G :=
  if h : r.support.Nonempty then r.support.sup' h fun i ↦ r.coeff i * b ^ i else 0

private lemma tropMaxVal_ne_zero {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) : tropMaxVal r b ≠ 0 := by
  obtain ⟨i, hi⟩ : r.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hr)
  have hne : r.support.Nonempty := ⟨i, hi⟩
  have hle : r.coeff i * b ^ i ≤ tropMaxVal r b := by
    simp only [tropMaxVal, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun k ↦ r.coeff k * b ^ k) hi
  have hterm_ne : r.coeff i * b ^ i ≠ 0 :=
    mul_ne_zero (HyperPoly.mem_support_iff.mp hi) (pow_ne_zero i hb)
  exact fun h0 ↦ hterm_ne (le_antisymm (h0 ▸ hle) (MaxTropHyper.zero_le _))

private lemma term_le_tropMaxVal {r : HyperPoly (MaxTropHyper G)} (b : MaxTropHyper G) (k : ℕ) :
    r.coeff k * b ^ k ≤ tropMaxVal r b := by
  by_cases hk : k ∈ r.support
  · have hne : r.support.Nonempty := ⟨k, hk⟩
    simp only [tropMaxVal, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun i ↦ r.coeff i * b ^ i) hk
  · rw [not_not.mp (mt HyperPoly.mem_support_iff.mpr hk), zero_mul]
    exact MaxTropHyper.zero_le _

private noncomputable def tropArgmax (r : HyperPoly (MaxTropHyper G)) (b : MaxTropHyper G) :
    Finset ℕ :=
  r.support.filter fun i ↦ r.coeff i * b ^ i = tropMaxVal r b

private lemma mem_tropArgmax_iff {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) {k : ℕ} :
    k ∈ tropArgmax r b ↔ r.coeff k * b ^ k = tropMaxVal r b := by
  rw [tropArgmax, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun heq ↦ ⟨HyperPoly.mem_support_iff.mpr fun hc0 ↦ ?_, heq⟩⟩
  rw [hc0, zero_mul] at heq
  exact tropMaxVal_ne_zero hr hb heq.symm

private lemma notMem_tropArgmax_iff {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) {k : ℕ} :
    k ∉ tropArgmax r b ↔ r.coeff k * b ^ k < tropMaxVal r b := by
  rw [mem_tropArgmax_iff hr hb]
  exact ⟨fun hne ↦ lt_of_le_of_ne (term_le_tropMaxVal b k) hne, fun hlt ↦ hlt.ne⟩

private lemma tropArgmax_nonempty {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) : (tropArgmax r b).Nonempty := by
  have hne : r.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hr)
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ r.coeff k * b ^ k)
  refine ⟨i, (mem_tropArgmax_iff hr hb).mpr ?_⟩
  simp only [tropMaxVal, hne, ↓reduceDIte]
  exact heq.symm

private noncomputable def tropImin (r : HyperPoly (MaxTropHyper G)) (b : MaxTropHyper G) : ℕ :=
  if h : (tropArgmax r b).Nonempty then (tropArgmax r b).min' h else 0

private noncomputable def tropImax (r : HyperPoly (MaxTropHyper G)) (b : MaxTropHyper G) : ℕ :=
  if h : (tropArgmax r b).Nonempty then (tropArgmax r b).max' h else 0

private lemma tropImin_mem {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) : tropImin r b ∈ tropArgmax r b := by
  have hne := tropArgmax_nonempty hr hb
  simp only [tropImin, hne, ↓reduceDIte]
  exact Finset.min'_mem _ hne

private lemma tropImax_mem {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) : tropImax r b ∈ tropArgmax r b := by
  have hne := tropArgmax_nonempty hr hb
  simp only [tropImax, hne, ↓reduceDIte]
  exact Finset.max'_mem _ hne

private lemma tropImin_le {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) {k : ℕ} (hk : k ∈ tropArgmax r b) : tropImin r b ≤ k := by
  have hne := tropArgmax_nonempty hr hb
  simp only [tropImin, hne, ↓reduceDIte]
  exact Finset.min'_le _ k hk

private lemma le_tropImax {r : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) {k : ℕ} (hk : k ∈ tropArgmax r b) : k ≤ tropImax r b := by
  have hne := tropArgmax_nonempty hr hb
  simp only [tropImax, hne, ↓reduceDIte]
  exact Finset.le_max' _ k hk

end MaxTropOrder

section MaxTropBound

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma tropImin_imax_step {r q : HyperPoly (MaxTropHyper G)} {b : MaxTropHyper G}
    (hr : r ≠ 0) (hb : b ≠ 0) (hrq : r ∈ HyperPoly.hmul (HyperPoly.linearFactor b) q) :
    tropImin r b = tropImin q b ∧ tropImax r b = tropImax q b + 1 := by
  obtain ⟨hq, -⟩ := HyperPoly.ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hr hrq
  rw [HyperPoly.mem_hmul_linearFactor_iff, MaxTropHyper.neg_eq_self] at hrq
  rcases hrq with ⟨hc0, hcs⟩
  have hterm_succ_le : ∀ m : ℕ,
      r.coeff (m + 1) * b ^ (m + 1) ≤
        max (b * (q.coeff m * b ^ m)) (b * (q.coeff (m + 1) * b ^ (m + 1))) := fun m ↦ by
    have hle := maxTrop_le_max_of_mem_hadd (hcs m)
    have hmul := (maxTrop_mul_le_mul_right (pow_ne_zero (m + 1) hb)).mpr hle
    have h1 : q.coeff m * b ^ (m + 1) = b * (q.coeff m * b ^ m) := by rw [pow_succ]; ac_rfl
    have h2 : b * q.coeff (m + 1) * b ^ (m + 1) = b * (q.coeff (m + 1) * b ^ (m + 1)) := by ac_rfl
    rcases le_total (q.coeff m) (b * q.coeff (m + 1)) with h | h
    · rw [max_eq_right h, h2] at hmul
      exact hmul.trans (le_max_right _ _)
    · rw [max_eq_left h, h1] at hmul
      exact hmul.trans (le_max_left _ _)
  have hall_le : ∀ k : ℕ, r.coeff k * b ^ k ≤ b * tropMaxVal q b := by
    rintro (_ | m)
    · rw [hc0, pow_zero, mul_one, ← mul_one (q.coeff 0), ← pow_zero b]
      exact (maxTrop_mul_le_mul_left hb).mpr (term_le_tropMaxVal b 0)
    · exact (hterm_succ_le m).trans <| max_le
        ((maxTrop_mul_le_mul_left hb).mpr (term_le_tropMaxVal b m))
        ((maxTrop_mul_le_mul_left hb).mpr (term_le_tropMaxVal b (m + 1)))
  let j₀ := tropImin q b
  let j₁ := tropImax q b
  have hj₀_eq : q.coeff j₀ * b ^ j₀ = tropMaxVal q b :=
    (mem_tropArgmax_iff hq hb).mp (tropImin_mem hq hb)
  have hj₁_eq : q.coeff j₁ * b ^ j₁ = tropMaxVal q b :=
    (mem_tropArgmax_iff hq hb).mp (tropImax_mem hq hb)
  have hr_j₀ : r.coeff j₀ * b ^ j₀ = b * tropMaxVal q b := by
    cases h : j₀ with
    | zero =>
      rw [h] at hj₀_eq
      rw [hc0, pow_zero, mul_one, ← hj₀_eq, pow_zero, mul_one]
    | succ m =>
      have hm_lt : q.coeff m * b ^ m < tropMaxVal q b :=
        (notMem_tropArgmax_iff hq hb).mp fun hm ↦ by have := tropImin_le hq hb hm; omega
      rw [h] at hj₀_eq
      have hcmp : q.coeff m < b * q.coeff (m + 1) := by
        apply (maxTrop_mul_lt_mul_right (pow_ne_zero m hb)).mp
        have hrhs : b * q.coeff (m + 1) * b ^ m = q.coeff (m + 1) * b ^ (m + 1) := by
          rw [pow_succ]; ac_rfl
        rw [hrhs, hj₀_eq]
        exact hm_lt
      have hrm := hcs m
      rw [MaxTropHyper.hadd_of_ne hcmp.ne, max_eq_right hcmp.le, Set.mem_singleton_iff] at hrm
      rw [hrm, mul_assoc, hj₀_eq]
  have hr_j₁ : r.coeff (j₁ + 1) * b ^ (j₁ + 1) = b * tropMaxVal q b := by
    have hm_lt : q.coeff (j₁ + 1) * b ^ (j₁ + 1) < tropMaxVal q b :=
      (notMem_tropArgmax_iff hq hb).mp fun hm ↦ by have := le_tropImax hq hb hm; omega
    have hcmp : b * q.coeff (j₁ + 1) < q.coeff j₁ := by
      apply (maxTrop_mul_lt_mul_right (pow_ne_zero j₁ hb)).mp
      have hlhs : b * q.coeff (j₁ + 1) * b ^ j₁ = q.coeff (j₁ + 1) * b ^ (j₁ + 1) := by
        rw [pow_succ]; ac_rfl
      rw [hlhs, hj₁_eq]
      exact hm_lt
    have hrm := hcs j₁
    rw [MaxTropHyper.hadd_of_ne hcmp.ne', max_eq_left hcmp.le, Set.mem_singleton_iff] at hrm
    have hrew : q.coeff j₁ * b ^ (j₁ + 1) = b * (q.coeff j₁ * b ^ j₁) := by rw [pow_succ]; ac_rfl
    rw [hrm, hrew, hj₁_eq]
  have hmax_eq : tropMaxVal r b = b * tropMaxVal q b := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := tropArgmax_nonempty hr hb
      rw [← (mem_tropArgmax_iff hr hb).mp hi]
      exact hall_le i
    · rw [← hr_j₀]
      exact term_le_tropMaxVal b j₀
  have hj₀_mem : j₀ ∈ tropArgmax r b := (mem_tropArgmax_iff hr hb).mpr (hr_j₀.trans hmax_eq.symm)
  have hj₁_mem : j₁ + 1 ∈ tropArgmax r b :=
    (mem_tropArgmax_iff hr hb).mpr (hr_j₁.trans hmax_eq.symm)
  constructor
  · apply le_antisymm (tropImin_le hr hb hj₀_mem)
    by_contra hlt_not
    have hk_lt : tropImin r b < j₀ := Nat.lt_of_not_ge hlt_not
    have hk_eq := (mem_tropArgmax_iff hr hb).mp (tropImin_mem hr hb)
    rw [hmax_eq] at hk_eq
    cases hk : tropImin r b with
    | zero =>
      rw [hk] at hk_lt hk_eq
      have h0_lt : q.coeff 0 * b ^ 0 < tropMaxVal q b :=
        (notMem_tropArgmax_iff hq hb).mp fun hm ↦ by have := tropImin_le hq hb hm; omega
      rw [hc0, pow_zero, mul_one] at hk_eq
      rw [pow_zero, mul_one] at h0_lt
      exact ((maxTrop_mul_lt_mul_left hb).mpr h0_lt).ne hk_eq
    | succ m =>
      rw [hk] at hk_lt hk_eq
      have hm1 : q.coeff m * b ^ m < tropMaxVal q b :=
        (notMem_tropArgmax_iff hq hb).mp fun hm ↦ by have := tropImin_le hq hb hm; omega
      have hm2 : q.coeff (m + 1) * b ^ (m + 1) < tropMaxVal q b :=
        (notMem_tropArgmax_iff hq hb).mp fun hm ↦ by have := tropImin_le hq hb hm; omega
      have hlt_max : max (b * (q.coeff m * b ^ m)) (b * (q.coeff (m + 1) * b ^ (m + 1))) <
          b * tropMaxVal q b :=
        max_lt ((maxTrop_mul_lt_mul_left hb).mpr hm1) ((maxTrop_mul_lt_mul_left hb).mpr hm2)
      exact (lt_of_le_of_lt (hterm_succ_le m) hlt_max).ne hk_eq
  · apply le_antisymm _ (le_tropImax hr hb hj₁_mem)
    by_contra hgt_not
    have hk_gt : j₁ + 1 < tropImax r b := Nat.lt_of_not_ge hgt_not
    have hk_eq := (mem_tropArgmax_iff hr hb).mp (tropImax_mem hr hb)
    rw [hmax_eq] at hk_eq
    cases hk : tropImax r b with
    | zero => omega
    | succ m =>
      rw [hk] at hk_gt hk_eq
      have hm1 : q.coeff m * b ^ m < tropMaxVal q b :=
        (notMem_tropArgmax_iff hq hb).mp fun hm ↦ by have := le_tropImax hq hb hm; omega
      have hm2 : q.coeff (m + 1) * b ^ (m + 1) < tropMaxVal q b :=
        (notMem_tropArgmax_iff hq hb).mp fun hm ↦ by have := le_tropImax hq hb hm; omega
      have hlt_max : max (b * (q.coeff m * b ^ m)) (b * (q.coeff (m + 1) * b ^ (m + 1))) <
          b * tropMaxVal q b :=
        max_lt ((maxTrop_mul_lt_mul_left hb).mpr hm1) ((maxTrop_mul_lt_mul_left hb).mpr hm2)
      exact (lt_of_le_of_lt (hterm_succ_le m) hlt_max).ne hk_eq

private lemma rootMult_maxTrop_le_imax_sub_imin {p : HyperPoly (MaxTropHyper G)}
    {b : MaxTropHyper G} (hp : p ≠ 0) (hb : b ≠ 0) :
    p.rootMult b ≤ tropImax p b - tropImin p b := by
  suffices ∀ n : ℕ, ∀ r : HyperPoly (MaxTropHyper G), r ≠ 0 → r.natDegree = n →
      r.rootMult b ≤ tropImax r b - tropImin r b from
    this p.natDegree p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr hdeg
    by_cases hb_var : b ∈ r.variety
    · obtain ⟨q, hrq, hmult⟩ := HyperPoly.exists_mem_hmul_linearFactor_rootMult_eq hr hb_var
      obtain ⟨hq, hrdeg⟩ := HyperPoly.ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hr hrq
      obtain ⟨hmin_eq, hmax_eq⟩ := tropImin_imax_step hr hb hrq
      have hmin_le_max : tropImin q b ≤ tropImax q b :=
        tropImin_le hq hb (tropImax_mem hq hb)
      have hih := ih q.natDegree (by omega) q hq rfl
      omega
    · rw [HyperPoly.rootMult_of_notMem_variety hb_var]
      exact Nat.zero_le _

private lemma tropImax_le_tropImin_of_lt {p : HyperPoly (MaxTropHyper G)}
    {b₁ b₂ : MaxTropHyper G} (hp : p ≠ 0) (hb₁ : b₁ ≠ 0) (hlt : b₁ < b₂) :
    tropImax p b₁ ≤ tropImin p b₂ := by
  have hb₂ : b₂ ≠ 0 := fun h ↦ not_lt_of_ge (h ▸ MaxTropHyper.zero_le _) hlt
  let i := tropImax p b₁
  let j := tropImin p b₂
  by_contra hgt_not
  have hji : j < i := Nat.lt_of_not_ge hgt_not
  let d := i - j
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hji
  have hij : j + d = i := Nat.add_sub_of_le hji.le
  have hi_eq : p.coeff i * b₁ ^ i = tropMaxVal p b₁ :=
    (mem_tropArgmax_iff hp hb₁).mp (tropImax_mem hp hb₁)
  have hj_eq : p.coeff j * b₂ ^ j = tropMaxVal p b₂ :=
    (mem_tropArgmax_iff hp hb₂).mp (tropImin_mem hp hb₂)
  have h1 : p.coeff j * b₁ ^ j ≤ (p.coeff i * b₁ ^ d) * b₁ ^ j := by
    calc p.coeff j * b₁ ^ j ≤ tropMaxVal p b₁ := term_le_tropMaxVal b₁ j
      _ = p.coeff i * b₁ ^ i := hi_eq.symm
      _ = (p.coeff i * b₁ ^ d) * b₁ ^ j := by rw [← hij, pow_add]; ac_rfl
  have h2 : (p.coeff i * b₂ ^ d) * b₂ ^ j ≤ p.coeff j * b₂ ^ j := by
    calc (p.coeff i * b₂ ^ d) * b₂ ^ j = p.coeff i * b₂ ^ i := by rw [← hij, pow_add]; ac_rfl
      _ ≤ tropMaxVal p b₂ := term_le_tropMaxVal b₂ i
      _ = p.coeff j * b₂ ^ j := hj_eq.symm
  have hcj_le : p.coeff j ≤ p.coeff i * b₁ ^ d :=
    (maxTrop_mul_le_mul_right (pow_ne_zero j hb₁)).mp h1
  have hci_le : p.coeff i * b₂ ^ d ≤ p.coeff j :=
    (maxTrop_mul_le_mul_right (pow_ne_zero j hb₂)).mp h2
  have hci_ne : p.coeff i ≠ 0 :=
    HyperPoly.mem_support_iff.mp ((Finset.mem_filter.mp (tropImax_mem hp hb₁)).1)
  have hpow_le : b₂ ^ d ≤ b₁ ^ d :=
    (maxTrop_mul_le_mul_left hci_ne).mp (hci_le.trans hcj_le)
  exact not_lt_of_ge hpow_le (maxTrop_pow_lt_pow_left hb₁ hlt hd_pos)

/-- Every tropical hyperfield `MaxTropHyper G` over a linearly ordered abelian group `G`
satisfies the root-multiplicity bound `∑' b, p.rootMult b ≤ p.natDegree`. -/
theorem maxTropHyper_hasMultiplicityBound : HyperPoly.HasMultiplicityBound (MaxTropHyper G) := by
  classical
  rw [HyperPoly.hasMultiplicityBound_iff]
  intro p hp
  rw [HyperPoly.totalRootMult_def, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← Nat.cast_sum, Nat.cast_le]
  have hne : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt HyperPoly.support_eq_empty.mp hp)
  let k₀ := p.support.min' hne
  have hk₀_le : k₀ ≤ p.natDegree :=
    HyperPoly.le_natDegree_of_ne_zero (HyperPoly.mem_support_iff.mp (Finset.min'_mem _ hne))
  have h0_eq : p.rootMult 0 = k₀ := rootMult_zero_eq_min_support hp
  let F' := F.erase 0
  let I : MaxTropHyper G → Finset ℕ := fun b ↦ Finset.Ico (tropImin p b) (tropImax p b)
  have hsum_F : ∑ b ∈ F, p.rootMult b ≤ k₀ + ∑ b ∈ F', p.rootMult b := by
    by_cases h0F : (0 : MaxTropHyper G) ∈ F
    · rw [← Finset.add_sum_erase F (fun b ↦ p.rootMult b) h0F, h0_eq]
    · dsimp only [F']
      rw [Finset.erase_eq_of_notMem h0F]
      exact Nat.le_add_left _ _
  have hcard_le : ∀ b ∈ F', p.rootMult b ≤ (I b).card := fun b hb ↦ by
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    simpa [I, Nat.card_Ico] using rootMult_maxTrop_le_imax_sub_imin hp hb0
  have hsub : ∀ b ∈ F', I b ⊆ Finset.Ico k₀ p.natDegree := fun b hb ↦ by
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    have hmin_sup : tropImin p b ∈ p.support := (Finset.mem_filter.mp (tropImin_mem hp hb0)).1
    have hmax_sup : tropImax p b ∈ p.support := (Finset.mem_filter.mp (tropImax_mem hp hb0)).1
    exact Finset.Ico_subset_Ico
      (Finset.min'_le p.support _ hmin_sup)
      (HyperPoly.le_natDegree_of_ne_zero (HyperPoly.mem_support_iff.mp hmax_sup))
  have hdisj : (F' : Set (MaxTropHyper G)).PairwiseDisjoint I := by
    intro b₁ hb₁ b₂ hb₂ hne
    have hb₁0 : b₁ ≠ 0 := Finset.ne_of_mem_erase hb₁
    have hb₂0 : b₂ ≠ 0 := Finset.ne_of_mem_erase hb₂
    refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
    rw [Finset.mem_Ico] at hm₁ hm₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := tropImax_le_tropImin_of_lt hp hb₁0 hlt; omega
    · have := tropImax_le_tropImin_of_lt hp hb₂0 hgt; omega
  have hbiU_sub : F'.biUnion I ⊆ Finset.Ico k₀ p.natDegree :=
    Finset.biUnion_subset.mpr hsub
  have hsum_F' : ∑ b ∈ F', p.rootMult b ≤ p.natDegree - k₀ := by
    calc ∑ b ∈ F', p.rootMult b ≤ ∑ b ∈ F', (I b).card := Finset.sum_le_sum hcard_le
      _ = (F'.biUnion I).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.Ico k₀ p.natDegree).card := Finset.card_le_card hbiU_sub
      _ = p.natDegree - k₀ := Nat.card_Ico k₀ p.natDegree
  omega

end MaxTropBound

/-! ### Section 2: Proposition 4.2, Lemma 4.3, and Classical Tropicalization (Example 2.27) -/

/-- Baker and Lorscheid's fiberwise root-multiplicity inequality for any hyperfield homomorphism
`f : DiscreteHyper K → H` from a field `K`. -/
theorem prop_b_field_rootMult_le {K H : Type*} [Field K] [KrasnerHyperfield H]
    (f : HyperringHom (DiscreteHyper K) H) (p : K[X]) (b : H) :
    (∑' a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.1 : ℕ∞)) ≤
      (((p.toHyperPoly).map f).rootMult b : ℕ∞) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · exact Polynomial.sum_rootMultiplicity_le_rootMult_map f hp b

/-- Baker and Lorscheid's fiberwise root-multiplicity equality for a splitting polynomial `p ∈ K[X]`
whose pushforward `f_*(p)` satisfies the local multiplicity bound. -/
theorem prop_b_field_rootMult_eq_of_splits_local {K H : Type*} [Field K] [KrasnerHyperfield H]
    (f : HyperringHom (DiscreteHyper K) H) (p : K[X])
    (hbound : ((p.toHyperPoly).map f).totalRootMult ≤ (((p.toHyperPoly).map f).natDegree : ℕ∞))
    (hsplits : p.Splits) (b : H) :
    (∑' a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.1 : ℕ∞)) =
      (((p.toHyperPoly).map f).rootMult b : ℕ∞) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · rw [HyperPoly.natDegree_map, Polynomial.natDegree_toHyperPoly] at hbound
    exact Polynomial.sum_rootMultiplicity_eq_rootMult_map_of_splits f hp hbound hsplits b

/-- Baker and Lorscheid's fiberwise root-multiplicity equality for a splitting polynomial `p ∈ K[X]`
when `H` satisfies `HyperPoly.HasMultiplicityBound`. -/
theorem prop_b_field_rootMult_eq_of_splits {K H : Type*} [Field K] [KrasnerHyperfield H]
    (hbnd : HyperPoly.HasMultiplicityBound H) (f : HyperringHom (DiscreteHyper K) H) (p : K[X])
    (hsplits : p.Splits) (b : H) :
    (∑' a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.1 : ℕ∞)) =
      (((p.toHyperPoly).map f).rootMult b : ℕ∞) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hp_map : (p.toHyperPoly).map f ≠ 0 := by
      rwa [ne_eq, HyperPoly.map_eq_zero_iff, Polynomial.toHyperPoly_eq_zero_iff]
    exact prop_b_field_rootMult_eq_of_splits_local f p
      (HyperPoly.hasMultiplicityBound_iff.mp hbnd _ hp_map) hsplits b

/-- Local backward variety inclusion `V(f_*(p)) ⊆ f(V(p))` for a nonzero splitting polynomial
`p ∈ K[X]` whose pushforward satisfies the local multiplicity bound. -/
theorem lemma_local_back_inclusion_of_bound {K H : Type*} [Field K] [KrasnerHyperfield H]
    (f : HyperringHom (DiscreteHyper K) H) {p : K[X]} (hp : p ≠ 0)
    (hbound : ((p.toHyperPoly).map f).totalRootMult ≤ (((p.toHyperPoly).map f).natDegree : ℕ∞))
    (hsplits : p.Splits) :
    ((p.toHyperPoly).map f).variety ⊆ f '' (p.toHyperPoly).variety := by
  intro b hb
  have hp_map : (p.toHyperPoly).map f ≠ 0 := by
    rwa [ne_eq, HyperPoly.map_eq_zero_iff, Polynomial.toHyperPoly_eq_zero_iff]
  have hpos_nat : 0 < ((p.toHyperPoly).map f).rootMult b :=
    (HyperPoly.rootMult_pos_iff hp_map).mpr hb
  have htsum_ne : (∑' a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.1 : ℕ∞)) ≠ 0 := by
    rw [prop_b_field_rootMult_eq_of_splits_local f p hbound hsplits b]
    exact Nat.cast_ne_zero.mpr hpos_nat.ne'
  have hex : ∃ a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.1 : ℕ∞) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htsum_ne (tsum_eq_zero_iff.mpr hall)
  rcases hex with ⟨⟨a, hab⟩, ha_ne⟩
  have ha_pos : 0 < p.rootMultiplicity a := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ha_ne)
  exact ⟨⟨a⟩, Polynomial.mem_variety_toHyperPoly_iff.mpr ((Polynomial.rootMultiplicity_pos hp).mp
    ha_pos), hab⟩

/-- Local backward variety inclusion `V(f_*(p)) ⊆ f(V(p))` for a nonzero splitting polynomial
`p ∈ K[X]` when `H` satisfies `HyperPoly.HasMultiplicityBound`. -/
theorem lemma_local_back_inclusion {K H : Type*} [Field K] [KrasnerHyperfield H]
    (hbnd : HyperPoly.HasMultiplicityBound H) (f : HyperringHom (DiscreteHyper K) H)
    {p : K[X]} (hp : p ≠ 0) (hsplits : p.Splits) :
    ((p.toHyperPoly).map f).variety ⊆ f '' (p.toHyperPoly).variety := by
  have hp_map : (p.toHyperPoly).map f ≠ 0 := by
    rwa [ne_eq, HyperPoly.map_eq_zero_iff, Polynomial.toHyperPoly_eq_zero_iff]
  exact lemma_local_back_inclusion_of_bound f hp
    (HyperPoly.hasMultiplicityBound_iff.mp hbnd _ hp_map) hsplits

/-- Every hyperfield homomorphism `f : DiscreteHyper K → H` from an algebraically closed field `K`
into a hyperfield `H` satisfying `HyperPoly.HasMultiplicityBound` is RAC. -/
theorem isRelAlgClosed_of_isAlgClosed_of_hasMultiplicityBound {K H : Type*} [Field K]
    [IsAlgClosed K] [KrasnerHyperfield H] (hbnd : HyperPoly.HasMultiplicityBound H)
    (f : HyperringHom (DiscreteHyper K) H) : IsRelAlgClosed f := by
  rw [isRelAlgClosed_iff]
  intro p hp b hb
  obtain ⟨p₀, rfl⟩ := Polynomial.equivHyperPoly.surjective p
  rw [Polynomial.equivHyperPoly_apply] at hp hb ⊢
  have hp₀ : p₀ ≠ 0 := mt Polynomial.toHyperPoly_eq_zero_iff.mpr hp
  exact lemma_local_back_inclusion hbnd f hp₀ (IsAlgClosed.splits p₀) hb

/-- Every additive valuation `v : AddValuation K (WithTop G)` on an algebraically closed field `K`
with values in a linearly ordered abelian group `G` induces a RAC tropicalization homomorphism
`v.toMaxTropHyperHom : DiscreteHyper K → MaxTropHyper G`. -/
theorem isRelAlgClosed_toMaxTropHyperHom {K G : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (v : AddValuation K (WithTop G)) :
    IsRelAlgClosed v.toMaxTropHyperHom :=
  isRelAlgClosed_of_isAlgClosed_of_hasMultiplicityBound maxTropHyper_hasMultiplicityBound
    v.toMaxTropHyperHom

end Papers.arxiv_2108_01524
