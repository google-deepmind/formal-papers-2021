module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ashwin Nayak, "Deterministic Algorithms for the Hidden Subgroup Problem", arXiv:2104.14436 (v3),
https://arxiv.org/abs/2104.14436 (DOI: 10.26421/QIC22.9-10-3). Original paper copyright (c)
2021-2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Computability.QueryComplexity.HiddenSubgroup
public import PaperLib.GroupTheory.SubsetProduct.GeneratingPair

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log

/-!
# Subgroup-Dependent Collision-Finding Algorithms for the Hidden Subgroup Problem

This module formalizes Section 5 (``) and the collision-finding core
of Section 6 (``, ``) of Ashwin Nayak, *"Deterministic Algorithms
for the Hidden Subgroup Problem"*, `arXiv:2104.14436v3` (`main.tex`).

## Main declarations

- `Papers.arxiv_2104_14436.lem_pigeon_hole`: subgroup product pigeonhole dichotomy
  (``, Lemma 5.1).
- `Papers.arxiv_2104_14436.InScaleWindow`, `Papers.arxiv_2104_14436.inScaleWindow_nat_iff`,
  `Papers.arxiv_2104_14436.inScaleWindow_neg_one_iff`,
  `Papers.arxiv_2104_14436.exists_inScaleWindow_of_dvd_of_lt`:
  dyadic subgroup order scale window and integer/negative-one characterizations.
- `Papers.arxiv_2104_14436.findNewCollisionStep`,
  `Papers.arxiv_2104_14436.findNewCollisionLoop`,
  `Papers.arxiv_2104_14436.findNewCollision`: Algorithm 3 (`Find-New-Collision`,
  ``).
- `Papers.arxiv_2104_14436.findCollision`: Algorithm 1 (`Find-Collision`, ``),
  defined as `findNewCollision G S ⊥`.
- `Papers.arxiv_2104_14436.thm_fnc`: Theorem 6.2 (``), establishing soundness,
  completeness, and abelian $O(\sqrt{\kappa n / m})$ and non-abelian
  $O(\sqrt{(\kappa n / m) \ln(\kappa n / m)})$ query complexity bounds for `findNewCollision`.
- `Papers.arxiv_2104_14436.thm_fc`, `Papers.arxiv_2104_14436.thm_fc_abelian`,
  `Papers.arxiv_2104_14436.thm_fc_non_abelian`,
  `Papers.arxiv_2104_14436.thm_fc_non_abelian_subgroup`,
  `Papers.arxiv_2104_14436.thm_fc_clt`: Theorem 5.2 (``) and the CLT corollary.

## Source correspondence

- `` (`main.tex`, Lemma 5.1):
  `Papers.arxiv_2104_14436.lem_pigeon_hole`.
- ``, `` (`main.tex`, Algorithm 1 &
  Theorem 5.2): `Papers.arxiv_2104_14436.findCollision`, `Papers.arxiv_2104_14436.thm_fc`,
  `Papers.arxiv_2104_14436.thm_fc_abelian`, `Papers.arxiv_2104_14436.thm_fc_non_abelian`,
  `Papers.arxiv_2104_14436.thm_fc_non_abelian_subgroup`, `Papers.arxiv_2104_14436.thm_fc_clt`.
- ``, `` (`main.tex`, Algorithm 3 &
  Theorem 6.2): `Papers.arxiv_2104_14436.findNewCollisionStep`,
  `Papers.arxiv_2104_14436.findNewCollisionLoop`, `Papers.arxiv_2104_14436.findNewCollision`,
  `Papers.arxiv_2104_14436.thm_fnc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_14436

open QueryComplexity
open scoped Pointwise

attribute [local instance] Subgroup.fintypeOfFinite

section PigeonholeAndScaleWindow

/-- Subgroup product pigeonhole dichotomy: if `G₁, H` are subgroups of a finite group `G` with
`Fintype.card G / Fintype.card H ≤ Fintype.card G₁`, then either
`(G₁ : Set G) * (H : Set G) = Set.univ` or `1 < Fintype.card ↥(G₁ ⊓ H)`. -/
theorem lem_pigeon_hole {G : Type*} [Group G] [Fintype G] (G₁ H : Subgroup G)
    (hcard : Fintype.card G / Fintype.card H ≤ Fintype.card G₁) :
    (G₁ : Set G) * (H : Set G) = Set.univ ∨ 1 < Fintype.card ↥(G₁ ⊓ H) :=
  Subgroup.mul_eq_univ_or_card_inf_gt_one G₁ H hcard

/-- Dyadic subgroup-order scale window at scale `k : ℤ` in a group of order `n : ℕ`:
`(n : ℚ) / 2 ^ (k + 1) ≤ d ≤ (n : ℚ) / (⌊(2 : ℚ) ^ k⌋ + 1)`. -/
def InScaleWindow (n : ℕ) (k : ℤ) (d : ℕ) : Prop :=
  (n : ℚ) / (2 : ℚ) ^ (k + 1) ≤ (d : ℚ) ∧
    (d : ℚ) ≤ (n : ℚ) / ((Int.floor ((2 : ℚ) ^ k) : ℚ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.InScaleWindow`. -/
lemma inScaleWindow_def (n : ℕ) (k : ℤ) (d : ℕ) :
    InScaleWindow n k d ↔
      (n : ℚ) / (2 : ℚ) ^ (k + 1) ≤ (d : ℚ) ∧
        (d : ℚ) ≤ (n : ℚ) / ((Int.floor ((2 : ℚ) ^ k) : ℚ) + 1) := Iff.rfl

/-- Characterization of `InScaleWindow` at non-negative integer scales `k : ℕ`. -/
theorem inScaleWindow_nat_iff (n k d : ℕ) :
    InScaleWindow n (k : ℤ) d ↔ n ≤ 2 ^ (k + 1) * d ∧ (2 ^ k + 1) * d ≤ n := by
  rw [inScaleWindow_def]
  have hpow1 : (2 : ℚ) ^ ((k : ℤ) + 1) = ((2 ^ (k + 1) : ℕ) : ℚ) := by norm_cast
  have hpow0 : (2 : ℚ) ^ (k : ℤ) = (((2 ^ k : ℕ) : ℤ) : ℚ) := by norm_cast
  have hfl : (Int.floor ((2 : ℚ) ^ (k : ℤ)) : ℚ) + 1 = ((2 ^ k + 1 : ℕ) : ℚ) := by
    rw [hpow0, Int.floor_intCast]; norm_cast
  rw [hpow1, hfl, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  norm_cast; rw [mul_comm (2 ^ (k + 1)) d, mul_comm (2 ^ k + 1) d]

/-- Characterization of `InScaleWindow` at scale `-1 : ℤ`. -/
theorem inScaleWindow_neg_one_iff (n d : ℕ) : InScaleWindow n (-1 : ℤ) d ↔ d = n := by
  rw [inScaleWindow_def]
  have hfl : Int.floor ((2 : ℚ) ^ (-1 : ℤ)) = 0 := by rw [Int.floor_eq_iff]; norm_num
  have hpow : (2 : ℚ) ^ ((-1 : ℤ) + 1) = 1 := by norm_num
  rw [hfl, hpow]; norm_num; omega

/-- Every proper divisor `d` of `n` (`0 < d < n`) lies in
`InScaleWindow n (Nat.clog 2 (n / d) - 1) d`. -/
theorem exists_inScaleWindow_of_dvd_of_lt {n d : ℕ} (hdpos : 0 < d) (hdvd : d ∣ n)
    (hlt : d < n) : InScaleWindow n ((Nat.clog 2 (n / d) : ℤ) - 1) d := by
  have hclog1 : 1 ≤ Nat.clog 2 (n / d) :=
    Nat.clog_pos (by decide) ((Nat.lt_div_iff_mul_lt' hdvd 1).mpr (by have := hdpos; omega))
  set m : ℕ := Nat.clog 2 (n / d) - 1
  rw [show ((Nat.clog 2 (n / d) : ℤ) - 1) = (m : ℤ) by omega, inScaleWindow_nat_iff]
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  refine ⟨?_, ?_⟩
  · have hle : n / d ≤ 2 ^ (m + 1) := by
      rw [show m + 1 = Nat.clog 2 (n / d) by omega]; exact Nat.le_pow_clog (by decide) (n / d)
    calc n = d * (n / d) := hn_eq.symm
      _ ≤ d * 2 ^ (m + 1) := Nat.mul_le_mul_left d hle
      _ = 2 ^ (m + 1) * d := mul_comm _ _
  · have hlt_pow : 2 ^ m < n / d :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : m < Nat.clog 2 (n / d))
    calc (2 ^ m + 1) * d ≤ (n / d) * d := Nat.mul_le_mul_right d hlt_pow
      _ = n := by rw [mul_comm, hn_eq]

end PigeonholeAndScaleWindow

section AlgorithmDefinitions

/-- Finite set of subgroups `G₁ ≤ G` in `InScaleWindow (Fintype.card G) k` with `G₁ ⊓ H₁ = ⊥`. -/
noncomputable def eligibleSubgroups (G : Type*) [Group G] [Fintype G]
    (H₁ : Subgroup G) (k : ℤ) : Finset (Subgroup G) := by
  classical
  let : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact (Set.toFinite { G₁ : Subgroup G |
    InScaleWindow (Fintype.card G) k (Fintype.card G₁) ∧ G₁ ⊓ H₁ = ⊥ }).toFinset

/-- Definitional unfolding of `Papers.arxiv_2104_14436.eligibleSubgroups`. -/
lemma eligibleSubgroups_def (G : Type*) [Group G] [Fintype G]
    (H₁ : Subgroup G) (k : ℤ) :
    eligibleSubgroups G H₁ k = by
      classical
      let : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
      exact (Set.toFinite { G₁ : Subgroup G |
        InScaleWindow (Fintype.card G) k (Fintype.card G₁) ∧ G₁ ⊓ H₁ = ⊥ }).toFinset := rfl

private lemma mem_eligibleSubgroups {G : Type*} [Group G] [Fintype G]
    {H₁ : Subgroup G} {k : ℤ} {G₁ : Subgroup G} :
    G₁ ∈ eligibleSubgroups G H₁ k ↔
      InScaleWindow (Fintype.card G) k (Fintype.card G₁) ∧ G₁ ⊓ H₁ = ⊥ := by
  classical
  rw [eligibleSubgroups_def]
  exact Set.Finite.mem_toFinset _

/-- Finite set of generating pairs `(S₁, S₂)` of `G₁` inside `G₁.toFinset ×ˢ G₁.toFinset`. -/
noncomputable def validGenPairs {G : Type*} [Group G] [Fintype G]
    (G₁ : Subgroup G) : Finset (Finset G × Finset G) := by
  classical
  exact (G₁.toFinset.powerset ×ˢ G₁.toFinset.powerset).filter
    (fun p ↦ ∀ g ∈ G₁, ∃ x ∈ p.1, ∃ y ∈ p.2, x * y = g)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.validGenPairs`. -/
lemma validGenPairs_def {G : Type*} [Group G] [Fintype G] (G₁ : Subgroup G) :
    validGenPairs G₁ = by
      classical
      exact (G₁.toFinset.powerset ×ˢ G₁.toFinset.powerset).filter
        (fun p ↦ ∀ g ∈ G₁, ∃ x ∈ p.1, ∃ y ∈ p.2, x * y = g) := rfl

/-- Non-emptiness of `validGenPairs G₁`, witnessed by `(G₁.toFinset, G₁.toFinset)`. -/
lemma validGenPairs_nonempty {G : Type*} [Group G] [Fintype G] (G₁ : Subgroup G) :
    (validGenPairs G₁).Nonempty := by
  classical
  rw [validGenPairs_def]
  refine ⟨(G₁.toFinset, G₁.toFinset), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.mem_powerset.mpr Finset.Subset.rfl⟩, fun g hg ↦ ?_⟩⟩
  exact ⟨g, (Subgroup.mem_toFinset G₁ g).mpr hg, 1, (Subgroup.mem_toFinset G₁ 1).mpr G₁.one_mem,
    mul_one g⟩

/-- Generating pair `(S₁, S₂)` for subgroup `G₁ ≤ G` minimizing `max S₁.card S₂.card`. -/
noncomputable def chooseGenPair {G : Type*} [Group G] [Fintype G]
    (G₁ : Subgroup G) : Finset G × Finset G :=
  Classical.choose (Finset.exists_min_image (validGenPairs G₁)
    (fun p ↦ max p.1.card p.2.card) (validGenPairs_nonempty G₁))

/-- Definitional unfolding of `Papers.arxiv_2104_14436.chooseGenPair`. -/
lemma chooseGenPair_def {G : Type*} [Group G] [Fintype G] (G₁ : Subgroup G) :
    chooseGenPair G₁ =
      Classical.choose (Finset.exists_min_image (validGenPairs G₁)
        (fun p ↦ max p.1.card p.2.card) (validGenPairs_nonempty G₁)) := rfl

private lemma chooseGenPair_spec {G : Type*} [Group G] [Fintype G] (G₁ : Subgroup G) :
    (∀ g ∈ G₁, ∃ x ∈ (chooseGenPair G₁).1, ∃ y ∈ (chooseGenPair G₁).2, x * y = g) ∧
      ∀ T₁ T₂ : Finset G, (∀ x ∈ T₁, x ∈ G₁) → (∀ y ∈ T₂, y ∈ G₁) →
        (∀ g ∈ G₁, ∃ x ∈ T₁, ∃ y ∈ T₂, x * y = g) →
        max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card ≤ max T₁.card T₂.card := by
  classical
  have hspec := Classical.choose_spec (Finset.exists_min_image (validGenPairs G₁)
    (fun p ↦ max p.1.card p.2.card) (validGenPairs_nonempty G₁))
  rw [← chooseGenPair_def G₁] at hspec
  have hmem : (chooseGenPair G₁).1 ∈ G₁.toFinset.powerset ∧
      (chooseGenPair G₁).2 ∈ G₁.toFinset.powerset ∧
      (∀ g ∈ G₁, ∃ x ∈ (chooseGenPair G₁).1, ∃ y ∈ (chooseGenPair G₁).2, x * y = g) := by
    have h1 := hspec.1
    rw [validGenPairs_def, Finset.mem_filter, Finset.mem_product] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  refine ⟨hmem.2.2, fun T₁ T₂ hT₁ hT₂ hTgen ↦ hspec.2 (T₁, T₂) ?_⟩
  rw [validGenPairs_def, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨Finset.mem_powerset.mpr fun x hx ↦ (Subgroup.mem_toFinset G₁ x).mpr (hT₁ x hx),
    Finset.mem_powerset.mpr fun y hy ↦ (Subgroup.mem_toFinset G₁ y).mpr (hT₂ y hy)⟩, hTgen⟩

private lemma chooseGenPair_le_of_sub {G : Type*} [Group G] [Fintype G] (G₁ : Subgroup G)
    {T₁' T₂' : Finset ↥G₁} (hgen' : Subgroup.IsGeneratingPair T₁' T₂') :
    max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card ≤ max T₁'.card T₂'.card := by
  classical
  have hmax := (chooseGenPair_spec G₁).2 (T₁'.image Subtype.val) (T₂'.image Subtype.val)
    (fun x hx ↦ by obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hx; exact x'.2)
    (fun y hy ↦ by obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hy; exact y'.2)
    (fun g hg ↦ by
      obtain ⟨x', hx', y', hy', hxy'⟩ := hgen' ⟨g, hg⟩
      exact ⟨x'.1, Finset.mem_image_of_mem _ hx', y'.1, Finset.mem_image_of_mem _ hy',
        congrArg Subtype.val hxy'⟩)
  exact hmax.trans (max_le_max Finset.card_image_le Finset.card_image_le)

private lemma chooseGenPair_card_le_comm {G : Type*} [Group G] [Fintype G]
    (hcomm : ∀ x y : G, x * y = y * x) (G₁ : Subgroup G) :
    (max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card : ℝ) ≤
      2 * Real.sqrt (Fintype.card G₁) := by
  let instComm : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  obtain ⟨T₁', T₂', hgen', h1', h2'⟩ :=
    @Subgroup.exists_isGeneratingPair_finite_comm ↥G₁ (@Subgroup.toCommGroup G instComm G₁) _
  exact (by exact_mod_cast chooseGenPair_le_of_sub G₁ hgen' :
    (max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card : ℝ) ≤
      max (T₁'.card : ℝ) (T₂'.card : ℝ)).trans (max_le h1' h2')

private lemma chooseGenPair_card_le_nonabelian {G : Type*} [Group G] [Fintype G]
    (G₁ : Subgroup G) :
    (max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card : ℝ) ≤
      Real.sqrt ((Fintype.card G₁ : ℝ) * max (Real.log (Fintype.card G₁)) 0) + 1 := by
  classical
  by_cases hgt1 : 1 < Fintype.card G₁
  · obtain ⟨T₁', T₂', hgen', h1', h2'⟩ := Subgroup.exists_isGeneratingPair_finite ↥G₁ hgt1
    have h1 : (Nat.ceil (Real.sqrt ((Fintype.card G₁ : ℝ) * Real.log (Fintype.card G₁))) : ℝ) ≤
        Real.sqrt ((Fintype.card G₁ : ℝ) * Real.log (Fintype.card G₁)) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have h2 : Real.sqrt ((Fintype.card G₁ : ℝ) * Real.log (Fintype.card G₁)) ≤
        Real.sqrt ((Fintype.card G₁ : ℝ) * max (Real.log (Fintype.card G₁)) 0) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
    have hmax : (max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card : ℝ) ≤
        max (T₁'.card : ℝ) (T₂'.card : ℝ) := by exact_mod_cast chooseGenPair_le_of_sub G₁ hgen'
    rw [h1', h2', max_self] at hmax; linarith
  · have hsub : Subsingleton G₁ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hle : max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card ≤
        max ({1} : Finset G).card ({1} : Finset G).card :=
      (chooseGenPair_spec G₁).2 {1} {1}
        (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact G₁.one_mem)
        (fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact G₁.one_mem)
        (fun g hg ↦ ⟨1, Finset.mem_singleton_self 1, 1, Finset.mem_singleton_self 1, by
          rw [one_mul]; exact (congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : G₁) 1)).symm⟩)
    have h1 : (max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card : ℝ) ≤ 1 := by
      exact_mod_cast (by simpa using hle :
        max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card ≤ 1)
    linarith [Real.sqrt_nonneg ((Fintype.card G₁ : ℝ) * max (Real.log (Fintype.card G₁)) 0)]

/-- Coset shift element `g : G`: `1` if `(G₁ : Set G) * (H₁ : Set G) = Set.univ`, and an
element outside `(G₁ : Set G) * (H₁ : Set G)` otherwise. -/
noncomputable def chooseShiftElem {G : Type*} [Group G] (G₁ H₁ : Subgroup G) : G := by
  classical
  exact if h : (G₁ : Set G) * (H₁ : Set G) = Set.univ then 1
    else Classical.choose (not_forall.mp (mt Set.eq_univ_iff_forall.mpr h))

/-- Definitional unfolding of `Papers.arxiv_2104_14436.chooseShiftElem`. -/
lemma chooseShiftElem_def {G : Type*} [Group G] (G₁ H₁ : Subgroup G) :
    chooseShiftElem G₁ H₁ = by
      classical
      exact if h : (G₁ : Set G) * (H₁ : Set G) = Set.univ then 1
        else Classical.choose (not_forall.mp (mt Set.eq_univ_iff_forall.mpr h)) := rfl

private lemma chooseShiftElem_notMem_of_ne_univ {G : Type*} [Group G]
    {G₁ H₁ : Subgroup G} (hne : (G₁ : Set G) * (H₁ : Set G) ≠ Set.univ) :
    chooseShiftElem G₁ H₁ ∉ (G₁ : Set G) * (H₁ : Set G) := by
  classical simp only [chooseShiftElem_def, hne, ↓reduceDIte]
  exact Classical.choose_spec (not_forall.mp (mt Set.eq_univ_iff_forall.mpr hne))

/-- Query subset `S₁⁻¹ ∪ S₂ ∪ S₁⁻¹ {g}` issued in a single dyadic scale step. -/
noncomputable def stepQuerySet {G : Type*} [Group G] [DecidableEq G]
    (S₁ S₂ : Finset G) (g : G) : Finset G :=
  S₁.image Inv.inv ∪ S₂ ∪ S₁.image (fun x ↦ x⁻¹ * g)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.stepQuerySet`. -/
lemma stepQuerySet_def {G : Type*} [Group G] [DecidableEq G]
    (S₁ S₂ : Finset G) (g : G) :
    stepQuerySet S₁ S₂ g = S₁.image Inv.inv ∪ S₂ ∪ S₁.image (fun x ↦ x⁻¹ * g) := rfl

private lemma card_stepQuerySet_le {G : Type*} [Group G] [DecidableEq G]
    (S₁ S₂ : Finset G) (g : G) : (stepQuerySet S₁ S₂ g).card ≤ 3 * max S₁.card S₂.card := by
  have h1 := Finset.card_union_le (S₁.image Inv.inv) S₂
  have h2 := Finset.card_union_le (S₁.image Inv.inv ∪ S₂) (S₁.image (fun x ↦ x⁻¹ * g))
  have hi1 : (S₁.image Inv.inv).card ≤ S₁.card := Finset.card_image_le
  have hi2 : (S₁.image (fun x ↦ x⁻¹ * g)).card ≤ S₁.card := Finset.card_image_le
  rw [stepQuerySet_def]; omega

/-- Scan observed `(query, answer)` pairs for a pair `(z, y)` with `f z = f y` and
`z⁻¹ * y ∉ H₁`. -/
noncomputable def scanNewCollision {G S : Type*} [Group G] [DecidableEq S]
    (H₁ : Subgroup G) (pairs : List (G × S)) : Option (G × G) := by
  classical
  exact pairs.findSome? fun p₁ ↦
    (pairs.find? fun p₂ ↦ decide (p₁.2 = p₂.2 ∧ p₁.1⁻¹ * p₂.1 ∉ H₁)).map fun p₂ ↦ (p₁.1, p₂.1)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.scanNewCollision`. -/
lemma scanNewCollision_def {G S : Type*} [Group G] [DecidableEq S]
    (H₁ : Subgroup G) (pairs : List (G × S)) :
    scanNewCollision H₁ pairs = by
      classical
      exact pairs.findSome? fun p₁ ↦
        (pairs.find? fun p₂ ↦ decide (p₁.2 = p₂.2 ∧ p₁.1⁻¹ * p₂.1 ∉ H₁)).map
          fun p₂ ↦ (p₁.1, p₂.1) := rfl

private lemma scanNewCollision_sound {G S : Type*} [Group G] [DecidableEq S]
    {H₁ : Subgroup G} {R : Finset G} {f : G → S} {a b : G}
    (h : scanNewCollision H₁ ((OracleAlg.queryFinset R).run f) = some (a, b)) :
    f a = f b ∧ a⁻¹ * b ∉ H₁ := by
  classical
  rw [scanNewCollision_def] at h
  obtain ⟨p₁, hp₁, hmap⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨p₂, hp₂, hp_eq⟩ := Option.map_eq_some_iff.mp hmap
  have hpred := List.find?_some hp₂
  simp only [decide_eq_true_eq] at hpred
  have hmem₁ := (OracleAlg.mem_run_queryFinset_iff R f p₁).mp hp₁
  have hmem₂ := (OracleAlg.mem_run_queryFinset_iff R f p₂).mp (List.mem_of_find?_eq_some hp₂)
  injection hp_eq with ha hb
  rw [← ha, ← hb, hmem₁.2, hmem₂.2]; exact hpred

private lemma scanNewCollision_complete {G S : Type*} [Group G] [DecidableEq S]
    {H₁ : Subgroup G} {R : Finset G} {f : G → S} {z y : G}
    (hz : z ∈ R) (hy : y ∈ R) (hf : f z = f y) (hnot : z⁻¹ * y ∉ H₁) :
    scanNewCollision H₁ ((OracleAlg.queryFinset R).run f) ≠ none := by
  classical
  intro hnone
  rw [scanNewCollision_def, List.findSome?_eq_none_iff] at hnone
  have hmap_none := hnone (z, f z) ((OracleAlg.mem_run_queryFinset_iff R f (z, f z)).mpr ⟨hz, rfl⟩)
  rw [Option.map_eq_none_iff] at hmap_none
  have hfalse := List.find?_eq_none.mp hmap_none (y, f y)
    ((OracleAlg.mem_run_queryFinset_iff R f (y, f y)).mpr ⟨hy, rfl⟩)
  simp [hf, hnot] at hfalse

/-- Single dyadic scale step of `Papers.arxiv_2104_14436.findNewCollision`: if there is a
subgroup `G₁ ≤ G` in `InScaleWindow (Fintype.card G) k (Fintype.card G₁)` with `G₁ ⊓ H₁ = ⊥`,
selects one maximizing `Fintype.card G₁`, picks a minimal-width generating pair `(S₁, S₂)` for `G₁`
and shift element `g`, queries `S₁⁻¹ ∪ S₂ ∪ S₁⁻¹ {g}`, and returns a pair `(z, y)` with
`f z = f y` and `z⁻¹ * y ∉ H₁` if found. -/
noncomputable def findNewCollisionStep (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k : ℤ) :
    OracleAlg G (fun _ ↦ S) (Option (G × G)) := by
  classical
  exact if h : (eligibleSubgroups G H₁ k).Nonempty then
    let G₁ := Classical.choose (Finset.exists_max_image (eligibleSubgroups G H₁ k)
      (fun K ↦ Fintype.card K) h)
    let p := chooseGenPair G₁
    (OracleAlg.queryFinset (stepQuerySet p.1 p.2 (chooseShiftElem G₁ H₁))).map
      (scanNewCollision H₁)
  else .pure none

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findNewCollisionStep`. -/
lemma findNewCollisionStep_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k : ℤ) :
    findNewCollisionStep G S H₁ k = by
      classical
      exact if h : (eligibleSubgroups G H₁ k).Nonempty then
        let G₁ := Classical.choose (Finset.exists_max_image (eligibleSubgroups G H₁ k)
          (fun K ↦ Fintype.card K) h)
        let p := chooseGenPair G₁
        (OracleAlg.queryFinset (stepQuerySet p.1 p.2 (chooseShiftElem G₁ H₁))).map
          (scanNewCollision H₁)
      else .pure none := rfl

private lemma findNewCollisionStep_sound {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H₁ : Subgroup G} {k : ℤ} {f : G → S} {a b : G}
    (h : (findNewCollisionStep G S H₁ k).run f = some (a, b)) :
    f a = f b ∧ a⁻¹ * b ∉ H₁ := by
  classical rw [findNewCollisionStep_def] at h
  split_ifs at h with hne
  · rw [OracleAlg.run_map] at h; exact scanNewCollision_sound h
  · simp at h

private lemma findNewCollisionStep_complete {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H H₁ : Subgroup G} (hle : H₁ ≤ H) (hlt : H₁ < H)
    {f : G → S} (hf : HidesSubgroup f H) {k : ℤ} {G₀ : Subgroup G}
    (hwin : InScaleWindow (Fintype.card G) k (Fintype.card G₀))
    (hinf : G₀ ⊓ H₁ = ⊥) (hcard : Fintype.card G / Fintype.card H ≤ Fintype.card G₀) :
    (findNewCollisionStep G S H₁ k).run f ≠ none := by
  classical
  have hne : (eligibleSubgroups G H₁ k).Nonempty := ⟨G₀, mem_eligibleSubgroups.mpr ⟨hwin, hinf⟩⟩
  simp only [findNewCollisionStep_def, hne, ↓reduceDIte, OracleAlg.run_map]
  set G₁ := Classical.choose (Finset.exists_max_image (eligibleSubgroups G H₁ k)
    (fun K ↦ Fintype.card K) hne)
  have hG₁_spec := Classical.choose_spec (Finset.exists_max_image (eligibleSubgroups G H₁ k)
    (fun K ↦ Fintype.card K) hne)
  have hG₁_inf : G₁ ⊓ H₁ = ⊥ := (mem_eligibleSubgroups.mp hG₁_spec.1).2
  have hG₁_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₁ :=
    hcard.trans (hG₁_spec.2 G₀ (mem_eligibleSubgroups.mpr ⟨hwin, hinf⟩))
  have hp := (chooseGenPair_spec G₁).1
  by_cases hG₁H₁ : (G₁ : Set G) * (H₁ : Set G) = Set.univ
  · obtain ⟨h, hhH, hhH₁⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨g₁, hg₁, h₁, hh₁, hgh⟩ := Set.mem_mul.mp (hG₁H₁ ▸ Set.mem_univ h)
    obtain ⟨a, ha, b, hb, hab⟩ := hp g₁ hg₁
    exact scanNewCollision_complete
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))
      (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
      (by rw [hf, inv_inv, hab]; exact (eq_mul_inv_of_mul_eq hgh) ▸
        H.mul_mem hhH (H.inv_mem (hle hh₁)))
      (by rw [inv_inv, hab]; exact fun hm ↦ hhH₁ (hgh ▸ H₁.mul_mem hm hh₁))
  · have hg_not := chooseShiftElem_notMem_of_ne_univ hG₁H₁
    rcases lem_pigeon_hole G₁ H hG₁_card with hG₁H | hinf_gt
    · obtain ⟨g₁, hg₁, h, hhH, hgh⟩ :=
        Set.mem_mul.mp (hG₁H ▸ Set.mem_univ (chooseShiftElem G₁ H₁))
      obtain ⟨a, ha, b, hb, hab⟩ := hp g₁ hg₁
      have hby : b⁻¹ * (a⁻¹ * chooseShiftElem G₁ H₁) = h := by
        rw [← mul_assoc, ← mul_inv_rev, hab, ← hgh, inv_mul_cancel_left]
      exact scanNewCollision_complete (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
        (by rw [hf, hby]; exact hhH)
        (by rw [hby]; exact fun hm ↦ hg_not (Set.mem_mul.mpr ⟨g₁, hg₁, h, hm, hgh⟩))
    · obtain ⟨x, hx1⟩ := Fintype.exists_ne_of_one_lt_card hinf_gt (1 : ↥(G₁ ⊓ H))
      obtain ⟨a, ha, b, hb, hab⟩ := hp (x : G) (Subgroup.mem_inf.mp x.2).1
      exact scanNewCollision_complete
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))
        (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
        (by rw [hf, inv_inv, hab]; exact (Subgroup.mem_inf.mp x.2).2)
        (by rw [inv_inv, hab]; exact fun hm ↦ hx1 (Subtype.ext (Subgroup.mem_bot.mp
          (hG₁_inf ▸ Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp x.2).1, hm⟩))))

private lemma step_card_bound {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k : ℤ) (f : G → S)
    (hne : (eligibleSubgroups G H₁ k).Nonempty) :
    let G₁ := Classical.choose (Finset.exists_max_image (eligibleSubgroups G H₁ k)
      (fun K ↦ Fintype.card K) hne)
    (Fintype.card G₁ : ℝ) ≤ (Fintype.card G : ℝ) / (2 : ℝ) ^ k ∧
      ((findNewCollisionStep G S H₁ k).queries f : ℝ) ≤
        3 * (max (chooseGenPair G₁).1.card (chooseGenPair G₁).2.card : ℝ) := by
  classical intro G₁
  have hwin := (mem_eligibleSubgroups.mp (Classical.choose_spec (Finset.exists_max_image
    (eligibleSubgroups G H₁ k) (fun K ↦ Fintype.card K) hne)).1).1
  have hfl_ge : (2 : ℚ) ^ k ≤ (Int.floor ((2 : ℚ) ^ k) : ℚ) + 1 := by
    linarith [Int.lt_floor_add_one ((2 : ℚ) ^ k)]
  have hq_le : (Fintype.card G₁ : ℚ) ≤ (Fintype.card G : ℚ) / (2 : ℚ) ^ k :=
    hwin.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hfl_ge)
  refine ⟨by simpa using (Rat.cast_le.mpr hq_le :
    ((Fintype.card G₁ : ℚ) : ℝ) ≤ (((Fintype.card G : ℚ) / (2 : ℚ) ^ k : ℚ) : ℝ)), ?_⟩
  simp only [findNewCollisionStep_def, hne, ↓reduceDIte, OracleAlg.queries_map,
    OracleAlg.queries_queryFinset]
  exact_mod_cast card_stepQuerySet_le (chooseGenPair G₁).1 (chooseGenPair G₁).2
    (chooseShiftElem G₁ H₁)

private lemma findNewCollisionStep_queries_le_comm {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (hcomm : ∀ x y : G, x * y = y * x)
    (H₁ : Subgroup G) (k : ℤ) (f : G → S) :
    ((findNewCollisionStep G S H₁ k).queries f : ℝ) ≤
      6 * Real.sqrt ((Fintype.card G : ℝ) / (2 : ℝ) ^ k) := by
  classical by_cases hne : (eligibleSubgroups G H₁ k).Nonempty
  · set G₁ := Classical.choose (Finset.exists_max_image (eligibleSubgroups G H₁ k)
      (fun K ↦ Fintype.card K) hne)
    obtain ⟨hG₁_le, hq_le⟩ := step_card_bound H₁ k f hne
    have hgen := chooseGenPair_card_le_comm hcomm G₁
    have hsqrt := Real.sqrt_le_sqrt hG₁_le
    linarith
  · simp only [findNewCollisionStep_def, hne, ↓reduceDIte, OracleAlg.queries_pure,
      CharP.cast_eq_zero]
    positivity

private lemma findNewCollisionStep_queries_le_nonabelian {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k : ℤ) (f : G → S) :
    ((findNewCollisionStep G S H₁ k).queries f : ℝ) ≤
      3 * Real.sqrt (((Fintype.card G : ℝ) / (2 : ℝ) ^ k) *
        max (Real.log ((Fintype.card G : ℝ) / (2 : ℝ) ^ k)) 0) + 3 := by
  classical by_cases hne : (eligibleSubgroups G H₁ k).Nonempty
  · set G₁ := Classical.choose (Finset.exists_max_image (eligibleSubgroups G H₁ k)
      (fun K ↦ Fintype.card K) hne)
    obtain ⟨hG₁_le, hq_le⟩ := step_card_bound H₁ k f hne
    have hgen := chooseGenPair_card_le_nonabelian G₁
    have hG₁_pos : (0 : ℝ) < Fintype.card G₁ := by exact_mod_cast Fintype.card_pos (α := G₁)
    have hprod_le := mul_le_mul hG₁_le (max_le_max_right 0 (Real.log_le_log hG₁_pos hG₁_le))
      (by positivity) (by positivity)
    linarith [Real.sqrt_le_sqrt hprod_le]
  · simp only [findNewCollisionStep_def, hne, ↓reduceDIte, OracleAlg.queries_pure,
      CharP.cast_eq_zero]
    positivity

/-- Fuel-indexed recursive helper for `Papers.arxiv_2104_14436.findNewCollisionLoop`. -/
noncomputable def findNewCollisionAux (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) :
    ℕ → ℤ → OracleAlg G (fun _ ↦ S) (Option (G × G))
  | 0, _ => .pure none
  | steps + 1, k => (findNewCollisionStep G S H₁ k).bind fun res ↦
      match res with | some p => .pure (some p) | none => findNewCollisionAux G S H₁ steps (k - 1)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findNewCollisionAux`. -/
lemma findNewCollisionAux_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (steps : ℕ) (k : ℤ) :
    findNewCollisionAux G S H₁ steps k =
      match steps with
      | 0 => .pure none
      | steps + 1 => (findNewCollisionStep G S H₁ k).bind fun res ↦
          match res with
          | some p => .pure (some p)
          | none => findNewCollisionAux G S H₁ steps (k - 1) := by
  cases steps <;> rfl

/-- Downward scale-window loop for `Papers.arxiv_2104_14436.findNewCollision`, iterating
`findNewCollisionStep` from `k` down to `k_lo`. -/
noncomputable def findNewCollisionLoop (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k_lo k : ℤ) :
    OracleAlg G (fun _ ↦ S) (Option (G × G)) :=
  findNewCollisionAux G S H₁ (Int.toNat (k - k_lo + 1)) k

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findNewCollisionLoop`. -/
lemma findNewCollisionLoop_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k_lo k : ℤ) :
    findNewCollisionLoop G S H₁ k_lo k =
      findNewCollisionAux G S H₁ (Int.toNat (k - k_lo + 1)) k := rfl

/-- Lower subgroup-order cutoff `m₁` used in `findNewCollision`: `max 2 |H₁|` when `G` is
abelian and `|H₁|` otherwise. -/
noncomputable def scaleLowerCard (G : Type*) [Group G] [Fintype G] (H₁ : Subgroup G) : ℕ := by
  classical exact if ∀ x y : G, x * y = y * x then max 2 (Fintype.card H₁) else Fintype.card H₁

/-- Definitional unfolding of `Papers.arxiv_2104_14436.scaleLowerCard`. -/
lemma scaleLowerCard_def (G : Type*) [Group G] [Fintype G] (H₁ : Subgroup G) :
    scaleLowerCard G H₁ = by
      classical
      exact if ∀ x y : G, x * y = y * x then max 2 (Fintype.card H₁) else Fintype.card H₁ := rfl

private lemma scaleLowerCard_comm {G : Type*} [Group G] [Fintype G] (H₁ : Subgroup G)
    (hcomm : ∀ x y : G, x * y = y * x) : scaleLowerCard G H₁ = max 2 (Fintype.card H₁) := by
  classical simp [scaleLowerCard_def, hcomm]

private lemma scaleLowerCard_not_comm {G : Type*} [Group G] [Fintype G] (H₁ : Subgroup G)
    (hnot : ¬ ∀ x y : G, x * y = y * x) : scaleLowerCard G H₁ = Fintype.card H₁ := by
  classical simp [scaleLowerCard_def, hnot]

/-- Given a finite group `G`, subgroup `H₁ ≤ G`, and oracle access to `f : G → S`, searches
downward over dyadic scales from `k_hi = ⌈log₂ |G|⌉ - 1` to `k_lo = ⌈log₂ m₁⌉ - 1` (where
`m₁ = max 2 |H₁|` if `G` is abelian and `m₁ = |H₁|` otherwise) for a colliding pair `(a, b)`
with `a⁻¹ * b ∉ H₁`. -/
noncomputable def findNewCollision (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) :
    OracleAlg G (fun _ ↦ S) (Option (G × G)) :=
  findNewCollisionLoop G S H₁
    ((Nat.clog 2 (scaleLowerCard G H₁) : ℤ) - 1) ((Nat.clog 2 (Fintype.card G) : ℤ) - 1)

/-- Definitional unfolding of `Papers.arxiv_2104_14436.findNewCollision`. -/
lemma findNewCollision_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) :
    findNewCollision G S H₁ =
      findNewCollisionLoop G S H₁
        ((Nat.clog 2 (scaleLowerCard G H₁) : ℤ) - 1)
        ((Nat.clog 2 (Fintype.card G) : ℤ) - 1) := rfl

/-- Deterministic collision-finding algorithm for the Hidden Subgroup Problem, specializing
`Papers.arxiv_2104_14436.findNewCollision` to the trivial subgroup `H₁ = ⊥`. -/
noncomputable def findCollision (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] : OracleAlg G (fun _ ↦ S) (Option (G × G)) :=
  findNewCollision G S ⊥

/-- Definitional equality `findCollision G S = findNewCollision G S ⊥`. -/
lemma findCollision_def (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] : findCollision G S = findNewCollision G S ⊥ := rfl

private lemma findNewCollisionAux_sound {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H₁ : Subgroup G} :
    ∀ (steps : ℕ) (k : ℤ) {f : G → S} {a b : G},
      (findNewCollisionAux G S H₁ steps k).run f = some (a, b) → f a = f b ∧ a⁻¹ * b ∉ H₁
  | 0, _, _, _, _, h => by rw [findNewCollisionAux_def] at h; simp at h
  | steps + 1, k, f, a, b, h => by
    rw [findNewCollisionAux_def] at h; dsimp only at h; rw [OracleAlg.run_bind] at h
    cases hstep : (findNewCollisionStep G S H₁ k).run f with
    | some _ => rw [hstep] at h; simp only [OracleAlg.run_pure] at h
                rw [Option.some.inj h] at hstep; exact findNewCollisionStep_sound hstep
    | none => rw [hstep] at h; exact findNewCollisionAux_sound steps (k - 1) h

private lemma findNewCollisionAux_ne_none_of_step {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H₁ : Subgroup G} :
    ∀ (steps : ℕ) (k j : ℤ) {f : G → S}, k - (steps : ℤ) < j → j ≤ k →
      (findNewCollisionStep G S H₁ j).run f ≠ none →
      (findNewCollisionAux G S H₁ steps k).run f ≠ none
  | 0, _, _, _, hlt, hle, _ => by omega
  | steps + 1, k, j, f, hlt, hle, hstep => by
    rw [findNewCollisionAux_def]; dsimp only; rw [OracleAlg.run_bind]
    cases hk : (findNewCollisionStep G S H₁ k).run f with
    | some _ => simp
    | none =>
      have hj_lt : j < k := lt_of_le_of_ne hle fun heq ↦ hstep (heq ▸ hk)
      exact findNewCollisionAux_ne_none_of_step steps (k - 1) j (by omega) (by omega) hstep

private lemma findNewCollisionAux_queries_le_of_stop {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H₁ : Subgroup G} :
    ∀ (steps : ℕ) (k k_bot : ℤ) (f : G → S), k - (steps : ℤ) < k_bot → k_bot ≤ k →
      ((findNewCollisionStep G S H₁ k_bot).run f ≠ none ∨ k_bot = k - (steps : ℤ) + 1) →
      (findNewCollisionAux G S H₁ steps k).queries f ≤
        ∑ i ∈ Finset.range (Int.toNat (k - k_bot + 1)),
          (findNewCollisionStep G S H₁ (k - (i : ℤ))).queries f
  | 0, _, _, _, hlt, hle, _ => by omega
  | steps + 1, k, k_bot, f, hlt, hle, hstop => by
    by_cases heq : k = k_bot
    · subst heq; rw [show Int.toNat (k - k + 1) = 1 by omega, Finset.sum_range_one,
        findNewCollisionAux_def]; dsimp only; rw [OracleAlg.queries_bind]
      rcases hstop with hs | hbot_eq
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hs; rw [hp]; simp
      · have hs0 : steps = 0 := by omega
        subst hs0
        cases (findNewCollisionStep G S H₁ k).run f
        · rw [findNewCollisionAux_def]; simp
        · simp
    · have hk_gt : k_bot < k := lt_of_le_of_ne hle (Ne.symm heq)
      rw [show Int.toNat (k - k_bot + 1) = Int.toNat ((k - 1) - k_bot + 1) + 1 by omega,
        Finset.sum_range_succ', findNewCollisionAux_def]; dsimp only; rw [OracleAlg.queries_bind]
      simp only [Nat.cast_zero, sub_zero]
      have hstop' : (findNewCollisionStep G S H₁ k_bot).run f ≠ none ∨
          k_bot = (k - 1) - (steps : ℤ) + 1 := by
        rcases hstop with hs | hbot_eq
        · exact Or.inl hs
        · exact Or.inr (by omega)
      have hcont : ((match (findNewCollisionStep G S H₁ k).run f with
          | some p => OracleAlg.pure (some p)
          | none => findNewCollisionAux G S H₁ steps (k - 1)).queries f) ≤
          ∑ i ∈ Finset.range (Int.toNat ((k - 1) - k_bot + 1)),
            (findNewCollisionStep G S H₁ (k - ((i + 1 : ℕ) : ℤ))).queries f := by
        cases (findNewCollisionStep G S H₁ k).run f with
        | some _ => simp only [OracleAlg.queries_pure]; exact Nat.zero_le _
        | none => refine (findNewCollisionAux_queries_le_of_stop steps (k - 1) k_bot f
            (by omega) (by omega) hstop').trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
                  congr 2; omega
      omega

end AlgorithmDefinitions

section MainTheorems

private lemma sqrt_two_pow (m : ℕ) : Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, ← pow_succ]

private lemma sum_inv_sqrt_two_pow_le (r : ℕ) :
    ∑ i ∈ Finset.range r, ((Real.sqrt 2)⁻¹) ^ i ≤ 2 + Real.sqrt 2 := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hident : (2 + Real.sqrt 2) * (1 - (Real.sqrt 2)⁻¹) = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hinv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hsqrt2.ne'
    have h2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      calc 2 * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hsq]
        _ = Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) := by ring
        _ = Real.sqrt 2 := by rw [hinv, mul_one]
    calc (2 + Real.sqrt 2) * (1 - (Real.sqrt 2)⁻¹)
        = 2 - 2 * (Real.sqrt 2)⁻¹ + Real.sqrt 2 - Real.sqrt 2 * (Real.sqrt 2)⁻¹ := by ring
      _ = 2 - Real.sqrt 2 + Real.sqrt 2 - 1 := by rw [h2, hinv]
      _ = 1 := by ring
  have hexact : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((Real.sqrt 2)⁻¹) ^ i ≤
      (2 + Real.sqrt 2) * (1 - ((Real.sqrt 2)⁻¹) ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep : (2 + Real.sqrt 2) * (1 - ((Real.sqrt 2)⁻¹) ^ m) + ((Real.sqrt 2)⁻¹) ^ m =
          (2 + Real.sqrt 2) * (1 - ((Real.sqrt 2)⁻¹) ^ (m + 1)) := by
        calc (2 + Real.sqrt 2) * (1 - ((Real.sqrt 2)⁻¹) ^ m) + ((Real.sqrt 2)⁻¹) ^ m
            = (2 + Real.sqrt 2) * (1 - ((Real.sqrt 2)⁻¹) ^ m) +
                ((Real.sqrt 2)⁻¹) ^ m * ((2 + Real.sqrt 2) * (1 - (Real.sqrt 2)⁻¹)) := by
              rw [hident, mul_one]
          _ = (2 + Real.sqrt 2) * (1 - ((Real.sqrt 2)⁻¹) ^ (m + 1)) := by rw [pow_succ]; ring
      linarith
  have hnonneg : (0 : ℝ) ≤ ((Real.sqrt 2)⁻¹) ^ r := by positivity
  exact (hexact r).trans ((mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) hnonneg)
    (by positivity)).trans_eq (mul_one _))

private lemma sum_geom_add_const_le (r : ℕ) (A d : ℝ) (hA : 0 ≤ A) :
    ∑ m' ∈ Finset.range r, (A * ((Real.sqrt 2)⁻¹) ^ m' + d) ≤
      A * (2 + Real.sqrt 2) + d * r := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_comm (r : ℝ) d]
  linarith [mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow_le r) hA]

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]

private lemma sum_reflect_cast {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k_hi k_bot : ℤ) (f : G → S)
    (q : ℕ) (hq : q ≤ ∑ i ∈ Finset.range (Int.toNat (k_hi - k_bot + 1)),
      (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f) :
    (q : ℝ) ≤ ∑ m' ∈ Finset.range (Int.toNat (k_hi - k_bot + 1)),
      ((findNewCollisionStep G S H₁ (k_bot + (m' : ℤ))).queries f : ℝ) := by
  set r := Int.toNat (k_hi - k_bot + 1)
  refine (by exact_mod_cast hq : (q : ℝ) ≤ ∑ i ∈ Finset.range r,
    ((findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f : ℝ)).trans_eq ?_
  rw [← Finset.sum_range_reflect
    (fun m' ↦ ((findNewCollisionStep G S H₁ (k_bot + (m' : ℤ))).queries f : ℝ)) r]
  exact Finset.sum_congr rfl fun i hi ↦ by have := Finset.mem_range.mp hi; congr 3; omega

private lemma nonabelian_nonneg_sum_le {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k_hi k_bot : ℤ) (f : G → S)
    (hbot : 0 ≤ k_bot) {M L : ℝ} (hM : 0 < M) (hL : 0 ≤ L)
    (hn_le : (Fintype.card G : ℝ) / (2 : ℝ) ^ k_bot.toNat ≤ M)
    (hlog_le : max (Real.log M) 0 ≤ L) :
    ∑ i ∈ Finset.range (Int.toNat (k_hi - k_bot + 1)),
        ((findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f : ℝ) ≤
      3 * Real.sqrt (M * L) * (2 + Real.sqrt 2) + 3 * (Int.toNat (k_hi - k_bot + 1) : ℝ) := by
  set r := Int.toNat (k_hi - k_bot + 1)
  have hterm : ∀ m' ∈ Finset.range r,
      ((findNewCollisionStep G S H₁ (k_bot + (m' : ℤ))).queries f : ℝ) ≤
        3 * Real.sqrt (M * L) * ((Real.sqrt 2)⁻¹) ^ m' + 3 := by
    intro m' _
    have hstep := findNewCollisionStep_queries_le_nonabelian H₁ (k_bot + (m' : ℤ)) f
    have hpow_eq : (2 : ℝ) ^ (k_bot + (m' : ℤ)) = (2 : ℝ) ^ k_bot.toNat * (2 : ℝ) ^ m' := by
      rw [show k_bot = (k_bot.toNat : ℤ) from (Int.toNat_of_nonneg hbot).symm,
        ← Nat.cast_add, zpow_natCast, pow_add]; norm_cast
    have hdiv_le : (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)) ≤ M / (2 : ℝ) ^ m' := by
      rw [hpow_eq, div_mul_eq_div_div]; exact div_le_div_of_nonneg_right hn_le (by positivity)
    have hlog_step : max (Real.log ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)))) 0 ≤ L :=
      (max_le_max_right 0 (Real.log_le_log (by positivity)
        (hdiv_le.trans (div_le_self hM.le (one_le_pow₀ (by norm_num)))))).trans hlog_le
    have hprod_le : ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ))) *
        max (Real.log ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)))) 0 ≤
        (M * L) / (2 : ℝ) ^ m' := by
      calc ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ))) *
            max (Real.log ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)))) 0
          ≤ (M / (2 : ℝ) ^ m') * L := mul_le_mul hdiv_le hlog_step (by positivity) (by positivity)
        _ = (M * L) / (2 : ℝ) ^ m' := by ring
    have hsqrt_le : Real.sqrt (((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ))) *
        max (Real.log ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)))) 0) ≤
        Real.sqrt (M * L) * ((Real.sqrt 2)⁻¹) ^ m' := by
      calc Real.sqrt (((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ))) *
            max (Real.log ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)))) 0)
          ≤ Real.sqrt ((M * L) / (2 : ℝ) ^ m') := Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt (M * L) / (Real.sqrt 2) ^ m' := by
            rw [Real.sqrt_div (mul_nonneg hM.le hL) _, sqrt_two_pow]
        _ = Real.sqrt (M * L) * ((Real.sqrt 2)⁻¹) ^ m' := by rw [div_eq_mul_inv, inv_pow]
    linarith
  have hcast : (∑ i ∈ Finset.range r,
      ((findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f : ℝ)) =
      ((∑ i ∈ Finset.range r,
        (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  exact (sum_reflect_cast H₁ k_hi k_bot f _ le_rfl).trans
    ((Finset.sum_le_sum hterm).trans (sum_geom_add_const_le r (3 * Real.sqrt (M * L)) 3
      (by positivity)))

private lemma abelian_loop_queries_le {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (hcomm : ∀ x y : G, x * y = y * x)
    (H₁ : Subgroup G) (k_lo k_hi k_bot : ℤ) (f : G → S) (B : ℝ) (hB : 0 < B)
    (hbot_nonneg : 0 ≤ k_bot)
    (hbot_le : k_hi < k_bot ∨ (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ B)
    (hloop : (findNewCollisionLoop G S H₁ k_lo k_hi).queries f ≤
      ∑ i ∈ Finset.range (Int.toNat (k_hi - k_bot + 1)),
        (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f) :
    ((findNewCollisionLoop G S H₁ k_lo k_hi).queries f : ℝ) ≤
      12 * (1 + Real.sqrt 2) * Real.sqrt B := by
  by_cases hlt : k_hi < k_bot
  · rw [show Int.toNat (k_hi - k_bot + 1) = 0 by omega, Finset.sum_range_zero, Nat.le_zero] at hloop
    rw [hloop, Nat.cast_zero]; positivity
  · have hbot_div := hbot_le.resolve_left hlt
    set r : ℕ := Int.toNat (k_hi - k_bot + 1)
    have hterm : ∀ m' ∈ Finset.range r,
        ((findNewCollisionStep G S H₁ (k_bot + (m' : ℤ))).queries f : ℝ) ≤
          6 * Real.sqrt (2 * B) * ((Real.sqrt 2)⁻¹) ^ m' + 0 := by
      intro m' _
      have hstep := findNewCollisionStep_queries_le_comm hcomm H₁ (k_bot + (m' : ℤ)) f
      have hn_le : (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)) ≤
          (2 * B) / (2 : ℝ) ^ m' := by
        rw [show k_bot = (k_bot.toNat : ℤ) from (Int.toNat_of_nonneg hbot_nonneg).symm,
          ← Nat.cast_add, zpow_natCast, pow_add, div_mul_eq_div_div,
          div_le_div_iff_of_pos_right (by positivity)]
        rw [pow_succ, div_mul_eq_div_div, div_le_iff₀ (by norm_num)] at hbot_div; linarith
      have hsqrt_le : Real.sqrt ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ))) ≤
          Real.sqrt (2 * B) * ((Real.sqrt 2)⁻¹) ^ m' := by
        calc Real.sqrt ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot + (m' : ℤ)))
            ≤ Real.sqrt ((2 * B) / (2 : ℝ) ^ m') := Real.sqrt_le_sqrt hn_le
          _ = Real.sqrt (2 * B) / (Real.sqrt 2) ^ m' := by
              rw [Real.sqrt_div (by positivity) _, sqrt_two_pow]
          _ = Real.sqrt (2 * B) * ((Real.sqrt 2)⁻¹) ^ m' := by rw [div_eq_mul_inv, inv_pow]
      linarith
    have hsum := (sum_reflect_cast H₁ k_hi k_bot f _ hloop).trans
      ((Finset.sum_le_sum hterm).trans (sum_geom_add_const_le r (6 * Real.sqrt (2 * B)) 0
        (by positivity)))
    rw [Real.sqrt_mul (by norm_num)] at hsum
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ((findNewCollisionLoop G S H₁ k_lo k_hi).queries f : ℝ)
        ≤ 6 * (Real.sqrt 2 * Real.sqrt B) * (2 + Real.sqrt 2) + 0 * r := hsum
      _ = 6 * (2 * Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 2) * Real.sqrt B := by ring
      _ = 12 * (1 + Real.sqrt 2) * Real.sqrt B := by rw [hsq]; ring

private lemma nonabelian_nonneg_loop_queries_le {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k_lo k_hi k_bot : ℤ) (f : G → S)
    (B : ℝ) (hB : 1 ≤ B) (hbot_nonneg : 0 ≤ k_bot)
    (hbot_le : k_hi < k_bot ∨
      ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ B ∧
        (2 : ℝ) ^ (k_hi.toNat - k_bot.toNat) ≤ 2 * B))
    (hloop : (findNewCollisionLoop G S H₁ k_lo k_hi).queries f ≤
      ∑ i ∈ Finset.range (Int.toNat (k_hi - k_bot + 1)),
        (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f) :
    ((findNewCollisionLoop G S H₁ k_lo k_hi).queries f : ℝ) ≤
      36 * Real.sqrt (B * max (Real.log B) 1) := by
  by_cases hlt : k_hi < k_bot
  · rw [show Int.toNat (k_hi - k_bot + 1) = 0 by omega, Finset.sum_range_zero, Nat.le_zero] at hloop
    rw [hloop, Nat.cast_zero]; positivity
  · obtain ⟨hbot_div, hpow_diff⟩ := hbot_le.resolve_left hlt
    set r : ℕ := Int.toNat (k_hi - k_bot + 1)
    have hr_pos : 1 ≤ r := by omega
    set L : ℝ := max (Real.log B) 1
    have hL_ge1 : 1 ≤ L := le_max_right _ _
    have hL_le_B : L ≤ B :=
      max_le (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < B)]) hB
    have hL_le_sqrt : L ≤ Real.sqrt (B * L) := by refine Real.le_sqrt_of_sq_le ?_; nlinarith
    have hn_le_2B : (Fintype.card G : ℝ) / (2 : ℝ) ^ k_bot.toNat ≤ 2 * B := by
      rw [pow_succ, div_mul_eq_div_div, div_le_iff₀ (by norm_num)] at hbot_div; linarith
    have hlog_le : max (Real.log (2 * B)) 0 ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      exact max_le (by linarith [log_two_lt_one, le_max_left (Real.log B) 1]) (by linarith)
    have hsum := nonabelian_nonneg_sum_le H₁ k_hi k_bot f hbot_nonneg
      (by positivity) (by positivity) hn_le_2B hlog_le
    have hsqrt4 : Real.sqrt ((2 * B) * (2 * L)) = 2 * Real.sqrt (B * L) := by
      rw [show (2 * B) * (2 * L) = 4 * (B * L) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsqrt4] at hsum
    have hr_le : (r : ℝ) ≤ 5 * Real.sqrt (B * L) := by
      have hpow_r : (2 : ℝ) ^ (r - 1) ≤ 2 * B := by
        rw [show r - 1 = k_hi.toNat - k_bot.toNat by omega]; exact hpow_diff
      have hlog_r : ((r - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log B := by
        rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log (by positivity) hpow_r
      have hr_sub : ((r - 1 : ℕ) : ℝ) ≤ 4 * L := by
        have h1 : ((r - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((r - 1 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left (by linarith [log_two_gt_two_thirds]) (Nat.cast_nonneg _)
        linarith [log_two_lt_one, le_max_left (Real.log B) 1]
      have hr_real : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hr_pos).symm
      linarith
    have hloop_r : ((findNewCollisionLoop G S H₁ k_lo k_hi).queries f : ℝ) ≤
        ∑ i ∈ Finset.range r, ((findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f : ℝ) := by
      exact_mod_cast hloop
    have hsqrt_le : 27 + 6 * Real.sqrt 2 ≤ 36 := by linarith [sqrt_two_lt_three_halves]
    calc ((findNewCollisionLoop G S H₁ k_lo k_hi).queries f : ℝ)
        ≤ 3 * (2 * Real.sqrt (B * L)) * (2 + Real.sqrt 2) + 3 * r := hloop_r.trans hsum
      _ ≤ 3 * (2 * Real.sqrt (B * L)) * (2 + Real.sqrt 2) + 3 * (5 * Real.sqrt (B * L)) := by
          linarith
      _ = (27 + 6 * Real.sqrt 2) * Real.sqrt (B * L) := by ring
      _ ≤ 36 * Real.sqrt (B * L) := mul_le_mul_of_nonneg_right hsqrt_le (by positivity)

private lemma nonabelian_neg_one_loop_queries_le {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (k_lo : ℤ) (hk_lo : -1 ≤ k_lo)
    (hn : 1 < Fintype.card G) (f : G → S) :
    ((findNewCollisionLoop G S H₁ k_lo ((Nat.clog 2 (Fintype.card G) : ℤ) - 1)).queries f : ℝ) ≤
      30 * Real.sqrt ((Fintype.card G : ℝ) * Real.log (Fintype.card G)) := by
  set k_hi : ℤ := (Nat.clog 2 (Fintype.card G) : ℤ) - 1
  have hk_hi_nonneg : 0 ≤ k_hi := by
    have : 1 ≤ Nat.clog 2 (Fintype.card G) := Nat.clog_pos (by decide) hn; omega
  set n : ℕ := Fintype.card G
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_ge : (2 / 3 : ℝ) ≤ Real.log n :=
    log_two_gt_two_thirds.le.trans (Real.log_le_log (by norm_num) hn_real)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log n) := by rw [Real.one_le_sqrt]; nlinarith
  have hlog_le_sqrt : Real.log n ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : Real.log n ≤ n := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)]
    nlinarith
  have hstep_neg1 : ((findNewCollisionStep G S H₁ (-1 : ℤ)).queries f : ℝ) ≤
      9 * Real.sqrt ((n : ℝ) * Real.log n) + 3 := by
    have h := findNewCollisionStep_queries_le_nonabelian H₁ (-1 : ℤ) f
    have hdiv : (Fintype.card G : ℝ) / (2 : ℝ) ^ (-1 : ℤ) = 2 * n := by norm_num [n]; ring
    rw [hdiv] at h
    have hlog_2n : max (Real.log (2 * n)) 0 ≤ 3 * Real.log n := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      exact max_le (by linarith [log_two_lt_one]) (by linarith)
    have hsqrt_le : Real.sqrt ((2 * n) * max (Real.log (2 * n)) 0) ≤
        Real.sqrt 6 * Real.sqrt ((n : ℝ) * Real.log n) := by
      calc Real.sqrt ((2 * n) * max (Real.log (2 * n)) 0)
          ≤ Real.sqrt ((2 * n) * (3 * Real.log n)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_2n (by positivity))
        _ = Real.sqrt 6 * Real.sqrt ((n : ℝ) * Real.log n) := by
            rw [show (2 * (n : ℝ)) * (3 * Real.log n) = 6 * ((n : ℝ) * Real.log n) by ring,
              Real.sqrt_mul (by norm_num)]
    have hsqrt6 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
    have hmul : Real.sqrt 6 * Real.sqrt ((n : ℝ) * Real.log n) ≤
        3 * Real.sqrt ((n : ℝ) * Real.log n) :=
      mul_le_mul_of_nonneg_right hsqrt6 (Real.sqrt_nonneg _)
    calc ((findNewCollisionStep G S H₁ (-1 : ℤ)).queries f : ℝ)
        ≤ 3 * Real.sqrt ((2 * n) * max (Real.log (2 * n)) 0) + 3 := h
      _ ≤ 3 * (Real.sqrt 6 * Real.sqrt ((n : ℝ) * Real.log n)) + 3 := by linarith
      _ ≤ 3 * (3 * Real.sqrt ((n : ℝ) * Real.log n)) + 3 := by linarith
      _ = 9 * Real.sqrt ((n : ℝ) * Real.log n) + 3 := by ring
  set r₀ : ℕ := Int.toNat (k_hi - 0 + 1)
  have hsum_nonneg := nonabelian_nonneg_sum_le H₁ k_hi 0 f le_rfl
    (by positivity) (by linarith) (by simp [n]) (max_le le_rfl (by linarith))
  have hsteps_le : Int.toNat (k_hi - k_lo + 1) ≤ r₀ + 1 := by omega
  have hloop_real : ((findNewCollisionLoop G S H₁ k_lo k_hi).queries f : ℝ) ≤
      (∑ i ∈ Finset.range r₀,
        ((findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f : ℝ)) +
        ((findNewCollisionStep G S H₁ (-1 : ℤ)).queries f : ℝ) := by
    by_cases hklt : k_hi < k_lo
    · rw [findNewCollisionLoop_def, show Int.toNat (k_hi - k_lo + 1) = 0 by omega,
        findNewCollisionAux_def, OracleAlg.queries_pure, Nat.cast_zero]
      positivity
    · have h1 := findNewCollisionAux_queries_le_of_stop (H₁ := H₁)
        (Int.toNat (k_hi - k_lo + 1)) k_hi k_lo f (by omega) (le_of_not_gt hklt) (Or.inr (by omega))
      have h2 : (∑ i ∈ Finset.range (Int.toNat (k_hi - k_lo + 1)),
          (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f) ≤
          ∑ i ∈ Finset.range (r₀ + 1),
            (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsteps_le)
          (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_range_succ, show k_hi - (r₀ : ℤ) = -1 by omega] at h2
      exact_mod_cast h1.trans h2
  have hr₀_le : (r₀ : ℝ) ≤ (3 / 2 : ℝ) * Real.log n + 1 := by
    have hk_nat_lt : k_hi.toNat < Nat.clog 2 (Fintype.card G) := by omega
    have hpow_lt : (2 : ℝ) ^ k_hi.toNat < n := by
      exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide)).mp hk_nat_lt
    have hlog_k : (k_hi.toNat : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_lt.le
    have hk_le : (k_hi.toNat : ℝ) ≤ (3 / 2 : ℝ) * Real.log n := by
      have h1 : (k_hi.toNat : ℝ) * (2 / 3) ≤ (k_hi.toNat : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left log_two_gt_two_thirds.le (Nat.cast_nonneg _)
      linarith
    have hr₀_cast : (r₀ : ℝ) = (k_hi.toNat : ℝ) + 1 := by
      exact_mod_cast (show r₀ = k_hi.toNat + 1 by omega)
    linarith
  have hc : (15 + 3 * Real.sqrt 2) * Real.sqrt ((n : ℝ) * Real.log n) ≤
      (39 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) :=
    mul_le_mul_of_nonneg_right (by linarith [sqrt_two_lt_three_halves]) (Real.sqrt_nonneg _)
  linarith

/-- Soundness of `findNewCollision`: whenever `(findNewCollision G S H₁).run f = some (a, b)`,
we have `f a = f b` and `a⁻¹ * b ∉ H₁`. -/
theorem findNewCollision_sound {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H₁ : Subgroup G) (f : G → S) (a b : G)
    (h : (findNewCollision G S H₁).run f = some (a, b)) : f a = f b ∧ a⁻¹ * b ∉ H₁ := by
  rw [findNewCollision_def, findNewCollisionLoop_def] at h
  exact findNewCollisionAux_sound _ _ h

/-- When `H₁ = H` and `f` hides `H`, `findNewCollision G S H₁` returns `none`. -/
theorem findNewCollision_run_eq_none_of_eq {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H H₁ : Subgroup G} (heq : H₁ = H)
    {f : G → S} (hf : HidesSubgroup f H) : (findNewCollision G S H₁).run f = none := by
  subst heq; by_contra hne
  obtain ⟨⟨a, b⟩, hab⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hfab, hnot⟩ := findNewCollision_sound H₁ f a b hab
  exact hnot ((hf a b).mp hfab)

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G]
    {H₁ H : Subgroup G} [Fintype H₁] [Fintype H] (hlt : H₁ < H) :
    Fintype.card H₁ < Fintype.card H := by
  obtain ⟨x, hxH, hxH₁⟩ := IsConcreteLE.exists_of_lt hlt
  refine Fintype.card_lt_of_injective_of_notMem (fun p : H₁ ↦ (⟨p.1, hlt.le p.2⟩ : H))
    (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : H → G) h)) (b := ⟨x, hxH⟩) ?_
  rintro ⟨y, hy⟩; exact hxH₁ (by cases hy; exact y.2)

private lemma subgroup_card_le_univ {G : Type*} [Group G] [Fintype G] (K : Subgroup G) :
    Fintype.card K ≤ Fintype.card G :=
  Fintype.card_subtype_le (fun x : G ↦ x ∈ K)

private lemma exists_adjusted_subgroup_of_lt {G : Type*} [Group G] [Fintype G]
    {H H₁ : Subgroup G} (hlt : H₁ < H)
    {G₀ : Subgroup G} (hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀)
    (hG₀_inf : G₀ ⊓ H₁ = ⊥) :
    ∃ G₀' : Subgroup G,
      Fintype.card G / Fintype.card H ≤ Fintype.card G₀' ∧
      Fintype.card G₀' ≤ Fintype.card G₀ ∧ G₀' ⊓ H₁ = ⊥ ∧
      ((∀ x y : G, x * y = y * x) → Fintype.card G₀' ≤ Fintype.card G / 2) := by
  by_cases hcomm : ∀ x y : G, x * y = y * x
  · by_cases hbot : H₁ = ⊥
    · let instComm : CommGroup G := { ‹Group G› with mul_comm := hcomm }
      obtain ⟨G₀', hcard'⟩ := @Group.IsCLT.exists_subgroup_card_eq_div G ‹Group G› ‹Fintype G›
        (@CommGroup.isCLT G instComm _) H
      refine ⟨G₀', le_of_eq hcard'.symm, hcard' ▸ hG₀_card, hbot ▸ inf_bot_eq G₀', fun _ ↦ ?_⟩
      rw [hcard']
      have hH_gt1 : 1 < Fintype.card H := by
        have hlt_c := subgroup_card_lt_of_lt hlt
        have hbot_c : @Fintype.card ↥(⊥ : Subgroup G) (⊥ : Subgroup G).fintypeOfFinite = 1 :=
          (@Fintype.card_eq_one_iff ↥(⊥ : Subgroup G) (⊥ : Subgroup G).fintypeOfFinite).mpr
            ⟨1, fun x ↦ Subtype.ext x.2⟩
        rw [hbot, hbot_c] at hlt_c; exact hlt_c
      exact Nat.div_le_div_left hH_gt1 (by decide)
    · refine ⟨G₀, hG₀_card, le_rfl, hG₀_inf, fun _ ↦ ?_⟩
      have hH₁_gt1 : 1 < Fintype.card H₁ := by
        obtain ⟨a, ha⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := H₁)).mp hbot
        exact Fintype.one_lt_card_iff.mpr ⟨a, 1, ha⟩
      have hinj : Function.Injective (fun p : G₀ × H₁ ↦ (p.1 : G) * (p.2 : G)) :=
        Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hG₀_inf)
      have hmul_le : Fintype.card G₀ * Fintype.card H₁ ≤ Fintype.card G := by
        simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ hinj
      exact (Nat.le_div_iff_mul_le (by decide)).mpr ((Nat.mul_le_mul_left _ hH₁_gt1).trans hmul_le)
  · exact ⟨G₀, hG₀_card, le_rfl, hG₀_inf, fun hc ↦ False.elim (hcomm hc)⟩

private lemma exists_k_bot_of_lt {G : Type*} [Group G] [Fintype G]
    {H H₁ : Subgroup G} (hlt : H₁ < H)
    {G₀ : Subgroup G} (hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀)
    (hG₀_inf : G₀ ⊓ H₁ = ⊥) :
    ∃ (G₀' : Subgroup G) (k_bot : ℤ),
      (Nat.clog 2 (scaleLowerCard G H₁) : ℤ) - 1 ≤ k_bot ∧
      k_bot ≤ (Nat.clog 2 (Fintype.card G) : ℤ) - 1 ∧
      InScaleWindow (Fintype.card G) k_bot (Fintype.card G₀') ∧
      G₀' ⊓ H₁ = ⊥ ∧ Fintype.card G / Fintype.card H ≤ Fintype.card G₀' ∧
      Fintype.card G₀' ≤ Fintype.card G₀ := by
  obtain ⟨G₀', hcard', hle', hinf', hcomm_half⟩ :=
    exists_adjusted_subgroup_of_lt hlt hG₀_card hG₀_inf
  have hinj : Function.Injective (fun p : G₀' × H₁ ↦ (p.1 : G) * (p.2 : G)) :=
    Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hinf')
  have hmul_le : Fintype.card G₀' * Fintype.card H₁ ≤ Fintype.card G := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ hinj
  have hH₁_le_div : Fintype.card H₁ ≤ Fintype.card G / Fintype.card G₀' :=
    (Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by rw [mul_comm]; exact hmul_le)
  have hm₁_le : scaleLowerCard G H₁ ≤ Fintype.card G / Fintype.card G₀' := by
    by_cases hcomm : ∀ x y : G, x * y = y * x
    · rw [scaleLowerCard_comm H₁ hcomm]
      have hhalf := hcomm_half hcomm
      have h2_le : 2 ≤ Fintype.card G / Fintype.card G₀' :=
        (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
          (by have := Nat.div_mul_le_self (Fintype.card G) 2; nlinarith)
      exact max_le h2_le hH₁_le_div
    · rw [scaleLowerCard_not_comm H₁ hcomm]; exact hH₁_le_div
  by_cases heq_n : Fintype.card G₀' = Fintype.card G
  · have hnot_comm : ¬ (∀ x y : G, x * y = y * x) := fun hcomm ↦ by
      have hhalf := hcomm_half hcomm
      have hn2 : 2 ≤ Fintype.card G := by
        have := subgroup_card_lt_of_lt hlt; have := subgroup_card_le_univ H; omega
      omega
    have hH₁_eq1 : Fintype.card H₁ = 1 := by
      have : 1 ≤ Fintype.card H₁ := Fintype.card_pos
      have : Fintype.card G * Fintype.card H₁ ≤ Fintype.card G := heq_n ▸ hmul_le
      nlinarith [Fintype.card_pos (α := G)]
    have hk_lo_eq : (Nat.clog 2 (scaleLowerCard G H₁) : ℤ) - 1 = -1 := by
      rw [scaleLowerCard_not_comm H₁ hnot_comm, hH₁_eq1]; simp
    refine ⟨G₀', -1, le_of_eq hk_lo_eq, by omega,
      (inScaleWindow_neg_one_iff _ _).mpr heq_n, hinf', hcard', hle'⟩
  · have hlt_n : Fintype.card G₀' < Fintype.card G :=
      lt_of_le_of_ne (subgroup_card_le_univ G₀') heq_n
    have hdvd : Fintype.card G₀' ∣ Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card G₀'
    refine ⟨G₀', (Nat.clog 2 (Fintype.card G / Fintype.card G₀') : ℤ) - 1, ?_, ?_,
      exists_inScaleWindow_of_dvd_of_lt Fintype.card_pos hdvd hlt_n, hinf', hcard', hle'⟩
    · have := Nat.clog_mono_right 2 hm₁_le; omega
    · have := Nat.clog_mono_right 2 (Nat.div_le_self (Fintype.card G) (Fintype.card G₀')); omega

private lemma exists_k_bot_loop_bound {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H H₁ : Subgroup G} (hle : H₁ ≤ H)
    {f : G → S} (hf : HidesSubgroup f H) {G₀ : Subgroup G}
    (hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀)
    (hG₀_inf : G₀ ⊓ H₁ = ⊥) {κ : ℝ} (hκ : 1 ≤ κ)
    (hG₀_ub : (Fintype.card G₀ : ℝ) ≤ κ * (Fintype.card G : ℝ) / Fintype.card H) :
    let k_hi : ℤ := (Nat.clog 2 (Fintype.card G) : ℤ) - 1
    let k_lo : ℤ := (Nat.clog 2 (scaleLowerCard G H₁) : ℤ) - 1
    let B : ℝ := κ * (Fintype.card G : ℝ) / Fintype.card H
    ((∀ x y : G, x * y = y * x) →
      ∃ k_bot : ℤ, 0 ≤ k_bot ∧
        (k_hi < k_bot ∨ (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ B) ∧
        (findNewCollisionLoop G S H₁ k_lo k_hi).queries f ≤
          ∑ i ∈ Finset.range (Int.toNat (k_hi - k_bot + 1)),
            (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f) ∧
    (¬ (∀ x y : G, x * y = y * x) →
      (Fintype.card G : ℝ) ≤ B ∨
        ∃ k_bot : ℤ, 0 ≤ k_bot ∧
          (k_hi < k_bot ∨ ((Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ B ∧
            (2 : ℝ) ^ (k_hi.toNat - k_bot.toNat) ≤ 2 * B)) ∧
          (findNewCollisionLoop G S H₁ k_lo k_hi).queries f ≤
            ∑ i ∈ Finset.range (Int.toNat (k_hi - k_bot + 1)),
              (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f) := by
  intro k_hi k_lo B
  have hpow_hi : (2 : ℝ) ^ k_hi.toNat ≤ Fintype.card G := by
    by_cases hn1 : Fintype.card G ≤ 1
    · have h1 : Fintype.card G = 1 := le_antisymm hn1 Fintype.card_pos
      simp [k_hi, h1]
    · have hclog_pos : 1 ≤ Nat.clog 2 (Fintype.card G) := Nat.clog_pos (by decide) (by omega)
      have hk_nat_lt : k_hi.toNat < Nat.clog 2 (Fintype.card G) := by dsimp only [k_hi]; omega
      exact_mod_cast ((Nat.lt_clog_iff_pow_lt (by decide)).mp hk_nat_lt).le
  have hpow_diff_of : ∀ k_bot : ℤ, 0 ≤ k_bot → ¬ k_hi < k_bot →
      (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ B →
      (2 : ℝ) ^ (k_hi.toNat - k_bot.toNat) ≤ 2 * B := by
    intro k_bot hbot hklt hbot_div
    rw [pow_sub₀ (2 : ℝ) (by norm_num) (by omega : k_bot.toNat ≤ k_hi.toNat), ← div_eq_mul_inv]
    have hdiv_le : (2 : ℝ) ^ k_hi.toNat / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ B :=
      (div_le_div_of_nonneg_right hpow_hi (by positivity)).trans hbot_div
    rw [pow_succ, div_mul_eq_div_div] at hdiv_le; linarith
  by_cases hlt : H₁ < H
  · obtain ⟨G₀', k_bot, hlo_bot, hbot_hi, hwin, hinf', hcard', hle'⟩ :=
      exists_k_bot_of_lt hlt hG₀_card hG₀_inf
    have hloop := findNewCollisionAux_queries_le_of_stop (Int.toNat (k_hi - k_lo + 1)) k_hi k_bot f
      (by omega) hbot_hi (Or.inl (findNewCollisionStep_complete hle hlt hf hwin hinf' hcard'))
    have hbot_div_of : 0 ≤ k_bot → (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ B := by
      intro hbot_nonneg
      have hwin_nat := (inScaleWindow_nat_iff (Fintype.card G) k_bot.toNat (Fintype.card G₀')).mp
        (by simpa [Int.toNat_of_nonneg hbot_nonneg] using hwin)
      have h1 : (Fintype.card G : ℝ) ≤
          (2 : ℝ) ^ (k_bot.toNat + 1) * (Fintype.card G₀' : ℝ) := by exact_mod_cast hwin_nat.1
      have h2 : (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_bot.toNat + 1) ≤ (Fintype.card G₀' : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h3 : (Fintype.card G₀' : ℝ) ≤ Fintype.card G₀ := by exact_mod_cast hle'
      exact h2.trans (h3.trans hG₀_ub)
    refine ⟨fun hcomm ↦ ?_, fun _ ↦ ?_⟩
    · have hk_lo_nonneg : 0 ≤ k_lo := by
        have hm2 : 2 ≤ scaleLowerCard G H₁ := by
          rw [scaleLowerCard_comm H₁ hcomm]; exact le_max_left _ _
        have : 1 ≤ Nat.clog 2 (scaleLowerCard G H₁) := Nat.clog_pos (by decide) hm2; omega
      have hbot_nonneg : 0 ≤ k_bot := hk_lo_nonneg.trans hlo_bot
      exact ⟨k_bot, hbot_nonneg, Or.inr (hbot_div_of hbot_nonneg), hloop⟩
    · by_cases hbot_neg1 : k_bot = -1
      · left; have hn_eq := (inScaleWindow_neg_one_iff _ _).mp (hbot_neg1 ▸ hwin)
        exact (by exact_mod_cast hn_eq.symm : (Fintype.card G : ℝ) = Fintype.card G₀').trans_le
          ((by exact_mod_cast hle' : (Fintype.card G₀' : ℝ) ≤ Fintype.card G₀).trans hG₀_ub)
      · right
        have hbot_nonneg : 0 ≤ k_bot := by
          have : -1 ≤ (Nat.clog 2 (scaleLowerCard G H₁) : ℤ) - 1 := by omega
          omega
        have hdiv := hbot_div_of hbot_nonneg
        exact ⟨k_bot, hbot_nonneg,
          Or.inr ⟨hdiv, hpow_diff_of k_bot hbot_nonneg (by omega) hdiv⟩, hloop⟩
  · have heq : H₁ = H := eq_of_le_of_not_lt hle hlt
    subst heq
    by_cases hklt : k_hi < k_lo
    · have hzero : (findNewCollisionLoop G S H₁ k_lo k_hi).queries f ≤
          ∑ i ∈ Finset.range (Int.toNat (k_hi - (k_hi + 1) + 1)),
            (findNewCollisionStep G S H₁ (k_hi - (i : ℤ))).queries f := by
        rw [findNewCollisionLoop_def, show Int.toNat (k_hi - k_lo + 1) = 0 by omega,
          findNewCollisionAux_def, OracleAlg.queries_pure]
        exact Nat.zero_le _
      have hk1_nonneg : 0 ≤ k_hi + 1 := by
        have : -1 ≤ (Nat.clog 2 (Fintype.card G) : ℤ) - 1 := by omega
        omega
      exact ⟨fun _ ↦ ⟨k_hi + 1, hk1_nonneg, Or.inl (by omega), hzero⟩,
        fun _ ↦ Or.inr ⟨k_hi + 1, hk1_nonneg, Or.inl (by omega), hzero⟩⟩
    · have hle_k : k_lo ≤ k_hi := le_of_not_gt hklt
      have hloop := findNewCollisionAux_queries_le_of_stop (H₁ := H₁)
        (Int.toNat (k_hi - k_lo + 1)) k_hi k_lo f (by omega) hle_k (Or.inr (by omega))
      have hbot_div_of : 0 ≤ k_lo → Fintype.card H₁ ≤ scaleLowerCard G H₁ →
          (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_lo.toNat + 1) ≤ B := by
        intro hk_lo hle_m
        have hpow : Fintype.card H₁ ≤ 2 ^ (k_lo.toNat + 1) := by
          have h2 := Nat.le_pow_clog (by decide : 1 < 2) (scaleLowerCard G H₁)
          rw [show Nat.clog 2 (scaleLowerCard G H₁) = k_lo.toNat + 1 by omega] at h2
          exact hle_m.trans h2
        have h1 : (Fintype.card G : ℝ) / (2 : ℝ) ^ (k_lo.toNat + 1) ≤
            (Fintype.card G : ℝ) / Fintype.card H₁ :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by exact_mod_cast Fintype.card_pos (α := H₁)) (by exact_mod_cast hpow)
        have h2 : (Fintype.card G : ℝ) / Fintype.card H₁ ≤ B := by
          rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := H₁))
            (by exact_mod_cast Fintype.card_pos (α := H₁))]
          nlinarith [show (0 : ℝ) ≤ (Fintype.card G : ℝ) * Fintype.card H₁ by positivity]
        exact h1.trans h2
      refine ⟨fun hcomm ↦ ?_, fun hnot_comm ↦ ?_⟩
      · have hm₁_ge2 : 2 ≤ scaleLowerCard G H₁ := by
          rw [scaleLowerCard_comm H₁ hcomm]; exact le_max_left _ _
        have hk_lo_nonneg : 0 ≤ k_lo := by
          have : 1 ≤ Nat.clog 2 (scaleLowerCard G H₁) := Nat.clog_pos (by decide) hm₁_ge2; omega
        have hle_m : Fintype.card H₁ ≤ scaleLowerCard G H₁ := by
          rw [scaleLowerCard_comm H₁ hcomm]; exact le_max_right _ _
        exact ⟨k_lo, hk_lo_nonneg, Or.inr (hbot_div_of hk_lo_nonneg hle_m), hloop⟩
      · by_cases hm₁_1 : Fintype.card H₁ ≤ 1
        · left; have hm₁_eq1 : Fintype.card H₁ = 1 := le_antisymm hm₁_1 Fintype.card_pos
          simp only [B, hm₁_eq1, Nat.cast_one, div_one]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) hκ
        · right
          have hm₁_gt1 : 1 < scaleLowerCard G H₁ := by
            rw [scaleLowerCard_not_comm H₁ hnot_comm]; omega
          have hk_lo_nonneg : 0 ≤ k_lo := by
            have : 1 ≤ Nat.clog 2 (scaleLowerCard G H₁) := Nat.clog_pos (by decide) hm₁_gt1; omega
          have hle_m : Fintype.card H₁ ≤ scaleLowerCard G H₁ := by
            rw [scaleLowerCard_not_comm H₁ hnot_comm]
          have hdiv := hbot_div_of hk_lo_nonneg hle_m
          exact ⟨k_lo, hk_lo_nonneg,
            Or.inr ⟨hdiv, hpow_diff_of k_lo hk_lo_nonneg hklt hdiv⟩, hloop⟩

private lemma findNewCollision_queries_le_abelian {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (hcomm : ∀ x y : G, x * y = y * x)
    {H H₁ : Subgroup G} (hle : H₁ ≤ H) {f : G → S} (hf : HidesSubgroup f H)
    {G₀ : Subgroup G} (hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀)
    (hG₀_inf : G₀ ⊓ H₁ = ⊥) {κ : ℝ} (hκ : 1 ≤ κ)
    (hG₀_ub : (Fintype.card G₀ : ℝ) ≤ κ * (Fintype.card G : ℝ) / Fintype.card H) :
    ((findNewCollision G S H₁).queries f : ℝ) ≤
      12 * (1 + Real.sqrt 2) * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H) := by
  obtain ⟨k_bot, hk_bot, hle_B, hloop⟩ :=
    (exists_k_bot_loop_bound (S := S) hle hf hG₀_card hG₀_inf hκ hG₀_ub).1 hcomm
  rw [findNewCollision_def]
  exact abelian_loop_queries_le hcomm H₁ _ _ k_bot f _ (by positivity) hk_bot hle_B hloop

private lemma findNewCollision_queries_le_nonabelian {G S : Type*} [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] {H H₁ : Subgroup G} (hle : H₁ ≤ H)
    {f : G → S} (hf : HidesSubgroup f H) {G₀ : Subgroup G}
    (hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀)
    (hG₀_inf : G₀ ⊓ H₁ = ⊥) {κ : ℝ} (hκ : 1 ≤ κ)
    (hG₀_ub : (Fintype.card G₀ : ℝ) ≤ κ * (Fintype.card G : ℝ) / Fintype.card H) :
    ((findNewCollision G S H₁).queries f : ℝ) ≤
      36 * Real.sqrt ((κ * (Fintype.card G : ℝ) / Fintype.card H) *
        max (Real.log (κ * (Fintype.card G : ℝ) / Fintype.card H)) 1) := by
  set B : ℝ := κ * (Fintype.card G : ℝ) / Fintype.card H
  have hB_ge1 : 1 ≤ B := by
    have hH_le : (Fintype.card H : ℝ) ≤ Fintype.card G := by
      exact_mod_cast subgroup_card_le_univ H
    have hH_pos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
    rw [le_div_iff₀ hH_pos]; nlinarith
  by_cases hcomm : ∀ x y : G, x * y = y * x
  · have hab := findNewCollision_queries_le_abelian hcomm hle hf hG₀_card hG₀_inf hκ hG₀_ub
    have hsqrt_le : Real.sqrt B ≤ Real.sqrt (B * max (Real.log B) 1) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) (le_max_right _ _))
    have hc : 12 * (1 + Real.sqrt 2) ≤ 36 := by linarith [sqrt_two_lt_three_halves]
    calc ((findNewCollision G S H₁).queries f : ℝ)
        ≤ 12 * (1 + Real.sqrt 2) * Real.sqrt B := hab
      _ ≤ 36 * Real.sqrt B := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      _ ≤ 36 * Real.sqrt (B * max (Real.log B) 1) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
  · have hn_gt1 : 1 < Fintype.card G := by
      by_contra hle1
      have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hcomm fun x y ↦ Subsingleton.elim _ _
    rcases (exists_k_bot_loop_bound (S := S) hle hf hG₀_card hG₀_inf hκ hG₀_ub).2 hcomm with
      hn_le_B | ⟨k_bot, hk_bot, hle_B, hloop⟩
    · rw [findNewCollision_def]
      have hneg1 := nonabelian_neg_one_loop_queries_le H₁
        ((Nat.clog 2 (scaleLowerCard G H₁) : ℤ) - 1) (by omega) hn_gt1 f
      have hsqrt_le : Real.sqrt ((Fintype.card G : ℝ) * Real.log (Fintype.card G)) ≤
          Real.sqrt (B * max (Real.log B) 1) :=
        Real.sqrt_le_sqrt (mul_le_mul hn_le_B
          ((Real.log_le_log (by exact_mod_cast Fintype.card_pos (α := G)) hn_le_B).trans
            (le_max_left _ _)) (by positivity) (by positivity))
      nlinarith [Real.sqrt_nonneg (B * max (Real.log B) 1)]
    · rw [findNewCollision_def]
      exact nonabelian_nonneg_loop_queries_le H₁ _ _ k_bot f B hB_ge1 hk_bot hle_B hloop

private lemma rpow_max_log_one_le_pure_log {B : ℝ} (hB2 : 2 ≤ B) :
    36 * Real.sqrt (B * max (Real.log B) 1) ≤ 52 * Real.sqrt (B * Real.log B) := by
  have hlog : 1 ≤ 2 * Real.log B := by
    linarith [Real.log_le_log (by norm_num) hB2, log_two_gt_two_thirds]
  have hmax : max (Real.log B) 1 ≤ 2 * Real.log B := max_le (by linarith) hlog
  have hprod : B * max (Real.log B) 1 ≤ 2 * (B * Real.log B) := by
    calc B * max (Real.log B) 1 ≤ B * (2 * Real.log B) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = 2 * (B * Real.log B) := by ring
  have hsqrt : Real.sqrt (B * max (Real.log B) 1) ≤
      Real.sqrt 2 * Real.sqrt (B * Real.log B) := by
    calc Real.sqrt (B * max (Real.log B) 1)
        ≤ Real.sqrt (2 * (B * Real.log B)) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt 2 * Real.sqrt (B * Real.log B) := Real.sqrt_mul (by norm_num) _
  have hc : 36 * Real.sqrt 2 ≤ 52 := by
    have hlt : Real.sqrt 2 < 13 / 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  calc 36 * Real.sqrt (B * max (Real.log B) 1)
      ≤ 36 * (Real.sqrt 2 * Real.sqrt (B * Real.log B)) :=
        mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = (36 * Real.sqrt 2) * Real.sqrt (B * Real.log B) := by ring
    _ ≤ 52 * Real.sqrt (B * Real.log B) :=
        mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

/-- Correctness and query complexity of `Papers.arxiv_2104_14436.findNewCollision`:
1. If `(findNewCollision G S H₁).run f = some (a, b)`, then `f a = f b` and `a⁻¹ * b ∉ H₁`.
2. When `f` hides `H` and `H₁ ≤ H`:
   - if `H₁ = H`, `(findNewCollision G S H₁).run f = none`;
   - if `H₁ < H` and `G` has a subgroup `G₀` with
     `Fintype.card G / Fintype.card H ≤ Fintype.card G₀` and `G₀ ⊓ H₁ = ⊥`, then
     `∃ a b : G, (findNewCollision G S H₁).run f = some (a, b) ∧ f a = f b ∧ a⁻¹ * b ∉ H₁`.
3. Under the same subgroup hypothesis, whenever `(Fintype.card G₀ : ℝ) ≤ κ * (Fintype.card G : ℝ) /
   Fintype.card H` for some `1 ≤ κ`:
   - if `G` is abelian, `((findNewCollision G S H₁).queries f : ℝ) ≤
     12 * (1 + Real.sqrt 2) * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H)`;
   - in general, `((findNewCollision G S H₁).queries f : ℝ) ≤
     36 * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H *
       max (Real.log (κ * (Fintype.card G : ℝ) / Fintype.card H)) 1)`, and when
     `2 ≤ κ * (Fintype.card G : ℝ) / Fintype.card H`,
     `((findNewCollision G S H₁).queries f : ℝ) ≤
       52 * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H *
         Real.log (κ * (Fintype.card G : ℝ) / Fintype.card H))`. -/
theorem thm_fnc (G S : Type*) [Group G] [Fintype G] [DecidableEq G] [DecidableEq S]
    (H H₁ : Subgroup G) (hle : H₁ ≤ H) (f : G → S) (hf : HidesSubgroup f H)
    (G₀ : Subgroup G) (hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀)
    (hG₀_inf : G₀ ⊓ H₁ = ⊥) :
    (∀ a b : G, (findNewCollision G S H₁).run f = some (a, b) → f a = f b ∧ a⁻¹ * b ∉ H₁) ∧
    (H₁ = H → (findNewCollision G S H₁).run f = none) ∧
    (H₁ < H → ∃ a b : G, (findNewCollision G S H₁).run f = some (a, b) ∧
      f a = f b ∧ a⁻¹ * b ∉ H₁) ∧
    (∀ κ : ℝ, 1 ≤ κ →
      (Fintype.card G₀ : ℝ) ≤ κ * (Fintype.card G : ℝ) / Fintype.card H →
      ((∀ x y : G, x * y = y * x) →
        ((findNewCollision G S H₁).queries f : ℝ) ≤
          12 * (1 + Real.sqrt 2) *
            Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H)) ∧
      (((findNewCollision G S H₁).queries f : ℝ) ≤
        36 * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H *
          max (Real.log (κ * (Fintype.card G : ℝ) / Fintype.card H)) 1)) ∧
      (2 ≤ κ * (Fintype.card G : ℝ) / Fintype.card H →
        ((findNewCollision G S H₁).queries f : ℝ) ≤
          52 * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H *
            Real.log (κ * (Fintype.card G : ℝ) / Fintype.card H)))) := by
  refine ⟨findNewCollision_sound H₁ f, fun heq ↦ findNewCollision_run_eq_none_of_eq heq hf,
    fun hlt ↦ ?_, fun κ hκ hG₀_ub ↦ ?_⟩
  · obtain ⟨G₀', k_bot, _, hbot_hi, hwin, hinf', hcard', -⟩ :=
      exists_k_bot_of_lt hlt hG₀_card hG₀_inf
    have hstop := findNewCollisionStep_complete hle hlt hf hwin hinf' hcard'
    have hne : (findNewCollision G S H₁).run f ≠ none := by
      rw [findNewCollision_def, findNewCollisionLoop_def]
      exact findNewCollisionAux_ne_none_of_step _ _ k_bot (by omega) hbot_hi hstop
    obtain ⟨⟨a, b⟩, hab⟩ := Option.ne_none_iff_exists'.mp hne
    exact ⟨a, b, hab, findNewCollision_sound H₁ f a b hab⟩
  · refine ⟨fun hcomm ↦ findNewCollision_queries_le_abelian hcomm hle hf hG₀_card hG₀_inf hκ
        hG₀_ub,
      findNewCollision_queries_le_nonabelian hle hf hG₀_card hG₀_inf hκ hG₀_ub, fun hB2 ↦ ?_⟩
    exact (findNewCollision_queries_le_nonabelian hle hf hG₀_card hG₀_inf hκ hG₀_ub).trans
      (rpow_max_log_one_le_pure_log hB2)

/-- Abelian query-complexity bound for `Papers.arxiv_2104_14436.findCollision`: when `G` is
abelian and `f` hides `H`, `findCollision G S` uses at most
`12 * (1 + Real.sqrt 2) * Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)` queries. -/
theorem thm_fc_abelian (G S : Type*) [Group G] [Fintype G] [DecidableEq G] [DecidableEq S]
    (hcomm : ∀ x y : G, x * y = y * x) (H : Subgroup G) (f : G → S)
    (hf : HidesSubgroup f H) :
    ((findCollision G S).queries f : ℝ) ≤
      12 * (1 + Real.sqrt 2) * Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H) := by
  let instComm : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  obtain ⟨G₀, hG₀⟩ := @Group.IsCLT.exists_subgroup_card_eq_div G ‹Group G› ‹Fintype G›
    (@CommGroup.isCLT G instComm _) H
  have hG₀_ub : (Fintype.card G₀ : ℝ) ≤ 1 * (Fintype.card G : ℝ) / Fintype.card H := by
    rw [hG₀, one_mul]; exact Nat.cast_div_le
  simpa [findCollision_def] using findNewCollision_queries_le_abelian hcomm (bot_le : ⊥ ≤ H) hf
    (le_of_eq hG₀.symm) (inf_bot_eq G₀) le_rfl hG₀_ub

/-- General non-abelian query-complexity bound for `Papers.arxiv_2104_14436.findCollision`: for
any finite group `G` (`1 < Fintype.card G`), `findCollision G S` uses at most
`30 * Real.sqrt ((Fintype.card G : ℝ) * Real.log (Fintype.card G))` queries. -/
theorem thm_fc_non_abelian (G S : Type*) [Group G] [Fintype G] [DecidableEq G] [DecidableEq S]
    (hn : 1 < Fintype.card G) (f : G → S) :
    ((findCollision G S).queries f : ℝ) ≤
      30 * Real.sqrt ((Fintype.card G : ℝ) * Real.log (Fintype.card G)) := by
  rw [findCollision_def, findNewCollision_def]
  exact nonabelian_neg_one_loop_queries_le (⊥ : Subgroup G) _ (by omega) hn f

/-- Subgroup-sensitive non-abelian query-complexity bound for
`Papers.arxiv_2104_14436.findCollision`: if `G` has a subgroup `G₀` of order `n₁` with
`(Fintype.card G : ℝ) / Fintype.card H ≤ n₁` and
`(n₁ : ℝ) ≤ κ * (Fintype.card G : ℝ) / Fintype.card H` (`1 ≤ κ`), then `findCollision G S` uses
at most `36 * Real.sqrt (κ * (|G| / |H|) * max (Real.log (κ * (|G| / |H|))) 1)` queries (and
`52 * Real.sqrt (κ * (|G| / |H|) * Real.log (κ * (|G| / |H|)))` when `2 ≤ κ * (|G| / |H|)`). -/
theorem thm_fc_non_abelian_subgroup (G S : Type*) [Group G] [Fintype G]
    [DecidableEq G] [DecidableEq S] (H : Subgroup G) (f : G → S)
    (hf : HidesSubgroup f H) (G₀ : Subgroup G) (n₁ : ℕ) (hG₀ : Fintype.card G₀ = n₁)
    (hlb : (Fintype.card G : ℝ) / Fintype.card H ≤ n₁) (κ : ℝ) (hκ : 1 ≤ κ)
    (hub : (n₁ : ℝ) ≤ κ * (Fintype.card G : ℝ) / Fintype.card H) :
    ((findCollision G S).queries f : ℝ) ≤
      36 * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H *
        max (Real.log (κ * (Fintype.card G : ℝ) / Fintype.card H)) 1) ∧
    (2 ≤ κ * (Fintype.card G : ℝ) / Fintype.card H →
      ((findCollision G S).queries f : ℝ) ≤
        52 * Real.sqrt (κ * (Fintype.card G : ℝ) / Fintype.card H *
          Real.log (κ * (Fintype.card G : ℝ) / Fintype.card H))) := by
  have hG₀_card : Fintype.card G / Fintype.card H ≤ Fintype.card G₀ := by
    exact_mod_cast (Nat.cast_div_le.trans (hlb.trans (by exact_mod_cast hG₀.symm.le)) :
      ((Fintype.card G / Fintype.card H : ℕ) : ℝ) ≤ Fintype.card G₀)
  have hna := findNewCollision_queries_le_nonabelian (S := S) (bot_le : ⊥ ≤ H) hf
    hG₀_card (inf_bot_eq G₀) hκ (hG₀ ▸ hub)
  rw [← findCollision_def] at hna
  exact ⟨hna, fun hB2 ↦ hna.trans (rpow_max_log_one_le_pure_log hB2)⟩

/-- CLT group corollary for `Papers.arxiv_2104_14436.findCollision`: if `Group.IsCLT G` and
`H < ⊤`, then `findCollision G S` uses at most `52 * Real.sqrt (((Fintype.card G : ℝ) /
Fintype.card H) * Real.log ((Fintype.card G : ℝ) / Fintype.card H))` queries. -/
theorem thm_fc_clt (G S : Type*) [Group G] [Fintype G] [DecidableEq G] [DecidableEq S]
    (hCLT : Group.IsCLT G) (H : Subgroup G) (hH : H < ⊤) (f : G → S)
    (hf : HidesSubgroup f H) :
    ((findCollision G S).queries f : ℝ) ≤
      52 * Real.sqrt (((Fintype.card G : ℝ) / Fintype.card H) *
        Real.log ((Fintype.card G : ℝ) / Fintype.card H)) := by
  obtain ⟨G₀, hG₀⟩ := hCLT.exists_subgroup_card_eq_div H
  have hdvd : Fintype.card H ∣ Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  have hlt_card : Fintype.card H < Fintype.card G := by
    have h1 := subgroup_card_lt_of_lt hH
    have htop : Fintype.card (⊤ : Subgroup G) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]
    omega
  have h2_le_div : 2 ≤ Fintype.card G / Fintype.card H :=
    (Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
      have hq1 : q ≠ 1 := fun h1 ↦ by simp [h1] at hq; omega
      have hq2 : 2 ≤ q := by omega
      nlinarith)
  have hdiv_exact : ((Fintype.card G / Fintype.card H : ℕ) : ℝ) =
      (Fintype.card G : ℝ) / Fintype.card H :=
    Nat.cast_div hdvd (by exact_mod_cast (Fintype.card_pos (α := H)).ne')
  have h2_real : 2 ≤ 1 * (Fintype.card G : ℝ) / Fintype.card H := by
    rw [one_mul, ← hdiv_exact]; exact_mod_cast h2_le_div
  simpa using (thm_fc_non_abelian_subgroup G S H f hf G₀ (Fintype.card G / Fintype.card H)
    hG₀ (le_of_eq hdiv_exact.symm) 1 le_rfl (by rw [one_mul, hdiv_exact])).2 h2_real

/-- `Papers.arxiv_2104_14436.findCollision` solves the Hidden Subgroup Problem over any finite
group `G` (`1 < Fintype.card G`) hiding `H : Subgroup G`, returning `none` iff `f` is injective
and `some (a, b)` with `a ≠ b ∧ f a = f b ∧ a⁻¹ * b ∈ H` otherwise, within the abelian and general
non-abelian query bounds. -/
theorem thm_fc (G S : Type*) [Group G] [Fintype G] [DecidableEq G] [DecidableEq S]
    (hn : 1 < Fintype.card G) (H : Subgroup G) (f : G → S) (hf : HidesSubgroup f H) :
    ((findCollision G S).run f = none ↔ Function.Injective f) ∧
    (∀ a b : G, (findCollision G S).run f = some (a, b) →
      a ≠ b ∧ f a = f b ∧ a⁻¹ * b ∈ H) ∧
    ((∀ x y : G, x * y = y * x) →
      ((findCollision G S).queries f : ℝ) ≤
        12 * (1 + Real.sqrt 2) * Real.sqrt ((Fintype.card G : ℝ) / Fintype.card H)) ∧
    (((findCollision G S).queries f : ℝ) ≤
      30 * Real.sqrt ((Fintype.card G : ℝ) * Real.log (Fintype.card G))) := by
  refine ⟨?_, fun a b hab ↦ ?_, fun hcomm ↦ thm_fc_abelian G S hcomm H f hf,
    thm_fc_non_abelian G S hn f⟩
  · constructor
    · intro hnone; by_contra hinj
      have hbot_lt : (⊥ : Subgroup G) < H :=
        lt_of_le_of_ne bot_le (Ne.symm (hf.ne_bot_iff_not_injective.mpr hinj))
      have htop_card : Fintype.card G / Fintype.card H ≤ Fintype.card (⊤ : Subgroup G) := by
        simpa using Nat.div_le_self (Fintype.card G) (Fintype.card H)
      obtain ⟨G₀', k_bot, _, hbot_hi, hwin, hinf', hcard', -⟩ :=
        exists_k_bot_of_lt hbot_lt htop_card (top_inf_eq ⊥)
      have hstop := findNewCollisionStep_complete (bot_le : (⊥ : Subgroup G) ≤ H) hbot_lt hf
        hwin hinf' hcard'
      have hne : (findCollision G S).run f ≠ none := by
        rw [findCollision_def, findNewCollision_def, findNewCollisionLoop_def]
        exact findNewCollisionAux_ne_none_of_step _ _ k_bot (by omega) hbot_hi hstop
      exact hne hnone
    · intro hinj; rw [findCollision_def]
      exact findNewCollision_run_eq_none_of_eq
        (hf.unique ((hidesSubgroup_bot_iff f).mpr hinj)).symm hf
  · rw [findCollision_def] at hab
    obtain ⟨hfab, hnot⟩ := findNewCollision_sound (⊥ : Subgroup G) f a b hab
    refine ⟨fun heq ↦ hnot ?_, hfab, (hf a b).mp hfab⟩
    rw [heq, inv_mul_cancel]; exact (⊥ : Subgroup G).one_mem

end MainTheorems

end Papers.arxiv_2104_14436
