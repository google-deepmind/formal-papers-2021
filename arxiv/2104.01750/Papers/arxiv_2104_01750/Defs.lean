module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, "Optimal Sampling
   Gaps for Adaptive Submodular Maximization", arXiv:2104.01750 (v5),
   https://arxiv.org/abs/2104.01750. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AdaptiveSubmodular.Basic
public import PaperLib.Optimization.AdaptiveSubmodular.Policy
public import PaperLib.Optimization.AdaptiveSubmodular.IndepFamily
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Independence System Lemmas

This module defines the core mathematical notions of Tang and Yuan (`arXiv:2104.01750v5`) on
top of `PaperLib.Optimization.AdaptiveSubmodular`:

1. **Independence systems and upper rank**: `upperRank`, `restrictIndep` ($\mathcal{I}^R_S$), and
   the three independence-system lemmas (`restrictIndep_isHereditaryFamily`,
   `restrictIndep_subset`, `upperRank_restrictIndep_singleton_compl_lt`,
   `restrictIndep_mono_left`).
2. **Conditional priors and policy marginal utility**: `condPrior` ($p(\cdot \mid \psi)$),
   `condPolicyMarginal` ($f_{\mathrm{avg}}(\pi \mid \psi)$), `IsRestrictedPolicy`
   ($\Omega(\mathcal{I}^R_S)$), `IsOptimalCondPolicy`, `optCondDetPolicy`, and `optCondPolicy`
   ($\pi^*(\mathcal{I}^R_S, \psi)$).
3. **Policywise submodularity and sampling gap**: `IsPolicywiseSubmodular`,
   `IsPolicyAdaptiveSubmodular`, `HasMinSamplingRate`, `HasExactSamplingRate`,
   `expectedSampleOptUtility`, `optFullUtility`, and `samplingGap`.

## Main declarations

* `Papers.arxiv_2104_01750.upperRank`, `Papers.arxiv_2104_01750.restrictIndep`
* `Papers.arxiv_2104_01750.restrictIndep_isHereditaryFamily`,
  `Papers.arxiv_2104_01750.restrictIndep_subset`
* `Papers.arxiv_2104_01750.upperRank_restrictIndep_singleton_compl_lt`,
  `Papers.arxiv_2104_01750.restrictIndep_mono_left`
* `Papers.arxiv_2104_01750.condPrior`, `Papers.arxiv_2104_01750.condPolicyMarginal`
* `Papers.arxiv_2104_01750.IsRestrictedPolicy`, `Papers.arxiv_2104_01750.IsOptimalCondPolicy`,
  `Papers.arxiv_2104_01750.optCondDetPolicy`, `Papers.arxiv_2104_01750.optCondPolicy`
* `Papers.arxiv_2104_01750.IsPolicywiseSubmodular`,
  `Papers.arxiv_2104_01750.IsPolicyAdaptiveSubmodular`
* `Papers.arxiv_2104_01750.HasMinSamplingRate`, `Papers.arxiv_2104_01750.HasExactSamplingRate`,
  `Papers.arxiv_2104_01750.expectedSampleOptUtility`,
  `Papers.arxiv_2104_01750.optFullUtility`, `Papers.arxiv_2104_01750.samplingGap`

## Source correspondence

* `online-nonmonotone.tex` (`arXiv:2104.01750v5`):
  * Section 3.1: `upperRank`, `restrictIndep`,
    `restrictIndep_isHereditaryFamily`, `restrictIndep_subset`,
    `upperRank_restrictIndep_singleton_compl_lt`, `restrictIndep_mono_left`.
  * Section 3.2–3.3: `condPrior`, `condPolicyMarginal`,
    `IsRestrictedPolicy`, `IsOptimalCondPolicy`, `optCondDetPolicy`, `optCondPolicy`.
  * Section 3.4 & Section 5: `IsPolicywiseSubmodular`,
    `IsPolicyAdaptiveSubmodular`, `HasMinSamplingRate`, `HasExactSamplingRate`, `samplingGap`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators NNReal ENNReal
open AdaptiveSubmodular

namespace Papers.arxiv_2104_01750

/-! ### Independence systems, upper rank, and restricted systems -/

section UpperRank
variable {V : Type*} [Fintype V]

/-- The upper rank `\mathrm{rank}(\mathcal{I}) = \max_{I \in \mathcal{I}} |I|` of a family of
finite subsets of a finite ground type `V`, defaulting to `0` when `ℐ` is empty. -/
noncomputable def upperRank (ℐ : Set (Finset V)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun I : Finset V ↦ I ∈ ℐ)).sup Finset.card

/-- Explicit `Finset.sup` formula for `upperRank`. -/
theorem upperRank_def (ℐ : Set (Finset V)) :
    upperRank ℐ =
      (@Finset.filter (Finset V) (fun I ↦ I ∈ ℐ)
        (fun I ↦ Classical.propDecidable (I ∈ ℐ)) Finset.univ).sup Finset.card := by
  unfold upperRank
  convert rfl

/-- Every independent set `I ∈ ℐ` has cardinality at most `upperRank ℐ`. -/
theorem card_le_upperRank {ℐ : Set (Finset V)} {I : Finset V} (hI : I ∈ ℐ) :
    I.card ≤ upperRank ℐ := by
  classical
  rw [upperRank_def]
  convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

/-- Whenever `ℐ` is nonempty, there exists `I ∈ ℐ` attaining `I.card = upperRank ℐ`. -/
theorem exists_card_eq_upperRank {ℐ : Set (Finset V)} (hne : ℐ.Nonempty) :
    ∃ I ∈ ℐ, I.card = upperRank ℐ := by
  classical
  obtain ⟨I₀, hI₀⟩ := hne
  let ℱ : Finset (Finset V) := Finset.univ.filter (fun I : Finset V ↦ I ∈ ℐ)
  have hℱne : ℱ.Nonempty := ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ I₀, hI₀⟩⟩
  obtain ⟨I, hIℱ, hmax⟩ := Finset.exists_max_image ℱ Finset.card hℱne
  refine ⟨I, (Finset.mem_filter.mp hIℱ).2,
    le_antisymm (card_le_upperRank (Finset.mem_filter.mp hIℱ).2) ?_⟩
  rw [upperRank_def]
  convert Finset.sup_le fun J hJ ↦ hmax J hJ

/-- For a family containing `∅`, `upperRank ℐ = 0` iff `∅` is the unique member of `ℐ`. -/
theorem upperRank_eq_zero_iff {ℐ : Set (Finset V)} (hempty : ∅ ∈ ℐ) :
    upperRank ℐ = 0 ↔ ∀ I ∈ ℐ, I = ∅ := by
  refine ⟨fun h0 I hI ↦ ?_, fun hall ↦ ?_⟩
  · have hle : I.card ≤ 0 := h0 ▸ card_le_upperRank hI
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  · obtain ⟨I, hI, hcard⟩ := exists_card_eq_upperRank ⟨∅, hempty⟩
    rw [← hcard, hall I hI, Finset.card_empty]

end UpperRank

section RestrictIndep
variable {V : Type*} [DecidableEq V]

/-- The restricted independence family `\mathcal{I}^R_S = \{A \mid A \cup S \in \mathcal{I},\;
A \subseteq R\}`. -/
@[expose] def restrictIndep (ℐ : Set (Finset V)) (R S : Finset V) : Set (Finset V) :=
  {A : Finset V | A ∪ S ∈ ℐ ∧ A ⊆ R}

/-- Definitional formula for `restrictIndep`. -/
theorem restrictIndep_def (ℐ : Set (Finset V)) (R S : Finset V) :
    restrictIndep ℐ R S = {A : Finset V | A ∪ S ∈ ℐ ∧ A ⊆ R} := rfl

/-- Membership characterization for `restrictIndep`. -/
@[simp, grind =]
theorem mem_restrictIndep_iff {ℐ : Set (Finset V)} {R S A : Finset V} :
    A ∈ restrictIndep ℐ R S ↔ A ∪ S ∈ ℐ ∧ A ⊆ R := Iff.rfl

/-- Restricting to `Finset.univ` and `∅` recovers `ℐ`. -/
@[simp]
theorem restrictIndep_univ_empty [Fintype V] (ℐ : Set (Finset V)) :
    restrictIndep ℐ Finset.univ ∅ = ℐ := by
  ext A
  simp

/-- Monotonicity of `restrictIndep` in the ambient subset `R`. -/
theorem restrictIndep_mono_right (ℐ : Set (Finset V)) {R₁ R₂ : Finset V}
    (hR : R₁ ⊆ R₂) (S : Finset V) :
    restrictIndep ℐ R₁ S ⊆ restrictIndep ℐ R₂ S :=
  fun _ ⟨hAS, hAR₁⟩ ↦ ⟨hAS, hAR₁.trans hR⟩

/-- Iterating `restrictIndep · R₂ ∅` on `restrictIndep ℐ R₁ S` intersects the ambient sets. -/
theorem restrictIndep_restrictIndep_empty (ℐ : Set (Finset V)) (R₁ R₂ S : Finset V) :
    restrictIndep (restrictIndep ℐ R₁ S) R₂ ∅ = restrictIndep ℐ (R₁ ∩ R₂) S := by
  ext A
  simp only [mem_restrictIndep_iff, Finset.union_empty, Finset.subset_inter_iff]
  tauto

/-- **Lemma `lem:6` (Part 1)**: If `(V, ℐ)` is an independence system and `S ∈ ℐ`, then
`(V, \mathcal{I}^R_S)` is also an independence system. -/
theorem restrictIndep_isHereditaryFamily {ℐ : Set (Finset V)}
    (hℐ : IsHereditaryFamily ℐ) {R S : Finset V} (hS : S ∈ ℐ) :
    IsHereditaryFamily (restrictIndep ℐ R S) := by
  refine ⟨?_, ?_⟩
  · simp [hS]
  · intro A B hBA ⟨hAS, hAR⟩
    exact ⟨hℐ.subset (Finset.union_subset_union_left hBA) hAS, hBA.trans hAR⟩

/-- **Lemma `lem:6` (Part 2)**: For every independence system `(V, ℐ)`, `\mathcal{I}^R_S \subseteq
\mathcal{I}`. -/
theorem restrictIndep_subset {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    (R S : Finset V) :
    restrictIndep ℐ R S ⊆ ℐ :=
  fun _ ⟨hAS, _⟩ ↦ hℐ.subset Finset.subset_union_left hAS

/-- **Lemma `lem:4` (Part 1)**: When `{e} ∈ ℐ`, `(V, \mathcal{I}^{V \setminus \{e\}}_{\{e\}})`
is an independence system. -/
theorem restrictIndep_singleton_compl_isHereditaryFamily [Fintype V]
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ) {e : V} (he : {e} ∈ ℐ) :
    IsHereditaryFamily (restrictIndep ℐ (Finset.univ.erase e) {e}) :=
  restrictIndep_isHereditaryFamily hℐ he

/-- **Lemma `lem:4` (Part 2)**: Whenever `\mathrm{rank}(\mathcal{I}) > 0` and `{e} ∈ ℐ`,
`\mathrm{rank}(\mathcal{I}^{V \setminus \{e\}}_{\{e\}}) < \mathrm{rank}(\mathcal{I})`. -/
theorem upperRank_restrictIndep_singleton_compl_lt [Fintype V]
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ) (hrank : 0 < upperRank ℐ) {e : V}
    (he : {e} ∈ ℐ) :
    upperRank (restrictIndep ℐ (Finset.univ.erase e) {e}) < upperRank ℐ := by
  have hsub_hered := restrictIndep_singleton_compl_isHereditaryFamily hℐ he
  obtain ⟨A, hA, hcardA⟩ := exists_card_eq_upperRank ⟨∅, hsub_hered.empty_mem⟩
  rcases mem_restrictIndep_iff.mp hA with ⟨hAe, hAer⟩
  have heA : e ∉ A := fun hm ↦ (Finset.mem_erase.mp (hAer hm)).1 rfl
  have hunion : A ∪ {e} = insert e A := by
    rw [Finset.union_comm, Finset.singleton_union]
  have hins_mem : insert e A ∈ ℐ := hunion ▸ hAe
  have hle_sub : upperRank (restrictIndep ℐ (Finset.univ.erase e) {e}) ≤ upperRank ℐ - 1 := by
    rw [← hcardA]
    have hins_card : (insert e A).card = A.card + 1 := Finset.card_insert_of_notMem heA
    have hle := card_le_upperRank hins_mem
    omega
  exact lt_of_le_of_lt hle_sub (Nat.sub_lt hrank zero_lt_one)

/-- **Lemma `lem:3`**: If `S' ⊆ S`, then `\mathcal{I}^R_S \subseteq \mathcal{I}^R_{S'}`. -/
theorem restrictIndep_mono_left {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    {R S S' : Finset V} (hS'S : S' ⊆ S) :
    restrictIndep ℐ R S ⊆ restrictIndep ℐ R S' :=
  fun _ ⟨hAS, hAR⟩ ↦ ⟨hℐ.subset (Finset.union_subset_union_right hS'S) hAS, hAR⟩

end RestrictIndep

/-! ### Conditional prior distribution -/

section ConditionalPrior
variable {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]

private lemma toReal_apply_eq_zero_iff {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal = 0 ↔ a ∉ p.support := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (p.apply_ne_top a), PMF.mem_support_iff, not_not]

/-- Conditional prior distribution `p(\cdot \mid \psi)` over full realizations conditioned on
`Φ ∼ ψ`, defined whenever `0 < probConsistent p ψ`. -/
noncomputable def condPrior (p : PMF (V → O)) (ψ : PartialRealization V O)
    (hψ : 0 < probConsistent p ψ) : PMF (V → O) :=
  PMF.ofFintype
    (fun φ ↦ ENNReal.ofReal
      ((if ψ.ConsistentWith φ then (p φ).toReal else 0) / probConsistent p ψ))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun φ _ ↦ div_nonneg
        (by split_ifs <;> positivity) hψ.le)]
      have hsum : (∑ φ : V → O,
          (if ψ.ConsistentWith φ then (p φ).toReal else 0) / probConsistent p ψ) = 1 := by
        rw [← Finset.sum_div, ← probConsistent_def, div_self hψ.ne']
      rw [hsum, ENNReal.ofReal_one])

/-- Real probability mass assigned to `φ` by `condPrior p ψ hψ`. -/
@[simp]
theorem condPrior_apply_toReal (p : PMF (V → O)) (ψ : PartialRealization V O)
    (hψ : 0 < probConsistent p ψ) (φ : V → O) :
    (condPrior p ψ hψ φ).toReal =
      (if ψ.ConsistentWith φ then (p φ).toReal else 0) / probConsistent p ψ := by
  rw [condPrior, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (by split_ifs <;> positivity) hψ.le

/-- Support characterization for `condPrior p ψ hψ`. -/
theorem mem_support_condPrior_iff (p : PMF (V → O)) (ψ : PartialRealization V O)
    (hψ : 0 < probConsistent p ψ) (φ : V → O) :
    φ ∈ (condPrior p ψ hψ).support ↔ φ ∈ p.support ∧ ψ.ConsistentWith φ := by
  rw [← not_iff_not, ← toReal_apply_eq_zero_iff, condPrior_apply_toReal, div_eq_zero_iff]
  simp only [hψ.ne', or_false]
  by_cases hcons : ψ.ConsistentWith φ
  · simp only [hcons, ↓reduceIte, toReal_apply_eq_zero_iff]
    tauto
  · simp only [hcons, ↓reduceIte]
    tauto

/-- Conditional consistency probability under `condPrior p ψ hψ` for an extension `ψ ≤ ψ'`. -/
theorem probConsistent_condPrior (p : PMF (V → O)) {ψ ψ' : PartialRealization V O}
    (hle : ψ ≤ ψ') (hψ : 0 < probConsistent p ψ) :
    probConsistent (condPrior p ψ hψ) ψ' = probConsistent p ψ' / probConsistent p ψ := by
  rw [probConsistent_def, probConsistent_def]
  have hterm : ∀ φ : V → O,
      (if ψ'.ConsistentWith φ then (condPrior p ψ hψ φ).toReal else 0) =
        (if ψ'.ConsistentWith φ then (p φ).toReal else 0) / probConsistent p ψ := by
    intro φ
    rw [condPrior_apply_toReal]
    by_cases h' : ψ'.ConsistentWith φ
    · have h : ψ.ConsistentWith φ := h'.of_le hle
      simp only [h', h, ↓reduceIte]
    · simp only [h', ↓reduceIte, zero_div]
  simp_rw [hterm, ← Finset.sum_div]

end ConditionalPrior

/-! ### Conditional marginal utility of policies, restriction, and optimal policies -/

section CondPolicyMarginal
variable {V O : Type*} [Fintype V] [Fintype O]

/-- **Definition `def:1` (Conditional Marginal Utility of a Policy)**:
`f_{\mathrm{avg}}(\pi \mid \psi) = \mathbb{E}_{\Phi, \Pi}[f(\mathrm{dom}(\psi) \cup V(\pi, \Phi),
\Phi) - f(\mathrm{dom}(\psi), \Phi) \mid \Phi \sim \psi]`, defaulting to `0` by real division when
`probConsistent p ψ = 0`. -/
noncomputable def condPolicyMarginal (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    (π : AdaptivePolicy V O) (ψ : PartialRealization V O) : ℝ := by
  classical
  exact (∑ d : DetPolicy V O, (π.law d).toReal *
    ∑ φ : V → O, if ψ.ConsistentWith φ then
      (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ) else 0) /
    probConsistent p ψ

/-- Finite-sum formula for `condPolicyMarginal` when `[DecidableEq V]` is available. -/
theorem condPolicyMarginal_def [DecidableEq V] (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    (π : AdaptivePolicy V O) (ψ : PartialRealization V O) :
    condPolicyMarginal f p π ψ =
      (∑ d : DetPolicy V O, (π.law d).toReal *
        ∑ φ : V → O, if ψ.ConsistentWith φ then
          (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ) else 0) /
      probConsistent p ψ := by
  unfold condPolicyMarginal
  convert rfl

/-- Division-free identity for `probConsistent p ψ * condPolicyMarginal f p π ψ`. -/
theorem probConsistent_mul_condPolicyMarginal [DecidableEq V] (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (π : AdaptivePolicy V O) (ψ : PartialRealization V O) :
    probConsistent p ψ * condPolicyMarginal f p π ψ =
      ∑ d : DetPolicy V O, (π.law d).toReal *
        ∑ φ : V → O, if ψ.ConsistentWith φ then
          (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ) else 0 := by
  rw [condPolicyMarginal_def]
  by_cases h0 : probConsistent p ψ = 0
  · rw [h0, zero_mul]
    symm
    refine Finset.sum_eq_zero fun d _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun φ _ ↦ ?_)
    by_cases hcons : ψ.ConsistentWith φ
    · have hnsupp : φ ∉ p.support := fun hφ ↦ probConsistent_eq_zero_iff.mp h0 φ hφ hcons
      simp only [hcons, ↓reduceIte, (toReal_apply_eq_zero_iff p φ).mpr hnsupp, zero_mul]
    · simp only [hcons, ↓reduceIte]
  · exact mul_div_cancel₀ _ h0

/-- At the empty partial realization `⊥`, `condPolicyMarginal` equals
`π.expectedUtility f p - emptyExpected f p`. -/
@[simp]
theorem condPolicyMarginal_bot (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    (π : AdaptivePolicy V O) :
    condPolicyMarginal f p π ⊥ = π.expectedUtility f p - emptyExpected f p := by
  classical
  rw [condPolicyMarginal_def, AdaptivePolicy.expectedUtility_def, emptyExpected_def,
    probConsistent_bot, div_one]
  simp only [PartialRealization.bot_consistentWith, ↓reduceIte, PartialRealization.dom_bot,
    Finset.empty_union, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- For a deterministic policy `ofDet d`, `condPolicyMarginal` simplifies to a single sum
over `φ`. -/
theorem condPolicyMarginal_ofDet [DecidableEq V] (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    (d : DetPolicy V O) (ψ : PartialRealization V O) :
    condPolicyMarginal f p (AdaptivePolicy.ofDet d) ψ =
      (∑ φ : V → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ) else 0) /
      probConsistent p ψ := by
  classical
  rw [condPolicyMarginal_def]
  have hterm : ∀ d' : DetPolicy V O,
      ((AdaptivePolicy.ofDet d).law d').toReal *
        (∑ φ : V → O, if ψ.ConsistentWith φ then
          (p φ).toReal * (f (ψ.dom ∪ d'.selectedSet φ) φ - f ψ.dom φ) else 0) =
      if d' = d then
        (∑ φ : V → O, if ψ.ConsistentWith φ then
          (p φ).toReal * (f (ψ.dom ∪ d.selectedSet φ) φ - f ψ.dom φ) else 0)
      else 0 := by
    intro d'
    by_cases hd : d' = d
    · subst hd; simp
    · simp [AdaptivePolicy.law_ofDet, PMF.pure_apply, hd]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The trivial policy `AdaptivePolicy.done` has zero conditional marginal utility. -/
@[simp]
theorem condPolicyMarginal_done (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    (ψ : PartialRealization V O) :
    condPolicyMarginal f p AdaptivePolicy.done ψ = 0 := by
  classical
  have hdone : (AdaptivePolicy.done : AdaptivePolicy V O) = AdaptivePolicy.ofDet DetPolicy.done :=
    rfl
  rw [hdone, condPolicyMarginal_ofDet]
  simp

/-- For `AdaptivePolicy.singleton e`, `condPolicyMarginal` coincides with `condMarginal f p e ψ`. -/
@[simp]
theorem condPolicyMarginal_singleton (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (e : V)
    (ψ : PartialRealization V O) :
    condPolicyMarginal f p (AdaptivePolicy.singleton e) ψ = condMarginal f p e ψ := by
  classical
  have hsing : (AdaptivePolicy.singleton e : AdaptivePolicy V O) =
      AdaptivePolicy.ofDet (DetPolicy.singleton e) := rfl
  rw [hsing, condPolicyMarginal_ofDet, condMarginal_def]
  simp only [DetPolicy.selectedSet_singleton, Finset.union_singleton]

/-- Decomposition of `condPolicyMarginal f p π ψ` as a `π.law`-weighted average over deterministic
policies. -/
theorem condPolicyMarginal_eq_sum_ofDet (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    (π : AdaptivePolicy V O) (ψ : PartialRealization V O) :
    condPolicyMarginal f p π ψ =
      ∑ d : DetPolicy V O, (π.law d).toReal *
        condPolicyMarginal f p (AdaptivePolicy.ofDet d) ψ := by
  classical
  rw [condPolicyMarginal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [condPolicyMarginal_ofDet, mul_div_assoc]

/-- When `0 < probConsistent p ψ`, `condPolicyMarginal f p π ψ` equals the expected marginal
utility of `π` under the conditional prior `condPrior p ψ hψ`. -/
theorem condPolicyMarginal_eq_condPrior [DecidableEq V] (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (π : AdaptivePolicy V O) (ψ : PartialRealization V O)
    (hψ : 0 < probConsistent p ψ) :
    condPolicyMarginal f p π ψ =
      π.expectedUtility (fun S φ ↦ f (ψ.dom ∪ S) φ - f ψ.dom φ) (condPrior p ψ hψ) := by
  rw [condPolicyMarginal_def, AdaptivePolicy.expectedUtility_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [condPrior_apply_toReal]
  by_cases hcons : ψ.ConsistentWith φ
  · simp only [hcons, ↓reduceIte, div_mul_eq_mul_div]
  · simp only [hcons, ↓reduceIte, zero_div, zero_mul]

end CondPolicyMarginal

section RestrictedPolicies
variable {V O : Type*} [DecidableEq V]

/-- **Definition `def:1` (`\mathcal{I}^R_S`-restricted Policy)**: `π ∈ \Omega(\mathcal{I}^R_S)` iff
for every `d ∈ π.law.support` and `φ ∈ p.support`, `d.selectedSet φ ∈ restrictIndep ℐ R S`. -/
@[expose] def IsRestrictedPolicy (ℐ : Set (Finset V)) (R S : Finset V)
    (p : PMF (V → O)) (π : AdaptivePolicy V O) : Prop :=
  π.IsFeasiblePolicy (restrictIndep ℐ R S) p

/-- Definitional equality for `IsRestrictedPolicy`. -/
theorem isRestrictedPolicy_def (ℐ : Set (Finset V)) (R S : Finset V)
    (p : PMF (V → O)) (π : AdaptivePolicy V O) :
    IsRestrictedPolicy ℐ R S p π = π.IsFeasiblePolicy (restrictIndep ℐ R S) p := rfl

/-- Characterization of `IsRestrictedPolicy`. -/
@[simp, grind =]
theorem isRestrictedPolicy_iff {ℐ : Set (Finset V)} {R S : Finset V}
    {p : PMF (V → O)} {π : AdaptivePolicy V O} :
    IsRestrictedPolicy ℐ R S p π ↔
      ∀ d ∈ π.law.support, ∀ φ ∈ p.support, d.selectedSet φ ∈ restrictIndep ℐ R S := Iff.rfl

end RestrictedPolicies

section OptimalCondPolicies
variable {V O : Type*} [Fintype V] [Fintype O]

/-- Optimality of an adaptive policy `π_opt` among `ℱ`-feasible policies maximizing
`condPolicyMarginal f p · ψ`. -/
@[expose] def IsOptimalCondPolicy (ℱ : Set (Finset V)) (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (ψ : PartialRealization V O) (π_opt : AdaptivePolicy V O) : Prop :=
  π_opt.IsFeasiblePolicy ℱ p ∧
    ∀ π : AdaptivePolicy V O, π.IsFeasiblePolicy ℱ p →
      condPolicyMarginal f p π ψ ≤ condPolicyMarginal f p π_opt ψ

/-- Characterization of `IsOptimalCondPolicy`. -/
@[simp, grind =]
theorem isOptimalCondPolicy_iff {ℱ : Set (Finset V)} {f : Finset V → (V → O) → ℝ}
    {p : PMF (V → O)} {ψ : PartialRealization V O} {π_opt : AdaptivePolicy V O} :
    IsOptimalCondPolicy ℱ f p ψ π_opt ↔
      π_opt.IsFeasiblePolicy ℱ p ∧
        ∀ π : AdaptivePolicy V O, π.IsFeasiblePolicy ℱ p →
          condPolicyMarginal f p π ψ ≤ condPolicyMarginal f p π_opt ψ := Iff.rfl

/-- At `ψ = ⊥`, `IsOptimalCondPolicy ℱ f p ⊥` is equivalent to `IsOptimalPolicy ℱ f p`. -/
theorem isOptimalCondPolicy_bot_iff {ℱ : Set (Finset V)} {f : Finset V → (V → O) → ℝ}
    {p : PMF (V → O)} {π_opt : AdaptivePolicy V O} :
    IsOptimalCondPolicy ℱ f p ⊥ π_opt ↔ π_opt.IsOptimalPolicy ℱ f p := by
  simp only [isOptimalCondPolicy_iff, AdaptivePolicy.isOptimalPolicy_iff,
    condPolicyMarginal_bot, sub_le_sub_iff_right]

/-- Whenever `∅ ∈ ℱ`, there exists a deterministic optimal policy maximizing
`condPolicyMarginal f p · ψ` over all `ℱ`-feasible randomized policies. -/
theorem exists_isOptimalCondPolicy {ℱ : Set (Finset V)} (hℱ : ∅ ∈ ℱ)
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (ψ : PartialRealization V O) :
    ∃ d_opt : DetPolicy V O, IsOptimalCondPolicy ℱ f p ψ (AdaptivePolicy.ofDet d_opt) := by
  classical
  let feas : Finset (DetPolicy V O) :=
    Finset.univ.filter (fun d ↦ ∀ φ ∈ p.support, d.selectedSet φ ∈ ℱ)
  have hdone : DetPolicy.done ∈ feas := by
    simp [feas, hℱ]
  obtain ⟨d_opt, hd_mem, hd_max⟩ :=
    Finset.exists_max_image feas
      (fun d ↦ condPolicyMarginal f p (AdaptivePolicy.ofDet d) ψ) ⟨DetPolicy.done, hdone⟩
  refine ⟨d_opt, ?_, ?_⟩
  · intro d hd φ hφ
    rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact (Finset.mem_filter.mp hd_mem).2 φ hφ
  · intro π hπ
    rw [condPolicyMarginal_eq_sum_ofDet]
    let M := condPolicyMarginal f p (AdaptivePolicy.ofDet d_opt) ψ
    calc
      ∑ d : DetPolicy V O,
          (π.law d).toReal * condPolicyMarginal f p (AdaptivePolicy.ofDet d) ψ
          ≤ ∑ d : DetPolicy V O, (π.law d).toReal * M := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        by_cases hsupp : d ∈ π.law.support
        · have hmem : d ∈ feas :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ d, fun φ hφ ↦ hπ d hsupp φ hφ⟩
          exact mul_le_mul_of_nonneg_left (hd_max d hmem) ENNReal.toReal_nonneg
        · have hz : π.law d = 0 := by
            rwa [PMF.mem_support_iff, not_not] at hsupp
          simp [hz]
      _ = (∑ d : DetPolicy V O, (π.law d).toReal) * M := by rw [← Finset.sum_mul]
      _ = M := by rw [PMF.sum_toReal_eq_one, one_mul]

/-- **Definition `def:1` (Optimal `ℱ`-restricted Policy on top of `ψ`)**: canonical choice of
deterministic optimal policy when `∅ ∈ ℱ`, and `DetPolicy.done` otherwise. -/
noncomputable def optCondDetPolicy (ℱ : Set (Finset V)) (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (ψ : PartialRealization V O) : DetPolicy V O := by
  classical
  exact if hℱ : ∅ ∈ ℱ then (exists_isOptimalCondPolicy hℱ f p ψ).choose else DetPolicy.done

/-- Canonical randomized wrapper `AdaptivePolicy.ofDet (optCondDetPolicy ℱ f p ψ)` representing
`\pi^*(\mathcal{F}, \psi)`. -/
noncomputable def optCondPolicy (ℱ : Set (Finset V)) (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (ψ : PartialRealization V O) : AdaptivePolicy V O :=
  AdaptivePolicy.ofDet (optCondDetPolicy ℱ f p ψ)

/-- `optCondPolicy` unfolds to `AdaptivePolicy.ofDet (optCondDetPolicy ...)`. -/
theorem optCondPolicy_def (ℱ : Set (Finset V)) (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (ψ : PartialRealization V O) :
    optCondPolicy ℱ f p ψ = AdaptivePolicy.ofDet (optCondDetPolicy ℱ f p ψ) := by
  unfold optCondPolicy
  rfl

/-- Whenever `∅ ∈ ℱ`, `optCondPolicy ℱ f p ψ` satisfies `IsOptimalCondPolicy ℱ f p ψ`. -/
theorem optCondPolicy_isOptimalCondPolicy {ℱ : Set (Finset V)} (hℱ : ∅ ∈ ℱ)
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (ψ : PartialRealization V O) :
    IsOptimalCondPolicy ℱ f p ψ (optCondPolicy ℱ f p ψ) := by
  classical
  rw [optCondPolicy_def, optCondDetPolicy, dite_eq_left hℱ]
  exact (exists_isOptimalCondPolicy hℱ f p ψ).choose_spec

/-- Whenever `∅ ∈ ℱ`, `optCondPolicy ℱ f p ψ` is `ℱ`-feasible. -/
theorem optCondPolicy_isFeasible {ℱ : Set (Finset V)} (hℱ : ∅ ∈ ℱ)
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (ψ : PartialRealization V O) :
    (optCondPolicy ℱ f p ψ).IsFeasiblePolicy ℱ p :=
  (optCondPolicy_isOptimalCondPolicy hℱ f p ψ).1

/-- Every `ℱ`-feasible policy `π` has conditional marginal utility at most that of
`optCondPolicy ℱ f p ψ`. -/
theorem condPolicyMarginal_le_optCondPolicy {ℱ : Set (Finset V)} (hℱ : ∅ ∈ ℱ)
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (ψ : PartialRealization V O)
    {π : AdaptivePolicy V O} (hπ : π.IsFeasiblePolicy ℱ p) :
    condPolicyMarginal f p π ψ ≤ condPolicyMarginal f p (optCondPolicy ℱ f p ψ) ψ :=
  (optCondPolicy_isOptimalCondPolicy hℱ f p ψ).2 π hπ

/-- Any two policies satisfying `IsOptimalCondPolicy ℱ f p ψ` have equal conditional marginal
utility. -/
theorem IsOptimalCondPolicy.condPolicyMarginal_eq {ℱ : Set (Finset V)}
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} {ψ : PartialRealization V O}
    {π₁ π₂ : AdaptivePolicy V O} (h₁ : IsOptimalCondPolicy ℱ f p ψ π₁)
    (h₂ : IsOptimalCondPolicy ℱ f p ψ π₂) :
    condPolicyMarginal f p π₁ ψ = condPolicyMarginal f p π₂ ψ :=
  le_antisymm (h₂.2 π₁ h₁.1) (h₁.2 π₂ h₂.1)

/-- At `ψ = ⊥`, `optCondPolicy ℱ f p ⊥` maximizes `expectedUtility f p` over `ℱ`. -/
theorem expectedUtility_le_optCondPolicy_bot {ℱ : Set (Finset V)} (hℱ : ∅ ∈ ℱ)
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) {π : AdaptivePolicy V O}
    (hπ : π.IsFeasiblePolicy ℱ p) :
    π.expectedUtility f p ≤ (optCondPolicy ℱ f p ⊥).expectedUtility f p := by
  have h := condPolicyMarginal_le_optCondPolicy hℱ f p ⊥ hπ
  simpa only [condPolicyMarginal_bot, sub_le_sub_iff_right] using h

/-- Monotonicity of optimal unconditional expected utility with respect to `ℱ₁ ⊆ ℱ₂`. -/
theorem expectedUtility_optCondPolicy_bot_mono {ℱ₁ ℱ₂ : Set (Finset V)} (hℱ₁ : ∅ ∈ ℱ₁)
    (hsub : ℱ₁ ⊆ ℱ₂) (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) :
    (optCondPolicy ℱ₁ f p ⊥).expectedUtility f p ≤ (optCondPolicy ℱ₂ f p ⊥).expectedUtility f p :=
  expectedUtility_le_optCondPolicy_bot (hsub hℱ₁) f p
    (fun d hd φ hφ ↦ hsub (optCondPolicy_isFeasible hℱ₁ f p ⊥ d hd φ hφ))

end OptimalCondPolicies

/-! ### Policywise submodularity, policy-adaptive submodularity, and sampling gap -/

section SubmodularityNotions
variable {V O : Type*} [Fintype V] [Fintype O]

/-- **Definition (Policywise Submodularity)**: `f : 2^V × O^V → ℝ` is policywise submodular with
respect to prior `p` and independence system `(V, ℐ)` if for all `ψa ≤ ψb` with `ψb.dom ∈ ℐ`
and `0 < probConsistent p ψb`, and all `R ⊆ V` disjoint from `ψb.dom`,
`f_{\mathrm{avg}}(\pi^*(\mathcal{I}^R_{\mathrm{dom}(\psi^b)}, \psi^a) \mid \psi^a) \ge
f_{\mathrm{avg}}(\pi^*(\mathcal{I}^R_{\mathrm{dom}(\psi^b)}, \psi^b) \mid \psi^b)`. -/
@[expose] def IsPolicywiseSubmodular [DecidableEq V] (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (ℐ : Set (Finset V)) : Prop :=
  ∀ ⦃ψa ψb : PartialRealization V O⦄, ψa ≤ ψb → ψb.dom ∈ ℐ → 0 < probConsistent p ψb →
    ∀ ⦃R : Finset V⦄, Disjoint R ψb.dom →
      condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψb) ψb ≤
        condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψa) ψa

/-- Definitional equality for `IsPolicywiseSubmodular`. -/
theorem isPolicywiseSubmodular_def [DecidableEq V] (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (ℐ : Set (Finset V)) :
    IsPolicywiseSubmodular f p ℐ =
      (∀ ⦃ψa ψb : PartialRealization V O⦄, ψa ≤ ψb → ψb.dom ∈ ℐ → 0 < probConsistent p ψb →
        ∀ ⦃R : Finset V⦄, Disjoint R ψb.dom →
          condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψb) ψb ≤
            condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψa) ψa) := rfl

/-- Characterization of `IsPolicywiseSubmodular`. -/
@[simp, grind =]
theorem isPolicywiseSubmodular_iff [DecidableEq V] {f : Finset V → (V → O) → ℝ}
    {p : PMF (V → O)} {ℐ : Set (Finset V)} :
    IsPolicywiseSubmodular f p ℐ ↔
      ∀ ⦃ψa ψb : PartialRealization V O⦄, ψa ≤ ψb → ψb.dom ∈ ℐ → 0 < probConsistent p ψb →
        ∀ ⦃R : Finset V⦄, Disjoint R ψb.dom →
          condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψb) ψb ≤
            condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ R ψb.dom) f p ψa) ψa := Iff.rfl

/-- **Definition `def:12` (Policy-adaptive Submodularity, Fujii & Kashima 2016)**: `f` is
policy-adaptive submodular w.r.t. `p` if for all `ψa ≤ ψb` with `0 < probConsistent p ψb` and
every policy `π` whose selected sets on `p.support` are disjoint from `ψb.dom`,
`f_{\mathrm{avg}}(\pi \mid \psi^a) \ge f_{\mathrm{avg}}(\pi \mid \psi^b)`. -/
@[expose] def IsPolicyAdaptiveSubmodular (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) : Prop :=
  ∀ ⦃ψa ψb : PartialRealization V O⦄, ψa ≤ ψb → 0 < probConsistent p ψb →
    ∀ ⦃π : AdaptivePolicy V O⦄,
      (∀ d ∈ π.law.support, ∀ φ ∈ p.support, Disjoint (d.selectedSet φ) ψb.dom) →
      condPolicyMarginal f p π ψb ≤ condPolicyMarginal f p π ψa

/-- Definitional equality for `IsPolicyAdaptiveSubmodular`. -/
theorem isPolicyAdaptiveSubmodular_def (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) :
    IsPolicyAdaptiveSubmodular f p =
      (∀ ⦃ψa ψb : PartialRealization V O⦄, ψa ≤ ψb → 0 < probConsistent p ψb →
        ∀ ⦃π : AdaptivePolicy V O⦄,
          (∀ d ∈ π.law.support, ∀ φ ∈ p.support, Disjoint (d.selectedSet φ) ψb.dom) →
          condPolicyMarginal f p π ψb ≤ condPolicyMarginal f p π ψa) := rfl

/-- Characterization of `IsPolicyAdaptiveSubmodular`. -/
@[simp, grind =]
theorem isPolicyAdaptiveSubmodular_iff {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} :
    IsPolicyAdaptiveSubmodular f p ↔
      ∀ ⦃ψa ψb : PartialRealization V O⦄, ψa ≤ ψb → 0 < probConsistent p ψb →
        ∀ ⦃π : AdaptivePolicy V O⦄,
          (∀ d ∈ π.law.support, ∀ φ ∈ p.support, Disjoint (d.selectedSet φ) ψb.dom) →
          condPolicyMarginal f p π ψb ≤ condPolicyMarginal f p π ψa := Iff.rfl

end SubmodularityNotions

section SamplingDefinitions
variable {V O : Type*} [Fintype V] [DecidableEq V]

/-- A distribution `𝒟 : PMF (Finset V)` has minimum marginal sampling rate `r` if every item
`e : V` is included in `T ∼ 𝒟` with probability at least `r`. -/
@[expose] def HasMinSamplingRate (𝒟 : PMF (Finset V)) (r : ℝ) : Prop :=
  ∀ e : V, r ≤ ∑ T : Finset V, if e ∈ T then (𝒟 T).toReal else 0

/-- A distribution `𝒟 : PMF (Finset V)` has exact marginal sampling rate `r` if every item
`e : V` is included in `T ∼ 𝒟` with probability equal to `r`. -/
@[expose] def HasExactSamplingRate (𝒟 : PMF (Finset V)) (r : ℝ) : Prop :=
  ∀ e : V, (∑ T : Finset V, if e ∈ T then (𝒟 T).toReal else 0) = r

/-- Every distribution with exact marginal rate `r` has minimum marginal rate `r`. -/
theorem HasExactSamplingRate.hasMinSamplingRate {𝒟 : PMF (Finset V)} {r : ℝ}
    (h : HasExactSamplingRate 𝒟 r) : HasMinSamplingRate 𝒟 r :=
  fun e ↦ (h e).ge

/-- Expected utility `\mathbb{E}_{T \sim \mathcal{D}}[f_{\mathrm{avg}}(\pi^*_T)]` of optimal
`T`-restricted policies over a random sample `T ∼ 𝒟`. -/
noncomputable def expectedSampleOptUtility [Fintype O] (ℐ : Set (Finset V))
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (𝒟 : PMF (Finset V)) : ℝ :=
  ∑ T : Finset V, (𝒟 T).toReal * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p

/-- Definitional formula for `expectedSampleOptUtility`. -/
theorem expectedSampleOptUtility_def [Fintype O] (ℐ : Set (Finset V))
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (𝒟 : PMF (Finset V)) :
    expectedSampleOptUtility ℐ f p 𝒟 =
      ∑ T : Finset V,
        (𝒟 T).toReal * (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p := by
  unfold expectedSampleOptUtility
  rfl

/-- Expected utility `f_{\mathrm{avg}}(\pi^*_V)` of an optimal policy on the full ground set. -/
noncomputable def optFullUtility [Fintype O] (ℐ : Set (Finset V))
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) : ℝ :=
  (optCondPolicy (restrictIndep ℐ Finset.univ ∅) f p ⊥).expectedUtility f p

/-- Definitional formula for `optFullUtility`. -/
theorem optFullUtility_def [Fintype O] (ℐ : Set (Finset V))
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) :
    optFullUtility ℐ f p =
      (optCondPolicy (restrictIndep ℐ Finset.univ ∅) f p ⊥).expectedUtility f p := by
  unfold optFullUtility
  rfl

end SamplingDefinitions

/-- **Definition (Sampling Gap)**: Worst-case supremum ratio `f_{\mathrm{avg}}(\pi^*_V) /
\mathbb{E}_T[f_{\mathrm{avg}}(\pi^*_T)]` over all policywise submodular instances `(f, p, V, ℐ)`
with `0 ≤ f(\emptyset)` and all sampling distributions `𝒟` with marginal inclusion probability at
least `r`. -/
noncomputable def samplingGap (r : ℝ) : ℝ :=
  sSup {g : ℝ | ∃ (n m : ℕ) (ℐ : Set (Finset (Fin n)))
    (f : Finset (Fin n) → (Fin n → Fin m) → ℝ) (p : PMF (Fin n → Fin m))
    (𝒟 : PMF (Finset (Fin n))),
    IsHereditaryFamily ℐ ∧ IsPolicywiseSubmodular f p ℐ ∧ 0 ≤ emptyExpected f p ∧
      HasMinSamplingRate 𝒟 r ∧ 0 < expectedSampleOptUtility ℐ f p 𝒟 ∧
      g = optFullUtility ℐ f p / expectedSampleOptUtility ℐ f p 𝒟}

/-- Definitional formula for `samplingGap`. -/
theorem samplingGap_def (r : ℝ) :
    samplingGap r =
      sSup {g : ℝ | ∃ (n m : ℕ) (ℐ : Set (Finset (Fin n)))
        (f : Finset (Fin n) → (Fin n → Fin m) → ℝ) (p : PMF (Fin n → Fin m))
        (𝒟 : PMF (Finset (Fin n))),
        IsHereditaryFamily ℐ ∧ IsPolicywiseSubmodular f p ℐ ∧ 0 ≤ emptyExpected f p ∧
          HasMinSamplingRate 𝒟 r ∧ 0 < expectedSampleOptUtility ℐ f p 𝒟 ∧
          g = optFullUtility ℐ f p / expectedSampleOptUtility ℐ f p 𝒟} := by
  unfold samplingGap
  rfl

end Papers.arxiv_2104_01750
