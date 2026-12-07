module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajad Khodadadian, Mohamed Nafea, AmirEmad
   Ghassami, Negar Kiyavash, "Information Theoretic Measures for Fairness-aware Feature
   Selection", arXiv:2106.00772 (v2), https://arxiv.org/abs/2106.00772. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00772.MutualInfoCalculus

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Bivariate Decomposition of Mutual Information into Unique, Shared, and Synergistic Components

This module formalizes Section 2.1, Figure 1, and Equations (2.1)–(2.3) of Khodadadian, Nafea,
Ghassami, and Kiyavash,
*Information Theoretic Measures for Fairness-aware Feature Selection* (`arXiv:2106.00772v2`),
building on `Papers.arxiv_2106_00772.MutualInfoCalculus` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_00772.marginalCompatSet`, `Papers.arxiv_2106_00772.tripleCondMutualInfo`,
  `Papers.arxiv_2106_00772.uniqueInfoRV`, `Papers.arxiv_2106_00772.sharedInfoRV`,
  `Papers.arxiv_2106_00772.synergisticInfoRV`: $\Delta_P$, $I_Q$, $UI$, $SI$, and $CI$.
- `Papers.arxiv_2106_00772.exists_mem_marginalCompatSet_tripleCondMutualInfo_eq_uniqueInfoRV`:
  compactness attainment justifying $\min_{Q \in \Delta_P}$ in Equation (2.3).
- `Papers.arxiv_2106_00772.condIndepGluedMeasure`, `Papers.arxiv_2106_00772.sharedInfoRV_comm`,
  `Papers.arxiv_2106_00772.synergisticInfoRV_comm`,
  `Papers.arxiv_2106_00772.mutualInfoRVReal_prod_eq_bivariate_decomposition`,
  `Papers.arxiv_2106_00772.uniqueInfoRV_comp_right_ge`,
  `Papers.arxiv_2106_00772.sharedInfoRV_comp_right_le`,
  `Papers.arxiv_2106_00772.sharedInfoRV_comp_left_le`: non-negativity, symmetry, Equations
  (2.1)–(2.2), conditional-independence evaluation, and coarse-graining monotonicity.

## Source correspondence

In `main.tex`: Section 2.1, Figure 1,
Equations (2.1)–(2.3), and Appendices B–D.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2106_00772

/-! ### Finite-Alphabet Marginal and Point-Mass Helpers -/

section FiniteMeasureHelpers

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

variable {X Y Z α β γ : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

omit [MeasurableSingletonClass X] in
private lemma measureReal_preimage_singleton (Q : Measure X) {f : X → Y} (hf : Measurable f)
    (y : Y) : Q.real (f ⁻¹' {y}) = (Q.map f).real {y} := by
  rw [Measure.real, ← Measure.map_apply hf (measurableSet_singleton y)]; rfl
private lemma measure_ext_of_singleton [Finite X] {μ ν : Measure X}
    (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  ext s _; rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x
omit [MeasurableSingletonClass X] in
private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure X)
    (A : Set X) : (∑ z ∈ s, μ z) A = ∑ z ∈ s, μ z A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
private lemma sum_smul_dirac_apply_singleton [Fintype X] (w : X → ℝ≥0∞) (x : X) :
    (∑ z : X, w z • Measure.dirac z) {x} = w x := by
  classical
  rw [finset_sum_measure_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun z _ h ↦
    by simp [Measure.dirac_apply' z (measurableSet_singleton x), h]]
  simp [Measure.dirac_apply' x (measurableSet_singleton x)]
private lemma map_apply_singleton_eq_sum_filter [Fintype X] [DecidableEq Y]
    (Q : Measure X) (f : X → Y) (y : Y) : (Q.map f) {y} = ∑ x : X with f x = y, Q {x} := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    show f ⁻¹' ({y} : Set Y) = ((Finset.univ.filter fun x ↦ f x = y : Finset X) : Set X) by
      ext x; simp, ← sum_measure_singleton]
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma map_singleton_eq_sum_image [Fintype X] (Q : Measure Y) {f : Y → Z} (hf : Measurable f)
    {z : Z} (g : X → Y) (hg : Function.Injective g) (hpre : f ⁻¹' {z} = Set.range g) :
    (Q.map f) {z} = ∑ x : X, Q {g x} := by
  classical
  rw [Measure.map_apply hf (measurableSet_singleton z), hpre,
    show Set.range g = ((Finset.univ.image g : Finset Y) : Set Y) by ext y; simp,
    ← sum_measure_singleton, Finset.sum_image fun _ _ _ _ h ↦ hg h]
private lemma map_fst_singleton [Fintype β] (μ : Measure (α × β)) (t : α) :
    (μ.map Prod.fst) {t} = ∑ r₁ : β, μ {(t, r₁)} :=
  map_singleton_eq_sum_image μ measurable_fst (fun r₁ ↦ (t, r₁)) (fun _ _ h ↦ by simpa using h)
    (by ext ⟨a, b⟩; simp [eq_comm])
private lemma map_snd_singleton [Fintype X] (μ : Measure (X × Y)) (y : Y) :
    (μ.map Prod.snd) {y} = ∑ x : X, μ {(x, y)} :=
  map_singleton_eq_sum_image μ measurable_snd (fun x ↦ (x, y)) (fun _ _ h ↦ by simpa using h)
    (by ext ⟨a, b⟩; simp [eq_comm])
private lemma map_fst_snd_fst_singleton [Fintype γ] (Q : Measure (α × β × γ)) (t : α) (r₁ : β) :
    (Q.map fun z ↦ (z.1, z.2.1)) {(t, r₁)} = ∑ r₂ : γ, Q {(t, r₁, r₂)} :=
  map_singleton_eq_sum_image Q (by fun_prop) (fun r₂ ↦ (t, r₁, r₂)) (fun _ _ h ↦ by simpa using h)
    (by ext ⟨a, b, c⟩; simp; grind)
private lemma map_fst_snd_snd_singleton [Fintype β] (Q : Measure (α × β × γ)) (t : α) (r₂ : γ) :
    (Q.map fun z ↦ (z.1, z.2.2)) {(t, r₂)} = ∑ r₁ : β, Q {(t, r₁, r₂)} :=
  map_singleton_eq_sum_image Q (by fun_prop) (fun r₁ ↦ (t, r₁, r₂)) (fun _ _ h ↦ by simpa using h)
    (by ext ⟨a, b, c⟩; simp; grind)

end FiniteMeasureHelpers

/-! ### Section 2.1: Bivariate Decomposition of Mutual Information -/

section BivariateDecomposition

variable {Ω α β γ α' β' γ' : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ']
  {T : Ω → α} {R₁ : Ω → β} {R₂ : Ω → γ} {P : Measure Ω}

/-- The **marginal-compatible simplex** $\Delta_P = \{Q \in \Delta : Q_{T, R_1} = P_{T, R_1},\,
Q_{T, R_2} = P_{T, R_2}\}$ of joint probability measures on $\alpha \times \beta \times \gamma$. -/
def marginalCompatSet (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    Set (Measure (α × β × γ)) :=
  {Q : Measure (α × β × γ) | IsProbabilityMeasure Q ∧
    Q.map (fun z ↦ (z.1, z.2.1)) = P.map (fun ω ↦ (T ω, R₁ ω)) ∧
    Q.map (fun z ↦ (z.1, z.2.2)) = P.map (fun ω ↦ (T ω, R₂ ω))}
/-- Definitional unfolding of `marginalCompatSet`. -/
lemma marginalCompatSet_def (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    marginalCompatSet T R₁ R₂ P = {Q : Measure (α × β × γ) | IsProbabilityMeasure Q ∧
      Q.map (fun z ↦ (z.1, z.2.1)) = P.map (fun ω ↦ (T ω, R₁ ω)) ∧
      Q.map (fun z ↦ (z.1, z.2.2)) = P.map (fun ω ↦ (T ω, R₂ ω))} := by rfl
/-- Membership characterization for `marginalCompatSet`. -/
@[simp, grind =]
theorem mem_marginalCompatSet_iff {Q : Measure (α × β × γ)} :
    Q ∈ marginalCompatSet T R₁ R₂ P ↔ IsProbabilityMeasure Q ∧
      Q.map (fun z ↦ (z.1, z.2.1)) = P.map (fun ω ↦ (T ω, R₁ ω)) ∧
      Q.map (fun z ↦ (z.1, z.2.2)) = P.map (fun ω ↦ (T ω, R₂ ω)) := by exact Iff.rfl

/-- The true joint law $P_{T, R_1, R_2}$ lies in $\Delta_P$. -/
theorem jointMap_mem_marginalCompatSet [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    P.map (fun ω ↦ (T ω, R₁ ω, R₂ ω)) ∈ marginalCompatSet T R₁ R₂ P := by
  have hTR := hT.prodMk (hR₁.prodMk hR₂)
  refine ⟨isProbabilityMeasure_map_of_aemeasurable hTR, ?_, ?_⟩ <;>
    (rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hTR]; rfl)

/-- The marginal-compatible simplex $\Delta_P$ is nonempty under a probability measure $P$. -/
theorem marginalCompatSet_nonempty [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) : (marginalCompatSet T R₁ R₂ P).Nonempty :=
  ⟨_, jointMap_mem_marginalCompatSet hT hR₁ hR₂⟩

/-- Every $Q \in \Delta_P$ preserves the $T$-marginal $Q_T = P_T$. -/
theorem map_fst_of_mem_marginalCompatSet {Q : Measure (α × β × γ)}
    (hQ : Q ∈ marginalCompatSet T R₁ R₂ P) (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) :
    Q.map (fun z ↦ z.1) = P.map T := by
  rw [show Q.map (fun z : α × β × γ ↦ z.1) = (Q.map fun z ↦ (z.1, z.2.1)).map Prod.fst by
      rw [Measure.map_map measurable_fst (by fun_prop)]; rfl,
    hQ.2.1, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hT.prodMk hR₁)]; rfl

private def swap23Equiv : α × β × γ ≃ᵐ α × γ × β :=
  (MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodComm
private lemma map_swap23_mem_marginalCompatSet {Q : Measure (α × β × γ)}
    (hQ : Q ∈ marginalCompatSet T R₁ R₂ P) : Q.map swap23Equiv ∈ marginalCompatSet T R₂ R₁ P := by
  have := hQ.1
  exact ⟨isProbabilityMeasure_map_of_aemeasurable swap23Equiv.measurable.aemeasurable,
    by rw [Measure.map_map (by fun_prop) swap23Equiv.measurable]; exact hQ.2.2,
    by rw [Measure.map_map (by fun_prop) swap23Equiv.measurable]; exact hQ.2.1⟩

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β'] [Fintype γ']

/-- Coordinate conditional mutual information $I_Q(T; R_1 \mid R_2)$ on
$\alpha \times \beta \times \gamma$. -/
def tripleCondMutualInfo (Q : Measure (α × β × γ)) : ℝ :=
  condMutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2) Q
/-- Definitional unfolding of `tripleCondMutualInfo`. -/
lemma tripleCondMutualInfo_def (Q : Measure (α × β × γ)) : tripleCondMutualInfo Q =
    condMutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2) Q := by rfl

/-- On $P_{T, R_1, R_2}$, `tripleCondMutualInfo` evaluates to $I_P(T; R_1 \mid R_2)$. -/
theorem tripleCondMutualInfo_jointMap (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) :
    tripleCondMutualInfo (P.map fun ω ↦ (T ω, R₁ ω, R₂ ω)) = condMutualInfoRVReal T R₁ R₂ P :=
  condMutualInfoRVReal_map measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd) (hT.prodMk (hR₁.prodMk hR₂))

/-- **Unique information** $UI(T; R_1 \setminus R_2) = \inf_{Q \in \Delta_P} I_Q(T; R_1 \mid R_2)$
(Equation (2.3)). -/
def uniqueInfoRV (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) : ℝ :=
  sInf (tripleCondMutualInfo '' marginalCompatSet T R₁ R₂ P)
/-- Definitional unfolding of `uniqueInfoRV`. -/
lemma uniqueInfoRV_def (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    uniqueInfoRV T R₁ R₂ P = sInf (tripleCondMutualInfo '' marginalCompatSet T R₁ R₂ P) := by rfl

/-- Greatest-lower-bound principle for `uniqueInfoRV`. -/
theorem le_uniqueInfoRV [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) {c : ℝ}
    (hc : ∀ Q ∈ marginalCompatSet T R₁ R₂ P, c ≤ tripleCondMutualInfo Q) :
    c ≤ uniqueInfoRV T R₁ R₂ P :=
  le_csInf ⟨_, ⟨_, jointMap_mem_marginalCompatSet hT hR₁ hR₂, rfl⟩⟩ <|
    by rintro _ ⟨Q, hQ, rfl⟩; exact hc Q hQ

/-- **Shared information** $SI(T; R_1, R_2) = I_P(T; R_1) - UI(T; R_1 \setminus R_2)$. -/
def sharedInfoRV (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) : ℝ :=
  mutualInfoRVReal T R₁ P - uniqueInfoRV T R₁ R₂ P
/-- Definitional unfolding of `sharedInfoRV`. -/
lemma sharedInfoRV_def (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    sharedInfoRV T R₁ R₂ P = mutualInfoRVReal T R₁ P - uniqueInfoRV T R₁ R₂ P := by rfl

/-- **Synergistic information** $CI(T; R_1, R_2) = I_P(T; R_1 \mid R_2) - UI(T; R_1 \setminus R_2)$
(Equations (2.1)–(2.2)). -/
def synergisticInfoRV (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal T R₁ R₂ P - uniqueInfoRV T R₁ R₂ P
/-- Definitional unfolding of `synergisticInfoRV`. -/
lemma synergisticInfoRV_def (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    synergisticInfoRV T R₁ R₂ P = condMutualInfoRVReal T R₁ R₂ P - uniqueInfoRV T R₁ R₂ P := by rfl

/-- **Marginal decomposition** (Eq. (2.2)): $I_P(T; R_1) = UI(T; R_1 \setminus R_2) + SI$. -/
theorem mutualInfoRVReal_eq_uniqueInfoRV_add_sharedInfoRV_left (T : Ω → α) (R₁ : Ω → β)
    (R₂ : Ω → γ) (P : Measure Ω) :
    mutualInfoRVReal T R₁ P = uniqueInfoRV T R₁ R₂ P + sharedInfoRV T R₁ R₂ P := by
  rw [sharedInfoRV_def]; ring

/-- **Conditional decomposition**: $I_P(T; R_1 \mid R_2) = UI(T; R_1 \setminus R_2) + CI$. -/
theorem condMutualInfoRVReal_eq_uniqueInfoRV_add_synergisticInfoRV (T : Ω → α) (R₁ : Ω → β)
    (R₂ : Ω → γ) (P : Measure Ω) :
    condMutualInfoRVReal T R₁ R₂ P = uniqueInfoRV T R₁ R₂ P + synergisticInfoRV T R₁ R₂ P := by
  rw [synergisticInfoRV_def]; ring

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
  [MeasurableSingletonClass α'] [MeasurableSingletonClass β'] [MeasurableSingletonClass γ']

/-- `tripleCondMutualInfo Q` is non-negative for any probability measure $Q$. -/
theorem tripleCondMutualInfo_nonneg (Q : Measure (α × β × γ)) [IsProbabilityMeasure Q] :
    0 ≤ tripleCondMutualInfo Q :=
  condMutualInfoRVReal_nonneg measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable

private lemma tripleCondMutualInfo_bddBelow (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    BddBelow (tripleCondMutualInfo '' marginalCompatSet T R₁ R₂ P) :=
  ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; have := hQ.1; exact tripleCondMutualInfo_nonneg Q⟩

/-- Unique information $UI(T; R_1 \setminus R_2)$ is non-negative. -/
theorem uniqueInfoRV_nonneg (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    0 ≤ uniqueInfoRV T R₁ R₂ P :=
  Real.sInf_nonneg <| by rintro _ ⟨Q, hQ, rfl⟩; have := hQ.1; exact tripleCondMutualInfo_nonneg Q

/-- Any $Q \in \Delta_P$ upper-bounds $UI(T; R_1 \setminus R_2) \le I_Q(T; R_1 \mid R_2)$. -/
theorem uniqueInfoRV_le_tripleCondMutualInfo {Q : Measure (α × β × γ)}
    (hQ : Q ∈ marginalCompatSet T R₁ R₂ P) : uniqueInfoRV T R₁ R₂ P ≤ tripleCondMutualInfo Q :=
  csInf_le (tripleCondMutualInfo_bddBelow T R₁ R₂ P) ⟨Q, hQ, rfl⟩

/-- Unique information is bounded above by $I_P(T; R_1 \mid R_2)$. -/
theorem uniqueInfoRV_le_condMutualInfoRVReal [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    uniqueInfoRV T R₁ R₂ P ≤ condMutualInfoRVReal T R₁ R₂ P := by
  rw [← tripleCondMutualInfo_jointMap hT hR₁ hR₂]
  exact uniqueInfoRV_le_tripleCondMutualInfo (jointMap_mem_marginalCompatSet hT hR₁ hR₂)

/-- Synergistic information $CI(T; R_1, R_2)$ is non-negative. -/
theorem synergisticInfoRV_nonneg [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) : 0 ≤ synergisticInfoRV T R₁ R₂ P := by
  rw [synergisticInfoRV_def, sub_nonneg]; exact uniqueInfoRV_le_condMutualInfoRVReal hT hR₁ hR₂

/-! ### Minimum Attainment on the Marginal-Compatible Simplex $\Delta_P$ -/

private def vecToMeasure (q : α × β × γ → ℝ) : Measure (α × β × γ) :=
  ∑ z : α × β × γ, ENNReal.ofReal (q z) • Measure.dirac z
private def tripleCondMutualInfoVec (q : α × β × γ → ℝ) : ℝ :=
  (∑ p : α × γ, Real.negMulLog (∑ r₁ : β, q (p.1, r₁, p.2))) +
  (∑ p : β × γ, Real.negMulLog (∑ t : α, q (t, p.1, p.2))) -
  (∑ z : α × β × γ, Real.negMulLog (q z)) -
  (∑ r₂ : γ, Real.negMulLog (∑ t : α, ∑ r₁ : β, q (t, r₁, r₂)))
omit [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ] in
private lemma continuous_tripleCondMutualInfoVec :
    Continuous (tripleCondMutualInfoVec (α := α) (β := β) (γ := γ)) :=
  (((continuous_finsetSum _ fun p _ ↦ Real.continuous_negMulLog.comp <|
      continuous_finsetSum _ fun r₁ _ ↦ continuous_apply (p.1, r₁, p.2)).add
    (continuous_finsetSum _ fun p _ ↦ Real.continuous_negMulLog.comp <|
      continuous_finsetSum _ fun t _ ↦ continuous_apply (t, p.1, p.2))).sub
    (continuous_finsetSum _ fun z _ ↦ Real.continuous_negMulLog.comp (continuous_apply z))).sub
    (continuous_finsetSum _ fun r₂ _ ↦ Real.continuous_negMulLog.comp <|
      continuous_finsetSum _ fun t _ ↦ continuous_finsetSum _ fun r₁ _ ↦
        continuous_apply (t, r₁, r₂))
private lemma vecToMeasure_apply_singleton (q : α × β × γ → ℝ) (z : α × β × γ) :
    vecToMeasure q {z} = ENNReal.ofReal (q z) := sum_smul_dirac_apply_singleton _ z
private lemma vecToMeasure_real_singleton {q : α × β × γ → ℝ} (hq : ∀ z, 0 ≤ q z)
    (z : α × β × γ) : (vecToMeasure q).real {z} = q z := by
  rw [Measure.real, vecToMeasure_apply_singleton, ENNReal.toReal_ofReal (hq z)]
private lemma vecToMeasure_sum_toReal {ι : Type*} [Fintype ι] {q : α × β × γ → ℝ}
    (hq : ∀ z, 0 ≤ q z) [IsProbabilityMeasure (vecToMeasure q)] (g : ι → α × β × γ) :
    (∑ i : ι, vecToMeasure q {g i}).toReal = ∑ i : ι, q (g i) := by
  rw [ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
  exact Finset.sum_congr rfl fun i _ ↦ vecToMeasure_real_singleton hq _
private lemma tripleCondMutualInfo_vecToMeasure {q : α × β × γ → ℝ} (hq : ∀ z, 0 ≤ q z)
    [IsProbabilityMeasure (vecToMeasure q)] :
    tripleCondMutualInfo (vecToMeasure q) = tripleCondMutualInfoVec q := by
  set Q := vecToMeasure q
  rw [tripleCondMutualInfo_def, tripleCondMutualInfoVec, condMutualInfoRVReal_eq_joint
    (U := fun z : α × β × γ ↦ z.1) (V := fun z ↦ z.2.1) (W := fun z ↦ z.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop)]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
    exact Finset.sum_congr rfl fun ⟨t, r₂⟩ _ ↦ congrArg Real.negMulLog <| by
      rw [Measure.real, map_fst_snd_snd_singleton, vecToMeasure_sum_toReal hq]
  · rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
    exact Finset.sum_congr rfl fun ⟨r₁, r₂⟩ _ ↦ congrArg Real.negMulLog <| by
      rw [Measure.real, show (fun z : α × β × γ ↦ (z.2.1, z.2.2)) = Prod.snd from rfl,
        map_snd_singleton, vecToMeasure_sum_toReal hq]
  · rw [shannonEntropyRVReal_def, show Q.map (fun z : α × β × γ ↦ ((z.1, z.2.1), z.2.2)) =
        Q.map MeasurableEquiv.prodAssoc.symm from rfl,
      shannonEntropyReal_map_equiv MeasurableEquiv.prodAssoc.symm Q, shannonEntropyReal_def]
    exact Finset.sum_congr rfl fun z _ ↦ congrArg Real.negMulLog (vecToMeasure_real_singleton hq z)
  · rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun r₂ _ ↦ congrArg Real.negMulLog ?_
    rw [Measure.real, show Q.map (fun z : α × β × γ ↦ z.2.2) =
        (Q.map fun z ↦ (z.1, z.2.2)).map Prod.snd by
          rw [Measure.map_map measurable_snd (by fun_prop)]; rfl,
      map_snd_singleton, ENNReal.toReal_sum fun t _ ↦ measure_ne_top _ _]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [map_fst_snd_snd_singleton, vecToMeasure_sum_toReal hq]

/-- **Minimum attainment for unique information**: on finite alphabets, the infimum defining
$UI(T; R_1 \setminus R_2) = \min_{Q \in \Delta_P} I_Q(T; R_1 \mid R_2)$ (Eq. (2.3)) is attained. -/
theorem exists_mem_marginalCompatSet_tripleCondMutualInfo_eq_uniqueInfoRV [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    ∃ Q ∈ marginalCompatSet T R₁ R₂ P, tripleCondMutualInfo Q = uniqueInfoRV T R₁ R₂ P := by
  set μ₁ := P.map fun ω ↦ (T ω, R₁ ω); set μ₂ := P.map fun ω ↦ (T ω, R₂ ω)
  have hμ₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map_of_aemeasurable (hT.prodMk hR₁)
  have hμ₂ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_map_of_aemeasurable (hT.prodMk hR₂)
  let K : Set (α × β × γ → ℝ) := (⋂ z, {q | 0 ≤ q z}) ∩ {q | ∑ z, q z = 1} ∩
    (⋂ p : α × β, {q | ∑ r₂, q (p.1, p.2, r₂) = μ₁.real {p}}) ∩
    (⋂ p : α × γ, {q | ∑ r₁, q (p.1, r₁, p.2) = μ₂.real {p}})
  have hK_closed : IsClosed K :=
    (((isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)).inter
      (isClosed_eq (continuous_finsetSum _ fun z _ ↦ continuous_apply z) continuous_const)).inter
      (isClosed_iInter fun p : α × β ↦ isClosed_eq
        (continuous_finsetSum _ fun r₂ _ ↦ continuous_apply (p.1, p.2, r₂)) continuous_const)).inter
      (isClosed_iInter fun p : α × γ ↦ isClosed_eq
        (continuous_finsetSum _ fun r₁ _ ↦ continuous_apply (p.1, r₁, p.2)) continuous_const)
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hK_closed
      fun q ⟨⟨⟨hq0, hq1⟩, _⟩, _⟩ z _ ↦
        ⟨mem_iInter.1 hq0 z, (Finset.single_le_sum (fun w _ ↦ mem_iInter.1 hq0 w)
          (Finset.mem_univ z)).trans_eq hq1⟩
  have h_to_mem : ∀ q ∈ K, vecToMeasure q ∈ marginalCompatSet T R₁ R₂ P := by
    rintro q ⟨⟨⟨hq0, hq1⟩, hqm1⟩, hqm2⟩
    have h0 : ∀ z, 0 ≤ q z := mem_iInter.1 hq0
    have hprob : IsProbabilityMeasure (vecToMeasure q) := ⟨by
      rw [← Finset.coe_univ, ← sum_measure_singleton]; simp_rw [vecToMeasure_apply_singleton]
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ h0 z, hq1, ENNReal.ofReal_one]⟩
    refine ⟨hprob, measure_ext_of_singleton fun ⟨t, r₁⟩ ↦ ?_,
      measure_ext_of_singleton fun ⟨t, r₂⟩ ↦ ?_⟩
    · rw [map_fst_snd_fst_singleton]; simp_rw [vecToMeasure_apply_singleton]
      rw [← ENNReal.ofReal_sum_of_nonneg fun r₂ _ ↦ h0 _, mem_iInter.1 hqm1 (t, r₁), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ₁ _)]
    · rw [map_fst_snd_snd_singleton]; simp_rw [vecToMeasure_apply_singleton]
      rw [← ENNReal.ofReal_sum_of_nonneg fun r₁ _ ↦ h0 _, mem_iInter.1 hqm2 (t, r₂), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
  have h_from_mem : ∀ Q ∈ marginalCompatSet T R₁ R₂ P,
      (fun z ↦ Q.real {z}) ∈ K ∧ vecToMeasure (fun z ↦ Q.real {z}) = Q := by
    intro Q hQ; have := hQ.1
    refine ⟨⟨⟨⟨mem_iInter.2 fun _ ↦ measureReal_nonneg, ?_⟩, mem_iInter.2 fun ⟨t, r₁⟩ ↦ ?_⟩,
        mem_iInter.2 fun ⟨t, r₂⟩ ↦ ?_⟩, measure_ext_of_singleton fun z ↦ by
        rw [vecToMeasure_apply_singleton, Measure.real, ENNReal.ofReal_toReal (measure_ne_top Q _)]⟩
    · change ∑ z, (Q {z}).toReal = 1
      rw [← ENNReal.toReal_sum fun z _ ↦ measure_ne_top Q _, sum_measure_singleton,
        Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    · change ∑ r₂, (Q {(t, r₁, r₂)}).toReal = (μ₁ {(t, r₁)}).toReal
      rw [← ENNReal.toReal_sum fun r₂ _ ↦ measure_ne_top Q _, ← map_fst_snd_fst_singleton, hQ.2.1]
    · change ∑ r₁, (Q {(t, r₁, r₂)}).toReal = (μ₂ {(t, r₂)}).toReal
      rw [← ENNReal.toReal_sum fun r₁ _ ↦ measure_ne_top Q _, ← map_fst_snd_snd_singleton, hQ.2.2]
  have hK_ne : K.Nonempty := ⟨_, (h_from_mem _ (jointMap_mem_marginalCompatSet hT hR₁ hR₂)).1⟩
  obtain ⟨qStar, hqStar, hqStar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne continuous_tripleCondMutualInfoVec.continuousOn
  have hQStar := h_to_mem qStar hqStar; have := hQStar.1
  refine ⟨vecToMeasure qStar, hQStar, le_antisymm (le_uniqueInfoRV hT hR₁ hR₂ fun Q hQ ↦ ?_)
    (uniqueInfoRV_le_tripleCondMutualInfo hQStar)⟩
  obtain ⟨hqQ, hvecQ⟩ := h_from_mem Q hQ; have := (h_to_mem _ hqQ).1
  rw [← hvecQ, tripleCondMutualInfo_vecToMeasure (mem_iInter.1 hqStar.1.1.1),
    tripleCondMutualInfo_vecToMeasure (mem_iInter.1 hqQ.1.1.1)]
  exact hqStar_min hqQ

/-! ### Conditionally Independent Glued Measure $Q^* \in \Delta_P$ and Non-Negativity of $SI$ -/

/-- The **conditionally independent glued distribution** $Q^* \in \Delta_P$ with singleton mass
$P_{T, R_1}(t, r_1) P_{T, R_2}(t, r_2) / P_T(t)$ whenever $P_T(t) > 0$. -/
def condIndepGluedMeasure (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ) (P : Measure Ω) :
    Measure (α × β × γ) :=
  ∑ z : α × β × γ, (if (P.map T) {z.1} = 0 then 0
     else ((P.map fun ω ↦ (T ω, R₁ ω)) {(z.1, z.2.1)} *
       (P.map fun ω ↦ (T ω, R₂ ω)) {(z.1, z.2.2)}) / (P.map T) {z.1}) • Measure.dirac z
/-- Point mass of `condIndepGluedMeasure` at a triple $(t, r_1, r_2)$. -/
theorem condIndepGluedMeasure_apply_singleton (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ)
    (P : Measure Ω) (t : α) (r₁ : β) (r₂ : γ) : condIndepGluedMeasure T R₁ R₂ P {(t, r₁, r₂)} =
      if (P.map T) {t} = 0 then 0
      else ((P.map fun ω ↦ (T ω, R₁ ω)) {(t, r₁)} *
        (P.map fun ω ↦ (T ω, R₂ ω)) {(t, r₂)}) / (P.map T) {t} :=
  sum_smul_dirac_apply_singleton _ (t, r₁, r₂)

omit [Fintype α] in
private lemma sum_map_pair_singleton (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (t : α) :
    ∑ r₁ : β, (P.map fun ω ↦ (T ω, R₁ ω)) {(t, r₁)} = (P.map T) {t} := by
  rw [← map_fst_singleton,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hT.prodMk hR₁)]; rfl

/-- The conditionally independent glued measure $Q^*$ belongs to $\Delta_P$. -/
theorem condIndepGluedMeasure_mem_marginalCompatSet [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    condIndepGluedMeasure T R₁ R₂ P ∈ marginalCompatSet T R₁ R₂ P := by
  set Q := condIndepGluedMeasure T R₁ R₂ P; set μT := P.map T
  set μ₁ := P.map fun ω ↦ (T ω, R₁ ω); set μ₂ := P.map fun ω ↦ (T ω, R₂ ω)
  have hμ₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map_of_aemeasurable (hT.prodMk hR₁)
  have hμT : IsProbabilityMeasure μT := isProbabilityMeasure_map_of_aemeasurable hT
  have hmap₁ : Q.map (fun z ↦ (z.1, z.2.1)) = μ₁ := measure_ext_of_singleton fun ⟨t, r₁⟩ ↦ by
    rw [map_fst_snd_fst_singleton]; simp_rw [Q, condIndepGluedMeasure_apply_singleton]
    by_cases ht : (P.map T) {t} = 0
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero_iff.1 ((sum_map_pair_singleton hT hR₁ t).trans ht) r₁
        (Finset.mem_univ r₁)).symm
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim, div_eq_mul_inv,
        ← Finset.sum_mul, ← Finset.mul_sum]
      rw [sum_map_pair_singleton hT hR₂ t, mul_assoc,
        ENNReal.mul_inv_cancel ht (measure_ne_top μT _), mul_one]
  have hmap₂ : Q.map (fun z ↦ (z.1, z.2.2)) = μ₂ := measure_ext_of_singleton fun ⟨t, r₂⟩ ↦ by
    rw [map_fst_snd_snd_singleton]; simp_rw [Q, condIndepGluedMeasure_apply_singleton]
    by_cases ht : (P.map T) {t} = 0
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero_iff.1 ((sum_map_pair_singleton hT hR₂ t).trans ht) r₂
        (Finset.mem_univ r₂)).symm
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim, div_eq_mul_inv, ← Finset.sum_mul]
      rw [sum_map_pair_singleton hT hR₁ t, mul_right_comm,
        ENNReal.mul_inv_cancel ht (measure_ne_top μT _), one_mul]
  exact ⟨⟨by rw [← Set.preimage_univ (f := fun z : α × β × γ ↦ (z.1, z.2.1)),
    ← Measure.map_apply (by fun_prop) MeasurableSet.univ, hmap₁, measure_univ]⟩, hmap₁, hmap₂⟩

/-- Under $Q^* = \mathrm{condIndepGluedMeasure}\ T\ R_1\ R_2\ P$, $I_{Q^*}(R_1; R_2 \mid T) = 0$. -/
theorem condMutualInfoRVReal_condIndepGluedMeasure [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    condMutualInfoRVReal (fun z : α × β × γ ↦ z.2.1) (fun z ↦ z.2.2) (fun z ↦ z.1)
      (condIndepGluedMeasure T R₁ R₂ P) = 0 := by
  set Q := condIndepGluedMeasure T R₁ R₂ P
  have hQ := condIndepGluedMeasure_mem_marginalCompatSet hT hR₁ hR₂; have := hQ.1
  rw [condMutualInfoRVReal_eq_zero_iff (by fun_prop) (by fun_prop) (by fun_prop)]
  intro r₁ r₂ t
  rw [show (fun z : α × β × γ ↦ z.2.1) ⁻¹' {r₁} ∩ ((fun z ↦ z.2.2) ⁻¹' {r₂} ∩
        (fun z ↦ z.1) ⁻¹' {t}) = {(t, r₁, r₂)} by ext ⟨a, b, c⟩; simp [Prod.ext_iff]; tauto,
    show (fun z : α × β × γ ↦ z.2.1) ⁻¹' {r₁} ∩ (fun z ↦ z.1) ⁻¹' {t} =
      (fun z ↦ (z.1, z.2.1)) ⁻¹' {(t, r₁)} by ext ⟨a, b, c⟩; simp [Prod.ext_iff, and_comm],
    show (fun z : α × β × γ ↦ z.2.2) ⁻¹' {r₂} ∩ (fun z ↦ z.1) ⁻¹' {t} =
      (fun z ↦ (z.1, z.2.2)) ⁻¹' {(t, r₂)} by ext ⟨a, b, c⟩; simp [Prod.ext_iff, and_comm],
    measureReal_preimage_singleton Q (by fun_prop), measureReal_preimage_singleton Q (by fun_prop),
    measureReal_preimage_singleton Q (by fun_prop), map_fst_of_mem_marginalCompatSet hQ hT hR₁,
    hQ.2.1, hQ.2.2, Measure.real, condIndepGluedMeasure_apply_singleton]
  have hμT : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map_of_aemeasurable hT
  by_cases ht : (P.map T) {t} = 0
  · simp [Measure.real, ht, Finset.sum_eq_zero_iff.1 ((sum_map_pair_singleton hT hR₁ t).trans ht)
      r₁ (Finset.mem_univ r₁)]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim, ENNReal.toReal_div, ENNReal.toReal_mul,
      Measure.real, Measure.real, Measure.real,
      div_mul_cancel₀ _ ((ENNReal.toReal_pos ht (measure_ne_top _ _)).ne')]

/-- At $Q^* \in \Delta_P$, $I_{Q^*}(T; R_1 \mid R_2) \le I_P(T; R_1)$. -/
theorem tripleCondMutualInfo_condIndepGluedMeasure_le [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    tripleCondMutualInfo (condIndepGluedMeasure T R₁ R₂ P) ≤ mutualInfoRVReal T R₁ P := by
  set Q := condIndepGluedMeasure T R₁ R₂ P
  have hQ := condIndepGluedMeasure_mem_marginalCompatSet hT hR₁ hR₂; have := hQ.1
  have hMI : mutualInfoRVReal (fun z : α × β × γ ↦ z.2.1) (fun z ↦ z.1) Q =
      mutualInfoRVReal T R₁ P := by
    rw [mutualInfoRVReal_comm (by fun_prop) (by fun_prop), mutualInfoRVReal_def,
      mutualInfoRVReal_def, mutualInfoRV_def, mutualInfoRV_def, hQ.2.1]
  linarith [mutualInfoRVReal_prod_left (T := fun z : α × β × γ ↦ z.2.1) (R₁ := fun z ↦ z.1)
      (R₂ := fun z ↦ z.2.2) (P := Q) (by fun_prop) (by fun_prop) (by fun_prop),
    mutualInfoRVReal_prod_right (T := fun z : α × β × γ ↦ z.2.1) (R₁ := fun z ↦ z.1)
      (R₂ := fun z ↦ z.2.2) (P := Q) (by fun_prop) (by fun_prop) (by fun_prop),
    condMutualInfoRVReal_comm (U := fun z : α × β × γ ↦ z.2.1) (V := fun z ↦ z.1)
      (W := fun z ↦ z.2.2) (P := Q) (by fun_prop) (by fun_prop) (by fun_prop),
    condMutualInfoRVReal_condIndepGluedMeasure hT hR₁ hR₂,
    mutualInfoRVReal_nonneg (fun z : α × β × γ ↦ z.2.1) (fun z ↦ z.2.2) Q,
    tripleCondMutualInfo_def Q]

/-- Unique information satisfies $UI(T; R_1 \setminus R_2) \le I_P(T; R_1)$. -/
theorem uniqueInfoRV_le_mutualInfoRVReal [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    uniqueInfoRV T R₁ R₂ P ≤ mutualInfoRVReal T R₁ P :=
  (uniqueInfoRV_le_tripleCondMutualInfo
    (condIndepGluedMeasure_mem_marginalCompatSet hT hR₁ hR₂)).trans
    (tripleCondMutualInfo_condIndepGluedMeasure_le hT hR₁ hR₂)

/-- Shared information $SI(T; R_1, R_2)$ is non-negative. -/
theorem sharedInfoRV_nonneg [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) : 0 ≤ sharedInfoRV T R₁ R₂ P := by
  rw [sharedInfoRV_def, sub_nonneg]; exact uniqueInfoRV_le_mutualInfoRVReal hT hR₁ hR₂

/-- Shared information satisfies $SI(T; R_1, R_2) \le I_P(T; R_1)$. -/
theorem sharedInfoRV_le_mutualInfoRVReal_left (T : Ω → α) (R₁ : Ω → β) (R₂ : Ω → γ)
    (P : Measure Ω) : sharedInfoRV T R₁ R₂ P ≤ mutualInfoRVReal T R₁ P := by
  rw [sharedInfoRV_def]; linarith [uniqueInfoRV_nonneg T R₁ R₂ P]

/-! ### Symmetry of $SI$ and $CI$ and the Bivariate Decomposition Equations (2.1)–(2.2) -/

/-- For $Q \in \Delta_P$, $I_P(T; R_1) - I_Q(T; R_1 \mid R_2) =
I_P(T; R_2) - I_{\mathrm{swap}_{23\#} Q}(T; R_2 \mid R_1)$. -/
theorem sub_tripleCondMutualInfo_eq_swap {Q : Measure (α × β × γ)}
    (hQ : Q ∈ marginalCompatSet T R₁ R₂ P) :
    mutualInfoRVReal T R₁ P - tripleCondMutualInfo Q = mutualInfoRVReal T R₂ P -
        tripleCondMutualInfo (Q.map fun z : α × β × γ ↦ (z.1, z.2.2, z.2.1)) := by
  have := hQ.1
  have hMI1 : mutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.1) Q =
      mutualInfoRVReal T R₁ P := by
    rw [mutualInfoRVReal_def, mutualInfoRVReal_def, mutualInfoRV_def, mutualInfoRV_def, hQ.2.1]
  have hMI2 : mutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.2) Q =
      mutualInfoRVReal T R₂ P := by
    rw [mutualInfoRVReal_def, mutualInfoRVReal_def, mutualInfoRV_def, mutualInfoRV_def, hQ.2.2]
  have hswap : tripleCondMutualInfo (Q.map fun z : α × β × γ ↦ (z.1, z.2.2, z.2.1)) =
      condMutualInfoRVReal (fun z : α × β × γ ↦ z.1) (fun z ↦ z.2.2) (fun z ↦ z.2.1) Q :=
    condMutualInfoRVReal_map measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd) (by fun_prop)
  linarith [mutualInfoRVReal_prod_right (T := fun z : α × β × γ ↦ z.1) (R₁ := fun z ↦ z.2.1)
      (R₂ := fun z ↦ z.2.2) (P := Q) (by fun_prop) (by fun_prop) (by fun_prop),
    mutualInfoRVReal_prod_left (T := fun z : α × β × γ ↦ z.1) (R₁ := fun z ↦ z.2.1)
      (R₂ := fun z ↦ z.2.2) (P := Q) (by fun_prop) (by fun_prop) (by fun_prop),
    tripleCondMutualInfo_def Q]

private lemma sharedInfoRV_le_comm [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    sharedInfoRV T R₁ R₂ P ≤ sharedInfoRV T R₂ R₁ P := by
  rw [sharedInfoRV_def, sharedInfoRV_def]
  suffices mutualInfoRVReal T R₁ P - mutualInfoRVReal T R₂ P + uniqueInfoRV T R₂ R₁ P ≤
      uniqueInfoRV T R₁ R₂ P by linarith
  refine le_uniqueInfoRV hT hR₁ hR₂ fun Q hQ ↦ ?_
  have heq : mutualInfoRVReal T R₁ P - tripleCondMutualInfo Q =
      mutualInfoRVReal T R₂ P - tripleCondMutualInfo (Q.map swap23Equiv) :=
    sub_tripleCondMutualInfo_eq_swap hQ
  linarith [uniqueInfoRV_le_tripleCondMutualInfo (map_swap23_mem_marginalCompatSet hQ)]

/-- **Symmetry of shared information**: $SI(T; R_1, R_2) = SI(T; R_2, R_1)$. -/
theorem sharedInfoRV_comm [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    sharedInfoRV T R₁ R₂ P = sharedInfoRV T R₂ R₁ P :=
  le_antisymm (sharedInfoRV_le_comm hT hR₁ hR₂) (sharedInfoRV_le_comm hT hR₂ hR₁)

/-- Right-hand identity: $SI(T; R_1, R_2) = I_P(T; R_2) - UI(T; R_2 \setminus R_1)$ (Eq. (2.2)). -/
theorem sharedInfoRV_eq_sub_right [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    sharedInfoRV T R₁ R₂ P = mutualInfoRVReal T R₂ P - uniqueInfoRV T R₂ R₁ P := by
  rw [sharedInfoRV_comm hT hR₁ hR₂, sharedInfoRV_def]

/-- Shared information satisfies $SI(T; R_1, R_2) \le I_P(T; R_2)$. -/
theorem sharedInfoRV_le_mutualInfoRVReal_right [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    sharedInfoRV T R₁ R₂ P ≤ mutualInfoRVReal T R₂ P := by
  rw [sharedInfoRV_comm hT hR₁ hR₂]; exact sharedInfoRV_le_mutualInfoRVReal_left T R₂ R₁ P

/-- **Symmetry of synergistic information**: $CI(T; R_1, R_2) = CI(T; R_2, R_1)$. -/
theorem synergisticInfoRV_comm [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    synergisticInfoRV T R₁ R₂ P = synergisticInfoRV T R₂ R₁ P := by
  linarith [synergisticInfoRV_def T R₁ R₂ P, synergisticInfoRV_def T R₂ R₁ P,
    sharedInfoRV_def T R₁ R₂ P, sharedInfoRV_eq_sub_right hT hR₁ hR₂,
    mutualInfoRVReal_prod_right hT hR₁ hR₂, mutualInfoRVReal_prod_left hT hR₁ hR₂]

/-- **Marginal decomposition** (Eq. (2.2)): $I_P(T; R_2) = UI(T; R_2 \setminus R_1) + SI$. -/
theorem mutualInfoRVReal_eq_uniqueInfoRV_add_sharedInfoRV_right [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    mutualInfoRVReal T R₂ P = uniqueInfoRV T R₂ R₁ P + sharedInfoRV T R₁ R₂ P := by
  rw [sharedInfoRV_eq_sub_right hT hR₁ hR₂]; ring

/-- **Bivariate decomposition of joint mutual information** (Equation (2.1)). -/
theorem mutualInfoRVReal_prod_eq_bivariate_decomposition [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    mutualInfoRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) P = uniqueInfoRV T R₁ R₂ P + uniqueInfoRV T R₂ R₁ P +
      sharedInfoRV T R₁ R₂ P + synergisticInfoRV T R₁ R₂ P := by
  linarith [mutualInfoRVReal_prod_right hT hR₁ hR₂,
    mutualInfoRVReal_eq_uniqueInfoRV_add_sharedInfoRV_right hT hR₁ hR₂,
    condMutualInfoRVReal_eq_uniqueInfoRV_add_synergisticInfoRV T R₁ R₂ P]

/-! ### Vanishing and Exact Evaluation under Independence / Conditional Independence -/

/-- If $I_P(T; R_1 \mid R_2) = 0$, then $UI(T; R_1 \setminus R_2) = 0$. -/
theorem uniqueInfoRV_eq_zero_of_condMutualInfoRVReal_eq_zero [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P)
    (h0 : condMutualInfoRVReal T R₁ R₂ P = 0) : uniqueInfoRV T R₁ R₂ P = 0 :=
  le_antisymm ((uniqueInfoRV_le_condMutualInfoRVReal hT hR₁ hR₂).trans_eq h0)
    (uniqueInfoRV_nonneg T R₁ R₂ P)

/-- If $T \perp_P R_1$, then $UI(T; R_1 \setminus R_2) = 0$. -/
theorem uniqueInfoRV_eq_zero_of_indepFun [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) (hind : T ⟂ᵢ[P] R₁) :
    uniqueInfoRV T R₁ R₂ P = 0 :=
  le_antisymm ((uniqueInfoRV_le_mutualInfoRVReal hT hR₁ hR₂).trans_eq
    ((mutualInfoRVReal_eq_zero_iff_indepFun hT hR₁).2 hind)) (uniqueInfoRV_nonneg T R₁ R₂ P)

/-- If $T \perp_P R_1$, then $SI(T; R_1, R_2) = 0$. -/
theorem sharedInfoRV_eq_zero_of_indepFun_left [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) (hind : T ⟂ᵢ[P] R₁) :
    sharedInfoRV T R₁ R₂ P = 0 :=
  le_antisymm ((sharedInfoRV_le_mutualInfoRVReal_left T R₁ R₂ P).trans_eq
    ((mutualInfoRVReal_eq_zero_iff_indepFun hT hR₁).2 hind)) (sharedInfoRV_nonneg hT hR₁ hR₂)

/-- If $T \perp_P R_2$, then $SI(T; R_1, R_2) = 0$. -/
theorem sharedInfoRV_eq_zero_of_indepFun_right [IsProbabilityMeasure P] (hT : AEMeasurable T P)
    (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) (hind : T ⟂ᵢ[P] R₂) :
    sharedInfoRV T R₁ R₂ P = 0 := by
  rw [sharedInfoRV_comm hT hR₁ hR₂]; exact sharedInfoRV_eq_zero_of_indepFun_left hT hR₂ hR₁ hind

/-- **Bertschinger Lemma 13 (left)**: $I_P(T; R_1 \mid R_2) = 0 \implies SI = I_P(T; R_1)$. -/
theorem sharedInfoRV_eq_mutualInfoRVReal_left_of_condMutualInfoRVReal_eq_zero
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) (h0 : condMutualInfoRVReal T R₁ R₂ P = 0) :
    sharedInfoRV T R₁ R₂ P = mutualInfoRVReal T R₁ P := by
  rw [sharedInfoRV_def,
    uniqueInfoRV_eq_zero_of_condMutualInfoRVReal_eq_zero hT hR₁ hR₂ h0, sub_zero]

/-- **Bertschinger Lemma 13 (right)**: $I_P(T; R_2 \mid R_1) = 0 \implies SI = I_P(T; R_2)$. -/
theorem sharedInfoRV_eq_mutualInfoRVReal_right_of_condMutualInfoRVReal_eq_zero
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) (h0 : condMutualInfoRVReal T R₂ R₁ P = 0) :
    sharedInfoRV T R₁ R₂ P = mutualInfoRVReal T R₂ P := by
  rw [sharedInfoRV_comm hT hR₁ hR₂]
  exact sharedInfoRV_eq_mutualInfoRVReal_left_of_condMutualInfoRVReal_eq_zero hT hR₂ hR₁ h0

/-! ### Monotonicity of $UI$ and $SI$ along Measurable Coarse-Grainings (Bertschinger Lemma 16) -/

private def markovLiftMeasure (T : Ω → α) (R₂' : Ω → γ') (g : γ' → γ) (P : Measure Ω)
    (Q₁ : Measure (α × β × γ)) : Measure (α × β × γ') :=
  ∑ z : α × β × γ', (if (P.map fun ω ↦ (T ω, g (R₂' ω))) {(z.1, g z.2.2)} = 0 then 0
     else (Q₁ {(z.1, z.2.1, g z.2.2)} * (P.map fun ω ↦ (T ω, R₂' ω)) {(z.1, z.2.2)}) /
       (P.map fun ω ↦ (T ω, g (R₂' ω))) {(z.1, g z.2.2)}) • Measure.dirac z
omit [Fintype γ] [MeasurableSingletonClass γ] in
private lemma markovLiftMeasure_apply_singleton (T : Ω → α) (R₂' : Ω → γ') (g : γ' → γ)
    (P : Measure Ω) (Q₁ : Measure (α × β × γ)) (t : α) (r₁ : β) (r₂' : γ') :
    markovLiftMeasure T R₂' g P Q₁ {(t, r₁, r₂')} =
      if (P.map fun ω ↦ (T ω, g (R₂' ω))) {(t, g r₂')} = 0 then 0
      else (Q₁ {(t, r₁, g r₂')} * (P.map fun ω ↦ (T ω, R₂' ω)) {(t, r₂')}) /
        (P.map fun ω ↦ (T ω, g (R₂' ω))) {(t, g r₂')} :=
  sum_smul_dirac_apply_singleton _ (t, r₁, r₂')

omit [Fintype γ] in
private lemma markovLiftMeasure_properties [Finite γ] {R₂' : Ω → γ'} [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₂' : AEMeasurable R₂' P) {g : γ' → γ} (hg : Measurable g)
    {Q₁ : Measure (α × β × γ)} (hQ₁ : Q₁ ∈ marginalCompatSet T R₁ (g ∘ R₂') P) :
    let Q₂ := markovLiftMeasure T R₂' g P Q₁
    Q₂.map (fun z : α × β × γ' ↦ (z.1, z.2.1, g z.2.2)) = Q₁ ∧
      Q₂ ∈ marginalCompatSet T R₁ R₂' P := by
  classical
  intro Q₂; set μ₂' := P.map fun ω ↦ (T ω, R₂' ω); set μ₂ := P.map fun ω ↦ (T ω, g (R₂' ω))
  have hQ₁_prob : IsProbabilityMeasure Q₁ := hQ₁.1
  have hμ₂_prob : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_map_of_aemeasurable (hT.prodMk (hg.comp_aemeasurable hR₂'))
  have hsum_Q₁ : ∀ (t : α) (r₂ : γ), ∑ r₁ : β, Q₁ {(t, r₁, r₂)} = μ₂ {(t, r₂)} := fun t r₂ ↦ by
    rw [← map_fst_snd_snd_singleton, hQ₁.2.2]; rfl
  have hsum_μ₂' : ∀ (t : α) (r₂ : γ),
      ∑ r₂' : γ' with g r₂' = r₂, μ₂' {(t, r₂')} = μ₂ {(t, r₂)} := fun t r₂ ↦ by
    rw [show μ₂ = μ₂'.map (Prod.map id g) by
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hg).aemeasurable
          (hT.prodMk hR₂')]; rfl, map_apply_singleton_eq_sum_filter,
      show (Finset.univ.filter fun p : α × γ' ↦ Prod.map id g p = (t, r₂)) =
        ({t} : Finset α) ×ˢ (Finset.univ.filter fun r₂' : γ' ↦ g r₂' = r₂) by
        ext ⟨a, c⟩; simp; grind, Finset.sum_product, Finset.sum_singleton]
  have hmap_Q₁ : Q₂.map (fun z : α × β × γ' ↦ (z.1, z.2.1, g z.2.2)) = Q₁ :=
    measure_ext_of_singleton fun ⟨t, r₁, r₂⟩ ↦ by
      rw [map_apply_singleton_eq_sum_filter,
        show (Finset.univ.filter fun z : α × β × γ' ↦ (z.1, z.2.1, g z.2.2) = (t, r₁, r₂)) =
          ({t} : Finset α) ×ˢ (({r₁} : Finset β) ×ˢ
            (Finset.univ.filter fun r₂' : γ' ↦ g r₂' = r₂)) by ext ⟨a, b, c⟩; simp; grind,
        Finset.sum_product, Finset.sum_singleton, Finset.sum_product, Finset.sum_singleton]
      by_cases h0 : (P.map fun ω ↦ (T ω, g (R₂' ω))) {(t, r₂)} = 0
      · rw [Finset.sum_eq_zero fun r₂' hr ↦ by
          rw [Finset.mem_filter] at hr
          rw [markovLiftMeasure_apply_singleton, hr.2, ite_eq_left_iff.mpr fun h ↦ (h h0).elim]]
        exact (Finset.sum_eq_zero_iff.1 ((hsum_Q₁ t r₂).trans h0) r₁ (Finset.mem_univ r₁)).symm
      · rw [Finset.sum_congr rfl
            (g := fun r₂' ↦ Q₁ {(t, r₁, r₂)} * μ₂' {(t, r₂')} * (μ₂ {(t, r₂)})⁻¹)
            fun r₂' hr ↦ by
              rw [Finset.mem_filter] at hr
              rw [markovLiftMeasure_apply_singleton, hr.2,
                ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, div_eq_mul_inv],
          ← Finset.sum_mul, ← Finset.mul_sum, hsum_μ₂' t r₂, mul_assoc,
          ENNReal.mul_inv_cancel h0 (measure_ne_top μ₂ _), mul_one]
  have hmap₁ : Q₂.map (fun z ↦ (z.1, z.2.1)) = P.map (fun ω ↦ (T ω, R₁ ω)) := by
    rw [show (fun z : α × β × γ' ↦ (z.1, z.2.1)) = (fun w : α × β × γ ↦ (w.1, w.2.1)) ∘
          (fun z : α × β × γ' ↦ (z.1, z.2.1, g z.2.2)) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmap_Q₁, hQ₁.2.1]
  have hmap₂ : Q₂.map (fun z ↦ (z.1, z.2.2)) = μ₂' := measure_ext_of_singleton fun ⟨t, r₂'⟩ ↦ by
    rw [map_fst_snd_snd_singleton]; simp_rw [Q₂, markovLiftMeasure_apply_singleton]
    by_cases h0 : (P.map fun ω ↦ (T ω, g (R₂' ω))) {(t, g r₂')} = 0
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero_iff.1 ((hsum_μ₂' t (g r₂')).trans h0) r₂'
        (Finset.mem_filter.2 ⟨Finset.mem_univ r₂', rfl⟩)).symm
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hsum_Q₁ t (g r₂'), mul_right_comm,
        ENNReal.mul_inv_cancel h0 (measure_ne_top μ₂ _), one_mul]
  exact ⟨hmap_Q₁, ⟨by rw [← Set.preimage_univ (f := fun z : α × β × γ' ↦ (z.1, z.2.1, g z.2.2)),
    ← Measure.map_apply (by fun_prop) MeasurableSet.univ, hmap_Q₁, measure_univ]⟩, hmap₁, hmap₂⟩

private lemma tripleCondMutualInfo_markovLiftMeasure_le {R₂' : Ω → γ'} [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₂' : AEMeasurable R₂' P) {g : γ' → γ} (hg : Measurable g)
    {Q₁ : Measure (α × β × γ)} (hQ₁ : Q₁ ∈ marginalCompatSet T R₁ (g ∘ R₂') P) :
    tripleCondMutualInfo (markovLiftMeasure T R₂' g P Q₁) ≤ tripleCondMutualInfo Q₁ := by
  set Q₂ := markovLiftMeasure T R₂' g P Q₁
  obtain ⟨hmap_Q₁, hQ₂⟩ := markovLiftMeasure_properties hT hR₂' hg hQ₁
  have := hQ₂.1; have := hQ₁.1
  let U : α × β × γ' → α := fun z ↦ z.1; let V : α × β × γ' → β := fun z ↦ z.2.1
  let W' : α × β × γ' → γ' := fun z ↦ z.2.2; let W : α × β × γ' → γ := g ∘ W'
  have hU : AEMeasurable U Q₂ := (by fun_prop); have hV : AEMeasurable V Q₂ := (by fun_prop)
  have hW' : AEMeasurable W' Q₂ := (by fun_prop); have hW : AEMeasurable W Q₂ := (by fun_prop)
  have hQ₁_eq : tripleCondMutualInfo Q₁ = condMutualInfoRVReal U V W Q₂ := by
    rw [← hmap_Q₁, tripleCondMutualInfo_def]
    exact condMutualInfoRVReal_map measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd) (by fun_prop)
  have h1 := condEntropyRVReal_le_comp_right hV hW' hg
  have h3 : condEntropyRVReal V (fun z ↦ (W' z, (U z, W z))) Q₂ ≤
      condEntropyRVReal V (fun z ↦ (U z, W' z)) Q₂ := by
    simpa [Function.comp_def] using condEntropyRVReal_le_comp_right hV (hW'.prodMk (hU.prodMk hW))
      (h := fun p : γ' × (α × γ) ↦ (p.2.1, p.1)) (by fun_prop)
  have h2 : condMutualInfoRVReal V W' (fun z ↦ (U z, W z)) Q₂ = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff hV hW' (hU.prodMk hW)]
    intro r₁ r₂' ⟨t, r₂⟩
    by_cases hgr : g r₂' = r₂
    · subst hgr
      have hUW : Q₂.map (fun z : α × β × γ' ↦ (U z, W z)) = P.map fun ω ↦ (T ω, g (R₂' ω)) := by
        rw [show Q₂.map (fun z : α × β × γ' ↦ (U z, W z)) =
            (Q₂.map fun z ↦ (z.1, z.2.1, g z.2.2)).map (fun w ↦ (w.1, w.2.2)) by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl, hmap_Q₁, hQ₁.2.2]; rfl
      rw [show V ⁻¹' {r₁} ∩ (W' ⁻¹' {r₂'} ∩ (fun z ↦ (U z, W z)) ⁻¹' {(t, g r₂')}) =
            {(t, r₁, r₂')} by ext ⟨a, b, c⟩; simp [U, V, W', W]; tauto,
        show V ⁻¹' {r₁} ∩ (fun z ↦ (U z, W z)) ⁻¹' {(t, g r₂')} =
            (fun z ↦ (z.1, z.2.1, g z.2.2)) ⁻¹' {(t, r₁, g r₂')} by
          ext ⟨a, b, c⟩; simp [U, V, W, W']; tauto,
        show W' ⁻¹' {r₂'} ∩ (fun z ↦ (U z, W z)) ⁻¹' {(t, g r₂')} =
            (fun z ↦ (z.1, z.2.2)) ⁻¹' {(t, r₂')} by ext ⟨a, b, c⟩; simp [U, W, W']; grind,
        measureReal_preimage_singleton Q₂ (by fun_prop),
        measureReal_preimage_singleton Q₂ (by fun_prop),
        measureReal_preimage_singleton Q₂ (by fun_prop), hUW, hmap_Q₁, hQ₂.2.2,
        Measure.real, markovLiftMeasure_apply_singleton]
      have hμ₂_prob : IsProbabilityMeasure (P.map fun ω ↦ (T ω, g (R₂' ω))) :=
        isProbabilityMeasure_map_of_aemeasurable (hT.prodMk (hg.comp_aemeasurable hR₂'))
      by_cases h0 : (P.map fun ω ↦ (T ω, g (R₂' ω))) {(t, g r₂')} = 0
      · have hsum_Q₁ : ∑ r₁' : β, Q₁ {(t, r₁', g r₂')} =
            (P.map fun ω ↦ (T ω, g (R₂' ω))) {(t, g r₂')} := by
          rw [← map_fst_snd_snd_singleton, hQ₁.2.2]; rfl
        simp [Measure.real, h0, Finset.sum_eq_zero_iff.1 (hsum_Q₁.trans h0) r₁ (Finset.mem_univ r₁)]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, ENNReal.toReal_div, ENNReal.toReal_mul,
          Measure.real, Measure.real, Measure.real,
          div_mul_cancel₀ _ ((ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne')]
    · rw [show V ⁻¹' {r₁} ∩ (W' ⁻¹' {r₂'} ∩ (fun z ↦ (U z, W z)) ⁻¹' {(t, r₂)}) = ∅ by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro ⟨a, b, c⟩ ⟨_, hc, hpair⟩
            have hc' : c = r₂' := Set.mem_singleton_iff.mp hc
            have hW' : g c = r₂ := (Prod.mk.inj (Set.mem_singleton_iff.mp hpair)).2
            exact hgr (hc' ▸ hW'),
        show W' ⁻¹' {r₂'} ∩ (fun z ↦ (U z, W z)) ⁻¹' {(t, r₂)} = ∅ by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro ⟨a, b, c⟩ ⟨hc, hpair⟩
            have hc' : c = r₂' := Set.mem_singleton_iff.mp hc
            have hW' : g c = r₂ := (Prod.mk.inj (Set.mem_singleton_iff.mp hpair)).2
            exact hgr (hc' ▸ hW'),
        measureReal_empty, zero_mul, mul_zero]
  linarith [tripleCondMutualInfo_def Q₂, hQ₁_eq,
    condMutualInfoRVReal_comm hU hV hW', condMutualInfoRVReal_comm hU hV hW,
    condMutualInfoRVReal_eq_cond_sub hV hU hW', condMutualInfoRVReal_eq_cond_sub hV hU hW,
    condMutualInfoRVReal_eq_cond_sub hV hW' (hU.prodMk hW)]

/-- **Monotonicity of unique information** (Bertschinger et al. Lemma 16):
$UI(T; R_1 \setminus R_2') \le UI(T; R_1 \setminus (g \circ R_2'))$. -/
theorem uniqueInfoRV_comp_right_ge {R₂' : Ω → γ'} [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂' : AEMeasurable R₂' P)
    {g : γ' → γ} (hg : Measurable g) : uniqueInfoRV T R₁ R₂' P ≤ uniqueInfoRV T R₁ (g ∘ R₂') P :=
  le_uniqueInfoRV hT hR₁ (hg.comp_aemeasurable hR₂') fun _ hQ₁ ↦
    (uniqueInfoRV_le_tripleCondMutualInfo (markovLiftMeasure_properties hT hR₂' hg hQ₁).2).trans
      (tripleCondMutualInfo_markovLiftMeasure_le hT hR₂' hg hQ₁)

/-- **Data-processing monotonicity of $SI$ (right)**: $SI(T; R_1, g \circ R_2') \le SI$. -/
theorem sharedInfoRV_comp_right_le {R₂' : Ω → γ'} [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂' : AEMeasurable R₂' P)
    {g : γ' → γ} (hg : Measurable g) : sharedInfoRV T R₁ (g ∘ R₂') P ≤ sharedInfoRV T R₁ R₂' P := by
  rw [sharedInfoRV_def, sharedInfoRV_def]; linarith [uniqueInfoRV_comp_right_ge hT hR₁ hR₂' hg]

/-- **Data-processing monotonicity of $SI$ (left)**: $SI(T; h \circ R_1', R_2) \le SI$. -/
theorem sharedInfoRV_comp_left_le {R₁' : Ω → β'} [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁' : AEMeasurable R₁' P) (hR₂ : AEMeasurable R₂ P)
    {h : β' → β} (hh : Measurable h) : sharedInfoRV T (h ∘ R₁') R₂ P ≤ sharedInfoRV T R₁' R₂ P := by
  rw [sharedInfoRV_comm hT (hh.comp_aemeasurable hR₁') hR₂, sharedInfoRV_comm hT hR₁' hR₂]
  exact sharedInfoRV_comp_right_le hT hR₂ hR₁' hh

/-- Invariance of `uniqueInfoRV` under a measurable equivalence on the third argument. -/
theorem uniqueInfoRV_comp_equiv_right (e : γ ≃ᵐ γ') [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    uniqueInfoRV T R₁ (e ∘ R₂) P = uniqueInfoRV T R₁ R₂ P :=
  le_antisymm (by simpa [Function.comp_def] using
      uniqueInfoRV_comp_right_ge hT hR₁ (e.measurable.comp_aemeasurable hR₂) e.symm.measurable)
    (uniqueInfoRV_comp_right_ge hT hR₁ hR₂ e.measurable)

private lemma uniqueInfoRV_comp_equiv_left_le (e : α ≃ᵐ α') [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    uniqueInfoRV T R₁ R₂ P ≤ uniqueInfoRV (e ∘ T) R₁ R₂ P := by
  refine le_uniqueInfoRV (e.measurable.comp_aemeasurable hT) hR₁ hR₂ fun Q' hQ' ↦ ?_
  let Φ : α' × β × γ ≃ᵐ α × β × γ :=
    e.symm.prodCongr ((MeasurableEquiv.refl β).prodCongr (MeasurableEquiv.refl γ))
  have := hQ'.1
  have hQ : Q'.map Φ ∈ marginalCompatSet T R₁ R₂ P := by
    refine ⟨isProbabilityMeasure_map_of_aemeasurable Φ.measurable.aemeasurable, ?_, ?_⟩
    · rw [Measure.map_map (by fun_prop) Φ.measurable,
        show (fun z : α × β × γ ↦ (z.1, z.2.1)) ∘ Φ =
          (e.symm.prodCongr (MeasurableEquiv.refl β)) ∘ (fun z ↦ (z.1, z.2.1)) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), hQ'.2.1,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          ((e.measurable.comp_aemeasurable hT).prodMk hR₁)]
      congr 1; funext ω; exact Prod.ext (e.symm_apply_apply (T ω)) rfl
    · rw [Measure.map_map (by fun_prop) Φ.measurable,
        show (fun z : α × β × γ ↦ (z.1, z.2.2)) ∘ Φ =
          (e.symm.prodCongr (MeasurableEquiv.refl γ)) ∘ (fun z ↦ (z.1, z.2.2)) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), hQ'.2.2,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          ((e.measurable.comp_aemeasurable hT).prodMk hR₂)]
      congr 1; funext ω; exact Prod.ext (e.symm_apply_apply (T ω)) rfl
  exact (uniqueInfoRV_le_tripleCondMutualInfo hQ).trans_eq <|
    (condMutualInfoRVReal_map (U := fun z : α × β × γ ↦ z.1) (V := fun z ↦ z.2.1)
      (W := fun z ↦ z.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
      Φ.measurable.aemeasurable).trans <|
      condMutualInfoRVReal_comp_equiv_left e.symm measurable_fst.aemeasurable
        (measurable_fst.comp measurable_snd).aemeasurable
        (measurable_snd.comp measurable_snd).aemeasurable

/-- Invariance of `uniqueInfoRV` under a measurable equivalence on the first argument. -/
theorem uniqueInfoRV_comp_equiv_left (e : α ≃ᵐ α') [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    uniqueInfoRV (e ∘ T) R₁ R₂ P = uniqueInfoRV T R₁ R₂ P :=
  le_antisymm (by simpa [Function.comp_def] using
      uniqueInfoRV_comp_equiv_left_le e.symm (e.measurable.comp_aemeasurable hT) hR₁ hR₂)
    (uniqueInfoRV_comp_equiv_left_le e hT hR₁ hR₂)

/-- Invariance of `sharedInfoRV` under a measurable equivalence on the first argument. -/
theorem sharedInfoRV_comp_equiv_left (e : α ≃ᵐ α') [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    sharedInfoRV (e ∘ T) R₁ R₂ P = sharedInfoRV T R₁ R₂ P := by
  rw [sharedInfoRV_def, sharedInfoRV_def, mutualInfoRVReal_comp_equiv_left e hT hR₁,
    uniqueInfoRV_comp_equiv_left e hT hR₁ hR₂]

/-- Invariance of `sharedInfoRV` under a measurable equivalence on the third argument. -/
theorem sharedInfoRV_comp_equiv_right (e : γ ≃ᵐ γ') [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    sharedInfoRV T R₁ (e ∘ R₂) P = sharedInfoRV T R₁ R₂ P := by
  rw [sharedInfoRV_def, sharedInfoRV_def, uniqueInfoRV_comp_equiv_right e hT hR₁ hR₂]

/-- Invariance of `sharedInfoRV` under a measurable equivalence on the second argument. -/
theorem sharedInfoRV_comp_equiv_mid (e : β ≃ᵐ β') [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    sharedInfoRV T (e ∘ R₁) R₂ P = sharedInfoRV T R₁ R₂ P := by
  rw [sharedInfoRV_comm hT (e.measurable.comp_aemeasurable hR₁) hR₂,
    sharedInfoRV_comp_equiv_right e hT hR₂ hR₁, sharedInfoRV_comm hT hR₁ hR₂]

/-- Invariance of `uniqueInfoRV` under a measurable equivalence on the second argument. -/
theorem uniqueInfoRV_comp_equiv_mid (e : β ≃ᵐ β') [IsProbabilityMeasure P]
    (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P) (hR₂ : AEMeasurable R₂ P) :
    uniqueInfoRV T (e ∘ R₁) R₂ P = uniqueInfoRV T R₁ R₂ P := by
  linarith [sharedInfoRV_def T (e ∘ R₁) R₂ P, sharedInfoRV_def T R₁ R₂ P,
    sharedInfoRV_comp_equiv_mid e hT hR₁ hR₂, mutualInfoRVReal_comp_equiv_right e hT hR₁]

end BivariateDecomposition

end Papers.arxiv_2106_00772
