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

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Real-Valued Mutual Information and Conditional Mutual Information Calculus

This module provides the real-valued mutual information `mutualInfoRVReal` and the chain rules,
data-processing inequalities, pushforward laws, measurable-equivalence invariances, and
deterministic-conditioning identities for `mutualInfoRVReal` and
`InformationTheory.condMutualInfoRVReal` used across the formalization of Khodadadian, Nafea,
Ghassami, and Kiyavash, *Information Theoretic Measures for Fairness-aware Feature Selection*
(`arXiv:2106.00772v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_00772.mutualInfoRVReal`: real-valued mutual information
  $I_P(U; V) = (I_P(U; V))_{\mathbb{R}}$ of two random variables, together with
  `mutualInfoRVReal_def`, `mutualInfoRVReal_nonneg`, `mutualInfoRVReal_comm`,
  `mutualInfoRVReal_eq_zero_iff_indepFun`, `mutualInfoRVReal_map`,
  `mutualInfoRVReal_comp_right_le`, `mutualInfoRVReal_comp_left_le`,
  `mutualInfoRVReal_comp_equiv_right`, `mutualInfoRVReal_comp_equiv_left`,
  `mutualInfoRVReal_eq_sub_condEntropyRVReal`, `mutualInfoRVReal_eq_add_sub_joint`,
  `mutualInfoRVReal_prod_right`, and `mutualInfoRVReal_prod_left`.
- `Papers.arxiv_2106_00772.condEntropyRVReal_map`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_map`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_comp_equiv_right`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_comp_equiv_left`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_comp_equiv_mid`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_prod_right`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_prod_left`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_comp_right_le`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_comp_left_le`,
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_comp_self_left`, and
  `Papers.arxiv_2106_00772.condMutualInfoRVReal_comp_self_right`: pushforward, invariance,
  conditional chain rules, conditional data-processing inequalities, and deterministic-conditioning
  identities for `InformationTheory.condMutualInfoRVReal`.

## Source correspondence

Supports the information-theoretic calculus used throughout Sections 2–3 and Appendices A–G of
`main.tex` (`arXiv:2106.00772v2`).

## Formalization Notes

None.
-/

public section
noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2106_00772

/-! ### Real-Valued Mutual Information and Conditional Mutual Information Calculus -/

section MutualInfoCalculus

variable {Ω Ω' X Y Z W X' Y' Z' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
  [MeasurableSpace X'] [MeasurableSpace Y'] [MeasurableSpace Z']

/-- Real-valued mutual information $I_P(U; V) = (I_P(U; V))_{\mathbb{R}}$ of two random variables
$U : \Omega \to X$ and $V : \Omega \to Y$ under a measure $P$ on $\Omega$. -/
def mutualInfoRVReal (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal

/-- Definitional unfolding of `mutualInfoRVReal` as `(mutualInfoRV U V P).toReal`. -/
lemma mutualInfoRVReal_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoRVReal U V P = (mutualInfoRV U V P).toReal := by rfl

/-- Real-valued mutual information is always non-negative. -/
theorem mutualInfoRVReal_nonneg (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ mutualInfoRVReal U V P := by
  rw [mutualInfoRVReal_def]
  exact ENNReal.toReal_nonneg

/-- Real-valued mutual information is symmetric for almost-everywhere measurable random variables
under a probability measure. -/
theorem mutualInfoRVReal_comm {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVReal U V P = mutualInfoRVReal V U P := by
  rw [mutualInfoRVReal_def, mutualInfoRVReal_def]
  exact congrArg ENNReal.toReal (mutualInfoRV_comm hU hV)

/-- On finite measurable singleton spaces, real-valued mutual information vanishes if and only if
the two random variables are statistically independent under $P$. -/
theorem mutualInfoRVReal_eq_zero_iff_indepFun [Finite X] [Finite Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVReal U V P = 0 ↔ U ⟂ᵢ[P] V := by
  rw [mutualInfoRVReal_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype U V P), mutualInfoRV_eq_zero_iff_indepFun hU hV]

/-- Pushing the base measure forward along an almost-everywhere measurable map composes both
arguments of `mutualInfoRVReal`. -/
theorem mutualInfoRVReal_map {f : Ω → Ω'} {U : Ω' → X} {V : Ω' → Y} {P : Measure Ω}
    (hU : Measurable U) (hV : Measurable V) (hf : AEMeasurable f P) :
    mutualInfoRVReal U V (P.map f) = mutualInfoRVReal (U ∘ f) (V ∘ f) P := by
  rw [mutualInfoRVReal_def, mutualInfoRVReal_def, mutualInfoRV_def, mutualInfoRV_def,
    AEMeasurable.map_map_of_aemeasurable (hU.prodMk hV).aemeasurable hf]
  rfl

/-- **Data-processing inequality** on the right argument of `mutualInfoRVReal`:
$I_P(T; g \circ R) \le I_P(T; R)$. -/
theorem mutualInfoRVReal_comp_right_le [Finite X] [Finite Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {T : Ω → X} {R : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR : AEMeasurable R P)
    {g : Y → Z} (hg : Measurable g) :
    mutualInfoRVReal T (g ∘ R) P ≤ mutualInfoRVReal T R P := by
  rw [mutualInfoRVReal_def, mutualInfoRVReal_def]
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype T R P)
    (mutualInfoRV_comp_le hT hR measurable_id hg)

/-- **Data-processing inequality** on the left argument of `mutualInfoRVReal`:
$I_P(g \circ T; R) \le I_P(T; R)$. -/
theorem mutualInfoRVReal_comp_left_le [Finite X] [Finite Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {T : Ω → X} {R : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR : AEMeasurable R P)
    {g : X → Z} (hg : Measurable g) :
    mutualInfoRVReal (g ∘ T) R P ≤ mutualInfoRVReal T R P := by
  rw [mutualInfoRVReal_def, mutualInfoRVReal_def]
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype T R P)
    (mutualInfoRV_comp_le hT hR hg measurable_id)

/-- Invariance of `mutualInfoRVReal` under a measurable equivalence on the second argument. -/
theorem mutualInfoRVReal_comp_equiv_right (e : Y ≃ᵐ Y') {T : Ω → X} {R : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR : AEMeasurable R P) :
    mutualInfoRVReal T (e ∘ R) P = mutualInfoRVReal T R P := by
  rw [mutualInfoRVReal_def, mutualInfoRVReal_def]
  exact congrArg ENNReal.toReal <|
    le_antisymm (mutualInfoRV_comp_le hT hR measurable_id e.measurable)
      (by
        simpa [Function.comp_def] using
          mutualInfoRV_comp_le hT (e.measurable.comp_aemeasurable hR)
            measurable_id e.symm.measurable)

/-- Invariance of `mutualInfoRVReal` under a measurable equivalence on the first argument. -/
theorem mutualInfoRVReal_comp_equiv_left (e : X ≃ᵐ X') {T : Ω → X} {R : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR : AEMeasurable R P) :
    mutualInfoRVReal (e ∘ T) R P = mutualInfoRVReal T R P := by
  rw [mutualInfoRVReal_comm (e.measurable.comp_aemeasurable hT) hR,
    mutualInfoRVReal_comm hT hR, mutualInfoRVReal_comp_equiv_right e hR hT]

/-- Pushing the base measure forward along an almost-everywhere measurable map composes both
arguments of `condEntropyRVReal`. -/
theorem condEntropyRVReal_map [Fintype X] [Fintype Y]
    {f : Ω → Ω'} {U : Ω' → X} {V : Ω' → Y} {P : Measure Ω}
    (hU : Measurable U) (hV : Measurable V) (hf : AEMeasurable f P) :
    condEntropyRVReal U V (P.map f) = condEntropyRVReal (U ∘ f) (V ∘ f) P := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    AEMeasurable.map_map_of_aemeasurable (hU.prodMk hV).aemeasurable hf]
  rfl

/-- Pushing the base measure forward along an almost-everywhere measurable map composes all three
arguments of `condMutualInfoRVReal`. -/
theorem condMutualInfoRVReal_map [Fintype X] [Fintype Y] [Fintype Z]
    {f : Ω → Ω'} {U : Ω' → X} {V : Ω' → Y} {W : Ω' → Z}
    {P : Measure Ω} (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hf : AEMeasurable f P) :
    condMutualInfoRVReal U V W (P.map f) =
      condMutualInfoRVReal (U ∘ f) (V ∘ f) (W ∘ f) P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_map hU hW hf, condEntropyRVReal_map hV hW hf,
    condEntropyRVReal_map (hU.prodMk hV) hW hf]
  rfl

/-- Invariance of `condMutualInfoRVReal` under a measurable equivalence on the conditioning
argument. -/
theorem condMutualInfoRVReal_comp_equiv_right [Fintype X] [Fintype Y] [Fintype Z] [Fintype Z']
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z']
    (e : Z ≃ᵐ Z') {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V (e ∘ W) P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_comp_equiv_right e hU hW, condEntropyRVReal_comp_equiv_right e hV hW,
    condEntropyRVReal_comp_equiv_right e (hU.prodMk hV) hW]

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype X'] [Fintype Y']
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  [MeasurableSingletonClass Z] [MeasurableSingletonClass W]
  [MeasurableSingletonClass X'] [MeasurableSingletonClass Y']

/-- Entropy-reduction identity $I_P(U; V) = H_P(U) - H_P(U \mid V)$ for `mutualInfoRVReal`. -/
theorem mutualInfoRVReal_eq_sub_condEntropyRVReal {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVReal U V P = shannonEntropyRVReal U P - condEntropyRVReal U V P := by
  rw [mutualInfoRVReal_def]
  exact toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV

/-- Three-entropy identity $I_P(U; V) = H_P(U) + H_P(V) - H_P(U, V)$ for `mutualInfoRVReal`. -/
theorem mutualInfoRVReal_eq_add_sub_joint {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVReal U V P = shannonEntropyRVReal U P + shannonEntropyRVReal V P -
        shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P := by
  rw [mutualInfoRVReal_def]
  exact toReal_mutualInfoRV_eq_add_sub_joint hU hV

/-- **Chain rule for mutual information** conditioning on the second factor:
$I_P(T; R_1, R_2) = I_P(T; R_2) + I_P(T; R_1 \mid R_2)$. -/
theorem mutualInfoRVReal_prod_right {T : Ω → X} {R₁ : Ω → Y} {R₂ : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) :
    mutualInfoRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) P =
      mutualInfoRVReal T R₂ P + condMutualInfoRVReal T R₁ R₂ P := by
  linarith [mutualInfoRVReal_eq_sub_condEntropyRVReal hT (hR₁.prodMk hR₂),
    mutualInfoRVReal_eq_sub_condEntropyRVReal hT hR₂, condMutualInfoRVReal_eq_cond_sub hT hR₁ hR₂]

/-- **Chain rule for mutual information** conditioning on the first factor:
$I_P(T; R_1, R_2) = I_P(T; R_1) + I_P(T; R_2 \mid R_1)$. -/
theorem mutualInfoRVReal_prod_left {T : Ω → X} {R₁ : Ω → Y} {R₂ : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) :
    mutualInfoRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) P =
      mutualInfoRVReal T R₁ P + condMutualInfoRVReal T R₂ R₁ P := by
  have hswap : condEntropyRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) P =
      condEntropyRVReal T (fun ω ↦ (R₂ ω, R₁ ω)) P := by
    change condEntropyRVReal T (MeasurableEquiv.prodComm ∘ fun ω ↦ (R₂ ω, R₁ ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hT (hR₂.prodMk hR₁)
  linarith [mutualInfoRVReal_eq_sub_condEntropyRVReal hT (hR₁.prodMk hR₂),
    mutualInfoRVReal_eq_sub_condEntropyRVReal hT hR₁, condMutualInfoRVReal_eq_cond_sub hT hR₂ hR₁]

/-- Invariance of `condMutualInfoRVReal` under a measurable equivalence on the first argument. -/
theorem condMutualInfoRVReal_comp_equiv_left (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal (e ∘ U) V W P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_eq_cond_sub (e.measurable.comp_aemeasurable hU) hV hW,
    condMutualInfoRVReal_eq_cond_sub hU hV hW, condEntropyRVReal_comp_equiv_left e hU hW,
    condEntropyRVReal_comp_equiv_left e hU (hV.prodMk hW)]

/-- Invariance of `condMutualInfoRVReal` under a measurable equivalence on the second argument. -/
theorem condMutualInfoRVReal_comp_equiv_mid (e : Y ≃ᵐ Y') {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal U (e ∘ V) W P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_comm hU (e.measurable.comp_aemeasurable hV) hW,
    condMutualInfoRVReal_comp_equiv_left e hV hU hW, condMutualInfoRVReal_comm hV hU hW]

/-- **Conditional chain rule for mutual information** conditioning on the second factor:
$I_P(T; R_1, R_2 \mid W) = I_P(T; R_2 \mid W) + I_P(T; R_1 \mid R_2, W)$. -/
theorem condMutualInfoRVReal_prod_right {T : Ω → X} {R₁ : Ω → Y} {R₂ : Ω → Z} {W : Ω → W}
    {P : Measure Ω} [IsFiniteMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) W P = condMutualInfoRVReal T R₂ W P +
        condMutualInfoRVReal T R₁ (fun ω ↦ (R₂ ω, W ω)) P := by
  have hassoc : condEntropyRVReal T (fun ω ↦ ((R₁ ω, R₂ ω), W ω)) P =
      condEntropyRVReal T (fun ω ↦ (R₁ ω, (R₂ ω, W ω))) P := by
    change condEntropyRVReal T (MeasurableEquiv.prodAssoc.symm ∘ fun ω ↦ (R₁ ω, (R₂ ω, W ω))) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodAssoc.symm hT
      (hR₁.prodMk (hR₂.prodMk hW))
  linarith [condMutualInfoRVReal_eq_cond_sub hT (hR₁.prodMk hR₂) hW,
    condMutualInfoRVReal_eq_cond_sub hT hR₂ hW,
    condMutualInfoRVReal_eq_cond_sub hT hR₁ (hR₂.prodMk hW)]

/-- **Conditional chain rule for mutual information** conditioning on the first factor:
$I_P(T; R_1, R_2 \mid W) = I_P(T; R_1 \mid W) + I_P(T; R_2 \mid R_1, W)$. -/
theorem condMutualInfoRVReal_prod_left {T : Ω → X} {R₁ : Ω → Y} {R₂ : Ω → Z} {W : Ω → W}
    {P : Measure Ω} [IsFiniteMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) W P = condMutualInfoRVReal T R₁ W P +
        condMutualInfoRVReal T R₂ (fun ω ↦ (R₁ ω, W ω)) P := by
  have hswap : condMutualInfoRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) W P =
      condMutualInfoRVReal T (fun ω ↦ (R₂ ω, R₁ ω)) W P := by
    change condMutualInfoRVReal T (MeasurableEquiv.prodComm ∘ fun ω ↦ (R₂ ω, R₁ ω)) W P = _
    exact condMutualInfoRVReal_comp_equiv_mid MeasurableEquiv.prodComm hT (hR₂.prodMk hR₁) hW
  rw [hswap, condMutualInfoRVReal_prod_right hT hR₂ hR₁ hW]

/-- **Conditional data-processing inequality** on the second argument of `condMutualInfoRVReal`:
$I_P(T; g \circ R_1 \mid R_2) \le I_P(T; R_1 \mid R_2)$. -/
theorem condMutualInfoRVReal_comp_right_le {T : Ω → X} {R₁ : Ω → Y} {R₂ : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) {g : Y → Y'} (hg : Measurable g) :
    condMutualInfoRVReal T (g ∘ R₁) R₂ P ≤ condMutualInfoRVReal T R₁ R₂ P := by
  rw [condMutualInfoRVReal_eq_cond_sub hT (hg.comp_aemeasurable hR₁) hR₂,
    condMutualInfoRVReal_eq_cond_sub hT hR₁ hR₂]
  have hle := condEntropyRVReal_le_comp_right hT (hR₁.prodMk hR₂) (hg.prodMap measurable_id)
  change condEntropyRVReal T (fun ω ↦ (R₁ ω, R₂ ω)) P ≤
    condEntropyRVReal T (fun ω ↦ ((g ∘ R₁) ω, R₂ ω)) P at hle
  linarith

/-- **Conditional data-processing inequality** on the first argument of `condMutualInfoRVReal`:
$I_P(g \circ T; R_1 \mid R_2) \le I_P(T; R_1 \mid R_2)$. -/
theorem condMutualInfoRVReal_comp_left_le {T : Ω → X} {R₁ : Ω → Y} {R₂ : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : AEMeasurable T P) (hR₁ : AEMeasurable R₁ P)
    (hR₂ : AEMeasurable R₂ P) {g : X → X'} (hg : Measurable g) :
    condMutualInfoRVReal (g ∘ T) R₁ R₂ P ≤ condMutualInfoRVReal T R₁ R₂ P := by
  rw [condMutualInfoRVReal_comm (hg.comp_aemeasurable hT) hR₁ hR₂,
    condMutualInfoRVReal_comm hT hR₁ hR₂]
  exact condMutualInfoRVReal_comp_right_le hR₁ hT hR₂ hg

/-- If the first random variable is a measurable function of the conditioning variable $W$, then
$I_P(g \circ W; V \mid W) = 0$. -/
theorem condMutualInfoRVReal_comp_self_left {g : Z → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hg : Measurable g) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal (g ∘ W) V W P = 0 := by
  rw [condMutualInfoRVReal_eq_cond_sub (hg.comp_aemeasurable hW) hV hW,
    condEntropyRVReal_comp_self hg hW,
    show (g ∘ W) = (g ∘ Prod.snd) ∘ (fun ω ↦ (V ω, W ω)) from rfl,
    condEntropyRVReal_comp_self (hg.comp measurable_snd) (hV.prodMk hW), sub_self]

/-- If the second random variable is a measurable function of the conditioning variable $W$, then
$I_P(U; g \circ W \mid W) = 0$. -/
theorem condMutualInfoRVReal_comp_self_right {U : Ω → X} {g : Z → Y} {W : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hg : Measurable g)
    (hW : AEMeasurable W P) :
    condMutualInfoRVReal U (g ∘ W) W P = 0 := by
  rw [condMutualInfoRVReal_comm hU (hg.comp_aemeasurable hW) hW]
  exact condMutualInfoRVReal_comp_self_left hg hU hW

end MutualInfoCalculus

end Papers.arxiv_2106_00772
