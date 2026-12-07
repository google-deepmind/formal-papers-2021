module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond John Higham, Henry-Louis de
   Kergorlay, "Epidemics on Hypergraphs: Spectral Thresholds for Extinction", arXiv:2103.07319
   (v1), https://arxiv.org/abs/2103.07319, DOI: https://doi.org/10.1098/rspa.2021.0232. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07319.ExactStochasticModel

/-!
# Collective Contagion Models on Hypergraphs

Formalizes Section 9 of Higham and de Kergorlay (`arXiv:2103.07319v1`), proving exponential
extinction probability bounds, asymptotic extinction, and expected extinction time estimates for
step (`Theorem 9.1`) and hinge (`Theorem 9.2`) collective contagion models on finite hypergraphs
under standard Lean axioms.

## Source correspondence
- Section 9 (`main.tex`, lines 1417–1462): `stepContagion`,
  `hingeContagion`.
- Theorem 9.1 (`main.tex`, lines 1431–1442):
  `collective_contagion_step_decay`, `collective_contagion_step_tendsto`,
  `collective_contagion_step_expected_extinctionTime`.
- Theorem 9.2 (`main.tex`, lines 1450–1462):
  `collective_contagion_hinge_decay`, `collective_contagion_hinge_tendsto`,
  `collective_contagion_hinge_expected_extinctionTime`, and the complementary threshold regime
  `collective_contagion_hinge_decay_of_ge_maxEdgeSize_sub_one`.

## Formalization Notes
- In Theorem 9.1 (`main.tex`, line 1435) and Theorem 9.2 (line 1453), the displayed bounds omit
  the time variable `t` inside `exp(...)`; the theorems below prove the corrected bounds with
  `* t`.
- In Theorem 9.2 (`main.tex`, lines 1445–1462), the linear upper bound
  `max 0 (x - c) ≤ ((e_max - 1 - c) / (e_max - 1)) * x` requires `c < e_max - 1`. When
  `c ≥ e_max - 1`, every susceptible node experiences zero infection rate and the disease decays
  at the pure recovery rate `δ` (`collective_contagion_hinge_decay_of_ge_maxEdgeSize_sub_one`).
-/

public section

namespace Papers.arxiv_2103_07319

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Topology

attribute [local instance] instFintypeHypergraphEdgeSet

/-! ### 1. Collective Contagion Infection Functions -/

/-- Threshold (step) collective contagion infection function `f(x) = c₂ · 𝟙(x ≥ c₁)`. -/
noncomputable def stepContagion (c₁ c₂ : ℝ) (x : ℝ) : ℝ := if c₁ ≤ x then c₂ else 0
@[simp] theorem stepContagion_apply (c₁ c₂ : ℝ) (x : ℝ) :
    stepContagion c₁ c₂ x = if c₁ ≤ x then c₂ else 0 := by rfl

/-- Hinge (threshold-linear) collective contagion infection function `f(x) = max 0 (x - c)`. -/
def hingeContagion (c : ℝ) (x : ℝ) : ℝ := max 0 (x - c)
@[simp] theorem hingeContagion_apply (c : ℝ) (x : ℝ) :
    hingeContagion c x = max 0 (x - c) := by rfl

theorem stepContagion_zero {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) :
    stepContagion c₁ c₂ 0 = 0 := by simp [stepContagion_apply, not_le.mpr hc₁]

theorem stepContagion_nonneg {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) (x : ℝ) :
    0 ≤ stepContagion c₁ c₂ x := by
  simp only [stepContagion_apply]; split_ifs <;> [exact hc₂; exact le_rfl]

theorem stepContagion_le_linear {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) {x : ℝ} (hx : 0 ≤ x) :
    stepContagion c₁ c₂ x ≤ (c₂ / c₁) * x := by
  simp only [stepContagion_apply]
  split_ifs with h
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; exact mul_le_mul_of_nonneg_left h hc₂
  · exact mul_nonneg (div_nonneg hc₂ hc₁.le) hx

/-! ### 2. Internal Linear-Domination and Load Helpers -/

private lemma tendsto_zero_of_exp_bound {P : ℝ → ℝ} {C r : ℝ} (hnn : ∀ t, 0 ≤ P t) (hr : r < 0)
    (hb : ∀ t ≥ 0, P t ≤ C * Real.exp (r * t)) : Tendsto P atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall hnn)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hb t ht)
    (by simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hr tendsto_id)).const_mul C)

private lemma mul_div_mul_lt_of_lt_div {a b c d x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x < (c / b) * (d / a)) : a * (b / c) * x < d := by
  have hmul := mul_lt_mul_of_pos_left hx (mul_pos ha (div_pos hb hc))
  have heq : a * (b / c) * ((c / b) * (d / a)) = d := by field_simp [ha.ne', hb.ne', hc.ne']
  linarith

private lemma infectionRate_le_smul_cooccurrence {V : Type*} [Fintype V] (H : Hypergraph V)
    {β slope : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ}
    (hf : ∀ (x : V → Bool) (i : V), x i = false → ∀ h : H.edgeSet, i ∈ (h : Set V) →
      f (∑ j, stateIndicator x j * incidenceMatrix H j h) ≤
        slope * (∑ j, stateIndicator x j * incidenceMatrix H j h))
    (x : V → Bool) (i : V) (hxi : x i = false) :
    infectionRate H β f x i ≤
      ∑ j : V, ((β * slope) • cooccurrenceMatrix H) i j * stateIndicator x j := by
  rw [infectionRate_apply]
  have hsum : ∑ h : H.edgeSet, incidenceMatrix H i h *
        f (∑ j, stateIndicator x j * incidenceMatrix H j h) ≤
      ∑ h : H.edgeSet, incidenceMatrix H i h *
        (slope * ∑ j, stateIndicator x j * incidenceMatrix H j h) := by
    refine sum_le_sum fun h _ ↦ ?_
    by_cases hih : i ∈ (h : Set V)
    · exact mul_le_mul_of_nonneg_left (hf x i hxi h hih) (incidenceMatrix_nonneg H i h)
    · have hi0 : incidenceMatrix H i h = 0 := by classical simp [incidenceMatrix_apply, hih]
      simp [hi0]
  refine (mul_le_mul_of_nonneg_left hsum hβ).trans_eq ?_
  simp only [Matrix.smul_apply, smul_eq_mul, cooccurrenceMatrix_apply, mul_sum, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma sisGenerator_decay_of_edge_bound
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (H : Hypergraph V)
    {β δ slope : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hslope : 0 ≤ slope) {f : ℝ → ℝ}
    (hf_nn : ∀ r ≥ 0, 0 ≤ f r)
    (hf_bound : ∀ (x : V → Bool) (i : V), x i = false → ∀ h : H.edgeSet, i ∈ (h : Set V) →
      f (∑ j, stateIndicator x j * incidenceMatrix H j h) ≤
        slope * (∑ j, stateIndicator x j * incidenceMatrix H j h))
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ f) x ≤ Λ) {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H β δ f) Λ t p)} ≤
      (Fintype.card V : ℝ) * i₀ * Real.exp
        ((β * slope * largestEigenvalue (cooccurrenceMatrix_isHermitian H) - δ) * t) := by
  rw [sisGenerator_def] at hbdd ⊢; have hc : 0 ≤ β * slope := mul_nonneg hβ hslope
  have h := nonExtinction_prob_le_of_linear_majorant_uniform
    (infectionRate_nonneg H hβ hf_nn) hδ
    ((cooccurrenceMatrix_isHermitian H).smul (IsSelfAdjoint.all (β * slope)))
    (fun i j ↦ mul_nonneg hc (cooccurrenceMatrix_nonneg H i j))
    (infectionRate_le_smul_cooccurrence H hβ hf_bound)
    hΛ hbdd (isInitialDist_bernoulliProductDist hi₀) hi₀.1 (bernoulliProductDist_marginal i₀) ht
  rwa [largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H) hc] at h

private lemma sisGenerator_expected_extinctionTime_of_edge_bound
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (H : Hypergraph V)
    {β δ slope : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hslope : 0 ≤ slope) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ r ≥ 0, 0 ≤ f r)
    (hf_bound : ∀ (x : V → Bool) (i : V), x i = false → ∀ h : H.edgeSet, i ∈ (h : Set V) →
      f (∑ j, stateIndicator x j * incidenceMatrix H j h) ≤
        slope * (∑ j, stateIndicator x j * incidenceMatrix H j h))
    (hlt : β * slope * largestEigenvalue (cooccurrenceMatrix_isHermitian H) < δ)
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ f) x ≤ Λ) :
    (∫⁻ p, extinctionTime (sisGenerator H β δ f) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ) ≠ ⊤ ∧
    (∫⁻ p, extinctionTime (sisGenerator H β δ f) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ).toReal ≤
      (Real.log (Fintype.card V : ℝ) + 1) /
        (δ - β * slope * largestEigenvalue (cooccurrenceMatrix_isHermitian H)) := by
  rw [sisGenerator_def] at hbdd ⊢; have hc : 0 ≤ β * slope := mul_nonneg hβ hslope
  have h := expected_extinctionTime_le_of_linear_majorant
    (infectionRate_nonneg H hβ hf_nn) hδ
    ((cooccurrenceMatrix_isHermitian H).smul (IsSelfAdjoint.all (β * slope)))
    (fun i j ↦ mul_nonneg hc (cooccurrenceMatrix_nonneg H i j))
    (infectionRate_le_smul_cooccurrence H hβ hf_bound)
    hΛ hbdd (isInitialDist_bernoulliProductDist hi₀) (infectionRate_zeroState H β hf0)
    (by rw [largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H) hc]; exact hlt)
  rwa [largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H) hc] at h

private lemma susceptible_edge_load_le {V : Type*} [Fintype V] (H : Hypergraph V)
    (x : V → Bool) {i : V} (hxi : x i = false) {h : H.edgeSet} (hih : i ∈ (h : Set V)) :
    ∑ j : V, stateIndicator x j * incidenceMatrix H j h ≤ (maxEdgeSize H : ℝ) - 1 := by
  classical
  let S : Finset V := univ.filter fun j ↦ x j = false
  have hle := card_compl_inter_edge_le_maxEdgeSize_sub_one H S
    (mem_filter.mpr ⟨mem_univ i, hxi⟩) hih
  have heq : ∑ j : V, stateIndicator x j * incidenceMatrix H j h =
      ∑ j ∈ Sᶜ, incidenceMatrix H j h := by
    rw [← sum_add_sum_compl S]
    have hS0 : ∑ j ∈ S, stateIndicator x j * incidenceMatrix H j h = 0 :=
      sum_eq_zero fun j hj ↦ by simp [stateIndicator_apply, (mem_filter.mp hj).2]
    have hSc : ∑ j ∈ Sᶜ, stateIndicator x j * incidenceMatrix H j h =
        ∑ j ∈ Sᶜ, incidenceMatrix H j h :=
      sum_congr rfl fun j hj ↦ by
        simp [stateIndicator_apply, Bool.eq_true_of_not_eq_false fun hf ↦
          (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ j, hf⟩)]
    rw [hS0, zero_add, hSc]
  linarith

private lemma hingeContagion_zero {c : ℝ} (hc : 0 < c) :
    hingeContagion c 0 = 0 := by simp [hingeContagion_apply, hc.le]

private lemma hingeContagion_nonneg (c x : ℝ) :
    0 ≤ hingeContagion c x := by simp [hingeContagion_apply]

private lemma hingeContagion_le_linear {c M : ℝ} (hc : 0 ≤ c) (hM : 0 < M) (hcM : c ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hrM : r ≤ M) :
    hingeContagion c r ≤ ((M - c) / M) * r := by
  rw [hingeContagion_apply, max_le_iff]
  refine ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr hcM) hM.le) hr0, ?_⟩
  rw [sub_div, div_self hM.ne', sub_mul, one_mul]
  have hcr : (c / M) * r ≤ c :=
    (mul_le_mul_of_nonneg_left hrM (div_nonneg hc hM.le)).trans_eq (div_mul_cancel₀ c hM.ne')
  linarith

private lemma hingeContagion_eq_zero_of_le {c r : ℝ} (hrc : r ≤ c) :
    hingeContagion c r = 0 := by simp [hingeContagion_apply, hrc]

private lemma step_edge_bound {V : Type*} [Fintype V] (H : Hypergraph V) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (x : V → Bool) (i : V) (_ : x i = false)
    (h : H.edgeSet) (_ : i ∈ (h : Set V)) :
    stepContagion c₁ c₂ (∑ j : V, stateIndicator x j * incidenceMatrix H j h) ≤
      (c₂ / c₁) * (∑ j : V, stateIndicator x j * incidenceMatrix H j h) :=
  stepContagion_le_linear hc₁ hc₂ (sum_nonneg fun j _ ↦
    mul_nonneg (stateIndicator_nonneg x j) (incidenceMatrix_nonneg H j h))

private lemma hinge_edge_bound {V : Type*} [Fintype V] (H : Hypergraph V) {c : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < (maxEdgeSize H : ℝ) - 1) (x : V → Bool) (i : V)
    (hxi : x i = false) (h : H.edgeSet) (hih : i ∈ (h : Set V)) :
    hingeContagion c (∑ j : V, stateIndicator x j * incidenceMatrix H j h) ≤
      (((maxEdgeSize H : ℝ) - 1 - c) / ((maxEdgeSize H : ℝ) - 1)) *
        (∑ j : V, stateIndicator x j * incidenceMatrix H j h) :=
  hingeContagion_le_linear hc_pos.le (by linarith) hc_lt.le
    (sum_nonneg fun j _ ↦ mul_nonneg (stateIndicator_nonneg x j) (incidenceMatrix_nonneg H j h))
    (susceptible_edge_load_le H x hxi hih)

/-! ### 3. Theorem 9.1 — Step Collective Contagion -/

/-- Exponential upper bound on the probability of non-extinction for step collective contagion
`f(x) = c₂ · 𝟙(x ≥ c₁)` (Theorem 9.1, corrected with time factor `t`). -/
theorem collective_contagion_step_decay {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c₁ c₂ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ (stepContagion c₁ c₂)) x ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H β δ (stepContagion c₁ c₂)) Λ t p)} ≤
      (Fintype.card V : ℝ) * i₀ * Real.exp
        ((β * (c₂ / c₁) * largestEigenvalue (cooccurrenceMatrix_isHermitian H) - δ) * t) :=
  sisGenerator_decay_of_edge_bound H hβ hδ (div_nonneg hc₂.le hc₁.le)
    (fun r _ ↦ stepContagion_nonneg hc₂.le r) (step_edge_bound H hc₁ hc₂.le) hi₀ hΛ hbdd ht

/-- Asymptotic exponential extinction for step collective contagion when
`λ(W) < (c₁ / c₂) * (δ / β)` (Theorem 9.1). -/
theorem collective_contagion_step_tendsto {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c₁ c₂ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsub : largestEigenvalue (cooccurrenceMatrix_isHermitian H) < (c₁ / c₂) * (δ / β))
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ (stepContagion c₁ c₂)) x ≤ Λ) :
    Tendsto (fun t ↦ (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H β δ (stepContagion c₁ c₂)) Λ t p)})
      atTop (𝓝 0) :=
  tendsto_zero_of_exp_bound (fun _ ↦ measureReal_nonneg)
    (sub_neg.mpr (mul_div_mul_lt_of_lt_div hβ hc₂ hc₁ hsub)) fun _ ht ↦
      collective_contagion_step_decay H hβ.le hδ hc₁ hc₂ hi₀ hΛ hbdd ht

/-- Expected extinction time bound for step collective contagion when
`λ(W) < (c₁ / c₂) * (δ / β)` (Theorem 9.1). -/
theorem collective_contagion_step_expected_extinctionTime
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c₁ c₂ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsub : largestEigenvalue (cooccurrenceMatrix_isHermitian H) < (c₁ / c₂) * (δ / β))
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ (stepContagion c₁ c₂)) x ≤ Λ) :
    (∫⁻ p, extinctionTime (sisGenerator H β δ (stepContagion c₁ c₂)) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ) ≠ ⊤ ∧
    (∫⁻ p, extinctionTime (sisGenerator H β δ (stepContagion c₁ c₂)) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ).toReal ≤
      (Real.log (Fintype.card V : ℝ) + 1) /
        (δ - β * largestEigenvalue (cooccurrenceMatrix_isHermitian H) * c₂ / c₁) := by
  have h := sisGenerator_expected_extinctionTime_of_edge_bound H hβ.le hδ
    (div_nonneg hc₂.le hc₁.le) (stepContagion_zero hc₁)
    (fun r _ ↦ stepContagion_nonneg hc₂.le r) (step_edge_bound H hc₁ hc₂.le)
    (mul_div_mul_lt_of_lt_div hβ hc₂ hc₁ hsub) hi₀ hΛ hbdd
  refine ⟨h.1, ?_⟩; convert h.2 using 2; ring

/-! ### 4. Theorem 9.2 — Hinge Collective Contagion -/

/-- Exponential upper bound on the probability of non-extinction for hinge collective contagion
`f(x) = max 0 (x - c)` when `0 < c < e_max - 1` (Theorem 9.2, corrected with time factor `t`
and upper threshold `c < e_max - 1`). -/
theorem collective_contagion_hinge_decay {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hc_pos : 0 < c)
    (hc_lt : c < (maxEdgeSize H : ℝ) - 1) {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ (hingeContagion c)) x ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H β δ (hingeContagion c)) Λ t p)} ≤
      (Fintype.card V : ℝ) * i₀ * Real.exp
        ((β * (((maxEdgeSize H : ℝ) - 1 - c) / ((maxEdgeSize H : ℝ) - 1)) *
          largestEigenvalue (cooccurrenceMatrix_isHermitian H) - δ) * t) :=
  sisGenerator_decay_of_edge_bound H hβ hδ
    (div_nonneg (sub_nonneg.mpr hc_lt.le) (by linarith)) (fun r _ ↦ hingeContagion_nonneg c r)
    (hinge_edge_bound H hc_pos hc_lt) hi₀ hΛ hbdd ht

/-- Asymptotic exponential extinction for hinge collective contagion when `0 < c < e_max - 1` and
`λ(W) < ((e_max - 1) / (e_max - 1 - c)) * (δ / β)` (Theorem 9.2). -/
theorem collective_contagion_hinge_tendsto {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hc_pos : 0 < c)
    (hc_lt : c < (maxEdgeSize H : ℝ) - 1)
    (hsub : largestEigenvalue (cooccurrenceMatrix_isHermitian H) <
      (((maxEdgeSize H : ℝ) - 1) / ((maxEdgeSize H : ℝ) - 1 - c)) * (δ / β))
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ (hingeContagion c)) x ≤ Λ) :
    Tendsto (fun t ↦ (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H β δ (hingeContagion c)) Λ t p)})
      atTop (𝓝 0) :=
  tendsto_zero_of_exp_bound (fun _ ↦ measureReal_nonneg)
    (sub_neg.mpr (mul_div_mul_lt_of_lt_div hβ (sub_pos.mpr hc_lt) (by linarith) hsub))
    fun _ ht ↦ collective_contagion_hinge_decay H hβ.le hδ hc_pos hc_lt hi₀ hΛ hbdd ht

/-- Expected extinction time bound for hinge collective contagion when `0 < c < e_max - 1` and
`λ(W) < ((e_max - 1) / (e_max - 1 - c)) * (δ / β)` (Theorem 9.2). -/
theorem collective_contagion_hinge_expected_extinctionTime
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hc_pos : 0 < c)
    (hc_lt : c < (maxEdgeSize H : ℝ) - 1)
    (hsub : largestEigenvalue (cooccurrenceMatrix_isHermitian H) <
      (((maxEdgeSize H : ℝ) - 1) / ((maxEdgeSize H : ℝ) - 1 - c)) * (δ / β))
    {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ (hingeContagion c)) x ≤ Λ) :
    (∫⁻ p, extinctionTime (sisGenerator H β δ (hingeContagion c)) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ) ≠ ⊤ ∧
    (∫⁻ p, extinctionTime (sisGenerator H β δ (hingeContagion c)) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ).toReal ≤
      (Real.log (Fintype.card V : ℝ) + 1) /
        (δ - β * (((maxEdgeSize H : ℝ) - 1 - c) / ((maxEdgeSize H : ℝ) - 1)) *
          largestEigenvalue (cooccurrenceMatrix_isHermitian H)) :=
  sisGenerator_expected_extinctionTime_of_edge_bound H hβ.le hδ
    (div_nonneg (sub_nonneg.mpr hc_lt.le) (by linarith)) (hingeContagion_zero hc_pos)
    (fun r _ ↦ hingeContagion_nonneg c r) (hinge_edge_bound H hc_pos hc_lt)
    (mul_div_mul_lt_of_lt_div hβ (sub_pos.mpr hc_lt) (by linarith) hsub) hi₀ hΛ hbdd

/-- Complementary threshold regime `c ≥ e_max - 1` (`c > 0`) for hinge collective contagion:
every susceptible node has zero infection rate, so the non-extinction probability decays at rate
`δ` and the expected extinction time is bounded by `(log n + 1) / δ`. -/
theorem collective_contagion_hinge_decay_of_ge_maxEdgeSize_sub_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ c : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hc_pos : 0 < c)
    (hc_ge : (maxEdgeSize H : ℝ) - 1 ≤ c) {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ (hingeContagion c)) x ≤ Λ)
    {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H β δ (hingeContagion c)) Λ t p)} ≤
      (Fintype.card V : ℝ) * i₀ * Real.exp (-δ * t) ∧
    (∫⁻ p, extinctionTime (sisGenerator H β δ (hingeContagion c)) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ) ≠ ⊤ ∧
    (∫⁻ p, extinctionTime (sisGenerator H β δ (hingeContagion c)) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ).toReal ≤
      (Real.log (Fintype.card V : ℝ) + 1) / δ := by
  have hbound : ∀ (x : V → Bool) (i : V), x i = false → ∀ h : H.edgeSet, i ∈ (h : Set V) →
      hingeContagion c (∑ j : V, stateIndicator x j * incidenceMatrix H j h) ≤
        0 * (∑ j : V, stateIndicator x j * incidenceMatrix H j h) := fun x i hxi h hih ↦ by
    rw [hingeContagion_eq_zero_of_le ((susceptible_edge_load_le H x hxi hih).trans hc_ge),
      zero_mul]
  have hdec := sisGenerator_decay_of_edge_bound H hβ hδ le_rfl
    (fun r _ ↦ hingeContagion_nonneg c r) hbound hi₀ hΛ hbdd ht
  have hext := sisGenerator_expected_extinctionTime_of_edge_bound H hβ hδ le_rfl
    (hingeContagion_zero hc_pos) (fun r _ ↦ hingeContagion_nonneg c r) hbound
    (by simpa using hδ) hi₀ hΛ hbdd
  refine ⟨by simpa using hdec, hext.1, by simpa using hext.2⟩

end Papers.arxiv_2103_07319
