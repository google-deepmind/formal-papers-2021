module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01875.Optimization
public import Papers.arxiv_2106_01875.SelfAveraging

import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Cliques in Geometric Inhomogeneous Random Graphs: Section 3 Discrepancies (`arxiv-2106.01875`)

This module formalizes compiling counterexamples and sharpness disproofs under standard Lean axioms
establishing the necessity of the threshold repairs in `LowerBound.lean` and `SelfAveraging.lean`
for Section 3 of `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*,
R. Michielan, C. Stegehuis), while satisfying all remaining original hypotheses ($d > 0$,
$w_0 > 0$, $\tau \in (2, 3)$, $\gamma > 1$, $k \ge 3$, $\varepsilon \in (0, 1)$, $\alpha_i \ge 0$,
$\beta_i^{(h)} \le 0$):

1. **Discrepancy 1a — Necessity and sharpness of $\varepsilon < 1 / 2$**: when
   $\varepsilon \ge 1 / 2$ and some distance exponent satisfies $\beta_i^{(h)} = 0$ (which holds for
   $\boldsymbol{\beta}^*$ throughout the non-geometric regime $k > 2 / (3 - \tau)$), the circle
   distance constraint $\|x_i^{(h)} - x_1^{(h)}\| \in [\varepsilon, 1 / \varepsilon]$ has Haar
   measure zero on $\mathbb{T}^1$ (a singleton at $\varepsilon = 1 / 2$ and empty for
   $\varepsilon > 1 / 2$), so $N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)}) = 0$ almost surely
   for every $n \in \mathbb{N}$.
2. **Discrepancy 1b — Necessity and sharpness of $\varepsilon w_0 < 1$**: even when
   $0 < \varepsilon < 1 / 2$, if $\varepsilon w_0 \ge 1$ and some weight exponent satisfies
   $\alpha_i = 0$ (which holds for $\boldsymbol{\alpha}^*$ throughout the geometric regime
   $k < 2 / (3 - \tau)$), the weight interval $[\varepsilon, 1 / \varepsilon] \subseteq (-\infty,
   w_0]$ has Pareto measure zero, so $N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)}) = 0$ almost
   surely for every $n \in \mathbb{N}$.
3. **Discrepancy 2 — Dependence of $c > 0$ on $\varepsilon$**: even on the valid open regime
   $0 < \varepsilon < \min(1 / 2, 1 / w_0)$, in the non-geometric regime $k > 2 / (3 - \tau)$ with
   $w_0 \le 2$, the rescaled expectation
   $\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})] / n^{f(\alpha^*, \beta^*)}$
   is bounded by $K (1 - 2\varepsilon) \to 0$ as $\varepsilon \uparrow 1 / 2$, so no single $c > 0$
   independent of $\varepsilon$ can make
   $\mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) / n^{f(\alpha^*, \beta^*)}
   \le c) \to 0$ for all admissible $\varepsilon$.

## Main declarations

* **Discrepancy 1a ($\varepsilon \ge 1 / 2$ vanishing and disproof)**:
  `girgLocalizedCliqueCount_integral_eq_zero_of_half_le_eps`,
  `girgLocalizedCliqueCount_prob_le_eq_one_of_half_le_eps`,
  `girgLocalizedCliqueCount_opt_ng_vanish_of_half_le_eps`,
  `disproof_thm_lowerbound_of_half_le_eps`.
* **Discrepancy 1b ($\varepsilon w_0 \ge 1$ vanishing and disproof)**:
  `girgLocalizedCliqueCount_integral_eq_zero_of_one_le_eps_mul_w0`,
  `girgLocalizedCliqueCount_prob_le_eq_one_of_one_le_eps_mul_w0`,
  `girgLocalizedCliqueCount_opt_g_vanish_of_one_le_eps_mul_w0`,
  `disproof_thm_lowerbound_of_one_le_eps_mul_w0`.
* **Discrepancy 2 ($\varepsilon$-dependence of $c > 0$ disproof)**:
  `disproof_thm_lowerbound_prob_eps_independent`,
  `disproof_thm_lowerbound_prob_eps_independent_example`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``(i), ``, ``,
  `` (necessity of $\varepsilon < 1 / 2$):
  `girgLocalizedCliqueCount_integral_eq_zero_of_half_le_eps`,
  `girgLocalizedCliqueCount_prob_le_eq_one_of_half_le_eps`,
  `girgLocalizedCliqueCount_opt_ng_vanish_of_half_le_eps`,
  `disproof_thm_lowerbound_of_half_le_eps`.
- ``(i), ``, ``,
  `` (necessity of $\varepsilon w_0 < 1$):
  `girgLocalizedCliqueCount_integral_eq_zero_of_one_le_eps_mul_w0`,
  `girgLocalizedCliqueCount_prob_le_eq_one_of_one_le_eps_mul_w0`,
  `girgLocalizedCliqueCount_opt_g_vanish_of_one_le_eps_mul_w0`,
  `disproof_thm_lowerbound_of_one_le_eps_mul_w0`.
- ``(ii), `` (dependence of $c$ on $\varepsilon$):
  `disproof_thm_lowerbound_prob_eps_independent`,
  `disproof_thm_lowerbound_prob_eps_independent_example`.

## Formalization Notes

1. **Upper thresholds $\varepsilon < 1 / 2$ and $\varepsilon w_0 < 1$ in
   `` and ``**: proved sharp via
   `disproof_thm_lowerbound_of_half_le_eps` (at $d = 1$, $k = 3$, $w_0 = 1$, $\tau = 21 / 10$,
   $\gamma = 2$, for all $\varepsilon \in [1 / 2, 1)$) and
   `disproof_thm_lowerbound_of_one_le_eps_mul_w0` (at $d = 1$, $k = 3$, $w_0 = 4$,
   $\tau = 27 / 10$, $\gamma = 2$, for all $\varepsilon \in [1 / 4, 1 / 2)$).
2. **Dependence of $c > 0$ on $\varepsilon$ in ``**: established on the
   repaired open domain $0 < \varepsilon < \min(1 / 2, 1 / w_0)$ via
   `disproof_thm_lowerbound_prob_eps_independent` and
   `disproof_thm_lowerbound_prob_eps_independent_example`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Shared Circle Haar, Coordinate Difference, and Null-Attribute Helpers -/

private lemma unitAddCircle_volume_real_norm_ge_le {ε : ℝ} (hε₀ : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) :
    (volume : Measure UnitAddCircle).real {u : UnitAddCircle | ε ≤ ‖u‖} ≤ 1 - 2 * ε := by
  have hsub : {u : UnitAddCircle | ε ≤ ‖u‖} ⊆
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc ε (1 - ε) := fun u hu ↦ by
    have huniv : u ∈ (((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (0 + 1)) := by
      rw [AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (0 : ℝ)]; trivial
    obtain ⟨x, hx, rfl⟩ := huniv
    rw [zero_add] at hx
    rw [Set.mem_ofPred_eq,
      show ‖(x : UnitAddCircle)‖ = ‖(x : UnitAddCircle) - ((0 : ℝ) : UnitAddCircle)‖ by simp,
      unitAddCircle_norm_sub_eq_min hx ⟨le_rfl, zero_le_one⟩, sub_zero, abs_of_nonneg hx.1,
      le_min_iff] at hu
    exact ⟨x, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
  refine (measureReal_mono hsub).trans_eq ?_
  rw [unitAddCircle_volume_real_image_Icc ⟨hε₀, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)]
  ring

private lemma measurePreserving_sub_right_unitAddCircle (u₀ : UnitAddCircle) :
    MeasurePreserving (fun u : UnitAddCircle ↦ u - u₀) volume volume := by
  have heq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [heq]; exact measurePreserving_sub_right AddCircle.haarAddCircle u₀

private lemma measurePreserving_coord_sub {d k : ℕ} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂)
    (h₀ : Fin d) :
    MeasurePreserving
      (fun x : Fin k → UnitAddTorus (Fin d) ↦ x i₁ h₀ - x i₂ h₀)
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d))))
      (volume : Measure UnitAddCircle) := by
  let T := UnitAddTorus (Fin d)
  let _ : IsProbabilityMeasure (volume : Measure T) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have heval_h₀ : MeasurePreserving (Function.eval h₀) (volume : Measure T)
      (volume : Measure UnitAddCircle) := by
    rw [volume_pi]; exact measurePreserving_eval (fun _ : Fin d ↦ volume) h₀
  have hmeas : Measurable (fun x : Fin k → T ↦ x i₁ h₀ - x i₂ h₀) :=
    measurable_sub.comp (((measurable_pi_apply h₀).comp (measurable_pi_apply i₁)).prodMk
      ((measurable_pi_apply h₀).comp (measurable_pi_apply i₂)))
  refine ⟨hmeas, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hmeas hS]
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ T) (· = i₂)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin k ↦ (volume : Measure T))
    (· = i₂)
  let i₁' : {j : Fin k // ¬ j = i₂} := ⟨i₁, hne⟩
  let i₂' : {j : Fin k // j = i₂} := ⟨i₂, rfl⟩
  let B : Set (({j : Fin k // j = i₂} → T) × ({j : Fin k // ¬ j = i₂} → T)) :=
    {p | p.2 i₁' h₀ - p.1 i₂' h₀ ∈ S}
  have hB : MeasurableSet B := hS.preimage
    (measurable_sub.comp
      ((((measurable_pi_apply (X := fun _ : Fin d ↦ UnitAddCircle) h₀).comp
        (measurable_pi_apply (X := fun _ : {j : Fin k // ¬ j = i₂} ↦ T) i₁')).comp
          measurable_snd).prodMk
        (((measurable_pi_apply (X := fun _ : Fin d ↦ UnitAddCircle) h₀).comp
          (measurable_pi_apply (X := fun _ : {j : Fin k // j = i₂} ↦ T) i₂')).comp
            measurable_fst)))
  have hpre : (fun x : Fin k → T ↦ x i₁ h₀ - x i₂ h₀) ⁻¹' S = e ⁻¹' B := by
    ext x; simp [B, i₁', i₂', e, MeasurableEquiv.piEquivPiSubtypeProd]
  rw [hpre, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply hB]
  have hslice : ∀ p₁ : {j : Fin k // j = i₂} → T,
      (Measure.pi fun _ : {j : Fin k // ¬ j = i₂} ↦ (volume : Measure T)) (Prod.mk p₁ ⁻¹' B) =
        (volume : Measure UnitAddCircle) S := fun p₁ ↦ by
    have hmp_slice : MeasurePreserving
        (fun p₂ : {j : Fin k // ¬ j = i₂} → T ↦ p₂ i₁' h₀ - p₁ i₂' h₀)
        (Measure.pi fun _ : {j : Fin k // ¬ j = i₂} ↦ (volume : Measure T))
        (volume : Measure UnitAddCircle) :=
      ((measurePreserving_sub_right_unitAddCircle (p₁ i₂' h₀)).comp heval_h₀).comp
        (measurePreserving_eval (fun _ : {j : Fin k // ¬ j = i₂} ↦ (volume : Measure T)) i₁')
    exact hmp_slice.measure_preimage hS.nullMeasurableSet
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

private lemma girgTupleCliqueCount_integral_eq_zero_of_null {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) (γ : ℝ) (n : ℕ) {k : ℕ} {S : Set (GirgAttrSpace d k)}
    (hS : MeasurableSet S) (hS₀ : girgAttrMeasure d w₀ τ k S = 0) :
    ∫ ω, girgTupleCliqueCount S ω ∂girgMeasure d w₀ τ γ n = 0 := by
  rw [integral_girgTupleCliqueCount hw₀ hτ₁ γ hS, Measure.restrict_eq_zero.mpr hS₀,
    integral_zero_measure, mul_zero]

private lemma girgTupleCliqueCount_prob_le_eq_one_of_null {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) (γ : ℝ) (n : ℕ) {k : ℕ} {S : Set (GirgAttrSpace d k)}
    (hS : MeasurableSet S) (hS₀ : girgAttrMeasure d w₀ τ k S = 0) (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (girgMeasure d w₀ τ γ n).real {ω | girgTupleCliqueCount S ω / a ≤ c} = 1 := by
  let μ := girgMeasure d w₀ τ γ n
  let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
  have hint : Integrable (girgTupleCliqueCount S) μ :=
    (memLp_girgTupleCliqueCount hS μ).integrable one_le_two
  have hint0 := girgTupleCliqueCount_integral_eq_zero_of_null hw₀ hτ₁ γ n hS hS₀
  have hae : girgTupleCliqueCount S =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (girgTupleCliqueCount_nonneg S) hint).mp hint0
  have hae_le : ∀ᵐ ω ∂μ, girgTupleCliqueCount S ω / a ≤ c := by
    filter_upwards [hae] with ω hω
    rw [Pi.zero_apply] at hω
    rw [hω, zero_div]; exact hc
  set E : Set (GirgSampleSpace d n) := {ω | girgTupleCliqueCount S ω / a ≤ c}
  have hE : MeasurableSet E :=
    measurableSet_Iic.preimage ((measurable_girgTupleCliqueCount hS).div_const a)
  have hcompl_zero : μ.real Eᶜ = 0 := by
    have hEc : Eᶜ = {ω | ¬ girgTupleCliqueCount S ω / a ≤ c} := rfl
    rw [measureReal_def, hEc, ae_iff.mp hae_le, ENNReal.toReal_zero]
  linarith [probReal_compl_eq_one_sub (μ := μ) hE]

private lemma disproof_triple_of_vanish {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₁ : 1 < τ)
    (γ : ℝ) {k : ℕ} {ε : ℝ} {α : Fin k → ℝ} {β : {i : Fin k // 0 < i.1} → Fin d → ℝ}
    (hS₀ : ∀ n : ℕ, girgAttrMeasure d w₀ τ k (girgLocalizedTupleSet d w₀ τ n k ε α β) = 0) :
    (¬ ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ girgExponent d τ γ k α β ≤
        ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε α β ω ∂girgMeasure d w₀ τ γ n) ∧
    (∀ n : ℕ, ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε α β ω ∂girgMeasure d w₀ τ γ n = 0) ∧
    (¬ ∃ c > 0, Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure d w₀ τ γ n).real
        {ω | girgLocalizedCliqueCount d w₀ τ n k ε α β ω /
          (n : ℝ) ^ girgExponent d τ γ k α β ≤ c})
      Filter.atTop (nhds 0)) := by
  have hint0 : ∀ n : ℕ,
      ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε α β ω ∂girgMeasure d w₀ τ γ n = 0 := fun n ↦ by
    simp_rw [girgLocalizedCliqueCount_def]
    exact girgTupleCliqueCount_integral_eq_zero_of_null hw₀ hτ₁ γ n
      (measurableSet_girgLocalizedTupleSet ..) (hS₀ n)
  refine ⟨?_, hint0, ?_⟩
  · rintro ⟨c, hc_pos, hev⟩
    obtain ⟨n, hn₁, hn_le⟩ := (eventually_ge_atTop (1 : ℕ) |>.and hev).exists
    rw [hint0 n] at hn_le
    linarith [mul_pos hc_pos
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₁) (girgExponent d τ γ k α β))]
  · rintro ⟨c, hc_pos, htend⟩
    have hprob1 : ∀ n : ℕ, (girgMeasure d w₀ τ γ n).real
        {ω | girgLocalizedCliqueCount d w₀ τ n k ε α β ω /
          (n : ℝ) ^ girgExponent d τ γ k α β ≤ c} = 1 := fun n ↦ by
      simp_rw [girgLocalizedCliqueCount_def]
      exact girgTupleCliqueCount_prob_le_eq_one_of_null hw₀ hτ₁ γ n
        (measurableSet_girgLocalizedTupleSet ..) (hS₀ n) _ hc_pos.le
    simp_rw [hprob1] at htend
    linarith [tendsto_nhds_unique htend tendsto_const_nhds]

/-! ### 2. Erratum 1a: Necessity and Sharpness of $\varepsilon < 1 / 2$ -/

private lemma girgAttrMeasure_localizedTupleSet_eq_zero_of_half_le_eps {d : ℕ} (w₀ τ : ℝ)
    (n : ℕ) {k : ℕ} {ε : ℝ} (hε : 1 / 2 ≤ ε) (α : Fin k → ℝ)
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ₀ : ∃ i h, β i h = 0) :
    girgAttrMeasure d w₀ τ k (girgLocalizedTupleSet d w₀ τ n k ε α β) = 0 := by
  obtain ⟨i₀, h₀, hβ⟩ := hβ₀
  let z₀ : Fin k := ⟨0, Nat.zero_lt_of_lt i₀.1.2⟩
  have hne : i₀.1 ≠ z₀ := fun heq ↦ i₀.2.ne' (congrArg Fin.val heq)
  set C : Set UnitAddCircle := {u : UnitAddCircle | 1 / 2 ≤ ‖u‖}
  have hC_meas : MeasurableSet C := measurableSet_Ici.preimage continuous_norm.measurable
  have hC_real_zero : (volume : Measure UnitAddCircle).real C = 0 := by
    have hle := unitAddCircle_volume_real_norm_ge_le (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    linarith [measureReal_nonneg (μ := (volume : Measure UnitAddCircle)) (s := C)]
  have hC_zero : (volume : Measure UnitAddCircle) C = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hC_real_zero
    exact hC_real_zero.resolve_right (measure_ne_top _ _)
  set X₀ : Set (Fin k → UnitAddTorus (Fin d)) :=
    (fun x : Fin k → UnitAddTorus (Fin d) ↦ x i₀.1 h₀ - x z₀ h₀) ⁻¹' C
  have hX₀_zero :
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))) X₀ = 0 := by
    rw [(measurePreserving_coord_sub hne h₀).measure_preimage hC_meas.nullMeasurableSet, hC_zero]
  have hsub : girgLocalizedTupleSet d w₀ τ n k ε α β ⊆ Set.univ ×ˢ X₀ := fun wx hwx ↦ by
    refine ⟨trivial, ?_⟩
    have hmem := (mem_girgLocalizedTupleSet.mp hwx).2 i₀ h₀
    rw [hβ, girgScaleInterval_def, Real.rpow_zero, mul_one] at hmem
    exact hε.trans hmem.1
  refine measure_mono_null hsub ?_
  rw [girgAttrMeasure_def, Measure.prod_prod, hX₀_zero, mul_zero]

/-- When $\varepsilon \ge 1 / 2$ and at least one distance exponent vanishes ($\beta_i^{(h)} = 0$),
the expected localized $k$-clique count $\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha,
\beta)})]$ vanishes identically for every $n \in \mathbb{N}$ whenever $w_0 > 0$ and $\tau > 1$. -/
theorem girgLocalizedCliqueCount_integral_eq_zero_of_half_le_eps {d : ℕ} {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (γ : ℝ) (n : ℕ) {k : ℕ} {ε : ℝ} (hε : 1 / 2 ≤ ε)
    (α : Fin k → ℝ) {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ₀ : ∃ i h, β i h = 0) :
    ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε α β ω ∂girgMeasure d w₀ τ γ n = 0 := by
  simp_rw [girgLocalizedCliqueCount_def]
  exact girgTupleCliqueCount_integral_eq_zero_of_null hw₀ hτ₁ γ n
    (measurableSet_girgLocalizedTupleSet ..)
    (girgAttrMeasure_localizedTupleSet_eq_zero_of_half_le_eps w₀ τ n hε α hβ₀)

/-- When $\varepsilon \ge 1 / 2$ and at least one distance exponent vanishes ($\beta_i^{(h)} = 0$),
the rescaled localized $k$-clique count $N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)}) /
n^{f(\alpha, \beta)}$ is bounded by $c$ with probability $1$ for every $n \in \mathbb{N}$ and
$c \ge 0$ whenever $w_0 > 0$ and $\tau > 1$. -/
theorem girgLocalizedCliqueCount_prob_le_eq_one_of_half_le_eps {d : ℕ} {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (γ : ℝ) (n : ℕ) {k : ℕ} {ε : ℝ} (hε : 1 / 2 ≤ ε)
    (α : Fin k → ℝ) {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ₀ : ∃ i h, β i h = 0)
    {c : ℝ} (hc : 0 ≤ c) :
    (girgMeasure d w₀ τ γ n).real
      {ω | girgLocalizedCliqueCount d w₀ τ n k ε α β ω /
        (n : ℝ) ^ girgExponent d τ γ k α β ≤ c} = 1 := by
  simp_rw [girgLocalizedCliqueCount_def]
  exact girgTupleCliqueCount_prob_le_eq_one_of_null hw₀ hτ₁ γ n
    (measurableSet_girgLocalizedTupleSet ..)
    (girgAttrMeasure_localizedTupleSet_eq_zero_of_half_le_eps w₀ τ n hε α hβ₀) _ hc

private lemma exists_girgOptBeta_eq_zero {d : ℕ} (hd : 0 < d) {τ : ℝ} {k : ℕ} (hk₂ : 2 ≤ k)
    (hk : (k : ℝ) > 2 / (3 - τ)) :
    ∃ (i : {i : Fin k // 0 < i.1}) (h : Fin d), girgOptBeta d τ k i h = 0 := by
  refine ⟨⟨⟨1, hk₂⟩, Nat.zero_lt_one⟩, ⟨0, hd⟩, ?_⟩
  rw [girgOptBeta_def]; dsimp only
  rw [girgOptBetaScalar_def, ite_eq_left_iff.mpr fun hn ↦ (hn hk).elim]

/-- In the non-geometric regime $k > 2 / (3 - \tau)$ with $d > 0$, $w_0 > 0$, $\tau > 1$, and
$k \ge 2$, whenever $\varepsilon \ge 1 / 2$ the optimal localized $k$-clique count
$N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})$ has zero expectation for every
$n \in \mathbb{N}$ and satisfies
$\mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) / n^{f(\alpha^*, \beta^*)} \le c)
= 1$ for every $n \in \mathbb{N}$ and $c \ge 0$. -/
theorem girgLocalizedCliqueCount_opt_ng_vanish_of_half_le_eps {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (γ : ℝ) {k : ℕ} (hk₂ : 2 ≤ k)
    (hk : (k : ℝ) > 2 / (3 - τ)) {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    (∀ n : ℕ, ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω
      ∂girgMeasure d w₀ τ γ n = 0) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 ≤ c → (girgMeasure d w₀ τ γ n).real
      {ω | girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
        (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) ≤ c} = 1) := by
  have hβ₀ := exists_girgOptBeta_eq_zero hd hk₂ hk
  exact ⟨fun n ↦ girgLocalizedCliqueCount_integral_eq_zero_of_half_le_eps hw₀ hτ₁ γ n hε _ hβ₀,
    fun n _ hc ↦ girgLocalizedCliqueCount_prob_le_eq_one_of_half_le_eps hw₀ hτ₁ γ n hε _ hβ₀ hc⟩

/-- Concrete disproof at $(d, k, w_0, \tau, \gamma) = (1, 3, 1, 21 / 10, 2)$ showing that for
every $\varepsilon \in [1 / 2, 1)$ (all satisfying the unamended $\varepsilon \in (0, 1)$
hypothesis), the asymptotic $\Omega(n^{f(\alpha^*, \beta^*)})$ expectation lower bound fails, the
self-averaging denominator $\mathbb{E}[N(\mathcal{K}_3, M_\varepsilon^{(\alpha^*, \beta^*)})]$
vanishes identically for all $n \in \mathbb{N}$, and the probabilistic lower bound fails for every
$c > 0$. -/
theorem disproof_thm_lowerbound_of_half_le_eps {ε : ℝ} (hε : ε ∈ Set.Ico (1 / 2) 1) :
    (¬ ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ girgExponent 1 (21 / 10) 2 3
          (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ≤
        ∫ ω, girgLocalizedCliqueCount 1 1 (21 / 10) n 3 ε
          (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ω
          ∂girgMeasure 1 1 (21 / 10) 2 n) ∧
    (∀ n : ℕ, ∫ ω, girgLocalizedCliqueCount 1 1 (21 / 10) n 3 ε
        (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ω
        ∂girgMeasure 1 1 (21 / 10) 2 n = 0) ∧
    (¬ ∃ c > 0, Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure 1 1 (21 / 10) 2 n).real
        {ω | girgLocalizedCliqueCount 1 1 (21 / 10) n 3 ε
            (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ω /
          (n : ℝ) ^ girgExponent 1 (21 / 10) 2 3
            (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ≤ c})
      Filter.atTop (nhds 0)) := by
  have hk : ((3 : ℕ) : ℝ) > 2 / (3 - 21 / 10) :=
    girgNonGeom_of_lt_seven_thirds (by norm_num) le_rfl
  exact disproof_triple_of_vanish zero_lt_one (by norm_num) 2 fun n ↦
    girgAttrMeasure_localizedTupleSet_eq_zero_of_half_le_eps 1 (21 / 10) n hε.1 _
      (exists_girgOptBeta_eq_zero Nat.zero_lt_one (by decide) hk)

/-! ### 3. Erratum 1b: Necessity and Sharpness of $\varepsilon w_0 < 1$ -/

private lemma paretoMeasure_girgScaleInterval_zero_eq_zero {w₀ τ ε : ℝ} (hw₀ : 0 < w₀)
    (hτ₁ : 1 < τ) (n : ℕ) (hε₀ : 0 < ε) (hεw₀ : 1 ≤ ε * w₀) :
    paretoMeasure w₀ (τ - 1) (girgScaleInterval w₀ τ n ε 0) = 0 := by
  have hr : 0 < τ - 1 := sub_pos.mpr hτ₁
  let _ := isProbabilityMeasure_paretoMeasure hw₀ hr
  have hinv_le : 1 / ε ≤ w₀ := (div_le_iff₀' hε₀).mpr hεw₀
  have hsub : girgScaleInterval w₀ τ n ε 0 ⊆ Set.Iic w₀ := fun x hx ↦ by
    rw [girgScaleInterval_def, Real.rpow_zero, mul_one] at hx
    exact hx.2.trans hinv_le
  have hreal0 : (paretoMeasure w₀ (τ - 1)).real (Set.Iic w₀) = 0 := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq hw₀ hr w₀,
      ite_eq_right_iff.mpr fun h ↦ (lt_irrefl w₀ h).elim, div_self hw₀.ne', Real.one_rpow,
      sub_self]
  have hIic0 : paretoMeasure w₀ (τ - 1) (Set.Iic w₀) = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top _ _)
  exact measure_mono_null hsub hIic0

private lemma girgAttrMeasure_localizedTupleSet_eq_zero_of_one_le_eps_mul_w0 {d : ℕ}
    {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (n : ℕ) {k : ℕ} {ε : ℝ} (hε₀ : 0 < ε)
    (hεw₀ : 1 ≤ ε * w₀) {α : Fin k → ℝ} (hα₀ : ∃ i, α i = 0)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) :
    girgAttrMeasure d w₀ τ k (girgLocalizedTupleSet d w₀ τ n k ε α β) = 0 := by
  obtain ⟨i₀, hα⟩ := hα₀
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  set W₀ : Set (Fin k → ℝ) := (Function.eval i₀) ⁻¹' girgScaleInterval w₀ τ n ε 0
  have hmp := measurePreserving_eval (fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1)) i₀
  have hW₀_zero : (Measure.pi fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1)) W₀ = 0 := by
    rw [hmp.measure_preimage (measurableSet_girgScaleInterval w₀ τ n ε 0).nullMeasurableSet,
      paretoMeasure_girgScaleInterval_zero_eq_zero hw₀ hτ₁ n hε₀ hεw₀]
  have hsub : girgLocalizedTupleSet d w₀ τ n k ε α β ⊆ W₀ ×ˢ Set.univ := fun wx hwx ↦ by
    refine ⟨?_, trivial⟩
    have hmem := (mem_girgLocalizedTupleSet.mp hwx).1 i₀
    rwa [hα] at hmem
  refine measure_mono_null hsub ?_
  rw [girgAttrMeasure_def, Measure.prod_prod, hW₀_zero, zero_mul]

/-- When $w_0 > 0$, $\tau > 1$, $\varepsilon > 0$, $\varepsilon w_0 \ge 1$, and at least one weight
exponent vanishes ($\alpha_i = 0$), the expected localized $k$-clique count
$\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)})]$ vanishes identically for every
$n \in \mathbb{N}$. -/
theorem girgLocalizedCliqueCount_integral_eq_zero_of_one_le_eps_mul_w0 {d : ℕ} {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (γ : ℝ) (n : ℕ) {k : ℕ} {ε : ℝ} (hε₀ : 0 < ε)
    (hεw₀ : 1 ≤ ε * w₀) {α : Fin k → ℝ} (hα₀ : ∃ i, α i = 0)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) :
    ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε α β ω ∂girgMeasure d w₀ τ γ n = 0 := by
  simp_rw [girgLocalizedCliqueCount_def]
  exact girgTupleCliqueCount_integral_eq_zero_of_null hw₀ hτ₁ γ n
    (measurableSet_girgLocalizedTupleSet ..)
    (girgAttrMeasure_localizedTupleSet_eq_zero_of_one_le_eps_mul_w0 hw₀ hτ₁ n hε₀ hεw₀ hα₀ β)

/-- When $w_0 > 0$, $\tau > 1$, $\varepsilon > 0$, $\varepsilon w_0 \ge 1$, and at least one weight
exponent vanishes ($\alpha_i = 0$), the rescaled localized $k$-clique count
$N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)}) / n^{f(\alpha, \beta)}$ is bounded by $c$ with
probability $1$ for every $n \in \mathbb{N}$ and $c \ge 0$. -/
theorem girgLocalizedCliqueCount_prob_le_eq_one_of_one_le_eps_mul_w0 {d : ℕ} {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (γ : ℝ) (n : ℕ) {k : ℕ} {ε : ℝ} (hε₀ : 0 < ε)
    (hεw₀ : 1 ≤ ε * w₀) {α : Fin k → ℝ} (hα₀ : ∃ i, α i = 0)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (girgMeasure d w₀ τ γ n).real
      {ω | girgLocalizedCliqueCount d w₀ τ n k ε α β ω /
        (n : ℝ) ^ girgExponent d τ γ k α β ≤ c} = 1 := by
  simp_rw [girgLocalizedCliqueCount_def]
  exact girgTupleCliqueCount_prob_le_eq_one_of_null hw₀ hτ₁ γ n
    (measurableSet_girgLocalizedTupleSet ..)
    (girgAttrMeasure_localizedTupleSet_eq_zero_of_one_le_eps_mul_w0 hw₀ hτ₁ n hε₀ hεw₀ hα₀ β) _ hc

private lemma exists_girgOptAlpha_eq_zero {τ : ℝ} {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    ∃ i : Fin k, girgOptAlpha τ k i = 0 := by
  refine ⟨⟨0, hk₁⟩, ?_⟩
  rw [girgOptAlpha_def]; dsimp only
  rw [girgOptAlphaScalar_def, ite_eq_right_iff.mpr fun hp ↦ (not_lt_of_gt hk hp).elim]

/-- In the geometric regime $k < 2 / (3 - \tau)$ with $w_0 > 0$, $\tau > 1$, and $k \ge 1$,
whenever $\varepsilon > 0$ and $\varepsilon w_0 \ge 1$ the optimal localized $k$-clique count
$N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)})$ has zero expectation for every
$n \in \mathbb{N}$ and satisfies
$\mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) / n^{f(\alpha^*, \beta^*)} \le c)
= 1$ for every $n \in \mathbb{N}$ and $c \ge 0$. -/
theorem girgLocalizedCliqueCount_opt_g_vanish_of_one_le_eps_mul_w0 (d : ℕ) {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₁ : 1 < τ) (γ : ℝ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) {ε : ℝ} (hε₀ : 0 < ε) (hεw₀ : 1 ≤ ε * w₀) :
    (∀ n : ℕ, ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω
      ∂girgMeasure d w₀ τ γ n = 0) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 ≤ c → (girgMeasure d w₀ τ γ n).real
      {ω | girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
        (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) ≤ c} = 1) := by
  have hα₀ := exists_girgOptAlpha_eq_zero hk₁ hk
  exact ⟨fun n ↦
      girgLocalizedCliqueCount_integral_eq_zero_of_one_le_eps_mul_w0 hw₀ hτ₁ γ n hε₀ hεw₀ hα₀ _,
    fun n _ hc ↦
      girgLocalizedCliqueCount_prob_le_eq_one_of_one_le_eps_mul_w0 hw₀ hτ₁ γ n hε₀ hεw₀ hα₀ _ hc⟩

/-- Concrete disproof at $(d, k, w_0, \tau, \gamma) = (1, 3, 4, 27 / 10, 2)$ showing that even when
$0 < \varepsilon < 1 / 2$, for every $\varepsilon \in [1 / 4, 1 / 2)$ (where
$\varepsilon w_0 \ge 1$) the asymptotic $\Omega(n^{f(\alpha^*, \beta^*)})$ expectation lower bound
fails, the self-averaging denominator
$\mathbb{E}[N(\mathcal{K}_3, M_\varepsilon^{(\alpha^*, \beta^*)})]$ vanishes identically for all
$n \in \mathbb{N}$, and the probabilistic lower bound fails for every $c > 0$. -/
theorem disproof_thm_lowerbound_of_one_le_eps_mul_w0 {ε : ℝ} (hε : ε ∈ Set.Ico (1 / 4) (1 / 2)) :
    (¬ ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ girgExponent 1 (27 / 10) 2 3
          (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ≤
        ∫ ω, girgLocalizedCliqueCount 1 4 (27 / 10) n 3 ε
          (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ω
          ∂girgMeasure 1 4 (27 / 10) 2 n) ∧
    (∀ n : ℕ, ∫ ω, girgLocalizedCliqueCount 1 4 (27 / 10) n 3 ε
        (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ω
        ∂girgMeasure 1 4 (27 / 10) 2 n = 0) ∧
    (¬ ∃ c > 0, Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure 1 4 (27 / 10) 2 n).real
        {ω | girgLocalizedCliqueCount 1 4 (27 / 10) n 3 ε
            (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ω /
          (n : ℝ) ^ girgExponent 1 (27 / 10) 2 3
            (girgOptAlpha (27 / 10) 3) (girgOptBeta 1 (27 / 10) 3) ≤ c})
      Filter.atTop (nhds 0)) := by
  have hk : ((3 : ℕ) : ℝ) < 2 / (3 - 27 / 10) := by norm_num
  have hε₀ : 0 < ε := by linarith [hε.1]
  have hεw₀ : 1 ≤ ε * 4 := by linarith [hε.1]
  exact disproof_triple_of_vanish (by norm_num) (by norm_num) 2 fun n ↦
    girgAttrMeasure_localizedTupleSet_eq_zero_of_one_le_eps_mul_w0 (by norm_num) (by norm_num) n
      hε₀ hεw₀ (exists_girgOptAlpha_eq_zero (by decide) hk) _

/-! ### 4. Erratum 2: Refutation of an $\varepsilon$-Independent Constant $c > 0$ -/

private lemma nat_choose_le_pow (n m : ℕ) : n.choose m ≤ n ^ m :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n m).symm.le.trans (Nat.descFactorial_le_pow n m))

private lemma girgAttrMeasure_real_localized_opt_ng_le {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) {k : ℕ} (hk₂ : 2 ≤ k) (hk : (k : ℝ) > 2 / (3 - τ)) :
    let Cw := (8 * w₀ / Real.sqrt (girgMean w₀ τ)) ^ (τ - 1)
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ε : ℝ, 1 / 4 ≤ ε → ε < 1 / 2 →
      (girgAttrMeasure d w₀ τ k).real
          (girgLocalizedTupleSet d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k)) ≤
        Cw ^ k * (n : ℝ) ^ ((1 - τ) * (k : ℝ) / 2) * (1 - 2 * ε) := by
  intro Cw
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hτ₁ : 1 < τ := by linarith
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ₁ k
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  have hsqrt_tend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hsqrt_tend.eventually_ge_atTop (8 * w₀ / Real.sqrt (girgMean w₀ τ))]
    with n hn₁ hn_scale ε hε_lo hε_half
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
  set a := (1 / 8 : ℝ) * Real.sqrt (girgMean w₀ τ * (n : ℝ))
  have ha_eq : a = ((1 / 8 : ℝ) * Real.sqrt (girgMean w₀ τ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [a]; rw [Real.sqrt_mul hμ.le, Real.sqrt_eq_rpow (n : ℝ)]; ring
  have hwa : w₀ ≤ a := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr hμ)).mp hn_scale
    rw [ha_eq]; linarith
  have hpw : (paretoMeasure w₀ (τ - 1)).real (Set.Ioi a) =
      Cw * (n : ℝ) ^ ((1 - τ) / 2) := by
    rw [paretoMeasure_real_Ioi a hw₀ hτ₁ hwa, ha_eq,
      show w₀ / ((1 / 8 : ℝ) * Real.sqrt (girgMean w₀ τ) * (n : ℝ) ^ (1 / 2 : ℝ)) =
        (8 * w₀ / Real.sqrt (girgMean w₀ τ)) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_mul hn_pos.le, show -(1 / 2 : ℝ) * (τ - 1) = (1 - τ) / 2 by ring]
  let i₁ : Fin k := ⟨1, hk₂⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let h₀ : Fin d := ⟨0, hd⟩
  have hne : i₁ ≠ i₀ := by simp [i₁, i₀]
  set W_ev : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Ioi a
  set C_ε : Set UnitAddCircle := {u : UnitAddCircle | ε ≤ ‖u‖}
  have hC_meas : MeasurableSet C_ε := measurableSet_Ici.preimage continuous_norm.measurable
  set X_ev : Set (Fin k → UnitAddTorus (Fin d)) :=
    (fun x : Fin k → UnitAddTorus (Fin d) ↦ x i₁ h₀ - x i₀ h₀) ⁻¹' C_ε
  have hsub : girgLocalizedTupleSet d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ⊆
      W_ev ×ˢ X_ev := fun wx hwx ↦ by
    obtain ⟨hw, hx⟩ := mem_girgLocalizedTupleSet.mp hwx
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · have hi := hw i
      rw [girgOptAlpha_def, girgOptAlphaScalar_def,
        ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim), girgScaleInterval_half] at hi
      exact (mul_lt_mul_of_pos_right (by linarith : (1 / 8 : ℝ) < ε)
        (Real.sqrt_pos.mpr (mul_pos hμ hn_pos))).trans_le hi.1
    · have hx1 := hx ⟨i₁, Nat.zero_lt_one⟩ h₀
      rw [girgOptBeta_def, girgOptBetaScalar_def,
        ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim), girgScaleInterval_def,
        Real.rpow_zero, mul_one] at hx1
      exact hx1.1
  have hW_real : (Measure.pi fun _ : Fin k ↦ paretoMeasure w₀ (τ - 1)).real W_ev =
      Cw ^ k * (n : ℝ) ^ ((1 - τ) * (k : ℝ) / 2) := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def, hpw, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul hn_pos.le]
    congr 2; ring
  have hX_real :
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))).real X_ev ≤
        1 - 2 * ε := by
    rw [measureReal_def,
      (measurePreserving_coord_sub hne h₀).measure_preimage hC_meas.nullMeasurableSet,
      ← measureReal_def]
    exact unitAddCircle_volume_real_norm_ge_le (by linarith) hε_half.le
  refine (measureReal_mono hsub).trans ?_
  rw [girgAttrMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hW_real]
  exact mul_le_mul_of_nonneg_left hX_real (by positivity)

private lemma rescaled_localized_opt_ng_integral_le {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (γ : ℝ) {k : ℕ} (hk₂ : 2 ≤ k) (hk : (k : ℝ) > 2 / (3 - τ)) :
    ∃ K > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ ε : ℝ, 1 / 4 ≤ ε → ε < 1 / 2 →
      ∫ ω, (girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
          (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k))
        ∂girgMeasure d w₀ τ γ n ≤ K * (1 - 2 * ε) := by
  have hμ : 0 < girgMean w₀ τ := girgMean_pos hw₀ hτ₂
  have hτ₁ : 1 < τ := by linarith
  set Cw := (8 * w₀ / Real.sqrt (girgMean w₀ τ)) ^ (τ - 1)
  have hCw_pos : 0 < Cw := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Cw ^ k, pow_pos hCw_pos k, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    girgAttrMeasure_real_localized_opt_ng_le hd hw₀ hτ₂ hk₂ hk] with n hn₁ hattr ε hε_lo hε_half
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ₁ k
  set M := girgLocalizedTupleSet d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k)
  have hM : MeasurableSet M := measurableSet_girgLocalizedTupleSet ..
  set f_opt := girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k)
  have hf_opt : f_opt = (3 - τ) * (k : ℝ) / 2 := girgExponent_opt_ng hd γ hk
  have hpow_pos : 0 < (n : ℝ) ^ f_opt := Real.rpow_pos_of_pos hn_pos _
  rw [integral_div]
  simp_rw [girgLocalizedCliqueCount_def]
  rw [integral_girgTupleCliqueCount hw₀ hτ₁ γ hM]
  set g : GirgAttrSpace d k → ℝ := fun wx ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖
  have hg_int : Integrable g (girgAttrMeasure d w₀ τ k) := by
    refine Integrable.of_bound (measurable_girgTupleProd γ _).aestronglyMeasurable 1
      (ae_of_all _ fun wx ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..) fun _ _ ↦ girgConnProb_le_one ..
  have hint_le : ∫ wx in M, g wx ∂girgAttrMeasure d w₀ τ k ≤ (girgAttrMeasure d w₀ τ k).real M := by
    rw [show (girgAttrMeasure d w₀ τ k).real M = ∫ _ in M, (1 : ℝ) ∂girgAttrMeasure d w₀ τ k by
      rw [setIntegral_const, smul_eq_mul, mul_one]]
    exact setIntegral_mono_on hg_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)) hM
      fun wx _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..)
        fun _ _ ↦ girgConnProb_le_one ..
  have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast nat_choose_le_pow n k
  have hnum_le : (n.choose k : ℝ) * ∫ wx in M, g wx ∂girgAttrMeasure d w₀ τ k ≤
      Cw ^ k * (1 - 2 * ε) * (n : ℝ) ^ f_opt := by
    calc (n.choose k : ℝ) * ∫ wx in M, g wx ∂girgAttrMeasure d w₀ τ k
        ≤ (n : ℝ) ^ (k : ℝ) * (Cw ^ k * (n : ℝ) ^ ((1 - τ) * (k : ℝ) / 2) * (1 - 2 * ε)) :=
          mul_le_mul hchoose_le (hint_le.trans (hattr ε hε_lo hε_half))
            (setIntegral_nonneg hM fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)
            (Real.rpow_nonneg hn_pos.le _)
      _ = Cw ^ k * (1 - 2 * ε) * ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ ((1 - τ) * (k : ℝ) / 2)) := by
          ring
      _ = Cw ^ k * (1 - 2 * ε) * (n : ℝ) ^ f_opt := by
          rw [← Real.rpow_add hn_pos, hf_opt]
          congr 2; ring
  exact (div_le_iff₀ hpow_pos).mpr hnum_le

/-- Refutation of an $\varepsilon$-independent constant $c > 0$ in the probabilistic localized
$k$-clique lower bound on the valid open interval $0 < \varepsilon < \min(1 / 2, 1 / w_0)$: for any
$d > 0$, $0 < w_0 \le 2$, $\tau \in (2, 3)$, $\gamma \in \mathbb{R}$, and $k > 2 / (3 - \tau)$,
no single constant $c > 0$ satisfies
$\mathbb{P}(N(\mathcal{K}_k, M_\varepsilon^{(\alpha^*, \beta^*)}) / n^{f(\alpha^*, \beta^*)} \le c)
\to 0$ simultaneously for all $\varepsilon$ with $0 < \varepsilon < 1 / 2$ and
$\varepsilon w_0 < 1$. -/
theorem disproof_thm_lowerbound_prob_eps_independent {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ}
    (hw₀ : 0 < w₀) (hw₀_le : w₀ ≤ 2) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (γ : ℝ) {k : ℕ}
    (hk : (k : ℝ) > 2 / (3 - τ)) :
    ¬ ∃ c > 0, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ε * w₀ < 1 → Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure d w₀ τ γ n).real
        {ω | girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
          (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) ≤ c})
      Filter.atTop (nhds 0) := by
  have hk₂ : 2 ≤ k := by
    have hprod : 2 < (k : ℝ) * (3 - τ) := (div_lt_iff₀ (sub_pos.mpr hτ₃)).mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      by_contra hle; push Not at hle
      nlinarith [sub_pos.mpr hτ₃]
    have hk_gt_two : (2 : ℝ) < (k : ℝ) := by nlinarith
    have hk_nat : 2 < k := by exact_mod_cast hk_gt_two
    omega
  have hτ₁ : 1 < τ := by linarith
  obtain ⟨K, hK_pos, hev⟩ := rescaled_localized_opt_ng_integral_le hd hw₀ hτ₂ γ hk₂ hk
  rintro ⟨c, hc_pos, hall⟩
  set ε : ℝ := max (1 / 4) (1 / 2 - c / (4 * K))
  have hε_lo : 1 / 4 ≤ ε := le_max_left _ _
  have hε₀ : 0 < ε := by linarith
  have hε_half : ε < 1 / 2 := max_lt (by norm_num) (sub_lt_self (1 / 2) (by positivity))
  have hε_w₀ : ε * w₀ < 1 := by nlinarith
  have hK_eps : K * (1 - 2 * ε) ≤ c / 2 := by
    have hge : 1 / 2 - c / (4 * K) ≤ ε := le_max_right _ _
    have heq : 1 - 2 * (1 / 2 - c / (4 * K)) = c / (2 * K) := by ring
    have h1 : 1 - 2 * ε ≤ c / (2 * K) := by linarith
    calc K * (1 - 2 * ε) ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
      _ = c / 2 := by field_simp [hK_pos.ne']
  have htend := hall ε hε₀ hε_half hε_w₀
  have hev_half : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ (girgMeasure d w₀ τ γ n).real
      {ω | girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω /
        (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) ≤ c} := by
    filter_upwards [hev] with n hn_int
    let μ := girgMeasure d w₀ τ γ n
    let _ := isProbabilityMeasure_girgMeasure (d := d) hw₀ hτ₁ γ n
    set M := girgLocalizedTupleSet d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k)
    have hM : MeasurableSet M := measurableSet_girgLocalizedTupleSet ..
    set a := (n : ℝ) ^ girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k)
    set Y : GirgSampleSpace d n → ℝ := fun ω ↦
      girgLocalizedCliqueCount d w₀ τ n k ε (girgOptAlpha τ k) (girgOptBeta d τ k) ω / a
    have hY_eq : Y = fun ω ↦ girgTupleCliqueCount M ω / a :=
      funext fun ω ↦ by dsimp only [Y]; rw [girgLocalizedCliqueCount_def]
    have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦ by
      rw [hY_eq]
      exact div_nonneg (girgTupleCliqueCount_nonneg M ω) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hY_int : Integrable Y μ := by
      rw [hY_eq]
      exact ((memLp_girgTupleCliqueCount hM μ).integrable one_le_two).div_const a
    have hE_meas : MeasurableSet {ω | Y ω ≤ c} := by
      rw [hY_eq]
      exact measurableSet_Iic.preimage ((measurable_girgTupleCliqueCount hM).div_const a)
    have hmarkov : c * μ.real {ω | c ≤ Y ω} ≤ c / 2 :=
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY_nn) hY_int c).trans
        ((hn_int ε hε_lo hε_half).trans hK_eps)
    have htail_le : μ.real {ω | c ≤ Y ω} ≤ 1 / 2 := by
      have hmul : c * μ.real {ω | c ≤ Y ω} ≤ c * (1 / 2) := by linarith
      exact le_of_mul_le_mul_left hmul hc_pos
    have hcompl_le : μ.real {ω | Y ω ≤ c}ᶜ ≤ μ.real {ω | c ≤ Y ω} :=
      measureReal_mono fun ω hω ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
        exact Set.mem_ofPred.mpr (le_of_lt (not_le.mp hω))
    linarith [probReal_compl_eq_one_sub (μ := μ) hE_meas]
  linarith [ge_of_tendsto htend hev_half]

/-- Concrete instantiation of `disproof_thm_lowerbound_prob_eps_independent` at
$(d, k, w_0, \tau, \gamma) = (1, 3, 1, 21 / 10, 2)$ refuting the existence of an
$\varepsilon$-independent constant $c > 0$ on $0 < \varepsilon < 1 / 2$. -/
theorem disproof_thm_lowerbound_prob_eps_independent_example :
    ¬ ∃ c > 0, ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ε * 1 < 1 → Filter.Tendsto
      (fun n : ℕ ↦ (girgMeasure 1 1 (21 / 10) 2 n).real
        {ω | girgLocalizedCliqueCount 1 1 (21 / 10) n 3 ε
            (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ω /
          (n : ℝ) ^ girgExponent 1 (21 / 10) 2 3
            (girgOptAlpha (21 / 10) 3) (girgOptBeta 1 (21 / 10) 3) ≤ c})
      Filter.atTop (nhds 0) :=
  disproof_thm_lowerbound_prob_eps_independent Nat.zero_lt_one zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) 2 (girgNonGeom_of_lt_seven_thirds (by norm_num) le_rfl)

end Papers.arxiv_2106_01875

end

end
