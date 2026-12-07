module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.FamilyEssInf
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2102_07464.MultistageProblem

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Papers.arxiv_2102_07464.ConditionalEssInf

/-!
# The Interchangeability Principle and Conditional Interchangeability

This module formalizes Section 2.3 (Proposition 2.7 and Proposition 2.8) of Paul Dommel and
Alois Pichler, *Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`),
proving the unconditional and conditional interchangeability principles in Bochner and extended
Lebesgue forms, the monotone-objective specialization, and sharpness counterexamples on a
Bernoulli probability space.

## Main declarations

- **Interchangeability principle (Bochner and Lebesgue)**: `integrable_familyEssInf_comp`,
  `interchangeability_le_integrable`, `interchangeability_le`,
  `interchangeability_eq_of_isDecomposable_of_measurable`,
  `interchangeability_eq_of_isDecomposable`, `interchangeability_lintegral_le`,
  `interchangeability_lintegral_eq_of_isDecomposable`, `interchangeability_lintegral_nonneg_le`,
  `interchangeability_lintegral_nonneg_eq_of_isDecomposable`.
- **Conditional interchangeability**: `condExp_familyEssInf_le`,
  `condExp_familyEssInf_eq_of_downwardDirected_ae`,
  `condExp_familyEssInf_eq_of_downwardDirected`, `condExp_familyEssInf_comp_le`,
  `condExp_familyEssInf_eq_of_isDecomposable`.
- **Monotone objective interchangeability**: `interchangeability_eq_of_monotone_exists_integrable`,
  `interchangeability_eq_of_monotone`, `interchangeability_lintegral_eq_of_monotone`.
- **Positive and sharpness witnesses**: `interchangeability_witness_bernoulli`,
  `interchangeability_strict_lt_of_const_policies`,
  `interchangeability_strict_lt_of_not_isDecomposable`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Section 2.3):

- Proposition 2.7 (Eq. (2.2)): `interchangeability_le`,
  `interchangeability_le_integrable`, `interchangeability_eq_of_isDecomposable`,
  `interchangeability_eq_of_isDecomposable_of_measurable`, `interchangeability_lintegral_le`,
  `interchangeability_lintegral_eq_of_isDecomposable`, `condExp_familyEssInf_le`,
  `condExp_familyEssInf_eq_of_isDecomposable`.
- Proposition (monotone objective interchangeability, lines 397–411):
  `interchangeability_eq_of_monotone_exists_integrable`, `interchangeability_eq_of_monotone`,
  `interchangeability_lintegral_eq_of_monotone`.

## Implementation notes

See `Papers/arxiv-2102.07464/README.md` (`## Formalization Notes`, Note 1) for the
$\sigma(\mathcal{U})$-measurability condition in Proposition 2.7.
-/

public section

namespace Papers.arxiv_2102_07464

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

section PrivateHelpers

private lemma abs_le_abs_add_abs_of_le_of_le {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    |y| ≤ |a| + |b| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -|a| ≤ a := neg_abs_le a
    have h2 : (0 : ℝ) ≤ |b| := abs_nonneg b
    linarith
  · have h1 : b ≤ |b| := le_abs_self b
    have h2 : (0 : ℝ) ≤ |a| := abs_nonneg a
    linarith

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s' ha ih =>
    by_cases hs' : s'.Nonempty
    · have heq : (fun x ↦ (insert a s').inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s'.inf' hs' (fun i ↦ f i x)) := by
        ext x
        exact Finset.inf'_insert hs' (fun i ↦ f i x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s')).min
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simpa using hf a (Finset.mem_singleton_self a)

private lemma measurable_comp_of_measurable {Ω : Type*} [MeasurableSpace Ω] {t d : ℕ}
    {X : Ω → Fin t → ℝ} (hX : Measurable X) {v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ}
    (hv : Measurable (Function.uncurry v)) {u : (Fin t → ℝ) → (Fin d → ℝ)} (hu : Measurable u) :
    Measurable (fun ω ↦ v (X ω) (u (X ω))) :=
  hv.comp (hX.prodMk (hu.comp hX))

private lemma aemeasurable_comp_family {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t d : ℕ} {X : Ω → Fin t → ℝ} (hX : Measurable X) {v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ}
    (hv : Measurable (Function.uncurry v)) {𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))}
    (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) :
    ∀ f ∈ (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰, AEMeasurable f P := by
  rintro _ ⟨u, hu, rfl⟩
  exact (measurable_comp_of_measurable hX hv (h𝒰_meas u hu)).aemeasurable

private lemma lower_bound_comp_family {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {t d : ℕ} (X : Ω → Fin t → ℝ) {v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ}
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u) (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) :
    ∃ L : Ω → ℝ, AEMeasurable L P ∧
      ∀ f ∈ (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰, L ≤ᵐ[P] f := by
  obtain ⟨C, hC⟩ := hv_bdd
  refine ⟨fun _ ↦ C, aemeasurable_const, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  exact ae_of_all _ fun ω ↦ hC (X ω) (u (X ω))

private lemma measurable_v_comp_generatedSigma {t d : ℕ}
    {v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ} (hv : Measurable (Function.uncurry v))
    {𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))}
    (h𝒰_sig : (inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰)
    {u : (Fin t → ℝ) → (Fin d → ℝ)} (hu : u ∈ 𝒰) :
    Measurable[generatedSigma 𝒰] (fun x ↦ v x (u x)) := by
  have hid : @Measurable (Fin t → ℝ) (Fin t → ℝ) (generatedSigma 𝒰) inferInstance id :=
    measurable_id.mono h𝒰_sig le_rfl
  let _ : MeasurableSpace (Fin t → ℝ) := generatedSigma 𝒰
  exact hv.comp (hid.prodMk (measurable_generatedSigma_of_mem hu))

private lemma exists_runningMin_seq_with_head {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SigmaFinite P] {t d : ℕ} {X : Ω → Fin t → ℝ} (hX : Measurable X)
    {v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ} (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u) {𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))}
    (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) {u₀ : (Fin t → ℝ) → (Fin d → ℝ)} (hu₀ : u₀ ∈ 𝒰) :
    ∃ w : ℕ → (Fin t → ℝ) → (Fin d → ℝ),
      w 0 = u₀ ∧ (∀ k, w k ∈ 𝒰) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ v (X ω) (w k (X ω)))) atTop
        (𝓝 (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω)) := by
  classical
  let ℱ : Set (Ω → ℝ) := (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰
  have hℱ_ne : ℱ.Nonempty := ⟨_, u₀, hu₀, rfl⟩
  have hℱ_meas := aemeasurable_comp_family P hX hv h𝒰_meas
  have hL := lower_bound_comp_family P X hv_bdd 𝒰
  obtain ⟨g, hg_mem, _, hg_tend⟩ :=
    exists_seq_runningMin_tendsto_ae_familyEssInf hℱ_ne hℱ_meas hL
  have hu_seq : ∀ j, ∃ u ∈ 𝒰, (fun ω ↦ v (X ω) (u (X ω))) = g j := fun j ↦ hg_mem j
  choose u_seq hu_seq_mem hu_seq_eq using hu_seq
  let w : ℕ → (Fin t → ℝ) → (Fin d → ℝ) := fun k ↦ Nat.casesOn k u₀ u_seq
  have hw0 : w 0 = u₀ := rfl
  have hw_mem : ∀ k, w k ∈ 𝒰 := fun k ↦ by
    cases k with
    | zero => exact hu₀
    | succ j => exact hu_seq_mem j
  have h_le_u₀ : familyEssInf P ℱ ≤ᵐ[P] fun ω ↦ v (X ω) (u₀ (X ω)) :=
    familyEssInf_ae_le hℱ_meas hL ⟨u₀, hu₀, rfl⟩
  refine ⟨w, hw0, hw_mem, ?_⟩
  filter_upwards [hg_tend, h_le_u₀] with ω hω_tend hω_le
  rw [← tendsto_add_atTop_iff_nat 1]
  have h_split : ∀ n : ℕ,
      (Finset.range (n + 1 + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ v (X ω) (w k (X ω))) =
      min (v (X ω) (u₀ (X ω)))
        ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ g j ω)) := by
    intro n
    have h_range : Finset.range (n + 2) =
        insert 0 ((Finset.range (n + 1)).image Nat.succ) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk
        cases k with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j, Nat.succ_lt_succ_iff.mp hk, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
    have himg_ne : ((Finset.range (n + 1)).image Nat.succ).Nonempty :=
      Finset.image_nonempty.mpr Finset.nonempty_range_add_one
    have h_ins := Finset.inf'_insert (b := 0) himg_ne (fun k ↦ v (X ω) (w k (X ω)))
    rw [Finset.inf'_congr Finset.nonempty_range_add_one h_range (fun _ _ ↦ rfl)]
    rw [h_ins, Finset.inf'_image]
    congr 1
    exact Finset.inf'_congr Finset.nonempty_range_add_one rfl fun j _ ↦ congrFun (hu_seq_eq j) ω
  simp_rw [h_split]
  have hmin_tend : Tendsto (fun n ↦ min (v (X ω) (u₀ (X ω)))
      ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ g j ω)))
      atTop (𝓝 (min (v (X ω) (u₀ (X ω))) (familyEssInf P ℱ ω))) :=
    tendsto_const_nhds.min hω_tend
  rwa [min_eq_right hω_le] at hmin_tend

end PrivateHelpers

/-! ### 2. Proposition 2.7: Interchangeability Principle -/

section Interchangeability

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Integrability of `familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰)` whenever `v` is bounded
below and at least one policy `u₀ ∈ 𝒰` has an integrable objective `v (X ·) (u₀ (X ·))`. -/
theorem integrable_familyEssInf_comp {t d : ℕ} (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (hInt₀ : ∃ u₀ ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u₀ (X ω))) P) :
    Integrable (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰)) P := by
  obtain ⟨C, hC⟩ := hv_bdd
  obtain ⟨u₀, hu₀, hu₀_int⟩ := hInt₀
  let ℱ : Set (Ω → ℝ) := (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰
  have hℱ_ne : ℱ.Nonempty := ⟨_, u₀, hu₀, rfl⟩
  have hℱ_meas := aemeasurable_comp_family P hX hv h𝒰_meas
  have hC_le : ∀ f ∈ ℱ, (fun _ : Ω ↦ C) ≤ᵐ[P] f := by
    rintro _ ⟨u, _, rfl⟩
    exact ae_of_all _ fun ω ↦ hC (X ω) (u (X ω))
  have hL : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f :=
    ⟨_, aemeasurable_const, hC_le⟩
  have h_low : (fun _ : Ω ↦ C) ≤ᵐ[P] familyEssInf P ℱ :=
    ae_le_familyEssInf hℱ_ne hℱ_meas hL aemeasurable_const hC_le
  have h_upp : familyEssInf P ℱ ≤ᵐ[P] fun ω ↦ v (X ω) (u₀ (X ω)) :=
    familyEssInf_ae_le hℱ_meas hL ⟨u₀, hu₀, rfl⟩
  refine ((integrable_const |C|).add hu₀_int.norm).mono'
    (measurable_familyEssInf P ℱ).aestronglyMeasurable ?_
  filter_upwards [h_low, h_upp] with ω h1 h2
  rw [Real.norm_eq_abs]
  exact abs_le_abs_add_abs_of_le_of_le h1 h2

/-- **Interchangeability inequality** (Proposition 2.7, Eq. (2.2), partial integrability):
for any objective `v` bounded below and any policy class `𝒰` with at least one integrable policy,
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] ≤ inf_{u ∈ 𝒰, integrable} 𝔼[v(X, u(X))]`. -/
theorem interchangeability_le_integrable {t d : ℕ} (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (hInt₀ : ∃ u₀ ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u₀ (X ω))) P) :
    ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P ≤
      sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) ''
        {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P}) := by
  let ℱ : Set (Ω → ℝ) := (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰
  have hEss_int : Integrable (familyEssInf P ℱ) P :=
    integrable_familyEssInf_comp P X hX v hv hv_bdd 𝒰 h𝒰_meas hInt₀
  have hℱ_meas := aemeasurable_comp_family P hX hv h𝒰_meas
  have hL := lower_bound_comp_family P X hv_bdd 𝒰
  obtain ⟨u₀, hu₀, hu₀_int⟩ := hInt₀
  refine le_csInf ⟨_, u₀, ⟨hu₀, hu₀_int⟩, rfl⟩ ?_
  rintro _ ⟨u, ⟨hu, hu_int⟩, rfl⟩
  exact integral_mono_ae hEss_int hu_int (familyEssInf_ae_le hℱ_meas hL ⟨u, hu, rfl⟩)

/-- **Interchangeability inequality** (Proposition 2.7, Eq. (2.2)): when every `u ∈ 𝒰`
yields an integrable objective `v (X ·) (u (X ·))`,
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] ≤ inf_{u ∈ 𝒰} 𝔼[v(X, u(X))]`. -/
theorem interchangeability_le {t d : ℕ} (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P ≤
      sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) '' 𝒰) := by
  obtain ⟨u₀, hu₀⟩ := h𝒰_ne
  have hsub : {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P} = 𝒰 :=
    Set.ext fun u ↦ ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, hInt u hu⟩⟩
  simpa only [hsub] using
    interchangeability_le_integrable P X hX v hv hv_bdd 𝒰 h𝒰_meas ⟨u₀, hu₀, hInt u₀ hu₀⟩

private lemma exists_decomposable_piecewise_min {t d : ℕ}
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_dec : IsDecomposableFun 𝒰)
    (hvm : ∀ u ∈ 𝒰, Measurable[generatedSigma 𝒰] (fun x ↦ v x (u x)))
    (n : ℕ) (w : ℕ → (Fin t → ℝ) → (Fin d → ℝ)) (hw : ∀ k, w k ∈ 𝒰) :
    ∃ u : (Fin t → ℝ) → (Fin d → ℝ), u ∈ 𝒰 ∧
      ∀ x, v x (u x) = (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ v x (w k x)) := by
  classical
  let m_val : (Fin t → ℝ) → ℝ :=
    fun x ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ v x (w k x))
  let _ : MeasurableSpace (Fin t → ℝ) := generatedSigma 𝒰
  have hm_meas : Measurable[generatedSigma 𝒰] m_val :=
    measurable_finset_inf' Finset.nonempty_range_add_one (fun k x ↦ v x (w k x))
      fun k _ ↦ hvm (w k) (hw k)
  have hex : ∀ x : Fin t → ℝ, ∃ k : ℕ, k < n + 1 ∧ v x (w k x) = m_val x := by
    intro x
    obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
      Finset.nonempty_range_add_one (fun k ↦ v x (w k x))
    exact ⟨k, Finset.mem_range.mp hk_mem, hk_eq.symm⟩
  let idx : (Fin t → ℝ) → ℕ := fun x ↦ Nat.find (hex x)
  have hidx_lt : ∀ x, idx x < n + 1 := fun x ↦ (Nat.find_spec (hex x)).1
  have hidx_eq : ∀ x, v x (w (idx x) x) = m_val x := fun x ↦ (Nat.find_spec (hex x)).2
  let A : ℕ → Set (Fin t → ℝ) := fun k ↦ {x | idx x = k}
  have hA_eq : ∀ k ∈ Finset.range (n + 1), A k = {x | v x (w k x) = m_val x} ∩
      ⋂ j ∈ Finset.range k, {x | v x (w j x) ≠ m_val x} := by
    intro k hk
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    ext x
    simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range]
    constructor
    · intro hxk
      refine ⟨hxk ▸ hidx_eq x, fun j hjk heq ↦ ?_⟩
      have h_le : idx x ≤ j := Nat.find_le ⟨hjk.trans hk_lt, heq⟩
      omega
    · rintro ⟨hk_eq, hj_ne⟩
      refine le_antisymm (Nat.find_le ⟨hk_lt, hk_eq⟩) ?_
      by_contra hlt
      exact hj_ne (idx x) (Nat.lt_of_not_le hlt) (hidx_eq x)
  have hm_eq : ∀ u ∈ 𝒰, MeasurableSet[generatedSigma 𝒰] {x | v x (u x) = m_val x} := fun u hu ↦ by
    have hsub : {x | v x (u x) = m_val x} = (fun x ↦ v x (u x) - m_val x) ⁻¹' {0} := by
      ext x; simp [sub_eq_zero]
    rw [hsub]
    exact ((hvm u hu).sub hm_meas) (measurableSet_singleton 0)
  have hA_meas : ∀ k ∈ Finset.range (n + 1), MeasurableSet[generatedSigma 𝒰] (A k) := fun k hk ↦ by
    rw [hA_eq k hk]
    exact MeasurableSet.inter (hm_eq (w k) (hw k))
      (MeasurableSet.biInter (Finset.range k).countable_toSet fun j _ ↦ (hm_eq (w j) (hw j)).compl)
  have hA_disj : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hA_cov : ⋃ k ∈ Finset.range (n + 1), A k = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, Finset.mem_range, A, mem_ofPred_eq]
    exact ⟨idx x, hidx_lt x, rfl⟩
  let u : (Fin t → ℝ) → (Fin d → ℝ) := fun x ↦ w (idx x) x
  have hu_mem : u ∈ 𝒰 :=
    h𝒰_dec.finset_piecewise Finset.nonempty_range_add_one A w hA_meas hA_disj hA_cov
      (fun k _ ↦ hw k) u fun k _ x hxk ↦ by dsimp only [u]; rw [hxk]
  exact ⟨u, hu_mem, fun x ↦ hidx_eq x⟩

private lemma interchangeability_bochner_ge_of_approx {t d : ℕ}
    (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    {C : ℝ} (hC : ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    {u₀ : (Fin t → ℝ) → (Fin d → ℝ)} (hu₀ : u₀ ∈ 𝒰)
    (hu₀_int : Integrable (fun ω ↦ v (X ω) (u₀ (X ω))) P)
    (w : ℕ → (Fin t → ℝ) → (Fin d → ℝ)) (hw0 : w 0 = u₀) (hw_mem : ∀ k, w k ∈ 𝒰)
    (hw_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Finset.range (n + 1)).inf'
      Finset.nonempty_range_add_one (fun k ↦ v (X ω) (w k (X ω)))) atTop
      (𝓝 (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω)))
    (u_n : ℕ → (Fin t → ℝ) → (Fin d → ℝ)) (hu_n_mem : ∀ n, u_n n ∈ 𝒰)
    (hu_n_le : ∀ n x, v x (u_n n x) ≤ (Finset.range (n + 1)).inf'
      Finset.nonempty_range_add_one (fun k ↦ v x (w k x))) :
    sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) ''
        {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P}) ≤
      ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P := by
  let r : ℕ → Ω → ℝ := fun n ω ↦
    (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ v (X ω) (w k (X ω)))
  have hr_bound : ∀ n ω, ‖r n ω‖ ≤ |C| + |v (X ω) (u₀ (X ω))| := by
    intro n ω
    rw [Real.norm_eq_abs]
    refine abs_le_abs_add_abs_of_le_of_le
      (Finset.le_inf' Finset.nonempty_range_add_one _ fun k _ ↦ hC (X ω) (w k (X ω))) ?_
    exact (Finset.inf'_le (fun k ↦ v (X ω) (w k (X ω)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))).trans_eq (by rw [hw0])
  have hr_int : ∀ n, Integrable (r n) P := fun n ↦
    ((integrable_const |C|).add hu₀_int.norm).mono'
      (measurable_finset_inf' Finset.nonempty_range_add_one (fun k ω ↦ v (X ω) (w k (X ω)))
        fun k _ ↦ measurable_comp_of_measurable hX hv (h𝒰_meas _ (hw_mem k))).aestronglyMeasurable
      (ae_of_all _ (hr_bound n))
  have hu_n_int : ∀ n, Integrable (fun ω ↦ v (X ω) (u_n n (X ω))) P := fun n ↦ by
    refine ((integrable_const |C|).add hu₀_int.norm).mono'
      (measurable_comp_of_measurable hX hv (h𝒰_meas _ (hu_n_mem n))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine abs_le_abs_add_abs_of_le_of_le (hC (X ω) (u_n n (X ω))) ((hu_n_le n (X ω)).trans ?_)
    exact (Finset.inf'_le (fun k ↦ v (X ω) (w k (X ω)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))).trans_eq (by rw [hw0])
  let ℱ : Set (Ω → ℝ) := (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰
  have hr_lim : Tendsto (fun n ↦ ∫ ω, r n ω ∂P) atTop (𝓝 (∫ ω, familyEssInf P ℱ ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |C| + |v (X ω) (u₀ (X ω))|)
      (fun n ↦ (hr_int n).aestronglyMeasurable) ((integrable_const |C|).add hu₀_int.norm)
      (fun n ↦ ae_of_all _ (hr_bound n)) hw_tend
  refine ge_of_tendsto hr_lim (Eventually.of_forall fun n ↦ ?_)
  have h1 : sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) ''
      {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P}) ≤
      ∫ ω, v (X ω) (u_n n (X ω)) ∂P := by
    refine csInf_le ⟨∫ ω, familyEssInf P ℱ ω ∂P, ?_⟩ ⟨u_n n, ⟨hu_n_mem n, hu_n_int n⟩, rfl⟩
    rintro _ ⟨u, ⟨hu, hu_int⟩, rfl⟩
    exact integral_mono_ae
      (integrable_familyEssInf_comp P X hX v hv ⟨C, hC⟩ 𝒰 h𝒰_meas ⟨u₀, hu₀, hu₀_int⟩)
      hu_int
      (familyEssInf_ae_le (aemeasurable_comp_family P hX hv h𝒰_meas)
        (lower_bound_comp_family P X ⟨C, hC⟩ 𝒰) ⟨u, hu, rfl⟩)
  exact h1.trans (integral_mono (hu_n_int n) (hr_int n) fun ω ↦ hu_n_le n (X ω))

/-- **Interchangeability equality** (Proposition 2.7, Eq. (2.2), sharp measurability and
partial integrability): if `𝒰` is decomposable, every `x ↦ v x (u x)` is
`generatedSigma 𝒰`-measurable, and at least one policy `u₀ ∈ 𝒰` has integrable objective, then
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] = inf_{u ∈ 𝒰, integrable} 𝔼[v(X, u(X))]`. -/
theorem interchangeability_eq_of_isDecomposable_of_measurable {t d : ℕ}
    (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (h𝒰_dec : IsDecomposableFun 𝒰)
    (hvm : ∀ u ∈ 𝒰, Measurable[generatedSigma 𝒰] (fun x ↦ v x (u x)))
    (hInt₀ : ∃ u₀ ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u₀ (X ω))) P) :
    ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P =
      sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) ''
        {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P}) := by
  refine le_antisymm
    (interchangeability_le_integrable P X hX v hv hv_bdd 𝒰 h𝒰_meas hInt₀) ?_
  obtain ⟨C, hC⟩ := hv_bdd
  obtain ⟨u₀, hu₀, hu₀_int⟩ := hInt₀
  obtain ⟨w, hw0, hw_mem, hw_tend⟩ :=
    exists_runningMin_seq_with_head P hX hv ⟨C, hC⟩ h𝒰_meas hu₀
  have hex_u : ∀ n : ℕ, ∃ u ∈ 𝒰, ∀ x, v x (u x) =
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ v x (w k x)) :=
    fun n ↦ exists_decomposable_piecewise_min v 𝒰 h𝒰_dec hvm n w hw_mem
  choose u_n hu_n_mem hu_n_eq using hex_u
  exact interchangeability_bochner_ge_of_approx P X hX v hv hC 𝒰 h𝒰_meas hu₀ hu₀_int w hw0
    hw_mem hw_tend u_n hu_n_mem fun n x ↦ (hu_n_eq n x).le

/-- **Interchangeability equality** (Proposition 2.7, Eq. (2.2)): if `𝒰` is decomposable,
`(inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰` (so `σ(𝒰)` equals the full
Borel $\sigma$-algebra on `ℝᵗ`), and every `u ∈ 𝒰` yields an integrable objective, then
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] = inf_{u ∈ 𝒰} 𝔼[v(X, u(X))]`. -/
theorem interchangeability_eq_of_isDecomposable {t d : ℕ} (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) (h𝒰_dec : IsDecomposableFun 𝒰)
    (h𝒰_sig : (inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P =
      sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) '' 𝒰) := by
  obtain ⟨u₀, hu₀⟩ := h𝒰_ne
  have hvm : ∀ u ∈ 𝒰, Measurable[generatedSigma 𝒰] (fun x ↦ v x (u x)) := fun u hu ↦
    measurable_v_comp_generatedSigma hv h𝒰_sig hu
  have hsub : {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P} = 𝒰 :=
    Set.ext fun u ↦ ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, hInt u hu⟩⟩
  simpa only [hsub] using
    interchangeability_eq_of_isDecomposable_of_measurable P X hX v hv hv_bdd 𝒰 h𝒰_meas
      h𝒰_dec hvm ⟨u₀, hu₀, hInt u₀ hu₀⟩

/-- **Extended-value Lebesgue interchangeability inequality**: for any Borel `v` bounded below by
`C`, with no integrability assumptions whatsoever,
`∫⁻ ω, ENNReal.ofReal (essinf_{u ∈ 𝒰} v(X, u(X)) - C) ∂P ≤
⨅ u : 𝒰, ∫⁻ ω, ENNReal.ofReal (v(X, u(X)) - C) ∂P`. -/
theorem interchangeability_lintegral_le {t d : ℕ} (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    {C : ℝ} (hv_bdd : ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) :
    ∫⁻ ω, ENNReal.ofReal
        (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω - C) ∂P ≤
      ⨅ u : 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u.1 (X ω)) - C) ∂P := by
  refine le_iInf fun u ↦ lintegral_mono_ae ?_
  have hle := familyEssInf_ae_le (aemeasurable_comp_family P hX hv h𝒰_meas)
    (lower_bound_comp_family P X ⟨C, hv_bdd⟩ 𝒰) ⟨u.1, u.2, rfl⟩
  filter_upwards [hle] with ω hω
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hω C)

omit [IsProbabilityMeasure P] in
private lemma interchangeability_lintegral_ge_of_approx {t d : ℕ}
    (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    {C : ℝ} (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    {u₀ : (Fin t → ℝ) → (Fin d → ℝ)}
    (hu₀_fin : ∫⁻ ω, ENNReal.ofReal (v (X ω) (u₀ (X ω)) - C) ∂P ≠ ⊤)
    (w : ℕ → (Fin t → ℝ) → (Fin d → ℝ)) (hw0 : w 0 = u₀) (hw_mem : ∀ k, w k ∈ 𝒰)
    (hw_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Finset.range (n + 1)).inf'
      Finset.nonempty_range_add_one (fun k ↦ v (X ω) (w k (X ω)))) atTop
      (𝓝 (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω)))
    (u_n : ℕ → (Fin t → ℝ) → (Fin d → ℝ)) (hu_n_mem : ∀ n, u_n n ∈ 𝒰)
    (hu_n_le : ∀ n x, v x (u_n n x) ≤ (Finset.range (n + 1)).inf'
      Finset.nonempty_range_add_one (fun k ↦ v x (w k x))) :
    ⨅ u : 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u.1 (X ω)) - C) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal
        (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω - C) ∂P := by
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal
    ((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
      (fun k ↦ v (X ω) (w k (X ω))) - C)
  have hF_meas : ∀ n, AEMeasurable (F n) P := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((measurable_finset_inf' Finset.nonempty_range_add_one (fun k ω ↦ v (X ω) (w k (X ω)))
        fun k _ ↦ measurable_comp_of_measurable hX hv (h𝒰_meas _ (hw_mem k))).sub
        measurable_const)).aemeasurable
  have hF_anti : ∀ᵐ ω ∂P, Antitone fun n ↦ F n ω := by
    refine ae_of_all _ fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right ?_ C)
    refine Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦ ?_
    exact Finset.inf'_le _ (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
      (Nat.add_le_add_right hmn 1)))
  have hF0_fin : ∫⁻ ω, F 0 ω ∂P ≠ ⊤ := by
    have hF0_eq : F 0 = fun ω ↦ ENNReal.ofReal (v (X ω) (u₀ (X ω)) - C) := by
      ext ω
      simp [F, hw0]
    rwa [hF0_eq]
  have hF_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop
      (𝓝 (ENNReal.ofReal
        (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω - C))) := by
    filter_upwards [hw_tend] with ω hω
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.sub tendsto_const_nhds)
  have h_lim := lintegral_tendsto_of_tendsto_of_antitone hF_meas hF_anti hF0_fin hF_tend
  refine ge_of_tendsto h_lim (Eventually.of_forall fun n ↦ ?_)
  refine (iInf_le (fun u : 𝒰 ↦ ∫⁻ ω, ENNReal.ofReal (v (X ω) (u.1 (X ω)) - C) ∂P)
    ⟨u_n n, hu_n_mem n⟩).trans (lintegral_mono fun ω ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hu_n_le n (X ω)) C)

/-- **Extended-value Lebesgue interchangeability equality**: if `𝒰` is decomposable,
`(inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰`, and at least one `u₀ ∈ 𝒰` has
finite shifted `lintegral`, then equality holds in `interchangeability_lintegral_le`. -/
theorem interchangeability_lintegral_eq_of_isDecomposable {t d : ℕ}
    (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    {C : ℝ} (hv_bdd : ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (h𝒰_dec : IsDecomposableFun 𝒰)
    (h𝒰_sig : (inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰)
    (hfin₀ : ∃ u₀ ∈ 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u₀ (X ω)) - C) ∂P ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal
        (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω - C) ∂P =
      ⨅ u : 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u.1 (X ω)) - C) ∂P := by
  refine le_antisymm (interchangeability_lintegral_le P X hX v hv hv_bdd 𝒰 h𝒰_meas) ?_
  obtain ⟨u₀, hu₀, hu₀_fin⟩ := hfin₀
  obtain ⟨w, hw0, hw_mem, hw_tend⟩ :=
    exists_runningMin_seq_with_head P hX hv ⟨C, hv_bdd⟩ h𝒰_meas hu₀
  have hvm : ∀ u ∈ 𝒰, Measurable[generatedSigma 𝒰] (fun x ↦ v x (u x)) := fun u hu ↦
    measurable_v_comp_generatedSigma hv h𝒰_sig hu
  have hex_u : ∀ n : ℕ, ∃ u ∈ 𝒰, ∀ x, v x (u x) =
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ v x (w k x)) :=
    fun n ↦ exists_decomposable_piecewise_min v 𝒰 h𝒰_dec hvm n w hw_mem
  choose u_n hu_n_mem hu_n_eq using hex_u
  exact interchangeability_lintegral_ge_of_approx P X hX v hv 𝒰 h𝒰_meas hu₀_fin w hw0 hw_mem
    hw_tend u_n hu_n_mem fun n x ↦ (hu_n_eq n x).le

/-- Nonnegative (`C = 0`) specialization of `interchangeability_lintegral_le`. -/
theorem interchangeability_lintegral_nonneg_le {t d : ℕ} (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_nonneg : ∀ x u, 0 ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) :
    ∫⁻ ω, ENNReal.ofReal (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω) ∂P ≤
      ⨅ u : 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u.1 (X ω))) ∂P := by
  simpa only [sub_zero] using interchangeability_lintegral_le P X hX v hv hv_nonneg 𝒰 h𝒰_meas

/-- Nonnegative (`C = 0`) specialization of `interchangeability_lintegral_eq_of_isDecomposable`. -/
theorem interchangeability_lintegral_nonneg_eq_of_isDecomposable {t d : ℕ}
    (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_nonneg : ∀ x u, 0 ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (h𝒰_dec : IsDecomposableFun 𝒰)
    (h𝒰_sig : (inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰)
    (hfin₀ : ∃ u₀ ∈ 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u₀ (X ω))) ∂P ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω) ∂P =
      ⨅ u : 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u.1 (X ω))) ∂P := by
  simpa only [sub_zero] using
    interchangeability_lintegral_eq_of_isDecomposable P X hX v hv hv_nonneg 𝒰 h𝒰_meas h𝒰_dec
      h𝒰_sig (by simpa only [sub_zero] using hfin₀)

end Interchangeability

/-! ### 3. Conditional Interchangeability Principle -/

section ConditionalInterchangeability

private lemma integrable_familyEssInf_general {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {ℱ : Set (Ω → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_int : ∀ f ∈ ℱ, Integrable f P)
    (hL : ∃ L : Ω → ℝ, Integrable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f) :
    Integrable (familyEssInf P ℱ) P := by
  have ⟨f₀, hf₀⟩ := hℱ_ne
  obtain ⟨L, hL_int, hL_le⟩ := hL
  have hℱ_meas : ∀ f ∈ ℱ, AEMeasurable f P := fun f hf ↦ (hℱ_int f hf).aemeasurable
  have hL_ae : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f :=
    ⟨L, hL_int.aemeasurable, hL_le⟩
  have h_low : L ≤ᵐ[P] familyEssInf P ℱ :=
    ae_le_familyEssInf hℱ_ne hℱ_meas hL_ae hL_int.aemeasurable hL_le
  have h_upp : familyEssInf P ℱ ≤ᵐ[P] f₀ := familyEssInf_ae_le hℱ_meas hL_ae hf₀
  refine (hL_int.norm.add (hℱ_int f₀ hf₀).norm).mono'
    (measurable_familyEssInf P ℱ).aestronglyMeasurable ?_
  filter_upwards [h_low, h_upp] with ω h1 h2
  rw [Real.norm_eq_abs]
  exact abs_le_abs_add_abs_of_le_of_le h1 h2

private lemma aemeasurable_condExp_trim {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) (hm : m ≤ m₀) (f : Ω → ℝ) :
    AEMeasurable[m] (P[f | m]) (P.trim hm) := by
  have hs : StronglyMeasurable[m] (P[f | m]) := stronglyMeasurable_condExp
  let _ : MeasurableSpace Ω := m
  exact hs.measurable.aemeasurable

private noncomputable def downwardSeq {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    {ℱ : Set (Ω → ℝ)} (hdir : ∀ f₁ ∈ ℱ, ∀ f₂ ∈ ℱ, ∃ f₃ ∈ ℱ, f₃ ≤ᵐ[P] fun ω ↦ min (f₁ ω) (f₂ ω))
    (g : ℕ → Ω → ℝ) (hg : ∀ n, g n ∈ ℱ) : ℕ → {f : Ω → ℝ // f ∈ ℱ} :=
  Nat.rec ⟨g 0, hg 0⟩ fun n prev ↦
    let ex := hdir prev.1 prev.2 (g (n + 1)) (hg (n + 1))
    ⟨ex.choose, ex.choose_spec.1⟩

private lemma condExp_image_trim_hyps {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ℱ : Set (Ω → ℝ)} (hℱ_int : ∀ f ∈ ℱ, Integrable f P)
    {L : Ω → ℝ} (hL_int : Integrable L P) (hL_le : ∀ f ∈ ℱ, L ≤ᵐ[P] f) :
    (∀ g ∈ (fun f ↦ P[f | m]) '' ℱ, AEMeasurable[m] g (P.trim hm)) ∧
      ∃ L' : Ω → ℝ, AEMeasurable[m] L' (P.trim hm) ∧
        ∀ g ∈ (fun f ↦ P[f | m]) '' ℱ, L' ≤ᵐ[P] g := by
  refine ⟨?_, P[L | m], aemeasurable_condExp_trim P hm L, ?_⟩
  · rintro _ ⟨f, _, rfl⟩; exact aemeasurable_condExp_trim P hm f
  · rintro _ ⟨f, hf, rfl⟩; exact condExp_mono hL_int (hℱ_int f hf) (hL_le f hf)

/-- **Conditional interchangeability inequality**: for any sub-$\sigma$-algebra `m ≤ m₀` on a
probability space and any nonempty family `ℱ : Set (Ω → ℝ)` of integrable functions uniformly
bounded below a.e. by an integrable function `L`,
`P[familyEssInf P ℱ | m] ≤ᵐ[P] familyEssInf (P.trim hm) ((fun f ↦ P[f | m]) '' ℱ)`. -/
theorem condExp_familyEssInf_le {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ℱ : Set (Ω → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_int : ∀ f ∈ ℱ, Integrable f P)
    (hL : ∃ L : Ω → ℝ, Integrable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f) :
    P[familyEssInf P ℱ | m] ≤ᵐ[P] familyEssInf (P.trim hm) ((fun f ↦ P[f | m]) '' ℱ) := by
  obtain ⟨L, hL_int, hL_le⟩ := hL
  have hEss_int := integrable_familyEssInf_general P hℱ_ne hℱ_int ⟨L, hL_int, hL_le⟩
  have hℱ_meas : ∀ f ∈ ℱ, AEMeasurable f P := fun f hf ↦ (hℱ_int f hf).aemeasurable
  have hL_ae : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f :=
    ⟨L, hL_int.aemeasurable, hL_le⟩
  obtain ⟨h𝒢_meas, h𝒢_L⟩ := condExp_image_trim_hyps P hm hℱ_int hL_int hL_le
  refine ae_le_familyEssInf_trim hm (hℱ_ne.image _) h𝒢_meas h𝒢_L
    (aemeasurable_condExp_trim P hm (familyEssInf P ℱ)) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact condExp_mono hEss_int (hℱ_int f hf) (familyEssInf_ae_le hℱ_meas hL_ae hf)

/-- **Conditional interchangeability equality under a.e. downward-directedness**: if every pair
`f₁, f₂ ∈ ℱ` admits `f₃ ∈ ℱ` with `f₃ ≤ᵐ[P] min f₁ f₂`, then conditional expectation commutes
with `familyEssInf` almost surely. -/
theorem condExp_familyEssInf_eq_of_downwardDirected_ae {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ℱ : Set (Ω → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_int : ∀ f ∈ ℱ, Integrable f P)
    (hL : ∃ L : Ω → ℝ, Integrable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f)
    (hdir : ∀ f₁ ∈ ℱ, ∀ f₂ ∈ ℱ, ∃ f₃ ∈ ℱ, f₃ ≤ᵐ[P] fun ω ↦ min (f₁ ω) (f₂ ω)) :
    P[familyEssInf P ℱ | m] =ᵐ[P] familyEssInf (P.trim hm) ((fun f ↦ P[f | m]) '' ℱ) := by
  classical
  have h_le := condExp_familyEssInf_le P hm hℱ_ne hℱ_int hL
  obtain ⟨L, hL_int, hL_le⟩ := hL
  have hℱ_meas : ∀ f ∈ ℱ, AEMeasurable f P := fun f hf ↦ (hℱ_int f hf).aemeasurable
  have hL_ae : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f :=
    ⟨L, hL_int.aemeasurable, hL_le⟩
  obtain ⟨g, hg_mem, _, hg_tend⟩ :=
    exists_seq_runningMin_tendsto_ae_familyEssInf hℱ_ne hℱ_meas hL_ae
  let seq := downwardSeq P hdir g hg_mem
  let f : ℕ → Ω → ℝ := fun n ↦ (seq n).1
  have hf_mem : ∀ n, f n ∈ ℱ := fun n ↦ (seq n).2
  have hf_le_min : ∀ n, f (n + 1) ≤ᵐ[P] fun ω ↦ min (f n ω) (g (n + 1) ω) := fun n ↦
    (hdir (seq n).1 (seq n).2 (g (n + 1)) (hg_mem (n + 1))).choose_spec.2
  let r : ℕ → Ω → ℝ := fun n ω ↦
    (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ g j ω)
  have hf_le_r : ∀ n, f n ≤ᵐ[P] r n := fun n ↦ by
    induction n with
    | zero => exact ae_of_all _ fun ω ↦ by simp [f, seq, downwardSeq, r]
    | succ n ih =>
      have hr_eq : ∀ ω, r (n + 1) ω = min (r n ω) (g (n + 1) ω) := fun ω ↦ by
        simp only [r, Finset.range_add_one, Finset.inf'_insert Finset.nonempty_range_add_one]
        exact min_comm _ _
      filter_upwards [hf_le_min n, ih] with ω h1 h2
      rw [hr_eq ω]; exact h1.trans (min_le_min h2 le_rfl)
  have hf_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (familyEssInf P ℱ ω)) := by
    filter_upwards [hg_tend, ae_all_iff.mpr hf_le_r,
      ae_all_iff.mpr fun n ↦ familyEssInf_ae_le hℱ_meas hL_ae (hf_mem n)] with ω hω hr hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω hlow hr
  have hf_bound : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ |L ω| + |g 0 ω| := fun n ↦ by
    filter_upwards [hL_le (f n) (hf_mem n), hf_le_r n] with ω h1 h2
    rw [Real.norm_eq_abs]
    exact abs_le_abs_add_abs_of_le_of_le h1 (h2.trans
      (Finset.inf'_le (fun j ↦ g j ω) (Finset.mem_range.mpr (Nat.zero_lt_succ n))))
  have hint_tend : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, familyEssInf P ℱ ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |L ω| + |g 0 ω|)
      (fun n ↦ (hℱ_int _ (hf_mem n)).aestronglyMeasurable)
      (hL_int.norm.add (hℱ_int _ (hg_mem 0)).norm) hf_bound hf_tend
  let 𝒢 : Set (Ω → ℝ) := (fun f ↦ P[f | m]) '' ℱ
  let Y : Ω → ℝ := familyEssInf (P.trim hm) 𝒢
  obtain ⟨h𝒢_meas, h𝒢_L⟩ := condExp_image_trim_hyps P hm hℱ_int hL_int hL_le
  have hY_upp : Y ≤ᵐ[P] P[g 0 | m] :=
    familyEssInf_trim_ae_le hm h𝒢_meas h𝒢_L ⟨g 0, hg_mem 0, rfl⟩
  have hY_int : Integrable Y P := by
    refine ((integrable_condExp (f := familyEssInf P ℱ) (m := m) (μ := P)).norm.add
      (integrable_condExp (f := g 0) (m := m) (μ := P)).norm).mono'
      ((measurable_familyEssInf (P.trim hm) 𝒢).mono hm le_rfl).aestronglyMeasurable ?_
    filter_upwards [h_le, hY_upp] with ω h1 h2
    rw [Real.norm_eq_abs]; exact abs_le_abs_add_abs_of_le_of_le h1 h2
  have hY_int_le : ∀ n, ∫ ω, Y ω ∂P ≤ ∫ ω, f n ω ∂P := fun n ↦
    (integral_mono_ae hY_int integrable_condExp
      (familyEssInf_trim_ae_le hm h𝒢_meas h𝒢_L ⟨f n, hf_mem n, rfl⟩)).trans_eq
      (integral_condExp hm)
  have h_int_le : ∫ ω, Y ω ∂P ≤ ∫ ω, P[familyEssInf P ℱ | m] ω ∂P := by
    rw [integral_condExp hm]; exact ge_of_tendsto hint_tend (Eventually.of_forall hY_int_le)
  have hsub_zero : ∫ ω, (Y ω - P[familyEssInf P ℱ | m] ω) ∂P = 0 := by
    rw [integral_sub hY_int integrable_condExp]
    linarith [sub_nonneg.mpr (integral_mono_ae integrable_condExp hY_int h_le)]
  have hae_sub := (integral_eq_zero_iff_of_nonneg_ae
    (h_le.mono fun _ hω ↦ sub_nonneg.mpr hω) (hY_int.sub integrable_condExp)).mp hsub_zero
  filter_upwards [hae_sub] with ω hω
  exact (sub_eq_zero.mp hω).symm

/-- Conditional interchangeability equality when `ℱ` is closed under pairwise minima. -/
theorem condExp_familyEssInf_eq_of_downwardDirected {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {ℱ : Set (Ω → ℝ)} (hℱ_ne : ℱ.Nonempty) (hℱ_int : ∀ f ∈ ℱ, Integrable f P)
    (hL : ∃ L : Ω → ℝ, Integrable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f)
    (hmin : ∀ f₁ ∈ ℱ, ∀ f₂ ∈ ℱ, (fun ω ↦ min (f₁ ω) (f₂ ω)) ∈ ℱ) :
    P[familyEssInf P ℱ | m] =ᵐ[P] familyEssInf (P.trim hm) ((fun f ↦ P[f | m]) '' ℱ) :=
  condExp_familyEssInf_eq_of_downwardDirected_ae P hm hℱ_ne hℱ_int hL
    fun f₁ hf₁ f₂ hf₂ ↦ ⟨_, hmin f₁ hf₁ f₂ hf₂, EventuallyEq.rfl.le⟩

private lemma comp_family_condExp_hyps {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} {t d : ℕ}
    (X : Ω → Fin t → ℝ) (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ)
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_ne : 𝒰.Nonempty)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    let ℱ : Set (Ω → ℝ) := (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰
    ℱ.Nonempty ∧ (∀ f ∈ ℱ, Integrable f P) ∧
      (∃ L : Ω → ℝ, Integrable L P ∧ ∀ f ∈ ℱ, L ≤ᵐ[P] f) ∧
      (fun f ↦ P[f | m]) '' ℱ = (fun u ↦ P[fun ω ↦ v (X ω) (u (X ω)) | m]) '' 𝒰 := by
  obtain ⟨C, hC⟩ := hv_bdd
  refine ⟨h𝒰_ne.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hInt u hu
  · refine ⟨fun _ ↦ C, integrable_const C, ?_⟩
    rintro _ ⟨u, _, rfl⟩; exact ae_of_all _ fun ω ↦ hC (X ω) (u (X ω))
  · ext g; simp

/-- Conditional interchangeability inequality specialized to objective evaluations `v(X, u(X))`. -/
theorem condExp_familyEssInf_comp_le {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀) {t d : ℕ}
    (X : Ω → Fin t → ℝ) (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ)
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_ne : 𝒰.Nonempty)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    P[familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) | m] ≤ᵐ[P]
      familyEssInf (P.trim hm) ((fun u ↦ P[fun ω ↦ v (X ω) (u (X ω)) | m]) '' 𝒰) := by
  obtain ⟨hℱ_ne, hℱ_int, hL, himg⟩ :=
    comp_family_condExp_hyps P (m := m) X v hv_bdd 𝒰 h𝒰_ne hInt
  rw [← himg]
  exact condExp_familyEssInf_le P hm hℱ_ne hℱ_int hL

/-- Conditional interchangeability equality for decomposable policy classes `𝒰` satisfying
`(inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰`. -/
theorem condExp_familyEssInf_eq_of_isDecomposable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {t d : ℕ} (X : Ω → Fin t → ℝ)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_dec : IsDecomposableFun 𝒰)
    (h𝒰_sig : (inferInstance : MeasurableSpace (Fin t → ℝ)) ≤ generatedSigma 𝒰)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    P[familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) | m] =ᵐ[P]
      familyEssInf (P.trim hm) ((fun u ↦ P[fun ω ↦ v (X ω) (u (X ω)) | m]) '' 𝒰) := by
  classical
  obtain ⟨hℱ_ne, hℱ_int, hL, himg⟩ :=
    comp_family_condExp_hyps P (m := m) X v hv_bdd 𝒰 h𝒰_ne hInt
  have hvm : ∀ u ∈ 𝒰, Measurable[generatedSigma 𝒰] (fun x ↦ v x (u x)) := fun u hu ↦
    measurable_v_comp_generatedSigma hv h𝒰_sig hu
  have hmin : ∀ f₁ ∈ (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰,
      ∀ f₂ ∈ (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰, (fun ω ↦ min (f₁ ω) (f₂ ω)) ∈
        (fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰 := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    let A : Set (Fin t → ℝ) := {x | v x (u₁ x) ≤ v x (u₂ x)}
    have hA : MeasurableSet[generatedSigma 𝒰] A := by
      let _ : MeasurableSpace (Fin t → ℝ) := generatedSigma 𝒰
      exact ((hvm u₁ hu₁).prodMk (hvm u₂ hu₂)) measurableSet_le'
    refine ⟨A.piecewise u₁ u₂, h𝒰_dec.piecewise hA hu₁ hu₂, funext fun ω ↦ ?_⟩
    by_cases hx : X ω ∈ A
    · have hle : v (X ω) (u₁ (X ω)) ≤ v (X ω) (u₂ (X ω)) := hx
      simp [Set.piecewise_eq_of_mem _ _ _ hx, min_eq_left hle]
    · have hlt : v (X ω) (u₂ (X ω)) < v (X ω) (u₁ (X ω)) := lt_of_not_ge hx
      simp [Set.piecewise_eq_of_notMem _ _ _ hx, min_eq_right hlt.le]
  rw [← himg]
  exact condExp_familyEssInf_eq_of_downwardDirected P hm hℱ_ne hℱ_int hL hmin

end ConditionalInterchangeability

/-! ### 4. Proposition 2.8: Monotone Objective Interchangeability -/

section MonotoneInterchangeability

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private lemma build_monotone_min_seq {t d : ℕ}
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ)))
    (hmin : ∀ u₁ ∈ 𝒰, ∀ u₂ ∈ 𝒰, (fun x i ↦ min (u₁ x i) (u₂ x i)) ∈ 𝒰)
    (w : ℕ → (Fin t → ℝ) → (Fin d → ℝ)) (hw : ∀ k, w k ∈ 𝒰) :
    ∀ n : ℕ, ∃ u : (Fin t → ℝ) → (Fin d → ℝ), u ∈ 𝒰 ∧
      ∀ k ≤ n, ∀ x, u x ≤ w k x := by
  intro n
  induction n with
  | zero =>
    refine ⟨w 0, hw 0, fun k hk x ↦ ?_⟩
    rw [Nat.le_zero.mp hk]
  | succ n ih =>
    obtain ⟨u_prev, hu_prev, hle_prev⟩ := ih
    refine ⟨fun x i ↦ min (u_prev x i) (w (n + 1) x i),
      hmin u_prev hu_prev (w (n + 1)) (hw (n + 1)), fun k hk x i ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
    · exact min_le_of_left_le (hle_prev k (Nat.lt_succ_iff.mp hlt) x i)
    · exact min_le_right _ _

/-- **Monotone objective interchangeability** (Proposition 2.8, partial integrability):
if `u ↦ v(x, u)` is componentwise monotone for every `x` and `𝒰` is closed under componentwise
pointwise `min`, with at least one integrable policy `u₀ ∈ 𝒰`, then
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] = inf_{u ∈ 𝒰, integrable} 𝔼[v(X, u(X))]`. -/
theorem interchangeability_eq_of_monotone_exists_integrable {t d : ℕ}
    (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (hv_mono : ∀ x u₁ u₂, u₁ ≤ u₂ → v x u₁ ≤ v x u₂)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (hmin : ∀ u₁ ∈ 𝒰, ∀ u₂ ∈ 𝒰, (fun x i ↦ min (u₁ x i) (u₂ x i)) ∈ 𝒰)
    (hInt₀ : ∃ u₀ ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u₀ (X ω))) P) :
    ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P =
      sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) ''
        {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P}) := by
  refine le_antisymm
    (interchangeability_le_integrable P X hX v hv hv_bdd 𝒰 h𝒰_meas hInt₀) ?_
  obtain ⟨C, hC⟩ := hv_bdd
  obtain ⟨u₀, hu₀, hu₀_int⟩ := hInt₀
  obtain ⟨w, hw0, hw_mem, hw_tend⟩ :=
    exists_runningMin_seq_with_head P hX hv ⟨C, hC⟩ h𝒰_meas hu₀
  have hseq := build_monotone_min_seq 𝒰 hmin w hw_mem
  choose u_n hu_n_mem hu_n_le using hseq
  exact interchangeability_bochner_ge_of_approx P X hX v hv hC 𝒰 h𝒰_meas hu₀ hu₀_int w hw0
    hw_mem hw_tend u_n hu_n_mem fun n x ↦
      Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj ↦
        hv_mono x _ _ (hu_n_le n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x)

/-- **Monotone objective interchangeability** (Proposition 2.8): if `u ↦ v(x, u)` is
componentwise monotone for every `x`, `𝒰` is closed under componentwise `min`, and every
`u ∈ 𝒰` gives an integrable objective, then
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] = inf_{u ∈ 𝒰} 𝔼[v(X, u(X))]`. -/
theorem interchangeability_eq_of_monotone {t d : ℕ} (X : Ω → Fin t → ℝ) (hX : Measurable X)
    (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ) (hv : Measurable (Function.uncurry v))
    (hv_bdd : ∃ C : ℝ, ∀ x u, C ≤ v x u)
    (hv_mono : ∀ x u₁ u₂, u₁ ≤ u₂ → v x u₁ ≤ v x u₂)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (hmin : ∀ u₁ ∈ 𝒰, ∀ u₂ ∈ 𝒰, (fun x i ↦ min (u₁ x i) (u₂ x i)) ∈ 𝒰)
    (hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) :
    ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P =
      sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) '' 𝒰) := by
  obtain ⟨u₀, hu₀⟩ := h𝒰_ne
  have hsub : {u ∈ 𝒰 | Integrable (fun ω ↦ v (X ω) (u (X ω))) P} = 𝒰 :=
    Set.ext fun u ↦ ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, hInt u hu⟩⟩
  simpa only [hsub] using
    interchangeability_eq_of_monotone_exists_integrable P X hX v hv hv_bdd hv_mono 𝒰 h𝒰_meas
      hmin ⟨u₀, hu₀, hInt u₀ hu₀⟩

/-- Extended-value Lebesgue integral (`∫⁻`) version of Proposition 2.8 (monotone objective
interchangeability). -/
theorem interchangeability_lintegral_eq_of_monotone {t d : ℕ} (X : Ω → Fin t → ℝ)
    (hX : Measurable X) (v : (Fin t → ℝ) → (Fin d → ℝ) → ℝ)
    (hv : Measurable (Function.uncurry v)) {C : ℝ} (hv_bdd : ∀ x u, C ≤ v x u)
    (hv_mono : ∀ x u₁ u₂, u₁ ≤ u₂ → v x u₁ ≤ v x u₂)
    (𝒰 : Set ((Fin t → ℝ) → (Fin d → ℝ))) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (hmin : ∀ u₁ ∈ 𝒰, ∀ u₂ ∈ 𝒰, (fun x i ↦ min (u₁ x i) (u₂ x i)) ∈ 𝒰)
    (hfin₀ : ∃ u₀ ∈ 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u₀ (X ω)) - C) ∂P ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal
        (familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω - C) ∂P =
      ⨅ u : 𝒰, ∫⁻ ω, ENNReal.ofReal (v (X ω) (u.1 (X ω)) - C) ∂P := by
  refine le_antisymm (interchangeability_lintegral_le P X hX v hv hv_bdd 𝒰 h𝒰_meas) ?_
  obtain ⟨u₀, hu₀, hu₀_fin⟩ := hfin₀
  obtain ⟨w, hw0, hw_mem, hw_tend⟩ :=
    exists_runningMin_seq_with_head P hX hv ⟨C, hv_bdd⟩ h𝒰_meas hu₀
  have hseq := build_monotone_min_seq 𝒰 hmin w hw_mem
  choose u_n hu_n_mem hu_n_le using hseq
  exact interchangeability_lintegral_ge_of_approx P X hX v hv 𝒰 h𝒰_meas hu₀_fin w hw0 hw_mem
    hw_tend u_n hu_n_mem fun n x ↦ Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦
      hv_mono x _ _ (hu_n_le n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x)

end MonotoneInterchangeability

/-! ### 5. Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma bernoulli_half_singleton_ne_zero (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} ≠ 0 := by
  cases b
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    intro h
    have h1 := congrArg ENNReal.toReal h
    simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      ENNReal.toReal_zero] at h1
    norm_num at h1
  · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]
    intro h
    have h1 := congrArg ENNReal.toReal h
    simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal, ENNReal.toReal_zero] at h1
    norm_num at h1

private lemma bernoulli_half_ae_eq_zero_of_bounds
    (X : Bool → Fin 1 → ℝ) (v : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
    (hv : Measurable (Function.uncurry v)) (hv_nonneg : ∀ x u, 0 ≤ v x u)
    (𝒰 : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ))) (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
    (h_true : ∃ u ∈ 𝒰, v (X true) (u (X true)) = 0)
    (h_false : ∃ u ∈ 𝒰, v (X false) (u (X false)) = 0) :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    ∫ b, familyEssInf P ((fun u b' ↦ v (X b') (u (X b'))) '' 𝒰) b ∂P = 0 := by
  intro P
  let ℱ : Set (Bool → ℝ) := (fun u b' ↦ v (X b') (u (X b'))) '' 𝒰
  have hℱ_meas := aemeasurable_comp_family P (Measurable.of_discrete (f := X)) hv h𝒰_meas
  have hL := lower_bound_comp_family P X (v := v) ⟨0, fun x u ↦ hv_nonneg x u⟩ 𝒰
  have h0_le : (0 : Bool → ℝ) ≤ᵐ[P] familyEssInf P ℱ := by
    refine ae_le_familyEssInf (h𝒰_ne.image _) hℱ_meas hL aemeasurable_const ?_
    rintro _ ⟨u, _, rfl⟩; exact ae_of_all _ fun b ↦ hv_nonneg (X b) (u (X b))
  have h_pt_le : ∀ b : Bool, ∀ u ∈ 𝒰, v (X b) (u (X b)) = 0 → familyEssInf P ℱ b ≤ 0 := by
    intro b u hu hub0
    by_contra hlt; push Not at hlt
    have hsub : ({b} : Set Bool) ⊆ {b' | ¬ familyEssInf P ℱ b' ≤ v (X b') (u (X b'))} := by
      intro b' hb' hle; rw [Set.mem_singleton_iff.mp hb', hub0] at hle; linarith
    exact bernoulli_half_singleton_ne_zero b
      (measure_mono_null hsub (ae_iff.mp (familyEssInf_ae_le hℱ_meas hL ⟨u, hu, rfl⟩)))
  obtain ⟨ut, hut, hut0⟩ := h_true
  obtain ⟨uf, huf, huf0⟩ := h_false
  have h_ge0 : ∀ b : Bool, 0 ≤ familyEssInf P ℱ b := fun b ↦ by
    by_contra hlt; push Not at hlt
    have hsub : ({b} : Set Bool) ⊆ {b' | ¬ (0 : Bool → ℝ) b' ≤ familyEssInf P ℱ b'} := by
      intro b' hb' hle; rw [Set.mem_singleton_iff.mp hb'] at hle
      exact absurd hle (not_le_of_gt hlt)
    exact bernoulli_half_singleton_ne_zero b (measure_mono_null hsub (ae_iff.mp h0_le))
  have hae : familyEssInf P ℱ =ᵐ[P] 0 := ae_of_all _ fun b ↦ by
    cases b
    · exact le_antisymm (h_pt_le false uf huf huf0) (h_ge0 false)
    · exact le_antisymm (h_pt_le true ut hut hut0) (h_ge0 true)
  rw [integral_congr_ae hae]; simp

/-- **Sharpness of `σ(𝒰)`-measurability in Proposition 2.7**: on a fair Bernoulli probability
space `Bool` with `X b 0 = if b then 1 else 0` and quadratic objective `v(x, u) = (x₀ - u₀)²`,
the class `𝒰` of all constant policies is decomposable (`IsDecomposableFun 𝒰`), yet
`generatedSigma 𝒰 = ⊥` (so `¬ inferInstance ≤ generatedSigma 𝒰`), and strict inequality
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] = 0 < 1 / 4 = inf_{u ∈ 𝒰} 𝔼[v(X, u(X))]` holds. -/
theorem interchangeability_strict_lt_of_const_policies :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else 0
    let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x u ↦ (x 0 - u 0) ^ 2
    let 𝒰 : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) := {u | ∃ c : Fin 1 → ℝ, u = fun _ ↦ c}
    IsDecomposableFun 𝒰 ∧
      generatedSigma 𝒰 = ⊥ ∧
      ¬ (inferInstance : MeasurableSpace (Fin 1 → ℝ)) ≤ generatedSigma 𝒰 ∧
      ∫ b, familyEssInf P ((fun u b' ↦ v (X b') (u (X b'))) '' 𝒰) b ∂P = 0 ∧
      sInf ((fun u ↦ ∫ b, v (X b) (u (X b)) ∂P) '' 𝒰) = 1 / 4 ∧
      ∫ b, familyEssInf P ((fun u b' ↦ v (X b') (u (X b'))) '' 𝒰) b ∂P <
        sInf ((fun u ↦ ∫ b, v (X b) (u (X b)) ∂P) '' 𝒰) := by
  intro P X v 𝒰
  have hsig_bot : generatedSigma 𝒰 = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [generatedSigma_le_iff]; rintro _ ⟨c, rfl⟩; exact measurable_const
  have hdec : IsDecomposableFun 𝒰 := fun A hA u₁ hu₁ u₂ hu₂ ↦ by
    rw [hsig_bot] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simpa using hu₂
    · simpa using hu₁
  have hnot_le : ¬ (inferInstance : MeasurableSpace (Fin 1 → ℝ)) ≤ generatedSigma 𝒰 := by
    intro hle; rw [hsig_bot] at hle
    rcases MeasurableSpace.measurableSet_bot_iff.mp (hle _ (measurableSet_singleton 0)) with h1 | h1
    · exact Set.singleton_ne_empty _ h1
    · have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) :=
        h1 ▸ Set.mem_univ _
      have h01 : (1 : ℝ) = 0 := congrFun (Set.mem_singleton_iff.mp hmem) 0
      norm_num at h01
  have h_ess_int : ∫ b, familyEssInf P ((fun u b' ↦ v (X b') (u (X b'))) '' 𝒰) b ∂P = 0 :=
    bernoulli_half_ae_eq_zero_of_bounds X v (by fun_prop) (fun _ _ ↦ sq_nonneg _) 𝒰
      ⟨_, 0, rfl⟩ (fun _ ⟨_, hc⟩ ↦ hc ▸ measurable_const)
      ⟨fun _ _ ↦ 1, ⟨fun _ ↦ 1, rfl⟩, by simp [X, v]⟩
      ⟨fun _ ↦ 0, ⟨0, rfl⟩, by simp [X, v]⟩
  have h_eval : ∀ c : Fin 1 → ℝ, ∫ b, v (X b) c ∂P = (c 0 - 1 / 2) ^ 2 + 1 / 4 := fun c ↦ by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [X, v, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
    norm_num
    ring
  have h_sInf : sInf ((fun u ↦ ∫ b, v (X b) (u (X b)) ∂P) '' 𝒰) = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨1 / 4, ?_⟩ ⟨fun _ _ ↦ 1 / 2, ⟨fun _ ↦ 1 / 2, rfl⟩, ?_⟩
      · rintro _ ⟨u, ⟨c, rfl⟩, rfl⟩; dsimp only; rw [h_eval c]; linarith [sq_nonneg (c 0 - 1 / 2)]
      · dsimp only; rw [h_eval (fun _ ↦ 1 / 2)]; norm_num
    · refine le_csInf ⟨_, fun _ ↦ 0, ⟨0, rfl⟩, rfl⟩ ?_
      rintro _ ⟨u, ⟨c, rfl⟩, rfl⟩; dsimp only; rw [h_eval c]; linarith [sq_nonneg (c 0 - 1 / 2)]
  refine ⟨hdec, hsig_bot, hnot_le, h_ess_int, h_sInf, ?_⟩
  rw [h_ess_int, h_sInf]; norm_num

/-- **Sharpness of decomposability in Proposition 2.7**: on a fair Bernoulli probability space
`Bool` with `X b 0 = if b then 1 else 0` and objective `v(x, u) = u₀²`, the two-element policy
class `𝒰 = {id, fun x i ↦ 1 - x i}` generates the full Borel $\sigma$-algebra (`inferInstance ≤
generatedSigma 𝒰`) yet fails decomposability (`¬ IsDecomposableFun 𝒰`), giving strict inequality
`𝔼[essinf_{u ∈ 𝒰} v(X, u(X))] = 0 < 1 / 2 = inf_{u ∈ 𝒰} 𝔼[v(X, u(X))]`. -/
theorem interchangeability_strict_lt_of_not_isDecomposable :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else 0
    let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ u ↦ (u 0) ^ 2
    let u₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id
    let u₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x i ↦ 1 - x i
    let 𝒰 : Set ((Fin 1 → ℝ) → (Fin 1 → ℝ)) := {u₁, u₂}
    (inferInstance : MeasurableSpace (Fin 1 → ℝ)) ≤ generatedSigma 𝒰 ∧
      ¬ IsDecomposableFun 𝒰 ∧
      ∫ b, familyEssInf P ((fun u b' ↦ v (X b') (u (X b'))) '' 𝒰) b ∂P = 0 ∧
      sInf ((fun u ↦ ∫ b, v (X b) (u (X b)) ∂P) '' 𝒰) = 1 / 2 ∧
      ∫ b, familyEssInf P ((fun u b' ↦ v (X b') (u (X b'))) '' 𝒰) b ∂P <
        sInf ((fun u ↦ ∫ b, v (X b) (u (X b)) ∂P) '' 𝒰) := by
  intro P X v u₁ u₂ 𝒰
  have hsig : (inferInstance : MeasurableSpace (Fin 1 → ℝ)) ≤ generatedSigma 𝒰 := by
    have hm_id : Measurable[generatedSigma 𝒰] u₁ :=
      measurable_generatedSigma_of_mem (Set.mem_insert u₁ {u₂})
    simpa only [u₁, measurable_iff_comap_le, MeasurableSpace.comap_id] using hm_id
  have hnot_dec : ¬ IsDecomposableFun 𝒰 := by
    intro hdec
    let A : Set (Fin 1 → ℝ) := {x | x 0 = 0}
    have hA : MeasurableSet[generatedSigma 𝒰] A :=
      hsig _ ((continuous_apply (0 : Fin 1)).measurable (measurableSet_singleton 0))
    have hmem := hdec.piecewise hA (Set.mem_insert u₁ {u₂})
      (Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂))
    let f := A.piecewise u₁ u₂
    have hf_0 : f 0 0 = 0 := by
      have h0A : (0 : Fin 1 → ℝ) ∈ A := by simp [A]
      simp [f, Set.piecewise_eq_of_mem _ _ _ h0A, u₁]
    have hf_1 : f (fun _ ↦ 1) 0 = 0 := by
      have h1A : (fun _ : Fin 1 ↦ (1 : ℝ)) ∉ A := by simp [A]
      simp [f, Set.piecewise_eq_of_notMem _ _ _ h1A, u₂]
    rcases Set.mem_insert_iff.mp hmem with h | h
    · have heq := congrFun (congrFun h (fun _ ↦ 1)) 0
      dsimp only [f] at hf_1; rw [hf_1] at heq; norm_num [u₁] at heq
    · have heq := congrFun (congrFun (Set.mem_singleton_iff.mp h) 0) 0
      dsimp only [f] at hf_0; rw [hf_0] at heq; norm_num [u₂] at heq
  have h𝒰_meas : ∀ u ∈ 𝒰, Measurable u := fun u hu ↦ by
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact measurable_id
    · rw [Set.mem_singleton_iff.mp h]
      exact measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have h_ess_int : ∫ b, familyEssInf P ((fun u b' ↦ v (X b') (u (X b'))) '' 𝒰) b ∂P = 0 :=
    bernoulli_half_ae_eq_zero_of_bounds X v (by fun_prop) (fun _ _ ↦ sq_nonneg _) 𝒰
      ⟨u₁, Set.mem_insert u₁ {u₂}⟩ h𝒰_meas
      ⟨u₂, Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂), by simp [X, v, u₂]⟩
      ⟨u₁, Set.mem_insert u₁ {u₂}, by simp [X, v, u₁]⟩
  have h_int1 : ∫ b, v (X b) (u₁ (X b)) ∂P = 1 / 2 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [X, v, u₁, id_eq, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    norm_num
  have h_int2 : ∫ b, v (X b) (u₂ (X b)) ∂P = 1 / 2 := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [X, v, u₂, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    norm_num
  have h_sInf : sInf ((fun u ↦ ∫ b, v (X b) (u (X b)) ∂P) '' 𝒰) = 1 / 2 := by
    have himg : (fun u ↦ ∫ b, v (X b) (u (X b)) ∂P) '' 𝒰 = {1 / 2} := by
      ext r
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, 𝒰]
      constructor
      · rintro ⟨u, rfl | rfl, rfl⟩
        · exact h_int1
        · exact h_int2
      · rintro rfl; exact ⟨u₁, Or.inl rfl, h_int1⟩
    rw [himg, csInf_singleton]
  refine ⟨hsig, hnot_dec, h_ess_int, h_sInf, ?_⟩
  rw [h_ess_int, h_sInf]; norm_num

end SharpnessCounterexamples

section PositiveWitness

/-- **Positive joint-hypothesis witness for Proposition 2.7**:
on the fair Bernoulli probability space `Bool` with non-constant state
`X b = ![if b then 1 else 0, 0]`, bounded nonnegative quadratic objective
`v(x, u) = min 2 ((x₀ - u₀)² + (x₁ - u₁)²)`, and the full class `𝒰 = {u | Measurable u}` of
Borel-measurable policies, all hypotheses of `interchangeability_eq_of_isDecomposable` hold
jointly and the interchangeability equality holds unconditionally. -/
theorem interchangeability_witness_bernoulli :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![if b then 1 else 0, 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
      fun x u ↦ min 2 ((x 0 - u 0) ^ 2 + (x 1 - u 1) ^ 2)
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) := {u | Measurable u}
    IsProbabilityMeasure P ∧
      (∀ b : Bool, P {b} ≠ 0) ∧
      Measurable X ∧
      X true ≠ X false ∧
      Measurable (Function.uncurry v) ∧
      (∀ x u, 0 ≤ v x u) ∧
      (∀ x u, v x u ≤ 2) ∧
      𝒰.Nonempty ∧
      IsDecomposableFun 𝒰 ∧
      (inferInstance : MeasurableSpace (Fin 2 → ℝ)) ≤ generatedSigma 𝒰 ∧
      (∀ u ∈ 𝒰, Measurable u) ∧
      (∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P) ∧
      ∫ ω, familyEssInf P ((fun u ω ↦ v (X ω) (u (X ω))) '' 𝒰) ω ∂P =
        sInf ((fun u ↦ ∫ ω, v (X ω) (u (X ω)) ∂P) '' 𝒰) := by
  intro P X v 𝒰
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hP_ne : ∀ b : Bool, P {b} ≠ 0 := bernoulli_half_singleton_ne_zero
  have hX : Measurable X := Measurable.of_discrete
  have hX_ne : X true ≠ X false :=
    fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [X] using congrFun h 0)
  have hv_meas : Measurable (Function.uncurry v) :=
    measurable_const.min
      (((((measurable_pi_apply 0).comp measurable_fst).sub
        ((measurable_pi_apply 0).comp measurable_snd)).pow_const 2).add
        ((((measurable_pi_apply 1).comp measurable_fst).sub
          ((measurable_pi_apply 1).comp measurable_snd)).pow_const 2))
  have hv_nonneg : ∀ x u, 0 ≤ v x u :=
    fun _ _ ↦ le_min (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hv_le : ∀ x u, v x u ≤ 2 := fun _ _ ↦ min_le_left _ _
  have h𝒰_ne : 𝒰.Nonempty := ⟨id, measurable_id⟩
  have h𝒰_meas : ∀ u ∈ 𝒰, Measurable u := fun _ hu ↦ hu
  have h𝒰_sig_le : generatedSigma 𝒰 ≤ (inferInstance : MeasurableSpace (Fin 2 → ℝ)) :=
    (generatedSigma_le_iff _ _).mpr h𝒰_meas
  have h𝒰_dec : IsDecomposableFun 𝒰 := fun A hA _ hu₁ _ hu₂ ↦ by
    let _ := Classical.decPred (· ∈ A)
    exact Measurable.piecewise (h𝒰_sig_le A hA) (h𝒰_meas _ hu₁) (h𝒰_meas _ hu₂)
  have h𝒰_sig : (inferInstance : MeasurableSpace (Fin 2 → ℝ)) ≤ generatedSigma 𝒰 := by
    have hm_id : Measurable[generatedSigma 𝒰] (id : (Fin 2 → ℝ) → Fin 2 → ℝ) :=
      measurable_generatedSigma_of_mem (measurable_id : id ∈ 𝒰)
    simpa only [measurable_iff_comap_le, MeasurableSpace.comap_id] using hm_id
  have hInt : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (u (X ω))) P := fun _ hu ↦
    (integrable_const (2 : ℝ)).mono'
      (measurable_comp_of_measurable hX hv_meas (h𝒰_meas _ hu)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hv_nonneg _ _)]
        exact hv_le _ _)
  refine ⟨hP_prob, hP_ne, hX, hX_ne, hv_meas, hv_nonneg, hv_le, h𝒰_ne, h𝒰_dec, h𝒰_sig,
    h𝒰_meas, hInt, ?_⟩
  exact interchangeability_eq_of_isDecomposable P X hX v hv_meas ⟨0, hv_nonneg⟩
    𝒰 h𝒰_ne h𝒰_meas h𝒰_dec h𝒰_sig hInt

end PositiveWitness

end Papers.arxiv_2102_07464
