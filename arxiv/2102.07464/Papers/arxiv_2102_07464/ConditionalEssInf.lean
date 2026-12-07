module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.FamilyEssInf
import Papers.arxiv_2102_07464.Defs

/-!
# Conditional Essential Infima and Measurable Lower Envelopes

This module formalizes Section 2.2 (Remarks 2.3–2.5) of Paul Dommel and Alois Pichler,
*Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`), developing
Doob–Dynkin factorizations of conditional essential infima, $\sigma(X)$-measurable lower
envelopes, and the trivial $\sigma$-algebra caveat.

## Main declarations

- **Conditional essential infimum and lower envelopes**:
  `exists_measurable_comp_familyEssInf_trim`, `condFamilyEssInf`,
  `measurable_condFamilyEssInf`, `condFamilyEssInf_comp_eq`, `condFamilyEssInf_comp_ae_le`,
  `ae_le_condFamilyEssInf_comp`, `isFamilyEssInf_condFamilyEssInf_comp`,
  `condFamilyEssInf_comp_ae_unique`, `exists_antitone_seq_tendsto_ae_condFamilyEssInf`,
  `exists_measurable_family_lowerEnvelope_comp`, `exists_measurable_lowerEnvelope_comp`,
  `condLowerEnvelope`, `measurable_condLowerEnvelope`, `condLowerEnvelope_comp_ae_le`,
  `ae_le_condLowerEnvelope_comp`, `condLowerEnvelope_comp_ae_unique`,
  `condLowerEnvelope_comp_ae_eq_self`, `essInf_const_isBotLowerEnvelope`,
  `bot_lowerEnvelope_eq_const_essInf`, `exists_bot_lowerEnvelope_eq_essInf`,
  `bot_familyLowerEnvelope_eq_const_sInf_essInf`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Section 2.2):

- Remark 2.3 and conditional Doob–Dynkin factorization (lines 312–316):
  `condFamilyEssInf`, `condFamilyEssInf_comp_eq`, `isFamilyEssInf_condFamilyEssInf_comp`,
  `exists_antitone_seq_tendsto_ae_condFamilyEssInf`.
- Remark (singleton `σ(X)`-measurable envelope, lines 317–322):
  `exists_measurable_lowerEnvelope_comp`, `condLowerEnvelope`, `condLowerEnvelope_comp_ae_le`,
  `ae_le_condLowerEnvelope_comp`, `condLowerEnvelope_comp_ae_eq_self`.
- Remark (trivial `σ`-algebra caveat, lines 324–330): `essInf_const_isBotLowerEnvelope`,
  `bot_lowerEnvelope_eq_const_essInf`, `exists_bot_lowerEnvelope_eq_essInf`,
  `bot_familyLowerEnvelope_eq_const_sInf_essInf`.
-/

public section

namespace Papers.arxiv_2102_07464

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

section PrivateHelpers

private lemma isCoboundedUnder_ge_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae P) U := by
  have h_not_all : ¬ ∀ n : ℕ, (fun _ : Ω ↦ (n : ℝ)) ≤ᵐ[P] U := by
    intro hall
    have h_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, (n : ℝ) ≤ U ω := ae_all_iff.mpr hall
    have hne : {ω : Ω | ∀ n : ℕ, (n : ℝ) ≤ U ω}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : P Set.univ = 0 := by
        rw [← (by rw [hempty, Set.compl_empty] : {ω : Ω | ∀ n : ℕ, (n : ℝ) ≤ U ω}ᶜ = Set.univ)]
        exact ae_iff.mp h_ae
      rw [measure_univ] at h0; exact one_ne_zero h0
    obtain ⟨ω₀, hω₀⟩ := hne
    obtain ⟨n, hn⟩ := exists_nat_gt (U ω₀)
    exact (not_lt_of_ge (hω₀ n)) hn
  push Not at h_not_all
  obtain ⟨M, hM⟩ := h_not_all
  refine ⟨(M : ℝ), fun a ha ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact hM (ha.mono fun _ hω ↦ (le_of_lt hlt).trans hω)

private lemma ae_const_le_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b : ℝ} : ((fun _ : Ω ↦ a) ≤ᵐ[P] fun _ ↦ b) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ae_of_all _ fun _ ↦ h⟩
  by_contra hlt
  have h0 : P Set.univ = 0 := by
    rw [← (by ext ω; simp [hlt] : {ω : Ω | ¬ a ≤ b} = Set.univ)]
    exact ae_iff.mp h
  rw [measure_univ] at h0; exact one_ne_zero h0


end PrivateHelpers

/-! ### 1. Conditional Essential Infima and Measurable Lower Envelopes (Section 2.2) -/

section ConditionalEssInf

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Doob–Dynkin factorization of conditional essential infima** (Section 2.2): for any
measurable random vector `X : Ω → (Fin d → ℝ)` and any family `𝒰 : Set (Ω → ℝ)`, the
`σ(X)`-essential infimum `familyEssInf (P.trim hX.comap_le) 𝒰` factors as `φ ∘ X` for a
Borel-measurable function `φ : (Fin d → ℝ) → ℝ`. -/
theorem exists_measurable_comp_familyEssInf_trim {d : ℕ} (P : Measure Ω)
    (X : Ω → Fin d → ℝ) (hX : Measurable X) (𝒰 : Set (Ω → ℝ)) :
    ∃ φ : (Fin d → ℝ) → ℝ, Measurable φ ∧
      familyEssInf (P.trim hX.comap_le) 𝒰 = φ ∘ X :=
  doobDynkin_exists_measurable_comp_real.mp (measurable_familyEssInf (P.trim hX.comap_le) 𝒰)

/-- Canonical Borel-measurable representative `essinf_{U ∈ 𝒰} (U | X) : (Fin d → ℝ) → ℝ` of the
conditional essential infimum `familyEssInf (P.trim hX.comap_le) 𝒰`, satisfying
`condFamilyEssInf P X hX 𝒰 ∘ X = familyEssInf (P.trim hX.comap_le) 𝒰`. -/
noncomputable def condFamilyEssInf {d : ℕ} (P : Measure Ω) (X : Ω → Fin d → ℝ)
    (hX : Measurable X) (𝒰 : Set (Ω → ℝ)) : (Fin d → ℝ) → ℝ :=
  (exists_measurable_comp_familyEssInf_trim P X hX 𝒰).choose

/-- `condFamilyEssInf P X hX 𝒰` is Borel-measurable. -/
@[fun_prop]
theorem measurable_condFamilyEssInf {d : ℕ} (P : Measure Ω) (X : Ω → Fin d → ℝ)
    (hX : Measurable X) (𝒰 : Set (Ω → ℝ)) :
    Measurable (condFamilyEssInf P X hX 𝒰) :=
  (exists_measurable_comp_familyEssInf_trim P X hX 𝒰).choose_spec.1

/-- Factorization identity: `condFamilyEssInf P X hX 𝒰 ∘ X` equals
`familyEssInf (P.trim hX.comap_le) 𝒰` everywhere. -/
theorem condFamilyEssInf_comp_eq {d : ℕ} (P : Measure Ω) (X : Ω → Fin d → ℝ)
    (hX : Measurable X) (𝒰 : Set (Ω → ℝ)) :
    condFamilyEssInf P X hX 𝒰 ∘ X = familyEssInf (P.trim hX.comap_le) 𝒰 :=
  (exists_measurable_comp_familyEssInf_trim P X hX 𝒰).choose_spec.2.symm

/-- Lower-bound property of `condFamilyEssInf P X hX 𝒰 ∘ X` for any family of `σ(X)`-a.e.
measurable functions bounded below by a `σ(X)`-a.e. measurable function. -/
theorem condFamilyEssInf_comp_ae_le {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) {𝒰 : Set (Ω → ℝ)}
    (h𝒰_meas : ∀ U ∈ 𝒰,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        U (P.trim hX.comap_le))
    (hL : ∃ L : Ω → ℝ,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L (P.trim hX.comap_le) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[P] U)
    {U : Ω → ℝ} (hU : U ∈ 𝒰) :
    condFamilyEssInf P X hX 𝒰 ∘ X ≤ᵐ[P] U :=
  condFamilyEssInf_comp_eq P X hX 𝒰 ▸ familyEssInf_trim_ae_le hX.comap_le h𝒰_meas hL hU

/-- Greatest-lower-bound property: any `σ(X)`-a.e. measurable function lying `P`-a.e. below every
`U ∈ 𝒰` lies `P`-a.e. below `condFamilyEssInf P X hX 𝒰 ∘ X`. -/
theorem ae_le_condFamilyEssInf_comp {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        U (P.trim hX.comap_le))
    (hL : ∃ L : Ω → ℝ,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L (P.trim hX.comap_le) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[P] U)
    {Z : Ω → ℝ}
    (hZ : AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
      Z (P.trim hX.comap_le))
    (hZU : ∀ U ∈ 𝒰, Z ≤ᵐ[P] U) :
    Z ≤ᵐ[P] condFamilyEssInf P X hX 𝒰 ∘ X :=
  condFamilyEssInf_comp_eq P X hX 𝒰 ▸
    ae_le_familyEssInf_trim hX.comap_le h𝒰_ne h𝒰_meas hL hZ hZU

/-- Complete characterization of `condFamilyEssInf P X hX 𝒰`: it is Borel-measurable, its
composition with `X` is `σ(X)`-measurable, `≤ᵐ[P] U` for all `U ∈ 𝒰`, and dominates `P`-a.e.
every `σ(X)`-a.e. measurable lower bound `Z`. -/
theorem isFamilyEssInf_condFamilyEssInf_comp {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        U (P.trim hX.comap_le))
    (hL : ∃ L : Ω → ℝ,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L (P.trim hX.comap_le) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[P] U) :
    Measurable (condFamilyEssInf P X hX 𝒰) ∧
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        (condFamilyEssInf P X hX 𝒰 ∘ X) ∧
      (∀ U ∈ 𝒰, condFamilyEssInf P X hX 𝒰 ∘ X ≤ᵐ[P] U) ∧
      ∀ Z : Ω → ℝ,
        AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
          Z (P.trim hX.comap_le) →
        (∀ U ∈ 𝒰, Z ≤ᵐ[P] U) → Z ≤ᵐ[P] condFamilyEssInf P X hX 𝒰 ∘ X :=
  ⟨measurable_condFamilyEssInf P X hX 𝒰,
    (measurable_condFamilyEssInf P X hX 𝒰).comp (comap_measurable X),
    fun _ hU ↦ condFamilyEssInf_comp_ae_le P X hX h𝒰_meas hL hU,
    fun _ hZ hZU ↦ ae_le_condFamilyEssInf_comp P X hX h𝒰_ne h𝒰_meas hL hZ hZU⟩

/-- Uniqueness `P`-almost everywhere (and `P.map X`-almost everywhere) for Doob–Dynkin
representatives of the conditional essential infimum. -/
theorem condFamilyEssInf_comp_ae_unique {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        U (P.trim hX.comap_le))
    (hL : ∃ L : Ω → ℝ,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L (P.trim hX.comap_le) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[P] U)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : Measurable ψ)
    (hψ_le : ∀ U ∈ 𝒰, ψ ∘ X ≤ᵐ[P] U)
    (hψ_max : ∀ Z : Ω → ℝ,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        Z (P.trim hX.comap_le) →
      (∀ U ∈ 𝒰, Z ≤ᵐ[P] U) → Z ≤ᵐ[P] ψ ∘ X) :
    ψ ∘ X =ᵐ[P] condFamilyEssInf P X hX 𝒰 ∘ X ∧
      ψ =ᵐ[P.map X] condFamilyEssInf P X hX 𝒰 := by
  have h1 : ψ ∘ X ≤ᵐ[P] condFamilyEssInf P X hX 𝒰 ∘ X :=
    ae_le_condFamilyEssInf_comp P X hX h𝒰_ne h𝒰_meas hL
      (hψ.comp (comap_measurable X)).aemeasurable hψ_le
  have h2 : condFamilyEssInf P X hX 𝒰 ∘ X ≤ᵐ[P] ψ ∘ X :=
    hψ_max (condFamilyEssInf P X hX 𝒰 ∘ X)
      ((measurable_condFamilyEssInf P X hX 𝒰).comp (comap_measurable X)).aemeasurable
      fun _ hU ↦ condFamilyEssInf_comp_ae_le P X hX h𝒰_meas hL hU
  have hae : ψ ∘ X =ᵐ[P] condFamilyEssInf P X hX 𝒰 ∘ X := h1.antisymm h2
  refine ⟨hae, ?_⟩
  rw [Filter.EventuallyEq, ae_map_iff hX.aemeasurable
    (hψ.stronglyMeasurable.measurableSet_eq_fun
      (measurable_condFamilyEssInf P X hX 𝒰).stronglyMeasurable)]
  exact hae

/-- **Downward-directed monotone attainment for conditional essential infima** (Remark 2.3): if `𝒰`
is closed under pairwise minima, there exists a nonincreasing sequence `u : ℕ → Ω → ℝ` in `𝒰`
converging `P`-a.e. to `condFamilyEssInf P X hX 𝒰 ∘ X`. -/
theorem exists_antitone_seq_tendsto_ae_condFamilyEssInf {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Fin d → ℝ) (hX : Measurable X) {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X]
        U (P.trim hX.comap_le))
    (hL : ∃ L : Ω → ℝ,
      AEMeasurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L (P.trim hX.comap_le) ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[P] U)
    (hmin : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, (fun ω ↦ min (U ω) (V ω)) ∈ 𝒰) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ 𝒰) ∧ (∀ n ω, u (n + 1) ω ≤ u n ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (condFamilyEssInf P X hX 𝒰 (X ω))) := by
  have h_eq : (fun ω ↦ condFamilyEssInf P X hX 𝒰 (X ω)) =
      familyEssInf (P.trim hX.comap_le) 𝒰 :=
    condFamilyEssInf_comp_eq P X hX 𝒰
  simp_rw [congrFun h_eq]
  exact exists_antitone_seq_tendsto_ae_familyEssInf_trim hX.comap_le h𝒰_ne h𝒰_meas hL hmin

/-- **General `σ(X)`-measurable lower envelope of an arbitrary family**: for any nonempty family
`𝒰 : Set (Ω → ℝ)` (without requiring its elements to be `σ(X)`-measurable) bounded below
`P`-a.e. by a `σ(X)`-measurable function `L`, there exists a Borel-measurable
`φ : (Fin d → ℝ) → ℝ` such that `φ ∘ X` is the largest `σ(X)`-measurable lower bound of `𝒰`. -/
theorem exists_measurable_family_lowerEnvelope_comp {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Fin d → ℝ) (hX : Measurable X) {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧
      ∀ U ∈ 𝒰, L ≤ᵐ[P] U) :
    ∃ φ : (Fin d → ℝ) → ℝ, Measurable φ ∧ (∀ U ∈ 𝒰, φ ∘ X ≤ᵐ[P] U) ∧
      ∀ Z : Ω → ℝ,
        Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] Z →
        (∀ U ∈ 𝒰, Z ≤ᵐ[P] U) → Z ≤ᵐ[P] φ ∘ X := by
  obtain ⟨Y, hY_meas, hYU, hY_max⟩ :=
    exists_measurable_family_lowerEnvelope hX.comap_le h𝒰_ne hL
  obtain ⟨φ, hφ_meas, hY_eq⟩ := doobDynkin_exists_measurable_comp_real.mp hY_meas
  subst hY_eq
  refine ⟨φ, hφ_meas, hYU, fun Z hZ hZU ↦ hY_max Z hZ.aemeasurable hZU⟩

/-- **Singleton `σ(X)`-measurable envelope** (Remark 2.4): for any random variable `U : Ω → ℝ`
bounded below `P`-a.e. by a `σ(X)`-measurable function `L`, there exists a Borel-measurable map
`φ : (Fin d → ℝ) → ℝ` such that `φ ∘ X ≤ᵐ[P] U` and `Z ≤ᵐ[P] φ ∘ X` for every
`σ(X)`-measurable `Z` with `Z ≤ᵐ[P] U`. -/
theorem exists_measurable_lowerEnvelope_comp {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧ L ≤ᵐ[P] U) :
    ∃ φ : (Fin d → ℝ) → ℝ, Measurable φ ∧ φ ∘ X ≤ᵐ[P] U ∧
      ∀ Z : Ω → ℝ,
        Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] Z →
        Z ≤ᵐ[P] U → Z ≤ᵐ[P] φ ∘ X := by
  obtain ⟨Y, hY_meas, hYU, hY_max⟩ := exists_measurable_lowerEnvelope hX.comap_le U hL
  obtain ⟨φ, hφ_meas, hY_eq⟩ := doobDynkin_exists_measurable_comp_real.mp hY_meas
  subst hY_eq
  exact ⟨φ, hφ_meas, hYU, hY_max⟩

/-- Canonical Borel-measurable representative `essinf (U | X) : (Fin d → ℝ) → ℝ` of the singleton
`σ(X)`-measurable lower envelope of `U` (Remark 2.4). -/
noncomputable def condLowerEnvelope {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧ L ≤ᵐ[P] U) :
    (Fin d → ℝ) → ℝ :=
  (exists_measurable_lowerEnvelope_comp P X hX U hL).choose

/-- `condLowerEnvelope` is Borel-measurable. -/
@[fun_prop]
theorem measurable_condLowerEnvelope {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧ L ≤ᵐ[P] U) :
    Measurable (condLowerEnvelope P X hX U hL) :=
  (exists_measurable_lowerEnvelope_comp P X hX U hL).choose_spec.1

/-- `condLowerEnvelope P X hX U hL ∘ X` lies `P`-a.e. below `U`. -/
theorem condLowerEnvelope_comp_ae_le {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧ L ≤ᵐ[P] U) :
    condLowerEnvelope P X hX U hL ∘ X ≤ᵐ[P] U :=
  (exists_measurable_lowerEnvelope_comp P X hX U hL).choose_spec.2.1

/-- Greatest-lower-bound property of `condLowerEnvelope P X hX U hL ∘ X` among all
`σ(X)`-measurable functions below `U`. -/
theorem ae_le_condLowerEnvelope_comp {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧ L ≤ᵐ[P] U)
    {Z : Ω → ℝ}
    (hZ : Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] Z)
    (hZU : Z ≤ᵐ[P] U) :
    Z ≤ᵐ[P] condLowerEnvelope P X hX U hL ∘ X :=
  (exists_measurable_lowerEnvelope_comp P X hX U hL).choose_spec.2.2 Z hZ hZU

/-- Uniqueness `P`-almost everywhere of `condLowerEnvelope P X hX U hL ∘ X` among
`σ(X)`-measurable lower envelopes of `U`. -/
theorem condLowerEnvelope_comp_ae_unique {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧ L ≤ᵐ[P] U)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : Measurable ψ) (hψ_le : ψ ∘ X ≤ᵐ[P] U)
    (hψ_max : ∀ Z : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] Z →
      Z ≤ᵐ[P] U → Z ≤ᵐ[P] ψ ∘ X) :
    ψ ∘ X =ᵐ[P] condLowerEnvelope P X hX U hL ∘ X ∧
      ψ =ᵐ[P.map X] condLowerEnvelope P X hX U hL := by
  have h1 : ψ ∘ X ≤ᵐ[P] condLowerEnvelope P X hX U hL ∘ X :=
    ae_le_condLowerEnvelope_comp P X hX U hL (hψ.comp (comap_measurable X)) hψ_le
  have h2 : condLowerEnvelope P X hX U hL ∘ X ≤ᵐ[P] ψ ∘ X :=
    hψ_max (condLowerEnvelope P X hX U hL ∘ X)
      ((measurable_condLowerEnvelope P X hX U hL).comp (comap_measurable X))
      (condLowerEnvelope_comp_ae_le P X hX U hL)
  have hae := h1.antisymm h2
  refine ⟨hae, ?_⟩
  rw [Filter.EventuallyEq, ae_map_iff hX.aemeasurable
    (hψ.stronglyMeasurable.measurableSet_eq_fun
      (measurable_condLowerEnvelope P X hX U hL).stronglyMeasurable)]
  exact hae

/-- When `U` is already `σ(X)`-measurable, its `σ(X)`-measurable lower envelope
`condLowerEnvelope P X hX U hL ∘ X` agrees `P`-almost everywhere with `U` itself. -/
theorem condLowerEnvelope_comp_ae_eq_self {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin d → ℝ) (hX : Measurable X) {U : Ω → ℝ}
    (hU : Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] U)
    (hL : ∃ L : Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap X] L ∧ L ≤ᵐ[P] U) :
    condLowerEnvelope P X hX U hL ∘ X =ᵐ[P] U :=
  (condLowerEnvelope_comp_ae_le P X hX U hL).antisymm
    (ae_le_condLowerEnvelope_comp P X hX U hL hU EventuallyEq.rfl.le)

/-- **Trivial `σ`-algebra caveat** (Remark 2.5, universal property): for `m = ⊥` (`{∅, Ω}`) on a
probability space, the constant function `fun _ ↦ essInf U P` is a `⊥`-measurable lower envelope
of any `U : Ω → ℝ` bounded below `P`-a.e. by a constant `C`. -/
theorem essInf_const_isBotLowerEnvelope (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → ℝ)
    (hL : ∃ C : ℝ, (fun _ ↦ C) ≤ᵐ[P] U) :
    Measurable[⊥] (fun _ : Ω ↦ essInf U P) ∧
      ((fun _ : Ω ↦ essInf U P) ≤ᵐ[P] U) ∧
      ∀ Z : Ω → ℝ, Measurable[⊥] Z → Z ≤ᵐ[P] U → Z ≤ᵐ[P] fun _ : Ω ↦ essInf U P := by
  obtain ⟨C, hC⟩ := hL
  have h_bdd : IsBoundedUnder (· ≥ ·) (ae P) U := ⟨C, hC⟩
  have h_cobdd : IsCoboundedUnder (· ≥ ·) (ae P) U := isCoboundedUnder_ge_ae P U
  refine ⟨measurable_const, ae_essInf_le h_bdd, fun Z hZ hZU ↦ ?_⟩
  obtain ⟨c, rfl⟩ := eq_const_of_measurable_bot hZ
  exact ae_of_all _ fun _ ↦ le_essInf_of_ae_le c hZU h_cobdd

/-- Uniqueness for Remark 2.5: any `⊥`-measurable lower envelope `Y` of `U` on a probability space
equals the constant `essInf U P` everywhere. -/
theorem bot_lowerEnvelope_eq_const_essInf (P : Measure Ω) [IsProbabilityMeasure P]
    {U Y : Ω → ℝ} (hY_meas : Measurable[⊥] Y) (hYU : Y ≤ᵐ[P] U)
    (hY_max : ∀ Z : Ω → ℝ, Measurable[⊥] Z → Z ≤ᵐ[P] U → Z ≤ᵐ[P] Y) :
    ∀ ω, Y ω = essInf U P := by
  obtain ⟨y, rfl⟩ := eq_const_of_measurable_bot hY_meas
  have h_bdd : IsBoundedUnder (· ≥ ·) (ae P) U := ⟨y, hYU⟩
  have h_cobdd : IsCoboundedUnder (· ≥ ·) (ae P) U := isCoboundedUnder_ge_ae P U
  have hy_le : y ≤ essInf U P := le_essInf_of_ae_le y hYU h_cobdd
  have hess_le : essInf U P ≤ y := by
    have hae := hY_max (fun _ ↦ essInf U P) measurable_const (ae_essInf_le h_bdd)
    exact (ae_const_le_iff P).mp hae
  intro _
  exact le_antisymm hy_le hess_le

/-- Direct bridge between `MeasureTheory.exists_measurable_lowerEnvelope` at `m = ⊥` and
`essInf`: every witness `Y` produced by `exists_measurable_lowerEnvelope bot_le U` agrees
everywhere with `fun _ ↦ essInf U P`. -/
theorem exists_bot_lowerEnvelope_eq_essInf (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → ℝ)
    (hL : ∃ L : Ω → ℝ, Measurable[⊥] L ∧ L ≤ᵐ[P] U) :
    ∃ Y : Ω → ℝ, Measurable[⊥] Y ∧ Y ≤ᵐ[P] U ∧
      (∀ Z : Ω → ℝ, Measurable[⊥] Z → Z ≤ᵐ[P] U → Z ≤ᵐ[P] Y) ∧
      ∀ ω, Y ω = essInf U P := by
  obtain ⟨Y, hY_meas, hYU, hY_max⟩ := exists_measurable_lowerEnvelope bot_le U hL
  exact ⟨Y, hY_meas, hYU, hY_max, bot_lowerEnvelope_eq_const_essInf P hY_meas hYU hY_max⟩

/-- Family version of Remark 2.5: any `⊥`-measurable lower envelope `Y` of a nonempty family `𝒰`
uniformly bounded below `P`-a.e. by a constant `C` equals the constant scalar infimum
`sInf ((fun U ↦ essInf U P) '' 𝒰)` everywhere. -/
theorem bot_familyLowerEnvelope_eq_const_sInf_essInf (P : Measure Ω) [IsProbabilityMeasure P]
    {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty) (hC : ∃ C : ℝ, ∀ U ∈ 𝒰, (fun _ ↦ C) ≤ᵐ[P] U)
    {Y : Ω → ℝ} (hY_meas : Measurable[⊥] Y) (hYU : ∀ U ∈ 𝒰, Y ≤ᵐ[P] U)
    (hY_max : ∀ Z : Ω → ℝ, Measurable[⊥] Z → (∀ U ∈ 𝒰, Z ≤ᵐ[P] U) → Z ≤ᵐ[P] Y) :
    ∀ ω, Y ω = sInf ((fun U ↦ essInf U P) '' 𝒰) := by
  obtain ⟨y, rfl⟩ := eq_const_of_measurable_bot hY_meas
  obtain ⟨C, hC_le⟩ := hC
  let S : Set ℝ := (fun U ↦ essInf U P) '' 𝒰
  have hS_ne : S.Nonempty := h𝒰_ne.image _
  have hS_bdd : BddBelow S := by
    refine ⟨C, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    exact le_essInf_of_ae_le C (hC_le U hU) (isCoboundedUnder_ge_ae P U)
  have hy_le : y ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨U, hU, rfl⟩
    exact le_essInf_of_ae_le y (hYU U hU) (isCoboundedUnder_ge_ae P U)
  have hsInf_le : sInf S ≤ y := by
    have h_ae : ∀ U ∈ 𝒰, (fun _ : Ω ↦ sInf S) ≤ᵐ[P] U := fun U hU ↦ by
      have h1 : sInf S ≤ essInf U P := csInf_le hS_bdd ⟨U, hU, rfl⟩
      have h2 : (fun _ : Ω ↦ essInf U P) ≤ᵐ[P] U := ae_essInf_le ⟨C, hC_le U hU⟩
      filter_upwards [h2] with ω hω
      exact h1.trans hω
    exact (ae_const_le_iff P).mp (hY_max (fun _ ↦ sInf S) measurable_const h_ae)
  intro _
  exact le_antisymm hy_le hsInf_le

end ConditionalEssInf

end Papers.arxiv_2102_07464
