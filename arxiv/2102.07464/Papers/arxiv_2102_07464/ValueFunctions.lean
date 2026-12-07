module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Constructions.SuslinCaratheodory
public import PaperLib.MeasureTheory.Function.FamilyEssInf
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2102_07464.MultistageProblem
public import Papers.arxiv_2102_07464.StageCondExp

/-!
# Intermediate Value Functions and Value Processes

This module formalizes Sections 4.1–4.2 of Paul Dommel and Alois Pichler, *Foundations of
Multistage Stochastic Programming* (`arXiv:2102.07464v2`): jointly Borel-measurable, locally
Hölder versions of $v_t$ and $V_t$ (Definition 4.1, Theorem 4.2, Theorem 4.3, Remark 4.5) and
the general value processes $\boldsymbol{v}_t^U$ and $\boldsymbol{V}_t^U$ (Definition 4.6).

## Main declarations

- **Intermediate value functions (Definition 4.1, Theorem 4.2,
  Theorem 4.3, Remark 4.5)**: `rawStageLittleV`, `measurable_rawStageLittleV`,
  `isFamilyEssInf_rawStageLittleV`, `rawStageLittleV_local_bound_ae`,
  `gowrisankaran_measurable_suslin`, `gowrisankaran_measurable_suslin_of_isComplete`,
  `stageLittleV`, `measurable_stageLittleV`, `continuous_stageLittleV`,
  `exists_measurable_version_stageLittleV`, `stageLittleV_ae_eq_rawStageLittleV`,
  `stageLittleV_memHolderLocally`, `ae_forall_localHolder_stageLittleV`,
  `exists_measurable_version_stageLittleV_of_bddBelow`,
  `isStageHolderVersion_stageLittleV_of_bddBelow`,
  `exists_measurable_version_stageLittleV_of_lipschitz`, `ae_forall_bddBelow_stageLittleV`,
  `rawStageBigV`, `measurable_rawStageBigV`, `isFamilyEssInf_rawStageBigV`,
  `rawStageBigV_local_bound_ae`, `stageBigV`, `measurable_stageBigV`, `continuous_stageBigV`,
  `exists_measurable_version_stageBigV`, `stageBigV_ae_eq_rawStageBigV`,
  `stageBigV_memHolderLocally`, `ae_forall_localHolder_stageBigV`,
  `exists_measurable_version_stageBigV_of_bddBelow`,
  `isStageHolderVersion_stageBigV_of_bddBelow`,
  `exists_measurable_version_stageBigV_of_lipschitz`.
- **Value processes (Definition 4.6, Eq. (4.5), Eq. (4.6))**:
  `valueProcessLittle`, `valueProcessBig`, `measurable_valueProcessLittle`,
  `measurable_valueProcessBig`.
- **Intended-domain witness**: `exists_stageLittleV_and_stageBigV_witness_bernoulli`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Sections 4.1–4.2):

- Definition 4.1 (Eqs. (4.2)–(4.3)):
  `rawStageLittleV`, `stageLittleV`, `rawStageBigV`, `stageBigV`.
- Theorem 4.2 and Remark 4.5: `exists_measurable_version_stageLittleV`,
  `exists_measurable_version_stageBigV`, `exists_measurable_version_stageLittleV_of_lipschitz`,
  `exists_measurable_version_stageBigV_of_lipschitz`.
- Theorem 4.3: `gowrisankaran_measurable_suslin`,
  `gowrisankaran_measurable_suslin_of_isComplete`.
- Definition 4.6 (Eqs. (4.5)–(4.6)):
  `valueProcessLittle`, `valueProcessBig`.

## Implementation notes

See `Papers/arxiv-2102.07464/README.md` (`## Formalization Notes`, Note 3) for the domain
dimension in Eq. (4.4) and exponent scaling in Theorem 4.2.
-/

public section

namespace Papers.arxiv_2102_07464

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Intermediate value function $v_t$ (Definition 4.1, Theorems 4.2 & 4.3, Remark 4.5) -/
section StageLittleV
section LittleVDefs
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (P : Measure Ω) (X : Ω → Fin (T + 1) → ℝ) (v :
  (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ) (𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))) {t
  : ℕ} (ht : t ≤ T)

/-- Raw intermediate value function $v_t(x_{:t}, u_{:t})$ defined via `familyEssInf` over `u ∈ 𝒰`
on `(Fin (t + 1) → ℝ, prefixLaw P X t ht)` (Definition 4.1, Eq. (4.2)). -/
def rawStageLittleV (uPre : Fin (t + 1) → ℝ) : (Fin (t + 1) → ℝ) → ℝ :=
  familyEssInf (prefixLaw P X t ht) {f | ∃ u ∈ 𝒰, f = stageCondExpFun P X v ht uPre u}
/-- `rawStageLittleV P X v 𝒰 ht uPre` is Borel-measurable. -/
@[fun_prop]
theorem measurable_rawStageLittleV (uPre : Fin (t + 1) → ℝ) : Measurable (rawStageLittleV P X v 𝒰
    ht uPre) := measurable_familyEssInf _ _

/-- Canonical jointly Borel-measurable version `v_t(x_{:t}, u_{:t})` (Eq. (4.2)), continuous
in `u_{:t}` at every `x_{:t}` and locally Hölder when `v` satisfies `IsLocallyHolderInU`. -/
def stageLittleV : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → ℝ := by
  classical
  exact if h : ∃ vHat, IsStageHolderVersion (prefixLaw P X t ht) v
    (rawStageLittleV P X v 𝒰 ht) ((t : ℝ) + 2) vHat then h.choose else fun _ _ ↦ 0
/-- `stageLittleV P X v 𝒰 ht` is jointly Borel-measurable. -/
@[fun_prop]
theorem measurable_stageLittleV : Measurable (Function.uncurry (stageLittleV P X v 𝒰 ht)) := by
  classical
  dsimp only [stageLittleV]; split_ifs with h; exacts [h.choose_spec.1, measurable_const]
/-- `stageLittleV P X v 𝒰 ht x` is continuous in the control prefix at every `x`. -/
theorem continuous_stageLittleV (x : Fin (t + 1) → ℝ) : Continuous (stageLittleV P X v 𝒰 ht x) := by
  classical
  dsimp only [stageLittleV]; split_ifs with h; exacts [h.choose_spec.2.2.1 x, continuous_const]
end LittleVDefs
/-- Universal essential-infimum characterization of `rawStageLittleV P X v 𝒰 ht uPre`. -/
theorem isFamilyEssInf_rawStageLittleV {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)
    → ℝ} {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty) {t : ℕ} (ht : t ≤
    T) (uPre : Fin (t + 1) → ℝ) (hL : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t
    ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P X v ht uPre u) : IsFamilyEssInf
    (prefixLaw P X t ht) {f | ∃ u ∈ 𝒰, f = stageCondExpFun P X v ht uPre u} (rawStageLittleV P X v
    𝒰 ht uPre) := by
  obtain ⟨u₀, hu₀⟩ := h𝒰_ne; obtain ⟨L, hL_meas, hL_le⟩ := hL
  refine isFamilyEssInf_familyEssInf ⟨stageCondExpFun P X v ht uPre u₀, u₀, hu₀, rfl⟩
    (by rintro _ ⟨u, _, rfl⟩; exact (measurable_stageCondExpFun P X v ht uPre u).aemeasurable)
    ⟨L, hL_meas, by rintro _ ⟨u, hu, rfl⟩; exact hL_le u hu⟩
/-- Existence of a uniform `prefixLaw`-a.e. lower bound on `stageCondExpFun` at any `uPre` from
a lower bound at `0`. -/
theorem exists_lowerBound_stageCondExpFun_at_uPre {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P
    : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin
    (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ} (hv_meas : Measurable (Function.uncurry v))
    (hv_hold : IsLocallyHolderInU v C α δ) {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) {t : ℕ} (ht : t ≤ T) (hInt0 : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v
    (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u (X ω))))) P) (hL0 : ∃ L : (Fin (t + 1) → ℝ)
    → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P
    X v ht 0 u) (uPre : Fin (t + 1) → ℝ) : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw
    P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P X v ht uPre u := by
  obtain ⟨L₀, hL₀_meas, hL₀_le⟩ := hL0
  let M : ℝ := ((⌈dist 0 uPre / δ⌉₊ + 1 : ℕ) : ℝ) * (C * δ ^ α)
  refine ⟨fun x ↦ L₀ x - M, hL₀_meas.sub aemeasurable_const, fun u hu ↦ ?_⟩
  have hchain := localHolder_chain_bound_pi_ae (prefixLaw P X t ht)
    (F := fun w x ↦ stageCondExpFun P X v ht w u x) hv_hold.1 hv_hold.2.1 hv_hold.2.2.1
    (fun _ _ hw ↦ stageCondExpFun_local_bound_ae hX hv_meas hv_hold ht (h𝒰_meas u hu)
      (hInt0 u hu) hw) 0 uPre
  filter_upwards [hL₀_le u hu, hchain] with x hxL hle; linarith [(abs_sub_le_iff.mp hle).1]

/-- **Gowrisankaran's Suslin Carathéodory theorem**: every Carathéodory map $f : X \times Y \to A$
from a measurable space times a Suslin space with a locally finite measure $\lambda$ into a
pseudometrizable Borel space is measurable with respect to
$\tau \otimes \mathrm{nullMeasurableSpace}\,\lambda$. -/
theorem gowrisankaran_measurable_suslin {X Y A : Type*} [mX : MeasurableSpace X] [TopologicalSpace
    Y] [IsSuslinSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (lam : Measure Y)
    [IsLocallyFiniteMeasure lam] [TopologicalSpace A] [PseudoMetrizableSpace A] [mA :
    MeasurableSpace A] [BorelSpace A] {f : X × Y → A} (hf_meas : ∀ y : Y, Measurable (fun x ↦ f
    (x, y))) (hf_cont : ∀ x : X, Continuous (fun y ↦ f (x, y))) : Measurable[mX.prod
    (nullMeasurableSpace lam), mA] f :=
  measurable_suslin_of_continuous_of_measurable lam hf_cont hf_meas

/-- Complete-measure specialization of Gowrisankaran's Suslin Carathéodory theorem
(`Measurable f`). -/
theorem gowrisankaran_measurable_suslin_of_isComplete {X Y A : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [IsSuslinSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (lam :
    Measure Y) [IsLocallyFiniteMeasure lam] [lam.IsComplete] [TopologicalSpace A]
    [PseudoMetrizableSpace A] [MeasurableSpace A] [BorelSpace A] {f : X × Y → A} (hf_meas : ∀ y : Y,
    Measurable (fun x ↦ f (x, y))) (hf_cont : ∀ x : X, Continuous (fun y ↦ f (x, y))) : Measurable
    f :=
  measurable_suslin_of_continuous_of_measurable_of_isComplete lam hf_cont hf_meas

section LittleVHypotheses
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω →
  Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ}
  (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ) {𝒰 : Set
  ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u)
  {t : ℕ} (ht : t ≤ T) (hInt0 : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0
  (suffixVec t ht (u (X ω))))) P) (hL0 : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P
  X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P X v ht 0 u)
include hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0

/-- Local Hölder bound on `rawStageLittleV` passed through `familyEssInf`. -/
theorem rawStageLittleV_local_bound_ae {u₁ u₂ : Fin (t + 1) → ℝ} (hu₁₂ : dist u₁ u₂ ≤ δ) : ∀ᵐ x
    ∂prefixLaw P X t ht, |rawStageLittleV P X v 𝒰 ht u₁ x - rawStageLittleV P X v 𝒰 ht u₂ x| ≤ C *
    dist u₁ u₂ ^ α := by
  have h_half (a b : Fin (t + 1) → ℝ) (hab : dist a b ≤ δ) :
      (fun x ↦ rawStageLittleV P X v 𝒰 ht a x - C * dist a b ^ α) ≤ᵐ[prefixLaw P X t ht]
        rawStageLittleV P X v 𝒰 ht b := by
    have hEssA := isFamilyEssInf_rawStageLittleV h𝒰_ne ht a
      (exists_lowerBound_stageCondExpFun_at_uPre hX hv_meas hv_hold h𝒰_meas ht hInt0 hL0 a)
    have hEssB := isFamilyEssInf_rawStageLittleV h𝒰_ne ht b
      (exists_lowerBound_stageCondExpFun_at_uPre hX hv_meas hv_hold h𝒰_meas ht hInt0 hL0 b)
    refine hEssB.le_ae ((measurable_rawStageLittleV P X v 𝒰 ht a).sub
      measurable_const).aemeasurable fun _ ⟨u, hu, hEq⟩ ↦ ?_
    rw [hEq]; filter_upwards [hEssA.ae_le ⟨u, hu, rfl⟩, stageCondExpFun_local_bound_ae hX hv_meas
      hv_hold ht (h𝒰_meas u hu) (hInt0 u hu) hab] with x hx₁ hxbd
    linarith [(abs_sub_le_iff.mp hxbd).1]
  filter_upwards [h_half u₁ u₂ hu₁₂, h_half u₂ u₁ (by rwa [dist_comm])] with x hx12 hx21
  rw [dist_comm u₂ u₁] at hx21; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
private lemma stageLittleV_spec : IsStageHolderVersion (prefixLaw P X t ht) v (rawStageLittleV P X
    v 𝒰 ht) ((t : ℝ) + 2) (stageLittleV P X v 𝒰 ht) := by
  classical
  have hex := exists_stageVersion_of_local_bound (prefixLaw P X t ht) hv_hold
    (measurable_rawStageLittleV P X v 𝒰 ht) (fun _ _ _ h' _ _ hw ↦ rawStageLittleV_local_bound_ae
      hX hv_meas h' h𝒰_ne h𝒰_meas ht hInt0 hL0 hw) ((t : ℝ) + 2) (by linarith)
  dsimp only [stageLittleV]; rw [dite_eq_left hex]; exact hex.choose_spec

/-- **Theorem 4.2: Existence of a jointly Borel-measurable locally Hölder
version of $v_t$** for every `0 < γ < α / (t + 2)`. -/
theorem exists_measurable_version_stageLittleV : ∃ vHat : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) →
    ℝ, Measurable (Function.uncurry vHat) ∧ (∀ uPre, (fun x ↦ vHat x uPre) =ᵐ[prefixLaw P X t ht]
    rawStageLittleV P X v 𝒰 ht uPre) ∧ (∀ x, Continuous (vHat x)) ∧ (∀ (x : Fin (t + 1) → ℝ) (γ :
    ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < α / ((t : ℝ) + 2) → MemHolderLocally γ (vHat x)) :=
  have hs := stageLittleV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0
  ⟨stageLittleV P X v 𝒰 ht, hs.1, hs.2.1, hs.2.2.1, (hs.2.2.2 C α δ hv_hold).1⟩

/-- `stageLittleV P X v 𝒰 ht` is a `prefixLaw P X t ht`-a.e. version of `rawStageLittleV`. -/
theorem stageLittleV_ae_eq_rawStageLittleV (uPre : Fin (t + 1) → ℝ) : (fun x ↦ stageLittleV P X v
    𝒰 ht x uPre) =ᵐ[prefixLaw P X t ht] rawStageLittleV P X v 𝒰 ht uPre :=
  (stageLittleV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0).2.1 uPre

/-- `stageLittleV P X v 𝒰 ht x` is locally `γ`-Hölder at every `x` for `0 < γ < α / (t + 2)`. -/
theorem stageLittleV_memHolderLocally (x : Fin (t + 1) → ℝ) {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ
    : ℝ) < α / ((t : ℝ) + 2)) : MemHolderLocally γ (stageLittleV P X v 𝒰 ht x) :=
  ((stageLittleV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0).2.2.2 C α δ hv_hold).1
    x γ hγ₀ hγ

/-- Almost-everywhere simultaneous local `α`-Hölder bound for `stageLittleV P X v 𝒰 ht`. -/
theorem ae_forall_localHolder_stageLittleV : ∀ᵐ x ∂prefixLaw P X t ht, ∀ w₁ w₂, dist w₁ w₂ ≤ δ →
    |stageLittleV P X v 𝒰 ht x w₁ - stageLittleV P X v 𝒰 ht x w₂| ≤ C * dist w₁ w₂ ^ α :=
  ((stageLittleV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0 hL0).2.2.2 C α δ hv_hold).2
end LittleVHypotheses
section LittleVBddBelow
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω →
  Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} (hv_meas :
  Measurable (Function.uncurry v)) {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne :
  𝒰.Nonempty) (h𝒰_meas : ∀ u ∈ 𝒰, Measurable u) {t : ℕ} (ht : t ≤ T) (hInt0 : ∀ u ∈ 𝒰, Integrable
  (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u (X ω))))) P)
include hX hv_meas h𝒰_ne h𝒰_meas ht hInt0

/-- Theorem 4.2 specialized to the Section 3 standing assumption `∃ B : ℝ, ∀ x u, B ≤ v x u`. -/
theorem exists_measurable_version_stageLittleV_of_bddBelow {C α δ : ℝ} (hv_hold :
    IsLocallyHolderInU v C α δ) (hB : ∃ B : ℝ, ∀ x u, B ≤ v x u) : ∃ vHat : (Fin (t + 1) → ℝ) →
    (Fin (t + 1) → ℝ) → ℝ, Measurable (Function.uncurry vHat) ∧ (∀ uPre, (fun x ↦ vHat x uPre)
    =ᵐ[prefixLaw P X t ht] rawStageLittleV P X v 𝒰 ht uPre) ∧ (∀ x, Continuous (vHat x)) ∧ (∀ (x :
    Fin (t + 1) → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < α / ((t : ℝ) + 2) → MemHolderLocally γ
    (vHat x)) :=
  let ⟨_, hB_le⟩ := hB
  exists_measurable_version_stageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB_le ht 0 hInt0)

/-- `stageLittleV P X v 𝒰 ht` satisfies `IsStageHolderVersion` under `IsLocallyHolderInU` and
a uniform lower bound `∃ B : ℝ, ∀ x u, B ≤ v x u`. -/
theorem isStageHolderVersion_stageLittleV_of_bddBelow {C α δ : ℝ} (hv_hold :
    IsLocallyHolderInU v C α δ) (hB : ∃ B : ℝ, ∀ x u, B ≤ v x u) : IsStageHolderVersion
    (prefixLaw P X t ht) v (rawStageLittleV P X v 𝒰 ht) ((t : ℝ) + 2)
    (stageLittleV P X v 𝒰 ht) :=
  let ⟨_, hB_le⟩ := hB
  stageLittleV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht hInt0
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB_le ht 0 hInt0)

/-- **Remark 4.5 (Lipschitz continuity)**: uniformly Lipschitz `v` yields a locally `γ`-Hölder
version of $v_t$ for every `0 < γ < 1 / (t + 2)`. -/
theorem exists_measurable_version_stageLittleV_of_lipschitz {L : ℝ} (hL_nonneg : 0 ≤ L) (hv_lip :
    ∀ x u₁ u₂, |v x u₁ - v x u₂| ≤ L * dist u₁ u₂) (hB : ∃ B : ℝ, ∀ x u, B ≤ v x u) : ∃ vHat :
    (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → ℝ, Measurable (Function.uncurry vHat) ∧ (∀ uPre, (fun
    x ↦ vHat x uPre) =ᵐ[prefixLaw P X t ht] rawStageLittleV P X v 𝒰 ht uPre) ∧ (∀ x, Continuous
    (vHat x)) ∧ (∀ (x : Fin (t + 1) → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / ((t : ℝ) + 2) →
    MemHolderLocally γ (vHat x)) :=
  exists_measurable_version_stageLittleV_of_bddBelow hX hv_meas h𝒰_ne h𝒰_meas ht hInt0
    (IsLocallyHolderInU.of_lipschitz hL_nonneg hv_lip) hB

/-- A uniform lower bound `B ≤ v x u` yields a constant lower bound on `stageLittleV`
simultaneously across all control prefixes, for `prefixLaw P X t ht`-a.e. `x`. -/
theorem ae_forall_bddBelow_stageLittleV {C α δ B : ℝ} (hv_hold : IsLocallyHolderInU v C α δ) (hB :
    ∀ x u, B ≤ v x u) : ∀ᵐ x ∂prefixLaw P X t ht, ∀ w : Fin (t + 1) → ℝ, B ≤ stageLittleV P X v 𝒰
    ht x w := by
  have hL0 := exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht 0 hInt0
  have h_rat : ∀ᵐ x ∂prefixLaw P X t ht, ∀ q : Fin (t + 1) → ℚ,
      B ≤ stageLittleV P X v 𝒰 ht x (ratVec q) := by
    rw [ae_all_iff]; intro q
    have hIntq : ∀ u ∈ 𝒰, Integrable (fun ω ↦
        v (X ω) (concatPrefixSuffix ht (ratVec q) (suffixVec t ht (u (X ω))))) P :=
      fun u hu ↦ integrable_concatPrefixSuffix_of_localHolder hX hv_meas hv_hold ht (h𝒰_meas u hu)
        (hInt0 u hu) (ratVec q)
    have hEssq := isFamilyEssInf_rawStageLittleV h𝒰_ne ht (ratVec q)
      (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB ht (ratVec q) hIntq)
    have hBle := hEssq.le_ae aemeasurable_const fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ bddBelow_stageCondExpFun_of_bddBelow hX hB ht (ratVec q) (hIntq u hu)
    filter_upwards [hBle, stageLittleV_ae_eq_rawStageLittleV hX hv_meas hv_hold h𝒰_ne h𝒰_meas ht
        hInt0 hL0 (ratVec q)] with x hbx hxeq
    exact hbx.trans_eq hxeq.symm
  filter_upwards [h_rat] with x hx w; obtain ⟨r, hr_lim⟩ := exists_seq_ratVec_tendsto w
  exact ge_of_tendsto ((continuous_stageLittleV P X v 𝒰 ht x).tendsto w |>.comp hr_lim)
    (Eventually.of_forall fun k ↦ hx (r k))
end LittleVBddBelow
end StageLittleV
/-! ### Intermediate value function $V_t$ (Definition 4.1 & Theorem 4.2 for $V_t$) -/
section StageBigV
section BigVDefs
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (P : Measure Ω) (X : Ω → Fin (T + 1) → ℝ) (v :
  (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ) (𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))) {t
  : ℕ} (ht : t ≤ T)

/-- Raw intermediate value function $V_t(x_{:t}, u_{:t-1})$ (Definition 4.1,
Eq. (4.3)). -/
def rawStageBigV (uPre : Fin t → ℝ) : (Fin (t + 1) → ℝ) → ℝ :=
  familyEssInf (prefixLaw P X t ht)
    {f | ∃ u ∈ 𝒰, f = fun x ↦ stageLittleV P X v 𝒰 ht x (snocPrefix uPre (policyStageFun t ht u x))}
/-- `rawStageBigV P X v 𝒰 ht uPre` is Borel-measurable. -/
@[fun_prop]
theorem measurable_rawStageBigV (uPre : Fin t → ℝ) : Measurable (rawStageBigV P X v 𝒰 ht uPre) :=
  measurable_familyEssInf _ _

/-- Canonical jointly Borel-measurable version `V_t(x_{:t}, u_{:t-1})` (Eq. (4.3)), continuous
in `u_{:t-1}` at every `x_{:t}` and locally Hölder when `v` satisfies `IsLocallyHolderInU`. -/
def stageBigV : (Fin (t + 1) → ℝ) → (Fin t → ℝ) → ℝ := by
  classical
  exact if h : ∃ VHat, IsStageHolderVersion (prefixLaw P X t ht) v
    (rawStageBigV P X v 𝒰 ht) ((t : ℝ) + 1) VHat then h.choose else fun _ _ ↦ 0
/-- `stageBigV P X v 𝒰 ht` is jointly Borel-measurable. -/
@[fun_prop]
theorem measurable_stageBigV : Measurable (Function.uncurry (stageBigV P X v 𝒰 ht)) := by
  classical
  dsimp only [stageBigV]; split_ifs with h; exacts [h.choose_spec.1, measurable_const]
/-- `stageBigV P X v 𝒰 ht x` is continuous in the strict control prefix at every `x`. -/
theorem continuous_stageBigV (x : Fin (t + 1) → ℝ) : Continuous (stageBigV P X v 𝒰 ht x) := by
  classical
  dsimp only [stageBigV]; split_ifs with h; exacts [h.choose_spec.2.2.1 x, continuous_const]
end BigVDefs

/-- Universal essential-infimum characterization of `rawStageBigV P X v 𝒰 ht uPre`. -/
theorem isFamilyEssInf_rawStageBigV {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)
    → ℝ} {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty) (h𝒰_na : ∀ u ∈ 𝒰,
    IsNonanticipativePolicy u) {t : ℕ} (ht : t ≤ T) (uPre : Fin t → ℝ) (hL : ∃ L : (Fin (t + 1) →
    ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] fun x ↦
    stageLittleV P X v 𝒰 ht x (snocPrefix uPre (policyStageFun t ht u x))) : IsFamilyEssInf
    (prefixLaw P X t ht) {f | ∃ u ∈ 𝒰, f = fun x ↦ stageLittleV P X v 𝒰 ht x (snocPrefix uPre
    (policyStageFun t ht u x))} (rawStageBigV P X v 𝒰 ht uPre) := by
  obtain ⟨u₀, hu₀⟩ := h𝒰_ne; obtain ⟨L, hL_meas, hL_le⟩ := hL
  refine isFamilyEssInf_familyEssInf
    ⟨fun x ↦ stageLittleV P X v 𝒰 ht x (snocPrefix uPre (policyStageFun t ht u₀ x)), u₀, hu₀, rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact ((measurable_stageLittleV P X v 𝒰 ht).comp
      (measurable_id.prodMk ((measurable_snocPrefix_right uPre).comp
        (measurable_policyStageFun (h𝒰_na u hu) t ht)))).aemeasurable)
    ⟨L, hL_meas, by rintro _ ⟨u, hu, rfl⟩; exact hL_le u hu⟩
/-- Existence of a uniform `prefixLaw`-a.e. lower bound on `stageLittleV` at any strict prefix
`uPre` from a lower bound at `0`. -/
theorem exists_lowerBound_stageLittleV_at_uPre {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P :
    Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T
    + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ} (hv_meas : Measurable (Function.uncurry v))
    (hv_hold : IsLocallyHolderInU v C α δ) {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u) {t : ℕ} (ht : t ≤ T) (hInt0
    : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u (X ω)))))
    P) (hL0 : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L
    ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P X v ht 0 u) (hL1 : ∃ L : (Fin (t + 1) → ℝ) → ℝ,
    AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] fun x ↦ stageLittleV P
    X v 𝒰 ht x (snocPrefix 0 (policyStageFun t ht u x))) (uPre : Fin t → ℝ) : ∃ L : (Fin (t + 1) →
    ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] fun x ↦
    stageLittleV P X v 𝒰 ht x (snocPrefix uPre (policyStageFun t ht u x)) := by
  obtain ⟨L₁, hL₁_meas, hL₁_le⟩ := hL1
  let M : ℝ := ((⌈dist 0 uPre / δ⌉₊ + 1 : ℕ) : ℝ) * (C * δ ^ α)
  have hae_hold := ae_forall_localHolder_stageLittleV hX hv_meas hv_hold h𝒰_ne
    (fun u hu ↦ (h𝒰_na u hu).measurable) ht hInt0 hL0
  refine ⟨fun x ↦ L₁ x - M, hL₁_meas.sub aemeasurable_const, fun u hu ↦ ?_⟩
  filter_upwards [hL₁_le u hu, hae_hold] with x hxL hxhold
  have hchain := localHolder_chain_bound_pi
    (f := fun w : Fin t → ℝ ↦ stageLittleV P X v 𝒰 ht x (snocPrefix w (policyStageFun t ht u x)))
    hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 (fun w₁ w₂ hw ↦ by
      have hd : dist (snocPrefix w₁ (policyStageFun t ht u x))
          (snocPrefix w₂ (policyStageFun t ht u x)) ≤ δ := by rwa [dist_snocPrefix_left]
      simpa only [dist_snocPrefix_left] using hxhold _ _ hd) 0 uPre
  linarith [(abs_sub_le_iff.mp hchain).1]

section BigVHypotheses
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω →
  Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ}
  (hv_meas : Measurable (Function.uncurry v)) (hv_hold : IsLocallyHolderInU v C α δ) {𝒰 : Set
  ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne : 𝒰.Nonempty) (h𝒰_na : ∀ u ∈ 𝒰,
  IsNonanticipativePolicy u) {t : ℕ} (ht : t ≤ T) (hInt0 : ∀ u ∈ 𝒰, Integrable (fun ω ↦ v (X ω)
  (concatPrefixSuffix ht 0 (suffixVec t ht (u (X ω))))) P) (hL0 : ∃ L : (Fin (t + 1) → ℝ) → ℝ,
  AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P X v ht
  0 u) (hL1 : ∃ L : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L
  ≤ᵐ[prefixLaw P X t ht] fun x ↦ stageLittleV P X v 𝒰 ht x (snocPrefix 0 (policyStageFun t ht u
  x)))
include hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1

/-- Local Hölder bound on `rawStageBigV` passed through `familyEssInf`. -/
theorem rawStageBigV_local_bound_ae {u₁ u₂ : Fin t → ℝ} (hu₁₂ : dist u₁ u₂ ≤ δ) : ∀ᵐ x ∂prefixLaw
    P X t ht, |rawStageBigV P X v 𝒰 ht u₁ x - rawStageBigV P X v 𝒰 ht u₂ x| ≤ C * dist u₁ u₂ ^ α
    := by
  have hae_hold := ae_forall_localHolder_stageLittleV hX hv_meas hv_hold h𝒰_ne
    (fun u hu ↦ (h𝒰_na u hu).measurable) ht hInt0 hL0
  have h_half (a b : Fin t → ℝ) (hab : dist a b ≤ δ) :
      (fun x ↦ rawStageBigV P X v 𝒰 ht a x - C * dist a b ^ α) ≤ᵐ[prefixLaw P X t ht]
        rawStageBigV P X v 𝒰 ht b := by
    have hEssA := isFamilyEssInf_rawStageBigV h𝒰_ne h𝒰_na ht a
      (exists_lowerBound_stageLittleV_at_uPre hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1 a)
    have hEssB := isFamilyEssInf_rawStageBigV h𝒰_ne h𝒰_na ht b
      (exists_lowerBound_stageLittleV_at_uPre hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1 b)
    refine hEssB.le_ae ((measurable_rawStageBigV P X v 𝒰 ht a).sub
      measurable_const).aemeasurable fun _ ⟨u, hu, hEq⟩ ↦ ?_
    rw [hEq]; filter_upwards [hEssA.ae_le ⟨u, hu, rfl⟩, hae_hold] with x hx₁ hxhold
    have hd : dist (snocPrefix a (policyStageFun t ht u x))
        (snocPrefix b (policyStageFun t ht u x)) ≤ δ := by rwa [dist_snocPrefix_left]
    have hbd := hxhold (snocPrefix a (policyStageFun t ht u x))
      (snocPrefix b (policyStageFun t ht u x)) hd
    rw [dist_snocPrefix_left] at hbd; linarith [(abs_sub_le_iff.mp hbd).1]
  filter_upwards [h_half u₁ u₂ hu₁₂, h_half u₂ u₁ (by rwa [dist_comm])] with x hx12 hx21
  rw [dist_comm u₂ u₁] at hx21; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
private lemma stageBigV_spec : IsStageHolderVersion (prefixLaw P X t ht) v (rawStageBigV P X v 𝒰
    ht) ((t : ℝ) + 1) (stageBigV P X v 𝒰 ht) := by
  classical
  have hex := exists_stageVersion_of_local_bound (prefixLaw P X t ht) hv_hold
    (measurable_rawStageBigV P X v 𝒰 ht) (fun _ _ _ h' _ _ hw ↦ rawStageBigV_local_bound_ae hX
      hv_meas h' h𝒰_ne h𝒰_na ht hInt0 hL0 hL1 hw) ((t : ℝ) + 1) (by linarith)
  dsimp only [stageBigV]; rw [dite_eq_left hex]; exact hex.choose_spec

/-- Existence of a jointly Borel-measurable locally `γ`-Hölder version of $V_t(x_{:t}, u_{:t-1})$
for every `0 < γ < α / (t + 1)`. -/
theorem exists_measurable_version_stageBigV : ∃ VHat : (Fin (t + 1) → ℝ) → (Fin t → ℝ) → ℝ,
    Measurable (Function.uncurry VHat) ∧ (∀ uPre, (fun x ↦ VHat x uPre) =ᵐ[prefixLaw P X t ht]
    rawStageBigV P X v 𝒰 ht uPre) ∧ (∀ x, Continuous (VHat x)) ∧ (∀ (x : Fin (t + 1) → ℝ) (γ :
    ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < α / ((t : ℝ) + 1) → MemHolderLocally γ (VHat x)) :=
  have hs := stageBigV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1
  ⟨stageBigV P X v 𝒰 ht, hs.1, hs.2.1, hs.2.2.1, (hs.2.2.2 C α δ hv_hold).1⟩

/-- `stageBigV P X v 𝒰 ht` is a `prefixLaw P X t ht`-a.e. version of `rawStageBigV`. -/
theorem stageBigV_ae_eq_rawStageBigV (uPre : Fin t → ℝ) : (fun x ↦ stageBigV P X v 𝒰 ht x uPre)
    =ᵐ[prefixLaw P X t ht] rawStageBigV P X v 𝒰 ht uPre :=
  (stageBigV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1).2.1 uPre

/-- `stageBigV P X v 𝒰 ht x` is locally `γ`-Hölder at every `x` for `0 < γ < α / (t + 1)`. -/
theorem stageBigV_memHolderLocally (x : Fin (t + 1) → ℝ) {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ :
    ℝ) < α / ((t : ℝ) + 1)) : MemHolderLocally γ (stageBigV P X v 𝒰 ht x) :=
  ((stageBigV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1).2.2.2 C α δ hv_hold).1
    x γ hγ₀ hγ

/-- Almost-everywhere simultaneous local `α`-Hölder bound for `stageBigV P X v 𝒰 ht`. -/
theorem ae_forall_localHolder_stageBigV : ∀ᵐ x ∂prefixLaw P X t ht, ∀ w₁ w₂, dist w₁ w₂ ≤ δ →
    |stageBigV P X v 𝒰 ht x w₁ - stageBigV P X v 𝒰 ht x w₂| ≤ C * dist w₁ w₂ ^ α :=
  ((stageBigV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0 hL0 hL1).2.2.2 C α δ hv_hold).2
end BigVHypotheses

section BigVBddBelow
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω →
  Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} (hv_meas :
  Measurable (Function.uncurry v)) {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} (h𝒰_ne :
  𝒰.Nonempty) (h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u) {t : ℕ} (ht : t ≤ T) (hInt0 : ∀ u ∈ 𝒰,
  Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u (X ω))))) P)
include hX hv_meas h𝒰_ne h𝒰_na ht hInt0

/-- Specialization of `exists_measurable_version_stageBigV` under `∃ B : ℝ, ∀ x u, B ≤ v x u`. -/
theorem exists_measurable_version_stageBigV_of_bddBelow {C α δ : ℝ} (hv_hold : IsLocallyHolderInU
    v C α δ) (hB : ∃ B : ℝ, ∀ x u, B ≤ v x u) : ∃ VHat : (Fin (t + 1) → ℝ) → (Fin t → ℝ) → ℝ,
    Measurable (Function.uncurry VHat) ∧ (∀ uPre, (fun x ↦ VHat x uPre) =ᵐ[prefixLaw P X t ht]
    rawStageBigV P X v 𝒰 ht uPre) ∧ (∀ x, Continuous (VHat x)) ∧ (∀ (x : Fin (t + 1) → ℝ) (γ :
    ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < α / ((t : ℝ) + 1) → MemHolderLocally γ (VHat x)) :=
  let ⟨B, hB_le⟩ := hB
  exists_measurable_version_stageBigV hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB_le ht 0 hInt0)
    ⟨fun _ ↦ B, aemeasurable_const, fun _ _ ↦ (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
      (fun u hu ↦ (h𝒰_na u hu).measurable) ht hInt0 hv_hold hB_le).mono fun _ hx ↦ hx _⟩

/-- `stageBigV P X v 𝒰 ht` satisfies `IsStageHolderVersion` under `IsLocallyHolderInU` and a
uniform lower bound `∃ B : ℝ, ∀ x u, B ≤ v x u`. -/
theorem isStageHolderVersion_stageBigV_of_bddBelow {C α δ : ℝ} (hv_hold : IsLocallyHolderInU v C
    α δ) (hB : ∃ B : ℝ, ∀ x u, B ≤ v x u) : IsStageHolderVersion (prefixLaw P X t ht) v
    (rawStageBigV P X v 𝒰 ht) ((t : ℝ) + 1) (stageBigV P X v 𝒰 ht) :=
  let ⟨B, hB_le⟩ := hB
  stageBigV_spec hX hv_meas hv_hold h𝒰_ne h𝒰_na ht hInt0
    (exists_lowerBound_stageCondExpFun_of_bddBelow hX hB_le ht 0 hInt0)
    ⟨fun _ ↦ B, aemeasurable_const, fun _ _ ↦ (ae_forall_bddBelow_stageLittleV hX hv_meas h𝒰_ne
      (fun _ hu ↦ (h𝒰_na _ hu).measurable) ht hInt0 hv_hold hB_le).mono fun _ hx ↦ hx _⟩

/-- **Remark 4.5 (Lipschitz continuity for $V_t$)**: uniformly Lipschitz `v` yields a locally
`γ`-Hölder version of $V_t$ for every `0 < γ < 1 / (t + 1)`. -/
theorem exists_measurable_version_stageBigV_of_lipschitz {L : ℝ} (hL_nonneg : 0 ≤ L) (hv_lip : ∀ x
    u₁ u₂, |v x u₁ - v x u₂| ≤ L * dist u₁ u₂) (hB : ∃ B : ℝ, ∀ x u, B ≤ v x u) : ∃ VHat : (Fin (t
    + 1) → ℝ) → (Fin t → ℝ) → ℝ, Measurable (Function.uncurry VHat) ∧ (∀ uPre, (fun x ↦ VHat x
    uPre) =ᵐ[prefixLaw P X t ht] rawStageBigV P X v 𝒰 ht uPre) ∧ (∀ x, Continuous (VHat x)) ∧ (∀
    (x : Fin (t + 1) → ℝ) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / ((t : ℝ) + 1) → MemHolderLocally
    γ (VHat x)) :=
  exists_measurable_version_stageBigV_of_bddBelow hX hv_meas h𝒰_ne h𝒰_na ht hInt0
    (IsLocallyHolderInU.of_lipschitz hL_nonneg hv_lip) hB
end BigVBddBelow
end StageBigV

/-! ### The value processes, substitution identities, and terminal identity -/

section ValueProcesses
section ValueProcessDefs
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (P : Measure Ω) (X : Ω → Fin (T + 1) → ℝ) (v :
  (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ) (𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))) {t
  : ℕ} (ht : t ≤ T)

/-- Value process $\boldsymbol{v}_t^U(\omega) = v_t(X_{:t}(\omega), U_{:t}(\omega))$
(Definition 4.6, Eq. (4.5)). -/
@[expose]
def valueProcessLittle (U : Ω → Fin (T + 1) → ℝ) (ω : Ω) : ℝ :=
  stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω)) (prefixVec t ht (U ω))
/-- Definitional unfolding of `valueProcessLittle`. -/
theorem valueProcessLittle_def (U : Ω → Fin (T + 1) → ℝ) (ω : Ω) : valueProcessLittle P X v 𝒰 ht U
    ω = stageLittleV P X v 𝒰 ht (prefixVec t ht (X ω)) (prefixVec t ht (U ω)) := rfl

/-- Value process $\boldsymbol{V}_t^U(\omega) = V_t(X_{:t}(\omega), U_{:t-1}(\omega))$
(Definition 4.6, Eq. (4.6)). -/
@[expose]
def valueProcessBig (U : Ω → Fin (T + 1) → ℝ) (ω : Ω) : ℝ :=
  stageBigV P X v 𝒰 ht (prefixVec t ht (X ω)) (strictPrefixVec t ht (U ω))
/-- Definitional unfolding of `valueProcessBig`. -/
theorem valueProcessBig_def (U : Ω → Fin (T + 1) → ℝ) (ω : Ω) : valueProcessBig P X v 𝒰 ht U ω =
    stageBigV P X v 𝒰 ht (prefixVec t ht (X ω)) (strictPrefixVec t ht (U ω)) := rfl

/-- When `U ◁ X`, `valueProcessLittle P X v 𝒰 ht U` is `processSigma X t ht`-measurable. -/
theorem measurable_valueProcessLittle {U : Ω → Fin (T + 1) → ℝ} (hU : IsNonanticipative U X) :
    Measurable[processSigma X t ht] (valueProcessLittle P X v 𝒰 ht U) :=
  (measurable_stageLittleV P X v 𝒰 ht).comp (Measurable.prodMk (m := processSigma X t ht)
    ((isNonanticipative_self X).prefix_measurable t ht) (hU.prefix_measurable t ht))

/-- When `U ◁ X`, `valueProcessBig P X v 𝒰 ht U` is `processSigma X t ht`-measurable. -/
theorem measurable_valueProcessBig {U : Ω → Fin (T + 1) → ℝ} (hU : IsNonanticipative U X) :
    Measurable[processSigma X t ht] (valueProcessBig P X v 𝒰 ht U) := by
  have hstrict : Measurable[processSigma X t ht] (fun ω ↦ strictPrefixVec t ht (U ω)) :=
    ((@measurable_pi_iff (Fin (t + 1) → ℝ) (Fin t) (fun _ ↦ ℝ) _ _ _).mpr
      fun i : Fin t ↦ measurable_pi_apply (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (t + 1))).comp
      (hU.prefix_measurable t ht)
  exact (measurable_stageBigV P X v 𝒰 ht).comp (Measurable.prodMk (m := processSigma X t ht)
    ((isNonanticipative_self X).prefix_measurable t ht) hstrict)
end ValueProcessDefs

end ValueProcesses

section IntendedDomainWitness

/-- **Unconditional non-degenerate witness for `stageLittleV` and `stageBigV`** (Theorem 4.2,
Theorem 4.2): on the fair Bernoulli probability space `Bool` with `T = 1`, non-constant state
`X b = ![0, if b then 1 else 0]`, Lipschitz cost `v(x, u) = |x₁ - u₁|`, and the stagewise
box-constrained nonanticipative policy class
`𝒰 = stagewisePolicies (fun _ _ ↦ Set.Icc (-1) 1)`, all standing hypotheses hold jointly and both
`stageLittleV` (exponent bound `(0 : ℝ) + 2`) and `stageBigV` (exponent bound `(0 : ℝ) + 1`)
satisfy `IsStageHolderVersion` at stage `t = 0`. -/
theorem exists_stageLittleV_and_stageBigV_witness_bernoulli :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by linarith, by linarith⟩
    let X : Bool → Fin 2 → ℝ := fun b ↦ ![0, if b then 1 else 0]
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ |x 1 - u 1|
    let 𝒰 : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
      stagewisePolicies (T := 1) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
    IsProbabilityMeasure P ∧
      Measurable X ∧
      X true ≠ X false ∧
      Measurable (Function.uncurry v) ∧
      IsLocallyHolderInU v 1 1 1 ∧
      𝒰.Nonempty ∧
      (∀ u ∈ 𝒰, IsNonanticipativePolicy u) ∧
      IsTailDecomposablePolicySet 𝒰 ∧
      (∀ u ∈ 𝒰, Integrable (fun ω ↦
        v (X ω) (concatPrefixSuffix (Nat.zero_le 1) 0 (suffixVec 0 (Nat.zero_le 1) (u (X ω)))))
        P) ∧
      (∃ L : (Fin 1 → ℝ) → ℝ, AEMeasurable L (prefixLaw P X 0 (Nat.zero_le 1)) ∧
        ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X 0 (Nat.zero_le 1)]
          stageCondExpFun P X v (Nat.zero_le 1) 0 u) ∧
      IsStageHolderVersion (prefixLaw P X 0 (Nat.zero_le 1)) v
        (rawStageLittleV P X v 𝒰 (Nat.zero_le 1)) ((0 : ℝ) + 2)
        (stageLittleV P X v 𝒰 (Nat.zero_le 1)) ∧
      IsStageHolderVersion (prefixLaw P X 0 (Nat.zero_le 1)) v
        (rawStageBigV P X v 𝒰 (Nat.zero_le 1)) ((0 : ℝ) + 1)
        (stageBigV P X v 𝒰 (Nat.zero_le 1)) := by
  intro P X v 𝒰
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hX : Measurable X := Measurable.of_discrete
  have hX_ne : X true ≠ X false :=
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [X] using congrFun h 1)
  have hv_meas : Measurable (Function.uncurry v) :=
    continuous_abs.measurable.comp
      (((measurable_pi_apply 1).comp measurable_fst).sub
        ((measurable_pi_apply 1).comp measurable_snd))
  have hv_hold : IsLocallyHolderInU v 1 1 1 :=
    IsLocallyHolderInU.of_lipschitz zero_le_one fun x u₁ u₂ ↦ by
      rw [one_mul]
      calc |(|x 1 - u₁ 1| - |x 1 - u₂ 1|)|
          ≤ |(x 1 - u₁ 1) - (x 1 - u₂ 1)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |u₁ 1 - u₂ 1| := by
          rw [show (x 1 - u₁ 1) - (x 1 - u₂ 1) = u₂ 1 - u₁ 1 by linarith, abs_sub_comm]
        _ ≤ dist u₁ u₂ := by
          simpa only [Real.dist_eq] using dist_le_pi_dist u₁ u₂ 1
  have h0_mem : (0 : (Fin 2 → ℝ) → Fin 2 → ℝ) ∈ 𝒰 :=
    ⟨fun _ _ ↦ ⟨fun _ ↦ 0, measurable_const, fun _ ↦ rfl⟩,
      fun _ _ ↦ ⟨by change (-1 : ℝ) ≤ 0; linarith, zero_le_one⟩⟩
  have h𝒰_ne : 𝒰.Nonempty := ⟨0, h0_mem⟩
  have h𝒰_na : ∀ u ∈ 𝒰, IsNonanticipativePolicy u := fun _ ⟨hna, _⟩ ↦ hna
  have h𝒰_meas : ∀ u ∈ 𝒰, Measurable u := fun _ hu ↦ (h𝒰_na _ hu).measurable
  have h𝒰_decomp : IsTailDecomposablePolicySet 𝒰 :=
    isTailDecomposablePolicySet_stagewise (T := 1) fun _ _ ↦ Set.Icc (-1 : ℝ) 1
  have hInt0 : ∀ u ∈ 𝒰, Integrable (fun ω ↦
      v (X ω) (concatPrefixSuffix (Nat.zero_le 1) 0 (suffixVec 0 (Nat.zero_le 1) (u (X ω))))) P :=
    fun _ _ ↦ Integrable.of_finite
  have hB : ∀ x u, (0 : ℝ) ≤ v x u := fun _ _ ↦ abs_nonneg _
  have hL0 : ∃ L : (Fin 1 → ℝ) → ℝ, AEMeasurable L (prefixLaw P X 0 (Nat.zero_le 1)) ∧
      ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X 0 (Nat.zero_le 1)]
        stageCondExpFun P X v (Nat.zero_le 1) 0 u :=
    exists_lowerBound_stageCondExpFun_of_bddBelow hX hB (Nat.zero_le 1) 0 hInt0
  have hLittle : IsStageHolderVersion (prefixLaw P X 0 (Nat.zero_le 1)) v
      (rawStageLittleV P X v 𝒰 (Nat.zero_le 1)) ((0 : ℝ) + 2)
      (stageLittleV P X v 𝒰 (Nat.zero_le 1)) := by
    have h := isStageHolderVersion_stageLittleV_of_bddBelow hX hv_meas h𝒰_ne h𝒰_meas
      (Nat.zero_le 1) hInt0 hv_hold ⟨0, hB⟩
    rw [Nat.cast_zero] at h
    exact h
  have hBig : IsStageHolderVersion (prefixLaw P X 0 (Nat.zero_le 1)) v
      (rawStageBigV P X v 𝒰 (Nat.zero_le 1)) ((0 : ℝ) + 1)
      (stageBigV P X v 𝒰 (Nat.zero_le 1)) := by
    have h := isStageHolderVersion_stageBigV_of_bddBelow hX hv_meas h𝒰_ne h𝒰_na
      (Nat.zero_le 1) hInt0 hv_hold ⟨0, hB⟩
    rw [Nat.cast_zero] at h
    exact h
  exact ⟨hP_prob, hX, hX_ne, hv_meas, hv_hold, h𝒰_ne, h𝒰_na, h𝒰_decomp, hInt0, hL0,
    hLittle, hBig⟩

end IntendedDomainWitness

end

end Papers.arxiv_2102_07464
