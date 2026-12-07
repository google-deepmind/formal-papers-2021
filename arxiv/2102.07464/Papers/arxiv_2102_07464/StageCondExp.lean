module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2102_07464.Defs

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Euclidean
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stage Conditional Expectations and Kolmogorov–Chentsov Continuity Versions

This module formalizes the conditional-expectation building blocks (Eq. (4.1)) and the
local Hölder regularity condition (Eq. (4.4)) from Section 4.1 of Paul Dommel and
Alois Pichler, *Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`),
constructing jointly Borel-measurable, continuous, locally Hölder versions via the
multidimensional Kolmogorov–Chentsov theorem.

## Main declarations

- **Setup & local Hölder**: `policyStageFun`, `policyStageFun_comp_prefixVec`,
  `measurable_policyStageFun`, `prefixVec_nonanticipative_eq`, `prefixLaw`,
  `instIsProbabilityMeasurePrefixLaw`, `IsLocallyHolderInU`, `IsLocallyHolderInU.of_bound`,
  `IsLocallyHolderInU.of_lipschitz`, `IsLocallyHolderInU.continuous_u`,
  `integrable_concatPrefixSuffix_of_localHolder`.
- **Conditional expectation factorization (Eq. (4.1))**: `stageCondExpRV`,
  `exists_stageCondExpFun`, `stageCondExpFun`, `measurable_stageCondExpFun`,
  `stageCondExpFun_comp_prefixVec`, `stageCondExpFun_local_bound_ae`,
  `bddBelow_stageCondExpFun_of_bddBelow`, `exists_lowerBound_stageCondExpFun_of_bddBelow`.
- **Regularity version predicate & Kolmogorov–Chentsov helper**: `IsStageHolderVersion`,
  `exists_measurable_locallyHolder_version_of_local_ae_bound`,
  `exists_stageVersion_of_local_bound`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Section 4.1):

- Eq. (4.1): `stageCondExpRV`, `stageCondExpFun`,
  `stageCondExpFun_comp_prefixVec`.
- Local Hölder condition (Eq. (4.4)): `IsLocallyHolderInU`,
  `stageCondExpFun_local_bound_ae`.

## Implementation notes

See `Papers/arxiv-2102.07464/README.md` (`## Formalization Notes`, Note 3) for the domain
dimension $x \in \mathbb{R}^{T+1}$ in Eq. (4.4) and exponent scaling in Theorem 4.2
(Theorem 4.2).
-/

public section
namespace Papers.arxiv_2102_07464
noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Stage policy extraction, prefix law, and local Hölder condition -/
section Setup
/-- Stage-`t` decision map `(Fin (t + 1) → ℝ) → ℝ` extracted from `u` by zero-padding beyond `t`.
-/
@[expose]
def policyStageFun {T : ℕ} (t : ℕ) (ht : t ≤ T) (u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))
    (xPre : Fin (t + 1) → ℝ) : ℝ := u (concatPrefixSuffix ht xPre 0) ⟨t, Nat.lt_succ_of_le ht⟩
/-- Definitional unfolding of `policyStageFun`. -/
theorem policyStageFun_def {T : ℕ} (t : ℕ) (ht : t ≤ T) (u : (Fin (T + 1) → ℝ) → (Fin (T + 1) →
    ℝ)) (xPre : Fin (t + 1) → ℝ) : policyStageFun t ht u xPre = u (concatPrefixSuffix ht xPre 0)
    ⟨t, Nat.lt_succ_of_le ht⟩ := rfl

/-- Evaluating `policyStageFun t ht u` on `prefixVec t ht x` recovers `u x ⟨t, _⟩`. -/
theorem policyStageFun_comp_prefixVec {T : ℕ} {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu :
    IsNonanticipativePolicy u) (t : ℕ) (ht : t ≤ T) (x : Fin (T + 1) → ℝ) : policyStageFun t ht u
    (prefixVec t ht x) = u x ⟨t, Nat.lt_succ_of_le ht⟩ := by
  obtain ⟨_, _, heq⟩ := hu t ht; rw [policyStageFun_def, heq, prefixVec_concatPrefixSuffix, heq]

/-- For any nonanticipative policy `u`, `policyStageFun t ht u` is Borel-measurable. -/
theorem measurable_policyStageFun {T : ℕ} {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu :
    IsNonanticipativePolicy u) (t : ℕ) (ht : t ≤ T) : Measurable (policyStageFun t ht u) := by
  obtain ⟨u_t, hmut, heq⟩ := hu t ht
  rwa [show policyStageFun t ht u = u_t from
    funext fun _ ↦ by rw [policyStageFun_def, heq, prefixVec_concatPrefixSuffix]]

/-- The prefix `prefixVec t ht (u x)` of a nonanticipative policy depends only on
`prefixVec t ht x`. -/
theorem prefixVec_nonanticipative_eq {T : ℕ} {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hu :
    IsNonanticipativePolicy u) (t : ℕ) (ht : t ≤ T) (x : Fin (T + 1) → ℝ) : prefixVec t ht (u x) =
    prefixVec t ht (u (concatPrefixSuffix ht (prefixVec t ht x) 0)) := by
  ext i; have hi : i.1 ≤ t := Nat.lt_succ_iff.mp i.2; obtain ⟨_, _, heq⟩ := hu i.1 (hi.trans ht)
  simp only [prefixVec_apply]; rw [heq x, heq (concatPrefixSuffix ht (prefixVec t ht x) 0)]
  congr 1; ext j; have hj : j.1 ≤ t := (Nat.lt_succ_iff.mp j.2).trans hi
  simp only [prefixVec_apply]; rw [concatPrefixSuffix_apply_le ht _ _ hj]; rfl

/-- Pushforward law of the prefix vector `prefixVec t ht ∘ X` on `Fin (t + 1) → ℝ`. -/
@[expose]
def prefixLaw {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (P : Measure Ω) (X : Ω → Fin (T + 1) → ℝ)
    (t : ℕ) (ht : t ≤ T) : Measure (Fin (t + 1) → ℝ) := P.map (fun ω ↦ prefixVec t ht (X ω))
/-- Definitional unfolding of `prefixLaw`. -/
theorem prefixLaw_def {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (P : Measure Ω) (X : Ω → Fin (T + 1)
    → ℝ) (t : ℕ) (ht : t ≤ T) : prefixLaw P X t ht = P.map (fun ω ↦ prefixVec t ht (X ω)) := rfl
/-- `prefixLaw P X t ht` of a probability measure is a probability measure. -/
scoped instance instIsProbabilityMeasurePrefixLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℕ} (X : Ω → Fin (T + 1) → ℝ) (t : ℕ) (ht : t ≤ T) :
    IsProbabilityMeasure (prefixLaw P X t ht) := by dsimp only [prefixLaw]; infer_instance

/-- An a.e. predicate for `prefixLaw P X t ht` pulls back to `P`-a.e. along `prefixVec t ht ∘ X`. -/
theorem ae_comp_prefixVec_of_ae_prefixLaw {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω}
    {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {t : ℕ} (ht : t ≤ T) {p : (Fin (t + 1) → ℝ) →
    Prop} (hp : ∀ᵐ x ∂prefixLaw P X t ht, p x) : ∀ᵐ ω ∂P, p (prefixVec t ht (X ω)) :=
  ae_of_ae_map ((measurable_prefixVec t ht).comp hX).aemeasurable hp

/-- `prefixLaw`-a.e. validity of a measurable predicate equals `P`-a.e. validity along
`prefixVec t ht ∘ X`. -/
theorem ae_prefixLaw_iff {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω} {X : Ω → Fin (T +
    1) → ℝ} (hX : Measurable X) {t : ℕ} (ht : t ≤ T) {p : (Fin (t + 1) → ℝ) → Prop} (hp :
    MeasurableSet {x | p x}) : (∀ᵐ x ∂prefixLaw P X t ht, p x) ↔
      ∀ᵐ ω ∂P, p (prefixVec t ht (X ω)) :=
  ae_map_iff ((measurable_prefixVec t ht).comp hX).aemeasurable hp

/-- Local Hölder continuity in the control argument `u` uniformly in `x` (eq. `(4.4)`). -/
@[expose]
def IsLocallyHolderInU {T : ℕ} (v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ) (C α δ : ℝ) :
    Prop :=
  0 < α ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ x u₁ u₂, dist u₁ u₂ ≤ δ → |v x u₁ - v x u₂| ≤ C * dist u₁ u₂ ^ α
/-- Definitional unfolding of `IsLocallyHolderInU`. -/
theorem isLocallyHolderInU_def {T : ℕ} (v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ) (C α δ : ℝ)
    : IsLocallyHolderInU v C α δ = (0 < α ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ x u₁ u₂, dist u₁ u₂ ≤ δ → |v x u₁ -
    v x u₂| ≤ C * dist u₁ u₂ ^ α) := rfl
/-- Characterization of `IsLocallyHolderInU` as a conjunction. -/
@[grind =]
theorem isLocallyHolderInU_iff {T : ℕ} {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ}
    : IsLocallyHolderInU v C α δ ↔ 0 < α ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ x u₁ u₂, dist u₁ u₂ ≤ δ → |v x u₁ - v
    x u₂| ≤ C * dist u₁ u₂ ^ α := Iff.rfl

/-- Constructor deriving `0 ≤ C` automatically from the Hölder bound when `0 < α` and `0 < δ`. -/
theorem IsLocallyHolderInU.of_bound {T : ℕ} {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ
    : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hb : ∀ x u₁ u₂, dist u₁ u₂ ≤ δ → |v x u₁ - v x u₂| ≤ C * dist
    u₁ u₂ ^ α) : IsLocallyHolderInU v C α δ := by
  refine ⟨hα, ?_, hδ, hb⟩
  have hdist : dist (0 : Fin (T + 1) → ℝ) (fun _ ↦ δ) = δ := le_antisymm
    ((dist_pi_le_iff hδ.le).mpr fun _ ↦ by simp [Real.dist_eq, abs_of_pos hδ])
    (by simp [abs_of_pos hδ])
  have hle := hb 0 0 (fun _ ↦ δ) hdist.le; rw [hdist] at hle
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hle) (Real.rpow_pos_of_pos hδ α)

/-- Uniform Lipschitz continuity in `u` implies `IsLocallyHolderInU` with exponent `1`, radius
`1`. -/
theorem IsLocallyHolderInU.of_lipschitz {T : ℕ} {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {L
    : ℝ} (hL : 0 ≤ L) (hlip : ∀ x u₁ u₂, |v x u₁ - v x u₂| ≤ L * dist u₁ u₂) : IsLocallyHolderInU
    v L 1 1 :=
  ⟨one_pos, hL, one_pos, fun x u₁ u₂ _ ↦ by simpa only [Real.rpow_one] using hlip x u₁ u₂⟩

/-- Every function satisfying `IsLocallyHolderInU` is continuous in `u` at every `x`. -/
theorem IsLocallyHolderInU.continuous_u {T : ℕ} {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C
    α δ : ℝ} (hv : IsLocallyHolderInU v C α δ) (x : Fin (T + 1) → ℝ) : Continuous (v x) := by
  rcases hv with ⟨hα, _, hδ, hbd⟩; rw [Metric.continuous_iff]; intro u₀ ε hε
  let η : ℝ := min δ (ε / (C + 1)) ^ α⁻¹
  refine ⟨min δ η, lt_min hδ (Real.rpow_pos_of_pos (lt_min hδ (by positivity)) _), fun u hu ↦ ?_⟩
  have hpow : dist u u₀ ^ α < ε / (C + 1) := calc
    dist u u₀ ^ α < η ^ α := Real.rpow_lt_rpow dist_nonneg (hu.trans_le (min_le_right _ _)) hα
    _ = min δ (ε / (C + 1)) := by dsimp [η]; rw [← Real.rpow_mul (lt_min hδ (by positivity)).le,
        inv_mul_cancel₀ hα.ne', Real.rpow_one]
    _ ≤ ε / (C + 1) := min_le_right _ _
  calc dist (v x u) (v x u₀) = |v x u - v x u₀| := Real.dist_eq _ _
    _ ≤ C * dist u u₀ ^ α := hbd x u u₀ (hu.trans_le (min_le_left _ _)).le
    _ ≤ (C + 1) * dist u u₀ ^ α := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)
/-- Chaining a local `μ`-a.e. Hölder bound along linear subdivisions in `Fin d → ℝ`. -/
theorem localHolder_chain_bound_pi_ae {S : Type*} [MeasurableSpace S] (μ : Measure S) {d :
    ℕ} {F : (Fin d → ℝ) → S → ℝ} {C α δ : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hδ : 0 < δ) (hbd : ∀ u₁
    u₂, dist u₁ u₂ ≤ δ → ∀ᵐ x ∂μ, |F u₁ x - F u₂ x| ≤ C * dist u₁ u₂ ^ α) (u₁ u₂ : Fin d → ℝ) : ∀ᵐ
    x ∂μ, |F u₁ x - F u₂ x| ≤ ((⌈dist u₁ u₂ / δ⌉₊ + 1 : ℕ) : ℝ) * (C * δ ^ α) := by
  let N : ℕ := ⌈dist u₁ u₂ / δ⌉₊ + 1
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let w : ℕ → Fin d → ℝ := fun k i ↦ u₁ i + ((k : ℝ) / (N : ℝ)) * (u₂ i - u₁ i)
  have hstep (k : ℕ) : dist (w k) (w (k + 1)) ≤ δ := (dist_pi_le_iff hδ.le).mpr fun i ↦ by
    change |w k i - w (k + 1) i| ≤ δ
    rw [show w k i - w (k + 1) i = (u₁ i - u₂ i) / (N : ℝ) by dsimp [w]; push_cast; ring,
      abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have h1 : |u₁ i - u₂ i| ≤ dist u₁ u₂ := by
      simpa only [Real.dist_eq] using dist_le_pi_dist u₁ u₂ i
    exact h1.trans (((div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast Nat.le_succ _))).trans_eq (mul_comm _ _))
  have hae : ∀ᵐ x ∂μ, ∀ k ∈ (Finset.range N : Set ℕ), |F (w k) x - F (w (k + 1)) x| ≤ C * δ ^ α :=
    (ae_ball_iff (Finset.range N).countable_toSet).mpr fun k _ ↦
      (hbd _ _ (hstep k)).mono fun x hx ↦ hx.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hstep k) hα.le) hC)
  filter_upwards [hae] with x hx
  have hw0 : w 0 = u₁ := funext fun i ↦ by simp [w]
  have hwN : w N = u₂ := funext fun i ↦ by simp [w, hN.ne']
  have htri : |F u₁ x - F u₂ x| ≤ ∑ k ∈ Finset.range N, |F (w k) x - F (w (k + 1)) x| := by
    have h := dist_le_range_sum_dist (fun k ↦ F (w k) x) N; rw [hw0, hwN, Real.dist_eq] at h
    exact h.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Real.dist_eq _ _)
  exact htri.trans ((Finset.sum_le_sum (g := fun _ ↦ C * δ ^ α)
    fun k hk ↦ hx k (Finset.mem_coe.mpr hk)).trans_eq (by simp [N]))

/-- Pointwise chaining of a local Hölder bound along linear subdivisions in `Fin d → ℝ`. -/
theorem localHolder_chain_bound_pi {d : ℕ} {f : (Fin d → ℝ) → ℝ} {C α δ : ℝ} (hα : 0 < α)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hbd : ∀ u₁ u₂, dist u₁ u₂ ≤ δ → |f u₁ - f u₂| ≤ C * dist u₁ u₂ ^ α)
    (u₁ u₂ : Fin d → ℝ) : |f u₁ - f u₂| ≤ ((⌈dist u₁ u₂ / δ⌉₊ + 1 : ℕ) : ℝ) * (C * δ ^ α) := by
  simpa using localHolder_chain_bound_pi_ae (Measure.dirac ()) (F := fun u _ ↦ f u) hα hC hδ
    (fun w₁ w₂ hw ↦ ae_of_all _ fun _ ↦ hbd w₁ w₂ hw) u₁ u₂

/-- Under `IsLocallyHolderInU v C α δ`, integrability at `uPre = 0` implies integrability
for every prefix parameter `uPre : Fin (t + 1) → ℝ`. -/
theorem integrable_concatPrefixSuffix_of_localHolder {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P :
    Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T
    + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ} (hv_meas : Measurable (Function.uncurry v))
    (hv_hold : IsLocallyHolderInU v C α δ) {t : ℕ} (ht : t ≤ T) {u : (Fin (T + 1) → ℝ) → (Fin (T +
    1) → ℝ)} (hu_meas : Measurable u) (hInt0 : Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht
    0 (suffixVec t ht (u (X ω))))) P) (uPre : Fin (t + 1) → ℝ) : Integrable (fun ω ↦ v (X ω)
    (concatPrefixSuffix ht uPre (suffixVec t ht (u (X ω))))) P := by
  let M : ℝ := ((⌈dist uPre 0 / δ⌉₊ + 1 : ℕ) : ℝ) * (C * δ ^ α)
  have hmeas : Measurable (fun ω ↦
      v (X ω) (concatPrefixSuffix ht uPre (suffixVec t ht (u (X ω))))) :=
    hv_meas.comp (hX.prodMk ((measurable_concatPrefixSuffix_right ht uPre).comp
      ((measurable_suffixVec t ht).comp (hu_meas.comp hX))))
  refine (hInt0.abs.add (integrable_const M)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  have hbd := localHolder_chain_bound_pi
    (f := fun w ↦ v (X ω) (concatPrefixSuffix ht w (suffixVec t ht (u (X ω)))))
    hv_hold.1 hv_hold.2.1 hv_hold.2.2.1 (fun w₁ w₂ hw ↦ by
      have hw' : dist (concatPrefixSuffix ht w₁ (suffixVec t ht (u (X ω))))
          (concatPrefixSuffix ht w₂ (suffixVec t ht (u (X ω)))) ≤ δ := by
        rwa [dist_concatPrefixSuffix_left]
      simpa only [dist_concatPrefixSuffix_left] using hv_hold.2.2.2 (X ω) _ _ hw') uPre 0
  linarith [abs_sub_abs_le_abs_sub
    (v (X ω) (concatPrefixSuffix ht uPre (suffixVec t ht (u (X ω)))))
    (v (X ω) (concatPrefixSuffix ht 0 (suffixVec t ht (u (X ω)))))]
end Setup
/-! ### Conditional expectation factorization (`eq:V4`) -/
section CondExpFactorization
section CondExpDefs
variable {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (P : Measure Ω) (X : Ω → Fin (T + 1) → ℝ) (v :
  (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ) {t : ℕ} (ht : t ≤ T) (uPre : Fin (t + 1) → ℝ) (u :
  (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))

/-- Conditional expectation `𝔼[v(X, concat(uPre, u_{t+1:T}(X))) | σ(X₀, …, Xₜ)]`
(Eq. (4.1)). -/
@[expose]
def stageCondExpRV : Ω → ℝ :=
  P[fun ω ↦ v (X ω) (concatPrefixSuffix ht uPre (suffixVec t ht (u (X ω)))) | processSigma X t ht]
/-- Definitional unfolding of `stageCondExpRV`. -/
theorem stageCondExpRV_def : stageCondExpRV P X v ht uPre u = P[fun ω ↦ v (X ω)
    (concatPrefixSuffix ht uPre (suffixVec t ht (u (X ω)))) | processSigma X t ht] := rfl

/-- Existence of a Borel-measurable Doob–Dynkin factor for `stageCondExpRV` (Eq. (4.1)). -/
theorem exists_stageCondExpFun : ∃ φ : (Fin (t + 1) → ℝ) → ℝ, Measurable φ ∧ stageCondExpRV P X v
    ht uPre u = φ ∘ (fun ω ↦ prefixVec t ht (X ω)) :=
  doobDynkin_exists_measurable_comp_real.mp stronglyMeasurable_condExp.measurable

/-- Canonical Borel-measurable Doob–Dynkin factor representing `stageCondExpRV`
(Eq. (4.1)). -/
def stageCondExpFun : (Fin (t + 1) → ℝ) → ℝ := (exists_stageCondExpFun P X v ht uPre u).choose
/-- `stageCondExpFun` is Borel-measurable. -/
@[fun_prop]
theorem measurable_stageCondExpFun : Measurable (stageCondExpFun P X v ht uPre u) :=
  (exists_stageCondExpFun P X v ht uPre u).choose_spec.1
/-- `stageCondExpFun` on `prefixVec t ht (X ω)` equals `stageCondExpRV` (Eq. (4.1)). -/
theorem stageCondExpFun_comp_prefixVec (ω : Ω) : stageCondExpFun P X v ht uPre u (prefixVec t ht
    (X ω)) = stageCondExpRV P X v ht uPre u ω :=
  (congrFun (exists_stageCondExpFun P X v ht uPre u).choose_spec.2 ω).symm
end CondExpDefs
/-- Uniform local Hölder estimate for `stageCondExpFun` with respect to `uPre`. -/
theorem stageCondExpFun_local_bound_ae {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T + 1) → ℝ)
    → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ} (hv_meas : Measurable (Function.uncurry v)) (hv_hold :
    IsLocallyHolderInU v C α δ) {t : ℕ} (ht : t ≤ T) {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)}
    (hu_meas : Measurable u) (hInt0 : Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht 0
    (suffixVec t ht (u (X ω))))) P) {u₁ u₂ : Fin (t + 1) → ℝ} (hu₁₂ : dist u₁ u₂ ≤ δ) : ∀ᵐ x
    ∂prefixLaw P X t ht, |stageCondExpFun P X v ht u₁ u x - stageCondExpFun P X v ht u₂ u x| ≤ C *
    dist u₁ u₂ ^ α := by
  let F₁ : Ω → ℝ := fun ω ↦ v (X ω) (concatPrefixSuffix ht u₁ (suffixVec t ht (u (X ω))))
  let F₂ : Ω → ℝ := fun ω ↦ v (X ω) (concatPrefixSuffix ht u₂ (suffixVec t ht (u (X ω))))
  have hInt₁ := integrable_concatPrefixSuffix_of_localHolder hX hv_meas hv_hold ht hu_meas hInt0 u₁
  have hInt₂ := integrable_concatPrefixSuffix_of_localHolder hX hv_meas hv_hold ht hu_meas hInt0 u₂
  have hdiff_bd : ∀ᵐ ω ∂P, |F₁ ω - F₂ ω| ≤ C * dist u₁ u₂ ^ α := ae_of_all _ fun ω ↦ by
    have hdk : dist (concatPrefixSuffix ht u₁ (suffixVec t ht (u (X ω))))
        (concatPrefixSuffix ht u₂ (suffixVec t ht (u (X ω)))) ≤ δ := by
      rwa [dist_concatPrefixSuffix_left]
    simpa only [F₁, F₂, dist_concatPrefixSuffix_left] using hv_hold.2.2.2 (X ω) _ _ hdk
  have hae_P : ∀ᵐ ω ∂P, |stageCondExpFun P X v ht u₁ u (prefixVec t ht (X ω)) -
      stageCondExpFun P X v ht u₂ u (prefixVec t ht (X ω))| ≤ C * dist u₁ u₂ ^ α := by
    filter_upwards [(condExp_sub hInt₁ hInt₂ _).symm, abs_condExp_ae_le_condExp_abs (F₁ - F₂),
      condExp_le_nonneg_const (m := processSigma X t ht)
        (mul_nonneg hv_hold.2.1 (Real.rpow_nonneg dist_nonneg _)) hdiff_bd] with ω hsub habs hconst
    rw [stageCondExpFun_comp_prefixVec, stageCondExpFun_comp_prefixVec, stageCondExpRV_def,
      stageCondExpRV_def, show P[F₁ | processSigma X t ht] ω - P[F₂ | processSigma X t ht] ω =
        P[F₁ - F₂ | processSigma X t ht] ω from hsub]
    exact habs.trans hconst
  exact (ae_prefixLaw_iff hX ht (measurableSet_le (continuous_abs.measurable.comp
    ((measurable_stageCondExpFun P X v ht u₁ u).sub
      (measurable_stageCondExpFun P X v ht u₂ u))) measurable_const)).mpr hae_P

/-- Under `B ≤ v x u`, `stageCondExpFun P X v ht uPre u` is bounded below by `B` a.e. -/
theorem bddBelow_stageCondExpFun_of_bddBelow {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℕ} {P :
    Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T
    + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {B : ℝ} (hB : ∀ x u, B ≤ v x u) {t : ℕ} (ht : t ≤ T) (uPre
    : Fin (t + 1) → ℝ) {u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ)} (hInt : Integrable (fun ω ↦ v
    (X ω) (concatPrefixSuffix ht uPre (suffixVec t ht (u (X ω))))) P) : (fun _ : Fin (t + 1) → ℝ ↦
    B) ≤ᵐ[prefixLaw P X t ht] stageCondExpFun P X v ht uPre u := by
  have hmono := condExp_mono (m := processSigma X t ht) (integrable_const B) hInt
    (ae_of_all _ fun ω ↦ hB _ _)
  rw [condExp_const (processSigma_le X t ht hX) B] at hmono
  refine (ae_prefixLaw_iff hX ht (measurableSet_le measurable_const
    (measurable_stageCondExpFun P X v ht uPre u))).mpr ?_
  filter_upwards [hmono] with ω hω
  simpa only [stageCondExpFun_comp_prefixVec, stageCondExpRV_def] using hω

/-- Existential lower-bound wrapper on `stageCondExpFun` from `B ≤ v x u`. -/
theorem exists_lowerBound_stageCondExpFun_of_bddBelow {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {P :
    Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin (T + 1) → ℝ} (hX : Measurable X) {v : (Fin (T
    + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {𝒰 : Set ((Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ))} {B : ℝ}
    (hB : ∀ x u, B ≤ v x u) {t : ℕ} (ht : t ≤ T) (uPre : Fin (t + 1) → ℝ) (hInt : ∀ u ∈ 𝒰,
    Integrable (fun ω ↦ v (X ω) (concatPrefixSuffix ht uPre (suffixVec t ht (u (X ω))))) P) : ∃ L
    : (Fin (t + 1) → ℝ) → ℝ, AEMeasurable L (prefixLaw P X t ht) ∧ ∀ u ∈ 𝒰, L ≤ᵐ[prefixLaw P X t
    ht] stageCondExpFun P X v ht uPre u :=
  ⟨fun _ ↦ B, aemeasurable_const,
    fun u hu ↦ bddBelow_stageCondExpFun_of_bddBelow hX hB ht uPre (hInt u hu)⟩
end CondExpFactorization
/-! ### General Kolmogorov–Chentsov + rational-refinement helper -/
section KolmogorovHelper
/-- Rational-coordinate embedding `(Fin d → ℚ) → (Fin d → ℝ)`. -/
@[expose]
def ratVec {d : ℕ} (q : Fin d → ℚ) : Fin d → ℝ := fun i ↦ (q i : ℝ)
private lemma dense_range_ratVec {d : ℕ} : Dense (Set.range (ratVec (d := d))) := by
  rw [Metric.dense_iff]; intro w r hr
  have hcoord : ∀ i : Fin d, ∃ q : ℚ, |(q : ℝ) - w i| < r / 2 := fun i ↦ by
    obtain ⟨q, _⟩ := exists_rat_btwn (show w i - r / 2 < w i + r / 2 by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hcoord; refine ⟨ratVec q, ?_, Set.mem_range_self q⟩; rw [Metric.mem_ball]
  exact ((dist_pi_le_iff (by positivity)).mpr fun i ↦ (hq i).le).trans_lt (by linarith)

/-- Sequential approximation of any vector `w : Fin d → ℝ` by rational-coordinate vectors. -/
theorem exists_seq_ratVec_tendsto {d : ℕ} (w : Fin d → ℝ) : ∃ r : ℕ → Fin d → ℚ, Tendsto
    (fun k ↦ ratVec (r k)) atTop (𝓝 w) := by
  obtain ⟨q, hq_mem, hq_lim⟩ :=
    mem_closure_iff_seq_limit.mp (dense_range_ratVec.closure_eq.symm ▸ mem_univ w)
  choose r hr using fun k ↦ hq_mem k; exact ⟨r, by simpa only [hr] using hq_lim⟩
private lemma tendsto_two_mul_min_rpow {C α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) : Tendsto (fun k : ℕ
    ↦ 2 * C * (min δ (1 / ((k : ℝ) + 1))) ^ α) atTop (𝓝 0) := by
  have hmin : Tendsto (fun k : ℕ ↦ min δ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ ↦ le_min hδ.le (by positivity)) (fun _ ↦ min_le_right _ _)
  simpa only [Real.zero_rpow hα.ne', mul_zero] using
    tendsto_const_nhds.mul (hmin.rpow_const (Or.inr hα.le))
private lemma localHolder_of_dense_ratVec {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f)
    {C α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (h_rat : ∀ q₁ q₂ : Fin d → ℚ, dist (ratVec q₁) (ratVec
    q₂) ≤ δ → |f (ratVec q₁) - f (ratVec q₂)| ≤ C * dist (ratVec q₁) (ratVec q₂) ^ α) (w₁ w₂ : Fin
    d → ℝ) (hw : dist w₁ w₂ ≤ δ) : |f w₁ - f w₂| ≤ C * dist w₁ w₂ ^ α := by
  have hlt (u₁ u₂ : Fin d → ℝ) (hu : dist u₁ u₂ < δ) : |f u₁ - f u₂| ≤ C * dist u₁ u₂ ^ α := by
    obtain ⟨r₁, hr₁⟩ := exists_seq_ratVec_tendsto u₁
    obtain ⟨r₂, hr₂⟩ := exists_seq_ratVec_tendsto u₂
    exact le_of_tendsto_of_tendsto (((hf_cont.tendsto u₁).comp hr₁ |>.sub
      ((hf_cont.tendsto u₂).comp hr₂)).abs)
      (tendsto_const_nhds.mul ((hr₁.dist hr₂).rpow_const (Or.inr hα.le)))
      (((hr₁.dist hr₂).eventually (gt_mem_nhds hu)).mono fun k hk ↦ h_rat (r₁ k) (r₂ k) hk.le)
  rcases lt_or_eq_of_le hw with hlt_w | heq_w
  · exact hlt w₁ w₂ hlt_w
  · let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)
    have htseq : Tendsto tseq atTop (𝓝 1) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun k ↦ by dsimp; push_cast; ring_nf
      exact (by simpa using tendsto_const_nhds.sub hdiv :
          Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1)).congr
        fun k ↦ by dsimp only [tseq]; field_simp; ring
    let w₂n : ℕ → Fin d → ℝ := fun k i ↦ w₁ i + tseq k * (w₂ i - w₁ i)
    have hw₂n_lim : Tendsto w₂n atTop (𝓝 w₂) := tendsto_pi_nhds.mpr fun i ↦ by
      simpa [w₂n] using (tendsto_const_nhds.add (htseq.mul tendsto_const_nhds) :
        Tendsto (fun k ↦ w₁ i + tseq k * (w₂ i - w₁ i)) atTop (𝓝 (w₁ i + 1 * (w₂ i - w₁ i))))
    have hw₂n_dist (k : ℕ) : dist w₁ (w₂n k) < δ := by
      have ht0 : 0 ≤ tseq k := by positivity
      have ht1 : tseq k < 1 := by dsimp [tseq]; rw [div_lt_one (by positivity)]; linarith
      have hle : dist w₁ (w₂n k) ≤ tseq k * dist w₁ w₂ :=
        (dist_pi_le_iff (mul_nonneg ht0 dist_nonneg)).mpr fun i ↦ by
          change |w₁ i - (w₁ i + tseq k * (w₂ i - w₁ i))| ≤ tseq k * dist w₁ w₂
          rw [show w₁ i - (w₁ i + tseq k * (w₂ i - w₁ i)) = -tseq k * (w₂ i - w₁ i) by ring,
            abs_mul, abs_neg, abs_of_nonneg ht0]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.dist_eq, abs_sub_comm] using dist_le_pi_dist w₁ w₂ i) ht0
      calc dist w₁ (w₂n k) ≤ tseq k * dist w₁ w₂ := hle
        _ = tseq k * δ := by rw [heq_w]
        _ < 1 * δ := mul_lt_mul_of_pos_right ht1 hδ
        _ = δ := one_mul δ
    exact le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub ((hf_cont.tendsto w₂).comp hw₂n_lim)).abs)
      (tendsto_const_nhds.mul ((tendsto_const_nhds.dist hw₂n_lim).rpow_const (Or.inr hα.le)))
      (Eventually.of_forall fun k ↦ hlt w₁ (w₂n k) (hw₂n_dist k))

/-- Joint Borel-measurability, continuity, and uniform local Hölder regularity predicate for a
version `WHat` of an indexed family `W`. -/
@[expose]
def IsStageHolderVersion {S : Type*} [MeasurableSpace S] (μ : Measure S) {d T : ℕ} (v : (Fin (T +
    1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ) (W : (Fin d → ℝ) → S → ℝ) (r : ℝ) (WHat : S → (Fin d → ℝ) →
    ℝ) : Prop :=
  Measurable (Function.uncurry WHat) ∧ (∀ w, (fun x ↦ WHat x w) =ᵐ[μ] W w) ∧
  (∀ x, Continuous (WHat x)) ∧
  (∀ (C α δ : ℝ), IsLocallyHolderInU v C α δ →
    (∀ (x : S) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < α / r → MemHolderLocally γ (WHat x)) ∧
    (∀ᵐ x ∂μ, ∀ w₁ w₂, dist w₁ w₂ ≤ δ → |WHat x w₁ - WHat x w₂| ≤ C * dist w₁ w₂ ^ α))
/-- Multidimensional Kolmogorov–Chentsov version on `Fin d → ℝ` under a local Bochner-moment
or pointwise a.e. Hölder increment bound. -/
theorem exists_measurable_locallyHolder_version_of_local_ae_bound {S : Type*}
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {d : ℕ} {C α δ : ℝ} (hα : 0 < α)
    (hC : 0 ≤ C) (hδ : 0 < δ) {W : (Fin d → ℝ) → S → ℝ} (hW_meas : ∀ w, Measurable (W w)) (hW_bd :
    ∀ w₁ w₂, dist w₁ w₂ ≤ δ → ∀ᵐ x ∂μ, |W w₁ x - W w₂ x| ≤ C * dist w₁ w₂ ^ α) : ∃ WHat : S → (Fin
    d → ℝ) → ℝ, Measurable (Function.uncurry WHat) ∧ (∀ w, (fun x ↦ WHat x w) =ᵐ[μ] W w) ∧ (∀ x,
    Continuous (WHat x)) ∧ (∀ (C' α' δ' : ℝ), 0 < α' → 0 ≤ C' → 0 < δ' → (∀ w₁ w₂, dist w₁ w₂ ≤ δ'
    → ∀ᵐ x ∂μ, |W w₁ x - W w₂ x| ≤ C' * dist w₁ w₂ ^ α') → (∀ (x : S) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ
    : ℝ) < α' → MemHolderLocally γ (WHat x)) ∧ (∀ᵐ x ∂μ, ∀ w₁ w₂, dist w₁ w₂ ≤ δ' → |WHat x w₁ -
    WHat x w₂| ≤ C' * dist w₁ w₂ ^ α')) := by
  classical
  let q : ℝ := (d : ℝ) + 1; let p : ℝ := q / α
  have hp : 0 < p := div_pos (by dsimp [q]; positivity) hα
  have hbound_p {w₁ w₂ : Fin d → ℝ} (hw : dist w₁ w₂ ≤ δ) :
      ∀ᵐ x ∂μ, |W w₁ x - W w₂ x| ^ p ≤ C ^ p * dist w₁ w₂ ^ q :=
    (hW_bd w₁ w₂ hw).mono fun _ hx ↦ (Real.rpow_le_rpow (abs_nonneg _) hx hp.le).trans_eq (by
      rw [Real.mul_rpow hC (Real.rpow_nonneg dist_nonneg _), ← Real.rpow_mul dist_nonneg,
        show α * p = q by dsimp [p]; field_simp])
  have hint : ∀ w₁ w₂, dist w₁ w₂ ≤ δ → Integrable (fun x ↦ |W w₁ x - W w₂ x| ^ p) μ :=
    fun w₁ w₂ hw ↦ (integrable_const (C ^ p * dist w₁ w₂ ^ q)).mono'
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
        ((hW_meas w₁).sub (hW_meas w₂)).aestronglyMeasurable)
      ((hbound_p hw).mono fun _ hx ↦ by
        rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  have hmom : ∀ w₁ w₂, dist w₁ w₂ ≤ δ → ∫ x, |W w₁ x - W w₂ x| ^ p ∂μ ≤ C ^ p * dist w₁ w₂ ^ q :=
    fun w₁ w₂ hw ↦ (integral_mono_ae (hint w₁ w₂ hw) (integrable_const _) (hbound_p hw)).trans_eq
      (by rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul])
  obtain ⟨Y, hY_mod, hY_meas, hY_cont, -, -, -⟩ :=
    ProbabilityTheory.exists_measurable_locallyHolder_modification_pi_real_of_local_moment_bound
      hp (by dsimp [q]; linarith) hδ (Real.rpow_nonneg hC p)
      (fun w ↦ (hW_meas w).aestronglyMeasurable) hint hmom
  let WHat₀ : S → (Fin d → ℝ) → ℝ := fun x w ↦ Y w x
  let RW : Set (ℚ × ℚ × ℚ) := {r | 0 < (r.2.1 : ℝ) ∧ 0 ≤ (r.1 : ℝ) ∧ 0 < (r.2.2 : ℝ) ∧
    ∀ w₁ w₂, dist w₁ w₂ ≤ (r.2.2 : ℝ) →
      ∀ᵐ x ∂μ, |W w₁ x - W w₂ x| ≤ (r.1 : ℝ) * dist w₁ w₂ ^ (r.2.1 : ℝ)}
  let Gr : ℚ × ℚ × ℚ → Set S := fun r ↦
    (⋂ q : Fin d → ℚ, {x | WHat₀ x (ratVec q) = W (ratVec q) x}) ∩
      (⋂ q₁ : Fin d → ℚ, ⋂ q₂ : Fin d → ℚ, ⋂ (_ : dist (ratVec q₁) (ratVec q₂) ≤ (r.2.2 : ℝ)),
        {x | |WHat₀ x (ratVec q₁) - WHat₀ x (ratVec q₂)| ≤
          (r.1 : ℝ) * dist (ratVec q₁) (ratVec q₂) ^ (r.2.1 : ℝ)})
  have hGr_meas (r : ℚ × ℚ × ℚ) : MeasurableSet (Gr r) :=
    (MeasurableSet.iInter fun q ↦ (hY_meas (ratVec q)).stronglyMeasurable.measurableSet_eq_fun
      (hW_meas (ratVec q)).stronglyMeasurable).inter (MeasurableSet.iInter fun q₁ ↦
      MeasurableSet.iInter fun q₂ ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le
        (continuous_abs.measurable.comp ((hY_meas (ratVec q₁)).sub (hY_meas (ratVec q₂))))
        measurable_const)
  have hGr_ae (r : ℚ × ℚ × ℚ) (hr : r ∈ RW) : ∀ᵐ x ∂μ, x ∈ Gr r := by
    have h1 := ae_all_iff.mpr fun q : Fin d → ℚ ↦ (hY_mod (ratVec q)).symm
    have h2 : ∀ᵐ x ∂μ, ∀ q₁ q₂ : Fin d → ℚ, dist (ratVec q₁) (ratVec q₂) ≤ (r.2.2 : ℝ) →
        |WHat₀ x (ratVec q₁) - WHat₀ x (ratVec q₂)| ≤
          (r.1 : ℝ) * dist (ratVec q₁) (ratVec q₂) ^ (r.2.1 : ℝ) := by
      rw [ae_all_iff]; intro q₁; rw [ae_all_iff]; intro q₂
      by_cases hd : dist (ratVec q₁) (ratVec q₂) ≤ (r.2.2 : ℝ)
      · filter_upwards [(hY_mod (ratVec q₁)).symm, (hY_mod (ratVec q₂)).symm,
          hr.2.2.2 (ratVec q₁) (ratVec q₂) hd] with x hx₁ hx₂ hbd _
        simpa only [WHat₀, hx₁, hx₂] using hbd
      · exact ae_of_all _ fun _ h ↦ absurd h hd
    filter_upwards [h1, h2] with x hx₁ hx₂
    exact ⟨mem_iInter.mpr hx₁,
      mem_iInter.mpr fun q₁ ↦ mem_iInter.mpr fun q₂ ↦ mem_iInter.mpr fun hd ↦ hx₂ q₁ q₂ hd⟩
  let G : Set S := ⋂ r ∈ RW, Gr r
  have hG_meas : MeasurableSet G := MeasurableSet.biInter (Set.to_countable RW) fun r _ ↦ hGr_meas r
  have hG_ae : ∀ᵐ x ∂μ, x ∈ G := ((ae_ball_iff (Set.to_countable RW)).mpr
    fun r hr ↦ hGr_ae r hr).mono fun _ hx ↦ mem_iInter₂.mpr hx
  let WHat : S → (Fin d → ℝ) → ℝ := fun x w ↦ if x ∈ G then WHat₀ x w else 0
  refine ⟨WHat, Measurable.ite (hG_meas.preimage measurable_fst)
      ((measurable_uncurry_of_continuous_of_measurable hY_cont hY_meas).comp measurable_swap)
      measurable_const,
    fun w ↦ by filter_upwards [hG_ae, (hY_mod w).symm] with x hxG hxw; simp [WHat, WHat₀, hxG, hxw],
    fun x ↦ ?_, fun C' α' δ' hα' hC' hδ' hbd' ↦ ⟨fun x γ hγ₀ hγ ↦ ?_, ?_⟩⟩
  · by_cases hxG : x ∈ G
    · simpa only [WHat, WHat₀, ite_eq_left hxG] using hY_cont x
    · simpa only [WHat, ite_eq_right hxG] using
        (continuous_const : Continuous fun _ : Fin d → ℝ ↦ (0 : ℝ))
  · by_cases hxG : x ∈ G
    · obtain ⟨α_q, hα_gt, hα_lt⟩ := exists_rat_btwn hγ
      let C_q : ℚ := (⌈C'⌉₊ : ℚ); let δ_q : ℚ := 1 / ((⌈(min δ' 1)⁻¹⌉₊ : ℚ) + 1)
      have hαq_pos : 0 < (α_q : ℝ) := hγ₀.trans hα_gt
      have hCq_ge : C' ≤ (C_q : ℝ) := by dsimp [C_q]; exact_mod_cast Nat.le_ceil C'
      have hCq_nonneg : 0 ≤ (C_q : ℝ) := hC'.trans hCq_ge
      have hδq_pos : 0 < (δ_q : ℝ) := by dsimp [δ_q]; positivity
      have hδq_le : (δ_q : ℝ) ≤ min δ' 1 := by
        have h1 : (min δ' 1)⁻¹ ≤ ((⌈(min δ' 1)⁻¹⌉₊ : ℝ) + 1) := (Nat.le_ceil _).trans (by linarith)
        dsimp only [δ_q]; push_cast
        rw [one_div, inv_le_comm₀ (by positivity) (lt_min hδ' zero_lt_one)]; exact h1
      have hr_mem : (C_q, α_q, δ_q) ∈ RW := by
        refine ⟨hαq_pos, hCq_nonneg, hδq_pos, fun w₁ w₂ hw ↦ ?_⟩
        filter_upwards [hbd' w₁ w₂ (hw.trans (hδq_le.trans (min_le_left _ _)))] with y hy
        refine hy.trans (mul_le_mul hCq_ge ?_ (Real.rpow_nonneg dist_nonneg _) hCq_nonneg)
        rcases eq_or_lt_of_le (dist_nonneg (x := w₁) (y := w₂)) with hd0 | hdpos
        · rw [← hd0, Real.zero_rpow hα'.ne', Real.zero_rpow hαq_pos.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hdpos (hw.trans (hδq_le.trans (min_le_right _ _)))
            hα_lt.le
      have hxGr := mem_iInter₂.mp hxG (C_q, α_q, δ_q) hr_mem
      have hloc_bd := localHolder_of_dense_ratVec (hY_cont x) hαq_pos hδq_pos fun q₁ q₂ hq ↦ by
        simpa only [WHat₀, mem_ofPred_eq] using
          mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hxGr.2 q₁) q₂) hq
      refine fun w ↦ ⟨Metric.ball w ((δ_q : ℝ) / 2),
        Metric.ball_mem_nhds w (half_pos hδq_pos), ⟨((C_q : ℝ).toNNReal), fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩⟩
      have hsum : dist w₁ w + dist w₂ w ≤ (δ_q : ℝ) := (add_le_add (Metric.mem_ball.mp hw₁).le
        (Metric.mem_ball.mp hw₂).le).trans_eq (add_halves _)
      have hw12 : dist w₁ w₂ ≤ (δ_q : ℝ) := (show dist w₁ w₂ ≤ dist w₁ w + dist w₂ w by
        simpa only [dist_comm w₂ w] using dist_triangle w₁ w w₂).trans hsum
      have hpow : dist w₁ w₂ ^ (α_q : ℝ) ≤ dist w₁ w₂ ^ (γ : ℝ) := by
        rcases eq_or_lt_of_le (dist_nonneg (x := w₁) (y := w₂)) with hd0 | hdpos
        · rw [← hd0, Real.zero_rpow hαq_pos.ne', Real.zero_rpow hγ₀.ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hdpos
            (hw12.trans (hδq_le.trans (min_le_right _ _))) hα_gt.le
      dsimp only [WHat, WHat₀]; rw [ite_eq_left hxG, ite_eq_left hxG, edist_dist, edist_dist,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ hCq_nonneg, ← ENNReal.ofReal_mul hCq_nonneg]
      exact ENNReal.ofReal_le_ofReal
        ((hloc_bd w₁ w₂ hw12).trans (mul_le_mul_of_nonneg_left hpow hCq_nonneg))
    · refine fun w ↦ ⟨Set.univ, Filter.univ_mem, ⟨0, fun w₁ _ w₂ _ ↦ ?_⟩⟩
      dsimp only [WHat]; rw [ite_eq_right hxG, ite_eq_right hxG]; simp
  · have h1 := ae_all_iff.mpr fun q : Fin d → ℚ ↦ by
      filter_upwards [hG_ae, (hY_mod (ratVec q)).symm] with x hxG hxq
      simpa only [WHat, WHat₀, ite_eq_left hxG] using hxq
    have h2 : ∀ᵐ x ∂μ, ∀ q₁ q₂ : Fin d → ℚ, dist (ratVec q₁) (ratVec q₂) ≤ δ' →
        |W (ratVec q₁) x - W (ratVec q₂) x| ≤ C' * dist (ratVec q₁) (ratVec q₂) ^ α' := by
      rw [ae_all_iff]; intro q₁; rw [ae_all_iff]; intro q₂
      by_cases hd : dist (ratVec q₁) (ratVec q₂) ≤ δ'
      · exact (hbd' (ratVec q₁) (ratVec q₂) hd).mono fun _ hx _ ↦ hx
      · exact ae_of_all _ fun _ h ↦ absurd h hd
    filter_upwards [h1, h2, hG_ae] with x hx₁ hx₂ hxG w₁ w₂ hw
    dsimp only [WHat, WHat₀]; rw [ite_eq_left hxG, ite_eq_left hxG]
    exact localHolder_of_dense_ratVec (hY_cont x) hα' hδ'
      (fun q₁ q₂ hq ↦ by rw [hx₁ q₁, hx₁ q₂]; exact hx₂ q₁ q₂ hq) w₁ w₂ hw
/-- Existence of a jointly measurable, continuous, locally Hölder version `IsStageHolderVersion`
from local a.e. increment bounds. -/
theorem exists_stageVersion_of_local_bound {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {d T : ℕ} {v : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ} {C α δ : ℝ}
    (hv_hold : IsLocallyHolderInU v C α δ) {W : (Fin d → ℝ) → S → ℝ} (hW_meas : ∀ w, Measurable (W
    w)) (hW_bd : ∀ (C' α' δ' : ℝ), IsLocallyHolderInU v C' α' δ' → ∀ w₁ w₂, dist w₁ w₂ ≤ δ' → ∀ᵐ x
    ∂μ, |W w₁ x - W w₂ x| ≤ C' * dist w₁ w₂ ^ α') (r : ℝ) (hr : 1 ≤ r) : ∃ WHat : S → (Fin d → ℝ)
    → ℝ, IsStageHolderVersion μ v W r WHat := by
  obtain ⟨WHat, hm, hmod, hcont, hprop⟩ :=
    exists_measurable_locallyHolder_version_of_local_ae_bound μ hv_hold.1 hv_hold.2.1 hv_hold.2.2.1
      hW_meas (hW_bd C α δ hv_hold)
  refine ⟨WHat, hm, hmod, hcont, fun C' α' δ' h' ↦ ?_⟩
  have hsub := hprop C' α' δ' h'.1 h'.2.1 h'.2.2.1 (hW_bd C' α' δ' h')
  exact ⟨fun x γ hγ₀ hγ ↦ hsub.1 x γ hγ₀ (hγ.trans_le (div_le_self h'.1.le hr)), hsub.2⟩
end KolmogorovHelper

end

end Papers.arxiv_2102_07464
