module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.CostExpansions
public import Papers.arxiv_2109_12562.StabilitySufficiency

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Papers.arxiv_2109_12562.StabilityNecessity

/-!
# Propositions 1 & 2 (Repaired Cost Covariances) and `v = 2` Trajectory Refutation of `dotF`

Establishes the stochastic moment and quadratic cost identities of Propositions 1 and 2 of
`arXiv:2109.12562v5` (Section IV-B) on genuine `WncsRealization` probability spaces under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with genuine `v = 2`
trajectory counterexamples showing the printed `dotF` (`+ checkF`) sign and `paperDotE`
(`-\tau_k^n`) exponent fail while `repairedDotF` and `repairedDotE` hold.

## Main declarations

- `Papers.«arxiv-2109.12562».expectedOuterProduct_plantState_eq_paperV`,
  `Papers.«arxiv-2109.12562».proposition_one_repaired`.
- `Papers.«arxiv-2109.12562».expectedOuterProduct_remoteEst_eq_repairedVHat`,
  `Papers.«arxiv-2109.12562».proposition_two_repaired`.
- `Papers.«arxiv-2109.12562».ratTwoPlant`,
  `Papers.«arxiv-2109.12562».proposition_two_literal_dotF_traj_false`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section IV-B (Proposition 1, Eqs. (20)–(21), lines 564–588):
    `expectedOuterProduct_plantState_eq_paperV`, `proposition_one_repaired`.
  - Section IV-B (Proposition 2, Eqs. (22)–(23), lines 591–620):
    `expectedOuterProduct_remoteEst_eq_repairedVHat`, `proposition_two_repaired`,
    `proposition_two_literal_dotF_traj_false`, `proposition_two_literal_dotE_traj_false`.

## Formalization notes

See `README.md` (`## Formalization Notes`):
- `Manuscript.tex:605`: `paperDotE` includes a spurious `-\tau_k^n` in the exponent of
  `\mathbf{Z}`; repaired in `repairedDotE` (`proposition_two_literal_dotE_traj_false`).
- `Manuscript.tex:606`: `dotF` uses `+ \check{\mathbf{F}}` instead of `- \check{\mathbf{F}}`;
  refuted on a genuine `v = 2` trajectory in `proposition_two_literal_dotF_traj_false` and
  repaired in `repairedDotF`.
- `Manuscript.tex:615` (Eq. (23)): `paperVHat` uses `\mathbf{Q}_w` in the measurement-noise
  sums instead of `\mathbf{Q}_v`; repaired in `repairedVHat`.
- `Manuscript.tex:593–602` (Eq. (22)): pre-decision AoI state requires `(ext, \gamma_k)` via
  `ExtendedAoiState` and `repairedCtrlCost`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Sensor-error moments and pairwise shock independence -/

section ShockMoments

private def idleCausalPolicy (net : WncsNetwork) : CausalPolicy net where
  choose _ _ := SchedAction.idle net.N net.M
  measurable_choose _ a := by
    by_cases h : SchedAction.idle net.N net.M = a <;> simp [h]

private lemma sensorError_eq_of_u {P : LinearPlant} (x₀ xs₀ : Fin P.n → ℝ)
    (u₁ u₂ : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (k : ℕ) :
    sensorError P x₀ xs₀ u₁ w v k = sensorError P x₀ xs₀ u₂ w v k := by
  induction k with
  | zero => rw [sensorError_zero, sensorError_zero]
  | succ k ih => rw [sensorError_succ, sensorError_succ, ih]

private lemma sensorError_eq_pureSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N)
    (u : Ω → ℕ → Fin (net.plants i).m → ℝ) (k : ℕ) (ω : Ω) :
    sensorError (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (u ω)
      (fun t ↦ R.w i t ω) (fun t ↦ R.v i t ω) k =
      pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω := by
  let π0 := idleCausalPolicy net
  have h1 : sensorError (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (u ω)
      (fun t ↦ R.w i t ω) (fun t ↦ R.v i t ω) k =
      clSensorErr π0 R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i k ω := by
    rw [clSensorErr_eq_sensorError]
    exact sensorError_eq_of_u _ _ _ _ _ _ k
  exact h1.trans (clSensorErr_eq_pureSensorErr π0 R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i k ω)

private lemma memLp_pureSensorErr' {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N) (k : ℕ)
    (j : Fin (net.plants i).n) :
    MemLp (fun ω ↦ pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω j) 2 μ := by
  have h := memLp_clSensorErr (idleCausalPolicy net) R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i k j
  simpa only [clSensorErr_eq_pureSensorErr] using h

private lemma vecMean_pureSensorErr' {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N) (k : ℕ) :
    vecMean μ (pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k) = 0 := by
  have h : clSensorErr (idleCausalPolicy net) R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i k =
      pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k := by
    ext ω j
    exact congr_fun (clSensorErr_eq_pureSensorErr (idleCausalPolicy net) R _ _ i k ω) j
  rw [← h]
  exact vecMean_clSensorErr (idleCausalPolicy net) R _ _ i k

private lemma vecCov_pureSensorErr' {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N) (k : ℕ) :
    vecCov μ (pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k) =
      (net.plants i).steadyErrCov := by
  have h : clSensorErr (idleCausalPolicy net) R (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) i k =
      pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k := by
    ext ω j
    exact congr_fun (clSensorErr_eq_pureSensorErr (idleCausalPolicy net) R _ _ i k ω) j
  rw [← h]
  exact vecCov_clSensorErr (idleCausalPolicy net) R _ _ i k

private def shockMatch {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : WncsRealization net Ω μ) : (idx : WncsShockIdx net.N net.M) → Ω → WncsShockType net idx
  | Sum.inl () => fun ω i ↦ (R.x0 i ω, R.es0 i ω)
  | Sum.inr (Sum.inl (i, k)) => R.w i k
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => R.v i (k + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k)))) => R.chS m i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k)))) => R.chC m i k

private lemma localShockFun_eq_shockMatch {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (idx : WncsShockIdx net.N net.M) (ω : Ω) :
    localShockFun R idx ω = shockMatch R idx ω := by
  rcases idx with u | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩
  · cases u; simp [shockMatch]
  all_goals simp [shockMatch]

private lemma aemeasurable_shockMatch {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (idx : WncsShockIdx net.N net.M) :
    AEMeasurable (shockMatch R idx) μ :=
  (aemeasurable_localShockFun R idx).congr (ae_of_all μ (localShockFun_eq_shockMatch R idx))

private lemma pureSensorErr_indepFun_w {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N) {s q : ℕ} (hsq : s ≤ q) :
    pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) s ⟂ᵢ[μ] R.w i q := by
  classical
  obtain ⟨f, hf_meas, hf_eq⟩ := pureSensorErr_eq_fromPrefix R i s
  let idxW : WncsShockIdx net.N net.M := Sum.inr (Sum.inl (i, q))
  have hdisj : Disjoint (dataShockIndices net s) ({idxW} : Finset _) := by
    rw [Finset.disjoint_right]
    rintro x hx
    simp only [Finset.mem_singleton] at hx
    rw [hx, mem_dataShockIndices_iff]
    omega
  have hind := R.hIndep.indepFun_finset₀ (dataShockIndices net s) {idxW} hdisj
    (aemeasurable_shockMatch R)
  have heq : pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) s =
      f ∘ fun ω (idx : dataShockIndices net s) ↦ shockMatch R idx.1 ω := by
    ext ω j
    rw [hf_eq ω]
    congr 2
    funext idx
    exact localShockFun_eq_shockMatch R idx.1 ω
  rw [heq]
  exact hind.comp hf_meas (measurable_pi_apply (⟨idxW, Finset.mem_singleton_self idxW⟩ :
    ({idxW} : Finset _)))

private lemma pureSensorErr_indepFun_v {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N) {s q : ℕ} (hsq : s < q) :
    pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) s ⟂ᵢ[μ] R.v i q := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨f, hf_meas, hf_eq⟩ := pureSensorErr_eq_fromPrefix R i s
  let idxV : WncsShockIdx net.N net.M := Sum.inr (Sum.inr (Sum.inl (i, m)))
  have hdisj : Disjoint (dataShockIndices net s) ({idxV} : Finset _) := by
    rw [Finset.disjoint_right]
    rintro x hx
    simp only [Finset.mem_singleton] at hx
    rw [hx, mem_dataShockIndices_iff]
    omega
  have hind := R.hIndep.indepFun_finset₀ (dataShockIndices net s) {idxV} hdisj
    (aemeasurable_shockMatch R)
  have heq : pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) s =
      f ∘ fun ω (idx : dataShockIndices net s) ↦ shockMatch R idx.1 ω := by
    ext ω j
    rw [hf_eq ω]
    congr 2
    funext idx
    exact localShockFun_eq_shockMatch R idx.1 ω
  rw [heq]
  exact hind.comp hf_meas (measurable_pi_apply (⟨idxV, Finset.mem_singleton_self idxV⟩ :
    ({idxV} : Finset _)))

private lemma w_indepFun_w {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : WncsRealization net Ω μ) (i : Fin net.N) {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    R.w i q₁ ⟂ᵢ[μ] R.w i q₂ :=
  R.hIndep.indepFun (i := Sum.inr (Sum.inl (i, q₁))) (j := Sum.inr (Sum.inl (i, q₂)))
    (by simp [hne])

private lemma v_indepFun_v {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : WncsRealization net Ω μ) (i : Fin net.N) {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hne : q₁ ≠ q₂) : R.v i q₁ ⟂ᵢ[μ] R.v i q₂ := by
  obtain ⟨m₁, rfl⟩ : ∃ m₁, q₁ = m₁ + 1 := ⟨q₁ - 1, by omega⟩
  obtain ⟨m₂, rfl⟩ : ∃ m₂, q₂ = m₂ + 1 := ⟨q₂ - 1, by omega⟩
  exact R.hIndep.indepFun (i := Sum.inr (Sum.inr (Sum.inl (i, m₁))))
    (j := Sum.inr (Sum.inr (Sum.inl (i, m₂)))) (by simp; omega)

private lemma w_indepFun_v {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : WncsRealization net Ω μ) (i : Fin net.N) (q₁ : ℕ) {q₂ : ℕ} (hq₂ : 1 ≤ q₂) :
    R.w i q₁ ⟂ᵢ[μ] R.v i q₂ := by
  obtain ⟨m₂, rfl⟩ : ∃ m₂, q₂ = m₂ + 1 := ⟨q₂ - 1, by omega⟩
  exact R.hIndep.indepFun (i := Sum.inr (Sum.inl (i, q₁)))
    (j := Sum.inr (Sum.inr (Sum.inl (i, m₂)))) (by simp)

end ShockMoments

/-! ### Second-moment and covariance calculus for finite sums -/

section SecondMomentSums

private lemma memLp_finset_sum {α Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset α} {T : α → Ω → ι → ℝ} (hL2 : ∀ a ∈ S, ∀ j, MemLp (fun ω ↦ T a ω j) 2 μ)
    (j : ι) : MemLp (fun ω ↦ (∑ a ∈ S, T a ω) j) 2 μ := by
  simp_rw [Finset.sum_apply]
  exact memLp_finsetSum S fun a ha ↦ hL2 a ha j

private lemma vecMean_finset_sum {α Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Finset α} {T : α → Ω → ι → ℝ}
    (hL2 : ∀ a ∈ S, ∀ j, MemLp (fun ω ↦ T a ω j) 2 μ)
    (hmean : ∀ a ∈ S, vecMean μ (T a) = 0) : vecMean μ (fun ω ↦ ∑ a ∈ S, T a ω) = 0 := by
  ext j
  simp only [vecMean_apply, Finset.sum_apply, Pi.zero_apply]
  rw [integral_finsetSum S fun a ha ↦ (hL2 a ha j).integrable one_le_two]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  simpa [vecMean_apply] using congr_fun (hmean a ha) j

private lemma isVecUncorrelated_finset_sum_left {α Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Finset α} {T : α → Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hT : ∀ a ∈ S, ∀ i, MemLp (fun ω ↦ T a ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hunc : ∀ a ∈ S, IsVecUncorrelated μ (T a) Y) :
    IsVecUncorrelated μ (fun ω ↦ ∑ a ∈ S, T a ω) Y := by
  classical
  intro i j
  change cov[fun ω ↦ (∑ a ∈ S, T a ω) i, fun ω ↦ Y ω j; μ] = 0
  have hsum : (fun ω ↦ (∑ a ∈ S, T a ω) i) = fun ω ↦ ∑ a : S, T a.1 ω i := by
    ext ω; rw [Finset.sum_apply, ← Finset.sum_coe_sort S]
  rw [hsum, covariance_fun_sum_left (fun a : S ↦ hT a.1 a.2 i) (hY j)]
  exact Finset.sum_eq_zero fun a _ ↦ hunc a.1 a.2 i j

private lemma isVecUncorrelated_finset_sum_right {α Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Finset α} {X : Ω → ι → ℝ} {T : α → Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hT : ∀ a ∈ S, ∀ j, MemLp (fun ω ↦ T a ω j) 2 μ)
    (hunc : ∀ a ∈ S, IsVecUncorrelated μ X (T a)) :
    IsVecUncorrelated μ X (fun ω ↦ ∑ a ∈ S, T a ω) :=
  (isVecUncorrelated_finset_sum_left hT hX fun a ha ↦ (hunc a ha).symm).symm

private lemma vecCov_finset_sum {α Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Finset α} {T : α → Ω → ι → ℝ}
    (hT : ∀ a ∈ S, ∀ j, MemLp (fun ω ↦ T a ω j) 2 μ)
    (hunc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsVecUncorrelated μ (T a) (T b)) :
    vecCov μ (fun ω ↦ ∑ a ∈ S, T a ω) = ∑ a ∈ S, vecCov μ (T a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hT_a : ∀ j, MemLp (fun ω ↦ T a ω j) 2 μ := hT a (Finset.mem_insert_self a S)
    have hT_S : ∀ b ∈ S, ∀ j, MemLp (fun ω ↦ T b ω j) 2 μ :=
      fun b hb ↦ hT b (Finset.mem_insert_of_mem hb)
    have hunc_S : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → IsVecUncorrelated μ (T b) (T c) :=
      fun b hb c hc hbc ↦ hunc b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
    have hunc_aS : IsVecUncorrelated μ (T a) (fun ω ↦ ∑ b ∈ S, T b ω) :=
      isVecUncorrelated_finset_sum_right hT_a hT_S fun b hb ↦
        hunc a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hsum : (fun ω ↦ ∑ b ∈ insert a S, T b ω) =
        fun ω ↦ T a ω + ∑ b ∈ S, T b ω := by
      ext ω j; simp [Finset.sum_insert ha]
    rw [hsum, vecCov_add_of_isVecUncorrelated hT_a (memLp_finset_sum hT_S) hunc_aS,
      ih hT_S hunc_S, Finset.sum_insert ha]

private lemma vecCov_sub_of_unc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ι → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hXY : IsVecUncorrelated μ X Y) :
    vecCov μ (fun ω ↦ X ω - Y ω) = vecCov μ X + vecCov μ Y := by
  have heq : (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (fun ω' ↦ -Y ω') ω := by
    ext ω j; simp [sub_eq_add_neg]
  rw [heq]
  refine (vecCov_add_of_isVecUncorrelated (Y := fun ω ↦ -Y ω) hX (fun j ↦ (hY j).neg)
    (isVecUncorrelated_neg_right hXY)).trans ?_
  congr 1; ext a b; simp [vecCov_apply]

private lemma mulVec_indep_unc {Ω d₁ d₂ k₁ k₂ : Type*} [MeasurableSpace Ω] [Fintype d₁]
    [Fintype d₂] {μ : Measure Ω} [IsFiniteMeasure μ] (M₁ : Matrix k₁ d₁ ℝ) (M₂ : Matrix k₂ d₂ ℝ)
    {X₁ : Ω → d₁ → ℝ} {X₂ : Ω → d₂ → ℝ} (h₁ : ∀ j, MemLp (fun ω ↦ X₁ ω j) 2 μ)
    (h₂ : ∀ j, MemLp (fun ω ↦ X₂ ω j) 2 μ) (hind : X₁ ⟂ᵢ[μ] X₂) :
    IsVecUncorrelated μ (fun ω ↦ M₁ *ᵥ X₁ ω) (fun ω ↦ M₂ *ᵥ X₂ ω) :=
  isVecUncorrelated_mulVec_right (fun j ↦ memLp_mulVec M₁ h₁ j) h₂
    (isVecUncorrelated_mulVec_left h₁ h₂ (hind.isVecUncorrelated h₁ h₂) M₁) M₂

private lemma range_sum_mulVec_moments {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (K : ℕ) (M : ℕ → Matrix (Fin d₁) (Fin d₂) ℝ)
    (Z : ℕ → Ω → Fin d₂ → ℝ) (idx : ℕ → ℕ) (Q : Matrix (Fin d₂) (Fin d₂) ℝ)
    (hL2 : ∀ r < K, ∀ j, MemLp (fun ω ↦ Z (idx r) ω j) 2 μ)
    (hmean : ∀ r < K, vecMean μ (Z (idx r)) = 0)
    (hcov : ∀ r < K, vecCov μ (Z (idx r)) = Q)
    (hind : ∀ r₁ < K, ∀ r₂ < K, r₁ ≠ r₂ → Z (idx r₁) ⟂ᵢ[μ] Z (idx r₂)) :
    (∀ j, MemLp (fun ω ↦ (∑ r ∈ Finset.range K, M r *ᵥ Z (idx r) ω) j) 2 μ) ∧
      vecMean μ (fun ω ↦ ∑ r ∈ Finset.range K, M r *ᵥ Z (idx r) ω) = 0 ∧
      vecCov μ (fun ω ↦ ∑ r ∈ Finset.range K, M r *ᵥ Z (idx r) ω) =
        ∑ r ∈ Finset.range K, M r * Q * (M r)ᵀ := by
  let T : ℕ → Ω → Fin d₁ → ℝ := fun r ω ↦ M r *ᵥ Z (idx r) ω
  have hT_L2 : ∀ r ∈ Finset.range K, ∀ j, MemLp (fun ω ↦ T r ω j) 2 μ := fun r hr j ↦
    memLp_mulVec (M r) (hL2 r (Finset.mem_range.mp hr)) j
  have hT_mean : ∀ r ∈ Finset.range K, vecMean μ (T r) = 0 := fun r hr ↦ by
    have hr' := Finset.mem_range.mp hr
    rw [show T r = fun ω ↦ M r *ᵥ Z (idx r) ω from rfl,
      vecMean_mulVec (M r) fun j ↦ (hL2 r hr' j).integrable one_le_two, hmean r hr', mulVec_zero]
  have hT_unc : ∀ r₁ ∈ Finset.range K, ∀ r₂ ∈ Finset.range K, r₁ ≠ r₂ →
      IsVecUncorrelated μ (T r₁) (T r₂) := fun r₁ hr₁ r₂ hr₂ hne ↦ by
    have hr₁' := Finset.mem_range.mp hr₁
    have hr₂' := Finset.mem_range.mp hr₂
    exact mulVec_indep_unc (M r₁) (M r₂) (hL2 r₁ hr₁') (hL2 r₂ hr₂')
      (hind r₁ hr₁' r₂ hr₂' hne)
  refine ⟨memLp_finset_sum hT_L2, vecMean_finset_sum hT_L2 hT_mean, ?_⟩
  rw [vecCov_finset_sum hT_L2 hT_unc]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr' := Finset.mem_range.mp hr
  rw [show T r = fun ω ↦ M r *ᵥ Z (idx r) ω from rfl, vecCov_mulVec (M r) (hL2 r hr'), hcov r hr']

private lemma sigma_sum_mulVec_moments {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Finset ℕ) (B : ℕ → Finset ℕ)
    (M : ℕ → ℕ → Matrix (Fin d₁) (Fin d₂) ℝ) (Z : ℕ → Ω → Fin d₂ → ℝ) (idx : ℕ → ℕ → ℕ)
    (Q : Matrix (Fin d₂) (Fin d₂) ℝ)
    (hL2 : ∀ n ∈ A, ∀ r ∈ B n, ∀ j, MemLp (fun ω ↦ Z (idx n r) ω j) 2 μ)
    (hmean : ∀ n ∈ A, ∀ r ∈ B n, vecMean μ (Z (idx n r)) = 0)
    (hcov : ∀ n ∈ A, ∀ r ∈ B n, vecCov μ (Z (idx n r)) = Q)
    (hind : ∀ n₁ ∈ A, ∀ r₁ ∈ B n₁, ∀ n₂ ∈ A, ∀ r₂ ∈ B n₂, (n₁, r₁) ≠ (n₂, r₂) →
      Z (idx n₁ r₁) ⟂ᵢ[μ] Z (idx n₂ r₂)) :
    (∀ j, MemLp (fun ω ↦ (∑ n ∈ A, ∑ r ∈ B n, M n r *ᵥ Z (idx n r) ω) j) 2 μ) ∧
      vecMean μ (fun ω ↦ ∑ n ∈ A, ∑ r ∈ B n, M n r *ᵥ Z (idx n r) ω) = 0 ∧
      vecCov μ (fun ω ↦ ∑ n ∈ A, ∑ r ∈ B n, M n r *ᵥ Z (idx n r) ω) =
        ∑ n ∈ A, ∑ r ∈ B n, M n r * Q * (M n r)ᵀ := by
  let S : Finset ((n : ℕ) × ℕ) := A.sigma B
  let T : ((n : ℕ) × ℕ) → Ω → Fin d₁ → ℝ := fun p ω ↦ M p.1 p.2 *ᵥ Z (idx p.1 p.2) ω
  have heq : (fun ω ↦ ∑ n ∈ A, ∑ r ∈ B n, M n r *ᵥ Z (idx n r) ω) =
      fun ω ↦ ∑ p ∈ S, T p ω := by
    ext ω j; simp [S, T, Finset.sum_sigma']
  have hT_L2 : ∀ p ∈ S, ∀ j, MemLp (fun ω ↦ T p ω j) 2 μ := fun p hp j ↦ by
    obtain ⟨hn, hr⟩ := Finset.mem_sigma.mp hp
    exact memLp_mulVec (M p.1 p.2) (hL2 p.1 hn p.2 hr) j
  have hT_mean : ∀ p ∈ S, vecMean μ (T p) = 0 := fun p hp ↦ by
    obtain ⟨hn, hr⟩ := Finset.mem_sigma.mp hp
    rw [show T p = fun ω ↦ M p.1 p.2 *ᵥ Z (idx p.1 p.2) ω from rfl,
      vecMean_mulVec (M p.1 p.2) fun j ↦ (hL2 p.1 hn p.2 hr j).integrable one_le_two,
      hmean p.1 hn p.2 hr, mulVec_zero]
  have hT_unc : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → IsVecUncorrelated μ (T p₁) (T p₂) :=
    fun p₁ hp₁ p₂ hp₂ hne ↦ by
      obtain ⟨hn₁, hr₁⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨hn₂, hr₂⟩ := Finset.mem_sigma.mp hp₂
      have hp : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := fun h ↦ by
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq] at h
        exact hne (Sigma.ext h.1 (heq_of_eq h.2))
      exact mulVec_indep_unc (M p₁.1 p₁.2) (M p₂.1 p₂.2) (hL2 p₁.1 hn₁ p₁.2 hr₁)
        (hL2 p₂.1 hn₂ p₂.2 hr₂) (hind p₁.1 hn₁ p₁.2 hr₁ p₂.1 hn₂ p₂.2 hr₂ hp)
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · simp_rw [congr_fun heq]
    exact memLp_finset_sum hT_L2 j
  · rw [heq]; exact vecMean_finset_sum hT_L2 hT_mean
  · rw [heq, vecCov_finset_sum hT_L2 hT_unc, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [show T ⟨n, r⟩ = fun ω ↦ M n r *ᵥ Z (idx n r) ω from rfl,
      vecCov_mulVec (M n r) (hL2 n hn r hr), hcov n hn r hr]

private lemma trace_quadratic_expectation {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : Matrix m n ℝ) (S : Matrix m m ℝ) {X : Ω → n → ℝ}
    (hL2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ) (hmean : vecMean μ X = 0)
    {V : Matrix n n ℝ} (hcov : vecCov μ X = V) :
    Integrable (fun ω ↦ (G *ᵥ X ω) ⬝ᵥ (S *ᵥ (G *ᵥ X ω))) μ ∧
    ∫ ω, (G *ᵥ X ω) ⬝ᵥ (S *ᵥ (G *ᵥ X ω)) ∂μ = (Gᵀ * S * G * V).trace := by
  let Y : Ω → m → ℝ := fun ω ↦ G *ᵥ X ω
  have hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ := fun j ↦ memLp_mulVec G hL2 j
  have hY_mean : vecMean μ Y = 0 := by
    rw [show Y = fun ω ↦ G *ᵥ X ω from rfl,
      vecMean_mulVec G fun j ↦ (hL2 j).integrable one_le_two, hmean, mulVec_zero]
  have hY_cov : vecCov μ Y = G * V * Gᵀ := by
    rw [show Y = fun ω ↦ G *ᵥ X ω from rfl, vecCov_mulVec G hL2, hcov]
  have hint : Integrable (fun ω ↦ Y ω ⬝ᵥ (S *ᵥ Y ω)) μ := by
    have hpt : (fun ω ↦ Y ω ⬝ᵥ (S *ᵥ Y ω)) =
        fun ω ↦ ∑ a, ∑ b, S a b * (Y ω b * Y ω a) := by
      ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      ((hY b).integrable_mul (hY a)).const_mul (S a b)
  refine ⟨hint, ?_⟩
  have htr := integral_sub_vecMean_dotProduct_mulVec S hY
  rw [hY_mean, hY_cov] at htr
  simp only [sub_zero] at htr
  rw [htr, show S * (G * V * Gᵀ) = (S * G * V) * Gᵀ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, show Gᵀ * (S * G * V) = Gᵀ * S * G * V by simp only [Matrix.mul_assoc]]

end SecondMomentSums

/-! ### Propositions 1 and 2 (`paperV`, `stateCost`, `repairedVHat`, `repairedCtrlCost`) -/

section PropositionsOneAndTwo

private lemma block_w_idx_bounds {v : ℕ} {β γ : ℕ → Bool} {k : ℕ} {t : Fin (v + 2) → ℕ}
    {s : Fin (v + 1) → ℕ} {st : AoiState v} (h : ValidCovHistory v β γ k t s st)
    {n r : ℕ} (hn1 : 1 ≤ n) (hnv : n < v) (hr : r < deltaIdx st n (n + 1)) :
    tsAt s v ≤ tsAt s n - 1 - r ∧ tsAt s n - 1 - r < tsAt s 1 := by
  rw [h.deltaIdx_eq_sub (by omega) (by omega)] at hr
  have hs_n1 : tsAt s (n + 1) ≤ tsAt s n - 1 - r := by omega
  have hs_vn1 : tsAt s v ≤ tsAt s (n + 1) := by
    rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
    exact h.toTimestamps.s_anti (by omega) (by omega)
  have hs_n1' : tsAt s n ≤ tsAt s 1 := by
    rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
    exact h.toTimestamps.s_anti hn1 (by omega)
  omega

private lemma block_w_idx_inj {v : ℕ} {β γ : ℕ → Bool} {k : ℕ} {t : Fin (v + 2) → ℕ}
    {s : Fin (v + 1) → ℕ} {st : AoiState v} (h : ValidCovHistory v β γ k t s st)
    {n₁ r₁ n₂ r₂ : ℕ} (h1 : n₁ ∈ Finset.Ico 1 v) (hr1 : r₁ < deltaIdx st n₁ (n₁ + 1))
    (h2 : n₂ ∈ Finset.Ico 1 v) (hr2 : r₂ < deltaIdx st n₂ (n₂ + 1))
    (hne : (n₁, r₁) ≠ (n₂, r₂)) :
    tsAt s n₁ - 1 - r₁ ≠ tsAt s n₂ - 1 - r₂ := by
  have hn1 := Finset.mem_Ico.mp h1
  have hn2 := Finset.mem_Ico.mp h2
  rw [h.deltaIdx_eq_sub (by omega) (by omega)] at hr1
  rw [h.deltaIdx_eq_sub (by omega) (by omega)] at hr2
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hs : tsAt s n₂ ≤ tsAt s (n₁ + 1) := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
      exact h.toTimestamps.s_anti (by omega) (by omega)
    omega
  · have hrr : r₁ ≠ r₂ := fun hh ↦ hne (congrArg (n₁, ·) hh)
    omega
  · have hs : tsAt s n₁ ≤ tsAt s (n₂ + 1) := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
      exact h.toTimestamps.s_anti (by omega) (by omega)
    omega

private lemma block_v_idx_bounds {v : ℕ} {β γ : ℕ → Bool} {k : ℕ} {t : Fin (v + 2) → ℕ}
    {s : Fin (v + 1) → ℕ} {st : AoiState v} (h : ValidCovHistory v β γ k t s st)
    {n r : ℕ} (hn1 : 1 ≤ n) (hnv : n < v) (hr : r < deltaIdx st n (n + 1)) :
    tsAt s v < tsAt s n - r ∧ 1 ≤ tsAt s n - r ∧ tsAt s n - r ≤ tsAt s 1 := by
  rw [h.deltaIdx_eq_sub (by omega) (by omega)] at hr
  have hs_n1 : tsAt s (n + 1) < tsAt s n - r := by omega
  have hs_vn1 : tsAt s v ≤ tsAt s (n + 1) := by
    rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
    exact h.toTimestamps.s_anti (by omega) (by omega)
  have hs_n1' : tsAt s n ≤ tsAt s 1 := by
    rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
    exact h.toTimestamps.s_anti hn1 (by omega)
  omega

private lemma block_v_idx_inj {v : ℕ} {β γ : ℕ → Bool} {k : ℕ} {t : Fin (v + 2) → ℕ}
    {s : Fin (v + 1) → ℕ} {st : AoiState v} (h : ValidCovHistory v β γ k t s st)
    {n₁ r₁ n₂ r₂ : ℕ} (h1 : n₁ ∈ Finset.Ico 1 v) (hr1 : r₁ < deltaIdx st n₁ (n₁ + 1))
    (h2 : n₂ ∈ Finset.Ico 1 v) (hr2 : r₂ < deltaIdx st n₂ (n₂ + 1))
    (hne : (n₁, r₁) ≠ (n₂, r₂)) :
    tsAt s n₁ - r₁ ≠ tsAt s n₂ - r₂ := by
  have hn1 := Finset.mem_Ico.mp h1
  have hn2 := Finset.mem_Ico.mp h2
  rw [h.deltaIdx_eq_sub (by omega) (by omega)] at hr1
  rw [h.deltaIdx_eq_sub (by omega) (by omega)] at hr2
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hs : tsAt s n₂ ≤ tsAt s (n₁ + 1) := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
      exact h.toTimestamps.s_anti (by omega) (by omega)
    omega
  · have hrr : r₁ ≠ r₂ := fun hh ↦ hne (congrArg (n₁, ·) hh)
    omega
  · have hs : tsAt s n₁ ≤ tsAt s (n₂ + 1) := by
      rw [tsAt_of_lt s (by omega), tsAt_of_lt s (by omega)]
      exact h.toTimestamps.s_anti (by omega) (by omega)
    omega

private lemma eta0_tau1_eq_sub {v : ℕ} {β γ : ℕ → Bool} {k : ℕ} {t : Fin (v + 2) → ℕ}
    {s : Fin (v + 1) → ℕ} {st : AoiState v} (h : ValidCovHistory v β γ k t s st) (hv : 0 < v) :
    st.etaAt 0 + st.tauAt 1 = k - tsAt s 1 := by
  have hts := h.toTimestamps
  have h10 : t ⟨1, by omega⟩ < k := by
    have := hts.ht_strict ⟨0, by omega⟩
    rwa [show (⟨0, by omega⟩ : Fin (v + 1)).castSucc = 0 from rfl,
      hts.ht0, show (⟨0, by omega⟩ : Fin (v + 1)).succ = ⟨1, by omega⟩ from rfl] at this
  have hs1 : s ⟨1, by omega⟩ < t ⟨1, by omega⟩ := hts.hs_lt ⟨1, by omega⟩
  have he0 : st.etaAt 0 = k - t ⟨1, by omega⟩ := by
    rw [st.etaAt_of_lt (by omega)]
    have := hts.heta ⟨0, by omega⟩
    rwa [show (⟨0, by omega⟩ : Fin (v + 1)).castSucc = 0 from rfl, hts.ht0,
      show (⟨0, by omega⟩ : Fin (v + 1)).succ = ⟨1, by omega⟩ from rfl] at this
  have ht1 : st.tauAt 1 = t ⟨1, by omega⟩ - s ⟨1, by omega⟩ := by
    rw [st.tauAt_of_lt (by omega)]; exact hts.htau ⟨1, by omega⟩
  rw [he0, ht1, tsAt_of_lt s (by omega)]
  omega

/-- **Proposition 1 (covariance matrix identity, Section IV-B, Eq. (21))**:
under a valid covariance history `h : ValidCovHistory P.v β γ k t s st` on any `WncsRealization`,
the plant state second-moment matrix $\mathbb{E}[\mathbf{x}_{i,k}\mathbf{x}_{i,k}^\top]$ equals
`paperV (net.plants i) st`. -/
theorem expectedOuterProduct_plantState_eq_paperV {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N)
    (xhat₀ : Fin (net.plants i).n → ℝ)
    (buf₀ : Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (β γ : ℕ → Bool) (x xhat : Ω → ℕ → Fin (net.plants i).n → ℝ)
    (u : Ω → ℕ → Fin (net.plants i).m → ℝ)
    (hx : ∀ ω m, x ω m = plantState (net.plants i) (R.x0 i ω) (u ω) (fun q ↦ R.w i q ω) m)
    (hxhat : ∀ ω m, xhat ω m = remoteEstimate (net.plants i) (R.x0 i ω)
      (R.x0 i ω - R.es0 i ω) xhat₀ (u ω) (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β m)
    (hu : ∀ ω m, u ω m = appliedControl (net.plants i) buf₀ (xhat ω) γ m)
    {k : ℕ} {t : Fin ((net.plants i).v + 2) → ℕ} {s : Fin ((net.plants i).v + 1) → ℕ}
    {st : AoiState (net.plants i).v} (h : ValidCovHistory (net.plants i).v β γ k t s st) :
    (∀ j, MemLp (fun ω ↦ x ω k j) 2 μ) ∧
      vecMean μ (fun ω ↦ x ω k) = 0 ∧
      vecCov μ (fun ω ↦ x ω k) = paperV (net.plants i) st ∧
      expectedOuterProduct μ (fun ω ↦ x ω k) = paperV (net.plants i) st := by
  have := R.hProb
  let Pl := net.plants i
  let esV : Ω → Fin Pl.n → ℝ :=
    pureSensorErr Pl (R.es0 i) (R.w i) (R.v i) (tsAt s Pl.v)
  have hx_eq : (fun ω ↦ x ω k) = fun ω ↦
      matrixD Pl st *ᵥ esV ω +
      (∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkE Pl st n r *ᵥ R.w i (tsAt s n - 1 - r) ω) +
      (∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), Pl.A ^ r *ᵥ R.w i (k - 1 - r) ω) -
      (∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        checkF Pl st n r *ᵥ R.v i (tsAt s n - r) ω) := by
    ext ω j
    rw [hx ω k, plantState_eq_decomp Pl (R.x0 i ω) (R.x0 i ω - R.es0 i ω) xhat₀ buf₀
      (u ω) (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ (xhat ω) (hxhat ω) (hu ω) h,
      sensorError_eq_pureSensorErr R i u (tsAt s Pl.v) ω]
  let T1 : Ω → Fin Pl.n → ℝ := fun ω ↦ matrixD Pl st *ᵥ esV ω
  let T2 : Ω → Fin Pl.n → ℝ := fun ω ↦
    ∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
      checkE Pl st n r *ᵥ R.w i (tsAt s n - 1 - r) ω
  let T3 : Ω → Fin Pl.n → ℝ := fun ω ↦
    ∑ r ∈ Finset.range (st.etaAt 0 + st.tauAt 1), Pl.A ^ r *ᵥ R.w i (k - 1 - r) ω
  let T4 : Ω → Fin Pl.n → ℝ := fun ω ↦
    ∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
      checkF Pl st n r *ᵥ R.v i (tsAt s n - r) ω
  have hEs_L2 : ∀ j, MemLp (fun ω ↦ esV ω j) 2 μ := memLp_pureSensorErr' R i (tsAt s Pl.v)
  have hT1_L2 : ∀ j, MemLp (fun ω ↦ T1 ω j) 2 μ := fun j ↦ memLp_mulVec (matrixD Pl st) hEs_L2 j
  have hT1_mean : vecMean μ T1 = 0 := by
    rw [show T1 = fun ω ↦ matrixD Pl st *ᵥ esV ω from rfl,
      vecMean_mulVec (matrixD Pl st) fun j ↦ (hEs_L2 j).integrable one_le_two,
      vecMean_pureSensorErr' R i (tsAt s Pl.v), mulVec_zero]
  have hT1_cov : vecCov μ T1 = matrixD Pl st * Pl.steadyErrCov * (matrixD Pl st)ᵀ := by
    rw [show T1 = fun ω ↦ matrixD Pl st *ᵥ esV ω from rfl, vecCov_mulVec _ hEs_L2,
      vecCov_pureSensorErr' R i (tsAt s Pl.v)]
  have hT2 := sigma_sum_mulVec_moments (Finset.Ico 1 Pl.v)
    (fun n ↦ Finset.range (deltaIdx st n (n + 1))) (checkE Pl st) (R.w i)
    (fun n r ↦ tsAt s n - 1 - r) Pl.Qw
    (fun _ _ _ _ j ↦ R.memLp_w i _ j) (fun _ _ _ _ ↦ R.vecMean_w i _)
    (fun _ _ _ _ ↦ R.vecCov_w i _)
    fun n₁ hn₁ r₁ hr₁ n₂ hn₂ r₂ hr₂ hne ↦ w_indepFun_w R i
      (block_w_idx_inj h hn₁ (Finset.mem_range.mp hr₁) hn₂ (Finset.mem_range.mp hr₂) hne)
  have hT3 := range_sum_mulVec_moments (st.etaAt 0 + st.tauAt 1) (fun r ↦ Pl.A ^ r) (R.w i)
    (fun r ↦ k - 1 - r) Pl.Qw
    (fun _ _ j ↦ R.memLp_w i _ j) (fun _ _ ↦ R.vecMean_w i _) (fun _ _ ↦ R.vecCov_w i _)
    fun r₁ hr₁ r₂ hr₂ hne ↦ by
      have hlen := eta0_tau1_eq_sub h Pl.hv
      exact w_indepFun_w R i (by omega)
  have hT4 := sigma_sum_mulVec_moments (Finset.Ico 1 Pl.v)
    (fun n ↦ Finset.range (deltaIdx st n (n + 1))) (checkF Pl st) (R.v i)
    (fun n r ↦ tsAt s n - r) Pl.Qv
    (fun _ _ _ _ j ↦ R.memLp_v i _ j) (fun _ _ _ _ ↦ R.vecMean_v i _)
    (fun _ _ _ _ ↦ R.vecCov_v i _)
    fun n₁ hn₁ r₁ hr₁ n₂ hn₂ r₂ hr₂ hne ↦ by
      have hn1 := Finset.mem_Ico.mp hn₁
      have hn2 := Finset.mem_Ico.mp hn₂
      have hb1 := block_v_idx_bounds h hn1.1 hn1.2 (Finset.mem_range.mp hr₁)
      have hb2 := block_v_idx_bounds h hn2.1 hn2.2 (Finset.mem_range.mp hr₂)
      exact v_indepFun_v R i hb1.2.1 hb2.2.1
        (block_v_idx_inj h hn₁ (Finset.mem_range.mp hr₁) hn₂ (Finset.mem_range.mp hr₂) hne)
  have hv_lt : Pl.v < (net.plants i).v + 1 := by dsimp only [Pl]; omega
  have h1_lt : 1 < (net.plants i).v + 1 := by have := Pl.hv; dsimp only [Pl] at this; omega
  have hs_1k : tsAt s Pl.v ≤ tsAt s 1 := by
    rw [tsAt_of_lt s hv_lt, tsAt_of_lt s h1_lt]
    exact h.toTimestamps.s_anti (by dsimp only [Pl]; exact Pl.hv) (by omega)
  have hunc12 : IsVecUncorrelated μ T1 T2 := by
    rw [show T2 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), checkE Pl st p.1 p.2 *ᵥ R.w i
        (tsAt s p.1 - 1 - p.2) ω from by ext ω j; simp [T2, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_right hT1_L2 (fun p hp j ↦ by
        exact memLp_mulVec _ (R.memLp_w i _) j) fun p hp ↦ ?_
    obtain ⟨hn, hr⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_w_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hr)
    exact mulVec_indep_unc _ _ hEs_L2 (R.memLp_w i _) (pureSensorErr_indepFun_w R i hb.1)
  have hunc13 : IsVecUncorrelated μ T1 T3 := by
    refine isVecUncorrelated_finset_sum_right hT1_L2 (fun r _ j ↦
        memLp_mulVec _ (R.memLp_w i _) j) fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    have hlen := eta0_tau1_eq_sub h Pl.hv
    exact mulVec_indep_unc _ _ hEs_L2 (R.memLp_w i _) (pureSensorErr_indepFun_w R i (by omega))
  have hunc23 : IsVecUncorrelated μ T2 T3 := by
    rw [show T2 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), checkE Pl st p.1 p.2 *ᵥ R.w i
        (tsAt s p.1 - 1 - p.2) ω from by ext ω j; simp [T2, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun p _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      hT3.1 fun p hp ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun r _ j ↦ memLp_mulVec _ (R.memLp_w i _) j) fun r hr ↦ ?_
    obtain ⟨hn, hrp⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_w_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hrp)
    have hr' := Finset.mem_range.mp hr
    have hlen := eta0_tau1_eq_sub h Pl.hv
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_w i _) (w_indepFun_w R i (by omega))
  have hunc14 : IsVecUncorrelated μ T1 T4 := by
    rw [show T4 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), checkF Pl st p.1 p.2 *ᵥ R.v i
        (tsAt s p.1 - p.2) ω from by ext ω j; simp [T4, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_right hT1_L2 (fun p _ j ↦
        memLp_mulVec _ (R.memLp_v i _) j) fun p hp ↦ ?_
    obtain ⟨hn, hr⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_v_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hr)
    exact mulVec_indep_unc _ _ hEs_L2 (R.memLp_v i _) (pureSensorErr_indepFun_v R i hb.1)
  have hunc24 : IsVecUncorrelated μ T2 T4 := by
    rw [show T2 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), checkE Pl st p.1 p.2 *ᵥ R.w i
        (tsAt s p.1 - 1 - p.2) ω from by ext ω j; simp [T2, Finset.sum_sigma']]
    rw [show T4 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), checkF Pl st p.1 p.2 *ᵥ R.v i
        (tsAt s p.1 - p.2) ω from by ext ω j; simp [T4, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun p _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (memLp_finset_sum fun p _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun p₁ _ ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun p₂ _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun p₂ hp₂ ↦ ?_
    obtain ⟨hn₂, hr₂⟩ := Finset.mem_sigma.mp hp₂
    have hnp₂ := Finset.mem_Ico.mp hn₂
    have hb₂ := block_v_idx_bounds h hnp₂.1 hnp₂.2 (Finset.mem_range.mp hr₂)
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_v i _) (w_indepFun_v R i _ hb₂.2.1)
  have hunc34 : IsVecUncorrelated μ T3 T4 := by
    rw [show T4 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), checkF Pl st p.1 p.2 *ᵥ R.v i
        (tsAt s p.1 - p.2) ω from by ext ω j; simp [T4, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun r _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (memLp_finset_sum fun p _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun r _ ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun p _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun p hp ↦ ?_
    obtain ⟨hn, hrp⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_v_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hrp)
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_v i _) (w_indepFun_v R i _ hb.2.1)
  have h12_L2 : ∀ j, MemLp (fun ω ↦ (T1 ω + T2 ω) j) 2 μ := fun j ↦ (hT1_L2 j).add (hT2.1 j)
  have h123_L2 : ∀ j, MemLp (fun ω ↦ (T1 ω + T2 ω + T3 ω) j) 2 μ :=
    fun j ↦ (h12_L2 j).add (hT3.1 j)
  have hx_L2 : ∀ j, MemLp (fun ω ↦ x ω k j) 2 μ := fun j ↦ by
    have hx_pt := fun ω ↦ congr_fun hx_eq ω
    simp_rw [hx_pt]; exact (h123_L2 j).sub (hT4.1 j)
  have hx_mean : vecMean μ (fun ω ↦ x ω k) = 0 := by
    rw [hx_eq, vecMean_sub (fun j ↦ (h123_L2 j).integrable one_le_two)
        (fun j ↦ (hT4.1 j).integrable one_le_two),
      vecMean_add (fun j ↦ (h12_L2 j).integrable one_le_two)
        (fun j ↦ (hT3.1 j).integrable one_le_two),
      vecMean_add (fun j ↦ (hT1_L2 j).integrable one_le_two)
        (fun j ↦ (hT2.1 j).integrable one_le_two),
      hT1_mean, hT2.2.1, hT3.2.1, hT4.2.1]
    simp
  have hx_cov : vecCov μ (fun ω ↦ x ω k) = paperV Pl st := by
    have h123_4 : IsVecUncorrelated μ (fun ω ↦ T1 ω + T2 ω + T3 ω) T4 :=
      isVecUncorrelated_add_left h12_L2 hT3.1 hT4.1
        (isVecUncorrelated_add_left hT1_L2 hT2.1 hT4.1 hunc14 hunc24) hunc34
    have h12_3 : IsVecUncorrelated μ (fun ω ↦ T1 ω + T2 ω) T3 :=
      isVecUncorrelated_add_left hT1_L2 hT2.1 hT3.1 hunc13 hunc23
    rw [hx_eq, vecCov_sub_of_unc h123_L2 hT4.1 h123_4,
      vecCov_add_of_isVecUncorrelated h12_L2 hT3.1 h12_3,
      vecCov_add_of_isVecUncorrelated hT1_L2 hT2.1 hunc12,
      hT1_cov, hT2.2.2, hT3.2.2, hT4.2.2, paperV_def]
  exact ⟨hx_L2, hx_mean, hx_cov,
    (expectedOuterProduct_eq_vecCov_of_vecMean_zero hx_L2 hx_mean).trans hx_cov⟩

/-- **Proposition 1 (quadratic cost identity, Section IV-B, Eq. (20))**:
under a valid covariance history `h : ValidCovHistory P.v β γ k t s st` on any `WncsRealization`,
$\mathbb{E}[\mathbf{x}_{i,k}^\top \mathbf{S}^x \mathbf{x}_{i,k}] = J^x(\mathbf{s}_k)$. -/
theorem proposition_one_repaired {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N)
    (Sx : Matrix (Fin (net.plants i).n) (Fin (net.plants i).n) ℝ)
    (xhat₀ : Fin (net.plants i).n → ℝ)
    (buf₀ : Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (β γ : ℕ → Bool) (x xhat : Ω → ℕ → Fin (net.plants i).n → ℝ)
    (u : Ω → ℕ → Fin (net.plants i).m → ℝ)
    (hx : ∀ ω m, x ω m = plantState (net.plants i) (R.x0 i ω) (u ω) (fun q ↦ R.w i q ω) m)
    (hxhat : ∀ ω m, xhat ω m = remoteEstimate (net.plants i) (R.x0 i ω)
      (R.x0 i ω - R.es0 i ω) xhat₀ (u ω) (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β m)
    (hu : ∀ ω m, u ω m = appliedControl (net.plants i) buf₀ (xhat ω) γ m)
    {k : ℕ} {t : Fin ((net.plants i).v + 2) → ℕ} {s : Fin ((net.plants i).v + 1) → ℕ}
    {st : AoiState (net.plants i).v} (h : ValidCovHistory (net.plants i).v β γ k t s st) :
    Integrable (fun ω ↦ x ω k ⬝ᵥ (Sx *ᵥ x ω k)) μ ∧
      ∫ ω, x ω k ⬝ᵥ (Sx *ᵥ x ω k) ∂μ = stateCost (net.plants i) Sx st := by
  have := R.hProb
  obtain ⟨hL2, hmean, hcov, _⟩ :=
    expectedOuterProduct_plantState_eq_paperV R i xhat₀ buf₀ β γ x xhat u hx hxhat hu h
  have htr := trace_quadratic_expectation (1 : Matrix (Fin (net.plants i).n) _ ℝ) Sx hL2 hmean hcov
  simpa only [one_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, stateCost_apply]
    using htr

/-- **Proposition 2 (repaired remote-estimate covariance, Section IV-B, Eq. (23))**:
under `h : ValidCovHistory P.v β γ k t s st`, the remote estimate second moment
$\mathbb{E}[\hat{\mathbf{x}}_{i,k}\hat{\mathbf{x}}_{i,k}^\top]$ equals `repairedVHat P st`. -/
theorem expectedOuterProduct_remoteEst_eq_repairedVHat {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N)
    (xhat₀ : Fin (net.plants i).n → ℝ)
    (buf₀ : Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (β γ : ℕ → Bool) (xhat : Ω → ℕ → Fin (net.plants i).n → ℝ)
    (u : Ω → ℕ → Fin (net.plants i).m → ℝ)
    (hxhat : ∀ ω m, xhat ω m = remoteEstimate (net.plants i) (R.x0 i ω)
      (R.x0 i ω - R.es0 i ω) xhat₀ (u ω) (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β m)
    (hu : ∀ ω m, u ω m = appliedControl (net.plants i) buf₀ (xhat ω) γ m)
    {k : ℕ} {t : Fin ((net.plants i).v + 2) → ℕ} {s : Fin ((net.plants i).v + 1) → ℕ}
    {st : AoiState (net.plants i).v} (h : ValidCovHistory (net.plants i).v β γ k t s st) :
    (∀ j, MemLp (fun ω ↦ xhat ω k j) 2 μ) ∧
      vecMean μ (fun ω ↦ xhat ω k) = 0 ∧
      vecCov μ (fun ω ↦ xhat ω k) = repairedVHat (net.plants i) st ∧
      expectedOuterProduct μ (fun ω ↦ xhat ω k) = repairedVHat (net.plants i) st := by
  have := R.hProb
  let Pl := net.plants i
  let esV : Ω → Fin Pl.n → ℝ :=
    pureSensorErr Pl (R.es0 i) (R.w i) (R.v i) (tsAt s Pl.v)
  let cW : ℕ → Matrix (Fin Pl.n) (Fin Pl.n) ℝ := fun r ↦
    Pl.A ^ (st.tauAt 0 + r) - Pl.A ^ st.tauAt 0 * Pl.errProp ^ r * (1 - Pl.steadyGain * Pl.C)
  let cV : ℕ → Matrix (Fin Pl.n) (Fin Pl.p) ℝ := fun r ↦
    Pl.A ^ st.tauAt 0 * Pl.errProp ^ r * Pl.steadyGain
  have hxhat_eq : (fun ω ↦ xhat ω k) = fun ω ↦
      tildeD Pl st *ᵥ esV ω +
      (∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        repairedDotE Pl st n r *ᵥ R.w i (tsAt s n - 1 - r) ω) +
      (∑ r ∈ Finset.range (deltaIdx st 0 1), cW r *ᵥ R.w i (tsAt s 0 - 1 - r) ω) +
      (∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
        repairedDotF Pl st n r *ᵥ R.v i (tsAt s n - r) ω) +
      (∑ r ∈ Finset.range (deltaIdx st 0 1), cV r *ᵥ R.v i (tsAt s 0 - r) ω) := by
    ext ω j
    rw [hxhat ω k, ← hxhat ω k, remoteEstimate_eq_decomp Pl (R.x0 i ω) (R.x0 i ω - R.es0 i ω)
      xhat₀ buf₀ (u ω) (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β γ (xhat ω) (hxhat ω)
      (hu ω) h, sensorError_eq_pureSensorErr R i u (tsAt s Pl.v) ω]
  let T1 : Ω → Fin Pl.n → ℝ := fun ω ↦ tildeD Pl st *ᵥ esV ω
  let T2 : Ω → Fin Pl.n → ℝ := fun ω ↦
    ∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
      repairedDotE Pl st n r *ᵥ R.w i (tsAt s n - 1 - r) ω
  let T3 : Ω → Fin Pl.n → ℝ := fun ω ↦
    ∑ r ∈ Finset.range (deltaIdx st 0 1), cW r *ᵥ R.w i (tsAt s 0 - 1 - r) ω
  let T4 : Ω → Fin Pl.n → ℝ := fun ω ↦
    ∑ n ∈ Finset.Ico 1 Pl.v, ∑ r ∈ Finset.range (deltaIdx st n (n + 1)),
      repairedDotF Pl st n r *ᵥ R.v i (tsAt s n - r) ω
  let T5 : Ω → Fin Pl.n → ℝ := fun ω ↦
    ∑ r ∈ Finset.range (deltaIdx st 0 1), cV r *ᵥ R.v i (tsAt s 0 - r) ω
  have hEs_L2 : ∀ j, MemLp (fun ω ↦ esV ω j) 2 μ := memLp_pureSensorErr' R i (tsAt s Pl.v)
  have hT1_L2 : ∀ j, MemLp (fun ω ↦ T1 ω j) 2 μ := fun j ↦ memLp_mulVec (tildeD Pl st) hEs_L2 j
  have hT1_mean : vecMean μ T1 = 0 := by
    rw [show T1 = fun ω ↦ tildeD Pl st *ᵥ esV ω from rfl,
      vecMean_mulVec (tildeD Pl st) fun j ↦ (hEs_L2 j).integrable one_le_two,
      vecMean_pureSensorErr' R i (tsAt s Pl.v), mulVec_zero]
  have hT1_cov : vecCov μ T1 = tildeD Pl st * Pl.steadyErrCov * (tildeD Pl st)ᵀ := by
    rw [show T1 = fun ω ↦ tildeD Pl st *ᵥ esV ω from rfl, vecCov_mulVec _ hEs_L2,
      vecCov_pureSensorErr' R i (tsAt s Pl.v)]
  have hdel01 : deltaIdx st 0 1 = tsAt s 0 - tsAt s 1 := h.deltaIdx_eq_sub (by omega) Pl.hv
  have hv_lt : Pl.v < (net.plants i).v + 1 := by dsimp only [Pl]; omega
  have h1_lt : 1 < (net.plants i).v + 1 := by have := Pl.hv; dsimp only [Pl] at this; omega
  have hs_v1 : tsAt s Pl.v ≤ tsAt s 1 := by
    rw [tsAt_of_lt s hv_lt, tsAt_of_lt s h1_lt]
    exact h.toTimestamps.s_anti (by dsimp only [Pl]; exact Pl.hv) (by omega)
  have hT2 := sigma_sum_mulVec_moments (Finset.Ico 1 Pl.v)
    (fun n ↦ Finset.range (deltaIdx st n (n + 1))) (repairedDotE Pl st) (R.w i)
    (fun n r ↦ tsAt s n - 1 - r) Pl.Qw
    (fun _ _ _ _ j ↦ R.memLp_w i _ j) (fun _ _ _ _ ↦ R.vecMean_w i _)
    (fun _ _ _ _ ↦ R.vecCov_w i _)
    fun n₁ hn₁ r₁ hr₁ n₂ hn₂ r₂ hr₂ hne ↦ w_indepFun_w R i
      (block_w_idx_inj h hn₁ (Finset.mem_range.mp hr₁) hn₂ (Finset.mem_range.mp hr₂) hne)
  have hT3 := range_sum_mulVec_moments (deltaIdx st 0 1) cW (R.w i) (fun r ↦ tsAt s 0 - 1 - r)
    Pl.Qw (fun _ _ j ↦ R.memLp_w i _ j) (fun _ _ ↦ R.vecMean_w i _) (fun _ _ ↦ R.vecCov_w i _)
    fun r₁ hr₁ r₂ hr₂ hne ↦ w_indepFun_w R i (by rw [hdel01] at hr₁ hr₂; omega)
  have hT4 := sigma_sum_mulVec_moments (Finset.Ico 1 Pl.v)
    (fun n ↦ Finset.range (deltaIdx st n (n + 1))) (repairedDotF Pl st) (R.v i)
    (fun n r ↦ tsAt s n - r) Pl.Qv
    (fun _ _ _ _ j ↦ R.memLp_v i _ j) (fun _ _ _ _ ↦ R.vecMean_v i _)
    (fun _ _ _ _ ↦ R.vecCov_v i _)
    fun n₁ hn₁ r₁ hr₁ n₂ hn₂ r₂ hr₂ hne ↦ by
      have hn1 := Finset.mem_Ico.mp hn₁
      have hn2 := Finset.mem_Ico.mp hn₂
      have hb1 := block_v_idx_bounds h hn1.1 hn1.2 (Finset.mem_range.mp hr₁)
      have hb2 := block_v_idx_bounds h hn2.1 hn2.2 (Finset.mem_range.mp hr₂)
      exact v_indepFun_v R i hb1.2.1 hb2.2.1
        (block_v_idx_inj h hn₁ (Finset.mem_range.mp hr₁) hn₂ (Finset.mem_range.mp hr₂) hne)
  have hT5 := range_sum_mulVec_moments (deltaIdx st 0 1) cV (R.v i) (fun r ↦ tsAt s 0 - r)
    Pl.Qv (fun _ _ j ↦ R.memLp_v i _ j) (fun _ _ ↦ R.vecMean_v i _) (fun _ _ ↦ R.vecCov_v i _)
    fun r₁ hr₁ r₂ hr₂ hne ↦ by
      rw [hdel01] at hr₁ hr₂
      exact v_indepFun_v R i (by omega) (by omega) (by omega)
  have hunc12 : IsVecUncorrelated μ T1 T2 := by
    rw [show T2 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotE Pl st p.1 p.2 *ᵥ R.w i
        (tsAt s p.1 - 1 - p.2) ω from by ext ω j; simp [T2, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_right hT1_L2 (fun p _ j ↦
        memLp_mulVec _ (R.memLp_w i _) j) fun p hp ↦ ?_
    obtain ⟨hn, hr⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_w_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hr)
    exact mulVec_indep_unc _ _ hEs_L2 (R.memLp_w i _) (pureSensorErr_indepFun_w R i hb.1)
  have hunc13 : IsVecUncorrelated μ T1 T3 := by
    refine isVecUncorrelated_finset_sum_right hT1_L2 (fun r _ j ↦
        memLp_mulVec _ (R.memLp_w i _) j) fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [hdel01] at hr'
    exact mulVec_indep_unc _ _ hEs_L2 (R.memLp_w i _) (pureSensorErr_indepFun_w R i (by omega))
  have hunc14 : IsVecUncorrelated μ T1 T4 := by
    rw [show T4 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotF Pl st p.1 p.2 *ᵥ R.v i
        (tsAt s p.1 - p.2) ω from by ext ω j; simp [T4, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_right hT1_L2 (fun p _ j ↦
        memLp_mulVec _ (R.memLp_v i _) j) fun p hp ↦ ?_
    obtain ⟨hn, hr⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_v_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hr)
    exact mulVec_indep_unc _ _ hEs_L2 (R.memLp_v i _) (pureSensorErr_indepFun_v R i hb.1)
  have hunc15 : IsVecUncorrelated μ T1 T5 := by
    refine isVecUncorrelated_finset_sum_right hT1_L2 (fun r _ j ↦
        memLp_mulVec _ (R.memLp_v i _) j) fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [hdel01] at hr'
    exact mulVec_indep_unc _ _ hEs_L2 (R.memLp_v i _) (pureSensorErr_indepFun_v R i (by omega))
  have hunc23 : IsVecUncorrelated μ T2 T3 := by
    rw [show T2 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotE Pl st p.1 p.2 *ᵥ R.w i
        (tsAt s p.1 - 1 - p.2) ω from by ext ω j; simp [T2, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun p _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      hT3.1 fun p hp ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun r _ j ↦ memLp_mulVec _ (R.memLp_w i _) j) fun r hr ↦ ?_
    obtain ⟨hn, hrp⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_w_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hrp)
    have hr' := Finset.mem_range.mp hr
    rw [hdel01] at hr'
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_w i _) (w_indepFun_w R i (by omega))
  have hunc24 : IsVecUncorrelated μ T2 T4 := by
    rw [show T2 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotE Pl st p.1 p.2 *ᵥ R.w i
        (tsAt s p.1 - 1 - p.2) ω from by ext ω j; simp [T2, Finset.sum_sigma']]
    rw [show T4 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotF Pl st p.1 p.2 *ᵥ R.v i
        (tsAt s p.1 - p.2) ω from by ext ω j; simp [T4, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun p _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (memLp_finset_sum fun p _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun p₁ _ ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun p₂ _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun p₂ hp₂ ↦ ?_
    obtain ⟨hn₂, hr₂⟩ := Finset.mem_sigma.mp hp₂
    have hnp₂ := Finset.mem_Ico.mp hn₂
    have hb₂ := block_v_idx_bounds h hnp₂.1 hnp₂.2 (Finset.mem_range.mp hr₂)
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_v i _) (w_indepFun_v R i _ hb₂.2.1)
  have hunc25 : IsVecUncorrelated μ T2 T5 := by
    rw [show T2 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotE Pl st p.1 p.2 *ᵥ R.w i
        (tsAt s p.1 - 1 - p.2) ω from by ext ω j; simp [T2, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun p _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      hT5.1 fun p _ ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun r _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    rw [hdel01] at hr'
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_v i _) (w_indepFun_v R i _ (by omega))
  have hunc34 : IsVecUncorrelated μ T3 T4 := by
    rw [show T4 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotF Pl st p.1 p.2 *ᵥ R.v i
        (tsAt s p.1 - p.2) ω from by ext ω j; simp [T4, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun r _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (memLp_finset_sum fun p _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun r _ ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun p _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun p hp ↦ ?_
    obtain ⟨hn, hrp⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_v_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hrp)
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_v i _) (w_indepFun_v R i _ hb.2.1)
  have hunc35 : IsVecUncorrelated μ T3 T5 := by
    refine isVecUncorrelated_finset_sum_left (fun r _ j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      hT5.1 fun r₁ _ ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_w i _) j)
      (fun r₂ _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun r₂ hr₂ ↦ ?_
    have hr₂' := Finset.mem_range.mp hr₂
    rw [hdel01] at hr₂'
    exact mulVec_indep_unc _ _ (R.memLp_w i _) (R.memLp_v i _) (w_indepFun_v R i _ (by omega))
  have hunc45 : IsVecUncorrelated μ T4 T5 := by
    rw [show T4 = fun ω ↦ ∑ p ∈ (Finset.Ico 1 Pl.v).sigma (fun n ↦
        Finset.range (deltaIdx st n (n + 1))), repairedDotF Pl st p.1 p.2 *ᵥ R.v i
        (tsAt s p.1 - p.2) ω from by ext ω j; simp [T4, Finset.sum_sigma']]
    refine isVecUncorrelated_finset_sum_left (fun p _ j ↦ memLp_mulVec _ (R.memLp_v i _) j)
      hT5.1 fun p hp ↦ ?_
    refine isVecUncorrelated_finset_sum_right (fun j ↦ memLp_mulVec _ (R.memLp_v i _) j)
      (fun r _ j ↦ memLp_mulVec _ (R.memLp_v i _) j) fun r hr ↦ ?_
    obtain ⟨hn, hrp⟩ := Finset.mem_sigma.mp hp
    have hnp := Finset.mem_Ico.mp hn
    have hb := block_v_idx_bounds h hnp.1 hnp.2 (Finset.mem_range.mp hrp)
    have hr' := Finset.mem_range.mp hr
    rw [hdel01] at hr'
    exact mulVec_indep_unc _ _ (R.memLp_v i _) (R.memLp_v i _)
      (v_indepFun_v R i hb.2.1 (by omega) (by omega))
  have h12_L2 : ∀ j, MemLp (fun ω ↦ (T1 ω + T2 ω) j) 2 μ := fun j ↦ (hT1_L2 j).add (hT2.1 j)
  have h123_L2 : ∀ j, MemLp (fun ω ↦ (T1 ω + T2 ω + T3 ω) j) 2 μ :=
    fun j ↦ (h12_L2 j).add (hT3.1 j)
  have h1234_L2 : ∀ j, MemLp (fun ω ↦ (T1 ω + T2 ω + T3 ω + T4 ω) j) 2 μ :=
    fun j ↦ (h123_L2 j).add (hT4.1 j)
  have hx_L2 : ∀ j, MemLp (fun ω ↦ xhat ω k j) 2 μ := fun j ↦ by
    have hxhat_pt := fun ω ↦ congr_fun hxhat_eq ω
    simp_rw [hxhat_pt]; exact (h1234_L2 j).add (hT5.1 j)
  have hx_mean : vecMean μ (fun ω ↦ xhat ω k) = 0 := by
    rw [hxhat_eq, vecMean_add (fun j ↦ (h1234_L2 j).integrable one_le_two)
        (fun j ↦ (hT5.1 j).integrable one_le_two),
      vecMean_add (fun j ↦ (h123_L2 j).integrable one_le_two)
        (fun j ↦ (hT4.1 j).integrable one_le_two),
      vecMean_add (fun j ↦ (h12_L2 j).integrable one_le_two)
        (fun j ↦ (hT3.1 j).integrable one_le_two),
      vecMean_add (fun j ↦ (hT1_L2 j).integrable one_le_two)
        (fun j ↦ (hT2.1 j).integrable one_le_two),
      hT1_mean, hT2.2.1, hT3.2.1, hT4.2.1, hT5.2.1]
    simp
  have hx_cov : vecCov μ (fun ω ↦ xhat ω k) = repairedVHat Pl st := by
    have h1234_5 : IsVecUncorrelated μ (fun ω ↦ T1 ω + T2 ω + T3 ω + T4 ω) T5 :=
      isVecUncorrelated_add_left h123_L2 hT4.1 hT5.1
        (isVecUncorrelated_add_left h12_L2 hT3.1 hT5.1
          (isVecUncorrelated_add_left hT1_L2 hT2.1 hT5.1 hunc15 hunc25) hunc35) hunc45
    have h123_4 : IsVecUncorrelated μ (fun ω ↦ T1 ω + T2 ω + T3 ω) T4 :=
      isVecUncorrelated_add_left h12_L2 hT3.1 hT4.1
        (isVecUncorrelated_add_left hT1_L2 hT2.1 hT4.1 hunc14 hunc24) hunc34
    have h12_3 : IsVecUncorrelated μ (fun ω ↦ T1 ω + T2 ω) T3 :=
      isVecUncorrelated_add_left hT1_L2 hT2.1 hT3.1 hunc13 hunc23
    rw [hxhat_eq, vecCov_add_of_isVecUncorrelated h1234_L2 hT5.1 h1234_5,
      vecCov_add_of_isVecUncorrelated h123_L2 hT4.1 h123_4,
      vecCov_add_of_isVecUncorrelated h12_L2 hT3.1 h12_3,
      vecCov_add_of_isVecUncorrelated hT1_L2 hT2.1 hunc12,
      hT1_cov, hT2.2.2, hT3.2.2, hT4.2.2, hT5.2.2, repairedVHat_def]
  exact ⟨hx_L2, hx_mean, hx_cov,
    (expectedOuterProduct_eq_vecCov_of_vecMean_zero hx_L2 hx_mean).trans hx_cov⟩

/-- **Proposition 2 (repaired per-step control cost, Section IV-B, Eq. (22))**:
under a valid pre-decision history `hPre : ValidPreHistory P.v β γ k t s ext` on any
`WncsRealization`, $\mathbb{E}[\mathbf{u}_{i,k}^\top \mathbf{S}^u \mathbf{u}_{i,k}] =
\mathrm{repairedCtrlCost}\,P\,S^u\,\mathrm{ext}\,(\gamma_k)$. -/
theorem proposition_two_repaired {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : WncsRealization net Ω μ) (i : Fin net.N)
    (Su : Matrix (Fin (net.plants i).m) (Fin (net.plants i).m) ℝ)
    (xhat₀ : Fin (net.plants i).n → ℝ)
    (buf₀ : Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (β γ : ℕ → Bool) (xhat : Ω → ℕ → Fin (net.plants i).n → ℝ)
    (u : Ω → ℕ → Fin (net.plants i).m → ℝ)
    (hxhat : ∀ ω m, xhat ω m = remoteEstimate (net.plants i) (R.x0 i ω)
      (R.x0 i ω - R.es0 i ω) xhat₀ (u ω) (fun q ↦ R.w i q ω) (fun q ↦ R.v i q ω) β m)
    (hu : ∀ ω m, u ω m = appliedControl (net.plants i) buf₀ (xhat ω) γ m)
    {k : ℕ} {t : Fin ((net.plants i).v + 3) → ℕ} {s : Fin ((net.plants i).v + 2) → ℕ}
    {ext : ExtendedAoiState (net.plants i).v}
    (hPre : ValidPreHistory (net.plants i).v β γ k t s ext) :
    Integrable (fun ω ↦ u ω k ⬝ᵥ (Su *ᵥ u ω k)) μ ∧
      ∫ ω, u ω k ⬝ᵥ (Su *ᵥ u ω k) ∂μ = repairedCtrlCost (net.plants i) Su ext (γ k) := by
  have := R.hProb
  let Pl := net.plants i
  obtain ⟨hγ_true, hγ_false, hrec⟩ := hPre.actuatorAoi_at_k 1
  by_cases hγ : γ k = true
  · obtain ⟨hact, hsub⟩ := hγ_true hγ
    let G : Matrix (Fin Pl.m) (Fin Pl.n) ℝ := Pl.Ktilde * Pl.phi ^ 0
    have hu_eq : ∀ ω, u ω k = G *ᵥ xhat ω k := fun ω ↦ by
      rw [hu ω k, appliedControl_eq Pl buf₀ (xhat ω) 1 γ hrec, hsub, hact]
    obtain ⟨hL2, hmean, hcov, _⟩ := expectedOuterProduct_remoteEst_eq_repairedVHat R i xhat₀ buf₀
      β γ xhat u hxhat hu (ValidCovHistory.to_truncate hPre)
    simp_rw [hu_eq]
    have htr := trace_quadratic_expectation G Su hL2 hmean hcov
    simpa only [repairedCtrlCost_apply, hγ, ↓reduceIte, G] using htr
  · have hγf : γ k = false := Bool.eq_false_iff.mpr hγ
    obtain ⟨hact, hsub⟩ := hγ_false hγf
    let G : Matrix (Fin Pl.m) (Fin Pl.n) ℝ := Pl.Ktilde * Pl.phi ^ ext.eta 0
    have hu_eq : ∀ ω, u ω k = G *ᵥ xhat ω (t 1) := fun ω ↦ by
      rw [hu ω k, appliedControl_eq Pl buf₀ (xhat ω) 1 γ hrec, hsub, hact]; rfl
    obtain ⟨hL2, hmean, hcov, _⟩ := expectedOuterProduct_remoteEst_eq_repairedVHat R i xhat₀ buf₀
      β γ xhat u hxhat hu (shiftPreState_eq hPre)
    simp_rw [hu_eq]
    have htr := trace_quadratic_expectation G Su hL2 hmean hcov
    simpa only [repairedCtrlCost_apply, hγf, Bool.false_eq_true, ↓reduceIte, G] using htr

end PropositionsOneAndTwo

/-! ### Explicit `v = 2` Trajectory Refutation of Literal `dotF` (`+ checkF`) -/

section DotFTrajDisproof

private noncomputable def propClosedLoopTuple (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) :
    ℕ → (Fin P.n → ℝ) × (Fin P.n → ℝ) × (Fin P.n → ℝ) × (Fin P.v → Fin P.m → ℝ) :=
  Nat.rec (x₀, xs₀, xhat₀, if γ 0 then predictiveCmd P xhat₀ else shiftBuffer P buf₀)
    fun k c ↦ let uk := c.2.2.2 ⟨0, P.hv⟩; let xk1 := P.A *ᵥ c.1 + P.B *ᵥ uk + w k
      let xP := P.A *ᵥ c.2.1 + P.B *ᵥ uk; let xh := if β k then xP else P.A *ᵥ c.2.2.1 + P.B *ᵥ uk
      (xk1, xP + P.steadyGain *ᵥ (P.C *ᵥ xk1 + v (k + 1) - P.C *ᵥ xP), xh,
        if γ (k + 1) then predictiveCmd P xh else shiftBuffer P c.2.2.2)

private lemma propClosedLoopTuple_zero (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) :
    propClosedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ 0 =
      (x₀, xs₀, xhat₀, if γ 0 then predictiveCmd P xhat₀ else shiftBuffer P buf₀) := rfl

private lemma propClosedLoopTuple_succ (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) (k : ℕ) :
    propClosedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ (k + 1) =
      let c := propClosedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ k
      let uk := c.2.2.2 ⟨0, P.hv⟩
      let xk1 := P.A *ᵥ c.1 + P.B *ᵥ uk + w k
      let xP := P.A *ᵥ c.2.1 + P.B *ᵥ uk
      let xh := if β k then xP else P.A *ᵥ c.2.2.1 + P.B *ᵥ uk
      (xk1, xP + P.steadyGain *ᵥ (P.C *ᵥ xk1 + v (k + 1) - P.C *ᵥ xP), xh,
        if γ (k + 1) then predictiveCmd P xh else shiftBuffer P c.2.2.2) := rfl

private lemma propClosedLoop_eq (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β γ : ℕ → Bool) :
    let tup := propClosedLoopTuple P x₀ xs₀ xhat₀ buf₀ w v β γ; let u k := (tup k).2.2.2 ⟨0, P.hv⟩
    (∀ k, (tup k).1 = plantState P x₀ u w k) ∧
      (∀ k, (tup k).2.1 = sensorEstimate P x₀ xs₀ u w v k) ∧
      (∀ k, (tup k).2.2.1 = remoteEstimate P x₀ xs₀ xhat₀ u w v β k) ∧
      (∀ k, u k = appliedControl P buf₀ (fun m ↦ (tup m).2.2.1) γ k) := by
  intro tup u
  have hm : ∀ k, (tup k).1 = plantState P x₀ u w k ∧ (tup k).2.1 = sensorEstimate P x₀ xs₀ u w v k
      ∧ (tup k).2.2.1 = remoteEstimate P x₀ xs₀ xhat₀ u w v β k ∧
      (tup k).2.2.2 = controlBuffer P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k := by
    intro k; induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [tup]; rw [propClosedLoopTuple_zero, plantState_zero]
      · dsimp only [tup]; rw [propClosedLoopTuple_zero, sensorEstimate_zero]
      · dsimp only [tup]; rw [propClosedLoopTuple_zero, remoteEstimate_zero]
      · dsimp only [tup]; rw [propClosedLoopTuple_zero, controlBuffer_zero, remoteEstimate_zero]
    | succ k ih =>
      dsimp only [tup] at ih
      have ht := propClosedLoopTuple_succ P x₀ xs₀ xhat₀ buf₀ w v β γ k
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [tup]; rw [ht]; dsimp only; rw [plantState_succ, ih.1]
      · dsimp only [tup]; rw [ht]; dsimp only
        rw [sensorEstimate_succ, plantState_succ, ih.2.1, ih.1]
      · dsimp only [tup]; rw [ht]; dsimp only
        rw [remoteEstimate_succ, ih.2.1, ih.2.2.1]
      · dsimp only [tup]; rw [ht]; dsimp only
        have hu_eq : controlBuffer P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k ⟨0, P.hv⟩ =
            u k := (congr_fun ih.2.2.2 ⟨0, P.hv⟩).symm
        rw [controlBuffer_succ, remoteEstimate_succ, ih.2.1, ih.2.2.1, ih.2.2.2, hu_eq]
  exact ⟨fun k ↦ (hm k).1, fun k ↦ (hm k).2.1, fun k ↦ (hm k).2.2.1, fun k ↦ by
    rw [show (fun m ↦ (tup m).2.2.1) = remoteEstimate P x₀ xs₀ xhat₀ u w v β from
      funext fun m ↦ (hm m).2.2.1, appliedControl_apply, ← (hm k).2.2.2]⟩

/-- Genuine 2-step deadbeat controllable/observable plant with exact rational Kalman DARE:
`A = !![1, 1; 0, 0]`, `B = !![0; 1]`, `Ktilde = !![-1, -1]`, `C = 1`,
`Qw = !![5/6, 0; 0, 1]`, `Qv = 1`, giving `priorSteadyCov = !![2, 0; 0, 1]`. -/
noncomputable def ratTwoPlant : LinearPlant where
  n := 2
  m := 1
  p := 2
  hn := two_pos
  hm := one_pos
  hp := two_pos
  A := !![1, 1; 0, 0]
  B := !![0; 1]
  C := 1
  Qw := !![5 / 6, 0; 0, 1]
  Qv := 1
  v := 2
  hv := two_pos
  Ktilde := !![-1, -1]
  hQw := by
    have hd : (!![(5 / 6 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![5 / 6, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hd]
    exact (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num).posSemidef
  hQv := Matrix.PosDef.one
  hDeadbeat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply]
  hObs := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx; simpa using hx 0
  hCtrlW := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro x _
    let u : Fin 2 → ℝ := ![(6 / 5 : ℝ) * x 0, x 1]
    have hmul : (!![(1 : ℝ), 1; 0, 0] ^ 0 * !![(5 / 6 : ℝ), 0; 0, 1]) *ᵥ u = x := by
      ext i; fin_cases i <;> simp [u, Matrix.mulVec, dotProduct]; ring
    rw [← hmul]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 u

private lemma ratTwoPlant_kalman :
    ratTwoPlant.priorSteadyCov = !![2, 0; 0, 1] ∧
      ratTwoPlant.steadyGain = !![2 / 3, 0; 0, 1 / 2] ∧
      ratTwoPlant.steadyErrCov = !![2 / 3, 0; 0, 1 / 2] ∧
      ratTwoPlant.errProp = !![1 / 3, 1 / 3; 0, 0] := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Qw₀ : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 6, 0; 0, 1]
  let Qv₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
  have hS_eq : Matrix.kalmanInnovationCov C₀ S₀ Qv₀ = !![3, 0; 0, 2] := by
    rw [Matrix.kalmanInnovationCov_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, S₀, Qv₀] <;> norm_num
  have hInv : (!![(3 : ℝ), 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 3, 0; 0, 1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hS₀_pd : S₀.PosSemidef := by
    have hd : S₀ = Matrix.diagonal ![2, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₀]
    rw [hd]
    exact (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num).posSemidef
  have hK : Matrix.kalmanGain C₀ S₀ Qv₀ = !![2 / 3, 0; 0, 1 / 2] := by
    rw [Matrix.kalmanGain_def, hS_eq, hInv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, S₀, Matrix.mul_apply]; norm_num
  have hUpd : Matrix.kalmanCovUpdate C₀ S₀ Qv₀ = !![2 / 3, 0; 0, 1 / 2] := by
    rw [Matrix.kalmanCovUpdate_def, hK]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C₀, S₀, Matrix.mul_apply] <;> norm_num
  have hStep : Matrix.kalmanCovStep A₀ C₀ Qw₀ Qv₀ S₀ = S₀ := by
    rw [Matrix.kalmanCovStep_def, hUpd]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, Qw₀, S₀, vecHead, vecTail, Function.swap]; norm_num
  have hCL : A₀ - A₀ * Matrix.kalmanGain C₀ S₀ Qv₀ * C₀ = !![1 / 3, 1 / 2; 0, 0] := by
    rw [hK]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, C₀, Matrix.sub_apply] <;> norm_num
  have hPow : ∀ m : ℕ, (!![(1 / 3 : ℝ), 1 / 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ (m + 1) =
      !![(1 / 3 : ℝ) ^ (m + 1), (1 / 3 : ℝ) ^ m * (1 / 2); 0, 0] := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring
  have hSchur : (A₀ - A₀ * Matrix.kalmanGain C₀ S₀ Qv₀ * C₀).IsSchurStable := by
    rw [hCL, Matrix.isSchurStable_iff]
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simp_rw [hPow]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa using (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num))
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
        (by norm_num)).mul_const (1 / 2 : ℝ))
    · simp
    · simp
  have hDARE : Matrix.IsStabilizingKalmanDARE A₀ C₀ Qw₀ Qv₀ S₀ := ⟨hS₀_pd, hStep, hSchur⟩
  have hPrior : ratTwoPlant.priorSteadyCov = S₀ := Matrix.eq_of_isStabilizingKalmanDARE
    ratTwoPlant.hQw ratTwoPlant.hQv ratTwoPlant.isStabilizingKalmanDARE_priorSteadyCov hDARE
  have hGain : ratTwoPlant.steadyGain = !![2 / 3, 0; 0, 1 / 2] := by
    rw [LinearPlant.steadyGain_def, hPrior]; exact hK
  have hErr : ratTwoPlant.steadyErrCov = !![2 / 3, 0; 0, 1 / 2] := by
    rw [LinearPlant.steadyErrCov_def, hPrior]; exact hUpd
  have hZ_mat : (1 - !![(2 / 3 : ℝ), 0; 0, 1 / 2] * C₀) * A₀ = !![1 / 3, 1 / 3; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, C₀, Matrix.sub_apply, Matrix.mul_apply] <;> norm_num
  have hZ : ratTwoPlant.errProp = !![1 / 3, 1 / 3; 0, 0] := by
    rw [LinearPlant.errProp_def, hGain]; exact hZ_mat
  exact ⟨hPrior, hGain, hErr, hZ⟩

private lemma ratTwoPlant_validCovHistory_k4 (st : AoiState ratTwoPlant.v)
    (hst : st = ⟨![1, 2, 1], ![1, 2, 1]⟩) :
    let β : ℕ → Bool := fun r ↦ decide (r = 0 ∨ r = 1 ∨ r = 3)
    let γ : ℕ → Bool := fun r ↦ decide (r = 0 ∨ r = 1 ∨ r = 3)
    let t : Fin (ratTwoPlant.v + 2) → ℕ := ![4, 3, 1, 0]
    let s : Fin (ratTwoPlant.v + 1) → ℕ := ![3, 1, 0]
    ValidCovHistory ratTwoPlant.v β γ 4 t s st ∧
      st.tauAt 0 = 1 ∧ st.tauAt 1 = 2 ∧ st.etaAt 0 = 1 ∧
      deltaIdx st 0 1 = 2 ∧ deltaIdx st 1 2 = 1 := by
  subst hst
  intro β γ t s
  have hVal : ValidCovHistory ratTwoPlant.v β γ 4 t s ⟨![1, 2, 1], ![1, 2, 1]⟩ := by
    refine ValidCovHistory.ofTimestamps ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide
    · intro j r h1 h2; fin_cases j
      · have hs0 : s 0 = 3 := rfl; have ht0 : t 0 = 4 := rfl
        change s 0 < r at h1; change r < t 0 at h2; omega
      · have hs1 : s 1 = 1 := rfl; have ht1 : t 1 = 3 := rfl
        change s 1 < r at h1; change r < t 1 at h2
        have : r = 2 := by omega
        subst this; decide
      · have hs2 : s 2 = 0 := rfl; have ht2 : t 2 = 1 := rfl
        change s 2 < r at h1; change r < t 2 at h2; omega
    · intro j; fin_cases j <;> decide
    · intro j r h1 h2; fin_cases j
      · have ht0 : t 0 = 4 := rfl; have ht1 : t 1 = 3 := rfl
        change t 1 < r at h1; change r < t 0 at h2; omega
      · have ht1 : t 1 = 3 := rfl; have ht2 : t 2 = 1 := rfl
        change t 2 < r at h1; change r < t 1 at h2
        have : r = 2 := by omega
        subst this; decide
      · have ht2 : t 2 = 1 := rfl; have ht3 : t 3 = 0 := rfl
        change t 3 < r at h1; change r < t 2 at h2; omega
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide
  have hv2 : ratTwoPlant.v = 2 := rfl
  let st0 : AoiState ratTwoPlant.v := ⟨![1, 2, 1], ![1, 2, 1]⟩
  have htau0 : st0.tauAt 0 = 1 := by rw [st0.tauAt_of_lt (by rw [hv2]; omega)]; rfl
  have htau1 : st0.tauAt 1 = 2 := by rw [st0.tauAt_of_lt (by rw [hv2]; omega)]; rfl
  have heta0 : st0.etaAt 0 = 1 := by rw [st0.etaAt_of_lt (by rw [hv2]; omega)]; rfl
  have hdel01 : deltaIdx st0 0 1 = 2 := by
    rw [hVal.deltaIdx_eq_sub (by omega) (by rw [hv2]; omega),
      tsAt_of_lt s (by rw [hv2]; omega), tsAt_of_lt s (by rw [hv2]; omega)]; rfl
  have hdel12 : deltaIdx st0 1 2 = 1 := by
    rw [hVal.deltaIdx_eq_sub (by omega) (by rw [hv2]),
      tsAt_of_lt s (by rw [hv2]; omega), tsAt_of_lt s (by rw [hv2]; omega)]; rfl
  exact ⟨hVal, htau0, htau1, heta0, hdel01, hdel12⟩

private lemma ratTwoPlant_phi_eq :
    ratTwoPlant.phi = !![1, 1; -1, -1] := by
  have hphi_mat : (!![(1 : ℝ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      !![(0 : ℝ); 1] * !![(-1 : ℝ), -1] = !![1, 1; -1, -1] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [LinearPlant.phi_def]; exact hphi_mat

/-- **Trajectory Disproof of Literal Proposition 2 `dotF` (`Manuscript.tex:606`)**
(`+ checkF`): on `ratTwoPlant` (`v = 2`) with a genuine `WncsRealization` and a true closed-loop
trajectory at `k = 4` satisfying `ValidCovHistory`, the literal `dotF` (`+ checkF`) covariance
matrix differs from $\mathbb{E}[\hat{\mathbf{x}}_4 \hat{\mathbf{x}}_4^\top]$ at `(0, 1)`, whereas
`repairedDotF` (`- checkF`) matches it identically. -/
theorem proposition_two_literal_dotF_traj_false :
    ∃ (net : WncsNetwork) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (R : WncsRealization net Ω μ) (_ : net.N = 1) (_ : net.M = 1),
      let i₀ : Fin net.N := ⟨0, net.hN⟩; let P := net.plants i₀
      ∃ (β γ : ℕ → Bool) (k : ℕ) (t : Fin (P.v + 2) → ℕ) (s : Fin (P.v + 1) → ℕ)
        (st : AoiState P.v) (xhat : Ω → ℕ → Fin P.n → ℝ) (u : Ω → ℕ → Fin P.m → ℝ),
        P.v = 2 ∧ HasBoundedInitEnergy R ∧ ValidCovHistory P.v β γ k t s st ∧
        (∀ ω m, xhat ω m = remoteEstimate P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 (u ω)
          (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β m) ∧
        (∀ ω m, u ω m = appliedControl P 0 (xhat ω) γ m) ∧
        expectedOuterProduct μ (fun ω ↦ xhat ω k) = repairedVHat P st ∧
        let literalDotFVHat :=
          let cW i := P.A ^ (st.tauAt 0 + i) -
            P.A ^ st.tauAt 0 * P.errProp ^ i * (1 - P.steadyGain * P.C)
          let cV i := P.A ^ st.tauAt 0 * P.errProp ^ i * P.steadyGain
          tildeD P st * P.steadyErrCov * (tildeD P st)ᵀ + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈
            Finset.range (deltaIdx st n (n + 1)), repairedDotE P st n i * P.Qw *
            (repairedDotE P st n i)ᵀ) + (∑ i ∈ Finset.range (deltaIdx st 0 1),
            cW i * P.Qw * (cW i)ᵀ) + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈
            Finset.range (deltaIdx st n (n + 1)), dotF P st n i * P.Qv * (dotF P st n i)ᵀ) +
            (∑ i ∈ Finset.range (deltaIdx st 0 1), cV i * P.Qv * (cV i)ᵀ)
        literalDotFVHat ≠ expectedOuterProduct μ (fun ω ↦ xhat ω k) := by
  let net : WncsNetwork :=
    { N := 1, M := 1, hN := one_pos, hM := one_pos, hMN := by omega
      plants := fun _ ↦ ratTwoPlant, xiS := fun _ _ ↦ 1 / 2, xiC := fun _ _ ↦ 1 / 2
      hxiS := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
      hxiC := fun _ _ ↦ ⟨by norm_num, by norm_num⟩ }
  obtain ⟨Ω, mΩ, μ, R, hInit⟩ := exists_wncsRealization net
  let i₀ : Fin net.N := ⟨0, net.hN⟩
  let β : ℕ → Bool := fun r ↦ decide (r = 0 ∨ r = 1 ∨ r = 3)
  let γ : ℕ → Bool := fun r ↦ decide (r = 0 ∨ r = 1 ∨ r = 3)
  let t : Fin (ratTwoPlant.v + 2) → ℕ := ![4, 3, 1, 0]
  let s : Fin (ratTwoPlant.v + 1) → ℕ := ![3, 1, 0]
  let st : AoiState ratTwoPlant.v := ⟨![1, 2, 1], ![1, 2, 1]⟩
  obtain ⟨hVal, htau0, htau1, heta0, hdel01, hdel12⟩ := ratTwoPlant_validCovHistory_k4 st rfl
  let xhat : Ω → ℕ → Fin ratTwoPlant.n → ℝ := fun ω m ↦
    (propClosedLoopTuple ratTwoPlant (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β γ m).2.2.1
  let u : Ω → ℕ → Fin ratTwoPlant.m → ℝ := fun ω m ↦
    (propClosedLoopTuple ratTwoPlant (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β γ m).2.2.2 ⟨0, ratTwoPlant.hv⟩
  have hcl := fun ω ↦ propClosedLoop_eq ratTwoPlant (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
    (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β γ
  have hxhat_eq : ∀ ω m, xhat ω m = remoteEstimate ratTwoPlant (R.x0 i₀ ω)
      (R.x0 i₀ ω - R.es0 i₀ ω) 0 (u ω) (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β m :=
    fun ω m ↦ (hcl ω).2.2.1 m
  have hu_eq : ∀ ω m, u ω m = appliedControl ratTwoPlant 0 (xhat ω) γ m :=
    fun ω m ↦ (hcl ω).2.2.2 m
  have hExp := (expectedOuterProduct_remoteEst_eq_repairedVHat R i₀ 0 0 β γ xhat u
    hxhat_eq hu_eq hVal).2.2.2
  refine ⟨net, Ω, mΩ, μ, R, rfl, rfl, β, γ, 4, t, s, st, xhat, u, rfl, hInit, hVal,
    hxhat_eq, hu_eq, hExp, fun heq ↦ ?_⟩
  rw [hExp] at heq
  obtain ⟨_, hGain, _, hZ⟩ := ratTwoPlant_kalman
  have hA : ratTwoPlant.A = !![1, 1; 0, 0] := rfl
  have hphi := ratTwoPlant_phi_eq
  have hcf_mat : (!![(1 : ℝ), 1; 0, 0] - !![1, 1; -1, -1]) *
      (!![(1 : ℝ), 1; 0, 0] ^ 2) * !![(2 / 3 : ℝ), 0; 0, 1 / 2] = !![0, 0; 2 / 3, 1 / 2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply]
  have hcf : checkF ratTwoPlant st 1 0 = !![0, 0; 2 / 3, 1 / 2] := by
    rw [checkF_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
      show (1 : ℕ) - 1 = 0 from rfl, etaSum_self, deltaIdx_self, add_zero, heta0, htau1,
      pow_zero, pow_zero, pow_one, pow_one, Matrix.one_mul, Matrix.mul_one, hA, hphi, hGain]
    exact hcf_mat
  have hm_mat : (!![(1 : ℝ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![(1 / 3 : ℝ), 1 / 3; 0, 0] ^ 2) * !![(2 / 3 : ℝ), 0; 0, 1 / 2] =
      !![2 / 27, 1 / 18; 0, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply] <;> norm_num
  have hm : ratTwoPlant.A ^ st.tauAt 0 * ratTwoPlant.errProp ^ (deltaIdx st 0 1 + 0) *
      ratTwoPlant.steadyGain = !![2 / 27, 1 / 18; 0, 0] := by
    rw [htau0, hdel01, add_zero, pow_one, hA, hZ, hGain]; exact hm_mat
  have hdf_mat : !![(0 : ℝ), 0; 2 / 3, 1 / 2] + !![2 / 27, 1 / 18; 0, 0] =
      !![2 / 27, 1 / 18; 2 / 3, 1 / 2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hdf : dotF ratTwoPlant st 1 0 = !![2 / 27, 1 / 18; 2 / 3, 1 / 2] := by
    rw [dotF_def, hcf, hm]; exact hdf_mat
  have hrdf_mat : !![(2 / 27 : ℝ), 1 / 18; 0, 0] - !![0, 0; 2 / 3, 1 / 2] =
      !![2 / 27, 1 / 18; -2 / 3, -1 / 2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
  have hrdf : repairedDotF ratTwoPlant st 1 0 = !![2 / 27, 1 / 18; -2 / 3, -1 / 2] := by
    rw [repairedDotF_def, hcf, hm]; exact hrdf_mat
  have hico : Finset.Ico 1 ratTwoPlant.v = {1} := by decide
  dsimp only [net, i₀] at heq
  rw [repairedVHat_def] at heq
  simp only [hico, Finset.sum_singleton, hdel12, Finset.range_one] at heq
  have hterm : dotF ratTwoPlant st 1 0 * ratTwoPlant.Qv * (dotF ratTwoPlant st 1 0)ᵀ =
      repairedDotF ratTwoPlant st 1 0 * ratTwoPlant.Qv * (repairedDotF ratTwoPlant st 1 0)ᵀ :=
    add_left_cancel (add_right_cancel heq)
  have hterm' : (!![(2 / 27 : ℝ), 1 / 18; 2 / 3, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) * 1 *
      (!![(2 / 27 : ℝ), 1 / 18; 2 / 3, 1 / 2])ᵀ =
      !![(2 / 27 : ℝ), 1 / 18; -2 / 3, -1 / 2] * 1 *
        (!![(2 / 27 : ℝ), 1 / 18; -2 / 3, -1 / 2])ᵀ := by
    rw [← hdf, ← hrdf, ← show ratTwoPlant.Qv = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl]
    exact hterm
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hterm'
  simp [Matrix.mul_apply] at h01
  norm_num at h01

/-- **Trajectory Disproof of Literal Proposition 2 `paperDotE` (`Manuscript.tex:605`)**: on
`ratTwoPlant` (`v = 2`) with a genuine `WncsRealization` and a true closed-loop trajectory at
`k = 4` satisfying `ValidCovHistory` and `st.tauAt 1 ≤ deltaIdx st 0 1`, replacing `repairedDotE`
with literal `paperDotE` causes a `(0, 0)`-matrix-entry mismatch against
$\mathbb{E}[\hat{\mathbf{x}}_4 \hat{\mathbf{x}}_4^\top]$, whereas `repairedVHat` matches
identically. -/
theorem proposition_two_literal_dotE_traj_false :
    ∃ (net : WncsNetwork) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (R : WncsRealization net Ω μ) (_ : net.N = 1) (_ : net.M = 1),
      let i₀ : Fin net.N := ⟨0, net.hN⟩; let P := net.plants i₀
      ∃ (β γ : ℕ → Bool) (k : ℕ) (t : Fin (P.v + 2) → ℕ) (s : Fin (P.v + 1) → ℕ)
        (st : AoiState P.v) (xhat : Ω → ℕ → Fin P.n → ℝ) (u : Ω → ℕ → Fin P.m → ℝ),
        P.v = 2 ∧ HasBoundedInitEnergy R ∧ ValidCovHistory P.v β γ k t s st ∧
        1 ≤ st.tauAt 1 ∧ st.tauAt 1 ≤ deltaIdx st 0 1 ∧ deltaIdx st 1 2 = 1 ∧
        (∀ ω m, xhat ω m = remoteEstimate P (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 (u ω)
          (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β m) ∧
        (∀ ω m, u ω m = appliedControl P 0 (xhat ω) γ m) ∧
        repairedDotE P st 1 0 ≠ paperDotE P st 1 0 ∧
        expectedOuterProduct μ (fun ω ↦ xhat ω k) = repairedVHat P st ∧
        let literalDotEVHat :=
          let cW i := P.A ^ (st.tauAt 0 + i) -
            P.A ^ st.tauAt 0 * P.errProp ^ i * (1 - P.steadyGain * P.C)
          let cV i := P.A ^ st.tauAt 0 * P.errProp ^ i * P.steadyGain
          tildeD P st * P.steadyErrCov * (tildeD P st)ᵀ + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈
            Finset.range (deltaIdx st n (n + 1)), paperDotE P st n i * P.Qw *
            (paperDotE P st n i)ᵀ) + (∑ i ∈ Finset.range (deltaIdx st 0 1),
            cW i * P.Qw * (cW i)ᵀ) + (∑ n ∈ Finset.Ico 1 P.v, ∑ i ∈
            Finset.range (deltaIdx st n (n + 1)), repairedDotF P st n i * P.Qv *
            (repairedDotF P st n i)ᵀ) +
            (∑ i ∈ Finset.range (deltaIdx st 0 1), cV i * P.Qv * (cV i)ᵀ)
        literalDotEVHat ≠ expectedOuterProduct μ (fun ω ↦ xhat ω k) := by
  let net : WncsNetwork :=
    { N := 1, M := 1, hN := one_pos, hM := one_pos, hMN := by omega
      plants := fun _ ↦ ratTwoPlant, xiS := fun _ _ ↦ 1 / 2, xiC := fun _ _ ↦ 1 / 2
      hxiS := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
      hxiC := fun _ _ ↦ ⟨by norm_num, by norm_num⟩ }
  obtain ⟨Ω, mΩ, μ, R, hInit⟩ := exists_wncsRealization net
  let i₀ : Fin net.N := ⟨0, net.hN⟩
  let β : ℕ → Bool := fun r ↦ decide (r = 0 ∨ r = 1 ∨ r = 3)
  let γ : ℕ → Bool := fun r ↦ decide (r = 0 ∨ r = 1 ∨ r = 3)
  let t : Fin (ratTwoPlant.v + 2) → ℕ := ![4, 3, 1, 0]
  let s : Fin (ratTwoPlant.v + 1) → ℕ := ![3, 1, 0]
  let st : AoiState ratTwoPlant.v := ⟨![1, 2, 1], ![1, 2, 1]⟩
  obtain ⟨hVal, htau0, htau1, heta0, hdel01, hdel12⟩ := ratTwoPlant_validCovHistory_k4 st rfl
  let xhat : Ω → ℕ → Fin ratTwoPlant.n → ℝ := fun ω m ↦
    (propClosedLoopTuple ratTwoPlant (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β γ m).2.2.1
  let u : Ω → ℕ → Fin ratTwoPlant.m → ℝ := fun ω m ↦
    (propClosedLoopTuple ratTwoPlant (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
      (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β γ m).2.2.2 ⟨0, ratTwoPlant.hv⟩
  have hcl := fun ω ↦ propClosedLoop_eq ratTwoPlant (R.x0 i₀ ω) (R.x0 i₀ ω - R.es0 i₀ ω) 0 0
    (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β γ
  have hxhat_eq : ∀ ω m, xhat ω m = remoteEstimate ratTwoPlant (R.x0 i₀ ω)
      (R.x0 i₀ ω - R.es0 i₀ ω) 0 (u ω) (fun q ↦ R.w i₀ q ω) (fun q ↦ R.v i₀ q ω) β m :=
    fun ω m ↦ (hcl ω).2.2.1 m
  have hu_eq : ∀ ω m, u ω m = appliedControl ratTwoPlant 0 (xhat ω) γ m :=
    fun ω m ↦ (hcl ω).2.2.2 m
  have hExp := (expectedOuterProduct_remoteEst_eq_repairedVHat R i₀ 0 0 β γ xhat u
    hxhat_eq hu_eq hVal).2.2.2
  obtain ⟨_, hGain, _, hZ⟩ := ratTwoPlant_kalman
  have hphi := ratTwoPlant_phi_eq
  have hetaSum : etaSum st 0 1 = 1 := by
    rw [etaSum_def, show Finset.Ico 0 1 = {0} from rfl, Finset.sum_singleton, heta0]
  have hce_mat : !![(1 : ℝ), 1; -1, -1] * (!![(1 : ℝ), 1; 0, 0] ^ 2) +
      (!![(1 : ℝ), 1; 0, 0] - !![1, 1; -1, -1]) * (!![(1 : ℝ), 1; 0, 0] ^ 2) *
        (1 - !![(2 / 3 : ℝ), 0; 0, 1 / 2] * 1) = !![1, 1; -2 / 3, -1 / 2] := by
    rw [pow_two]
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hce : checkE ratTwoPlant st 1 0 = !![1, 1; -2 / 3, -1 / 2] := by
    rw [checkE_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
      show (1 : ℕ) - 1 = 0 from rfl, etaSum_self, deltaIdx_self, hetaSum, heta0, htau1,
      add_zero, zero_add, pow_zero, pow_zero, pow_one, pow_one, Matrix.one_mul, Matrix.mul_one,
      hphi, hGain]
    exact hce_mat
  have hpe_sub_mat : (!![(1 : ℝ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      (1 - !![(2 / 3 : ℝ), 0; 0, 1 / 2] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![1 / 3, 1 / 2; 0, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hpe_sub : ratTwoPlant.A * (1 - ratTwoPlant.steadyGain * ratTwoPlant.C) =
      !![1 / 3, 1 / 2; 0, 0] := by
    rw [hGain]; exact hpe_sub_mat
  have hre_sub_mat : (!![(1 : ℝ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![(1 / 3 : ℝ), 1 / 3; 0, 0] ^ 2) *
      (1 - !![(2 / 3 : ℝ), 0; 0, 1 / 2] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![1 / 27, 1 / 18; 0, 0] := by
    rw [pow_two]
    ext a b; fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hre_sub : ratTwoPlant.A * ratTwoPlant.errProp ^ 2 *
      (1 - ratTwoPlant.steadyGain * ratTwoPlant.C) = !![1 / 27, 1 / 18; 0, 0] := by
    rw [hZ, hGain]; exact hre_sub_mat
  have hpe : paperDotE ratTwoPlant st 1 0 = !![2 / 3, 1 / 2; -2 / 3, -1 / 2] := by
    rw [paperDotE_def, htau0, hdel01, htau1, show 2 - 2 + 0 = 0 from rfl, pow_zero, pow_one,
      Matrix.mul_one]
    ext ⟨ia, hia⟩ ⟨ib, hib⟩
    change ia < 2 at hia; change ib < 2 at hib
    have h1 : checkE ratTwoPlant st 1 0 ⟨ia, hia⟩ ⟨ib, hib⟩ =
        (!![(1 : ℝ), 1; -2 / 3, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ⟨ia, hia⟩ ⟨ib, hib⟩ :=
      congr_fun (congr_fun hce ⟨ia, hia⟩) ⟨ib, hib⟩
    have h2 : (ratTwoPlant.A * (1 - ratTwoPlant.steadyGain * ratTwoPlant.C))
          ⟨ia, hia⟩ ⟨ib, hib⟩ =
        (!![(1 / 3 : ℝ), 1 / 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ⟨ia, hia⟩ ⟨ib, hib⟩ :=
      congr_fun (congr_fun hpe_sub ⟨ia, hia⟩) ⟨ib, hib⟩
    change (checkE ratTwoPlant st 1 0) ⟨ia, hia⟩ ⟨ib, hib⟩ -
        (ratTwoPlant.A * (1 - ratTwoPlant.steadyGain * ratTwoPlant.C)) ⟨ia, hia⟩ ⟨ib, hib⟩ =
      (!![(2 / 3 : ℝ), 1 / 2; -2 / 3, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ⟨ia, hia⟩ ⟨ib, hib⟩
    rw [h1, h2]
    interval_cases ia <;> interval_cases ib <;> norm_num
  have hre : repairedDotE ratTwoPlant st 1 0 = !![26 / 27, 17 / 18; -2 / 3, -1 / 2] := by
    rw [repairedDotE_def, htau0, hdel01, add_zero, pow_one]
    ext ⟨ia, hia⟩ ⟨ib, hib⟩
    change ia < 2 at hia; change ib < 2 at hib
    have h1 : checkE ratTwoPlant st 1 0 ⟨ia, hia⟩ ⟨ib, hib⟩ =
        (!![(1 : ℝ), 1; -2 / 3, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ⟨ia, hia⟩ ⟨ib, hib⟩ :=
      congr_fun (congr_fun hce ⟨ia, hia⟩) ⟨ib, hib⟩
    have h2 : ((ratTwoPlant.A * ratTwoPlant.errProp ^ 2 *
          (1 - ratTwoPlant.steadyGain * ratTwoPlant.C) :
            Matrix (Fin ratTwoPlant.n) (Fin ratTwoPlant.n) ℝ) ⟨ia, hia⟩ ⟨ib, hib⟩) =
        (!![(1 / 27 : ℝ), 1 / 18; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ⟨ia, hia⟩ ⟨ib, hib⟩ :=
      congr_fun (congr_fun hre_sub ⟨ia, hia⟩) ⟨ib, hib⟩
    change (checkE ratTwoPlant st 1 0) ⟨ia, hia⟩ ⟨ib, hib⟩ -
        ((ratTwoPlant.A * ratTwoPlant.errProp ^ 2 *
          (1 - ratTwoPlant.steadyGain * ratTwoPlant.C) :
            Matrix (Fin ratTwoPlant.n) (Fin ratTwoPlant.n) ℝ) ⟨ia, hia⟩ ⟨ib, hib⟩) =
      (!![(26 / 27 : ℝ), 17 / 18; -2 / 3, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)
        ⟨ia, hia⟩ ⟨ib, hib⟩
    rw [h1, h2]
    interval_cases ia <;> interval_cases ib <;> norm_num
  have hdot_ne : repairedDotE ratTwoPlant st 1 0 ≠ paperDotE ratTwoPlant st 1 0 := by
    rw [hre, hpe]; intro h
    have h00 := congr_fun (congr_fun h 0) 0; simp at h00; norm_num at h00
  refine ⟨net, Ω, mΩ, μ, R, rfl, rfl, β, γ, 4, t, s, st, xhat, u, rfl, hInit, hVal,
    by rw [htau1]; omega, by rw [htau1, hdel01], hdel12, hxhat_eq, hu_eq, hdot_ne, hExp,
    fun heq ↦ ?_⟩
  rw [hExp] at heq
  have hico : Finset.Ico 1 ratTwoPlant.v = {1} := by decide
  dsimp only [net, i₀] at heq
  rw [repairedVHat_def] at heq
  simp only [hico, Finset.sum_singleton, hdel12, Finset.range_one] at heq
  have hterm : paperDotE ratTwoPlant st 1 0 * ratTwoPlant.Qw * (paperDotE ratTwoPlant st 1 0)ᵀ =
      repairedDotE ratTwoPlant st 1 0 * ratTwoPlant.Qw * (repairedDotE ratTwoPlant st 1 0)ᵀ :=
    add_left_cancel (add_right_cancel (add_right_cancel (add_right_cancel heq)))
  have hterm' : (!![(2 / 3 : ℝ), 1 / 2; -2 / 3, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![(5 / 6 : ℝ), 0; 0, 1] * (!![(2 / 3 : ℝ), 1 / 2; -2 / 3, -1 / 2])ᵀ =
      !![(26 / 27 : ℝ), 17 / 18; -2 / 3, -1 / 2] * !![(5 / 6 : ℝ), 0; 0, 1] *
        (!![(26 / 27 : ℝ), 17 / 18; -2 / 3, -1 / 2])ᵀ := by
    rw [← hpe, ← hre, ← show ratTwoPlant.Qw = !![(5 / 6 : ℝ), 0; 0, 1] from rfl]
    exact hterm
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hterm'
  simp [Matrix.mul_apply] at h00
  norm_num at h00

end DotFTrajDisproof

end Papers.arxiv_2109_12562
