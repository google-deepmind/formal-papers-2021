module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Impulsive Spacecraft Control, Reachable-Set Geometry, and SOCP Duality

Formalization of Section 3.3 of Burnett and Schaub (`arXiv:2112.02678v1`), covering impulsive
maneuver updates in fundamental solution constant space, reachable-set compactness, convexity,
and linear scaling, second-order cone program (SOCP) weak and strong duality, primer-vector
complementary slackness, Carathéodory maneuver cardinality bounds (`N ≤ n`), equivalence of
two-burn modal and state-transition-matrix (STM) solutions, and a concrete solved `Fin 2` witness.

## Main declarations

- `Papers.arxiv_2112_02678.matrixToEuclideanCLM`,
  `Papers.arxiv_2112_02678.adjoint_matrixToEuclideanCLM`,
  `Papers.arxiv_2112_02678.impulsiveModalUpdate`,
  `Papers.arxiv_2112_02678.totalDeltaV`,
  `Papers.arxiv_2112_02678.admissibleImpulses`,
  `Papers.arxiv_2112_02678.reachableSet`,
  `Papers.arxiv_2112_02678.zero_mem_reachableSet`,
  `Papers.arxiv_2112_02678.convex_reachableSet`,
  `Papers.arxiv_2112_02678.isCompact_reachableSet`,
  `Papers.arxiv_2112_02678.reachableSet_eq_smul_one`,
  `Papers.arxiv_2112_02678.mem_frontier_reachableSet_of_minCost`,
  `Papers.arxiv_2112_02678.inner_le_max_adjoint_mul_totalDeltaV`,
  `Papers.arxiv_2112_02678.socp_weak_duality`,
  `Papers.arxiv_2112_02678.socp_algorithm_optimal`,
  `Papers.arxiv_2112_02678.exists_unit_normal_minDeltaV_eq`,
  `Papers.arxiv_2112_02678.primer_vector_complementary_slackness`,
  `Papers.arxiv_2112_02678.exists_impulses_card_le_dim_of_minCost`,
  `Papers.arxiv_2112_02678.two_burn_modal_iff_stm`,
  `Papers.arxiv_2112_02678.impulsiveSOCP_fin2_solved_witness`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`), Section 3.3 (Eqs. (56)–(63)).
-/

public section

open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2112_02678

/-! ### Section 3.3: Impulsive Control, Reachable-Set Geometry, and SOCP Duality -/

section ImpulsiveControl

section MatrixBridge

variable {n m : ℕ}

/-- Continuous linear map on Euclidean spaces induced by a real `n × m` control effectiveness
matrix `M`. -/
noncomputable def matrixToEuclideanCLM (M : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Definitional equality for `matrixToEuclideanCLM`. -/
theorem matrixToEuclideanCLM_def (M : Matrix (Fin n) (Fin m) ℝ) :
    matrixToEuclideanCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  rfl

/-- Evaluation of `matrixToEuclideanCLM` matches matrix-vector multiplication. -/
@[simp, grind =]
theorem matrixToEuclideanCLM_apply (M : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    matrixToEuclideanCLM M v i = (M *ᵥ v.ofLp) i := by
  rfl

/-- The Hilbert-space adjoint of `matrixToEuclideanCLM M` is `matrixToEuclideanCLM Mᵀ`. -/
@[simp, grind =]
theorem adjoint_matrixToEuclideanCLM (M : Matrix (Fin n) (Fin m) ℝ) :
    (matrixToEuclideanCLM M).adjoint = matrixToEuclideanCLM Mᵀ := by
  ext η j
  have hinner : ∀ v : EuclideanSpace ℝ (Fin m),
      ⟪(matrixToEuclideanCLM M).adjoint η, v⟫_ℝ = ⟪matrixToEuclideanCLM Mᵀ η, v⟫_ℝ := by
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪η, Matrix.toEuclideanLin M v⟫_ℝ = ⟪Matrix.toEuclideanLin Mᵀ η, v⟫_ℝ
    have hadj : Matrix.toEuclideanLin Mᵀ = (Matrix.toEuclideanLin M).adjoint := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) M
    rw [hadj, LinearMap.adjoint_inner_left]
  have hvec : (matrixToEuclideanCLM M).adjoint η = matrixToEuclideanCLM Mᵀ η :=
    ext_inner_right ℝ hinner
  exact congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) hvec

end MatrixBridge

section ImpulsiveDefs

variable {k n m : ℕ}

/-- Discrete impulsive modal constant update `c₀ + ∑ i, B i (Δv i)`. -/
def impulsiveModalUpdate (c₀ : EuclideanSpace ℝ (Fin n))
    (B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (Δv : Fin k → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  c₀ + ∑ i, B i (Δv i)

/-- Definitional equality for `impulsiveModalUpdate`. -/
theorem impulsiveModalUpdate_def (c₀ : EuclideanSpace ℝ (Fin n))
    (B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (Δv : Fin k → EuclideanSpace ℝ (Fin m)) :
    impulsiveModalUpdate c₀ B Δv = c₀ + ∑ i, B i (Δv i) := by
  rfl

/-- Zero impulse sequence leaves the modal constant vector unchanged. -/
@[simp, grind =]
theorem impulsiveModalUpdate_zero (c₀ : EuclideanSpace ℝ (Fin n))
    (B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
    impulsiveModalUpdate c₀ B 0 = c₀ := by
  simp [impulsiveModalUpdate_def]

/-- Total impulsive delta-V cost `∑ i, ‖Δv i‖`. -/
noncomputable def totalDeltaV (Δv : Fin k → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, ‖Δv i‖

/-- Definitional equality for `totalDeltaV`. -/
theorem totalDeltaV_def (Δv : Fin k → EuclideanSpace ℝ (Fin m)) :
    totalDeltaV Δv = ∑ i, ‖Δv i‖ := by
  rfl

/-- Total delta-V of the zero maneuver sequence is `0`. -/
@[simp, grind =]
theorem totalDeltaV_zero : totalDeltaV (0 : Fin k → EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [totalDeltaV_def]

/-- Total delta-V is always nonnegative. -/
theorem totalDeltaV_nonneg (Δv : Fin k → EuclideanSpace ℝ (Fin m)) : 0 ≤ totalDeltaV Δv :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Positive homogeneity of `totalDeltaV` under nonnegative scalar multiplication. -/
theorem totalDeltaV_smul {a : ℝ} (ha : 0 ≤ a) (Δv : Fin k → EuclideanSpace ℝ (Fin m)) :
    totalDeltaV (a • Δv) = a * totalDeltaV Δv := by
  simp only [totalDeltaV_def, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, Finset.mul_sum]

/-- Triangle inequality for `totalDeltaV`. -/
theorem totalDeltaV_add_le (Δv₁ Δv₂ : Fin k → EuclideanSpace ℝ (Fin m)) :
    totalDeltaV (Δv₁ + Δv₂) ≤ totalDeltaV Δv₁ + totalDeltaV Δv₂ := by
  simpa only [totalDeltaV_def, Pi.add_apply, ← Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i _ ↦ norm_add_le (Δv₁ i) (Δv₂ i)

/-- Admissible impulsive maneuver sequences with total delta-V at most `J`. -/
def admissibleImpulses (k m : ℕ) (J : ℝ) : Set (Fin k → EuclideanSpace ℝ (Fin m)) :=
  {Δv | totalDeltaV Δv ≤ J}

/-- Definitional equality for `admissibleImpulses`. -/
theorem admissibleImpulses_def (k m : ℕ) (J : ℝ) :
    admissibleImpulses k m J = {Δv | totalDeltaV Δv ≤ J} := by
  rfl

/-- Membership characterization for `admissibleImpulses`. -/
@[simp, grind =]
theorem mem_admissibleImpulses_iff {J : ℝ} {Δv : Fin k → EuclideanSpace ℝ (Fin m)} :
    Δv ∈ admissibleImpulses k m J ↔ totalDeltaV Δv ≤ J :=
  Iff.rfl

/-- Set of modal constant variations `Δc` reachable using admissible impulses of total delta-V at
most `J`. -/
def reachableSet (B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (J : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {Δc | ∃ Δv ∈ admissibleImpulses k m J, ∑ i, B i (Δv i) = Δc}

/-- Definitional equality for `reachableSet`. -/
theorem reachableSet_def (B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (J : ℝ) :
    reachableSet B J = {Δc | ∃ Δv ∈ admissibleImpulses k m J, ∑ i, B i (Δv i) = Δc} := by
  rfl

/-- Membership characterization for `reachableSet`. -/
@[simp, grind =]
theorem mem_reachableSet_iff
    {B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))} {J : ℝ}
    {Δc : EuclideanSpace ℝ (Fin n)} :
    Δc ∈ reachableSet B J ↔ ∃ Δv ∈ admissibleImpulses k m J, ∑ i, B i (Δv i) = Δc :=
  Iff.rfl

end ImpulsiveDefs

section ReachableSetGeometry

variable {k n m : ℕ}
variable {B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}

/-- The origin `0` is reachable whenever the delta-V budget `J` is nonnegative. -/
theorem zero_mem_reachableSet {J : ℝ} (hJ : 0 ≤ J) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ reachableSet B J :=
  ⟨0, by simp [hJ], by simp⟩

/-- The reachable set `reachableSet B J` is convex for every nonnegative delta-V budget `J`. -/
theorem convex_reachableSet {J : ℝ} (hJ : 0 ≤ J) : Convex ℝ (reachableSet B J) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨a • u + b • v, ?_, ?_⟩
  · rw [mem_admissibleImpulses_iff] at hu hv ⊢
    have hnonneg : 0 ≤ a * J + b * J := add_nonneg (mul_nonneg ha hJ) (mul_nonneg hb hJ)
    calc
      totalDeltaV (a • u + b • v) ≤ totalDeltaV (a • u) + totalDeltaV (b • v) :=
        totalDeltaV_add_le _ _
      _ = a * totalDeltaV u + b * totalDeltaV v := by rw [totalDeltaV_smul ha, totalDeltaV_smul hb]
      _ ≤ a * J + b * J :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = J := by nlinarith [hab, hnonneg]
  · simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Finset.sum_add_distrib,
      ← Finset.smul_sum]

/-- The reachable set `reachableSet B J` is compact for every nonnegative delta-V budget `J`. -/
theorem isCompact_reachableSet {J : ℝ} (hJ : 0 ≤ J) : IsCompact (reachableSet B J) := by
  have hcont_cost : Continuous (totalDeltaV (k := k) (m := m)) := by
    unfold totalDeltaV
    exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).norm
  have hclosed_U : IsClosed (admissibleImpulses k m J) :=
    isClosed_le hcont_cost continuous_const
  have hsub_ball : admissibleImpulses k m J ⊆ Metric.closedBall 0 J := by
    intro Δv hΔv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hJ]
    intro i
    have hi : ‖Δv i‖ ≤ totalDeltaV Δv :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (Δv j)) (Finset.mem_univ i)
    exact hi.trans hΔv
  have hcomp_U : IsCompact (admissibleImpulses k m J) :=
    (isCompact_closedBall (0 : Fin k → EuclideanSpace ℝ (Fin m)) J).of_isClosed_subset
      hclosed_U hsub_ball
  have hcont_map : Continuous (fun Δv : Fin k → EuclideanSpace ℝ (Fin m) ↦ ∑ i, B i (Δv i)) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (B i).continuous.comp (continuous_apply i)
  have himg : (fun Δv : Fin k → EuclideanSpace ℝ (Fin m) ↦ ∑ i, B i (Δv i)) ''
      admissibleImpulses k m J = reachableSet B J := rfl
  rw [← himg]
  exact hcomp_U.image hcont_map

/-- Linear scaling of the reachable set: for `0 ≤ J`, `reachableSet B J = J • reachableSet B 1`. -/
theorem reachableSet_eq_smul_one {J : ℝ} (hJ : 0 ≤ J) :
    reachableSet B J = J • reachableSet B 1 := by
  rcases eq_or_lt_of_le hJ with rfl | hJpos
  · ext Δc
    constructor
    · rintro ⟨Δv, hΔv, rfl⟩
      have hzero : ∀ i, Δv i = 0 := fun i ↦ by
        have hle : ‖Δv i‖ ≤ 0 :=
          (Finset.single_le_sum (fun j _ ↦ norm_nonneg (Δv j)) (Finset.mem_univ i)).trans hΔv
        exact norm_le_zero_iff.mp hle
      refine ⟨0, zero_mem_reachableSet zero_le_one, ?_⟩
      simp [hzero]
    · rintro ⟨x, _, rfl⟩
      simpa using zero_mem_reachableSet (B := B) le_rfl
  · ext Δc
    constructor
    · rintro ⟨Δv, hΔv, rfl⟩
      refine ⟨∑ i, B i ((J⁻¹ • Δv) i), ⟨J⁻¹ • Δv, ?_, rfl⟩, ?_⟩
      · rw [mem_admissibleImpulses_iff, totalDeltaV_smul (inv_nonneg.mpr hJpos.le)]
        calc
          J⁻¹ * totalDeltaV Δv ≤ J⁻¹ * J := mul_le_mul_of_nonneg_left hΔv (inv_nonneg.mpr hJpos.le)
          _ = 1 := inv_mul_cancel₀ hJpos.ne'
      · simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, smul_smul,
          mul_inv_cancel₀ hJpos.ne', one_smul]
    · rintro ⟨x, ⟨Δv, hΔv, rfl⟩, rfl⟩
      refine ⟨J • Δv, ?_, ?_⟩
      · rw [mem_admissibleImpulses_iff, totalDeltaV_smul hJpos.le]
        simpa using mul_le_mul_of_nonneg_left hΔv hJpos.le
      · simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum]

/-- Monotonicity of `reachableSet B J` in the delta-V budget `J`. -/
theorem reachableSet_mono {J₁ J₂ : ℝ} (h : J₁ ≤ J₂) :
    reachableSet B J₁ ⊆ reachableSet B J₂ := fun _ ⟨Δv, hΔv, hsum⟩ ↦
  ⟨Δv, hΔv.trans h, hsum⟩

/-- A desired modal variation `ΔcStar` with strictly positive minimum delta-V `J_min` lies on the
topological frontier (boundary) of `reachableSet B J_min`. -/
theorem mem_frontier_reachableSet_of_minCost {J_min : ℝ} {ΔcStar : EuclideanSpace ℝ (Fin n)}
    (hJ_pos : 0 < J_min) (hmem : ΔcStar ∈ reachableSet B J_min)
    (hmin : ∀ J < J_min, ΔcStar ∉ reachableSet B J) :
    ΔcStar ∈ frontier (reachableSet B J_min) := by
  refine ⟨subset_closure hmem, fun hint ↦ ?_⟩
  have hne : ΔcStar ≠ 0 := by
    intro h0
    subst h0
    exact hmin 0 hJ_pos (zero_mem_reachableSet le_rfl)
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ΔcStar hint
  set t : ℝ := 1 + ε / (2 * ‖ΔcStar‖)
  have hnorm_pos : 0 < ‖ΔcStar‖ := norm_pos_iff.mpr hne
  have ht_gt : 1 < t := by
    dsimp only [t]
    have : 0 < ε / (2 * ‖ΔcStar‖) := div_pos hεpos (mul_pos two_pos hnorm_pos)
    linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  have ht_mem : t • ΔcStar ∈ reachableSet B J_min := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : t • ΔcStar - ΔcStar = (ε / (2 * ‖ΔcStar‖)) • ΔcStar := by
      dsimp only [t]
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, norm_smul,
      Real.norm_of_nonneg (div_nonneg hεpos.le (mul_nonneg zero_le_two hnorm_pos.le))]
    have hsimp : ε / (2 * ‖ΔcStar‖) * ‖ΔcStar‖ = ε / 2 := by field_simp
    rw [hsimp]
    linarith
  rw [reachableSet_eq_smul_one hJ_pos.le] at ht_mem
  obtain ⟨y, hy, hy_eq⟩ := ht_mem
  have hΔc_mem : ΔcStar ∈ reachableSet B (J_min / t) := by
    rw [reachableSet_eq_smul_one (div_nonneg hJ_pos.le ht_pos.le)]
    refine ⟨y, hy, ?_⟩
    have h1 : t⁻¹ • (J_min • y) = t⁻¹ • (t • ΔcStar) := congrArg (t⁻¹ • ·) hy_eq
    change (J_min / t) • y = ΔcStar
    rw [smul_smul, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at h1
    simpa [div_eq_inv_mul, mul_comm] using h1
  exact hmin (J_min / t) (div_lt_self hJ_pos ht_gt) hΔc_mem

end ReachableSetGeometry

section SOCPDuality

variable {k n m : ℕ}
variable {B : Fin k → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}

/-- **Fundamental upper bound relating normal projection and total delta-V.** For any dual vector
`η` and any impulse sequence `Δv` producing `ΔcStar = ∑ i, B i (Δv i)`,
`⟪η, ΔcStar⟫_ℝ ≤ (max_i ‖(B i)† η‖) * totalDeltaV Δv`. -/
theorem inner_le_max_adjoint_mul_totalDeltaV [Nonempty (Fin k)]
    (η : EuclideanSpace ℝ (Fin n)) (Δv : Fin k → EuclideanSpace ℝ (Fin m))
    {ΔcStar : EuclideanSpace ℝ (Fin n)} (hreach : ∑ i, B i (Δv i) = ΔcStar) :
    ⟪η, ΔcStar⟫_ℝ ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖(B i).adjoint η‖) * totalDeltaV Δv := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖(B i).adjoint η‖
  rw [← hreach, inner_sum, totalDeltaV_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left]
  calc
    ⟪(B i).adjoint η, Δv i⟫_ℝ ≤ ‖(B i).adjoint η‖ * ‖Δv i‖ :=
      real_inner_le_norm ((B i).adjoint η) (Δv i)
    _ ≤ M * ‖Δv i‖ :=
      mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ ‖(B j).adjoint η‖) (Finset.mem_univ i))
        (norm_nonneg _)

/-- **SOCP weak duality.** If `η` satisfies the dual second-order cone constraints
`∀ i, ‖(B i)† η‖ ≤ 1` and `Δv` reaches `ΔcStar`, then `⟪η, ΔcStar⟫_ℝ ≤ totalDeltaV Δv`. -/
theorem socp_weak_duality (η : EuclideanSpace ℝ (Fin n))
    (hfeas : ∀ i, ‖(B i).adjoint η‖ ≤ 1) (Δv : Fin k → EuclideanSpace ℝ (Fin m))
    {ΔcStar : EuclideanSpace ℝ (Fin n)} (hreach : ∑ i, B i (Δv i) = ΔcStar) :
    ⟪η, ΔcStar⟫_ℝ ≤ totalDeltaV Δv := by
  rw [← hreach, inner_sum, totalDeltaV_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left]
  calc
    ⟪(B i).adjoint η, Δv i⟫_ℝ ≤ ‖(B i).adjoint η‖ * ‖Δv i‖ :=
      real_inner_le_norm ((B i).adjoint η) (Δv i)
    _ ≤ 1 * ‖Δv i‖ := mul_le_mul_of_nonneg_right (hfeas i) (norm_nonneg _)
    _ = ‖Δv i‖ := one_mul _

/-- **Optimality of the three-step SOCP impulsive maneuver algorithm.** Given a dual-feasible
`ηStar` (`‖(B i)† ηStar‖ ≤ 1`), an active index set `I_act` where `‖(B i)† ηStar‖ = 1`, and
nonnegative impulse magnitudes `dv` solving `∑ i ∈ I_act, B i (dv i • (B i)† ηStar) = ΔcStar`,
the resulting impulse sequence `ΔvStar` attains `totalDeltaV ΔvStar = ∑ i ∈ I_act, dv i =
⟪ηStar, ΔcStar⟫_ℝ`, is globally fuel-optimal among all impulse sequences reaching `ΔcStar`, makes
`ηStar` globally dual-SOCP-optimal, and satisfies the normal-vector minimum-cost formula for the
unit normal `η_hat = ‖ηStar‖⁻¹ • ηStar` whenever `ηStar ≠ 0`. -/
theorem socp_algorithm_optimal [DecidableEq (Fin k)]
    {ηStar ΔcStar : EuclideanSpace ℝ (Fin n)} {I_act : Finset (Fin k)} {dv : Fin k → ℝ}
    (hfeas : ∀ i, ‖(B i).adjoint ηStar‖ ≤ 1)
    (hact : ∀ i ∈ I_act, ‖(B i).adjoint ηStar‖ = 1)
    (hdv_nonneg : ∀ i ∈ I_act, 0 ≤ dv i)
    (hsolve : ∑ i ∈ I_act, B i (dv i • (B i).adjoint ηStar) = ΔcStar) :
    let ΔvStar : Fin k → EuclideanSpace ℝ (Fin m) :=
      fun i ↦ if i ∈ I_act then dv i • (B i).adjoint ηStar else 0
    (∑ i, B i (ΔvStar i) = ΔcStar) ∧
      totalDeltaV ΔvStar = ∑ i ∈ I_act, dv i ∧
      totalDeltaV ΔvStar = ⟪ηStar, ΔcStar⟫_ℝ ∧
      (∀ Δv : Fin k → EuclideanSpace ℝ (Fin m),
        ∑ i, B i (Δv i) = ΔcStar → totalDeltaV ΔvStar ≤ totalDeltaV Δv) ∧
      (∀ η : EuclideanSpace ℝ (Fin n),
        (∀ i, ‖(B i).adjoint η‖ ≤ 1) → ⟪η, ΔcStar⟫_ℝ ≤ ⟪ηStar, ΔcStar⟫_ℝ) ∧
      (∀ (_ : ηStar ≠ 0) (_ : Nonempty (Fin k)) (_ : I_act.Nonempty),
        let η_hat := ‖ηStar‖⁻¹ • ηStar
        ‖η_hat‖ = 1 ∧
        totalDeltaV ΔvStar = ⟪η_hat, ΔcStar⟫_ℝ /
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(B i).adjoint η_hat‖)) := by
  intro ΔvStar
  have hreach : ∑ i, B i (ΔvStar i) = ΔcStar := by
    have hsplit : ∑ i, B i (ΔvStar i) = ∑ i ∈ I_act, B i (dv i • (B i).adjoint ηStar) := by
      have : ∀ i, B i (ΔvStar i) =
          if i ∈ I_act then B i (dv i • (B i).adjoint ηStar) else 0 := fun i ↦ by
        by_cases hi : i ∈ I_act <;> simp [ΔvStar, hi]
      simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext i
      simp
    rw [hsplit, hsolve]
  have hcost_dv : totalDeltaV ΔvStar = ∑ i ∈ I_act, dv i := by
    rw [totalDeltaV_def]
    have : ∀ i, ‖ΔvStar i‖ = if i ∈ I_act then dv i else 0 := fun i ↦ by
      by_cases hi : i ∈ I_act
      · have hL : ΔvStar i = dv i • (B i).adjoint ηStar := by simp [ΔvStar, hi]
        have hR : (if i ∈ I_act then dv i else 0) = dv i := by simp [hi]
        rw [hL, hR, norm_smul, Real.norm_of_nonneg (hdv_nonneg i hi), hact i hi, mul_one]
      · have hL : ΔvStar i = 0 := by simp [ΔvStar, hi]
        have hR : (if i ∈ I_act then dv i else 0) = 0 := by simp [hi]
        rw [hL, hR, norm_zero]
    simp_rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext i
    simp
  have hinner_eq : ⟪ηStar, ΔcStar⟫_ℝ = ∑ i ∈ I_act, dv i := by
    rw [← hsolve, inner_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_smul_right, real_inner_self_eq_norm_sq,
      hact i hi]
    ring
  have hcost_inner : totalDeltaV ΔvStar = ⟪ηStar, ΔcStar⟫_ℝ := hcost_dv.trans hinner_eq.symm
  refine ⟨hreach, hcost_dv, hcost_inner, ?_, ?_, ?_⟩
  · intro Δv hΔv
    rw [hcost_inner]
    exact socp_weak_duality ηStar hfeas Δv hΔv
  · intro η hη
    rw [← hcost_inner]
    exact socp_weak_duality η hη ΔvStar hreach
  · intro hne _ hIne η_hat
    have hnorm_pos : 0 < ‖ηStar‖ := norm_pos_iff.mpr hne
    have hunit : ‖η_hat‖ = 1 := by
      dsimp only [η_hat]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(B i).adjoint η_hat‖) =
        ‖ηStar‖⁻¹ := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        dsimp only [η_hat]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
        simpa using mul_le_mul_of_nonneg_left (hfeas i) (inv_nonneg.mpr hnorm_pos.le)
      · obtain ⟨i₀, hi₀⟩ := hIne
        calc
          ‖ηStar‖⁻¹ = ‖ηStar‖⁻¹ * ‖(B i₀).adjoint ηStar‖ := by rw [hact i₀ hi₀, mul_one]
          _ = ‖(B i₀).adjoint η_hat‖ := by
            dsimp only [η_hat]
            rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
          _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(B i).adjoint η_hat‖) :=
            Finset.le_sup' (fun i ↦ ‖(B i).adjoint η_hat‖) (Finset.mem_univ i₀)
    refine ⟨hunit, ?_⟩
    rw [hcost_inner, hsup]
    dsimp only [η_hat]
    rw [inner_smul_left]
    simp only [conj_trivial]
    field_simp [hnorm_pos.ne']

/-- **Strong duality / unit-normal minimum delta-V formula via Hahn-Banach.** If `ΔcStar` has
strictly positive minimum delta-V `J_min`, there exists a unit supporting normal `η_hat` to
`reachableSet B J_min` at `ΔcStar` such that `M = max_i ‖(B i)† η_hat‖ > 0` and
`J_min = ⟪η_hat, ΔcStar⟫_ℝ / M`. -/
theorem exists_unit_normal_minDeltaV_eq [Nonempty (Fin k)] {J_min : ℝ}
    {ΔcStar : EuclideanSpace ℝ (Fin n)} (hJ_pos : 0 < J_min)
    (hmem : ΔcStar ∈ reachableSet B J_min)
    (hmin : ∀ J < J_min, ΔcStar ∉ reachableSet B J) :
    ∃ η_hat : EuclideanSpace ℝ (Fin n),
      ‖η_hat‖ = 1 ∧
      (∀ Δc ∈ reachableSet B J_min, ⟪η_hat, Δc⟫_ℝ ≤ ⟪η_hat, ΔcStar⟫_ℝ) ∧
      0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(B i).adjoint η_hat‖) ∧
      J_min = ⟪η_hat, ΔcStar⟫_ℝ /
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(B i).adjoint η_hat‖) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    ⨆ i : Fin k, LinearMap.range (B i).toLinearMap
  have hmem_V : ∀ {J : ℝ} {Δc : EuclideanSpace ℝ (Fin n)},
      Δc ∈ reachableSet B J → Δc ∈ V := by
    rintro J Δc ⟨Δv, _, rfl⟩
    refine Submodule.sum_mem V fun i _ ↦ ?_
    exact Submodule.mem_iSup_of_mem i ⟨Δv i, rfl⟩
  have hΔcStar_V : ΔcStar ∈ V := hmem_V hmem
  have hsep : ∀ p : ℕ, ∃ η : EuclideanSpace ℝ (Fin n), η ∈ V ∧ ‖η‖ = 1 ∧
      ∀ Δc ∈ reachableSet B (J_min * (1 - 1 / ((p : ℝ) + 2))), ⟪η, Δc⟫_ℝ < ⟪η, ΔcStar⟫_ℝ := by
    intro p
    set α : ℝ := 1 - 1 / ((p : ℝ) + 2)
    have hα_pos : 0 < α := by
      dsimp only [α]
      have hp : (1 : ℝ) < (p : ℝ) + 2 := by linarith
      have : 1 / ((p : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr hp
      linarith
    have hα_lt : α < 1 := by
      dsimp only [α]
      have : (0 : ℝ) < 1 / ((p : ℝ) + 2) := div_pos zero_lt_one (by positivity)
      linarith
    have hJα_lt : J_min * α < J_min := by nlinarith
    have hnotmem : ΔcStar ∉ reachableSet B (J_min * α) := hmin _ hJα_lt
    have hcomp := isCompact_reachableSet (B := B) (mul_nonneg hJ_pos.le hα_pos.le)
    have hconv := convex_reachableSet (B := B) (mul_nonneg hJ_pos.le hα_pos.le)
    obtain ⟨f, u, hfu, huΔ⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnotmem
    set v : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hv_eq : ∀ x, f x = ⟪v, x⟫_ℝ := fun x ↦ by simp [v]
    set w : EuclideanSpace ℝ (Fin n) := V.starProjection v
    have hw_mem : w ∈ V := V.starProjection_apply_mem v
    have hw_inner : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ V → ⟪w, x⟫_ℝ = ⟪v, x⟫_ℝ := by
      intro x hx
      have hsub : ⟪v - w, x⟫_ℝ = 0 := V.starProjection_inner_eq_zero v x hx
      rw [inner_sub_left] at hsub
      linarith
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 : 0 ∈ reachableSet B (J_min * α) :=
        zero_mem_reachableSet (mul_nonneg hJ_pos.le hα_pos.le)
      have hlt0 : f 0 < u := hfu 0 h0
      have hlt1 : u < f ΔcStar := huΔ
      rw [hv_eq 0, ← hw_inner V.zero_mem, hw0, inner_zero_left] at hlt0
      rw [hv_eq ΔcStar, ← hw_inner hΔcStar_V, hw0, inner_zero_left] at hlt1
      linarith
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, V.smul_mem _ hw_mem, ?_, fun Δc hΔc ↦ ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn_pos.ne']
    · rw [inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      rw [hw_inner (hmem_V hΔc), hw_inner hΔcStar_V, ← hv_eq, ← hv_eq]
      exact mul_lt_mul_of_pos_left ((hfu Δc hΔc).trans huΔ) (inv_pos.mpr hwn_pos)
  choose η_seq hη_V hη_norm hη_lt using hsep
  have hcomp_sphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ (V : Set _)) :=
    (isCompact_sphere 0 1).inter_right V.isClosed_of_finiteDimensional
  have hmem_sphere : ∀ p, η_seq p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ (V : Set _) :=
    fun p ↦ ⟨by simpa [Metric.mem_sphere] using hη_norm p, hη_V p⟩
  obtain ⟨η_hat, ⟨hη_hat_mem, hη_hat_V⟩, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_sphere.tendsto_subseq hmem_sphere
  have hη_hat_norm : ‖η_hat‖ = 1 := by simpa [Metric.mem_sphere] using hη_hat_mem
  have hsupp : ∀ Δc ∈ reachableSet B J_min, ⟪η_hat, Δc⟫_ℝ ≤ ⟪η_hat, ΔcStar⟫_ℝ := by
    intro Δc hΔc
    rw [reachableSet_eq_smul_one hJ_pos.le] at hΔc
    obtain ⟨y, hy, rfl⟩ := hΔc
    have hle_p : ∀ p : ℕ,
        ⟪η_seq (φ p), ((1 - 1 / ((φ p : ℝ) + 2)) * J_min) • y⟫_ℝ ≤
          ⟪η_seq (φ p), ΔcStar⟫_ℝ := fun p ↦ by
      have hα_pos : 0 < 1 - 1 / ((φ p : ℝ) + 2) := by
        have hp : (1 : ℝ) < (φ p : ℝ) + 2 := by linarith
        have : 1 / ((φ p : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr hp
        linarith
      have hmem_p : ((1 - 1 / ((φ p : ℝ) + 2)) * J_min) • y ∈
          reachableSet B (J_min * (1 - 1 / ((φ p : ℝ) + 2))) := by
        rw [reachableSet_eq_smul_one (mul_nonneg hJ_pos.le hα_pos.le), mul_comm]
        exact ⟨y, hy, rfl⟩
      exact (hη_lt (φ p) _ hmem_p).le
    have hα_lim : Filter.Tendsto (fun p : ℕ ↦ 1 - 1 / ((φ p : ℝ) + 2)) Filter.atTop (nhds 1) := by
      have hφ_atTop : Filter.Tendsto (fun p : ℕ ↦ (φ p : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      have hden : Filter.Tendsto (fun p : ℕ ↦ (φ p : ℝ) + 2) Filter.atTop Filter.atTop :=
        hφ_atTop.atTop_add tendsto_const_nhds
      have hinv : Filter.Tendsto (fun p : ℕ ↦ 1 / ((φ p : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub hinv
    have hlhs : Filter.Tendsto
        (fun p : ℕ ↦ ⟪η_seq (φ p), ((1 - 1 / ((φ p : ℝ) + 2)) * J_min) • y⟫_ℝ)
        Filter.atTop (nhds ⟪η_hat, J_min • y⟫_ℝ) := by
      have hvec : Filter.Tendsto (fun p : ℕ ↦ ((1 - 1 / ((φ p : ℝ) + 2)) * J_min) • y)
          Filter.atTop (nhds (J_min • y)) := by
        simpa using (hα_lim.mul_const J_min).smul_const y
      exact hφ_lim.inner hvec
    have hrhs : Filter.Tendsto (fun p : ℕ ↦ ⟪η_seq (φ p), ΔcStar⟫_ℝ)
        Filter.atTop (nhds ⟪η_hat, ΔcStar⟫_ℝ) :=
      hφ_lim.inner tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hle_p)
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(B i).adjoint η_hat‖)
  have hM_pos : 0 < M := by
    by_contra hM_le
    push Not at hM_le
    have hM_nonneg : 0 ≤ M :=
      (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖(B i).adjoint η_hat‖)
        (Finset.mem_univ (Classical.arbitrary (Fin k))))
    have hM_zero : M = 0 := le_antisymm hM_le hM_nonneg
    have hadj0 : ∀ i, (B i).adjoint η_hat = 0 := fun i ↦ norm_eq_zero.mp <|
      le_antisymm ((Finset.le_sup' (fun j ↦ ‖(B j).adjoint η_hat‖) (Finset.mem_univ i)).trans
        hM_zero.le) (norm_nonneg _)
    have hperp : η_hat ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hle_supp : V ≤ LinearMap.ker
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) η_hat).toLinearMap := by
        refine iSup_le fun i y hy ↦ ?_
        rcases hy with ⟨u, rfl⟩
        change ⟪η_hat, B i u⟫_ℝ = 0
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj0 i, inner_zero_left]
      have hker : v ∈
          LinearMap.ker (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) η_hat).toLinearMap :=
        hle_supp hv
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        InnerProductSpace.toDual_apply_apply, real_inner_comm] at hker
      exact hker
    have hself0 : ⟪η_hat, η_hat⟫_ℝ = 0 := hperp η_hat hη_hat_V
    have hnorm0 : ‖η_hat‖ = 0 := by
      rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff] at hself0
    linarith
  have hM_mul : M * J_min = ⟪η_hat, ΔcStar⟫_ℝ := by
    obtain ⟨Δv_opt, hΔv_le, hΔv_sum⟩ := hmem
    have hle1 : ⟪η_hat, ΔcStar⟫_ℝ ≤ M * J_min := by
      calc
        ⟪η_hat, ΔcStar⟫_ℝ ≤ M * totalDeltaV Δv_opt :=
          inner_le_max_adjoint_mul_totalDeltaV η_hat Δv_opt hΔv_sum
        _ ≤ M * J_min := mul_le_mul_of_nonneg_left hΔv_le hM_pos.le
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ ‖(B i).adjoint η_hat‖)
    let u₀ : EuclideanSpace ℝ (Fin m) := (B i₀).adjoint η_hat
    have hu₀_norm : ‖u₀‖ = M := hi₀_eq.symm
    let Δv_test : Fin k → EuclideanSpace ℝ (Fin m) :=
      fun i ↦ if i = i₀ then (J_min / M) • u₀ else 0
    have hΔv_test_mem : ∑ i, B i (Δv_test i) ∈ reachableSet B J_min := by
      refine ⟨Δv_test, ?_, rfl⟩
      rw [mem_admissibleImpulses_iff, totalDeltaV_def]
      have hnorm_sum : ∑ i, ‖Δv_test i‖ = ‖(J_min / M) • u₀‖ := by
        classical
        have hsum_single : ∑ i, ‖Δv_test i‖ = ‖Δv_test i₀‖ :=
          Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [Δv_test, hne])
            (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
        rw [hsum_single]
        simp [Δv_test]
      rw [hnorm_sum, norm_smul, Real.norm_of_nonneg (div_nonneg hJ_pos.le hM_pos.le), hu₀_norm,
        div_mul_cancel₀ _ hM_pos.ne']
    have hge1 : M * J_min ≤ ⟪η_hat, ΔcStar⟫_ℝ := by
      have h1 := hsupp _ hΔv_test_mem
      have hsum_eq : ∑ i, B i (Δv_test i) = (J_min / M) • B i₀ u₀ := by
        classical
        have hsum_single : ∑ i, B i (Δv_test i) = B i₀ (Δv_test i₀) :=
          Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [Δv_test, hne])
            (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
        rw [hsum_single]
        simp [Δv_test, map_smul]
      rw [hsum_eq, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left] at h1
      have hinner_u₀ : ⟪u₀, u₀⟫_ℝ = M ^ 2 := by
        rw [real_inner_self_eq_norm_sq, hu₀_norm]
      change (J_min / M) * ⟪u₀, u₀⟫_ℝ ≤ ⟪η_hat, ΔcStar⟫_ℝ at h1
      rw [hinner_u₀] at h1
      have hcalc : (J_min / M) * M ^ 2 = M * J_min := by field_simp [hM_pos.ne']
      linarith
    exact le_antisymm hge1 hle1
  refine ⟨η_hat, hη_hat_norm, hsupp, hM_pos, ?_⟩
  rw [← hM_mul, mul_div_cancel_left₀ _ hM_pos.ne']

/-- **Primer-vector complementary slackness.** For any SOCP-feasible dual multiplier `ηStar`
(`‖(B i)† ηStar‖ ≤ 1`) achieving zero duality gap `⟪ηStar, ΔcStar⟫_ℝ = totalDeltaV Δv` on a
maneuver sequence `Δv` reaching `ΔcStar`, every active impulse `Δv i ≠ 0` satisfies
`‖(B i)† ηStar‖ = 1` and aligns positively with the primer vector: `Δv i = ‖Δv i‖ • (B i)† ηStar`.
-/
theorem primer_vector_complementary_slackness {ηStar ΔcStar : EuclideanSpace ℝ (Fin n)}
    (hfeas : ∀ i, ‖(B i).adjoint ηStar‖ ≤ 1) {Δv : Fin k → EuclideanSpace ℝ (Fin m)}
    (hreach : ∑ i, B i (Δv i) = ΔcStar) (hgap : ⟪ηStar, ΔcStar⟫_ℝ = totalDeltaV Δv)
    {i : Fin k} (hne : Δv i ≠ 0) :
    ‖(B i).adjoint ηStar‖ = 1 ∧ Δv i = ‖Δv i‖ • (B i).adjoint ηStar := by
  have hterm_le : ∀ j, ⟪(B j).adjoint ηStar, Δv j⟫_ℝ ≤ ‖Δv j‖ := fun j ↦ by
    calc
      ⟪(B j).adjoint ηStar, Δv j⟫_ℝ ≤ ‖(B j).adjoint ηStar‖ * ‖Δv j‖ :=
        real_inner_le_norm ((B j).adjoint ηStar) (Δv j)
      _ ≤ 1 * ‖Δv j‖ := mul_le_mul_of_nonneg_right (hfeas j) (norm_nonneg _)
      _ = ‖Δv j‖ := one_mul _
  have hsum_eq : ∑ j, ⟪(B j).adjoint ηStar, Δv j⟫_ℝ = ∑ j, ‖Δv j‖ := by
    calc
      ∑ j, ⟪(B j).adjoint ηStar, Δv j⟫_ℝ = ∑ j, ⟪ηStar, B j (Δv j)⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ ContinuousLinearMap.adjoint_inner_left (B j) (Δv j) ηStar
      _ = ⟪ηStar, ΔcStar⟫_ℝ := by rw [← hreach, inner_sum]
      _ = ∑ j, ‖Δv j‖ := hgap
  have hterm_eq : ⟪(B i).adjoint ηStar, Δv i⟫_ℝ = ‖Δv i‖ := by
    have hdiff_zero : ∑ j ∈ Finset.univ, (‖Δv j‖ - ⟪(B j).adjoint ηStar, Δv j⟫_ℝ) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ ‖Δv j‖ - ⟪(B j).adjoint ηStar, Δv j⟫_ℝ :=
      fun j _ ↦ sub_nonneg.mpr (hterm_le j)
    have hi0 := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hdiff_zero i (Finset.mem_univ i)
    linarith
  have hnorm_pos : 0 < ‖Δv i‖ := norm_pos_iff.mpr hne
  have hadj_norm : ‖(B i).adjoint ηStar‖ = 1 := by
    refine le_antisymm (hfeas i) ?_
    have hcs : ‖Δv i‖ ≤ ‖(B i).adjoint ηStar‖ * ‖Δv i‖ := by
      calc
        ‖Δv i‖ = ⟪(B i).adjoint ηStar, Δv i⟫_ℝ := hterm_eq.symm
        _ ≤ ‖(B i).adjoint ηStar‖ * ‖Δv i‖ := real_inner_le_norm _ _
    exact (le_mul_iff_one_le_left hnorm_pos).mp hcs
  have halign : Δv i = ‖Δv i‖ • (B i).adjoint ηStar := by
    have hinner_eq : ⟪(B i).adjoint ηStar, Δv i⟫_ℝ = ‖(B i).adjoint ηStar‖ * ‖Δv i‖ := by
      rw [hterm_eq, hadj_norm, one_mul]
    simpa [hadj_norm, one_smul] using (inner_eq_norm_mul_iff_real.mp hinner_eq).symm
  exact ⟨hadj_norm, halign⟩

/-- **Carathéodory maneuver cardinality bound (`N ≤ n`).** Any target modal variation `ΔcStar`
with strictly positive minimum delta-V `J_min` in `ℝ^n` can be achieved by an optimal impulsive
maneuver sequence `Δv` of total delta-V `J_min` having at most `n` nonzero impulses. -/
theorem exists_impulses_card_le_dim_of_minCost [Nonempty (Fin k)] {J_min : ℝ}
    {ΔcStar : EuclideanSpace ℝ (Fin n)} (hJ_pos : 0 < J_min)
    (hmem : ΔcStar ∈ reachableSet B J_min)
    (hmin : ∀ J < J_min, ΔcStar ∉ reachableSet B J) :
    ∃ Δv : Fin k → EuclideanSpace ℝ (Fin m),
      ∑ i, B i (Δv i) = ΔcStar ∧
      totalDeltaV Δv = J_min ∧
      ({i : Fin k | Δv i ≠ 0} : Finset (Fin k)).card ≤ n := by
  classical
  obtain ⟨η_hat, -, -, hM_pos, hJ_eq⟩ := exists_unit_normal_minDeltaV_eq hJ_pos hmem hmin
  set M := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖(B i).adjoint η_hat‖
  let ηStar : EuclideanSpace ℝ (Fin n) := M⁻¹ • η_hat
  have hηStar_ne : ηStar ≠ 0 := by
    intro h0
    have h1 : ‖ηStar‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hM_pos.le] at h1
    have hηn : ‖η_hat‖ = 0 := by
      rcases mul_eq_zero.mp h1 with hM0 | hη0
      · exact False.elim (hM_pos.ne' (inv_eq_zero.mp hM0))
      · exact hη0
    have hinner_pos : 0 < ⟪η_hat, ΔcStar⟫_ℝ := by
      have hmul : ⟪η_hat, ΔcStar⟫_ℝ = J_min * M := by
        rw [hJ_eq, div_mul_cancel₀ _ hM_pos.ne']
      nlinarith
    have h0' : ⟪η_hat, ΔcStar⟫_ℝ = 0 := by
      have : η_hat = 0 := norm_eq_zero.mp hηn
      rw [this, inner_zero_left]
    linarith
  have hfeas : ∀ i, ‖(B i).adjoint ηStar‖ ≤ 1 := fun i ↦ by
    dsimp only [ηStar]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    calc
      M⁻¹ * ‖(B i).adjoint η_hat‖ ≤ M⁻¹ * M :=
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j ↦ ‖(B j).adjoint η_hat‖) (Finset.mem_univ i))
          (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hinner_star : ⟪ηStar, ΔcStar⟫_ℝ = J_min := by
    dsimp only [ηStar]
    rw [inner_smul_left, conj_trivial, hJ_eq]
    field_simp [hM_pos.ne']
  obtain ⟨Δv₀, hΔv₀_le, hΔv₀_reach⟩ := hmem
  have hΔv₀_cost : totalDeltaV Δv₀ = J_min :=
    le_antisymm hΔv₀_le (hinner_star ▸ socp_weak_duality ηStar hfeas Δv₀ hΔv₀_reach)
  let I_act : Finset (Fin k) := Finset.univ.filter fun i ↦ Δv₀ i ≠ 0
  have hcs_i : ∀ i ∈ I_act,
      ‖(B i).adjoint ηStar‖ = 1 ∧ Δv₀ i = ‖Δv₀ i‖ • (B i).adjoint ηStar := fun i hi ↦
    primer_vector_complementary_slackness hfeas hΔv₀_reach
      (hinner_star.trans hΔv₀_cost.symm) (Finset.mem_filter.mp hi).2
  let g : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ J_min • B i ((B i).adjoint ηStar)
  have hΔcStar_hull : ΔcStar ∈ convexHull ℝ (g '' (I_act : Set (Fin k))) := by
    have hfilt0 : ∀ i ∈ Finset.univ, i ∉ I_act → Δv₀ i = 0 := fun i _ hi ↦ by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hsum_act : ∑ i ∈ I_act, (‖Δv₀ i‖ / J_min) • g i = ΔcStar := by
      have hterms : ∀ i ∈ I_act, (‖Δv₀ i‖ / J_min) • g i = B i (Δv₀ i) := fun i hi ↦ by
        dsimp only [g]
        rw [smul_smul, div_mul_cancel₀ _ hJ_pos.ne', ← map_smul, ← (hcs_i i hi).2]
      rw [Finset.sum_congr rfl hterms, ← hΔv₀_reach]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi₁ hi₂ ↦ by
        simp [hfilt0 i hi₁ hi₂]
    have hsum_w : ∑ i ∈ I_act, ‖Δv₀ i‖ / J_min = 1 := by
      rw [← Finset.sum_div]
      have hdv_act : ∑ i ∈ I_act, ‖Δv₀ i‖ = J_min := by
        rw [← hΔv₀_cost, totalDeltaV_def]
        exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi₁ hi₂ ↦ by
          simp [hfilt0 i hi₁ hi₂]
      rw [hdv_act, div_self hJ_pos.ne']
    have hhw : ∀ i ∈ I_act, 0 ≤ ‖Δv₀ i‖ / J_min := fun i _ ↦
      div_nonneg (norm_nonneg _) hJ_pos.le
    have hcm : I_act.centerMass (fun i ↦ ‖Δv₀ i‖ / J_min) g = ΔcStar := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_w]; exact hsum_act
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull I_act hhw (by rw [hsum_w]; exact zero_lt_one)
      fun i hi ↦ Set.mem_image_of_mem g hi
  rw [convexHull_eq_union] at hΔcStar_hull
  simp only [Set.mem_iUnion, exists_prop] at hΔcStar_hull
  obtain ⟨T, hT_sub, hT_aff, hΔcStar_T⟩ := hΔcStar_hull
  rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hΔcStar_T
  obtain ⟨wT, hwT_nonneg, hwT_sum, hwT_cm⟩ := hΔcStar_T
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
    subst hT_empty; simp at hwT_sum
  obtain ⟨y₀, hy₀⟩ := hT_ne
  have hg_inner : ∀ y ∈ T, ⟪ηStar, y⟫_ℝ = J_min := fun y hy ↦ by
    obtain ⟨i, hi, rfl⟩ := hT_sub hy
    dsimp only [g]
    rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      (hcs_i i hi).1]
    ring
  have hvecSpan_le : vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin n))) ≤
      (ℝ ∙ ηStar)ᗮ := by
    have hrange_eq : Set.range ((↑) : T → EuclideanSpace ℝ (Fin n)) = (T : Set _) :=
      Subtype.range_coe
    rw [hrange_eq, vectorSpan_eq_span_vsub_set_right_ne ℝ (Finset.mem_coe.mpr hy₀)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
    change y -ᵥ y₀ ∈ (ℝ ∙ ηStar)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, inner_sub_right,
      hg_inner y hy, hg_inner y₀ hy₀, sub_self]
  have hcard_le : T.card ≤ n := by
    have hfinrank_orth : Module.finrank ℝ (ℝ ∙ ηStar)ᗮ + 1 = n := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ηStar)
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hηStar_ne] at h1
      omega
    have h1 : Fintype.card T ≤
        Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin n)))) + 1 :=
      hT_aff.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → EuclideanSpace ℝ (Fin n)))) ≤
        Module.finrank ℝ (ℝ ∙ ηStar)ᗮ := Submodule.finrank_mono hvecSpan_le
    omega
  choose idx hidx_mem hidx_eq using fun y (hy : y ∈ T) ↦ hT_sub hy
  let Δv : Fin k → EuclideanSpace ℝ (Fin m) := fun i ↦
    (∑ y ∈ T.attach, if idx y.1 y.2 = i then J_min * wT y.1 else 0) • (B i).adjoint ηStar
  have hΔv_support : ({i : Fin k | Δv i ≠ 0} : Finset (Fin k)) ⊆
      Finset.image (fun y : T ↦ idx y.1 y.2) Finset.univ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnot
    have hzero_coeff : (∑ y ∈ T.attach, if idx y.1 y.2 = i then J_min * wT y.1 else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        have hne : idx y.1 y.2 ≠ i := fun h ↦ hnot (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, h⟩)
        simp [hne]
    exact hi (by simp [Δv, hzero_coeff])
  have hcard_supp : ({i : Fin k | Δv i ≠ 0} : Finset (Fin k)).card ≤ n := by
    have hle1 := Finset.card_le_card hΔv_support
    have hle2 : (Finset.image (fun y : T ↦ idx y.1 y.2) Finset.univ).card ≤ T.card := by
      calc
        (Finset.image (fun y : T ↦ idx y.1 y.2) Finset.univ).card ≤
            (Finset.univ : Finset T).card := Finset.card_image_le
        _ = T.card := by simp
    exact (hle1.trans hle2).trans hcard_le
  have hreach : ∑ i, B i (Δv i) = ΔcStar := by
    have hsum_swap : ∑ i : Fin k, B i (Δv i) = ∑ y ∈ T.attach, wT y.1 • y.1 := by
      calc
        ∑ i : Fin k, B i (Δv i) =
            ∑ i : Fin k, (∑ y ∈ T.attach, if idx y.1 y.2 = i then wT y.1 else 0) • g i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [Δv, g]
          rw [map_smul, smul_smul]; congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
        _ = ∑ i : Fin k, ∑ y ∈ T.attach, (if idx y.1 y.2 = i then wT y.1 else 0) • g i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul
        _ = ∑ y ∈ T.attach, ∑ i : Fin k, (if idx y.1 y.2 = i then wT y.1 else 0) • g i :=
          Finset.sum_comm
        _ = ∑ y ∈ T.attach, wT y.1 • y.1 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hite : ∀ i : Fin k, (if idx y.1 y.2 = i then wT y.1 else 0) • g i =
              if i = idx y.1 y.2 then wT y.1 • g (idx y.1 y.2) else 0 := fun i ↦ by
            by_cases h : i = idx y.1 y.2
            · subst h; simp
            · simp [h, Ne.symm h]
          simp [hite, hidx_eq y.1 y.2]
    rw [hsum_swap, Finset.sum_attach T (fun y ↦ wT y • y)]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwT_sum] at hwT_cm
    exact hwT_cm
  have hcost : totalDeltaV Δv = J_min := by
    rw [totalDeltaV_def]
    have hnorm_i : ∀ i, ‖Δv i‖ =
        ∑ y ∈ T.attach, if idx y.1 y.2 = i then J_min * wT y.1 else 0 := fun i ↦ by
      by_cases hi : ∃ y : T, idx y.1 y.2 = i
      · obtain ⟨y₁, hy₁⟩ := hi
        have hnn : 0 ≤ ∑ y ∈ T.attach, if idx y.1 y.2 = i then J_min * wT y.1 else 0 :=
          Finset.sum_nonneg fun y _ ↦ by
            split_ifs
            · exact mul_nonneg hJ_pos.le (hwT_nonneg y.1 y.2)
            · exact le_rfl
        dsimp only [Δv]
        rw [norm_smul, Real.norm_of_nonneg hnn, (hcs_i i (hy₁ ▸ hidx_mem y₁.1 y₁.2)).1, mul_one]
      · push Not at hi
        have h0 : (∑ y ∈ T.attach, if idx y.1 y.2 = i then J_min * wT y.1 else 0) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by simp [hi y]
        dsimp only [Δv]; rw [h0, zero_smul, norm_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hnorm_i i, Finset.sum_comm]
    calc
      ∑ y ∈ T.attach, ∑ i : Fin k, (if idx y.1 y.2 = i then J_min * wT y.1 else 0) =
          ∑ y ∈ T.attach, J_min * wT y.1 := Finset.sum_congr rfl fun y _ ↦ by simp
      _ = J_min * ∑ y ∈ T, wT y := by
        rw [Finset.sum_attach T (fun y ↦ J_min * wT y), Finset.mul_sum]
      _ = J_min := by rw [hwT_sum, mul_one]
  exact ⟨Δv, hreach, hcost, hcard_supp⟩

/-- **Equivalence of two-burn modal and two-burn STM solutions.** For invertible `Ψ(t₁)` and
`Ψ(t₂)` with state transition matrix `Φ(t₂, t₁) = Ψ(t₂) * Ψ(t₁)⁻¹`, a two-burn modal update from
`c₀` to `cStar` using `B_c(tᵢ) = Ψ(tᵢ)⁻¹ * B_x` holds if and only if the mapped terminal state
`Ψ(t₂) cStar` equals the STM-propagated post-burn-1 state plus the second burn impulse
`Φ(t₂, t₁) (Ψ(t₁) c₀ + B_x Δv₁) + B_x Δv₂`. -/
theorem two_burn_modal_iff_stm {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (Ψ : ℝ → Matrix n n ℝ) (B_x : Matrix n m ℝ) {t₁ t₂ : ℝ}
    (hΨ₁ : IsUnit (Ψ t₁)) (hΨ₂ : IsUnit (Ψ t₂))
    (c₀ cStar : n → ℝ) (Δv₁ Δv₂ : m → ℝ) :
    cStar = c₀ + ((Ψ t₁)⁻¹ * B_x) *ᵥ Δv₁ + ((Ψ t₂)⁻¹ * B_x) *ᵥ Δv₂ ↔
      Ψ t₂ *ᵥ cStar =
        (Ψ t₂ * (Ψ t₁)⁻¹) *ᵥ (Ψ t₁ *ᵥ c₀ + B_x *ᵥ Δv₁) + B_x *ᵥ Δv₂ := by
  have hinv₁ : (Ψ t₁)⁻¹ * Ψ t₁ = 1 :=
    Matrix.nonsing_inv_mul (Ψ t₁) ((Matrix.isUnit_iff_isUnit_det _).mp hΨ₁)
  have hmul₂ : Ψ t₂ * (Ψ t₂)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (Ψ t₂) ((Matrix.isUnit_iff_isUnit_det _).mp hΨ₂)
  have hinv₂ : (Ψ t₂)⁻¹ * Ψ t₂ = 1 :=
    Matrix.nonsing_inv_mul (Ψ t₂) ((Matrix.isUnit_iff_isUnit_det _).mp hΨ₂)
  have hstm : (Ψ t₂ * (Ψ t₁)⁻¹) *ᵥ (Ψ t₁ *ᵥ c₀ + B_x *ᵥ Δv₁) + B_x *ᵥ Δv₂ =
      Ψ t₂ *ᵥ (c₀ + ((Ψ t₁)⁻¹ * B_x) *ᵥ Δv₁ + ((Ψ t₂)⁻¹ * B_x) *ᵥ Δv₂) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv₁, Matrix.mul_one]
    have h1 : (Ψ t₂ * (Ψ t₁)⁻¹) *ᵥ (B_x *ᵥ Δv₁) = Ψ t₂ *ᵥ (((Ψ t₁)⁻¹ * B_x) *ᵥ Δv₁) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : B_x *ᵥ Δv₂ = Ψ t₂ *ᵥ (((Ψ t₂)⁻¹ * B_x) *ᵥ Δv₂) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul₂, Matrix.one_mul]
    rw [h1, h2]
  rw [hstm]
  constructor
  · intro h
    rw [h]
  · intro h
    calc
      cStar = (1 : Matrix n n ℝ) *ᵥ cStar := (Matrix.one_mulVec _).symm
      _ = ((Ψ t₂)⁻¹ * Ψ t₂) *ᵥ cStar := by rw [hinv₂]
      _ = (Ψ t₂)⁻¹ *ᵥ (Ψ t₂ *ᵥ cStar) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Ψ t₂)⁻¹ *ᵥ (Ψ t₂ *ᵥ (c₀ + ((Ψ t₁)⁻¹ * B_x) *ᵥ Δv₁ + ((Ψ t₂)⁻¹ * B_x) *ᵥ Δv₂)) := by
        rw [h]
      _ = ((Ψ t₂)⁻¹ * Ψ t₂) *ᵥ (c₀ + ((Ψ t₁)⁻¹ * B_x) *ᵥ Δv₁ + ((Ψ t₂)⁻¹ * B_x) *ᵥ Δv₂) :=
        Matrix.mulVec_mulVec _ _ _
      _ = c₀ + ((Ψ t₁)⁻¹ * B_x) *ᵥ Δv₁ + ((Ψ t₂)⁻¹ * B_x) *ᵥ Δv₂ := by
        rw [hinv₂, Matrix.one_mulVec]

end SOCPDuality

/-! ### Concrete Solved `Fin 2` Impulsive SOCP Witness -/

section Witness

/-- **Concrete solved `Fin 2` impulsive SOCP witness.** With two burn opportunities
`B 0 = diag(1, 0)` and `B 1 = diag(0, 1)` on `ℝ²` and target variation `ΔcStar = (3, 4)`, the
minimum delta-V is `J_min = 7`, attained by unit supporting normal `η_hat = (1 / √2, 1 / √2)` with
dual-SOCP multiplier `ηStar = (1, 1)`, primer-vector alignment `u_hat 0 = (1, 0)` and
`u_hat 1 = (0, 1)`, and active impulse count `2 ≤ 2`. -/
theorem impulsiveSOCP_fin2_solved_witness :
    let B : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ if i = 0
        then matrixToEuclideanCLM (Matrix.diagonal ![1, 0])
        else matrixToEuclideanCLM (Matrix.diagonal ![0, 1])
    let ΔcStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let ηStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let η_hat : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • ηStar
    ∃ ΔvStar : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ΔcStar ∈ reachableSet B 7 ∧
      (∀ J < 7, ΔcStar ∉ reachableSet B J) ∧
      ‖η_hat‖ = 1 ∧
      7 = ⟪η_hat, ΔcStar⟫_ℝ /
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(B i).adjoint η_hat‖) ∧
      ∑ i, B i (ΔvStar i) = ΔcStar ∧
      totalDeltaV ΔvStar = 7 ∧
      (∀ i, ΔvStar i ≠ 0 → ‖(B i).adjoint ηStar‖ = 1 ∧
        ΔvStar i = ‖ΔvStar i‖ • (B i).adjoint ηStar) ∧
      ({i : Fin 2 | ΔvStar i ≠ 0} : Finset (Fin 2)).card ≤ 2 := by
  intro B ΔcStar ηStar η_hat
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let dv : Fin 2 → ℝ := ![3, 4]
  have hB0 : B 0 = matrixToEuclideanCLM (Matrix.diagonal ![1, 0]) := rfl
  have hB1 : B 1 = matrixToEuclideanCLM (Matrix.diagonal ![0, 1]) := by simp [B]
  have hadj0 : (B 0).adjoint ηStar = e₀ := by
    ext j
    fin_cases j <;> simp [hB0, adjoint_matrixToEuclideanCLM, ηStar, e₀, Matrix.mulVec_diagonal]
  have hadj1 : (B 1).adjoint ηStar = e₁ := by
    ext j
    fin_cases j <;> simp [hB1, adjoint_matrixToEuclideanCLM, ηStar, e₁, Matrix.mulVec_diagonal]
  have he0_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₁, Fin.sum_univ_two]
  have hfeas : ∀ i : Fin 2, ‖(B i).adjoint ηStar‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · change ‖(B 0).adjoint ηStar‖ ≤ 1; rw [hadj0, he0_norm]
    · change ‖(B 1).adjoint ηStar‖ ≤ 1; rw [hadj1, he1_norm]
  have hact : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ‖(B i).adjoint ηStar‖ = 1 := fun i _ ↦ by
    fin_cases i
    · change ‖(B 0).adjoint ηStar‖ = 1; rw [hadj0, he0_norm]
    · change ‖(B 1).adjoint ηStar‖ = 1; rw [hadj1, he1_norm]
  have hdv_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ dv i := fun i _ ↦ by
    fin_cases i <;> simp [dv]
  have hsolve : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      B i (dv i • (B i).adjoint ηStar) = ΔcStar := by
    rw [Fin.sum_univ_two, hadj0, hadj1]
    ext j
    fin_cases j <;> simp [hB0, hB1, dv, e₀, e₁, ΔcStar, Matrix.mulVec_diagonal]
  have halg := socp_algorithm_optimal (B := B) hfeas hact hdv_nonneg hsolve
  set ΔvStar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i ∈ (Finset.univ : Finset (Fin 2)) then dv i • (B i).adjoint ηStar else 0
  have hηStar_norm : ‖ηStar‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [ηStar, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one]
    norm_num
  have hηStar_ne : ηStar ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hηStar_norm
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    linarith
  have hη_hat_eq : η_hat = ‖ηStar‖⁻¹ • ηStar := by rw [hηStar_norm]
  have hsum_dv : ∑ i ∈ (Finset.univ : Finset (Fin 2)), dv i = 7 := by
    rw [Fin.sum_univ_two]
    norm_num [dv]
  have hcost : totalDeltaV ΔvStar = 7 := halg.2.1.trans hsum_dv
  have hreach : ∑ i, B i (ΔvStar i) = ΔcStar := halg.1
  have hmin : ∀ J < 7, ΔcStar ∉ reachableSet B J := by
    intro J hJ ⟨Δv, hΔv_le, hΔv_sum⟩
    have hle : 7 ≤ totalDeltaV Δv := hcost ▸ halg.2.2.2.1 Δv hΔv_sum
    have hleJ : totalDeltaV Δv ≤ J := hΔv_le
    linarith
  have hunit_alg := halg.2.2.2.2.2 hηStar_ne inferInstance Finset.univ_nonempty
  have hcs : ∀ i, ΔvStar i ≠ 0 → ‖(B i).adjoint ηStar‖ = 1 ∧
      ΔvStar i = ‖ΔvStar i‖ • (B i).adjoint ηStar := fun i hne ↦
    primer_vector_complementary_slackness hfeas hreach (halg.2.2.1.symm) hne
  have hcard : ({i : Fin 2 | ΔvStar i ≠ 0} : Finset (Fin 2)).card ≤ 2 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  refine ⟨ΔvStar, ⟨ΔvStar, hcost.le, hreach⟩, hmin, ?_, ?_, hreach, hcost, hcs, hcard⟩
  · simpa [hη_hat_eq] using hunit_alg.1
  · simpa [hη_hat_eq, hcost] using hunit_alg.2

end Witness

end ImpulsiveControl

end Papers.arxiv_2112_02678
