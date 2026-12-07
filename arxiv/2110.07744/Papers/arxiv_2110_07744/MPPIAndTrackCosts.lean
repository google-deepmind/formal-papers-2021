module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and Evangelos A. Theodorou,
"Constrained Covariance Steering Based Tube-MPPI",
arXiv:2110.07744 (v2), https://arxiv.org/abs/2110.07744.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_07744.ProblemStatement

/-!
# MPPI Control Update Law and Experimental Running Costs (`arXiv:2110.07744v2`, Sections III & VI)

This module formalizes the Model Predictive Path Integral (MPPI) importance-weighted control
update law, baseline-shifted Boltzmann weights, time-shift warm-start operator, and experimental
obstacle-avoidance and circular-track running cost functionals from Sections III (`mppi.tex`) and
VI (`experiments.tex`) of Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and
Evangelos A. Theodorou, *"Constrained Covariance Steering Based Tube-MPPI"*
(`arXiv:2110.07744v2`).

## Main declarations

- **MPPI importance-weighted control update**:
  - `mppiSampledControl`, `mppiSamplePathCost`, `mppiSamplePathCost_one`, `shiftControlSeq`,
    `mppiMinCost`, `mppiWeight`, `mppiNormalizer`, `mppiNormalizedWeight`, and `mppiControlUpdate`.
  - `mppiWeight_pos`, `mppiWeight_le_one`, `exists_mppiWeight_eq_one`, `one_le_mppiNormalizer`,
    `mppiNormalizer_pos`, `mppiNormalizer_le_card`, `mppiNormalizedWeight_pos`,
    `sum_mppiNormalizedWeight_eq_one`, `mppiControlUpdate_mem_convexHull`,
    `mppiControlUpdate_eq_unshifted_boltzmann`, `mppiControlUpdate_add_const`, and
    `mppiControlUpdate_sampled`.
- **Experimental obstacle-avoidance and circular-track cost functions**:
  - `hardObstacleRunningCost`, `hardObstacleRunningCost_nonneg`, and
    `hardObstacleRunningCost_eq_norm_sq_of_mem_safePositionRegion`.
  - `circularTrackSet`, `softTrackRunningCost`, `softTrackRunningCost_nonneg`,
    `softTrackRunningCost_eq_zero_iff`, and
    `inner_planarPosVec_planarVelVec_eq_zero_of_softTrackRunningCost_eq_zero`.
  - `hardTrackRunningCost`, `hardTrackRunningCost_nonneg`,
    `hardTrackRunningCost_of_mem_circularTrackSet`,
    `hardTrackRunningCost_of_notMem_circularTrackSet`, and
    `le_hardTrackRunningCost_of_notMem_circularTrackSet`.

## Source correspondence

- `mppi.tex` and `main-algorithm.tex`:
  `mppiSampledControl`, `mppiSamplePathCost`, `mppiMinCost`, `mppiWeight`, `mppiNormalizer`,
  `mppiNormalizedWeight`, `mppiControlUpdate`, and `shiftControlSeq`.
- `experiments.tex`
  (`\eqref{eq:qtracksoft}`, `\eqref{eq:qtrackhard}`):
  `hardObstacleRunningCost`, `circularTrackSet`, `softTrackRunningCost`, and
  `hardTrackRunningCost`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2110_07744

/-! ### MPPI Importance-Weighted Control Update -/

/-- Perturbed control sample $u_k^{(i)} = v_k + \epsilon_k^{(i)}$ around a mean control sequence
`v` with sampling noise `ε`. -/
def mppiSampledControl {ι nu : Type*} [Add nu] (v : ℕ → nu) (ε : ι → ℕ → nu)
    (i : ι) (k : ℕ) : nu :=
  v k + ε i k

/-- Unfolding identity for `mppiSampledControl`. -/
lemma mppiSampledControl_def {ι nu : Type*} [Add nu] (v : ℕ → nu) (ε : ι → ℕ → nu) :
    mppiSampledControl v ε = fun i k ↦ v k + ε i k :=
  rfl

/-- Pointwise evaluation of `mppiSampledControl`. -/
@[simp, grind =]
lemma mppiSampledControl_apply {ι nu : Type*} [Add nu] (v : ℕ → nu) (ε : ι → ℕ → nu)
    (i : ι) (k : ℕ) :
    mppiSampledControl v ε i k = v k + ε i k :=
  rfl

/-- Total path cost $C_i$ of the $i$-th MPPI rollout over horizon `T` with sampling variance
parameter `ν`. -/
noncomputable def mppiSamplePathCost {ι nx nu : Type*} [Fintype nu]
    (T : ℕ) (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (ν : ℝ)
    (v : ℕ → nu → ℝ) (x : ι → ℕ → nx → ℝ) (ε : ι → ℕ → nu → ℝ) (i : ι) : ℝ :=
  Φ (x i T) + ∑ k ∈ Finset.range T,
    (q (x i k) + (1 / 2 : ℝ) * (v k ⬝ᵥ (R k *ᵥ v k)) +
      (1 / 2 : ℝ) * (v k ⬝ᵥ (R k *ᵥ ε i k) + (1 - ν⁻¹) * (ε i k ⬝ᵥ (R k *ᵥ ε i k))))

/-- Unfolding identity for `mppiSamplePathCost`. -/
lemma mppiSamplePathCost_def {ι nx nu : Type*} [Fintype nu]
    (T : ℕ) (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ) (ν : ℝ)
    (v : ℕ → nu → ℝ) (x : ι → ℕ → nx → ℝ) (ε : ι → ℕ → nu → ℝ) (i : ι) :
    mppiSamplePathCost T Φ q R ν v x ε i =
      Φ (x i T) + ∑ k ∈ Finset.range T,
        (q (x i k) + (1 / 2 : ℝ) * (v k ⬝ᵥ (R k *ᵥ v k)) +
          (1 / 2 : ℝ) * (v k ⬝ᵥ (R k *ᵥ ε i k) + (1 - ν⁻¹) * (ε i k ⬝ᵥ (R k *ᵥ ε i k)))) :=
  rfl

/-- At unit sampling variance parameter $\nu = 1$, the quadratic perturbation term
$(1 - \nu^{-1}) (\epsilon_k^{(i)})^{\mathrm{T}} R_k \epsilon_k^{(i)}$ in `mppiSamplePathCost`
vanishes identically. -/
@[simp]
theorem mppiSamplePathCost_one {ι nx nu : Type*} [Fintype nu]
    (T : ℕ) (Φ : (nx → ℝ) → ℝ) (q : (nx → ℝ) → ℝ) (R : ℕ → Matrix nu nu ℝ)
    (v : ℕ → nu → ℝ) (x : ι → ℕ → nx → ℝ) (ε : ι → ℕ → nu → ℝ) (i : ι) :
    mppiSamplePathCost T Φ q R 1 v x ε i =
      Φ (x i T) + ∑ k ∈ Finset.range T,
        (q (x i k) + (1 / 2 : ℝ) * (v k ⬝ᵥ (R k *ᵥ v k)) +
          (1 / 2 : ℝ) * (v k ⬝ᵥ (R k *ᵥ ε i k))) := by
  simp [mppiSamplePathCost]

/-- Shift-warm-start operator shifting a control sequence forward by one step within horizon `T`
and padding stages $k + 1 \ge T$ with `uDefault`. -/
def shiftControlSeq {U : Type*} (uDefault : U) (T : ℕ) (u : ℕ → U) (k : ℕ) : U :=
  if k + 1 < T then u (k + 1) else uDefault

/-- Unfolding identity for `shiftControlSeq`. -/
lemma shiftControlSeq_def {U : Type*} (uDefault : U) (T : ℕ) (u : ℕ → U) (k : ℕ) :
    shiftControlSeq uDefault T u k = if k + 1 < T then u (k + 1) else uDefault :=
  rfl

/-- Interior evaluation of `shiftControlSeq` for `k + 1 < T`. -/
@[simp]
lemma shiftControlSeq_of_lt {U : Type*} (uDefault : U) {T k : ℕ} (u : ℕ → U) (h : k + 1 < T) :
    shiftControlSeq uDefault T u k = u (k + 1) := by
  simp [shiftControlSeq, h]

/-- Boundary evaluation of `shiftControlSeq` for `T ≤ k + 1`. -/
@[simp]
lemma shiftControlSeq_of_le {U : Type*} (uDefault : U) {T k : ℕ} (u : ℕ → U) (h : T ≤ k + 1) :
    shiftControlSeq uDefault T u k = uDefault := by
  simp [shiftControlSeq, Nat.not_lt.mpr h]

section MPPIWeights

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Minimum sample cost $\beta = \min_{i \in \iota} C_i$ across a nonempty finite ensemble of
rollouts. -/
noncomputable def mppiMinCost (C : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty C

/-- Unfolding identity for `mppiMinCost`. -/
lemma mppiMinCost_def (C : ι → ℝ) :
    mppiMinCost C = Finset.univ.inf' Finset.univ_nonempty C :=
  rfl

/-- The minimum sample cost `mppiMinCost C` lower-bounds every individual sample cost `C i`. -/
theorem mppiMinCost_le (C : ι → ℝ) (i : ι) :
    mppiMinCost C ≤ C i :=
  Finset.inf'_le C (Finset.mem_univ i)

/-- Some sample index attains the minimum cost `mppiMinCost C`. -/
theorem exists_eq_mppiMinCost (C : ι → ℝ) :
    ∃ i : ι, C i = mppiMinCost C := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty C
  exact ⟨i, hi.symm⟩

/-- Lower-bound characterization of `mppiMinCost`. -/
@[simp]
lemma le_mppiMinCost_iff {C : ι → ℝ} {b : ℝ} :
    b ≤ mppiMinCost C ↔ ∀ i, b ≤ C i := by
  simp [mppiMinCost_def]

/-- Translation equivariance of `mppiMinCost`. -/
@[simp]
lemma mppiMinCost_add_const (C : ι → ℝ) (c : ℝ) :
    mppiMinCost (fun i ↦ C i + c) = mppiMinCost C + c := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_mppiMinCost C
    calc
      mppiMinCost (fun j ↦ C j + c) ≤ C i + c := mppiMinCost_le (fun j ↦ C j + c) i
      _ = mppiMinCost C + c := by rw [hi]
  · rw [le_mppiMinCost_iff]
    intro i
    exact add_le_add_left (mppiMinCost_le C i) c

/-- Baseline-shifted Boltzmann sample weight
$\omega_i = \exp(-(C_i - \beta) / \lambda)$ with $\beta = \min_j C_j$. -/
noncomputable def mppiWeight (lam : ℝ) (C : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (-(C i - mppiMinCost C) / lam)

/-- Unfolding identity for `mppiWeight`. -/
lemma mppiWeight_def (lam : ℝ) (C : ι → ℝ) (i : ι) :
    mppiWeight lam C i = Real.exp (-(C i - mppiMinCost C) / lam) :=
  rfl

/-- Unnormalized partition sum $\eta = \sum_i \omega_i$ of the MPPI sample weights. -/
noncomputable def mppiNormalizer (lam : ℝ) (C : ι → ℝ) : ℝ :=
  ∑ i : ι, mppiWeight lam C i

/-- Unfolding identity for `mppiNormalizer`. -/
lemma mppiNormalizer_def (lam : ℝ) (C : ι → ℝ) :
    mppiNormalizer lam C = ∑ i : ι, mppiWeight lam C i :=
  rfl

/-- Normalized MPPI importance weight $\omega_i / \eta$. -/
noncomputable def mppiNormalizedWeight (lam : ℝ) (C : ι → ℝ) (i : ι) : ℝ :=
  mppiWeight lam C i / mppiNormalizer lam C

/-- Unfolding identity for `mppiNormalizedWeight`. -/
lemma mppiNormalizedWeight_def (lam : ℝ) (C : ι → ℝ) (i : ι) :
    mppiNormalizedWeight lam C i = mppiWeight lam C i / mppiNormalizer lam C :=
  rfl

/-- Every unnormalized MPPI weight $\omega_i$ is strictly positive. -/
theorem mppiWeight_pos (lam : ℝ) (C : ι → ℝ) (i : ι) :
    0 < mppiWeight lam C i :=
  Real.exp_pos _

/-- For positive temperature $\lambda > 0$, every baseline-shifted MPPI weight satisfies
$\omega_i \le 1$. -/
theorem mppiWeight_le_one {lam : ℝ} (hlam : 0 < lam) (C : ι → ℝ) (i : ι) :
    mppiWeight lam C i ≤ 1 := by
  rw [mppiWeight_def, Real.exp_le_one_iff]
  have hdiff : 0 ≤ C i - mppiMinCost C := sub_nonneg.mpr (mppiMinCost_le C i)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdiff) hlam.le

/-- At least one sample attains unit unnormalized MPPI weight $\omega_i = 1$. -/
theorem exists_mppiWeight_eq_one (lam : ℝ) (C : ι → ℝ) :
    ∃ i : ι, mppiWeight lam C i = 1 := by
  obtain ⟨i, hi⟩ := exists_eq_mppiMinCost C
  refine ⟨i, ?_⟩
  simp [mppiWeight_def, hi]

/-- Shifting all sample costs by a constant leaves `mppiWeight` invariant. -/
@[simp]
lemma mppiWeight_add_const (lam : ℝ) (C : ι → ℝ) (c : ℝ) (i : ι) :
    mppiWeight lam (fun j ↦ C j + c) i = mppiWeight lam C i := by
  simp [mppiWeight_def, add_sub_add_right_eq_sub]

/-- Because at least one sample attains $\omega_i = 1$ and all weights are nonnegative, the MPPI
normalizer satisfies $1 \le \eta$. -/
theorem one_le_mppiNormalizer (lam : ℝ) (C : ι → ℝ) :
    1 ≤ mppiNormalizer lam C := by
  obtain ⟨i, hi⟩ := exists_mppiWeight_eq_one lam C
  rw [← hi, mppiNormalizer_def]
  exact Finset.single_le_sum (fun j _ ↦ (mppiWeight_pos lam C j).le) (Finset.mem_univ i)

/-- The MPPI normalizer $\eta$ is strictly positive. -/
theorem mppiNormalizer_pos (lam : ℝ) (C : ι → ℝ) :
    0 < mppiNormalizer lam C :=
  lt_of_lt_of_le zero_lt_one (one_le_mppiNormalizer lam C)

/-- For positive temperature $\lambda > 0$, the MPPI normalizer is bounded above by the ensemble
cardinality $|\iota|$. -/
theorem mppiNormalizer_le_card {lam : ℝ} (hlam : 0 < lam) (C : ι → ℝ) :
    mppiNormalizer lam C ≤ Fintype.card ι := by
  rw [mppiNormalizer_def]
  calc
    ∑ i : ι, mppiWeight lam C i ≤ ∑ _i : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ mppiWeight_le_one hlam C i
    _ = Fintype.card ι := by simp

/-- Shifting all sample costs by a constant leaves `mppiNormalizer` invariant. -/
@[simp]
lemma mppiNormalizer_add_const (lam : ℝ) (C : ι → ℝ) (c : ℝ) :
    mppiNormalizer lam (fun j ↦ C j + c) = mppiNormalizer lam C := by
  simp [mppiNormalizer_def]

/-- Every normalized MPPI weight $\omega_i / \eta$ is strictly positive. -/
theorem mppiNormalizedWeight_pos (lam : ℝ) (C : ι → ℝ) (i : ι) :
    0 < mppiNormalizedWeight lam C i :=
  div_pos (mppiWeight_pos lam C i) (mppiNormalizer_pos lam C)

/-- The normalized MPPI weights form a probability simplex vector summing to $1$. -/
@[simp]
theorem sum_mppiNormalizedWeight_eq_one (lam : ℝ) (C : ι → ℝ) :
    ∑ i : ι, mppiNormalizedWeight lam C i = 1 := by
  simp only [mppiNormalizedWeight_def, ← Finset.sum_div, ← mppiNormalizer_def]
  exact div_self (mppiNormalizer_pos lam C).ne'

end MPPIWeights

section MPPIControlUpdate

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup E] [Module ℝ E]

/-- Importance-weighted MPPI control update
$u^{\mathrm{MPPI}} = \eta^{-1} \sum_i \omega_i u^{(i)}$ in a real vector space `E`. -/
noncomputable def mppiControlUpdate (lam : ℝ) (C : ι → ℝ) (uSample : ι → E) : E :=
  (mppiNormalizer lam C)⁻¹ • ∑ i : ι, mppiWeight lam C i • uSample i

/-- Unfolding identity for `mppiControlUpdate`. -/
lemma mppiControlUpdate_def (lam : ℝ) (C : ι → ℝ) (uSample : ι → E) :
    mppiControlUpdate lam C uSample =
      (mppiNormalizer lam C)⁻¹ • ∑ i : ι, mppiWeight lam C i • uSample i :=
  rfl

private lemma mppiControlUpdate_eq_sum_normalizedWeight (lam : ℝ) (C : ι → ℝ) (uSample : ι → E) :
    mppiControlUpdate lam C uSample =
      ∑ i : ι, mppiNormalizedWeight lam C i • uSample i := by
  rw [mppiControlUpdate_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mppiNormalizedWeight_def, div_eq_inv_mul]

/-- The MPPI control update lies in the convex hull of the sampled controls. -/
theorem mppiControlUpdate_mem_convexHull (lam : ℝ) (C : ι → ℝ) (uSample : ι → E) :
    mppiControlUpdate lam C uSample ∈ convexHull ℝ (Set.range uSample) := by
  rw [mppiControlUpdate_eq_sum_normalizedWeight]
  exact (convex_convexHull ℝ (Set.range uSample)).sum_mem
    (fun i _ ↦ (mppiNormalizedWeight_pos lam C i).le)
    (sum_mppiNormalizedWeight_eq_one lam C)
    (fun i _ ↦ subset_convexHull ℝ (Set.range uSample) ⟨i, rfl⟩)

/-- Subtracting the minimum-cost baseline $\beta = \min_i C_i$ cancels identically in the MPPI
ratio, so `mppiControlUpdate` equals the unshifted Boltzmann average. -/
theorem mppiControlUpdate_eq_unshifted_boltzmann (lam : ℝ) (C : ι → ℝ) (uSample : ι → E) :
    mppiControlUpdate lam C uSample =
      (∑ i : ι, Real.exp (-C i / lam))⁻¹ •
        ∑ i : ι, Real.exp (-C i / lam) • uSample i := by
  have hexp : ∀ i : ι,
      mppiWeight lam C i =
        Real.exp (mppiMinCost C / lam) * Real.exp (-C i / lam) := by
    intro i
    rw [mppiWeight_def, ← Real.exp_add]
    congr 1
    ring
  have hpos : Real.exp (mppiMinCost C / lam) ≠ 0 := (Real.exp_pos _).ne'
  have hnorm : mppiNormalizer lam C =
      Real.exp (mppiMinCost C / lam) * ∑ i : ι, Real.exp (-C i / lam) := by
    rw [mppiNormalizer_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hexp i
  have hvec : (∑ i : ι, mppiWeight lam C i • uSample i) =
      Real.exp (mppiMinCost C / lam) • ∑ i : ι, Real.exp (-C i / lam) • uSample i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hexp i, mul_smul]
  rw [mppiControlUpdate_def, hnorm, hvec, _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ hpos]

/-- Shifting all sample path costs by a common additive constant leaves `mppiControlUpdate`
invariant. -/
@[simp]
theorem mppiControlUpdate_add_const (lam : ℝ) (C : ι → ℝ) (c : ℝ) (uSample : ι → E) :
    mppiControlUpdate lam (fun i ↦ C i + c) uSample = mppiControlUpdate lam C uSample := by
  simp [mppiControlUpdate_def]

/-- Decomposing perturbed samples $u^{(i)} = v + \epsilon^{(i)}$ splits `mppiControlUpdate` into
the nominal control `v` plus the importance-weighted perturbation update. -/
theorem mppiControlUpdate_sampled (lam : ℝ) (C : ι → ℝ) (v : E) (ε : ι → E) :
    mppiControlUpdate lam C (fun i ↦ v + ε i) = v + mppiControlUpdate lam C ε := by
  simp only [mppiControlUpdate_eq_sum_normalizedWeight, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, sum_mppiNormalizedWeight_eq_one, one_smul]

end MPPIControlUpdate

/-! ### Obstacle-Avoidance and Circular-Track Experimental Cost Functions -/

/-- Hard-indicator obstacle-avoidance running cost
$q_{\mathrm{hard}}(p) = \lVert p - p_{\mathrm{des}} \rVert_2^2 +
5000 \sum_j \mathbb{I}_{\mathcal{O}_j}(p)$. -/
noncomputable def hardObstacleRunningCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p_des : EuclideanSpace ℝ ι) (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ)
    (p : EuclideanSpace ℝ ι) : ℝ :=
  ‖p - p_des‖ ^ 2 +
    5000 * ∑ j : κ, Set.indicator (sphericalObstacle (s j) (r j)) (fun _ ↦ (1 : ℝ)) p

/-- Unfolding identity for `hardObstacleRunningCost`. -/
lemma hardObstacleRunningCost_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p_des : EuclideanSpace ℝ ι) (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ)
    (p : EuclideanSpace ℝ ι) :
    hardObstacleRunningCost p_des s r p =
      ‖p - p_des‖ ^ 2 +
        5000 * ∑ j : κ, Set.indicator (sphericalObstacle (s j) (r j)) (fun _ ↦ (1 : ℝ)) p :=
  rfl

/-- The hard-indicator obstacle-avoidance running cost is everywhere nonnegative. -/
theorem hardObstacleRunningCost_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p_des : EuclideanSpace ℝ ι) (s : κ → EuclideanSpace ℝ ι) (r : κ → ℝ)
    (p : EuclideanSpace ℝ ι) :
    0 ≤ hardObstacleRunningCost p_des s r p := by
  rw [hardObstacleRunningCost_def]
  refine add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) ?_)
  exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p

/-- On the obstacle-free safe region `safePositionRegion Xset s r`, all obstacle indicator
penalties vanish and `hardObstacleRunningCost` reduces to
$\lVert p - p_{\mathrm{des}} \rVert_2^2$. -/
theorem hardObstacleRunningCost_eq_norm_sq_of_mem_safePositionRegion
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Xset : Set (EuclideanSpace ℝ ι)} {p_des : EuclideanSpace ℝ ι}
    {s : κ → EuclideanSpace ℝ ι} {r : κ → ℝ} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ safePositionRegion Xset s r) :
    hardObstacleRunningCost p_des s r p = ‖p - p_des‖ ^ 2 := by
  rw [hardObstacleRunningCost_def]
  have hind : ∀ j : κ, Set.indicator (sphericalObstacle (s j) (r j)) (fun _ ↦ (1 : ℝ)) p = 0 := by
    intro j
    apply Set.indicator_of_notMem
    rw [mem_sphericalObstacle_iff, not_le]
    exact (mem_safePositionRegion_iff.mp hp).2 j
  simp [hind]

/-- Annular circular track
$C = \{p \in \mathbb{R}^2 \mid R_c - w \le \lVert p \rVert_2 \le R_c + w\}$
with centerline radius `Rc` and radial half-width `halfWidth`. -/
def circularTrackSet (Rc halfWidth : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | Rc - halfWidth ≤ ‖p‖ ∧ ‖p‖ ≤ Rc + halfWidth}

/-- Unfolding identity for `circularTrackSet`. -/
lemma circularTrackSet_def (Rc halfWidth : ℝ) :
    circularTrackSet Rc halfWidth = {p | Rc - halfWidth ≤ ‖p‖ ∧ ‖p‖ ≤ Rc + halfWidth} :=
  rfl

/-- Membership characterization of `circularTrackSet`. -/
@[simp, grind =]
lemma mem_circularTrackSet_iff {Rc halfWidth : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ circularTrackSet Rc halfWidth ↔ Rc - halfWidth ≤ ‖p‖ ∧ ‖p‖ ≤ Rc + halfWidth :=
  Iff.rfl

/-- Smooth circular-track running cost
$q_{\mathrm{t,s}}(x) = (\lVert v \rVert_2 - v_{\mathrm{des}})^2 +
|(p^x v^y - v^x p^y) - R_c v_{\mathrm{des}}| + 100 (\lVert p \rVert_2 - R_c)^2$. -/
noncomputable def softTrackRunningCost (Rc v_des : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (‖planarVelVec x‖ - v_des) ^ 2 +
    |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) - Rc * v_des| +
    100 * (‖planarPosVec x‖ - Rc) ^ 2

/-- Unfolding identity for `softTrackRunningCost`. -/
lemma softTrackRunningCost_def (Rc v_des : ℝ) (x : Fin 4 → ℝ) :
    softTrackRunningCost Rc v_des x =
      (‖planarVelVec x‖ - v_des) ^ 2 +
        |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) - Rc * v_des| +
        100 * (‖planarPosVec x‖ - Rc) ^ 2 :=
  rfl

/-- The smooth circular-track running cost `softTrackRunningCost` is everywhere nonnegative. -/
theorem softTrackRunningCost_nonneg (Rc v_des : ℝ) (x : Fin 4 → ℝ) :
    0 ≤ softTrackRunningCost Rc v_des x := by
  rw [softTrackRunningCost_def]
  positivity

/-- The smooth circular-track running cost vanishes if and only if speed equals `v_des`,
signed planar angular momentum equals `Rc * v_des`, and radius equals `Rc`. -/
theorem softTrackRunningCost_eq_zero_iff (Rc v_des : ℝ) (x : Fin 4 → ℝ) :
    softTrackRunningCost Rc v_des x = 0 ↔
      ‖planarVelVec x‖ = v_des ∧
        planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1 = Rc * v_des ∧
        ‖planarPosVec x‖ = Rc := by
  rw [softTrackRunningCost_def]
  have h1 : 0 ≤ (‖planarVelVec x‖ - v_des) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) -
      Rc * v_des| := abs_nonneg _
  have h3 : 0 ≤ 100 * (‖planarPosVec x‖ - Rc) ^ 2 := by positivity
  constructor
  · intro h
    have h12 : (‖planarVelVec x‖ - v_des) ^ 2 +
        |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) - Rc * v_des| =
        0 := by linarith
    have h30 : 100 * (‖planarPosVec x‖ - Rc) ^ 2 = 0 := by linarith
    have h10 : (‖planarVelVec x‖ - v_des) ^ 2 = 0 := by linarith
    have h20 : |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) -
        Rc * v_des| = 0 := by linarith
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h10),
      sub_eq_zero.mp (abs_eq_zero.mp h20), ?_⟩
    have h3sq : (‖planarPosVec x‖ - Rc) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h3sq)
  · rintro ⟨hv, hang, hp⟩
    rw [hv, hang, hp]
    norm_num

/-- Whenever `softTrackRunningCost Rc v_des x = 0`, the planar position and velocity vectors are
orthogonal ($\langle p, v \rangle = 0$), encoding tangential circular motion. -/
theorem inner_planarPosVec_planarVelVec_eq_zero_of_softTrackRunningCost_eq_zero
    {Rc v_des : ℝ} {x : Fin 4 → ℝ} (h : softTrackRunningCost Rc v_des x = 0) :
    inner ℝ (planarPosVec x) (planarVelVec x) = 0 := by
  obtain ⟨hv, hang, hp⟩ := (softTrackRunningCost_eq_zero_iff Rc v_des x).mp h
  have hp_sq : planarPosVec x 0 ^ 2 + planarPosVec x 1 ^ 2 = Rc ^ 2 := by
    rw [← hp, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hv_sq : planarVelVec x 0 ^ 2 + planarVelVec x 1 ^ 2 = v_des ^ 2 := by
    rw [← hv, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hinner_sq : (planarPosVec x 0 * planarVelVec x 0 + planarPosVec x 1 * planarVelVec x 1) ^ 2 =
      0 := by
    calc
      (planarPosVec x 0 * planarVelVec x 0 + planarPosVec x 1 * planarVelVec x 1) ^ 2
        = (planarPosVec x 0 ^ 2 + planarPosVec x 1 ^ 2) *
            (planarVelVec x 0 ^ 2 + planarVelVec x 1 ^ 2) -
          (planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) ^ 2 := by
            ring
      _ = Rc ^ 2 * v_des ^ 2 - (Rc * v_des) ^ 2 := by rw [hp_sq, hv_sq, hang]
      _ = 0 := by ring
  have hinner0 := sq_eq_zero_iff.mp hinner_sq
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simpa [mul_comm] using hinner0

/-- Hard-indicator circular-track running cost
$q_{\mathrm{t,h}}(x) = (\lVert v \rVert_2 - v_{\mathrm{des}})^2 +
|(p^x v^y - v^x p^y) - R_c v_{\mathrm{des}}| + 5000\, \mathbb{I}_{C^{\mathrm{c}}}(p)$. -/
noncomputable def hardTrackRunningCost (Rc halfWidth v_des : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (‖planarVelVec x‖ - v_des) ^ 2 +
    |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) - Rc * v_des| +
    5000 * Set.indicator (circularTrackSet Rc halfWidth)ᶜ (fun _ ↦ (1 : ℝ)) (planarPosVec x)

/-- Unfolding identity for `hardTrackRunningCost`. -/
lemma hardTrackRunningCost_def (Rc halfWidth v_des : ℝ) (x : Fin 4 → ℝ) :
    hardTrackRunningCost Rc halfWidth v_des x =
      (‖planarVelVec x‖ - v_des) ^ 2 +
        |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) - Rc * v_des| +
        5000 * Set.indicator (circularTrackSet Rc halfWidth)ᶜ (fun _ ↦ (1 : ℝ)) (planarPosVec x) :=
  rfl

/-- The hard-indicator circular-track running cost is everywhere nonnegative. -/
theorem hardTrackRunningCost_nonneg (Rc halfWidth v_des : ℝ) (x : Fin 4 → ℝ) :
    0 ≤ hardTrackRunningCost Rc halfWidth v_des x := by
  rw [hardTrackRunningCost_def]
  have hind : 0 ≤ Set.indicator (circularTrackSet Rc halfWidth)ᶜ (fun _ ↦ (1 : ℝ))
      (planarPosVec x) :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (planarPosVec x)
  positivity

/-- Inside the circular track `circularTrackSet Rc halfWidth`, the indicator penalty vanishes and
`hardTrackRunningCost` equals the velocity and angular-momentum tracking error. -/
theorem hardTrackRunningCost_of_mem_circularTrackSet {Rc halfWidth v_des : ℝ} {x : Fin 4 → ℝ}
    (hp : planarPosVec x ∈ circularTrackSet Rc halfWidth) :
    hardTrackRunningCost Rc halfWidth v_des x =
      (‖planarVelVec x‖ - v_des) ^ 2 +
        |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) -
          Rc * v_des| := by
  rw [hardTrackRunningCost_def, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
  ring

/-- Outside the circular track `circularTrackSet Rc halfWidth`, `hardTrackRunningCost` incurs an
exact additive jump of `5000` over the velocity and angular-momentum tracking terms. -/
theorem hardTrackRunningCost_of_notMem_circularTrackSet {Rc halfWidth v_des : ℝ} {x : Fin 4 → ℝ}
    (hp : planarPosVec x ∉ circularTrackSet Rc halfWidth) :
    hardTrackRunningCost Rc halfWidth v_des x =
      (‖planarVelVec x‖ - v_des) ^ 2 +
        |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) -
          Rc * v_des| + 5000 := by
  rw [hardTrackRunningCost_def, Set.indicator_of_mem (Set.mem_compl hp)]
  ring

/-- Every state whose position lies outside `circularTrackSet Rc halfWidth` incurs a running cost
of at least `5000`. -/
theorem le_hardTrackRunningCost_of_notMem_circularTrackSet {Rc halfWidth v_des : ℝ} {x : Fin 4 → ℝ}
    (hp : planarPosVec x ∉ circularTrackSet Rc halfWidth) :
    5000 ≤ hardTrackRunningCost Rc halfWidth v_des x := by
  rw [hardTrackRunningCost_of_notMem_circularTrackSet hp]
  have h1 : 0 ≤ (‖planarVelVec x‖ - v_des) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ |(planarPosVec x 0 * planarVelVec x 1 - planarVelVec x 0 * planarPosVec x 1) -
      Rc * v_des| := abs_nonneg _
  linarith

end Papers.arxiv_2110_07744
