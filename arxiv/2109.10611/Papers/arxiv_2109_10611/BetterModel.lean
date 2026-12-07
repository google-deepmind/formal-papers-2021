module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.CrudeModel
public import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.SpectralBounds
import Papers.arxiv_2109_10611.Setup

/-!
# Section III.C & Appendix: The Better Closed-Loop Model (Proposition 3)

This module formalizes Subsection III.C ("A Better Model") and the Appendix proof of Proposition
3 from Shahab and Miller (`arXiv:2109.10611v2`). Combining the augmented good
model with the full augmented crude model, it
constructs the rank-one perturbation matrix $\tilde{\Delta}(t)$, the deadzone
residual $\eta_0(t)$, the perturbation $\Delta(t)$, and the composite
exogenous input $\bar{\eta}(t)$, proving Eq. (30), and Eq. (48).

A uniform $\delta$-independent constant $c_2$ in Eq. (32) is established for all
$\delta \in (0, \infty]$ via the parallelogram law on compact convex sets $\mathcal{S}$ with
$0 \notin \mathcal{S}$, showing $\mathrm{diam}(\mathcal{S}) < 2 \|\mathcal{S}\|$.

## Main declarations

- `Papers.arxiv_2109_10611.projTopBlockMat`,
  `Papers.arxiv_2109_10611.tildeDeltaMat`,
  `Papers.arxiv_2109_10611.deadzoneResid`,
  `Papers.arxiv_2109_10611.betterDeltaMat`,
  `Papers.arxiv_2109_10611.betterExogVec`,
  `Papers.arxiv_2109_10611.exogEnvelope`: Appendix operators and exogenous input envelope
  $\tilde{w}(t)$.
- `Papers.arxiv_2109_10611.augRegressorVec_add_one_better`: better model identity
  Eq. (30).
- `Papers.arxiv_2109_10611.norm_tildeDeltaMat_le`,
  `Papers.arxiv_2109_10611.norm_betterDeltaMat_le`,
  `norm_betterExogVec_le`: bounds Eq. (48), and Eq. (32) on
  $\|\tilde{\Delta}(t)\|$, $\|\Delta(t)\|$, and
  $\|\bar{\eta}(t)\|$.
- `Papers.arxiv_2109_10611.exists_betterModel_bound_of_ctrl_succ`,
  `exists_betterModel_bound`: Proposition 3 uniformly for all $\delta \in (0, \infty]$.

## Source correspondence

- Subsection III.C & Appendix:
  `Papers.arxiv_2109_10611.projTopBlockMat`, `Papers.arxiv_2109_10611.tildeDeltaMat`,
  `Papers.arxiv_2109_10611.deadzoneResid`, `Papers.arxiv_2109_10611.betterDeltaMat`,
  `Papers.arxiv_2109_10611.betterExogVec`,
  `Papers.arxiv_2109_10611.augRegressorVec_add_one_better`.
- Proposition 3:
  `Papers.arxiv_2109_10611.norm_tildeDeltaMat_le`,
  `Papers.arxiv_2109_10611.norm_betterDeltaMat_le`,
  `Papers.arxiv_2109_10611.norm_betterExogVec_le`,
  `Papers.arxiv_2109_10611.exists_betterModel_bound_of_ctrl_succ`,
  `Papers.arxiv_2109_10611.exists_betterModel_bound`.

## Formalization notes

None (the bound holds uniformly for all $\delta \in (0, \infty]$; note that the Appendix's
estimate $1 + 4\|\mathcal{S}\|/\delta$ suffices only for fixed finite $\delta > 0$, whereas
$\mathrm{diam}(\mathcal{S}) < 2\|\mathcal{S}\|$ gives a $\delta$-independent bound).
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

private lemma eTop_idx_lt {n m d n' : ℕ} (hn' : 1 ≤ n') : n + m + d < augDim n m d n' := by
  have hpos : 0 < n' * (d + 1) := by positivity
  rw [augDim_def]
  omega

private noncomputable def eTop (n m d n' : ℕ) (hn' : 1 ≤ n') :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  stdBasisVec (augDim n m d n') ⟨n + m + d, eTop_idx_lt hn'⟩

private lemma norm_eTop (n m d n' : ℕ) (hn' : 1 ≤ n') : ‖eTop n m d n' hn'‖ = 1 :=
  norm_stdBasisVec _ _

/-! ### Part 1: Rank-One Matrices, Projection Block $P$, and $\tilde{\Delta}(t)$ -/

private noncomputable def rankOneMat {p q : ℕ} (u : EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ (Fin q)) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

private lemma matMulVec_rankOneMat {p q : ℕ} (w : EuclideanSpace ℝ (Fin p))
    (u x : EuclideanSpace ℝ (Fin q)) :
    matMulVec (rankOneMat w u) x = ⟪u, x⟫ • w := by
  ext i
  simp only [matMulVec_ofLp, Matrix.mulVec, dotProduct, rankOneMat, Matrix.of_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  calc ∑ j : Fin q, w.ofLp i * u.ofLp j * x.ofLp j
      = ∑ j : Fin q, x.ofLp j * u.ofLp j * w.ofLp i := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin q, x.ofLp j * u.ofLp j) * w.ofLp i := (Finset.sum_mul _ _ _).symm

private lemma matOpNorm_rankOneMat_le {p q : ℕ} (u : EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ (Fin q)) :
    matOpNorm (rankOneMat u v) ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun x ↦ ?_
  change ‖matMulVec (rankOneMat u v) x‖ ≤ ‖u‖ * ‖v‖ * ‖x‖
  rw [matMulVec_rankOneMat, norm_smul, Real.norm_eq_abs]
  calc |⟪v, x⟫| * ‖u‖ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

private lemma matOpNorm_smul_le {p q : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin q) ℝ) :
    matOpNorm (c • A) ≤ |c| * matOpNorm A := by
  have hAn : 0 ≤ matOpNorm A := matOpNorm_nonneg A
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (abs_nonneg c) hAn) fun x ↦ ?_
  change ‖matMulVec (c • A) x‖ ≤ |c| * matOpNorm A * ‖x‖
  have hsmul : matMulVec (c • A) x = c • matMulVec A x := by
    ext i
    simp only [matMulVec_ofLp, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsmul, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_matMulVec_le A x) (abs_nonneg c)

/-- Block projection matrix $P = \mathrm{diag}(I_{n+m+d}, \mathbf{0})$ on
$\mathbb{R}^{n+m+d+n'(d+1)}$ from Eq. (43). -/
def projTopBlockMat (n m d n' : ℕ) :
    Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ :=
  Matrix.of fun i j ↦ if i = j ∧ i.1 < n + m + d then 1 else 0

theorem projTopBlockMat_apply (n m d n' : ℕ) (i j : Fin (augDim n m d n')) :
    projTopBlockMat n m d n' i j = if i = j ∧ i.1 < n + m + d then 1 else 0 := by
  unfold projTopBlockMat
  rfl

/-- Zero-padded regressor vector $[\phi(t)^\top, \mathbf{0}^\top]^\top$ equal to
$P \overline{\phi}(t)$. -/
noncomputable def regressorVecPad (n m d n' : ℕ) (y u : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
    if h : i.1 < n + m + d then (regressorVec n m d y u t).ofLp ⟨i.1, h⟩ else 0

@[simp]
theorem regressorVecPad_apply_left (n m d n' : ℕ) (y u : ℤ → ℝ) (t : ℤ) (i : Fin (n + m + d)) :
    (regressorVecPad n m d n' y u t).ofLp ⟨i.1, by rw [augDim_def]; omega⟩ =
      (regressorVec n m d y u t).ofLp i := by
  simp [regressorVecPad, i.2]

@[simp]
theorem regressorVecPad_apply_right (n m d n' : ℕ) (y u : ℤ → ℝ) (t : ℤ)
    (q : Fin (n' * (d + 1))) :
    (regressorVecPad n m d n' y u t).ofLp ⟨n + m + d + q.1, by rw [augDim_def]; omega⟩ = 0 := by
  have hnot : ¬(n + m + d + q.1 < n + m + d) := by omega
  simp [regressorVecPad, hnot]

/-- Action of $P$ on the augmented state:
$P \overline{\phi}(t) = [\phi(t)^\top, \mathbf{0}^\top]^\top$. -/
theorem matMulVec_projTopBlockMat_augRegressorVec (n m d n' : ℕ) (y yStar u : ℤ → ℝ) (t : ℤ) :
    matMulVec (projTopBlockMat n m d n') (augRegressorVec n m d n' y yStar u t) =
      regressorVecPad n m d n' y u t := by
  ext i
  simp only [matMulVec_ofLp, Matrix.mulVec, dotProduct, projTopBlockMat_apply, regressorVecPad]
  by_cases hi : i.1 < n + m + d
  · rw [Finset.sum_eq_single i]
    · simp only [hi, and_self, ↓reduceIte, one_mul, ↓reduceDIte]
      have hidx : i = ⟨(⟨i.1, hi⟩ : Fin (n + m + d)).1, i.2⟩ := Fin.ext rfl
      conv_lhs => rw [hidx, augRegressorVec_apply_left]
    · intro j _ hjne
      simp [hjne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · simp [hi]

/-- Norm equality $\|P\overline{\phi}(t)\| = \|\phi(t)\|$. -/
theorem norm_regressorVecPad (n m d n' : ℕ) (y u : ℤ → ℝ) (t : ℤ) :
    ‖regressorVecPad n m d n' y u t‖ = ‖regressorVec n m d y u t‖ := by
  have hsq : ‖regressorVecPad n m d n' y u t‖ ^ 2 = ‖regressorVec n m d y u t‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
    have h1 := Fin.sum_univ_eq_sum_range (fun k ↦
      if hk : k < augDim n m d n' then ((regressorVecPad n m d n' y u t).ofLp ⟨k, hk⟩) ^ 2
      else 0) (augDim n m d n')
    have h1' : ∑ i : Fin (augDim n m d n'), ((regressorVecPad n m d n' y u t).ofLp i) ^ 2 =
        ∑ k ∈ Finset.range (augDim n m d n'),
          if hk : k < augDim n m d n' then ((regressorVecPad n m d n' y u t).ofLp ⟨k, hk⟩) ^ 2
          else 0 := by
      simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using h1
    rw [h1', show Finset.range (augDim n m d n') = Finset.range ((n + m + d) + n' * (d + 1)) by
      rw [augDim_def], Finset.sum_range_add]
    have htail : ∑ s ∈ Finset.range (n' * (d + 1)),
        (if hk : n + m + d + s < augDim n m d n' then
          ((regressorVecPad n m d n' y u t).ofLp ⟨n + m + d + s, hk⟩) ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with hk
      · have hnot : ¬(n + m + d + s < n + m + d) := by omega
        simp [regressorVecPad, hnot]
      · rfl
    rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_aug : i.1 < augDim n m d n' := by rw [augDim_def]; omega
    simp [hi_aug, regressorVecPad, i.2]
  nlinarith [norm_nonneg (regressorVecPad n m d n' y u t), norm_nonneg (regressorVec n m d y u t)]

/-- Inner product identity
$\langle P\overline{\phi}(t), \overline{\phi}(t) \rangle = \|\phi(t)\|^2$. -/
theorem inner_regressorVecPad_augRegressorVec (n m d n' : ℕ) (y yStar u : ℤ → ℝ) (t : ℤ) :
    ⟪regressorVecPad n m d n' y u t, augRegressorVec n m d n' y yStar u t⟫ =
      ‖regressorVec n m d y u t‖ ^ 2 := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, norm_sq_eq_sum_sq]
  simp only [dotProduct, star_trivial]
  have h1 := Fin.sum_univ_eq_sum_range (fun k ↦
    if hk : k < augDim n m d n' then
      (regressorVecPad n m d n' y u t).ofLp ⟨k, hk⟩ *
        (augRegressorVec n m d n' y yStar u t).ofLp ⟨k, hk⟩
    else 0) (augDim n m d n')
  have h1' : ∑ i : Fin (augDim n m d n'),
      (regressorVecPad n m d n' y u t).ofLp i *
        (augRegressorVec n m d n' y yStar u t).ofLp i =
      ∑ k ∈ Finset.range (augDim n m d n'),
        if hk : k < augDim n m d n' then
          (regressorVecPad n m d n' y u t).ofLp ⟨k, hk⟩ *
            (augRegressorVec n m d n' y yStar u t).ofLp ⟨k, hk⟩
        else 0 := by
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using h1
  rw [h1', show Finset.range (augDim n m d n') = Finset.range ((n + m + d) + n' * (d + 1)) by
    rw [augDim_def], Finset.sum_range_add]
  have htail : ∑ s ∈ Finset.range (n' * (d + 1)),
      (if hk : n + m + d + s < augDim n m d n' then
        (regressorVecPad n m d n' y u t).ofLp ⟨n + m + d + s, hk⟩ *
          (augRegressorVec n m d n' y yStar u t).ofLp ⟨n + m + d + s, hk⟩
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hk
    · have hnot : ¬(n + m + d + s < n + m + d) := by omega
      simp [regressorVecPad, hnot]
    · rfl
  rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_aug : i.1 < augDim n m d n' := by rw [augDim_def]; omega
  simp only [hi_aug, ↓reduceDIte, regressorVecPad_apply_left, augRegressorVec_apply_left, sq]

/-- The rank-one perturbation matrix $\tilde{\Delta}(t) = \rho(t-1)
\frac{\overline{\varepsilon}(t)}{\|\phi(t-d)\|^2} \boldsymbol{\mathsf{e}}_{n+m+d+1}
\overline{\phi}(t-d)^\top P$ from Eq. (44). -/
noncomputable def tildeDeltaMat {n m d n' : ℕ} (hn' : 1 ≤ n')
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y yStar u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ :=
  (deadzoneSwitch S δ ref y u θHat (t - 1) * auxTrackingError ref y yStar t /
      ‖regressorVec n m d y u (t - d)‖ ^ 2) •
    rankOneMat (eTop n m d n' hn') (regressorVecPad n m d n' y u (t - d))

/-- The deadzone residual $\eta_0(t) = (1 - \rho(t-1))\overline{\varepsilon}(t)$ from Appendix
line 2101. -/
noncomputable def deadzoneResid {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y yStar u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) : ℝ :=
  (1 - deadzoneSwitch S δ ref y u θHat (t - 1)) * auxTrackingError ref y yStar t

private lemma deadzoneSwitch_prev_eq_zero_of_regressorVec_eq_zero {n m d n' : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ)
    (hφ : regressorVec n m d y u (t - d) = 0) :
    deadzoneSwitch S δ ref y u θHat (t - 1) = 0 := by
  change deadzoneVal S δ (predictionError ref y u θHat (t - 1 + 1))
    (regressorVec n m d y u (t - 1 - d + 1)) = 0
  have harg : (t - 1 - (d : ℤ) + 1) = t - (d : ℤ) := by ring
  rw [harg, hφ, deadzoneVal_zero_right]

/-- Identity $\overline{\varepsilon}(t)\boldsymbol{\mathsf{e}}_{n+m+d+1} =
\tilde{\Delta}(t)\overline{\phi}(t-d) + \eta_0(t)\boldsymbol{\mathsf{e}}_{n+m+d+1}$
(Eq. (45) shifted to any $t$). -/
theorem smul_eTop_auxTrackingError_eq {n m d n' : ℕ} (hn' : 1 ≤ n')
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y yStar u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    auxTrackingError ref y yStar t •
        stdBasisVec (augDim n m d n')
          ⟨n + m + d, by
            have hpos : 0 < n' * (d + 1) := by positivity
            rw [augDim_def]
            omega⟩ =
      matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat t)
          (augRegressorVec n m d n' y yStar u (t - d)) +
        deadzoneResid S δ ref y yStar u θHat t •
          stdBasisVec (augDim n m d n')
            ⟨n + m + d, by
              have hpos : 0 < n' * (d + 1) := by positivity
              rw [augDim_def]
              omega⟩ := by
  change auxTrackingError ref y yStar t • eTop n m d n' hn' =
    matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat t)
      (augRegressorVec n m d n' y yStar u (t - d)) +
      deadzoneResid S δ ref y yStar u θHat t • eTop n m d n' hn'
  set φ := regressorVec n m d y u (t - d)
  set ρ := deadzoneSwitch S δ ref y u θHat (t - 1)
  have hmul : matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat t)
      (augRegressorVec n m d n' y yStar u (t - d)) =
      (ρ * auxTrackingError ref y yStar t / ‖φ‖ ^ 2 * ‖φ‖ ^ 2) • eTop n m d n' hn' := by
    unfold tildeDeltaMat
    ext i
    simp only [matMulVec_ofLp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hr := congr_fun (congr_arg WithLp.ofLp
      (matMulVec_rankOneMat (eTop n m d n' hn') (regressorVecPad n m d n' y u (t - d))
        (augRegressorVec n m d n' y yStar u (t - d)))) i
    simp only [matMulVec_ofLp] at hr
    rw [hr, inner_regressorVecPad_augRegressorVec]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmul, ← add_smul]
  congr 1
  by_cases hφ : φ = 0
  · have hρ0 : ρ = 0 := deadzoneSwitch_prev_eq_zero_of_regressorVec_eq_zero S δ ref y u θHat t hφ
    simp [hρ0, deadzoneResid, ρ]
  · have hφ_sq : ‖φ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
    rw [div_mul_cancel₀ _ hφ_sq]
    dsimp [deadzoneResid]
    ring

/-- Operator-norm bound $\|\tilde{\Delta}(t)\| \le
\rho(t-1)\frac{|\overline{\varepsilon}(t)|}{\|\phi(t-d)\|}$ from Appendix line 2188. -/
theorem norm_tildeDeltaMat_le_auxTrackingError {n m d n' : ℕ} (hn' : 1 ≤ n')
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (ref : RefModelParams n' d) (y yStar u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat t) ≤
      deadzoneSwitch S δ ref y u θHat (t - 1) *
        (|auxTrackingError ref y yStar t| / ‖regressorVec n m d y u (t - d)‖) := by
  set φ := regressorVec n m d y u (t - d)
  set ρ := deadzoneSwitch S δ ref y u θHat (t - 1)
  have hρ : 0 ≤ ρ := deadzoneSwitch_nonneg S δ ref y u θHat (t - 1)
  by_cases hφ : φ = 0
  · have hρ0 : ρ = 0 := deadzoneSwitch_prev_eq_zero_of_regressorVec_eq_zero S δ ref y u θHat t hφ
    simp [tildeDeltaMat, ρ, hρ0]
  · have hφ_norm : ‖φ‖ ≠ 0 := norm_ne_zero_iff.mpr hφ
    have hsmul := matOpNorm_smul_le
      (ρ * auxTrackingError ref y yStar t / ‖φ‖ ^ 2)
      (rankOneMat (eTop n m d n' hn') (regressorVecPad n m d n' y u (t - d)))
    have hrank := matOpNorm_rankOneMat_le
      (eTop n m d n' hn') (regressorVecPad n m d n' y u (t - d))
    rw [norm_eTop, one_mul, norm_regressorVecPad] at hrank
    have hle : matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat t) ≤
        |ρ * auxTrackingError ref y yStar t / ‖φ‖ ^ 2| * ‖φ‖ :=
      hsmul.trans (mul_le_mul_of_nonneg_left hrank (abs_nonneg _))
    rw [abs_div, abs_mul, abs_of_nonneg hρ, abs_of_nonneg (sq_nonneg ‖φ‖)] at hle
    convert hle using 1
    rw [sq]
    field_simp [hφ_norm]

/-- **Bound Eq. (48)**: for $t \ge t_0 + d + 1$,
$\|\tilde{\Delta}(t)\| \le \sum_{j=1}^d \|\nu(t - j)\|$. -/
theorem norm_tildeDeltaMat_le {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} (δ : WithTop ℝ)
    (ref : RefModelParams n' d)
    (hS : IsAdmissiblePredictorSet hd S_αβ S) {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hθ₀ : θ₀ ∈ S)
    (hcl_ref : ∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s)
    (hcl_est : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    (hcl_ctrl : ∀ s ≥ t₀ + 1, u s = mracControlLaw hd ref y u r (θHat s) s)
    {t : ℤ} (ht : t₀ + d + 1 ≤ t) :
    matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat t) ≤
      ∑ j ∈ Finset.Icc 1 d, ‖estimatorUpdateVec S δ ref y u θHat (t - j)‖ := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, hS_β0⟩
  have hSne : S.Nonempty := ⟨θ₀, hθ₀⟩
  have hmem : θHat (t - d) ∈ S :=
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl_est (by omega)
  have herr1 : auxTrackingError ref y yStar t =
      predictionError ref y u θHat t +
        ⟪regressorVec n m d y u (t - d), θHat (t - 1) - θHat (t - d)⟫ :=
    auxTrackingError_eq_predictionError_add_inner_sub ref hd θHat
      (hcl_ref t (by omega)) (hS_β0 _ hmem) (hcl_ctrl (t - d) (by omega))
  set φ := regressorVec n m d y u (t - d)
  set ρ := deadzoneSwitch S δ ref y u θHat (t - 1)
  have hρ_le : ρ ≤ 1 := deadzoneSwitch_le_one S δ ref y u θHat (t - 1)
  have hρ_nonneg : 0 ≤ ρ := deadzoneSwitch_nonneg S δ ref y u θHat (t - 1)
  have hbase := norm_tildeDeltaMat_le_auxTrackingError hn' S δ ref y yStar u θHat t
  by_cases hφ : φ = 0
  · have hρ0 : ρ = 0 := by
      change deadzoneVal S δ (predictionError ref y u θHat (t - 1 + 1))
        (regressorVec n m d y u (t - 1 - d + 1)) = 0
      have harg : (t - 1 - (d : ℤ) + 1) = t - (d : ℤ) := by ring
      rw [harg]
      change deadzoneVal S δ (predictionError ref y u θHat (t - 1 + 1)) φ = 0
      rw [hφ, deadzoneVal_zero_right]
    have hzero : 0 ≤ ∑ j ∈ Finset.Icc 1 d, ‖estimatorUpdateVec S δ ref y u θHat (t - j)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    change matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat t) ≤ _
    calc matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat t)
        ≤ ρ * (|auxTrackingError ref y yStar t| / ‖φ‖) := hbase
      _ = 0 := by simp [hρ0]
      _ ≤ _ := hzero
  · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    have htri : |auxTrackingError ref y yStar t| ≤
        |predictionError ref y u θHat t| + ‖φ‖ * ‖θHat (t - 1) - θHat (t - d)‖ := by
      rw [herr1]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_real_inner_le_norm _ _))
    have hstep1 : ρ * (|auxTrackingError ref y yStar t| / ‖φ‖) ≤
        ρ * (|predictionError ref y u θHat t| / ‖φ‖) + ‖θHat (t - 1) - θHat (t - d)‖ := by
      calc ρ * (|auxTrackingError ref y yStar t| / ‖φ‖)
          ≤ ρ * ((|predictionError ref y u θHat t| +
              ‖φ‖ * ‖θHat (t - 1) - θHat (t - d)‖) / ‖φ‖) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri hφ_pos.le) hρ_nonneg
        _ = ρ * (|predictionError ref y u θHat t| / ‖φ‖) +
              ρ * ‖θHat (t - 1) - θHat (t - d)‖ := by
            rw [add_div, mul_div_cancel_left₀ _ hφ_pos.ne', mul_add]
        _ ≤ ρ * (|predictionError ref y u θHat t| / ‖φ‖) +
              1 * ‖θHat (t - 1) - θHat (t - d)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _))
        _ = ρ * (|predictionError ref y u θHat t| / ‖φ‖) + ‖θHat (t - 1) - θHat (t - d)‖ := by
            rw [one_mul]
    have hnu0 : ρ * (|predictionError ref y u θHat t| / ‖φ‖) =
        ‖estimatorUpdateVec S δ ref y u θHat (t - 1)‖ := by
      have hn := norm_estimatorUpdateVec S δ ref y u θHat (t - 1)
      have harg1 : t - 1 + 1 = t := by ring
      have harg2 : t - 1 - (d : ℤ) + 1 = t - (d : ℤ) := by ring
      rw [harg1, harg2] at hn
      exact hn.symm
    have htele : ‖θHat (t - 1) - θHat (t - d)‖ ≤
        ∑ k ∈ Finset.Ico 1 d, ‖estimatorUpdateVec S δ ref y u θHat (t - 1 - k)‖ := by
      have hsum_eq : θHat (t - 1) - θHat (t - d) =
          ∑ k ∈ Finset.Ico 1 d, (θHat (t - k) - θHat (t - 1 - k)) := by
        have hnat : ∀ m : ℕ, θHat (t - 1) - θHat (t - 1 - m) =
            ∑ k ∈ Finset.range m, (θHat (t - 1 - k) - θHat (t - 1 - (k + 1))) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih,
              show t - 1 - ((m + 1 : ℕ) : ℤ) = t - 1 - (m : ℤ) - 1 by push_cast; ring,
              show t - 1 - ((m : ℕ) : ℤ) - 1 = t - 1 - (m : ℤ) - 1 by rfl]
            abel_nf
        have hd_eq : t - (d : ℤ) = t - 1 - ((d - 1 : ℕ) : ℤ) := by omega
        rw [hd_eq, hnat (d - 1)]
        have hIco : Finset.Ico 1 d = Finset.image (· + 1) (Finset.range (d - 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩
            omega
        rw [hIco, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) := by push_cast; ring
        have h2 : t - 1 - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) - 1 := by push_cast; ring
        rw [h1, h2]
        congr 1
        abel_nf
      rw [hsum_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_lt : k < d := (Finset.mem_Ico.mp hk).2
      have harg : t - (k : ℤ) = (t - 1 - (k : ℤ)) + 1 := by ring
      have hstep := norm_thetaHat_add_one_sub_le_norm_estimatorUpdateVec hSne hS_comp.isClosed
        hS_conv hθ₀ hcl_est (t := t - 1 - (k : ℤ)) (by omega)
      rwa [← harg] at hstep
    have hcombine :
        ‖estimatorUpdateVec S δ ref y u θHat (t - 1)‖ +
          ∑ k ∈ Finset.Ico 1 d, ‖estimatorUpdateVec S δ ref y u θHat (t - 1 - k)‖ =
          ∑ j ∈ Finset.Icc 1 d, ‖estimatorUpdateVec S δ ref y u θHat (t - j)‖ := by
      have hIco_succ : Finset.Icc 1 d = insert 1 (Finset.image (· + 1) (Finset.Ico 1 d)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨a, ⟨h1, h2⟩, rfl⟩) <;> omega
      have hnot : (1 : ℕ) ∉ Finset.image (· + 1) (Finset.Ico 1 d) := by
        simp only [Finset.mem_image, Finset.mem_Ico]
        rintro ⟨a, ⟨h1, _⟩, h⟩
        omega
      rw [hIco_succ, Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) := by push_cast; ring
      rw [harg]
    exact hbase.trans (hstep1.trans (by rw [hnu0, ← hcombine]; exact add_le_add le_rfl htele))

/-! ### Part 2: The Better Model Equation -/

private noncomputable def crudeExogStep {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (θ : PlantParams n m) (ref : RefModelParams n' d) (yStar w : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  weightedOutput ref yStar (t + d + 1) • crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
    w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
    weightedOutput ref yStar (t + d + 2) • crudeMatB7 hd θ ref (θHat (t + 2)) +
    w (t + 2) • crudeMatB8 hd θ ref (θHat (t + 2)) +
    filteredDisturbance θ ref w (t + 2) • eTop n m d n' hn'

/-- Better model perturbation matrix $\Delta(t) = \tilde{\Delta}(t+d+2) A_2(t+1) A_2(t)$ from
Eq. (46). -/
noncomputable def betterDeltaMat {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (θ : PlantParams n m) (ref : RefModelParams n' d) (y yStar u : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ :=
  tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2) *
    (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)) *
      crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))

/-- Composite better model exogenous input $\bar{\eta}(t)$ from Eq. (47). -/
noncomputable def betterExogVec {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (S : Set (EuclideanSpace ℝ (Fin (n + m + d)))) (δ : WithTop ℝ)
    (θ : PlantParams n m) (ref : RefModelParams n' d) (y yStar u w : ℤ → ℝ)
    (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  goodExogVec d n' θ yStar w t +
    deadzoneResid S δ ref y yStar u θHat (t + d + 2) • eTop n m d n' hn' +
    matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2))
      (matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
          (crudeExogStep hd hn' θ ref yStar w θHat t) +
        crudeExogStep hd hn' θ ref yStar w θHat (t + 1))

/-- **Better Model State Equation**: for $t \ge t_0$,
$\overline{\phi}(t+1) = [\widetilde{A}_g(\theta) + \Delta(t)]\overline{\phi}(t) + \bar{\eta}(t)$. -/
theorem augRegressorVec_add_one_better {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (hn'n : n' ≤ n) {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} (δ : WithTop ℝ)
    {θ : PlantParams n m} (hb0 : θ.b0 ≠ 0) (ref : RefModelParams n' d)
    (hS : IsAdmissiblePredictorSet hd S_αβ S) {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hθ₀ : θ₀ ∈ S)
    (hcl_plant : ∀ s ≥ t₀ - d + 2, SatisfiesPlant d θ y u w s)
    (hcl_ref : ∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s)
    (hcl_est : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    (hcl_ctrl : ∀ s ≥ t₀ + 1, u s = mracControlLaw hd ref y u r (θHat s) s)
    {t : ℤ} (ht : t₀ ≤ t) :
    augRegressorVec n m d n' y yStar u (t + 1) =
      matMulVec
          (augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat t)
          (augRegressorVec n m d n' y yStar u t) +
        betterExogVec hd hn' S δ θ ref y yStar u w θHat t := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, hS_β0⟩
  have hSne : S.Nonempty := ⟨θ₀, hθ₀⟩
  have hmem : ∀ s : ℤ, t₀ ≤ s → θHat s ∈ S := fun s hs ↦
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl_est hs
  have hgood := augRegressorVec_add_one_good hn hd hn' hb0 ref (yStar := yStar)
    (hcl_plant (t + d + 1) (by omega))
  have hcrude0 := augRegressorVec_add_one_crude hd hn' hn'n ref
    (hS_β0 _ (hmem (t + 1) (by omega))) (hS_β0 _ (hmem (t + 2) (by omega)))
    (fun k hk ↦ hcl_plant (t + d + 2 - k) (by omega))
    (hcl_ref (t + d + 1) (by omega)) (hcl_ref (t + d + 2) (by omega))
    (hcl_ctrl (t + 1) (by omega)) (hcl_ctrl (t + 2) (by omega))
  have hcrude1 := augRegressorVec_add_one_crude hd hn' hn'n ref
    (by simpa [add_assoc] using hS_β0 _ (hmem (t + 2) (by omega)))
    (by simpa [add_assoc] using hS_β0 _ (hmem (t + 3) (by omega)))
    (fun k hk ↦ hcl_plant (t + 1 + d + 2 - k) (by omega))
    (hcl_ref (t + 1 + d + 1) (by omega)) (hcl_ref (t + 1 + d + 2) (by omega))
    (by convert hcl_ctrl (t + 2) (by omega) using 2 <;> ring_nf)
    (by convert hcl_ctrl (t + 3) (by omega) using 2 <;> ring_nf)
  have harg1 : t + 1 + 1 = t + 2 := by ring
  have harg2 : t + 1 + (d : ℤ) + 1 = t + d + 2 := by ring_nf
  have harg3 : t + 1 + (d : ℤ) + 2 = t + d + 3 := by ring_nf
  have harg4 : t + 1 + 2 = t + 3 := by ring
  rw [harg1, harg2, harg3, harg4] at hcrude1
  have hcrude0' : augRegressorVec n m d n' y yStar u (t + 1) =
      matMulVec (crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
        (augRegressorVec n m d n' y yStar u t) +
      crudeExogStep hd hn' θ ref yStar w θHat t := by
    rw [hcrude0]
    dsimp only [crudeExogStep, eTop]
    abel
  have hcrude1' : augRegressorVec n m d n' y yStar u (t + 2) =
      matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
        (augRegressorVec n m d n' y yStar u (t + 1)) +
      crudeExogStep hd hn' θ ref yStar w θHat (t + 1) := by
    rw [hcrude1]
    dsimp only [crudeExogStep, eTop]
    rw [show t + 1 + (d : ℤ) + 1 = t + d + 2 by ring,
        show t + 1 + (d : ℤ) + 2 = t + d + 3 by ring,
        show t + 1 + 1 = t + 2 by ring,
        show t + 1 + 2 = t + 3 by ring]
    abel
  have hcrude2 : augRegressorVec n m d n' y yStar u (t + 2) =
      matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)) *
          crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
          (augRegressorVec n m d n' y yStar u t) +
        (matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
            (crudeExogStep hd hn' θ ref yStar w θHat t) +
          crudeExogStep hd hn' θ ref yStar w θHat (t + 1)) := by
    rw [hcrude1', hcrude0', matMulVec_add, matMulVec_mul]
    abel
  have herr_term := smul_eTop_auxTrackingError_eq hn' S δ ref y yStar u θHat (t + d + 2)
  have htd : t + (d : ℤ) + 2 - (d : ℤ) = t + 2 := by ring
  rw [htd] at herr_term
  have hadd_mat : matMulVec
      (augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat t)
      (augRegressorVec n m d n' y yStar u t) =
      matMulVec (augGoodModelMat θ ref) (augRegressorVec n m d n' y yStar u t) +
        matMulVec (betterDeltaMat hd hn' S δ θ ref y yStar u θHat t)
          (augRegressorVec n m d n' y yStar u t) := by
    ext i
    simp [Matrix.add_mulVec]
  rw [hgood, hadd_mat]
  change _ = _
  have hδ_mul : matMulVec (betterDeltaMat hd hn' S δ θ ref y yStar u θHat t)
      (augRegressorVec n m d n' y yStar u t) =
      matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2))
        (matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)) *
          crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
          (augRegressorVec n m d n' y yStar u t)) := by
    unfold betterDeltaMat
    rw [matMulVec_mul]
  rw [hδ_mul]
  have herr_sub : auxTrackingError ref y yStar (t + d + 2) •
      stdBasisVec (augDim n m d n')
        ⟨n + m + d, by rw [augDim_def]; exact Nat.lt_add_of_pos_right (by positivity)⟩ =
      auxTrackingError ref y yStar (t + d + 2) • eTop n m d n' hn' := by
    unfold eTop
    rfl
  rw [herr_sub, show auxTrackingError ref y yStar (t + d + 2) • eTop n m d n' hn' =
      matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2))
        (augRegressorVec n m d n' y yStar u (t + 2)) +
      deadzoneResid S δ ref y yStar u θHat (t + d + 2) • eTop n m d n' hn' from herr_term,
    hcrude2, matMulVec_add]
  dsimp [betterExogVec]
  abel

/-! ### Part 3: Bounds on $\Delta(t)$, $\eta_0(t)$, $\bar{\eta}(t)$, and Proposition 3 -/

private lemma exists_gap_pos_of_isCompact_convex_zero_not_mem {p : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin p))}
    (hK : IsCompact S) (hcv : Convex ℝ S) (hne : S.Nonempty)
    (h0 : (0 : EuclideanSpace ℝ (Fin p)) ∉ S) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 2 * setNorm S - γ := by
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ h0 (h ▸ hm₀_mem)
  have hr₀_pos : 0 < ‖m₀‖ := norm_pos_iff.mpr hm₀_ne
  set r₀ := ‖m₀‖
  have hS_bdd : Bornology.IsBounded S := hK.isBounded
  set R := setNorm S
  have hr₀_le_R : r₀ ≤ R := norm_le_setNorm_of_mem hS_bdd hm₀_mem
  have hR_nonneg : 0 ≤ R := setNorm_nonneg hne hS_bdd
  have hM_nonneg : 0 ≤ 4 * R ^ 2 - 4 * r₀ ^ 2 := by nlinarith
  set M := Real.sqrt (4 * R ^ 2 - 4 * r₀ ^ 2)
  have hM_sq : M ^ 2 = 4 * R ^ 2 - 4 * r₀ ^ 2 := Real.sq_sqrt hM_nonneg
  have hM_lt : M < 2 * R := by
    have hM_nonneg' : 0 ≤ M := Real.sqrt_nonneg _
    nlinarith [sq_pos_of_pos hr₀_pos]
  refine ⟨2 * R - M, sub_pos.mpr hM_lt, fun x hx y hy ↦ ?_⟩
  have hmid_mem : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ S :=
    hcv hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmid_norm : r₀ ≤ ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ := hm₀_min hmid_mem
  have hadd_norm : 2 * r₀ ≤ ‖x + y‖ := by
    have heq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by
      rw [smul_add]
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmid_norm
    linarith
  have h1 := norm_add_sq_real x y
  have h2 := norm_sub_sq_real x y
  have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by linarith
  have hx_le : ‖x‖ ≤ R := norm_le_setNorm_of_mem hS_bdd hx
  have hy_le : ‖y‖ ≤ R := norm_le_setNorm_of_mem hS_bdd hy
  have hsub_sq : ‖x - y‖ ^ 2 ≤ M ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]
  have hsub_le : ‖x - y‖ ≤ M := by
    nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg (4 * R ^ 2 - 4 * r₀ ^ 2)]
  linarith

/-- Uniform $\delta$-independent bound on the deadzone residual $\eta_0(t)$: there exists $C > 0$
(depending only on $\mathcal{S}$) such that $|\eta_0(t)| \le C |\overline{w}(t - d)|$ for all
$t \ge t_0 + d + 1$ and all $\delta \in (0, \infty]$. -/
theorem exists_abs_deadzoneResid_le {n m d n' : ℕ} (hd : 1 ≤ d) (hn'n : n' ≤ n)
    {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd S_αβ S) (hSne : S.Nonempty) :
    ∃ C_res : ℝ, 0 < C_res ∧
      ∀ (δ : WithTop ℝ) (θ : PlantParams n m) (ref : RefModelParams n' d)
        (t₀ : ℤ) (θ₀ : EuclideanSpace ℝ (Fin (n + m + d)))
        (y yStar u r w : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        predictorParam θ ref ∈ S → θ₀ ∈ S → IsValidDeadzone δ →
        (∀ s ≥ t₀ - d + 2, SatisfiesPlant d θ y u w s) →
        (∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s) →
        SatisfiesEstimator S δ ref t₀ θ₀ y u θHat →
        (∀ s ≥ t₀ + 1, u s = mracControlLaw hd ref y u r (θHat s) s) →
        ∀ t ≥ t₀ + d + 1, |deadzoneResid S δ ref y yStar u θHat t| ≤
          C_res * |filteredDisturbance θ ref w (t - d)| := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, hS_β0⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + m + d))) ∉ S := by
    intro h0_mem
    have hnz := hS_β0 0 h0_mem
    simp [beta0Coord_apply] at hnz
  obtain ⟨γ, hγ_pos, hdiam⟩ :=
    exists_gap_pos_of_isCompact_convex_zero_not_mem hS_comp hS_conv hSne h0
  have hS_nonneg : 0 ≤ setNorm S := setNorm_nonneg hSne hS_comp.isBounded
  refine ⟨1 + 2 * setNorm S / γ, by positivity, ?_⟩
  intro δ θ ref t₀ θ₀ y yStar u r w θHat hθ_mem hθ₀ hδ hplant href hest hctrl t ht
  set φ := regressorVec n m d y u (t - d)
  set wBar := filteredDisturbance θ ref w (t - d)
  set ρ := deadzoneSwitch S δ ref y u θHat (t - 1)
  have hmem_td : θHat (t - d) ∈ S :=
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hest (by omega)
  have hmem_t1 : θHat (t - 1) ∈ S :=
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hest (by omega)
  have hεBar := auxTrackingError_eq_neg_inner_paramError_add θ ref hd hn'n
    (fun k hk ↦ hplant (t - k) (by omega)) (href t (by omega))
    (hS_β0 _ hmem_td) (hctrl (t - d) (by omega))
  rcases deadzoneSwitch_eq_zero_or_one S δ ref y u θHat (t - 1) with hρ0 | hρ1
  · have hε_bound : |auxTrackingError ref y yStar t| ≤
        2 * setNorm S * ‖φ‖ + |wBar| := by
      rw [hεBar]
      have hparam := norm_paramError_le_two_mul_setNorm hS_comp.isBounded hθ_mem hmem_td
      calc |-⟪φ, paramError θ ref θHat (t - d)⟫ + wBar|
          ≤ |-⟪φ, paramError θ ref θHat (t - d)⟫| + |wBar| := abs_add_le _ _
        _ = |⟪φ, paramError θ ref θHat (t - d)⟫| + |wBar| := by rw [abs_neg]
        _ ≤ ‖φ‖ * ‖paramError θ ref θHat (t - d)‖ + |wBar| :=
            add_le_add (abs_real_inner_le_norm _ _) le_rfl
        _ ≤ ‖φ‖ * (2 * setNorm S) + |wBar| :=
            add_le_add (mul_le_mul_of_nonneg_left hparam (norm_nonneg _)) le_rfl
        _ = 2 * setNorm S * ‖φ‖ + |wBar| := by ring
    have hφ_le : ‖φ‖ ≤ (1 / γ) * |wBar| := by
      cases δ with
      | top =>
        have hval : deadzoneVal S ⊤ (predictionError ref y u θHat (t - 1 + 1)) φ = 0 := by
          have harg : (t - 1 - (d : ℤ) + 1) = t - (d : ℤ) := by ring
          have hρ0' : deadzoneVal S ⊤ (predictionError ref y u θHat (t - 1 + 1))
              (regressorVec n m d y u (t - 1 - d + 1)) = 0 := hρ0
          rwa [harg] at hρ0'
        rw [deadzoneVal_top] at hval
        by_cases hφz : φ = 0
        · simp only [hφz, norm_zero]
          positivity
        · simp [hφz] at hval
      | coe δ₀ =>
        have hδ₀ : 0 < δ₀ := isValidDeadzone_coe.mp hδ
        have hval : deadzoneVal S (δ₀ : WithTop ℝ)
            (predictionError ref y u θHat (t - 1 + 1)) φ = 0 := by
          have harg : (t - 1 - (d : ℤ) + 1) = t - (d : ℤ) := by ring
          have hρ0' : deadzoneVal S (δ₀ : WithTop ℝ) (predictionError ref y u θHat (t - 1 + 1))
              (regressorVec n m d y u (t - 1 - d + 1)) = 0 := hρ0
          rwa [harg] at hρ0'
        have he_ge := le_abs_of_deadzoneVal_coe_eq_zero hval
        have he_eq := predictionError_eq_neg_inner_paramError_add θ ref hd hn'n θHat
          (fun k hk ↦ hplant (t - k) (by omega))
        have harg : t - 1 + 1 = t := by ring
        rw [harg] at he_ge
        have hgap : ‖paramError θ ref θHat (t - 1)‖ ≤ 2 * setNorm S - γ := by
          change ‖θHat (t - 1) - predictorParam θ ref‖ ≤ _
          exact hdiam (θHat (t - 1)) hmem_t1 (predictorParam θ ref) hθ_mem
        have he_ub : |predictionError ref y u θHat t| ≤
            (2 * setNorm S - γ) * ‖φ‖ + |wBar| := by
          rw [he_eq]
          calc |-⟪φ, paramError θ ref θHat (t - 1)⟫ + wBar|
              ≤ |⟪φ, paramError θ ref θHat (t - 1)⟫| + |wBar| := by
                rw [← abs_neg ⟪φ, paramError θ ref θHat (t - 1)⟫]
                exact abs_add_le _ _
            _ ≤ ‖φ‖ * ‖paramError θ ref θHat (t - 1)‖ + |wBar| :=
                add_le_add (abs_real_inner_le_norm _ _) le_rfl
            _ ≤ ‖φ‖ * (2 * setNorm S - γ) + |wBar| :=
                add_le_add (mul_le_mul_of_nonneg_left hgap (norm_nonneg _)) le_rfl
            _ = (2 * setNorm S - γ) * ‖φ‖ + |wBar| := by ring
        have hγφ : (γ + δ₀) * ‖φ‖ ≤ |wBar| := by linarith
        have hγφ2 : γ * ‖φ‖ ≤ |wBar| := by
          nlinarith [norm_nonneg φ]
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ_pos]
        linarith
    have hfinal : |deadzoneResid S δ ref y yStar u θHat t| = |auxTrackingError ref y yStar t| := by
      dsimp only [deadzoneResid, ρ]
      rw [hρ0]
      simp
    rw [hfinal]
    calc |auxTrackingError ref y yStar t|
        ≤ 2 * setNorm S * ‖φ‖ + |wBar| := hε_bound
      _ ≤ 2 * setNorm S * ((1 / γ) * |wBar|) + |wBar| :=
          add_le_add (mul_le_mul_of_nonneg_left hφ_le (by positivity)) le_rfl
      _ = (1 + 2 * setNorm S / γ) * |wBar| := by ring
  · have hzero : deadzoneResid S δ ref y yStar u θHat t = 0 := by
      dsimp only [deadzoneResid, ρ]
      rw [hρ1]
      simp
    rw [hzero, abs_zero]
    positivity

/-- Reference/disturbance envelope $\tilde{w}(t) = \sum_{j=1}^{\max(3, d+1)}
(|y^*(t+j)| + |\overline{y}^*(t+d+j)| + |w(t+j)| + |\overline{w}(t+j)|)$ from line 1535. -/
@[expose] def exogEnvelope {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (yStar w : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (max 3 (d + 1)),
    (|yStar (t + j)| + |weightedOutput ref yStar (t + d + j)| +
      |w (t + j)| + |filteredDisturbance θ ref w (t + j)|)

theorem exogEnvelope_nonneg {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (yStar w : ℤ → ℝ) (t : ℤ) :
    0 ≤ exogEnvelope θ ref yStar w t := by
  change 0 ≤ ∑ j ∈ Finset.Icc 1 (max 3 (d + 1)),
    (|yStar (t + j)| + |weightedOutput ref yStar (t + d + j)| +
      |w (t + j)| + |filteredDisturbance θ ref w (t + j)|)
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma term_le_exogEnvelope {n m n' d : ℕ} (θ : PlantParams n m) (ref : RefModelParams n' d)
    (yStar w : ℤ → ℝ) (t : ℤ) {j : ℕ} (hj : j ∈ Finset.Icc 1 (max 3 (d + 1))) :
    |yStar (t + j)| + |weightedOutput ref yStar (t + d + j)| +
      |w (t + j)| + |filteredDisturbance θ ref w (t + j)| ≤ exogEnvelope θ ref yStar w t := by
  have hnonneg : ∀ k ∈ Finset.Icc 1 (max 3 (d + 1)),
      0 ≤ |yStar (t + k)| + |weightedOutput ref yStar (t + d + k)| +
        |w (t + k)| + |filteredDisturbance θ ref w (t + k)| := fun _ _ ↦ by positivity
  exact Finset.single_le_sum hnonneg hj

private lemma exogEnvelope_component_bounds {n m n' d : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (yStar w : ℤ → ℝ) (t : ℤ) :
    (|yStar (t + 1)| ≤ exogEnvelope θ ref yStar w t) ∧
    (∀ i ∈ Finset.range (d + 1), |yStar (t + 1 + i)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|w (t + d + 1)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|weightedOutput ref yStar (t + d + 1)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|weightedOutput ref yStar (t + d + 2)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|weightedOutput ref yStar (t + d + 3)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|w (t + 1)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|w (t + 2)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|w (t + 3)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|filteredDisturbance θ ref w (t + 2)| ≤ exogEnvelope θ ref yStar w t) ∧
    (|filteredDisturbance θ ref w (t + 3)| ≤ exogEnvelope θ ref yStar w t) := by
  have h1 : 1 ∈ Finset.Icc 1 (max 3 (d + 1)) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2 : 2 ∈ Finset.Icc 1 (max 3 (d + 1)) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h3 : 3 ∈ Finset.Icc 1 (max 3 (d + 1)) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hd1 : d + 1 ∈ Finset.Icc 1 (max 3 (d + 1)) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have ht1 := term_le_exogEnvelope θ ref yStar w t h1
  have ht2 := term_le_exogEnvelope θ ref yStar w t h2
  have ht3 := term_le_exogEnvelope θ ref yStar w t h3
  have htd1 := term_le_exogEnvelope θ ref yStar w t hd1
  norm_num at ht1 ht2 ht3
  refine ⟨by linarith [abs_nonneg (weightedOutput ref yStar (t + d + 1)), abs_nonneg (w (t + 1)),
    abs_nonneg (filteredDisturbance θ ref w (t + 1))], fun i hi ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have hi_lt : i < d + 1 := Finset.mem_range.mp hi
    have hj_mem : 1 + i ∈ Finset.Icc 1 (max 3 (d + 1)) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htj := term_le_exogEnvelope θ ref yStar w t hj_mem
    have harg : t + 1 + (i : ℤ) = t + ((1 + i : ℕ) : ℤ) := by push_cast; ring
    rw [harg]
    linarith [abs_nonneg (weightedOutput ref yStar (t + d + ((1 + i : ℕ) : ℤ))),
      abs_nonneg (w (t + ((1 + i : ℕ) : ℤ))),
      abs_nonneg (filteredDisturbance θ ref w (t + ((1 + i : ℕ) : ℤ)))]
  · have harg : t + (d : ℤ) + 1 = t + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [harg]
    linarith [abs_nonneg (yStar (t + ((d + 1 : ℕ) : ℤ))),
      abs_nonneg (weightedOutput ref yStar (t + d + ((d + 1 : ℕ) : ℤ))),
      abs_nonneg (filteredDisturbance θ ref w (t + ((d + 1 : ℕ) : ℤ)))]
  · linarith [abs_nonneg (yStar (t + 1)), abs_nonneg (w (t + 1)),
      abs_nonneg (filteredDisturbance θ ref w (t + 1))]
  · linarith [abs_nonneg (yStar (t + 2)), abs_nonneg (w (t + 2)),
      abs_nonneg (filteredDisturbance θ ref w (t + 2))]
  · linarith [abs_nonneg (yStar (t + 3)), abs_nonneg (w (t + 3)),
      abs_nonneg (filteredDisturbance θ ref w (t + 3))]
  · linarith [abs_nonneg (yStar (t + 1)), abs_nonneg (weightedOutput ref yStar (t + d + 1)),
      abs_nonneg (filteredDisturbance θ ref w (t + 1))]
  · linarith [abs_nonneg (yStar (t + 2)), abs_nonneg (weightedOutput ref yStar (t + d + 2)),
      abs_nonneg (filteredDisturbance θ ref w (t + 2))]
  · linarith [abs_nonneg (yStar (t + 3)), abs_nonneg (weightedOutput ref yStar (t + d + 3)),
      abs_nonneg (filteredDisturbance θ ref w (t + 3))]
  · linarith [abs_nonneg (yStar (t + 2)), abs_nonneg (weightedOutput ref yStar (t + d + 2)),
      abs_nonneg (w (t + 2))]
  · linarith [abs_nonneg (yStar (t + 3)), abs_nonneg (weightedOutput ref yStar (t + d + 3)),
      abs_nonneg (w (t + 3))]

private lemma exists_crudeMat_compact_bound {n m d n' : ℕ} (hd : 1 ≤ d)
    {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ θ ∈ S_ab, ∀ θ₁ ∈ S, ∀ θ₂ ∈ S,
        matOpNorm (crudeMatA2 hd θ ref θ₁ θ₂) ≤ c₁ ∧
          ‖crudeMatB5 hd θ ref θ₁ θ₂‖ ≤ c₁ ∧
          ‖crudeMatB6 hd θ ref θ₁ θ₂‖ ≤ c₁ ∧
          ‖crudeMatB7 hd θ ref θ₂‖ ≤ c₁ ∧
          ‖crudeMatB8 hd θ ref θ₂‖ ≤ c₁ := by
  have hSab_comp : IsCompact S_ab := hSab.1
  rcases (isAdmissiblePredictorSet_iff hd (predictorParamSet S_ab ref) S).mp hS with
    ⟨hS_comp, _, _, hS_β0⟩
  let K : Set (PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d))) := S_ab ×ˢ (S ×ˢ S)
  have hK_comp : IsCompact K := hSab_comp.prod (hS_comp.prod hS_comp)
  have hK_sub : K ⊆ {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0} := by
    rintro ⟨θ, θ₁, θ₂⟩ ⟨_, h₁, h₂⟩
    exact ⟨hS_β0 θ₁ h₁, hS_β0 θ₂ h₂⟩
  have hK_sub2 : K ⊆ {p | beta0Coord hd p.2.2 ≠ 0} := fun p hp ↦ (hK_sub hp).2
  have hproj2 : Continuous (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d)) ↦ (p.1, p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  obtain ⟨C_A2, hC_A2⟩ := (hK_comp.image_of_continuousOn
    (continuous_matOpNorm.comp_continuousOn
      ((continuousOn_crudeMatA2 hd ref).mono hK_sub))).bddAbove
  obtain ⟨C_B5, hC_B5⟩ := (hK_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn ((continuousOn_crudeMatB5 hd ref).mono hK_sub))).bddAbove
  obtain ⟨C_B6, hC_B6⟩ := (hK_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn ((continuousOn_crudeMatB6 hd ref).mono hK_sub))).bddAbove
  obtain ⟨C_B7, hC_B7⟩ := (hK_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn
      ((continuousOn_crudeMatB7 hd ref).comp hproj2.continuousOn hK_sub2))).bddAbove
  obtain ⟨C_B8, hC_B8⟩ := (hK_comp.image_of_continuousOn
    (continuous_norm.comp_continuousOn
      ((continuousOn_crudeMatB8 hd ref).comp hproj2.continuousOn hK_sub2))).bddAbove
  let c₁ : ℝ := max 1 (max C_A2 (max C_B5 (max C_B6 (max C_B7 C_B8))))
  have hc₁_ge : 1 ≤ c₁ := le_max_left _ _
  have hc₁_A2 : C_A2 ≤ c₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hc₁_B5 : C_B5 ≤ c₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hc₁_B6 : C_B6 ≤ c₁ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hc₁_B7 : C_B7 ≤ c₁ :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have hc₁_B8 : C_B8 ≤ c₁ :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨c₁, hc₁_ge, fun θ hθ θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  have hp : (θ, θ₁, θ₂) ∈ K := ⟨hθ, hθ₁, hθ₂⟩
  exact ⟨(hC_A2 ⟨_, hp, rfl⟩).trans hc₁_A2,
    (hC_B5 ⟨_, hp, rfl⟩).trans hc₁_B5,
    (hC_B6 ⟨_, hp, rfl⟩).trans hc₁_B6,
    (hC_B7 ⟨_, hp, rfl⟩).trans hc₁_B7,
    (hC_B8 ⟨_, hp, rfl⟩).trans hc₁_B8⟩

/-- **Bound Eq. (31) on $\Delta(t)$**: for $t \ge t_0$,
$\|\Delta(t)\| \le c_1^2 \sum_{j=2}^{d+1} \|\nu(t + j)\|$. -/
theorem norm_betterDeltaMat_le {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} (δ : WithTop ℝ)
    {θ : PlantParams n m} (ref : RefModelParams n' d)
    (hS : IsAdmissiblePredictorSet hd S_αβ S) {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₁_bound : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, matOpNorm (crudeMatA2 hd θ ref θ₁ θ₂) ≤ c₁)
    (hθ₀ : θ₀ ∈ S)
    (hcl_ref : ∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s)
    (hcl_est : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    (hcl_ctrl : ∀ s ≥ t₀ + 1, u s = mracControlLaw hd ref y u r (θHat s) s)
    {t : ℤ} (ht : t₀ ≤ t) :
    matOpNorm (betterDeltaMat hd hn' S δ θ ref y yStar u θHat t) ≤
      c₁ ^ 2 * ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖ := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, _⟩
  have hSne : S.Nonempty := ⟨θ₀, hθ₀⟩
  have hmem : ∀ s : ℤ, t₀ ≤ s → θHat s ∈ S := fun s hs ↦
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl_est hs
  have htilde := norm_tildeDeltaMat_le hd hn' δ ref hS hθ₀
    hcl_ref hcl_est hcl_ctrl (t := t + d + 2) (by omega)
  have hsum_shift :
      ∑ j ∈ Finset.Icc 1 d, ‖estimatorUpdateVec S δ ref y u θHat (t + d + 2 - j)‖ =
        ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖ := by
    have himg : Finset.Icc 2 (d + 1) =
        Finset.image (fun j ↦ d + 2 - j) (Finset.Icc 1 d) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨d + 2 - k, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
        omega
    rw [himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ d + 2 := by have hmem_j := (Finset.mem_Icc.mp hj).2; omega
      have harg : t + (d : ℤ) + 2 - (j : ℤ) = t + ((d + 2 - j : ℕ) : ℤ) := by omega
      rw [harg]
    · intro a ha b hb hab
      dsimp only at hab
      have ha_le : a ≤ d + 2 := by have := (Finset.mem_Icc.mp ha).2; omega
      have hb_le : b ≤ d + 2 := by have := (Finset.mem_Icc.mp hb).2; omega
      omega
  rw [hsum_shift] at htilde
  have hA_t := hc₁_bound (θHat (t + 1)) (hmem (t + 1) (by omega)) (θHat (t + 2))
    (hmem (t + 2) (by omega))
  have hA_t1 := hc₁_bound (θHat (t + 2)) (hmem (t + 2) (by omega)) (θHat (t + 3))
    (hmem (t + 3) (by omega))
  calc matOpNorm (betterDeltaMat hd hn' S δ θ ref y yStar u θHat t)
      ≤ matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2)) *
          matOpNorm (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)) *
            crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2))) := matOpNorm_mul_le _ _
    _ ≤ matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2)) *
          (matOpNorm (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3))) *
            matOpNorm (crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))) :=
        mul_le_mul_of_nonneg_left (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
    _ ≤ (∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖) *
          (c₁ * c₁) :=
        mul_le_mul htilde (mul_le_mul hA_t1 hA_t (matOpNorm_nonneg _) hc₁)
          (mul_nonneg (matOpNorm_nonneg _) (matOpNorm_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ = c₁ ^ 2 * ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖ := by
        ring

/-- **Bound Eq. (32) on $\bar{\eta}(t)$**: given uniform crude-model, deadzone-residual, and
output-coefficient bounds, $\|\bar{\eta}(t)\| \le c_2 (1 + \sum_{j=2}^{d+1} \|\nu(t + j)\|)
\tilde{w}(t)$. -/
theorem norm_betterExogVec_le {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (hn'n : n' ≤ n) {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} (δ : WithTop ℝ)
    {θ : PlantParams n m} (ref : RefModelParams n' d)
    (hS : IsAdmissiblePredictorSet hd S_αβ S) {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    {c₁ b_min Ca C_res c₂ : ℝ} (hc₁ : 1 ≤ c₁) (hb_min : 0 < b_min) (hCa_pos : 0 ≤ Ca)
    (hC_res : 0 ≤ C_res)
    (hb0_lb : b_min ≤ |θ.b0|)
    (hCa_bound : ∀ i ≤ d, |θ.aCoeff i| ≤ Ca)
    (hc₁_bound : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S,
      matOpNorm (crudeMatA2 hd θ ref θ₁ θ₂) ≤ c₁ ∧
        ‖crudeMatB5 hd θ ref θ₁ θ₂‖ ≤ c₁ ∧
        ‖crudeMatB6 hd θ ref θ₁ θ₂‖ ≤ c₁ ∧
        ‖crudeMatB7 hd θ ref θ₂‖ ≤ c₁ ∧
        ‖crudeMatB8 hd θ ref θ₂‖ ≤ c₁)
    (hres_bound_pt : ∀ t ≥ t₀ + d + 1,
      |deadzoneResid S δ ref y yStar u θHat t| ≤ C_res * |filteredDisturbance θ ref w (t - d)|)
    (hc₂_eta : 1 + (1 / b_min) * ((d + 1 : ℝ) * Ca + 1) + C_res ≤ c₂)
    (hc₂_crude : c₁ * (9 * c₁ + 1) ≤ c₂)
    (hθ₀ : θ₀ ∈ S)
    (hcl_ref : ∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s)
    (hcl_est : SatisfiesEstimator S δ ref t₀ θ₀ y u θHat)
    (hcl_ctrl : ∀ s ≥ t₀ + 1, u s = mracControlLaw hd ref y u r (θHat s) s)
    {t : ℤ} (ht : t₀ ≤ t) :
    ‖betterExogVec hd hn' S δ θ ref y yStar u w θHat t‖ ≤
      c₂ * (1 + ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖) *
        exogEnvelope θ ref yStar w t := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, _⟩
  have hSne : S.Nonempty := ⟨θ₀, hθ₀⟩
  have hmem : ∀ s : ℤ, t₀ ≤ s → θHat s ∈ S := fun s hs ↦
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl_est hs
  have hb0_ne : θ.b0 ≠ 0 := abs_pos.mp (lt_of_lt_of_le hb_min hb0_lb)
  set C_eta : ℝ := 1 + (1 / b_min) * ((d + 1 : ℝ) * Ca + 1)
  set C_crude : ℝ := c₁ * (9 * c₁ + 1)
  have htilde := norm_tildeDeltaMat_le hd hn' δ ref hS hθ₀
    hcl_ref hcl_est hcl_ctrl (t := t + d + 2) (by omega)
  have hsum_shift :
      ∑ j ∈ Finset.Icc 1 d, ‖estimatorUpdateVec S δ ref y u θHat (t + d + 2 - j)‖ =
        ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖ := by
    have himg : Finset.Icc 2 (d + 1) =
        Finset.image (fun j ↦ d + 2 - j) (Finset.Icc 1 d) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨d + 2 - k, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
        omega
    rw [himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ d + 2 := by have hmem_j := (Finset.mem_Icc.mp hj).2; omega
      have harg : t + (d : ℤ) + 2 - (j : ℤ) = t + ((d + 2 - j : ℕ) : ℤ) := by omega
      rw [harg]
    · intro a ha b hb hab
      dsimp only at hab
      have ha_lt := (Finset.mem_Icc.mp ha).2
      have hb_lt := (Finset.mem_Icc.mp hb).2
      omega
  rw [hsum_shift] at htilde
  have hcomp := exogEnvelope_component_bounds θ ref yStar w t
  have hgood_exog : ‖goodExogVec d n' θ yStar w t‖ ≤ C_eta * exogEnvelope θ ref yStar w t := by
    have hsum_vec : goodExogVec d n' θ yStar w t =
        yStar (t + 1) • stdBasisVec (augDim n m d n') ⟨0, by rw [augDim_def]; omega⟩ +
        ((1 / θ.b0) * ((∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
            w (t + d + 1))) • stdBasisVec (augDim n m d n') ⟨n, by rw [augDim_def]; omega⟩ := by
      ext i
      simp only [goodExogVec_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, stdBasisVec_apply, Fin.ext_iff]
      have hn0 : (0 : ℕ) ≠ n := by omega
      by_cases hi0 : i.1 = 0
      · simp [hi0, hn0]
      · by_cases hin : i.1 = n
        · simp [hin, hn0.symm]
        · simp [hi0, hin]
    have hcoeff2 : |(1 / θ.b0) * ((∑ i ∈ Finset.range (d + 1),
          θ.aCoeff (d - i) * yStar (t + 1 + i)) - w (t + d + 1))| ≤
        (1 / b_min) * ((d + 1 : ℝ) * Ca + 1) * exogEnvelope θ ref yStar w t := by
      rw [abs_mul, abs_one_div]
      have hb_inv : 1 / |θ.b0| ≤ 1 / b_min :=
        one_div_le_one_div_of_le hb_min (hb0_lb)
      have hnum : |(∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
            w (t + d + 1)| ≤
          ((d + 1 : ℝ) * Ca + 1) * exogEnvelope θ ref yStar w t := by
        have hsum_le : |∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)| ≤
            (d + 1 : ℝ) * Ca * exogEnvelope θ ref yStar w t := by
          calc |∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)|
              ≤ ∑ i ∈ Finset.range (d + 1), |θ.aCoeff (d - i) * yStar (t + 1 + i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i ∈ Finset.range (d + 1), |θ.aCoeff (d - i)| * |yStar (t + 1 + i)| := by
                refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
            _ ≤ ∑ i ∈ Finset.range (d + 1), Ca * exogEnvelope θ ref yStar w t := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hi_lt : i < d + 1 := Finset.mem_range.mp hi
                exact mul_le_mul (hCa_bound (d - i) (by omega)) (hcomp.2.1 i hi)
                  (abs_nonneg _) hCa_pos
            _ = (d + 1 : ℝ) * Ca * exogEnvelope θ ref yStar w t := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        calc |(∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
                w (t + d + 1)|
            ≤ |∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)| +
                |w (t + d + 1)| := abs_sub _ _
          _ ≤ (d + 1 : ℝ) * Ca * exogEnvelope θ ref yStar w t + exogEnvelope θ ref yStar w t :=
              add_le_add hsum_le hcomp.2.2.1
          _ = ((d + 1 : ℝ) * Ca + 1) * exogEnvelope θ ref yStar w t := by ring
      calc 1 / |θ.b0| * |(∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
              w (t + d + 1)|
          ≤ (1 / b_min) * (((d + 1 : ℝ) * Ca + 1) * exogEnvelope θ ref yStar w t) :=
            mul_le_mul hb_inv hnum (abs_nonneg _) (by positivity)
        _ = (1 / b_min) * ((d + 1 : ℝ) * Ca + 1) * exogEnvelope θ ref yStar w t := by ring
    rw [hsum_vec]
    calc ‖yStar (t + 1) • stdBasisVec (augDim n m d n') ⟨0, by rw [augDim_def]; omega⟩ +
            ((1 / θ.b0) * ((∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
              w (t + d + 1))) • stdBasisVec (augDim n m d n') ⟨n, by rw [augDim_def]; omega⟩‖
        ≤ ‖yStar (t + 1) • stdBasisVec (augDim n m d n') ⟨0, by rw [augDim_def]; omega⟩‖ +
            ‖((1 / θ.b0) * ((∑ i ∈ Finset.range (d + 1),
              θ.aCoeff (d - i) * yStar (t + 1 + i)) - w (t + d + 1))) •
              stdBasisVec (augDim n m d n') ⟨n, by rw [augDim_def]; omega⟩‖ := norm_add_le _ _
      _ = |yStar (t + 1)| + |(1 / θ.b0) * ((∑ i ∈ Finset.range (d + 1),
              θ.aCoeff (d - i) * yStar (t + 1 + i)) - w (t + d + 1))| := by
            simp [norm_smul, Real.norm_eq_abs, norm_stdBasisVec]
      _ ≤ exogEnvelope θ ref yStar w t +
            (1 / b_min) * ((d + 1 : ℝ) * Ca + 1) * exogEnvelope θ ref yStar w t :=
          add_le_add hcomp.1 hcoeff2
      _ = C_eta * exogEnvelope θ ref yStar w t := by dsimp [C_eta]; ring
  have hres_bound : ‖deadzoneResid S δ ref y yStar u θHat (t + d + 2) • eTop n m d n' hn'‖ ≤
      C_res * exogEnvelope θ ref yStar w t := by
    rw [norm_smul, Real.norm_eq_abs, norm_eTop, mul_one]
    have hr := hres_bound_pt (t + d + 2) (by omega)
    have harg : t + (d : ℤ) + 2 - (d : ℤ) = t + 2 := by ring
    rw [harg] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left hcomp.2.2.2.2.2.2.2.2.2.1 hC_res)
  have hstep_bound : ∀ s : ℤ, t₀ ≤ s →
      (matOpNorm (crudeMatA2 hd θ ref (θHat (s + 1)) (θHat (s + 2))) ≤ c₁ ∧
       ‖crudeMatB5 hd θ ref (θHat (s + 1)) (θHat (s + 2))‖ ≤ c₁ ∧
       ‖crudeMatB6 hd θ ref (θHat (s + 1)) (θHat (s + 2))‖ ≤ c₁ ∧
       ‖crudeMatB7 hd θ ref (θHat (s + 2))‖ ≤ c₁ ∧
       ‖crudeMatB8 hd θ ref (θHat (s + 2))‖ ≤ c₁) := fun s hs ↦
    hc₁_bound (θHat (s + 1)) (hmem (s + 1) (by omega)) (θHat (s + 2)) (hmem (s + 2) (by omega))
  have hcrude0_norm : ‖crudeExogStep hd hn' θ ref yStar w θHat t‖ ≤
      (4 * c₁ + 1) * exogEnvelope θ ref yStar w t := by
    dsimp [crudeExogStep]
    have hB := hstep_bound t ht
    calc ‖weightedOutput ref yStar (t + d + 1) • crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
          w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
          weightedOutput ref yStar (t + d + 2) • crudeMatB7 hd θ ref (θHat (t + 2)) +
          w (t + 2) • crudeMatB8 hd θ ref (θHat (t + 2)) +
          filteredDisturbance θ ref w (t + 2) • eTop n m d n' hn'‖
        ≤ |weightedOutput ref yStar (t + d + 1)| *
            ‖crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2))‖ +
          |w (t + 1)| * ‖crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2))‖ +
          |weightedOutput ref yStar (t + d + 2)| * ‖crudeMatB7 hd θ ref (θHat (t + 2))‖ +
          |w (t + 2)| * ‖crudeMatB8 hd θ ref (θHat (t + 2))‖ +
          |filteredDisturbance θ ref w (t + 2)| * ‖eTop n m d n' hn'‖ := by
            have hn5 := norm_add_le
              (weightedOutput ref yStar (t + d + 1) •
                crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
                w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
                weightedOutput ref yStar (t + d + 2) • crudeMatB7 hd θ ref (θHat (t + 2)) +
                w (t + 2) • crudeMatB8 hd θ ref (θHat (t + 2)))
              (filteredDisturbance θ ref w (t + 2) • eTop n m d n' hn')
            have hn4 := norm_add_le
              (weightedOutput ref yStar (t + d + 1) •
                crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
                w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
                weightedOutput ref yStar (t + d + 2) • crudeMatB7 hd θ ref (θHat (t + 2)))
              (w (t + 2) • crudeMatB8 hd θ ref (θHat (t + 2)))
            have hn3 := norm_add_le
              (weightedOutput ref yStar (t + d + 1) •
                crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
                w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
              (weightedOutput ref yStar (t + d + 2) • crudeMatB7 hd θ ref (θHat (t + 2)))
            have hn2 := norm_add_le
              (weightedOutput ref yStar (t + d + 1) •
                crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
              (w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
            simp only [norm_smul, Real.norm_eq_abs] at hn5 hn4 hn3 hn2
            linarith
      _ ≤ exogEnvelope θ ref yStar w t * c₁ + exogEnvelope θ ref yStar w t * c₁ +
          exogEnvelope θ ref yStar w t * c₁ + exogEnvelope θ ref yStar w t * c₁ +
          exogEnvelope θ ref yStar w t * 1 := by
            rw [norm_eTop]
            refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
            · exact mul_le_mul hcomp.2.2.2.1 hB.2.1 (norm_nonneg _)
                (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul hcomp.2.2.2.2.2.2.1 hB.2.2.1 (norm_nonneg _)
                (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul hcomp.2.2.2.2.1 hB.2.2.2.1 (norm_nonneg _)
                (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul hcomp.2.2.2.2.2.2.2.1 hB.2.2.2.2 (norm_nonneg _)
                (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul_of_nonneg_right hcomp.2.2.2.2.2.2.2.2.2.1 zero_le_one
      _ = (4 * c₁ + 1) * exogEnvelope θ ref yStar w t := by ring
  have hcrude1_norm : ‖crudeExogStep hd hn' θ ref yStar w θHat (t + 1)‖ ≤
      (4 * c₁ + 1) * exogEnvelope θ ref yStar w t := by
    dsimp [crudeExogStep]
    have hB := hstep_bound (t + 1) (by omega)
    have ht1 : t + 1 + 1 = t + 2 := by ring
    have ht2 : t + 1 + 2 = t + 3 := by ring
    have htd1 : t + 1 + (d : ℤ) + 1 = t + d + 2 := by ring
    have htd2 : t + 1 + (d : ℤ) + 2 = t + d + 3 := by ring
    rw [ht1, ht2, htd1, htd2]
    calc ‖weightedOutput ref yStar (t + d + 2) • crudeMatB5 hd θ ref (θHat (t + 2)) (θHat (t + 3)) +
          w (t + 2) • crudeMatB6 hd θ ref (θHat (t + 2)) (θHat (t + 3)) +
          weightedOutput ref yStar (t + d + 3) • crudeMatB7 hd θ ref (θHat (t + 3)) +
          w (t + 3) • crudeMatB8 hd θ ref (θHat (t + 3)) +
          filteredDisturbance θ ref w (t + 3) • eTop n m d n' hn'‖
        ≤ |weightedOutput ref yStar (t + d + 2)| *
            ‖crudeMatB5 hd θ ref (θHat (t + 2)) (θHat (t + 3))‖ +
          |w (t + 2)| * ‖crudeMatB6 hd θ ref (θHat (t + 2)) (θHat (t + 3))‖ +
          |weightedOutput ref yStar (t + d + 3)| * ‖crudeMatB7 hd θ ref (θHat (t + 3))‖ +
          |w (t + 3)| * ‖crudeMatB8 hd θ ref (θHat (t + 3))‖ +
          |filteredDisturbance θ ref w (t + 3)| * ‖eTop n m d n' hn'‖ := by
            have hn5 := norm_add_le
              (weightedOutput ref yStar (t + d + 2) •
                crudeMatB5 hd θ ref (θHat (t + 2)) (θHat (t + 3)) +
                w (t + 2) • crudeMatB6 hd θ ref (θHat (t + 2)) (θHat (t + 3)) +
                weightedOutput ref yStar (t + d + 3) • crudeMatB7 hd θ ref (θHat (t + 3)) +
                w (t + 3) • crudeMatB8 hd θ ref (θHat (t + 3)))
              (filteredDisturbance θ ref w (t + 3) • eTop n m d n' hn')
            have hn4 := norm_add_le
              (weightedOutput ref yStar (t + d + 2) •
                crudeMatB5 hd θ ref (θHat (t + 2)) (θHat (t + 3)) +
                w (t + 2) • crudeMatB6 hd θ ref (θHat (t + 2)) (θHat (t + 3)) +
                weightedOutput ref yStar (t + d + 3) • crudeMatB7 hd θ ref (θHat (t + 3)))
              (w (t + 3) • crudeMatB8 hd θ ref (θHat (t + 3)))
            have hn3 := norm_add_le
              (weightedOutput ref yStar (t + d + 2) •
                crudeMatB5 hd θ ref (θHat (t + 2)) (θHat (t + 3)) +
                w (t + 2) • crudeMatB6 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
              (weightedOutput ref yStar (t + d + 3) • crudeMatB7 hd θ ref (θHat (t + 3)))
            have hn2 := norm_add_le
              (weightedOutput ref yStar (t + d + 2) •
                crudeMatB5 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
              (w (t + 2) • crudeMatB6 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
            simp only [norm_smul, Real.norm_eq_abs] at hn5 hn4 hn3 hn2
            linarith
      _ ≤ exogEnvelope θ ref yStar w t * c₁ + exogEnvelope θ ref yStar w t * c₁ +
          exogEnvelope θ ref yStar w t * c₁ + exogEnvelope θ ref yStar w t * c₁ +
          exogEnvelope θ ref yStar w t * 1 := by
            rw [norm_eTop]
            refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
            · exact mul_le_mul hcomp.2.2.2.2.1 (by simpa [ht1, ht2] using hB.2.1) (norm_nonneg _)
                (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul hcomp.2.2.2.2.2.2.2.1 (by simpa [ht1, ht2] using hB.2.2.1)
                (norm_nonneg _) (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul hcomp.2.2.2.2.2.1 (by simpa [ht2] using hB.2.2.2.1)
                (norm_nonneg _) (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul hcomp.2.2.2.2.2.2.2.2.1 (by simpa [ht2] using hB.2.2.2.2)
                (norm_nonneg _) (exogEnvelope_nonneg θ ref yStar w t)
            · exact mul_le_mul_of_nonneg_right hcomp.2.2.2.2.2.2.2.2.2.2 zero_le_one
      _ = (4 * c₁ + 1) * exogEnvelope θ ref yStar w t := by ring
  have hbracket :
      ‖matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
          (crudeExogStep hd hn' θ ref yStar w θHat t) +
        crudeExogStep hd hn' θ ref yStar w θHat (t + 1)‖ ≤
      C_crude * exogEnvelope θ ref yStar w t := by
    have hA2 := (hstep_bound (t + 1) (by omega)).1
    have hA2' : matOpNorm (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3))) ≤ c₁ := by
      simpa [add_assoc] using hA2
    have hmul : ‖matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
        (crudeExogStep hd hn' θ ref yStar w θHat t)‖ ≤
        c₁ * ((4 * c₁ + 1) * exogEnvelope θ ref yStar w t) := by
      calc ‖matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
              (crudeExogStep hd hn' θ ref yStar w θHat t)‖
          ≤ matOpNorm (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3))) *
              ‖crudeExogStep hd hn' θ ref yStar w θHat t‖ := norm_matMulVec_le _ _
        _ ≤ c₁ * ((4 * c₁ + 1) * exogEnvelope θ ref yStar w t) :=
            mul_le_mul hA2' hcrude0_norm (norm_nonneg _) (by linarith)
    calc ‖matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
            (crudeExogStep hd hn' θ ref yStar w θHat t) +
          crudeExogStep hd hn' θ ref yStar w θHat (t + 1)‖
        ≤ ‖matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
            (crudeExogStep hd hn' θ ref yStar w θHat t)‖ +
          ‖crudeExogStep hd hn' θ ref yStar w θHat (t + 1)‖ := norm_add_le _ _
      _ ≤ c₁ * ((4 * c₁ + 1) * exogEnvelope θ ref yStar w t) +
            (4 * c₁ + 1) * exogEnvelope θ ref yStar w t := add_le_add hmul hcrude1_norm
      _ ≤ C_crude * exogEnvelope θ ref yStar w t := by
          have he := exogEnvelope_nonneg θ ref yStar w t
          have hcoef : c₁ * (4 * c₁ + 1) + (4 * c₁ + 1) ≤ C_crude := by
            dsimp [C_crude]
            nlinarith
          calc c₁ * ((4 * c₁ + 1) * exogEnvelope θ ref yStar w t) +
                (4 * c₁ + 1) * exogEnvelope θ ref yStar w t
              = (c₁ * (4 * c₁ + 1) + (4 * c₁ + 1)) * exogEnvelope θ ref yStar w t := by ring
            _ ≤ C_crude * exogEnvelope θ ref yStar w t := mul_le_mul_of_nonneg_right hcoef he
  dsimp [betterExogVec]
  set Sν := ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖
  have hSν : 0 ≤ Sν := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hm_tilde :
      ‖matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2))
        (matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
            (crudeExogStep hd hn' θ ref yStar w θHat t) +
          crudeExogStep hd hn' θ ref yStar w θHat (t + 1))‖ ≤
      Sν * (C_crude * exogEnvelope θ ref yStar w t) := by
    calc _ ≤ matOpNorm (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2)) *
            ‖matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
                (crudeExogStep hd hn' θ ref yStar w θHat t) +
              crudeExogStep hd hn' θ ref yStar w θHat (t + 1)‖ := norm_matMulVec_le _ _
      _ ≤ Sν * (C_crude * exogEnvelope θ ref yStar w t) :=
          mul_le_mul htilde hbracket (norm_nonneg _) hSν
  calc ‖goodExogVec d n' θ yStar w t +
        deadzoneResid S δ ref y yStar u θHat (t + d + 2) • eTop n m d n' hn' +
        matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2))
          (matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
              (crudeExogStep hd hn' θ ref yStar w θHat t) +
            crudeExogStep hd hn' θ ref yStar w θHat (t + 1))‖
      ≤ ‖goodExogVec d n' θ yStar w t‖ +
        ‖deadzoneResid S δ ref y yStar u θHat (t + d + 2) • eTop n m d n' hn'‖ +
        ‖matMulVec (tildeDeltaMat hn' S δ ref y yStar u θHat (t + d + 2))
          (matMulVec (crudeMatA2 hd θ ref (θHat (t + 2)) (θHat (t + 3)))
              (crudeExogStep hd hn' θ ref yStar w θHat t) +
            crudeExogStep hd hn' θ ref yStar w θHat (t + 1))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C_eta * exogEnvelope θ ref yStar w t + C_res * exogEnvelope θ ref yStar w t +
        Sν * (C_crude * exogEnvelope θ ref yStar w t) :=
        add_le_add (add_le_add hgood_exog hres_bound) hm_tilde
    _ = ((C_eta + C_res) + Sν * C_crude) * exogEnvelope θ ref yStar w t := by ring
    _ ≤ (c₂ + Sν * c₂) * exogEnvelope θ ref yStar w t := by
        refine mul_le_mul_of_nonneg_right ?_ (exogEnvelope_nonneg θ ref yStar w t)
        exact add_le_add hc₂_eta (mul_le_mul_of_nonneg_left hc₂_crude hSν)
    _ = c₂ * (1 + Sν) * exogEnvelope θ ref yStar w t := by ring

/-- **Proposition 3 with post-initial control ($t \ge t_0 + 1$)**:
there exists $c_2 \ge 1$ (independent of $t_0, \theta_0, \theta, r, w, \delta$)
such that along every trajectory satisfying the plant, reference model, estimator, and
control law for $s \ge t_0 + 1$, the better model equation Eq. (30), perturbation
bound Eq. (31), and exogenous bound Eq. (32) hold for all $t \ge t_0$. -/
theorem exists_betterModel_bound_of_ctrl_succ {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)}
    (hSab : IsAdmissiblePlantSet S_ab) (ref : RefModelParams n' d)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ (t₀ : ℤ) (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsValidDeadzone δ →
        (∀ s ≥ t₀ - d + 2, SatisfiesPlant d θ y u w s) →
        (∀ s ≥ t₀ + d, SatisfiesRefModel ref yStar r s) →
        SatisfiesEstimator S δ ref t₀ θ₀ y u θHat →
        (∀ s ≥ t₀ + 1, u s = mracControlLaw hd ref y u r (θHat s) s) →
        ∀ t : ℤ, t₀ ≤ t →
          augRegressorVec n m d n' y yStar u (t + 1) =
            matMulVec
                (augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat t)
                (augRegressorVec n m d n' y yStar u t) +
              betterExogVec hd hn' S δ θ ref y yStar u w θHat t ∧
          matOpNorm (betterDeltaMat hd hn' S δ θ ref y yStar u θHat t) ≤
            c₂ * ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖ ∧
          ‖betterExogVec hd hn' S δ θ ref y yStar u w θHat t‖ ≤
            c₂ * (1 + ∑ j ∈ Finset.Icc 2 (d + 1),
                ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖) *
              exogEnvelope θ ref yStar w t := by
  have hS_ne : S.Nonempty := by
    obtain ⟨θ_ex, hθ_ex⟩ := hSab.2.1
    exact ⟨predictorParam θ_ex ref, (isAdmissiblePredictorSet_iff hd _ S).mp hS |>.2.2.1
      ⟨θ_ex, hθ_ex, rfl⟩⟩
  obtain ⟨c₁, hc₁, hcrude⟩ := exists_crudeMat_compact_bound hd hSab ref hS
  obtain ⟨C_res, hC_res, hres⟩ := exists_abs_deadzoneResid_le hd hn'n hS hS_ne
  obtain ⟨b_min, hb_min, hb0_lb⟩ := exists_pos_le_abs_b0_of_isAdmissiblePlantSet hSab
  obtain ⟨Ca, hCa_pos, hCa⟩ :
      ∃ Ca : ℝ, 0 < Ca ∧ ∀ θ ∈ S_ab, ∀ i ≤ d, |θ.aCoeff i| ≤ Ca := by
    let f : PlantParams n m → ℝ := fun θ ↦ 1 + ∑ i ∈ Finset.range (d + 1), |θ.aCoeff i|
    have hf : Continuous f := continuous_const.add (continuous_finset_sum_vec _ fun i _ ↦
      continuous_abs.comp (PlantParams.continuous_aCoeff i))
    have hcont : ContinuousOn f S_ab := hf.continuousOn
    obtain ⟨θm, _, hmax⟩ := hSab.1.exists_isMaxOn hSab.2.1 hcont
    refine ⟨f θm, by
      dsimp [f]
      linarith [Finset.sum_nonneg (s := Finset.range (d + 1)) fun i _ ↦
        abs_nonneg (θm.aCoeff i)], fun θ hθ i hi ↦ ?_⟩
    have hmem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : |θ.aCoeff i| ≤ ∑ k ∈ Finset.range (d + 1), |θ.aCoeff k| :=
      Finset.single_le_sum (f := fun k ↦ |θ.aCoeff k|) (fun _ _ ↦ abs_nonneg _) hmem
    have hle : |θ.aCoeff i| ≤ f θ := by
      dsimp [f]
      linarith
    exact hle.trans (hmax hθ)
  set C_eta : ℝ := 1 + (1 / b_min) * ((d + 1 : ℝ) * Ca + 1)
  set C_crude : ℝ := c₁ * (9 * c₁ + 1)
  set c₂ := max 1 (max (c₁ ^ 2) (max (C_eta + C_res) C_crude))
  have hc₂_ge1 : 1 ≤ c₂ := le_max_left _ _
  have hc₁_sq : c₁ ^ 2 ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hC_eta_res : C_eta + C_res ≤ c₂ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC_crude : C_crude ≤ c₂ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨c₂, hc₂_ge1, fun t₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hδ hplant href hest hctrl t ht ↦ ?_⟩
  have hb0_ne : θ.b0 ≠ 0 := (hSab.2.2.1 θ hθ).1
  have hpred_mem : predictorParam θ ref ∈ S :=
    (isAdmissiblePredictorSet_iff hd _ S).mp hS |>.2.2.1 ⟨θ, hθ, rfl⟩
  have hbetter := augRegressorVec_add_one_better hn hd hn' hn'n δ hb0_ne ref hS hθ₀
    hplant href hest hctrl ht
  have hΔ := (norm_betterDeltaMat_le hd hn' δ ref hS (by linarith)
    (fun θ₁ h₁ θ₂ h₂ ↦ (hcrude θ hθ θ₁ h₁ θ₂ h₂).1) hθ₀ href hest hctrl ht).trans
    (mul_le_mul_of_nonneg_right hc₁_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hη := norm_betterExogVec_le hn hd hn' hn'n δ ref hS hc₁ hb_min hCa_pos.le
    hC_res.le (hb0_lb θ hθ) (hCa θ hθ) (fun θ₁ h₁ θ₂ h₂ ↦ hcrude θ hθ θ₁ h₁ θ₂ h₂)
    (fun s hs ↦ hres δ θ ref t₀ θ₀ y yStar u r w θHat hpred_mem hθ₀ hδ hplant href hest hctrl
      s hs)
    hC_eta_res hC_crude hθ₀ href hest hctrl ht
  exact ⟨hbetter, hΔ, hη⟩

/-- **Proposition 3**: there exists $c_2 \ge 1$ (independent of $t_0, x_0,
\theta_0, \theta, r, w$, and $\delta \in (0, \infty]$) such that along every closed-loop trajectory,
$\overline{\phi}(t+1) = [\widetilde{A}_g(\theta) + \Delta(t)]\overline{\phi}(t) + \bar{\eta}(t)$
with $\|\Delta(t)\| \le c_2 \sum_{j=2}^{d+1} \|\nu(t+j)\|$ and
$\|\bar{\eta}(t)\| \le c_2 (1 + \sum_{j=2}^{d+1} \|\nu(t+j)\|) \tilde{w}(t)$. -/
theorem exists_betterModel_bound {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (hn'n : n' ≤ n) {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d) {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S) :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → IsBoundedSeq w →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        ∀ t : ℤ, t₀ ≤ t →
          augRegressorVec n m d n' y yStar u (t + 1) =
            matMulVec
                (augGoodModelMat θ ref + betterDeltaMat hd hn' S δ θ ref y yStar u θHat t)
                (augRegressorVec n m d n' y yStar u t) +
              betterExogVec hd hn' S δ θ ref y yStar u w θHat t ∧
          matOpNorm (betterDeltaMat hd hn' S δ θ ref y yStar u θHat t) ≤
            c₂ * ∑ j ∈ Finset.Icc 2 (d + 1), ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖ ∧
          ‖betterExogVec hd hn' S δ θ ref y yStar u w θHat t‖ ≤
            c₂ * (1 + ∑ j ∈ Finset.Icc 2 (d + 1),
                ‖estimatorUpdateVec S δ ref y u θHat (t + j)‖) *
              exogEnvelope θ ref yStar w t := by
  obtain ⟨c₂, hc₂, hgen⟩ := exists_betterModel_bound_of_ctrl_succ hn hd hn' hn'n hSab ref hS
  refine ⟨c₂, hc₂, fun t₀ _ θ₀ θ r w δ y yStar u θHat hθ₀ hθ _ _ hδ _ hcl t ht ↦ ?_⟩
  exact hgen t₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ hδ hcl.plant hcl.refModel hcl.estimator
    (fun s hs ↦ hcl.control s (by omega)) t ht

end Papers.arxiv_2109_10611
