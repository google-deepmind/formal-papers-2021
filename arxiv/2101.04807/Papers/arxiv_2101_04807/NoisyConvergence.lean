/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Yuan, Hui Zhang, Hongxia Wang,
   "Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence", arXiv:2101.04807 (v2),
   https://arxiv.org/abs/2101.04807, DOI: https://doi.org/10.1002/mma.7990. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Papers.arxiv_2101_04807.Convergence

/-!
# Noisy Linear Convergence of the SSKM Method

Formalization of the noisy Section 4.2 convergence analysis (``, `\eqref{n1}`, and
joint intended-domain non-vacuity witness) of Ziyang Yuan, Hui Zhang, and Hongxia Wang,
*Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence* (`arXiv:2101.04807v2`,
`docsiamart.tex`) under standard Lean axioms, reusing Mathlib's
`Pi` `ℓ_∞` norm `‖·‖` and `Matrix.maxRowL1Norm`.

## Main declarations

- **Noisy linear convergence (``)**:
  - `Papers.arxiv_2101_04807.bregmanDist_sskmRowStep_noisy_inexact_le`,
    `Papers.arxiv_2101_04807.bregmanDist_sskmRowStep_noisy_exact_le`,
    `Papers.arxiv_2101_04807.noisySupportGammaSup`,
    `Papers.arxiv_2101_04807.one_le_noisySupportGammaSup_and_le`,
    `Papers.arxiv_2101_04807.sskmContractionFactor_noisySupportGammaSup_nonneg`,
    `Papers.arxiv_2101_04807.conditional_noisy_bregmanDist_le_of_beta_eq_one`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_bregmanDist_expect_le_of_beta_eq_one`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_norm_expect_le_of_beta_eq_one`,
    `Papers.arxiv_2101_04807.conditional_noisy_bregmanDist_le`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_bregmanDist_expect_le`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_norm_expect_le`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_bregmanDist_expect_le_noisySupportGammaSup`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_norm_expect_le_noisySupportGammaSup`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_bregmanDist_expect_le_worstCase`,
    `Papers.arxiv_2101_04807.sskmStateDist_noisy_norm_expect_le_worstCase`.
- **Joint intended-domain non-vacuity witness**:
  - `Papers.arxiv_2101_04807.convergence_finThree_witness`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`, Section 4.2,
lines 544–613):
- Theorem `` (lines 544–612):
  - Special case `\beta_k = 1` (zero greedy selection mismatch, exact rate):
    `conditional_noisy_bregmanDist_le_of_beta_eq_one`,
    `sskmStateDist_noisy_bregmanDist_expect_le_of_beta_eq_one`,
    `sskmStateDist_noisy_norm_expect_le_of_beta_eq_one`.
  - General `1 \le \beta_k \le m` with Young parameter `\varepsilon \in (0, 1)` and
    deterministic support bounds `\Gamma_k` (plus parameter-free `noisySupportGammaSup` and
    worst-case `\Gamma_k = \beta_k` instantiations):
    `conditional_noisy_bregmanDist_le`,
    `sskmStateDist_noisy_bregmanDist_expect_le`,
    `sskmStateDist_noisy_norm_expect_le`,
    `sskmStateDist_noisy_bregmanDist_expect_le_noisySupportGammaSup`,
    `sskmStateDist_noisy_norm_expect_le_noisySupportGammaSup`,
    `sskmStateDist_noisy_bregmanDist_expect_le_worstCase`,
    `sskmStateDist_noisy_norm_expect_le_worstCase`.

## Formalization notes

1. Theorem `` (`lines 547, 549, 592–597`) omits the geometric tail weights
   `\prod_{j=i+1}^k q_j` in `\sum_{i=0}^k q_i`.
2. Theorem `` (`lines 547, 584`) omits the greedy selection-mismatch Young
   degradation when `\beta_k \ge 2`.
3. Exact-step proof (`line 599`) uses the false identity
   `\langle \mathbf{x}_{k+1}, \mathbf{a}_{i_k}\rangle = b_{i_k}`, and the statement/proof
   (`lines 549, 609`) write `\delta^2` instead of linear `\delta` on the `2\lambda` exact-step
   noise term.
-/

public section

namespace Papers.arxiv_2101_04807

open Filter Finset Matrix PaperLib Set Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### Noisy linear convergence bounds -/

section NoisyConvergence

private lemma pi_norm_le_norm_toLp {m : ℕ} (v : Fin m → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 v) i

private lemma noisy_step_bregman_bridge {m n : ℕ} (kind : SskmStepKind)
    (A : Matrix (Fin m) (Fin n) ℝ) (b bObs : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {i : Fin m}
    (hi : rowVec A i ≠ 0) (hst : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A *ᵥ xHat.ofLp = b) :
    let next := sskmRowStep kind A bObs lam st i
    let xHatDelta : EuclideanSpace ℝ (Fin n) :=
      xHat + ((bObs i - b i) / ‖rowVec A i‖ ^ 2) • rowVec A i
    bregmanDist (bpObjective lam) next.2 next.1 xHat ≤
      bregmanDist (bpObjective lam) st.2 st.1 xHat -
        (1 / 2) * ((⟪rowVec A i, st.1⟫_ℝ - bObs i) ^ 2 / ‖rowVec A i‖ ^ 2) +
        ⟪next.2 - st.2, xHatDelta - xHat⟫_ℝ := by
  intro next xHatDelta
  have hxDelta_mem : xHatDelta ∈ InnerProductSpace.hyperplane (rowVec A i) (bObs i) := by
    have hsq : ‖rowVec A i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
    rw [InnerProductSpace.mem_hyperplane_iff, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_rowVec, congrFun hxHat i, div_mul_cancel₀ _ hsq]
    ring
  have hdec := bregmanDist_sskmRowStep_le kind A bObs hlam hi hst hxDelta_mem
  have hdiff (u uStar : EuclideanSpace ℝ (Fin n)) :
      bregmanDist (bpObjective lam) uStar u xHatDelta -
        bregmanDist (bpObjective lam) uStar u xHat =
        bpObjective lam xHatDelta - bpObjective lam xHat - ⟪uStar, xHatDelta - xHat⟫_ℝ := by
    rw [bregmanDist_apply, bregmanDist_apply, inner_sub_right uStar xHatDelta xHat,
      inner_sub_right uStar xHatDelta u, inner_sub_right uStar xHat u]
    ring
  have h1 := hdiff next.1 next.2
  have h0 := hdiff st.1 st.2
  have hin : ⟪next.2, xHatDelta - xHat⟫_ℝ - ⟪st.2, xHatDelta - xHat⟫_ℝ =
      ⟪next.2 - st.2, xHatDelta - xHat⟫_ℝ := (inner_sub_left _ _ _).symm
  linarith [hdec]

/-- Pointwise single-step noisy Bregman descent for the inexact SSKM update:
`D_f^{next*}(next, xHat) ≤ D_f^{st*}(st.1, xHat) - (1/2) (⟪a_i, st.1⟫ - b_i)^2 / ‖a_i‖^2 +
  (1/2) (bObs i - b i)^2 / ‖a_i‖^2`. -/
theorem bregmanDist_sskmRowStep_noisy_inexact_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b bObs : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {i : Fin m}
    (hi : rowVec A i ≠ 0) (hst : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A *ᵥ xHat.ofLp = b) :
    let next := sskmRowStep .inexact A bObs lam st i
    bregmanDist (bpObjective lam) next.2 next.1 xHat ≤
      bregmanDist (bpObjective lam) st.2 st.1 xHat -
        (1 / 2) * ((⟪rowVec A i, st.1⟫_ℝ - b i) ^ 2 / ‖rowVec A i‖ ^ 2) +
        (1 / 2) * ((bObs i - b i) ^ 2 / ‖rowVec A i‖ ^ 2) := by
  intro next
  have hbridge := noisy_step_bregman_bridge .inexact A b bObs hlam hi hst hxHat
  dsimp only at hbridge
  set r : ℝ := ⟪rowVec A i, st.1⟫_ℝ - b i
  set e : ℝ := bObs i - b i
  set aSq : ℝ := ‖rowVec A i‖ ^ 2
  have haSq_ne : aSq ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  have hrhs : ⟪next.2 - st.2,
      (xHat + (e / aSq) • rowVec A i) - xHat⟫_ℝ = (e ^ 2 - r * e) / aSq := by
    have hdiff : next.2 - st.2 = -(((r - e) / aSq) • rowVec A i) := by
      simp only [next, sskmRowStep_def]
      have hre : ⟪rowVec A i, st.1⟫_ℝ - bObs i = r - e := by simp only [r, e]; ring
      rw [hre]
      abel
    rw [add_sub_cancel_left, hdiff, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    change -(((r - e) / aSq) * ((e / aSq) * aSq)) = _
    field_simp [haSq_ne]
    ring
  have hquad : -(1 / 2) * ((⟪rowVec A i, st.1⟫_ℝ - bObs i) ^ 2 / aSq) + (e ^ 2 - r * e) / aSq =
      -(1 / 2) * (r ^ 2 / aSq) + (1 / 2) * (e ^ 2 / aSq) := by
    have hre : ⟪rowVec A i, st.1⟫_ℝ - bObs i = r - e := by simp only [r, e]; ring
    rw [hre]
    field_simp [haSq_ne]
    ring
  linarith [hbridge]

/-- Pointwise single-step noisy Bregman descent for the exact SSKM update with linear
`2λ |bObs i - b i| ‖a_i‖₁ / ‖a_i‖^2` residual-shift penalty:
`D_f^{next*}(next, xHat) ≤ D_f^{st*}(st.1, xHat) - (1/2) (⟪a_i, st.1⟫ - b_i)^2 / ‖a_i‖^2 +
  (1/2) (bObs i - b i)^2 / ‖a_i‖^2 + 2λ |bObs i - b i| (∑ j, |A i j|) / ‖a_i‖^2`. -/
theorem bregmanDist_sskmRowStep_noisy_exact_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b bObs : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {i : Fin m}
    (hi : rowVec A i ≠ 0) (hst : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A *ᵥ xHat.ofLp = b) :
    let next := sskmRowStep .exact A bObs lam st i
    bregmanDist (bpObjective lam) next.2 next.1 xHat ≤
      bregmanDist (bpObjective lam) st.2 st.1 xHat -
        (1 / 2) * ((⟪rowVec A i, st.1⟫_ℝ - b i) ^ 2 / ‖rowVec A i‖ ^ 2) +
        (1 / 2) * ((bObs i - b i) ^ 2 / ‖rowVec A i‖ ^ 2) +
        2 * lam * |bObs i - b i| * (∑ j : Fin n, |A i j|) / ‖rowVec A i‖ ^ 2 := by
  intro next
  have hbridge := noisy_step_bregman_bridge .exact A b bObs hlam hi hst hxHat
  dsimp only at hbridge
  have hex := exactStepsize_spec one_pos (strongConvexOn_bpObjective hlam)
    (continuous_bpObjective lam) hi (bObs i) hst
  have hnext1_eq : next.1 = bregmanProj (bpObjective lam)
      (InnerProductSpace.hyperplane (rowVec A i) (bObs i)) st.1 st.2 := by
    have hgrad := gradient_fenchelConj_bpObjective hlam
      (st.2 - exactStepsize (bpObjective lam) (rowVec A i) (bObs i) st.2 • rowVec A i)
    have hproj := hex.2.1
    rw [hgrad] at hproj
    simpa only [next, sskmRowStep_def] using hproj
  have hnext1_mem : ⟪rowVec A i, next.1⟫_ℝ = bObs i := by
    rw [← InnerProductSpace.mem_hyperplane_iff, hnext1_eq]
    exact bregmanProj_mem one_pos (strongConvexOn_bpObjective hlam) (continuous_bpObjective lam)
      (InnerProductSpace.hyperplane_nonempty_of_ne_zero hi (bObs i))
      (InnerProductSpace.isClosed_hyperplane _ _) (InnerProductSpace.convex_hyperplane _ _) hst
  have hnext_sub : next.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) next.1 :=
    sskmRowStep_mem_hilbertSubdiff .exact A bObs hlam st i
  have hdiff_sub (j : Fin n) : |(next.2 j - next.1 j) - (st.2 j - st.1 j)| ≤ 2 * lam := by
    have h1 := abs_sub_le_of_mem_hilbertSubdiff_bpObjective hlam hnext_sub j
    have h0 := abs_sub_le_of_mem_hilbertSubdiff_bpObjective hlam hst j
    rw [abs_sub_comm] at h1 h0
    exact (abs_sub _ _).trans (by linarith)
  set r : ℝ := ⟪rowVec A i, st.1⟫_ℝ - b i
  set e : ℝ := bObs i - b i
  set aSq : ℝ := ‖rowVec A i‖ ^ 2
  have haSq_pos : 0 < aSq := sq_pos_of_pos (norm_pos_iff.mpr hi)
  have hnoise_abs : |⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ| ≤
      2 * lam * ∑ j : Fin n, |A i j| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [PiLp.sub_apply, star_trivial, rowVec_apply, abs_mul]
    calc |A i j| * |(next.2 j - next.1 j) - (st.2 j - st.1 j)|
        ≤ |A i j| * (2 * lam) := mul_le_mul_of_nonneg_left (hdiff_sub j) (abs_nonneg _)
      _ = 2 * lam * |A i j| := mul_comm _ _
  have hinner_le : ⟪next.2 - st.2, (xHat + (e / aSq) • rowVec A i) - xHat⟫_ℝ ≤
      (e * (e - r)) / aSq + 2 * lam * |e| * (∑ j : Fin n, |A i j|) / aSq := by
    have hsplit : ⟪next.2 - st.2, rowVec A i⟫_ℝ =
        (e - r) + ⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ := by
      have hid : next.2 - st.2 = (next.1 - st.1) + ((next.2 - next.1) - (st.2 - st.1)) := by
        abel
      have hlin : ⟪next.1 - st.1, rowVec A i⟫_ℝ = e - r := by
        rw [inner_sub_left, real_inner_comm (rowVec A i) next.1,
          real_inner_comm (rowVec A i) st.1, hnext1_mem]
        simp only [e, r]
        ring
      rw [hid, inner_add_left, hlin]
    rw [add_sub_cancel_left, real_inner_smul_right, hsplit]
    have hnoise_mul : e * ⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ ≤
        2 * lam * |e| * ∑ j : Fin n, |A i j| := by
      calc e * ⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ
          ≤ |e * ⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ| := le_abs_self _
        _ = |e| * |⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ| := abs_mul _ _
        _ ≤ |e| * (2 * lam * ∑ j : Fin n, |A i j|) :=
            mul_le_mul_of_nonneg_left hnoise_abs (abs_nonneg e)
        _ = 2 * lam * |e| * ∑ j : Fin n, |A i j| := by ring
    have hnum_le : e * (e - r) + e * ⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ ≤
        e * (e - r) + 2 * lam * |e| * ∑ j : Fin n, |A i j| := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum_le haSq_pos.le
    calc (e / aSq) * (e - r + ⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ)
        = (e * (e - r) + e * ⟪(next.2 - next.1) - (st.2 - st.1), rowVec A i⟫_ℝ) / aSq := by ring
      _ ≤ (e * (e - r) + 2 * lam * |e| * ∑ j : Fin n, |A i j|) / aSq := hdiv
      _ = e * (e - r) / aSq + 2 * lam * |e| * (∑ j : Fin n, |A i j|) / aSq := by ring
  have hre : ⟪rowVec A i, st.1⟫_ℝ - bObs i = r - e := by simp only [r, e]; ring
  have hquad : -(1 / 2) * ((⟪rowVec A i, st.1⟫_ℝ - bObs i) ^ 2 / aSq) + (e * (e - r)) / aSq =
      -(1 / 2) * (r ^ 2 / aSq) + (1 / 2) * (e ^ 2 / aSq) := by
    rw [hre]; field_simp [haSq_pos.ne']; ring
  linarith [hbridge, hinner_le]

private lemma greedyRowIndex_card_eq_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b bObs : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) {τ : Finset (Fin m)}
    (hτ1 : τ.card = 1) (hτ : τ.Nonempty) :
    greedyRowIndex A bObs x τ hτ = greedyRowIndex A b x τ hτ := by
  rcases Finset.card_eq_one.mp hτ1 with ⟨i, hti⟩
  have h1 : greedyRowIndex A bObs x τ hτ ∈ ({i} : Finset (Fin m)) :=
    hti ▸ greedyRowIndex_mem A bObs x hτ
  have h2 : greedyRowIndex A b x τ hτ ∈ ({i} : Finset (Fin m)) :=
    hti ▸ greedyRowIndex_mem A b x hτ
  simp only [Finset.mem_singleton] at h1 h2
  exact h1.trans h2.symm

private lemma young_sq_add_le {ε u v : ℝ} (hε0 : 0 < ε) :
    (1 - ε) * (u + v) ^ 2 ≤ u ^ 2 + ((1 - ε) / ε) * v ^ 2 := by
  have hdiff : 0 ≤ (ε * u - (1 - ε) * v) ^ 2 := sq_nonneg _
  have hid : ε * (u ^ 2 + ((1 - ε) / ε) * v ^ 2 - (1 - ε) * (u + v) ^ 2) =
      (ε * u - (1 - ε) * v) ^ 2 := by
    field_simp [hε0.ne']
    ring
  have hpos : 0 ≤ u ^ 2 + ((1 - ε) / ε) * v ^ 2 - (1 - ε) * (u + v) ^ 2 :=
    nonneg_of_mul_nonneg_right (hid ▸ hdiff) hε0
  linarith

private lemma greedyRowIndex_noisy_sq_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b bObs : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) {τ : Finset (Fin m)} (hτ : τ.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    -(1 / 2 : ℝ) * (⟪rowVec A (greedyRowIndex A bObs x τ hτ), x⟫_ℝ -
        b (greedyRowIndex A bObs x τ hτ)) ^ 2 ≤
      -(1 - ε) * ((1 / 2 : ℝ) * (⟪rowVec A (greedyRowIndex A b x τ hτ), x⟫_ℝ -
          b (greedyRowIndex A b x τ hτ)) ^ 2) +
        (2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 := by
  set i_o := greedyRowIndex A bObs x τ hτ
  set i_c := greedyRowIndex A b x τ hτ
  set eMax := ‖bObs - b‖
  have hmax : (⟪rowVec A i_c, x⟫_ℝ - bObs i_c) ^ 2 ≤
      (⟪rowVec A i_o, x⟫_ℝ - bObs i_o) ^ 2 :=
    sq_sub_le_greedyRowIndex A bObs x hτ i_c (greedyRowIndex_mem A b x hτ)
  have habs_max : |⟪rowVec A i_c, x⟫_ℝ - bObs i_c| ≤ |⟪rowVec A i_o, x⟫_ℝ - bObs i_o| := by
    have hsqrt := Real.sqrt_le_sqrt hmax
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  have hec : |bObs i_c - b i_c| ≤ eMax := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (bObs - b) i_c
  have heo : |bObs i_o - b i_o| ≤ eMax := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (bObs - b) i_o
  have htri : |⟪rowVec A i_c, x⟫_ℝ - b i_c| ≤
      |⟪rowVec A i_o, x⟫_ℝ - b i_o| + 2 * eMax := by
    have h1 : |⟪rowVec A i_c, x⟫_ℝ - b i_c| ≤
        |⟪rowVec A i_c, x⟫_ℝ - bObs i_c| + |bObs i_c - b i_c| := by
      have hid : ⟪rowVec A i_c, x⟫_ℝ - b i_c =
          (⟪rowVec A i_c, x⟫_ℝ - bObs i_c) + (bObs i_c - b i_c) := by ring
      rw [hid]; exact abs_add_le _ _
    have h2 : |⟪rowVec A i_o, x⟫_ℝ - bObs i_o| ≤
        |⟪rowVec A i_o, x⟫_ℝ - b i_o| + |bObs i_o - b i_o| := by
      have hid : ⟪rowVec A i_o, x⟫_ℝ - bObs i_o =
          (⟪rowVec A i_o, x⟫_ℝ - b i_o) - (bObs i_o - b i_o) := by ring
      rw [hid]; exact abs_sub _ _
    linarith
  have hsq_c : (⟪rowVec A i_c, x⟫_ℝ - b i_c) ^ 2 ≤
      (|⟪rowVec A i_o, x⟫_ℝ - b i_o| + 2 * eMax) ^ 2 := by
    rw [← sq_abs (⟪rowVec A i_c, x⟫_ℝ - b i_c)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hyoung := young_sq_add_le hε0 (u := |⟪rowVec A i_o, x⟫_ℝ - b i_o|) (v := 2 * eMax)
  have hcomb : (1 - ε) * (⟪rowVec A i_c, x⟫_ℝ - b i_c) ^ 2 ≤
      (⟪rowVec A i_o, x⟫_ℝ - b i_o) ^ 2 + (4 * (1 - ε) / ε) * eMax ^ 2 := by
    have hm1 : (1 - ε) * (⟪rowVec A i_c, x⟫_ℝ - b i_c) ^ 2 ≤
        (1 - ε) * (|⟪rowVec A i_o, x⟫_ℝ - b i_o| + 2 * eMax) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_c (by linarith)
    have hrhs : |⟪rowVec A i_o, x⟫_ℝ - b i_o| ^ 2 + ((1 - ε) / ε) * (2 * eMax) ^ 2 =
        (⟪rowVec A i_o, x⟫_ℝ - b i_o) ^ 2 + (4 * (1 - ε) / ε) * eMax ^ 2 := by
      rw [sq_abs]; ring
    linarith [hyoung]
  have hhalf := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs_id : (1 / 2 : ℝ) * ((1 - ε) * (⟪rowVec A i_c, x⟫_ℝ - b i_c) ^ 2) =
      (1 - ε) * ((1 / 2 : ℝ) * (⟪rowVec A i_c, x⟫_ℝ - b i_c) ^ 2) := by ring
  have hrhs_id : (1 / 2 : ℝ) * ((⟪rowVec A i_o, x⟫_ℝ - b i_o) ^ 2 + (4 * (1 - ε) / ε) * eMax ^ 2) =
      (1 / 2 : ℝ) * (⟪rowVec A i_o, x⟫_ℝ - b i_o) ^ 2 + (2 * (1 - ε) / ε) * eMax ^ 2 := by ring
  linarith [hhalf, hlhs_id, hrhs_id]

private lemma affine_expect_recursion {α : Type*} (distSeq : ℕ → α →₀ ℝ)
    (D : α → ℝ) (q : ℕ → ℝ) (η : ℝ) (hq_nn : ∀ i, 0 ≤ q i)
    (hstep : ∀ i, distExpect (distSeq (i + 1)) D ≤ q i * distExpect (distSeq i) D + η) :
    ∀ t : ℕ, distExpect (distSeq t) D ≤
      (∏ i ∈ Finset.range t, q i) * distExpect (distSeq 0) D +
        (∑ i ∈ Finset.range t, (∏ j ∈ Finset.Ico (i + 1) t, q j)) * η := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : q t * distExpect (distSeq t) D ≤
        q t * ((∏ i ∈ Finset.range t, q i) * distExpect (distSeq 0) D +
          (∑ i ∈ Finset.range t, (∏ j ∈ Finset.Ico (i + 1) t, q j)) * η) :=
      mul_le_mul_of_nonneg_left ih (hq_nn t)
    have hterm1 : q t * ((∏ i ∈ Finset.range t, q i) * distExpect (distSeq 0) D) =
        (∏ i ∈ Finset.range (t + 1), q i) * distExpect (distSeq 0) D := by
      rw [Finset.prod_range_succ]; ring
    have htail :
        q t * (∑ i ∈ Finset.range t, (∏ j ∈ Finset.Ico (i + 1) t, q j)) * η + η =
          (∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), q j)) * η := by
      rw [Finset.mul_sum, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty]
      have hcongr : (∑ i ∈ Finset.range t, q t * ∏ j ∈ Finset.Ico (i + 1) t, q j) =
          ∑ i ∈ Finset.range t, ∏ j ∈ Finset.Ico (i + 1) (t + 1), q j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i + 1 ≤ t := Finset.mem_range.mp hi
        rw [Finset.prod_Ico_succ_top hi_le, mul_comm]
      rw [hcongr]
      ring
    calc distExpect (distSeq (t + 1)) D
        ≤ q t * distExpect (distSeq t) D + η := hstep t
      _ ≤ q t * ((∏ i ∈ Finset.range t, q i) * distExpect (distSeq 0) D +
            (∑ i ∈ Finset.range t, (∏ j ∈ Finset.Ico (i + 1) t, q j)) * η) + η := by linarith
      _ = q t * ((∏ i ∈ Finset.range t, q i) * distExpect (distSeq 0) D) +
            (q t * (∑ i ∈ Finset.range t, (∏ j ∈ Finset.Ico (i + 1) t, q j)) * η + η) := by ring
      _ = (∏ i ∈ Finset.range (t + 1), q i) * distExpect (distSeq 0) D +
            (∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), q j)) * η := by
          rw [hterm1, htail]

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Support supremum of `gammaRatio A b (β k)` on the noisy Markov chain state distribution
`sskmStateDist kind A bObs bObs lam β k` over non-converged support points (`st.1 ≠ xHat`). -/
@[expose]
noncomputable def noisySupportGammaSup (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b bObs : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ)
    (xHat : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  let active := (sskmStateDist kind A bObs bObs lam β k).support.filter fun st ↦ st.1 ≠ xHat
  if h : active.Nonempty then active.sup' h fun st ↦ gammaRatio A b (β k) st.1
  else (β k : ℝ)

/-- Unfolding formula for `noisySupportGammaSup`. -/
lemma noisySupportGammaSup_def (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b bObs : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ) (xHat : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    noisySupportGammaSup kind A b bObs lam β xHat k =
      let active := (sskmStateDist kind A bObs bObs lam β k).support.filter fun st ↦ st.1 ≠ xHat
      if h : active.Nonempty then active.sup' h fun st ↦ gammaRatio A b (β k) st.1
      else (β k : ℝ) := rfl

/-- Bounds `1 ≤ noisySupportGammaSup ... k ≤ β k` whenever `1 ≤ β k`. -/
theorem one_le_noisySupportGammaSup_and_le (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b bObs : Fin m → ℝ) (lam : ℝ) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (xHat : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    1 ≤ noisySupportGammaSup kind A b bObs lam β xHat k ∧
      noisySupportGammaSup kind A b bObs lam β xHat k ≤ β k := by
  rw [noisySupportGammaSup_def]
  dsimp only
  split_ifs with h
  · obtain ⟨st₀, _, hmax⟩ := Finset.exists_mem_eq_sup' h fun st ↦ gammaRatio A b (β k) st.1
    rw [hmax]
    exact ⟨one_le_gammaRatio A b (hβ1 k) st₀.1, gammaRatio_le A b (hβ1 k) st₀.1⟩
  · exact ⟨by exact_mod_cast hβ1 k, le_rfl⟩

/-- Nonnegativity of `sskmContractionFactor` at the noisy support supremum
`noisySupportGammaSup`. -/
theorem sskmContractionFactor_noisySupportGammaSup_nonneg (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    0 ≤ sskmContractionFactor A lam (β k)
      (noisySupportGammaSup kind A b bObs lam β xHat k) xHat := by
  rw [noisySupportGammaSup_def]
  dsimp only
  split_ifs with h
  · obtain ⟨st₀, hst₀, hmax⟩ := Finset.exists_mem_eq_sup' h fun st ↦ gammaRatio A b (β k) st.1
    rw [hmax]
    have hmem := Finset.mem_filter.mp hst₀
    obtain ⟨hst₀_sub, hst₀_rng⟩ := sskmStateDist_support_spec kind A bObs bObs hlam β k hmem.1
    have hD_pos : 0 < bregmanDist (bpObjective lam) st₀.2 st₀.1 xHat :=
      lt_of_le_of_ne (bregmanDist_nonneg hst₀_sub xHat) fun hz ↦ hmem.2
        ((bregmanDist_eq_zero_iff one_pos (strongConvexOn_bpObjective hlam) hst₀_sub).mp hz.symm)
    exact sskmContractionFactor_gammaRatio_nonneg_of_pos kind hnorm hlam hb (hβ1 k) (hβm k)
      hxHat hst₀_sub hst₀_rng hD_pos
  · exact sskmContractionFactor_nonneg_of_le hnorm lam (β k) (by exact_mod_cast hβ1 k) le_rfl xHat

/-- Conditional one-step noisy Bregman descent for sample size `β = 1`:
for `.inexact`, noise step is `(1/2) * ‖bObs - b‖^2`; for `.exact`,
noise step is `(1/2) * ‖bObs - b‖^2 + 2λ * Matrix.maxRowL1Norm A * ‖bObs - b‖`. -/
theorem conditional_noisy_bregmanDist_le_of_beta_eq_one (kind : SskmStepKind) {m n : ℕ}
    (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b lam xHat)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst_sub : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    (hst_rng : st.2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ)) :
    let addErr : ℝ := match kind with
      | .inexact => (1 / 2) * ‖bObs - b‖ ^ 2
      | .exact => (1 / 2) * ‖bObs - b‖ ^ 2 + 2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖
    distExpect (sskmTransitionDist kind A bObs bObs lam 1 st)
        (fun next ↦ bregmanDist (bpObjective lam) next.2 next.1 xHat) ≤
      sskmContractionFactor A lam 1 1 xHat * bregmanDist (bpObjective lam) st.2 st.1 xHat +
        addErr := by
  intro addErr
  have hAne : A ≠ 0 := fun h0 ↦ by
    have h := hnorm ⟨0, hm⟩
    have hrow0 : rowVec A ⟨0, hm⟩ = 0 := by ext j; simp [h0]
    rw [hrow0, norm_zero] at h
    exact zero_ne_one h
  have hstep_le : ∀ τ ∈ (Finset.powersetCard 1 (Finset.univ : Finset (Fin m))).attach,
      bregmanDist (bpObjective lam)
        (sskmRowStep kind A bObs lam st (greedyRowIndex A bObs st.1 τ.1
          (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))).2
        (sskmRowStep kind A bObs lam st (greedyRowIndex A bObs st.1 τ.1
          (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))).1
        xHat ≤
        bregmanDist (bpObjective lam) st.2 st.1 xHat -
          (1 / 2) * (⟪rowVec A (greedyRowIndex A b st.1 τ.1
            (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm))),
            st.1⟫_ℝ - b (greedyRowIndex A b st.1 τ.1
            (Finset.card_pos.mp (le_rfl.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))) ^ 2 +
          addErr := by
    intro τ _
    have hτ1 : τ.1.card = 1 := (Finset.mem_powersetCard.mp τ.2).2
    set hτ := Finset.card_pos.mp (le_rfl.trans_eq hτ1.symm)
    have hidx_eq := greedyRowIndex_card_eq_one A b bObs st.1 hτ1 hτ
    set idx := greedyRowIndex A bObs st.1 τ.1 hτ
    have hidx_ne : rowVec A idx ≠ 0 := fun h0 ↦ by
      have h := hnorm idx; rw [h0, norm_zero] at h; exact zero_ne_one h
    have herr_bd : |bObs idx - b idx| ≤ ‖bObs - b‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (bObs - b) idx
    have herr_sq : (bObs idx - b idx) ^ 2 ≤ ‖bObs - b‖ ^ 2 := by
      rw [← sq_abs (bObs idx - b idx)]
      exact pow_le_pow_left₀ (abs_nonneg _) herr_bd 2
    rw [← hidx_eq]
    cases kind with
    | inexact =>
      have h0 := bregmanDist_sskmRowStep_noisy_inexact_le A b bObs hlam hidx_ne hst_sub hxHat.1
      rw [hnorm idx, one_pow, div_one, div_one] at h0
      dsimp only [addErr]
      linarith
    | exact =>
      have h0 := bregmanDist_sskmRowStep_noisy_exact_le A b bObs hlam hidx_ne hst_sub hxHat.1
      rw [hnorm idx, one_pow, div_one, div_one, div_one] at h0
      have hrow_l1 : ∑ j : Fin n, |A idx j| ≤ Matrix.maxRowL1Norm A := by
        simpa only [Matrix.rowL1Norm_def, Real.norm_eq_abs] using
          Matrix.rowL1Norm_le_maxRowL1Norm A idx
      have hlin_term : 2 * lam * |bObs idx - b idx| * (∑ j : Fin n, |A idx j|) ≤
          2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖ := by
        calc 2 * lam * |bObs idx - b idx| * (∑ j : Fin n, |A idx j|)
            ≤ 2 * lam * |bObs idx - b idx| * Matrix.maxRowL1Norm A :=
              mul_le_mul_of_nonneg_left hrow_l1 (by positivity)
          _ = 2 * lam * Matrix.maxRowL1Norm A * |bObs idx - b idx| := by ring
          _ ≤ 2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖ :=
              mul_le_mul_of_nonneg_left herr_bd (mul_nonneg (mul_nonneg zero_le_two hlam)
                (Matrix.maxRowL1Norm_nonneg A))
      dsimp only [addErr]
      linarith
  rw [distExpect_sskmTransitionDist_eq hnorm kind bObs bObs lam le_rfl]
  have hchoose_pos : (0 : ℝ) < (Nat.choose m 1 : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hsum := Finset.sum_le_sum hstep_le
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (Nat.choose m 1 : ℝ))
  have havg1 : (1 / (Nat.choose m 1 : ℝ)) *
      ((Nat.choose m 1 : ℝ) * bregmanDist (bpObjective lam) st.2 st.1 xHat) =
      bregmanDist (bpObjective lam) st.2 st.1 xHat := by
    field_simp [hchoose_pos.ne']
  have havg2 : (1 / (Nat.choose m 1 : ℝ)) * ((Nat.choose m 1 : ℝ) * addErr) = addErr := by
    field_simp [hchoose_pos.ne']
  rw [mul_add, mul_sub, havg1, havg2, ← mul_assoc,
    sum_greedy_resSq_eq_div_gammaRatio A b le_rfl hm st.1, gammaRatio_one, div_one] at hmul
  have hcoef :
      (1 / (Nat.choose m 1 : ℝ) * (1 / 2)) *
        (((1 : ℕ) : ℝ) / (m : ℝ) * (Nat.choose m 1 : ℝ) *
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) =
        (((1 : ℕ) : ℝ) / (2 * 1 * (m : ℝ))) *
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 := by
    field_simp [hchoose_pos.ne']
  rw [hcoef] at hmul
  have hcontr := one_sub_sskmContractionFactor_mul_bregmanDist_le hAne hlam hb hm zero_lt_one hxHat
    hst_sub hst_rng (β := 1)
  linarith

/-- Noisy linear convergence for `β_k = 1` (Bregman expectation form):
for `kind ∈ {inexact, exact}`, with constant contraction factor
`q := sskmContractionFactor A lam 1 1 xHat ∈ [0, 1]` and geometric tail
`∑ i ∈ range (k+1), q ^ (k - i)`,
- `.inexact`: `E[D_{k+1}] ≤ q^{k+1} D_0 + (∑_{i=0}^k q^{k-i}) * (1/2) ‖bObs - b‖_∞^2`,
- `.exact`: `E[D_{k+1}] ≤ q^{k+1} D_0 + (∑_{i=0}^k q^{k-i}) * addErr` with linear `‖bObs - b‖_∞`
  penalty `2λ Matrix.maxRowL1Norm A ‖bObs - b‖_∞`. -/
theorem sskmStateDist_noisy_bregmanDist_expect_le_of_beta_eq_one (kind : SskmStepKind)
    {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) {b bObs : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hb : 0 < lam → b ≠ 0) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    let q : ℝ := sskmContractionFactor A lam 1 1 xHat
    let addErr : ℝ := match kind with
      | .inexact => (1 / 2) * ‖bObs - b‖ ^ 2
      | .exact => (1 / 2) * ‖bObs - b‖ ^ 2 + 2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖
    distExpect (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      q ^ (k + 1) * (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) +
        (∑ i ∈ Finset.range (k + 1), q ^ (k - i)) * addErr := by
  intro q addErr
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hq_nn : 0 ≤ q :=
    sskmContractionFactor_nonneg_of_le hnorm lam 1 zero_lt_one (by norm_num) xHat
  have hstep : ∀ i : ℕ,
      distExpect (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) (i + 1))
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
        q * distExpect (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) i)
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) + addErr := by
    intro i
    have hp := isProbMeasure_sskmStateDist kind hrow bObs bObs lam (fun _ ↦ le_rfl) (fun _ ↦ hm) i
    rw [sskmStateDist_succ, distExpect_linearCombination]
    have hpt :
        distExpect (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) i)
          (fun st ↦ distExpect (sskmTransitionDist kind A bObs bObs lam 1 st)
            (fun next ↦ bregmanDist (bpObjective lam) next.2 next.1 xHat)) ≤
        distExpect (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) i)
          (fun st ↦ q * bregmanDist (bpObjective lam) st.2 st.1 xHat + addErr) := by
      refine distExpect_le_of_forall_on_support hp.nonneg fun st hst ↦ ?_
      obtain ⟨hst_sub, hst_rng⟩ :=
        sskmStateDist_support_spec kind A bObs bObs hlam (fun _ ↦ 1) i hst
      exact conditional_noisy_bregmanDist_le_of_beta_eq_one kind hm hnorm hlam hb hxHat
        hst_sub hst_rng
    rw [distExpect_add, distExpect_const_mul, distExpect_const hp] at hpt
    exact hpt
  have hrec := affine_expect_recursion (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1))
    (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) (fun _ ↦ q) addErr (fun _ ↦ hq_nn)
    hstep (k + 1)
  have hD0 : distExpect (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) 0)
      (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) =
      lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2 := by
    rw [sskmStateDist_zero, distExpect_single, bregmanDist_zero_subgrad, bpObjective_zero,
      sub_zero, bpObjective_def]
  have hsum_pow : (∑ i ∈ Finset.range (k + 1), ∏ _j ∈ Finset.Ico (i + 1) (k + 1), q) =
      ∑ i ∈ Finset.range (k + 1), q ^ (k - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    rw [Finset.prod_const, Nat.card_Ico, show k + 1 - (i + 1) = k - i by omega]
  rw [hD0, hsum_pow] at hrec
  simp only [Finset.prod_const, Finset.card_range] at hrec
  exact hrec

/-- Noisy linear convergence for `β_k = 1` (Euclidean error norm form with `‖bObs - b‖₂ ≤ δ`):
combines geometric tail `q ^ (k - i)` over `i ∈ range (k + 1)` with exact linear `δ` scaling on
the `4λ Matrix.maxRowL1Norm A δ` exact-step penalty. -/
theorem sskmStateDist_noisy_norm_expect_le_of_beta_eq_one (kind : SskmStepKind) {m n : ℕ}
    (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam δ : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0)
    (hδ : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) (k : ℕ) :
    let q : ℝ := sskmContractionFactor A lam 1 1 xHat
    let noiseSq : ℝ := match kind with
      | .inexact => δ ^ 2
      | .exact => δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ
    distExpect (sskmStateDist kind A bObs bObs lam (fun _ ↦ 1) (k + 1)) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt (q ^ (k + 1) * (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2)) +
        Real.sqrt ((∑ i ∈ Finset.range (k + 1), q ^ (k - i)) * noiseSq) := by
  intro q noiseSq
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hp := isProbMeasure_sskmStateDist kind hrow bObs bObs lam (fun _ ↦ le_rfl) (fun _ ↦ hm)
    (k + 1)
  have hnorm_le := norm_expect_le_sqrt_two_mul_bregmanDist_expect hlam hp
    (fun st hst ↦ (sskmStateDist_support_spec kind A bObs bObs hlam (fun _ ↦ 1) (k + 1) hst).1)
    xHat
  have hD_le := sskmStateDist_noisy_bregmanDist_expect_le_of_beta_eq_one kind hm hnorm hlam hb
    (bObs := bObs) hxHat k
  dsimp only at hD_le
  have hq_nn : 0 ≤ q :=
    sskmContractionFactor_nonneg_of_le hnorm lam 1 zero_lt_one (by norm_num) xHat
  have hlinf_le_δ : ‖bObs - b‖ ≤ δ := by
    refine (pi_norm_le_norm_toLp (bObs - b)).trans ?_
    simpa only [show WithLp.toLp 2 (bObs - b) = WithLp.toLp 2 bObs - WithLp.toLp 2 b from rfl]
      using hδ
  have hlinf_nn : 0 ≤ ‖bObs - b‖ := norm_nonneg _
  have hsq : ‖bObs - b‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hlinf_nn hlinf_le_δ 2
  have htail_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), q ^ (k - i) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_nn _
  have hterm1_nn : 0 ≤ q ^ (k + 1) * (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) := by
    have hsum_nn : 0 ≤ ∑ j : Fin n, |xHat j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hδ_nn : 0 ≤ δ := hlinf_nn.trans hlinf_le_δ
  cases kind with
  | inexact =>
    dsimp only [noiseSq] at *
    have hD2_le : 2 * distExpect (sskmStateDist .inexact A bObs bObs lam (fun _ ↦ 1) (k + 1))
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
        q ^ (k + 1) * (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) +
          (∑ i ∈ Finset.range (k + 1), q ^ (k - i)) * δ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hD_le zero_le_two
      have herr : 2 * ((1 / 2) * ‖bObs - b‖ ^ 2) ≤ δ ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left herr htail_nn
      linarith
    have hterm2_nn : 0 ≤ (∑ i ∈ Finset.range (k + 1), q ^ (k - i)) * δ ^ 2 := by positivity
    exact hnorm_le.trans ((Real.sqrt_le_sqrt hD2_le).trans
      (sqrt_add_le_sqrt_add_sqrt hterm1_nn hterm2_nn))
  | exact =>
    dsimp only [noiseSq] at *
    have hml := mul_le_mul_of_nonneg_left hlinf_le_δ
      (mul_nonneg (by positivity) (Matrix.maxRowL1Norm_nonneg A))
    have hD2_le : 2 * distExpect (sskmStateDist .exact A bObs bObs lam (fun _ ↦ 1) (k + 1))
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
        q ^ (k + 1) * (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) +
          (∑ i ∈ Finset.range (k + 1), q ^ (k - i)) *
            (δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ) := by
      have h1 := mul_le_mul_of_nonneg_left hD_le zero_le_two
      have herr : 2 * ((1 / 2) * ‖bObs - b‖ ^ 2 +
            2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖) ≤
          δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ := by linarith
      have h2 := mul_le_mul_of_nonneg_left herr htail_nn
      linarith
    have hterm2_nn : 0 ≤ (∑ i ∈ Finset.range (k + 1), q ^ (k - i)) *
        (δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ) := by
      have := Matrix.maxRowL1Norm_nonneg A
      positivity
    exact hnorm_le.trans ((Real.sqrt_le_sqrt hD2_le).trans
      (sqrt_add_le_sqrt_add_sqrt hterm1_nn hterm2_nn))

/-- Per-step additive noise term in the general `1 ≤ β_k ≤ m` Bregman recursion with Young
parameter `ε ∈ (0, 1)`. -/
@[expose]
noncomputable def noisyStepAddErr (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b bObs : Fin m → ℝ) (lam ε : ℝ) : ℝ :=
  match kind with
  | .inexact => (1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2
  | .exact => (1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 +
      2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖

/-- Definitional unfolding of `noisyStepAddErr`. -/
lemma noisyStepAddErr_def (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b bObs : Fin m → ℝ) (lam ε : ℝ) :
    noisyStepAddErr kind A b bObs lam ε =
      match kind with
      | .inexact => (1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2
      | .exact => (1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 +
          2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖ := by rfl

/-- Evaluation of `noisyStepAddErr` on the inexact step. -/
@[simp] lemma noisyStepAddErr_inexact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b bObs : Fin m → ℝ) (lam ε : ℝ) :
    noisyStepAddErr .inexact A b bObs lam ε = (1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 := by rfl

/-- Evaluation of `noisyStepAddErr` on the exact step. -/
@[simp] lemma noisyStepAddErr_exact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b bObs : Fin m → ℝ) (lam ε : ℝ) :
    noisyStepAddErr .exact A b bObs lam ε =
      (1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 +
        2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖ := by rfl

/-- Conditional one-step noisy Bregman descent for general `1 ≤ β ≤ m` and any Young
slack `ε ∈ (0, 1)`: accounts for greedy selection mismatch under noise by degrading `q` to
`1 - (1 - ε) * (1 - q)` and adding `(2 * (1 - ε) / ε) * ‖bObs - b‖_∞^2`. -/
theorem conditional_noisy_bregmanDist_le (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0)
    {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst_sub : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    (hst_rng : st.2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let q := sskmContractionFactor A lam β (gammaRatio A b β st.1) xHat
    let qEps := 1 - (1 - ε) * (1 - q)
    distExpect (sskmTransitionDist kind A bObs bObs lam β st)
        (fun next ↦ bregmanDist (bpObjective lam) next.2 next.1 xHat) ≤
      qEps * bregmanDist (bpObjective lam) st.2 st.1 xHat +
        noisyStepAddErr kind A b bObs lam ε := by
  intro q qEps
  have hm : 0 < m := hβ1.trans hβm
  have hAne : A ≠ 0 := fun h0 ↦ by
    have h := hnorm ⟨0, hm⟩
    have hrow0 : rowVec A ⟨0, hm⟩ = 0 := by ext j; simp [h0]
    rw [hrow0, norm_zero] at h
    exact zero_ne_one h
  have hstep_le : ∀ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
      bregmanDist (bpObjective lam)
        (sskmRowStep kind A bObs lam st (greedyRowIndex A bObs st.1 τ.1
          (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))).2
        (sskmRowStep kind A bObs lam st (greedyRowIndex A bObs st.1 τ.1
          (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))).1
        xHat ≤
        bregmanDist (bpObjective lam) st.2 st.1 xHat -
          (1 - ε) * ((1 / 2) * (⟪rowVec A (greedyRowIndex A b st.1 τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm))),
            st.1⟫_ℝ - b (greedyRowIndex A b st.1 τ.1
            (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))) ^ 2) +
          noisyStepAddErr kind A b bObs lam ε := by
    intro τ _
    set hτ := Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)
    set idx := greedyRowIndex A bObs st.1 τ.1 hτ
    have hidx_ne : rowVec A idx ≠ 0 := fun h0 ↦ by
      have h := hnorm idx; rw [h0, norm_zero] at h; exact zero_ne_one h
    have herr_bd : |bObs idx - b idx| ≤ ‖bObs - b‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (bObs - b) idx
    have herr_sq : (bObs idx - b idx) ^ 2 ≤ ‖bObs - b‖ ^ 2 := by
      rw [← sq_abs (bObs idx - b idx)]
      exact pow_le_pow_left₀ (abs_nonneg _) herr_bd 2
    have hselect := greedyRowIndex_noisy_sq_bound A b bObs st.1 hτ hε0 hε1
    cases kind with
    | inexact =>
      have h0 := bregmanDist_sskmRowStep_noisy_inexact_le A b bObs hlam hidx_ne hst_sub hxHat.1
      rw [hnorm idx, one_pow, div_one, div_one] at h0
      rw [noisyStepAddErr_inexact]
      linarith
    | exact =>
      have h0 := bregmanDist_sskmRowStep_noisy_exact_le A b bObs hlam hidx_ne hst_sub hxHat.1
      rw [hnorm idx, one_pow, div_one, div_one, div_one] at h0
      have hrow_l1 : ∑ j : Fin n, |A idx j| ≤ Matrix.maxRowL1Norm A := by
        simpa only [Matrix.rowL1Norm_def, Real.norm_eq_abs] using
          Matrix.rowL1Norm_le_maxRowL1Norm A idx
      have hlin_term : 2 * lam * |bObs idx - b idx| * (∑ j : Fin n, |A idx j|) ≤
          2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖ := by
        calc 2 * lam * |bObs idx - b idx| * (∑ j : Fin n, |A idx j|)
            ≤ 2 * lam * |bObs idx - b idx| * Matrix.maxRowL1Norm A :=
              mul_le_mul_of_nonneg_left hrow_l1 (by positivity)
          _ = 2 * lam * Matrix.maxRowL1Norm A * |bObs idx - b idx| := by ring
          _ ≤ 2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖ :=
              mul_le_mul_of_nonneg_left herr_bd (mul_nonneg (mul_nonneg zero_le_two hlam)
                (Matrix.maxRowL1Norm_nonneg A))
      rw [noisyStepAddErr_exact]
      linarith
  rw [distExpect_sskmTransitionDist_eq hnorm kind bObs bObs lam hβ1]
  have hchoose_pos : (0 : ℝ) < (Nat.choose m β : ℝ) := by exact_mod_cast Nat.choose_pos hβm
  have hsum := Finset.sum_le_sum hstep_le
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (Nat.choose m β : ℝ))
  have havg1 : (1 / (Nat.choose m β : ℝ)) *
      ((Nat.choose m β : ℝ) * bregmanDist (bpObjective lam) st.2 st.1 xHat) =
      bregmanDist (bpObjective lam) st.2 st.1 xHat := by
    field_simp [hchoose_pos.ne']
  have havg2 : (1 / (Nat.choose m β : ℝ)) *
      ((Nat.choose m β : ℝ) * noisyStepAddErr kind A b bObs lam ε) =
      noisyStepAddErr kind A b bObs lam ε := by
    field_simp [hchoose_pos.ne']
  rw [mul_add, mul_sub, havg1, havg2, ← mul_assoc, ← mul_assoc,
    sum_greedy_resSq_eq_div_gammaRatio A b hβ1 hβm st.1] at hmul
  have hγ_pos : 0 < gammaRatio A b β st.1 :=
    lt_of_lt_of_le zero_lt_one (one_le_gammaRatio A b hβ1 st.1)
  have hcoef :
      ((1 / (Nat.choose m β : ℝ) * (1 - ε)) * (1 / 2)) *
        (((β : ℝ) / (m : ℝ) * (Nat.choose m β : ℝ)) *
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2 / gammaRatio A b β st.1) =
        (1 - ε) * (((β : ℝ) / (2 * gammaRatio A b β st.1 * (m : ℝ))) *
          ‖Matrix.toEuclideanLin A st.1 - WithLp.toLp 2 b‖ ^ 2) := by
    field_simp [hchoose_pos.ne']
  rw [hcoef] at hmul
  have hcontr := one_sub_sskmContractionFactor_mul_bregmanDist_le hAne hlam hb hm hγ_pos hxHat
    hst_sub hst_rng (β := β)
  have hcontr_eps := mul_le_mul_of_nonneg_left hcontr (by linarith : 0 ≤ 1 - ε)
  have hq_id : bregmanDist (bpObjective lam) st.2 st.1 xHat -
      (1 - ε) * ((1 - q) * bregmanDist (bpObjective lam) st.2 st.1 xHat) =
      qEps * bregmanDist (bpObjective lam) st.2 st.1 xHat := by
    dsimp only [qEps, q]; ring
  linarith [hmul, hcontr_eps]

/-- Weighted geometric tail `∑_{i=0}^{k} ∏_{j=i+1}^{k} q_j` from the affine error recursion. -/
@[expose]
def geomTail (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ∏ j ∈ Finset.Ico (i + 1) (k + 1), q j

/-- Definitional unfolding of `geomTail`. -/
lemma geomTail_def (q : ℕ → ℝ) (k : ℕ) :
    geomTail q k = ∑ i ∈ Finset.range (k + 1), ∏ j ∈ Finset.Ico (i + 1) (k + 1), q j := by rfl

/-- Nonnegativity of `geomTail` when all factors are nonnegative. -/
lemma geomTail_nonneg {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ℕ) : 0 ≤ geomTail q k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hq _

/-- Noisy linear convergence for general `1 ≤ β_k ≤ m` (Bregman expectation form with
Young parameter `ε ∈ (0, 1)` and deterministic support bounds `Γ`):
`E[D_{k+1}] ≤ (∏ i, q̃_i) D_0 + geomTail q̃ k * noisyStepAddErr kind A b bObs lam ε` where
`q̃_i = 1 - (1 - ε) * (1 - sskmContractionFactor A lam (β i) (Γ i) xHat)`. -/
theorem sskmStateDist_noisy_bregmanDist_expect_le (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) (Γ : ℕ → ℝ)
    (hΓ_bound : ∀ i, ∀ st ∈ (sskmStateDist kind A bObs bObs lam β i).support, st.1 ≠ xHat →
      gammaRatio A b (β i) st.1 ≤ Γ i)
    (hq_nn : ∀ i, 0 ≤ sskmContractionFactor A lam (β i) (Γ i) xHat)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    let qEps : ℕ → ℝ := fun i ↦ 1 - (1 - ε) * (1 - sskmContractionFactor A lam (β i) (Γ i) xHat)
    distExpect (sskmStateDist kind A bObs bObs lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (∏ i ∈ Finset.range (k + 1), qEps i) *
          (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) +
        geomTail qEps k * noisyStepAddErr kind A b bObs lam ε := by
  intro qEps
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hqEps_nn : ∀ i, 0 ≤ qEps i := fun i ↦ by
    have hq := hq_nn i
    dsimp only [qEps]
    nlinarith
  have hstep : ∀ i : ℕ,
      distExpect (sskmStateDist kind A bObs bObs lam β (i + 1))
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
        qEps i * distExpect (sskmStateDist kind A bObs bObs lam β i)
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) +
          noisyStepAddErr kind A b bObs lam ε := by
    intro i
    have hp := isProbMeasure_sskmStateDist kind hrow bObs bObs lam hβ1 hβm i
    rw [sskmStateDist_succ, distExpect_linearCombination]
    have hpt :
        distExpect (sskmStateDist kind A bObs bObs lam β i)
          (fun st ↦ distExpect (sskmTransitionDist kind A bObs bObs lam (β i) st)
            (fun next ↦ bregmanDist (bpObjective lam) next.2 next.1 xHat)) ≤
        distExpect (sskmStateDist kind A bObs bObs lam β i)
          (fun st ↦ qEps i * bregmanDist (bpObjective lam) st.2 st.1 xHat +
            noisyStepAddErr kind A b bObs lam ε) := by
      refine distExpect_le_of_forall_on_support hp.nonneg fun st hst ↦ ?_
      obtain ⟨hst_sub, hst_rng⟩ := sskmStateDist_support_spec kind A bObs bObs hlam β i hst
      have hcond := conditional_noisy_bregmanDist_le kind hnorm hlam hb (hβ1 i) (hβm i) hxHat
        (bObs := bObs) hst_sub hst_rng hε0 hε1
      dsimp only at hcond
      by_cases hxeq : st.1 = xHat
      · have hD0 : bregmanDist (bpObjective lam) st.2 st.1 xHat = 0 :=
          (bregmanDist_eq_zero_iff one_pos (strongConvexOn_bpObjective hlam) hst_sub).mpr hxeq
        rw [hD0, mul_zero, zero_add] at hcond ⊢
        exact hcond
      · have hD_nn : 0 ≤ bregmanDist (bpObjective lam) st.2 st.1 xHat :=
          bregmanDist_nonneg hst_sub xHat
        have hγ_pos : 0 < gammaRatio A b (β i) st.1 :=
          lt_of_lt_of_le zero_lt_one (one_le_gammaRatio A b (hβ1 i) st.1)
        have hmono := sskmContractionFactor_mono_gamma A lam (β i) hγ_pos
          (hΓ_bound i st hst hxeq) xHat
        have hmono_eps : 1 - (1 - ε) * (1 - sskmContractionFactor A lam (β i)
              (gammaRatio A b (β i) st.1) xHat) ≤ qEps i := by
          dsimp only [qEps]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hmono_eps hD_nn
        exact hcond.trans (by linarith)
    rw [distExpect_add, distExpect_const_mul, distExpect_const hp] at hpt
    exact hpt
  have hrec := affine_expect_recursion (sskmStateDist kind A bObs bObs lam β)
    (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) qEps
    (noisyStepAddErr kind A b bObs lam ε) hqEps_nn hstep (k + 1)
  have hD0 : distExpect (sskmStateDist kind A bObs bObs lam β 0)
      (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) =
      lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2 := by
    rw [sskmStateDist_zero, distExpect_single, bregmanDist_zero_subgrad, bpObjective_zero,
      sub_zero, bpObjective_def]
  rw [geomTail_def]
  rwa [hD0] at hrec

/-- Per-step noise squared/linear penalty in the general `1 ≤ β_k ≤ m` Euclidean norm bound with
Young parameter `ε ∈ (0, 1)` and `‖bObs - b‖₂ ≤ δ`. -/
@[expose]
noncomputable def noisyStepNoiseSq (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (lam δ ε : ℝ) : ℝ :=
  match kind with
  | .inexact => (1 + 4 * (1 - ε) / ε) * δ ^ 2
  | .exact => (1 + 4 * (1 - ε) / ε) * δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ

/-- Definitional unfolding of `noisyStepNoiseSq`. -/
lemma noisyStepNoiseSq_def (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (lam δ ε : ℝ) :
    noisyStepNoiseSq kind A lam δ ε =
      match kind with
      | .inexact => (1 + 4 * (1 - ε) / ε) * δ ^ 2
      | .exact => (1 + 4 * (1 - ε) / ε) * δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ := by rfl

/-- Evaluation of `noisyStepNoiseSq` on the inexact step. -/
@[simp] lemma noisyStepNoiseSq_inexact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam δ ε : ℝ) :
    noisyStepNoiseSq .inexact A lam δ ε = (1 + 4 * (1 - ε) / ε) * δ ^ 2 := by rfl

/-- Evaluation of `noisyStepNoiseSq` on the exact step. -/
@[simp] lemma noisyStepNoiseSq_exact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam δ ε : ℝ) :
    noisyStepNoiseSq .exact A lam δ ε =
      (1 + 4 * (1 - ε) / ε) * δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ := by rfl

/-- Noisy linear convergence for general `1 ≤ β_k ≤ m` (Euclidean error norm form with
`‖bObs - b‖₂ ≤ δ`, Young parameter `ε ∈ (0, 1)`, and geometric tail `geomTail qEps k`):
- `.inexact`: additive noise square term `(1 + 4 (1 - ε) / ε) * δ ^ 2`,
- `.exact`: additive noise term `(1 + 4 (1 - ε) / ε) * δ ^ 2 + 4λ * Matrix.maxRowL1Norm A * δ`. -/
theorem sskmStateDist_noisy_norm_expect_le (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam δ : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0)
    (hδ : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) (Γ : ℕ → ℝ)
    (hΓ_bound : ∀ i, ∀ st ∈ (sskmStateDist kind A bObs bObs lam β i).support, st.1 ≠ xHat →
      gammaRatio A b (β i) st.1 ≤ Γ i)
    (hq_nn : ∀ i, 0 ≤ sskmContractionFactor A lam (β i) (Γ i) xHat)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    let qEps : ℕ → ℝ := fun i ↦ 1 - (1 - ε) * (1 - sskmContractionFactor A lam (β i) (Γ i) xHat)
    distExpect (sskmStateDist kind A bObs bObs lam β (k + 1)) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt ((∏ i ∈ Finset.range (k + 1), qEps i) *
          (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2)) +
        Real.sqrt (geomTail qEps k * noisyStepNoiseSq kind A lam δ ε) := by
  intro qEps
  have hrow : ∀ i : Fin m, rowVec A i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hp := isProbMeasure_sskmStateDist kind hrow bObs bObs lam hβ1 hβm (k + 1)
  have hnorm_le := norm_expect_le_sqrt_two_mul_bregmanDist_expect hlam hp
    (fun st hst ↦ (sskmStateDist_support_spec kind A bObs bObs hlam β (k + 1) hst).1) xHat
  have hD_le := sskmStateDist_noisy_bregmanDist_expect_le kind hnorm hlam hb hβ1 hβm hxHat Γ
    hΓ_bound hq_nn hε0 hε1 k
  dsimp only at hD_le
  have hqEps_nn : ∀ i, 0 ≤ qEps i := fun i ↦ by
    have hq := hq_nn i
    dsimp only [qEps]
    nlinarith
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range (k + 1), qEps i := Finset.prod_nonneg fun i _ ↦ hqEps_nn i
  have htail_nn : 0 ≤ geomTail qEps k := geomTail_nonneg hqEps_nn k
  have hlinf_le_δ : ‖bObs - b‖ ≤ δ := by
    refine (pi_norm_le_norm_toLp (bObs - b)).trans ?_
    simpa only [show WithLp.toLp 2 (bObs - b) = WithLp.toLp 2 bObs - WithLp.toLp 2 b from rfl]
      using hδ
  have hlinf_nn : 0 ≤ ‖bObs - b‖ := norm_nonneg _
  have hcoef_nn : 0 ≤ 1 + 4 * (1 - ε) / ε := by
    have h4 : 0 ≤ 4 * (1 - ε) / ε := div_nonneg (by linarith) hε0.le
    linarith
  have hsq : ‖bObs - b‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hlinf_nn hlinf_le_δ 2
  have hmul_sq : (1 + 4 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 ≤
      (1 + 4 * (1 - ε) / ε) * δ ^ 2 := mul_le_mul_of_nonneg_left hsq hcoef_nn
  have h2_id : 2 * ((1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2) =
      (1 + 4 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 := by ring
  have hterm1_nn : 0 ≤ (∏ i ∈ Finset.range (k + 1), qEps i) *
      (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) := by
    have hsum_nn : 0 ≤ ∑ j : Fin n, |xHat j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hδ_nn : 0 ≤ δ := hlinf_nn.trans hlinf_le_δ
  cases kind with
  | inexact =>
    rw [noisyStepNoiseSq_inexact]
    rw [noisyStepAddErr_inexact] at hD_le
    have hD2_le : 2 * distExpect (sskmStateDist .inexact A bObs bObs lam β (k + 1))
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
        (∏ i ∈ Finset.range (k + 1), qEps i) *
            (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) +
          geomTail qEps k * ((1 + 4 * (1 - ε) / ε) * δ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hD_le zero_le_two
      have herr : 2 * ((1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2) ≤
          (1 + 4 * (1 - ε) / ε) * δ ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left herr htail_nn
      linarith
    have hterm2_nn : 0 ≤ geomTail qEps k * ((1 + 4 * (1 - ε) / ε) * δ ^ 2) := by
      positivity
    exact hnorm_le.trans ((Real.sqrt_le_sqrt hD2_le).trans
      (sqrt_add_le_sqrt_add_sqrt hterm1_nn hterm2_nn))
  | exact =>
    rw [noisyStepNoiseSq_exact]
    rw [noisyStepAddErr_exact] at hD_le
    have hml := mul_le_mul_of_nonneg_left hlinf_le_δ
      (mul_nonneg (by positivity) (Matrix.maxRowL1Norm_nonneg A))
    have hD2_le : 2 * distExpect (sskmStateDist .exact A bObs bObs lam β (k + 1))
          (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
        (∏ i ∈ Finset.range (k + 1), qEps i) *
            (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2) +
          geomTail qEps k *
            ((1 + 4 * (1 - ε) / ε) * δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ) := by
      have h1 := mul_le_mul_of_nonneg_left hD_le zero_le_two
      have herr : 2 * ((1 / 2 + 2 * (1 - ε) / ε) * ‖bObs - b‖ ^ 2 +
            2 * lam * Matrix.maxRowL1Norm A * ‖bObs - b‖) ≤
          (1 + 4 * (1 - ε) / ε) * δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ := by linarith
      have h2 := mul_le_mul_of_nonneg_left herr htail_nn
      linarith
    have hterm2_nn : 0 ≤ geomTail qEps k *
          ((1 + 4 * (1 - ε) / ε) * δ ^ 2 + 4 * lam * Matrix.maxRowL1Norm A * δ) := by
      have := Matrix.maxRowL1Norm_nonneg A
      positivity
    exact hnorm_le.trans ((Real.sqrt_le_sqrt hD2_le).trans
      (sqrt_add_le_sqrt_add_sqrt hterm1_nn hterm2_nn))

private lemma gammaRatio_le_noisySupportGammaSup (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b bObs : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ)
    (xHat : EuclideanSpace ℝ (Fin n)) (i : ℕ)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst : st ∈ (sskmStateDist kind A bObs bObs lam β i).support) (hxne : st.1 ≠ xHat) :
    gammaRatio A b (β i) st.1 ≤ noisySupportGammaSup kind A b bObs lam β xHat i := by
  rw [noisySupportGammaSup_def]
  dsimp only
  have hmem :
      st ∈ (sskmStateDist kind A bObs bObs lam β i).support.filter fun st ↦ st.1 ≠ xHat :=
    Finset.mem_filter.mpr ⟨hst, hxne⟩
  split_ifs with h
  · convert Finset.le_sup' (fun st ↦ gammaRatio A b (β i) st.1) hmem
  · exact absurd ⟨st, hmem⟩ h

/-- Parameter-free noisy linear convergence for general `1 ≤ β_k ≤ m` (Bregman expectation form)
using the tightest noisy support bound `noisySupportGammaSup`. -/
theorem sskmStateDist_noisy_bregmanDist_expect_le_noisySupportGammaSup (kind : SskmStepKind)
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    let qEps : ℕ → ℝ := fun i ↦ 1 - (1 - ε) *
      (1 - sskmContractionFactor A lam (β i)
        (noisySupportGammaSup kind A b bObs lam β xHat i) xHat)
    distExpect (sskmStateDist kind A bObs bObs lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (∏ i ∈ Finset.range (k + 1), qEps i) *
          (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) +
        geomTail qEps k * noisyStepAddErr kind A b bObs lam ε :=
  sskmStateDist_noisy_bregmanDist_expect_le kind hnorm hlam hb (bObs := bObs)
    hβ1 hβm hxHat (noisySupportGammaSup kind A b bObs lam β xHat)
    (fun i _ hst hxne ↦ gammaRatio_le_noisySupportGammaSup kind A b bObs lam β xHat i hst hxne)
    (sskmContractionFactor_noisySupportGammaSup_nonneg kind hnorm hlam hb hβ1 hβm hxHat)
    hε0 hε1 k

/-- Parameter-free noisy linear convergence for general `1 ≤ β_k ≤ m` (Euclidean error norm form
with `‖bObs - b‖₂ ≤ δ`) using the tightest noisy support bound `noisySupportGammaSup`. -/
theorem sskmStateDist_noisy_norm_expect_le_noisySupportGammaSup (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam δ : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0)
    (hδ : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    let qEps : ℕ → ℝ := fun i ↦ 1 - (1 - ε) *
      (1 - sskmContractionFactor A lam (β i)
        (noisySupportGammaSup kind A b bObs lam β xHat i) xHat)
    distExpect (sskmStateDist kind A bObs bObs lam β (k + 1)) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt ((∏ i ∈ Finset.range (k + 1), qEps i) *
          (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2)) +
        Real.sqrt (geomTail qEps k * noisyStepNoiseSq kind A lam δ ε) :=
  sskmStateDist_noisy_norm_expect_le kind hnorm hlam hb hδ (bObs := bObs)
    hβ1 hβm hxHat (noisySupportGammaSup kind A b bObs lam β xHat)
    (fun i _ hst hxne ↦ gammaRatio_le_noisySupportGammaSup kind A b bObs lam β xHat i hst hxne)
    (sskmContractionFactor_noisySupportGammaSup_nonneg kind hnorm hlam hb hβ1 hβm hxHat)
    hε0 hε1 k

/-- Worst-case parameter-free noisy linear convergence for general `1 ≤ β_k ≤ m` (Bregman
expectation form) using `Γ_k = β_k`. -/
theorem sskmStateDist_noisy_bregmanDist_expect_le_worstCase (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    let qEps : ℕ → ℝ := fun i ↦
      1 - (1 - ε) * (1 - sskmContractionFactor A lam (β i) (β i) xHat)
    distExpect (sskmStateDist kind A bObs bObs lam β (k + 1))
        (fun st ↦ bregmanDist (bpObjective lam) st.2 st.1 xHat) ≤
      (∏ i ∈ Finset.range (k + 1), qEps i) *
          (lam * (∑ j : Fin n, |xHat j|) + (1 / 2) * ‖xHat‖ ^ 2) +
        geomTail qEps k * noisyStepAddErr kind A b bObs lam ε :=
  sskmStateDist_noisy_bregmanDist_expect_le kind hnorm hlam hb (bObs := bObs)
    hβ1 hβm hxHat (fun i ↦ (β i : ℝ)) (fun i st _ _ ↦ gammaRatio_le A b (hβ1 i) st.1)
    (fun i ↦ sskmContractionFactor_nonneg_of_le hnorm lam (β i) (by exact_mod_cast hβ1 i)
      le_rfl xHat)
    hε0 hε1 k

/-- Worst-case parameter-free noisy linear convergence for general `1 ≤ β_k ≤ m` (Euclidean error
norm form with `‖bObs - b‖₂ ≤ δ`) using `Γ_k = β_k`. -/
theorem sskmStateDist_noisy_norm_expect_le_worstCase (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} {lam δ : ℝ} (hlam : 0 ≤ lam) (hb : 0 < lam → b ≠ 0)
    (hδ : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ δ) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : IsBpSolution A b lam xHat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    let qEps : ℕ → ℝ := fun i ↦
      1 - (1 - ε) * (1 - sskmContractionFactor A lam (β i) (β i) xHat)
    distExpect (sskmStateDist kind A bObs bObs lam β (k + 1)) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt ((∏ i ∈ Finset.range (k + 1), qEps i) *
          (2 * lam * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2)) +
        Real.sqrt (geomTail qEps k * noisyStepNoiseSq kind A lam δ ε) :=
  sskmStateDist_noisy_norm_expect_le kind hnorm hlam hb hδ (bObs := bObs)
    hβ1 hβm hxHat (fun i ↦ (β i : ℝ)) (fun i st _ _ ↦ gammaRatio_le A b (hβ1 i) st.1)
    (fun i ↦ sskmContractionFactor_nonneg_of_le hnorm lam (β i) (by exact_mod_cast hβ1 i)
      le_rfl xHat)
    hε0 hε1 k

end NoisyConvergence

/-! ### Joint intended-domain non-vacuity witness -/

section Witnesses

private lemma sskmStateDist_noisy_norm_step0_aux {m n : ℕ} (kind : SskmStepKind)
    {A : Matrix (Fin m) (Fin n) ℝ} (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1)
    {b bObs : Fin m → ℝ} (hb : b ≠ 0) (hm : 2 ≤ m)
    (hδ : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ (1 / 10 : ℝ))
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : IsBpSolution A b 1 xHat)
    (hq2_nn : 0 ≤ sskmContractionFactor A 1 2 2 xHat) :
    distExpect (sskmStateDist kind A bObs bObs 1 (fun _ ↦ 2) 1) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt ((1 - (1 / 2 : ℝ) * (1 - sskmContractionFactor A 1 2 2 xHat)) *
          (2 * 1 * (∑ j : Fin n, |xHat j|) + ‖xHat‖ ^ 2)) +
        Real.sqrt (match kind with
          | .inexact => 5 * (1 / 10 : ℝ) ^ 2
          | .exact => 5 * (1 / 10 : ℝ) ^ 2 + 4 * 1 * Matrix.maxRowL1Norm A * (1 / 10 : ℝ)) := by
  have hΓ₂ : ∀ i, ∀ st ∈ (sskmStateDist kind A bObs bObs 1 (fun _ ↦ 2) i).support, st.1 ≠ xHat →
      gammaRatio A b 2 st.1 ≤ (2 : ℝ) := fun i st _ _ ↦ gammaRatio_le A b (by norm_num) st.1
  have h := sskmStateDist_noisy_norm_expect_le kind hnorm zero_le_one (fun _ ↦ hb) hδ
    (fun _ ↦ by norm_num) (fun _ ↦ hm) hxHat (fun _ ↦ 2) hΓ₂ (fun _ ↦ hq2_nn)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 0
  dsimp only at h
  have hsub2 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hnum5 : (1 + 4 * (1 / 2 : ℝ) / (1 / 2)) * (1 / 10 : ℝ) ^ 2 =
      5 * (1 / 10 : ℝ) ^ 2 := by norm_num
  rw [geomTail_def, noisyStepNoiseSq_def, Finset.range_one, Finset.prod_singleton,
    Finset.sum_singleton, Finset.Ico_self, Finset.prod_empty, one_mul, hsub2, hnum5] at h
  cases kind <;> exact h

private lemma convergence_finThree_gammaRatio_zero
    (A : Matrix (Fin 2) (Fin 3) ℝ) {b : Fin 2 → ℝ}
    (hb : b = fun i ↦ if i = 0 then 3 / 5 else 7 / 5) :
    gammaRatio A b 2 0 = 58 / 49 := by
  have hpow : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 2))) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
  have hres0 (i : Fin 2) : (⟪rowVec A i, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ - b i) ^ 2 =
      if i = 0 then 9 / 25 else 49 / 25 := by
    subst hb; fin_cases i <;> simp [inner_zero_right] <;> norm_num
  have hgr_max := sq_sub_le_greedyRowIndex A b (0 : EuclideanSpace ℝ (Fin 3))
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty) 1 (Finset.mem_univ 1)
  have hgr_eq : greedyRowIndex A b (0 : EuclideanSpace ℝ (Fin 3)) Finset.univ
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty) = 1 := by
    have hgr_ne : greedyRowIndex A b (0 : EuclideanSpace ℝ (Fin 3)) Finset.univ
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty) ≠ 0 := fun hk ↦ by
      rw [hk, hres0 0, hres0 1] at hgr_max
      norm_num at hgr_max
    have hne_zero_eq_one : ∀ k : Fin 2, k ≠ 0 → k = 1 := fun k hk ↦ by
      fin_cases k
      · exact absurd rfl hk
      · rfl
    exact hne_zero_eq_one _ hgr_ne
  have hattach : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 2))).attach =
      {⟨Finset.univ, by simp [hpow]⟩} := by
    ext ⟨τ, hτ⟩
    have hτ' : τ = Finset.univ := by simpa [hpow] using hτ
    simp [hτ']
  have hden_eq : (∑ τ ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 2))).attach,
      if hτ : τ.1.Nonempty then (⟪rowVec A (greedyRowIndex A b 0 τ.1 hτ),
        (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ - b (greedyRowIndex A b 0 τ.1 hτ)) ^ 2 else 0) =
      49 / 25 := by
    rw [hattach, Finset.sum_singleton, dite_eq_left Finset.univ_nonempty, hgr_eq, hres0 1]
    norm_num
  have hnum_eq : ∑ τ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)),
      ∑ i ∈ τ, (⟪rowVec A i, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ - b i) ^ 2 = 58 / 25 := by
    rw [hpow, Finset.sum_singleton, Fin.sum_univ_two, hres0 0, hres0 1]
    norm_num
  rw [gammaRatio_def]
  dsimp only
  rw [hden_eq, hnum_eq, ite_eq_right (by norm_num : ¬((49 / 25 : ℝ) = 0))]
  norm_num

private lemma convergence_finThree_bpSolution
    (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (xHat : EuclideanSpace ℝ (Fin 3))
    (hA : A = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3 / 5 else if j = 1 then 4 / 5 else 0)
      else (if j = 0 then 3 / 5 else if j = 1 then 0 else 4 / 5))
    (hb : b = fun i ↦ if i = 0 then 3 / 5 else 7 / 5)
    (hxHat : xHat = WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 1 then 0 else 1)) :
    (∀ i : Fin 2, ‖rowVec A i‖ = 1) ∧ b ≠ 0 ∧ IsBpSolution A b 1 xHat := by
  have hnorm : ∀ i : Fin 2, ‖rowVec A i‖ = 1 := fun i ↦ by
    rw [hA]; fin_cases i
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [rowVec_apply]; norm_num
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [rowVec_apply]; norm_num
  have hb_ne : b ≠ 0 := fun h0 ↦ by have := congrFun h0 0; rw [hb] at this; norm_num at this
  have hfeas : A *ᵥ xHat.ofLp = b := by
    rw [hA, hb, hxHat]; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  let v₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 / 6 else 5 / 2
  have hv₀_sub :
      Matrix.toEuclideanLin Aᵀ v₀ ∈ Optimization.hilbertSubdiff (bpObjective 1) xHat := by
    rw [mem_hilbertSubdiff_bpObjective_iff zero_le_one]
    ext j; fin_cases j
    · have hidx : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      have h0 : (Matrix.toEuclideanLin Aᵀ v₀) 0 = 2 := by
        rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, hA]
        simp [v₀, colVec_apply]; norm_num
      rw [hidx, EuclideanSpace.softThreshold_apply, h0,
        Real.softThreshold_of_ge zero_le_one (by norm_num), hxHat]
      simp; norm_num
    · have hidx : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      have h1 : (Matrix.toEuclideanLin Aᵀ v₀) 1 = 2 / 3 := by
        rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, hA]
        simp [v₀, colVec_apply]; norm_num
      rw [hidx, EuclideanSpace.softThreshold_apply, h1, Real.softThreshold_of_abs_le (by norm_num),
        hxHat]
      simp
    · have hidx : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
      have h2 : (Matrix.toEuclideanLin Aᵀ v₀) 2 = 2 := by
        rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, hA]
        simp [v₀, colVec_apply]; norm_num
      rw [hidx, EuclideanSpace.softThreshold_apply, h2,
        Real.softThreshold_of_ge zero_le_one (by norm_num), hxHat]
      simp; norm_num
  exact ⟨hnorm, hb_ne, isBpSolution_of_mem_hilbertSubdiff_range_transpose A b 1 hfeas hv₀_sub⟩

private lemma convergence_finThree_q0_bounds
    {A : Matrix (Fin 2) (Fin 3) ℝ} {b : Fin 2 → ℝ} {xHat : EuclideanSpace ℝ (Fin 3)}
    (hA : A = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3 / 5 else if j = 1 then 4 / 5 else 0)
      else (if j = 0 then 3 / 5 else if j = 1 then 0 else 4 / 5))
    (hxHat : xHat = WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 1 then 0 else 1))
    (hnorm : ∀ i : Fin 2, ‖rowVec A i‖ = 1) (hb_ne : b ≠ 0) (hsol : IsBpSolution A b 1 xHat)
    (hγ_pos : 0 < gammaRatio A b 2 0) :
    0 ≤ sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat ∧
      sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat < 1 ∧
      0 ≤ sskmContractionFactor A 1 2 2 xHat := by
  have hAne : A ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; rw [hA] at this; norm_num at this
  have hq₀_lt : sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat < 1 :=
    sskmContractionFactor_lt_one hAne 1 (by norm_num) (by norm_num) hγ_pos
      fun _ ↦ isBpSolution_ne_zero hb_ne hsol
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Optimization.hilbertSubdiff (bpObjective 1) 0 :=
    (mem_hilbertSubdiff_bpObjective_iff zero_le_one 0 0).mpr
      (EuclideanSpace.softThreshold_zero_right_of_nonneg zero_le_one).symm
  have h0_rng : (0 : EuclideanSpace ℝ (Fin 3)) ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) :=
    ⟨0, map_zero _⟩
  have hD0_pos : 0 < bregmanDist (bpObjective 1) 0 0 xHat := by
    have hx0 : xHat 0 = 1 := by rw [hxHat]; rfl
    have hx1 : xHat 1 = 0 := by rw [hxHat]; rfl
    have hx2 : xHat 2 = 1 := by rw [hxHat]; rfl
    rw [bregmanDist_zero_subgrad, bpObjective_zero, sub_zero, bpObjective_def,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, hx0, hx1, hx2]
    norm_num
  have hq₀_nn : 0 ≤ sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat :=
    sskmContractionFactor_gammaRatio_nonneg_of_pos .exact hnorm zero_le_one
      (b := b) (fun _ ↦ hb_ne) (by norm_num) le_rfl hsol (st := (0, 0)) h0_sub h0_rng hD0_pos
  have hq2_nn : 0 ≤ sskmContractionFactor A 1 2 2 xHat :=
    sskmContractionFactor_nonneg_of_le hnorm 1 2 (by norm_num) le_rfl xHat
  exact ⟨hq₀_nn, hq₀_lt, hq2_nn⟩

private lemma convergence_finThree_noiseless_step0
    {A : Matrix (Fin 2) (Fin 3) ℝ} {b : Fin 2 → ℝ} {xHat : EuclideanSpace ℝ (Fin 3)}
    (hnorm : ∀ i : Fin 2, ‖rowVec A i‖ = 1) (hb_ne : b ≠ 0) (hsol : IsBpSolution A b 1 xHat)
    (hq₀_nn : 0 ≤ sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat)
    (hq2_nn : 0 ≤ sskmContractionFactor A 1 2 2 xHat) :
    distExpect (sskmStateDist .exact A b b 1 (fun _ ↦ 2) 1) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt (sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat) *
        Real.sqrt (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2) := by
  let Γ₀ : ℕ → ℝ := fun i ↦ if i = 0 then gammaRatio A b 2 0 else 2
  have hΓ₀_0 : Γ₀ 0 = gammaRatio A b 2 0 := rfl
  have hΓ₀_bound : ∀ i, ∀ st ∈ (sskmStateDist .exact A b b 1 (fun _ ↦ 2) i).support,
      st.1 ≠ xHat → gammaRatio A b 2 st.1 ≤ Γ₀ i := by
    intro i st hst _
    by_cases hi : i = 0
    · subst hi
      rw [sskmStateDist_zero] at hst
      have hst' := Finset.mem_singleton.mp (Finsupp.support_single_subset hst)
      rw [hst', hΓ₀_0]
    · simp only [Γ₀, ite_eq_right hi]
      exact gammaRatio_le A b (by norm_num) st.1
  have hqΓ₀_nn : ∀ i, 0 ≤ sskmContractionFactor A 1 2 (Γ₀ i) xHat := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp only [Γ₀, ite_true]; exact hq₀_nn
    · simp only [Γ₀, ite_eq_right hi]; exact hq2_nn
  have hmain := sskmStateDist_norm_sub_expect_le .exact hnorm zero_le_one (fun _ ↦ hb_ne)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) hsol Γ₀ hΓ₀_bound hqΓ₀_nn 0
  rw [Finset.range_one, Finset.prod_singleton, hΓ₀_0] at hmain
  exact hmain

private lemma convergence_finThree_witness_aux
    (A : Matrix (Fin 2) (Fin 3) ℝ) (b bObs : Fin 2 → ℝ) (xHat : EuclideanSpace ℝ (Fin 3))
    (β : ℕ → ℕ)
    (hA : A = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3 / 5 else if j = 1 then 4 / 5 else 0)
      else (if j = 0 then 3 / 5 else if j = 1 then 0 else 4 / 5))
    (hb : b = fun i ↦ if i = 0 then 3 / 5 else 7 / 5)
    (hbObs : bObs = fun i ↦ if i = 0 then 7 / 10 else 7 / 5)
    (hxHat : xHat = WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 1 then 0 else 1))
    (hβ : β = fun _ ↦ 2) :
    (∀ i : Fin 2, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 1 xHat ∧
      1 < gammaRatio A b 2 0 ∧ gammaRatio A b 2 0 = 58 / 49 ∧ gammaRatio A b 2 0 < 2 ∧
      0 ≤ sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat ∧
      sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat < 1 ∧
      ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ (1 / 10 : ℝ) ∧
      distExpect (sskmStateDist .exact A b b 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
        Real.sqrt (sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat) *
          Real.sqrt (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2) ∧
      distExpect (sskmStateDist .inexact A bObs bObs 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
        Real.sqrt ((1 - (1 / 2 : ℝ) * (1 - sskmContractionFactor A 1 2 2 xHat)) *
            (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (5 * (1 / 10 : ℝ) ^ 2) ∧
      distExpect (sskmStateDist .exact A bObs bObs 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
        Real.sqrt ((1 - (1 / 2 : ℝ) * (1 - sskmContractionFactor A 1 2 2 xHat)) *
            (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (5 * (1 / 10 : ℝ) ^ 2 + 4 * 1 * Matrix.maxRowL1Norm A * (1 / 10 : ℝ)) := by
  obtain ⟨hnorm, hb_ne, hsol⟩ := convergence_finThree_bpSolution A b xHat hA hb hxHat
  have hγ₀_eq : gammaRatio A b 2 0 = 58 / 49 := convergence_finThree_gammaRatio_zero A hb
  have hγ_pos : 0 < gammaRatio A b 2 0 := by rw [hγ₀_eq]; norm_num
  obtain ⟨hq₀_nn, hq₀_lt, hq2_nn⟩ :=
    convergence_finThree_q0_bounds hA hxHat hnorm hb_ne hsol hγ_pos
  have hδ_le : ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ (1 / 10 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hd0 : (WithLp.toLp 2 bObs - WithLp.toLp 2 b) 0 = 1 / 10 := by
      change bObs 0 - b 0 = 1 / 10
      rw [hbObs, hb]
      norm_num
    have hd1 : (WithLp.toLp 2 bObs - WithLp.toLp 2 b) 1 = 0 := by
      change bObs 1 - b 1 = 0
      rw [hbObs, hb]
      norm_num
    rw [hd0, hd1]
    norm_num
  have hmain' : distExpect (sskmStateDist .exact A b b 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt (sskmContractionFactor A 1 2 (gammaRatio A b 2 0) xHat) *
        Real.sqrt (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2) := by
    rw [hβ]
    exact convergence_finThree_noiseless_step0 hnorm hb_ne hsol hq₀_nn hq2_nn
  have hinexact' : distExpect (sskmStateDist .inexact A bObs bObs 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt ((1 - (1 / 2 : ℝ) * (1 - sskmContractionFactor A 1 2 2 xHat)) *
          (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2)) +
        Real.sqrt (5 * (1 / 10 : ℝ) ^ 2) := by
    rw [hβ]
    exact sskmStateDist_noisy_norm_step0_aux .inexact hnorm hb_ne le_rfl hδ_le hsol hq2_nn
  have hexact' : distExpect (sskmStateDist .exact A bObs bObs 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
      Real.sqrt ((1 - (1 / 2 : ℝ) * (1 - sskmContractionFactor A 1 2 2 xHat)) *
          (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2)) +
        Real.sqrt (5 * (1 / 10 : ℝ) ^ 2 + 4 * 1 * Matrix.maxRowL1Norm A * (1 / 10 : ℝ)) := by
    rw [hβ]
    exact sskmStateDist_noisy_norm_step0_aux .exact hnorm hb_ne le_rfl hδ_le hsol hq2_nn
  refine ⟨hnorm, hb_ne, hsol, ?_, hγ₀_eq, ?_, hq₀_nn, hq₀_lt, hδ_le, hmain', hinexact', hexact'⟩
  · rw [hγ₀_eq]; norm_num
  · rw [hγ₀_eq]; norm_num

/-- Joint intended-domain non-vacuity witness on a non-diagonal underdetermined `2 × 3` unit-row
matrix `A = [[3/5, 4/5, 0], [3/5, 0, 4/5]]`, sparse Basis Pursuit solution `xHat = (1, 0, 1)`,
`b = (3/5, 7/5)`, `lam = 1`, `β_k = 2`, and noisy observation `bObs = (7/10, 7/5)` (`δ = 1/10`),
simultaneously satisfying every hypothesis and conclusion of both the noiseless and noisy SSKM
convergence theorems with `1 < gammaRatio A b 2 0 = 58 / 49 < 2`, strict contraction `0 ≤ q < 1`,
and explicit expected error bounds. -/
theorem convergence_finThree_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 / 5 else if j = 1 then 4 / 5 else 0)
        else (if j = 0 then 3 / 5 else if j = 1 then 0 else 4 / 5)
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 5 else 7 / 5
    let bObs : Fin 2 → ℝ := fun i ↦ if i = 0 then 7 / 10 else 7 / 5
    let xHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 1 then 0 else 1)
    let β : ℕ → ℕ := fun _ ↦ 2
    let γ₀ := gammaRatio A b 2 0
    let q₀ := sskmContractionFactor A 1 2 γ₀ xHat
    (∀ i : Fin 2, ‖rowVec A i‖ = 1) ∧
      b ≠ 0 ∧
      IsBpSolution A b 1 xHat ∧
      1 < γ₀ ∧ γ₀ = 58 / 49 ∧ γ₀ < 2 ∧
      0 ≤ q₀ ∧ q₀ < 1 ∧
      ‖WithLp.toLp 2 bObs - WithLp.toLp 2 b‖ ≤ (1 / 10 : ℝ) ∧
      distExpect (sskmStateDist .exact A b b 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
        Real.sqrt q₀ * Real.sqrt (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2) ∧
      distExpect (sskmStateDist .inexact A bObs bObs 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
        Real.sqrt ((1 - (1 / 2 : ℝ) * (1 - sskmContractionFactor A 1 2 2 xHat)) *
            (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (5 * (1 / 10 : ℝ) ^ 2) ∧
      distExpect (sskmStateDist .exact A bObs bObs 1 β 1) (fun st ↦ ‖st.1 - xHat‖) ≤
        Real.sqrt ((1 - (1 / 2 : ℝ) * (1 - sskmContractionFactor A 1 2 2 xHat)) *
            (2 * 1 * (∑ j : Fin 3, |xHat j|) + ‖xHat‖ ^ 2)) +
          Real.sqrt (5 * (1 / 10 : ℝ) ^ 2 + 4 * 1 * Matrix.maxRowL1Norm A * (1 / 10 : ℝ)) :=
  convergence_finThree_witness_aux _ _ _ _ _ rfl rfl rfl rfl rfl

end Witnesses

end Papers.arxiv_2101_04807
