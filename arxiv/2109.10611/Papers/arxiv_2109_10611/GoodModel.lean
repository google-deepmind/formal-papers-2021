module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.Setup
import Papers.arxiv_2109_10611.EstimatorControl

/-!
# Section III.A: The Good Closed-Loop Model

This module formalizes Subsection III.A ("A Good Model") of Shahab and Miller
(`arXiv:2109.10611v2`), constructing the parameter-estimate-free regressor dynamics driven by the
tracking error $\varepsilon(\cdot)$, the $n'$-th order error filter $\zeta(t)$ and lifted state
$\overline{\zeta}(t) \in \mathbb{R}^{n'(d+1)}$, and the augmented good model state
$\overline{\phi}(t) = [\phi(t); \overline{\zeta}(t)] \in \mathbb{R}^{n+m+d+n'(d+1)}$ governed by
$\widetilde{A}_g(\theta)$ and driven by the auxiliary tracking error
$\overline{\varepsilon}(\cdot)$.

## Main declarations

- `Papers.arxiv_2109_10611.goodModelMat`, `Papers.arxiv_2109_10611.regressorVec_add_one_good`:
  good model state matrix $A_g(\theta) \in \mathbb{R}^{(n+m+d)\times(n+m+d)}$ and identity
  Eq. (19).
- `Papers.arxiv_2109_10611.errorStateVec`, `Papers.arxiv_2109_10611.errorFilterMat`,
  `Papers.arxiv_2109_10611.liftedErrorStateVec`,
  `Papers.arxiv_2109_10611.liftedErrorFilterMat`,
  `Papers.arxiv_2109_10611.errorStateVec_add_one`,
  `Papers.arxiv_2109_10611.liftedErrorStateVec_add_one`: tracking-error state $\zeta(t)$,
  companion matrix $A_l$, lifted error state $\overline{\zeta}(t)$, and lifted matrix
  $\widetilde{A}_l$.
- `Papers.arxiv_2109_10611.augDim`, `Papers.arxiv_2109_10611.augRegressorVec`,
  `Papers.arxiv_2109_10611.goodCouplingMat`, `Papers.arxiv_2109_10611.augGoodModelMat`,
  `Papers.arxiv_2109_10611.goodExogVec`,
  `Papers.arxiv_2109_10611.augRegressorVec_add_one_good`: augmented state
  $\overline{\phi}(t)$, coupling matrix $\widetilde{B}(\theta)$, augmented good matrix
  $\widetilde{A}_g(\theta)$, exogenous input $\eta(t)$, and identity Eq. (25).

## Source correspondence

- Subsection III.A:
  `Papers.arxiv_2109_10611.goodModelMat`, `Papers.arxiv_2109_10611.regressorVec_add_one_good`.
- Subsection III.A:
  `Papers.arxiv_2109_10611.errorStateVec`, `Papers.arxiv_2109_10611.errorFilterMat`,
  `Papers.arxiv_2109_10611.liftedErrorStateVec`,
  `Papers.arxiv_2109_10611.liftedErrorFilterMat`,
  `Papers.arxiv_2109_10611.errorStateVec_add_one`,
  `Papers.arxiv_2109_10611.liftedErrorStateVec_add_one`.
- Subsection III.A:
  `Papers.arxiv_2109_10611.augRegressorVec`, `Papers.arxiv_2109_10611.goodCouplingMat`,
  `Papers.arxiv_2109_10611.augGoodModelMat`, `Papers.arxiv_2109_10611.goodExogVec`,
  `Papers.arxiv_2109_10611.augRegressorVec_add_one_good`.
-/

public section

open Filter Polynomial Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

private lemma sum_range_eq_add_Ico (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.range n, f i =
      (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.Ico m n, f i := by
  rcases Nat.exists_eq_add_of_le h with ⟨k, rfl⟩
  rw [Finset.sum_range_add, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-! ### Part 1: The Regressor Good Model Matrix $A_g(\theta)$ -/

/-- The $(n + m + d) \times (n + m + d)$ good model matrix $A_g(\theta)$ appearing in
Eq. (19):
- row $0$ is zero;
- rows $1, \dots, n - 1$ shift $y(t), \dots, y(t - n + 2)$ down;
- row $n$ computes $u(t + 1)$ from past outputs $(a_{d+1}/b_0, \dots, a_{d+n}/b_0)$ and past
  inputs $(-b_1/b_0, \dots, -b_m/b_0, 0, \dots, 0)$;
- rows $n + 1, \dots, n + m + d - 1$ shift $u(t), \dots, u(t - m - d + 2)$ down. -/
noncomputable def goodModelMat {n m : ℕ} (d : ℕ) (θ : PlantParams n m) :
    Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then 0
    else if i.1 < n then (if j.1 + 1 = i.1 then 1 else 0)
    else if i.1 = n then
      if j.1 < n then θ.aCoeff (j.1 + d + 1) / θ.b0
      else if j.1 - n < m then -(θ.bCoeff (j.1 - n + 1) / θ.b0)
      else 0
    else if j.1 + 1 = i.1 then 1 else 0

theorem goodModelMat_apply {n m : ℕ} (d : ℕ) (θ : PlantParams n m) (i j : Fin (n + m + d)) :
    goodModelMat d θ i j =
      if i.1 = 0 then 0
      else if i.1 < n then (if j.1 + 1 = i.1 then 1 else 0)
      else if i.1 = n then
        if j.1 < n then θ.aCoeff (j.1 + d + 1) / θ.b0
        else if j.1 - n < m then -(θ.bCoeff (j.1 - n + 1) / θ.b0)
        else 0
      else if j.1 + 1 = i.1 then 1 else 0 := by
  rfl

/-- **Good Model for $\phi(t + 1)$**: when $1 \le n$, $1 \le d$,
$b_0 \ne 0$,
and the plant difference equation holds at $t + d + 1$,
$\phi(t + 1) = A_g(\theta)\phi(t) + \mathbf{e}_1 \varepsilon(t + 1) +
\frac{1}{b_0}\mathbf{e}_{n+1}\sum_{i=0}^d a_{d-i}\varepsilon(t + 1 + i) +
\mathbf{e}_1 y^*(t + 1) + \frac{1}{b_0}\mathbf{e}_{n+1}\left[\sum_{i=0}^d a_{d-i} y^*(t + 1 + i) -
w(t + d + 1)\right]$. -/
theorem regressorVec_add_one_good {n m d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {θ : PlantParams n m} (hb0 : θ.b0 ≠ 0) {y yStar u w : ℤ → ℝ} {t : ℤ}
    (hplant : SatisfiesPlant d θ y u w (t + d + 1)) :
    regressorVec n m d y u (t + 1) =
      matMulVec (goodModelMat d θ) (regressorVec n m d y u t) +
        trackingError y yStar (t + 1) • stdBasisVec (n + m + d) ⟨0, by omega⟩ +
        ((1 / θ.b0) *
            ∑ i ∈ Finset.range (d + 1),
              θ.aCoeff (d - i) * trackingError y yStar (t + 1 + i)) •
          stdBasisVec (n + m + d) ⟨n, by omega⟩ +
        yStar (t + 1) • stdBasisVec (n + m + d) ⟨0, by omega⟩ +
        ((1 / θ.b0) *
            ((∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
              w (t + d + 1))) •
          stdBasisVec (n + m + d) ⟨n, by omega⟩ := by
  have hu_solve := satisfiesPlant_solve_u hb0 hplant
  have htd_eq : t + (d : ℤ) + 1 - (d : ℤ) = t + 1 := by ring
  rw [htd_eq] at hu_solve
  ext idx
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matMulVec_ofLp, Matrix.mulVec, dotProduct, goodModelMat, Matrix.of_apply, regressorVec_apply,
    stdBasisVec_apply, Fin.ext_iff]
  by_cases hi0 : idx.1 = 0
  · have h0n : 0 < n := by omega
    have h0n' : 0 ≠ n := by omega
    simp only [hi0, ↓reduceIte, h0n, h0n', zero_mul, Finset.sum_const_zero,
      zero_add, mul_one, mul_zero, add_zero, Nat.cast_zero, sub_zero, trackingError_def]
    ring
  · by_cases hin : idx.1 < n
    · have hnot_n : idx.1 ≠ n := by omega
      simp only [hi0, ↓reduceIte, hin, hnot_n, mul_zero, add_zero]
      have hsub : t + 1 - (idx.1 : ℤ) = t - ((idx.1 - 1 : ℕ) : ℤ) := by omega
      rw [hsub]
      have huniq : ∑ j : Fin (n + m + d),
          (if j.1 + 1 = idx.1 then (1 : ℝ) else 0) *
            (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) =
          y (t - ((idx.1 - 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_eq_single ⟨idx.1 - 1, by omega⟩]
        · have hj1 : idx.1 - 1 + 1 = idx.1 := by omega
          have hjn : idx.1 - 1 < n := by omega
          simp [hj1, hjn]
        · intro j _ hjne
          have hj1 : j.1 + 1 ≠ idx.1 := by
            intro h
            apply hjne
            ext
            dsimp
            omega
          simp [hj1]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      exact huniq.symm
    · by_cases hieq : idx.1 = n
      · have hnn : ¬(n < n) := Nat.lt_irrefl n
        simp only [↓reduceIte, hnn, hieq, mul_one, Nat.sub_self, Nat.cast_zero, sub_zero]
        rw [hu_solve]
        have hsum_mat :
            ∑ j : Fin (n + m + d),
              (if j.1 < n then θ.aCoeff (j.1 + d + 1) / θ.b0
               else if j.1 - n < m then -(θ.bCoeff (j.1 - n + 1) / θ.b0)
               else 0) *
                (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) =
              (1 / θ.b0) *
                ((∑ k ∈ Finset.range n, θ.aCoeff (k + d + 1) * y (t - k)) -
                  ∑ r ∈ Finset.Ico 1 (m + 1), θ.bCoeff r * u (t + 1 - r)) := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦
            (if j < n then θ.aCoeff (j + d + 1) / θ.b0
             else if j - n < m then -(θ.bCoeff (j - n + 1) / θ.b0)
             else 0) *
              (if j < n then y (t - j) else u (t - (j - n : ℕ))))]
          rw [show n + m + d = n + (m + d) by omega, Finset.sum_range_add]
          have hleft :
              ∑ k ∈ Finset.range n,
                (if k < n then θ.aCoeff (k + d + 1) / θ.b0
                 else if k - n < m then -(θ.bCoeff (k - n + 1) / θ.b0)
                 else 0) *
                  (if k < n then y (t - k) else u (t - (k - n : ℕ))) =
                (1 / θ.b0) * ∑ k ∈ Finset.range n, θ.aCoeff (k + d + 1) * y (t - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            simp only [hk_lt, ↓reduceIte]
            ring
          have hright :
              ∑ s ∈ Finset.range (m + d),
                (if n + s < n then θ.aCoeff (n + s + d + 1) / θ.b0
                 else if n + s - n < m then -(θ.bCoeff (n + s - n + 1) / θ.b0)
                 else 0) *
                  (if n + s < n then y (t - ↑(n + s)) else u (t - ↑(n + s - n))) =
                -((1 / θ.b0) * ∑ r ∈ Finset.Ico 1 (m + 1), θ.bCoeff r * u (t + 1 - r)) := by
            have hmd : m + d = m + d := rfl
            rw [Finset.sum_range_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
            have htail :
                ∑ s ∈ Finset.range d,
                  (if n + (m + s) < n then θ.aCoeff (n + (m + s) + d + 1) / θ.b0
                   else if n + (m + s) - n < m then -(θ.bCoeff (n + (m + s) - n + 1) / θ.b0)
                   else 0) *
                    (if n + (m + s) < n then y (t - ↑(n + (m + s)))
                     else u (t - ↑(n + (m + s) - n))) = 0 := by
              refine Finset.sum_eq_zero fun s _ ↦ ?_
              have h1 : ¬(n + (m + s) < n) := by omega
              simp [h1]
            rw [htail, add_zero, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hs_lt : s < m := Finset.mem_range.mp hs
            have h1 : ¬(n + s < n) := by omega
            have h2 : s < m := hs_lt
            have h3 : n + s - n = s := by omega
            have h4 : t - (s : ℤ) = t + 1 - ↑(1 + s) := by push_cast; ring
            simp only [h1, h2, h3, ↓reduceIte, h4, Nat.add_comm 1 s]
            ring
          rw [hleft, hright]
          ring
        have hsum_future :
            (∑ i ∈ Finset.range (d + 1),
              θ.aCoeff (d - i) * trackingError y yStar (t + 1 + i)) +
              ((∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
                w (t + d + 1)) =
              (∑ i ∈ Finset.range (d + 1), θ.aCoeff i * y (t + d + 1 - i)) - w (t + d + 1) := by
          have hcombine :
              (∑ i ∈ Finset.range (d + 1),
                θ.aCoeff (d - i) * trackingError y yStar (t + 1 + i)) +
                (∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) =
                ∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * y (t + 1 + i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [trackingError_def]
            ring
          rw [← add_sub_assoc, hcombine]
          congr 1
          rw [← Finset.sum_range_reflect (fun i ↦ θ.aCoeff i * y (t + d + 1 - i)) (d + 1)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < d + 1 := Finset.mem_range.mp hi
          have hidx_eq : d + 1 - 1 - i = d - i := by omega
          have harg_eq : t + (d : ℤ) + 1 - ↑(d - i) = t + 1 + (i : ℤ) := by omega
          rw [hidx_eq, harg_eq]
        have hsum_a :
            (∑ i ∈ Finset.range (d + 1), θ.aCoeff i * y (t + d + 1 - i)) +
              (∑ k ∈ Finset.range n, θ.aCoeff (k + d + 1) * y (t - k)) =
              ∑ i ∈ Finset.range (n + 1), θ.aCoeff i * y (t + d + 1 - i) := by
          by_cases hdn : d ≤ n
          · have hsplit := sum_range_eq_add_Ico
              (fun i ↦ θ.aCoeff i * y (t + d + 1 - i)) (Nat.add_le_add_right hdn 1)
            rw [hsplit]
            congr 1
            rw [Finset.sum_Ico_eq_sum_range, show n + 1 - (d + 1) = n - d by omega]
            have hrange_split := sum_range_eq_add_Ico
              (fun k ↦ θ.aCoeff (k + d + 1) * y (t - k)) (Nat.sub_le n d)
            rw [hrange_split]
            have hzero :
                ∑ k ∈ Finset.Ico (n - d) n, θ.aCoeff (k + d + 1) * y (t - k) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hk_ge : n - d ≤ k := (Finset.mem_Ico.mp hk).1
              have hgt : n < k + d + 1 := by omega
              rw [θ.aCoeff_of_gt hgt, zero_mul]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have harg1 : t + (d : ℤ) + 1 - ↑(d + 1 + k) = t - (k : ℤ) := by push_cast; ring
            have hidx1 : d + 1 + k = k + d + 1 := by omega
            rw [harg1, hidx1]
          · have hsplit := sum_range_eq_add_Ico
              (fun i ↦ θ.aCoeff i * y (t + d + 1 - i)) (by omega : n + 1 ≤ d + 1)
            rw [hsplit]
            have hzero1 :
                ∑ i ∈ Finset.Ico (n + 1) (d + 1), θ.aCoeff i * y (t + d + 1 - i) = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hi_ge : n + 1 ≤ i := (Finset.mem_Ico.mp hi).1
              rw [θ.aCoeff_of_gt (by omega), zero_mul]
            have hzero2 :
                ∑ k ∈ Finset.range n, θ.aCoeff (k + d + 1) * y (t - k) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [θ.aCoeff_of_gt (by omega), zero_mul]
            rw [hzero1, hzero2, add_zero, add_zero]
        have hn0 : n ≠ 0 := by omega
        simp only [hn0, ↓reduceIte]
        rw [hsum_mat]
        have hrhs_clean :
            1 / θ.b0 *
                  (∑ k ∈ Finset.range n, θ.aCoeff (k + d + 1) * y (t - ↑k) -
                    ∑ r ∈ Finset.Ico 1 (m + 1), θ.bCoeff r * u (t + 1 - ↑r)) +
                trackingError y yStar (t + 1) * 0 +
              1 / θ.b0 *
                ∑ i ∈ Finset.range (d + 1),
                  θ.aCoeff (d - i) * trackingError y yStar (t + 1 + ↑i) +
            yStar (t + 1) * 0 +
          1 / θ.b0 *
            (∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + ↑i) -
              w (t + ↑d + 1)) =
            1 / θ.b0 *
              (∑ i ∈ Finset.range (d + 1),
                  θ.aCoeff (d - i) * trackingError y yStar (t + 1 + ↑i) +
                (∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + ↑i) -
                  w (t + ↑d + 1)) +
                ∑ k ∈ Finset.range n, θ.aCoeff (k + d + 1) * y (t - ↑k) -
                ∑ r ∈ Finset.Ico 1 (m + 1), θ.bCoeff r * u (t + 1 - ↑r)) := by
          ring
        rw [hrhs_clean, hsum_future, sub_add_eq_add_sub, hsum_a]
        ring
      · simp only [hi0, ↓reduceIte, hin, hieq, mul_zero, add_zero]
        have hsub : t + 1 - ((idx.1 - n : ℕ) : ℤ) = t - ((idx.1 - 1 - n : ℕ) : ℤ) := by omega
        rw [hsub]
        have huniq : ∑ j : Fin (n + m + d),
            (if j.1 + 1 = idx.1 then (1 : ℝ) else 0) *
              (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) =
            u (t - ((idx.1 - 1 - n : ℕ) : ℤ)) := by
          rw [Finset.sum_eq_single ⟨idx.1 - 1, by omega⟩]
          · have hj1 : idx.1 - 1 + 1 = idx.1 := by omega
            have hjn : ¬(idx.1 - 1 < n) := by omega
            simp [hj1, hjn]
          · intro j _ hjne
            have hj1 : j.1 + 1 ≠ idx.1 := fun h ↦ hjne (Fin.ext (by dsimp; omega))
            simp [hj1]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        exact huniq.symm

/-! ### Part 2: Error Filter State $\zeta(t)$ and Lifted State $\overline{\zeta}(t)$ -/

/-- Tracking-error state vector $\zeta(t) = [\varepsilon(t), \dots, \varepsilon(t - n' + 1)]^\top
\in \mathbb{R}^{n'}$ from Eq. (21). -/
noncomputable def errorStateVec (n' : ℕ) (y yStar : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin n') :=
  WithLp.toLp 2 fun idx : Fin n' ↦ trackingError y yStar (t - idx.1)

@[simp]
theorem errorStateVec_apply (n' : ℕ) (y yStar : ℤ → ℝ) (t : ℤ) (idx : Fin n') :
    (errorStateVec n' y yStar t).ofLp idx = trackingError y yStar (t - idx.1) := by
  rfl

/-- First coordinate extraction $\varepsilon(t) = \mathbf{e}_1^\top \zeta(t)$. -/
theorem inner_stdBasisVec_errorStateVec {n' : ℕ} (hn' : 1 ≤ n') (y yStar : ℤ → ℝ) (t : ℤ) :
    ⟪stdBasisVec n' ⟨0, by omega⟩, errorStateVec n' y yStar t⟫ = trackingError y yStar t := by
  simp

/-- Companion matrix $A_l \in \mathbb{R}^{n' \times n'}$ of the reference denominator polynomial
$\mathbf{L}(z^{-1})$ from Eq. (21). -/
def errorFilterMat {n' d : ℕ} (ref : RefModelParams n' d) : Matrix (Fin n') (Fin n') ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then -ref.l j
    else if j.1 + 1 = i.1 then 1 else 0

theorem errorFilterMat_apply {n' d : ℕ} (ref : RefModelParams n' d) (i j : Fin n') :
    errorFilterMat ref i j =
      if i.1 = 0 then -ref.l j
      else if j.1 + 1 = i.1 then 1 else 0 := by
  rfl

/-- **Error filter state equation**: for $n' \ge 1$,
$\zeta(t + 1) = A_l \zeta(t) + \mathbf{e}_1 \overline{\varepsilon}(t + 1)$. -/
theorem errorStateVec_add_one {n' d : ℕ} (hn' : 1 ≤ n') (ref : RefModelParams n' d)
    (y yStar : ℤ → ℝ) (t : ℤ) :
    errorStateVec n' y yStar (t + 1) =
      matMulVec (errorFilterMat ref) (errorStateVec n' y yStar t) +
        auxTrackingError ref y yStar (t + 1) • stdBasisVec n' ⟨0, by omega⟩ := by
  ext idx
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matMulVec_ofLp, Matrix.mulVec, dotProduct, errorFilterMat, Matrix.of_apply, errorStateVec_apply,
    stdBasisVec_apply, Fin.ext_iff]
  by_cases hi0 : idx.1 = 0
  · simp only [hi0, ↓reduceIte, mul_one, Nat.cast_zero, sub_zero]
    rw [auxTrackingError_eq_weightedOutput_trackingError, weightedOutput_eq]
    have hsum : ∑ j : Fin n', -ref.l j * trackingError y yStar (t - j.1) =
        -(∑ j : Fin n', ref.l j * trackingError y yStar (t + 1 - (j.1 + 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : t + 1 - ((j.1 : ℤ) + 1) = t - (j.1 : ℤ) := by ring
      simp only [harg]
      ring
    rw [hsum]
    ring
  · simp only [hi0, ↓reduceIte, mul_zero, add_zero]
    have hsub : t + 1 - (idx.1 : ℤ) = t - ((idx.1 - 1 : ℕ) : ℤ) := by omega
    rw [hsub]
    have huniq : ∑ j : Fin n',
        (if j.1 + 1 = idx.1 then (1 : ℝ) else 0) * trackingError y yStar (t - j.1) =
        trackingError y yStar (t - ((idx.1 - 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_eq_single ⟨idx.1 - 1, by omega⟩]
      · have hj1 : idx.1 - 1 + 1 = idx.1 := by omega
        simp [hj1]
      · intro j _ hjne
        have hj1 : j.1 + 1 ≠ idx.1 := fun h ↦ hjne (Fin.ext (by dsimp; omega))
        simp [hj1]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact huniq.symm

/-- Lifted error state vector
$\overline{\zeta}(t) = [\zeta(t + d + 1)^\top, \dots, \zeta(t + 1)^\top]^\top
\in \mathbb{R}^{n'(d+1)}$ from Eq. (23). -/
noncomputable def liftedErrorStateVec (n' d : ℕ) (y yStar : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (n' * (d + 1))) :=
  WithLp.toLp 2 fun idx : Fin (n' * (d + 1)) ↦
    trackingError y yStar (t + (d + 1 - idx.1 / n' : ℕ) - (idx.1 % n' : ℕ))

@[simp]
theorem liftedErrorStateVec_apply (n' d : ℕ) (y yStar : ℤ → ℝ) (t : ℤ)
    (idx : Fin (n' * (d + 1))) :
    (liftedErrorStateVec n' d y yStar t).ofLp idx =
      trackingError y yStar (t + (d + 1 - idx.1 / n' : ℕ) - (idx.1 % n' : ℕ)) := by
  rfl

/-- Lifted error filter matrix $\widetilde{A}_l \in \mathbb{R}^{(n'(d+1)) \times (n'(d+1))}$
from Eq. (23) with $A_l$ in the top-left $n' \times n'$ block and $I_{n'}$ on the
block subdiagonal. -/
@[expose] def liftedErrorFilterMat {n' d : ℕ} (ref : RefModelParams n' d) :
    Matrix (Fin (n' * (d + 1))) (Fin (n' * (d + 1))) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n' then
      if hj : j.1 < n' then errorFilterMat ref ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if j.1 + n' = i.1 then 1 else 0

theorem liftedErrorFilterMat_apply {n' d : ℕ} (ref : RefModelParams n' d)
    (i j : Fin (n' * (d + 1))) :
    liftedErrorFilterMat ref i j =
      if hi : i.1 < n' then
        if hj : j.1 < n' then errorFilterMat ref ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if j.1 + n' = i.1 then 1 else 0 := by
  rfl

/-- **Lifted error state dynamics**: for $n' \ge 1$,
$\overline{\zeta}(t + 1) = \widetilde{A}_l \overline{\zeta}(t) +
\mathbf{e}_1 \overline{\varepsilon}(t + d + 2)$. -/
theorem liftedErrorStateVec_add_one {n' d : ℕ} (hn' : 1 ≤ n') (ref : RefModelParams n' d)
    (y yStar : ℤ → ℝ) (t : ℤ) :
    liftedErrorStateVec n' d y yStar (t + 1) =
      matMulVec (liftedErrorFilterMat ref) (liftedErrorStateVec n' d y yStar t) +
        auxTrackingError ref y yStar (t + d + 2) •
          stdBasisVec (n' * (d + 1)) ⟨0, by positivity⟩ := by
  have hstep := errorStateVec_add_one hn' ref y yStar (t + d + 1)
  have htd2 : t + (d : ℤ) + 1 + 1 = t + (d : ℤ) + 2 := by ring
  rw [htd2] at hstep
  ext idx
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matMulVec_ofLp, Matrix.mulVec, dotProduct,
    liftedErrorStateVec_apply, stdBasisVec_apply, Fin.ext_iff]
  by_cases hi : idx.1 < n'
  · have hdiv0 : idx.1 / n' = 0 := Nat.div_eq_of_lt hi
    have hmod : idx.1 % n' = idx.1 := Nat.mod_eq_of_lt hi
    have hcomp := congr_fun (congr_arg WithLp.ofLp hstep) ⟨idx.1, hi⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      matMulVec_ofLp, Matrix.mulVec, dotProduct, errorStateVec_apply, stdBasisVec_apply,
      Fin.ext_iff] at hcomp
    have hsplit_sum :
        ∑ j : Fin (n' * (d + 1)),
          liftedErrorFilterMat ref idx j *
            trackingError y yStar (t + ↑(d + 1 - j.1 / n') - ↑(j.1 % n')) =
          ∑ j : Fin n',
            errorFilterMat ref ⟨idx.1, hi⟩ j * trackingError y yStar (t + (d + 1 : ℕ) - j.1) := by
      simp only [liftedErrorFilterMat, Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        (if i_lt : idx.1 < n' then
           if hj : j < n' then errorFilterMat ref ⟨idx.1, i_lt⟩ ⟨j, hj⟩ else 0
         else if j + n' = idx.1 then 1 else 0) *
          trackingError y yStar (t + ↑(d + 1 - j / n') - ↑(j % n')))]
      have hprod_eq : n' * (d + 1) = n' + n' * d := by ring
      simp only [hprod_eq]
      rw [Finset.sum_range_add]
      have htail :
          ∑ s ∈ Finset.range (n' * d),
            (if i_lt : idx.1 < n' then
               if hj : n' + s < n' then errorFilterMat ref ⟨idx.1, i_lt⟩ ⟨n' + s, hj⟩ else 0
             else if n' + s + n' = idx.1 then 1 else 0) *
              trackingError y yStar
                (t + ↑(d + 1 - (n' + s) / n') - ↑((n' + s) % n')) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hnot : ¬(n' + s < n') := by omega
        simp [hi, hnot]
      rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_div : j.1 / n' = 0 := Nat.div_eq_of_lt j.2
      have hj_mod : j.1 % n' = j.1 := Nat.mod_eq_of_lt j.2
      simp only [hi, j.2, ↓reduceDIte, hj_div, Nat.sub_zero, hj_mod]
    rw [hsplit_sum]
    have harg1 : t + 1 + ↑(d + 1 - idx.1 / n') - ↑(idx.1 % n') =
        t + (d : ℤ) + 2 - (idx.1 : ℤ) := by
      rw [hdiv0, hmod, Nat.sub_zero]
      push_cast
      ring
    have harg2 : ∀ j : Fin n',
        t + (d + 1 : ℕ) - (j.1 : ℤ) = t + (d : ℤ) + 1 - (j.1 : ℤ) := by
      intro j
      push_cast
      ring
    rw [harg1]
    simp only [harg2]
    exact hcomp
  · have hi0 : idx.1 ≠ 0 := by omega
    simp only [hi0, ↓reduceIte, mul_zero, add_zero]
    have huniq :
        ∑ j : Fin (n' * (d + 1)),
          liftedErrorFilterMat ref idx j *
            trackingError y yStar (t + ↑(d + 1 - j.1 / n') - ↑(j.1 % n')) =
          trackingError y yStar
            (t + ↑(d + 1 - (idx.1 - n') / n') - ↑((idx.1 - n') % n')) := by
      simp only [liftedErrorFilterMat, Matrix.of_apply, hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨idx.1 - n', by omega⟩]
      · have hj_eq : idx.1 - n' + n' = idx.1 := by omega
        simp [hj_eq]
      · intro j _ hjne
        have hj_ne : j.1 + n' ≠ idx.1 := fun h ↦ hjne (Fin.ext (by dsimp; omega))
        simp [hj_ne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [huniq]
    congr 1
    have hdiv_step : idx.1 / n' = (idx.1 - n') / n' + 1 := by
      have hsplit : idx.1 = (idx.1 - n') + n' := by omega
      conv_lhs => rw [hsplit, Nat.add_div_right _ (by omega : 0 < n')]
    have hmod_step : idx.1 % n' = (idx.1 - n') % n' := by
      have hsplit : idx.1 = (idx.1 - n') + n' := by omega
      conv_lhs => rw [hsplit, Nat.add_mod_right]
    have hdiv_le : idx.1 / n' ≤ d + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < n')]
      have hmul : (d + 1) * n' = n' * (d + 1) := Nat.mul_comm _ _
      omega
    rw [hdiv_step, hmod_step]
    omega

/-! ### Part 3: Augmented State $\overline{\phi}(t)$ and Matrix $\widetilde{A}_g(\theta)$ -/

/-- Dimension $N = n + m + d + n'(d + 1)$ of the augmented good model state
$\overline{\phi}(t)$. -/
@[expose] def augDim (n m d n' : ℕ) : ℕ :=
  n + m + d + n' * (d + 1)

theorem augDim_def (n m d n' : ℕ) : augDim n m d n' = n + m + d + n' * (d + 1) := by
  rfl

private lemma sum_fin_augDim {n m d n' : ℕ} (f : Fin (augDim n m d n') → ℝ) :
    ∑ j : Fin (augDim n m d n'), f j =
      (∑ j : Fin (n + m + d), f ⟨j.1, by unfold augDim; omega⟩) +
        ∑ q : Fin (n' * (d + 1)), f ⟨n + m + d + q.1, by unfold augDim; omega⟩ := by
  have h1 : ∑ j : Fin (augDim n m d n'), f j =
      ∑ k ∈ Finset.range ((n + m + d) + n' * (d + 1)),
        if hk : k < augDim n m d n' then f ⟨k, hk⟩ else 0 := by
    have h2 := Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < augDim n m d n' then f ⟨k, hk⟩ else 0) (augDim n m d n')
    simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta, augDim] using h2
  rw [h1, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < augDim n m d n' := by unfold augDim; omega
    simp only [hj, ↓reduceDIte]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : n + m + d + q.1 < augDim n m d n' := by unfold augDim; omega
    simp only [hq, ↓reduceDIte]

/-- Augmented state vector $\overline{\phi}(t) = [\phi(t)^\top, \overline{\zeta}(t)^\top]^\top
\in \mathbb{R}^{n + m + d + n'(d + 1)}$. -/
noncomputable def augRegressorVec (n m d n' : ℕ) (y yStar u : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun idx : Fin (augDim n m d n') ↦
    if h : idx.1 < n + m + d then
      (regressorVec n m d y u t).ofLp ⟨idx.1, h⟩
    else
      (liftedErrorStateVec n' d y yStar t).ofLp
        ⟨idx.1 - (n + m + d), by have hidx := idx.2; unfold augDim at hidx; omega⟩

@[simp]
theorem augRegressorVec_apply_left {n m d n' : ℕ} (y yStar u : ℤ → ℝ) (t : ℤ)
    (idx : Fin (n + m + d)) :
    (augRegressorVec n m d n' y yStar u t).ofLp ⟨idx.1, by unfold augDim; omega⟩ =
      (regressorVec n m d y u t).ofLp idx := by
  simp [augRegressorVec, idx.2]

@[simp]
theorem augRegressorVec_apply_right {n m d n' : ℕ} (y yStar u : ℤ → ℝ) (t : ℤ)
    (idx : Fin (n' * (d + 1))) :
    (augRegressorVec n m d n' y yStar u t).ofLp ⟨n + m + d + idx.1, by unfold augDim; omega⟩ =
      (liftedErrorStateVec n' d y yStar t).ofLp idx := by
  have hnot : ¬(n + m + d + idx.1 < n + m + d) := by omega
  simp [augRegressorVec, hnot]

/-- Norm dominance $\|\phi(t)\| \le \|\overline{\phi}(t)\|$. -/
theorem norm_regressorVec_le_norm_augRegressorVec (n m d n' : ℕ) (y yStar u : ℤ → ℝ) (t : ℤ) :
    ‖regressorVec n m d y u t‖ ≤ ‖augRegressorVec n m d n' y yStar u t‖ := by
  have hsq : ‖regressorVec n m d y u t‖ ^ 2 ≤ ‖augRegressorVec n m d n' y yStar u t‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, sum_fin_augDim]
    simp only [augRegressorVec_apply_left]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (regressorVec n m d y u t),
    norm_nonneg (augRegressorVec n m d n' y yStar u t)]

/-- Coupling matrix $\tilde{B}(\theta) \in \mathbb{R}^{(n + m + d) \times (n'(d + 1))}$ mapping
$\overline{\zeta}(t)$ into the $\varepsilon$-terms of Eq. (19). -/
noncomputable def goodCouplingMat {n m : ℕ} (d n' : ℕ) (θ : PlantParams n m) :
    Matrix (Fin (n + m + d)) (Fin (n' * (d + 1))) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = d * n' then 1 else 0)
    else if i.1 = n then
      if j.1 % n' = 0 ∧ j.1 / n' ≤ d then θ.aCoeff (j.1 / n') / θ.b0 else 0
    else 0

theorem goodCouplingMat_apply {n m : ℕ} (d n' : ℕ) (θ : PlantParams n m)
    (i : Fin (n + m + d)) (j : Fin (n' * (d + 1))) :
    goodCouplingMat d n' θ i j =
      if i.1 = 0 then (if j.1 = d * n' then 1 else 0)
      else if i.1 = n then
        if j.1 % n' = 0 ∧ j.1 / n' ≤ d then θ.aCoeff (j.1 / n') / θ.b0 else 0
      else 0 := by
  rfl

/-- Augmented good model matrix
$\widetilde{A}_g(\theta) = \begin{bmatrix} A_g(\theta) & \tilde{B}(\theta) \\ 0 & \widetilde{A}_l
\end{bmatrix} \in \mathbb{R}^{N \times N}$ from Eq. (25). -/
noncomputable def augGoodModelMat {n m d n' : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) :
    Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n + m + d then
      if hj : j.1 < n + m + d then
        goodModelMat d θ ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else
        goodCouplingMat d n' θ ⟨i.1, hi⟩
          ⟨j.1 - (n + m + d), by have hj2 := j.2; unfold augDim at hj2; omega⟩
    else
      if hj : j.1 < n + m + d then 0
      else liftedErrorFilterMat ref
        ⟨i.1 - (n + m + d), by have hi2 := i.2; unfold augDim at hi2; omega⟩
        ⟨j.1 - (n + m + d), by have hj2 := j.2; unfold augDim at hj2; omega⟩

theorem augGoodModelMat_apply {n m d n' : ℕ} (θ : PlantParams n m)
    (ref : RefModelParams n' d) (i j : Fin (augDim n m d n')) :
    augGoodModelMat θ ref i j =
      if hi : i.1 < n + m + d then
        if hj : j.1 < n + m + d then
          goodModelMat d θ ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else
          goodCouplingMat d n' θ ⟨i.1, hi⟩
            ⟨j.1 - (n + m + d), by have hj2 := j.2; unfold augDim at hj2; omega⟩
      else
        if hj : j.1 < n + m + d then 0
        else liftedErrorFilterMat ref
          ⟨i.1 - (n + m + d), by have hi2 := i.2; unfold augDim at hi2; omega⟩
          ⟨j.1 - (n + m + d), by have hj2 := j.2; unfold augDim at hj2; omega⟩ := by
  rfl

/-- Exogenous input vector $\eta(t) \in \mathbb{R}^{n + m + d + n'(d + 1)}$ from Eq. (24)
and Eq. (25), supported on coordinates $0$ and $n$ ($\mathbf{e}_1$ and
$\mathbf{e}_{n+1}$ in 1-based indexing). -/
noncomputable def goodExogVec {n m : ℕ} (d n' : ℕ) (θ : PlantParams n m)
    (yStar w : ℤ → ℝ) (t : ℤ) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun idx : Fin (augDim n m d n') ↦
    if idx.1 = 0 then yStar (t + 1)
    else if idx.1 = n then
      (1 / θ.b0) *
        ((∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) - w (t + d + 1))
    else 0

theorem goodExogVec_apply {n m : ℕ} (d n' : ℕ) (θ : PlantParams n m)
    (yStar w : ℤ → ℝ) (t : ℤ) (idx : Fin (augDim n m d n')) :
    (goodExogVec d n' θ yStar w t).ofLp idx =
      if idx.1 = 0 then yStar (t + 1)
      else if idx.1 = n then
        (1 / θ.b0) *
          ((∑ i ∈ Finset.range (d + 1), θ.aCoeff (d - i) * yStar (t + 1 + i)) -
            w (t + d + 1))
      else 0 := by
  rfl

/-- **Augmented Good Model**: when $1 \le n$, $1 \le d$, $1 \le n'$,
$b_0 \ne 0$, and the plant equation holds at $t + d + 1$,
$\overline{\phi}(t + 1) = \widetilde{A}_g(\theta)\overline{\phi}(t) + \eta(t) +
\mathbf{e}_{n+m+d+1}\overline{\varepsilon}(t + d + 2)$. -/
theorem augRegressorVec_add_one_good {n m d n' : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hn' : 1 ≤ n')
    {θ : PlantParams n m} (hb0 : θ.b0 ≠ 0) (ref : RefModelParams n' d)
    {y yStar u w : ℤ → ℝ} {t : ℤ}
    (hplant : SatisfiesPlant d θ y u w (t + d + 1)) :
    augRegressorVec n m d n' y yStar u (t + 1) =
      matMulVec (augGoodModelMat θ ref) (augRegressorVec n m d n' y yStar u t) +
        goodExogVec d n' θ yStar w t +
        auxTrackingError ref y yStar (t + d + 2) •
          stdBasisVec (augDim n m d n')
            ⟨n + m + d, by
              have hpos : 0 < n' * (d + 1) := by positivity
              unfold augDim
              omega⟩ := by
  have hphi := regressorVec_add_one_good hn hd hb0 (yStar := yStar) hplant
  have hzeta := liftedErrorStateVec_add_one hn' ref y yStar t
  ext idx
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matMulVec_ofLp, Matrix.mulVec, dotProduct, goodExogVec, stdBasisVec_apply, Fin.ext_iff]
  rw [sum_fin_augDim]
  simp only [augRegressorVec_apply_left, augRegressorVec_apply_right]
  by_cases hi : idx.1 < n + m + d
  · have hi_ne_top : idx.1 ≠ n + m + d := by omega
    simp only [augRegressorVec, hi, ↓reduceDIte, hi_ne_top]
    have hcomp := congr_fun (congr_arg WithLp.ofLp hphi) ⟨idx.1, hi⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      matMulVec_ofLp, Matrix.mulVec, dotProduct, stdBasisVec_apply, Fin.ext_iff] at hcomp
    rw [hcomp]
    have hleft_sum :
        ∑ j : Fin (n + m + d),
          augGoodModelMat θ ref idx ⟨j.1, by unfold augDim; omega⟩ *
            (regressorVec n m d y u t).ofLp j =
          ∑ j : Fin (n + m + d),
            goodModelMat d θ ⟨idx.1, hi⟩ j * (regressorVec n m d y u t).ofLp j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [augGoodModelMat, Matrix.of_apply, hi, j.2]
    have hright_sum :
        ∑ q : Fin (n' * (d + 1)),
          augGoodModelMat θ ref idx ⟨n + m + d + q.1, by unfold augDim; omega⟩ *
            (liftedErrorStateVec n' d y yStar t).ofLp q =
          ∑ q : Fin (n' * (d + 1)),
            goodCouplingMat d n' θ ⟨idx.1, hi⟩ q * (liftedErrorStateVec n' d y yStar t).ofLp q := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hnot : ¬(n + m + d + q.1 < n + m + d) := by omega
      have hsub : n + m + d + q.1 - (n + m + d) = q.1 := by omega
      simp [augGoodModelMat, Matrix.of_apply, hi, hnot, hsub]
    rw [hleft_sum, hright_sum]
    have hcoup :
        ∑ q : Fin (n' * (d + 1)),
          goodCouplingMat d n' θ ⟨idx.1, hi⟩ q * (liftedErrorStateVec n' d y yStar t).ofLp q =
          trackingError y yStar (t + 1) * (if idx.1 = 0 then 1 else 0) +
            ((1 / θ.b0) *
              ∑ i ∈ Finset.range (d + 1),
                θ.aCoeff (d - i) * trackingError y yStar (t + 1 + i)) *
              (if idx.1 = n then 1 else 0) := by
      by_cases hi0 : idx.1 = 0
      · have hn0 : n ≠ 0 := by omega
        simp only [goodCouplingMat, Matrix.of_apply, hi0, hn0.symm, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single ⟨d * n', by
          have : d * n' < (d + 1) * n' := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          linarith [Nat.mul_comm n' (d + 1)]⟩]
        · simp only [↓reduceIte, one_mul, liftedErrorStateVec_apply]
          have hdiv : d * n' / n' = d := Nat.mul_div_cancel d (by omega)
          have hmod : d * n' % n' = 0 := Nat.mul_mod_left d n'
          rw [hdiv, hmod]
          simp
        · intro q _ hqne
          have hq1 : q.1 ≠ d * n' := fun h ↦ hqne (Fin.ext h)
          simp [hq1]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · by_cases hin : idx.1 = n
        · have hn0 : n ≠ 0 := by omega
          simp only [goodCouplingMat, Matrix.of_apply, hin, hn0, ↓reduceIte, mul_zero,
            zero_add, mul_one]
          rw [← Finset.sum_subset (s₁ := Finset.image
              (fun q : Fin (d + 1) ↦ (⟨q.1 * n', by
                have : q.1 * n' < (d + 1) * n' := Nat.mul_lt_mul_of_pos_right q.2 (by omega)
                linarith [Nat.mul_comm n' (d + 1)]⟩ : Fin (n' * (d + 1)))) Finset.univ)
              (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ hab ↦ by
              have hval : a.1 * n' = b.1 * n' := congr_arg Fin.val hab
              exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hval))]
            have hsum_range :
                ∑ x : Fin (d + 1),
                  (if (⟨x.1 * n', by
                    have : x.1 * n' < (d + 1) * n' := Nat.mul_lt_mul_of_pos_right x.2 (by omega)
                    linarith [Nat.mul_comm n' (d + 1)]⟩ : Fin (n' * (d + 1))).1 % n' = 0 ∧
                      (⟨x.1 * n', by
                        have : x.1 * n' < (d + 1) * n' := Nat.mul_lt_mul_of_pos_right x.2 (by omega)
                        linarith [Nat.mul_comm n' (d + 1)]⟩ : Fin (n' * (d + 1))).1 / n' ≤ d then
                    θ.aCoeff ((⟨x.1 * n', by
                      have : x.1 * n' < (d + 1) * n' := Nat.mul_lt_mul_of_pos_right x.2 (by omega)
                      linarith [Nat.mul_comm n' (d + 1)]⟩ : Fin (n' * (d + 1))).1 / n') / θ.b0
                  else 0) *
                    (liftedErrorStateVec n' d y yStar t).ofLp ⟨x.1 * n', by
                      have : x.1 * n' < (d + 1) * n' := Nat.mul_lt_mul_of_pos_right x.2 (by omega)
                      linarith [Nat.mul_comm n' (d + 1)]⟩ =
                  ∑ i ∈ Finset.range (d + 1),
                    if hi_r : i < d + 1 then
                      (if i * n' % n' = 0 ∧ i * n' / n' ≤ d then
                        θ.aCoeff (i * n' / n') / θ.b0 else 0) *
                        (liftedErrorStateVec n' d y yStar t).ofLp
                          ⟨i * n', by
                            have : i * n' < (d + 1) * n' :=
                              Nat.mul_lt_mul_of_pos_right hi_r (by omega)
                            linarith [Nat.mul_comm n' (d + 1)]⟩
                    else 0 := by
              have h2 := Fin.sum_univ_eq_sum_range (fun i ↦
                if hi_r : i < d + 1 then
                  (if i * n' % n' = 0 ∧ i * n' / n' ≤ d then
                    θ.aCoeff (i * n' / n') / θ.b0 else 0) *
                    (liftedErrorStateVec n' d y yStar t).ofLp
                      ⟨i * n', by
                        have : i * n' < (d + 1) * n' :=
                          Nat.mul_lt_mul_of_pos_right hi_r (by omega)
                        linarith [Nat.mul_comm n' (d + 1)]⟩
                else 0) (d + 1)
              simpa only [Fin.is_lt, ↓reduceDIte] using h2
            rw [hsum_range,
              ← Finset.sum_range_reflect
                (fun i ↦ θ.aCoeff (d - i) * trackingError y yStar (t + 1 + (i : ℤ))) (d + 1),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi_r ↦ ?_
            have hi_lt : i < d + 1 := Finset.mem_range.mp hi_r
            have hmod : i * n' % n' = 0 := Nat.mul_mod_left i n'
            have hdiv : i * n' / n' = i := Nat.mul_div_cancel i (by omega)
            have hle : i ≤ d := Nat.lt_succ_iff.mp hi_lt
            simp only [hi_lt, ↓reduceDIte, hmod, hdiv, hle, and_self, ↓reduceIte,
              liftedErrorStateVec_apply]
            have hidx_eq : d - (d + 1 - 1 - i) = i := by omega
            have harg_eq : t + 1 + ((d + 1 - 1 - i : ℕ) : ℤ) = t + ↑(d + 1 - i) - (0 : ℕ) := by
              omega
            rw [hidx_eq, harg_eq]
            ring
          · intro q _ hq_not
            suffices hcond : ¬(q.1 % n' = 0 ∧ q.1 / n' ≤ d) by simp [hcond]
            rintro ⟨hmod0, hdiv_le⟩
            apply hq_not
            refine Finset.mem_image.mpr
              ⟨⟨q.1 / n', Nat.lt_succ_of_le hdiv_le⟩, Finset.mem_univ _, ?_⟩
            ext
            dsimp
            linarith [Nat.div_add_mod q.1 n', Nat.mul_comm n' (q.1 / n')]
        · simp [goodCouplingMat, Matrix.of_apply, hi0, hin]
    rw [hcoup]
    have hn0 : n ≠ 0 := by omega
    by_cases hi0 : idx.1 = 0
    · simp [hi0, hn0.symm]
    · by_cases hin : idx.1 = n
      · simp [hin, hn0]
      · simp [hi0, hin]
  · have hi0 : idx.1 ≠ 0 := by omega
    have hin : idx.1 ≠ n := by omega
    simp only [augRegressorVec, hi, ↓reduceDIte, hi0, hin, ↓reduceIte]
    have hcomp := congr_fun (congr_arg WithLp.ofLp hzeta)
      ⟨idx.1 - (n + m + d), by have hidx := idx.2; unfold augDim at hidx; omega⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      matMulVec_ofLp, Matrix.mulVec, dotProduct, stdBasisVec_apply, Fin.ext_iff] at hcomp
    rw [hcomp]
    have hleft0 :
        ∑ j : Fin (n + m + d),
          augGoodModelMat θ ref idx ⟨j.1, by unfold augDim; omega⟩ *
            (regressorVec n m d y u t).ofLp j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [augGoodModelMat, Matrix.of_apply, hi, j.2]
    have hright_sum :
        ∑ q : Fin (n' * (d + 1)),
          augGoodModelMat θ ref idx ⟨n + m + d + q.1, by unfold augDim; omega⟩ *
            (liftedErrorStateVec n' d y yStar t).ofLp q =
          ∑ q : Fin (n' * (d + 1)),
            liftedErrorFilterMat ref
              ⟨idx.1 - (n + m + d), by have hidx := idx.2; unfold augDim at hidx; omega⟩ q *
              (liftedErrorStateVec n' d y yStar t).ofLp q := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hnot : ¬(n + m + d + q.1 < n + m + d) := by omega
      have hsub : n + m + d + q.1 - (n + m + d) = q.1 := by omega
      simp [augGoodModelMat, Matrix.of_apply, hi, hnot, hsub]
    rw [hleft0, zero_add, hright_sum, add_zero]
    congr 1
    have hiff : idx.1 - (n + m + d) = 0 ↔ idx.1 = n + m + d := by omega
    congr 1
    exact if_congr hiff rfl rfl

end Papers.arxiv_2109_10611
