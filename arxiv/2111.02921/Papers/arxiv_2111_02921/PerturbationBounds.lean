module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wang, Chen Gong, Nuo Huang, Zhengyuan
   Xu, "Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS
   Environment", arXiv:2111.02921 (v5), https://arxiv.org/abs/2111.02921. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02921.ConstellationMed
public import Papers.arxiv_2111_02921.OamGainRatios
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Perturbation Bounds for Normalized MED Difference (Theorems 1 and 2)

This module formalizes the two main perturbation theorems and their asymptotic $O(\cdot)$
corollaries from Section IV-C and Appendices A and B of
Yuan Wang, Chen Gong, Nuo Huang, and Zhengyuan Xu,
*Map-Assisted Constellation Design for mmWave WDM with OAM in Short-Range LOS Environment*
(`arXiv:2111.02921v5`), together with an explicit non-degenerate intended-domain witness.

## Main declarations

- `Papers.arxiv_2111_02921.norm_mulVec_le_frobenius_mul`: submultiplicativity
  $\|\mathbf{A}\mathbf{v}\|_2 \le \|\mathbf{A}\|_F \|\mathbf{v}\|_2$.
- `Papers.arxiv_2111_02921.medDiff_nonuniform_linkgain_bound` and
  `Papers.arxiv_2111_02921.medDiff_nonuniform_linkgain_isBigO`: Theorem 1
  (`theorem.dmin_diff_nonuniform_linkgain` / Appendix A) bounding $\Delta\bar{d}_{\min}^{\Delta
  \mathbf{H}}$ linearly in $\|\Delta\mathbf{H}\|_F$.
- `Papers.arxiv_2111_02921.powerAmpMatrix`, `Papers.arxiv_2111_02921.medPower`, and
  `Papers.arxiv_2111_02921.normMedDiffPower`: fixed-power allocation channel amplitude matrix
  $\mathbf{A} = \sqrt{\mathrm{diag}(\mathbf{p})}$, pre-allocated MED
  $d_{\min}(\mathbf{H}, \mathbf{p}, \mathcal{S})$, and normalized MED difference
  $\Delta\bar{d}_{\min}^{\mathbf{p}}$.
- `Papers.arxiv_2111_02921.medDiff_power_allocation_bound` and
  `Papers.arxiv_2111_02921.medDiff_power_allocation_isBigO`: Theorem 2
  (`theorem.dmin_diff_power_allocation` / Appendix B) bounding $\Delta\bar{d}_{\min}^{\mathbf{p}}$
  linearly in $\|\mathbf{p}^{(o)} - \mathbf{p}^{(f)}\|_2$.
- `Papers.arxiv_2111_02921.intendedDomain_joint_witness`: concrete non-vacuous $U = 2, M = 2$
  mmWave WDM–OAM realization satisfying all hypotheses of Theorems 1 and 2 simultaneously.

## Source correspondence

- `chapters/Sec4_Constellation.tex`: Theorems 1 and 2 (lines 128–182).
- `chapters/Appendices.tex`: Appendices A and B (`\eqref{equ.deltaH_upperbound}`–
  `\eqref{equ.pfSopoSo}`, lines 142–200).

## Formalization Notes

- In Appendix B (`chapters/Appendices.tex`, lines 172–176), the intermediate derivation writes
  $|h_i|^2 / N_i$ instead of $|h_i|^2$ (from an earlier noise-normalized convention); for unit-noise
  or uniform AWGN $N_i = N_0$ the factor $1/N_0$ cancels identically between numerator and
  denominator, yielding the exact stated bound in Theorem 2.
-/

@[expose] public section

namespace Papers.arxiv_2111_02921

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Frobenius Norm Matrix-Vector Bound and Gram-Isometry Lemma -/

/-- Euclidean matrix-vector norm bound $\|\mathbf{A}\mathbf{v}\|_2 \le \|\mathbf{A}\|_F
\|\mathbf{v}\|_2$ (`chapters/Appendices.tex`, line 156). -/
theorem norm_mulVec_le_frobenius_mul {U : ℕ} (A : Matrix (Fin U) (Fin U) ℂ)
    (v : EuclideanSpace ℂ (Fin U)) :
    ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ := by
  have hsq :
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (A *ᵥ v.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    have hsum_nonneg : 0 ≤ ∑ i : Fin U, ∑ j : Fin U, ‖A i j‖ ^ 2 := by positivity
    rw [Real.sq_sqrt hsum_nonneg, Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hcomp :
        ‖((EuclideanSpace.equiv (Fin U) ℂ).symm (A *ᵥ v.ofLp)).ofLp u‖ =
          ‖(A *ᵥ v.ofLp) u‖ := rfl
    rw [hcomp]
    have htri : ‖(A *ᵥ v.ofLp) u‖ ≤ ∑ k : Fin U, ‖A u k‖ * ‖v k‖ := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ‖∑ k : Fin U, A u k * v.ofLp k‖ ≤ ∑ k : Fin U, ‖A u k * v.ofLp k‖ := norm_sum_le _ _
        _ = ∑ k : Fin U, ‖A u k‖ * ‖v k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
    have hcs :
        (∑ k : Fin U, ‖A u k‖ * ‖v k‖) ^ 2 ≤
          (∑ k : Fin U, ‖A u k‖ ^ 2) * (∑ k : Fin U, ‖v k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖A u k‖) (fun k ↦ ‖v k‖)
    calc
      ‖(A *ᵥ v.ofLp) u‖ ^ 2 ≤ (∑ k : Fin U, ‖A u k‖ * ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ k : Fin U, ‖A u k‖ ^ 2) * (∑ k : Fin U, ‖v k‖ ^ 2) := hcs
      _ = (∑ k : Fin U, ‖A u k‖ ^ 2) * ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have h1 : 0 ≤ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (A *ᵥ v.ofLp)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖A‖ * ‖v‖ := by positivity
  nlinarith

/-- If ${\mathbf{H}^{(2)}}^H \mathbf{H}^{(2)} = \mathbf{M}^H \mathbf{M}$, then
$\|\mathbf{H}^{(2)} \mathbf{w}\|_2 = \|\mathbf{M}\mathbf{w}\|_2$ for every vector
$\mathbf{w} \in \mathbb{C}^U$ (`chapters/Appendices.tex`, line 147). -/
lemma norm_mulVec_eq_of_gram_eq {U : ℕ} {H₂ M : Matrix (Fin U) (Fin U) ℂ}
    (hgram : H₂ᴴ * H₂ = Mᴴ * M) (w : EuclideanSpace ℂ (Fin U)) :
    ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ w.ofLp)‖ =
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (M *ᵥ w.ofLp)‖ := by
  have hquad : ∀ B : Matrix (Fin U) (Fin U) ℂ,
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (B *ᵥ w.ofLp)‖ ^ 2 =
        (∑ u : Fin U, ∑ v : Fin U, star (w.ofLp u) * (Bᴴ * B) u v * w.ofLp v).re := by
    intro B
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ u : Fin U, ∑ v : Fin U, star (w.ofLp u) * (Bᴴ * B) u v * w.ofLp v) =
          ∑ k : Fin U, star ((B *ᵥ w.ofLp) k) * (B *ᵥ w.ofLp) k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap1 :
          (∑ v : Fin U, ∑ u : Fin U, ∑ k : Fin U,
            star (w.ofLp u) * (star (B k u) * B k v) * w.ofLp v) =
          ∑ v : Fin U, ∑ k : Fin U, ∑ u : Fin U,
            star (w.ofLp u) * (star (B k u) * B k v) * w.ofLp v := by
        refine Fintype.sum_congr _ _ fun v ↦ ?_
        rw [Finset.sum_comm]
      rw [hswap1, Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun k ↦ ?_
      refine Fintype.sum_congr _ _ fun v ↦ Fintype.sum_congr _ _ fun u ↦ by ring
    rw [hsum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ‖((EuclideanSpace.equiv (Fin U) ℂ).symm (B *ᵥ w.ofLp)).ofLp k‖ ^ 2 =
        ‖(B *ᵥ w.ofLp) k‖ ^ 2 := rfl
    rw [hk, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsq :
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ w.ofLp)‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (M *ᵥ w.ofLp)‖ ^ 2 := by
    rw [hquad H₂, hquad M, hgram]
  have h1 : 0 ≤ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ w.ofLp)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (M *ᵥ w.ofLp)‖ := norm_nonneg _
  nlinarith

/-! ### Theorem 1: Non-Uniform Link Gain Perturbation Bound (Section IV-C & Appendix A) -/

/-- **Theorem 1** (`theorem.dmin_diff_nonuniform_linkgain`,
Equation `\eqref{equ.deltaH_upperbound}`, `chapters/Sec4_Constellation.tex`, lines 129–134 and
`chapters/Appendices.tex`, lines 142–159): for channel matrices $\mathbf{H}^{(1)}, \mathbf{H}^{(2)}$
satisfying ${\mathbf{H}^{(2)}}^H \mathbf{H}^{(2)} = (\alpha \mathbf{H}^{(1)} +
\Delta\mathbf{H})^H (\alpha \mathbf{H}^{(1)} + \Delta\mathbf{H})$, optimal constellations
$\mathcal{C}^{(1)}, \mathcal{C}^{(2)} \in \mathcal{F}$ for $\alpha \mathbf{H}^{(1)}$ and
$\mathbf{H}^{(2)}$, and MED pairs $\{\mathbf{x}_1^{(2)}, \tilde{\mathbf{x}}_1^{(2)}\}$ (for
$\alpha \mathbf{H}^{(1)}$ in $\mathcal{C}^{(2)}$), $\{\mathbf{x}_2^{(1)},
\tilde{\mathbf{x}}_2^{(1)}\}$ (for $\mathbf{H}^{(2)}$ in $\mathcal{C}^{(1)}$), and
$\{\mathbf{x}_2^{(2)}, \tilde{\mathbf{x}}_2^{(2)}\}$ (for $\mathbf{H}^{(2)}$ in
$\mathcal{C}^{(2)}$),
$$
\Delta\bar{d}_{\min}^{\Delta\mathbf{H}} \le
\frac{\|\Delta\mathbf{H}\|_F \left(\|\mathbf{x}_1^{(2)} - \tilde{\mathbf{x}}_1^{(2)}\|_2 +
\|\mathbf{x}_2^{(1)} - \tilde{\mathbf{x}}_2^{(1)}\|_2\right)}
{\|\mathbf{H}^{(2)}(\mathbf{x}_2^{(2)} - \tilde{\mathbf{x}}_2^{(2)})\|_2}.
$$
Applies uniformly to both the total-power feasible set `totalPowerBall` and the per-subchannel
power feasible set `perChannelPowerSet` (`chapters/Sec4_Constellation.tex`, line 159). -/
theorem medDiff_nonuniform_linkgain_bound {U M : ℕ}
    {H₁ H₂ ΔH : Matrix (Fin U) (Fin U) ℂ} {α : ℝ}
    (hgram : H₂ᴴ * H₂ = ((α : ℂ) • H₁ + ΔH)ᴴ * ((α : ℂ) • H₁ + ΔH))
    {F : Set (Constellation U M)} {C₁ C₂ : Constellation U M}
    (hopt₁ : IsOptimalConstellation ((α : ℂ) • H₁) F C₁)
    (hopt₂ : IsOptimalConstellation H₂ F C₂)
    {x₁_2 x₁_2' x₂_1 x₂_1' x₂_2 x₂_2' : EuclideanSpace ℂ (Fin U)}
    (hp₁_2 : IsMedPair ((α : ℂ) • H₁) C₂ x₁_2 x₁_2')
    (hp₂_1 : IsMedPair H₂ C₁ x₂_1 x₂_1')
    (hp₂_2 : IsMedPair H₂ C₂ x₂_2 x₂_2')
    (hpos₂ : 0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ (x₂_2 - x₂_2').ofLp)‖) :
    normMedDiff H₂ C₁ C₂ ≤
      ‖ΔH‖ * (‖x₁_2 - x₁_2'‖ + ‖x₂_1 - x₂_1'‖) /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ (x₂_2 - x₂_2').ofLp)‖ := by
  set M_op : Matrix (Fin U) (Fin U) ℂ := (α : ℂ) • H₁ + ΔH
  have hIso : ∀ w : EuclideanSpace ℂ (Fin U),
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ w.ofLp)‖ =
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (M_op *ᵥ w.ofLp)‖ :=
    norm_mulVec_eq_of_gram_eq hgram
  rw [normMedDiff_eq_one_sub_of_optimal hopt₁.1 hopt₂]
  rcases hp₁_2 with ⟨m₁₂, n₁₂, hmn₁₂, rfl, rfl, hd₁₂⟩
  rcases hp₂_1 with ⟨m₂₁, n₂₁, hmn₂₁, rfl, rfl, hd₂₁⟩
  rcases hp₂_2 with ⟨m₂₂, n₂₂, hmn₂₂, rfl, rfl, hd₂₂⟩
  have hmed₂₂ : med H₂ C₂ =
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ (C₂ m₂₂ - C₂ n₂₂).ofLp)‖ := hd₂₂.symm
  -- Step 1: lower bound `med H₂ C₁` using `H₂ = α H₁ + ΔH` on `(C₁ m₂₁, C₁ n₂₁)`
  have hstep1 :
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp)‖ -
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (ΔH *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp)‖ ≤
      med H₂ C₁ := by
    rw [← hd₂₁, hIso (C₁ m₂₁ - C₁ n₂₁)]
    have hsplit :
        (EuclideanSpace.equiv (Fin U) ℂ).symm (M_op *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp) =
          (EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp) +
            (EuclideanSpace.equiv (Fin U) ℂ).symm (ΔH *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp) := by
      ext u
      simp [M_op, Matrix.add_mulVec]
    rw [hsplit]
    have htri := norm_add_le
      ((EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp) +
        (EuclideanSpace.equiv (Fin U) ℂ).symm (ΔH *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp))
      (-((EuclideanSpace.equiv (Fin U) ℂ).symm (ΔH *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp)))
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  -- Step 2: `med (α H₁) C₁ ≥ med (α H₁) C₂` by optimality of `C₁`
  have hstep2 :
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp)‖ ≤
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp)‖ := by
    calc
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp)‖
        = med ((α : ℂ) • H₁) C₂ := hd₁₂
      _ ≤ med ((α : ℂ) • H₁) C₁ := hopt₁.2 C₂ hopt₂.1
      _ ≤ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₁ m₂₁ - C₁ n₂₁).ofLp)‖ :=
        med_le_norm ((α : ℂ) • H₁) C₁ hmn₂₁
  -- Step 3: lower bound `‖α H₁ (C₂ m₁₂ - C₂ n₁₂)‖` using `α H₁ = (α H₁ + ΔH) - ΔH`
  have hstep3 :
      med H₂ C₂ -
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (ΔH *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp)‖ ≤
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp)‖ := by
    have hsplit :
        (EuclideanSpace.equiv (Fin U) ℂ).symm (M_op *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp) =
          (EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp) +
            (EuclideanSpace.equiv (Fin U) ℂ).symm (ΔH *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp) := by
      ext u
      simp [M_op, Matrix.add_mulVec]
    have htri := norm_add_le
      ((EuclideanSpace.equiv (Fin U) ℂ).symm (((α : ℂ) • H₁) *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp))
      ((EuclideanSpace.equiv (Fin U) ℂ).symm (ΔH *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp))
    rw [← hsplit, ← hIso (C₂ m₁₂ - C₂ n₁₂)] at htri
    have hle_med : med H₂ C₂ ≤
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ (C₂ m₁₂ - C₂ n₁₂).ofLp)‖ :=
      med_le_norm H₂ C₂ hmn₁₂
    linarith
  -- Step 4: combine and apply Frobenius norm submultiplicativity
  have hdiff_med :
      med H₂ C₂ - med H₂ C₁ ≤
        ‖ΔH‖ * (‖C₂ m₁₂ - C₂ n₁₂‖ + ‖C₁ m₂₁ - C₁ n₂₁‖) := by
    have hf₁ := norm_mulVec_le_frobenius_mul ΔH (C₂ m₁₂ - C₂ n₁₂)
    have hf₂ := norm_mulVec_le_frobenius_mul ΔH (C₁ m₂₁ - C₁ n₂₁)
    linarith
  have hmed_pos : 0 < med H₂ C₂ := by
    rw [hmed₂₂]; exact hpos₂
  rw [hmed₂₂]
  have hdiv :
      1 - med H₂ C₁ /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ (C₂ m₂₂ - C₂ n₂₂).ofLp)‖ =
      (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ (C₂ m₂₂ - C₂ n₂₂).ofLp)‖ - med H₂ C₁) /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H₂ *ᵥ (C₂ m₂₂ - C₂ n₂₂).ofLp)‖ := by
    field_simp [ne_of_gt hpos₂]
  rw [hdiv, ← hmed₂₂]
  exact div_le_div_of_nonneg_right hdiff_med (le_of_lt hmed_pos)

/-- Asymptotic convergence corollary of Theorem 1 (`chapters/Sec4_Constellation.tex`, line 135):
when the geometric constellation factor $(\|\mathbf{x}_1^{(2)} - \tilde{\mathbf{x}}_1^{(2)}\|_2 +
\|\mathbf{x}_2^{(1)} - \tilde{\mathbf{x}}_2^{(1)}\|_2) / \|\mathbf{H}^{(2)}(\mathbf{x}_2^{(2)} -
\tilde{\mathbf{x}}_2^{(2)})\|_2$ is bounded by a constant $K$ along a filter `l`,
$\Delta\bar{d}_{\min}^{\Delta\mathbf{H}} = O(\|\Delta\mathbf{H}\|_F)$. -/
theorem medDiff_nonuniform_linkgain_isBigO {ι : Type*} {U M : ℕ} {l : Filter ι}
    {H₁ H₂ ΔH : ι → Matrix (Fin U) (Fin U) ℂ} {α : ι → ℝ}
    {F : Set (Constellation U M)} {C₁ C₂ : ι → Constellation U M}
    {x₁_2 x₁_2' x₂_1 x₂_1' x₂_2 x₂_2' : ι → EuclideanSpace ℂ (Fin U)}
    {K : ℝ}
    (hbound : ∀ᶠ t in l,
      (H₂ t)ᴴ * H₂ t = ((α t : ℂ) • H₁ t + ΔH t)ᴴ * ((α t : ℂ) • H₁ t + ΔH t) ∧
      IsOptimalConstellation ((α t : ℂ) • H₁ t) F (C₁ t) ∧
      IsOptimalConstellation (H₂ t) F (C₂ t) ∧
      IsMedPair ((α t : ℂ) • H₁ t) (C₂ t) (x₁_2 t) (x₁_2' t) ∧
      IsMedPair (H₂ t) (C₁ t) (x₂_1 t) (x₂_1' t) ∧
      IsMedPair (H₂ t) (C₂ t) (x₂_2 t) (x₂_2' t) ∧
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H₂ t) *ᵥ (x₂_2 t - x₂_2' t).ofLp)‖ ∧
      (‖x₁_2 t - x₁_2' t‖ + ‖x₂_1 t - x₂_1' t‖) /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H₂ t) *ᵥ (x₂_2 t - x₂_2' t).ofLp)‖ ≤ K) :
    (fun t ↦ normMedDiff (H₂ t) (C₁ t) (C₂ t)) =O[l] (fun t ↦ ‖ΔH t‖) := by
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hbound] with t ⟨hg, ho₁, ho₂, hp₁₂, hp₂₁, hp₂₂, hpos, hK_t⟩
  rw [Real.norm_of_nonneg (normMedDiff_nonneg _ _ _), Real.norm_of_nonneg (norm_nonneg _)]
  have h1 := medDiff_nonuniform_linkgain_bound hg ho₁ ho₂ hp₁₂ hp₂₁ hp₂₂ hpos
  have h2 :
      ‖ΔH t‖ * (‖x₁_2 t - x₁_2' t‖ + ‖x₂_1 t - x₂_1' t‖) /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H₂ t) *ᵥ (x₂_2 t - x₂_2' t).ofLp)‖ =
      ‖ΔH t‖ * ((‖x₁_2 t - x₁_2' t‖ + ‖x₂_1 t - x₂_1' t‖) /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H₂ t) *ᵥ (x₂_2 t - x₂_2' t).ofLp)‖) := by
    ring
  rw [h2] at h1
  calc
    normMedDiff (H₂ t) (C₁ t) (C₂ t)
      ≤ ‖ΔH t‖ * ((‖x₁_2 t - x₁_2' t‖ + ‖x₂_1 t - x₂_1' t‖) /
          ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H₂ t) *ᵥ (x₂_2 t - x₂_2' t).ofLp)‖) := h1
    _ ≤ ‖ΔH t‖ * K := mul_le_mul_of_nonneg_left hK_t (norm_nonneg _)
    _ = K * ‖ΔH t‖ := by ring

/-! ### Theorem 2: Pre-Allocated Power Perturbation Bound (Section IV-C & Appendix B) -/

/-- Power allocation amplitude matrix $\mathbf{A} = \sqrt{\mathrm{diag}(\mathbf{p})} =
\mathrm{diag}(\sqrt{P_1}, \dots, \sqrt{P_U})$ (`chapters/Sec4_Constellation.tex`,
lines 159 and 169). -/
noncomputable def powerAmpMatrix {U : ℕ} (p : Fin U → ℝ) : Matrix (Fin U) (Fin U) ℂ :=
  Matrix.diagonal fun u ↦ ((Real.sqrt (p u) : ℝ) : ℂ)

/-- Minimum Euclidean distance $d_{\min}(\mathbf{H}, \mathbf{p}, \mathcal{S}) =
d_{\min}(\mathbf{H}\mathbf{A}, \mathcal{S})$ of normalized constellation $\mathcal{S}$ under
channel $\mathbf{H}$ and power allocation $\mathbf{p}$ (`chapters/Sec4_Constellation.tex`,
line 159). -/
noncomputable def medPower {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ) (p : Fin U → ℝ)
    (S : Constellation U M) : ℝ :=
  med (H * powerAmpMatrix p) S

/-- Normalized MED difference $\Delta\bar{d}_{\min}^{\mathbf{p}} = \left|1 -
\frac{d_{\min}(\mathbf{H}, \mathbf{p}^{(f)}, \mathcal{S}^{(f)})}{d_{\min}(\mathbf{H},
\mathbf{p}^{(o)}, \mathcal{S}^{(o)})}\right|$ (`chapters/Sec4_Constellation.tex`, line 171). -/
noncomputable def normMedDiffPower {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ)
    (p_o p_f : Fin U → ℝ) (S_o S_f : Constellation U M) : ℝ :=
  |1 - medPower H p_f S_f / medPower H p_o S_o|

lemma normMedDiffPower_nonneg {U M : ℕ} (H : Matrix (Fin U) (Fin U) ℂ)
    (p_o p_f : Fin U → ℝ) (S_o S_f : Constellation U M) :
    0 ≤ normMedDiffPower H p_o p_f S_o S_f :=
  abs_nonneg _

private lemma normSq_mul_powerAmpMatrix {U : ℕ} {H : Matrix (Fin U) (Fin U) ℂ} (hH : H.IsDiag)
    {p : Fin U → ℝ} (hp : ∀ u, 0 ≤ p u) (d : EuclideanSpace ℂ (Fin U)) :
    ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p) *ᵥ d.ofLp)‖ ^ 2 =
      ∑ u : Fin U, ‖H u u‖ ^ 2 * p u * ‖d u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmul : ((H * powerAmpMatrix p) *ᵥ d.ofLp) u =
      H u u * ((Real.sqrt (p u) : ℝ) : ℂ) * d u := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, powerAmpMatrix, Matrix.diagonal_apply,
      Finset.sum_mul]
    rw [Fintype.sum_eq_single u]
    · rw [Fintype.sum_eq_single u]
      · simp
      · intro k hku
        rw [hH hku.symm, zero_mul, zero_mul]
    · intro j hju
      rw [Fintype.sum_eq_zero]
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [hH hju.symm, zero_mul, zero_mul]
      · simp [hkj]
  have hcomp :
      ‖((EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p) *ᵥ d.ofLp)).ofLp u‖ ^ 2 =
        ‖((H * powerAmpMatrix p) *ᵥ d.ofLp) u‖ ^ 2 := rfl
  rw [hcomp, hmul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (hp u)]

private lemma normSq_diag_mulVec {U : ℕ} {H : Matrix (Fin U) (Fin U) ℂ} (hH : H.IsDiag)
    (d : EuclideanSpace ℂ (Fin U)) :
    ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 =
      ∑ u : Fin U, ‖H u u‖ ^ 2 * ‖d u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmul : (H *ᵥ d.ofLp) u = H u u * d u := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single u]
    intro k hku
    rw [hH hku.symm, zero_mul]
  have hcomp :
      ‖((EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)).ofLp u‖ ^ 2 =
        ‖(H *ᵥ d.ofLp) u‖ ^ 2 := rfl
  rw [hcomp, hmul, norm_mul, mul_pow]

private lemma single_diff_power_bound {U : ℕ} {H : Matrix (Fin U) (Fin U) ℂ} (hH : H.IsDiag)
    {p_o p_f : Fin U → ℝ} (hp_o : ∀ u, 0 ≤ p_o u) (hp_f : ∀ u, 0 ≤ p_f u)
    (d : EuclideanSpace ℂ (Fin U))
    (hpos : 0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_o) *ᵥ d.ofLp)‖) :
    |1 - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2 /
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_o) *ᵥ d.ofLp)‖ ^ 2| ≤
      ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
        (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 /
          ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_o) *ᵥ d.ofLp)‖ ^ 2) := by
  set den := ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_o) *ᵥ d.ofLp)‖ ^ 2
  have hden_pos : 0 < den := sq_pos_of_pos hpos
  have hrew :
      |1 - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2 / den| =
        |den - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2| /
          den := by
    have h1 :
        1 - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2 / den =
          (den - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2) /
            den := by
      field_simp [ne_of_gt hden_pos]
    rw [h1, abs_div, abs_of_pos hden_pos]
  rw [hrew]
  have hdiff_eq :
      den - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2 =
        ∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * (p_o u - p_f u) := by
    dsimp [den]
    rw [normSq_mul_powerAmpMatrix hH hp_o d, normSq_mul_powerAmpMatrix hH hp_f d,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have habs_le :
      |den - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2| ≤
        ∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * |p_o u - p_f u| := by
    rw [hdiff_eq]
    calc
      |∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * (p_o u - p_f u)|
        ≤ ∑ u : Fin U, |(‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * (p_o u - p_f u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * |p_o u - p_f u| := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
  have hcs_sq :
      (∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * |p_o u - p_f u|) ^ 2 ≤
        (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 *
          ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun u : Fin U ↦ ‖H u u‖ ^ 2 * ‖d u‖ ^ 2) (fun u : Fin U ↦ |p_o u - p_f u|)
    have hsum_sq_le :
        (∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) ^ 2) ≤
          (∑ u : Fin U, ‖H u u‖ ^ 2 * ‖d u‖ ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun u _ ↦ by positivity
    have hp_norm_sq :
        (∑ u : Fin U, |p_o u - p_f u| ^ 2) =
          ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu : ((EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)).ofLp u = p_o u - p_f u := rfl
      rw [hu, Real.norm_eq_abs]
    rw [mul_pow, normSq_diag_mulVec hH d, ← hp_norm_sq]
    exact le_trans hcs (mul_le_mul_of_nonneg_right hsum_sq_le (by positivity))
  have hnum_le :
      |den - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_f) *ᵥ d.ofLp)‖ ^ 2| ≤
        ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
          ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 := by
    have h1 : 0 ≤ ∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * |p_o u - p_f u| := by positivity
    have h2 : 0 ≤ ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 *
        ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ := by positivity
    have h3 : ∑ u : Fin U, (‖H u u‖ ^ 2 * ‖d u‖ ^ 2) * |p_o u - p_f u| ≤
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 *
          ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ := by nlinarith
    linarith
  have hdiv_eq :
      (‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2) / den =
      ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
        (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 / den) := by ring
  rw [← hdiv_eq]
  exact div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)

private lemma abs_one_sub_div_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |1 - a / b| ≤ |1 - a ^ 2 / b ^ 2| := by
  have hfac : 1 - a ^ 2 / b ^ 2 = (1 - a / b) * (1 + a / b) := by
    field_simp [ne_of_gt hb]
    ring
  rw [hfac, abs_mul]
  have hab : 0 ≤ a / b := div_nonneg ha (le_of_lt hb)
  have hge : 1 ≤ |1 + a / b| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc
    |1 - a / b| = |1 - a / b| * 1 := by ring
    _ ≤ |1 - a / b| * |1 + a / b| := mul_le_mul_of_nonneg_left hge (abs_nonneg _)

private lemma abs_one_sub_between {q q₁ q₂ : ℝ} (hq₁ : q₁ ≤ q) (hq₂ : q ≤ q₂) :
    |1 - q| ≤ max |1 - q₁| |1 - q₂| := by
  rw [abs_le]
  constructor
  · have h := neg_abs_le (1 - q₂)
    have hmax := le_max_right |1 - q₁| |1 - q₂|
    linarith
  · have h := le_abs_self (1 - q₁)
    have hmax := le_max_left |1 - q₁| |1 - q₂|
    linarith

private lemma single_constellation_power_bound {U M : ℕ} {H : Matrix (Fin U) (Fin U) ℂ}
    (hH : H.IsDiag) {p_o p_f : Fin U → ℝ} (hp_o : ∀ u, 0 ≤ p_o u) (hp_f : ∀ u, 0 ≤ p_f u)
    (S : Constellation U M) {s_o s_o' s_f s_f' : EuclideanSpace ℂ (Fin U)}
    (hp_o_pair : IsMedPair (H * powerAmpMatrix p_o) S s_o s_o')
    (hp_f_pair : IsMedPair (H * powerAmpMatrix p_f) S s_f s_f')
    (hpos_oo :
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H * powerAmpMatrix p_o) *ᵥ (s_o - s_o').ofLp)‖)
    (hpos_of :
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H * powerAmpMatrix p_o) *ᵥ (s_f - s_f').ofLp)‖) :
    |1 - medPower H p_f S / medPower H p_o S| ≤
      ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
        max
          (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_o - s_o').ofLp)‖ ^ 2 /
            ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
              ((H * powerAmpMatrix p_o) *ᵥ (s_o - s_o').ofLp)‖ ^ 2)
          (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_f - s_f').ofLp)‖ ^ 2 /
            ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
              ((H * powerAmpMatrix p_o) *ᵥ (s_f - s_f').ofLp)‖ ^ 2) := by
  rcases hp_o_pair with ⟨mo, no, hmno, rfl, rfl, hdo⟩
  rcases hp_f_pair with ⟨mf, nf, hmnf, rfl, rfl, hdf⟩
  have hmed_o_pos : 0 < medPower H p_o S := by
    dsimp [medPower]; rw [← hdo]; exact hpos_oo
  have hmed_f_nonneg : 0 ≤ medPower H p_f S := med_nonneg _ _
  have hsq_step :
      |1 - medPower H p_f S / medPower H p_o S| ≤
        |1 - (medPower H p_f S) ^ 2 / (medPower H p_o S) ^ 2| :=
    abs_one_sub_div_le_sq hmed_f_nonneg hmed_o_pos
  have hsub_f : (S mf - S nf).ofLp = (S mf).ofLp - (S nf).ofLp := rfl
  have hsub_o : (S mo - S no).ofLp = (S mo).ofLp - (S no).ofLp := rfl
  have hnum_eq :
      (medPower H p_f S) ^ 2 =
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
          ((H * powerAmpMatrix p_f) *ᵥ (S mf - S nf).ofLp)‖ ^ 2 := by
    dsimp [medPower]; rw [← hdf, hsub_f]
  have hden_eq :
      (medPower H p_o S) ^ 2 =
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
          ((H * powerAmpMatrix p_o) *ᵥ (S mo - S no).ofLp)‖ ^ 2 := by
    dsimp [medPower]; rw [← hdo, hsub_o]
  have hden_le :
      (medPower H p_o S) ^ 2 ≤
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
          ((H * powerAmpMatrix p_o) *ᵥ (S mf - S nf).ofLp)‖ ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hmed_o_pos) (med_le_norm (H * powerAmpMatrix p_o) S hmnf) 2
  have hnum_le :
      (medPower H p_f S) ^ 2 ≤
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
          ((H * powerAmpMatrix p_f) *ᵥ (S mo - S no).ofLp)‖ ^ 2 :=
    pow_le_pow_left₀ hmed_f_nonneg (med_le_norm (H * powerAmpMatrix p_f) S hmno) 2
  have hq₁ :
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
          ((H * powerAmpMatrix p_f) *ᵥ (S mf - S nf).ofLp)‖ ^ 2 /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
          ((H * powerAmpMatrix p_o) *ᵥ (S mf - S nf).ofLp)‖ ^ 2 ≤
      (medPower H p_f S) ^ 2 / (medPower H p_o S) ^ 2 := by
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hmed_o_pos) hden_le
  have hq₂ :
      (medPower H p_f S) ^ 2 / (medPower H p_o S) ^ 2 ≤
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
            ((H * powerAmpMatrix p_f) *ᵥ (S mo - S no).ofLp)‖ ^ 2 /
          ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
            ((H * powerAmpMatrix p_o) *ᵥ (S mo - S no).ofLp)‖ ^ 2 := by
    rw [hden_eq]
    exact div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
  have hbetw := abs_one_sub_between hq₁ hq₂
  have hb_f := single_diff_power_bound hH hp_o hp_f (S mf - S nf) hpos_of
  have hb_o := single_diff_power_bound hH hp_o hp_f (S mo - S no) hpos_oo
  have hnorm_p : 0 ≤ ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ := norm_nonneg _
  calc
    |1 - medPower H p_f S / medPower H p_o S|
      ≤ |1 - (medPower H p_f S) ^ 2 / (medPower H p_o S) ^ 2| := hsq_step
    _ ≤ max
          |1 - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
              ((H * powerAmpMatrix p_f) *ᵥ (S mf - S nf).ofLp)‖ ^ 2 /
            ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
              ((H * powerAmpMatrix p_o) *ᵥ (S mf - S nf).ofLp)‖ ^ 2|
          |1 - ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
              ((H * powerAmpMatrix p_f) *ᵥ (S mo - S no).ofLp)‖ ^ 2 /
            ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
              ((H * powerAmpMatrix p_o) *ᵥ (S mo - S no).ofLp)‖ ^ 2| := hbetw
    _ ≤ max
          (‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
            (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (S mf - S nf).ofLp)‖ ^ 2 /
              ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                ((H * powerAmpMatrix p_o) *ᵥ (S mf - S nf).ofLp)‖ ^ 2))
          (‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
            (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (S mo - S no).ofLp)‖ ^ 2 /
              ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                ((H * powerAmpMatrix p_o) *ᵥ (S mo - S no).ofLp)‖ ^ 2)) :=
        max_le_max hb_f hb_o
    _ = ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
          max
            (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (S mo - S no).ofLp)‖ ^ 2 /
              ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                ((H * powerAmpMatrix p_o) *ᵥ (S mo - S no).ofLp)‖ ^ 2)
            (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (S mf - S nf).ofLp)‖ ^ 2 /
              ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                ((H * powerAmpMatrix p_o) *ᵥ (S mf - S nf).ofLp)‖ ^ 2) := by
        rw [← mul_max_of_nonneg _ _ hnorm_p, max_comm]

/-- **Theorem 2** (`theorem.dmin_diff_power_allocation`, `chapters/Sec4_Constellation.tex`,
lines 168–173 and `chapters/Appendices.tex`, lines 161–200): for a diagonal channel matrix
$\mathbf{H}$, non-negative optimal and fixed power vectors $\mathbf{p}^{(o)}, \mathbf{p}^{(f)}$,
optimal constellations $\mathcal{S}^{(o)}, \mathcal{S}^{(f)} \in \mathcal{F}$, and the four MED
difference vectors $\mathbf{s}_d \in \mathcal{S}_d = \{\mathbf{s}_o^{(o)} -
\tilde{\mathbf{s}}_o^{(o)}, \mathbf{s}_o^{(f)} - \tilde{\mathbf{s}}_o^{(f)},
\mathbf{s}_f^{(o)} - \tilde{\mathbf{s}}_f^{(o)}, \mathbf{s}_f^{(f)} -
\tilde{\mathbf{s}}_f^{(f)}\}$,
$$
\Delta\bar{d}_{\min}^{\mathbf{p}} \le \|\mathbf{p}^{(o)} - \mathbf{p}^{(f)}\|_2 \cdot
\max_{\mathbf{s}_d \in \mathcal{S}_d} \frac{\|\mathbf{H}\mathbf{s}_d\|_2^2}
{\|\mathbf{H}\mathbf{A}^{(o)}\mathbf{s}_d\|_2^2}.
$$ -/
theorem medDiff_power_allocation_bound {U M : ℕ}
    {H : Matrix (Fin U) (Fin U) ℂ} (hH : H.IsDiag)
    {p_o p_f : Fin U → ℝ} (hp_o : ∀ u, 0 ≤ p_o u) (hp_f : ∀ u, 0 ≤ p_f u)
    {F : Set (Constellation U M)} {S_o S_f : Constellation U M}
    (hopt_o : IsOptimalConstellation (H * powerAmpMatrix p_o) F S_o)
    (hopt_f : IsOptimalConstellation (H * powerAmpMatrix p_f) F S_f)
    {s_oo s_oo' s_of s_of' s_fo s_fo' s_ff s_ff' : EuclideanSpace ℂ (Fin U)}
    (hp_oo : IsMedPair (H * powerAmpMatrix p_o) S_o s_oo s_oo')
    (hp_of : IsMedPair (H * powerAmpMatrix p_o) S_f s_of s_of')
    (hp_fo : IsMedPair (H * powerAmpMatrix p_f) S_o s_fo s_fo')
    (hp_ff : IsMedPair (H * powerAmpMatrix p_f) S_f s_ff s_ff')
    (hpos_oo :
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H * powerAmpMatrix p_o) *ᵥ (s_oo - s_oo').ofLp)‖)
    (hpos_of :
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H * powerAmpMatrix p_o) *ᵥ (s_of - s_of').ofLp)‖)
    (hpos_fo :
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H * powerAmpMatrix p_o) *ᵥ (s_fo - s_fo').ofLp)‖)
    (hpos_ff :
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H * powerAmpMatrix p_o) *ᵥ (s_ff - s_ff').ofLp)‖) :
    let ratio := fun d : EuclideanSpace ℂ (Fin U) ↦
      ‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ d.ofLp)‖ ^ 2 /
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H * powerAmpMatrix p_o) *ᵥ d.ofLp)‖ ^ 2
    normMedDiffPower H p_o p_f S_o S_f ≤
      ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
        max (max (ratio (s_oo - s_oo')) (ratio (s_fo - s_fo')))
          (max (ratio (s_of - s_of')) (ratio (s_ff - s_ff'))) := by
  dsimp only
  have hmed_oo_pos : 0 < medPower H p_o S_o := by
    rcases hp_oo with ⟨_, _, _, rfl, rfl, hdo⟩
    dsimp [medPower]; rw [← hdo]; exact hpos_oo
  have hmed_of_pos : 0 < medPower H p_o S_f := by
    rcases hp_of with ⟨_, _, _, rfl, rfl, hdo⟩
    dsimp [medPower]; rw [← hdo]; exact hpos_of
  have hq₁ :
      medPower H p_f S_o / medPower H p_o S_o ≤
        medPower H p_f S_f / medPower H p_o S_o :=
    div_le_div_of_nonneg_right (hopt_f.2 S_o hopt_o.1) (le_of_lt hmed_oo_pos)
  have hq₂ :
      medPower H p_f S_f / medPower H p_o S_o ≤
        medPower H p_f S_f / medPower H p_o S_f :=
    div_le_div_of_nonneg_left (med_nonneg _ _) hmed_of_pos (hopt_o.2 S_f hopt_f.1)
  have hbetw := abs_one_sub_between hq₁ hq₂
  have hb_Sf := single_constellation_power_bound hH hp_o hp_f S_f hp_of hp_ff hpos_of hpos_ff
  have hb_So := single_constellation_power_bound hH hp_o hp_f S_o hp_oo hp_fo hpos_oo hpos_fo
  have hnorm_p : 0 ≤ ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ := norm_nonneg _
  dsimp [normMedDiffPower]
  calc
    |1 - medPower H p_f S_f / medPower H p_o S_o|
      ≤ max |1 - medPower H p_f S_o / medPower H p_o S_o|
          |1 - medPower H p_f S_f / medPower H p_o S_f| := hbetw
    _ ≤ max
          (‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
            max
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_oo - s_oo').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_oo - s_oo').ofLp)‖ ^ 2)
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_fo - s_fo').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_fo - s_fo').ofLp)‖ ^ 2))
          (‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
            max
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_of - s_of').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_of - s_of').ofLp)‖ ^ 2)
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_ff - s_ff').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_ff - s_ff').ofLp)‖ ^ 2)) :=
        max_le_max hb_So hb_Sf
    _ = ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o - p_f)‖ *
          max
            (max
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_oo - s_oo').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_oo - s_oo').ofLp)‖ ^ 2)
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_fo - s_fo').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_fo - s_fo').ofLp)‖ ^ 2))
            (max
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_of - s_of').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_of - s_of').ofLp)‖ ^ 2)
              (‖(EuclideanSpace.equiv (Fin U) ℂ).symm (H *ᵥ (s_ff - s_ff').ofLp)‖ ^ 2 /
                ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
                  ((H * powerAmpMatrix p_o) *ᵥ (s_ff - s_ff').ofLp)‖ ^ 2)) := by
        rw [← mul_max_of_nonneg _ _ hnorm_p]

/-- Asymptotic convergence corollary of Theorem 2 (`chapters/Sec4_Constellation.tex`, line 174):
when the four ratio terms $\max_{\mathbf{s}_d \in \mathcal{S}_d} \|\mathbf{H}\mathbf{s}_d\|_2^2 /
\|\mathbf{H}\mathbf{A}^{(o)}\mathbf{s}_d\|_2^2$ are uniformly bounded by $K$ along a
filter `l`, $\Delta\bar{d}_{\min}^{\mathbf{p}} = O(\|\mathbf{p}^{(o)} - \mathbf{p}^{(f)}\|_2)$. -/
theorem medDiff_power_allocation_isBigO {ι : Type*} {U M : ℕ} {l : Filter ι}
    {H : ι → Matrix (Fin U) (Fin U) ℂ}
    {p_o p_f : ι → Fin U → ℝ}
    {F : Set (Constellation U M)} {S_o S_f : ι → Constellation U M}
    {s_oo s_oo' s_of s_of' s_fo s_fo' s_ff s_ff' : ι → EuclideanSpace ℂ (Fin U)}
    {K : ℝ}
    (hbound : ∀ᶠ t in l,
      (H t).IsDiag ∧
      (∀ u, 0 ≤ p_o t u) ∧
      (∀ u, 0 ≤ p_f t u) ∧
      IsOptimalConstellation (H t * powerAmpMatrix (p_o t)) F (S_o t) ∧
      IsOptimalConstellation (H t * powerAmpMatrix (p_f t)) F (S_f t) ∧
      IsMedPair (H t * powerAmpMatrix (p_o t)) (S_o t) (s_oo t) (s_oo' t) ∧
      IsMedPair (H t * powerAmpMatrix (p_o t)) (S_f t) (s_of t) (s_of' t) ∧
      IsMedPair (H t * powerAmpMatrix (p_f t)) (S_o t) (s_fo t) (s_fo' t) ∧
      IsMedPair (H t * powerAmpMatrix (p_f t)) (S_f t) (s_ff t) (s_ff' t) ∧
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H t * powerAmpMatrix (p_o t)) *ᵥ (s_oo t - s_oo' t).ofLp)‖ ∧
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H t * powerAmpMatrix (p_o t)) *ᵥ (s_of t - s_of' t).ofLp)‖ ∧
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H t * powerAmpMatrix (p_o t)) *ᵥ (s_fo t - s_fo' t).ofLp)‖ ∧
      0 < ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
        ((H t * powerAmpMatrix (p_o t)) *ᵥ (s_ff t - s_ff' t).ofLp)‖ ∧
      (let ratio := fun d : EuclideanSpace ℂ (Fin U) ↦
        ‖(EuclideanSpace.equiv (Fin U) ℂ).symm ((H t) *ᵥ d.ofLp)‖ ^ 2 /
          ‖(EuclideanSpace.equiv (Fin U) ℂ).symm
            ((H t * powerAmpMatrix (p_o t)) *ᵥ d.ofLp)‖ ^ 2
      max (max (ratio (s_oo t - s_oo' t)) (ratio (s_fo t - s_fo' t)))
        (max (ratio (s_of t - s_of' t)) (ratio (s_ff t - s_ff' t))) ≤ K)) :
    (fun t ↦ normMedDiffPower (H t) (p_o t) (p_f t) (S_o t) (S_f t)) =O[l]
      (fun t ↦ ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o t - p_f t)‖) := by
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hbound] with t
    ⟨hH, hpo, hpf, hoo, hof, hpoo, hpof, hpfo, hpff, h1, h2, h3, h4, hK_t⟩
  rw [Real.norm_of_nonneg (normMedDiffPower_nonneg _ _ _ _ _), Real.norm_of_nonneg (norm_nonneg _)]
  have hb := medDiff_power_allocation_bound hH hpo hpf hoo hof hpoo hpof hpfo hpff h1 h2 h3 h4
  calc
    normMedDiffPower (H t) (p_o t) (p_f t) (S_o t) (S_f t)
      ≤ ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o t - p_f t)‖ * K :=
        le_trans hb (mul_le_mul_of_nonneg_left hK_t (norm_nonneg _))
    _ = K * ‖(EuclideanSpace.equiv (Fin U) ℝ).symm (p_o t - p_f t)‖ := by ring

/-! ### Non-Vacuity / Intended-Domain Joint Instantiation -/

/-- Non-degenerate intended-domain witness ($U = 2$ OAM–WDM sub-channels with modes $l = 1, 2$ at
$60\text{ GHz}$ and $50\text{ GHz}$, $z_R = 4\text{ m}$, $z = 1\text{ m}$, $r = 0.05\text{ m}$,
and $M = 2$ antipodal constellations in $\mathbb{C}^2$) jointly instantiating the LG–OAM channel
matrix, strictly positive link gains, and all hypotheses of Theorems 1 and 2 simultaneously. -/
theorem intendedDomain_joint_witness :
    let zR : ℝ := 4
    let lam : Fin 2 → ℝ := ![1 / 200, 3 / 500]
    let ω : Fin 2 → ℝ := ![Real.sqrt (zR * (1 / 200) / Real.pi),
      Real.sqrt (zR * (3 / 500) / Real.pi)]
    let zeta : Fin 2 → ℝ := ![1, 1]
    let phi : Fin 2 → ℝ := ![0, 0]
    let mode : Fin 2 → ℤ := ![1, 2]
    let H₁ := oamChannelMatrix zeta lam ω phi mode zR (1 / 20) 1
    ∃ (H₂ ΔH : Matrix (Fin 2) (Fin 2) ℂ) (p_o p_f : Fin 2 → ℝ)
      (F : Set (Constellation 2 2)) (C : Constellation 2 2),
      H₁.IsDiag ∧ H₂.IsDiag ∧
      (∀ u : Fin 2, 0 < oamLinkGain (lam u) (ω u) zR (mode u) (1 / 20) 1) ∧
      0 < med H₁ C ∧
      H₂ᴴ * H₂ = ((1 : ℂ) • H₁ + ΔH)ᴴ * ((1 : ℂ) • H₁ + ΔH) ∧
      IsOptimalConstellation ((1 : ℂ) • H₁) F C ∧
      IsOptimalConstellation H₂ F C ∧
      (∀ u : Fin 2, 0 ≤ p_o u) ∧
      (∀ u : Fin 2, 0 ≤ p_f u) ∧
      IsOptimalConstellation (H₁ * powerAmpMatrix p_o) F C ∧
      IsOptimalConstellation (H₁ * powerAmpMatrix p_f) F C := by
  dsimp only
  let zR : ℝ := 4
  let lam : Fin 2 → ℝ := ![1 / 200, 3 / 500]
  let ω : Fin 2 → ℝ := ![Real.sqrt (zR * (1 / 200) / Real.pi),
    Real.sqrt (zR * (3 / 500) / Real.pi)]
  let zeta : Fin 2 → ℝ := ![1, 1]
  let phi : Fin 2 → ℝ := ![0, 0]
  let mode : Fin 2 → ℤ := ![1, 2]
  let H₁ := oamChannelMatrix zeta lam ω phi mode zR (1 / 20) 1
  let v₀ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, 1]
  let C : Constellation 2 2 := ![v₀, -v₀]
  refine ⟨H₁, 0, ![1, 1], ![1, 1], {C}, C, Matrix.isDiag_diagonal _, Matrix.isDiag_diagonal _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    fin_cases u <;>
      exact oamLinkGain_pos (by norm_num [lam])
        (Real.sqrt_pos.mpr (by positivity)) (by norm_num) (mode _) (Or.inr (by norm_num))
  · have hmed : med H₁ C =
        ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C 0 - C 1).ofLp)‖ := by
      rw [med_def]
      simp only [le_refl, ↓reduceDIte]
      apply le_antisymm
      · let f : Fin 2 × Fin 2 → ℝ :=
          fun p ↦ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C p.1 - C p.2).ofLp)‖
        have hp01 : ((0 : Fin 2), (1 : Fin 2)) ∈ offDiagPairs 2 := by
          rw [offDiagPairs_def]
          simp [Fin.ext_iff]
        change (offDiagPairs 2).inf' (offDiagPairs_nonempty (le_refl 2)) f ≤ f (0, 1)
        exact Finset.inf'_le f hp01
      · refine Finset.le_inf' (offDiagPairs_nonempty (le_refl 2)) _ fun p hp ↦ ?_
        rcases p with ⟨m, n⟩
        rw [offDiagPairs_def] at hp
        have hmn : m ≠ n := (Finset.mem_filter.mp hp).2
        fin_cases m <;> fin_cases n
        · exact absurd rfl hmn
        · exact le_refl _
        · have hneg : (C 1 - C 0).ofLp = -(C 0 - C 1).ofLp := by
            ext u
            fin_cases u <;> simp [C, v₀] <;> ring
          have hvec :
              (EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C 1 - C 0).ofLp) =
                -((EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C 0 - C 1).ofLp)) := by
            ext u
            change ((H₁ *ᵥ (C 1 - C 0).ofLp) u) = -((H₁ *ᵥ (C 0 - C 1).ofLp) u)
            rw [hneg, Matrix.mulVec_neg, Pi.neg_apply]
          change ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C 0 - C 1).ofLp)‖ ≤
            ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C 1 - C 0).ofLp)‖
          rw [hvec, norm_neg]
        · exact absurd rfl hmn
    rw [hmed]
    have hne : (EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C 0 - C 1).ofLp) ≠ 0 := by
      intro hzero
      have h0 : ((EuclideanSpace.equiv (Fin 2) ℂ).symm (H₁ *ᵥ (C 0 - C 1).ofLp)) 0 = 0 :=
        congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℂ) hzero) 0
      change (H₁ *ᵥ (C 0 - C 1).ofLp) 0 = 0 at h0
      have hmul0 : ((H₁ *ᵥ (C 0 - C 1).ofLp) 0) = H₁ 0 0 * (2 : ℂ) := by
        have h01 : H₁ 0 1 = 0 := Matrix.isDiag_diagonal _ (by decide)
        have hv0 : (C 0 - C 1).ofLp 0 = (2 : ℂ) := by
          change (1 : ℂ) - -(1 : ℂ) = 2
          ring
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, zero_mul, add_zero, hv0]
      rw [hmul0] at h0
      have hH0_ne : H₁ 0 0 ≠ 0 := by
        have hgain0 : 0 < oamLinkGain (lam 0) (ω 0) zR (mode 0) (1 / 20) 1 :=
          oamLinkGain_pos (by norm_num [lam])
            (Real.sqrt_pos.mpr (by positivity)) (by norm_num) (mode 0) (Or.inr (by norm_num))
        intro hH0
        have hsq0 : ‖H₁ 0 0‖ ^ 2 = oamLinkGain (lam 0) (ω 0) zR (mode 0) (1 / 20) 1 := by
          dsimp [H₁, zeta]
          rw [oamChannelMatrix_def, Matrix.diagonal_apply_eq,
            ← normSq_oamChannelResponse (phi := 0)]
          simp [lam, ω, mode, phi]
        rw [hH0, norm_zero, sq, zero_mul] at hsq0
        linarith
      exact mul_ne_zero hH0_ne (by norm_num) h0
    exact norm_pos_iff.mpr hne
  · change H₁ᴴ * H₁ = ((1 : ℂ) • H₁ + 0)ᴴ * ((1 : ℂ) • H₁ + 0)
    simp only [one_smul, add_zero]
  · exact ⟨Set.mem_singleton C, fun C' hC' ↦ by rw [Set.mem_singleton_iff.mp hC']⟩
  · exact ⟨Set.mem_singleton C, fun C' hC' ↦ by rw [Set.mem_singleton_iff.mp hC']⟩
  · intro u; fin_cases u <;> norm_num
  · intro u; fin_cases u <;> norm_num
  · exact ⟨Set.mem_singleton C, fun C' hC' ↦ by rw [Set.mem_singleton_iff.mp hC']⟩
  · exact ⟨Set.mem_singleton C, fun C' hC' ↦ by rw [Set.mem_singleton_iff.mp hC']⟩

end Papers.arxiv_2111_02921
