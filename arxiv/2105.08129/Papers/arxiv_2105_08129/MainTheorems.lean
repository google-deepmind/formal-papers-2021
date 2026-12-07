module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Solomyak, "Fourier decay for
   homogeneous self-affine measures", arXiv:2105.08129, https://arxiv.org/abs/2105.08129, DOI:
   https://doi.org/10.4171/jfg/119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2105_08129.FourierReduction

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Measure-Zero Exceptional Set and Main Power Fourier Decay Theorems

This module establishes Proposition 2.3 and the three main results of `arXiv:2105.08129`:

1. **Measurability and Proposition 2.3** (`\label{prop-measure}`, `SAF13.tex:493-563`):
   Borel measurability of the scale-`N` dominant-coordinate bad sets `badSetAtScaleCoord` and the
   exceptional sets `exceptionalSetHCoord` and `exceptionalSetH`, followed by the Fubini and
   Borel–Cantelli proof that $\mathcal{E}_H(\delta, \rho)$ has zero $d$-dimensional Lebesgue
   measure for sufficiently small $\delta, \rho > 0$ (`volume_exceptionalSetHCoord_eq_zero`,
   `exists_volume_exceptionalSetH_eq_zero`).
2. **Theorem 1.3** (`\label{th-decay2}`, `SAF13.tex:319-325`): uniform power Fourier decay
   $\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p}) \in \mathscr{D}_d(\alpha)$ outside a
   measure-zero exceptional set on the separated parameter box (`theorem_decay2_box`,
   `theorem_decay2`).
3. **Theorem 1.2** (`\label{th-decay1}`, `SAF13.tex:312-315, 327-332`): almost-everywhere power
   Fourier decay $\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p}) \in \mathscr{D}_d$ across the
   entire parameter domain $\min_j |\theta_j| > 1$ via countable exhaustion and hyperplane removal
   (`theorem_decay1`).
4. **Corollary 1.4** (`SAF13.tex:339-347`): absolute continuity with nonnegative
   $C^k(\mathbb{R}^d)$ Radon–Nikodym density along a sparse power sequence $n_k \to \infty$ via
   $n_k$-fold self-affine convolution and diffeomorphism null-set pullback
   (`corollary_smooth_density`).
5. **Bernoulli irreducibility, Hausdorff dimension bound, errata counterexample, and witnesses**:
   `isAffinelyIrreducible_diagInvMatrix_bernoulliDigits`, `dimH_nonRajchman_bernoulli_ge`,
   `dimH_ge_of_bernoulli_nonexceptional`, `not_isAffinelyIrreducible_pow_two_diag_two_neg_two`,
   `exists_witness_theorem_decay2_bernoulli`, `remark15a_two_half_witness`, and
   `not_isRajchman_bernoulliSelfAffineMeasure_three_four`.

## Main declarations

* `Papers.arxiv_2105_08129.measurableSet_badSetAtScaleCoord`,
  `Papers.arxiv_2105_08129.measurableSet_exceptionalSetHCoord`,
  `Papers.arxiv_2105_08129.measurableSet_exceptionalSetH`
* `Papers.arxiv_2105_08129.volume_exceptionalSetHCoord_eq_zero`,
  `Papers.arxiv_2105_08129.exists_volume_exceptionalSetH_eq_zero`
* `Papers.arxiv_2105_08129.theorem_decay2_box`,
  `Papers.arxiv_2105_08129.theorem_decay2`
* `Papers.arxiv_2105_08129.theorem_decay1`
* `Papers.arxiv_2105_08129.corollary_smooth_density`
* `Papers.arxiv_2105_08129.isAffinelyIrreducible_diagInvMatrix_bernoulliDigits`,
  `Papers.arxiv_2105_08129.dimH_nonRajchman_bernoulli_ge`,
  `Papers.arxiv_2105_08129.dimH_ge_of_bernoulli_nonexceptional`,
  `Papers.arxiv_2105_08129.not_isAffinelyIrreducible_pow_two_diag_two_neg_two`,
  `Papers.arxiv_2105_08129.exists_witness_theorem_decay2_bernoulli`,
  `Papers.arxiv_2105_08129.remark15a_two_half_witness`,
  `Papers.arxiv_2105_08129.not_isRajchman_bernoulliSelfAffineMeasure_three_four`

## Source correspondence

Read against `SAF13.tex` (`arXiv:2105.08129v2`):
* §2 lines 493–563 (Proposition 2.3):
  `measurableSet_badSetAtScaleCoord`, `measurableSet_exceptionalSetHCoord`,
  `measurableSet_exceptionalSetH`, `volume_exceptionalSetHCoord_eq_zero`,
  `exists_volume_exceptionalSetH_eq_zero`.
* §1.2 lines 319–325 (Theorem 1.3):
  `theorem_decay2_box`, `theorem_decay2`.
* §1.2 lines 312–315 and lines 327–332 (Theorem 1.2):
  `theorem_decay1`.
* §1.2 lines 339–360 (Corollary 1.4 and derivation):
  `corollary_smooth_density`, `not_isAffinelyIrreducible_pow_two_diag_two_neg_two`.
* §1.2 lines 308 and 362–364 (self-affine Bernoulli irreducibility and Remark 1.5(a) dimension
  bound and witnesses): `isAffinelyIrreducible_diagInvMatrix_bernoulliDigits`,
  `dimH_nonRajchman_bernoulli_ge`, `dimH_ge_of_bernoulli_nonexceptional`,
  `remark15a_two_half_witness`, `not_isRajchman_bernoulliSelfAffineMeasure_three_four`.

## Formalization Notes

* The derivation of Corollary 1.4 (`SAF13.tex:354`) remarks that affine irreducibility passes from
  $(A, \mathcal{D})$ to $(A^n, A^r \mathcal{D})$ for general $A$; this fails when distinct
  eigenvalues of $A$ have colliding $n$-th powers, as verified in the counterexample
  `not_isAffinelyIrreducible_pow_two_diag_two_neg_two` for $A = \mathrm{diag}(1/2, -1/2)$, $n = 2$,
  and $\mathcal{D} = \{0, (1, 1)\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_08129

open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Borel measurability of bad and exceptional sets -/

section Measurability

private lemma isClosed_paramBox (d : ℕ) (b₁ b₂ c₁ : ℝ) : IsClosed (paramBox d b₁ b₂ c₁) := by
  have h1 : IsClosed {θ : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, b₁ ≤ |θ j| ∧ |θ j| ≤ b₂} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    have hj : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ |θ j| :=
      continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
    exact (isClosed_le continuous_const hj).inter (isClosed_le hj continuous_const)
  have h2 : IsClosed {θ : EuclideanSpace ℝ (Fin d) |
      ∀ i j : Fin d, i ≠ j → c₁ ≤ |θ i - θ j|} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    have hij : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦ |θ i - θ j| :=
      continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j))
    exact isClosed_le continuous_const hij
  exact h1.inter h2

private lemma continuous_distToInt_sum {d : ℕ} (v : Fin d → ℝ) (n : ℕ) :
    Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦
      Real.distToInt (∑ k : Fin d, v k * θ k ^ n) := by
  refine Real.continuous_distToInt.comp ?_
  classical
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s _ ih =>
    simp_rw [Finset.sum_insert ‹k ∉ s›]
    exact (continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).pow n)).add ih

private lemma exists_rat_approx_dominant {d : ℕ} {b₂ r : ℝ} (hr : 0 < r) {j : Fin d}
    {η : EuclideanSpace ℝ (Fin d)} (h1 : 1 ≤ |η j|) (hdom : |η j| = ‖η.ofLp‖)
    (hb₂ : ‖η.ofLp‖ ≤ b₂) :
    ∃ q : Fin d → ℚ, 1 ≤ |(q j : ℝ)| ∧ (∀ k : Fin d, |(q k : ℝ)| ≤ |(q j : ℝ)|) ∧
      |(q j : ℝ)| ≤ b₂ ∧ ∀ k : Fin d, |(q k : ℝ) - η.ofLp k| < r := by
  have h1b₂ : 1 ≤ b₂ := h1.trans (hdom ▸ hb₂)
  have hηj_le : |η.ofLp j| ≤ b₂ := hdom ▸ hb₂
  have hqj_ex : ∃ qj : ℚ, 1 ≤ |(qj : ℝ)| ∧ |(qj : ℝ)| ≤ b₂ ∧
      |(qj : ℝ) - η.ofLp j| ≤ r / 2 := by
    rcases eq_or_lt_of_le h1b₂ with rfl | hb₂_gt
    · have habs1 : |η.ofLp j| = 1 := le_antisymm hηj_le h1
      rcases (abs_eq zero_le_one).mp habs1 with hpos | hneg
      · refine ⟨1, by norm_num, by norm_num, ?_⟩
        rw [Rat.cast_one, hpos, sub_self, abs_zero]
        linarith
      · refine ⟨-1, by norm_num, by norm_num, ?_⟩
        rw [Rat.cast_neg, Rat.cast_one, hneg, sub_self, abs_zero]
        linarith
    · rcases le_total 0 (η.ofLp j) with hpos | hneg
      · have hηj_ge1 : 1 ≤ η.ofLp j := by rwa [abs_of_nonneg hpos] at h1
        have hηj_leb2 : η.ofLp j ≤ b₂ := by rwa [abs_of_nonneg hpos] at hηj_le
        let lo : ℝ := max 1 (η.ofLp j - r / 2)
        let hi : ℝ := min b₂ (η.ofLp j + r / 2)
        have hlohi : lo < hi := by
          dsimp [lo, hi]
          refine max_lt (lt_min hb₂_gt (by linarith)) (lt_min (by linarith) (by linarith))
        obtain ⟨qj, hlo_lt, hlt_hi⟩ := exists_rat_btwn hlohi
        have hqj_ge1 : 1 ≤ (qj : ℝ) := (le_max_left _ _).trans hlo_lt.le
        have hqj_leb2 : (qj : ℝ) ≤ b₂ := hlt_hi.le.trans (min_le_left _ _)
        refine ⟨qj, ?_, ?_, ?_⟩
        · rwa [abs_of_nonneg (zero_le_one.trans hqj_ge1)]
        · rwa [abs_of_nonneg (zero_le_one.trans hqj_ge1)]
        · rw [abs_le]
          exact ⟨by linarith [le_max_right (1 : ℝ) (η.ofLp j - r / 2)],
            by linarith [min_le_right b₂ (η.ofLp j + r / 2)]⟩
      · have hηj_le_neg1 : η.ofLp j ≤ -1 := by
          have := h1; rw [abs_of_nonpos hneg] at this; linarith
        have hηj_ge_negb2 : -b₂ ≤ η.ofLp j := by
          have := hηj_le; rw [abs_of_nonpos hneg] at this; linarith
        let lo : ℝ := max (-b₂) (η.ofLp j - r / 2)
        let hi : ℝ := min (-1) (η.ofLp j + r / 2)
        have hlohi : lo < hi := by
          dsimp [lo, hi]
          refine max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
        obtain ⟨qj, hlo_lt, hlt_hi⟩ := exists_rat_btwn hlohi
        have hqj_ge_negb2 : -b₂ ≤ (qj : ℝ) := (le_max_left _ _).trans hlo_lt.le
        have hqj_le_neg1 : (qj : ℝ) ≤ -1 := hlt_hi.le.trans (min_le_left _ _)
        have hqj_nonpos : (qj : ℝ) ≤ 0 := by linarith
        refine ⟨qj, ?_, ?_, ?_⟩
        · rw [abs_of_nonpos hqj_nonpos]; linarith
        · rw [abs_of_nonpos hqj_nonpos]; linarith
        · rw [abs_le]
          exact ⟨by linarith [le_max_right (-b₂) (η.ofLp j - r / 2)],
            by linarith [min_le_right (-1 : ℝ) (η.ofLp j + r / 2)]⟩
  obtain ⟨qj, hqj_ge1, hqj_leb2, hqj_close⟩ := hqj_ex
  let M : ℝ := |(qj : ℝ)|
  have hM_ge1 : 1 ≤ M := hqj_ge1
  have hM_close : abs (M - |η.ofLp j|) ≤ r / 2 :=
    (abs_abs_sub_abs_le (qj : ℝ) (η.ofLp j)).trans hqj_close
  have hqk_ex : ∀ k : Fin d, ∃ qk : ℚ, |(qk : ℝ)| ≤ M ∧ |(qk : ℝ) - η.ofLp k| < r := by
    intro k
    have hηk_le : |η.ofLp k| ≤ |η.ofLp j| := by
      rw [hdom, ← Real.norm_eq_abs]
      exact norm_le_pi_norm η.ofLp k
    let yk : ℝ := max (-M) (min M (η.ofLp k))
    have hyk_mem : yk ∈ Set.Icc (-M) M :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hyk_close : |yk - η.ofLp k| ≤ r / 2 := by
      rw [abs_le]
      rcases le_total (η.ofLp k) (-M) with hle_neg | hgt_neg
      · have hyk_eq : yk = -M := max_eq_left (min_le_of_right_le hle_neg)
        have h1' : -|η.ofLp j| ≤ η.ofLp k := (abs_le.mp hηk_le).1
        have h2' : -(r / 2) ≤ M - |η.ofLp j| := (abs_le.mp hM_close).1
        rw [hyk_eq]
        constructor <;> linarith
      · rcases le_total M (η.ofLp k) with hge_pos | hlt_pos
        · have hyk_eq : yk = M := by
            dsimp [yk]
            rw [min_eq_left hge_pos, max_eq_right (by linarith)]
          have h1' : η.ofLp k ≤ |η.ofLp j| := (abs_le.mp hηk_le).2
          have h2' : -(r / 2) ≤ M - |η.ofLp j| := (abs_le.mp hM_close).1
          rw [hyk_eq]
          constructor <;> linarith
        · have hyk_eq : yk = η.ofLp k := by
            dsimp [yk]
            rw [min_eq_right hlt_pos, max_eq_right hgt_neg]
          rw [hyk_eq, sub_self]
          constructor <;> linarith
    let lo : ℝ := max (-M) (yk - r / 3)
    let hi : ℝ := min M (yk + r / 3)
    have hlohi : lo < hi := by
      dsimp [lo, hi]
      refine max_lt (lt_min (by linarith [hM_ge1]) (by linarith [hyk_mem.1]))
        (lt_min (by linarith [hyk_mem.2]) (by linarith))
    obtain ⟨qk, hlo_lt, hlt_hi⟩ := exists_rat_btwn hlohi
    have hqk_abs : |(qk : ℝ)| ≤ M := abs_le.mpr
      ⟨(le_max_left _ _).trans hlo_lt.le, hlt_hi.le.trans (min_le_left _ _)⟩
    have hqk_yk : |(qk : ℝ) - yk| ≤ r / 3 := abs_le.mpr
      ⟨by linarith [le_max_right (-M) (yk - r / 3)],
        by linarith [min_le_right M (yk + r / 3)]⟩
    refine ⟨qk, hqk_abs, ?_⟩
    calc |(qk : ℝ) - η.ofLp k|
        ≤ |(qk : ℝ) - yk| + |yk - η.ofLp k| := abs_sub_le _ _ _
      _ ≤ r / 3 + r / 2 := add_le_add hqk_yk hyk_close
      _ < r := by linarith
  choose q₀ hq₀_abs hq₀_close using hqk_ex
  let q : Fin d → ℚ := Function.update q₀ j qj
  have hqj_val : (q j : ℝ) = (qj : ℝ) := by simp [q]
  refine ⟨q, ?_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [hqj_val]; exact hqj_ge1
  · rw [hqj_val]
    by_cases hkj : k = j
    · subst hkj; simp [q]
    · simp only [q, Function.update_of_ne hkj]
      exact hq₀_abs k
  · rw [hqj_val]; exact hqj_leb2
  · by_cases hkj : k = j
    · subst hkj
      rw [hqj_val]
      exact lt_of_le_of_lt hqj_close (by linarith)
    · simp only [q, Function.update_of_ne hkj]
      exact hq₀_close k

private lemma mem_badSetAtScaleCoord_iff_rat {d : ℕ} {b₁ b₂ c₁ δ ρ : ℝ} {N : ℕ} {j : Fin d}
    {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j ↔
      θ ∈ paramBox d b₁ b₂ c₁ ∧
        ∃ q : Fin d → ℚ, 1 ≤ |(q j : ℝ)| ∧ (∀ k : Fin d, |(q k : ℝ)| ≤ |(q j : ℝ)|) ∧
          |(q j : ℝ)| ≤ b₂ ∧
          ((Finset.Icc 1 N).filter fun n ↦
            Real.distToInt (∑ k : Fin d, (q k : ℝ) * θ k ^ n) < ρ).card >
              (1 - δ) * (N : ℝ) := by
  rw [mem_badSetAtScaleCoord_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨η, h1, hdom, hb₂, hcard⟩
    let S_good : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
      Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ
    let U : Set (Fin d → ℝ) := {v | ∀ n ∈ S_good, Real.distToInt (∑ k : Fin d, v k * θ k ^ n) < ρ}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ n ∈ S_good,
          {v : Fin d → ℝ | Real.distToInt (∑ k : Fin d, v k * θ k ^ n) < ρ} := by
        ext v; simp [U]
      rw [heq]
      refine S_good.finite_toSet.isOpen_biInter fun n _ ↦ ?_
      have hcont : Continuous fun v : Fin d → ℝ ↦
          Real.distToInt (∑ k : Fin d, v k * θ k ^ n) :=
        Real.continuous_distToInt.comp (by fun_prop)
      exact isOpen_lt hcont continuous_const
    have hη_mem : η.ofLp ∈ U := fun n hn ↦ (Finset.mem_filter.mp hn).2
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open η.ofLp hη_mem
    obtain ⟨q, hq1, hqdom, hqb₂, hqclose⟩ := exists_rat_approx_dominant hr_pos h1 hdom hb₂
    have hdist : dist (fun k : Fin d ↦ (q k : ℝ)) η.ofLp < r := by
      rw [dist_pi_lt_iff hr_pos]
      intro k
      rw [Real.dist_eq]
      exact hqclose k
    have hq_mem : (fun k : Fin d ↦ (q k : ℝ)) ∈ U := hr_ball hdist
    have hsub : S_good ⊆ (Finset.Icc 1 N).filter fun n ↦
        Real.distToInt (∑ k : Fin d, (q k : ℝ) * θ k ^ n) < ρ := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hq_mem n hn⟩
    refine ⟨q, hq1, hqdom, hqb₂, lt_of_lt_of_le hcard (Nat.cast_le.mpr (Finset.card_le_card hsub))⟩
  · rintro ⟨q, hq1, hqdom, hqb₂, hcard⟩
    let η : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k : Fin d ↦ (q k : ℝ)
    have hη_dom : |η j| = ‖η.ofLp‖ := by
      refine le_antisymm ?_ ?_
      · rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm η.ofLp j
      · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k ↦ ?_
        rw [Real.norm_eq_abs]
        exact hqdom k
    refine ⟨η, hq1, hη_dom, hη_dom ▸ hqb₂, hcard⟩

/-- For every scale `N` and coordinate `j`, the dominant-coordinate bad set
`badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j` is Borel measurable (`SAF13.tex:530`). -/
theorem measurableSet_badSetAtScaleCoord (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (N : ℕ) (j : Fin d) :
    MeasurableSet (badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j) := by
  have heq : badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j =
      paramBox d b₁ b₂ c₁ ∩
        ⋃ (q : Fin d → ℚ)
          (_ : 1 ≤ |(q j : ℝ)| ∧ (∀ k : Fin d, |(q k : ℝ)| ≤ |(q j : ℝ)|) ∧ |(q j : ℝ)| ≤ b₂),
          {θ : EuclideanSpace ℝ (Fin d) |
            ((Finset.Icc 1 N).filter fun n ↦
              Real.distToInt (∑ k : Fin d, (q k : ℝ) * θ k ^ n) < ρ).card >
                (1 - δ) * (N : ℝ)} := by
    ext θ
    simp only [mem_inter_iff, mem_badSetAtScaleCoord_iff_rat, mem_iUnion, exists_prop,
      Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  refine (isClosed_paramBox d b₁ b₂ c₁).measurableSet.inter ?_
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  let goodPow : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter fun S ↦ (1 - δ) * (N : ℝ) < (S.card : ℝ)
  have hset_eq :
      {θ : EuclideanSpace ℝ (Fin d) |
        ((Finset.Icc 1 N).filter fun n ↦
          Real.distToInt (∑ k : Fin d, (q k : ℝ) * θ k ^ n) < ρ).card >
            (1 - δ) * (N : ℝ)} =
        ⋃ S ∈ goodPow, ⋂ n ∈ S,
          {θ : EuclideanSpace ℝ (Fin d) |
            Real.distToInt (∑ k : Fin d, (q k : ℝ) * θ k ^ n) < ρ} := by
    ext θ
    simp only [gt_iff_lt, Set.mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop, goodPow,
      Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hcard
      refine ⟨(Finset.Icc 1 N).filter fun n ↦
        Real.distToInt (∑ k : Fin d, (q k : ℝ) * θ k ^ n) < ρ, ⟨Finset.filter_subset _ _, hcard⟩,
        fun n hn ↦ (Finset.mem_filter.mp hn).2⟩
    · rintro ⟨S, ⟨hSIcc, hScard⟩, hSall⟩
      have hSsub : S ⊆ (Finset.Icc 1 N).filter fun n ↦
          Real.distToInt (∑ k : Fin d, (q k : ℝ) * θ k ^ n) < ρ :=
        fun n hn ↦ Finset.mem_filter.mpr ⟨hSIcc hn, hSall n hn⟩
      exact hScard.trans_le (Nat.cast_le.mpr (Finset.card_le_card hSsub))
  rw [hset_eq]
  refine Finset.measurableSet_biUnion goodPow fun S _ ↦ ?_
  refine Finset.measurableSet_biInter S fun n _ ↦ ?_
  exact (isOpen_lt (continuous_distToInt_sum (fun k ↦ (q k : ℝ)) n) continuous_const).measurableSet

/-- For every coordinate `j`, the dominant-coordinate exceptional set
`exceptionalSetHCoord d b₁ b₂ c₁ δ ρ j` is Borel measurable (`SAF13.tex:536`). -/
theorem measurableSet_exceptionalSetHCoord (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) (j : Fin d) :
    MeasurableSet (exceptionalSetHCoord d b₁ b₂ c₁ δ ρ j) := by
  rw [exceptionalSetHCoord_def]
  refine MeasurableSet.iInter fun N₀ ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j

/-- The exceptional set `exceptionalSetH d b₁ b₂ c₁ δ ρ` is Borel measurable. -/
theorem measurableSet_exceptionalSetH (d : ℕ) (b₁ b₂ c₁ δ ρ : ℝ) :
    MeasurableSet (exceptionalSetH d b₁ b₂ c₁ δ ρ) := by
  rw [exceptionalSetH_def]
  refine MeasurableSet.iInter fun N₀ ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun _ ↦ ?_
  rw [badSetAtScale_eq_iUnion_coord]
  exact MeasurableSet.iUnion fun j ↦ measurableSet_badSetAtScaleCoord d b₁ b₂ c₁ δ ρ N j

end Measurability

/-! ### Proposition 2.3: Lebesgue measure zero of the exceptional set -/

section MeasureZero

private lemma exists_small_delta_mul_log {b₁ C : ℝ} (hb₁ : 1 < b₁) :
    ∃ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ C * δ * Real.log (1 / δ) < Real.log b₁ / 2 := by
  have hlogb₁ : 0 < Real.log b₁ / 2 := half_pos (Real.log_pos hb₁)
  have hcont : Continuous fun x : ℝ ↦ -(C * (x * Real.log x)) :=
    (continuous_const.mul Real.continuous_mul_log).neg
  have htend : Tendsto (fun x : ℝ ↦ -(C * (x * Real.log x))) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  have hev : ∀ᶠ x : ℝ in 𝓝 0, -(C * (x * Real.log x)) < Real.log b₁ / 2 :=
    htend.eventually (gt_mem_nhds hlogb₁)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr_lt⟩ := hev
  let δ : ℝ := min (r / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_dist : dist δ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hbound := hr_lt hδ_dist
  have heq : C * δ * Real.log (1 / δ) = -(C * (δ * Real.log δ)) := by
    rw [one_div, Real.log_inv]
    ring
  refine ⟨δ, ⟨hδ_pos, hδ_lt_half⟩, ?_⟩
  rwa [heq]

private lemma volume_badSliceCoord_tsum_ne_top {d : ℕ} {b₁ b₂ c₁ δ ρ C : ℝ}
    (hb₁ : 1 < b₁) (hsmall : C * δ * Real.log (1 / δ) < Real.log b₁ / 2)
    (j : Fin d) (θ' : EuclideanSpace ℝ (Fin d)) {N₀ : ℕ}
    (hcov : ∀ {N : ℕ}, N₀ ≤ N → ∃ S : Finset ℝ,
      (S.card : ℝ) ≤ Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) ∧
      badSliceCoord d b₁ b₂ c₁ δ ρ N j θ' ⊆
        ⋃ c ∈ S, Metric.closedBall c (b₁ ^ (-(N : ℤ)))) :
    (∑' N : ℕ, volume (badSliceCoord d b₁ b₂ c₁ δ ρ N j θ')) ≠ ⊤ := by
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  let q : ℝ := Real.exp (C * δ * Real.log (1 / δ)) * b₁⁻¹
  have hq_nonneg : 0 ≤ q := mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hb₁_pos.le)
  have hq_lt_one : q < 1 := by
    have hlog_lt : C * δ * Real.log (1 / δ) < Real.log b₁ :=
      lt_trans hsmall (half_lt_self (Real.log_pos hb₁))
    have hexp_lt : Real.exp (C * δ * Real.log (1 / δ)) < b₁ := by
      calc Real.exp (C * δ * Real.log (1 / δ))
          < Real.exp (Real.log b₁) := Real.exp_lt_exp.mpr hlog_lt
        _ = b₁ := Real.exp_log hb₁_pos
    calc q = Real.exp (C * δ * Real.log (1 / δ)) * b₁⁻¹ := rfl
      _ < b₁ * b₁⁻¹ := mul_lt_mul_of_pos_right hexp_lt (inv_pos.mpr hb₁_pos)
      _ = 1 := mul_inv_cancel₀ hb₁_pos.ne'
  have htail_bound : ∀ N : ℕ, N₀ ≤ N →
      volume (badSliceCoord d b₁ b₂ c₁ δ ρ N j θ') ≤ ENNReal.ofReal (2 * q ^ N) := by
    intro N hN
    obtain ⟨S, hScard, hSsub⟩ := hcov hN
    have hr_pos : 0 < b₁ ^ (-(N : ℤ)) := zpow_pos hb₁_pos _
    have h1 : volume (badSliceCoord d b₁ b₂ c₁ δ ρ N j θ') ≤
        (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * b₁ ^ (-(N : ℤ))) := by
      calc volume (badSliceCoord d b₁ b₂ c₁ δ ρ N j θ')
          ≤ volume (⋃ c ∈ S, Metric.closedBall c (b₁ ^ (-(N : ℤ)))) := measure_mono hSsub
        _ ≤ ∑ c ∈ S, volume (Metric.closedBall c (b₁ ^ (-(N : ℤ)))) :=
            measure_biUnion_finset_le S _
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * b₁ ^ (-(N : ℤ))) := by
            simp [Real.volume_closedBall]
    have h2 : (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * b₁ ^ (-(N : ℤ))) ≤
        ENNReal.ofReal (2 * q ^ N) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hzpow : b₁ ^ (-(N : ℤ)) = (b₁⁻¹) ^ N := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      have hq_pow : q ^ N = Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) * (b₁⁻¹) ^ N := by
        dsimp [q]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      calc (S.card : ℝ) * (2 * b₁ ^ (-(N : ℤ)))
          ≤ Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) * (2 * (b₁⁻¹) ^ N) := by
            rw [hzpow]
            exact mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = 2 * (Real.exp (C * δ * Real.log (1 / δ) * (N : ℝ)) * (b₁⁻¹) ^ N) := by ring
        _ = 2 * q ^ N := by rw [hq_pow]
    exact h1.trans h2
  have hhead_bound : ∀ N : ℕ,
      volume (badSliceCoord d b₁ b₂ c₁ δ ρ N j θ') ≤ ENNReal.ofReal (b₂ - (-b₂)) := by
    intro N
    refine (measure_mono fun t ht ↦ ?_).trans (Real.volume_Icc (a := -b₂) (b := b₂)).le
    have hH := (mem_badSetAtScaleCoord_iff.mp (mem_badSliceCoord_iff.mp ht)).1
    have htj : |(WithLp.toLp 2 (Function.update θ'.ofLp j t)).ofLp j| ≤ b₂ := (hH.1 j).2
    simp only [Function.update_self, abs_le] at htj
    exact htj
  have hsum_geom : Summable fun N : ℕ ↦ 2 * q ^ N :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left 2
  let f : ℕ → ℝ≥0∞ := fun N ↦
    if N < N₀ then ENNReal.ofReal (b₂ - (-b₂)) else ENNReal.ofReal (2 * q ^ N)
  have hle_f : ∀ N : ℕ, volume (badSliceCoord d b₁ b₂ c₁ δ ρ N j θ') ≤ f N := by
    intro N
    dsimp [f]
    split_ifs with hlt
    · exact hhead_bound N
    · exact htail_bound N (Nat.le_of_not_lt hlt)
  have hf_ne_top : (∑' N : ℕ, f N) ≠ ⊤ := by
    have hsplit := (Summable.tsum_add_tsum_compl (s := Finset.range N₀)
      (f := f) CompleteLattice.summable CompleteLattice.summable).symm
    rw [hsplit, ENNReal.add_ne_top]
    refine ⟨?_, ?_⟩
    · rw [tsum_fintype]
      refine ne_of_lt (ENNReal.sum_lt_top.mpr fun x _ ↦ ?_)
      dsimp [f]
      simp [Finset.mem_range.mp x.2, ENNReal.ofReal_lt_top]
    · have hcompl_le : (∑' x : {x // x ∉ Finset.range N₀}, f x) ≤
          ∑' N : ℕ, ENNReal.ofReal (2 * q ^ N) := by
        have hsub_le : (∑' x : {x // x ∉ Finset.range N₀}, f x) ≤
            ∑' x : {x // x ∉ Finset.range N₀}, ENNReal.ofReal (2 * q ^ (x : ℕ)) := by
          refine tsum_le_tsum fun x ↦ ?_
          dsimp [f]
          have hnot : ¬ ((x : ℕ) < N₀) := by
            have hx := x.2
            rw [Finset.mem_range] at hx
            exact hx
          simp [hnot]
        exact hsub_le.trans (tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun N : ℕ ↦ ENNReal.ofReal (2 * q ^ N)))
      refine ne_of_lt (lt_of_le_of_lt hcompl_le ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity) hsum_geom]
      exact ENNReal.ofReal_lt_top
  exact ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle_f) (lt_top_iff_ne_top.mpr hf_ne_top))

/-- **Coordinate-wise Proposition 2.3 (`SAF13.tex:535-563`)**: for sufficiently small
$\delta, \rho > 0$, every dominant-coordinate exceptional set $\mathcal{E}_{H,j}(\delta, \rho)$
has zero $d$-dimensional Lebesgue measure. -/
theorem volume_exceptionalSetHCoord_eq_zero {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁) :
    ∃ ρ > 0, ∃ δ > 0, ∀ j : Fin d, volume (exceptionalSetHCoord d b₁ b₂ c₁ δ ρ j) = 0 := by
  obtain ⟨ρ, hρ, C, _, hev⟩ := exists_cover_badSliceCoord_eventually (d := d) hb₁ hb₁₂ hc₁
  obtain ⟨δ, hδ_mem, hsmall⟩ := exists_small_delta_mul_log (C := C) hb₁
  obtain ⟨N₀, hN₀⟩ := hev hδ_mem
  refine ⟨ρ, hρ, δ, hδ_mem.1, fun j ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n + 1))).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
  let E := exceptionalSetHCoord (n + 1) b₁ b₂ c₁ δ ρ j
  have hE_meas : MeasurableSet E := measurableSet_exceptionalSetHCoord (n + 1) b₁ b₂ c₁ δ ρ j
  have hpre_meas : MeasurableSet (⇑e.symm ⁻¹' E) := e.symm.measurable hE_meas
  have hvol_eq : volume E = ∫⁻ y : Fin n → ℝ, volume {t : ℝ | e.symm (t, y) ∈ E} ∂volume := by
    have h1 : volume E = (volume.prod volume) (⇑e.symm ⁻¹' E) :=
      (he_mp.symm.measure_preimage hE_meas.nullMeasurableSet).symm
    rw [h1, ← lintegral_indicator_one hpre_meas,
      MeasureTheory.lintegral_prod_symm' _ (measurable_one.indicator hpre_meas)]
    refine lintegral_congr fun y ↦ ?_
    have hslice_meas : MeasurableSet {t : ℝ | e.symm (t, y) ∈ E} :=
      (e.symm.measurable.comp (Measurable.prodMk measurable_id measurable_const)) hE_meas
    rw [← lintegral_indicator_one hslice_meas]
    refine lintegral_congr fun t ↦ rfl
  have hslice_zero : ∀ y : Fin n → ℝ, volume {t : ℝ | e.symm (t, y) ∈ E} = 0 := by
    intro y
    let θ' : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) j (0 : ℝ) y)
    have hslice_eq : {t : ℝ | e.symm (t, y) ∈ E} =
        Filter.limsup (fun N : ℕ ↦ badSliceCoord (n + 1) b₁ b₂ c₁ δ ρ N j θ') Filter.atTop := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      ext t
      have hupd : e.symm (t, y) = WithLp.toLp 2 (Function.update θ'.ofLp j t) := by
        apply PiLp.ext
        intro i
        change Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) j t y i =
          Function.update (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) j (0 : ℝ) y) j t i
        refine Fin.succAboveCases j ?_ ?_ i
        · simp
        · intro k
          rw [Fin.insertNth_apply_succAbove, Function.update_of_ne (Fin.succAbove_ne j k),
            Fin.insertNth_apply_succAbove]
      simp only [E, Set.mem_ofPred_eq, hupd, mem_exceptionalSetHCoord_iff, iInf_eq_iInter,
        iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, exists_prop, mem_badSliceCoord_iff]
      constructor
      · intro h N₀'
        obtain ⟨N, hN, hbad⟩ := h N₀'
        exact ⟨N, by omega, hbad⟩
      · intro h N₀'
        obtain ⟨N, hN, hbad⟩ := h (N₀' + 1)
        exact ⟨N, hN, hbad⟩
    rw [hslice_eq]
    exact MeasureTheory.measure_limsup_atTop_eq_zero
      (volume_badSliceCoord_tsum_ne_top hb₁ hsmall j θ' (fun hN ↦ hN₀ j θ' hN))
  rw [hvol_eq]
  simp [hslice_zero]

/-- **Proposition 2.3 (`\label{prop-measure}`, `SAF13.tex:493-495`)**: there exist $\rho > 0$ and
$\delta > 0$ such that the exceptional set $\mathcal{E}_H(\delta, \rho)$ has zero $d$-dimensional
Lebesgue measure. -/
theorem exists_volume_exceptionalSetH_eq_zero {d : ℕ} [NeZero d] {b₁ b₂ c₁ : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁) :
    ∃ ρ > 0, ∃ δ > 0, volume (exceptionalSetH d b₁ b₂ c₁ δ ρ) = 0 := by
  obtain ⟨ρ, hρ, δ, hδ, hcoord⟩ := volume_exceptionalSetHCoord_eq_zero (d := d) hb₁ hb₁₂ hc₁
  refine ⟨ρ, hρ, δ, hδ, ?_⟩
  exact measure_mono_null (exceptionalSetH_subset_iUnion_coord d b₁ b₂ c₁ δ ρ)
    (measure_iUnion_null hcoord)

end MeasureZero

/-! ### Theorems 1.3 and 1.2: almost-everywhere power Fourier decay -/

section MainDecayTheorems

private lemma volume_preimage_orderEmb_eq_zero {d : ℕ} {S : Finset (Fin d)}
    {E : Set (EuclideanSpace ℝ (Fin S.card))} (hE_meas : MeasurableSet E) (hE_zero : volume E = 0) :
    volume {θ : EuclideanSpace ℝ (Fin d) |
      WithLp.toLp 2 (θ.ofLp ∘ S.orderEmbOfFin rfl) ∈ E} = 0 := by
  let toLpS : (Fin S.card → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin S.card) :=
    MeasurableEquiv.toLp 2 (Fin S.card → ℝ)
  have htoLpS_mp : MeasurePreserving toLpS volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin S.card)).symm
  let E' : Set (Fin S.card → ℝ) := ⇑toLpS ⁻¹' E
  have hE'_meas : MeasurableSet E' := toLpS.measurable hE_meas
  have hE'_zero : volume E' = 0 := by
    rw [htoLpS_mp.measure_preimage hE_meas.nullMeasurableSet, hE_zero]
  let iso : Fin S.card ≃ {i : Fin d // i ∈ S} := (S.orderIsoOfFin rfl).toEquiv
  let ψ : (Fin S.card → ℝ) ≃ᵐ ({i : Fin d // i ∈ S} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {i : Fin d // i ∈ S} ↦ ℝ) iso
  have hψ_mp : MeasurePreserving ψ volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : {i : Fin d // i ∈ S} ↦ (volume : Measure ℝ)) iso
  let E'' : Set ({i : Fin d // i ∈ S} → ℝ) := ⇑ψ.symm ⁻¹' E'
  have hE''_zero : volume E'' = 0 := by
    rw [hψ_mp.symm.measure_preimage hE'_meas.nullMeasurableSet, hE'_zero]
  let φ : (Fin d → ℝ) ≃ᵐ ({i : Fin d // i ∈ S} → ℝ) × ({i : Fin d // i ∉ S} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun i : Fin d ↦ i ∈ S)
  have hset_eq : {x : Fin d → ℝ | x ∘ S.orderEmbOfFin rfl ∈ E'} =
      ⇑φ ⁻¹' (E'' ×ˢ Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_prod, Set.mem_univ, and_true, E'', ψ, φ]
    have hfun : x ∘ S.orderEmbOfFin rfl =
        (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin d // i ∈ S} ↦ ℝ) iso).symm
          ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun i : Fin d ↦ i ∈ S))
            x).1 := by
      ext k
      rfl
    rw [hfun]
  have hpi_zero : volume {x : Fin d → ℝ | x ∘ S.orderEmbOfFin rfl ∈ E'} = 0 := by
    rw [hset_eq,
      (MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ)
        (fun i : Fin d ↦ i ∈ S)).measure_preimage
        ((ψ.symm.measurable hE'_meas).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_eq_zero_of_left (by convert hE''_zero) _
  let toLpD : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have htoLpD_mp : MeasurePreserving toLpD.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  have hpre_eq : {θ : EuclideanSpace ℝ (Fin d) | WithLp.toLp 2 (θ.ofLp ∘ S.orderEmbOfFin rfl) ∈ E} =
      ⇑toLpD.symm ⁻¹' {x : Fin d → ℝ | x ∘ S.orderEmbOfFin rfl ∈ E'} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E', toLpS, toLpD]
    rfl
  rw [hpre_eq, htoLpD_mp.measure_preimage]
  · exact hpi_zero
  · have hmeas_pi : MeasurableSet {x : Fin d → ℝ | x ∘ S.orderEmbOfFin rfl ∈ E'} := by
      rw [hset_eq]
      exact φ.measurable ((ψ.symm.measurable hE'_meas).prod MeasurableSet.univ)
    exact hmeas_pi.nullMeasurableSet

private lemma exists_measurable_decay2_box {d : ℕ} [NeZero d] {b₁ b₂ c₁ ε : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁) (hε : 0 < ε) :
    ∃ α > 0, ∃ ℰ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet ℰ ∧ volume ℰ = 0 ∧
      ∀ θ : EuclideanSpace ℝ (Fin d), θ ∉ ℰ →
        θ ∈ paramBox d b₁ b₂ c₁ →
        ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)),
          IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a →
          ∀ (p : Fin m → ℝ), IsPosProbVec p → (∀ j, ε ≤ p j) →
            diagSelfAffineMeasure θ.ofLp a p ∈ powerFourierDecayWith d α := by
  have hd_pos : 0 < d := NeZero.pos d
  let dims : Finset ℕ := Finset.Icc 1 d
  have hex_k : ∀ k ∈ dims, ∃ ρ > 0, ∃ δ > 0,
      volume (exceptionalSetH k b₁ b₂ c₁ δ ρ) = 0 := by
    intro k hk
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have : NeZero k := ⟨by omega⟩
    exact exists_volume_exceptionalSetH_eq_zero (d := k) hb₁ hb₁₂ hc₁
  choose ρ_of hρ_pos δ_of hδ_pos hvol_of using fun (k : {k // k ∈ dims}) ↦ hex_k k.1 k.2
  let dimsSub : Finset {k // k ∈ dims} := Finset.univ
  have hdimsSub_ne : dimsSub.Nonempty :=
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩⟩, Finset.mem_univ _⟩
  let ρ : ℝ := dimsSub.inf' hdimsSub_ne ρ_of
  let δ : ℝ := dimsSub.inf' hdimsSub_ne δ_of
  have hρ : 0 < ρ := (Finset.lt_inf'_iff hdimsSub_ne).mpr fun k _ ↦ hρ_pos k
  have hδ : 0 < δ := (Finset.lt_inf'_iff hdimsSub_ne).mpr fun k _ ↦ hδ_pos k
  have hvol_k : ∀ (k : ℕ) (hk : k ∈ dims),
      volume (exceptionalSetH k b₁ b₂ c₁ δ ρ) = 0 := by
    intro k hk
    let ks : {k // k ∈ dims} := ⟨k, hk⟩
    have hρ_le : ρ ≤ ρ_of ks := Finset.inf'_le ρ_of (Finset.mem_univ ks)
    have hδ_le : δ ≤ δ_of ks := Finset.inf'_le δ_of (Finset.mem_univ ks)
    exact measure_mono_null (exceptionalSetH_mono hδ_le hρ_le) (hvol_of ks)
  let ℰ : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ (S : Finset (Fin d)) (_ : S.Nonempty),
      {θ : EuclideanSpace ℝ (Fin d) |
        WithLp.toLp 2 (θ.ofLp ∘ S.orderEmbOfFin rfl) ∈ exceptionalSetH S.card b₁ b₂ c₁ δ ρ}
  have hℰ_meas : MeasurableSet ℰ := by
    refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ ?_
    have hcont : Continuous fun θ : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (θ.ofLp ∘ S.orderEmbOfFin rfl) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (S.orderEmbOfFin rfl i))
    exact hcont.measurable (measurableSet_exceptionalSetH S.card b₁ b₂ c₁ δ ρ)
  have hℰ_zero : volume ℰ = 0 := by
    refine measure_iUnion_null fun S ↦ measure_iUnion_null fun hS ↦ ?_
    have hScard_mem : S.card ∈ dims :=
      Finset.mem_Icc.mpr ⟨hS.card_pos, S.card_le_univ.trans_eq (Fintype.card_fin d)⟩
    exact volume_preimage_orderEmb_eq_zero
      (measurableSet_exceptionalSetH S.card b₁ b₂ c₁ δ ρ)
      (hvol_k S.card hScard_mem)
  have hb₂ : 1 < b₂ := hb₁.trans_le hb₁₂
  refine ⟨bernoulliDecayExponent b₂ ε δ ρ, bernoulliDecayExponent_pos hb₂ hε hδ hρ, ℰ,
    hℰ_meas, hℰ_zero, ?_⟩
  intro θ hθℰ hθH m a hirr p hp hpε
  have hsub : ∀ S : Finset (Fin d), (hS : S.Nonempty) →
      WithLp.toLp 2 (θ.ofLp ∘ S.orderEmbOfFin rfl) ∉ exceptionalSetH S.card b₁ b₂ c₁ δ ρ := by
    intro S hS hmem
    apply hθℰ
    exact mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨hS, hmem⟩⟩
  exact diagSelfAffineMeasure_mem_powerFourierDecayWith_of_subspace_nonexceptional
    hb₁ hb₁₂ hε hδ hρ hθH hsub hirr hp hpε

/-- **Parameter-box form of Theorem 1.3 (`\label{th-decay2}`, `SAF13.tex:319-325`)**: works for all
positive dimensions `[NeZero d]` and all `1 < b₁ ≤ b₂`. -/
theorem theorem_decay2_box {d : ℕ} [NeZero d] {b₁ b₂ c₁ ε : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hc₁ : 0 < c₁) (hε : 0 < ε) :
    ∃ α > 0, ∃ ℰ : Set (EuclideanSpace ℝ (Fin d)), volume ℰ = 0 ∧
      ∀ θ : EuclideanSpace ℝ (Fin d), θ ∉ ℰ →
        θ ∈ paramBox d b₁ b₂ c₁ →
        ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)),
          IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a →
          ∀ (p : Fin m → ℝ), IsPosProbVec p → (∀ j, ε ≤ p j) →
            diagSelfAffineMeasure θ.ofLp a p ∈ powerFourierDecayWith d α := by
  obtain ⟨α, hα, ℰ, _, hℰ_zero, hmain⟩ := exists_measurable_decay2_box (d := d) hb₁ hb₁₂ hc₁ hε
  exact ⟨α, hα, ℰ, hℰ_zero, hmain⟩

/-- **Theorem 1.3 (`\label{th-decay2}`, `SAF13.tex:319-325`)**: for fixed $1 < b_1 < b_2 < \infty$
and $c_1, \varepsilon > 0$, there exist $\alpha > 0$ and a Lebesgue null set
$\mathcal{E} \subset \mathbb{R}^d$ such that $\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p})
\in \mathscr{D}_d(\alpha)$ for every $\boldsymbol{\theta} \notin \mathcal{E}$ satisfying
$b_1 \le \min_j |\theta_j| < \max_j |\theta_j| \le b_2$ and $|\theta_i - \theta_j| \ge c_1$
($i \ne j$), every affinely irreducible digit set $\mathcal{D}$, and every probability vector
$\mathbf{p}$ with $\min_j p_j \ge \varepsilon$. -/
theorem theorem_decay2 {d : ℕ} [NeZero d] {b₁ b₂ c₁ ε : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ < b₂) (hc₁ : 0 < c₁) (hε : 0 < ε) :
    ∃ α > 0, ∃ ℰ : Set (EuclideanSpace ℝ (Fin d)), volume ℰ = 0 ∧
      ∀ θ : EuclideanSpace ℝ (Fin d), θ ∉ ℰ →
        (b₁ ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |θ j|) ∧
         Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |θ j|) <
           Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |θ j|) ∧
         Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |θ j|) ≤ b₂) →
        (∀ i j : Fin d, i ≠ j → c₁ ≤ |θ i - θ j|) →
        ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)),
          IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a →
          ∀ (p : Fin m → ℝ), IsPosProbVec p → (∀ j, ε ≤ p j) →
            diagSelfAffineMeasure θ.ofLp a p ∈ powerFourierDecayWith d α := by
  obtain ⟨α, hα, ℰ, hℰ, hmain⟩ := theorem_decay2_box (d := d) hb₁ hb₁₂.le hc₁ hε
  refine ⟨α, hα, ℰ, hℰ, fun θ hθℰ hminmax hsep m a hirr p hp hpε ↦ ?_⟩
  have hθH : θ ∈ paramBox d b₁ b₂ c₁ := by
    refine ⟨fun j ↦ ⟨?_, ?_⟩, hsep⟩
    · exact hminmax.1.trans (Finset.inf'_le (fun k : Fin d ↦ |θ k|) (Finset.mem_univ j))
    · exact (Finset.le_sup' (fun k : Fin d ↦ |θ k|) (Finset.mem_univ j)).trans hminmax.2.2
  exact hmain θ hθℰ hθH a hirr p hp hpε

private lemma volume_coord_eq_const_eq_zero {d : ℕ} (i : Fin d) (c : Fin d → ℝ) :
    volume {θ : EuclideanSpace ℝ (Fin d) | θ i = c i} = 0 := by
  have hd_pos : 0 < d := Fin.pos i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n + 1))).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := {θ | θ i = c i}
  have hS_closed : IsClosed S :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i) continuous_const
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hpre_meas : MeasurableSet (⇑e.symm ⁻¹' S) := e.symm.measurable hS_meas
  have hvol_eq : volume S = ∫⁻ y : Fin n → ℝ, volume {t : ℝ | e.symm (t, y) ∈ S} ∂volume := by
    rw [(he_mp.symm.measure_preimage hS_meas.nullMeasurableSet).symm,
      ← lintegral_indicator_one hpre_meas,
      MeasureTheory.lintegral_prod_symm' _ (measurable_one.indicator hpre_meas)]
    refine lintegral_congr fun y ↦ ?_
    have hslice_meas : MeasurableSet {t : ℝ | e.symm (t, y) ∈ S} :=
      (e.symm.measurable.comp (Measurable.prodMk measurable_id measurable_const)) hS_meas
    rw [← lintegral_indicator_one hslice_meas]
    refine lintegral_congr fun t ↦ rfl
  have hslice_zero : ∀ y : Fin n → ℝ, volume {t : ℝ | e.symm (t, y) ∈ S} = 0 := by
    intro y
    have hslice_eq : {t : ℝ | e.symm (t, y) ∈ S} = {c i} := by
      ext t
      simp [S, e]
    rw [hslice_eq, Real.volume_singleton]
  rw [hvol_eq]
  simp [hslice_zero]

private lemma volume_coord_eq_coord_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    volume {θ : EuclideanSpace ℝ (Fin d) | θ i = θ j} = 0 := by
  have hd_pos : 0 < d := Fin.pos i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n + 1))).trans
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := {θ | θ i = θ j}
  have hS_closed : IsClosed S :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) i)
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hpre_meas : MeasurableSet (⇑e.symm ⁻¹' S) := e.symm.measurable hS_meas
  have hvol_eq : volume S = ∫⁻ y : Fin n → ℝ, volume {t : ℝ | e.symm (t, y) ∈ S} ∂volume := by
    rw [(he_mp.symm.measure_preimage hS_meas.nullMeasurableSet).symm,
      ← lintegral_indicator_one hpre_meas,
      MeasureTheory.lintegral_prod_symm' _ (measurable_one.indicator hpre_meas)]
    refine lintegral_congr fun y ↦ ?_
    have hslice_meas : MeasurableSet {t : ℝ | e.symm (t, y) ∈ S} :=
      (e.symm.measurable.comp (Measurable.prodMk measurable_id measurable_const)) hS_meas
    rw [← lintegral_indicator_one hslice_meas]
    refine lintegral_congr fun t ↦ rfl
  have hslice_zero : ∀ y : Fin n → ℝ, volume {t : ℝ | e.symm (t, y) ∈ S} = 0 := by
    intro y
    have hslice_eq : {t : ℝ | e.symm (t, y) ∈ S} =
        {Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i (0 : ℝ) y j} := by
      ext t
      have hith : (e.symm (t, y)) i = t := by simp [e]
      have hjth : (e.symm (t, y)) j =
          Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i (0 : ℝ) y j := by
        change Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i t y j =
          Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) i (0 : ℝ) y j
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      simp only [S, Set.mem_ofPred_eq, hith, hjth, mem_singleton_iff]
    rw [hslice_eq, Real.volume_singleton]
  rw [hvol_eq]
  simp [hslice_zero]

/-- **Theorem 1.2 (`\label{th-decay1}`, `SAF13.tex:312-315, 327-332`)**: there exists a Lebesgue
null set $E \subset \mathbb{R}^d$ such that for all $\boldsymbol{\theta} \notin E$ with
$\min_j |\theta_j| > 1$, every affinely irreducible digit set $\mathcal{D}$, and every positive
probability vector $\mathbf{p} > 0$, the homogeneous self-affine measure
$\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p})$ belongs to $\mathscr{D}_d$. -/
theorem theorem_decay1 {d : ℕ} [NeZero d] :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), volume E = 0 ∧
      ∀ θ : EuclideanSpace ℝ (Fin d), θ ∉ E →
        (∀ j : Fin d, 1 < |θ j|) →
        ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)),
          IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a →
          ∀ (p : Fin m → ℝ), IsPosProbVec p →
            diagSelfAffineMeasure θ.ofLp a p ∈ powerFourierDecay d := by
  have hbox_M : ∀ M : ℕ, 2 ≤ M →
      ∃ α > 0, ∃ ℰ : Set (EuclideanSpace ℝ (Fin d)), volume ℰ = 0 ∧
        ∀ θ : EuclideanSpace ℝ (Fin d), θ ∉ ℰ →
          θ ∈ paramBox d (1 + (M : ℝ)⁻¹) (M : ℝ) (M : ℝ)⁻¹ →
          ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)),
            IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a →
            ∀ (p : Fin m → ℝ), IsPosProbVec p → (∀ j, (M : ℝ)⁻¹ ≤ p j) →
              diagSelfAffineMeasure θ.ofLp a p ∈ powerFourierDecayWith d α := by
    intro M hM
    have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have hb₁ : 1 < 1 + (M : ℝ)⁻¹ := by linarith [inv_pos.mpr hM_pos]
    have hb₁₂ : 1 + (M : ℝ)⁻¹ ≤ (M : ℝ) := by
      have hinv_le : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    exact theorem_decay2_box (d := d) hb₁ hb₁₂ (inv_pos.mpr hM_pos) (inv_pos.mpr hM_pos)
  choose α_of hα_of ℰ_of hℰ_of hmain_of using fun (k : ℕ) ↦ hbox_M (k + 2) (by omega)
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    (⋃ k : ℕ, ℰ_of k) ∪
      ⋃ (i : Fin d) (j : Fin d) (_ : i ≠ j), {θ : EuclideanSpace ℝ (Fin d) | θ i = θ j}
  have hE_zero : volume E = 0 := by
    refine measure_union_null (measure_iUnion_null hℰ_of) ?_
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_
    exact volume_coord_eq_coord_eq_zero hij
  refine ⟨E, hE_zero, fun θ hθE hθ_gt m a hirr p hp ↦ ?_⟩
  have hm_pos : 0 < m := hp.neZero.pos
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  have hθ_not_ℰ : ∀ k : ℕ, θ ∉ ℰ_of k := fun k hk ↦
    hθE (Or.inl (mem_iUnion.mpr ⟨k, hk⟩))
  have hθ_ne : ∀ i j : Fin d, i ≠ j → θ i ≠ θ j := fun i j hij heq ↦
    hθE (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, heq⟩⟩⟩))
  let δ_min : ℝ :=
    min (Finset.univ.inf' Finset.univ_nonempty fun j : Fin d ↦ |θ j| - 1)
      (Finset.univ.inf' Finset.univ_nonempty fun r : Fin m ↦ p r)
  have hδ_min_pos : 0 < δ_min := by
    refine lt_min ?_ ?_
    · rw [Finset.lt_inf'_iff]
      intro j _
      linarith [hθ_gt j]
    · rw [Finset.lt_inf'_iff]
      intro r _
      exact hp.pos r
  let offDiag : Finset (Fin d × Fin d) :=
    (Finset.univ ×ˢ Finset.univ).filter fun ij : Fin d × Fin d ↦ ij.1 ≠ ij.2
  let c_min : ℝ :=
    if hne : offDiag.Nonempty then
      min δ_min (offDiag.inf' hne fun ij ↦ |θ ij.1 - θ ij.2|)
    else δ_min
  have hc_min_pos : 0 < c_min := by
    dsimp [c_min]
    split_ifs with hne
    · refine lt_min hδ_min_pos ?_
      rw [Finset.lt_inf'_iff]
      intro ij hij
      have hne_ij : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
      exact abs_pos.mpr (sub_ne_zero.mpr (hθ_ne ij.1 ij.2 hne_ij))
    · exact hδ_min_pos
  let B_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦ |θ j|
  let M : ℕ := max 2 (max (Nat.ceil B_max) (Nat.ceil c_min⁻¹))
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  let k : ℕ := M - 2
  have hk_eq : k + 2 = M := Nat.sub_add_cancel hM_ge2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    linarith
  have hinv_le_cmin : (M : ℝ)⁻¹ ≤ c_min := by
    have hceil : c_min⁻¹ ≤ (M : ℝ) :=
      (Nat.le_ceil c_min⁻¹).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    exact (inv_le_comm₀ hM_pos hc_min_pos).mpr hceil
  have hB_le_M : B_max ≤ (M : ℝ) :=
    (Nat.le_ceil B_max).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hθH : θ ∈ paramBox d (1 + (M : ℝ)⁻¹) (M : ℝ) (M : ℝ)⁻¹ := by
    refine ⟨fun j ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · have hc_le_δ : c_min ≤ δ_min := by
        dsimp [c_min]
        split_ifs with hne
        · exact min_le_left _ _
        · exact le_rfl
      have hδ_le_j : δ_min ≤ |θ j| - 1 :=
        (min_le_left _ _).trans (Finset.inf'_le (fun r : Fin d ↦ |θ r| - 1) (Finset.mem_univ j))
      linarith
    · exact (Finset.le_sup' (fun r : Fin d ↦ |θ r|) (Finset.mem_univ j)).trans hB_le_M
    · have hij_mem : (i, j) ∈ offDiag :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hne : offDiag.Nonempty := ⟨(i, j), hij_mem⟩
      have hc_le_ij : c_min ≤ |θ i - θ j| := by
        simp only [c_min, hne, ↓reduceDIte]
        exact (min_le_right _ _).trans
          (Finset.inf'_le (fun ij : Fin d × Fin d ↦ |θ ij.1 - θ ij.2|) hij_mem)
      exact hinv_le_cmin.trans hc_le_ij
  have hp_ge : ∀ r : Fin m, (M : ℝ)⁻¹ ≤ p r := by
    intro r
    have hc_le_δ : c_min ≤ δ_min := by
      dsimp [c_min]
      split_ifs with hne
      · exact min_le_left _ _
      · exact le_rfl
    have hδ_le_r : δ_min ≤ p r :=
      (min_le_right _ _).trans (Finset.inf'_le (fun s : Fin m ↦ p s) (Finset.mem_univ r))
    exact hinv_le_cmin.trans (hc_le_δ.trans hδ_le_r)
  have hdecay := hmain_of k θ (hθ_not_ℰ k) (hk_eq ▸ hθH) a hirr p hp (hk_eq ▸ hp_ge)
  exact mem_powerFourierDecay_iff.mpr ⟨α_of k, hα_of k, hdecay⟩

end MainDecayTheorems

/-! ### Corollary 1.4: smooth Radon–Nikodym densities along power sequences -/

section SmoothDensityCorollary

private lemma volume_preimage_pow_eq_zero {d N : ℕ} (hN : 1 ≤ N)
    {ℰ₀ : Set (EuclideanSpace ℝ (Fin d))} (hℰ₀_meas : MeasurableSet ℰ₀)
    (hℰ₀ : volume ℰ₀ = 0) :
    volume {θ : EuclideanSpace ℝ (Fin d) | WithLp.toLp 2 (fun j ↦ θ j ^ N) ∈ ℰ₀} = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let toLpD : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have htoLpD_mp : MeasurePreserving toLpD volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm
  let E₀ : Set (Fin d → ℝ) := ⇑toLpD ⁻¹' ℰ₀
  have hE₀_meas : MeasurableSet E₀ := toLpD.measurable hℰ₀_meas
  have hE₀_zero : volume E₀ = 0 := by
    rw [htoLpD_mp.measure_preimage hℰ₀_meas.nullMeasurableSet, hℰ₀]
  let Z : Set (Fin d → ℝ) := ⋃ j : Fin d, {x : Fin d → ℝ | x j = 0}
  have hZ_zero : volume Z = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    have hsub : {x : Fin d → ℝ | x j = 0} ⊆
        ⇑toLpD ⁻¹' {θ : EuclideanSpace ℝ (Fin d) | θ j = 0} := fun _ hx ↦ hx
    have hplane_meas : MeasurableSet {θ : EuclideanSpace ℝ (Fin d) | θ j = 0} :=
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) continuous_const).measurableSet
    exact measure_mono_null hsub
      ((htoLpD_mp.measure_preimage hplane_meas.nullMeasurableSet).trans
        (volume_coord_eq_const_eq_zero j 0))
  let U : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ j : Fin d, y j ≠ 0}
  let O_of : (Fin d → Bool) → Set (Fin d → ℝ) := fun σ ↦
    {x : Fin d → ℝ | ∀ j : Fin d, if σ j then 0 < x j else x j < 0}
  let Q_of : (Fin d → Bool) → (Fin d → ℝ) → (Fin d → ℝ) := fun σ y j ↦
    if σ j then (y j) ^ ((1 : ℝ) / (N : ℝ)) else -((|y j|) ^ ((1 : ℝ) / (N : ℝ)))
  have hQ_diff : ∀ σ : Fin d → Bool, DifferentiableOn ℝ (Q_of σ) U := by
    intro σ
    rw [differentiableOn_pi]
    intro j y hy
    have hyj : y j ≠ 0 := hy j
    have hid : DifferentiableAt ℝ (fun z : Fin d → ℝ ↦ z j) y :=
      differentiableAt_pi.mp differentiableAt_id j
    dsimp [Q_of]
    split_ifs with hσj
    · exact ((Real.hasDerivAt_rpow_const (Or.inl hyj)).differentiableAt.comp y
        hid).differentiableWithinAt
    · have habs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) (y j) := by
        rcases lt_or_gt_of_ne hyj with hneg | hpos
        · exact (differentiableAt_id.neg).congr_of_eventuallyEq
            ((eventually_lt_nhds hneg).mono fun t ht ↦ abs_of_neg ht)
        · exact differentiableAt_id.congr_of_eventuallyEq
            ((eventually_gt_nhds hpos).mono fun t ht ↦ abs_of_pos ht)
      have habs_ne : |y j| ≠ 0 := abs_ne_zero.mpr hyj
      have hrpow_diff : DifferentiableAt ℝ (fun t : ℝ ↦ |t| ^ ((1 : ℝ) / (N : ℝ))) (y j) :=
        (Real.hasDerivAt_rpow_const (Or.inl habs_ne)).differentiableAt.comp (y j) habs_diff
      exact (hrpow_diff.neg.comp y hid).differentiableWithinAt
  have hQ_inv : ∀ (σ : Fin d → Bool) (x : Fin d → ℝ), x ∈ O_of σ →
      (fun j : Fin d ↦ x j ^ N) ∈ U ∧ Q_of σ (fun j : Fin d ↦ x j ^ N) = x := by
    intro σ x hx
    refine ⟨fun j ↦ pow_ne_zero N ?_, ?_⟩
    · have hxj := hx j
      split_ifs at hxj with hσj
      · exact hxj.ne'
      · exact hxj.ne
    · ext j
      have hxj := hx j
      dsimp [Q_of]
      split_ifs at hxj ⊢ with hσj
      · rw [← Real.rpow_natCast, one_div, Real.rpow_rpow_inv hxj.le hN_pos.ne']
      · have hneg_pos : 0 < -x j := neg_pos.mpr hxj
        have habs_pow : |x j ^ N| = (-x j) ^ N := by
          rw [abs_pow, abs_of_neg hxj]
        rw [habs_pow, ← Real.rpow_natCast, one_div, Real.rpow_rpow_inv hneg_pos.le hN_pos.ne',
          neg_neg]
  have hcover : {x : Fin d → ℝ | (fun j : Fin d ↦ x j ^ N) ∈ E₀} ⊆
      Z ∪ ⋃ σ : Fin d → Bool, Q_of σ '' (E₀ ∩ U) := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inl hxZ
    · refine Or.inr (mem_iUnion.mpr ⟨fun j : Fin d ↦ decide (0 < x j), ?_⟩)
      have hxO : x ∈ O_of (fun j : Fin d ↦ decide (0 < x j)) := by
        intro j
        have hxj_ne : x j ≠ 0 := fun h0 ↦ hxZ (mem_iUnion.mpr ⟨j, h0⟩)
        by_cases hpos : 0 < x j
        · simp [hpos]
        · push Not at hpos
          simp [not_lt.mpr hpos, lt_of_le_of_ne hpos hxj_ne]
      obtain ⟨hyU, hQy⟩ := hQ_inv _ x hxO
      exact ⟨fun j : Fin d ↦ x j ^ N, ⟨hx, hyU⟩, hQy⟩
  have hpi_zero : volume {x : Fin d → ℝ | (fun j : Fin d ↦ x j ^ N) ∈ E₀} = 0 := by
    refine measure_mono_null hcover (measure_union_null hZ_zero (measure_iUnion_null fun σ ↦ ?_))
    have hE₀U : volume (E₀ ∩ U) = 0 := measure_mono_null Set.inter_subset_left hE₀_zero
    exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (μ := volume) ((hQ_diff σ).mono Set.inter_subset_right) hE₀U
  have hpre_eq : {θ : EuclideanSpace ℝ (Fin d) | WithLp.toLp 2 (fun j ↦ θ j ^ N) ∈ ℰ₀} =
      ⇑toLpD.symm ⁻¹' {x : Fin d → ℝ | (fun j : Fin d ↦ x j ^ N) ∈ E₀} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E₀, toLpD]
    rfl
  rw [hpre_eq, htoLpD_mp.symm.measure_preimage]
  · exact hpi_zero
  · have hmeas_pi : MeasurableSet {x : Fin d → ℝ | (fun j : Fin d ↦ x j ^ N) ∈ E₀} := by
      have hpow_meas : Measurable fun x : Fin d → ℝ ↦ (fun j : Fin d ↦ x j ^ N) :=
        Measurable.of_eval fun j ↦ (measurable_pi_apply j).pow_const N
      exact hpow_meas hE₀_meas
    exact hmeas_pi.nullMeasurableSet

/-- **Corollary 1.4 (`SAF13.tex:339-347`)**: for fixed $1 < b_1 < b_2 < \infty$ and
$c_1, \varepsilon > 0$, there exist a strictly increasing sequence $n_k \to \infty$ and a sequence
of Lebesgue null sets $\widetilde{\mathcal{E}}_k \subset \mathbb{R}^d$ such that for every
$k \ge 0$ and every $\boldsymbol{\theta} \notin \widetilde{\mathcal{E}}_k$ whose $n_k$-th powers
satisfy the separated box bounds, every affinely irreducible digit set $\mathcal{D}$, and every
probability vector $\mathbf{p}$ with $\min_j p_j \ge \varepsilon$, the homogeneous self-affine
measure $\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p})$ is absolutely continuous with respect
to Lebesgue measure and admits a nonnegative $C^k(\mathbb{R}^d)$ Radon–Nikodym density. -/
theorem corollary_smooth_density {d : ℕ} [NeZero d] {b₁ b₂ c₁ ε : ℝ}
    (hb₁ : 1 < b₁) (hb₁₂ : b₁ < b₂) (hc₁ : 0 < c₁) (hε : 0 < ε) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ ℰ : ℕ → Set (EuclideanSpace ℝ (Fin d)), (∀ k, volume (ℰ k) = 0) ∧
        ∀ (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)), θ ∉ ℰ k →
          (b₁ ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |θ j ^ n k|) ∧
           Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |θ j ^ n k|) <
             Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |θ j ^ n k|) ∧
           Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |θ j ^ n k|) ≤ b₂) →
          (∀ i j : Fin d, i ≠ j → c₁ ≤ |θ i ^ n k - θ j ^ n k|) →
          ∀ {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)),
            IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a →
            ∀ (p : Fin m → ℝ), IsPosProbVec p → (∀ j, ε ≤ p j) →
              diagSelfAffineMeasure θ.ofLp a p ≪ volume ∧
                ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
                  ContDiff ℝ k ρ ∧ (∀ x, 0 ≤ ρ x) ∧
                  diagSelfAffineMeasure θ.ofLp a p =
                    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
                  (fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[volume]
                    (diagSelfAffineMeasure θ.ofLp a p).rnDeriv volume := by
  obtain ⟨α, hα, ℰ₀, hℰ₀_meas, hℰ₀_zero, hdecay2_box⟩ :=
    exists_measurable_decay2_box (d := d) hb₁ hb₁₂.le hc₁ hε
  let n : ℕ → ℕ := Nat.rec
    (max 2 (Nat.floor ((d : ℝ) / α) + 1))
    (fun k prev ↦ max (prev + 1) (Nat.floor (((d : ℝ) + ((k + 1 : ℕ) : ℝ)) / α) + 1))
  have hn_mono : StrictMono n :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (n k)) (le_max_left _ _)
  have hn_ge2 : ∀ k : ℕ, 2 ≤ n k := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih => exact ih.trans ((Nat.le_succ (n k)).trans (le_max_left _ _))
  have hn_gt : ∀ k : ℕ, (d : ℝ) + (k : ℝ) < (Nat.cast (n k) : ℝ) * α := by
    intro k
    have hfl : ((d : ℝ) + (k : ℝ)) / α < (Nat.cast (n k) : ℝ) := by
      have hlt_floor : ((d : ℝ) + (k : ℝ)) / α <
          (Nat.cast (Nat.floor (((d : ℝ) + (k : ℝ)) / α) + 1) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      have hle_nat : Nat.floor (((d : ℝ) + (k : ℝ)) / α) + 1 ≤ n k := by
        cases k with
        | zero =>
          simp only [CharP.cast_eq_zero, add_zero]
          exact le_max_right _ _
        | succ k =>
          exact le_max_right _ _
      exact lt_of_lt_of_le hlt_floor (Nat.cast_le.mpr hle_nat)
    exact (div_lt_iff₀ hα).mp hfl
  let ℰ : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {θ : EuclideanSpace ℝ (Fin d) | WithLp.toLp 2 (fun j ↦ θ j ^ n k) ∈ ℰ₀}
  refine ⟨n, hn_mono, ℰ, ?_, ?_⟩
  · intro k
    have hN1 : 1 ≤ n k := Nat.le_trans (by decide : 1 ≤ 2) (hn_ge2 k)
    exact volume_preimage_pow_eq_zero hN1 hℰ₀_meas hℰ₀_zero
  intro k θ hθℰ hminmax hsep m a hirr p hp hpε
  let N : ℕ := n k
  have hN_ge2 : 2 ≤ N := hn_ge2 k
  have hN_ge1 : 1 ≤ N := Nat.le_trans (by decide : 1 ≤ 2) hN_ge2
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 2) hN_ge2
  let θN : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ θ j ^ N)
  have hθN_not_ℰ₀ : θN ∉ ℰ₀ := hθℰ
  have hθN_box : θN ∈ paramBox d b₁ b₂ c₁ := by
    refine ⟨fun j ↦ ⟨?_, ?_⟩, hsep⟩
    · exact hminmax.1.trans (Finset.inf'_le (fun r : Fin d ↦ |θ r ^ N|) (Finset.mem_univ j))
    · exact (Finset.le_sup' (fun r : Fin d ↦ |θ r ^ N|) (Finset.mem_univ j)).trans hminmax.2.2
  have hθ_gt : ∀ j : Fin d, 1 < |θ.ofLp j| := by
    intro j
    have h1_lt_pow : 1 < |θ.ofLp j| ^ N := by
      have hinf_le : Finset.univ.inf' Finset.univ_nonempty (fun r : Fin d ↦ |θ r ^ N|) ≤
          |θ j ^ N| :=
        Finset.inf'_le (fun r : Fin d ↦ |θ r ^ N|) (Finset.mem_univ j)
      rw [abs_pow] at hinf_le
      exact hb₁.trans_le (hminmax.1.trans hinf_le)
    by_contra hle1
    push Not at hle1
    have hpow_le : |θ.ofLp j| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) hle1
    linarith
  have hdist_pow : Pairwise fun i j : Fin d ↦ θ.ofLp i ^ N ≠ θ.ofLp j ^ N := by
    intro i j hij heq
    have hsep_ij := hsep i j hij
    rw [heq, sub_self, abs_zero] at hsep_ij
    linarith
  have hm_pos : 0 < m := hp.neZero.pos
  let A : Matrix (Fin d) (Fin d) ℝ := diagInvMatrix θ.ofLp
  have hA : IsLinearContraction A := isLinearContraction_diagInvMatrix hθ_gt
  have hAN_eq : diagInvMatrix θN.ofLp = A ^ N := by
    rw [diagInvMatrix_def]
    have hpow_diag : A ^ N = Matrix.diagonal fun j : Fin d ↦ ((θ.ofLp j)⁻¹) ^ N := by
      dsimp [A]
      rw [diagInvMatrix_def, Matrix.diagonal_pow]
      rfl
    rw [hpow_diag]
    congr 1
    ext j
    simp [θN, inv_pow]
  let L : List (Measure (EuclideanSpace ℝ (Fin d))) :=
    List.ofFn fun r : Fin N ↦
      selfAffineMeasure (A ^ N) (fun j ↦ ((toEuclideanCLM A) ^ r.1) (a j)) p
  have hL_ne : L ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp [L] at hlen
    omega
  have hL_mem : ∀ μ ∈ L, μ ∈ powerFourierDecayWith d α := by
    intro μ hμ
    rcases List.mem_ofFn.mp hμ with ⟨r, rfl⟩
    let a_r : Fin m → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ ((toEuclideanCLM A) ^ r.1) (a j)
    have hirr_r : IsAffinelyIrreducible (diagInvMatrix θN.ofLp) a_r := by
      rw [hAN_eq]
      exact IsAffinelyIrreducible.pow_diagInvMatrix hθ_gt hm_pos hN_ge1 hdist_pow hirr r.1
    have hdecay_r := hdecay2_box θN hθN_not_ℰ₀ hθN_box a_r hirr_r p hp hpε
    change selfAffineMeasure (diagInvMatrix θN.ofLp) a_r p ∈ powerFourierDecayWith d α at hdecay_r
    rwa [hAN_eq] at hdecay_r
  have hfold_eq : diagSelfAffineMeasure θ.ofLp a p = L.foldr (· ∗ ·) (Measure.dirac 0) :=
    selfAffineMeasure_eq_foldr_conv hA a p hp.isProbVec hN_ge1
  have hdecay_N :
      diagSelfAffineMeasure θ.ofLp a p ∈ powerFourierDecayWith d ((Nat.cast N : ℝ) * α) := by
    rw [hfold_eq]
    have hlen : (L.length : ℝ) = (Nat.cast N : ℝ) := by simp [L]
    rw [← hlen]
    exact mem_powerFourierDecayWith_nonempty_foldr_conv hL_ne hL_mem
  exact exists_contDiff_density_of_mem_powerFourierDecayWith (hn_gt k) hdecay_N

end SmoothDensityCorollary

/-! ### Bernoulli irreducibility, errata counterexample, and non-vacuity witnesses -/

section ErrataAndWitnesses

open Matrix

/-- A diagonal self-affine Bernoulli convolution with contraction entries `θ i` satisfying
`1 < |θ i|` and pairwise distinct eigenvalues `θ i ≠ θ j` (`i ≠ j`) is affinely irreducible
(`SAF13.tex:308`). -/
theorem isAffinelyIrreducible_diagInvMatrix_bernoulliDigits {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) (hdist : Pairwise fun i j ↦ θ i ≠ θ j) :
    IsAffinelyIrreducible (diagInvMatrix θ) (bernoulliDigits d) := by
  have hA : IsLinearContraction (diagInvMatrix θ) := isLinearContraction_diagInvMatrix hθ
  rw [isAffinelyIrreducible_iff_isCyclicFamily hA ⟨0, rfl⟩]
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ {x | ∃ (n : ℕ) (j : Fin 2),
      x = ((toEuclideanCLM (diagInvMatrix θ)) ^ n) (bernoulliDigits d j)}
  by_contra hV_ne
  have hV_orth_ne : Vᗮ ≠ ⊥ := fun hbot ↦ hV_ne <| by
    change V = ⊤; rw [← V.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne
  let Mv : Matrix (Fin d) (Fin d) ℝ := Matrix.vandermonde fun i : Fin d ↦ (θ i)⁻¹
  have hMv_mul : Mvᵀ *ᵥ w₀.ofLp = 0 := by
    ext q
    simp only [Pi.zero_apply]
    have hq_mem : ((toEuclideanCLM (diagInvMatrix θ)) ^ (q : ℕ)) (bernoulliDigits d 1) ∈ V :=
      Submodule.subset_span ⟨(q : ℕ), 1, rfl⟩
    have hinner :
        ⟪w₀, ((toEuclideanCLM (diagInvMatrix θ)) ^ (q : ℕ)) (bernoulliDigits d 1)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hq_mem hw₀_mem
    have hpow_diag :
        (diagInvMatrix θ) ^ (q : ℕ) = Matrix.diagonal fun i ↦ ((θ i)⁻¹) ^ (q : ℕ) := by
      rw [diagInvMatrix_def, Matrix.diagonal_pow]
      rfl
    have hinner' : ∑ i : Fin d, ((θ i)⁻¹) ^ (q : ℕ) * w₀.ofLp i = 0 := by
      simpa [← toEuclideanCLM_pow, toEuclideanCLM_apply, hpow_diag,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec_diagonal] using hinner
    dsimp [Mv, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    convert hinner' using 2 with i
  have hMv_det : Mvᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    exact sub_ne_zero.mpr (inv_inj.ne.mpr (hdist (ne_of_lt (Finset.mem_Ioi.mp hk))).symm)
  have hvec_zero : w₀.ofLp = 0 := by
    have hunit : IsUnit Mvᵀ.det := isUnit_iff_ne_zero.mpr hMv_det
    calc w₀.ofLp = (Mvᵀ⁻¹ * Mvᵀ) *ᵥ w₀.ofLp := by
          rw [Matrix.nonsing_inv_mul Mvᵀ hunit, one_mulVec]
      _ = Mvᵀ⁻¹ *ᵥ (Mvᵀ *ᵥ w₀.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMv_mul, Matrix.mulVec_zero]
  exact hw₀_ne (PiLp.ext fun i ↦ congrFun hvec_zero i)

/-- **Counterexample for `SAF13.tex:354`**: for $d = 2$, $\boldsymbol{\theta} = (2, -2)$,
$A = \mathrm{diag}(1/2, -1/2)$, and $\mathcal{D} = \{0, (1, 1)\}$, the system $(A, \mathcal{D})$
has $|\theta_j| > 1$, distinct eigenvalues, and is affinely irreducible, whereas
$A^2 = \frac{1}{4} I_2$ preserves the diagonal line $\mathbb{R}(1, 1)$ so $(A^2, \mathcal{D})$
is not affinely irreducible. -/
theorem not_isAffinelyIrreducible_pow_two_diag_two_neg_two :
    let θ : Fin 2 → ℝ := ![2, -2]
    (∀ j : Fin 2, 1 < |θ j|) ∧ θ 0 ≠ θ 1 ∧
      IsAffinelyIrreducible (diagInvMatrix θ) (bernoulliDigits 2) ∧
      ¬ IsAffinelyIrreducible ((diagInvMatrix θ) ^ 2) (bernoulliDigits 2) := by
  intro θ
  have hθ : ∀ j : Fin 2, 1 < |θ j| := fun j ↦ by fin_cases j <;> norm_num [θ]
  have hne : θ 0 ≠ θ 1 := by norm_num [θ]
  have hdist : Pairwise fun i j : Fin 2 ↦ θ i ≠ θ j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [θ]
    · norm_num [θ]
    · exact absurd rfl hij
  refine ⟨hθ, hne, isAffinelyIrreducible_diagInvMatrix_bernoulliDigits hθ hdist, ?_⟩
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {u}
  have hA2 : (diagInvMatrix θ) ^ 2 = ((4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagInvMatrix_def, pow_two, Matrix.mul_apply, Fin.sum_univ_two, θ] <;> norm_num
  have hA2_contr : IsLinearContraction ((diagInvMatrix θ) ^ 2) :=
    (isLinearContraction_diagInvMatrix hθ).pow (by norm_num)
  have hsub : homSelfAffineAttractor ((diagInvMatrix θ) ^ 2) (bernoulliDigits 2) ⊆
      (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨ω, rfl⟩
    change homSelfAffineCoding ((diagInvMatrix θ) ^ 2) (bernoulliDigits 2) ω ∈ (L : Set _)
    refine (Submodule.isClosed_of_finiteDimensional L).mem_of_tendsto
      (summable_homSelfAffineCoding hA2_contr (bernoulliDigits 2) ω).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ L.sum_mem fun n _ ↦ ?_)
    have hpow_n : ((diagInvMatrix θ) ^ 2) ^ n =
        ((4⁻¹ : ℝ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [hA2, smul_pow, one_pow]
    have hterm_eq :
        ((toEuclideanCLM ((diagInvMatrix θ) ^ 2)) ^ n) (bernoulliDigits 2 (ω n)) =
          ((4⁻¹ : ℝ) ^ n) • bernoulliDigits 2 (ω n) := by
      rw [← toEuclideanCLM_pow, toEuclideanCLM_apply, hpow_n, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      rfl
    rw [hterm_eq]
    rcases eq_or_ne (ω n) 0 with h0 | h1
    · rw [h0, bernoulliDigits_zero, smul_zero]
      exact L.zero_mem
    · have hω1 : ω n = 1 := Fin.ext (by
        have hlt := (ω n).isLt
        have hne0 : (ω n : ℕ) ≠ 0 := fun h ↦ h1 (Fin.ext h)
        omega)
      rw [hω1, bernoulliDigits_one]
      change ((4⁻¹ : ℝ) ^ n) • u ∈ L
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_singleton u))
  intro hirr
  have htop : L.toAffineSubspace = ⊤ := hirr L.toAffineSubspace hsub
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv_mem : v ∈ L := by
    have hv_aff : v ∈ (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [htop]
      exact AffineSubspace.mem_top ℝ _ v
    exact hv_aff
  rcases Submodule.mem_span_singleton.mp hv_mem with ⟨c, hc⟩
  have hc0 : c = 1 := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
    simpa [u, v] using h0
  have hc1 : c = -1 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
    simpa [u, v] using h1
  linarith

/-- Joint non-vacuity of `theorem_decay2` on a genuine 2-dimensional separated parameter box
`[2, 4]`, separation `1/2`, minimum probability `1/4`, Bernoulli digits `bernoulliDigits 2`,
and symmetric weights `![1/2, 1/2]` outside any Lebesgue null exceptional set `ℰ`. -/
theorem exists_witness_theorem_decay2_bernoulli
    {ℰ : Set (EuclideanSpace ℝ (Fin 2))} (hℰ : volume ℰ = 0) :
    ∃ θ : EuclideanSpace ℝ (Fin 2), θ ∉ ℰ ∧
      ((2 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |θ j|) ∧
       Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |θ j|) <
         Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |θ j|) ∧
       Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |θ j|) ≤ 4) ∧
      (∀ i j : Fin 2, i ≠ j → (1 / 2 : ℝ) ≤ |θ i - θ j|) ∧
      IsAffinelyIrreducible (diagInvMatrix θ.ofLp) (bernoulliDigits 2) ∧
      IsPosProbVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      (∀ j : Fin 2, (1 / 4 : ℝ) ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) j) := by
  let toLp2 : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have htoLp2_mp : MeasurePreserving toLp2.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)
  let rectPi : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Ioo (2 : ℝ) (5 / 2) else Set.Ioo (7 / 2) 4
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ⇑toLp2.symm ⁻¹' rectPi
  have hrect_meas : MeasurableSet rectPi :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Ioo
  have hvol_rect : volume rectPi = ENNReal.ofReal (1 / 4) := by
    change Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) rectPi = ENNReal.ofReal (1 / 4)
    rw [MeasureTheory.Measure.pi_pi]
    simp only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Ioo]
    norm_num [← ENNReal.ofReal_mul]
  have hvol_B : volume B = ENNReal.ofReal (1 / 4) := by
    rw [htoLp2_mp.measure_preimage hrect_meas.nullMeasurableSet, hvol_rect]
  have hnot_sub : ¬ (B ⊆ ℰ) := by
    intro hsub
    have hle : volume B ≤ volume ℰ := measure_mono hsub
    rw [hvol_B, hℰ] at hle
    norm_num at hle
  obtain ⟨θ, hθB, hθℰ⟩ := Set.not_subset.mp hnot_sub
  have hθB' : θ.ofLp ∈ rectPi := hθB
  have hx0 : θ 0 ∈ Set.Ioo (2 : ℝ) (5 / 2) := by simpa [rectPi] using hθB' 0 trivial
  have hx1 : θ 1 ∈ Set.Ioo (7 / 2 : ℝ) 4 := by simpa [rectPi] using hθB' 1 trivial
  have h0_pos : 0 < θ 0 := by linarith [hx0.1]
  have h1_pos : 0 < θ 1 := by linarith [hx1.1]
  have hθ_gt : ∀ j : Fin 2, 1 < |θ.ofLp j| := fun j ↦ by
    fin_cases j
    · change 1 < |θ 0|; rw [abs_of_pos h0_pos]; linarith [hx0.1]
    · change 1 < |θ 1|; rw [abs_of_pos h1_pos]; linarith [hx1.1]
  have hdist : Pairwise fun i j : Fin 2 ↦ θ.ofLp i ≠ θ.ofLp j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change θ 0 ≠ θ 1; linarith [hx0.2, hx1.1]
    · change θ 1 ≠ θ 0; linarith [hx0.2, hx1.1]
    · exact absurd rfl hij
  refine ⟨θ, hθℰ, ?_, ?_, isAffinelyIrreducible_diagInvMatrix_bernoulliDigits hθ_gt hdist,
    ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
    fun j ↦ by fin_cases j <;> norm_num⟩
  · refine ⟨(Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_, ?_,
        Finset.sup'_le _ _ fun j _ ↦ ?_⟩
    · fin_cases j
      · change 2 ≤ |θ 0|; rw [abs_of_pos h0_pos]; exact hx0.1.le
      · change 2 ≤ |θ 1|; rw [abs_of_pos h1_pos]; linarith [hx1.1]
    · calc Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ |θ j|)
          ≤ |θ 0| := Finset.inf'_le (fun j : Fin 2 ↦ |θ j|) (Finset.mem_univ 0)
        _ = θ 0 := abs_of_pos h0_pos
        _ < θ 1 := by linarith [hx0.2, hx1.1]
        _ = |θ 1| := (abs_of_pos h1_pos).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ |θ j|) :=
            Finset.le_sup' (fun j : Fin 2 ↦ |θ j|) (Finset.mem_univ 1)
    · fin_cases j
      · change |θ 0| ≤ 4; rw [abs_of_pos h0_pos]; linarith [hx0.2]
      · change |θ 1| ≤ 4; rw [abs_of_pos h1_pos]; exact hx1.2.le
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (1 / 2 : ℝ) ≤ |θ 0 - θ 1|
      rw [abs_sub_comm, abs_of_pos (by linarith [hx0.2, hx1.1])]; linarith [hx0.2, hx1.1]
    · change (1 / 2 : ℝ) ≤ |θ 1 - θ 0|
      rw [abs_of_pos (by linarith [hx0.2, hx1.1])]; linarith [hx0.2, hx1.1]
    · exact absurd rfl hij

/-- Joint standing-hypothesis witness for the Remark 1.5(a) counterexample (`SAF13.tex:363`):
at $d = 1$, $\theta = (2)$, and $\mathbf{p} = (1/2, 1/2)$, all standing assumptions hold and
$\theta_0 = 2$ is Pisot, yet $\mu((2), (1/2, 1/2))$ is Rajchman. -/
theorem remark15a_two_half_witness :
    let θ : Fin 1 → ℝ := ![2]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ j : Fin 1, 1 < |θ j|) ∧ Pairwise (fun i j ↦ θ i ≠ θ j) ∧
      IsAffinelyIrreducible (diagInvMatrix θ) (bernoulliDigits 1) ∧
      IsPosProbVec p ∧ TauCeti.IsPisot (θ 0) ∧
      IsRajchman (bernoulliSelfAffineMeasure θ p) := by
  intro θ p
  have hθ : ∀ j : Fin 1, 1 < |θ j| := fun j ↦ by fin_cases j; norm_num [θ]
  have hdist : Pairwise fun i j : Fin 1 ↦ θ i ≠ θ j := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact (hij rfl).elim
  refine ⟨hθ, hdist, isAffinelyIrreducible_diagInvMatrix_bernoulliDigits hθ hdist,
    ⟨fun j ↦ by fin_cases j <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩,
    TauCeti.isPisot_ofNat 2, isRajchman_bernoulliSelfAffineMeasure_two_half⟩

/-- Non-degenerate 2-dimensional Pisot non-Rajchman witness for Remark 1.5(a): for
$\boldsymbol{\theta} = (3, 4)$ and $\mathbf{p} = (1/2, 1/2)$, the IFS is affinely irreducible
with distinct eigenvalues and $\theta_0 = 3$ Pisot, and $\mu((3, 4), (1/2, 1/2))$ is not
Rajchman. -/
theorem not_isRajchman_bernoulliSelfAffineMeasure_three_four :
    let θ : Fin 2 → ℝ := ![3, 4]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (∀ j : Fin 2, 1 < |θ j|) ∧ θ 0 ≠ θ 1 ∧
      IsAffinelyIrreducible (diagInvMatrix θ) (bernoulliDigits 2) ∧
      IsPosProbVec p ∧ ¬ IsRajchman (bernoulliSelfAffineMeasure θ p) := by
  intro θ p
  have hθ : ∀ j : Fin 2, 1 < |θ j| := fun j ↦ by fin_cases j <;> norm_num [θ]
  have hne : θ 0 ≠ θ 1 := by norm_num [θ]
  have hdist : Pairwise fun i j : Fin 2 ↦ θ i ≠ θ j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [θ]
  have hp : IsPosProbVec p :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
  exact ⟨hθ, hne, isAffinelyIrreducible_diagInvMatrix_bernoulliDigits hθ hdist, hp,
    not_isRajchman_bernoulliSelfAffineMeasure_of_isPisot hθ hp (k := 0)
      (TauCeti.isPisot_ofNat 3) (Or.inl (by norm_num [θ]))⟩

/-- **Remark 1.5(a) Hausdorff dimension bound (`SAF13.tex:363-364`)**: for any $d \ge 1$ and any
positive probability vector $\mathbf{p} > 0$, the set of self-affine Bernoulli parameters
$\boldsymbol{\theta} \in \mathbb{R}^d$ (with $|\theta_j| > 1$, pairwise distinct coordinates, and
affinely irreducible IFS) for which $\mu(\boldsymbol{\theta}, \mathbf{p})$ fails to be Rajchman
has Hausdorff dimension at least $d - 1$. -/
theorem dimH_nonRajchman_bernoulli_ge {d : ℕ} [NeZero d] {p : Fin 2 → ℝ} (hp : IsPosProbVec p) :
    ((d - 1 : ℕ) : ℝ≥0∞) ≤
      dimH {θ : EuclideanSpace ℝ (Fin d) |
        (∀ j : Fin d, 1 < |θ j|) ∧ Pairwise (fun i j ↦ θ i ≠ θ j) ∧
          IsAffinelyIrreducible (diagInvMatrix θ.ofLp) (bernoulliDigits d) ∧
          ¬ IsRajchman (bernoulliSelfAffineMeasure θ.ofLp p)} := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [Nat.succ_sub_one]
  let φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) 0 (3 : ℝ) y)
  have hanti : AntilipschitzWith 1 φ := AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa [φ] using PiLp.norm_apply_le (φ y₁ - φ y₂) (Fin.succ i)
  let c : Fin n → ℝ := fun i ↦ (i : ℝ) + 5
  have himg : φ '' Metric.ball c (1 / 3) ⊆
      {θ : EuclideanSpace ℝ (Fin (n + 1)) |
        (∀ j : Fin (n + 1), 1 < |θ j|) ∧ Pairwise (fun i j ↦ θ i ≠ θ j) ∧
          IsAffinelyIrreducible (diagInvMatrix θ.ofLp) (bernoulliDigits (n + 1)) ∧
          ¬ IsRajchman (bernoulliSelfAffineMeasure θ.ofLp p)} := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_bnd : ∀ i : Fin n, (i : ℝ) + 14 / 3 < y i ∧ y i < (i : ℝ) + 16 / 3 := fun i ↦ by
      have hi := abs_lt.mp <| lt_of_le_of_lt (norm_le_pi_norm (y - c) i)
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hy)
      simp only [Pi.sub_apply, c] at hi
      exact ⟨by linarith, by linarith⟩
    have hθ_gt : ∀ j : Fin (n + 1), 1 < |(φ y).ofLp j| :=
      Fin.cases (by norm_num [φ]) fun i ↦ by
        have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hi := (hy_bnd i).1
        change 1 < |y i|; rw [abs_of_pos (by linarith)]; linarith
    have hstrict : StrictMono (φ y).ofLp := fun i j hij ↦ by
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' =>
          have h0 : (0 : ℝ) ≤ (j' : ℝ) := Nat.cast_nonneg j'
          change (3 : ℝ) < y j'; linarith [(hy_bnd j').1]
      | succ i' => cases j using Fin.cases with
        | zero => exact absurd hij (Fin.succ_pos i').not_gt
        | succ j' =>
          have hlt : ((i' : ℝ) + 1) ≤ (j' : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Fin.succ_lt_succ_iff.mp hij)
          change y i' < y j'; linarith [(hy_bnd i').2, (hy_bnd j').1]
    have hdist : Pairwise fun i j : Fin (n + 1) ↦ (φ y).ofLp i ≠ (φ y).ofLp j :=
      fun _ _ hij ↦ hstrict.injective.ne hij
    refine ⟨hθ_gt, hdist, isAffinelyIrreducible_diagInvMatrix_bernoulliDigits hθ_gt hdist,
      not_isRajchman_bernoulliSelfAffineMeasure_of_isPisot hθ_gt hp (k := 0)
        (TauCeti.isPisot_ofNat 3) (Or.inl (by norm_num [φ]))⟩
  calc (n : ℝ≥0∞) = dimH (Metric.ball c (1 / 3)) :=
        (Real.dimH_ball_pi_fin c (by norm_num)).symm
    _ ≤ dimH (φ '' Metric.ball c (1 / 3)) := hanti.le_dimH_image _
    _ ≤ _ := dimH_mono himg

/-- Any exceptional set `E` in `EuclideanSpace ℝ (Fin d)` outside which the self-affine Bernoulli
measures `μ(θ, p)` enjoy power Fourier decay (`∈ powerFourierDecay d`) has Hausdorff dimension
at least `d - 1` (`SAF13.tex:364`). -/
theorem dimH_ge_of_bernoulli_nonexceptional {d : ℕ} [NeZero d]
    {E : Set (EuclideanSpace ℝ (Fin d))} {p : Fin 2 → ℝ} (hp : IsPosProbVec p)
    (hE : ∀ θ : EuclideanSpace ℝ (Fin d), θ ∉ E → (∀ j : Fin d, 1 < |θ j|) →
      IsAffinelyIrreducible (diagInvMatrix θ.ofLp) (bernoulliDigits d) →
      bernoulliSelfAffineMeasure θ.ofLp p ∈ powerFourierDecay d) :
    ((d - 1 : ℕ) : ℝ≥0∞) ≤ dimH E :=
  (dimH_nonRajchman_bernoulli_ge (d := d) hp).trans <| dimH_mono fun θ ⟨hθ, _, hirr, hnot⟩ ↦ by
    by_contra hmem
    exact hnot (IsRajchman.of_mem_powerFourierDecay (hE θ hmem hθ hirr))

end ErrataAndWitnesses

end Papers.arxiv_2105_08129
