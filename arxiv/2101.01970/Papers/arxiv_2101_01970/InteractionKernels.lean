module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Binary Interaction Kernels, Range Bounds, and Global Lipschitz Regularity

This module develops the concrete binary interaction kernels, sharp range and global Lipschitz
estimates, and multi-cluster and center-of-mass equilibrium properties for moment-driven
predictive control of collective dynamics on `EuclideanSpace ℝ (Fin d)` under standard Lean
axioms:

1. **Generalized Cucker–Smale interaction kernel**: the parametric consensus and
   attraction–repulsion kernel `Papers.«arxiv-2101.01970».cuckerSmaleKernel`
   $$P(v, w) = \alpha + \frac{K}{(\varsigma + \|v - w\|^2)^\gamma},$$
   its symmetry, diagonal value, joint continuity and Borel measurability, sharp range bounds in
   `Set.Icc`, concrete attractive ($[0, 1]$) and attractive–repulsive ($[-1, 9]$) regimes with
   sign-changing witnesses on nontrivial Euclidean space, global Lipschitz continuity of the
   scalar kernel, and global Lipschitz continuity of the pairwise interaction vector field
   $(v, w) \mapsto P(v, w) (w - v)$ on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` for
   all $\alpha, K \in \mathbb{R}$, $\varsigma > 0$, and $\gamma \ge 0$.
2. **Hegselmann–Krause bounded-confidence kernel**: the indicator kernel
   `Papers.«arxiv-2101.01970».hegselmannKrauseKernel`
   $$P(v, w) = C \, \mathbf{1}_{\{\|w - v\| < \eta\}}(w),$$
   its symmetry, piecewise evaluation, range bounds in `Set.Icc 0 C`, joint Borel measurability,
   and existence of non-consensus two-cluster stationary configurations on
   `EuclideanSpace ℝ (Fin d)` when $d \neq 0$ and $\eta > 0$ (paired with active witnesses).
3. **Attraction–repulsion aggregation kernel**: the power-law aggregation kernel
   `Papers.«arxiv-2101.01970».aggregationKernel` ($P(v, w) = \|w - v\|^2 - 1$), its symmetry,
   unit-distance zero locus, repulsive and attractive distance regimes, sharp
   `Set.Icc (-1) (4 R^2 - 1)` bounds on closed balls of radius $R$, exact pairwise center-of-mass
   conservation, and three-regime witnesses.

## Main declarations

* `Papers.«arxiv-2101.01970».nontrivial_euclideanSpace`.
* `Papers.«arxiv-2101.01970».cuckerSmaleKernel`, `cuckerSmaleKernel_symm`,
  `cuckerSmaleKernel_self`, `continuous_uncurry_cuckerSmaleKernel`,
  `measurable_uncurry_cuckerSmaleKernel`, `cuckerSmaleKernel_mem_Icc_of_nonneg`,
  `cuckerSmaleKernel_mem_Icc_of_nonpos`, `cuckerSmaleKernel_attractive_mem_Icc`,
  `cuckerSmaleKernel_attrRep_mem_Icc`, `exists_cuckerSmaleKernel_attrRep_neg_and_pos`,
  `lipschitzWith_uncurry_cuckerSmaleKernel`, `exists_lipschitzWith_cuckerSmaleKernel`,
  `lipschitzWith_cuckerSmalePairTerm`, `exists_lipschitzWith_cuckerSmalePairTerm`.
* `Papers.«arxiv-2101.01970».hegselmannKrauseKernel`, `hegselmannKrauseKernel_symm`,
  `hegselmannKrauseKernel_eq_of_lt`, `hegselmannKrauseKernel_eq_zero_of_le`,
  `hegselmannKrauseKernel_mem_Icc`, `measurable_uncurry_hegselmannKrauseKernel`,
  `exists_hegselmannKrauseKernel_twoCluster_equilibrium`,
  `exists_hegselmannKrauseKernel_smul_ne_zero`.
* `Papers.«arxiv-2101.01970».aggregationKernel`, `aggregationKernel_symm`,
  `aggregationKernel_eq_zero_iff`, `aggregationKernel_neg_iff`, `aggregationKernel_pos_iff`,
  `aggregationKernel_mem_Icc_of_mem_closedBall`, `sum_sum_aggregationKernel_smul_sub_eq_zero`,
  `exists_aggregationKernel_regimes`.

## Source correspondence

* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * `\eqref{eq:kernel_P}` & `\label{fig:FFAbound}` (lines 490–506) and Section 5.2 (line 809):
    `cuckerSmaleKernel`, `cuckerSmaleKernel_mem_Icc_of_nonneg`,
    `cuckerSmaleKernel_mem_Icc_of_nonpos`, `cuckerSmaleKernel_attractive_mem_Icc`,
    `cuckerSmaleKernel_attrRep_mem_Icc`, `exists_cuckerSmaleKernel_attrRep_neg_and_pos`,
    `exists_lipschitzWith_cuckerSmaleKernel`, `exists_lipschitzWith_cuckerSmalePairTerm`.
  * `\label{test1section}` (Section 5.1, lines 747–755): `hegselmannKrauseKernel`,
    `hegselmannKrauseKernel_mem_Icc`, `exists_hegselmannKrauseKernel_twoCluster_equilibrium`,
    `exists_hegselmannKrauseKernel_smul_ne_zero`.
  * Section 5.3 (lines 873–884): `aggregationKernel`, `aggregationKernel_eq_zero_iff`,
    `aggregationKernel_neg_iff`, `aggregationKernel_pos_iff`,
    `aggregationKernel_mem_Icc_of_mem_closedBall`, `sum_sum_aggregationKernel_smul_sub_eq_zero`,
    `exists_aggregationKernel_regimes`.

## Formalization notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2101_01970

section Helpers

private lemma sum_sum_symm_smul_sub_eq_zero {d N : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ v w, P v w = P w v) (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ∑ j : Fin N, P (v i) (v j) • (v j - v i) = 0 := by
  set S : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, ∑ j : Fin N, P (v i) (v j) • (v j - v i)
  have hneg : S = -S := by
    calc
      S = ∑ j : Fin N, ∑ i : Fin N, P (v i) (v j) • (v j - v i) := by rw [Finset.sum_comm]
      _ = ∑ i : Fin N, ∑ j : Fin N, -(P (v i) (v j) • (v j - v i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hP (v j) (v i), ← smul_neg, neg_sub]
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  have htwo : (2 : ℝ) • S = 0 := by
    rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel S
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma norm_basisZero {d : ℕ} [NeZero d] :
    ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 (0 : Fin d)

private lemma basisZero_ne_zero {d : ℕ} [NeZero d] :
    EuclideanSpace.single (0 : Fin d) (1 : ℝ) ≠ 0 := by
  intro h
  have hnorm := norm_basisZero (d := d)
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every positive-dimensional `EuclideanSpace ℝ (Fin d)` is nontrivial. -/
theorem nontrivial_euclideanSpace {d : ℕ} [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single (0 : Fin d) (1 : ℝ), 0, basisZero_ne_zero⟩⟩

end Helpers

/-! ### Section 1: Generalized Cucker–Smale interaction kernel -/

section CuckerSmale

/-- Generalized Cucker–Smale interaction kernel
$P_{\alpha, K, \varsigma, \gamma}(v, w) = \alpha + K / (\varsigma + \|v - w\|^2)^\gamma$
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cuckerSmaleKernel {d : ℕ} (α K ς γ : ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α + K / (ς + ‖v - w‖ ^ 2) ^ γ

theorem cuckerSmaleKernel_def {d : ℕ} (α K ς γ : ℝ) :
    cuckerSmaleKernel (d := d) α K ς γ = fun v w ↦ α + K / (ς + ‖v - w‖ ^ 2) ^ γ := by rfl

@[simp, grind =]
theorem cuckerSmaleKernel_apply {d : ℕ} (α K ς γ : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel α K ς γ v w = α + K / (ς + ‖v - w‖ ^ 2) ^ γ := by rfl

/-- The generalized Cucker–Smale kernel is symmetric in $(v, w)$. -/
theorem cuckerSmaleKernel_symm {d : ℕ} (α K ς γ : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel α K ς γ v w = cuckerSmaleKernel α K ς γ w v := by
  simp only [cuckerSmaleKernel_apply, norm_sub_rev v w]

/-- Diagonal evaluation
$P_{\alpha, K, \varsigma, \gamma}(v, v) = \alpha + K / \varsigma^\gamma$. -/
theorem cuckerSmaleKernel_self {d : ℕ} (α K ς γ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel α K ς γ v v = α + K / ς ^ γ := by
  simp [cuckerSmaleKernel_apply]

/-- Joint continuity of `(v, w) ↦ cuckerSmaleKernel α K ς γ v w` when `0 < ς`. -/
theorem continuous_uncurry_cuckerSmaleKernel {d : ℕ} {ς : ℝ} (α K γ : ℝ) (hς : 0 < ς) :
    Continuous (Function.uncurry (cuckerSmaleKernel (d := d) α K ς γ)) := by
  have hbase_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ς + ‖p.1 - p.2‖ ^ 2) :=
    continuous_const.add (((continuous_fst.sub continuous_snd).norm).pow 2)
  have hbase_pos : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      0 < ς + ‖p.1 - p.2‖ ^ 2 := fun _ ↦ add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hrpow_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (ς + ‖p.1 - p.2‖ ^ 2) ^ γ) :=
    hbase_cont.rpow_const fun p ↦ Or.inl (ne_of_gt (hbase_pos p))
  exact continuous_const.add
    (continuous_const.div hrpow_cont fun p ↦ ne_of_gt (Real.rpow_pos_of_pos (hbase_pos p) γ))

/-- Continuity of `w ↦ cuckerSmaleKernel α K ς γ v w` when `0 < ς`. -/
theorem continuous_cuckerSmaleKernel_right {d : ℕ} {ς : ℝ} (α K γ : ℝ) (hς : 0 < ς)
    (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (cuckerSmaleKernel α K ς γ v) := by
  have hpos : ∀ w : EuclideanSpace ℝ (Fin d), 0 < ς + ‖v - w‖ ^ 2 :=
    fun _ ↦ add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hrpow : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (ς + ‖v - w‖ ^ 2) ^ γ) :=
    (continuous_const.add (((continuous_const.sub continuous_id).norm).pow 2)).rpow_const
      fun w ↦ Or.inl (ne_of_gt (hpos w))
  exact continuous_const.add
    (continuous_const.div hrpow fun w ↦ ne_of_gt (Real.rpow_pos_of_pos (hpos w) γ))

/-- Continuity of `v ↦ cuckerSmaleKernel α K ς γ v w` when `0 < ς`. -/
theorem continuous_cuckerSmaleKernel_left {d : ℕ} {ς : ℝ} (α K γ : ℝ) (hς : 0 < ς)
    (w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v ↦ cuckerSmaleKernel α K ς γ v w) := by
  have heq : (fun v ↦ cuckerSmaleKernel α K ς γ v w) = cuckerSmaleKernel α K ς γ w := by
    ext v; exact cuckerSmaleKernel_symm α K ς γ v w
  rw [heq]
  exact continuous_cuckerSmaleKernel_right α K γ hς w

/-- Joint Borel measurability of `(v, w) ↦ cuckerSmaleKernel α K ς γ v w` when `0 < ς`. -/
theorem measurable_uncurry_cuckerSmaleKernel {d : ℕ} {ς : ℝ} (α K γ : ℝ) (hς : 0 < ς) :
    Measurable (Function.uncurry (cuckerSmaleKernel (d := d) α K ς γ)) :=
  (continuous_uncurry_cuckerSmaleKernel (d := d) α K γ hς).measurable

/-- Sharp range bound for `cuckerSmaleKernel` when `0 < ς`, `0 ≤ γ`, and `0 ≤ K`:
values lie in $[\alpha, \alpha + K / \varsigma^\gamma]$. -/
theorem cuckerSmaleKernel_mem_Icc_of_nonneg {d : ℕ} {α K ς γ : ℝ}
    (hς : 0 < ς) (hγ : 0 ≤ γ) (hK : 0 ≤ K) (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel α K ς γ v w ∈ Set.Icc α (α + K / ς ^ γ) := by
  have hbase_pos : 0 < ς + ‖v - w‖ ^ 2 := add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hς_pow_pos : 0 < ς ^ γ := Real.rpow_pos_of_pos hς γ
  have hpow_le : ς ^ γ ≤ (ς + ‖v - w‖ ^ 2) ^ γ :=
    Real.rpow_le_rpow (le_of_lt hς) (le_add_of_nonneg_right (sq_nonneg _)) hγ
  refine ⟨?_, ?_⟩
  · rw [cuckerSmaleKernel_apply, le_add_iff_nonneg_right]
    exact div_nonneg hK (le_of_lt (Real.rpow_pos_of_pos hbase_pos γ))
  · rw [cuckerSmaleKernel_apply, add_le_add_iff_left]
    exact div_le_div_of_nonneg_left hK hς_pow_pos hpow_le

/-- Sharp range bound for `cuckerSmaleKernel` when `0 < ς`, `0 ≤ γ`, and `K ≤ 0`:
values lie in $[\alpha + K / \varsigma^\gamma, \alpha]$. -/
theorem cuckerSmaleKernel_mem_Icc_of_nonpos {d : ℕ} {α K ς γ : ℝ}
    (hς : 0 < ς) (hγ : 0 ≤ γ) (hK : K ≤ 0) (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel α K ς γ v w ∈ Set.Icc (α + K / ς ^ γ) α := by
  rcases cuckerSmaleKernel_mem_Icc_of_nonneg (α := 0) (K := -K) hς hγ (neg_nonneg.mpr hK) v w with
    ⟨hlow, hhigh⟩
  simp only [cuckerSmaleKernel_apply, zero_add, neg_div] at hlow hhigh
  refine ⟨?_, ?_⟩ <;> simp only [cuckerSmaleKernel_apply] <;> linarith

/-- Sign-independent range bound for `cuckerSmaleKernel` when `0 < ς` and `0 ≤ γ`. -/
theorem cuckerSmaleKernel_mem_Icc {d : ℕ} {α K ς γ : ℝ}
    (hς : 0 < ς) (hγ : 0 ≤ γ) (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel α K ς γ v w ∈
      Set.Icc (min α (α + K / ς ^ γ)) (max α (α + K / ς ^ γ)) := by
  rcases le_total 0 K with hK | hK
  · have h := cuckerSmaleKernel_mem_Icc_of_nonneg (α := α) hς hγ hK v w
    have hle : α ≤ α + K / ς ^ γ := h.1.trans h.2
    rwa [min_eq_left hle, max_eq_right hle]
  · have h := cuckerSmaleKernel_mem_Icc_of_nonpos (α := α) hς hγ hK v w
    have hle : α + K / ς ^ γ ≤ α := h.1.trans h.2
    rwa [min_eq_right hle, max_eq_left hle]

/-- Attractive Cucker–Smale kernel $(\alpha, K, \varsigma) = (0, 1, 1)$ with $\gamma \ge 0$
takes values in $[0, 1]$. -/
theorem cuckerSmaleKernel_unit_mem_Icc {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel 0 1 1 γ v w ∈ Set.Icc 0 1 := by
  simpa using cuckerSmaleKernel_mem_Icc_of_nonneg (α := 0) (K := 1) zero_lt_one hγ zero_le_one v w

/-- Concrete attractive regime $(\alpha, K, \varsigma, \gamma) = (0, 1, 1, 2)$ satisfies
$P(v, w) \in [0, 1]$ for all $v, w$. -/
theorem cuckerSmaleKernel_attractive_mem_Icc {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel 0 1 1 2 v w ∈ Set.Icc 0 1 :=
  cuckerSmaleKernel_unit_mem_Icc (by positivity) v w

/-- Concrete attraction–repulsion regime $(\alpha, K, \varsigma, \gamma) = (9, -1, 1 / 10, 1)$
satisfies $P(v, w) \in [-1, 9]$ for all $v, w$. -/
theorem cuckerSmaleKernel_attrRep_mem_Icc {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    cuckerSmaleKernel 9 (-1) (1 / 10) 1 v w ∈ Set.Icc (-1) 9 := by
  have h := cuckerSmaleKernel_mem_Icc_of_nonpos (α := 9) (K := -1) (ς := 1 / 10) (γ := 1)
    (by norm_num) zero_le_one (by norm_num) v w
  have hend : (9 : ℝ) + (-1) / (1 / 10 : ℝ) ^ (1 : ℝ) = -1 := by rw [Real.rpow_one]; norm_num
  rwa [hend] at h

/-- On any nontrivial `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), the attraction–repulsion kernel
`cuckerSmaleKernel 9 (-1) (1 / 10) 1` exhibits both strictly negative (short-range repulsive)
and strictly positive (long-range attractive) values. -/
theorem exists_cuckerSmaleKernel_attrRep_neg_and_pos {d : ℕ} [NeZero d] :
    (∃ v w : EuclideanSpace ℝ (Fin d), cuckerSmaleKernel 9 (-1) (1 / 10) 1 v w < 0) ∧
      (∃ v w : EuclideanSpace ℝ (Fin d), 0 < cuckerSmaleKernel 9 (-1) (1 / 10) 1 v w) := by
  refine ⟨⟨0, 0, ?_⟩, ⟨0, EuclideanSpace.single (0 : Fin d) (1 : ℝ), ?_⟩⟩
  · rw [cuckerSmaleKernel_self, Real.rpow_one]; norm_num
  · rw [cuckerSmaleKernel_apply, zero_sub, norm_neg, norm_basisZero, Real.rpow_one]; norm_num

/-- Pairwise center-of-mass conservation for `cuckerSmaleKernel`. -/
theorem sum_sum_cuckerSmaleKernel_smul_sub_eq_zero {d N : ℕ} (α K ς γ : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ∑ j : Fin N, cuckerSmaleKernel α K ς γ (v i) (v j) • (v j - v i) = 0 :=
  sum_sum_symm_smul_sub_eq_zero (cuckerSmaleKernel_symm α K ς γ) v

/-! #### Global Lipschitz regularity of `cuckerSmaleKernel` and its pairwise interaction term -/

private lemma two_sqrt_mul_abs_le_add_sq {ς t : ℝ} (hς : 0 < ς) :
    2 * Real.sqrt ς * |t| ≤ ς + t ^ 2 := by
  nlinarith [sq_nonneg (Real.sqrt ς - |t|), Real.sq_sqrt (le_of_lt hς), sq_abs t]

private lemma hasDerivAt_sq_real (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
  convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
  · ext s; exact sq s
  · simp only [id_eq]; ring

private lemma norm_rpow_neg_sub_le {ς γ t₁ t₂ : ℝ} (hς : 0 < ς) (hγ : 0 ≤ γ) :
    ‖(ς + t₁ ^ 2) ^ (-γ) - (ς + t₂ ^ 2) ^ (-γ)‖ ≤
      (γ / (ς ^ γ * Real.sqrt ς)) * ‖t₁ - t₂‖ := by
  let φ : ℝ → ℝ := fun t ↦ (ς + t ^ 2) ^ (-γ)
  let φ' : ℝ → ℝ := fun t ↦ (2 * t) * (-γ) * (ς + t ^ 2) ^ (-γ - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    ((hasDerivAt_sq_real t).const_add ς).rpow_const
      (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hς (sq_nonneg t))))
  have hbound : ∀ t : ℝ, ‖φ' t‖ ≤ γ / (ς ^ γ * Real.sqrt ς) := by
    intro t
    have hs_pos : 0 < ς + t ^ 2 := add_pos_of_pos_of_nonneg hς (sq_nonneg t)
    have hς_pow_pos : 0 < ς ^ γ := Real.rpow_pos_of_pos hς γ
    have hsqrt_pos : 0 < Real.sqrt ς := Real.sqrt_pos.mpr hς
    have hrpow_sub : (ς + t ^ 2) ^ (-γ - 1) = (ς + t ^ 2) ^ (-γ) / (ς + t ^ 2) :=
      Real.rpow_sub_one (ne_of_gt hs_pos) (-γ)
    have hrpow_le : (ς + t ^ 2) ^ (-γ) ≤ (ς ^ γ)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hs_pos)]
      exact inv_anti₀ hς_pow_pos
        (Real.rpow_le_rpow (le_of_lt hς) (le_add_of_nonneg_right (sq_nonneg t)) hγ)
    have hrpow_nonneg : 0 ≤ (ς + t ^ 2) ^ (-γ) := Real.rpow_nonneg (le_of_lt hs_pos) (-γ)
    have hfrac_le : 2 * |t| / (ς + t ^ 2) ≤ (Real.sqrt ς)⁻¹ := by
      rw [div_le_iff₀ hs_pos]
      calc
        2 * |t| = (Real.sqrt ς)⁻¹ * (2 * Real.sqrt ς * |t|) := by field_simp [ne_of_gt hsqrt_pos]
        _ ≤ (Real.sqrt ς)⁻¹ * (ς + t ^ 2) :=
          mul_le_mul_of_nonneg_left (two_sqrt_mul_abs_le_add_sq hς)
            (inv_nonneg.mpr (le_of_lt hsqrt_pos))
    have hnorm_eq : ‖φ' t‖ = γ * (ς + t ^ 2) ^ (-γ) * (2 * |t| / (ς + t ^ 2)) := by
      simp only [φ', Real.norm_eq_abs, hrpow_sub, abs_mul, abs_div, abs_of_nonneg hγ,
        abs_neg, abs_two, abs_of_pos hs_pos, abs_of_nonneg hrpow_nonneg]; ring
    rw [hnorm_eq]
    calc
      γ * (ς + t ^ 2) ^ (-γ) * (2 * |t| / (ς + t ^ 2))
          ≤ γ * (ς ^ γ)⁻¹ * (Real.sqrt ς)⁻¹ := by gcongr
      _ = γ / (ς ^ γ * Real.sqrt ς) := by field_simp
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t _ ↦ hbound t)
    (Set.mem_univ t₂) (Set.mem_univ t₁)

private lemma lipschitzWith_two_sub {E : Type*} [SeminormedAddCommGroup E] :
    LipschitzWith 2 (fun p : E × E ↦ p.1 - p.2) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro p q
  calc
    ‖(p.1 - p.2) - (q.1 - q.2)‖ = ‖(p.1 - q.1) - (p.2 - q.2)‖ := by abel_nf
    _ ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := norm_sub_le _ _
    _ ≤ ‖p - q‖ + ‖p - q‖ := add_le_add (norm_fst_le (p - q)) (norm_snd_le (p - q))
    _ = (2 : ℝ≥0) * ‖p - q‖ := by push_cast; ring

/-- Explicit global Lipschitz constant for `Function.uncurry (cuckerSmaleKernel α K ς γ)` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` when `0 < ς` and `0 ≤ γ`. -/
theorem lipschitzWith_uncurry_cuckerSmaleKernel {d : ℕ} (α K : ℝ) {ς γ : ℝ}
    (hς : 0 < ς) (hγ : 0 ≤ γ) :
    LipschitzWith (2 * ‖K‖₊ * Real.toNNReal (γ / (ς ^ γ * Real.sqrt ς)))
      (Function.uncurry (cuckerSmaleKernel (d := d) α K ς γ)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro p q
  have hp_pos : 0 < ς + ‖p.1 - p.2‖ ^ 2 := add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hq_pos : 0 < ς + ‖q.1 - q.2‖ ^ 2 := add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hrew : cuckerSmaleKernel α K ς γ p.1 p.2 - cuckerSmaleKernel α K ς γ q.1 q.2 =
      K * ((ς + ‖p.1 - p.2‖ ^ 2) ^ (-γ) - (ς + ‖q.1 - q.2‖ ^ 2) ^ (-γ)) := by
    simp only [cuckerSmaleKernel_apply, Real.rpow_neg (le_of_lt hp_pos),
      Real.rpow_neg (le_of_lt hq_pos), div_eq_mul_inv]; ring
  have hscalar := norm_rpow_neg_sub_le (t₁ := ‖p.1 - p.2‖) (t₂ := ‖q.1 - q.2‖) hς hγ
  have hnorm_diff : ‖‖p.1 - p.2‖ - ‖q.1 - q.2‖‖ ≤ 2 * ‖p - q‖ := by
    calc
      ‖‖p.1 - p.2‖ - ‖q.1 - q.2‖‖ ≤ ‖(p.1 - p.2) - (q.1 - q.2)‖ := by
        rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _
      _ ≤ (2 : ℝ≥0) * ‖p - q‖ := lipschitzWith_iff_norm_sub_le.mp lipschitzWith_two_sub p q
      _ = 2 * ‖p - q‖ := by push_cast; rfl
  have hc_nonneg : 0 ≤ γ / (ς ^ γ * Real.sqrt ς) := by positivity
  change ‖cuckerSmaleKernel α K ς γ p.1 p.2 - cuckerSmaleKernel α K ς γ q.1 q.2‖ ≤ _
  rw [hrew, norm_mul]
  calc
    ‖K‖ * ‖(ς + ‖p.1 - p.2‖ ^ 2) ^ (-γ) - (ς + ‖q.1 - q.2‖ ^ 2) ^ (-γ)‖
        ≤ ‖K‖ * ((γ / (ς ^ γ * Real.sqrt ς)) * ‖‖p.1 - p.2‖ - ‖q.1 - q.2‖‖) :=
          mul_le_mul_of_nonneg_left hscalar (norm_nonneg K)
    _ ≤ ‖K‖ * ((γ / (ς ^ γ * Real.sqrt ς)) * (2 * ‖p - q‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_diff hc_nonneg)
            (norm_nonneg K)
    _ = ↑(2 * ‖K‖₊ * Real.toNNReal (γ / (ς ^ γ * Real.sqrt ς))) * ‖p - q‖ := by
          push_cast; rw [Real.coe_toNNReal _ hc_nonneg]; ring

/-- Global Lipschitz continuity of `(v, w) ↦ cuckerSmaleKernel α K ς γ v w` when `0 < ς` and
`0 ≤ γ`. -/
theorem exists_lipschitzWith_cuckerSmaleKernel {d : ℕ} (α K : ℝ) {ς γ : ℝ}
    (hς : 0 < ς) (hγ : 0 ≤ γ) :
    ∃ L : ℝ≥0, LipschitzWith L (Function.uncurry (cuckerSmaleKernel (d := d) α K ς γ)) :=
  ⟨_, lipschitzWith_uncurry_cuckerSmaleKernel α K hς hγ⟩

private lemma norm_rpow_neg_smul_sub_le {d : ℕ} {ς γ : ℝ} (hς : 0 < ς) (hγ : 0 ≤ γ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖((ς + ‖y‖ ^ 2) ^ (-γ)) • y - ((ς + ‖x‖ ^ 2) ^ (-γ)) • x‖ ≤
      ((1 + 2 * γ) / ς ^ γ) * ‖y - x‖ := by
  let h : EuclideanSpace ℝ (Fin d) := y - x
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • h
  let s : ℝ → ℝ := fun t ↦ ς + ‖z t‖ ^ 2
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (s t ^ (-γ)) • z t
  let ψ' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    (s t ^ (-γ)) • h + ((2 * inner ℝ (z t) h) * (-γ) * s t ^ (-γ - 1)) • z t
  have hs_eq : ∀ t : ℝ, s t = (ς + ‖x‖ ^ 2) + (2 * inner ℝ x h * t + ‖h‖ ^ 2 * t ^ 2) := by
    intro t
    simp only [s, z, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]; ring
  have hs_pos : ∀ t : ℝ, 0 < s t := fun _ ↦ add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (2 * inner ℝ (z t) h) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * inner ℝ x h * r) (2 * inner ℝ x h) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * inner ℝ x h)
    have hpoly :
        HasDerivAt (fun r : ℝ ↦ (ς + ‖x‖ ^ 2) + (2 * inner ℝ x h * r + ‖h‖ ^ 2 * r ^ 2))
          (2 * inner ℝ x h + ‖h‖ ^ 2 * (2 * t)) t :=
      (h1.add ((hasDerivAt_sq_real t).const_mul (‖h‖ ^ 2))).const_add (ς + ‖x‖ ^ 2)
    have hderiv_eq : 2 * inner ℝ x h + ‖h‖ ^ 2 * (2 * t) = 2 * inner ℝ (z t) h := by
      simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]; ring
    rw [hderiv_eq] at hpoly
    exact hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall hs_eq)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
    intro t
    have hrpow : HasDerivAt (fun r : ℝ ↦ s r ^ (-γ))
        ((2 * inner ℝ (z t) h) * (-γ) * s t ^ (-γ - 1)) t :=
      (hs_deriv t).rpow_const (Or.inl (ne_of_gt (hs_pos t)))
    have hz_deriv : HasDerivAt z h t := by
      simpa [z] using ((hasDerivAt_id t).smul_const h).const_add x
    exact hrpow.smul hz_deriv
  have hψ_bound : ∀ t : ℝ, ‖ψ' t‖ ≤ ((1 + 2 * γ) / ς ^ γ) * ‖h‖ := by
    intro t
    have hst_pos : 0 < s t := hs_pos t
    have hς_pow_pos : 0 < ς ^ γ := Real.rpow_pos_of_pos hς γ
    have hrpow_le : s t ^ (-γ) ≤ (ς ^ γ)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hst_pos)]
      exact inv_anti₀ hς_pow_pos
        (Real.rpow_le_rpow (le_of_lt hς) (le_add_of_nonneg_right (sq_nonneg _)) hγ)
    have hrpow_nonneg : 0 ≤ s t ^ (-γ) := Real.rpow_nonneg (le_of_lt hst_pos) (-γ)
    have hrpow_sub : s t ^ (-γ - 1) = s t ^ (-γ) / s t :=
      Real.rpow_sub_one (ne_of_gt hst_pos) (-γ)
    have hcs : |inner ℝ (z t) h| ≤ ‖z t‖ * ‖h‖ := abs_real_inner_le_norm (z t) h
    have hratio_le : ‖z t‖ ^ 2 / s t ≤ 1 :=
      (div_le_one hst_pos).mpr (le_add_of_nonneg_left (le_of_lt hς))
    have hterm1 :
        ‖((2 * inner ℝ (z t) h) * (-γ) * s t ^ (-γ - 1)) • z t‖ ≤
          (2 * γ * (ς ^ γ)⁻¹) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, hrpow_sub]
      have habs : |2 * inner ℝ (z t) h * -γ * (s t ^ (-γ) / s t)| * ‖z t‖ =
          2 * γ * s t ^ (-γ) * (|inner ℝ (z t) h| * ‖z t‖ / s t) := by
        simp only [abs_mul, abs_div, abs_two, abs_neg, abs_of_nonneg hγ,
          abs_of_nonneg hrpow_nonneg, abs_of_pos hst_pos]; ring
      rw [habs]
      have hinner_div : |inner ℝ (z t) h| * ‖z t‖ / s t ≤ ‖h‖ := by
        calc
          |inner ℝ (z t) h| * ‖z t‖ / s t ≤ (‖z t‖ * ‖h‖) * ‖z t‖ / s t := by gcongr
          _ = (‖z t‖ ^ 2 / s t) * ‖h‖ := by ring
          _ ≤ 1 * ‖h‖ := by gcongr
          _ = ‖h‖ := one_mul _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hinner_div
        (div_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (le_of_lt hst_pos))
        (by positivity)
    have hterm2 : ‖(s t ^ (-γ)) • h‖ ≤ (ς ^ γ)⁻¹ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg]
      exact mul_le_mul_of_nonneg_right hrpow_le (norm_nonneg h)
    calc
      ‖ψ' t‖ ≤ ‖(s t ^ (-γ)) • h‖ +
          ‖((2 * inner ℝ (z t) h) * (-γ) * s t ^ (-γ - 1)) • z t‖ := norm_add_le _ _
      _ ≤ (ς ^ γ)⁻¹ * ‖h‖ + (2 * γ * (ς ^ γ)⁻¹) * ‖h‖ := add_le_add hterm2 hterm1
      _ = ((1 + 2 * γ) / ς ^ γ) * ‖h‖ := by ring
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) (fun t _ ↦ hψ_bound t)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have hψ0 : ψ 0 = ((ς + ‖x‖ ^ 2) ^ (-γ)) • x := by simp [ψ, s, z]
  have hψ1 : ψ 1 = ((ς + ‖y‖ ^ 2) ^ (-γ)) • y := by
    simp only [ψ, s, z, h, one_smul, add_sub_cancel]
  rw [hψ0, hψ1] at hmvt
  simpa [h] using hmvt

/-- Explicit global Lipschitz constant for the pairwise Cucker–Smale interaction term
`(v, w) ↦ cuckerSmaleKernel α K ς γ v w • (w - v)` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` for all `α K : ℝ`, `0 < ς`, and `0 ≤ γ`. -/
theorem lipschitzWith_cuckerSmalePairTerm {d : ℕ} (α K : ℝ) {ς γ : ℝ}
    (hς : 0 < ς) (hγ : 0 ≤ γ) :
    LipschitzWith (2 * (‖α‖₊ + ‖K‖₊ * Real.toNNReal ((1 + 2 * γ) / ς ^ γ)))
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        cuckerSmaleKernel α K ς γ p.1 p.2 • (p.2 - p.1)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro p q
  let xp : EuclideanSpace ℝ (Fin d) := p.2 - p.1
  let xq : EuclideanSpace ℝ (Fin d) := q.2 - q.1
  have hp_pos : 0 < ς + ‖xp‖ ^ 2 := add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hq_pos : 0 < ς + ‖xq‖ ^ 2 := add_pos_of_pos_of_nonneg hς (sq_nonneg _)
  have hdecomp :
      cuckerSmaleKernel α K ς γ p.1 p.2 • xp - cuckerSmaleKernel α K ς γ q.1 q.2 • xq =
        α • (xp - xq) + K • (((ς + ‖xp‖ ^ 2) ^ (-γ)) • xp - ((ς + ‖xq‖ ^ 2) ^ (-γ)) • xq) := by
    have hnorm_p : ‖p.1 - p.2‖ = ‖xp‖ := norm_sub_rev p.1 p.2
    have hnorm_q : ‖q.1 - q.2‖ = ‖xq‖ := norm_sub_rev q.1 q.2
    simp only [cuckerSmaleKernel_apply, hnorm_p, hnorm_q, Real.rpow_neg (le_of_lt hp_pos),
      Real.rpow_neg (le_of_lt hq_pos), div_eq_mul_inv, add_smul, mul_smul, smul_sub]; abel
  have hxp_xq : ‖xp - xq‖ ≤ 2 * ‖p - q‖ := by
    calc
      ‖xp - xq‖ = ‖(p.2 - q.2) - (p.1 - q.1)‖ := by simp only [xp, xq]; abel_nf
      _ ≤ ‖p.2 - q.2‖ + ‖p.1 - q.1‖ := norm_sub_le _ _
      _ ≤ ‖p - q‖ + ‖p - q‖ := add_le_add (norm_snd_le (p - q)) (norm_fst_le (p - q))
      _ = 2 * ‖p - q‖ := by ring
  have hvec := norm_rpow_neg_smul_sub_le hς hγ xq xp
  have hc_nonneg : 0 ≤ (1 + 2 * γ) / ς ^ γ := by positivity
  change ‖cuckerSmaleKernel α K ς γ p.1 p.2 • xp - cuckerSmaleKernel α K ς γ q.1 q.2 • xq‖ ≤ _
  rw [hdecomp]
  calc
    ‖α • (xp - xq) + K • (((ς + ‖xp‖ ^ 2) ^ (-γ)) • xp - ((ς + ‖xq‖ ^ 2) ^ (-γ)) • xq)‖
        ≤ ‖α • (xp - xq)‖ +
          ‖K • (((ς + ‖xp‖ ^ 2) ^ (-γ)) • xp - ((ς + ‖xq‖ ^ 2) ^ (-γ)) • xq)‖ := norm_add_le _ _
    _ = ‖α‖ * ‖xp - xq‖ +
          ‖K‖ * ‖((ς + ‖xp‖ ^ 2) ^ (-γ)) • xp - ((ς + ‖xq‖ ^ 2) ^ (-γ)) • xq‖ := by
            rw [norm_smul, norm_smul]
    _ ≤ ‖α‖ * ‖xp - xq‖ + ‖K‖ * (((1 + 2 * γ) / ς ^ γ) * ‖xp - xq‖) := by gcongr
    _ = (‖α‖ + ‖K‖ * ((1 + 2 * γ) / ς ^ γ)) * ‖xp - xq‖ := by ring
    _ ≤ (‖α‖ + ‖K‖ * ((1 + 2 * γ) / ς ^ γ)) * (2 * ‖p - q‖) :=
          mul_le_mul_of_nonneg_left hxp_xq (by positivity)
    _ = ↑(2 * (‖α‖₊ + ‖K‖₊ * Real.toNNReal ((1 + 2 * γ) / ς ^ γ))) * ‖p - q‖ := by
          push_cast; rw [Real.coe_toNNReal _ hc_nonneg]; ring

/-- Global Lipschitz continuity of the pairwise Cucker–Smale interaction vector field
`(v, w) ↦ cuckerSmaleKernel α K ς γ v w • (w - v)` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` for all `α K : ℝ`, `0 < ς`, and `0 ≤ γ`. -/
theorem exists_lipschitzWith_cuckerSmalePairTerm {d : ℕ} (α K : ℝ) {ς γ : ℝ}
    (hς : 0 < ς) (hγ : 0 ≤ γ) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        cuckerSmaleKernel α K ς γ p.1 p.2 • (p.2 - p.1)) :=
  ⟨_, lipschitzWith_cuckerSmalePairTerm α K hς hγ⟩

end CuckerSmale

/-! ### Section 2: Hegselmann–Krause bounded-confidence kernel -/

section HegselmannKrause

/-- Hegselmann–Krause bounded-confidence interaction kernel
$P_{C, \eta}(v, w) = C \, \mathbf{1}_{\{\|w - v\| < \eta\}}(w)$ on `EuclideanSpace ℝ (Fin d)`,
defined via `Set.indicator` with zero classical or decidability assumptions. -/
noncomputable def hegselmannKrauseKernel {d : ℕ} (C η : ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Set.indicator {u : EuclideanSpace ℝ (Fin d) | ‖u - v‖ < η} (fun _ ↦ C) w

theorem hegselmannKrauseKernel_def {d : ℕ} (C η : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    hegselmannKrauseKernel C η v w =
      Set.indicator {u : EuclideanSpace ℝ (Fin d) | ‖u - v‖ < η} (fun _ ↦ C) w := by rfl

@[simp, grind =]
theorem hegselmannKrauseKernel_zero_left {d : ℕ} (η : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    hegselmannKrauseKernel 0 η v w = 0 := by
  simp [hegselmannKrauseKernel_def]

/-- Within confidence distance `‖w - v‖ < η`, `hegselmannKrauseKernel C η v w` equals `C`. -/
theorem hegselmannKrauseKernel_eq_of_lt {d : ℕ} {C η : ℝ}
    {v w : EuclideanSpace ℝ (Fin d)} (h : ‖w - v‖ < η) :
    hegselmannKrauseKernel C η v w = C := by
  exact Set.indicator_of_mem h _

/-- Outside the open confidence ball (`η ≤ ‖w - v‖`), `hegselmannKrauseKernel C η v w`
vanishes. -/
theorem hegselmannKrauseKernel_eq_zero_of_le {d : ℕ} {C η : ℝ}
    {v w : EuclideanSpace ℝ (Fin d)} (h : η ≤ ‖w - v‖) :
    hegselmannKrauseKernel C η v w = 0 := by
  exact Set.indicator_of_notMem (not_lt_of_ge h) _

/-- Diagonal evaluation `hegselmannKrauseKernel C η v v = C` when `0 < η`. -/
theorem hegselmannKrauseKernel_self_of_pos {d : ℕ} (C : ℝ) {η : ℝ} (hη : 0 < η)
    (v : EuclideanSpace ℝ (Fin d)) :
    hegselmannKrauseKernel C η v v = C :=
  hegselmannKrauseKernel_eq_of_lt (by simpa using hη)

/-- When `η ≤ 0`, `hegselmannKrauseKernel C η` vanishes identically. -/
theorem hegselmannKrauseKernel_eq_zero_of_nonpos {d : ℕ} (C : ℝ) {η : ℝ} (hη : η ≤ 0)
    (v w : EuclideanSpace ℝ (Fin d)) :
    hegselmannKrauseKernel C η v w = 0 :=
  hegselmannKrauseKernel_eq_zero_of_le (hη.trans (norm_nonneg _))

/-- The Hegselmann–Krause bounded-confidence kernel is symmetric in $(v, w)$. -/
theorem hegselmannKrauseKernel_symm {d : ℕ} (C η : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    hegselmannKrauseKernel C η v w = hegselmannKrauseKernel C η w v := by
  rcases lt_or_ge ‖w - v‖ η with hlt | hge
  · have hlt' : ‖v - w‖ < η := by rwa [norm_sub_rev]
    rw [hegselmannKrauseKernel_eq_of_lt hlt, hegselmannKrauseKernel_eq_of_lt hlt']
  · have hge' : η ≤ ‖v - w‖ := by rwa [norm_sub_rev]
    rw [hegselmannKrauseKernel_eq_zero_of_le hge, hegselmannKrauseKernel_eq_zero_of_le hge']

/-- Every value of `hegselmannKrauseKernel C η` is either `0` or `C`. -/
theorem hegselmannKrauseKernel_eq_zero_or_eq {d : ℕ} (C η : ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    hegselmannKrauseKernel C η v w = 0 ∨ hegselmannKrauseKernel C η v w = C := by
  exact Set.indicator_eq_zero_or_self _ _ w

/-- Sharp range bound `hegselmannKrauseKernel C η v w ∈ Set.Icc 0 C` for `0 ≤ C`. -/
theorem hegselmannKrauseKernel_mem_Icc {d : ℕ} {C : ℝ} (η : ℝ) (hC : 0 ≤ C)
    (v w : EuclideanSpace ℝ (Fin d)) :
    hegselmannKrauseKernel C η v w ∈ Set.Icc 0 C := by
  rcases hegselmannKrauseKernel_eq_zero_or_eq C η v w with h0 | hC'
  · rw [h0]; exact ⟨le_rfl, hC⟩
  · rw [hC']; exact ⟨hC, le_rfl⟩

/-- Joint Borel measurability of `(v, w) ↦ hegselmannKrauseKernel C η v w`. -/
theorem measurable_uncurry_hegselmannKrauseKernel {d : ℕ} (C η : ℝ) :
    Measurable (Function.uncurry (hegselmannKrauseKernel (d := d) C η)) := by
  have heq : Function.uncurry (hegselmannKrauseKernel (d := d) C η) =
      Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖p.2 - p.1‖ < η}
        (fun _ ↦ C) := by ext ⟨v, w⟩; rfl
  rw [heq]
  exact measurable_const.indicator
    (isOpen_Iio.preimage ((continuous_snd.sub continuous_fst).norm)).measurableSet

/-- Measurability of `w ↦ hegselmannKrauseKernel C η v w`. -/
theorem measurable_hegselmannKrauseKernel_right {d : ℕ} (C η : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (hegselmannKrauseKernel C η v) := by
  exact measurable_const.indicator
    (isOpen_Iio.preimage ((continuous_id.sub continuous_const).norm)).measurableSet

/-- Measurability of `v ↦ hegselmannKrauseKernel C η v w`. -/
theorem measurable_hegselmannKrauseKernel_left {d : ℕ} (C η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun v ↦ hegselmannKrauseKernel C η v w) := by
  have heq : (fun v ↦ hegselmannKrauseKernel C η v w) = hegselmannKrauseKernel C η w := by
    ext v; exact hegselmannKrauseKernel_symm C η v w
  rw [heq]
  exact measurable_hegselmannKrauseKernel_right C η w

/-- Pairwise center-of-mass conservation for `hegselmannKrauseKernel`. -/
theorem sum_sum_hegselmannKrauseKernel_smul_sub_eq_zero {d N : ℕ} (C η : ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ∑ j : Fin N, hegselmannKrauseKernel C η (v i) (v j) • (v j - v i) = 0 :=
  sum_sum_symm_smul_sub_eq_zero (hegselmannKrauseKernel_symm C η) v

/-- Non-consensus multi-cluster equilibrium for bounded-confidence opinion dynamics: when
`[NeZero d]` and `0 < η`, there exist distinct states `v₀ ≠ v₁` in `EuclideanSpace ℝ (Fin d)`
separated by at least `η` such that every pairwise Hegselmann–Krause interaction term among
`![v₀, v₁]` vanishes identically. -/
theorem exists_hegselmannKrauseKernel_twoCluster_equilibrium {d : ℕ} [NeZero d]
    (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ v₀ v₁ : EuclideanSpace ℝ (Fin d),
      v₀ ≠ v₁ ∧ η ≤ ‖v₁ - v₀‖ ∧
        ∀ i j : Fin 2,
          hegselmannKrauseKernel C η (![v₀, v₁] i) (![v₀, v₁] j) •
            (![v₀, v₁] j - ![v₀, v₁] i) = 0 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  refine ⟨0, η • e, (smul_ne_zero (ne_of_gt hη) basisZero_ne_zero).symm, ?_, ?_⟩
  · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hη, norm_basisZero, mul_one]
  · intro i j
    fin_cases i <;> fin_cases j
    · simp
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hge : η ≤ ‖η • e - 0‖ := by
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hη, norm_basisZero, mul_one]
      rw [hegselmannKrauseKernel_eq_zero_of_le hge, zero_smul]
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hge : η ≤ ‖0 - η • e‖ := by
        rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
          norm_basisZero, mul_one]
      rw [hegselmannKrauseKernel_eq_zero_of_le hge, zero_smul]
    · simp

/-- Active within-confidence interaction witness: when `[NeZero d]`, `C ≠ 0`, and `0 < η`, there
exist distinct states `v₀ ≠ v₁` within confidence distance (`‖v₁ - v₀‖ < η`) whose pairwise
Hegselmann–Krause interaction vector is nonzero. -/
theorem exists_hegselmannKrauseKernel_smul_ne_zero {d : ℕ} [NeZero d]
    {C η : ℝ} (hC : C ≠ 0) (hη : 0 < η) :
    ∃ v₀ v₁ : EuclideanSpace ℝ (Fin d),
      v₀ ≠ v₁ ∧ ‖v₁ - v₀‖ < η ∧ hegselmannKrauseKernel C η v₀ v₁ • (v₁ - v₀) ≠ 0 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hhalf_pos : 0 < η / 2 := half_pos hη
  have hlt : ‖(η / 2) • e - (0 : EuclideanSpace ℝ (Fin d))‖ < η := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hhalf_pos, norm_basisZero, mul_one]
    exact half_lt_self hη
  refine ⟨0, (η / 2) • e, (smul_ne_zero (ne_of_gt hhalf_pos) basisZero_ne_zero).symm, hlt, ?_⟩
  rw [hegselmannKrauseKernel_eq_of_lt hlt, sub_zero]
  exact smul_ne_zero hC (smul_ne_zero (ne_of_gt hhalf_pos) basisZero_ne_zero)

end HegselmannKrause

/-! ### Section 3: Attraction–repulsion aggregation kernel -/

section Aggregation

/-- Power-law attraction–repulsion aggregation kernel
$P(v, w) = \|w - v\|^2 - 1$ on `EuclideanSpace ℝ (Fin d)` (corresponding to
$\|w - v\|^{\alpha - 2} - \|w - v\|^{\beta - 2}$ at $\alpha = 4, \beta = 2$). -/
noncomputable def aggregationKernel {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖w - v‖ ^ 2 - 1

theorem aggregationKernel_def {d : ℕ} :
    aggregationKernel (d := d) = fun v w ↦ ‖w - v‖ ^ 2 - 1 := by rfl

@[simp, grind =]
theorem aggregationKernel_apply {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    aggregationKernel v w = ‖w - v‖ ^ 2 - 1 := by rfl

/-- Diagonal evaluation `aggregationKernel v v = -1`. -/
theorem aggregationKernel_self {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    aggregationKernel v v = -1 := by simp [aggregationKernel_apply]

/-- Symmetry `aggregationKernel v w = aggregationKernel w v`. -/
theorem aggregationKernel_symm {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    aggregationKernel v w = aggregationKernel w v := by
  simp only [aggregationKernel_apply, norm_sub_rev w v]

/-- Joint continuity of `(v, w) ↦ aggregationKernel v w`. -/
theorem continuous_uncurry_aggregationKernel {d : ℕ} :
    Continuous (Function.uncurry (aggregationKernel (d := d))) := by
  exact (((continuous_snd.sub continuous_fst).norm).pow 2).sub continuous_const

/-- Joint Borel measurability of `(v, w) ↦ aggregationKernel v w`. -/
theorem measurable_uncurry_aggregationKernel {d : ℕ} :
    Measurable (Function.uncurry (aggregationKernel (d := d))) :=
  (continuous_uncurry_aggregationKernel (d := d)).measurable

/-- `aggregationKernel v w = 0` if and only if the Euclidean distance `‖w - v‖` is `1`. -/
@[grind =]
theorem aggregationKernel_eq_zero_iff {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    aggregationKernel v w = 0 ↔ ‖w - v‖ = 1 := by
  rw [aggregationKernel_apply, sub_eq_zero, sq_eq_one_iff]
  refine ⟨fun h ↦ h.resolve_right fun hneg ↦ ?_, Or.inl⟩
  linarith [norm_nonneg (w - v)]

/-- `aggregationKernel v w < 0` if and only if `‖w - v‖ < 1` (short-range repulsion). -/
theorem aggregationKernel_neg_iff {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    aggregationKernel v w < 0 ↔ ‖w - v‖ < 1 := by
  rw [aggregationKernel_apply, sub_lt_zero]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (w - v)], fun h ↦ by nlinarith [norm_nonneg (w - v)]⟩

/-- `0 < aggregationKernel v w` if and only if `1 < ‖w - v‖` (long-range attraction). -/
theorem aggregationKernel_pos_iff {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    0 < aggregationKernel v w ↔ 1 < ‖w - v‖ := by
  rw [aggregationKernel_apply, sub_pos]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (w - v)], fun h ↦ by nlinarith [norm_nonneg (w - v)]⟩

/-- Sharp compact-ball range bound for `aggregationKernel` on any closed ball
`Metric.closedBall c R`: if `v, w ∈ Metric.closedBall c R`, then
`aggregationKernel v w ∈ Set.Icc (-1) (4 * R ^ 2 - 1)`. -/
theorem aggregationKernel_mem_Icc_of_mem_closedBall_center {d : ℕ} {R : ℝ}
    {c v w : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.closedBall c R) (hw : w ∈ Metric.closedBall c R) :
    aggregationKernel v w ∈ Set.Icc (-1) (4 * R ^ 2 - 1) := by
  rw [Metric.mem_closedBall] at hv hw
  have hdist : ‖w - v‖ ≤ 2 * R := by
    calc
      ‖w - v‖ = dist w v := (dist_eq_norm w v).symm
      _ ≤ dist w c + dist c v := dist_triangle w c v
      _ = dist w c + dist v c := by rw [dist_comm c v]
      _ ≤ R + R := add_le_add hw hv
      _ = 2 * R := by ring
  refine ⟨?_, ?_⟩ <;> rw [aggregationKernel_apply]
  · linarith [sq_nonneg ‖w - v‖]
  · nlinarith [norm_nonneg (w - v)]

/-- Sharp compact-ball range bound for `aggregationKernel` on `Metric.closedBall 0 R`:
if `v, w ∈ Metric.closedBall 0 R`, then `aggregationKernel v w ∈ Set.Icc (-1) (4 * R ^ 2 - 1)`. -/
theorem aggregationKernel_mem_Icc_of_mem_closedBall {d : ℕ} {R : ℝ}
    {v w : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.closedBall 0 R) (hw : w ∈ Metric.closedBall 0 R) :
    aggregationKernel v w ∈ Set.Icc (-1) (4 * R ^ 2 - 1) :=
  aggregationKernel_mem_Icc_of_mem_closedBall_center hv hw

/-- Pairwise center-of-mass conservation for `aggregationKernel`. -/
theorem sum_sum_aggregationKernel_smul_sub_eq_zero {d N : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin N, ∑ j : Fin N, aggregationKernel (v i) (v j) • (v j - v i) = 0 :=
  sum_sum_symm_smul_sub_eq_zero aggregationKernel_symm v

/-- On any nontrivial `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), `aggregationKernel` realizes all
three nontrivial interaction regimes on distinct particles (`v ≠ w`): short-range repulsion
(`< 0`), unit-sphere equilibrium (`= 0`), and long-range attraction (`> 0`). -/
theorem exists_aggregationKernel_regimes {d : ℕ} [NeZero d] :
    (∃ v w : EuclideanSpace ℝ (Fin d), v ≠ w ∧ aggregationKernel v w < 0) ∧
      (∃ v w : EuclideanSpace ℝ (Fin d), v ≠ w ∧ aggregationKernel v w = 0) ∧
      (∃ v w : EuclideanSpace ℝ (Fin d), 0 < aggregationKernel v w) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  refine ⟨⟨0, (1 / 2 : ℝ) • e, (smul_ne_zero (by norm_num) basisZero_ne_zero).symm, ?_⟩,
    ⟨0, e, basisZero_ne_zero.symm, ?_⟩, ⟨0, (2 : ℝ) • e, ?_⟩⟩
  · rw [aggregationKernel_neg_iff, sub_zero, norm_smul, Real.norm_eq_abs, norm_basisZero]
    norm_num
  · rw [aggregationKernel_eq_zero_iff, sub_zero]; exact norm_basisZero
  · rw [aggregationKernel_pos_iff, sub_zero, norm_smul, Real.norm_eq_abs, norm_basisZero]
    norm_num

end Aggregation

end Papers.arxiv_2101_01970
