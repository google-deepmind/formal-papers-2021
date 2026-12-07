module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04370.ErrataRow0

/-!
# Lemma 9 Row 2 Witness (`c₁₁`, Eq. `(42)`)

Provides the 9-agent witness `erratum_lemma9_row2_paper_false`, which documents why Lemma 9
(Eqs. `(13)`–`(15)`) Row 2 requires the noise-difference adjustment in `c₁₁` relative to the
printed formula in Appendix A Eq. `(42)` under all standing, Lemma 9, and Theorem 1 hypotheses.

## Main declarations

* `Papers.arxiv_2107_04370.erratum_lemma9_row2_paper_false`: concrete 9-agent complete-network
  witness illustrating the Lemma 9 Row 2 adjustment for `c₁₁` (Eq. `(42)`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2107_04370

/-! ### Lemma 9 Row 2 Counterexample (`c₁₁`, Eq. `(42)`, `\label{c3}`) -/

section Row2Counterexample

private lemma row2_contrC :
    let Ctilde : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 18
    let α : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let v : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    let σ_C : ℝ := 5 / 6
    ∀ y : Fin 9 ⊕ Fin 9 → ℝ,
      l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * l2VecNorm y := by
  dsimp only
  let Ctilde : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 18
  let α : Fin 9 → ℝ := fun _ ↦ 1 / 2
  let β : Fin 9 → ℝ := fun _ ↦ 1 / 2
  let v : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
  let σ_C : ℝ := 5 / 6
  intro y
  have hsq : (l2VecNorm ((stateDecompMatrix Ctilde α β -
      (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y)) ^ 2 ≤
      σ_C ^ 2 * (l2VecNorm y) ^ 2 := by
    let a : Fin 9 → ℝ := fun i ↦ y (Sum.inl i)
    let b : Fin 9 → ℝ := fun i ↦ y (Sum.inr i)
    let Sa := ∑ j : Fin 9, a j
    let Sb := ∑ j : Fin 9, b j
    have hinl (i : Fin 9) : ((stateDecompMatrix Ctilde α β -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) (Sum.inl i) =
        (1 / 2 : ℝ) * (b i - Sb / 9) := by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, stateDecompMatrix_inl_inl,
        stateDecompMatrix_inl_inr, Matrix.diagonal_apply, Ctilde, β, v,
        Fintype.sum_sum_type, b, Sb]
      norm_num
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have hinr (i : Fin 9) : ((stateDecompMatrix Ctilde α β -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) (Sum.inr i) =
        (1 / 2 : ℝ) * ((a i + b i) - (Sa + Sb) / 9) := by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, stateDecompMatrix_inr_inl,
        stateDecompMatrix_inr_inr, Matrix.diagonal_apply, α, β, v,
        Fintype.sum_sum_type, a, b, Sa, Sb]
      norm_num
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [hinl, hinr, mul_pow]
    have hsub1 : ∑ i : Fin 9, (b i - Sb / 9) ^ 2 ≤ ∑ i : Fin 9, (b i) ^ 2 := by
      simpa [Fintype.card_fin, Sb] using sum_sub_avg_sq_le b
    have hsub2 : ∑ i : Fin 9, (a i + b i - (Sa + Sb) / 9) ^ 2 ≤
        ∑ i : Fin 9, (a i + b i) ^ 2 := by
      have hsum_ab : ∑ j : Fin 9, (a j + b j) = Sa + Sb := Finset.sum_add_distrib
      simpa [Fintype.card_fin, hsum_ab] using sum_sub_avg_sq_le (fun i ↦ a i + b i)
    have hcomb : ∑ i : Fin 9, ((1 / 2 : ℝ) ^ 2 * (b i) ^ 2 +
        (1 / 2 : ℝ) ^ 2 * (a i + b i) ^ 2) ≤
        σ_C ^ 2 * (∑ i : Fin 9, (a i) ^ 2 + ∑ i : Fin 9, (b i) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [σ_C]
      nlinarith [sq_nonneg ((2 / 3 : ℝ) * a i - (3 / 8 : ℝ) * b i), sq_nonneg (b i)]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc
      (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, (b i - Sb / 9) ^ 2 +
          (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, (a i + b i - (Sa + Sb) / 9) ^ 2
          ≤ (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, (b i) ^ 2 +
              (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, (a i + b i) ^ 2 := by gcongr
      _ = ∑ i : Fin 9, ((1 / 2 : ℝ) ^ 2 * (b i) ^ 2 +
              (1 / 2 : ℝ) ^ 2 * (a i + b i) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ σ_C ^ 2 * (∑ i : Fin 9, (a i) ^ 2 + ∑ i : Fin 9, (b i) ^ 2) := hcomb
  have hnn := l2VecNorm_nonneg ((stateDecompMatrix Ctilde α β -
    (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y)
  nlinarith [hnn, l2VecNorm_nonneg y]

private lemma row2_QC_le :
    let v : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    inducedOpNorm l2VecNorm ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
      (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) ≤ 1 := by
  extract_lets v
  refine inducedOpNorm₂_l2_le_of_sq _ zero_le_one fun y ↦ ?_
  have hmul (a : Fin 9 ⊕ Fin 9) : (((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
      (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) a =
      y a - (∑ b : Fin 9 ⊕ Fin 9, y b) / (Fintype.card (Fin 9 ⊕ Fin 9) : ℝ) := by
    cases a with
    | inl i =>
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.one_apply, v,
        Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin]
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    | inr i =>
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.one_apply, v,
        Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin]
      simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [one_pow, one_mul, l2VecNorm_sq, l2VecNorm_sq]
  simp_rw [hmul]
  exact sum_sub_avg_sq_le y

private lemma row2_RT_le :
    let R : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 9
    inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9) ≤ 1 := by
  extract_lets R
  refine inducedOpNorm₂_l2_le_of_sq _ zero_le_one fun y ↦ ?_
  have hmul (i : Fin 9) : ((R * stateProjMatrix 9).mulVec y) i =
      (∑ j : Fin 9, y (Sum.inl j)) / (Fintype.card (Fin 9) : ℝ) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, one_div, Matrix.of_apply, stateProjMatrix_def,
      Matrix.one_apply, Fintype.sum_sum_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, Fintype.card_fin,
      Nat.cast_ofNat, R]
    rw [← Finset.mul_sum]
    ring
  rw [one_pow, one_mul, l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]
  simp_rw [hmul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle := sum_avg_sq_le (fun j : Fin 9 ↦ y (Sum.inl j))
  simp only [Fintype.card_fin] at hle
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (y (Sum.inr j)))]

private lemma row2_R1_le :
    let R : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 9
    inducedOpNorm l2VecNorm (R - 1) ≤ 1 := by
  extract_lets R
  refine inducedOpNorm₂_l2_le_of_sq _ zero_le_one fun x ↦ ?_
  have hmul (i : Fin 9) : ((R - 1).mulVec x) i =
      -(x i - (∑ j : Fin 9, x j) / (Fintype.card (Fin 9) : ℝ)) := by
    simp [R, Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [one_pow, one_mul, l2VecNorm_sq, l2VecNorm_sq]
  simp_rw [hmul, neg_sq]
  exact sum_sub_avg_sq_le x

private lemma row2_sum_ite_sq (a b : ℝ) (i : Fin 9) :
    ∑ j : Fin 9, (if j = i then a else b) ^ 2 = a ^ 2 + 8 * b ^ 2 := by
  have hdiag : (if i = i then a else b) ^ 2 = a ^ 2 := by simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if j = i then a else b) ^ 2 = 8 * b ^ 2 := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, (if j = i then a else b) ^ 2 =
        ∑ _ ∈ Finset.univ.erase i, b ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
    norm_num
  rw [hrest]

private lemma row2_V02
    (hCost : IsStrongConvexSmoothCost 1 1
      (ridgeCostObj (n := 9) (p := 1) 0 0 (1 / 2))
      (ridgeCostGrad (n := 9) (p := 1) 0 0 (1 / 2))) :
    let R : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 9
    let Ctilde : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 18
    let α : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let u : Fin 9 → ℝ := fun _ ↦ 1
    let v : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    let η : ℝ := 1 / 1000
    let θ : Fin 9 → ℝ := fun _ ↦ 1
    ∫ ξ : Fin 2 → StepVec 9 1, sdLyapVec hCost R Ctilde α β η 0 0 0
      l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 2 ∂
      (noiseHorizonMeasure (p := 1) θ 1) = 17 := by
  extract_lets R Ctilde α β u v η θ
  let g : Fin 9 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := ridgeCostGrad 0 0 (1 / 2)
  have hθ_pos : ∀ i : Fin 9, 0 < θ i := fun _ ↦ zero_lt_one
  have _ := isProbabilityMeasure_noiseHorizonMeasure (p := 1) hθ_pos 1
  let c₀_L : Fin 9 → Fin 9 → ℝ := fun i j ↦ if j = i then (17 / 18 : ℝ) else (-1 / 18 : ℝ)
  let c₀_R : Fin 9 → ℝ := fun _ ↦ (-1 / 18 : ℝ)
  have hg0 : ∀ (i : Fin 9) (x : EuclideanSpace ℝ (Fin 1)), g i x = x := fun i x ↦ by
    simp [g, ridgeCostGrad_def]
  have hid_inl (ξ : Fin 2 → StepVec 9 1) (i : Fin 9) :
      gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 0 (Sum.inl i) -
        v (Sum.inl i) • avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
          (extendHorizonNoise ξ) 0) = ∑ j : Fin 9, c₀_L i j • ξ 0 j := by
    have hybar : avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
        (extendHorizonNoise ξ) 0) = (1 / 9 : ℝ) • ∑ j : Fin 9, ξ 0 j := by
      rw [avgGradTrack_def, Fintype.sum_sum_type]
      simp [gradDiffTraj_def, stackedY_def, sdPushPullTraj_succ, sdPushPullTraj_zero,
        sdPushPullStep_def, extendHorizonNoise_def, hg0]
    rw [hybar]
    have hy0_inl : gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 0 (Sum.inl i) =
        ξ 0 i := by
      simp [gradDiffTraj_def, stackedY_def, sdPushPullTraj_succ, sdPushPullTraj_zero,
        sdPushPullStep_def, extendHorizonNoise_def]
    rw [hy0_inl]
    have hlin : (ξ 0 i) - (v (Sum.inl i)) • ((1 / 9 : ℝ) • ∑ j : Fin 9, ξ 0 j) =
        (∑ j : Fin 9, (if j = i then (1 : ℝ) else 0) • ξ 0 j) -
          (∑ j : Fin 9, (1 / 18 : ℝ) • ξ 0 j) := by
      have hite : (∑ j : Fin 9, (if j = i then (1 : ℝ) else 0) • ξ 0 j) = ξ 0 i := by simp
      rw [hite]
      simp only [v, Sum.elim_inl, smul_smul, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (1 / 2 : ℝ) * (1 / 9) = 1 / 18 by norm_num]
    rw [hlin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul]; dsimp [c₀_L]; split_ifs <;> norm_num
  have hid_inr (ξ : Fin 2 → StepVec 9 1) (i : Fin 9) :
      gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 0 (Sum.inr i) -
        v (Sum.inr i) • avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
          (extendHorizonNoise ξ) 0) = ∑ j : Fin 9, c₀_R j • ξ 0 j := by
    have hybar : avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
        (extendHorizonNoise ξ) 0) = (1 / 9 : ℝ) • ∑ j : Fin 9, ξ 0 j := by
      rw [avgGradTrack_def, Fintype.sum_sum_type]
      simp [gradDiffTraj_def, stackedY_def, sdPushPullTraj_succ, sdPushPullTraj_zero,
        sdPushPullStep_def, extendHorizonNoise_def, hg0]
    have hy0_inr : gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 0 (Sum.inr i) =
        0 := by
      simp [gradDiffTraj_def, stackedY_def, sdPushPullTraj_succ, sdPushPullTraj_zero,
        sdPushPullStep_def, hg0]
    rw [hybar, hy0_inr, zero_sub]
    simp only [v, Sum.elim_inr, smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_smul]; dsimp [c₀_R]; norm_num
  have hfn (ξ : Fin 2 → StepVec 9 1) :
      sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
        (extendHorizonNoise ξ) 0 2 =
      (∑ i : Fin 9, ‖∑ j : Fin 9, c₀_L i j • ξ 0 j‖ ^ 2) +
        ∑ i : Fin 9, ‖∑ j : Fin 9, c₀_R j • ξ 0 j‖ ^ 2 := by
    rw [sdLyapVec_def]
    dsimp only
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, inducedMatNorm_l2_sq,
      Fintype.sum_sum_type]
    dsimp only [g] at hid_inl hid_inr
    simp_rw [hid_inl, hid_inr]
  simp_rw [hfn]
  have hintL (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, c₀_L i j • ξ 0 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    integrable_noiseHorizon1_eval hθ_pos 0
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₀_L i))
  have hintR : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, c₀_R j • ξ 0 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    integrable_noiseHorizon1_eval hθ_pos 0
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos c₀_R)
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ hintL i)
      (integrable_finsetSum _ fun _ _ ↦ hintR),
    integral_finsetSum _ fun i _ ↦ hintL i,
    integral_finsetSum _ fun _ _ ↦ hintR]
  have hL_val (i : Fin 9) : ∫ ξ : Fin 2 → StepVec 9 1, ‖∑ j : Fin 9, c₀_L i j • ξ 0 j‖ ^ 2 ∂
      (noiseHorizonMeasure (p := 1) θ 1) = 11 / 6 := by
    rw [integral_noiseHorizon1_eval (p := 1) hθ_pos 0
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₀_L i)),
      integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₀_L i)]
    simp only [θ, one_pow, mul_one, Nat.cast_one, ← Finset.sum_mul, c₀_L, row2_sum_ite_sq]
    norm_num
  have hR_val : ∫ ξ : Fin 2 → StepVec 9 1, ‖∑ j : Fin 9, c₀_R j • ξ 0 j‖ ^ 2 ∂
      (noiseHorizonMeasure (p := 1) θ 1) = 1 / 18 := by
    rw [integral_noiseHorizon1_eval (p := 1) hθ_pos 0
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos c₀_R),
      integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos c₀_R]
    simp [c₀_R, θ, Finset.sum_const, nsmul_eq_mul]; norm_num
  simp_rw [hL_val, hR_val]
  simp [Finset.sum_const, nsmul_eq_mul]; norm_num

private lemma row2_V12
    (hCost : IsStrongConvexSmoothCost 1 1
      (ridgeCostObj (n := 9) (p := 1) 0 0 (1 / 2))
      (ridgeCostGrad (n := 9) (p := 1) 0 0 (1 / 2))) :
    let R : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 9
    let Ctilde : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 18
    let α : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let u : Fin 9 → ℝ := fun _ ↦ 1
    let v : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    let η : ℝ := 1 / 1000
    let θ : Fin 9 → ℝ := fun _ ↦ 1
    ∫ ξ : Fin 2 → StepVec 9 1, sdLyapVec hCost R Ctilde α β η 0 0 0
      l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 1 2 ∂
      (noiseHorizonMeasure (p := 1) θ 1) = 38 - 2 * η + η ^ 2 := by
  extract_lets R Ctilde α β u v η θ
  let g : Fin 9 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := ridgeCostGrad 0 0 (1 / 2)
  have hθ_pos : ∀ i : Fin 9, 0 < θ i := fun _ ↦ zero_lt_one
  have _ := isProbabilityMeasure_noiseHorizonMeasure (p := 1) hθ_pos 1
  let c₀_L : Fin 9 → Fin 9 → ℝ := fun i j ↦ if j = i then (17 / 18 : ℝ) else (-1 / 18 : ℝ)
  let c₀_R : Fin 9 → ℝ := fun _ ↦ (-1 / 18 : ℝ)
  let c₁_L : Fin 9 → Fin 9 → ℝ :=
    fun i j ↦ if j = i then ((η - 17) / 18 : ℝ) else ((1 + η) / 18 : ℝ)
  let c₁_R : Fin 9 → Fin 9 → ℝ :=
    fun i j ↦ if j = i then ((9 - η) / 18 : ℝ) else (-η / 18 : ℝ)
  have hg0 : ∀ (i : Fin 9) (x : EuclideanSpace ℝ (Fin 1)), g i x = x := fun i x ↦ by
    simp [g, ridgeCostGrad_def]
  have hyt1_inl (ξ : Fin 2 → StepVec 9 1) (i : Fin 9) :
      gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 1 (Sum.inl i) =
        ξ 1 i + (1 / 18 : ℝ) • (∑ j : Fin 9, ξ 0 j) - ξ 0 i := by
    simp only [one_div, gradDiffTraj_def, Nat.reduceAdd, stackedY_def, sdPushPullTraj_succ,
      extendHorizonNoise_def, Std.le_refl, ↓reduceDIte, Fin.mk_one, Fin.isValue, zero_le,
      Fin.zero_eta, sdPushPullTraj_zero, sdPushPullStep_def, Pi.zero_apply, Matrix.of_apply,
      smul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero, zero_sub, smul_neg,
      Finset.sum_neg_distrib, hg0, Pi.sub_apply, Sum.elim_inl, Finset.smul_sum, sub_left_inj,
      Ctilde]
    rw [add_comm]
  have hyt1_inr (ξ : Fin 2 → StepVec 9 1) (i : Fin 9) :
      gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 1 (Sum.inr i) =
        (1 / 2 : ℝ) • ξ 0 i + (-η / 9 : ℝ) • ∑ j : Fin 9, ξ 0 j := by
    simp only [one_div, gradDiffTraj_def, Nat.reduceAdd, stackedY_def, sdPushPullTraj_succ,
      extendHorizonNoise_def, Std.le_refl, ↓reduceDIte, Fin.mk_one, Fin.isValue, zero_le,
      Fin.zero_eta, sdPushPullTraj_zero, sdPushPullStep_def, Matrix.of_apply, Pi.zero_apply,
      smul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero, zero_sub, smul_neg,
      smul_smul, Finset.sum_neg_distrib, hg0, Pi.sub_apply, Sum.elim_inr, Finset.smul_sum,
      add_right_inj, R, α]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_smul, show -(9⁻¹ * η) = -η / 9 by ring]
  have hybar1 (ξ : Fin 2 → StepVec 9 1) :
      avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 1) =
        (1 / 9 : ℝ) • (∑ j : Fin 9, ξ 1 j) - (η / 9 : ℝ) • (∑ j : Fin 9, ξ 0 j) := by
    rw [avgGradTrack_def, Fintype.sum_sum_type]
    simp_rw [hyt1_inl, hyt1_inr, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin]
    ext r; simp [← Finset.mul_sum]; ring
  have hid_inl (ξ : Fin 2 → StepVec 9 1) (i : Fin 9) :
      gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 1 (Sum.inl i) -
        v (Sum.inl i) • avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
          (extendHorizonNoise ξ) 1) =
        (∑ j : Fin 9, c₀_L i j • ξ 1 j) + (∑ j : Fin 9, c₁_L i j • ξ 0 j) := by
    rw [hyt1_inl, hybar1]
    ext r
    simp only [v, Sum.elim_inl, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    have heq1 : (∑ j : Fin 9, c₀_L i j * (ξ 1 j) r) =
        (ξ 1 i) r - (1 / 18 : ℝ) * ∑ j : Fin 9, (ξ 1 j) r := by
      have hsplit (j : Fin 9) :
          c₀_L i j * (ξ 1 j) r =
            (if j = i then (ξ 1 j) r else 0) + (-1 / 18 : ℝ) * (ξ 1 j) r := by
        dsimp [c₀_L]; split_ifs <;> ring
      have hite : (∑ j : Fin 9, if j = i then (ξ 1 j) r else 0) = (ξ 1 i) r := by simp
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hite]
      ring
    have heq0 : (∑ j : Fin 9, c₁_L i j * (ξ 0 j) r) =
        ((1 + η) / 18 : ℝ) * (∑ j : Fin 9, (ξ 0 j) r) - (ξ 0 i) r := by
      have hsplit (j : Fin 9) :
          c₁_L i j * (ξ 0 j) r =
            (if j = i then -(ξ 0 j) r else 0) + ((1 + η) / 18 : ℝ) * (ξ 0 j) r := by
        dsimp [c₁_L]; split_ifs <;> ring
      have hite : (∑ j : Fin 9, if j = i then -(ξ 0 j) r else 0) = -(ξ 0 i) r := by simp
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hite]
      ring
    rw [heq1, heq0]
    ring
  have hid_inr (ξ : Fin 2 → StepVec 9 1) (i : Fin 9) :
      gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 1 (Sum.inr i) -
        v (Sum.inr i) • avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
          (extendHorizonNoise ξ) 1) =
        (∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j) + (∑ j : Fin 9, c₁_R i j • ξ 0 j) := by
    rw [hyt1_inr, hybar1]
    ext r
    simp only [v, Sum.elim_inr, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    have heq0 : (∑ j : Fin 9, c₁_R i j * (ξ 0 j) r) =
        (1 / 2 : ℝ) * (ξ 0 i) r - (η / 18 : ℝ) * (∑ j : Fin 9, (ξ 0 j) r) := by
      have hsplit (j : Fin 9) :
          c₁_R i j * (ξ 0 j) r =
            (if j = i then (1 / 2 : ℝ) * (ξ 0 j) r else 0) + (-η / 18 : ℝ) * (ξ 0 j) r := by
        dsimp [c₁_R]; split_ifs <;> ring
      have hite : (∑ j : Fin 9, if j = i then (1 / 2 : ℝ) * (ξ 0 j) r else 0) =
          (1 / 2 : ℝ) * (ξ 0 i) r := by simp
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hite]
      ring
    rw [heq0, ← Finset.mul_sum]
    ring
  have hfn (ξ : Fin 2 → StepVec 9 1) :
      sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
        (extendHorizonNoise ξ) 1 2 =
      (∑ i : Fin 9, (‖∑ j : Fin 9, c₀_L i j • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_L i j • ξ 0 j, ∑ j : Fin 9, c₀_L i j • ξ 1 j⟫_ℝ +
        ‖∑ j : Fin 9, c₁_L i j • ξ 0 j‖ ^ 2)) +
      (∑ i : Fin 9, (‖∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_R i j • ξ 0 j, ∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j⟫_ℝ +
        ‖∑ j : Fin 9, c₁_R i j • ξ 0 j‖ ^ 2)) := by
    rw [sdLyapVec_def]
    dsimp only
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, inducedMatNorm_l2_sq,
      Fintype.sum_sum_type]
    dsimp only [g] at hid_inl hid_inr
    simp_rw [hid_inl, hid_inr, norm_add_sq_real]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [real_inner_comm (∑ j, c₀_L i j • ξ 1 j)]
    · rw [real_inner_comm (∑ j, (-1 / 18 : ℝ) • ξ 1 j)]
  simp_rw [hfn]
  have hintL1 (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, c₀_L i j • ξ 1 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    integrable_noiseHorizon1_eval hθ_pos 1
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₀_L i))
  have hintL0 (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, c₁_L i j • ξ 0 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    integrable_noiseHorizon1_eval hθ_pos 0
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₁_L i))
  have hintLx (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      2 * ⟪∑ j : Fin 9, c₁_L i j • ξ 0 j, ∑ j : Fin 9, c₀_L i j • ξ 1 j⟫_ℝ)
      (noiseHorizonMeasure (p := 1) θ 1) :=
    (integrable_noiseHorizon1_inner_linComb hθ_pos (c₁_L i) (c₀_L i)).const_mul 2
  have hintR1 : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    integrable_noiseHorizon1_eval hθ_pos 1
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos c₀_R)
  have hintR0 (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, c₁_R i j • ξ 0 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    integrable_noiseHorizon1_eval hθ_pos 0
      (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₁_R i))
  have hintRx (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      2 * ⟪∑ j : Fin 9, c₁_R i j • ξ 0 j, ∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j⟫_ℝ)
      (noiseHorizonMeasure (p := 1) θ 1) :=
    (integrable_noiseHorizon1_inner_linComb hθ_pos (c₁_R i) c₀_R).const_mul 2
  have hintL1x (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, c₀_L i j • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_L i j • ξ 0 j, ∑ j : Fin 9, c₀_L i j • ξ 1 j⟫_ℝ)
      (noiseHorizonMeasure (p := 1) θ 1) :=
    (hintL1 i).add (hintLx i)
  have hintR1x (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_R i j • ξ 0 j, ∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j⟫_ℝ)
      (noiseHorizonMeasure (p := 1) θ 1) :=
    hintR1.add (hintRx i)
  have hintL (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, c₀_L i j • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_L i j • ξ 0 j, ∑ j : Fin 9, c₀_L i j • ξ 1 j⟫_ℝ +
        ‖∑ j : Fin 9, c₁_L i j • ξ 0 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    (hintL1x i).add (hintL0 i)
  have hintR (i : Fin 9) : Integrable (fun ξ : Fin 2 → StepVec 9 1 ↦
      ‖∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_R i j • ξ 0 j, ∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j⟫_ℝ +
        ‖∑ j : Fin 9, c₁_R i j • ξ 0 j‖ ^ 2) (noiseHorizonMeasure (p := 1) θ 1) :=
    (hintR1x i).add (hintR0 i)
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ hintL i)
      (integrable_finsetSum _ fun i _ ↦ hintR i),
    integral_finsetSum _ fun i _ ↦ hintL i,
    integral_finsetSum _ fun i _ ↦ hintR i]
  have htermL (i : Fin 9) : ∫ ξ : Fin 2 → StepVec 9 1,
      (‖∑ j : Fin 9, c₀_L i j • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_L i j • ξ 0 j, ∑ j : Fin 9, c₀_L i j • ξ 1 j⟫_ℝ +
        ‖∑ j : Fin 9, c₁_L i j • ξ 0 j‖ ^ 2) ∂(noiseHorizonMeasure (p := 1) θ 1) =
      (66 - 2 * η + η ^ 2) / 18 := by
    rw [integral_add (hintL1x i) (hintL0 i),
      integral_add (hintL1 i) (hintLx i),
      integral_const_mul,
      integral_noiseHorizon1_inner_linComb_zero (p := 1) hθ_pos (c₁_L i) (c₀_L i),
      mul_zero, add_zero,
      integral_noiseHorizon1_eval (p := 1) hθ_pos 1
        (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₀_L i)),
      integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₀_L i),
      integral_noiseHorizon1_eval (p := 1) hθ_pos 0
        (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₁_L i)),
      integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₁_L i)]
    simp only [θ, one_pow, mul_one, Nat.cast_one, ← Finset.sum_mul, c₀_L, c₁_L, row2_sum_ite_sq]
    ring
  have htermR (i : Fin 9) : ∫ ξ : Fin 2 → StepVec 9 1,
      (‖∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j‖ ^ 2 +
        2 * ⟪∑ j : Fin 9, c₁_R i j • ξ 0 j, ∑ j : Fin 9, (-1 / 18 : ℝ) • ξ 1 j⟫_ℝ +
        ‖∑ j : Fin 9, c₁_R i j • ξ 0 j‖ ^ 2) ∂(noiseHorizonMeasure (p := 1) θ 1) =
      (10 - 2 * η + η ^ 2) / 18 := by
    rw [integral_add (hintR1x i) (hintR0 i),
      integral_add hintR1 (hintRx i),
      integral_const_mul,
      integral_noiseHorizon1_inner_linComb_zero (p := 1) hθ_pos (c₁_R i) c₀_R,
      mul_zero, add_zero,
      integral_noiseHorizon1_eval (p := 1) hθ_pos 1
        (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos c₀_R),
      integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos c₀_R,
      integral_noiseHorizon1_eval (p := 1) hθ_pos 0
        (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₁_R i)),
      integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (c₁_R i)]
    simp only [θ, one_pow, mul_one, Nat.cast_one, ← Finset.sum_mul, c₀_R, c₁_R, row2_sum_ite_sq,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  simp_rw [htermL, htermR]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

/-- 9-agent witness showing that Lemma 9 (Eqs. `(13)`–`(15)`) Row 2 does not hold with
the printed constant `c₁₁` from Appendix A Eq. `(42)` without the
`8 δ_{C,2}² p n ‖Q_C‖₂² / (1 - σ_C²)` noise-difference term: on the valid 9-agent complete network
(`n = 9, p = 1, R = (1/9) 1 1ᵀ, C̃ = (1/18) 1 1ᵀ, α = β = 1/2`), ridge objective
`f_i(x) = (1/2)‖x‖²` (`μ = L = 1`), contraction bounds `σ_R = 1/2, σ_C = 5/6`, unit norms
`l2VecNorm`, `θ = 1`, `x₀ = y₀^α = y₀^β = 0`, and step size `η = 1/1000` (satisfying
`0 < η < 1/L`, `effStepSize η u v < 1/(μ+L)`, `η ≤ sdStepBound465`, and `η < sdStepBound`),
the one-step expectation satisfies
`V 1 2 = 38 - 2 η + η² = 37.998001 > (A *ᵥ V 0 + b_paper) 2`. -/
theorem erratum_lemma9_row2_paper_false :
    let R : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 9
    let Ctilde : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 18
    let α : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let β : Fin 9 → ℝ := fun _ ↦ 1 / 2
    let f : Fin 9 → EuclideanSpace ℝ (Fin 1) → ℝ := ridgeCostObj 0 0 (1 / 2)
    let g : Fin 9 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := ridgeCostGrad 0 0 (1 / 2)
    let u : Fin 9 → ℝ := fun _ ↦ 1
    let v : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
    let σ_R : ℝ := 1 / 2
    let σ_C : ℝ := 5 / 6
    let η : ℝ := 1 / 1000
    let θ : Fin 9 → ℝ := fun _ ↦ 1
    IsStrongConvexSmoothCost 1 1 f g ∧
    IsValidWeightMatrices R Ctilde α β ∧
    CommonSpanningRoot R (stateDecompMatrix Ctilde α β) ∧
    (∀ i : Fin 9, 0 ≤ u i) ∧
    (∀ j : Fin 9, ∑ i : Fin 9, u i * R i j = u j) ∧
    (∑ i : Fin 9, u i = (9 : ℝ)) ∧
    (∀ a : Fin 9 ⊕ Fin 9, 0 ≤ v a) ∧
    (∀ a : Fin 9 ⊕ Fin 9, ∑ b : Fin 9 ⊕ Fin 9, stateDecompMatrix Ctilde α β a b * v b = v a) ∧
    (∑ a : Fin 9 ⊕ Fin 9, v a = (9 : ℝ)) ∧
    0 < ∑ i : Fin 9, u i * v (Sum.inl i) ∧
    IsVectorNorm (l2VecNorm : (Fin 9 → ℝ) → ℝ) ∧
    IsVectorNorm (l2VecNorm : (Fin 9 ⊕ Fin 9 → ℝ) → ℝ) ∧
    (∀ x : Fin 9 → ℝ,
      l2VecNorm ((R - (1 / (9 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
        σ_R * l2VecNorm x) ∧
    (∀ y : Fin 9 ⊕ Fin 9 → ℝ,
      l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤
        σ_C * l2VecNorm y) ∧
    (∀ y : Fin 9 ⊕ Fin 9 → ℝ, l2VecNorm (fun i ↦ y (Sum.inl i)) ≤ 1 * l2VecNorm y) ∧
    (∀ i : Fin 9, 0 < θ i) ∧
    0 < η ∧ η < 1 / (1 : ℝ) ∧ effStepSize η u v < 1 / ((1 : ℝ) + 1) ∧
    η ≤ sdStepBound465 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v ∧
    η < sdStepBound 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v ∧
    ∀ (hCost : IsStrongConvexSmoothCost 1 1 f g),
      let P := noiseHorizonMeasure (p := 1) θ 1
      let V (m : ℕ) (j : Fin 3) : ℝ :=
        ∫ ξ, sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
          (extendHorizonNoise ξ) m j ∂P
      let A := sdTransitionMatrix 1 1 η σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v
      let θbar := Finset.univ.sup' Finset.univ_nonempty θ
      ((A.mulVec (V 0)) 2 + sdConst11Paper 9 1 σ_C 1 R v * θbar ^ 2 < V 1 2 ∧
       ¬ (V 1 2 ≤ (A.mulVec (V 0)) 2 + sdConst11Paper 9 1 σ_C 1 R v * θbar ^ 2)) := by
  dsimp only
  let R : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 9
  let Ctilde : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun _ _ ↦ 1 / 18
  let α : Fin 9 → ℝ := fun _ ↦ 1 / 2
  let β : Fin 9 → ℝ := fun _ ↦ 1 / 2
  let f : Fin 9 → EuclideanSpace ℝ (Fin 1) → ℝ := ridgeCostObj 0 0 (1 / 2)
  let g : Fin 9 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := ridgeCostGrad 0 0 (1 / 2)
  let u : Fin 9 → ℝ := fun _ ↦ 1
  let v : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
  let σ_R : ℝ := 1 / 2
  let σ_C : ℝ := 5 / 6
  let η : ℝ := 1 / 1000
  let θ : Fin 9 → ℝ := fun _ ↦ 1
  have hCost0 : IsStrongConvexSmoothCost 1 1 f g := ridgeCost_zero_isStrongConvexSmooth 9
  have hValid : IsValidWeightMatrices R Ctilde α β := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · simp [R]
      · simp [R, Finset.sum_const, nsmul_eq_mul]
    · intro i; simp [R]
    · intro i j; simp [Ctilde]
    · intro i; simp [Ctilde]
    · intro i; dsimp [α]; norm_num
    · intro i; dsimp [β]; norm_num
    · intro i; simp [Ctilde, α, Finset.sum_const, nsmul_eq_mul]; norm_num
  have hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β) := by
    refine ⟨0, fun j ↦ ?_, fun b ↦ ?_⟩
    · exact Relation.ReflTransGen.single (by simp [induceDigraph_adj, R])
    · have e_inl (j : Fin 9) : 0 < stateDecompMatrix Ctilde α β (Sum.inl 0) (Sum.inl j) := by
        simp [Ctilde]
      have e_inr (j : Fin 9) : 0 < stateDecompMatrix Ctilde α β (Sum.inl j) (Sum.inr j) := by
        simp [β]; norm_num
      cases b with
      | inl j =>
        exact Relation.ReflTransGen.single
          (r := fun a b ↦ 0 < stateDecompMatrix Ctilde α β a b) (e_inl j)
      | inr j =>
        exact (Relation.ReflTransGen.single
          (r := fun a b ↦ 0 < stateDecompMatrix Ctilde α β a b) (e_inl j)).tail (e_inr j)
  have hcontrR : ∀ x : Fin 9 → ℝ,
      l2VecNorm ((R - (1 / (9 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
        σ_R * l2VecNorm x := by
    intro x
    have h0 : (R - (1 / (9 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x = 0 := by
      ext i; simp [R, u, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [h0, IsVectorNorm.l2VecNorm.zero]
    exact mul_nonneg (by norm_num [σ_R]) (l2VecNorm_nonneg x)
  have hcontrC : ∀ y : Fin 9 ⊕ Fin 9 → ℝ,
      l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * l2VecNorm y :=
    row2_contrC
  have hproj : ∀ y : Fin 9 ⊕ Fin 9 → ℝ, l2VecNorm (fun i ↦ y (Sum.inl i)) ≤ 1 * l2VecNorm y := by
    intro y
    have hsq : (l2VecNorm (fun i ↦ y (Sum.inl i))) ^ 2 ≤ (l2VecNorm y) ^ 2 := by
      rw [l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (y (Sum.inr i)))]
    rw [one_mul]; nlinarith [l2VecNorm_nonneg (fun i ↦ y (Sum.inl i)), l2VecNorm_nonneg y]
  have hv_inl_norm : l2VecNorm (fun i : Fin 9 ↦ v (Sum.inl i)) = 3 / 2 := by
    rw [l2VecNorm_def]
    have hs : ∑ _ : Fin 9, (1 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; norm_num
    simp only [v, Sum.elim_inl, hs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hv_l2_sq : (l2VecNorm v) ^ 2 = 9 / 2 := by
    rw [l2VecNorm_sq, Fintype.sum_sum_type]
    simp [v, Finset.sum_const, nsmul_eq_mul]; norm_num
  have hT_le1 : sdOpNormT (n := 9) l2VecNorm l2VecNorm ≤ 1 := by
    rw [sdOpNormT_def]
    refine inducedOpNorm₂_l2_le_of_sq _ zero_le_one fun y ↦ ?_
    have hmul : (stateProjMatrix 9).mulVec y = fun i ↦ y (Sum.inl i) := by
      ext i
      simp [stateProjMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hmul, one_pow, one_mul, l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (y (Sum.inr i)))]
  have hT_pos : 0 < sdOpNormT (n := 9) l2VecNorm l2VecNorm :=
    sdOpNormT_pos (n := 9) IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
  have hQC_le : inducedOpNorm l2VecNorm ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
      (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) ≤ 1 :=
    row2_QC_le
  have hRT_le : inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9) ≤ 1 :=
    row2_RT_le
  have hR1_le : inducedOpNorm l2VecNorm (R - 1) ≤ 1 :=
    row2_R1_le
  have huTv_val : ∑ i : Fin 9, u i * v (Sum.inl i) = 9 / 2 := by
    simp [u, v, Finset.sum_const, nsmul_eq_mul]; norm_num
  have huTv_pos : 0 < ∑ i : Fin 9, u i * v (Sum.inl i) := by rw [huTv_val]; norm_num
  have hQC_nn : 0 ≤ inducedOpNorm l2VecNorm ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
      (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) :=
    inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm _
  have hRT_nn : 0 ≤ inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9) :=
    inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm _
  have hR1_nn : 0 ≤ inducedOpNorm l2VecNorm (R - 1) :=
    inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm _
  have hQC_sq : (inducedOpNorm l2VecNorm ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
      (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ hQC_nn hQC_le 2).trans_eq (one_pow 2)
  have hRT_sq : (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9)) ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ hRT_nn hRT_le 2).trans_eq (one_pow 2)
  have hR1_sq : (inducedOpNorm l2VecNorm (R - 1)) ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ hR1_nn hR1_le 2).trans_eq (one_pow 2)
  have h1mR_val : (1 - σ_R ^ 2 : ℝ) = 3 / 4 := by dsimp [σ_R]; norm_num
  have h1mC_val : (1 - σ_C ^ 2 : ℝ) = 11 / 36 := by dsimp [σ_C]; norm_num
  have hc1_val : sdConst1 1 1 u v = 1 / 9 := by rw [sdConst1_def, huTv_val]; norm_num
  have hc2_val : sdConst2 1 u v = 4 / 9 := by rw [sdConst2_def, huTv_val]; simp [u]; norm_num
  have hc4_val : sdConst4 1 σ_R 1 l2VecNorm v = 6 := by
    rw [sdConst4_def, hv_inl_norm]; dsimp [σ_R]; norm_num
  have hc5_val : sdConst5 1 σ_R 1 l2VecNorm v = 2 / 3 := by
    rw [sdConst5_def, hv_inl_norm]; dsimp [σ_R]; norm_num
  have hc6_le : sdConst6 σ_R 1 (l2VecNorm : (Fin 9 → ℝ) → ℝ) l2VecNorm ≤ 4 / 3 := by
    rw [sdConst6_def]
    have hsq : (sdOpNormT (n := 9) l2VecNorm l2VecNorm) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hT_pos.le hT_le1 2).trans_eq (one_pow 2)
    have h4 : 4 * σ_R ^ 2 * 1 / (1 - σ_R ^ 2) = 4 / 3 := by dsimp [σ_R]; norm_num
    calc
      4 * σ_R ^ 2 * 1 * (sdOpNormT (n := 9) l2VecNorm l2VecNorm) ^ 2 / (1 - σ_R ^ 2)
          = (4 * σ_R ^ 2 * 1 / (1 - σ_R ^ 2)) *
              (sdOpNormT (n := 9) l2VecNorm l2VecNorm) ^ 2 := by ring
      _ ≤ (4 / 3) * 1 := by rw [h4]; gcongr
      _ = 4 / 3 := mul_one _
  have hc8_le : sdConst8 1 σ_C 1 R v ≤ 1944 / 11 := by
    rw [sdConst8_def, hv_l2_sq, h1mC_val]
    have hmul : (inducedOpNorm l2VecNorm _) ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9)) ^ 2 ≤ 1 :=
      (mul_le_mul hQC_sq hRT_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    nlinarith
  have hc9_le : sdConst9 1 σ_C 1 R v ≤ 432 / 11 := by
    rw [sdConst9_def, Nat.cast_ofNat, hv_l2_sq, h1mC_val]
    have hbr_nn : 0 ≤ 3 * (1 : ℝ) ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 +
        6 * 1 ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9)) ^ 2 *
          (9 / 2) / 9 := by positivity
    have hbr_le : 3 * (1 : ℝ) ^ 2 * (inducedOpNorm l2VecNorm (R - 1)) ^ 2 +
        6 * 1 ^ 2 * (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9)) ^ 2 *
          (9 / 2) / 9 ≤ 6 := by linarith
    calc
      2 * 1 ^ 2 * (inducedOpNorm l2VecNorm _) ^ 2 / (11 / 36) * _
          ≤ 2 * 1 ^ 2 * 1 / (11 / 36) * 6 := by gcongr
      _ = 432 / 11 := by norm_num
  have hc10_le : sdConst10 1 σ_C 1 R v ≤ 216 / 11 := by
    rw [sdConst10_def, h1mC_val]
    have hmul : (inducedOpNorm l2VecNorm _) ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9)) ^ 2 ≤ 1 :=
      (mul_le_mul hQC_sq hRT_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    nlinarith
  have hQC_pos : 0 < inducedOpNorm l2VecNorm
      ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) := by
    let e2 : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    have he2_pos : 0 < l2VecNorm e2 := IsVectorNorm.l2VecNorm.pos_of_ne_zero fun h0 ↦ by
      have hv0 := congrFun h0 (Sum.inl 0); simp [e2] at hv0
    have hQe2 : (((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec e2) = e2 := by
      ext a
      cases a with
      | inl i =>
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.one_apply, v, e2,
          Fintype.sum_sum_type, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      | inr i =>
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.one_apply, v, e2,
          Fintype.sum_sum_type, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        norm_num
    have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
      ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) e2
    rw [hQe2] at hle
    change 0 < inducedOpNorm₂ l2VecNorm l2VecNorm
      ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
        (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))
    by_contra! h0; rw [le_antisymm h0 hQC_nn, zero_mul] at hle; linarith
  have hRT_pos : 0 < inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9) := by
    let e1 : Fin 9 ⊕ Fin 9 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have hmul : (R * stateProjMatrix 9).mulVec e1 = fun _ : Fin 9 ↦ 1 := by
      ext i
      simp [R, e1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
    have he1_norm : l2VecNorm e1 = 3 := by
      have hsq : (l2VecNorm e1) ^ 2 = 3 ^ 2 := by
        rw [l2VecNorm_sq, Fintype.sum_sum_type]
        simp only [e1, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
      nlinarith [l2VecNorm_nonneg e1]
    have h1_norm : l2VecNorm (fun _ : Fin 9 ↦ (1 : ℝ)) = 3 := by
      have hsq : (l2VecNorm (fun _ : Fin 9 ↦ (1 : ℝ))) ^ 2 = 3 ^ 2 := by
        rw [l2VecNorm_sq]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      nlinarith [l2VecNorm_nonneg (fun _ : Fin 9 ↦ (1 : ℝ))]
    have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
      (R * stateProjMatrix 9) e1
    rw [hmul, he1_norm, h1_norm] at hle
    by_contra! h0; rw [le_antisymm h0 hRT_nn, zero_mul] at hle; linarith
  have hc10_pos : 0 < sdConst10 1 σ_C 1 R v := by
    rw [sdConst10_def, Nat.cast_ofNat, h1mC_val]; positivity
  have hc6_pos : 0 < sdConst6 σ_R 1 (l2VecNorm : (Fin 9 → ℝ) → ℝ) l2VecNorm := by
    rw [sdConst6_def, h1mR_val]; positivity
  have hc8_nn : 0 ≤ sdConst8 1 σ_C 1 R v := by
    simp only [sdConst8_def, h1mC_val]; positivity
  have hc9_pos : 0 < sdConst9 1 σ_C 1 R v := by
    rw [sdConst9_def, Nat.cast_ofNat, hv_l2_sq, h1mC_val]; positivity
  have hd2_pos : 0 < sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v := by
    rw [sdStepBoundD2_def, Nat.cast_ofNat, hc1_val, hc2_val, hc4_val, huTv_val,
      h1mR_val, h1mC_val]
    positivity
  have hd1_le : sdStepBoundD1 1 1 σ_R σ_C 1 1 R l2VecNorm l2VecNorm u v ≤ 27 := by
    rw [sdStepBoundD1_def, hc1_val]
    have hc6_nn := hc6_pos.le
    have hmul : sdConst6 σ_R 1 (l2VecNorm : (Fin 9 → ℝ) → ℝ) l2VecNorm *
        sdConst8 1 σ_C 1 R v ≤ (4 / 3) * (1944 / 11) := by gcongr
    linarith
  have hd2_le : sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v ≤ 163 := by
    rw [sdStepBoundD2_def, Nat.cast_ofNat, hc1_val, hc2_val, hc4_val, huTv_val]
    have h1mR_half : (1 - σ_R ^ 2) / 2 = 3 / 8 := by rw [h1mR_val]; norm_num
    have h1mC_half : (1 - σ_C ^ 2) / 2 = 11 / 72 := by rw [h1mC_val]; norm_num
    rw [h1mR_half, h1mC_half]
    have hc6_nn := hc6_pos.le
    have hc9_nn := hc9_pos.le
    have ht1 : (4 / 9 : ℝ) * 6 * sdConst9 1 σ_C 1 R v ≤ (4 / 9) * 6 * (432 / 11) := by gcongr
    have ht2 : (3 / 8 : ℝ) * (4 / 9) * sdConst8 1 σ_C 1 R v ≤
        (3 / 8) * (4 / 9) * (1944 / 11) := by gcongr
    have ht4 : (9 / 2 : ℝ) * 1 * sdConst6 σ_R 1 (l2VecNorm : (Fin 9 → ℝ) → ℝ) l2VecNorm *
        sdConst9 1 σ_C 1 R v / 9 ≤
        (9 / 2) * 1 * (4 / 3) * (432 / 11) / 9 := by gcongr
    linarith
  have hd3_val : sdStepBoundD3 1 σ_R σ_C u v = 11 / 1728 := by
    rw [sdStepBoundD3_def, Nat.cast_ofNat, huTv_val, h1mR_val, h1mC_val]; norm_num
  have hη_eff : effStepSize η u v < 1 / ((1 : ℝ) + 1) := by
    rw [effStepSize_def, Nat.cast_ofNat, huTv_val]; dsimp [η]; norm_num
  have hηR : 6 * sdConst5 1 σ_R 1 l2VecNorm v * η ^ 2 < 1 - σ_R ^ 2 := by
    rw [hc5_val, h1mR_val]; dsimp [η]; norm_num
  have hηC : 6 * sdConst10 1 σ_C 1 R v * η ^ 2 < 1 - σ_C ^ 2 := by
    have h1 : 6 * sdConst10 1 σ_C 1 R v * η ^ 2 ≤ 6 * (216 / 11) * (1 / 1000) ^ 2 := by
      dsimp [η]; gcongr
    rw [h1mC_val]; linarith
  have hηPoly : sdStepBoundD1 1 1 σ_R σ_C 1 1 R l2VecNorm l2VecNorm u v * η ^ 4 +
      sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v * η ^ 2 <
      sdStepBoundD3 1 σ_R σ_C u v := by
    have hlt1 : sdStepBoundD1 1 1 σ_R σ_C 1 1 R l2VecNorm l2VecNorm u v * η ^ 4 +
        sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v * η ^ 2 ≤
        27 * (1 / 1000) ^ 4 + 163 * (1 / 1000) ^ 2 := by dsimp [η]; gcongr
    rw [hd3_val]; linarith
  obtain ⟨hη_sb, hη_465⟩ := lt_sdStepBound_of_poly zero_lt_one zero_lt_one (by norm_num [σ_R])
    (by norm_num [σ_R]) (by norm_num [σ_C]) (by norm_num [σ_C]) zero_le_one R
    (l2VecNorm : (Fin 9 → ℝ) → ℝ) (l2VecNorm : (Fin 9 ⊕ Fin 9 → ℝ) → ℝ) u v huTv_pos
    hη_eff (by rw [hc5_val]; norm_num) hc10_pos hd2_pos hηR hηC hηPoly
  refine ⟨hCost0, hValid, hRoot, fun _ ↦ zero_le_one,
    fun j ↦ by simp [Finset.sum_const, nsmul_eq_mul],
    by simp [Finset.sum_const, nsmul_eq_mul],
    fun a ↦ by cases a <;> norm_num [v], fun a ↦ ?_,
    by simp [Finset.sum_const, nsmul_eq_mul]; norm_num, huTv_pos,
    IsVectorNorm.l2VecNorm, IsVectorNorm.l2VecNorm, hcontrR, hcontrC, hproj,
    fun _ ↦ zero_lt_one, by norm_num [η], by norm_num [η], hη_eff, hη_465, hη_sb, ?_⟩
  · cases a with
    | inl i => simp [Matrix.diagonal_apply]; norm_num
    | inr i => simp [Matrix.diagonal_apply]; norm_num
  · intro hCost
    have hθ_pos : ∀ i : Fin 9, 0 < θ i := fun _ ↦ zero_lt_one
    have _ := isProbabilityMeasure_noiseHorizonMeasure (p := 1) hθ_pos 1
    have hV00 : ∫ ξ : Fin 2 → StepVec 9 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 0 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 0 := by
      have h0 (ξ : Fin 2 → StepVec 9 1) : sdLyapVec hCost R Ctilde α β η 0 0 0
          l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 0 = 0 := by
        rw [sdLyapVec_def, ridgeCost_zero_optimalPoint hCost]
        simp [sdPushPullTraj_zero, weightedAvgX_def]
      simp_rw [h0, integral_zero]
    have hV01 : ∫ ξ : Fin 2 → StepVec 9 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 1 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 0 := by
      have h0 (ξ : Fin 2 → StepVec 9 1) : sdLyapVec hCost R Ctilde α β η 0 0 0
          l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 1 = 0 := by
        rw [sdLyapVec_def]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sdPushPullTraj_zero,
          weightedAvgX_def]
        simp [inducedMatNorm_def, l2VecNorm_def]
      simp_rw [h0, integral_zero]
    have hV02 : ∫ ξ : Fin 2 → StepVec 9 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 2 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 17 :=
      row2_V02 hCost
    have hV12 : ∫ ξ : Fin 2 → StepVec 9 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 1 2 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 38 - 2 * η + η ^ 2 :=
      row2_V12 hCost
    have hrhs_le :
        ((sdTransitionMatrix 1 1 η σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v).mulVec
          (fun j ↦ ∫ ξ, sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
            (extendHorizonNoise ξ) 0 j ∂(noiseHorizonMeasure (p := 1) θ 1))) 2 +
          sdConst11Paper 9 1 σ_C 1 R v * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 ≤
        (61 / 72 + (216 / 11) * η ^ 2) * 17 + 216 / 11 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hV00, hV01, hV02, mul_zero, mul_zero, zero_add, zero_add]
      have hA22 : sdTransitionMatrix 1 1 η σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v 2 2 =
          61 / 72 + sdConst10 1 σ_C 1 R v * η ^ 2 := by
        simp [sdTransitionMatrix_def]; dsimp only [σ_C]; norm_num
      have hc11_le : sdConst11Paper 9 1 σ_C 1 R v ≤ 216 / 11 := by
        rw [sdConst11Paper_def, Nat.cast_one, Nat.cast_ofNat, hv_l2_sq, h1mC_val]
        calc
          12 * 1 ^ 2 * 1 *
              (inducedOpNorm l2VecNorm ((1 : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℝ) -
                (1 / (9 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 *
              (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 9)) ^ 2 *
              (9 / 2) / ((11 / 36) * 9)
              ≤ 12 * 1 ^ 2 * 1 * 1 * 1 * (9 / 2) / ((11 / 36) * 9) := by gcongr
          _ = 216 / 11 := by norm_num
      have hθbar : Finset.univ.sup' Finset.univ_nonempty θ = 1 := by simp [θ]
      rw [hA22, hθbar, one_pow, mul_one]
      have hA22_le : 61 / 72 + sdConst10 1 σ_C 1 R v * η ^ 2 ≤ 61 / 72 + (216 / 11) * η ^ 2 := by
        gcongr
      exact add_le_add (mul_le_mul_of_nonneg_right hA22_le (by norm_num)) hc11_le
    have hlt : (61 / 72 + (216 / 11) * η ^ 2) * 17 + 216 / 11 < 38 - 2 * η + η ^ 2 := by
      dsimp [η]; norm_num
    rw [hV12]
    exact ⟨lt_of_le_of_lt hrhs_le hlt, not_le_of_gt (lt_of_le_of_lt hrhs_le hlt)⟩

end Row2Counterexample

end Papers.arxiv_2107_04370
