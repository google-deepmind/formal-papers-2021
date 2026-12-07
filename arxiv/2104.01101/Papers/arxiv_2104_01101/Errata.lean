module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Edgar Solomonik, "Fast and
   Accurate Randomized Algorithms for Low-rank Tensor Decompositions", arXiv:2104.01101,
   https://arxiv.org/abs/2104.01101. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2104_01101.SketchingDefs

/-!
# Coupon-Collector Lower Bounds for Kronecker Leverage-Score Sampling

This module formalizes genuine Kronecker-product counterexamples (`N = 3`, `N - 1 = 2` factors,
`s = R + 1 > R ≥ 2`) establishing the necessity of the logarithmic `log(R^{N-1})` coupon-collector
factor in Kronecker leverage-score sketching and sketched least squares for Linjian Ma and Edgar
Solomonik, *Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions*
(`arXiv:2104.01101v2`), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2104_01101.errataFactor`, `Papers.arxiv_2104_01101.errataKronP`,
  `Papers.arxiv_2104_01101.errataActiveRows`: orthonormal factor `A^{(k)} ∈ ℝ^{(R+1) × R}` and
  Kronecker product `P = A^{(1)} ⊗ A^{(2)} ∈ ℝ^{(R+1)^2 × R^2}` with `R^2` active basis rows.
- `Papers.arxiv_2104_01101.probReal_all_errataActiveRows_sampled_le`: Cantelli second-moment
  upper bound `1 / (1 + R^2 * (1 - 1 / R^2)^m)` on full active-row coverage.
- `Papers.arxiv_2104_01101.errata_not_isAccurateSketchingMatrix_without_log`,
  `Papers.arxiv_2104_01101.errata_leverage_unconstrained_ls_fails_without_log`,
  `Papers.arxiv_2104_01101.errata_leverage_rank_constrained_ls_fails_without_log`: rigorous
  counterexamples for any linear-in-`R^{N-1}` sample-size bound at fixed `ε = δ = 1 / 2`.

## Source correspondence
- `` (Lemma A.10 of `arXiv:2104.01101v2`):
  `errata_not_isAccurateSketchingMatrix_without_log`.
- `` (Theorem A.11 of `arXiv:2104.01101v2`):
  `errata_leverage_unconstrained_ls_fails_without_log`.
- `` (Theorem 4.2 of `arXiv:2104.01101v2`):
  `errata_leverage_rank_constrained_ls_fails_without_log`.

## Formalization Notes
In `arXiv:2104.01101v2`, the proof of Lemma A.10 (``) combines
`m = Õ(R^{N-1})` (hiding `log(R^{N-1} / δ)`) with `m = O(R^{N-1} / (ε^2 δ))` and simplifies the
sum to `O(R^{N-1} / (ε^2 δ))`, propagating to Theorem A.11 (``) and
Theorem 4.2 (``). Omitting `log(R^{N-1})` creates a statement discrepancy
as `R^{N-1} → ∞` at fixed `ε, δ ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Genuine Kronecker-Product Carrier (`N = 3`, `s = R + 1 > R`) -/

/-- Tall `(R + 1) × R` factor matrix embedding `ℝ^R` into the first `R` coordinates of `ℝ^{R+1}`,
with orthonormal columns and strictly rectangular dimensions `s = R + 1 > R`. -/
def errataFactor (R : ℕ) : Matrix (Fin (R + 1)) (Fin R) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
theorem errataFactor_def (R : ℕ) :
    errataFactor R = Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 := by rfl
@[simp, grind =] theorem errataFactor_apply (R : ℕ) (i : Fin (R + 1)) (j : Fin R) :
    errataFactor R i j = if i.1 = j.1 then 1 else 0 := by rfl

/-- `errataFactor R` has orthonormal columns for every `R : ℕ`. -/
theorem isOrthonormalCols_errataFactor (R : ℕ) : (errataFactor R).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, errataFactor_apply,
    show ∀ (i : Fin (R + 1)) (j : Fin R), (i.1 = j.1) ↔ i = Fin.castSucc j from
      fun i j ↦ by rw [Fin.ext_iff, Fin.val_castSucc]]
  rw [Finset.sum_eq_single_of_mem (Fin.castSucc j₁) (Finset.mem_univ _) fun b _ hb ↦ by
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hb, zero_mul]]
  simp [(Fin.castSucc_injective R).eq_iff]

/-- Two-factor Kronecker product `P = A^{(1)} ⊗ A^{(2)} ∈ ℝ^{(R+1)^2 × R^2}` (`N = 3`,
`d = N - 1 = 2`) with both mode factors equal to `errataFactor R`. -/
def errataKronP (R : ℕ) : Matrix (Fin ((R + 1) ^ 2)) (Fin (R ^ 2)) ℝ :=
  (kronChainMatrix (fun _ : Fin 2 ↦ errataFactor R)).submatrix
    (Fin.cast (by simp [sq])) (Fin.cast (by simp [sq]))
theorem errataKronP_def (R : ℕ) :
    errataKronP R = (kronChainMatrix (fun _ : Fin 2 ↦ errataFactor R)).submatrix
      (Fin.cast (by simp [sq])) (Fin.cast (by simp [sq])) := by rfl
theorem errataKronP_apply (R : ℕ) (i : Fin ((R + 1) ^ 2)) (c : Fin (R ^ 2)) :
    errataKronP R i c = kronChainMatrix (fun _ : Fin 2 ↦ errataFactor R)
      (Fin.cast (by simp [sq]) i) (Fin.cast (by simp [sq]) c) := by rfl

private def errataRowEquiv (R : ℕ) : (Fin 2 → Fin (R + 1)) ≃ Fin ((R + 1) ^ 2) :=
  (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ R + 1)).trans (finCongr (by simp [sq]))
private def errataColEquiv (R : ℕ) : (Fin 2 → Fin R) ≃ Fin (R ^ 2) :=
  (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ R)).trans (finCongr (by simp [sq]))

/-- Row index in `Fin ((R + 1) ^ 2)` corresponding to active Kronecker column `c : Fin (R ^ 2)`
under `Matrix.colMajorEquiv`. -/
def errataActiveRow (R : ℕ) (c : Fin (R ^ 2)) : Fin ((R + 1) ^ 2) :=
  errataRowEquiv R (fun k : Fin 2 ↦ Fin.castSucc ((errataColEquiv R).symm c k))
theorem errataActiveRow_def (R : ℕ) (c : Fin (R ^ 2)) :
    errataActiveRow R c = (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ R + 1)).trans
      (finCongr (by simp [sq])) (fun k : Fin 2 ↦ Fin.castSucc
        (((Matrix.colMajorEquiv fun _ : Fin 2 ↦ R).trans (finCongr (by simp [sq]))).symm c k)) :=
  by rfl
/-- `errataActiveRow R` maps distinct columns to distinct rows of `errataKronP R`. -/
theorem errataActiveRow_injective (R : ℕ) : Function.Injective (errataActiveRow R) := fun _ _ h ↦
  (errataColEquiv R).symm.injective <| funext fun k ↦
    Fin.castSucc_injective R (congrFun ((errataRowEquiv R).injective h) k)

/-- Exact `R^2`-element set of nonzero rows of `errataKronP R`. -/
def errataActiveRows (R : ℕ) : Finset (Fin ((R + 1) ^ 2)) := Finset.univ.image (errataActiveRow R)
theorem errataActiveRows_def (R : ℕ) :
    errataActiveRows R = Finset.univ.image (errataActiveRow R) := by rfl
@[simp, grind =] theorem mem_errataActiveRows_iff {R : ℕ} {i : Fin ((R + 1) ^ 2)} :
    i ∈ errataActiveRows R ↔ ∃ c : Fin (R ^ 2), errataActiveRow R c = i := by
  simp [errataActiveRows_def]
@[simp] theorem card_errataActiveRows (R : ℕ) : (errataActiveRows R).card = R ^ 2 := by
  rw [errataActiveRows_def, Finset.card_image_of_injective _ (errataActiveRow_injective R),
    Finset.card_univ, Fintype.card_fin]

/-- Exact indicator entry formula for `errataKronP R`: entry `(i, c)` equals `1` if
`i = errataActiveRow R c` and `0` otherwise. -/
@[simp, grind =] theorem errataKronP_eq_ite (R : ℕ) (i : Fin ((R + 1) ^ 2)) (c : Fin (R ^ 2)) :
    errataKronP R i c = if i = errataActiveRow R c then 1 else 0 := by
  rw [errataKronP_apply, kronChainMatrix_apply]
  change (∏ k : Fin 2, errataFactor R ((errataRowEquiv R).symm i k)
      ((errataColEquiv R).symm c k)) = if i = errataActiveRow R c then 1 else 0
  have hiff : (i = errataActiveRow R c) ↔
      ∀ k : Fin 2, ((errataRowEquiv R).symm i k).1 = ((errataColEquiv R).symm c k).1 := by
    rw [errataActiveRow, ← (errataRowEquiv R).symm_apply_eq, funext_iff]
    exact forall_congr' fun k ↦ by rw [Fin.ext_iff, Fin.val_castSucc]
  by_cases hi : i = errataActiveRow R c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    exact Finset.prod_eq_one fun k _ ↦ by simp [errataFactor_apply, hiff.mp hi k]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    have hnot : ¬ ∀ k, ((errataRowEquiv R).symm i k).1 = ((errataColEquiv R).symm c k).1 :=
      fun hall ↦ hi (hiff.mpr hall)
    push Not at hnot; obtain ⟨k, hk⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [errataFactor_apply, hk])

/-- `errataKronP R` has orthonormal columns. -/
theorem isOrthonormalCols_errataKronP (R : ℕ) : (errataKronP R).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext c₁ c₂; rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.transpose_apply, errataKronP_eq_ite]
  rw [Finset.sum_eq_single_of_mem (errataActiveRow R c₁) (Finset.mem_univ _) fun b _ hb ↦ by
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hb, zero_mul]]
  simp [(errataActiveRow_injective R).eq_iff]
/-- Hermitian Gram identity `(errataKronP R)ᴴ * errataKronP R = 1`. -/
theorem conjTranspose_mul_errataKronP (R : ℕ) : (errataKronP R)ᴴ * errataKronP R = 1 := by
  rw [show (errataKronP R)ᴴ = (errataKronP R)ᵀ by
    ext c i; rw [Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply]]
  exact Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_errataKronP R)
/-- `errataKronP R` has full column rank (`Function.Injective (errataKronP R).mulVec`). -/
theorem mulVec_injective_errataKronP (R : ℕ) : Function.Injective (errataKronP R).mulVec :=
  (isOrthonormalCols_errataKronP R).mulVec_injective
/-- Nonemptiness of `Fin (R ^ 2)` whenever `2 ≤ R`. -/
theorem fin_sq_nonempty_of_two_le {R : ℕ} (hR : 2 ≤ R) : Nonempty (Fin (R ^ 2)) :=
  ⟨⟨0, pow_pos (by omega) 2⟩⟩
/-- Every active row `errataActiveRow R c` has leverage score `1` and sampling probability
`1 / R^2`. -/
theorem leverageSamplingProb_errataKronP_active (R : ℕ) (c : Fin (R ^ 2)) :
    colSpaceLeverageScore (errataKronP R) (errataActiveRow R c) = 1 ∧
      leverageSamplingProb (errataKronP R) (errataActiveRow R c) = 1 / ((R ^ 2 : ℕ) : ℝ) := by
  have hlev : colSpaceLeverageScore (errataKronP R) (errataActiveRow R c) = 1 := by
    rw [colSpaceLeverageScore_eq_sum_sq (isOrthonormalCols_errataKronP R) rfl]
    simp_rw [errataKronP_eq_ite, (errataActiveRow_injective R).eq_iff]
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) fun b _ hb ↦ by simp [hb.symm]]; simp
  exact ⟨hlev, by rw [leverageSamplingProb_fin, hlev]⟩
/-- Every inactive row `i ∉ errataActiveRows R` of `errataKronP R` is identically zero and has
leverage-score sampling probability `0`. -/
theorem leverageSamplingProb_errataKronP_of_notMem {R : ℕ} {i : Fin ((R + 1) ^ 2)}
    (hi : i ∉ errataActiveRows R) :
    (∀ c : Fin (R ^ 2), errataKronP R i c = 0) ∧ leverageSamplingProb (errataKronP R) i = 0 := by
  have hzero : ∀ c : Fin (R ^ 2), errataKronP R i c = 0 := fun c ↦ by
    rw [errataKronP_eq_ite]
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (mem_errataActiveRows_iff.mpr ⟨c, heq.symm⟩) hi
  refine ⟨hzero, ?_⟩
  rw [leverageSamplingProb_fin, colSpaceLeverageScore_eq_sum_sq (isOrthonormalCols_errataKronP R)
    rfl, Finset.sum_eq_zero fun c _ ↦ by rw [hzero c, zero_pow two_ne_zero], zero_div]

/-! ### 2. Coupon-Collector Upper Bound on Full Active-Row Coverage -/

private theorem measureReal_eq_sum_singletons {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω)
    [DecidablePred (· ∈ A)] : μ.real A = ∑ ω : Ω, if ω ∈ A then μ.real {ω} else 0 := by
  let s : Finset Ω := Finset.univ.filter (· ∈ A)
  have hs : (⋃ ω ∈ s, ({ω} : Set Ω)) = A := by ext ω; simp [s]
  nth_rw 1 [← hs]; rw [measureReal_biUnion_finset
    (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_filter (· ∈ A) (fun ω ↦ μ.real {ω})
private theorem leverageProduct_pi_real {R : ℕ} [Nonempty (Fin (R ^ 2))] (m : ℕ)
    (S : Set (Fin ((R + 1) ^ 2))) :
    (Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m).real
      (Set.univ.pi fun _ : Fin m ↦ S) =
      ((Matrix.leverageScorePMF (conjTranspose_mul_errataKronP R)).toMeasure.real S) ^ m := by
  rw [Measure.real, Matrix.leverageScoreProductMeasure_def, Measure.pi_pi]
  simp [Measure.real, ENNReal.toReal_pow]
private theorem leveragePMF_singleton_active {R : ℕ} [Nonempty (Fin (R ^ 2))] (c : Fin (R ^ 2)) :
    (Matrix.leverageScorePMF (conjTranspose_mul_errataKronP R)).toMeasure.real
      {errataActiveRow R c} = 1 / ((R ^ 2 : ℕ) : ℝ) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← leverageSamplingProb_eq_leverageScorePMF_toReal (conjTranspose_mul_errataKronP R) rfl]
  exact (leverageSamplingProb_errataKronP_active R c).2
private theorem probReal_miss_single {R : ℕ} [Nonempty (Fin (R ^ 2))] (m : ℕ) (c : Fin (R ^ 2)) :
    (Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m).real
      {ω : Fin m → Fin ((R + 1) ^ 2) | ∀ t : Fin m, ω t ≠ errataActiveRow R c} =
      (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m := by
  have hset : {ω : Fin m → Fin ((R + 1) ^ 2) | ∀ t : Fin m, ω t ≠ errataActiveRow R c} =
      Set.univ.pi fun _ : Fin m ↦ ({errataActiveRow R c} : Set _)ᶜ := by ext ω; simp
  rw [hset, leverageProduct_pi_real m, measureReal_compl (measurableSet_singleton _),
    probReal_univ, leveragePMF_singleton_active c]
private theorem probReal_miss_pair_le {R : ℕ} [Nonempty (Fin (R ^ 2))] (hR : 2 ≤ R) (m : ℕ)
    (c₁ c₂ : Fin (R ^ 2)) :
    (Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m).real
      ({ω : Fin m → Fin ((R + 1) ^ 2) | ∀ t : Fin m, ω t ≠ errataActiveRow R c₁} ∩
        {ω : Fin m → Fin ((R + 1) ^ 2) | ∀ t : Fin m, ω t ≠ errataActiveRow R c₂}) ≤
      (if c₁ = c₂ then (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m else 0) +
        (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m * (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m := by
  have hD4 : (4 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ R ^ 2 by nlinarith)
  by_cases hcc : c₁ = c₂
  · subst hcc; rw [Set.inter_self, probReal_miss_single m c₁,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    nlinarith [sq_nonneg ((1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcc, zero_add]
    have hset : ({ω : Fin m → Fin ((R + 1) ^ 2) | ∀ t : Fin m, ω t ≠ errataActiveRow R c₁} ∩
        {ω : Fin m → Fin ((R + 1) ^ 2) | ∀ t : Fin m, ω t ≠ errataActiveRow R c₂}) =
        Set.univ.pi fun _ : Fin m ↦
          (({errataActiveRow R c₁} ∪ {errataActiveRow R c₂}) : Set _)ᶜ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_pi, Set.mem_univ,
        forall_const, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or, forall_and]
    rw [hset, leverageProduct_pi_real m,
      measureReal_compl ((measurableSet_singleton _).union (measurableSet_singleton _)),
      probReal_univ, measureReal_union (Set.disjoint_singleton.mpr fun heq ↦
        hcc (errataActiveRow_injective R heq)) (measurableSet_singleton _),
      leveragePMF_singleton_active c₁, leveragePMF_singleton_active c₂]
    have hbase : 1 - (1 / ((R ^ 2 : ℕ) : ℝ) + 1 / ((R ^ 2 : ℕ) : ℝ)) ≤
        (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ 2 := by nlinarith [sq_nonneg (1 / ((R ^ 2 : ℕ) : ℝ))]
    have hnn : 0 ≤ 1 - (1 / ((R ^ 2 : ℕ) : ℝ) + 1 / ((R ^ 2 : ℕ) : ℝ)) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hD4]
    exact (pow_le_pow_left₀ hnn hbase m).trans_eq (by rw [sq, mul_pow])

/-- Coupon-collector Cantelli bound: for `2 ≤ R` and any sample count `m`, the probability under
`Matrix.leverageScoreProductMeasure` that all `R^2` active rows of `errataKronP R` are sampled at
least once is at most `1 / (1 + R^2 * (1 - 1 / R^2)^m)`. -/
theorem probReal_all_errataActiveRows_sampled_le {R : ℕ} [Nonempty (Fin (R ^ 2))] (hR : 2 ≤ R)
    (m : ℕ) :
    (Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m).real
      {ω : Fin m → Fin ((R + 1) ^ 2) |
        ∀ c : Fin (R ^ 2), ∃ t : Fin m, ω t = errataActiveRow R c} ≤
      1 / (1 + ((R ^ 2 : ℕ) : ℝ) * (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m) := by
  classical
  let μ := Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m
  let Ω := Fin m → Fin ((R + 1) ^ 2)
  let E : Fin (R ^ 2) → Set Ω := fun c ↦ {ω | ∀ t : Fin m, ω t ≠ errataActiveRow R c}
  let A_hit : Set Ω := {ω | ∀ c : Fin (R ^ 2), ∃ t : Fin m, ω t = errataActiveRow R c}
  let W : Ω → ℝ := fun ω ↦ ∑ c : Fin (R ^ 2), if ω ∈ E c then 1 else 0
  let q : ℝ := (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m; let M : ℝ := ((R ^ 2 : ℕ) : ℝ) * q
  have hD4 : (4 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ R ^ 2 by nlinarith)
  have hq_nn : 0 ≤ q := pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) m
  have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hq_nn
  have hsum_one : ∑ ω : Ω, μ.real {ω} = 1 := by
    have hu := measureReal_eq_sum_singletons μ Set.univ
    simp only [probReal_univ, Set.mem_univ, ↓reduceIte] at hu; exact hu.symm
  have hEW : ∑ ω : Ω, μ.real {ω} * W ω = M := by
    simp_rw [W, Finset.mul_sum]; rw [Finset.sum_comm]
    have hc (c : Fin (R ^ 2)) : (∑ ω : Ω, μ.real {ω} * (if ω ∈ E c then (1 : ℝ) else 0)) = q := by
      dsimp only [q]; rw [← probReal_miss_single m c, measureReal_eq_sum_singletons μ (E c)]
      exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
    simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hEW2 : ∑ ω : Ω, μ.real {ω} * W ω ^ 2 ≤ M + M ^ 2 := by
    have hsq : ∀ ω : Ω, μ.real {ω} * W ω ^ 2 = ∑ c₁ : Fin (R ^ 2), ∑ c₂ : Fin (R ^ 2),
        if ω ∈ E c₁ ∩ E c₂ then μ.real {ω} else 0 := fun ω ↦ by
      rw [show W ω ^ 2 = (∑ c₁ : Fin (R ^ 2), if ω ∈ E c₁ then (1 : ℝ) else 0) *
          (∑ c₂ : Fin (R ^ 2), if ω ∈ E c₂ then (1 : ℝ) else 0) from sq (W ω), Finset.sum_mul]
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₁ _ ↦
        Finset.sum_congr rfl fun c₂ _ ↦ ?_
      by_cases h1 : ω ∈ E c₁ <;> by_cases h2 : ω ∈ E c₂ <;> simp [Set.mem_inter_iff, h1, h2]
    simp_rw [hsq]; rw [Finset.sum_comm, show (∑ c₁ : Fin (R ^ 2), ∑ ω : Ω, ∑ c₂ : Fin (R ^ 2),
        if ω ∈ E c₁ ∩ E c₂ then μ.real {ω} else 0) =
        ∑ c₁ : Fin (R ^ 2), ∑ c₂ : Fin (R ^ 2), μ.real (E c₁ ∩ E c₂) from
      Finset.sum_congr rfl fun c₁ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c₂ _ ↦
          (measureReal_eq_sum_singletons μ (E c₁ ∩ E c₂)).symm]
    refine (Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
      probReal_miss_pair_le hR m c₁ c₂).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [M, q]; ring
  have hW_zero : ∀ ω ∈ A_hit, W ω = 0 := fun ω hω ↦ Finset.sum_eq_zero fun c _ ↦
    ite_eq_right_iff.mpr fun hc ↦ let ⟨t, ht⟩ := hω c; absurd ht (hc t)
  have hpt : ∀ ω : Ω, (if ω ∈ A_hit then μ.real {ω} else 0) * (1 + M) ^ 2 ≤
      μ.real {ω} * (W ω - (M + 1)) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ A_hit
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, hW_zero ω hω]; ring_nf; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, zero_mul]
      exact mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hcantelli : μ.real A_hit * (1 + M) ^ 2 ≤ 1 + M := by
    calc μ.real A_hit * (1 + M) ^ 2
        = ∑ ω : Ω, (if ω ∈ A_hit then μ.real {ω} else 0) * (1 + M) ^ 2 := by
            rw [measureReal_eq_sum_singletons μ A_hit, Finset.sum_mul]
      _ ≤ ∑ ω : Ω, μ.real {ω} * (W ω - (M + 1)) ^ 2 := Finset.sum_le_sum fun ω _ ↦ hpt ω
      _ = (∑ ω : Ω, μ.real {ω} * W ω ^ 2) - 2 * (M + 1) * (∑ ω : Ω, μ.real {ω} * W ω) +
            (M + 1) ^ 2 * (∑ ω : Ω, μ.real {ω}) := by
            have hexp : ∀ ω : Ω, μ.real {ω} * (W ω - (M + 1)) ^ 2 = μ.real {ω} * W ω ^ 2 -
                2 * (M + 1) * (μ.real {ω} * W ω) + (M + 1) ^ 2 * μ.real {ω} := fun _ ↦ by ring
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ (M + M ^ 2) - 2 * (M + 1) * M + (M + 1) ^ 2 * 1 := by rw [hEW, hsum_one]; nlinarith
      _ = 1 + M := by ring
  rw [le_div_iff₀ (by linarith : 0 < 1 + M)]; nlinarith [hcantelli]
private theorem exp_neg_le_one_sub_inv_pow {D : ℝ} (hD : 2 ≤ D) (m : ℕ) :
    Real.exp (-((m : ℝ) / (D - 1))) ≤ (1 - 1 / D) ^ m := by
  have hDm1 : 0 < D - 1 := by linarith
  have hstep1 : D / (D - 1) ≤ Real.exp (1 / (D - 1)) := by
    rw [show D / (D - 1) = 1 / (D - 1) + 1 by field_simp; ring]; exact Real.add_one_le_exp _
  have hpow : (D / (D - 1)) ^ m ≤ Real.exp ((m : ℝ) / (D - 1)) :=
    (pow_le_pow_left₀ (by positivity) hstep1 m).trans_eq
      ((Real.exp_nat_mul _ m).symm.trans (by ring_nf))
  have hprod1 : (1 - 1 / D) ^ m * (D / (D - 1)) ^ m = 1 := by
    rw [← mul_pow, show (1 - 1 / D) * (D / (D - 1)) = 1 by field_simp, one_pow]
  have hprod2 : Real.exp (-((m : ℝ) / (D - 1))) * Real.exp ((m : ℝ) / (D - 1)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hu_nn : 0 ≤ (1 - 1 / D) ^ m :=
    pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) m
  have he_nn : 0 ≤ Real.exp (-((m : ℝ) / (D - 1))) := (Real.exp_pos (-((m : ℝ) / (D - 1)))).le
  nlinarith [hprod1, hprod2, mul_le_mul_of_nonneg_left hpow (mul_nonneg hu_nn he_nn)]
private theorem exists_rank_probReal_all_active_lt_one_fifth {K : ℝ} (hK : 0 < K) :
    ∃ (R : ℕ) (hR : 2 ≤ R),
      have _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR
      (1 : ℝ) ≤ K * ((R ^ 2 : ℕ) : ℝ) ∧ ∀ m : ℕ, (m : ℝ) ≤ K * ((R ^ 2 : ℕ) : ℝ) →
        (Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m).real
          {ω : Fin m → Fin ((R + 1) ^ 2) |
            ∀ c : Fin (R ^ 2), ∃ t : Fin m, ω t = errataActiveRow R c} < 1 / 5 := by
  let R : ℕ := max 2 ⌈4 * Real.exp (2 * K) + K⁻¹ + 1⌉₊; have hR2 : 2 ≤ R := le_max_left _ _
  let _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR2
  have hR_ge : 4 * Real.exp (2 * K) + K⁻¹ + 1 ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hR_le_sq : (R : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show R ≤ R ^ 2 by nlinarith)
  have hD_gt : 4 * Real.exp (2 * K) < ((R ^ 2 : ℕ) : ℝ) := by linarith [inv_nonneg.mpr hK.le]
  have hKD : (1 : ℝ) ≤ K * ((R ^ 2 : ℕ) : ℝ) := (mul_inv_cancel₀ hK.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (2 * K)]) hK.le)
  refine ⟨R, hR2, hKD, fun m hm ↦ ?_⟩
  have hD4 : (4 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ R ^ 2 by nlinarith)
  have hexp_arg : (m : ℝ) / (((R ^ 2 : ℕ) : ℝ) - 1) ≤ 2 * K := by
    rw [div_le_iff₀ (by linarith : 0 < ((R ^ 2 : ℕ) : ℝ) - 1)]
    nlinarith [hm, hK.le, show ((R ^ 2 : ℕ) : ℝ) ≤ 2 * (((R ^ 2 : ℕ) : ℝ) - 1) by linarith]
  have hexp_le : Real.exp (-(2 * K)) ≤ (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_one_sub_inv_pow (by linarith) m)
  have hM_gt : 4 < ((R ^ 2 : ℕ) : ℝ) * (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m := by
    have hprod : Real.exp (2 * K) * Real.exp (-(2 * K)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (4 : ℝ) = 4 * Real.exp (2 * K) * Real.exp (-(2 * K)) := by rw [mul_assoc, hprod, mul_one]
      _ < ((R ^ 2 : ℕ) : ℝ) * Real.exp (-(2 * K)) :=
          mul_lt_mul_of_pos_right hD_gt (Real.exp_pos _)
      _ ≤ ((R ^ 2 : ℕ) : ℝ) * (1 - 1 / ((R ^ 2 : ℕ) : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_left hexp_le (by linarith)
  exact (probReal_all_errataActiveRows_sampled_le hR2 m).trans_lt
    ((div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))

/-! ### 3. Logarithmic Coupon-Collector Lower-Bound Counterexamples -/

private theorem sketched_col_zero_of_missed {R m : ℕ} {ω : Fin m → Fin ((R + 1) ^ 2)}
    {c : Fin (R ^ 2)} (hmiss : ∀ t : Fin m, ω t ≠ errataActiveRow R c) (t : Fin m) :
    (leverageSamplingMatrix (errataKronP R) ω * errataKronP R) t c = 0 := by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [errataKronP_eq_ite]
  by_cases hi : i = errataActiveRow R c
  · subst hi; rw [leverageSamplingMatrix_apply,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm (hmiss t), zero_mul]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hi, mul_zero]

/-- Logarithmic coupon-collector lower bound for Kronecker leverage-score sketching accuracy: for
every sketch-size constant `C > 0`, there exists `R ≥ 2` (`s = R + 1 > R`) such that on the
two-factor Kronecker product `P = errataKronP R = A^{(1)} ⊗ A^{(2)} ∈ ℝ^{(R+1)^2 × R^2}` at
`ε = 1 / 2` and `δ = 1 / 2`, no sketch size `m ≤ C * (R^2 / (ε^2 * δ))` yields a
`(1 / 2, δ, ε)`-accurate leverage-score sampling matrix. -/
theorem errata_not_isAccurateSketchingMatrix_without_log {C : ℝ} (hC : 0 < C) :
    ∃ (R : ℕ) (hR : 2 ≤ R),
      have _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR
      let ε : ℝ := 1 / 2; let δ : ℝ := 1 / 2
      (errataFactor R).IsOrthonormalCols ∧ (errataKronP R).IsOrthonormalCols ∧
      Function.Injective (errataKronP R).mulVec ∧
      (1 : ℝ) ≤ C * (((R ^ 2 : ℕ) : ℝ) / (ε ^ 2 * δ)) ∧
      ∀ m : ℕ, (m : ℝ) ≤ C * (((R ^ 2 : ℕ) : ℝ) / (ε ^ 2 * δ)) →
        ¬ IsAccurateSketchingMatrix
            (Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m)
            (leverageSamplingMatrix (errataKronP R)) (errataKronP R) (1 / 2) δ ε := by
  obtain ⟨R, hR2, hKD, hprob⟩ :=
    exists_rank_probReal_all_active_lt_one_fifth (K := 8 * C) (by positivity)
  let _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR2
  refine ⟨R, hR2, isOrthonormalCols_errataFactor R, isOrthonormalCols_errataKronP R,
    mulVec_injective_errataKronP R, by convert hKD using 1; ring, fun m hm hacc ↦ ?_⟩
  let P := errataKronP R; have hm' : (m : ℝ) ≤ 8 * C * ((R ^ 2 : ℕ) : ℝ) := hm.trans_eq (by ring)
  obtain ⟨hsv, _⟩ := hacc.bounds_of_orthonormal_basis (isOrthonormalCols_errataKronP R) rfl
  have hsub : {ω : Fin m → Fin ((R + 1) ^ 2) | ∀ i : Fin (R ^ 2),
      1 - (1 / 2 : ℝ) ≤ (leverageSamplingMatrix P ω * P).singularValue i ^ 2 ∧
        (leverageSamplingMatrix P ω * P).singularValue i ^ 2 ≤ 1 + (1 / 2 : ℝ)} ⊆
      {ω | ∀ c : Fin (R ^ 2), ∃ t : Fin m, ω t = errataActiveRow R c} := by
    intro ω hω c; by_contra hmiss; push Not at hmiss
    have hemb := isSubspaceEmbedding_of_singularValue_sq_bounds
      (isOrthonormalCols_errataKronP R) (by norm_num) (by norm_num) hω
    let ec : EuclideanSpace ℝ (Fin (R ^ 2)) := EuclideanSpace.single c 1
    have hec_norm : ‖P.toEuclideanLin ec‖ = 1 := by
      rw [(isOrthonormalCols_errataKronP R).norm_toEuclideanLin]; simp [ec]
    have hlo := (hemb.2.2 (P.toEuclideanLin ec) ⟨ec, rfl⟩).1
    have hzero : (leverageSamplingMatrix P ω).toEuclideanLin (P.toEuclideanLin ec) = 0 := by
      rw [show (leverageSamplingMatrix P ω).toEuclideanLin (P.toEuclideanLin ec) =
          (leverageSamplingMatrix P ω * P).toEuclideanLin ec from
        WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])]
      apply WithLp.ofLp_injective 2; ext t
      change ((leverageSamplingMatrix P ω * P) *ᵥ ec.ofLp) t = 0
      rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun c' _ ↦ ?_
      by_cases hcc : c' = c
      · subst hcc; rw [sketched_col_zero_of_missed hmiss t, zero_mul]
      · simp [ec, hcc]
    rw [hec_norm, hzero, norm_zero] at hlo; norm_num at hlo
  linarith [hsv.trans (measureReal_mono hsub (measure_ne_top _ _)), hprob m hm']

private theorem pinv_mul_entry_zero_of_missed {R m n : ℕ} {ω : Fin m → Fin ((R + 1) ^ 2)}
    {c : Fin (R ^ 2)} (hmiss : ∀ t : Fin m, ω t ≠ errataActiveRow R c)
    (Y : Matrix (Fin m) (Fin n) ℝ) (jc : Fin n) :
    ((leverageSamplingMatrix (errataKronP R) ω * errataKronP R).pinv * Y) c jc = 0 := by
  let M := leverageSamplingMatrix (errataKronP R) ω * errataKronP R
  have hfac : M.pinv = Mᴴ * (M.pinvᴴ * M.pinv) := by
    calc M.pinv = (M.pinv * M) * M.pinv := (Matrix.pinv_mul_self_mul_pinv M).symm
      _ = (M.pinv * M)ᴴ * M.pinv := by rw [(Matrix.isHermitian_pinv_mul M).eq]
      _ = Mᴴ * (M.pinvᴴ * M.pinv) := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
  have h0 : M.pinv c t = 0 := by
    rw [hfac, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [M, sketched_col_zero_of_missed hmiss s]
  rw [h0, zero_mul]
private theorem entry_sq_le_frobenius_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (i : α) (j : β) : M i j ^ 2 ≤ ‖M‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact (show M i j ^ 2 ≤ ∑ b : β, M i b * M i b by
    rw [sq]; exact Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (M i b)) (Finset.mem_univ j)
  ).trans (Finset.single_le_sum
    (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (M a b)) (Finset.mem_univ i))
private def errataInactiveRow (R : ℕ) : Fin ((R + 1) ^ 2) :=
  errataRowEquiv R (fun _ : Fin 2 ↦ Fin.last R)
private theorem errataInactiveRow_ne_active (R : ℕ) (c : Fin (R ^ 2)) :
    errataInactiveRow R ≠ errataActiveRow R c := fun heq ↦ by
  have h0 := congrArg (fun f : Fin 2 → Fin (R + 1) ↦ (f 0).1) ((errataRowEquiv R).injective heq)
  simp only [Fin.val_last, Fin.val_castSucc] at h0
  exact absurd h0 (ne_of_gt ((errataColEquiv R).symm c 0).isLt)
private def errataExtraPerturb (R : ℕ) {n : ℕ} (j₀ : Fin n) (η : ℝ) :
    Matrix (Fin ((R + 1) ^ 2)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = errataInactiveRow R ∧ j = j₀ then η else 0
private theorem transpose_errataKronP_mul_extra (R : ℕ) {n : ℕ} (j₀ : Fin n) (η : ℝ) :
    (errataKronP R)ᵀ * errataExtraPerturb R j₀ η = 0 := by
  ext c j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.transpose_apply, errataKronP_eq_ite, errataExtraPerturb, Matrix.of_apply]
  by_cases hi : i = errataInactiveRow R
  · subst hi; rw [ite_eq_right_iff.mpr fun h ↦
      absurd h (errataInactiveRow_ne_active R c), zero_mul]
  · simp [hi]
private theorem frobenius_norm_sq_errataKronP_sub {R n : ℕ}
    (X_true Y : Matrix (Fin (R ^ 2)) (Fin n) ℝ) (j₀ : Fin n) (η : ℝ) :
    ‖errataKronP R * Y - (errataKronP R * X_true + errataExtraPerturb R j₀ η)‖ ^ 2 =
      ‖Y - X_true‖ ^ 2 + η ^ 2 := by
  let D := Y - X_true; let E := errataExtraPerturb R j₀ η
  rw [show errataKronP R * Y - (errataKronP R * X_true + E) = errataKronP R * D - E by
    simp [D, Matrix.mul_sub, sub_add_eq_sub_sub]]; nth_rw 1 [← real_inner_self_eq_norm_sq]
  have horth : ⟪errataKronP R * D, E⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, show (errataKronP R * D)ᴴ =
        Dᵀ * (errataKronP R)ᵀ by ext a b; simp [Matrix.mul_apply, mul_comm],
      Matrix.mul_assoc, transpose_errataKronP_mul_extra, Matrix.mul_zero, Matrix.trace_zero]
  have horth' : ⟪E, errataKronP R * D⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, horth, horth', sub_zero, zero_sub,
    sub_neg_eq_add, real_inner_self_eq_norm_sq,
    (isOrthonormalCols_errataKronP R).frobenius_norm_mul_left_eq]
  have hE : ⟪E, E⟫_ℝ = η ^ 2 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single_of_mem (errataInactiveRow R)
      (Finset.mem_univ _) (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [E, errataExtraPerturb, hi]),
      Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) fun j _ hj ↦ by
        simp [E, errataExtraPerturb, hj]]
    simp [E, errataExtraPerturb, sq]
  rw [hE]
private theorem errataPerturb_props (R : ℕ) {n : ℕ} (X_true : Matrix (Fin (R ^ 2)) (Fin n) ℝ)
    (j₀ : Fin n) {C' : ℝ} (hC' : 0 ≤ C') :
    let η : ℝ := 1 / (2 * (1 + C')); let B := errataKronP R * X_true + errataExtraPerturb R j₀ η
    C' * (1 / 2 : ℝ) * η ^ 2 < 1 ∧ (errataKronP R)ᵀ * B = X_true ∧
      (errataKronP R).pinv * B = X_true ∧ ‖errataKronP R * X_true - B‖ ^ 2 = η ^ 2 ∧
      0 < ‖errataKronP R * X_true - B‖ := by
  intro η B; have hη_pos : 0 < η := by positivity
  have hC'η : C' * (1 / 2 : ℝ) * η ^ 2 < 1 := by
    have hη_le : η ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hprod : C' * η ≤ 1 / 2 := by
      dsimp [η]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [hη_pos]
  have hPtB : (errataKronP R)ᵀ * B = X_true := by
    dsimp [B]; rw [Matrix.mul_add, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_errataKronP R), Matrix.one_mul,
      transpose_errataKronP_mul_extra, add_zero]
  have hpinvP : (errataKronP R).pinv = (errataKronP R)ᵀ := by
    rw [Matrix.pinv_eq_of_mulVec_injective (mulVec_injective_errataKronP R),
      conjTranspose_mul_errataKronP R, inv_one, Matrix.one_mul]
    ext c i; rw [Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply]
  have hres_sq : ‖errataKronP R * X_true - B‖ ^ 2 = η ^ 2 := by
    dsimp [B]; rw [frobenius_norm_sq_errataKronP_sub X_true X_true j₀ η, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add]
  have hres_pos : 0 < ‖errataKronP R * X_true - B‖ := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hres_sq; exact hη_pos.ne' (sq_eq_zero_iff.mp hres_sq.symm)
  exact ⟨hC'η, hPtB, by rw [hpinvP, hPtB], hres_sq, hres_pos⟩

/-- Logarithmic coupon-collector lower bound for Kronecker leverage-score unconstrained least
squares: for every sketch-size constant `C > 0` and approximation constant `C' ≥ 0`, there exist
`R ≥ 2` (`s = R + 1 > R`) and `B : Matrix (Fin ((R + 1) ^ 2)) (Fin 1) ℝ` with strictly positive
optimal residual `0 < ‖P * X_opt - B‖` such that at `ε = 1 / 2`, `δ = 1 / 2`, and
`P = errataKronP R`, for every `m ≤ C * (R^2 / (ε * δ))`, the minimum-norm sketched solution
`X̃_opt ω = (S ω * P).pinv * (S ω * B)` satisfies
`‖P * X̃_opt ω - B‖_F^2 ≤ (1 + C' * ε) * ‖P * X_opt - B‖_F^2` with probability strictly less than
`1 - δ`. -/
theorem errata_leverage_unconstrained_ls_fails_without_log {C C' : ℝ} (hC : 0 < C)
    (hC' : 0 ≤ C') :
    ∃ (R : ℕ) (hR : 2 ≤ R) (B : Matrix (Fin ((R + 1) ^ 2)) (Fin 1) ℝ),
      have _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR
      let P := errataKronP R; let X_opt := P.pinv * B
      P.IsOrthonormalCols ∧ Function.Injective P.mulVec ∧
      P.IsMatrixLeastSquaresSol B X_opt ∧ 0 < ‖P * X_opt - B‖ ∧
      (1 : ℝ) ≤ C * (((R ^ 2 : ℕ) : ℝ) / ((1 / 2 : ℝ) * (1 / 2))) ∧
      ∀ m : ℕ, (m : ℝ) ≤ C * (((R ^ 2 : ℕ) : ℝ) / ((1 / 2 : ℝ) * (1 / 2))) →
        let μ := Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m
        let S := leverageSamplingMatrix P
        (∀ ω, (S ω * P).IsMatrixLeastSquaresSol (S ω * B) ((S ω * P).pinv * (S ω * B))) ∧
          μ.real {ω | ‖P * ((S ω * P).pinv * (S ω * B)) - B‖ ^ 2 ≤
            (1 + C' * (1 / 2 : ℝ)) * ‖P * X_opt - B‖ ^ 2} < 1 - (1 / 2 : ℝ) := by
  obtain ⟨R, hR2, hKD, hprob⟩ :=
    exists_rank_probReal_all_active_lt_one_fifth (K := 4 * C) (by positivity)
  let _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR2
  let P := errataKronP R; let X_true : Matrix (Fin (R ^ 2)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let η : ℝ := 1 / (2 * (1 + C')); let B := P * X_true + errataExtraPerturb R 0 η
  obtain ⟨hC'η, _, hX_opt_eq, hres_sq, hres_pos⟩ := errataPerturb_props R X_true 0 hC'
  refine ⟨R, hR2, B, isOrthonormalCols_errataKronP R, mulVec_injective_errataKronP R,
    Matrix.isMatrixLeastSquaresSol_pinv_mul P B, by rwa [hX_opt_eq],
    by convert hKD using 1; ring, fun m hm ↦ ?_⟩
  let S := leverageSamplingMatrix (m := m) P
  refine ⟨fun ω ↦ Matrix.isMatrixLeastSquaresSol_pinv_mul (S ω * P) (S ω * B), ?_⟩
  have hm' : (m : ℝ) ≤ 4 * C * ((R ^ 2 : ℕ) : ℝ) := hm.trans_eq (by ring)
  let G : Set (Fin m → Fin ((R + 1) ^ 2)) := {ω | ‖P * ((S ω * P).pinv * (S ω * B)) - B‖ ^ 2 ≤
    (1 + C' * (1 / 2 : ℝ)) * ‖P * (P.pinv * B) - B‖ ^ 2}
  have hG_sub : G ⊆ {ω | ∀ c : Fin (R ^ 2), ∃ t : Fin m, ω t = errataActiveRow R c} := by
    intro ω hω c; by_contra hmiss; push Not at hmiss
    let X_tilde := (S ω * P).pinv * (S ω * B)
    have hrow0 : X_tilde c 0 = 0 := pinv_mul_entry_zero_of_missed hmiss (S ω * B) 0
    have hentry : 1 ≤ ‖X_tilde - X_true‖ ^ 2 := by
      simpa [X_true, hrow0] using entry_sq_le_frobenius_norm_sq (X_tilde - X_true) c 0
    have hres_tilde : 1 + η ^ 2 ≤ ‖P * X_tilde - B‖ ^ 2 := by
      dsimp [B, P]; rw [frobenius_norm_sq_errataKronP_sub X_true X_tilde 0 η]; linarith
    have hω' : ‖P * X_tilde - B‖ ^ 2 ≤ (1 + C' * (1 / 2 : ℝ)) * ‖P * (P.pinv * B) - B‖ ^ 2 := hω
    dsimp [B, P, η] at hω' hX_opt_eq hres_sq; rw [hX_opt_eq, hres_sq] at hω'; linarith
  exact (measureReal_mono hG_sub (measure_ne_top _ _)).trans_lt ((hprob m hm').trans (by norm_num))

private theorem truncatedSVD_eq_self_of_rank_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {A : Matrix α β ℝ} {k : ℕ} (hA : A.rank ≤ k) : A.truncatedSVD k = A := by
  have hsq := Matrix.frobenius_norm_sub_truncatedSVD_sq A k
  have hsum : (∑ j ∈ Finset.univ.filter
      (fun j : Fin (min (Fintype.card β) (Fintype.card α)) ↦ k ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin A).singularValues j) ^ 2) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [← Matrix.singularValue_def, Matrix.singularValue_eq_zero_of_rank_le (hA.trans hj),
        zero_pow two_ne_zero]
  rw [hsum, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq; exact hsq.symm
private def errataRankRSignal (R : ℕ) : Matrix (Fin (R ^ 2)) (Fin R) ℝ :=
  Matrix.of fun c r ↦
    if c.1 < R then (if c.1 = r.1 then (1 : ℝ) else 0) else (if r.1 = 0 then (1 : ℝ) else 0)
private theorem rank_errataRankRSignal (R : ℕ) : (errataRankRSignal R).rank = R := by
  refine le_antisymm (Matrix.rank_le_width _) ?_
  let K : Matrix (Fin R) (Fin (R ^ 2)) ℝ := Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0
  have hKL : K * errataRankRSignal R = 1 := by
    ext r₁ r₂; rw [Matrix.mul_apply, Matrix.one_apply]
    let c₀ : Fin (R ^ 2) := ⟨r₁.1, lt_of_lt_of_le r₁.2 (by nlinarith)⟩
    rw [Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ _) fun c _ hc ↦ by
      simp [K, show r₁.1 ≠ c.1 from fun heq ↦ hc (Fin.ext heq.symm)]]
    simp [K, errataRankRSignal, c₀, r₁.2, Fin.ext_iff]
  calc R = (1 : Matrix (Fin R) (Fin R) ℝ).rank := by simp
    _ = (K * errataRankRSignal R).rank := congrArg Matrix.rank hKL.symm
    _ ≤ (errataRankRSignal R).rank := Matrix.rank_mul_le_right K _
private theorem errataRankRSignal_exists_col_one {R : ℕ} (hR : 1 ≤ R) (c : Fin (R ^ 2)) :
    ∃ j : Fin R, errataRankRSignal R c j = 1 := by
  by_cases hc : c.1 < R
  · exact ⟨⟨c.1, hc⟩, by simp [errataRankRSignal, hc]⟩
  · exact ⟨⟨0, hR⟩, by simp [errataRankRSignal, hc]⟩

/-- Logarithmic coupon-collector lower bound for Kronecker leverage-score rank-`R` constrained
least squares: for every sketch-size constant `C > 0` and approximation constant `C' ≥ 0`, there
exist `R ≥ 2` (`s = R + 1 > R`) and `B : Matrix (Fin ((R + 1) ^ 2)) (Fin R) ℝ` with exact rank-`R`
optimum `X_R = (Pᵀ * B).truncatedSVD R` (`X_R.rank = R`, `0 < ‖P * X_R - B‖`) such that at
`ε = 1 / 2`, `δ = 1 / 2`, and `P = errataKronP R`, for every `m ≤ C * (R^2 / (ε^2 * δ))`, the
sketched rank-`R` estimator `X̃_R ω = ((S ω * P).pinv * (S ω * B)).truncatedSVD R` satisfies
`‖P * X̃_R ω - B‖_F^2 ≤ (1 + C' * ε) * ‖P * X_R - B‖_F^2` with probability strictly less than
`1 - δ`. -/
theorem errata_leverage_rank_constrained_ls_fails_without_log {C C' : ℝ} (hC : 0 < C)
    (hC' : 0 ≤ C') :
    ∃ (R : ℕ) (hR : 2 ≤ R) (B : Matrix (Fin ((R + 1) ^ 2)) (Fin R) ℝ),
      have _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR
      let P := errataKronP R; let X_R := (Pᵀ * B).truncatedSVD R
      (errataFactor R).IsOrthonormalCols ∧ P.IsOrthonormalCols ∧
      X_R.rank = R ∧ 0 < ‖P * X_R - B‖ ∧
      (∀ Y : Matrix (Fin (R ^ 2)) (Fin R) ℝ, Y.rank ≤ R → ‖P * X_R - B‖ ≤ ‖P * Y - B‖) ∧
      (1 : ℝ) ≤ C * (((R ^ 2 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2))) ∧
      ∀ m : ℕ, (m : ℝ) ≤ C * (((R ^ 2 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 2))) →
        let μ := Matrix.leverageScoreProductMeasure (conjTranspose_mul_errataKronP R) m
        let S := leverageSamplingMatrix P
        (∀ ω, (S ω * P).IsMatrixLeastSquaresSol (S ω * B) ((S ω * P).pinv * (S ω * B))) ∧
          μ.real {ω | ‖P * (((S ω * P).pinv * (S ω * B)).truncatedSVD R) - B‖ ^ 2 ≤
            (1 + C' * (1 / 2 : ℝ)) * ‖P * X_R - B‖ ^ 2} < 1 - (1 / 2 : ℝ) := by
  obtain ⟨R, hR2, hKD, hprob⟩ :=
    exists_rank_probReal_all_active_lt_one_fifth (K := 8 * C) (by positivity)
  have hR1 : 1 ≤ R := by omega
  let _ : Nonempty (Fin (R ^ 2)) := fin_sq_nonempty_of_two_le hR2
  let P := errataKronP R; let X_true := errataRankRSignal R
  let j₀ : Fin R := ⟨0, hR1⟩; let η : ℝ := 1 / (2 * (1 + C')); let B := P * X_true +
    errataExtraPerturb R j₀ η
  obtain ⟨hC'η, hPtB, _, hres_sq, hres_pos⟩ := errataPerturb_props R X_true j₀ hC'
  have hXR_eq : (Pᵀ * B).truncatedSVD R = X_true := by
    rw [hPtB]; exact truncatedSVD_eq_self_of_rank_le (Matrix.rank_le_width _)
  have hopt_le (Y : Matrix (Fin (R ^ 2)) (Fin R) ℝ) (_ : Y.rank ≤ R) :
      ‖P * (Pᵀ * B).truncatedSVD R - B‖ ≤ ‖P * Y - B‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
      rw [hXR_eq, hres_sq]; dsimp [B, P]; rw [frobenius_norm_sq_errataKronP_sub X_true Y j₀ η]
      linarith [sq_nonneg ‖Y - X_true‖]
  refine ⟨R, hR2, B, isOrthonormalCols_errataFactor R, isOrthonormalCols_errataKronP R,
    by rw [hXR_eq]; exact rank_errataRankRSignal R, by rwa [hXR_eq], hopt_le,
    by convert hKD using 1; ring, fun m hm ↦ ?_⟩
  let S := leverageSamplingMatrix (m := m) P
  refine ⟨fun ω ↦ Matrix.isMatrixLeastSquaresSol_pinv_mul (S ω * P) (S ω * B), ?_⟩
  have hm' : (m : ℝ) ≤ 8 * C * ((R ^ 2 : ℕ) : ℝ) := hm.trans_eq (by ring)
  let G : Set (Fin m → Fin ((R + 1) ^ 2)) := {ω |
    ‖P * (((S ω * P).pinv * (S ω * B)).truncatedSVD R) - B‖ ^ 2 ≤
      (1 + C' * (1 / 2 : ℝ)) * ‖P * (Pᵀ * B).truncatedSVD R - B‖ ^ 2}
  have hG_sub : G ⊆ {ω | ∀ c : Fin (R ^ 2), ∃ t : Fin m, ω t = errataActiveRow R c} := by
    intro ω hω c; by_contra hmiss; push Not at hmiss
    let X_tilde := (S ω * P).pinv * (S ω * B)
    obtain ⟨jc, hjc⟩ := errataRankRSignal_exists_col_one hR1 c
    have hrow0 : X_tilde c jc = 0 := pinv_mul_entry_zero_of_missed hmiss (S ω * B) jc
    have hentry : 1 ≤ ‖X_tilde - X_true‖ ^ 2 := by
      simpa [X_true, hjc, hrow0] using entry_sq_le_frobenius_norm_sq (X_tilde - X_true) c jc
    have hres_tilde : 1 + η ^ 2 ≤ ‖P * X_tilde.truncatedSVD R - B‖ ^ 2 := by
      rw [truncatedSVD_eq_self_of_rank_le (Matrix.rank_le_width _)]; dsimp [B, P]
      rw [frobenius_norm_sq_errataKronP_sub X_true X_tilde j₀ η]; linarith
    have hω' : ‖P * X_tilde.truncatedSVD R - B‖ ^ 2 ≤
        (1 + C' * (1 / 2 : ℝ)) * ‖P * (Pᵀ * B).truncatedSVD R - B‖ ^ 2 := hω
    rw [hXR_eq] at hω'; dsimp [B, P, η] at hω' hres_sq; rw [hres_sq] at hω'; linarith
  exact (measureReal_mono hG_sub (measure_ne_top _ _)).trans_lt ((hprob m hm').trans (by norm_num))

end Papers.arxiv_2104_01101
