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

public import Papers.arxiv_2104_01101.RandomizedRangeInit

/-!
# High-Coherence Sparse-Spike Initialization Sensitivity for Leverage-Score Sampling

This module formalizes the high-coherence sparse-spike example of Linjian Ma and Edgar Solomonik,
*Fast and Accurate Randomized Algorithms for Low-rank Tensor Decompositions*
(`arXiv:2104.01101v2`, Section 5, `contents/init.tex`), under standard Lean axioms:

1. **Sparse-spike perturbation and high tensor coherence (`sparseSpikePerturbation`,
   `sparseSpikeTensor`, `tensorModeCoherence_sparseSpikePerturbation`)**: for `s > 0` and `δ ≠ 0`,
   the rank-1 sparse tensor `D ∈ ℝ^{s × s × s}` with `D_{0,0,0} = δ` and all other entries zero
   has squared Frobenius norm `δ^2` and maximum modewise coherence `μ(D_{(n)}ᵀ) = s^2 / s = s`
   in every mode `n : Fin 3`.
2. **Product leverage scores of `P^{(n)} = A ⊗ A` (`colSpaceLeverageScore_compModeKronOp`,
   `leverageSamplingProb_compModeKronOp_three`)**: for `T = C ×₁ A ×₂ A ×₃ A + D` with
   orthonormal columns `A ∈ ℝ^{s × R}` initialized at `(A, A, A)`, the mode-`n` complementary
   Kronecker operator `P^{(n)} = compModeKronOp n (fun _ ↦ A)` has leverage score
   `ℓ_{i₀}(P^{(n)}) = ℓ_0(A)^2` and sampling probability `p_{i₀} = (ℓ_0(A) / R)^2` at the active
   spike column `i₀ = (0, 0)`.
3. **High-probability spike blindness and `‖D‖_F^2` decomposition error
   (`leverageSampling_misses_sparseSpike`, `sparseSpike_forall_residual_sq_ge`)**: when
   `ℓ_0(A) ≤ c / s` and `m = R` rows are drawn from `leverageSamplingProductMeasure`, the spike
   index `i₀` is missed with probability `(1 - p_{i₀})^R ≥ 1 - c^2 / (R * s^2)`. On this event,
   the sketched right-hand side `S * T_{(n)}ᵀ` equals `S * (C ×₁ A ×₂ A ×₃ A)_{(n)}ᵀ`, so
   `B_hat = C_{(n)}ᵀ * Aᵀ` achieves zero sketched residual while suffering true mode-`n` and
   Tucker squared Frobenius error `δ^2 = ‖D‖_F^2` (and when row `0` of `A` vanishes, every
   candidate `B` suffers squared error at least `δ^2`).
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Sparse-Spike Tensor and Modewise Coherence -/

/-- Order-3 sparse-spike tensor `D ∈ ℝ^{s × s × s}` with entry `δ` at `(0, 0, 0)` and `0`
elsewhere. -/
def sparseSpikePerturbation (s : ℕ) (δ : ℝ) : (Fin 3 → Fin s) → ℝ :=
  fun idx ↦ if ∀ k : Fin 3, (idx k).1 = 0 then δ else 0

/-- Definitional expansion of `sparseSpikePerturbation`. -/
theorem sparseSpikePerturbation_def (s : ℕ) (δ : ℝ) :
    sparseSpikePerturbation s δ = fun idx ↦ if ∀ k : Fin 3, (idx k).1 = 0 then δ else 0 := by
  rfl

/-- Entrywise evaluation of `sparseSpikePerturbation`. -/
@[simp, grind =]
theorem sparseSpikePerturbation_apply (s : ℕ) (δ : ℝ) (idx : Fin 3 → Fin s) :
    sparseSpikePerturbation s δ idx = if ∀ k : Fin 3, (idx k).1 = 0 then δ else 0 := by
  rfl

/-- Perturbed low-rank Tucker tensor `T = C ×₁ A ×₂ A ×₃ A + D ∈ ℝ^{s × s × s}`. -/
def sparseSpikeTensor {s R : ℕ} (C : (Fin 3 → Fin R) → ℝ)
    (A : Matrix (Fin s) (Fin R) ℝ) (δ : ℝ) : (Fin 3 → Fin s) → ℝ :=
  Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C + sparseSpikePerturbation s δ

/-- Definitional expansion of `sparseSpikeTensor`. -/
theorem sparseSpikeTensor_def {s R : ℕ} (C : (Fin 3 → Fin R) → ℝ)
    (A : Matrix (Fin s) (Fin R) ℝ) (δ : ℝ) :
    sparseSpikeTensor C A δ =
      Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C + sparseSpikePerturbation s δ := by
  rfl

/-- Entrywise evaluation of `sparseSpikeTensor`. -/
@[simp, grind =]
theorem sparseSpikeTensor_apply {s R : ℕ} (C : (Fin 3 → Fin R) → ℝ)
    (A : Matrix (Fin s) (Fin R) ℝ) (δ : ℝ) (idx : Fin 3 → Fin s) :
    sparseSpikeTensor C A δ idx =
      Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C idx +
        sparseSpikePerturbation s δ idx := by
  rfl

/-- Squared Frobenius norm of `sparseSpikePerturbation s δ` equals `δ^2` for `0 < s`. -/
theorem frobeniusNorm_sq_sparseSpikePerturbation {s : ℕ} (hs : 0 < s) (δ : ℝ) :
    Matrix.frobeniusNorm (sparseSpikePerturbation s δ) ^ 2 = δ ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  let idx₀ : Fin 3 → Fin s := fun _ ↦ ⟨0, hs⟩
  rw [Finset.sum_eq_single idx₀]
  · simp [idx₀, sq]
  · intro idx _ hne
    have hnot : ¬ ∀ k : Fin 3, (idx k).1 = 0 := fun hall ↦
      hne (funext fun k ↦ Fin.ext (hall k))
    simp [sparseSpikePerturbation_apply, hnot]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem card_ne_fin_three (n : Fin 3) : Fintype.card {j : Fin 3 // j ≠ n} = 2 := by
  fin_cases n <;> decide

private theorem modeUnfold_sparseSpikePerturbation {s : ℕ} (hs : 0 < s) (δ : ℝ) (n : Fin 3)
    (r : Fin s) (row : (j : {j : Fin 3 // j ≠ n}) → Fin s) :
    Matrix.modeUnfold n (sparseSpikePerturbation s δ) r row =
      if row = (fun _ ↦ ⟨0, hs⟩) ∧ r = ⟨0, hs⟩ then δ else 0 := by
  rw [Matrix.modeUnfold_apply, sparseSpikePerturbation_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    apply h2
    refine ⟨funext fun j ↦ Fin.ext ?_, Fin.ext ?_⟩
    · have hj := h1 j.1; simp only [j.2, ↓reduceDIte] at hj; exact hj
    · have hn := h1 n; simp only [↓reduceDIte] at hn; exact hn
  · exfalso
    apply h1
    rcases h2 with ⟨rfl, rfl⟩
    intro k
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk]
  · rfl

/-- High coherence of the sparse-spike tensor: for `0 < s` and `δ ≠ 0`, every mode-`n`
matricization `(D_{(n)})ᵀ ∈ ℝ^{s^2 × s}` achieves the maximal coherence `μ(D_{(n)}ᵀ) = s`. -/
theorem tensorModeCoherence_sparseSpikePerturbation {s : ℕ} (hs : 0 < s) {δ : ℝ} (hδ : δ ≠ 0)
    (n : Fin 3) :
    tensorModeCoherence (sparseSpikePerturbation s δ) n = (s : ℝ) := by
  rw [tensorModeCoherence_apply]
  let i₀ : (j : {j : Fin 3 // j ≠ n}) → Fin s := fun _ ↦ ⟨0, hs⟩
  let c₀ : Fin s := ⟨0, hs⟩
  let U := (Matrix.modeUnfold n (sparseSpikePerturbation s δ))ᵀ
  let Q_U : Matrix ((j : {j : Fin 3 // j ≠ n}) → Fin s) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ if row = i₀ then 1 else 0
  have hQ_orth : Q_U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases a; fin_cases b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i₀]
    · simp [Q_U]
    · intro row _ hne
      simp [Q_U, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hrange : LinearMap.range U.toEuclideanLin = LinearMap.range Q_U.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨EuclideanSpace.single (0 : Fin 1) (δ * x.ofLp c₀), WithLp.ofLp_injective 2 ?_⟩
      ext row
      change (Q_U *ᵥ (EuclideanSpace.single (0 : Fin 1) (δ * x.ofLp c₀)).ofLp) row =
        (U *ᵥ x.ofLp) row
      simp only [Matrix.mulVec, dotProduct, Q_U, U, Matrix.of_apply, Matrix.transpose_apply,
        modeUnfold_sparseSpikePerturbation hs δ n, PiLp.ofLp_single]
      rw [Finset.sum_eq_single (0 : Fin 1), Finset.sum_eq_single c₀]
      · by_cases hrow : row = i₀ <;> simp [hrow, i₀, c₀]
      · intro c _ hc
        have hnot : ¬ (row = i₀ ∧ c = c₀) := fun h ↦ hc h.2
        simp [hnot, i₀, c₀]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rintro _ ⟨y, rfl⟩
      refine ⟨EuclideanSpace.single c₀ (y.ofLp 0 / δ), WithLp.ofLp_injective 2 ?_⟩
      ext row
      change (U *ᵥ (EuclideanSpace.single c₀ (y.ofLp 0 / δ)).ofLp) row = (Q_U *ᵥ y.ofLp) row
      simp only [Matrix.mulVec, dotProduct, U, Q_U, Matrix.transpose_apply, Matrix.of_apply,
        modeUnfold_sparseSpikePerturbation hs δ n, PiLp.ofLp_single]
      rw [Finset.sum_eq_single c₀, Finset.sum_eq_single (0 : Fin 1)]
      · by_cases hrow : row = i₀ <;> simp [hrow, i₀, c₀, mul_div_cancel₀ _ hδ]
      · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro c _ hc
        have hnot : ¬ (row = i₀ ∧ c = c₀) := fun h ↦ hc h.2
        simp [hnot, i₀, c₀]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [matrixCoherence_eq_of_orthonormal_basis ⟨i₀, Finset.mem_univ i₀⟩ hQ_orth hrange]
  have hnorm : ∀ row : (j : {j : Fin 3 // j ≠ n}) → Fin s,
      ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single row 1)‖ = if row = i₀ then 1 else 0 := by
    intro row
    have hsq : ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single row 1)‖ ^ 2 =
        (if row = i₀ then (1 : ℝ) else 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      have heval : (Q_Uᵀ.toEuclideanLin (EuclideanSpace.single row 1)).ofLp 0 =
          if row = i₀ then 1 else 0 := by
        change (Q_Uᵀ *ᵥ (EuclideanSpace.single row (1 : ℝ)).ofLp) 0 = _
        simp [PiLp.ofLp_single, Matrix.mulVec_single, Q_U]
      rw [heval, Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ (if row = i₀ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq
  have hsup : Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩
      (fun row ↦ ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single row 1)‖) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun row _ ↦ ?_) ?_
    · rw [hnorm row]; split_ifs <;> norm_num
    · have h1 : (1 : ℝ) ≤ ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single i₀ 1)‖ := by
        rw [hnorm i₀]; simp
      exact h1.trans (Finset.le_sup'
        (fun row ↦ ‖Q_Uᵀ.toEuclideanLin (EuclideanSpace.single row 1)‖) (Finset.mem_univ i₀))
  have hcard : Fintype.card ((j : {j : Fin 3 // j ≠ n}) → Fin s) = s ^ 2 := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, card_ne_fin_three n, Fintype.card_fin]
  rw [hsup, mul_one, hcard, Fintype.card_fin, Nat.cast_pow]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  field_simp [hs_ne]

/-! ### 2. Modewise Complementary Kronecker Leverage Scores -/

/-- Orthogonal column-space projector of `compModeKronOp n A` factorizes as the complementary
Kronecker product of the modewise column-space projectors. -/
theorem colSpaceProjector_compModeKronOp {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    colSpaceProjector (compModeKronOp n A) =
      compModeKronOp n (fun k ↦ colSpaceProjector (A k)) := by
  classical
  choose Q R₀ hQ hAQR using fun k : Fin d ↦ Matrix.exists_real_colSpace_factor (A k)
  have hsurj : ∀ k : Fin d, Function.Surjective (R₀ k).mulVec := fun k ↦ by
    refine Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (le_antisymm (R₀ k).rank_le_card_height ?_)
    calc Fintype.card (Fin (A k).rank) = (A k).rank := Fintype.card_fin _
      _ = (Q k * R₀ k).rank := congrArg Matrix.rank (hAQR k)
      _ ≤ (R₀ k).rank := Matrix.rank_mul_le_right (Q k) (R₀ k)
  choose v hv using fun (k : Fin d) (r : Fin (A k).rank) ↦ hsurj k (Pi.single r 1)
  let G : (k : Fin d) → Matrix (Fin (R k)) (Fin (A k).rank) ℝ :=
    fun k ↦ Matrix.of fun col r ↦ v k r col
  have hRG : ∀ k : Fin d, R₀ k * G k = 1 := fun k ↦ by
    ext r₁ r₂
    change ((R₀ k) *ᵥ (v k r₂)) r₁ = (1 : Matrix (Fin (A k).rank) (Fin (A k).rank) ℝ) r₁ r₂
    rw [hv k r₂, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hcomp_QR : compModeKronOp n A = compModeKronOp n Q * compModeKronOp n R₀ := by
    rw [compModeKronOp_def, compModeKronOp_def, compModeKronOp_def, Matrix.modeKronOp_mul]
    congr 1; ext j : 1; exact hAQR j.1
  have hcomp_RG : compModeKronOp n R₀ * compModeKronOp n G = 1 := by
    rw [compModeKronOp_def, compModeKronOp_def, Matrix.modeKronOp_mul,
      show (fun j : {j : Fin d // j ≠ n} ↦ R₀ j.1 * G j.1) = fun _ ↦ 1 from
        funext fun j ↦ hRG j.1,
      Matrix.modeKronOp_one]
  have hrange : LinearMap.range (compModeKronOp n A).toEuclideanLin =
      LinearMap.range (compModeKronOp n Q).toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨(compModeKronOp n R₀).toEuclideanLin x, WithLp.ofLp_injective 2 (by
        change compModeKronOp n Q *ᵥ (compModeKronOp n R₀ *ᵥ x.ofLp) =
          compModeKronOp n A *ᵥ x.ofLp
        rw [Matrix.mulVec_mulVec, ← hcomp_QR])⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨(compModeKronOp n G).toEuclideanLin y, WithLp.ofLp_injective 2 (by
        change compModeKronOp n A *ᵥ (compModeKronOp n G *ᵥ y.ofLp) =
          compModeKronOp n Q *ᵥ y.ofLp
        rw [Matrix.mulVec_mulVec, hcomp_QR, Matrix.mul_assoc, hcomp_RG, Matrix.mul_one])⟩
  have hQ_orth : (compModeKronOp n Q).IsOrthonormalCols := by
    rw [compModeKronOp_def]
    exact Matrix.IsOrthonormalCols.modeKronOp fun j : {j : Fin d // j ≠ n} ↦ hQ j.1
  rw [colSpaceProjector_eq_mul_transpose_of_orthonormal_basis hQ_orth hrange,
    compModeKronOp_def, compModeKronOp_def, Matrix.modeKronOp_transpose, Matrix.modeKronOp_mul]
  congr 1; ext j : 1
  have hrj : LinearMap.range (A j.1).toEuclideanLin = LinearMap.range (Q j.1).toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨(R₀ j.1).toEuclideanLin x, WithLp.ofLp_injective 2 (by
        change Q j.1 *ᵥ (R₀ j.1 *ᵥ x.ofLp) = A j.1 *ᵥ x.ofLp
        rw [Matrix.mulVec_mulVec, ← hAQR j.1])⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨(G j.1).toEuclideanLin y, WithLp.ofLp_injective 2 (by
        change A j.1 *ᵥ (G j.1 *ᵥ y.ofLp) = Q j.1 *ᵥ y.ofLp
        calc A j.1 *ᵥ (G j.1 *ᵥ y.ofLp)
            = (Q j.1 * R₀ j.1) *ᵥ (G j.1 *ᵥ y.ofLp) :=
              congrArg (fun M ↦ M *ᵥ (G j.1 *ᵥ y.ofLp)) (hAQR j.1)
          _ = Q j.1 *ᵥ ((R₀ j.1 * G j.1) *ᵥ y.ofLp) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Q j.1 *ᵥ y.ofLp := by rw [hRG j.1, Matrix.one_mulVec])⟩
  exact (colSpaceProjector_eq_mul_transpose_of_orthonormal_basis (hQ j.1) hrj).symm

/-- Leverage scores of `compModeKronOp n A` factorize as the product of the modewise leverage
scores across all `j ≠ n`. -/
theorem colSpaceLeverageScore_compModeKronOp {d : ℕ} {s R : Fin d → ℕ} (n : Fin d)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (row : (j : {j : Fin d // j ≠ n}) → Fin (s j.1)) :
    colSpaceLeverageScore (compModeKronOp n A) row =
      ∏ j : {j : Fin d // j ≠ n}, colSpaceLeverageScore (A j.1) (row j) := by
  rw [colSpaceLeverageScore_apply, colSpaceProjector_compModeKronOp, compModeKronOp_apply]
  exact Finset.prod_congr rfl fun j _ ↦ (colSpaceLeverageScore_apply _ _).symm

/-- Diagonal leverage score of `compModeKronOp n (fun _ : Fin 3 ↦ A)` at `(i, i)` equals
`colSpaceLeverageScore A i ^ 2`. -/
theorem colSpaceLeverageScore_compModeKronOp_three {s R : ℕ} (n : Fin 3)
    (A : Matrix (Fin s) (Fin R) ℝ) (i : Fin s) :
    colSpaceLeverageScore (compModeKronOp n (fun _ : Fin 3 ↦ A)) (fun _ ↦ i) =
      colSpaceLeverageScore A i ^ 2 := by
  rw [colSpaceLeverageScore_compModeKronOp]
  simp [Finset.prod_const, card_ne_fin_three n]

/-- Diagonal leverage-score sampling probability of `compModeKronOp n (fun _ : Fin 3 ↦ A)` at
`(i, i)` equals `(colSpaceLeverageScore A i / R) ^ 2`. -/
theorem leverageSamplingProb_compModeKronOp_three {s R : ℕ} (n : Fin 3)
    (A : Matrix (Fin s) (Fin R) ℝ) (i : Fin s) :
    leverageSamplingProb (compModeKronOp n (fun _ : Fin 3 ↦ A)) (fun _ ↦ i) =
      (colSpaceLeverageScore A i / (R : ℝ)) ^ 2 := by
  rw [leverageSamplingProb_apply, colSpaceLeverageScore_compModeKronOp_three,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, card_ne_fin_three n,
    Fintype.card_fin, Nat.cast_pow, div_pow]

/-! ### 3. High-Probability Spike Blindness and Residual Lower Bounds -/

private theorem bernoulli_one_sub_mul_le_pow {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 1 - ((m + 1 : ℕ) : ℝ) * p ≤ (1 - (m : ℝ) * p) * (1 - p) := by
      push_cast
      nlinarith [sq_nonneg p]
    exact hstep.trans ((mul_le_mul_of_nonneg_right ih (by linarith)).trans_eq (pow_succ _ _).symm)

private theorem frobenius_norm_sq_transpose_modeUnfold_three {s : ℕ} (n : Fin 3)
    (X : (Fin 3 → Fin s) → ℝ) :
    ‖(Matrix.modeUnfold n X)ᵀ‖ ^ 2 = Matrix.frobeniusNorm X ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  let f : Fin s × ((j : {j : Fin 3 // j ≠ n}) → Fin s) → ℝ :=
    fun p ↦ Matrix.modeUnfold n X p.1 p.2 * Matrix.modeUnfold n X p.1 p.2
  refine Finset.sum_comm.trans ((Fintype.sum_prod_type f).symm.trans ?_)
  refine (Fintype.sum_equiv (Equiv.piSplitAt n (fun _ : Fin 3 ↦ Fin s))
    (fun idx ↦ X idx * X idx) f fun idx ↦ ?_).symm
  have hidx : (fun j : Fin 3 ↦ if j = n then idx n else idx j) = idx := funext fun j ↦ by
    by_cases hj : j = n
    · subst hj; simp
    · simp [hj]
  simp [f, Matrix.modeUnfold_apply, Equiv.piSplitAt_apply, hidx]

/-- **Sparse-spike initialization sensitivity (`contents/init.tex`)**:
For `0 < s`, `0 < R`, mode `n : Fin 3`, column-orthonormal `A : Matrix (Fin s) (Fin R) ℝ` with
`colSpaceLeverageScore A ⟨0, hs⟩ ≤ c / s`, core `C : (Fin 3 → Fin R) → ℝ`, and spike
amplitude `δ : ℝ`, let `P := compModeKronOp n (fun _ : Fin 3 ↦ A)`, `i₀ := fun _ ↦ ⟨0, hs⟩`, and
`B_hat := (Matrix.modeUnfold n C)ᵀ * Aᵀ`. Under `m = R` independent leverage-score row samples
(`leverageSamplingProductMeasure hP_inj R`), on the event `E_miss := {ω | ∀ t : Fin R, ω t ≠ i₀}`:
1. `(1 - c^2 / (R * s^2)) ≤ μ.real E_miss`;
2. for every `ω ∈ E_miss`, `leverageSamplingMatrix P ω * (Matrix.modeUnfold n T)ᵀ =
   leverageSamplingMatrix P ω * (Matrix.modeUnfold n (C ×₁ A ×₂ A ×₃ A))ᵀ` and
   `leverageSamplingMatrix P ω * (P * B_hat - (Matrix.modeUnfold n T)ᵀ) = 0`;
3. `‖P * B_hat - (Matrix.modeUnfold n T)ᵀ‖_F^2 = δ^2 = Matrix.frobeniusNorm D ^ 2`. -/
theorem leverageSampling_misses_sparseSpike {s R : ℕ} (hs : 0 < s) (hR : 0 < R) (n : Fin 3)
    {A : Matrix (Fin s) (Fin R) ℝ} (hA : A.IsOrthonormalCols)
    (C : (Fin 3 → Fin R) → ℝ) (δ c : ℝ)
    (hlev : colSpaceLeverageScore A ⟨0, hs⟩ ≤ c / (s : ℝ)) :
    let P := compModeKronOp n (fun _ : Fin 3 ↦ A)
    let i₀ : (j : {j : Fin 3 // j ≠ n}) → Fin s := fun _ ↦ ⟨0, hs⟩
    let B_hat : Matrix ((j : {j : Fin 3 // j ≠ n}) → Fin R) (Fin s) ℝ :=
      (Matrix.modeUnfold n C)ᵀ * Aᵀ
    have hP_orth : P.IsOrthonormalCols := by
      dsimp only [P]
      rw [compModeKronOp_def]
      exact Matrix.IsOrthonormalCols.modeKronOp fun _ ↦ hA
    have hP_inj : Function.Injective P.mulVec := mulVec_injective_of_isOrthonormalCols hP_orth
    have _ : Nonempty ((j : {j : Fin 3 // j ≠ n}) → Fin R) := ⟨fun _ ↦ ⟨0, hR⟩⟩
    let E_miss : Set (Fin R → ((j : {j : Fin 3 // j ≠ n}) → Fin s)) :=
      {ω | ∀ t : Fin R, ω t ≠ i₀}
    (1 - c ^ 2 / ((R : ℝ) * (s : ℝ) ^ 2)) ≤
        (leverageSamplingProductMeasure hP_inj R).real E_miss ∧
      (∀ ω ∈ E_miss,
        leverageSamplingMatrix P ω * (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ =
          leverageSamplingMatrix P ω *
            (Matrix.modeUnfold n (Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C))ᵀ ∧
        leverageSamplingMatrix P ω *
          (P * B_hat - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) = 0) ∧
      ‖P * B_hat - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ‖ ^ 2 = δ ^ 2 := by
  intro P i₀ B_hat hP_orth hP_inj instNE E_miss
  have hprob_eq : (leverageSamplingProductMeasure hP_inj R).real E_miss =
      (1 - leverageSamplingProb P i₀) ^ R := by
    have hset : E_miss = Set.univ.pi fun _ : Fin R ↦ ({i₀} : Set _)ᶜ := by ext ω; simp [E_miss]
    rw [hset, Measure.real_def, leverageSamplingProductMeasure_def, Measure.pi_pi,
      ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Measure.real_def, measureReal_compl (measurableSet_singleton i₀), probReal_univ,
      Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i₀),
      leverageSamplingPMF_apply, ENNReal.toReal_ofReal (leverageSamplingProb_nonneg P i₀)]
  have hp_le_one : leverageSamplingProb P i₀ ≤ 1 := by
    have hsum := sum_leverageSamplingProb_eq_one hP_inj
    exact (Finset.single_le_sum (fun row _ ↦ leverageSamplingProb_nonneg P row)
      (Finset.mem_univ i₀)).trans_eq hsum
  have hp_ub : leverageSamplingProb P i₀ ≤ c ^ 2 / ((R : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
    have hp_formula : leverageSamplingProb P i₀ =
        (colSpaceLeverageScore A ⟨0, hs⟩ / (R : ℝ)) ^ 2 :=
      leverageSamplingProb_compModeKronOp_three n A ⟨0, hs⟩
    rw [hp_formula]
    have hdiv : colSpaceLeverageScore A ⟨0, hs⟩ / (R : ℝ) ≤ (c / (s : ℝ)) / (R : ℝ) :=
      div_le_div_of_nonneg_right hlev (Nat.cast_nonneg R)
    have hsq := pow_le_pow_left₀
      (div_nonneg (colSpaceLeverageScore_nonneg A _) (Nat.cast_nonneg R)) hdiv 2
    refine hsq.trans_eq ?_
    ring
  have hprob_lb : (1 - c ^ 2 / ((R : ℝ) * (s : ℝ) ^ 2)) ≤
      (leverageSamplingProductMeasure hP_inj R).real E_miss := by
    rw [hprob_eq]
    have hbern := bernoulli_one_sub_mul_le_pow hp_le_one R
    have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hmul : (R : ℝ) * leverageSamplingProb P i₀ ≤ c ^ 2 / ((R : ℝ) * (s : ℝ) ^ 2) := by
      calc (R : ℝ) * leverageSamplingProb P i₀
          ≤ (R : ℝ) * (c ^ 2 / ((R : ℝ) ^ 2 * (s : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hp_ub (Nat.cast_nonneg R)
        _ = c ^ 2 / ((R : ℝ) * (s : ℝ) ^ 2) := by field_simp [hR_ne]
    linarith
  have hunf_add : (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ =
      (Matrix.modeUnfold n (Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C))ᵀ +
        (Matrix.modeUnfold n (sparseSpikePerturbation s δ))ᵀ := by
    ext row r
    simp [Matrix.modeUnfold_apply, sparseSpikeTensor_apply]
  have hunf_contract :
      (Matrix.modeUnfold n (Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C))ᵀ = P * B_hat := by
    rw [Matrix.modeUnfold_multilinearContract, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← compModeKronOp_def n (fun _ : Fin 3 ↦ A)]
  refine ⟨hprob_lb, ?_, ?_⟩
  · intro ω hω
    have hSD_zero :
        leverageSamplingMatrix P ω * (Matrix.modeUnfold n (sparseSpikePerturbation s δ))ᵀ = 0 := by
      ext t r
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun row _ ↦ ?_
      by_cases hrow : row = ω t
      · subst hrow
        have hne : ω t ≠ i₀ := hω t
        have hnot : ¬ (ω t = i₀ ∧ r = ⟨0, hs⟩) := fun h ↦ hne h.1
        rw [Matrix.transpose_apply, modeUnfold_sparseSpikePerturbation hs δ n]
        split_ifs with h1
        · exact absurd h1 hnot
        · exact mul_zero _
      · rw [leverageSamplingMatrix_apply]
        split_ifs
        exact zero_mul _
    have hST_eq : leverageSamplingMatrix P ω * (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ =
        leverageSamplingMatrix P ω *
          (Matrix.modeUnfold n (Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C))ᵀ := by
      rw [hunf_add, Matrix.mul_add, hSD_zero, add_zero]
    refine ⟨hST_eq, ?_⟩
    rw [Matrix.mul_sub, hST_eq, hunf_contract, sub_self]
  · have hdiff : P * B_hat - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ =
        -(Matrix.modeUnfold n (sparseSpikePerturbation s δ))ᵀ := by
      rw [hunf_add, hunf_contract]; abel
    rw [hdiff, norm_neg, frobenius_norm_sq_transpose_modeUnfold_three n,
      frobeniusNorm_sq_sparseSpikePerturbation hs δ]

/-- When row `0` of `A` vanishes (`∀ r : Fin R, A ⟨0, hs⟩ r = 0`), every candidate matrix `B`
suffers squared Frobenius error at least `δ^2` on the mode-`n` matricized problem for
`sparseSpikeTensor C A δ`. -/
theorem sparseSpike_forall_residual_sq_ge {s R : ℕ} (hs : 0 < s) (n : Fin 3)
    {A : Matrix (Fin s) (Fin R) ℝ} (hA_row0 : ∀ r : Fin R, A ⟨0, hs⟩ r = 0)
    (C : (Fin 3 → Fin R) → ℝ) (δ : ℝ)
    (B : Matrix ((j : {j : Fin 3 // j ≠ n}) → Fin R) (Fin s) ℝ) :
    δ ^ 2 ≤
      ‖compModeKronOp n (fun _ : Fin 3 ↦ A) * B -
        (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ‖ ^ 2 := by
  let P := compModeKronOp n (fun _ : Fin 3 ↦ A)
  let i₀ : (j : {j : Fin 3 // j ≠ n}) → Fin s := fun _ ↦ ⟨0, hs⟩
  let c₀ : Fin s := ⟨0, hs⟩
  have hne : Nonempty {j : Fin 3 // j ≠ n} := by
    fin_cases n
    · exact ⟨⟨1, by decide⟩⟩
    · exact ⟨⟨0, by decide⟩⟩
    · exact ⟨⟨0, by decide⟩⟩
  obtain ⟨j₀⟩ := hne
  have hP_row0 : ∀ col : (j : {j : Fin 3 // j ≠ n}) → Fin R, P i₀ col = 0 := fun col ↦ by
    dsimp only [P]
    rw [compModeKronOp_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (hA_row0 (col j₀))
  have hunf_contract :
      (Matrix.modeUnfold n (Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C))ᵀ =
        P * ((Matrix.modeUnfold n C)ᵀ * Aᵀ) := by
    rw [Matrix.modeUnfold_multilinearContract, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← compModeKronOp_def n (fun _ : Fin 3 ↦ A)]
  have hentry :
      (P * B - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) i₀ c₀ = -δ := by
    have hunf_add : (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ =
        (Matrix.modeUnfold n (Matrix.multilinearContract (fun _ : Fin 3 ↦ A) C))ᵀ +
          (Matrix.modeUnfold n (sparseSpikePerturbation s δ))ᵀ := by
      ext row r; simp [Matrix.modeUnfold_apply, sparseSpikeTensor_apply]
    rw [hunf_add, hunf_contract, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, modeUnfold_sparseSpikePerturbation hs δ n]
    simp [i₀, c₀, hP_row0]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hrow_le : ∑ r : Fin s,
      (P * B - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) i₀ r *
        (P * B - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) i₀ r ≤
      ∑ row, ∑ r : Fin s,
        (P * B - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) row r *
          (P * B - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) row r :=
    Finset.single_le_sum (fun row _ ↦ Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i₀)
  have hcol_le : (-δ) * (-δ) ≤ ∑ r : Fin s,
      (P * B - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) i₀ r *
        (P * B - (Matrix.modeUnfold n (sparseSpikeTensor C A δ))ᵀ) i₀ r := by
    rw [← hentry]
    exact Finset.single_le_sum (fun r _ ↦ mul_self_nonneg _) (Finset.mem_univ c₀)
  calc δ ^ 2 = (-δ) * (-δ) := by ring
    _ ≤ _ := hcol_le.trans hrow_le

/-! ### 4. Non-Vacuity Witness (`s = 3, R = 1, δ = 1`) -/

/-- Concrete intended-domain witness (`s = 3, R = 1, δ = 1, c = 1`) jointly instantiating
`tensorModeCoherence_sparseSpikePerturbation`, `leverageSampling_misses_sparseSpike`, and
`sparseSpike_forall_residual_sq_ge`. -/
theorem sparseSpike_nonvacuity_witness :
    ∃ (A : Matrix (Fin 3) (Fin 1) ℝ) (hA : A.IsOrthonormalCols)
      (C : (Fin 3 → Fin 1) → ℝ),
      tensorModeCoherence (sparseSpikePerturbation 3 1) 0 = 3 ∧
      colSpaceLeverageScore A ⟨0, by decide⟩ ≤ 1 / (3 : ℝ) ∧
      ∀ B : Matrix ((j : {j : Fin 3 // j ≠ (0 : Fin 3)}) → Fin 1) (Fin 3) ℝ,
        (1 : ℝ) ≤
          ‖compModeKronOp (0 : Fin 3) (fun _ : Fin 3 ↦ A) * B -
            (Matrix.modeUnfold (0 : Fin 3) (sparseSpikeTensor C A 1))ᵀ‖ ^ 2 := by
  let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 2 then 1 else 0
  have hA : A.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a; fin_cases b
    simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_row0 : ∀ r : Fin 1, A ⟨0, by decide⟩ r = 0 := fun r ↦ by simp [A]
  have hlev0 : colSpaceLeverageScore A ⟨0, by decide⟩ ≤ 1 / (3 : ℝ) := by
    rw [colSpaceLeverageScore_eq_sum_sq hA rfl, Fin.sum_univ_one]
    simp [A]
  refine ⟨A, hA, fun _ ↦ 1,
    tensorModeCoherence_sparseSpikePerturbation (by decide) one_ne_zero 0, hlev0, fun B ↦ ?_⟩
  simpa using sparseSpike_forall_residual_sq_ge (by decide) 0 hA_row0 (fun _ ↦ 1) 1 B

end Papers.arxiv_2104_01101
