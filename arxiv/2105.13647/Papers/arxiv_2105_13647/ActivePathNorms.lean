module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.AnalogDictionary

/-!
# Active Path Norms and Asymptotic Column Capture

This module formalizes the active-path embeddings `activeTxIdx`, `activeRxIdx`, the sparse
active coefficient matrix `activeCoeffMatrix`, the factorization
`adjustedChannelLimit = A_r C_act A_tᴴ`, the column `ℓ₂`-norm convergence of `H_tot⋆ A_t` and
`(H_tot⋆)ᴴ A_r` (Eqs. (31)–(32)), and the asymptotic active-path capture theorem
`eventually_active_subset_of_isTopNorm` from Section III.C of `arXiv:2105.13647v5`.

## Main declarations

- `activeTxIdx`, `activeRxIdx`, `activeCoeffMatrix`, `adjustedChannelLimit_eq_candidate_mul`:
  active-path embeddings and exact factorization of `adjustedChannelLimit`.
- `tendsto_colNormSq_totalChannel_mul_txArray`,
  `tendsto_colNormSq_conjTranspose_totalChannel_mul_rxArray`: column-norm limits of `H_tot⋆ A_t`
  and `(H_tot⋆)ᴴ A_r` (Eqs. (31)–(32)).
- `eventually_active_subset_of_isTopNorm`: eventual capture of all nonzero active paths below the
  cutoff by any top-`kRF` selection rule.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Active Path Embeddings and Column-Norm Limits of `H_tot⋆ A_t`, `(H_tot⋆)ᴴ A_r` -/

/-- Embedding of the `(N_path^TR + 1)` active transmit paths into `Fin (nTR + nTI)`. -/
def activeTxIdx {nTR nTI : ℕ} (hnTI : 0 < nTI) : Fin (nTR + 1) ↪ Fin (nTR + nTI) where
  toFun := Fin.snoc (fun s ↦ Fin.castAdd nTI s) (Fin.natAdd nTR ⟨0, hnTI⟩)
  inj' := by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        have h1 := congrArg Fin.val hab
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
        omega
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        have h1 := congrArg Fin.val hab
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
        omega
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        have h1 := congrArg Fin.val hab
        simp only [Fin.val_castAdd] at h1
        exact congrArg Fin.castSucc (Fin.ext h1)

@[simp]
theorem activeTxIdx_castSucc {nTR nTI : ℕ} (hnTI : 0 < nTI) (s : Fin nTR) :
    activeTxIdx hnTI s.castSucc = Fin.castAdd nTI s := by simp [activeTxIdx]

@[simp]
theorem activeTxIdx_last {nTR nTI : ℕ} (hnTI : 0 < nTI) :
    activeTxIdx hnTI (Fin.last nTR) = Fin.natAdd nTR ⟨0, hnTI⟩ := by simp [activeTxIdx]

/-- Embedding of the `(N_path^TR + 1)` active receive paths into `Fin (nTR + nIR)`. -/
def activeRxIdx {nTR nIR : ℕ} (hnIR : 0 < nIR) : Fin (nTR + 1) ↪ Fin (nTR + nIR) where
  toFun := Fin.snoc (fun s ↦ Fin.castAdd nIR s) (Fin.natAdd nTR ⟨0, hnIR⟩)
  inj' := by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        have h1 := congrArg Fin.val hab
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
        omega
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        have h1 := congrArg Fin.val hab
        simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
        omega
      | cast b =>
        simp only [Fin.snoc_castSucc] at hab
        have h1 := congrArg Fin.val hab
        simp only [Fin.val_castAdd] at h1
        exact congrArg Fin.castSucc (Fin.ext h1)

@[simp]
theorem activeRxIdx_castSucc {nTR nIR : ℕ} (hnIR : 0 < nIR) (s : Fin nTR) :
    activeRxIdx hnIR s.castSucc = Fin.castAdd nIR s := by simp [activeRxIdx]

@[simp]
theorem activeRxIdx_last {nTR nIR : ℕ} (hnIR : 0 < nIR) :
    activeRxIdx hnIR (Fin.last nTR) = Fin.natAdd nTR ⟨0, hnIR⟩ := by simp [activeRxIdx]

/-- Sparse coefficient matrix embedding `activePathGains` inside `(nTR + nIR) × (nTR + nTI)`. -/
def activeCoeffMatrix {nTR nIR nTI : ℕ} (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (g : Fin (nTR + 1) → ℂ) : Matrix (Fin (nTR + nIR)) (Fin (nTR + nTI)) ℂ :=
  Matrix.of fun a b ↦ ∑ ℓ : Fin (nTR + 1),
    if a = activeRxIdx hnIR ℓ ∧ b = activeTxIdx hnTI ℓ then g ℓ else 0

@[simp]
theorem activeCoeffMatrix_apply {nTR nIR nTI : ℕ} (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (g : Fin (nTR + 1) → ℂ) (a : Fin (nTR + nIR)) (b : Fin (nTR + nTI)) :
    activeCoeffMatrix hnIR hnTI g a b = ∑ ℓ : Fin (nTR + 1),
      if a = activeRxIdx hnIR ℓ ∧ b = activeTxIdx hnTI ℓ then g ℓ else 0 := by rfl

/-- Exact factorization `adjustedChannelLimit = A_r * activeCoeffMatrix * A_tᴴ`. -/
theorem adjustedChannelLimit_eq_candidate_mul {nTR nIR nTI rH rV tH tV : ℕ}
    (hnIR : 0 < nIR) (hnTI : 0 < nTI) (ρ : ℝ)
    (P_TR : ChannelPathData nTR) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (α_TI0 α_IR0 : ℂ) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    adjustedChannelLimit rH rV tH tV ρ P_TR α_TI0 α_IR0
      (P_IR.azR m₀) (P_IR.elR m₀) (P_TI.azT j₀) (P_TI.elT j₀) =
      candidateRxArray rH rV ρ P_TR P_IR *
        activeCoeffMatrix hnIR hnTI (activePathGains P_TR α_TI0 α_IR0) *
        (candidateTxArray tH tV ρ P_TR P_TI)ᴴ := by
  intro m₀ j₀
  let A_r := candidateRxArray rH rV ρ P_TR P_IR
  let A_t := candidateTxArray tH tV ρ P_TR P_TI
  let g := activePathGains P_TR α_TI0 α_IR0
  have hAC : ∀ u (b : Fin (nTR + nTI)), (A_r * activeCoeffMatrix hnIR hnTI g) u b =
      ∑ ℓ : Fin (nTR + 1), if b = activeTxIdx hnTI ℓ then
        upaResponse rH rV ρ (candidateRxAngles P_TR P_IR (activeRxIdx hnIR ℓ)).1
          (candidateRxAngles P_TR P_IR (activeRxIdx hnIR ℓ)).2 u * g ℓ else 0 := by
    intro u b
    rw [Matrix.mul_apply]
    simp only [A_r, candidateRxArray_apply, activeCoeffMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases hb : b = activeTxIdx hnTI ℓ
    · subst hb
      simp only [and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hb, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  ext u v
  rw [adjustedChannelLimit_def, svChannel_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply]
  change _ = (A_r * activeCoeffMatrix hnIR hnTI g * A_tᴴ) u v
  rw [Matrix.mul_apply]
  simp_rw [hAC, Matrix.conjTranspose_apply, A_t, candidateTxArray_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcollapse : ∀ ℓ : Fin (nTR + 1),
      (∑ b : Fin (nTR + nTI),
        (if b = activeTxIdx hnTI ℓ then
          upaResponse rH rV ρ (candidateRxAngles P_TR P_IR (activeRxIdx hnIR ℓ)).1
            (candidateRxAngles P_TR P_IR (activeRxIdx hnIR ℓ)).2 u * g ℓ else 0) *
          star (upaResponse tH tV ρ (candidateTxAngles P_TR P_TI b).1
            (candidateTxAngles P_TR P_TI b).2 v)) =
      upaResponse rH rV ρ (candidateRxAngles P_TR P_IR (activeRxIdx hnIR ℓ)).1
        (candidateRxAngles P_TR P_IR (activeRxIdx hnIR ℓ)).2 u * g ℓ *
        star (upaResponse tH tV ρ (candidateTxAngles P_TR P_TI (activeTxIdx hnTI ℓ)).1
          (candidateTxAngles P_TR P_TI (activeTxIdx hnTI ℓ)).2 v) := by
    intro ℓ
    rw [Finset.sum_eq_single (activeTxIdx hnTI ℓ)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse, Fin.sum_univ_castSucc]
  simp only [activeRxIdx_castSucc, activeRxIdx_last, activeTxIdx_castSucc, activeTxIdx_last,
    candidateRxAngles_castAdd, candidateRxAngles_natAdd, candidateTxAngles_castAdd,
    candidateTxAngles_natAdd, g, activePathGains_castSucc, activePathGains_last]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ by ring) (by ring)

private lemma vecNormSq_col_le_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (j : n) : vecNormSq (fun i ↦ M i j) ≤ frobeniusNormSq M := by
  rw [vecNormSq_def, frobeniusNormSq_def, Finset.sum_comm]
  exact Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖M i j'‖)
    (Finset.mem_univ j)

private lemma abs_vecNormSq_sub_le {m : Type*} [Fintype m] (x y : m → ℂ) :
    |vecNormSq x - vecNormSq y| ≤
      (Real.sqrt (vecNormSq x) + Real.sqrt (vecNormSq y)) * Real.sqrt (vecNormSq (x - y)) := by
  let ex : EuclideanSpace ℂ m := WithLp.toLp 2 x
  let ey : EuclideanSpace ℂ m := WithLp.toLp 2 y
  have hnx : ‖ex‖ = Real.sqrt (vecNormSq x) := by rw [EuclideanSpace.norm_eq, vecNormSq_def]
  have hny : ‖ey‖ = Real.sqrt (vecNormSq y) := by rw [EuclideanSpace.norm_eq, vecNormSq_def]
  have hnxy : ‖ex - ey‖ = Real.sqrt (vecNormSq (x - y)) := by
    rw [EuclideanSpace.norm_eq, vecNormSq_def]
    congr 2
  have hsqx : vecNormSq x = ‖ex‖ ^ 2 := by rw [hnx, Real.sq_sqrt (vecNormSq_nonneg x)]
  have hsqy : vecNormSq y = ‖ey‖ ^ 2 := by rw [hny, Real.sq_sqrt (vecNormSq_nonneg y)]
  rw [← hnx, ← hny, ← hnxy, hsqx, hsqy, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ex ey)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma tendsto_colNormSq_of_approx {ι : Type*} {l : Filter ι}
    {m : ι → Type*} [∀ k, Fintype (m k)] {n : Type*} [Fintype n]
    (X Y : ∀ k, Matrix (m k) n ℂ)
    (herr : Filter.Tendsto (fun k ↦ frobeniusNormSq (X k - Y k)) l (nhds 0))
    {B : ℝ} (hY_bdd : ∀ k, frobeniusNormSq (Y k) ≤ B)
    {j : n} {target : ℝ} (hY : Filter.Tendsto (fun k ↦ colNormSq (Y k) j) l (nhds target)) :
    Filter.Tendsto (fun k ↦ colNormSq (X k) j) l (nhds target) := by
  have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (frobeniusNormSq (X k - Y k))) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp herr
  have hX_bdd : ∀ᶠ k in l, frobeniusNormSq (X k) ≤ 2 * B + 2 := by
    filter_upwards [herr.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hk
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (frobeniusNormSq_nonneg _)] at hk
    have hsplit : X k = (X k - Y k) + Y k := (sub_add_cancel _ _).symm
    rw [hsplit]
    exact (frobeniusNormSq_add_le _ _).trans (by nlinarith [hY_bdd k])
  have hdiff : Filter.Tendsto (fun k ↦ colNormSq (X k) j - colNormSq (Y k) j) l (nhds 0) := by
    have hmul : Filter.Tendsto
        (fun k ↦ (Real.sqrt (2 * B + 2) + Real.sqrt B) *
          Real.sqrt (frobeniusNormSq (X k - Y k))) l (nhds 0) := by
      simpa only [mul_zero] using hsqrt.const_mul (Real.sqrt (2 * B + 2) + Real.sqrt B)
    refine squeeze_zero_norm' ?_ hmul
    filter_upwards [hX_bdd] with k hk
    rw [Real.norm_eq_abs]
    have h1 : Real.sqrt (vecNormSq (fun i ↦ X k i j)) ≤ Real.sqrt (2 * B + 2) :=
      Real.sqrt_le_sqrt ((vecNormSq_col_le_frobeniusNormSq (X k) j).trans hk)
    have h2 : Real.sqrt (vecNormSq (fun i ↦ Y k i j)) ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt ((vecNormSq_col_le_frobeniusNormSq (Y k) j).trans (hY_bdd k))
    have h3 : Real.sqrt (vecNormSq ((fun i ↦ X k i j) - (fun i ↦ Y k i j))) ≤
        Real.sqrt (frobeniusNormSq (X k - Y k)) := by
      refine Real.sqrt_le_sqrt ?_
      have hsub : ((fun i ↦ X k i j) - (fun i ↦ Y k i j)) = fun i ↦ (X k - Y k) i j := by
        funext i; simp [Matrix.sub_apply]
      rw [hsub]
      exact vecNormSq_col_le_frobeniusNormSq (X k - Y k) j
    rw [colNormSq_def, colNormSq_def]
    refine (abs_vecNormSq_sub_le (fun i ↦ X k i j) (fun i ↦ Y k i j)).trans ?_
    exact mul_le_mul (add_le_add h1 h2) h3 (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hY

private lemma tendsto_colNormSq_mul_dict {ι : Type*} {l : Filter ι}
    {m p : ι → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (p k)]
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (X : ∀ k, Matrix (m k) (p k) ℂ)
    (L : ∀ k, Matrix (m k) a ℂ)
    (R : ∀ k, Matrix (p k) b ℂ)
    (D : Matrix a b ℂ)
    (hX_err : Filter.Tendsto (fun k ↦ frobeniusNormSq (X k - L k * D * (R k)ᴴ)) l (nhds 0))
    (hL_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((L k)ᴴ * L k - 1)) l (nhds 0))
    (hR_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((R k)ᴴ * R k - 1)) l (nhds 0))
    (hL_frob : ∀ k, frobeniusNormSq (L k) ≤ (Fintype.card a : ℝ))
    (hR_frob : ∀ k, frobeniusNormSq (R k) ≤ (Fintype.card b : ℝ))
    (i : b) :
    Filter.Tendsto (fun k ↦ colNormSq (X k * R k) i) l (nhds (((Dᴴ * D) i i).re)) := by
  have hprod_err : Filter.Tendsto
      (fun k ↦ frobeniusNormSq (X k * R k - L k * D)) l (nhds 0) := by
    have hbound : ∀ k, frobeniusNormSq (X k * R k - L k * D) ≤
        2 * (frobeniusNormSq (X k - L k * D * (R k)ᴴ) * (Fintype.card b : ℝ)) +
        2 * ((Fintype.card a : ℝ) * frobeniusNormSq D *
          frobeniusNormSq ((R k)ᴴ * R k - 1)) := by
      intro k
      have hsplit : X k * R k - L k * D =
          (X k - L k * D * (R k)ᴴ) * R k + (L k * D) * ((R k)ᴴ * R k - 1) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
      rw [hsplit]
      refine (frobeniusNormSq_add_le _ _).trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (frobeniusNormSq_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hR_frob k) (frobeniusNormSq_nonneg _))
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hLD : frobeniusNormSq (L k * D) ≤ (Fintype.card a : ℝ) * frobeniusNormSq D :=
          (frobeniusNormSq_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (hL_frob k) (frobeniusNormSq_nonneg D))
        exact (frobeniusNormSq_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hLD (frobeniusNormSq_nonneg _))
    refine squeeze_zero (fun _ ↦ frobeniusNormSq_nonneg _) hbound ?_
    have h1 := (hX_err.mul_const (Fintype.card b : ℝ)).const_mul 2
    have h2 := (hR_gram.const_mul ((Fintype.card a : ℝ) * frobeniusNormSq D)).const_mul 2
    simpa only [zero_mul, mul_zero, add_zero] using h1.add h2
  have hLD_norm : Filter.Tendsto (fun k ↦ colNormSq (L k * D) i) l (nhds (((Dᴴ * D) i i).re)) := by
    have hdiff : Filter.Tendsto (fun k ↦
        frobeniusNormSq ((L k * D)ᴴ * (L k * D) - Dᴴ * D)) l (nhds 0) := by
      refine squeeze_zero (fun _ ↦ frobeniusNormSq_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using
          hL_gram.const_mul (frobeniusNormSq D * frobeniusNormSq D))
      have heq : (L k * D)ᴴ * (L k * D) - Dᴴ * D = Dᴴ * ((L k)ᴴ * L k - 1) * D := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          Matrix.mul_assoc]
      rw [heq]
      calc frobeniusNormSq (Dᴴ * ((L k)ᴴ * L k - 1) * D)
          ≤ frobeniusNormSq (Dᴴ * ((L k)ᴴ * L k - 1)) * frobeniusNormSq D :=
            frobeniusNormSq_mul_le _ _
        _ ≤ (frobeniusNormSq Dᴴ * frobeniusNormSq ((L k)ᴴ * L k - 1)) * frobeniusNormSq D :=
            mul_le_mul_of_nonneg_right (frobeniusNormSq_mul_le _ _) (frobeniusNormSq_nonneg _)
        _ = frobeniusNormSq D * frobeniusNormSq D * frobeniusNormSq ((L k)ᴴ * L k - 1) := by
            rw [frobeniusNormSq_conjTranspose]; ring
    have hentry : Filter.Tendsto (fun k ↦
        ‖((L k * D)ᴴ * (L k * D) - Dᴴ * D) i i‖) l (nhds 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hdiff)
      refine Real.le_sqrt_of_sq_le ?_
      dsimp only
      let E : Matrix b b ℂ := (L k * D)ᴴ * (L k * D) - Dᴴ * D
      have hcol_le : ‖E i i‖ ^ 2 ≤ ∑ j : b, ‖E i j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖E i j‖) (Finset.mem_univ i)
      have hrow_le : (∑ j : b, ‖E i j‖ ^ 2) ≤ ∑ i' : b, ∑ j : b, ‖E i' j‖ ^ 2 :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖E i' j‖)
          (Finset.mem_univ i)
      exact hcol_le.trans (hrow_le.trans_eq (frobeniusNormSq_def E).symm)
    have hlim_gram : Filter.Tendsto (fun k ↦ ((L k * D)ᴴ * (L k * D)) i i) l
        (nhds ((Dᴴ * D) i i)) := by
      have h0' := tendsto_zero_iff_norm_tendsto_zero.mpr hentry
      exact ((h0'.add (tendsto_const_nhds (x := (Dᴴ * D) i i))).congr
        fun k ↦ by simp [Matrix.sub_apply]).trans (by rw [zero_add])
    refine (Complex.continuous_re.continuousAt.tendsto.comp hlim_gram).congr fun k ↦ ?_
    simp only [Function.comp_def, colNormSq_def, vecNormSq_def, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', Complex.re_sum,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  refine tendsto_colNormSq_of_approx (fun k ↦ X k * R k) (fun k ↦ L k * D)
    hprod_err (B := (Fintype.card a : ℝ) * frobeniusNormSq D) (fun k ↦ ?_) hLD_norm
  exact (frobeniusNormSq_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hL_frob k) (frobeniusNormSq_nonneg D))

/-- Column-norm limits of `H_tot⋆ A_t` (Eq. (31)): for `i = activeTxIdx ℓ`,
`‖(H_tot⋆ A_t)_{:, i}‖_2^2 → ‖activePathGains ℓ‖^2`, and for inactive columns `i ∉ range`,
`‖(H_tot⋆ A_t)_{:, i}‖_2^2 → 0`. -/
theorem tendsto_colNormSq_totalChannel_mul_txArray {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩))
    (hAllR : ∀ a b : Fin (nTR + nIR), a ≠ b →
      AnglePairNonAliased ρ (candidateRxAngles P_TR P_IR a).1 (candidateRxAngles P_TR P_IR a).2
        (candidateRxAngles P_TR P_IR b).1 (candidateRxAngles P_TR P_IR b).2)
    (hAllT : ∀ a b : Fin (nTR + nTI), a ≠ b →
      AnglePairNonAliased ρ (candidateTxAngles P_TR P_TI a).1 (candidateTxAngles P_TR P_TI a).2
        (candidateTxAngles P_TR P_TI b).1 (candidateTxAngles P_TR P_TI b).2) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let H_tot_star := fun k ↦ totalChannel
      (svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR)
      (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
      (proposedIrsMatrix (mH k) (mV k) ρ
        (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀))
      (svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI)
    ∀ i : Fin (nTR + nTI),
      Filter.Tendsto
        (fun k ↦ colNormSq (H_tot_star k * candidateTxArray (tH k) (tV k) ρ P_TR P_TI) i) l
        (nhds (∑ ℓ : Fin (nTR + 1), if i = activeTxIdx hnTI ℓ then ‖g ℓ‖ ^ 2 else 0)) := by
  intro m₀ j₀ g H_tot_star i
  let A_r := fun k ↦ candidateRxArray (rH k) (rV k) ρ P_TR P_IR
  let A_t := fun k ↦ candidateTxArray (tH k) (tV k) ρ P_TR P_TI
  let C_act : Matrix (Fin (nTR + nIR)) (Fin (nTR + nTI)) ℂ := activeCoeffMatrix hnIR hnTI g
  have hAr_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) l (nhds 0) :=
    (tendsto_upaGram_sub_one (fun a ↦ (candidateRxAngles P_TR P_IR a).1)
      (fun a ↦ (candidateRxAngles P_TR P_IR a).2) hrPos hrTop hAllR).congr fun k ↦ by
        simp only [A_r, candidateRxArray_def]
  have hAt_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((A_t k)ᴴ * A_t k - 1)) l (nhds 0) :=
    (tendsto_upaGram_sub_one (fun a ↦ (candidateTxAngles P_TR P_TI a).1)
      (fun a ↦ (candidateTxAngles P_TR P_TI a).2) htPos htTop hAllT).congr fun k ↦ by
        simp only [A_t, candidateTxArray_def]
  have hH_err : Filter.Tendsto
      (fun k ↦ frobeniusNormSq (H_tot_star k - A_r k * C_act * (A_t k)ᴴ)) l (nhds 0) := by
    refine (tendsto_frobeniusNormSq_adjustedTotalChannel_sub (rH := rH) (rV := rV)
      (tH := tH) (tV := tV) (P_TR := P_TR) hmPos hmTop hnIR hnTI hNonAlias).congr fun k ↦ ?_
    have hadj := adjustedChannelLimit_eq_candidate_mul (rH := rH k) (rV := rV k)
      (tH := tH k) (tV := tV k) hnIR hnTI ρ P_TR P_IR P_TI (P_TI.gain j₀) (P_IR.gain m₀)
    dsimp only at hadj
    rw [adjustedChannelLimit_def] at hadj
    dsimp only [H_tot_star, A_r, A_t, C_act, g]
    rw [hadj]
  have hC_diag : ((C_actᴴ * C_act) i i).re =
      ∑ ℓ : Fin (nTR + 1), if i = activeTxIdx hnTI ℓ then ‖g ℓ‖ ^ 2 else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
      Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, C_act, activeCoeffMatrix_apply]
    have ha_sum : ∀ a : Fin (nTR + nIR),
        ‖∑ ℓ : Fin (nTR + 1),
          if a = activeRxIdx hnIR ℓ ∧ i = activeTxIdx hnTI ℓ then g ℓ else 0‖ ^ 2 =
        ∑ ℓ : Fin (nTR + 1),
          if a = activeRxIdx hnIR ℓ ∧ i = activeTxIdx hnTI ℓ then ‖g ℓ‖ ^ 2 else 0 := by
      intro a
      by_cases hex : ∃ ℓ₀ : Fin (nTR + 1), a = activeRxIdx hnIR ℓ₀
      · obtain ⟨ℓ₀, rfl⟩ := hex
        have h1 : ∀ ℓ : Fin (nTR + 1), (activeRxIdx hnIR ℓ₀ = activeRxIdx hnIR ℓ ∧
            i = activeTxIdx hnTI ℓ) ↔ (ℓ = ℓ₀ ∧ i = activeTxIdx hnTI ℓ₀) := fun ℓ ↦
          ⟨fun ⟨ha', hi'⟩ ↦ by
            have hll := (activeRxIdx hnIR).injective ha'.symm; subst hll; exact ⟨rfl, hi'⟩,
           fun ⟨hll, hi'⟩ ↦ by subst hll; exact ⟨rfl, hi'⟩⟩
        simp_rw [h1]
        by_cases hi : i = activeTxIdx hnTI ℓ₀
        · simp only [hi, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp [hi]
      · have h0 : ∀ ℓ : Fin (nTR + 1), ¬ (a = activeRxIdx hnIR ℓ ∧ i = activeTxIdx hnTI ℓ) :=
          fun ℓ h ↦ hex ⟨ℓ, h.1⟩
        simp [h0]
    simp_rw [ha_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases hi : i = activeTxIdx hnTI ℓ
    · simp only [hi, and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hi]
  rw [← hC_diag]
  exact tendsto_colNormSq_mul_dict H_tot_star A_r A_t C_act hH_err hAr_gram hAt_gram
    (fun k ↦ frobeniusNormSq_upaDict_le (A_r k)
      (candidateRxArray_apply (rH k) (rV k) ρ P_TR P_IR))
    (fun k ↦ frobeniusNormSq_upaDict_le (A_t k)
      (candidateTxArray_apply (tH k) (tV k) ρ P_TR P_TI)) i

/-- Column-norm limits of `(H_tot⋆)ᴴ A_r` (Eq. (32)): for `i = activeRxIdx ℓ`,
`‖((H_tot⋆)ᴴ A_r)_{:, i}‖_2^2 → ‖activePathGains ℓ‖^2`, and for inactive columns `i ∉ range`,
`‖((H_tot⋆)ᴴ A_r)_{:, i}‖_2^2 → 0`. -/
theorem tendsto_colNormSq_conjTranspose_totalChannel_mul_rxArray {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hnTI : 0 < nTI)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (⟨0, hnIR⟩, ⟨0, hnTI⟩) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩)
        (diffFreqG P_IR P_TI ⟨0, hnIR⟩ ⟨0, hnTI⟩))
    (hAllR : ∀ a b : Fin (nTR + nIR), a ≠ b →
      AnglePairNonAliased ρ (candidateRxAngles P_TR P_IR a).1 (candidateRxAngles P_TR P_IR a).2
        (candidateRxAngles P_TR P_IR b).1 (candidateRxAngles P_TR P_IR b).2)
    (hAllT : ∀ a b : Fin (nTR + nTI), a ≠ b →
      AnglePairNonAliased ρ (candidateTxAngles P_TR P_TI a).1 (candidateTxAngles P_TR P_TI a).2
        (candidateTxAngles P_TR P_TI b).1 (candidateTxAngles P_TR P_TI b).2) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let j₀ : Fin nTI := ⟨0, hnTI⟩
    let g := activePathGains P_TR (P_TI.gain j₀) (P_IR.gain m₀)
    let H_tot_star := fun k ↦ totalChannel
      (svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR)
      (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
      (proposedIrsMatrix (mH k) (mV k) ρ
        (P_TI.azR j₀) (P_TI.elR j₀) (P_IR.azT m₀) (P_IR.elT m₀))
      (svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI)
    ∀ i : Fin (nTR + nIR),
      Filter.Tendsto
        (fun k ↦ colNormSq ((H_tot_star k)ᴴ * candidateRxArray (rH k) (rV k) ρ P_TR P_IR) i) l
        (nhds (∑ ℓ : Fin (nTR + 1), if i = activeRxIdx hnIR ℓ then ‖g ℓ‖ ^ 2 else 0)) := by
  intro m₀ j₀ g H_tot_star i
  let A_r := fun k ↦ candidateRxArray (rH k) (rV k) ρ P_TR P_IR
  let A_t := fun k ↦ candidateTxArray (tH k) (tV k) ρ P_TR P_TI
  let C_act : Matrix (Fin (nTR + nIR)) (Fin (nTR + nTI)) ℂ := activeCoeffMatrix hnIR hnTI g
  have hAr_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((A_r k)ᴴ * A_r k - 1)) l (nhds 0) :=
    (tendsto_upaGram_sub_one (fun a ↦ (candidateRxAngles P_TR P_IR a).1)
      (fun a ↦ (candidateRxAngles P_TR P_IR a).2) hrPos hrTop hAllR).congr fun k ↦ by
        simp only [A_r, candidateRxArray_def]
  have hAt_gram : Filter.Tendsto (fun k ↦ frobeniusNormSq ((A_t k)ᴴ * A_t k - 1)) l (nhds 0) :=
    (tendsto_upaGram_sub_one (fun a ↦ (candidateTxAngles P_TR P_TI a).1)
      (fun a ↦ (candidateTxAngles P_TR P_TI a).2) htPos htTop hAllT).congr fun k ↦ by
        simp only [A_t, candidateTxArray_def]
  have hH_err : Filter.Tendsto
      (fun k ↦ frobeniusNormSq ((H_tot_star k)ᴴ - A_t k * C_actᴴ * (A_r k)ᴴ)) l (nhds 0) := by
    refine (tendsto_frobeniusNormSq_adjustedTotalChannel_sub (rH := rH) (rV := rV)
      (tH := tH) (tV := tV) (P_TR := P_TR) hmPos hmTop hnIR hnTI hNonAlias).congr fun k ↦ ?_
    have hadj := adjustedChannelLimit_eq_candidate_mul (rH := rH k) (rV := rV k)
      (tH := tH k) (tV := tV k) hnIR hnTI ρ P_TR P_IR P_TI (P_TI.gain j₀) (P_IR.gain m₀)
    dsimp only at hadj
    rw [adjustedChannelLimit_def] at hadj
    dsimp only [H_tot_star, A_r, A_t, C_act, g]
    rw [hadj, ← frobeniusNormSq_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hC_diag : (((C_actᴴ)ᴴ * C_actᴴ) i i).re =
      ∑ ℓ : Fin (nTR + 1), if i = activeRxIdx hnIR ℓ then ‖g ℓ‖ ^ 2 else 0 := by
    rw [Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj',
      Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, C_act, activeCoeffMatrix_apply]
    have hb_sum : ∀ b : Fin (nTR + nTI),
        ‖∑ ℓ : Fin (nTR + 1),
          if i = activeRxIdx hnIR ℓ ∧ b = activeTxIdx hnTI ℓ then g ℓ else 0‖ ^ 2 =
        ∑ ℓ : Fin (nTR + 1),
          if i = activeRxIdx hnIR ℓ ∧ b = activeTxIdx hnTI ℓ then ‖g ℓ‖ ^ 2 else 0 := by
      intro b
      by_cases hex : ∃ ℓ₀ : Fin (nTR + 1), b = activeTxIdx hnTI ℓ₀
      · obtain ⟨ℓ₀, rfl⟩ := hex
        have h1 : ∀ ℓ : Fin (nTR + 1), (i = activeRxIdx hnIR ℓ ∧
            activeTxIdx hnTI ℓ₀ = activeTxIdx hnTI ℓ) ↔ (ℓ = ℓ₀ ∧ i = activeRxIdx hnIR ℓ₀) :=
          fun ℓ ↦
            ⟨fun ⟨hi', hb'⟩ ↦ by
              have hll := (activeTxIdx hnTI).injective hb'.symm; subst hll; exact ⟨rfl, hi'⟩,
             fun ⟨hll, hi'⟩ ↦ by subst hll; exact ⟨hi', rfl⟩⟩
        simp_rw [h1]
        by_cases hi : i = activeRxIdx hnIR ℓ₀
        · simp only [hi, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp [hi]
      · have h0 : ∀ ℓ : Fin (nTR + 1), ¬ (i = activeRxIdx hnIR ℓ ∧ b = activeTxIdx hnTI ℓ) :=
          fun ℓ h ↦ hex ⟨ℓ, h.2⟩
        simp [h0]
    simp_rw [hb_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases hi : i = activeRxIdx hnIR ℓ
    · simp only [hi, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hi]
  rw [← hC_diag]
  exact tendsto_colNormSq_mul_dict (fun k ↦ (H_tot_star k)ᴴ) A_t A_r C_actᴴ hH_err
    hAt_gram hAr_gram
    (fun k ↦ frobeniusNormSq_upaDict_le (A_t k)
      (candidateTxArray_apply (tH k) (tV k) ρ P_TR P_TI))
    (fun k ↦ frobeniusNormSq_upaDict_le (A_r k)
      (candidateRxArray_apply (rH k) (rV k) ρ P_TR P_IR)) i

/-- General active-path capture lemma: if column-norm squares converge to `‖g ℓ‖^2` on active
indices `idx ℓ` and `0` elsewhere, then under the threshold gap condition at `kRF`, any top-`kRF`
selection eventually captures every nonzero active index below `min kRF (nTR + 1)`. -/
theorem eventually_active_subset_of_isTopNorm {ι : Type*} {l : Filter ι}
    {nTR nTotal kRF : ℕ} (idx : Fin (nTR + 1) ↪ Fin nTotal) (g : Fin (nTR + 1) → ℂ)
    (π : Fin (nTR + 1) ≃ Fin (nTR + 1)) (hπ : Antitone (fun a ↦ ‖g (π a)‖))
    (hGap : ∀ hk : kRF < nTR + 1, ‖g (π ⟨kRF, hk⟩)‖ = 0 ∨
      (∃ hk0 : 0 < kRF, ‖g (π ⟨kRF, hk⟩)‖ < ‖g (π ⟨kRF - 1, by omega⟩)‖))
    (score : ι → Fin nTotal → ℝ)
    (hlim : ∀ i : Fin nTotal, Filter.Tendsto (fun m ↦ score m i) l
      (nhds (∑ ℓ : Fin (nTR + 1), if i = idx ℓ then ‖g ℓ‖ ^ 2 else 0)))
    (sel : ι → (Fin kRF ↪ Fin nTotal))
    (hsel : ∀ᶠ m in l, IsTopScoreSelection (score m) (sel m)) :
    ∀ᶠ m in l, ∀ a : Fin (nTR + 1), (a : ℕ) < kRF → 0 < ‖g (π a)‖ →
      idx (π a) ∈ Set.range (sel m) := by
  classical
  let limVal : Fin nTotal → ℝ := fun i ↦
    ∑ ℓ : Fin (nTR + 1), if i = idx ℓ then ‖g ℓ‖ ^ 2 else 0
  have hlim_idx : ∀ ℓ : Fin (nTR + 1), limVal (idx ℓ) = ‖g ℓ‖ ^ 2 := fun ℓ ↦ by
    simp [limVal, idx.injective.eq_iff]
  have hlim_non : ∀ i : Fin nTotal, (∀ ℓ, i ≠ idx ℓ) → limVal i = 0 := fun i hi ↦ by
    simp [limVal, hi]
  let A_keep : Finset (Fin nTotal) := Finset.univ.filter fun i ↦
    ∃ a : Fin (nTR + 1), (a : ℕ) < kRF ∧ 0 < ‖g (π a)‖ ∧ i = idx (π a)
  have hA_card : A_keep.card ≤ kRF := by
    let S_a : Finset (Fin (nTR + 1)) := Finset.univ.filter fun a ↦ (a : ℕ) < kRF ∧ 0 < ‖g (π a)‖
    have hsub : A_keep ⊆ S_a.image (fun a ↦ idx (π a)) := by
      intro i hi
      simp only [A_keep, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨a, ha, hg, rfl⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hg⟩, rfl⟩
    have hSa_card : S_a.card ≤ kRF := by
      have hsub' : S_a.image Fin.val ⊆ Finset.range kRF := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.1
      calc S_a.card = (S_a.image Fin.val).card :=
            (Finset.card_image_of_injective S_a Fin.val_injective).symm
        _ ≤ (Finset.range kRF).card := Finset.card_le_card hsub'
        _ = kRF := Finset.card_range kRF
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hSa_card)
  have hsep_lim : ∀ i ∈ A_keep, ∀ j ∉ A_keep, limVal j < limVal i := by
    intro i hi j hj
    simp only [A_keep, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases hi with ⟨a, ha, hga, rfl⟩
    rw [hlim_idx]
    by_cases hj_idx : ∃ b : Fin (nTR + 1), j = idx (π b)
    · obtain ⟨b, rfl⟩ := hj_idx
      rw [hlim_idx]
      have hle_b : kRF ≤ (b : ℕ) ∨ ‖g (π b)‖ = 0 := by
        by_contra hc
        push Not at hc
        exact hj ⟨b, hc.1, lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc.2), rfl⟩
      rcases hle_b with hkb | hgb0
      · have hlt_k : kRF < nTR + 1 := lt_of_le_of_lt hkb b.isLt
        rcases hGap hlt_k with hk0 | ⟨hk0, hstrict⟩
        · have hb0 : ‖g (π b)‖ = 0 :=
            le_antisymm ((hπ (Fin.mk_le_mk.mpr hkb)).trans_eq hk0) (norm_nonneg _)
          rw [hb0, zero_pow two_ne_zero]
          exact sq_pos_of_pos hga
        · have ha_le : (a : ℕ) ≤ kRF - 1 := by omega
          have h1 : ‖g (π ⟨kRF, hlt_k⟩)‖ < ‖g (π a)‖ :=
            lt_of_lt_of_le hstrict (hπ (Fin.mk_le_mk.mpr ha_le))
          have h2 : ‖g (π b)‖ ≤ ‖g (π ⟨kRF, hlt_k⟩)‖ := hπ (Fin.mk_le_mk.mpr hkb)
          exact sq_lt_sq' (by linarith [norm_nonneg (g (π b)), hga]) (lt_of_le_of_lt h2 h1)
      · rw [hgb0, zero_pow two_ne_zero]
        exact sq_pos_of_pos hga
    · have hj' : ∀ ℓ : Fin (nTR + 1), j ≠ idx ℓ := fun ℓ h ↦ hj_idx ⟨π.symm ℓ, by simp [h]⟩
      rw [hlim_non j hj']
      exact sq_pos_of_pos hga
  have hev_sep : ∀ᶠ m in l, ∀ i ∈ A_keep, ∀ j ∉ A_keep, score m j < score m i := by
    have hall : ∀ p : { i // i ∈ A_keep } × { j // j ∉ A_keep },
        ∀ᶠ m in l, score m p.2.1 < score m p.1.1 := by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact Filter.Tendsto.eventually_lt (hlim j) (hlim i) (hsep_lim i hi j hj)
    rw [← Filter.eventually_all] at hall
    filter_upwards [hall] with m hm i hi j hj
    exact hm (⟨i, hi⟩, ⟨j, hj⟩)
  filter_upwards [hsel, hev_sep] with m hm_sel hm_sep
  intro a ha hga
  exact subset_range_of_isTopScoreSelection hm_sel hA_card hm_sep (idx (π a))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hga, rfl⟩)

end Papers.arxiv_2105_13647

end
