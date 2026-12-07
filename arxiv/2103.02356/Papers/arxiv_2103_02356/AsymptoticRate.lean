module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Felix Krahmer, Max
   Pfeffer, André Uschmajew, "Riemannian thresholding methods for row-sparse and low-rank matrix
   recovery", arXiv:2103.02356, https://arxiv.org/abs/2103.02356. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02356.LocalConvergence
public import Papers.arxiv_2103_02356.TangentLinearization

/-!
# Asymptotic Convergence Rates for IHT and Riemannian IHT (`arXiv:2103.02356v2`)

Formalizes the tangent-space restricted operator norm `δ`, its RIP upper bound `δ ≤ δ_{2k,s}`,
the asymptotic convergence rate `\limsup_{ℓ → ∞} ‖X_{ℓ+1} - X^*‖_F / ‖X_ℓ - X^*‖_F ≤ δ` for
both Algorithm 1 (Proposition 2.6) and Algorithm 2 (Proposition 3.3), and a joint `3 × 2`
intended-domain benchmark witness (`k = 1 < s = 2`).

## Main declarations

- `tangentSubspaceOpNorm`, `norm_proj_sub_measAdjoint_comp_proj_le`, `delta_tangentSubspace_le_rip`.
- `asymptotic_rate_iht`, `asymptotic_rate_riemIht`, `exists_asymptotic_rate_benchmark_fin_3_2`.

## Source correspondence (`main.tex`, `arXiv:2103.02356v2`)

- Proposition 2.6 (`\label{prop: asymptotic rate iht}`, lines 377–398):
  `tangentSubspaceOpNorm`, `delta_tangentSubspace_le_rip`, `asymptotic_rate_iht`.
- Proposition 3.3 (lines 506–527): `asymptotic_rate_riemIht`,
  `exists_asymptotic_rate_benchmark_fin_3_2`.

## Formalization notes

- Proof of Proposition 2.6 (`main.tex`, l. 397): denotes the restricted operator norm by
  `‖...‖_F` instead of operator norm `‖...‖`; main statement unaffected.
- Proof of Proposition 3.3 (`main.tex`, ll. 514–516): prints `A A^*` instead of `A^* A`
  (corrected at l. 524); main statement unaffected.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2103_02356

/-! ### 4. Asymptotic Convergence Rates (`Prop. 2.5` & `Prop. 3.3`) and Benchmark Witness -/
section AsymptoticRates

/-- Restricted operator norm `δ_T := ‖P_T (I - A^* A) P_T‖` of `I - A^* A` on a submodule `T`
of `Matrix m n ℝ` with projector `P_T`. -/
def tangentSubspaceOpNorm {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (P_T : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) : ℝ :=
  ‖((frobeniusEquiv m n).toLinearMap.comp
      ((P_T.comp ((LinearMap.id - (measAdjoint A).comp A).comp P_T)).comp
        (frobeniusEquiv m n).symm.toLinearMap)).toContinuousLinearMap‖

theorem norm_proj_sub_measAdjoint_comp_proj_le {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p)
    (P_T : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (Z : Matrix m n ℝ) :
    ‖P_T ((P_T Z) - measAdjoint A (A (P_T Z)))‖ ≤ tangentSubspaceOpNorm A P_T * ‖Z‖ := by
  let LCLM := ((frobeniusEquiv m n).toLinearMap.comp
      ((P_T.comp ((LinearMap.id - (measAdjoint A).comp A).comp P_T)).comp
        (frobeniusEquiv m n).symm.toLinearMap)).toContinuousLinearMap
  have hL : LCLM (frobeniusEquiv m n Z) =
      frobeniusEquiv m n (P_T ((P_T Z) - measAdjoint A (A (P_T Z)))) := by
    simp [LCLM]
  have hle := LCLM.le_opNorm (frobeniusEquiv m n Z)
  rwa [hL, (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map] at hle

/-- **RIP bound on the tangent-space operator norm** (`main.tex`, l. 382):
since `T_{X^*} M_{k,S^*} ⊆ M_{2k,s}`, any `δ_{2k,s}`-RIP implies `δ_T ≤ δ_{2k,s}`. -/
theorem delta_tangentSubspace_le_rip {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {k s : ℕ}
    {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {δ : ℝ}
    (hrip : HasRowSparseLowRankRIP (2 * k) s A δ)
    {Xstar : Matrix m n ℝ} (hXstar : Xstar.rank ≤ k) (hsupp : rowZeroCount Xstar = s) :
    tangentSubspaceOpNorm A (fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset) ≤ δ := by
  let Sstar := Xstar.nonzeroRowFinset
  let P_T := fixedSupportTangentProj Xstar Sstar
  refine ContinuousLinearMap.opNorm_le_bound _ hrip.1 fun v ↦ ?_
  let Z : Matrix m n ℝ := (frobeniusEquiv m n).symm v
  have hv : v = frobeniusEquiv m n Z := by simp [Z]
  rw [hv]
  change ‖frobeniusEquiv m n (P_T ((P_T Z) - measAdjoint A (A (P_T Z))))‖ ≤
    δ * ‖frobeniusEquiv m n Z‖
  rw [(frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map]
  have h1 : ‖P_T ((P_T Z) - measAdjoint A (A (P_T Z)))‖ ≤ δ * ‖P_T Z‖ :=
    norm_orthogonalProjection_sub_measAdjoint_comp_le_of_rip hrip
      (fixedSupportTangentSubspace Xstar Sstar)
      (fun W hW ↦ fixedSupportTangentSubspace_subset_lowRankRowSparseSet hXstar hsupp.le hW)
      (fun W ↦ fixedSupportTangentProj_mem Finset.Subset.rfl W)
      (fun W₁ W₂ hW₂ ↦ fixedSupportTangentProj_inner_sub_eq_zero Finset.Subset.rfl W₁ W₂ hW₂)
      (fixedSupportTangentProj_mem Finset.Subset.rfl Z)
  have h2 : ‖P_T Z‖ ≤ ‖Z‖ := norm_fixedSupportTangentProj_le Xstar Sstar Z
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hrip.1)

/-- Support stability for `X ∈ M_{k,s}` close to `X^*`:
if `rowZeroCount Xstar = s` and `‖X - Xstar‖ < μ / 2`, then
`X.nonzeroRowFinset = Xstar.nonzeroRowFinset`. -/
private lemma nonzeroRowFinset_eq_of_mem_lowRankRowSparseSet_of_norm_sub_lt {m n : Type*}
    [Fintype m] [Fintype n] {k s : ℕ} {Xstar X : Matrix m n ℝ}
    (hX : X ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hball : ‖X - Xstar‖ < minNonzeroRowNorm Xstar / 2) :
    X.nonzeroRowFinset = Xstar.nonzeroRowFinset := by
  classical
  have hsub : Xstar.nonzeroRowFinset ⊆ X.nonzeroRowFinset := by
    intro i hi
    have hμ_le := minNonzeroRowNorm_le_rowL2Norm hi
    have hdiff_le : (X - Xstar).rowL2Norm i ≤ ‖X - Xstar‖ := rowL2Norm_le_frobenius_norm _ i
    have htri : Xstar.rowL2Norm i ≤ X.rowL2Norm i + (X - Xstar).rowL2Norm i := by
      have h := Matrix.rowL2Norm_add_le X (-(X - Xstar)) i
      rwa [show X + (-(X - Xstar)) = Xstar by abel, Matrix.rowL2Norm_neg] at h
    by_contra hmem
    have hi0 : ∀ j, X i j = 0 := fun j ↦ by
      by_contra hne
      exact hmem ((X.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)
    have hr0 : X.rowL2Norm i = 0 := by
      rw [Matrix.rowL2Norm_def]
      simp [hi0]
    rw [hr0, zero_add] at htri
    have h2 : ‖X - Xstar‖ * 2 < minNonzeroRowNorm Xstar := (lt_div_iff₀ zero_lt_two).mp hball
    have h3 : 2 * (X - Xstar).rowL2Norm i ≤ 2 * ‖X - Xstar‖ :=
      mul_le_mul_of_nonneg_left hdiff_le zero_le_two
    have h4 : 2 * Xstar.rowL2Norm i ≤ 2 * (X - Xstar).rowL2Norm i :=
      mul_le_mul_of_nonneg_left htri zero_le_two
    have h5 : 2 * minNonzeroRowNorm Xstar ≤ 2 * Xstar.rowL2Norm i :=
      mul_le_mul_of_nonneg_left hμ_le zero_le_two
    have h6 : 0 ≤ minNonzeroRowNorm Xstar := (minNonzeroRowNorm_pos ⟨i, hi⟩).le
    linarith
  have hcard : X.nonzeroRowFinset.card ≤ Xstar.nonzeroRowFinset.card := by
    change rowZeroCount X ≤ Xstar.nonzeroRowFinset.card
    rw [← rowZeroCount_def, hsupp]; exact hX.2
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Normal-space quadratic bound for `X ∈ M_{k,s}` close to `X^*` (`rank(X^*) = k ≥ 1`):
if `‖X - X^*‖_F < μ / 2` and `‖X - X^*‖_F < σ_k(X^*) / 2`, then
`‖(X - X^*) - P_T(X - X^*)‖_F ≤ (2 / σ_k(X^*)) * ‖X - X^*‖_F ^ 2`. -/
private lemma norm_sub_fixedSupportTangentProj_of_mem_norm_sub_lt {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {k s : ℕ} {Xstar X : Matrix m n ℝ}
    (hXstar_rk : Xstar.rank = k) (hk : 1 ≤ k)
    (hX : X ∈ lowRankRowSparseSet k s m n) (hsupp : rowZeroCount Xstar = s)
    (hball_mu : ‖X - Xstar‖ < minNonzeroRowNorm Xstar / 2)
    (hball_sig : ‖X - Xstar‖ < Xstar.minPosSingularValue / 2) :
    ‖(X - Xstar) - fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset (X - Xstar)‖ ≤
      (2 / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
  have hsupp_X : X.nonzeroRowFinset ⊆ Xstar.nonzeroRowFinset :=
    (nonzeroRowFinset_eq_of_mem_lowRankRowSparseSet_of_norm_sub_lt hX hsupp hball_mu).subset
  have hDX : rowRestrict Xstar.nonzeroRowFinset (X - Xstar) = X - Xstar :=
    rowRestrict_eq_self_of_subset fun i hi ↦ by
      rw [Matrix.mem_nonzeroRowFinset_iff] at hi; obtain ⟨j, hij⟩ := hi
      by_contra hiS
      have hXj : X i j = 0 := by
        by_contra hne; exact hiS (hsupp_X ((X.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩))
      have hXsj : Xstar i j = 0 := by
        by_contra hne; exact hiS ((Xstar.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)
      exact hij (by simp [hXj, hXsj])
  rw [fixedSupportTangentProj_apply, rowRestrict_lowRankTangentProj_comm Finset.Subset.rfl, hDX]
  have hid : (X - Xstar) - Matrix.lowRankTangentProj Xstar (X - Xstar) =
      X - Matrix.lowRankTangentProj Xstar X := by
    rw [Matrix.lowRankTangentProj_sub, Matrix.lowRankTangentProj_self]; abel
  rw [hid]
  have hσ_pos : 0 < Xstar.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by rw [hXstar_rk]; exact hk)
  have hX_op : open scoped Matrix.Norms.L2Operator in ‖X - Xstar‖ < Xstar.minPosSingularValue := by
    have hspec : Matrix.spectralNorm (X - Xstar) ≤ ‖X - Xstar‖ :=
      Matrix.spectralNorm_le_frobenius_norm (X - Xstar)
    rw [Matrix.spectralNorm_eq_l2OpNorm] at hspec
    linarith
  have hX_rk : X.rank = k :=
    Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue hXstar_rk hk hX.1 hX_op
  have hX_pos_rk : 0 < X.rank := by rw [hX_rk]; exact hk
  have hX_sig_ge : Xstar.minPosSingularValue / 2 ≤ X.minPosSingularValue := by
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Xstar X (k - 1))).1
    have hs1 : Xstar.singularValue (k - 1) = Xstar.minPosSingularValue := by
      rw [Matrix.minPosSingularValue_def, ← Matrix.singularValue_def, hXstar_rk]
    have hs2 : X.singularValue (k - 1) = X.minPosSingularValue := by
      rw [Matrix.minPosSingularValue_def, ← Matrix.singularValue_def, hX_rk]
    have hl2 : Matrix.spectralNorm (Xstar - X) ≤ ‖X - Xstar‖ := by
      rw [Matrix.spectralNorm_sub_rev]
      exact Matrix.spectralNorm_le_frobenius_norm (X - Xstar)
    rw [hs1, hs2] at hw
    linarith [hball_sig]
  have hcurv := Matrix.matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue Xstar
    hX_pos_rk (X := X)
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm,
    norm_sub_rev Xstar X] at hcurv
  refine hcurv.trans ?_
  have hdiv : ‖X - Xstar‖ ^ 2 / X.minPosSingularValue ≤
      ‖X - Xstar‖ ^ 2 / (Xstar.minPosSingularValue / 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hX_sig_ge
  exact hdiv.trans_eq (by ring)

/-- One-step contraction with quadratic error for Algorithm 1
(`\label{prop: asymptotic rate iht}`). -/
private lemma one_step_asymptotic_iht {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {k s : ℕ} (hk : 1 ≤ k)
    {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p}
    {Xstar : Matrix m n ℝ} (hXstar_mem : Xstar ∈ lowRankRowSparseSet k s m n)
    (hXstar_rk : Xstar.rank = k) (hsupp : rowZeroCount Xstar = s)
    {X : Matrix m n ℝ} (hX : X ∈ lowRankRowSparseSet k s m n)
    (hball_mu_X : ‖X - Xstar‖ < minNonzeroRowNorm Xstar / 2)
    (hball_sig_X : ‖X - Xstar‖ < Xstar.minPosSingularValue / 2)
    (hball_mu : ‖X - measAdjoint A (A (X - Xstar)) - Xstar‖ < minNonzeroRowNorm Xstar / 2)
    (hball_sig : ‖X - measAdjoint A (A (X - Xstar)) - Xstar‖ < Xstar.minPosSingularValue / 4) :
    let Sstar := Xstar.nonzeroRowFinset
    let P_T := fixedSupportTangentProj Xstar Sstar
    let δ := tangentSubspaceOpNorm A P_T
    let C_lin : ℝ := (20 / Xstar.minPosSingularValue) * (subAdjointCompOpNorm A) ^ 2 +
      (2 * subAdjointCompOpNorm A / Xstar.minPosSingularValue)
    ‖ihtStep k s A (A Xstar) 1 X - Xstar‖ ≤ (δ + C_lin * ‖X - Xstar‖) * ‖X - Xstar‖ := by
  let Sstar := Xstar.nonzeroRowFinset
  let P_T := fixedSupportTangentProj Xstar Sstar
  let δ := tangentSubspaceOpNorm A P_T
  let Y := X - measAdjoint A (A (X - Xstar))
  have hXnext_eq : ihtStep k s A (A Xstar) 1 X = quasiProj k s Y := by
    simp only [ihtStep_def, Y, one_smul, gradCostFunc_eq_sub_of_measurement]
  have hlin := norm_sub_quasiProj_sub_fixedSupportTangentProj_le hk hXstar_mem hXstar_rk hsupp
    hball_mu hball_sig
  have hY_sub : Y - Xstar = (X - Xstar) - measAdjoint A (A (X - Xstar)) := by
    simp only [Y]; abel
  have hY_norm : ‖Y - Xstar‖ ≤ subAdjointCompOpNorm A * ‖X - Xstar‖ := by
    rw [hY_sub]; exact frobenius_norm_sub_measAdjoint_comp_le A (X - Xstar)
  have hcurv := norm_sub_fixedSupportTangentProj_of_mem_norm_sub_lt hXstar_rk hk hX hsupp
    hball_mu_X hball_sig_X
  let L_op : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ := LinearMap.id - (measAdjoint A).comp A
  have hL_eq : ∀ Z : Matrix m n ℝ, Z - measAdjoint A (A Z) = L_op Z := fun _ ↦ rfl
  have hL_norm : ∀ Z : Matrix m n ℝ, ‖L_op Z‖ ≤ subAdjointCompOpNorm A * ‖Z‖ :=
    frobenius_norm_sub_measAdjoint_comp_le A
  have hPT_decomp : P_T (Y - Xstar) = P_T (L_op (P_T (X - Xstar))) +
      P_T (L_op ((X - Xstar) - P_T (X - Xstar))) := by
    rw [hY_sub, hL_eq, ← P_T.map_add, ← L_op.map_add, add_sub_cancel]
  have hterm1 : ‖P_T (L_op (P_T (X - Xstar)))‖ ≤ δ * ‖X - Xstar‖ :=
    norm_proj_sub_measAdjoint_comp_proj_le A P_T (X - Xstar)
  have hterm2 : ‖P_T (L_op ((X - Xstar) - P_T (X - Xstar)))‖ ≤
      (2 * subAdjointCompOpNorm A / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
    have h1 : ‖P_T (L_op ((X - Xstar) - P_T (X - Xstar)))‖ ≤
        ‖L_op ((X - Xstar) - P_T (X - Xstar))‖ :=
      norm_fixedSupportTangentProj_le Xstar Sstar _
    have h2 : ‖L_op ((X - Xstar) - P_T (X - Xstar))‖ ≤
        subAdjointCompOpNorm A * ‖(X - Xstar) - P_T (X - Xstar)‖ := hL_norm _
    have h3 : subAdjointCompOpNorm A * ‖(X - Xstar) - P_T (X - Xstar)‖ ≤
        subAdjointCompOpNorm A * ((2 / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcurv (subAdjointCompOpNorm_nonneg A)
    exact (h1.trans (h2.trans h3)).trans_eq (by ring)
  have hquad1 : (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 ≤
      ((20 / Xstar.minPosSingularValue) * (subAdjointCompOpNorm A) ^ 2) * ‖X - Xstar‖ ^ 2 := by
    have hσ_pos : 0 < Xstar.minPosSingularValue :=
      Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
    have hsq : ‖Y - Xstar‖ ^ 2 ≤ (subAdjointCompOpNorm A * ‖X - Xstar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hY_norm 2
    exact (mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) hσ_pos.le)).trans_eq (by ring)
  have hsplit : ihtStep k s A (A Xstar) 1 X - Xstar =
      (quasiProj k s Y - (Xstar + P_T (Y - Xstar))) + P_T (Y - Xstar) := by
    rw [hXnext_eq]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hPT_le : ‖P_T (Y - Xstar)‖ ≤ δ * ‖X - Xstar‖ +
      (2 * subAdjointCompOpNorm A / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
    rw [hPT_decomp]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hfinal := add_le_add hlin hPT_le
  have hle_rhs : (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 +
      (δ * ‖X - Xstar‖ +
        (2 * subAdjointCompOpNorm A / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2) ≤
      (δ + ((20 / Xstar.minPosSingularValue) * (subAdjointCompOpNorm A) ^ 2 +
        (2 * subAdjointCompOpNorm A / Xstar.minPosSingularValue)) * ‖X - Xstar‖) *
      ‖X - Xstar‖ := by
    nlinarith [hquad1]
  exact hfinal.trans hle_rhs

/-- One-step contraction with quadratic error for Algorithm 2 (`Prop. 3.3`). -/
private lemma one_step_asymptotic_riemIht {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {k s : ℕ} (hk : 1 ≤ k)
    {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p}
    {Xstar : Matrix m n ℝ} (hXstar_mem : Xstar ∈ lowRankRowSparseSet k s m n)
    (hXstar_rk : Xstar.rank = k) (hsupp : rowZeroCount Xstar = s)
    {X : Matrix m n ℝ} (hX : X ∈ lowRankRowSparseSet k s m n)
    (hball_mu_X : ‖X - Xstar‖ < minNonzeroRowNorm Xstar / 2)
    (hball_sig_X : ‖X - Xstar‖ < Xstar.minPosSingularValue / 2)
    (hball_mu_Y : ‖X - Matrix.lowRankTangentProj X (measAdjoint A (A (X - Xstar))) - Xstar‖ <
      minNonzeroRowNorm Xstar / 2)
    (hball_sig_Y : ‖X - Matrix.lowRankTangentProj X (measAdjoint A (A (X - Xstar))) - Xstar‖ <
      Xstar.minPosSingularValue / 4) :
    let Sstar := Xstar.nonzeroRowFinset
    let P_T := fixedSupportTangentProj Xstar Sstar
    let δ := tangentSubspaceOpNorm A P_T
    let C_op : ℝ := subAdjointCompOpNorm A
    let K_lin : ℝ := 1 + C_op
    let C_riem : ℝ := (20 / Xstar.minPosSingularValue) * (K_lin + 1) ^ 2 +
      ((10 * C_op + 8) / Xstar.minPosSingularValue)
    ‖riemIhtStep k s A (A Xstar) 1 X - Xstar‖ ≤
      (δ + C_riem * ‖X - Xstar‖) * ‖X - Xstar‖ := by
  let Sstar := Xstar.nonzeroRowFinset
  let P_T := fixedSupportTangentProj Xstar Sstar
  let δ := tangentSubspaceOpNorm A P_T
  let Y := X - Matrix.lowRankTangentProj X (measAdjoint A (A (X - Xstar)))
  have hXnext_eq : riemIhtStep k s A (A Xstar) 1 X = quasiProj k s Y := by
    simp only [riemIhtStep_def, Y, one_smul, gradCostFunc_eq_sub_of_measurement]
  have hσ_pos : 0 < Xstar.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by omega)
  have hX_op : open scoped Matrix.Norms.L2Operator in ‖X - Xstar‖ < Xstar.minPosSingularValue := by
    have hspec : Matrix.spectralNorm (X - Xstar) ≤ ‖X - Xstar‖ :=
      Matrix.spectralNorm_le_frobenius_norm (X - Xstar)
    rw [Matrix.spectralNorm_eq_l2OpNorm] at hspec
    linarith
  have hX_rk : X.rank = k :=
    Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue hXstar_rk hk hX.1 hX_op
  have hlin := norm_sub_quasiProj_sub_fixedSupportTangentProj_le hk hXstar_mem hXstar_rk hsupp
    hball_mu_Y hball_sig_Y
  have hAA_norm : ∀ Z : Matrix m n ℝ,
      ‖measAdjoint A (A Z)‖ ≤ (1 + subAdjointCompOpNorm A) * ‖Z‖ := fun Z ↦ by
    have hid : measAdjoint A (A Z) = Z - (Z - measAdjoint A (A Z)) := by abel
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    have h1 := frobenius_norm_sub_measAdjoint_comp_le A Z
    linarith [h1]
  have hPT_X_nonexp : ∀ Z : Matrix m n ℝ, ‖Matrix.lowRankTangentProj X Z‖ ≤ ‖Z‖ := fun Z ↦ by
    have h := Matrix.matrixFrobNorm_lowRankTangentProj_le X Z
    rwa [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm] at h
  have hY_sub : Y - Xstar =
      (X - Xstar) - Matrix.lowRankTangentProj X (measAdjoint A (A (X - Xstar))) := by
    simp only [Y]; abel
  have hY_norm_le : ‖Y - Xstar‖ ≤ ((1 + subAdjointCompOpNorm A) + 1) * ‖X - Xstar‖ := by
    rw [hY_sub]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (hPT_X_nonexp _).trans (hAA_norm (X - Xstar))
    linarith
  have hquad1 : (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 ≤
      (20 / Xstar.minPosSingularValue) * ((1 + subAdjointCompOpNorm A) + 1) ^ 2 *
        ‖X - Xstar‖ ^ 2 := by
    have hsq : ‖Y - Xstar‖ ^ 2 ≤ (((1 + subAdjointCompOpNorm A) + 1) * ‖X - Xstar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hY_norm_le 2
    exact (mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) hσ_pos.le)).trans_eq (by ring)
  have hPT_Xstar_self : ∀ Z : Matrix m n ℝ,
      P_T (Matrix.lowRankTangentProj Xstar Z) = P_T Z := fun Z ↦ by
    rw [fixedSupportTangentProj_apply, fixedSupportTangentProj_apply,
      rowRestrict_lowRankTangentProj_comm Finset.Subset.rfl,
      rowRestrict_lowRankTangentProj_comm Finset.Subset.rfl, Matrix.lowRankTangentProj_idem]
  have hdiff_proj : ‖P_T (Matrix.lowRankTangentProj Xstar (measAdjoint A (A (X - Xstar))) -
        Matrix.lowRankTangentProj X (measAdjoint A (A (X - Xstar))))‖ ≤
      (8 * (1 + subAdjointCompOpNorm A) / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
    refine (norm_fixedSupportTangentProj_le Xstar Sstar _).trans ?_
    rw [← norm_neg, neg_sub]
    have hwedin := norm_lowRankTangentProj_sub_le hk hXstar_rk hX_rk (measAdjoint A (A (X - Xstar)))
    have hZ := hAA_norm (X - Xstar)
    refine hwedin.trans ?_
    have hmul : (4 / Xstar.minPosSingularValue) * ‖X - Xstar‖ *
          ‖measAdjoint A (A (X - Xstar))‖ ≤
        (4 / Xstar.minPosSingularValue) * ‖X - Xstar‖ *
          ((1 + subAdjointCompOpNorm A) * ‖X - Xstar‖) :=
      mul_le_mul_of_nonneg_left hZ
        (mul_nonneg (div_nonneg (by norm_num) hσ_pos.le) (norm_nonneg (X - Xstar)))
    refine hmul.trans ?_
    have hnn : 0 ≤ (1 + subAdjointCompOpNorm A) / Xstar.minPosSingularValue * ‖X - Xstar‖ ^ 2 :=
      mul_nonneg (div_nonneg (by linarith [subAdjointCompOpNorm_nonneg A]) hσ_pos.le) (sq_nonneg _)
    calc (4 / Xstar.minPosSingularValue) * ‖X - Xstar‖ *
          ((1 + subAdjointCompOpNorm A) * ‖X - Xstar‖)
        = 4 * ((1 + subAdjointCompOpNorm A) / Xstar.minPosSingularValue * ‖X - Xstar‖ ^ 2) := by
            ring
      _ ≤ 8 * ((1 + subAdjointCompOpNorm A) / Xstar.minPosSingularValue * ‖X - Xstar‖ ^ 2) := by
            linarith
      _ = (8 * (1 + subAdjointCompOpNorm A) / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
            ring
  have hcurv := norm_sub_fixedSupportTangentProj_of_mem_norm_sub_lt hXstar_rk hk hX hsupp
    hball_mu_X hball_sig_X
  have hPT_decomp : P_T (Y - Xstar) =
      P_T (P_T (X - Xstar) - measAdjoint A (A (P_T (X - Xstar)))) +
      P_T (((X - Xstar) - P_T (X - Xstar)) - measAdjoint A (A ((X - Xstar) - P_T (X - Xstar)))) +
      P_T (Matrix.lowRankTangentProj Xstar (measAdjoint A (A (X - Xstar))) -
        Matrix.lowRankTangentProj X (measAdjoint A (A (X - Xstar)))) := by
    have hsplit_eq : P_T ((X - Xstar) - X.lowRankTangentProj (measAdjoint A (A (X - Xstar)))) =
        (P_T (X - Xstar) - P_T (Xstar.lowRankTangentProj (measAdjoint A (A (X - Xstar))))) +
        P_T (Xstar.lowRankTangentProj (measAdjoint A (A (X - Xstar))) -
          X.lowRankTangentProj (measAdjoint A (A (X - Xstar)))) := by
      rw [map_sub P_T (Xstar.lowRankTangentProj (measAdjoint A (A (X - Xstar))))
        (X.lowRankTangentProj (measAdjoint A (A (X - Xstar)))),
        sub_add_sub_cancel]
      exact map_sub P_T (X - Xstar) (X.lowRankTangentProj (measAdjoint A (A (X - Xstar))))
    have h1 : P_T (X - Xstar) - P_T (measAdjoint A (A (X - Xstar))) =
        P_T (P_T (X - Xstar) - measAdjoint A (A (P_T (X - Xstar)))) +
        P_T (((X - Xstar) - P_T (X - Xstar)) -
          measAdjoint A (A ((X - Xstar) - P_T (X - Xstar)))) := by
      rw [← map_add P_T,
        sub_add_sub_comm (P_T (X - Xstar)) (measAdjoint A (A (P_T (X - Xstar))))
          ((X - Xstar) - P_T (X - Xstar)) (measAdjoint A (A ((X - Xstar) - P_T (X - Xstar)))),
        ← map_add (measAdjoint A), ← map_add A, add_sub_cancel, map_sub P_T,
        ← map_sub P_T X Xstar, ← map_sub P_T (X - Xstar) (measAdjoint A (A (X - Xstar)))]
    rw [hY_sub, hsplit_eq, hPT_Xstar_self, h1]
  have hterm1 : ‖P_T (P_T (X - Xstar) - measAdjoint A (A (P_T (X - Xstar))))‖ ≤ δ * ‖X - Xstar‖ :=
    norm_proj_sub_measAdjoint_comp_proj_le A P_T (X - Xstar)
  have hterm2 : ‖P_T (((X - Xstar) - P_T (X - Xstar)) -
        measAdjoint A (A ((X - Xstar) - P_T (X - Xstar))))‖ ≤
      (2 * subAdjointCompOpNorm A / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
    have h1 := norm_fixedSupportTangentProj_le Xstar Sstar
      (((X - Xstar) - P_T (X - Xstar)) - measAdjoint A (A ((X - Xstar) - P_T (X - Xstar))))
    have h2 := frobenius_norm_sub_measAdjoint_comp_le A ((X - Xstar) - P_T (X - Xstar))
    have h3 := mul_le_mul_of_nonneg_left hcurv (subAdjointCompOpNorm_nonneg A)
    exact (h1.trans (h2.trans h3)).trans_eq (by ring)
  have hPT_le : ‖P_T (Y - Xstar)‖ ≤ δ * ‖X - Xstar‖ +
      ((10 * subAdjointCompOpNorm A + 8) / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
    rw [hPT_decomp]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have hsum : (2 * subAdjointCompOpNorm A / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 +
        (8 * (1 + subAdjointCompOpNorm A) / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 =
        ((10 * subAdjointCompOpNorm A + 8) / Xstar.minPosSingularValue) * ‖X - Xstar‖ ^ 2 := by
      ring
    linarith [hterm1, hterm2, hdiff_proj, hsum]
  have hsplit : riemIhtStep k s A (A Xstar) 1 X - Xstar =
      (quasiProj k s Y - (Xstar + P_T (Y - Xstar))) + P_T (Y - Xstar) := by
    rw [hXnext_eq]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hfinal := add_le_add hlin hPT_le
  have hle_rhs : (20 / Xstar.minPosSingularValue) * ‖Y - Xstar‖ ^ 2 +
      (δ * ‖X - Xstar‖ + ((10 * subAdjointCompOpNorm A + 8) / Xstar.minPosSingularValue) *
        ‖X - Xstar‖ ^ 2) ≤
      (δ + ((20 / Xstar.minPosSingularValue) * (1 + subAdjointCompOpNorm A + 1) ^ 2 +
        ((10 * subAdjointCompOpNorm A + 8) / Xstar.minPosSingularValue)) * ‖X - Xstar‖) *
      ‖X - Xstar‖ := by
    nlinarith [hquad1]
  exact hfinal.trans hle_rhs

/-- Auxiliary geometric-decay tail lemma. -/
private lemma asymptotic_rate_of_quad_step {e : ℕ → ℝ} {δ C ε : ℝ} (hδ_nn : 0 ≤ δ)
    (hC_nn : 0 ≤ C) (hε_pos : 0 < ε) (hr_lt : δ + C * ε < 1)
    (he_nn : ∀ ℓ, 0 ≤ e ℓ) (hstep : ∀ ℓ, e ℓ ≤ ε → e (ℓ + 1) ≤ (δ + C * e ℓ) * e ℓ)
    {ℓ₀ : ℕ} (hinit : e ℓ₀ ≤ ε) :
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ ℓ in Filter.atTop, e (ℓ + 1) ≤ (δ + η) * e ℓ := by
  let r : ℝ := δ + C * ε
  have hr_nn : 0 ≤ r := add_nonneg hδ_nn (mul_nonneg hC_nn hε_pos.le)
  have htail : ∀ j : ℕ, e (ℓ₀ + j) ≤ r ^ j * ε ∧ e (ℓ₀ + j) ≤ ε := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, pow_zero, one_mul]; exact ⟨hinit, hinit⟩
    | succ m ihm =>
      have hpow_le : r ^ m ≤ 1 := pow_le_one₀ hr_nn hr_lt.le
      have hle_step := hstep (ℓ₀ + m) ihm.2
      have hmul : δ + C * e (ℓ₀ + m) ≤ r := by
        have := mul_le_mul_of_nonneg_left ihm.2 hC_nn
        linarith
      have hnext : e (ℓ₀ + (m + 1)) ≤ r ^ (m + 1) * ε := by
        calc e (ℓ₀ + m + 1) ≤ (δ + C * e (ℓ₀ + m)) * e (ℓ₀ + m) := hle_step
          _ ≤ r * (r ^ m * ε) := mul_le_mul hmul ihm.1 (he_nn _) hr_nn
          _ = r ^ (m + 1) * ε := by ring
      have hnext_eps : e (ℓ₀ + (m + 1)) ≤ ε := by
        calc e (ℓ₀ + (m + 1)) ≤ r ^ (m + 1) * ε := hnext
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (pow_le_one₀ hr_nn hr_lt.le) hε_pos.le
          _ = ε := one_mul ε
      exact ⟨hnext, hnext_eps⟩
  have htend : Filter.Tendsto e Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun j : ℕ ↦ r ^ j * ε) Filter.atTop (nhds (0 * ε)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const ε
    rw [zero_mul] at hpow
    have ht_shift : Filter.Tendsto (fun j : ℕ ↦ e (ℓ₀ + j)) Filter.atTop (nhds 0) :=
      squeeze_zero (fun j ↦ he_nn _) (fun j ↦ (htail j).1) hpow
    exact (Filter.tendsto_add_atTop_iff_nat ℓ₀).mp
      (ht_shift.congr fun j ↦ by simp [add_comm])
  refine ⟨htend, fun η hη ↦ ?_⟩
  rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
  · refine Filter.eventually_atTop.mpr ⟨ℓ₀, fun ℓ hℓ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    have h1 := hstep (j + ℓ₀) (by simpa [add_comm] using (htail j).2)
    simpa [zero_mul, add_zero] using h1.trans (mul_le_mul_of_nonneg_right (by linarith) (he_nn _))
  · have hev : ∀ᶠ ℓ in Filter.atTop, e ℓ < η / C :=
      (htend.eventually (gt_mem_nhds (div_pos hη hC_pos)))
    have hge : ∀ᶠ ℓ in Filter.atTop, ℓ₀ ≤ ℓ := Filter.eventually_ge_atTop ℓ₀
    filter_upwards [hev, hge] with ℓ hlt hℓ
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    have hle_step := hstep (ℓ₀ + j) (htail j).2
    have hC_lt : C * e (ℓ₀ + j) ≤ η := by
      have := mul_lt_mul_of_pos_left hlt hC_pos
      rw [mul_div_cancel₀ _ hC_pos.ne'] at this
      exact this.le
    exact hle_step.trans (mul_le_mul_of_nonneg_right (by linarith) (he_nn _))

/-- When `Xstar.rank = Xstar.nonzeroRowFinset.card`,
`colProj Xstar = rowDiagProj Xstar.nonzeroRowFinset` and hence
`fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset Z = rowRestrict Xstar.nonzeroRowFinset Z`. -/
private lemma fixedSupportTangentProj_eq_rowRestrict_of_rank_eq_card {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] {Xstar : Matrix m n ℝ}
    (hcard : Xstar.rank = Xstar.nonzeroRowFinset.card) :
    ∀ Z : Matrix m n ℝ,
      fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset Z =
        rowRestrict Xstar.nonzeroRowFinset Z := by
  let S := Xstar.nonzeroRowFinset
  have hcol : Matrix.colProj Xstar = rowDiagProj S := by
    have hdiag_idem : rowDiagProj S * rowDiagProj S = rowDiagProj S := rowDiagProj_mul_self S
    have hdiag_herm : (rowDiagProj S).IsHermitian := by
      simp [Matrix.IsHermitian, rowDiagProj_transpose]
    have hdiag_rk : (rowDiagProj S).rank = S.card := by
      change Module.finrank ℝ (LinearMap.range (rowDiagProj S).mulVecLin) = S.card
      let eVec : m → m → ℝ := fun i ↦ Pi.single i (1 : ℝ)
      have hrange : LinearMap.range (rowDiagProj S).mulVecLin =
          Submodule.span ℝ {eVec i | i ∈ S} := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          have heq : (rowDiagProj S).mulVecLin x = ∑ i ∈ S, x i • eVec i := by
            ext r
            change ((rowDiagProj S) *ᵥ x) r = (∑ i ∈ S, x i • eVec i) r
            rw [rowDiagProj_def, Matrix.mulVec_diagonal]
            simp only [eVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            by_cases hr : r ∈ S
            · rw [Finset.sum_eq_single r]
              · simp [hr]
              · intro i _ hir; simp [hir.symm]
              · intro hnr; exact False.elim (hnr hr)
            · simp only [hr, ↓reduceIte, zero_mul]
              symm
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hir : r ≠ i := fun h ↦ hr (h ▸ hi)
              simp [hir]
          rw [heq]
          exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨i, hi, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          refine ⟨eVec i, ?_⟩
          ext r
          change ((rowDiagProj S) *ᵥ eVec i) r = eVec i r
          rw [rowDiagProj_def, Matrix.mulVec_diagonal]
          simp only [eVec, Pi.single_apply]
          by_cases hri : r = i
          · subst hri; simp [hi]
          · simp [hri]
      have hli : LinearIndependent ℝ (fun i : S ↦ eVec (i : m)) := by
        refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
        have hcoord := congrArg (fun v : m → ℝ ↦ v (i : m)) hg
        simp only [eVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Pi.single_apply] at hcoord
        rw [Finset.sum_eq_single i] at hcoord
        · simpa using hcoord
        · intro j _ hji
          have hjne : (i : m) ≠ (j : m) := fun h ↦ hji (Subtype.ext h.symm)
          simp [hjne]
        · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))
      have hspan_eq : Submodule.span ℝ {eVec i | i ∈ S} =
          Submodule.span ℝ (Set.range (fun i : S ↦ eVec (i : m))) := by
        congr 1; ext v; simp
      rw [hrange, hspan_eq, finrank_span_eq_card hli, Fintype.card_coe]
    have hle : LinearMap.range Xstar.toEuclideanLin ≤
        LinearMap.range (rowDiagProj S).toEuclideanLin := by
      rintro _ ⟨x, rfl⟩
      refine ⟨Xstar.toEuclideanLin x, ?_⟩
      change (rowDiagProj S).toEuclideanLin (Xstar.toEuclideanLin x) = Xstar.toEuclideanLin x
      ext i
      change ((rowDiagProj S) *ᵥ (Xstar *ᵥ x.ofLp)) i = (Xstar *ᵥ x.ofLp) i
      rw [Matrix.mulVec_mulVec, rowDiagProj_mul_eq_rowRestrict,
        rowRestrict_eq_self_of_subset Finset.Subset.rfl]
    have heq_range : LinearMap.range Xstar.toEuclideanLin =
        LinearMap.range (rowDiagProj S).toEuclideanLin := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hcard, hdiag_rk]
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext; intro y
    have h1 : (LinearMap.toContinuousLinearMap (Matrix.colProj Xstar).toEuclideanLin) y =
        (LinearMap.range Xstar.toEuclideanLin).starProjection y := by
      rw [Matrix.toEuclideanLin_colProj]; rfl
    have hsym_diag : (rowDiagProj S).toEuclideanLin.IsSymmetricProjection := by
      refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hdiag_herm⟩
      change (rowDiagProj S).toEuclideanLin ∘ₗ (rowDiagProj S).toEuclideanLin =
        (rowDiagProj S).toEuclideanLin
      ext x i
      change ((rowDiagProj S) *ᵥ ((rowDiagProj S) *ᵥ x.ofLp)) i = ((rowDiagProj S) *ᵥ x.ofLp) i
      rw [Matrix.mulVec_mulVec, hdiag_idem]
    obtain ⟨_, hproj_diag⟩ :=
      LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsym_diag
    have h2 : (LinearMap.toContinuousLinearMap (rowDiagProj S).toEuclideanLin) y =
        (LinearMap.range (rowDiagProj S).toEuclideanLin).starProjection y :=
      congrArg (fun f : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m ↦ f y) hproj_diag
    change (LinearMap.toContinuousLinearMap (Matrix.colProj Xstar).toEuclideanLin) y =
      (LinearMap.toContinuousLinearMap (rowDiagProj S).toEuclideanLin) y
    have hstar_congr : ∀ {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ m)}
        [h1p : U₁.HasOrthogonalProjection] [h2p : U₂.HasOrthogonalProjection],
        U₁ = U₂ → (@Submodule.starProjection ℝ _ _ _ _ U₁ h1p y : EuclideanSpace ℝ m) =
          @Submodule.starProjection ℝ _ _ _ _ U₂ h2p y := by
      rintro U₁ _ h1p h2p rfl
      cases Subsingleton.elim h1p h2p
      rfl
    rw [h1, h2]
    exact hstar_congr heq_range
  intro Z
  change rowRestrict S (Matrix.lowRankTangentProj Xstar Z) = rowRestrict S Z
  rw [← rowDiagProj_mul_eq_rowRestrict, Matrix.lowRankTangentProj_def,
    hcol, Matrix.mul_sub, Matrix.mul_add]
  have hL1 : rowDiagProj S * (rowDiagProj S * Z) = rowDiagProj S * Z := by
    rw [← Matrix.mul_assoc, rowDiagProj_mul_self]
  have hL2 : rowDiagProj S * (rowDiagProj S * Z * Xstar.rowProj) =
      rowDiagProj S * Z * Xstar.rowProj := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rowDiagProj_mul_self]
  rw [hL1, hL2, ← Matrix.mul_assoc (rowDiagProj S) Z Xstar.rowProj]
  have hadd : rowDiagProj S * Z + rowDiagProj S * Z * Xstar.rowProj -
      rowDiagProj S * Z * Xstar.rowProj = rowDiagProj S * Z := by abel
  rw [hadd, rowDiagProj_mul_eq_rowRestrict]

/-- **Asymptotic convergence rate of Algorithm 1** (`\label{prop: asymptotic rate iht}`, Prop. 2.5):
if `X^*` has `s` nonzero rows, `rank(X^*) = min(k, s) ≥ 1`, and the restricted operator norm
`δ = ‖P_{T_{X^*} M_{k,S^*}} (I - A^* A) P_{T_{X^*} M_{k,S^*}}‖ < 1`, then there exists `ε > 0`
such that any iterate sequence `(X_ℓ)` of Algorithm 1 with `α_ℓ = 1` entering `‖X_ℓ₀ - X^*‖_F ≤ ε`
converges to `X^*` with asymptotic linear rate `≤ δ`. -/
theorem asymptotic_rate_iht {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {k s : ℕ} (hk : 1 ≤ min k s)
    {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p}
    {Xstar : Matrix m n ℝ} (hXstar_mem : Xstar ∈ lowRankRowSparseSet k s m n)
    (hXstar_rk : Xstar.rank = min k s) (hsupp : rowZeroCount Xstar = s)
    (hδ : tangentSubspaceOpNorm A (fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (X₀ : Matrix m n ℝ) (ℓ₀ : ℕ),
      let X := ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀
      X ℓ₀ ∈ lowRankRowSparseSet k s m n → ‖X ℓ₀ - Xstar‖ ≤ ε →
        Filter.Tendsto (fun ℓ ↦ ‖X ℓ - Xstar‖) Filter.atTop (nhds 0) ∧
          ∀ η : ℝ, 0 < η → ∀ᶠ ℓ in Filter.atTop,
            ‖X (ℓ + 1) - Xstar‖ ≤
              (tangentSubspaceOpNorm A (fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset) +
                η) * ‖X ℓ - Xstar‖ := by
  have hne : Xstar.nonzeroRowFinset.Nonempty :=
    Finset.card_pos.mp (by rw [← rowZeroCount_def, hsupp]; omega)
  have hμ_pos : 0 < minNonzeroRowNorm Xstar := minNonzeroRowNorm_pos hne
  have hσ_pos : 0 < Xstar.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by rw [hXstar_rk]; exact hk)
  let Sstar := Xstar.nonzeroRowFinset
  let P_T := fixedSupportTangentProj Xstar Sstar
  let δ := tangentSubspaceOpNorm A P_T
  let C_op := subAdjointCompOpNorm A
  let C_lin : ℝ := (20 / Xstar.minPosSingularValue) * C_op ^ 2 +
    (2 * C_op / Xstar.minPosSingularValue)
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hCop_nn : 0 ≤ C_op := subAdjointCompOpNorm_nonneg A
  have hC_nn : 0 ≤ C_lin := by positivity
  let M_op : ℝ := C_op + 1
  have hM_pos : 0 < M_op := by linarith
  let ε : ℝ := min (minNonzeroRowNorm Xstar / (4 * M_op))
    (min (Xstar.minPosSingularValue / (8 * M_op)) ((1 - δ) / (2 * (C_lin + 1))))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hμ_pos (by positivity))
      (lt_min (div_pos hσ_pos (by positivity)) (div_pos (by linarith) (by positivity)))
  have hr_lt : δ + C_lin * ε < 1 := by
    have h1 : ε ≤ (1 - δ) / (2 * (C_lin + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : C_lin * ε ≤ C_lin * ((1 - δ) / (2 * (C_lin + 1))) :=
      mul_le_mul_of_nonneg_left h1 hC_nn
    have h3 : C_lin * ((1 - δ) / (2 * (C_lin + 1))) ≤ (1 - δ) / 2 := by
      have hdiv : C_lin / (C_lin + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hC_eq : C_lin * ((1 - δ) / (2 * (C_lin + 1))) =
          (C_lin / (C_lin + 1)) * ((1 - δ) / 2) := by field_simp [show C_lin + 1 ≠ 0 by linarith]
      rw [hC_eq]
      exact (mul_le_mul_of_nonneg_right hdiv (by linarith)).trans_eq (one_mul _)
    linarith
  refine ⟨ε, hε_pos, ?_⟩
  intro X₀ ℓ₀ X hX₀ hinit
  have hX_mem : ∀ j : ℕ, X (ℓ₀ + j) ∈ lowRankRowSparseSet k s m n := fun j ↦ by
    cases j with
    | zero => rw [Nat.add_zero]; exact hX₀
    | succ r =>
      rw [show ℓ₀ + (r + 1) = (ℓ₀ + r) + 1 by omega]
      exact ihtSeq_succ_mem_lowRankRowSparseSet _ _ _ _ _ _ _
  have hstep : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ‖X ℓ - Xstar‖ ≤ ε →
      ‖X (ℓ + 1) - Xstar‖ ≤ (δ + C_lin * ‖X ℓ - Xstar‖) * ‖X ℓ - Xstar‖ := by
    intro ℓ hℓ hball
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    have hX_in := hX_mem j
    have hball_mu_X : ‖X (ℓ₀ + j) - Xstar‖ < minNonzeroRowNorm Xstar / 2 := by
      have h1 : ε ≤ minNonzeroRowNorm Xstar / (4 * M_op) := min_le_left _ _
      have h2 : minNonzeroRowNorm Xstar / (4 * M_op) < minNonzeroRowNorm Xstar / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [hCop_nn]
      linarith
    have hball_sig_X : ‖X (ℓ₀ + j) - Xstar‖ < Xstar.minPosSingularValue / 2 := by
      have h1 : ε ≤ Xstar.minPosSingularValue / (8 * M_op) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : Xstar.minPosSingularValue / (8 * M_op) < Xstar.minPosSingularValue / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [hCop_nn]
      linarith
    have hY_le : ‖X (ℓ₀ + j) - measAdjoint A (A (X (ℓ₀ + j) - Xstar)) - Xstar‖ ≤
        C_op * ‖X (ℓ₀ + j) - Xstar‖ := by
      rw [show X (ℓ₀ + j) - measAdjoint A (A (X (ℓ₀ + j) - Xstar)) - Xstar =
          (X (ℓ₀ + j) - Xstar) - measAdjoint A (A (X (ℓ₀ + j) - Xstar)) by abel]
      exact frobenius_norm_sub_measAdjoint_comp_le A _
    have hball_mu : ‖X (ℓ₀ + j) - measAdjoint A (A (X (ℓ₀ + j) - Xstar)) - Xstar‖ <
        minNonzeroRowNorm Xstar / 2 := by
      have h1 : ε ≤ minNonzeroRowNorm Xstar / (4 * M_op) := min_le_left _ _
      have h2 : C_op * ε < minNonzeroRowNorm Xstar / 2 := by
        have h3 : C_op * (minNonzeroRowNorm Xstar / (4 * M_op)) ≤
            minNonzeroRowNorm Xstar / 4 := by
          have hd : C_op / M_op ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
          calc C_op * (minNonzeroRowNorm Xstar / (4 * M_op))
              = (C_op / M_op) * (minNonzeroRowNorm Xstar / 4) := by ring_nf
            _ ≤ 1 * (minNonzeroRowNorm Xstar / 4) :=
                mul_le_mul_of_nonneg_right hd (by positivity)
            _ = minNonzeroRowNorm Xstar / 4 := one_mul _
        linarith [mul_le_mul_of_nonneg_left h1 hCop_nn]
      exact hY_le.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hball hCop_nn) h2)
    have hball_sig : ‖X (ℓ₀ + j) - measAdjoint A (A (X (ℓ₀ + j) - Xstar)) - Xstar‖ <
        Xstar.minPosSingularValue / 4 := by
      have h1 : ε ≤ Xstar.minPosSingularValue / (8 * M_op) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : C_op * ε < Xstar.minPosSingularValue / 4 := by
        have h3 : C_op * (Xstar.minPosSingularValue / (8 * M_op)) ≤
            Xstar.minPosSingularValue / 8 := by
          have hd : C_op / M_op ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
          calc C_op * (Xstar.minPosSingularValue / (8 * M_op))
              = (C_op / M_op) * (Xstar.minPosSingularValue / 8) := by ring_nf
            _ ≤ 1 * (Xstar.minPosSingularValue / 8) :=
                mul_le_mul_of_nonneg_right hd (by positivity)
            _ = Xstar.minPosSingularValue / 8 := one_mul _
        linarith [mul_le_mul_of_nonneg_left h1 hCop_nn]
      exact hY_le.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hball hCop_nn) h2)
    rcases le_total k s with hks | hsk
    · have hk1 : 1 ≤ k := by omega
      have hrk : Xstar.rank = k := hXstar_rk.trans (min_eq_left hks)
      have h1s := one_step_asymptotic_iht hk1 hXstar_mem hrk hsupp hX_in hball_mu_X hball_sig_X
        hball_mu hball_sig
      simpa only [X, ihtSeq_succ] using h1s
    · have hrk_s : Xstar.rank = s := hXstar_rk.trans (min_eq_right hsk)
      have hcard : Xstar.rank = Sstar.card := by rw [hrk_s, ← rowZeroCount_def, hsupp]
      have hPT_eq := fixedSupportTangentProj_eq_rowRestrict_of_rank_eq_card hcard
      let Y := X (ℓ₀ + j) - measAdjoint A (A (X (ℓ₀ + j) - Xstar))
      have hDY : rowHardThreshold s Y = rowRestrict Sstar Y :=
        rowHardThreshold_eq_rowRestrict_of_norm_sub_lt hsupp hball_mu
      have hrk_DY : (rowRestrict Sstar Y).rank ≤ k := by
        have hsub : (rowRestrict Sstar Y).nonzeroRowFinset ⊆ Sstar := by
          intro i hi; rw [Matrix.mem_nonzeroRowFinset_iff] at hi; obtain ⟨c, hc⟩ := hi
          by_contra hiS
          rw [rowRestrict_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hiS] at hc
          exact hc rfl
        have hle_s : (rowRestrict Sstar Y).rank ≤ s := by
          calc (rowRestrict Sstar Y).rank ≤ (rowRestrict Sstar Y).nonzeroRowFinset.card :=
                Matrix.rank_le_card_nonzeroRowFinset _
            _ ≤ Sstar.card := Finset.card_le_card hsub
            _ = s := by rw [← rowZeroCount_def, hsupp]
        exact hle_s.trans hsk
      have hstep_eq : X ((ℓ₀ + j) + 1) = rowRestrict Sstar Y := by
        change ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ ((ℓ₀ + j) + 1) = rowRestrict Sstar Y
        rw [ihtSeq_succ, ihtStep_def, one_smul, gradCostFunc_eq_sub_of_measurement]
        change quasiProj k s Y = rowRestrict Sstar Y
        rw [quasiProj_def, hDY, Matrix.bestRankApprox_eq_self_of_rank_le hrk_DY]
      have hX_supp : (X (ℓ₀ + j)).nonzeroRowFinset = Sstar :=
        nonzeroRowFinset_eq_of_mem_lowRankRowSparseSet_of_norm_sub_lt hX_in hsupp hball_mu_X
      have hX_rest : rowRestrict Sstar (X (ℓ₀ + j) - Xstar) = X (ℓ₀ + j) - Xstar :=
        rowRestrict_eq_self_of_subset fun i hi ↦ by
          rw [Matrix.mem_nonzeroRowFinset_iff] at hi; obtain ⟨c, hc⟩ := hi
          by_contra hiS
          have h0X : X (ℓ₀ + j) i c = 0 := by
            by_contra hne
            exact hiS (hX_supp ▸ ((X (ℓ₀ + j)).mem_nonzeroRowFinset_iff i).mpr ⟨c, hne⟩)
          have h0Xs : Xstar i c = 0 := by
            by_contra hne; exact hiS ((Xstar.mem_nonzeroRowFinset_iff i).mpr ⟨c, hne⟩)
          exact hc (by simp [h0X, h0Xs])
      have hdiff_eq : X ((ℓ₀ + j) + 1) - Xstar =
          P_T ((P_T (X (ℓ₀ + j) - Xstar)) - measAdjoint A (A (P_T (X (ℓ₀ + j) - Xstar)))) := by
        rw [hstep_eq, show rowRestrict Sstar Y - Xstar = rowRestrict Sstar (Y - Xstar) by
          ext i c; simp only [Matrix.sub_apply, rowRestrict_apply]
          split_ifs with hi
          · rfl
          · have h0 : Xstar i c = 0 := by
              by_contra hne; exact hi ((Xstar.mem_nonzeroRowFinset_iff i).mpr ⟨c, hne⟩)
            simp [h0]]
        rw [← hPT_eq (Y - Xstar), hPT_eq (X (ℓ₀ + j) - Xstar), hX_rest]
        congr 1; dsimp only [Y]; abel
      have hle_δ : ‖X ((ℓ₀ + j) + 1) - Xstar‖ ≤ δ * ‖X (ℓ₀ + j) - Xstar‖ := by
        rw [hdiff_eq]; exact norm_proj_sub_measAdjoint_comp_proj_le A P_T _
      have hnn : 0 ≤ C_lin * ‖X (ℓ₀ + j) - Xstar‖ ^ 2 :=
        mul_nonneg hC_nn (sq_nonneg _)
      calc ‖X ((ℓ₀ + j) + 1) - Xstar‖ ≤ δ * ‖X (ℓ₀ + j) - Xstar‖ := hle_δ
        _ ≤ δ * ‖X (ℓ₀ + j) - Xstar‖ + C_lin * ‖X (ℓ₀ + j) - Xstar‖ ^ 2 := by linarith
        _ = (δ + C_lin * ‖X (ℓ₀ + j) - Xstar‖) * ‖X (ℓ₀ + j) - Xstar‖ := by ring
  have hshift := asymptotic_rate_of_quad_step (e := fun j ↦ ‖X (ℓ₀ + j) - Xstar‖)
    hδ_nn hC_nn hε_pos hr_lt (fun _ ↦ norm_nonneg _)
    (fun j hj ↦ by
      have h1 := hstep (ℓ₀ + j) (Nat.le_add_right ℓ₀ j) hj
      rw [show (ℓ₀ + j) + 1 = ℓ₀ + (j + 1) by omega] at h1
      exact h1)
    (by rw [Nat.add_zero]; exact hinit)
  refine ⟨(Filter.tendsto_add_atTop_iff_nat ℓ₀).mp (hshift.1.congr fun j ↦ by simp [add_comm]),
    fun η hη ↦ ?_⟩
  have hev := hshift.2 η hη
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨J, hJ⟩ := hev
  refine ⟨ℓ₀ + J, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  have hJj : J ≤ J + j := Nat.le_add_right J j
  have h1 := hJ (J + j) hJj
  rw [show ℓ₀ + (J + j + 1) = (ℓ₀ + (J + j)) + 1 by omega, ← Nat.add_assoc ℓ₀ J j] at h1
  exact h1

/-- **Asymptotic convergence rate of Algorithm 2 (Riemannian IHT)** (Section 3.1, Prop. 3.3):
under the exact same assumptions as `asymptotic_rate_iht`, there exists `ε > 0` such that any
iterate sequence `(X_ℓ)` of Algorithm 2 with `α_ℓ = 1` entering `‖X_ℓ₀ - X^*‖_F ≤ ε`
converges to `X^*` with asymptotic rate `≤ δ`. -/
theorem asymptotic_rate_riemIht {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {k s : ℕ} (hk : 1 ≤ min k s)
    {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p}
    {Xstar : Matrix m n ℝ} (hXstar_mem : Xstar ∈ lowRankRowSparseSet k s m n)
    (hXstar_rk : Xstar.rank = min k s) (hsupp : rowZeroCount Xstar = s)
    (hδ : tangentSubspaceOpNorm A (fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (X₁ : Matrix m n ℝ) (ℓ₀ : ℕ),
      let X := fun ℓ ↦ Nat.iterate (riemIhtStep k s A (A Xstar) 1) ℓ X₁
      X ℓ₀ ∈ lowRankRowSparseSet k s m n → ‖X ℓ₀ - Xstar‖ ≤ ε →
        Filter.Tendsto (fun ℓ ↦ ‖X ℓ - Xstar‖) Filter.atTop (nhds 0) ∧
          ∀ η : ℝ, 0 < η → ∀ᶠ ℓ in Filter.atTop,
            ‖X (ℓ + 1) - Xstar‖ ≤
              (tangentSubspaceOpNorm A (fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset) +
                η) * ‖X ℓ - Xstar‖ := by
  have hne : Xstar.nonzeroRowFinset.Nonempty :=
    Finset.card_pos.mp (by rw [← rowZeroCount_def, hsupp]; omega)
  have hμ_pos : 0 < minNonzeroRowNorm Xstar := minNonzeroRowNorm_pos hne
  have hσ_pos : 0 < Xstar.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff_rank_pos.mpr (by rw [hXstar_rk]; exact hk)
  let Sstar := Xstar.nonzeroRowFinset
  let P_T := fixedSupportTangentProj Xstar Sstar
  let δ := tangentSubspaceOpNorm A P_T
  let C_op := subAdjointCompOpNorm A
  let K_lin : ℝ := 1 + C_op
  let C_riem : ℝ := (20 / Xstar.minPosSingularValue) * (K_lin + 1) ^ 2 +
    ((10 * C_op + 8) / Xstar.minPosSingularValue)
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hCop_nn : 0 ≤ C_op := subAdjointCompOpNorm_nonneg A
  have hC_nn : 0 ≤ C_riem := by positivity
  let M_lin : ℝ := K_lin + 1
  have hM_pos : 0 < M_lin := by linarith
  let ε : ℝ := min (minNonzeroRowNorm Xstar / (4 * M_lin))
    (min (Xstar.minPosSingularValue / (8 * M_lin)) ((1 - δ) / (2 * (C_riem + 1))))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hμ_pos (by positivity))
      (lt_min (div_pos hσ_pos (by positivity)) (div_pos (by linarith) (by positivity)))
  have hr_lt : δ + C_riem * ε < 1 := by
    have h1 : ε ≤ (1 - δ) / (2 * (C_riem + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : C_riem * ε ≤ C_riem * ((1 - δ) / (2 * (C_riem + 1))) :=
      mul_le_mul_of_nonneg_left h1 hC_nn
    have h3 : C_riem * ((1 - δ) / (2 * (C_riem + 1))) ≤ (1 - δ) / 2 := by
      have hdiv : C_riem / (C_riem + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hC_eq : C_riem * ((1 - δ) / (2 * (C_riem + 1))) =
          (C_riem / (C_riem + 1)) * ((1 - δ) / 2) := by field_simp [show C_riem + 1 ≠ 0 by linarith]
      rw [hC_eq]
      exact (mul_le_mul_of_nonneg_right hdiv (by linarith)).trans_eq (one_mul _)
    linarith
  refine ⟨ε, hε_pos, ?_⟩
  intro X₁ ℓ₀ X hX₀ hinit
  have hX_mem : ∀ j : ℕ, X (ℓ₀ + j) ∈ lowRankRowSparseSet k s m n := fun j ↦ by
    cases j with
    | zero => rw [Nat.add_zero]; exact hX₀
    | succ r =>
      have hsucc : X (ℓ₀ + (r + 1)) = riemIhtStep k s A (A Xstar) 1 (X (ℓ₀ + r)) := by
        simp only [X, show ℓ₀ + (r + 1) = (ℓ₀ + r) + 1 by omega, Function.iterate_succ_apply']
      rw [hsucc, riemIhtStep_def]
      exact quasiProj_mem_lowRankRowSparseSet _ _ _
  have hstep : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ‖X ℓ - Xstar‖ ≤ ε →
      ‖X (ℓ + 1) - Xstar‖ ≤ (δ + C_riem * ‖X ℓ - Xstar‖) * ‖X ℓ - Xstar‖ := by
    intro ℓ hℓ hball
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    have hX_in := hX_mem j
    have hball_mu_X : ‖X (ℓ₀ + j) - Xstar‖ < minNonzeroRowNorm Xstar / 2 := by
      have h1 : ε ≤ minNonzeroRowNorm Xstar / (4 * M_lin) := min_le_left _ _
      have h2 : minNonzeroRowNorm Xstar / (4 * M_lin) < minNonzeroRowNorm Xstar / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [hCop_nn]
      linarith
    have hball_sig_X : ‖X (ℓ₀ + j) - Xstar‖ < Xstar.minPosSingularValue / 2 := by
      have h1 : ε ≤ Xstar.minPosSingularValue / (8 * M_lin) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : Xstar.minPosSingularValue / (8 * M_lin) < Xstar.minPosSingularValue / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [hCop_nn]
      linarith
    have hAA_norm : ‖measAdjoint A (A (X (ℓ₀ + j) - Xstar))‖ ≤ K_lin * ‖X (ℓ₀ + j) - Xstar‖ := by
      have hid : measAdjoint A (A (X (ℓ₀ + j) - Xstar)) =
          (X (ℓ₀ + j) - Xstar) - ((X (ℓ₀ + j) - Xstar) - measAdjoint A (A (X (ℓ₀ + j) - Xstar))) :=
        by abel
      rw [hid]
      refine (norm_sub_le _ _).trans ?_
      linarith [frobenius_norm_sub_measAdjoint_comp_le A (X (ℓ₀ + j) - Xstar)]
    have hPT_nonexp : ‖Matrix.lowRankTangentProj (X (ℓ₀ + j))
          (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))‖ ≤
        K_lin * ‖X (ℓ₀ + j) - Xstar‖ := by
      have h := Matrix.matrixFrobNorm_lowRankTangentProj_le (X (ℓ₀ + j))
        (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))
      rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm] at h
      exact h.trans hAA_norm
    have hY_le : ‖X (ℓ₀ + j) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
          (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) - Xstar‖ ≤
        M_lin * ‖X (ℓ₀ + j) - Xstar‖ := by
      rw [show X (ℓ₀ + j) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
            (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) - Xstar =
          (X (ℓ₀ + j) - Xstar) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
            (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) by abel]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hball_mu_Y : ‖X (ℓ₀ + j) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
          (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) - Xstar‖ <
        minNonzeroRowNorm Xstar / 2 := by
      have h1 : ε ≤ minNonzeroRowNorm Xstar / (4 * M_lin) := min_le_left _ _
      have h2 : M_lin * ε ≤ minNonzeroRowNorm Xstar / 4 := by
        calc M_lin * ε ≤ M_lin * (minNonzeroRowNorm Xstar / (4 * M_lin)) :=
              mul_le_mul_of_nonneg_left h1 hM_pos.le
          _ = minNonzeroRowNorm Xstar / 4 := by field_simp [hM_pos.ne']
      exact hY_le.trans_lt
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hball hM_pos.le) (by linarith))
    have hball_sig_Y : ‖X (ℓ₀ + j) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
          (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) - Xstar‖ <
        Xstar.minPosSingularValue / 4 := by
      have h1 : ε ≤ Xstar.minPosSingularValue / (8 * M_lin) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : M_lin * ε ≤ Xstar.minPosSingularValue / 8 := by
        calc M_lin * ε ≤ M_lin * (Xstar.minPosSingularValue / (8 * M_lin)) :=
              mul_le_mul_of_nonneg_left h1 hM_pos.le
          _ = Xstar.minPosSingularValue / 8 := by field_simp [hM_pos.ne']
      exact hY_le.trans_lt
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hball hM_pos.le) (by linarith))
    rcases le_total k s with hks | hsk
    · have hk1 : 1 ≤ k := by omega
      have hrk : Xstar.rank = k := hXstar_rk.trans (min_eq_left hks)
      have h1s := one_step_asymptotic_riemIht hk1 hXstar_mem hrk hsupp hX_in hball_mu_X
        hball_sig_X hball_mu_Y hball_sig_Y
      simpa only [X, Function.iterate_succ_apply'] using h1s
    · have hk_s : 1 ≤ s := by omega
      have hrk_s : Xstar.rank = s := hXstar_rk.trans (min_eq_right hsk)
      have hcard_star : Xstar.rank = Sstar.card := by rw [hrk_s, ← rowZeroCount_def, hsupp]
      have hPT_eq := fixedSupportTangentProj_eq_rowRestrict_of_rank_eq_card hcard_star
      have hX_supp : (X (ℓ₀ + j)).nonzeroRowFinset = Sstar :=
        nonzeroRowFinset_eq_of_mem_lowRankRowSparseSet_of_norm_sub_lt hX_in hsupp hball_mu_X
      have hX_rk_le_s : (X (ℓ₀ + j)).rank ≤ s := by
        have h1 := Matrix.rank_le_card_nonzeroRowFinset (X (ℓ₀ + j))
        rw [← rowZeroCount_def] at h1
        exact h1.trans hX_in.2
      have hX_op : open scoped Matrix.Norms.L2Operator in
          ‖X (ℓ₀ + j) - Xstar‖ < Xstar.minPosSingularValue := by
        have hspec : Matrix.spectralNorm (X (ℓ₀ + j) - Xstar) ≤ ‖X (ℓ₀ + j) - Xstar‖ :=
          Matrix.spectralNorm_le_frobenius_norm _
        rw [Matrix.spectralNorm_eq_l2OpNorm] at hspec
        linarith [hball_sig_X]
      have hX_rk_s : (X (ℓ₀ + j)).rank = s :=
        Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue hrk_s hk_s hX_rk_le_s hX_op
      have hcard_X : (X (ℓ₀ + j)).rank = (X (ℓ₀ + j)).nonzeroRowFinset.card := by
        rw [hX_rk_s, hX_supp, ← rowZeroCount_def, hsupp]
      have hPT_X_eq := fixedSupportTangentProj_eq_rowRestrict_of_rank_eq_card hcard_X
      let Y := X (ℓ₀ + j) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
        (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))
      have hDY : rowHardThreshold s Y = rowRestrict Sstar Y :=
        rowHardThreshold_eq_rowRestrict_of_norm_sub_lt hsupp hball_mu_Y
      have hrk_DY : (rowRestrict Sstar Y).rank ≤ k := by
        have hsub : (rowRestrict Sstar Y).nonzeroRowFinset ⊆ Sstar := by
          intro i hi; rw [Matrix.mem_nonzeroRowFinset_iff] at hi; obtain ⟨c, hc⟩ := hi
          by_contra hiS
          rw [rowRestrict_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hiS] at hc
          exact hc rfl
        have hle_s : (rowRestrict Sstar Y).rank ≤ s := by
          calc (rowRestrict Sstar Y).rank ≤ (rowRestrict Sstar Y).nonzeroRowFinset.card :=
                Matrix.rank_le_card_nonzeroRowFinset _
            _ ≤ Sstar.card := Finset.card_le_card hsub
            _ = s := by rw [← rowZeroCount_def, hsupp]
        exact hle_s.trans hsk
      have hstep_eq : X ((ℓ₀ + j) + 1) = rowRestrict Sstar Y := by
        change (riemIhtStep k s A (A Xstar) 1)^[(ℓ₀ + j) + 1] X₁ = rowRestrict Sstar Y
        rw [Function.iterate_succ_apply', riemIhtStep_def, one_smul,
          gradCostFunc_eq_sub_of_measurement]
        change quasiProj k s Y = rowRestrict Sstar Y
        rw [quasiProj_def, hDY, Matrix.bestRankApprox_eq_self_of_rank_le hrk_DY]
      have hX_rest : rowRestrict Sstar (X (ℓ₀ + j) - Xstar) = X (ℓ₀ + j) - Xstar :=
        rowRestrict_eq_self_of_subset fun i hi ↦ by
          rw [Matrix.mem_nonzeroRowFinset_iff] at hi; obtain ⟨c, hc⟩ := hi
          by_contra hiS
          have h0X : X (ℓ₀ + j) i c = 0 := by
            by_contra hne
            exact hiS (hX_supp ▸ ((X (ℓ₀ + j)).mem_nonzeroRowFinset_iff i).mpr ⟨c, hne⟩)
          have h0Xs : Xstar i c = 0 := by
            by_contra hne; exact hiS ((Xstar.mem_nonzeroRowFinset_iff i).mpr ⟨c, hne⟩)
          exact hc (by simp [h0X, h0Xs])
      have hrest_PT_X : rowRestrict Sstar (Matrix.lowRankTangentProj (X (ℓ₀ + j))
            (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))) =
          rowRestrict Sstar (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) := by
        have h1 := hPT_X_eq (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))
        rw [fixedSupportTangentProj_apply, hX_supp] at h1
        exact h1
      have hdiff_eq : X ((ℓ₀ + j) + 1) - Xstar =
          P_T ((P_T (X (ℓ₀ + j) - Xstar)) - measAdjoint A (A (P_T (X (ℓ₀ + j) - Xstar)))) := by
        rw [hstep_eq, show rowRestrict Sstar Y - Xstar = rowRestrict Sstar (Y - Xstar) by
          ext i c; simp only [Matrix.sub_apply, rowRestrict_apply]
          split_ifs with hi
          · rfl
          · have h0 : Xstar i c = 0 := by
              by_contra hne; exact hi ((Xstar.mem_nonzeroRowFinset_iff i).mpr ⟨c, hne⟩)
            simp [h0]]
        have hY_rest : rowRestrict Sstar (Y - Xstar) =
            rowRestrict Sstar (X (ℓ₀ + j) - Xstar - measAdjoint A (A (X (ℓ₀ + j) - Xstar))) := by
          have hlin1 : rowRestrict Sstar ((X (ℓ₀ + j) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
                (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))) - Xstar) =
              rowRestrict Sstar (X (ℓ₀ + j) - Xstar) -
                rowRestrict Sstar (Matrix.lowRankTangentProj (X (ℓ₀ + j))
                  (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))) := by
            rw [show (X (ℓ₀ + j) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
                  (measAdjoint A (A (X (ℓ₀ + j) - Xstar)))) - Xstar =
                (X (ℓ₀ + j) - Xstar) - Matrix.lowRankTangentProj (X (ℓ₀ + j))
                  (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) by abel]
            exact (rowRestrictLinearMap m n Sstar).map_sub _ _
          have hlin2 : rowRestrict Sstar ((X (ℓ₀ + j) - Xstar) -
                measAdjoint A (A (X (ℓ₀ + j) - Xstar))) =
              rowRestrict Sstar (X (ℓ₀ + j) - Xstar) -
                rowRestrict Sstar (measAdjoint A (A (X (ℓ₀ + j) - Xstar))) :=
            (rowRestrictLinearMap m n Sstar).map_sub _ _
          dsimp only [Y]
          rw [hlin1, hlin2, hrest_PT_X]
        rw [hY_rest, ← hPT_eq, hPT_eq (X (ℓ₀ + j) - Xstar), hX_rest]
      have hle_δ : ‖X ((ℓ₀ + j) + 1) - Xstar‖ ≤ δ * ‖X (ℓ₀ + j) - Xstar‖ := by
        rw [hdiff_eq]; exact norm_proj_sub_measAdjoint_comp_proj_le A P_T _
      have hnn : 0 ≤ C_riem * ‖X (ℓ₀ + j) - Xstar‖ ^ 2 :=
        mul_nonneg hC_nn (sq_nonneg _)
      calc ‖X ((ℓ₀ + j) + 1) - Xstar‖ ≤ δ * ‖X (ℓ₀ + j) - Xstar‖ := hle_δ
        _ ≤ δ * ‖X (ℓ₀ + j) - Xstar‖ + C_riem * ‖X (ℓ₀ + j) - Xstar‖ ^ 2 := by linarith
        _ = (δ + C_riem * ‖X (ℓ₀ + j) - Xstar‖) * ‖X (ℓ₀ + j) - Xstar‖ := by ring
  have hshift := asymptotic_rate_of_quad_step (e := fun j ↦ ‖X (ℓ₀ + j) - Xstar‖)
    hδ_nn hC_nn hε_pos hr_lt (fun _ ↦ norm_nonneg _)
    (fun j hj ↦ by
      have h1 := hstep (ℓ₀ + j) (Nat.le_add_right ℓ₀ j) hj
      rw [show (ℓ₀ + j) + 1 = ℓ₀ + (j + 1) by omega] at h1
      exact h1)
    (by rw [Nat.add_zero]; exact hinit)
  refine ⟨(Filter.tendsto_add_atTop_iff_nat ℓ₀).mp (hshift.1.congr fun j ↦ by simp [add_comm]),
    fun η hη ↦ ?_⟩
  have hev := hshift.2 η hη
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨J, hJ⟩ := hev
  refine ⟨ℓ₀ + J, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  have hJj : J ≤ J + j := Nat.le_add_right J j
  have h1 := hJ (J + j) hJj
  rw [show ℓ₀ + (J + j + 1) = (ℓ₀ + (J + j)) + 1 by omega, ← Nat.add_assoc ℓ₀ J j] at h1
  exact h1

/-- Non-vacuous `3 × 2` (`k = 1 < s = 2`) benchmark witness verifying joint satisfiability of all
hypotheses in `local_linear_convergence_iht`, `asymptotic_rate_iht`, and
`asymptotic_rate_riemIht` on a genuine non-degenerate measurement operator with
`0 < δ < 1/2` and `0 < ‖I - A^* A‖`. -/
theorem exists_asymptotic_rate_benchmark_fin_3_2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 2))
      (Xstar X₀ : Matrix (Fin 3) (Fin 2) ℝ),
      Xstar ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) ∧
      Xstar.rank = min 1 2 ∧
      rowZeroCount Xstar = 2 ∧
      HasRowSparseLowRankRIP 3 6 A (1 / 4) ∧
      0 < subAdjointCompOpNorm A ∧
      X₀ ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) ∧
      ‖X₀ - Xstar‖ < minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A) ∧
      tangentSubspaceOpNorm A (fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset) < 1 := by
  let c₁ : ℝ := Real.sqrt (5 / 4)
  let c₂ : ℝ := Real.sqrt (3 / 4)
  let s₂ : ℝ := Real.sqrt 2
  have hc₁ : c₁ ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hc₂ : c₂ ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hs₂ : s₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let rowMap : Matrix (Fin 3) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 2) ℝ :=
    { toFun := fun Z ↦ Matrix.of fun i j ↦
        if i = 0 then Z 0 j
        else if i = 1 then (c₁ / s₂) * (Z 1 j + Z 2 j)
        else (c₂ / s₂) * (Z 1 j - Z 2 j)
      map_add' := fun Z₁ Z₂ ↦ by ext i j; fin_cases i <;> simp <;> ring
      map_smul' := fun t Z ↦ by ext i j; fin_cases i <;> simp <;> ring }
  let A : Matrix (Fin 3) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 2) :=
    (frobeniusEquiv (Fin 3) (Fin 2)).toLinearMap.comp rowMap
  have hrow_norm_sq : ∀ Z : Matrix (Fin 3) (Fin 2) ℝ,
      ‖rowMap Z‖ ^ 2 = ∑ j : Fin 2, (Z 0 j ^ 2 + Z 1 j ^ 2 + Z 2 j ^ 2 +
        (1 / 2 : ℝ) * (Z 1 j * Z 2 j)) := fun Z ↦ by
    rw [frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Fin.sum_univ_two]
    have hmul₁ : (c₁ / s₂) ^ 2 = 5 / 8 := by rw [div_pow, hc₁, hs₂]; norm_num
    have hmul₂ : (c₂ / s₂) ^ 2 = 3 / 8 := by rw [div_pow, hc₂, hs₂]; norm_num
    have hid (a b : ℝ) : (c₁ / s₂ * (a + b)) ^ 2 + (c₂ / s₂ * (a - b)) ^ 2 =
        a ^ 2 + b ^ 2 + (1 / 2 : ℝ) * (a * b) := by
      rw [mul_pow, mul_pow, hmul₁, hmul₂]; ring
    linarith [hid (Z 1 0) (Z 2 0), hid (Z 1 1) (Z 2 1)]
  have hZ_norm_sq : ∀ Z : Matrix (Fin 3) (Fin 2) ℝ,
      ‖Z‖ ^ 2 = ∑ j : Fin 2, (Z 0 j ^ 2 + Z 1 j ^ 2 + Z 2 j ^ 2) := fun Z ↦ by
    rw [frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  have hA_norm_sq : ∀ Z : Matrix (Fin 3) (Fin 2) ℝ,
      ‖A Z‖ ^ 2 = ‖Z‖ ^ 2 + (1 / 2 : ℝ) * ∑ j : Fin 2, Z 1 j * Z 2 j := fun Z ↦ by
    simp only [A, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, (frobeniusEquiv (Fin 3) (Fin 2)).norm_map,
      hrow_norm_sq, hZ_norm_sq, Fin.sum_univ_two]
    ring
  have hrip : HasRowSparseLowRankRIP 3 6 A (1 / 4) := by
    refine ⟨by norm_num, fun Z _ ↦ ?_⟩
    rw [hA_norm_sq, hZ_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 := abs_le.mp (show |Z 1 0 * Z 2 0| ≤ (Z 1 0 ^ 2 + Z 2 0 ^ 2) / 2 by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Z 1 0 + Z 2 0), sq_nonneg (Z 1 0 - Z 2 0)])
    have h1 := abs_le.mp (show |Z 1 1 * Z 2 1| ≤ (Z 1 1 ^ 2 + Z 2 1 ^ 2) / 2 by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Z 1 1 + Z 2 1), sq_nonneg (Z 1 1 - Z 2 1)])
    constructor <;> nlinarith [sq_nonneg (Z 0 0), sq_nonneg (Z 0 1)]
  have hAdj : ∀ Z : Matrix (Fin 3) (Fin 2) ℝ, measAdjoint A (A Z) = Matrix.of fun i j ↦
      if i = 0 then Z 0 j
      else if i = 1 then Z 1 j + (1 / 4 : ℝ) * Z 2 j
      else (1 / 4 : ℝ) * Z 1 j + Z 2 j := fun Z ↦ by
    apply ext_inner_right ℝ; intro W
    rw [inner_measAdjoint_left]
    change ⟪frobeniusEquiv (Fin 3) (Fin 2) (rowMap Z),
        frobeniusEquiv (Fin 3) (Fin 2) (rowMap W)⟫_ℝ = _
    rw [inner_frobeniusEquiv, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Fin.sum_univ_two]
    have hmul₁ : (c₁ / s₂) ^ 2 = 5 / 8 := by rw [div_pow, hc₁, hs₂]; norm_num
    have hmul₂ : (c₂ / s₂) ^ 2 = 3 / 8 := by rw [div_pow, hc₂, hs₂]; norm_num
    have hid (z₁ z₂ w₁ w₂ : ℝ) :
        (c₁ / s₂ * (z₁ + z₂)) * (c₁ / s₂ * (w₁ + w₂)) +
          (c₂ / s₂ * (z₁ - z₂)) * (c₂ / s₂ * (w₁ - w₂)) =
        (z₁ + (1 / 4 : ℝ) * z₂) * w₁ + ((1 / 4 : ℝ) * z₁ + z₂) * w₂ := by
      calc (c₁ / s₂ * (z₁ + z₂)) * (c₁ / s₂ * (w₁ + w₂)) +
            (c₂ / s₂ * (z₁ - z₂)) * (c₂ / s₂ * (w₁ - w₂))
          = (c₁ / s₂) ^ 2 * ((z₁ + z₂) * (w₁ + w₂)) +
              (c₂ / s₂) ^ 2 * ((z₁ - z₂) * (w₁ - w₂)) := by ring
        _ = (5 / 8 : ℝ) * ((z₁ + z₂) * (w₁ + w₂)) + (3 / 8 : ℝ) * ((z₁ - z₂) * (w₁ - w₂)) := by
              rw [hmul₁, hmul₂]
        _ = _ := by ring
    linarith [hid (Z 1 0) (Z 2 0) (W 1 0) (W 2 0), hid (Z 1 1) (Z 2 1) (W 1 1) (W 2 1)]
  have hI_sub : ∀ Z : Matrix (Fin 3) (Fin 2) ℝ, Z - measAdjoint A (A Z) = Matrix.of fun i j ↦
      if i = 0 then 0 else if i = 1 then -(1 / 4 : ℝ) * Z 2 j else -(1 / 4 : ℝ) * Z 1 j :=
    fun Z ↦ by ext i j; rw [Matrix.sub_apply, hAdj]; fin_cases i <;> simp
  have hop_pos : 0 < subAdjointCompOpNorm A := by
    let E1 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 0]]
    have hE1_sub : ‖E1 - measAdjoint A (A E1)‖ = 1 / 4 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hI_sub, frobenius_norm_sq_eq_sum_entries,
        Fin.sum_univ_three]
      simp only [Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      have h10 : E1 1 0 = 1 := rfl
      have h11 : E1 1 1 = 0 := rfl
      have h20 : E1 2 0 = 0 := rfl
      have h21 : E1 2 1 = 0 := rfl
      have hsum : (0 : ℝ) ^ 2 + 0 ^ 2 +
          ((-(1 / 4) * E1 2 0) ^ 2 + (-(1 / 4) * E1 2 1) ^ 2) +
          ((-(1 / 4) * E1 1 0) ^ 2 + (-(1 / 4) * E1 1 1) ^ 2) = (1 / 4) ^ 2 := by
        rw [h10, h11, h20, h21]; norm_num
      rw [hsum, Real.sqrt_sq (by norm_num)]
    have hle := frobenius_norm_sub_measAdjoint_comp_le A E1
    have hE1_norm : ‖E1‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg E1), frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three]
      simp [E1, Fin.sum_univ_two]
    rw [hE1_sub, hE1_norm, mul_one] at hle
    linarith
  have hop_le : subAdjointCompOpNorm A ≤ 1 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    let Z : Matrix (Fin 3) (Fin 2) ℝ := (frobeniusEquiv (Fin 3) (Fin 2)).symm v
    have hv_eq' : v = frobeniusEquiv (Fin 3) (Fin 2) Z := by simp [Z]
    have h1 : subAdjointCompCLM A v = frobeniusEquiv (Fin 3) (Fin 2) (Z - measAdjoint A (A Z)) := by
      rw [hv_eq', subAdjointCompCLM_apply]
    rw [h1, (frobeniusEquiv (Fin 3) (Fin 2)).norm_map]
    change ‖Z - measAdjoint A (A Z)‖ ≤ (1 / 4 : ℝ) * ‖v‖
    have hv_eq : ‖v‖ = ‖Z‖ := by rw [hv_eq', (frobeniusEquiv (Fin 3) (Fin 2)).norm_map]
    rw [hv_eq]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hI_sub, mul_pow, frobenius_norm_sq_eq_sum_entries, frobenius_norm_sq_eq_sum_entries]
    simp only [Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, zero_pow two_ne_zero, zero_add]
    nlinarith [sq_nonneg (Z 0 0), sq_nonneg (Z 0 1)]
  let col0 (a0 a1 a2 : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then a0 else if i = 1 then a1 else a2) else 0
  let vec3 (a0 a1 a2 : ℝ) : Fin 3 → ℝ := fun i ↦
    if i = 0 then a0 else if i = 1 then a1 else a2
  let vec2 (b0 b1 : ℝ) : Fin 2 → ℝ := fun j ↦ if j = 0 then b0 else b1
  let Xstar : Matrix (Fin 3) (Fin 2) ℝ := col0 2 1 0
  let X₀ : Matrix (Fin 3) (Fin 2) ℝ := col0 2 (3 / 2) 0
  have hXstar_rk : Xstar.rank = 1 := by
    have hle : Xstar.rank ≤ 1 := by
      have hEq : Xstar = Matrix.vecMulVec (vec3 2 1 0) (vec2 1 0) := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [Xstar, col0, vec3, vec2, Matrix.vecMulVec_apply]
      exact hEq ▸ Matrix.rank_vecMulVec_le _ _
    have hpos : 0 < Xstar.rank := by
      by_contra h0
      have hr0 : Xstar.rank = 0 := by omega
      have hzero : Xstar = 0 := by
        have hfr : Module.finrank ℝ (LinearMap.range Xstar.toEuclideanLin) = 0 := by
          rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hr0
        rw [Submodule.finrank_eq_zero] at hfr
        apply Matrix.toEuclideanLin.injective
        apply LinearMap.ext; intro v
        have hm := LinearMap.mem_range_self Xstar.toEuclideanLin v
        rw [hfr] at hm
        simpa using hm
      have h00 : Xstar 0 0 = 0 := by rw [hzero]; rfl
      simp only [Xstar, col0, Matrix.of_apply, Fin.isValue, ↓reduceIte] at h00
      norm_num at h00
    omega
  have hXstar_supp : Xstar.nonzeroRowFinset = {0, 1} := by
    ext i; fin_cases i <;> simp [Xstar, col0, Matrix.mem_nonzeroRowFinset_iff]
  have hXstar_cnt : rowZeroCount Xstar = 2 := by rw [rowZeroCount_def, hXstar_supp]; decide
  have hX₀_rk : X₀.rank ≤ 1 := by
    have hEq : X₀ = Matrix.vecMulVec (vec3 2 (3 / 2) 0) (vec2 1 0) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [X₀, col0, vec3, vec2, Matrix.of_apply, Matrix.vecMulVec_apply,
          Fin.isValue] <;>
        norm_num
    exact hEq ▸ Matrix.rank_vecMulVec_le _ _
  have hX₀_supp : X₀.nonzeroRowFinset = {0, 1} := by
    ext i; fin_cases i <;> simp [X₀, col0, Matrix.mem_nonzeroRowFinset_iff]
  have hX₀_cnt : rowZeroCount X₀ = 2 := by rw [rowZeroCount_def, hX₀_supp]; decide
  have hμ : minNonzeroRowNorm Xstar = 1 := by
    have h0 : Xstar.rowL2Norm 0 = 2 := by
      rw [Matrix.rowL2Norm_def, Fin.sum_univ_two]
      simp only [Xstar, col0, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : Xstar.rowL2Norm 1 = 1 := by
      rw [Matrix.rowL2Norm_def, Fin.sum_univ_two]
      simp only [Xstar, col0, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      norm_num
    have hne : Xstar.nonzeroRowFinset.Nonempty := ⟨1, by rw [hXstar_supp]; simp⟩
    have hd : minNonzeroRowNorm Xstar = Xstar.nonzeroRowFinset.inf' hne Xstar.rowL2Norm := by
      rw [minNonzeroRowNorm_def]; split_ifs; rfl
    rw [hd]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (by rw [hXstar_supp]; simp :
        (1 : Fin 3) ∈ Xstar.nonzeroRowFinset)).trans_eq h1
    · rw [Finset.le_inf'_iff]; intro i hi
      rw [hXstar_supp] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> linarith
  have hX₀_dist : ‖X₀ - Xstar‖ = 1 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three]
    simp only [Matrix.sub_apply, Fin.sum_univ_two, X₀, Xstar, col0, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hrip2 : HasRowSparseLowRankRIP 2 2 A (1 / 4) :=
    hrip.mono_set (by norm_num) (by norm_num)
  have hδ_tan :
      tangentSubspaceOpNorm A (fixedSupportTangentProj Xstar Xstar.nonzeroRowFinset) < 1 := by
    have hle := delta_tangentSubspace_le_rip hrip2 (by rw [hXstar_rk]) hXstar_cnt
    linarith
  have hXstar_sp : Xstar ∈ rowSparseSet 2 (Fin 3) (Fin 2) := by
    change rowZeroCount Xstar ≤ 2; rw [hXstar_cnt]
  have hX₀_sp : X₀ ∈ rowSparseSet 2 (Fin 3) (Fin 2) := by
    change rowZeroCount X₀ ≤ 2; rw [hX₀_cnt]
  have hXstar_mem : Xstar ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) :=
    ⟨hXstar_rk.le, hXstar_sp⟩
  have hX₀_mem : X₀ ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) :=
    ⟨hX₀_rk, hX₀_sp⟩
  refine ⟨A, Xstar, X₀, hXstar_mem, by rw [hXstar_rk]; decide, hXstar_cnt,
    hrip, hop_pos, hX₀_mem, ?_, hδ_tan⟩
  rw [hX₀_dist, hμ]
  have hlt : (1 : ℝ) / 2 < 1 / (2 * (1 / 4)) := by norm_num
  have hdiv : (1 : ℝ) / (2 * (1 / 4)) ≤ 1 / (2 * subAdjointCompOpNorm A) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

end AsymptoticRates


end Papers.arxiv_2103_02356

end
