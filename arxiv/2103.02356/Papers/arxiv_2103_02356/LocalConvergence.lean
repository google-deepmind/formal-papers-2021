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

public import Papers.arxiv_2103_02356.IHTAlgorithms

/-!
# RIP Bounds and Local Linear Convergence of IHT (`arXiv:2103.02356v2`)

Formalizes the Restricted Isometry Property (RIP) on `\mathcal{M}_{k,s}`, the subspace
spectral-norm bound `‖P_V (I - A^* A) P_V‖ ≤ δ_{r,t}`, local linear convergence of Algorithm 1
(Corollary 2.5, including the non-strict boundary `‖X_0 - X^*‖_F ≤ μ / (2 ‖I - A^* A‖)`), the
degenerate exact-isometry case `A^* A = I`, and a `3 × 2` boundary witness at
`‖X_0 - X^*‖_F = μ / (2 ‖I - A^* A‖)`.

## Main declarations

- `HasRowSparseLowRankRIP`, `abs_inner_sub_measAdjoint_comp_le_of_rip`,
  `norm_orthogonalProjection_sub_measAdjoint_comp_le_of_rip`.
- `local_linear_convergence_iht_step`, `local_linear_convergence_iht`,
  `local_linear_convergence_iht_of_lt`, `local_linear_convergence_iht_of_adjoint_comp_eq_id`,
  `exists_local_convergence_iht_boundary_witness`.

## Source correspondence (`main.tex`, `arXiv:2103.02356v2`)

- RIP & Corollary 2.5 (`\label{cor: local convergence IHT}`, lines 338–372):
  `HasRowSparseLowRankRIP`, `norm_orthogonalProjection_sub_measAdjoint_comp_le_of_rip`,
  `local_linear_convergence_iht_step`, `local_linear_convergence_iht`,
  `local_linear_convergence_iht_of_lt`, `local_linear_convergence_iht_of_adjoint_comp_eq_id`,
  `exists_local_convergence_iht_boundary_witness`.

## Formalization notes

- Local convergence neighborhood (`\label{cor: local convergence IHT}`, `main.tex`, ll. 353–359,
  371): dividing by `‖I - A^* A‖` assumes `0 < ‖I - A^* A‖` (when `A^* A = I`, Algorithm 1
  recovers `X^*` in one step for every `X_0`, formalized in
  `local_linear_convergence_iht_of_adjoint_comp_eq_id`), and at the non-strict boundary
  `‖X_0 - X^*‖_F ≤ μ / (2 ‖I - A^* A‖)` the intermediate point satisfies `‖Y - X^*‖_F ≤ μ / 2`
  (non-strict), requiring the `≤ μ / 2` local projection optimality theorem
  `quasiProj_mem_metricProjSet_lowRankRowSparseSet_of_norm_sub_le` (`1 ≤ s`) rather than only the
  strict `< μ / 2` statement of Lemma 2.4.
-/

@[expose] public section

noncomputable section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2103_02356

/-! ### 2. RIP and Local Linear Convergence of Algorithm 1 -/
section RIPAndLocalIHT

/-- `δ`-Restricted Isometry Property on `\mathcal{M}_{k,s}`:
`(1 - δ) ‖X‖_F^2 ≤ ‖A X‖^2 ≤ (1 + δ) ‖X‖_F^2` for all `X ∈ \mathcal{M}_{k,s}`. -/
def HasRowSparseLowRankRIP {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (k s : ℕ) (A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ X ∈ lowRankRowSparseSet k s m n,
    (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2

@[simp, grind =]
theorem hasRowSparseLowRankRIP_iff {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {k s : ℕ} {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {δ : ℝ} :
    HasRowSparseLowRankRIP k s A δ ↔ 0 ≤ δ ∧ ∀ X ∈ lowRankRowSparseSet k s m n,
      (1 - δ) * ‖X‖ ^ 2 ≤ ‖A X‖ ^ 2 ∧ ‖A X‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2 := Iff.rfl

theorem HasRowSparseLowRankRIP.mono_set {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {k₁ k₂ s₁ s₂ : ℕ} (hk : k₁ ≤ k₂) (hs : s₁ ≤ s₂)
    {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {δ : ℝ}
    (hrip : HasRowSparseLowRankRIP k₂ s₂ A δ) : HasRowSparseLowRankRIP k₁ s₁ A δ :=
  ⟨hrip.1, fun X hX ↦ hrip.2 X ⟨hX.1.trans hk, hX.2.trans hs⟩⟩

/-- **Subspace spectral norm bound from RIP** (`\label{cor: local convergence IHT}` proof step):
for any subspace `V ⊆ \mathcal{M}_{r,t}`, if `A` satisfies `δ`-RIP on `\mathcal{M}_{r,t}`, then
the restricted self-adjoint operator `P_V (I - A^* A) P_V` has operator norm at most `δ` on `V`. -/
theorem abs_inner_sub_measAdjoint_comp_le_of_rip {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {r t : ℕ} {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {δ : ℝ}
    (hrip : HasRowSparseLowRankRIP r t A δ) {X : Matrix m n ℝ}
    (hX : X ∈ lowRankRowSparseSet r t m n) :
    |⟪X, X - measAdjoint A (A X)⟫_ℝ| ≤ δ * ‖X‖ ^ 2 := by
  have hnorm : ‖A X‖ ^ 2 = ⟪X, measAdjoint A (A X)⟫_ℝ := by
    rw [inner_measAdjoint_right, real_inner_self_eq_norm_sq]
  have hsub : ⟪X, X - measAdjoint A (A X)⟫_ℝ = ‖X‖ ^ 2 - ‖A X‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
  rw [hsub, abs_le]; obtain ⟨hlo, hhi⟩ := hrip.2 X hX; constructor <;> linarith

/-- Operator-norm bound on `V`: `∀ X ∈ V, ‖P_V (X - A^* A X)‖_F ≤ δ ‖X‖_F` whenever `V` is a
subspace inside `\mathcal{M}_{r,t}`. -/
theorem norm_orthogonalProjection_sub_measAdjoint_comp_le_of_rip {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] {r t : ℕ} {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p}
    {δ : ℝ} (hrip : HasRowSparseLowRankRIP r t A δ) (V : Submodule ℝ (Matrix m n ℝ))
    (hV : ∀ X ∈ V, X ∈ lowRankRowSparseSet r t m n)
    {P_V : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hPV_mem : ∀ Z, P_V Z ∈ V)
    (hPV_orth : ∀ Z (W : Matrix m n ℝ), W ∈ V → ⟪Z - P_V Z, W⟫_ℝ = 0)
    {X : Matrix m n ℝ} (hX : X ∈ V) :
    ‖P_V (X - measAdjoint A (A X))‖ ≤ δ * ‖X‖ := by
  let Y := P_V (X - measAdjoint A (A X))
  by_cases hY0 : Y = 0
  · change ‖Y‖ ≤ _; rw [hY0, norm_zero]; exact mul_nonneg hrip.1 (norm_nonneg _)
  have hY_mem : Y ∈ V := hPV_mem _
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
  have hY_sq : ‖Y‖ ^ 2 = ⟪Y, X - measAdjoint A (A X)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have h0 := hPV_orth (X - measAdjoint A (A X)) Y hY_mem
    rw [inner_sub_left] at h0
    change ⟪X - measAdjoint A (A X), Y⟫_ℝ - ⟪Y, Y⟫_ℝ = 0 at h0
    rw [real_inner_comm] at h0
    linarith
  by_cases hX0 : X = 0
  · subst hX0; simp only [map_zero, sub_self, inner_zero_right] at hY_sq
    nlinarith
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  let u : Matrix m n ℝ := ‖X‖⁻¹ • X
  let v : Matrix m n ℝ := ‖Y‖⁻¹ • Y
  have hu_mem : u ∈ V := V.smul_mem _ hX
  have hv_mem : v ∈ V := V.smul_mem _ hY_mem
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hX_pos.ne']
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hY_pos.ne']
  have hT_symm : ∀ a b : Matrix m n ℝ,
      ⟪a, b - measAdjoint A (A b)⟫_ℝ = ⟪a - measAdjoint A (A a), b⟫_ℝ := fun a b ↦ by
    rw [inner_sub_right, inner_sub_left, measAdjoint_comp_self_symmetric]
  have hpol_id : 4 * ⟪u, v - measAdjoint A (A v)⟫_ℝ =
      ⟪u + v, (u + v) - measAdjoint A (A (u + v))⟫_ℝ -
        ⟪u - v, (u - v) - measAdjoint A (A (u - v))⟫_ℝ := by
    let T : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ := LinearMap.id - (measAdjoint A).comp A
    have hT_eq : ∀ a : Matrix m n ℝ, a - measAdjoint A (A a) = T a := fun _ ↦ rfl
    have h1 : ⟪frobeniusEquiv m n u, frobeniusEquiv m n (T v)⟫_ℝ =
        ⟪frobeniusEquiv m n (T u), frobeniusEquiv m n v⟫_ℝ := by
      rw [inner_frobeniusEquiv, inner_frobeniusEquiv]; exact hT_symm u v
    have h2 : ⟪frobeniusEquiv m n v, frobeniusEquiv m n (T u)⟫_ℝ =
        ⟪frobeniusEquiv m n u, frobeniusEquiv m n (T v)⟫_ℝ := by
      rw [real_inner_comm, ← h1]
    rw [hT_eq, hT_eq, hT_eq, T.map_add, T.map_sub, ← inner_frobeniusEquiv,
      ← inner_frobeniusEquiv (u + v), ← inner_frobeniusEquiv (u - v),
      map_add, map_add, map_sub, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    rw [h2]
    linarith
  have huv_abs : |4 * ⟪u, v - measAdjoint A (A v)⟫_ℝ| ≤ 4 * δ := by
    rw [hpol_id]
    have h1 := abs_inner_sub_measAdjoint_comp_le_of_rip hrip (hV _ (V.add_mem hu_mem hv_mem))
    have h2 := abs_inner_sub_measAdjoint_comp_le_of_rip hrip (hV _ (V.sub_mem hu_mem hv_mem))
    have hpar : ‖frobeniusEquiv m n u + frobeniusEquiv m n v‖ ^ 2 +
        ‖frobeniusEquiv m n u - frobeniusEquiv m n v‖ ^ 2 =
        2 * (‖frobeniusEquiv m n u‖ ^ 2 + ‖frobeniusEquiv m n v‖ ^ 2) :=
      parallelogram_law_with_norm ℝ (frobeniusEquiv m n u) (frobeniusEquiv m n v)
    rw [← map_add, ← map_sub, (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map,
      (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map, hu_norm, hv_norm] at hpar
    have hbound : δ * ‖u + v‖ ^ 2 + δ * ‖u - v‖ ^ 2 = 4 * δ := by
      calc δ * ‖u + v‖ ^ 2 + δ * ‖u - v‖ ^ 2 = δ * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
        _ = δ * (2 * (1 ^ 2 + 1 ^ 2)) := by rw [hpar]
        _ = 4 * δ := by ring
    calc |⟪u + v, u + v - measAdjoint A (A (u + v))⟫_ℝ -
            ⟪u - v, u - v - measAdjoint A (A (u - v))⟫_ℝ|
        ≤ |⟪u + v, u + v - measAdjoint A (A (u + v))⟫_ℝ| +
            |⟪u - v, u - v - measAdjoint A (A (u - v))⟫_ℝ| := abs_sub _ _
      _ ≤ δ * ‖u + v‖ ^ 2 + δ * ‖u - v‖ ^ 2 := add_le_add h1 h2
      _ = 4 * δ := hbound
  have huv_le : ⟪u, v - measAdjoint A (A v)⟫_ℝ ≤ δ := by linarith [(abs_le.mp huv_abs).2]
  have hscaled : ⟪X, Y - measAdjoint A (A Y)⟫_ℝ =
      ‖X‖ * ‖Y‖ * ⟪u, v - measAdjoint A (A v)⟫_ℝ := by
    let T : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ := LinearMap.id - (measAdjoint A).comp A
    have hT_eq : ∀ a : Matrix m n ℝ, a - measAdjoint A (A a) = T a := fun _ ↦ rfl
    have hX_eq : X = ‖X‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hX_pos.ne']
    have hY_eq : Y = ‖Y‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hY_pos.ne']
    have he1 : frobeniusEquiv m n X = ‖X‖ • frobeniusEquiv m n u := by
      conv_lhs => rw [hX_eq]
      exact (frobeniusEquiv m n).map_smul ‖X‖ u
    have he2 : frobeniusEquiv m n (T Y) = ‖Y‖ • frobeniusEquiv m n (T v) := by
      conv_lhs => rw [hY_eq, T.map_smul]
      exact (frobeniusEquiv m n).map_smul ‖Y‖ (T v)
    rw [hT_eq, hT_eq, ← inner_frobeniusEquiv, he1, he2, inner_smul_left, inner_smul_right,
      inner_frobeniusEquiv]
    simp only [conj_trivial]; ring
  rw [hT_symm] at hscaled
  have hle : ‖Y‖ ^ 2 ≤ ‖X‖ * ‖Y‖ * δ := by
    rw [hY_sq, real_inner_comm, hscaled]
    nlinarith [mul_le_mul_of_nonneg_left huv_le (mul_nonneg hX_pos.le hY_pos.le)]
  change ‖Y‖ ≤ δ * ‖X‖
  nlinarith

/-- One-step local contraction for Algorithm 1 (`\label{cor: local convergence IHT}`):
when `1 ≤ s`, `‖X - X^*‖_F ≤ μ / (2 ‖I - A^* A‖)`, and `δ_{3k,3s} < 1/2`, one step
`X_next = P_{k,s}(X - A^* A (X - X^*))` satisfies
`‖X_next - X^*‖_F ≤ 2 * δ_{3k,3s} * ‖X - X^*‖_F`. -/
theorem local_linear_convergence_iht_step {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {k s : ℕ} (hs : 1 ≤ s) {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {δ : ℝ}
    (hrip : HasRowSparseLowRankRIP (3 * k) (3 * s) A δ)
    {Xstar X : Matrix m n ℝ} (hXstar : Xstar ∈ lowRankRowSparseSet k s m n)
    (hsupp : rowZeroCount Xstar = s) (hX : X ∈ lowRankRowSparseSet k s m n)
    (hball : ‖X - measAdjoint A (A (X - Xstar)) - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2) :
    ‖ihtStep k s A (A Xstar) 1 X - Xstar‖ ≤ 2 * δ * ‖X - Xstar‖ := by
  classical
  let Y := X - measAdjoint A (A (X - Xstar))
  let Xnext := ihtStep k s A (A Xstar) 1 X
  have hXnext_def : Xnext = quasiProj k s Y := by
    simp only [Xnext, ihtStep_def, Y, one_smul, gradCostFunc_eq_sub_of_measurement]
  have hXnext_opt : Xnext ∈ NormedSpace.metricProjSet (lowRankRowSparseSet k s m n) Y := by
    rw [hXnext_def]
    exact quasiProj_mem_metricProjSet_lowRankRowSparseSet_of_norm_sub_le hs hXstar hsupp hball
  have hXnext_mem : Xnext ∈ lowRankRowSparseSet k s m n := hXnext_opt.1
  have hmin : ‖Y - Xnext‖ ≤ ‖Y - Xstar‖ := by
    simpa [dist_eq_norm] using ((NormedSpace.mem_metricProjSet_iff_forall_dist_le
      (lowRankRowSparseSet_nonempty k s m n)).mp hXnext_opt).2 Xstar hXstar
  have hmin_sq := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have hsplit : Y - Xnext = (Y - Xstar) - (Xnext - Xstar) := by abel
  rw [hsplit, ← (frobeniusEquiv m n).norm_map, ← (frobeniusEquiv m n).norm_map (Y - Xstar),
    map_sub, norm_sub_sq_real, (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map,
    inner_frobeniusEquiv] at hmin_sq
  have hinner_sq : ‖Xnext - Xstar‖ ^ 2 ≤ 2 * ⟪Xnext - Xstar, Y - Xstar⟫_ℝ := by
    rw [real_inner_comm]; linarith
  let W := Xnext - Xstar
  let V : Submodule ℝ (Matrix m n ℝ) := Submodule.span ℝ {Xnext, X, Xstar}
  have hV_sub : ∀ Z ∈ V, Z ∈ lowRankRowSparseSet (3 * k) (3 * s) m n := by
    intro Z hZ
    have hZ_sum : ∃ c₁ c₂ c₃ : ℝ, Z = c₁ • Xnext + c₂ • X + c₃ • Xstar := by
      have hm := Submodule.mem_span_insert.mp hZ
      obtain ⟨c₁, Z', hZ', rfl⟩ := hm
      have hm2 := Submodule.mem_span_pair.mp hZ'
      obtain ⟨c₂, c₃, rfl⟩ := hm2
      exact ⟨c₁, c₂, c₃, (add_assoc _ _ _).symm⟩
    obtain ⟨c₁, c₂, c₃, rfl⟩ := hZ_sum
    exact linearCombo_three_mem_lowRankRowSparseSet c₁ c₂ c₃ hXnext_mem hX hXstar
  have hW_memV : W ∈ V :=
    V.sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have hXsub_memV : X - Xstar ∈ V :=
    V.sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  let VE : Submodule ℝ (EuclideanSpace ℝ (m × n)) := V.map (frobeniusEquiv m n).toLinearMap
  let P_V : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ :=
    (frobeniusEquiv m n).symm.toLinearMap.comp
      (VE.starProjection.toLinearMap.comp (frobeniusEquiv m n).toLinearMap)
  have hPV_mem : ∀ Z, P_V Z ∈ V := fun Z ↦ by
    have hmem := VE.starProjection_apply_mem (frobeniusEquiv m n Z)
    rw [Submodule.mem_map] at hmem
    obtain ⟨U, hUV, hUe⟩ := hmem
    change (frobeniusEquiv m n).symm (VE.starProjection (frobeniusEquiv m n Z)) ∈ V
    rw [← hUe]
    convert hUV using 1
    ext i j; simp
  have hPV_orth : ∀ Z W', W' ∈ V → ⟪Z - P_V Z, W'⟫_ℝ = 0 := fun Z W' hW' ↦ by
    have hW'E : frobeniusEquiv m n W' ∈ VE := Submodule.mem_map_of_mem hW'
    have h0 := VE.starProjection_inner_eq_zero (frobeniusEquiv m n Z) (frobeniusEquiv m n W') hW'E
    rw [← inner_frobeniusEquiv (Z - P_V Z) W', map_sub]
    have hPZ : frobeniusEquiv m n (P_V Z) = VE.starProjection (frobeniusEquiv m n Z) := by
      ext ⟨i, j⟩; rfl
    rw [hPZ]
    exact h0
  have hproj_bound : ‖P_V ((X - Xstar) - measAdjoint A (A (X - Xstar)))‖ ≤ δ * ‖X - Xstar‖ :=
    norm_orthogonalProjection_sub_measAdjoint_comp_le_of_rip hrip V hV_sub hPV_mem hPV_orth
      hXsub_memV
  have hY_eq : Y - Xstar = (X - Xstar) - measAdjoint A (A (X - Xstar)) := by
    simp only [Y]; abel
  have hinner_proj : ⟪W, Y - Xstar⟫_ℝ =
      ⟪W, P_V ((X - Xstar) - measAdjoint A (A (X - Xstar)))⟫_ℝ := by
    rw [hY_eq]
    have h0 := hPV_orth ((X - Xstar) - measAdjoint A (A (X - Xstar))) W hW_memV
    rw [← inner_frobeniusEquiv, map_sub, inner_sub_left, inner_frobeniusEquiv,
      inner_frobeniusEquiv] at h0
    have hcomm1 : ⟪W, (X - Xstar) - measAdjoint A (A (X - Xstar))⟫_ℝ =
        ⟪(X - Xstar) - measAdjoint A (A (X - Xstar)), W⟫_ℝ := by
      rw [← inner_frobeniusEquiv, real_inner_comm, inner_frobeniusEquiv]
    have hcomm2 : ⟪W, P_V ((X - Xstar) - measAdjoint A (A (X - Xstar)))⟫_ℝ =
        ⟪P_V ((X - Xstar) - measAdjoint A (A (X - Xstar))), W⟫_ℝ := by
      rw [← inner_frobeniusEquiv, real_inner_comm, inner_frobeniusEquiv]
    rw [hcomm1, hcomm2]
    linarith
  have hcs : ⟪W, Y - Xstar⟫_ℝ ≤ ‖W‖ * (δ * ‖X - Xstar‖) := by
    rw [hinner_proj]
    have hcs_e : ⟪frobeniusEquiv m n W,
        frobeniusEquiv m n (P_V ((X - Xstar) - measAdjoint A (A (X - Xstar))))⟫_ℝ ≤
        ‖frobeniusEquiv m n W‖ *
          ‖frobeniusEquiv m n (P_V ((X - Xstar) - measAdjoint A (A (X - Xstar))))‖ :=
      real_inner_le_norm _ _
    rw [inner_frobeniusEquiv, (frobeniusEquiv m n).norm_map, (frobeniusEquiv m n).norm_map] at hcs_e
    exact hcs_e.trans (mul_le_mul_of_nonneg_left hproj_bound (norm_nonneg _))
  by_cases hW0 : W = 0
  · change ‖W‖ ≤ _
    rw [hW0, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hrip.1) (norm_nonneg _)
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW0
  change ‖W‖ ^ 2 ≤ 2 * ⟪W, Y - Xstar⟫_ℝ at hinner_sq
  have hmul : ‖W‖ ^ 2 ≤ ‖W‖ * (2 * δ * ‖X - Xstar‖) := by linarith
  change ‖W‖ ≤ 2 * δ * ‖X - Xstar‖
  nlinarith

/-- **Local linear convergence of Algorithm 1** (`\label{cor: local convergence IHT}`):
under `1 ≤ s`, `δ_{3k,3s} < 1/2`, `0 < ‖I - A^* A‖`, and initial proximity
`‖X₀ - X^*‖_F ≤ μ / (2 ‖I - A^* A‖)`, every iterate `X_ℓ` generated by Algorithm 1 with constant
step size `α = 1` satisfies `‖X_{ℓ+1} - X^*‖_F ≤ 2 * δ_{3k,3s} * ‖X_ℓ - X^*‖_F` (and hence
`‖X_ℓ - X^*‖_F ≤ (2 * δ_{3k,3s}) ^ ℓ * ‖X₀ - X^*‖_F`). -/
theorem local_linear_convergence_iht {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {k s : ℕ} (hs : 1 ≤ s) {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {δ : ℝ}
    (hrip : HasRowSparseLowRankRIP (3 * k) (3 * s) A δ) (hδ : δ < 1 / 2)
    (hop : 0 < subAdjointCompOpNorm A)
    {Xstar X₀ : Matrix m n ℝ} (hXstar : Xstar ∈ lowRankRowSparseSet k s m n)
    (hsupp : rowZeroCount Xstar = s) (hX₀ : X₀ ∈ lowRankRowSparseSet k s m n)
    (hinit : ‖X₀ - Xstar‖ ≤ minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A)) :
    ∀ ℓ : ℕ,
      let X := ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀
      ‖X ℓ - Xstar‖ ≤ (2 * δ) ^ ℓ * ‖X₀ - Xstar‖ ∧
        ‖X (ℓ + 1) - Xstar‖ ≤ 2 * δ * ‖X ℓ - Xstar‖ := by
  have h2δ_nn : 0 ≤ 2 * δ := by linarith [hrip.1]
  have h2δ_lt : 2 * δ < 1 := by linarith
  have hkey : ∀ ℓ : ℕ,
      let X := ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀
      X ℓ ∈ lowRankRowSparseSet k s m n ∧
        ‖X ℓ - Xstar‖ ≤ (2 * δ) ^ ℓ * ‖X₀ - Xstar‖ ∧
        ‖X (ℓ + 1) - Xstar‖ ≤ 2 * δ * ‖X ℓ - Xstar‖ := by
    intro ℓ
    induction ℓ with
    | zero =>
      have hball : ‖X₀ - measAdjoint A (A (X₀ - Xstar)) - Xstar‖ ≤ minNonzeroRowNorm Xstar / 2 := by
        rw [show X₀ - measAdjoint A (A (X₀ - Xstar)) - Xstar =
            (X₀ - Xstar) - measAdjoint A (A (X₀ - Xstar)) by abel]
        refine (frobenius_norm_sub_measAdjoint_comp_le A (X₀ - Xstar)).trans ?_
        have hle2 : subAdjointCompOpNorm A * ‖X₀ - Xstar‖ ≤
            subAdjointCompOpNorm A * (minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A)) :=
          mul_le_mul_of_nonneg_left hinit hop.le
        have hcancel : subAdjointCompOpNorm A *
            (minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A)) =
            minNonzeroRowNorm Xstar / 2 := by field_simp [hop.ne']
        linarith
      have hstep := local_linear_convergence_iht_step hs hrip hXstar hsupp hX₀ hball
      refine ⟨hX₀, by simp, ?_⟩
      simpa using hstep
    | succ r ih =>
      obtain ⟨hXr_mem, hXr_pow, hXr_step⟩ := ih
      have hXr1_mem : ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) ∈
          lowRankRowSparseSet k s m n := ihtSeq_succ_mem_lowRankRowSparseSet _ _ _ _ _ _ _
      have hXr1_pow : ‖ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar‖ ≤
          (2 * δ) ^ (r + 1) * ‖X₀ - Xstar‖ := by
        calc ‖ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar‖
            ≤ 2 * δ * ‖ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ r - Xstar‖ := hXr_step
          _ ≤ 2 * δ * ((2 * δ) ^ r * ‖X₀ - Xstar‖) := mul_le_mul_of_nonneg_left hXr_pow h2δ_nn
          _ = (2 * δ) ^ (r + 1) * ‖X₀ - Xstar‖ := by ring
      have hXr1_le : ‖ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar‖ ≤
          minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A) := by
        refine hXr1_pow.trans ?_
        have hpow_le : (2 * δ) ^ (r + 1) ≤ 1 := pow_le_one₀ h2δ_nn h2δ_lt.le
        have hm := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg (X₀ - Xstar))
        rw [one_mul] at hm
        exact hm.trans hinit
      have hball : ‖ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) -
          measAdjoint A (A (ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar)) - Xstar‖ ≤
          minNonzeroRowNorm Xstar / 2 := by
        rw [show ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) -
            measAdjoint A (A (ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar)) - Xstar =
            (ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar) -
            measAdjoint A (A (ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar)) by abel]
        refine (frobenius_norm_sub_measAdjoint_comp_le A _).trans ?_
        have hle2 : subAdjointCompOpNorm A *
            ‖ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ (r + 1) - Xstar‖ ≤
            subAdjointCompOpNorm A * (minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A)) :=
          mul_le_mul_of_nonneg_left hXr1_le hop.le
        have hcancel : subAdjointCompOpNorm A *
            (minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A)) =
            minNonzeroRowNorm Xstar / 2 := by field_simp [hop.ne']
        linarith
      have hstep := local_linear_convergence_iht_step hs hrip hXstar hsupp hXr1_mem hball
      exact ⟨hXr1_mem, hXr1_pow, hstep⟩
  intro ℓ; exact ⟨(hkey ℓ).2.1, (hkey ℓ).2.2⟩

/-- Strict-inequality corollary (`\label{cor: local convergence IHT}`):
when `‖X₀ - X^*‖_F < μ / (2 ‖I - A^* A‖)`, the hypothesis `1 ≤ s` follows automatically from
nonnegativity of `‖X₀ - X^*‖_F` (since `s = 0` forces `μ = 0`). -/
theorem local_linear_convergence_iht_of_lt {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {k s : ℕ} {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p} {δ : ℝ}
    (hrip : HasRowSparseLowRankRIP (3 * k) (3 * s) A δ) (hδ : δ < 1 / 2)
    (hop : 0 < subAdjointCompOpNorm A)
    {Xstar X₀ : Matrix m n ℝ} (hXstar : Xstar ∈ lowRankRowSparseSet k s m n)
    (hsupp : rowZeroCount Xstar = s) (hX₀ : X₀ ∈ lowRankRowSparseSet k s m n)
    (hinit : ‖X₀ - Xstar‖ < minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A)) :
    ∀ ℓ : ℕ,
      let X := ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀
      ‖X ℓ - Xstar‖ ≤ (2 * δ) ^ ℓ * ‖X₀ - Xstar‖ ∧
        ‖X (ℓ + 1) - Xstar‖ ≤ 2 * δ * ‖X ℓ - Xstar‖ := by
  have hs : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := Nat.eq_zero_of_not_pos hs0
    have hempty : ¬Xstar.nonzeroRowFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, not_not, ← Finset.card_eq_zero, ← rowZeroCount_def,
        hsupp, hs_eq]
    have hμ0 : minNonzeroRowNorm Xstar = 0 := by
      rw [minNonzeroRowNorm_def, dite_eq_right hempty]
    rw [hμ0, zero_div] at hinit
    exact not_lt_of_ge (norm_nonneg _) hinit
  exact local_linear_convergence_iht hs hrip hδ hop hXstar hsupp hX₀ hinit.le

/-- Degenerate exact-isometry case (`‖I - A^* A‖ = 0`): Algorithm 1 recovers `X^*` in one step
from any `X₀` without a radius restriction. -/
theorem local_linear_convergence_iht_of_adjoint_comp_eq_id {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] {k s : ℕ} {A : Matrix m n ℝ →ₗ[ℝ] EuclideanSpace ℝ p}
    (hop : subAdjointCompOpNorm A = 0) {Xstar X₀ : Matrix m n ℝ}
    (hXstar : Xstar ∈ lowRankRowSparseSet k s m n) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ihtSeq k s A (A Xstar) (fun _ ↦ 1) X₀ ℓ = Xstar := by
  have hfixed : ∀ Z : Matrix m n ℝ,
      Z - (1 : ℝ) • gradCostFunc A (A Xstar) Z = Xstar := fun Z ↦ by
    have hle := frobenius_norm_sub_measAdjoint_comp_le A (Z - Xstar)
    rw [hop, zero_mul] at hle
    have h0 : (Z - Xstar) - measAdjoint A (A (Z - Xstar)) = 0 :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [one_smul, gradCostFunc_eq_sub_of_measurement]
    have hdiff : Z - measAdjoint A (A (Z - Xstar)) - Xstar = 0 := by
      rw [← h0]; abel
    exact sub_eq_zero.mp hdiff
  have hstep_eq : ∀ Z : Matrix m n ℝ, ihtStep k s A (A Xstar) 1 Z = Xstar := fun Z ↦ by
    rw [ihtStep_def, hfixed Z]
    have hle := frobenius_norm_sub_quasiProj_le k s Xstar hXstar
    rw [sub_self, norm_zero, mul_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
  intro ℓ hℓ
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [ihtSeq_succ]
  exact hstep_eq _

/-- **Non-vacuity & exact closed-ball boundary witness for Corollary 2.4**
(`\label{cor: local convergence IHT}`): for `M = 3, N = 2, k = 1, s = 2`, the row-coupling
operator `A` with eigenvalues `1 ± 1/4` satisfies `δ_{3k,3s} = 1/4 < 1/2` and
`‖I - A^* A‖ = 1/4 > 0`, while the rank-`1`, `2`-row-sparse matrices
`X^* = ![![2, 0], ![1, 0], ![0, 0]]` (`μ = 1`) and `X₀ = ![![2, 0], ![-1, 0], ![0, 0]]`
attain exact boundary distance `‖X₀ - X^*‖_F = 2 = μ / (2 ‖I - A^* A‖)` and still contract
under `local_linear_convergence_iht`. -/
theorem exists_local_convergence_iht_boundary_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 2))
      (Xstar X₀ : Matrix (Fin 3) (Fin 2) ℝ),
      let δ : ℝ := 1 / 4
      δ < 1 / 2 ∧
      HasRowSparseLowRankRIP 3 6 A δ ∧
      subAdjointCompOpNorm A = δ ∧
      0 < subAdjointCompOpNorm A ∧
      Xstar ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) ∧
      rowZeroCount Xstar = 2 ∧
      X₀ ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) ∧
      ‖X₀ - Xstar‖ = minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A) ∧
      ‖ihtStep 1 2 A (A Xstar) 1 X₀ - Xstar‖ ≤ 2 * δ * ‖X₀ - Xstar‖ := by
  let δ : ℝ := 1 / 4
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
  have hrip : HasRowSparseLowRankRIP 3 6 A δ := by
    refine ⟨by norm_num [δ], fun Z _ ↦ ?_⟩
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
  have hop_eq : subAdjointCompOpNorm A = δ := by
    rw [subAdjointCompOpNorm_def]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [δ]) fun v ↦ ?_
      let Z : Matrix (Fin 3) (Fin 2) ℝ := (frobeniusEquiv (Fin 3) (Fin 2)).symm v
      have hv_eq' : v = frobeniusEquiv (Fin 3) (Fin 2) Z := by simp [Z]
      have h1 : subAdjointCompCLM A v =
          frobeniusEquiv (Fin 3) (Fin 2) (Z - measAdjoint A (A Z)) := by
        rw [hv_eq', subAdjointCompCLM_apply]
      rw [h1, (frobeniusEquiv (Fin 3) (Fin 2)).norm_map]
      change ‖Z - measAdjoint A (A Z)‖ ≤ δ * ‖v‖
      have hv_eq : ‖v‖ = ‖Z‖ := by rw [hv_eq', (frobeniusEquiv (Fin 3) (Fin 2)).norm_map]
      rw [hv_eq]
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num [δ]) (norm_nonneg _))).mp ?_
      rw [hI_sub, mul_pow, frobenius_norm_sq_eq_sum_entries, frobenius_norm_sq_eq_sum_entries]
      simp only [Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, zero_pow two_ne_zero, zero_add]
      have hd : δ ^ 2 = (1 / 16 : ℝ) := by norm_num [δ]
      rw [hd]
      nlinarith [sq_nonneg (Z 0 0), sq_nonneg (Z 0 1)]
    · let col0 (a0 a1 a2 : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
          if j = 0 then (if i = 0 then a0 else if i = 1 then a1 else a2) else 0
      let E1 : Matrix (Fin 3) (Fin 2) ℝ := col0 0 1 0
      have hE1_norm : ‖E1‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg E1), frobenius_norm_sq_eq_sum_entries,
          Fin.sum_univ_three]
        simp [E1, col0]
      have hE1_sub : ‖E1 - measAdjoint A (A E1)‖ = 1 / 4 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hI_sub, frobenius_norm_sq_eq_sum_entries,
          Fin.sum_univ_three]
        simp only [E1, col0, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
          Fin.reduceEq]
        norm_num
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have hle := frobenius_norm_sub_measAdjoint_comp_le A E1
      rw [hE1_sub, hE1_norm, mul_one] at hle
      exact hle
  let col0 (a0 a1 a2 : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then a0 else if i = 1 then a1 else a2) else 0
  let vec3 (a0 a1 a2 : ℝ) : Fin 3 → ℝ := fun i ↦
    if i = 0 then a0 else if i = 1 then a1 else a2
  let vec2 (b0 b1 : ℝ) : Fin 2 → ℝ := fun j ↦ if j = 0 then b0 else b1
  let Xstar : Matrix (Fin 3) (Fin 2) ℝ := col0 2 1 0
  let X₀ : Matrix (Fin 3) (Fin 2) ℝ := col0 2 (-1) 0
  have hXstar_rk : Xstar.rank ≤ 1 := by
    have hEq : Xstar = Matrix.vecMulVec (vec3 2 1 0) (vec2 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Xstar, col0, vec3, vec2, Matrix.vecMulVec_apply]
    exact hEq ▸ Matrix.rank_vecMulVec_le _ _
  have hXstar_supp : Xstar.nonzeroRowFinset = {0, 1} := by
    ext i; fin_cases i <;> simp [Xstar, col0, Matrix.mem_nonzeroRowFinset_iff]
  have hXstar_cnt : rowZeroCount Xstar = 2 := by rw [rowZeroCount_def, hXstar_supp]; decide
  have hX₀_rk : X₀.rank ≤ 1 := by
    have hEq : X₀ = Matrix.vecMulVec (vec3 2 (-1) 0) (vec2 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X₀, col0, vec3, vec2, Matrix.vecMulVec_apply]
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
  have hX₀_dist : ‖X₀ - Xstar‖ = 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum_entries, Fin.sum_univ_three]
    simp only [Matrix.sub_apply, Fin.sum_univ_two, X₀, Xstar, col0, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hXstar_sp : Xstar ∈ rowSparseSet 2 (Fin 3) (Fin 2) := by
    change rowZeroCount Xstar ≤ 2; rw [hXstar_cnt]
  have hX₀_sp : X₀ ∈ rowSparseSet 2 (Fin 3) (Fin 2) := by
    change rowZeroCount X₀ ≤ 2; rw [hX₀_cnt]
  have hXstar_mem : Xstar ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) := ⟨hXstar_rk, hXstar_sp⟩
  have hX₀_mem : X₀ ∈ lowRankRowSparseSet 1 2 (Fin 3) (Fin 2) := ⟨hX₀_rk, hX₀_sp⟩
  have hbd : ‖X₀ - Xstar‖ = minNonzeroRowNorm Xstar / (2 * subAdjointCompOpNorm A) := by
    rw [hX₀_dist, hμ, hop_eq]; norm_num [δ]
  have hconv := local_linear_convergence_iht (by decide : 1 ≤ (2 : ℕ)) hrip (by norm_num [δ])
    (by rw [hop_eq]; norm_num [δ]) hXstar_mem hXstar_cnt hX₀_mem hbd.le 0
  have hstep0 := hconv.2
  rw [ihtSeq_zero] at hstep0
  refine ⟨A, Xstar, X₀, by norm_num [δ], hrip, hop_eq, by rw [hop_eq]; norm_num [δ],
    hXstar_mem, hXstar_cnt, hX₀_mem, hbd, hstep0⟩

end RIPAndLocalIHT


end Papers.arxiv_2103_02356

end
