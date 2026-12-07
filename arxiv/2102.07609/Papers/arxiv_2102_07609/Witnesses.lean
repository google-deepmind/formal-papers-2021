module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shvartsman, "On the Core of a Low
   Dimensional Set-Valued Mapping", arXiv:2102.07609v2, https://arxiv.org/abs/2102.07609
   (published in Rev. Mat. Iberoam. 2022, https://doi.org/10.4171/rmi/1334). Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2102_07609.Section3Specializations
public import Papers.arxiv_2102_07609.Section4Main
public import Papers.arxiv_2102_07609.Section5LInf
public import Papers.arxiv_2102_07609.Section5Real

/-!
# Joint Intended-Domain Non-Vacuity Witnesses (`arXiv:2102.07609v2`)

Unconditional, non-degenerate intended-domain non-vacuity witnesses (proved under standard Lean
axioms) instantiating every main headline theorem of Pavel Shvartsman, *On the Core of a Low
Dimensional Set-Valued Mapping*, `arXiv:2102.07609v2`
(`THE_CORE_VERSION_2_ARXIV_JAN_2022_.tex`):

- `Papers.arxiv_2102_07609.nonvacuity_witness_l2_hilbert_one_dim`: Theorem 1.10
  (both Hilbert `(1, 3, 10)` and Banach `(1, 3, 15)` core + stabilization) on the
  infinite-dimensional Hilbert space `ℓ²(ℕ)`.
- `Papers.arxiv_2102_07609.nonvacuity_witness_piLp_top_two_dim`: Theorem 5.5
  (`(1, 3, 15)` core + stabilization) and Theorem 1.9 (arbitrary 2D Banach
  `(4/3, 4, 100)` core + stabilization) on the non-Euclidean 2D Banach space `ℓ_∞^2`.
- `Papers.arxiv_2102_07609.nonvacuity_witness_euclidean_two_dim`: Theorem 1.9
  (Kirszbraun `(1, 3, 25)`, Grünbaum–Rieffel `(4/π, 12/π, 38)`, and general Hilbert `(1, 3, 30)`)
  on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2102_07609.nonvacuity_witness_real_one_dim`: Proposition 5.1
  (1D real `(1, 1)` core + stabilization) on `ℝ`.
-/

namespace Papers.arxiv_2102_07609

public section

open Set Metric
open scoped NNReal ENNReal

private lemma finrank_piLp_top_fin_two_witness :
    Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) = 2 := by
  rw [(PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ ℝ)).toLinearEquiv.finrank_eq]
  simp

private lemma rank_direction_closedBall_eq_of_pos {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {c : X} {r : ℝ} (hr : 0 < r) :
    Module.rank ℝ (affineSpan ℝ (Metric.closedBall c r)).direction = Module.rank ℝ X := by
  have htop : (affineSpan ℝ (Metric.closedBall c r)).direction = ⊤ := by
    rw [direction_affineSpan, eq_top_iff]; intro v _
    by_cases hv : v = 0
    · subst hv; exact Submodule.zero_mem _
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let t : ℝ := r / ‖v‖; have ht_pos : 0 < t := div_pos hr hv_pos
      have hmem1 : c + t • v ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]; dsimp [t]; rw [div_mul_cancel₀ r hv_pos.ne']
      have htv : t • v ∈ vectorSpan ℝ (Metric.closedBall c r) := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem1 (Metric.mem_closedBall_self hr.le)
      rw [show v = t⁻¹ • (t • v) by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]]
      exact Submodule.smul_mem _ _ htv
  rw [htop, rank_top]

/-- **Joint intended-domain non-vacuity witness on infinite-dimensional `ℓ²(ℕ)`**
(Theorem 1.10): there exists a non-constant, non-singleton moving line-segment mapping
`F : ℝ → compactConvexDimLe 1 (lp (fun _ : ℕ ↦ ℝ) 2)` on the infinite-dimensional real Hilbert
space `lp (fun _ : ℕ ↦ ℝ) 2` satisfying all hypotheses of both the Hilbert `(1, 3, 10)` and
Banach `(1, 3, 15)` forms of Theorem 1.10 and its `{1, 3, 15}` stabilization. -/
theorem nonvacuity_witness_l2_hilbert_one_dim :
    ∃ F : ℝ → Set (lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (1 : Cardinal) < Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      F 0 ≠ F 1 ∧
      (∀ t : ℝ, ¬ (F t).Subsingleton) ∧
      (∀ t : ℝ, F t ∈ compactConvexDimLe 1 (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      HasFinsetLipschitzSelection F 4 1 ∧
      IsGammaCore 1 10 F (iteratedBalancedRefinement [1, 3] F) ∧
      IsGammaCore 1 15 F (iteratedBalancedRefinement [1, 3] F) ∧
      iteratedBalancedRefinement [1, 3, 15] F = iteratedBalancedRefinement [1, 3] F := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']; intro s c hsum i hi
    have h0 := congrArg (fun u : H ↦ u i) hsum
    have hsum_apply : ∀ t : Finset ℕ, (∑ j ∈ t, c j • e j) i = ∑ j ∈ t, c j * e j i := fun t ↦ by
      refine Finset.induction_on t (by simp) fun a t hat ih ↦ ?_
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      change (c a • e a) i + (∑ j ∈ t, c j • e j) i = _; rw [ih]; rfl
    rw [hsum_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [e, hji])
      (fun hi' ↦ absurd hi hi')] at h0
    simpa [e] using h0
  have hrank_inf : Cardinal.aleph0 ≤ Module.rank ℝ H := hli.aleph0_le_rank
  have hnot_fin : ¬ FiniteDimensional ℝ H := fun _ ↦
    not_le_of_gt (by rw [← Module.finrank_eq_rank ℝ H]; exact Cardinal.natCast_lt_aleph0) hrank_inf
  have hone_lt : (1 : Cardinal) < Module.rank ℝ H :=
    (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 1) :
      (1 : Cardinal) < Cardinal.aleph0).trans_le hrank_inf
  let F : ℝ → Set H := fun t ↦ segment ℝ (t • e 0) (t • e 0 + e 1)
  have he0_norm : ‖e 0‖ = 1 := by
    have hsq : ‖e 0‖ ^ 2 = (1 : ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) (e 0) = 1
      rw [lp.inner_single_left]; simp [e]
    nlinarith [norm_nonneg (e 0)]
  have hF_ne : F 0 ≠ F 1 := fun h ↦ by
    have h0_mem : (0 : H) ∈ F 0 := by simpa [F] using left_mem_segment ℝ (0 : H) (e 1)
    rw [h] at h0_mem; obtain ⟨a, b, -, -, hab, hcomb⟩ := h0_mem
    have hcoord := congrArg (fun u : H ↦ u 0) hcomb
    change a * (1 * e 0 0) + b * (1 * e 0 0 + e 1 0) = (0 : H) 0 at hcoord
    rw [show e 0 0 = 1 by simp [e], show e 1 0 = 0 by simp [e]] at hcoord
    change a * (1 * 1) + b * (1 * 1 + 0) = 0 at hcoord; linarith
  have hF_nsub : ∀ t : ℝ, ¬ (F t).Subsingleton := fun t hsub ↦ by
    have heq := hsub (left_mem_segment ℝ (t • e 0) (t • e 0 + e 1))
      (right_mem_segment ℝ (t • e 0) (t • e 0 + e 1))
    have h1 := congrArg (fun u : H ↦ u 1)
      (show e 1 = 0 by simpa using congrArg (fun u ↦ u - t • e 0) heq.symm)
    simp [e] at h1
  have hF_mem : ∀ t : ℝ, F t ∈ compactConvexDimLe 1 H :=
    fun t ↦ segment_mem_compactConvexDimLe_one (t • e 0) (t • e 0 + e 1)
  have hFS : HasFinsetLipschitzSelection F 4 1 :=
    HasLipschitzSelection.hasFinsetLipschitzSelection
      ⟨fun t ↦ t • e 0, fun t ↦ left_mem_segment ℝ (t • e 0) (t • e 0 + e 1), fun s t ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, ← sub_smul, norm_smul,
          he0_norm, mul_one, Real.norm_eq_abs, le_rfl]⟩ 4
  exact ⟨F, hnot_fin, hone_lt, hF_ne, hF_nsub, hF_mem, hFS,
    isGammaCore_iteratedBalancedRefinement_one_three_ten hF_mem hFS,
    isGammaCore_iteratedBalancedRefinement_one_three_fifteen hF_mem hFS,
    iteratedBalancedRefinement_one_three_fifteen_eq hF_mem hFS⟩

/-- **Joint intended-domain non-vacuity witness on `ℓ_∞^2`** (Theorem 5.5 and arbitrary 2D
Banach Theorem 1.9): there exists a non-constant family
`F : ℝ → compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))` of genuine two-dimensional closed
squares (exact affine dimension `2` at every point) satisfying all hypotheses of both Theorem
5.5 (`(1, 3, 15)` core + stabilization) and the arbitrary 2D Banach Theorem
1.9 (`(4/3, 4, 100)` core + stabilization). -/
theorem nonvacuity_witness_piLp_top_two_dim :
    ∃ F : ℝ → Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
      F 0 ≠ F 1 ∧
      (∀ t : ℝ, Module.rank ℝ (affineSpan ℝ (F t)).direction = 2) ∧
      (∀ t : ℝ, F t ∈ compactConvexDimLe 2 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) ∧
      HasFinsetLipschitzSelection F 4 1 ∧
      IsGammaCore 2 15 F (iteratedBalancedRefinement [1, 3] F) ∧
      iteratedBalancedRefinement [1, 3, 15] F = iteratedBalancedRefinement [1, 3] F ∧
      IsGammaCore 2 100 F (iteratedBalancedRefinement [4 / 3, 4] F) ∧
      iteratedBalancedRefinement [4 / 3, 4, 100] F = iteratedBalancedRefinement [4 / 3, 4] F := by
  let X := PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)
  let e₀ : X := WithLp.toLp ⊤ ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := le_antisymm
    (by rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i <;> norm_num [e₀])
    (calc (1 : ℝ) = ‖e₀ 0‖ := by norm_num [e₀]
       _ ≤ ‖e₀‖ := PiLp.norm_apply_le e₀ 0)
  let F : ℝ → Set X := fun t ↦ Metric.closedBall (t • e₀) (1 + 20 * |t|)
  have hF_ne : F 0 ≠ F 1 := fun h ↦ by
    have hmem : (2 : ℝ) • e₀ ∈ F 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show (2 : ℝ) • e₀ - (1 : ℝ) • e₀ = e₀ by rw [← sub_smul]; norm_num, he₀_norm]; norm_num
    rw [← h, Metric.mem_closedBall, dist_eq_norm, zero_smul, sub_zero, norm_smul, he₀_norm] at hmem
    norm_num at hmem
  have hF_rank : ∀ t : ℝ, Module.rank ℝ (affineSpan ℝ (F t)).direction = 2 := fun t ↦ by
    rw [rank_direction_closedBall_eq_of_pos (by positivity : (0 : ℝ) < 1 + 20 * |t|),
      ← Module.finrank_eq_rank ℝ X, finrank_piLp_top_fin_two_witness]; norm_num
  have hF_mem : ∀ t : ℝ, F t ∈ compactConvexDimLe 2 X := fun t ↦
    mem_compactConvexDimLe_of_finrank_le finrank_piLp_top_fin_two_witness.le
      (Metric.nonempty_closedBall.mpr (by positivity)) (isCompact_closedBall _ _)
      (convex_closedBall _ _)
  have hFS : HasFinsetLipschitzSelection F 4 1 :=
    HasLipschitzSelection.hasFinsetLipschitzSelection
      ⟨fun t ↦ t • e₀, fun t ↦ Metric.mem_closedBall_self (by positivity), fun s t ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, ← sub_smul, norm_smul,
          he₀_norm, mul_one, Real.norm_eq_abs, le_rfl]⟩ 4
  exact ⟨F, hF_ne, hF_rank, hF_mem, hFS,
    isGammaCore_iteratedBalancedRefinement_piLp_top_one_three_fifteen hF_mem hFS,
    iteratedBalancedRefinement_piLp_top_one_three_fifteen_eq hF_mem hFS,
    isGammaCore_iteratedBalancedRefinement_two_four_thirds_four_hundred
      finrank_piLp_top_fin_two_witness.le hF_mem hFS,
    iteratedBalancedRefinement_two_four_thirds_four_hundred_eq
      finrank_piLp_top_fin_two_witness.le hF_mem hFS⟩

/-- **Joint intended-domain non-vacuity witness on two-dimensional Euclidean space**
(Theorem 1.9, Kirszbraun `(1, 3, 25)`, Grünbaum `(4/π, 12/π, 38)`, and Hilbert `(1, 3, 30)`):
on `A = Metric.closedBall 0 2 ⊆ EuclideanSpace ℝ (Fin 2)`, there exists a non-constant family of
two-dimensional closed disks satisfying all three Euclidean core theorems under standard Lean
axioms. -/
theorem nonvacuity_witness_euclidean_two_dim :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    ∃ F : A → Set (EuclideanSpace ℝ (Fin 2)),
      (∃ x₀ x₁ : A, F x₀ ≠ F x₁) ∧
      (∀ x : A, Module.rank ℝ (affineSpan ℝ (F x)).direction = 2) ∧
      (∀ x : A, F x ∈ compactConvexDimLe 2 (EuclideanSpace ℝ (Fin 2))) ∧
      HasFinsetLipschitzSelection F 4 1 ∧
      IsGammaCore 2 25 F (iteratedBalancedRefinement [1, 3] F) ∧
      IsGammaCore 2 30 F (iteratedBalancedRefinement [1, 3] F) ∧
      IsGammaCore 2 38 F (iteratedBalancedRefinement
        [Real.toNNReal (4 / Real.pi), Real.toNNReal (12 / Real.pi)] F) := by
  intro A; let E := EuclideanSpace ℝ (Fin 2); let e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  let F : A → Set E := fun x ↦ Metric.closedBall x.1 (1 + ‖x.1‖)
  have hF_ne : ∃ x₀ x₁ : A, F x₀ ≠ F x₁ := by
    refine ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
      ⟨e₀, by rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]; norm_num⟩, fun h ↦ ?_⟩
    have hmem : (2 : ℝ) • e₀ ∈ F ⟨e₀, by
        rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]; norm_num⟩ := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show (2 : ℝ) • e₀ - e₀ = e₀ by
          rw [show (2 : ℝ) • e₀ - e₀ = (2 : ℝ) • e₀ - (1 : ℝ) • e₀ by simp, ← sub_smul]; norm_num,
        he₀_norm]; norm_num
    rw [← h, Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_zero, norm_smul, he₀_norm] at hmem
    norm_num at hmem
  have hF_rank : ∀ x : A, Module.rank ℝ (affineSpan ℝ (F x)).direction = 2 := fun x ↦ by
    rw [rank_direction_closedBall_eq_of_pos (by positivity : (0 : ℝ) < 1 + ‖x.1‖),
      ← Module.finrank_eq_rank ℝ E, finrank_euclideanSpace_fin]; norm_num
  have hF_mem : ∀ x : A, F x ∈ compactConvexDimLe 2 E := fun x ↦
    closedBall_mem_compactConvexDimLe_two_euclideanSpace x.1 (by positivity)
  have hFS : HasFinsetLipschitzSelection F 4 1 :=
    HasLipschitzSelection.hasFinsetLipschitzSelection
      ⟨Subtype.val, fun x ↦ Metric.mem_closedBall_self (by positivity),
        fun x y ↦ by simp [Subtype.edist_eq]⟩ 4
  have hext : lipschitzExtConst A E ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    simpa using lipschitzExtConst_innerProductSpace_subtype_le_one (X := E) A
  exact ⟨F, hF_ne, hF_rank, hF_mem, hFS,
    isGammaCore_iteratedBalancedRefinement_two_euclidean_one_three_twentyFive (by simp) A
      hF_mem hFS,
    isGammaCore_iteratedBalancedRefinement_two_hilbert (by simp [E]) hF_mem hFS zero_lt_one hext
      (by norm_num) (by push_cast; exact hilbertCoreBound_one_three_thirty),
    isGammaCore_iteratedBalancedRefinement_two_hilbert_four_div_pi (by simp) hF_mem hFS⟩

/-- **Joint intended-domain non-vacuity witness on `ℝ`** (Proposition 5.1): there exists a
non-constant family `F : ℝ → compactConvexDimLe 1 ℝ` of non-degenerate closed intervals satisfying
all hypotheses of Proposition 5.1, yielding a stabilizing `1`-core. -/
theorem nonvacuity_witness_real_one_dim :
    ∃ F : ℝ → Set ℝ,
      F 0 ≠ F 1 ∧
      (∀ t : ℝ, ¬ (F t).Subsingleton) ∧
      (∀ t : ℝ, F t ∈ compactConvexDimLe 1 ℝ) ∧
      HasFinsetLipschitzSelection F 2 1 ∧
      IsGammaCore 1 1 F (balancedRefinement 1 F) ∧
      iteratedBalancedRefinement [1, 1] F = balancedRefinement 1 F := by
  let F : ℝ → Set ℝ := fun t ↦ Set.Icc (t - 1) (t + 1 + |t|)
  have hF_ne : F 0 ≠ F 1 := fun h ↦ by
    have hmem : (3 : ℝ) ∈ F 1 := by simp only [F, Set.mem_Icc]; norm_num
    rw [← h] at hmem; simp only [F, Set.mem_Icc] at hmem; norm_num at hmem
  have hF_nsub : ∀ t : ℝ, ¬ (F t).Subsingleton := fun t hsub ↦ by
    have h1 : t - 1 ∈ F t := by simp only [F, Set.mem_Icc]; constructor <;> linarith [abs_nonneg t]
    have h2 : t + 1 + |t| ∈ F t := by
      simp only [F, Set.mem_Icc]; constructor <;> linarith [abs_nonneg t]
    linarith [hsub h1 h2, abs_nonneg t]
  have hF_mem : ∀ t : ℝ, F t ∈ compactConvexDimLe 1 ℝ := fun t ↦
    mem_compactConvexDimLe_of_finrank_le (by simp)
      (Set.nonempty_Icc.mpr (by linarith [abs_nonneg t])) isCompact_Icc (convex_Icc _ _)
  have hFS : HasFinsetLipschitzSelection F 2 1 :=
    HasLipschitzSelection.hasFinsetLipschitzSelection
      ⟨id, fun t ↦ by simp only [F, id_eq, Set.mem_Icc]; constructor <;> linarith [abs_nonneg t],
        LipschitzWith.id⟩ 2
  exact ⟨F, hF_ne, hF_nsub, hF_mem, hFS,
    isGammaCore_balancedRefinement_real hF_mem hFS le_rfl le_rfl,
    iteratedBalancedRefinement_real_stabilization hF_mem hFS le_rfl le_rfl⟩

end

end Papers.arxiv_2102_07609
