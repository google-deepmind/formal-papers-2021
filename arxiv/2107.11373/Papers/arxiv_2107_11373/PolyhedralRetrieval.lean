/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenan Fan, Huang Fang, Michael P.
   Friedlander, "Cardinality-constrained structured data-fitting problems", arXiv:2107.11373v2
   (2021-07-23), https://arxiv.org/abs/2107.11373. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_11373.AtomIdentification
public import Papers.arxiv_2107_11373.CommonAtoms
public import Papers.arxiv_2107_11373.Defs

/-!
# Primal Retrieval, Iteration Complexity, Centrosymmetry, and BPDN for Polyhedral Atomic Sets

Formalization of Section 6, Section 6.1 (Example 6, Definition 7, Proposition 8, Corollary 9,
Corollary 10), Appendix D, and concrete joint non-vacuity for polyhedral atomic sets:
essential-cone inclusions, reduced coordinate cone and span subproblems, `δ`-nondegenerate top-`k`
separation, finite-time atom identification, `O(δ^{-2/r})` iteration bounds across `(P₁)`–`(D₃)`,
span recovery under centrosymmetry, and basis pursuit denoising (BPDN).

## Main declarations

* **Essential cones and reduced subproblems**: `cone_exposedAtoms_subset_of_subset`,
  `subset_cone_approxExposedAtoms_of_subset`, `cone_range_eq_nonneg_sum`, `span_range_eq_sum`,
  `isConeRecoveredSol_cone_range_iff`, `isConeRecoveredSol_span_range_iff`.
* **`δ`-nondegeneracy, identification, `O(δ^{-2/r})` complexity, and centrosymmetry**:
  `eq_exposedAtoms_and_ne_zero_of_isDeltaNondegenerate`,
  `exposedAtoms_subset_topKAtoms_of_norm_sub_lt`, `polyhedral_recovery_of_norm_sub_lt`,
  `polyhedral_span_recovery_of_norm_sub_lt`, `prop_polyhedral₁`–`₃`, `coro_polyhedral₁`–`₃`,
  `prop_polyhedral_centrosymmetric₁`–`₃`, `coro_polyhedral_centrosymmetric₁`–`₃`.
* **BPDN and 3-D joint witness**: `isMainFeasible_signedUnitVectors_iff`,
  `isPrimalOpt₃_signedUnitVectors_iff`, `exists_polyhedral_joint_witness_fin_three`.

## Source correspondence and errata

Read against `main.tex` (`arXiv:2107.11373v2`):
`\label{sec:primal-retrieval}`, `\eqref{eq-top-k-recover}`, Example 6
(`\label{ex:bpdn}`, `\eqref{eq:bpdn}`), Definition 7 (`main.tex:481–483`), Proposition 8
(`\label{prop:polyhedral}`, Appendix D `\label{app:prop_proof}`), Corollary 9, and Corollary 10
(`main.tex:518–524`). In `arXiv:2107.11373v2`,
Appendix D (`main.tex:1044`) writes `|\mathcal{E}_{\mathcal{A}}(M^* y_i^*)| = k` and divides by
`\|M\|_{\mathcal{A}}`, whereas Assumption 3 only assumes
`\mathrm{card}_{\mathcal{A}}(x_i^*) \le k`; `exposedAtoms_subset_topKAtoms_of_norm_sub_lt` handles
all `|S| \le k` and `\|M\|_{\mathcal{A}} \ge 0` without dividing by `\|M\|_{\mathcal{A}}`.
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2107_11373

/-! ### Private Helpers -/

section PrivateHelpers

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma add_mem_cone' {B : Set E} {x y : E} (hx : x ∈ Convex.cone B)
    (hy : y ∈ Convex.cone B) : x + y ∈ Convex.cone B := by
  simpa [smul_smul] using Convex.convex_cone B
    (Convex.smul_mem_cone (by norm_num : (0 : ℝ) ≤ 2) hx)
    (Convex.smul_mem_cone (by norm_num : (0 : ℝ) ≤ 2) hy)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

private lemma cone_mono {S T : Set E} (hST : S ⊆ T) : Convex.cone S ⊆ Convex.cone T := by
  rw [Convex.cone_def, Convex.cone_def]; refine convexHull_mono fun _ hy ↦ ?_
  obtain ⟨t, ht, a, ha, hy⟩ := (Convex.mem_ray_iff).1 hy
  exact (Convex.mem_ray_iff).2 ⟨t, ht, a, hST ha, hy⟩

private lemma cone_subset_span (B : Set E) : Convex.cone B ⊆ (Submodule.span ℝ B : Set E) := by
  rw [Convex.cone_def]; refine convexHull_min (fun _ hy ↦ ?_) (Submodule.span ℝ B).convex
  obtain ⟨t, _, a, ha, rfl⟩ := (Convex.mem_ray_iff).1 hy
  exact Submodule.smul_mem _ t (Submodule.subset_span ha)

private lemma sum_mem_cone {ι : Type*} {B : Set E} (hB : B.Nonempty) (s : Finset ι) {f : ι → E}
    (hf : ∀ i ∈ s, f i ∈ Convex.cone B) : ∑ i ∈ s, f i ∈ Convex.cone B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Convex.cone_def]
    exact subset_convexHull ℝ _ (Convex.zero_mem_ray_of_nonempty hB)
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]; exact add_mem_cone' (hf j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mem_cone_of_isAtomicSupport_subset {A S B : Set E} {x : E} (hB : B.Nonempty)
    (hS : Convex.IsAtomicSupport A x S) (hSB : S ⊆ B) : x ∈ Convex.cone B := by
  obtain ⟨_, _, c, hc, hsupp, hsum, _⟩ := hS; rw [← hsum, Finsupp.sum]
  refine sum_mem_cone hB c.support fun a ha ↦ Convex.ray_subset_cone B ((Convex.mem_ray_iff).2
    ⟨c a, hc a, a, hSB ((hsupp a).2 (lt_of_le_of_ne (hc a) (Finsupp.mem_support_iff.1 ha).symm)),
      rfl⟩)

private lemma isAtomicSupport_zero_eq_empty' {A S : Set E} (hS : Convex.IsAtomicSupport A 0 S) :
    S = ∅ := by
  obtain ⟨hSA, _, c, hc, hsupp, _, hgauge⟩ := hS
  rw [Convex.atomicGauge_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hgauge
  have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hc a).1 hgauge
  ext a; simp only [mem_empty_iff_false, iff_false]; intro haS
  have hpos : 0 < c ⟨a, hSA haS⟩ := (hsupp ⟨a, hSA haS⟩).1 haS
  exact hpos.ne' (hc0 ⟨a, hSA haS⟩ (Finsupp.mem_support_iff.2 hpos.ne'))

private lemma zero_mem_convexHull_of_isCentrosymmetric {A : Set E} (hAne : A.Nonempty)
    (hsym : IsCentrosymmetric A) : (0 : E) ∈ convexHull ℝ A := by
  obtain ⟨a, ha⟩ := hAne
  simpa [smul_neg] using convex_convexHull ℝ A (subset_convexHull ℝ A ha)
    (subset_convexHull ℝ A ((hsym a).1 ha)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
end

private lemma exists_threshold_of_tendsto {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : Set E) (M : E →L[ℝ] F)
    {yStar : F} {δ : ℝ} (hδ : 0 < δ) {y : ℕ → F} (hy : Tendsto y atTop (𝓝 yStar)) :
    ∃ T : ℕ, ∀ t > T, atomicOpNorm A M * ‖y t - yStar‖ < δ / 2 := by
  have hcont : Continuous fun w : F ↦ atomicOpNorm A M * ‖w - yStar‖ := by fun_prop
  have hlim : Tendsto ((fun w : F ↦ atomicOpNorm A M * ‖w - yStar‖) ∘ y) atTop (𝓝 0) :=
    (by simp : atomicOpNorm A M * ‖yStar - yStar‖ = 0) ▸ (hcont.tendsto yStar).comp hy
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hlim.eventually (Iio_mem_nhds (half_pos hδ)))
  exact ⟨T, fun t ht ↦ hT t ht.le⟩

private lemma sqrt_mul_rpow_neg {C r x : ℝ} (hC : 0 ≤ C) (hx : 0 < x) :
    Real.sqrt (C * x ^ (-r)) = Real.sqrt C * x ^ (-r / 2) := by
  have hsq : x ^ (-r) = (x ^ (-r / 2)) ^ 2 := by rw [sq, ← Real.rpow_add hx]; congr 1; ring
  rw [Real.sqrt_mul hC, hsq, Real.sqrt_sq (Real.rpow_pos_of_pos hx _).le]

private lemma mul_rpow_neg_half_lt_of_rpow_lt {B r δ x : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hδ : 0 < δ) (hx : 0 < x) (hlt : B ^ (2 / r) * δ ^ (-2 / r) < x) :
    B * x ^ (-r / 2) < δ := by
  have hdiv : (B / δ) ^ (2 / r) = B ^ (2 / r) * δ ^ (-2 / r) := by
    rw [Real.div_rpow hB.le hδ.le, div_eq_mul_inv, show (-2 / r : ℝ) = -(2 / r) by ring,
      Real.rpow_neg hδ.le]
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hB hδ).le _) (hdiv ▸ hlt) (half_pos hr)
  rw [← Real.rpow_mul (div_pos hB hδ).le, show (2 / r) * (r / 2) = (1 : ℝ) by field_simp [hr.ne'],
    Real.rpow_one] at hpow
  have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).1 hpow) (Real.rpow_pos_of_pos hx (-r / 2))
  exact hm.trans_eq (by
    rw [mul_right_comm, ← Real.rpow_add hx, show r / 2 + -r / 2 = (0 : ℝ) by ring, Real.rpow_zero,
      one_mul])

private lemma exists_rate_bound_of_norm_sqrt {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : Set E) (M : E →L[ℝ] F)
    {L C_rate r : ℝ} (hL : 0 < L) (hC_rate : 0 ≤ C_rate) (hr : 0 < r) {yStar : F} {y : ℕ → F}
    (hnorm : ∀ t : ℕ, 1 ≤ t → ‖y t - yStar‖ ≤ Real.sqrt (2 * L * (C_rate * (t : ℝ) ^ (-r)))) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → ∀ (t : ℕ), 1 ≤ t → K * δ ^ (-2 / r) < (t : ℝ) →
      atomicOpNorm A M * ‖y t - yStar‖ < δ / 2 := by
  set B : ℝ := 2 * atomicOpNorm A M * Real.sqrt (2 * L * C_rate) + 1
  have hB : 0 < B := by
    linarith [mul_nonneg (mul_nonneg two_pos.le (atomicOpNorm_nonneg A M))
      (Real.sqrt_nonneg (2 * L * C_rate))]
  refine ⟨B ^ (2 / r), Real.rpow_pos_of_pos hB _, fun δ hδ t ht hlt ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hm := mul_le_mul_of_nonneg_left (hnorm t ht)
    (mul_nonneg two_pos.le (atomicOpNorm_nonneg A M))
  rw [← mul_assoc (2 * L) C_rate, sqrt_mul_rpow_neg (by positivity) ht_pos] at hm
  have h2 := mul_lt_mul_of_pos_right (by dsimp only [B]; linarith :
    2 * atomicOpNorm A M * Real.sqrt (2 * L * C_rate) < B) (Real.rpow_pos_of_pos ht_pos (-r / 2))
  linarith [mul_rpow_neg_half_lt_of_rpow_lt hB hr hδ ht_pos hlt]

end PrivateHelpers

/-! ### 1. Essential Cone Inclusions and Reduced Coordinate Subproblems -/

section EssentialConeAndReducedSubproblem

/-- **Lower essential-cone inclusion**: `Convex.exposedAtoms A z ⊆ Ak` implies cone inclusion. -/
theorem cone_exposedAtoms_subset_of_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A Ak C : Set E} {z : E} (hC : C = Convex.cone Ak)
    (hsub : Convex.exposedAtoms A z ⊆ Ak) : Convex.cone (Convex.exposedAtoms A z) ⊆ C :=
  hC ▸ cone_mono hsub

/-- **Upper essential-cone inclusion**: `Ak ⊆ Convex.approxExposedAtoms A z ε` implies inclusion. -/
theorem subset_cone_approxExposedAtoms_of_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A Ak C : Set E} {z : E} {ε : ℝ} (hC : C = Convex.cone Ak)
    (hsub : Ak ⊆ Convex.approxExposedAtoms A z ε) :
    C ⊆ Convex.cone (Convex.approxExposedAtoms A z ε) :=
  hC.symm ▸ cone_mono hsub

/-- **Finite-generator conic parameterization**: `Convex.cone (Set.range a)` as nonnegative sums. -/
theorem cone_range_eq_nonneg_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ} (hk : 0 < k)
    (a : Fin k → E) : Convex.cone (Set.range a) =
      {x : E | ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i : Fin k, c i • a i} := by
  classical
  refine Subset.antisymm ?_ fun _ ⟨c, hc, hx⟩ ↦
    hx ▸ sum_mem_cone (⟨a ⟨0, hk⟩, ⟨0, hk⟩, rfl⟩ : (Set.range a).Nonempty) Finset.univ fun i _ ↦
      Convex.ray_subset_cone _ ((Convex.mem_ray_iff).2 ⟨c i, hc i, a i, ⟨i, rfl⟩, rfl⟩)
  rw [Convex.cone_def]
  refine convexHull_min (fun y hy ↦ ?_) fun _ ⟨c₁, hc₁, hx₁⟩ _ ⟨c₂, hc₂, hx₂⟩ u v hu hv _ ↦ ?_
  · obtain ⟨t, ht, _, ⟨j, rfl⟩, rfl⟩ := (Convex.mem_ray_iff).1 hy
    refine ⟨fun i ↦ if i = j then t else 0,
      fun i ↦ by dsimp only; split_ifs <;> [exact ht; exact le_rfl], ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  · refine ⟨fun i ↦ u * c₁ i + v * c₂ i,
      fun i ↦ add_nonneg (mul_nonneg hu (hc₁ i)) (mul_nonneg hv (hc₂ i)), ?_⟩
    rw [hx₁, hx₂, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_smul, mul_smul, mul_smul]

/-- **Finite-generator span parameterization**: `Submodule.span ℝ (Set.range a)` as linear sums. -/
theorem span_range_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) (a : Fin k → E) :
    (Submodule.span ℝ (Set.range a) : Set E) =
      {x : E | ∃ c : Fin k → ℝ, x = ∑ i : Fin k, c i • a i} := by
  ext x; simp [Submodule.mem_span_range_iff_exists_fun ℝ, eq_comm]

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {M : E →L[ℝ] F} {f : F → ℝ} {b : F}

/-- **Reduced nonnegative-coordinate optimality**. -/
theorem isConeRecoveredSol_cone_range_iff {k : ℕ} (hk : 0 < k) (a : Fin k → E)
    {cHat : Fin k → ℝ} (hcHat : ∀ i, 0 ≤ cHat i) :
    IsConeRecoveredSol M f b (Convex.cone (Set.range a)) (∑ i : Fin k, cHat i • a i) ↔
      ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) →
        f (b - M (∑ i : Fin k, cHat i • a i)) ≤ f (b - M (∑ i : Fin k, c i • a i)) := by
  rw [isConeRecoveredSol_iff, cone_range_eq_nonneg_sum hk a]
  exact ⟨fun ⟨_, h⟩ c hc ↦ h _ ⟨c, hc, rfl⟩,
    fun h ↦ ⟨⟨cHat, hcHat, rfl⟩, fun _ ⟨c, hc, hx⟩ ↦ hx ▸ h c hc⟩⟩

/-- **Reduced unconstrained-coordinate optimality**. -/
theorem isConeRecoveredSol_span_range_iff (k : ℕ) (a : Fin k → E) (cHat : Fin k → ℝ) :
    IsConeRecoveredSol M f b (Submodule.span ℝ (Set.range a) : Set E)
        (∑ i : Fin k, cHat i • a i) ↔
      ∀ c : Fin k → ℝ,
        f (b - M (∑ i : Fin k, cHat i • a i)) ≤ f (b - M (∑ i : Fin k, c i • a i)) := by
  rw [isConeRecoveredSol_iff, span_range_eq_sum k a]
  exact ⟨fun ⟨_, h⟩ c ↦ h _ ⟨c, rfl⟩, fun h ↦ ⟨⟨cHat, rfl⟩, fun _ ⟨c, hx⟩ ↦ hx ▸ h c⟩⟩
end

end EssentialConeAndReducedSubproblem

/-! ### 2. `δ`-Nondegeneracy and Core Top-`k` Separation Lemma -/

section NondegeneracyAndSeparation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {A S Ak C : Set E} {M : E →L[ℝ] F} {f : F → ℝ} {b yStar y : F} {α δ : ℝ} {k : ℕ}
  {xStar xHat : E}

/-- **Exact exposed-face identification and non-triviality under `δ`-nondegeneracy**. -/
theorem eq_exposedAtoms_and_ne_zero_of_isDeltaNondegenerate (hAne : A.Nonempty) (hAfin : A.Finite)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ)
    (hsub : S ⊆ Convex.exposedAtoms A (M.adjoint yStar)) :
    S = Convex.exposedAtoms A (M.adjoint yStar) ∧ S.Nonempty ∧ xStar ≠ 0 := by
  set zStar : E := M.adjoint yStar
  have hσ_coe := (Convex.coe_supportFun_eq_erealSupportFun hAne hAfin.isBounded zStar).symm
  have hS_eq : S = Convex.exposedAtoms A zStar := Subset.antisymm hsub fun a ha ↦ by
    obtain ⟨haA, ha_eq⟩ := (Convex.mem_exposedAtoms_iff).1 ha
    rcases hnd.2.2 a haA with haS | hgap
    · exact haS
    · rw [ha_eq, hσ_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hgap; linarith [hnd.1]
  have hSne : S.Nonempty := hS_eq ▸ Convex.exposedAtoms_nonempty_of_isCompact hAfin.isCompact hAne _
  exact ⟨hS_eq, hSne, fun hx0 ↦ hSne.ne_empty (isAtomicSupport_zero_eq_empty' (hx0 ▸ hnd.2.1))⟩

/-- **Core polyhedral top-`k` separation lemma**. -/
theorem exposedAtoms_subset_topKAtoms_of_norm_sub_lt (hAne : A.Nonempty) (hAfin : A.Finite)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ)
    (hsub : S ⊆ Convex.exposedAtoms A (M.adjoint yStar))
    (hdist : atomicOpNorm A M * ‖y - yStar‖ < δ / 2) (htop : IsTopKAtoms A k (M.adjoint y) Ak) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆ Ak := by
  obtain ⟨hS_eq, _, _⟩ := eq_exposedAtoms_and_ne_zero_of_isDeltaNondegenerate hAne hAfin hnd hsub
  rw [← hS_eq]; have hAbd : IsBounded A := hAfin.isBounded
  set zStar : E := M.adjoint yStar; set z : E := M.adjoint y
  set σ : ℝ := Convex.supportFun A zStar
  have hσ_coe := (Convex.coe_supportFun_eq_erealSupportFun hAne hAbd zStar).symm
  have hsep : ∀ a ∈ S, ∀ a' ∈ A \ S, ⟪z, a'⟫_ℝ < ⟪z, a⟫_ℝ := fun a haS a' ha' ↦ by
    have ha_exp : a ∈ Convex.exposedAtoms A zStar := hS_eq ▸ haS
    have ha_eq : ⟪a, zStar⟫_ℝ = σ := EReal.coe_eq_coe_iff.1 (hσ_coe ▸ ha_exp.2)
    have hle := (hnd.2.2 a' ha'.1).resolve_left ha'.2
    rw [hσ_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    have hd₁ := (le_abs_self _).trans
      (norm_sub_rev yStar y ▸ abs_inner_adjoint_sub_le_atomicOpNorm hAbd M ha_exp.1 yStar y)
    have hd₂ := (le_abs_self _).trans (abs_inner_adjoint_sub_le_atomicOpNorm hAbd M ha'.1 y yStar)
    rw [real_inner_comm a' z, real_inner_comm a z]; linarith
  intro a haS; by_contra ha_not
  have hSA : S ⊆ A := hnd.2.1.1; have hSfin : S.Finite := hAfin.subset hSA
  have hS_le_Ak : S.ncard ≤ Ak.ncard := htop.2.2.1 ▸
    le_min (Nat.cast_le.1 (hSfin.cast_ncard_eq ▸ hblanket.2.2)) (Set.ncard_le_ncard hSA hAfin)
  have hnot_Ak_sub_S : ¬ (Ak ⊆ S) := fun hAkS ↦ by
    have hins_le := Set.ncard_le_ncard (insert_subset_iff.2 ⟨haS, hAkS⟩) hSfin
    rw [Set.ncard_insert_of_notMem ha_not htop.2.1] at hins_le; omega
  obtain ⟨a', ha'_Ak, ha'_notS⟩ := Set.not_subset.1 hnot_Ak_sub_S
  linarith [htop.2.2.2 a' ha'_Ak a ⟨hSA haS, ha_not⟩, hsep a haS a' ⟨htop.1 ha'_Ak, ha'_notS⟩]

/-- **Single-iterate polyhedral cone recovery guarantee**. -/
theorem polyhedral_recovery_of_norm_sub_lt (hAne : A.Nonempty) (hAfin : A.Finite)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ)
    (hsub : S ⊆ Convex.exposedAtoms A (M.adjoint yStar))
    (hdist : atomicOpNorm A M * ‖y - yStar‖ < δ / 2)
    (hC : IsEssConePolyhedral A k (M.adjoint y) C) (hxHat : IsConeRecoveredSol M f b C xHat) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆ C ∧
      IsMainFeasible A M f b α k xHat ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε xHat := by
  obtain ⟨_, hSne, _⟩ := eq_exposedAtoms_and_ne_zero_of_isDeltaNondegenerate hAne hAfin hnd hsub
  have ⟨Ak, htop, hC_eq⟩ := hC
  have hexp := exposedAtoms_subset_topKAtoms_of_norm_sub_lt hAne hAfin hblanket hnd hsub hdist htop
  have hxStar_C : xStar ∈ C := hC_eq ▸
    mem_cone_of_isAtomicSupport_subset (hSne.mono (hsub.trans hexp)) hnd.2.1 (hsub.trans hexp)
  have hfit : f (b - M xHat) ≤ α := (hxHat.2 xStar hxStar_C).trans hblanket.1
  exact ⟨hC_eq ▸ hexp.trans (Convex.subset_cone Ak), ⟨hfit, hC.card_le hxHat.1⟩,
    fun ε hε ↦ by rw [isAlgStoppingAt_iff]; linarith⟩

/-- **Single-iterate centrosymmetric polyhedral span recovery guarantee**. -/
theorem polyhedral_span_recovery_of_norm_sub_lt (hAne : A.Nonempty) (hAfin : A.Finite)
    (hsym : IsCentrosymmetric A) (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ)
    (hsub : S ⊆ Convex.exposedAtoms A (M.adjoint yStar))
    (hdist : atomicOpNorm A M * ‖y - yStar‖ < δ / 2)
    (hC : IsEssSpanPolyhedral A k (M.adjoint y) C) (hxHat : IsConeRecoveredSol M f b C xHat) :
    Convex.exposedAtoms A (M.adjoint yStar) ⊆ C ∧
      IsMainFeasible A M f b α k xHat ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε xHat := by
  obtain ⟨_, hSne, _⟩ := eq_exposedAtoms_and_ne_zero_of_isDeltaNondegenerate hAne hAfin hnd hsub
  have ⟨Ak, htop, hC_eq⟩ := hC
  have hexp := exposedAtoms_subset_topKAtoms_of_norm_sub_lt hAne hAfin hblanket hnd hsub hdist htop
  have hxStar_C : xStar ∈ C := hC_eq ▸ cone_subset_span Ak
    (mem_cone_of_isAtomicSupport_subset (hSne.mono (hsub.trans hexp)) hnd.2.1 (hsub.trans hexp))
  have hfit : f (b - M xHat) ≤ α := (hxHat.2 xStar hxStar_C).trans hblanket.1
  exact ⟨hC_eq ▸ hexp.trans Submodule.subset_span, ⟨hfit, hC.card_le hsym hxHat.1⟩,
    fun ε hε ↦ by rw [isAlgStoppingAt_iff]; linarith⟩

end NondegeneracyAndSeparation

/-! ### 3. Finite-Time Identification, `O(δ^{-2/r})` Complexity, and Centrosymmetric Span -/

section ComplexityAndCentrosymmetry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {A S Ak : Set E} {M : E →L[ℝ] F} {L : ℝ} {f : F → ℝ} {g : F → F} {b : F}
  {lam τ α betaStar δ C_rate r : ℝ} {k : ℕ} {xStar z : E} {yStar : F}
  {y : ℕ → F} {C : ℕ → Set E} {x : ℕ → E}

omit [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
private lemma eq_of_isTopKAtoms_of_subset' [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {M' : E →L[ℝ] F} {b' : F} (hAfin : A.Finite)
    (hblanket : IsBlanketFeasible A M' f b' α k xStar S) (hSA : S ⊆ A) (hAS : A ⊆ S)
    (htop : IsTopKAtoms A k z Ak) : Ak = A := by
  have hcardA : A.ncard ≤ k := Nat.cast_le.1
    (by rw [hAfin.cast_ncard_eq, ← Subset.antisymm hSA hAS]; exact hblanket.2.2)
  exact Set.eq_of_subset_of_ncard_le htop.1 (by rw [htop.2.2.1, min_eq_right hcardA]) hAfin

private lemma delta_le_two_mul_atomicOpNorm (hAne : A.Nonempty) (hAfin : A.Finite)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ)
    (hS_eq : S = Convex.exposedAtoms A (M.adjoint yStar)) {a₀ a₁ : E} (ha₀ : a₀ ∈ S)
    (ha₁ : a₁ ∈ A \ S) : δ ≤ 2 * atomicOpNorm A M * ‖yStar‖ := by
  have hAbd : IsBounded A := hAfin.isBounded
  set zStar : E := M.adjoint yStar; set σ : ℝ := Convex.supportFun A zStar
  have hσ_coe := (Convex.coe_supportFun_eq_erealSupportFun hAne hAbd zStar).symm
  have ha₀_exp : a₀ ∈ Convex.exposedAtoms A zStar := hS_eq ▸ ha₀
  have ha₀_eq : ⟪a₀, zStar⟫_ℝ = σ := EReal.coe_eq_coe_iff.1 (hσ_coe ▸ ha₀_exp.2)
  have hle := (hnd.2.2 a₁ ha₁.1).resolve_left ha₁.2
  rw [hσ_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
  have hb₀ := abs_inner_adjoint_sub_le_atomicOpNorm hAbd M ha₀_exp.1 yStar 0
  have hb₁ := abs_inner_adjoint_sub_le_atomicOpNorm hAbd M ha₁.1 0 yStar
  simp only [map_zero, inner_zero_right, sub_zero, zero_sub, abs_neg, norm_neg] at hb₀ hb₁
  linarith [(le_abs_self _).trans hb₀, (neg_le_abs _).trans hb₁]

private lemma exists_rate_bound₃ (hAne : A.Nonempty) (hAfin : A.Finite) (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar) (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    (hy_feas : ∀ t, 1 ≤ t → dualFeas₃ A M (y t)) (hy_top : ∀ t, 1 ≤ t → dualObj₃ f b α (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₃ f b α (y t) - dualObj₃ f b α yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r)) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → IsDeltaNondegenerate A M xStar S yStar δ → ∀ (t : ℕ), 1 ≤ t →
      K * δ ^ (-2 / r) < (t : ℝ) → A ⊆ S ∨ atomicOpNorm A M * ‖y t - yStar‖ < δ / 2 := by
  by_cases hx0 : xStar = 0
  · exact ⟨1, zero_lt_one, fun _ _ hnd _ _ _ ↦ absurd hx0
      (eq_exposedAtoms_and_ne_zero_of_isDeltaNondegenerate hAne hAfin hnd
        (subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hnd.2.1)).2.2⟩
  · obtain ⟨C₃, hC₃_pos, hbound⟩ := norm_sub_le_of_dualObj₃_gap hAfin.isBounded hL hf hLip hOpt hx0
    set B₃ : ℝ := 4 * atomicOpNorm A M * C₃ * Real.sqrt C_rate + 1
    have hB₃ : 0 < B₃ := by
      linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (atomicOpNorm_nonneg A M)) hC₃_pos.le) (Real.sqrt_nonneg C_rate)]
    set D : ℝ := 2 * atomicOpNorm A M * ‖yStar‖ + 1
    set K : ℝ := max (B₃ ^ (2 / r)) ((C_rate + 1) ^ (1 / r) * D ^ (2 / r))
    refine ⟨K, (Real.rpow_pos_of_pos hB₃ _).trans_le (le_max_left _ _), fun δ hδ hnd t ht hlt ↦ ?_⟩
    by_cases hAS : A ⊆ S
    · exact Or.inl hAS
    · right
      obtain ⟨hS_eq, ⟨a₀, ha₀⟩, _⟩ := eq_exposedAtoms_and_ne_zero_of_isDeltaNondegenerate hAne
        hAfin hnd (subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hnd.2.1)
      obtain ⟨a₁, ha₁A, ha₁nS⟩ := Set.not_subset.1 hAS
      have hδ_le_D : δ ≤ D := by
        have h := delta_le_two_mul_atomicOpNorm hAne hAfin hnd hS_eq ha₀ ⟨ha₁A, ha₁nS⟩
        dsimp only [D]; linarith
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
      have hrate_le_one : C_rate * (t : ℝ) ^ (-r) ≤ 1 := by
        have hD_pow : 1 ≤ D ^ (2 / r) * δ ^ (-2 / r) := by
          rw [show (-2 / r : ℝ) = -(2 / r) by ring, Real.rpow_neg hδ.le, ← div_eq_mul_inv]
          exact (one_le_div (Real.rpow_pos_of_pos hδ _)).2
            (Real.rpow_le_rpow hδ.le hδ_le_D (div_pos two_pos hr).le)
        have hCr_lt : (C_rate + 1) ^ (1 / r) < (t : ℝ) :=
          (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hD_pow).trans_lt (by
            rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg hδ.le _)).trans_lt hlt)
        have hCr_pow := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hCr_lt hr
        rw [← Real.rpow_mul (by linarith), show (1 / r) * r = (1 : ℝ) by field_simp [hr.ne'],
          Real.rpow_one] at hCr_pow
        have ht_neg_pos : 0 < (t : ℝ) ^ (-r) := Real.rpow_pos_of_pos ht_pos _
        have hm := mul_lt_mul_of_pos_right hCr_pow ht_neg_pos
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero] at hm; linarith [ht_neg_pos.le]
      set gap : ℝ := (dualObj₃ f b α (y t) - dualObj₃ f b α yStar).toReal
      have hgap_nn : 0 ≤ gap := by
        by_contra hneg; rw [not_le] at hneg
        have hb := hbound (y t) (hy_feas t ht) (hy_top t ht)
        rw [Real.sqrt_eq_zero_of_nonpos hneg.le, zero_add] at hb
        nlinarith [norm_nonneg (y t - yStar)]
      have hgap_le_sqrt : gap ≤ Real.sqrt gap := by
        have hsqrt_le := Real.sqrt_one ▸ Real.sqrt_le_sqrt ((hrate t ht).trans hrate_le_one)
        nlinarith [Real.mul_self_sqrt hgap_nn, Real.sqrt_nonneg gap]
      have hnorm_t : ‖y t - yStar‖ ≤ 2 * C₃ * Real.sqrt C_rate * (t : ℝ) ^ (-r / 2) :=
        (hbound (y t) (hy_feas t ht) (hy_top t ht)).trans
          ((by nlinarith : C₃ * (Real.sqrt gap + gap) ≤ 2 * C₃ * Real.sqrt gap).trans
            ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrate t ht)) (by positivity)).trans_eq
              (by rw [sqrt_mul_rpow_neg hC_rate ht_pos]; ring)))
      have hm := mul_le_mul_of_nonneg_left hnorm_t (mul_nonneg two_pos.le (atomicOpNorm_nonneg A M))
      have hlt_B := mul_lt_mul_of_pos_right (by dsimp only [B₃]; linarith :
        4 * atomicOpNorm A M * C₃ * Real.sqrt C_rate < B₃) (Real.rpow_pos_of_pos ht_pos (-r / 2))
      have hB_lt : B₃ ^ (2 / r) * δ ^ (-2 / r) < (t : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)).trans_lt hlt
      linarith [mul_rpow_neg_half_lt_of_rpow_lt hB₃ hr hδ ht_pos hB_lt]

/-- **Finite-time polyhedral cone identification and recovery for `(P₁)`–`(D₁)`**. -/
theorem prop_polyhedral₁ (hAne : A.Nonempty) (hAfin : A.Finite) (hlam : 0 < lam)
    (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ) (hy : Tendsto y atTop (𝓝 yStar))
    (hC : ∀ t, IsEssConePolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ T : ℕ, ∀ t > T, Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
      IsMainFeasible A M f b α k (x t) ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε (x t) :=
  let ⟨T, hT⟩ := exists_threshold_of_tendsto A M hnd.1 hy
  ⟨T, fun t ht ↦ polyhedral_recovery_of_norm_sub_lt hAne hAfin hblanket hnd
    (subset_exposedAtoms_of_isPrimalDualOpt₁ hlam hOpt hnd.2.1) (hT t ht) (hC t) (hx t)⟩

/-- **Finite-time polyhedral cone identification and recovery for `(P₂)`–`(D₂)`**. -/
theorem prop_polyhedral₂ (hAfin : A.Finite) (h0 : (0 : E) ∈ convexHull ℝ A)
    (hOpt : IsPrimalDualOpt₂ A M f b τ xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ) (hy : Tendsto y atTop (𝓝 yStar))
    (hC : ∀ t, IsEssConePolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ T : ℕ, ∀ t > T, Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
      IsMainFeasible A M f b α k (x t) ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε (x t) :=
  let ⟨T, hT⟩ := exists_threshold_of_tendsto A M hnd.1 hy
  ⟨T, fun t ht ↦ polyhedral_recovery_of_norm_sub_lt (convexHull_nonempty_iff.1 ⟨0, h0⟩) hAfin
    hblanket hnd (subset_exposedAtoms_of_isPrimalDualOpt₂ h0 hAfin.isBounded hOpt hnd.2.1)
    (hT t ht) (hC t) (hx t)⟩

/-- **Finite-time polyhedral cone identification and recovery for `(P₃)`–`(D₃)`**. -/
theorem prop_polyhedral₃ (hAne : A.Nonempty) (hAfin : A.Finite)
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ) (hy : Tendsto y atTop (𝓝 yStar))
    (hC : ∀ t, IsEssConePolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ T : ℕ, ∀ t > T, Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
      IsMainFeasible A M f b α k (x t) ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε (x t) :=
  let ⟨T, hT⟩ := exists_threshold_of_tendsto A M hnd.1 hy
  ⟨T, fun t ht ↦ polyhedral_recovery_of_norm_sub_lt hAne hAfin hblanket hnd
    (subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hnd.2.1) (hT t ht) (hC t) (hx t)⟩

/-- **Polyhedral `O(δ^{-2/r})` iteration complexity bound for `(P₁)`–`(D₁)`**. -/
theorem coro_polyhedral₁ (hAne : A.Nonempty) (hAfin : A.Finite) (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g) (hlam : 0 < lam)
    (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S) (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    (hy_feas : ∀ t, 1 ≤ t → dualFeas₁ A M lam (y t)) (hy_top : ∀ t, 1 ≤ t → dualObj₁ f b (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₁ f b (y t) - dualObj₁ f b yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    (hC : ∀ t, IsEssConePolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → IsDeltaNondegenerate A M xStar S yStar δ → ∀ (t : ℕ), 1 ≤ t →
      K * δ ^ (-2 / r) < (t : ℝ) → Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
        IsMainFeasible A M f b α k (x t) ∧ IsAlgStoppingAt M f b α 0 (x t) :=
  let ⟨K, hK, hdist⟩ := exists_rate_bound_of_norm_sqrt A M hL hC_rate hr fun t ht ↦
    (norm_sub_le_sqrt_dualGap₁ hL hf hLip (hOpt.isDualOpt₁ hlam) hOpt.dualObj₁_ne_top
      (hy_feas t ht) (hy_top t ht)).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hrate t ht) (by positivity)))
  ⟨K, hK, fun δ hδ hnd t ht hlt ↦
    let ⟨h1, h2, h3⟩ := polyhedral_recovery_of_norm_sub_lt hAne hAfin hblanket hnd
      (subset_exposedAtoms_of_isPrimalDualOpt₁ hlam hOpt hnd.2.1) (hdist δ hδ t ht hlt)
      (hC t) (hx t)
    ⟨h1, h2, h3 0 le_rfl⟩⟩

/-- **Polyhedral `O(δ^{-2/r})` iteration complexity bound for `(P₂)`–`(D₂)`**. -/
theorem coro_polyhedral₂ (hAfin : A.Finite) (h0 : (0 : E) ∈ convexHull ℝ A) (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hOpt : IsPrimalDualOpt₂ A M f b τ xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S) (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    (hy_top : ∀ t, 1 ≤ t → dualObj₂ A M f b τ (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₂ A M f b τ (y t) - dualObj₂ A M f b τ yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    (hC : ∀ t, IsEssConePolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → IsDeltaNondegenerate A M xStar S yStar δ → ∀ (t : ℕ), 1 ≤ t →
      K * δ ^ (-2 / r) < (t : ℝ) → Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
        IsMainFeasible A M f b α k (x t) ∧ IsAlgStoppingAt M f b α 0 (x t) :=
  let hAne : A.Nonempty := convexHull_nonempty_iff.1 ⟨0, h0⟩
  let hAbd : IsBounded A := hAfin.isBounded
  let hτ : 0 ≤ τ := EReal.coe_nonneg.1 ((Convex.atomicGauge_nonneg A xStar).trans hOpt.1)
  let ⟨K, hK, hdist⟩ := exists_rate_bound_of_norm_sqrt A M hL hC_rate hr fun t ht ↦
    (norm_sub_le_sqrt_dualGap₂ hL hf hLip hAne hAbd hτ (hOpt.isDualOpt₂ h0 (.inr hAbd))
      hOpt.dualObj₂_ne_top (hy_top t ht)).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hrate t ht) (by positivity)))
  ⟨K, hK, fun δ hδ hnd t ht hlt ↦
    let ⟨h1, h2, h3⟩ := polyhedral_recovery_of_norm_sub_lt hAne hAfin hblanket hnd
      (subset_exposedAtoms_of_isPrimalDualOpt₂ h0 hAbd hOpt hnd.2.1) (hdist δ hδ t ht hlt)
      (hC t) (hx t)
    ⟨h1, h2, h3 0 le_rfl⟩⟩

/-- **Polyhedral `O(δ^{-2/r})` iteration complexity bound for `(P₃)`–`(D₃)`**. -/
theorem coro_polyhedral₃ (hAne : A.Nonempty) (hAfin : A.Finite) (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S) (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    (hy_feas : ∀ t, 1 ≤ t → dualFeas₃ A M (y t)) (hy_top : ∀ t, 1 ≤ t → dualObj₃ f b α (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₃ f b α (y t) - dualObj₃ f b α yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    (hC : ∀ t, IsEssConePolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → IsDeltaNondegenerate A M xStar S yStar δ → ∀ (t : ℕ), 1 ≤ t →
      K * δ ^ (-2 / r) < (t : ℝ) → Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
        IsMainFeasible A M f b α k (x t) ∧ IsAlgStoppingAt M f b α 0 (x t) := by
  obtain ⟨K, hK, hcase⟩ :=
    exists_rate_bound₃ hAne hAfin hL hf hLip hOpt hr hC_rate hy_feas hy_top hrate
  refine ⟨K, hK, fun δ hδ hnd t ht hlt ↦ ?_⟩
  rcases hcase δ hδ hnd t ht hlt with hAS | hdist
  · have ⟨Ak, htop, hCt_eq⟩ := hC t
    have hAk_eq : Ak = A := eq_of_isTopKAtoms_of_subset' hAfin hblanket hnd.2.1.1 hAS htop
    have hxStar_Ct : xStar ∈ C t :=
      hCt_eq ▸ hAk_eq ▸ mem_cone_of_isAtomicSupport_subset hAne hnd.2.1 hnd.2.1.1
    have hfit : f (b - M (x t)) ≤ α := ((hx t).2 xStar hxStar_Ct).trans hblanket.1
    exact ⟨fun a ha ↦ hCt_eq ▸ hAk_eq ▸ Convex.subset_cone A ha.1,
      ⟨hfit, (hC t).card_le (hx t).1⟩, by rw [isAlgStoppingAt_iff, add_zero]; exact hfit⟩
  · obtain ⟨h1, h2, h3⟩ := polyhedral_recovery_of_norm_sub_lt hAne hAfin hblanket hnd
      (subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hnd.2.1) hdist (hC t) (hx t)
    exact ⟨h1, h2, h3 0 le_rfl⟩

/-- **Centrosymmetric finite-time polyhedral span identification for `(P₁)`–`(D₁)`**. -/
theorem prop_polyhedral_centrosymmetric₁ (hAne : A.Nonempty) (hAfin : A.Finite)
    (hsym : IsCentrosymmetric A) (hlam : 0 < lam) (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ) (hy : Tendsto y atTop (𝓝 yStar))
    (hC : ∀ t, IsEssSpanPolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ T : ℕ, ∀ t > T, Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
      IsMainFeasible A M f b α k (x t) ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε (x t) :=
  let ⟨T, hT⟩ := exists_threshold_of_tendsto A M hnd.1 hy
  ⟨T, fun t ht ↦ polyhedral_span_recovery_of_norm_sub_lt hAne hAfin hsym hblanket hnd
    (subset_exposedAtoms_of_isPrimalDualOpt₁ hlam hOpt hnd.2.1) (hT t ht) (hC t) (hx t)⟩

/-- **Centrosymmetric finite-time polyhedral span identification for `(P₂)`–`(D₂)`**. -/
theorem prop_polyhedral_centrosymmetric₂ (hAne : A.Nonempty) (hAfin : A.Finite)
    (hsym : IsCentrosymmetric A) (hOpt : IsPrimalDualOpt₂ A M f b τ xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ) (hy : Tendsto y atTop (𝓝 yStar))
    (hC : ∀ t, IsEssSpanPolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ T : ℕ, ∀ t > T, Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
      IsMainFeasible A M f b α k (x t) ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε (x t) :=
  let h0 : (0 : E) ∈ convexHull ℝ A := zero_mem_convexHull_of_isCentrosymmetric hAne hsym
  let ⟨T, hT⟩ := exists_threshold_of_tendsto A M hnd.1 hy
  ⟨T, fun t ht ↦ polyhedral_span_recovery_of_norm_sub_lt hAne hAfin hsym hblanket hnd
    (subset_exposedAtoms_of_isPrimalDualOpt₂ h0 hAfin.isBounded hOpt hnd.2.1) (hT t ht) (hC t)
    (hx t)⟩

/-- **Centrosymmetric finite-time polyhedral span identification for `(P₃)`–`(D₃)`**. -/
theorem prop_polyhedral_centrosymmetric₃ (hAne : A.Nonempty) (hAfin : A.Finite)
    (hsym : IsCentrosymmetric A) (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S)
    (hnd : IsDeltaNondegenerate A M xStar S yStar δ) (hy : Tendsto y atTop (𝓝 yStar))
    (hC : ∀ t, IsEssSpanPolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ T : ℕ, ∀ t > T, Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
      IsMainFeasible A M f b α k (x t) ∧ ∀ ε ≥ 0, IsAlgStoppingAt M f b α ε (x t) :=
  let ⟨T, hT⟩ := exists_threshold_of_tendsto A M hnd.1 hy
  ⟨T, fun t ht ↦ polyhedral_span_recovery_of_norm_sub_lt hAne hAfin hsym hblanket hnd
    (subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hnd.2.1) (hT t ht) (hC t) (hx t)⟩

/-- **Centrosymmetric polyhedral `O(δ^{-2/r})` span-recovery bound for `(P₁)`–`(D₁)`**. -/
theorem coro_polyhedral_centrosymmetric₁ (hAne : A.Nonempty) (hAfin : A.Finite)
    (hsym : IsCentrosymmetric A) (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hlam : 0 < lam)
    (hOpt : IsPrimalDualOpt₁ A M f b lam xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S) (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    (hy_feas : ∀ t, 1 ≤ t → dualFeas₁ A M lam (y t)) (hy_top : ∀ t, 1 ≤ t → dualObj₁ f b (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₁ f b (y t) - dualObj₁ f b yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    (hC : ∀ t, IsEssSpanPolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → IsDeltaNondegenerate A M xStar S yStar δ → ∀ (t : ℕ), 1 ≤ t →
      K * δ ^ (-2 / r) < (t : ℝ) → Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
        IsMainFeasible A M f b α k (x t) ∧ IsAlgStoppingAt M f b α 0 (x t) :=
  let ⟨K, hK, hdist⟩ := exists_rate_bound_of_norm_sqrt A M hL hC_rate hr fun t ht ↦
    (norm_sub_le_sqrt_dualGap₁ hL hf hLip (hOpt.isDualOpt₁ hlam) hOpt.dualObj₁_ne_top
      (hy_feas t ht) (hy_top t ht)).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hrate t ht) (by positivity)))
  ⟨K, hK, fun δ hδ hnd t ht hlt ↦
    let ⟨h1, h2, h3⟩ := polyhedral_span_recovery_of_norm_sub_lt hAne hAfin hsym hblanket hnd
      (subset_exposedAtoms_of_isPrimalDualOpt₁ hlam hOpt hnd.2.1) (hdist δ hδ t ht hlt)
      (hC t) (hx t)
    ⟨h1, h2, h3 0 le_rfl⟩⟩

/-- **Centrosymmetric polyhedral `O(δ^{-2/r})` span-recovery bound for `(P₂)`–`(D₂)`**. -/
theorem coro_polyhedral_centrosymmetric₂ (hAne : A.Nonempty) (hAfin : A.Finite)
    (hsym : IsCentrosymmetric A) (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g) (hOpt : IsPrimalDualOpt₂ A M f b τ xStar yStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S) (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    (hy_top : ∀ t, 1 ≤ t → dualObj₂ A M f b τ (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₂ A M f b τ (y t) - dualObj₂ A M f b τ yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    (hC : ∀ t, IsEssSpanPolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → IsDeltaNondegenerate A M xStar S yStar δ → ∀ (t : ℕ), 1 ≤ t →
      K * δ ^ (-2 / r) < (t : ℝ) → Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
        IsMainFeasible A M f b α k (x t) ∧ IsAlgStoppingAt M f b α 0 (x t) :=
  let h0 : (0 : E) ∈ convexHull ℝ A := zero_mem_convexHull_of_isCentrosymmetric hAne hsym
  let hAbd : IsBounded A := hAfin.isBounded
  let hτ : 0 ≤ τ := EReal.coe_nonneg.1 ((Convex.atomicGauge_nonneg A xStar).trans hOpt.1)
  let ⟨K, hK, hdist⟩ := exists_rate_bound_of_norm_sqrt A M hL hC_rate hr fun t ht ↦
    (norm_sub_le_sqrt_dualGap₂ hL hf hLip hAne hAbd hτ (hOpt.isDualOpt₂ h0 (.inr hAbd))
      hOpt.dualObj₂_ne_top (hy_top t ht)).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hrate t ht) (by positivity)))
  ⟨K, hK, fun δ hδ hnd t ht hlt ↦
    let ⟨h1, h2, h3⟩ := polyhedral_span_recovery_of_norm_sub_lt hAne hAfin hsym hblanket hnd
      (subset_exposedAtoms_of_isPrimalDualOpt₂ h0 hAbd hOpt hnd.2.1) (hdist δ hδ t ht hlt)
      (hC t) (hx t)
    ⟨h1, h2, h3 0 le_rfl⟩⟩

/-- **Centrosymmetric polyhedral `O(δ^{-2/r})` span-recovery bound for `(P₃)`–`(D₃)`**. -/
theorem coro_polyhedral_centrosymmetric₃ (hAne : A.Nonempty) (hAfin : A.Finite)
    (hsym : IsCentrosymmetric A) (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f)
    (hLip : TauCeti.HasLipschitzGrad L f g)
    (hOpt : IsPrimalDualOpt₃ A M f b α xStar yStar betaStar)
    (hblanket : IsBlanketFeasible A M f b α k xStar S) (hr : 0 < r) (hC_rate : 0 ≤ C_rate)
    (hy_feas : ∀ t, 1 ≤ t → dualFeas₃ A M (y t)) (hy_top : ∀ t, 1 ≤ t → dualObj₃ f b α (y t) ≠ ⊤)
    (hrate : ∀ t : ℕ, 1 ≤ t →
      (dualObj₃ f b α (y t) - dualObj₃ f b α yStar).toReal ≤ C_rate * (t : ℝ) ^ (-r))
    (hC : ∀ t, IsEssSpanPolyhedral A k (M.adjoint (y t)) (C t))
    (hx : ∀ t, IsConeRecoveredSol M f b (C t) (x t)) :
    ∃ K > 0, ∀ (δ : ℝ), 0 < δ → IsDeltaNondegenerate A M xStar S yStar δ → ∀ (t : ℕ), 1 ≤ t →
      K * δ ^ (-2 / r) < (t : ℝ) → Convex.exposedAtoms A (M.adjoint yStar) ⊆ C t ∧
        IsMainFeasible A M f b α k (x t) ∧ IsAlgStoppingAt M f b α 0 (x t) := by
  obtain ⟨K, hK, hcase⟩ :=
    exists_rate_bound₃ hAne hAfin hL hf hLip hOpt hr hC_rate hy_feas hy_top hrate
  refine ⟨K, hK, fun δ hδ hnd t ht hlt ↦ ?_⟩
  rcases hcase δ hδ hnd t ht hlt with hAS | hdist
  · have ⟨Ak, htop, hCt_eq⟩ := hC t
    have hAk_eq : Ak = A := eq_of_isTopKAtoms_of_subset' hAfin hblanket hnd.2.1.1 hAS htop
    have hxStar_Ct : xStar ∈ C t := hCt_eq ▸ hAk_eq ▸
      cone_subset_span A (mem_cone_of_isAtomicSupport_subset hAne hnd.2.1 hnd.2.1.1)
    have hfit : f (b - M (x t)) ≤ α := ((hx t).2 xStar hxStar_Ct).trans hblanket.1
    exact ⟨fun a ha ↦ hCt_eq ▸ hAk_eq ▸ Submodule.subset_span ha.1,
      ⟨hfit, (hC t).card_le hsym (hx t).1⟩, by rw [isAlgStoppingAt_iff, add_zero]; exact hfit⟩
  · obtain ⟨h1, h2, h3⟩ := polyhedral_span_recovery_of_norm_sub_lt hAne hAfin hsym hblanket hnd
      (subset_exposedAtoms_of_isPrimalDualOpt₃ hOpt hnd.2.1) hdist (hC t) (hx t)
    exact ⟨h1, h2, h3 0 le_rfl⟩

end ComplexityAndCentrosymmetry

/-! ### 4. Sparse Vector Recovery (BPDN) and 3-D Joint Witness -/

section BPDNAndJointWitness

/-- **Sparse-recovery feasibility**: with `A = signedUnitVectors n`, `IsMainFeasible` coincides
with `f (b - M x) ≤ α` and at most `k` nonzero coordinates of `x`. -/
theorem isMainFeasible_signedUnitVectors_iff {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {M : EuclideanSpace ℝ (Fin n) →L[ℝ] F} {f : F → ℝ} {b : F} {α : ℝ}
    {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    IsMainFeasible (signedUnitVectors n) M f b α k x ↔
      f (b - M x) ≤ α ∧ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ k := by
  rw [isMainFeasible_iff, atomicCard_signedUnitVectors, Nat.cast_le]

/-- **Basis pursuit denoising equivalence**: `(P₃)` with `A = signedUnitVectors n` and `f w = ‖w‖`
minimizes `∑ i, |x i|` subject to `‖b - M x‖ ≤ α`. -/
theorem isPrimalOpt₃_signedUnitVectors_iff {n : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {M : EuclideanSpace ℝ (Fin n) →L[ℝ] F} {b : F} {α : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsPrimalOpt₃ (signedUnitVectors n) M (fun w ↦ ‖w‖) b α xStar ↔
      ‖b - M xStar‖ ≤ α ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖b - M x‖ ≤ α →
        ∑ i : Fin n, |xStar i| ≤ ∑ i : Fin n, |x i| := by
  simp only [isPrimalOpt₃_iff, primalFeas₃_iff, primalObj₃_apply, atomicGauge_signedUnitVectors,
    EReal.coe_le_coe_iff]

/-- **Underdetermined 3-D joint witness for polyhedral primal retrieval**: on
`EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)` (`m = 2 < 3 = n`) with
`A = signedUnitVectors 3`, `k = 1`, `M x = ![x 0 + 2⁻¹ * x 2, x 1]`, `f w = ‖w‖ ^ 2 / 2`,
`b = ![2, 0]`, `lam = 1`, `α = 2⁻¹`, `xStar = e₀`, `yStar = ![1, 0]`, `S = {e₀}`, and `δ = 2⁻¹`,
all standing convex-smoothness, primal–dual optimality, blanket-feasibility, centrosymmetry, and
`δ`-nondegeneracy hypotheses hold simultaneously. -/
theorem exists_polyhedral_joint_witness_fin_three :
    let A : Set (EuclideanSpace ℝ (Fin 3)) := signedUnitVectors 3
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let xStar : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let S : Set (EuclideanSpace ℝ (Fin 3)) := {EuclideanSpace.single 0 1}
    ∃ M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x, M x = WithLp.toLp 2 ![x 0 + (2⁻¹ : ℝ) * x 2, x 1]) ∧
        A.Finite ∧ A.Nonempty ∧ IsCentrosymmetric A ∧ ConvexOn ℝ Set.univ f ∧
        TauCeti.HasLipschitzGrad 1 f id ∧ IsPrimalDualOpt₁ A M f b 1 xStar yStar ∧
        IsBlanketFeasible A M f b (2⁻¹) 1 xStar S ∧
        IsDeltaNondegenerate A M xStar S yStar (2⁻¹) ∧ xStar ≠ 0 := by
  intro A f b xStar yStar S
  let MLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + (2⁻¹ : ℝ) * x 2, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [Matrix.cons_val_zero]; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [Matrix.cons_val_zero]; ring }
  let M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) := MLin.toContinuousLinearMap
  have hM : ∀ x, M x = WithLp.toLp 2 ![x 0 + (2⁻¹ : ℝ) * x 2, x 1] := fun _ ↦ rfl
  set zStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 2⁻¹]
  have hMadj : M.adjoint yStar = zStar := ext_inner_left ℝ fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, hM, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]; simp [yStar, zStar, RCLike.inner_apply]
  have hsup : Convex.erealSupportFun A (M.adjoint yStar) = 1 := by
    rw [hMadj, erealSupportFun_signedUnitVectors (by decide : 0 < 3), ← EReal.coe_one,
      EReal.coe_eq_coe_iff]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
      ((by norm_num [zStar] : (1 : ℝ) = ‖zStar.ofLp 0‖).trans_le (norm_le_pi_norm zStar.ofLp 0))
    fin_cases i <;> norm_num [zStar]
  have hS_supp : Convex.IsAtomicSupport A xStar S := by
    have hS_eq : signedUnitSupport xStar = S := by
      ext a; rw [mem_signedUnitSupport_iff]
      refine ⟨?_, fun ha ↦ ⟨0, by simp [xStar], by simpa [xStar, S] using ha⟩⟩
      rintro ⟨i, hi, rfl⟩; fin_cases i <;> [simp [xStar, S]; simp [xStar] at hi; simp [xStar] at hi]
    exact hS_eq ▸ isAtomicSupport_signedUnitSupport xStar
  have hy_sq : ‖yStar‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [yStar]
  have hr_sq : ‖b - M xStar‖ ^ 2 = 1 := by
    rw [hM, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [b, xStar]
  have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun w ↦ (f w : EReal)) yStar = ((2⁻¹ : ℝ) : EReal) := by
    have heq := TauCeti.fenchelConjugate_half_mul_norm_sq
      (H := EuclideanSpace ℝ (Fin 2)) (L := 1) zero_lt_one yStar
    have hf_eq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ (f w : EReal)) =
        fun w ↦ (((1 / 2) * ‖w‖ ^ 2 : ℝ) : EReal) := by ext w; congr 1; dsimp only [f]; ring
    rw [hf_eq, heq, hy_sq]; norm_num
  have hfx : f (b - M xStar) = 2⁻¹ := by dsimp only [f]; rw [hr_sq]; norm_num
  have hopt : IsPrimalDualOpt₁ A M f b 1 xStar yStar := by
    refine ⟨by rw [dualFeas₁_iff, hsup, EReal.coe_one], ?_⟩
    rw [primalObj₁_def, dualObj₁_def, hconj, atomicGauge_signedUnitVectors, Fin.sum_univ_three]
    have hby : ⟪b, yStar⟫_ℝ = 2 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [b, yStar]
    have hg : (|xStar 0| + |xStar 1| + |xStar 2| : ℝ) = 1 := by norm_num [xStar]
    rw [hfx, hby, hg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_eq_coe_iff]; norm_num
  have hnd : IsDeltaNondegenerate A M xStar S yStar (2⁻¹) := by
    refine ⟨by norm_num, hS_supp, fun a ha ↦ ?_⟩
    rw [hsup, ← EReal.coe_one, ← EReal.coe_sub, hMadj]
    obtain ⟨i, rfl | rfl⟩ := (mem_signedUnitVectors_iff).1 ha
    · fin_cases i <;> [exact Or.inl rfl; skip; skip] <;>
        (right; rw [EReal.coe_le_coe_iff, EuclideanSpace.inner_single_left]; norm_num [zStar])
    · right; rw [EReal.coe_le_coe_iff, inner_neg_left, EuclideanSpace.inner_single_left]
      fin_cases i <;> norm_num [zStar]
  refine ⟨M, hM, isFinite_signedUnitVectors 3,
    ⟨xStar, (mem_signedUnitVectors_iff).2 ⟨0, .inl rfl⟩⟩, isCentrosymmetric_signedUnitVectors 3,
    ?_, TauCeti.hasLipschitzGrad_half_norm_sq, hopt, ⟨hfx.le, hS_supp, by simp [S]⟩, hnd, fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [xStar] at h0⟩
  simpa [f, div_eq_inv_mul] using
    TauCeti.convexOn_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) zero_le_one

end BPDNAndJointWitness

end Papers.arxiv_2107_11373

end
