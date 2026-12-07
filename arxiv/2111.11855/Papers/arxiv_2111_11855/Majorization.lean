module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Pinching
public import Papers.arxiv_2111_11855.HermitianDiscrepancy

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Majorization Inequalities, Pinching, and Anti-Pinching

First half of Section 4.4 (`properties.tex`, lines 398--441) of
*Introducing Discrepancy Values of Matrices and their Application to Bounding Norms of Commutators*
by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`): Mirsky's singular-value difference
majorization and Wielandt eigenvalue difference bounds, Proposition 4.14
with Hermitian lower-bound repairs and normal-matrix counterexamples, Proposition 4.15 (general
orthogonal-projection pinching via `Matrix.pinching`), and Proposition 4.16 for $2$-projection
and $m$-projection anti-pinching with the
$3$-block counterexample.

## Main declarations

* Shared singular-value, eigenvalue, continuity, and variational helpers:
  `toEuclideanLin_mul_apply`, `exp_mem_unitaryGroup_of_conjTranspose_eq_neg`,
  `filter_lt_eq_map_castLE`, `exists_finset_sum_eq_prefixSum_decSort`,
  `sum_re_inner_le_discrepancyNorm`, `continuous_sum`, `tendsto_sum`, `continuous_kyFanNorm_rect`,
  `continuous_singularValues_rect`, `sub_le_of_forall_exists_step`,
  `tendsto_subseq_singularValues_deriv`, `eigVal`, `eigVal_def`,
  `eigVal_apply`, `antitone_eigVal`, `exists_orthonormalBasis_eigVal`, `eigVal_add_real_smul_one`,
  `eigVal_neg`, `singularValuesVec_eq_decSort_abs_eigVal`,
  `singularValuesVec_of_eigenvalues₀_nonneg`, `sum_eigVal_sub_le`, `discrepancyNorm_sum_le`
* `discrepancyNorm_neg`, `discrepancyValues_neg`, `prefixSum_discrepancyValues_eq`
* `isWeaklyMajorizedBy_decSort_abs_singularValuesVec_sub` (Mirsky)
* `isWeaklyMajorizedBy_discrepancyValues_add`, `isWeaklyMajorizedBy_discrepancyValues_sub`
  (Proposition 4.14(1) upper bounds),
  `abs_discrepancyNorm_sub_le_sub`, `abs_discrepancyNorm_sub_le_add`,
  `isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub_of_isHermitian`,
  `isWeaklyMajorizedBy_decSort_abs_discrepancyValues_add_of_isHermitian`,
  `not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub`,
  `not_isWeaklyMajorizedBy_abs_discrepancyValues_sub`,
  `not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_add`,
  `not_isWeaklyMajorizedBy_abs_discrepancyValues_add`,
  `isWeaklyMajorizedBy_discrepancyValues_singularValuesVec` (Proposition 4.14(2))
* `coordProj`, `coordProj_def`, `coordProj_apply`, `isStarProjection_coordProj`, `sum_coordProj`,
  `pinching`, `pinching_def`, `pinching_apply`, `elphickWocjanUnitary_mem_unitaryGroup`,
  `matrixPinching_eq_avg_unitary_conj`, `pinching_eq_avg_unitary_conj`,
  `isWeaklyMajorizedBy_discrepancyValues_matrixPinching`,
  `isWeaklyMajorizedBy_discrepancyValues_matrixPinching_fintype`,
  `isWeaklyMajorizedBy_discrepancyValues_pinching` (Proposition 4.15)
* `antiPinching`, `antiPinching_def`, `antiPinching_apply`, `antiPinching_eq_sub_pinching`,
  `isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_two`,
  `isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_smul`,
  `isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_smul_fintype`,
  `isWeaklyMajorizedBy_discrepancyValues_antiPinching_two` (Proposition 4.16 for $2$ blocks),
  `isWeaklyMajorizedBy_discrepancyValues_antiPinching_smul`,
  `not_isWeaklyMajorizedBy_discrepancyValues_antiPinching_three`
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Basic helpers, Mirsky singular-value difference majorization, and Wielandt sums -/

section WielandtMirsky
variable {n : ℕ}

@[simp] theorem discrepancyNorm_neg (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm (-A) k = discrepancyNorm A k := by
  simpa using discrepancyNorm_smul (-1 : ℂ) A k

@[simp] theorem discrepancyValues_neg (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues (-A) = discrepancyValues A := by
  simpa using discrepancyValues_smul (-1 : ℂ) A

/-- Prefix sums of `discrepancyValues A` equal `discrepancyNorm A k` for all `k : ℕ`. -/
theorem prefixSum_discrepancyValues_eq (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    TauCeti.prefixSum k (discrepancyValues A) = discrepancyNorm A k := by
  rcases le_or_gt k n with hkn | hnk
  · exact prefixSum_discrepancyValues A hkn
  · rw [TauCeti.prefixSum_of_le hnk.le, ← TauCeti.prefixSum_of_le le_rfl,
      prefixSum_discrepancyValues A le_rfl, discrepancyNorm_of_le A hnk.le]

/-- Matrix multiplication corresponds to composition of `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {p q s : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    (N : Matrix (Fin q) (Fin s) ℂ) (x : EuclideanSpace ℂ (Fin s)) :
    toEuclideanLin (M * N) x = toEuclideanLin M (toEuclideanLin N x) := by
  simp [toLpLin_apply, Matrix.mulVec_mulVec]

/-- The matrix exponential of a skew-Hermitian matrix ($S^* = -S$) is unitary. -/
theorem exp_mem_unitaryGroup_of_conjTranspose_eq_neg {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : Sᴴ = -S) : NormedSpace.exp S ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hS,
    ← Matrix.exp_add_of_commute (-S) S (Commute.neg_left rfl), neg_add_cancel,
    NormedSpace.exp_zero]

/-- Initial segment of `Fin N` with `(j : ℕ) < m` as the image of `Fin.castLEEmb`. -/
theorem filter_lt_eq_map_castLE {N m : ℕ} (hmn : m ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < m) = Finset.univ.map (Fin.castLEEmb hmn) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castLEEmb_apply]
  exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩

/-- Every length-$m$ prefix sum of `TauCeti.decSort z` equals the sum of `z` over some
$m$-element subset of `Fin N`. -/
theorem exists_finset_sum_eq_prefixSum_decSort {N m : ℕ} (z : Fin N → ℝ) (hmn : m ≤ N) :
    ∃ S : Finset (Fin N), S.card = m ∧ TauCeti.prefixSum m (TauCeti.decSort z) = ∑ i ∈ S, z i := by
  let S : Finset (Fin N) :=
    Finset.univ.map ((Fin.castLEEmb hmn).trans (Tuple.sortDesc z).toEmbedding)
  refine ⟨S, by simp [S], ?_⟩
  rw [TauCeti.prefixSum_def, filter_lt_eq_map_castLE hmn, Finset.sum_map, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [TauCeti.decSort_eq_comp_sortDesc]

/-- Frame bound for the discrepancy norm: for orthonormal $r$-frames `u`, `v` satisfying
$\sum_j \langle u_j, v_j \rangle = 0$, $\sum_j \mathrm{Re}\,\langle u_j, A v_j \rangle \le
\|A\|_{(r)}^\delta$. -/
theorem sum_re_inner_le_discrepancyNorm {N r : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {u v : Fin r → EuclideanSpace ℂ (Fin N)} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (htr : ∑ j : Fin r, inner ℂ (u j) (v j) = 0) :
    ∑ j : Fin r, (inner ℂ (u j) (toEuclideanLin A (v j))).re ≤ discrepancyNorm A r := by
  let U : Matrix (Fin N) (Fin r) ℂ := Matrix.of fun i j ↦ (u j).ofLp i
  let V : Matrix (Fin N) (Fin r) ℂ := Matrix.of fun i j ↦ (v j).ofLp i
  have hU : IsMatrixIsometry U := by
    rw [isMatrixIsometry_iff]; ext i j
    simpa [U, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using
      orthonormal_iff_ite.mp hu i j
  have hV : IsMatrixIsometry V := by
    rw [isMatrixIsometry_iff]; ext i j
    simpa [V, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, mul_comm] using
      orthonormal_iff_ite.mp hv i j
  have htr0 : (V * Uᴴ).trace = 0 := by
    rw [trace_mul_comm, ← htr, Matrix.trace]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [U, V, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  have hmem : V * Uᴴ ∈ tracelessKyFanDualBall N r :=
    tracelessPartialIsometrySet_subset_tracelessKyFanDualBall N r
      ((mem_tracelessPartialIsometrySet_iff).mpr
        ⟨(mem_partialIsometryOrderSet_iff).mpr ⟨U, V, hU, hV, rfl⟩, htr0⟩)
  have hval :
      (A * (V * Uᴴ)).trace.re = ∑ j : Fin r, (inner ℂ (u j) (toEuclideanLin A (v j))).re := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [U, V, diag_apply, Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.star_def, mul_comm]
  rw [← hval]; exact (isGreatest_re_trace_tracelessKyFanDualBall A r).2 ⟨V * Uᴴ, hmem, rfl⟩

/-- Finite sums of continuous real-valued functions are continuous. -/
theorem continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Finite sums preserve `Filter.Tendsto` in a topological additive commutative monoid. -/
theorem tendsto_sum {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hbt ih =>
    simp_rw [Finset.sum_insert hbt]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the Ky Fan $k$-norm on rectangular matrices $M_{p, q}(\mathbb{C})$. -/
theorem continuous_kyFanNorm_rect {p q : ℕ} (k : ℕ) :
    Continuous (fun A : Matrix (Fin p) (Fin q) ℂ ↦ kyFanNorm A k) := by
  let lin := (Matrix.toEuclideanLin : Matrix (Fin p) (Fin q) ℂ ≃ₗ[ℂ]
    (EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p))).toLinearMap
  let s := (TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ _ _ k).toSeminorm.comp lin
  exact s.continuous_of_finiteDimensional.congr fun A ↦ by simp [s, lin, kyFanNorm_def]

/-- Continuity of the $r$-th singular value on rectangular matrices $M_{p, q}(\mathbb{C})$. -/
theorem continuous_singularValues_rect {p q : ℕ} (r : ℕ) :
    Continuous (fun A : Matrix (Fin p) (Fin q) ℂ ↦ (toEuclideanLin A).singularValues r) :=
  ((continuous_kyFanNorm_rect (r + 1)).sub (continuous_kyFanNorm_rect r)).congr fun A ↦ by
    rw [Pi.sub_apply, kyFanNorm_succ, add_sub_cancel_left]

/-- Forward step-increment bound on `[0, 1]` implies `f 1 - f 0 ≤ C`. -/
theorem sub_le_of_forall_exists_step {f : ℝ → ℝ} {C : ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hstep : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ B > C, ∃ h > 0, t + h ≤ 1 ∧ f (t + h) - f t ≤ B * h) :
    f 1 - f 0 ≤ C := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let B : ℝ := C + ε / 2
  have hfr := continuousOn_iff_continuous_domRestrict.mp hf
  let K : Set (Set.Icc (0 : ℝ) 1) := {x | f x.1 - f 0 ≤ B * x.1}
  have hK : IsClosed K :=
    isClosed_le (hfr.sub continuous_const) (continuous_const.mul continuous_subtype_val)
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.isCompact.exists_isMaxOn
    ⟨⟨0, le_rfl, zero_le_one⟩, by simp [K]⟩ continuous_subtype_val.continuousOn
  have hx₀1 : (x₀ : ℝ) = 1 := by
    by_contra hne
    obtain ⟨h, hh0, hh1, hinc⟩ :=
      hstep x₀ ⟨x₀.2.1, lt_of_le_of_ne x₀.2.2 hne⟩ B (by dsimp [B]; linarith)
    have hx₁K : (⟨(x₀ : ℝ) + h, by linarith [x₀.2.1], hh1⟩ : Set.Icc (0 : ℝ) 1) ∈ K := by
      change f ((x₀ : ℝ) + h) - f 0 ≤ B * ((x₀ : ℝ) + h)
      have hx₀_le : f x₀.1 - f 0 ≤ B * x₀.1 := hx₀K; linarith
    linarith [show (x₀ : ℝ) + h ≤ x₀ from hx₀max hx₁K]
  have hfinal : f x₀.1 - f 0 ≤ B * x₀.1 := hx₀K
  rw [hx₀1, mul_one] at hfinal; dsimp [B] at hfinal; linarith

private lemma isCompact_orthonormal {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    IsCompact {v : ι → E | Orthonormal ℂ v} := by
  cases nonempty_fintype ι; classical
  refine (isCompact_univ_pi fun _ : ι ↦ isCompact_closedBall (0 : E) 1).of_isClosed_subset ?_
    fun v hv i _ ↦ by simp [Metric.mem_closedBall, dist_zero_right, hv.1 i]
  rw [show {v : ι → E | Orthonormal ℂ v} =
      ⋂ (i : ι) (j : ι), {v : ι → E | inner ℂ (v i) (v j) = if i = j then 1 else 0} by
    ext v; simp [orthonormal_iff_ite]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const

private lemma exists_singular_frames {p q m : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) (hm : m ≤ min p q) :
    ∃ (u : Fin m → EuclideanSpace ℂ (Fin q)) (w : Fin m → EuclideanSpace ℂ (Fin p)),
      Orthonormal ℂ u ∧ Orthonormal ℂ w ∧
      (∀ r : Fin m, toEuclideanLin M (u r) = ((toEuclideanLin M).singularValues r : ℂ) • w r) ∧
      (∀ r : Fin m, toEuclideanLin Mᴴ (w r) = ((toEuclideanLin M).singularValues r : ℂ) • u r) := by
  let A := toEuclideanLin M
  let eqQ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := q))).symm
  let eqP := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := p))).symm
  obtain ⟨wB, hwB⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  let u : Fin m → EuclideanSpace ℂ (Fin q) := fun r ↦ A.rightSingularBasis (eqQ ⟨r, by omega⟩)
  let w : Fin m → EuclideanSpace ℂ (Fin p) := fun r ↦ wB (eqP ⟨r, by omega⟩)
  refine ⟨u, w,
    A.rightSingularBasis.orthonormal.comp _ (eqQ.injective.comp (Fin.castLE_injective (by omega))),
    wB.orthonormal.comp _ (eqP.injective.comp (Fin.castLE_injective (by omega))),
    fun r ↦ ?_, fun r ↦ ?_⟩
  · have hap := A.apply_rightSingularBasis (eqQ ⟨r, by omega⟩)
    have hval : (eqQ ⟨r, by omega⟩ : ℕ) = r := rfl
    rw [hval] at hap
    by_cases hs0 : A.singularValues r = 0
    · simp [u, A, hap, hs0]
    · simpa [u, w, A, ← hwB (eqQ ⟨r, by omega⟩) (eqP ⟨r, by omega⟩) rfl (by simpa [hval] using hs0)]
        using hap
  · rw [toEuclideanLin_conjTranspose_eq_adjoint]
    by_cases hs0 : A.singularValues r = 0
    · rw [hs0]; simp only [Complex.ofReal_zero, zero_smul]; refine ext_inner_right ℂ fun x ↦ ?_
      rw [LinearMap.adjoint_inner_left, inner_zero_left, A.apply_eq_sum_singularValues_smul x,
        inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [inner_smul_right, inner_smul_right]
      by_cases hsi : A.singularValues i = 0
      · simp [hsi]
      · have hip : (i : ℕ) < p := by
          by_contra! hge; exact hsi (A.singularValues_of_finrank_le_right (by simpa using hge))
        have hne : eqP ⟨r, by omega⟩ ≠ eqP ⟨i, hip⟩ := fun h ↦
          hsi ((congrArg Fin.val (eqP.injective h)) ▸ hs0)
        simp [← hwB i (eqP ⟨i, hip⟩) rfl hsi, w, wB.orthonormal.2 hne]
    · have hval : (eqQ ⟨r, by omega⟩ : ℕ) = r := rfl
      rw [show w r = A.leftSingularVector (eqQ ⟨r, by omega⟩) from
        hwB (eqQ ⟨r, by omega⟩) (eqP ⟨r, by omega⟩) rfl (by simpa [hval] using hs0),
        A.adjoint_leftSingularVector, hval]; rfl

/-- Subsequential directional derivative of singular values along a differentiable matrix curve
`M : ℝ → Matrix (Fin p) (Fin q) ℂ`, together with limiting orthonormal singular frames. -/
theorem tendsto_subseq_singularValues_deriv {p q m : ℕ} (hm : m ≤ min p q)
    {M : ℝ → Matrix (Fin p) (Fin q) ℂ} {M' : Matrix (Fin p) (Fin q) ℂ} {t₀ : ℝ}
    (hderiv : HasDerivAt M M' t₀) {hseq : ℕ → ℝ} (hh_pos : ∀ l, 0 < hseq l)
    (hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0)) :
    ∃ (u₀ : Fin m → EuclideanSpace ℂ (Fin q)) (w₀ : Fin m → EuclideanSpace ℂ (Fin p)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Orthonormal ℂ u₀ ∧ Orthonormal ℂ w₀ ∧
      (∀ r : Fin m,
        toEuclideanLin (M t₀) (u₀ r) = ((toEuclideanLin (M t₀)).singularValues r : ℂ) • w₀ r) ∧
      (∀ r : Fin m,
        toEuclideanLin (M t₀)ᴴ (w₀ r) = ((toEuclideanLin (M t₀)).singularValues r : ℂ) • u₀ r) ∧
      (∀ r : Fin m, Filter.Tendsto
        (fun l ↦ ((toEuclideanLin (M (t₀ + hseq (φ l)))).singularValues r -
          (toEuclideanLin (M t₀)).singularValues r) / hseq (φ l))
        Filter.atTop (nhds (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re)) := by
  choose uSeq wSeq huSeq hwSeq hMu hMhw using fun l ↦ exists_singular_frames (M (t₀ + hseq l)) hm
  obtain ⟨⟨u₀, w₀⟩, ⟨hu₀, hw₀⟩, φ, hφ, hlim⟩ :=
    (isCompact_orthonormal.prod isCompact_orthonormal).tendsto_subseq
      (x := fun l ↦ (uSeq l, wSeq l)) (fun l ↦ ⟨huSeq l, hwSeq l⟩)
  have hu_lim (r : Fin m) : Filter.Tendsto (fun l ↦ uSeq (φ l) r) Filter.atTop (nhds (u₀ r)) :=
    ((continuous_apply r).comp continuous_fst).tendsto (u₀, w₀) |>.comp hlim
  have hw_lim (r : Fin m) : Filter.Tendsto (fun l ↦ wSeq (φ l) r) Filter.atTop (nhds (w₀ r)) :=
    ((continuous_apply r).comp continuous_snd).tendsto (u₀, w₀) |>.comp hlim
  have hhφ : Filter.Tendsto (fun l ↦ hseq (φ l)) Filter.atTop (nhds 0) :=
    hh_lim.comp hφ.tendsto_atTop
  have htφ : Filter.Tendsto (fun l ↦ t₀ + hseq (φ l)) Filter.atTop (nhds t₀) := by
    simpa using (tendsto_const_nhds (x := t₀)).add hhφ
  have hMφ : Filter.Tendsto (fun l ↦ M (t₀ + hseq (φ l))) Filter.atTop (nhds (M t₀)) :=
    hderiv.hasFDerivAt.continuousAt.tendsto.comp htφ
  have happly_lim {a b : ℕ} {N : ℕ → Matrix (Fin a) (Fin b) ℂ} {N₀ : Matrix (Fin a) (Fin b) ℂ}
      {z : ℕ → EuclideanSpace ℂ (Fin b)} {z₀ : EuclideanSpace ℂ (Fin b)}
      (hN : Filter.Tendsto N Filter.atTop (nhds N₀))
      (hz : Filter.Tendsto z Filter.atTop (nhds z₀)) :
      Filter.Tendsto (fun l ↦ toEuclideanLin (N l) (z l)) Filter.atTop
        (nhds (toEuclideanLin N₀ z₀)) := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin a ↦ ℂ)).tendsto (N₀ *ᵥ z₀.ofLp)).comp
      ((tendsto_pi_nhds (f := fun l i ↦ ∑ j : Fin b, N l i j * (z l).ofLp j)).mpr
        fun i ↦ ?_) |>.congr fun l ↦ by rw [Function.comp_apply, toLpLin_apply]; rfl
    exact tendsto_sum Finset.univ fun j _ ↦
      (((continuous_apply j).comp (continuous_apply i)).tendsto N₀ |>.comp hN).mul
        ((PiLp.continuous_apply 2 _ j).tendsto z₀ |>.comp hz)
  have hu₀_eq (r : Fin m) :
      toEuclideanLin (M t₀) (u₀ r) = ((toEuclideanLin (M t₀)).singularValues r : ℂ) • w₀ r :=
    tendsto_nhds_unique (happly_lim hMφ (hu_lim r))
      (((Complex.continuous_ofReal.tendsto _).comp
        ((continuous_singularValues_rect r).tendsto (M t₀) |>.comp hMφ)).smul (hw_lim r)
        |>.congr fun l ↦ (hMu (φ l) r).symm)
  have hw₀_eq (r : Fin m) :
      toEuclideanLin (M t₀)ᴴ (w₀ r) = ((toEuclideanLin (M t₀)).singularValues r : ℂ) • u₀ r :=
    tendsto_nhds_unique (happly_lim (continuous_id.matrix_conjTranspose.tendsto (M t₀) |>.comp hMφ)
      (hw_lim r)) (((Complex.continuous_ofReal.tendsto _).comp
        ((continuous_singularValues_rect r).tendsto (M t₀) |>.comp hMφ)).smul (hu_lim r)
        |>.congr fun l ↦ (hMhw (φ l) r).symm)
  refine ⟨u₀, w₀, φ, hφ, hu₀, hw₀, hu₀_eq, hw₀_eq, fun r ↦ ?_⟩
  let dM : ℕ → Matrix (Fin p) (Fin q) ℂ := fun l ↦ (hseq (φ l))⁻¹ • (M (t₀ + hseq (φ l)) - M t₀)
  have hdM : Filter.Tendsto dM Filter.atTop (nhds M') := by
    simpa [dM] using hderiv.hasFDerivAt.hasFDerivWithinAt.lim (v := (1 : ℝ)) hhφ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun l ↦ by
        simp [(hh_pos (φ l)).ne']))
  have hdMh : Filter.Tendsto (fun l ↦ (dM l)ᴴ) Filter.atTop (nhds M'ᴴ) :=
    continuous_id.matrix_conjTranspose.tendsto M' |>.comp hdM
  let num : ℕ → ℝ := fun l ↦ (inner ℂ (w₀ r) (toEuclideanLin (dM l) (uSeq (φ l) r))).re +
    (inner ℂ (u₀ r) (toEuclideanLin (dM l)ᴴ (wSeq (φ l) r))).re
  let den : ℕ → ℝ := fun l ↦
    (inner ℂ (w₀ r) (wSeq (φ l) r)).re + (inner ℂ (u₀ r) (uSeq (φ l) r)).re
  have hnum_lim : Filter.Tendsto num Filter.atTop
      (nhds (2 * (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := w₀ r)).inner (happly_lim hdM (hu_lim r)))
    have h2 := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := u₀ r)).inner (happly_lim hdMh (hw_lim r)))
    have h2_eq : (inner ℂ (u₀ r) (toEuclideanLin M'ᴴ (w₀ r))).re =
        (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← Complex.conj_re, inner_conj_symm]
    have heq : (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re +
        (inner ℂ (u₀ r) (toEuclideanLin M'ᴴ (w₀ r))).re =
        2 * (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re := by rw [h2_eq]; ring
    exact heq ▸ h1.add h2
  have hden_lim : Filter.Tendsto den Filter.atTop (nhds 2) := by
    have h1 := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := w₀ r)).inner (hw_lim r))
    have h2 := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := u₀ r)).inner (hu_lim r))
    have heq : (inner ℂ (w₀ r) (w₀ r)).re + (inner ℂ (u₀ r) (u₀ r)).re = 2 := by
      rw [orthonormal_iff_ite.mp hw₀ r r, orthonormal_iff_ite.mp hu₀ r r]; norm_num
    exact heq ▸ h1.add h2
  have hquot_lim : Filter.Tendsto (fun l ↦ num l / den l) Filter.atTop
      (nhds (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re) := by
    rw [show (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re =
      2 * (inner ℂ (w₀ r) (toEuclideanLin M' (u₀ r))).re / 2 by ring]
    exact hnum_lim.div hden_lim two_ne_zero
  refine hquot_lim.congr' ?_
  filter_upwards [hden_lim.eventually (lt_mem_nhds one_lt_two)] with l hden_gt
  have hhl : hseq (φ l) ≠ 0 := (hh_pos (φ l)).ne'
  let sl := (toEuclideanLin (M (t₀ + hseq (φ l)))).singularValues r
  let s₀ := (toEuclideanLin (M t₀)).singularValues r
  suffices hrel : ((sl - s₀) / hseq (φ l)) * den l = num l from
    ((eq_div_iff (by linarith)).mpr hrel).symm
  let c : ℂ := ((hseq (φ l))⁻¹ : ℝ)
  have hdM_u : toEuclideanLin (dM l) (uSeq (φ l) r) =
      c • ((sl : ℂ) • wSeq (φ l) r - toEuclideanLin (M t₀) (uSeq (φ l) r)) := by
    rw [show dM l = c • (M (t₀ + hseq (φ l)) - M t₀) from
      RCLike.real_smul_eq_coe_smul (K := ℂ) _ _, map_smul, map_sub, LinearMap.smul_apply,
      LinearMap.sub_apply, hMu]
  have hdMh_w : toEuclideanLin (dM l)ᴴ (wSeq (φ l) r) =
      c • ((sl : ℂ) • uSeq (φ l) r - toEuclideanLin (M t₀)ᴴ (wSeq (φ l) r)) := by
    have hconj : (dM l)ᴴ = c • ((M (t₀ + hseq (φ l)))ᴴ - (M t₀)ᴴ) := by
      rw [show dM l = c • (M (t₀ + hseq (φ l)) - M t₀) from
        RCLike.real_smul_eq_coe_smul (K := ℂ) _ _, conjTranspose_smul, conjTranspose_sub]
      simp [c, RCLike.star_def]
    rw [hconj, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hMhw]
  have h1 : inner ℂ (w₀ r) (toEuclideanLin (M t₀) (uSeq (φ l) r)) =
      (s₀ : ℂ) * inner ℂ (u₀ r) (uSeq (φ l) r) := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hw₀_eq r,
      inner_smul_left, Complex.conj_ofReal]
  have h2 : inner ℂ (u₀ r) (toEuclideanLin (M t₀)ᴴ (wSeq (φ l) r)) =
      (s₀ : ℂ) * inner ℂ (w₀ r) (wSeq (φ l) r) := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hu₀_eq r,
      inner_smul_left, Complex.conj_ofReal]
  dsimp only [num, den]
  rw [hdM_u, hdMh_w, inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, h1, h2]
  simp only [c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re]
  field_simp [hhl]; ring

/-- **Mirsky's singular-value difference majorization**:
$|\boldsymbol{\sigma}(A) - \boldsymbol{\sigma}(B)|_\downarrow \prec_w \boldsymbol{\sigma}(A - B)$
for all square matrices $A, B \in M_n(\mathbb{C})$. -/
theorem isWeaklyMajorizedBy_decSort_abs_singularValuesVec_sub (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (TauCeti.decSort fun i ↦ |singularValuesVec A i - singularValuesVec B i|)
      (singularValuesVec (A - B)) := by
  refine ⟨TauCeti.decSort_antitone _, antitone_singularValuesVec _,
    fun i ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _,
    singularValuesVec_nonneg _, fun k ↦ ?_⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (singularValuesVec (A - B)),
    ← kyFanNorm_eq_prefixSum_singularValuesVec]
  let z : Fin n → ℝ := fun i ↦ |singularValuesVec A i - singularValuesVec B i|
  obtain ⟨S, hScard, hLHS⟩ := exists_finset_sum_eq_prefixSum_decSort z (min_le_right k n)
  let sgn : Fin n → ℝ := fun i ↦ if singularValuesVec B i ≤ singularValuesVec A i then 1 else -1
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ B + (t : ℂ) • (A - B)
  let f : ℝ → ℝ := fun t ↦ ∑ i ∈ S, sgn i * (toEuclideanLin (M t)).singularValues i
  have hf_cont : Continuous f := continuous_sum S _ fun i _ ↦ continuous_const.mul
    ((continuous_singularValues_rect (i : ℕ)).comp
      (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)))
  have h10 : f 1 - f 0 = ∑ i ∈ S, z i := by
    dsimp only [f]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show M 1 = A by simp [M], show M 0 = B by simp [M], ← mul_sub,
      ← singularValuesVec_apply, ← singularValuesVec_apply]
    dsimp only [sgn, z]; split_ifs with hle
    · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [neg_one_mul, ← abs_neg, neg_sub, abs_of_pos (sub_pos.mpr (not_le.mp hle))]
  rw [hLHS, ← h10]
  refine sub_le_of_forall_exists_step hf_cont.continuousOn fun t₀ ht₀ B_val hBC ↦ ?_
  by_contra! hno
  let hseq : ℕ → ℝ := fun l ↦ (1 - t₀) / ((l : ℝ) + 2)
  have hh_pos (l : ℕ) : 0 < hseq l := div_pos (by linarith [ht₀.2]) (by positivity)
  have hh_le (l : ℕ) : t₀ + hseq l ≤ 1 := by
    linarith [div_le_self (by linarith [ht₀.2] : 0 ≤ 1 - t₀) (by linarith : (1 : ℝ) ≤ l + 2)]
  have hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hderiv : HasDerivAt M (A - B) t₀ := by
    refine ⟨(Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) ℂ)
        (fun p : ℝ × ℝ ↦ p.1 - p.2) (nhds t₀ ×ˢ pure t₀)).congr_left fun p ↦ ?_⟩
    simp only [M, Pi.zero_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ext i j
    simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_sub, smul_eq_mul]
    ring
  obtain ⟨u₀, w₀, φ, _, hu₀, hw₀, -, -, hq⟩ :=
    tendsto_subseq_singularValues_deriv (m := n) (by simp) hderiv hh_pos hh_lim
  have hsum_lim : Filter.Tendsto (fun l ↦ (f (t₀ + hseq (φ l)) - f t₀) / hseq (φ l)) Filter.atTop
      (nhds (∑ i ∈ S, sgn i * (inner ℂ (w₀ i) (toEuclideanLin (A - B) (u₀ i))).re)) := by
    convert tendsto_sum S fun i _ ↦ (hq i).const_mul (sgn i) using 1
    ext l; dsimp [f]; rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlow : B_val ≤ ∑ i ∈ S, sgn i * (inner ℂ (w₀ i) (toEuclideanLin (A - B) (u₀ i))).re :=
    ge_of_tendsto hsum_lim (Filter.Eventually.of_forall fun l ↦
      ((lt_div_iff₀ (hh_pos (φ l))).mpr (hno _ (hh_pos (φ l)) (hh_le (φ l)))).le)
  let uS : S → EuclideanSpace ℂ (Fin n) := fun i ↦ u₀ i.1
  let wS : S → EuclideanSpace ℂ (Fin n) := fun i ↦ (sgn i.1 : ℂ) • w₀ i.1
  have hwS : Orthonormal ℂ wS := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; simp only [wS, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hw₀ i.1 i.1, ↓reduceIte, mul_one]; dsimp [sgn]; split_ifs <;> simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp only [wS, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hw₀ i.1 j.1,
        hij, hne, ↓reduceIte, mul_zero]
  have hky := (toEuclideanLin (A - B)).sum_re_inner_apply_le_kyFanSum wS uS hwS
    (hu₀.comp Subtype.val Subtype.val_injective)
  rw [Fintype.card_coe, hScard, ← kyFanNorm_def] at hky
  have hsum_eq : ∑ i : S, RCLike.re (inner ℂ (wS i) (toEuclideanLin (A - B) (uS i))) =
      ∑ i ∈ S, sgn i * (inner ℂ (w₀ i) (toEuclideanLin (A - B) (u₀ i))).re := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach S]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (inner ℂ ((sgn i.1 : ℂ) • w₀ i.1) (toEuclideanLin (A - B) (u₀ i.1))).re = _
    rw [inner_smul_left, Complex.conj_ofReal]; simp [Complex.mul_re]
  rw [hsum_eq] at hky; linarith

/-- Ordered $i$-th real eigenvalue $\lambda_i^\downarrow(A)$ of a Hermitian matrix
$A \in M_N(\mathbb{C})$. -/
def eigVal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (i : Fin N) : ℝ :=
  hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩

theorem eigVal_def {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (i : Fin N) :
    eigVal hA i = hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ := by rfl

@[simp] theorem eigVal_apply {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (i : Fin N) :
    eigVal hA i = hA.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ := by rfl

/-- Ordered eigenvalues of a Hermitian matrix are antitone. -/
theorem antitone_eigVal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Antitone (eigVal hA) := fun x y hxy ↦
  hA.eigenvalues₀_antitone
    (a := ⟨x, by rw [Fintype.card_fin]; exact x.isLt⟩)
    (b := ⟨y, by rw [Fintype.card_fin]; exact y.isLt⟩) (Fin.mk_le_mk.mpr hxy)

/-- Every Hermitian matrix $A \in M_N(\mathbb{C})$ has an orthonormal eigenbasis corresponding
to `eigVal hA`. -/
theorem exists_orthonormalBasis_eigVal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) : ∃ b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)),
      ∀ r : Fin N, toEuclideanLin A (b r) = (eigVal hA r : ℂ) • b r := by
  let eqC : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let v : Fin N → EuclideanSpace ℂ (Fin N) :=
    fun r ↦ hA.eigenvectorBasis (eqC ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩)
  have hv : Orthonormal ℂ v := hA.eigenvectorBasis.orthonormal.comp _ fun i j h ↦
    Fin.ext (congrArg (fun x : Fin (Fintype.card (Fin N)) ↦ (x : ℕ)) (eqC.injective h))
  let b := OrthonormalBasis.mk hv (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hv.linearIndependent).trans (by simp)) |>.ge)
  refine ⟨b, fun r ↦ ?_⟩
  have hmul := hA.mulVec_eigenvectorBasis (eqC ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩)
  ext s; have hs := congr_fun hmul s
  simp only [Matrix.IsHermitian.eigenvalues, eqC, Equiv.symm_apply_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] at hs
  rw [show b r = v r by simp [b]]; dsimp only [toLpLin_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact hs

private lemma eigVal_of_orthonormalBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    {μ : Fin N → ℝ} (hμ : Antitone μ)
    (heig : ∀ r : Fin N, toEuclideanLin A (b r) = (μ r : ℂ) • b r) (i : Fin N) :
    eigVal hA i = μ i := by
  have hsymm := isSymmetric_toEuclideanLin_iff.mpr hA
  rw [eigVal_apply]
  exact (LinearMap.IsSymmetric.eigenvalues_cast hsymm finrank_euclideanSpace_fin
    finrank_euclideanSpace (Fintype.card_fin N).symm i).symm.trans
    (congr_fun (hsymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hμ heig) i)

/-- Real scalar shift of `eigVal`: `eigVal (A + c • 1) i = eigVal A i + c`. -/
theorem eigVal_add_real_smul_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (c : ℝ) (hAc : (A + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian) (i : Fin N) :
    eigVal hAc i = eigVal hA i + c := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eigVal hA
  refine eigVal_of_orthonormalBasis (μ := fun r ↦ eigVal hA r + c) hAc b
    (fun x y hxy ↦ by linarith [antitone_eigVal hA hxy]) (fun r ↦ ?_) i
  rw [map_add, map_smul, toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hb r, Complex.ofReal_add, add_smul]

/-- Negation reverses the ordered eigenvalues of a Hermitian matrix. -/
theorem eigVal_neg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (i : Fin N) :
    eigVal hA.neg i = -eigVal hA ⟨N - 1 - i, by omega⟩ := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eigVal hA
  let revE : Fin N ≃ Fin N := ⟨fun r ↦ ⟨N - 1 - r, by omega⟩, fun r ↦ ⟨N - 1 - r, by omega⟩,
    fun r ↦ Fin.ext (by dsimp; omega), fun r ↦ Fin.ext (by dsimp; omega)⟩
  refine eigVal_of_orthonormalBasis (μ := fun r ↦ -eigVal hA ⟨N - 1 - r, by omega⟩) hA.neg
    (b.reindex revE) (fun x y hxy ↦ neg_le_neg (antitone_eigVal hA (Fin.mk_le_mk.mpr
      (by have := x.isLt; have := y.isLt; have := Fin.le_def.mp hxy; omega)))) (fun r ↦ ?_) i
  rw [show b.reindex revE r = b ⟨N - 1 - r, by omega⟩ by simp [revE], map_neg, LinearMap.neg_apply,
    hb ⟨N - 1 - r, by omega⟩, Complex.ofReal_neg, neg_smul]

/-- Singular values of a Hermitian matrix equal the decreasing sort of `|eigVal hA|`. -/
theorem singularValuesVec_eq_decSort_abs_eigVal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    singularValuesVec A = TauCeti.decSort (fun i : Fin N ↦ |eigVal hA i|) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_eigVal hA
  let g : Fin N → ℝ := fun i ↦ |eigVal hA i|
  let b' := b.reindex (Tuple.sortDesc g).symm
  have hμ : Antitone (fun k : Fin N ↦ (TauCeti.decSort g k) ^ 2) := fun x y hxy ↦
    pow_le_pow_left₀ (by rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _)
      (TauCeti.decSort_antitone g hxy) 2
  have hgram (k : Fin N) : (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) (b' k) =
      (((TauCeti.decSort g k) ^ 2 : ℝ) : ℂ) • b' k := by
    rw [show b' k = b (Tuple.sortDesc g k) by simp [b'], LinearMap.comp_apply,
      ← toEuclideanLin_conjTranspose_eq_adjoint, hA.eq, hb, map_smul, hb, smul_smul,
      TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    congr 1; dsimp [g]; rw [sq_abs]; push_cast; ring
  ext k; rw [singularValuesVec_apply]
  have hsq := (toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b' hμ hgram k
  have hnn1 : 0 ≤ (toEuclideanLin A).singularValues k := (toEuclideanLin A).singularValues_nonneg k
  have hnn2 : 0 ≤ TauCeti.decSort g k := by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _
  nlinarith [sq_abs ((toEuclideanLin A).singularValues k - TauCeti.decSort g k)]

/-- When all eigenvalues of a Hermitian matrix are nonnegative, its singular values coincide
with `eigVal hA`. -/
theorem singularValuesVec_of_eigenvalues₀_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hnn : ∀ i, 0 ≤ hA.eigenvalues₀ i) (i : Fin N) :
    singularValuesVec A i = eigVal hA i := by
  rw [singularValuesVec_eq_decSort_abs_eigVal hA,
    show (fun j : Fin N ↦ |eigVal hA j|) = eigVal hA from funext fun j ↦
      by rw [eigVal_apply]; exact abs_of_nonneg (hnn _),
    TauCeti.decSort_eq_self_of_antitone (antitone_eigVal hA)]

/-- **Wielandt–Lidskii eigenvalue difference sum bound**: for Hermitian $A, B \in M_N(\mathbb{C})$
and $J \subseteq \mathrm{Fin}\;N$, $\sum_{j \in J} (\lambda_j(A) - \lambda_j(B)) \le
\sum_{r < |J|} \lambda_r(A - B)$. -/
theorem sum_eigVal_sub_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (J : Finset (Fin N)) :
    ∑ j ∈ J, (eigVal hA j - eigVal hB j) ≤
      ∑ r : Fin J.card, eigVal (hA.sub hB)
        ⟨r, lt_of_lt_of_le r.isLt (by simpa using J.card_le_univ)⟩ := by
  have hD : (A - B).IsHermitian := hA.sub hB
  let c₁ : ℝ := ∑ k : Fin N, (|eigVal hA k - eigVal hB k| + |eigVal hD k|)
  let c₂ : ℝ := ∑ k : Fin N, |eigVal hB k|
  have hc₁_le (k : Fin N) : |eigVal hA k - eigVal hB k| + |eigVal hD k| ≤ c₁ :=
    Finset.single_le_sum (f := fun k : Fin N ↦ |eigVal hA k - eigVal hB k| + |eigVal hD k|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
  have hc₁_diff (k : Fin N) : 0 ≤ eigVal hA k - eigVal hB k + c₁ := by
    linarith [hc₁_le k, neg_abs_le (eigVal hA k - eigVal hB k), abs_nonneg (eigVal hD k)]
  have hc₁_D (k : Fin N) : 0 ≤ eigVal hD k + c₁ := by
    linarith [hc₁_le k, neg_abs_le (eigVal hD k), abs_nonneg (eigVal hA k - eigVal hB k)]
  have hc₂_B (k : Fin N) : 0 ≤ eigVal hB k + c₂ := by
    have hle : |eigVal hB k| ≤ c₂ := Finset.single_le_sum (f := fun k : Fin N ↦ |eigVal hB k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    linarith [neg_abs_le (eigVal hB k)]
  have h1_herm (r : ℝ) : ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  let A' := A + ((c₁ + c₂ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let B' := B + (c₂ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let D' := (A - B) + (c₁ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hA' : A'.IsHermitian := hA.add (h1_herm (c₁ + c₂))
  have hB' : B'.IsHermitian := hB.add (h1_herm c₂)
  have hD' : D'.IsHermitian := hD.add (h1_herm c₁)
  have hnn_shift {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) (c : ℝ)
      (hXc : (X + (c : ℂ) • 1).IsHermitian) (hc : ∀ j : Fin N, 0 ≤ eigVal hX j + c)
      (k : Fin (Fintype.card (Fin N))) : 0 ≤ hXc.eigenvalues₀ k := by
    let j₀ : Fin N := ⟨k, lt_of_lt_of_eq k.isLt (Fintype.card_fin N)⟩
    have hk_eq : (⟨j₀, by rw [Fintype.card_fin]; exact j₀.isLt⟩ : Fin (Fintype.card (Fin N))) = k :=
      Fin.ext rfl
    rw [← hk_eq, ← eigVal_apply]
    exact (eigVal_add_real_smul_one hX c hXc j₀).ge.trans' (hc j₀)
  have hσA' (j : Fin N) : singularValuesVec A' j = eigVal hA j + (c₁ + c₂) := by
    rw [singularValuesVec_of_eigenvalues₀_nonneg hA'
      (hnn_shift hA _ hA' fun k ↦ by linarith [hc₁_diff k, hc₂_B k]) j,
      eigVal_add_real_smul_one hA _ hA' j]
  have hσB' (j : Fin N) : singularValuesVec B' j = eigVal hB j + c₂ := by
    rw [singularValuesVec_of_eigenvalues₀_nonneg hB' (hnn_shift hB _ hB' hc₂_B) j,
      eigVal_add_real_smul_one hB _ hB' j]
  have hσD' (j : Fin N) : singularValuesVec D' j = eigVal hD j + c₁ := by
    rw [singularValuesVec_of_eigenvalues₀_nonneg hD' (hnn_shift hD _ hD' hc₁_D) j,
      eigVal_add_real_smul_one hD _ hD' j]
  let z : Fin N → ℝ := fun j ↦ |singularValuesVec A' j - singularValuesVec B' j|
  have hz (j : Fin N) : z j = eigVal hA j - eigVal hB j + c₁ := by
    dsimp [z]; rw [hσA' j, hσB' j, show eigVal hA j + (c₁ + c₂) - (eigVal hB j + c₂) =
      eigVal hA j - eigVal hB j + c₁ by ring, abs_of_nonneg (hc₁_diff j)]
  have hstep1 := TauCeti.sum_le_prefixSum_decSort z J
  have hstep2 := (isWeaklyMajorizedBy_decSort_abs_singularValuesVec_sub A' B').prefixSum_le J.card
  rw [show A' - B' = D' by dsimp [A', B', D']; rw [add_smul]; abel] at hstep2
  have hcard : J.card ≤ N := by simpa using J.card_le_univ
  have hrhs : TauCeti.prefixSum J.card (singularValuesVec D') =
      (∑ r : Fin J.card, eigVal hD ⟨r, lt_of_lt_of_le r.isLt hcard⟩) + J.card * c₁ := by
    rw [TauCeti.prefixSum_def, filter_lt_eq_map_castLE hcard, Finset.sum_map]
    simp_rw [hσD', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; rfl
  have hlhs : ∑ j ∈ J, z j = (∑ j ∈ J, (eigVal hA j - eigVal hB j)) + J.card * c₁ := by
    simp_rw [hz, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

end WielandtMirsky

/-! ### 2. Proposition 4.14 and Hermitian lower bounds -/

section Prop414
variable {n : ℕ}

/-- **Proposition 4.14(1), upper bound (`+`)** (`properties.tex`, line 405):
$\boldsymbol{\delta}(A + B) \prec_w \boldsymbol{\delta}(A) + \boldsymbol{\delta}(B)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_add (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (A + B))
      (discrepancyValues A + discrepancyValues B) :=
  ⟨antitone_discrepancyValues _, (antitone_discrepancyValues A).add (antitone_discrepancyValues B),
    discrepancyValues_nonneg _,
    fun i ↦ add_nonneg (discrepancyValues_nonneg A i) (discrepancyValues_nonneg B i), fun k ↦ by
      rw [TauCeti.prefixSum_add, prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq,
        prefixSum_discrepancyValues_eq]; exact discrepancyNorm_add_le A B k⟩

/-- **Proposition 4.14(1), upper bound (`-`)** (`properties.tex`, line 405):
$\boldsymbol{\delta}(A - B) \prec_w \boldsymbol{\delta}(A) + \boldsymbol{\delta}(B)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_sub (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (A - B))
      (discrepancyValues A + discrepancyValues B) := by
  simpa [sub_eq_add_neg, discrepancyValues_neg] using
    isWeaklyMajorizedBy_discrepancyValues_add A (-B)

/-- Norm-level reverse triangle inequality (`-`) for `discrepancyNorm`. -/
theorem abs_discrepancyNorm_sub_le_sub (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    |discrepancyNorm A k - discrepancyNorm B k| ≤ discrepancyNorm (A - B) k := by
  rw [abs_sub_le_iff]; constructor
  · have h := discrepancyNorm_add_le (A - B) B k; rw [sub_add_cancel] at h; linarith
  · have h := discrepancyNorm_add_le (B - A) A k
    rw [sub_add_cancel, ← neg_sub A B, discrepancyNorm_neg] at h; linarith

/-- Norm-level reverse triangle inequality (`+`) for `discrepancyNorm`. -/
theorem abs_discrepancyNorm_sub_le_add (A B : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    |discrepancyNorm A k - discrepancyNorm B k| ≤ discrepancyNorm (A + B) k := by
  simpa [sub_neg_eq_add] using abs_discrepancyNorm_sub_le_sub A (-B) k

/-- **Repaired Proposition 4.14(1), lower bound for Hermitian matrices**:
for Hermitian $A, B \in M_n(\mathbb{C})$,
$|\boldsymbol{\delta}(A) - \boldsymbol{\delta}(B)|_\downarrow \prec_w
\boldsymbol{\delta}(A - B)$. -/
theorem isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub_of_isHermitian
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy
      (TauCeti.decSort fun i ↦ |discrepancyValues A i - discrepancyValues B i|)
      (discrepancyValues (A - B)) := by
  refine ⟨TauCeti.decSort_antitone _, antitone_discrepancyValues _,
    fun i ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _,
    discrepancyValues_nonneg _, fun k ↦ ?_⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (discrepancyValues (A - B))]
  let a : Fin (n / 2) → ℝ := fun r ↦ spectralSpread hA r / 2
  let b : Fin (n / 2) → ℝ := fun r ↦ spectralSpread hB r / 2
  let c : Fin (n / 2) → ℝ := fun r ↦ spectralSpread (hA.sub hB) r / 2
  let g : Fin (n / 2) → ℝ := fun r ↦ |a r - b r|
  let z : Fin n → ℝ := fun i ↦ |discrepancyValues A i - discrepancyValues B i|
  have hhalf_le (I : Finset (Fin (n / 2))) : ∑ r ∈ I, g r ≤
      ∑ r : Fin I.card, c ⟨r, lt_of_lt_of_le r.isLt (by simpa using I.card_le_univ)⟩ := by
    let Ipos := I.filter fun r ↦ b r ≤ a r
    let Ineg := I.filter fun r ↦ ¬ b r ≤ a r
    let eL : Fin (n / 2) ↪ Fin n :=
      ⟨fun r ↦ ⟨r, by omega⟩, fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let eR : Fin (n / 2) ↪ Fin n := ⟨fun r ↦ ⟨n - 1 - r, by omega⟩,
      fun x y h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
    have hdisj (P Q : Finset (Fin (n / 2))) : Disjoint (P.map eL) (Q.map eR) := by
      rw [Finset.disjoint_left]; intro _ hx hy; rw [Finset.mem_map] at hx hy
      rcases hx with ⟨x, -, rfl⟩; rcases hy with ⟨y, -, hxy⟩
      have hv := congrArg Fin.val hxy
      change n - 1 - (y : ℕ) = (x : ℕ) at hv
      have := x.isLt; have := y.isLt; omega
    let J₁ := Ipos.map eL ∪ Ineg.map eR
    let J₂ := Ineg.map eL ∪ Ipos.map eR
    have hJ₁ : J₁.card = I.card := by
      rw [Finset.card_union_of_disjoint (hdisj _ _), Finset.card_map, Finset.card_map,
        Finset.card_filter_add_card_filter_not]
    have hJ₂ : J₂.card = I.card := by
      rw [Finset.card_union_of_disjoint (hdisj _ _), Finset.card_map, Finset.card_map, add_comm,
        Finset.card_filter_add_card_filter_not]
    have hw₁ := sum_eigVal_sub_le hA hB J₁
    have hw₂ := sum_eigVal_sub_le hB hA J₂
    have hlhs : 2 * ∑ r ∈ I, g r =
        (∑ j ∈ J₁, (eigVal hA j - eigVal hB j)) + (∑ j ∈ J₂, (eigVal hB j - eigVal hA j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun r ↦ b r ≤ a r) g, mul_add,
        Finset.sum_union (hdisj _ _), Finset.sum_union (hdisj _ _), Finset.sum_map,
        Finset.sum_map, Finset.sum_map, Finset.sum_map]
      have hp : 2 * ∑ r ∈ Ipos, g r = (∑ r ∈ Ipos, (eigVal hA (eL r) - eigVal hB (eL r))) +
          (∑ r ∈ Ipos, (eigVal hB (eR r) - eigVal hA (eR r))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        dsimp only [g]; rw [abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hr).2)]
        have heL : (eL r : ℕ) = r := rfl
        have heR : (eR r : ℕ) = n - 1 - r := rfl
        simp only [eigVal, heL, heR, a, b, spectralSpread_apply]; ring
      have hn : 2 * ∑ r ∈ Ineg, g r = (∑ r ∈ Ineg, (eigVal hA (eR r) - eigVal hB (eR r))) +
          (∑ r ∈ Ineg, (eigVal hB (eL r) - eigVal hA (eL r))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        dsimp only [g]
        rw [← abs_neg, neg_sub, abs_of_pos (sub_pos.mpr (not_le.mp (Finset.mem_filter.mp hr).2))]
        have heL : (eL r : ℕ) = r := rfl
        have heR : (eR r : ℕ) = n - 1 - r := rfl
        simp only [eigVal, heL, heR, a, b, spectralSpread_apply]; ring
      linarith
    have hIm : I.card ≤ n / 2 := by simpa using I.card_le_univ
    have h1 : (∑ r : Fin J₁.card, eigVal (hA.sub hB)
          ⟨r, lt_of_lt_of_le r.isLt (by simpa using J₁.card_le_univ)⟩) =
        ∑ r : Fin I.card, eigVal (hA.sub hB) ⟨r, by omega⟩ := by
      rw [← Equiv.sum_comp (finCongr hJ₁)]; rfl
    have h2 : (∑ r : Fin J₂.card, eigVal (hB.sub hA)
          ⟨r, lt_of_lt_of_le r.isLt (by simpa using J₂.card_le_univ)⟩) =
        ∑ r : Fin I.card, eigVal (hB.sub hA) ⟨r, by omega⟩ := by
      rw [← Equiv.sum_comp (finCongr hJ₂)]; rfl
    have hrhs : (∑ r : Fin I.card, eigVal (hA.sub hB) ⟨r, by omega⟩) +
        (∑ r : Fin I.card, eigVal (hB.sub hA) ⟨r, by omega⟩) =
        2 * ∑ r : Fin I.card, c ⟨r, lt_of_lt_of_le r.isLt hIm⟩ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hBA : eigVal (hB.sub hA) ⟨r, by omega⟩ = eigVal (hA.sub hB).neg ⟨r, by omega⟩ := by
        have hneg : B - A = -(A - B) := (neg_sub A B).symm; congr 1
      rw [hBA, eigVal_neg (hA.sub hB) ⟨r, by omega⟩]; dsimp only [c, eigVal]
      rw [spectralSpread_apply]; ring
    rw [h1] at hw₁; rw [h2] at hw₂; linarith
  obtain ⟨S, hScard, hLHS⟩ := exists_finset_sum_eq_prefixSum_decSort z (min_le_right k n)
  let emb0 : Fin (n / 2) ↪ Fin n := ⟨fun r ↦ ⟨2 * r, by omega⟩,
    fun x y h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
  let emb1 : Fin (n / 2) ↪ Fin n := ⟨fun r ↦ ⟨2 * r + 1, by omega⟩,
    fun x y h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
  have hd01 (P Q : Finset (Fin (n / 2))) : Disjoint (P.map emb0) (Q.map emb1) := by
    rw [Finset.disjoint_left]; intro _ hx hy; rw [Finset.mem_map] at hx hy
    rcases hx with ⟨x, -, rfl⟩; rcases hy with ⟨y, -, hxy⟩
    have hv : 2 * (y : ℕ) + 1 = 2 * (x : ℕ) := congrArg Fin.val hxy; omega
  let I₀ := Finset.univ.filter fun r ↦ emb0 r ∈ S
  let I₁ := Finset.univ.filter fun r ↦ emb1 r ∈ S
  have hsubS : I₀.map emb0 ∪ I₁.map emb1 ⊆ S := by
    rw [Finset.union_subset_iff]; constructor <;>
      (intro _ hx; rw [Finset.mem_map] at hx; rcases hx with ⟨r, hr, rfl⟩
       exact (Finset.mem_filter.mp hr).2)
  have hz_sum : ∑ i ∈ S, z i = (∑ r ∈ I₀, g r) + (∑ r ∈ I₁, g r) := by
    rw [← Finset.sum_subset hsubS, Finset.sum_union (hd01 _ _), Finset.sum_map, Finset.sum_map]
    · congr 1
      · exact Finset.sum_congr rfl fun r _ ↦ by
          change |discrepancyValues A ⟨2 * r, _⟩ - discrepancyValues B ⟨2 * r, _⟩| = g r
          rw [(discrepancyValues_of_isHermitian_pair hA r).1,
            (discrepancyValues_of_isHermitian_pair hB r).1]
      · exact Finset.sum_congr rfl fun r _ ↦ by
          change |discrepancyValues A ⟨2 * r + 1, _⟩ - discrepancyValues B ⟨2 * r + 1, _⟩| = g r
          rw [(discrepancyValues_of_isHermitian_pair hA r).2,
            (discrepancyValues_of_isHermitian_pair hB r).2]
    · intro i hiS hni
      by_cases hlt : (i : ℕ) / 2 < n / 2
      · let r₀ : Fin (n / 2) := ⟨(i : ℕ) / 2, hlt⟩
        by_cases hpar : (i : ℕ) % 2 = 0
        · have hi_eq : emb0 r₀ = i := Fin.ext (by change 2 * ((i : ℕ) / 2) = i; omega)
          exact False.elim (hni (Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq ▸ hiS⟩, hi_eq⟩)))
        · have hi_eq : emb1 r₀ = i := Fin.ext (by change 2 * ((i : ℕ) / 2) + 1 = i; omega)
          exact False.elim (hni (Finset.mem_union_right _ (Finset.mem_map.mpr
            ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq ▸ hiS⟩, hi_eq⟩)))
      · have hodd : n % 2 = 1 := by omega
        rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; dsimp [z]
        rw [discrepancyValues_of_isHermitian_odd_last hA hodd,
          discrepancyValues_of_isHermitian_odd_last hB hodd, sub_zero, abs_zero]
  have hc0 : I₀.card ≤ n / 2 := by simpa using I₀.card_le_univ
  have hc1 : I₁.card ≤ n / 2 := by simpa using I₁.card_le_univ
  let T := (Finset.univ.map (Fin.castLEEmb hc0)).map emb0 ∪
    (Finset.univ.map (Fin.castLEEmb hc1)).map emb1
  have hTcard : T.card ≤ min k n := by
    have hcard_le : I₀.card + I₁.card ≤ min k n := by
      calc I₀.card + I₁.card = (I₀.map emb0 ∪ I₁.map emb1).card := by
            rw [Finset.card_union_of_disjoint (hd01 _ _), Finset.card_map, Finset.card_map]
        _ ≤ S.card := Finset.card_le_card hsubS
        _ = min k n := hScard
    simpa [T, Finset.card_union_of_disjoint (hd01 _ _)] using hcard_le
  have hTsum : (∑ r : Fin I₀.card, c ⟨r, lt_of_lt_of_le r.isLt hc0⟩) +
      (∑ r : Fin I₁.card, c ⟨r, lt_of_lt_of_le r.isLt hc1⟩) =
      ∑ i ∈ T, discrepancyValues (A - B) i := by
    rw [Finset.sum_union (hd01 _ _), Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦
        ((discrepancyValues_of_isHermitian_pair (hA.sub hB) _).1).symm
    · exact Finset.sum_congr rfl fun r _ ↦
        ((discrepancyValues_of_isHermitian_pair (hA.sub hB) _).2).symm
  have hmajT := TauCeti.sum_le_prefixSum_decSort (discrepancyValues (A - B)) T
  rw [TauCeti.decSort_eq_self_of_antitone (antitone_discrepancyValues (A - B)),
    prefixSum_discrepancyValues_eq] at hmajT
  rw [hLHS, hz_sum, prefixSum_discrepancyValues_eq]
  exact (add_le_add (hhalf_le I₀) (hhalf_le I₁)).trans
    (hTsum.le.trans (hmajT.trans (monotone_discrepancyNorm (A - B) hTcard)))

/-- **Repaired Proposition 4.14(1), lower bound (`+`) for Hermitian matrices**:
for Hermitian $A, B \in M_n(\mathbb{C})$,
$|\boldsymbol{\delta}(A) - \boldsymbol{\delta}(B)|_\downarrow \prec_w
\boldsymbol{\delta}(A + B)$. -/
theorem isWeaklyMajorizedBy_decSort_abs_discrepancyValues_add_of_isHermitian
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TauCeti.IsWeaklyMajorizedBy
      (TauCeti.decSort fun i ↦ |discrepancyValues A i - discrepancyValues B i|)
      (discrepancyValues (A + B)) := by
  simpa [sub_neg_eq_add, discrepancyValues_neg] using
    isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub_of_isHermitian hA hB.neg

/-- **Source note disproof (Proposition 4.14(1), sorted lower bound)**:
on $3 \times 3$ normal diagonal matrices $A = \mathrm{diag}(-1/2, \omega, \bar\omega)$ and
$B = \mathrm{diag}(1, \omega, \bar\omega)$ with $\omega = (-1 + i\sqrt{3})/2$,
$|\boldsymbol{\delta}(A) - \boldsymbol{\delta}(B)|_\downarrow$ is not weakly majorized by
$\boldsymbol{\delta}(A - B)$. -/
theorem not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      ¬ TauCeti.IsWeaklyMajorizedBy
          (TauCeti.decSort fun i ↦ |discrepancyValues A i - discrepancyValues B i|)
          (discrepancyValues (A - B)) := by
  let ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hsq3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hω_norm : ‖ω‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    simp only [ω, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
      mul_zero, sub_zero, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.neg_im,
      Complex.one_im, Complex.mul_im, one_mul]; nlinarith [hsq3]
  have hω_conj : starRingEnd ℂ ω * ω = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω_norm]; simp
  have hω_sum : 1 + ω + star ω = 0 := by
    apply Complex.ext <;> simp [ω, RCLike.star_def] <;> ring
  let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![-1 / 2, ω, star ω]
  let B : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, ω, star ω]
  refine ⟨A, B, fun hmaj ↦ ?_⟩
  have hBU : B ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i
    · simp
    · simpa [RCLike.star_def] using hω_conj
    · simpa [RCLike.star_def, mul_comm] using hω_conj
  have hB_kf (k : ℕ) (hk : k ≤ 3) : kyFanNorm B k = k := by
    rw [show B = (⟨B, hBU⟩ : unitaryGroup (Fin 3) ℂ) * 1 by simp, kyFanNorm_unitary_mul,
      kyFanNorm_eq_prefixSum_singularValuesVec, singularValuesVec_one, Pi.one_def,
      TauCeti.prefixSum_eq_sum_range k (fun _ : ℕ ↦ (1 : ℝ)), min_eq_left hk]; simp
  have hBh_mem : Bᴴ ∈ tracelessKyFanDualBall 3 3 := by
    refine (mem_tracelessKyFanDualBall_iff).mpr ⟨partialIsometryOrderSet_subset_kyFanDualBall 3 3
      ((mem_partialIsometryOrderSet_iff).mpr ⟨B, 1,
        (isMatrixIsometry_iff B).mpr (by simpa [star_eq_conjTranspose] using hBU.1),
        (isMatrixIsometry_iff 1).mpr (by simp), by simp⟩), ?_⟩
    rw [trace_conjTranspose, show B.trace = 1 + ω + star ω by
      simp [B, trace_diagonal, Fin.sum_univ_three], hω_sum, star_zero]
  have hB_disc3 : discrepancyNorm B 3 = 3 := by
    refine le_antisymm ((discrepancyNorm_le_kyFanNorm B 3).trans_eq (hB_kf 3 le_rfl)) ?_
    have htr : (B * Bᴴ).trace.re = 3 := by
      rw [show B * Bᴴ = 1 by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hBU]
      norm_num [Matrix.trace]
    rw [← htr]; exact (isGreatest_re_trace_tracelessKyFanDualBall B 3).2 ⟨Bᴴ, hBh_mem, rfl⟩
  have hB2_ge : 1 ≤ discrepancyValues B 2 := by
    have hB2_le : discrepancyNorm B 2 ≤ 2 := by
      simpa using (discrepancyNorm_le_kyFanNorm B 2).trans_eq (hB_kf 2 (by decide))
    rw [discrepancyValues_apply]; change 1 ≤ discrepancyNorm B 3 - discrepancyNorm B 2; linarith
  let H : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, 1, -1]
  have hH_herm : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hAshift : A - (-1 / 2 : ℂ) • 1 = (Complex.I * (Real.sqrt 3 : ℂ) / 2) • H := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [A, H, ω, RCLike.star_def]
    ring
  have hA2_zero : discrepancyValues A 2 = 0 := by
    rw [← discrepancyValues_sub_smul_one A (-1 / 2 : ℂ), hAshift, discrepancyValues_smul,
      Pi.smul_apply, show (2 : Fin 3) = ⟨3 - 1, by decide⟩ from rfl,
      discrepancyValues_of_isHermitian_odd_last hH_herm rfl, smul_zero]
  have hAB0_le : discrepancyValues (A - B) 0 ≤ 3 / 4 := by
    rw [discrepancyValues_apply]
    change discrepancyNorm (A - B) 1 - discrepancyNorm (A - B) 0 ≤ 3 / 4
    rw [discrepancyNorm_zero_right, sub_zero]
    refine (discrepancyNorm_le_kyFanNorm_sub_smul (A - B) (-3 / 4 : ℂ) 1).trans ?_
    rw [show (A - B) - (-3 / 4 : ℂ) • 1 = diagonal ![-3 / 4, 3 / 4, 3 / 4] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> ring]
    obtain ⟨s, hscard, hsval⟩ := (isGreatest_kyFanNorm_diagonal (n := 3) (k := 1) (by decide)
      (d := ![-3 / 4, 3 / 4, 3 / 4])).1
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hscard
    rw [← hsval]; dsimp only; rw [Finset.sum_singleton]; fin_cases i₀ <;> norm_num
  have hp1 := hmaj.prefixSum_le 1
  simp only [TauCeti.prefixSum_succ (by decide : 0 < 3), TauCeti.prefixSum_zero, zero_add] at hp1
  have hdec0 := TauCeti.le_decSort_zero
    (fun i : Fin 3 ↦ |discrepancyValues A i - discrepancyValues B i|) (by decide) 2
  rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl] at hp1 hdec0
  have h1_le : (1 : ℝ) ≤ |discrepancyValues A 2 - discrepancyValues B 2| := by
    rw [hA2_zero, zero_sub, abs_neg, abs_of_nonneg (discrepancyValues_nonneg B 2)]; exact hB2_ge
  linarith

/-- **Source note disproof (Proposition 4.14(1), literal unsorted lower bound)**:
there exist $A, B \in M_3(\mathbb{C})$ with $|\boldsymbol{\delta}(A) - \boldsymbol{\delta}(B)|
\not\prec_w \boldsymbol{\delta}(A - B)$. -/
theorem not_isWeaklyMajorizedBy_abs_discrepancyValues_sub :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      ¬ TauCeti.IsWeaklyMajorizedBy
          (fun i ↦ |discrepancyValues A i - discrepancyValues B i|)
          (discrepancyValues (A - B)) := by
  obtain ⟨A, B, hnot⟩ := not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub
  exact ⟨A, B, fun h ↦ hnot (by rwa [TauCeti.decSort_eq_self_of_antitone h.antitone_left])⟩

/-- **Source note disproof (Proposition 4.14(1), sorted `+` lower bound)**:
there exist $A, B \in M_3(\mathbb{C})$ with
$|\boldsymbol{\delta}(A) - \boldsymbol{\delta}(B)|_\downarrow \not\prec_w
\boldsymbol{\delta}(A + B)$. -/
theorem not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_add :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      ¬ TauCeti.IsWeaklyMajorizedBy
          (TauCeti.decSort fun i ↦ |discrepancyValues A i - discrepancyValues B i|)
          (discrepancyValues (A + B)) := by
  obtain ⟨A, B, hnot⟩ := not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_sub
  refine ⟨A, -B, fun h ↦ hnot ?_⟩
  simpa only [← sub_eq_add_neg, discrepancyValues_neg] using h

/-- **Source note disproof (Proposition 4.14(1), literal unsorted `+` lower bound)**:
there exist $A, B \in M_3(\mathbb{C})$ with
$|\boldsymbol{\delta}(A) - \boldsymbol{\delta}(B)| \not\prec_w \boldsymbol{\delta}(A + B)$. -/
theorem not_isWeaklyMajorizedBy_abs_discrepancyValues_add :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      ¬ TauCeti.IsWeaklyMajorizedBy
          (fun i ↦ |discrepancyValues A i - discrepancyValues B i|)
          (discrepancyValues (A + B)) := by
  obtain ⟨A, B, hnot⟩ := not_isWeaklyMajorizedBy_decSort_abs_discrepancyValues_add
  exact ⟨A, B, fun h ↦ hnot (by rwa [TauCeti.decSort_eq_self_of_antitone h.antitone_left])⟩

/-- **Proposition 4.14(2)** (`properties.tex`, line 406):
$\boldsymbol{\delta}(A) \prec_w \boldsymbol{\sigma}(A)$ for every $A \in M_n(\mathbb{C})$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_singularValuesVec (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues A) (singularValuesVec A) :=
  ⟨antitone_discrepancyValues A, antitone_singularValuesVec A, discrepancyValues_nonneg A,
    singularValuesVec_nonneg A, fun k ↦ by
      rw [prefixSum_discrepancyValues_eq, ← kyFanNorm_eq_prefixSum_singularValuesVec]
      exact discrepancyNorm_le_kyFanNorm A k⟩

end Prop414

/-! ### 3. Propositions 4.15 and 4.16: pinching, anti-pinching, and $3$-block sharpness -/

section Pinching
variable {n m : ℕ}

/-- Orthogonal coordinate projection onto the $s$-th block of a partition
$b : \mathrm{Fin}\;n \to \mathrm{Fin}\;m$. -/
def coordProj (b : Fin n → Fin m) (s : Fin m) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i ↦ if b i = s then (1 : ℂ) else 0

theorem coordProj_def (b : Fin n → Fin m) (s : Fin m) :
    coordProj b s = diagonal fun i ↦ if b i = s then (1 : ℂ) else 0 := by rfl

@[simp, grind =] theorem coordProj_apply (b : Fin n → Fin m) (s : Fin m) (i j : Fin n) :
    coordProj b s i j = if i = j then (if b i = s then (1 : ℂ) else 0) else 0 := by
  simp [coordProj, diagonal_apply]

/-- Each coordinate block projector `coordProj b s` is an orthogonal projection. -/
theorem isStarProjection_coordProj (b : Fin n → Fin m) (s : Fin m) :
    IsStarProjection (coordProj b s) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, coordProj_def, diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> simp
  · rw [IsSelfAdjoint, star_eq_conjTranspose, coordProj_def, diagonal_conjTranspose]
    congr 1; ext i; dsimp; split_ifs <;> simp

/-- The coordinate block projectors `coordProj b s` form a complete resolution of the identity. -/
theorem sum_coordProj (b : Fin n → Fin m) : ∑ s : Fin m, coordProj b s = 1 := by
  ext i j; simp only [Matrix.sum_apply, coordProj_apply, Matrix.one_apply]
  split_ifs with hij <;> simp

/-- The **$m$-block pinching** $\mathcal{C}_b(A)$ associated with $b : \mathrm{Fin}\;n \to
\mathrm{Fin}\;m$, expressed via `Matrix.pinching (coordProj b) A`. -/
def pinching (b : Fin n → Fin m) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.pinching (coordProj b) A

theorem pinching_def (b : Fin n → Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    pinching b A = Matrix.pinching (coordProj b) A := by rfl

@[simp, grind =] theorem pinching_apply (b : Fin n → Fin m) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : pinching b A i j = if b i = b j then A i j else 0 := by
  rw [pinching_def, Matrix.pinching_def, Matrix.sum_apply]
  have hterm (s : Fin m) : (coordProj b s * A * coordProj b s) i j =
      if b i = s ∧ b j = s then A i j else 0 := by
    rw [coordProj_def, mul_diagonal, diagonal_mul]
    split_ifs <;> simp_all
  simp_rw [hterm]
  by_cases hbij : b i = b j
  · simp only [hbij, ↓reduceIte, and_self]
    rw [Finset.sum_eq_single (b j)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hbij, ↓reduceIte]
    exact Finset.sum_eq_zero fun s _ ↦
      ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ False.elim (hbij (hi.trans hj.symm))

/-- The Elphick–Wocjan Fourier operator `Matrix.elphickWocjanUnitary P` for a complete family
of orthogonal projections is unitary. -/
theorem elphickWocjanUnitary_mem_unitaryGroup {P : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1) :
    Matrix.elphickWocjanUnitary P ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact Matrix.elphickWocjanUnitary_conjTranspose_mul hP hsum

/-- Two-unitary average weak majorization (`properties.tex`, lines 417--423). -/
theorem isWeaklyMajorizedBy_discrepancyValues_half_add_unitary_conj
    (U : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (discrepancyValues ((1 / 2 : ℂ) • (A + U.1 * A * U.1ᴴ))) (discrepancyValues A) :=
  ⟨antitone_discrepancyValues _, antitone_discrepancyValues A, discrepancyValues_nonneg _,
    discrepancyValues_nonneg A, fun k ↦ by
      rw [prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq, discrepancyNorm_smul,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have htri := discrepancyNorm_add_le A (U.1 * A * U.1ᴴ) k
      rw [discrepancyNorm_unitary_conj] at htri; linarith⟩

/-- Unitary-group averaging representation of an arbitrary orthogonal-projection pinching
`Matrix.pinching P A` ($0 < m$). -/
theorem matrixPinching_eq_avg_unitary_conj {P : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Fin m → unitaryGroup (Fin n) ℂ, (U ⟨0, hm⟩ : Matrix (Fin n) (Fin n) ℂ) = 1 ∧
      Matrix.pinching P A = (1 / (m : ℂ)) • ∑ r : Fin m, (U r).1 * A * (U r).1ᴴ := by
  have hU := elphickWocjanUnitary_mem_unitaryGroup hP hsum
  let U : Fin m → unitaryGroup (Fin n) ℂ :=
    fun r ↦ ⟨Matrix.elphickWocjanUnitary P ^ r.1, Submonoid.pow_mem _ hU r.1⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨U, pow_zero _, ?_⟩
  have hsmul := Matrix.smul_pinching_eq_sum_elphickWocjanUnitary hP hsum A
  calc Matrix.pinching P A
      = (1 / (m : ℂ)) • ((m : ℂ) • Matrix.pinching P A) := by
          rw [smul_smul, one_div_mul_cancel hm0, one_smul]
    _ = (1 / (m : ℂ)) • ∑ r : Fin m, (U r).1 * A * (U r).1ᴴ := by
          rw [hsmul]

/-- Unitary-group averaging representation of an $m$-block pinching ($0 < m$). -/
theorem pinching_eq_avg_unitary_conj {b : Fin n → Fin m} (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Fin m → unitaryGroup (Fin n) ℂ, (U ⟨0, hm⟩ : Matrix (Fin n) (Fin n) ℂ) = 1 ∧
      pinching b A = (1 / (m : ℂ)) • ∑ r : Fin m, (U r).1 * A * (U r).1ᴴ :=
  matrixPinching_eq_avg_unitary_conj (isStarProjection_coordProj b) (sum_coordProj b) hm A

/-- Triangle inequality for `discrepancyNorm` over finite sums. -/
theorem discrepancyNorm_sum_le {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    discrepancyNorm (∑ r ∈ s, F r) k ≤ ∑ r ∈ s, discrepancyNorm (F r) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    linarith [discrepancyNorm_add_le (F a) (∑ r ∈ t, F r) k]

/-- **Proposition 4.15** (`properties.tex`, lines 410--424) for arbitrary complete families of
orthogonal projections `P : Fin m → Matrix (Fin n) (Fin n) ℂ`:
$\boldsymbol{\delta}(\mathcal{C}_P(A)) \prec_w \boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_matrixPinching
    {P : Fin m → Matrix (Fin n) (Fin n) ℂ} (hP : ∀ s, IsStarProjection (P s))
    (hsum : ∑ s, P s = 1) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (Matrix.pinching P A))
      (discrepancyValues A) := by
  refine ⟨antitone_discrepancyValues _, antitone_discrepancyValues A, discrepancyValues_nonneg _,
    discrepancyValues_nonneg A, fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Subsingleton.elim (Matrix.pinching P A) A]
    · have h01 : (0 : ℂ) = 1 := by
        simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hsum
      exact absurd h01 zero_ne_one
  · obtain ⟨U, _, hpinch⟩ := matrixPinching_eq_avg_unitary_conj hP hsum hm A
    rw [prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq, hpinch,
      discrepancyNorm_smul, show ‖(1 / (m : ℂ))‖ = 1 / (m : ℝ) by simp]
    have hsum_ub := discrepancyNorm_sum_le Finset.univ (fun r : Fin m ↦ (U r).1 * A * (U r).1ᴴ) k
    simp only [discrepancyNorm_unitary_conj, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_ub
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact (mul_le_mul_of_nonneg_left hsum_ub (by positivity)).trans_eq (by field_simp [hmR.ne'])

/-- **Proposition 4.15** for any finite index type `ι`:
$\boldsymbol{\delta}(\mathcal{C}_P(A)) \prec_w \boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_matrixPinching_fintype {ι : Type*} [Fintype ι]
    {P : ι → Matrix (Fin n) (Fin n) ℂ} (hP : ∀ s, IsStarProjection (P s))
    (hsum : ∑ s, P s = 1) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (Matrix.pinching P A))
      (discrepancyValues A) := by
  let e := (Fintype.equivFin ι).symm
  have hPe : Matrix.pinching (P ∘ e) A = Matrix.pinching P A := by
    rw [Matrix.pinching_def, Matrix.pinching_def]
    exact e.sum_comp fun s ↦ P s * A * P s
  have hsum' : ∑ s : Fin (Fintype.card ι), (P ∘ e) s = 1 := by
    simpa [Function.comp_apply] using (e.sum_comp P).trans hsum
  rw [← hPe]
  exact isWeaklyMajorizedBy_discrepancyValues_matrixPinching (fun s ↦ hP (e s)) hsum' A

/-- **Proposition 4.15** (`properties.tex`, lines 410--424) for coordinate-block pinching:
$\boldsymbol{\delta}(\mathcal{C}_b(A)) \prec_w \boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_pinching (b : Fin n → Fin m)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (pinching b A)) (discrepancyValues A) := by
  rw [pinching_def]
  exact isWeaklyMajorizedBy_discrepancyValues_matrixPinching
    (isStarProjection_coordProj b) (sum_coordProj b) A

/-- The **$m$-block anti-pinching** $\mathcal{L}_b(A) = A - \mathcal{C}_b(A)$. -/
def antiPinching (b : Fin n → Fin m) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A - pinching b A

theorem antiPinching_def (b : Fin n → Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    antiPinching b A = A - pinching b A := by rfl

@[simp, grind =] theorem antiPinching_apply (b : Fin n → Fin m) (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : antiPinching b A i j = if b i = b j then 0 else A i j := by
  rw [antiPinching_def, Matrix.sub_apply, pinching_apply]; split_ifs <;> ring

/-- `antiPinching b A = A - pinching b A`. -/
theorem antiPinching_eq_sub_pinching (b : Fin n → Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    antiPinching b A = A - pinching b A := by rfl

/-- Two-unitary difference weak majorization (`properties.tex`, lines 434--440). -/
theorem isWeaklyMajorizedBy_discrepancyValues_half_sub_unitary_conj
    (U : unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (discrepancyValues ((1 / 2 : ℂ) • (A - U.1 * A * U.1ᴴ))) (discrepancyValues A) :=
  ⟨antitone_discrepancyValues _, antitone_discrepancyValues A, discrepancyValues_nonneg _,
    discrepancyValues_nonneg A, fun k ↦ by
      rw [prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq, discrepancyNorm_smul,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, sub_eq_add_neg]
      have htri := discrepancyNorm_add_le A (-(U.1 * A * U.1ᴴ)) k
      rw [discrepancyNorm_neg, discrepancyNorm_unitary_conj] at htri; linarith⟩

/-- **Repaired Proposition 4.16 for $2$-projection anti-pinchings**
(`properties.tex`, lines 426--441): for orthogonal projections $P_0 + P_1 = I_n$,
$\boldsymbol{\delta}(A - \mathcal{C}_P(A)) \prec_w \boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_two
    {P : Fin 2 → Matrix (Fin n) (Fin n) ℂ} (hP : ∀ s, IsStarProjection (P s))
    (hsum : ∑ s, P s = 1) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (A - Matrix.pinching P A))
      (discrepancyValues A) := by
  let U : unitaryGroup (Fin n) ℂ :=
    ⟨Matrix.elphickWocjanUnitary P, elphickWocjanUnitary_mem_unitaryGroup hP hsum⟩
  have h2 : (2 : ℂ) • Matrix.pinching P A = A + U.1 * A * U.1ᴴ := by
    simpa [U, Fin.sum_univ_two] using Matrix.smul_pinching_eq_sum_elphickWocjanUnitary hP hsum A
  have heq : A - Matrix.pinching P A = (1 / 2 : ℂ) • (A - U.1 * A * U.1ᴴ) := by
    have hdiff : (2 : ℂ) • (A - Matrix.pinching P A) = A - U.1 * A * U.1ᴴ := by
      rw [smul_sub, h2, two_smul]; abel
    calc A - Matrix.pinching P A
        = (1 / 2 : ℂ) • ((2 : ℂ) • (A - Matrix.pinching P A)) := by
            rw [smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • (A - U.1 * A * U.1ᴴ) := by rw [hdiff]
  rw [heq]
  exact isWeaklyMajorizedBy_discrepancyValues_half_sub_unitary_conj U A

/-- **General $m$-projection anti-pinching bound** ($0 < m$):
for orthogonal projections $P : \mathrm{Fin}\;m \to M_n(\mathbb{C})$ with $\sum_s P_s = I_n$,
$\boldsymbol{\delta}(A - \mathcal{C}_P(A)) \prec_w \frac{2(m - 1)}{m}\,\boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_smul
    {P : Fin m → Matrix (Fin n) (Fin n) ℂ} (hP : ∀ s, IsStarProjection (P s))
    (hsum : ∑ s, P s = 1) (hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (A - Matrix.pinching P A))
      ((2 * ((m : ℝ) - 1) / (m : ℝ)) • discrepancyValues A) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨antitone_discrepancyValues _,
    fun x y hxy ↦ mul_le_mul_of_nonneg_left (antitone_discrepancyValues A hxy) (by positivity),
    discrepancyValues_nonneg _, fun i ↦ mul_nonneg (by positivity) (discrepancyValues_nonneg A i),
    fun k ↦ ?_⟩
  obtain ⟨U, hU0, hpinch⟩ := matrixPinching_eq_avg_unitary_conj hP hsum hm A
  rw [TauCeti.prefixSum_smul, prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq]
  let r₀ : Fin m := ⟨0, hm⟩
  let cm : ℝ := ((m : ℝ) - 1) / (m : ℝ)
  have hanti : A - Matrix.pinching P A = (cm : ℂ) • A -
      (1 / (m : ℂ)) • ∑ r ∈ Finset.univ.erase r₀, (U r).1 * A * (U r).1ᴴ := by
    rw [hpinch, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), hU0]
    simp only [one_mul, conjTranspose_one, mul_one, smul_add]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, cm]
    push_cast; field_simp [hm0]; ring
  rw [hanti, sub_eq_add_neg]
  have htri := discrepancyNorm_add_le ((cm : ℂ) • A)
    (-((1 / (m : ℂ)) • ∑ r ∈ Finset.univ.erase r₀, (U r).1 * A * (U r).1ᴴ)) k
  rw [discrepancyNorm_neg, discrepancyNorm_smul, discrepancyNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (by linarith) hmR.le),
    show ‖(1 / (m : ℂ))‖ = 1 / (m : ℝ) by simp] at htri
  have hsum_er := discrepancyNorm_sum_le (Finset.univ.erase r₀)
    (fun r : Fin m ↦ (U r).1 * A * (U r).1ᴴ) k
  have hcard : ((Finset.univ.erase r₀ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hm]; simp
  simp only [discrepancyNorm_unitary_conj, Finset.sum_const, nsmul_eq_mul, hcard] at hsum_er
  have hsum' := mul_le_mul_of_nonneg_left hsum_er (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  calc discrepancyNorm _ k ≤ cm * discrepancyNorm A k +
          1 / (m : ℝ) * (((m : ℝ) - 1) * discrepancyNorm A k) := by linarith
    _ = 2 * ((m : ℝ) - 1) / (m : ℝ) * discrepancyNorm A k := by dsimp [cm]; ring

/-- **General projection anti-pinching bound** for any nonempty finite index type `ι`. -/
theorem isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_smul_fintype
    {ι : Type*} [Fintype ι] [Nonempty ι] {P : ι → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ s, IsStarProjection (P s)) (hsum : ∑ s, P s = 1) (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (A - Matrix.pinching P A))
      ((2 * ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) • discrepancyValues A) := by
  let e := (Fintype.equivFin ι).symm
  have hPe : Matrix.pinching (P ∘ e) A = Matrix.pinching P A := by
    rw [Matrix.pinching_def, Matrix.pinching_def]
    exact e.sum_comp fun s ↦ P s * A * P s
  have hsum' : ∑ s : Fin (Fintype.card ι), (P ∘ e) s = 1 := by
    simpa [Function.comp_apply] using (e.sum_comp P).trans hsum
  rw [← hPe]
  exact isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_smul
    (fun s ↦ hP (e s)) hsum' Fintype.card_pos A

/-- **Repaired Proposition 4.16 for $2$-block partitions**
(`properties.tex`, lines 426--441): $\boldsymbol{\delta}(\mathcal{L}_b(A)) \prec_w
\boldsymbol{\delta}(A)$ for $b : \mathrm{Fin}\;n \to \mathrm{Fin}\;2$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_antiPinching_two (b : Fin n → Fin 2)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (antiPinching b A)) (discrepancyValues A) := by
  rw [antiPinching_eq_sub_pinching, pinching_def]
  exact isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_two
    (isStarProjection_coordProj b) (sum_coordProj b) A

/-- **General $m$-block anti-pinching bound** ($0 < m$):
$\boldsymbol{\delta}(\mathcal{L}_b(A)) \prec_w \frac{2(m - 1)}{m}\,\boldsymbol{\delta}(A)$. -/
theorem isWeaklyMajorizedBy_discrepancyValues_antiPinching_smul {b : Fin n → Fin m} (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy (discrepancyValues (antiPinching b A))
      ((2 * ((m : ℝ) - 1) / (m : ℝ)) • discrepancyValues A) := by
  rw [antiPinching_eq_sub_pinching, pinching_def]
  exact isWeaklyMajorizedBy_discrepancyValues_sub_matrixPinching_smul
    (isStarProjection_coordProj b) (sum_coordProj b) hm A

/-- **Source note disproof (Proposition 4.16 for $3$ blocks)**:
on Hermitian $M = v v^\top - 4 I_3$ ($v = (2, -2, 1)^\top$) and $b = \mathrm{id}$,
$\boldsymbol{\delta}(\mathcal{L}_b(M)) \not\prec_w \boldsymbol{\delta}(M)$. -/
theorem not_isWeaklyMajorizedBy_discrepancyValues_antiPinching_three :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsHermitian ∧
      ¬ TauCeti.IsWeaklyMajorizedBy
          (discrepancyValues (antiPinching (id : Fin 3 → Fin 3) M)) (discrepancyValues M) := by
  let v : Fin 3 → ℂ := ![2, -2, 1]
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ v i * v j - if i = j then 4 else 0
  have hM_herm : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, v]
  refine ⟨M, hM_herm, fun hmaj ↦ ?_⟩
  let Q : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ (2 / 9 : ℂ) * (v i * v j) - if i = j then 1 else 0
  have hQU : Q ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      first
      | (simp [Q, v, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; done)
      | (simp [Q, v, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; norm_num)
  have hM1_le : discrepancyNorm M 1 ≤ 9 / 2 := by
    refine (discrepancyNorm_le_kyFanNorm_sub_smul M (1 / 2 : ℂ) 1).trans ?_
    rw [show M - (1 / 2 : ℂ) • 1 = (9 / 2 : ℂ) • Q by
      ext i j; fin_cases i <;> fin_cases j <;>
        first | (simp [M, Q, v]; done) | (simp [M, Q, v]; norm_num), kyFanNorm_smul,
      show Q = (⟨Q, hQU⟩ : unitaryGroup (Fin 3) ℂ) * 1 by simp, kyFanNorm_unitary_mul,
      kyFanNorm_eq_prefixSum_singularValuesVec, singularValuesVec_one,
      TauCeti.prefixSum_succ (by decide : 0 < 3), TauCeti.prefixSum_zero]; norm_num
  let U : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ (![-1 / 9, -8 / 9, 4 / 9] : Fin 3 → ℂ) i
  let V : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ (![8 / 9, 1 / 9, 4 / 9] : Fin 3 → ℂ) i
  have hmem : V * Uᴴ ∈ tracelessKyFanDualBall 3 1 :=
    tracelessPartialIsometrySet_subset_tracelessKyFanDualBall 3 1
      ((mem_tracelessPartialIsometrySet_iff).mpr ⟨(mem_partialIsometryOrderSet_iff).mpr ⟨U, V,
        by rw [isMatrixIsometry_iff]; ext a b; fin_cases a; fin_cases b
           simp [U, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; norm_num,
        by rw [isMatrixIsometry_iff]; ext a b; fin_cases a; fin_cases b
           simp [V, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; norm_num, rfl⟩,
        by simp [V, U, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; norm_num⟩)
  let L := antiPinching (id : Fin 3 → Fin 3) M
  have hc : (Uᴴ * L * V).trace = (124 / 27 : ℂ) := by
    simp [U, V, L, M, v, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]; norm_num
  have htrL : (L * (V * Uᴴ)).trace.re = 124 / 27 := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hc]; norm_num
  have hL1_ge : (124 / 27 : ℝ) ≤ discrepancyNorm L 1 := by
    rw [← htrL]; exact (isGreatest_re_trace_tracelessKyFanDualBall L 1).2 ⟨V * Uᴴ, hmem, rfl⟩
  have hp1 := hmaj.prefixSum_le 1
  rw [prefixSum_discrepancyValues_eq, prefixSum_discrepancyValues_eq] at hp1; linarith

end Pinching

end Papers.arxiv_2111_11855
