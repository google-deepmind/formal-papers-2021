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

public import Papers.arxiv_2111_11855.HermitianInterlacing

import PaperLib.Analysis.Matrix.AutonneTakagi
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Zero-Diagonal Singular Value Decompositions and Hamiltonian Matrices

Section 4.3 structural characterizations of matrices satisfying
$\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A)$ (`properties.tex`, lines 189--234) of
*Introducing discrepancy values of matrices with application to bounding norms of commutators*
(`arXiv:2111.11855v3`): zero-diagonal SVDs, orthogonal nilpotent rank-one
expansions, traceless unitary products, antidiagonal matrices, and complex
and real Hamiltonian matrices.

## Main declarations

* `discrepancyValues_eq_singularValuesVec_of_svd_diag_zero`
* `discrepancyValues_eq_singularValuesVec_iff` (Proposition 4.7)
* `discrepancyValues_eq_singularValuesVec_iff_of_isUnit`
* `not_exists_svd_all_diag_zero_diag_one_neg_one_zero`
* `discrepancyValues_sum_smul_rankOne_add_smul` (Remark 4.8)
* `discrepancyValues_unitary_mul_conjTranspose_add_smul` (Corollary 4.8)
* `discrepancyValues_unitary_conj_antidiagonal` (Corollary 4.9)
* `discrepancyValues_exchangeMatrix_three_ne_singularValuesVec`
* `hamiltonianJReal`, `hamiltonianJ`, `IsHamiltonian`, `IsRealHamiltonian`
* `discrepancyValues_eq_singularValuesVec_of_isHamiltonian` (Proposition 4.10)
* `discrepancyValues_eq_singularValuesVec_of_isRealHamiltonian` (Proposition 4.10, real case)
* `not_discrepancyValues_eq_singularValuesVec_of_isHermitian_hamiltonianJ_mul`
* `discrepancyValues_hamiltonianJ_mul_normal_ne_singularValuesVec`

## Formalization notes

* `properties.tex:228-231` defines complex Hamiltonian matrices as $H = J_{2m} S$ with symmetric
  $S$ ($S^\top = S$), i.e. `IsHamiltonian H` (`(hamiltonianJ m * H).IsSymm`), and writes
  $Q \Lambda Q^*$ in the proof text; using the complex Autonne--Takagi factorization
  $S = Q \Sigma Q^\top = Q \Sigma \bar{Q}^*$ with $\Sigma \ge 0$ (`AutonneTakagi.lean`) and the
  skew-symmetry identity $\mathrm{diag}(W^\top J_{2m} W) = 0$ yields Proposition 4.10 for all
  complex Hamiltonian matrices (`discrepancyValues_eq_singularValuesVec_of_isHamiltonian`). Under
  the alternative Hermitian convention `(hamiltonianJ m * H).IsHermitian`, $H = i I_{2m}$
  ($m \ge 1$) satisfies $(J_{2m} H)^* = J_{2m} H$ yet $\boldsymbol{\delta}(H) = 0 \ne
  \mathbf{1} = \boldsymbol{\sigma}(H)$
  (`not_discrepancyValues_eq_singularValuesVec_of_isHermitian_hamiltonianJ_mul`).
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### Private Helpers -/

private def unitPhaseC (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma star_unitPhaseC_mul_self (z : ℂ) : star (unitPhaseC z) * unitPhaseC z = 1 := by
  rw [RCLike.star_def]; dsimp [unitPhaseC]; split_ifs with hz
  · simp
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, sq]
    push_cast; field_simp [hn]

private lemma norm_mul_unitPhaseC (z : ℂ) : (‖z‖ : ℂ) * unitPhaseC z = z := by
  dsimp [unitPhaseC]; split_ifs with hz
  · simp [hz]
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private lemma mul_star_unitPhaseC (z : ℂ) : z * star (unitPhaseC z) = (‖z‖ : ℂ) := by
  calc z * star (unitPhaseC z)
      = ((‖z‖ : ℂ) * unitPhaseC z) * star (unitPhaseC z) := by rw [norm_mul_unitPhaseC]
    _ = (‖z‖ : ℂ) * (star (unitPhaseC z) * unitPhaseC z) := by ring
    _ = (‖z‖ : ℂ) := by rw [star_unitPhaseC_mul_self, mul_one]

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma sum_subtype_eq_sum_ite {n : ℕ} {α : Type*} [AddCommMonoid α]
    (P : Fin n → Prop) [DecidablePred P] (f : {i : Fin n // P i} → α)
    (g : Fin n → α) (hfg : ∀ x : {i : Fin n // P i}, f x = g x.1) :
    ∑ x : {i : Fin n // P i}, f x = ∑ i : Fin n, if P i then g i else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_nbij Subtype.val (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ hfg x)

/-! ### Section 4.3 Zero-Diagonal SVD, Antidiagonal Conjugates, and Real Hamiltonian Matrices -/

section ZeroDiagSVD
variable {n : ℕ}

/-- Sufficient condition for $\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A)$: if
$A = U \mathrm{diag}(s) V^*$ with $U, V \in \mathbf{U}(n)$, $s \ge 0$ antitone, and
$(U^* V)_{ii} = 0$ whenever $s_i \ne 0$, then `discrepancyValues A = s` and
`discrepancyValues A = singularValuesVec A`. -/
theorem discrepancyValues_eq_singularValuesVec_of_svd_diag_zero {A : Matrix (Fin n) (Fin n) ℂ}
    {U V : unitaryGroup (Fin n) ℂ} {s : Fin n → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs_anti : Antitone s)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (s i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
    (hdiag : ∀ i : Fin n, s i ≠ 0 →
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ)) i i = 0) :
    discrepancyValues A = s ∧ discrepancyValues A = singularValuesVec A := by
  have hsv : singularValuesVec A = s := by
    ext i; rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A s hs0 hs_anti U
      (star V) (by simpa [Unitary.coe_star, star_eq_conjTranspose] using hA) i
  have hnorm_eq (k : ℕ) (hk : k ≤ n) : discrepancyNorm A k = kyFanNorm A k := by
    refine le_antisymm (discrepancyNorm_le_kyFanNorm A k) ?_
    let d : Fin n → ℂ := fun j ↦ if (j : ℕ) < k ∧ s j ≠ 0 then 1 else 0
    let M : Matrix (Fin n) (Fin n) ℂ :=
      V.1 * diagonal d * ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
    have hd_norm (j : Fin n) : ‖d j‖ ≤ 1 := by dsimp only [d]; split_ifs <;> norm_num
    have hkf1 : kyFanNorm M 1 ≤ 1 := by
      dsimp only [M]; rw [kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [Subsingleton.elim (diagonal d) 0]
      · obtain ⟨S, hScard, hSval⟩ :=
          (isGreatest_kyFanNorm_diagonal (Nat.pos_of_ne_zero hn0) (d := d)).1
        rw [← hSval]; dsimp only
        obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hScard
        simpa using hd_norm j₀
    have hkfn : kyFanNorm M n ≤ (k : ℝ) := by
      dsimp only [M]; rw [kyFanNorm_mul_unitary, kyFanNorm_unitary_mul]
      obtain ⟨S, hScard, hSval⟩ := (isGreatest_kyFanNorm_diagonal le_rfl (d := d)).1
      rw [← hSval]; dsimp only; rw [Finset.eq_univ_of_card S (by simpa using hScard)]
      calc ∑ j : Fin n, ‖d j‖
          ≤ ∑ j : Fin n, indicatorVec n k j := Finset.sum_le_sum fun j _ ↦ by
            simp only [d, indicatorVec_apply]
            by_cases hjk : (j : ℕ) < k
            · by_cases hsj : s j = 0 <;> simp [hjk, hsj]
            · simp [hjk]
        _ = TauCeti.prefixSum n (indicatorVec n k) :=
            (TauCeti.prefixSum_of_le (x := indicatorVec n k) le_rfl).symm
        _ = (k : ℝ) := by rw [prefixSum_indicatorVec, min_eq_left hk, min_eq_right hk]
    have htrM : M.trace = 0 := by
      have hcyc : M.trace = ((U.1ᴴ * V.1) * diagonal d).trace := by
        simp only [M, Unitary.coe_star, star_eq_conjTranspose]
        rw [trace_mul_comm, ← Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [diag_apply, mul_diagonal, d]
      split_ifs with h <;> [rw [hdiag j h.2, zero_mul]; exact mul_zero _]
    have hM_mem : M ∈ tracelessKyFanDualBall n k :=
      (mem_tracelessKyFanDualBall_iff).mpr ⟨(mem_kyFanDualBall_iff).mpr ⟨hkf1, hkfn⟩, htrM⟩
    have hVV : V.1ᴴ * V.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
    have hUU : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
    have hAM : (A * M).trace.re = kyFanNorm A k := by
      have htr : (A * M).trace = ∑ j : Fin n, (s j : ℂ) * d j := by
        calc (A * M).trace
            = (U.1 * diagonal (fun j ↦ (s j : ℂ)) * (V.1ᴴ * V.1) * diagonal d * U.1ᴴ).trace := by
              simp only [hA, M, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
          _ = ((U.1ᴴ * U.1) * (diagonal (fun j ↦ (s j : ℂ)) * diagonal d)).trace := by
              rw [hVV, mul_one, trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = ∑ j : Fin n, (s j : ℂ) * d j := by
              rw [hUU, one_mul, diagonal_mul_diagonal, trace_diagonal]
      rw [htr, Complex.re_sum, kyFanNorm_eq_prefixSum_singularValuesVec, hsv,
        prefixSum_eq_sum_fin_ite s hk]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [d]
      by_cases hjk : (j : ℕ) < k
      · by_cases hsj : s j = 0 <;> simp [hjk, hsj]
      · simp [hjk]
    rw [← hAM]; exact (isGreatest_re_trace_tracelessKyFanDualBall A k).2 ⟨M, hM_mem, rfl⟩
  have hdisc : discrepancyValues A = s := by
    ext i
    rw [discrepancyValues_apply, hnorm_eq ((i : ℕ) + 1) (by omega), hnorm_eq (i : ℕ) (by omega),
      kyFanNorm_succ, add_sub_cancel_left, ← singularValuesVec_apply, hsv]
  exact ⟨hdisc, hdisc.trans hsv.symm⟩

private lemma frobenius_sq_le_of_mem_kyFanDualBall {N : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hN : N ∈ kyFanDualBall n k) :
    ∑ i : Fin n, ∑ j : Fin n, ‖N i j‖ ^ 2 ≤ (k : ℝ) := by
  have hFrob : (Nᴴ * N).trace.re = ∑ r : Fin n, ∑ s : Fin n, ‖N r s‖ ^ 2 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [← hFrob]
  obtain ⟨P, Q, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary N
  have hP : P.1ᴴ * P.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self P
  have hQ : Q.1 * Q.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
  have htrsq : (Nᴴ * N).trace.re = ∑ i : Fin n, singularValuesVec N i ^ 2 := by
    have hm : Nᴴ * N = Q.1ᴴ *
        diagonal (fun i : Fin n ↦ (singularValuesVec N i : ℂ) * (singularValuesVec N i : ℂ)) *
        Q.1 := by
      conv_lhs => rw [hSVD]
      simp only [conjTranspose_mul, Matrix.mul_assoc, diagonal_conjTranspose,
        singularValuesVec_apply]
      rw [← Matrix.mul_assoc P.1ᴴ P.1, hP, one_mul,
        ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
      simp [Complex.conj_ofReal]
    rw [hm, trace_mul_cycle, hQ, one_mul, trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  rw [htrsq]
  have hNb := (mem_kyFanDualBall_iff).mp hN
  have hle1 (i : Fin n) : singularValuesVec N i ≤ 1 := by
    rw [singularValuesVec_apply]
    exact ((toEuclideanLin N).singularValues_antitone (Nat.zero_le (i : ℕ))).trans
      (by simpa [kyFanNorm_def, LinearMap.kyFanSum_def] using hNb.1)
  calc ∑ i : Fin n, singularValuesVec N i ^ 2
      ≤ ∑ i : Fin n, singularValuesVec N i := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [singularValuesVec_nonneg N i, hle1 i]
    _ = kyFanNorm N n := by
        rw [kyFanNorm_eq_prefixSum_singularValuesVec, TauCeti.prefixSum_of_le le_rfl]
    _ ≤ (k : ℝ) := hNb.2

private lemma diag_norm_and_sum_le_of_mem_kyFanDualBall {N : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hN : N ∈ kyFanDualBall n k) :
    (∀ i : Fin n, ‖N i i‖ ≤ 1) ∧ ∑ i : Fin n, ‖N i i‖ ≤ (k : ℝ) := by
  have hNb := (mem_kyFanDualBall_iff).mp hN
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hpos : 1 ≤ min n n := by
      simp only [min_self]; exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ i))
    let b := EuclideanSpace.basisFun (Fin n) ℂ
    let u : Fin 1 → EuclideanSpace ℂ (Fin n) := fun _ ↦ b i
    have hu : Orthonormal ℂ u := b.orthonormal.comp _ (Function.injective_of_subsingleton _)
    have hle := ((isGreatest_sum_norm_inner_orthonormal N hpos).2 ⟨(u, u), ⟨hu, hu⟩, rfl⟩).trans
      hNb.1
    dsimp only at hle; rw [Fin.sum_univ_one, norm_inner_symm] at hle
    rwa [show inner ℂ (u 0) (toEuclideanLin N (u 0)) = N i i by
      simp [u, b, EuclideanSpace.basisFun_apply, toLpLin_apply, PiLp.inner_apply,
        EuclideanSpace.single, PiLp.ofLp_single, Matrix.mulVec_single]] at hle
  · let Φ : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ star (unitPhaseC (N i i))
    have hΦ : IsMatrixIsometry Φ := by
      rw [isMatrixIsometry_iff, diagonal_conjTranspose, diagonal_mul_diagonal]
      ext i j; simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply, star_star]
      split_ifs with hij <;> [rw [hij, mul_comm, star_unitPhaseC_mul_self]; rfl]
    have h1iso : IsMatrixIsometry (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [isMatrixIsometry_iff, conjTranspose_one, one_mul]
    have hmem : Φ ∈ partialIsometryOrderSet n n :=
      (mem_partialIsometryOrderSet_iff).mpr ⟨1, Φ, h1iso, hΦ, by simp⟩
    have hbound := ((isGreatest_re_trace_partialIsometryOrderSet N le_rfl).2 ⟨Φ, hmem, rfl⟩).trans
      hNb.2
    dsimp only at hbound
    have htr : (N * Φ).trace.re = ∑ i : Fin n, ‖N i i‖ := by
      simp only [Φ, Matrix.trace, diag_apply, mul_diagonal, mul_star_unitPhaseC, Complex.re_sum,
        Complex.ofReal_re]
    rwa [htr] at hbound

private lemma eq_diagonal_indicator_of_mem_kyFanDualBall_of_strict_gap
    {s : Fin n → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) {k : ℕ} (hk : k ≤ n)
    (hpos : ∀ i : Fin n, (i : ℕ) < k → 0 < s i)
    (hgap : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → s j < s i)
    {N : Matrix (Fin n) (Fin n) ℂ} (hN : N ∈ kyFanDualBall n k)
    (htr : ∑ i : Fin n, s i * (N i i).re = ∑ i : Fin n, if (i : ℕ) < k then s i else 0) :
    N = diagonal fun i : Fin n ↦ if (i : ℕ) < k then (1 : ℂ) else 0 := by
  have hFrob := frobenius_sq_le_of_mem_kyFanDualBall hN
  rcases eq_or_ne k 0 with rfl | hk0
  · ext i j
    have hrow := (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, ‖N i' j'‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (by simpa using hFrob)
    have hij := (Finset.single_le_sum (f := fun j' ↦ ‖N i j'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans hrow
    simp [norm_eq_zero.mp (by nlinarith [norm_nonneg (N i j)])]
  · obtain ⟨hdiag1, hsum_diag⟩ := diag_norm_and_sum_le_of_mem_kyFanDualBall hN
    let i_last : Fin n := ⟨k - 1, by omega⟩
    let c : ℝ := s i_last
    have hc_pos : 0 < c := hpos i_last (by dsimp [i_last]; omega)
    let g : Fin n → ℝ := fun i ↦
      (if (i : ℕ) < k then s i else 0) - s i * ‖N i i‖ -
        c * ((if (i : ℕ) < k then (1 : ℝ) else 0) - ‖N i i‖)
    have hg_nonneg (i : Fin n) : 0 ≤ g i := by
      dsimp only [g]
      by_cases hik : (i : ℕ) < k
      · simp only [hik, ↓reduceIte]
        have hsi : c ≤ s i := hs_anti (Fin.mk_le_mk.mpr (by have := i_last.isLt; omega))
        have hrew : s i - s i * ‖N i i‖ - c * (1 - ‖N i i‖) = (s i - c) * (1 - ‖N i i‖) := by ring
        rw [hrew]; exact mul_nonneg (sub_nonneg.mpr hsi) (sub_nonneg.mpr (hdiag1 i))
      · simp only [hik, ↓reduceIte, zero_sub]
        have hsi : s i < c := hgap i_last i (by dsimp [i_last]; omega) (by omega)
        have hrew : -(s i * ‖N i i‖) - c * -‖N i i‖ = (c - s i) * ‖N i i‖ := by ring
        rw [hrew]; exact mul_nonneg (sub_nonneg.mpr hsi.le) (norm_nonneg _)
    have hsum_ind : ∑ i : Fin n, (if (i : ℕ) < k then (1 : ℝ) else 0) = (k : ℝ) := by
      simp_rw [← indicatorVec_apply n k]
      rw [← TauCeti.prefixSum_of_le (x := indicatorVec n k) le_rfl, prefixSum_indicatorVec,
        min_eq_left hk, min_eq_right hk]
    have hre_le_norm : ∑ i : Fin n, s i * (N i i).re ≤ ∑ i : Fin n, s i * ‖N i i‖ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hs0 i)
    have hsum_g_id : ∑ i : Fin n, g i =
        (∑ i : Fin n, if (i : ℕ) < k then s i else 0) - (∑ i : Fin n, s i * ‖N i i‖) -
          c * ((k : ℝ) - ∑ i : Fin n, ‖N i i‖) := by
      simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ind]
    have hsum_g_le : ∑ i : Fin n, g i ≤ 0 := by
      rw [hsum_g_id, ← htr]; linarith [mul_nonneg hc_pos.le (sub_nonneg.mpr hsum_diag)]
    have hg_zero (i : Fin n) : g i = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ hg_nonneg j) (Finset.mem_univ i)).trans hsum_g_le)
        (hg_nonneg i)
    have hsum_g_zero : ∑ i : Fin n, g i = 0 := Finset.sum_eq_zero fun i _ ↦ hg_zero i
    have hsum_norm_eq : ∑ i : Fin n, ‖N i i‖ = (k : ℝ) := by
      rw [hsum_g_zero, ← htr] at hsum_g_id
      refine le_antisymm hsum_diag ?_
      by_contra hlt; push Not at hlt; linarith [mul_pos hc_pos (sub_pos.mpr hlt)]
    have hre_eq_norm : ∑ i : Fin n, s i * (N i i).re = ∑ i : Fin n, s i * ‖N i i‖ := by
      rw [hsum_g_zero, hsum_norm_eq, sub_self, mul_zero, sub_zero] at hsum_g_id; linarith
    have hnorm_ge_zero (i : Fin n) (hi : ¬ (i : ℕ) < k) : ‖N i i‖ = 0 := by
      have hgi := hg_zero i; simp only [g, hi, ↓reduceIte, zero_sub] at hgi
      have hsi : s i < c := hgap i_last i (by dsimp [i_last]; omega) (by omega)
      exact (mul_eq_zero.mp (show (c - s i) * ‖N i i‖ = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hsi.ne')
    have hnorm_lt_one (i : Fin n) (hi : (i : ℕ) < k) : ‖N i i‖ = 1 := by
      have hsum_diff : ∑ j : Fin n, ((if (j : ℕ) < k then (1 : ℝ) else 0) - ‖N j j‖) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_ind, hsum_norm_eq, sub_self]
      have hterm_nn (j : Fin n) : 0 ≤ (if (j : ℕ) < k then (1 : ℝ) else 0) - ‖N j j‖ := by
        by_cases hjk : (j : ℕ) < k
        · simp only [hjk, ↓reduceIte]; linarith [hdiag1 j]
        · simp only [hjk, ↓reduceIte, hnorm_ge_zero j hjk, sub_self, le_rfl]
      have hi0 := (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)).trans_eq
        hsum_diff
      simp only [hi, ↓reduceIte] at hi0; linarith [hdiag1 i]
    have hdiag_lt_one (i : Fin n) (hi : (i : ℕ) < k) : N i i = 1 := by
      have hdiff0 : ∑ j : Fin n, s j * (‖N j j‖ - (N j j).re) = 0 := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hre_eq_norm, sub_self]
      have hterm_nn (j : Fin n) : 0 ≤ s j * (‖N j j‖ - (N j j).re) :=
        mul_nonneg (hs0 j) (sub_nonneg.mpr (Complex.re_le_norm _))
      have hi_le := (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)).trans_eq
        hdiff0
      have hre1 : (N i i).re = 1 := by
        have h1 : ‖N i i‖ - (N i i).re ≤ 0 := by
          by_contra hgt; push Not at hgt; linarith [mul_pos (hpos i hi) hgt]
        linarith [hnorm_lt_one i hi, Complex.re_le_norm (N i i)]
      have him0 : (N i i).im = 0 := by
        have hns := Complex.normSq_eq_norm_sq (N i i)
        rw [Complex.normSq_apply, hnorm_lt_one i hi, hre1] at hns; nlinarith
      exact Complex.ext hre1 him0
    have hFrob_split : ∑ i : Fin n, ∑ j : Fin n,
        (‖N i j‖ ^ 2 - if i = j ∧ (i : ℕ) < k then (1 : ℝ) else 0) ≤ 0 := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, (if i = j ∧ (i : ℕ) < k then (1 : ℝ) else 0) =
          (k : ℝ) := by
        calc ∑ i : Fin n, ∑ j : Fin n, (if i = j ∧ (i : ℕ) < k then (1 : ℝ) else 0)
            = ∑ i : Fin n, if (i : ℕ) < k then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [Ne.symm hji]
                · intro h; exact absurd (Finset.mem_univ i) h
          _ = (k : ℝ) := hsum_ind
      simp_rw [Finset.sum_sub_distrib]; linarith
    have hrem_nn (i j : Fin n) :
        0 ≤ ‖N i j‖ ^ 2 - if i = j ∧ (i : ℕ) < k then (1 : ℝ) else 0 := by
      by_cases h : i = j ∧ (i : ℕ) < k
      · rcases h with ⟨rfl, hik⟩; simp [hik, hdiag_lt_one i hik]
      · simp [h]
    ext i j
    by_cases h : i = j ∧ (i : ℕ) < k
    · rcases h with ⟨rfl, hik⟩; simp [hik, hdiag_lt_one i hik]
    · have hrow := (Finset.single_le_sum
          (f := fun i' ↦ ∑ j' : Fin n,
            (‖N i' j'‖ ^ 2 - if i' = j' ∧ (i' : ℕ) < k then (1 : ℝ) else 0))
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hrem_nn i' j')
          (Finset.mem_univ i)).trans hFrob_split
      have hij0 := (Finset.single_le_sum (fun j' _ ↦ hrem_nn i j') (Finset.mem_univ j)).trans hrow
      simp only [h, ↓reduceIte, sub_zero] at hij0
      have hz : N i j = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (N i j)])
      rw [hz, diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [show ¬ (i : ℕ) < k from fun hik ↦ h ⟨rfl, hik⟩]
      · simp [hij]

/-- General singular-value equality characterization (`properties.tex`, Proposition 4.7, lines
189--203): $\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A)$ if and
only if $A$ admits an SVD $A = U \mathrm{diag}(\boldsymbol{\sigma}(A)) V^*$ with
$U, V \in \mathbf{U}(n)$ and $(U^* V)_{ii} = 0$ at every index $i$ with $\sigma_i(A) \ne 0$. -/
theorem discrepancyValues_eq_singularValuesVec_iff (A : Matrix (Fin n) (Fin n) ℂ) :
    discrepancyValues A = singularValuesVec A ↔
      ∃ U V : unitaryGroup (Fin n) ℂ,
        A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (singularValuesVec A i : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
        ∀ i : Fin n, singularValuesVec A i ≠ 0 →
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ)) i i = 0 := by
  refine ⟨fun hEq ↦ ?_, fun ⟨U, V, hA, hdiag⟩ ↦
    (discrepancyValues_eq_singularValuesVec_of_svd_diag_zero (singularValuesVec_nonneg A)
      (antitone_singularValuesVec A) hA hdiag).2⟩
  classical
  let s : Fin n → ℝ := singularValuesVec A
  have hs0 : ∀ i, 0 ≤ s i := singularValuesVec_nonneg A
  have hs_anti : Antitone s := antitone_singularValuesVec A
  obtain ⟨U₀, V₀', hSVD₀⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let V₀ : unitaryGroup (Fin n) ℂ := star V₀'
  have hA₀ : A = U₀.1 * diagonal (fun i ↦ (s i : ℂ)) * V₀.1ᴴ := by
    simpa [V₀, Unitary.coe_star, star_eq_conjTranspose, s, singularValuesVec_apply] using hSVD₀
  let W : Matrix (Fin n) (Fin n) ℂ := U₀.1ᴴ * V₀.1
  have hprefix_zero (k : ℕ) (hk : k ≤ n) (hpos : ∀ i : Fin n, (i : ℕ) < k → 0 < s i)
      (hgap : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → s j < s i) :
      ∑ i : Fin n, (if (i : ℕ) < k then W i i else 0) = 0 := by
    obtain ⟨M, hM, hMval⟩ := (isGreatest_re_trace_tracelessKyFanDualBall A k).1
    have hM' := (mem_tracelessKyFanDualBall_iff).mp hM
    let N : Matrix (Fin n) (Fin n) ℂ :=
      ((star V₀ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * M * U₀.1
    have hN_mem : N ∈ kyFanDualBall n k := by
      have hMb := (mem_kyFanDualBall_iff).mp hM'.1
      refine (mem_kyFanDualBall_iff).mpr ⟨?_, ?_⟩ <;>
        (dsimp only [N]; rw [kyFanNorm_mul_unitary, kyFanNorm_unitary_mul])
      · exact hMb.1
      · exact hMb.2
    have hnorm_eq : discrepancyNorm A k = ∑ i : Fin n, if (i : ℕ) < k then s i else 0 := by
      rw [← prefixSum_discrepancyValues A hk, hEq]; exact prefixSum_eq_sum_fin_ite s hk
    have hAM : (A * M).trace.re = ∑ i : Fin n, s i * (N i i).re := by
      have htr : (A * M).trace = (diagonal (fun i ↦ (s i : ℂ)) * N).trace := by
        calc (A * M).trace
            = ((U₀.1 * diagonal (fun i ↦ (s i : ℂ))) * (V₀.1ᴴ * M)).trace := by
              rw [hA₀]; simp only [Matrix.mul_assoc]
          _ = ((V₀.1ᴴ * M) * (U₀.1 * diagonal (fun i ↦ (s i : ℂ)))).trace := trace_mul_comm _ _
          _ = (N * diagonal (fun i ↦ (s i : ℂ))).trace := by
              simp [N, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
          _ = (diagonal (fun i ↦ (s i : ℂ)) * N).trace := trace_mul_comm _ _
      rw [htr, Matrix.trace, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [diagonal_mul]
    have hN_eq := eq_diagonal_indicator_of_mem_kyFanDualBall_of_strict_gap hs0 hs_anti hk hpos hgap
      hN_mem (by dsimp only at hMval; rw [← hAM, hMval, hnorm_eq])
    have hV₀u : V₀.1 * V₀.1ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self V₀
    have hU₀u : U₀.1 * U₀.1ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U₀
    have hM_rec : M = V₀.1 * N * U₀.1ᴴ := by
      simp only [N, Unitary.coe_star, star_eq_conjTranspose]
      calc M = (V₀.1 * V₀.1ᴴ) * M * (U₀.1 * U₀.1ᴴ) := by rw [hV₀u, hU₀u, one_mul, mul_one]
        _ = V₀.1 * (V₀.1ᴴ * M * U₀.1) * U₀.1ᴴ := by simp only [Matrix.mul_assoc]
    have htrWN : (W * N).trace = 0 := by
      have hcyc : (V₀.1 * N * U₀.1ᴴ).trace = (W * N).trace := by
        rw [trace_mul_comm, ← Matrix.mul_assoc]
      rw [← hcyc, ← hM_rec, hM'.2]
    rw [hN_eq] at htrWN; simpa [Matrix.trace, mul_diagonal] using htrWN
  have hlevel_zero (v : ℝ) (hv : 0 < v) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s i = v), W i i = 0 := by
    let S_lt := Finset.univ.filter (fun i : Fin n ↦ v < s i)
    let S_le := Finset.univ.filter (fun i : Fin n ↦ v ≤ s i)
    let S_eq := Finset.univ.filter (fun i : Fin n ↦ s i = v)
    have hS_lt := filter_eq_lt_card_of_downward (P := fun i ↦ v < s i)
      (fun i j hij hj ↦ lt_of_lt_of_le hj (hs_anti hij))
    have hS_le := filter_eq_lt_card_of_downward (P := fun i ↦ v ≤ s i)
      (fun i j hij hj ↦ le_trans hj (hs_anti hij))
    have hk1 : S_lt.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hk2 : S_le.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hmem_lt (i : Fin n) : (i : ℕ) < S_lt.card ↔ v < s i := by
      simpa only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] using
        (Finset.ext_iff.mp hS_lt i).symm
    have hmem_le (i : Fin n) : (i : ℕ) < S_le.card ↔ v ≤ s i := by
      simpa only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] using
        (Finset.ext_iff.mp hS_le i).symm
    have hz1 := hprefix_zero S_lt.card hk1 (fun i hi ↦ hv.trans ((hmem_lt i).mp hi))
      (fun i j hi hj ↦ lt_of_le_of_lt
        (not_lt.mp fun hvj ↦ Nat.not_lt.mpr hj ((hmem_lt j).mpr hvj)) ((hmem_lt i).mp hi))
    have hz2 := hprefix_zero S_le.card hk2 (fun i hi ↦ hv.trans_le ((hmem_le i).mp hi))
      (fun i j hi hj ↦ lt_of_lt_of_le
        (not_le.mp fun hvj ↦ Nat.not_lt.mpr hj ((hmem_le j).mpr hvj)) ((hmem_le i).mp hi))
    have hsum1 : ∑ i ∈ S_lt, W i i = 0 := by
      dsimp only [S_lt]; rw [hS_lt, Finset.sum_filter]; exact hz1
    have hsum2 : ∑ i ∈ S_le, W i i = 0 := by
      dsimp only [S_le]; rw [hS_le, Finset.sum_filter]; exact hz2
    have hunion : S_le = S_lt ∪ S_eq := by
      ext i; simp only [S_le, S_lt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    have hdisj : Disjoint S_lt S_eq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2
    rw [hunion, Finset.sum_union hdisj, hsum1, zero_add] at hsum2; exact hsum2
  let I (v : ℝ) := {i : Fin n // s i = v}
  let eqv (v : ℝ) : I v ≃ Fin (Fintype.card (I v)) := Fintype.equivFin (I v)
  let Wsub (v : ℝ) : Matrix (Fin (Fintype.card (I v))) (Fin (Fintype.card (I v))) ℂ :=
    Matrix.of fun a b ↦ W ((eqv v).symm a).1 ((eqv v).symm b).1
  have hWsub_tr (v : ℝ) (hv : 0 < v) : (Wsub v).trace = 0 := by
    simp only [Wsub, Matrix.trace, diag_apply, Matrix.of_apply]
    rw [(eqv v).symm.sum_comp (fun x : I v ↦ W x.1 x.1)]
    rw [sum_subtype_eq_sum_ite (fun i ↦ s i = v) _ (fun i ↦ W i i) (fun _ ↦ rfl),
      ← Finset.sum_filter, hlevel_zero v hv]
  let Qsub (v : ℝ) : unitaryGroup (Fin (Fintype.card (I v))) ℂ :=
    if hv : 0 < v then Classical.choose (exists_unitary_conj_diag_eq_zero (hWsub_tr v hv)) else 1
  have hQsub_zero (v : ℝ) (hv : 0 < v) (a : Fin (Fintype.card (I v))) :
      ((Qsub v).1ᴴ * Wsub v * (Qsub v).1) a a = 0 := by
    dsimp only [Qsub]; simp only [hv, ↓reduceDIte]
    exact Classical.choose_spec (exists_unitary_conj_diag_eq_zero (hWsub_tr v hv)) a
  let Qmat : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦
      if h : s i = s j then (Qsub (s i)).1 (eqv (s i) ⟨i, rfl⟩) (eqv (s i) ⟨j, h.symm⟩) else 0
  have hQentry {v : ℝ} {k j : Fin n} (hk : s k = v) (hj : s j = v) :
      Qmat k j = (Qsub v).1 (eqv v ⟨k, hk⟩) (eqv v ⟨j, hj⟩) := by
    subst hk; simp [Qmat, hj]
  have hQmat_unit : Qmat ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij_s : s i = s j
    · let v := s i
      have hsum_I : ∑ k : Fin n, (Qmatᴴ) i k * Qmat k j =
          ∑ x : I v, star ((Qsub v).1 (eqv v x) (eqv v ⟨i, rfl⟩)) *
            (Qsub v).1 (eqv v x) (eqv v ⟨j, hij_s.symm⟩) := by
        rw [sum_subtype_eq_sum_ite (fun k ↦ s k = v) _ (fun k ↦ (Qmatᴴ) i k * Qmat k j)
          (fun x ↦ by
            rw [conjTranspose_apply, hQentry x.2 (rfl : s i = v), hQentry x.2 hij_s.symm])]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hkv
        · rfl
        · have hne : s k ≠ s i := hkv
          simp [Qmat, hne]
      rw [hsum_I, ← (eqv v).symm.sum_comp]
      simp only [Equiv.apply_symm_apply]
      have hQu : (Qsub v).1ᴴ * (Qsub v).1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self (Qsub v)
      have h := congr_fun (congr_fun hQu (eqv v ⟨i, rfl⟩)) (eqv v ⟨j, hij_s.symm⟩)
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
        (eqv v).injective.eq_iff] at h
      convert h; simp [I]
    · have hij : i ≠ j := fun h ↦ hij_s (h ▸ rfl)
      simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [conjTranspose_apply]
      by_cases hki : s k = s i
      · simp [Qmat, show s k ≠ s j from fun h ↦ hij_s (hki.symm.trans h)]
      · simp [Qmat, hki]
  let Q : unitaryGroup (Fin n) ℂ := ⟨Qmat, hQmat_unit⟩
  have hQ_comm : Q.1 * diagonal (fun i ↦ (s i : ℂ)) = diagonal (fun i ↦ (s i : ℂ)) * Q.1 := by
    ext i j; simp only [Q, Qmat, mul_diagonal, diagonal_mul, Matrix.of_apply]
    split_ifs with h
    · have hsij : (s j : ℂ) = (s i : ℂ) := congrArg Complex.ofReal h.symm
      rw [hsij, mul_comm]
    · simp
  refine ⟨U₀ * Q, V₀ * Q, ?_, fun i hsi ↦ ?_⟩
  · have hQQ : Q.1 * Q.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
    change A = (U₀ * Q).1 * diagonal (fun i ↦ (s i : ℂ)) * (V₀ * Q).1ᴴ
    calc A = U₀.1 * diagonal (fun i ↦ (s i : ℂ)) * (Q.1 * Q.1ᴴ) * V₀.1ᴴ := by
          rw [hQQ, mul_one, ← hA₀]
      _ = U₀.1 * (diagonal (fun i ↦ (s i : ℂ)) * Q.1) * Q.1ᴴ * V₀.1ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U₀.1 * (Q.1 * diagonal (fun i ↦ (s i : ℂ))) * Q.1ᴴ * V₀.1ᴴ := by rw [← hQ_comm]
      _ = (U₀ * Q).1 * diagonal (fun i ↦ (s i : ℂ)) * (V₀ * Q).1ᴴ := by
          simp [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
  · have hi_pos : 0 < s i := lt_of_le_of_ne (hs0 i) (Ne.symm hsi)
    have hassoc : ((U₀ * Q).1ᴴ * (V₀ * Q).1) i i = (Q.1ᴴ * W * Q.1) i i := by
      simp [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc, W]
    rw [hassoc]
    let v := s i
    change (∑ l : Fin n, (∑ k : Fin n, star (Qmat k i) * W k l) * Qmat l i) = 0
    have houter : ∑ l : Fin n, (∑ k : Fin n, star (Qmat k i) * W k l) * Qmat l i =
        ∑ y : I v, (∑ x : I v,
          star ((Qsub v).1 (eqv v x) (eqv v ⟨i, rfl⟩)) * W x.1 y.1) *
            (Qsub v).1 (eqv v y) (eqv v ⟨i, rfl⟩) := by
      rw [sum_subtype_eq_sum_ite (fun l ↦ s l = v) _
        (fun l ↦ (∑ k : Fin n, star (Qmat k i) * W k l) * Qmat l i) (fun y ↦ ?_)]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs with hlv
        · rfl
        · have hne : s l ≠ s i := hlv; simp [Qmat, hne]
      · rw [hQentry y.2 (rfl : s i = v)]; congr 1
        rw [sum_subtype_eq_sum_ite (fun k ↦ s k = v) _
          (fun k ↦ star (Qmat k i) * W k y.1)
          (fun x ↦ by rw [hQentry x.2 (rfl : s i = v)])]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hkv
        · rfl
        · have hne : s k ≠ s i := hkv; simp [Qmat, hne]
    rw [houter, ← (eqv v).symm.sum_comp]
    have hinner (b : Fin (Fintype.card (I v))) :
        (∑ x : I v, star ((Qsub v).1 (eqv v x) (eqv v ⟨i, rfl⟩)) * W x.1 ((eqv v).symm b).1) =
        ∑ a : Fin (Fintype.card (I v)),
          star ((Qsub v).1 a (eqv v ⟨i, rfl⟩)) * Wsub v a b := by
      rw [← (eqv v).symm.sum_comp]; simp [Wsub]
    simp_rw [Equiv.apply_symm_apply, hinner]
    simpa [Matrix.mul_apply, conjTranspose_apply] using hQsub_zero v hi_pos (eqv v ⟨i, rfl⟩)

/-- Full-rank singular-value equality characterization: when $A \in M_n(\mathbb{C})$ is invertible
(`IsUnit A`), $\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A)$ if and only if $A$ has a singular
value decomposition $A = U \mathrm{diag}(\boldsymbol{\sigma}(A)) V^*$ with
$\mathrm{diag}(U^* V) = 0$ on all indices. -/
theorem discrepancyValues_eq_singularValuesVec_iff_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) :
    discrepancyValues A = singularValuesVec A ↔
      ∃ U V : unitaryGroup (Fin n) ℂ,
        A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (singularValuesVec A i : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
        ∀ i : Fin n,
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ)) i i = 0 := by
  have hs_ne (i : Fin n) : singularValuesVec A i ≠ 0 := by
    obtain ⟨U, V, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary A
    have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    rw [hSVD, det_mul, det_mul, det_diagonal] at hdet
    have hprod : ∏ j : Fin n, ((toEuclideanLin A).singularValues j : ℂ) ≠ 0 := fun hp ↦
      hdet (by simp [hp])
    have hi_ne : ((toEuclideanLin A).singularValues i : ℂ) ≠ 0 := fun hi0 ↦
      hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
    rw [singularValuesVec_apply]; exact Complex.ofReal_ne_zero.mp hi_ne
  rw [discrepancyValues_eq_singularValuesVec_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ ⟨fun h ↦ h (hs_ne i), fun h _ ↦ h⟩

/-- Counterexample for singular matrices: $A = \mathrm{diag}(1, -1, 0) \in M_3(\mathbb{C})$
satisfies $\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A) = (1, 1, 0)$, yet every SVD
$A = U \mathrm{diag}(\boldsymbol{\sigma}(A)) V^*$ with $U, V \in \mathbf{U}(3)$ has
$|(U^* V)_{2,2}| = 1 \ne 0$. -/
theorem not_exists_svd_all_diag_zero_diag_one_neg_one_zero :
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, 0]
    discrepancyValues A = singularValuesVec A ∧
      singularValuesVec A = ![1, 1, 0] ∧
      ∀ U V : unitaryGroup (Fin 3) ℂ,
        A = (U : Matrix (Fin 3) (Fin 3) ℂ) * diagonal (fun i ↦ (singularValuesVec A i : ℂ)) *
          (V : Matrix (Fin 3) (Fin 3) ℂ)ᴴ →
        ‖((U : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * (V : Matrix (Fin 3) (Fin 3) ℂ)) 2 2‖ = 1 := by
  intro A
  have hAh : A.IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hanti_eig : Antitone ![(1 : ℝ), 0, -1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hchar : A.charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (![(1 : ℝ), 0, -1] i : ℂ)) := by
    rw [charpoly_diagonal, Fin.prod_univ_three, Fin.prod_univ_three]; simp; ring
  have heig := eigenvalues₀_eq_of_charpoly_prod hAh hanti_eig hchar
  have hdisc : discrepancyValues A = ![1, 1, 0] := by
    ext i; rw [discrepancyValues_of_isHermitian hAh i]
    fin_cases i
    · have h0 := heig 0; have h2 := heig 2
      simp only [Fin.val_zero, Fin.val_two] at h0 h2
      change (hAh.eigenvalues₀ ⟨0, _⟩ - hAh.eigenvalues₀ ⟨2, _⟩) / 2 = 1
      rw [h0, h2]; norm_num
    · have h0 := heig 0; have h2 := heig 2
      simp only [Fin.val_zero, Fin.val_two] at h0 h2
      change (hAh.eigenvalues₀ ⟨0, _⟩ - hAh.eigenvalues₀ ⟨2, _⟩) / 2 = 1
      rw [h0, h2]; norm_num
    · simp
  let W0 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, 1]
  have hW0 : W0 ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hanti_sv : Antitone ![(1 : ℝ), 1, 0] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hA_svd0 : A = (1 : unitaryGroup (Fin 3) ℂ).1 *
      diagonal (fun i : Fin 3 ↦ (![(1 : ℝ), 1, 0] i : ℂ)) * (⟨W0, hW0⟩ : unitaryGroup _ _).1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, W0]
  have hsv : singularValuesVec A = ![1, 1, 0] := by
    ext i; rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A ![1, 1, 0]
      (fun j ↦ by fin_cases j <;> norm_num) hanti_sv 1 ⟨W0, hW0⟩ hA_svd0 i
  have hcol_unit {W₁ W₂ : unitaryGroup (Fin 3) ℂ}
      (hAW : A * W₂.1 = W₁.1 * diagonal (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ))) :
      W₁.1 0 2 = 0 ∧ W₁.1 1 2 = 0 ∧ ‖W₁.1 2 2‖ = 1 := by
    have h20 : W₁.1 2 0 = 0 := by
      simpa [A, Matrix.mul_apply, Fin.sum_univ_three] using (congr_fun (congr_fun hAW 2) 0).symm
    have h21 : W₁.1 2 1 = 0 := by
      simpa [A, Matrix.mul_apply, Fin.sum_univ_three] using (congr_fun (congr_fun hAW 2) 1).symm
    have hrow : ‖W₁.1 2 2‖ ^ 2 = 1 := by
      have hWW' : W₁.1 * W₁.1ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self W₁
      have h := congrArg Complex.re (congr_fun (congr_fun hWW' 2) 2)
      simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, h20, h21,
        Matrix.one_apply, ↓reduceIte, Complex.one_re, RCLike.star_def, mul_comm (W₁.1 2 2),
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, map_zero, zero_mul, zero_add,
        Complex.ofReal_re] at h
      exact h
    have hcol : ‖W₁.1 0 2‖ ^ 2 + ‖W₁.1 1 2‖ ^ 2 + ‖W₁.1 2 2‖ ^ 2 = 1 := by
      have hWW : W₁.1ᴴ * W₁.1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self W₁
      have h := congrArg Complex.re (congr_fun (congr_fun hWW 2) 2)
      simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three, Matrix.one_apply,
        ↓reduceIte, Complex.one_re, Complex.add_re, RCLike.star_def,
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
      exact h
    exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖W₁.1 0 2‖, sq_nonneg ‖W₁.1 1 2‖]),
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖W₁.1 0 2‖, sq_nonneg ‖W₁.1 1 2‖]),
      by nlinarith [norm_nonneg (W₁.1 2 2)]⟩
  refine ⟨hdisc.trans hsv.symm, hsv, fun U V hUV ↦ ?_⟩
  rw [hsv] at hUV
  have hVu : V.1ᴴ * V.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hUu : U.1ᴴ * U.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hAV : A * V.1 = U.1 * diagonal (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ)) := by
    calc A * V.1 = U.1 * diagonal (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ)) *
          (V.1ᴴ * V.1) := by rw [hUV]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVu, mul_one]
  have hAU : A * U.1 = V.1 * diagonal (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ)) := by
    have h1 : A = V.1 * diagonal (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ)) * U.1ᴴ := by
      have hc := congrArg conjTranspose hUV
      rw [hAh.eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        diagonal_conjTranspose] at hc
      have hds : star (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ)) =
          fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ) := by
        ext i; simp [RCLike.star_def, Complex.conj_ofReal]
      rw [hds, ← Matrix.mul_assoc] at hc; exact hc
    calc A * U.1 = V.1 * diagonal (fun i : Fin 3 ↦ ((![1, 1, (0 : ℝ)] i : ℝ) : ℂ)) *
          (U.1ᴴ * U.1) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUu, mul_one]
  obtain ⟨hU02, hU12, hU22⟩ := hcol_unit hAV
  obtain ⟨_, _, hV22⟩ := hcol_unit hAU
  have hprod22 : (U.1ᴴ * V.1) 2 2 = star (U.1 2 2) * V.1 2 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, hU02, hU12]
  rw [hprod22, norm_mul, norm_star, hU22, hV22, mul_one]

/-- Shifted orthogonal nilpotent rank-one expansion (`properties.tex`, Remark 4.8, lines
207--209): if $x, y$ are orthonormal bases of $\mathbb{C}^n$ satisfying
$\langle x_i, y_i \rangle = 0$ for all $i$, and $\delta \ge 0$ is antitone, then
$A = \sum_i \delta_i y_i x_i^* + \alpha I_n$ has `discrepancyValues A = δ`. -/
theorem discrepancyValues_sum_smul_rankOne_add_smul {δ : Fin n → ℝ} (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ_anti : Antitone δ) {x y : Fin n → EuclideanSpace ℂ (Fin n)} (hx : Orthonormal ℂ x)
    (hy : Orthonormal ℂ y) (hxy : ∀ i : Fin n, inner ℂ (x i) (y i) = 0) (α : ℂ) :
    discrepancyValues
      ((∑ i : Fin n, (δ i : ℂ) • Matrix.of fun r s ↦ (y i).ofLp r * star ((x i).ofLp s)) +
        α • 1) = δ := by
  let Umat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r i ↦ (y i).ofLp r
  let Vmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun s i ↦ (x i).ofLp s
  have hU : Umat ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; simp only [Umat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using orthonormal_iff_ite.mp hy i j
  have hV : Vmat ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; simp only [Vmat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using orthonormal_iff_ite.mp hx i j
  have hsum : (∑ i : Fin n, (δ i : ℂ) • Matrix.of fun r s ↦ (y i).ofLp r * star ((x i).ofLp s)) =
      (⟨Umat, hU⟩ : unitaryGroup (Fin n) ℂ).1 * diagonal (fun i ↦ (δ i : ℂ)) *
        (⟨Vmat, hV⟩ : unitaryGroup (Fin n) ℂ).1ᴴ := by
    ext r s; rw [Matrix.sum_apply, Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, Umat, Vmat, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiag : ∀ i : Fin n, δ i ≠ 0 → (Umatᴴ * Vmat) i i = 0 := fun i _ ↦ by
    have h1 : (Umatᴴ * Vmat) i i = inner ℂ (y i) (x i) := by
      simp [Umat, Vmat, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply, RCLike.inner_apply,
        mul_comm]
    rw [h1, ← inner_conj_symm, hxy i, map_zero]
  rw [discrepancyValues_add_smul_one]
  exact (discrepancyValues_eq_singularValuesVec_of_svd_diag_zero hδ0 hδ_anti hsum hdiag).1

/-- Corollary 4.8 (`\label{corrDelta10}`, `properties.tex`, lines 210--216): if
$U, V \in \mathbf{U}(n)$ satisfy $\mathrm{tr}(U^* V) = 0$, then every scalar shift
$U V^* + \alpha I_n$ has all discrepancy values equal to $1$. -/
theorem discrepancyValues_unitary_mul_conjTranspose_add_smul {U V : unitaryGroup (Fin n) ℂ}
    (htr : ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (V : Matrix (Fin n) (Fin n) ℂ)).trace = 0)
    (α : ℂ) :
    discrepancyValues
      ((U : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ + α • 1) =
      fun _ ↦ 1 := by
  obtain ⟨Q, hQ⟩ := exists_unitary_conj_diag_eq_zero htr
  have hQQ : Q.1 * Q.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self Q
  have hfac : U.1 * V.1ᴴ = (U * Q).1 * diagonal (fun _ : Fin n ↦ ((1 : ℝ) : ℂ)) * (V * Q).1ᴴ := by
    simp only [Submonoid.coe_mul, conjTranspose_mul, Complex.ofReal_one, diagonal_one, mul_one]
    calc U.1 * V.1ᴴ = U.1 * (Q.1 * Q.1ᴴ) * V.1ᴴ := by rw [hQQ, mul_one]
      _ = U.1 * Q.1 * (Q.1ᴴ * V.1ᴴ) := by simp only [Matrix.mul_assoc]
  have hdiag : ∀ i : Fin n, (1 : ℝ) ≠ 0 → ((U * Q).1ᴴ * (V * Q).1) i i = 0 := fun i _ ↦ by
    simpa [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc] using hQ i
  rw [discrepancyValues_add_smul_one]
  exact (discrepancyValues_eq_singularValuesVec_of_svd_diag_zero
    (fun _ ↦ zero_le_one) antitone_const hfac hdiag).1

/-- Repaired Corollary 4.9 (`properties.tex`, lines 217--219): if $A \in M_n(\mathbb{C})$ has
nonzero entries only on the non-central antidiagonal ($j = i.\mathrm{rev}$ with
$i \ne i.\mathrm{rev}$) and $B = Q A Q^*$ ($Q \in \mathbf{U}(n)$), then both `discrepancyValues B`
and `singularValuesVec B` equal the nonincreasing rearrangement of `‖A i i.rev‖`. -/
theorem discrepancyValues_unitary_conj_antidiagonal {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, j ≠ i.rev ∨ i = i.rev → A i j = 0) (Q : unitaryGroup (Fin n) ℂ) :
    let B := (Q : Matrix (Fin n) (Fin n) ℂ) * A * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ
    discrepancyValues B = singularValuesVec B ∧
      singularValuesVec B =
        (fun i : Fin n ↦ ‖A i i.rev‖) ∘ Tuple.sortDesc (fun i : Fin n ↦ ‖A i i.rev‖) := by
  intro B
  let a : Fin n → ℝ := fun i ↦ ‖A i i.rev‖
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc a
  let d' : Fin n → ℝ := a ∘ σ
  have hd'_anti : Antitone d' := Tuple.antitone_sortDesc a
  have hd'_nn : ∀ i, 0 ≤ d' i := fun _ ↦ norm_nonneg _
  have hAJ : A = diagonal (fun i ↦ A i i.rev) * exchangeMatrix n ℂ := by
    ext i j; rw [diagonal_mul, exchangeMatrix_apply]
    split_ifs with hj
    · subst hj; rw [mul_one]
    · rw [mul_zero, hA i j (Or.inl fun h ↦ hj h)]
  let P := permUnitary σ
  let Φ : Matrix (Fin n) (Fin n) ℂ := diagonal fun j ↦ unitPhaseC (A (σ j) (σ j).rev)
  have hΦU : Φ ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    dsimp only [Φ]; rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j; simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply]
    split_ifs with hij <;> [exact hij ▸ star_unitPhaseC_mul_self _; rfl]
  let U : unitaryGroup (Fin n) ℂ := P
  let V : unitaryGroup (Fin n) ℂ :=
    ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩ * P * star ⟨Φ, hΦU⟩
  have hDfac : diagonal (fun i ↦ A i i.rev) = P.1 * diagonal (fun j ↦ (d' j : ℂ)) * (Φ * P.1ᴴ) := by
    ext i j
    have hmul1 : (P.1 * diagonal fun j ↦ (d' j : ℂ)) i (σ.symm i) = (‖A i i.rev‖ : ℂ) := by
      simp [P, permUnitary_apply, mul_diagonal, d', a]
    have hmul2 (r : Fin n) (hr : r ≠ σ.symm i) : (P.1 * diagonal fun j ↦ (d' j : ℂ)) i r = 0 := by
      simp [P, permUnitary_apply, mul_diagonal,
        show i ≠ σ r from fun h ↦ hr (by rw [h, Equiv.symm_apply_apply])]
    change diagonal (fun i ↦ A i i.rev) i j =
      ∑ r : Fin n, (P.1 * diagonal fun j ↦ (d' j : ℂ)) i r * (Φ * P.1ᴴ) r j
    rw [Finset.sum_eq_single (σ.symm i) (fun r _ hr ↦ by rw [hmul2 r hr, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), hmul1]
    simp only [Φ, P, permUnitary_apply, diagonal_mul, conjTranspose_apply,
      Equiv.apply_symm_apply, diagonal_apply]
    by_cases hij : i = j <;> [simp [hij, norm_mul_unitPhaseC]; simp [hij, Ne.symm hij]]
  have hA_svd : A = U.1 * diagonal (fun j ↦ (d' j : ℂ)) * V.1ᴴ := by
    rw [hAJ, hDfac]
    simp [U, V, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      exchangeMatrix_conjTranspose, Matrix.mul_assoc]
  have hUV_diag (j : Fin n) (hj : d' j ≠ 0) : (U.1ᴴ * V.1) j j = 0 := by
    have hne_rev : σ j ≠ (σ j).rev := fun hrev ↦
      hj (by simp [d', a, hA (σ j) (σ j).rev (Or.inr hrev)])
    have hJP : (P.1ᴴ * exchangeMatrix n ℂ * P.1) j j = 0 := by
      simp only [P, permUnitary_apply, Matrix.mul_apply, conjTranspose_apply,
        exchangeMatrix_apply]
      rw [Finset.sum_eq_single (σ j)]
      · rw [Finset.sum_eq_single (σ j)]
        · simp [hne_rev]
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hassoc : (U.1ᴴ * V.1) j j = ((P.1ᴴ * exchangeMatrix n ℂ * P.1) * Φᴴ) j j := by
      simp [U, V, Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [hassoc]; dsimp only [Φ]; rw [diagonal_conjTranspose, mul_diagonal, hJP, zero_mul]
  obtain ⟨hdiscA, hdiscA_sv⟩ :=
    discrepancyValues_eq_singularValuesVec_of_svd_diag_zero hd'_nn hd'_anti hA_svd hUV_diag
  have hsvB : singularValuesVec B = singularValuesVec A := by
    dsimp only [B]
    rw [show Q.1 * A * Q.1ᴴ = Q.1 * A * ((star Q : unitaryGroup (Fin n) ℂ) : Matrix _ _ ℂ) by
      simp [Unitary.coe_star, star_eq_conjTranspose],
      singularValuesVec_mul_unitary, singularValuesVec_unitary_mul]
  have hdiscB : discrepancyValues B = discrepancyValues A := discrepancyValues_unitary_conj Q A
  exact ⟨by rw [hdiscB, hsvB, hdiscA_sv], hsvB.trans (hdiscA_sv.symm.trans hdiscA)⟩

/-- Counterexample on odd dimension $n = 3$ (`properties.tex`, lines 217--219): `exchangeMatrix 3 ℂ`
is antidiagonal, yet its central $(1, 1)$ entry is $1 \ne 0$, giving
$\boldsymbol{\sigma}(J_3) = (1, 1, 1)$ while $\boldsymbol{\delta}(J_3) = (1, 1, 0) \ne
\boldsymbol{\sigma}(J_3)$. -/
theorem discrepancyValues_exchangeMatrix_three_ne_singularValuesVec :
    singularValuesVec (exchangeMatrix 3 ℂ) = ![1, 1, 1] ∧
      discrepancyValues (exchangeMatrix 3 ℂ) = ![1, 1, 0] ∧
      discrepancyValues (exchangeMatrix 3 ℂ) ≠ singularValuesVec (exchangeMatrix 3 ℂ) := by
  let J : Matrix (Fin 3) (Fin 3) ℂ := exchangeMatrix 3 ℂ
  have hJU : J ∈ unitaryGroup (Fin 3) ℂ := exchangeMatrix_mem_unitaryGroup 3 ℂ
  have hsv : singularValuesVec J = ![1, 1, 1] := by
    have h1 : singularValuesVec J = 1 := by
      rw [show J = (⟨J, hJU⟩ : unitaryGroup (Fin 3) ℂ).1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) by simp,
        singularValuesVec_unitary_mul, singularValuesVec_one]
    ext i; rw [h1]; fin_cases i <;> rfl
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp [c]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc2_sq : c ^ 2 = (1 / 2 : ℂ) := by rw [sq, hc2]
  let Um : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![c, 0, c], ![0, 1, 0], ![c, 0, -c]]
  have hUm_entry (i j : Fin 3) : Um i j =
      if i = 1 then if j = 1 then 1 else 0
      else if j = 1 then 0
      else if i = 2 ∧ j = 2 then -c else c := by
    fin_cases i <;> fin_cases j <;> rfl
  have hUmH : Umᴴ = Um := by
    ext i j; rw [conjTranspose_apply, hUm_entry, hUm_entry]
    fin_cases i <;> fin_cases j <;> (dsimp [c]; simp)
  have hUm : Um ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hUmH]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    simp_rw [hUm_entry]
    fin_cases i <;> fin_cases j <;> (dsimp; first | ring1 | (ring_nf; rw [hc2_sq]; norm_num))
  have hJ_conj : J = (⟨Um, hUm⟩ : unitaryGroup (Fin 3) ℂ).1 *
      diagonal (fun i : Fin 3 ↦ (![(1 : ℝ), 1, -1] i : ℂ)) *
      (⟨Um, hUm⟩ : unitaryGroup (Fin 3) ℂ).1ᴴ := by
    change J = Um * diagonal (fun i : Fin 3 ↦ (![(1 : ℝ), 1, -1] i : ℂ)) * Umᴴ
    rw [hUmH]
    ext i j
    change exchangeMatrix 3 ℂ i j = _
    rw [exchangeMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply, hUm_entry]
    fin_cases i <;> fin_cases j <;>
      (dsimp [Fin.rev]; push_cast; first | ring1 | (ring_nf; rw [hc2_sq]; norm_num))
  have hanti : Antitone ![(1 : ℝ), 1, -1] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hdisc : discrepancyValues J = ![1, 1, 0] := by
    rw [hJ_conj, discrepancyValues_unitary_conj]
    ext i; fin_cases i <;> (rw [discrepancyValues_diagonal_of_antitone hanti]; norm_num)
  refine ⟨hsv, hdisc, fun h ↦ ?_⟩
  have h2 := congr_fun h 2; rw [hdisc, hsv] at h2; norm_num at h2

/-- The real $2m \times 2m$ standard symplectic matrix $J_{2m} = \begin{pmatrix} 0 & I_m \\
-I_m & 0 \end{pmatrix}$ indexed by `Fin (2 * m)`. -/
def hamiltonianJReal (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm))
    (finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm))
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 1 (-1) 0)

theorem hamiltonianJReal_def (m : ℕ) :
    hamiltonianJReal m =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm))
        (finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm))
        (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 1 (-1) 0) := by rfl

/-- The complex $2m \times 2m$ standard symplectic matrix $J_{2m} \in M_{2m}(\mathbb{C})$. -/
def hamiltonianJ (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  (hamiltonianJReal m).map Complex.ofReal

theorem hamiltonianJ_def (m : ℕ) :
    hamiltonianJ m = (hamiltonianJReal m).map Complex.ofReal := by rfl

@[simp] theorem hamiltonianJReal_transpose (m : ℕ) :
    (hamiltonianJReal m)ᵀ = -hamiltonianJReal m := by
  let e := finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)
  let Z : Matrix (Fin m) (Fin m) ℝ := 0
  let I : Matrix (Fin m) (Fin m) ℝ := 1
  have hfb : (Matrix.fromBlocks Z I (-I) Z)ᵀ = -Matrix.fromBlocks Z I (-I) Z := by
    rw [fromBlocks_transpose, fromBlocks_neg]; simp [Z, I]
  change (Matrix.reindex e e _)ᵀ = -Matrix.reindex e e _
  ext i j; simp only [transpose_apply, reindex_apply, submatrix_apply]
  exact congr_fun (congr_fun hfb (e.symm i)) (e.symm j)

@[simp] theorem hamiltonianJReal_mul_self (m : ℕ) :
    hamiltonianJReal m * hamiltonianJReal m = -1 := by
  let e := finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)
  let Z : Matrix (Fin m) (Fin m) ℝ := 0
  let I : Matrix (Fin m) (Fin m) ℝ := 1
  have hfb : Matrix.fromBlocks Z I (-I) Z * Matrix.fromBlocks Z I (-I) Z = -1 := by
    rw [fromBlocks_multiply]
    ext a b; rcases a with a | a <;> rcases b with b | b <;> simp [Z, I, Matrix.one_apply]
  change (Matrix.fromBlocks Z I (-I) Z).submatrix e.symm e.symm *
    (Matrix.fromBlocks Z I (-I) Z).submatrix e.symm e.symm = -1
  rw [submatrix_mul_equiv _ _ e.symm e.symm e.symm, hfb]
  ext i j; simp [Matrix.one_apply, e.symm.injective.eq_iff]

@[simp] theorem hamiltonianJ_transpose (m : ℕ) :
    (hamiltonianJ m)ᵀ = -hamiltonianJ m := by
  ext i j
  have h := congr_fun (congr_fun (hamiltonianJReal_transpose m) i) j
  simpa [hamiltonianJ_def, transpose_apply] using congrArg (Complex.ofReal : ℝ → ℂ) h

@[simp] theorem hamiltonianJ_conjTranspose (m : ℕ) :
    (hamiltonianJ m)ᴴ = -hamiltonianJ m := by
  ext i j
  have h := congr_fun (congr_fun (hamiltonianJ_transpose m) i) j
  simpa [hamiltonianJ_def, conjTranspose_apply, transpose_apply, Complex.conj_ofReal] using h

@[simp] theorem hamiltonianJ_mul_self (m : ℕ) :
    hamiltonianJ m * hamiltonianJ m = -1 := by
  rw [hamiltonianJ_def, ← map_ofReal_mul, hamiltonianJReal_mul_self]
  ext i j; simp [Matrix.one_apply, apply_ite]

/-- `hamiltonianJ m` belongs to the unitary group $\mathbf{U}(2m)$. -/
theorem hamiltonianJ_mem_unitaryGroup (m : ℕ) :
    hamiltonianJ m ∈ unitaryGroup (Fin (2 * m)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hamiltonianJ_conjTranspose, neg_mul,
    hamiltonianJ_mul_self, neg_neg]

/-- A real $2m \times 2m$ matrix $H$ is **real Hamiltonian** if $J_{2m} H$ is symmetric. -/
def IsRealHamiltonian {m : ℕ} (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Prop :=
  (hamiltonianJReal m * H).IsSymm

theorem isRealHamiltonian_def {m : ℕ} (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    IsRealHamiltonian H ↔ (hamiltonianJReal m * H).IsSymm := by
  rfl

@[simp, grind =] theorem isRealHamiltonian_iff {m : ℕ}
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    IsRealHamiltonian H ↔ (hamiltonianJReal m * H).IsSymm := by
  rfl

/-- A complex $2m \times 2m$ matrix $H$ is **Hamiltonian** (`properties.tex`, lines 228--230) if
$J_{2m} H$ is complex symmetric: $(J_{2m} H)^\top = J_{2m} H$. -/
def IsHamiltonian {m : ℕ} (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : Prop :=
  (hamiltonianJ m * H).IsSymm

theorem isHamiltonian_def {m : ℕ} (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    IsHamiltonian H ↔ (hamiltonianJ m * H).IsSymm := by
  rfl

@[simp, grind =] theorem isHamiltonian_iff {m : ℕ}
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    IsHamiltonian H ↔ (hamiltonianJ m * H).IsSymm := by
  rfl

/-- Complexification of any real Hamiltonian matrix is a complex Hamiltonian matrix. -/
theorem IsRealHamiltonian.isHamiltonian {m : ℕ}
    {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hH : IsRealHamiltonian H) :
    IsHamiltonian (H.map Complex.ofReal) := by
  rw [isHamiltonian_iff, hamiltonianJ_def, ← map_ofReal_mul]
  exact ((isRealHamiltonian_iff H).mp hH).map Complex.ofReal

/-- **Proposition 4.10** (`properties.tex`, lines 221--231): for every complex $2m \times 2m$
Hamiltonian matrix $H$, `discrepancyValues H = singularValuesVec H`. -/
theorem discrepancyValues_eq_singularValuesVec_of_isHamiltonian {m : ℕ}
    {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hH : IsHamiltonian H) :
    discrepancyValues H = singularValuesVec H := by
  let S : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := -(hamiltonianJ m * H)
  have hS_symm : S.IsSymm := ((isHamiltonian_iff H).mp hH).neg
  have hHS : H = hamiltonianJ m * S := by
    dsimp only [S]
    rw [mul_neg, ← Matrix.mul_assoc, hamiltonianJ_mul_self, neg_mul, one_mul, neg_neg]
  obtain ⟨Q₀, d, hd_mono, hd0, hS_fac⟩ :=
    hS_symm.exists_unitaryGroup_mul_diagonal_mul_transpose_monotone
  let E : unitaryGroup (Fin (2 * m)) ℂ :=
    ⟨exchangeMatrix (2 * m) ℂ, exchangeMatrix_mem_unitaryGroup (2 * m) ℂ⟩
  let Q : unitaryGroup (Fin (2 * m)) ℂ := Q₀ * E
  let s : Fin (2 * m) → ℝ := fun i ↦ d i.rev
  have hs0 : ∀ i, 0 ≤ s i := fun i ↦ hd0 i.rev
  have hs_anti : Antitone s := fun _ _ hij ↦ hd_mono (Fin.rev_le_rev.mpr hij)
  have hE_tr : (E : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᵀ =
      (E : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) := by
    ext i j
    simp only [E, transpose_apply, exchangeMatrix_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.rev_eq_iff.mp h1.symm) h2
    · exact absurd (Fin.rev_eq_iff.mpr h2).symm h1
    · rfl
  have hS_svd : S = (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) *
      diagonal (fun i ↦ (s i : ℂ)) * (Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᵀ := by
    have hD_rev :
        (E : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) * diagonal (fun i ↦ (s i : ℂ)) *
          (E : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) =
          diagonal (fun i ↦ (d i : ℂ)) := by
      rw [exchangeMatrix_mul_diagonal_mul_exchangeMatrix]
      ext i j
      simp [diagonal_apply, s]
    calc S = Q₀.1 * diagonal (fun i ↦ (d i : ℂ)) * Q₀.1ᵀ := hS_fac
      _ = Q₀.1 * (E.1 * diagonal (fun i ↦ (s i : ℂ)) * E.1) * Q₀.1ᵀ := by rw [hD_rev]
      _ = (Q₀.1 * E.1) * diagonal (fun i ↦ (s i : ℂ)) * (E.1ᵀ * Q₀.1ᵀ) := by
          rw [hE_tr]; simp only [Matrix.mul_assoc]
      _ = Q.1 * diagonal (fun i ↦ (s i : ℂ)) * Q.1ᵀ := by
          simp only [Q, Submonoid.coe_mul, transpose_mul]
  let U : unitaryGroup (Fin (2 * m)) ℂ :=
    ⟨hamiltonianJ m, hamiltonianJ_mem_unitaryGroup m⟩ * Q
  let Vmat : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Q.1.map star
  have hVmat_conj : Vmatᴴ = Q.1ᵀ := by
    ext i j; simp [Vmat, conjTranspose_apply]
  have hVmat_tr : Vmatᵀ = Q.1ᴴ := by
    ext i j; simp [Vmat, transpose_apply, conjTranspose_apply]
  have hV_unit : Vmat ∈ unitaryGroup (Fin (2 * m)) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hVmat_conj]
    have hQQ : Q.1ᴴ * Q.1 = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
    have h1 := congrArg Matrix.transpose hQQ
    rwa [transpose_mul, transpose_one, conjTranspose_transpose] at h1
  let V : unitaryGroup (Fin (2 * m)) ℂ := ⟨Vmat, hV_unit⟩
  have hH_svd : H = (U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) *
      diagonal (fun i ↦ (s i : ℂ)) * (V : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ := by
    calc H = hamiltonianJ m * S := hHS
      _ = hamiltonianJ m * (Q.1 * diagonal (fun i ↦ (s i : ℂ)) * Q.1ᵀ) := by rw [hS_svd]
      _ = U.1 * diagonal (fun i ↦ (s i : ℂ)) * V.1ᴴ := by
          change _ = _ * _ * Vmatᴴ
          rw [hVmat_conj]; simp only [U, Submonoid.coe_mul, Matrix.mul_assoc]
  have hUV_diag (i : Fin (2 * m)) :
      ((U : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)ᴴ *
        (V : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)) i i = 0 := by
    let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Vmatᵀ * hamiltonianJ m * Vmat
    have hM_skew : Mᵀ = -M := by
      dsimp only [M]
      simp [transpose_mul, hamiltonianJ_transpose, Matrix.mul_assoc]
    have hM_diag : M i i = 0 := by
      have hii : M i i = -M i i := by
        simpa [transpose_apply] using congr_fun (congr_fun hM_skew i) i
      have h2 : (2 : ℂ) * M i i = 0 := by linear_combination hii
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hUV : U.1ᴴ * V.1 = -M := by
      change U.1ᴴ * Vmat = -M
      simp [U, M, hVmat_tr, conjTranspose_mul, hamiltonianJ_conjTranspose, Matrix.mul_assoc]
    rw [hUV, Matrix.neg_apply, hM_diag, neg_zero]
  exact (discrepancyValues_eq_singularValuesVec_of_svd_diag_zero hs0 hs_anti hH_svd
    (fun i _ ↦ hUV_diag i)).2

/-- **Proposition 4.10 (real case)** (`properties.tex`, lines 221--231): for every real
$2m \times 2m$ Hamiltonian matrix $H$, its complexification satisfies
`discrepancyValues (H.map Complex.ofReal) = singularValuesVec (H.map Complex.ofReal)`. -/
theorem discrepancyValues_eq_singularValuesVec_of_isRealHamiltonian {m : ℕ}
    {H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hH : IsRealHamiltonian H) :
    discrepancyValues (H.map Complex.ofReal) = singularValuesVec (H.map Complex.ofReal) :=
  discrepancyValues_eq_singularValuesVec_of_isHamiltonian hH.isHamiltonian

/-- **Source note (alternative Hermitian convention for Proposition 4.10)**
(`properties.tex`, lines 228--231): for any $m \ge 1$, $H = i I_{2m}$ satisfies
`(hamiltonianJ m * H).IsHermitian`, yet `singularValuesVec H = 1` while
`discrepancyValues H = 0 ≠ singularValuesVec H`, confirming that symmetry $(J_{2m} H)^\top =
J_{2m} H$ (`IsHamiltonian`) rather than Hermitianness $(J_{2m} H)^* = J_{2m} H$ is the exact
hypothesis. -/
theorem not_discrepancyValues_eq_singularValuesVec_of_isHermitian_hamiltonianJ_mul
    {m : ℕ} (hm : 1 ≤ m) :
    let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Complex.I • 1
    (hamiltonianJ m * H).IsHermitian ∧
      singularValuesVec H = 1 ∧
      discrepancyValues H = 0 ∧
      discrepancyValues H ≠ singularValuesVec H := by
  intro H
  have hHerm : (hamiltonianJ m * H).IsHermitian := by
    rw [IsHermitian]
    dsimp only [H]
    rw [mul_smul_comm, mul_one, conjTranspose_smul, hamiltonianJ_conjTranspose, RCLike.star_def,
      Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have hsv : singularValuesVec H = 1 := by
    dsimp only [H]
    rw [singularValuesVec_smul, singularValuesVec_one, Complex.norm_I, one_smul]
  have hdisc : discrepancyValues H = 0 := by
    dsimp only [H]
    rw [discrepancyValues_smul, discrepancyValues_one, smul_zero]
  refine ⟨hHerm, hsv, hdisc, fun h ↦ ?_⟩
  have h0 := congr_fun h ⟨0, by omega⟩
  rw [hdisc, hsv] at h0; norm_num at h0

/-- Counterexample to the normal-matrix claim following Proposition 4.10 (`properties.tex`, line
233): for any $m \ge 1$, $N = -J_{2m}$ is normal (`IsStarNormal N`), yet $J_{2m} N = I_{2m}$ has
`singularValuesVec = 1` while `discrepancyValues = 0`. -/
theorem discrepancyValues_hamiltonianJ_mul_normal_ne_singularValuesVec {m : ℕ} (hm : 1 ≤ m) :
    let N : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := -hamiltonianJ m
    IsStarNormal N ∧
      singularValuesVec (hamiltonianJ m * N) = 1 ∧
      discrepancyValues (hamiltonianJ m * N) = 0 ∧
      discrepancyValues (hamiltonianJ m * N) ≠ singularValuesVec (hamiltonianJ m * N) := by
  intro N
  have hnorm : IsStarNormal N :=
    ⟨by simp [N, star_eq_conjTranspose, hamiltonianJ_conjTranspose]⟩
  have hprod : hamiltonianJ m * N = 1 := by
    dsimp only [N]; rw [mul_neg, hamiltonianJ_mul_self, neg_neg]
  have hsv : singularValuesVec (hamiltonianJ m * N) = 1 := by rw [hprod, singularValuesVec_one]
  have hdisc : discrepancyValues (hamiltonianJ m * N) = 0 := by rw [hprod, discrepancyValues_one]
  refine ⟨hnorm, hsv, hdisc, fun h ↦ ?_⟩
  have h0 := congr_fun h ⟨0, by omega⟩
  rw [hdisc, hsv] at h0; norm_num at h0

end ZeroDiagSVD

end Papers.arxiv_2111_11855
