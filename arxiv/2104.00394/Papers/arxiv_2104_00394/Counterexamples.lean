module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00394.CycleWitness

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Pointwise Consensus, Block-Diagonal Gains, and Heterogeneous Delays

This module formalizes five non-vacuous counterexamples on the unwarped definitions of
`arXiv:2104.00394v2` showing why generic structural perturbations, centralized or majorant-guided
gain design, and delay-split small-gain / Perron-majorant bounds are mathematically essential:

1. **Pointwise failure of observability without generic weight perturbation**:
   `exists_counterexample_lem1_unperturbed_consensus` constructs a `3 × 3` strictly positive
   symmetric row-stochastic consensus matrix `P` (`P_{ij} = 1 / 3`), an invertible unstable plant
   `A = 2 • I_1`, and a single-sensor measurement matrix `C` satisfying
   `IsGloballyObservablePlant A C` such that `(P ⊗ₖ A, obsDiagGram C)` has a nontrivial
   unobservable consensus-difference mode and is **not** observable prior to pattern-preserving
   perturbation.
2. **Block-diagonal gain obstruction for delay-free stabilization**:
   `exists_counterexample_corollary_blockDiag` constructs a `2 × 2` positive row-stochastic
   consensus matrix `P`, an invertible self-damped plant `A = 4 • I_2`, and `C = I_2` such that
   `(A, C)` and `(P ⊗ₖ A, obsDiagGram C)` are observable while no single sensor is locally
   observable, yet **no** block-diagonal gain `gainDiagMatrix K_blocks` makes
   `delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)` Schur stable.
3. **Nilpotent signed heterogeneous-delay instability**:
   `exists_nilpotent_signed_delayAugmented_unstable` exhibits a `2 × 2` nilpotent matrix `A`
   (`A ^ 2 = 0`, `realSpectralRadius A = 0`) and bounded link delays `τ` (`BoundedDelay τ 1`) whose
   augmented matrix `delayAugmentedMatrix A τ 1` has characteristic polynomial `X ^ 4 - X ^ 2 + X`,
   yielding a real eigenvalue `< -1` and `realSpectralRadius (delayAugmentedMatrix A τ 1) > 1`.
4. **Heterogeneous-delay closed-loop instability for unstable and Schur-stable plants**:
   `not_isSchurStable_and_one_lt_spectralRadius_of_one_lt_abs_det` shows that `1 < |M.det|`
   implies `¬ M.IsSchurStable` and `1 < realSpectralRadius M`, yielding explicit block-diagonal-gain
   witnesses (`exists_counterexample_thm1_unstable_plant` with `realSpectralRadius A > 1` and
   `exists_counterexample_thm1_schur_plant` with `realSpectralRadius A < 1`) where both the
   delay-free matrix `P ⊗ₖ A - K \overline{D}_C (P ⊗ₖ A)` and the two-step matrix
   `P ⊗ₖ A^2 - K \overline{D}_C (P ⊗ₖ A^2)` are nilpotent of index `2`, yet
   `closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1` has determinant `> 1` and real
   spectral radius `> 1`.

## Main declarations

* `Papers.arxiv_2104_00394.exists_counterexample_lem1_unperturbed_consensus`.
* `Papers.arxiv_2104_00394.exists_counterexample_corollary_blockDiag`.
* `Papers.arxiv_2104_00394.exists_nilpotent_signed_delayAugmented_unstable`.
* `Papers.arxiv_2104_00394.not_isSchurStable_and_one_lt_spectralRadius_of_one_lt_abs_det`,
  `Papers.arxiv_2104_00394.exists_counterexample_thm1_unstable_plant`,
  `Papers.arxiv_2104_00394.exists_counterexample_thm1_schur_plant`.

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`):
* Section III, Lemma 1:
  `exists_counterexample_lem1_unperturbed_consensus`.
* Section III, Corollary 1 and Section III.A:
  `exists_counterexample_corollary_blockDiag`.
* Section III.B, Theorem 1 (`\label{thm_tau*}`, `\eqref{eq_tau*}`):
  `exists_counterexample_thm1_unstable_plant`, `exists_counterexample_thm1_schur_plant`.
* Appendix Lemma 5:
  `exists_nilpotent_signed_delayAugmented_unstable`.

## Formalization notes

In `arXiv:2104.00394v2`:
1. Lemma 1 rightly includes the qualifier "(structurally) observable":
   for specific symmetric consensus weights such as `P_{ij} = 1 / 3` (`N = 3`), repeated `0`
   eigenvalues of `P` can annihilate unmeasured sensor differences
   (`exists_counterexample_lem1_unperturbed_consensus`), whereas generic row-stochastic
   realizations on the same digraph are observable
   (`isStructurallyObservable_kronecker_of_isIrreducible`).
2. Corollary 1 states that for observable `(P ⊗ A, \overline{D}_C)` the gain
   `K` can be designed so that `ρ(\widehat{A}) < 1`, while Section III.A restricts `K` to be
   block-diagonal (`K = blockdiag(K_i)`). Full centralized stabilization always holds
   (`exists_gramGain_isSchurStable_of_isObservable`), whereas distributed observability alone does
   not guarantee existence of a stabilizing block-diagonal gain
   (`exists_counterexample_corollary_blockDiag`).
3. Appendix Lemma 5 states
   `ρ(\overline{A}) ≤ ρ(A) ^ (1 / (\overline{τ} + 1)) < 1`
   whenever `ρ(A) < 1` for arbitrary matrices `A` and heterogeneous delays `τ_{ij} ≤ \overline{τ}`,
   even though its proof checks only the uniform-delay cases `τ_{ij} = r`. Even for nilpotent `A`
   (`A ^ 2 = 0`, `ρ(A) = 0`), heterogeneous delays can yield `ρ(\overline{A}) > 1`
   (`exists_nilpotent_signed_delayAugmented_unstable`).
4. Theorem 1 (`\label{thm_tau*}`, Eq. `\eqref{eq_tau*}`) invokes Lemma 5 to conclude
   `ρ(\underline{\widehat{A}}) < 1` for heterogeneous delays `τ_{ij} ≤ \overline{\tau}` whenever
   `ρ(\widehat{A}) < 1` and
   `ρ(P ⊗ A^{\overline{\tau}+1} - K \overline{D}_C (P ⊗ A^{\overline{\tau}+1})) < 1`
   (and for all `\overline{\tau}` whenever `ρ(A) < 1`). Both conclusions can fail even with
   block-diagonal gains `K = blockdiag(K_i)` and positive symmetric row-stochastic `P`, for both
   unstable plants (`exists_counterexample_thm1_unstable_plant`) and Schur-stable plants
   (`exists_counterexample_thm1_schur_plant`).
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Shared Spectral and Determinant Helpers -/

section Helpers

private lemma exists_mem_spectrum_complex {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) : (spectrum ℂ M).Nonempty := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  exact ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ⟩

private lemma le_spectralRadius_of_mem_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ M) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ

private lemma norm_le_realSpectralRadius_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofRealHom)) :
    ‖μ‖ ≤ realSpectralRadius M := by
  rw [realSpectralRadius_def]
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨k, _, hk_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (exists_mem_spectrum_complex (M.map Complex.ofRealHom))
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ (‖k‖₊ : ℝ≥0∞) := by
    rw [hk_eq]
    exact le_spectralRadius_of_mem_complex hμ
  rw [← hk_eq, ENNReal.coe_toReal, coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hle)

private lemma realSpectralRadius_eq_zero_of_sq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {N : Matrix ι ι ℝ} (hN : N ^ 2 = 0) :
    realSpectralRadius N = 0 := by
  rw [realSpectralRadius_def]
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let Nℂ : Matrix ι ι ℂ := N.map Complex.ofRealHom
  have hNℂ2 : Nℂ ^ 2 = 0 := by
    have hm : Nℂ ^ 2 = (N ^ 2).map Complex.ofRealHom :=
      (map_pow (RingHom.mapMatrix Complex.ofRealHom) N 2).symm
    ext i j
    simp [hm, hN]
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (exists_mem_spectrum_complex Nℂ)
  obtain ⟨v, hv_ne, hNv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
  have hμ2 : μ ^ 2 • v = 0 := by
    calc μ ^ 2 • v = μ • (μ • v) := by
          rw [smul_smul]
          ring_nf
      _ = μ • (Nℂ *ᵥ v) := by rw [hNv]
      _ = Nℂ *ᵥ (μ • v) := by rw [Matrix.mulVec_smul]
      _ = Nℂ *ᵥ (Nℂ *ᵥ v) := by rw [hNv]
      _ = (Nℂ ^ 2) *ᵥ v := by rw [Matrix.mulVec_mulVec, sq]
      _ = 0 := by rw [hNℂ2, Matrix.zero_mulVec]
  have hμ0 : μ = 0 := by
    rcases smul_eq_zero.mp hμ2 with hpow | hv0
    · exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hpow
    · exact absurd hv0 hv_ne
  rw [← hμ_eq, hμ0, nnNorm_zero, ENNReal.coe_zero, ENNReal.toReal_zero]

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma isSchurStable_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {T : Matrix β β ℝ} (hT : T.IsSchurStable) :
    (T.submatrix e e).IsSchurStable := by
  have hpow : ∀ k : ℕ, (T.submatrix e e) ^ k = (T ^ k).submatrix e e := by
    intro k
    induction k with
    | zero =>
      ext i j
      simp [Matrix.one_apply]
    | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv _ _ _ e, ← pow_succ]
  rw [Matrix.isSchurStable_iff, tendsto_matrix_iff] at hT ⊢
  exact fun i j ↦ (hT (e i) (e j)).congr fun k ↦ by simp [hpow k]

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
        - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
        + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 1 0 * (M 0 1 * M 2 2 * M 3 3 - M 0 1 * M 2 3 * M 3 2
        - M 0 2 * M 2 1 * M 3 3 + M 0 2 * M 2 3 * M 3 1
        + M 0 3 * M 2 1 * M 3 2 - M 0 3 * M 2 2 * M 3 1) +
      M 2 0 * (M 0 1 * M 1 2 * M 3 3 - M 0 1 * M 1 3 * M 3 2
        - M 0 2 * M 1 1 * M 3 3 + M 0 2 * M 1 3 * M 3 1
        + M 0 3 * M 1 1 * M 3 2 - M 0 3 * M 1 2 * M 3 1) -
      M 3 0 * (M 0 1 * M 1 2 * M 2 3 - M 0 1 * M 1 3 * M 2 2
        - M 0 2 * M 1 1 * M 2 3 + M 0 2 * M 1 3 * M 2 1
        + M 0 3 * M 1 1 * M 2 2 - M 0 3 * M 1 2 * M 2 1) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, neg_mul, Fin.val_two, Even.neg_one_pow (by decide : Even 2),
    show (3 : Fin 4).val = 3 from rfl, Odd.neg_one_pow (by decide : Odd 3)]
  have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
  ring

private def sumProdTwoEquiv (α : Type*) : α ⊕ α ≃ Fin 2 × α where
  toFun
    | Sum.inl a => (0, a)
    | Sum.inr a => (1, a)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  right_inv p := by
    rcases p with ⟨b, a⟩
    fin_cases b
    all_goals rfl

private lemma det_blockCompanion_two {α : Type*} [Fintype α] [DecidableEq α]
    (blocks : Fin 2 → Matrix α α ℝ) :
    (blockCompanion blocks).det = (-1 : ℝ) ^ Fintype.card α * (blocks 1).det := by
  have hsub : (blockCompanion blocks).submatrix (sumProdTwoEquiv α) (sumProdTwoEquiv α) =
      Matrix.fromBlocks (blocks 0) (blocks 1) (1 : Matrix α α ℝ) 0 := by
    ext (i | i) (j | j)
    · simp [sumProdTwoEquiv]
    · simp [sumProdTwoEquiv]
    · simp [sumProdTwoEquiv]
    · simp only [Matrix.submatrix_apply, sumProdTwoEquiv, Equiv.coe_fn_mk,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      exact blockCompanion_apply_of_ne blocks (by decide) (by decide) i j
  rw [← Matrix.det_submatrix_equiv_self (sumProdTwoEquiv α), hsub,
    Matrix.det_fromBlocks_of_commute_bottom (Commute.one_left 0), Matrix.mul_zero,
    Matrix.mul_one, zero_sub, Matrix.det_neg]

private def finFourProdEquiv : Fin 4 ≃ Fin 2 × Fin 2 :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

private lemma finFourProdEquiv_apply :
    finFourProdEquiv 0 = (0, 0) ∧
    finFourProdEquiv 1 = (0, 1) ∧
    finFourProdEquiv 2 = (1, 0) ∧
    finFourProdEquiv 3 = (1, 1) := by
  decide

private lemma boundedDelay_one_of_decide (τ : Fin 2 → Fin 2 → ℕ)
    (h : ∀ i j : Fin 2, τ i j ≤ 1 ∧ τ i i = 0) : BoundedDelay τ 1 :=
  ⟨fun i j ↦ (h i j).1, fun i ↦ (h i i).2⟩

private lemma isIrreducible_of_forall_pos {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hpos : ∀ i j, 0 < P i j) : P.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hpos i j).le]
  exact fun i j ↦ Matrix.hasAccess_of_pos (hpos i j)

private lemma obsDiagGram_apply_entry {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℝ)
    (p q : Fin N × Fin n) :
    obsDiagGram C p q = if p.1 = q.1 then C p.1 p.2 * C p.1 q.2 else 0 := by
  rcases p with ⟨i₁, j₁⟩
  rcases q with ⟨i₂, j₂⟩
  rw [obsDiagGram_eq_blockDiagMatrix]
  by_cases h : i₁ = i₂
  · subst h
    simp [Matrix.mul_apply, sensorRow_apply]
  · simp [h]

private lemma obsDiagGram_one_fin_two :
    obsDiagGram (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦ if p = q ∧ p.1 = p.2 then 1 else 0 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [obsDiagGram_apply_entry, Matrix.of_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : i₁ = j₁
    · subst hj
      by_cases hk : i₁ = j₂
      · subst hk
        simp
      · simp [hk]
    · simp [hj]
  · simp [hi]

private lemma not_isObservable_smul_one_sensorRow_one (c : ℝ) (i : Fin 2) :
    ¬ Matrix.IsObservable (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (sensorRow (1 : Matrix (Fin 2) (Fin 2) ℝ) i) := by
  intro hobs
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  let j₀ : Fin 2 := if i = 0 then 1 else 0
  let v : Fin 2 → ℝ := Pi.single j₀ 1
  have hv_pow : ∀ k : ℕ, ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ k) *ᵥ v = (c ^ k) • v := by
    intro k
    rw [smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hv0 : v = 0 := hobs v fun k ↦ by
    rw [← Matrix.mulVec_mulVec, hv_pow k, Matrix.mulVec_smul]
    ext z
    fin_cases z
    fin_cases i
    all_goals simp [v, j₀, sensorRow_apply]
  have h1 := congrFun hv0 j₀
  simp [v] at h1

private lemma isObservable_kronecker_smul_one_obsDiagGram_one
    {P : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hP01 : P 0 1 ≠ 0) (hP10 : P 1 0 ≠ 0) (hc : c ≠ 0) :
    Matrix.IsObservable (P ⊗ₖ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (obsDiagGram (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  simp only [pow_zero, Matrix.mul_one] at h0
  simp only [pow_one, ← Matrix.mulVec_mulVec] at h1
  have hx00 : x (0, 0) = 0 := by
    have h := congrFun h0 (0, 0)
    simpa [obsDiagGram_one_fin_two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two] using h
  have hx11 : x (1, 1) = 0 := by
    have h := congrFun h0 (1, 1)
    simpa [obsDiagGram_one_fin_two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two] using h
  have hx10 : x (1, 0) = 0 := by
    have h := congrFun h1 (0, 0)
    simp only [obsDiagGram_one_fin_two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hx00] at h
    norm_num at h
    exact h.resolve_left (not_or.mpr ⟨hP01, hc⟩)
  have hx01 : x (0, 1) = 0 := by
    have h := congrFun h1 (1, 1)
    simp only [obsDiagGram_one_fin_two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hx11] at h
    norm_num at h
    exact h.resolve_left (not_or.mpr ⟨hP10, hc⟩)
  ext ⟨i, j⟩
  fin_cases i
  all_goals fin_cases j
  all_goals simp [hx00, hx01, hx10, hx11]

end Helpers

/-! ### 2. Pointwise Failure of Observability Without Structural Weight Perturbation -/

section LemmaOneStructuralCounterexample

/-- **Pointwise counterexample explaining the "(structurally)" qualifier in Lemma 1**: for `N =
3` sensors and `n = 1` state, the uniform all-to-all
row-stochastic consensus matrix `P_{ij} = 1 / 3` is strictly positive, symmetric, irreducible, and
self-damped, and `(A, C)` with `A = 2 • I_1` and `C = ![![1], ![0], ![0]]` satisfies
`IsGloballyObservablePlant A C`, yet `(P ⊗ₖ A, obsDiagGram C)` is **not** observable because the
repeated `0` eigenvalue of `P` annihilates differences between sensors `1` and `2`. -/
theorem exists_counterexample_lem1_unperturbed_consensus :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 3) (Fin 1) ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      P.IsIrreducible ∧
      P.IsSymm ∧
      (∀ i j : Fin 3, 0 < P i j) ∧
      IsGloballyObservablePlant A C ∧
      ¬ Matrix.IsObservable A (sensorRow C 1) ∧
      ¬ Matrix.IsObservable A (sensorRow C 2) ∧
      ¬ Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1 / 3
  let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let C : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  have hP_pos : ∀ i j : Fin 3, 0 < P i j := fun _ _ ↦ by norm_num [P]
  have hP_nn : P.IsEntrywiseNonneg := fun i j ↦ (hP_pos i j).le
  have hP_stoch : P ∈ Matrix.rowStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨hP_nn, fun i ↦ ?_⟩
    fin_cases i
    all_goals norm_num [P, Fin.sum_univ_three]
  have hP_irr : P.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hP_nn]
    exact fun i j ↦ Matrix.hasAccess_of_pos (hP_pos i j)
  have hP_symm : P.IsSymm := by
    ext i j
    rfl
  have hA_det : IsUnit A.det := by
    rw [Matrix.det_fin_one]
    dsimp [A]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAC : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    simp only [pow_zero, Matrix.mul_one, C, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, one_mul] at h0
    ext j
    fin_cases j
    exact h0
  have hnot1 : ¬ Matrix.IsObservable A (sensorRow C 1) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro hobs
    have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
      refine hobs (fun _ ↦ 1) fun k ↦ ?_
      ext r
      fin_cases r
      have hsr : sensorRow C 1 = 0 := by
        ext u v
        fin_cases u
        fin_cases v
        simp [sensorRow_apply, C]
      simp [hsr]
    exact one_ne_zero (congrFun h1 0)
  have hnot2 : ¬ Matrix.IsObservable A (sensorRow C 2) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro hobs
    have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
      refine hobs (fun _ ↦ 1) fun k ↦ ?_
      ext r
      fin_cases r
      have hsr : sensorRow C 2 = 0 := by
        ext u v
        fin_cases u
        fin_cases v
        simp [sensorRow_apply, C]
      simp [hsr]
    exact one_ne_zero (congrFun h1 0)
  have hnot_kron : ¬ Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro hobs
    let x : Fin 3 × Fin 1 → ℝ := fun p ↦ if p.1 = 1 then 1 else if p.1 = 2 then -1 else 0
    have hx_ne : x ≠ 0 := by
      intro h
      have h1 := congrFun h (1, 0)
      simp [x] at h1
    have hPAx : (P ⊗ₖ A) *ᵥ x = 0 := by
      ext ⟨i, z⟩
      fin_cases z
      fin_cases i
      all_goals
        simp [P, A, x, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hDCx : obsDiagGram C *ᵥ x = 0 := by
      ext ⟨i, z⟩
      fin_cases z
      fin_cases i
      all_goals
        simp [obsDiagGram_eq_blockDiagMatrix, C, sensorRow_apply, x, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.mul_apply]
    refine hx_ne (hobs x fun k ↦ ?_)
    cases k with
    | zero => simpa using hDCx
    | succ m =>
      rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hPAx, Matrix.mulVec_zero]
  exact ⟨P, A, C, hP_stoch, hP_irr, hP_symm, hP_pos, ⟨hA_det, hAC⟩, hnot1, hnot2, hnot_kron⟩

end LemmaOneStructuralCounterexample

/-! ### 3. Block-Diagonal Gain Obstruction for Delay-Free Stabilization -/

section BlockDiagObstruction

private lemma not_isSchurStable_fin_four_of_coeff_identity
    (M' : Matrix (Fin 4) (Fin 4) ℝ)
    (hid : 32 * (-M'.charpoly.coeff 3) - 4 * (-M'.charpoly.coeff 1) +
      3 * M'.charpoly.coeff 0 = 192) :
    ¬ M'.IsSchurStable := by
  intro hstab
  have hspec := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hstab
  let p : ℝ[X] := M'.charpoly
  let pℂ : ℂ[X] := p.map Complex.ofRealHom
  have hpℂ_eq : pℂ = (M'.map Complex.ofRealHom).charpoly :=
    (Matrix.charpoly_map M' Complex.ofRealHom).symm
  have hpℂ_monic : pℂ.Monic := (Matrix.charpoly_monic M').map Complex.ofRealHom
  have hpℂ_deg : pℂ.natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
      Matrix.charpoly_natDegree_eq_dim]
    simp
  have hpℂ_splits : pℂ.Splits := IsAlgClosed.splits pℂ
  have hroots_card : pℂ.roots.card = 4 := by
    rw [← hpℂ_splits.natDegree_eq_card_roots, hpℂ_deg]
  obtain ⟨r₀, r₁, r₂, r₃, hroots⟩ :
      ∃ r₀ r₁ r₂ r₃ : ℂ, pℂ.roots = (r₀ :: r₁ :: r₂ :: r₃ :: [] : List ℂ) := by
    have hlen : pℂ.roots.toList.length = 4 := by
      rw [Multiset.length_toList, hroots_card]
    match hlist : pℂ.roots.toList with
    | [r₀, r₁, r₂, r₃] =>
      refine ⟨r₀, r₁, r₂, r₃, ?_⟩
      rw [← Multiset.coe_toList pℂ.roots, hlist]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [hlist] at hlen
  have hroot_lt : ∀ r ∈ (r₀ :: r₁ :: r₂ :: r₃ :: [] : List ℂ), ‖r‖ < 1 := by
    intro r hr
    have hmem_roots : r ∈ pℂ.roots := by
      rw [hroots]
      exact Multiset.mem_coe.mpr hr
    have his_root : pℂ.IsRoot r := (Polynomial.mem_roots hpℂ_monic.ne_zero).mp hmem_roots
    rw [hpℂ_eq] at his_root
    exact hspec r (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr his_root)
  have hr₀ : ‖r₀‖ < 1 := hroot_lt r₀ (by simp)
  have hr₁ : ‖r₁‖ < 1 := hroot_lt r₁ (by simp)
  have hr₂ : ‖r₂‖ < 1 := hroot_lt r₂ (by simp)
  have hr₃ : ‖r₃‖ < 1 := hroot_lt r₃ (by simp)
  have hprod_roots :
      pℂ = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) := by
    rw [hpℂ_splits.eq_prod_roots_of_monic hpℂ_monic, hroots, Multiset.map_coe, Multiset.prod_coe]
    simp [mul_assoc]
  have hpoly_exp :
      (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) =
      Polynomial.X ^ 4 +
        Polynomial.C (-(r₀ + r₁ + r₂ + r₃)) * Polynomial.X ^ 3 +
        Polynomial.C (r₀ * r₁ + r₀ * r₂ + r₀ * r₃ + r₁ * r₂ + r₁ * r₃ + r₂ * r₃) *
          Polynomial.X ^ 2 +
        Polynomial.C (-(r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃)) *
          Polynomial.X +
        Polynomial.C (r₀ * r₁ * r₂ * r₃) := by
    simp only [map_add, map_neg, map_mul]
    ring
  have hcoeff3 : p.coeff 3 = -(r₀ + r₁ + r₂ + r₃) := by
    have h := congrArg (fun q : ℂ[X] ↦ q.coeff 3) (hprod_roots.trans hpoly_exp)
    simp only [pℂ, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h
  have hcoeff1 : p.coeff 1 = -(r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃) := by
    have h := congrArg (fun q : ℂ[X] ↦ q.coeff 1) (hprod_roots.trans hpoly_exp)
    simp only [pℂ, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h
  have hcoeff0 : p.coeff 0 = r₀ * r₁ * r₂ * r₃ := by
    have h := congrArg (fun q : ℂ[X] ↦ q.coeff 0) (hprod_roots.trans hpoly_exp)
    simp only [pℂ, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    simpa using h
  have hc3_lt : |p.coeff 3| < 4 := by
    have hnorm : ‖(p.coeff 3 : ℂ)‖ = |p.coeff 3| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hcoeff3, norm_neg]
    calc ‖r₀ + r₁ + r₂ + r₃‖
        ≤ ‖r₀ + r₁ + r₂‖ + ‖r₃‖ := norm_add_le _ _
      _ ≤ ‖r₀ + r₁‖ + ‖r₂‖ + ‖r₃‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖r₀‖ + ‖r₁‖ + ‖r₂‖ + ‖r₃‖ := by
          gcongr
          exact norm_add_le _ _
      _ < 1 + 1 + 1 + 1 := by linarith
      _ = 4 := by norm_num
  have htri3 : ∀ x y z : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → ‖z‖ < 1 → ‖x * y * z‖ < 1 := by
    intro x y z hx hy hz
    rw [norm_mul, norm_mul]
    have hxy : ‖x‖ * ‖y‖ < 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg z]
  have hc1_lt : |p.coeff 1| < 4 := by
    have hnorm : ‖(p.coeff 1 : ℂ)‖ = |p.coeff 1| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hcoeff1, norm_neg]
    calc ‖r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃ + r₁ * r₂ * r₃‖
        ≤ ‖r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₂ * r₃‖ + ‖r₁ * r₂ * r₃‖ := norm_add_le _ _
      _ ≤ ‖r₀ * r₁ * r₂ + r₀ * r₁ * r₃‖ + ‖r₀ * r₂ * r₃‖ + ‖r₁ * r₂ * r₃‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖r₀ * r₁ * r₂‖ + ‖r₀ * r₁ * r₃‖ + ‖r₀ * r₂ * r₃‖ + ‖r₁ * r₂ * r₃‖ := by
          gcongr
          exact norm_add_le _ _
      _ < 1 + 1 + 1 + 1 := by
          linarith [htri3 r₀ r₁ r₂ hr₀ hr₁ hr₂, htri3 r₀ r₁ r₃ hr₀ hr₁ hr₃,
            htri3 r₀ r₂ r₃ hr₀ hr₂ hr₃, htri3 r₁ r₂ r₃ hr₁ hr₂ hr₃]
      _ = 4 := by norm_num
  have hc0_lt : |p.coeff 0| < 1 := by
    have hnorm : ‖(p.coeff 0 : ℂ)‖ = |p.coeff 0| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hcoeff0, norm_mul]
    have h123 : ‖r₀ * r₁ * r₂‖ < 1 := htri3 r₀ r₁ r₂ hr₀ hr₁ hr₂
    nlinarith [norm_nonneg (r₀ * r₁ * r₂), norm_nonneg r₃]
  have habs_le : 192 ≤ 32 * |p.coeff 3| + 4 * |p.coeff 1| + 3 * |p.coeff 0| := by
    have hid' : (192 : ℝ) = 32 * (-p.coeff 3) + (-4 * (-p.coeff 1)) + 3 * p.coeff 0 := by
      dsimp [p]
      linarith
    calc (192 : ℝ) = |32 * (-p.coeff 3) + (-4 * (-p.coeff 1)) + 3 * p.coeff 0| := by
          rw [← hid', abs_of_pos (by norm_num)]
      _ ≤ |32 * (-p.coeff 3) + (-4 * (-p.coeff 1))| + |3 * p.coeff 0| := abs_add_le _ _
      _ ≤ |32 * (-p.coeff 3)| + |-4 * (-p.coeff 1)| + |3 * p.coeff 0| := by
          gcongr
          exact abs_add_le _ _
      _ = 32 * |p.coeff 3| + 4 * |p.coeff 1| + 3 * |p.coeff 0| := by
          simp [abs_mul]
  linarith

/-- **Block-diagonal gain obstruction for delay-free stabilization**: there exist a `2 × 2`
positive row-stochastic irreducible consensus matrix `P`, an invertible self-damped plant matrix
`A`, and an observation matrix `C` such that `(A, C)` and `(P ⊗ₖ A, obsDiagGram C)` are
observable while no single sensor `(A, sensorRow C i)` is locally observable, yet **for every**
block-diagonal gain `K_blocks : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`, the delay-free closed-loop
matrix `delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)` is not Schur stable. -/
theorem exists_counterexample_corollary_blockDiag :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      P.IsIrreducible ∧
      (∀ i j, 0 < P i j) ∧
      IsUnit A.det ∧
      (∀ i, A i i ≠ 0) ∧
      Matrix.IsObservable A C ∧
      (∀ i : Fin 2, ¬ Matrix.IsObservable A (sensorRow C i)) ∧
      Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) ∧
      ∀ K_blocks : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
        ¬ (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)).IsSchurStable := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4
  let A : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hP_pos : ∀ i j, 0 < P i j := by
    intro i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [P]
  have hP_stoch : P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hP_pos i j).le, fun i ↦ ?_⟩
    fin_cases i
    all_goals simp [P, Fin.sum_univ_two]
    all_goals norm_num
  have hP_irr : P.IsIrreducible := isIrreducible_of_forall_pos hP_pos
  have hA_det : IsUnit A.det := by
    have hdet : A.det = 16 := by
      rw [Matrix.det_fin_two]
      simp [A]
      norm_num
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hA_diag : ∀ i, A i i ≠ 0 := by
    intro i
    fin_cases i
    all_goals simp [A]
  have hAC : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    simpa [C] using hx 0
  have hnot_loc : ∀ i : Fin 2, ¬ Matrix.IsObservable A (sensorRow C i) :=
    not_isObservable_smul_one_sensorRow_one 4
  have hobs_kron : Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) :=
    isObservable_kronecker_smul_one_obsDiagGram_one
      (by simp [P]) (by simp [P]) (by norm_num)
  refine ⟨P, A, C, hP_stoch, hP_irr, hP_pos, hA_det, hA_diag, hAC, hnot_loc, hobs_kron, ?_⟩
  intro K_blocks hstab
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)
  let M' : Matrix (Fin 4) (Fin 4) ℝ := M.submatrix finFourProdEquiv finFourProdEquiv
  have hM'_stab : M'.IsSchurStable :=
    isSchurStable_submatrix_equiv finFourProdEquiv hstab
  let a : ℝ := 1 - K_blocks 0 0 0
  let b : ℝ := K_blocks 0 1 0
  let c : ℝ := K_blocks 1 0 1
  let d : ℝ := 1 - K_blocks 1 1 1
  obtain ⟨he0, he1, he2, he3⟩ := finFourProdEquiv_apply
  have hM'_entries :
      (M' 0 0 = 3 * a ∧ M' 0 1 = 0 ∧ M' 0 2 = a ∧ M' 0 3 = 0) ∧
      (M' 1 0 = -3 * b ∧ M' 1 1 = 3 ∧ M' 1 2 = -b ∧ M' 1 3 = 1) ∧
      (M' 2 0 = 1 ∧ M' 2 1 = -c ∧ M' 2 2 = 3 ∧ M' 2 3 = -3 * c) ∧
      (M' 3 0 = 0 ∧ M' 3 1 = d ∧ M' 3 2 = 0 ∧ M' 3 3 = 3 * d) := by
    dsimp only [M', M, C, a, b, c, d, delayFreeClosedLoopMatrix_def]
    rw [obsDiagGram_one_fin_two]
    simp only [Matrix.submatrix_apply, he0, he1, he2, he3,
      Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      gainDiagMatrix_def, Matrix.kronecker_apply, Matrix.of_apply, P, A]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals norm_num
    all_goals ring
  rcases hM'_entries with ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩,
    ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
  have hchar :
      M'.charpoly =
        Polynomial.X ^ 4 +
          Polynomial.C (-3 * (a + d + 2)) * Polynomial.X ^ 3 +
          Polynomial.C (9 + 17 * a + 17 * d + 9 * a * d - b * c) * Polynomial.X ^ 2 +
          Polynomial.C (-24 * (a + d + 2 * a * d)) * Polynomial.X +
          Polynomial.C (64 * a * d) := by
    rw [Matrix.charpoly, det_fin_four]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
      h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one, map_zero]
    ring
  have hc3 : M'.charpoly.coeff 3 = -3 * (a + d + 2) := by
    simp only [hchar, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc1 : M'.charpoly.coeff 1 = -24 * (a + d + 2 * a * d) := by
    simp only [hchar, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc0 : M'.charpoly.coeff 0 = 64 * a * d := by
    simp only [hchar, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hid : 32 * (-M'.charpoly.coeff 3) - 4 * (-M'.charpoly.coeff 1) +
      3 * M'.charpoly.coeff 0 = 192 := by
    rw [hc3, hc1, hc0]
    ring
  exact not_isSchurStable_fin_four_of_coeff_identity M' hid hM'_stab

end BlockDiagObstruction

/-! ### 4. Nilpotent Signed Heterogeneous-Delay Instability Witness -/

section NilpotentSignedDelay

/-- **Nilpotent signed heterogeneous-delay instability witness**: there exist a `2 × 2` nilpotent
real matrix `A` (`A ^ 2 = 0`, hence Schur stable with real spectral radius `0`) and bounded link
delays `τ` satisfying `BoundedDelay τ 1` such that `delayAugmentedMatrix A τ 1` has a real
eigenvalue `< -1`, is not Schur stable, and has real spectral radius `> 1`. -/
theorem exists_nilpotent_signed_delayAugmented_unstable :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → Fin 2 → ℕ),
      BoundedDelay τ 1 ∧
      A ^ 2 = 0 ∧
      A.IsSchurStable ∧
      realSpectralRadius A = 0 ∧
      ¬ (delayAugmentedMatrix A τ 1).IsSchurStable ∧
      1 < realSpectralRadius (delayAugmentedMatrix A τ 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, -1]]
  let τ : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hτ : BoundedDelay τ 1 := boundedDelay_one_of_decide τ (by decide)
  have hA2 : A ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_stab : A.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hA2⟩
  have hA_rad : realSpectralRadius A = 0 :=
    realSpectralRadius_eq_zero_of_sq_eq_zero hA2
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := delayAugmentedMatrix A τ 1
  let B' : Matrix (Fin 4) (Fin 4) ℝ := B.submatrix finFourProdEquiv finFourProdEquiv
  obtain ⟨he0, he1, he2, he3⟩ := finFourProdEquiv_apply
  have hB_def : B = blockCompanion fun r ↦ delaySplitMatrix A τ r.val :=
    delayAugmentedMatrix_def A τ 1
  have hB_eq : ∀ p q : Fin 2 × Fin 2, B p q =
      if p.1.val = 0 then delaySplitMatrix A τ q.1.val p.2 q.2
      else if p.1.val = q.1.val + 1 then (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2
      else 0 := by
    intro p q
    rw [hB_def, blockCompanion_def, Matrix.of_apply]
  have hB'_entries :
      (B' 0 0 = 1 ∧ B' 0 1 = 1 ∧ B' 0 2 = 0 ∧ B' 0 3 = 0) ∧
      (B' 1 0 = 0 ∧ B' 1 1 = -1 ∧ B' 1 2 = -1 ∧ B' 1 3 = 0) ∧
      (B' 2 0 = 1 ∧ B' 2 1 = 0 ∧ B' 2 2 = 0 ∧ B' 2 3 = 0) ∧
      (B' 3 0 = 0 ∧ B' 3 1 = 1 ∧ B' 3 2 = 0 ∧ B' 3 3 = 0) := by
    simp only [B', Matrix.submatrix_apply, he0, he1, he2, he3, hB_eq,
      delaySplitMatrix_apply, Matrix.one_apply]
    dsimp only [A, τ]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals norm_num [Matrix.of_apply]
  rcases hB'_entries with ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩,
    ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
  have hchar_B' : B'.charpoly = Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.X := by
    rw [Matrix.charpoly, det_fin_four]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
      h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
    simp only [map_neg, map_one, map_zero]
    ring
  have hchar_B : B.charpoly = Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.X := by
    have hre : B.charpoly = B'.charpoly := by
      simpa [B', Matrix.reindex_apply] using
        (Matrix.charpoly_reindex finFourProdEquiv.symm B).symm
    rw [hre, hchar_B']
  have heval_neg2 : B.charpoly.eval (-2 : ℝ) = 10 := by
    rw [hchar_B]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  have heval_neg1 : B.charpoly.eval (-1 : ℝ) = -1 := by
    rw [hchar_B]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1) B.charpoly.continuousOn
      (by
        rw [heval_neg1, heval_neg2]
        norm_num : (0 : ℝ) ∈ Set.Icc _ _)
  dsimp only at hx₀_root
  have hx₀_lt : x₀ < -1 := by
    refine lt_of_le_of_ne hx₀_mem.2 fun h ↦ ?_
    rw [h, heval_neg1] at hx₀_root
    norm_num at hx₀_root
  let μ₀ : ℂ := Complex.ofRealHom x₀
  have hμ₀_mem : μ₀ ∈ spectrum ℂ (B.map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_map, hchar_B]
    rw [hchar_B] at hx₀_root
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      at hx₀_root
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    have hmap : Complex.ofRealHom (x₀ ^ 4 - x₀ ^ 2 + x₀) = μ₀ ^ 4 - μ₀ ^ 2 + μ₀ := by
      simp [μ₀]
    rw [← hmap, hx₀_root, map_zero]
  have hμ₀_norm : 1 < ‖μ₀‖ := by
    have hnorm : ‖μ₀‖ = |x₀| := by
      change ‖(x₀ : ℂ)‖ = |x₀|
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, abs_of_neg (by linarith)]
    linarith
  have hB_not_stab : ¬ B.IsSchurStable := by
    intro hstab
    exact hμ₀_norm.not_ge
      (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hstab μ₀ hμ₀_mem).le
  have hB_rad : 1 < realSpectralRadius B :=
    hμ₀_norm.trans_le (norm_le_realSpectralRadius_of_mem hμ₀_mem)
  exact ⟨A, τ, hτ, hA2, hA_stab, hA_rad, hB_not_stab, hB_rad⟩

end NilpotentSignedDelay

/-! ### 5. Heterogeneous-Delay Closed-Loop Counterexamples for Unstable and Schur-Stable Plants -/

section TheoremOneCounterexamples

private lemma not_isSchurStable_of_one_lt_abs_det
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hdet : 1 < |M.det|) :
    ¬ M.IsSchurStable := by
  intro hstab
  rw [Matrix.isSchurStable_iff] at hstab
  have hcont_det : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) :=
    Continuous.matrix_det continuous_id
  have hdet_lim : Tendsto (fun k : ℕ ↦ (M ^ k).det) atTop (𝓝 (0 : Matrix ι ι ℝ).det) :=
    (hcont_det.tendsto 0).comp hstab
  rw [Matrix.det_zero] at hdet_lim
  have hpow_lim : Tendsto (fun k : ℕ ↦ |M.det| ^ k) atTop (𝓝 0) := by
    have habs_lim := (continuous_abs.tendsto 0).comp hdet_lim
    rw [abs_zero] at habs_lim
    exact habs_lim.congr fun k ↦ by
      rw [Function.comp_apply, Matrix.det_pow, abs_pow]
  have hge : (1 : ℝ) ≤ 0 := ge_of_tendsto' hpow_lim fun k ↦ one_le_pow₀ hdet.le
  linarith

/-- **Determinant instability criterion**: for any nonempty finite index type `ι` and real square
matrix `M : Matrix ι ι ℝ` with `1 < |M.det|`, `M` is not Schur stable and has real spectral
radius strictly greater than `1`. -/
theorem not_isSchurStable_and_one_lt_spectralRadius_of_one_lt_abs_det
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hdet : 1 < |M.det|) :
    ¬ M.IsSchurStable ∧ 1 < realSpectralRadius M := by
  refine ⟨not_isSchurStable_of_one_lt_abs_det M hdet, ?_⟩
  let n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let c : ℝ := |M.det| ^ ((1 : ℝ) / (2 * (n : ℝ)))
  have hc_gt_one : 1 < c := Real.one_lt_rpow hdet (by positivity)
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
  have hcn_gt_one : 1 < c ^ n := one_lt_pow₀ hc_gt_one hn_pos.ne'
  have hcn_sq : (c ^ n) ^ 2 = |M.det| := by
    have habs_nn : 0 ≤ |M.det| := abs_nonneg M.det
    have hpow_eq : (c ^ n) ^ 2 = c ^ (2 * n) := by ring
    rw [hpow_eq, ← Real.rpow_natCast]
    dsimp only [c]
    rw [← Real.rpow_mul habs_nn]
    have hmul : (1 : ℝ) / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [h2n_pos.ne']
    rw [hmul, Real.rpow_one]
  have hcn_lt_det : c ^ n < |M.det| := by
    rw [← hcn_sq, sq]
    nlinarith
  let M' : Matrix ι ι ℝ := c⁻¹ • M
  have hM'_det : 1 < |M'.det| := by
    have hinv : c⁻¹ ^ Fintype.card ι = (c ^ n)⁻¹ := inv_pow c n
    rw [Matrix.det_smul, abs_mul, abs_pow, abs_inv, abs_of_pos hc_pos, hinv]
    have hcn_pos : 0 < c ^ n := pow_pos hc_pos n
    rw [inv_mul_eq_div, one_lt_div hcn_pos]
    exact hcn_lt_det
  have hM'_not_stab : ¬ M'.IsSchurStable := not_isSchurStable_of_one_lt_abs_det M' hM'_det
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hM'_not_stab
  push Not at hM'_not_stab
  obtain ⟨μ, hμ_mem, hμ_ge⟩ := hM'_not_stab
  have hM'_map : M'.map Complex.ofRealHom = (c⁻¹ : ℂ) • (M.map Complex.ofRealHom) := by
    ext i j
    simp [M']
  rw [hM'_map, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ_mem
  obtain ⟨v, hv_ne, hMv⟩ := hμ_mem
  have hcℂ_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have heig : (M.map Complex.ofRealHom) *ᵥ v = ((c : ℂ) * μ) • v := by
    calc (M.map Complex.ofRealHom) *ᵥ v
        = (1 : ℂ) • ((M.map Complex.ofRealHom) *ᵥ v) := (one_smul _ _).symm
      _ = ((c : ℂ) * (c⁻¹ : ℂ)) • ((M.map Complex.ofRealHom) *ᵥ v) := by
          rw [mul_inv_cancel₀ hcℂ_ne]
      _ = (c : ℂ) • (((c⁻¹ : ℂ) • (M.map Complex.ofRealHom)) *ᵥ v) := by
          rw [← smul_smul, Matrix.smul_mulVec]
      _ = (c : ℂ) • (μ • v) := by rw [hMv]
      _ = ((c : ℂ) * μ) • v := smul_smul _ _ _
  have hcμ_mem : (c : ℂ) * μ ∈ spectrum ℂ (M.map Complex.ofRealHom) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, heig⟩
  have hcμ_norm : c ≤ ‖(c : ℂ) * μ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    nlinarith
  exact hc_gt_one.trans_le (hcμ_norm.trans (norm_le_realSpectralRadius_of_mem hcμ_mem))

/-- **Heterogeneous-delay instability witness for an unstable plant (`realSpectralRadius A > 1`)**:
there exist a positive symmetric row-stochastic irreducible consensus matrix `P`, an invertible
self-damped unstable plant `A` (`1 < realSpectralRadius A`), an observation matrix `C` with
`(A, C)` and `(P ⊗ₖ A, obsDiagGram C)` observable (and no sensor locally observable), a
block-diagonal gain `gainDiagMatrix K_blocks`, and bounded delays `τ` (`BoundedDelay τ 1`) such
that both `P ⊗ₖ A - K \overline{D}_C (P ⊗ₖ A)` and `P ⊗ₖ A ^ 2 - K \overline{D}_C (P ⊗ₖ A ^ 2)`
are Schur stable with real spectral radius `< 1`, yet
`closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1` is not Schur stable and has real
spectral radius `> 1`. -/
theorem exists_counterexample_thm1_unstable_plant :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (K_blocks : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (τ : Fin 2 → Fin 2 → ℕ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      P.IsIrreducible ∧
      (∀ i j, 0 < P i j) ∧
      IsUnit A.det ∧
      (∀ i, A i i ≠ 0) ∧
      1 < realSpectralRadius A ∧
      Matrix.IsObservable A C ∧
      (∀ i : Fin 2, ¬ Matrix.IsObservable A (sensorRow C i)) ∧
      Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) ∧
      BoundedDelay τ 1 ∧
      (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)).IsSchurStable ∧
      realSpectralRadius (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)) < 1 ∧
      (P ⊗ₖ (A ^ 2) - gainDiagMatrix K_blocks * obsDiagGram C * (P ⊗ₖ (A ^ 2))).IsSchurStable ∧
      realSpectralRadius
        (P ⊗ₖ (A ^ 2) - gainDiagMatrix K_blocks * obsDiagGram C * (P ⊗ₖ (A ^ 2))) < 1 ∧
      ¬ (closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1).IsSchurStable ∧
      1 < realSpectralRadius (closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K_blocks : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    if i = 0 then Matrix.diagonal ![2, 0] else Matrix.diagonal ![0, 2]
  let τ : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
  have hP_pos : ∀ i j, 0 < P i j := fun i j ↦ by simp [P]
  have hP_stoch : P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hP_pos i j).le, fun i ↦ ?_⟩
    fin_cases i
    all_goals simp [P]
  have hP_irr : P.IsIrreducible := isIrreducible_of_forall_pos hP_pos
  have hA_det : IsUnit A.det := by
    have hdet : A.det = 4 := by
      rw [Matrix.det_fin_two]
      simp [A]
      norm_num
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hA_diag : ∀ i, A i i ≠ 0 := fun i ↦ by
    fin_cases i
    all_goals simp [A]
  have hA_rad : 1 < realSpectralRadius A := by
    let v : Fin 2 → ℂ := ![1, 0]
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have heig : (A.map Complex.ofRealHom) *ᵥ v = (2 : ℂ) • v := by
      ext i
      fin_cases i
      all_goals simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hmem : (2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, heig⟩
    have hnorm : (2 : ℝ) ≤ ‖(2 : ℂ)‖ := by norm_num
    exact (by norm_num : (1 : ℝ) < 2).trans_le
      (hnorm.trans (norm_le_realSpectralRadius_of_mem hmem))
  have hAC : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    simpa [C] using hx 0
  have hnot_loc : ∀ i : Fin 2, ¬ Matrix.IsObservable A (sensorRow C i) :=
    not_isObservable_smul_one_sensorRow_one 2
  have hobs_kron : Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) :=
    isObservable_kronecker_smul_one_obsDiagGram_one
      (by simp [P]) (by simp [P]) (by norm_num)
  have hτ : BoundedDelay τ 1 := boundedDelay_one_of_decide τ (by decide)
  let F1 := delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)
  let F2 := P ⊗ₖ (A ^ 2) - gainDiagMatrix K_blocks * obsDiagGram C * (P ⊗ₖ (A ^ 2))
  have hF1_sq : F1 ^ 2 = 0 := by
    rw [sq]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁
    all_goals fin_cases j₁
    all_goals fin_cases i₂
    all_goals fin_cases j₂
    all_goals
      simp [F1, delayFreeClosedLoopMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, gainDiagMatrix_def, obsDiagGram_eq_blockDiagMatrix,
        blockDiagMatrix_mul_blockDiagMatrix, sensorRow_apply, P, A, C, K_blocks, Matrix.one_apply]
    all_goals norm_num
  have hF2_eq : F2 = (2 : ℝ) • F1 := by
    have hA_sq : A ^ 2 = (2 : ℝ) • A := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
    ext p q
    simp only [F2, F1, delayFreeClosedLoopMatrix_def, hA_sq, Matrix.kronecker_smul,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hF2_sq : F2 ^ 2 = 0 := by
    rw [hF2_eq, smul_pow, hF1_sq, smul_zero]
  have hF1_stab : F1.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hF1_sq⟩
  have hF1_rad : realSpectralRadius F1 < 1 := by
    rw [realSpectralRadius_eq_zero_of_sq_eq_zero hF1_sq]
    exact zero_lt_one
  have hF2_stab : F2.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hF2_sq⟩
  have hF2_rad : realSpectralRadius F2 < 1 := by
    rw [realSpectralRadius_eq_zero_of_sq_eq_zero hF2_sq]
    exact zero_lt_one
  let M_cl := closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1
  let blocks : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun r ↦
    (1 - gainDiagMatrix K_blocks * obsDiagGram C) *
      (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))
  have hM_cl_eq : M_cl = blockCompanion blocks :=
    closedLoopDelayMatrix_eq_blockCompanion P A C (gainDiagMatrix K_blocks) τ 1
  let B₁ : Matrix (Fin 4) (Fin 4) ℝ := (blocks 1).submatrix finFourProdEquiv finFourProdEquiv
  obtain ⟨he0, he1, he2, he3⟩ := finFourProdEquiv_apply
  have hB₁_entries :
      (B₁ 0 0 = 0 ∧ B₁ 0 1 = 0 ∧ B₁ 0 2 = -2 ∧ B₁ 0 3 = 0) ∧
      (B₁ 1 0 = 0 ∧ B₁ 1 1 = 0 ∧ B₁ 1 2 = 0 ∧ B₁ 1 3 = 2) ∧
      (B₁ 2 0 = 2 ∧ B₁ 2 1 = 0 ∧ B₁ 2 2 = 0 ∧ B₁ 2 3 = 0) ∧
      (B₁ 3 0 = 0 ∧ B₁ 3 1 = -2 ∧ B₁ 3 2 = 0 ∧ B₁ 3 3 = 0) := by
    have hA_sq : A ^ 2 = (4 : ℝ) • 1 := by
      ext i j
      fin_cases i
      all_goals fin_cases j
      all_goals simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals norm_num
    dsimp only [B₁, blocks, C]
    rw [obsDiagGram_one_fin_two]
    simp only [Fin.val_one, Nat.reduceAdd, hA_sq, Matrix.submatrix_apply, he0, he1, he2, he3,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply, gainDiagMatrix_def, blockDiagMatrix_def, Matrix.of_apply,
      Matrix.kronecker_apply, delaySplitMatrix_apply]
    dsimp only [P, K_blocks, τ]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals norm_num [Matrix.of_apply]
  rcases hB₁_entries with ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩,
    ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
  have hB₁_det : B₁.det = 16 := by
    rw [det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]
    norm_num
  have hM_cl_det : 1 < |M_cl.det| := by
    have hb1_det : (blocks 1).det = 16 := by
      rw [← Matrix.det_submatrix_equiv_self finFourProdEquiv (blocks 1)]
      exact hB₁_det
    rw [hM_cl_eq, det_blockCompanion_two, hb1_det]
    norm_num
  obtain ⟨hM_not_stab, hM_rad⟩ :=
    not_isSchurStable_and_one_lt_spectralRadius_of_one_lt_abs_det M_cl hM_cl_det
  exact ⟨P, A, C, K_blocks, τ, hP_stoch, hP_irr, hP_pos, hA_det, hA_diag, hA_rad,
    hAC, hnot_loc, hobs_kron, hτ, hF1_stab, hF1_rad, hF2_stab, hF2_rad, hM_not_stab, hM_rad⟩

/-- **Heterogeneous-delay instability witness for a Schur-stable plant
(`realSpectralRadius A < 1`)**: there exist a positive symmetric row-stochastic irreducible
consensus matrix `P`, an invertible Schur-stable plant `A` (`realSpectralRadius A < 1`), an
observation matrix `C` with `(A, C)` and `(P ⊗ₖ A, obsDiagGram C)` observable, a block-diagonal
gain `gainDiagMatrix K_blocks`, and bounded delays `τ` (`BoundedDelay τ 1`) such that both
`P ⊗ₖ A - K \overline{D}_C (P ⊗ₖ A)` and `P ⊗ₖ A ^ 2 - K \overline{D}_C (P ⊗ₖ A ^ 2)` are Schur
stable with real spectral radius `< 1`, yet
`closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1` is not Schur stable and has real
spectral radius `> 1`. -/
theorem exists_counterexample_thm1_schur_plant :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 1) ℝ) (K_blocks : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (τ : Fin 2 → Fin 2 → ℕ),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      P.IsIrreducible ∧
      (∀ i j, 0 < P i j) ∧
      IsUnit A.det ∧
      (∀ i, A i i ≠ 0) ∧
      A.IsSchurStable ∧
      realSpectralRadius A < 1 ∧
      Matrix.IsObservable A C ∧
      Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) ∧
      BoundedDelay τ 1 ∧
      (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)).IsSchurStable ∧
      realSpectralRadius (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)) < 1 ∧
      (P ⊗ₖ (A ^ 2) - gainDiagMatrix K_blocks * obsDiagGram C * (P ⊗ₖ (A ^ 2))).IsSchurStable ∧
      realSpectralRadius
        (P ⊗ₖ (A ^ 2) - gainDiagMatrix K_blocks * obsDiagGram C * (P ⊗ₖ (A ^ 2))) < 1 ∧
      ¬ (closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1).IsSchurStable ∧
      1 < realSpectralRadius (closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let K_blocks : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦
    if i = 0 then (-9 : ℝ) • 1 else (11 : ℝ) • 1
  let τ : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
  have hP_pos : ∀ i j, 0 < P i j := fun i j ↦ by simp [P]
  have hP_stoch : P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hP_pos i j).le, fun i ↦ ?_⟩
    fin_cases i
    all_goals simp [P]
  have hP_irr : P.IsIrreducible := isIrreducible_of_forall_pos hP_pos
  have hA_det : IsUnit A.det := by
    have hdet : A.det = 1 / 2 := by
      rw [Matrix.det_fin_one]
      simp [A]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hA_diag : ∀ i, A i i ≠ 0 := fun i ↦ by
    fin_cases i
    simp [A]
  have hA_stab : A.IsSchurStable :=
    Matrix.isSchurStable_smul_one (by norm_num : |(1 / 2 : ℝ)| < 1)
  have hA_rad : realSpectralRadius A < 1 :=
    (isSchurStable_iff_realSpectralRadius_lt_one A).mp hA_stab
  have hAC : Matrix.IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    simp only [pow_zero, Matrix.mul_one, C, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, one_mul] at h0
    ext j
    fin_cases j
    exact h0
  have hgram_one : obsDiagGram C = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [obsDiagGram_apply_entry]
    fin_cases j₁
    fin_cases j₂
    by_cases hi : i₁ = i₂
    · subst hi
      simp [C]
    · simp [hi]
  have hobs_kron : Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    simpa [hgram_one] using h0
  have hτ : BoundedDelay τ 1 := boundedDelay_one_of_decide τ (by decide)
  let F1 := delayFreeClosedLoopMatrix P A C (gainDiagMatrix K_blocks)
  let F2 := P ⊗ₖ (A ^ 2) - gainDiagMatrix K_blocks * obsDiagGram C * (P ⊗ₖ (A ^ 2))
  have hF1_sq : F1 ^ 2 = 0 := by
    rw [sq]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁
    all_goals fin_cases j₁
    all_goals fin_cases i₂
    all_goals fin_cases j₂
    all_goals
      simp [F1, delayFreeClosedLoopMatrix_def, hgram_one, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, gainDiagMatrix_def, P, A, K_blocks, Matrix.one_apply]
    all_goals norm_num
  have hF2_eq : F2 = (1 / 2 : ℝ) • F1 := by
    have hA_sq : A ^ 2 = (1 / 2 : ℝ) • A := by
      ext i j
      fin_cases i
      fin_cases j
      simp [A, sq, Matrix.mul_apply]
    ext p q
    simp only [F2, F1, delayFreeClosedLoopMatrix_def, hA_sq, Matrix.kronecker_smul,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hF2_sq : F2 ^ 2 = 0 := by
    rw [hF2_eq, smul_pow, hF1_sq, smul_zero]
  have hF1_stab : F1.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hF1_sq⟩
  have hF1_rad : realSpectralRadius F1 < 1 := by
    rw [realSpectralRadius_eq_zero_of_sq_eq_zero hF1_sq]
    exact zero_lt_one
  have hF2_stab : F2.IsSchurStable := IsNilpotent.isSchurStable ⟨2, hF2_sq⟩
  have hF2_rad : realSpectralRadius F2 < 1 := by
    rw [realSpectralRadius_eq_zero_of_sq_eq_zero hF2_sq]
    exact zero_lt_one
  let M_cl := closedLoopDelayMatrix P A C (gainDiagMatrix K_blocks) τ 1
  let blocks : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := fun r ↦
    (1 - gainDiagMatrix K_blocks * obsDiagGram C) *
      (delaySplitMatrix P τ r.val ⊗ₖ (A ^ (r.val + 1)))
  have hM_cl_eq : M_cl = blockCompanion blocks :=
    closedLoopDelayMatrix_eq_blockCompanion P A C (gainDiagMatrix K_blocks) τ 1
  let e2 : Fin 2 ≃ Fin 2 × Fin 1 :=
    { toFun := fun i ↦ (i, 0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, z⟩ ↦ by
        fin_cases z
        rfl }
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := (blocks 1).submatrix e2 e2
  have hB₁_entries :
      B₁ 0 0 = 0 ∧ B₁ 0 1 = 5 / 4 ∧ B₁ 1 0 = -(5 / 4) ∧ B₁ 1 1 = 0 := by
    have hA_sq : A ^ 2 = (1 / 4 : ℝ) • 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [A, sq, Matrix.mul_apply]
      norm_num
    dsimp only [B₁, blocks, e2]
    simp only [Fin.val_one, Nat.reduceAdd, hA_sq, hgram_one, Matrix.mul_one,
      Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.one_apply,
      gainDiagMatrix_def, blockDiagMatrix_def, Matrix.of_apply, Matrix.kronecker_apply,
      delaySplitMatrix_apply]
    dsimp only [P, K_blocks, τ]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals norm_num [Matrix.of_apply]
  rcases hB₁_entries with ⟨h00, h01, h10, h11⟩
  have hB₁_det : B₁.det = 25 / 16 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    norm_num
  have hM_cl_det : 1 < |M_cl.det| := by
    have hb1_det : (blocks 1).det = 25 / 16 := by
      rw [← Matrix.det_submatrix_equiv_self e2 (blocks 1)]
      exact hB₁_det
    rw [hM_cl_eq, det_blockCompanion_two, hb1_det]
    norm_num
  obtain ⟨hM_not_stab, hM_rad⟩ :=
    not_isSchurStable_and_one_lt_spectralRadius_of_one_lt_abs_det M_cl hM_cl_det
  exact ⟨P, A, C, K_blocks, τ, hP_stoch, hP_irr, hP_pos, hA_det, hA_diag, hA_stab, hA_rad,
    hAC, hobs_kron, hτ, hF1_stab, hF1_rad, hF2_stab, hF2_rad, hM_not_stab, hM_rad⟩

end TheoremOneCounterexamples

end Papers.arxiv_2104_00394
