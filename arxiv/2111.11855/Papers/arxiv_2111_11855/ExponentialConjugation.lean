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

public import Papers.arxiv_2111_11855.CommutatorBounds
public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exponential Conjugation Bounds, Positive-Definite Conjugation, and `opt12` Counterexample

Second half of Section 5 (`application.tex`, lines 566--625) of
`arXiv:2111.11855v3`:

* Exponential conjugation majorization via the Hadamard expansion:
  `isWeaklyMajorizedBy_singularValuesVec_exp_mul_exp_neg`.
* Positive-definite conjugation majorization:
  `isWeaklyMajorizedBy_singularValuesVec_posDef_conj`.
* Counterexample disproof and sharp repair for eq.:
  `not_isMaxOn_pairedRotation_posDef_conj`, `isMaxOn_exchange_posDef_conj`, and the non-diagonal
  $2 \times 2$ witness `witness_posDef_conj_two`.

## Formalization notes

* Eq. (`\label{opt12}`, `application.tex:622`) asserts that
  `(V * R_n(\pi/4) * Q^*, V * R_n(\pi/4) * P^*)` maximizes
  `||| A * U₁ * B * U₂^* * A^{-1} |||` over `U₁, U₂ \in U(n)` for `A \succ 0` with ordered
  eigendecomposition `A = V \Lambda V^*` and `B` with ordered SVD `B = Q D P^*`. This fails
  already at `n = 2` for `A = B = diag(2, 1)` in the operator norm `kyFan 1`
  (`not_isMaxOn_pairedRotation_posDef_conj`). The sharp maximizer in every unitarily invariant
  seminorm is `(V * Q^*, V * J_n * P^*)` (`isMaxOn_exchange_posDef_conj`).
-/

public section
noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Exponential conjugation majorization via Hadamard expansion -/

section ExponentialConjugation
variable {n : ℕ}

private lemma isWeaklyMajorizedBy_mul_left_of_antitone {x y w : Fin n → ℝ}
    (hxy : TauCeti.IsWeaklyMajorizedBy x y) (hw : Antitone w) (hw0 : 0 ≤ w) :
    TauCeti.IsWeaklyMajorizedBy (w * x) (w * y) := by
  simpa only [mul_comm w x, mul_comm w y] using
    isWeaklyMajorizedBy_mul_right_of_antitone hxy hw hw0

private lemma antitone_exp_two_mul_discrepancyValues (A : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (fun i : Fin n ↦ Real.exp (2 * discrepancyValues A i)) := fun _ _ hij ↦
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (antitone_discrepancyValues A hij) zero_le_two)

private lemma exp_two_mul_discrepancyValues_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    0 ≤ Real.exp (2 * discrepancyValues A i) :=
  (Real.exp_pos _).le

private lemma prefixSum_sum_fin {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → Fin n → ℝ) :
    TauCeti.prefixSum k (∑ j ∈ s, f j) = ∑ j ∈ s, TauCeti.prefixSum k (f j) := by
  rw [TauCeti.prefixSum_def]
  simp_rw [Finset.sum_apply, TauCeti.prefixSum_def]
  exact Finset.sum_comm

private lemma tendsto_sum_range_iterate_lie (A B : Matrix (Fin n) (Fin n) ℂ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((j.factorial : ℝ)⁻¹ : ℂ) • Nat.iterate (fun X ↦ ⁅A, X⁆) j B)
      Filter.atTop (nhds (NormedSpace.exp A * B * NormedSpace.exp (-A))) := by
  let f : ℕ → Matrix (Fin n) (Fin n) ℂ := fun p ↦ (((p.factorial : ℝ)⁻¹ : ℂ) • A ^ p) * B
  let g : ℕ → Matrix (Fin n) (Fin n) ℂ := fun q ↦ ((q.factorial : ℝ)⁻¹ : ℂ) • (-A) ^ q
  let F : ℕ → Matrix (Fin n) (Fin n) ℂ := fun j ↦ ∑ kl ∈ Finset.antidiagonal j, f kl.1 * g kl.2
  have hF_step (j : ℕ) : ⁅A, F j⁆ = ((j + 1 : ℕ) : ℂ) • F (j + 1) := by
    have hsplit1 :
        ∑ kl ∈ Finset.antidiagonal (j + 1), (kl.1 : ℂ) • (f kl.1 * g kl.2) = A * F j := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, zero_smul, zero_add, F, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      simp only [f, Nat.factorial_succ, pow_succ', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
      congr 1
      push_cast
      have hne : (kl.1 : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero kl.1)
      field_simp
    have hsplit2 :
        ∑ kl ∈ Finset.antidiagonal (j + 1), (kl.2 : ℂ) • (f kl.1 * g kl.2) = F j * (-A) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, zero_smul, zero_add, F, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      simp only [g, Nat.factorial_succ, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_assoc]
      congr 1
      push_cast
      have hne : (kl.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero kl.2)
      field_simp
    have hsum :
        ((j + 1 : ℕ) : ℂ) • F (j + 1) =
          ∑ kl ∈ Finset.antidiagonal (j + 1), (kl.1 : ℂ) • (f kl.1 * g kl.2) +
            ∑ kl ∈ Finset.antidiagonal (j + 1), (kl.2 : ℂ) • (f kl.1 * g kl.2) := by
      simp only [F, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [← add_smul]
      have hadd : (kl.1 + kl.2 : ℕ) = j + 1 := Finset.mem_antidiagonal.mp hkl
      exact congrArg (· • (f kl.1 * g kl.2)) (by exact_mod_cast hadd.symm)
    rw [hsum, hsplit1, hsplit2, Ring.lie_def, mul_neg, sub_eq_add_neg]
  have hiter (j : ℕ) :
      ((j.factorial : ℝ)⁻¹ : ℂ) • Nat.iterate (fun X ↦ ⁅A, X⁆) j B = F j := by
    induction j with
    | zero => simp [F, f, g]
    | succ d ih =>
      push_cast at ih
      rw [Function.iterate_succ_apply', Nat.factorial_succ]
      push_cast
      rw [_root_.mul_inv_rev, mul_comm ((d.factorial : ℂ)⁻¹), mul_smul, Ring.lie_def, smul_sub,
        ← Matrix.mul_smul, ← Matrix.smul_mul, ← Ring.lie_def, ih, hF_step, smul_smul]
      push_cast
      have hne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
      rw [inv_mul_cancel₀ hne, one_smul]
  have hhasSum : HasSum F (NormedSpace.exp A * B * NormedSpace.exp (-A)) := by
    open scoped Matrix.Norms.Operator in
    exact (by
      have hf_norm : Summable fun p ↦ ‖f p‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_mul_le _ _) ?_
        exact (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) A).mul_right ‖B‖
      have hg_norm : Summable fun q ↦ ‖g q‖ :=
        NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (-A)
      have hf : Summable f := Summable.of_norm hf_norm
      have hg : Summable g := Summable.of_norm hg_norm
      have htsum : (∑' p, f p) * (∑' q, g q) = ∑' j, F j :=
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' hf_norm hf hg_norm hg
      have hF_sum : Summable F :=
        summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf hg_norm hg
      have hexpA : NormedSpace.exp A * B = ∑' p, f p := by
        rw [NormedSpace.exp_eq_tsum ℂ]
        exact ((NormedSpace.expSeries_summable' (𝕂 := ℂ) A).tsum_mul_right B).symm
      have hexpNegA : NormedSpace.exp (-A) = ∑' q, g q := by
        rw [NormedSpace.exp_eq_tsum ℂ]; rfl
      rw [hexpA, hexpNegA, htsum]
      exact hF_sum.hasSum)
  simp_rw [hiter]
  exact hhasSum.tendsto_sum_nat

private lemma isWeaklyMajorizedBy_singularValuesVec_iterate_lie
    (A B : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (Nat.iterate (fun X ↦ ⁅A, X⁆) j B))
      (fun i : Fin n ↦ (2 * discrepancyValues A i) ^ j * singularValuesVec B i) := by
  induction j with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using
      TauCeti.IsWeaklyMajorizedBy.refl (antitone_singularValuesVec B) (singularValuesVec_nonneg B)
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have hcomm := isWeaklyMajorizedBy_singularValuesVec_commutator_left A
      (Nat.iterate (fun X ↦ ⁅A, X⁆) d B)
    have hmul : TauCeti.IsWeaklyMajorizedBy
        ((2 : ℝ) • (discrepancyValues A * singularValuesVec (Nat.iterate (fun X ↦ ⁅A, X⁆) d B)))
        ((2 : ℝ) • (discrepancyValues A *
          fun i : Fin n ↦ (2 * discrepancyValues A i) ^ d * singularValuesVec B i)) := by
      refine (isWeaklyMajorizedBy_mul_left_of_antitone ih (antitone_discrepancyValues A)
        (discrepancyValues_nonneg A)).smul zero_le_two
    have htrans := hcomm.trans hmul
    convert htrans using 1
    ext i
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, pow_succ']
    ring

/-- **Exponential conjugation majorization**: for all $A, B \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}(e^A B e^{-A}) \prec_w$
$\boldsymbol{\sigma}(B) \exp(2 \boldsymbol{\delta}(A))$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_exp_mul_exp_neg
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.IsWeaklyMajorizedBy
      (singularValuesVec (NormedSpace.exp A * B * NormedSpace.exp (-A)))
      (singularValuesVec B * fun i ↦ Real.exp (2 * discrepancyValues A i)) := by
  have hanti_exp := antitone_exp_two_mul_discrepancyValues A
  have hnn_exp := exp_two_mul_discrepancyValues_nonneg A
  have hanti_rhs :
      Antitone (singularValuesVec B * fun i ↦ Real.exp (2 * discrepancyValues A i)) :=
    fun _ _ hij ↦ mul_le_mul (antitone_singularValuesVec B hij) (hanti_exp hij)
      (hnn_exp _) (singularValuesVec_nonneg B _)
  have hnn_rhs : 0 ≤ singularValuesVec B * fun i ↦ Real.exp (2 * discrepancyValues A i) :=
    fun i ↦ mul_nonneg (singularValuesVec_nonneg B i) (hnn_exp i)
  refine ⟨antitone_singularValuesVec _, hanti_rhs, singularValuesVec_nonneg _, hnn_rhs, fun k ↦ ?_⟩
  rw [← kyFanNorm_eq_prefixSum_singularValuesVec, ← TauCeti.prefixSum_min k]
  let S : ℕ → Matrix (Fin n) (Fin n) ℂ := fun N ↦
    ∑ j ∈ Finset.range N, ((j.factorial : ℝ)⁻¹ : ℂ) • Nat.iterate (fun X ↦ ⁅A, X⁆) j B
  have hS_bound (N : ℕ) :
      kyFanNorm (S N) k ≤
        TauCeti.prefixSum (min k n)
          (singularValuesVec B * fun i ↦ Real.exp (2 * discrepancyValues A i)) := by
    have hsum1 := (isWeaklyMajorizedBy_singularValuesVec_sum (Finset.range N)
      (fun j ↦ ((j.factorial : ℝ)⁻¹ : ℂ) • Nat.iterate (fun X ↦ ⁅A, X⁆) j B)).prefixSum_le k
    rw [← kyFanNorm_eq_prefixSum_singularValuesVec] at hsum1
    have hsum2 :
        TauCeti.prefixSum k
          (∑ j ∈ Finset.range N,
            singularValuesVec (((j.factorial : ℝ)⁻¹ : ℂ) • Nat.iterate (fun X ↦ ⁅A, X⁆) j B)) ≤
          TauCeti.prefixSum k
            (∑ j ∈ Finset.range N,
              (j.factorial : ℝ)⁻¹ •
                fun i : Fin n ↦ (2 * discrepancyValues A i) ^ j * singularValuesVec B i) := by
      rw [prefixSum_sum_fin, prefixSum_sum_fin]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hterm := (isWeaklyMajorizedBy_singularValuesVec_iterate_lie A B j).smul
        (show (0 : ℝ) ≤ (j.factorial : ℝ)⁻¹ by positivity)
      have hsmul :
          singularValuesVec (((j.factorial : ℝ)⁻¹ : ℂ) • Nat.iterate (fun X ↦ ⁅A, X⁆) j B) =
            (j.factorial : ℝ)⁻¹ • singularValuesVec (Nat.iterate (fun X ↦ ⁅A, X⁆) j B) := by
        simp [singularValuesVec_smul]
      rw [hsmul]
      exact hterm.prefixSum_le k
    have hsum3 :
        TauCeti.prefixSum k
          (∑ j ∈ Finset.range N,
            (j.factorial : ℝ)⁻¹ •
              fun i : Fin n ↦ (2 * discrepancyValues A i) ^ j * singularValuesVec B i) ≤
          TauCeti.prefixSum (min k n)
            (singularValuesVec B * fun i ↦ Real.exp (2 * discrepancyValues A i)) := by
      rw [← TauCeti.prefixSum_min k, TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      have hexp_le :
          ∑ j ∈ Finset.range N, (2 * discrepancyValues A i) ^ j / (j.factorial : ℝ) ≤
            Real.exp (2 * discrepancyValues A i) :=
        Real.sum_le_exp_of_nonneg (mul_nonneg zero_le_two (discrepancyValues_nonneg A i)) N
      have hrewrite :
          ∑ j ∈ Finset.range N, (j.factorial : ℝ)⁻¹ *
            ((2 * discrepancyValues A i) ^ j * singularValuesVec B i) =
            singularValuesVec B i *
              ∑ j ∈ Finset.range N, (2 * discrepancyValues A i) ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left hexp_le (singularValuesVec_nonneg B i)
    exact (hsum1.trans hsum2).trans hsum3
  have htend :
      Filter.Tendsto (fun N : ℕ ↦ kyFanNorm (S N) k) Filter.atTop
        (nhds (kyFanNorm (NormedSpace.exp A * B * NormedSpace.exp (-A)) k)) :=
    ((continuous_kyFanNorm_rect (p := n) (q := n) k).tendsto _).comp
      (tendsto_sum_range_iterate_lie A B)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hS_bound)

end ExponentialConjugation

/-! ### 2. Positive-definite conjugation bound -/

section PositiveDefiniteConjugation
variable {n : ℕ}

private lemma eigVal_pos_of_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (i : Fin n) :
    0 < eigVal hA.isHermitian i := by
  let eqC : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let k : Fin (Fintype.card (Fin n)) := ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩
  rw [eigVal_apply, ← hA.isHermitian.eigenvalues_apply_equivOfCardEq k]
  exact hA.eigenvalues_pos (eqC k)

private lemma exists_unitary_eigVal_diagonal {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    ∃ U : unitaryGroup (Fin n) ℂ,
      H = (U : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun i ↦ (eigVal hH i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  let π : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n))
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = π.symm j then 1 else 0
  have hP : P ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π.symm i)]
    · simp only [↓reduceIte, star_one, one_mul, Equiv.apply_eq_iff_eq]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  let PU : unitaryGroup (Fin n) ℂ := ⟨P, hP⟩
  have hconj : PU.1 * diagonal (fun i : Fin n ↦ (eigVal hH i : ℂ)) * PU.1ᴴ =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    ext i j
    change ∑ r : Fin n, (PU.1 * diagonal fun s : Fin n ↦ (eigVal hH s : ℂ)) i r *
        (PU.1ᴴ) r j = _
    rw [Finset.sum_eq_single (π i)]
    · simp only [PU, P, Matrix.of_apply, mul_diagonal, conjTranspose_apply, Equiv.symm_apply_apply,
        ↓reduceIte, one_mul, diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, star_one, mul_one, eigVal_apply,
          Matrix.IsHermitian.eigenvalues, π, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      · simp [hij, Ne.symm hij]
    · intro r _ hr
      have hne : i ≠ π.symm r := fun h ↦ hr (by rw [h, Equiv.apply_symm_apply])
      simp [PU, P, mul_diagonal, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let U : unitaryGroup (Fin n) ℂ := hH.eigenvectorUnitary * PU
  refine ⟨U, ?_⟩
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_lhs => rw [hspec, ← hconj]
  simp only [U, Submonoid.coe_mul, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]

private lemma inv_eq_of_unitary_diagonal {A : Matrix (Fin n) (Fin n) ℂ}
    {U : unitaryGroup (Fin n) ℂ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ (μ i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) :
    A⁻¹ = (U : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have hUU1 : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hUU2 : U.1 * U.1ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hdiag :
      diagonal (fun i : Fin n ↦ ((μ i)⁻¹ : ℂ)) * diagonal (fun i : Fin n ↦ (μ i : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hμ i).ne')
    · rfl
  refine Matrix.inv_eq_left_inv ?_
  calc (U.1 * diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) * U.1ᴴ) * A
      = U.1 * (diagonal (fun i ↦ ((μ i)⁻¹ : ℂ)) * (U.1ᴴ * U.1) *
          diagonal (fun i ↦ (μ i : ℂ))) * U.1ᴴ := by
        conv_lhs => rw [hA]
        simp only [Matrix.mul_assoc]
    _ = U.1 * 1 * U.1ᴴ := by rw [hUU1, mul_one, hdiag]
    _ = 1 := by rw [mul_one, hUU2]

private lemma singularValuesVec_inv_of_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    singularValuesVec A⁻¹ = fun i : Fin n ↦ (eigVal hA.isHermitian i.rev)⁻¹ := by
  obtain ⟨U, hU⟩ := exists_unitary_eigVal_diagonal hA.isHermitian
  have hinv := inv_eq_of_unitary_diagonal (eigVal_pos_of_posDef hA) hU
  let J : unitaryGroup (Fin n) ℂ := ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩
  have hinvJ :
      A⁻¹ = (U * J).1 * diagonal (fun i : Fin n ↦ (((eigVal hA.isHermitian i.rev)⁻¹ : ℝ) : ℂ)) *
        (J * star U).1 := by
    rw [hinv]
    have hJJ : J.1 * J.1 = 1 := exchangeMatrix_mul_self n ℂ
    have hdiagJ := exchangeMatrix_mul_diagonal_mul_exchangeMatrix
      (fun i : Fin n ↦ ((eigVal hA.isHermitian i)⁻¹ : ℂ))
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
    calc U.1 * (diagonal (fun i ↦ ((eigVal hA.isHermitian i)⁻¹ : ℂ)) * U.1ᴴ)
        = U.1 * ((J.1 * J.1) * diagonal (fun i ↦ ((eigVal hA.isHermitian i)⁻¹ : ℂ)) *
            ((J.1 * J.1) * U.1ᴴ)) := by
          rw [hJJ, one_mul, one_mul]
      _ = U.1 * (J.1 * ((J.1 * diagonal (fun i ↦ ((eigVal hA.isHermitian i)⁻¹ : ℂ)) * J.1) *
            (J.1 * U.1ᴴ))) := by
          simp only [Matrix.mul_assoc]
      _ = U.1 * (J.1 * (diagonal (fun i ↦ (((eigVal hA.isHermitian i.rev)⁻¹ : ℝ) : ℂ)) *
            (J.1 * U.1ᴴ))) := by
          rw [show (J.1 : Matrix (Fin n) (Fin n) ℂ) = exchangeMatrix n ℂ from rfl, hdiagJ]
          simp only [Complex.ofReal_inv]
  have hnn (i : Fin n) : 0 ≤ (eigVal hA.isHermitian i.rev)⁻¹ :=
    (inv_pos.mpr (eigVal_pos_of_posDef hA i.rev)).le
  have hanti : Antitone (fun i : Fin n ↦ (eigVal hA.isHermitian i.rev)⁻¹) := fun i j hij ↦
    inv_anti₀ (eigVal_pos_of_posDef hA i.rev)
      (antitone_eigVal hA.isHermitian (Fin.rev_le_rev.mpr hij))
  ext i
  rw [singularValuesVec_apply]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A⁻¹
    (fun r ↦ (eigVal hA.isHermitian r.rev)⁻¹) hnn hanti (U * J) (J * star U) hinvJ i

private lemma antitone_eigVal_div_rev {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    Antitone (fun i : Fin n ↦ eigVal hA.isHermitian i / eigVal hA.isHermitian i.rev) := by
  intro i j hij
  have h1 : eigVal hA.isHermitian j ≤ eigVal hA.isHermitian i :=
    antitone_eigVal hA.isHermitian hij
  have h2 : (eigVal hA.isHermitian j.rev)⁻¹ ≤ (eigVal hA.isHermitian i.rev)⁻¹ :=
    inv_anti₀ (eigVal_pos_of_posDef hA i.rev)
      (antitone_eigVal hA.isHermitian (Fin.rev_le_rev.mpr hij))
  simpa only [div_eq_mul_inv] using
    mul_le_mul h1 h2 (inv_pos.mpr (eigVal_pos_of_posDef hA j.rev)).le
      (eigVal_pos_of_posDef hA i).le

/-- **Positive-definite conjugation bound**: for $A \succ 0$ and $B \in M_n(\mathbb{C})$,
$\boldsymbol{\sigma}(A B A^{-1}) \prec_w \boldsymbol{\sigma}(B)
\frac{\boldsymbol{\lambda}^\downarrow(A)}{\boldsymbol{\lambda}^\uparrow(A)}$. -/
theorem isWeaklyMajorizedBy_singularValuesVec_posDef_conj
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A * B * A⁻¹))
      (singularValuesVec B *
        fun i ↦ eigVal hA.isHermitian i / eigVal hA.isHermitian i.rev) := by
  have hsvA : singularValuesVec A = eigVal hA.isHermitian := by
    ext i
    exact singularValuesVec_of_eigenvalues₀_nonneg hA.isHermitian
      hA.posSemidef.eigenvalues₀_nonneg i
  have hsvAinv : singularValuesVec A⁻¹ = fun i : Fin n ↦ (eigVal hA.isHermitian i.rev)⁻¹ :=
    singularValuesVec_inv_of_posDef hA
  have h1 : TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A * B * A⁻¹))
      (singularValuesVec A * singularValuesVec (B * A⁻¹)) := by
    rw [Matrix.mul_assoc]
    exact isWeaklyMajorizedBy_singularValuesVec_mul A (B * A⁻¹)
  have h2 : TauCeti.IsWeaklyMajorizedBy
      (singularValuesVec A * singularValuesVec (B * A⁻¹))
      (singularValuesVec A * (singularValuesVec B * singularValuesVec A⁻¹)) :=
    isWeaklyMajorizedBy_mul_left_of_antitone (isWeaklyMajorizedBy_singularValuesVec_mul B A⁻¹)
      (antitone_singularValuesVec A) (singularValuesVec_nonneg A)
  convert h1.trans h2 using 1
  rw [hsvA, hsvAinv]
  ext i
  simp only [Pi.mul_apply, div_eq_mul_inv]
  ring

end PositiveDefiniteConjugation

/-! ### 3. Counterexample disproof and sharp repair for eq. -/

section Opt12Counterexample

private lemma norm_toEuclideanLin_eq_kyFanNorm_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖toEuclideanCLM (𝕜 := ℂ) B‖ = kyFanNorm B 1 := by
  have h1 : kyFanNorm B 1 = (toEuclideanLin B).singularValues 0 := by
    simp [kyFanNorm_def, LinearMap.kyFanSum_def]
  rw [h1, ← coe_toEuclideanCLM_eq_toEuclideanLin,
    ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
  exact congrArg NNReal.toReal
    (ContinuousLinearMap.singularValue_zero (toEuclideanCLM (𝕜 := ℂ) B)).symm

private lemma pairedRotation_two_pi_div_four :
    pairedRotation 2 (Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • !![(1 : ℂ), -1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairedRotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]

private lemma half_sqrt_two_mul_self :
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hreal : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  simpa using congrArg (Complex.ofReal : ℝ → ℂ) hreal

private lemma norm_toEuclideanCLM_le_of_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 ≤ C ^ 2) :
    ‖toEuclideanCLM (𝕜 := ℂ) M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x ↦ ?_
  have hrow (i : Fin 2) :
      ‖toEuclideanCLM (𝕜 := ℂ) M x i‖ ^ 2 ≤
        (‖M i 0‖ ^ 2 + ‖M i 1‖ ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
    rw [toEuclideanCLM_apply_apply, Fin.sum_univ_two]
    have htri : ‖M i 0 * x 0 + M i 1 * x 1‖ ≤ ‖M i 0‖ * ‖x 0‖ + ‖M i 1‖ * ‖x 1‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have hsq : ‖M i 0 * x 0 + M i 1 * x 1‖ ^ 2 ≤
        (‖M i 0‖ * ‖x 0‖ + ‖M i 1‖ * ‖x 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖M i 0‖ * ‖x 1‖ - ‖M i 1‖ * ‖x 0‖)]
  have hx2 : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) x
  have hy2 : ‖toEuclideanCLM (𝕜 := ℂ) M x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have hr0 : ‖toEuclideanCLM (𝕜 := ℂ) M x 0‖ ^ 2 ≤ (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) * ‖x‖ ^ 2 := by
      simpa [hx2] using hrow 0
    have hr1 : ‖toEuclideanCLM (𝕜 := ℂ) M x 1‖ ^ 2 ≤ (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * ‖x‖ ^ 2 := by
      simpa [hx2] using hrow 1
    calc ‖toEuclideanCLM (𝕜 := ℂ) M x‖ ^ 2
        = ‖toEuclideanCLM (𝕜 := ℂ) M x 0‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℂ) M x 1‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ), Fin.sum_univ_two]
      _ ≤ (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2) * ‖x‖ ^ 2 +
            (‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * ‖x‖ ^ 2 := add_le_add hr0 hr1
      _ = (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) * ‖x‖ ^ 2 := by ring
      _ ≤ C ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      _ = (C * ‖x‖) ^ 2 := by ring
  exact le_of_sq_le_sq hy2 (mul_nonneg hC0 (norm_nonneg x))

/-- **Counterexample disproof for eq.**:
at $n = 2$ with $A = B = \mathrm{diag}(2, 1)$ and $V = Q = P = I_2$, the candidate pair
$(V R_2(\pi/4) Q^*, V R_2(\pi/4) P^*)$ fails to maximize the operator norm
$\|A U_1 B U_2^* A^{-1}\|_{(1)}$ over $\mathbf{U}(2) \times \mathbf{U}(2)$. -/
theorem not_isMaxOn_pairedRotation_posDef_conj :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 1]
    let V : unitaryGroup (Fin 2) ℂ := 1
    let Q : unitaryGroup (Fin 2) ℂ := 1
    let P : unitaryGroup (Fin 2) ℂ := 1
    let lam : Fin 2 → ℝ := ![2, 1]
    let d : Fin 2 → ℝ := ![2, 1]
    let R : unitaryGroup (Fin 2) ℂ :=
      ⟨pairedRotation 2 (Real.pi / 4), pairedRotation_mem_unitaryGroup 2 (Real.pi / 4)⟩
    let N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
      TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1
    A.PosDef ∧ Antitone lam ∧ Antitone d ∧ (∀ i, 0 ≤ d i) ∧
      A = V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ ∧
      B = Q.1 * diagonal (fun i ↦ (d i : ℂ)) * P.1ᴴ ∧
      ¬ IsMaxOn (fun p : unitaryGroup (Fin 2) ℂ × unitaryGroup (Fin 2) ℂ ↦
          N (toEuclideanLin (A * p.1.1 * B * p.2.1ᴴ * A⁻¹)))
        Set.univ (V * R * star Q, V * R * star P) := by
  intro A B V Q P lam d R N
  have hA : A.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hlam : Antitone lam := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hd_nn : ∀ i, 0 ≤ d i := by
    intro i; fin_cases i <;> norm_num [d]
  have hAeq : A = V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, V, lam]
  have hBeq : B = Q.1 * diagonal (fun i ↦ (d i : ℂ)) * P.1ᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Q, P, d]
  refine ⟨hA, hlam, hlam, hd_nn, hAeq, hBeq, ?_⟩
  intro hmax
  let J : unitaryGroup (Fin 2) ℂ := ⟨exchangeMatrix 2 ℂ, exchangeMatrix_mem_unitaryGroup 2 ℂ⟩
  have hle := hmax (Set.mem_univ (1, J))
  have hAinv : A⁻¹ = diagonal ![(1 / 2 : ℂ), 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := A * (V * R * star Q).1 * B * (V * R * star P).1ᴴ * A⁻¹
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := A * (1 : unitaryGroup (Fin 2) ℂ).1 * B * J.1ᴴ * A⁻¹
  have hM₀_eq : M₀ = !![(3 / 2 : ℂ), 1; 1 / 4, 3 / 2] := by
    let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    let R₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -1; 1, 1]
    let R₀' : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; -1, 1]
    have hR1 : R.1 = c • R₀ := pairedRotation_two_pi_div_four
    have hR1h : R.1ᴴ = c • R₀' := by
      rw [hR1, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, R₀']
    have hM₀' : M₀ = A * R.1 * B * R.1ᴴ * A⁻¹ := by simp [M₀, V, Q, P]
    rw [hM₀', hR1h, hR1, hAinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show c * c = (1 / 2 : ℂ) from half_sqrt_two_mul_self]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, R₀, R₀', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hM₀_bound : N (toEuclideanLin M₀) ≤ 3 := by
    rw [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, ← kyFanNorm_def,
      ← norm_toEuclideanLin_eq_kyFanNorm_one]
    refine norm_toEuclideanCLM_le_of_fin_two M₀ (by norm_num) ?_
    rw [hM₀_eq]
    norm_num [Matrix.of_apply]
  have hM₁_eq : M₁ = !![(0 : ℂ), 4; 1 / 2, 0] := by
    have hJ : J.1ᴴ = !![(0 : ℂ), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, exchangeMatrix_apply]
    simp only [M₁, OneMemClass.coe_one, mul_one, hJ, hAinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM₁_lower : 4 ≤ N (toEuclideanLin M₁) := by
    rw [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, ← kyFanNorm_def,
      ← norm_toEuclideanLin_eq_kyFanNorm_one]
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have happly : ‖toEuclideanCLM (𝕜 := ℂ) M₁ e₁‖ = 4 := by
      have hv : toEuclideanCLM (𝕜 := ℂ) M₁ e₁ = EuclideanSpace.single (0 : Fin 2) (4 : ℂ) := by
        ext i; fin_cases i <;> simp [e₁, hM₁_eq]
      rw [hv, show (EuclideanSpace.single (0 : Fin 2) (4 : ℂ) : EuclideanSpace ℂ (Fin 2)) =
          PiLp.single 2 (0 : Fin 2) (4 : ℂ) from rfl, PiLp.norm_single]
      norm_num
    have hle_op := (toEuclideanCLM (𝕜 := ℂ) M₁).le_opNorm e₁
    rw [he₁, mul_one, happly] at hle_op
    exact hle_op
  have h01 : N (toEuclideanLin M₁) ≤ N (toEuclideanLin M₀) := hle
  linarith

private lemma eigVal_eq_of_unitary_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {V : unitaryGroup (Fin n) ℂ} {lam : Fin n → ℝ} (hlam : Antitone lam)
    (hA_eq : A = V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ) :
    eigVal hA = lam := by
  let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℂ).map (UnitaryGroup.toLinearIsometryEquiv V)
  have hb_apply (r : Fin n) :
      b r = WithLp.toLp 2 ((V : Matrix (Fin n) (Fin n) ℂ).col r) := by
    simp [b]
  have hVV : V.1ᴴ * V.1 = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have heig (r : Fin n) : toEuclideanLin A (b r) = (lam r : ℂ) • b r := by
    rw [hb_apply r]
    have hvec : A *ᵥ V.1.col r = (lam r : ℂ) • V.1.col r := by
      have h1 : V.1ᴴ *ᵥ V.1.col r = Pi.single r 1 := by
        have hcol : V.1.col r = V.1 *ᵥ Pi.single r 1 := by ext k; simp
        rw [hcol, Matrix.mulVec_mulVec, hVV, one_mulVec]
      rw [hA_eq, ← Matrix.mulVec_mulVec (V.1.col r) (V.1 * _) V.1ᴴ, h1,
        ← Matrix.mulVec_mulVec (Pi.single r 1) V.1 _, Matrix.diagonal_mulVec_single, mul_one]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply, mul_comm]
    ext i
    simp [toLpLin_apply, hvec]
  have hsymm := isSymmetric_toEuclideanLin_iff.mpr hA
  ext i
  rw [eigVal_apply]
  exact (LinearMap.IsSymmetric.eigenvalues_cast hsymm finrank_euclideanSpace_fin
    finrank_euclideanSpace (Fintype.card_fin n).symm i).symm.trans
    (congr_fun (hsymm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hlam heig) i)

/-- **Sharp repair of eq.**:
for every $A \succ 0$ with ordered eigendecomposition $A = V \Lambda V^*$, every
$B \in M_n(\mathbb{C})$ with ordered SVD $B = Q D P^*$, and every unitarily invariant seminorm
$\vertiii{\cdot}$, the pair $(V Q^*, V J_n P^*)$ maximizes $\vertiii{A U_1 B U_2^* A^{-1}}$ over
$\mathbf{U}(n) \times \mathbf{U}(n)$. -/
theorem isMaxOn_exchange_posDef_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (V Q P : unitaryGroup (Fin n) ℂ) (lam d : Fin n → ℝ) (hlam : Antitone lam)
    (hA_eq : A = V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ)
    (hd_anti : Antitone d) (hd_nn : ∀ i, 0 ≤ d i)
    (hB_eq : B = Q.1 * diagonal (fun i ↦ (d i : ℂ)) * P.1ᴴ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) :
    let J : unitaryGroup (Fin n) ℂ := ⟨exchangeMatrix n ℂ, exchangeMatrix_mem_unitaryGroup n ℂ⟩
    IsMaxOn (fun p : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin n) ℂ ↦
        N (toEuclideanLin (A * p.1.1 * B * p.2.1ᴴ * A⁻¹)))
      Set.univ (V * star Q, V * J * star P) := by
  intro J ⟨U₁, U₂⟩ _
  have heig_lam : eigVal hA.isHermitian = lam :=
    eigVal_eq_of_unitary_diagonal hA.isHermitian hlam hA_eq
  have hlam_pos (i : Fin n) : 0 < lam i := by
    rw [← heig_lam]; exact eigVal_pos_of_posDef hA i
  have hAinv : A⁻¹ = V.1 * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * V.1ᴴ :=
    inv_eq_of_unitary_diagonal hlam_pos hA_eq
  have hsvB : singularValuesVec B = d := by
    ext i
    rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary B d hd_nn hd_anti Q
      (star P) (by simpa [Unitary.coe_star, star_eq_conjTranspose] using hB_eq) i
  let w : Fin n → ℝ := fun i ↦ d i * (lam i / lam i.rev)
  have hVV : V.1ᴴ * V.1 = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hQQ : Q.1ᴴ * Q.1 = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  have hPP : P.1ᴴ * P.1 = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self P
  have hJJ : J.1 * J.1 = 1 := exchangeMatrix_mul_self n ℂ
  have hJ_conj : J.1ᴴ = J.1 := exchangeMatrix_conjTranspose n ℂ
  have hopt_eq :
      A * (V * star Q).1 * B * (V * J * star P).1ᴴ * A⁻¹ =
        V.1 * diagonal (fun i : Fin n ↦ (w i : ℂ)) * (J * star V).1 := by
    have hdiagJ := exchangeMatrix_mul_diagonal_mul_exchangeMatrix
      (fun i : Fin n ↦ ((lam i)⁻¹ : ℂ))
    have hdiag_prod :
        diagonal (fun i : Fin n ↦ (lam i : ℂ)) * diagonal (fun i : Fin n ↦ (d i : ℂ)) *
          diagonal (fun i : Fin n ↦ ((lam i.rev)⁻¹ : ℂ)) =
          diagonal (fun i : Fin n ↦ (w i : ℂ)) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j
      simp only [diagonal_apply, w]
      split_ifs with hij
      · subst hij; push_cast; ring
      · rfl
    have hleft : A * (V * star Q).1 * B =
        V.1 * (diagonal (fun i ↦ (lam i : ℂ)) * diagonal (fun i ↦ (d i : ℂ))) * P.1ᴴ := by
      rw [hA_eq, hB_eq]
      simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.1ᴴ V.1, hVV, one_mul,
        ← Matrix.mul_assoc Q.1ᴴ Q.1, hQQ, one_mul]
    have hright : (V * J * star P).1ᴴ * A⁻¹ =
        P.1 * (J.1 * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ))) * V.1ᴴ := by
      rw [hAinv]
      simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_mul, conjTranspose_conjTranspose, hJ_conj, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.1ᴴ V.1, hVV, one_mul]
    calc A * (V * star Q).1 * B * (V * J * star P).1ᴴ * A⁻¹
        = (A * (V * star Q).1 * B) * ((V * J * star P).1ᴴ * A⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = V.1 * (diagonal (fun i ↦ (lam i : ℂ)) * diagonal (fun i ↦ (d i : ℂ))) *
            (P.1ᴴ * P.1) * (J.1 * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ))) * V.1ᴴ := by
          rw [hleft, hright]; simp only [Matrix.mul_assoc]
      _ = V.1 * (diagonal (fun i ↦ (lam i : ℂ)) * diagonal (fun i ↦ (d i : ℂ))) *
            ((J.1 * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * J.1) * J.1) * V.1ᴴ := by
          rw [hPP, mul_one]; simp only [Matrix.mul_assoc, hJJ, mul_one]
      _ = V.1 * (diagonal (fun i ↦ (lam i : ℂ)) * diagonal (fun i ↦ (d i : ℂ)) *
            diagonal (fun i ↦ ((lam i.rev)⁻¹ : ℂ))) * (J.1 * V.1ᴴ) := by
          rw [show (J.1 : Matrix (Fin n) (Fin n) ℂ) = exchangeMatrix n ℂ from rfl, hdiagJ]
          simp only [Matrix.mul_assoc]
      _ = V.1 * diagonal (fun i : Fin n ↦ (w i : ℂ)) * (J * star V).1 := by
          rw [hdiag_prod]; simp [Unitary.coe_star, star_eq_conjTranspose]
  have hw_nn (i : Fin n) : 0 ≤ w i :=
    mul_nonneg (hd_nn i) (div_nonneg (hlam_pos i).le (hlam_pos i.rev).le)
  have hw_anti : Antitone w := fun i j hij ↦ by
    have hdiv := antitone_eigVal_div_rev hA hij
    rw [heig_lam] at hdiv
    exact mul_le_mul (hd_anti hij) hdiv (div_nonneg (hlam_pos j).le (hlam_pos j.rev).le)
      (hd_nn i)
  have hsv_opt :
      singularValuesVec (A * (V * star Q).1 * B * (V * J * star P).1ᴴ * A⁻¹) = w := by
    ext i
    rw [singularValuesVec_apply]
    exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary _ w hw_nn hw_anti
      V (J * star V) hopt_eq i
  have hwm := isWeaklyMajorizedBy_singularValuesVec_posDef_conj A (U₁.1 * B * U₂.1ᴴ) hA
  have hwm' :
      TauCeti.IsWeaklyMajorizedBy (singularValuesVec (A * U₁.1 * B * U₂.1ᴴ * A⁻¹)) w := by
    have hB_inv : singularValuesVec (U₁.1 * B * U₂.1ᴴ) = d := by
      rw [Matrix.mul_assoc, singularValuesVec_unitary_mul,
        show U₂.1ᴴ = (star U₂ : unitaryGroup (Fin n) ℂ).1 by
          simp [Unitary.coe_star, star_eq_conjTranspose],
        singularValuesVec_mul_unitary, hsvB]
    have hrhs_eq :
        singularValuesVec (U₁.1 * B * U₂.1ᴴ) *
          (fun i ↦ eigVal hA.isHermitian i / eigVal hA.isHermitian i.rev) = w := by
      rw [hB_inv, heig_lam]; rfl
    rw [hrhs_eq] at hwm
    simpa only [Matrix.mul_assoc] using hwm
  refine N.map_le_of_kyFanSum_le fun k ↦ ?_
  rw [← kyFanNorm_def, ← kyFanNorm_def, kyFanNorm_eq_prefixSum_singularValuesVec,
    kyFanNorm_eq_prefixSum_singularValuesVec, hsv_opt]
  exact hwm'.prefixSum_le k

/-- Non-diagonal $n = 2$ joint witness verifying `isMaxOn_exchange_posDef_conj` and refuting
`opt12` with all factor unitaries $V, Q, P \ne I_2$ and non-diagonal matrices $A, B$. -/
theorem witness_posDef_conj_two :
    let V : unitaryGroup (Fin 2) ℂ :=
      ⟨pairedRotation 2 (Real.pi / 4), pairedRotation_mem_unitaryGroup 2 (Real.pi / 4)⟩
    let Q : unitaryGroup (Fin 2) ℂ :=
      ⟨exchangeMatrix 2 ℂ, exchangeMatrix_mem_unitaryGroup 2 ℂ⟩
    let P : unitaryGroup (Fin 2) ℂ := V
    let J : unitaryGroup (Fin 2) ℂ := Q
    let lam : Fin 2 → ℝ := ![3, 1]
    let d : Fin 2 → ℝ := ![4, 2]
    let A : Matrix (Fin 2) (Fin 2) ℂ := V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ
    let B : Matrix (Fin 2) (Fin 2) ℂ := Q.1 * diagonal (fun i ↦ (d i : ℂ)) * P.1ᴴ
    let N : TauCeti.UnitarilyInvariantSeminorm ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
      TauCeti.UnitarilyInvariantSeminorm.kyFan ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1
    V ≠ 1 ∧ Q ≠ 1 ∧ P ≠ 1 ∧ A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ A.PosDef ∧
      IsMaxOn (fun p : unitaryGroup (Fin 2) ℂ × unitaryGroup (Fin 2) ℂ ↦
          N (toEuclideanLin (A * p.1.1 * B * p.2.1ᴴ * A⁻¹)))
        Set.univ (V * star Q, V * J * star P) ∧
      ¬ IsMaxOn (fun p : unitaryGroup (Fin 2) ℂ × unitaryGroup (Fin 2) ℂ ↦
          N (toEuclideanLin (A * p.1.1 * B * p.2.1ᴴ * A⁻¹)))
        Set.univ (V * V * star Q, V * V * star P) := by
  intro V Q P J lam d A B N
  have hV_ne : V ≠ 1 := by
    intro h
    have h00 := congrArg (fun U : unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h
    have hrev : (0 : Fin 2) ≠ Fin.rev 0 := by decide
    simp only [V, OneMemClass.coe_one, Matrix.one_apply, ↓reduceIte, pairedRotation_apply, hrev]
      at h00
    have hre := congrArg Complex.re h00
    simp only [Real.cos_pi_div_four, Complex.ofReal_re, Complex.one_re] at hre
    have hsq : Real.sqrt 2 = 2 := by linarith
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hQ_ne : Q ≠ 1 := by
    intro h
    have h00 := congrArg (fun U : unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) h
    simp [Q, exchangeMatrix_apply] at h00
  let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  let V₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -1; 1, 1]
  let V₀' : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; -1, 1]
  have hV_eq : V.1 = c • V₀ := pairedRotation_two_pi_div_four
  have hVh_eq : V.1ᴴ = c • V₀' := by
    rw [hV_eq, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [V₀, V₀']
  have hA_val : A = !![(2 : ℂ), 1; 1, 2] := by
    change V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ = _
    rw [hVh_eq, hV_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show c * c = (1 / 2 : ℂ) from half_sqrt_two_mul_self]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam, V₀, V₀', Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hA01 : A 0 1 ≠ 0 := by rw [hA_val]; norm_num
  have hB01 : B 0 1 ≠ 0 := by
    have hQ01 : Q.1 = !![(0 : ℂ), 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, exchangeMatrix_apply]
    have hB_eq : B = c • (Q.1 * diagonal (fun i ↦ (d i : ℂ)) * V₀') := by
      change Q.1 * diagonal (fun i ↦ (d i : ℂ)) * V.1ᴴ = _
      rw [hVh_eq, Matrix.mul_smul]
    have hB01_eq : B 0 1 = ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hB_eq, Matrix.smul_apply, hQ01]
      simp only [d, V₀', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, diagonal_apply, ↓reduceIte,
        zero_ne_one, one_ne_zero, mul_zero, mul_one, zero_add, add_zero, smul_eq_mul, c]
      push_cast; ring
    rw [hB01_eq]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hVV : V.1ᴴ * V.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hV1 : V.1 * V.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  have hA_pd : A.PosDef := by
    rw [show A = V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ from rfl]
    refine PosDef.mul_mul_conjTranspose_same ?_ fun u v huv ↦ by
      have h' := congrArg (· ᵥ* V.1ᴴ) huv
      simpa [vecMul_vecMul, hV1] using h'
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [lam]
  have hlam : Antitone lam := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hd_anti : Antitone d := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  have hd_nn : ∀ i, 0 ≤ d i := by
    intro i; fin_cases i <;> norm_num [d]
  have hmax := isMaxOn_exchange_posDef_conj A B hA_pd V Q P lam d hlam rfl hd_anti hd_nn rfl N
  refine ⟨hV_ne, hQ_ne, hV_ne, hA01, hB01, hA_pd, hmax, fun hbad ↦ ?_⟩
  have hle := hbad (Set.mem_univ (V * star Q, V * J * star P))
  have hQQ : Q.1ᴴ * Q.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self Q
  have hPP : P.1ᴴ * P.1 = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self P
  have hAinv' : A⁻¹ = V.1 * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) * V.1ᴴ :=
    inv_eq_of_unitary_diagonal (fun i ↦ by fin_cases i <;> norm_num [lam]) rfl
  let Mbad := A * (V * V * star Q).1 * B * (V * V * star P).1ᴴ * A⁻¹
  let Cbad := diagonal (fun i ↦ (lam i : ℂ)) * V.1 * diagonal (fun i ↦ (d i : ℂ)) *
    V.1ᴴ * diagonal (fun i ↦ ((lam i)⁻¹ : ℂ))
  have hMbad_eq : Mbad = V.1 * Cbad * V.1ᴴ := by
    dsimp only [Mbad, Cbad]
    conv_lhs => rw [show A = V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ from rfl,
      show B = Q.1 * diagonal (fun i ↦ (d i : ℂ)) * P.1ᴴ from rfl, hAinv']
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.1ᴴ V.1, hVV, one_mul,
      ← Matrix.mul_assoc Q.1ᴴ Q.1, hQQ, one_mul,
      ← Matrix.mul_assoc P.1ᴴ P.1, hPP, one_mul,
      ← Matrix.mul_assoc V.1ᴴ V.1, hVV, one_mul]
  have hCbad_val : Cbad = !![(3 : ℂ), 3; 1 / 3, 3] := by
    dsimp only [Cbad]
    rw [hVh_eq, hV_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show c * c = (1 / 2 : ℂ) from half_sqrt_two_mul_self]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam, d, V₀, V₀', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hbad_bound : N (toEuclideanLin Mbad) ≤ 6 := by
    rw [hMbad_eq, TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, ← kyFanNorm_def,
      show V.1 * Cbad * V.1ᴴ = (V.1 * Cbad) * (star V : unitaryGroup (Fin 2) ℂ).1 by
        simp [Unitary.coe_star, star_eq_conjTranspose],
      kyFanNorm_mul_unitary, kyFanNorm_unitary_mul, ← norm_toEuclideanLin_eq_kyFanNorm_one]
    refine norm_toEuclideanCLM_le_of_fin_two Cbad (by norm_num) ?_
    rw [hCbad_val]; norm_num [Matrix.of_apply]
  let Mopt := A * (V * star Q).1 * B * (V * J * star P).1ᴴ * A⁻¹
  have hopt_lower : 12 ≤ N (toEuclideanLin Mopt) := by
    let Copt := diagonal (fun i ↦ (lam i : ℂ)) * diagonal (fun i ↦ (d i : ℂ)) * J.1 *
      diagonal (fun i ↦ ((lam i)⁻¹ : ℂ))
    have hMopt_eq : Mopt = V.1 * Copt * V.1ᴴ := by
      dsimp only [Mopt, Copt]
      conv_lhs => rw [show A = V.1 * diagonal (fun i ↦ (lam i : ℂ)) * V.1ᴴ from rfl,
        show B = Q.1 * diagonal (fun i ↦ (d i : ℂ)) * P.1ᴴ from rfl, hAinv']
      simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.1ᴴ V.1, hVV, one_mul,
        ← Matrix.mul_assoc Q.1ᴴ Q.1, hQQ, one_mul,
        ← Matrix.mul_assoc P.1ᴴ P.1, hPP, one_mul,
        ← Matrix.mul_assoc V.1ᴴ V.1, hVV, one_mul]
      simp only [J, Q, exchangeMatrix_conjTranspose]
    have hCopt_val : Copt = !![(0 : ℂ), 12; 2 / 3, 0] := by
      have hJ_val : J.1 = !![(0 : ℂ), 1; 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, Q, exchangeMatrix_apply]
      dsimp only [Copt]; rw [hJ_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lam, d, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hMopt_eq, TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, ← kyFanNorm_def,
      show V.1 * Copt * V.1ᴴ = (V.1 * Copt) * (star V : unitaryGroup (Fin 2) ℂ).1 by
        simp [Unitary.coe_star, star_eq_conjTranspose],
      kyFanNorm_mul_unitary, kyFanNorm_unitary_mul, ← norm_toEuclideanLin_eq_kyFanNorm_one]
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have happly : ‖toEuclideanCLM (𝕜 := ℂ) Copt e₁‖ = 12 := by
      have hv : toEuclideanCLM (𝕜 := ℂ) Copt e₁ = EuclideanSpace.single (0 : Fin 2) (12 : ℂ) := by
        ext i; fin_cases i <;> simp [e₁, hCopt_val]
      rw [hv, show (EuclideanSpace.single (0 : Fin 2) (12 : ℂ) : EuclideanSpace ℂ (Fin 2)) =
          PiLp.single 2 (0 : Fin 2) (12 : ℂ) from rfl, PiLp.norm_single]
      norm_num
    have hle_op := (toEuclideanCLM (𝕜 := ℂ) Copt).le_opNorm e₁
    rw [he₁, mul_one, happly] at hle_op
    exact hle_op
  have hle' : N (toEuclideanLin Mopt) ≤ N (toEuclideanLin Mbad) := hle
  linarith

end Opt12Counterexample

end Papers.arxiv_2111_11855
