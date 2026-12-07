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

public import Papers.arxiv_2105_13647.Waterfilling

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.FiniteDiagonal

/-!
# Analog Beamforming Reduction: Proposition 3

This module formalizes Proposition 3 of Section III.C (Eqs. (29)–(30), problem `(P4')`) from
`arXiv:2105.13647v5`, showing that for any semi-unitary analog combiner/precoder `(W_RF, F_RF)`,
`R_max(W_RFᴴ H F_RF) ≤ R_max(H)`, with equality achieved by truncated SVD columns
`W_hat = [U]_{:, 1:rRF}` and `F_hat = [V]_{:, 1:tRF}`.

## Main declarations

- `proposition3_le`: `R_max(W_RFᴴ H F_RF) ≤ R_max(H)` for semi-unitary `(W_RF, F_RF)` (Eq. (29)).
- `proposition3_gram_eq_diagonal`: diagonal Gram identity for `H_eff_hat * H_eff_hatᴴ` (Eq. (30)).
- `proposition3_eq_svd_truncation`: exact optimality of truncated SVD analog beamformers
  for `(P4')`.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-- Proposition 3 inequality (Eq. (29)): for any semi-unitary analog combiner `W_RF` and analog
precoder `F_RF`, the maximum supportable spectral efficiency of the effective channel
`W_RFᴴ H F_RF` cannot exceed `R_max(H)`.

Follows the paper's feasible-pair lifting proof: every baseband pair `(W_BB, F_BB)` feasible for
`W_RFᴴ H F_RF` lifts to `(W_RF * W_BB, F_RF * F_BB)` achieving the exact same spectral efficiency
under `H`. -/
theorem proposition3_le {r t rRF tRF : Type*} [Fintype r] [Fintype t] [Fintype rRF] [Fintype tRF]
    [DecidableEq rRF] [DecidableEq tRF]
    {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx) (Ns : ℕ) (H : Matrix r t ℂ)
    {W_RF : Matrix r rRF ℂ} {F_RF : Matrix t tRF ℂ}
    (hW : IsSemiUnitary W_RF) (hF : IsSemiUnitary F_RF) :
    maxSpectralEfficiency σSq Ptx Ns (effectiveChannel W_RF H F_RF) ≤
      maxSpectralEfficiency σSq Ptx Ns H := by
  classical
  let S_eff := { x : ℝ | ∃ (W_BB : Matrix rRF (Fin Ns) ℂ) (F_BB : Matrix tRF (Fin Ns) ℂ),
    (W_BBᴴ * W_BB).PosDef ∧ frobeniusNormSq F_BB ≤ Ptx ∧
    x = spectralEfficiency σSq (effectiveChannel W_RF H F_RF) W_BB F_BB }
  let S_tot := { x : ℝ | ∃ (W : Matrix r (Fin Ns) ℂ) (F : Matrix t (Fin Ns) ℂ),
    (Wᴴ * W).PosDef ∧ frobeniusNormSq F ≤ Ptx ∧ x = spectralEfficiency σSq H W F }
  have hsub : S_eff ⊆ S_tot := by
    rintro x ⟨W_BB, F_BB, hW_BB, hF_BB, rfl⟩
    refine ⟨W_RF * W_BB, F_RF * F_BB,
      (posDef_conjTranspose_mul_of_isSemiUnitary hW W_BB).mpr hW_BB, ?_, ?_⟩
    · rw [frobeniusNormSq_mul_of_isSemiUnitary hF F_BB]
      exact hF_BB
    · rw [← hybridSpectralEfficiency_eq_of_semiUnitary σSq H hW, hybridSpectralEfficiency_def]
  have htot_bdd : BddAbove S_tot := by
    refine ⟨∑ ℓ : Fin Ns, Real.logb 2 (1 + Ptx / σSq * (singularValueOf H ℓ) ^ 2), ?_⟩
    rintro x ⟨W, F, hW', hF', rfl⟩
    obtain ⟨p, hp, hsum, hle⟩ := spectralEfficiency_le_waterfillingRate_of_svd hσ H hW' F
    have hup : waterfillingRate σSq Ns H p ≤
        ∑ ℓ : Fin Ns, Real.logb 2 (1 + Ptx / σSq * (singularValueOf H ℓ) ^ 2) := by
      rw [waterfillingRate_def]
      refine Finset.sum_le_sum fun ℓ _ ↦ Real.logb_le_logb_of_le (by norm_num) ?_ ?_
      · have : 0 ≤ p ℓ / σSq * (singularValueOf H ℓ) ^ 2 :=
          mul_nonneg (div_nonneg (hp ℓ) hσ.le) (sq_nonneg _)
        linarith
      · have hp_le : p ℓ ≤ Ptx :=
          (Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ ℓ)).trans (hsum.le.trans hF')
        gcongr
    exact hle.trans hup
  rw [maxSpectralEfficiency_def, maxSpectralEfficiency_def]
  change sSup S_eff ≤ sSup S_tot
  by_cases hne : S_eff.Nonempty
  · exact csSup_le_csSup htot_bdd hne hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases htot_ne : S_tot.Nonempty
    · obtain ⟨_, W, _, hW', _, _⟩ := htot_ne
      have h0_mem : (0 : ℝ) ∈ S_tot := by
        refine ⟨W, 0, hW', ?_, ?_⟩
        · simpa [frobeniusNormSq_def] using hP
        · simp [spectralEfficiency_def]
      exact le_csSup htot_bdd h0_mem
    · rw [Set.not_nonempty_iff_eq_empty.mp htot_ne, Real.sSup_empty]

/-- Proposition 3 Gram matrix identity (Eq. (30)): for an SVD `H = U S Vᴴ` and truncated analog
beamformers `W_hat = [U]_{:, 1:rRF}` and `F_hat = [V]_{:, 1:tRF}`, the Gram matrix
`H_eff_hat * H_eff_hatᴴ` is diagonal with `(n, n)` entry `σ_n(H)^2` for `n < min rRF tRF` and
`0` otherwise. -/
theorem proposition3_gram_eq_diagonal {r t : Type*} [Fintype r] [Fintype t]
    [DecidableEq t] {rRF tRF : ℕ}
    (hrRF : rRF ≤ Fintype.card r) (htRF : tRF ≤ Fintype.card t)
    {H : Matrix r t ℂ} {U : Matrix r (Fin (Fintype.card r)) ℂ}
    {V : Matrix t (Fin (Fintype.card t)) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hH : H = U * Matrix.of (fun (i : Fin (Fintype.card r)) (j : Fin (Fintype.card t)) ↦
      if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) * Vᴴ) :
    let W_hat := svdTruncCols U (Fin.castLEEmb hrRF)
    let F_hat := svdTruncCols V (Fin.castLEEmb htRF)
    let H_eff_hat := effectiveChannel W_hat H F_hat
    H_eff_hat * H_eff_hatᴴ =
      Matrix.diagonal (fun n : Fin rRF ↦
        if (n : ℕ) < min rRF tRF then (singularValueOf H n : ℂ) ^ 2 else 0) := by
  classical
  intro W_hat F_hat H_eff_hat
  have heff : H_eff_hat = Matrix.of (fun (i : Fin rRF) (j : Fin tRF) ↦
      if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) :=
    effectiveChannel_svd_trunc hU hV hH hrRF htRF
  rw [heff]
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.diagonal_apply, RCLike.star_def]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, lt_min_iff, i.isLt, true_and]
    by_cases hi : (i : ℕ) < tRF
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp only [↓reduceIte, Complex.conj_ofReal, sq]
      · intro j _ hj
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (i : ℕ) ≠ (j : ℕ) := by omega
      simp [hne]
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hik (Fin.ext (hij.trans h.symm))
      simp [hij, hkj]
    · simp [hij]

/-- Proposition 3 optimality (Eq. (29) equality): the truncated SVD analog combiner
`W_hat = [U]_{:, 1:rRF}` and precoder `F_hat = [V]_{:, 1:tRF}` are semi-unitary and achieve
`R_max(W_hatᴴ H F_hat) = R_max(H)` whenever `Ns ≤ min rRF tRF`. -/
theorem proposition3_eq_svd_truncation {r t : Type*} [Fintype r] [Fintype t]
    [DecidableEq t] {rRF tRF Ns : ℕ}
    (hrRF : rRF ≤ Fintype.card r) (htRF : tRF ≤ Fintype.card t)
    (hNs : Ns ≤ min rRF tRF) {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    {H : Matrix r t ℂ} {U : Matrix r (Fin (Fintype.card r)) ℂ}
    {V : Matrix t (Fin (Fintype.card t)) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hH : H = U * Matrix.of (fun (i : Fin (Fintype.card r)) (j : Fin (Fintype.card t)) ↦
      if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) * Vᴴ) :
    let W_hat := svdTruncCols U (Fin.castLEEmb hrRF)
    let F_hat := svdTruncCols V (Fin.castLEEmb htRF)
    IsSemiUnitary W_hat ∧ IsSemiUnitary F_hat ∧
      maxSpectralEfficiency σSq Ptx Ns (effectiveChannel W_hat H F_hat) =
        maxSpectralEfficiency σSq Ptx Ns H := by
  classical
  intro W_hat F_hat
  refine ⟨isSemiUnitary_svdTruncCols hU (Fin.castLEEmb hrRF),
    isSemiUnitary_svdTruncCols hV (Fin.castLEEmb htRF), ?_⟩
  have heff : effectiveChannel W_hat H F_hat =
      Matrix.of (fun (i : Fin rRF) (j : Fin tRF) ↦
        if (i : ℕ) = (j : ℕ) then (singularValueOf H j : ℂ) else 0) := by
    rw [effectiveChannel_svd_trunc hU hV hH hrRF htRF]
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · rfl
  have hsv : ∀ ℓ : Fin Ns,
      singularValueOf (effectiveChannel W_hat H F_hat) ℓ = singularValueOf H ℓ := by
    intro ℓ
    have hℓ : (ℓ : ℕ) < min tRF rRF := by omega
    rw [singularValueOf_def, heff, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    let T := Matrix.toLin (EuclideanSpace.basisFun (Fin tRF) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin rRF) ℂ).toBasis
      (Matrix.of fun (i : Fin rRF) (j : Fin tRF) ↦
        if (i : ℕ) = (j : ℕ) then (singularValueOf H j : ℂ) else 0)
    change T.singularValues ℓ = singularValueOf H ℓ
    have hT : (T.toContinuousLinearMap :
        EuclideanSpace ℂ (Fin tRF) →ₗ[ℂ] EuclideanSpace ℂ (Fin rRF)) = T := rfl
    have hclm := ContinuousLinearMap.singularValue_eq_linearMap_singularValues
      T.toContinuousLinearMap (ℓ : ℕ)
    rw [hT] at hclm
    rw [← hclm]
    have hdiag := Matrix.singularValue_toLin_of_ite_val_eq
      (EuclideanSpace.basisFun (Fin tRF) ℂ) (EuclideanSpace.basisFun (Fin rRF) ℂ)
      (fun k : ℕ ↦ (singularValueOf H k : ℂ)) (Equiv.refl (Fin (min tRF rRF)))
      (fun a b hab ↦ by
        simp only [Equiv.refl_apply, Complex.norm_real,
          Real.norm_of_nonneg (singularValueOf_nonneg H _)]
        exact singularValueOf_antitone H hab)
      ⟨ℓ, hℓ⟩
    have hcoe := congrArg NNReal.toReal hdiag
    simpa [T, Real.norm_of_nonneg (singularValueOf_nonneg H ℓ)] using hcoe
  have hNs_rRF : Ns ≤ Fintype.card (Fin rRF) := by rw [Fintype.card_fin]; omega
  have hNs_tRF : Ns ≤ Fintype.card (Fin tRF) := by rw [Fintype.card_fin]; omega
  have hNs_r : Ns ≤ Fintype.card r := by omega
  have hNs_t : Ns ≤ Fintype.card t := by omega
  exact maxSpectralEfficiency_eq_of_singularValues_eq hσ hP hNs_rRF hNs_tRF hNs_r hNs_t hsv

end Papers.arxiv_2105_13647

end
