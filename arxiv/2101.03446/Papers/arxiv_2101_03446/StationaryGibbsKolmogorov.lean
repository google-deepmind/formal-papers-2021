module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.StationaryGibbsIBP
public import Papers.arxiv_2101_03446.GibbsMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backward Kolmogorov Proof of Stationary Gibbs Invariance (`C^3` and `C^1` Potentials)

Combines the classical Feynman–Kac / backward Kolmogorov equation from
`PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovClassical` with
the phase-space integration by parts in `StationaryGibbsIBP` to establish Gibbs invariance on
`C_c^∞(Euc2 d)`:
* `integral_uldFlow_exp_neg_uldHamiltonian_eq_of_smooth`: for `C^3` potentials `g` with globally
  bounded `D²(∇g)`.
* `integral_uldFlow_exp_neg_uldHamiltonian_eq` and `integral_uldGibbs_uldFlow_eq_of_smooth`: lifted
  to arbitrary `HasC1ULDBounds m M g` potentials via Gaussian mollification (`gaussianSmooth ε g`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section SmoothKolmogorovHelpers

private lemma uldDiffMat_inl_left (d : ℕ) (γ u : ℝ) (i : Fin d) (l : Fin (d + d)) :
    uldDiffMat d γ u (finSumFinEquiv (Sum.inl i)) l = 0 := by
  obtain ⟨sl, rfl⟩ := finSumFinEquiv.surjective l
  simp only [uldDiffMat_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases sl <;> simp

private lemma uldDiffMat_inr_inl (d : ℕ) (γ u : ℝ) (j i : Fin d) :
    uldDiffMat d γ u (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl i)) = 0 := by
  simp only [uldDiffMat_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma uldDiffMat_inr_inr (d : ℕ) (γ u : ℝ) (j l : Fin d) :
    uldDiffMat d γ u (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr l)) =
      if j = l then γ * u else 0 := by
  simp only [uldDiffMat_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

private lemma single_inl_eq_euc2SumEquiv (d : ℕ) (i : Fin d) :
    EuclideanSpace.single (finSumFinEquiv (Sum.inl i)) (1 : ℝ) =
      euc2SumEquiv d (vec2 (EuclideanSpace.single i 1) 0) := by
  ext k
  obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
  rw [euc2SumEquiv_apply, Equiv.symm_apply_apply]
  cases sk <;>
    simp only [EuclideanSpace.single, PiLp.single_apply, finSumFinEquiv.injective.eq_iff,
      Sum.elim_inl, Sum.elim_inr, vec2_zero, vec2_one, PiLp.zero_apply, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte]

private lemma single_inr_eq_euc2SumEquiv (d : ℕ) (j : Fin d) :
    EuclideanSpace.single (finSumFinEquiv (Sum.inr j)) (1 : ℝ) =
      euc2SumEquiv d (vec2 0 (EuclideanSpace.single j 1)) := by
  ext k
  obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
  rw [euc2SumEquiv_apply, Equiv.symm_apply_apply]
  cases sk <;>
    simp only [EuclideanSpace.single, PiLp.single_apply, finSumFinEquiv.injective.eq_iff,
      Sum.elim_inl, Sum.elim_inr, vec2_zero, vec2_one, PiLp.zero_apply, Sum.inr.injEq,
      reduceCtorEq, ↓reduceIte]

private lemma kolmogorovOperator_uld_eq {d : ℕ} (γ u : ℝ) (g : Euc d → ℝ)
    {v : Euc (d + d) → ℝ} {u₀ : Euc2 d → ℝ}
    (hv_c2 : ContDiff ℝ 2 v) (heq : u₀ = v ∘ euc2SumEquiv d) (s : ℝ) (z : Euc2 d) :
    kolmogorovOperator (uldDiffMat d γ u)
        (fun y ↦ euc2SumEquiv d (uldDrift γ u g ((euc2SumEquiv d).symm y))) s
        (euc2SumEquiv d z) (v (euc2SumEquiv d z)) (gradient v (euc2SumEquiv d z))
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v) s (euc2SumEquiv d z)) =
      (∑ i : Fin d, z 1 i * fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0)) +
      (∑ j : Fin d, (-u * gradient g (z 0) j) *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1))) +
      (∑ j : Fin d, (-γ * z 1 j * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) +
        (γ * u) * fderiv ℝ (fderiv ℝ u₀) z
          (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1)))) := by
  let E := euc2SumEquiv d
  have hfE : ∀ w : Euc2 d,
      fderiv ℝ (E : Euc2 d → Euc (d + d)) w = (E : Euc2 d →L[ℝ] Euc (d + d)) := fun _ ↦
    E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  have hfd_eq : ∀ ξ : Euc2 d, fderiv ℝ v (E z) (E ξ) = fderiv ℝ u₀ z ξ := fun ξ ↦ by
    rw [heq, fderiv_comp z (hv_c2.differentiable (by norm_num) (E z))
      E.toContinuousLinearEquiv.differentiableAt, ContinuousLinearMap.comp_apply, hfE z]
    rfl
  have hfd2_eq : ∀ ξ₁ ξ₂ : Euc2 d,
      fderiv ℝ (fderiv ℝ v) (E z) (E ξ₁) (E ξ₂) = fderiv ℝ (fderiv ℝ u₀) z ξ₁ ξ₂ :=
    fun ξ₁ ξ₂ ↦ by
      rw [heq]
      have hc := fderiv_fderiv_comp_apply (g := v) (f := E) (x := z)
        hv_c2.contDiffAt E.toContinuousLinearEquiv.contDiff.contDiffAt ξ₁ ξ₂
      have hfE_fn :
          fderiv ℝ (E : Euc2 d → Euc (d + d)) = fun _ ↦ (E : Euc2 d →L[ℝ] Euc (d + d)) :=
        funext hfE
      have hlin2 : fderiv ℝ (fderiv ℝ (E : Euc2 d → Euc (d + d))) z ξ₁ ξ₂ = 0 := by
        rw [hfE_fn]
        have h0 : fderiv ℝ (fun _ : Euc2 d ↦ (E : Euc2 d →L[ℝ] Euc (d + d))) z = 0 :=
          (hasFDerivAt_const (E : Euc2 d →L[ℝ] Euc (d + d)) z).fderiv
        rw [h0]
        simp
      rw [hlin2, hfE z, map_zero, add_zero] at hc
      exact hc.symm
  simp only [kolmogorovOperator_apply, inner_gradient_left,
    TauCeti.PDE.spatialHessianMatrix_apply]
  have hdrift : fderiv ℝ v (E z) (E (uldDrift γ u g (E.symm (E z)))) =
      (∑ i : Fin d, z 1 i * fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0)) +
      ∑ j : Fin d, (-γ * z 1 j - u * gradient g (z 0) j) *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) := by
    have hz_sum : uldDrift γ u g z =
        (∑ i : Fin d, z 1 i • vec2 (EuclideanSpace.single i 1) 0) +
          ∑ j : Fin d, (-γ * z 1 j - u * gradient g (z 0) j) •
            vec2 0 (EuclideanSpace.single j 1) := by
      apply vec2_ext
      · simp only [uldDrift_zero]
        ext l
        simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
      · simp only [uldDrift_one]
        ext l
        simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply, sub_eq_add_neg]
    rw [E.symm_apply_apply, hfd_eq (uldDrift γ u g z), hz_sum, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hsum_split : ∀ φ : Fin (d + d) → ℝ,
      ∑ k : Fin (d + d), φ k =
        (∑ i : Fin d, φ (finSumFinEquiv (Sum.inl i))) +
          ∑ j : Fin d, φ (finSumFinEquiv (Sum.inr j)) := fun φ ↦ by
    rw [← finSumFinEquiv.sum_comp φ, Fintype.sum_sum_type]
  have hdiff : ∑ k : Fin (d + d), ∑ l : Fin (d + d),
      uldDiffMat d γ u k l * fderiv ℝ (fderiv ℝ v) (E z)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
      ∑ j : Fin d, (γ * u) * fderiv ℝ (fderiv ℝ u₀) z
        (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1)) := by
    rw [hsum_split]
    have h_inl : ∑ i : Fin d, ∑ l : Fin (d + d),
        uldDiffMat d γ u (finSumFinEquiv (Sum.inl i)) l * fderiv ℝ (fderiv ℝ v) (E z)
          (EuclideanSpace.single (finSumFinEquiv (Sum.inl i)) 1)
          (EuclideanSpace.single l 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [uldDiffMat_inl_left, zero_mul]
    rw [h_inl, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsum_split]
    have h_j_inl : ∑ i : Fin d,
        uldDiffMat d γ u (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl i)) *
          fderiv ℝ (fderiv ℝ v) (E z)
            (EuclideanSpace.single (finSumFinEquiv (Sum.inr j)) 1)
            (EuclideanSpace.single (finSumFinEquiv (Sum.inl i)) 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [uldDiffMat_inr_inl, zero_mul]
    rw [h_j_inl, zero_add, Finset.sum_eq_single j]
    · simp only [uldDiffMat_inr_inr, ↓reduceIte, single_inr_eq_euc2SumEquiv]
      exact congrArg (γ * u * ·)
        (hfd2_eq (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1)))
    · intro l _ hlj
      rw [uldDiffMat_inr_inr, ite_eq_right_iff.mpr fun h ↦ (hlj h.symm).elim, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hsplit : ∑ j : Fin d, (-γ * z 1 j - u * gradient g (z 0) j) *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) =
      (∑ j : Fin d, (-u * gradient g (z 0) j) *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1))) +
      ∑ j : Fin d, (-γ * z 1 j *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdrift, hdiff, hsplit, ← add_assoc]
  simp only [add_assoc]
  congr 1; congr 1
  rw [← Finset.sum_add_distrib]

private lemma integral_kolmogorovOperator_uld_exp_eq_zero
    {d : ℕ} {m M u : ℝ} (γ : ℝ) (hu : 0 < u) {g : Euc d → ℝ}
    (hg : HasC1ULDBounds m M g) {v : Euc (d + d) → ℝ} {u₀ : Euc2 d → ℝ}
    (hv_c2 : ContDiff ℝ 2 v) (heq : u₀ = v ∘ euc2SumEquiv d)
    (C : ℝ) (hC_nn : 0 ≤ C) (hu_c2 : ContDiff ℝ 2 u₀)
    (hu_bd : ∀ z, |u₀ z| ≤ C) (hu_d1 : ∀ z, ‖fderiv ℝ u₀ z‖ ≤ C)
    (hu_d2 : ∀ z, ‖iteratedFDeriv ℝ 2 u₀ z‖ ≤ C) (s : ℝ) :
    ∫ z : Euc2 d,
        kolmogorovOperator (uldDiffMat d γ u)
          (fun y ↦ euc2SumEquiv d (uldDrift γ u g ((euc2SumEquiv d).symm y))) s
          (euc2SumEquiv d z) (v (euc2SumEquiv d z)) (gradient v (euc2SumEquiv d z))
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v) s (euc2SumEquiv d z)) *
          Real.exp (-uldHamiltonian u g z) = 0 := by
  have hibp := integral_euc2_ibp_x_and_v hu hg γ C hC_nn hu_c2 hu_bd hu_d1 hu_d2
  have hzn_le : ∀ z : Euc2 d, ‖z‖ ≤ 1 + ‖z‖ ^ 2 := fun z ↦ by nlinarith [sq_nonneg (‖z‖ - 1)]
  have hu_c1 := hu_c2.of_le one_le_two
  have hfd_c := hu_c1.continuous_fderiv one_ne_zero
  have hfd2_c := (hu_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hp0 : Continuous (fun z : Euc2 d ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0
  have hp1 : Continuous (fun z : Euc2 d ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1
  have hsingle : ∀ k : Fin d, ‖EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)‖ ≤ 1 := fun _ ↦ by simp
  have hint_t1 : ∀ i : Fin d, Integrable (fun z : Euc2 d ↦
      z 1 i * fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0) *
        Real.exp (-uldHamiltonian u g z)) volume := fun i ↦ by
    refine integrable_euc2_poly_exp hu hg hC_nn
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hp1).mul
        (hfd_c.clm_apply (continuous_const (y := vec2 (EuclideanSpace.single i (1 : ℝ)) 0))))
      fun z ↦ ?_
    have h1 : |z 1 i| ≤ ‖z‖ :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1) i : |z 1 i| ≤ ‖z 1‖).trans
        (norm_snd_le_vec2 z)
    have h2 : |fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0)| ≤ C := by
      rw [← Real.norm_eq_abs]
      have hn : ‖vec2 (EuclideanSpace.single i (1 : ℝ)) (0 : Euc d)‖ ≤ 1 := by
        rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
        exact hsingle i
      exact ((fderiv ℝ u₀ z).le_opNorm _).trans
        (by calc ‖fderiv ℝ u₀ z‖ * ‖vec2 (EuclideanSpace.single i (1 : ℝ)) 0‖
              ≤ C * 1 := mul_le_mul (hu_d1 z) hn (norm_nonneg _) hC_nn
            _ = C := mul_one C)
    rw [abs_mul]
    calc |z 1 i| * |fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0)|
        ≤ ‖z‖ * C := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg z)
      _ ≤ C * (1 + ‖z‖ ^ 2) := by nlinarith [hzn_le z, hC_nn]
  have hint_t2 : ∀ j : Fin d, Integrable (fun z : Euc2 d ↦
      (-u * gradient g (z 0) j) *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) *
        Real.exp (-uldHamiltonian u g z)) volume := fun j ↦ by
    have hM := hg.hM
    refine integrable_euc2_poly_exp hu hg (B := |u| * (‖gradient g 0‖ + M + 1) * C)
      (by positivity)
      ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
        (hg.lipschitzWith_gradient.continuous.comp hp0))).mul
        (hfd_c.clm_apply (continuous_const (y := vec2 0 (EuclideanSpace.single j (1 : ℝ))))))
      fun z ↦ ?_
    have h1 : |gradient g (z 0) j| ≤ ‖gradient g 0‖ + M * ‖z‖ := by
      have hsub : |gradient g (z 0) j| ≤ ‖gradient g (z 0)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient g (z 0)) j
      have hlin := hg.norm_gradient_le_linear (z 0)
      nlinarith [norm_fst_le_vec2 z]
    have h2 : |fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1))| ≤ C := by
      rw [← Real.norm_eq_abs]
      have hn : ‖vec2 (0 : Euc d) (EuclideanSpace.single j (1 : ℝ))‖ ≤ 1 := by
        rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
        exact hsingle j
      exact ((fderiv ℝ u₀ z).le_opNorm _).trans
        (by calc ‖fderiv ℝ u₀ z‖ * ‖vec2 0 (EuclideanSpace.single j (1 : ℝ))‖
              ≤ C * 1 := mul_le_mul (hu_d1 z) hn (norm_nonneg _) hC_nn
            _ = C := mul_one C)
    rw [abs_mul, abs_mul, abs_neg]
    calc |u| * |gradient g (z 0) j| * |fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1))|
        ≤ |u| * (‖gradient g 0‖ + M * ‖z‖) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
            (by positivity)
      _ ≤ |u| * (‖gradient g 0‖ + M + 1) * C * (1 + ‖z‖ ^ 2) := by
          have hlin1 : ‖gradient g 0‖ + M * ‖z‖ ≤ (‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2) := by
            have ha : ‖gradient g 0‖ ≤ ‖gradient g 0‖ * (1 + ‖z‖ ^ 2) :=
              le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [sq_nonneg ‖z‖])
            have hb : M * ‖z‖ ≤ (M + 1) * (1 + ‖z‖ ^ 2) := by
              nlinarith [hzn_le z, hM, sq_nonneg ‖z‖]
            linarith
          calc |u| * (‖gradient g 0‖ + M * ‖z‖) * C
              ≤ |u| * ((‖gradient g 0‖ + M + 1) * (1 + ‖z‖ ^ 2)) * C := by gcongr
            _ = |u| * (‖gradient g 0‖ + M + 1) * C * (1 + ‖z‖ ^ 2) := by ring
  have hint_t3 : ∀ j : Fin d, Integrable (fun z : Euc2 d ↦
      (-γ * z 1 j * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) +
        (γ * u) * fderiv ℝ (fderiv ℝ u₀) z
          (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))) *
        Real.exp (-uldHamiltonian u g z)) volume := fun j ↦ by
    refine integrable_euc2_poly_exp hu hg (B := |γ| * C + |γ * u| * C + C) (by positivity)
      (((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp hp1)).mul
        (hfd_c.clm_apply (continuous_const (y := vec2 0 (EuclideanSpace.single j (1 : ℝ)))))).add
        (continuous_const.mul ((hfd2_c.clm_apply
          (continuous_const (y := vec2 0 (EuclideanSpace.single j (1 : ℝ))))).clm_apply
          (continuous_const (y := vec2 0 (EuclideanSpace.single j (1 : ℝ)))))))
      fun z ↦ ?_
    have h1 : |z 1 j| ≤ ‖z‖ :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z 1) j : |z 1 j| ≤ ‖z 1‖).trans
        (norm_snd_le_vec2 z)
    have hn : ‖vec2 (0 : Euc d) (EuclideanSpace.single j (1 : ℝ))‖ ≤ 1 := by
      rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
      exact hsingle j
    have h2 : |fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1))| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ u₀ z).le_opNorm _).trans (by
        calc ‖fderiv ℝ u₀ z‖ * ‖vec2 0 (EuclideanSpace.single j (1 : ℝ))‖
            ≤ C * 1 := mul_le_mul (hu_d1 z) hn (norm_nonneg _) hC_nn
          _ = C := mul_one C)
    have h3 : |fderiv ℝ (fderiv ℝ u₀) z (vec2 0 (EuclideanSpace.single j 1))
        (vec2 0 (EuclideanSpace.single j 1))| ≤ C := by
      rw [← Real.norm_eq_abs]
      have hiter : ‖fderiv ℝ (fderiv ℝ u₀) z‖ ≤ C := by
        have := hu_d2 z
        rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
      calc ‖fderiv ℝ (fderiv ℝ u₀) z (vec2 0 (EuclideanSpace.single j 1))
              (vec2 0 (EuclideanSpace.single j 1))‖
          ≤ ‖fderiv ℝ (fderiv ℝ u₀) z (vec2 0 (EuclideanSpace.single j 1))‖ *
              ‖vec2 (0 : Euc d) (EuclideanSpace.single j 1)‖ :=
            (fderiv ℝ (fderiv ℝ u₀) _ _).le_opNorm _
        _ ≤ (‖fderiv ℝ (fderiv ℝ u₀) z‖ * ‖vec2 (0 : Euc d) (EuclideanSpace.single j 1)‖) *
              ‖vec2 (0 : Euc d) (EuclideanSpace.single j 1)‖ := by
            gcongr; exact (fderiv ℝ (fderiv ℝ u₀) _).le_opNorm _
        _ ≤ C * 1 * 1 := by gcongr
        _ = C := by ring
    calc |-γ * z 1 j * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) +
            (γ * u) * fderiv ℝ (fderiv ℝ u₀) z
              (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))|
        ≤ |-γ * z 1 j * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1))| +
            |(γ * u) * fderiv ℝ (fderiv ℝ u₀) z
              (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))| :=
          abs_add_le _ _
      _ ≤ (|γ| * ‖z‖) * C + |γ * u| * C := by
          rw [abs_mul, abs_mul, abs_neg, abs_mul]
          exact add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
              (by positivity))
            (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      _ ≤ (|γ| * C + |γ * u| * C + C) * (1 + ‖z‖ ^ 2) := by
          nlinarith [hzn_le z, sq_nonneg ‖z‖, abs_nonneg γ, hC_nn,
            mul_nonneg (abs_nonneg γ) hC_nn, mul_nonneg (abs_nonneg (γ * u)) hC_nn]
  have hrewrite :
      (fun z : Euc2 d ↦
        kolmogorovOperator (uldDiffMat d γ u)
          (fun y ↦ euc2SumEquiv d (uldDrift γ u g ((euc2SumEquiv d).symm y))) s
          (euc2SumEquiv d z) (v (euc2SumEquiv d z)) (gradient v (euc2SumEquiv d z))
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v) s (euc2SumEquiv d z)) *
          Real.exp (-uldHamiltonian u g z)) =
      fun z ↦
        (∑ i : Fin d, z 1 i * fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0) *
          Real.exp (-uldHamiltonian u g z)) +
        (∑ j : Fin d, (-u * gradient g (z 0) j) *
          fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) *
          Real.exp (-uldHamiltonian u g z)) +
        (∑ j : Fin d, (-γ * z 1 j * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) +
          (γ * u) * fderiv ℝ (fderiv ℝ u₀) z
            (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))) *
          Real.exp (-uldHamiltonian u g z)) := by
    ext z
    rw [kolmogorovOperator_uld_eq γ u g hv_c2 heq s z, add_mul, add_mul, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul]
  have hint_sum1 : Integrable (fun z : Euc2 d ↦
      ∑ i : Fin d, z 1 i * fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0) *
        Real.exp (-uldHamiltonian u g z)) volume :=
    integrable_finsetSum _ fun i _ ↦ hint_t1 i
  have hint_sum2 : Integrable (fun z : Euc2 d ↦
      ∑ j : Fin d, (-u * gradient g (z 0) j) *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) *
        Real.exp (-uldHamiltonian u g z)) volume :=
    integrable_finsetSum _ fun j _ ↦ hint_t2 j
  have hint_sum3 : Integrable (fun z : Euc2 d ↦
      ∑ j : Fin d, (-γ * z 1 j * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) +
        (γ * u) * fderiv ℝ (fderiv ℝ u₀) z
          (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))) *
        Real.exp (-uldHamiltonian u g z)) volume :=
    integrable_finsetSum _ fun j _ ↦ hint_t3 j
  have hint_12 : Integrable (fun z : Euc2 d ↦
      (∑ i : Fin d, z 1 i * fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0) *
        Real.exp (-uldHamiltonian u g z)) +
      ∑ j : Fin d, (-u * gradient g (z 0) j) *
        fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) *
        Real.exp (-uldHamiltonian u g z)) volume :=
    hint_sum1.add hint_sum2
  rw [hrewrite, integral_add hint_12 hint_sum3,
    integral_add hint_sum1 hint_sum2,
    integral_finsetSum _ fun i _ ↦ hint_t1 i,
    integral_finsetSum _ fun j _ ↦ hint_t2 j,
    integral_finsetSum _ fun j _ ↦ hint_t3 j]
  have h3zero : ∑ j : Fin d, ∫ z : Euc2 d,
      (-γ * z 1 j * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) +
        (γ * u) * fderiv ℝ (fderiv ℝ u₀) z
          (vec2 0 (EuclideanSpace.single j 1)) (vec2 0 (EuclideanSpace.single j 1))) *
        Real.exp (-uldHamiltonian u g z) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hibp.2.2 j
  rw [h3zero, add_zero]
  have h2neg : ∑ j : Fin d, ∫ z : Euc2 d,
      (-u * gradient g (z 0) j) * fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) *
        Real.exp (-uldHamiltonian u g z) =
      -(∑ j : Fin d, ∫ z : Euc2 d,
        u₀ z * (z 1 j * gradient g (z 0) j) * Real.exp (-uldHamiltonian u g z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : (fun z : Euc2 d ↦ (-u * gradient g (z 0) j) *
          fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) *
          Real.exp (-uldHamiltonian u g z)) =
        fun z ↦ (-u) * (gradient g (z 0) j *
          fderiv ℝ u₀ z (vec2 0 (EuclideanSpace.single j 1)) *
          Real.exp (-uldHamiltonian u g z)) := by ext z; ring
    rw [hfac, integral_const_mul, hibp.2.1 j, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    field_simp [hu.ne']
  have h1eq : ∑ i : Fin d, ∫ z : Euc2 d,
      z 1 i * fderiv ℝ u₀ z (vec2 (EuclideanSpace.single i 1) 0) *
        Real.exp (-uldHamiltonian u g z) =
      ∑ i : Fin d, ∫ z : Euc2 d,
        u₀ z * (z 1 i * gradient g (z 0) i) * Real.exp (-uldHamiltonian u g z) :=
    Finset.sum_congr rfl fun i _ ↦ hibp.1 i
  rw [h1eq, h2neg, add_neg_cancel]

private lemma continuousOn_kolmogorovOperator_abstract
    {d : ℕ} (A : Matrix (Fin (d + d)) (Fin (d + d)) ℝ)
    {φ₁ : Euc (d + d) → Euc (d + d)} (hφ₁ : Continuous φ₁)
    (v : ℝ → Euc (d + d) → ℝ)
    (hdir1 : ∀ ξ : Euc (d + d),
      ContinuousOn (fun p : ℝ × Euc (d + d) ↦ fderiv ℝ (v p.1) p.2 ξ) (Ici 0 ×ˢ univ))
    (hdir2 : ∀ ξ₁ ξ₂ : Euc (d + d),
      ContinuousOn (fun p : ℝ × Euc (d + d) ↦ fderiv ℝ (fderiv ℝ (v p.1)) p.2 ξ₁ ξ₂)
        (Ici 0 ×ˢ univ)) :
    ContinuousOn
      (fun p : ℝ × Euc2 d ↦
        kolmogorovOperator A φ₁ p.1 (euc2SumEquiv d p.2) (v p.1 (euc2SumEquiv d p.2))
          (gradient (v p.1) (euc2SumEquiv d p.2))
          (TauCeti.PDE.spatialHessianMatrix v p.1 (euc2SumEquiv d p.2)))
      (Ici 0 ×ˢ univ) := by
  let E := euc2SumEquiv d
  let pMap : ℝ × Euc2 d → ℝ × Euc (d + d) := fun p ↦ (p.1, E p.2)
  have hpMap : Continuous pMap := continuous_fst.prodMk (E.continuous.comp continuous_snd)
  have hmaps : MapsTo pMap (Ici 0 ×ˢ univ) (Ici 0 ×ˢ univ) := fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have h1 : ContinuousOn (fun p : ℝ × Euc2 d ↦ fderiv ℝ (v p.1) (E p.2) (φ₁ (E p.2)))
      (Ici 0 ×ˢ univ) := by
    have hcomp : (fun p : ℝ × Euc2 d ↦ fderiv ℝ (v p.1) (E p.2) (φ₁ (E p.2))) =
        fun p ↦ ∑ k : Fin (d + d), (φ₁ (E p.2) k) *
          fderiv ℝ (v p.1) (E p.2) (EuclideanSpace.single k 1) := by
      ext p
      have hvec := euclideanSpace_eq_sum_single (φ₁ (E p.2))
      conv_lhs => rw [hvec, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hcomp]
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    have hk1 : ContinuousOn (fun p : ℝ × Euc2 d ↦ φ₁ (E p.2) k) (Ici 0 ×ˢ univ) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (d + d) ↦ ℝ) k).comp
        ((hφ₁.comp E.continuous).comp continuous_snd)).continuousOn
    have hk2 : ContinuousOn
        (fun p : ℝ × Euc2 d ↦ fderiv ℝ (v p.1) (E p.2) (EuclideanSpace.single k 1))
        (Ici 0 ×ˢ univ) :=
      (hdir1 (EuclideanSpace.single k 1)).comp hpMap.continuousOn hmaps
    exact hk1.mul hk2
  have h2 : ContinuousOn (fun p : ℝ × Euc2 d ↦ ∑ k : Fin (d + d), ∑ l : Fin (d + d),
      A k l * fderiv ℝ (fderiv ℝ (v p.1)) (E p.2)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) (Ici 0 ×ˢ univ) := by
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    refine continuousOn_finsetSum Finset.univ fun l _ ↦ ?_
    exact continuousOn_const.mul
      ((hdir2 (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).comp
        hpMap.continuousOn hmaps)
  refine (h1.add h2).congr fun p _ ↦ ?_
  dsimp only [E]
  simp only [Pi.add_apply, kolmogorovOperator_apply, inner_gradient_left,
    TauCeti.PDE.spatialHessianMatrix_apply]

private lemma norm_kolmogorovOperator_abstract_le
    {d : ℕ} (A : Matrix (Fin (d + d)) (Fin (d + d)) ℝ)
    {φ₁ : Euc (d + d) → Euc (d + d)} {Kval C1 C2 : ℝ}
    (hKval : 0 ≤ Kval) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hL : ∀ y : Euc (d + d), ‖φ₁ y - φ₁ 0‖ ≤ Kval * ‖y‖)
    {v : ℝ → Euc (d + d) → ℝ} (s : ℝ) {z : Euc2 d}
    (hvd1 : ‖fderiv ℝ (v s) (euc2SumEquiv d z)‖ ≤ C1)
    (hvd2 : ‖fderiv ℝ (fderiv ℝ (v s)) (euc2SumEquiv d z)‖ ≤ C2) :
    |kolmogorovOperator A φ₁ s (euc2SumEquiv d z) (v s (euc2SumEquiv d z))
        (gradient (v s) (euc2SumEquiv d z))
        (TauCeti.PDE.spatialHessianMatrix v s (euc2SumEquiv d z))| ≤
      (C1 * (‖φ₁ 0‖ + Kval + 1) + (∑ k : Fin (d + d), ∑ l : Fin (d + d), |A k l|) * C2) *
        (1 + ‖z‖) := by
  let E := euc2SumEquiv d
  let A1 := ∑ k : Fin (d + d), ∑ l : Fin (d + d), |A k l|
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsingle2 : ∀ k : Fin (d + d), ‖EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)‖ ≤ 1 :=
    fun _ ↦ by simp
  have hφ1_bd : ‖φ₁ (E z)‖ ≤ ‖φ₁ 0‖ + Kval * ‖z‖ := by
    have h1 := hL (E z)
    have h2 := norm_sub_norm_le (φ₁ (E z)) (φ₁ 0)
    rw [E.norm_map] at h1
    linarith
  have hterm1 : |fderiv ℝ (v s) (E z) (φ₁ (E z))| ≤ C1 * (‖φ₁ 0‖ + Kval + 1) * (1 + ‖z‖) := by
    rw [← Real.norm_eq_abs]
    have hlin : ‖φ₁ 0‖ + Kval * ‖z‖ ≤ (‖φ₁ 0‖ + Kval + 1) * (1 + ‖z‖) := by
      nlinarith [norm_nonneg z, norm_nonneg (φ₁ 0), hKval]
    calc ‖fderiv ℝ (v s) (E z) (φ₁ (E z))‖
        ≤ ‖fderiv ℝ (v s) (E z)‖ * ‖φ₁ (E z)‖ := (fderiv ℝ (v s) (E z)).le_opNorm _
      _ ≤ C1 * (‖φ₁ 0‖ + Kval * ‖z‖) := mul_le_mul hvd1 hφ1_bd (norm_nonneg _) hC1
      _ ≤ C1 * ((‖φ₁ 0‖ + Kval + 1) * (1 + ‖z‖)) := mul_le_mul_of_nonneg_left hlin hC1
      _ = C1 * (‖φ₁ 0‖ + Kval + 1) * (1 + ‖z‖) := by ring
  have hterm2 : |∑ k : Fin (d + d), ∑ l : Fin (d + d),
      A k l * fderiv ℝ (fderiv ℝ (v s)) (E z)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)| ≤ A1 * C2 := by
    calc |∑ k : Fin (d + d), ∑ l : Fin (d + d),
            A k l * fderiv ℝ (fderiv ℝ (v s)) (E z)
              (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)|
        ≤ ∑ k : Fin (d + d), ∑ l : Fin (d + d),
            |A k l * fderiv ℝ (fderiv ℝ (v s)) (E z)
              (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ k : Fin (d + d), ∑ l : Fin (d + d), |A k l| * C2 := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ (fderiv ℝ (v s)) (E z)
                  (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)‖
              ≤ ‖fderiv ℝ (fderiv ℝ (v s)) (E z) (EuclideanSpace.single k 1)‖ *
                  ‖EuclideanSpace.single (𝕜 := ℝ) l (1 : ℝ)‖ :=
                (fderiv ℝ (fderiv ℝ (v s)) (E z) _).le_opNorm _
            _ ≤ (‖fderiv ℝ (fderiv ℝ (v s)) (E z)‖ *
                  ‖EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)‖) *
                  ‖EuclideanSpace.single (𝕜 := ℝ) l (1 : ℝ)‖ := by
                gcongr; exact (fderiv ℝ (fderiv ℝ (v s)) (E z)).le_opNorm _
            _ ≤ C2 := by
                have hk1 := hsingle2 k
                have hl1 := hsingle2 l
                calc ‖fderiv ℝ (fderiv ℝ (v s)) (E z)‖ *
                      ‖EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)‖ *
                      ‖EuclideanSpace.single (𝕜 := ℝ) l (1 : ℝ)‖
                    ≤ C2 * 1 * 1 := by gcongr
                  _ = C2 := by ring
      _ = A1 * C2 := by simp [A1, Finset.sum_mul]
  rw [kolmogorovOperator_apply, inner_gradient_left]
  simp_rw [TauCeti.PDE.spatialHessianMatrix_apply]
  calc |fderiv ℝ (v s) (E z) (φ₁ (E z)) + ∑ k : Fin (d + d), ∑ l : Fin (d + d),
          A k l * fderiv ℝ (fderiv ℝ (v s)) (E z)
            (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)|
      ≤ |fderiv ℝ (v s) (E z) (φ₁ (E z))| + |∑ k : Fin (d + d), ∑ l : Fin (d + d),
          A k l * fderiv ℝ (fderiv ℝ (v s)) (E z)
            (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)| := abs_add_le _ _
    _ ≤ C1 * (‖φ₁ 0‖ + Kval + 1) * (1 + ‖z‖) + A1 * C2 := add_le_add hterm1 hterm2
    _ ≤ (C1 * (‖φ₁ 0‖ + Kval + 1) + A1 * C2) * (1 + ‖z‖) := by
        nlinarith [norm_nonneg z, mul_nonneg hA1_nn hC2]

private lemma integral_abstract_const_on_Ioc
    {d : ℕ} {m M u : ℝ} (hu : 0 < u) {g : Euc d → ℝ} (hg : HasC1ULDBounds m M g)
    (u_sol op : ℝ → Euc2 d → ℝ) {a t : ℝ} (ha : 0 < a) (hat : a < t)
    (hop_cont : ContinuousOn (fun p : ℝ × Euc2 d ↦ op p.1 p.2) (Ici 0 ×ˢ univ))
    (hderiv : ∀ s > 0, ∀ z : Euc2 d, HasDerivAt (fun r ↦ u_sol r z) (op s z) s)
    (hop_zero : ∀ s > 0, ∫ z : Euc2 d, op s z * Real.exp (-uldHamiltonian u g z) = 0)
    (hu_s_int : ∀ {s : ℝ}, 0 ≤ s →
      Integrable (fun z : Euc2 d ↦ u_sol s z * Real.exp (-uldHamiltonian u g z)) volume)
    {B : ℝ} (hB_bd : ∀ s ∈ Ioc a t, ∀ z : Euc2 d, |op s z| ≤ B * (1 + ‖z‖)) :
    ∫ z : Euc2 d, u_sol t z * Real.exp (-uldHamiltonian u g z) =
      ∫ z : Euc2 d, u_sol a z * Real.exp (-uldHamiltonian u g z) := by
  have ht : 0 ≤ t := ha.le.trans hat.le
  have hftc : ∀ z : Euc2 d, u_sol t z - u_sol a z = ∫ s in a..t, op s z := fun z ↦ by
    have hc : ContinuousOn (fun s ↦ op s z) (uIcc a t) := by
      rw [uIcc_of_le hat.le]
      exact hop_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨ha.le.trans hs.1, mem_univ _⟩
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ by
        rw [uIcc_of_le hat.le] at hs
        exact hderiv s (ha.trans_le hs.1) z) hc.intervalIntegrable).symm
  have hH_cont : Continuous (uldHamiltonian u g) := by
    rw [show uldHamiltonian u g = fun z ↦ g (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2 from
      funext (uldHamiltonian_def u g)]
    exact (hg.contDiff.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).norm.pow 2))
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℝ × Euc2 d ↦ op p.1 p.2 * Real.exp (-uldHamiltonian u g p.2))
      ((volume.restrict (Ioc a t)).prod volume) := by
    have hsub : (Ioc a t ×ˢ univ : Set (ℝ × Euc2 d)) ⊆ Ici 0 ×ˢ univ :=
      prod_mono (fun s hs ↦ ha.le.trans hs.1.le) Subset.rfl
    have hcont_on : ContinuousOn
        (fun p : ℝ × Euc2 d ↦ op p.1 p.2 * Real.exp (-uldHamiltonian u g p.2))
        (Ioc a t ×ˢ univ) :=
      (hop_cont.mono hsub).mul
        (Real.continuous_exp.comp (hH_cont.comp continuous_snd).neg).continuousOn
    have hm := hcont_on.aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioc.prod MeasurableSet.univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at hm
  have : IsFiniteMeasure (volume.restrict (Ioc a t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hB_int : Integrable (fun _ : ℝ ↦ B) (volume.restrict (Ioc a t)) := integrable_const B
  have hρ1_int : Integrable (fun z : Euc2 d ↦ (1 + ‖z‖) * Real.exp (-uldHamiltonian u g z))
      volume := by
    simpa [pow_one] using integrable_poly_mul_exp_neg_uldHamiltonian hu hg 1
  have hprod_int : Integrable
      (fun p : ℝ × Euc2 d ↦ op p.1 p.2 * Real.exp (-uldHamiltonian u g p.2))
      ((volume.restrict (Ioc a t)).prod volume) := by
    refine (hB_int.smul_prod hρ1_int).mono' hprod_meas ?_
    have hae : ∀ᵐ p : ℝ × Euc2 d ∂((volume.restrict (Ioc a t)).prod volume),
        p.1 ∈ Ioc a t := by
      have hmem := ae_restrict_mem (μ := (volume : Measure ℝ).prod (volume : Measure (Euc2 d)))
        (s := Ioc a t ×ˢ (univ : Set (Euc2 d))) (measurableSet_Ioc.prod MeasurableSet.univ)
      rw [← Measure.prod_restrict, Measure.restrict_univ] at hmem
      exact hmem.mono fun p hp ↦ hp.1
    refine hae.mono fun p hp ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), smul_eq_mul]
    calc |op p.1 p.2| * Real.exp (-uldHamiltonian u g p.2)
        ≤ (B * (1 + ‖p.2‖)) * Real.exp (-uldHamiltonian u g p.2) :=
          mul_le_mul_of_nonneg_right (hB_bd p.1 hp p.2) (Real.exp_pos _).le
      _ = B * ((1 + ‖p.2‖) * Real.exp (-uldHamiltonian u g p.2)) := by ring
  have hfub := (integral_prod_symm
    (fun p : ℝ × Euc2 d ↦ op p.1 p.2 * Real.exp (-uldHamiltonian u g p.2)) hprod_int).symm.trans
    (integral_prod _ hprod_int)
  have hrhs_zero : ∫ s in Ioc a t, ∫ z : Euc2 d,
      op s z * Real.exp (-uldHamiltonian u g z) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hop_zero s (ha.trans hs.1)
  have hlhs_eq : ∫ z : Euc2 d, ∫ s in Ioc a t,
      op s z * Real.exp (-uldHamiltonian u g z) =
      (∫ z : Euc2 d, u_sol t z * Real.exp (-uldHamiltonian u g z)) -
        ∫ z : Euc2 d, u_sol a z * Real.exp (-uldHamiltonian u g z) := by
    have hinner : ∫ z : Euc2 d, ∫ s in Ioc a t,
        op s z * Real.exp (-uldHamiltonian u g z) =
        ∫ z : Euc2 d, (u_sol t z * Real.exp (-uldHamiltonian u g z) -
          u_sol a z * Real.exp (-uldHamiltonian u g z)) := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [integral_mul_const, ← intervalIntegral.integral_of_le hat.le, ← hftc z]
      ring
    rw [hinner, integral_sub (hu_s_int ht) (hu_s_int ha.le)]
  dsimp only at hfub
  linarith [hfub, hrhs_zero, hlhs_eq]

end SmoothKolmogorovHelpers

section SmoothKolmogorovInvariance

/-- Under `C^3` potential `g` with `HasC1ULDBounds m M g` and globally bounded `D²(∇g)`, the
canonical underdamped Langevin flow preserves `∫ φ₀(z) exp(-H(z)) dz` for every `φ₀ ∈ C_c^∞`. -/
lemma integral_uldFlow_exp_neg_uldHamiltonian_eq_of_smooth
    {d : ℕ} {m M γ u L₂ : ℝ} (hγ : 0 < γ) (hu : 0 < u) {g : Euc d → ℝ}
    (hg : HasC1ULDBounds m M g) (hg3 : ContDiff ℝ 3 g) (hL₂ : 0 ≤ L₂)
    (hd2 : ∀ x : Euc d, ‖iteratedFDeriv ℝ 2 (gradient g) x‖ ≤ L₂)
    {φ₀ : Euc2 d → ℝ} (hφ₀_c : ContDiff ℝ (⊤ : ℕ∞) φ₀) (hφ₀_cpt : HasCompactSupport φ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : Euc2 d,
        (∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t)
            ∂(canonicalBrownianMeasure (d + d))) *
          Real.exp (-uldHamiltonian u g z) =
      ∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u g z) := by
  have hW₂ := isStandardBrownianVec_canonical (d + d)
  let P₂ := canonicalBrownianMeasure (d + d)
  have : IsProbabilityMeasure P₂ := hW₂.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [uldFlow_zero]
  let E := euc2SumEquiv d
  let A := uldDiffMat d γ u
  have hA : A.PosSemidef := posSemidef_fromBlocks_zero_diag (by positivity)
  let φ₁ : Euc (d + d) → Euc (d + d) := fun y ↦ E (uldDrift γ u g (E.symm y))
  let ψ₀ : Euc (d + d) → ℝ := fun y ↦ φ₀ (E.symm y)
  have hψ₀_c : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := hφ₀_c.comp E.symm.toContinuousLinearEquiv.contDiff
  have hψ₀_cpt : HasCompactSupport ψ₀ := hφ₀_cpt.comp_homeomorph E.symm.toHomeomorph
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hψ₀_bd, hψ₀_d1, hψ₀_d2⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport_euc hψ₀_c hψ₀_cpt
  have hL : LipschitzWith ⟨1 + |γ| + |u| * M, by have := hg.hM; positivity⟩ φ₁ := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hE1 : φ₁ y₁ - φ₁ y₂ = E (uldDrift γ u g (E.symm y₁) - uldDrift γ u g (E.symm y₂)) :=
      (map_sub _ _ _).symm
    rw [hE1, E.norm_map]
    have hld := (lipschitzWith_uldDrift hg γ u).dist_le_mul (E.symm y₁) (E.symm y₂)
    simpa only [dist_eq_norm, ← map_sub, E.symm.norm_map] using hld
  obtain ⟨hφ₁_c2, hφ₁_d2⟩ := uldDrift_contDiff_and_d2_bound hg hg3 hL₂ hd2 γ u
  let v : ℝ → Euc (d + d) → ℝ := fun s y ↦
    ∫ a, ψ₀ (pathwiseFlow φ₁
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess (d + d) r a)) y s) ∂P₂
  let u_sol : ℝ → Euc2 d → ℝ := fun s z ↦
    ∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z s) ∂P₂
  have hu_sol_eq : ∀ {s : ℝ} (_hs : 0 ≤ s) (z : Euc2 d), u_sol s z = v s (E z) := by
    intro s hs z
    dsimp only [u_sol, v, ψ₀]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    have hflow := euc2SumEquiv_uldFlow_eq_pathwiseFlow hg hγ.le hu.le
      (fun r ↦ canonicalBrownianProcess (d + d) r a) (hW₂.continuous_path a) z hs
    change φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z s) = φ₀ (E.symm _)
    rw [← hflow, E.symm_apply_apply]
    rfl
  have hφ₀_bd : ∀ z : Euc2 d, |φ₀ z| ≤ M₀ := fun z ↦ by
    simpa only [ψ₀, E.symm_apply_apply] using hψ₀_bd (E z)
  let op : ℝ → Euc2 d → ℝ := fun s z ↦
    kolmogorovOperator A φ₁ s (E z) (v s (E z)) (gradient (v s) (E z))
      (TauCeti.PDE.spatialHessianMatrix v s (E z))
  have hderiv : ∀ s > 0, ∀ z : Euc2 d, HasDerivAt (fun r ↦ u_sol r z) (op s z) s := by
    intro s hs z
    have hfk := hW₂.hasDerivAt_integral_pathwiseFlow hA (hψ₀_c.of_le (by simp)) hψ₀_bd hM₁ hM₂
      hψ₀_d1 hψ₀_d2 hL hφ₁_c2 (by positivity : 0 ≤ |u| * L₂) hφ₁_d2 hs (E z)
    refine hfk.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact hu_sol_eq hr.le z
  have hfE : ∀ z : Euc2 d,
      fderiv ℝ (E : Euc2 d → Euc (d + d)) z = (E : Euc2 d →L[ℝ] Euc (d + d)) := fun _ ↦
    E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  have hC_bound : ∀ {s : ℝ} (hs : 0 ≤ s), ∃ C : ℝ, 0 ≤ C ∧
      ContDiff ℝ 2 (u_sol s) ∧
      (∀ z, |u_sol s z| ≤ C) ∧ (∀ z, ‖fderiv ℝ (u_sol s) z‖ ≤ C) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 (u_sol s) z‖ ≤ C) := fun {s} hs ↦ by
    have hreg := hW₂.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow
      (hψ₀_c.of_le (by simp)) hψ₀_bd hM₁ hM₂ hψ₀_d1 hψ₀_d2 hL hφ₁_c2
      (by positivity : 0 ≤ |u| * L₂) hφ₁_d2 (diffSqrt A) hs
    have hv_c2 : ContDiff ℝ 2 (v s) := hreg.2.1
    have hv_d2_bd : ∀ y, ‖iteratedFDeriv ℝ 2 (v s) y‖ ≤ _ := hreg.2.2
    let Kval : ℝ := 1 + |γ| + |u| * M
    let C := max (max M₀ (M₁ * Real.exp (Kval * s)))
      (M₂ * Real.exp (2 * Kval * s) + M₁ * ((|u| * L₂) * s * Real.exp (3 * Kval * s)))
    have hC_nn : 0 ≤ C := le_trans hM₀ (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨C, hC_nn, ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · have heq : u_sol s = fun z ↦ v s (E z) := funext fun z ↦ hu_sol_eq hs z
      rw [heq]
      exact hv_c2.comp E.toContinuousLinearEquiv.contDiff
    · rw [hu_sol_eq hs z, ← Real.norm_eq_abs]
      calc ‖∫ a, ψ₀ (pathwiseFlow φ₁
              (fun r ↦ Matrix.toEuclideanLin (diffSqrt A)
                (canonicalBrownianProcess (d + d) r a)) (E z) s) ∂P₂‖
          ≤ ∫ _a, M₀ ∂P₂ := norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun a ↦ by
            rw [Real.norm_eq_abs]; exact hψ₀_bd _)
        _ = M₀ := by simp
        _ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    · have heq : u_sol s = v s ∘ E := funext fun z ↦ hu_sol_eq hs z
      rw [heq, fderiv_comp z (hv_c2.differentiable (by norm_num) (E z))
        E.toContinuousLinearEquiv.differentiableAt, hfE z]
      have hEn : ‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
        simp [E.norm_map]
      have hvd1 : ‖fderiv ℝ (v s) (E z)‖ ≤ M₁ * Real.exp (Kval * s) := by
        have h1 := hW₂.norm_gradient_integral_pathwiseFlow_le
          (hψ₀_c.of_le (by simp)) hψ₀_bd hM₁ hψ₀_d1 hL (hφ₁_c2.of_le one_le_two) (diffSqrt A)
          hs (E z)
        change ‖gradient (v s) (E z)‖ ≤ M₁ * Real.exp (Kval * s) at h1
        rwa [gradient, LinearIsometryEquiv.norm_map] at h1
      calc ‖(fderiv ℝ (v s) (E z)).comp (E : Euc2 d →L[ℝ] Euc (d + d))‖
          ≤ ‖fderiv ℝ (v s) (E z)‖ * ‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M₁ * Real.exp (Kval * s)) * 1 :=
            mul_le_mul hvd1 hEn (norm_nonneg _) (by positivity)
        _ = M₁ * Real.exp (Kval * s) := mul_one _
        _ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    · have heq : u_sol s = v s ∘ ⇑(E : Euc2 d →L[ℝ] Euc (d + d)) :=
        funext fun z ↦ hu_sol_eq hs z
      rw [heq]
      have hcomp := (E : Euc2 d →L[ℝ] Euc (d + d)).iteratedFDeriv_comp_right hv_c2 z (by rfl)
      rw [hcomp]
      have hEn : ‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
        simp [E.norm_map]
      have h2 : ‖(iteratedFDeriv ℝ 2 (v s) (E z)).compContinuousLinearMap
            fun _ ↦ (E : Euc2 d →L[ℝ] Euc (d + d))‖ ≤
          ‖iteratedFDeriv ℝ 2 (v s) (E z)‖ * ‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ ^ 2 := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.prod_univ_two]
        calc ‖iteratedFDeriv ℝ 2 (v s) (E z) fun i ↦ E (m i)‖
            ≤ ‖iteratedFDeriv ℝ 2 (v s) (E z)‖ * ∏ i : Fin 2, ‖E (m i)‖ :=
              (iteratedFDeriv ℝ 2 (v s) (E z)).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 2 (v s) (E z)‖ * (‖E (m 0)‖ * ‖E (m 1)‖) := by
              rw [Fin.prod_univ_two]
          _ ≤ ‖iteratedFDeriv ℝ 2 (v s) (E z)‖ *
                ((‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ * ‖m 0‖) *
                  (‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ * ‖m 1‖)) := by
              gcongr <;> exact (E : Euc2 d →L[ℝ] Euc (d + d)).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 2 (v s) (E z)‖ * ‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ ^ 2 *
                (‖m 0‖ * ‖m 1‖) := by ring
      have hvd2 : ‖iteratedFDeriv ℝ 2 (v s) (E z)‖ ≤
          M₂ * Real.exp (2 * Kval * s) + M₁ * ((|u| * L₂) * s * Real.exp (3 * Kval * s)) :=
        hv_d2_bd (E z)
      calc ‖(iteratedFDeriv ℝ 2 (v s) (E z)).compContinuousLinearMap
              fun _ ↦ (E : Euc2 d →L[ℝ] Euc (d + d))‖
          ≤ ‖iteratedFDeriv ℝ 2 (v s) (E z)‖ * ‖(E : Euc2 d →L[ℝ] Euc (d + d))‖ ^ 2 := h2
        _ ≤ (M₂ * Real.exp (2 * Kval * s) +
              M₁ * ((|u| * L₂) * s * Real.exp (3 * Kval * s))) * 1 ^ 2 :=
            mul_le_mul hvd2 (pow_le_pow_left₀ (norm_nonneg _) hEn 2) (sq_nonneg _) (by positivity)
        _ ≤ C := by rw [one_pow, mul_one]; exact le_max_right _ _
  have hop_zero : ∀ s > 0, ∫ z : Euc2 d, op s z * Real.exp (-uldHamiltonian u g z) = 0 := by
    intro s hs
    obtain ⟨C, hC_nn, hu_c2, hu_bd, hu_d1, hu_d2⟩ := hC_bound hs.le
    have hreg := hW₂.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow
      (hψ₀_c.of_le (by simp)) hψ₀_bd hM₁ hM₂ hψ₀_d1 hψ₀_d2 hL hφ₁_c2
      (by positivity : 0 ≤ |u| * L₂) hφ₁_d2 (diffSqrt A) hs.le
    have heq_op : (fun z : Euc2 d ↦ op s z * Real.exp (-uldHamiltonian u g z)) =
        fun z ↦ kolmogorovOperator (uldDiffMat d γ u)
          (fun y ↦ euc2SumEquiv d (uldDrift γ u g ((euc2SumEquiv d).symm y))) s
          (euc2SumEquiv d z) (v s (euc2SumEquiv d z)) (gradient (v s) (euc2SumEquiv d z))
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v s) s (euc2SumEquiv d z)) *
          Real.exp (-uldHamiltonian u g z) := by
      ext z
      dsimp only [op, A, φ₁, E]
      congr 2
      ext k l
      simp only [TauCeti.PDE.spatialHessianMatrix_apply]
    rw [heq_op]
    exact integral_kolmogorovOperator_uld_exp_eq_zero γ hu hg hreg.2.1
      (funext fun w ↦ hu_sol_eq hs.le w) C hC_nn hu_c2 hu_bd hu_d1 hu_d2 s
  have hu_s_int : ∀ {s : ℝ}, 0 ≤ s →
      Integrable (fun z : Euc2 d ↦ u_sol s z * Real.exp (-uldHamiltonian u g z)) volume :=
    fun {s} hs ↦ by
      obtain ⟨Cs, hCs, hus_c2, hus_bd, _, _⟩ := hC_bound hs
      refine integrable_euc2_poly_exp hu hg hCs hus_c2.continuous fun z ↦ ?_
      calc |u_sol s z| ≤ Cs := hus_bd z
        _ ≤ Cs * (1 + ‖z‖ ^ 2) := le_mul_of_one_le_right hCs (by nlinarith [sq_nonneg ‖z‖])
  have hop_cont : ContinuousOn (fun p : ℝ × Euc2 d ↦ op p.1 p.2) (Ici 0 ×ˢ univ) := by
    have hdir := fun ξ₁ ξ₂ ↦
      hW₂.continuousOn_fderiv_and_hessian_apply_integral_pathwiseFlow (hψ₀_c.of_le (by simp))
        hψ₀_bd hM₁ hM₂ hψ₀_d1 hψ₀_d2 hL hφ₁_c2 (by positivity : 0 ≤ |u| * L₂) hφ₁_d2
        (diffSqrt A) ξ₁ ξ₂
    exact continuousOn_kolmogorovOperator_abstract A hL.continuous v
      (fun ξ ↦ (hdir ξ 0).1) (fun ξ₁ ξ₂ ↦ (hdir ξ₁ ξ₂).2)
  have hconst_a : ∀ a : ℝ, 0 < a → a < t →
      ∫ z : Euc2 d, u_sol t z * Real.exp (-uldHamiltonian u g z) =
        ∫ z : Euc2 d, u_sol a z * Real.exp (-uldHamiltonian u g z) := fun a ha hat ↦ by
    let Kval : ℝ := 1 + |γ| + |u| * M
    have hKval_nn : 0 ≤ Kval := by dsimp only [Kval]; have := hg.hM; positivity
    let C1 := M₁ * Real.exp (Kval * t)
    have hC1_nn : 0 ≤ C1 := by positivity
    let C2 := M₂ * Real.exp (2 * Kval * t) + M₁ * ((|u| * L₂) * t * Real.exp (3 * Kval * t))
    have hC2_nn : 0 ≤ C2 := by positivity
    let B := C1 * (‖φ₁ 0‖ + Kval + 1) + (∑ k : Fin (d + d), ∑ l : Fin (d + d), |A k l|) * C2
    refine integral_abstract_const_on_Ioc hu hg u_sol op ha hat hop_cont hderiv hop_zero
      hu_s_int (B := B) fun s hs z ↦ ?_
    have hreg := hW₂.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow
      (hψ₀_c.of_le (by simp)) hψ₀_bd hM₁ hM₂ hψ₀_d1 hψ₀_d2 hL hφ₁_c2
      (by positivity : 0 ≤ |u| * L₂) hφ₁_d2 (diffSqrt A) (ha.le.trans hs.1.le)
    have hvd1 : ‖fderiv ℝ (v s) (E z)‖ ≤ C1 := by
      have h1 := hW₂.norm_gradient_integral_pathwiseFlow_le (hψ₀_c.of_le (by simp)) hψ₀_bd
        hM₁ hψ₀_d1 hL (hφ₁_c2.of_le one_le_two) (diffSqrt A) (ha.le.trans hs.1.le) (E z)
      change ‖gradient (v s) (E z)‖ ≤ M₁ * Real.exp (Kval * s) at h1
      rw [gradient, LinearIsometryEquiv.norm_map] at h1
      have h2 : Real.exp (Kval * s) ≤ Real.exp (Kval * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hKval_nn)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hM₁)
    have hvd2 : ‖fderiv ℝ (fderiv ℝ (v s)) (E z)‖ ≤ C2 := by
      have h1 : ‖fderiv ℝ (fderiv ℝ (v s)) (E z)‖ ≤
          M₂ * Real.exp (2 * Kval * s) + M₁ * ((|u| * L₂) * s * Real.exp (3 * Kval * s)) := by
        have := hreg.2.2 (E z)
        rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
      have h2 : M₂ * Real.exp (2 * Kval * s) +
            M₁ * ((|u| * L₂) * s * Real.exp (3 * Kval * s)) ≤ C2 := by
        have hs_t := hs.2
        have hs_nn := ha.le.trans hs.1.le
        have huL₂ : 0 ≤ |u| * L₂ := mul_nonneg (abs_nonneg u) hL₂
        dsimp only [C2]
        gcongr
      exact h1.trans h2
    have hLip_y : ∀ y : Euc (d + d), ‖φ₁ y - φ₁ 0‖ ≤ Kval * ‖y‖ := fun y ↦ by
      have h1 := hL.dist_le_mul y 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
      exact h1
    exact norm_kolmogorovOperator_abstract_le A hKval_nn hC1_nn hC2_nn hLip_y s hvd1 hvd2
  let an : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have han_pos : ∀ n : ℕ, 0 < an n := fun n ↦ by positivity
  have han_lt : ∀ n : ℕ, an n < t := fun n ↦ by
    dsimp only [an]
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact div_lt_self ht_pos hgt
  have han_lim : Tendsto an atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [an, div_eq_mul_inv] using (tendsto_const_nhds (x := t)).mul h1
  have hFW := isFilteredBrownianVec_natural (isStandardBrownianVec_canonBotBM d)
  have hu_lim : ∀ z : Euc2 d, Tendsto (fun n : ℕ ↦ u_sol (an n) z) atTop (𝓝 (φ₀ z)) := fun z ↦ by
    have h0 : φ₀ z = ∫ _a, φ₀ z ∂P₂ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M₀) (fun n ↦ ?_)
      (integrable_const M₀) (fun n ↦ .of_forall fun a ↦ ?_) (.of_forall fun a ↦ ?_)
    · exact hφ₀_c.continuous.comp_aestronglyMeasurable
        (stronglyMeasurable_uldFlow_nonneg hFW hg γ u stronglyMeasurable_const
          (han_pos n).le).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hφ₀_bd _
    · have hc : Continuous (fun s ↦ φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z s)) :=
        hφ₀_c.continuous.comp
          (continuous_uldFlow hg γ u ((isStandardBrownianVec_canonBotBM d).continuous_path a) z)
      have hc0 := (hc.continuousAt (x := 0)).tendsto.comp han_lim
      rw [uldFlow_zero] at hc0
      exact hc0
  have hρ_int : Integrable (fun z : Euc2 d ↦ Real.exp (-uldHamiltonian u g z)) volume :=
    integrable_exp_neg_uldHamiltonian hu hg
  have houter_lim : Tendsto
      (fun n : ℕ ↦ ∫ z : Euc2 d, u_sol (an n) z * Real.exp (-uldHamiltonian u g z)) atTop
      (𝓝 (∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u g z))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ M₀ * Real.exp (-uldHamiltonian u g z)) (fun n ↦ ?_)
      (hρ_int.const_mul M₀) (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · exact (hu_s_int (han_pos n).le).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hub : |u_sol (an n) z| ≤ M₀ := by
        rw [← Real.norm_eq_abs]
        calc ‖∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z (an n)) ∂P₂‖
            ≤ ∫ _a, M₀ ∂P₂ := norm_integral_le_of_norm_le (integrable_const _)
              (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hφ₀_bd _)
          _ = M₀ := by simp
      exact mul_le_mul_of_nonneg_right hub (Real.exp_pos _).le
    · exact (hu_lim z).mul_const (Real.exp (-uldHamiltonian u g z))
  have hconst_seq : (fun n : ℕ ↦ ∫ z : Euc2 d, u_sol (an n) z * Real.exp (-uldHamiltonian u g z)) =
      fun _ ↦ ∫ z : Euc2 d, u_sol t z * Real.exp (-uldHamiltonian u g z) := by
    ext n; exact (hconst_a (an n) (han_pos n) (han_lt n)).symm
  rw [hconst_seq] at houter_lim
  exact tendsto_nhds_unique tendsto_const_nhds houter_lim

end SmoothKolmogorovInvariance

section GeneralPotentialLift

private lemma norm_gradient_gaussianSmooth_sub_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (ε : ℝ) (x : Euc d) :
    ‖gradient (gaussianSmooth ε f) x - gradient f x‖ ≤
      M * |ε| * ∫ z : Euc d, ‖z‖ ∂(stdGaussian (Euc d)) := by
  rw [gradient_gaussianSmooth_eq hf ε x]
  have h1 : gradient f x = ∫ _z : Euc d, gradient f x ∂(stdGaussian (Euc d)) := by simp
  rw [h1, ← integral_sub (integrable_stdGaussian_grad_add_smul hf x ε) (integrable_const _)]
  have hint : Integrable (fun z : Euc d ↦ (M * |ε|) * ‖z‖) (stdGaussian (Euc d)) :=
    ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp)).const_mul (M * |ε|)
  calc ‖∫ z : Euc d, (gradient f (x + ε • z) - gradient f x) ∂(stdGaussian (Euc d))‖
      ≤ ∫ z : Euc d, (M * |ε|) * ‖z‖ ∂(stdGaussian (Euc d)) := by
        refine norm_integral_le_of_norm_le hint (.of_forall fun z ↦ ?_)
        calc ‖gradient f (x + ε • z) - gradient f x‖
            ≤ M * ‖(x + ε • z) - x‖ := hf.norm_gradient_sub_le _ _
          _ = M * (|ε| * ‖z‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          _ = (M * |ε|) * ‖z‖ := by ring
    _ = M * |ε| * ∫ z : Euc d, ‖z‖ ∂(stdGaussian (Euc d)) := integral_const_mul _ _

private lemma tendsto_gaussianSmooth_pt {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    Tendsto (fun n : ℕ ↦ gaussianSmooth (((n : ℝ) + 1)⁻¹) f x) atTop (𝓝 (f x)) := by
  have hm := hf.hm
  have hM := hf.hM
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  let B₀ := |C₀| + |f 0| + ‖gradient f 0‖ * ‖x‖ + M * ‖x‖ ^ 2
  let B₁ := ‖gradient f 0‖
  let B₂ := M
  let bound : Euc d → ℝ := fun z ↦ B₀ + B₁ * ‖z‖ + B₂ * ‖z‖ ^ 2
  have hint_bound : Integrable bound (stdGaussian (Euc d)) :=
    ((integrable_const B₀).add ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp) |>.const_mul B₁)).add
      ((integrable_rpow_norm_stdGaussian (by norm_num : (0 : ℝ) ≤ 2)).congr
        (.of_forall fun z ↦ by simp) |>.const_mul B₂)
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hconv : Tendsto
      (fun n : ℕ ↦ ∫ z : Euc d, f (x + ((n : ℝ) + 1)⁻¹ • z) ∂(stdGaussian (Euc d)))
      atTop (𝓝 (∫ _z : Euc d, f x ∂(stdGaussian (Euc d)))) :=
    tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hf.contDiff.continuous.comp (continuous_const.add
        (continuous_id.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)))).aestronglyMeasurable)
      hint_bound ?_ (.of_forall fun z ↦ ?_)
  · simpa [gaussianSmooth_def] using hconv
  · intro n
    refine .of_forall fun z ↦ ?_
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_le : ε ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have hlow := hf.quad_lower_bound (x + ε • z)
    have hupp := hf.quad_upper_bound (x + ε • z)
    have hnorm_tri : ‖x + ε • z‖ ≤ ‖x‖ + ‖z‖ := by
      calc ‖x + ε • z‖ ≤ ‖x‖ + ‖ε • z‖ := norm_add_le _ _
        _ = ‖x‖ + ε * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        _ ≤ ‖x‖ + 1 * ‖z‖ := by gcongr
        _ = ‖x‖ + ‖z‖ := by ring
    have hnorm_sq : ‖x + ε • z‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
      calc ‖x + ε • z‖ ^ 2 ≤ (‖x‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2
        _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖z‖)]
    have hcs : ⟪gradient f 0, x + ε • z⟫_ℝ ≤ ‖gradient f 0‖ * (‖x‖ + ‖z‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_tri (norm_nonneg _))
    have h_absC₀ : -|C₀| ≤ C₀ := neg_abs_le C₀
    have h_absf₀ : f 0 ≤ |f 0| := le_abs_self _
    have hlow' : -bound z ≤ f (x + ε • z) := by
      have h1 : 0 ≤ (m / 4) * ‖x + ε • z‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have h2 : |C₀| ≤ bound z := by
        dsimp only [bound, B₀, B₁, B₂]
        have ha : 0 ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + M * ‖x‖ ^ 2 := by positivity
        have hb : 0 ≤ ‖gradient f 0‖ * ‖z‖ := by positivity
        have hc : 0 ≤ M * ‖z‖ ^ 2 := by positivity
        linarith
      linarith
    have hupp' : f (x + ε • z) ≤ bound z := by
      have h2 : (M / 2) * ‖x + ε • z‖ ^ 2 ≤ (M / 2) * (2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
      have h3 : 0 ≤ |C₀| := abs_nonneg _
      dsimp only [bound, B₀, B₁, B₂]
      linarith
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hlow', hupp'⟩
  · have htend_arg : Tendsto (fun n : ℕ ↦ x + (((n : ℝ) + 1)⁻¹) • z) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hlim.smul_const z)
    exact (hf.contDiff.continuous.continuousAt (x := x)).tendsto.comp htend_arg

/-- For any `C^1` strongly convex `M`-smooth potential `g` (`HasC1ULDBounds m M g`), the
canonical underdamped Langevin flow preserves `∫ φ₀(z) exp(-H(z)) dz` for every `φ₀ ∈ C_c^∞`. -/
lemma integral_uldFlow_exp_neg_uldHamiltonian_eq
    {d : ℕ} {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {g : Euc d → ℝ}
    (hg : HasC1ULDBounds m M g)
    {φ₀ : Euc2 d → ℝ} (hφ₀_c : ContDiff ℝ (⊤ : ℕ∞) φ₀) (hφ₀_cpt : HasCompactSupport φ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : Euc2 d,
        (∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t)
            ∂(canonicalBrownianMeasure (d + d))) *
          Real.exp (-uldHamiltonian u g z) =
      ∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u g z) := by
  have hWbot := isStandardBrownianVec_canonBotBM d
  have hFW := isFilteredBrownianVec_natural hWbot
  let P₂ := canonicalBrownianMeasure (d + d)
  have : IsProbabilityMeasure P₂ := hWbot.isProbabilityMeasure
  obtain ⟨M₀, hM₀_bd⟩ := hφ₀_cpt.exists_bound_of_continuous hφ₀_c.continuous
  let C_bd := max M₀ 0
  have hC_nn : 0 ≤ C_bd := le_max_right _ _
  have hφ₀_bd : ∀ z : Euc2 d, |φ₀ z| ≤ C_bd := fun z ↦
    (Real.norm_eq_abs (φ₀ z) ▸ hM₀_bd z).trans (le_max_left _ _)
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let gn : ℕ → Euc d → ℝ := fun n ↦ gaussianSmooth (ε n) g
  have hgn_bounds : ∀ n : ℕ, HasC1ULDBounds m M (gn n) := fun n ↦
    (hasULDBounds_gaussianSmooth hg (hε_pos n)).toHasC1ULDBounds
  have heq_n : ∀ n : ℕ,
      ∫ z : Euc2 d,
          (∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂) *
            Real.exp (-uldHamiltonian u (gn n) z) =
        ∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u (gn n) z) := fun n ↦ by
    obtain ⟨L₂, hL₂, hd2⟩ := exists_bound_iteratedFDeriv_two_grad_gaussianSmooth hg (hε_pos n)
    exact integral_uldFlow_exp_neg_uldHamiltonian_eq_of_smooth hγ hu (hgn_bounds n)
      (contDiff_three_gaussianSmooth hg (hε_pos n)) hL₂ hd2 hφ₀_c hφ₀_cpt ht
  let I₁ := ∫ z : Euc d, ‖z‖ ∂(stdGaussian (Euc d))
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hM := hg.hM
  have hflow_lim : ∀ (z : Euc2 d) (a : canonicalBrownianSpace (d + d)),
      Tendsto (fun n : ℕ ↦ uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) atTop
        (𝓝 (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t)) := fun z a ↦ by
    have hhw : Continuous (uldNoisePath γ u (fun r ↦ canonBotBM d r a)) :=
      continuous_uldNoisePath γ u (hWbot.continuous_path a)
    have hbound : ∀ n : ℕ,
        dist (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t)
          (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t) ≤
          (|u| * M * ε n * I₁ * t) * Real.exp ((1 + |γ| + |u| * M) * t) := fun n ↦ by
      rw [dist_eq_norm, uldFlow_def, uldFlow_def]
      refine (norm_pathwiseFlow_sub_le (T := t) (δ_φ := |u| * M * ε n * I₁) (δ_w := 0)
        (by positivity)
        (lipschitzWith_uldDrift (hgn_bounds n) γ u) (lipschitzWith_uldDrift hg γ u)
        (fun y ↦ ?_) hhw hhw (fun _ _ ↦ by simp) z z ⟨ht, le_rfl⟩).trans ?_
      · have hdiff : uldDrift γ u (gn n) y - uldDrift γ u g y =
            vec2 0 (-u • (gradient (gn n) (y 0) - gradient g (y 0))) := by
          apply vec2_ext <;> simp [uldDrift_def]
          module
        rw [hdiff, norm_vec2_eq, norm_zero, zero_pow two_ne_zero, zero_add,
          Real.sqrt_sq (norm_nonneg _), norm_smul, norm_neg, Real.norm_eq_abs]
        have hgr := norm_gradient_gaussianSmooth_sub_le hg (ε n) (y 0)
        rw [abs_of_pos (hε_pos n)] at hgr
        calc |u| * ‖gradient (gn n) (y 0) - gradient g (y 0)‖
            ≤ |u| * (M * ε n * I₁) := mul_le_mul_of_nonneg_left hgr (abs_nonneg u)
          _ = |u| * M * ε n * I₁ := by ring
      · simp only [sub_self, norm_zero, zero_add, add_zero, mul_assoc]
        exact le_rfl
    have htend0 : Tendsto (fun n : ℕ ↦
        (|u| * M * ε n * I₁ * t) * Real.exp ((1 + |γ| + |u| * M) * t)) atTop (𝓝 0) := by
      have hc : (0 : ℝ) = (|u| * M * 0 * I₁ * t) * Real.exp ((1 + |γ| + |u| * M) * t) := by ring
      rw [hc]
      exact (((((tendsto_const_nhds.mul hε_lim).mul_const I₁).mul_const t)).mul_const _)
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hbound htend0)
  have hu_lim : ∀ z : Euc2 d,
      Tendsto (fun n : ℕ ↦
          ∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂)
        atTop
        (𝓝 (∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t) ∂P₂)) := fun z ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_bd) (fun n ↦ ?_)
      (integrable_const C_bd) (fun n ↦ .of_forall fun a ↦ ?_) (.of_forall fun a ↦ ?_)
    · exact hφ₀_c.continuous.comp_aestronglyMeasurable
        (stronglyMeasurable_uldFlow_nonneg hFW (hgn_bounds n) γ u
          stronglyMeasurable_const ht).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hφ₀_bd _
    · exact (hφ₀_c.continuous.continuousAt).tendsto.comp (hflow_lim z a)
  let c : ℝ := min (m / 4) (2 * u)⁻¹
  have hc : 0 < c := lt_min (by linarith [hg.hm]) (inv_pos.mpr (mul_pos two_pos hu))
  let C₀ := g 0 - ‖gradient g 0‖ ^ 2 / m
  have hexp_dom : ∀ n : ℕ, ∀ z : Euc2 d,
      Real.exp (-uldHamiltonian u (gn n) z) ≤ Real.exp (-C₀) * Real.exp (-c * ‖z‖ ^ 2) :=
    fun n z ↦ by
      have hnorm : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
        simpa [Fin.sum_univ_two] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ Euc d) z
      have hH : c * ‖z‖ ^ 2 + C₀ ≤ uldHamiltonian u (gn n) z := by
        have hfz := quad_lower_bound_gaussianSmooth hg (ε n) (z 0)
        have hc0 : c ≤ m / 4 := min_le_left _ _
        have hc1 : c ≤ (2 * u)⁻¹ := min_le_right _ _
        have h0 := mul_le_mul_of_nonneg_right hc0 (sq_nonneg ‖z 0‖)
        have h1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖z 1‖)
        rw [uldHamiltonian_def, hnorm]
        linarith
      calc Real.exp (-uldHamiltonian u (gn n) z)
          ≤ Real.exp (-(c * ‖z‖ ^ 2 + C₀)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-C₀) * Real.exp (-c * ‖z‖ ^ 2) := by
            rw [neg_add, Real.exp_add, neg_mul, mul_comm]
  have hdom_int : Integrable (fun z : Euc2 d ↦
      (C_bd * Real.exp (-C₀)) * Real.exp (-c * ‖z‖ ^ 2)) volume := by
    have h0 : Integrable (fun z : Euc2 d ↦ Real.exp (-c * ‖z‖ ^ 2)) volume := by
      simpa using integrable_rpow_norm_mul_exp_neg_sq_euc2 (d := d) hc le_rfl
    exact h0.const_mul _
  have hH_cont : ∀ n : ℕ, Continuous (uldHamiltonian u (gn n)) := fun n ↦ by
    rw [show uldHamiltonian u (gn n) = fun z ↦ gn n (z 0) + (2 * u)⁻¹ * ‖z 1‖ ^ 2 from
      funext (uldHamiltonian_def u (gn n))]
    exact ((hgn_bounds n).contDiff.continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).norm.pow 2))
  have hH_lim : ∀ z : Euc2 d,
      Tendsto (fun n : ℕ ↦ Real.exp (-uldHamiltonian u (gn n) z)) atTop
        (𝓝 (Real.exp (-uldHamiltonian u g z))) := fun z ↦
    (Real.continuous_exp.continuousAt).tendsto.comp
      ((tendsto_gaussianSmooth_pt hg (z 0)).add_const ((2 * u)⁻¹ * ‖z 1‖ ^ 2)).neg
  have hu_int_meas : ∀ n : ℕ, Continuous
      (fun z : Euc2 d ↦ ∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂) :=
    fun n ↦ by
      refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
      refine continuousAt_of_dominated (Eventually.of_forall fun z ↦ ?_)
        (Eventually.of_forall fun z ↦ .of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hφ₀_bd _)
        (integrable_const C_bd) (.of_forall fun a ↦ ?_)
      · exact hφ₀_c.continuous.comp_aestronglyMeasurable
          (stronglyMeasurable_uldFlow_nonneg hFW (hgn_bounds n) γ u
            stronglyMeasurable_const ht).aestronglyMeasurable
      · have hcont_flow : Continuous (fun z : Euc2 d ↦
            uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) := by
          refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
          have hhw : Continuous (uldNoisePath γ u (fun r ↦ canonBotBM d r a)) :=
            continuous_uldNoisePath γ u (hWbot.continuous_path a)
          have hbound : ∀ w : Euc2 d,
              dist (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) w t)
                (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) w₀ t) ≤
                dist w w₀ * Real.exp ((1 + |γ| + |u| * M) * |t|) := fun w ↦ by
            rw [dist_eq_norm, dist_eq_norm, uldFlow_def, uldFlow_def]
            exact norm_pathwiseFlow_sub_pathwiseFlow_le (lipschitzWith_uldDrift (hgn_bounds n) γ u)
              hhw w w₀ t
          rw [Metric.continuousAt_iff]
          intro η hη
          let Kexp := Real.exp ((1 + |γ| + |u| * M) * |t|)
          refine ⟨η / Kexp, div_pos hη (Real.exp_pos _), fun {w} hw ↦ ?_⟩
          calc dist (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) w t)
                (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) w₀ t)
              ≤ dist w w₀ * Kexp := hbound w
            _ < (η / Kexp) * Kexp := mul_lt_mul_of_pos_right hw (Real.exp_pos _)
            _ = η := div_mul_cancel₀ η (Real.exp_pos _).ne'
        exact (hφ₀_c.continuous.comp hcont_flow).continuousAt
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ z : Euc2 d,
          (∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂) *
            Real.exp (-uldHamiltonian u (gn n) z)) atTop
      (𝓝 (∫ z : Euc2 d,
          (∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t) ∂P₂) *
            Real.exp (-uldHamiltonian u g z))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ (C_bd * Real.exp (-C₀)) * Real.exp (-c * ‖z‖ ^ 2))
      (fun n ↦
        ((hu_int_meas n).mul (Real.continuous_exp.comp (hH_cont n).neg)).aestronglyMeasurable)
      hdom_int (fun n ↦ .of_forall fun z ↦ ?_)
      (.of_forall fun z ↦ (hu_lim z).mul (hH_lim z))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hub : |∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂| ≤ C_bd := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂‖
          ≤ ∫ _a, C_bd ∂P₂ := norm_integral_le_of_norm_le (integrable_const _)
            (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hφ₀_bd _)
        _ = C_bd := by simp
    calc |∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂| *
          Real.exp (-uldHamiltonian u (gn n) z)
        ≤ C_bd * (Real.exp (-C₀) * Real.exp (-c * ‖z‖ ^ 2)) :=
          mul_le_mul hub (hexp_dom n z) (Real.exp_pos _).le hC_nn
      _ = (C_bd * Real.exp (-C₀)) * Real.exp (-c * ‖z‖ ^ 2) := by ring
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u (gn n) z)) atTop
      (𝓝 (∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u g z))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ (C_bd * Real.exp (-C₀)) * Real.exp (-c * ‖z‖ ^ 2))
      (fun n ↦ (hφ₀_c.continuous.mul
        (Real.continuous_exp.comp (hH_cont n).neg)).aestronglyMeasurable)
      hdom_int (fun n ↦ .of_forall fun z ↦ ?_)
      (.of_forall fun z ↦ tendsto_const_nhds.mul (hH_lim z))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |φ₀ z| * Real.exp (-uldHamiltonian u (gn n) z)
        ≤ C_bd * (Real.exp (-C₀) * Real.exp (-c * ‖z‖ ^ 2)) :=
          mul_le_mul (hφ₀_bd z) (hexp_dom n z) (Real.exp_pos _).le hC_nn
      _ = (C_bd * Real.exp (-C₀)) * Real.exp (-c * ‖z‖ ^ 2) := by ring
  have h_eq_fun :
      (fun n : ℕ ↦ ∫ z : Euc2 d,
          (∫ a, φ₀ (uldFlow γ u (gn n) (fun r ↦ canonBotBM d r a) z t) ∂P₂) *
            Real.exp (-uldHamiltonian u (gn n) z)) =
        fun n ↦ ∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u (gn n) z) :=
    funext heq_n
  rw [h_eq_fun] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- Canonical Gibbs invariance on `C_c^∞(Euc2 d)` for the `uldGibbs u g` probability measure. -/
lemma integral_uldGibbs_uldFlow_eq_of_smooth
    {d : ℕ} {m M γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {g : Euc d → ℝ}
    (hg : HasC1ULDBounds m M g)
    {φ₀ : Euc2 d → ℝ} (hφ₀_c : ContDiff ℝ (⊤ : ℕ∞) φ₀) (hφ₀_cpt : HasCompactSupport φ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z : Euc2 d,
        (∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t)
            ∂(canonicalBrownianMeasure (d + d))) ∂(uldGibbs u g) =
      ∫ z : Euc2 d, φ₀ z ∂(uldGibbs u g) := by
  rw [uldGibbs_def, integral_gibbsMeasure, integral_gibbsMeasure]
  simp_rw [one_mul, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have h1 :
      ∫ z : Euc2 d, Real.exp (-uldHamiltonian u g z) *
          ∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t)
            ∂(canonicalBrownianMeasure (d + d)) =
        ∫ z : Euc2 d,
          (∫ a, φ₀ (uldFlow γ u g (fun r ↦ canonBotBM d r a) z t)
            ∂(canonicalBrownianMeasure (d + d))) * Real.exp (-uldHamiltonian u g z) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have h2 : ∫ z : Euc2 d, Real.exp (-uldHamiltonian u g z) * φ₀ z =
      ∫ z : Euc2 d, φ₀ z * Real.exp (-uldHamiltonian u g z) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [h1, h2, integral_uldFlow_exp_neg_uldHamiltonian_eq hγ hu hg hφ₀_c hφ₀_cpt ht]

end GeneralPotentialLift

end Papers.arxiv_2101_03446
