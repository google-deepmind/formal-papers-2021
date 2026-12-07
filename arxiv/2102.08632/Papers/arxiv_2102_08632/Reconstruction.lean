module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08632.FrameDecomposition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Iterative Reconstruction in Reproducing Kernel Subspaces of Mixed Lebesgue Spaces

This module formalizes iterative reconstruction (`quasiInterpOp`, `reconOp`, `tsumReconOp`, and
`reconIter`) in `reproducingSubspace n K p q` for `arXiv:2102.08632v2`.

## Main declarations

* `Papers.«arxiv-2102.08632».wOscNorm`, `Papers.«arxiv-2102.08632».eWnorm_kernelOsc_lt_top`,
  `Papers.«arxiv-2102.08632».exists_theta_wNorm_mul_wOscNorm_lt`:
  oscillation Wiener norm `‖w_θ(K)‖_W`, finiteness under decay, and small-scale vanishing.
* `Papers.«arxiv-2102.08632».quasiInterpOp`, `Papers.«arxiv-2102.08632».reconOp`,
  `Papers.«arxiv-2102.08632».tsumQuasiInterpOp`, `Papers.«arxiv-2102.08632».tsumReconOp`,
  `Papers.«arxiv-2102.08632».reconIter`, `Papers.«arxiv-2102.08632».sub_reconIter_eq_iterate`:
  quasi-interpolation, reconstruction operators, and error iteration `f - f_r = (I - S_X)^{r+1} f`.
* `Papers.«arxiv-2102.08632».thm4_6_oneStep_residual`,
  `Papers.«arxiv-2102.08632».mixedFunNormOn_compl_cube_le_of_mem_concentrated`,
  `Papers.«arxiv-2102.08632».thm4_6_l2_complement_bound`:
  one-step `L^{p, q}` residual bound with exterior norm and sharp `L^{2, 2}` complement estimate.
* `Papers.«arxiv-2102.08632».reconIter_exponential_convergence`,
  `Papers.«arxiv-2102.08632».thm4_6_exponential_convergence`,
  `Papers.«arxiv-2102.08632».thm4_6_exponential_convergence_grid`,
  `Papers.«arxiv-2102.08632».exists_grid_exponential_convergence`:
  contractive exponential convergence and explicit uniform-grid instantiation on `gridQ n η`.

## Source correspondence

* Section 4 (`Random.tex:589-638`, Theorem 4.6): iterative reconstruction operators, oscillation
  estimates, and exponential convergence.

## Formalization notes

* Consistent with Erratum 6 (`Papers/arxiv-2102.08632/Errata.lean`), a partition supported only
  over `cube n R S` incurs `mixedFunNormOn n (cube n R S)ᶜ f p q` (bounded at `p = q = 2` by
  `√(2δ - δ²) ‖f‖_{2,2}`, rather than `δ ‖f‖_{2,2}`), while exponential reconstruction to `f`
  holds when `S_X` contracts on `reproducingSubspace n K p q`, in particular for countable locally
  finite partitions covering `ℝ^{n+1}` such as the uniform grid.
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private abbrev Pt (n : ℕ) := (Fin n → ℝ) × ℝ
private noncomputable abbrev measR (n : ℕ) : Measure (Pt n) :=
  (volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)

section OscillationWienerNorm

/-- Real-valued Wiener norm `‖w_θ(K)‖_W = (eWnorm n (kernelOsc n K θ)).toReal`. -/
noncomputable def wOscNorm (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (θ : ℝ) : ℝ :=
  (eWnorm n (kernelOsc n K θ)).toReal

/-- Unfolding identity for `wOscNorm`. -/
theorem wOscNorm_def (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) (θ : ℝ) :
    wOscNorm n K θ = (eWnorm n (kernelOsc n K θ)).toReal := by rfl

@[simp]
theorem wOscNorm_nonneg (n : ℕ) (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ) (θ : ℝ) :
    0 ≤ wOscNorm n K θ := by rw [wOscNorm_def]; exact ENNReal.toReal_nonneg

private lemma eW0Norm_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K₁ K₂ : α → α → ℝ≥0∞} (h : ∀ x y, K₁ x y ≤ K₂ x y) :
    eW0Norm μ K₁ ≤ eW0Norm μ K₂ := by
  rw [eW0Norm_def, eW0Norm_def]
  exact max_le
    ((iSup_le fun x ↦ (lintegral_mono fun s ↦ h x s).trans
      (le_iSup (fun x' ↦ ∫⁻ s, K₂ x' s ∂μ) x)).trans (le_max_left _ _))
    ((iSup_le fun s ↦ (lintegral_mono fun x ↦ h x s).trans
      (le_iSup (fun s' ↦ ∫⁻ x, K₂ x s' ∂μ) s)).trans (le_max_right _ _))

private lemma eWnorm_mono {n : ℕ} {K₁ K₂ : Pt n → Pt n → ℝ≥0∞}
    (h : ∀ z w, K₁ z w ≤ K₂ z w) : eWnorm n K₁ ≤ eWnorm n K₂ := by
  rw [eWnorm_def, eWnorm_def]
  exact eW0Norm_mono fun y t ↦ eW0Norm_mono fun x s ↦ h (x, y) (s, t)

/-- Under `HasKernelDecay`, the oscillation modulus `kernelOsc n K θ` has finite Wiener norm
for every `θ > 0`. -/
theorem eWnorm_kernelOsc_lt_top {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} {c α β θ : ℝ} (hdec : HasKernelDecay n K p q c α β) (hθ : 0 < θ) :
    eWnorm n (kernelOsc n K θ) < ∞ := by
  obtain ⟨hc, hα, hβ, hbd⟩ := hdec
  have h1 : 0 ≤ (n : ℝ) * ((conjExp p)⁻¹).toReal :=
    mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
  have h3 : 0 ≤ (n : ℝ) * ((conjExp q)⁻¹).toReal :=
    mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
  have hα0 : 0 ≤ α := by linarith [ENNReal.toReal_nonneg (a := (conjExp q)⁻¹)]
  have hβ0 : 0 ≤ β := by linarith [ENNReal.toReal_nonneg (a := (conjExp q)⁻¹)]
  set A : ℝ := 1 + 2 * (n : ℝ) * θ; set B : ℝ := 1 + 2 * θ
  have hA1 : 1 ≤ A := by
    dsimp only [A]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hθ.le]
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  set c' : ℝ := 2 * c * A ^ α * B ^ β
  have hc' : 0 < c' := mul_pos (mul_pos (mul_pos two_pos hc)
    (Real.rpow_pos_of_pos hA_pos α)) (Real.rpow_pos_of_pos hB_pos β)
  have hax_pos : ∀ v : Fin n → ℝ, 0 < 1 + l1Norm v := fun v ↦ by linarith [l1Norm_nonneg v]
  have hby_pos : ∀ t : ℝ, 0 < 1 + |t| := fun t ↦ by linarith [abs_nonneg t]
  set K₀ : Pt n → Pt n → ℝ := fun z w ↦
    c' / ((1 + l1Norm (z.1 - w.1)) ^ α * (1 + |z.2 - w.2|) ^ β)
  have hK₀_nn : ∀ z w, 0 ≤ K₀ z w := fun z w ↦ div_nonneg hc'.le
    (mul_nonneg (Real.rpow_nonneg (hax_pos _).le _) (Real.rpow_nonneg (hby_pos _).le _))
  refine (eWnorm_mono fun ⟨x, y⟩ ⟨s, t⟩ ↦ ?_).trans_lt (eWnorm_lt_top_of_hasKernelDecay
    (⟨hc', hα, hβ, fun x y s t ↦ by rw [abs_of_nonneg (hK₀_nn (x, y) (s, t))]⟩ :
      HasKernelDecay n K₀ p q c' α β))
  rw [kernelOsc_def]
  refine iSup_le fun ⟨⟨x', y'⟩, hz'⟩ ↦ iSup_le fun ⟨⟨s', t'⟩, hw'⟩ ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_of_nonneg (hK₀_nn (x, y) (s, t))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx' : ‖x'‖ ≤ θ := (le_max_left ‖x'‖ |y'|).trans (by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using hz'.le)
  have hy' : |y'| ≤ θ := (le_max_right ‖x'‖ |y'|).trans (by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using hz'.le)
  have hs' : ‖s'‖ ≤ θ := (le_max_left ‖s'‖ |t'|).trans (by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using hw'.le)
  have ht' : |t'| ≤ θ := (le_max_right ‖s'‖ |t'|).trans (by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using hw'.le)
  have hl1 : 1 + l1Norm (x - s) ≤ A * (1 + l1Norm ((x + x') - (s + s'))) := by
    have htri : l1Norm (x - s) ≤ l1Norm ((x + x') - (s + s')) + l1Norm (-x') + l1Norm s' := by
      rw [show x - s = ((x + x') - (s + s')) + (-x') + s' by abel]
      exact (l1Norm_add_le _ _).trans (add_le_add (l1Norm_add_le _ _) le_rfl)
    have hnx : l1Norm (-x') ≤ (n : ℝ) * θ := by
      rw [l1Norm_neg]; exact (l1Norm_le_mul_norm x').trans
        (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg n))
    have hns : l1Norm s' ≤ (n : ℝ) * θ :=
      (l1Norm_le_mul_norm s').trans (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg n))
    have hmul : A + l1Norm ((x + x') - (s + s')) ≤ A * (1 + l1Norm ((x + x') - (s + s'))) := by
      nlinarith [l1Norm_nonneg ((x + x') - (s + s'))]
    dsimp only [A] at hmul ⊢; linarith
  have htime : 1 + |y - t| ≤ B * (1 + |(y + y') - (t + t')|) := by
    have htri : |y - t| ≤ |(y + y') - (t + t')| + |y'| + |t'| := by
      have h_ab := abs_add_le ((y + y') - (t + t')) (-y' + t')
      rw [show ((y + y') - (t + t')) + (-y' + t') = y - t by ring] at h_ab
      linarith [abs_add_le (-y') t', abs_neg y']
    have hmul : B + |(y + y') - (t + t')| ≤ B * (1 + |(y + y') - (t + t')|) := by
      nlinarith [abs_nonneg ((y + y') - (t + t'))]
    dsimp only [B] at hmul ⊢; linarith
  have hpx := (Real.rpow_le_rpow (hax_pos _).le hl1 hα0).trans_eq
    (Real.mul_rpow hA_pos.le (hax_pos _).le)
  have hpy := (Real.rpow_le_rpow (hby_pos _).le htime hβ0).trans_eq
    (Real.mul_rpow hB_pos.le (hby_pos _).le)
  set d₀ : ℝ := (1 + l1Norm (x - s)) ^ α * (1 + |y - t|) ^ β
  set d₁ : ℝ := (1 + l1Norm ((x + x') - (s + s'))) ^ α * (1 + |(y + y') - (t + t')|) ^ β
  have hd₀ : 0 < d₀ :=
    mul_pos (Real.rpow_pos_of_pos (hax_pos _) _) (Real.rpow_pos_of_pos (hby_pos _) _)
  have hd₁ : 0 < d₁ :=
    mul_pos (Real.rpow_pos_of_pos (hax_pos _) _) (Real.rpow_pos_of_pos (hby_pos _) _)
  have hshift : |K (x + x', y + y') (s + s', t + t')| ≤ (c * A ^ α * B ^ β) / d₀ := by
    refine (hbd (x + x') (y + y') (s + s') (t + t')).trans ((div_le_div_iff₀ hd₁ hd₀).2 ?_)
    have hd_le : d₀ ≤ A ^ α * B ^ β * d₁ := (mul_le_mul hpx hpy
      (Real.rpow_nonneg (hby_pos _).le _)
      (mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg (hax_pos _).le _))).trans_eq
      (by dsimp only [d₁]; ring)
    exact (mul_le_mul_of_nonneg_left hd_le hc.le).trans_eq (by ring)
  have hbase : |K (x, y) (s, t)| ≤ (c * A ^ α * B ^ β) / d₀ := by
    refine (hbd x y s t).trans (div_le_div_of_nonneg_right ?_ hd₀.le)
    have hAB := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA1 hα0) (Real.one_le_rpow hB1 hβ0)
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * (A ^ α * B ^ β) := mul_le_mul_of_nonneg_left hAB hc.le
      _ = c * A ^ α * B ^ β := by ring
  refine ((abs_sub _ _).trans (add_le_add hshift hbase)).trans_eq ?_
  dsimp only [K₀, c', d₀]; ring

/-- Under `IsRegularKernel`, for every `ε₀ > 0` there exists `θ' > 0` such that
`wNorm n K * wOscNorm n K θ < ε₀` for all `θ ∈ Set.Ioo 0 θ'`. -/
theorem exists_theta_wNorm_mul_wOscNorm_lt {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hreg : IsRegularKernel n K) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ θ' > 0, ∀ θ ∈ Set.Ioo 0 θ', wNorm n K * wOscNorm n K θ < ε₀ := by
  have hosc0 : Tendsto (fun θ : ℝ ↦ wOscNorm n K θ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [Function.comp_def, wOscNorm_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hreg.2.2
  have hmul0 : Tendsto (fun θ : ℝ ↦ wNorm n K * wOscNorm n K θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [mul_zero] using hosc0.const_mul (wNorm n K)
  obtain ⟨θ', hθ', hbd⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hmul0.eventually (gt_mem_nhds hε₀)))
  refine ⟨θ', hθ', fun θ hθ ↦ hbd ?_ hθ.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]; exact hθ.2

end OscillationWienerNorm

section ReconstructionOperators

/-- Finite-partition quasi-interpolation operator `Q_X f z = ∑ k, f (pts k) * β k z`. -/
noncomputable def quasiInterpOp {n : ℕ} {ι : Type*} [Fintype ι]
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ k : ι, f (pts k) * β k z

/-- Unfolding identity for `quasiInterpOp`. -/
theorem quasiInterpOp_def {n : ℕ} {ι : Type*} [Fintype ι]
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) :
    quasiInterpOp pts β f z = ∑ k : ι, f (pts k) * β k z := by rfl

/-- Finite-partition projected reconstruction operator
`S_X f z = ∑ k, f (pts k) * integralOp n K (β k) z`. -/
noncomputable def reconOp {ι : Type*} [Fintype ι] (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑ k : ι, f (pts k) * integralOp n K (β k) z

/-- Unfolding identity for `reconOp`. -/
theorem reconOp_def {ι : Type*} [Fintype ι] (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) :
    reconOp n K pts β f z = ∑ k : ι, f (pts k) * integralOp n K (β k) z := by rfl

/-- Additivity of `reconOp` in the input function. -/
theorem reconOp_add {ι : Type*} [Fintype ι] (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ) (f g : (Fin n → ℝ) × ℝ → ℝ) :
    reconOp n K pts β (f + g) = reconOp n K pts β f + reconOp n K pts β g := by
  ext z; simp only [reconOp_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `reconOp` with respect to subtraction. -/
theorem reconOp_sub {ι : Type*} [Fintype ι] (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ) (f g : (Fin n → ℝ) × ℝ → ℝ) :
    reconOp n K pts β (f - g) = reconOp n K pts β f - reconOp n K pts β g := by
  ext z; simp only [reconOp_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `reconOp`. -/
theorem reconOp_smul {ι : Type*} [Fintype ι] (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (a : ℝ) (f : (Fin n → ℝ) × ℝ → ℝ) :
    reconOp n K pts β (a • f) = a • reconOp n K pts β f := by
  ext z; simp only [reconOp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Countable-partition quasi-interpolation operator `Q_X f z = ∑' k, f (pts k) * β k z`. -/
noncomputable def tsumQuasiInterpOp {n : ℕ} {ι : Type*}
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑' k : ι, f (pts k) * β k z

/-- Unfolding identity for `tsumQuasiInterpOp`. -/
theorem tsumQuasiInterpOp_def {n : ℕ} {ι : Type*}
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) :
    tsumQuasiInterpOp pts β f z = ∑' k : ι, f (pts k) * β k z := by rfl

/-- Countable-partition projected reconstruction operator
`S_X f z = ∑' k, f (pts k) * integralOp n K (β k) z`. -/
noncomputable def tsumReconOp {ι : Type*} (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) : ℝ :=
  ∑' k : ι, f (pts k) * integralOp n K (β k) z

/-- Unfolding identity for `tsumReconOp`. -/
theorem tsumReconOp_def {ι : Type*} (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (z : (Fin n → ℝ) × ℝ) :
    tsumReconOp n K pts β f z = ∑' k : ι, f (pts k) * integralOp n K (β k) z := by rfl

/-- Iterative reconstruction sequence `f_0 = S_X f`, `f_{r+1} = S_X f + f_r - S_X f_r`. -/
def reconIter {α : Type*} (S_X : (α → ℝ) → (α → ℝ)) (f : α → ℝ) : ℕ → (α → ℝ) :=
  Nat.rec (S_X f) (fun _ prev z ↦ S_X f z + prev z - S_X prev z)

/-- Unfolding identity for `reconIter`. -/
theorem reconIter_def {α : Type*} (S_X : (α → ℝ) → (α → ℝ)) (f : α → ℝ) (r : ℕ) :
    reconIter S_X f r =
      Nat.rec (S_X f) (fun _ prev z ↦ S_X f z + prev z - S_X prev z) r := by rfl

@[simp]
theorem reconIter_zero {α : Type*} (S_X : (α → ℝ) → (α → ℝ)) (f : α → ℝ) :
    reconIter S_X f 0 = S_X f := by rfl

@[simp]
theorem reconIter_succ {α : Type*} (S_X : (α → ℝ) → (α → ℝ)) (f : α → ℝ) (r : ℕ) :
    reconIter S_X f (r + 1) =
      fun z ↦ S_X f z + reconIter S_X f r z - S_X (reconIter S_X f r) z := by rfl

/-- Error-iteration identity on a subtraction-closed set `V` on which `S_X` preserves `V` and
respects subtraction: `reconIter S_X f r ∈ V` and `f - f_r = (I - S_X)^{r+1} f`. -/
theorem sub_reconIter_eq_iterate_on {α : Type*} {S_X : (α → ℝ) → (α → ℝ)} {V : Set (α → ℝ)}
    (hsubV : ∀ u ∈ V, ∀ v ∈ V, u - v ∈ V) (hmap : ∀ u ∈ V, S_X u ∈ V)
    (hlin : ∀ u ∈ V, ∀ v ∈ V, S_X (u - v) = S_X u - S_X v)
    {f : α → ℝ} (hf : f ∈ V) (r : ℕ) :
    reconIter S_X f r ∈ V ∧
      ∀ z, f z - reconIter S_X f r z = (fun u w ↦ u w - S_X u w)^[r + 1] f z := by
  induction r with
  | zero =>
    refine ⟨hmap f hf, fun z ↦ ?_⟩
    rw [reconIter_zero, Nat.zero_add, Function.iterate_one]
  | succ r ih =>
    obtain ⟨hmem_r, heq_r⟩ := ih
    have hdiff_mem : f - reconIter S_X f r ∈ V := hsubV f hf (reconIter S_X f r) hmem_r
    have hlin_r := congrFun (hlin f hf (reconIter S_X f r) hmem_r)
    have hstep (z : α) : f z - reconIter S_X f (r + 1) z =
        (f z - reconIter S_X f r z) - S_X (f - reconIter S_X f r) z := by
      rw [reconIter_succ, hlin_r z]; simp only [Pi.sub_apply]; ring
    have hiter (z : α) :
        f z - reconIter S_X f (r + 1) z = (fun u w ↦ u w - S_X u w)^[r + 2] f z := by
      have hfun : f - reconIter S_X f r = (fun u w ↦ u w - S_X u w)^[r + 1] f := funext heq_r
      rw [hstep z]
      change (f - reconIter S_X f r) z - S_X (f - reconIter S_X f r) z = _
      rw [hfun]
      conv_rhs => rw [Function.iterate_succ_apply']
    have hmem_succ : reconIter S_X f (r + 1) ∈ V := by
      have hform : reconIter S_X f (r + 1) =
          f - ((f - reconIter S_X f r) - S_X (f - reconIter S_X f r)) := by
        ext z; have hz := hstep z; simp only [Pi.sub_apply] at hz ⊢; linarith
      rw [hform]; exact hsubV f hf _ (hsubV _ hdiff_mem _ (hmap _ hdiff_mem))
    exact ⟨hmem_succ, hiter⟩

/-- Global error-iteration identity `f z - reconIter S_X f r z = (I - S_X)^{r+1} f z`
whenever `S_X` preserves subtraction. -/
theorem sub_reconIter_eq_iterate {α : Type*} {S_X : (α → ℝ) → (α → ℝ)}
    (hsub : ∀ u v z, S_X (u - v) z = S_X u z - S_X v z) (f : α → ℝ) (r : ℕ) (z : α) :
    f z - reconIter S_X f r z = (fun u w ↦ u w - S_X u w)^[r + 1] f z :=
  (sub_reconIter_eq_iterate_on (V := Set.univ) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ trivial) (fun u _ v _ ↦ funext (hsub u v)) trivial r).2 z

/-- Error-iteration identity specialized to `reconOp n K pts β`. -/
theorem sub_reconIter_reconOp_eq_iterate {ι : Type*} [Fintype ι] (n : ℕ)
    (K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ)
    (pts : ι → (Fin n → ℝ) × ℝ) (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (f : (Fin n → ℝ) × ℝ → ℝ) (r : ℕ) (z : (Fin n → ℝ) × ℝ) :
    f z - reconIter (reconOp n K pts β) f r z =
      (fun u w ↦ u w - reconOp n K pts β u w)^[r + 1] f z :=
  sub_reconIter_eq_iterate (fun u v w ↦ congrFun (reconOp_sub n K pts β u v) w) f r z

end ReconstructionOperators

section SharedHelpers

private lemma integrable_kernel_mul {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ : ℝ} (hdec : HasKernelDecay n K p q c α β₀)
    (hreg : IsRegularKernel n K) {u : Pt n → ℝ} (hu : MemMixedFun n u p q) (z : Pt n) :
    Integrable (fun w ↦ K z w * u w) (measR n) := by
  obtain ⟨_, _, hKz⟩ := eMixedFunNorm_kernel_apply_le_of_hasKernelDecay hdec
    (one_le_conjExp hp) (one_le_conjExp hq)
    (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg)
  exact @MemMixedLp.integrable_mul _ _ _ _ volume volume _ _ ℝ _ (conjExp p) p (conjExp q) q
    (holderConjugate_conjExp hp).symm (holderConjugate_conjExp hq).symm _ _
    ((memMixedFun_iff ..).1 (hKz z).1) ((memMixedFun_iff ..).1 hu)

private lemma integralOp_sub_eq {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ : ℝ} (hdec : HasKernelDecay n K p q c α β₀)
    (hreg : IsRegularKernel n K) {u Q : Pt n → ℝ}
    (hu : u ∈ reproducingSubspace n K p q) (hQ : MemMixedFun n Q p q) :
    u - integralOp n K Q = integralOp n K (u - Q) := by
  ext z
  rw [Pi.sub_apply, ← hu.2 z, integralOp_def, integralOp_def, integralOp_def,
    ← integral_sub (integrable_kernel_mul hp hq hdec hreg hu.1 z)
      (integrable_kernel_mul hp hq hdec hreg hQ z)]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only; rw [Pi.sub_apply, mul_sub])

private lemma memMixedFun_of_ball_bound {n : ℕ} {g : Pt n → ℝ}
    (hg : AEStronglyMeasurable g (measR n)) {ctr : Pt n} {θ : ℝ} (hθ : 0 < θ)
    (hsupp : ∀ z, g z ≠ 0 → ‖z - ctr‖ < θ) (hbd : ∀ᵐ z ∂measR n, |g z| ≤ 1)
    (p q : ℝ≥0∞) : MemMixedFun n g p q := by
  set M : ℝ := 2 * (‖ctr‖ + θ)
  have hM : 0 ≤ M := by positivity
  have hsub : ∀ z, g z ≠ 0 → z ∈ boxSpace n M ×ˢ boxTime M := fun z hz ↦ by
    rw [← cube_def, cube_eq_closedBall_of_eq n hM, Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_add_le (z - ctr) ctr; rw [sub_add_cancel] at h1
    linarith [hsupp z hz, show M / 2 = ‖ctr‖ + θ by dsimp only [M]; ring]
  have hind_le : ∀ᵐ z ∂measR n, ‖g z‖ ≤
      ‖(boxSpace n M ×ˢ boxTime M).indicator (fun _ ↦ (1 : ℝ)) z‖ := hbd.mono fun z hz ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hgz : g z = 0 <;> [simp [hgz]; simp [hsub z hgz, hz]]
  refine (memMixedFun_iff _ _ _ _).2 ⟨hg,
    ((eMixedLpNorm_mono_ae hg hind_le p q).trans
      (eMixedLpNorm_indicator_prod_le (measurableSet_boxSpace n M)
        (measurableSet_boxTime M) p q)).trans_lt ?_⟩
  rw [volume_boxSpace hM, volume_boxTime M]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)

private lemma aestronglyMeasurable_lintegral_kernelOsc {n : ℕ}
    {K : Pt n → Pt n → ℝ} (hreg : IsRegularKernel n K) {θ : ℝ} (hθ : 0 < θ)
    {f : Pt n → ℝ} (hf : AEStronglyMeasurable f (measR n)) :
    AEStronglyMeasurable (fun z ↦ ∫⁻ w, kernelOsc n K θ z w * ‖f w‖ₑ ∂measR n) (measR n) := by
  have hKm := hreg.2.1 θ hθ
  refine ⟨_, ((hKm.measurable_mk.mul
    (hf.eNorm.measurable_mk.comp measurable_snd)).lintegral_prod_right'
    (ν := measR n)).stronglyMeasurable, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hKm.ae_eq_mk] with z hz
  refine lintegral_congr_ae ?_
  filter_upwards [hz, hf.eNorm.ae_eq_mk] with w hzw hgw
  change kernelOsc n K θ z w * ‖f w‖ₑ = hKm.mk _ (z, w) * hf.eNorm.mk _ w
  change kernelOsc n K θ z w = hKm.mk _ (z, w) at hzw
  rw [hzw, hgw]

private lemma eMixedFunNorm_lintegral_kernelOsc_le {n : ℕ} {K : Pt n → Pt n → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hreg : IsRegularKernel n K) {θ : ℝ} (hθ : 0 < θ)
    {u : Pt n → ℝ} (hu : AEStronglyMeasurable u (measR n)) :
    eMixedLpNorm (fun z ↦ ∫⁻ w, kernelOsc n K θ z w * ‖u w‖ₑ ∂measR n) p q volume volume ≤
      eWnorm n (kernelOsc n K θ) * eMixedFunNorm n u p q := by
  have hS := eMixedLpNorm_lintegral_mul_le (μ₁ := (volume : Measure (Fin n → ℝ)))
    (μ₂ := (volume : Measure ℝ)) (hreg.2.1 θ hθ) hu.eNorm hp hq
  have hrpow := eMixedLpNorm_enorm_rpow hu one_pos p q
  simp only [ENNReal.ofReal_one, one_mul, ENNReal.rpow_one] at hrpow
  rwa [hrpow, ← eMixedFunNorm_def, ← eWnorm_def] at hS

private lemma enorm_sum_sub_le_osc {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ θ : ℝ} (hdec : HasKernelDecay n K p q c α β₀)
    (hreg : IsRegularKernel n K) (hθ : 0 < θ) {u : Pt n → ℝ}
    (hu : u ∈ reproducingSubspace n K p q) {ι : Type*} (S : Finset ι) (pts : ι → Pt n)
    (β : ι → Pt n → ℝ) (z : Pt n) (hβnn : ∀ k, 0 ≤ β k z)
    (hβsupp : ∀ k, β k z ≠ 0 → ‖z - pts k‖ < θ) (hβsum : ∑ k ∈ S, β k z ≤ 1) :
    ‖∑ k ∈ S, β k z * (u z - u (pts k))‖ₑ ≤
      ∫⁻ w, kernelOsc n K θ z w * ‖u w‖ₑ ∂measR n := by
  set Osc := ∫⁻ w, kernelOsc n K θ z w * ‖u w‖ₑ ∂measR n
  refine (eNorm_sum_le S _).trans ?_
  have hsub (k : ι) (hkz : β k z ≠ 0) : ‖u z - u (pts k)‖ₑ ≤ Osc := by
    rw [← hu.2 z, ← hu.2 (pts k), integralOp_def, integralOp_def,
      ← integral_sub (integrable_kernel_mul hp hq hdec hreg hu.1 z)
        (integrable_kernel_mul hp hq hdec hreg hu.1 (pts k))]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
    rw [← sub_mul, eNorm_mul, eNorm_sub_rev]
    have hzu := hβsupp k hkz; rw [norm_sub_rev] at hzu
    gcongr; exact enorm_sub_le_kernelOsc hzu (by simpa only [sub_self, norm_zero] using hθ)
  have hterm (k : ι) : ‖β k z * (u z - u (pts k))‖ₑ ≤ ‖β k z‖ₑ * Osc := by
    rw [eNorm_mul]; by_cases hkz : β k z = 0 <;> [simp [hkz]; exact by have := hsub k hkz; gcongr]
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← Finset.sum_mul]
  calc (∑ k ∈ S, ‖β k z‖ₑ) * Osc
      = ENNReal.ofReal (∑ k ∈ S, β k z) * Osc := by
        congr 1; rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hβnn k]
        exact Finset.sum_congr rfl fun k _ ↦ Real.eNorm_of_nonneg (hβnn k)
    _ ≤ 1 * Osc := by gcongr; exact ENNReal.ofReal_le_one.2 hβsum
    _ = Osc := one_mul _

end SharedHelpers

section OneStepAndL2Complement

/-- One-step residual estimate for the finite-partition reconstruction operator `reconOp`:
for any `f ∈ reproducingSubspace n K p q` (`1 ≤ p, q ≤ ∞`), `reconOp n K pts β f` belongs to
`reproducingSubspace n K p q` and its global `L^{p, q}(ℝ^{n+1})` residual is bounded by
`wNorm n K * (wOscNorm n K θ * mixedFunNorm n f p q + mixedFunNormOn n (cube n R S)ᶜ f p q)`. -/
theorem thm4_6_oneStep_residual {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ R S θ : ℝ}
    (hdec : HasKernelDecay n K p q c α β₀) (hreg : IsRegularKernel n K)
    (hIdem : IsIdempotentKernel n K p q) (hθ : 0 < θ)
    {ι : Type*} [Fintype ι] (pts : ι → (Fin n → ℝ) × ℝ)
    (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (hβm : ∀ k, AEStronglyMeasurable (β k) ((volume : Measure (Fin n → ℝ)).prod volume))
    (hβnn : ∀ k z, 0 ≤ β k z) (hβsupp : ∀ k z, β k z ≠ 0 → ‖z - pts k‖ < θ)
    (hβsum_le : ∀ z, ∑ k, β k z ≤ 1) (hβsum_cube : ∀ z ∈ cube n R S, ∑ k, β k z = 1)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q) :
    reconOp n K pts β f ∈ reproducingSubspace n K p q ∧
      mixedFunNorm n (f - reconOp n K pts β f) p q ≤
        wNorm n K * (wOscNorm n K θ * mixedFunNorm n f p q +
          mixedFunNormOn n (cube n R S)ᶜ f p q) := by
  have hβmem (k : ι) : MemMixedFun n (β k) p q :=
    memMixedFun_of_ball_bound (hβm k) hθ (hβsupp k) (Eventually.of_forall fun z ↦ by
      rw [abs_of_nonneg (hβnn k z)]
      exact (Finset.single_le_sum (fun j _ ↦ hβnn j z) (Finset.mem_univ k)).trans (hβsum_le z))
      p q
  set Q := quasiInterpOp pts β f
  have hQmem : MemMixedFun n Q p q := by
    rw [memMixedFun_iff, show Q = ∑ k : ι, f (pts k) • β k by ext z; simp [Q, quasiInterpOp_def]]
    exact Finset.sum_induction _ (fun g ↦ MemMixedLp g p q volume volume)
      (fun _ _ h₁ h₂ ↦ h₁.add hp hq h₂) MemMixedLp.zero fun k _ ↦
        ((memMixedFun_iff ..).1 (hβmem k)).const_smul (f (pts k))
  have hrecon_eq (z : Pt n) : reconOp n K pts β f z = integralOp n K Q z := by
    have hKβ (k : ι) : Integrable (fun w ↦ K z w * (f (pts k) * β k w)) (measR n) :=
      ((integrable_kernel_mul hp hq hdec hreg (hβmem k) z).const_mul (f (pts k))).congr
        (Eventually.of_forall fun w ↦ by dsimp only; ring)
    have hsum : (fun w ↦ K z w * Q w) = fun w ↦ ∑ k : ι, K z w * (f (pts k) * β k w) := by
      ext w; simp [Q, quasiInterpOp_def, Finset.mul_sum]
    rw [integralOp_def, reconOp_def, hsum, integral_finsetSum _ fun k _ ↦ hKβ k]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integralOp_def, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only; ring)
  have hIQ := hIdem Q hQmem
  have hrecon_fun : reconOp n K pts β f = integralOp n K Q := funext hrecon_eq
  refine ⟨by rw [hrecon_fun]; exact (mem_reproducingSubspace_iff ..).2 ⟨hIQ.1, hIQ.2⟩, ?_⟩
  have hdiff_eq : f - reconOp n K pts β f = integralOp n K (f - Q) := by
    rw [hrecon_fun]; exact integralOp_sub_eq hp hq hdec hreg hf hQmem
  set OscFn : Pt n → ℝ≥0∞ := fun z ↦ ∫⁻ w, kernelOsc n K θ z w * ‖f w‖ₑ ∂measR n
  have hpt (z : Pt n) : ‖(f - Q) z‖ₑ ≤ OscFn z + ‖(cube n R S)ᶜ.indicator f z‖ₑ := by
    have hid : (f - Q) z = (1 - ∑ k : ι, β k z) * f z + ∑ k : ι, β k z * (f z - f (pts k)) := by
      have h1 : ∑ k : ι, β k z * (f z - f (pts k)) =
          (∑ k : ι, β k z) * f z - ∑ k : ι, f (pts k) * β k z := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (β _ z) (f (pts _))]
      simp only [Pi.sub_apply, Q, quasiInterpOp_def]; linarith
    have h1 : ‖(1 - ∑ k : ι, β k z) * f z‖ₑ ≤ ‖(cube n R S)ᶜ.indicator f z‖ₑ := by
      by_cases hz : z ∈ cube n R S
      · rw [hβsum_cube z hz, sub_self, zero_mul, eNorm_zero]; exact bot_le
      · rw [Set.indicator_of_mem (show z ∈ (cube n R S)ᶜ from hz), eNorm_mul]
        have h01 : |1 - ∑ k : ι, β k z| ≤ 1 := abs_le.2 ⟨by linarith [hβsum_le z],
          by linarith [Finset.sum_nonneg (s := (Finset.univ : Finset ι)) fun k _ ↦ hβnn k z]⟩
        calc ‖1 - ∑ k : ι, β k z‖ₑ * ‖f z‖ₑ
            ≤ 1 * ‖f z‖ₑ := by
              gcongr; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]; exact h01
          _ = ‖f z‖ₑ := one_mul _
    rw [hid]
    exact ((eNorm_add_le _ _).trans (add_le_add h1 (enorm_sum_sub_le_osc hp hq hdec hreg hθ hf
      Finset.univ pts β z (fun k ↦ hβnn k z) (fun k ↦ hβsupp k z) (hβsum_le z)))).trans_eq
      (add_comm _ _)
  have hfm : AEStronglyMeasurable f (measR n) := ((memMixedFun_iff ..).1 hf.1).1
  have hQdiff_m : AEStronglyMeasurable (f - Q) (measR n) :=
    hfm.sub ((memMixedFun_iff ..).1 hQmem).1
  have hInd_m : AEStronglyMeasurable (fun z ↦ ‖(cube n R S)ᶜ.indicator f z‖ₑ) (measR n) :=
    (hfm.indicator (measurableSet_cube n R S).compl).eNorm.aestronglyMeasurable
  have hFQ_le : eMixedFunNorm n (f - Q) p q ≤
      eWnorm n (kernelOsc n K θ) * eMixedFunNorm n f p q +
        eMixedFunNormOn n (cube n R S)ᶜ f p q := by
    rw [eMixedFunNorm_def]
    refine (eMixedLpNorm_mono_enorm_ae
      (g := fun z ↦ OscFn z + ‖(cube n R S)ᶜ.indicator f z‖ₑ) hQdiff_m
      (Eventually.of_forall fun z ↦ by rw [eNorm_eq_self]; exact hpt z) p q).trans ?_
    refine (eMixedLpNorm_add_le hp hq
      ((aestronglyMeasurable_lintegral_kernelOsc hreg hθ hfm).add hInd_m)).trans
      (add_le_add (eMixedFunNorm_lintegral_kernelOsc_le hp hq hreg hθ hfm) ?_)
    have hrpow := eMixedLpNorm_enorm_rpow
      (hfm.indicator (measurableSet_cube n R S).compl) one_pos p q
    simp only [ENNReal.ofReal_one, one_mul, ENNReal.rpow_one] at hrpow
    rw [eMixedFunNormOn_def, hrpow]
  have hfin_K : eWnorm n (fun z w ↦ ‖K z w‖ₑ) ≠ ∞ := (eWnorm_lt_top_of_hasKernelDecay hdec).ne
  have hfin_osc : eWnorm n (kernelOsc n K θ) ≠ ∞ := (eWnorm_kernelOsc_lt_top hdec hθ).ne
  have hfin_f : eMixedFunNorm n f p q ≠ ∞ := ((memMixedFun_iff ..).1 hf.1).eMixedLpNorm_ne_top
  have hfin_comp : eMixedFunNormOn n (cube n R S)ᶜ f p q ≠ ∞ :=
    ((eMixedLpNorm_mono_enorm_ae (hfm.indicator (measurableSet_cube n R S).compl)
      (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ (cube n R S)ᶜ <;> simp [hz]) p q).trans_lt
      ((memMixedFun_iff ..).1 hf.1).eMixedLpNorm_lt_top).ne
  have hfin_rhs : eWnorm n (fun z w ↦ ‖K z w‖ₑ) * (eWnorm n (kernelOsc n K θ) *
      eMixedFunNorm n f p q + eMixedFunNormOn n (cube n R S)ᶜ f p q) ≠ ∞ :=
    ENNReal.mul_ne_top hfin_K (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hfin_osc hfin_f, hfin_comp⟩)
  have he_bound : eMixedFunNorm n (f - reconOp n K pts β f) p q ≤
      eWnorm n (fun z w ↦ ‖K z w‖ₑ) * (eWnorm n (kernelOsc n K θ) *
        eMixedFunNorm n f p q + eMixedFunNormOn n (cube n R S)ᶜ f p q) := by
    rw [hdiff_eq]
    exact (eMixedFunNorm_integralOp_le hreg.1 hQdiff_m hp hq).trans (by gcongr)
  rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
  refine (ENNReal.toReal_mono hfin_rhs he_bound).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top hfin_osc hfin_f) hfin_comp,
    ENNReal.toReal_mul, wNorm_def, wOscNorm_def, mixedFunNorm_def, mixedLpNorm_def,
    ← eMixedFunNorm_def, mixedFunNormOn_def, mixedLpNorm_def, ← eMixedFunNormOn_def]

/-- Sharp `L^{2, 2}` complementary exterior norm bound: for `0 ≤ δ ≤ 1` and
`f ∈ concentratedSet n K 2 2 R S δ`,
`mixedFunNormOn n (cube n R S)ᶜ f 2 2 ≤ Real.sqrt (2 * δ - δ ^ 2) * mixedFunNorm n f 2 2`. -/
theorem mixedFunNormOn_compl_cube_le_of_mem_concentrated {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {R S δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {f : (Fin n → ℝ) × ℝ → ℝ}
    (hf : f ∈ concentratedSet n K 2 2 R S δ) :
    mixedFunNormOn n (cube n R S)ᶜ f 2 2 ≤ Real.sqrt (2 * δ - δ ^ 2) * mixedFunNorm n f 2 2 := by
  classical
  rw [mem_concentratedSet_iff] at hf; obtain ⟨hfsub, hconc⟩ := hf
  have hfaesm := ((memMixedFun_iff ..).1 hfsub.1).1
  set C := cube n R S; have hCm : MeasurableSet C := measurableSet_cube n R S
  have hC_aesm := hfaesm.indicator hCm; have hCc_aesm := hfaesm.indicator hCm.compl
  have hsq_eq (g : Pt n → ℝ) (hg : AEStronglyMeasurable g (measR n)) :
      eMixedFunNorm n g 2 2 ^ (2 : ℝ) = ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂measR n := by
    rw [eMixedFunNorm_def, eMixedLpNorm_eq_eLpNorm_prod hg 2,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  set f' : Pt n → ℝ := hfaesm.mk f
  have hadd_e : eMixedFunNorm n f 2 2 ^ (2 : ℝ) =
      eMixedFunNormOn n C f 2 2 ^ (2 : ℝ) + eMixedFunNormOn n Cᶜ f 2 2 ^ (2 : ℝ) := by
    rw [eMixedFunNormOn_def, ← eMixedFunNorm_def, eMixedFunNormOn_def, ← eMixedFunNorm_def,
      hsq_eq f hfaesm, hsq_eq (C.indicator f) hC_aesm, hsq_eq (Cᶜ.indicator f) hCc_aesm]
    have hsplit : (fun z ↦ ‖f z‖ₑ ^ (2 : ℝ)) =ᵐ[measR n]
        fun z ↦ ‖C.indicator f' z‖ₑ ^ (2 : ℝ) + ‖Cᶜ.indicator f' z‖ₑ ^ (2 : ℝ) :=
      hfaesm.ae_eq_mk.mono fun z hz ↦ by
        change f z = f' z at hz; by_cases hzc : z ∈ C <;> simp [hzc, hz]
    have hAE (A : Set (Pt n)) : (fun z ↦ ‖A.indicator f z‖ₑ ^ (2 : ℝ)) =ᵐ[measR n]
        fun z ↦ ‖A.indicator f' z‖ₑ ^ (2 : ℝ) :=
      hfaesm.ae_eq_mk.mono fun z hz ↦ by
        change f z = f' z at hz; by_cases hzc : z ∈ A <;> simp [hzc, hz]
    rw [lintegral_congr_ae hsplit, lintegral_congr_ae (hAE C), lintegral_congr_ae (hAE Cᶜ)]
    exact lintegral_add_left ((hfaesm.measurable_mk.indicator hCm).eNorm.pow_const _) _
  have hfin_f := ((memMixedFun_iff ..).1 hfsub.1).eMixedLpNorm_lt_top
  have hfin_ind (A : Set (Pt n)) (hA : AEStronglyMeasurable (A.indicator f) (measR n)) :
      eMixedFunNormOn n A f 2 2 ^ (2 : ℝ) ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_; rw [eMixedFunNormOn_def]
    exact ((eMixedLpNorm_mono_enorm_ae hA (Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ A <;> simp [hz]) 2 2).trans_lt
      ((eMixedFunNorm_def n f 2 2).symm ▸ hfin_f)).ne
  have hpyth : mixedFunNorm n f 2 2 ^ 2 =
      mixedFunNormOn n C f 2 2 ^ 2 + mixedFunNormOn n Cᶜ f 2 2 ^ 2 := by
    have htr := congrArg ENNReal.toReal hadd_e
    rw [ENNReal.toReal_add (hfin_ind C hC_aesm) (hfin_ind Cᶜ hCc_aesm),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htr
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at htr
    rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def,
      mixedFunNormOn_def, mixedLpNorm_def, ← eMixedFunNormOn_def,
      mixedFunNormOn_def, mixedLpNorm_def, ← eMixedFunNormOn_def]
    exact htr
  rw [← mixedFunNormOn_cube_eq] at hconc
  have hconc_sq : (1 - δ) ^ 2 * mixedFunNorm n f 2 2 ^ 2 ≤ mixedFunNormOn n C f 2 2 ^ 2 := by
    have hmul := mul_self_le_mul_self
      (mul_nonneg (sub_nonneg.2 hδ1) (mixedFunNorm_nonneg n f 2 2)) hconc
    nlinarith
  have hCc_sq : mixedFunNormOn n Cᶜ f 2 2 ^ 2 ≤ (2 * δ - δ ^ 2) * mixedFunNorm n f 2 2 ^ 2 := by
    nlinarith
  have h2δ : 0 ≤ 2 * δ - δ ^ 2 := by nlinarith
  calc mixedFunNormOn n Cᶜ f 2 2
      = Real.sqrt (mixedFunNormOn n Cᶜ f 2 2 ^ 2) :=
        (Real.sqrt_sq (mixedFunNormOn_nonneg n Cᶜ f 2 2)).symm
    _ ≤ Real.sqrt ((2 * δ - δ ^ 2) * mixedFunNorm n f 2 2 ^ 2) := Real.sqrt_le_sqrt hCc_sq
    _ = Real.sqrt (2 * δ - δ ^ 2) * mixedFunNorm n f 2 2 := by
        rw [Real.sqrt_mul h2δ, Real.sqrt_sq (mixedFunNorm_nonneg n f 2 2)]

/-- Combined `L^{2, 2}` one-step residual bound for `δ`-concentrated signals (`0 ≤ δ ≤ 1`). -/
theorem thm4_6_l2_complement_bound {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {c α β₀ R S θ δ : ℝ} (hdec : HasKernelDecay n K 2 2 c α β₀)
    (hreg : IsRegularKernel n K) (hIdem : IsIdempotentKernel n K 2 2) (hθ : 0 < θ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ι : Type*} [Fintype ι] (pts : ι → (Fin n → ℝ) × ℝ)
    (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (hβm : ∀ k, AEStronglyMeasurable (β k) ((volume : Measure (Fin n → ℝ)).prod volume))
    (hβnn : ∀ k z, 0 ≤ β k z) (hβsupp : ∀ k z, β k z ≠ 0 → ‖z - pts k‖ < θ)
    (hβsum_le : ∀ z, ∑ k, β k z ≤ 1) (hβsum_cube : ∀ z ∈ cube n R S, ∑ k, β k z = 1)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ concentratedSet n K 2 2 R S δ) :
    reconOp n K pts β f ∈ reproducingSubspace n K 2 2 ∧
      mixedFunNormOn n (cube n R S)ᶜ f 2 2 ≤ Real.sqrt (2 * δ - δ ^ 2) * mixedFunNorm n f 2 2 ∧
      mixedFunNorm n (f - reconOp n K pts β f) 2 2 ≤
        wNorm n K * (wOscNorm n K θ + Real.sqrt (2 * δ - δ ^ 2)) * mixedFunNorm n f 2 2 := by
  have hcomp := mixedFunNormOn_compl_cube_le_of_mem_concentrated hδ0 hδ1 hf
  have hres := thm4_6_oneStep_residual (p := 2) (q := 2) (by norm_num) (by norm_num) hdec hreg
    hIdem hθ pts β hβm hβnn hβsupp hβsum_le hβsum_cube (R := R) (S := S)
    ((mem_concentratedSet_iff ..).1 hf).1
  refine ⟨hres.1, hcomp, hres.2.trans ?_⟩
  have hinner : wOscNorm n K θ * mixedFunNorm n f 2 2 + mixedFunNormOn n (cube n R S)ᶜ f 2 2 ≤
      (wOscNorm n K θ + Real.sqrt (2 * δ - δ ^ 2)) * mixedFunNorm n f 2 2 := by
    rw [add_mul]; gcongr
  calc wNorm n K * (wOscNorm n K θ * mixedFunNorm n f 2 2 + mixedFunNormOn n (cube n R S)ᶜ f 2 2)
      ≤ wNorm n K * ((wOscNorm n K θ + Real.sqrt (2 * δ - δ ^ 2)) * mixedFunNorm n f 2 2) :=
        mul_le_mul_of_nonneg_left hinner (wNorm_nonneg n K)
    _ = wNorm n K * (wOscNorm n K θ + Real.sqrt (2 * δ - δ ^ 2)) * mixedFunNorm n f 2 2 := by ring

end OneStepAndL2Complement

section ExponentialConvergence

/-- Abstract contractive exponential convergence for `reconIter S_X f` when `S_X` preserves
`reproducingSubspace n K p q`, respects subtraction on it, and satisfies the contraction bound
`mixedFunNorm n (u - S_X u) p q ≤ γ * mixedFunNorm n u p q` with `0 ≤ γ < 1`. -/
theorem reconIter_exponential_convergence {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ : ℝ} (hdec : HasKernelDecay n K p q c α β₀)
    (hreg : IsRegularKernel n K)
    (S_X : ((Fin n → ℝ) × ℝ → ℝ) → ((Fin n → ℝ) × ℝ → ℝ))
    (hmap : ∀ u ∈ reproducingSubspace n K p q, S_X u ∈ reproducingSubspace n K p q)
    (hsub : ∀ u ∈ reproducingSubspace n K p q, ∀ v ∈ reproducingSubspace n K p q,
      S_X (u - v) = S_X u - S_X v)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hcontr : ∀ u ∈ reproducingSubspace n K p q,
      mixedFunNorm n (u - S_X u) p q ≤ γ * mixedFunNorm n u p q)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q) :
    (∀ r : ℕ, reconIter S_X f r ∈ reproducingSubspace n K p q) ∧
      (∀ r : ℕ, mixedFunNorm n (f - reconIter S_X f r) p q ≤
        γ ^ (r + 1) * mixedFunNorm n f p q) ∧
      Tendsto (fun r : ℕ ↦ mixedFunNorm n (f - reconIter S_X f r) p q) atTop (𝓝 0) := by
  have hsubV : ∀ u ∈ reproducingSubspace n K p q, ∀ v ∈ reproducingSubspace n K p q,
      u - v ∈ reproducingSubspace n K p q := fun u hu v hv ↦ by
    refine (mem_reproducingSubspace_iff ..).2
      ⟨((memMixedFun_iff ..).1 hu.1).sub hp hq ((memMixedFun_iff ..).1 hv.1), fun z ↦ ?_⟩
    rw [integralOp_def, show (fun w ↦ K z w * (u - v) w) = fun w ↦ K z w * u w - K z w * v w
        from funext fun _ ↦ by simp [mul_sub],
      integral_sub (integrable_kernel_mul hp hq hdec hreg hu.1 z)
        (integrable_kernel_mul hp hq hdec hreg hv.1 z),
      ← integralOp_def, ← integralOp_def, hu.2 z, hv.2 z]; rfl
  have hiter_bd (k : ℕ) : (fun u w ↦ u w - S_X u w)^[k] f ∈ reproducingSubspace n K p q ∧
      mixedFunNorm n ((fun u w ↦ u w - S_X u w)^[k] f) p q ≤ γ ^ k * mixedFunNorm n f p q := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hsubV _ ih.1 _ (hmap _ ih.1), (hcontr _ ih.1).trans
        ((mul_le_mul_of_nonneg_left ih.2 hγ0).trans_eq (by rw [← mul_assoc, pow_succ']))⟩
  have hrec_bd (r : ℕ) :
      mixedFunNorm n (f - reconIter S_X f r) p q ≤ γ ^ (r + 1) * mixedFunNorm n f p q := by
    rw [show f - reconIter S_X f r = (fun u w ↦ u w - S_X u w)^[r + 1] f from
      funext (sub_reconIter_eq_iterate_on hsubV hmap hsub hf r).2]
    exact (hiter_bd (r + 1)).2
  have hpow0 : Tendsto (fun r : ℕ ↦ γ ^ (r + 1) * mixedFunNorm n f p q) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp
      (tendsto_add_atTop_nat 1)).mul_const (mixedFunNorm n f p q)
    dsimp only [Function.comp_def] at h1; simpa only [zero_mul] using h1
  exact ⟨fun r ↦ (sub_reconIter_eq_iterate_on hsubV hmap hsub hf r).1, hrec_bd,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun r ↦ mixedFunNorm_nonneg n (f - reconIter S_X f r) p q) hrec_bd⟩

private lemma lintegral_enorm_kernel_apply_le_eWnorm {n : ℕ}
    {K : Pt n → Pt n → ℝ} (hreg : IsRegularKernel n K) (z : Pt n) :
    ∫⁻ w, ‖K z w‖ₑ ∂measR n ≤ eWnorm n fun u v ↦ ‖K u v‖ₑ := by
  rcases z with ⟨x, y⟩
  rw [measR, lintegral_prod_symm _
    (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg (x, y)).eNorm]
  calc ∫⁻ t : ℝ, ∫⁻ s : Fin n → ℝ, ‖K (x, y) (s, t)‖ₑ ∂volume ∂volume
      ≤ ∫⁻ t : ℝ, eW0Norm (volume : Measure (Fin n → ℝ))
          (fun x' s' ↦ ‖K (x', y) (s', t)‖ₑ) ∂volume :=
        lintegral_mono fun t ↦ (le_iSup (fun x' ↦
          ∫⁻ s, ‖K (x', y) (s, t)‖ₑ ∂volume) x).trans (le_max_left _ _)
    _ ≤ eWnorm n fun u v ↦ ‖K u v‖ₑ := by
        rw [eWnorm_def]; exact (le_iSup (fun y' ↦ ∫⁻ t, eW0Norm volume
          (fun x' s' ↦ ‖K (x', y') (s', t)‖ₑ) ∂volume) y).trans (le_max_left _ _)

private lemma abs_reproducing_le_mul_norm {n : ℕ} {K : Pt n → Pt n → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ : ℝ} (hdec : HasKernelDecay n K p q c α β₀)
    (hreg : IsRegularKernel n K) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ f ∈ reproducingSubspace n K p q, ∀ z,
      |f z| ≤ M₀ * mixedFunNorm n f p q := by
  obtain ⟨M, hM, hKz⟩ := eMixedFunNorm_kernel_apply_le_of_hasKernelDecay hdec
    (one_le_conjExp hp) (one_le_conjExp hq)
    (aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg)
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun f hf z ↦ ?_⟩
  rw [← hf.2 z, integralOp_def]
  have hpair := @abs_integral_mul_le_mixedLpNorm_mul (Fin n → ℝ) ℝ _ _ volume volume _ _
    (conjExp p) p (conjExp q) q (holderConjugate_conjExp hp).symm
    (holderConjugate_conjExp hq).symm (K z) f
    ((memMixedFun_iff ..).1 (hKz z).1) ((memMixedFun_iff ..).1 hf.1)
  rw [← mixedFunNorm_def (f := K z), ← mixedFunNorm_def (f := f)] at hpair
  refine hpair.trans (mul_le_mul_of_nonneg_right ?_ (mixedFunNorm_nonneg _ _ _ _))
  rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
  exact ENNReal.toReal_mono hM.ne (hKz z).2

private lemma summable_of_tsum_enorm_ne_top' {ι : Type*} {f : ι → ℝ}
    (hf : ∑' i, ‖f i‖ₑ ≠ ∞) : Summable f := by
  refine Summable.of_norm (summable_of_sum_le (c := (∑' i, ‖f i‖ₑ).toReal)
    (fun i ↦ norm_nonneg (f i)) fun s ↦ ?_)
  rw [show ∑ i ∈ s, ‖f i‖ = (∑ i ∈ s, ‖f i‖ₑ).toReal by
    rw [ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]]
  exact ENNReal.toReal_mono hf (CompleteLattice.summable.sum_le_tsum s (fun _ _ ↦ zero_le))

private lemma tsum_eq_fin_support {ι α γ : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {β : ι → γ} [Zero γ] (hfin : {k | β k ≠ 0}.Finite) (g : ι → α)
    (hg : ∀ k, β k = 0 → g k = 0) : ∑' k : ι, g k = ∑ k ∈ hfin.toFinset, g k :=
  tsum_eq_sum fun k hk ↦ hg k (by by_contra hne; exact hk (hfin.mem_toFinset.2 hne))

/-- Full-space exponential convergence of `reconIter (tsumReconOp n K pts β) f` for any
countable locally finite partition of unity `{β_k : k ∈ ι}` covering `ℝ^{n+1}` almost
everywhere with `supp(β_k) ⊆ ball (pts k) θ` and `wNorm n K * wOscNorm n K θ < 1`. -/
theorem thm4_6_exponential_convergence {n : ℕ}
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ θ : ℝ}
    (hdec : HasKernelDecay n K p q c α β₀) (hreg : IsRegularKernel n K)
    (hIdem : IsIdempotentKernel n K p q) (hθ : 0 < θ)
    {ι : Type*} [Countable ι] (pts : ι → (Fin n → ℝ) × ℝ)
    (β : ι → (Fin n → ℝ) × ℝ → ℝ)
    (hβm : ∀ k, AEStronglyMeasurable (β k) ((volume : Measure (Fin n → ℝ)).prod volume))
    (hβnn : ∀ k z, 0 ≤ β k z) (hβsupp : ∀ k z, β k z ≠ 0 → ‖z - pts k‖ < θ)
    (hβfin : ∀ z, {k : ι | β k z ≠ 0}.Finite)
    (hβae : ∀ᵐ z ∂((volume : Measure (Fin n → ℝ)).prod volume), ∑' k : ι, β k z = 1)
    (hcontr : wNorm n K * wOscNorm n K θ < 1)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q) :
    (∀ r : ℕ, reconIter (tsumReconOp n K pts β) f r ∈ reproducingSubspace n K p q) ∧
      (∀ r : ℕ, mixedFunNorm n (f - reconIter (tsumReconOp n K pts β) f r) p q ≤
        (wNorm n K * wOscNorm n K θ) ^ (r + 1) * mixedFunNorm n f p q) ∧
      Tendsto (fun r : ℕ ↦ mixedFunNorm n (f - reconIter (tsumReconOp n K pts β) f r) p q)
        atTop (𝓝 0) := by
  classical
  obtain ⟨M₀, _, hpt_bd⟩ := abs_reproducing_le_mul_norm hp hq hdec hreg
  have hK_lt := eWnorm_lt_top_of_hasKernelDecay hdec
  have hosc_lt := eWnorm_kernelOsc_lt_top hdec hθ
  have htsum_enorm_one : ∀ᵐ w ∂measR n, ∑' k : ι, ‖β k w‖ₑ = 1 :=
    hβae.mono fun w hw ↦ by
      rw [tsum_eq_fin_support (hβfin w) (fun k ↦ ‖β k w‖ₑ) (fun k hk ↦ by simp [hk])]
      have hS1 : ∑ k ∈ (hβfin w).toFinset, β k w = 1 :=
        (tsum_eq_fin_support (hβfin w) (fun k ↦ β k w) (fun _ h ↦ h)).symm.trans hw
      calc ∑ k ∈ (hβfin w).toFinset, ‖β k w‖ₑ
          = ENNReal.ofReal (∑ k ∈ (hβfin w).toFinset, β k w) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hβnn k w]
            exact Finset.sum_congr rfl fun k _ ↦ Real.eNorm_of_nonneg (hβnn k w)
        _ = 1 := by rw [hS1, ENNReal.ofReal_one]
  have htsum_comm {u : Pt n → ℝ} (hu : u ∈ reproducingSubspace n K p q) :
      MemMixedFun n (tsumQuasiInterpOp pts β u) p q ∧
        eMixedFunNorm n (u - tsumQuasiInterpOp pts β u) p q ≤
          eWnorm n (kernelOsc n K θ) * eMixedFunNorm n u p q ∧
        (∀ z, Summable fun k : ι ↦ u (pts k) * integralOp n K (β k) z) ∧
        (∀ z, tsumReconOp n K pts β u z = integralOp n K (tsumQuasiInterpOp pts β u) z) := by
    set Q := tsumQuasiInterpOp pts β u
    have hum := ((memMixedFun_iff ..).1 hu.1).1
    have hQdiff_aesm : AEStronglyMeasurable (u - Q) (measR n) :=
      hum.sub (AEStronglyMeasurable.tsum fun k ↦ aestronglyMeasurable_const.mul (hβm k))
    have hpt_ae : ∀ᵐ z ∂measR n, ‖(u - Q) z‖ₑ ≤
        ∫⁻ w, kernelOsc n K θ z w * ‖u w‖ₑ ∂measR n := hβae.mono fun z hz ↦ by
      set S := (hβfin z).toFinset
      have hS1 : ∑ k ∈ S, β k z = 1 :=
        (tsum_eq_fin_support (hβfin z) (fun k ↦ β k z) (fun _ h ↦ h)).symm.trans hz
      have hQz : Q z = ∑ k ∈ S, u (pts k) * β k z :=
        tsum_eq_fin_support (hβfin z) (fun k ↦ u (pts k) * β k z) (fun k hk ↦ by simp [hk])
      have hid : u z - Q z = ∑ k ∈ S, β k z * (u z - u (pts k)) := by
        rw [hQz, show ∑ k ∈ S, β k z * (u z - u (pts k)) =
            ∑ k ∈ S, (β k z * u z - u (pts k) * β k z) from
          Finset.sum_congr rfl fun k _ ↦ by ring,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hS1, one_mul]
      rw [Pi.sub_apply, hid]
      exact enorm_sum_sub_le_osc hp hq hdec hreg hθ hu S pts β z
        (fun k ↦ hβnn k z) (fun k ↦ hβsupp k z) hS1.le
    have hdiff_le : eMixedFunNorm n (u - Q) p q ≤
        eWnorm n (kernelOsc n K θ) * eMixedFunNorm n u p q := by
      rw [eMixedFunNorm_def]
      exact (eMixedLpNorm_mono_enorm_ae hQdiff_aesm (hpt_ae.mono fun z hz ↦ by
        rw [eNorm_eq_self]; exact hz) p q).trans
        (eMixedFunNorm_lintegral_kernelOsc_le hp hq hreg hθ hum)
    have hdiff_mem : MemMixedFun n (u - Q) p q := (memMixedFun_iff ..).2 ⟨hQdiff_aesm, by
      rw [← eMixedFunNorm_def]
      exact hdiff_le.trans_lt (ENNReal.mul_lt_top hosc_lt
        ((memMixedFun_iff ..).1 hu.1).eMixedLpNorm_lt_top)⟩
    have hQmem : MemMixedFun n Q p q := by
      rw [show Q = u - (u - Q) by ext z; simp]
      exact (memMixedFun_iff ..).2
        (((memMixedFun_iff ..).1 hu.1).sub hp hq ((memMixedFun_iff ..).1 hdiff_mem))
    have htsum_bd (z : Pt n) :
        ∑' k : ι, ∫⁻ w, ‖K z w * (u (pts k) * β k w)‖ₑ ∂measR n ≠ ∞ := by
      set Cu := ENNReal.ofReal (M₀ * mixedFunNorm n u p q)
      have hterm (k : ι) :
          ∫⁻ w, ‖K z w * (u (pts k) * β k w)‖ₑ ∂measR n ≤
            Cu * ∫⁻ w, ‖K z w‖ₑ * ‖β k w‖ₑ ∂measR n := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun w ↦ ?_
        rw [eNorm_mul, eNorm_mul, mul_left_comm ‖K z w‖ₑ]; gcongr
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hpt_bd u hu (pts k))
      have hKa := aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg z
      refine ne_top_of_le_ne_top (b := Cu * ∫⁻ w, ‖K z w‖ₑ ∂measR n)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((lintegral_enorm_kernel_apply_le_eWnorm hreg z).trans_lt hK_lt).ne)
        ((tsum_le_tsum hterm).trans_eq ?_)
      rw [ENNReal.tsum_mul_left, ← lintegral_tsum (f := fun k w ↦ ‖K z w‖ₑ * ‖β k w‖ₑ)
        fun k ↦ (hKa.eNorm.mul (hβm k).eNorm)]
      congr 1; simp_rw [ENNReal.tsum_mul_left]
      exact lintegral_congr_ae (htsum_enorm_one.mono fun w hw ↦ by dsimp only; rw [hw, mul_one])
    have hsumm (z : Pt n) : Summable fun k : ι ↦ u (pts k) * integralOp n K (β k) z := by
      refine summable_of_tsum_enorm_ne_top'
        (ne_top_of_le_ne_top (htsum_bd z) (tsum_le_tsum fun k ↦ ?_))
      rw [integralOp_def, ← integral_const_mul]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
      rw [show u (pts k) * (K z w * β k w) = K z w * (u (pts k) * β k w) by ring]
    have hcomm (z : Pt n) : tsumReconOp n K pts β u z = integralOp n K Q z := by
      have hKa := aestronglyMeasurable_kernel_apply_of_isRegularKernel hreg z
      have hmul_sum (w : Pt n) : K z w * Q w = ∑' k : ι, K z w * (u (pts k) * β k w) := by
        have hS1 : Q w = ∑ k ∈ (hβfin w).toFinset, u (pts k) * β k w :=
          tsum_eq_fin_support (hβfin w) _ (fun k hk ↦ by simp [hk])
        have hS2 : ∑' k : ι, K z w * (u (pts k) * β k w) =
            ∑ k ∈ (hβfin w).toFinset, K z w * (u (pts k) * β k w) :=
          tsum_eq_fin_support (hβfin w) _ (fun k hk ↦ by simp [hk])
        rw [hS1, hS2, Finset.mul_sum]
      rw [integralOp_def, show (fun w ↦ K z w * Q w) =
          fun w ↦ ∑' k : ι, K z w * (u (pts k) * β k w) from funext hmul_sum,
        integral_tsum (f := fun k w ↦ K z w * (u (pts k) * β k w))
          (fun k ↦ hKa.mul (aestronglyMeasurable_const.mul (hβm k))) (htsum_bd z), tsumReconOp_def]
      refine tsum_congr fun k ↦ ?_; rw [integralOp_def, ← integral_const_mul]
      exact (integral_congr_ae (Eventually.of_forall fun w ↦ by ring)).symm
    exact ⟨hQmem, hdiff_le, hsumm, hcomm⟩
  have hmap : ∀ u ∈ reproducingSubspace n K p q,
      tsumReconOp n K pts β u ∈ reproducingSubspace n K p q := fun u hu ↦ by
    obtain ⟨hQmem, _, _, hcomm⟩ := htsum_comm hu
    rw [show tsumReconOp n K pts β u = integralOp n K (tsumQuasiInterpOp pts β u) from
      funext hcomm]
    exact (mem_reproducingSubspace_iff ..).2 ⟨(hIdem _ hQmem).1, (hIdem _ hQmem).2⟩
  have hsub : ∀ u ∈ reproducingSubspace n K p q, ∀ v ∈ reproducingSubspace n K p q,
      tsumReconOp n K pts β (u - v) = tsumReconOp n K pts β u - tsumReconOp n K pts β v :=
    fun u hu v hv ↦ by
      ext z; simp only [tsumReconOp_def, Pi.sub_apply, sub_mul]
      exact ((htsum_comm hu).2.2.1 z).tsum_sub ((htsum_comm hv).2.2.1 z)
  have hcontr_op : ∀ u ∈ reproducingSubspace n K p q,
      mixedFunNorm n (u - tsumReconOp n K pts β u) p q ≤
        (wNorm n K * wOscNorm n K θ) * mixedFunNorm n u p q := fun u hu ↦ by
    obtain ⟨hQmem, hdiff_le, _, hcomm⟩ := htsum_comm hu
    have hdiff_eq : u - tsumReconOp n K pts β u =
        integralOp n K (u - tsumQuasiInterpOp pts β u) := by
      rw [show tsumReconOp n K pts β u = integralOp n K (tsumQuasiInterpOp pts β u) from
        funext hcomm]
      exact integralOp_sub_eq hp hq hdec hreg hu hQmem
    have he_le : eMixedFunNorm n (u - tsumReconOp n K pts β u) p q ≤
        eWnorm n (fun z w ↦ ‖K z w‖ₑ) * eWnorm n (kernelOsc n K θ) * eMixedFunNorm n u p q := by
      rw [hdiff_eq, mul_assoc]
      have hQm := ((memMixedFun_iff ..).1 hu.1).1.sub ((memMixedFun_iff ..).1 hQmem).1
      exact (eMixedFunNorm_integralOp_le hreg.1 hQm hp hq).trans (by gcongr)
    have hfin_rhs : eWnorm n (fun z w ↦ ‖K z w‖ₑ) * eWnorm n (kernelOsc n K θ) *
        eMixedFunNorm n u p q ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK_lt.ne hosc_lt.ne)
        ((memMixedFun_iff ..).1 hu.1).eMixedLpNorm_ne_top
    rw [mixedFunNorm_def, mixedLpNorm_def, ← eMixedFunNorm_def]
    refine (ENNReal.toReal_mono hfin_rhs he_le).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, wNorm_def, wOscNorm_def, mixedFunNorm_def,
      mixedLpNorm_def, ← eMixedFunNorm_def]
  exact reconIter_exponential_convergence hp hq hdec hreg (tsumReconOp n K pts β) hmap hsub
    (mul_nonneg (wNorm_nonneg n K) (wOscNorm_nonneg n K θ)) hcontr hcontr_op hf

/-- Explicit grid witness instantiating full-space exponential convergence on the uniform box
partition `β idx z = 2 ^ (-(n + 1 : ℤ)) * (gridQ n η idx).indicator 1 z` whenever
`η / 2 < θ` and `wNorm n K * wOscNorm n K θ < 1`. -/
theorem thm4_6_exponential_convergence_grid {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ η θ : ℝ}
    (hdec : HasKernelDecay n K p q c α β₀) (hreg : IsRegularKernel n K)
    (hIdem : IsIdempotentKernel n K p q) (hη : 0 < η) (hηθ : η / 2 < θ)
    (hcontr : wNorm n K * wOscNorm n K θ < 1)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf : f ∈ reproducingSubspace n K p q) :
    let pts : (Fin n → ℤ) × ℤ → (Fin n → ℝ) × ℝ := fun idx ↦ (gridX n η idx.1, gridY η idx.2)
    let β : (Fin n → ℤ) × ℤ → (Fin n → ℝ) × ℝ → ℝ :=
      fun idx z ↦ (2 : ℝ) ^ (-(n + 1 : ℤ)) * (gridQ n η idx).indicator (fun _ ↦ 1) z
    IsRelSeparated n (gridX n η) (gridY η) η ∧ HasGap n (gridX n η) (gridY η) η ∧
      (∀ r : ℕ, reconIter (tsumReconOp n K pts β) f r ∈ reproducingSubspace n K p q) ∧
      (∀ r : ℕ, mixedFunNorm n (f - reconIter (tsumReconOp n K pts β) f r) p q ≤
        (wNorm n K * wOscNorm n K θ) ^ (r + 1) * mixedFunNorm n f p q) ∧
      Tendsto (fun r : ℕ ↦ mixedFunNorm n (f - reconIter (tsumReconOp n K pts β) f r) p q)
        atTop (𝓝 0) := by
  set pts : (Fin n → ℤ) × ℤ → Pt n := fun idx ↦ (gridX n η idx.1, gridY η idx.2)
  set β : (Fin n → ℤ) × ℤ → Pt n → ℝ :=
    fun idx z ↦ (2 : ℝ) ^ (-(n + 1 : ℤ)) * (gridQ n η idx).indicator (fun _ ↦ 1) z
  have hθ : 0 < θ := lt_trans (half_pos hη) hηθ
  have hconv := thm4_6_exponential_convergence hp hq hdec hreg hIdem hθ pts β
    (fun idx ↦ (measurable_const.mul (measurable_const.indicator
      (measurableSet_gridQ n η idx))).aestronglyMeasurable)
    (fun idx z ↦ mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z))
    (fun idx z hz ↦ by
      have hmem : z ∈ gridQ n η idx := by by_contra hnot; exact hz (by simp [β, hnot])
      rw [gridQ_def, Metric.mem_closedBall, dist_eq_norm] at hmem; exact hmem.trans_lt hηθ)
    (fun z ↦ let ⟨S, hS⟩ := gridQ_mem_finset hη z
      S.finite_toSet.subset fun idx hidx ↦ hS idx (by
        by_contra hnot; exact hidx (by simp [β, hnot])))
    (tsum_gridQ_ae hη) hcontr hf
  exact ⟨isRelSeparated_grid hη, hasGap_grid hn hη, hconv.1, hconv.2.1, hconv.2.2⟩

/-- For every `n > 0` and every decaying regular idempotent kernel `K` on `L^{p, q}`, there
exist scales `θ > 0` and `η ∈ (0, 2 / n)` with `η / 2 < θ` and `wNorm n K * wOscNorm n K θ < 1`
such that the uniform grid partition `gridQ n η` yields exponential reconstruction on all of
`reproducingSubspace n K p q`. -/
theorem exists_grid_exponential_convergence {n : ℕ} (hn : 0 < n)
    {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {c α β₀ : ℝ}
    (hdec : HasKernelDecay n K p q c α β₀) (hreg : IsRegularKernel n K)
    (hIdem : IsIdempotentKernel n K p q) :
    ∃ (η θ : ℝ), 0 < η ∧ η < 2 / (n : ℝ) ∧ η / 2 < θ ∧ wNorm n K * wOscNorm n K θ < 1 ∧
      IsRelSeparated n (gridX n η) (gridY η) η ∧ HasGap n (gridX n η) (gridY η) η ∧
      let pts : (Fin n → ℤ) × ℤ → (Fin n → ℝ) × ℝ := fun idx ↦ (gridX n η idx.1, gridY η idx.2)
      let β : (Fin n → ℤ) × ℤ → (Fin n → ℝ) × ℝ → ℝ :=
        fun idx z ↦ (2 : ℝ) ^ (-(n + 1 : ℤ)) * (gridQ n η idx).indicator (fun _ ↦ 1) z
      ∀ f ∈ reproducingSubspace n K p q,
        (∀ r : ℕ, reconIter (tsumReconOp n K pts β) f r ∈ reproducingSubspace n K p q) ∧
        (∀ r : ℕ, mixedFunNorm n (f - reconIter (tsumReconOp n K pts β) f r) p q ≤
          (wNorm n K * wOscNorm n K θ) ^ (r + 1) * mixedFunNorm n f p q) ∧
        Tendsto (fun r : ℕ ↦ mixedFunNorm n (f - reconIter (tsumReconOp n K pts β) f r) p q)
          atTop (𝓝 0) := by
  obtain ⟨θ', hθ', hosc⟩ := exists_theta_wNorm_mul_wOscNorm_lt hreg one_pos
  set θ : ℝ := θ' / 2; have hθ0 : 0 < θ := half_pos hθ'
  have hcontr : wNorm n K * wOscNorm n K θ < 1 := hosc θ ⟨hθ0, half_lt_self hθ'⟩
  set η : ℝ := min θ (1 / (n : ℝ)); have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη : 0 < η := lt_min hθ0 (div_pos one_pos hn0)
  have hηn : η < 2 / (n : ℝ) :=
    (min_le_right _ _).trans_lt (div_lt_div_of_pos_right one_lt_two hn0)
  have hηθ : η / 2 < θ := (half_lt_self hη).trans_le (min_le_left _ _)
  refine ⟨η, θ, hη, hηn, hηθ, hcontr, isRelSeparated_grid hη, hasGap_grid hn hη, fun f hf ↦ ?_⟩
  obtain ⟨_, _, h1, h2, h3⟩ := thm4_6_exponential_convergence_grid hn hp hq hdec hreg hIdem hη
    hηθ hcontr hf
  exact ⟨h1, h2, h3⟩

end ExponentialConvergence

end Papers.arxiv_2102_08632
