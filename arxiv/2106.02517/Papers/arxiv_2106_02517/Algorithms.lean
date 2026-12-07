module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Michael Perlmutter, Nada
   Sissouno, Aditya Viswanathan, "Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably
   Accurate and Noise Robust Numerical Inversion of Spectrogram Measurements", arXiv:2106.02517,
   https://arxiv.org/abs/2106.02517, DOI: https://doi.org/10.1007/s00041-022-09988-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_02517.AngularSynchronization
public import Papers.arxiv_2106_02517.WignerCompactMask
public import Papers.arxiv_2106_02517.WignerTrigPoly

/-!
# Recovery Algorithms and Main Convergence Guarantees

Full spectrogram phase retrieval pipelines for trigonometric polynomial masks (Algorithm 1) and
compactly supported masks (Algorithm 2), together with their end-to-end `L²([-π, π])`
reconstruction guarantees (Corollary 1, Corollary 2, Theorem 1, and Theorem 2) for *Phase
Retrieval for $L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical Inversion of
Spectrogram Measurements* (`arXiv:2106.02517`).

## Main declarations

* `Papers.arxiv_2106_02517.trigPolyPhaseRetrieval`: Algorithm 1 combining Wigner deconvolution for
  trigonometric polynomial masks with greedy angular synchronization and trigonometric polynomial
  synthesis.
* `Papers.arxiv_2106_02517.compactMaskPhaseRetrieval`: Algorithm 2 combining Wigner deconvolution,
  partial-Fourier pseudoinverse inversion, diagonal band lifting, and greedy angular
  synchronization.
* `Papers.arxiv_2106_02517.cor_trigpoly_part1`,
  `Papers.arxiv_2106_02517.cor_trigpoly_part2`: convergence guarantees for Algorithm 1
  (Corollary 1).
* `Papers.arxiv_2106_02517.thm_compact_informal`: specialized convergence guarantee for
  Algorithm 1 under `d ≥ 2ρ + 6` and `2 + ρ ≤ L ≤ 2ρ` (Theorem 1).
* `Papers.arxiv_2106_02517.cor_compact_part1`,
  `Papers.arxiv_2106_02517.cor_compact_part2`: convergence guarantees for Algorithm 2
  (Corollary 2).
* `Papers.arxiv_2106_02517.thm_ptycmainres`: specialized ptychographic convergence guarantee
  for Algorithm 2 with `b = 3/4` and `K = d/3` (Theorem 2).

## Source correspondence

* `arXiv_main.tex`:
  - Algorithm 1 -> `trigPolyPhaseRetrieval`
  - Algorithm 2 -> `compactMaskPhaseRetrieval`
  - Corollary 1 -> `cor_trigpoly_part1`, `cor_trigpoly_part2`
  - Theorem 1 -> `thm_compact_informal` (incorporating the Corollary 1 condition `2 * β ≤ L - ρ`,
    repaired from the literal Introduction statement; see `CompactInformalCounterexample.lean` for
    disproofs of the unguarded statement)
  - Corollary 2 -> `cor_compact_part1`, `cor_compact_part2` (proving the literal
    `(μ₂ σ_min(W) b^{k - 1} d^k)⁻¹` denominator via `frobNorm_compactNoiseMatrix_le_sharp`)
  - Theorem 2 -> `thm_ptycmainres` (proving the literal `(μ₂ σ_min(W) d^k)⁻¹` denominator from
    `cor_compact_part2`).

## Formalization notes

* `arXiv_main.tex:224-234` (Theorem 1):
  omits the condition `2 * β ≤ L - ρ` needed by Corollary 1 when `L ≤ 2ρ` and `Odd d` (`L ∣ d`);
  see `## Formalization Notes` in `README.md` and `CompactInformalCounterexample.lean`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2106_02517

/-! ### 1. End-to-End Algorithms (Algorithm 1, Algorithm 2) -/

section Algorithms

/-- Algorithm 1: signal recovery with trigonometric polynomial masks.
Given trigonometric polynomial mask coefficients `c` of even degree parameter `ρ`, bandwidth
`κ = L - ρ`, target truncation order `s`, Fourier decay parameter `β`, grid size `d`, shift
count `L ∣ d`, and `d × d` spectrogram measurements `Y`, computes the Wigner-deconvolved
Hermitianized band matrix `A = trigPolyApproxMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y)`
and synthesizes `f_e` via greedy angular synchronization on `[s]_c`. -/
@[expose] noncomputable def trigPolyPhaseRetrieval (c : ℤ → ℂ) (ρ κ s β d L : ℕ)
    (hL : L ∣ d) (Y : Matrix (centeredRange d) (centeredRange d) ℂ) : ℝ → ℂ :=
  trigPolyEstimate (trigPolyApproxMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y)) s κ β

/-- Definitional formula for `trigPolyPhaseRetrieval`. -/
theorem trigPolyPhaseRetrieval_def (c : ℤ → ℂ) (ρ κ s β d L : ℕ)
    (hL : L ∣ d) (Y : Matrix (centeredRange d) (centeredRange d) ℂ) :
    trigPolyPhaseRetrieval c ρ κ s β d L hL Y =
      trigPolyEstimate (trigPolyApproxMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y)) s κ β := rfl

/-- Pointwise evaluation formula for `trigPolyPhaseRetrieval`. -/
@[simp, grind =]
theorem trigPolyPhaseRetrieval_apply (c : ℤ → ℂ) (ρ κ s β d L : ℕ)
    (hL : L ∣ d) (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (x : ℝ) :
    trigPolyPhaseRetrieval c ρ κ s β d L hL Y x =
      trigPolyEstimate
        (trigPolyApproxMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y)) s κ β x := rfl

/-- Algorithm 2: signal recovery with compactly supported masks.
Given a compactly supported mask `m_tilde`, Fourier decay parameter `β`, `d × d` spectrogram
measurements `Y`, and grid parameters `K ∣ d`, `κ`, `s`, forms the Hermitianized lifted band
matrix `A = compactApproxMatrix m_tilde Y hd hK hs h2s h2κ h2κK` and synthesizes the
trigonometric polynomial estimate `f_e` via greedy angular synchronization with bandwidth
`γ = 2 * s - 1`. -/
@[expose] noncomputable def compactMaskPhaseRetrieval (m_tilde : ℝ → ℂ) {d K κ s : ℕ}
    (β : ℕ) (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d)
    (hK : K ∣ d) (hs : s ≤ d) (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ d)
    (h2κK : 2 * κ - 1 ≤ K) : ℝ → ℂ :=
  trigPolyEstimate
    (compactApproxMatrix m_tilde Y hd hK hs h2s h2κ h2κK) s (2 * s - 1) β

/-- Definitional formula for `compactMaskPhaseRetrieval`. -/
theorem compactMaskPhaseRetrieval_def (m_tilde : ℝ → ℂ) {d K κ s : ℕ}
    (β : ℕ) (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d)
    (hK : K ∣ d) (hs : s ≤ d) (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ d)
    (h2κK : 2 * κ - 1 ≤ K) :
    compactMaskPhaseRetrieval m_tilde β Y hd hK hs h2s h2κ h2κK =
      trigPolyEstimate
        (compactApproxMatrix m_tilde Y hd hK hs h2s h2κ h2κK) s (2 * s - 1) β := by
  ext x; rfl

/-- Pointwise evaluation formula for `compactMaskPhaseRetrieval`. -/
@[simp, grind =]
theorem compactMaskPhaseRetrieval_apply (m_tilde : ℝ → ℂ) {d K κ s : ℕ}
    (β : ℕ) (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d)
    (hK : K ∣ d) (hs : s ≤ d) (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ d)
    (h2κK : 2 * κ - 1 ≤ K) (x : ℝ) :
    compactMaskPhaseRetrieval m_tilde β Y hd hK hs h2s h2κ h2κK x =
      trigPolyEstimate
        (compactApproxMatrix m_tilde Y hd hK hs h2s h2κ h2κK) s (2 * s - 1) β x := by
  rfl

end Algorithms

/-! ### 2. Convergence for Algorithm 1 (Corollary 1, Theorem 1) -/

section TrigPolyConvergence

private lemma rpow_three_halves_eq {d : ℝ} (hd : 0 ≤ d) :
    d ^ ((3 : ℝ) / 2) = d * Real.sqrt d := by
  have hsplit : (3 : ℝ) / 2 = (1 : ℝ) + (1 : ℝ) / 2 := by norm_num
  rw [hsplit, Real.rpow_add_of_nonneg hd zero_le_one (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma rpow_five_halves_eq {d : ℝ} (hd : 0 ≤ d) :
    d ^ ((5 : ℝ) / 2) = d * d ^ ((3 : ℝ) / 2) := by
  have hsplit : (5 : ℝ) / 2 = (1 : ℝ) + (3 : ℝ) / 2 := by norm_num
  rw [hsplit, Real.rpow_add_of_nonneg hd zero_le_one (by norm_num), Real.rpow_one]

/-- First error bound of Corollary 1: under Assumption 1 with
`s + r < d`, `K = d`, `L = ρ + κ` dividing `d` (`2 ≤ κ ≤ ρ`), `ρ ≤ r - 1`, `2 * β ≤ κ`,
`hasFourierDecay β f`, and `μ₁ > 0`, the output `f_e` of Algorithm 1 satisfies
`min_{θ ∈ [0, 2π]} ‖e^{iθ} f - f_e‖_{L²([-π, π])}² ≤`
`C_{f,m} ((s d^{3/2} / (κ² μ₁)) ((1 / s)^{k - 1} + ‖η_{d,L}‖_F / √(dL)) + (1 / s)^{2k - 2})`. -/
theorem cor_trigpoly_part1 {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℂ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) (c : ℤ → ℂ) {ρ : ℕ}
    (hρ : Even ρ) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s κ β L : ℕ},
      Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → ρ ≤ r - 1 →
      2 ≤ κ → κ ≤ ρ → L = ρ + κ → ∀ (hL : L ∣ d),
      1 ≤ β → 2 * β ≤ κ → hasFourierDecay β f → 0 < mu1 c ρ κ d →
      ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f (trigPolyMask c ρ) d + η →
      ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
        intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
            trigPolyPhaseRetrieval c ρ κ s β d L hL Y x) ≤
          C_fm * (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
            (((s : ℝ)⁻¹) ^ (k - 1) +
              (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)) +
            ((s : ℝ)⁻¹) ^ (2 * k - 2)) := by
  obtain ⟨C₁, hC₁_pos, hsync_all⟩ := intervalL2Sq_sub_trigPolyEstimate_le
  obtain ⟨C_f, hCf_pos, hsync⟩ := hsync_all hk hf (Or.inr hf_supp)
  obtain ⟨C₂, hC₂_pos, hnoise⟩ := frobNorm_trigPolyNoiseMatrix_le hk hf hf_supp c hρ
  let C_fm : ℝ := max (C₁ * C₂) C_f
  refine ⟨C_fm, by positivity, ?_⟩
  intro d r s κ β L hd hr hs hrs hs2 hρr hκ2 hκρ hL_eq hL hβ hβκ hf_decay hmu Y η hY
  have hsd : s ≤ d := by omega
  have hL_le : L ≤ d := Nat.le_of_dvd hd.pos hL
  have hκd : κ ≤ d := by omega
  have hκ1 : 1 ≤ κ := by omega
  have hρr' : ρ ≤ r := by omega
  have hsetup := bandRestrict_dftAutocorr_eq_trigPolyApprox_add_noise hρ hκ2 hκρ hd hL_eq hL c hmu
    (vecX f d s) Y
  obtain ⟨θ, hθ, hbound⟩ := hsync hd hs hs2 hsd hκ1 hκd hβ hβκ hf_decay hsetup
  refine ⟨θ, hθ, ?_⟩
  have hN_frob := hnoise hd hr hs hrs hs2 hρr' hκ2 hκρ hL_eq hL hmu hY
  have hN_sup : entrySupNorm (trigPolyNoiseMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL
      (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))) ≤
    frobNorm (trigPolyNoiseMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL
      (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))) := entrySupNorm_le_frobNorm _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ1
  have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  set E : ℝ := ((s : ℝ)⁻¹) ^ (k - 1) +
    (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)
  have hE_nonneg : 0 ≤ E := add_nonneg (pow_nonneg (inv_nonneg.mpr hs_nonneg) _)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobNorm_nonneg _))
  have hcoeff_eq : (s : ℝ) * ((d : ℝ) / (κ : ℝ)) ^ 2 * ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d) =
      (s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d) := by
    rw [rpow_three_halves_eq hd_pos.le]
    have hsq_mul : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    calc (s : ℝ) * ((d : ℝ) / (κ : ℝ)) ^ 2 * ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d)
        = (s : ℝ) * ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (d : ℝ)) *
            (Real.sqrt (d : ℝ))⁻¹ / ((κ : ℝ) ^ 2 * mu1 c ρ κ d) := by
          rw [hsq_mul]; ring
      _ = (s : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) *
            (Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ))⁻¹) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d) := by ring
      _ = (s : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d) := by
          rw [mul_inv_cancel₀ hsq_pos.ne', mul_one]
  have hC12_le : C₁ * C₂ ≤ C_fm := le_max_left _ _
  have hCf_le : C_f ≤ C_fm := le_max_right _ _
  have hterm1 : C₁ * (s : ℝ) * ((d : ℝ) / (κ : ℝ)) ^ 2 *
      entrySupNorm (trigPolyNoiseMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL
        (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))) ≤
      C_fm * (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) * E) := by
    calc C₁ * (s : ℝ) * ((d : ℝ) / (κ : ℝ)) ^ 2 *
          entrySupNorm (trigPolyNoiseMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL
            (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d)))
        ≤ C₁ * (s : ℝ) * ((d : ℝ) / (κ : ℝ)) ^ 2 *
            (C₂ * ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d) * E) := by
          gcongr; exact hN_sup.trans hN_frob
      _ = (C₁ * C₂) *
            (((s : ℝ) * ((d : ℝ) / (κ : ℝ)) ^ 2 * ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d)) * E) := by
          ring
      _ = (C₁ * C₂) *
            (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) * E) := by
          rw [hcoeff_eq]
      _ ≤ C_fm * (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) * E) := by
          gcongr
  have hterm2 : C_f * ((s : ℝ)⁻¹) ^ (2 * k - 2) ≤ C_fm * ((s : ℝ)⁻¹) ^ (2 * k - 2) := by
    gcongr
  simp only [trigPolyPhaseRetrieval_apply]
  calc intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
          trigPolyEstimate
            (trigPolyApproxMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y)) s κ β x)
      ≤ C₁ * (s : ℝ) * ((d : ℝ) / (κ : ℝ)) ^ 2 *
          entrySupNorm (trigPolyNoiseMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL
            (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))) +
          C_f * ((s : ℝ)⁻¹) ^ (2 * k - 2) := hbound
    _ ≤ C_fm * (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) * E) +
          C_fm * ((s : ℝ)⁻¹) ^ (2 * k - 2) := add_le_add hterm1 hterm2
    _ = C_fm * (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) * E +
          ((s : ℝ)⁻¹) ^ (2 * k - 2)) := by ring

/-- Second error bound of Corollary 1: when additionally `s > d / 2`,
the output `f_e` of Algorithm 1 satisfies
`min_{θ ∈ [0, 2π]} ‖e^{iθ} f - f_e‖_{L²([-π, π])}² ≤`
`C_{f,m} ((1 / (κ² μ₁)) (1 / d)^{k - 7/2} +`
`(d² / (κ² L^{1/2} μ₁)) ‖η_{d,L}‖_F + (1 / d)^{2k - 2})`. -/
theorem cor_trigpoly_part2 {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℂ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) (c : ℤ → ℂ) {ρ : ℕ}
    (hρ : Even ρ) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s κ β L : ℕ},
      Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → (d : ℝ) / 2 < (s : ℝ) → ρ ≤ r - 1 →
      2 ≤ κ → κ ≤ ρ → L = ρ + κ → ∀ (hL : L ∣ d),
      1 ≤ β → 2 * β ≤ κ → hasFourierDecay β f → 0 < mu1 c ρ κ d →
      ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f (trigPolyMask c ρ) d + η →
      ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
        intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
            trigPolyPhaseRetrieval c ρ κ s β d L hL Y x) ≤
          C_fm * (((κ : ℝ) ^ 2 * mu1 c ρ κ d)⁻¹ * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) +
            ((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
              frobNorm (subsampleMatrix dvd_rfl hL η) +
            ((d : ℝ)⁻¹) ^ (2 * k - 2)) := by
  obtain ⟨C₀, hC₀_pos, hpart1⟩ := cor_trigpoly_part1 hk hf hf_supp c hρ
  let C_fm : ℝ := C₀ * (2 : ℝ) ^ (2 * k - 2)
  refine ⟨C_fm, by positivity, ?_⟩
  intro d r s κ β L hd hr hs hrs hs2 hs_half hρr hκ2 hκρ hL_eq hL hβ hβκ hf_decay hmu Y η hY
  obtain ⟨θ, hθ, hbound⟩ := hpart1 hd hr hs hrs hs2 hρr hκ2 hκρ hL_eq hL hβ hβκ hf_decay hmu hY
  refine ⟨θ, hθ, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hsd_real : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : s ≤ d)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 2 ≤ L := by omega
    positivity
  have hsinv_le : (s : ℝ)⁻¹ ≤ 2 * (d : ℝ)⁻¹ := by
    rw [inv_le_comm₀ hs_pos (by positivity)]
    have hinv_inv : (2 * (d : ℝ)⁻¹)⁻¹ = (d : ℝ) / 2 := by field_simp
    rw [hinv_inv]; exact hs_half.le
  have hpow1 : ((s : ℝ)⁻¹) ^ (k - 1) ≤ (2 : ℝ) ^ (2 * k - 2) * ((d : ℝ)⁻¹) ^ (k - 1) := by
    calc ((s : ℝ)⁻¹) ^ (k - 1)
        ≤ (2 * (d : ℝ)⁻¹) ^ (k - 1) := pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hsinv_le _
      _ = (2 : ℝ) ^ (k - 1) * ((d : ℝ)⁻¹) ^ (k - 1) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (2 * k - 2) * ((d : ℝ)⁻¹) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hpow2 : ((s : ℝ)⁻¹) ^ (2 * k - 2) ≤ (2 : ℝ) ^ (2 * k - 2) * ((d : ℝ)⁻¹) ^ (2 * k - 2) := by
    calc ((s : ℝ)⁻¹) ^ (2 * k - 2)
        ≤ (2 * (d : ℝ)⁻¹) ^ (2 * k - 2) := pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hsinv_le _
      _ = (2 : ℝ) ^ (2 * k - 2) * ((d : ℝ)⁻¹) ^ (2 * k - 2) := mul_pow _ _ _
  have hrpow_id : (d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ)⁻¹) ^ (k - 1) =
      ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) := by
    rw [← rpow_five_halves_eq hd_pos.le, ← Real.rpow_natCast ((d : ℝ)⁻¹) (k - 1),
      Real.inv_rpow hd_pos.le, Real.inv_rpow hd_pos.le,
      ← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hd_pos.le, ← Real.rpow_add hd_pos]
    congr 1
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have h := (Nat.cast_sub (show 1 ≤ k by omega) : ((k - 1 : ℕ) : ℝ) = _)
      push_cast at h; exact h
    rw [hk_cast]; ring
  have hmain_term : ((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
      ((s : ℝ)⁻¹) ^ (k - 1) ≤
      (2 : ℝ) ^ (2 * k - 2) *
        (((κ : ℝ) ^ 2 * mu1 c ρ κ d)⁻¹ * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2)) := by
    calc ((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
          ((s : ℝ)⁻¹) ^ (k - 1)
        ≤ ((d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
            ((2 : ℝ) ^ (2 * k - 2) * ((d : ℝ)⁻¹) ^ (k - 1)) := by gcongr
      _ = (2 : ℝ) ^ (2 * k - 2) * (((κ : ℝ) ^ 2 * mu1 c ρ κ d)⁻¹ *
            ((d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) * ((d : ℝ)⁻¹) ^ (k - 1))) := by ring
      _ = (2 : ℝ) ^ (2 * k - 2) *
            (((κ : ℝ) ^ 2 * mu1 c ρ κ d)⁻¹ * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2)) := by rw [hrpow_id]
  have hnoise_term : ((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
      ((Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)) ≤
      (2 : ℝ) ^ (2 * k - 2) *
        (((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
          frobNorm (subsampleMatrix dvd_rfl hL η)) := by
    have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k - 2) := one_le_pow₀ (by norm_num)
    have hsqrt_dL : Real.sqrt ((d * L : ℕ) : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (L : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul hd_pos.le]
    have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hLsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
    have hsd_term : ((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
        (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ ≤
        (d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d) := by
      calc ((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
            (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹
          ≤ ((d : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
              (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ := by gcongr
        _ = (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d) *
              (Real.sqrt (d : ℝ) * Real.sqrt (L : ℝ))⁻¹ := by
            rw [rpow_three_halves_eq hd_pos.le, hsqrt_dL]
        _ = ((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
              (Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ))⁻¹) := by
            rw [mul_inv]; ring
        _ = (d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d) := by
            rw [mul_inv_cancel₀ hsq_pos.ne', mul_one]
    have hη_nonneg : 0 ≤ frobNorm (subsampleMatrix dvd_rfl hL η) := frobNorm_nonneg _
    calc ((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
          ((Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η))
        = (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
            (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹) * frobNorm (subsampleMatrix dvd_rfl hL η) := by ring
      _ ≤ ((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
            frobNorm (subsampleMatrix dvd_rfl hL η) := by
          gcongr
      _ = 1 * (((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
            frobNorm (subsampleMatrix dvd_rfl hL η)) := by ring
      _ ≤ (2 : ℝ) ^ (2 * k - 2) *
            (((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
              frobNorm (subsampleMatrix dvd_rfl hL η)) := by gcongr
  calc intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
          trigPolyPhaseRetrieval c ρ κ s β d L hL Y x)
      ≤ C₀ * (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
          (((s : ℝ)⁻¹) ^ (k - 1) +
            (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)) +
          ((s : ℝ)⁻¹) ^ (2 * k - 2)) := hbound
    _ = C₀ * ((((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
            ((s : ℝ)⁻¹) ^ (k - 1)) +
          (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
            ((Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η))) +
          ((s : ℝ)⁻¹) ^ (2 * k - 2)) := by ring
    _ ≤ C₀ * ((2 : ℝ) ^ (2 * k - 2) *
          (((κ : ℝ) ^ 2 * mu1 c ρ κ d)⁻¹ * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) +
            ((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
              frobNorm (subsampleMatrix dvd_rfl hL η) +
            ((d : ℝ)⁻¹) ^ (2 * k - 2))) := by
        have hsum : (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
              ((s : ℝ)⁻¹) ^ (k - 1)) +
            (((s : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) / ((κ : ℝ) ^ 2 * mu1 c ρ κ d)) *
              ((Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η))) +
            ((s : ℝ)⁻¹) ^ (2 * k - 2) ≤
            (2 : ℝ) ^ (2 * k - 2) *
              (((κ : ℝ) ^ 2 * mu1 c ρ κ d)⁻¹ * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) +
                ((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
                  frobNorm (subsampleMatrix dvd_rfl hL η) +
                ((d : ℝ)⁻¹) ^ (2 * k - 2)) := by
          linarith [hmain_term, hnoise_term, hpow2]
        exact mul_le_mul_of_nonneg_left hsum hC₀_pos.le
    _ = C_fm * (((κ : ℝ) ^ 2 * mu1 c ρ κ d)⁻¹ * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) +
          ((d : ℝ) ^ 2 / ((κ : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ κ d)) *
            frobNorm (subsampleMatrix dvd_rfl hL η) +
          ((d : ℝ)⁻¹) ^ (2 * k - 2)) := by dsimp [C_fm]; ring

/-- Theorem 1: there exists a trigonometric polynomial mask
`trigPolyMask c ρ` such that for all `C^k`-smooth (`k ≥ 5`) signals `f` supported in `[-π, π]`,
there is a constant `C_{f,m} > 0` (independent of `β`, `d`, `L`, `Y`, `η`) such that for all `β ≥ 1`
with `β`-Fourier decay, every odd `d ≥ 2ρ + 6`, and every divisor `L ∣ d` with
`2 + ρ ≤ L ≤ 2ρ` and `2 * β ≤ L - ρ`, Algorithm 1 with deterministic odd truncation order
`s = if Odd ((d + 1) / 2) then (d + 1) / 2 else (d + 3) / 2 > d / 2` satisfies
`min_{θ ∈ [0, 2π]} ‖e^{iθ} f - f_e‖_{L²([-π, π])}² ≤`
`C_{f,m} ((1 / d)^{k - 9/2} + (d³ / L^{1/2}) ‖η_{d,L}‖_F)`. -/
theorem thm_compact_informal {k : ℕ} (hk : 5 ≤ k) {ρ : ℕ} (hρ : Even ρ) (hρ2 : 2 ≤ ρ) :
    ∃ c : ℤ → ℂ, ∀ {f : ℝ → ℂ}, ContDiff ℝ k f →
      Function.support f ⊆ Set.Icc (-Real.pi) Real.pi →
      ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {β : ℕ}, 1 ≤ β → hasFourierDecay β f →
      ∀ {d L : ℕ},
        Odd d → 2 * ρ + 6 ≤ d → ∀ (hL : L ∣ d),
        2 + ρ ≤ L → L ≤ 2 * ρ → 2 * β ≤ L - ρ →
        ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
        Y = measZ f (trigPolyMask c ρ) d + η →
        let s : ℕ := if Odd ((d + 1) / 2) then (d + 1) / 2 else (d + 3) / 2
        ∃ θ : ℝ, θ ∈ Set.Icc 0 (2 * Real.pi) ∧
          intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
              trigPolyPhaseRetrieval c ρ (L - ρ) s β d L hL Y x) ≤
            C_fm * (((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) +
              ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) *
                frobNorm (subsampleMatrix dvd_rfl hL η)) := by
  obtain ⟨c, C_m, hCm_pos, hmu_bound⟩ := exists_trigPolyMask_coeffs_lower_bound hρ hρ2
  refine ⟨c, fun {f} hf hf_supp ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hcor1⟩ := cor_trigpoly_part2 (by omega : 2 ≤ k) hf hf_supp c hρ
  let C_fm : ℝ := 2 * C₁ * max C_m 1
  refine ⟨C_fm, by positivity, fun {β} hβ hf_decay {d L} hd hd_ge hL hL_lo hL_hi hβL {Y η} hY ↦ ?_⟩
  intro s
  obtain ⟨m, hm_eq⟩ := hd
  have hd_odd : Odd d := ⟨m, hm_eq⟩
  have hm_ge : ρ + 3 ≤ m := by omega
  have hs_eq : s = if Odd m then m + 2 else m + 1 := by
    have hdiv1 : (d + 1) / 2 = m + 1 := by omega
    have hdiv3 : (d + 3) / 2 = m + 2 := by omega
    dsimp only [s]; rw [hdiv1, hdiv3]
    by_cases hm_odd : Odd m
    · have hnot : ¬ Odd (m + 1) := by
        obtain ⟨t, ht⟩ := hm_odd; exact Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩
      simp [hm_odd, hnot]
    · have hodd1 : Odd (m + 1) := (Nat.not_odd_iff_even.mp hm_odd).add_odd (by decide)
      simp [hm_odd, hodd1]
  let r : ℕ := if Odd m then m - 2 else m - 1
  have hs_odd : Odd s := by
    rw [hs_eq]; split_ifs with hm_odd
    · exact hm_odd.add_even (by decide)
    · exact (Nat.not_odd_iff_even.mp hm_odd).add_odd (by decide)
  have hr_odd : Odd r := by
    dsimp only [r]; split_ifs with hm_odd
    · obtain ⟨t, ht⟩ := hm_odd; exact ⟨t - 1, by omega⟩
    · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hm_odd; exact ⟨t - 1, by omega⟩
  have hrs : r + s < d := by rw [hs_eq]; dsimp only [r]; split_ifs <;> omega
  have hs2 : 2 ≤ s := by rw [hs_eq]; split_ifs <;> omega
  have hρr : ρ ≤ r - 1 := by dsimp only [r]; split_ifs <;> omega
  have hs_half : (d : ℝ) / 2 < (s : ℝ) := by
    have h2s : d < 2 * s := by rw [hs_eq]; split_ifs <;> omega
    have h2s_real : (d : ℝ) < 2 * (s : ℝ) := by exact_mod_cast h2s
    linarith
  have hκ2 : 2 ≤ L - ρ := by omega
  have hκρ : L - ρ ≤ ρ := by omega
  have hL_eq : L = ρ + (L - ρ) := by omega
  have hρκd : ρ + (L - ρ) ≤ d := by omega
  obtain ⟨hmu_pos, hmu_inv⟩ := hmu_bound hd_odd hκ2 hκρ hρκd
  obtain ⟨θ, hθ, hbound⟩ :=
    hcor1 hd_odd hr_odd hs_odd hrs hs2 hs_half hρr hκ2 hκρ hL_eq hL hβ hβL hf_decay
      hmu_pos hY
  refine ⟨θ, hθ, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_odd.pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hκ_real : (2 : ℝ) ≤ ((L - ρ : ℕ) : ℝ) := by exact_mod_cast hκ2
  have hκsq_ge1 : (1 : ℝ) ≤ ((L - ρ : ℕ) : ℝ) ^ 2 := by nlinarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 2 ≤ L := by omega
    positivity
  have hmu_inv_le : (mu1 c ρ (L - ρ) d)⁻¹ ≤ max C_m 1 * (d : ℝ) :=
    hmu_inv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_pos.le)
  have h1_le_max : (1 : ℝ) ≤ max C_m 1 := le_max_right _ _
  have hterm1 : (((L - ρ : ℕ) : ℝ) ^ 2 * mu1 c ρ (L - ρ) d)⁻¹ *
      ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) ≤
      max C_m 1 * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := by
    have hrpow_step : (d : ℝ) * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) =
        ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := by
      rw [Real.inv_rpow hd_pos.le, Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le,
        ← Real.rpow_neg hd_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos]
      congr 1; ring
    calc (((L - ρ : ℕ) : ℝ) ^ 2 * mu1 c ρ (L - ρ) d)⁻¹ * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2)
        = (((L - ρ : ℕ) : ℝ) ^ 2)⁻¹ * (mu1 c ρ (L - ρ) d)⁻¹ *
            ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) := by rw [mul_inv]
      _ ≤ 1 * (max C_m 1 * (d : ℝ)) * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) := by
          have hκinv : (((L - ρ : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκsq_ge1
          gcongr
      _ = max C_m 1 * ((d : ℝ) * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2)) := by ring
      _ = max C_m 1 * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := by rw [hrpow_step]
  have hterm2 : ((d : ℝ) ^ 2 / (((L - ρ : ℕ) : ℝ) ^ 2 * Real.sqrt (L : ℝ) *
      mu1 c ρ (L - ρ) d)) * frobNorm (subsampleMatrix dvd_rfl hL η) ≤
      max C_m 1 * (((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) *
        frobNorm (subsampleMatrix dvd_rfl hL η)) := by
    have hcoeff : (d : ℝ) ^ 2 / (((L - ρ : ℕ) : ℝ) ^ 2 * Real.sqrt (L : ℝ) *
        mu1 c ρ (L - ρ) d) ≤ max C_m 1 * ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) := by
      calc (d : ℝ) ^ 2 / (((L - ρ : ℕ) : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ (L - ρ) d)
          = (((L - ρ : ℕ) : ℝ) ^ 2)⁻¹ * (mu1 c ρ (L - ρ) d)⁻¹ *
              ((d : ℝ) ^ 2 / Real.sqrt (L : ℝ)) := by field_simp
        _ ≤ 1 * (max C_m 1 * (d : ℝ)) * ((d : ℝ) ^ 2 / Real.sqrt (L : ℝ)) := by
            have hκinv : (((L - ρ : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκsq_ge1
            gcongr
        _ = max C_m 1 * ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) := by ring
    have hη_nonneg : 0 ≤ frobNorm (subsampleMatrix dvd_rfl hL η) := frobNorm_nonneg _
    calc ((d : ℝ) ^ 2 / (((L - ρ : ℕ) : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ (L - ρ) d)) *
          frobNorm (subsampleMatrix dvd_rfl hL η)
        ≤ (max C_m 1 * ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ))) *
            frobNorm (subsampleMatrix dvd_rfl hL η) := by gcongr
      _ = max C_m 1 * (((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) *
            frobNorm (subsampleMatrix dvd_rfl hL η)) := by ring
  have hterm3 : ((d : ℝ)⁻¹) ^ (2 * k - 2) ≤ max C_m 1 * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := by
    have hrpow_le : ((d : ℝ)⁻¹) ^ (2 * k - 2) ≤ ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hd_pos)
        (inv_le_one_of_one_le₀ hd_ge1) ?_
      have hk_cast : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
        have h := (Nat.cast_sub (show 2 ≤ 2 * k by omega) : ((2 * k - 2 : ℕ) : ℝ) = _)
        push_cast at h; exact h
      have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc ((d : ℝ)⁻¹) ^ (2 * k - 2)
        ≤ ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := hrpow_le
      _ = 1 * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := by ring
      _ ≤ max C_m 1 * ((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) := by gcongr
  calc intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
          trigPolyPhaseRetrieval c ρ (L - ρ) s β d L hL Y x)
      ≤ C₁ * ((((L - ρ : ℕ) : ℝ) ^ 2 * mu1 c ρ (L - ρ) d)⁻¹ *
            ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) +
          ((d : ℝ) ^ 2 / (((L - ρ : ℕ) : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ (L - ρ) d)) *
            frobNorm (subsampleMatrix dvd_rfl hL η) +
          ((d : ℝ)⁻¹) ^ (2 * k - 2)) := hbound
    _ ≤ C₁ * (2 * max C_m 1 * (((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) +
          ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) *
            frobNorm (subsampleMatrix dvd_rfl hL η))) := by
        have hterm2_nn : 0 ≤ max C_m 1 * (((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) *
            frobNorm (subsampleMatrix dvd_rfl hL η)) :=
          mul_nonneg (le_trans zero_le_one h1_le_max)
            (mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) (frobNorm_nonneg _))
        have hsum : (((L - ρ : ℕ) : ℝ) ^ 2 * mu1 c ρ (L - ρ) d)⁻¹ *
              ((d : ℝ)⁻¹) ^ ((k : ℝ) - 7 / 2) +
            ((d : ℝ) ^ 2 / (((L - ρ : ℕ) : ℝ) ^ 2 * Real.sqrt (L : ℝ) * mu1 c ρ (L - ρ) d)) *
              frobNorm (subsampleMatrix dvd_rfl hL η) +
            ((d : ℝ)⁻¹) ^ (2 * k - 2) ≤
            2 * max C_m 1 * (((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) +
              ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) *
                frobNorm (subsampleMatrix dvd_rfl hL η)) := by
          linarith [hterm1, hterm2, hterm3, hterm2_nn]
        exact mul_le_mul_of_nonneg_left hsum hC₁_pos.le
    _ = C_fm * (((d : ℝ)⁻¹) ^ ((k : ℝ) - 9 / 2) +
          ((d : ℝ) ^ 3 / Real.sqrt (L : ℝ)) *
            frobNorm (subsampleMatrix dvd_rfl hL η)) := by dsimp [C_fm]; ring

end TrigPolyConvergence

/-! ### 3. Convergence for Algorithm 2 (Corollary 2, Theorem 2) -/

section CompactMaskConvergence

/-- First error bound of Corollary 2: under Assumption 2 with
`s + r < d`, `L = d`, `K = δ + κ` dividing `d` (`δ = ⌊b d / π⌋`, `2 ≤ κ ≤ δ`), `s < 2κ - 1`,
`2 * β ≤ 2 * s - 1`, `hasFourierDecay β f`, and `μ₂ > 0`, the output `f_e` of Algorithm 2
satisfies
`min_{θ ∈ [0, 2π]} ‖e^{iθ} f - f_e‖_{L²([-π, π])}² ≤`
`C_{f,m} ((d / (s μ₂ σ_min(W))) ((1 / s)^{k - 1} + (1 / r)^{k - 1} +`
`‖η_{K,d}‖_F / √(Kd)) + (1 / s)^{2k - 2})`. -/
theorem cor_compact_part1 {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {a b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hb : b ≤ Real.pi)
    (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K κ β : ℕ} (hd : Odd d),
      Odd r → Odd s → r + s < d → 2 ≤ s → 2 ≤ r →
      ∀ (hK : K ∣ d), K = Nat.floor (b * (d : ℝ) / Real.pi) + κ →
      2 ≤ κ → κ ≤ Nat.floor (b * (d : ℝ) / Real.pi) →
      ∀ (hsκ : s < 2 * κ - 1) (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K),
      1 ≤ β → 2 * β ≤ 2 * s - 1 → hasFourierDecay β f → 0 < mu2 m_tilde κ s d →
      ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f m_tilde d + η →
      ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
        intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
            compactMaskPhaseRetrieval m_tilde β Y hd hK (hsκ.le.trans h2κ) h2s h2κ h2κK x) ≤
          C_fm * (((d : ℝ) / ((s : ℝ) * mu2 m_tilde κ s d *
              sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ))) *
            (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1) +
              (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)) +
            ((s : ℝ)⁻¹) ^ (2 * k - 2)) := by
  obtain ⟨C₁, hC₁_pos, hsync_all⟩ := intervalL2Sq_sub_trigPolyEstimate_le
  obtain ⟨C_f, hCf_pos, hsync⟩ := hsync_all hk hf (Or.inr hf_supp)
  obtain ⟨C₂, hC₂_pos, hnoise⟩ :=
    frobNorm_compactNoiseMatrix_le hk hf hf_supp hf_a hm hm_supp hb hab
  let C_fm : ℝ := max (C₁ * C₂) C_f
  refine ⟨C_fm, by positivity, ?_⟩
  intro d r s K κ β hd hr hs hrs hs2 hr2 hK hK_eq hκ2 hκδ hsκ h2s h2κ h2κK hβ hβs
    hf_decay hmu2 Y η hY
  have hs1 : 1 ≤ s := by omega
  have hsd : s ≤ d := hsκ.le.trans h2κ
  have hγ1 : 1 ≤ 2 * s - 1 := by omega
  set μσ : ℝ := mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ hsd
  have hsetup := bandRestrict_dftAutocorr_eq_compactApprox_add_compactNoise hm_supp f Y
    hd hs hs1 hK hK_eq hκ2 h2s hsκ.le h2κ h2κK hmu2
  obtain ⟨θ, hθ, hbound⟩ := hsync hd hs hs2 hsd hγ1 h2s hβ hβs hf_decay hsetup
  refine ⟨θ, hθ, ?_⟩
  have hN_frob := hnoise hd hr hs hs1 hs2 hr2 hrs hK h2s hsκ.le h2κ h2κK hmu2 hY
  have hN_sup : entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) ≤
      frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) :=
    entrySupNorm_le_frobNorm _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hσ_pos : 0 < sigmaMinPartialFourier d κ s h2κ hsd :=
    sigmaMinPartialFourier_pos hd hs hs1 hsκ.le h2κ
  have hs_le_2s1 : (s : ℝ) ≤ ((2 * s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * s - 1)
  have hμσ_pos : 0 < μσ := mul_pos hmu2 hσ_pos
  set E : ℝ := ((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1) +
    (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)
  have hE_nonneg : 0 ≤ E := add_nonneg
    (add_nonneg (pow_nonneg (inv_nonneg.mpr hs_pos.le) _)
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r)) _))
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobNorm_nonneg _))
  have hcoeff_le : (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹ ≤
      (d : ℝ) / ((s : ℝ) * μσ) := by
    have hdiv_le : (d : ℝ) / ((2 * s - 1 : ℕ) : ℝ) ≤ (d : ℝ) / (s : ℝ) := by gcongr
    calc (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹
        ≤ (s : ℝ) * ((d : ℝ) / (s : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹ := by gcongr
      _ = ((d : ℝ) / ((s : ℝ) * μσ)) * ((s : ℝ) * (s : ℝ)⁻¹) * ((d : ℝ) * (d : ℝ)⁻¹) := by
          rw [mul_inv]; ring
      _ = (d : ℝ) / ((s : ℝ) * μσ) := by
          rw [mul_inv_cancel₀ hs_pos.ne', mul_inv_cancel₀ hd_pos.ne', mul_one, mul_one]
  have hC12_le : C₁ * C₂ ≤ C_fm := le_max_left _ _
  have hCf_le : C_f ≤ C_fm := le_max_right _ _
  have hterm1 : C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
      entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) ≤
      C_fm * (((d : ℝ) / ((s : ℝ) * μσ)) * E) := by
    have hN_frob' : frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) ≤
        C₂ * ((d : ℝ) * μσ)⁻¹ * E := by
      convert hN_frob using 3; dsimp [μσ]; ring
    calc C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
          entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK)
        ≤ C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
            (C₂ * ((d : ℝ) * μσ)⁻¹ * E) := by
          gcongr; exact hN_sup.trans hN_frob'
      _ = (C₁ * C₂) *
            (((s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹) * E) := by
          ring
      _ ≤ C_fm * (((d : ℝ) / ((s : ℝ) * μσ)) * E) := by gcongr
  have hterm2 : C_f * ((s : ℝ)⁻¹) ^ (2 * k - 2) ≤ C_fm * ((s : ℝ)⁻¹) ^ (2 * k - 2) := by
    gcongr
  have hret_eq : compactMaskPhaseRetrieval m_tilde β Y hd hK (hsκ.le.trans h2κ) h2s h2κ h2κK =
      trigPolyEstimate (compactApproxMatrix m_tilde Y hd hK hsd h2s h2κ h2κK)
        s (2 * s - 1) β := by
    ext x; rw [compactMaskPhaseRetrieval_apply]
  rw [hret_eq]
  calc intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
          trigPolyEstimate (compactApproxMatrix m_tilde Y hd hK hsd h2s h2κ h2κK)
            s (2 * s - 1) β x)
      ≤ C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
          entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) +
          C_f * ((s : ℝ)⁻¹) ^ (2 * k - 2) := hbound
    _ ≤ C_fm * (((d : ℝ) / ((s : ℝ) * μσ)) * E) + C_fm * ((s : ℝ)⁻¹) ^ (2 * k - 2) :=
        add_le_add hterm1 hterm2
    _ = C_fm * (((d : ℝ) / ((s : ℝ) * mu2 m_tilde κ s d *
          sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ))) * E +
          ((s : ℝ)⁻¹) ^ (2 * k - 2)) := by
        dsimp [μσ]; ring

/-- Second error bound of Corollary 2: when additionally
`s, r ≥ d * b / (2 * π)` (`0 < b`), Algorithm 2 satisfies
`min_{θ ∈ [0, 2π]} ‖e^{iθ} f - f_e‖_{L²([-π, π])}² ≤`
`C_{f,m} ((μ₂ σ_min(W) b^{k - 1} d^k)⁻¹ +`
`(d^{1/2} / (K^{1/2} μ₂ σ_min(W))) ‖η_{K,d}‖_F + (1 / (b d))^{2k - 2})`. -/
theorem cor_compact_part2 {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {a b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hb_pos : 0 < b) (hb : b ≤ Real.pi)
    (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K κ β : ℕ} (hd : Odd d),
      Odd r → Odd s → r + s < d → 2 ≤ s → 2 ≤ r →
      ∀ (hK : K ∣ d), K = Nat.floor (b * (d : ℝ) / Real.pi) + κ →
      2 ≤ κ → κ ≤ Nat.floor (b * (d : ℝ) / Real.pi) →
      ∀ (hsκ : s < 2 * κ - 1) (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K),
      1 ≤ β → 2 * β ≤ 2 * s - 1 → hasFourierDecay β f → 0 < mu2 m_tilde κ s d →
      (d : ℝ) * b / (2 * Real.pi) ≤ (s : ℝ) → (d : ℝ) * b / (2 * Real.pi) ≤ (r : ℝ) →
      ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f m_tilde d + η →
      ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
        intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
            compactMaskPhaseRetrieval m_tilde β Y hd hK (hsκ.le.trans h2κ) h2s h2κ h2κK x) ≤
          C_fm * ((mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ) *
              b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ +
            (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * mu2 m_tilde κ s d *
              sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ))) *
              frobNorm (subsampleMatrix hK dvd_rfl η) +
            ((b * (d : ℝ))⁻¹) ^ (2 * k - 2)) := by
  obtain ⟨C₁, hC₁_pos, hsync_all⟩ := intervalL2Sq_sub_trigPolyEstimate_le
  obtain ⟨C_f, hCf_pos, hsync⟩ := hsync_all hk hf (Or.inr hf_supp)
  obtain ⟨C₂, hC₂_pos, hnoise⟩ :=
    frobNorm_compactNoiseMatrix_le_sharp hk hf hf_supp hf_a hm hm_supp hb hab
  let C_base : ℝ := max (C₁ * C₂) C_f
  let M : ℝ := max (2 * (2 * Real.pi) ^ (k + 1) * (b⁻¹) ^ 2)
    (max ((2 * Real.pi) / b) ((2 * Real.pi) ^ (2 * k - 2)))
  let C_fm : ℝ := C_base * M
  have hCbase_pos : 0 < C_base := by positivity
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_fm, by positivity, ?_⟩
  intro d r s K κ β hd hr hs hrs hs2 hr2 hK hK_eq hκ2 hκδ hsκ h2s h2κ h2κK hβ hβs
    hf_decay hmu2 hs_lb hr_lb Y η hY
  have hs1 : 1 ≤ s := by omega
  have hsd : s ≤ d := hsκ.le.trans h2κ
  have hγ1 : 1 ≤ 2 * s - 1 := by omega
  set μσ : ℝ := mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ hsd
  have hsetup := bandRestrict_dftAutocorr_eq_compactApprox_add_compactNoise hm_supp f Y
    hd hs hs1 hK hK_eq hκ2 h2s hsκ.le h2κ h2κK hmu2
  obtain ⟨θ, hθ, hbound⟩ := hsync hd hs hs2 hsd hγ1 h2s hβ hβs hf_decay hsetup
  refine ⟨θ, hθ, ?_⟩
  have hN_frob := hnoise hd hr hs hs1 hs2 hr2 hrs hK h2s hsκ.le h2κ h2κK hmu2 hY
  have hN_sup : entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) ≤
      frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) :=
    entrySupNorm_le_frobNorm _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hK hd.pos)
  have hσ_pos : 0 < sigmaMinPartialFourier d κ s h2κ hsd :=
    sigmaMinPartialFourier_pos hd hs hs1 hsκ.le h2κ
  have hs_le_2s1 : (s : ℝ) ≤ ((2 * s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * s - 1)
  have hμσ_pos : 0 < μσ := mul_pos hmu2 hσ_pos
  set E : ℝ := ((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k +
    (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)
  have hE_nonneg : 0 ≤ E := add_nonneg
    (add_nonneg (pow_nonneg (inv_nonneg.mpr hs_pos.le) _)
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r)) _))
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobNorm_nonneg _))
  have hcoeff_le : (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹ ≤
      (d : ℝ) / ((s : ℝ) * μσ) := by
    have hdiv_le : (d : ℝ) / ((2 * s - 1 : ℕ) : ℝ) ≤ (d : ℝ) / (s : ℝ) := by gcongr
    calc (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹
        ≤ (s : ℝ) * ((d : ℝ) / (s : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹ := by gcongr
      _ = ((d : ℝ) / ((s : ℝ) * μσ)) * ((s : ℝ) * (s : ℝ)⁻¹) * ((d : ℝ) * (d : ℝ)⁻¹) := by
          rw [mul_inv]; ring
      _ = (d : ℝ) / ((s : ℝ) * μσ) := by
          rw [mul_inv_cancel₀ hs_pos.ne', mul_inv_cancel₀ hd_pos.ne', mul_one, mul_one]
  have hC12_le : C₁ * C₂ ≤ C_base := le_max_left _ _
  have hCf_le : C_f ≤ C_base := le_max_right _ _
  have hstep1_a : C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
      entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) ≤
      C_base * (((d : ℝ) / ((s : ℝ) * μσ)) * E) := by
    have hN_frob' : frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) ≤
        C₂ * ((d : ℝ) * μσ)⁻¹ * E := by
      convert hN_frob using 3; dsimp [μσ]; ring
    calc C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
          entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK)
        ≤ C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
            (C₂ * ((d : ℝ) * μσ)⁻¹ * E) := by
          gcongr; exact hN_sup.trans hN_frob'
      _ = (C₁ * C₂) *
            (((s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 * ((d : ℝ) * μσ)⁻¹) * E) := by
          ring
      _ ≤ C_base * (((d : ℝ) / ((s : ℝ) * μσ)) * E) := by gcongr
  have hstep1_b : C_f * ((s : ℝ)⁻¹) ^ (2 * k - 2) ≤ C_base * ((s : ℝ)⁻¹) ^ (2 * k - 2) := by
    gcongr
  have hsinv_le : (s : ℝ)⁻¹ ≤ (2 * Real.pi) * (b * (d : ℝ))⁻¹ := by
    rw [inv_le_comm₀ hs_pos (by positivity)]
    have hinv_eq : ((2 * Real.pi) * (b * (d : ℝ))⁻¹)⁻¹ = (d : ℝ) * b / (2 * Real.pi) := by
      field_simp
    rw [hinv_eq]; exact hs_lb
  have hrinv_le : (r : ℝ)⁻¹ ≤ (2 * Real.pi) * (b * (d : ℝ))⁻¹ := by
    rw [inv_le_comm₀ hr_pos (by positivity)]
    have hinv_eq : ((2 * Real.pi) * (b * (d : ℝ))⁻¹)⁻¹ = (d : ℝ) * b / (2 * Real.pi) := by
      field_simp
    rw [hinv_eq]; exact hr_lb
  have hds_le : (d : ℝ) / (s : ℝ) ≤ (2 * Real.pi) / b := by
    rw [div_eq_mul_inv]
    calc (d : ℝ) * (s : ℝ)⁻¹ ≤ (d : ℝ) * ((2 * Real.pi) * (b * (d : ℝ))⁻¹) := by gcongr
      _ = ((2 * Real.pi) / b) * ((d : ℝ) * (d : ℝ)⁻¹) := by rw [mul_inv]; ring
      _ = (2 * Real.pi) / b := by rw [mul_inv_cancel₀ hd_pos.ne', mul_one]
  have hc1_le_M : 2 * (2 * Real.pi) ^ (k + 1) * (b⁻¹) ^ 2 ≤ M := le_max_left _ _
  have hc2_le_M : (2 * Real.pi) / b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hc3_le_M : (2 * Real.pi) ^ (2 * k - 2) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hterm1 : ((d : ℝ) / ((s : ℝ) * μσ)) * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) ≤
      M * (μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ := by
    have hsum_pow : ((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k ≤
        2 * (2 * Real.pi) ^ k * ((b * (d : ℝ))⁻¹) ^ k := by
      have hs_p : ((s : ℝ)⁻¹) ^ k ≤ (2 * Real.pi) ^ k * ((b * (d : ℝ))⁻¹) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hsinv_le _
      have hr_p : ((r : ℝ)⁻¹) ^ k ≤ (2 * Real.pi) ^ k * ((b * (d : ℝ))⁻¹) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hrinv_le _
      linarith
    have hbinv_pow : b⁻¹ * (b⁻¹) ^ k = (b⁻¹) ^ 2 * (b ^ (k - 1))⁻¹ := by
      rw [← pow_succ', ← inv_pow, ← pow_add, show k + 1 = 2 + (k - 1) by omega]
    have h2pi_pow : (2 * Real.pi) * (2 * Real.pi) ^ k = (2 * Real.pi) ^ (k + 1) := by
      rw [← pow_succ']
    have hrhs_eq : (μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ =
        μσ⁻¹ * ((b ^ (k - 1))⁻¹ * ((d : ℝ)⁻¹) ^ k) := by
      rw [mul_inv, mul_inv, ← inv_pow]; ring
    calc ((d : ℝ) / ((s : ℝ) * μσ)) * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k)
        = ((d : ℝ) / (s : ℝ)) * μσ⁻¹ * (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k) := by ring
      _ ≤ ((2 * Real.pi) / b) * μσ⁻¹ *
            (2 * (2 * Real.pi) ^ k * ((b * (d : ℝ))⁻¹) ^ k) := by gcongr
      _ = (2 * ((2 * Real.pi) * (2 * Real.pi) ^ k)) *
            ((b⁻¹ * (b⁻¹) ^ k) * μσ⁻¹ * ((d : ℝ)⁻¹) ^ k) := by
          rw [mul_inv, mul_pow]; ring
      _ = (2 * (2 * Real.pi) ^ (k + 1) * (b⁻¹) ^ 2) *
            (μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ := by
          rw [h2pi_pow, hbinv_pow, hrhs_eq]; ring
      _ ≤ M * (μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ := by gcongr
  have hterm2 : ((d : ℝ) / ((s : ℝ) * μσ)) *
      ((Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)) ≤
      M * ((Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
        frobNorm (subsampleMatrix hK dvd_rfl η)) := by
    have hsqrt_Kd : Real.sqrt ((K * d : ℕ) : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (d : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul hK_pos.le]
    have hsq_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hsq_K_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have hsq_mul : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    have hsq_inv_le : (Real.sqrt (d : ℝ))⁻¹ ≤ Real.sqrt (d : ℝ) := by
      rw [inv_le_comm₀ hsq_d_pos hsq_d_pos]
      have hsq_inv : (Real.sqrt (d : ℝ))⁻¹ = Real.sqrt (d : ℝ) / (d : ℝ) := by
        field_simp [hsq_d_pos.ne']; rw [sq]; exact hsq_mul.symm
      rw [hsq_inv, div_le_iff₀ hd_pos]
      calc Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * 1 := by ring
        _ ≤ Real.sqrt (d : ℝ) * (d : ℝ) := by gcongr
    have hcoeff : ((d : ℝ) / ((s : ℝ) * μσ)) * (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ ≤
        M * (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) := by
      calc ((d : ℝ) / ((s : ℝ) * μσ)) * (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹
          = ((d : ℝ) / (s : ℝ)) * μσ⁻¹ * (Real.sqrt (K : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by
            rw [hsqrt_Kd]; ring
        _ ≤ ((2 * Real.pi) / b) * μσ⁻¹ * (Real.sqrt (K : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by gcongr
        _ = ((2 * Real.pi) / b) * ((Real.sqrt (d : ℝ))⁻¹ / (Real.sqrt (K : ℝ) * μσ)) := by
            rw [mul_inv, mul_inv]; ring
        _ ≤ M * (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) := by gcongr
    have hη_nonneg : 0 ≤ frobNorm (subsampleMatrix hK dvd_rfl η) := frobNorm_nonneg _
    calc ((d : ℝ) / ((s : ℝ) * μσ)) *
          ((Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η))
        = (((d : ℝ) / ((s : ℝ) * μσ)) * (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹) *
            frobNorm (subsampleMatrix hK dvd_rfl η) := by ring
      _ ≤ (M * (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ))) *
            frobNorm (subsampleMatrix hK dvd_rfl η) := by gcongr
      _ = M * ((Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
            frobNorm (subsampleMatrix hK dvd_rfl η)) := by ring
  have hterm3 : ((s : ℝ)⁻¹) ^ (2 * k - 2) ≤ M * ((b * (d : ℝ))⁻¹) ^ (2 * k - 2) := by
    calc ((s : ℝ)⁻¹) ^ (2 * k - 2)
        ≤ ((2 * Real.pi) * (b * (d : ℝ))⁻¹) ^ (2 * k - 2) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hsinv_le _
      _ = (2 * Real.pi) ^ (2 * k - 2) * ((b * (d : ℝ))⁻¹) ^ (2 * k - 2) := mul_pow _ _ _
      _ ≤ M * ((b * (d : ℝ))⁻¹) ^ (2 * k - 2) := by gcongr
  have hret_eq : compactMaskPhaseRetrieval m_tilde β Y hd hK (hsκ.le.trans h2κ) h2s h2κ h2κK =
      trigPolyEstimate (compactApproxMatrix m_tilde Y hd hK hsd h2s h2κ h2κK)
        s (2 * s - 1) β := by
    ext x; rw [compactMaskPhaseRetrieval_apply]
  rw [hret_eq]
  calc intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
          trigPolyEstimate (compactApproxMatrix m_tilde Y hd hK hsd h2s h2κ h2κK)
            s (2 * s - 1) β x)
      ≤ C₁ * (s : ℝ) * ((d : ℝ) / ((2 * s - 1 : ℕ) : ℝ)) ^ 2 *
          entrySupNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK) +
          C_f * ((s : ℝ)⁻¹) ^ (2 * k - 2) := hbound
    _ ≤ C_base * (((d : ℝ) / ((s : ℝ) * μσ)) * E + ((s : ℝ)⁻¹) ^ (2 * k - 2)) := by
        linarith [hstep1_a, hstep1_b]
    _ ≤ C_base * (M * ((μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ +
          (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
            frobNorm (subsampleMatrix hK dvd_rfl η) +
          ((b * (d : ℝ))⁻¹) ^ (2 * k - 2))) := by
        have hsum : ((d : ℝ) / ((s : ℝ) * μσ)) * E + ((s : ℝ)⁻¹) ^ (2 * k - 2) ≤
            M * ((μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ +
              (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
                frobNorm (subsampleMatrix hK dvd_rfl η) +
              ((b * (d : ℝ))⁻¹) ^ (2 * k - 2)) := by
          dsimp [E]; linarith [hterm1, hterm2, hterm3]
        exact mul_le_mul_of_nonneg_left hsum hCbase_pos.le
    _ = C_fm * ((mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ) *
            b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ +
          (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * mu2 m_tilde κ s d *
            sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ))) *
            frobNorm (subsampleMatrix hK dvd_rfl η) +
          ((b * (d : ℝ))⁻¹) ^ (2 * k - 2)) := by dsimp [C_fm, μσ]; ring

/-- Main convergence theorem for Algorithm 2 (Theorem 2):
for `a ∈ (0, π - 3/4)`, `b = 3/4`, `k ≥ 4`, `f ∈ \tilde{C}^k_{a, β}` (`1 ≤ β`), `m_tilde` smooth
supported in `(-b, b)` with `μ₂ > 0`, `d` an odd multiple of `3`, `K = d / 3`,
`δ = ⌊d b / π⌋` with `5 d / 21 < δ < d / 4`, `s = r = ⌈d b / (2π)⌉ < d / 8 - 1` (`Odd s`), and
`β < s - 1/2`, the output `f_e` of Algorithm 2 satisfies
`min_{θ ∈ [0, 2π]} ‖e^{iθ} f - f_e‖_{L²([-π, π])}² ≤`
`C_{f,m} ((μ₂ σ_min(W) d^k)⁻¹ + ‖η_{K,d}‖_F / (μ₂ σ_min(W)) + (1 / d)^{2k - 2})`. -/
theorem thm_ptycmainres {k : ℕ} (hk : 4 ≤ k) {f m_tilde : ℝ → ℂ} {a : ℝ}
    (_ha_pos : 0 < a) (ha_lt : a < Real.pi - 3 / 4)
    (hf : ContDiff ℝ k f) (hf_a : Function.support f ⊆ Set.Ioo (-a) a)
    (hm : ContDiff ℝ k m_tilde) (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-(3 / 4)) (3 / 4)) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K δ κ β : ℕ} (hd : Odd d),
      3 ∣ d → Odd s → 1 ≤ β → (β : ℝ) < (s : ℝ) - 1 / 2 →
      s = Nat.ceil ((d : ℝ) * (3 / 4) / (2 * Real.pi)) → r = s →
      (s : ℝ) < (d : ℝ) / 8 - 1 → δ = Nat.floor ((d : ℝ) * (3 / 4) / Real.pi) →
      5 * (d : ℝ) / 21 < (δ : ℝ) → (δ : ℝ) < (d : ℝ) / 4 →
      K = d / 3 → κ = K - δ → hasFourierDecay β f → 0 < mu2 m_tilde κ s d →
      ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f m_tilde d + η →
      ∃ θ ∈ Set.Icc 0 (2 * Real.pi),
        ∀ (hK : K ∣ d) (hsd : s ≤ d) (h2s : 2 * s - 1 ≤ d)
          (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K),
        intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
            compactMaskPhaseRetrieval m_tilde β Y hd hK hsd h2s h2κ h2κK x) ≤
          C_fm * ((mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ hsd *
              (d : ℝ) ^ k)⁻¹ +
            (mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ *
              frobNorm (subsampleMatrix hK dvd_rfl η) +
            ((d : ℝ)⁻¹) ^ (2 * k - 2)) := by
  let b : ℝ := 3 / 4
  have hb_pos : 0 < b := by dsimp [b]; norm_num
  have hb_le : b ≤ Real.pi := by dsimp [b]; linarith [Real.two_le_pi]
  have hab : a + b ≤ Real.pi := by dsimp [b]; linarith
  have hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi := fun x hx ↦ by
    have hxa := hf_a hx; rw [Set.mem_Ioo] at hxa; rw [Set.mem_Icc]
    constructor <;> linarith [Real.two_le_pi]
  obtain ⟨C₀, hC₀_pos, hpart2⟩ :=
    cor_compact_part2 (by omega : 2 ≤ k) hf hf_supp hf_a hm hm_supp hb_pos hb_le hab
  let M : ℝ := max ((4 / 3 : ℝ) ^ (2 * k - 2)) (Real.sqrt 3)
  let C_fm : ℝ := C₀ * M
  have hM_ge1 : (1 : ℝ) ≤ M :=
    le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)) (le_max_left _ _)
  refine ⟨C_fm, by positivity, ?_⟩
  intro d r s K δ κ β hd h3d hs hβ hβ_lt hs_eq hr_eq hs_lt hδ_eq hδ_gt hδ_lt hK_eq hκ_eq
    hf_decay hmu2 Y η hY
  have hr : Odd r := hr_eq ▸ hs
  have hd1 : 1 ≤ d := hd.pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hs_lb : (d : ℝ) * b / (2 * Real.pi) ≤ (s : ℝ) := by
    rw [hs_eq]; exact Nat.le_ceil _
  have hr_lb : (d : ℝ) * b / (2 * Real.pi) ≤ (r : ℝ) := hr_eq ▸ hs_lb
  have hs_pos_real : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_lb
  have hs1 : 1 ≤ s := Nat.cast_pos.mp hs_pos_real
  have hs2 : 2 ≤ s := by
    have hβ_real : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    have hs_gt : (3 / 2 : ℝ) < (s : ℝ) := by linarith
    have hs_gt2 : 3 < 2 * s := by exact_mod_cast (by linarith : (3 : ℝ) < 2 * (s : ℝ))
    omega
  have hr2 : 2 ≤ r := hr_eq ▸ hs2
  have hs8 : 8 * (s : ℝ) + 8 < (d : ℝ) := by linarith
  have hs8_nat : 8 * s + 8 < d := by exact_mod_cast hs8
  have hrs : r + s < d := by omega
  have h2s : 2 * s - 1 ≤ d := by omega
  have hK_dvd : K ∣ d := by
    rcases h3d with ⟨m, hm_eq⟩
    rw [hK_eq, hm_eq, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
    exact dvd_mul_left m 3
  have h3K : 3 * K = d := by
    rw [hK_eq]; exact Nat.mul_div_cancel' h3d
  have hδ_lt_real : 4 * (δ : ℝ) < (d : ℝ) := by linarith
  have hδ_lt_nat : 4 * δ < d := by exact_mod_cast hδ_lt_real
  have hδ_gt_real : 5 * (d : ℝ) < 21 * (δ : ℝ) := by linarith
  have hδ_gt_nat : 5 * d < 21 * δ := by exact_mod_cast hδ_gt_real
  have hd21 : 21 ≤ d := by omega
  have hδ_lt_K : δ < K := by omega
  have hK_eq_add : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ := by
    have hfloor : Nat.floor (b * (d : ℝ) / Real.pi) = δ := by
      rw [hδ_eq]; congr 1; dsimp [b]; ring
    rw [hfloor, hκ_eq]; omega
  have hκ2 : 2 ≤ κ := by omega
  have hκδ : κ ≤ Nat.floor (b * (d : ℝ) / Real.pi) := by
    have hfloor : Nat.floor (b * (d : ℝ) / Real.pi) = δ := by
      rw [hδ_eq]; congr 1; dsimp [b]; ring
    rw [hfloor]; omega
  have hsκ : s < 2 * κ - 1 := by omega
  have h2κ : 2 * κ - 1 ≤ d := by omega
  have h2κK : 2 * κ - 1 ≤ K := by omega
  have hβs : 2 * β ≤ 2 * s - 1 := by
    have hβ_real : 2 * (β : ℝ) + 1 < 2 * (s : ℝ) := by linarith
    have hβ_nat : 2 * β + 1 < 2 * s := by exact_mod_cast hβ_real
    omega
  set μσ : ℝ := mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ)
  obtain ⟨θ, hθ, hbound⟩ := hpart2 hd hr hs hrs hs2 hr2 hK_dvd hK_eq_add hκ2 hκδ hsκ
    h2s h2κ h2κK hβ hβs hf_decay hmu2 hs_lb hr_lb hY
  refine ⟨θ, hθ, fun hK hsd h2s' h2κ' h2κK' ↦ ?_⟩
  have halg_eq : compactMaskPhaseRetrieval m_tilde β Y hd hK hsd h2s' h2κ' h2κK' =
      compactMaskPhaseRetrieval m_tilde β Y hd hK_dvd (hsκ.le.trans h2κ) h2s h2κ h2κK := rfl
  rw [halg_eq]
  have hσ_eq : sigmaMinPartialFourier d κ s h2κ' hsd =
      sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ) := rfl
  rw [hσ_eq]
  have hσ_pos : 0 < sigmaMinPartialFourier d κ s h2κ (hsκ.le.trans h2κ) :=
    sigmaMinPartialFourier_pos hd hs hs1 hsκ.le h2κ
  have hμσ_pos : 0 < μσ := mul_pos hmu2 hσ_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbinv : b⁻¹ = 4 / 3 := by dsimp [b]; norm_num
  have hbk_le : (b ^ (k - 1))⁻¹ ≤ M := by
    rw [← inv_pow, hbinv]
    exact le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) (by omega)) (le_max_left _ _)
  have hb2k_le : (b⁻¹) ^ (2 * k - 2) ≤ M := by
    rw [hbinv]; exact le_max_left _ _
  have hsqrt_le : Real.sqrt (d : ℝ) / Real.sqrt (K : ℝ) ≤ M := by
    have hd_eq3K : (d : ℝ) = 3 * (K : ℝ) := by exact_mod_cast h3K.symm
    rw [hd_eq3K, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hK_pos)]
    exact le_max_right _ _
  have hterm1 : (μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ ≤ M * (μσ * (d : ℝ) ^ k)⁻¹ := by
    have heq : (μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ =
        (b ^ (k - 1))⁻¹ * (μσ * (d : ℝ) ^ k)⁻¹ := by
      rw [mul_inv, mul_inv]; ring
    rw [heq]; gcongr
  have hterm2 : (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
      frobNorm (subsampleMatrix hK_dvd dvd_rfl η) ≤
      M * (μσ⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)) := by
    have hη_nonneg : 0 ≤ frobNorm (subsampleMatrix hK dvd_rfl η) := frobNorm_nonneg _
    have heq : (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
        frobNorm (subsampleMatrix hK_dvd dvd_rfl η) =
        (Real.sqrt (d : ℝ) / Real.sqrt (K : ℝ)) *
          (μσ⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)) := by
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [heq]; gcongr
  have hterm3 : ((b * (d : ℝ))⁻¹) ^ (2 * k - 2) ≤ M * ((d : ℝ)⁻¹) ^ (2 * k - 2) := by
    rw [mul_inv, mul_pow]; gcongr
  have hbound' : intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
          compactMaskPhaseRetrieval m_tilde β Y hd hK_dvd (hsκ.le.trans h2κ) h2s h2κ h2κK x) ≤
      C₀ * ((μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ +
          (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
            frobNorm (subsampleMatrix hK_dvd dvd_rfl η) +
          ((b * (d : ℝ))⁻¹) ^ (2 * k - 2)) := by
    convert hbound using 2; dsimp [μσ, b]; ring
  calc intervalL2Sq (fun x ↦ Complex.exp (Complex.I * θ) * f x -
          compactMaskPhaseRetrieval m_tilde β Y hd hK_dvd (hsκ.le.trans h2κ) h2s h2κ h2κK x)
      ≤ C₀ * ((μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ +
          (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
            frobNorm (subsampleMatrix hK_dvd dvd_rfl η) +
          ((b * (d : ℝ))⁻¹) ^ (2 * k - 2)) := hbound'
    _ ≤ C₀ * (M * ((μσ * (d : ℝ) ^ k)⁻¹ +
          μσ⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η) +
          ((d : ℝ)⁻¹) ^ (2 * k - 2))) := by
        have hsum : (μσ * b ^ (k - 1) * (d : ℝ) ^ k)⁻¹ +
              (Real.sqrt (d : ℝ) / (Real.sqrt (K : ℝ) * μσ)) *
                frobNorm (subsampleMatrix hK_dvd dvd_rfl η) +
              ((b * (d : ℝ))⁻¹) ^ (2 * k - 2) ≤
            M * ((μσ * (d : ℝ) ^ k)⁻¹ +
              μσ⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η) +
              ((d : ℝ)⁻¹) ^ (2 * k - 2)) := by
          linarith [hterm1, hterm2, hterm3]
        exact mul_le_mul_of_nonneg_left hsum hC₀_pos.le
    _ = C_fm * ((μσ * (d : ℝ) ^ k)⁻¹ +
          μσ⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η) +
          ((d : ℝ)⁻¹) ^ (2 * k - 2)) := by dsimp [C_fm]; ring

end CompactMaskConvergence

end Papers.arxiv_2106_02517
