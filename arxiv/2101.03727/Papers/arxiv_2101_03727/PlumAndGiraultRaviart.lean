module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727v2, https://arxiv.org/abs/2101.03727v2, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import Papers.arxiv_2101_03727.SolenoidalNavierStokes

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Plum's 3D `L⁴` Inequality, Nonlinear Navier–Stokes Operators, and Girault–Raviart Theorem

Formalization in Lean under standard Lean axioms of Plum's sharp 3D `L⁴` Sobolev–Poincaré
embedding (Section 4.4, lines 851–876), the nonlinear variational
Navier–Stokes operator $\mathcal{F} = \mathcal{A} - \mathcal{N}$ and its Fréchet derivative
$\mathcal{F}'[\hat{\mathbf{u}}]$ (Section 2, equation (3), lines 154–179), and the
Girault–Raviart stationary existence and uniqueness theorem (Theorem 1, lines 181–189) from
Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi, *Computer-assisted proof for the stationary
solution existence of the Navier--Stokes equation over 3D domains* (`arXiv:2101.03727v2`).

## Main declarations

* **3D `L⁴` Sobolev embedding and Plum's inequality**:
  `Papers.arxiv_2101_03727.three_mul_sharpSobolevConst_three_two_cube_lt_eight_ninths`,
  `Papers.arxiv_2101_03727.sharpSobolevConst_three_two_cube_lt_eight_ninths`,
  `Papers.arxiv_2101_03727.norm_w1p0_L4_pow_four_le_eight_ninths`,
  `Papers.arxiv_2101_03727.solenoidalL4Norm`,
  `Papers.arxiv_2101_03727.solenoidalL4Norm_le_plum`,
  `Papers.arxiv_2101_03727.abs_convective_le_sqrt_three_mul_L4`.
* **Nonlinear convective & Navier–Stokes variational operators and Fréchet derivative**:
  `Papers.arxiv_2101_03727.convectiveBilinOp`,
  `Papers.arxiv_2101_03727.convectiveBilinOp_skew`,
  `Papers.arxiv_2101_03727.convectiveBilinOp_self_eq_zero`,
  `Papers.arxiv_2101_03727.nsNonlinearOp`,
  `Papers.arxiv_2101_03727.nsOperator`,
  `Papers.arxiv_2101_03727.nsNonlinearDerivOp`,
  `Papers.arxiv_2101_03727.nsLinearizedOp`,
  `Papers.arxiv_2101_03727.hasFDerivAt_nsOperator`,
  `Papers.arxiv_2101_03727.differentiable_nsOperator`,
  `Papers.arxiv_2101_03727.fderiv_nsOperator`,
  `Papers.arxiv_2101_03727.norm_nsLinearizedOp_sub_le`,
  `Papers.arxiv_2101_03727.plumSpectralLipConst`,
  `Papers.arxiv_2101_03727.norm_nsLinearizedOp_sub_le_of_stokes_eig`.
* **Girault–Raviart stationary existence and uniqueness**:
  `Papers.arxiv_2101_03727.convectiveNormConst`,
  `Papers.arxiv_2101_03727.convectiveNormConst_eq_sSup`,
  `Papers.arxiv_2101_03727.convectiveNormConst_le_half_plumSpectralLipConst`,
  `Papers.arxiv_2101_03727.forcingDualNorm`,
  `Papers.arxiv_2101_03727.forcingDualNorm_eq_norm_stokesInvOp`,
  `Papers.arxiv_2101_03727.forcingDualNorm_eq_sSup`,
  `Papers.arxiv_2101_03727.girault_raviart_unique_stationary_solution`.

## Source correspondence

* `manuscript.tex` (`arXiv:2101.03727v2`):
  * Section 2 (equation (3), lines 154–179): `convectiveBilinOp`,
    `nsNonlinearOp`, `nsOperator`, `nsNonlinearDerivOp`, `nsLinearizedOp`,
    `hasFDerivAt_nsOperator`, `fderiv_nsOperator`.
  * Section 2, Theorem 1 (Girault--Raviart, lines 181–189): `convectiveNormConst`,
    `convectiveNormConst_eq_sSup`, `forcingDualNorm`, `forcingDualNorm_eq_norm_stokesInvOp`,
    `forcingDualNorm_eq_sSup`, `girault_raviart_unique_stationary_solution`.
  * Section 4.4 (lines 851–876) & Section 5.3 Remark 10
    (lines 1036–1039): `three_mul_sharpSobolevConst_three_two_cube_lt_eight_ninths`,
    `sharpSobolevConst_three_two_cube_lt_eight_ninths`, `norm_w1p0_L4_pow_four_le_eight_ninths`,
    `solenoidalL4Norm`, `solenoidalL4Norm_le_plum`, `abs_convective_le_sqrt_three_mul_L4`,
    `norm_nsLinearizedOp_sub_le`, `plumSpectralLipConst`,
    `norm_nsLinearizedOp_sub_le_of_stokes_eig`, `convectiveNormConst_le_half_plumSpectralLipConst`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2101_03727

open TauCeti TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instPlumSobolevNormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instPlumSobolevInnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instPlumSobolevNormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedAddCommGroup` shortcut on `L2Vec3 Ω`. -/
local instance instPlumL2Vec3NormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (L2Vec3 Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `L2Vec3 Ω`. -/
local instance instPlumL2Vec3InnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : InnerProductSpace ℝ (L2Vec3 Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `L2Vec3 Ω`. -/
local instance instPlumL2Vec3NormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (L2Vec3 Ω) := inferInstance

/-! ### Section 1: 3D `L⁴` Sobolev Embedding and Plum's Inequality -/

section PlumInequality

private theorem roundSphereVolume_two : roundSphereVolume 2 = 4 * Real.pi := by
  rw [roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  push_cast
  have hpi : Real.pi ^ ((2 + 1) / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hgam : Real.Gamma ((2 + 1) / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi, hgam]
  field_simp [hsqrt]
  ring

/-- Three times the cube of the 3D sharp `H¹` Sobolev constant `S_{3,2}` is strictly less than
`8 / 9`: explicitly, `3 * S_{3,2}³ = 4 / (√3 π²) < 8 / 9`. -/
theorem three_mul_sharpSobolevConst_three_two_cube_lt_eight_ninths :
    3 * sharpSobolevConst 3 2 ^ 3 < 8 / 9 := by
  rw [sharpSobolevConst_def, roundSphereVolume_two]
  push_cast
  have hbeta : ProbabilityTheory.beta (3 * (2 - 1) / 2 : ℝ) (3 / 2 : ℝ) = Real.pi / 8 := by
    rw [show (3 : ℝ) * (2 - 1) / 2 = 3 / 2 by norm_num]
    exact ProbabilityTheory.beta_three_halves_three_halves
  rw [hbeta]
  set b : ℝ := (1 / 3 : ℝ) ^ (1 / 2 : ℝ)
  set M : ℝ := Real.pi ^ 2 / 4
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hb_le_one : b ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hb_sq : b ^ 2 = 1 / 3 := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 3),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hb_cube : b ^ 3 ≤ 1 / 3 := by
    calc b ^ 3 = b ^ 2 * b := by ring
      _ ≤ (1 / 3) * 1 := by rw [hb_sq]; exact mul_le_mul_of_nonneg_left hb_le_one (by norm_num)
      _ = 1 / 3 := mul_one _
  have hMcube : (M ^ (-(1 / 3 : ℝ))) ^ 3 = M⁻¹ := by
    rw [← Real.rpow_mul_natCast hM_pos.le,
      show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hsimp : (2 - 1) / ((3 : ℝ) - 2) * (((3 : ℝ) - 2) / ((3 : ℝ) * (2 - 1))) ^ (1 / (2 : ℝ)) *
      (4 * Real.pi * ((2 - 1) / 2) * (Real.pi / 8)) ^ (-(1 / (3 : ℝ))) =
      b * M ^ (-(1 / 3 : ℝ)) := by
    have h1 : (2 - 1) / ((3 : ℝ) - 2) = 1 := by norm_num
    have h2 : ((3 : ℝ) - 2) / ((3 : ℝ) * (2 - 1)) = 1 / 3 := by norm_num
    have h3 : 4 * Real.pi * ((2 - 1) / (2 : ℝ)) * (Real.pi / 8) = M := by dsimp [M]; ring
    rw [h1, h2, h3, one_mul]
  rw [hsimp, mul_pow, hMcube]
  have hMinv_lt : M⁻¹ < 8 / 9 := by
    dsimp [M]
    rw [inv_div]
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  calc 3 * (b ^ 3 * M⁻¹) = (3 * b ^ 3) * M⁻¹ := by ring
    _ ≤ (3 * (1 / 3)) * M⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_cube (by norm_num))
          (inv_nonneg.mpr hM_pos.le)
    _ = M⁻¹ := by ring
    _ < 8 / 9 := hMinv_lt

/-- The cube of the 3D sharp `H¹` Sobolev constant `S_{3,2}` is strictly less than `8 / 9`. -/
theorem sharpSobolevConst_three_two_cube_lt_eight_ninths :
    sharpSobolevConst 3 2 ^ 3 < 8 / 9 := by
  have hpos : 0 < sharpSobolevConst 3 2 ^ 3 :=
    pow_pos (sharpSobolevConst_pos (by norm_num) (by norm_num)) 3
  linarith [three_mul_sharpSobolevConst_three_two_cube_lt_eight_ninths]

private theorem w1p0_memLp_six_and_le_sharpSobolevConst
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (w : W1p0 volume Ω 2) :
    MemLp (W1p.value (w : W1p volume Ω 2)) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (eLpNorm (W1p.value (w : W1p volume Ω 2)) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).toReal ≤
      sharpSobolevConst 3 2 * ‖W1p.gradient (w : W1p volume Ω 2)‖ := by
  have hp : (1 : ℝ) < 2 := by norm_num
  have hpn : (2 : ℝ) < (3 : ℕ) := by norm_num
  let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  let S : ℝ≥0 := ⟨sharpSobolevConst 3 2, (sharpSobolevConst_pos hp hpn).le⟩
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hp6 : ENNReal.ofReal (sobolevConjugate 3 2) = (6 : ℝ≥0∞) := by
    rw [sobolevConjugate_def]; norm_num
  have hbound : eLpNorm (W1p.value (w : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 3) → ℝ) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ≤
      S * ‖W1p.gradient (w : W1p volume Ω 2)‖ₑ := by
    refine W1p.eLpNorm_value_le_of_forall_testFunction (fun phi ↦ ?_)
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.2)
    let phiTop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
      ⟨phi, phi.contDiff, phi.hasCompactSupport, subset_univ _⟩
    let u := D1p0.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤
      (ENNReal.ofReal 2) phiTop
    have hsharp := sharp_sobolev_d1p0 hp hpn u
    have hexp := inv_sobolevConjugate_add_inv_finrank 3 hp hpn
    have hemb : D1p0.sobolevEmbeddingL hexp u =
        testFunctionLp (ENNReal.ofReal (sobolevConjugate 3 2)) phiTop :=
      D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top hexp phiTop
    have hLHS : ‖D1p0.sobolevEmbeddingL hexp u‖ =
        (eLpNorm (phi : EuclideanSpace ℝ (Fin 3) → ℝ) 6 volume).toReal := by
      let _ : Fact (1 ≤ ENNReal.ofReal (sobolevConjugate 3 2)) := ⟨by rw [hp6]; norm_num⟩
      rw [hemb, Lp.norm_def,
        eLpNorm_congr_ae (testFunctionLp_apply_ae (ENNReal.ofReal (sobolevConjugate 3 2)) phiTop),
        Opens.coe_top, Measure.restrict_univ, hp6]
      rfl
    have hcoe : (phiTop : EuclideanSpace ℝ (Fin 3) → ℝ) =
        (phi : EuclideanSpace ℝ (Fin 3) → ℝ) := rfl
    have hRHS : ‖u‖ =
        (eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 volume).toReal := by
      rw [D1p0.norm_ofTestFunctionₗ, hp2, hcoe]
    rw [hLHS, hRHS] at hsharp
    have hfin6 : eLpNorm (phi : EuclideanSpace ℝ (Fin 3) → ℝ) 6 volume ≠ ∞ := by
      have h := Lp.eLpNorm_lt_top (testFunctionLp (mu := volume) 6 phiTop)
      rw [eLpNorm_congr_ae (testFunctionLp_apply_ae 6 phiTop),
        Opens.coe_top, Measure.restrict_univ] at h
      exact h.ne
    have hfin2 : eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 volume ≠ ∞ := by
      rw [← hcoe, ← enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv (mu := volume) (Omega := ⊤) 2
        phiTop]
      exact eNorm_ne_top
    rw [← ENNReal.ofReal_toReal hfin6, ← ENNReal.ofReal_toReal hfin2,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg S)]
    exact ENNReal.ofReal_le_ofReal hsharp
  refine ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top), ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) hbound
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at hreal
  exact hreal

private theorem rpow_quarter_three_quarters_pow_four {x a b g : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hle : x ≤ a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ))
    (hb6 : b ≤ sharpSobolevConst 3 2 * g) :
    x ^ 4 ≤ (8 / 9 : ℝ) * a * g ^ 3 := by
  have h1 : x ^ 4 ≤ a * b ^ 3 := by
    calc x ^ 4
        ≤ (a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hx hle 4
      _ = (a ^ (1 / 4 : ℝ)) ^ (4 : ℕ) * (b ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := mul_pow _ _ 4
      _ = a * b ^ 3 := by
          rw [← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hb,
            show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
            show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
            Real.rpow_one, Real.rpow_natCast]
  have h2 : b ^ 3 ≤ (8 / 9 : ℝ) * g ^ 3 := by
    calc b ^ 3 ≤ (sharpSobolevConst 3 2 * g) ^ 3 := pow_le_pow_left₀ hb hb6 3
      _ = sharpSobolevConst 3 2 ^ 3 * g ^ 3 := mul_pow _ _ 3
      _ ≤ (8 / 9 : ℝ) * g ^ 3 :=
          mul_le_mul_of_nonneg_right sharpSobolevConst_three_two_cube_lt_eight_ninths.le
            (pow_nonneg hg 3)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 ha)).trans_eq (by ring)

/-- **Plum's scalar 3D `L⁴` Sobolev inequality**: for every open set `Ω ⊆ ℝ³` and every
`w ∈ W^{1,2}_0(Ω)`, `w ∈ L⁴(Ω)` and `‖w‖_{L⁴(Ω)}⁴ ≤ (8 / 9) * ‖w‖_{L²(Ω)} * ‖∇w‖_{L²(Ω)}³`. -/
theorem norm_w1p0_L4_pow_four_le_eight_ninths
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (w : W1p0 volume Ω 2) :
    MemLp (W1p.value (w : W1p volume Ω 2)) 4
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (eLpNorm (W1p.value (w : W1p volume Ω 2)) 4
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 4 ≤
      (8 / 9 : ℝ) * ‖W1p.value (w : W1p volume Ω 2)‖ *
        ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 3 := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  set f : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (W1p.value (w : W1p volume Ω 2) : EuclideanSpace ℝ (Fin 3) → ℝ)
  obtain ⟨hf6, hnorm6⟩ := w1p0_memLp_six_and_le_sharpSobolevConst w
  have hf2 : MemLp f 2 μ := Lp.memLp _
  refine ⟨hf2.of_le_of_le hf6 (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hexp : (4 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - 3 / 4) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (3 / 4) * (6 : ℝ≥0∞)⁻¹ := by
    rw [show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num,
      show ENNReal.ofReal (1 / 4 : ℝ) = (4 : ℝ≥0∞)⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      show ENNReal.ofReal (3 / 4 : ℝ) = 3 * (4 : ℝ≥0∞)⁻¹ by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
      show (6 : ℝ≥0∞) = 3 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    exact (calc
      (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + 3 * (4 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹)
          = (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ +
              (3 * (3 : ℝ≥0∞)⁻¹) * ((4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by ring
        _ = (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (1 + 1) := by
            rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]; ring
        _ = (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 2) := by norm_num; ring
        _ = (4 : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]).symm
  have hle := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ)
    (show (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) hexp
  rw [show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf2.ne)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf6.ne)) hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Lp.norm_def] at hreal
  exact rpow_quarter_three_quarters_pow_four ENNReal.toReal_nonneg (norm_nonneg _)
    ENNReal.toReal_nonneg (norm_nonneg _) hreal hnorm6

section SolenoidalPlum

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instPlumSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPlumSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPlumSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

/-- Componentwise `ℓ⁴(L⁴(Ω))` norm `(∑_{i=1}³ ‖v_i‖_{L⁴(Ω)}⁴)^{1/4}` on `SolenoidalSpace Ω`. -/
def solenoidalL4Norm (v : SolenoidalSpace Ω) : ℝ :=
  (∑ i : Fin 3, (eLpNorm (W1p.value ((v.1.toSobolev i) : W1p volume Ω 2)) 4
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 4) ^ (1 / 4 : ℝ)

/-- Unfolding formula for `solenoidalL4Norm`. -/
theorem solenoidalL4Norm_def (v : SolenoidalSpace Ω) :
    solenoidalL4Norm v =
      (∑ i : Fin 3, (eLpNorm (W1p.value ((v.1.toSobolev i) : W1p volume Ω 2)) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 4) ^ (1 / 4 : ℝ) := by
  rfl

/-- Nonnegativity of `solenoidalL4Norm`. -/
theorem solenoidalL4Norm_nonneg (v : SolenoidalSpace Ω) : 0 ≤ solenoidalL4Norm v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

@[simp, grind =]
theorem solenoidalL4Norm_zero : solenoidalL4Norm (0 : SolenoidalSpace Ω) = 0 := by
  rw [solenoidalL4Norm_def]
  have hz : ∀ i : Fin 3,
      (eLpNorm (W1p.value ((((0 : SolenoidalSpace Ω).1.toSobolev i)) : W1p volume Ω 2)) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 4 = 0 := fun i ↦ by
    have hval : W1p.value ((((0 : SolenoidalSpace Ω).1.toSobolev i)) : W1p volume Ω 2) = 0 := by
      simp [← W1p.valueL_apply]
    rw [hval, eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 _), eLpNorm_zero, ENNReal.toReal_zero,
      zero_pow (by norm_num)]
  simp_rw [hz, Finset.sum_const_zero]
  exact Real.zero_rpow (by norm_num)

/-- Fourth power identity for `solenoidalL4Norm`. -/
theorem solenoidalL4Norm_pow_four (v : SolenoidalSpace Ω) :
    solenoidalL4Norm v ^ 4 =
      ∑ i : Fin 3, (eLpNorm (W1p.value ((v.1.toSobolev i) : W1p volume Ω 2)) 4
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 4 := by
  rw [solenoidalL4Norm_def,
    ← Real.rpow_mul_natCast (Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- **Plum's vector `L⁴`--`H¹₀` inequality on `V(Ω)`**: if `‖v‖_{L²(Ω)} ≤ C_p ‖v‖_{V}` (`0 ≤ C_p`),
then `‖v‖_{L⁴(Ω)} ≤ (8 / 9)^{1/4} C_p^{1/4} ‖v‖_{V}`. -/
theorem solenoidalL4Norm_le_plum {Cp : ℝ} {v : SolenoidalSpace Ω}
    (hCp : 0 ≤ Cp) (hpoin : ‖solenoidalToL2CLM v‖ ≤ Cp * ‖v‖) :
    solenoidalL4Norm v ≤ (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * Cp ^ (1 / 4 : ℝ) * ‖v‖ := by
  let a : Fin 3 → ℝ := fun i ↦ ‖W1p.value ((v.1.toSobolev i) : W1p volume Ω 2)‖
  let g : Fin 3 → ℝ := fun i ↦ ‖W1p.gradient ((v.1.toSobolev i) : W1p volume Ω 2)‖
  have ha_sq : ∑ i : Fin 3, a i ^ 2 = ‖solenoidalToL2CLM v‖ ^ 2 := by
    rw [solenoidalToL2CLM_apply, norm_sobolevH10VecValueL_sq_eq]
  have hg_sq : ∑ i : Fin 3, g i ^ 2 = ‖v‖ ^ 2 := by
    rw [← Submodule.norm_coe, DirichletH10Vec.norm_eq, norm_sobolevH10VecGradL_sq_eq]
  have hg_sixth : ∑ i : Fin 3, (g i ^ 3) ^ 2 ≤ (∑ i : Fin 3, g i ^ 2) ^ 3 := by
    simp only [Fin.sum_univ_three]
    set x := g 0 ^ 2; set y := g 1 ^ 2; set z := g 2 ^ 2
    have hx : 0 ≤ x := sq_nonneg _; have hy : 0 ≤ y := sq_nonneg _; have hz : 0 ≤ z := sq_nonneg _
    have h0 : (g 0 ^ 3) ^ 2 = x ^ 3 := by dsimp [x]; ring
    have h1 : (g 1 ^ 3) ^ 2 = y ^ 3 := by dsimp [y]; ring
    have h2 : (g 2 ^ 3) ^ 2 = z ^ 3 := by dsimp [z]; ring
    rw [h0, h1, h2]
    have hdiff : 0 ≤ 3 * x ^ 2 * y + 3 * x * y ^ 2 + 3 * x ^ 2 * z + 3 * x * z ^ 2 +
        3 * y ^ 2 * z + 3 * y * z ^ 2 + 6 * x * y * z := by positivity
    linarith [show (x + y + z) ^ 3 - (x ^ 3 + y ^ 3 + z ^ 3) =
      3 * x ^ 2 * y + 3 * x * y ^ 2 + 3 * x ^ 2 * z + 3 * x * z ^ 2 +
        3 * y ^ 2 * z + 3 * y * z ^ 2 + 6 * x * y * z by ring]
  have hsum_ag : ∑ i : Fin 3, a i * g i ^ 3 ≤ ‖solenoidalToL2CLM v‖ * ‖v‖ ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ i : Fin 3, a i * g i ^ 3) ^ 2
        ≤ (∑ i : Fin 3, a i ^ 2) * ∑ i : Fin 3, (g i ^ 3) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i ↦ g i ^ 3)
      _ ≤ ‖solenoidalToL2CLM v‖ ^ 2 * (‖v‖ ^ 2) ^ 3 := by
          rw [ha_sq, ← hg_sq]
          exact mul_le_mul_of_nonneg_left hg_sixth (sq_nonneg _)
      _ = (‖solenoidalToL2CLM v‖ * ‖v‖ ^ 3) ^ 2 := by ring
  have hpow4 : solenoidalL4Norm v ^ 4 ≤
      ((8 / 9 : ℝ) ^ (1 / 4 : ℝ) * Cp ^ (1 / 4 : ℝ) * ‖v‖) ^ 4 := by
    have hrhs : ((8 / 9 : ℝ) ^ (1 / 4 : ℝ) * Cp ^ (1 / 4 : ℝ) * ‖v‖) ^ 4 =
        (8 / 9 : ℝ) * Cp * ‖v‖ ^ 4 := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 8 / 9),
        ← Real.rpow_mul_natCast hCp, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num,
        Real.rpow_one, Real.rpow_one]
    rw [solenoidalL4Norm_pow_four, hrhs]
    calc ∑ i : Fin 3, (eLpNorm (W1p.value ((v.1.toSobolev i) : W1p volume Ω 2)) 4
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 4
        ≤ ∑ i : Fin 3, (8 / 9 : ℝ) * a i * g i ^ 3 :=
          Finset.sum_le_sum fun i _ ↦ (norm_w1p0_L4_pow_four_le_eight_ninths (v.1.toSobolev i)).2
      _ = (8 / 9 : ℝ) * ∑ i : Fin 3, a i * g i ^ 3 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (8 / 9 : ℝ) * (‖solenoidalToL2CLM v‖ * ‖v‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_ag (by norm_num)
      _ ≤ (8 / 9 : ℝ) * ((Cp * ‖v‖) * ‖v‖ ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpoin (pow_nonneg (norm_nonneg v) 3)) (by norm_num)
      _ = (8 / 9 : ℝ) * Cp * ‖v‖ ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4

private theorem holderTriple_4_4_2 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

private theorem holderTriple_2_2_1 : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by rw [inv_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private theorem abs_integral_mul_mul_L4_L2_L4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 2 μ) (hh : MemLp h 4 μ) :
    |∫ x, f x * g x * h x ∂μ| ≤
      (eLpNorm f 4 μ).toReal * (eLpNorm g 2 μ).toReal * (eLpNorm h 4 μ).toReal := by
  have := holderTriple_4_4_2; have := holderTriple_2_2_1
  have hfh : MemLp (f * h) 2 μ := hf.mul hh
  have hfgh : MemLp ((f * h) * g) 1 μ := hfh.mul hg
  have hint : Integrable (fun x ↦ f x * h x * g x) μ := memLp_one_iff_integrable.mp hfgh
  have hcongr : (∫ x, f x * g x * h x ∂μ) = ∫ x, f x * h x * g x ∂μ :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  rw [hcongr]
  have h1 : |∫ x, f x * h x * g x ∂μ| ≤ (eLpNorm ((f * h) * g) 1 μ).toReal :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq <| by
      rw [eLpNorm_one_eq_lintegral_eNorm hfgh.aestronglyMeasurable]
      change ∫ x, ‖f x * h x * g x‖ ∂μ = (∫⁻ x, ‖f x * h x * g x‖ₑ ∂μ).toReal
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h2 := (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    hfh.aestronglyMeasurable hg.aestronglyMeasurable).trans
    (mul_le_mul_left (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      hf.aestronglyMeasurable hh.aestronglyMeasurable) _)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    hf.eLpNorm_ne_top hh.eLpNorm_ne_top) hg.eLpNorm_ne_top) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  exact (h1.trans hreal).trans_eq (by ring)

/-- **Sharp `√3` trilinear convective `L⁴`--`H¹₀`--`L⁴` estimate**: for `v, u, uTilde ∈ V(Ω)`,
`|(v · ∇u, uTilde)| ≤ √3 * ‖v‖_{L⁴(Ω)} * ‖u‖_{V} * ‖uTilde‖_{L⁴(Ω)}`. -/
theorem abs_convective_le_sqrt_three_mul_L4 (v u uTilde : SolenoidalSpace Ω) :
    |sobolevConvectiveForm hΩ.out (by decide) le_rfl
        v.1.toSobolev u.1.toSobolev uTilde.1.toSobolev| ≤
      Real.sqrt 3 * solenoidalL4Norm v * ‖u‖ * solenoidalL4Norm uTilde := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let V : Fin 3 → ℝ := fun i ↦
    (eLpNorm (W1p.value ((v.1.toSobolev i) : W1p volume Ω 2)) 4 μ).toReal
  let W : Fin 3 → ℝ := fun j ↦
    (eLpNorm (W1p.value ((uTilde.1.toSobolev j) : W1p volume Ω 2)) 4 μ).toReal
  let D : Fin 3 → Fin 3 → ℝ := fun i j ↦
    ‖w1pPartialDerivL i ((u.1.toSobolev j) : W1p volume Ω 2)‖
  have hterm (i j : Fin 3) :
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value ((v.1.toSobolev i) : W1p volume Ω 2) x *
          w1pPartialDerivL i ((u.1.toSobolev j) : W1p volume Ω 2) x *
          W1p.value ((uTilde.1.toSobolev j) : W1p volume Ω 2) x| ≤
        V i * D i j * W j := by
    have h := abs_integral_mul_mul_L4_L2_L4
      (norm_w1p0_L4_pow_four_le_eight_ninths (v.1.toSobolev i)).1
      (Lp.memLp (w1pPartialDerivL i ((u.1.toSobolev j) : W1p volume Ω 2)))
      (norm_w1p0_L4_pow_four_le_eight_ninths (uTilde.1.toSobolev j)).1
    simpa only [V, W, D, μ, ← Lp.norm_def] using h
  have hsum1 : |sobolevConvectiveForm hΩ.out (by decide) le_rfl
      v.1.toSobolev u.1.toSobolev uTilde.1.toSobolev| ≤
      ∑ p : Fin 3 × Fin 3, (V p.1 * W p.2) * D p.1 p.2 := by
    rw [sobolevConvectiveForm_apply]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq ?_
    rw [← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hD_sq : ∑ p : Fin 3 × Fin 3, D p.1 p.2 ^ 2 = ‖u‖ ^ 2 := by
    rw [← Submodule.norm_coe, DirichletH10Vec.norm_eq, PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.norm_sq_eq_of_L2, sobolevH10VecGradL_apply]
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  have hV_sq : (∑ i : Fin 3, V i ^ 2) ^ 2 ≤ 3 * solenoidalL4Norm v ^ 4 := by
    rw [solenoidalL4Norm_pow_four]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ))
      (fun i : Fin 3 ↦ V i ^ 2)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat, ← pow_mul] using hcs
  have hW_sq : (∑ j : Fin 3, W j ^ 2) ^ 2 ≤ 3 * solenoidalL4Norm uTilde ^ 4 := by
    rw [solenoidalL4Norm_pow_four]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ))
      (fun j : Fin 3 ↦ W j ^ 2)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat, ← pow_mul] using hcs
  have hVW_prod : (∑ i : Fin 3, V i ^ 2) * (∑ j : Fin 3, W j ^ 2) ≤
      3 * solenoidalL4Norm v ^ 2 * solenoidalL4Norm uTilde ^ 2 := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    calc ((∑ i : Fin 3, V i ^ 2) * ∑ j : Fin 3, W j ^ 2) ^ 2
        = (∑ i : Fin 3, V i ^ 2) ^ 2 * (∑ j : Fin 3, W j ^ 2) ^ 2 := mul_pow _ _ 2
      _ ≤ (3 * solenoidalL4Norm v ^ 4) * (3 * solenoidalL4Norm uTilde ^ 4) :=
          mul_le_mul hV_sq hW_sq (sq_nonneg _) (by positivity)
      _ = (3 * solenoidalL4Norm v ^ 2 * solenoidalL4Norm uTilde ^ 2) ^ 2 := by ring
  have hVW_sum : ∑ p : Fin 3 × Fin 3, (V p.1 * W p.2) ^ 2 =
      (∑ i : Fin 3, V i ^ 2) * ∑ j : Fin 3, W j ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_pow (V i) (W j) 2
  refine hsum1.trans (le_of_sq_le_sq ?_
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (solenoidalL4Norm_nonneg v))
      (norm_nonneg u)) (solenoidalL4Norm_nonneg uTilde)))
  calc (∑ p : Fin 3 × Fin 3, (V p.1 * W p.2) * D p.1 p.2) ^ 2
      ≤ (∑ p : Fin 3 × Fin 3, (V p.1 * W p.2) ^ 2) * ∑ p : Fin 3 × Fin 3, D p.1 p.2 ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin 3 × Fin 3 ↦ V p.1 * W p.2) (fun p : Fin 3 × Fin 3 ↦ D p.1 p.2)
    _ = ((∑ i : Fin 3, V i ^ 2) * ∑ j : Fin 3, W j ^ 2) * ‖u‖ ^ 2 := by rw [hVW_sum, hD_sq]
    _ ≤ (3 * solenoidalL4Norm v ^ 2 * solenoidalL4Norm uTilde ^ 2) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hVW_prod (sq_nonneg _)
    _ = (Real.sqrt 3 * solenoidalL4Norm v * ‖u‖ * solenoidalL4Norm uTilde) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

end SolenoidalPlum

end PlumInequality

/-! ### Section 2: Nonlinear Navier–Stokes Operators, Fréchet Derivative, and Lipschitz Bound `G` -/

section NonlinearOperators

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instNLOpsSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instNLOpsSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instNLOpsSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

private theorem exists_convective_grad_bound :
    ∃ M ≥ 0, ∀ w u v : SolenoidalSpace Ω,
      |sobolevConvectiveForm hΩ.out (by decide) le_rfl
        w.1.toSobolev u.1.toSobolev v.1.toSobolev| ≤ M * ‖w‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨Cp, hCp, hpoin⟩ := exists_poincare_velocityH10 (d := 3) (Ω := Ω) hΩ.out
  set C4 : ℝ := (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * Cp ^ (1 / 4 : ℝ)
  have hC4_nn : 0 ≤ C4 := by dsimp [C4]; positivity
  have hL4 (v : SolenoidalSpace Ω) : solenoidalL4Norm v ≤ C4 * ‖v‖ := by
    refine solenoidalL4Norm_le_plum hCp.le ?_
    have hp := hpoin v.1.toSobolev
    rwa [formNorm_velocityL2Form_eq, formNorm_velocityGradForm_eq,
      ← solenoidalToL2CLM_apply, ← DirichletH10Vec.norm_eq, Submodule.norm_coe] at hp
  refine ⟨Real.sqrt 3 * C4 ^ 2, by positivity, fun w u v ↦ ?_⟩
  calc |sobolevConvectiveForm hΩ.out (by decide) le_rfl
          w.1.toSobolev u.1.toSobolev v.1.toSobolev|
      ≤ Real.sqrt 3 * solenoidalL4Norm w * ‖u‖ * solenoidalL4Norm v :=
        abs_convective_le_sqrt_three_mul_L4 w u v
    _ ≤ Real.sqrt 3 * (C4 * ‖w‖) * ‖u‖ * (C4 * ‖v‖) := by
        have h1 : Real.sqrt 3 * solenoidalL4Norm w * ‖u‖ ≤
            Real.sqrt 3 * (C4 * ‖w‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL4 w) (Real.sqrt_nonneg _)) (norm_nonneg u)
        exact mul_le_mul h1 (hL4 v) (solenoidalL4Norm_nonneg v) (by positivity)
    _ = Real.sqrt 3 * C4 ^ 2 * ‖w‖ * ‖u‖ * ‖v‖ := by ring

private def convectiveBilinInnerCLM (w u : SolenoidalSpace Ω) :
    StrongDual ℝ (SolenoidalSpace Ω) :=
  LinearMap.mkContinuous
    { toFun := fun v : SolenoidalSpace Ω ↦
        sobolevConvectiveForm hΩ.out (by decide) le_rfl
          w.1.toSobolev u.1.toSobolev v.1.toSobolev
      map_add' := fun v₁ v₂ ↦ by simp only [Submodule.coe_add, DirichletH10Vec.toSobolev_add,
        map_add]
      map_smul' := fun c v ↦ by simp only [Submodule.coe_smul, DirichletH10Vec.toSobolev_smul,
        map_smul, RingHom.id_apply] }
    ((exists_convective_grad_bound (Ω := Ω)).choose * ‖w‖ * ‖u‖)
    fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs]
      exact (exists_convective_grad_bound (Ω := Ω)).choose_spec.2 w u v

/-- Continuous bilinear convective operator `B : V(Ω) →L[ℝ] V(Ω) →L[ℝ] V(Ω)*` satisfying
`⟨B(w, u), v⟩ = ((w · ∇) u, v)`. -/
def convectiveBilinOp :
    SolenoidalSpace Ω →L[ℝ] SolenoidalSpace Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω) :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun u ↦ convectiveBilinInnerCLM w u
          map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
            simp only [convectiveBilinInnerCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
              AddHom.coe_mk, add_apply, Submodule.coe_add, DirichletH10Vec.toSobolev_add, map_add,
              LinearMap.add_apply]
          map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
            simp only [convectiveBilinInnerCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply, smul_apply, Submodule.coe_smul,
              DirichletH10Vec.toSobolev_smul, map_smul, LinearMap.smul_apply] }
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_apply,
          convectiveBilinInnerCLM, LinearMap.mkContinuous_apply, Submodule.coe_add,
          DirichletH10Vec.toSobolev_add, map_add]
      map_smul' := fun c w ↦ LinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, convectiveBilinInnerCLM, LinearMap.mkContinuous_apply,
          Submodule.coe_smul, DirichletH10Vec.toSobolev_smul, map_smul] }
    (exists_convective_grad_bound (Ω := Ω)).choose
    fun w u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (exists_convective_grad_bound (Ω := Ω)).choose_spec.1
          (norm_nonneg w)) (norm_nonneg u))
        fun v ↦ by
          simp only [convectiveBilinInnerCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
            AddHom.coe_mk, Real.norm_eq_abs]
          exact (exists_convective_grad_bound (Ω := Ω)).choose_spec.2 w u v

/-- Evaluation formula unfolding `convectiveBilinOp` to `sobolevConvectiveForm`. -/
theorem convectiveBilinOp_def (w u v : SolenoidalSpace Ω) :
    convectiveBilinOp w u v =
      sobolevConvectiveForm hΩ.out (by decide) le_rfl
        w.1.toSobolev u.1.toSobolev v.1.toSobolev := by rfl

/-- Evaluation formula for `convectiveBilinOp`. -/
theorem convectiveBilinOp_apply (w u v : SolenoidalSpace Ω) :
    convectiveBilinOp w u v =
      sobolevConvectiveForm hΩ.out (by decide) le_rfl
        w.1.toSobolev u.1.toSobolev v.1.toSobolev := by rfl

/-- Skew-symmetry `((w · ∇) u, v) = -((w · ∇) v, u)` on `SolenoidalSpace Ω`. -/
theorem convectiveBilinOp_skew (w u v : SolenoidalSpace Ω) :
    convectiveBilinOp w u v = -convectiveBilinOp w v u := by
  have hw : w.1.toSobolev ∈ solenoidalH10Submodule Ω :=
    (mem_solenoidalSpace_iff_mem_solenoidalH10Submodule w.1).mp w.2
  rw [convectiveBilinOp_apply, convectiveBilinOp_apply,
    ← temamTrilinearForm_eq_convective_of_mem_solenoidal hΩ.out (by decide) le_rfl hw,
    ← temamTrilinearForm_eq_convective_of_mem_solenoidal hΩ.out (by decide) le_rfl hw]
  exact temamTrilinearForm_skew hΩ.out (by decide) le_rfl
    w.1.toSobolev u.1.toSobolev v.1.toSobolev

/-- Vanishing diagonal identity `((w · ∇) u, u) = 0` on `SolenoidalSpace Ω`. -/
@[simp, grind =]
theorem convectiveBilinOp_self_eq_zero (w u : SolenoidalSpace Ω) :
    convectiveBilinOp w u u = 0 := by
  linarith [convectiveBilinOp_skew w u u]

/-- Nonlinear operator `𝒩[u] = f - (u · ∇) u : V(Ω) → V(Ω)*` for a body force `f ∈ (L²(Ω))³`. -/
def nsNonlinearOp (f : L2Vec3 Ω) (u : SolenoidalSpace Ω) : StrongDual ℝ (SolenoidalSpace Ω) :=
  l2ToSolenoidalDualCLM f - convectiveBilinOp u u

/-- Unfolding formula for `nsNonlinearOp`. -/
theorem nsNonlinearOp_def (f : L2Vec3 Ω) (u : SolenoidalSpace Ω) :
    nsNonlinearOp f u = l2ToSolenoidalDualCLM f - convectiveBilinOp u u := by rfl

@[simp, grind =]
theorem nsNonlinearOp_apply (f : L2Vec3 Ω) (u v : SolenoidalSpace Ω) :
    nsNonlinearOp f u v = ⟪f, solenoidalToL2CLM v⟫_ℝ - convectiveBilinOp u u v := by
  simp [nsNonlinearOp_def]

/-- Stationary Navier--Stokes variational operator `ℱ[u] = 𝒜[u] - 𝒩[u] : V(Ω) → V(Ω)*`,
satisfying `⟨ℱ[u], v⟩ = ε (∇u, ∇v) + ((u · ∇) u, v) - (f, v)`. -/
def nsOperator (ε : ℝ) (f : L2Vec3 Ω) (u : SolenoidalSpace Ω) :
    StrongDual ℝ (SolenoidalSpace Ω) :=
  stokesLinearOp ε u - nsNonlinearOp f u

/-- Unfolding formula for `nsOperator`. -/
theorem nsOperator_def (ε : ℝ) (f : L2Vec3 Ω) (u : SolenoidalSpace Ω) :
    nsOperator ε f u = stokesLinearOp ε u - nsNonlinearOp f u := by rfl

@[simp, grind =]
theorem nsOperator_apply (ε : ℝ) (f : L2Vec3 Ω) (u v : SolenoidalSpace Ω) :
    nsOperator ε f u v =
      ε * ⟪u, v⟫_ℝ + convectiveBilinOp u u v - ⟪f, solenoidalToL2CLM v⟫_ℝ := by
  rw [nsOperator_def, sub_apply, stokesLinearOp_apply, nsNonlinearOp_apply]
  ring

private def convectiveBilinOpFlip :
    SolenoidalSpace Ω →L[ℝ] SolenoidalSpace Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω) :=
  ContinuousLinearMap.flip (convectiveBilinOp (Ω := Ω))

/-- Fréchet derivative `𝒩'[uHat] : V(Ω) →L[ℝ] V(Ω)*` of `nsNonlinearOp`, sending `u` to
`-(B(uHat, u) + B(u, uHat))`. -/
def nsNonlinearDerivOp (uHat : SolenoidalSpace Ω) :
    SolenoidalSpace Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω) :=
  -(convectiveBilinOp uHat + convectiveBilinOpFlip uHat)

/-- Unfolding formula for `nsNonlinearDerivOp`. -/
theorem nsNonlinearDerivOp_def (uHat : SolenoidalSpace Ω) :
    nsNonlinearDerivOp uHat =
      -(convectiveBilinOp uHat +
        (ContinuousLinearMap.flip (convectiveBilinOp (Ω := Ω)) :
          SolenoidalSpace Ω →L[ℝ] SolenoidalSpace Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω))
          uHat) := by rfl

@[simp, grind =]
theorem nsNonlinearDerivOp_apply (uHat u : SolenoidalSpace Ω) :
    nsNonlinearDerivOp uHat u = -(convectiveBilinOp uHat u + convectiveBilinOp u uHat) := by rfl

/-- Pointwise pairing formula for `nsNonlinearDerivOp`. -/
theorem nsNonlinearDerivOp_apply_apply (uHat u v : SolenoidalSpace Ω) :
    nsNonlinearDerivOp uHat u v =
      -(convectiveBilinOp uHat u v + convectiveBilinOp u uHat v) := by
  rw [nsNonlinearDerivOp_apply, neg_apply, add_apply]

/-- Linearized Navier--Stokes operator `ℱ'[uHat] = 𝒜 - 𝒩'[uHat] : V(Ω) →L[ℝ] V(Ω)*` at
`uHat ∈ V(Ω)`. -/
def nsLinearizedOp (ε : ℝ) (uHat : SolenoidalSpace Ω) :
    SolenoidalSpace Ω →L[ℝ] StrongDual ℝ (SolenoidalSpace Ω) :=
  stokesLinearOp ε - nsNonlinearDerivOp uHat

/-- Unfolding formula for `nsLinearizedOp`. -/
theorem nsLinearizedOp_def (ε : ℝ) (uHat : SolenoidalSpace Ω) :
    nsLinearizedOp ε uHat = stokesLinearOp ε - nsNonlinearDerivOp uHat := by rfl

/-- Evaluation formula for `nsLinearizedOp` on a perturbation `u ∈ V(Ω)`. -/
theorem nsLinearizedOp_apply (ε : ℝ) (uHat u : SolenoidalSpace Ω) :
    nsLinearizedOp ε uHat u =
      stokesLinearOp ε u + convectiveBilinOp uHat u + convectiveBilinOp u uHat := by
  rw [nsLinearizedOp_def, sub_apply, nsNonlinearDerivOp_apply, sub_neg_eq_add, add_assoc]

@[simp, grind =]
theorem nsLinearizedOp_apply_apply (ε : ℝ) (uHat u v : SolenoidalSpace Ω) :
    nsLinearizedOp ε uHat u v =
      ε * ⟪u, v⟫_ℝ + convectiveBilinOp uHat u v + convectiveBilinOp u uHat v := by
  rw [nsLinearizedOp_apply, add_apply, add_apply, stokesLinearOp_apply]

/-- `nsNonlinearOp f` has Fréchet derivative `nsNonlinearDerivOp uHat` at every `uHat ∈ V(Ω)`. -/
theorem hasFDerivAt_nsNonlinearOp (f : L2Vec3 Ω) (uHat : SolenoidalSpace Ω) :
    HasFDerivAt (nsNonlinearOp f) (nsNonlinearDerivOp uHat) uHat := by
  have hdiag : HasFDerivAt (fun u : SolenoidalSpace Ω ↦ convectiveBilinOp u u)
      (convectiveBilinOp uHat + convectiveBilinOpFlip uHat) uHat := by
    have hcomp := ((convectiveBilinOp (Ω := Ω)).hasFDerivAt (x := uHat)).clm_apply
      (hasFDerivAt_id uHat)
    refine hcomp.congr_fderiv ?_
    ext u v
    rfl
  have hsub := (hasFDerivAt_const (l2ToSolenoidalDualCLM f) uHat).sub hdiag
  exact hsub.congr_fderiv (zero_sub _)

/-- `nsOperator ε f` has Fréchet derivative `nsLinearizedOp ε uHat` at every `uHat ∈ V(Ω)`. -/
theorem hasFDerivAt_nsOperator (ε : ℝ) (f : L2Vec3 Ω) (uHat : SolenoidalSpace Ω) :
    HasFDerivAt (nsOperator ε f) (nsLinearizedOp ε uHat) uHat :=
  ((stokesLinearOp (Ω := Ω) ε).hasFDerivAt).sub (hasFDerivAt_nsNonlinearOp f uHat)

/-- Global Fréchet differentiability of `nsOperator ε f : V(Ω) → V(Ω)*`. -/
theorem differentiable_nsOperator (ε : ℝ) (f : L2Vec3 Ω) :
    Differentiable ℝ (nsOperator ε f) :=
  fun uHat ↦ (hasFDerivAt_nsOperator ε f uHat).differentiableAt

@[simp, grind =]
theorem fderiv_nsOperator (ε : ℝ) (f : L2Vec3 Ω) (uHat : SolenoidalSpace Ω) :
    fderiv ℝ (nsOperator ε f) uHat = nsLinearizedOp ε uHat :=
  (hasFDerivAt_nsOperator ε f uHat).fderiv

/-- **Lipschitz continuity of the Fréchet derivative `ℱ'`**: if `‖u‖_{L⁴(Ω)} ≤ C_{4,P} ‖u‖_{V}`
(`0 ≤ C_{4,P}`) for all `u ∈ V(Ω)`, then for all `v, w ∈ V(Ω)`,
`‖ℱ'[v] - ℱ'[w]‖_{V → V*} ≤ 2 √3 C_{4,P}² ‖v - w‖_{V}`. -/
theorem norm_nsLinearizedOp_sub_le (ε : ℝ) {C4P : ℝ} (hC4P : 0 ≤ C4P)
    (hL4 : ∀ u : SolenoidalSpace Ω, solenoidalL4Norm u ≤ C4P * ‖u‖)
    (v w : SolenoidalSpace Ω) :
    ‖nsLinearizedOp ε v - nsLinearizedOp ε w‖ ≤
      2 * Real.sqrt 3 * C4P ^ 2 * ‖v - w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun uTilde ↦ ?_
  rw [Real.norm_eq_abs, sub_apply, sub_apply, nsLinearizedOp_apply_apply,
    nsLinearizedOp_apply_apply]
  have hdiff : ε * ⟪u, uTilde⟫_ℝ + convectiveBilinOp v u uTilde + convectiveBilinOp u v uTilde -
      (ε * ⟪u, uTilde⟫_ℝ + convectiveBilinOp w u uTilde + convectiveBilinOp u w uTilde) =
      convectiveBilinOp (v - w) u uTilde + convectiveBilinOp u (v - w) uTilde := by
    have h1 : convectiveBilinOp (v - w) u uTilde =
        convectiveBilinOp v u uTilde - convectiveBilinOp w u uTilde := by
      rw [map_sub, sub_apply, sub_apply]
    have h2 : convectiveBilinOp u (v - w) uTilde =
        convectiveBilinOp u v uTilde - convectiveBilinOp u w uTilde := by
      rw [map_sub, sub_apply]
    linarith
  rw [hdiff]
  have hb1 : |convectiveBilinOp (v - w) u uTilde| ≤
      Real.sqrt 3 * C4P ^ 2 * ‖v - w‖ * ‖u‖ * ‖uTilde‖ := by
    calc |convectiveBilinOp (v - w) u uTilde|
        ≤ Real.sqrt 3 * solenoidalL4Norm (v - w) * ‖u‖ * solenoidalL4Norm uTilde :=
          abs_convective_le_sqrt_three_mul_L4 (v - w) u uTilde
      _ ≤ Real.sqrt 3 * (C4P * ‖v - w‖) * ‖u‖ * (C4P * ‖uTilde‖) := by
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL4 (v - w)) (Real.sqrt_nonneg 3)) (norm_nonneg u)
          exact mul_le_mul h (hL4 uTilde) (solenoidalL4Norm_nonneg uTilde) (by positivity)
      _ = Real.sqrt 3 * C4P ^ 2 * ‖v - w‖ * ‖u‖ * ‖uTilde‖ := by ring
  have hb2 : |convectiveBilinOp u (v - w) uTilde| ≤
      Real.sqrt 3 * C4P ^ 2 * ‖v - w‖ * ‖u‖ * ‖uTilde‖ := by
    calc |convectiveBilinOp u (v - w) uTilde|
        ≤ Real.sqrt 3 * solenoidalL4Norm u * ‖v - w‖ * solenoidalL4Norm uTilde :=
          abs_convective_le_sqrt_three_mul_L4 u (v - w) uTilde
      _ ≤ Real.sqrt 3 * (C4P * ‖u‖) * ‖v - w‖ * (C4P * ‖uTilde‖) := by
          have h := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL4 u) (Real.sqrt_nonneg 3)) (norm_nonneg (v - w))
          exact mul_le_mul h (hL4 uTilde) (solenoidalL4Norm_nonneg uTilde) (by positivity)
      _ = Real.sqrt 3 * C4P ^ 2 * ‖v - w‖ * ‖u‖ * ‖uTilde‖ := by ring
  exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-- Explicit spectral Lipschitz constant `G = (4 √6 / 3) (1 / λ₁)^{1/4}` from Section 4.4. -/
def plumSpectralLipConst (lam1 : ℝ) : ℝ :=
  (4 * Real.sqrt 6 / 3) * (1 / lam1) ^ (1 / 4 : ℝ)

/-- Unfolding formula for `plumSpectralLipConst`. -/
theorem plumSpectralLipConst_def (lam1 : ℝ) :
    plumSpectralLipConst lam1 = (4 * Real.sqrt 6 / 3) * (1 / lam1) ^ (1 / 4 : ℝ) := by
  unfold plumSpectralLipConst; rfl

/-- Positivity of `plumSpectralLipConst lam1` when `0 < lam1`. -/
theorem plumSpectralLipConst_pos {lam1 : ℝ} (hlam : 0 < lam1) :
    0 < plumSpectralLipConst lam1 := by
  rw [plumSpectralLipConst_def]
  positivity

private theorem two_mul_sqrt_three_mul_eight_ninths_sqrt :
    2 * Real.sqrt 3 * ((8 / 9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 4 * Real.sqrt 6 / 3 := by
  have h89 : ((8 / 9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (8 / 9 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 8 / 9)]
    norm_num
  have hsqrt89 : Real.sqrt (8 / 9 : ℝ) = 2 * Real.sqrt 2 / 3 := by
    rw [Real.sqrt_div (by norm_num),
      show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h89, hsqrt89]
  calc 2 * Real.sqrt 3 * (2 * Real.sqrt 2 / 3)
      = 4 * (Real.sqrt 3 * Real.sqrt 2) / 3 := by ring
    _ = 4 * Real.sqrt 6 / 3 := by rw [hsqrt32]

/-- **Explicit Lipschitz bound `G = (4 √6 / 3) (1 / λ₁)^{1/4}`**:
when `0 < lam1` satisfies `lam1 * ‖v‖_{L²(Ω)}² ≤ ‖v‖_{V}²` for all `v ∈ V(Ω)`, we have
`‖ℱ'[v] - ℱ'[w]‖_{V → V*} ≤ plumSpectralLipConst lam1 * ‖v - w‖_{V}`. -/
theorem norm_nsLinearizedOp_sub_le_of_stokes_eig (ε : ℝ) {lam1 : ℝ} (hlam : 0 < lam1)
    (heig : ∀ u : SolenoidalSpace Ω, lam1 * ‖solenoidalToL2CLM u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (v w : SolenoidalSpace Ω) :
    ‖nsLinearizedOp ε v - nsLinearizedOp ε w‖ ≤
      plumSpectralLipConst lam1 * ‖v - w‖ := by
  set Cp : ℝ := (1 / lam1) ^ (1 / 2 : ℝ)
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hpoin : ∀ u : SolenoidalSpace Ω, ‖solenoidalToL2CLM u‖ ≤ Cp * ‖u‖ := fun u ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hCp_sq : Cp ^ 2 = 1 / lam1 := by
      dsimp [Cp]
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 / lam1),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [mul_pow, hCp_sq, one_div_mul_eq_div, le_div_iff₀' hlam]
    exact heig u
  set C4P : ℝ := (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * (1 / lam1) ^ (1 / 8 : ℝ)
  have hC4P : 0 ≤ C4P := by dsimp [C4P]; positivity
  have hC4P_eq : C4P = (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * Cp ^ (1 / 4 : ℝ) := by
    dsimp [C4P, Cp]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / lam1)]
    norm_num
  have hL4 : ∀ u : SolenoidalSpace Ω, solenoidalL4Norm u ≤ C4P * ‖u‖ := fun u ↦ by
    rw [hC4P_eq]
    exact solenoidalL4Norm_le_plum hCp (hpoin u)
  have hlip := norm_nsLinearizedOp_sub_le ε hC4P hL4 v w
  have hG_eq : 2 * Real.sqrt 3 * C4P ^ 2 = plumSpectralLipConst lam1 := by
    dsimp [C4P]
    rw [mul_pow, ← mul_assoc, two_mul_sqrt_three_mul_eight_ninths_sqrt,
      ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 / lam1),
      show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num, plumSpectralLipConst_def]
  rwa [hG_eq] at hlip

end NonlinearOperators

/-! ### Section 3: Girault--Raviart Stationary Existence and Uniqueness -/

section GiraultRaviart

/-- Operator norm constant `N = ‖convectiveBilinOp‖` of the convective trilinear form on
`SolenoidalSpace Ω`. -/
def convectiveNormConst (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))] : ℝ :=
  ‖convectiveBilinOp (Ω := Ω)‖

section Theorem1

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instGRSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instGRSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instGRSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

/-- Unfolding formula for `convectiveNormConst`. -/
theorem convectiveNormConst_def :
    convectiveNormConst Ω = ‖convectiveBilinOp (Ω := Ω)‖ := by rfl

/-- Nonnegativity of `convectiveNormConst Ω`. -/
theorem convectiveNormConst_nonneg : 0 ≤ convectiveNormConst Ω := by
  rw [convectiveNormConst_def]; exact norm_nonneg (convectiveBilinOp (Ω := Ω))

/-- Trilinear operator-norm bound `|((w · ∇) u, v)| ≤ N ‖w‖_{V} ‖u‖_{V} ‖v‖_{V}`. -/
theorem abs_convectiveBilinOp_le (w u v : SolenoidalSpace Ω) :
    |convectiveBilinOp w u v| ≤ convectiveNormConst Ω * ‖w‖ * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs, convectiveNormConst_def]
  calc ‖convectiveBilinOp w u v‖
      ≤ ‖convectiveBilinOp w u‖ * ‖v‖ := (convectiveBilinOp w u).le_opNorm v
    _ ≤ (‖convectiveBilinOp w‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((convectiveBilinOp w).le_opNorm u) (norm_nonneg v)
    _ ≤ (‖convectiveBilinOp (Ω := Ω)‖ * ‖w‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((convectiveBilinOp (Ω := Ω)).le_opNorm w) (norm_nonneg u))
          (norm_nonneg v)
    _ = ‖convectiveBilinOp (Ω := Ω)‖ * ‖w‖ * ‖u‖ * ‖v‖ := by ring

/-- Upper bound `N ≤ G / 2` relating the convective norm constant to `plumSpectralLipConst lam1`
(Section 5.3, Remark 10, line 1038). -/
theorem convectiveNormConst_le_half_plumSpectralLipConst {lam1 : ℝ} (hlam : 0 < lam1)
    (heig : ∀ u : SolenoidalSpace Ω, lam1 * ‖solenoidalToL2CLM u‖ ^ 2 ≤ ‖u‖ ^ 2) :
    convectiveNormConst Ω ≤ plumSpectralLipConst lam1 / 2 := by
  set Cp : ℝ := (1 / lam1) ^ (1 / 2 : ℝ)
  have hCp : 0 ≤ Cp := by dsimp [Cp]; positivity
  have hpoin : ∀ u : SolenoidalSpace Ω, ‖solenoidalToL2CLM u‖ ≤ Cp * ‖u‖ := fun u ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hCp_sq : Cp ^ 2 = 1 / lam1 := by
      dsimp [Cp]
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 / lam1),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [mul_pow, hCp_sq, one_div_mul_eq_div, le_div_iff₀' hlam]
    exact heig u
  set C4P : ℝ := (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * (1 / lam1) ^ (1 / 8 : ℝ)
  have hC4P : 0 ≤ C4P := by dsimp [C4P]; positivity
  have hL4 : ∀ u : SolenoidalSpace Ω, solenoidalL4Norm u ≤ C4P * ‖u‖ := fun u ↦ by
    have hC4P_eq : C4P = (8 / 9 : ℝ) ^ (1 / 4 : ℝ) * Cp ^ (1 / 4 : ℝ) := by
      dsimp [C4P, Cp]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / lam1)]
      norm_num
    rw [hC4P_eq]
    exact solenoidalL4Norm_le_plum hCp (hpoin u)
  have hG_half : Real.sqrt 3 * C4P ^ 2 = plumSpectralLipConst lam1 / 2 := by
    dsimp [C4P]
    rw [mul_pow, ← mul_assoc,
      show Real.sqrt 3 * ((8 / 9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        (2 * Real.sqrt 3 * ((8 / 9 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) / 2 by ring,
      two_mul_sqrt_three_mul_eight_ninths_sqrt,
      ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 / lam1),
      show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num, plumSpectralLipConst_def]
    ring
  rw [convectiveNormConst_def]
  have hnn : 0 ≤ plumSpectralLipConst lam1 / 2 := by linarith [plumSpectralLipConst_pos hlam]
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnn (norm_nonneg w)) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hnn (norm_nonneg w)) (norm_nonneg u)) fun v ↦ ?_
  rw [Real.norm_eq_abs, convectiveBilinOp_apply]
  calc |sobolevConvectiveForm hΩ.out (by decide) le_rfl
          w.1.toSobolev u.1.toSobolev v.1.toSobolev|
      ≤ Real.sqrt 3 * solenoidalL4Norm w * ‖u‖ * solenoidalL4Norm v :=
        abs_convective_le_sqrt_three_mul_L4 w u v
    _ ≤ Real.sqrt 3 * (C4P * ‖w‖) * ‖u‖ * (C4P * ‖v‖) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hL4 w) (Real.sqrt_nonneg 3)) (norm_nonneg u)
        exact mul_le_mul h1 (hL4 v) (solenoidalL4Norm_nonneg v) (by positivity)
    _ = (Real.sqrt 3 * C4P ^ 2) * ‖w‖ * ‖u‖ * ‖v‖ := by ring
    _ = plumSpectralLipConst lam1 / 2 * ‖w‖ * ‖u‖ * ‖v‖ := by rw [hG_half]

/-- Rayleigh-quotient supremum characterization of `convectiveNormConst Ω` when `V(Ω)` is
nontrivial:
`N = sup_{u, v, w ∈ V \ {0}} ((w · ∇) u, v) / (‖u‖_{V} ‖v‖_{V} ‖w‖_{V})`. -/
theorem convectiveNormConst_eq_sSup (hV : Nontrivial (SolenoidalSpace Ω)) :
    convectiveNormConst Ω =
      sSup {r : ℝ | ∃ u v w : SolenoidalSpace Ω,
        u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ r = convectiveBilinOp w u v / (‖u‖ * ‖v‖ * ‖w‖)} := by
  set S := {r : ℝ | ∃ u v w : SolenoidalSpace Ω,
    u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ r = convectiveBilinOp w u v / (‖u‖ * ‖v‖ * ‖w‖)}
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : SolenoidalSpace Ω)
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨u₀, u₀, u₀, hu₀, hu₀, hu₀, by rw [convectiveBilinOp_self_eq_zero, zero_div]⟩
  have hupper : ∀ r ∈ S, r ≤ convectiveNormConst Ω := by
    rintro r ⟨u, v, w, hu, hv, hw, rfl⟩
    have hden : 0 < ‖u‖ * ‖v‖ * ‖w‖ :=
      mul_pos (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)) (norm_pos_iff.mpr hw)
    rw [div_le_iff₀ hden]
    exact (le_abs_self _).trans ((abs_convectiveBilinOp_le w u v).trans_eq (by ring))
  have hbdd : BddAbove S := ⟨convectiveNormConst Ω, hupper⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0_mem⟩ hupper)
  have hsSup_nn : 0 ≤ sSup S := le_csSup hbdd h0_mem
  rw [convectiveNormConst_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hsSup_nn fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsSup_nn (norm_nonneg w)) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hsSup_nn (norm_nonneg w)) (norm_nonneg u)) fun v ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hw : w = 0
  · subst hw; simp
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have hden : 0 < ‖u‖ * ‖v‖ * ‖w‖ :=
    mul_pos (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)) (norm_pos_iff.mpr hw)
  have habs_mem : |convectiveBilinOp w u v| / (‖u‖ * ‖v‖ * ‖w‖) ∈ S := by
    rcases le_or_gt 0 (convectiveBilinOp w u v) with hnn | hneg
    · exact ⟨u, v, w, hu, hv, hw, by rw [abs_of_nonneg hnn]⟩
    · refine ⟨u, -v, w, hu, neg_ne_zero.mpr hv, hw, ?_⟩
      rw [abs_of_neg hneg, map_neg, norm_neg]
  have hle := (div_le_iff₀ hden).mp (le_csSup hbdd habs_mem)
  exact hle.trans_eq (by ring)

/-- Dual norm `‖f‖_{V*} = ‖l2ToSolenoidalDualCLM f‖` of a body force `f ∈ (L²(Ω))³` on
`SolenoidalSpace Ω`. -/
def forcingDualNorm {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    [Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))] (f : L2Vec3 Ω) : ℝ :=
  ‖l2ToSolenoidalDualCLM f‖

/-- Unfolding formula for `forcingDualNorm`. -/
theorem forcingDualNorm_def (f : L2Vec3 Ω) :
    forcingDualNorm f = ‖l2ToSolenoidalDualCLM f‖ := by rfl

/-- Nonnegativity of `forcingDualNorm f`. -/
theorem forcingDualNorm_nonneg (f : L2Vec3 Ω) : 0 ≤ forcingDualNorm f := by
  rw [forcingDualNorm_def]; exact norm_nonneg (l2ToSolenoidalDualCLM f)

/-- Riesz isometry identity `‖f‖_{V*} = ‖Δ_s⁻¹ f‖_{V}` relating the dual forcing norm to the
Stokes solution operator `stokesInvOp`. -/
theorem forcingDualNorm_eq_norm_stokesInvOp (f : L2Vec3 Ω) :
    forcingDualNorm f = ‖stokesInvOp Ω f‖ := by
  rw [forcingDualNorm_def, stokesInvOp_def, LinearIsometryEquiv.norm_map]

/-- Rayleigh-quotient supremum characterization of `forcingDualNorm f` when `V(Ω)` is nontrivial:
`‖f‖_{V*} = sup_{v ∈ V \ {0}} (f, v) / ‖v‖_{V}`. -/
theorem forcingDualNorm_eq_sSup (hV : Nontrivial (SolenoidalSpace Ω)) (f : L2Vec3 Ω) :
    forcingDualNorm f =
      sSup {r : ℝ | ∃ v : SolenoidalSpace Ω, v ≠ 0 ∧ r = ⟪f, solenoidalToL2CLM v⟫_ℝ / ‖v‖} := by
  set S := {r : ℝ | ∃ v : SolenoidalSpace Ω, v ≠ 0 ∧ r = ⟪f, solenoidalToL2CLM v⟫_ℝ / ‖v‖}
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : SolenoidalSpace Ω)
  have hex_nn : ∃ r ∈ S, 0 ≤ r := by
    rcases le_or_gt 0 ⟪f, solenoidalToL2CLM v₀⟫_ℝ with hnn | hneg
    · exact ⟨_, ⟨v₀, hv₀, rfl⟩, div_nonneg hnn (norm_nonneg v₀)⟩
    · refine ⟨_, ⟨-v₀, neg_ne_zero.mpr hv₀, rfl⟩, ?_⟩
      rw [map_neg, inner_neg_right, norm_neg]
      exact div_nonneg (neg_nonneg.mpr hneg.le) (norm_nonneg v₀)
  obtain ⟨r₀, hr₀_mem, hr₀_nn⟩ := hex_nn
  have hupper : ∀ r ∈ S, r ≤ forcingDualNorm f := by
    rintro r ⟨v, hv, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr hv), forcingDualNorm_def, ← l2ToSolenoidalDualCLM_apply]
    exact (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using (l2ToSolenoidalDualCLM f).le_opNorm v)
  have hbdd : BddAbove S := ⟨forcingDualNorm f, hupper⟩
  refine le_antisymm ?_ (csSup_le ⟨r₀, hr₀_mem⟩ hupper)
  have hsSup_nn : 0 ≤ sSup S := hr₀_nn.trans (le_csSup hbdd hr₀_mem)
  rw [forcingDualNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hsSup_nn fun v ↦ ?_
  rw [Real.norm_eq_abs, l2ToSolenoidalDualCLM_apply]
  by_cases hv : v = 0
  · subst hv; simp
  have habs_mem : |⟪f, solenoidalToL2CLM v⟫_ℝ| / ‖v‖ ∈ S := by
    rcases le_or_gt 0 ⟪f, solenoidalToL2CLM v⟫_ℝ with hnn | hneg
    · exact ⟨v, hv, by rw [abs_of_nonneg hnn]⟩
    · refine ⟨-v, neg_ne_zero.mpr hv, ?_⟩
      rw [abs_of_neg hneg, map_neg, inner_neg_right, norm_neg]
  exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp (le_csSup hbdd habs_mem)

/-- **Girault--Raviart stationary Navier--Stokes existence and uniqueness**: on any bounded open
domain `Ω ⊆ ℝ³`, if `0 < ε` and `N * ‖f‖_{V*} / ε² < 1`, then there exists a unique solenoidal
velocity field `u ∈ V(Ω)` solving `ℱ[u] = 0`. -/
theorem girault_raviart_unique_stationary_solution
    {ε : ℝ} {f : L2Vec3 Ω} (hε : 0 < ε)
    (hsmall : convectiveNormConst Ω * forcingDualNorm f / ε ^ 2 < 1) :
    ∃! u : SolenoidalSpace Ω, nsOperator ε f u = 0 := by
  let A : SolenoidalSpace Ω →L[ℝ] SolenoidalSpace Ω →L[ℝ] ℝ := stokesLinearOp (Ω := Ω) 1
  have hcoerc : ∀ v : SolenoidalSpace Ω, 1 * ‖v‖ * ‖v‖ ≤ A v v := fun v ↦ by
    rw [one_mul, ← sq, ← real_inner_self_eq_norm_sq]
    exact ((stokesLinearOp_apply 1 v v).trans (one_mul _)).symm.le
  let g : SolenoidalSpace Ω → SolenoidalSpace Ω :=
    hilbertOseenPicardMap hε zero_lt_one hcoerc convectiveBilinOp_self_eq_zero
      (l2ToSolenoidalDualCLM f)
  have hspec (w v : SolenoidalSpace Ω) :
      ε * ⟪g w, v⟫_ℝ + convectiveBilinOp w (g w) v = l2ToSolenoidalDualCLM f v := by
    simpa only [A, stokesLinearOp_apply, one_mul] using
      hilbertOseenPicardMap_spec hε zero_lt_one hcoerc convectiveBilinOp_self_eq_zero
        (l2ToSolenoidalDualCLM f) w v
  have hfixed_iff (u : SolenoidalSpace Ω) : g u = u ↔ nsOperator ε f u = 0 := by
    refine ⟨fun hgu ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun hns ↦ ?_⟩
    · have hu := hspec u v
      rw [hgu, l2ToSolenoidalDualCLM_apply] at hu
      rw [nsOperator_apply, zero_apply]
      linarith
    · symm
      refine eq_hilbertOseenPicardMap_of_isOseenPicardStep hε zero_lt_one hcoerc
        convectiveBilinOp_self_eq_zero fun v ↦ ?_
      have hv := DFunLike.congr_fun hns v
      rw [nsOperator_apply, zero_apply] at hv
      simpa only [A, stokesLinearOp_apply, one_mul, l2ToSolenoidalDualCLM_apply] using
        show ε * ⟪u, v⟫_ℝ + convectiveBilinOp u u v = ⟪f, solenoidalToL2CLM v⟫_ℝ by linarith
  have hapriori (w : SolenoidalSpace Ω) : ‖g w‖ ≤ forcingDualNorm f / ε := by
    have hself := hspec w (g w)
    rw [convectiveBilinOp_self_eq_zero, add_zero] at hself
    have hle : ε * ‖g w‖ ^ 2 ≤ forcingDualNorm f * ‖g w‖ := by
      rw [real_inner_self_eq_norm_sq] at hself
      calc ε * ‖g w‖ ^ 2 = l2ToSolenoidalDualCLM f (g w) := hself
        _ ≤ |l2ToSolenoidalDualCLM f (g w)| := le_abs_self _
        _ ≤ forcingDualNorm f * ‖g w‖ := by
            rw [forcingDualNorm_def, ← Real.norm_eq_abs]
            exact (l2ToSolenoidalDualCLM f).le_opNorm (g w)
    by_cases hgw : g w = 0
    · rw [hgw, norm_zero]; exact div_nonneg (forcingDualNorm_nonneg f) hε.le
    · have hpos : 0 < ‖g w‖ := norm_pos_iff.mpr hgw
      rw [le_div_iff₀ hε]
      nlinarith
  let K : ℝ≥0 := ⟨convectiveNormConst Ω * forcingDualNorm f / ε ^ 2,
    div_nonneg (mul_nonneg convectiveNormConst_nonneg (forcingDualNorm_nonneg f)) (sq_nonneg ε)⟩
  have hLip : LipschitzWith K g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    rw [dist_eq_norm, dist_eq_norm]
    set d := g w₁ - g w₂
    by_cases hd : d = 0
    · rw [hd, norm_zero]; positivity
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have heq1 := hspec w₁ d
    have heq2 := hspec w₂ d
    have hsub : ε * ⟪d, d⟫_ℝ +
        (convectiveBilinOp w₁ (g w₁) d - convectiveBilinOp w₂ (g w₂) d) = 0 := by
      rw [inner_sub_left (𝕜 := ℝ), mul_sub]
      linarith [heq1, heq2]
    have htrilin : convectiveBilinOp w₁ (g w₁) d - convectiveBilinOp w₂ (g w₂) d =
        convectiveBilinOp (w₁ - w₂) (g w₂) d := by
      have h1 : convectiveBilinOp w₁ d d =
          convectiveBilinOp w₁ (g w₁) d - convectiveBilinOp w₁ (g w₂) d := by
        rw [show convectiveBilinOp w₁ d =
          convectiveBilinOp w₁ (g w₁) - convectiveBilinOp w₁ (g w₂) from
          (convectiveBilinOp w₁).map_sub (g w₁) (g w₂), sub_apply]
      have h2 : convectiveBilinOp (w₁ - w₂) (g w₂) d =
          convectiveBilinOp w₁ (g w₂) d - convectiveBilinOp w₂ (g w₂) d := by
        rw [show convectiveBilinOp (w₁ - w₂) =
          convectiveBilinOp w₁ - convectiveBilinOp w₂ from
          (convectiveBilinOp (Ω := Ω)).map_sub w₁ w₂, sub_apply, sub_apply]
      rw [convectiveBilinOp_self_eq_zero] at h1
      linarith
    have hsq : ε * ‖d‖ ^ 2 ≤
        convectiveNormConst Ω * ‖w₁ - w₂‖ * (forcingDualNorm f / ε) * ‖d‖ := by
      have h0 : ε * ‖d‖ ^ 2 = -convectiveBilinOp (w₁ - w₂) (g w₂) d := by
        rw [real_inner_self_eq_norm_sq, htrilin] at hsub; linarith
      calc ε * ‖d‖ ^ 2 = -convectiveBilinOp (w₁ - w₂) (g w₂) d := h0
        _ ≤ |convectiveBilinOp (w₁ - w₂) (g w₂) d| := neg_le_abs _
        _ ≤ convectiveNormConst Ω * ‖w₁ - w₂‖ * ‖g w₂‖ * ‖d‖ :=
            abs_convectiveBilinOp_le (w₁ - w₂) (g w₂) d
        _ ≤ convectiveNormConst Ω * ‖w₁ - w₂‖ * (forcingDualNorm f / ε) * ‖d‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hapriori w₂)
                (mul_nonneg convectiveNormConst_nonneg (norm_nonneg _)))
              (norm_nonneg d)
    have hdiv_d : ε * ‖d‖ ≤
        convectiveNormConst Ω * ‖w₁ - w₂‖ * (forcingDualNorm f / ε) :=
      le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hsq) hd_pos
    change ‖d‖ ≤ (convectiveNormConst Ω * forcingDualNorm f / ε ^ 2) * ‖w₁ - w₂‖
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε)]
    have hmul_eps := mul_le_mul_of_nonneg_left hdiv_d hε.le
    calc ‖d‖ * ε ^ 2 = ε * (ε * ‖d‖) := by ring
      _ ≤ ε * (convectiveNormConst Ω * ‖w₁ - w₂‖ * (forcingDualNorm f / ε)) := hmul_eps
      _ = convectiveNormConst Ω * forcingDualNorm f * ‖w₁ - w₂‖ := by field_simp [hε.ne']
  have hContr : ContractingWith K g := ⟨hsmall, hLip⟩
  exact ⟨hContr.fixedPoint g, (hfixed_iff _).mp hContr.fixedPoint_isFixedPt,
    fun u hu ↦ hContr.fixedPoint_unique ((hfixed_iff u).mpr hu)⟩

end Theorem1

end GiraultRaviart

end Papers.arxiv_2101_03727
