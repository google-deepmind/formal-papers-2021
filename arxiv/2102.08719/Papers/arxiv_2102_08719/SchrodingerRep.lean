module

/- Source paper provenance: Formalization adapted from Fatemeh Esmaeelzadeh,
"The square integrable representations on generalized Weyl-Heisenberg groups", arXiv:2102.08719
(arXiv:2102.08719v1, https://arxiv.org/abs/2102.08719), dedicated to the public domain under
CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/). -/

public import Papers.arxiv_2102_08719.GroupStructure
public import PaperLib.Analysis.Fourier.PontryaginPlancherel

import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# The Schrödinger Representation and Square-Integrability on $\mathbb{H}(G_\tau)$

Formalization of Section 3.1 of Fatemeh Esmaeelzadeh,
*The square integrable representations on generalized Weyl-Heisenberg groups*
(`arXiv:2102.08719v1`, `ssquar.int._GWH.tex` lines 82–165):

1. `schrodingerRep` and strong continuity (`continuous_schrodingerRep_apply`).
2. Theorem 3.1 (`lintegral_norm_sq_inner_schrodingerRep`,
   `schrodingerRep_orthogonality_iff_compactSpace`).
3. Corollary 3.2 (`IsIrreducibleUnitaryRep`, `isIrreducible_schrodingerRep_of_compactSpace`).
4. Wavelet vectors, square-integrability, admissible wavelets, `cwtSchrodinger`, intertwining
   (`cwtSchrodinger_schrodingerRep`), and Corollary 3.3
   (`isSquareIntegrable_schrodingerRep_iff_compactSpace`).
5. Non-vacuity witness (`witness_realReflection_schrodingerRep`) on
   $\mathbb{Z}/2\mathbb{Z} \times_\tau \mathbb{R}$.

## Source correspondence & formalization notes

- `ssquar.int._GWH.tex` lines 82–165 (Theorem 3.1, Eq. (3.2),
  Corollary 3.2, Eq. (3.3), CWT, Corollary 3.3).
- Notes: None in Section 3.1 (cf. the modular-character convention note in
  `Papers.arxiv_2102_08719.GroupStructure`).
-/

public section

namespace Papers.arxiv_2102_08719

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. The Schrödinger Representation $\pi$ of $\mathbb{H}(G_\tau)$ -/

section SchrodingerFun

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

private theorem continuous_gwhH : Continuous (gwhH (H := H) (K := K) (τ := τ)) :=
  ((continuous_snd.comp continuous_snd).comp (gwhHomeomorphProd (τ := τ)).continuous).congr
    fun _ ↦ by simp

private theorem continuous_gwhK : Continuous (gwhK (H := H) (K := K) (τ := τ)) :=
  ((continuous_fst.comp continuous_snd).comp (gwhHomeomorphProd (τ := τ)).continuous).congr
    fun _ ↦ by simp

private theorem continuous_gwhOmega : Continuous (gwhOmega (H := H) (K := K) (τ := τ)) :=
  ((continuous_fst.comp continuous_fst).comp (gwhHomeomorphProd (τ := τ)).continuous).congr
    fun _ ↦ by simp

private theorem continuous_gwhZ : Continuous (gwhZ (H := H) (K := K) (τ := τ)) :=
  ((continuous_snd.comp continuous_fst).comp (gwhHomeomorphProd (τ := τ)).continuous).congr
    fun _ ↦ by simp

private noncomputable def schrodingerWarp (x : GWHGroup H K τ) :
    PontryaginDual K ≃ₜ PontryaginDual K :=
  (Homeomorph.mulLeft (gwhOmega x)⁻¹).trans
    (SemidirectProduct.continuousMulEquivOfContinuousAction
      (dualAction τ) (gwhH x)⁻¹).toHomeomorph

private theorem schrodingerWarp_apply (x : GWHGroup H K τ) (ξ : PontryaginDual K) :
    schrodingerWarp τ x ξ = dualAction τ (gwhH x)⁻¹ (ξ * (gwhOmega x)⁻¹) := by
  change SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) (gwhH x)⁻¹
      ((gwhOmega x)⁻¹ * ξ) = _
  rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply, mul_comm]

private theorem schrodingerWarp_symm_apply (x : GWHGroup H K τ) (η : PontryaginDual K) :
    (schrodingerWarp τ x).symm η = dualAction τ (gwhH x) η * gwhOmega x := by
  apply (schrodingerWarp τ x).injective
  rw [(schrodingerWarp τ x).apply_symm_apply, schrodingerWarp_apply, mul_inv_cancel_right,
    ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

section

variable [MeasurableSpace K] [BorelSpace K]

private noncomputable def schrodingerCoeff (x : GWHGroup H K τ) (ξ : PontryaginDual K) : ℂ :=
  ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
    ((ξ (gwhK x) : Circle) : ℂ) * star ((gwhOmega x (gwhK x) : Circle) : ℂ)

private noncomputable def schrodingerFun (x : GWHGroup H K τ)
    (g : PontryaginDual K → ℂ) (ξ : PontryaginDual K) : ℂ :=
  schrodingerCoeff τ x ξ * g (schrodingerWarp τ x ξ)

private theorem circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp

private theorem enorm_schrodingerCoeff (x : GWHGroup H K τ) (ξ : PontryaginDual K) :
    ‖schrodingerCoeff τ x ξ‖ₑ =
      ENNReal.ofReal (((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hc : (0 : ℝ) < (deltaH τ (gwhH x) : ℝ≥0) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  rw [schrodingerCoeff, eNorm_mul, eNorm_mul, eNorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
  simp

private theorem continuous_schrodingerCoeff :
    Continuous (fun p : GWHGroup H K τ × PontryaginDual K ↦ schrodingerCoeff τ p.1 p.2) := by
  have hδ : Continuous (fun x : GWHGroup H K τ ↦
      ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp <| Continuous.rpow_const
      (NNReal.continuous_coe.comp (Units.continuous_val.comp
        ((deltaH τ).continuous.comp (continuous_gwhH τ))))
      fun _ ↦ Or.inl (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))).ne'
  have hc : Continuous (fun p : PontryaginDual K × K ↦ p.1 p.2) :=
    continuous_eval (F := K →ₜ* Circle)
  exact (((hδ.comp continuous_fst).mul
    (continuous_subtype_val.comp ((continuous_gwhZ τ).comp continuous_fst))).mul
    (continuous_subtype_val.comp
      (hc.comp (continuous_snd.prodMk ((continuous_gwhK τ).comp continuous_fst))))).mul
    ((continuous_star.comp (continuous_subtype_val.comp
      (hc.comp ((continuous_gwhOmega τ).prodMk (continuous_gwhK τ))))).comp continuous_fst)

private theorem schrodingerFun_one (g : PontryaginDual K → ℂ) (ξ : PontryaginDual K) :
    schrodingerFun τ 1 g ξ = g ξ := by
  rw [schrodingerFun, schrodingerCoeff, schrodingerWarp_apply, mkGWH_one]; simp

private theorem schrodingerFun_mul (x y : GWHGroup H K τ) (g : PontryaginDual K → ℂ)
    (ξ : PontryaginDual K) :
    schrodingerFun τ (x * y) g ξ = schrodingerFun τ x (schrodingerFun τ y g) ξ := by
  rw [← mkGWH_eta x, ← mkGWH_eta y, mkGWH_mul]
  set h₁ := gwhH x; set k₁ := gwhK x; set ω₁ := gwhOmega x
  set h₂ := gwhH y; set k₂ := gwhK y; set ω₂ := gwhOmega y
  dsimp only [schrodingerFun, schrodingerCoeff]
  simp only [schrodingerWarp_apply, gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH]
  have hδ : (((deltaH τ (h₁ * h₂) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ)) =
      ((deltaH τ h₁ : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) * ((deltaH τ h₂ : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [map_mul, Units.val_mul, NNReal.coe_mul,
      Real.mul_rpow (deltaH τ h₁ : ℝ≥0).coe_nonneg (deltaH τ h₂ : ℝ≥0).coe_nonneg]
  have hact : dualAction τ h₁ ω₂ (τ h₁ k₂) = ω₂ k₂ := by rw [dualAction_apply_apply]; simp
  have hact2 : ((dualAction τ h₁⁻¹ (ξ * ω₁⁻¹) k₂ : Circle) : ℂ) =
      ((ξ (τ h₁ k₂) : Circle) : ℂ) * star ((ω₁ (τ h₁ k₂) : Circle) : ℂ) := by
    rw [dualAction_apply_apply, inv_inv, PontryaginDual.mul_apply, PontryaginDual.inv_apply,
      Circle.coe_mul, Circle.coe_inv_eq_conj, ← RCLike.star_def]
  have hchar : ((ξ (k₁ * τ h₁ k₂) : Circle) : ℂ) *
      star (((ω₁ * dualAction τ h₁ ω₂) (k₁ * τ h₁ k₂) : Circle) : ℂ) =
      ((ξ k₁ : Circle) : ℂ) * star ((ω₁ k₁ : Circle) : ℂ) *
        ((dualAction τ h₁⁻¹ (ξ * ω₁⁻¹) k₂ : Circle) : ℂ) * star ((ω₂ k₂ : Circle) : ℂ) *
        star ((dualAction τ h₁ ω₂ k₁ : Circle) : ℂ) := by
    rw [hact2]; simp only [map_mul, PontryaginDual.mul_apply, hact, Circle.coe_mul, star_mul']; ring
  have harg : dualAction τ (h₁ * h₂)⁻¹ (ξ * (ω₁ * dualAction τ h₁ ω₂)⁻¹) =
      dualAction τ h₂⁻¹ (dualAction τ h₁⁻¹ (ξ * ω₁⁻¹) * ω₂⁻¹) := by
    have h12 : dualAction τ h₁⁻¹ (dualAction τ h₁ ω₂)⁻¹ = ω₂⁻¹ := by
      rw [map_inv, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    rw [mul_inv_rev h₁ h₂, map_mul (dualAction τ) h₂⁻¹ h₁⁻¹, MulAut.mul_apply, mul_inv_rev ω₁,
      mul_comm (dualAction τ h₁ ω₂)⁻¹ ω₁⁻¹, ← mul_assoc, map_mul, h12]
  have hc1 := circle_mul_star (dualAction τ h₁ ω₂ k₁)
  rw [hδ, Complex.ofReal_mul, harg, mul_assoc _ ((ξ (k₁ * τ h₁ k₂) : Circle) : ℂ) _, hchar]
  simp only [Circle.coe_mul]
  linear_combination
    ((((deltaH τ h₁ : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      ((((deltaH τ h₂ : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) * (gwhZ y : ℂ) *
      ((ξ k₁ : Circle) : ℂ) * star ((ω₁ k₁ : Circle) : ℂ) *
      ((dualAction τ h₁⁻¹ (ξ * ω₁⁻¹) k₂ : Circle) : ℂ) * star ((ω₂ k₂ : Circle) : ℂ) *
      g (dualAction τ h₂⁻¹ (dualAction τ h₁⁻¹ (ξ * ω₁⁻¹) * ω₂⁻¹)) * hc1

end

end SchrodingerFun

section SchrodingerRep

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

private theorem map_schrodingerWarp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) :
    (PontryaginDual.dualMeasure μK).map (schrodingerWarp τ x) =
      (deltaH τ (gwhH x) : ℝ≥0) • PontryaginDual.dualMeasure μK := by
  let ν := PontryaginDual.dualMeasure μK
  let e := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) (gwhH x)⁻¹
  have hm : Measurable (fun ξ : PontryaginDual K ↦ (gwhOmega x)⁻¹ * ξ) :=
    (continuous_const.mul continuous_id).measurable
  have hcomp : (⇑(schrodingerWarp τ x) : PontryaginDual K → PontryaginDual K) =
      e ∘ (fun ξ : PontryaginDual K ↦ (gwhOmega x)⁻¹ * ξ) := rfl
  rw [hcomp, ← Measure.map_map (map_continuous e).measurable hm,
    map_mul_left_eq_self ν (gwhOmega x)⁻¹, MeasureTheory.map_mulEquiv_eq_smul ν e,
    mulEquivHaarChar_dualAction_eq_deltaH τ (gwhH x)⁻¹, map_inv, Units.val_inv_eq_inv_val, inv_inv]

private theorem qmp_schrodingerWarp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) :
    QuasiMeasurePreserving (schrodingerWarp τ x) (PontryaginDual.dualMeasure μK)
      (PontryaginDual.dualMeasure μK) :=
  ⟨(schrodingerWarp τ x).continuous.measurable.aemeasurable, by
    rw [map_schrodingerWarp τ μK x]; exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩

private theorem aestronglyMeasurable_schrodingerFun (μK : Measure K) [μK.IsHaarMeasure]
    [μK.Regular] (x : GWHGroup H K τ) {g : PontryaginDual K → ℂ}
    (hg : AEStronglyMeasurable g (PontryaginDual.dualMeasure μK)) :
    AEStronglyMeasurable (schrodingerFun τ x g) (PontryaginDual.dualMeasure μK) :=
  ((continuous_schrodingerCoeff τ).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
    (hg.comp_quasiMeasurePreserving (qmp_schrodingerWarp τ μK x))

private theorem eLpNorm_schrodingerFun (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) {g : PontryaginDual K → ℂ}
    (hg : AEStronglyMeasurable g (PontryaginDual.dualMeasure μK)) :
    eLpNorm (schrodingerFun τ x g) 2 (PontryaginDual.dualMeasure μK) =
      eLpNorm g 2 (PontryaginDual.dualMeasure μK) := by
  let ν := PontryaginDual.dualMeasure μK
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (aestronglyMeasurable_schrodingerFun τ μK x hg),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  congr 1
  set c : ℝ≥0 := (deltaH τ (gwhH x) : ℝ≥0)
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hpt : (fun ξ : PontryaginDual K ↦ ‖schrodingerFun τ x g ξ‖ₑ ^ (2 : ℝ)) =
      fun ξ ↦ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ‖g (schrodingerWarp τ x ξ)‖ₑ ^ (2 : ℝ) := funext fun ξ ↦ by
    rw [schrodingerFun, eNorm_mul, enorm_schrodingerCoeff,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc_pos.le _) (by norm_num),
      ← Real.rpow_mul hc_pos.le, show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one,
      ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
  have hac : ν.map (schrodingerWarp τ x) ≪ ν := by
    rw [map_schrodingerWarp τ μK x]; exact Measure.AbsolutelyContinuous.smul_left .rfl _
  rw [hpt, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    (lintegral_map' ((hg.eNorm.pow_const (2 : ℝ)).mono_ac hac)
      (schrodingerWarp τ x).continuous.measurable.aemeasurable).symm,
    map_schrodingerWarp τ μK x, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ (Units.ne_zero _), ENNReal.coe_one, one_mul]

private theorem memLp_schrodingerFun (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) {g : PontryaginDual K → ℂ}
    (hg : MemLp g 2 (PontryaginDual.dualMeasure μK)) :
    MemLp (schrodingerFun τ x g) 2 (PontryaginDual.dualMeasure μK) :=
  memLp_iff.mpr <| by
    rw [eLpNorm_schrodingerFun τ μK x hg.aestronglyMeasurable]; exact hg.eLpNorm_lt_top

private noncomputable def schrodingerOp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) :
    Lp ℂ 2 (PontryaginDual.dualMeasure μK) →ₗᵢ[ℂ] Lp ℂ 2 (PontryaginDual.dualMeasure μK) where
  toFun f := (memLp_schrodingerFun τ μK x (Lp.memLp f)).toLp (schrodingerFun τ x f)
  map_add' f g := Lp.ext <| by
    have hf := memLp_schrodingerFun τ μK x (Lp.memLp f)
    have hg := memLp_schrodingerFun τ μK x (Lp.memLp g)
    filter_upwards [(memLp_schrodingerFun τ μK x (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add (hf.toLp _) (hg.toLp _), hf.coeFn_toLp, hg.coeFn_toLp,
      (qmp_schrodingerWarp τ μK x).ae_eq_comp (Lp.coeFn_add f g)] with ξ h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h5
    rw [h1, h2, Pi.add_apply, h3, h4]; dsimp only [schrodingerFun]; rw [h5]; simp; ring
  map_smul' c f := Lp.ext <| by
    have hf := memLp_schrodingerFun τ μK x (Lp.memLp f)
    filter_upwards [(memLp_schrodingerFun τ μK x (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c (hf.toLp _), hf.coeFn_toLp,
      (qmp_schrodingerWarp τ μK x).ae_eq_comp (Lp.coeFn_smul c f)] with ξ h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    dsimp only [schrodingerFun]; rw [h4]; simp; ring
  norm_map' f := by
    change ‖(memLp_schrodingerFun τ μK x (Lp.memLp f)).toLp (schrodingerFun τ x f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_schrodingerFun τ μK x (Lp.aestronglyMeasurable f)]

private theorem schrodingerOp_one (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] :
    schrodingerOp τ μK 1 = LinearIsometry.id := by
  ext1 f; refine Lp.ext ?_
  have hm := memLp_schrodingerFun τ μK (1 : GWHGroup H K τ) (Lp.memLp f)
  filter_upwards [hm.coeFn_toLp] with ξ hξ
  change (hm.toLp _ : PontryaginDual K → ℂ) ξ = (f : PontryaginDual K → ℂ) ξ
  rw [hξ, schrodingerFun_one]

private theorem schrodingerOp_mul (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x y : GWHGroup H K τ) :
    schrodingerOp τ μK (x * y) = (schrodingerOp τ μK x).comp (schrodingerOp τ μK y) := by
  ext1 f; refine Lp.ext ?_
  have hy := memLp_schrodingerFun τ μK y (Lp.memLp f)
  have hxy := memLp_schrodingerFun τ μK (x * y) (Lp.memLp f)
  have hx := memLp_schrodingerFun τ μK x (Lp.memLp (schrodingerOp τ μK y f))
  filter_upwards [hxy.coeFn_toLp, hx.coeFn_toLp,
    (qmp_schrodingerWarp τ μK x).ae_eq_comp hy.coeFn_toLp] with ξ h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  change (hxy.toLp _ : PontryaginDual K → ℂ) ξ = (hx.toLp _ : PontryaginDual K → ℂ) ξ
  rw [h1, h2, schrodingerFun_mul]; dsimp only [schrodingerFun]
  change _ = schrodingerCoeff τ x ξ *
    ((hy.toLp _ : PontryaginDual K → ℂ) (schrodingerWarp τ x ξ))
  rw [h3]; rfl

/-- The **Schrödinger unitary representation**
$\pi : \mathbb{H}(G_\tau) \to U(L^2(\widehat{K}, \mu_{\widehat{K}}))$ defined pointwise by
$\pi(h,k,\omega,z)f(\xi) = \delta_H(h)^{-1/2} z\,\xi(k)\,\overline{\omega(k)}\,
f((\xi\overline{\omega})_{h^{-1}})$. -/
noncomputable def schrodingerRep (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] :
    GWHGroup H K τ →*
      unitary (Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := fun x ↦
        { toLinearMap := (schrodingerOp τ μK x).toLinearMap
          invFun := schrodingerOp τ μK x⁻¹
          left_inv := fun f ↦ by
            simpa [schrodingerOp_one] using (congrArg (· f) (schrodingerOp_mul τ μK x⁻¹ x)).symm
          right_inv := fun f ↦ by
            simpa [schrodingerOp_one] using (congrArg (· f) (schrodingerOp_mul τ μK x x⁻¹)).symm
          norm_map' := (schrodingerOp τ μK x).norm_map }
      map_one' := LinearIsometryEquiv.ext fun f ↦ congrArg (· f) (schrodingerOp_one τ μK)
      map_mul' := fun x y ↦ LinearIsometryEquiv.ext fun f ↦
        congrArg (· f) (schrodingerOp_mul τ μK x y) }

/-- Almost-everywhere pointwise formula for `schrodingerRep τ μK x f`. -/
theorem coeFn_schrodingerRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    (⇑((schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f) : PontryaginDual K → ℂ)
      =ᵐ[PontryaginDual.dualMeasure μK]
      fun ξ ↦ ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
        ((ξ (gwhK x) : Circle) : ℂ) * star ((gwhOmega x (gwhK x) : Circle) : ℂ) *
        (f : PontryaginDual K → ℂ) (dualAction τ (gwhH x)⁻¹ (ξ * (gwhOmega x)⁻¹)) :=
  (memLp_schrodingerFun τ μK x (Lp.memLp f)).coeFn_toLp.trans <| Eventually.of_forall fun ξ ↦ by
    dsimp only [schrodingerFun, schrodingerCoeff]; rw [schrodingerWarp_apply]

/-- Square-integrability of the pointwise Schrödinger formula for $f \in L^2(\widehat{K})$. -/
theorem memLp_schrodingerRepFun (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    MemLp (fun ξ : PontryaginDual K ↦
        ((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
          ((ξ (gwhK x) : Circle) : ℂ) * star ((gwhOmega x (gwhK x) : Circle) : ℂ) *
          (f : PontryaginDual K → ℂ) (dualAction τ (gwhH x)⁻¹ (ξ * (gwhOmega x)⁻¹)))
      2 (PontryaginDual.dualMeasure μK) :=
  let E := Lp ℂ 2 (PontryaginDual.dualMeasure μK)
  (Lp.memLp ((schrodingerRep τ μK x : E →L[ℂ] E) f)).ae_eq (coeFn_schrodingerRep_apply τ μK x f)

/-- Exact `MemLp.toLp` representation of `schrodingerRep τ μK x f`. -/
theorem schrodingerRep_apply_eq_toLp (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    (schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f = (memLp_schrodingerRepFun τ μK x f).toLp _ :=
  Lp.ext ((coeFn_schrodingerRep_apply τ μK x f).trans
    (memLp_schrodingerRepFun τ μK x f).coeFn_toLp.symm)

/-- Identity action of `schrodingerRep`. -/
theorem schrodingerRep_one_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    (schrodingerRep τ μK 1 : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f = f := by simp

/-- Multiplicative homomorphism law for `schrodingerRep`. -/
theorem schrodingerRep_mul_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x y : GWHGroup H K τ) (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    (schrodingerRep τ μK (x * y) : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f =
      (schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
          Lp ℂ 2 (PontryaginDual.dualMeasure μK))
        ((schrodingerRep τ μK y : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
            Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f) := by simp

/-- Unitarity (norm preservation) of `schrodingerRep τ μK x` on $L^2(\widehat{K})$. -/
theorem norm_schrodingerRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    ‖(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f‖ = ‖f‖ :=
  (Unitary.linearIsometryEquiv (schrodingerRep τ μK x)).norm_map f

/-- Adjoint identity $\langle \pi(x)\psi, \varphi \rangle =
\langle \psi, \pi(x^{-1})\varphi \rangle$. -/
theorem inner_schrodingerRep_adjoint (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (ψ φ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    ⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ =
      ⟪ψ, (schrodingerRep τ μK x⁻¹ : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) φ⟫_ℂ := by
  let e := Unitary.linearIsometryEquiv (schrodingerRep τ μK x)
  have hs : e.symm = Unitary.linearIsometryEquiv (schrodingerRep τ μK x⁻¹) := by
    change e⁻¹ = _; rw [map_inv, map_inv]
  calc ⟪e ψ, φ⟫_ℂ = ⟪e ψ, e (e.symm φ)⟫_ℂ := by rw [e.apply_symm_apply]
    _ = ⟪ψ, e.symm φ⟫_ℂ := e.inner_map_map ψ (e.symm φ)
    _ = _ := by rw [hs]; rfl

/-- Explicit integral formula for $\langle \varphi, \pi(x)\psi \rangle =$ `⟪π x ψ, φ⟫_ℂ`. -/
theorem inner_schrodingerRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (x : GWHGroup H K τ) (ψ φ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    ⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ =
      ∫ ξ : PontryaginDual K,
        star (((((deltaH τ (gwhH x) : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (gwhZ x : ℂ) *
            ((ξ (gwhK x) : Circle) : ℂ) * star ((gwhOmega x (gwhK x) : Circle) : ℂ) *
            (ψ : PontryaginDual K → ℂ) (dualAction τ (gwhH x)⁻¹ (ξ * (gwhOmega x)⁻¹))) *
          (φ : PontryaginDual K → ℂ) ξ ∂(PontryaginDual.dualMeasure μK) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_schrodingerRep_apply τ μK x ψ] with ξ hξ
  rw [RCLike.inner_apply, mul_comm, ← RCLike.star_def, hξ]

omit [T2Space K] [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)] in
private theorem continuous_schrodingerFun_sub_norm {g : PontryaginDual K → ℂ}
    (hg_cont : Continuous g) :
    Continuous
      (fun p : GWHGroup H K τ × PontryaginDual K ↦ ‖schrodingerFun τ p.1 g p.2 - g p.2‖) := by
  have hwarp : Continuous (fun p : GWHGroup H K τ × PontryaginDual K ↦
      dualAction τ (gwhH p.1)⁻¹ (p.2 * (gwhOmega p.1)⁻¹)) :=
    (continuous_inv.comp ((continuous_gwhH τ).comp continuous_fst)).semidirectAction
      (φ := dualAction τ)
      (continuous_snd.mul (continuous_inv.comp ((continuous_gwhOmega τ).comp continuous_fst)))
  refine ((continuous_schrodingerCoeff τ).mul (hg_cont.comp hwarp) |>.sub
    (hg_cont.comp continuous_snd)).norm.congr fun p ↦ ?_
  dsimp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, schrodingerFun]
  rw [schrodingerWarp_apply]

/-- Strong continuity of `schrodingerRep`: $x \mapsto \pi(x)f$ is continuous on
$\mathbb{H}(G_\tau)$ for every $f \in L^2(\widehat{K}, \mu_{\widehat{K}})$. -/
theorem continuous_schrodingerRep_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    Continuous (fun x : GWHGroup H K τ ↦ (schrodingerRep τ μK x :
        Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f) := by
  let ν := PontryaginDual.dualMeasure μK
  let E := Lp ℂ 2 ν
  have htend_one : ∀ u : E, Tendsto (fun x : GWHGroup H K τ ↦
      (schrodingerRep τ μK x : E →L[ℂ] E) u) (𝓝 1) (𝓝 u) := by
    intro u; rw [Metric.tendsto_nhds]; intro ε hε
    have hε4 : 0 < ε / 4 := by linarith
    obtain ⟨g, hg_supp, hg_eLp, hg_cont, hg_mem⟩ :=
      (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
        ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hε4).ne'
    let gLp : E := hg_mem.toLp g
    have hdist_ug : ‖u - gLp‖ ≤ ε / 4 := by
      have hsub := (Lp.memLp u).sub hg_mem
      have heq : u - gLp = hsub.toLp ((u : PontryaginDual K → ℂ) - g) := Lp.ext <| by
        filter_upwards [Lp.coeFn_sub u gLp, hg_mem.coeFn_toLp, hsub.coeFn_toLp] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; rfl
      rw [heq, Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal hε4.le hg_eLp
    obtain ⟨C, hC_comp, hSC⟩ := exists_compact_superset hg_supp
    let Ψ : GWHGroup H K τ × PontryaginDual K → PontryaginDual K :=
      fun p ↦ dualAction τ (gwhH p.1) p.2 * gwhOmega p.1
    have hΨ_cont : Continuous Ψ :=
      (((continuous_gwhH τ).comp continuous_fst).semidirectAction continuous_snd).mul
        ((continuous_gwhOmega τ).comp continuous_fst)
    have hsub : {(1 : GWHGroup H K τ)} ×ˢ tsupport g ⊆ Ψ ⁻¹' interior C := by
      rintro ⟨x, η⟩ ⟨hx, hη⟩; rw [mem_singleton_iff] at hx; subst hx
      have heq : Ψ (1, η) = η := by
        change dualAction τ (gwhH (1 : GWHGroup H K τ)) η * gwhOmega (1 : GWHGroup H K τ) = η
        rw [mkGWH_one, gwhH_mkGWH, gwhOmega_mkGWH, map_one, MulAut.one_apply, mul_one]
      rw [mem_preimage, heq]; exact hSC hη
    obtain ⟨U₀, _, hU₀_open, _, h1U₀, hSV₀, hUV₀⟩ :=
      generalized_tube_lemma isCompact_singleton hg_supp
        (hΨ_cont.isOpen_preimage _ isOpen_interior) hsub
    let denom : ℝ := (ν C).toReal ^ (1 / 2 : ℝ) + 1
    have hdenom_pos : 0 < denom :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg ENNReal.toReal_nonneg _) one_pos
    let δ : ℝ := (ε / 4) / denom
    have hδ_pos : 0 < δ := div_pos hε4 hdenom_pos
    have hnear : ∀ᶠ x : GWHGroup H K τ in 𝓝 1, ∀ ξ ∈ C, ‖schrodingerFun τ x g ξ - g ξ‖ < δ :=
      hC_comp.eventually_forall_of_forall_eventually fun ξ _ ↦
        ((continuous_schrodingerFun_sub_norm τ hg_cont).continuousAt
          (x := ((1 : GWHGroup H K τ), ξ))).eventually (isOpen_Iio.mem_nhds
            (by dsimp only; rw [schrodingerFun_one, sub_self, norm_zero]; exact hδ_pos))
    filter_upwards [hU₀_open.mem_nhds (h1U₀ rfl), hnear] with x hxU₀ hxC
    have hsupp_diff : ∀ ξ ∉ C, schrodingerFun τ x g ξ - g ξ = 0 := fun ξ hξC ↦ by
      have hwS : schrodingerWarp τ x ξ ∉ tsupport g := fun hw ↦ by
        have hmem := hUV₀ (mk_mem_prod hxU₀ (hSV₀ hw))
        have hΨw : Ψ (x, schrodingerWarp τ x ξ) = ξ := by
          dsimp only [Ψ]; rw [← schrodingerWarp_symm_apply, (schrodingerWarp τ x).symm_apply_apply]
        rw [mem_preimage, hΨw] at hmem; exact hξC (interior_subset hmem)
      dsimp only [schrodingerFun]
      rw [image_eq_zero_of_notMem_tsupport hwS,
        image_eq_zero_of_notMem_tsupport fun h ↦ hξC (interior_subset (hSC h)), mul_zero, sub_zero]
    have hpt_le : ∀ ξ : PontryaginDual K,
        ‖(schrodingerFun τ x g - g) ξ‖ ≤ ‖C.indicator (fun _ : PontryaginDual K ↦ δ) ξ‖ :=
      fun ξ ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hδ_pos.le) _)]
        dsimp only [Pi.sub_apply]
        by_cases hξC : ξ ∈ C
        · rw [indicator_of_mem hξC]; exact (hxC ξ hξC).le
        · rw [indicator_of_notMem hξC, hsupp_diff ξ hξC, norm_zero]
    have h_eLp_le : eLpNorm (fun ξ ↦ schrodingerFun τ x g ξ - g ξ) 2 ν ≤
        ENNReal.ofReal δ * (ν C) ^ (1 / 2 : ℝ) :=
      (eLpNorm_mono ((aestronglyMeasurable_schrodingerFun τ μK x hg_cont.aestronglyMeasurable).sub
        hg_cont.aestronglyMeasurable) hpt_le).trans_eq <| by
        rw [eLpNorm_indicator_const hC_comp.measurableSet.nullMeasurableSet (by norm_num)
          ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, Real.eNorm_of_nonneg hδ_pos.le]
    have hdist_gg : ‖(schrodingerRep τ μK x : E →L[ℂ] E) gLp - gLp‖ ≤ ε / 4 := by
      have hmem_sub := (memLp_schrodingerFun τ μK x hg_mem).sub hg_mem
      have h_eq : (schrodingerRep τ μK x : E →L[ℂ] E) gLp - gLp =
          hmem_sub.toLp (schrodingerFun τ x g - g) := Lp.ext <| by
        filter_upwards [Lp.coeFn_sub ((schrodingerRep τ μK x : E →L[ℂ] E) gLp) gLp,
          coeFn_schrodingerRep_apply τ μK x gLp, hg_mem.coeFn_toLp, hmem_sub.coeFn_toLp,
          (qmp_schrodingerWarp τ μK x).ae_eq_comp hg_mem.coeFn_toLp] with ξ h1 h2 h3 h4 h5
        dsimp only [Function.comp_apply] at h5
        rw [h1, Pi.sub_apply, h2, h3, h4]
        dsimp only [Pi.sub_apply, schrodingerFun, schrodingerCoeff]
        rw [schrodingerWarp_apply] at h5 ⊢; rw [h5]
      rw [h_eq, Lp.norm_toLp]
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC_comp.measure_lt_top.ne).ne)
        h_eLp_le).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ← ENNReal.toReal_rpow]
      exact (mul_le_mul_of_nonneg_left (by dsimp only [denom]; linarith) hδ_pos.le).trans_eq
        (div_mul_cancel₀ _ hdenom_pos.ne')
    have hdist_uf : ‖(schrodingerRep τ μK x : E →L[ℂ] E) (u - gLp)‖ ≤ ε / 4 := by
      rw [norm_schrodingerRep_apply]; exact hdist_ug
    rw [dist_eq_norm, show (schrodingerRep τ μK x : E →L[ℂ] E) u - u =
        (schrodingerRep τ μK x : E →L[ℂ] E) (u - gLp) +
          ((schrodingerRep τ μK x : E →L[ℂ] E) gLp - gLp) + (gLp - u) by
        rw [map_sub]; abel]
    have htri := norm_add_le
      ((schrodingerRep τ μK x : E →L[ℂ] E) (u - gLp) +
        ((schrodingerRep τ μK x : E →L[ℂ] E) gLp - gLp))
      (gLp - u)
    have htri2 := norm_add_le ((schrodingerRep τ μK x : E →L[ℂ] E) (u - gLp))
      ((schrodingerRep τ μK x : E →L[ℂ] E) gLp - gLp)
    rw [norm_sub_rev gLp u] at htri; linarith
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hmul : Tendsto (fun x : GWHGroup H K τ ↦ x₀⁻¹ * x) (𝓝 x₀) (𝓝 1) := by
    rw [show (1 : GWHGroup H K τ) = x₀⁻¹ * x₀ from (inv_mul_cancel x₀).symm]
    exact continuousAt_const.mul continuousAt_id
  filter_upwards [hmul.eventually ((Metric.tendsto_nhds.mp (htend_one f)) ε hε)] with x hx
  rw [dist_eq_norm] at hx ⊢
  rw [show (schrodingerRep τ μK x : E →L[ℂ] E) f - (schrodingerRep τ μK x₀ : E →L[ℂ] E) f =
      (schrodingerRep τ μK x₀ : E →L[ℂ] E) ((schrodingerRep τ μK (x₀⁻¹ * x) : E →L[ℂ] E) f - f) by
    rw [map_sub, ← schrodingerRep_mul_apply, mul_inv_cancel_left], norm_schrodingerRep_apply]
  exact hx

/-- Existence of a nonzero vector in $L^2(\widehat{K}, \mu_{\widehat{K}})$. -/
theorem exists_ne_zero_lp_pontryaginDual (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] :
    ∃ φ : Lp ℂ 2 (PontryaginDual.dualMeasure μK), φ ≠ 0 := by
  let ν := PontryaginDual.dualMeasure μK
  obtain ⟨g, hg_supp, hg_nonneg, hg_one⟩ := exists_continuous_nonneg_pos (1 : PontryaginDual K)
  have hf_mem : MemLp (fun ξ ↦ (g ξ : ℂ)) 2 ν :=
    (Complex.continuous_ofReal.comp g.continuous).memLp_of_hasCompactSupport
      (hg_supp.comp_left Complex.ofReal_zero)
  refine ⟨hf_mem.toLp _, fun hzero ↦ ?_⟩
  have h_ae : ∀ᵐ ξ ∂ν, g ξ = 0 := by
    have h0 : (hf_mem.toLp (fun ξ ↦ (g ξ : ℂ)) : PontryaginDual K → ℂ) =ᵐ[ν] 0 := by
      rw [hzero]; exact Lp.coeFn_zero ℂ 2 ν
    filter_upwards [hf_mem.coeFn_toLp.symm.trans h0] with ξ hξ
    exact Complex.ofReal_eq_zero.mp (hξ.trans (Pi.zero_apply ξ))
  exact (IsOpen.measure_pos ν (isOpen_lt continuous_const g.continuous)
    ⟨1, lt_of_le_of_ne (hg_nonneg 1) hg_one.symm⟩).ne'
    (measure_mono_null (fun ξ (hξ : 0 < g ξ) ↦ by simp [hξ.ne']) (ae_iff.mp h_ae))

/-- Existence of a unit vector in $L^2(\widehat{K}, \mu_{\widehat{K}})$. -/
theorem exists_unit_lp_pontryaginDual (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] :
    ∃ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK), ‖ψ‖ = 1 := by
  obtain ⟨φ, hφ⟩ := exists_ne_zero_lp_pontryaginDual μK
  refine ⟨(‖φ‖⁻¹ : ℂ) • φ, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg φ),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ)]

end SchrodingerRep

/-! ### 2. Orthogonality Relations and Theorem 3.1 -/

section Theorem31

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

private theorem lp_enorm_sq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖φ‖ ^ 2) = ∫⁻ ξ : α, ‖(φ : α → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_lt_top φ).ne),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable φ), ENNReal.toReal_ofNat, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

omit [MeasurableSpace H] [BorelSpace H] in
private theorem inner_schrodingerRep_mkGWH_eq_l1FourierTransform
    (μK : Measure K) [μK.IsHaarMeasure]
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK))
    (h : H) (k : K) (ω : PontryaginDual K) (z : Circle) :
    let ν := PontryaginDual.dualMeasure μK
    let E := Lp ℂ 2 ν
    let g : PontryaginDual K → ℂ := fun η ↦
      (φ : PontryaginDual K → ℂ) (dualAction τ h η * ω) * star ((ψ : PontryaginDual K → ℂ) η)
    Integrable g ν ∧
      ‖⟪(schrodingerRep τ μK (mkGWH h k ω z) : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) =
        ((deltaH τ h : ℝ≥0) : ℝ≥0∞) *
          ‖PontryaginDual.l1FourierTransform ν g (PontryaginDual.evalEquiv K (τ h⁻¹ k))‖ₑ ^
            (2 : ℝ) := by
  intro ν E g
  let e := SemidirectProduct.continuousMulEquivOfContinuousAction (dualAction τ) h
  have hφ_mem : MemLp (fun η ↦ (φ : PontryaginDual K → ℂ) (dualAction τ h η * ω)) 2 ν := by
    let α : PontryaginDual K ≃ₜ PontryaginDual K := e.toHomeomorph.trans (Homeomorph.mulRight ω)
    have hmap : ν.map α = ((deltaH τ h : ℝ≥0)⁻¹) • ν := by
      have hm_r : Measurable (fun ξ : PontryaginDual K ↦ ξ * ω) :=
        (continuous_id.mul continuous_const).measurable
      rw [show (⇑α : PontryaginDual K → PontryaginDual K) = (fun ξ ↦ ξ * ω) ∘ e from rfl,
        ← Measure.map_map hm_r (map_continuous e).measurable,
        MeasureTheory.map_mulEquiv_eq_smul ν e,
        mulEquivHaarChar_dualAction_eq_deltaH, Measure.map_smul _ hm_r.aemeasurable,
        show (fun ξ : PontryaginDual K ↦ ξ * ω) = fun ξ ↦ ω * ξ from
          funext fun ξ ↦ mul_comm ξ ω, map_mul_left_eq_self ν ω]
    have hα_eq : ∀ η, (φ : PontryaginDual K → ℂ) (dualAction τ h η * ω) =
        (φ : PontryaginDual K → ℂ) (α η) := fun η ↦ congrArg (φ : PontryaginDual K → ℂ)
      (congrArg (· * ω) (SemidirectProduct.continuousMulEquivOfContinuousAction_apply _ h η).symm)
    have hasm := ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      ⟨α.continuous.measurable.aemeasurable, by
        rw [hmap]; exact Measure.AbsolutelyContinuous.smul_left .rfl _⟩
      ).congr (Eventually.of_forall fun η ↦ (hα_eq η).symm)
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hasm,
      ENNReal.toReal_ofNat]
    simp_rw [hα_eq]
    rw [(lintegral_map ((Lp.stronglyMeasurable φ).measurable.eNorm.pow_const (2 : ℝ))
      α.continuous.measurable).symm, hmap, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      ← lp_enorm_sq_lintegral]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  refine ⟨hφ_mem.integrable_mul ((Lp.memLp ψ).congr_norm
    (continuous_star.measurable.comp (Lp.stronglyMeasurable ψ).measurable).aestronglyMeasurable
    (Eventually.of_forall fun η ↦ (norm_star _).symm)), ?_⟩
  have hδ_pos : (0 : ℝ) < (deltaH τ h : ℝ≥0) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hinner : ⟪(schrodingerRep τ μK (mkGWH h k ω z) : E →L[ℂ] E) ψ, φ⟫_ℂ =
      ((z⁻¹ : Circle) : ℂ) * ((((deltaH τ h : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        PontryaginDual.l1FourierTransform ν g (PontryaginDual.evalEquiv K (τ h⁻¹ k)) := by
    rw [inner_schrodingerRep_apply]
    simp only [gwhH_mkGWH, gwhK_mkGWH, gwhOmega_mkGWH, gwhZ_mkGWH]
    rw [← integral_mul_left_eq_self _ ω]
    have hsimp1 : (fun ξ : PontryaginDual K ↦
        star (((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (z : ℂ) *
            (((ω * ξ) k : Circle) : ℂ) * star ((ω k : Circle) : ℂ) *
            (ψ : PontryaginDual K → ℂ) (dualAction τ h⁻¹ ((ω * ξ) * ω⁻¹))) *
          (φ : PontryaginDual K → ℂ) (ω * ξ)) =
        fun ξ : PontryaginDual K ↦
          (((z⁻¹ : Circle) : ℂ) * ((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
            ((φ : PontryaginDual K → ℂ) (ξ * ω) *
              star ((ψ : PontryaginDual K → ℂ) (dualAction τ h⁻¹ ξ)) *
              star ((ξ k : Circle) : ℂ)) := funext fun ξ ↦ by
      have hz : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
        rw [RCLike.star_def, Circle.coe_inv_eq_conj]
      rw [show (ω * ξ) * ω⁻¹ = ξ by rw [mul_comm ω ξ, mul_inv_cancel_right],
        show ((ω * ξ) k : Circle) = ω k * ξ k from rfl, Circle.coe_mul,
        show ((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (z : ℂ) *
            (((ω k : Circle) : ℂ) * ((ξ k : Circle) : ℂ)) * star ((ω k : Circle) : ℂ) =
          ((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (z : ℂ) * ((ξ k : Circle) : ℂ) *
            (((ω k : Circle) : ℂ) * star ((ω k : Circle) : ℂ)) by ring,
        circle_mul_star (ω k), mul_one, mul_comm ω ξ]
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, hz]; ring
    rw [hsimp1, integral_const_mul]
    have hch := MeasureTheory.integral_comp_mulEquiv ν e (fun ξ : PontryaginDual K ↦
      (φ : PontryaginDual K → ℂ) (ξ * ω) *
        star ((ψ : PontryaginDual K → ℂ) (dualAction τ h⁻¹ ξ)) * star ((ξ k : Circle) : ℂ))
    rw [mulEquivHaarChar_dualAction_eq_deltaH] at hch
    have hch' : ∫ ξ : PontryaginDual K, (φ : PontryaginDual K → ℂ) (ξ * ω) *
          star ((ψ : PontryaginDual K → ℂ) (dualAction τ h⁻¹ ξ)) * star ((ξ k : Circle) : ℂ) ∂ν =
        ((deltaH τ h : ℝ≥0) : ℝ) • ∫ η : PontryaginDual K, (φ : PontryaginDual K → ℂ) (e η * ω) *
          star ((ψ : PontryaginDual K → ℂ) (dualAction τ h⁻¹ (e η))) *
          star (((e η) k : Circle) : ℂ) ∂ν := by
      rw [hch, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
    rw [hch', Complex.real_smul, show (fun η : PontryaginDual K ↦
        (φ : PontryaginDual K → ℂ) (e η * ω) *
          star ((ψ : PontryaginDual K → ℂ) (dualAction τ h⁻¹ (e η))) *
          star (((e η) k : Circle) : ℂ)) =
        fun η ↦ g η * star ((PontryaginDual.evalEquiv K (τ h⁻¹ k) η : Circle) : ℂ) from
      funext fun η ↦ by
        have he1 : e η = dualAction τ h η :=
          SemidirectProduct.continuousMulEquivOfContinuousAction_apply (dualAction τ) h η
        have he2 : dualAction τ h⁻¹ (dualAction τ h η) = η := by
          rw [dualAction_apply, dualAction_apply, dualChar_inv_apply]
        have he3 : dualAction τ h η k = PontryaginDual.evalEquiv K (τ h⁻¹ k) η := by
          rw [dualAction_apply_apply, PontryaginDual.evalEquiv_apply]
        dsimp only [g]; rw [he1, he2, he3], ← PontryaginDual.l1FourierTransform_def]
    have hpow : (((deltaH τ h : ℝ≥0) : ℝ) : ℂ) *
        ((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) =
        ((((deltaH τ h : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      nth_rw 1 [← Real.rpow_one ((deltaH τ h : ℝ≥0) : ℝ)]
      rw [← Real.rpow_add hδ_pos]; norm_num
    calc ((z⁻¹ : Circle) : ℂ) * ((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          ((((deltaH τ h : ℝ≥0) : ℝ) : ℂ) *
            PontryaginDual.l1FourierTransform ν g (PontryaginDual.evalEquiv K (τ h⁻¹ k)))
      _ = ((z⁻¹ : Circle) : ℂ) * ((((deltaH τ h : ℝ≥0) : ℝ) : ℂ) *
            ((((deltaH τ h : ℝ≥0) : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
          PontryaginDual.l1FourierTransform ν g (PontryaginDual.evalEquiv K (τ h⁻¹ k)) := by ring
      _ = _ := by rw [hpow]
  rw [hinner, eNorm_mul, eNorm_mul, show ‖((z⁻¹ : Circle) : ℂ)‖ₑ = 1 by simp, one_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hδ_pos.le _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ_pos.le _) (by norm_num),
    ← Real.rpow_mul hδ_pos.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_coe_nnreal]

omit [MeasurableSpace H] [BorelSpace H] in
private theorem lintegral_schrodingerRep_mkGWH_k (μK : Measure K) [μK.IsHaarMeasure]
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) (h : H) (ω : PontryaginDual K) :
    let ν := PontryaginDual.dualMeasure μK
    let E := Lp ℂ 2 ν
    ∫⁻ k : K, ‖⟪(schrodingerRep τ μK (mkGWH h k ω 1) : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μK =
      ∫⁻ η : PontryaginDual K,
        ‖(φ : PontryaginDual K → ℂ) (dualAction τ h η * ω)‖ₑ ^ (2 : ℝ) *
          ‖(ψ : PontryaginDual K → ℂ) η‖ₑ ^ (2 : ℝ) ∂ν := by
  intro ν E
  let g : PontryaginDual K → ℂ := fun η ↦
    (φ : PontryaginDual K → ℂ) (dualAction τ h η * ω) * star ((ψ : PontryaginDual K → ℂ) η)
  obtain ⟨hg_int, _⟩ := inner_schrodingerRep_mkGWH_eq_l1FourierTransform τ μK φ ψ h 1 ω 1
  rw [show (fun k : K ↦ ‖⟪(schrodingerRep τ μK (mkGWH h k ω 1) : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ)) =
      fun k : K ↦ ((deltaH τ h : ℝ≥0) : ℝ≥0∞) *
        ‖PontryaginDual.l1FourierTransform ν g (PontryaginDual.evalEquiv K (τ h⁻¹ k))‖ₑ ^ (2 : ℝ)
      from funext fun k ↦ (inner_schrodingerRep_mkGWH_eq_l1FourierTransform τ μK φ ψ h k ω 1).2,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  let eK := SemidirectProduct.continuousMulEquivOfContinuousAction τ h⁻¹
  have hch := MeasureTheory.lintegral_comp_mulEquiv μK eK (fun k : K ↦
    ‖PontryaginDual.l1FourierTransform ν g (PontryaginDual.evalEquiv K k)‖ₑ ^ (2 : ℝ))
  rw [show (fun k : K ↦ ‖PontryaginDual.l1FourierTransform ν g
      (PontryaginDual.evalEquiv K (eK k))‖ₑ ^ (2 : ℝ)) =
      fun k : K ↦ ‖PontryaginDual.l1FourierTransform ν g
        (PontryaginDual.evalEquiv K (τ h⁻¹ k))‖ₑ ^ (2 : ℝ) from
    funext fun k ↦ by rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply]] at hch
  have hval := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (val_deltaH_apply τ h⁻¹)
  rw [map_inv, Units.val_inv_eq_inv_val, ENNReal.coe_inv (Units.ne_zero _)] at hval
  rw [hch, ← hval, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr (Units.ne_zero _)) ENNReal.coe_ne_top, one_mul]
  let _ : MeasurableSpace (PontryaginDual (PontryaginDual K)) := borel _
  have _ : BorelSpace (PontryaginDual (PontryaginDual K)) := ⟨rfl⟩
  rw [show ∫⁻ k : K, ‖PontryaginDual.l1FourierTransform ν g
        (PontryaginDual.evalEquiv K k)‖ₑ ^ (2 : ℝ) ∂μK =
      ∫⁻ Φ : PontryaginDual (PontryaginDual K), ‖PontryaginDual.l1FourierTransform ν g Φ‖ₑ ^ (2 : ℝ)
        ∂(PontryaginDual.dualMeasure ν) by
    rw [PontryaginDual.dualMeasure_dualMeasure μK]
    exact (lintegral_map ((continuous_eNorm.comp
      (PontryaginDual.continuous_l1FourierTransform hg_int)).measurable.pow_const (2 : ℝ))
      (PontryaginDual.evalEquiv K).continuous.measurable).symm,
    PontryaginDual.lintegral_enorm_sq_l1FourierTransform_eq ν hg_int]
  refine lintegral_congr fun η ↦ ?_
  rw [eNorm_mul, show ‖star ((ψ : PontryaginDual K → ℂ) η)‖ₑ =
      ‖(ψ : PontryaginDual K → ℂ) η‖ₑ by simp, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

omit [MeasurableSpace H] [BorelSpace H] in
private theorem lintegral_schrodingerRep_mkGWH_omega_k (μK : Measure K) [μK.IsHaarMeasure]
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) (h : H) :
    let ν := PontryaginDual.dualMeasure μK
    let E := Lp ℂ 2 ν
    ∫⁻ ω : PontryaginDual K, ∫⁻ k : K,
        ‖⟪(schrodingerRep τ μK (mkGWH h k ω 1) : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μK ∂ν =
      ENNReal.ofReal (‖φ‖ ^ 2) * ENNReal.ofReal (‖ψ‖ ^ 2) := by
  intro ν E
  rw [lintegral_congr fun ω ↦ lintegral_schrodingerRep_mkGWH_k τ μK φ ψ h ω]
  have hm_ωη : Measurable (fun p : PontryaginDual K × PontryaginDual K ↦
      ‖(φ : PontryaginDual K → ℂ) (dualAction τ h p.2 * p.1)‖ₑ ^ (2 : ℝ) *
        ‖(ψ : PontryaginDual K → ℂ) p.2‖ₑ ^ (2 : ℝ)) :=
    (((Lp.stronglyMeasurable φ).measurable.comp
      (((SemidirectProduct.ContinuousAction.continuous_mulAut (φ := dualAction τ) h).comp
        continuous_snd).mul continuous_fst).measurable).eNorm.pow_const (2 : ℝ)).mul
      (((Lp.stronglyMeasurable ψ).measurable.comp measurable_snd).eNorm.pow_const (2 : ℝ))
  rw [lintegral_lintegral_swap hm_ωη.aemeasurable, lintegral_congr fun η ↦ by
      have hm_mul : Measurable (fun ξ : PontryaginDual K ↦ dualAction τ h η * ξ) :=
        (continuous_const.mul continuous_id).measurable
      have hm_φ : Measurable (fun ξ : PontryaginDual K ↦
          ‖(φ : PontryaginDual K → ℂ) (dualAction τ h η * ξ)‖ₑ ^ (2 : ℝ)) :=
        (((Lp.stronglyMeasurable φ).measurable.comp hm_mul).eNorm).pow_const (2 : ℝ)
      rw [lintegral_mul_const _ hm_φ, lintegral_mul_left_eq_self
        (fun ξ : PontryaginDual K ↦ ‖(φ : PontryaginDual K → ℂ) ξ‖ₑ ^ (2 : ℝ)) (dualAction τ h η),
        ← lp_enorm_sq_lintegral],
    lintegral_const_mul _ ((Lp.stronglyMeasurable ψ).measurable.eNorm.pow_const (2 : ℝ)),
    ← lp_enorm_sq_lintegral]

/-- **General $L^2$-orthogonality identity in $\mathbb{R}_{\ge 0}^\infty$** (Theorem 3.1 core):
for all locally compact Hausdorff groups $H, K$ ($K$ abelian, second-countable) and any left Haar
measures $\mu_K, \mu_H$,
$$\int_{\mathbb{H}(G_\tau)} |\langle \varphi, \pi(x)\psi\rangle|^2 \, d\mu_{\mathbb{H}(G_\tau)}(x)
  = \|\varphi\|_2^2 \, \|\psi\|_2^2 \, \mu_H(H).$$ -/
theorem lintegral_norm_sq_inner_schrodingerRep
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [SigmaFinite μH]
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    ∫⁻ x : GWHGroup H K τ,
        ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
            Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ)
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) =
      ENNReal.ofReal (‖φ‖ ^ 2) * ENNReal.ofReal (‖ψ‖ ^ 2) * μH Set.univ := by
  let ν := PontryaginDual.dualMeasure μK
  let E := Lp ℂ 2 ν
  let μT := TauCeti.haarProb Circle
  let F₀ : PontryaginDual K × (K × H) → ℝ≥0∞ := fun q ↦
    ‖⟪(schrodingerRep τ μK (mkGWH q.2.2 q.2.1 q.1 1) : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ)
  have hF₀_meas : Measurable F₀ := by
    have harg : Continuous (fun q : PontryaginDual K × (K × H) ↦
        mkGWH (τ := τ) q.2.2 q.2.1 q.1 1) := by
      rw [show (fun q : PontryaginDual K × (K × H) ↦ mkGWH (τ := τ) q.2.2 q.2.1 q.1 1) =
          (gwhHomeomorphProd (τ := τ)).symm ∘
            (fun q : PontryaginDual K × (K × H) ↦ ((q.1, (1 : Circle)), q.2)) from
        funext fun q ↦ (gwhHomeomorphProd_symm_apply ((q.1, (1 : Circle)), q.2)).symm]
      exact (gwhHomeomorphProd (τ := τ)).symm.continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    exact (continuous_eNorm.comp
      (((continuous_schrodingerRep_apply τ μK ψ).comp harg).inner
        continuous_const)).measurable.pow_const (2 : ℝ)
  have hF_meas : Measurable (fun p : (PontryaginDual K × Circle) × (K × H) ↦ F₀ (p.1.1, p.2)) :=
    hF₀_meas.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable
  have hmap : ∫⁻ x : GWHGroup H K τ,
        ‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) ∂(gwhHaarMeasure τ ν μK μH) =
      ∫⁻ p : (PontryaginDual K × Circle) × (K × H), F₀ (p.1.1, p.2)
        ∂((ν.prod μT).prod (μK.prod μH)) := by
    rw [← map_gwhHomeomorphProd_gwhHaarMeasure τ ν μK μH,
      lintegral_map hF_meas (gwhHomeomorphProd (τ := τ)).continuous.measurable]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Function.comp_apply, F₀]; rw [gwhHomeomorphProd_apply]
    have h1 := (inner_schrodingerRep_mkGWH_eq_l1FourierTransform τ μK φ ψ
      (gwhH x) (gwhK x) (gwhOmega x) (gwhZ x)).2
    have h2 := (inner_schrodingerRep_mkGWH_eq_l1FourierTransform τ μK φ ψ
      (gwhH x) (gwhK x) (gwhOmega x) 1).2
    rw [mkGWH_eta] at h1; exact h1.trans h2.symm
  rw [hmap, lintegral_prod_symm _ hF_meas.aemeasurable,
    lintegral_congr fun q ↦ show (∫⁻ r : PontryaginDual K × Circle, F₀ (r.1, q) ∂(ν.prod μT)) =
        ∫⁻ ω : PontryaginDual K, F₀ (ω, q) ∂ν from by
      have hq_map : Measurable (fun r : PontryaginDual K × Circle ↦ (r.1, q)) :=
        (continuous_fst.prodMk continuous_const).measurable
      have hq : Measurable (fun r : PontryaginDual K × Circle ↦ F₀ (r.1, q)) :=
        hF₀_meas.comp hq_map
      rw [lintegral_prod (fun r : PontryaginDual K × Circle ↦ F₀ (r.1, q)) hq.aemeasurable]
      exact lintegral_congr fun ω ↦ by dsimp only; rw [lintegral_const, measure_univ, mul_one],
    lintegral_prod_symm (fun q : K × H ↦ ∫⁻ ω : PontryaginDual K, F₀ (ω, q) ∂ν)
      hF₀_meas.lintegral_prod_left'.aemeasurable,
    lintegral_congr fun h ↦ show (∫⁻ k : K, ∫⁻ ω : PontryaginDual K, F₀ (ω, (k, h)) ∂ν ∂μK) =
        ENNReal.ofReal (‖φ‖ ^ 2) * ENNReal.ofReal (‖ψ‖ ^ 2) from by
      have hm_p : Measurable (fun p : K × PontryaginDual K ↦ (p.2, (p.1, h))) :=
        (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)).measurable
      have hs : Measurable (fun p : K × PontryaginDual K ↦ F₀ (p.2, (p.1, h))) :=
        hF₀_meas.comp hm_p
      rw [lintegral_lintegral_swap hs.aemeasurable]
      exact lintegral_schrodingerRep_mkGWH_omega_k τ μK φ ψ h,
    lintegral_const]

/-- For finite left Haar measure on $H$, matrix coefficients of `schrodingerRep` are square-
integrable on $\mathbb{H}(G_\tau)$ with integral $\|\varphi\|_2^2 \|\psi\|_2^2 \mu_H(H)$. -/
theorem integrable_norm_sq_inner_schrodingerRep_of_lt_top
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [SigmaFinite μH] (hH : μH Set.univ < ⊤)
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    Integrable (fun x : GWHGroup H K τ ↦
        ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
            Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ∧
      ∫ x : GWHGroup H K τ,
          ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
              Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2
          ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) =
        ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 * μH.real Set.univ := by
  let E := Lp ℂ 2 (PontryaginDual.dualMeasure μK)
  have hcont : Continuous
      (fun x : GWHGroup H K τ ↦ ‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ ^ 2) :=
    ((continuous_schrodingerRep_apply τ μK ψ).inner continuous_const).norm.pow 2
  have heq : (fun x : GWHGroup H K τ ↦
        ENNReal.ofReal (‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ ^ 2)) =
      fun x : GWHGroup H K τ ↦ ‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) :=
    funext fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two]
  have hfin : ∫⁻ x : GWHGroup H K τ,
      ‖‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ ^ 2‖ₑ
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) < ⊤ := by
    rw [show (fun x : GWHGroup H K τ ↦ ‖‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ ^ 2‖ₑ) =
        fun x ↦ ‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) from
      funext fun x ↦ by rw [Real.eNorm_of_nonneg (sq_nonneg _)]; exact congrFun heq x,
      lintegral_norm_sq_inner_schrodingerRep τ μK μH φ ψ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hH
  refine ⟨⟨hcont.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hcont.aestronglyMeasurable, heq, lintegral_norm_sq_inner_schrodingerRep τ μK μH φ ψ,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)]; rfl

/-- Normalized forward orthogonality identity for any Haar measure with $\mu_H(H) = 1$. -/
theorem integral_norm_sq_inner_schrodingerRep_of_univ_eq_one
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [SigmaFinite μH] (hH1 : μH Set.univ = 1)
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    Integrable (fun x : GWHGroup H K τ ↦
        ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
            Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ∧
      ∫ x : GWHGroup H K τ,
          ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
              Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2
          ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) =
        ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  obtain ⟨hint, heq⟩ := integrable_norm_sq_inner_schrodingerRep_of_lt_top τ μK μH
    (by rw [hH1]; exact ENNReal.one_lt_top) φ ψ
  refine ⟨hint, ?_⟩; rw [heq, Measure.real_def, hH1, ENNReal.toReal_one, mul_one]

/-- Normalized forward orthogonality identity for `[CompactSpace H]` with `TauCeti.haarProb H`. -/
theorem integral_norm_sq_inner_schrodingerRep_haarProb [CompactSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    Integrable (fun x : GWHGroup H K τ ↦
        ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
            Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK (TauCeti.haarProb H)) ∧
      ∫ x : GWHGroup H K τ,
          ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
              Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2
          ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK (TauCeti.haarProb H)) =
        ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 :=
  integral_norm_sq_inner_schrodingerRep_of_univ_eq_one τ μK (TauCeti.haarProb H) measure_univ φ ψ

/-- If a single nonzero matrix coefficient of `schrodingerRep` lies in $L^2(\mathbb{H}(G_\tau))$,
then $H$ is compact. -/
theorem compactSpace_of_memLp_inner_schrodingerRep [LocallyCompactSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH]
    {φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)} (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (hmem : MemLp (fun x : GWHGroup H K τ ↦
        ⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
            Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ)
      2 (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH)) :
    CompactSpace H := by
  let E := Lp ℂ 2 (PontryaginDual.dualMeasure μK)
  have hlt_top : ∫⁻ x : GWHGroup H K τ,
      ‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) ψ, φ⟫_ℂ‖ₑ ^ (2 : ℝ)
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) < ⊤ := by
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hmem.aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
  rw [lintegral_norm_sq_inner_schrodingerRep] at hlt_top
  have hprod_ne : ENNReal.ofReal (‖φ‖ ^ 2) * ENNReal.ofReal (‖ψ‖ ^ 2) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hφ))).ne'
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hψ))).ne'
  refine (MeasureTheory.compactSpace_iff_haar_univ_lt_top μH).mpr ?_
  by_contra htop
  rw [top_le_iff.mp (not_lt.mp htop), ENNReal.mul_top hprod_ne] at hlt_top
  exact lt_irrefl ⊤ hlt_top

/-- **Theorem 3.1** (`ssquar.int._GWH.tex`, Eq. (3.2)): under $\mu_H(H) = 1$
when $H$ is compact, the orthogonality relation holds for all $\varphi, \psi \in L^2(\widehat{K})$
if and only if $H$ is compact. -/
theorem schrodingerRep_orthogonality_iff_compactSpace [LocallyCompactSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH]
    (hnorm : CompactSpace H → μH Set.univ = 1) :
    (∀ φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK),
      Integrable (fun x : GWHGroup H K τ ↦
          ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
              Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2)
          (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ∧
        ∫ x : GWHGroup H K τ,
            ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
                Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2
            ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) =
          ‖φ‖ ^ 2 * ‖ψ‖ ^ 2) ↔
      CompactSpace H := by
  refine ⟨fun h ↦ ?_, fun hH φ ψ ↦
    integral_norm_sq_inner_schrodingerRep_of_univ_eq_one τ μK μH (hnorm hH) φ ψ⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_ne_zero_lp_pontryaginDual μK
  exact compactSpace_of_memLp_inner_schrodingerRep τ μK μH hφ₀ hφ₀ <|
    (memLp_two_iff_integrable_sq_norm ((continuous_schrodingerRep_apply τ μK φ₀).inner
      continuous_const).aestronglyMeasurable).mpr (h φ₀ φ₀).1

end Theorem31

/-! ### 3. Corollary 3.2: Irreducibility for Compact $H$ -/

section Corollary32

/-- Topological irreducibility of a unitary representation $\pi : G \to U(E)$: the only closed
$\pi$-invariant $\mathbb{C}$-submodules of $E$ are $\bot$ and $\top$. -/
def IsIrreducibleUnitaryRep {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) : Prop :=
  ∀ M : Submodule ℂ E, IsClosed (M : Set E) →
    (∀ g : G, ∀ v ∈ M, (π g : E →L[ℂ] E) v ∈ M) → M = ⊥ ∨ M = ⊤

/-- Definitional characterization of `IsIrreducibleUnitaryRep`. -/
theorem isIrreducibleUnitaryRep_def {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) :
    IsIrreducibleUnitaryRep π ↔
      ∀ M : Submodule ℂ E, IsClosed (M : Set E) →
        (∀ g : G, ∀ v ∈ M, (π g : E →L[ℂ] E) v ∈ M) → M = ⊥ ∨ M = ⊤ := by rfl

private theorem isIrreducible_schrodingerRep_of_lt_top
    {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH] (hH : μH Set.univ < ⊤) :
    IsIrreducibleUnitaryRep (schrodingerRep τ μK) := by
  let E := Lp ℂ 2 (PontryaginDual.dualMeasure μK)
  intro M hM_closed hM_inv
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have _ : CompleteSpace M := hM_closed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro ψ hψ_orth; rw [Submodule.mem_bot]
    have hzero : ∀ x : GWHGroup H K τ, ⟪(schrodingerRep τ μK x : E →L[ℂ] E) φ, ψ⟫_ℂ = 0 :=
      fun x ↦ Submodule.inner_right_of_mem_orthogonal (hM_inv x φ hφ_mem) hψ_orth
    have hprod := (integrable_norm_sq_inner_schrodingerRep_of_lt_top τ μK μH hH ψ φ).2
    rw [show ∫ x : GWHGroup H K τ, ‖⟪(schrodingerRep τ μK x : E →L[ℂ] E) φ, ψ⟫_ℂ‖ ^ 2
        ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) = 0 by simp [hzero]] at hprod
    have hμpos : μH.real Set.univ ≠ 0 :=
      (ENNReal.toReal_pos (isOpen_univ.measure_pos μH Set.univ_nonempty).ne' hH.ne).ne'
    have hψ_sq := ((mul_eq_zero.mp hprod.symm).resolve_right hμpos |>
      mul_eq_zero.mp).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hφ_ne)).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hψ_sq)

/-- **Corollary 3.2**: Whenever $H$ is compact, `schrodingerRep τ μK` is irreducible. -/
theorem isIrreducible_schrodingerRep_of_compactSpace
    {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H]
    [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]
    (μK : Measure K) [μK.IsHaarMeasure] :
    IsIrreducibleUnitaryRep (schrodingerRep τ μK) := by
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (GTau H K τ) := borel _; have _ : BorelSpace (GTau H K τ) := ⟨rfl⟩
  let _ : MeasurableSpace (GWHGroup H K τ) := borel _
  have _ : BorelSpace (GWHGroup H K τ) := ⟨rfl⟩
  exact isIrreducible_schrodingerRep_of_lt_top τ μK (TauCeti.haarProb H)
    (by rw [measure_univ]; exact ENNReal.one_lt_top)

end Corollary32

/-! ### 4. Square-Integrability, Admissible Wavelets, CWT, and Corollary 3.3 -/

section Corollary33

/-- An element $\psi \neq 0$ of $E$ is a wavelet vector for $\pi$ if all matrix coefficients
$g \mapsto \langle \pi(g)\psi, f \rangle$ lie in $L^2(G, \mu_G)$. -/
def IsWaveletVector {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) (ψ : E) : Prop :=
  ψ ≠ 0 ∧ ∀ f : E, MemLp (fun g : G ↦ ⟪(π g : E →L[ℂ] E) ψ, f⟫_ℂ) 2 μG

/-- Definitional characterization of `IsWaveletVector`. -/
theorem isWaveletVector_def {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) (ψ : E) :
    IsWaveletVector π μG ψ ↔
      ψ ≠ 0 ∧ ∀ f : E, MemLp (fun g : G ↦ ⟪(π g : E →L[ℂ] E) ψ, f⟫_ℂ) 2 μG := by rfl

/-- A unitary representation $\pi : G \to U(E)$ is **square-integrable** (`ssquar.int._GWH.tex`
lines 146–149, Eq. (3.3)) if it is irreducible and admits a wavelet vector $\psi \neq 0$. -/
def IsSquareIntegrableRep {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) : Prop :=
  IsIrreducibleUnitaryRep π ∧ ∃ ψ : E, IsWaveletVector π μG ψ

/-- Definitional characterization of `IsSquareIntegrableRep`. -/
theorem isSquareIntegrableRep_def {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) :
    IsSquareIntegrableRep π μG ↔ IsIrreducibleUnitaryRep π ∧ ∃ ψ : E, IsWaveletVector π μG ψ := by
  rfl

/-- An **admissible wavelet** for $\pi$ (`ssquar.int._GWH.tex`, line 150) is a unit wavelet
vector $\psi$. -/
def IsAdmissibleWavelet {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) (ψ : E) : Prop :=
  ‖ψ‖ = 1 ∧ IsWaveletVector π μG ψ

/-- Definitional characterization of `IsAdmissibleWavelet`. -/
theorem isAdmissibleWavelet_def {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) (ψ : E) :
    IsAdmissibleWavelet π μG ψ ↔ ‖ψ‖ = 1 ∧ IsWaveletVector π μG ψ := by rfl

/-- The **wavelet constant** $c_\psi = \int_G |\langle \pi(g)\psi, \psi\rangle|^2 \, d\mu_G(g)$.
-/
noncomputable def waveletConstant {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) (ψ : E) : ℝ :=
  ∫ g : G, ‖⟪(π g : E →L[ℂ] E) ψ, ψ⟫_ℂ‖ ^ 2 ∂μG

/-- Definitional unfolding of `waveletConstant`. -/
theorem waveletConstant_def {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : G →* unitary (E →L[ℂ] E)) (μG : Measure G) (ψ : E) :
    waveletConstant π μG ψ = ∫ g : G, ‖⟪(π g : E →L[ℂ] E) ψ, ψ⟫_ℂ‖ ^ 2 ∂μG := by rfl

section SchrodingerCWT

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- The **continuous wavelet transform** $W_\psi f(x) = \langle f, \pi(x)\psi \rangle$ for the
Schrödinger representation (`ssquar.int._GWH.tex`, line 151). -/
noncomputable def cwtSchrodinger (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (ψ f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) (x : GWHGroup H K τ) : ℂ :=
  ⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
      Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, f⟫_ℂ

/-- Definitional unfolding of `cwtSchrodinger`. -/
theorem cwtSchrodinger_def (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (ψ f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) (x : GWHGroup H K τ) :
    cwtSchrodinger τ μK ψ f x =
      ⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
          Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, f⟫_ℂ := by rfl

/-- Pointwise evaluation of `cwtSchrodinger`. -/
@[simp]
theorem cwtSchrodinger_apply (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (ψ f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) (x : GWHGroup H K τ) :
    cwtSchrodinger τ μK ψ f x =
      ⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
          Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, f⟫_ℂ := by rfl

/-- Continuity of $x \mapsto W_\psi f(x)$ on $\mathbb{H}(G_\tau)$. -/
theorem continuous_cwtSchrodinger (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (ψ f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    Continuous (cwtSchrodinger τ μK ψ f) :=
  (continuous_schrodingerRep_apply τ μK ψ).inner continuous_const

/-- Left-regular intertwining property of $W_\psi$ (`ssquar.int._GWH.tex`, line 151):
$W_\psi(\pi(y)f)(x) = W_\psi f(y^{-1} x)$. -/
theorem cwtSchrodinger_schrodingerRep (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular]
    (ψ f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) (x y : GWHGroup H K τ) :
    cwtSchrodinger τ μK ψ ((schrodingerRep τ μK y : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
        Lp ℂ 2 (PontryaginDual.dualMeasure μK)) f) x =
      cwtSchrodinger τ μK ψ f (y⁻¹ * x) := by
  let E := Lp ℂ 2 (PontryaginDual.dualMeasure μK)
  have h : (schrodingerRep τ μK x : E →L[ℂ] E) ψ =
      (schrodingerRep τ μK y : E →L[ℂ] E) ((schrodingerRep τ μK (y⁻¹ * x) : E →L[ℂ] E) ψ) := by
    rw [← schrodingerRep_mul_apply, mul_inv_cancel_left]
  rw [cwtSchrodinger_apply, cwtSchrodinger_apply, h]
  exact (Unitary.linearIsometryEquiv (schrodingerRep τ μK y)).inner_map_map _ _

end SchrodingerCWT

variable {H K : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
  (τ : H →* MulAut K) [SemidirectProduct.ContinuousAction τ]

/-- For a unit vector $\psi$ and $\mu_H(H) = 1$, the wavelet constant equals $c_\psi = 1$. -/
theorem waveletConstant_schrodingerRep_eq_one
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [SigmaFinite μH] (hH1 : μH Set.univ = 1)
    {ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)} (hψ : ‖ψ‖ = 1) :
    waveletConstant (schrodingerRep τ μK)
      (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ = 1 := by
  rw [waveletConstant_def,
    (integral_norm_sq_inner_schrodingerRep_of_univ_eq_one τ μK μH hH1 ψ ψ).2, hψ]; norm_num

/-- Isometry of $W_\psi$ into $L^2(\mathbb{H}(G_\tau))$ when $\|\psi\|_2 = 1$ and $\mu_H(H) = 1$.
-/
theorem norm_cwtSchrodinger_eq
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [SigmaFinite μH] (hH1 : μH Set.univ = 1)
    {ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK)} (hψ : ‖ψ‖ = 1)
    (f : Lp ℂ 2 (PontryaginDual.dualMeasure μK)) :
    MemLp (cwtSchrodinger τ μK ψ f) 2
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ∧
      ∫ x : GWHGroup H K τ, ‖cwtSchrodinger τ μK ψ f x‖ ^ 2
          ∂(gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) = ‖f‖ ^ 2 := by
  obtain ⟨hint, heq⟩ := integral_norm_sq_inner_schrodingerRep_of_univ_eq_one τ μK μH hH1 f ψ
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (continuous_cwtSchrodinger τ μK ψ f).aestronglyMeasurable).mpr hint, ?_⟩
  simp_rw [cwtSchrodinger_apply]; rw [heq, hψ, one_pow, mul_one]

/-- **Corollary 3.3**: `schrodingerRep τ μK` is square-integrable with respect to
`gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH` if and only if $H$ is compact. -/
theorem isSquareIntegrable_schrodingerRep_iff_compactSpace [LocallyCompactSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH] :
    IsSquareIntegrableRep (schrodingerRep τ μK)
      (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ↔ CompactSpace H := by
  refine ⟨fun ⟨_, ψ, hψ_ne, hψ_mem⟩ ↦
    compactSpace_of_memLp_inner_schrodingerRep τ μK μH hψ_ne hψ_ne (hψ_mem ψ), fun hH ↦ ?_⟩
  have hlt := (MeasureTheory.compactSpace_iff_haar_univ_lt_top μH).mp hH
  refine ⟨isIrreducible_schrodingerRep_of_lt_top τ μK μH hlt, ?_⟩
  obtain ⟨ψ, hψ_ne⟩ := exists_ne_zero_lp_pontryaginDual μK
  exact ⟨ψ, hψ_ne, fun f ↦ (memLp_two_iff_integrable_sq_norm
    ((continuous_schrodingerRep_apply τ μK ψ).inner continuous_const).aestronglyMeasurable).mpr
    (integrable_norm_sq_inner_schrodingerRep_of_lt_top τ μK μH hlt f ψ).1⟩

/-- Existence of an admissible wavelet for `schrodingerRep τ μK` whenever $H$ is compact. -/
theorem exists_isAdmissibleWavelet_of_compactSpace [CompactSpace H] [LocallyCompactSpace H]
    [MeasurableSpace (GTau H K τ)] [BorelSpace (GTau H K τ)]
    [MeasurableSpace (GWHGroup H K τ)] [BorelSpace (GWHGroup H K τ)]
    (μK : Measure K) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [SigmaFinite μH] :
    ∃ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK),
      IsAdmissibleWavelet (schrodingerRep τ μK)
        (gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH) ψ := by
  obtain ⟨ψ, hψ_norm⟩ := exists_unit_lp_pontryaginDual μK
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hψ_norm; norm_num at hψ_norm
  have hlt := (MeasureTheory.compactSpace_iff_haar_univ_lt_top μH).mp inferInstance
  exact ⟨ψ, hψ_norm, hψ_ne, fun f ↦ (memLp_two_iff_integrable_sq_norm
    ((continuous_schrodingerRep_apply τ μK ψ).inner continuous_const).aestronglyMeasurable).mpr
    (integrable_norm_sq_inner_schrodingerRep_of_lt_top τ μK μH hlt f ψ).1⟩

end Corollary33

/-! ### 5. Non-Vacuity Witness -/

section NonVacuity

/-- **Non-vacuity witness**: on $H = \mathbb{Z}/2\mathbb{Z}$, $K = \mathbb{R}$,
$\tau =$ `SemidirectProduct.realReflectionAction`, $\mu_K =$ `Measure.haar`,
$\mu_H =$ `TauCeti.haarProb H`, $L^2(\widehat{K})$ is nontrivial and Theorem 3.1,
Corollaries 3.2–3.3, and unit-constant admissible wavelets hold jointly. -/
theorem witness_realReflection_schrodingerRep :
    let H := Multiplicative (ZMod 2)
    let K := Multiplicative ℝ
    let τ := SemidirectProduct.realReflectionAction
    let _ : MeasurableSpace (PontryaginDual K) := borel _
    have _ : BorelSpace (PontryaginDual K) := ⟨rfl⟩
    let _ : MeasurableSpace (GTau H K τ) := borel _
    have _ : BorelSpace (GTau H K τ) := ⟨rfl⟩
    let _ : MeasurableSpace (GWHGroup H K τ) := borel _
    have _ : BorelSpace (GWHGroup H K τ) := ⟨rfl⟩
    let μK : Measure K := Measure.haar
    let μH : Measure H := TauCeti.haarProb H
    let μGWH := gwhHaarMeasure τ (PontryaginDual.dualMeasure μK) μK μH
    Nontrivial (Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ∧
      (∀ φ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK),
        Integrable (fun x : GWHGroup H K τ ↦
            ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
                Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2) μGWH ∧
          ∫ x : GWHGroup H K τ,
              ‖⟪(schrodingerRep τ μK x : Lp ℂ 2 (PontryaginDual.dualMeasure μK) →L[ℂ]
                  Lp ℂ 2 (PontryaginDual.dualMeasure μK)) ψ, φ⟫_ℂ‖ ^ 2 ∂μGWH =
            ‖φ‖ ^ 2 * ‖ψ‖ ^ 2) ∧
      IsIrreducibleUnitaryRep (schrodingerRep τ μK) ∧
      IsSquareIntegrableRep (schrodingerRep τ μK) μGWH ∧
      ∃ ψ : Lp ℂ 2 (PontryaginDual.dualMeasure μK),
        IsAdmissibleWavelet (schrodingerRep τ μK) μGWH ψ ∧
          waveletConstant (schrodingerRep τ μK) μGWH ψ = 1 := by
  intro H K τ _ _ _ _ _ _ μK μH μGWH
  obtain ⟨ψ₀, hψ₀_ne⟩ := exists_ne_zero_lp_pontryaginDual μK
  obtain ⟨ψ, hψ_adm⟩ := exists_isAdmissibleWavelet_of_compactSpace τ μK μH
  exact ⟨⟨⟨ψ₀, 0, hψ₀_ne⟩⟩, fun φ ψ₁ ↦ integral_norm_sq_inner_schrodingerRep_haarProb τ μK φ ψ₁,
    isIrreducible_schrodingerRep_of_compactSpace τ μK,
    (isSquareIntegrable_schrodingerRep_iff_compactSpace τ μK μH).mpr inferInstance,
    ψ, hψ_adm, waveletConstant_schrodingerRep_eq_one τ μK μH measure_univ hψ_adm.1⟩

end NonVacuity

end Papers.arxiv_2102_08719
