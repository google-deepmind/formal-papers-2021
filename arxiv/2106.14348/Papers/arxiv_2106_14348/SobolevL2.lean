module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianguo Huang, Haoqin Wang, Tao Zhou, "An
   augmented Lagrangian deep learning method for variational problems with essential boundary
   conditions", arXiv:2106.14348, https://arxiv.org/abs/2106.14348, DOI:
   https://doi.org/10.4208/cicp.OA-2021-0176. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.PDE.DirichletProblem

import PaperLib.Analysis.Sobolev.EuclideanFrontierTrace
import PaperLib.Analysis.Sobolev.LipschitzSobolevEmbedding
import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace

/-!
# Sobolev `W^{1,2} ↪ L⁴` Embeddings and `L²`-Reaction Energy Bounds (`1 ≤ d ≤ 4`)

Low-dimensional (`1 ≤ d ≤ 4`) Sobolev embedding `W^{1,2}(Ω) ↪ L⁴(Ω)` and `L¹`-integrability
and continuity bounds for `c(x) u(x) v(x)` with `c ∈ L²(Ω)` (`arXiv:2106.14348`, Section 2.2.1
line 242 and Section 2.2.3).

## Main declarations

* `Papers.arxiv_2106_14348.memLp_four_value_of_isBoundedLipschitzDomain`,
  `Papers.arxiv_2106_14348.integrable_value_pow_four_of_isBoundedLipschitzDomain`:
  `W^{1,2}(Ω) ↪ L⁴(Ω)` and `u⁴ ∈ L¹(Ω)` on bounded Lipschitz domains `Ω ⊆ ℝ^d` for `1 ≤ d ≤ 4`.
* `Papers.arxiv_2106_14348.integrable_mul_value_sq_of_memLp_two`,
  `Papers.arxiv_2106_14348.integrable_energyIntegrand_jetField_of_memLp_two`: `L¹(Ω)` integrability
  of `c * u * v` and the full elliptic energy density for `c ∈ L²(Ω)` (`1 ≤ d ≤ 4`).
* `Papers.arxiv_2106_14348.energyFormH1_zero_drift_eq_add`,
  `Papers.arxiv_2106_14348.energyFormH1_zero_drift_add_left`,
  `Papers.arxiv_2106_14348.energyFormH1_zero_drift_add_right`,
  `Papers.arxiv_2106_14348.exists_energyFormH1_bound_of_memLp_two`: bilinearity and joint
  continuity of `TauCeti.PDE.energyFormH1 A 0 c` on `W^{1,2}(Ω)` for `c ∈ L²(Ω)` (`1 ≤ d ≤ 4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_14348

open MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal

section SobolevL2

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {c : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num⟩

private lemma holderTriple_2_2_1 : ENNReal.HolderTriple 2 2 1 :=
  ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num⟩

private lemma exists_sobolevL4_bound
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : TauCeti.W1p volume Ω 2,
        MemLp (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ u : TauCeti.W1p volume Ω 2,
        (eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  by_cases hd_lt : d < 4
  · have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hsub : (2 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ + (d : ℝ≥0∞)⁻¹ := by
      have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd_cases with rfl | rfl | rfl
      · rw [← ENNReal.toReal_lt_toReal (by simp) (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩),
          ENNReal.toReal_add (by simp) (by simp)]
        simp only [Nat.cast_one, inv_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
          ENNReal.toReal_one]
        norm_num
      · rw [← ENNReal.toReal_lt_toReal (by simp) (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩),
          ENNReal.toReal_add (by simp) (by simp)]
        simp only [Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      · rw [← ENNReal.toReal_lt_toReal (by simp) (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩),
          ENNReal.toReal_add (by simp) (by simp)]
        simp only [Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
    obtain ⟨S, _, hS⟩ := SobolevTrace.exists_isCompactOperator_of_isBoundedLipschitzDomain_lp
      (q := (4 : ℝ≥0∞)) (by simp) hsub hΩ
    refine ⟨‖S‖, norm_nonneg S, fun u ↦ (Lp.memLp (S u)).ae_eq (hS u), fun u ↦ ?_⟩
    rw [eLpNorm_congr_ae (hS u).symm, ← MeasureTheory.Lp.norm_def]
    exact S.le_opNorm u
  · have hd_eq : d = 4 := by omega
    subst hd_eq
    obtain ⟨L, hLD, _⟩ :=
      TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
    have hexp : (4 : ℝ≥0∞)⁻¹ +
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [finrank_euclideanSpace_fin,
        ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      simp only [Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨TauCeti.one_le_of_inv_add_eq_inv hexp⟩
    obtain ⟨S, hS⟩ := TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomainWith_image
      (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv (p := 2) (pstar := 4)
      (by simp) hexp hLD
      (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ)
    refine ⟨‖S‖, norm_nonneg S, fun u ↦ (Lp.memLp (S u)).ae_eq (hS u), fun u ↦ ?_⟩
    rw [eLpNorm_congr_ae (hS u).symm, ← MeasureTheory.Lp.norm_def]
    exact S.le_opNorm u

/-- For `1 ≤ d ≤ 4` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, every `u ∈ W^{1,2}(Ω)` satisfies
`u ∈ L⁴(Ω)` by the Sobolev embedding. -/
theorem memLp_four_value_of_isBoundedLipschitzDomain
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.W1p volume Ω 2) :
    MemLp (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (exists_sobolevL4_bound hd hd4 hΩ).choose_spec.2.1 u

/-- For `1 ≤ d ≤ 4` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, `u^4 ∈ L¹(Ω)` for every
`u ∈ W^{1,2}(Ω)`. -/
theorem integrable_value_pow_four_of_isBoundedLipschitzDomain
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 4)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hu4 := memLp_four_value_of_isBoundedLipschitzDomain hd hd4 hΩ u
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_4_4_2
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
  have hu2 : MemLp (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value u x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hu4.fun_mul hu4
  have hpow : (fun x ↦ (TauCeti.W1p.value u x) ^ 4) =
      fun x ↦ (TauCeti.W1p.value u x * TauCeti.W1p.value u x) *
        (TauCeti.W1p.value u x * TauCeti.W1p.value u x) := by
    ext x; ring
  rw [hpow]
  exact memLp_one_iff_integrable.mp (hu2.fun_mul hu2)

private lemma exists_massForm_bound_of_memLp_two
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u v : TauCeti.W1p volume Ω 2,
        Integrable (fun x ↦ c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ u v : TauCeti.W1p volume Ω 2,
        |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x| ≤ C * ‖u‖ * ‖v‖) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨C_S, hC_S, hmem, hbd⟩ := exists_sobolevL4_bound hd hd4 hΩ
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_4_4_2
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_2_2_1
  refine ⟨(eLpNorm c 2 μ).toReal * C_S ^ 2, mul_nonneg ENNReal.toReal_nonneg (sq_nonneg C_S),
    ?_, ?_⟩
  · intro u v
    have huv : MemLp (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x) 2 μ :=
      (hmem u).fun_mul (hmem v)
    have hcuv : MemLp (fun x ↦ c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x) 1 μ := by
      simpa only [mul_assoc] using hc.fun_mul huv
    exact memLp_one_iff_integrable.mp hcuv
  · intro u v
    have huv : MemLp (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x) 2 μ :=
      (hmem u).fun_mul (hmem v)
    have hnorm_le : |∫ x, c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x ∂μ| ≤
        ∫ x, ‖c x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)‖ ∂μ := by
      simpa only [Real.norm_eq_abs, mul_assoc] using
        norm_integral_le_integral_norm
          (fun x ↦ c x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x))
    have hcuv : MemLp (fun x ↦ c x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)) 1 μ :=
      hc.fun_mul huv
    have heLp1 : (∫ x, ‖c x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)‖ ∂μ) =
        (eLpNorm (fun x ↦ c x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)) 1 μ).toReal := by
      rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm,
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hcuv.aestronglyMeasurable.norm)]
      · refine congrArg ENNReal.toReal (lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
        dsimp only
        rw [ofReal_norm]
      · exact hcuv.aestronglyMeasurable
    have hholder1 :
        eLpNorm (fun x ↦ c x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)) 1 μ ≤
          eLpNorm c 2 μ * eLpNorm (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x) 2 μ := by
      change eLpNorm (c • fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x) 1 μ ≤ _
      exact MeasureTheory.eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (r := 1) zero_lt_one
    have hholder2 :
        eLpNorm (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x) 2 μ ≤
          eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ *
            eLpNorm (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ := by
      change eLpNorm ((TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) •
          (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ)) 2 μ ≤ _
      exact MeasureTheory.eLpNorm_smul_le_mul_eLpNorm_of_pos
        (p := 4) (q := 4) (r := 2) (by norm_num)
    have hprod_ne_top :
        eLpNorm c 2 μ *
          (eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ *
            eLpNorm (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ) ≠ ⊤ :=
      ENNReal.mul_ne_top hc.eLpNorm_ne_top
        (ENNReal.mul_ne_top (hmem u).eLpNorm_ne_top (hmem v).eLpNorm_ne_top)
    have htoReal := ENNReal.toReal_mono hprod_ne_top (hholder1.trans (mul_le_mul' le_rfl hholder2))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at htoReal
    have hmul_bd :
        (eLpNorm c 2 μ).toReal *
          ((eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ).toReal *
            (eLpNorm (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ).toReal) ≤
        (eLpNorm c 2 μ).toReal * ((C_S * ‖u‖) * (C_S * ‖v‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hbd u) (hbd v) ENNReal.toReal_nonneg (mul_nonneg hC_S (norm_nonneg u)))
        ENNReal.toReal_nonneg
    calc
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x|
          ≤ (eLpNorm (fun x ↦ c x * (TauCeti.W1p.value u x * TauCeti.W1p.value v x)) 1 μ).toReal :=
            hnorm_le.trans_eq heLp1
      _ ≤ (eLpNorm c 2 μ).toReal *
            ((eLpNorm (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ).toReal *
              (eLpNorm (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) 4 μ).toReal) := htoReal
      _ ≤ (eLpNorm c 2 μ).toReal * ((C_S * ‖u‖) * (C_S * ‖v‖)) := hmul_bd
      _ = (eLpNorm c 2 μ).toReal * C_S ^ 2 * ‖u‖ * ‖v‖ := by ring

/-- For `1 ≤ d ≤ 4` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, if `c ∈ L²(Ω)`, then
`c * u * v ∈ L¹(Ω)` for all `u, v ∈ W^{1,2}(Ω)`. -/
theorem integrable_mul_value_sq_of_memLp_two
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (exists_massForm_bound_of_memLp_two hd hd4 hΩ hc).choose_spec.2.1 u v

/-- For `1 ≤ d ≤ 4` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, if `A` has essentially bounded
energy integrand and `c ∈ L²(Ω)`, then the full pointwise elliptic energy density
`energyIntegrand (A x) 0 (c x) (jetField u x) (jetField v x)` is integrable on `Ω`. -/
theorem integrable_energyIntegrand_jetField_of_memLp_two
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 (c x)
        (TauCeti.PDE.jetField u x) (TauCeti.PDE.jetField v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hp := TauCeti.PDE.integrable_energyIntegrand_jetField hA u v
  have hm := integrable_mul_value_sq_of_memLp_two hd hd4 hΩ hc u v
  refine (hp.add hm).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, inner_zero_left, zero_mul, add_zero]

/-- Additive splitting of `TauCeti.PDE.energyFormH1 A 0 c u v` into principal and `L²`-reaction
parts when `1 ≤ d ≤ 4` and `c ∈ L²(Ω)`. -/
theorem energyFormH1_zero_drift_eq_add
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 A 0 c u v =
      TauCeti.PDE.energyFormH1 A 0 0 u v +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x := by
  rw [TauCeti.PDE.energyFormH1_def, TauCeti.PDE.energyFormH1_def]
  simp only [Pi.zero_apply]
  have hp := TauCeti.PDE.integrable_energyIntegrand_jetField hA u v
  have hm := integrable_mul_value_sq_of_memLp_two hd hd4 hΩ hc u v
  rw [← integral_add hp hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, inner_zero_left, zero_mul, add_zero]

/-- Left additivity of `TauCeti.PDE.energyFormH1 A 0 c` for `1 ≤ d ≤ 4` and `c ∈ L²(Ω)`. -/
theorem energyFormH1_zero_drift_add_left
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₁ u₂ v : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 A 0 c (u₁ + u₂) v =
      TauCeti.PDE.energyFormH1 A 0 c u₁ v + TauCeti.PDE.energyFormH1 A 0 c u₂ v := by
  have hadd :
      TauCeti.PDE.energyFormH1 A 0 0 (u₁ + u₂) v =
        TauCeti.PDE.energyFormH1 A 0 0 u₁ v + TauCeti.PDE.energyFormH1 A 0 0 u₂ v :=
    TauCeti.PDE.energyFormH1_add_left hA u₁ v u₂
  rw [energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc,
    energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc,
    energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc, hadd]
  have hmass :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value (u₁ + u₂) x * TauCeti.W1p.value v x) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u₁ x * TauCeti.W1p.value v x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u₂ x * TauCeti.W1p.value v x) := by
    rw [← integral_add (integrable_mul_value_sq_of_memLp_two hd hd4 hΩ hc u₁ v)
      (integrable_mul_value_sq_of_memLp_two hd hd4 hΩ hc u₂ v)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_add_ae u₁ u₂] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [hmass]; ring

/-- Right additivity of `TauCeti.PDE.energyFormH1 A 0 c` for `1 ≤ d ≤ 4` and `c ∈ L²(Ω)`. -/
theorem energyFormH1_zero_drift_add_right
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v₁ v₂ : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 A 0 c u (v₁ + v₂) =
      TauCeti.PDE.energyFormH1 A 0 c u v₁ + TauCeti.PDE.energyFormH1 A 0 c u v₂ := by
  have hadd :
      TauCeti.PDE.energyFormH1 A 0 0 u (v₁ + v₂) =
        TauCeti.PDE.energyFormH1 A 0 0 u v₁ + TauCeti.PDE.energyFormH1 A 0 0 u v₂ :=
    TauCeti.PDE.energyFormH1_add_right hA u v₁ v₂
  rw [energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc,
    energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc,
    energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc, hadd]
  have hmass :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value (v₁ + v₂) x) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value v₁ x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        c x * TauCeti.W1p.value u x * TauCeti.W1p.value v₂ x) := by
    rw [← integral_add (integrable_mul_value_sq_of_memLp_two hd hd4 hΩ hc u v₁)
      (integrable_mul_value_sq_of_memLp_two hd hd4 hΩ hc u v₂)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [hmass]; ring

/-- Joint operator-norm continuity bound for `TauCeti.PDE.energyFormH1 A 0 c` when `1 ≤ d ≤ 4`
and `c ∈ L²(Ω)`. -/
theorem exists_energyFormH1_bound_of_memLp_two
    (hd : 0 < d) (hd4 : d ≤ 4)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hA : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc : MemLp c 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ C : ℝ, ∀ u v : TauCeti.W1p volume Ω 2,
      ‖TauCeti.PDE.energyFormH1 A 0 c u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C_m, _, _, hm_bd⟩ := exists_massForm_bound_of_memLp_two hd hd4 hΩ hc
  refine ⟨‖TauCeti.PDE.energyFormH1L hA‖ + C_m, fun u v ↦ ?_⟩
  rw [energyFormH1_zero_drift_eq_add hd hd4 hΩ hA hc]
  have hp_bd := TauCeti.PDE.abs_energyFormH1_le_norm_energyFormH1L_mul hA u v
  have htri :
      ‖TauCeti.PDE.energyFormH1 A 0 0 u v +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x‖ ≤
      |TauCeti.PDE.energyFormH1 A 0 0 u v| +
        |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x| := by
    simpa only [Real.norm_eq_abs] using abs_add_le _ _
  calc
    ‖TauCeti.PDE.energyFormH1 A 0 0 u v +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x‖
        ≤ |TauCeti.PDE.energyFormH1 A 0 0 u v| +
          |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x| := htri
    _ ≤ ‖TauCeti.PDE.energyFormH1L hA‖ * ‖u‖ * ‖v‖ + C_m * ‖u‖ * ‖v‖ :=
          add_le_add hp_bd (hm_bd u v)
    _ = (‖TauCeti.PDE.energyFormH1L hA‖ + C_m) * ‖u‖ * ‖v‖ := by ring

end SobolevL2

end Papers.arxiv_2106_14348

end
