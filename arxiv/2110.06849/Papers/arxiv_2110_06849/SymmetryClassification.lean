module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadollah AryaNejad, Nishteman Zandi, "2D
   viscoelastic equation from the perspective of Lie groups", arXiv:2110.06849 (v2),
   https://arxiv.org/abs/2110.06849. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_06849.DeterminingEquations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Symmetry Classification, Uniqueness, Homogeneous Reduction, and Sharpness

Formalization in Lean 4 under standard Lean axioms of the complete point-symmetry classification,
parameter uniqueness, homogeneous reduction (`f = 0`, Corollary `\label{cor2}`), and `(a, b)`
non-degeneracy sharpness for `viscoelasticPde a b` from Section 2 of Yadollah AryaNejad and
Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie groups*
(`arXiv:2110.06849v2`, `ViscoelasticEQ.tex`, lines 169–218):

1. **Degenerate scaling generators (`a = 0` or `b = 0`)**: defines `genScale0` (`b = 0` scaling)
   and `genWaveScale` (`a = 0` scaling), proving symmetry at the degenerate boundary and refuting
   both outside it (`not_isPdePointSymmetryOn_genScale0_of_ne_zero`,
   `not_isPdePointSymmetryOn_genWaveScale_of_ne_zero`) and outside the 5D-plus-`X_{F₂}` family
   (`not_mem_span_genScale0`, `not_mem_span_genWaveScale`).
2. **Dependent infinitesimal integration (`a ≠ 0`)**: proves `phi0_normal_form_of_ne_zero`
   (`φ¹ = c₅ u + F₂(x, y, t)` with `ContDiff ℝ 3 F₂`), extracts `b * k₀ = 0` and the exact
   inhomogeneous forcing infinitesimal `φ² = (c₅ - 4 k₀) f + L(F₂)` in
   `isPdePointSymmetryOn_viscoelasticPde_of_a_ne_zero`.
3. **Main classification, uniqueness, and homogeneous Corollary `\label{cor2}`**: proves
   `isPdePointSymmetryOn_viscoelasticPde_iff` (`a ≠ 0`, `b ≠ 0`, `C^3`), its `C^∞` corollary
   `isPdePointSymmetryOn_viscoelasticPde_smooth_iff`, `viscoelasticPde_symmetry_params_unique`,
   `isHomogeneousPreserving_linearComb_iff`, `isPdePointSymmetryOn_viscoelasticPde_homogeneous_iff`,
   and the inhomogeneous witness `genF2_t_sq_isSymmetry_not_homogeneous`.

## Main declarations

- `Papers.arxiv_2110_06849.genScale0`, `Papers.arxiv_2110_06849.genWaveScale`.
- `Papers.arxiv_2110_06849.phi0_normal_form_of_ne_zero`.
- `Papers.arxiv_2110_06849.isPdePointSymmetryOn_viscoelasticPde_of_a_ne_zero`.
- `Papers.arxiv_2110_06849.isPdePointSymmetryOn_viscoelasticPde_iff`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_viscoelasticPde_smooth_iff`,
  `Papers.arxiv_2110_06849.viscoelasticPde_symmetry_params_unique`.
- `Papers.arxiv_2110_06849.IsHomogeneousPreserving`,
  `Papers.arxiv_2110_06849.isHomogeneousPreserving_linearComb_iff`,
  `Papers.arxiv_2110_06849.isPdePointSymmetryOn_viscoelasticPde_homogeneous_iff`,
  `Papers.arxiv_2110_06849.genF2_t_sq_isSymmetry_not_homogeneous`.

## Source correspondence

`ViscoelasticEQ.tex` (`arXiv:2110.06849v2`, staged snapshot `2021-10-13`), lines 169–218:
- Section 2 Theorem (repaired classification and `φ¹`, `φ²` forms):
  `phi0_normal_form_of_ne_zero`, `isPdePointSymmetryOn_viscoelasticPde_of_a_ne_zero`,
  `isPdePointSymmetryOn_viscoelasticPde_iff`, `viscoelasticPde_symmetry_params_unique`.
- Section 2 Corollary `\label{cor2}` (`f = 0`-preserving specialization):
  `IsHomogeneousPreserving`, `isHomogeneousPreserving_linearComb_iff`,
  `isPdePointSymmetryOn_viscoelasticPde_homogeneous_iff`.

## Formalization Notes

See `Papers/arxiv_2110_06849/Foundations.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply flip_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Papers.arxiv_2110_06849

open Manifold

/-! ### 1. Degenerate-parameter scaling generators and sharpness -/

section ScalingGenerators

/-- Space-time-forcing scaling generator `x ∂_x + y ∂_y + 2 t ∂_t - 4 f ∂_f`, which is an extra
symmetry of `viscoelasticPde a b` when `b = 0`. -/
@[expose] def genScale0 : PdePointVectorField 3 2 :=
  ⟨fun p _ ↦ ![p 0, p 1, 2 * p 2], fun _ uf ↦ ![0, -4 * uf 1]⟩

/-- Defining formula for `genScale0`. -/
theorem genScale0_def :
    genScale0 = ⟨fun p _ ↦ ![p 0, p 1, 2 * p 2], fun _ uf ↦ ![0, -4 * uf 1]⟩ := rfl

@[simp] theorem genScale0_xi (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    genScale0.xi p uf = ![p 0, p 1, 2 * p 2] := rfl

@[simp] theorem genScale0_phi (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    genScale0.phi p uf = ![0, -4 * uf 1] := rfl

/-- Wave-type scaling generator `x ∂_x + y ∂_y + t ∂_t - 2 f ∂_f`, which is an extra symmetry of
`viscoelasticPde a b` when `a = 0`. -/
@[expose] def genWaveScale : PdePointVectorField 3 2 :=
  ⟨fun p _ ↦ ![p 0, p 1, p 2], fun _ uf ↦ ![0, -2 * uf 1]⟩

/-- Defining formula for `genWaveScale`. -/
theorem genWaveScale_def :
    genWaveScale = ⟨fun p _ ↦ ![p 0, p 1, p 2], fun _ uf ↦ ![0, -2 * uf 1]⟩ := rfl

@[simp] theorem genWaveScale_xi (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    genWaveScale.xi p uf = ![p 0, p 1, p 2] := rfl

@[simp] theorem genWaveScale_phi (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    genWaveScale.phi p uf = ![0, -2 * uf 1] := rfl

private noncomputable def scXCLM (k : Fin 3) : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)

private noncomputable def scUCLM (α : Fin 2) : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) α).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)

private lemma totalDeriv_liftBase_scCLM {r : ℕ} (i : Fin 3)
    (L : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (w : JetPoint 3 2 (r + 1)) :
    totalDeriv i (liftBase (r := r) L) w = L (Pi.single i 1, w.2 (JetMultiIndex.single i)) := by
  rw [totalDeriv_liftBase i L.differentiableAt, L.fderiv]

private lemma totalDeriv2_liftBase_scCLM {r : ℕ} (i j : Fin 3)
    (L : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (w : JetPoint 3 2 (r + 2)) :
    totalDeriv j (totalDeriv i (liftBase (r := r) L)) w =
      L (0, w.2 ((JetMultiIndex.single i).addSingle j)) := by
  rw [totalDeriv_totalDeriv_liftBase j i L.contDiff.contDiffAt,
    show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  simp

private lemma totalDeriv3_liftBase_scCLM {r : ℕ} (i j l : Fin 3)
    (L : (Fin 3 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (w : JetPoint 3 2 (r + 3)) :
    totalDeriv l (totalDeriv j (totalDeriv i (liftBase (r := r) L))) w =
      L (0, w.2 (((JetMultiIndex.single i).addSingle j).addSingle l)) := by
  rw [totalDeriv_totalDeriv_totalDeriv_liftBase l j i L.contDiff.contDiffAt,
    show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv]
  simp

private lemma contDiff_genScale0_xi :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genScale0.xi p.1 p.2) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (scXCLM 0).contDiff
  · exact (scXCLM 1).contDiff
  · exact ((2 : ℝ) • scXCLM 2).contDiff

private lemma contDiff_genScale0_phi :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genScale0.phi p.1 p.2) := by
  refine contDiff_pi.mpr fun α ↦ ?_
  fin_cases α
  · exact contDiff_const
  · exact ((-4 : ℝ) • scUCLM 1).contDiff

private lemma contDiff_genWaveScale_xi :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genWaveScale.xi p.1 p.2) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  fin_cases k <;> exact (scXCLM _).contDiff

private lemma contDiff_genWaveScale_phi :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genWaveScale.phi p.1 p.2) := by
  refine contDiff_pi.mpr fun α ↦ ?_
  fin_cases α
  · exact contDiff_const
  · exact ((-2 : ℝ) • scUCLM 1).contDiff

private lemma prolongAction_genScale0_eq (a b : ℝ) (w : JetPoint 3 2 3) :
    genScale0.prolongAction 3 (viscoelasticPde a b) w =
      -4 * viscoelasticPde a b w - 2 * b * (w.2 idxXX3 0 + w.2 idxYY3 0) := by
  have hxi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genScale0.xi p.1 p.2 0) = ⇑(scXCLM 0) := rfl
  have hxi1 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genScale0.xi p.1 p.2 1) = ⇑(scXCLM 1) := rfl
  have hxi2 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genScale0.xi p.1 p.2 2) =
      ⇑((2 : ℝ) • scXCLM 2) := by
    funext p; simp [scXCLM]
  have hphi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genScale0.phi p.1 p.2 0) = 0 := rfl
  rw [prolongAction_viscoelasticPde_eq a b genScale0 contDiff_genScale0_xi contDiff_genScale0_phi,
    hphi0, liftBase_zero_fun]
  simp only [Fin.sum_univ_three, hxi0, hxi1, hxi2,
    totalDeriv_liftBase_scCLM, totalDeriv2_liftBase_scCLM, totalDeriv3_liftBase_scCLM,
    totalDeriv_const_fun]
  simp only [scXCLM, smul_apply, comp_apply, coe_fst', proj_apply, Pi.single_apply, Fin.isValue,
    smul_eq_mul, truncJet_snd_apply, JetMultiIndex.castLe_addSingle, JetMultiIndex.castLe_single,
    ← idxXX_eq, ← idxYY_eq, ← idxTT_eq, ← idxXX3_eq, ← idxYY3_eq,
    show idxXX.addSingle 2 = idxXXT from rfl, show idxYY.addSingle 2 = idxYYT from rfl,
    genScale0_phi, Matrix.cons_val_one, Matrix.cons_val_zero, viscoelasticPde_apply]
  norm_num; ring

/-- When `b = 0`, `genScale0` is an infinitesimal Lie point symmetry of `viscoelasticPde a 0`. -/
theorem isPdePointSymmetryOn_genScale0_zero_b (a : ℝ) :
    IsPdePointSymmetryOn Set.univ genScale0 3 (viscoelasticPde a 0) := fun w _ hw ↦ by
  rw [prolongAction_genScale0_eq a 0 w, hw]; ring

/-- Whenever `b ≠ 0`, `genScale0` fails to be an infinitesimal symmetry of `viscoelasticPde a b`. -/
theorem not_isPdePointSymmetryOn_genScale0_of_ne_zero {a b : ℝ} (hb : b ≠ 0) :
    ¬ IsPdePointSymmetryOn Set.univ genScale0 3 (viscoelasticPde a b) := by
  intro hsym
  let w : JetPoint 3 2 3 := onShellJet a b 0 0 (unitJet idxXX3 0)
  have hw : viscoelasticPde a b w = 0 := viscoelasticPde_onShellJet a b 0 0 _
  have hact := hsym w (Set.mem_univ _) hw
  rw [prolongAction_genScale0_eq a b w, hw] at hact
  have hxx : w.2 idxXX3 0 = 1 := by
    rw [onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxXX3_eq, idxXX_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxXX3_eq, idxXX_eq, idxTT_eq]) h.1)]
    simp
  have hyy : w.2 idxYY3 0 = 0 := by
    rw [onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxYY3_eq, idxYY_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxYY3_eq, idxYY_eq, idxTT_eq]) h.1),
      unitJet_eq_zero_of_ne (Or.inl (jmi_ne_of_tuple (by simp [idxYY3_eq, idxXX3_eq,
        idxYY_eq, idxXX_eq])))]
  rw [hxx, hyy] at hact
  norm_num at hact
  exact hb hact

/-- `genScale0` lies outside the `genX1`–`genX5` plus `genF2` span for every `a, b : ℝ`. -/
theorem not_mem_span_genScale0 (a b : ℝ) :
    ¬ ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ F₂ : (Fin 3 → ℝ) → ℝ,
      genScale0 =
        c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genF2 a b F₂ := by
  rintro ⟨c₁, c₂, c₃, c₄, c₅, F₂, h⟩
  have h1 := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi ![1, 0, 0] 0 0) h
  have h0 := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi 0 0 0) h
  simp at h1 h0
  linarith

private lemma prolongAction_genWaveScale_eq (a b : ℝ) (w : JetPoint 3 2 3) :
    genWaveScale.prolongAction 3 (viscoelasticPde a b) w =
      -2 * viscoelasticPde a b w + a * (w.2 idxXXT 0 + w.2 idxYYT 0) := by
  have hxi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genWaveScale.xi p.1 p.2 0) =
      ⇑(scXCLM 0) := rfl
  have hxi1 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genWaveScale.xi p.1 p.2 1) =
      ⇑(scXCLM 1) := rfl
  have hxi2 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genWaveScale.xi p.1 p.2 2) =
      ⇑(scXCLM 2) := rfl
  have hphi0 : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genWaveScale.phi p.1 p.2 0) = 0 := rfl
  rw [prolongAction_viscoelasticPde_eq a b genWaveScale
      contDiff_genWaveScale_xi contDiff_genWaveScale_phi,
    hphi0, liftBase_zero_fun]
  simp only [Fin.sum_univ_three, hxi0, hxi1, hxi2,
    totalDeriv_liftBase_scCLM, totalDeriv2_liftBase_scCLM, totalDeriv3_liftBase_scCLM,
    totalDeriv_const_fun]
  simp only [scXCLM, comp_apply, coe_fst', proj_apply, Pi.single_apply, Fin.isValue,
    truncJet_snd_apply, JetMultiIndex.castLe_addSingle, JetMultiIndex.castLe_single,
    ← idxXX_eq, ← idxYY_eq, ← idxTT_eq, ← idxXX3_eq, ← idxYY3_eq,
    show idxXX.addSingle 2 = idxXXT from rfl, show idxYY.addSingle 2 = idxYYT from rfl,
    genWaveScale_phi, Matrix.cons_val_one, Matrix.cons_val_zero, viscoelasticPde_apply]
  norm_num; ring

/-- When `a = 0`, `genWaveScale` is an infinitesimal Lie point symmetry of `viscoelasticPde 0 b`. -/
theorem isPdePointSymmetryOn_genWaveScale_zero_a (b : ℝ) :
    IsPdePointSymmetryOn Set.univ genWaveScale 3 (viscoelasticPde 0 b) := fun w _ hw ↦ by
  rw [prolongAction_genWaveScale_eq 0 b w, hw]; ring

/-- Whenever `a ≠ 0`, `genWaveScale` fails to be an infinitesimal symmetry of
`viscoelasticPde a b`. -/
theorem not_isPdePointSymmetryOn_genWaveScale_of_ne_zero {a b : ℝ} (ha : a ≠ 0) :
    ¬ IsPdePointSymmetryOn Set.univ genWaveScale 3 (viscoelasticPde a b) := by
  intro hsym
  let w : JetPoint 3 2 3 := onShellJet a b 0 0 (unitJet idxXXT 0)
  have hw : viscoelasticPde a b w = 0 := viscoelasticPde_onShellJet a b 0 0 _
  have hact := hsym w (Set.mem_univ _) hw
  rw [prolongAction_genWaveScale_eq a b w, hw] at hact
  have hxxt : w.2 idxXXT 0 = 1 := by
    rw [onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxXXT_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxXXT_eq, idxTT_eq]) h.1)]
    simp
  have hyyt : w.2 idxYYT 0 = 0 := by
    rw [onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxYYT_eq]))
      (fun h ↦ jmi_ne_of_tuple (by simp [idxYYT_eq, idxTT_eq]) h.1),
      unitJet_eq_zero_of_ne (Or.inl (jmi_ne_of_tuple (by simp [idxYYT_eq, idxXXT_eq])))]
  rw [hxxt, hyyt] at hact
  norm_num at hact
  exact ha hact

/-- `genWaveScale` lies outside the `genX1`–`genX5` plus `genF2` span for every `a, b : ℝ`. -/
theorem not_mem_span_genWaveScale (a b : ℝ) :
    ¬ ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ F₂ : (Fin 3 → ℝ) → ℝ,
      genWaveScale =
        c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genF2 a b F₂ := by
  rintro ⟨c₁, c₂, c₃, c₄, c₅, F₂, h⟩
  have h1 := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi ![1, 0, 0] 0 0) h
  have h0 := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi 0 0 0) h
  simp at h1 h0
  linarith

end ScalingGenerators

/-! ### 2. Integration of `φ¹` and `φ²` when `a ≠ 0` -/

section ClassificationProofs

private lemma prolongAction_shifted_eq {a b k₀ c₁ c₂ c₃ c₄ : ℝ} {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (hVxi : ∀ p uf,
      V.xi p uf 0 = k₀ * p 0 + c₄ * p 1 + c₁ ∧
      V.xi p uf 1 = -c₄ * p 0 + k₀ * p 1 + c₂ ∧
      V.xi p uf 2 = 2 * k₀ * p 2 + c₃)
    (w : JetPoint 3 2 3) (hw : viscoelasticPde a b w = 0) :
    (totalDeriv 2 (totalDeriv 2 (liftBase (fun p ↦ V.phi p.1 p.2 0)))
        (truncJet (Nat.le_succ 2) w) -
      a * (totalDeriv 2 (totalDeriv 0 (totalDeriv 0
            (liftBase (fun p ↦ V.phi p.1 p.2 0)))) w +
        totalDeriv 2 (totalDeriv 1 (totalDeriv 1
            (liftBase (fun p ↦ V.phi p.1 p.2 0)))) w) -
      b * (totalDeriv 0 (totalDeriv 0 (liftBase (fun p ↦ V.phi p.1 p.2 0)))
            (truncJet (Nat.le_succ 2) w) +
          totalDeriv 1 (totalDeriv 1 (liftBase (fun p ↦ V.phi p.1 p.2 0)))
            (truncJet (Nat.le_succ 2) w)) -
      V.phi w.1 (w.2 0) 1) -
    4 * k₀ * w.2 (idxTT.castLe (by norm_num)) 0 +
    4 * a * k₀ * (w.2 idxXXT 0 + w.2 idxYYT 0) +
    2 * b * k₀ * (w.2 idxXX3 0 + w.2 idxYY3 0) = 0 := by
  let W : PdePointVectorField 3 2 :=
    V + (-c₁) • genX1 + (-c₂) • genX2 + (-c₃) • genX3 + (-c₄) • genX4
  have h1xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((-c₁) • genX1).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((-c₁) • genX1).xi p.1 p.2) =
      fun _ ↦ (-c₁) • Pi.single 0 1 from rfl]; exact contDiff_const
  have h2xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((-c₂) • genX2).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((-c₂) • genX2).xi p.1 p.2) =
      fun _ ↦ (-c₂) • Pi.single 1 1 from rfl]; exact contDiff_const
  have h3xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((-c₃) • genX3).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((-c₃) • genX3).xi p.1 p.2) =
      fun _ ↦ (-c₃) • Pi.single 2 1 from rfl]; exact contDiff_const
  have h4xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ ((-c₄) • genX4).xi p.1 p.2) := by
    have h4base : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.xi p.1 p.2) := by
      refine contDiff_pi.mpr fun k ↦ ?_
      fin_cases k
      · exact (scXCLM 1).contDiff
      · exact (-scXCLM 0).contDiff
      · exact contDiff_const
    exact h4base.const_smul (-c₄)
  have h0phi : ∀ (c : ℝ) (G : PdePointVectorField 3 2), (∀ p uf, G.phi p uf = 0) →
      ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c • G).phi p.1 p.2) :=
    fun c G hG ↦ by
      rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c • G).phi p.1 p.2) = fun _ ↦ 0 from
        funext fun p ↦ by simp [hG]]
      exact contDiff_const
  have hWsym : IsPdePointSymmetryOn Set.univ W 3 (viscoelasticPde a b) :=
    (((hsym.add ((isPdePointSymmetryOn_genX1 a b).smul (-c₁)) hxi h1xi hphi
        (h0phi _ genX1 (fun _ _ ↦ rfl))).add
      ((isPdePointSymmetryOn_genX2 a b).smul (-c₂)) (hxi.add h1xi) h2xi
        (hphi.add (h0phi _ genX1 (fun _ _ ↦ rfl))) (h0phi _ genX2 (fun _ _ ↦ rfl))).add
      ((isPdePointSymmetryOn_genX3 a b).smul (-c₃)) ((hxi.add h1xi).add h2xi) h3xi
        ((hphi.add (h0phi _ genX1 (fun _ _ ↦ rfl))).add (h0phi _ genX2 (fun _ _ ↦ rfl)))
        (h0phi _ genX3 (fun _ _ ↦ rfl))).add
      ((isPdePointSymmetryOn_genX4 a b).smul (-c₄)) (((hxi.add h1xi).add h2xi).add h3xi) h4xi
        (((hphi.add (h0phi _ genX1 (fun _ _ ↦ rfl))).add (h0phi _ genX2 (fun _ _ ↦ rfl))).add
          (h0phi _ genX3 (fun _ _ ↦ rfl))) (h0phi _ genX4 (fun _ _ ↦ rfl))
  have hWphi_eq : ∀ p uf, W.phi p uf = V.phi p uf := fun p uf ↦ by
    simp [W]
  have hWxi_eq : ∀ p uf k,
      W.xi p uf k = ![⇑(k₀ • scXCLM 0), ⇑(k₀ • scXCLM 1), ⇑((2 * k₀) • scXCLM 2)] k (p, uf) :=
    fun p uf k ↦ by
      obtain ⟨hx0, hx1, hx2⟩ := hVxi p uf
      fin_cases k
      · simp [W, hx0, scXCLM]
      · simp [W, hx1, scXCLM]
      · simp [W, hx2, scXCLM]
  have hWxi0 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2 0) = ⇑(k₀ • scXCLM 0) :=
    funext fun q ↦ hWxi_eq q.1 q.2 0
  have hWxi1 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2 1) = ⇑(k₀ • scXCLM 1) :=
    funext fun q ↦ hWxi_eq q.1 q.2 1
  have hWxi2 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2 2) =
      ⇑((2 * k₀) • scXCLM 2) :=
    funext fun q ↦ hWxi_eq q.1 q.2 2
  have hWxi_cd : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2) := by
    refine contDiff_pi.mpr fun k ↦ ?_
    fin_cases k
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2 0)
      rw [hWxi0]; exact (k₀ • scXCLM 0).contDiff
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2 1)
      rw [hWxi1]; exact (k₀ • scXCLM 1).contDiff
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.xi q.1 q.2 2)
      rw [hWxi2]; exact ((2 * k₀) • scXCLM 2).contDiff
  have hWphi_cd : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.phi q.1 q.2) := by
    rw [show (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.phi q.1 q.2) = fun q ↦ V.phi q.1 q.2 from
      funext fun q ↦ hWphi_eq q.1 q.2]
    exact hphi
  have hWphi0 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ W.phi q.1 q.2 0) =
      fun q ↦ V.phi q.1 q.2 0 := funext fun q ↦ congrFun (hWphi_eq q.1 q.2) 0
  have hact := hWsym w (Set.mem_univ _) hw
  rw [prolongAction_viscoelasticPde_eq a b W hWxi_cd hWphi_cd w, hWphi0, hWphi_eq] at hact
  simp only [Fin.sum_univ_three, hWxi0, hWxi1, hWxi2,
    totalDeriv_liftBase_scCLM, totalDeriv2_liftBase_scCLM, totalDeriv3_liftBase_scCLM] at hact
  simp only [scXCLM, smul_apply, comp_apply, coe_fst', proj_apply, Pi.single_apply, Fin.isValue,
    smul_eq_mul, truncJet_snd_apply, JetMultiIndex.castLe_addSingle, JetMultiIndex.castLe_single,
    ← idxXX_eq, ← idxYY_eq, ← idxTT_eq, ← idxXX3_eq, ← idxYY3_eq,
    show idxXX.addSingle 2 = idxXXT from rfl, show idxYY.addSingle 2 = idxYYT from rfl] at hact
  norm_num at hact
  linear_combination hact

private lemma prolongAction_shifted_onShellJet {a b k₀ c₁ c₂ c₃ c₄ : ℝ}
    {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    (hVxi : ∀ p uf,
      V.xi p uf 0 = k₀ * p 0 + c₄ * p 1 + c₁ ∧
      V.xi p uf 1 = -c₄ * p 0 + k₀ * p 1 + c₂ ∧
      V.xi p uf 2 = 2 * k₀ * p 2 + c₃)
    (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) (g : JetMultiIndex 3 3 → Fin 2 → ℝ) :
    let w := onShellJet a b p uf g
    (totalDeriv 2 (totalDeriv 2 (liftBase (fun q ↦ V.phi q.1 q.2 0)))
        (truncJet (Nat.le_succ 2) w) -
      a * (totalDeriv 2 (totalDeriv 0 (totalDeriv 0
            (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w +
        totalDeriv 2 (totalDeriv 1 (totalDeriv 1
            (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w) -
      b * (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))
            (truncJet (Nat.le_succ 2) w) +
          totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))
            (truncJet (Nat.le_succ 2) w)) -
      V.phi p uf 1) -
    4 * k₀ * uf 1 - 2 * b * k₀ * (g idxXX3 0 + g idxYY3 0) = 0 := by
  dsimp only
  have h := prolongAction_shifted_eq hxi hphi hsym hVxi (onShellJet a b p uf g)
    (viscoelasticPde_onShellJet a b p uf g)
  have hxxt : (onShellJet a b p uf g).2 idxXXT 0 = g idxXXT 0 :=
    onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxXXT_eq]))
      (fun hc ↦ jmi_ne_of_tuple (by simp [idxXXT_eq, idxTT_eq]) hc.1)
  have hyyt : (onShellJet a b p uf g).2 idxYYT 0 = g idxYYT 0 :=
    onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxYYT_eq]))
      (fun hc ↦ jmi_ne_of_tuple (by simp [idxYYT_eq, idxTT_eq]) hc.1)
  have hxx3 : (onShellJet a b p uf g).2 idxXX3 0 = g idxXX3 0 :=
    onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxXX3_eq, idxXX_eq]))
      (fun hc ↦ jmi_ne_of_tuple (by simp [idxXX3_eq, idxXX_eq, idxTT_eq]) hc.1)
  have hyy3 : (onShellJet a b p uf g).2 idxYY3 0 = g idxYY3 0 :=
    onShellJet_snd_of_ne _ _ _ _ _ (jmi_ne_of_tuple (by simp [idxYY3_eq, idxYY_eq]))
      (fun hc ↦ jmi_ne_of_tuple (by simp [idxYY3_eq, idxYY_eq, idxTT_eq]) hc.1)
  simp only [onShellJet_fst, onShellJet_snd_zero, onShellJet_snd_idxTT,
    hxxt, hyyt, hxx3, hyy3] at h
  linear_combination h

private lemma probe_W_idxXT_or_YT {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b))
    {i₀ : Fin 3} (hi₀ : i₀ = 0 ∨ i₀ = 1) (s : ℝ) (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0)) (p, uf)
      (Pi.single i₀ 1, s • Pi.single 0 1) (0, Pi.single 0 1) = 0 := by
  obtain ⟨k₀, c₁, c₂, c₃, c₄, hVxi⟩ := xi_classification_of_ne_zero ha hxi hphi hsym
  let φ₀ : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ V.phi q.1 q.2 0
  have hφ₀_cd : ContDiff ℝ 3 φ₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hphi
  have hφ₀_2 : ContDiff ℝ 2 φ₀ := hφ₀_cd.of_le (by norm_num)
  let J₀ : JetMultiIndex 3 3 :=
    ((JetMultiIndex.single (m := 3) (r := 0) i₀).addSingle 2).castLe (Nat.le_succ 2)
  have hJ₀_eq : J₀ = if i₀ = 0 then idxXT else idxYT := by
    rcases hi₀ with rfl | rfl
    · simp [J₀, idxXT_eq]
    · simp [J₀, idxYT_eq]
  have hJ₀_ord : J₀.order = 2 := by
    rcases hi₀ with rfl | rfl <;> simp [hJ₀_eq, idxXT_eq, idxYT_eq]
  have hJ₀_2 : J₀ 2 = 1 := by
    rcases hi₀ with rfl | rfl <;> simp [hJ₀_eq, idxXT_eq, idxYT_eq]
  have hJ₀_ne_tt : J₀ ≠ idxTT.castLe (by norm_num) := fun h ↦ by
    have h2 := congrArg (fun K : JetMultiIndex 3 3 ↦ K 2) h
    rw [hJ₀_2] at h2; simp [idxTT_eq] at h2
  have hJ₀_ne_xx3 : J₀ ≠ idxXX3 := fun h ↦ by
    have h2 := congrArg (fun K : JetMultiIndex 3 3 ↦ K 2) h
    rw [hJ₀_2] at h2; simp [idxXX3_eq, idxXX_eq] at h2
  have hJ₀_ne_yy3 : J₀ ≠ idxYY3 := fun h ↦ by
    have h2 := congrArg (fun K : JetMultiIndex 3 3 ↦ K 2) h
    rw [hJ₀_2] at h2; simp [idxYY3_eq, idxYY_eq] at h2
  have hJ₀_ne_xxt : J₀ ≠ idxXXT := fun h ↦ by
    have ho := congrArg JetMultiIndex.order h
    rw [hJ₀_ord] at ho; simp [idxXXT_eq] at ho
  have hJ₀_ne_yyt : J₀ ≠ idxYYT := fun h ↦ by
    have ho := congrArg JetMultiIndex.order h
    rw [hJ₀_ord] at ho; simp [idxYYT_eq] at ho
  let g₀ := s • unitJet (JetMultiIndex.single i₀) 0
  let g₁ := s • unitJet (JetMultiIndex.single i₀) 0 + unitJet J₀ 0
  let w₀ := onShellJet a b p uf g₀
  let w₁ := onShellJet a b p uf g₁
  have heq1 := prolongAction_shifted_onShellJet hxi hphi hsym hVxi p uf g₁
  have heq0 := prolongAction_shifted_onShellJet hxi hphi hsym hVxi p uf g₀
  have hg_diff : ∀ {K : JetMultiIndex 3 3}, K ≠ J₀ → g₁ K 0 = g₀ K 0 := fun hK ↦ by
    dsimp only [g₁, g₀]
    simp only [Pi.add_apply, unitJet_eq_zero_of_ne (Or.inl hK), add_zero]
  have hg_xx3 : g₁ idxXX3 0 = g₀ idxXX3 0 := hg_diff hJ₀_ne_xx3.symm
  have hg_yy3 : g₁ idxYY3 0 = g₀ idxYY3 0 := hg_diff hJ₀_ne_yy3.symm
  have hg_xxt : g₁ idxXXT 0 = g₀ idxXXT 0 := hg_diff hJ₀_ne_xxt.symm
  have hg_yyt : g₁ idxYYT 0 = g₀ idxYYT 0 := hg_diff hJ₀_ne_yyt.symm
  have hfst : w₁.1 = w₀.1 := by simp [w₁, w₀]
  have hsnd0 : w₁.2 0 = w₀.2 0 := by simp [w₁, w₀]
  have hs_single : ∀ c : Fin 3, w₁.2 (JetMultiIndex.single c) = w₀.2 (JetMultiIndex.single c) :=
    fun c ↦ by
      ext β
      have h0' : (JetMultiIndex.single (m := 3) (r := 2) c : JetMultiIndex 3 3) ≠ 0 :=
        JetMultiIndex.single_ne_zero c
      have htt : (JetMultiIndex.single (m := 3) (r := 2) c : JetMultiIndex 3 3) ≠
          idxTT.castLe (by norm_num) := fun h ↦ by
        have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
      have hne : (JetMultiIndex.single (m := 3) (r := 2) c : JetMultiIndex 3 3) ≠ J₀ := fun h ↦ by
        have ho := congrArg JetMultiIndex.order h; rw [hJ₀_ord] at ho; simp at ho
      rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1),
        onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
      dsimp only [g₁, g₀]
      simp only [Pi.add_apply, unitJet_eq_zero_of_ne (Or.inl hne), add_zero]
  have h_nonJ0 : ∀ K : JetMultiIndex 3 3, K ≠ J₀ → w₁.2 K = w₀.2 K := fun K hK ↦ by
    ext β
    by_cases h0' : K = 0
    · subst h0'; simp [w₁, w₀]
    · by_cases htt : K = idxTT.castLe (by norm_num) ∧ β = 0
      · rcases htt with ⟨hKt, rfl⟩
        simp [w₁, w₀, hKt, hg_xxt, hg_yyt, hg_xx3, hg_yy3]
      · rw [onShellJet_snd_of_ne _ _ _ _ _ h0' htt, onShellJet_snd_of_ne _ _ _ _ _ h0' htt]
        dsimp only [g₁, g₀]
        simp only [Pi.add_apply, unitJet_eq_zero_of_ne (Or.inl hK), add_zero]
  have hdiag_ne : ∀ c : Fin 3, (JetMultiIndex.single (m := 3) (r := 1) c).addSingle c ≠ J₀ :=
    fun c h ↦ by
      have h2 := congrArg (fun K : JetMultiIndex 3 3 ↦ K 2) h
      rw [hJ₀_2] at h2
      fin_cases c <;> simp at h2
  have hD2_eq : ∀ c : Fin 3,
      totalDeriv c (totalDeriv c (liftBase φ₀)) (truncJet (Nat.le_succ 2) w₁) =
        totalDeriv c (totalDeriv c (liftBase φ₀)) (truncJet (Nat.le_succ 2) w₀) := fun c ↦ by
    rw [totalDeriv_totalDeriv_liftBase c c hφ₀_2.contDiffAt,
      totalDeriv_totalDeriv_liftBase c c hφ₀_2.contDiffAt]
    have hcast : ((JetMultiIndex.single (m := 3) (r := 0) c).addSingle c).castLe
        (Nat.le_succ 2) = (JetMultiIndex.single (m := 3) (r := 1) c).addSingle c := rfl
    simp only [truncJet_fst, truncJet_snd_apply, JetMultiIndex.castLe_zero,
      JetMultiIndex.castLe_single, hcast, hfst, hsnd0, hs_single, h_nonJ0 _ (hdiag_ne c)]
  have hw0_s : w₀.2 (JetMultiIndex.single i₀) = s • Pi.single 0 1 := by
    ext β
    have h0' : (JetMultiIndex.single (m := 3) (r := 2) i₀ : JetMultiIndex 3 3) ≠ 0 :=
      JetMultiIndex.single_ne_zero i₀
    have htt : (JetMultiIndex.single (m := 3) (r := 2) i₀ : JetMultiIndex 3 3) ≠
        idxTT.castLe (by norm_num) := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
    fin_cases β <;> simp [g₀]
  have hw1_J0 : w₁.2 ((JetMultiIndex.single (m := 3) (r := 1) 2).addSingle i₀) =
      Pi.single (0 : Fin 2) (1 : ℝ) := by
    have hidx : (JetMultiIndex.single (m := 3) (r := 1) 2).addSingle i₀ = J₀ := by
      ext k; simp [J₀, add_comm]
    rw [hidx]
    ext β
    have h0' : J₀ ≠ 0 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; rw [hJ₀_ord] at ho; simp at ho
    have hne : J₀ ≠ JetMultiIndex.single i₀ := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; rw [hJ₀_ord] at ho; simp at ho
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ hJ₀_ne_tt h.1)]
    dsimp only [g₁, g₀]
    simp only [Pi.add_apply, Pi.smul_apply, unitJet_eq_zero_of_ne (Or.inl hne), smul_zero,
      zero_add]
    fin_cases β
    · simp
    · simp
  have hw0_J0 : w₀.2 ((JetMultiIndex.single (m := 3) (r := 1) 2).addSingle i₀) = 0 := by
    have hidx : (JetMultiIndex.single (m := 3) (r := 1) 2).addSingle i₀ = J₀ := by
      ext k; simp [J₀, add_comm]
    rw [hidx]
    ext β
    have h0' : J₀ ≠ 0 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; rw [hJ₀_ord] at ho; simp at ho
    have hne : J₀ ≠ JetMultiIndex.single i₀ := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; rw [hJ₀_ord] at ho; simp at ho
    rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ hJ₀_ne_tt h.1)]
    dsimp only [g₀]
    simp only [Pi.smul_apply, unitJet_eq_zero_of_ne (Or.inl hne), smul_zero, Pi.zero_apply]
  have hD3_diff :
      totalDeriv 2 (totalDeriv i₀ (totalDeriv i₀ (liftBase φ₀))) w₁ -
        totalDeriv 2 (totalDeriv i₀ (totalDeriv i₀ (liftBase φ₀))) w₀ =
      2 * fderiv ℝ (fderiv ℝ φ₀) (p, uf) (Pi.single i₀ 1, s • Pi.single 0 1)
        (0, Pi.single 0 1) := by
    rw [totalDeriv_totalDeriv_totalDeriv_liftBase 2 i₀ i₀ hφ₀_cd.contDiffAt,
      totalDeriv_totalDeriv_totalDeriv_liftBase 2 i₀ i₀ hφ₀_cd.contDiffAt]
    have hii2 : ((JetMultiIndex.single (m := 3) (r := 0) i₀).addSingle i₀).addSingle 2 ≠ J₀ :=
      fun h ↦ by have ho := congrArg JetMultiIndex.order h; rw [hJ₀_ord] at ho; simp at ho
    rw [hfst, hsnd0, hs_single 2, hs_single i₀, hw1_J0, hw0_J0, h_nonJ0 _ (hdiag_ne i₀),
      h_nonJ0 _ hii2, show w₀.1 = p from by simp [w₀], show w₀.2 0 = uf from by simp [w₀], hw0_s]
    simp only [← Prod.zero_eq_mk, map_zero]
    ring
  have hD3_other :
      ∀ {j₀ : Fin 3}, j₀ ≠ i₀ → j₀ ≠ 2 →
      totalDeriv 2 (totalDeriv j₀ (totalDeriv j₀ (liftBase φ₀))) w₁ =
        totalDeriv 2 (totalDeriv j₀ (totalDeriv j₀ (liftBase φ₀))) w₀ := by
    intro j₀ hji hj2
    rw [totalDeriv_totalDeriv_totalDeriv_liftBase 2 j₀ j₀ hφ₀_cd.contDiffAt,
      totalDeriv_totalDeriv_totalDeriv_liftBase 2 j₀ j₀ hφ₀_cd.contDiffAt]
    have h2j : (JetMultiIndex.single (m := 3) (r := 1) 2).addSingle j₀ ≠ J₀ := fun h ↦ by
      have hne := congrArg (fun K : JetMultiIndex 3 3 ↦ K j₀) h
      have hj0 : J₀ j₀ = 0 := by
        rcases hi₀ with rfl | rfl <;> fin_cases j₀ <;> simp_all [idxXT_eq, idxYT_eq]
      simp [hj0] at hne
    have hjj2 : ((JetMultiIndex.single (m := 3) (r := 0) j₀).addSingle j₀).addSingle 2 ≠ J₀ :=
      fun h ↦ by have ho := congrArg JetMultiIndex.order h; rw [hJ₀_ord] at ho; simp at ho
    rw [hfst, hsnd0, hs_single 2, hs_single j₀, h_nonJ0 _ h2j, h_nonJ0 _ (hdiag_ne j₀),
      h_nonJ0 _ hjj2]
  have hlin : -a * (totalDeriv 2 (totalDeriv i₀ (totalDeriv i₀ (liftBase φ₀))) w₁ -
      totalDeriv 2 (totalDeriv i₀ (totalDeriv i₀ (liftBase φ₀))) w₀) = 0 := by
    dsimp only [φ₀, w₁, w₀] at hD2_eq heq1 heq0 ⊢
    rcases hi₀ with rfl | rfl
    · have h1 := hD3_other (j₀ := 1) (by decide) (by decide)
      dsimp only [φ₀, w₁, w₀] at h1
      linear_combination heq1 - heq0 - (hD2_eq 2 - a * h1 - b * hD2_eq 0 - b * hD2_eq 1) +
        2 * b * k₀ * (hg_xx3 + hg_yy3)
    · have h0 := hD3_other (j₀ := 0) (by decide) (by decide)
      dsimp only [φ₀, w₁, w₀] at h0
      linear_combination heq1 - heq0 - (hD2_eq 2 - a * h0 - b * hD2_eq 0 - b * hD2_eq 1) +
        2 * b * k₀ * (hg_xx3 + hg_yy3)
  rw [hD3_diff] at hlin
  have hm : (-2 * a) * fderiv ℝ (fderiv ℝ φ₀) (p, uf)
      (Pi.single i₀ 1, s • Pi.single 0 1) (0, Pi.single 0 1) = 0 := by
    linear_combination hlin
  exact (mul_eq_zero.mp hm).resolve_left (by simp [ha])

private lemma phi0_time_dep_of_ne_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    ∃ c₅t : ℝ → ℝ, ContDiff ℝ 2 c₅t ∧
      ∀ p uf, V.phi p uf 0 = c₅t (p 2) * uf 0 + V.phi p 0 0 := by
  let φ₀ : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ V.phi q.1 q.2 0
  have hφ₀_cd : ContDiff ℝ 3 φ₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hphi
  have hD : ContDiff ℝ 2 (fderiv ℝ φ₀) := hφ₀_cd.fderiv_right (m := 2) (by norm_num)
  let H : (Fin 3 → ℝ) × (Fin 2 → ℝ) → ℝ := fun z ↦ fderiv ℝ φ₀ z (0, Pi.single 0 1)
  have hH_cd : ContDiff ℝ 2 H := hD.clm_apply contDiff_const
  have hH_diff : Differentiable ℝ H := hH_cd.differentiable (by norm_num)
  have hHfderiv : ∀ z v, fderiv ℝ H z v = fderiv ℝ (fderiv ℝ φ₀) z v (0, Pi.single 0 1) :=
    fun z v ↦ by
      have hfa := ((hD.differentiable (by norm_num) z).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : Fin 3 → ℝ), Pi.single (0 : Fin 2) (1 : ℝ)) z)).fderiv
      rw [hfa]; simp
  have hHx : ∀ p uf, fderiv ℝ H (p, uf) (Pi.single 0 1, 0) = 0 := fun p uf ↦ by
    rw [hHfderiv]; simpa using probe_W_idxXT_or_YT ha hxi hphi hsym (Or.inl rfl) 0 p uf
  have hHy : ∀ p uf, fderiv ℝ H (p, uf) (Pi.single 1 1, 0) = 0 := fun p uf ↦ by
    rw [hHfderiv]; simpa using probe_W_idxXT_or_YT ha hxi hphi hsym (Or.inr rfl) 0 p uf
  have hHu : ∀ p uf, fderiv ℝ H (p, uf) (0, Pi.single 0 1) = 0 := fun p uf ↦ by
    rw [hHfderiv]
    have h1 := probe_W_idxXT_or_YT ha hxi hphi hsym (Or.inl rfl) 1 p uf
    have h0 := probe_W_idxXT_or_YT ha hxi hphi hsym (Or.inl rfl) 0 p uf
    have hsp : (Pi.single (0 : Fin 3) (1 : ℝ), (1 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ)) =
        (Pi.single (0 : Fin 3) (1 : ℝ), (0 : Fin 2 → ℝ)) +
          ((0 : Fin 3 → ℝ), Pi.single (0 : Fin 2) (1 : ℝ)) := by ext <;> simp
    rw [hsp, map_add, add_apply] at h1
    rw [zero_smul] at h0
    linarith
  have hHf : ∀ p uf, fderiv ℝ H (p, uf) (0, Pi.single 1 1) = 0 := fun p uf ↦ by
    rw [hHfderiv]
    have hsymm := (hφ₀_cd.contDiffAt.isSymmSndFDerivAt (x := (p, uf)) (by norm_num))
      (0, Pi.single 1 1) (0, Pi.single 0 1)
    rw [hsymm]
    have h0fun : (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ fderiv ℝ φ₀ z (0, Pi.single 1 1)) = 0 :=
      funext fun z ↦ phi0_f_partial_zero_of_ne_zero ha hxi hphi hsym z.1 z.2
    have hfa := ((hD.differentiable (by norm_num) (p, uf)).hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 2) (1 : ℝ)) (p, uf))).fderiv
    have h0' : fderiv ℝ (fun z ↦ fderiv ℝ φ₀ z (0, Pi.single 1 1)) (p, uf)
        (0, Pi.single 0 1) = 0 := by rw [h0fun]; simp
    rw [hfa] at h0'
    simpa using h0'
  have hHind : ∀ p uf, H (p, uf) = H (p, 0) :=
    fun_indep_dep_of_fderiv_eq_zero hH_diff hHu hHf
  have hHxy : ∀ p uf, H (p, uf) = H (![0, 0, p 2], 0) := fun p uf ↦ by
    rw [hHind p uf]
    have hpt1 : (p, (0 : Fin 2 → ℝ)) =
        (![0, p 1, p 2], (0 : Fin 2 → ℝ)) + p 0 • (Pi.single 0 (1 : ℝ), (0 : Fin 2 → ℝ)) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      change p i = ![0, p 1, p 2] i + p 0 * (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) i
      fin_cases i <;> simp
    have hpt2 : (![0, p 1, p 2], (0 : Fin 2 → ℝ)) =
        (![0, 0, p 2], (0 : Fin 2 → ℝ)) + p 1 • (Pi.single 1 (1 : ℝ), (0 : Fin 2 → ℝ)) := by
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      change ![0, p 1, p 2] i = ![0, 0, p 2] i + p 1 * (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) i
      fin_cases i <;> simp
    have hA := eq_add_smul_of_fderiv_eq_zero hH_diff
      (Pi.single 0 1, 0) (fun z ↦ hHx z.1 z.2) (![0, p 1, p 2], 0) (p 0)
    have hB := eq_add_smul_of_fderiv_eq_zero hH_diff
      (Pi.single 1 1, 0) (fun z ↦ hHy z.1 z.2) (![0, 0, p 2], 0) (p 1)
    rw [← hpt1] at hA
    rw [← hpt2] at hB
    exact hA.trans hB
  let c₅t : ℝ → ℝ := fun t ↦ H (![0, 0, t], 0)
  have hc₅t_cd : ContDiff ℝ 2 c₅t := by
    have hmap : ContDiff ℝ 2 (fun t : ℝ ↦ ((![0, 0, t] : Fin 3 → ℝ), (0 : Fin 2 → ℝ))) :=
      (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_id).prodMk contDiff_const
    exact hH_cd.comp hmap
  refine ⟨c₅t, hc₅t_cd, fun p uf ↦ ?_⟩
  have hφ₀_diff : Differentiable ℝ φ₀ := hφ₀_cd.differentiable (by norm_num)
  have hf0 : φ₀ (p, uf) = φ₀ (p, ![uf 0, 0]) := by
    have hpt : (p, uf) =
        (p, ![uf 0, 0]) + uf 1 • ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 2) (1 : ℝ)) := by
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      change uf i = ![uf 0, 0] i + uf 1 * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) i
      fin_cases i <;> simp
    have hA := eq_add_smul_of_fderiv_eq_zero hφ₀_diff
      ((0 : Fin 3 → ℝ), Pi.single (1 : Fin 2) (1 : ℝ))
      (fun z ↦ phi0_f_partial_zero_of_ne_zero ha hxi hphi hsym z.1 z.2)
      (p, ![uf 0, 0]) (uf 1)
    rw [← hpt] at hA; exact hA
  let G : ℝ → ℝ := fun u ↦ φ₀ (p, ![u, 0])
  have hG_diff : Differentiable ℝ G := by
    refine hφ₀_diff.comp (differentiable_const p |>.prodMk (differentiable_pi.mpr fun i ↦ ?_))
    fin_cases i
    · exact differentiable_id
    · exact differentiable_const 0
  have hG_deriv : ∀ u : ℝ, deriv G u = c₅t (p 2) := fun u ↦ by
    have hγ : HasDerivAt (fun r : ℝ ↦ (p, (![r, 0] : Fin 2 → ℝ)))
        (0, Pi.single 0 (1 : ℝ)) u := by
      have h1 : HasDerivAt (fun r : ℝ ↦ ![0, 0] + r • Pi.single (0 : Fin 2) (1 : ℝ))
          (Pi.single 0 (1 : ℝ)) u := by
        simpa using ((hasDerivAt_id u).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).const_add
          ![0, 0]
      have h1' : (fun r : ℝ ↦ ![0, 0] + r • Pi.single (0 : Fin 2) (1 : ℝ)) = fun r ↦ ![r, 0] := by
        funext r; ext i; fin_cases i <;> simp
      rw [h1'] at h1
      exact (hasDerivAt_const u p).prodMk h1
    have hfd := ((hφ₀_diff (p, ![u, 0])).hasFDerivAt.comp_hasDerivAt u hγ).deriv
    change deriv G u = H (p, ![u, 0]) at hfd
    rw [hfd, hHxy p ![u, 0]]
  have hlin := fun1_eq_linear hG_diff hG_deriv (uf 0)
  have hG0 : G 0 = V.phi p 0 0 := by
    change V.phi p ![0, 0] 0 = V.phi p 0 0
    have h00 : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    rw [h00]
  change φ₀ (p, uf) = _
  rw [hf0]
  change G (uf 0) = _
  rw [hlin, hG0]

private noncomputable def jetProj2CLM (r : ℕ) : JetPoint 3 2 r →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)

private lemma totalDeriv_comp_t {r : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g) (i : Fin 3)
    (w : JetPoint 3 2 (r + 1)) :
    totalDeriv i (fun z : JetPoint 3 2 r ↦ g (z.1 2)) w =
      if i = 2 then deriv g (w.1 2) else 0 := by
  rw [totalDeriv_def]
  have hfd := (hg (w.1 2)).hasDerivAt.hasFDerivAt.comp (truncJet (Nat.le_succ r) w)
    (jetProj2CLM r).hasFDerivAt
  have hcomp : (fun z : JetPoint 3 2 r ↦ g (z.1 2)) = g ∘ ⇑(jetProj2CLM r) := rfl
  rw [hcomp, hfd.fderiv]
  by_cases hi : i = 2
  · subst hi; simp [jetProj2CLM, smul_eq_mul]
  · simp [jetProj2CLM, hi]

private lemma diff_comp_t {r : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun z : JetPoint 3 2 r ↦ g (z.1 2)) :=
  hg.comp (jetProj2CLM r).differentiable

private lemma phi0_normal_form_aux {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    ∃ c₅ : ℝ, ∃ F₂ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 3 F₂ ∧
      ∀ p uf, V.phi p uf 0 = c₅ * uf 0 + F₂ p ∧
        (F₂ p = V.phi p 0 0) := by
  obtain ⟨k₀, c₁, c₂, c₃, c₄, hVxi⟩ := xi_classification_of_ne_zero ha hxi hphi hsym
  obtain ⟨c₅t, hc₅t_cd, hφ₀_eq⟩ := phi0_time_dep_of_ne_zero ha hxi hphi hsym
  let F₂ : (Fin 3 → ℝ) → ℝ := fun p ↦ V.phi p 0 0
  have hF₂_cd : ContDiff ℝ 3 F₂ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp hphi).comp
      (contDiff_id.prodMk contDiff_const)
  have hc₅t_diff : Differentiable ℝ c₅t := hc₅t_cd.differentiable (by norm_num)
  have hc₅t'_cd : ContDiff ℝ 1 (deriv c₅t) := by
    have hfun : deriv c₅t = fun t ↦ fderiv ℝ c₅t t 1 :=
      funext fun t ↦ (hc₅t_diff t).hasFDerivAt.hasDerivAt.deriv
    rw [hfun]; exact (hc₅t_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hc₅t'_diff : Differentiable ℝ (deriv c₅t) := hc₅t'_cd.differentiable one_ne_zero
  have hlift_eq : liftBase (r := 0) (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi q.1 q.2 0) =
      fun z : JetPoint 3 2 0 ↦ c₅t (z.1 2) * z.2 0 0 + F₂ z.1 := by
    funext z; exact hφ₀_eq z.1 (z.2 0)
  have hcoord_diff : ∀ {r : ℕ} (K : JetMultiIndex 3 r),
      Differentiable ℝ (fun z : JetPoint 3 2 r ↦ z.2 K 0) :=
    fun K ↦ (jetCoordCLM K 0).differentiable
  have hF₂_jet_diff : Differentiable ℝ (fun z : JetPoint 3 2 0 ↦ F₂ z.1) :=
    (hF₂_cd.differentiable (by norm_num)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (JetMultiIndex 3 0 → Fin 2 → ℝ)).differentiable
  have hD_step : ∀ (i : Fin 3) (w : JetPoint 3 2 1),
      totalDeriv i (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0)) w =
        (if i = 2 then deriv c₅t (w.1 2) * w.2 0 0 else 0) +
          c₅t (w.1 2) * w.2 (JetMultiIndex.single i) 0 +
          MultiIndex.coordDeriv ℝ i F₂ w.1 := fun i w ↦ by
    rw [hlift_eq,
      totalDeriv_add (F := fun z : JetPoint 3 2 0 ↦ c₅t (z.1 2) * z.2 0 0)
        (G := fun z : JetPoint 3 2 0 ↦ F₂ z.1)
        (((diff_comp_t hc₅t_diff).fun_mul (hcoord_diff 0)) _) (hF₂_jet_diff _),
      totalDeriv_mul (F := fun z : JetPoint 3 2 0 ↦ c₅t (z.1 2))
        (G := fun z : JetPoint 3 2 0 ↦ z.2 0 0)
        ((diff_comp_t hc₅t_diff) _) ((hcoord_diff 0) _),
      totalDeriv_comp_t hc₅t_diff]
    have hF1 : totalDeriv i (fun z : JetPoint 3 2 0 ↦ F₂ z.1) w =
        MultiIndex.coordDeriv ℝ i F₂ w.1 :=
      totalDeriv_liftBase_fst_only (hF₂_cd.differentiable (by norm_num)) i w
    have hcoord0 : totalDeriv i (fun z : JetPoint 3 2 0 ↦ z.2 0 0) w =
        w.2 (JetMultiIndex.single i) 0 := by
      simp [totalDeriv_jet_coord, JetMultiIndex.zero_addSingle]
    rw [hcoord0, hF1, truncJet_fst, truncJet_snd_apply, JetMultiIndex.castLe_zero]
    split_ifs <;> ring
  have hD_fun : ∀ i : Fin 3,
      totalDeriv i (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0)) =
        fun w : JetPoint 3 2 1 ↦
          (if i = 2 then deriv c₅t (w.1 2) * w.2 0 0 else 0) +
            c₅t (w.1 2) * w.2 (JetMultiIndex.single i) 0 +
            MultiIndex.coordDeriv ℝ i F₂ w.1 := fun i ↦ funext (hD_step i)
  have hderiv_c₅t : ∀ t : ℝ, deriv c₅t t = 0 := fun t ↦ by
    let p : Fin 3 → ℝ := ![0, 0, t]
    let w₀ := onShellJet a b p 0 0
    let w₁ := onShellJet a b p 0 (unitJet (JetMultiIndex.single 2) 0)
    have heq1 := prolongAction_shifted_onShellJet hxi hphi hsym hVxi p 0
      (unitJet (JetMultiIndex.single 2) 0)
    have heq0 := prolongAction_shifted_onShellJet hxi hphi hsym hVxi p 0 0
    have hF₂_1 : ∀ i : Fin 3, ContDiff ℝ 2 (MultiIndex.coordDeriv ℝ i F₂) := fun i ↦ by
      have hfun : MultiIndex.coordDeriv ℝ i F₂ = fun x ↦ fderiv ℝ F₂ x (Pi.single i 1) := rfl
      rw [hfun]; exact (hF₂_cd.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have hF₂_2 : ∀ i j : Fin 3,
        ContDiff ℝ 1 (MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i F₂)) := fun i j ↦ by
      have hfun : MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i F₂) =
          fun x ↦ fderiv ℝ (MultiIndex.coordDeriv ℝ i F₂) x (Pi.single j 1) := rfl
      rw [hfun]; exact ((hF₂_1 i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hQ2_diff : ∀ i : Fin 3,
        Differentiable ℝ (fun z : JetPoint 3 2 1 ↦ MultiIndex.coordDeriv ℝ i F₂ z.1) := fun i ↦
      ((hF₂_1 i).differentiable (by norm_num)).fun_comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (JetMultiIndex 3 1 → Fin 2 → ℝ)).differentiable
    have hQ3_diff : ∀ i j : Fin 3,
        Differentiable ℝ (fun z : JetPoint 3 2 2 ↦
          MultiIndex.coordDeriv ℝ j (MultiIndex.coordDeriv ℝ i F₂) z.1) := fun i j ↦
      ((hF₂_2 i j).differentiable one_ne_zero).fun_comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (JetMultiIndex 3 2 → Fin 2 → ℝ)).differentiable
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hD2_00 : ∀ w : JetPoint 3 2 2,
        totalDeriv 0 (totalDeriv 0 (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0))) w =
          c₅t (w.1 2) * w.2 idxXX 0 +
            MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 F₂) w.1 := fun w ↦ by
      rw [hD_fun 0]
      simp only [h02, ↓reduceIte, zero_add]
      rw [totalDeriv_add (F := fun z : JetPoint 3 2 1 ↦
            c₅t (z.1 2) * z.2 (JetMultiIndex.single 0) 0)
          (G := fun z : JetPoint 3 2 1 ↦ MultiIndex.coordDeriv ℝ 0 F₂ z.1)
          (((diff_comp_t hc₅t_diff).fun_mul (hcoord_diff (JetMultiIndex.single 0))) _)
          (hQ2_diff 0 _),
        totalDeriv_mul (F := fun z : JetPoint 3 2 1 ↦ c₅t (z.1 2))
          (G := fun z : JetPoint 3 2 1 ↦ z.2 (JetMultiIndex.single 0) 0)
          ((diff_comp_t hc₅t_diff) _) ((hcoord_diff (JetMultiIndex.single 0)) _),
        totalDeriv_comp_t hc₅t_diff]
      have hF : totalDeriv 0 (fun z : JetPoint 3 2 1 ↦ MultiIndex.coordDeriv ℝ 0 F₂ z.1) w =
          MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 F₂) w.1 :=
        totalDeriv_liftBase_fst_only ((hF₂_1 0).differentiable (by norm_num)) 0 w
      rw [hF]
      simp [h02, ← idxXX_eq]
    have hD2_11 : ∀ w : JetPoint 3 2 2,
        totalDeriv 1 (totalDeriv 1 (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0))) w =
          c₅t (w.1 2) * w.2 idxYY 0 +
            MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 F₂) w.1 := fun w ↦ by
      rw [hD_fun 1]
      simp only [h12, ↓reduceIte, zero_add]
      rw [totalDeriv_add (F := fun z : JetPoint 3 2 1 ↦
            c₅t (z.1 2) * z.2 (JetMultiIndex.single 1) 0)
          (G := fun z : JetPoint 3 2 1 ↦ MultiIndex.coordDeriv ℝ 1 F₂ z.1)
          (((diff_comp_t hc₅t_diff).fun_mul (hcoord_diff (JetMultiIndex.single 1))) _)
          (hQ2_diff 1 _),
        totalDeriv_mul (F := fun z : JetPoint 3 2 1 ↦ c₅t (z.1 2))
          (G := fun z : JetPoint 3 2 1 ↦ z.2 (JetMultiIndex.single 1) 0)
          ((diff_comp_t hc₅t_diff) _) ((hcoord_diff (JetMultiIndex.single 1)) _),
        totalDeriv_comp_t hc₅t_diff]
      have hF : totalDeriv 1 (fun z : JetPoint 3 2 1 ↦ MultiIndex.coordDeriv ℝ 1 F₂ z.1) w =
          MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 F₂) w.1 :=
        totalDeriv_liftBase_fst_only ((hF₂_1 1).differentiable (by norm_num)) 1 w
      rw [hF]
      simp [h12, ← idxYY_eq]
    have hD3_200 : ∀ w : JetPoint 3 2 3,
        totalDeriv 2 (totalDeriv 0 (totalDeriv 0 (liftBase (r := 0)
            (fun q ↦ V.phi q.1 q.2 0)))) w =
          deriv c₅t (w.1 2) * w.2 idxXX3 0 + c₅t (w.1 2) * w.2 idxXXT 0 +
            MultiIndex.coordDeriv ℝ 2
              (MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 F₂)) w.1 := fun w ↦ by
      rw [show totalDeriv 0 (totalDeriv 0 (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0))) =
          fun z : JetPoint 3 2 2 ↦ c₅t (z.1 2) * z.2 idxXX 0 +
            MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 F₂) z.1 from funext hD2_00]
      rw [totalDeriv_add (F := fun z : JetPoint 3 2 2 ↦ c₅t (z.1 2) * z.2 idxXX 0)
          (G := fun z : JetPoint 3 2 2 ↦
            MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 F₂) z.1)
          (((diff_comp_t hc₅t_diff).fun_mul (hcoord_diff idxXX)) _) (hQ3_diff 0 0 _),
        totalDeriv_mul (F := fun z : JetPoint 3 2 2 ↦ c₅t (z.1 2))
          (G := fun z : JetPoint 3 2 2 ↦ z.2 idxXX 0)
          ((diff_comp_t hc₅t_diff) _) ((hcoord_diff idxXX) _),
        totalDeriv_comp_t hc₅t_diff]
      have hF : totalDeriv 2 (fun z : JetPoint 3 2 2 ↦
            MultiIndex.coordDeriv ℝ 0 (MultiIndex.coordDeriv ℝ 0 F₂) z.1) w =
          MultiIndex.coordDeriv ℝ 2 (MultiIndex.coordDeriv ℝ 0
            (MultiIndex.coordDeriv ℝ 0 F₂)) w.1 :=
        totalDeriv_liftBase_fst_only ((hF₂_2 0 0).differentiable one_ne_zero) 2 w
      rw [hF]
      simp [← idxXX3_eq, show idxXX.addSingle 2 = idxXXT from rfl]
    have hD3_211 : ∀ w : JetPoint 3 2 3,
        totalDeriv 2 (totalDeriv 1 (totalDeriv 1 (liftBase (r := 0)
            (fun q ↦ V.phi q.1 q.2 0)))) w =
          deriv c₅t (w.1 2) * w.2 idxYY3 0 + c₅t (w.1 2) * w.2 idxYYT 0 +
            MultiIndex.coordDeriv ℝ 2
              (MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 F₂)) w.1 := fun w ↦ by
      rw [show totalDeriv 1 (totalDeriv 1 (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0))) =
          fun z : JetPoint 3 2 2 ↦ c₅t (z.1 2) * z.2 idxYY 0 +
            MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 F₂) z.1 from funext hD2_11]
      rw [totalDeriv_add (F := fun z : JetPoint 3 2 2 ↦ c₅t (z.1 2) * z.2 idxYY 0)
          (G := fun z : JetPoint 3 2 2 ↦
            MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 F₂) z.1)
          (((diff_comp_t hc₅t_diff).fun_mul (hcoord_diff idxYY)) _) (hQ3_diff 1 1 _),
        totalDeriv_mul (F := fun z : JetPoint 3 2 2 ↦ c₅t (z.1 2))
          (G := fun z : JetPoint 3 2 2 ↦ z.2 idxYY 0)
          ((diff_comp_t hc₅t_diff) _) ((hcoord_diff idxYY) _),
        totalDeriv_comp_t hc₅t_diff]
      have hF : totalDeriv 2 (fun z : JetPoint 3 2 2 ↦
            MultiIndex.coordDeriv ℝ 1 (MultiIndex.coordDeriv ℝ 1 F₂) z.1) w =
          MultiIndex.coordDeriv ℝ 2 (MultiIndex.coordDeriv ℝ 1
            (MultiIndex.coordDeriv ℝ 1 F₂)) w.1 :=
        totalDeriv_liftBase_fst_only ((hF₂_2 1 1).differentiable one_ne_zero) 2 w
      rw [hF]
      simp [← idxYY3_eq, show idxYY.addSingle 2 = idxYYT from rfl]
    have hD2_22 : ∀ w : JetPoint 3 2 2,
        totalDeriv 2 (totalDeriv 2 (liftBase (r := 0) (fun q ↦ V.phi q.1 q.2 0))) w =
          deriv (deriv c₅t) (w.1 2) * w.2 0 0 +
            2 * deriv c₅t (w.1 2) * w.2 (JetMultiIndex.single 2) 0 +
            c₅t (w.1 2) * w.2 idxTT 0 +
            MultiIndex.coordDeriv ℝ 2 (MultiIndex.coordDeriv ℝ 2 F₂) w.1 := fun w ↦ by
      rw [hD_fun 2]
      simp only [↓reduceIte]
      have hsum_d : Differentiable ℝ (fun z : JetPoint 3 2 1 ↦
          deriv c₅t (z.1 2) * z.2 0 0 + c₅t (z.1 2) * z.2 (JetMultiIndex.single 2) 0) :=
        ((diff_comp_t hc₅t'_diff).fun_mul (hcoord_diff 0)).fun_add
          ((diff_comp_t hc₅t_diff).fun_mul (hcoord_diff (JetMultiIndex.single 2)))
      rw [totalDeriv_add (F := fun z : JetPoint 3 2 1 ↦
            deriv c₅t (z.1 2) * z.2 0 0 + c₅t (z.1 2) * z.2 (JetMultiIndex.single 2) 0)
          (G := fun z : JetPoint 3 2 1 ↦ MultiIndex.coordDeriv ℝ 2 F₂ z.1)
          (hsum_d _) (hQ2_diff 2 _),
        totalDeriv_add (F := fun z : JetPoint 3 2 1 ↦ deriv c₅t (z.1 2) * z.2 0 0)
          (G := fun z : JetPoint 3 2 1 ↦ c₅t (z.1 2) * z.2 (JetMultiIndex.single 2) 0)
          (((diff_comp_t hc₅t'_diff).fun_mul (hcoord_diff 0)) _)
          (((diff_comp_t hc₅t_diff).fun_mul (hcoord_diff (JetMultiIndex.single 2))) _),
        totalDeriv_mul (F := fun z : JetPoint 3 2 1 ↦ deriv c₅t (z.1 2))
          (G := fun z : JetPoint 3 2 1 ↦ z.2 0 0)
          ((diff_comp_t hc₅t'_diff) _) ((hcoord_diff 0) _),
        totalDeriv_mul (F := fun z : JetPoint 3 2 1 ↦ c₅t (z.1 2))
          (G := fun z : JetPoint 3 2 1 ↦ z.2 (JetMultiIndex.single 2) 0)
          ((diff_comp_t hc₅t_diff) _) ((hcoord_diff (JetMultiIndex.single 2)) _),
        totalDeriv_comp_t hc₅t'_diff, totalDeriv_comp_t hc₅t_diff]
      have hF : totalDeriv 2 (fun z : JetPoint 3 2 1 ↦ MultiIndex.coordDeriv ℝ 2 F₂ z.1) w =
          MultiIndex.coordDeriv ℝ 2 (MultiIndex.coordDeriv ℝ 2 F₂) w.1 :=
        totalDeriv_liftBase_fst_only ((hF₂_1 2).differentiable (by norm_num)) 2 w
      rw [hF]
      simp [JetMultiIndex.zero_addSingle, ← idxTT_eq]; ring
    have h0_s2 : w₀.2 (JetMultiIndex.single 2) 0 = 0 := by
      have h0' : (JetMultiIndex.single (m := 3) (r := 2) 2 : JetMultiIndex 3 3) ≠ 0 :=
        JetMultiIndex.single_ne_zero 2
      have htt : (JetMultiIndex.single (m := 3) (r := 2) 2 : JetMultiIndex 3 3) ≠
          idxTT.castLe (by norm_num) := fun h ↦ by
        have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
      rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]; rfl
    have h1_s2 : w₁.2 (JetMultiIndex.single 2) 0 = 1 := by
      have h0' : (JetMultiIndex.single (m := 3) (r := 2) 2 : JetMultiIndex 3 3) ≠ 0 :=
        JetMultiIndex.single_ne_zero 2
      have htt : (JetMultiIndex.single (m := 3) (r := 2) 2 : JetMultiIndex 3 3) ≠
          idxTT.castLe (by norm_num) := fun h ↦ by
        have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
      rw [onShellJet_snd_of_ne _ _ _ _ _ h0' (fun h ↦ htt h.1)]
      simp
    have h0_zero : ∀ K : JetMultiIndex 3 3, w₀.2 K 0 = 0 := fun K ↦ by
      by_cases h0 : K = 0
      · subst h0; simp [w₀]
      · by_cases htt : K = idxTT.castLe (by norm_num)
        · subst htt; simp [w₀]
        · rw [onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ htt h.1)]; rfl
    have h1_zero : ∀ K : JetMultiIndex 3 3, K ≠ JetMultiIndex.single 2 → w₁.2 K 0 = 0 :=
      fun K hK ↦ by
        by_cases h0 : K = 0
        · subst h0; simp [w₁]
        · by_cases htt : K = idxTT.castLe (by norm_num)
          · subst htt
            have hxxt : (idxXXT : JetMultiIndex 3 3) ≠ JetMultiIndex.single 2 := fun h ↦ by
              have ho := congrArg JetMultiIndex.order h; simp [idxXXT_eq] at ho
            have hyyt : (idxYYT : JetMultiIndex 3 3) ≠ JetMultiIndex.single 2 := fun h ↦ by
              have ho := congrArg JetMultiIndex.order h; simp [idxYYT_eq] at ho
            have hxx3 : idxXX3 ≠ JetMultiIndex.single 2 := fun h ↦ by
              have ho := congrArg JetMultiIndex.order h; simp [idxXX3_eq, idxXX_eq] at ho
            have hyy3 : idxYY3 ≠ JetMultiIndex.single 2 := fun h ↦ by
              have ho := congrArg JetMultiIndex.order h; simp [idxYY3_eq, idxYY_eq] at ho
            dsimp only [w₁]
            rw [onShellJet_snd_idxTT,
              unitJet_eq_zero_of_ne (Or.inl hxxt), unitJet_eq_zero_of_ne (Or.inl hyyt),
              unitJet_eq_zero_of_ne (Or.inl hxx3), unitJet_eq_zero_of_ne (Or.inl hyy3)]
            simp
          · rw [onShellJet_snd_of_ne _ _ _ _ _ h0 (fun h ↦ htt h.1),
              unitJet_eq_zero_of_ne (Or.inl hK)]
    have hxx3_ne : idxXX3 ≠ JetMultiIndex.single 2 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxXX3_eq, idxXX_eq] at ho
    have hyy3_ne : idxYY3 ≠ JetMultiIndex.single 2 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxYY3_eq, idxYY_eq] at ho
    have hxxt_ne : idxXXT ≠ JetMultiIndex.single 2 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxXXT_eq] at ho
    have hyyt_ne : idxYYT ≠ JetMultiIndex.single 2 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxYYT_eq] at ho
    have htt_ne : idxTT.castLe (by norm_num : 2 ≤ 3) ≠ JetMultiIndex.single 2 := fun h ↦ by
      have ho := congrArg JetMultiIndex.order h; simp [idxTT_eq] at ho
    dsimp only at heq1 heq0
    dsimp only [w₀, w₁] at h0_s2 h1_s2 h0_zero h1_zero
    rw [hD2_22, hD2_00, hD2_11, hD3_200, hD3_211] at heq1 heq0
    simp only [truncJet_fst, truncJet_snd_apply, JetMultiIndex.castLe_zero,
      JetMultiIndex.castLe_single, ← idxXX3_eq, ← idxYY3_eq, onShellJet_fst,
      h0_zero, h1_zero _ (JetMultiIndex.single_ne_zero 2).symm, h1_s2,
      h1_zero _ hxx3_ne, h1_zero _ hyy3_ne, h1_zero _ hxxt_ne, h1_zero _ hyyt_ne,
      h1_zero _ htt_ne, Pi.zero_apply, mul_zero, add_zero, zero_add] at heq1 heq0
    have hp2 : p 2 = t := rfl
    have hsub : 2 * deriv c₅t (p 2) = 0 := by
      have h00 : unitJet (JetMultiIndex.single 2) 0 idxXX3 0 = 0 :=
        unitJet_eq_zero_of_ne (Or.inl hxx3_ne)
      have h01 : unitJet (JetMultiIndex.single 2) 0 idxYY3 0 = 0 :=
        unitJet_eq_zero_of_ne (Or.inl hyy3_ne)
      rw [h00, h01] at heq1
      linear_combination heq1 - heq0
    rw [hp2] at hsub
    linarith
  refine ⟨c₅t 0, F₂, hF₂_cd, fun p uf ↦ ⟨?_, rfl⟩⟩
  rw [hφ₀_eq p uf, fun1_eq_linear hc₅t_diff hderiv_c₅t (p 2)]
  ring

/-- Normal form for `φ¹` (`V.phi · · 0`) whenever `a ≠ 0`: any `C^3` symmetry `V` of
`viscoelasticPde a b` satisfies `V.phi p uf 0 = c₅ * uf 0 + F₂ p` for some constant `c₅ : ℝ` and
`C^3` function `F₂ : (Fin 3 → ℝ) → ℝ`. -/
theorem phi0_normal_form_of_ne_zero {a b : ℝ} (ha : a ≠ 0) {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (hsym : IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b)) :
    ∃ c₅ : ℝ, ∃ F₂ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 3 F₂ ∧
      ∀ p uf, V.phi p uf 0 = c₅ * uf 0 + F₂ p := by
  obtain ⟨c₅, F₂, hF₂, h⟩ := phi0_normal_form_aux ha hxi hphi hsym
  exact ⟨c₅, F₂, hF₂, fun p uf ↦ (h p uf).1⟩

end ClassificationProofs

/-! ### 3. Main classification theorems, uniqueness, homogeneous corollary, and sharpness -/

section MainClassification

private lemma contDiff_genXAlpha_phi_sc {α : (Fin 3 → ℝ) → ℝ} (hα : ContDiff ℝ 3 α) :
    ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (genXAlpha α).phi p.1 p.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hα.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).contDiff
  · exact contDiff_const

private lemma prolongAction_add_genF2_sc (V : PdePointVectorField 3 2) (a b : ℝ)
    {F₂ : (Fin 3 → ℝ) → ℝ} (hF₂ : ContDiff ℝ 3 F₂)
    (hVxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hVphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2))
    (w : JetPoint 3 2 3) :
    (V + genF2 a b F₂).prolongAction 3 (viscoelasticPde a b) w =
      V.prolongAction 3 (viscoelasticPde a b) w := by
  have hpc : ∀ J : JetMultiIndex 3 3,
      (V + genF2 a b F₂).prolongCoeff 3 w J 0 =
        (V + genXAlpha F₂).prolongCoeff 3 w J 0 := fun _ ↦ rfl
  rw [prolongAction_viscoelasticPde, prolongAction_viscoelasticPde]
  simp only [hpc]
  rw [PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi
      (contDiff_genXAlpha_phi_sc hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi_sc hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi_sc hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi_sc hF₂),
    PdePointVectorField.prolongCoeff_add hVxi contDiff_const hVphi (contDiff_genXAlpha_phi_sc hF₂)]
  have hact := prolongAction_genXAlpha a b hF₂ w
  rw [prolongAction_viscoelasticPde] at hact
  simp only [genXAlpha_phi_one, sub_zero] at hact
  simp only [PdePointVectorField.add_phi, Pi.add_apply, genF2_phi_one]
  linear_combination hact

private lemma prolong_linearComb_plus_scale0 {a b c₁ c₂ c₃ c₄ c₅ k₀ : ℝ}
    {F₂ : (Fin 3 → ℝ) → ℝ} (hF₂ : ContDiff ℝ 3 F₂) (hb : b * k₀ = 0) :
    IsPdePointSymmetryOn Set.univ
      (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 +
        c₅ • genX5 + k₀ • genScale0 + genF2 a b F₂)
      3 (viscoelasticPde a b) := by
  let L₀ := c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + k₀ • genScale0
  have hL₀xi : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.xi q.1 q.2) := by
    refine contDiff_pi.mpr fun k ↦ ?_
    fin_cases k
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.xi q.1 q.2 0)
      have hfun : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.xi q.1 q.2 0) =
          fun q ↦ k₀ * q.1 0 + c₄ * q.1 1 + c₁ := funext fun q ↦ by simp [L₀]; ring
      rw [hfun]
      exact (((contDiff_const.mul (scXCLM 0).contDiff).add
        (contDiff_const.mul (scXCLM 1).contDiff)).add contDiff_const)
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.xi q.1 q.2 1)
      have hfun : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.xi q.1 q.2 1) =
          fun q ↦ -c₄ * q.1 0 + k₀ * q.1 1 + c₂ := funext fun q ↦ by simp [L₀]; ring
      rw [hfun]
      exact (((contDiff_const.mul (scXCLM 0).contDiff).add
        (contDiff_const.mul (scXCLM 1).contDiff)).add contDiff_const)
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.xi q.1 q.2 2)
      have hfun : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.xi q.1 q.2 2) =
          fun q ↦ 2 * k₀ * q.1 2 + c₃ := funext fun q ↦ by simp [L₀]; ring
      rw [hfun]
      exact ((contDiff_const.mul (scXCLM 2).contDiff).add contDiff_const)
  have hL₀phi : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.phi q.1 q.2) := by
    refine contDiff_pi.mpr fun α ↦ ?_
    fin_cases α
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.phi q.1 q.2 0)
      have hfun : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.phi q.1 q.2 0) =
          fun q ↦ c₅ * q.2 0 := funext fun q ↦ by simp [L₀]
      rw [hfun]; exact contDiff_const.mul (scUCLM 0).contDiff
    · change ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.phi q.1 q.2 1)
      have hfun : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ L₀.phi q.1 q.2 1) =
          fun q ↦ (c₅ - 4 * k₀) * q.2 1 := funext fun q ↦ by simp [L₀]; ring
      rw [hfun]; exact contDiff_const.mul (scUCLM 1).contDiff
  have h1xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₁ • genX1).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₁ • genX1).xi p.1 p.2) =
      fun _ ↦ c₁ • Pi.single 0 1 from rfl]; exact contDiff_const
  have h2xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₂ • genX2).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₂ • genX2).xi p.1 p.2) =
      fun _ ↦ c₂ • Pi.single 1 1 from rfl]; exact contDiff_const
  have h3xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₃ • genX3).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₃ • genX3).xi p.1 p.2) =
      fun _ ↦ c₃ • Pi.single 2 1 from rfl]; exact contDiff_const
  have h4xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₄ • genX4).xi p.1 p.2) := by
    have h4base : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ genX4.xi p.1 p.2) := by
      refine contDiff_pi.mpr fun k ↦ ?_
      fin_cases k
      · exact (scXCLM 1).contDiff
      · exact (-scXCLM 0).contDiff
      · exact contDiff_const
    exact h4base.const_smul c₄
  have h5xi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).xi p.1 p.2) := by
    rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).xi p.1 p.2) =
      fun _ ↦ 0 from funext fun _ ↦ smul_zero c₅]; exact contDiff_const
  have h0phi : ∀ (c : ℝ) (G : PdePointVectorField 3 2), (∀ p uf, G.phi p uf = 0) →
      ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c • G).phi p.1 p.2) :=
    fun c G hG ↦ by
      rw [show (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c • G).phi p.1 p.2) = fun _ ↦ 0 from
        funext fun p ↦ by simp [hG]]
      exact contDiff_const
  have h5phi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).phi p.1 p.2) :=
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).contDiff.const_smul c₅
  have hL15_sym : IsPdePointSymmetryOn Set.univ
      (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5) 3
      (viscoelasticPde a b) :=
    (((((isPdePointSymmetryOn_genX1 a b).smul c₁).add
        ((isPdePointSymmetryOn_genX2 a b).smul c₂) h1xi h2xi
        (h0phi _ genX1 (fun _ _ ↦ rfl)) (h0phi _ genX2 (fun _ _ ↦ rfl))).add
        ((isPdePointSymmetryOn_genX3 a b).smul c₃) (h1xi.add h2xi) h3xi
        ((h0phi _ genX1 (fun _ _ ↦ rfl)).add (h0phi _ genX2 (fun _ _ ↦ rfl)))
        (h0phi _ genX3 (fun _ _ ↦ rfl))).add
        ((isPdePointSymmetryOn_genX4 a b).smul c₄)
        ((h1xi.add h2xi).add h3xi) h4xi
        (((h0phi _ genX1 (fun _ _ ↦ rfl)).add (h0phi _ genX2 (fun _ _ ↦ rfl))).add
          (h0phi _ genX3 (fun _ _ ↦ rfl))) (h0phi _ genX4 (fun _ _ ↦ rfl))).add
        ((isPdePointSymmetryOn_genX5 a b).smul c₅)
        (((h1xi.add h2xi).add h3xi).add h4xi) h5xi
        ((((h0phi _ genX1 (fun _ _ ↦ rfl)).add (h0phi _ genX2 (fun _ _ ↦ rfl))).add
          (h0phi _ genX3 (fun _ _ ↦ rfl))).add (h0phi _ genX4 (fun _ _ ↦ rfl))) h5phi
  have hL₀_sym : IsPdePointSymmetryOn Set.univ L₀ 3 (viscoelasticPde a b) := by
    rcases mul_eq_zero.mp hb with rfl | rfl
    · exact hL15_sym.add ((isPdePointSymmetryOn_genScale0_zero_b a).smul k₀)
        ((((h1xi.add h2xi).add h3xi).add h4xi).add h5xi) (contDiff_genScale0_xi.const_smul k₀)
        (((((h0phi _ genX1 (fun _ _ ↦ rfl)).add (h0phi _ genX2 (fun _ _ ↦ rfl))).add
          (h0phi _ genX3 (fun _ _ ↦ rfl))).add (h0phi _ genX4 (fun _ _ ↦ rfl))).add h5phi)
        (contDiff_genScale0_phi.const_smul k₀)
    · simpa [L₀] using hL15_sym
  intro w hw hΔ
  change (L₀ + genF2 a b F₂).prolongAction 3 (viscoelasticPde a b) w = 0
  rw [prolongAction_add_genF2_sc L₀ a b hF₂ hL₀xi hL₀phi w]
  exact hL₀_sym w hw hΔ

/-- Full classification of `C^3` infinitesimal Lie point symmetries of `viscoelasticPde a b`
whenever `a ≠ 0` (for arbitrary `b : ℝ`), showing that `b * k₀ = 0` is the exact obstruction to
the scaling mode `genScale0`. -/
theorem isPdePointSymmetryOn_viscoelasticPde_of_a_ne_zero {a b : ℝ} (ha : a ≠ 0)
    {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2)) :
    IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b) ↔
      ∃ k₀ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ F₂ : (Fin 3 → ℝ) → ℝ,
        ContDiff ℝ 3 F₂ ∧ b * k₀ = 0 ∧
        V = c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 +
            c₅ • genX5 + k₀ • genScale0 + genF2 a b F₂ := by
  constructor
  · intro hsym
    obtain ⟨k₀, c₁, c₂, c₃, c₄, hVxi⟩ := xi_classification_of_ne_zero ha hxi hphi hsym
    obtain ⟨c₅, F₂, hF₂, hφ₀⟩ := phi0_normal_form_of_ne_zero ha hxi hphi hsym
    let U : PdePointVectorField 3 2 := c₅ • genX5 + genXAlpha F₂
    have hUxi : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ U.xi q.1 q.2) := by
      rw [show (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ U.xi q.1 q.2) = fun _ ↦ 0 from
        funext fun q ↦ by simp [U]]; exact contDiff_const
    have hUphi : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ U.phi q.1 q.2) := by
      have h5 : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).phi q.1 q.2) :=
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).contDiff.const_smul c₅
      exact h5.add (contDiff_genXAlpha_phi_sc hF₂)
    have hUphi0 : (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ U.phi q.1 q.2 0) =
        fun q ↦ V.phi q.1 q.2 0 := funext fun q ↦ by simp [U, hφ₀ q.1 q.2]
    have hU_onShell : ∀ (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) (g : JetMultiIndex 3 3 → Fin 2 → ℝ),
        let w := onShellJet a b p uf g
        (totalDeriv 2 (totalDeriv 2 (liftBase (fun q ↦ V.phi q.1 q.2 0)))
            (truncJet (Nat.le_succ 2) w) -
          a * (totalDeriv 2 (totalDeriv 0 (totalDeriv 0
                (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w +
            totalDeriv 2 (totalDeriv 1 (totalDeriv 1
                (liftBase (fun q ↦ V.phi q.1 q.2 0)))) w) -
          b * (totalDeriv 0 (totalDeriv 0 (liftBase (fun q ↦ V.phi q.1 q.2 0)))
                (truncJet (Nat.le_succ 2) w) +
              totalDeriv 1 (totalDeriv 1 (liftBase (fun q ↦ V.phi q.1 q.2 0)))
                (truncJet (Nat.le_succ 2) w))) =
          c₅ * uf 1 + viscoelasticResidual a b F₂ 0 p := fun p uf g ↦ by
      dsimp only
      let w := onShellJet a b p uf g
      have hact_eq := prolongAction_viscoelasticPde_eq a b U hUxi hUphi w
      have hUxi_0 : ∀ k : Fin 3, (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ U.xi q.1 q.2 k) = 0 :=
        fun k ↦ funext fun q ↦ by simp [U]
      simp only [hUxi_0, hUphi0, liftBase_zero_fun, totalDeriv_const_fun, mul_zero,
        Finset.sum_const_zero, sub_zero] at hact_eq
      have h5xi : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).xi q.1 q.2) := by
        rw [show (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ (c₅ • genX5).xi q.1 q.2) =
          fun _ ↦ 0 from funext fun _ ↦ smul_zero c₅]; exact contDiff_const
      have h5phi : ContDiff ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦
          (c₅ • genX5).phi q.1 q.2) :=
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)).contDiff.const_smul c₅
      have hact_sum : U.prolongAction 3 (viscoelasticPde a b) w =
          (c₅ • genX5).prolongAction 3 (viscoelasticPde a b) w +
            (genXAlpha F₂).prolongAction 3 (viscoelasticPde a b) w :=
        PdePointVectorField.prolongAction_add_left h5xi contDiff_const h5phi
          (contDiff_genXAlpha_phi_sc hF₂) (viscoelasticPde a b) w
      have h5sym : (c₅ • genX5).prolongAction 3 (viscoelasticPde a b) w = 0 :=
        ((isPdePointSymmetryOn_genX5 a b).smul c₅) w (Set.mem_univ _)
          (viscoelasticPde_onShellJet a b p uf g)
      have hαsym := prolongAction_genXAlpha a b hF₂ w
      rw [h5sym, zero_add, hαsym] at hact_sum
      have hUw1 : U.phi w.1 (w.2 0) 1 = c₅ * uf 1 := by simp [U, w]
      have hw1 : w.1 = p := by simp [w]
      rw [hact_sum, hUw1, hw1] at hact_eq
      linear_combination -hact_eq
    have hmaster : ∀ (p : Fin 3 → ℝ) (uf : Fin 2 → ℝ) (g : JetMultiIndex 3 3 → Fin 2 → ℝ),
        c₅ * uf 1 + viscoelasticResidual a b F₂ 0 p - V.phi p uf 1 - 4 * k₀ * uf 1 -
          2 * b * k₀ * (g idxXX3 0 + g idxYY3 0) = 0 := fun p uf g ↦ by
      have hs := prolongAction_shifted_onShellJet hxi hphi hsym hVxi p uf g
      have hu := hU_onShell p uf g
      dsimp only at hs hu
      rw [hu] at hs
      exact hs
    have hbk0 : b * k₀ = 0 := by
      have h1 := hmaster 0 0 (unitJet idxXX3 0)
      have h0 := hmaster 0 0 0
      have hne : idxYY3 ≠ idxXX3 :=
        jmi_ne_of_tuple (by simp [idxYY3_eq, idxXX3_eq, idxYY_eq, idxXX_eq])
      simp only [unitJet_self, unitJet_eq_zero_of_ne (Or.inl hne), Pi.zero_apply] at h1 h0
      linarith
    have hφ₁ : ∀ p uf,
        V.phi p uf 1 = (c₅ - 4 * k₀) * uf 1 + viscoelasticResidual a b F₂ 0 p := fun p uf ↦ by
      have h0 := hmaster p uf 0
      simp only [Pi.zero_apply, add_zero, mul_zero, sub_zero] at h0
      linarith
    refine ⟨k₀, c₁, c₂, c₃, c₄, c₅, F₂, hF₂, hbk0, ?_⟩
    let RHS : PdePointVectorField 3 2 := c₁ • genX1 + c₂ • genX2 + c₃ • genX3 +
      c₄ • genX4 + c₅ • genX5 + k₀ • genScale0 + genF2 a b F₂
    change V = RHS
    ext p uf i
    · obtain ⟨hx0, hx1, hx2⟩ := hVxi p uf
      fin_cases i
      · change V.xi p uf 0 = RHS.xi p uf 0
        rw [hx0]
        simp only [RHS, PdePointVectorField.add_xi, PdePointVectorField.smul_xi, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, genX1_xi, genX2_xi, genX3_xi, genX4_xi_zero, genX5_xi,
          genScale0_xi, genF2_xi, Pi.zero_apply, Pi.single_apply, Matrix.cons_val_zero]
        norm_num; ring
      · change V.xi p uf 1 = RHS.xi p uf 1
        rw [hx1]
        simp only [RHS, PdePointVectorField.add_xi, PdePointVectorField.smul_xi, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, genX1_xi, genX2_xi, genX3_xi, genX4_xi_one, genX5_xi,
          genScale0_xi, genF2_xi, Pi.zero_apply, Pi.single_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        norm_num; ring
      · change V.xi p uf 2 = RHS.xi p uf 2
        rw [hx2]
        simp only [RHS, PdePointVectorField.add_xi, PdePointVectorField.smul_xi, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, genX1_xi, genX2_xi, genX3_xi, genX4_xi_two, genX5_xi,
          genScale0_xi, genF2_xi, Pi.zero_apply, Pi.single_apply]
        have hsc2 : (![p 0, p 1, 2 * p 2] : Fin 3 → ℝ) 2 = 2 * p 2 := rfl
        rw [hsc2]
        norm_num; ring
    · fin_cases i
      · change V.phi p uf 0 = RHS.phi p uf 0
        rw [hφ₀ p uf]
        simp only [RHS, PdePointVectorField.add_phi, PdePointVectorField.smul_phi, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, genX1_phi, genX2_phi, genX3_phi, genX4_phi, genX5_phi,
          genScale0_phi, genF2_phi_zero, Pi.zero_apply, Matrix.cons_val_zero]
        ring
      · change V.phi p uf 1 = RHS.phi p uf 1
        rw [hφ₁ p uf]
        simp only [RHS, PdePointVectorField.add_phi, PdePointVectorField.smul_phi, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, genX1_phi, genX2_phi, genX3_phi, genX4_phi, genX5_phi,
          genScale0_phi, genF2_phi_one, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
  · rintro ⟨k₀, c₁, c₂, c₃, c₄, c₅, F₂, hF₂, hbk0, rfl⟩
    exact prolong_linearComb_plus_scale0 hF₂ hbk0

/-- **Main symmetry classification theorem** (`ViscoelasticEQ.tex`, Section 2 Theorem, lines
169–185, repaired): whenever `a ≠ 0` and `b ≠ 0`, a `C^3` point vector field `V` is an
infinitesimal Lie point symmetry of the 2D viscoelastic PDE if and only if
`V = c₁ X₁ + c₂ X₂ + c₃ X₃ + c₄ X₄ + c₅ X₅ + X_{F₂}` for constants `c₁, …, c₅ ∈ ℝ` and a `C^3`
function `F₂ : (Fin 3 → ℝ) → ℝ`. -/
theorem isPdePointSymmetryOn_viscoelasticPde_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2)) :
    IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b) ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ F₂ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 3 F₂ ∧
        V = c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genF2 a b F₂ := by
  rw [isPdePointSymmetryOn_viscoelasticPde_of_a_ne_zero ha hxi hphi]
  constructor
  · rintro ⟨k₀, c₁, c₂, c₃, c₄, c₅, F₂, hF₂, hbk0, rfl⟩
    have hk0 : k₀ = 0 := (mul_eq_zero.mp hbk0).resolve_left hb
    subst hk0
    refine ⟨c₁, c₂, c₃, c₄, c₅, F₂, hF₂, ?_⟩
    simp
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, F₂, hF₂, rfl⟩
    refine ⟨0, c₁, c₂, c₃, c₄, c₅, F₂, hF₂, mul_zero b, ?_⟩
    simp

/-- Smooth (`C^∞`) specialization of the main symmetry classification theorem when `a ≠ 0` and
`b ≠ 0`. -/
theorem isPdePointSymmetryOn_viscoelasticPde_smooth_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2)) :
    IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b) ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ F₂ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ⊤ F₂ ∧
        V = c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genF2 a b F₂ := by
  rw [isPdePointSymmetryOn_viscoelasticPde_iff ha hb (hxi.of_le le_top) (hphi.of_le le_top)]
  constructor
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, F₂, _, rfl⟩
    have hF₂_eq : F₂ = fun p : Fin 3 → ℝ ↦
        (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 +
          c₅ • genX5 + genF2 a b F₂).phi p 0 0 := funext fun p ↦ by simp
    have hF₂_smooth : ContDiff ℝ ⊤ F₂ := by
      rw [hF₂_eq]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        hphi).comp (contDiff_id.prodMk contDiff_const)
    exact ⟨c₁, c₂, c₃, c₄, c₅, F₂, hF₂_smooth, rfl⟩
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, F₂, hF₂, rfl⟩
    exact ⟨c₁, c₂, c₃, c₄, c₅, F₂, hF₂.of_le le_top, rfl⟩

/-- Uniqueness of the decomposition `(c₁, c₂, c₃, c₄, c₅, F₂)` in the classified symmetry
algebra for every `a, b : ℝ`. -/
theorem viscoelasticPde_symmetry_params_unique {a b : ℝ}
    {c₁ c₂ c₃ c₄ c₅ c₁' c₂' c₃' c₄' c₅' : ℝ} {F₂ F₂' : (Fin 3 → ℝ) → ℝ}
    (h : c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genF2 a b F₂ =
      c₁' • genX1 + c₂' • genX2 + c₃' • genX3 + c₄' • genX4 + c₅' • genX5 + genF2 a b F₂') :
    c₁ = c₁' ∧ c₂ = c₂' ∧ c₃ = c₃' ∧ c₄ = c₄' ∧ c₅ = c₅' ∧ F₂ = F₂' := by
  have hxi0 := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi 0 0 0) h
  have hxi1 := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi 0 0 1) h
  have hxi2 := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi 0 0 2) h
  have hxi_rot := congrArg (fun V : PdePointVectorField 3 2 ↦ V.xi ![0, 1, 0] 0 0) h
  have hc1 : c₁ = c₁' := by simpa using hxi0
  have hc2 : c₂ = c₂' := by simpa using hxi1
  have hc3 : c₃ = c₃' := by simpa using hxi2
  have hc4 : c₄ = c₄' := by
    simp only [PdePointVectorField.add_xi, PdePointVectorField.smul_xi, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, genX1_xi, genX2_xi, genX3_xi, genX4_xi_zero, genX5_xi,
      genF2_xi, Pi.zero_apply, Pi.single_apply, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hxi_rot
    norm_num at hxi_rot
    linarith
  have hF2 : F₂ = F₂' := funext fun p ↦ by
    have hp := congrArg (fun V : PdePointVectorField 3 2 ↦ V.phi p 0 0) h
    simpa using hp
  have hc5 : c₅ = c₅' := by
    have hp := congrArg (fun V : PdePointVectorField 3 2 ↦ V.phi 0 ![1, 0] 0) h
    simp only [PdePointVectorField.add_phi, PdePointVectorField.smul_phi, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, genX1_phi, genX2_phi, genX3_phi, genX4_phi, genX5_phi,
      genF2_phi_zero, Pi.zero_apply, Matrix.cons_val_zero, hF2] at hp
    linarith
  exact ⟨hc1, hc2, hc3, hc4, hc5, hF2⟩

/-- Predicate stating that a point vector field preserves the homogeneous locus `f = 0` (`φ² = 0`
whenever `f = 0`, i.e. `V.phi p ![u, 0] 1 = 0`). -/
def IsHomogeneousPreserving (V : PdePointVectorField 3 2) : Prop :=
  ∀ p : Fin 3 → ℝ, ∀ u : ℝ, V.phi p ![u, 0] 1 = 0

/-- Defining formula for `IsHomogeneousPreserving`. -/
theorem isHomogeneousPreserving_def (V : PdePointVectorField 3 2) :
    IsHomogeneousPreserving V ↔ ∀ p : Fin 3 → ℝ, ∀ u : ℝ, V.phi p ![u, 0] 1 = 0 := Iff.rfl

/-- Characterization of `IsHomogeneousPreserving` in terms of `uf 1 = 0`. -/
theorem isHomogeneousPreserving_iff (V : PdePointVectorField 3 2) :
    IsHomogeneousPreserving V ↔ ∀ p : Fin 3 → ℝ, ∀ uf : Fin 2 → ℝ, uf 1 = 0 → V.phi p uf 1 = 0 := by
  constructor
  · intro h p uf h1
    have huf : uf = ![uf 0, 0] := by ext i; fin_cases i <;> simp [h1]
    rw [huf]
    exact h p (uf 0)
  · intro h p u
    exact h p ![u, 0] rfl

/-- On the classified symmetry family, preserving `f = 0` is equivalent to `F₂` solving the
homogeneous 2D viscoelastic PDE `L(F₂) = 0`. -/
theorem isHomogeneousPreserving_linearComb_iff (a b c₁ c₂ c₃ c₄ c₅ : ℝ)
    (F₂ : (Fin 3 → ℝ) → ℝ) :
    IsHomogeneousPreserving
        (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genF2 a b F₂) ↔
      IsViscoelasticSolution a b F₂ 0 := by
  rw [isHomogeneousPreserving_def, isViscoelasticSolution_iff]
  constructor
  · intro h p
    have hp := h p 0
    simpa using hp
  · intro h p u
    simpa using h p

/-- **Corollary `\label{cor2}` (`ViscoelasticEQ.tex`, lines 205–218, sharp form)**: when `a ≠ 0`
and `b ≠ 0`, a `C^3` point vector field `V` is both a symmetry of `viscoelasticPde a b` and
`f = 0`-preserving if and only if it is a linear combination of `genX1`–`genX5` plus `genXAlpha α`
for a `C^3` homogeneous solution `α` of Eq. `\eqref{wa}`. -/
theorem isPdePointSymmetryOn_viscoelasticPde_homogeneous_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {V : PdePointVectorField 3 2}
    (hxi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) ↦ V.phi p.1 p.2)) :
    (IsPdePointSymmetryOn Set.univ V 3 (viscoelasticPde a b) ∧ IsHomogeneousPreserving V) ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ α : (Fin 3 → ℝ) → ℝ,
        ContDiff ℝ 3 α ∧ IsViscoelasticSolution a b α 0 ∧
        V = c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genX4 + c₅ • genX5 + genXAlpha α := by
  constructor
  · rintro ⟨hsym, hhom⟩
    rw [isPdePointSymmetryOn_viscoelasticPde_iff ha hb hxi hphi] at hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, α, hα, hV⟩ := hsym
    have hsol : IsViscoelasticSolution a b α 0 := by
      rw [hV, isHomogeneousPreserving_linearComb_iff] at hhom
      exact hhom
    have hgen : genF2 a b α = genXAlpha α := by
      ext p uf i
      · rfl
      · fin_cases i
        · rfl
        · simp [hsol p]
    exact ⟨c₁, c₂, c₃, c₄, c₅, α, hα, hsol, by rwa [← hgen]⟩
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, α, hα, hsol, rfl⟩
    have hgen : genXAlpha α = genF2 a b α := by
      ext p uf i
      · rfl
      · fin_cases i
        · rfl
        · simp [hsol p]
    rw [hgen]
    exact ⟨isPdePointSymmetryOn_linearComb a b c₁ c₂ c₃ c₄ c₅ hα,
      (isHomogeneousPreserving_linearComb_iff a b c₁ c₂ c₃ c₄ c₅ α).mpr hsol⟩

/-- Explicit inhomogeneous `genF2` witness: for `F₂(x, y, t) = t²`, `genF2 a b F₂` is a `C^∞`
symmetry of `viscoelasticPde a b`, even though `φ² = 2 ≠ 0` so it does not preserve `f = 0` (and
`genXAlpha (fun p ↦ p 2 ^ 2)` is not a symmetry). -/
theorem genF2_t_sq_isSymmetry_not_homogeneous (a b : ℝ) :
    IsPdePointSymmetryOn Set.univ (genF2 a b (fun p ↦ p 2 ^ 2)) 3 (viscoelasticPde a b) ∧
      ¬ IsHomogeneousPreserving (genF2 a b (fun p ↦ p 2 ^ 2)) := by
  let F₂ : (Fin 3 → ℝ) → ℝ := fun p ↦ p 2 ^ 2
  have hF₂ : ContDiff ℝ 3 F₂ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff (n := ⊤).pow 2).of_le
      (by norm_num)
  refine ⟨isPdePointSymmetryOn_genF2 a b hF₂, ?_⟩
  intro hhom
  have hnot := not_isPdePointSymmetryOn_genXAlpha_t_sq a b
  rw [isPdePointSymmetryOn_genXAlpha_iff a b hF₂] at hnot
  exact hnot fun p ↦ by simpa [genF2_phi_one] using hhom p 0

end MainClassification

end Papers.arxiv_2110_06849
