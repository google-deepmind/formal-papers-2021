module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Kang, Changsheng You, Rui Zhang,
   "IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling", arXiv:2105.08495
   (v1), https://arxiv.org/abs/2105.08495, DOI: https://doi.org/10.1109/LWC.2021.3123075.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08495.SingleIrs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Relay Placement and Unequal-Power Single-IRS Capacity Scaling

This module formalizes Footnote 2 (`you_WCL.tex:350`) of Zhenyu Kang, Changsheng You, and Rui
Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling*, `arXiv:2105.08495v2`
(`you_WCL.tex`) for unequal transmit powers $(P_{\mathrm{S}},
P_{\mathrm{R}})$ and general intermediate relay placement $x_{\mathrm{R}} \in (0, 2L)$, together
with rate-balancing placement and single-IRS capacity scaling laws.

## Main declarations

* `Papers.arxiv_2105_08495.GeneralRelayGeometry`,
  `Papers.arxiv_2105_08495.GeneralChannelParams`,
  `Papers.arxiv_2105_08495.RelayGeometry.toGeneral`,
  `Papers.arxiv_2105_08495.ChannelParams.toGeneral`: 3D intermediate relay geometry with
  $\boldsymbol{u}_{\mathrm{R}} = (x_{\mathrm{R}}, 0, 0)$ and
  $\boldsymbol{u}_{\mathrm{I_R}} = (x_{\mathrm{R}}, 0, H_1)$ ($0 < x_{\mathrm{R}} < 2L$) and
  unequal transmit power parameters $(P_{\mathrm{S}}, P_{\mathrm{R}})$.
* `Papers.arxiv_2105_08495.genDirectBalanceDist`,
  `Papers.arxiv_2105_08495.direct_snr_balanced_at_genDirectBalanceDist`: explicit
  intermediate placement $x_{\mathrm{R}} = 2L / (1 + (P_{\mathrm{R}} / P_{\mathrm{S}})^{1/\alpha})$
  balancing the direct `S → R` and `R → D` link SNRs.
* `Papers.arxiv_2105_08495.genSingleIrsNearRCapacity`,
  `Papers.arxiv_2105_08495.genSingleIrsNearSCapacity`,
  `Papers.arxiv_2105_08495.genSingleIrsNearDCapacity`: generalized single-IRS DF relay
  capacities and closed forms.
* `Papers.arxiv_2105_08495.existsUnique_relayDist_eq_singleIrsNearR_rates`: existence and
  uniqueness of an intermediate relay position $x_{\mathrm{R}} \in (0, 2L)$ balancing the optimal
  `S → R` and `R → D` rates under single-IRS deployment near `R`.
* `Papers.arxiv_2105_08495.genProposition1_singleIrsNearR_scaling`,
  `Papers.arxiv_2105_08495.genSingleIrsNearR_varying_scaling`,
  `Papers.arxiv_2105_08495.genProposition2_singleIrsNearS_scaling`,
  `Papers.arxiv_2105_08495.genSingleIrsNearDCapacity_scaling`: single-IRS capacity scaling
  orders `1`, `0`, `0` under arbitrary $(P_{\mathrm{S}}, P_{\mathrm{R}})$ and intermediate
  placements $x_{\mathrm{R}} \in (0, 2L)$ (including varying rate-balancing placements).

## Source correspondence

Formalizes Section II, Footnote 2 (`you_WCL.tex:350`), and its extension of Section III
(Propositions 1–2, Corollary 1) to unequal transmit powers and general intermediate relay placement.
-/

public section

open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### Private Algebraic, Continuity, and Optimization Helpers -/

private lemma rpow_half_sq_gen {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_half_mul_gen {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← sq, rpow_half_sq_gen hx]

private lemma rpow_div_two_sq_gen {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ (a / 2 : ℝ)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hexp : a / 2 * (2 : ℕ) = a := by ring
  rw [hexp]

private lemma half_min_two_mul (u v : ℝ) : (1 / 2 : ℝ) * min (2 * u) (2 * v) = min u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

private lemma dist_vec3_eq_gen (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    dist (!₂[x₁, x₂, x₃] : EuclideanSpace ℝ (Fin 3)) !₂[y₁, y₂, y₃] =
      Real.sqrt ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 + (x₃ - y₃) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq]

private lemma sSup_logb_reflectRate_eq_gen {n : Type*} [Fintype n]
    {γ : ℝ} (hγ : 0 ≤ γ) (g₀ : ℂ) (gR gT : n → ℂ) :
    sSup
        ((fun Φ : Matrix n n ℂ ↦
          Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2)) ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate (γ * (‖g₀‖ + ∑ i : n, ‖gR i‖ * ‖gT i‖) ^ 2) := by
  classical
  let Φopt := InformationTheory.optSingleReflectPhase g₀ gR gT
  have hmax :
      IsGreatest
        ((fun Φ : Matrix n n ℂ ↦
          Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2)) ''
          {Φ | InformationTheory.IsUnimodularDiag Φ})
        (Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φopt‖ ^ 2)) := by
    refine ⟨⟨Φopt, InformationTheory.isUnimodularDiag_optSingleReflectPhase g₀ gR gT, rfl⟩, ?_⟩
    rintro _ ⟨Φ, hΦ, rfl⟩
    have hnorm := InformationTheory.norm_singleReflectChannel_le_optSingleReflectPhase g₀ gR gT hΦ
    have hsq : ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2 ≤
        ‖InformationTheory.singleReflectChannel g₀ gR gT Φopt‖ ^ 2 :=
      sq_le_sq'
        (by linarith [norm_nonneg (InformationTheory.singleReflectChannel g₀ gR gT Φ)]) hnorm
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left hsq hγ]
  rw [hmax.csSup_eq, InformationTheory.norm_singleReflectChannel_optSingleReflectPhase,
    InformationTheory.halfLog2Rate_def]
  ring

private lemma sSup_const_unimodular_gen {n : Type*} (c : ℝ) :
    sSup (Function.const (Matrix n n ℂ) c '' {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      c := by
  classical
  have hne : ({Φ : Matrix n n ℂ | InformationTheory.IsUnimodularDiag Φ}).Nonempty :=
    ⟨1, InformationTheory.isUnimodularDiag_one⟩
  change sSup ((fun _ ↦ c) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) = c
  rw [hne.image_const, csSup_singleton]

private lemma reflectGain_sum_eq_gen {n : Type*} [Fintype n] (p : ChannelParams)
    {den₁ den₂ : ℝ} {gR gT : n → ℂ}
    (hgR : ∀ i, ‖gR i‖ = p.refGain ^ (1 / 2 : ℝ) / den₂)
    (hgT : ∀ i, ‖gT i‖ = p.refGain ^ (1 / 2 : ℝ) / den₁) :
    ∑ i : n, ‖gR i‖ * ‖gT i‖ = (Fintype.card n : ℝ) * p.refGain / (den₂ * den₁) := by
  have hterm : ∀ i : n, ‖gR i‖ * ‖gT i‖ = p.refGain / (den₂ * den₁) := by
    intro i
    rw [hgR i, hgT i, div_mul_div_comm, rpow_half_mul_gen p.refGain_pos.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc']

/-! ### 1. Generalized Intermediate-Relay Geometry and Unequal-Power Parameters -/

section GeneralModel

/-- Three-dimensional geometric layout of the IRS-aided DF relaying system with general
intermediate relay horizontal placement `relayDist ∈ (0, 2 * halfDist)`: source at `(0, 0, 0)`,
relay at `(x_R, 0, 0)`, destination at `(2L, 0, 0)`, relay-side IRS at `(x_R, 0, H₁)`, and
source- and destination-side IRSs at `(0, 0, H₂)` and `(2L, 0, H₂)` with `0 < H₂ < H₁`. -/
@[ext]
structure GeneralRelayGeometry where
  /-- Half-distance `L > 0` (`S–D` separation equals `2L`), in meters. -/
  halfDist : ℝ
  /-- Horizontal relay coordinate `x_R ∈ (0, 2L)`, in meters. -/
  relayDist : ℝ
  /-- Altitude `H₁ > 0` of the relay-side IRS, in meters. -/
  altRelayIrs : ℝ
  /-- Altitude `H₂ > 0` of the source- and destination-side IRSs, in meters. -/
  altEndIrs : ℝ
  /-- Positivity of `L > 0`. -/
  halfDist_pos : 0 < halfDist
  /-- Positivity of `x_R > 0`. -/
  relayDist_pos : 0 < relayDist
  /-- Upper bound `x_R < 2L` ensuring relay lies strictly between `S` and `D`. -/
  relayDist_lt_two_halfDist : relayDist < 2 * halfDist
  /-- Positivity of end-IRS altitude `H₂ > 0`. -/
  altEndIrs_pos : 0 < altEndIrs
  /-- Strict altitude ordering `H₂ < H₁`. -/
  altEndIrs_lt_altRelayIrs : altEndIrs < altRelayIrs

/-- Remaining `R–D` horizontal distance `2L - x_R > 0`. -/
def GeneralRelayGeometry.destRelayDist (g : GeneralRelayGeometry) : ℝ :=
  2 * g.halfDist - g.relayDist

theorem GeneralRelayGeometry.destRelayDist_def (g : GeneralRelayGeometry) :
    g.destRelayDist = 2 * g.halfDist - g.relayDist := by rfl

theorem GeneralRelayGeometry.destRelayDist_pos (g : GeneralRelayGeometry) :
    0 < g.destRelayDist :=
  sub_pos.mpr g.relayDist_lt_two_halfDist

theorem GeneralRelayGeometry.altRelayIrs_pos (g : GeneralRelayGeometry) : 0 < g.altRelayIrs :=
  g.altEndIrs_pos.trans g.altEndIrs_lt_altRelayIrs

theorem GeneralRelayGeometry.altDiff_pos (g : GeneralRelayGeometry) :
    0 < g.altRelayIrs - g.altEndIrs :=
  sub_pos.mpr g.altEndIrs_lt_altRelayIrs

/-- Replace `relayDist` by a new intermediate placement `xR ∈ (0, 2L)`. -/
def GeneralRelayGeometry.withRelayDist (g : GeneralRelayGeometry) (xR : ℝ)
    (hx₀ : 0 < xR) (hx₂ : xR < 2 * g.halfDist) : GeneralRelayGeometry where
  halfDist := g.halfDist
  relayDist := xR
  altRelayIrs := g.altRelayIrs
  altEndIrs := g.altEndIrs
  halfDist_pos := g.halfDist_pos
  relayDist_pos := hx₀
  relayDist_lt_two_halfDist := hx₂
  altEndIrs_pos := g.altEndIrs_pos
  altEndIrs_lt_altRelayIrs := g.altEndIrs_lt_altRelayIrs

@[simp] theorem GeneralRelayGeometry.withRelayDist_halfDist (g : GeneralRelayGeometry) (xR : ℝ)
    (hx₀ : 0 < xR) (hx₂ : xR < 2 * g.halfDist) :
    (g.withRelayDist xR hx₀ hx₂).halfDist = g.halfDist := by rfl

@[simp] theorem GeneralRelayGeometry.withRelayDist_relayDist (g : GeneralRelayGeometry) (xR : ℝ)
    (hx₀ : 0 < xR) (hx₂ : xR < 2 * g.halfDist) :
    (g.withRelayDist xR hx₀ hx₂).relayDist = xR := by rfl

@[simp] theorem GeneralRelayGeometry.withRelayDist_altRelayIrs (g : GeneralRelayGeometry) (xR : ℝ)
    (hx₀ : 0 < xR) (hx₂ : xR < 2 * g.halfDist) :
    (g.withRelayDist xR hx₀ hx₂).altRelayIrs = g.altRelayIrs := by rfl

@[simp] theorem GeneralRelayGeometry.withRelayDist_altEndIrs (g : GeneralRelayGeometry) (xR : ℝ)
    (hx₀ : 0 < xR) (hx₂ : xR < 2 * g.halfDist) :
    (g.withRelayDist xR hx₀ hx₂).altEndIrs = g.altEndIrs := by rfl

@[simp] theorem GeneralRelayGeometry.withRelayDist_destRelayDist (g : GeneralRelayGeometry)
    (xR : ℝ) (hx₀ : 0 < xR) (hx₂ : xR < 2 * g.halfDist) :
    (g.withRelayDist xR hx₀ hx₂).destRelayDist = 2 * g.halfDist - xR := by rfl

/-- Embed symmetric `RelayGeometry` (`x_R = L`) into `GeneralRelayGeometry`. -/
def RelayGeometry.toGeneral (g : RelayGeometry) : GeneralRelayGeometry where
  halfDist := g.halfDist
  relayDist := g.halfDist
  altRelayIrs := g.altRelayIrs
  altEndIrs := g.altEndIrs
  halfDist_pos := g.halfDist_pos
  relayDist_pos := g.halfDist_pos
  relayDist_lt_two_halfDist := by linarith [g.halfDist_pos]
  altEndIrs_pos := g.altEndIrs_pos
  altEndIrs_lt_altRelayIrs := g.altEndIrs_lt_altRelayIrs

@[simp] theorem RelayGeometry.toGeneral_halfDist (g : RelayGeometry) :
    g.toGeneral.halfDist = g.halfDist := by rfl

@[simp] theorem RelayGeometry.toGeneral_relayDist (g : RelayGeometry) :
    g.toGeneral.relayDist = g.halfDist := by rfl

@[simp] theorem RelayGeometry.toGeneral_altRelayIrs (g : RelayGeometry) :
    g.toGeneral.altRelayIrs = g.altRelayIrs := by rfl

@[simp] theorem RelayGeometry.toGeneral_altEndIrs (g : RelayGeometry) :
    g.toGeneral.altEndIrs = g.altEndIrs := by rfl

@[simp] theorem RelayGeometry.toGeneral_destRelayDist (g : RelayGeometry) :
    g.toGeneral.destRelayDist = g.halfDist := by
  rw [GeneralRelayGeometry.destRelayDist_def]; dsimp [RelayGeometry.toGeneral]; ring

/-- 3D Cartesian position `(0, 0, 0)` of source `S`. -/
noncomputable def genSourcePos (_ : GeneralRelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 0]

/-- 3D Cartesian position `(x_R, 0, 0)` of relay `R`. -/
noncomputable def genRelayPos (g : GeneralRelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[g.relayDist, 0, 0]

/-- 3D Cartesian position `(2L, 0, 0)` of destination `D`. -/
noncomputable def genDestPos (g : GeneralRelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * g.halfDist, 0, 0]

/-- 3D Cartesian position `(x_R, 0, H₁)` of relay-side IRS `I_R` (`I₂`). -/
noncomputable def genRelayIrsPos (g : GeneralRelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[g.relayDist, 0, g.altRelayIrs]

/-- 3D Cartesian position `(0, 0, H₂)` of source-side IRS `I_S` (`I₁`). -/
noncomputable def genSourceIrsPos (g : GeneralRelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, g.altEndIrs]

/-- 3D Cartesian position `(2L, 0, H₂)` of destination-side IRS `I_D` (`I₃`). -/
noncomputable def genDestIrsPos (g : GeneralRelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * g.halfDist, 0, g.altEndIrs]

theorem genSourcePos_def (g : GeneralRelayGeometry) : genSourcePos g = !₂[0, 0, 0] := by rfl
theorem genRelayPos_def (g : GeneralRelayGeometry) : genRelayPos g = !₂[g.relayDist, 0, 0] := by rfl
theorem genDestPos_def (g : GeneralRelayGeometry) :
    genDestPos g = !₂[2 * g.halfDist, 0, 0] := by rfl
theorem genRelayIrsPos_def (g : GeneralRelayGeometry) :
    genRelayIrsPos g = !₂[g.relayDist, 0, g.altRelayIrs] := by rfl
theorem genSourceIrsPos_def (g : GeneralRelayGeometry) :
    genSourceIrsPos g = !₂[0, 0, g.altEndIrs] := by rfl
theorem genDestIrsPos_def (g : GeneralRelayGeometry) :
    genDestIrsPos g = !₂[2 * g.halfDist, 0, g.altEndIrs] := by rfl

@[simp] theorem dist_genSourcePos_genRelayPos (g : GeneralRelayGeometry) :
    dist (genSourcePos g) (genRelayPos g) = g.relayDist := by
  rw [genSourcePos_def, genRelayPos_def, dist_vec3_eq_gen]
  have h : (0 - g.relayDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = g.relayDist ^ 2 := by ring
  rw [h, Real.sqrt_sq g.relayDist_pos.le]

@[simp] theorem dist_genRelayPos_genDestPos (g : GeneralRelayGeometry) :
    dist (genRelayPos g) (genDestPos g) = g.destRelayDist := by
  rw [genRelayPos_def, genDestPos_def, dist_vec3_eq_gen]
  have h : (g.relayDist - 2 * g.halfDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 =
      g.destRelayDist ^ 2 := by rw [GeneralRelayGeometry.destRelayDist_def]; ring
  rw [h, Real.sqrt_sq g.destRelayDist_pos.le]

@[simp] theorem dist_genSourcePos_genRelayIrsPos (g : GeneralRelayGeometry) :
    dist (genSourcePos g) (genRelayIrsPos g) =
      Real.sqrt (g.relayDist ^ 2 + g.altRelayIrs ^ 2) := by
  rw [genSourcePos_def, genRelayIrsPos_def, dist_vec3_eq_gen]; congr 1; ring

@[simp] theorem dist_genRelayIrsPos_genRelayPos (g : GeneralRelayGeometry) :
    dist (genRelayIrsPos g) (genRelayPos g) = g.altRelayIrs := by
  rw [genRelayIrsPos_def, genRelayPos_def, dist_vec3_eq_gen]
  have h : (g.relayDist - g.relayDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (g.altRelayIrs - 0) ^ 2 =
      g.altRelayIrs ^ 2 := by ring
  rw [h, Real.sqrt_sq g.altRelayIrs_pos.le]

@[simp] theorem dist_genRelayPos_genRelayIrsPos (g : GeneralRelayGeometry) :
    dist (genRelayPos g) (genRelayIrsPos g) = g.altRelayIrs := by
  rw [dist_comm, dist_genRelayIrsPos_genRelayPos]

@[simp] theorem dist_genRelayIrsPos_genDestPos (g : GeneralRelayGeometry) :
    dist (genRelayIrsPos g) (genDestPos g) =
      Real.sqrt (g.destRelayDist ^ 2 + g.altRelayIrs ^ 2) := by
  rw [genRelayIrsPos_def, genDestPos_def, dist_vec3_eq_gen,
    GeneralRelayGeometry.destRelayDist_def]
  congr 1; ring

@[simp] theorem dist_genSourcePos_genSourceIrsPos (g : GeneralRelayGeometry) :
    dist (genSourcePos g) (genSourceIrsPos g) = g.altEndIrs := by
  rw [genSourcePos_def, genSourceIrsPos_def, dist_vec3_eq_gen]
  have h : (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (0 - g.altEndIrs) ^ 2 = g.altEndIrs ^ 2 := by ring
  rw [h, Real.sqrt_sq g.altEndIrs_pos.le]

@[simp] theorem dist_genSourceIrsPos_genRelayPos (g : GeneralRelayGeometry) :
    dist (genSourceIrsPos g) (genRelayPos g) =
      Real.sqrt (g.relayDist ^ 2 + g.altEndIrs ^ 2) := by
  rw [genSourceIrsPos_def, genRelayPos_def, dist_vec3_eq_gen]; congr 1; ring

@[simp] theorem dist_genRelayPos_genDestIrsPos (g : GeneralRelayGeometry) :
    dist (genRelayPos g) (genDestIrsPos g) =
      Real.sqrt (g.destRelayDist ^ 2 + g.altEndIrs ^ 2) := by
  rw [genRelayPos_def, genDestIrsPos_def, dist_vec3_eq_gen,
    GeneralRelayGeometry.destRelayDist_def]
  congr 1; ring

@[simp] theorem dist_genDestIrsPos_genDestPos (g : GeneralRelayGeometry) :
    dist (genDestIrsPos g) (genDestPos g) = g.altEndIrs := by
  rw [genDestIrsPos_def, genDestPos_def, dist_vec3_eq_gen]
  have h : (2 * g.halfDist - 2 * g.halfDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (g.altEndIrs - 0) ^ 2 =
      g.altEndIrs ^ 2 := by ring
  rw [h, Real.sqrt_sq g.altEndIrs_pos.le]

@[simp] theorem dist_genSourceIrsPos_genRelayIrsPos (g : GeneralRelayGeometry) :
    dist (genSourceIrsPos g) (genRelayIrsPos g) =
      Real.sqrt (g.relayDist ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2) := by
  rw [genSourceIrsPos_def, genRelayIrsPos_def, dist_vec3_eq_gen]; congr 1; ring

@[simp] theorem dist_genRelayIrsPos_genDestIrsPos (g : GeneralRelayGeometry) :
    dist (genRelayIrsPos g) (genDestIrsPos g) =
      Real.sqrt (g.destRelayDist ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2) := by
  rw [genRelayIrsPos_def, genDestIrsPos_def, dist_vec3_eq_gen,
    GeneralRelayGeometry.destRelayDist_def]
  congr 1; ring

theorem dist_genSourceIrsPos_genRelayIrsPos_pos (g : GeneralRelayGeometry) :
    0 < dist (genSourceIrsPos g) (genRelayIrsPos g) := by
  rw [dist_genSourceIrsPos_genRelayIrsPos]
  exact Real.sqrt_pos.mpr (by positivity [g.relayDist_pos])

theorem dist_genRelayIrsPos_genDestIrsPos_pos (g : GeneralRelayGeometry) :
    0 < dist (genRelayIrsPos g) (genDestIrsPos g) := by
  rw [dist_genRelayIrsPos_genDestIrsPos]
  exact Real.sqrt_pos.mpr (by positivity [g.destRelayDist_pos])

/-- Generalized channel parameters supporting independent source power `P_S = base.txPower`
and relay power `P_R = txPowerR` (Footnote 2, `you_WCL.tex:350`). -/
@[ext]
structure GeneralChannelParams where
  /-- Shared propagation, noise, wavelength, spacing, and source transmit power `P_S > 0`. -/
  base : ChannelParams
  /-- Relay transmit power `P_R > 0`, in Watts. -/
  txPowerR : ℝ
  /-- Positivity of relay transmit power `P_R > 0`. -/
  txPowerR_pos : 0 < txPowerR

/-- Source transmit power `P_S > 0`. -/
def GeneralChannelParams.txPowerS (p : GeneralChannelParams) : ℝ := p.base.txPower

theorem GeneralChannelParams.txPowerS_def (p : GeneralChannelParams) :
    p.txPowerS = p.base.txPower := by rfl

theorem GeneralChannelParams.txPowerS_pos (p : GeneralChannelParams) : 0 < p.txPowerS :=
  p.base.txPower_pos

/-- Source transmit SNR ratio `P_S / σ²`. -/
noncomputable def snrRatioS (p : GeneralChannelParams) : ℝ := snrRatio p.base

/-- Relay transmit SNR ratio `P_R / σ²`. -/
noncomputable def snrRatioR (p : GeneralChannelParams) : ℝ := p.txPowerR / p.base.noisePower

theorem snrRatioS_def (p : GeneralChannelParams) : snrRatioS p = snrRatio p.base := by rfl
theorem snrRatioR_def (p : GeneralChannelParams) :
    snrRatioR p = p.txPowerR / p.base.noisePower := by rfl

theorem snrRatioS_pos (p : GeneralChannelParams) : 0 < snrRatioS p := snrRatio_pos p.base
theorem snrRatioR_pos (p : GeneralChannelParams) : 0 < snrRatioR p :=
  div_pos p.txPowerR_pos p.base.noisePower_pos

/-- Embed equal-power `ChannelParams` (`P_S = P_R = P`) into `GeneralChannelParams`. -/
def ChannelParams.toGeneral (p : ChannelParams) : GeneralChannelParams where
  base := p
  txPowerR := p.txPower
  txPowerR_pos := p.txPower_pos

@[simp] theorem ChannelParams.toGeneral_base (p : ChannelParams) :
    p.toGeneral.base = p := by rfl

@[simp] theorem ChannelParams.toGeneral_txPowerR (p : ChannelParams) :
    p.toGeneral.txPowerR = p.txPower := by rfl

@[simp] theorem ChannelParams.toGeneral_snrRatioS (p : ChannelParams) :
    snrRatioS p.toGeneral = snrRatio p := by rfl

@[simp] theorem ChannelParams.toGeneral_snrRatioR (p : ChannelParams) :
    snrRatioR p.toGeneral = snrRatio p := by rfl

/-- Construct `GeneralChannelParams` from baseline parameters and arbitrary `(P_S, P_R > 0)`. -/
def GeneralChannelParams.withPowers (p : ChannelParams) (PS PR : ℝ) (hPS : 0 < PS)
    (hPR : 0 < PR) : GeneralChannelParams where
  base := { p with txPower := PS, txPower_pos := hPS }
  txPowerR := PR
  txPowerR_pos := hPR

@[simp] theorem GeneralChannelParams.withPowers_txPowerS (p : ChannelParams) (PS PR : ℝ)
    (hPS : 0 < PS) (hPR : 0 < PR) : (GeneralChannelParams.withPowers p PS PR hPS hPR).txPowerS =
      PS := by rfl

@[simp] theorem GeneralChannelParams.withPowers_txPowerR (p : ChannelParams) (PS PR : ℝ)
    (hPS : 0 < PS) (hPR : 0 < PR) : (GeneralChannelParams.withPowers p PS PR hPS hPR).txPowerR =
      PR := by rfl

/-- Explicit relay position `x_R = 2L / (1 + (P_R / P_S)^{1/α})` balancing direct-link
received SNRs `P_S / x_R^α = P_R / (2L - x_R)^α`. -/
noncomputable def genDirectBalanceDist (L PS PR α : ℝ) : ℝ :=
  2 * L / (1 + (PR / PS) ^ (1 / α))

theorem genDirectBalanceDist_def (L PS PR α : ℝ) :
    genDirectBalanceDist L PS PR α = 2 * L / (1 + (PR / PS) ^ (1 / α)) := by rfl

theorem genDirectBalanceDist_mem_Ioo {L PS PR α : ℝ} (hL : 0 < L) (hPS : 0 < PS)
    (hPR : 0 < PR) :
    genDirectBalanceDist L PS PR α ∈ Set.Ioo 0 (2 * L) := by
  have hr : 0 < (PR / PS) ^ (1 / α) := Real.rpow_pos_of_pos (div_pos hPR hPS) _
  rw [genDirectBalanceDist_def]
  exact ⟨div_pos (by linarith) (by linarith), div_lt_self (by linarith) (by linarith)⟩

theorem direct_snr_balanced_at_genDirectBalanceDist {L PS PR α : ℝ} (hL : 0 < L)
    (hPS : 0 < PS) (hPR : 0 < PR) (hα : 0 < α) :
    let xR := genDirectBalanceDist L PS PR α
    PS / xR ^ α = PR / (2 * L - xR) ^ α := by
  intro xR
  set r := (PR / PS) ^ (1 / α)
  have hrpos : 0 < r := Real.rpow_pos_of_pos (div_pos hPR hPS) _
  have hxpos : 0 < xR := (genDirectBalanceDist_mem_Ioo hL hPS hPR).1
  have hsub : 2 * L - xR = r * xR := by
    change 2 * L - 2 * L / (1 + r) = r * (2 * L / (1 + r))
    have h1 : (1 + r : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hrpow : r ^ α = PR / PS := by
    dsimp only [r]
    rw [← Real.rpow_mul (div_pos hPR hPS).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hsub, Real.mul_rpow hrpos.le hxpos.le, hrpow]
  have hxpow : xR ^ α ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
  field_simp

end GeneralModel

/-! ### 2. Generalized Single-IRS Capacities, Balancing, and Scaling Orders -/

section GeneralSingleIrs

/-- Closed-form single-hop amplitude gain `β₀^{1/2}/x^{α/2} + M β₀/(H^{α/2}(H² + x²)^{α/4})`
for hop distance `x > 0` and IRS altitude `H > 0`. -/
noncomputable def genSingleHopGain (p : GeneralChannelParams) (H x : ℝ) (M : ℕ) : ℝ :=
  p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) +
    (M : ℝ) * p.base.refGain /
      (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))

theorem genSingleHopGain_def (p : GeneralChannelParams) (H x : ℝ) (M : ℕ) :
    genSingleHopGain p H x M =
      p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) +
        (M : ℝ) * p.base.refGain /
          (H ^ (p.base.pathLossExp / 2 : ℝ) *
            (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by rfl

private lemma genSingleHopGain_pos (p : GeneralChannelParams) {H x : ℝ} (hH : 0 < H) (hx : 0 < x)
    (M : ℕ) : 0 < genSingleHopGain p H x M := by
  have := p.base.refGain_pos
  have h1 : 0 < p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) := by positivity
  have hsq : 0 ≤ H ^ 2 + x ^ 2 := by positivity
  have h2 : 0 ≤ (M : ℝ) * p.base.refGain /
      (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
      (mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hsq _))
  rw [genSingleHopGain_def]; linarith

private lemma genSingleHopGain_strictAntiOn (p : GeneralChannelParams) {H : ℝ} (hH : 0 < H)
    (M : ℕ) : StrictAntiOn (fun x ↦ genSingleHopGain p H x M) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hα2 : 0 < p.base.pathLossExp / 2 := half_pos p.base.pathLossExp_pos
  have hα4 : 0 < p.base.pathLossExp / 4 := by linarith [p.base.pathLossExp_pos]
  have h1 : p.base.refGain ^ (1 / 2 : ℝ) / y ^ (p.base.pathLossExp / 2 : ℝ) <
      p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos p.base.refGain_pos _)
      (Real.rpow_pos_of_pos hxpos _) (Real.rpow_lt_rpow hxpos.le hxy hα2)
  have hsq_lt : H ^ 2 + x ^ 2 < H ^ 2 + y ^ 2 := by nlinarith
  have h2 : (M : ℝ) * p.base.refGain /
      (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + y ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) ≤
      (M : ℝ) * p.base.refGain /
        (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
    refine div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
      (mul_pos (Real.rpow_pos_of_pos hH _) (Real.rpow_pos_of_pos (by positivity) _)) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hsq_lt.le hα4.le) (Real.rpow_nonneg hH.le _)
  dsimp only
  rw [genSingleHopGain_def, genSingleHopGain_def]
  linarith

private lemma genSingleHopGain_continuousOn (p : GeneralChannelParams) {H : ℝ} (hH : 0 < H)
    (M : ℕ) : ContinuousOn (fun x ↦ genSingleHopGain p H x M) (Set.Ioi 0) := by
  intro x hx
  have hxne : (x : ℝ) ≠ 0 := ne_of_gt hx
  have hxden : x ^ (p.base.pathLossExp / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hx _).ne'
  have hsq : 0 < H ^ 2 + x ^ 2 := by positivity
  have hden2 : H ^ (p.base.pathLossExp / 2 : ℝ) *
      (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hH _).ne' (Real.rpow_pos_of_pos hsq _).ne'
  have hc1 : ContinuousAt (fun t : ℝ ↦
      p.base.refGain ^ (1 / 2 : ℝ) / t ^ (p.base.pathLossExp / 2 : ℝ)) x :=
    continuousAt_const.div (continuousAt_id.rpow_const (Or.inl hxne)) hxden
  have hc2 : ContinuousAt (fun t : ℝ ↦ (M : ℝ) * p.base.refGain /
      (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + t ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))) x :=
    continuousAt_const.div (continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const (Or.inl hsq.ne'))) hden2
  exact (hc1.add hc2).continuousWithinAt

/-- `S → R` effective channel for single-IRS near `R` under general geometry `g` and params `p`. -/
noncomputable def genSingleIrsNearRChannelSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p.base (genSourcePos g) (genRelayPos g))
    (fun i ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
      angIR UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
    (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genRelayIrsPos g)
      angSI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
    Φ

/-- `R → D` effective channel for single-IRS near `R` under general geometry `g` and params `p`. -/
noncomputable def genSingleIrsNearRChannelRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p.base (genRelayPos g) (genDestPos g))
    (fun i ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genDestPos g)
      angID UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
    (fun i ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
      angRI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
    Φ

/-- `S → R` hop rate under generalized single-IRS deployment near `R` (using `P_S`). -/
noncomputable def genSingleIrsNearRRateSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatioS p * ‖genSingleIrsNearRChannelSR g p angSI sI angIR Φ‖ ^ 2)

/-- `R → D` hop rate under generalized single-IRS deployment near `R` (using `P_R`). -/
noncomputable def genSingleIrsNearRRateRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatioR p * ‖genSingleIrsNearRChannelRD g p angRI sI angID Φ‖ ^ 2)

/-- End-to-end half-duplex DF capacity `C^(R)` for generalized geometry and unequal powers. -/
noncomputable def genSingleIrsNearRCapacity (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M)
    (angIR angRI angID : LinkAngles) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup (genSingleIrsNearRRateSR g p angSI sI angIR ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))
    (sSup (genSingleIrsNearRRateRD g p angRI sI angID ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))

theorem genSingleIrsNearRCapacity_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M)
    (angIR angRI angID : LinkAngles) :
    genSingleIrsNearRCapacity g p angSI sI angIR angRI angID =
      (1 / 2 : ℝ) * min
        (sSup (genSingleIrsNearRRateSR g p angSI sI angIR ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}))
        (sSup (genSingleIrsNearRRateRD g p angRI sI angID ''
          {Φ | InformationTheory.IsUnimodularDiag Φ})) := by rfl

/-- Closed-form maximum `S → R` hop rate under generalized single-IRS deployment near `R`. -/
theorem sSup_genSingleIrsNearRRateSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (genSingleIrsNearRRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatioS p * genSingleHopGain p g.altRelayIrs g.relayDist M ^ 2) := by
  have hfn : genSingleIrsNearRRateSR g p angSI sI angIR = fun Φ ↦
      Real.logb 2 (1 + snrRatioS p * ‖InformationTheory.singleReflectChannel
        (scalarLosGain p.base (genSourcePos g) (genRelayPos g))
        (fun i ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
          angIR UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
        (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genRelayIrsPos g)
          angSI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ‖ ^ 2) := rfl
  have hgR : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖star (losLinkMatrix p.base (genRelayIrsPos g) (genRelayPos g)
        angIR UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ) := by
    intro i
    rw [norm_star, norm_losLinkMatrix, dist_genRelayIrsPos_genRelayPos,
      norm_losLinkGain p.base g.altRelayIrs_pos]
  have hgT : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖losLinkMatrix p.base (genSourcePos g) (genRelayIrsPos g)
        angSI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) /
          (g.altRelayIrs ^ 2 + g.relayDist ^ 2) ^ (p.base.pathLossExp / 4 : ℝ) := by
    intro i
    rw [norm_losLinkMatrix, dist_genSourcePos_genRelayIrsPos,
      norm_losLinkGain_sqrt p.base (by positivity [g.relayDist_pos]), add_comm]
  rw [hfn, sSup_logb_reflectRate_eq_gen (snrRatioS_pos p).le, scalarLosGain_def,
    dist_genSourcePos_genRelayPos, norm_losLinkGain p.base g.relayDist_pos]
  have hsum := reflectGain_sum_eq_gen p.base hgR hgT
  rw [UpaPartition.card_prod_eq] at hsum
  rw [hsum, genSingleHopGain_def]

/-- Closed-form maximum `R → D` hop rate under generalized single-IRS deployment near `R`. -/
theorem sSup_genSingleIrsNearRRateRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (genSingleIrsNearRRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatioR p * genSingleHopGain p g.altRelayIrs g.destRelayDist M ^ 2) := by
  have hfn : genSingleIrsNearRRateRD g p angRI sI angID = fun Φ ↦
      Real.logb 2 (1 + snrRatioR p * ‖InformationTheory.singleReflectChannel
        (scalarLosGain p.base (genRelayPos g) (genDestPos g))
        (fun i ↦ star (losLinkMatrix p.base (genRelayIrsPos g) (genDestPos g)
          angID UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
        (fun i ↦ losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
          angRI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ‖ ^ 2) := rfl
  have hgR : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖star (losLinkMatrix p.base (genRelayIrsPos g) (genDestPos g)
        angID UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) /
          (g.altRelayIrs ^ 2 + g.destRelayDist ^ 2) ^ (p.base.pathLossExp / 4 : ℝ) := by
    intro i
    rw [norm_star, norm_losLinkMatrix, dist_genRelayIrsPos_genDestPos,
      norm_losLinkGain_sqrt p.base (by positivity [g.destRelayDist_pos]), add_comm]
  have hgT : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖losLinkMatrix p.base (genRelayPos g) (genRelayIrsPos g)
        angRI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ) := by
    intro i
    rw [norm_losLinkMatrix, dist_genRelayPos_genRelayIrsPos,
      norm_losLinkGain p.base g.altRelayIrs_pos]
  rw [hfn, sSup_logb_reflectRate_eq_gen (snrRatioR_pos p).le, scalarLosGain_def,
    dist_genRelayPos_genDestPos, norm_losLinkGain p.base g.destRelayDist_pos]
  have hsum := reflectGain_sum_eq_gen p.base hgR hgT
  rw [UpaPartition.card_prod_eq,
    mul_comm ((g.altRelayIrs ^ 2 + g.destRelayDist ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))] at hsum
  rw [hsum, genSingleHopGain_def]

/-- Exact closed-form capacity `C^(R)` for generalized single-IRS deployment near `R`. -/
theorem genSingleIrsNearRCapacity_eq (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR angRI angID : LinkAngles) :
    genSingleIrsNearRCapacity g p angSI sI angIR angRI angID =
      min
        (InformationTheory.halfLog2Rate
          (snrRatioS p * genSingleHopGain p g.altRelayIrs g.relayDist M ^ 2))
        (InformationTheory.halfLog2Rate
          (snrRatioR p * genSingleHopGain p g.altRelayIrs g.destRelayDist M ^ 2)) := by
  rw [genSingleIrsNearRCapacity_def, sSup_genSingleIrsNearRRateSR, sSup_genSingleIrsNearRRateRD,
    half_min_two_mul]

/-- Consistency check: `genSingleIrsNearRCapacity` specializes to `singleIrsNearRCapacity` when
`x_R = L` and `P_S = P_R = P`. -/
theorem genSingleIrsNearRCapacity_toGeneral (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR angRI angID : LinkAngles) :
    genSingleIrsNearRCapacity g.toGeneral p.toGeneral angSI sI angIR angRI angID =
      singleIrsNearRCapacity g p angSI sI angIR angRI angID := by
  rw [genSingleIrsNearRCapacity_eq, singleIrsNearRCapacity_eq]
  simp [genSingleHopGain_def]

private lemma exists_small_hop_gt (p : GeneralChannelParams) {H L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (M : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ x ∈ Set.Ioo 0 L, B < genSingleHopGain p H x M := by
  have hα : 0 < p.base.pathLossExp := p.base.pathLossExp_pos
  have hα2 : 0 < p.base.pathLossExp / 2 := half_pos hα
  let u : ℝ := (p.base.refGain ^ (1 / 2 : ℝ) / (2 * B)) ^ (2 / p.base.pathLossExp)
  have hu : 0 < u := Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _) (by positivity)) _
  let x : ℝ := min (L / 2) u
  have hx0 : 0 < x := lt_min (half_pos hL) hu
  have hxL : x < L := (min_le_left _ _).trans_lt (half_lt_self hL)
  have hxu : x ≤ u := min_le_right _ _
  have hurpow : u ^ (p.base.pathLossExp / 2 : ℝ) = p.base.refGain ^ (1 / 2 : ℝ) / (2 * B) := by
    dsimp only [u]
    rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _) (by positivity)).le,
      show (2 / p.base.pathLossExp) * (p.base.pathLossExp / 2) = 1 by field_simp,
      Real.rpow_one]
  have hxrpow : x ^ (p.base.pathLossExp / 2 : ℝ) ≤ p.base.refGain ^ (1 / 2 : ℝ) / (2 * B) := by
    simpa [hurpow] using Real.rpow_le_rpow hx0.le hxu hα2.le
  have h2B : 2 * B ≤ p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)]
    have hmul := mul_le_mul_of_nonneg_left hxrpow (by positivity : 0 ≤ 2 * B)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  have hterm2 : 0 ≤ (M : ℝ) * p.base.refGain /
      (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
    have hsq : 0 ≤ H ^ 2 + x ^ 2 := by positivity
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
      (mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hsq _))
  refine ⟨x, ⟨hx0, hxL⟩, ?_⟩
  rw [genSingleHopGain_def]
  linarith

/-- **Footnote 2 (Rate-balancing intermediate relay placement for single-IRS near `R`)**:
for arbitrary transmit powers `(P_S, P_R)`, altitudes `0 < H₂ < H₁`, and element count `M`, there
exists a unique horizontal relay position `x_R ∈ (0, 2L)` balancing the optimal `S → R` and
`R → D` hop rates under single-IRS deployment near `R`. -/
theorem existsUnique_relayDist_eq_singleIrsNearR_rates (g : GeneralRelayGeometry)
    (p : GeneralChannelParams) (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M)
    (angIR angRI angID : LinkAngles) :
    ∃! xR : ℝ, ∃ hx : xR ∈ Set.Ioo 0 (2 * g.halfDist),
      sSup (genSingleIrsNearRRateSR (g.withRelayDist xR hx.1 hx.2) p angSI sI angIR ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}) =
        sSup (genSingleIrsNearRRateRD (g.withRelayDist xR hx.1 hx.2) p angRI sI angID ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
  let fSR : ℝ → ℝ := fun x ↦
    2 * InformationTheory.halfLog2Rate
      (snrRatioS p * genSingleHopGain p g.altRelayIrs x M ^ 2)
  let fRD : ℝ → ℝ := fun x ↦
    2 * InformationTheory.halfLog2Rate
      (snrRatioR p * genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x) M ^ 2)
  have heval : ∀ (x : ℝ) (hx : x ∈ Set.Ioo 0 (2 * g.halfDist)),
      sSup (genSingleIrsNearRRateSR (g.withRelayDist x hx.1 hx.2) p angSI sI angIR ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}) = fSR x ∧
      sSup (genSingleIrsNearRRateRD (g.withRelayDist x hx.1 hx.2) p angRI sI angID ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}) = fRD x := by
    intro x hx
    rw [sSup_genSingleIrsNearRRateSR, sSup_genSingleIrsNearRRateRD]
    simp [fSR, fRD]
  have hfSR_anti : StrictAntiOn fSR (Set.Ioo 0 (2 * g.halfDist)) := by
    intro x hx y hy hxy
    have hx_pos := genSingleHopGain_pos p g.altRelayIrs_pos hx.1 M
    have hy_pos := genSingleHopGain_pos p g.altRelayIrs_pos hy.1 M
    have hhop := genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M hx.1 hy.1 hxy
    have hsq : genSingleHopGain p g.altRelayIrs y M ^ 2 <
        genSingleHopGain p g.altRelayIrs x M ^ 2 := sq_lt_sq' (by linarith) hhop
    have hsnr := mul_lt_mul_of_pos_left hsq (snrRatioS_pos p)
    have hr := InformationTheory.halfLog2Rate_strictMono
      (by linarith [mul_nonneg (snrRatioS_pos p).le (sq_nonneg
        (genSingleHopGain p g.altRelayIrs y M))]) hsnr
    dsimp only [fSR]; linarith
  have hfRD_mono : StrictMonoOn fRD (Set.Ioo 0 (2 * g.halfDist)) := by
    intro x hx y hy hxy
    have hx' : 0 < 2 * g.halfDist - x := sub_pos.mpr hx.2
    have hy' : 0 < 2 * g.halfDist - y := sub_pos.mpr hy.2
    have hhop := genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M hy' hx' (by linarith)
    have hy_pos := genSingleHopGain_pos p g.altRelayIrs_pos hy' M
    have hsq : genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x) M ^ 2 <
        genSingleHopGain p g.altRelayIrs (2 * g.halfDist - y) M ^ 2 := by
      have hx_pos := genSingleHopGain_pos p g.altRelayIrs_pos hx' M
      exact sq_lt_sq' (by linarith) hhop
    have hsnr := mul_lt_mul_of_pos_left hsq (snrRatioR_pos p)
    have hr := InformationTheory.halfLog2Rate_strictMono
      (by linarith [mul_nonneg (snrRatioR_pos p).le (sq_nonneg
        (genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x) M))]) hsnr
    dsimp only [fRD]; linarith
  have hcont_base : ∀ (γ : ℝ) (hγ : 0 ≤ γ),
      ContinuousOn (fun x : ℝ ↦ 2 * InformationTheory.halfLog2Rate
        (γ * genSingleHopGain p g.altRelayIrs x M ^ 2)) (Set.Ioi 0) := by
    intro γ hγ
    have hhop := genSingleHopGain_continuousOn p g.altRelayIrs_pos M
    have harg : ContinuousOn (fun x : ℝ ↦ 1 + γ * genSingleHopGain p g.altRelayIrs x M ^ 2)
        (Set.Ioi 0) := continuousOn_const.add (continuousOn_const.mul (hhop.pow 2))
    have hlog : ContinuousOn
        (fun x : ℝ ↦ Real.log (1 + γ * genSingleHopGain p g.altRelayIrs x M ^ 2)) (Set.Ioi 0) :=
      harg.log (fun x _ ↦ ne_of_gt (by positivity))
    have hlogb : ContinuousOn
        (fun x : ℝ ↦ Real.logb 2 (1 + γ * genSingleHopGain p g.altRelayIrs x M ^ 2))
        (Set.Ioi 0) := hlog.div_const (Real.log 2)
    have hfin : ContinuousOn
        (fun x : ℝ ↦
          (2 : ℝ) * ((1 / 2 : ℝ) *
            Real.logb 2 (1 + γ * genSingleHopGain p g.altRelayIrs x M ^ 2)))
        (Set.Ioi 0) := continuousOn_const.mul (continuousOn_const.mul hlogb)
    refine hfin.congr (fun x _ ↦ ?_)
    rw [InformationTheory.halfLog2Rate_def]
  have hSR_cont : ContinuousOn fSR (Set.Ioo 0 (2 * g.halfDist)) :=
    (hcont_base (snrRatioS p) (snrRatioS_pos p).le).mono (fun _ hx ↦ hx.1)
  have hRD_cont : ContinuousOn fRD (Set.Ioo 0 (2 * g.halfDist)) := by
    have hcomp : ContinuousOn
        ((fun t : ℝ ↦ 2 * InformationTheory.halfLog2Rate
          (snrRatioR p * genSingleHopGain p g.altRelayIrs t M ^ 2)) ∘
          (fun x : ℝ ↦ 2 * g.halfDist - x))
        (Set.Ioo 0 (2 * g.halfDist)) :=
      (hcont_base (snrRatioR p) (snrRatioR_pos p).le).comp
        (continuousOn_const.sub continuousOn_id) (fun _ hx ↦ sub_pos.mpr hx.2)
    exact hcomp
  let hL := genSingleHopGain p g.altRelayIrs g.halfDist M
  have hhL_pos : 0 < hL := genSingleHopGain_pos p g.altRelayIrs_pos g.halfDist_pos M
  have hB1 : 0 < Real.sqrt (snrRatioR p / snrRatioS p) * hL :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (snrRatioR_pos p) (snrRatioS_pos p))) hhL_pos
  have hB2 : 0 < Real.sqrt (snrRatioS p / snrRatioR p) * hL :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (snrRatioS_pos p) (snrRatioR_pos p))) hhL_pos
  obtain ⟨x₁, hx₁, hhop1⟩ := exists_small_hop_gt p g.altRelayIrs_pos g.halfDist_pos M hB1
  obtain ⟨y₂, hy₂, hhop2⟩ := exists_small_hop_gt p g.altRelayIrs_pos g.halfDist_pos M hB2
  let x₂ : ℝ := 2 * g.halfDist - y₂
  have hx₁_Ioo : x₁ ∈ Set.Ioo 0 (2 * g.halfDist) := ⟨hx₁.1, by linarith [hx₁.2, g.halfDist_pos]⟩
  have hx₂_Ioo : x₂ ∈ Set.Ioo 0 (2 * g.halfDist) :=
    ⟨by dsimp only [x₂]; linarith [hy₂.2, g.halfDist_pos], by dsimp only [x₂]; linarith [hy₂.1]⟩
  have hx₁₂ : x₁ ≤ x₂ := by dsimp only [x₂]; linarith [hx₁.2, hy₂.2]
  have hDx₁ : fRD x₁ - fSR x₁ < 0 := by
    have hRD_lt : genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₁) M < hL :=
      genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M g.halfDist_pos
        (sub_pos.mpr hx₁_Ioo.2) (by linarith [hx₁.2])
    have hsq1 : snrRatioR p / snrRatioS p * hL ^ 2 <
        genSingleHopGain p g.altRelayIrs x₁ M ^ 2 := by
      have hB1sq : (Real.sqrt (snrRatioR p / snrRatioS p) * hL) ^ 2 =
          snrRatioR p / snrRatioS p * hL ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_pos (snrRatioR_pos p) (snrRatioS_pos p)).le]
      rw [← hB1sq]
      exact sq_lt_sq' (by linarith) hhop1
    have hsq2 : snrRatioR p * genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₁) M ^ 2 <
        snrRatioS p * genSingleHopGain p g.altRelayIrs x₁ M ^ 2 := by
      have hRD_pos := genSingleHopGain_pos p g.altRelayIrs_pos (sub_pos.mpr hx₁_Ioo.2) M
      have hlt_sq : genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₁) M ^ 2 < hL ^ 2 :=
        sq_lt_sq' (by linarith) hRD_lt
      have hmul : snrRatioR p / snrRatioS p *
          genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₁) M ^ 2 <
          genSingleHopGain p g.altRelayIrs x₁ M ^ 2 := by
        have hpos_r : 0 < snrRatioR p / snrRatioS p := div_pos (snrRatioR_pos p) (snrRatioS_pos p)
        exact (mul_lt_mul_of_pos_left hlt_sq hpos_r).trans hsq1
      have hS := snrRatioS_pos p
      have hmul' := mul_lt_mul_of_pos_left hmul hS
      rwa [← mul_assoc, mul_div_cancel₀ _ hS.ne'] at hmul'
    have hr := InformationTheory.halfLog2Rate_strictMono
      (by linarith [mul_nonneg (snrRatioR_pos p).le (sq_nonneg
        (genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₁) M))]) hsq2
    dsimp only [fRD, fSR]; linarith
  have hDx₂ : 0 < fRD x₂ - fSR x₂ := by
    have hSR_lt : genSingleHopGain p g.altRelayIrs x₂ M < hL :=
      genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M g.halfDist_pos
        hx₂_Ioo.1 (by dsimp only [x₂]; linarith [hy₂.2])
    have hy₂_eq : 2 * g.halfDist - x₂ = y₂ := by dsimp only [x₂]; ring
    have hsq1 : snrRatioS p / snrRatioR p * hL ^ 2 <
        genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₂) M ^ 2 := by
      have hB2sq : (Real.sqrt (snrRatioS p / snrRatioR p) * hL) ^ 2 =
          snrRatioS p / snrRatioR p * hL ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_pos (snrRatioS_pos p) (snrRatioR_pos p)).le]
      rw [← hB2sq, hy₂_eq]
      exact sq_lt_sq' (by linarith) hhop2
    have hsq2 : snrRatioS p * genSingleHopGain p g.altRelayIrs x₂ M ^ 2 <
        snrRatioR p * genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₂) M ^ 2 := by
      have hSR_pos := genSingleHopGain_pos p g.altRelayIrs_pos hx₂_Ioo.1 M
      have hlt_sq : genSingleHopGain p g.altRelayIrs x₂ M ^ 2 < hL ^ 2 :=
        sq_lt_sq' (by linarith) hSR_lt
      have hmul : snrRatioS p / snrRatioR p * genSingleHopGain p g.altRelayIrs x₂ M ^ 2 <
          genSingleHopGain p g.altRelayIrs (2 * g.halfDist - x₂) M ^ 2 := by
        have hpos_r : 0 < snrRatioS p / snrRatioR p := div_pos (snrRatioS_pos p) (snrRatioR_pos p)
        exact (mul_lt_mul_of_pos_left hlt_sq hpos_r).trans hsq1
      have hR := snrRatioR_pos p
      have hmul' := mul_lt_mul_of_pos_left hmul hR
      rwa [← mul_assoc, mul_div_cancel₀ _ hR.ne'] at hmul'
    have hr := InformationTheory.halfLog2Rate_strictMono
      (by linarith [mul_nonneg (snrRatioS_pos p).le (sq_nonneg
        (genSingleHopGain p g.altRelayIrs x₂ M))]) hsq2
    dsimp only [fRD, fSR]; linarith
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo 0 (2 * g.halfDist) := fun t ht ↦
    ⟨lt_of_lt_of_le hx₁_Ioo.1 ht.1, lt_of_le_of_lt ht.2 hx₂_Ioo.2⟩
  have hD_cont : ContinuousOn (fun x ↦ fRD x - fSR x) (Set.Icc x₁ x₂) :=
    (hRD_cont.sub hSR_cont).mono hsub
  obtain ⟨xR, hxR_Ioo, hxR_eq⟩ := intermediate_value_Ioo hx₁₂ hD_cont ⟨hDx₁, hDx₂⟩
  have hxR_dom : xR ∈ Set.Ioo 0 (2 * g.halfDist) := hsub (Set.Ioo_subset_Icc_self hxR_Ioo)
  refine ⟨xR, ⟨hxR_dom, ?_⟩, ?_⟩
  · rw [(heval xR hxR_dom).1, (heval xR hxR_dom).2]; linarith
  · rintro y ⟨hy_dom, hy_eq⟩
    rw [(heval y hy_dom).1, (heval y hy_dom).2] at hy_eq
    have hxR_eq' : fSR xR = fRD xR := by linarith
    rcases lt_trichotomy y xR with hyx | rfl | hxy
    · have h1 := hfSR_anti hy_dom hxR_dom hyx
      have h2 := hfRD_mono hy_dom hxR_dom hyx
      linarith
    · rfl
    · have h1 := hfSR_anti hxR_dom hy_dom hxy
      have h2 := hfRD_mono hxR_dom hy_dom hxy
      linarith

/-- **Footnote 2 (Arbitrary-placement single-IRS near-`R` scaling order `1`)**: for any unequal
powers `(P_S, P_R)` and **any** sequence of intermediate relay placements `xR M ∈ (0, 2L)`
(in particular including the per-`M` rate-balancing placement), `C^(R)(xR M) / log₂ M → 1`. -/
theorem genSingleIrsNearR_varying_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (xR : ℕ → ℝ) (hxR : ∀ M, xR M ∈ Set.Ioo 0 (2 * g.halfDist))
    (sI : ∀ M, UpaPartition M) (angSI angIR angRI angID : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        genSingleIrsNearRCapacity (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
          (angSI M) (sI M) (angIR M) (angRI M) (angID M) / Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  let Pmin : ℝ := min (snrRatioS p) (snrRatioR p)
  let Pmax : ℝ := max (snrRatioS p) (snrRatioR p)
  have hPmin : 0 < Pmin := lt_min (snrRatioS_pos p) (snrRatioR_pos p)
  have hPmax : 0 < Pmax := lt_max_of_lt_left (snrRatioS_pos p)
  let a_low : ℝ := p.base.refGain ^ (1 / 2 : ℝ) / (2 * g.halfDist) ^ (p.base.pathLossExp / 2 : ℝ)
  let b_low : ℝ := p.base.refGain /
    (g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ) *
      (g.altRelayIrs ^ 2 + (2 * g.halfDist) ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))
  have hb_low : 0 < b_low := div_pos p.base.refGain_pos
    (mul_pos (Real.rpow_pos_of_pos g.altRelayIrs_pos _)
      (Real.rpow_pos_of_pos (by positivity [g.halfDist_pos]) _))
  let a_upp : ℝ := p.base.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.base.pathLossExp / 2 : ℝ)
  let b_upp : ℝ := p.base.refGain /
    (g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ) *
      (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))
  have hb_upp : 0 < b_upp := div_pos p.base.refGain_pos
    (mul_pos (Real.rpow_pos_of_pos g.altRelayIrs_pos _)
      (Real.rpow_pos_of_pos (by positivity [g.halfDist_pos]) _))
  have hlow := InformationTheory.tendsto_halfLog2Rate_linear_div_log2
    (a := a_low) hPmin hb_low
  have hupp := InformationTheory.tendsto_halfLog2Rate_linear_div_log2
    (a := a_upp) hPmax hb_upp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    rw [genSingleIrsNearRCapacity_eq]
    have hgain1 : a_low + b_low * (M : ℝ) ≤
        genSingleHopGain p g.altRelayIrs (xR M) M := by
      have h1 := (genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M).antitoneOn
        (a := xR M) (b := 2 * g.halfDist)
        (hxR M).1 (mul_pos two_pos g.halfDist_pos) (hxR M).2.le
      rw [mul_comm b_low, ← mul_div_assoc]
      simpa only [genSingleHopGain_def, a_low, b_low] using h1
    have hgain2 : a_low + b_low * (M : ℝ) ≤
        genSingleHopGain p g.altRelayIrs
          ((g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist) M := by
      have hdest : (g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist =
          2 * g.halfDist - xR M := rfl
      have h1 := (genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M).antitoneOn
        (a := 2 * g.halfDist - xR M) (b := 2 * g.halfDist)
        (sub_pos.mpr (hxR M).2) (mul_pos two_pos g.halfDist_pos) (by linarith [(hxR M).1])
      rw [mul_comm b_low, ← mul_div_assoc]
      simpa only [genSingleHopGain_def, a_low, b_low, hdest] using h1
    have ha0 : 0 ≤ a_low + b_low * (M : ℝ) := by
      have h0 : 0 < a_low := div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _)
        (Real.rpow_pos_of_pos (by linarith [g.halfDist_pos]) _)
      positivity
    have hsq1 : Pmin * (a_low + b_low * (M : ℝ)) ^ 2 ≤
        snrRatioS p * genSingleHopGain p g.altRelayIrs (xR M) M ^ 2 := by
      have hmul : (a_low + b_low * (M : ℝ)) ^ 2 ≤
          genSingleHopGain p g.altRelayIrs (xR M) M ^ 2 :=
        pow_le_pow_left₀ ha0 hgain1 2
      exact mul_le_mul (min_le_left _ _) hmul (sq_nonneg _) (snrRatioS_pos p).le
    have hsq2 : Pmin * (a_low + b_low * (M : ℝ)) ^ 2 ≤
        snrRatioR p * genSingleHopGain p g.altRelayIrs
          ((g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist) M ^ 2 := by
      have hmul : (a_low + b_low * (M : ℝ)) ^ 2 ≤
          genSingleHopGain p g.altRelayIrs
            ((g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist) M ^ 2 :=
        pow_le_pow_left₀ ha0 hgain2 2
      exact mul_le_mul (min_le_right _ _) hmul (sq_nonneg _) (snrRatioR_pos p).le
    have hPmin_nonneg : -1 < Pmin * (a_low + b_low * (M : ℝ)) ^ 2 :=
      lt_of_lt_of_le (by norm_num) (mul_nonneg hPmin.le (sq_nonneg _))
    have hr1 := InformationTheory.halfLog2Rate_mono hPmin_nonneg hsq1
    have hr2 := InformationTheory.halfLog2Rate_mono hPmin_nonneg hsq2
    exact div_le_div_of_nonneg_right (le_min hr1 hr2) hlog.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    rw [genSingleIrsNearRCapacity_eq]
    have hcap : min
        (InformationTheory.halfLog2Rate
          (snrRatioS p * genSingleHopGain p g.altRelayIrs (xR M) M ^ 2))
        (InformationTheory.halfLog2Rate
          (snrRatioR p * genSingleHopGain p g.altRelayIrs
            ((g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist) M ^ 2)) ≤
        InformationTheory.halfLog2Rate (Pmax * (a_upp + b_upp * (M : ℝ)) ^ 2) := by
      rcases le_or_gt g.halfDist (xR M) with hL | hL
      · have hposS : -1 < snrRatioS p * genSingleHopGain p g.altRelayIrs (xR M) M ^ 2 :=
          lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _))
        refine (min_le_left _ _).trans (InformationTheory.halfLog2Rate_mono hposS ?_)
        have h1 : genSingleHopGain p g.altRelayIrs (xR M) M ≤ a_upp + b_upp * (M : ℝ) := by
          have hle := (genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M).antitoneOn
            (a := g.halfDist) (b := xR M) g.halfDist_pos (hxR M).1 hL
          rw [mul_comm b_upp, ← mul_div_assoc]
          simpa only [genSingleHopGain_def, a_upp, b_upp] using hle
        have hpos := genSingleHopGain_pos p g.altRelayIrs_pos (hxR M).1 M
        have hsq : genSingleHopGain p g.altRelayIrs (xR M) M ^ 2 ≤
            (a_upp + b_upp * (M : ℝ)) ^ 2 := pow_le_pow_left₀ hpos.le h1 2
        exact mul_le_mul (le_max_left _ _) hsq (sq_nonneg _) hPmax.le
      · have hposR : -1 < snrRatioR p * genSingleHopGain p g.altRelayIrs
            ((g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist) M ^ 2 :=
          lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioR_pos p).le (sq_nonneg _))
        refine (min_le_right _ _).trans (InformationTheory.halfLog2Rate_mono hposR ?_)
        have hdest : (g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist =
            2 * g.halfDist - xR M := rfl
        have hdest_pos : 0 < 2 * g.halfDist - xR M := sub_pos.mpr (hxR M).2
        have h1 : genSingleHopGain p g.altRelayIrs
            ((g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist) M ≤
            a_upp + b_upp * (M : ℝ) := by
          have hle := (genSingleHopGain_strictAntiOn p g.altRelayIrs_pos M).antitoneOn
            (a := g.halfDist) (b := 2 * g.halfDist - xR M)
            g.halfDist_pos hdest_pos (by linarith)
          rw [hdest, mul_comm b_upp, ← mul_div_assoc]
          simpa only [genSingleHopGain_def, a_upp, b_upp] using hle
        have hpos := genSingleHopGain_pos p g.altRelayIrs_pos hdest_pos M
        have hsq : genSingleHopGain p g.altRelayIrs
            ((g.withRelayDist (xR M) (hxR M).1 (hxR M).2).destRelayDist) M ^ 2 ≤
            (a_upp + b_upp * (M : ℝ)) ^ 2 := pow_le_pow_left₀ hpos.le h1 2
        exact mul_le_mul (le_max_right _ _) hsq (sq_nonneg _) hPmax.le
    exact div_le_div_of_nonneg_right hcap hlog.le

/-- **Footnote 2 (Fixed-placement generalization of Proposition 1)**: for arbitrary unequal powers
`(P_S, P_R)` and intermediate relay position `x_R ∈ (0, 2L)`, single-IRS deployment near `R`
retains logarithmic scaling order `1`. -/
theorem genProposition1_singleIrsNearR_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (sI : ∀ M, UpaPartition M) (angSI angIR angRI angID : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        genSingleIrsNearRCapacity g p (angSI M) (sI M) (angIR M) (angRI M) (angID M) /
          Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  have hlim := genSingleIrsNearR_varying_scaling g p (fun _ ↦ g.relayDist)
    (fun _ ↦ ⟨g.relayDist_pos, g.relayDist_lt_two_halfDist⟩) sI angSI angIR angRI angID
  refine hlim.congr (fun M ↦ ?_)
  have hg : g.withRelayDist g.relayDist g.relayDist_pos g.relayDist_lt_two_halfDist = g := by
    ext <;> rfl
  rw [hg]

/-- **Footnote 2 (Rate-balanced single-IRS near-`R` scaling)**: choosing the unique rate-balancing
relay coordinate `x_R^*(M) ∈ (0, 2L)` at each `M` yields equal `S → R` and `R → D` hop rates and
capacity scaling order `1`. -/
theorem genSingleIrsNearR_balanced_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (sI : ∀ M, UpaPartition M) (angSI angIR angRI angID : ℕ → LinkAngles) :
    ∃ xR : ℕ → ℝ, ∃ hxR : ∀ M, xR M ∈ Set.Ioo 0 (2 * g.halfDist),
      (∀ M,
        sSup (genSingleIrsNearRRateSR (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
            (angSI M) (sI M) (angIR M) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) =
          sSup (genSingleIrsNearRRateRD (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
            (angRI M) (sI M) (angID M) '' {Φ | InformationTheory.IsUnimodularDiag Φ})) ∧
      Filter.Tendsto
        (fun M : ℕ ↦
          genSingleIrsNearRCapacity (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
            (angSI M) (sI M) (angIR M) (angRI M) (angID M) / Real.logb 2 M)
        Filter.atTop (nhds 1) := by
  have huniq : ∀ M, ∃ xR : ℝ, ∃ hx : xR ∈ Set.Ioo 0 (2 * g.halfDist),
      sSup (genSingleIrsNearRRateSR (g.withRelayDist xR hx.1 hx.2) p
          (angSI M) (sI M) (angIR M) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) =
        sSup (genSingleIrsNearRRateRD (g.withRelayDist xR hx.1 hx.2) p
          (angRI M) (sI M) (angID M) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) :=
    fun M ↦ (existsUnique_relayDist_eq_singleIrsNearR_rates g p
      (angSI M) (sI M) (angIR M) (angRI M) (angID M)).exists
  choose xR hxR hbal using huniq
  exact ⟨xR, hxR, hbal, genSingleIrsNearR_varying_scaling g p xR hxR sI angSI angIR angRI angID⟩

/-! ### 3. Generalized Single-IRS Deployment near `S` or `D` -/

/-- Effective `S → R` channel for generalized single-IRS deployment near source `S`. -/
noncomputable def genSingleIrsNearSChannelSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p.base (genSourcePos g) (genRelayPos g))
    (fun i ↦ star (losLinkMatrix p.base (genSourceIrsPos g) (genRelayPos g)
      angIR UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
    (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
      angSI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
    Φ

/-- Effective `R → D` channel for generalized single-IRS deployment near source `S` (direct LoS). -/
noncomputable def genSingleIrsNearSChannelRD (g : GeneralRelayGeometry) (p : GeneralChannelParams) :
    ℂ :=
  scalarLosGain p.base (genRelayPos g) (genDestPos g)

/-- `S → R` hop rate under generalized single-IRS deployment near `S` (using `P_S`). -/
noncomputable def genSingleIrsNearSRateSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatioS p * ‖genSingleIrsNearSChannelSR g p angSI sI angIR Φ‖ ^ 2)

/-- `R → D` hop rate under generalized single-IRS deployment near `S` (using `P_R`). -/
noncomputable def genSingleIrsNearSRateRD (g : GeneralRelayGeometry) (p : GeneralChannelParams) :
    ℝ :=
  Real.logb 2 (1 + snrRatioR p * ‖genSingleIrsNearSChannelRD g p‖ ^ 2)

/-- End-to-end half-duplex DF capacity `C^(S)` under generalized geometry and unequal powers. -/
noncomputable def genSingleIrsNearSCapacity (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup (genSingleIrsNearSRateSR g p angSI sI angIR ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))
    (sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (genSingleIrsNearSRateRD g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}))

theorem genSingleIrsNearSCapacity_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    genSingleIrsNearSCapacity g p angSI sI angIR =
      (1 / 2 : ℝ) * min
        (sSup (genSingleIrsNearSRateSR g p angSI sI angIR ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}))
        (sSup (Function.const
          (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
          (genSingleIrsNearSRateRD g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ})) := by rfl

theorem genSingleIrsNearSRateRD_eq (g : GeneralRelayGeometry) (p : GeneralChannelParams) :
    genSingleIrsNearSRateRD g p =
      2 * InformationTheory.halfLog2Rate
        (snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp) := by
  rw [genSingleIrsNearSRateRD, genSingleIrsNearSChannelRD, scalarLosGain_def,
    dist_genRelayPos_genDestPos, norm_losLinkGain p.base g.destRelayDist_pos, div_pow,
    rpow_half_sq_gen p.base.refGain_pos.le, rpow_div_two_sq_gen g.destRelayDist_pos.le,
    InformationTheory.halfLog2Rate_def, mul_div_assoc]
  ring

theorem sSup_genSingleIrsNearSRateSR (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (genSingleIrsNearSRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatioS p * genSingleHopGain p g.altEndIrs g.relayDist M ^ 2) := by
  have hfn : genSingleIrsNearSRateSR g p angSI sI angIR = fun Φ ↦
      Real.logb 2 (1 + snrRatioS p * ‖InformationTheory.singleReflectChannel
        (scalarLosGain p.base (genSourcePos g) (genRelayPos g))
        (fun i ↦ star (losLinkMatrix p.base (genSourceIrsPos g) (genRelayPos g)
          angIR UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
        (fun i ↦ losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
          angSI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ‖ ^ 2) := rfl
  have hgR : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖star (losLinkMatrix p.base (genSourceIrsPos g) (genRelayPos g)
        angIR UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) /
          (g.altEndIrs ^ 2 + g.relayDist ^ 2) ^ (p.base.pathLossExp / 4 : ℝ) := by
    intro i
    rw [norm_star, norm_losLinkMatrix, dist_genSourceIrsPos_genRelayPos,
      norm_losLinkGain_sqrt p.base (by positivity [g.relayDist_pos]), add_comm]
  have hgT : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖losLinkMatrix p.base (genSourcePos g) (genSourceIrsPos g)
        angSI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ) := by
    intro i
    rw [norm_losLinkMatrix, dist_genSourcePos_genSourceIrsPos,
      norm_losLinkGain p.base g.altEndIrs_pos]
  rw [hfn, sSup_logb_reflectRate_eq_gen (snrRatioS_pos p).le, scalarLosGain_def,
    dist_genSourcePos_genRelayPos, norm_losLinkGain p.base g.relayDist_pos]
  have hsum := reflectGain_sum_eq_gen p.base hgR hgT
  rw [UpaPartition.card_prod_eq,
    mul_comm ((g.altEndIrs ^ 2 + g.relayDist ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))] at hsum
  rw [hsum, genSingleHopGain_def]

theorem genSingleIrsNearSCapacity_eq (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    genSingleIrsNearSCapacity g p angSI sI angIR =
      min
        (InformationTheory.halfLog2Rate
          (snrRatioS p * genSingleHopGain p g.altEndIrs g.relayDist M ^ 2))
        (InformationTheory.halfLog2Rate
          (snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp)) := by
  rw [genSingleIrsNearSCapacity_def, sSup_genSingleIrsNearSRateSR,
    sSup_const_unimodular_gen, genSingleIrsNearSRateRD_eq, half_min_two_mul]

/-- **Footnote 2 (Generalized Proposition 2)**: under arbitrary `(P_S, P_R)` and intermediate
relay placement `x_R ∈ (0, 2L)`, single-IRS deployment near `S` still has capacity scaling order
`0` because the unassisted `R → D` hop caps the end-to-end rate. -/
theorem genProposition2_singleIrsNearS_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (sI : ∀ M, UpaPartition M) (angSI angIR : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        genSingleIrsNearSCapacity g p (angSI M) (sI M) (angIR M) / Real.logb 2 M)
      Filter.atTop (nhds 0) := by
  have hconst := InformationTheory.tendsto_halfLog2Rate_const_div_log2
    (snr := snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp)
    (by positivity [snrRatioR_pos p, p.base.refGain_pos, g.destRelayDist_pos])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    rw [genSingleIrsNearSCapacity_eq]
    have h1 : 0 ≤ InformationTheory.halfLog2Rate
        (snrRatioS p * genSingleHopGain p g.altEndIrs g.relayDist M ^ 2) :=
      InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _))
    have h2 : 0 ≤ InformationTheory.halfLog2Rate
        (snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp) :=
      InformationTheory.halfLog2Rate_nonneg
        (by positivity [snrRatioR_pos p, p.base.refGain_pos, g.destRelayDist_pos])
    exact div_nonneg (le_min h1 h2) hlog.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    rw [genSingleIrsNearSCapacity_eq]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hlog.le

/-- Effective `S → R` channel for generalized single-IRS deployment near `D` (direct LoS). -/
noncomputable def genSingleIrsNearDChannelSR (g : GeneralRelayGeometry) (p : GeneralChannelParams) :
    ℂ :=
  scalarLosGain p.base (genSourcePos g) (genRelayPos g)

/-- Effective `R → D` channel for generalized single-IRS deployment near destination `D`. -/
noncomputable def genSingleIrsNearDChannelRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p.base (genRelayPos g) (genDestPos g))
    (fun i ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
      angID UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
    (fun i ↦ losLinkMatrix p.base (genRelayPos g) (genDestIrsPos g)
      angRI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩))
    Φ

/-- `S → R` hop rate under generalized single-IRS deployment near `D` (using `P_S`). -/
noncomputable def genSingleIrsNearDRateSR (g : GeneralRelayGeometry) (p : GeneralChannelParams) :
    ℝ :=
  Real.logb 2 (1 + snrRatioS p * ‖genSingleIrsNearDChannelSR g p‖ ^ 2)

/-- `R → D` hop rate under generalized single-IRS deployment near `D` (using `P_R`). -/
noncomputable def genSingleIrsNearDRateRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatioR p * ‖genSingleIrsNearDChannelRD g p angRI sI angID Φ‖ ^ 2)

/-- End-to-end half-duplex DF capacity `C^(D)` under generalized geometry and unequal powers. -/
noncomputable def genSingleIrsNearDCapacity (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (genSingleIrsNearDRateSR g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}))
    (sSup (genSingleIrsNearDRateRD g p angRI sI angID ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))

theorem genSingleIrsNearDCapacity_def (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    genSingleIrsNearDCapacity g p angRI sI angID =
      (1 / 2 : ℝ) * min
        (sSup (Function.const
          (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
          (genSingleIrsNearDRateSR g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}))
        (sSup (genSingleIrsNearDRateRD g p angRI sI angID ''
          {Φ | InformationTheory.IsUnimodularDiag Φ})) := by rfl

theorem genSingleIrsNearDRateSR_eq (g : GeneralRelayGeometry) (p : GeneralChannelParams) :
    genSingleIrsNearDRateSR g p =
      2 * InformationTheory.halfLog2Rate
        (snrRatioS p * p.base.refGain / g.relayDist ^ p.base.pathLossExp) := by
  rw [genSingleIrsNearDRateSR, genSingleIrsNearDChannelSR, scalarLosGain_def,
    dist_genSourcePos_genRelayPos, norm_losLinkGain p.base g.relayDist_pos, div_pow,
    rpow_half_sq_gen p.base.refGain_pos.le, rpow_div_two_sq_gen g.relayDist_pos.le,
    InformationTheory.halfLog2Rate_def, mul_div_assoc]
  ring

theorem sSup_genSingleIrsNearDRateRD (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (genSingleIrsNearDRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatioR p * genSingleHopGain p g.altEndIrs g.destRelayDist M ^ 2) := by
  have hfn : genSingleIrsNearDRateRD g p angRI sI angID = fun Φ ↦
      Real.logb 2 (1 + snrRatioR p * ‖InformationTheory.singleReflectChannel
        (scalarLosGain p.base (genRelayPos g) (genDestPos g))
        (fun i ↦ star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
          angID UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i))
        (fun i ↦ losLinkMatrix p.base (genRelayPos g) (genDestIrsPos g)
          angRI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)) Φ‖ ^ 2) := rfl
  have hgR : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖star (losLinkMatrix p.base (genDestIrsPos g) (genDestPos g)
        angID UpaPartition.single sI (⟨0, by simp⟩, ⟨0, by simp⟩) i)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ) := by
    intro i
    rw [norm_star, norm_losLinkMatrix, dist_genDestIrsPos_genDestPos,
      norm_losLinkGain p.base g.altEndIrs_pos]
  have hgT : ∀ i : Fin sI.horiz × Fin sI.vert,
      ‖losLinkMatrix p.base (genRelayPos g) (genDestIrsPos g)
        angRI sI UpaPartition.single i (⟨0, by simp⟩, ⟨0, by simp⟩)‖ =
        p.base.refGain ^ (1 / 2 : ℝ) /
          (g.altEndIrs ^ 2 + g.destRelayDist ^ 2) ^ (p.base.pathLossExp / 4 : ℝ) := by
    intro i
    rw [norm_losLinkMatrix, dist_genRelayPos_genDestIrsPos,
      norm_losLinkGain_sqrt p.base (by positivity [g.destRelayDist_pos]), add_comm]
  rw [hfn, sSup_logb_reflectRate_eq_gen (snrRatioR_pos p).le, scalarLosGain_def,
    dist_genRelayPos_genDestPos, norm_losLinkGain p.base g.destRelayDist_pos]
  have hsum := reflectGain_sum_eq_gen p.base hgR hgT
  rw [UpaPartition.card_prod_eq] at hsum
  rw [hsum, genSingleHopGain_def]

theorem genSingleIrsNearDCapacity_eq (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    genSingleIrsNearDCapacity g p angRI sI angID =
      min
        (InformationTheory.halfLog2Rate
          (snrRatioS p * p.base.refGain / g.relayDist ^ p.base.pathLossExp))
        (InformationTheory.halfLog2Rate
          (snrRatioR p * genSingleHopGain p g.altEndIrs g.destRelayDist M ^ 2)) := by
  rw [genSingleIrsNearDCapacity_def, sSup_const_unimodular_gen,
    genSingleIrsNearDRateSR_eq, sSup_genSingleIrsNearDRateRD, half_min_two_mul]

/-- **Footnote 2 (Generalized near-`D` zero-order scaling)**: under arbitrary `(P_S, P_R)` and
intermediate relay placement `x_R ∈ (0, 2L)`, single-IRS deployment near `D` has capacity scaling
order `0` because the unassisted `S → R` hop caps the end-to-end rate. -/
theorem genSingleIrsNearDCapacity_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    (sI : ∀ M, UpaPartition M) (angRI angID : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        genSingleIrsNearDCapacity g p (angRI M) (sI M) (angID M) / Real.logb 2 M)
      Filter.atTop (nhds 0) := by
  have hconst := InformationTheory.tendsto_halfLog2Rate_const_div_log2
    (snr := snrRatioS p * p.base.refGain / g.relayDist ^ p.base.pathLossExp)
    (by positivity [snrRatioS_pos p, p.base.refGain_pos, g.relayDist_pos])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    rw [genSingleIrsNearDCapacity_eq]
    have h1 : 0 ≤ InformationTheory.halfLog2Rate
        (snrRatioS p * p.base.refGain / g.relayDist ^ p.base.pathLossExp) :=
      InformationTheory.halfLog2Rate_nonneg
        (by positivity [snrRatioS_pos p, p.base.refGain_pos, g.relayDist_pos])
    have h2 : 0 ≤ InformationTheory.halfLog2Rate
        (snrRatioR p * genSingleHopGain p g.altEndIrs g.destRelayDist M ^ 2) :=
      InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatioR_pos p).le (sq_nonneg _))
    exact div_nonneg (le_min h1 h2) hlog.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    rw [genSingleIrsNearDCapacity_eq]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hlog.le

/-- **Direct-balanced single-IRS hierarchy (`C^(S) = C^(D) < C^(R)`)**: when `R` is placed at
`genDirectBalanceDist` to balance the direct `S → R` and `R → D` link SNRs under arbitrary
`(P_S, P_R)`, deploying near `S` or `D` gives identical capacity strictly below deployment near `R`
for all `M > 0`. -/
theorem genSingleIrs_directBalanced_eq_and_lt_nearR (g : GeneralRelayGeometry)
    (p : GeneralChannelParams)
    (hbal : g.relayDist =
      genDirectBalanceDist g.halfDist p.txPowerS p.txPowerR p.base.pathLossExp)
    (angSI_S angIR_S angRI_D angID_D angSI angIR angRI angID : LinkAngles)
    {M : ℕ} (hM : 0 < M) (sI : UpaPartition M) :
    genSingleIrsNearSCapacity g p angSI_S sI angIR_S =
      genSingleIrsNearDCapacity g p angRI_D sI angID_D ∧
    genSingleIrsNearSCapacity g p angSI_S sI angIR_S <
      genSingleIrsNearRCapacity g p angSI sI angIR angRI angID := by
  have hpow := direct_snr_balanced_at_genDirectBalanceDist g.halfDist_pos p.txPowerS_pos
    p.txPowerR_pos p.base.pathLossExp_pos
  rw [← hbal] at hpow
  dsimp only at hpow
  rw [← GeneralRelayGeometry.destRelayDist_def] at hpow
  have hsnr_eq : snrRatioS p * p.base.refGain / g.relayDist ^ p.base.pathLossExp =
      snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp := by
    rw [snrRatioS_def, snrRatioR_def, snrRatio_def, ← GeneralChannelParams.txPowerS_def]
    calc (p.txPowerS / p.base.noisePower) * p.base.refGain / g.relayDist ^ p.base.pathLossExp
      _ = (p.txPowerS / g.relayDist ^ p.base.pathLossExp) *
            (p.base.refGain / p.base.noisePower) := by ring
      _ = (p.txPowerR / g.destRelayDist ^ p.base.pathLossExp) *
            (p.base.refGain / p.base.noisePower) := by rw [hpow]
      _ = (p.txPowerR / p.base.noisePower) * p.base.refGain /
            g.destRelayDist ^ p.base.pathLossExp := by ring
  have hdir_le : ∀ {H x : ℝ} (hH : 0 < H) (hx : 0 < x),
      p.base.refGain / x ^ p.base.pathLossExp ≤ genSingleHopGain p H x M ^ 2 := by
    intro H x hH hx
    have hbase : 0 ≤ p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) := by
      positivity [p.base.refGain_pos]
    have hextra : 0 ≤ (M : ℝ) * p.base.refGain /
        (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) := by
      have hsq : 0 ≤ H ^ 2 + x ^ 2 := by positivity
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.base.refGain_pos.le)
        (mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hsq _))
    have hle : p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) ≤
        genSingleHopGain p H x M := by rw [genSingleHopGain_def]; linarith
    have hsq := pow_le_pow_left₀ hbase hle 2
    rwa [div_pow, rpow_half_sq_gen p.base.refGain_pos.le,
      rpow_div_two_sq_gen hx.le] at hsq
  have hdir_lt : ∀ {H x : ℝ} (hH : 0 < H) (hx : 0 < x),
      p.base.refGain / x ^ p.base.pathLossExp < genSingleHopGain p H x M ^ 2 := by
    intro H x hH hx
    have hbase : 0 < p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) :=
      div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _) (Real.rpow_pos_of_pos hx _)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hextra : 0 < (M : ℝ) * p.base.refGain /
        (H ^ (p.base.pathLossExp / 2 : ℝ) * (H ^ 2 + x ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) :=
      div_pos (mul_pos hMpos p.base.refGain_pos)
        (mul_pos (Real.rpow_pos_of_pos hH _) (Real.rpow_pos_of_pos (by positivity) _))
    have hlt : p.base.refGain ^ (1 / 2 : ℝ) / x ^ (p.base.pathLossExp / 2 : ℝ) <
        genSingleHopGain p H x M := by rw [genSingleHopGain_def]; linarith
    have hsq := pow_lt_pow_left₀ hlt hbase.le (by decide : 2 ≠ 0)
    rwa [div_pow, rpow_half_sq_gen p.base.refGain_pos.le,
      rpow_div_two_sq_gen hx.le] at hsq
  have hS : genSingleIrsNearSCapacity g p angSI_S sI angIR_S =
      InformationTheory.halfLog2Rate
        (snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp) := by
    rw [genSingleIrsNearSCapacity_eq]
    have hposR : -1 < snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp :=
      lt_of_lt_of_le (by norm_num)
        (div_nonneg (mul_nonneg (snrRatioR_pos p).le p.base.refGain_pos.le)
          (Real.rpow_nonneg g.destRelayDist_pos.le _))
    refine min_eq_right (InformationTheory.halfLog2Rate_mono hposR ?_)
    rw [← hsnr_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hdir_le g.altEndIrs_pos g.relayDist_pos) (snrRatioS_pos p).le
  have hD : genSingleIrsNearDCapacity g p angRI_D sI angID_D =
      InformationTheory.halfLog2Rate
        (snrRatioS p * p.base.refGain / g.relayDist ^ p.base.pathLossExp) := by
    rw [genSingleIrsNearDCapacity_eq]
    have hposS : -1 < snrRatioS p * p.base.refGain / g.relayDist ^ p.base.pathLossExp :=
      lt_of_lt_of_le (by norm_num)
        (div_nonneg (mul_nonneg (snrRatioS_pos p).le p.base.refGain_pos.le)
          (Real.rpow_nonneg g.relayDist_pos.le _))
    refine min_eq_left (InformationTheory.halfLog2Rate_mono hposS ?_)
    rw [hsnr_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hdir_le g.altEndIrs_pos g.destRelayDist_pos)
      (snrRatioR_pos p).le
  have hposR : -1 < snrRatioR p * p.base.refGain / g.destRelayDist ^ p.base.pathLossExp :=
    lt_of_lt_of_le (by norm_num)
      (div_nonneg (mul_nonneg (snrRatioR_pos p).le p.base.refGain_pos.le)
        (Real.rpow_nonneg g.destRelayDist_pos.le _))
  refine ⟨by rw [hS, hD, hsnr_eq], ?_⟩
  rw [hS, genSingleIrsNearRCapacity_eq]
  refine lt_min ?_ ?_
  · refine InformationTheory.halfLog2Rate_strictMono hposR ?_
    rw [← hsnr_eq, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hdir_lt g.altRelayIrs_pos g.relayDist_pos) (snrRatioS_pos p)
  · refine InformationTheory.halfLog2Rate_strictMono hposR ?_
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hdir_lt g.altRelayIrs_pos g.destRelayDist_pos) (snrRatioR_pos p)

end GeneralSingleIrs

end Papers.arxiv_2105_08495

end
