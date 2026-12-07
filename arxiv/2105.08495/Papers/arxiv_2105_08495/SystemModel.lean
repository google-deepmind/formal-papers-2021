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

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Scaling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Field.Basic

/-!
# System Model and LoS Channel Primitives for IRS-Aided Wireless Relaying

This module formalizes the three-dimensional (3D) network geometry, physical channel parameters,
angular and uniform planar array (UPA) configurations, and narrowband line-of-sight (LoS) MIMO
channel model for intelligent reflecting surface (IRS)-aided decode-and-forward (DF) wireless
relaying.

## Main declarations

* `Papers.arxiv_2105_08495.RelayGeometry`: 3D geometric configuration parameterized by
  half-distance $L > 0$ and IRS altitudes $0 < H_2 < H_1$, together with 3D node positions
  `sourcePos`, `relayPos`, `destPos`, `relayIrsPos`, `sourceIrsPos`, `destIrsPos` in
  `EuclideanSpace ℝ (Fin 3)` and exact Euclidean distance formulas (`dist_sourcePos_relayPos`,
  `dist_sourcePos_relayIrsPos`, `dist_relayIrsPos_relayPos`, `dist_sourcePos_sourceIrsPos`,
  `dist_sourceIrsPos_relayIrsPos`, and their relay-to-destination counterparts).
* `Papers.arxiv_2105_08495.ChannelParams`: positive physical transmission and propagation
  parameters $(P, \sigma^2, \beta_0, \alpha, \lambda, d_{\mathrm{I}})$ and transmit SNR ratio
  `snrRatio`.
* `Papers.arxiv_2105_08495.LinkAngles`: azimuth and elevation angles-of-arrival and
  angles-of-departure in $[0, \pi]$, with broadside specialization `LinkAngles.broadside`.
* `Papers.arxiv_2105_08495.UpaPartition`: horizontal-by-vertical UPA element decomposition
  $M_{\mathrm{h}} \times M_{\mathrm{v}} = M$, with `UpaPartition.linear` and
  `UpaPartition.single`.
* `Papers.arxiv_2105_08495.losLinkGain`, `Papers.arxiv_2105_08495.losLinkMatrix`,
  `Papers.arxiv_2105_08495.scalarLosGain`: complex LoS path gain and UPA MIMO channel matrix
  built on `PaperLib.InformationTheory.losChannelMatrix`, with modulus identities
  `norm_losLinkGain` and `norm_losLinkMatrix`.
* `Papers.arxiv_2105_08495.section5Geometry`, `Papers.arxiv_2105_08495.section5ChannelParams`,
  `Papers.arxiv_2105_08495.pythagoreanGeometry`: concrete benchmark parameter configurations.

## Source correspondence

Formalizes Sections II and III.A of Zhenyu Kang, Changsheng You, and Rui Zhang, *IRS-Aided
Wireless Relaying: Optimal Deployment and Capacity Scaling*, `arXiv:2105.08495v2`
(`you_WCL.tex`), including the 3D node coordinates
$\boldsymbol{u}_{\mathrm{S}}, \boldsymbol{u}_{\mathrm{R}}, \boldsymbol{u}_{\mathrm{D}},
\boldsymbol{u}_{\mathrm{I_R}}, \boldsymbol{u}_{\mathrm{I_S}}, \boldsymbol{u}_{\mathrm{I_D}}$
and the narrowband LoS channel model `\eqref{g_ij}`.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### 1. Three-Dimensional Relay Geometry and Link Distances -/

section Geometry

/-- Three-dimensional geometric layout of the IRS-aided DF relaying system: source at `(0, 0, 0)`,
relay at `(L, 0, 0)`, destination at `(2L, 0, 0)`, relay-side IRS at `(L, 0, H₁)`, and
source- and destination-side IRSs at `(0, 0, H₂)` and `(2L, 0, H₂)` with `0 < H₂ < H₁`. -/
@[ext]
structure RelayGeometry where
  /-- Half-distance `L > 0` between source and relay (and relay and destination), in meters. -/
  halfDist : ℝ
  /-- Altitude `H₁ > 0` of the relay-side IRS, in meters. -/
  altRelayIrs : ℝ
  /-- Altitude `H₂ > 0` of the source-side and destination-side IRSs, in meters. -/
  altEndIrs : ℝ
  /-- Positivity of the half-distance `L > 0`. -/
  halfDist_pos : 0 < halfDist
  /-- Positivity of the end-IRS altitude `H₂ > 0`. -/
  altEndIrs_pos : 0 < altEndIrs
  /-- Strict altitude ordering `H₂ < H₁` between end IRSs and the relay IRS. -/
  altEndIrs_lt_altRelayIrs : altEndIrs < altRelayIrs

/-- Positivity of the relay-side IRS altitude `H₁ > 0`. -/
theorem altRelayIrs_pos (g : RelayGeometry) : 0 < g.altRelayIrs :=
  g.altEndIrs_pos.trans g.altEndIrs_lt_altRelayIrs

/-- Positivity of the vertical altitude difference `H₁ - H₂ > 0`. -/
theorem altDiff_pos (g : RelayGeometry) : 0 < g.altRelayIrs - g.altEndIrs :=
  sub_pos.mpr g.altEndIrs_lt_altRelayIrs

/-- 3D Cartesian position `(0, 0, 0)` of the source node `S`. -/
noncomputable def sourcePos (_ : RelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 0]

/-- 3D Cartesian position `(L, 0, 0)` of the decode-and-forward relay node `R`. -/
noncomputable def relayPos (g : RelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[g.halfDist, 0, 0]

/-- 3D Cartesian position `(2L, 0, 0)` of the destination node `D`. -/
noncomputable def destPos (g : RelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * g.halfDist, 0, 0]

/-- 3D Cartesian position `(L, 0, H₁)` of the IRS deployed near the relay `R` (or `I₂`). -/
noncomputable def relayIrsPos (g : RelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[g.halfDist, 0, g.altRelayIrs]

/-- 3D Cartesian position `(0, 0, H₂)` of the IRS deployed near the source `S` (`I₁`). -/
noncomputable def sourceIrsPos (g : RelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, g.altEndIrs]

/-- 3D Cartesian position `(2L, 0, H₂)` of the IRS deployed near the destination `D` (`I₃`). -/
noncomputable def destIrsPos (g : RelayGeometry) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * g.halfDist, 0, g.altEndIrs]

private lemma dist_vec3_eq (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    dist (!₂[x₁, x₂, x₃] : EuclideanSpace ℝ (Fin 3)) !₂[y₁, y₂, y₃] =
      Real.sqrt ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 + (x₃ - y₃) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq]

/-- Euclidean distance `D_{S,R} = L` between source `S` and relay `R`. -/
@[simp]
theorem dist_sourcePos_relayPos (g : RelayGeometry) :
    dist (sourcePos g) (relayPos g) = g.halfDist := by
  rw [sourcePos, relayPos, dist_vec3_eq]
  have h : (0 - g.halfDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 = g.halfDist ^ 2 := by ring
  rw [h, Real.sqrt_sq g.halfDist_pos.le]

/-- Euclidean distance `D_{R,D} = L` between relay `R` and destination `D`. -/
@[simp]
theorem dist_relayPos_destPos (g : RelayGeometry) :
    dist (relayPos g) (destPos g) = g.halfDist := by
  rw [relayPos, destPos, dist_vec3_eq]
  have h : (g.halfDist - 2 * g.halfDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 =
      g.halfDist ^ 2 := by ring
  rw [h, Real.sqrt_sq g.halfDist_pos.le]

/-- Euclidean distance `D_{S,I_R} = √(L² + H₁²)` between source `S` and relay-side IRS. -/
@[simp]
theorem dist_sourcePos_relayIrsPos (g : RelayGeometry) :
    dist (sourcePos g) (relayIrsPos g) = Real.sqrt (g.halfDist ^ 2 + g.altRelayIrs ^ 2) := by
  rw [sourcePos, relayIrsPos, dist_vec3_eq]
  congr 1
  ring

/-- Euclidean distance `D_{I_R,R} = H₁` between relay-side IRS and relay `R`. -/
@[simp]
theorem dist_relayIrsPos_relayPos (g : RelayGeometry) :
    dist (relayIrsPos g) (relayPos g) = g.altRelayIrs := by
  rw [relayIrsPos, relayPos, dist_vec3_eq]
  have h : (g.halfDist - g.halfDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (g.altRelayIrs - 0) ^ 2 =
      g.altRelayIrs ^ 2 := by ring
  rw [h, Real.sqrt_sq (altRelayIrs_pos g).le]

/-- Euclidean distance `D_{R,I_R} = H₁` between relay `R` and relay-side IRS. -/
@[simp]
theorem dist_relayPos_relayIrsPos (g : RelayGeometry) :
    dist (relayPos g) (relayIrsPos g) = g.altRelayIrs := by
  rw [dist_comm, dist_relayIrsPos_relayPos]

/-- Euclidean distance `D_{I_R,D} = √(L² + H₁²)` between relay-side IRS and destination `D`. -/
@[simp]
theorem dist_relayIrsPos_destPos (g : RelayGeometry) :
    dist (relayIrsPos g) (destPos g) = Real.sqrt (g.halfDist ^ 2 + g.altRelayIrs ^ 2) := by
  rw [relayIrsPos, destPos, dist_vec3_eq]
  congr 1
  ring

/-- Euclidean distance `D_{S,I_S} = H₂` between source `S` and source-side IRS. -/
@[simp]
theorem dist_sourcePos_sourceIrsPos (g : RelayGeometry) :
    dist (sourcePos g) (sourceIrsPos g) = g.altEndIrs := by
  rw [sourcePos, sourceIrsPos, dist_vec3_eq]
  have h : (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (0 - g.altEndIrs) ^ 2 = g.altEndIrs ^ 2 := by ring
  rw [h, Real.sqrt_sq g.altEndIrs_pos.le]

/-- Euclidean distance `D_{I_S,R} = √(L² + H₂²)` between source-side IRS and relay `R`. -/
@[simp]
theorem dist_sourceIrsPos_relayPos (g : RelayGeometry) :
    dist (sourceIrsPos g) (relayPos g) = Real.sqrt (g.halfDist ^ 2 + g.altEndIrs ^ 2) := by
  rw [sourceIrsPos, relayPos, dist_vec3_eq]
  congr 1
  ring

/-- Euclidean distance `D_{R,I_D} = √(L² + H₂²)` between relay `R` and destination-side IRS. -/
@[simp]
theorem dist_relayPos_destIrsPos (g : RelayGeometry) :
    dist (relayPos g) (destIrsPos g) = Real.sqrt (g.halfDist ^ 2 + g.altEndIrs ^ 2) := by
  rw [relayPos, destIrsPos, dist_vec3_eq]
  congr 1
  ring

/-- Euclidean distance `D_{I_D,D} = H₂` between destination-side IRS and destination `D`. -/
@[simp]
theorem dist_destIrsPos_destPos (g : RelayGeometry) :
    dist (destIrsPos g) (destPos g) = g.altEndIrs := by
  rw [destIrsPos, destPos, dist_vec3_eq]
  have h : (2 * g.halfDist - 2 * g.halfDist) ^ 2 + (0 - 0 : ℝ) ^ 2 + (g.altEndIrs - 0) ^ 2 =
      g.altEndIrs ^ 2 := by ring
  rw [h, Real.sqrt_sq g.altEndIrs_pos.le]

/-- Euclidean distance `D_{I_S,I_R} = √(L² + (H₁ - H₂)²)` between source-side and relay-side
IRSs. -/
@[simp]
theorem dist_sourceIrsPos_relayIrsPos (g : RelayGeometry) :
    dist (sourceIrsPos g) (relayIrsPos g) =
      Real.sqrt (g.halfDist ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2) := by
  rw [sourceIrsPos, relayIrsPos, dist_vec3_eq]
  congr 1
  ring

/-- Euclidean distance `D_{I_R,I_D} = √(L² + (H₁ - H₂)²)` between relay-side and
destination-side IRSs. -/
@[simp]
theorem dist_relayIrsPos_destIrsPos (g : RelayGeometry) :
    dist (relayIrsPos g) (destIrsPos g) =
      Real.sqrt (g.halfDist ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2) := by
  rw [relayIrsPos, destIrsPos, dist_vec3_eq]
  congr 1
  ring

/-- Positivity of `dist (sourcePos g) (relayPos g)`. -/
theorem dist_sourcePos_relayPos_pos (g : RelayGeometry) :
    0 < dist (sourcePos g) (relayPos g) := by
  rw [dist_sourcePos_relayPos]
  exact g.halfDist_pos

/-- Positivity of `dist (relayPos g) (destPos g)`. -/
theorem dist_relayPos_destPos_pos (g : RelayGeometry) :
    0 < dist (relayPos g) (destPos g) := by
  rw [dist_relayPos_destPos]
  exact g.halfDist_pos

/-- Positivity of `dist (sourcePos g) (relayIrsPos g)`. -/
theorem dist_sourcePos_relayIrsPos_pos (g : RelayGeometry) :
    0 < dist (sourcePos g) (relayIrsPos g) := by
  rw [dist_sourcePos_relayIrsPos]
  exact Real.sqrt_pos.mpr (by positivity [g.halfDist_pos])

/-- Positivity of `dist (relayIrsPos g) (relayPos g)`. -/
theorem dist_relayIrsPos_relayPos_pos (g : RelayGeometry) :
    0 < dist (relayIrsPos g) (relayPos g) := by
  rw [dist_relayIrsPos_relayPos]
  exact altRelayIrs_pos g

/-- Positivity of `dist (relayPos g) (relayIrsPos g)`. -/
theorem dist_relayPos_relayIrsPos_pos (g : RelayGeometry) :
    0 < dist (relayPos g) (relayIrsPos g) := by
  rw [dist_relayPos_relayIrsPos]
  exact altRelayIrs_pos g

/-- Positivity of `dist (relayIrsPos g) (destPos g)`. -/
theorem dist_relayIrsPos_destPos_pos (g : RelayGeometry) :
    0 < dist (relayIrsPos g) (destPos g) := by
  rw [dist_relayIrsPos_destPos]
  exact Real.sqrt_pos.mpr (by positivity [g.halfDist_pos])

/-- Positivity of `dist (sourcePos g) (sourceIrsPos g)`. -/
theorem dist_sourcePos_sourceIrsPos_pos (g : RelayGeometry) :
    0 < dist (sourcePos g) (sourceIrsPos g) := by
  rw [dist_sourcePos_sourceIrsPos]
  exact g.altEndIrs_pos

/-- Positivity of `dist (sourceIrsPos g) (relayPos g)`. -/
theorem dist_sourceIrsPos_relayPos_pos (g : RelayGeometry) :
    0 < dist (sourceIrsPos g) (relayPos g) := by
  rw [dist_sourceIrsPos_relayPos]
  exact Real.sqrt_pos.mpr (by positivity [g.halfDist_pos])

/-- Positivity of `dist (relayPos g) (destIrsPos g)`. -/
theorem dist_relayPos_destIrsPos_pos (g : RelayGeometry) :
    0 < dist (relayPos g) (destIrsPos g) := by
  rw [dist_relayPos_destIrsPos]
  exact Real.sqrt_pos.mpr (by positivity [g.halfDist_pos])

/-- Positivity of `dist (destIrsPos g) (destPos g)`. -/
theorem dist_destIrsPos_destPos_pos (g : RelayGeometry) :
    0 < dist (destIrsPos g) (destPos g) := by
  rw [dist_destIrsPos_destPos]
  exact g.altEndIrs_pos

/-- Positivity of `dist (sourceIrsPos g) (relayIrsPos g)`. -/
theorem dist_sourceIrsPos_relayIrsPos_pos (g : RelayGeometry) :
    0 < dist (sourceIrsPos g) (relayIrsPos g) := by
  rw [dist_sourceIrsPos_relayIrsPos]
  exact Real.sqrt_pos.mpr (by positivity [g.halfDist_pos])

/-- Positivity of `dist (relayIrsPos g) (destIrsPos g)`. -/
theorem dist_relayIrsPos_destIrsPos_pos (g : RelayGeometry) :
    0 < dist (relayIrsPos g) (destIrsPos g) := by
  rw [dist_relayIrsPos_destIrsPos]
  exact Real.sqrt_pos.mpr (by positivity [g.halfDist_pos])

end Geometry

/-! ### 2. Physical Channel Parameters -/

section Parameters

/-- Physical transmit, noise, path-loss, carrier, and element-spacing parameters for the
IRS-aided wireless relaying system. -/
@[ext]
structure ChannelParams where
  /-- Common transmit power `P > 0` at source `S` and relay `R`, in Watts. -/
  txPower : ℝ
  /-- Additive white Gaussian noise power `σ² > 0` at relay `R` and destination `D`, in Watts. -/
  noisePower : ℝ
  /-- Channel power gain `β₀ > 0` at the reference distance of `1` meter. -/
  refGain : ℝ
  /-- Path-loss exponent `α > 0`. -/
  pathLossExp : ℝ
  /-- Carrier signal wavelength `λ > 0`, in meters. -/
  wavelength : ℝ
  /-- Adjacent IRS reflecting element spacing `d_I > 0`, in meters. -/
  elemSpacing : ℝ
  /-- Positivity of transmit power `P > 0`. -/
  txPower_pos : 0 < txPower
  /-- Positivity of noise power `σ² > 0`. -/
  noisePower_pos : 0 < noisePower
  /-- Positivity of reference channel gain `β₀ > 0`. -/
  refGain_pos : 0 < refGain
  /-- Positivity of path-loss exponent `α > 0`. -/
  pathLossExp_pos : 0 < pathLossExp
  /-- Positivity of carrier wavelength `λ > 0`. -/
  wavelength_pos : 0 < wavelength
  /-- Positivity of IRS element spacing `d_I > 0`. -/
  elemSpacing_pos : 0 < elemSpacing

/-- Reference transmit signal-to-noise ratio `P / σ²`. -/
noncomputable def snrRatio (p : ChannelParams) : ℝ :=
  p.txPower / p.noisePower

/-- Definitional unfolding of `snrRatio`. -/
theorem snrRatio_def (p : ChannelParams) : snrRatio p = p.txPower / p.noisePower :=
  rfl

/-- Positivity of the reference transmit signal-to-noise ratio `P / σ² > 0`. -/
theorem snrRatio_pos (p : ChannelParams) : 0 < snrRatio p :=
  div_pos p.txPower_pos p.noisePower_pos

end Parameters

/-! ### 3. Link Angles and UPA Partitions -/

section ArrayConfig

/-- Azimuth and elevation angles-of-arrival `(azR, elR)` and angles-of-departure `(azT, elT)` in
`[0, π]` for a directed LoS link. -/
@[ext]
structure LinkAngles where
  /-- Receive azimuth angle-of-arrival `θ^r ∈ [0, π]`. -/
  azR : ℝ
  /-- Receive elevation angle-of-arrival `ϑ^r ∈ [0, π]`. -/
  elR : ℝ
  /-- Transmit azimuth angle-of-departure `θ^t ∈ [0, π]`. -/
  azT : ℝ
  /-- Transmit elevation angle-of-departure `ϑ^t ∈ [0, π]`. -/
  elT : ℝ
  /-- Range constraint `θ^r ∈ [0, π]`. -/
  azR_mem : azR ∈ Set.Icc 0 Real.pi
  /-- Range constraint `ϑ^r ∈ [0, π]`. -/
  elR_mem : elR ∈ Set.Icc 0 Real.pi
  /-- Range constraint `θ^t ∈ [0, π]`. -/
  azT_mem : azT ∈ Set.Icc 0 Real.pi
  /-- Range constraint `ϑ^t ∈ [0, π]`. -/
  elT_mem : elT ∈ Set.Icc 0 Real.pi

/-- Broadside link angles `(π / 2, π / 2, π / 2, π / 2)`. -/
noncomputable def LinkAngles.broadside : LinkAngles where
  azR := Real.pi / 2
  elR := Real.pi / 2
  azT := Real.pi / 2
  elT := Real.pi / 2
  azR_mem := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  elR_mem := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  azT_mem := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  elT_mem := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

@[simp]
theorem LinkAngles.broadside_azR : LinkAngles.broadside.azR = Real.pi / 2 := rfl

@[simp]
theorem LinkAngles.broadside_elR : LinkAngles.broadside.elR = Real.pi / 2 := rfl

@[simp]
theorem LinkAngles.broadside_azT : LinkAngles.broadside.azT = Real.pi / 2 := rfl

@[simp]
theorem LinkAngles.broadside_elT : LinkAngles.broadside.elT = Real.pi / 2 := rfl

/-- Rectangular uniform planar array (UPA) partition `M_h × M_v = M` of `M` elements into `horiz`
horizontal elements and `vert` vertical elements. -/
@[ext]
structure UpaPartition (M : ℕ) where
  /-- Number of horizontal elements `M_h`. -/
  horiz : ℕ
  /-- Number of vertical elements `M_v`. -/
  vert : ℕ
  /-- Total element count factorization `M_h * M_v = M`. -/
  horiz_mul_vert : horiz * vert = M

/-- Uniform linear array (ULA) partition `M × 1` of `M` elements. -/
def UpaPartition.linear (M : ℕ) : UpaPartition M where
  horiz := M
  vert := 1
  horiz_mul_vert := by ring

/-- Single-antenna partition `1 × 1`. -/
def UpaPartition.single : UpaPartition 1 where
  horiz := 1
  vert := 1
  horiz_mul_vert := by ring

@[simp]
theorem UpaPartition.linear_horiz (M : ℕ) : (UpaPartition.linear M).horiz = M := rfl

@[simp]
theorem UpaPartition.linear_vert (M : ℕ) : (UpaPartition.linear M).vert = 1 := rfl

@[simp]
theorem UpaPartition.single_horiz : UpaPartition.single.horiz = 1 := rfl

@[simp]
theorem UpaPartition.single_vert : UpaPartition.single.vert = 1 := rfl

/-- Cardinality of the UPA index product `Fin s.horiz × Fin s.vert` equals `M`. -/
theorem UpaPartition.card_prod_eq {M : ℕ} (s : UpaPartition M) :
    Fintype.card (Fin s.horiz × Fin s.vert) = M := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, s.horiz_mul_vert]

/-- Positivity of horizontal element count `s.horiz` when `0 < M`. -/
theorem UpaPartition.horiz_pos {M : ℕ} (hM : 0 < M) (s : UpaPartition M) : 0 < s.horiz :=
  Nat.pos_of_mul_pos_right (s.horiz_mul_vert.symm ▸ hM)

/-- Positivity of vertical element count `s.vert` when `0 < M`. -/
theorem UpaPartition.vert_pos {M : ℕ} (hM : 0 < M) (s : UpaPartition M) : 0 < s.vert :=
  Nat.pos_of_mul_pos_left (s.horiz_mul_vert.symm ▸ hM)

end ArrayConfig

/-! ### 4. Narrowband LoS Channel Gains and MIMO Link Matrices -/

section LoSLinks

/-- Complex narrowband LoS channel gain
`g(d) = β₀^{1/2} * exp(-I * (2 * π / λ) * d) / d^{α/2}` at propagation distance `d`. -/
noncomputable def losLinkGain (p : ChannelParams) (d : ℝ) : ℂ :=
  ((p.refGain ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((2 * Real.pi / p.wavelength * d : ℝ) : ℂ)) /
    ((d ^ (p.pathLossExp / 2 : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `losLinkGain`. -/
theorem losLinkGain_def (p : ChannelParams) (d : ℝ) :
    losLinkGain p d =
      ((p.refGain ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((2 * Real.pi / p.wavelength * d : ℝ) : ℂ)) /
        ((d ^ (p.pathLossExp / 2 : ℝ) : ℝ) : ℂ) :=
  rfl

/-- Modulus of the complex LoS channel gain at positive distance `d > 0`:
`‖losLinkGain p d‖ = β₀^{1/2} / d^{α/2}`. -/
theorem norm_losLinkGain (p : ChannelParams) {d : ℝ} (hd : 0 < d) :
    ‖losLinkGain p d‖ = p.refGain ^ (1 / 2 : ℝ) / d ^ (p.pathLossExp / 2 : ℝ) := by
  rw [losLinkGain_def, norm_div, norm_mul]
  have hexp :
      ‖Complex.exp (-Complex.I * ((2 * Real.pi / p.wavelength * d : ℝ) : ℂ))‖ = 1 := by
    have harg :
        (-Complex.I * ((2 * Real.pi / p.wavelength * d : ℝ) : ℂ)) =
          ((-(2 * Real.pi / p.wavelength * d) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have href : 0 ≤ p.refGain ^ (1 / 2 : ℝ) := Real.rpow_nonneg p.refGain_pos.le _
  have hden : 0 ≤ d ^ (p.pathLossExp / 2 : ℝ) := Real.rpow_nonneg hd.le _
  rw [hexp, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg href, Real.norm_of_nonneg hden]

/-- Positivity of `‖losLinkGain p d‖` for `d > 0`. -/
theorem norm_losLinkGain_pos (p : ChannelParams) {d : ℝ} (hd : 0 < d) :
    0 < ‖losLinkGain p d‖ := by
  rw [norm_losLinkGain p hd]
  exact div_pos (Real.rpow_pos_of_pos p.refGain_pos _) (Real.rpow_pos_of_pos hd _)

/-- Nonvanishing of `losLinkGain p d` for `d > 0`. -/
theorem losLinkGain_ne_zero (p : ChannelParams) {d : ℝ} (hd : 0 < d) :
    losLinkGain p d ≠ 0 :=
  norm_pos_iff.mp (norm_losLinkGain_pos p hd)

/-- Modulus of `losLinkGain` at Euclidean square-root distance `√r`:
`‖losLinkGain p (√r)‖ = β₀^{1/2} / r^{α/4}` for `r > 0`. -/
theorem norm_losLinkGain_sqrt (p : ChannelParams) {r : ℝ} (hr : 0 < r) :
    ‖losLinkGain p (Real.sqrt r)‖ =
      p.refGain ^ (1 / 2 : ℝ) / r ^ (p.pathLossExp / 4 : ℝ) := by
  rw [norm_losLinkGain p (Real.sqrt_pos.mpr hr), Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
  have hexp : (1 / 2 : ℝ) * (p.pathLossExp / 2) = p.pathLossExp / 4 := by ring
  rw [hexp]

/-- Product of two LoS path-gain moduli across a single reflection `d₁` and `d₂`:
`‖losLinkGain p d₁‖ * ‖losLinkGain p d₂‖ = β₀ / (d₁^{α/2} * d₂^{α/2})`. -/
theorem norm_losLinkGain_mul_pair (p : ChannelParams) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ‖losLinkGain p d₁‖ * ‖losLinkGain p d₂‖ =
      p.refGain / (d₁ ^ (p.pathLossExp / 2 : ℝ) * d₂ ^ (p.pathLossExp / 2 : ℝ)) := by
  rw [norm_losLinkGain p hd₁, norm_losLinkGain p hd₂, div_mul_div_comm,
    ← Real.rpow_add p.refGain_pos]
  norm_num

/-- Product of three LoS path-gain moduli across a double reflection `d₁`, `d₂`, `d₃`:
`‖losLinkGain p d₁‖ * ‖losLinkGain p d₂‖ * ‖losLinkGain p d₃‖ = β₀^{3/2} / (d₁ * d₂ * d₃)^{α/2}`. -/
theorem norm_losLinkGain_mul_triple (p : ChannelParams) {d₁ d₂ d₃ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) :
    ‖losLinkGain p d₁‖ * ‖losLinkGain p d₂‖ * ‖losLinkGain p d₃‖ =
      p.refGain ^ (3 / 2 : ℝ) / ((d₁ * d₂ * d₃) ^ (p.pathLossExp / 2 : ℝ)) := by
  rw [norm_losLinkGain p hd₁, norm_losLinkGain p hd₂, norm_losLinkGain p hd₃,
    div_mul_div_comm, div_mul_div_comm, ← Real.rpow_add p.refGain_pos,
    ← Real.rpow_add p.refGain_pos, Real.mul_rpow (mul_pos hd₁ hd₂).le hd₃.le,
    Real.mul_rpow hd₁.le hd₂.le]
  norm_num

/-- Narrowband LoS MIMO channel matrix between a transmit UPA of partition `sT` at 3D position `u`
and a receive UPA of partition `sR` at 3D position `v` with link angles `ang`. -/
noncomputable def losLinkMatrix (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3))
    (ang : LinkAngles) {mR mT : ℕ} (sR : UpaPartition mR) (sT : UpaPartition mT) :
    Matrix (Fin sR.horiz × Fin sR.vert) (Fin sT.horiz × Fin sT.vert) ℂ :=
  InformationTheory.losChannelMatrix (losLinkGain p (dist u v)) p.elemSpacing p.wavelength
    ang.azR ang.elR ang.azT ang.elT sR.horiz sR.vert sT.horiz sT.vert

/-- Definitional unfolding of `losLinkMatrix`. -/
theorem losLinkMatrix_def (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3))
    (ang : LinkAngles) {mR mT : ℕ} (sR : UpaPartition mR) (sT : UpaPartition mT) :
    losLinkMatrix p u v ang sR sT =
      InformationTheory.losChannelMatrix (losLinkGain p (dist u v)) p.elemSpacing p.wavelength
        ang.azR ang.elR ang.azT ang.elT sR.horiz sR.vert sT.horiz sT.vert :=
  rfl

/-- Entrywise evaluation of `losLinkMatrix`. -/
theorem losLinkMatrix_apply (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3))
    (ang : LinkAngles) {mR mT : ℕ} (sR : UpaPartition mR) (sT : UpaPartition mT)
    (i : Fin sR.horiz × Fin sR.vert) (j : Fin sT.horiz × Fin sT.vert) :
    losLinkMatrix p u v ang sR sT i j =
      losLinkGain p (dist u v) *
        InformationTheory.upaResponse p.elemSpacing p.wavelength
          ang.azR ang.elR sR.horiz sR.vert i *
        star (InformationTheory.upaResponse p.elemSpacing p.wavelength
          ang.azT ang.elT sT.horiz sT.vert j) := by
  rw [losLinkMatrix_def, InformationTheory.losChannelMatrix_apply]

/-- Scalar single-antenna LoS channel gain between 3D positions `u` and `v`. -/
noncomputable def scalarLosGain (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  losLinkGain p (dist u v)

/-- Definitional unfolding of `scalarLosGain`. -/
theorem scalarLosGain_def (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3)) :
    scalarLosGain p u v = losLinkGain p (dist u v) :=
  rfl

/-- Modulus of `scalarLosGain p u v` for distinct positions `u ≠ v`. -/
theorem norm_scalarLosGain (p : ChannelParams) {u v : EuclideanSpace ℝ (Fin 3)} (huv : u ≠ v) :
    ‖scalarLosGain p u v‖ =
      p.refGain ^ (1 / 2 : ℝ) / (dist u v) ^ (p.pathLossExp / 2 : ℝ) := by
  rw [scalarLosGain_def, norm_losLinkGain p (dist_pos.mpr huv)]

/-- Every entry of `losLinkMatrix p u v ang sR sT` has modulus equal to
`‖losLinkGain p (dist u v)‖`. -/
@[simp]
theorem norm_losLinkMatrix (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3))
    (ang : LinkAngles) {mR mT : ℕ} (sR : UpaPartition mR) (sT : UpaPartition mT)
    (i : Fin sR.horiz × Fin sR.vert) (j : Fin sT.horiz × Fin sT.vert) :
    ‖losLinkMatrix p u v ang sR sT i j‖ = ‖losLinkGain p (dist u v)‖ := by
  rw [losLinkMatrix_def, InformationTheory.norm_losChannelMatrix]

/-- For distinct positions `u ≠ v`, every entry of `losLinkMatrix p u v ang sR sT` has modulus
`β₀^{1/2} / dist(u, v)^{α/2}`. -/
theorem norm_losLinkMatrix_of_ne (p : ChannelParams) {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : u ≠ v) (ang : LinkAngles) {mR mT : ℕ} (sR : UpaPartition mR) (sT : UpaPartition mT)
    (i : Fin sR.horiz × Fin sR.vert) (j : Fin sT.horiz × Fin sT.vert) :
    ‖losLinkMatrix p u v ang sR sT i j‖ =
      p.refGain ^ (1 / 2 : ℝ) / (dist u v) ^ (p.pathLossExp / 2 : ℝ) := by
  rw [norm_losLinkMatrix, norm_losLinkGain p (dist_pos.mpr huv)]

/-- Rank-one outer-product (`Matrix.vecMulVec`) factorization of `losLinkMatrix` for any splitting
`c₁ * c₂ = losLinkGain p (dist u v)` of the scalar path gain. -/
theorem losLinkMatrix_eq_vecMulVec (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3))
    (ang : LinkAngles) {mR mT : ℕ} (sR : UpaPartition mR) (sT : UpaPartition mT)
    {c₁ c₂ : ℂ} (hc : c₁ * c₂ = losLinkGain p (dist u v)) :
    losLinkMatrix p u v ang sR sT =
      Matrix.vecMulVec
        (fun i ↦ c₁ * InformationTheory.upaResponse p.elemSpacing p.wavelength
          ang.azR ang.elR sR.horiz sR.vert i)
        (fun j ↦ c₂ * star (InformationTheory.upaResponse p.elemSpacing p.wavelength
          ang.azT ang.elT sT.horiz sT.vert j)) := by
  rw [losLinkMatrix_def, InformationTheory.losChannelMatrix_eq_vecMulVec hc]

private lemma fin_eq_zero_of_eq_one {n : ℕ} (hn : n = 1) (k : Fin n) : (k : ℕ) = 0 := by
  subst hn
  exact Nat.lt_one_iff.mp k.isLt

/-- Specialization of `losLinkMatrix` to `1 × 1` single-antenna endpoints recovers
`scalarLosGain`. -/
@[simp]
theorem losLinkMatrix_single_single (p : ChannelParams) (u v : EuclideanSpace ℝ (Fin 3))
    (ang : LinkAngles) (i j : Fin UpaPartition.single.horiz × Fin UpaPartition.single.vert) :
    losLinkMatrix p u v ang UpaPartition.single UpaPartition.single i j =
      scalarLosGain p u v := by
  rw [losLinkMatrix_apply, InformationTheory.upaResponse_apply, InformationTheory.upaResponse_apply,
    InformationTheory.steeringVector_apply, InformationTheory.steeringVector_apply,
    InformationTheory.steeringVector_apply, InformationTheory.steeringVector_apply,
    fin_eq_zero_of_eq_one UpaPartition.single_horiz i.1,
    fin_eq_zero_of_eq_one UpaPartition.single_vert i.2,
    fin_eq_zero_of_eq_one UpaPartition.single_horiz j.1,
    fin_eq_zero_of_eq_one UpaPartition.single_vert j.2]
  simp [scalarLosGain_def]

end LoSLinks

/-! ### 5. Concrete Benchmark Configurations -/

section Benchmarks

/-- Simulation geometry from Section V of the paper: `L = 500` m (`S–D` distance `1000` m),
relay-IRS altitude `H₁ = 5` m, and end-IRS altitude `H₂ = 4` m. -/
def section5Geometry : RelayGeometry where
  halfDist := 500
  altRelayIrs := 5
  altEndIrs := 4
  halfDist_pos := by norm_num
  altEndIrs_pos := by norm_num
  altEndIrs_lt_altRelayIrs := by norm_num

/-- Simulation channel parameters from Section V of the paper: `P = 1` W (`30` dBm),
`σ² = 10⁻¹²` W (`-90` dBm), `β₀ = 10⁻³` (`-30` dB), `α = 2`, `λ = 0.05` m (`6` GHz), and
`d_I = λ / 4 = 0.0125` m. -/
def section5ChannelParams : ChannelParams where
  txPower := 1
  noisePower := 1e-12
  refGain := 1e-3
  pathLossExp := 2
  wavelength := 0.05
  elemSpacing := 0.0125
  txPower_pos := by norm_num
  noisePower_pos := by norm_num
  refGain_pos := by norm_num
  pathLossExp_pos := by norm_num
  wavelength_pos := by norm_num
  elemSpacing_pos := by norm_num

/-- Transmit SNR ratio `P / σ² = 10¹²` for `section5ChannelParams`. -/
theorem section5ChannelParams_snrRatio :
    snrRatio section5ChannelParams = 1e12 := by
  rw [snrRatio_def]
  simp [section5ChannelParams]
  norm_num

/-- Exact Pythagorean benchmark geometry (`L = 60`, `H₁ = 91`, `H₂ = 11`), where every link
distance is an exact integer (`60`, `91`, `11`, `109`, `61`, and `100`). -/
def pythagoreanGeometry : RelayGeometry where
  halfDist := 60
  altRelayIrs := 91
  altEndIrs := 11
  halfDist_pos := by norm_num
  altEndIrs_pos := by norm_num
  altEndIrs_lt_altRelayIrs := by norm_num

/-- Exact integer link distances for `pythagoreanGeometry`. -/
theorem pythagoreanGeometry_distances :
    dist (sourcePos pythagoreanGeometry) (relayPos pythagoreanGeometry) = 60 ∧
      dist (sourcePos pythagoreanGeometry) (relayIrsPos pythagoreanGeometry) = 109 ∧
      dist (relayIrsPos pythagoreanGeometry) (relayPos pythagoreanGeometry) = 91 ∧
      dist (sourcePos pythagoreanGeometry) (sourceIrsPos pythagoreanGeometry) = 11 ∧
      dist (sourceIrsPos pythagoreanGeometry) (relayPos pythagoreanGeometry) = 61 ∧
      dist (sourceIrsPos pythagoreanGeometry) (relayIrsPos pythagoreanGeometry) = 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_sourcePos_relayPos]; rfl
  · rw [dist_sourcePos_relayIrsPos]
    have h : pythagoreanGeometry.halfDist ^ 2 + pythagoreanGeometry.altRelayIrs ^ 2 = 109 ^ 2 := by
      simp [pythagoreanGeometry]
      norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  · rw [dist_relayIrsPos_relayPos]; rfl
  · rw [dist_sourcePos_sourceIrsPos]; rfl
  · rw [dist_sourceIrsPos_relayPos]
    have h : pythagoreanGeometry.halfDist ^ 2 + pythagoreanGeometry.altEndIrs ^ 2 = 61 ^ 2 := by
      simp [pythagoreanGeometry]
      norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  · rw [dist_sourceIrsPos_relayIrsPos]
    have h : pythagoreanGeometry.halfDist ^ 2 +
        (pythagoreanGeometry.altRelayIrs - pythagoreanGeometry.altEndIrs) ^ 2 = 100 ^ 2 := by
      simp [pythagoreanGeometry]
      norm_num
    rw [h, Real.sqrt_sq (by norm_num)]

end Benchmarks

end Papers.arxiv_2105_08495

end
