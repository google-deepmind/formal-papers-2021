module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Kapil Ahuja, Marc C.
   Steinbach, Thomas Wick, "SABMIS: Sparse approximation based blind multi-image steganography
   scheme", arXiv:2110.11418, https://arxiv.org/abs/2110.11418. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11418.Transforms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SABMIS Embedding Rule, Extraction Rule, End-to-End Pipeline, and Key Sensitivity

Formalizes Algorithm 1 (`alg:Embedding rule SABMIS`, Section 2.1, L267–322), Algorithm 2
(`alg:Extraction rule SABMIS`, Section 2.3, L381–427), the end-to-end block and four-channel
multi-image SABMIS pipeline (Sections 2.1–2.3), and the secret-key sensitivity analysis
(Section 3.4, L775–786) of `arXiv:2110.11418`.

## Main definitions

- `EmbeddingConfig`: validated algorithmic parameters `(p₁, p₃, p₄, c, α, β, γ)`.
- `paperExperimentalConfig`: exact experimental configuration of Section 3 (`p₁ = 32`, `p₃ = 1600`,
  `p₄ = 32`, `c = 6`, `α = 0.01`, `β = 0.1`, `γ = 1`).
- `embedBlock`, `extractBlock`: block-level Algorithms 1 and 2 in 0-based `Fin` indexing.
- `sabmisModifiedMeasurements`, `sabmisReconstructBlock`, `sabmisExtractCoeffs`,
  `sabmisExtractBlock`: end-to-end block pipeline.
- `sabmisEmbedMultiImage`, `sabmisExtractMultiImageCoeffs`: four-channel multi-image pipeline.

## Main results

- `extractBlock_embedBlock`: exact blind inversion of Algorithm 1 by Algorithm 2 (independent of
  the cover measurement vector `y`), recovering the first `p₄` secret coefficients and zeroing
  indices `≥ p₄`.
- `embedBlock_untouched_low_u`: Algorithm 1 leaves the first `p₁ - c` largest cover DCT
  coefficients unmodified.
- `sabmisPipeline_low_freq_exact`: for *arbitrary* `s'_v` (including approximate LASSO/ADMM
  reconstructions), the end-to-end SABMIS pipeline recovers the first `c` secret DCT coefficients
  with zero error.
- `sabmisPipeline_high_freq_error_eq`, `sabmisPipeline_high_freq_error_le`,
  `sabmisPipeline_exact_of_feasible`: exact measurement-residual error propagation for coefficients
  `c` through `p₄ - 1`, and lossless recovery of all `p₄` coefficients when `Φ s'_v = y'_v`.
- `sabmisMultiImage_channel_low_freq_exact`: non-interference and exact low-frequency recovery
  across all four sub-image channels.
- `extractBlock_wrong_scales`, `paperWrongKeyConfig`, `wrong_c_cover_interference`:
  exact analytical characterization of wrong-key extraction distortion (Section 3.4).
- `embed_extract_c_zero_counterexample`, `paper_p4_bound_insufficient_counterexample`:
  formalization-note counterexamples documenting why `1 ≤ c` and `2 * p₄ - c ≤ p₃` are necessary.
-/

public section

namespace Papers.arxiv_2110_11418

open scoped Matrix

/-- Validated algorithmic parameter configuration for SABMIS Algorithm 1
(`alg:Embedding rule SABMIS`) and Algorithm 2 (`alg:Extraction rule SABMIS`).

The index bounds `1 ≤ c ≤ p₄`, `2 * c + 1 ≤ p₁`, and `2 * p₄ - c ≤ p₃` ensure that all read and
write indices in Algorithms 1 and 2 lie within `Fin (p₁ + p₃)` and are pairwise disjoint between
read and write regions, while `α, β, γ ≠ 0` ensure Algorithm 2's divisions are well-defined. -/
@[ext]
structure EmbeddingConfig where
  /-- Number of large cover DCT coefficients `p₁` per block. -/
  p₁ : ℕ
  /-- Number of oversampled linear measurements `p₃` per block. -/
  p₃ : ℕ
  /-- Number of secret DCT coefficients `p₄` embedded per block. -/
  p₄ : ℕ
  /-- Number of secret coefficients `c` embedded into the `u`-part (`y_u`). -/
  c : ℕ
  /-- Scaling constant `α` for the first secret DCT coefficient. -/
  α : ℝ
  /-- Scaling constant `β` for the next `c - 1` secret DCT coefficients. -/
  β : ℝ
  /-- Scaling constant `γ` for the remaining `p₄ - c` secret DCT coefficients. -/
  γ : ℝ
  /-- At least one coefficient is embedded in the `u`-part (`c = 0` causes read/write overlap). -/
  hc_pos : 1 ≤ c
  /-- At most `p₄` coefficients are embedded in the `u`-part. -/
  hc_le_p4 : c ≤ p₄
  /-- Ensures `p₁ - 2c ≥ 1` (1-based) so Algorithm 1 reads a valid index in `y_u`. -/
  h2c_lt_p1 : 2 * c + 1 ≤ p₁
  /-- Ensures `p₁ + 2p₄ - c ≤ p₁ + p₃` so Algorithm 1 writes inside `y_v`. -/
  h2p4_sub_c_le_p3 : 2 * p₄ - c ≤ p₃
  /-- Nonzero scaling constant `α`. -/
  hα : α ≠ 0
  /-- Nonzero scaling constant `β`. -/
  hβ : β ≠ 0
  /-- Nonzero scaling constant `γ`. -/
  hγ : γ ≠ 0

/-- Exact experimental configuration from Section 3 (L515–521): `p₁ = 32`, `p₃ = 50 * 32 = 1600`,
`p₄ = 32`, `c = 6`, `α = 0.01`, `β = 0.1`, `γ = 1`. -/
@[expose]
noncomputable def paperExperimentalConfig : EmbeddingConfig where
  p₁ := 32
  p₃ := 1600
  p₄ := 32
  c := 6
  α := 1 / 100
  β := 1 / 10
  γ := 1
  hc_pos := by omega
  hc_le_p4 := by omega
  h2c_lt_p1 := by omega
  h2p4_sub_c_le_p3 := by omega
  hα := by norm_num
  hβ := by norm_num
  hγ := one_ne_zero

/-- `p₁ = 32` in the Section 3 experimental configuration. -/
theorem paperExperimentalConfig_p₁ : paperExperimentalConfig.p₁ = 32 := rfl

/-- `p₃ = 1600` in the Section 3 experimental configuration. -/
theorem paperExperimentalConfig_p₃ : paperExperimentalConfig.p₃ = 1600 := rfl

/-- `p₄ = 32` in the Section 3 experimental configuration. -/
theorem paperExperimentalConfig_p₄ : paperExperimentalConfig.p₄ = 32 := rfl

/-- `c = 6` in the Section 3 experimental configuration. -/
theorem paperExperimentalConfig_c : paperExperimentalConfig.c = 6 := rfl

/-- `α = 1 / 100` in the Section 3 experimental configuration. -/
theorem paperExperimentalConfig_α : paperExperimentalConfig.α = 1 / 100 := rfl

/-- `β = 1 / 10` in the Section 3 experimental configuration. -/
theorem paperExperimentalConfig_β : paperExperimentalConfig.β = 1 / 10 := rfl

/-- `γ = 1` in the Section 3 experimental configuration. -/
theorem paperExperimentalConfig_γ : paperExperimentalConfig.γ = 1 := rfl

section BlockAlgorithms

variable (cfg : EmbeddingConfig) {lSq : ℕ}

/-- Block-level SABMIS Embedding Rule (Section 2.1, Algorithm 1, `alg:Embedding rule SABMIS`,
L288–320) in 0-based `Fin` indexing.

Given cover measurement vector `y ∈ ℝ^(p₁ + p₃)` and secret DCT vector `t ∈ ℝ^lSq` (`p₄ ≤ lSq`):
- Index `p₁ - 1` (1-based `p₁`): `y(p₁ - 2c - 1) + α * t(0)`.
- Indices `j ∈ [p₁ - c, p₁ - 2]` (1-based `[p₁ - c + 1, p₁ - 1]`):
  `y(j - c) + β * t(j + 1 + c - p₁)`.
- Indices `k ∈ [p₁ + p₄, p₁ + 2p₄ - c - 1]` (1-based `[p₁ + p₄ + 1, p₁ + 2p₄ - c]`):
  `y(k + c - p₄) + γ * t(k + c - p₁ - p₄)`.
- All other indices are copied unchanged from `y`. -/
def embedBlock (hl : cfg.p₄ ≤ lSq) (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ) :
    Fin (cfg.p₁ + cfg.p₃) → ℝ :=
  fun idx ↦
    if _h1 : idx.val = cfg.p₁ - 1 then
      y ⟨cfg.p₁ - 2 * cfg.c - 1, by have := cfg.h2c_lt_p1; omega⟩ +
        cfg.α * t ⟨0, by have := cfg.hc_pos; have := cfg.hc_le_p4; omega⟩
    else if _h2 : cfg.p₁ - cfg.c ≤ idx.val ∧ idx.val < cfg.p₁ - 1 then
      y ⟨idx.val - cfg.c, by have := cfg.h2c_lt_p1; omega⟩ +
        cfg.β * t ⟨idx.val + 1 + cfg.c - cfg.p₁, by
          have := cfg.hc_le_p4; have := cfg.h2c_lt_p1; omega⟩
    else if _h3 : cfg.p₁ + cfg.p₄ ≤ idx.val ∧ idx.val < cfg.p₁ + 2 * cfg.p₄ - cfg.c then
      y ⟨idx.val + cfg.c - cfg.p₄, by
        have := cfg.hc_le_p4; have := cfg.h2p4_sub_c_le_p3; omega⟩ +
        cfg.γ * t ⟨idx.val + cfg.c - cfg.p₁ - cfg.p₄, by
          have := cfg.hc_le_p4; omega⟩
    else
      y idx

/-- Block-level SABMIS Extraction Rule (Section 2.3, Algorithm 2, `alg:Extraction rule SABMIS`,
L401–426) in 0-based `Fin` indexing.

Blindly recovers the first `p₄` secret DCT coefficients solely from the stego measurement vector
`y'' ∈ ℝ^(p₁ + p₃)` and `cfg`, without requiring any cover-image data `y`, and sets indices
`m ≥ p₄` to `0`. -/
noncomputable def extractBlock (y'' : Fin (cfg.p₁ + cfg.p₃) → ℝ) : Fin lSq → ℝ :=
  fun m ↦
    if _h0 : m.val = 0 then
      (y'' ⟨cfg.p₁ - 1, by have := cfg.h2c_lt_p1; have := cfg.hc_pos; omega⟩ -
        y'' ⟨cfg.p₁ - 2 * cfg.c - 1, by have := cfg.h2c_lt_p1; omega⟩) / cfg.α
    else if _h1 : m.val < cfg.c then
      (y'' ⟨cfg.p₁ - cfg.c + m.val - 1, by have := cfg.h2c_lt_p1; have := cfg.hc_pos; omega⟩ -
        y'' ⟨cfg.p₁ - 2 * cfg.c + m.val - 1, by
          have := cfg.h2c_lt_p1; have := cfg.hc_pos; omega⟩) / cfg.β
    else if _h2 : m.val < cfg.p₄ then
      (y'' ⟨cfg.p₁ + cfg.p₄ - cfg.c + m.val, by
          have := cfg.hc_le_p4; have := cfg.h2p4_sub_c_le_p3; omega⟩ -
        y'' ⟨cfg.p₁ + m.val, by
          have := cfg.hc_le_p4; have := cfg.h2p4_sub_c_le_p3; omega⟩) / cfg.γ
    else
      0

/-- Algorithm 1 leaves all `p₁ - c` lowest-frequency cover DCT coefficients untouched
(preserving stego-image visual quality, Section 2.1). -/
theorem embedBlock_untouched_low_u (hl : cfg.p₄ ≤ lSq)
    (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ)
    (idx : Fin (cfg.p₁ + cfg.p₃)) (hidx : idx.val < cfg.p₁ - cfg.c) :
    embedBlock cfg hl y t idx = y idx := by
  have hc := cfg.hc_pos
  have hp1 := cfg.h2c_lt_p1
  simp only [embedBlock]
  split_ifs <;> first | rfl | omega

/-- Algorithm 1 leaves the reference indices `[p₁, p₁ + p₄ - 1]` in the `v`-part untouched. -/
theorem embedBlock_untouched_mid_v (hl : cfg.p₄ ≤ lSq)
    (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ)
    (idx : Fin (cfg.p₁ + cfg.p₃)) (hlo : cfg.p₁ ≤ idx.val) (hhi : idx.val < cfg.p₁ + cfg.p₄) :
    embedBlock cfg hl y t idx = y idx := by
  have hc := cfg.hc_pos
  have hp1 := cfg.h2c_lt_p1
  simp only [embedBlock]
  split_ifs <;> first | rfl | omega

/-- Exact evaluation of `embedBlock` at the first-coefficient target index `p₁ - 1`. -/
theorem embedBlock_region1 (hl : cfg.p₄ ≤ lSq)
    (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ) :
    embedBlock cfg hl y t ⟨cfg.p₁ - 1, by have := cfg.h2c_lt_p1; have := cfg.hc_pos; omega⟩ =
      y ⟨cfg.p₁ - 2 * cfg.c - 1, by have := cfg.h2c_lt_p1; omega⟩ +
        cfg.α * t ⟨0, by have := cfg.hc_pos; have := cfg.hc_le_p4; omega⟩ := by
  simp only [embedBlock, ↓reduceDIte]

/-- Exact evaluation of `embedBlock` at the second-region target indices `[p₁ - c, p₁ - 2]`. -/
theorem embedBlock_region2 (hl : cfg.p₄ ≤ lSq)
    (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ)
    {m : ℕ} (hm0 : m ≠ 0) (hmc : m < cfg.c) :
    embedBlock cfg hl y t
        ⟨cfg.p₁ - cfg.c + m - 1, by have := cfg.h2c_lt_p1; have := cfg.hc_pos; omega⟩ =
      y ⟨cfg.p₁ - 2 * cfg.c + m - 1, by have := cfg.h2c_lt_p1; have := cfg.hc_pos; omega⟩ +
        cfg.β * t ⟨m, by have := cfg.hc_le_p4; omega⟩ := by
  have hc := cfg.hc_pos
  have hp1 := cfg.h2c_lt_p1
  have hp4 := cfg.hc_le_p4
  simp only [embedBlock]
  split_ifs with h1 h2
  · exfalso; omega
  · have hidx1 : cfg.p₁ - cfg.c + m - 1 - cfg.c = cfg.p₁ - 2 * cfg.c + m - 1 := by omega
    have hidx2 : cfg.p₁ - cfg.c + m - 1 + 1 + cfg.c - cfg.p₁ = m := by omega
    congr 1
    · exact congrArg y (Fin.ext hidx1)
    · exact congrArg (cfg.β * t ·) (Fin.ext hidx2)
  · exfalso; omega
  · exfalso; omega

/-- Exact evaluation of `embedBlock` at the third-region target indices
`[p₁ + p₄, p₁ + 2p₄ - c - 1]`. -/
theorem embedBlock_region3 (hl : cfg.p₄ ≤ lSq)
    (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ)
    {m : ℕ} (hmc : cfg.c ≤ m) (hmp4 : m < cfg.p₄) :
    embedBlock cfg hl y t
        ⟨cfg.p₁ + cfg.p₄ - cfg.c + m, by
          have := cfg.hc_le_p4; have := cfg.h2p4_sub_c_le_p3; omega⟩ =
      y ⟨cfg.p₁ + m, by have := cfg.hc_le_p4; have := cfg.h2p4_sub_c_le_p3; omega⟩ +
        cfg.γ * t ⟨m, by omega⟩ := by
  have hc := cfg.hc_pos
  have hp1 := cfg.h2c_lt_p1
  have hp4 := cfg.hc_le_p4
  have hp3 := cfg.h2p4_sub_c_le_p3
  simp only [embedBlock]
  split_ifs with h1 h2 h3
  · exfalso; omega
  · exfalso; omega
  · have hidx1 : cfg.p₁ + cfg.p₄ - cfg.c + m + cfg.c - cfg.p₄ = cfg.p₁ + m := by omega
    have hidx2 : cfg.p₁ + cfg.p₄ - cfg.c + m + cfg.c - cfg.p₁ - cfg.p₄ = m := by omega
    congr 1
    · exact congrArg y (Fin.ext hidx1)
    · exact congrArg (cfg.γ * t ·) (Fin.ext hidx2)
  · exfalso; omega

/-- Exact blind inversion theorem (Section 2.3, L378: "This extraction rule is the reverse of the
embedding rule given in Algorithm 1"): applying Algorithm 2 directly to the output of Algorithm 1
recovers the first `p₄` secret DCT coefficients identically for any cover vector `y`, and zeros all
remaining coefficients `m ≥ p₄`. -/
theorem extractBlock_embedBlock (hl : cfg.p₄ ≤ lSq)
    (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ) (m : Fin lSq) :
    extractBlock cfg (embedBlock cfg hl y t) m = if m.val < cfg.p₄ then t m else 0 := by
  have hc := cfg.hc_pos
  have hp1 := cfg.h2c_lt_p1
  have hp4 := cfg.hc_le_p4
  have hp3 := cfg.h2p4_sub_c_le_p3
  simp only [extractBlock]
  by_cases h0 : m.val = 0
  · have h0lt : 0 < cfg.p₄ := by omega
    simp only [h0, h0lt, ↓reduceDIte, ↓reduceIte]
    rw [embedBlock_region1, embedBlock_untouched_low_u cfg hl y t _ (by dsimp; omega)]
    have hα := cfg.hα
    have hm0 : (⟨0, by omega⟩ : Fin lSq) = m := Fin.ext h0.symm
    rw [hm0]
    field_simp [hα]
    ring
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : m.val < cfg.c
    · have hmp4 : m.val < cfg.p₄ := by omega
      simp only [h1, hmp4, ↓reduceDIte, ↓reduceIte]
      rw [embedBlock_region2 cfg hl y t h0 h1,
        embedBlock_untouched_low_u cfg hl y t _ (by dsimp; omega)]
      have hβ := cfg.hβ
      have hm : (⟨m.val, by omega⟩ : Fin lSq) = m := Fin.ext rfl
      rw [hm]
      field_simp [hβ]
      ring
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : m.val < cfg.p₄
      · simp only [h2, ↓reduceDIte, ↓reduceIte]
        rw [embedBlock_region3 cfg hl y t (by omega) h2,
          embedBlock_untouched_mid_v cfg hl y t _ (by dsimp; omega) (by dsimp; omega)]
        have hγ := cfg.hγ
        have hm : (⟨m.val, by omega⟩ : Fin lSq) = m := Fin.ext rfl
        rw [hm]
        field_simp [hγ]
        ring
      · simp only [h2, ↓reduceDIte, ↓reduceIte]

/-- Multi-block embedding rule (Algorithm 1 over `nSecret ≤ nCover` blocks): embeds the first
`nSecret` secret blocks into the first `nSecret` cover measurement blocks and leaves any excess
cover blocks unchanged (clarifying the loop bound when `m² / l² < r² / (4 b²)`). -/
def embedBlocks {nCover nSecret : ℕ} (hl : cfg.p₄ ≤ lSq)
    (ySeq : Fin nCover → Fin (cfg.p₁ + cfg.p₃) → ℝ)
    (tSeq : Fin nSecret → Fin lSq → ℝ) :
    Fin nCover → Fin (cfg.p₁ + cfg.p₃) → ℝ :=
  fun i ↦
    if hi : i.val < nSecret then
      embedBlock cfg hl (ySeq i) (tSeq ⟨i.val, hi⟩)
    else
      ySeq i

/-- Multi-block extraction rule (Algorithm 2 over `nSecret ≤ nCover` blocks). -/
noncomputable def extractBlocks {nCover nSecret : ℕ} (hn : nSecret ≤ nCover)
    (ySeq'' : Fin nCover → Fin (cfg.p₁ + cfg.p₃) → ℝ) :
    Fin nSecret → Fin lSq → ℝ :=
  fun i ↦ extractBlock cfg (ySeq'' ⟨i.val, by omega⟩)

/-- Exact blind inversion across all `nSecret` embedded blocks. -/
theorem extractBlocks_embedBlocks {nCover nSecret : ℕ} (hn : nSecret ≤ nCover) (hl : cfg.p₄ ≤ lSq)
    (ySeq : Fin nCover → Fin (cfg.p₁ + cfg.p₃) → ℝ)
    (tSeq : Fin nSecret → Fin lSq → ℝ) (i : Fin nSecret) (m : Fin lSq) :
    extractBlocks cfg hn (embedBlocks cfg hl ySeq tSeq) i m =
      if m.val < cfg.p₄ then tSeq i m else 0 := by
  simp only [extractBlocks, embedBlocks, i.isLt, ↓reduceDIte, Fin.eta]
  exact extractBlock_embedBlock cfg hl (ySeq ⟨i.val, by omega⟩) (tSeq i) m

end BlockAlgorithms

section EndToEndPipeline

variable (cfg : EmbeddingConfig) {p₂ b l : ℕ}

/-- Reindex a length-`b * b` cover DCT zig-zag vector to `Fin (p₁ + p₂)` using `p₁ + p₂ = b * b`. -/
noncomputable def coverBlockToSparse (hb : cfg.p₁ + p₂ = b * b)
    (x : Matrix (Fin b) (Fin b) ℝ) : Fin (cfg.p₁ + p₂) → ℝ :=
  fun idx ↦ zigZagVec (dct2D x) (Fin.cast hb idx)

/-- Inverse of `coverBlockToSparse`: reshapes `s' ∈ ℝ^(p₁ + p₂)` via inverse zig-zag and 2D IDCT
(Section 2.2, Equation (5), `eq:SABMIS_IDCT`). -/
noncomputable def sparseToCoverBlock (hb : cfg.p₁ + p₂ = b * b)
    (s' : Fin (cfg.p₁ + p₂) → ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  idct2D (invZigZagVec (fun idx ↦ s' (Fin.cast hb.symm idx)))

/-- `coverBlockToSparse` maps the zero block to the zero vector. -/
@[simp]
theorem coverBlockToSparse_zero (hb : cfg.p₁ + p₂ = b * b) :
    coverBlockToSparse cfg hb 0 = 0 := by
  funext idx
  simp [coverBlockToSparse]

/-- `coverBlockToSparse` and `sparseToCoverBlock` are exact inverses (combining 2D DCT
orthogonality and zig-zag invertibility). -/
@[simp]
theorem coverBlockToSparse_sparseToCoverBlock (hb : cfg.p₁ + p₂ = b * b)
    (s' : Fin (cfg.p₁ + p₂) → ℝ) :
    coverBlockToSparse cfg hb (sparseToCoverBlock cfg hb s') = s' := by
  funext idx
  simp [coverBlockToSparse, sparseToCoverBlock]

/-- Sender-side modified linear measurements `y'` for a cover block `x` and secret block `z`
(Section 2.1, Equations (2)–(3) and Algorithm 1). -/
noncomputable def sabmisModifiedMeasurements (hb : cfg.p₁ + p₂ = b * b) (hl : cfg.p₄ ≤ l * l)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (x : Matrix (Fin b) (Fin b) ℝ) (z : Matrix (Fin l) (Fin l) ℝ) :
    Fin (cfg.p₁ + cfg.p₃) → ℝ :=
  embedBlock cfg hl
    (projectMeasurements Φ (coverBlockToSparse cfg hb x))
    (zigZagVec (dct2D z))

/-- Characterization of `sabmisModifiedMeasurements` in terms of `embedBlock`. -/
theorem sabmisModifiedMeasurements_eq (hb : cfg.p₁ + p₂ = b * b) (hl : cfg.p₄ ≤ l * l)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (x : Matrix (Fin b) (Fin b) ℝ) (z : Matrix (Fin l) (Fin l) ℝ) :
    sabmisModifiedMeasurements cfg hb hl Φ x z =
      embedBlock cfg hl
        (projectMeasurements Φ (coverBlockToSparse cfg hb x))
        (zigZagVec (dct2D z)) := by
  rfl

/-- Stego-block construction (Section 2.2, Equations (4a) and (5)): sets `s'_u = y'_u` exactly,
pairs with a reconstructed small-coefficient vector `s'_v ∈ ℝ^p₂` (e.g., from LASSO/ADMM), and
applies inverse zig-zag scanning and 2D IDCT. -/
noncomputable def sabmisReconstructBlock (hb : cfg.p₁ + p₂ = b * b)
    (y' : Fin (cfg.p₁ + cfg.p₃) → ℝ) (s'_v : Fin p₂ → ℝ) :
    Matrix (Fin b) (Fin b) ℝ :=
  sparseToCoverBlock cfg hb (concatVec (splitVecLeft y') s'_v)

/-- Blind receiver-side extraction of secret DCT zig-zag coefficients `t'` from a stego block `x''`
(Section 2.3, Equations (6)–(7) and Algorithm 2). -/
noncomputable def sabmisExtractCoeffs (hb : cfg.p₁ + p₂ = b * b)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ) (x'' : Matrix (Fin b) (Fin b) ℝ) :
    Fin (l * l) → ℝ :=
  extractBlock cfg (projectMeasurements Φ (coverBlockToSparse cfg hb x''))

/-- Blind receiver-side extraction of a secret pixel block `z'` via 2D IDCT (Section 2.3, L430). -/
noncomputable def sabmisExtractBlock (hb : cfg.p₁ + p₂ = b * b)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ) (x'' : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  idct2D (invZigZagVec (sabmisExtractCoeffs cfg hb Φ x''))

/-- Exact measurement-domain identity after stego-block reconstruction and receiver re-projection:
`y'' = [y'_u; Φ s'_v]`. -/
theorem sabmisPipeline_measurements_eq (hb : cfg.p₁ + p₂ = b * b)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ) (y' : Fin (cfg.p₁ + cfg.p₃) → ℝ) (s'_v : Fin p₂ → ℝ) :
    projectMeasurements Φ (coverBlockToSparse cfg hb (sabmisReconstructBlock cfg hb y' s'_v)) =
      concatVec (splitVecLeft y') (Φ *ᵥ s'_v) := by
  simp only [sabmisReconstructBlock, coverBlockToSparse_sparseToCoverBlock,
    projectMeasurements_concatVec]

/-- **Exact Low-Frequency Lossless Recovery Theorem**: for *any* cover block `x`, *any* secret
block `z`, *any* measurement matrix `Φ`, and *any* reconstruction vector `s'_v ∈ ℝ^p₂` (even an
inexact LASSO/ADMM iterate with nonzero residual `Φ s'_v ≠ y'_v`), the full end-to-end SABMIS
pipeline recovers the first `c` secret DCT coefficients with zero error. -/
theorem sabmisPipeline_low_freq_exact (hb : cfg.p₁ + p₂ = b * b) (hl : cfg.p₄ ≤ l * l)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (x : Matrix (Fin b) (Fin b) ℝ) (z : Matrix (Fin l) (Fin l) ℝ) (s'_v : Fin p₂ → ℝ)
    (m : Fin (l * l)) (hm : m.val < cfg.c) :
    sabmisExtractCoeffs cfg hb Φ
        (sabmisReconstructBlock cfg hb (sabmisModifiedMeasurements cfg hb hl Φ x z) s'_v) m =
      zigZagVec (dct2D z) m := by
  have hc := cfg.hc_pos
  have hp1 := cfg.h2c_lt_p1
  have hp4 := cfg.hc_le_p4
  set y' := sabmisModifiedMeasurements cfg hb hl Φ x z
  have hmeas :
      projectMeasurements Φ (coverBlockToSparse cfg hb (sabmisReconstructBlock cfg hb y' s'_v)) =
        concatVec (splitVecLeft y') (Φ *ᵥ s'_v) :=
    sabmisPipeline_measurements_eq cfg hb Φ y' s'_v
  have hleft : ∀ (idx : Fin (cfg.p₁ + cfg.p₃)), idx.val < cfg.p₁ →
      concatVec (splitVecLeft y') (Φ *ᵥ s'_v) idx = y' idx := by
    intro idx hidx
    have heq : idx = Fin.castAdd cfg.p₃ ⟨idx.val, hidx⟩ := Fin.ext rfl
    rw [heq, concatVec_castAdd, splitVecLeft_eq_castAdd]
  have hstep :
      extractBlock cfg (concatVec (splitVecLeft y') (Φ *ᵥ s'_v)) m = extractBlock cfg y' m := by
    simp only [extractBlock]
    by_cases h0 : m.val = 0
    · simp only [h0, ↓reduceDIte]
      rw [hleft _ (by dsimp; omega), hleft _ (by dsimp; omega)]
    · simp only [h0, hm, ↓reduceDIte]
      rw [hleft _ (by dsimp; omega), hleft _ (by dsimp; omega)]
  have hmp4 : m.val < cfg.p₄ := by omega
  calc
    sabmisExtractCoeffs cfg hb Φ (sabmisReconstructBlock cfg hb y' s'_v) m
        = extractBlock cfg (concatVec (splitVecLeft y') (Φ *ᵥ s'_v)) m := by
          simp only [sabmisExtractCoeffs, hmeas]
    _ = extractBlock cfg y' m := hstep
    _ = if m.val < cfg.p₄ then zigZagVec (dct2D z) m else 0 :=
          extractBlock_embedBlock cfg hl _ _ m
    _ = zigZagVec (dct2D z) m := by simp only [hmp4, ↓reduceIte]

/-- **Exact High-Frequency Residual Propagation Identity**: for the remaining `p₄ - c` embedded
secret DCT coefficients (`c ≤ m < p₄`), the end-to-end extraction error equals the scaled
difference of two entries of the measurement reconstruction residual `e_v = Φ s'_v - y'_v`. -/
theorem sabmisPipeline_high_freq_error_eq (hb : cfg.p₁ + p₂ = b * b) (hl : cfg.p₄ ≤ l * l)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (x : Matrix (Fin b) (Fin b) ℝ) (z : Matrix (Fin l) (Fin l) ℝ) (s'_v : Fin p₂ → ℝ)
    (m : Fin (l * l)) (hlo : cfg.c ≤ m.val) (hhi : m.val < cfg.p₄) :
    let y' := sabmisModifiedMeasurements cfg hb hl Φ x z
    let e_v : Fin cfg.p₃ → ℝ := Φ *ᵥ s'_v - splitVecRight y'
    sabmisExtractCoeffs cfg hb Φ (sabmisReconstructBlock cfg hb y' s'_v) m -
        zigZagVec (dct2D z) m =
      (e_v ⟨cfg.p₄ - cfg.c + m.val, by
          have := cfg.hc_le_p4; have := cfg.h2p4_sub_c_le_p3; omega⟩ -
        e_v ⟨m.val, by have := cfg.hc_le_p4; have := cfg.h2p4_sub_c_le_p3; omega⟩) / cfg.γ := by
  have hc := cfg.hc_pos
  have hp4 := cfg.hc_le_p4
  have hp3 := cfg.h2p4_sub_c_le_p3
  dsimp only
  set y' := sabmisModifiedMeasurements cfg hb hl Φ x z with hy'_def
  have hmeas := sabmisPipeline_measurements_eq cfg hb Φ y' s'_v
  have hbase : extractBlock cfg y' m = zigZagVec (dct2D z) m := by
    rw [hy'_def, sabmisModifiedMeasurements, extractBlock_embedBlock]
    simp only [hhi, ↓reduceIte]
  have hm0 : m.val ≠ 0 := by omega
  have hmc : ¬ m.val < cfg.c := by omega
  have hex_y' :
      extractBlock cfg y' m =
        (y' ⟨cfg.p₁ + cfg.p₄ - cfg.c + m.val, by omega⟩ -
          y' ⟨cfg.p₁ + m.val, by omega⟩) / cfg.γ := by
    simp only [extractBlock, hm0, hmc, hhi, ↓reduceDIte]
  have hex_rec :
      sabmisExtractCoeffs cfg hb Φ (sabmisReconstructBlock cfg hb y' s'_v) m =
        ((Φ *ᵥ s'_v) ⟨cfg.p₄ - cfg.c + m.val, by omega⟩ -
          (Φ *ᵥ s'_v) ⟨m.val, by omega⟩) / cfg.γ := by
    simp only [sabmisExtractCoeffs, hmeas, extractBlock, hm0, hmc, hhi, ↓reduceDIte]
    have hi1 : (⟨cfg.p₁ + cfg.p₄ - cfg.c + m.val, by omega⟩ : Fin (cfg.p₁ + cfg.p₃)) =
        Fin.natAdd cfg.p₁ ⟨cfg.p₄ - cfg.c + m.val, by omega⟩ := by
      ext; dsimp; omega
    have hi2 : (⟨cfg.p₁ + m.val, by omega⟩ : Fin (cfg.p₁ + cfg.p₃)) =
        Fin.natAdd cfg.p₁ ⟨m.val, by omega⟩ := by
      ext; dsimp
    rw [hi1, hi2, concatVec_natAdd, concatVec_natAdd]
  rw [hex_rec, ← hbase, hex_y']
  have hy1 : splitVecRight y' ⟨cfg.p₄ - cfg.c + m.val, by omega⟩ =
      y' ⟨cfg.p₁ + cfg.p₄ - cfg.c + m.val, by omega⟩ := by
    rw [splitVecRight_eq_natAdd]
    exact congrArg y' (Fin.ext (by dsimp; omega))
  have hy2 : splitVecRight y' ⟨m.val, by omega⟩ = y' ⟨cfg.p₁ + m.val, by omega⟩ := by
    rw [splitVecRight_eq_natAdd]
    exact congrArg y' (Fin.ext (by dsimp))
  simp only [Pi.sub_apply, hy1, hy2]
  ring

/-- **Quantitative Extraction Stability Bound**: if the measurement residual satisfies
`|(Φ s'_v - y'_v)_j| ≤ ε` entrywise, then every high-frequency secret DCT coefficient `c ≤ m < p₄`
is recovered within `2 * ε / |γ|`. -/
theorem sabmisPipeline_high_freq_error_le (hb : cfg.p₁ + p₂ = b * b) (hl : cfg.p₄ ≤ l * l)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (x : Matrix (Fin b) (Fin b) ℝ) (z : Matrix (Fin l) (Fin l) ℝ) (s'_v : Fin p₂ → ℝ)
    {ε : ℝ} (hε : ∀ j : Fin cfg.p₃,
      |(Φ *ᵥ s'_v - splitVecRight (sabmisModifiedMeasurements cfg hb hl Φ x z)) j| ≤ ε)
    (m : Fin (l * l)) (hlo : cfg.c ≤ m.val) (hhi : m.val < cfg.p₄) :
    |sabmisExtractCoeffs cfg hb Φ
        (sabmisReconstructBlock cfg hb (sabmisModifiedMeasurements cfg hb hl Φ x z) s'_v) m -
      zigZagVec (dct2D z) m| ≤ 2 * ε / |cfg.γ| := by
  have hc := cfg.hc_le_p4
  have hp3 := cfg.h2p4_sub_c_le_p3
  rw [sabmisPipeline_high_freq_error_eq cfg hb hl Φ x z s'_v m hlo hhi, abs_div]
  have hnum :
      |(Φ *ᵥ s'_v - splitVecRight (sabmisModifiedMeasurements cfg hb hl Φ x z))
            ⟨cfg.p₄ - cfg.c + m.val, by omega⟩ -
          (Φ *ᵥ s'_v - splitVecRight (sabmisModifiedMeasurements cfg hb hl Φ x z))
            ⟨m.val, by omega⟩| ≤ 2 * ε := by
    calc
      _ ≤ |(Φ *ᵥ s'_v - splitVecRight (sabmisModifiedMeasurements cfg hb hl Φ x z))
              ⟨cfg.p₄ - cfg.c + m.val, by omega⟩| +
            |(Φ *ᵥ s'_v - splitVecRight (sabmisModifiedMeasurements cfg hb hl Φ x z))
              ⟨m.val, by omega⟩| := abs_sub _ _
      _ ≤ ε + ε := add_le_add (hε _) (hε _)
      _ = 2 * ε := by ring
  exact div_le_div_of_nonneg_right hnum (abs_nonneg cfg.γ)

/-- **Exact Recovery Under Exact Feasibility**: whenever `s'_v` satisfies the exact equality
constraint `Φ s'_v = y'_v` of Equation (4b), the full end-to-end SABMIS pipeline recovers all `p₄`
embedded secret DCT coefficients identically and zeros all remaining coefficients `m ≥ p₄`. -/
theorem sabmisPipeline_exact_of_feasible (hb : cfg.p₁ + p₂ = b * b) (hl : cfg.p₄ ≤ l * l)
    (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (x : Matrix (Fin b) (Fin b) ℝ) (z : Matrix (Fin l) (Fin l) ℝ) (s'_v : Fin p₂ → ℝ)
    (hfeas : Φ *ᵥ s'_v = splitVecRight (sabmisModifiedMeasurements cfg hb hl Φ x z))
    (m : Fin (l * l)) :
    sabmisExtractCoeffs cfg hb Φ
        (sabmisReconstructBlock cfg hb (sabmisModifiedMeasurements cfg hb hl Φ x z) s'_v) m =
      if m.val < cfg.p₄ then zigZagVec (dct2D z) m else 0 := by
  set y' := sabmisModifiedMeasurements cfg hb hl Φ x z
  have hmeas :
      projectMeasurements Φ (coverBlockToSparse cfg hb (sabmisReconstructBlock cfg hb y' s'_v)) =
        y' := by
    rw [sabmisPipeline_measurements_eq, hfeas, concatVec_splitVec]
  simp only [sabmisExtractCoeffs, hmeas]
  exact extractBlock_embedBlock cfg hl _ _ m

/-- Four-channel multi-image SABMIS embedding (Sections 2.1–2.2): embeds four secret images of size
`(q_s * l) × (q_s * l)` into the four sub-images of a `(2 * q * b) × (2 * q * b)` cover image
(`q_s ≤ q`) using a per-channel, per-block `v`-part reconstruction map `recon_v`. -/
noncomputable def sabmisEmbedMultiImage {q q_s : ℕ} (hb : cfg.p₁ + p₂ = b * b)
    (hl : cfg.p₄ ≤ l * l) (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (cover : Matrix (Fin (2 * (q * b))) (Fin (2 * (q * b))) ℝ)
    (secrets : Fin 4 → Matrix (Fin (q_s * l)) (Fin (q_s * l)) ℝ)
    (recon_v : Fin 4 → Fin (q * q) → (Fin (cfg.p₁ + cfg.p₃) → ℝ) → Fin p₂ → ℝ) :
    Matrix (Fin (2 * (q * b))) (Fin (2 * (q * b))) ℝ :=
  inverseSubsample fun ch ↦
    let coverBlocks := blockPartition (subsample cover ch)
    let secretBlocks := blockPartition (secrets ch)
    blockAssemble fun idx ↦
      if hi : idx.val < q_s * q_s then
        let y' := sabmisModifiedMeasurements cfg hb hl Φ (coverBlocks idx)
          (secretBlocks ⟨idx.val, hi⟩)
        sabmisReconstructBlock cfg hb y' (recon_v ch idx y')
      else
        coverBlocks idx

/-- Four-channel blind multi-image SABMIS secret extraction (Section 2.3): extracts the `q_s * q_s`
secret DCT coefficient blocks from each of the four sub-stego-image channels without cover data. -/
noncomputable def sabmisExtractMultiImageCoeffs {q q_s : ℕ} (hq : q_s ≤ q)
    (hb : cfg.p₁ + p₂ = b * b) (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (stego : Matrix (Fin (2 * (q * b))) (Fin (2 * (q * b))) ℝ) :
    Fin 4 → Fin (q_s * q_s) → Fin (l * l) → ℝ :=
  fun ch idx ↦
    let stegoBlocks := blockPartition (subsample stego ch)
    sabmisExtractCoeffs cfg hb Φ
      (stegoBlocks ⟨idx.val, lt_of_lt_of_le idx.isLt (Nat.mul_le_mul hq hq)⟩)

/-- **Four-Channel Non-Interference and Exact Low-Frequency Recovery**: in the full four-image
SABMIS pipeline, the four sub-image channels do not interfere with each other, and for every
channel `ch : Fin 4`, every block `idx : Fin (q_s * q_s)`, and every low-frequency coefficient
`m < c`, blind extraction recovers the exact original secret DCT coefficient for *any* `recon_v`. -/
theorem sabmisMultiImage_channel_low_freq_exact {q q_s : ℕ} (hq : q_s ≤ q)
    (hb : cfg.p₁ + p₂ = b * b) (hl : cfg.p₄ ≤ l * l) (Φ : Matrix (Fin cfg.p₃) (Fin p₂) ℝ)
    (cover : Matrix (Fin (2 * (q * b))) (Fin (2 * (q * b))) ℝ)
    (secrets : Fin 4 → Matrix (Fin (q_s * l)) (Fin (q_s * l)) ℝ)
    (recon_v : Fin 4 → Fin (q * q) → (Fin (cfg.p₁ + cfg.p₃) → ℝ) → Fin p₂ → ℝ)
    (ch : Fin 4) (idx : Fin (q_s * q_s)) (m : Fin (l * l)) (hm : m.val < cfg.c) :
    sabmisExtractMultiImageCoeffs cfg hq hb Φ
        (sabmisEmbedMultiImage cfg hb hl Φ cover secrets recon_v) ch idx m =
      zigZagVec (dct2D (blockPartition (secrets ch) idx)) m := by
  simp only [sabmisExtractMultiImageCoeffs, sabmisEmbedMultiImage, subsample_inverseSubsample,
    blockPartition_blockAssemble, idx.isLt, ↓reduceDIte, Fin.eta]
  exact sabmisPipeline_low_freq_exact cfg hb hl Φ _ _ _ m hm

end EndToEndPipeline

section SecurityAndSensitivity

/-- **Exact Wrong-Scale Extraction Formula (Section 3.4, L781)**: if an eavesdropper extracts using
wrong scaling constants `(α', β', γ')` (keeping `p₁, p₃, p₄, c` identical), the recovered
coefficients are scaled by `α / α'`, `β / β'`, and `γ / γ'` in the three embedding regions. -/
theorem extractBlock_wrong_scales (cfg cfg' : EmbeddingConfig) {lSq : ℕ}
    (hl : cfg.p₄ ≤ lSq)
    (hp1 : cfg'.p₁ = cfg.p₁) (hp3 : cfg'.p₃ = cfg.p₃)
    (hp4 : cfg'.p₄ = cfg.p₄) (hc : cfg'.c = cfg.c)
    (y : Fin (cfg.p₁ + cfg.p₃) → ℝ) (t : Fin lSq → ℝ) (m : Fin lSq) :
    let hdim : cfg'.p₁ + cfg'.p₃ = cfg.p₁ + cfg.p₃ := by rw [hp1, hp3]
    let y' : Fin (cfg'.p₁ + cfg'.p₃) → ℝ := fun idx ↦ embedBlock cfg hl y t (Fin.cast hdim idx)
    extractBlock cfg' y' m =
      if m.val = 0 then (cfg.α / cfg'.α) * t m
      else if m.val < cfg.c then (cfg.β / cfg'.β) * t m
      else if m.val < cfg.p₄ then (cfg.γ / cfg'.γ) * t m
      else 0 := by
  have hcpos := cfg.hc_pos
  have hp1_le := cfg.h2c_lt_p1
  have hcle := cfg.hc_le_p4
  have hp3_le := cfg.h2p4_sub_c_le_p3
  dsimp only
  simp only [extractBlock]
  by_cases h0 : m.val = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    have hidx1 :
        Fin.cast (by rw [hp1, hp3])
            (⟨cfg'.p₁ - 1, by have := cfg'.h2c_lt_p1; have := cfg'.hc_pos; omega⟩ :
              Fin (cfg'.p₁ + cfg'.p₃)) =
          ⟨cfg.p₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 :
        Fin.cast (by rw [hp1, hp3])
            (⟨cfg'.p₁ - 2 * cfg'.c - 1, by have := cfg'.h2c_lt_p1; omega⟩ :
              Fin (cfg'.p₁ + cfg'.p₃)) =
          ⟨cfg.p₁ - 2 * cfg.c - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2, embedBlock_region1,
      embedBlock_untouched_low_u cfg hl y t _ (by dsimp; omega)]
    have hm0 : (⟨0, by omega⟩ : Fin lSq) = m := Fin.ext h0.symm
    rw [hm0]
    ring
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    by_cases h1 : m.val < cfg.c
    · have h1' : m.val < cfg'.c := by omega
      simp only [h1, h1', ↓reduceDIte, ↓reduceIte]
      have hidx1 :
          Fin.cast (by rw [hp1, hp3])
              (⟨cfg'.p₁ - cfg'.c + m.val - 1, by
                have := cfg'.h2c_lt_p1; have := cfg'.hc_pos; omega⟩ :
                Fin (cfg'.p₁ + cfg'.p₃)) =
            ⟨cfg.p₁ - cfg.c + m.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 :
          Fin.cast (by rw [hp1, hp3])
              (⟨cfg'.p₁ - 2 * cfg'.c + m.val - 1, by
                have := cfg'.h2c_lt_p1; have := cfg'.hc_pos; omega⟩ :
                Fin (cfg'.p₁ + cfg'.p₃)) =
            ⟨cfg.p₁ - 2 * cfg.c + m.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2, embedBlock_region2 cfg hl y t h0 h1,
        embedBlock_untouched_low_u cfg hl y t _ (by dsimp; omega)]
      have hm : (⟨m.val, by omega⟩ : Fin lSq) = m := Fin.ext rfl
      rw [hm]
      ring
    · have h1' : ¬ m.val < cfg'.c := by omega
      simp only [h1, h1', ↓reduceDIte, ↓reduceIte]
      by_cases h2 : m.val < cfg.p₄
      · have h2' : m.val < cfg'.p₄ := by omega
        simp only [h2, h2', ↓reduceDIte, ↓reduceIte]
        have hidx1 :
            Fin.cast (by rw [hp1, hp3])
                (⟨cfg'.p₁ + cfg'.p₄ - cfg'.c + m.val, by
                  have := cfg'.hc_le_p4; have := cfg'.h2p4_sub_c_le_p3; omega⟩ :
                  Fin (cfg'.p₁ + cfg'.p₃)) =
              ⟨cfg.p₁ + cfg.p₄ - cfg.c + m.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx2 :
            Fin.cast (by rw [hp1, hp3])
                (⟨cfg'.p₁ + m.val, by
                  have := cfg'.hc_le_p4; have := cfg'.h2p4_sub_c_le_p3; omega⟩ :
                  Fin (cfg'.p₁ + cfg'.p₃)) =
              ⟨cfg.p₁ + m.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2, embedBlock_region3 cfg hl y t (by omega) h2,
          embedBlock_untouched_mid_v cfg hl y t _ (by dsimp; omega) (by dsimp; omega)]
        have hm : (⟨m.val, by omega⟩ : Fin lSq) = m := Fin.ext rfl
        rw [hm]
        ring
      · have h2' : ¬ m.val < cfg'.p₄ := by omega
        simp only [h2, h2', ↓reduceDIte, ↓reduceIte]

/-- Eavesdropper configuration from Section 3.4 (L781) with wrong constants `α = β = γ = 1` and
wrong `c = 1` (same `p₁ = 32`, `p₃ = 1600`, `p₄ = 32`). -/
@[expose]
def paperWrongKeyConfig : EmbeddingConfig where
  p₁ := 32
  p₃ := 1600
  p₄ := 32
  c := 1
  α := 1
  β := 1
  γ := 1
  hc_pos := by omega
  hc_le_p4 := by omega
  h2c_lt_p1 := by omega
  h2p4_sub_c_le_p3 := by omega
  hα := one_ne_zero
  hβ := one_ne_zero
  hγ := one_ne_zero

/-- **Wrong-`c` Cover-Image Interference (Section 3.4, L781)**: when extracting with the paper's
wrong secret key (`c' = 1`, `α' = β' = γ' = 1`) from measurements embedded under the true key
(`c = 6`, `α = 0.01`, `β = 0.1`, `γ = 1`), cover-image measurements fail to cancel, producing a
nonzero extracted DC coefficient even when the secret image is identically zero. -/
theorem wrong_c_cover_interference :
    ∃ (y : Fin (32 + 1600) → ℝ),
      extractBlock paperWrongKeyConfig (lSq := 64)
        (embedBlock paperExperimentalConfig (lSq := 64) (by norm_num [paperExperimentalConfig])
          y 0) ⟨0, by omega⟩ ≠ 0 := by
  let y : Fin (32 + 1600) → ℝ := fun idx ↦ if idx.val = 19 then 1 else 0
  refine ⟨y, ?_⟩
  have h1 :
      embedBlock paperExperimentalConfig (lSq := 64) (by norm_num [paperExperimentalConfig]) y 0
          ⟨31, by dsimp [paperExperimentalConfig]; omega⟩ = 1 := by
    have := embedBlock_region1 paperExperimentalConfig (lSq := 64)
      (by norm_num [paperExperimentalConfig]) y 0
    simpa [paperExperimentalConfig, y] using this
  have h2 :
      embedBlock paperExperimentalConfig (lSq := 64) (by norm_num [paperExperimentalConfig]) y 0
          ⟨29, by dsimp [paperExperimentalConfig]; omega⟩ = 0 := by
    have := embedBlock_region2 paperExperimentalConfig (lSq := 64)
      (by norm_num [paperExperimentalConfig]) y 0 (m := 4) (by omega) (by decide)
    simpa [paperExperimentalConfig, y] using this
  have hex :
      extractBlock paperWrongKeyConfig (lSq := 64)
          (embedBlock paperExperimentalConfig (lSq := 64) (by norm_num [paperExperimentalConfig])
            y 0) ⟨0, by omega⟩ = 1 := by
    simp only [extractBlock, paperWrongKeyConfig, ↓reduceDIte, div_one]
    change embedBlock paperExperimentalConfig (lSq := 64)
        (by norm_num [paperExperimentalConfig]) y 0
          ⟨31, by dsimp [paperExperimentalConfig]; omega⟩ -
      embedBlock paperExperimentalConfig (lSq := 64)
        (by norm_num [paperExperimentalConfig]) y 0
          ⟨29, by dsimp [paperExperimentalConfig]; omega⟩ = 1
    rw [h1, h2]
    norm_num
  rw [hex]
  exact one_ne_zero

end SecurityAndSensitivity

section FormalizationNotesAndWitnesses

/-- **Formalization Note Counterexample (Necessity of `c ≥ 1` in Algorithms 1 and 2)**:
for `c = 0`, Algorithm 1's first-coefficient rule `y'(p₁) = y(p₁ - 2c) + α * t(1)` overwrites the
reference coordinate `y(p₁)` itself, so Algorithm 2's formula `(y'(p₁) - y'(p₁ - 2c)) / α`
evaluates to `0` regardless of `t(1) ≠ 0`. -/
theorem embed_extract_c_zero_counterexample :
    ∃ (p₁ : ℕ) (α t₁ y_p1 : ℝ),
      0 < p₁ ∧ α ≠ 0 ∧ t₁ ≠ 0 ∧
      let c := 0
      let y'_p1 := y_p1 + α * t₁
      p₁ - 2 * c = p₁ ∧ (y'_p1 - y'_p1) / α ≠ t₁ := by
  refine ⟨32, 1 / 100, 1, 5, by omega, by norm_num, one_ne_zero, rfl, ?_⟩
  norm_num

/-- **Formalization Note Counterexample (Insufficiency of `p₄ < p₁ + p₃` alone, Section 2.1 L259)**:
the inequality `p₄ < p₁ + p₃` stated on line 259 does not by itself imply Algorithm 1's write bound
`p₁ + 2 * p₄ - c ≤ p₁ + p₃` (`2 * p₄ - c ≤ p₃`). -/
theorem paper_p4_bound_insufficient_counterexample :
    ∃ (p₁ p₃ p₄ c : ℕ),
      1 ≤ c ∧ c ≤ p₄ ∧ 2 * c + 1 ≤ p₁ ∧ p₄ < p₁ + p₃ ∧ ¬ (p₁ + 2 * p₄ - c ≤ p₁ + p₃) := by
  exact ⟨32, 50, 40, 6, by omega, by omega, by omega, by omega, by omega⟩

/-- **Unconditional Non-Degenerate Joint Witness**: instantiates the full end-to-end SABMIS block
pipeline at the paper's exact experimental parameters (`b = l = 8`, `p₁ = p₂ = 32`, `p₃ = 1600`,
`p₄ = 32`, `c = 6`, `α = 0.01`, `β = 0.1`, `γ = 1`) with a column-normalized measurement matrix
and nonzero cover and secret blocks, verifying exact blind low-frequency recovery. -/
theorem sabmis_embedding_nonvacuity_witness :
    ∃ (Φ : Matrix (Fin 1600) (Fin 32) ℝ)
      (x z : Matrix (Fin 8) (Fin 8) ℝ),
      IsColNormalized Φ ∧ x ≠ 0 ∧ z ≠ 0 ∧
      ∀ (s'_v : Fin 32 → ℝ) (m : Fin 64), m.val < 6 →
        sabmisExtractCoeffs paperExperimentalConfig (p₂ := 32) (b := 8) (l := 8)
          (by norm_num [paperExperimentalConfig]) Φ
          (sabmisReconstructBlock paperExperimentalConfig (p₂ := 32) (b := 8)
            (by norm_num [paperExperimentalConfig])
            (sabmisModifiedMeasurements paperExperimentalConfig (p₂ := 32) (b := 8) (l := 8)
              (by norm_num [paperExperimentalConfig]) (by norm_num [paperExperimentalConfig])
              Φ x z) s'_v) m =
        zigZagVec (dct2D z) m := by
  let Φ : Matrix (Fin 1600) (Fin 32) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let x : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun _ _ ↦ 128
  let z : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j ↦ (i.val + j.val + 1 : ℝ)
  refine ⟨Φ, x, z, ?_, ?_, ?_, ?_⟩
  · rw [isColNormalized_iff]
    intro j
    have hj : j.val < 1600 := by omega
    calc
      ∑ i : Fin 1600, (Φ i j) ^ 2
          = ∑ i : Fin 1600, if i = ⟨j.val, hj⟩ then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : i.val = j.val
            · have hi : i = ⟨j.val, hj⟩ := Fin.ext h
              simp [Φ, hi]
            · have hi : i ≠ ⟨j.val, hj⟩ := fun heq ↦ h (congrArg Fin.val heq)
              simp [Φ, h, hi]
      _ = 1 := by simp
  · intro hx
    have h00 : x 0 0 = 0 := by simpa using congrFun (congrFun hx 0) 0
    norm_num [x] at h00
  · intro hz
    have h00 : z 0 0 = 0 := by simpa using congrFun (congrFun hz 0) 0
    norm_num [z] at h00
  · intro s'_v m hm
    exact sabmisPipeline_low_freq_exact paperExperimentalConfig (p₂ := 32) (b := 8) (l := 8)
      (by norm_num [paperExperimentalConfig]) (by norm_num [paperExperimentalConfig])
      Φ x z s'_v m hm

end FormalizationNotesAndWitnesses

end Papers.arxiv_2110_11418
