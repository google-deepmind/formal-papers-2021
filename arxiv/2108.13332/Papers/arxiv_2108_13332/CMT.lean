module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarnab Mitra, Lev Tauz, Lara Dolecek,
   "Overcoming Data Availability Attacks in Blockchain Systems: Short Code-Length LDPC Code
   Design for Coded Merkle Tree", arXiv:2108.13332 (v3), https://arxiv.org/abs/2108.13332, DOI:
   https://doi.org/10.1109/TCOMM.2022.3194138. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coded Merkle Tree Construction, Merkle Proofs, and Layer Sampling Matrix

This module formalizes the Coded Merkle Tree (CMT) layer-dimension architecture, modulo
interleaving, Merkle proof structure, ACeD Merkle-proof coverage inequality, and layer sampling
matrices $\mathrm{A}^{(j)}$ from Mitra–Tauz–Dolecek (`arXiv:2108.13332v3`) under standard Lean
axioms:

1. **CMT parameter architecture (`CMTLayout`)**: base-layer length $n_l$, rate $R \in (0, 1)$,
   hash concatenation factor $q \ge 2$, layer count $l \ge 1$, integer expansion factor
   $\mathrm{step} = q R$, and derived per-layer lengths $n_j$, systematic lengths $s_j = R n_j$,
   and parity lengths $p_j = (1 - R) n_j$ (`j : Fin P.layers` corresponds to paper layer
   $L_{j+1}$), together with $q s_j = n_{j+1}$ and cross-layer divisibility.
2. **CMT interleaving and Merkle proofs (`CodedMerkleTree`)**: data and parity proof indices
   `merkleDataIdx`, `merkleParityIdx`, layer positions `merkleDataPos`, `merkleParityPos`, the
   two-symbol layer proof `merkleProofAt`, ancestor path consistency across layers, the `Fin P.q`
   bijection onto parent hash fibers $\{x \mid x \bmod s_j = r\}$, and the concrete
   `CodedMerkleTree` structure enforcing the interleaving concatenation equations.
3. **ACeD Merkle-proof coverage theorem**: for any subset $B$ of base-layer indices, the induced
   Merkle proof symbols at any layer $j$ achieve at least the same coverage fraction
   $|B| / n_l \le |\mathrm{proof}_j(B)| / n_j$.
4. **Layer sampling matrix $\mathrm{A}^{(j)}$ (`CMTLayout.layerSampleMatrix`)**: defines the
   $n_j \times n_l$ incidence matrix mapping base-layer sampling distributions $\mathrm{x}$ to
   layer-$j$ symbol sampling probabilities $\mathrm{A}^{(j)} \mathrm{x}$, proving entry bounds
   in $[0, 1]$, data/parity marginal sums, and probability bounds $0 \le (\mathrm{A}^{(j)}
   \mathrm{x})_k \le 1$.
5. **Concrete instantiations**: parameter records for the three-layer example
   $(16, 1/2, 4, 3)$ and all five parameter sets $(128, 1/2, 4, 4)$, $(208, 1/2, 4, 4)$,
   $(200, 1/2, 4, 3)$, $(200, 2/5, 5, 4)$, and $(200, 4/5, 5, 2)$, together with an explicit
   `CodedMerkleTree` witness for $(16, 1/2, 4, 3)$.

## Main declarations

- `Papers.arxiv_2108_13332.CMTLayout`: valid Coded Merkle Tree parameter record.
- `Papers.arxiv_2108_13332.CMTLayout.layerLen`, `dataLen`, `parityLen`, `baseFactor`:
  per-layer code, data, parity lengths and base-to-layer scaling factor.
- `Papers.arxiv_2108_13332.CMTLayout.merkleDataIdx`, `merkleParityIdx`,
  `merkleDataPos`, `merkleParityPos`, `merkleProofAt`, `childIdx`:
  CMT Merkle proof indices, disjointness, ancestor path consistency, and child-hash bijection.
- `Papers.arxiv_2108_13332.CodedMerkleTree`: concrete Coded Merkle Tree over arbitrary
  `Symbol` and `Digest` types satisfying the parent-layer hash interleaving equations.
- `Papers.arxiv_2108_13332.CMTLayout.aced_merkle_coverage`, `aced_merkle_coverage_layer`,
  `aced_merkle_coverage_real`: ACeD Merkle-proof coverage bounds across CMT layers.
- `Papers.arxiv_2108_13332.CMTLayout.layerSampleMatrix`: layer sampling matrix
  $\mathrm{A}^{(j)}$ with entry, column-sum, and probability-vector bounds.
- `Papers.arxiv_2108_13332.cmtFig2`, `cmtFig2Tree`, `cmtTable2_128`, `cmtTable2_208`,
  `cmtTable2_200_half`, `cmtTable2_200_twoFifths`, `cmtTable2_200_fourFifths`:
  concrete CMT instantiations.

## Source correspondence

- `ms.tex`:
  - Section II-A (and Fig. 2): `CMTLayout`, `layerLen`, `dataLen`,
    `parityLen`, `q_mul_dataLen`, `merkleDataPos`, `merkleParityPos`, `merkleProofAt`, `childIdx`,
    `CodedMerkleTree`, `cmtFig2`, `cmtFig2Tree`.
  - Section IV-A: `layerSampleMatrix`, `layerSampleMatrix_mulVec_mem_Icc`.
  - Appendix (Lemma 4, ACeD coverage bound): `aced_merkle_coverage`,
    `aced_merkle_coverage_real`.
  - Table I: `cmtTable2_128`, `cmtTable2_208`, `cmtTable2_200_half`,
    `cmtTable2_200_twoFifths`, `cmtTable2_200_fourFifths`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2108_13332

/-! ### 1. CMT Parameters and Layer Dimensions -/

/-- Parameters of a Coded Merkle Tree (CMT) with `layers` coded layers `L₁, ..., L_l` (indexed
`0, ..., layers - 1` in `Fin layers`), base-layer blocklength `nBase`, code rate `rate`, hash
concatenation factor `q`, and integer expansion factor `step = q * rate`. -/
structure CMTLayout where
  /-- Base-layer code length `n_l`. -/
  nBase : ℕ
  /-- Systematic LDPC code rate `R`. -/
  rate : ℚ
  /-- Number of child hashes concatenated into one parent systematic symbol. -/
  q : ℕ
  /-- Number of coded layers `l ≥ 1`. -/
  layers : ℕ
  /-- Positivity of the base-layer length. -/
  nBase_pos : 0 < nBase
  /-- Positivity of the code rate. -/
  rate_pos : 0 < rate
  /-- Strict upper bound `R < 1` (nonzero parity redundancy). -/
  rate_lt_one : rate < 1
  /-- At least two child hashes are concatenated per parent data symbol. -/
  q_ge_two : 2 ≤ q
  /-- At least one coded layer is present. -/
  layers_pos : 0 < layers
  /-- Integer layer expansion factor `q * R`. -/
  step : ℕ
  /-- Positivity of the layer expansion factor. -/
  step_pos : 0 < step
  /-- Exact identity `step = q * R`. -/
  step_eq : (step : ℚ) = (q : ℚ) * rate
  /-- Number of systematic symbols `s₁` in the top coded layer `L₁`. -/
  dataTop : ℕ
  /-- Number of parity symbols `p₁` in the top coded layer `L₁`. -/
  parityTop : ℕ
  /-- Positivity of `s₁`. -/
  dataTop_pos : 0 < dataTop
  /-- Positivity of `p₁`. -/
  parityTop_pos : 0 < parityTop
  /-- Top-layer rate identity `R * (s₁ + p₁) = s₁`. -/
  rate_top_eq : rate * ((dataTop + parityTop : ℕ) : ℚ) = (dataTop : ℚ)
  /-- Base-layer length identity `n_l = (s₁ + p₁) * step ^ (l - 1)`. -/
  nBase_eq : nBase = (dataTop + parityTop) * step ^ (layers - 1)

namespace CMTLayout

/-- Total number of coded symbols `n_{j+1}` in layer `j : Fin P.layers`. -/
def layerLen (P : CMTLayout) (j : Fin P.layers) : ℕ :=
  (P.dataTop + P.parityTop) * P.step ^ j.1

/-- Definitional expansion of `CMTLayout.layerLen`. -/
theorem layerLen_def (P : CMTLayout) (j : Fin P.layers) :
    P.layerLen j = (P.dataTop + P.parityTop) * P.step ^ j.1 := by rfl

/-- Number of systematic (data) symbols `s_{j+1}` in layer `j : Fin P.layers`. -/
def dataLen (P : CMTLayout) (j : Fin P.layers) : ℕ :=
  P.dataTop * P.step ^ j.1

/-- Definitional expansion of `CMTLayout.dataLen`. -/
theorem dataLen_def (P : CMTLayout) (j : Fin P.layers) :
    P.dataLen j = P.dataTop * P.step ^ j.1 := by rfl

/-- Number of parity symbols `p_{j+1}` in layer `j : Fin P.layers`. -/
def parityLen (P : CMTLayout) (j : Fin P.layers) : ℕ :=
  P.parityTop * P.step ^ j.1

/-- Definitional expansion of `CMTLayout.parityLen`. -/
theorem parityLen_def (P : CMTLayout) (j : Fin P.layers) :
    P.parityLen j = P.parityTop * P.step ^ j.1 := by rfl

/-- Index of the top coded layer `L₁` (`0 : Fin P.layers`). -/
def topLayer (P : CMTLayout) : Fin P.layers :=
  ⟨0, P.layers_pos⟩

/-- Definitional expansion of `CMTLayout.topLayer`. -/
theorem topLayer_def (P : CMTLayout) :
    P.topLayer = ⟨0, P.layers_pos⟩ := by rfl

/-- Natural-number value of `P.topLayer`. -/
@[simp, grind =] theorem coe_topLayer (P : CMTLayout) :
    (P.topLayer : ℕ) = 0 := by rfl

/-- Index of the base coded layer `L_l` (`layers - 1 : Fin P.layers`). -/
def lastLayer (P : CMTLayout) : Fin P.layers :=
  ⟨P.layers - 1, Nat.sub_lt P.layers_pos Nat.one_pos⟩

/-- Definitional expansion of `CMTLayout.lastLayer`. -/
theorem lastLayer_def (P : CMTLayout) :
    P.lastLayer = ⟨P.layers - 1, Nat.sub_lt P.layers_pos Nat.one_pos⟩ := by rfl

/-- Natural-number value of `P.lastLayer`. -/
@[simp, grind =] theorem coe_lastLayer (P : CMTLayout) :
    (P.lastLayer : ℕ) = P.layers - 1 := by rfl

/-- Scaling factor `K = step ^ (l - 1 - j)` relating `nBase` to `layerLen j`. -/
def baseFactor (P : CMTLayout) (j : Fin P.layers) : ℕ :=
  P.step ^ (P.layers - 1 - j.1)

/-- Definitional expansion of `CMTLayout.baseFactor`. -/
theorem baseFactor_def (P : CMTLayout) (j : Fin P.layers) :
    P.baseFactor j = P.step ^ (P.layers - 1 - j.1) := by rfl

/-- Every CMT layer has positive code length. -/
theorem layerLen_pos (P : CMTLayout) (j : Fin P.layers) : 0 < P.layerLen j := by
  rw [layerLen_def]
  exact Nat.mul_pos (Nat.add_pos_left P.dataTop_pos P.parityTop) (pow_pos P.step_pos _)

/-- Every CMT layer has at least two symbols (in particular `t = n₁ > 1`). -/
theorem two_le_layerLen (P : CMTLayout) (j : Fin P.layers) : 2 ≤ P.layerLen j := by
  rw [layerLen_def]
  have h1 : 2 ≤ P.dataTop + P.parityTop := by
    have := P.dataTop_pos
    have := P.parityTop_pos
    omega
  have h2 : 1 ≤ P.step ^ j.1 := Nat.one_le_pow _ _ P.step_pos
  calc
    2 = 2 * 1 := by ring
    _ ≤ (P.dataTop + P.parityTop) * P.step ^ j.1 := Nat.mul_le_mul h1 h2

/-- Every CMT layer has positive number of systematic symbols. -/
theorem dataLen_pos (P : CMTLayout) (j : Fin P.layers) : 0 < P.dataLen j := by
  rw [dataLen_def]
  exact Nat.mul_pos P.dataTop_pos (pow_pos P.step_pos _)

/-- Every CMT layer has positive number of parity symbols. -/
theorem parityLen_pos (P : CMTLayout) (j : Fin P.layers) : 0 < P.parityLen j := by
  rw [parityLen_def]
  exact Nat.mul_pos P.parityTop_pos (pow_pos P.step_pos _)

/-- Every base-to-layer scaling factor is positive. -/
theorem baseFactor_pos (P : CMTLayout) (j : Fin P.layers) : 0 < P.baseFactor j := by
  rw [baseFactor_def]
  exact pow_pos P.step_pos _

/-- Systematic and parity symbol counts sum to the layer code length. -/
@[simp, grind =] theorem dataLen_add_parityLen (P : CMTLayout) (j : Fin P.layers) :
    P.dataLen j + P.parityLen j = P.layerLen j := by
  rw [dataLen_def, parityLen_def, layerLen_def, Nat.add_mul]

/-- Systematic symbol count is strictly less than the layer code length. -/
theorem dataLen_lt_layerLen (P : CMTLayout) (j : Fin P.layers) :
    P.dataLen j < P.layerLen j := by
  rw [← P.dataLen_add_parityLen j]
  exact Nat.lt_add_of_pos_right (P.parityLen_pos j)

/-- Parity symbol count is strictly less than the layer code length. -/
theorem parityLen_lt_layerLen (P : CMTLayout) (j : Fin P.layers) :
    P.parityLen j < P.layerLen j := by
  rw [← P.dataLen_add_parityLen j]
  exact Nat.lt_add_of_pos_left (P.dataLen_pos j)

/-- Top-layer total length equals `dataTop + parityTop`. -/
@[simp, grind =] theorem layerLen_top (P : CMTLayout) :
    P.layerLen P.topLayer = P.dataTop + P.parityTop := by
  rw [layerLen_def, coe_topLayer, pow_zero, Nat.mul_one]

/-- Top-layer systematic symbol count equals `dataTop`. -/
@[simp, grind =] theorem dataLen_top (P : CMTLayout) :
    P.dataLen P.topLayer = P.dataTop := by
  rw [dataLen_def, coe_topLayer, pow_zero, Nat.mul_one]

/-- Top-layer parity symbol count equals `parityTop`. -/
@[simp, grind =] theorem parityLen_top (P : CMTLayout) :
    P.parityLen P.topLayer = P.parityTop := by
  rw [parityLen_def, coe_topLayer, pow_zero, Nat.mul_one]

/-- Base-layer code length equals `nBase`. -/
@[simp, grind =] theorem layerLen_last (P : CMTLayout) :
    P.layerLen P.lastLayer = P.nBase := by
  rw [layerLen_def, coe_lastLayer, P.nBase_eq]

/-- Any layer index with `j.1 + 1 = P.layers` has `layerLen j = nBase`. -/
theorem layerLen_of_succ_eq (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 = P.layers) :
    P.layerLen j = P.nBase := by
  have hj_last : j = P.lastLayer := Fin.ext (by simp only [coe_lastLayer]; omega)
  rw [hj_last, layerLen_last]

/-- Rational identity `s_j = R * n_j` at every CMT layer. -/
theorem dataLen_rat (P : CMTLayout) (j : Fin P.layers) :
    (P.dataLen j : ℚ) = P.rate * (P.layerLen j : ℚ) := by
  have htop : P.rate * ((P.dataTop : ℚ) + (P.parityTop : ℚ)) = (P.dataTop : ℚ) := by
    simpa using P.rate_top_eq
  rw [dataLen_def, layerLen_def]
  push_cast
  rw [← mul_assoc, htop]

/-- Rational identity `p_j = (1 - R) * n_j` at every CMT layer. -/
theorem parityLen_rat (P : CMTLayout) (j : Fin P.layers) :
    (P.parityLen j : ℚ) = (1 - P.rate) * (P.layerLen j : ℚ) := by
  have hsum : (P.dataLen j : ℚ) + (P.parityLen j : ℚ) = (P.layerLen j : ℚ) := by
    exact_mod_cast P.dataLen_add_parityLen j
  rw [P.dataLen_rat j] at hsum
  linarith

/-- Strict bound `step < q`, derived from `step = q * rate` and `rate < 1`. -/
theorem step_lt_q (P : CMTLayout) : P.step < P.q := by
  have hq_pos : (0 : ℚ) < (P.q : ℚ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) P.q_ge_two
  have hlt : (P.step : ℚ) < (P.q : ℚ) := by
    rw [P.step_eq]
    nlinarith [P.rate_lt_one]
  exact_mod_cast hlt

/-- Top-layer relation `q * dataTop = step * (dataTop + parityTop)`. -/
theorem q_mul_dataTop_eq_step_mul_top (P : CMTLayout) :
    P.q * P.dataTop = P.step * (P.dataTop + P.parityTop) := by
  have htop : P.rate * ((P.dataTop : ℚ) + (P.parityTop : ℚ)) = (P.dataTop : ℚ) := by
    simpa using P.rate_top_eq
  have hq : ((P.q * P.dataTop : ℕ) : ℚ) = ((P.step * (P.dataTop + P.parityTop) : ℕ) : ℚ) := by
    push_cast
    rw [P.step_eq]
    conv_lhs => rw [← htop]
    ring
  exact_mod_cast hq

/-- Relation `step * parityTop = (q - step) * dataTop`, derived from
`q * dataTop = step * (dataTop + parityTop)`. -/
theorem step_mul_parityTop_eq (P : CMTLayout) :
    P.step * P.parityTop = (P.q - P.step) * P.dataTop := by
  have hq := P.q_mul_dataTop_eq_step_mul_top
  have hlt : P.step ≤ P.q := le_of_lt P.step_lt_q
  zify [hlt]
  zify at hq
  linarith

/-- Interleaving count identity: `q` hashes of layer `j+1` per data symbol of layer `j` gives
`q * dataLen j = layerLen (j + 1)`. -/
theorem q_mul_dataLen (P : CMTLayout) (j : Fin P.layers) (hj : j.1 + 1 < P.layers) :
    P.q * P.dataLen j = P.layerLen ⟨j.1 + 1, hj⟩ := by
  rw [dataLen_def, layerLen_def]
  calc
    P.q * (P.dataTop * P.step ^ j.1) = (P.q * P.dataTop) * P.step ^ j.1 := by ring
    _ = (P.step * (P.dataTop + P.parityTop)) * P.step ^ j.1 := by
      rw [P.q_mul_dataTop_eq_step_mul_top]
    _ = (P.dataTop + P.parityTop) * (P.step ^ j.1 * P.step) := by ring
    _ = (P.dataTop + P.parityTop) * P.step ^ (j.1 + 1) := by rw [pow_succ]

/-- Base-layer factorization `nBase = baseFactor j * layerLen j`. -/
theorem nBase_eq_baseFactor_mul_layerLen (P : CMTLayout) (j : Fin P.layers) :
    P.nBase = P.baseFactor j * P.layerLen j := by
  rw [P.nBase_eq, baseFactor_def, layerLen_def]
  have hle : j.1 ≤ P.layers - 1 := Nat.le_pred_of_lt j.2
  have hexp : P.layers - 1 - j.1 + j.1 = P.layers - 1 := Nat.sub_add_cancel hle
  calc
    (P.dataTop + P.parityTop) * P.step ^ (P.layers - 1)
        = (P.dataTop + P.parityTop) * P.step ^ (P.layers - 1 - j.1 + j.1) := by rw [hexp]
    _ = (P.dataTop + P.parityTop) * (P.step ^ (P.layers - 1 - j.1) * P.step ^ j.1) := by
      rw [pow_add]
    _ = P.step ^ (P.layers - 1 - j.1) * ((P.dataTop + P.parityTop) * P.step ^ j.1) := by ring

/-- Base-layer decomposition `nBase = K * parityLen j + K * dataLen j`. -/
theorem nBase_eq_baseFactor_mul_parity_add_data (P : CMTLayout) (j : Fin P.layers) :
    P.nBase = P.baseFactor j * P.parityLen j + P.baseFactor j * P.dataLen j := by
  rw [P.nBase_eq_baseFactor_mul_layerLen j, ← P.dataLen_add_parityLen j]
  ring

/-- Systematic lengths divide downward across layers (`s_{j₁+1} ∣ s_{j₂+1}` for `j₁ ≤ j₂`). -/
theorem dataLen_dvd_of_le (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ ≤ j₂) :
    P.dataLen j₁ ∣ P.dataLen j₂ := by
  rw [dataLen_def, dataLen_def]
  have hexp : j₂.1 = j₁.1 + (j₂.1 - j₁.1) := (Nat.add_sub_of_le h).symm
  refine ⟨P.step ^ (j₂.1 - j₁.1), ?_⟩
  conv_lhs => rw [hexp, pow_add]
  ring

/-- Parity lengths divide downward across layers (`p_{j₁+1} ∣ p_{j₂+1}` for `j₁ ≤ j₂`). -/
theorem parityLen_dvd_of_le (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ ≤ j₂) :
    P.parityLen j₁ ∣ P.parityLen j₂ := by
  rw [parityLen_def, parityLen_def]
  have hexp : j₂.1 = j₁.1 + (j₂.1 - j₁.1) := (Nat.add_sub_of_le h).symm
  refine ⟨P.step ^ (j₂.1 - j₁.1), ?_⟩
  conv_lhs => rw [hexp, pow_add]
  ring

/-- Total layer lengths divide downward across layers (`n_{j₁+1} ∣ n_{j₂+1}` for `j₁ ≤ j₂`). -/
theorem layerLen_dvd_of_le (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ ≤ j₂) :
    P.layerLen j₁ ∣ P.layerLen j₂ := by
  rw [layerLen_def, layerLen_def]
  have hexp : j₂.1 = j₁.1 + (j₂.1 - j₁.1) := (Nat.add_sub_of_le h).symm
  refine ⟨P.step ^ (j₂.1 - j₁.1), ?_⟩
  conv_lhs => rw [hexp, pow_add]
  ring

/-- Strict-ancestor divisibility `s_{j₁+1} ∣ p_{j₂+1}` whenever `j₁ < j₂`: this guarantees that
even the parity symbol in layer `j₂` of a Merkle proof hashes into the corresponding data symbol
at every higher layer `j₁`. -/
theorem dataLen_dvd_parityLen_of_lt (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ < j₂) :
    P.dataLen j₁ ∣ P.parityLen j₂ := by
  rw [dataLen_def, parityLen_def]
  have h1 : j₁.1 + 1 ≤ j₂.1 := h
  have hexp : j₂.1 = j₁.1 + 1 + (j₂.1 - (j₁.1 + 1)) := (Nat.add_sub_of_le h1).symm
  refine ⟨(P.q - P.step) * P.step ^ (j₂.1 - (j₁.1 + 1)), ?_⟩
  conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
  calc
    P.parityTop * (P.step ^ j₁.1 * P.step * P.step ^ (j₂.1 - (j₁.1 + 1)))
        = (P.step * P.parityTop) * P.step ^ j₁.1 * P.step ^ (j₂.1 - (j₁.1 + 1)) := by ring
    _ = ((P.q - P.step) * P.dataTop) * P.step ^ j₁.1 * P.step ^ (j₂.1 - (j₁.1 + 1)) := by
      rw [P.step_mul_parityTop_eq]
    _ = P.dataTop * P.step ^ j₁.1 * ((P.q - P.step) * P.step ^ (j₂.1 - (j₁.1 + 1))) := by ring

/-! ### 2. CMT Interleaving, Merkle Proofs, and CodedMerkleTree -/

/-- Index `i % s_j` of the systematic symbol at layer `j` in the Merkle proof of base-layer
symbol `i`. -/
def merkleDataIdx (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    Fin (P.dataLen j) :=
  ⟨i.1 % P.dataLen j, Nat.mod_lt _ (P.dataLen_pos j)⟩

/-- Definitional expansion of `CMTLayout.merkleDataIdx`. -/
theorem merkleDataIdx_def (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    P.merkleDataIdx j i = ⟨i.1 % P.dataLen j, Nat.mod_lt _ (P.dataLen_pos j)⟩ := by rfl

/-- Natural-number value of `P.merkleDataIdx j i`. -/
@[simp, grind =] theorem coe_merkleDataIdx (P : CMTLayout) (j : Fin P.layers)
    (i : Fin P.nBase) : (P.merkleDataIdx j i : ℕ) = i.1 % P.dataLen j := by rfl

/-- Parity offset `i % p_j` of the parity symbol at layer `j` in the Merkle proof of base-layer
symbol `i`. -/
def merkleParityIdx (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    Fin (P.parityLen j) :=
  ⟨i.1 % P.parityLen j, Nat.mod_lt _ (P.parityLen_pos j)⟩

/-- Definitional expansion of `CMTLayout.merkleParityIdx`. -/
theorem merkleParityIdx_def (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    P.merkleParityIdx j i = ⟨i.1 % P.parityLen j, Nat.mod_lt _ (P.parityLen_pos j)⟩ := by rfl

/-- Natural-number value of `P.merkleParityIdx j i`. -/
@[simp, grind =] theorem coe_merkleParityIdx (P : CMTLayout) (j : Fin P.layers)
    (i : Fin P.nBase) : (P.merkleParityIdx j i : ℕ) = i.1 % P.parityLen j := by rfl

/-- Position `i % s_j` inside the full code block `Fin (P.layerLen j)` of the data symbol
for base-layer index `i`. -/
def merkleDataPos (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    Fin (P.layerLen j) :=
  ⟨i.1 % P.dataLen j, Nat.lt_trans (Nat.mod_lt _ (P.dataLen_pos j)) (P.dataLen_lt_layerLen j)⟩

/-- Definitional expansion of `CMTLayout.merkleDataPos`. -/
theorem merkleDataPos_def (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    P.merkleDataPos j i =
      ⟨i.1 % P.dataLen j,
        Nat.lt_trans (Nat.mod_lt _ (P.dataLen_pos j)) (P.dataLen_lt_layerLen j)⟩ := by rfl

/-- Natural-number value of `P.merkleDataPos j i`. -/
@[simp, grind =] theorem coe_merkleDataPos (P : CMTLayout) (j : Fin P.layers)
    (i : Fin P.nBase) : (P.merkleDataPos j i : ℕ) = i.1 % P.dataLen j := by rfl

/-- The data Merkle-proof position is strictly below `P.dataLen j`. -/
theorem merkleDataPos_lt_dataLen (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    (P.merkleDataPos j i : ℕ) < P.dataLen j :=
  Nat.mod_lt _ (P.dataLen_pos j)

/-- Position `s_j + (i % p_j)` inside `Fin (P.layerLen j)` of the parity symbol for base-layer
index `i`. -/
def merkleParityPos (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    Fin (P.layerLen j) :=
  ⟨P.dataLen j + i.1 % P.parityLen j, by
    rw [← P.dataLen_add_parityLen j]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (P.parityLen_pos j)) _⟩

/-- Definitional expansion of `CMTLayout.merkleParityPos`. -/
theorem merkleParityPos_def (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    P.merkleParityPos j i =
      ⟨P.dataLen j + i.1 % P.parityLen j, by
        rw [← P.dataLen_add_parityLen j]
        exact Nat.add_lt_add_left (Nat.mod_lt _ (P.parityLen_pos j)) _⟩ := by rfl

/-- Natural-number value of `P.merkleParityPos j i`. -/
@[simp, grind =] theorem coe_merkleParityPos (P : CMTLayout) (j : Fin P.layers)
    (i : Fin P.nBase) : (P.merkleParityPos j i : ℕ) = P.dataLen j + i.1 % P.parityLen j := by
  rfl

/-- The parity Merkle-proof position is at least `P.dataLen j`. -/
theorem dataLen_le_merkleParityPos (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    P.dataLen j ≤ (P.merkleParityPos j i : ℕ) :=
  Nat.le_add_right _ _

/-- Data and parity positions in layer `j` are always distinct (even for different base-layer
indices `i₁` and `i₂`). -/
theorem merkleDataPos_ne_merkleParityPos (P : CMTLayout) (j : Fin P.layers)
    (i₁ i₂ : Fin P.nBase) : P.merkleDataPos j i₁ ≠ P.merkleParityPos j i₂ := by
  intro h
  have hval : (P.merkleDataPos j i₁ : ℕ) = (P.merkleParityPos j i₂ : ℕ) :=
    congrArg Fin.val h
  have hlt := P.merkleDataPos_lt_dataLen j i₁
  have hle := P.dataLen_le_merkleParityPos j i₂
  omega

/-- The two-element set `{merkleDataPos j i, merkleParityPos j i}` of symbols at layer `j`
forming the layer-`j` slice of the Merkle proof of base-layer symbol `i`. -/
def merkleProofAt (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    Finset (Fin (P.layerLen j)) :=
  {P.merkleDataPos j i, P.merkleParityPos j i}

/-- Definitional expansion of `CMTLayout.merkleProofAt`. -/
theorem merkleProofAt_def (P : CMTLayout) (j : Fin P.layers) (i : Fin P.nBase) :
    P.merkleProofAt j i = {P.merkleDataPos j i, P.merkleParityPos j i} := by rfl

/-- Membership characterization for `CMTLayout.merkleProofAt`. -/
@[simp, grind =] theorem mem_merkleProofAt (P : CMTLayout) (j : Fin P.layers)
    (i : Fin P.nBase) (x : Fin (P.layerLen j)) :
    x ∈ P.merkleProofAt j i ↔ x = P.merkleDataPos j i ∨ x = P.merkleParityPos j i := by
  rw [merkleProofAt_def, Finset.mem_insert, Finset.mem_singleton]

/-- Every layer slice of a Merkle proof consists of exactly two distinct symbols. -/
@[simp, grind =] theorem card_merkleProofAt (P : CMTLayout) (j : Fin P.layers)
    (i : Fin P.nBase) : (P.merkleProofAt j i).card = 2 := by
  rw [merkleProofAt_def, Finset.card_pair (P.merkleDataPos_ne_merkleParityPos j i i)]

/-- Ancestor path consistency for data indices across layers `j₁ ≤ j₂`. -/
theorem merkleDataIdx_mod_eq (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ ≤ j₂)
    (i : Fin P.nBase) : (i.1 % P.dataLen j₂) % P.dataLen j₁ = i.1 % P.dataLen j₁ :=
  Nat.mod_mod_of_dvd _ (P.dataLen_dvd_of_le h)

/-- Ancestor path consistency for data positions across layers `j₁ ≤ j₂`. -/
theorem merkleDataPos_mod_eq (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ ≤ j₂)
    (i : Fin P.nBase) :
    (P.merkleDataPos j₂ i : ℕ) % P.dataLen j₁ = (P.merkleDataPos j₁ i : ℕ) := by
  simpa using P.merkleDataIdx_mod_eq h i

/-- Ancestor path consistency for parity positions when `j₁ < j₂`: the layer-`j₂` parity proof
symbol also maps into `merkleDataIdx j₁ i` at higher layer `j₁`. -/
theorem merkleParityPos_mod_eq (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ < j₂)
    (i : Fin P.nBase) :
    (P.merkleParityPos j₂ i : ℕ) % P.dataLen j₁ = (P.merkleDataPos j₁ i : ℕ) := by
  have hdvd_s : P.dataLen j₁ ∣ P.dataLen j₂ := P.dataLen_dvd_of_le (le_of_lt h)
  have hdvd_p : P.dataLen j₁ ∣ P.parityLen j₂ := P.dataLen_dvd_parityLen_of_lt h
  simp only [coe_merkleParityPos, coe_merkleDataPos]
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd_s, zero_add, Nat.mod_mod]
  exact Nat.mod_mod_of_dvd _ hdvd_p

/-- Ancestor path consistency for parity indices across layers `j₁ ≤ j₂`. -/
theorem merkleParityIdx_mod_eq (P : CMTLayout) {j₁ j₂ : Fin P.layers} (h : j₁ ≤ j₂)
    (i : Fin P.nBase) : (i.1 % P.parityLen j₂) % P.parityLen j₁ = i.1 % P.parityLen j₁ :=
  Nat.mod_mod_of_dvd _ (P.parityLen_dvd_of_le h)

/-- The `k`-th child index `r + k * s_j` in layer `j + 1` whose hash is placed in the `k`-th
slot of parent data symbol `r` in layer `j`. -/
def childIdx (P : CMTLayout) (j : Fin P.layers) (hj : j.1 + 1 < P.layers)
    (r : Fin (P.dataLen j)) (k : Fin P.q) : Fin (P.layerLen ⟨j.1 + 1, hj⟩) :=
  ⟨r.1 + k.1 * P.dataLen j, by
    rw [← P.q_mul_dataLen j hj]
    have h1 : r.1 + k.1 * P.dataLen j < (k.1 + 1) * P.dataLen j := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm r.1]
      exact Nat.add_lt_add_left r.2 _
    have h2 : (k.1 + 1) * P.dataLen j ≤ P.q * P.dataLen j :=
      Nat.mul_le_mul_right _ k.2
    exact lt_of_lt_of_le h1 h2⟩

/-- Definitional expansion of `CMTLayout.childIdx`. -/
theorem childIdx_def (P : CMTLayout) (j : Fin P.layers) (hj : j.1 + 1 < P.layers)
    (r : Fin (P.dataLen j)) (k : Fin P.q) :
    P.childIdx j hj r k = ⟨r.1 + k.1 * P.dataLen j, by
      rw [← P.q_mul_dataLen j hj]
      have h1 : r.1 + k.1 * P.dataLen j < (k.1 + 1) * P.dataLen j := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm r.1]
        exact Nat.add_lt_add_left r.2 _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ k.2)⟩ := by rfl

/-- Natural-number value of `P.childIdx j hj r k`. -/
@[simp, grind =] theorem coe_childIdx (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j)) (k : Fin P.q) :
    (P.childIdx j hj r k : ℕ) = r.1 + k.1 * P.dataLen j := by rfl

/-- Every child index `P.childIdx j hj r k` reduces to `r` modulo `P.dataLen j`. -/
theorem childIdx_mod_dataLen (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j)) (k : Fin P.q) :
    (P.childIdx j hj r k : ℕ) % P.dataLen j = r.1 := by
  rw [coe_childIdx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]

/-- Injectivity of `k ↦ P.childIdx j hj r k` on `Fin P.q`. -/
theorem childIdx_injective (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j)) :
    Function.Injective (P.childIdx j hj r) := by
  intro k₁ k₂ hk
  have hval : (P.childIdx j hj r k₁ : ℕ) = (P.childIdx j hj r k₂ : ℕ) :=
    congrArg Fin.val hk
  simp only [coe_childIdx] at hval
  have hdiv : (r.1 + k₁.1 * P.dataLen j) / P.dataLen j =
      (r.1 + k₂.1 * P.dataLen j) / P.dataLen j := congrArg (· / P.dataLen j) hval
  simp only [Nat.add_mul_div_right _ _ (P.dataLen_pos j), Nat.div_eq_of_lt r.2, zero_add] at hdiv
  exact Fin.ext hdiv

/-- Bijection between `Fin P.q` and the fiber `{x : Fin (P.layerLen (j+1)) // x % s_j = r}`
under `P.childIdx j hj r`. -/
def childIdxEquiv (P : CMTLayout) (j : Fin P.layers) (hj : j.1 + 1 < P.layers)
    (r : Fin (P.dataLen j)) :
    Fin P.q ≃ {x : Fin (P.layerLen ⟨j.1 + 1, hj⟩) // x.1 % P.dataLen j = r.1} where
  toFun k := ⟨P.childIdx j hj r k, P.childIdx_mod_dataLen j hj r k⟩
  invFun x := ⟨x.1.1 / P.dataLen j, by
    have hx : x.1.1 < P.dataLen j * P.q := by
      rw [Nat.mul_comm, P.q_mul_dataLen j hj]
      exact x.1.2
    exact Nat.div_lt_of_lt_mul hx⟩
  left_inv k := by
    ext
    simp only [coe_childIdx]
    rw [Nat.add_mul_div_right _ _ (P.dataLen_pos j), Nat.div_eq_of_lt r.2, zero_add]
  right_inv x := by
    ext
    simp only [coe_childIdx]
    have hmod : x.1.1 % P.dataLen j = r.1 := x.2
    calc
      r.1 + x.1.1 / P.dataLen j * P.dataLen j
          = x.1.1 % P.dataLen j + x.1.1 / P.dataLen j * P.dataLen j := by rw [hmod]
      _ = x.1.1 := by rw [Nat.mul_comm (x.1.1 / P.dataLen j), Nat.mod_add_div]

/-- Forward evaluation of `CMTLayout.childIdxEquiv`. -/
@[simp, grind =] theorem coe_childIdxEquiv (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j)) (k : Fin P.q) :
    ((P.childIdxEquiv j hj r k : Fin (P.layerLen ⟨j.1 + 1, hj⟩))) = P.childIdx j hj r k := by
  rfl

/-- Inverse evaluation of `CMTLayout.childIdxEquiv`. -/
@[simp, grind =] theorem coe_childIdxEquiv_symm (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j))
    (x : {x : Fin (P.layerLen ⟨j.1 + 1, hj⟩) // x.1 % P.dataLen j = r.1}) :
    (((P.childIdxEquiv j hj r).symm x : Fin P.q) : ℕ) = x.1.1 / P.dataLen j := by rfl

/-- Set-theoretic image characterization: `P.childIdx j hj r` maps `Finset.univ` bijectively onto
`{x : Fin (P.layerLen (j+1)) | x.1 % P.dataLen j = r.1}`. -/
theorem image_childIdx_eq_filter (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j)) :
    (Finset.univ : Finset (Fin P.q)).image (P.childIdx j hj r) =
      Finset.univ.filter (fun x : Fin (P.layerLen ⟨j.1 + 1, hj⟩) ↦
        x.1 % P.dataLen j = r.1) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨k, rfl⟩
    exact P.childIdx_mod_dataLen j hj r k
  · intro hx
    refine ⟨(P.childIdxEquiv j hj r).symm ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val ((P.childIdxEquiv j hj r).apply_symm_apply ⟨x, hx⟩)

/-- Any index `x` at layer `j + 1` whose index satisfies `x % s_j = r` appears as a child slot
`P.childIdx j hj r k` for some `k : Fin P.q`. -/
theorem exists_childIdx_of_mod_eq (P : CMTLayout) (j : Fin P.layers) (hj : j.1 + 1 < P.layers)
    (r : Fin (P.dataLen j)) {x : Fin (P.layerLen ⟨j.1 + 1, hj⟩)}
    (hx : x.1 % P.dataLen j = r.1) :
    ∃ k : Fin P.q, P.childIdx j hj r k = x :=
  ⟨(P.childIdxEquiv j hj r).symm ⟨x, hx⟩,
    congrArg Subtype.val ((P.childIdxEquiv j hj r).apply_symm_apply ⟨x, hx⟩)⟩

/-- Merkle path containment for the data proof symbol at layer `j + 1` inside layer `j`. -/
theorem merkleDataPos_in_parent_fiber (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (i : Fin P.nBase) :
    ∃ k : Fin P.q,
      P.childIdx j hj (P.merkleDataIdx j i) k = P.merkleDataPos ⟨j.1 + 1, hj⟩ i := by
  have hmod :
      (P.merkleDataPos ⟨j.1 + 1, hj⟩ i : ℕ) % P.dataLen j = (P.merkleDataIdx j i : ℕ) := by
    simpa using P.merkleDataPos_mod_eq (j₁ := j) (j₂ := ⟨j.1 + 1, hj⟩) (Nat.le_succ j.1) i
  exact P.exists_childIdx_of_mod_eq j hj (P.merkleDataIdx j i) hmod

/-- Merkle path containment for the parity proof symbol at layer `j + 1` inside the data proof
symbol at layer `j`. -/
theorem merkleParityPos_in_parent_fiber (P : CMTLayout) (j : Fin P.layers)
    (hj : j.1 + 1 < P.layers) (i : Fin P.nBase) :
    ∃ k : Fin P.q,
      P.childIdx j hj (P.merkleDataIdx j i) k = P.merkleParityPos ⟨j.1 + 1, hj⟩ i := by
  have hmod :
      (P.merkleParityPos ⟨j.1 + 1, hj⟩ i : ℕ) % P.dataLen j = (P.merkleDataIdx j i : ℕ) := by
    simpa using P.merkleParityPos_mod_eq (j₁ := j) (j₂ := ⟨j.1 + 1, hj⟩) (Nat.lt_succ_self j.1) i
  exact P.exists_childIdx_of_mod_eq j hj (P.merkleDataIdx j i) hmod

end CMTLayout

/-- A Coded Merkle Tree (CMT) over parameter record `P` with symbol alphabet `Symbol` and hash
digest type `Digest`, storing the hash function, `q`-ary concatenation map, and per-layer symbol
assignments satisfying the CMT modulo-interleaving parent-hash equations. -/
structure CodedMerkleTree (P : CMTLayout) (Symbol Digest : Type*) where
  /-- Cryptographic hash function applied to coded symbols. -/
  hash : Symbol → Digest
  /-- String concatenation map combining `q` child digests into one parent systematic symbol. -/
  concat : (Fin P.q → Digest) → Symbol
  /-- Coded symbol `N_{j+1}[i]` at layer `j` and position `i`. -/
  symbol : ∀ j : Fin P.layers, Fin (P.layerLen j) → Symbol
  /-- CMT interleaving equation: `D_{j}[r]` concatenates `{Hash(N_{j+1}[x]) | x % s_j = r}`. -/
  interleave_eq : ∀ (j : Fin P.layers) (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j)),
    symbol j ⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩ =
      concat (fun k ↦ hash (symbol ⟨j.1 + 1, hj⟩ (P.childIdx j hj r k)))

namespace CodedMerkleTree

/-- The CMT root `L₀`, consisting of the `t = n₁` hashes of the top coded layer `L₁`. -/
def root {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) : Fin (P.layerLen P.topLayer) → Digest :=
  fun i ↦ T.hash (T.symbol P.topLayer i)

/-- Definitional expansion of `CodedMerkleTree.root`. -/
theorem root_def {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) :
    T.root = fun i ↦ T.hash (T.symbol P.topLayer i) := by rfl

/-- Evaluation of `CodedMerkleTree.root` at a top-layer index. -/
@[simp, grind =] theorem root_apply {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) (i : Fin (P.layerLen P.topLayer)) :
    T.root i = T.hash (T.symbol P.topLayer i) := by rfl

/-- Systematic symbol `D_{j+1}[r]` at layer `j`. -/
def dataSymbol {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) (j : Fin P.layers) (r : Fin (P.dataLen j)) : Symbol :=
  T.symbol j ⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩

/-- Definitional expansion of `CodedMerkleTree.dataSymbol`. -/
theorem dataSymbol_def {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) (j : Fin P.layers) (r : Fin (P.dataLen j)) :
    T.dataSymbol j r = T.symbol j ⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩ := by rfl

/-- Parity symbol `P_{j+1}[s_j + s]` at layer `j`. -/
def paritySymbol {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) (j : Fin P.layers)
    (s : Fin (P.parityLen j)) : Symbol :=
  T.symbol j ⟨P.dataLen j + s.1, by
    rw [← P.dataLen_add_parityLen j]
    exact Nat.add_lt_add_left s.2 _⟩

/-- Definitional expansion of `CodedMerkleTree.paritySymbol`. -/
theorem paritySymbol_def {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) (j : Fin P.layers) (s : Fin (P.parityLen j)) :
    T.paritySymbol j s = T.symbol j ⟨P.dataLen j + s.1, by
      rw [← P.dataLen_add_parityLen j]
      exact Nat.add_lt_add_left s.2 _⟩ := by rfl

/-- Every systematic symbol `D_{j+1}[r]` equals the concatenation of the `q` child hashes in its
modulo fiber. -/
theorem dataSymbol_eq_concat {P : CMTLayout} {Symbol Digest : Type*}
    (T : CodedMerkleTree P Symbol Digest) (j : Fin P.layers) (hj : j.1 + 1 < P.layers)
    (r : Fin (P.dataLen j)) :
    T.dataSymbol j r =
      T.concat (fun k ↦ T.hash (T.symbol ⟨j.1 + 1, hj⟩ (P.childIdx j hj r k))) :=
  T.interleave_eq j hj r

/-- Set-based hash image identity: the `q` hashes concatenated in `D_{j+1}[r]` are precisely the
hashes of all symbols `N_{j+2}[x]` with `x % s_{j+1} = r`. -/
theorem image_childHash_eq_filter {P : CMTLayout} {Symbol Digest : Type*}
    [DecidableEq Digest] (T : CodedMerkleTree P Symbol Digest)
    (j : Fin P.layers) (hj : j.1 + 1 < P.layers) (r : Fin (P.dataLen j)) :
    (Finset.univ : Finset (Fin P.q)).image
        (fun k ↦ T.hash (T.symbol ⟨j.1 + 1, hj⟩ (P.childIdx j hj r k))) =
      (Finset.univ.filter fun x : Fin (P.layerLen ⟨j.1 + 1, hj⟩) ↦
        x.1 % P.dataLen j = r.1).image
        (fun x ↦ T.hash (T.symbol ⟨j.1 + 1, hj⟩ x)) := by
  rw [← P.image_childIdx_eq_filter j hj r, Finset.image_image]
  rfl

end CodedMerkleTree

/-! ### 3. ACeD Merkle-Proof Coverage Theorem -/

namespace CMTLayout

/-- Image of a base-layer index subset `B` under the layer-`j` data Merkle-proof index map. -/
def merkleDataImage (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    Finset (Fin (P.dataLen j)) :=
  B.image (P.merkleDataIdx j)

/-- Definitional expansion of `CMTLayout.merkleDataImage`. -/
theorem merkleDataImage_def (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    P.merkleDataImage j B = B.image (P.merkleDataIdx j) := by rfl

/-- Membership characterization for `CMTLayout.merkleDataImage`. -/
@[simp, grind =] theorem mem_merkleDataImage (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) (r : Fin (P.dataLen j)) :
    r ∈ P.merkleDataImage j B ↔ ∃ i ∈ B, P.merkleDataIdx j i = r := by
  rw [merkleDataImage_def, Finset.mem_image]

/-- Image of a base-layer index subset `B` under the layer-`j` parity Merkle-proof index map. -/
def merkleParityImage (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    Finset (Fin (P.parityLen j)) :=
  B.image (P.merkleParityIdx j)

/-- Definitional expansion of `CMTLayout.merkleParityImage`. -/
theorem merkleParityImage_def (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    P.merkleParityImage j B = B.image (P.merkleParityIdx j) := by rfl

/-- Membership characterization for `CMTLayout.merkleParityImage`. -/
@[simp, grind =] theorem mem_merkleParityImage (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) (s : Fin (P.parityLen j)) :
    s ∈ P.merkleParityImage j B ↔ ∃ i ∈ B, P.merkleParityIdx j i = s := by
  rw [merkleParityImage_def, Finset.mem_image]

/-- Set of all symbols in layer `j` covered by the Merkle proofs of base-layer subset `B`. -/
def merkleLayerImage (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    Finset (Fin (P.layerLen j)) :=
  B.biUnion (P.merkleProofAt j)

/-- Definitional expansion of `CMTLayout.merkleLayerImage`. -/
theorem merkleLayerImage_def (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    P.merkleLayerImage j B = B.biUnion (P.merkleProofAt j) := by rfl

/-- Membership characterization for `CMTLayout.merkleLayerImage`. -/
@[simp, grind =] theorem mem_merkleLayerImage (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) (k : Fin (P.layerLen j)) :
    k ∈ P.merkleLayerImage j B ↔
      ∃ i ∈ B, k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i := by
  rw [merkleLayerImage_def, Finset.mem_biUnion]
  simp only [mem_merkleProofAt]

private def dataEmbed (P : CMTLayout) (j : Fin P.layers) :
    Fin (P.dataLen j) ↪ Fin (P.layerLen j) where
  toFun r := ⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩
  inj' r₁ r₂ h := Fin.ext (by simpa using congrArg Fin.val h)

private def parityEmbed (P : CMTLayout) (j : Fin P.layers) :
    Fin (P.parityLen j) ↪ Fin (P.layerLen j) where
  toFun s := ⟨P.dataLen j + s.1, by
    rw [← P.dataLen_add_parityLen j]
    exact Nat.add_lt_add_left s.2 _⟩
  inj' s₁ s₂ h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega)

private theorem merkleLayerImage_eq_map_union (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) :
    P.merkleLayerImage j B =
      (P.merkleDataImage j B).map (P.dataEmbed j) ∪
        (P.merkleParityImage j B).map (P.parityEmbed j) := by
  ext k
  rw [mem_merkleLayerImage, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    · left
      exact ⟨P.merkleDataIdx j i, (mem_merkleDataImage P j B _).2 ⟨i, hi, rfl⟩, rfl⟩
    · right
      exact ⟨P.merkleParityIdx j i, (mem_merkleParityImage P j B _).2 ⟨i, hi, rfl⟩, rfl⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases (mem_merkleDataImage P j B r).1 hr with ⟨i, hi, rfl⟩
      exact ⟨i, hi, Or.inl rfl⟩
    · rcases (mem_merkleParityImage P j B s).1 hs with ⟨i, hi, rfl⟩
      exact ⟨i, hi, Or.inr rfl⟩

/-- Exact cardinality decomposition of the layer-`j` Merkle-proof coverage set. -/
theorem card_merkleLayerImage (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    (P.merkleLayerImage j B).card =
      (P.merkleDataImage j B).card + (P.merkleParityImage j B).card := by
  rw [P.merkleLayerImage_eq_map_union j B]
  have hdisj :
      Disjoint ((P.merkleDataImage j B).map (P.dataEmbed j))
        ((P.merkleParityImage j B).map (P.parityEmbed j)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_map] at hk1 hk2
    rcases hk1 with ⟨r, _, rfl⟩
    rcases hk2 with ⟨s, _, hs⟩
    have hv : P.dataLen j + s.1 = r.1 := by
      have hv0 : (P.parityEmbed j s : ℕ) = (P.dataEmbed j r : ℕ) := congrArg Fin.val hs
      change P.dataLen j + s.1 = r.1 at hv0
      exact hv0
    have hr := r.2
    omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- ACeD Merkle-proof coverage theorem (integer form): the Merkle proofs of any `|B|` distinct
base-layer symbols cover at least the same fraction of distinct symbols at every layer `j`. -/
theorem aced_merkle_coverage (P : CMTLayout) (j : Fin P.layers) (B : Finset (Fin P.nBase)) :
    B.card * P.layerLen j ≤
      P.nBase * ((P.merkleDataImage j B).card + (P.merkleParityImage j B).card) := by
  let K := P.baseFactor j
  let p := P.parityLen j
  let s := P.dataLen j
  let B_lo := B.filter (fun x : Fin P.nBase ↦ x.1 < K * p)
  let B_hi := B.filter (fun x : Fin P.nBase ↦ K * p ≤ x.1)
  have hsplit : B.card = B_lo.card + B_hi.card := by
    have hdisj : Disjoint B_lo B_hi := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B_lo, B_hi, Finset.mem_filter] at hx1 hx2
      omega
    have hunion : B_lo ∪ B_hi = B := by
      ext x
      simp only [B_lo, B_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hlt : x.1 < K * p
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hlt⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlo : B_lo.card ≤ K * (P.merkleParityImage j B).card := by
    let f : Fin P.nBase → Fin p × ℕ := fun x ↦ (P.merkleParityIdx j x, x.1 / p)
    have hcard_map :
        B_lo.card ≤ ((P.merkleParityImage j B) ×ˢ Finset.range K).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro x hx
        simp only [B_lo, Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        refine ⟨(P.mem_merkleParityImage j B _).2 ⟨x, hx.1, rfl⟩, ?_⟩
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx.2)
      · intro x₁ _ x₂ _ heq
        have hmod : x₁.1 % p = x₂.1 % p := congrArg (fun z ↦ (z.1 : ℕ)) heq
        have hdiv : x₁.1 / p = x₂.1 / p := congrArg Prod.snd heq
        ext
        have h1 : p * (x₁.1 / p) + x₁.1 % p = x₁.1 := Nat.div_add_mod x₁.1 p
        have h2 : p * (x₂.1 / p) + x₂.1 % p = x₂.1 := Nat.div_add_mod x₂.1 p
        rw [← h1, ← h2, hdiv, hmod]
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm] at hcard_map
    exact hcard_map
  have hhi : B_hi.card ≤ K * (P.merkleDataImage j B).card := by
    let g : Fin P.nBase → Fin s × ℕ := fun x ↦ (P.merkleDataIdx j x, (x.1 - K * p) / s)
    have hcard_map :
        B_hi.card ≤ ((P.merkleDataImage j B) ×ˢ Finset.range K).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro x hx
        simp only [B_hi, Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        refine ⟨(P.mem_merkleDataImage j B _).2 ⟨x, hx.1, rfl⟩, ?_⟩
        have hxlt : x.1 < K * p + K * s := by
          rw [← P.nBase_eq_baseFactor_mul_parity_add_data j]
          exact x.2
        have hsub : x.1 - K * p < s * K := by
          rw [Nat.mul_comm s K]
          omega
        exact Nat.div_lt_of_lt_mul hsub
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [B_hi, Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        have hmod : x₁.1 % s = x₂.1 % s := congrArg (fun z ↦ (z.1 : ℕ)) heq
        have hdiv : (x₁.1 - K * p) / s = (x₂.1 - K * p) / s := congrArg Prod.snd heq
        have hspos : 0 < s := P.dataLen_pos j
        have ha : (x₁.1 - K * p) = s * ((x₁.1 - K * p) / s) + (x₁.1 - K * p) % s :=
          (Nat.div_add_mod _ s).symm
        have hb : (x₂.1 - K * p) = s * ((x₂.1 - K * p) / s) + (x₂.1 - K * p) % s :=
          (Nat.div_add_mod _ s).symm
        rw [hdiv] at ha
        have hr₁ : (x₁.1 - K * p) % s < s := Nat.mod_lt _ hspos
        have hr₂ : (x₂.1 - K * p) % s < s := Nat.mod_lt _ hspos
        have hr₁_nonneg : 0 ≤ (x₁.1 - K * p) % s := Nat.zero_le _
        have hr₂_nonneg : 0 ≤ (x₂.1 - K * p) % s := Nat.zero_le _
        have hdiff_lt : (x₁.1 : ℤ) - (x₂.1 : ℤ) < (s : ℤ) ∧
            -((s : ℤ)) < (x₁.1 : ℤ) - (x₂.1 : ℤ) := by
          zify [hx₁.2, hx₂.2] at ha hb hr₁ hr₂ hr₁_nonneg hr₂_nonneg
          constructor <;> linarith
        have hdvd : (s : ℤ) ∣ (x₁.1 : ℤ) - (x₂.1 : ℤ) := by
          have h1 : ((x₁.1 : ℤ) - (x₂.1 : ℤ)) % (s : ℤ) = 0 := by
            rw [Int.sub_emod]
            have hm1 : (x₁.1 : ℤ) % (s : ℤ) = ((x₁.1 % s : ℕ) : ℤ) := rfl
            have hm2 : (x₂.1 : ℤ) % (s : ℤ) = ((x₂.1 % s : ℕ) : ℤ) := rfl
            rw [hm1, hm2, hmod, sub_self, Int.zero_emod]
          exact Int.dvd_of_emod_eq_zero h1
        rcases hdvd with ⟨m, hm⟩
        have hs_int : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hspos
        have hm0 : m = 0 := by
          nlinarith [hdiff_lt.1, hdiff_lt.2]
        rw [hm0, mul_zero] at hm
        exact Fin.ext (by exact_mod_cast sub_eq_zero.mp hm)
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm] at hcard_map
    exact hcard_map
  have hB : B.card ≤ K * ((P.merkleDataImage j B).card + (P.merkleParityImage j B).card) := by
    calc
      B.card = B_lo.card + B_hi.card := hsplit
      _ ≤ K * (P.merkleParityImage j B).card + K * (P.merkleDataImage j B).card :=
        Nat.add_le_add hlo hhi
      _ = K * ((P.merkleDataImage j B).card + (P.merkleParityImage j B).card) := by ring
  calc
    B.card * P.layerLen j
        ≤ K * ((P.merkleDataImage j B).card + (P.merkleParityImage j B).card) * P.layerLen j :=
      Nat.mul_le_mul_right _ hB
    _ = (K * P.layerLen j) * ((P.merkleDataImage j B).card + (P.merkleParityImage j B).card) := by
      ring
    _ = P.nBase * ((P.merkleDataImage j B).card + (P.merkleParityImage j B).card) := by
      rw [← P.nBase_eq_baseFactor_mul_layerLen j]

/-- ACeD Merkle-proof coverage theorem expressed with `CMTLayout.merkleLayerImage`. -/
theorem aced_merkle_coverage_layer (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) :
    B.card * P.layerLen j ≤ P.nBase * (P.merkleLayerImage j B).card := by
  rw [P.card_merkleLayerImage j B]
  exact P.aced_merkle_coverage j B

/-- ACeD Merkle-proof coverage theorem in fractional form:
`|B| / n_l ≤ |merkleLayerImage j B| / n_j`. -/
theorem aced_merkle_coverage_real (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) :
    (B.card : ℝ) / (P.nBase : ℝ) ≤
      ((P.merkleLayerImage j B).card : ℝ) / (P.layerLen j : ℝ) := by
  have hn : (0 : ℝ) < (P.nBase : ℝ) := by exact_mod_cast P.nBase_pos
  have hj : (0 : ℝ) < (P.layerLen j : ℝ) := by exact_mod_cast P.layerLen_pos j
  rw [div_le_div_iff₀ hn hj, mul_comm _ (P.nBase : ℝ)]
  exact_mod_cast P.aced_merkle_coverage_layer j B

/-- Reconstruction-fraction corollary: if `η ≤ |B| / n_l`, then at least `η * n_j` distinct
symbols of layer `j` are covered by the Merkle proofs of `B`. -/
theorem card_merkleLayerImage_ge_of_frac_le (P : CMTLayout) (j : Fin P.layers)
    (B : Finset (Fin P.nBase)) {η : ℝ} (hη : η ≤ (B.card : ℝ) / (P.nBase : ℝ)) :
    η * (P.layerLen j : ℝ) ≤ ((P.merkleLayerImage j B).card : ℝ) := by
  have hj : (0 : ℝ) < (P.layerLen j : ℝ) := by exact_mod_cast P.layerLen_pos j
  have hle := hη.trans (P.aced_merkle_coverage_real j B)
  exact (le_div_iff₀ hj).1 hle

/-! ### 4. Layer Sampling Matrix A^(j) -/

/-- The `n_j × n_l` layer sampling matrix `A^(j)`: for intermediate layers `j.1 + 1 < P.layers`,
entry `(k, i)` is `1` iff symbol `k` of layer `j` lies in the Merkle proof of base-layer symbol
`i`; for the base layer `j.1 + 1 = P.layers`, it is the `n_l × n_l` identity matrix. -/
def layerSampleMatrix (P : CMTLayout) (j : Fin P.layers) :
    Matrix (Fin (P.layerLen j)) (Fin P.nBase) ℝ :=
  if j.1 + 1 < P.layers then
    Matrix.of fun k i ↦
      if k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i then 1 else 0
  else
    Matrix.of fun k i ↦ if k.1 = i.1 then 1 else 0

/-- Definitional expansion of `CMTLayout.layerSampleMatrix`. -/
theorem layerSampleMatrix_def (P : CMTLayout) (j : Fin P.layers) :
    P.layerSampleMatrix j =
      if j.1 + 1 < P.layers then
        Matrix.of fun k i ↦
          if k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i then 1 else 0
      else
        Matrix.of fun k i ↦ if k.1 = i.1 then 1 else 0 := by rfl

/-- Entry evaluation of `CMTLayout.layerSampleMatrix`. -/
@[simp, grind =] theorem layerSampleMatrix_apply (P : CMTLayout) (j : Fin P.layers)
    (k : Fin (P.layerLen j)) (i : Fin P.nBase) :
    P.layerSampleMatrix j k i =
      if j.1 + 1 < P.layers then
        if k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i then 1 else 0
      else
        if k.1 = i.1 then 1 else 0 := by
  by_cases hj : j.1 + 1 < P.layers
  · simp [layerSampleMatrix_def, hj]
  · simp [layerSampleMatrix_def, hj]

/-- Entry evaluation of `CMTLayout.layerSampleMatrix` at an intermediate layer. -/
theorem layerSampleMatrix_apply_lt (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 < P.layers) (k : Fin (P.layerLen j)) (i : Fin P.nBase) :
    P.layerSampleMatrix j k i =
      if k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i then 1 else 0 := by
  rw [layerSampleMatrix_apply]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)

/-- Entry evaluation of `CMTLayout.layerSampleMatrix` at the base layer (`n_l × n_l` identity). -/
theorem layerSampleMatrix_apply_last (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 = P.layers) (k : Fin (P.layerLen j)) (i : Fin P.nBase) :
    P.layerSampleMatrix j k i = if k.1 = i.1 then 1 else 0 := by
  rw [layerSampleMatrix_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Every entry of `CMTLayout.layerSampleMatrix` is nonnegative. -/
theorem layerSampleMatrix_nonneg (P : CMTLayout) (j : Fin P.layers)
    (k : Fin (P.layerLen j)) (i : Fin P.nBase) :
    0 ≤ P.layerSampleMatrix j k i := by
  rw [layerSampleMatrix_apply]
  split_ifs <;> norm_num

/-- Every entry of `CMTLayout.layerSampleMatrix` is at most `1`. -/
theorem layerSampleMatrix_le_one (P : CMTLayout) (j : Fin P.layers)
    (k : Fin (P.layerLen j)) (i : Fin P.nBase) :
    P.layerSampleMatrix j k i ≤ 1 := by
  rw [layerSampleMatrix_apply]
  split_ifs <;> norm_num

/-- Expansion of matrix-vector product `(A^(j) *ᵥ x) k`. -/
theorem layerSampleMatrix_mulVec_apply (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (k : Fin (P.layerLen j)) :
    (P.layerSampleMatrix j *ᵥ x) k = ∑ i : Fin P.nBase, P.layerSampleMatrix j k i * x i := by
  simp [Matrix.mulVec, dotProduct]

/-- At an intermediate layer `j.1 + 1 < P.layers`, each column of `A^(j)` sums to `2`. -/
theorem sum_col_layerSampleMatrix_lt (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 < P.layers) (i : Fin P.nBase) :
    ∑ k : Fin (P.layerLen j), P.layerSampleMatrix j k i = 2 := by
  have hfilt :
      Finset.univ.filter (fun k : Fin (P.layerLen j) ↦
        k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i) = P.merkleProofAt j i := by
    ext k
    simp [mem_merkleProofAt]
  have hsum :
      ∑ k : Fin (P.layerLen j), P.layerSampleMatrix j k i =
        ∑ k ∈ P.merkleProofAt j i, (1 : ℝ) := by
    calc
      ∑ k : Fin (P.layerLen j), P.layerSampleMatrix j k i
          = ∑ k : Fin (P.layerLen j),
              (if k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ P.layerSampleMatrix_apply_lt hj k i
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin (P.layerLen j) ↦
            k = P.merkleDataPos j i ∨ k = P.merkleParityPos j i), (1 : ℝ) := by
            rw [Finset.sum_filter]
      _ = ∑ k ∈ P.merkleProofAt j i, (1 : ℝ) := by rw [hfilt]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, P.card_merkleProofAt j i]
  norm_num

/-- At the base layer `j.1 + 1 = P.layers`, each column of `A^(j)` sums to `1`. -/
theorem sum_col_layerSampleMatrix_last (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 = P.layers) (i : Fin P.nBase) :
    ∑ k : Fin (P.layerLen j), P.layerSampleMatrix j k i = 1 := by
  have hlen : P.layerLen j = P.nBase := P.layerLen_of_succ_eq hj
  let k₀ : Fin (P.layerLen j) := ⟨i.1, hlen.symm ▸ i.2⟩
  calc
    ∑ k : Fin (P.layerLen j), P.layerSampleMatrix j k i
        = ∑ k : Fin (P.layerLen j), (if k = k₀ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [P.layerSampleMatrix_apply_last hj k i]
          have hiff : k.1 = i.1 ↔ k = k₀ := by
            constructor
            · intro h; exact Fin.ext h
            · intro h; exact congrArg Fin.val h
          simp [hiff]
    _ = 1 := by simp

/-- At the base layer `j.1 + 1 = P.layers`, `A^(j) *ᵥ x` agrees entrywise with `x`. -/
theorem layerSampleMatrix_mulVec_last (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 = P.layers) (x : Fin P.nBase → ℝ) (k : Fin (P.layerLen j)) :
    (P.layerSampleMatrix j *ᵥ x) k = x ⟨k.1, (P.layerLen_of_succ_eq hj) ▸ k.2⟩ := by
  rw [P.layerSampleMatrix_mulVec_apply j x k]
  let i₀ : Fin P.nBase := ⟨k.1, (P.layerLen_of_succ_eq hj) ▸ k.2⟩
  calc
    ∑ i : Fin P.nBase, P.layerSampleMatrix j k i * x i
        = ∑ i : Fin P.nBase, (if i = i₀ then x i else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [P.layerSampleMatrix_apply_last hj k i]
          have hiff : k.1 = i.1 ↔ i = i₀ := by
            constructor
            · intro h; exact Fin.ext h.symm
            · intro h; exact (congrArg Fin.val h).symm
          split_ifs with h1 h2 h2
          · rw [one_mul]
          · exact False.elim (h2 (hiff.mp h1))
          · exact False.elim (h1 (hiff.mpr h2))
          · rw [zero_mul]
    _ = x i₀ := by simp

/-- For any nonnegative base-layer sampling vector `x`, all entries of `A^(j) *ᵥ x` are
nonnegative. -/
theorem layerSampleMatrix_mulVec_nonneg (P : CMTLayout) (j : Fin P.layers)
    {x : Fin P.nBase → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (k : Fin (P.layerLen j)) :
    0 ≤ (P.layerSampleMatrix j *ᵥ x) k := by
  rw [P.layerSampleMatrix_mulVec_apply j x k]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.layerSampleMatrix_nonneg j k i) (hx_nonneg i)

/-- For any base-layer probability distribution `x` (`0 ≤ x i`, `∑ i, x i = 1`), every symbol in
layer `j` is sampled with probability at most `1`: `(A^(j) *ᵥ x) k ≤ 1`. -/
theorem layerSampleMatrix_mulVec_le_one (P : CMTLayout) (j : Fin P.layers)
    {x : Fin P.nBase → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin P.nBase, x i = 1)
    (k : Fin (P.layerLen j)) :
    (P.layerSampleMatrix j *ᵥ x) k ≤ 1 := by
  rw [P.layerSampleMatrix_mulVec_apply j x k]
  calc
    ∑ i : Fin P.nBase, P.layerSampleMatrix j k i * x i
        ≤ ∑ i : Fin P.nBase, 1 * x i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (P.layerSampleMatrix_le_one j k i) (hx_nonneg i)
    _ = ∑ i : Fin P.nBase, x i := by simp
    _ = 1 := hx_sum

/-- Combined probability bound: for any base-layer probability vector `x`,
`0 ≤ (A^(j) *ᵥ x) k ≤ 1` at every layer `j` and every symbol index `k`. -/
theorem layerSampleMatrix_mulVec_mem_Icc (P : CMTLayout) (j : Fin P.layers)
    {x : Fin P.nBase → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin P.nBase, x i = 1)
    (k : Fin (P.layerLen j)) :
    0 ≤ (P.layerSampleMatrix j *ᵥ x) k ∧ (P.layerSampleMatrix j *ᵥ x) k ≤ 1 :=
  ⟨P.layerSampleMatrix_mulVec_nonneg j hx_nonneg k,
    P.layerSampleMatrix_mulVec_le_one j hx_nonneg hx_sum k⟩

/-- At an intermediate layer `j.1 + 1 < P.layers`, summing `(A^(j) *ᵥ x) k` over all data symbols
`k < s_j` equals `∑ i, x i`. -/
theorem sum_data_layerSampleMatrix_mulVec (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 < P.layers) (x : Fin P.nBase → ℝ) :
    ∑ r : Fin (P.dataLen j),
      (P.layerSampleMatrix j *ᵥ x) ⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩ =
        ∑ i : Fin P.nBase, x i := by
  simp only [P.layerSampleMatrix_mulVec_apply j x]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ r : Fin (P.dataLen j),
        P.layerSampleMatrix j ⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩ i * x i
        = ∑ r : Fin (P.dataLen j), (if r = P.merkleDataIdx j i then x i else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [P.layerSampleMatrix_apply_lt hj _ i]
          have hne :
              (⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩ : Fin (P.layerLen j)) ≠
                P.merkleParityPos j i := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            have hle := P.dataLen_le_merkleParityPos j i
            have hr := r.2
            omega
          have hiff :
              (⟨r.1, Nat.lt_trans r.2 (P.dataLen_lt_layerLen j)⟩ : Fin (P.layerLen j)) =
                P.merkleDataPos j i ↔ r = P.merkleDataIdx j i := by
            constructor
            · intro h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro h
              exact Fin.ext (by simpa using congrArg Fin.val h)
          split_ifs with h1 h2 h2
          · rw [one_mul]
          · rcases h1 with h1 | h1
            · exact False.elim (h2 (hiff.mp h1))
            · exact False.elim (hne h1)
          · exact False.elim (h1 (Or.inl (hiff.mpr h2)))
          · rw [zero_mul]
    _ = x i := by simp

/-- At an intermediate layer `j.1 + 1 < P.layers`, summing `(A^(j) *ᵥ x) k` over all parity
symbols `k = s_j + s` equals `∑ i, x i`. -/
theorem sum_parity_layerSampleMatrix_mulVec (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 < P.layers) (x : Fin P.nBase → ℝ) :
    ∑ s : Fin (P.parityLen j),
      (P.layerSampleMatrix j *ᵥ x) ⟨P.dataLen j + s.1, by
        rw [← P.dataLen_add_parityLen j]
        exact Nat.add_lt_add_left s.2 _⟩ =
        ∑ i : Fin P.nBase, x i := by
  simp only [P.layerSampleMatrix_mulVec_apply j x]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ s : Fin (P.parityLen j),
        P.layerSampleMatrix j ⟨P.dataLen j + s.1, by
          rw [← P.dataLen_add_parityLen j]
          exact Nat.add_lt_add_left s.2 _⟩ i * x i
        = ∑ s : Fin (P.parityLen j), (if s = P.merkleParityIdx j i then x i else 0) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [P.layerSampleMatrix_apply_lt hj _ i]
          have hne :
              (⟨P.dataLen j + s.1, by
                rw [← P.dataLen_add_parityLen j]
                exact Nat.add_lt_add_left s.2 _⟩ : Fin (P.layerLen j)) ≠
                P.merkleDataPos j i := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            have hlt := P.merkleDataPos_lt_dataLen j i
            omega
          have hiff :
              (⟨P.dataLen j + s.1, by
                rw [← P.dataLen_add_parityLen j]
                exact Nat.add_lt_add_left s.2 _⟩ : Fin (P.layerLen j)) =
                P.merkleParityPos j i ↔ s = P.merkleParityIdx j i := by
            constructor
            · intro h
              have hv := congrArg Fin.val h
              simp only [coe_merkleParityPos] at hv
              exact Fin.ext (by simp; omega)
            · intro h
              have hv := congrArg Fin.val h
              simp only [coe_merkleParityIdx] at hv
              exact Fin.ext (by simp; omega)
          split_ifs with h1 h2 h2
          · rw [one_mul]
          · rcases h1 with h1 | h1
            · exact False.elim (hne h1)
            · exact False.elim (h2 (hiff.mp h1))
          · exact False.elim (h1 (Or.inr (hiff.mpr h2)))
          · rw [zero_mul]
    _ = x i := by simp

end CMTLayout

/-! ### 5. Concrete Instantiations (Fig. 2 and Table I) -/

/-- CMT parameter instantiation `(16, 1/2, 4, 3)` with `t = 4`, `n₁ = 4`, `n₂ = 8`, `n₃ = 16`. -/
def cmtFig2 : CMTLayout where
  nBase := 16
  rate := 1 / 2
  q := 4
  layers := 3
  nBase_pos := by norm_num
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  q_ge_two := by norm_num
  layers_pos := by norm_num
  step := 2
  step_pos := by norm_num
  step_eq := by norm_num
  dataTop := 2
  parityTop := 2
  dataTop_pos := by norm_num
  parityTop_pos := by norm_num
  rate_top_eq := by norm_num
  nBase_eq := by norm_num

/-- Four-layer CMT parameter instantiation `(128, 1/2, 4, 4)`
with layer lengths `n₁ = 16, n₂ = 32, n₃ = 64, n₄ = 128`. -/
def cmtTable2_128 : CMTLayout where
  nBase := 128
  rate := 1 / 2
  q := 4
  layers := 4
  nBase_pos := by norm_num
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  q_ge_two := by norm_num
  layers_pos := by norm_num
  step := 2
  step_pos := by norm_num
  step_eq := by norm_num
  dataTop := 8
  parityTop := 8
  dataTop_pos := by norm_num
  parityTop_pos := by norm_num
  rate_top_eq := by norm_num
  nBase_eq := by norm_num

/-- Four-layer CMT parameter instantiation `(208, 1/2, 4, 4)`
with layer lengths `n₁ = 26, n₂ = 52, n₃ = 104, n₄ = 208`. -/
def cmtTable2_208 : CMTLayout where
  nBase := 208
  rate := 1 / 2
  q := 4
  layers := 4
  nBase_pos := by norm_num
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  q_ge_two := by norm_num
  layers_pos := by norm_num
  step := 2
  step_pos := by norm_num
  step_eq := by norm_num
  dataTop := 13
  parityTop := 13
  dataTop_pos := by norm_num
  parityTop_pos := by norm_num
  rate_top_eq := by norm_num
  nBase_eq := by norm_num

/-- Three-layer CMT parameter instantiation `(200, 1/2, 4, 3)` (`n₁ = 50, n₂ = 100, n₃ = 200`). -/
def cmtTable2_200_half : CMTLayout where
  nBase := 200
  rate := 1 / 2
  q := 4
  layers := 3
  nBase_pos := by norm_num
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  q_ge_two := by norm_num
  layers_pos := by norm_num
  step := 2
  step_pos := by norm_num
  step_eq := by norm_num
  dataTop := 25
  parityTop := 25
  dataTop_pos := by norm_num
  parityTop_pos := by norm_num
  rate_top_eq := by norm_num
  nBase_eq := by norm_num

/-- Four-layer CMT parameter instantiation `(200, 2/5, 5, 4)`
with layer lengths `n₁ = 25, n₂ = 50, n₃ = 100, n₄ = 200`. -/
def cmtTable2_200_twoFifths : CMTLayout where
  nBase := 200
  rate := 2 / 5
  q := 5
  layers := 4
  nBase_pos := by norm_num
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  q_ge_two := by norm_num
  layers_pos := by norm_num
  step := 2
  step_pos := by norm_num
  step_eq := by norm_num
  dataTop := 10
  parityTop := 15
  dataTop_pos := by norm_num
  parityTop_pos := by norm_num
  rate_top_eq := by norm_num
  nBase_eq := by norm_num

/-- Two-layer CMT parameter instantiation `(200, 4/5, 5, 2)` (`n₁ = 50, n₂ = 200`). -/
def cmtTable2_200_fourFifths : CMTLayout where
  nBase := 200
  rate := 4 / 5
  q := 5
  layers := 2
  nBase_pos := by norm_num
  rate_pos := by norm_num
  rate_lt_one := by norm_num
  q_ge_two := by norm_num
  layers_pos := by norm_num
  step := 4
  step_pos := by norm_num
  step_eq := by norm_num
  dataTop := 40
  parityTop := 10
  dataTop_pos := by norm_num
  parityTop_pos := by norm_num
  rate_top_eq := by norm_num
  nBase_eq := by norm_num

/-- Layer lengths of `cmtFig2` match `n₁ = 4, n₂ = 8, n₃ = 16`. -/
theorem cmtFig2_layerLens :
    cmtFig2.layerLen ⟨0, by decide⟩ = 4 ∧
      cmtFig2.layerLen ⟨1, by decide⟩ = 8 ∧
      cmtFig2.layerLen ⟨2, by decide⟩ = 16 :=
  ⟨rfl, rfl, rfl⟩

/-- Top-layer lengths for the five benchmark CMT parameter instantiations. -/
theorem cmtTable2_layerLens :
    cmtTable2_128.layerLen cmtTable2_128.topLayer = 16 ∧
      cmtTable2_208.layerLen cmtTable2_208.topLayer = 26 ∧
      cmtTable2_200_half.layerLen cmtTable2_200_half.topLayer = 50 ∧
      cmtTable2_200_twoFifths.layerLen cmtTable2_200_twoFifths.topLayer = 25 ∧
      cmtTable2_200_fourFifths.layerLen cmtTable2_200_fourFifths.topLayer = 50 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Merkle proof of base-layer symbol `5` in `cmtFig2`: `{1, 5}` in `L₂` and `{1, 3}` in `L₁`. -/
theorem cmtFig2_merkleProofAt_five :
    cmtFig2.merkleProofAt ⟨1, by decide⟩ ⟨5, by decide⟩ = {⟨1, by decide⟩, ⟨5, by decide⟩} ∧
      cmtFig2.merkleProofAt ⟨0, by decide⟩ ⟨5, by decide⟩ = {⟨1, by decide⟩, ⟨3, by decide⟩} := by
  have hd0 : cmtFig2.dataLen ⟨0, by decide⟩ = 2 := by rfl
  have hp0 : cmtFig2.parityLen ⟨0, by decide⟩ = 2 := by rfl
  have hd1 : cmtFig2.dataLen ⟨1, by decide⟩ = 4 := by rfl
  have hp1 : cmtFig2.parityLen ⟨1, by decide⟩ = 4 := by rfl
  constructor
  · ext x
    simp only [CMTLayout.mem_merkleProofAt, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, CMTLayout.coe_merkleDataPos, CMTLayout.coe_merkleParityPos, hd1, hp1]
  · ext x
    simp only [CMTLayout.mem_merkleProofAt, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, CMTLayout.coe_merkleDataPos, CMTLayout.coe_merkleParityPos, hd0, hp0]

/-- Polynomial rolling hash on `List ℕ` used in the concrete `cmtFig2Tree` witness. -/
def cmtHash (s : List ℕ) : ℕ :=
  s.foldl (fun acc x ↦ acc * 257 + x + 1) 1

/-- Definitional expansion of `cmtHash`. -/
theorem cmtHash_def (s : List ℕ) : cmtHash s = s.foldl (fun acc x ↦ acc * 257 + x + 1) 1 := by
  rfl

/-- Concatenation of `P.q` digests into a list symbol. -/
def cmtConcat {P : CMTLayout} (f : Fin P.q → ℕ) : List ℕ :=
  List.ofFn f

/-- Definitional expansion of `cmtConcat`. -/
theorem cmtConcat_def {P : CMTLayout} (f : Fin P.q → ℕ) : cmtConcat f = List.ofFn f := by rfl

/-- Base-layer (`L₃`) symbols of the concrete `cmtFig2Tree` witness. -/
def cmtFig2Layer3 (i : Fin (cmtFig2.layerLen ⟨2, by decide⟩)) : List ℕ :=
  if i.1 < 8 then [i.1 + 1] else [i.1 ^^^ (i.1 - 8)]

/-- Middle-layer (`L₂`) symbols of the concrete `cmtFig2Tree` witness. -/
def cmtFig2Layer2 (i : Fin (cmtFig2.layerLen ⟨1, by decide⟩)) : List ℕ :=
  if h : i.1 < cmtFig2.dataLen ⟨1, by decide⟩ then
    cmtConcat (fun k ↦
      cmtHash (cmtFig2Layer3 (cmtFig2.childIdx ⟨1, by decide⟩ (by decide) ⟨i.1, h⟩ k)))
  else
    [200 + i.1]

/-- Top-layer (`L₁`) symbols of the concrete `cmtFig2Tree` witness. -/
def cmtFig2Layer1 (i : Fin (cmtFig2.layerLen ⟨0, by decide⟩)) : List ℕ :=
  if h : i.1 < cmtFig2.dataLen ⟨0, by decide⟩ then
    cmtConcat (fun k ↦
      cmtHash (cmtFig2Layer2 (cmtFig2.childIdx ⟨0, by decide⟩ (by decide) ⟨i.1, h⟩ k)))
  else
    [100 + i.1]

/-- Layer-indexed symbol map for `cmtFig2Tree`. -/
def cmtFig2Symbol (j : Fin cmtFig2.layers) (i : Fin (cmtFig2.layerLen j)) : List ℕ :=
  match j with
  | ⟨0, _⟩ => cmtFig2Layer1 i
  | ⟨1, _⟩ => cmtFig2Layer2 i
  | ⟨2, _⟩ => cmtFig2Layer3 i

/-- Concrete Coded Merkle Tree witness for the `(16, 1/2, 4, 3)` parameter set `cmtFig2`,
using list concatenation for `concat` and a polynomial rolling hash on `List ℕ`. -/
def cmtFig2Tree : CodedMerkleTree cmtFig2 (List ℕ) ℕ where
  hash := cmtHash
  concat := cmtConcat
  symbol := cmtFig2Symbol
  interleave_eq j hj r := by
    rcases j with ⟨jval, hjval⟩
    match jval with
    | 0 =>
      dsimp [cmtFig2Symbol, cmtFig2Layer1]
      split_ifs with h
      · rfl
      · exact False.elim (h r.2)
    | 1 =>
      dsimp [cmtFig2Symbol, cmtFig2Layer2]
      split_ifs with h
      · rfl
      · exact False.elim (h r.2)
    | n + 2 =>
      exfalso
      change n + 2 + 1 < cmtFig2.layers at hj
      have : cmtFig2.layers = 3 := rfl
      omega

end Papers.arxiv_2108_13332
