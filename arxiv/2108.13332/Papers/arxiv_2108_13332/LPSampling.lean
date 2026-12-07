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

public import PaperLib.InformationTheory.Coding.TannerGraph
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2108_13332.CMT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# LP-Sampling Failure Probabilities and Upper Bounds

This module formalizes Section IV (Definitions 2–3, Lemmas 2–3) and the corresponding Appendix
proofs of Mitra–Tauz–Dolecek (`arXiv:2108.13332v3`) under standard Lean axioms:
1. **Stopping-set collections and incidence matrices**: the finsets `allStoppingSets H` and
   `smallStoppingSets H μ` of stopping sets of `H`, the variable-to-stopping-set incidence matrix
   `stoppingSetMatrix H μ` ($\Pi^{(j)}$), and the Merkle-proof stopping-set matrix
   `merkleStoppingMatrix P j H μ` ($\Delta^{(j)} = \min(\Pi^{(j)} \mathrm{A}^{(j)}, 1)$), proving
   exact indicator characterizations for intermediate and base layers and $[0, 1]$
   probability-vector bounds.
2. **Sampling strategies and i.i.d. failure probabilities**: base-layer distributions
   `IsBaseSamplingDist`, base-layer sampling strategies `IsBaseSamplingStrategy` (Definition 2),
   multi-layer sampling strategies `IsLayerSamplingStrategy` (Definition 3), the `s`-fold i.i.d.
   product distribution `iidSamplePMF` via `PMF.pi`, the exact factorization
   `singleStoppingFailureProb_eq`, and the marginal hit probability `layerSymbolHitProb_eq`.
3. **Failure probability characterizations and bounds**: medium and strong adversary failure
   probabilities `medAdversaryFailureProb` and `strAdversaryFailureProb`, the base-layer
   characterization and bound (`base_medFailureProb_eq`, `base_strFailureProb_le`), and the
   arbitrary-layer characterization and Merkle-proof data/parity splitting bound
   (`layer_medFailureProb_eq`, `layer_strFailureProb_le`).

## Main declarations

- `Papers.arxiv_2108_13332.allStoppingSets`, `Papers.arxiv_2108_13332.smallStoppingSets`,
  `Papers.arxiv_2108_13332.stoppingSetMatrix`,
  `Papers.arxiv_2108_13332.merkleStoppingMatrix`.
- `Papers.arxiv_2108_13332.IsBaseSamplingDist`,
  `Papers.arxiv_2108_13332.IsBaseSamplingStrategy`,
  `Papers.arxiv_2108_13332.IsLayerSamplingStrategy`, `Papers.arxiv_2108_13332.iidSamplePMF`,
  `Papers.arxiv_2108_13332.singleStoppingFailureProb`,
  `Papers.arxiv_2108_13332.layerSymbolHitProb`.
- `Papers.arxiv_2108_13332.medAdversaryFailureProb`,
  `Papers.arxiv_2108_13332.strAdversaryFailureProb`,
  `Papers.arxiv_2108_13332.strFailureBound`,
  `Papers.arxiv_2108_13332.base_medFailureProb_eq`,
  `Papers.arxiv_2108_13332.base_strFailureProb_le`,
  `Papers.arxiv_2108_13332.layer_medFailureProb_eq`,
  `Papers.arxiv_2108_13332.layer_strFailureProb_le`.

## Source correspondence

- `ms.tex`:
  - Section IV (stopping sets and matrices): `allStoppingSets`, `smallStoppingSets`,
    `stoppingSetMatrix`.
  - Section IV, Definition 2: `IsBaseSamplingDist`, `IsBaseSamplingStrategy`.
  - Section IV, Lemma 2 and Appendix proof: `base_medFailureProb_eq`,
    `base_strFailureProb_le`.
  - Section IV-A, Definition 3: `merkleStoppingMatrix`,
    `IsLayerSamplingStrategy`.
  - Section IV-A, Lemma 3 and Appendix proof:
    `layer_medFailureProb_eq`, `layer_strFailureProb_le`.
-/

@[expose] public section

open scoped Matrix BigOperators ENNReal

namespace Papers.arxiv_2108_13332

open InformationTheory

/-! ### 1. Stopping-Set Collections and Incidence Matrices -/

section StoppingSetMatrices

variable {ρ F : Type*} [Zero F] [DecidableEq F]

/-- Finset of all stopping sets of a parity-check matrix `H : Matrix ρ (Fin n) F`. -/
noncomputable def allStoppingSets {n : ℕ} (H : Matrix ρ (Fin n) F) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun ψ ↦ IsStoppingSet H ψ

/-- Definitional expansion of `allStoppingSets`. -/
theorem allStoppingSets_def {n : ℕ} (H : Matrix ρ (Fin n) F) :
    allStoppingSets H = by
      classical
      exact Finset.univ.filter fun ψ ↦ IsStoppingSet H ψ := rfl

/-- Membership characterization for `allStoppingSets`. -/
@[simp, grind =] theorem mem_allStoppingSets_iff {n : ℕ} (H : Matrix ρ (Fin n) F)
    (ψ : Finset (Fin n)) :
    ψ ∈ allStoppingSets H ↔ IsStoppingSet H ψ := by
  classical
  simp [allStoppingSets_def]

/-- Finset of all stopping sets of `H` of cardinality strictly smaller than `μ`. -/
noncomputable def smallStoppingSets {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) :
    Finset (Finset (Fin n)) :=
  (allStoppingSets H).filter (·.card < μ)

/-- Definitional expansion of `smallStoppingSets`. -/
theorem smallStoppingSets_def {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) :
    smallStoppingSets H μ = (allStoppingSets H).filter (·.card < μ) := rfl

/-- Membership characterization for `smallStoppingSets`. -/
@[simp, grind =] theorem mem_smallStoppingSets_iff {n : ℕ} (H : Matrix ρ (Fin n) F)
    (μ : ℕ) (ψ : Finset (Fin n)) :
    ψ ∈ smallStoppingSets H μ ↔ IsStoppingSet H ψ ∧ ψ.card < μ := by
  simp [smallStoppingSets_def]

/-- Variable-to-stopping-set incidence matrix `Π` of size `|Ψ| × n`, with entry `(k, i) = 1`
iff variable node `i` belongs to stopping set `k`. -/
noncomputable def stoppingSetMatrix {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) :
    Matrix ↥(smallStoppingSets H μ) (Fin n) ℝ :=
  Matrix.of fun k i ↦ if i ∈ k.1 then 1 else 0

/-- Definitional expansion of `stoppingSetMatrix`. -/
theorem stoppingSetMatrix_def {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) :
    stoppingSetMatrix H μ = Matrix.of fun k i ↦ if i ∈ k.1 then 1 else 0 := rfl

/-- Entry evaluation of `stoppingSetMatrix`. -/
@[simp, grind =] theorem stoppingSetMatrix_apply {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin n) :
    stoppingSetMatrix H μ k i = if i ∈ k.1 then 1 else 0 := rfl

/-- Every entry of `stoppingSetMatrix` is nonnegative. -/
theorem stoppingSetMatrix_nonneg {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin n) : 0 ≤ stoppingSetMatrix H μ k i := by
  rw [stoppingSetMatrix_apply]; split_ifs <;> norm_num

/-- Every entry of `stoppingSetMatrix` is at most `1`. -/
theorem stoppingSetMatrix_le_one {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin n) : stoppingSetMatrix H μ k i ≤ 1 := by
  rw [stoppingSetMatrix_apply]; split_ifs <;> norm_num

/-- Row-sum formula for `stoppingSetMatrix H μ *ᵥ x`. -/
theorem stoppingSetMatrix_mulVec_apply {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ)
    (x : Fin n → ℝ) (k : ↥(smallStoppingSets H μ)) :
    (stoppingSetMatrix H μ *ᵥ x) k = ∑ i ∈ k.1, x i := by
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ i : Fin n, stoppingSetMatrix H μ k i * x i
        = ∑ i : Fin n, if i ∈ k.1 then x i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [stoppingSetMatrix_apply]; split_ifs <;> simp
    _ = ∑ i ∈ k.1, x i := by simp

/-- For any nonnegative vector `x`, `(stoppingSetMatrix H μ *ᵥ x) k` is nonnegative. -/
theorem stoppingSetMatrix_mulVec_nonneg {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ↥(smallStoppingSets H μ)) :
    0 ≤ (stoppingSetMatrix H μ *ᵥ x) k := by
  rw [stoppingSetMatrix_mulVec_apply]; exact Finset.sum_nonneg fun i _ ↦ hx i

/-- For any probability vector `x` (`0 ≤ x i`, `∑ i, x i = 1`),
`(stoppingSetMatrix H μ *ᵥ x) k ≤ 1`. -/
theorem stoppingSetMatrix_mulVec_le_one {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ)
    {x : Fin n → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (k : ↥(smallStoppingSets H μ)) : (stoppingSetMatrix H μ *ᵥ x) k ≤ 1 := by
  rw [stoppingSetMatrix_mulVec_apply]
  exact (Finset.sum_le_univ_sum_of_nonneg hx_nonneg).trans_eq hx_sum

/-- Merkle-proof stopping-set incidence matrix `Δ^(j) = min(Π^(j) * A^(j), 1)` entrywise,
of size `|Ψ_j| × n_l`. -/
noncomputable def merkleStoppingMatrix (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ) :
    Matrix ↥(smallStoppingSets H μ) (Fin P.nBase) ℝ :=
  Matrix.of fun k i ↦ min ((stoppingSetMatrix H μ * P.layerSampleMatrix j) k i) 1

/-- Definitional expansion of `merkleStoppingMatrix`. -/
theorem merkleStoppingMatrix_def (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ) :
    merkleStoppingMatrix P j H μ =
      Matrix.of fun k i ↦ min ((stoppingSetMatrix H μ * P.layerSampleMatrix j) k i) 1 := rfl

/-- Entry evaluation of `merkleStoppingMatrix`. -/
@[simp, grind =] theorem merkleStoppingMatrix_apply (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin P.nBase) :
    merkleStoppingMatrix P j H μ k i =
      min ((stoppingSetMatrix H μ * P.layerSampleMatrix j) k i) 1 := rfl

private lemma layerSampleMatrix_eq_zero_or_one (P : CMTLayout) (j : Fin P.layers)
    (v : Fin (P.layerLen j)) (i : Fin P.nBase) :
    P.layerSampleMatrix j v i = 0 ∨ P.layerSampleMatrix j v i = 1 := by
  rw [P.layerSampleMatrix_apply]; split_ifs <;> simp

/-- Exact indicator characterization of `merkleStoppingMatrix`: entry `(k, i)` is `1` iff
some variable node `v ∈ k.1` is sampled by base-layer symbol `i` (`A^(j)_{v i} = 1`). -/
theorem merkleStoppingMatrix_apply_eq (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin P.nBase) :
    merkleStoppingMatrix P j H μ k i =
      if ∃ v ∈ k.1, P.layerSampleMatrix j v i = 1 then 1 else 0 := by
  classical
  have hmul : (stoppingSetMatrix H μ * P.layerSampleMatrix j) k i =
      ∑ v ∈ k.1, P.layerSampleMatrix j v i := by
    rw [Matrix.mul_apply]
    calc
      ∑ v : Fin (P.layerLen j), stoppingSetMatrix H μ k v * P.layerSampleMatrix j v i
          = ∑ v : Fin (P.layerLen j), if v ∈ k.1 then P.layerSampleMatrix j v i else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by rw [stoppingSetMatrix_apply]; split_ifs <;> simp
      _ = ∑ v ∈ k.1, P.layerSampleMatrix j v i := by simp
  rw [merkleStoppingMatrix_apply, hmul]
  by_cases hex : ∃ v ∈ k.1, P.layerSampleMatrix j v i = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hex)]
    rcases hex with ⟨v₀, hv₀, hv₀_eq⟩
    exact min_eq_right <| hv₀_eq.symm.trans_le
      (Finset.single_le_sum (fun v _ ↦ P.layerSampleMatrix_nonneg j v i) hv₀)
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)]
    have hzero : ∑ v ∈ k.1, P.layerSampleMatrix j v i = 0 :=
      Finset.sum_eq_zero fun v hv ↦ (layerSampleMatrix_eq_zero_or_one P j v i).elim id
        fun h1 ↦ False.elim (hex ⟨v, hv, h1⟩)
    rw [hzero]; norm_num

/-- Intermediate-layer specialization of `merkleStoppingMatrix_apply_eq`: for `j.1 + 1 < P.layers`,
entry `(k, i)` is `1` iff `k.1` intersects the layer-`j` Merkle proof `P.merkleProofAt j i`. -/
theorem merkleStoppingMatrix_apply_lt (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 < P.layers) (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin P.nBase) :
    merkleStoppingMatrix P j H μ k i =
      if ∃ v ∈ k.1, v ∈ P.merkleProofAt j i then 1 else 0 := by
  classical
  rw [merkleStoppingMatrix_apply_eq]
  have hiff : (∃ v ∈ k.1, P.layerSampleMatrix j v i = 1) ↔
      ∃ v ∈ k.1, v ∈ P.merkleProofAt j i :=
    exists_congr fun v ↦ and_congr_right fun _ ↦ by
      rw [P.layerSampleMatrix_apply_lt hj, P.mem_merkleProofAt]; split_ifs with h <;> simp [h]
  simp only [hiff]

/-- Base-layer identification: when `j.1 + 1 = P.layers`, `merkleStoppingMatrix` agrees
entrywise with `stoppingSetMatrix`. -/
theorem merkleStoppingMatrix_apply_last (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 = P.layers) (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin P.nBase) :
    merkleStoppingMatrix P j H μ k i =
      stoppingSetMatrix H μ k ⟨i.1, (P.layerLen_of_succ_eq hj).symm ▸ i.2⟩ := by
  classical
  rw [merkleStoppingMatrix_apply_eq, stoppingSetMatrix_apply]
  let v₀ : Fin (P.layerLen j) := ⟨i.1, (P.layerLen_of_succ_eq hj).symm ▸ i.2⟩
  have hiff : (∃ v ∈ k.1, P.layerSampleMatrix j v i = 1) ↔ v₀ ∈ k.1 := by
    refine ⟨fun ⟨v, hv, hv1⟩ ↦ ?_, fun hv₀ ↦ ⟨v₀, hv₀, by
      rw [P.layerSampleMatrix_apply_last hj]; simp [v₀]⟩⟩
    rw [P.layerSampleMatrix_apply_last hj] at hv1
    have hveq : v.1 = i.1 := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at hv1; norm_num at hv1
    exact (Fin.ext hveq : v = v₀) ▸ hv
  simp only [hiff]; rfl

/-- Base-layer specialization of `merkleStoppingMatrix *ᵥ x` at `P.lastLayer`. -/
theorem merkleStoppingMatrix_last_mulVec_apply (P : CMTLayout)
    (H : Matrix ρ (Fin (P.layerLen P.lastLayer)) F) (μ : ℕ)
    (x : Fin P.nBase → ℝ) (k : ↥(smallStoppingSets H μ)) :
    (merkleStoppingMatrix P P.lastLayer H μ *ᵥ x) k =
      (stoppingSetMatrix H μ *ᵥ
        fun v : Fin (P.layerLen P.lastLayer) ↦ x ⟨v.1, P.layerLen_last ▸ v.2⟩) k := by
  have hj : P.lastLayer.1 + 1 = P.layers := by
    have := P.layers_pos; simp only [CMTLayout.coe_lastLayer]; omega
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  let e : Fin P.nBase ≃ Fin (P.layerLen P.lastLayer) :=
    Fin.castOrderIso P.layerLen_last.symm |>.toEquiv
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have he : e.symm v = ⟨v.1, P.layerLen_last ▸ v.2⟩ := rfl
  rw [he, merkleStoppingMatrix_apply_last P hj H μ k]

/-- Every entry of `merkleStoppingMatrix` is nonnegative. -/
theorem merkleStoppingMatrix_nonneg (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin P.nBase) :
    0 ≤ merkleStoppingMatrix P j H μ k i := by
  rw [merkleStoppingMatrix_apply_eq]; split_ifs <;> norm_num

/-- Every entry of `merkleStoppingMatrix` is at most `1`. -/
theorem merkleStoppingMatrix_le_one (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    (k : ↥(smallStoppingSets H μ)) (i : Fin P.nBase) :
    merkleStoppingMatrix P j H μ k i ≤ 1 := by
  rw [merkleStoppingMatrix_apply_eq]; split_ifs <;> norm_num

/-- For any nonnegative vector `x`, `(merkleStoppingMatrix P j H μ *ᵥ x) k` is nonnegative. -/
theorem merkleStoppingMatrix_mulVec_nonneg (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    {x : Fin P.nBase → ℝ} (hx : ∀ i, 0 ≤ x i) (k : ↥(smallStoppingSets H μ)) :
    0 ≤ (merkleStoppingMatrix P j H μ *ᵥ x) k := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (merkleStoppingMatrix_nonneg P j H μ k i) (hx i)

/-- For any probability vector `x` (`0 ≤ x i`, `∑ i, x i = 1`),
`(merkleStoppingMatrix P j H μ *ᵥ x) k ≤ 1`. -/
theorem merkleStoppingMatrix_mulVec_le_one (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    {x : Fin P.nBase → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin P.nBase, x i = 1)
    (k : ↥(smallStoppingSets H μ)) :
    (merkleStoppingMatrix P j H μ *ᵥ x) k ≤ 1 := by
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ i : Fin P.nBase, merkleStoppingMatrix P j H μ k i * x i
        ≤ ∑ i : Fin P.nBase, 1 * x i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (merkleStoppingMatrix_le_one P j H μ k i) (hx_nonneg i)
    _ = 1 := by simp [hx_sum]

end StoppingSetMatrices

/-! ### 2. Sampling Strategies and `PMF.pi` Failure Probabilities -/

section SamplingAndFailureProb

/-- A base-layer sampling probability distribution `x : Fin n → ℝ`: `x i ≥ 0` and `∑ i, x i = 1`. -/
def IsBaseSamplingDist {n : ℕ} (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- Definitional expansion of `IsBaseSamplingDist`. -/
theorem isBaseSamplingDist_def {n : ℕ} (x : Fin n → ℝ) :
    IsBaseSamplingDist x = ((∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1) := rfl

/-- Characterization of `IsBaseSamplingDist`. -/
@[simp, grind =] theorem isBaseSamplingDist_iff {n : ℕ} (x : Fin n → ℝ) :
    IsBaseSamplingDist x ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- Every coordinate of a base sampling distribution is nonnegative. -/
theorem IsBaseSamplingDist.nonneg {n : ℕ} {x : Fin n → ℝ} (hx : IsBaseSamplingDist x)
    (i : Fin n) : 0 ≤ x i := hx.1 i

/-- Coordinates of a base sampling distribution sum to `1`. -/
theorem IsBaseSamplingDist.sum_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : IsBaseSamplingDist x) :
    ∑ i, x i = 1 := hx.2

/-- Every coordinate of a base sampling distribution is at most `1`. -/
theorem IsBaseSamplingDist.le_one {n : ℕ} {x : Fin n → ℝ} (hx : IsBaseSamplingDist x)
    (i : Fin n) : x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hx.nonneg j) (Finset.mem_univ i)).trans_eq hx.sum_eq_one

/-- Base-layer sampling strategy `(x, β_l)`: `0 ≤ β_l ≤ x i ≤ 1` for all `i` and `∑ i, x i = 1`. -/
def IsBaseSamplingStrategy {n : ℕ} (x : Fin n → ℝ) (βL : ℝ) : Prop :=
  (∀ i, βL ≤ x i ∧ x i ≤ 1) ∧ 0 ≤ βL ∧ ∑ i, x i = 1

/-- Definitional expansion of `IsBaseSamplingStrategy`. -/
theorem isBaseSamplingStrategy_def {n : ℕ} (x : Fin n → ℝ) (βL : ℝ) :
    IsBaseSamplingStrategy x βL = ((∀ i, βL ≤ x i ∧ x i ≤ 1) ∧ 0 ≤ βL ∧ ∑ i, x i = 1) := rfl

/-- Characterization of `IsBaseSamplingStrategy`. -/
@[simp, grind =] theorem isBaseSamplingStrategy_iff {n : ℕ} (x : Fin n → ℝ) (βL : ℝ) :
    IsBaseSamplingStrategy x βL ↔ (∀ i, βL ≤ x i ∧ x i ≤ 1) ∧ 0 ≤ βL ∧ ∑ i, x i = 1 := Iff.rfl

/-- Lower bound `β_l ≤ x i` for a base-layer sampling strategy. -/
theorem IsBaseSamplingStrategy.le_coord {n : ℕ} {x : Fin n → ℝ} {βL : ℝ}
    (h : IsBaseSamplingStrategy x βL) (i : Fin n) : βL ≤ x i := (h.1 i).1

/-- Upper bound `x i ≤ 1` for a base-layer sampling strategy. -/
theorem IsBaseSamplingStrategy.coord_le_one {n : ℕ} {x : Fin n → ℝ} {βL : ℝ}
    (h : IsBaseSamplingStrategy x βL) (i : Fin n) : x i ≤ 1 := (h.1 i).2

/-- Nonnegativity `0 ≤ β_l` for a base-layer sampling strategy. -/
theorem IsBaseSamplingStrategy.nonneg_beta {n : ℕ} {x : Fin n → ℝ} {βL : ℝ}
    (h : IsBaseSamplingStrategy x βL) : 0 ≤ βL := h.2.1

/-- Total probability `∑ i, x i = 1` for a base-layer sampling strategy. -/
theorem IsBaseSamplingStrategy.sum_eq_one {n : ℕ} {x : Fin n → ℝ} {βL : ℝ}
    (h : IsBaseSamplingStrategy x βL) : ∑ i, x i = 1 := h.2.2

/-- Every base-layer sampling strategy induces a valid `IsBaseSamplingDist`. -/
theorem IsBaseSamplingStrategy.to_isBaseSamplingDist {n : ℕ} {x : Fin n → ℝ} {βL : ℝ}
    (h : IsBaseSamplingStrategy x βL) : IsBaseSamplingDist x :=
  ⟨fun i ↦ h.nonneg_beta.trans (h.le_coord i), h.sum_eq_one⟩

/-- When `0 < n`, the minimum sampling parameter satisfies `β_l ≤ 1`. -/
theorem IsBaseSamplingStrategy.beta_le_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {βL : ℝ}
    (h : IsBaseSamplingStrategy x βL) : βL ≤ 1 :=
  (h.le_coord ⟨0, hn⟩).trans (h.coord_le_one ⟨0, hn⟩)

/-- Multi-layer sampling strategy `(x, β)`: `(x, β^{(l)})` is a base sampling strategy,
`0 ≤ β^{(j)}` for all `j`, and `β^{(j)} ≤ (A^{(j)} *ᵥ x) k` for every intermediate layer `j < l`
and symbol `k`. -/
def IsLayerSamplingStrategy (P : CMTLayout) (x : Fin P.nBase → ℝ) (β : Fin P.layers → ℝ) : Prop :=
  IsBaseSamplingStrategy x (β P.lastLayer) ∧ (∀ j, 0 ≤ β j) ∧
    ∀ (j : Fin P.layers), j.1 + 1 < P.layers → ∀ (k : Fin (P.layerLen j)),
      β j ≤ (P.layerSampleMatrix j *ᵥ x) k

/-- Definitional expansion of `IsLayerSamplingStrategy`. -/
theorem isLayerSamplingStrategy_def (P : CMTLayout) (x : Fin P.nBase → ℝ) (β : Fin P.layers → ℝ) :
    IsLayerSamplingStrategy P x β =
      (IsBaseSamplingStrategy x (β P.lastLayer) ∧ (∀ j, 0 ≤ β j) ∧
        ∀ (j : Fin P.layers), j.1 + 1 < P.layers → ∀ (k : Fin (P.layerLen j)),
          β j ≤ (P.layerSampleMatrix j *ᵥ x) k) := rfl

/-- Characterization of `IsLayerSamplingStrategy`. -/
@[simp, grind =] theorem isLayerSamplingStrategy_iff (P : CMTLayout) (x : Fin P.nBase → ℝ)
    (β : Fin P.layers → ℝ) :
    IsLayerSamplingStrategy P x β ↔
      IsBaseSamplingStrategy x (β P.lastLayer) ∧ (∀ j, 0 ≤ β j) ∧
        ∀ (j : Fin P.layers), j.1 + 1 < P.layers → ∀ (k : Fin (P.layerLen j)),
          β j ≤ (P.layerSampleMatrix j *ᵥ x) k := Iff.rfl

/-- Projection to the base-layer sampling strategy. -/
theorem IsLayerSamplingStrategy.to_isBaseSamplingStrategy {P : CMTLayout} {x : Fin P.nBase → ℝ}
    {β : Fin P.layers → ℝ} (h : IsLayerSamplingStrategy P x β) :
    IsBaseSamplingStrategy x (β P.lastLayer) := h.1

/-- Projection to `IsBaseSamplingDist`. -/
theorem IsLayerSamplingStrategy.to_isBaseSamplingDist {P : CMTLayout} {x : Fin P.nBase → ℝ}
    {β : Fin P.layers → ℝ} (h : IsLayerSamplingStrategy P x β) :
    IsBaseSamplingDist x := h.1.to_isBaseSamplingDist

/-- Every layer parameter `β j` is nonnegative. -/
theorem IsLayerSamplingStrategy.nonneg_beta {P : CMTLayout} {x : Fin P.nBase → ℝ}
    {β : Fin P.layers → ℝ} (h : IsLayerSamplingStrategy P x β) (j : Fin P.layers) :
    0 ≤ β j := h.2.1 j

/-- Layer lower bound `β j ≤ (A^(j) *ᵥ x) k` holds at **all** layers `j : Fin P.layers`,
including `j = P.lastLayer`. -/
theorem IsLayerSamplingStrategy.le_layerSampleMatrix_mulVec {P : CMTLayout}
    {x : Fin P.nBase → ℝ} {β : Fin P.layers → ℝ} (h : IsLayerSamplingStrategy P x β)
    (j : Fin P.layers) (k : Fin (P.layerLen j)) :
    β j ≤ (P.layerSampleMatrix j *ᵥ x) k := by
  by_cases hj : j.1 + 1 < P.layers
  · exact h.2.2 j hj k
  · have hj_eq : j.1 + 1 = P.layers := by omega
    have hj_last : j = P.lastLayer := Fin.ext (by simp only [CMTLayout.coe_lastLayer]; omega)
    have hβ := h.to_isBaseSamplingStrategy.le_coord ⟨k.1, (P.layerLen_of_succ_eq hj_eq) ▸ k.2⟩
    rw [P.layerSampleMatrix_mulVec_last hj_eq x k]
    exact (congrArg β hj_last).trans_le hβ

/-- Every layer parameter `β j` satisfies `β j ≤ 1`. -/
theorem IsLayerSamplingStrategy.beta_le_one {P : CMTLayout} {x : Fin P.nBase → ℝ}
    {β : Fin P.layers → ℝ} (h : IsLayerSamplingStrategy P x β) (j : Fin P.layers) :
    β j ≤ 1 :=
  (h.le_layerSampleMatrix_mulVec j ⟨0, P.layerLen_pos j⟩).trans
    (P.layerSampleMatrix_mulVec_le_one j h.to_isBaseSamplingDist.nonneg
      h.to_isBaseSamplingDist.sum_eq_one ⟨0, P.layerLen_pos j⟩)

/-- Alternative characterization of `IsLayerSamplingStrategy` extending the matrix-vector
inequality to all layers `j : Fin P.layers`. -/
theorem isLayerSamplingStrategy_iff_forall_layers (P : CMTLayout) (x : Fin P.nBase → ℝ)
    (β : Fin P.layers → ℝ) :
    IsLayerSamplingStrategy P x β ↔
      IsBaseSamplingStrategy x (β P.lastLayer) ∧ (∀ j, 0 ≤ β j) ∧
        ∀ (j : Fin P.layers) (k : Fin (P.layerLen j)), β j ≤ (P.layerSampleMatrix j *ᵥ x) k :=
  ⟨fun h ↦ ⟨h.1, h.2.1, fun j k ↦ h.le_layerSampleMatrix_mulVec j k⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun j _ k ↦ h3 j k⟩⟩

/-- Canonical `PMF` on `Fin n` induced by a base-layer sampling distribution `x`. -/
noncomputable def baseSamplePMF {n : ℕ} (x : Fin n → ℝ) (hx : IsBaseSamplingDist x) : PMF (Fin n) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (x i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hx.nonneg i), hx.sum_eq_one, ENNReal.ofReal_one])

/-- Definitional expansion of `baseSamplePMF`. -/
theorem baseSamplePMF_def {n : ℕ} (x : Fin n → ℝ) (hx : IsBaseSamplingDist x) :
    baseSamplePMF x hx = PMF.ofFintype (fun i ↦ ENNReal.ofReal (x i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hx.nonneg i), hx.sum_eq_one,
        ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `baseSamplePMF`. -/
@[simp, grind =] theorem baseSamplePMF_apply {n : ℕ} (x : Fin n → ℝ) (hx : IsBaseSamplingDist x)
    (i : Fin n) : baseSamplePMF x hx i = ENNReal.ofReal (x i) := rfl

/-- Real-valued probability of index `i` under `baseSamplePMF x hx`. -/
@[grind =] theorem toReal_baseSamplePMF_apply {n : ℕ} (x : Fin n → ℝ)
    (hx : IsBaseSamplingDist x) (i : Fin n) : (baseSamplePMF x hx i).toReal = x i := by
  rw [baseSamplePMF_apply, ENNReal.toReal_ofReal (hx.nonneg i)]

/-- `s`-fold i.i.d. sampling-with-replacement distribution `PMF.pi` over `Fin s → Fin n`. -/
noncomputable def iidSamplePMF {n : ℕ} (x : Fin n → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) : PMF (Fin s → Fin n) :=
  PMF.pi (fun _ ↦ baseSamplePMF x hx)

/-- Definitional expansion of `iidSamplePMF`. -/
theorem iidSamplePMF_def {n : ℕ} (x : Fin n → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ) :
    iidSamplePMF x hx s = PMF.pi (fun _ ↦ baseSamplePMF x hx) := rfl

/-- Pointwise evaluation of `iidSamplePMF`. -/
@[simp, grind =] theorem iidSamplePMF_apply {n : ℕ} (x : Fin n → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (w : Fin s → Fin n) :
    iidSamplePMF x hx s w = ∏ t : Fin s, ENNReal.ofReal (x (w t)) := by
  rw [iidSamplePMF_def, PMF.pi_apply]; simp

/-- Real-valued probability of sample tuple `w` under `iidSamplePMF`. -/
@[grind =] theorem toReal_iidSamplePMF_apply {n : ℕ} (x : Fin n → ℝ)
    (hx : IsBaseSamplingDist x) (s : ℕ) (w : Fin s → Fin n) :
    (iidSamplePMF x hx s w).toReal = ∏ t : Fin s, x (w t) := by
  rw [iidSamplePMF_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun t _ ↦ ENNReal.toReal_ofReal (hx.nonneg (w t))

/-- Predicate asserting that requesting base-layer symbol `i` samples at least one variable node
in `ψ : Finset (Fin (P.layerLen j))`. -/
def layerHitByBase (P : CMTLayout) (j : Fin P.layers) (ψ : Finset (Fin (P.layerLen j)))
    (i : Fin P.nBase) : Prop :=
  ∃ v ∈ ψ, P.layerSampleMatrix j v i = 1

/-- Definitional expansion of `layerHitByBase`. -/
theorem layerHitByBase_def (P : CMTLayout) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) (i : Fin P.nBase) :
    layerHitByBase P j ψ i = ∃ v ∈ ψ, P.layerSampleMatrix j v i = 1 := rfl

/-- Characterization of `layerHitByBase`. -/
@[simp, grind =] theorem layerHitByBase_iff (P : CMTLayout) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) (i : Fin P.nBase) :
    layerHitByBase P j ψ i ↔ ∃ v ∈ ψ, P.layerSampleMatrix j v i = 1 := Iff.rfl

/-- At an intermediate layer `j.1 + 1 < P.layers`, base-layer symbol `i` hits `ψ` iff `ψ`
intersects the Merkle proof `P.merkleProofAt j i`. -/
theorem layerHitByBase_lt_iff (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 < P.layers)
    (ψ : Finset (Fin (P.layerLen j))) (i : Fin P.nBase) :
    layerHitByBase P j ψ i ↔ ∃ v ∈ ψ, v ∈ P.merkleProofAt j i :=
  exists_congr fun v ↦ and_congr_right fun _ ↦ by
    rw [P.layerSampleMatrix_apply_lt hj, P.mem_merkleProofAt]; split_ifs with h <;> simp [h]

/-- At the base layer (`j.1 + 1 = P.layers`), base-layer symbol `i` hits `ψ` iff its
corresponding index lies in `ψ`. -/
theorem layerHitByBase_last_iff (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 = P.layers)
    (ψ : Finset (Fin (P.layerLen j))) (i : Fin P.nBase) :
    layerHitByBase P j ψ i ↔ ⟨i.1, (P.layerLen_of_succ_eq hj).symm ▸ i.2⟩ ∈ ψ := by
  let v₀ : Fin (P.layerLen j) := ⟨i.1, (P.layerLen_of_succ_eq hj).symm ▸ i.2⟩
  refine ⟨fun ⟨v, hv, hv1⟩ ↦ ?_, fun hv₀ ↦ ⟨v₀, hv₀, by
    rw [P.layerSampleMatrix_apply_last hj]; simp [v₀]⟩⟩
  rw [P.layerSampleMatrix_apply_last hj] at hv1
  have hveq : v.1 = i.1 := by
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)] at hv1; norm_num at hv1
  have hv_eq : v = v₀ := Fin.ext hveq
  rw [hv_eq] at hv; exact hv

/-- Decidable reduction of `layerHitByBase` to finite index comparisons. -/
theorem layerHitByBase_iff_decidable_cond (P : CMTLayout) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) (i : Fin P.nBase) :
    (∃ v ∈ ψ, if j.1 + 1 < P.layers then
        v = P.merkleDataPos j i ∨ v = P.merkleParityPos j i else v.1 = i.1) ↔
      layerHitByBase P j ψ i := by
  by_cases hj : j.1 + 1 < P.layers
  · simp only [hj, ↓reduceIte, layerHitByBase_lt_iff P hj, P.mem_merkleProofAt]
  · have hj_eq : j.1 + 1 = P.layers := by omega
    simp only [hj, ↓reduceIte, layerHitByBase_last_iff P hj_eq]
    refine ⟨fun ⟨v, hv, hveq⟩ ↦ (Fin.ext hveq : v = ⟨i.1, _⟩) ▸ hv,
      fun hmem ↦ ⟨⟨i.1, (P.layerLen_of_succ_eq hj_eq).symm ▸ i.2⟩, hmem, rfl⟩⟩

/-- Computable decidability instance for `layerHitByBase`. -/
instance instDecidablePredLayerHitByBase (P : CMTLayout) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) : DecidablePred (layerHitByBase P j ψ) :=
  fun i ↦ decidable_of_iff _ (layerHitByBase_iff_decidable_cond P j ψ i)

/-- Failure probability `P^{(j)}_f(s; ψ)` that `s` i.i.d. base-layer draws from `baseSamplePMF`
all miss the layer-`j` stopping set `ψ`. -/
noncomputable def singleStoppingFailureProb (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (ψ : Finset (Fin (P.layerLen j))) : ℝ :=
  ((iidSamplePMF x hx s).toOuterMeasure
    {w : Fin s → Fin P.nBase | ∀ t : Fin s, ¬ layerHitByBase P j ψ (w t)}).toReal

/-- Definitional expansion of `singleStoppingFailureProb`. -/
theorem singleStoppingFailureProb_def (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (ψ : Finset (Fin (P.layerLen j))) :
    singleStoppingFailureProb P j x hx s ψ =
      ((iidSamplePMF x hx s).toOuterMeasure
        {w : Fin s → Fin P.nBase | ∀ t : Fin s, ¬ layerHitByBase P j ψ (w t)}).toReal := rfl

/-- Nonnegativity of `singleStoppingFailureProb`. -/
theorem singleStoppingFailureProb_nonneg (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (ψ : Finset (Fin (P.layerLen j))) : 0 ≤ singleStoppingFailureProb P j x hx s ψ :=
  ENNReal.toReal_nonneg

/-- Upper bound `singleStoppingFailureProb ≤ 1`. -/
theorem singleStoppingFailureProb_le_one (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (ψ : Finset (Fin (P.layerLen j))) : singleStoppingFailureProb P j x hx s ψ ≤ 1 := by
  rw [singleStoppingFailureProb_def, PMF.toOuterMeasure_apply_fintype]
  refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
  calc
    ∑ w : Fin s → Fin P.nBase,
        ({w' : Fin s → Fin P.nBase | ∀ t : Fin s, ¬ layerHitByBase P j ψ (w' t)}).indicator
          (iidSamplePMF x hx s) w
        ≤ ∑ w : Fin s → Fin P.nBase, iidSamplePMF x hx s w :=
      Finset.sum_le_sum fun w _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl
    _ = 1 := (tsum_fintype _).symm.trans (iidSamplePMF x hx s).tsum_coe

/-- Exact product factorization of `singleStoppingFailureProb`:
`P^{(j)}_f(s; ψ) = (1 - ∑_{i : layerHitByBase P j ψ i} x i)^s`. -/
theorem singleStoppingFailureProb_eq (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (ψ : Finset (Fin (P.layerLen j))) :
    singleStoppingFailureProb P j x hx s ψ =
      (1 - ∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i) ^ s := by
  let E : Set (Fin s → Fin P.nBase) :=
    {w : Fin s → Fin P.nBase | ∀ t : Fin s, ¬ layerHitByBase P j ψ (w t)}
  let f : Fin P.nBase → ℝ := fun i ↦ if ¬ layerHitByBase P j ψ i then x i else 0
  have hsum_split : (∑ i : Fin P.nBase with ¬ layerHitByBase P j ψ i, x i) =
      1 - ∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin P.nBase))) (p := fun i ↦ layerHitByBase P j ψ i) (f := x)
    rw [hx.sum_eq_one] at hpart; linarith
  calc
    singleStoppingFailureProb P j x hx s ψ
        = (∑ w : Fin s → Fin P.nBase, E.indicator (iidSamplePMF x hx s) w).toReal := by
          rw [singleStoppingFailureProb_def, PMF.toOuterMeasure_apply_fintype]
    _ = ∑ w : Fin s → Fin P.nBase, (E.indicator (iidSamplePMF x hx s) w).toReal :=
          ENNReal.toReal_sum fun w _ ↦
            (Set.indicator_eq_zero_or_self (s := E) (f := iidSamplePMF x hx s) w).elim
              (fun h0 ↦ by simp [h0]) fun h1 ↦ h1 ▸ (iidSamplePMF x hx s).apply_ne_top w
    _ = ∑ w : Fin s → Fin P.nBase, ∏ t : Fin s, f (w t) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : ∀ t : Fin s, ¬ layerHitByBase P j ψ (w t)
          · rw [Set.indicator_of_mem hw, toReal_iidSamplePMF_apply]
            refine Finset.prod_congr rfl fun t _ ↦ ?_
            dsimp [f]; exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (hw t))).symm
          · rw [Set.indicator_of_notMem hw, ENNReal.toReal_zero]
            push Not at hw; rcases hw with ⟨t₀, ht₀⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ t₀)
              (by simp only [f, ht₀, not_true_eq_false, ↓reduceIte])).symm
    _ = ∏ _t : Fin s, ∑ i : Fin P.nBase, f i := (Fintype.prod_sum fun _ i ↦ f i).symm
    _ = (∑ i : Fin P.nBase with ¬ layerHitByBase P j ψ i, x i) ^ s := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [f, Finset.sum_filter]
    _ = (1 - ∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i) ^ s := by rw [hsum_split]

/-- Base-layer specialization of `singleStoppingFailureProb_eq`. -/
theorem singleStoppingFailureProb_base_eq (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 = P.layers) (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (ψ : Finset (Fin (P.layerLen j))) :
    singleStoppingFailureProb P j x hx s ψ =
      (1 - ∑ v ∈ ψ, x ⟨v.1, (P.layerLen_of_succ_eq hj) ▸ v.2⟩) ^ s := by
  rw [singleStoppingFailureProb_eq]
  congr 2
  let e : Fin P.nBase ≃ Fin (P.layerLen j) :=
    Fin.castOrderIso (P.layerLen_of_succ_eq hj).symm |>.toEquiv
  have hfilter : (∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i) =
      ∑ i : Fin P.nBase with e i ∈ ψ, x i := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : layerHitByBase P j ψ i
    · have hi' : e i ∈ ψ := (layerHitByBase_last_iff P hj ψ i).mp hi
      simp only [hi, ↓reduceIte, hi']
    · have hi' : e i ∉ ψ := fun h ↦ hi ((layerHitByBase_last_iff P hj ψ i).mpr h)
      simp only [hi, ↓reduceIte, hi']
  rw [hfilter, Finset.sum_filter, ← e.symm.sum_comp]
  calc
    ∑ v : Fin (P.layerLen j), (if e (e.symm v) ∈ ψ then x (e.symm v) else 0)
        = ∑ v : Fin (P.layerLen j),
            if v ∈ ψ then x ⟨v.1, (P.layerLen_of_succ_eq hj) ▸ v.2⟩ else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by rw [e.apply_symm_apply]; rfl
    _ = ∑ v ∈ ψ, x ⟨v.1, (P.layerLen_of_succ_eq hj) ▸ v.2⟩ := by simp

/-- `stoppingSetMatrix` specialization of `singleStoppingFailureProb` at `P.lastLayer`. -/
theorem singleStoppingFailureProb_base_eq_stoppingSetMatrix {ρ F : Type*} [Zero F] [DecidableEq F]
    (P : CMTLayout) (H : Matrix ρ (Fin (P.layerLen P.lastLayer)) F) (μ : ℕ)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (k : ↥(smallStoppingSets H μ)) :
    singleStoppingFailureProb P P.lastLayer x hx s k.1 =
      (1 - (stoppingSetMatrix H μ *ᵥ
        fun v : Fin (P.layerLen P.lastLayer) ↦ x ⟨v.1, P.layerLen_last ▸ v.2⟩) k) ^ s := by
  have hj : P.lastLayer.1 + 1 = P.layers := by
    have := P.layers_pos; simp only [CMTLayout.coe_lastLayer]; omega
  rw [singleStoppingFailureProb_base_eq P hj x hx s k.1, stoppingSetMatrix_mulVec_apply]

/-- `merkleStoppingMatrix` specialization of `singleStoppingFailureProb` at any layer `j`. -/
theorem singleStoppingFailureProb_eq_merkleStoppingMatrix {ρ F : Type*} [Zero F] [DecidableEq F]
    (P : CMTLayout) (j : Fin P.layers) (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ)
    (k : ↥(smallStoppingSets H μ)) :
    singleStoppingFailureProb P j x hx s k.1 =
      (1 - (merkleStoppingMatrix P j H μ *ᵥ x) k) ^ s := by
  rw [singleStoppingFailureProb_eq]
  congr 2
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [merkleStoppingMatrix_apply_eq]
  by_cases hi : layerHitByBase P j k.1 i
  · have hex : ∃ v ∈ k.1, P.layerSampleMatrix j v i = 1 := (layerHitByBase_iff P j k.1 i).mp hi
    simp only [hi, ↓reduceIte, hex, one_mul]
  · have hnhex : ¬ ∃ v ∈ k.1, P.layerSampleMatrix j v i = 1 :=
      fun h ↦ hi ((layerHitByBase_iff P j k.1 i).mpr h)
    simp only [hi, ↓reduceIte, hnhex, zero_mul]

/-- Single-draw probability under `baseSamplePMF x hx` that layer-`j` symbol `v` is sampled. -/
noncomputable def layerSymbolHitProb (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (v : Fin (P.layerLen j)) : ℝ :=
  ((baseSamplePMF x hx).toOuterMeasure
    {i : Fin P.nBase | P.layerSampleMatrix j v i = 1}).toReal

/-- Definitional expansion of `layerSymbolHitProb`. -/
theorem layerSymbolHitProb_def (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (v : Fin (P.layerLen j)) :
    layerSymbolHitProb P j x hx v =
      ((baseSamplePMF x hx).toOuterMeasure
        {i : Fin P.nBase | P.layerSampleMatrix j v i = 1}).toReal := rfl

/-- Exact single-symbol marginal hit probability:
`layerSymbolHitProb P j x hx v = (A^(j) *ᵥ x) v`. -/
theorem layerSymbolHitProb_eq (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (v : Fin (P.layerLen j)) :
    layerSymbolHitProb P j x hx v = (P.layerSampleMatrix j *ᵥ x) v := by
  classical
  let E : Set (Fin P.nBase) := {i : Fin P.nBase | P.layerSampleMatrix j v i = 1}
  calc
    layerSymbolHitProb P j x hx v
        = (∑ i : Fin P.nBase, E.indicator (baseSamplePMF x hx) i).toReal := by
          rw [layerSymbolHitProb_def, PMF.toOuterMeasure_apply_fintype]
    _ = ∑ i : Fin P.nBase, (E.indicator (baseSamplePMF x hx) i).toReal :=
          ENNReal.toReal_sum fun i _ ↦
            (Set.indicator_eq_zero_or_self (s := E) (f := baseSamplePMF x hx) i).elim
              (fun h0 ↦ by simp [h0]) fun h1 ↦ h1 ▸ (baseSamplePMF x hx).apply_ne_top i
    _ = ∑ i : Fin P.nBase, P.layerSampleMatrix j v i * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : P.layerSampleMatrix j v i = 1
          · rw [Set.indicator_of_mem hi, toReal_baseSamplePMF_apply, hi, one_mul]
          · rw [Set.indicator_of_notMem hi, ENNReal.toReal_zero]
            rcases layerSampleMatrix_eq_zero_or_one P j v i with h0 | h1
            · rw [h0, zero_mul]
            · exact False.elim (hi h1)
    _ = (P.layerSampleMatrix j *ᵥ x) v := by rw [P.layerSampleMatrix_mulVec_apply]

/-- Single-symbol specialization of `singleStoppingFailureProb` at `{v}`. -/
theorem singleStoppingFailureProb_singleton_eq (P : CMTLayout) (j : Fin P.layers)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ) (v : Fin (P.layerLen j)) :
    singleStoppingFailureProb P j x hx s {v} = (1 - (P.layerSampleMatrix j *ᵥ x) v) ^ s := by
  rw [singleStoppingFailureProb_eq, P.layerSampleMatrix_mulVec_apply, Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : layerHitByBase P j {v} i ↔ P.layerSampleMatrix j v i = 1 := by
    simp [layerHitByBase_iff]
  rcases layerSampleMatrix_eq_zero_or_one P j v i with h0 | h1
  · have hnot : ¬ layerHitByBase P j {v} i := by rw [hiff, h0]; norm_num
    simp only [hnot, h0, ↓reduceIte, zero_mul]
  · have hyes : layerHitByBase P j {v} i := hiff.mpr h1
    simp only [hyes, h1, ↓reduceIte, one_mul]

end SamplingAndFailureProb

/-! ### 3. Medium and Strong Adversary Failure Bounds -/

section AdversaryFailureBounds

variable {ρ F : Type*} [Zero F] [DecidableEq F]

/-- Medium adversary failure probability `P^{(j)}_{(f,med)}(s)` at layer `j`: the worst-case
failure probability over all stopping sets of `H` of size `< μ` (and `0` if none exist). -/
noncomputable def medAdversaryFailureProb (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ) (x : Fin P.nBase → ℝ)
    (hx : IsBaseSamplingDist x) (s : ℕ) : ℝ := by
  classical
  exact if h : (smallStoppingSets H μ).Nonempty then
    (smallStoppingSets H μ).sup' h (fun ψ ↦ singleStoppingFailureProb P j x hx s ψ) else 0

/-- Definitional expansion of `medAdversaryFailureProb`. -/
theorem medAdversaryFailureProb_def (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ) (x : Fin P.nBase → ℝ)
    (hx : IsBaseSamplingDist x) (s : ℕ) :
    medAdversaryFailureProb P j H μ x hx s = by
      classical
      exact if h : (smallStoppingSets H μ).Nonempty then
        (smallStoppingSets H μ).sup' h (fun ψ ↦ singleStoppingFailureProb P j x hx s ψ)
      else 0 := rfl

/-- Nonnegativity of `medAdversaryFailureProb`. -/
theorem medAdversaryFailureProb_nonneg (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ) (x : Fin P.nBase → ℝ)
    (hx : IsBaseSamplingDist x) (s : ℕ) : 0 ≤ medAdversaryFailureProb P j H μ x hx s := by
  classical
  rw [medAdversaryFailureProb_def]
  split_ifs with hne
  · obtain ⟨ψ, hψ⟩ := hne
    exact (singleStoppingFailureProb_nonneg P j x hx s ψ).trans (Finset.le_sup' _ hψ)
  · exact le_rfl

/-- Strong adversary failure probability `P^{(j)}_{(f,str)}(s)` at layer `j`: the worst-case
failure probability over all stopping sets of `H` (and `0` if none exist). -/
noncomputable def strAdversaryFailureProb (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (x : Fin P.nBase → ℝ)
    (hx : IsBaseSamplingDist x) (s : ℕ) : ℝ := by
  classical
  exact if h : (allStoppingSets H).Nonempty then
    (allStoppingSets H).sup' h (fun ψ ↦ singleStoppingFailureProb P j x hx s ψ) else 0

/-- Definitional expansion of `strAdversaryFailureProb`. -/
theorem strAdversaryFailureProb_def (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (x : Fin P.nBase → ℝ)
    (hx : IsBaseSamplingDist x) (s : ℕ) :
    strAdversaryFailureProb P j H x hx s = by
      classical
      exact if h : (allStoppingSets H).Nonempty then
        (allStoppingSets H).sup' h (fun ψ ↦ singleStoppingFailureProb P j x hx s ψ)
      else 0 := rfl

/-- Strong-adversary analytical upper bound `P^{(j)}_{(f,str-bnd)}(s)` at layer `j`:
`(1 - β_j μ_j)^s` at the base layer `j = l` and `(1 - (1/2) β_j μ_j)^s` for `1 ≤ j < l`. -/
noncomputable def strFailureBound (P : CMTLayout) (j : Fin P.layers) (βj : ℝ) (μ s : ℕ) : ℝ :=
  (1 - (if j.1 + 1 < P.layers then (1 / 2 : ℝ) else 1) * βj * (μ : ℝ)) ^ s

/-- Definitional expansion of `strFailureBound`. -/
theorem strFailureBound_def (P : CMTLayout) (j : Fin P.layers) (βj : ℝ) (μ s : ℕ) :
    strFailureBound P j βj μ s =
      (1 - (if j.1 + 1 < P.layers then (1 / 2 : ℝ) else 1) * βj * (μ : ℝ)) ^ s := rfl

/-- Base-layer evaluation of `strFailureBound`. -/
theorem strFailureBound_last (P : CMTLayout) (βL : ℝ) (μ s : ℕ) :
    strFailureBound P P.lastLayer βL μ s = (1 - βL * (μ : ℝ)) ^ s := by
  have hnot : ¬ (P.lastLayer.1 + 1 < P.layers) := by simp only [CMTLayout.coe_lastLayer]; omega
  rw [strFailureBound_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]; simp

/-- Intermediate-layer evaluation of `strFailureBound`. -/
theorem strFailureBound_lt (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 < P.layers)
    (βj : ℝ) (μ s : ℕ) :
    strFailureBound P j βj μ s = (1 - (1 / 2 : ℝ) * βj * (μ : ℝ)) ^ s := by
  simp [strFailureBound_def, hj]

private lemma exists_mem_eq_sup' {α : Type*} (S : Finset α)
    (h : S.Nonempty) (f : α → ℝ) : ∃ a ∈ S, S.sup' h f = f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty h)
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨b, hb, hbeq⟩ := ih hS; rw [Finset.sup'_insert hS]
      rcases le_total (f a) (S.sup' hS f) with hle | hle
      · exact ⟨b, Finset.mem_insert_of_mem hb, (sup_eq_right.mpr hle).trans hbeq⟩
      · exact ⟨a, Finset.mem_insert_self a S, sup_eq_left.mpr hle⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
      exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩

private lemma sup'_pow_eq_pow_sup' {α : Type*} (S : Finset α)
    (h : S.Nonempty) (f : α → ℝ) (hf : ∀ a ∈ S, 0 ≤ f a) (s : ℕ) :
    S.sup' h (fun a ↦ (f a) ^ s) = (S.sup' h f) ^ s := by
  refine le_antisymm
    (Finset.sup'_le h _ fun a ha ↦ pow_le_pow_left₀ (hf a ha) (Finset.le_sup' f ha) s) ?_
  obtain ⟨a₀, ha₀, ha₀_eq⟩ := exists_mem_eq_sup' S h f
  rw [ha₀_eq]; exact Finset.le_sup' (fun a ↦ (f a) ^ s) ha₀

private lemma sup'_subtype_eq {α : Type*} (S : Finset α) (h : S.Nonempty) (g : α → ℝ) :
    S.sup' h g =
      (Finset.univ : Finset ↥S).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨_, h.choose_spec⟩⟩)
        (fun k ↦ g k.1) :=
  le_antisymm
    (Finset.sup'_le h g fun a ha ↦ Finset.le_sup' (fun k : ↥S ↦ g k.1) (Finset.mem_univ ⟨a, ha⟩))
    (Finset.sup'_le _ _ fun k _ ↦ Finset.le_sup' g k.2)

/-- Any-layer medium-adversary failure formula: whenever `smallStoppingSets H μ` is nonempty,
`P^{(j)}_{(f,med)}(s) = (max_k (1 - (Δ^(j) *ᵥ x) k))^s`. -/
theorem layer_medFailureProb_eq (P : CMTLayout) (j : Fin P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ) (hne : (smallStoppingSets H μ).Nonempty)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x) (s : ℕ) :
    medAdversaryFailureProb P j H μ x hx s =
      ((Finset.univ : Finset ↥(smallStoppingSets H μ)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨_, hne.choose_spec⟩⟩)
        (fun k ↦ 1 - (merkleStoppingMatrix P j H μ *ᵥ x) k)) ^ s := by
  classical
  rw [medAdversaryFailureProb_def]
  simp only [hne, ↓reduceDIte, sup'_subtype_eq (smallStoppingSets H μ) hne]
  have hne' : (Finset.univ : Finset ↥(smallStoppingSets H μ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨_, hne.choose_spec⟩⟩
  rw [Finset.sup'_congr hne' rfl fun k _ ↦
    singleStoppingFailureProb_eq_merkleStoppingMatrix P j H μ x hx s k]
  refine sup'_pow_eq_pow_sup' _ _ _ (fun k _ ↦ ?_) s
  exact sub_nonneg.mpr (merkleStoppingMatrix_mulVec_le_one P j H μ hx.nonneg hx.sum_eq_one k)

/-- Base-layer medium-adversary failure formula: whenever `smallStoppingSets H μ` is nonempty and
`(x, β_l)` is a base-layer sampling strategy,
`P^{(l)}_{(f,med)}(s) = (max_k (1 - (Π^(l) *ᵥ x) k))^s`. -/
theorem base_medFailureProb_eq (P : CMTLayout)
    (H : Matrix ρ (Fin (P.layerLen P.lastLayer)) F) (μ : ℕ)
    (hne : (smallStoppingSets H μ).Nonempty) {x : Fin P.nBase → ℝ} {βL : ℝ}
    (hxβ : IsBaseSamplingStrategy x βL) (s : ℕ) :
    medAdversaryFailureProb P P.lastLayer H μ x hxβ.to_isBaseSamplingDist s =
      ((Finset.univ : Finset ↥(smallStoppingSets H μ)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨_, hne.choose_spec⟩⟩)
        (fun k ↦ 1 - (stoppingSetMatrix H μ *ᵥ
          fun v : Fin (P.layerLen P.lastLayer) ↦ x ⟨v.1, P.layerLen_last ▸ v.2⟩) k)) ^ s := by
  rw [layer_medFailureProb_eq P P.lastLayer H μ hne x hxβ.to_isBaseSamplingDist s]
  congr 1
  have hne' : (Finset.univ : Finset ↥(smallStoppingSets H μ)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨_, hne.choose_spec⟩⟩
  exact Finset.sup'_congr hne' rfl fun k _ ↦ by rw [merkleStoppingMatrix_last_mulVec_apply]

/-- Base-layer strong-adversary failure bound: for any base-layer sampling strategy `(x, β_l)`,
`P^{(l)}_{(f,str)}(s) ≤ max(P^{(l)}_{(f,med)}(s), (1 - β_l μ_l)^s)`. -/
theorem base_strFailureProb_le (P : CMTLayout)
    (H : Matrix ρ (Fin (P.layerLen P.lastLayer)) F) (μ : ℕ)
    {x : Fin P.nBase → ℝ} {βL : ℝ} (hxβ : IsBaseSamplingStrategy x βL) (s : ℕ) :
    strAdversaryFailureProb P P.lastLayer H x hxβ.to_isBaseSamplingDist s ≤
      max (medAdversaryFailureProb P P.lastLayer H μ x hxβ.to_isBaseSamplingDist s)
        (strFailureBound P P.lastLayer βL μ s) := by
  classical
  let hx := hxβ.to_isBaseSamplingDist
  rw [strAdversaryFailureProb_def]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun ψ hψ ↦ ?_
    by_cases hlt : ψ.card < μ
    · have hmem : ψ ∈ smallStoppingSets H μ :=
        (mem_smallStoppingSets_iff H μ ψ).mpr ⟨(mem_allStoppingSets_iff H ψ).mp hψ, hlt⟩
      have hsmall_ne : (smallStoppingSets H μ).Nonempty := ⟨ψ, hmem⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [medAdversaryFailureProb_def]; simp only [hsmall_ne, ↓reduceDIte]
      exact Finset.le_sup' (fun ψ' ↦ singleStoppingFailureProb P P.lastLayer x hx s ψ') hmem
    · refine le_trans ?_ (le_max_right _ _)
      have hj : P.lastLayer.1 + 1 = P.layers := by
        have := P.layers_pos; simp only [CMTLayout.coe_lastLayer]; omega
      rw [singleStoppingFailureProb_base_eq P hj x hx s ψ, strFailureBound_last]
      let x' : Fin (P.layerLen P.lastLayer) → ℝ :=
        fun v ↦ x ⟨v.1, (P.layerLen_of_succ_eq hj) ▸ v.2⟩
      have hx'_sum : ∑ v : Fin (P.layerLen P.lastLayer), x' v = 1 := by
        let e : Fin (P.layerLen P.lastLayer) ≃ Fin P.nBase :=
          Fin.castOrderIso (P.layerLen_of_succ_eq hj) |>.toEquiv
        change ∑ v : Fin (P.layerLen P.lastLayer), x (e v) = 1
        rw [e.sum_comp]; exact hx.sum_eq_one
      have hsum_le1 : ∑ v ∈ ψ, x' v ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun v ↦ hx.nonneg _).trans_eq hx'_sum
      have hbeta_le : βL * (μ : ℝ) ≤ ∑ v ∈ ψ, x' v := by
        have hμ : (μ : ℝ) ≤ (ψ.card : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
        calc
          βL * (μ : ℝ) ≤ βL * (ψ.card : ℝ) := mul_le_mul_of_nonneg_left hμ hxβ.nonneg_beta
          _ = ∑ _v ∈ ψ, βL := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ ψ, x' v := Finset.sum_le_sum fun v _ ↦ hxβ.le_coord _
      exact pow_le_pow_left₀ (sub_nonneg.mpr hsum_le1) (sub_le_sub_left hbeta_le 1) s
  · exact le_max_of_le_left (medAdversaryFailureProb_nonneg P P.lastLayer H μ x hx s)

private lemma sum_layerSampleMatrix_mulVec_part_le_hitProb (P : CMTLayout) {j : Fin P.layers}
    (hj : j.1 + 1 < P.layers) (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (ψ ψPart : Finset (Fin (P.layerLen j))) (hsub : ψPart ⊆ ψ)
    (f : Fin P.nBase → Fin (P.layerLen j)) (hf_mem : ∀ i, f i ∈ P.merkleProofAt j i)
    (hf_uniq : ∀ v ∈ ψPart, ∀ i, P.layerSampleMatrix j v i = 1 ↔ f i = v) :
    ∑ v ∈ ψPart, (P.layerSampleMatrix j *ᵥ x) v ≤
      ∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i := by
  have hterm : ∀ v ∈ ψPart,
      (P.layerSampleMatrix j *ᵥ x) v = ∑ i : Fin P.nBase, if f i = v then x i else 0 :=
    fun v hv ↦ by
      rw [P.layerSampleMatrix_mulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hfv : f i = v
      · rw [(hf_uniq v hv i).mpr hfv, ite_eq_left_iff.mpr fun h ↦ False.elim (h hfv), one_mul]
      · have h0 : P.layerSampleMatrix j v i = 0 :=
          (layerSampleMatrix_eq_zero_or_one P j v i).elim id
            fun h1 ↦ False.elim (hfv ((hf_uniq v hv i).mp h1))
        rw [h0, ite_eq_right_iff.mpr fun h ↦ False.elim (hfv h), zero_mul]
  calc
    ∑ v ∈ ψPart, (P.layerSampleMatrix j *ᵥ x) v
        = ∑ i : Fin P.nBase, ∑ v ∈ ψPart, if f i = v then x i else 0 := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    _ = ∑ i : Fin P.nBase, if f i ∈ ψPart then x i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
    _ ≤ ∑ i : Fin P.nBase, if layerHitByBase P j ψ i then x i else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact False.elim (h2 ((layerHitByBase_lt_iff P hj ψ i).mpr ⟨f i, hsub h1, hf_mem i⟩))
          · exact hx.nonneg i
          · exact le_rfl
    _ = ∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i := by simp [Finset.sum_filter]

/-- Intermediate-layer strong-adversary failure bound: for any layer `j` with `j.1 + 1 < P.layers`
and any multi-layer sampling strategy `(x, β)`,
`P^{(j)}_{(f,str)}(s) ≤ max(P^{(j)}_{(f,med)}(s), (1 - (1/2) β_j μ_j)^s)`. -/
theorem layer_strFailureProb_le (P : CMTLayout) {j : Fin P.layers} (hj : j.1 + 1 < P.layers)
    (H : Matrix ρ (Fin (P.layerLen j)) F) (μ : ℕ)
    {x : Fin P.nBase → ℝ} {β : Fin P.layers → ℝ} (hxβ : IsLayerSamplingStrategy P x β) (s : ℕ) :
    strAdversaryFailureProb P j H x hxβ.to_isBaseSamplingDist s ≤
      max (medAdversaryFailureProb P j H μ x hxβ.to_isBaseSamplingDist s)
        (strFailureBound P j (β j) μ s) := by
  classical
  let hx := hxβ.to_isBaseSamplingDist
  rw [strAdversaryFailureProb_def]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun ψ hψ ↦ ?_
    by_cases hlt : ψ.card < μ
    · have hmem : ψ ∈ smallStoppingSets H μ :=
        (mem_smallStoppingSets_iff H μ ψ).mpr ⟨(mem_allStoppingSets_iff H ψ).mp hψ, hlt⟩
      have hsmall_ne : (smallStoppingSets H μ).Nonempty := ⟨ψ, hmem⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [medAdversaryFailureProb_def]; simp only [hsmall_ne, ↓reduceDIte]
      exact Finset.le_sup' (fun ψ' ↦ singleStoppingFailureProb P j x hx s ψ') hmem
    · refine le_trans ?_ (le_max_right _ _)
      rw [singleStoppingFailureProb_eq, strFailureBound_lt P hj]
      have hpart := Finset.sum_filter_add_sum_filter_not (s := ψ)
        (p := fun v : Fin (P.layerLen j) ↦ v.1 < P.dataLen j)
        (f := fun v ↦ (P.layerSampleMatrix j *ᵥ x) v)
      have hnot_eq : ψ.filter (fun v : Fin (P.layerLen j) ↦ ¬ v.1 < P.dataLen j) =
          ψ.filter (fun v : Fin (P.layerLen j) ↦ P.dataLen j ≤ v.1) := by ext v; simp
      rw [hnot_eq] at hpart
      have hD := sum_layerSampleMatrix_mulVec_part_le_hitProb P hj x hx ψ
        (ψ.filter fun v ↦ v.1 < P.dataLen j) (Finset.filter_subset _ _) (P.merkleDataPos j)
        (fun i ↦ (P.mem_merkleProofAt j i _).mpr (Or.inl rfl)) fun v hv i ↦ by
          have hv_lt : v.1 < P.dataLen j := (Finset.mem_filter.mp hv).2
          rw [P.layerSampleMatrix_apply_lt hj]
          have hne_p : v ≠ P.merkleParityPos j i := fun h ↦ by
            have := congrArg Fin.val h; have := P.dataLen_le_merkleParityPos j i; omega
          by_cases hdv : P.merkleDataPos j i = v
          · simp [hdv]
          · have : ¬ (v = P.merkleDataPos j i ∨ v = P.merkleParityPos j i) := by
              rintro (h | h)
              · exact hdv h.symm
              · exact hne_p h
            simp [this, hdv]
      have hP := sum_layerSampleMatrix_mulVec_part_le_hitProb P hj x hx ψ
        (ψ.filter fun v ↦ P.dataLen j ≤ v.1) (Finset.filter_subset _ _) (P.merkleParityPos j)
        (fun i ↦ (P.mem_merkleProofAt j i _).mpr (Or.inr rfl)) fun v hv i ↦ by
          have hv_ge : P.dataLen j ≤ v.1 := (Finset.mem_filter.mp hv).2
          rw [P.layerSampleMatrix_apply_lt hj]
          have hne_d : v ≠ P.merkleDataPos j i := fun h ↦ by
            have := congrArg Fin.val h; have := P.merkleDataPos_lt_dataLen j i; omega
          by_cases hpv : P.merkleParityPos j i = v
          · simp [hpv]
          · have : ¬ (v = P.merkleDataPos j i ∨ v = P.merkleParityPos j i) := by
              rintro (h | h)
              · exact hne_d h
              · exact hpv h.symm
            simp [this, hpv]
      have hsum_A : (1 / 2 : ℝ) * ∑ v ∈ ψ, (P.layerSampleMatrix j *ᵥ x) v ≤
          ∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i := by linarith
      have hbeta_le : (1 / 2 : ℝ) * β j * (μ : ℝ) ≤
          (1 / 2 : ℝ) * ∑ v ∈ ψ, (P.layerSampleMatrix j *ᵥ x) v := by
        have hμ : (μ : ℝ) ≤ (ψ.card : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
        have hsum_beta : β j * (μ : ℝ) ≤ ∑ v ∈ ψ, (P.layerSampleMatrix j *ᵥ x) v := by
          calc
            β j * (μ : ℝ) ≤ β j * (ψ.card : ℝ) :=
              mul_le_mul_of_nonneg_left hμ (hxβ.nonneg_beta j)
            _ = ∑ _v ∈ ψ, β j := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ ψ, (P.layerSampleMatrix j *ᵥ x) v :=
              Finset.sum_le_sum fun v _ ↦ hxβ.le_layerSampleMatrix_mulVec j v
        linarith
      have hhit_le1 : ∑ i : Fin P.nBase with layerHitByBase P j ψ i, x i ≤ 1 := by
        rw [Finset.sum_filter]
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hx.sum_eq_one
        split_ifs
        · exact le_rfl
        · exact hx.nonneg i
      exact pow_le_pow_left₀ (sub_nonneg.mpr hhit_le1)
        (sub_le_sub_left (hbeta_le.trans hsum_A) 1) s
  · exact le_max_of_le_left (medAdversaryFailureProb_nonneg P j H μ x hx s)

end AdversaryFailureBounds

end Papers.arxiv_2108_13332
