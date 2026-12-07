module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrong Guan, Qingqing Wu, and Rui Zhang,
   "Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface Aided Multiuser
   Communication", arXiv:2102.10886 (v4), https://arxiv.org/abs/2102.10886. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10886.SchemeOneCaseTwo
public import Papers.arxiv_2102_10886.SchemeTwo
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Training Overhead, Feedback Complexity, 3D Path-Loss Geometry, NMSE, and Witnesses

This module formalizes Sections III-C, IV-C, IV-D (Table I), and Section V of Xinrong Guan,
Qingqing Wu, and Rui Zhang, *"Anchor-Assisted Channel Estimation for Intelligent Reflecting Surface
Aided Multiuser Communication"* (`arXiv:2102.10886v4`), together with constructive intended-domain
non-vacuity witnesses and compiling counterexamples for source discrepancies.

## Main declarations

- `Papers.«arxiv-2102.10886».schemeOnePhaseOneMinOverhead`,
  `Papers.«arxiv-2102.10886».schemeOnePhaseTwoMinOverhead`,
  `Papers.«arxiv-2102.10886».schemeTwoPhaseOneMinOverhead`,
  `Papers.«arxiv-2102.10886».schemeTwoPhaseTwoMinOverhead`,
  `Papers.«arxiv-2102.10886».liuPhaseOneMinOverhead`,
  `Papers.«arxiv-2102.10886».liuPhaseTwoMinOverhead`,
  `Papers.«arxiv-2102.10886».daiPhaseOneMinOverhead`,
  `Papers.«arxiv-2102.10886».daiPhaseTwoMinOverhead`,
  `Papers.«arxiv-2102.10886».schemeOneTotalMinOverhead`,
  `Papers.«arxiv-2102.10886».schemeTwoTotalMinOverhead`,
  `Papers.«arxiv-2102.10886».liuTotalMinOverhead`,
  `Papers.«arxiv-2102.10886».daiTotalMinOverhead`,
  `Papers.«arxiv-2102.10886».schemeOneFeedbackDim`,
  `Papers.«arxiv-2102.10886».schemeTwoTotalFeedbackDim`: minimum training overheads (Phase I,
  Phase II, and total per coherence block `T_c`) and feedback dimensions across Scheme 1, Scheme 2,
  and the two benchmark schemes in Table I.
- `Papers.«arxiv-2102.10886».schemeTwoPhaseTwoMinOverhead_lt_schemeOne`,
  `Papers.«arxiv-2102.10886».schemeOnePhaseTwoMinOverhead_lt_schemeTwo_iff_of_lt`,
  `Papers.«arxiv-2102.10886».schemeOnePhaseTwoMinOverhead_le_dai`,
  `Papers.«arxiv-2102.10886».schemeOnePhaseTwoMinOverhead_lt_dai_iff`,
  `Papers.«arxiv-2102.10886».paperNumericalExample_phaseTwo_overheads`,
  `Papers.«arxiv-2102.10886».totalMinOverhead_paperSetup_a`,
  `Papers.«arxiv-2102.10886».totalMinOverhead_paperSetup_c`: analytical overhead comparison
  theorems (including the exact iff characterization of strict Phase II gain over the full-duplex
  benchmark) and the numerical benchmark `(K, M, N) = (60, 70, 80) ↦ (129, 141, 180)`.
- `Papers.«arxiv-2102.10886».simBSLocation`, `Papers.«arxiv-2102.10886».simIRSLocation`,
  `Papers.«arxiv-2102.10886».simA1Location`, `Papers.«arxiv-2102.10886».simA2Location`,
  `Papers.«arxiv-2102.10886».simUserLocation`, `Papers.«arxiv-2102.10886».pathLoss`,
  `Papers.«arxiv-2102.10886».dist_simA1_simIRS_lt_simBS_simIRS`,
  `Papers.«arxiv-2102.10886».simPathLoss_anchor_gt_bs`,
  `Papers.«arxiv-2102.10886».simPathLoss_a2User_gt_bsUser`: 3D simulation geometry in
  `EuclideanSpace ℝ (Fin 3)` and distance/path-loss dominance of the anchor-assisted links.
- `Papers.«arxiv-2102.10886».frobeniusNormSq`, `Papers.«arxiv-2102.10886».nmse`,
  `Papers.«arxiv-2102.10886».nmse_schemeOneAlgorithm1_noiseless`,
  `Papers.«arxiv-2102.10886».nmse_schemeTwo_noiseless`,
  `Papers.«arxiv-2102.10886».nmse_mono_of_ae_le`: Bochner-expectation normalized mean-squared error
  (NMSE) and zero-error / monotonicity guarantees.
- `Papers.«arxiv-2102.10886».witness_caseOne_nonvacuous`,
  `Papers.«arxiv-2102.10886».witness_caseTwo_nonvacuous`: joint intended-domain non-vacuity
  witnesses for Case 1 (`M ≥ N`) and Case 2 (`M < N`) with non-degenerate channel matrices.
- `Papers.«arxiv-2102.10886».erratum1_eq25_dim_and_value_mismatch`,
  `Papers.«arxiv-2102.10886».erratum2_case2_dft_rank_counterexample`,
  `Papers.«arxiv-2102.10886».erratum3_phaseTwo_dai_strict_ineq_counterexample`,
  `Papers.«arxiv-2102.10886».erratum4_eq11_stack_index_mismatch`: compiling counterexamples on
  genuine carriers establishing each documented erratum.

## Source correspondence

- Section III-C (`manuscript_SingleColumn_arxiv.tex:561-567`): `schemeOnePhaseOneMinOverhead`,
  `schemeOnePhaseTwoMinOverhead`, `schemeOneFeedbackDim`.
- Section IV-C & IV-D, Table I (`manuscript_SingleColumn_arxiv.tex:626-681`, `\label{Complexity}`):
  `schemeTwoPhaseOneMinOverhead`, `schemeTwoPhaseTwoMinOverhead`, `liuPhaseOneMinOverhead`,
  `liuPhaseTwoMinOverhead`, `daiPhaseOneMinOverhead`, `daiPhaseTwoMinOverhead`,
  `schemeOneTotalMinOverhead`, `schemeTwoTotalMinOverhead`, `liuTotalMinOverhead`,
  `daiTotalMinOverhead`, `schemeTwoTotalFeedbackDim`, and the overhead comparison theorems.
- Section V (`manuscript_SingleColumn_arxiv.tex:704-782`, Fig. 4, Figs. 5(a)-(c)):
  `simBSLocation`, `simIRSLocation`, `simA1Location`, `simA2Location`, `simUserLocation`,
  `pathLoss`, `frobeniusNormSq`, `nmse`, and geometric/NMSE theorems.

## Formalization notes

1. In `manuscript_SingleColumn_arxiv.tex:637`, it is claimed that the benchmark scheme in `[34]`
   always has strictly larger Phase II training overhead than Scheme 1 whenever `M < N` and
   `mod(N, M) ≠ 0`. When `K` is small relative to `M`, e.g., `(M, N, K) = (3, 5, 2)` (`3 < 5` and
   `5 mod 3 = 2 ≠ 0`), both schemes require `6` pilot symbols
   (`erratum3_phaseTwo_dai_strict_ineq_counterexample`). The sharp condition for strict inequality
   when `0 < M < N` is `¬ (M ∣ N) ∧ M ≤ K * (M - N % M)`
   (`schemeOnePhaseTwoMinOverhead_lt_dai_iff`).
2. Compiling counterexamples for Eq. (11) (`manuscript_SingleColumn_arxiv.tex:251`), Eqs. (23) and
   (25) (`manuscript_SingleColumn_arxiv.tex:444-446, 508-511`), and the Case 2 DFT rank claim
   (`manuscript_SingleColumn_arxiv.tex:419-443, 487-506`) are also proved in this module.
-/

public section

namespace Papers.arxiv_2102_10886

open scoped ComplexConjugate Matrix
open MeasureTheory

/-! ### Training Overhead and Feedback Complexity (Table I) -/

/-- Minimum Phase I training overhead `2(N + 1)` of Scheme 1 (executed once per coherence time
`T_c`, `manuscript_SingleColumn_arxiv.tex:564`, Table I). -/
@[expose] def schemeOnePhaseOneMinOverhead (N : ℕ) : ℕ :=
  2 * (N + 1)

/-- Definitional unfolding of `schemeOnePhaseOneMinOverhead`. -/
theorem schemeOnePhaseOneMinOverhead_def (N : ℕ) :
    schemeOnePhaseOneMinOverhead N = 2 * (N + 1) :=
  rfl

/-- Minimum Phase II training overhead of Scheme 1: `2K` when `M ≥ N` and
`K + \lceil K N / M \rceil` when `M < N` (`manuscript_SingleColumn_arxiv.tex:564`, Table I). -/
@[expose] def schemeOnePhaseTwoMinOverhead (M N K : ℕ) : ℕ :=
  if N ≤ M then 2 * K else K + CeilDiv.ceilDiv (K * N) M

/-- Definitional unfolding of `schemeOnePhaseTwoMinOverhead`. -/
theorem schemeOnePhaseTwoMinOverhead_def (M N K : ℕ) :
    schemeOnePhaseTwoMinOverhead M N K =
      if N ≤ M then 2 * K else K + CeilDiv.ceilDiv (K * N) M :=
  rfl

/-- Minimum Phase I training overhead `N + 1` of Scheme 2 (executed once per coherence time `T_c`,
`manuscript_SingleColumn_arxiv.tex:629`, Table I). -/
@[expose] def schemeTwoPhaseOneMinOverhead (N : ℕ) : ℕ :=
  N + 1

/-- Definitional unfolding of `schemeTwoPhaseOneMinOverhead`. -/
theorem schemeTwoPhaseOneMinOverhead_def (N : ℕ) :
    schemeTwoPhaseOneMinOverhead N = N + 1 :=
  rfl

/-- Minimum Phase II training overhead `K + N + 1` of Scheme 2, independent of the number of BS
antennas `M` (`manuscript_SingleColumn_arxiv.tex:629`, Table I). -/
@[expose] def schemeTwoPhaseTwoMinOverhead (N K : ℕ) : ℕ :=
  K + N + 1

/-- Definitional unfolding of `schemeTwoPhaseTwoMinOverhead`. -/
theorem schemeTwoPhaseTwoMinOverhead_def (N K : ℕ) :
    schemeTwoPhaseTwoMinOverhead N K = K + N + 1 :=
  rfl

/-- Minimum Phase I training overhead `K + N` of the reference-user benchmark scheme (executed every
sub-coherence interval `T_u`, Table I). -/
@[expose] def liuPhaseOneMinOverhead (N K : ℕ) : ℕ :=
  K + N

/-- Definitional unfolding of `liuPhaseOneMinOverhead`. -/
theorem liuPhaseOneMinOverhead_def (N K : ℕ) :
    liuPhaseOneMinOverhead N K = K + N :=
  rfl

/-- Minimum Phase II training overhead of the reference-user benchmark scheme: `K - 1` when `M ≥ N`
and `\lceil (K - 1) N / M \rceil` when `M < N` (Table I). -/
@[expose] def liuPhaseTwoMinOverhead (M N K : ℕ) : ℕ :=
  if N ≤ M then K - 1 else CeilDiv.ceilDiv ((K - 1) * N) M

/-- Definitional unfolding of `liuPhaseTwoMinOverhead`. -/
theorem liuPhaseTwoMinOverhead_def (M N K : ℕ) :
    liuPhaseTwoMinOverhead M N K = if N ≤ M then K - 1 else CeilDiv.ceilDiv ((K - 1) * N) M :=
  rfl

/-- Minimum Phase I training overhead `M(N + 1)` of the full-duplex BS dual-link benchmark scheme
(executed once per coherence time `T_c`, Table I). -/
@[expose] def daiPhaseOneMinOverhead (M N : ℕ) : ℕ :=
  M * (N + 1)

/-- Definitional unfolding of `daiPhaseOneMinOverhead`. -/
theorem daiPhaseOneMinOverhead_def (M N : ℕ) :
    daiPhaseOneMinOverhead M N = M * (N + 1) :=
  rfl

/-- Minimum Phase II training overhead of the full-duplex BS dual-link benchmark scheme: `2K` when
`M ≥ N` and `K + K \lceil N / M \rceil` when `M < N` (Table I). -/
@[expose] def daiPhaseTwoMinOverhead (M N K : ℕ) : ℕ :=
  if N ≤ M then 2 * K else K + K * CeilDiv.ceilDiv N M

/-- Definitional unfolding of `daiPhaseTwoMinOverhead`. -/
theorem daiPhaseTwoMinOverhead_def (M N K : ℕ) :
    daiPhaseTwoMinOverhead M N K = if N ≤ M then 2 * K else K + K * CeilDiv.ceilDiv N M :=
  rfl

/-- Complex scalar feedback count `N` from anchor `A2` to the BS in Scheme 1
(`manuscript_SingleColumn_arxiv.tex:566, 680`). -/
@[expose] def schemeOneFeedbackDim (N : ℕ) : ℕ :=
  N

/-- Definitional unfolding of `schemeOneFeedbackDim`. -/
theorem schemeOneFeedbackDim_def (N : ℕ) :
    schemeOneFeedbackDim N = N :=
  rfl

/-- Total complex scalar feedback count `N + K N` from anchor `A2` (Phase I) and the `K` users
(Phase II) to the BS in Scheme 2 (`manuscript_SingleColumn_arxiv.tex:631, 680`). -/
@[expose] def schemeTwoTotalFeedbackDim (N K : ℕ) : ℕ :=
  N + K * N

/-- Definitional unfolding of `schemeTwoTotalFeedbackDim`. -/
theorem schemeTwoTotalFeedbackDim_def (N K : ℕ) :
    schemeTwoTotalFeedbackDim N K = N + K * N :=
  rfl

/-- Total minimum training overhead of Scheme 1 over a coherence block `T_c` with user coherence
sub-blocks `T_u`: `2(N + 1) + ((T_c - 2N - 2) / T_u) * \tau_{II}^{(1)}` (Table I). -/
@[expose] noncomputable def schemeOneTotalMinOverhead (M N K : ℕ) (Tc Tu : ℝ) : ℝ :=
  (schemeOnePhaseOneMinOverhead N : ℝ) +
    ((Tc - 2 * (N : ℝ) - 2) / Tu) * (schemeOnePhaseTwoMinOverhead M N K : ℝ)

/-- Definitional unfolding of `schemeOneTotalMinOverhead`. -/
theorem schemeOneTotalMinOverhead_def (M N K : ℕ) (Tc Tu : ℝ) :
    schemeOneTotalMinOverhead M N K Tc Tu =
      (schemeOnePhaseOneMinOverhead N : ℝ) +
        ((Tc - 2 * (N : ℝ) - 2) / Tu) * (schemeOnePhaseTwoMinOverhead M N K : ℝ) :=
  rfl

/-- Total minimum training overhead of Scheme 2 over a coherence block `T_c` with user coherence
sub-blocks `T_u`: `(N + 1) + ((T_c - N - 1) / T_u) * (K + N + 1)` (Table I). -/
@[expose] noncomputable def schemeTwoTotalMinOverhead (N K : ℕ) (Tc Tu : ℝ) : ℝ :=
  (schemeTwoPhaseOneMinOverhead N : ℝ) +
    ((Tc - (N : ℝ) - 1) / Tu) * (schemeTwoPhaseTwoMinOverhead N K : ℝ)

/-- Definitional unfolding of `schemeTwoTotalMinOverhead`. -/
theorem schemeTwoTotalMinOverhead_def (N K : ℕ) (Tc Tu : ℝ) :
    schemeTwoTotalMinOverhead N K Tc Tu =
      (schemeTwoPhaseOneMinOverhead N : ℝ) +
        ((Tc - (N : ℝ) - 1) / Tu) * (schemeTwoPhaseTwoMinOverhead N K : ℝ) :=
  rfl

/-- Total minimum training overhead of the reference-user benchmark over `T_c` with sub-blocks
`T_u`: `(T_c / T_u) * (\tau_I + \tau_{II})` (Table I). -/
@[expose] noncomputable def liuTotalMinOverhead (M N K : ℕ) (Tc Tu : ℝ) : ℝ :=
  (Tc / Tu) * ((liuPhaseOneMinOverhead N K : ℝ) + (liuPhaseTwoMinOverhead M N K : ℝ))

/-- Definitional unfolding of `liuTotalMinOverhead`. -/
theorem liuTotalMinOverhead_def (M N K : ℕ) (Tc Tu : ℝ) :
    liuTotalMinOverhead M N K Tc Tu =
      (Tc / Tu) * ((liuPhaseOneMinOverhead N K : ℝ) + (liuPhaseTwoMinOverhead M N K : ℝ)) :=
  rfl

/-- Total minimum training overhead of the full-duplex BS benchmark over `T_c` with sub-blocks
`T_u`: `M(N + 1) + ((T_c - MN - M) / T_u) * \tau_{II}` (Table I). -/
@[expose] noncomputable def daiTotalMinOverhead (M N K : ℕ) (Tc Tu : ℝ) : ℝ :=
  (daiPhaseOneMinOverhead M N : ℝ) +
    ((Tc - (M : ℝ) * (N : ℝ) - (M : ℝ)) / Tu) * (daiPhaseTwoMinOverhead M N K : ℝ)

/-- Definitional unfolding of `daiTotalMinOverhead`. -/
theorem daiTotalMinOverhead_def (M N K : ℕ) (Tc Tu : ℝ) :
    daiTotalMinOverhead M N K Tc Tu =
      (daiPhaseOneMinOverhead M N : ℝ) +
        ((Tc - (M : ℝ) * (N : ℝ) - (M : ℝ)) / Tu) * (daiPhaseTwoMinOverhead M N K : ℝ) :=
  rfl

private lemma ceilDiv_le_iff {a b c : ℕ} (hb : 0 < b) :
    CeilDiv.ceilDiv a b ≤ c ↔ a ≤ c * b := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.div_le_iff_le_mul_add_pred hb, mul_comm b c]
  omega

private lemma lt_ceilDiv_iff {a b c : ℕ} (hb : 0 < b) :
    c < CeilDiv.ceilDiv a b ↔ c * b < a := by
  rw [← not_le, ← not_le, ceilDiv_le_iff hb]

/-- Bridge between `CeilDiv.ceilDiv` and real ceiling `Nat.ceil`. -/
theorem ceilDiv_eq_natCeil (a : ℕ) {b : ℕ} (hb : 0 < b) :
    CeilDiv.ceilDiv a b = ⌈(a : ℝ) / (b : ℝ)⌉₊ := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact numUserGroups_eq_natCeil a hb

/-- Bridge connecting `schemeOnePhaseTwoMinOverhead` in Case 2 (`0 < M < N`) to the Case 2 user
grouping slot identity `caseTwoTotalPilotSlots_eq` from `SchemeOneCaseTwo`. -/
theorem schemeOnePhaseTwoMinOverhead_caseTwo_eq_groupSlots {M N K : ℕ}
    (hK : 0 < K) (hM : 0 < M) (hMN : M < N) :
    schemeOnePhaseTwoMinOverhead M N K =
      K + ((numUserGroups K M - 1) * N + CeilDiv.ceilDiv (lastGroupSize K M * N) M) := by
  rw [schemeOnePhaseTwoMinOverhead_def, ite_eq_right (not_le_of_gt hMN),
    ceilDiv_eq_natCeil (K * N) hM, ceilDiv_eq_natCeil (lastGroupSize K M * N) hM,
    caseTwoTotalPilotSlots_eq N hK hM]

/-! ### Analytical Training Overhead and Feedback Comparisons -/

/-- Phase I overhead of Scheme 2 is half that of Scheme 1
(`manuscript_SingleColumn_arxiv.tex:594, 629`). -/
theorem schemeTwoPhaseOneMinOverhead_mul_two (N : ℕ) :
    2 * schemeTwoPhaseOneMinOverhead N = schemeOnePhaseOneMinOverhead N := by
  rw [schemeTwoPhaseOneMinOverhead_def, schemeOnePhaseOneMinOverhead_def]

/-- For `1 < M`, Scheme 2 requires strictly fewer Phase I pilots than the full-duplex benchmark
(`manuscript_SingleColumn_arxiv.tex:637`). -/
theorem schemeTwoPhaseOneMinOverhead_lt_dai {M : ℕ} (N : ℕ) (hM : 1 < M) :
    schemeTwoPhaseOneMinOverhead N < daiPhaseOneMinOverhead M N := by
  rw [schemeTwoPhaseOneMinOverhead_def, daiPhaseOneMinOverhead_def]
  nlinarith

/-- For `2 < M`, Scheme 1 requires strictly fewer Phase I pilots than the full-duplex benchmark
(`manuscript_SingleColumn_arxiv.tex:637`). -/
theorem schemeOnePhaseOneMinOverhead_lt_dai {M : ℕ} (N : ℕ) (hM : 2 < M) :
    schemeOnePhaseOneMinOverhead N < daiPhaseOneMinOverhead M N := by
  rw [schemeOnePhaseOneMinOverhead_def, daiPhaseOneMinOverhead_def]
  exact Nat.mul_lt_mul_of_pos_right hM (Nat.succ_pos N)

/-- Whenever `0 < M` and `K > N + 1`, Scheme 2 achieves strictly lower Phase II overhead than
Scheme 1 regardless of `M` (`manuscript_SingleColumn_arxiv.tex:637`). -/
theorem schemeTwoPhaseTwoMinOverhead_lt_schemeOne {M N K : ℕ}
    (hM : 0 < M) (hKN : N + 1 < K) :
    schemeTwoPhaseTwoMinOverhead N K < schemeOnePhaseTwoMinOverhead M N K := by
  rw [schemeTwoPhaseTwoMinOverhead_def, schemeOnePhaseTwoMinOverhead_def]
  split_ifs with hNM
  · omega
  · have hlt : (N + 1) * M < K * N := by
      have h1 : M + 1 ≤ N := Nat.lt_of_not_ge hNM
      nlinarith
    have hceil : N + 1 < CeilDiv.ceilDiv (K * N) M := (lt_ceilDiv_iff hM).mpr hlt
    omega

/-- When `M ≥ N` and `K ≤ N`, Scheme 1 achieves strictly lower Phase II overhead than Scheme 2
(`manuscript_SingleColumn_arxiv.tex:637`). -/
theorem schemeOnePhaseTwoMinOverhead_lt_schemeTwo_of_ge {M N K : ℕ}
    (hNM : N ≤ M) (hKN : K ≤ N) :
    schemeOnePhaseTwoMinOverhead M N K < schemeTwoPhaseTwoMinOverhead N K := by
  rw [schemeOnePhaseTwoMinOverhead_def, ite_eq_left hNM, schemeTwoPhaseTwoMinOverhead_def]
  omega

/-- Exact equivalence in Case 2 (`0 < M < N`): Scheme 1 achieves strictly lower Phase II overhead
than Scheme 2 if and only if `K ≤ M` (`manuscript_SingleColumn_arxiv.tex:637`). -/
theorem schemeOnePhaseTwoMinOverhead_lt_schemeTwo_iff_of_lt {M N K : ℕ}
    (hM : 0 < M) (hMN : M < N) :
    schemeOnePhaseTwoMinOverhead M N K < schemeTwoPhaseTwoMinOverhead N K ↔ K ≤ M := by
  rw [schemeOnePhaseTwoMinOverhead_def, ite_eq_right (not_le_of_gt hMN),
    schemeTwoPhaseTwoMinOverhead_def]
  have hN : 0 < N := lt_trans hM hMN
  calc
    K + CeilDiv.ceilDiv (K * N) M < K + N + 1 ↔ CeilDiv.ceilDiv (K * N) M ≤ N := by omega
    _ ↔ K * N ≤ N * M := ceilDiv_le_iff hM
    _ ↔ K * N ≤ M * N := by rw [mul_comm N M]
    _ ↔ K ≤ M := Nat.mul_le_mul_right_iff hN

/-- For all `0 < M`, Scheme 1 never exceeds the Phase II training overhead of the full-duplex BS
benchmark (`manuscript_SingleColumn_arxiv.tex:637`, Table I). -/
theorem schemeOnePhaseTwoMinOverhead_le_dai {M : ℕ} (N K : ℕ) (hM : 0 < M) :
    schemeOnePhaseTwoMinOverhead M N K ≤ daiPhaseTwoMinOverhead M N K := by
  rw [schemeOnePhaseTwoMinOverhead_def, daiPhaseTwoMinOverhead_def]
  split_ifs
  · exact le_rfl
  · refine Nat.add_le_add_left ((ceilDiv_le_iff hM).mpr ?_) K
    have hle : N ≤ CeilDiv.ceilDiv N M * M := (ceilDiv_le_iff hM).mp le_rfl
    calc
      K * N ≤ K * (CeilDiv.ceilDiv N M * M) := Nat.mul_le_mul_left K hle
      _ = K * CeilDiv.ceilDiv N M * M := by ring

/-- Sharp characterization of when Scheme 1 has strictly smaller Phase II training overhead than the
full-duplex BS benchmark in Case 2 (`0 < M < N`): if and only if `¬ (M ∣ N)` and
`M ≤ K * (M - N % M)` (repairing `manuscript_SingleColumn_arxiv.tex:637`). -/
theorem schemeOnePhaseTwoMinOverhead_lt_dai_iff {M N K : ℕ}
    (hM : 0 < M) (hMN : M < N) :
    schemeOnePhaseTwoMinOverhead M N K < daiPhaseTwoMinOverhead M N K ↔
      ¬ (M ∣ N) ∧ M ≤ K * (M - N % M) := by
  rw [schemeOnePhaseTwoMinOverhead_def, ite_eq_right (not_le_of_gt hMN),
    daiPhaseTwoMinOverhead_def, ite_eq_right (not_le_of_gt hMN)]
  set q := N / M
  set r := N % M
  have hdiv_eq : N = q * M + r := (Nat.div_add_mod' N M).symm
  have hr_lt : r < M := Nat.mod_lt N hM
  have hq_pos : 0 < q := Nat.div_pos (le_of_lt hMN) hM
  have hdvd_iff : M ∣ N ↔ r = 0 := Nat.dvd_iff_mod_eq_zero
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hdiv : M ∣ N := hdvd_iff.mpr hr0
    have hN_eq : N = q * M := by omega
    have hdiv0 : (M - 1) / M = 0 := Nat.div_eq_of_lt (Nat.sub_lt hM zero_lt_one)
    have hceilN : CeilDiv.ceilDiv N M = q := by
      rw [Nat.ceilDiv_eq_add_pred_div, hN_eq, Nat.add_sub_assoc hM, mul_comm q M,
        Nat.mul_add_div hM]
      simp [hdiv0]
    have hceilKN : CeilDiv.ceilDiv (K * N) M = K * q := by
      rw [Nat.ceilDiv_eq_add_pred_div, show K * N = M * (K * q) by rw [hN_eq]; ring,
        Nat.add_sub_assoc hM, Nat.mul_add_div hM]
      simp [hdiv0]
    simp [hceilN, hdiv, hceilKN]
  · have hndvd : ¬ (M ∣ N) := fun h ↦ absurd (hdvd_iff.mp h) hr_pos.ne'
    have hceilN : CeilDiv.ceilDiv N M = q + 1 := by
      have hle : N ≤ (q + 1) * M := by nlinarith
      have hlt : q * M < N := by omega
      exact le_antisymm ((ceilDiv_le_iff hM).mpr hle) ((lt_ceilDiv_iff hM).mpr hlt)
    rw [hceilN]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h0 : CeilDiv.ceilDiv 0 M = 0 := by
        rw [Nat.ceilDiv_eq_add_pred_div, zero_add]
        exact Nat.div_eq_of_lt (Nat.sub_lt hM zero_lt_one)
      rw [zero_mul, h0, add_zero]
      exact ⟨fun h ↦ False.elim (by omega), fun ⟨_, hle⟩ ↦ by omega⟩
    · have hpos : 0 < K * (q + 1) := Nat.mul_pos hK (Nat.succ_pos q)
      have hsub_mul : (K * (q + 1) - 1) * M = K * q * M + K * M - M := by
        calc
          (K * (q + 1) - 1) * M = (K * q + K - 1) * M := by ring_nf
          _ = (K * q + K) * M - 1 * M := Nat.sub_mul (K * q + K) 1 M
          _ = K * q * M + K * M - M := by ring_nf
      have hm : M ≤ K * M := Nat.le_mul_of_pos_left M hK
      calc
        K + CeilDiv.ceilDiv (K * N) M < K + K * (q + 1) ↔
            CeilDiv.ceilDiv (K * N) M < K * (q + 1) := by omega
        _ ↔ CeilDiv.ceilDiv (K * N) M ≤ K * (q + 1) - 1 := by omega
        _ ↔ K * N ≤ (K * (q + 1) - 1) * M := ceilDiv_le_iff hM
        _ ↔ K * (q * M + r) ≤ K * q * M + K * M - M := by rw [← hdiv_eq, hsub_mul]
        _ ↔ K * r ≤ K * M - M := by
          have h1 : K * (q * M + r) = K * q * M + K * r := by ring
          rw [h1, Nat.add_sub_assoc hm]
          omega
        _ ↔ M ≤ K * (M - r) := by
          rw [Nat.mul_sub_left_distrib]
          have hkr : K * r ≤ K * M := Nat.mul_le_mul_left K (le_of_lt hr_lt)
          omega
        _ ↔ ¬ (M ∣ N) ∧ M ≤ K * (M - r) := ⟨fun h ↦ ⟨hndvd, h⟩, fun h ↦ h.2⟩

/-- For `0 < M < N`, Scheme 2 achieves strictly lower Phase II overhead than the full-duplex BS
benchmark if and only if `N + 1 < K * \lceil N / M \rceil`
(`manuscript_SingleColumn_arxiv.tex:637`). -/
theorem schemeTwoPhaseTwoMinOverhead_lt_dai_iff {M N K : ℕ} (hMN : M < N) :
    schemeTwoPhaseTwoMinOverhead N K < daiPhaseTwoMinOverhead M N K ↔
      N + 1 < K * CeilDiv.ceilDiv N M := by
  rw [schemeTwoPhaseTwoMinOverhead_def, daiPhaseTwoMinOverhead_def,
    ite_eq_right (not_le_of_gt hMN)]
  omega

/-- Feedback dimension comparison: Scheme 1 requires at most the feedback dimension of Scheme 2
(`manuscript_SingleColumn_arxiv.tex:680`). -/
theorem schemeOneFeedbackDim_le_schemeTwo (N K : ℕ) :
    schemeOneFeedbackDim N ≤ schemeTwoTotalFeedbackDim N K := by
  rw [schemeOneFeedbackDim_def, schemeTwoTotalFeedbackDim_def]
  exact Nat.le_add_right N (K * N)

/-- Exact numerical benchmark from Section IV-D (`manuscript_SingleColumn_arxiv.tex:637`): for
`(K, M, N) = (60, 70, 80)`, the minimum Phase II training overheads of Scheme 1, Scheme 2, and the
full-duplex BS benchmark are `129`, `141`, and `180`, respectively. -/
theorem paperNumericalExample_phaseTwo_overheads :
    schemeOnePhaseTwoMinOverhead 70 80 60 = 129 ∧
      schemeTwoPhaseTwoMinOverhead 80 60 = 141 ∧
      daiPhaseTwoMinOverhead 70 80 60 = 180 := by
  rw [schemeOnePhaseTwoMinOverhead_def, schemeTwoPhaseTwoMinOverhead_def,
    daiPhaseTwoMinOverhead_def]
  decide

/-- Total training overhead comparison over `T_c = 500,000` symbols (`500` ms at `10^6` symbols/s),
`T_u = 1,000` symbols (`1` ms) for the setup of Fig. 5(a) (`(N, K) = (80, 11)`): Scheme 1 strictly
outperforms Scheme 2 for all `11 ≤ M` (`manuscript_SingleColumn_arxiv.tex:705, 719`, Fig. 5(a)). -/
theorem totalMinOverhead_paperSetup_a {M : ℕ} (hM : 11 ≤ M) :
    schemeOneTotalMinOverhead M 80 11 500000 1000 <
      schemeTwoTotalMinOverhead 80 11 500000 1000 := by
  rw [schemeOneTotalMinOverhead_def, schemeTwoTotalMinOverhead_def,
    schemeOnePhaseOneMinOverhead_def, schemeTwoPhaseOneMinOverhead_def,
    schemeTwoPhaseTwoMinOverhead_def]
  have hle : schemeOnePhaseTwoMinOverhead M 80 11 ≤ 91 := by
    rw [schemeOnePhaseTwoMinOverhead_def]
    split_ifs with h80
    · omega
    · have hceil : CeilDiv.ceilDiv (11 * 80) M ≤ 80 := by
        rw [ceilDiv_le_iff (by omega)]
        nlinarith
      omega
  have hleR : (schemeOnePhaseTwoMinOverhead M 80 11 : ℝ) ≤ 91 := by exact_mod_cast hle
  norm_num
  linarith

/-- Total training overhead comparison over `T_c = 500,000` symbols (`500` ms at `10^6` symbols/s),
`T_u = 1,000` symbols (`1` ms) for the setup of Fig. 5(c) (`(M, N) = (60, 80)`): Scheme 1 strictly
outperforms Scheme 2 for `K ≤ 60`, while Scheme 2 strictly outperforms the full-duplex benchmark for
`37 ≤ K` (`manuscript_SingleColumn_arxiv.tex:705, 774`, Fig. 5(c)). -/
theorem totalMinOverhead_paperSetup_c {K : ℕ} :
    (K ≤ 60 →
      schemeOneTotalMinOverhead 60 80 K 500000 1000 <
        schemeTwoTotalMinOverhead 80 K 500000 1000) ∧
    (37 ≤ K →
      schemeTwoTotalMinOverhead 80 K 500000 1000 <
        daiTotalMinOverhead 60 80 K 500000 1000) := by
  constructor
  · intro hK
    have hlt := (schemeOnePhaseTwoMinOverhead_lt_schemeTwo_iff_of_lt
      (by decide : 0 < 60) (by decide : 60 < 80)).mpr hK
    have hltR :
        (schemeOnePhaseTwoMinOverhead 60 80 K : ℝ) + 1 ≤
          (schemeTwoPhaseTwoMinOverhead 80 K : ℝ) := by
      exact_mod_cast hlt
    rw [schemeOneTotalMinOverhead_def, schemeTwoTotalMinOverhead_def,
      schemeOnePhaseOneMinOverhead_def, schemeTwoPhaseOneMinOverhead_def]
    norm_num
    linarith
  · intro hK
    have hceil : CeilDiv.ceilDiv 80 60 = 2 := by
      rw [Nat.ceilDiv_eq_add_pred_div]
    rw [schemeTwoTotalMinOverhead_def, daiTotalMinOverhead_def,
      schemeTwoPhaseOneMinOverhead_def, schemeTwoPhaseTwoMinOverhead_def,
      daiPhaseOneMinOverhead_def, daiPhaseTwoMinOverhead_def,
      ite_eq_right (by decide : ¬ 80 ≤ 60), hceil]
    have hKR : (37 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    push_cast
    linarith

/-- Total training overhead comparison against the periodic reference-user benchmark
(`manuscript_SingleColumn_arxiv.tex:719, 772`): whenever `0 < M`, `3 ≤ K`, `0 < T_u`, and
`N + 1 ≤ T_c / T_u`, Scheme 2 requires strictly fewer total training pilots per coherence block
`T_c` than the reference-user benchmark. -/
theorem schemeTwoTotalMinOverhead_lt_liu_of_ge {M N K : ℕ} {Tc Tu : ℝ}
    (hM : 0 < M) (hK : 3 ≤ K) (hTu : 0 < Tu) (hQ : (N : ℝ) + 1 ≤ Tc / Tu) :
    schemeTwoTotalMinOverhead N K Tc Tu < liuTotalMinOverhead M N K Tc Tu := by
  rw [schemeTwoTotalMinOverhead_def, liuTotalMinOverhead_def, schemeTwoPhaseOneMinOverhead_def,
    schemeTwoPhaseTwoMinOverhead_def, liuPhaseOneMinOverhead_def, liuPhaseTwoMinOverhead_def]
  set L : ℕ := if N ≤ M then K - 1 else CeilDiv.ceilDiv ((K - 1) * N) M
  have hL_ge : 2 ≤ L := by
    dsimp only [L]
    split_ifs with hNM
    · omega
    · have hlt : 1 * M < (K - 1) * N := by
        have h1 : M + 1 ≤ N := Nat.lt_of_not_ge hNM
        have h2 : 2 ≤ K - 1 := by omega
        nlinarith
      exact (lt_ceilDiv_iff hM).mpr hlt
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hsub : (Tc - (N : ℝ) - 1) / Tu = Tc / Tu - ((N : ℝ) + 1) / Tu := by ring
  rw [hsub]
  push_cast
  have hn : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < (K : ℝ) + (N : ℝ) + 1 := by positivity
  have hpos1 : (0 : ℝ) < ((N : ℝ) + 1) * ((K : ℝ) + (N : ℝ) + 1) / Tu :=
    div_pos (mul_pos hn hk) hTu
  have hprod : ((N : ℝ) + 1) * 1 ≤ (Tc / Tu) * ((L : ℝ) - 1) :=
    mul_le_mul hQ (by linarith) zero_le_one (le_trans (by positivity) hQ)
  have hdiff :
      (Tc / Tu) * ((K : ℝ) + (N : ℝ) + (L : ℝ)) -
          ((N : ℝ) + 1 + (Tc / Tu - ((N : ℝ) + 1) / Tu) * ((K : ℝ) + (N : ℝ) + 1)) =
        ((Tc / Tu) * ((L : ℝ) - 1) - ((N : ℝ) + 1)) +
          ((N : ℝ) + 1) * ((K : ℝ) + (N : ℝ) + 1) / Tu := by
    ring
  linarith

/-! ### Section V: 3D Euclidean Simulation Geometry and Path-Loss Dominance -/

/-- Base station 3D coordinates `(5, 0, 20)` m in `EuclideanSpace ℝ (Fin 3)`
(`manuscript_SingleColumn_arxiv.tex:705`, Fig. 4). -/
noncomputable def simBSLocation : EuclideanSpace ℝ (Fin 3) :=
  !₂[5, 0, 20]

/-- IRS center 3D coordinates `(0, 50, 2)` m in `EuclideanSpace ℝ (Fin 3)`
(`manuscript_SingleColumn_arxiv.tex:705`, Fig. 4). -/
noncomputable def simIRSLocation : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 50, 2]

/-- Anchor `A1` 3D coordinates `(2, 49, 0)` m in `EuclideanSpace ℝ (Fin 3)`
(`manuscript_SingleColumn_arxiv.tex:705`, Fig. 4). -/
noncomputable def simA1Location : EuclideanSpace ℝ (Fin 3) :=
  !₂[2, 49, 0]

/-- Anchor `A2` 3D coordinates `(2, 51, 0)` m in `EuclideanSpace ℝ (Fin 3)`
(`manuscript_SingleColumn_arxiv.tex:705`, Fig. 4). -/
noncomputable def simA2Location : EuclideanSpace ℝ (Fin 3) :=
  !₂[2, 51, 0]

/-- User `k` 3D coordinates `(3, y, 0)` m along the line from `(3, 45, 0)` to `(3, 55, 0)` m
(`manuscript_SingleColumn_arxiv.tex:705`, Fig. 4). -/
noncomputable def simUserLocation (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3, y, 0]

/-- Distance-dependent channel path-loss model `\gamma = \gamma_0 d^{-\alpha}`
(`manuscript_SingleColumn_arxiv.tex:705`). -/
@[expose] noncomputable def pathLoss (γ₀ α d : ℝ) : ℝ :=
  γ₀ * d ^ (-α)

/-- Definitional unfolding of `pathLoss`. -/
theorem pathLoss_def (γ₀ α d : ℝ) :
    pathLoss γ₀ α d = γ₀ * d ^ (-α) :=
  rfl

private lemma dist_simPoint_sq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (!₂[x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) !₂[x₂, y₂, z₂] ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- Exact distance `dist(A1, IRS) = 3` m in the Section V 3D simulation geometry. -/
theorem dist_simA1_simIRS : dist simA1Location simIRSLocation = 3 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), simA1Location, simIRSLocation, dist_simPoint_sq]
  norm_num

/-- Exact distance `dist(A2, IRS) = 3` m in the Section V 3D simulation geometry. -/
theorem dist_simA2_simIRS : dist simA2Location simIRSLocation = 3 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), simA2Location, simIRSLocation, dist_simPoint_sq]
  norm_num

/-- Exact squared distance `dist(BS, IRS)^2 = 2849` m^2 in the Section V 3D simulation geometry. -/
theorem dist_simBS_simIRS_sq : dist simBSLocation simIRSLocation ^ 2 = 2849 := by
  rw [simBSLocation, simIRSLocation, dist_simPoint_sq]
  norm_num

/-- Both anchor-IRS links (`3` m) are strictly shorter than the BS-IRS link (`\sqrt{2849}` m)
(`manuscript_SingleColumn_arxiv.tex:705, 799`). -/
theorem dist_simA1_simIRS_lt_simBS_simIRS :
    dist simA1Location simIRSLocation < dist simBSLocation simIRSLocation ∧
      dist simA2Location simIRSLocation < dist simBSLocation simIRSLocation := by
  rw [dist_simA1_simIRS, dist_simA2_simIRS]
  have hlt : (3 : ℝ) < dist simBSLocation simIRSLocation := by
    rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, dist_simBS_simIRS_sq]
    norm_num
  exact ⟨hlt, hlt⟩

/-- Anchor `A2` (`3` m from the IRS) is strictly closer to the IRS than any user `(3, y, 0)` m
(`manuscript_SingleColumn_arxiv.tex:705, 787`). -/
theorem dist_simA2_simIRS_lt_simUser_simIRS (y : ℝ) :
    dist simA2Location simIRSLocation < dist (simUserLocation y) simIRSLocation := by
  rw [dist_simA2_simIRS, ← sq_lt_sq₀ (by norm_num) dist_nonneg, simUserLocation, simIRSLocation,
    dist_simPoint_sq]
  nlinarith [sq_nonneg (y - 50)]

/-- Path-loss strictly decreases with distance when `0 < \gamma_0` and `0 < \alpha`. -/
theorem pathLoss_strictAntiOn {γ₀ α d₁ d₂ : ℝ} (hγ : 0 < γ₀) (hα : 0 < α)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    pathLoss γ₀ α d₂ < pathLoss γ₀ α d₁ := by
  rw [pathLoss_def, pathLoss_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hd₁ hd (neg_neg_of_pos hα)) hγ

/-- In the Section V simulation setup (even accounting for path-loss exponent `2.1` on
anchor-IRS links vs `2.2` on the BS-IRS link), the anchor-IRS channel power gain strictly exceeds
the BS-IRS channel power gain (`manuscript_SingleColumn_arxiv.tex:705, 787, 799`). -/
theorem simPathLoss_anchor_gt_bs {γ₀ : ℝ} (hγ : 0 < γ₀) :
    pathLoss γ₀ 2.2 (dist simBSLocation simIRSLocation) <
      pathLoss γ₀ 2.1 (dist simA1Location simIRSLocation) := by
  rw [pathLoss_def, pathLoss_def, dist_simA1_simIRS]
  have hbs_gt : (1 : ℝ) < dist simBSLocation simIRSLocation := by
    rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, dist_simBS_simIRS_sq]
    norm_num
  have h1 : (dist simBSLocation simIRSLocation) ^ (-(2.2 : ℝ)) ≤
      (dist simBSLocation simIRSLocation) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbs_gt.le (by norm_num)
  have h2 : (dist simBSLocation simIRSLocation) ^ (-(2 : ℝ)) = (2849 : ℝ)⁻¹ := by
    rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
      ← sq, dist_simBS_simIRS_sq]
  have h3 : (3 : ℝ) ^ (-(3 : ℝ)) ≤ (3 : ℝ) ^ (-(2.1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (3 : ℝ) ^ (-(3 : ℝ)) = (27 : ℝ)⁻¹ := by
    rw [show (-(3 : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hcmp : (dist simBSLocation simIRSLocation) ^ (-(2.2 : ℝ)) < (3 : ℝ) ^ (-(2.1 : ℝ)) := by
    linarith
  exact mul_lt_mul_of_pos_left hcmp hγ

/-- In the Section V simulation setup, the double path-loss product of the `A2`-IRS-user link
strictly exceeds that of the BS-IRS-user link for every user location `(3, y, 0)`
(`manuscript_SingleColumn_arxiv.tex:695, 705, 787`). -/
theorem simPathLoss_a2User_gt_bsUser {γ₀ : ℝ} (hγ : 0 < γ₀) (y : ℝ) :
    pathLoss γ₀ 2.2 (dist simBSLocation simIRSLocation) *
        pathLoss γ₀ 2.1 (dist simIRSLocation (simUserLocation y)) <
      pathLoss γ₀ 2.1 (dist simA2Location simIRSLocation) *
        pathLoss γ₀ 2.1 (dist simIRSLocation (simUserLocation y)) := by
  have ha2 : pathLoss γ₀ 2.2 (dist simBSLocation simIRSLocation) <
      pathLoss γ₀ 2.1 (dist simA2Location simIRSLocation) := by
    have h := simPathLoss_anchor_gt_bs hγ
    rwa [dist_simA1_simIRS, ← dist_simA2_simIRS] at h
  have hu_pos : 0 < pathLoss γ₀ 2.1 (dist simIRSLocation (simUserLocation y)) := by
    rw [pathLoss_def]
    have hd_pos : 0 < dist simIRSLocation (simUserLocation y) := by
      have h := dist_simA2_simIRS_lt_simUser_simIRS y
      rw [dist_simA2_simIRS, dist_comm] at h
      linarith
    exact mul_pos hγ (Real.rpow_pos_of_pos hd_pos _)
  exact mul_lt_mul_of_pos_right ha2 hu_pos

/-! ### Normalized Mean-Squared Error (NMSE) via Bochner Expectation -/

/-- Squared Frobenius norm `‖A‖_F^2 = \sum_{m, n} |A(m, n)|^2` of a complex `M × N` matrix. -/
@[expose] def frobeniusNormSq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin N, Complex.normSq (A m n)

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusNormSq A = ∑ m : Fin M, ∑ n : Fin N, Complex.normSq (A m n) :=
  rfl

@[simp]
theorem frobeniusNormSq_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

@[simp]
theorem frobeniusNormSq_zero (M N : ℕ) :
    frobeniusNormSq (0 : Matrix (Fin M) (Fin N) ℂ) = 0 := by
  simp [frobeniusNormSq_def]

/-- Subtracting a matrix from itself yields zero squared Frobenius norm. -/
theorem frobeniusNormSq_sub_self {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusNormSq (A - A) = 0 := by
  rw [sub_self, frobeniusNormSq_zero]

/-- Normalized mean-squared error (NMSE) of cascaded BS-IRS-user channel estimators over a
probability space `(Ω, μ)` (`manuscript_SingleColumn_arxiv.tex:780`, unnumbered NMSE display):
`\mathrm{NMSE} = \frac{\mathbb{E}[\sum_k ‖H_{bsu_k} - \hat{H}_{bsu_k}‖_F^2]}
{\mathbb{E}[\sum_k ‖H_{bsu_k}‖_F^2]}`. -/
@[expose] noncomputable def nmse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K : ℕ}
    (H H_hat : Ω → Fin K → Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  (∫ ω, ∑ k : Fin K, frobeniusNormSq (H ω k - H_hat ω k) ∂μ) /
    (∫ ω, ∑ k : Fin K, frobeniusNormSq (H ω k) ∂μ)

/-- Definitional unfolding of `nmse`. -/
theorem nmse_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K : ℕ}
    (H H_hat : Ω → Fin K → Matrix (Fin M) (Fin N) ℂ) :
    nmse μ H H_hat =
      (∫ ω, ∑ k : Fin K, frobeniusNormSq (H ω k - H_hat ω k) ∂μ) /
        (∫ ω, ∑ k : Fin K, frobeniusNormSq (H ω k) ∂μ) :=
  rfl

/-- NMSE is always non-negative (`0 ≤ nmse μ H H_hat`). -/
theorem nmse_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K : ℕ}
    (H H_hat : Ω → Fin K → Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ nmse μ H H_hat := by
  rw [nmse_def]
  refine div_nonneg ?_ ?_
  · exact integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ frobeniusNormSq_nonneg _
  · exact integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ frobeniusNormSq_nonneg _

/-- Whenever `H_hat` equals `H` almost everywhere under `μ`, `nmse μ H H_hat = 0`. -/
theorem nmse_eq_zero_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K : ℕ}
    (H H_hat : Ω → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (hae : ∀ᵐ ω ∂μ, ∀ k : Fin K, H_hat ω k = H ω k) :
    nmse μ H H_hat = 0 := by
  rw [nmse_def]
  have hzero :
      (fun ω ↦ ∑ k : Fin K, frobeniusNormSq (H ω k - H_hat ω k)) =ᵐ[μ] 0 := by
    filter_upwards [hae] with ω hω
    simp [hω]
  rw [integral_congr_ae hzero]
  simp

/-- Monotonicity of NMSE with respect to almost-everywhere pointwise Frobenius error ordering. -/
theorem nmse_mono_of_ae_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {M N K : ℕ}
    (H H_hat₁ H_hat₂ : Ω → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (hint₁ : Integrable (fun ω ↦ ∑ k : Fin K, frobeniusNormSq (H ω k - H_hat₁ ω k)) μ)
    (hint₂ : Integrable (fun ω ↦ ∑ k : Fin K, frobeniusNormSq (H ω k - H_hat₂ ω k)) μ)
    (hle : ∀ᵐ ω ∂μ,
      ∑ k : Fin K, frobeniusNormSq (H ω k - H_hat₁ ω k) ≤
        ∑ k : Fin K, frobeniusNormSq (H ω k - H_hat₂ ω k)) :
    nmse μ H H_hat₁ ≤ nmse μ H H_hat₂ := by
  rw [nmse_def, nmse_def]
  refine div_le_div_of_nonneg_right (integral_mono_ae hint₁ hint₂ hle) ?_
  exact integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ frobeniusNormSq_nonneg _

/-- Under noiseless training, Scheme 1 (`schemeOneAlgorithm1`) achieves zero NMSE. -/
theorem nmse_schemeOneAlgorithm1_noiseless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N K τ₁ τ₂ τ₃ τ_last : ℕ} (hK : 0 < K)
    (ch : AnchorIRSChannels M N K) (m₀ : Fin M)
    (hm₀ : ∀ n : Fin N, ch.cascadedBSIRSA1 m₀ n ≠ 0)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0)
    {p₁ p₂ p : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : 0 < p)
    (v₁ : Fin τ₁ → IRSReflection N) (v₂ : Fin τ₂ → IRSReflection N)
    (hV₁ : IsUnit (augReflectionMatrix v₁ * (augReflectionMatrix v₁)ᴴ).det)
    (hV₂ : IsUnit (augReflectionMatrix v₂ * (augReflectionMatrix v₂)ᴴ).det)
    (X_direct : Matrix (Fin K) (Fin τ₃) ℂ) (hX : IsUnit (X_direct * X_directᴴ).det)
    (X_full : Matrix (Fin M) (Fin N) ℂ) (v_full : Fin N → IRSReflection N)
    (X_last : Matrix (Fin (lastGroupSize K M)) (Fin τ_last) ℂ)
    (v_last : Fin τ_last → IRSReflection N)
    (hCase1 : N ≤ M → IsUnit (ch.bsToIRSᴴ * ch.bsToIRS).det)
    (hCase2 : M < N →
      let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
      let V_full : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun n t ↦ (v_full t).vec n
      let V_last : Matrix (Fin N) (Fin τ_last) ℂ := Matrix.of fun n t ↦ (v_last t).vec n
      IsUnit ((groupSensingMatrix H_tilde X_full V_full)ᴴ *
          groupSensingMatrix H_tilde X_full V_full).det ∧
        IsUnit ((groupSensingMatrix H_tilde X_last V_last)ᴴ *
          groupSensingMatrix H_tilde X_last V_last).det) :
    let V₁ := augReflectionMatrix v₁
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let H_bsa2_hat := cascadedPart
      (lsRightEstimateMatrix p₂ (anchorA2BSReceived ch p₂ v₂ (fun _ ↦ 1) 0)
        (augReflectionMatrix v₂))
    let G_hat := hadamardSquareEst H_bsa1_hat H_bsa2_hat h_a1sa2_hat
    let H_bu_hat := lsRightEstimateMatrix p (directUserBSReceived ch p X_direct 0) X_direct
    let h_bu_hat : Fin K → Fin M → ℂ := fun k₁ m ↦ H_bu_hat m k₁
    let y_case1 : Fin K → Fin M → ℂ := fun k₁ ↦
      irsOnBSReduced ch p (IRSReflection.identity N) (Pi.single k₁ 1) 0 h_bu_hat
    let V_full : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun n t ↦ (v_full t).vec n
    let y_full : Fin (numUserGroups K M - 1) → Fin (N * M) → ℂ := fun l ↦
      stackSlotSignals fun t ↦ irsOnBSReduced ch p (v_full t)
        (embedGroupPilots (fullGroupUserIdx hK m₀.pos l) (fun j ↦ X_full j t)) 0 h_bu_hat
    let V_last : Matrix (Fin N) (Fin τ_last) ℂ := Matrix.of fun n t ↦ (v_last t).vec n
    let y_last : Fin (τ_last * M) → ℂ := stackSlotSignals fun t ↦ irsOnBSReduced ch p (v_last t)
      (embedGroupPilots (lastGroupUserIdx hK m₀.pos) (fun j ↦ X_last j t)) 0 h_bu_hat
    nmse μ (fun _ ↦ ch.cascadedBSIRSUser)
      (fun _ k ↦ schemeOneAlgorithm1 G_hat H_bsa1_hat m₀ p y_case1 X_full V_full y_full
        X_last V_last y_last k) = 0 := by
  dsimp only
  refine nmse_eq_zero_of_ae_eq μ _ _ (Filter.Eventually.of_forall fun _ k ↦ ?_)
  exact schemeOneAlgorithm1_exact ch m₀ hm₀ ha12 hp₁ hp₂ hp v₁ v₂ hV₁ hV₂ X_direct hX
    X_full v_full X_last v_last hCase1 hCase2 k

/-- Under noiseless training, Scheme 2 (`schemeTwoCascadedEst`) achieves zero NMSE. -/
theorem nmse_schemeTwo_noiseless {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M N K : ℕ} (ch : AnchorIRSChannels M N K)
    (ha12 : ∀ n : Fin N, ch.cascadedA1IRSA2 n ≠ 0)
    {p₁ p : ℝ} (hp₁ : 0 < p₁) (hp : 0 < p) :
    let v₁ := dftReflectionSeq N
    let V₁ := augReflectionMatrix v₁
    let H_bsa1_hat := cascadedPart
      (lsRightEstimateMatrix p₁ (anchorA1BSReceived ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let h_a1sa2_hat := scalarCascadedPart
      (lsRightEstimateVec p₁ (anchorA1A2Received ch p₁ v₁ (fun _ ↦ 1) 0) V₁)
    let h_a2su_hat : Fin K → Fin N → ℂ := fun k ↦
      schemeTwoUserA2Est p (anchorA2UserReceived ch k p v₁ (fun _ ↦ 1) 0) v₁
    nmse μ (fun _ ↦ ch.cascadedBSIRSUser)
      (fun _ k ↦ schemeTwoCascadedEst H_bsa1_hat (h_a2su_hat k) h_a1sa2_hat) = 0 := by
  dsimp only
  refine nmse_eq_zero_of_ae_eq μ _ _ (Filter.Eventually.of_forall fun _ k ↦ ?_)
  exact schemeTwo_dft_exact ch hp₁ hp ha12 k

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/


/-- Non-degenerate Case 1 (`M = 3 ≥ N = 2`, `K = 2`) intended-domain channel system where all
direct and IRS-reflected links are nonzero and `H_{bs}` has full column rank. -/
noncomputable def witnessChannelsCaseOne : AnchorIRSChannels 3 2 2 where
  bsToIRS := Matrix.of fun (m : Fin 3) (n : Fin 2) ↦ ((n : ℕ) + 1 : ℂ) ^ (m : ℕ)
  bsToUser := fun k m ↦ ((k : ℕ) + (m : ℕ) + 1 : ℂ)
  irsToUser := fun k n ↦ ((k : ℕ) + (n : ℕ) + 1 : ℂ)
  bsToA1 := fun m ↦ ((m : ℕ) + 1 : ℂ)
  bsToA2 := fun m ↦ ((m : ℕ) + 2 : ℂ)
  irsToA1 := fun n ↦ ((n : ℕ) + 1 : ℂ)
  irsToA2 := fun n ↦ ((n : ℕ) + 2 : ℂ)
  a1ToA2 := 2
  a2ToUser := fun k ↦ ((k : ℕ) + 1 : ℂ)

/-- Joint intended-domain non-vacuity witness for Case 1 (`M = 3, N = 2, K = 2`): all standing
assumptions of Scheme 1 and Scheme 2 (nonzero anchor/user cascaded links, full-rank `H_{bs}`,
and orthogonal DFT reflection/pilot matrices) hold simultaneously on `witnessChannelsCaseOne`
and both schemes recover `ch.cascadedBSIRSUser` exactly. -/
theorem witness_caseOne_nonvacuous :
    let ch := witnessChannelsCaseOne
    let m₀ : Fin 3 := 0
    let v₁ := dftReflectionSeq 2
    let v₂ := dftReflectionSeq 2
    let X_direct := dftRectMatrix 2 2 2
    let X_full := dftRectMatrix 3 2 2
    let v_full : Fin 2 → IRSReflection 2 := dftRectMatrix_colReflection 2 2 2
    let X_last := dftRectMatrix (lastGroupSize 2 3) 1 1
    let v_last : Fin 1 → IRSReflection 2 := fun _ ↦ IRSReflection.identity 2
    (∀ n : Fin 2, ch.cascadedBSIRSA1 m₀ n ≠ 0) ∧
    (∀ n : Fin 2, ch.cascadedA1IRSA2 n ≠ 0) ∧
    IsUnit (augReflectionMatrix v₁ * (augReflectionMatrix v₁)ᴴ).det ∧
    IsUnit (augReflectionMatrix v₂ * (augReflectionMatrix v₂)ᴴ).det ∧
    IsUnit (X_direct * X_directᴴ).det ∧
    IsUnit (ch.bsToIRSᴴ * ch.bsToIRS).det ∧
    (∀ k : Fin 2,
      schemeOneAlgorithm1
        (hadamardSquareEst
          (cascadedPart (lsRightEstimateMatrix 1
            (anchorA1BSReceived ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁)))
          (cascadedPart (lsRightEstimateMatrix 1
            (anchorA2BSReceived ch 1 v₂ (fun _ ↦ 1) 0) (augReflectionMatrix v₂)))
          (scalarCascadedPart (lsRightEstimateVec 1
            (anchorA1A2Received ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁))))
        (cascadedPart (lsRightEstimateMatrix 1
          (anchorA1BSReceived ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁)))
        m₀ 1
        (fun k₁ ↦ irsOnBSReduced ch 1 (IRSReflection.identity 2) (Pi.single k₁ 1) 0
          (fun k₂ m ↦ lsRightEstimateMatrix 1 (directUserBSReceived ch 1 X_direct 0)
            X_direct m k₂))
        X_full (Matrix.of fun n t ↦ (v_full t).vec n)
        (fun l ↦ stackSlotSignals fun t ↦ irsOnBSReduced ch 1 (v_full t)
          (embedGroupPilots (fullGroupUserIdx k.pos m₀.pos l) (fun j ↦ X_full j t)) 0
          (fun k₂ m ↦ lsRightEstimateMatrix 1 (directUserBSReceived ch 1 X_direct 0)
            X_direct m k₂))
        X_last (Matrix.of fun n t ↦ (v_last t).vec n)
        (stackSlotSignals fun t ↦ irsOnBSReduced ch 1 (v_last t)
          (embedGroupPilots (lastGroupUserIdx k.pos m₀.pos) (fun j ↦ X_last j t)) 0
          (fun k₂ m ↦ lsRightEstimateMatrix 1 (directUserBSReceived ch 1 X_direct 0)
            X_direct m k₂))
        k = ch.cascadedBSIRSUser k) ∧
    (∀ k : Fin 2,
      schemeTwoCascadedEst
        (cascadedPart (lsRightEstimateMatrix 1
          (anchorA1BSReceived ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁)))
        (schemeTwoUserA2Est 1 (anchorA2UserReceived ch k 1 v₁ (fun _ ↦ 1) 0) v₁)
        (scalarCascadedPart (lsRightEstimateVec 1
          (anchorA1A2Received ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁))) =
        ch.cascadedBSIRSUser k) := by
  dsimp only
  have hm₀ : ∀ n : Fin 2, witnessChannelsCaseOne.cascadedBSIRSA1 0 n ≠ 0 := by
    intro n
    fin_cases n <;> simp [witnessChannelsCaseOne]
  have ha12 : ∀ n : Fin 2, witnessChannelsCaseOne.cascadedA1IRSA2 n ≠ 0 := by
    intro n
    fin_cases n
    · simp [witnessChannelsCaseOne]
    · simp [witnessChannelsCaseOne]
      norm_num
  have hV₁ := isUnit_det_augReflectionMatrix_dftReflectionSeq 2
  have hX := isUnit_det_dftRectMatrix_mul_conjTranspose (by decide : 0 < 2) le_rfl
  have hH :
      IsUnit (witnessChannelsCaseOne.bsToIRSᴴ * witnessChannelsCaseOne.bsToIRS).det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, witnessChannelsCaseOne,
      Matrix.of_apply, Fin.sum_univ_three]
    norm_num
  refine ⟨hm₀, ha12, hV₁, hV₁, hX, hH, ?_, ?_⟩
  · exact schemeOneAlgorithm1_exact witnessChannelsCaseOne 0 hm₀ ha12
      zero_lt_one zero_lt_one zero_lt_one (dftReflectionSeq 2) (dftReflectionSeq 2) hV₁ hV₁
      (dftRectMatrix 2 2 2) hX (dftRectMatrix 3 2 2) (dftRectMatrix_colReflection 2 2 2)
      (dftRectMatrix (lastGroupSize 2 3) 1 1) (fun _ ↦ IRSReflection.identity 2)
      (fun _ ↦ hH) (fun h ↦ False.elim (by omega))
  · exact schemeTwo_dft_exact witnessChannelsCaseOne zero_lt_one zero_lt_one ha12

/-- Non-degenerate Case 2 (`M = 2 < N = 3`, `K = 3`, `L = 2`, `M_1 = 1`, `N_1 = 2`) intended-domain
channel system using Vandermonde array phases `u = [1, 2, 3]`. -/
noncomputable def witnessChannelsCaseTwo : AnchorIRSChannels 2 3 3 where
  bsToIRS := Matrix.of fun (m : Fin 2) (n : Fin 3) ↦ ((n : ℕ) + 1 : ℂ) ^ (m : ℕ)
  bsToUser := fun k m ↦ ((k : ℕ) + (m : ℕ) + 1 : ℂ)
  irsToUser := fun k n ↦ ((k : ℕ) + (n : ℕ) + 1 : ℂ)
  bsToA1 := fun m ↦ ((m : ℕ) + 1 : ℂ)
  bsToA2 := fun m ↦ ((m : ℕ) + 2 : ℂ)
  irsToA1 := fun n ↦ ((n : ℕ) + 1 : ℂ)
  irsToA2 := fun n ↦ ((n : ℕ) + 2 : ℂ)
  a1ToA2 := 2
  a2ToUser := fun k ↦ ((k : ℕ) + 1 : ℂ)

private lemma mulVec_groupSensingMatrix_singleUser {M N τ : ℕ}
    (H_tilde : Matrix (Fin M) (Fin N) ℂ) (X : Matrix (Fin 1) (Fin τ) ℂ)
    (V : Matrix (Fin N) (Fin τ) ℂ) (z : Fin (1 * N) → ℂ) (t : Fin τ) (m : Fin M) :
    (groupSensingMatrix H_tilde X V).mulVec z (finProdFinEquiv (t, m)) =
      ∑ n : Fin N, X 0 t * (H_tilde m n * V n t) * z (finProdFinEquiv (0, n)) := by
  rw [Matrix.mulVec, dotProduct, ← (finProdFinEquiv (m := 1) (n := N)).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [groupSensingMatrix_apply]
  rfl

/-- Joint intended-domain non-vacuity witness for Case 2 (`M = 2, N = 3, K = 3`, `L = 2` groups of
sizes `M = 2` and `M_1 = 1`, with `N_1 = \lceil 1 \cdot 3 / 2 \rceil = 2` slots in the final group):
all hypotheses of `schemeOneAlgorithm1_exact` (including full column rank of both the `6 × 6`
group sensing matrix `B_1` and the `4 × 3` final-group sensing matrix `B_2`) and
`schemeTwo_dft_exact` hold simultaneously on `witnessChannelsCaseTwo`. -/
theorem witness_caseTwo_nonvacuous :
    let ch := witnessChannelsCaseTwo
    let m₀ : Fin 2 := 0
    let v₁ := dftReflectionSeq 3
    let v₂ := dftReflectionSeq 3
    let X_direct := dftRectMatrix 3 3 3
    let X_full := dftRectMatrix 2 3 3
    let v_full : Fin 3 → IRSReflection 3 := dftRectMatrix_colReflection 3 3 3
    let X_last := dftRectMatrix (lastGroupSize 3 2) 2 3
    let v_last : Fin 2 → IRSReflection 3 := dftRectMatrix_colReflection 3 2 3
    let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
    let V_full : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun n t ↦ (v_full t).vec n
    let V_last : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun n t ↦ (v_last t).vec n
    (∀ n : Fin 3, ch.cascadedBSIRSA1 m₀ n ≠ 0) ∧
    (∀ n : Fin 3, ch.cascadedA1IRSA2 n ≠ 0) ∧
    IsUnit (augReflectionMatrix v₁ * (augReflectionMatrix v₁)ᴴ).det ∧
    IsUnit (X_direct * X_directᴴ).det ∧
    IsUnit ((groupSensingMatrix H_tilde X_full V_full)ᴴ *
      groupSensingMatrix H_tilde X_full V_full).det ∧
    IsUnit ((groupSensingMatrix H_tilde X_last V_last)ᴴ *
      groupSensingMatrix H_tilde X_last V_last).det ∧
    (∀ k : Fin 3,
      schemeOneAlgorithm1
        (hadamardSquareEst
          (cascadedPart (lsRightEstimateMatrix 1
            (anchorA1BSReceived ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁)))
          (cascadedPart (lsRightEstimateMatrix 1
            (anchorA2BSReceived ch 1 v₂ (fun _ ↦ 1) 0) (augReflectionMatrix v₂)))
          (scalarCascadedPart (lsRightEstimateVec 1
            (anchorA1A2Received ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁))))
        (cascadedPart (lsRightEstimateMatrix 1
          (anchorA1BSReceived ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁)))
        m₀ 1
        (fun k₁ ↦ irsOnBSReduced ch 1 (IRSReflection.identity 3) (Pi.single k₁ 1) 0
          (fun k₂ m ↦ lsRightEstimateMatrix 1 (directUserBSReceived ch 1 X_direct 0)
            X_direct m k₂))
        X_full V_full
        (fun l ↦ stackSlotSignals fun t ↦ irsOnBSReduced ch 1 (v_full t)
          (embedGroupPilots (fullGroupUserIdx k.pos m₀.pos l) (fun j ↦ X_full j t)) 0
          (fun k₂ m ↦ lsRightEstimateMatrix 1 (directUserBSReceived ch 1 X_direct 0)
            X_direct m k₂))
        X_last V_last
        (stackSlotSignals fun t ↦ irsOnBSReduced ch 1 (v_last t)
          (embedGroupPilots (lastGroupUserIdx k.pos m₀.pos) (fun j ↦ X_last j t)) 0
          (fun k₂ m ↦ lsRightEstimateMatrix 1 (directUserBSReceived ch 1 X_direct 0)
            X_direct m k₂))
        k = ch.cascadedBSIRSUser k) ∧
    (∀ k : Fin 3,
      schemeTwoCascadedEst
        (cascadedPart (lsRightEstimateMatrix 1
          (anchorA1BSReceived ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁)))
        (schemeTwoUserA2Est 1 (anchorA2UserReceived ch k 1 v₁ (fun _ ↦ 1) 0) v₁)
        (scalarCascadedPart (lsRightEstimateVec 1
          (anchorA1A2Received ch 1 v₁ (fun _ ↦ 1) 0) (augReflectionMatrix v₁))) =
        ch.cascadedBSIRSUser k) := by
  dsimp only
  have hm₀ : ∀ n : Fin 3, witnessChannelsCaseTwo.cascadedBSIRSA1 0 n ≠ 0 := by
    intro n
    fin_cases n <;> simp [witnessChannelsCaseTwo]; norm_num
  have ha12 : ∀ n : Fin 3, witnessChannelsCaseTwo.cascadedA1IRSA2 n ≠ 0 := by
    intro n
    fin_cases n <;> simp [witnessChannelsCaseTwo] <;> norm_num
  have hV₁ := isUnit_det_augReflectionMatrix_dftReflectionSeq 3
  have hX := isUnit_det_dftRectMatrix_mul_conjTranspose (by decide : 0 < 3) le_rfl
  have hH_eq :
      candidateBSIRS (hadamardMul witnessChannelsCaseTwo.bsToIRS witnessChannelsCaseTwo.bsToIRS)
          witnessChannelsCaseTwo.cascadedBSIRSA1 0 =
        Matrix.of fun (m : Fin 2) (n : Fin 3) ↦ ((n : ℕ) + 1 : ℂ) ^ (m : ℕ) := by
    ext m n
    have h0n : witnessChannelsCaseTwo.bsToIRS 0 n = 1 := by
      simp [witnessChannelsCaseTwo]
    have ha1 : witnessChannelsCaseTwo.irsToA1 n ≠ 0 := by
      fin_cases n <;> simp [witnessChannelsCaseTwo]; norm_num
    have h1 : principalSqrt 1 = 1 := by
      rw [principalSqrt_def]
      simp
    rw [candidateBSIRS_apply, colRatio_apply, AnchorIRSChannels.cascadedBSIRSA1_apply,
      AnchorIRSChannels.cascadedBSIRSA1_apply, hadamardMul_apply, h0n, mul_one, h1, mul_one]
    simp only [witnessChannelsCaseTwo, Matrix.of_apply]
    field_simp [ha1]
  have hVfull_eq :
      (Matrix.of fun n t ↦ (dftRectMatrix_colReflection 3 3 3 t).vec n) =
        dftRectMatrix 3 3 3 := by
    ext n t
    rw [Matrix.of_apply, dftRectMatrix_colReflection_vec]
  have hVlast_eq :
      (Matrix.of fun n t ↦ (dftRectMatrix_colReflection 3 2 3 t).vec n) =
        dftRectMatrix 3 2 3 := by
    ext n t
    rw [Matrix.of_apply, dftRectMatrix_colReflection_vec]
  have hB₁ :
      IsUnit ((groupSensingMatrix
        (candidateBSIRS (hadamardMul witnessChannelsCaseTwo.bsToIRS witnessChannelsCaseTwo.bsToIRS)
          witnessChannelsCaseTwo.cascadedBSIRSA1 0)
        (dftRectMatrix 2 3 3)
        (Matrix.of fun n t ↦ (dftRectMatrix_colReflection 3 3 3 t).vec n))ᴴ *
      groupSensingMatrix
        (candidateBSIRS (hadamardMul witnessChannelsCaseTwo.bsToIRS witnessChannelsCaseTwo.bsToIRS)
          witnessChannelsCaseTwo.cascadedBSIRSA1 0)
        (dftRectMatrix 2 3 3)
        (Matrix.of fun n t ↦ (dftRectMatrix_colReflection 3 3 3 t).vec n)).det := by
    rw [hH_eq, hVfull_eq]
    have hu : Function.Injective (fun n : Fin 3 ↦ ((n : ℕ) + 1 : ℂ)) := by
      intro a b hab
      dsimp only at hab
      have hab' : (a : ℕ) + 1 = (b : ℕ) + 1 := by exact_mod_cast hab
      exact Fin.ext (by omega)
    exact isUnit_det_groupSensingMatrix_dft_vandermonde _ hu (by decide : 0 < 2) (by decide : 2 ≤ 3)
  have hB₂ :
      IsUnit ((groupSensingMatrix
        (candidateBSIRS (hadamardMul witnessChannelsCaseTwo.bsToIRS witnessChannelsCaseTwo.bsToIRS)
          witnessChannelsCaseTwo.cascadedBSIRSA1 0)
        (dftRectMatrix (lastGroupSize 3 2) 2 3)
        (Matrix.of fun n t ↦ (dftRectMatrix_colReflection 3 2 3 t).vec n))ᴴ *
      groupSensingMatrix
        (candidateBSIRS (hadamardMul witnessChannelsCaseTwo.bsToIRS witnessChannelsCaseTwo.bsToIRS)
          witnessChannelsCaseTwo.cascadedBSIRSA1 0)
        (dftRectMatrix (lastGroupSize 3 2) 2 3)
        (Matrix.of fun n t ↦ (dftRectMatrix_colReflection 3 2 3 t).vec n)).det := by
    rw [hH_eq, hVlast_eq, isUnit_det_conjTranspose_mul_iff_injective_mulVec]
    generalize hM₁_eq : lastGroupSize 3 2 = M₁
    have hM₁ : M₁ = 1 := by
      rw [← hM₁_eq, lastGroupSize_def, numUserGroups_def]
    subst hM₁
    intro z₁ z₂ hmul
    rw [← sub_eq_zero]
    set z : Fin (1 * 3) → ℂ := z₁ - z₂
    have hz :
        (groupSensingMatrix
          (Matrix.of fun (m : Fin 2) (n : Fin 3) ↦ ((n : ℕ) + 1 : ℂ) ^ (m : ℕ))
          (dftRectMatrix 1 2 3) (dftRectMatrix 3 2 3)).mulVec z = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact hmul
    set ω : ℂ := Complex.exp ((-2 * Real.pi / 3 : ℝ) * Complex.I)
    have hω_ne : ω ≠ 1 := by
      rw [Ne, Complex.exp_eq_one_iff]
      rintro ⟨m, hm⟩
      have him : (-2 * Real.pi / 3 : ℝ) = m * (2 * Real.pi) := by
        simpa [mul_comm] using congr_arg Complex.im hm
      have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hint : (-1 : ℤ) = 3 * m := by
        apply Int.cast_injective (α := ℝ)
        push_cast
        field_simp [hpi] at him ⊢
        linarith
      omega
    have h3ω_ne : (3 : ℂ) * ω - 1 ≠ 0 := by
      intro h
      have h3 : (3 : ℂ) * ω = 1 := sub_eq_zero.mp h
      have hnorm : ‖(3 : ℂ) * ω‖ = ‖(1 : ℂ)‖ := congr_arg norm h3
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hnorm
      norm_num at hnorm
    have h00 : z (finProdFinEquiv (0, 0)) + z (finProdFinEquiv (0, 1)) +
        z (finProdFinEquiv (0, 2)) = 0 := by
      have h := congr_fun hz (finProdFinEquiv (0, 0))
      rw [mulVec_groupSensingMatrix_singleUser, Fin.sum_univ_three] at h
      simp only [dftRectMatrix_apply, Matrix.of_apply, Pi.zero_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two] at h
      norm_num [Complex.exp_zero] at h
      exact h
    have h01 : z (finProdFinEquiv (0, 0)) + 2 * z (finProdFinEquiv (0, 1)) +
        3 * z (finProdFinEquiv (0, 2)) = 0 := by
      have h := congr_fun hz (finProdFinEquiv (0, 1))
      rw [mulVec_groupSensingMatrix_singleUser, Fin.sum_univ_three] at h
      simp only [dftRectMatrix_apply, Matrix.of_apply, Pi.zero_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two] at h
      norm_num [Complex.exp_zero] at h
      linear_combination h
    have h11 : z (finProdFinEquiv (0, 0)) + 2 * ω * z (finProdFinEquiv (0, 1)) +
        3 * ω ^ 2 * z (finProdFinEquiv (0, 2)) = 0 := by
      have h := congr_fun hz (finProdFinEquiv (1, 1))
      rw [mulVec_groupSensingMatrix_singleUser, Fin.sum_univ_three] at h
      simp only [dftRectMatrix_apply, Matrix.of_apply, Pi.zero_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h
      norm_num [Complex.exp_zero] at h
      have hω1 : Complex.exp (-(2 * ↑Real.pi) / 3 * Complex.I) = ω := by
        simp only [ω]
        congr 1
        push_cast
        ring
      have hω2 : Complex.exp (-(2 * ↑Real.pi * 2) / 3 * Complex.I) = ω ^ 2 := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hω1, hω2] at h
      linear_combination h
    have hz0 : z (finProdFinEquiv (0, 0)) = z (finProdFinEquiv (0, 2)) := by
      linear_combination 2 * h00 - h01
    have hz1 : z (finProdFinEquiv (0, 1)) = -2 * z (finProdFinEquiv (0, 2)) := by
      linear_combination h01 - h00
    have hquad : (ω - 1) * (3 * ω - 1) * z (finProdFinEquiv (0, 2)) = 0 := by
      calc
        (ω - 1) * (3 * ω - 1) * z (finProdFinEquiv (0, 2)) =
            z (finProdFinEquiv (0, 0)) + 2 * ω * z (finProdFinEquiv (0, 1)) +
              3 * ω ^ 2 * z (finProdFinEquiv (0, 2)) := by
          rw [hz0, hz1]; ring
        _ = 0 := h11
    have hcoeff_ne : (ω - 1) * (3 * ω - 1) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hω_ne) h3ω_ne
    have hz2 : z (finProdFinEquiv (0, 2)) = 0 :=
      (mul_eq_zero.mp hquad).resolve_left hcoeff_ne
    rw [hz2] at hz0
    rw [hz2, mul_zero] at hz1
    ext c
    rcases finProdFinEquiv.surjective c with ⟨⟨k, n⟩, rfl⟩
    fin_cases k
    fin_cases n
    · exact hz0
    · exact hz1
    · exact hz2
  refine ⟨hm₀, ha12, hV₁, hX, hB₁, hB₂, ?_, ?_⟩
  · exact schemeOneAlgorithm1_exact witnessChannelsCaseTwo 0 hm₀ ha12
      zero_lt_one zero_lt_one zero_lt_one (dftReflectionSeq 3) (dftReflectionSeq 3) hV₁ hV₁
      (dftRectMatrix 3 3 3) hX (dftRectMatrix 2 3 3) (dftRectMatrix_colReflection 3 3 3)
      (dftRectMatrix (lastGroupSize 3 2) 2 3) (dftRectMatrix_colReflection 3 2 3)
      (fun h ↦ False.elim (by omega)) (fun _ ↦ ⟨hB₁, hB₂⟩)
  · exact schemeTwo_dft_exact witnessChannelsCaseTwo zero_lt_one zero_lt_one ha12

/-! ### Compiling Counterexamples for Documented Source Discrepancies -/

/-- Counterexample for Note 1 (Eqs. (23) and (25),
`manuscript_SingleColumn_arxiv.tex:444-446, 508-511`):
(a) whenever `0 < M` and `1 < τ` (e.g., `τ = N ≥ 2`), `B_1` has `τ * M > M` rows and therefore
cannot equal the `M × (mUsers * N)` horizontal block matrix `[H_{bsu_1}, ..., H_{bsu_{mUsers}}]`;
(b) even when row counts coincide (`M = 2, N = 1, mUsers = 1, τ = 1`) and `B_1^H B_1` is
nonsingular (`IsUnit (B_1^H B_1).det`),
`B_1 * diag(h_hat) ≠ repairedGroupCascadedMatrix H_tilde h_hat` because `B_1` incorporates the IRS
reflection coefficients `V`. -/
theorem erratum1_eq25_dim_and_value_mismatch :
    (∀ {M τ : ℕ}, 0 < M → 1 < τ → M ≠ τ * M) ∧
    (∃ (ch : AnchorIRSChannels 2 1 1) (m₀ : Fin 2)
      (X : Matrix (Fin 1) (Fin 1) ℂ) (v : Fin 1 → IRSReflection 1),
      (∀ n : Fin 1, ch.cascadedBSIRSA1 m₀ n ≠ 0) ∧
      let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
      let V : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun n t ↦ (v t).vec n
      let B₁ := groupSensingMatrix H_tilde X V
      let y_bar := stackSlotSignals fun t ↦
        irsOnBSReduced ch 1 (v t) (embedGroupPilots (fun _ ↦ 0) (fun k ↦ X k t)) 0 ch.bsToUser
      let h_hat := caseTwoGroupIRSEst 1 B₁ y_bar
      IsUnit (B₁ᴴ * B₁).det ∧
      (B₁ * Matrix.diagonal h_hat) (finProdFinEquiv (0, 0)) (finProdFinEquiv (0, 0)) ≠
        repairedGroupCascadedMatrix H_tilde h_hat 0 (finProdFinEquiv (0, 0))) := by
  refine ⟨fun hM hτ ↦ Nat.ne_of_lt (lt_mul_of_one_lt_left hM hτ), ?_⟩
  let ch : AnchorIRSChannels 2 1 1 :=
    { bsToIRS := fun _ _ ↦ 1
      bsToUser := fun _ _ ↦ 1
      irsToUser := fun _ _ ↦ 1
      bsToA1 := fun _ ↦ 1
      bsToA2 := fun _ ↦ 1
      irsToA1 := fun _ ↦ 1
      irsToA2 := fun _ ↦ 1
      a1ToA2 := 1
      a2ToUser := fun _ ↦ 1 }
  let X : Matrix (Fin 1) (Fin 1) ℂ := 1
  let v : Fin 1 → IRSReflection 1 := fun _ ↦
    IRSReflection.ofPhase (fun _ ↦ Real.pi / 2)
      (fun _ ↦ Set.mem_Ico.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hm₀ : ∀ n : Fin 1, ch.cascadedBSIRSA1 0 n ≠ 0 := by
    intro n
    simp [ch]
  refine ⟨ch, 0, X, v, hm₀, ?_⟩
  dsimp only
  have h1 : principalSqrt 1 = 1 := by
    rw [principalSqrt_def]
    simp
  have hH :
      candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 0 =
        Matrix.of fun _ _ ↦ (1 : ℂ) := by
    ext m n
    have hsq : (hadamardMul ch.bsToIRS ch.bsToIRS) 0 n = 1 := by
      rw [hadamardMul_apply]
      simp [ch]
    rw [candidateBSIRS_apply, colRatio_apply, hsq, h1]
    simp [ch]
  have hV : (Matrix.of fun n t ↦ (v t).vec n) = Matrix.of fun _ _ ↦ Complex.I := by
    ext n t
    rw [Matrix.of_apply, IRSReflection.vec_apply]
    dsimp only [v]
    rw [IRSReflection.coeff_ofPhase]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hB₁_eq :
      groupSensingMatrix
          (candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 0)
          X (Matrix.of fun n t ↦ (v t).vec n) =
        Matrix.of fun _ _ ↦ Complex.I := by
    ext r c
    rcases finProdFinEquiv.surjective r with ⟨⟨t, m⟩, rfl⟩
    rcases finProdFinEquiv.surjective c with ⟨⟨k, n⟩, rfl⟩
    rw [groupSensingMatrix_apply, hH, hV]
    fin_cases k
    fin_cases t
    simp [X]
  have hB₁_unit :
      IsUnit ((groupSensingMatrix
          (candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 0)
          X (Matrix.of fun n t ↦ (v t).vec n))ᴴ *
        groupSensingMatrix
          (candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 0)
          X (Matrix.of fun n t ↦ (v t).vec n)).det := by
    rw [hB₁_eq, Matrix.det_fin_one]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hidx : finProdFinEquiv (m := 1) (n := 1) (0, 0) = 0 := by decide
  have hh_hat :
      caseTwoGroupIRSEst 1 (Matrix.of fun _ _ ↦ Complex.I)
          (stackSlotSignals fun t ↦
            irsOnBSReduced ch 1 (v t) (embedGroupPilots (fun _ ↦ (0 : Fin 1)) (fun k ↦ X k t)) 0
              ch.bsToUser) (0 : Fin (1 * 1)) = 1 := by
    have hexact :=
      caseTwoGroupCascadedEst_exact ch 0 hm₀ zero_lt_one X v (fun _ ↦ 0) hB₁_unit (0 : Fin 1)
    have h00 := congr_fun (congr_fun hexact 0) 0
    rw [hB₁_eq, hH] at h00
    simpa [ch, extractGroupUserIRS_apply, hidx] using h00
  refine ⟨?_, ?_⟩
  · exact hB₁_unit
  · rw [repairedGroupCascadedMatrix_mul_diagonal, hB₁_eq, hH, Matrix.mul_diagonal,
      Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply, extractGroupUserIRS_apply, hidx]
    dsimp only [ch]
    rw [hh_hat]
    norm_num [Complex.ext_iff]

/-- Counterexample for Erratum 2 (Section III-B Case 2 DFT rank claim,
`manuscript_SingleColumn_arxiv.tex:419-443, 487-506`): for `M = 2 < N = 3`, `K = 2`, there exists
a channel realization `ch : AnchorIRSChannels 2 3 2` whose channel matrices have all nonzero entries
and full row rank `2 = M`, yet the paper's DFT sensing matrix
`B_1 = groupSensingMatrix \tilde{H}_{bs} (dftRectMatrix 2 3 3) (dftRectMatrix 3 3 3)` has singular
`B_1^H B_1` (`¬ IsUnit (B_1^H B_1).det`). -/
theorem erratum2_case2_dft_rank_counterexample :
    ∃ (ch : AnchorIRSChannels 2 3 2) (m₀ : Fin 2),
      (∀ m n, ch.bsToIRS m n ≠ 0) ∧
      (∀ n, ch.cascadedBSIRSA1 m₀ n ≠ 0) ∧
      (∀ n, ch.cascadedA1IRSA2 n ≠ 0) ∧
      Function.Surjective ch.bsToIRS.mulVec ∧
      let H_tilde := candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 m₀
      let B₁ := groupSensingMatrix H_tilde (dftRectMatrix 2 3 3) (dftRectMatrix 3 3 3)
      ¬ IsUnit (B₁ᴴ * B₁).det := by
  let H₀ : Matrix (Fin 2) (Fin 3) ℂ :=
    Matrix.of fun (m : Fin 2) (n : Fin 3) ↦ if m = 1 ∧ n = 2 then -1 else 1
  let ch : AnchorIRSChannels 2 3 2 :=
    { bsToIRS := H₀
      bsToUser := fun _ _ ↦ 1
      irsToUser := fun _ _ ↦ 1
      bsToA1 := fun _ ↦ 1
      bsToA2 := fun _ ↦ 1
      irsToA1 := fun _ ↦ 1
      irsToA2 := fun _ ↦ 1
      a1ToA2 := 1
      a2ToUser := fun _ ↦ 1 }
  refine ⟨ch, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    fin_cases m <;> fin_cases n <;> simp [ch, H₀]
  · intro n
    fin_cases n <;> simp [ch, H₀]
  · intro n
    fin_cases n <;> simp [ch]
  · intro y
    refine ⟨![(y 0 + y 1) / 2, 0, (y 0 - y 1) / 2], ?_⟩
    ext m
    fin_cases m <;> simp [Matrix.mulVec, dotProduct, ch, H₀, Fin.sum_univ_three] <;> ring
  · dsimp only
    rw [isUnit_det_conjTranspose_mul_iff_injective_mulVec]
    have h1 : principalSqrt 1 = 1 := by
      rw [principalSqrt_def]
      simp
    have hH_eq :
        candidateBSIRS (hadamardMul ch.bsToIRS ch.bsToIRS) ch.cascadedBSIRSA1 0 = H₀ := by
      ext m n
      rw [candidateBSIRS_apply, colRatio_apply, AnchorIRSChannels.cascadedBSIRSA1_apply,
        AnchorIRSChannels.cascadedBSIRSA1_apply, hadamardMul_apply]
      have hm0 : H₀ 0 n = 1 := by fin_cases n <;> simp [H₀]
      dsimp only [ch]
      rw [hm0, mul_one, mul_one, div_one, h1, mul_one]
    rw [hH_eq]
    intro hinj
    let z : Fin (2 * 3) → ℂ := fun c ↦
      if c = finProdFinEquiv (0, 1) then 1
      else if c = finProdFinEquiv (1, 0) then -1
      else 0
    have hz_ker :
        (groupSensingMatrix H₀ (dftRectMatrix 2 3 3) (dftRectMatrix 3 3 3)).mulVec z =
          (groupSensingMatrix H₀ (dftRectMatrix 2 3 3) (dftRectMatrix 3 3 3)).mulVec 0 := by
      rw [Matrix.mulVec_zero]
      ext r
      rcases finProdFinEquiv.surjective r with ⟨⟨t, m⟩, rfl⟩
      rw [Matrix.mulVec, dotProduct, ← (finProdFinEquiv (m := 2) (n := 3)).sum_comp,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [z, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, groupSensingMatrix_apply,
        dftRectMatrix_apply]
      fin_cases m <;> simp [H₀]
    have hz0 := congr_fun (hinj hz_ker) (finProdFinEquiv (0, 1))
    simp [z] at hz0

/-- Counterexample for Note 3 (Section IV-D strict Phase II overhead inequality vs. `[34]`,
`manuscript_SingleColumn_arxiv.tex:637`): for `(M, N, K) = (3, 5, 2)`, we have `0 < M < N`,
`N % M = 2 ≠ 0`, and `0 < K`, yet Scheme 1 and the full-duplex benchmark have equal Phase II
overhead (`6 = 6`). -/
theorem erratum3_phaseTwo_dai_strict_ineq_counterexample :
    0 < 3 ∧ 3 < 5 ∧ 5 % 3 ≠ 0 ∧ 0 < 2 ∧
      schemeOnePhaseTwoMinOverhead 3 5 2 = daiPhaseTwoMinOverhead 3 5 2 := by
  rw [schemeOnePhaseTwoMinOverhead_def, daiPhaseTwoMinOverhead_def]
  decide

/-- Counterexample for Erratum 4 (Eq. (11) `\label{Y_2}`, `manuscript_SingleColumn_arxiv.tex:251`):
starting the stacked matrix `Y_{b,2} = [y_b^{(\tau_1)}, ..., y_b^{(\tau_1 + \tau_2)}]` at index
`\tau_1` instead of `\tau_1 + 1` produces `\tau_2 + 1` columns instead of `\tau_2` for every
`0 < \tau_2`. -/
theorem erratum4_eq11_stack_index_mismatch (τ₁ τ₂ : ℕ) :
    (Finset.Icc τ₁ (τ₁ + τ₂)).card = τ₂ + 1 ∧
      (Finset.Icc (τ₁ + 1) (τ₁ + τ₂)).card = τ₂ := by
  constructor <;> simp only [Nat.card_Icc] <;> omega

end Papers.arxiv_2102_10886
