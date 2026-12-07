module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.OfdmBeamformer
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Computational Complexity Analysis (Section V and Table I)

This module formalizes the computational complexity bounds from Section V and Table I of
`arXiv:2105.13647v5` for the proposed narrowband (Algorithm 1) and broadband MIMO-OFDM
(Algorithm 2) joint IRS and hybrid beamforming designs, as well as asymptotic comparisons against
the MO-based and GMD-based baselines in Table I.

## Main declarations

- `irsDesignFlops`, `narrowbandHybridFlops`, `narrowbandProposedFlops`, `ofdmIrsFlops`,
  `ofdmHybridFlops`, `ofdmProposedFlops`, `table1BaselineNarrowbandFlops`,
  `table1BaselineOfdmFlops`: explicit scalar operation counts for Algorithm 1, Algorithm 2, and
  the Table I MO/GMD baselines.
- `isTheta_irsDesignFlops`, `isBigO_narrowbandHybridFlops`, `isTheta_narrowbandHybridFlops`,
  `isLittleO_narrowbandHybridFlops_irs`, `isTheta_narrowbandProposedFlops`,
  `isTheta_ofdmProposedFlops`: asymptotic bounds matching Section V (`O(N_t N_r M)`,
  `O(N_t N_r + N_t^RF N_r^RF N_min^RF)`, `O(K N_t N_r M)`).
- `isBigO_narrowbandProposedFlops_table1Baseline`, `isBigO_ofdmProposedFlops_table1Baseline`,
  `isLittleO_narrowbandProposedFlops_table1Baseline`, `isLittleO_ofdmProposedFlops_table1Baseline`:
  Table I dominance and strict asymptotic advantage when `M = o(min(N_t, N_r))`.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Computational Complexity Counts and Asymptotic Bounds (Section V, Table I) -/

/-- Operation count of Algorithm 1 Step 1 (IRS reflection matrix `v⋆` and `H_tot⋆ = H_TR + H_IR Φ⋆
H_TI`). -/
def irsDesignFlops (Nt Nr M : ℕ) : ℝ :=
  (M : ℝ) + (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ)

theorem irsDesignFlops_def (Nt Nr M : ℕ) :
    irsDesignFlops Nt Nr M =
      (M : ℝ) + (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ) := by
  rfl

theorem irsDesignFlops_nonneg (Nt Nr M : ℕ) : 0 ≤ irsDesignFlops Nt Nr M := by
  rw [irsDesignFlops_def]
  positivity

/-- Operation count of Algorithm 1 Steps 2–3 (analog candidate projections `H_tot⋆ A_t`,
`(H_tot⋆)ᴴ A_r`, effective channel `H_eff⋆`, and `rRF × tRF` baseband SVD/waterfilling). -/
def narrowbandHybridFlops (nTR nIR nTI rRF tRF Nt Nr : ℕ) : ℝ :=
  (Nt : ℝ) * (Nr : ℝ) * ((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) * (Nr : ℝ) +
    (Nt : ℝ) * (Nr : ℝ) * ((nTR + nIR : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) * (Nt : ℝ) +
    (rRF : ℝ) * (Nr : ℝ) * (Nt : ℝ) + (rRF : ℝ) * (Nt : ℝ) * (tRF : ℝ) +
    (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)

theorem narrowbandHybridFlops_def (nTR nIR nTI rRF tRF Nt Nr : ℕ) :
    narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr =
      (Nt : ℝ) * (Nr : ℝ) * ((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) * (Nr : ℝ) +
        (Nt : ℝ) * (Nr : ℝ) * ((nTR + nIR : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) * (Nt : ℝ) +
        (rRF : ℝ) * (Nr : ℝ) * (Nt : ℝ) + (rRF : ℝ) * (Nt : ℝ) * (tRF : ℝ) +
        (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) := by rfl

theorem narrowbandHybridFlops_nonneg (nTR nIR nTI rRF tRF Nt Nr : ℕ) :
    0 ≤ narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr := by
  rw [narrowbandHybridFlops_def]
  positivity

/-- Total operation count of the proposed Algorithm 1 narrowband joint design. -/
def narrowbandProposedFlops (nTR nIR nTI rRF tRF Nt Nr M : ℕ) : ℝ :=
  irsDesignFlops Nt Nr M + narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr

theorem narrowbandProposedFlops_def (nTR nIR nTI rRF tRF Nt Nr M : ℕ) :
    narrowbandProposedFlops nTR nIR nTI rRF tRF Nt Nr M =
      irsDesignFlops Nt Nr M + narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr := by rfl

theorem narrowbandProposedFlops_nonneg (nTR nIR nTI rRF tRF Nt Nr M : ℕ) :
    0 ≤ narrowbandProposedFlops nTR nIR nTI rRF tRF Nt Nr M :=
  add_nonneg (irsDesignFlops_nonneg _ _ _) (narrowbandHybridFlops_nonneg _ _ _ _ _ _ _)

/-- Operation count of Algorithm 2 Step 1 (common `Φ⋆` and `K` subcarrier total channels). -/
def ofdmIrsFlops (K Nt Nr M : ℕ) : ℝ :=
  (M : ℝ) + (K : ℝ) * ((Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ))

theorem ofdmIrsFlops_def (K Nt Nr M : ℕ) :
    ofdmIrsFlops K Nt Nr M =
      (M : ℝ) +
        (K : ℝ) * ((Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ)) := by
  rfl

theorem ofdmIrsFlops_nonneg (K Nt Nr M : ℕ) : 0 ≤ ofdmIrsFlops K Nt Nr M := by
  rw [ofdmIrsFlops_def]
  positivity

/-- Operation count of Algorithm 2 Steps 2–3 (per-subcarrier projections, frequency counting over
`K` blocks, and per-subcarrier `rRF × tRF` baseband SVDs). -/
def ofdmHybridFlops (K nTR nIR nTI rRF tRF Nt Nr : ℕ) : ℝ :=
  (K : ℝ) * narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr +
    (K : ℝ) * (((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ))

theorem ofdmHybridFlops_def (K nTR nIR nTI rRF tRF Nt Nr : ℕ) :
    ofdmHybridFlops K nTR nIR nTI rRF tRF Nt Nr =
      (K : ℝ) * narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr +
        (K : ℝ) * (((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ)) := by rfl

theorem ofdmHybridFlops_nonneg (K nTR nIR nTI rRF tRF Nt Nr : ℕ) :
    0 ≤ ofdmHybridFlops K nTR nIR nTI rRF tRF Nt Nr := by
  rw [ofdmHybridFlops_def]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (narrowbandHybridFlops_nonneg _ _ _ _ _ _ _))
    (by positivity)

/-- Total operation count of the proposed Algorithm 2 MIMO-OFDM joint design. -/
def ofdmProposedFlops (K nTR nIR nTI rRF tRF Nt Nr M : ℕ) : ℝ :=
  ofdmIrsFlops K Nt Nr M + ofdmHybridFlops K nTR nIR nTI rRF tRF Nt Nr

theorem ofdmProposedFlops_def (K nTR nIR nTI rRF tRF Nt Nr M : ℕ) :
    ofdmProposedFlops K nTR nIR nTI rRF tRF Nt Nr M =
      ofdmIrsFlops K Nt Nr M + ofdmHybridFlops K nTR nIR nTI rRF tRF Nt Nr := by rfl

theorem ofdmProposedFlops_nonneg (K nTR nIR nTI rRF tRF Nt Nr M : ℕ) :
    0 ≤ ofdmProposedFlops K nTR nIR nTI rRF tRF Nt Nr M :=
  add_nonneg (ofdmIrsFlops_nonneg _ _ _ _) (ofdmHybridFlops_nonneg _ _ _ _ _ _ _ _)

/-- Leading complexity scale of the Table I MO-based [Wang et al. 2021] and GMD-based
[Ying et al. 2020] narrowband benchmarks: `N_t N_r M + N_t N_r min(N_t, N_r)`. -/
def table1BaselineNarrowbandFlops (Nt Nr M : ℕ) : ℝ :=
  (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ) * (min Nt Nr : ℝ)

theorem table1BaselineNarrowbandFlops_def (Nt Nr M : ℕ) :
    table1BaselineNarrowbandFlops Nt Nr M =
      (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) + (Nt : ℝ) * (Nr : ℝ) * (min Nt Nr : ℝ) := by rfl

theorem table1BaselineNarrowbandFlops_nonneg (Nt Nr M : ℕ) :
    0 ≤ table1BaselineNarrowbandFlops Nt Nr M := by
  rw [table1BaselineNarrowbandFlops_def]
  positivity

/-- Leading complexity scale of the Table I MO-based and GMD-based MIMO-OFDM benchmarks:
`K N_t N_r M + K N_t N_r min(N_t, N_r)`. -/
def table1BaselineOfdmFlops (K Nt Nr M : ℕ) : ℝ :=
  (K : ℝ) * table1BaselineNarrowbandFlops Nt Nr M

theorem table1BaselineOfdmFlops_def (K Nt Nr M : ℕ) :
    table1BaselineOfdmFlops K Nt Nr M =
      (K : ℝ) * table1BaselineNarrowbandFlops Nt Nr M := by rfl

theorem table1BaselineOfdmFlops_nonneg (K Nt Nr M : ℕ) :
    0 ≤ table1BaselineOfdmFlops K Nt Nr M :=
  mul_nonneg (Nat.cast_nonneg _) (table1BaselineNarrowbandFlops_nonneg _ _ _)

private lemma narrowbandHybridFlops_le_const_mul {nTR nIR nTI rRF tRF Nt Nr : ℕ}
    (hNt : 0 < Nt) (hNr : 0 < Nr) :
    narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr ≤
      (((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) +
        ((nTR + nIR : ℕ) : ℝ) + (rRF : ℝ) + (rRF : ℝ) * (tRF : ℝ) + 1) *
        ((Nt : ℝ) * (Nr : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
  have hNt1 : (1 : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hNt
  have hNr1 : (1 : ℝ) ≤ (Nr : ℝ) := by exact_mod_cast hNr
  have hNtNr_nn : 0 ≤ (Nt : ℝ) * (Nr : ℝ) := by positivity
  have hrf_nn : 0 ≤ (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) := by positivity
  have hS_nn : 0 ≤ (Nt : ℝ) * (Nr : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) := by
    positivity
  have hterm1 : (Nt : ℝ) * (Nr : ℝ) * ((nTR + nTI : ℕ) : ℝ) ≤
      ((nTR + nTI : ℕ) : ℝ) * ((Nt : ℝ) * (Nr : ℝ) +
        (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
    nlinarith
  have hterm2 : ((nTR + nTI : ℕ) : ℝ) * (Nr : ℝ) ≤
      ((nTR + nTI : ℕ) : ℝ) * ((Nt : ℝ) * (Nr : ℝ) +
        (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
    have hle : (Nr : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) := by nlinarith
    nlinarith
  have hterm3 : (Nt : ℝ) * (Nr : ℝ) * ((nTR + nIR : ℕ) : ℝ) ≤
      ((nTR + nIR : ℕ) : ℝ) * ((Nt : ℝ) * (Nr : ℝ) +
        (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
    nlinarith
  have hterm4 : ((nTR + nIR : ℕ) : ℝ) * (Nt : ℝ) ≤
      ((nTR + nIR : ℕ) : ℝ) * ((Nt : ℝ) * (Nr : ℝ) +
        (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
    have hle : (Nt : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) := by nlinarith
    nlinarith
  have hterm5 : (rRF : ℝ) * (Nr : ℝ) * (Nt : ℝ) ≤
      (rRF : ℝ) * ((Nt : ℝ) * (Nr : ℝ) +
        (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
    nlinarith
  have hterm6 : (rRF : ℝ) * (Nt : ℝ) * (tRF : ℝ) ≤
      ((rRF : ℝ) * (tRF : ℝ)) * ((Nt : ℝ) * (Nr : ℝ) +
        (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
    have hle : (Nt : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) := by nlinarith
    have hrft : (0 : ℝ) ≤ (rRF : ℝ) * (tRF : ℝ) := by positivity
    nlinarith
  have hterm7 : (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) ≤
      1 * ((Nt : ℝ) * (Nr : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
    linarith
  rw [narrowbandHybridFlops_def]
  linarith

private lemma irsDesignFlops_le_four_mul {Nt Nr M : ℕ} (hNt : 0 < Nt) (hNr : 0 < Nr)
    (hM : 0 < M) :
    irsDesignFlops Nt Nr M ≤ 4 * ((Nt : ℝ) * (Nr : ℝ) * (M : ℝ)) := by
  have hNt1 : (1 : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hNt
  have hNr1 : (1 : ℝ) ≤ (Nr : ℝ) := by exact_mod_cast hNr
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hNtNr1 : (1 : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) := by nlinarith
  have hNrM1 : (1 : ℝ) ≤ (Nr : ℝ) * (M : ℝ) := by nlinarith
  have h1 : (M : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) := by nlinarith
  have h2 : (Nr : ℝ) * (M : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) := by nlinarith
  have h3 : (Nt : ℝ) * (Nr : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) := by nlinarith
  rw [irsDesignFlops_def]
  linarith

private lemma narrowbandHybridFlops_le_const_mul_prod {nTR nIR nTI rRF tRF Nt Nr M : ℕ}
    (hNt : 0 < Nt) (hNr : 0 < Nr) (hM : 0 < M) :
    narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr ≤
      ((((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) +
        ((nTR + nIR : ℕ) : ℝ) + (rRF : ℝ) + (rRF : ℝ) * (tRF : ℝ) + 1) *
        (1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ))) *
        ((Nt : ℝ) * (Nr : ℝ) * (M : ℝ)) := by
  have hNt1 : (1 : ℝ) ≤ (Nt : ℝ) := by exact_mod_cast hNt
  have hNr1 : (1 : ℝ) ≤ (Nr : ℝ) := by exact_mod_cast hNr
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hNtNr1 : (1 : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) := by nlinarith
  have hprod1 : (1 : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) := by nlinarith
  have hNtNr_le : (Nt : ℝ) * (Nr : ℝ) ≤ (Nt : ℝ) * (Nr : ℝ) * (M : ℝ) := by nlinarith
  have hrf_le : (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) ≤
      ((rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) * ((Nt : ℝ) * (Nr : ℝ) * (M : ℝ)) := by
    have hrf_nn : 0 ≤ (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) := by positivity
    nlinarith
  have hsum_le : (Nt : ℝ) * (Nr : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) ≤
      (1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) * ((Nt : ℝ) * (Nr : ℝ) * (M : ℝ)) := by
    linarith
  have hc_nn : 0 ≤ (((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) +
      ((nTR + nIR : ℕ) : ℝ) + (rRF : ℝ) + (rRF : ℝ) * (tRF : ℝ) + 1) := by positivity
  calc narrowbandHybridFlops nTR nIR nTI rRF tRF Nt Nr
      ≤ _ * ((Nt : ℝ) * (Nr : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) :=
        narrowbandHybridFlops_le_const_mul hNt hNr
    _ ≤ _ * ((1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) *
          ((Nt : ℝ) * (Nr : ℝ) * (M : ℝ))) := mul_le_mul_of_nonneg_left hsum_le hc_nn
    _ = _ := by ring

/-- Exact asymptotic scale `Θ(N_t N_r M)` of the proposed narrowband IRS design (Section V). -/
theorem isTheta_irsDesignFlops {ι : Type*} {l : Filter ι} {Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ k in l, 0 < Nt k ∧ 0 < Nr k ∧ 0 < M k) :
    (fun k ↦ irsDesignFlops (Nt k) (Nr k) (M k)) =Θ[l]
      (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 4 (hpos.mono fun k hk ↦ ?_),
    Asymptotics.IsBigO.of_bound 1 (hpos.mono fun k hk ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (irsDesignFlops_nonneg _ _ _),
      Real.norm_of_nonneg (by positivity)]
    exact irsDesignFlops_le_four_mul hk.1 hk.2.1 hk.2.2
  · rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (irsDesignFlops_nonneg _ _ _), one_mul, irsDesignFlops_def]
    have hnn : 0 ≤ (M k : ℝ) + (Nr k : ℝ) * (M k : ℝ) := by positivity
    have hnn2 : 0 ≤ (Nt k : ℝ) * (Nr k : ℝ) := by positivity
    linarith

/-- Big-O complexity `O(N_t N_r + N_t^RF N_r^RF min(N_t^RF, N_r^RF))` of the proposed narrowband
hybrid beamformer stage (Section V). -/
theorem isBigO_narrowbandHybridFlops {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {Nt Nr : ι → ℕ}
    (hpos : ∀ᶠ k in l, 0 < Nt k ∧ 0 < Nr k) :
    (fun k ↦ narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt k) (Nr k)) =O[l]
      (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    (((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) +
      ((nTR + nIR : ℕ) : ℝ) + (rRF : ℝ) + (rRF : ℝ) * (tRF : ℝ) + 1)
    (hpos.mono fun k hk ↦ ?_)
  rw [Real.norm_of_nonneg (narrowbandHybridFlops_nonneg _ _ _ _ _ _ _),
    Real.norm_of_nonneg (by positivity)]
  exact narrowbandHybridFlops_le_const_mul hk.1 hk.2

/-- Tight asymptotic complexity `Θ(N_t N_r + N_t^RF N_r^RF min(N_t^RF, N_r^RF))` of the proposed
narrowband hybrid beamformer stage whenever `0 < rRF` and `0 < tRF` (Section V). -/
theorem isTheta_narrowbandHybridFlops {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} (hrRF : 0 < rRF) (htRF : 0 < tRF) {Nt Nr : ι → ℕ}
    (hpos : ∀ᶠ k in l, 0 < Nt k ∧ 0 < Nr k) :
    (fun k ↦ narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt k) (Nr k)) =Θ[l]
      (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) := by
  refine ⟨isBigO_narrowbandHybridFlops hpos,
    Asymptotics.IsBigO.of_bound 1 (hpos.mono fun k hk ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (narrowbandHybridFlops_nonneg _ _ _ _ _ _ _), one_mul,
    narrowbandHybridFlops_def]
  have hr1 : (1 : ℝ) ≤ (rRF : ℝ) := by exact_mod_cast hrRF
  have h1 : (Nt k : ℝ) * (Nr k : ℝ) ≤ (rRF : ℝ) * (Nr k : ℝ) * (Nt k : ℝ) := by
    nlinarith [show 0 ≤ (Nt k : ℝ) * (Nr k : ℝ) by positivity]
  have hrest : 0 ≤ (Nt k : ℝ) * (Nr k : ℝ) * ((nTR + nTI : ℕ) : ℝ) +
      ((nTR + nTI : ℕ) : ℝ) * (Nr k : ℝ) +
      (Nt k : ℝ) * (Nr k : ℝ) * ((nTR + nIR : ℕ) : ℝ) +
      ((nTR + nIR : ℕ) : ℝ) * (Nt k : ℝ) +
      (rRF : ℝ) * (Nt k : ℝ) * (tRF : ℝ) := by positivity
  linarith

/-- In the large-array, large-IRS regime (`M → ∞`, `N_t N_r M → ∞`), the hybrid beamformer
complexity is strictly lower order `o(N_t N_r M)` than the IRS design stage (Section V). -/
theorem isLittleO_narrowbandHybridFlops_irs {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ k in l, 0 < Nt k ∧ 0 < Nr k ∧ 0 < M k)
    (hM_top : Filter.Tendsto M l Filter.atTop) :
    (fun k ↦ narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt k) (Nr k)) =o[l]
      (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set C0 : ℝ := ((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) +
    ((nTR + nIR : ℕ) : ℝ) + (rRF : ℝ) + (rRF : ℝ) * (tRF : ℝ) + 1
  set K0 : ℝ := C0 * (1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ))
  have hK0_pos : 0 < K0 := by positivity
  have hM_ev : ∀ᶠ k in l, K0 ≤ c * (M k : ℝ) := by
    have htop : Filter.Tendsto (fun k ↦ c * (M k : ℝ)) l Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.comp hM_top)
    exact htop.eventually (Filter.eventually_ge_atTop K0)
  filter_upwards [hpos, hM_ev] with k hk hMk
  rw [Real.norm_of_nonneg (narrowbandHybridFlops_nonneg _ _ _ _ _ _ _),
    Real.norm_of_nonneg (by positivity)]
  have hNt1 : (1 : ℝ) ≤ (Nt k : ℝ) := by exact_mod_cast hk.1
  have hNr1 : (1 : ℝ) ≤ (Nr k : ℝ) := by exact_mod_cast hk.2.1
  have hprod1 : (1 : ℝ) ≤ (Nt k : ℝ) * (Nr k : ℝ) := by nlinarith
  have hK_le : K0 * ((Nt k : ℝ) * (Nr k : ℝ)) ≤ c * ((Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)) := by
    calc K0 * ((Nt k : ℝ) * (Nr k : ℝ))
        ≤ (c * (M k : ℝ)) * ((Nt k : ℝ) * (Nr k : ℝ)) :=
          mul_le_mul_of_nonneg_right hMk (by positivity)
      _ = c * ((Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)) := by ring
  have hstep1 : narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt k) (Nr k) ≤
      K0 * ((Nt k : ℝ) * (Nr k : ℝ)) := by
    have hsum_le : (Nt k : ℝ) * (Nr k : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) ≤
        (1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) * ((Nt k : ℝ) * (Nr k : ℝ)) := by
      have hrf_nn : 0 ≤ (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ) := by positivity
      nlinarith
    have hC0_nn : 0 ≤ C0 := by positivity
    calc narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt k) (Nr k)
        ≤ C0 * ((Nt k : ℝ) * (Nr k : ℝ) + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) :=
          narrowbandHybridFlops_le_const_mul hk.1 hk.2.1
      _ ≤ C0 * ((1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ)) *
            ((Nt k : ℝ) * (Nr k : ℝ))) := mul_le_mul_of_nonneg_left hsum_le hC0_nn
      _ = K0 * ((Nt k : ℝ) * (Nr k : ℝ)) := by ring
  exact hstep1.trans hK_le

/-- Exact asymptotic complexity `Θ(N_t N_r M)` of the proposed narrowband joint design
(Algorithm 1, Section V, Table I). -/
theorem isTheta_narrowbandProposedFlops {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ k in l, 0 < Nt k ∧ 0 < Nr k ∧ 0 < M k) :
    (fun k ↦ narrowbandProposedFlops nTR nIR nTI rRF tRF (Nt k) (Nr k) (M k)) =Θ[l]
      (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)) := by
  set C_hyb : ℝ :=
    (((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) +
      ((nTR + nIR : ℕ) : ℝ) + (rRF : ℝ) + (rRF : ℝ) * (tRF : ℝ) + 1) *
      (1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ))
  refine ⟨Asymptotics.IsBigO.of_bound (4 + C_hyb) (hpos.mono fun k hk ↦ ?_),
    Asymptotics.IsBigO.of_bound 1 (hpos.mono fun k hk ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (narrowbandProposedFlops_nonneg _ _ _ _ _ _ _ _),
      Real.norm_of_nonneg (by positivity), narrowbandProposedFlops_def]
    have h1 := irsDesignFlops_le_four_mul hk.1 hk.2.1 hk.2.2
    have h2 : narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt k) (Nr k) ≤
        C_hyb * ((Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)) :=
      narrowbandHybridFlops_le_const_mul_prod hk.1 hk.2.1 hk.2.2
    linarith
  · rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (narrowbandProposedFlops_nonneg _ _ _ _ _ _ _ _), one_mul,
      narrowbandProposedFlops_def, irsDesignFlops_def]
    have hnn1 : 0 ≤ (M k : ℝ) + (Nr k : ℝ) * (M k : ℝ) := by positivity
    have hnn2 : 0 ≤ (Nt k : ℝ) * (Nr k : ℝ) := by positivity
    have hnn3 : 0 ≤ narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt k) (Nr k) :=
      narrowbandHybridFlops_nonneg _ _ _ _ _ _ _
    linarith

/-- Exact asymptotic complexity `Θ(K N_t N_r M)` of the proposed broadband MIMO-OFDM joint design
(Algorithm 2, Section V, Table I). -/
theorem isTheta_ofdmProposedFlops {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {K Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ m in l, 0 < K m ∧ 0 < Nt m ∧ 0 < Nr m ∧ 0 < M m) :
    (fun m ↦ ofdmProposedFlops (K m) nTR nIR nTI rRF tRF (Nt m) (Nr m) (M m)) =Θ[l]
      (fun m ↦ (K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by
  set C_hyb : ℝ :=
    (((nTR + nTI : ℕ) : ℝ) + ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ) +
      ((nTR + nIR : ℕ) : ℝ) + (rRF : ℝ) + (rRF : ℝ) * (tRF : ℝ) + 1) *
      (1 + (rRF : ℝ) * (tRF : ℝ) * (min rRF tRF : ℝ))
  set C_freq : ℝ := ((nTR + nTI : ℕ) : ℝ) + ((nTR + nIR : ℕ) : ℝ)
  refine ⟨Asymptotics.IsBigO.of_bound (4 + C_hyb + C_freq) (hpos.mono fun m hm ↦ ?_),
    Asymptotics.IsBigO.of_bound 1 (hpos.mono fun m hm ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (ofdmProposedFlops_nonneg _ _ _ _ _ _ _ _ _),
      Real.norm_of_nonneg (by positivity), ofdmProposedFlops_def, ofdmIrsFlops_def,
      ofdmHybridFlops_def]
    have hK1 : (1 : ℝ) ≤ (K m : ℝ) := by exact_mod_cast hm.1
    have hNt1 : (1 : ℝ) ≤ (Nt m : ℝ) := by exact_mod_cast hm.2.1
    have hNr1 : (1 : ℝ) ≤ (Nr m : ℝ) := by exact_mod_cast hm.2.2.1
    have hM1 : (1 : ℝ) ≤ (M m : ℝ) := by exact_mod_cast hm.2.2.2
    have hNtNr1 : (1 : ℝ) ≤ (Nt m : ℝ) * (Nr m : ℝ) := by nlinarith
    have hprod1 : (1 : ℝ) ≤ (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ) := by nlinarith
    have hKNtNr1 : (1 : ℝ) ≤ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ)) := by nlinarith
    have hM_le : (M m : ℝ) ≤ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by
      calc (M m : ℝ) = 1 * (M m : ℝ) := (one_mul _).symm
        _ ≤ ((K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ))) * (M m : ℝ) :=
            mul_le_mul_of_nonneg_right hKNtNr1 (Nat.cast_nonneg _)
        _ = (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by ring
    have hNrM_le : (Nr m : ℝ) * (M m : ℝ) ≤ (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ) := by
      have hnn : 0 ≤ (Nr m : ℝ) * (M m : ℝ) := by positivity
      nlinarith
    have hNtNr_le : (Nt m : ℝ) * (Nr m : ℝ) ≤ (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ) := by
      have hnn : 0 ≤ (Nt m : ℝ) * (Nr m : ℝ) := by positivity
      nlinarith
    have hhyb := narrowbandHybridFlops_le_const_mul_prod
      (nTR := nTR) (nIR := nIR) (nTI := nTI) (rRF := rRF) (tRF := tRF) hm.2.1 hm.2.2.1 hm.2.2.2
    have hK_nn : 0 ≤ (K m : ℝ) := Nat.cast_nonneg _
    have hhyb_K : (K m : ℝ) * narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt m) (Nr m) ≤
        C_hyb * ((K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by
      calc (K m : ℝ) * narrowbandHybridFlops nTR nIR nTI rRF tRF (Nt m) (Nr m)
          ≤ (K m : ℝ) * (C_hyb * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ))) :=
            mul_le_mul_of_nonneg_left hhyb hK_nn
        _ = C_hyb * ((K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by ring
    have hfreq_K : (K m : ℝ) * C_freq ≤
        C_freq * ((K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by
      have hCf : 0 ≤ C_freq := by positivity
      have h1 : (K m : ℝ) ≤ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by nlinarith
      calc (K m : ℝ) * C_freq = C_freq * (K m : ℝ) := mul_comm _ _
        _ ≤ C_freq * ((K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hCf
        _ = C_freq * ((K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by ring
    have hirs_K : (K m : ℝ) * ((Nr m : ℝ) * (M m : ℝ) + (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ) +
        (Nt m : ℝ) * (Nr m : ℝ)) ≤ 3 * ((K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by
      have hsum : (Nr m : ℝ) * (M m : ℝ) + (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ) +
          (Nt m : ℝ) * (Nr m : ℝ) ≤ 3 * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by linarith
      calc (K m : ℝ) * ((Nr m : ℝ) * (M m : ℝ) + (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ) +
            (Nt m : ℝ) * (Nr m : ℝ))
          ≤ (K m : ℝ) * (3 * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum hK_nn
        _ = 3 * ((K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by ring
    linarith
  · rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (ofdmProposedFlops_nonneg _ _ _ _ _ _ _ _ _), one_mul,
      ofdmProposedFlops_def, ofdmIrsFlops_def]
    have hnn1 : 0 ≤ (M m : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ (K m : ℝ) * ((Nr m : ℝ) * (M m : ℝ)) := by positivity
    have hnn3 : 0 ≤ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ)) := by positivity
    have hnn4 : 0 ≤ ofdmHybridFlops (K m) nTR nIR nTI rRF tRF (Nt m) (Nr m) :=
      ofdmHybridFlops_nonneg _ _ _ _ _ _ _ _
    linarith

/-- Table I dominance: proposed narrowband Algorithm 1 complexity is `O` of the MO-based and
GMD-based Table I benchmarks. -/
theorem isBigO_narrowbandProposedFlops_table1Baseline {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ k in l, 0 < Nt k ∧ 0 < Nr k ∧ 0 < M k) :
    (fun k ↦ narrowbandProposedFlops nTR nIR nTI rRF tRF (Nt k) (Nr k) (M k)) =O[l]
      (fun k ↦ table1BaselineNarrowbandFlops (Nt k) (Nr k) (M k)) := by
  refine (isTheta_narrowbandProposedFlops hpos).isBigO.trans
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun k ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (table1BaselineNarrowbandFlops_nonneg _ _ _), one_mul,
    table1BaselineNarrowbandFlops_def]
  have hnn : 0 ≤ (Nt k : ℝ) * (Nr k : ℝ) * (min (Nt k) (Nr k) : ℝ) := by positivity
  linarith

/-- Table I dominance: proposed broadband Algorithm 2 complexity is `O` of the MO-based and
GMD-based Table I MIMO-OFDM benchmarks. -/
theorem isBigO_ofdmProposedFlops_table1Baseline {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {K Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ m in l, 0 < K m ∧ 0 < Nt m ∧ 0 < Nr m ∧ 0 < M m) :
    (fun m ↦ ofdmProposedFlops (K m) nTR nIR nTI rRF tRF (Nt m) (Nr m) (M m)) =O[l]
      (fun m ↦ table1BaselineOfdmFlops (K m) (Nt m) (Nr m) (M m)) := by
  refine (isTheta_ofdmProposedFlops hpos).isBigO.trans
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_))
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (table1BaselineOfdmFlops_nonneg _ _ _ _), one_mul,
    table1BaselineOfdmFlops_def, table1BaselineNarrowbandFlops_def]
  have hnn : 0 ≤ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (min (Nt m) (Nr m) : ℝ)) := by
    positivity
  linarith

/-- Table I strict asymptotic speedup (narrowband): whenever `M = o(min(N_t, N_r))`, the proposed
Algorithm 1 complexity is strictly smaller `o(...)` than the MO-based / GMD-based benchmarks. -/
theorem isLittleO_narrowbandProposedFlops_table1Baseline {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ k in l, 0 < Nt k ∧ 0 < Nr k ∧ 0 < M k)
    (hM_lt : Filter.Tendsto (fun k ↦ (M k : ℝ) / (min (Nt k) (Nr k) : ℝ)) l (nhds 0)) :
    (fun k ↦ narrowbandProposedFlops nTR nIR nTI rRF tRF (Nt k) (Nr k) (M k)) =o[l]
      (fun k ↦ table1BaselineNarrowbandFlops (Nt k) (Nr k) (M k)) := by
  have hM_o : (fun k ↦ (M k : ℝ)) =o[l] (fun k ↦ (min (Nt k) (Nr k) : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hpos, hM_lt.eventually (Metric.ball_mem_nhds 0 hc)] with k hk hball
    have hm_pos : (0 : ℝ) < (min (Nt k) (Nr k) : ℝ) := by
      exact_mod_cast lt_min hk.1 hk.2.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)] at hball
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hm_pos.le]
    exact (div_lt_iff₀ hm_pos).mp hball |>.le
  have hprod_o : (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)) =o[l]
      (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) * (min (Nt k) (Nr k) : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hM_o.bound hc] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnn : 0 ≤ (Nt k : ℝ) * (Nr k : ℝ) := by positivity
    calc (Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ)
        ≤ (Nt k : ℝ) * (Nr k : ℝ) * (c * (min (Nt k) (Nr k) : ℝ)) :=
          mul_le_mul_of_nonneg_left hk hnn
      _ = c * ((Nt k : ℝ) * (Nr k : ℝ) * (min (Nt k) (Nr k) : ℝ)) := by ring
  have hbase_O : (fun k ↦ (Nt k : ℝ) * (Nr k : ℝ) * (min (Nt k) (Nr k) : ℝ)) =O[l]
      (fun k ↦ table1BaselineNarrowbandFlops (Nt k) (Nr k) (M k)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (table1BaselineNarrowbandFlops_nonneg _ _ _), one_mul,
      table1BaselineNarrowbandFlops_def]
    have hnn : 0 ≤ (Nt k : ℝ) * (Nr k : ℝ) * (M k : ℝ) := by positivity
    linarith
  exact (isTheta_narrowbandProposedFlops hpos).isBigO.trans_isLittleO (hprod_o.trans_isBigO hbase_O)

/-- Table I strict asymptotic speedup (MIMO-OFDM): whenever `M = o(min(N_t, N_r))`, the proposed
Algorithm 2 complexity is strictly smaller `o(...)` than the MO-based / GMD-based benchmarks. -/
theorem isLittleO_ofdmProposedFlops_table1Baseline {ι : Type*} {l : Filter ι}
    {nTR nIR nTI rRF tRF : ℕ} {K Nt Nr M : ι → ℕ}
    (hpos : ∀ᶠ m in l, 0 < K m ∧ 0 < Nt m ∧ 0 < Nr m ∧ 0 < M m)
    (hM_lt : Filter.Tendsto (fun m ↦ (M m : ℝ) / (min (Nt m) (Nr m) : ℝ)) l (nhds 0)) :
    (fun m ↦ ofdmProposedFlops (K m) nTR nIR nTI rRF tRF (Nt m) (Nr m) (M m)) =o[l]
      (fun m ↦ table1BaselineOfdmFlops (K m) (Nt m) (Nr m) (M m)) := by
  have hpos' : ∀ᶠ m in l, 0 < Nt m ∧ 0 < Nr m ∧ 0 < M m :=
    hpos.mono fun _ hm ↦ hm.2
  have hM_o : (fun m ↦ (M m : ℝ)) =o[l] (fun m ↦ (min (Nt m) (Nr m) : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hpos', hM_lt.eventually (Metric.ball_mem_nhds 0 hc)] with m hm hball
    have hm_pos : (0 : ℝ) < (min (Nt m) (Nr m) : ℝ) := by
      exact_mod_cast lt_min hm.1 hm.2.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)] at hball
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hm_pos.le]
    exact (div_lt_iff₀ hm_pos).mp hball |>.le
  have hprod_o : (fun m ↦ (K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) =o[l]
      (fun m ↦ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (min (Nt m) (Nr m) : ℝ))) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hM_o.bound hc] with m hm
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hm
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnn : 0 ≤ (K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) := by positivity
    calc (K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)
        ≤ (K m : ℝ) * (Nt m : ℝ) * (Nr m : ℝ) * (c * (min (Nt m) (Nr m) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm hnn
      _ = c * ((K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (min (Nt m) (Nr m) : ℝ))) := by ring
  have hbase_O : (fun m ↦ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (min (Nt m) (Nr m) : ℝ))) =O[l]
      (fun m ↦ table1BaselineOfdmFlops (K m) (Nt m) (Nr m) (M m)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (table1BaselineOfdmFlops_nonneg _ _ _ _), one_mul,
      table1BaselineOfdmFlops_def, table1BaselineNarrowbandFlops_def]
    have hnn : 0 ≤ (K m : ℝ) * ((Nt m : ℝ) * (Nr m : ℝ) * (M m : ℝ)) := by positivity
    linarith
  exact (isTheta_ofdmProposedFlops hpos).isBigO.trans_isLittleO (hprod_o.trans_isBigO hbase_O)

end Papers.arxiv_2105_13647

end
