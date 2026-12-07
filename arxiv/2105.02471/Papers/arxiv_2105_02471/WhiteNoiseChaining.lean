module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhroshekhar Ghosh, Meixia Lin, Dongfang
   Sun, "Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets",
   arXiv:2105.02471 (v2), https://arxiv.org/abs/2105.02471, DOI:
   https://doi.org/10.1109/TSP.2022.3153596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties under
   Section 4(b) of CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.GenericChaining.Defs
public import Papers.arxiv_2105_02471.WhiteNoiseEntropy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Generic Chaining Complexity on the Time-Frequency Box

This module bounds Talagrand's $\gamma_2(\mathbb{B}_L, d)$ complexity on `gaborBox L` in terms of
the Dudley entropy integral bound proved in `WhiteNoiseEntropy.lean` (`\cite{adler2009random}`,
Section 7.3 of Ghosh, Lin, and Sun, `arXiv:2105.02471v2`):

1. **Admissible Entropy Bounds (`entropyNumber_gaborBox_admissible_le`,
   `summable_dudley_gaborBox`)**:
   relates `admissibleCard h` covering numbers on `gaborBox L` to `gaborCoveringBound L ε` and
   establishes geometric summability of the Dudley chaining series.
2. **Dudley $\gamma_2$ Upper Bound (`gaborGamma2Const`, `gamma2_gaborBox_le`)**:
   proves `ennrealGamma2 (gaborBox L) whiteNoiseCanonicalDist ≠ ⊤` and
   `gamma2 (gaborBox L) whiteNoiseCanonicalDist ≤ gaborGamma2Const * √(log L)` for all `L ≥ π`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2105_02471

private lemma entropyNumber_gaborBox_le_of_covering {L ε : ℝ} (hL : Real.pi ≤ L)
    (hε : 0 < ε) {n : ℕ} (hn : gaborCoveringBound L ε ≤ n) :
    ProbabilityTheory.entropyNumber (gaborBox L) whiteNoiseCanonicalDist n ≤ 2 * ε := by
  have hcov : ProbabilityTheory.HasQuasiCover (gaborBox L) whiteNoiseCanonicalDist n (2 * ε) := by
    simpa only [mul_one] using
      ((hasExternalQuasiCover_gaborBox hL hε).mono_card hn).toInternal
        isPseudoQuasiMetric_whiteNoiseCanonicalDist
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (ProbabilityTheory.ennrealEntropyNumber_le_of_hasQuasiCover (by positivity) hcov)

private lemma entropyNumber_gaborBox_le_two_mul_sqrt_pi (L : ℝ) (n : ℕ) :
    ProbabilityTheory.ennrealEntropyNumber (gaborBox L) whiteNoiseCanonicalDist n ≤
      ENNReal.ofReal (2 * Real.sqrt Real.pi) ∨ n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inr rfl
  · refine Or.inl ?_
    have hdiam : ProbabilityTheory.quasiEDiam whiteNoiseCanonicalDist (gaborBox L) ≤
        ENNReal.ofReal (2 * Real.sqrt Real.pi) :=
      iSup₂_le fun z _ ↦ iSup₂_le fun w _ ↦
        ENNReal.ofReal_le_ofReal (whiteNoiseCanonicalDist_le_two_mul_sqrt_pi z w)
    exact ((ProbabilityTheory.ennrealEntropyNumber_anti _ _ (Nat.succ_le_of_lt
      (Nat.pos_of_ne_zero hn0))).trans
      (ProbabilityTheory.ennrealEntropyNumber_one_le_quasiEDiam _ _)).trans hdiam

private lemma entropyNumber_gaborBox_admissible_le {L : ℝ} (hL : Real.pi ≤ L) (h : ℕ) :
    ProbabilityTheory.entropyNumber (gaborBox L) whiteNoiseCanonicalDist
      (ProbabilityTheory.admissibleCard h) ≤
      6 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (2 ^ h : ℝ) := by
  rcases h with _ | h
  · have hee : ProbabilityTheory.ennrealEntropyNumber (gaborBox L) whiteNoiseCanonicalDist 1 ≤
        ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
      rcases entropyNumber_gaborBox_le_two_mul_sqrt_pi L 1 with h1 | h0
      · exact h1
      · omega
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 2 * Real.sqrt Real.pi ≤ 6 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 := by
      have hs_lt : Real.sqrt Real.pi < Real.sqrt (2 * Real.pi ^ 3) :=
        Real.sqrt_lt_sqrt Real.pi_pos.le (by nlinarith [sq_nonneg Real.pi])
      have hL2 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg Real.pi]
    have htr := ENNReal.toReal_le_of_le_ofReal (by positivity) hee
    simpa [ProbabilityTheory.admissibleCard_zero, ProbabilityTheory.entropyNumber_def] using
      htr.trans h1
  · let M : ℕ := 2 ^ (2 ^ h)
    let ε : ℝ := 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ)
    have hM_pos : 0 < M := pow_pos (by norm_num) _
    have hL_pos : 0 < L := Real.pi_pos.trans_le hL
    have hε_pos : 0 < ε := by positivity
    have hcov_le : gaborCoveringBound L ε ≤ ProbabilityTheory.admissibleCard (h + 1) := by
      rw [ProbabilityTheory.admissibleCard_succ, gaborCoveringBound_def]
      dsimp only [ε]
      split_ifs
      · exact Nat.one_le_two_pow
      · have hratio : 3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 /
            (3 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ)) = (M : ℝ) := by
          field_simp [hL_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi ^ 3)).ne']
        rw [hratio, Nat.ceil_natCast, max_eq_right hM_pos]
        dsimp only [M]
        rw [pow_succ 2 h, ← pow_mul]
    have he := entropyNumber_gaborBox_le_of_covering hL hε_pos hcov_le
    have hM_ge : (2 : ℝ) ^ (h + 1) ≤ (M : ℝ) := by
      have hnat : h + 1 ≤ 2 ^ h := by
        clear M ε hM_pos hε_pos hcov_le he
        induction h with
        | zero => norm_num
        | succ k ih =>
          calc k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
            _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left Nat.one_le_two_pow _
            _ = 2 ^ (k + 1) := by ring
      exact_mod_cast (show 2 ^ (h + 1) ≤ 2 ^ (2 ^ h) from Nat.pow_le_pow_right (by norm_num) hnat)
    calc ProbabilityTheory.entropyNumber (gaborBox L) whiteNoiseCanonicalDist
          (ProbabilityTheory.admissibleCard (h + 1))
        ≤ 2 * ε := he
      _ = 6 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (M : ℝ) := by dsimp only [ε]; ring
      _ ≤ 6 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2 / (2 ^ (h + 1) : ℝ) := by
          gcongr

private lemma summable_dudley_gaborBox {L : ℝ} (hL : Real.pi ≤ L) :
    Summable (fun h : ℕ ↦ (2 : ℝ) ^ ((h : ℝ) / 2) *
      ProbabilityTheory.entropyNumber (gaborBox L) whiteNoiseCanonicalDist
        (ProbabilityTheory.admissibleCard h)) := by
  have hL_pos : 0 < L := Real.pi_pos.trans_le hL
  let C : ℝ := 6 * Real.sqrt (2 * Real.pi ^ 3) * L ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hgeom : Summable (fun h : ℕ ↦ C * (Real.sqrt 2 / 2) ^ h) :=
    (summable_geometric_of_lt_one (by positivity) (by
      rw [div_lt_one zero_lt_two, Real.sqrt_lt' (by norm_num)]; norm_num)).mul_left C
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (by positivity)
    (ProbabilityTheory.entropyNumber_nonneg _ _ _)) (fun h ↦ ?_) hgeom
  have he := entropyNumber_gaborBox_admissible_le hL h
  have hpow_eq : (2 : ℝ) ^ ((h : ℝ) / 2) / (2 ^ h : ℝ) = (Real.sqrt 2 / 2) ^ h := by
    rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul zero_le_two, one_div_mul_eq_div, div_eq_mul_inv, div_eq_mul_inv]
  calc (2 : ℝ) ^ ((h : ℝ) / 2) *
        ProbabilityTheory.entropyNumber (gaborBox L) whiteNoiseCanonicalDist
          (ProbabilityTheory.admissibleCard h)
      ≤ (2 : ℝ) ^ ((h : ℝ) / 2) * (C / (2 ^ h : ℝ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = C * ((2 : ℝ) ^ ((h : ℝ) / 2) / (2 ^ h : ℝ)) := by ring
    _ = C * (Real.sqrt 2 / 2) ^ h := by rw [hpow_eq]

/-- Constant ratio linking `gamma2 (gaborBox L) whiteNoiseCanonicalDist` to `√(log L)` in
`gamma2_gaborBox_le`. -/
def gaborGamma2Const : ℝ :=
  5 * (2 * Real.sqrt Real.pi +
    28 * Real.sqrt 2 / ((Real.sqrt 2 - 1) * Real.sqrt (Real.log 2)))

/-- Unfolding lemma for `gaborGamma2Const`. -/
theorem gaborGamma2Const_def :
    gaborGamma2Const =
      5 * (2 * Real.sqrt Real.pi +
        28 * Real.sqrt 2 / ((Real.sqrt 2 - 1) * Real.sqrt (Real.log 2))) :=
  rfl

/-- `0 < gaborGamma2Const`. -/
theorem gaborGamma2Const_pos : 0 < gaborGamma2Const := by
  dsimp only [gaborGamma2Const]
  have h1 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Explicit `O(√(log L))` upper bound on Talagrand's `gamma2 (gaborBox L) whiteNoiseCanonicalDist`
and finiteness of `ennrealGamma2`. -/
theorem gamma2_gaborBox_le {L : ℝ} (hL : Real.pi ≤ L) :
    ProbabilityTheory.ennrealGamma2 (gaborBox L) whiteNoiseCanonicalDist ≠ ⊤ ∧
      ProbabilityTheory.gamma2 (gaborBox L) whiteNoiseCanonicalDist ≤
        gaborGamma2Const * Real.sqrt (Real.log L) := by
  let d := whiteNoiseCanonicalDist
  let e : ℕ → ℝ := fun h ↦
    ProbabilityTheory.entropyNumber (gaborBox L) d (ProbabilityTheory.admissibleCard h)
  have he_nn : ∀ h : ℕ, 0 ≤ e h := fun h ↦ ProbabilityTheory.entropyNumber_nonneg _ _ _
  have he_fin : ∀ h : ℕ, ProbabilityTheory.ennrealEntropyNumber (gaborBox L) d
      (ProbabilityTheory.admissibleCard h) ≠ ⊤ := fun h ↦ by
    rcases entropyNumber_gaborBox_le_two_mul_sqrt_pi L (ProbabilityTheory.admissibleCard h) with
      hbd | h0
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
    · exact absurd h0 (ProbabilityTheory.admissibleCard_pos h).ne'
  have he_anti : Antitone e := by
    intro m n hmn
    exact ENNReal.toReal_mono (he_fin m)
      (ProbabilityTheory.ennrealEntropyNumber_anti _ _ (ProbabilityTheory.admissibleCard_mono hmn))
  have he_0 : e 0 ≤ 2 * Real.sqrt Real.pi := by
    rcases entropyNumber_gaborBox_le_two_mul_sqrt_pi L (ProbabilityTheory.admissibleCard 0) with
      hbd | h0
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd
    · exact absurd h0 (ProbabilityTheory.admissibleCard_pos 0).ne'
  have hsum := summable_dudley_gaborBox hL
  have hdudley :=
    isPseudoQuasiMetric_whiteNoiseCanonicalDist.gamma2_le_five_mul_dudley (gaborBox L) he_fin hsum
  have h5_ne_top :
      ProbabilityTheory.ennrealGamma2 (gaborBox L) d ≠ ⊤ := by
    have hbd := isPseudoQuasiMetric_whiteNoiseCanonicalDist.ennrealGamma2_le_five_mul_dudley
      (gaborBox L)
    have htsum_eq : ∑' h : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) *
        ProbabilityTheory.ennrealEntropyNumber (gaborBox L) d
          (ProbabilityTheory.admissibleCard h) =
        ENNReal.ofReal (∑' h : ℕ, (2 : ℝ) ^ ((h : ℝ) / 2) * e h) := by
      have hterm : ∀ h : ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2)) *
            ProbabilityTheory.ennrealEntropyNumber (gaborBox L) d
              (ProbabilityTheory.admissibleCard h) =
          ENNReal.ofReal ((2 : ℝ) ^ ((h : ℝ) / 2) * e h) := fun h ↦ by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        exact (ENNReal.ofReal_toReal (he_fin h)).symm
      simp_rw [hterm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun h ↦ mul_nonneg (by positivity) (he_nn h))
        hsum).symm
    rw [htsum_eq] at hbd
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hbd
  refine ⟨h5_ne_top, hdudley.trans ?_⟩
  have hrhs_ge : ∀ m : ℕ, 1 ≤ m → ∀ ε ∈ Ioo (e (m + 1) / 2) (e m / 2),
      (2 : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.log 2) ≤ gaborEntropyIntegrand L ε := by
    intro m hm ε ⟨hε_lo, hε_hi⟩
    have hε_pos : 0 < ε := lt_of_le_of_lt (div_nonneg (he_nn (m + 1)) zero_le_two) hε_lo
    have hcard_lt : ProbabilityTheory.admissibleCard m < gaborCoveringBound L ε := by
      by_contra hle
      push Not at hle
      have he_le := entropyNumber_gaborBox_le_of_covering hL hε_pos hle
      linarith
    have hlog_card : (2 : ℝ) ^ m * Real.log 2 ≤ Real.log (gaborCoveringBound L ε : ℝ) := by
      have hm_eq : ProbabilityTheory.admissibleCard m = 2 ^ (2 ^ m) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        exact ProbabilityTheory.admissibleCard_succ k
      have hge : (ProbabilityTheory.admissibleCard m : ℝ) ≤ gaborCoveringBound L ε :=
        Nat.cast_le.mpr hcard_lt.le
      have hpos_card : (0 : ℝ) < ProbabilityTheory.admissibleCard m :=
        Nat.cast_pos.mpr (ProbabilityTheory.admissibleCard_pos m)
      calc (2 : ℝ) ^ m * Real.log 2 = Real.log ((2 : ℝ) ^ (2 ^ m)) := by
            rw [Real.log_pow]
            push_cast
            rfl
        _ = Real.log (ProbabilityTheory.admissibleCard m : ℝ) := by rw [hm_eq]; norm_cast
        _ ≤ Real.log (gaborCoveringBound L ε : ℝ) := Real.log_le_log hpos_card hge
    rw [gaborEntropyIntegrand_def]
    calc (2 : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.log 2)
        = Real.sqrt ((2 : ℝ) ^ m * Real.log 2) := by
          rw [Real.sqrt_mul (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
            show (2 : ℝ) ^ ((m : ℝ) / 2) = ((2 : ℝ) ^ (m : ℝ)) ^ (1 / 2 : ℝ) by
              rw [← Real.rpow_mul zero_le_two]; ring_nf,
            ← Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt (Real.log (gaborCoveringBound L ε : ℝ)) := Real.sqrt_le_sqrt hlog_card
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hint_all := integrableOn_gaborEntropyIntegrand hL
  have hterm_ge : ∀ m : ℕ, 1 ≤ m →
      (2 : ℝ) ^ ((m : ℝ) / 2) * (e m - e (m + 1)) ≤
        (2 / Real.sqrt (Real.log 2)) *
          ∫ ε in Ioc (e (m + 1) / 2) (e m / 2), gaborEntropyIntegrand L ε := fun m hm1 ↦ by
    have hmono_e : e (m + 1) / 2 ≤ e m / 2 :=
      div_le_div_of_nonneg_right (he_anti (Nat.le_succ m)) zero_le_two
    have hsub : Ioc (e (m + 1) / 2) (e m / 2) ⊆ Ioc 0 (2 * Real.sqrt Real.pi) := by
      intro ε ⟨hε1, hε2⟩
      have hm_le : e m ≤ e 0 := he_anti (Nat.zero_le m)
      have hlo : 0 ≤ e (m + 1) / 2 := div_nonneg (he_nn _) zero_le_two
      have hhi : e m / 2 ≤ 2 * Real.sqrt Real.pi := by linarith [he_0, Real.sqrt_nonneg Real.pi]
      exact ⟨lt_of_le_of_lt hlo hε1, hε2.trans hhi⟩
    have hconst_int :
        ∫ _ in Ioc (e (m + 1) / 2) (e m / 2),
            (2 : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.log 2) ≤
          ∫ ε in Ioc (e (m + 1) / 2) (e m / 2), gaborEntropyIntegrand L ε := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        setIntegral_congr_set (t := Ioo (e (m + 1) / 2) (e m / 2)) Ioo_ae_eq_Ioc.symm]
      refine setIntegral_mono_on
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        ((hint_all.mono_set hsub).mono_set Ioo_subset_Ioc_self)
        measurableSet_Ioo (hrhs_ge m hm1)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hmono_e, smul_eq_mul] at hconst_int
    have hslog : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
    have hle_mul :=
      mul_le_mul_of_nonneg_left hconst_int (by positivity : 0 ≤ 2 / Real.sqrt (Real.log 2))
    refine le_trans ?_ hle_mul
    have : (2 / Real.sqrt (Real.log 2)) *
        ((e m / 2 - e (m + 1) / 2) * ((2 : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.log 2))) =
        (2 : ℝ) ^ ((m : ℝ) / 2) * (e m - e (m + 1)) := by
      field_simp [hslog.ne']
    exact this.ge
  have hsum_int : ∀ N : ℕ, 1 ≤ N →
      (∑ m ∈ Finset.Icc 1 N, ∫ ε in Ioc (e (m + 1) / 2) (e m / 2), gaborEntropyIntegrand L ε) ≤
        ∫ ε in Ioc (e (N + 1) / 2) (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε := by
    intro N hN1
    induction N, hN1 using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hlo : 0 ≤ e 2 / 2 := div_nonneg (he_nn 2) zero_le_two
      have hmid : e 2 / 2 ≤ e 1 / 2 :=
        div_le_div_of_nonneg_right (he_anti (Nat.le_succ 1)) zero_le_two
      have hhi : e 1 / 2 ≤ 2 * Real.sqrt Real.pi := by
        linarith [he_anti (zero_le_one : 0 ≤ 1), he_0, Real.sqrt_nonneg Real.pi]
      have hint_top : IntegrableOn (gaborEntropyIntegrand L)
          (Ioc (e 2 / 2) (2 * Real.sqrt Real.pi)) :=
        hint_all.mono_set (Ioc_subset_Ioc_left hlo)
      have hunion : Ioc (e 2 / 2) (2 * Real.sqrt Real.pi) =
          Ioc (e 2 / 2) (e 1 / 2) ∪ Ioc (e 1 / 2) (2 * Real.sqrt Real.pi) :=
        (Ioc_union_Ioc_eq_Ioc hmid hhi).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_top.mono_set (Ioc_subset_Ioc_right hhi))
        (hint_top.mono_set (Ioc_subset_Ioc_left hmid))]
      have hnonneg : 0 ≤ ∫ ε in Ioc (e 1 / 2) (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε :=
        setIntegral_nonneg measurableSet_Ioc fun ε _ ↦ gaborEntropyIntegrand_nonneg L ε
      linarith
    | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hIcc_eq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc_eq, Finset.sum_insert hnotmem]
      have hlo : 0 ≤ e (k + 2) / 2 := div_nonneg (he_nn _) zero_le_two
      have hmid : e (k + 2) / 2 ≤ e (k + 1) / 2 :=
        div_le_div_of_nonneg_right (he_anti (Nat.le_succ _)) zero_le_two
      have hhi : e (k + 1) / 2 ≤ 2 * Real.sqrt Real.pi := by
        linarith [he_anti (Nat.zero_le (k + 1)), he_0, Real.sqrt_nonneg Real.pi]
      have hint_top : IntegrableOn (gaborEntropyIntegrand L)
          (Ioc (e (k + 2) / 2) (2 * Real.sqrt Real.pi)) :=
        hint_all.mono_set (Ioc_subset_Ioc_left hlo)
      have hunion : Ioc (e (k + 2) / 2) (2 * Real.sqrt Real.pi) =
          Ioc (e (k + 2) / 2) (e (k + 1) / 2) ∪ Ioc (e (k + 1) / 2) (2 * Real.sqrt Real.pi) :=
        (Ioc_union_Ioc_eq_Ioc hmid hhi).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_top.mono_set (Ioc_subset_Ioc_right hhi))
        (hint_top.mono_set (Ioc_subset_Ioc_left hmid))]
      exact add_le_add_right ih _
  have hfinite_step : ∀ N : ℕ, 1 ≤ N →
      (∑ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((m : ℝ) / 2) * (e m - e (m + 1))) ≤
        (2 / Real.sqrt (Real.log 2)) *
          ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε := by
    intro N hN1
    have hlo : 0 ≤ e (N + 1) / 2 := div_nonneg (he_nn _) zero_le_two
    have hhi : e (N + 1) / 2 ≤ 2 * Real.sqrt Real.pi := by
      linarith [he_anti (Nat.zero_le (N + 1)), he_0, Real.sqrt_nonneg Real.pi]
    have hunion : Ioc 0 (2 * Real.sqrt Real.pi) =
        Ioc 0 (e (N + 1) / 2) ∪ Ioc (e (N + 1) / 2) (2 * Real.sqrt Real.pi) :=
      (Ioc_union_Ioc_eq_Ioc hlo hhi).symm
    have hsub_le : ∫ ε in Ioc (e (N + 1) / 2) (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε ≤
        ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε := by
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_all.mono_set (Ioc_subset_Ioc_right hhi))
        (hint_all.mono_set (Ioc_subset_Ioc_left hlo))]
      have hnonneg : 0 ≤ ∫ ε in Ioc 0 (e (N + 1) / 2), gaborEntropyIntegrand L ε :=
        setIntegral_nonneg measurableSet_Ioc fun ε _ ↦ gaborEntropyIntegrand_nonneg L ε
      linarith
    calc ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((m : ℝ) / 2) * (e m - e (m + 1))
        ≤ ∑ m ∈ Finset.Icc 1 N, (2 / Real.sqrt (Real.log 2)) *
            ∫ ε in Ioc (e (m + 1) / 2) (e m / 2), gaborEntropyIntegrand L ε :=
          Finset.sum_le_sum fun m hm ↦ hterm_ge m (Finset.mem_Icc.mp hm).1
      _ = (2 / Real.sqrt (Real.log 2)) *
            ∑ m ∈ Finset.Icc 1 N,
              ∫ ε in Ioc (e (m + 1) / 2) (e m / 2), gaborEntropyIntegrand L ε :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / Real.sqrt (Real.log 2)) *
            ∫ ε in Ioc (e (N + 1) / 2) (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε :=
          mul_le_mul_of_nonneg_left (hsum_int N hN1) (by positivity)
      _ ≤ (2 / Real.sqrt (Real.log 2)) *
            ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
  have hpart_le : ∀ N : ℕ, 1 ≤ N →
      (∑ h ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((h : ℝ) / 2) * e h) ≤
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((2 / Real.sqrt (Real.log 2)) *
          ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε) +
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 : ℝ) ^ ((N : ℝ) / 2) * e N := by
    intro N hN1
    have hgeom_sum : ∀ m : ℕ, 1 ≤ m →
        (∑ h ∈ Finset.Icc 1 m, (2 : ℝ) ^ ((h : ℝ) / 2)) ≤
          (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      intro m hm1
      have hs2 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
      have hpow_sum : (∑ h ∈ Finset.Icc 1 m, (Real.sqrt 2) ^ h) =
          (Real.sqrt 2 * ((Real.sqrt 2) ^ m - 1)) / (Real.sqrt 2 - 1) := by
        have hsum_range : (∑ h ∈ Finset.range (m + 1), (Real.sqrt 2) ^ h) =
            1 + ∑ h ∈ Finset.Icc 1 m, (Real.sqrt 2) ^ h := by
          rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), pow_zero]
          congr 1
        have hgp := geom_sum_mul (Real.sqrt 2) (m + 1)
        have hgp' : (∑ h ∈ Finset.range (m + 1), (Real.sqrt 2) ^ h) =
            ((Real.sqrt 2) ^ (m + 1) - 1) / (Real.sqrt 2 - 1) :=
          eq_div_of_mul_eq (sub_ne_zero.mpr hs2.ne') hgp
        rw [hsum_range] at hgp'
        rw [eq_sub_iff_add_eq'.mpr hgp']
        rw [pow_succ']
        field_simp [(sub_pos.mpr hs2).ne']; ring
      have hpow_cast : ∀ h : ℕ, (2 : ℝ) ^ ((h : ℝ) / 2) = (Real.sqrt 2) ^ h := fun h ↦ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 ^ (1 / 2 : ℝ)), ← Real.rpow_mul zero_le_two,
          one_div_mul_eq_div]
      simp_rw [hpow_cast, hpow_sum]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sub_pos.mpr hs2)]
      nlinarith [pow_nonneg (Real.sqrt_nonneg 2) m, Real.sqrt_nonneg 2]
    have htele : ∀ h ∈ Finset.Icc 1 N,
        e h = (∑ m ∈ Finset.Ico h N, (e m - e (m + 1))) + e N := by
      intro h hh
      have hhN : h ≤ N := (Finset.mem_Icc.mp hh).2
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      induction N, hhN using Nat.le_induction with
      | base => simp
      | succ k hhk ih =>
        rw [Finset.sum_Ico_succ_top hhk]
        have hk1 : 1 ≤ k := Nat.le_trans hh1 hhk
        linarith [ih hk1 (Finset.mem_Icc.mpr ⟨hh1, hhk⟩)]
    have hswap : (∑ h ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((h : ℝ) / 2) * e h) =
        (∑ m ∈ Finset.Ico 1 N,
          (∑ h ∈ Finset.Icc 1 m, (2 : ℝ) ^ ((h : ℝ) / 2)) * (e m - e (m + 1))) +
        (∑ h ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((h : ℝ) / 2)) * e N := by
      have hexp : ∀ h ∈ Finset.Icc 1 N,
          (2 : ℝ) ^ ((h : ℝ) / 2) * e h =
            (∑ m ∈ Finset.Ico 1 N,
              if h ≤ m then (2 : ℝ) ^ ((h : ℝ) / 2) * (e m - e (m + 1)) else 0) +
            (2 : ℝ) ^ ((h : ℝ) / 2) * e N := by
        intro h hh
        rw [htele h hh, mul_add]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (Finset.Ico 1 N).filter (fun m ↦ h ≤ m) = Finset.Ico h N := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Ico]
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          omega
        rw [hfilt]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_mul]
        have hfilt : (Finset.Icc 1 N).filter (fun h ↦ h ≤ m) = Finset.Icc 1 m := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hmN : m < N := (Finset.mem_Ico.mp hm).2
          omega
        rw [hfilt]
      · exact (Finset.sum_mul _ _ _).symm
    rw [hswap]
    have hs2 : 0 ≤ Real.sqrt 2 / (Real.sqrt 2 - 1) :=
      div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr Real.one_lt_sqrt_two).le
    have hsum1 : (∑ m ∈ Finset.Ico 1 N,
        (∑ h ∈ Finset.Icc 1 m, (2 : ℝ) ^ ((h : ℝ) / 2)) * (e m - e (m + 1))) ≤
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
          (∑ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((m : ℝ) / 2) * (e m - e (m + 1))) := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.Ico 1 N,
            (∑ h ∈ Finset.Icc 1 m, (2 : ℝ) ^ ((h : ℝ) / 2)) * (e m - e (m + 1))
          ≤ ∑ m ∈ Finset.Ico 1 N,
              (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
                ((2 : ℝ) ^ ((m : ℝ) / 2) * (e m - e (m + 1))) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have hdiff_nn : 0 ≤ e m - e (m + 1) := sub_nonneg.mpr (he_anti (Nat.le_succ m))
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hgeom_sum m hm1) hdiff_nn
        _ ≤ ∑ m ∈ Finset.Icc 1 N,
              (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
                ((2 : ℝ) ^ ((m : ℝ) / 2) * (e m - e (m + 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
              (fun m _ _ ↦ mul_nonneg hs2 (mul_nonneg (by positivity)
                (sub_nonneg.mpr (he_anti (Nat.le_succ m)))))
    have hlast : (∑ h ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((h : ℝ) / 2)) * e N ≤
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 : ℝ) ^ ((N : ℝ) / 2) * e N :=
      mul_le_mul_of_nonneg_right (hgeom_sum N hN1) (he_nn N)
    exact add_le_add (hsum1.trans (mul_le_mul_of_nonneg_left (hfinite_step N hN1) hs2)) hlast
  have htail_lim : Tendsto (fun N : ℕ ↦ (Real.sqrt 2 / (Real.sqrt 2 - 1)) *
      (2 : ℝ) ^ ((N : ℝ) / 2) * e N) atTop (𝓝 0) := by
    have hsumm_n : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ ((N : ℝ) / 2) * e N) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    simpa [mul_assoc] using hsumm_n.const_mul (Real.sqrt 2 / (Real.sqrt 2 - 1))
  have htsum_eq : (∑' h : ℕ, (2 : ℝ) ^ ((h : ℝ) / 2) * e h) =
      e 0 + ∑' m : ℕ, (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * e (m + 1) := by
    dsimp only [e, d]
    rw [hsum.tsum_eq_zero_add]
    simp [ProbabilityTheory.admissibleCard_zero]
  have htend_part : Tendsto
      (fun N : ℕ ↦ ∑ h ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((h : ℝ) / 2) * e h) atTop
      (𝓝 (∑' m : ℕ, (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * e (m + 1))) := by
    have hsum1 : Summable (fun m : ℕ ↦ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * e (m + 1)) :=
      (summable_nat_add_iff 1).mpr hsum
    have hpart_eq : (fun N : ℕ ↦ ∑ h ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((h : ℝ) / 2) * e h) =
        fun N : ℕ ↦ ∑ m ∈ Finset.range N, (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * e (m + 1) := by
      ext N
      refine Finset.sum_bij (fun h _ ↦ h - 1) ?_ ?_ ?_ ?_
      · intro h hh; simp only [Finset.mem_Icc] at hh; simp only [Finset.mem_range]; omega
      · intro h₁ hh₁ h₂ hh₂ h12; simp only [Finset.mem_Icc] at hh₁ hh₂; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_range] at hm; simp [hm]
      · intro h hh; simp only [Finset.mem_Icc] at hh; rw [Nat.sub_add_cancel hh.1]
    rw [hpart_eq]
    exact hsum1.hasSum.tendsto_sum_nat
  have hsucc_bound :
      (∑' m : ℕ, (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * e (m + 1)) ≤
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((2 / Real.sqrt (Real.log 2)) *
          ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε) := by
    have htend_rhs : Tendsto (fun N : ℕ ↦
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((2 / Real.sqrt (Real.log 2)) *
          ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε) +
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 : ℝ) ^ ((N : ℝ) / 2) * e N) atTop
        (𝓝 ((Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((2 / Real.sqrt (Real.log 2)) *
          ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε) + 0)) :=
      tendsto_const_nhds.add htail_lim
    rw [add_zero] at htend_rhs
    exact le_of_tendsto_of_tendsto' htend_part htend_rhs fun N ↦ by
      rcases eq_or_ne N 0 with rfl | hN
      · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
        have hs2 : 0 ≤ Real.sqrt 2 / (Real.sqrt 2 - 1) :=
          div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr Real.one_lt_sqrt_two).le
        have hint_nn : 0 ≤ ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε :=
          setIntegral_nonneg measurableSet_Ioc fun ε _ ↦ gaborEntropyIntegrand_nonneg L ε
        have h0_nn : 0 ≤ (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (2 : ℝ) ^ ((0 : ℝ) / 2) * e 0 :=
          mul_nonneg (mul_nonneg hs2 (by positivity)) (he_nn 0)
        have hterm1 : 0 ≤ (Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((2 / Real.sqrt (Real.log 2)) *
            ∫ ε in Ioc 0 (2 * Real.sqrt Real.pi), gaborEntropyIntegrand L ε) :=
          mul_nonneg hs2 (mul_nonneg (by positivity) hint_nn)
        linarith
      · exact hpart_le N (Nat.pos_of_ne_zero hN)
  have hL_pos : 0 < L := Real.pi_pos.trans_le hL
  have hlog_ge1 : 1 ≤ Real.sqrt (Real.log L) := Real.one_le_sqrt.mpr (by
    rw [Real.le_log_iff_exp_le hL_pos]
    linarith [Real.exp_one_lt_three, Real.pi_gt_three])
  have he0_log : e 0 ≤ 2 * Real.sqrt Real.pi * Real.sqrt (Real.log L) := by
    calc e 0 ≤ 2 * Real.sqrt Real.pi := he_0
      _ = 2 * Real.sqrt Real.pi * 1 := (mul_one _).symm
      _ ≤ 2 * Real.sqrt Real.pi * Real.sqrt (Real.log L) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
  have hdudley_int := dudleyIntegral_gaborBox_lt_fourteen_mul_sqrt_log hL
  have hs2 : 0 ≤ Real.sqrt 2 / (Real.sqrt 2 - 1) :=
    div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr Real.one_lt_sqrt_two).le
  calc 5 * 1 * ∑' h : ℕ, (2 : ℝ) ^ ((h : ℝ) / 2) * e h
      = 5 * (e 0 + ∑' m : ℕ, (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * e (m + 1)) := by
        rw [mul_one, htsum_eq]
    _ ≤ 5 * (2 * Real.sqrt Real.pi * Real.sqrt (Real.log L) +
          (Real.sqrt 2 / (Real.sqrt 2 - 1)) * ((2 / Real.sqrt (Real.log 2)) *
            (14 * Real.sqrt (Real.log L)))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add he0_log (hsucc_bound.trans ?_)) (by norm_num)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdudley_int.le (by positivity)) hs2
    _ = gaborGamma2Const * Real.sqrt (Real.log L) := by
        dsimp only [gaborGamma2Const]
        field_simp [(sub_pos.mpr Real.one_lt_sqrt_two).ne',
          (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)).ne']
        ring

end Papers.arxiv_2105_02471
