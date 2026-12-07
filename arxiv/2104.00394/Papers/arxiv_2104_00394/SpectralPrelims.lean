module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.Optimization.Control.Controllability.Steering
import PaperLib.Optimization.Control.Riccati.FiniteHorizon
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.Topology.Instances.Matrix

/-!
# Spectral Radius, Induced Row Norms, Digraph Patterns, and Observability Preliminaries

Foundational real spectral-radius, `ℓ_∞` row-norm, primitive row-stochastic consensus, digraph
zero/nonzero pattern, root-clustering, and one-step delayed output-injection detectability helpers
used across the `arXiv:2104.00394v2` formalization.

## Main declarations

* `Papers.arxiv_2104_00394.realSpectralRadius`, `Papers.arxiv_2104_00394.linftyRowNorm`,
  `Papers.arxiv_2104_00394.exists_norm_pow_le_of_realSpectralRadius_lt`,
  `Papers.arxiv_2104_00394.exists_pos_mulVec_lt_of_realSpectralRadius_lt`,
  `Papers.arxiv_2104_00394.realSpectralRadius_lt_of_exists_pos_mulVec_lt`.
* `Papers.arxiv_2104_00394.samePattern`, `Papers.arxiv_2104_00394.influenceDigraph`,
  `Papers.arxiv_2104_00394.structuredMatrices`,
  `Papers.arxiv_2104_00394.samePattern_eq_structuredMatrices_influenceDigraph`.
* `Papers.arxiv_2104_00394.kalmanObsMatrix`,
  `Papers.arxiv_2104_00394.mulVec_kalmanObsMatrix_injective_iff_isObservable`,
  `Papers.arxiv_2104_00394.exists_gain_mul_isSchurStable_of_isObservable`.

## Source correspondence

Supports Sections II–IV and the Appendix of `dist_delay12.tex`
(`arXiv:2104.00394v2`).
-/

@[expose] public section

open Filter Polynomial
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Real Spectral Radius, Gelfand Decay, and Induced `ℓ_∞` Row Norm -/

section RealSpectralRadiusAndNorms

/-- Real spectral radius `ρ(A)` of a real square matrix `A`, defined as the real value of the
complex spectral radius `spectralRadius ℂ (A.map Complex.ofRealHom)`. -/
noncomputable def realSpectralRadius {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal

/-- Definitional unfolding of `realSpectralRadius`. -/
theorem realSpectralRadius_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    realSpectralRadius A = (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal :=
  rfl

/-- `realSpectralRadius A` is nonnegative for every real square matrix `A`. -/
theorem realSpectralRadius_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ realSpectralRadius A :=
  ENNReal.toReal_nonneg

private lemma map_ofRealHom_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofRealHom) ^ k = (A ^ k).map Complex.ofRealHom :=
  (map_pow (RingHom.mapMatrix Complex.ofRealHom) A k).symm

private lemma le_spectralRadius_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital]
  exact le_biSup (fun z : ℂ ↦ (‖z‖₊ : ℝ≥0∞)) hμ

/-- `ENNReal.ofReal (realSpectralRadius A)` equals `spectralRadius ℂ (A.map Complex.ofRealHom)`. -/
theorem ofReal_realSpectralRadius_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ENNReal.ofReal (realSpectralRadius A) = spectralRadius ℂ (A.map Complex.ofRealHom) := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec := spectrum.spectralRadius_eq_gelfandRadius (A.map Complex.ofRealHom)
  rw [realSpectralRadius_def, hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]

/-- On an empty index type, `realSpectralRadius A = 0`. -/
theorem realSpectralRadius_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (A : Matrix ι ι ℝ) : realSpectralRadius A = 0 := by
  classical
  have h0 : spectralRadius ℂ (A.map Complex.ofRealHom) = 0 := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) bot_le
    obtain ⟨v, hv_ne, _⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    exact absurd (funext fun i : ι ↦ isEmptyElim i) hv_ne
  rw [realSpectralRadius_def, h0, ENNReal.toReal_zero]

/-- **Unconditional subcritical Gelfand decay**: if `realSpectralRadius B < θ`, there exist
`C > 0` and `ρ ∈ (0, θ)` such that `|(B ^ k) i j| ≤ C * ρ ^ k` for all `k, i, j`. -/
theorem exists_norm_pow_le_of_realSpectralRadius_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {θ : ℝ} (hθ : realSpectralRadius B < θ) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) θ, ∀ (k : ℕ) (i j : ι), |(B ^ k) i j| ≤ C * ρ ^ k := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let ρ : ℝ := (realSpectralRadius B + θ) / 2
  have hBnn : 0 ≤ realSpectralRadius B := realSpectralRadius_nonneg B
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    linarith
  have hρ_lt : ρ < θ := by
    dsimp [ρ]
    linarith
  have hg_lt : gelfandRadius (B.map Complex.ofRealHom) < ρ := by
    have hspec := spectrum.spectralRadius_eq_gelfandRadius (B.map Complex.ofRealHom)
    have h_eq : realSpectralRadius B = gelfandRadius (B.map Complex.ofRealHom) := by
      rw [realSpectralRadius_def, hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
    rw [← h_eq]
    dsimp [ρ]
    linarith
  obtain ⟨C, hC, hbound⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt (B.map Complex.ofRealHom) hg_lt
  refine ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, fun k i j ↦ ?_⟩
  calc |(B ^ k) i j| = ‖(((B ^ k) i j : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖((B.map Complex.ofRealHom) ^ k) i j‖ := by
        rw [map_ofRealHom_pow, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    _ ≤ ‖(B.map Complex.ofRealHom) ^ k‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
    _ ≤ C * ρ ^ k := hbound k

/-- Induced `ℓ_∞` matrix operator norm `max_i ∑_j |A i j|`. -/
noncomputable def linftyRowNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  (((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖A i j‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `linftyRowNorm`. -/
theorem linftyRowNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    linftyRowNorm A = (((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖A i j‖₊) : ℝ≥0) : ℝ) :=
  rfl

/-- `linftyRowNorm A` is nonnegative. -/
@[simp]
theorem linftyRowNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ linftyRowNorm A := by
  rw [linftyRowNorm_def]
  exact NNReal.coe_nonneg _

/-- `linftyRowNorm A` coincides with Mathlib's `Matrix.linftyOpNormedAddCommGroup` norm. -/
theorem linftyRowNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
    linftyRowNorm A = ‖A‖ := by
  dsimp only
  rw [linftyRowNorm_def, Matrix.linfty_opNorm_def]

/-- On a nonempty row index type, `linftyRowNorm A = sup'_i ∑_j |A i j|`. -/
theorem linftyRowNorm_eq_sup'_rowSum {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (A : Matrix m n ℝ) :
    linftyRowNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ ∑ j : n, |A i j|) := by
  rw [linftyRowNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe :
      ((Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ ∑ j : n, ‖A i j‖₊) : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ)) := by
    simpa only [Function.comp_def] using
      Finset.apply_sup'_eq_sup'_comp (f := fun i : m ↦ ∑ j : n, ‖A i j‖₊)
        (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [NNReal.coe_sum, Real.norm_eq_abs]

/-- `realSpectralRadius A ≤ linftyRowNorm A` for every real square matrix `A`. -/
theorem realSpectralRadius_le_linftyRowNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    realSpectralRadius A ≤ linftyRowNorm A := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [realSpectralRadius_eq_zero_of_isEmpty]
    exact linftyRowNorm_nonneg A
  · rw [realSpectralRadius_def]
    refine ENNReal.toReal_le_of_le_ofReal (linftyRowNorm_nonneg A) ?_
    rw [spectralRadius_eq_of_unital, iSup₂_le_iff]
    intro μ hμ
    obtain ⟨v, hv_ne, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : ι ↦ ‖v i‖) Finset.univ_nonempty
    have hvi₀_pos : 0 < ‖v i₀‖ := by
      by_contra hle
      apply hv_ne
      ext j
      exact norm_le_zero_iff.mp ((hi₀_max j (Finset.mem_univ j)).trans (not_lt.mp hle))
    have hrow : ‖μ‖ * ‖v i₀‖ ≤ (∑ j : ι, |A i₀ j|) * ‖v i₀‖ := by
      have hi := congrFun heig i₀
      have h1 : ‖μ * v i₀‖ = ‖∑ j : ι, (A i₀ j : ℂ) * v j‖ := by
        simpa [Matrix.mulVec, dotProduct] using congrArg norm hi.symm
      rw [norm_mul] at h1
      rw [h1]
      calc ‖∑ j : ι, (A i₀ j : ℂ) * v j‖
          ≤ ∑ j : ι, ‖(A i₀ j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j : ι, |A i₀ j| * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j : ι, |A i₀ j| * ‖v i₀‖ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j : ι, |A i₀ j|) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
    have hμ_le : ‖μ‖ ≤ linftyRowNorm A := by
      have h1 : ‖μ‖ ≤ ∑ j : ι, |A i₀ j| := le_of_mul_le_mul_right hrow hvi₀_pos
      rw [linftyRowNorm_eq_sup'_rowSum]
      exact h1.trans (Finset.le_sup' (fun i : ι ↦ ∑ j : ι, |A i j|) (Finset.mem_univ i₀))
    calc (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm
      _ ≤ ENNReal.ofReal (linftyRowNorm A) := ENNReal.ofReal_le_ofReal hμ_le

/-- Every row-stochastic matrix on a nonempty finite index type has `realSpectralRadius = 1`. -/
theorem realSpectralRadius_eq_one_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι) :
    realSpectralRadius P = 1 := by
  obtain ⟨hnn, hsum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hP
  refine le_antisymm ?_ ?_
  · refine (realSpectralRadius_le_linftyRowNorm P).trans ?_
    rw [linftyRowNorm_eq_sup'_rowSum]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have habs : (∑ j : ι, |P i j|) = ∑ j : ι, P i j :=
      Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hnn i j)
    rw [habs, hsum i]
  · let u : ι → ℂ := fun _ ↦ 1
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hu_ne : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
    have heig : (P.map Complex.ofRealHom) *ᵥ u = (1 : ℂ) • u := by
      ext i
      have hi : (∑ j : ι, (P i j : ℂ)) = 1 := by
        exact_mod_cast hsum i
      simpa [u, Matrix.mulVec, dotProduct] using hi
    have hmem : (1 : ℂ) ∈ spectrum ℂ (P.map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu_ne, heig⟩
    have hle := le_spectralRadius_complex hmem
    rw [← ofReal_realSpectralRadius_eq] at hle
    simpa using (ENNReal.ofReal_le_ofReal_iff (realSpectralRadius_nonneg P)).mp (by simpa using hle)

/-- `A.IsSchurStable` holds if and only if `realSpectralRadius A < 1`. -/
theorem isSchurStable_iff_realSpectralRadius_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : A.IsSchurStable ↔ realSpectralRadius A < 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · refine ⟨fun _ ↦ ?_, fun _ ↦ Matrix.isSchurStable_of_isEmpty A⟩
    rw [realSpectralRadius_eq_zero_of_isEmpty]
    exact zero_lt_one
  · rw [Matrix.isSchurStable_iff]
    refine ⟨fun hlim ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge
      push Not at hge
      let S : Finset ℂ := (A.map Complex.ofRealHom).charpoly.roots.toFinset
      have hdeg : (A.map Complex.ofRealHom).charpoly.degree ≠ 0 := by
        rw [Matrix.charpoly_degree_eq_dim]
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      obtain ⟨μ₀, hμ₀⟩ := IsAlgClosed.exists_root _ hdeg
      have hS_ne : S.Nonempty := ⟨μ₀, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hμ₀)⟩
      obtain ⟨μ, hμ_S, hμ_max⟩ := S.exists_max_image (fun z ↦ ‖z‖) hS_ne
      have hμ_spec : μ ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
          ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
            (Multiset.mem_toFinset.mp hμ_S))
      have hρ_le : realSpectralRadius A ≤ ‖μ‖ := by
        rw [realSpectralRadius_def]
        refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg μ) ?_
        rw [spectralRadius_eq_of_unital, iSup₂_le_iff]
        intro z hz
        have hz_S : z ∈ S := Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
            (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz))
        calc (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ :=
              (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)).symm
          _ ≤ ENNReal.ofReal ‖μ‖ := ENNReal.ofReal_le_ofReal (hμ_max z hz_S)
      have h1_le : 1 ≤ ‖μ‖ := hge.trans hρ_le
      obtain ⟨v, hv_ne, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv_ne
      have hk_vec : ∀ k : ℕ, ((A ^ k).map Complex.ofRealHom) *ᵥ v = (μ ^ k) • v := by
        intro k
        induction k with
        | zero => simp
        | succ m ihm =>
          rw [← map_ofRealHom_pow, pow_succ', ← Matrix.mulVec_mulVec, map_ofRealHom_pow,
            ihm, Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]
      have hpow_eig : ∀ k : ℕ, (((A ^ k).map Complex.ofRealHom) *ᵥ v) i₁ = μ ^ k * v i₁ :=
        fun k ↦ by simpa using congrFun (hk_vec k) i₁
      have htend0 : Tendsto (fun k : ℕ ↦ ‖(((A ^ k).map Complex.ofRealHom) *ᵥ v) i₁‖)
          atTop (𝓝 0) := by
        have hmat_c : Tendsto (fun k : ℕ ↦ (A ^ k).map Complex.ofRealHom) atTop (𝓝 0) := by
          refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
          have hab := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) a)) b
          have hc := (Complex.continuous_ofReal.tendsto 0).comp hab
          exact hc.congr fun k ↦ rfl
        have hvec_c : Tendsto (fun k : ℕ ↦ (((A ^ k).map Complex.ofRealHom) *ᵥ v) i₁)
            atTop (𝓝 0) := by
          have hc : Continuous (fun X : Matrix ι ι ℂ ↦ (X *ᵥ v) i₁) := by fun_prop
          have ht := (hc.tendsto 0).comp hmat_c
          rw [Matrix.zero_mulVec, Pi.zero_apply] at ht
          exact ht.congr fun k ↦ rfl
        simpa using hvec_c.norm
      have hge_const : ∀ k : ℕ, ‖v i₁‖ ≤ ‖(((A ^ k).map Complex.ofRealHom) *ᵥ v) i₁‖ := by
        intro k
        rw [hpow_eig k, norm_mul, norm_pow]
        calc ‖v i₁‖ = 1 * ‖v i₁‖ := (one_mul _).symm
          _ ≤ ‖μ‖ ^ k * ‖v i₁‖ :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ h1_le) (norm_nonneg _)
      have hv_le0 : ‖v i₁‖ ≤ 0 := ge_of_tendsto' htend0 hge_const
      exact hi₁ (norm_le_zero_iff.mp hv_le0)
    · obtain ⟨C, _, ρ, ⟨hρ_pos, hρ_lt1⟩, hbound⟩ := exists_norm_pow_le_of_realSpectralRadius_lt hlt
      have hg0 : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).const_mul C
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k i j) hg0

/-- **Positive subinvariant Perron weight existence**: if `H` is entrywise nonnegative and
`realSpectralRadius H < γ` (`[Nonempty ι]`), there exists `v : ι → ℝ` with `∀ i, 0 < v i` and
`∀ i, (H *ᵥ v) i < γ * v i`. -/
theorem exists_pos_mulVec_lt_of_realSpectralRadius_lt {ι : Type*} [Fintype ι]
    [Nonempty ι] {H : Matrix ι ι ℝ} (hH : ∀ i j, 0 ≤ H i j) {γ : ℝ}
    (hγ : realSpectralRadius H < γ) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (H *ᵥ v) i < γ * v i := by
  classical
  have hγ_pos : 0 < γ := lt_of_le_of_lt (realSpectralRadius_nonneg H) hγ
  have hM₀_schur : ((γ⁻¹ : ℝ) • H).IsSchurStable := by
    rw [isSchurStable_iff_realSpectralRadius_lt_one]
    by_contra hge
    push Not at hge
    let S : Finset ℂ := (((γ⁻¹ : ℝ) • H).map Complex.ofRealHom).charpoly.roots.toFinset
    have hdeg : (((γ⁻¹ : ℝ) • H).map Complex.ofRealHom).charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    obtain ⟨μ₀, hμ₀⟩ := IsAlgClosed.exists_root _ hdeg
    have hS_ne : S.Nonempty := ⟨μ₀, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hμ₀)⟩
    obtain ⟨μ, hμ_S, hμ_max⟩ := S.exists_max_image (fun z ↦ ‖z‖) hS_ne
    have h1_le : 1 ≤ ‖μ‖ := by
      refine hge.trans ?_
      rw [realSpectralRadius_def]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg μ) ?_
      rw [spectralRadius_eq_of_unital, iSup₂_le_iff]
      intro z hz
      have hz_S : z ∈ S := Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
          (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz))
      calc (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ :=
            (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)).symm
        _ ≤ ENNReal.ofReal ‖μ‖ := ENNReal.ofReal_le_ofReal (hμ_max z hz_S)
    have hμ_spec : μ ∈ spectrum ℂ (((γ⁻¹ : ℝ) • H).map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
          (Multiset.mem_toFinset.mp hμ_S))
    obtain ⟨v, hv_ne, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_spec
    have heigH : (H.map Complex.ofRealHom) *ᵥ v = ((γ : ℂ) * μ) • v := by
      have h1 := congrArg ((γ : ℂ) • ·) heig
      have hmap_smul : (((γ⁻¹ : ℝ) • H).map Complex.ofRealHom) =
          ((γ⁻¹ : ℝ) : ℂ) • (H.map Complex.ofRealHom) := by
        ext a b
        simp
      rw [hmap_smul, Matrix.smul_mulVec, smul_smul, smul_smul] at h1
      have hcancel : (γ : ℂ) * ((γ⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hγ_pos.ne'
      rwa [hcancel, one_smul] at h1
    have hmemH : (γ : ℂ) * μ ∈ spectrum ℂ (H.map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, heigH⟩
    have hleH := le_spectralRadius_complex hmemH
    rw [← ofReal_realSpectralRadius_eq] at hleH
    have hnorm_prod : γ ≤ ‖(γ : ℂ) * μ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
      exact le_mul_of_one_le_right hγ_pos.le h1_le
    have hle_real : ‖(γ : ℂ) * μ‖ ≤ realSpectralRadius H :=
      (ENNReal.ofReal_le_ofReal_iff (realSpectralRadius_nonneg H)).mp
        (by rwa [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)])
    linarith
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1
  have hpert : ∃ ε > (0 : ℝ), ((γ⁻¹ : ℝ) • (H + ε • J)).IsSchurStable := by
    let M₀ := (γ⁻¹ : ℝ) • H
    obtain ⟨X, Q, hX, hQ, hstein⟩ :=
      Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hM₀_schur
    have hQ_eig : ∃ δ > (0 : ℝ), ∀ Y : Matrix ι ι ℝ, Y.IsSymm →
        (∀ i j, |Y i j - Q i j| < δ) → Y.PosDef := by
      let Sph : Set (ι → ℝ) := Metric.sphere 0 1
      have hSph_comp : IsCompact Sph := isCompact_sphere 0 1
      have hSph_ne : Sph.Nonempty := ⟨fun _ ↦ 1, by
        rw [Metric.mem_sphere, dist_zero_right, pi_norm_const]
        simp⟩
      have hcont_q : ContinuousOn (fun x : ι → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) Sph :=
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn
      obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := hSph_comp.exists_isMinOn hSph_ne hcont_q
      have hx_min_ne : x_min ≠ 0 := by
        intro h0
        have hm := hx_min_mem
        rw [h0, Metric.mem_sphere, dist_self] at hm
        exact zero_ne_one hm
      have hm_pos : 0 < x_min ⬝ᵥ (Q *ᵥ x_min) := by
        simpa using hQ.dotProduct_mulVec_pos hx_min_ne
      let cardR : ℝ := Fintype.card ι
      have hcard_pos : 0 < cardR := Nat.cast_pos.mpr Fintype.card_pos
      let δ : ℝ := (x_min ⬝ᵥ (Q *ᵥ x_min)) / (2 * (cardR * cardR))
      have hδ_pos : 0 < δ := div_pos hm_pos (mul_pos (by norm_num) (mul_pos hcard_pos hcard_pos))
      refine ⟨δ, hδ_pos, fun Y hY_symm hY_close ↦ ?_⟩
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hY_symm) ?_
      intro x hx_ne
      simp only [star_trivial]
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      let u : ι → ℝ := ‖x‖⁻¹ • x
      have hu_sph : u ∈ Sph := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      have hu_norm : ‖u‖ = 1 := by
        simpa [Sph, Metric.mem_sphere, dist_zero_right] using hu_sph
      have hu_coord : ∀ i : ι, |u i| ≤ 1 := fun i ↦ by
        have h := norm_le_pi_norm u i
        rw [hu_norm, Real.norm_eq_abs] at h
        exact h
      have hQ_u : x_min ⬝ᵥ (Q *ᵥ x_min) ≤ u ⬝ᵥ (Q *ᵥ u) := hx_min_le hu_sph
      have hdiff_u : |(u ⬝ᵥ (Y *ᵥ u)) - (u ⬝ᵥ (Q *ᵥ u))| ≤ δ * (cardR * cardR) := by
        have hrew : (u ⬝ᵥ (Y *ᵥ u)) - (u ⬝ᵥ (Q *ᵥ u)) =
            ∑ i : ι, ∑ j : ι, u i * (Y i j - Q i j) * u j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hrew]
        calc |∑ i : ι, ∑ j : ι, u i * (Y i j - Q i j) * u j|
            ≤ ∑ i : ι, |∑ j : ι, u i * (Y i j - Q i j) * u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : ι, ∑ j : ι, |u i * (Y i j - Q i j) * u j| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : ι, ∑ _j : ι, δ := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              have h1 : |u i| * |Y i j - Q i j| ≤ 1 * δ :=
                mul_le_mul (hu_coord i) (hY_close i j).le (abs_nonneg _) zero_le_one
              calc |u i| * |Y i j - Q i j| * |u j| ≤ (1 * δ) * 1 :=
                    mul_le_mul h1 (hu_coord j) (abs_nonneg _) (mul_nonneg zero_le_one hδ_pos.le)
                _ = δ := by ring
          _ = δ * (cardR * cardR) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardR]
              ring
      have hhalf : δ * (cardR * cardR) = (x_min ⬝ᵥ (Q *ᵥ x_min)) / 2 := by
        dsimp [δ]
        field_simp [hcard_pos.ne']
      have hu_pos : 0 < u ⬝ᵥ (Y *ᵥ u) := by
        have hlo := (abs_le.mp hdiff_u).1
        linarith
      have hx_eq : x = ‖x‖ • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [hx_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_pos hnorm_pos (mul_pos hnorm_pos hu_pos)
    obtain ⟨δ, hδ_pos, hopen⟩ := hQ_eig
    let f (ε : ℝ) : Matrix ι ι ℝ := Matrix.steinLinearMap ((γ⁻¹ : ℝ) • (H + ε • J)) X
    have hf0 : f 0 = Q := by
      dsimp [f]
      simpa [M₀] using hstein
    have hf_cont : Continuous f := by
      dsimp [f, Matrix.steinLinearMap_def]
      fun_prop
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i j : ι, |f ε i j - Q i j| < δ := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      intro j
      have hij : Continuous (fun ε : ℝ ↦ f ε i j) := by
        have hc : Continuous (fun M : Matrix ι ι ℝ ↦ M i j) := by fun_prop
        exact hc.comp hf_cont
      have ht := Metric.tendsto_nhds.mp (hij.tendsto 0) δ hδ_pos
      filter_upwards [ht] with ε hε
      rwa [hf0, Real.dist_eq] at hε
    have hev_pos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ∀ i j : ι, |f ε i j - Q i j| < δ := by
      filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with ε h1 h2
      exact ⟨Set.mem_Ioi.mp h1, h2⟩
    obtain ⟨ε₀, hε₀_pos, hε₀_close⟩ := hev_pos.exists
    refine ⟨ε₀, hε₀_pos, ?_⟩
    have hf_symm : (f ε₀).IsSymm := Matrix.isSymm_steinLinearMap _ hX.isHermitian.isSymm
    exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨X, f ε₀, hX, hopen (f ε₀) hf_symm hε₀_close, rfl⟩
  obtain ⟨ε, hε_pos, hschur_ε⟩ := hpert
  let M_ε : Matrix ι ι ℝ := (γ⁻¹ : ℝ) • (H + ε • J)
  have hM_ε_pos : ∀ i j : ι, 0 < M_ε i j := by
    intro i j
    dsimp [M_ε, J]
    exact mul_pos (inv_pos.mpr hγ_pos) (add_pos_of_nonneg_of_pos (hH i j) (by simpa using hε_pos))
  obtain ⟨r, hr_pos, v, hv_pos, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hM_ε_pos
  have hr_lt_one : r < 1 := by
    have hρ_lt := (isSchurStable_iff_realSpectralRadius_lt_one M_ε).mp hschur_ε
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let vℂ : ι → ℂ := fun i ↦ v i
    have hvℂ_ne : vℂ ≠ 0 := fun h ↦ (hv_pos i₀).ne' (Complex.ofReal_injective (congrFun h i₀))
    have heigℂ : (M_ε.map Complex.ofRealHom) *ᵥ vℂ = (r : ℂ) • vℂ := by
      ext i
      have hi := congrFun hMv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Pi.smul_apply, smul_eq_mul, vℂ] at hi ⊢
      exact_mod_cast hi
    have hmem : (r : ℂ) ∈ spectrum ℂ (M_ε.map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vℂ, hvℂ_ne, heigℂ⟩
    have hle := le_spectralRadius_complex hmem
    rw [← ofReal_realSpectralRadius_eq] at hle
    have hr_le : r ≤ realSpectralRadius M_ε := by
      have hnorm : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
      exact (ENNReal.ofReal_le_ofReal_iff (realSpectralRadius_nonneg M_ε)).mp (hnorm ▸ hle)
    exact hr_le.trans_lt hρ_lt
  refine ⟨v, hv_pos, fun i ↦ ?_⟩
  have hi := congrFun hMv i
  dsimp only [M_ε] at hi
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  have hJv_pos : 0 < (J *ᵥ v) i := by
    simp only [J, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
    exact Finset.sum_pos (fun j _ ↦ hv_pos j) Finset.univ_nonempty
  have hsum_eq : (H *ᵥ v) i + ε * (J *ᵥ v) i = γ * (r * v i) := by
    have hmul := congrArg (γ * ·) hi
    rw [← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
    exact hmul
  have hr_vi : γ * (r * v i) < γ * v i :=
    mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (hv_pos i) hr_lt_one) hγ_pos
  nlinarith

/-- **Collatz–Wielandt strict upper bound**: if `H` is entrywise nonnegative and
`(H *ᵥ v) i < γ * v i` for some `v > 0` (`0 < γ`), then `realSpectralRadius H < γ`. -/
theorem realSpectralRadius_lt_of_exists_pos_mulVec_lt {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : ∀ i j, 0 ≤ H i j) {γ : ℝ} (hγ : 0 < γ)
    {v : ι → ℝ} (hv_pos : ∀ i, 0 < v i) (hHv : ∀ i, (H *ᵥ v) i < γ * v i) :
    realSpectralRadius H < γ := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · rwa [realSpectralRadius_eq_zero_of_isEmpty]
  · let θ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ (H *ᵥ v) i / v i)
    have hθ_lt : θ < γ :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (div_lt_iff₀ (hv_pos i)).mpr (hHv i)
    have hθ_nn : 0 ≤ θ := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h0 : 0 ≤ (H *ᵥ v) i₀ / v i₀ :=
        div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hH i₀ j) (hv_pos j).le) (hv_pos i₀).le
      exact h0.trans (Finset.le_sup' (fun i : ι ↦ (H *ᵥ v) i / v i) (Finset.mem_univ i₀))
    refine lt_of_le_of_lt ?_ hθ_lt
    rw [realSpectralRadius_def]
    refine ENNReal.toReal_le_of_le_ofReal hθ_nn ?_
    rw [spectralRadius_eq_of_unital, iSup₂_le_iff]
    intro μ hμ
    obtain ⟨w, hw_ne, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : ι ↦ ‖w i‖ / v i) Finset.univ_nonempty
    let M_ratio : ℝ := ‖w i₀‖ / v i₀
    have hM_pos : 0 < M_ratio := by
      by_contra hle
      apply hw_ne
      ext j
      have hj := hi₀_max j (Finset.mem_univ j)
      have hj0 : ‖w j‖ / v j ≤ 0 := hj.trans (not_lt.mp hle)
      have hwj0 : ‖w j‖ ≤ 0 := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hj0 (hv_pos j).le
        rwa [div_mul_cancel₀ _ (hv_pos j).ne'] at hmul
      exact norm_le_zero_iff.mp hwj0
    have hw_le : ∀ j : ι, ‖w j‖ ≤ M_ratio * v j := fun j ↦
      (div_le_iff₀ (hv_pos j)).mp (hi₀_max j (Finset.mem_univ j))
    have hrow : ‖μ‖ * (M_ratio * v i₀) ≤ θ * (M_ratio * v i₀) := by
      have hi := congrFun heig i₀
      have hwi₀ : ‖w i₀‖ = M_ratio * v i₀ := by
        dsimp [M_ratio]
        exact (div_mul_cancel₀ _ (hv_pos i₀).ne').symm
      have h1 : ‖μ‖ * (M_ratio * v i₀) = ‖∑ j : ι, (H i₀ j : ℂ) * w j‖ := by
        rw [← hwi₀, ← norm_mul]
        simpa [Matrix.mulVec, dotProduct] using congrArg norm hi.symm
      rw [h1]
      have hH_le : (H *ᵥ v) i₀ ≤ θ * v i₀ :=
        (div_le_iff₀ (hv_pos i₀)).mp
          (Finset.le_sup' (fun i : ι ↦ (H *ᵥ v) i / v i) (Finset.mem_univ i₀))
      calc ‖∑ j : ι, (H i₀ j : ℂ) * w j‖
          ≤ ∑ j : ι, ‖(H i₀ j : ℂ) * w j‖ := norm_sum_le _ _
        _ = ∑ j : ι, H i₀ j * ‖w j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH i₀ j)]
        _ ≤ ∑ j : ι, H i₀ j * (M_ratio * v j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw_le j) (hH i₀ j)
        _ = M_ratio * (H *ᵥ v) i₀ := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ ≤ M_ratio * (θ * v i₀) := mul_le_mul_of_nonneg_left hH_le hM_pos.le
        _ = θ * (M_ratio * v i₀) := by ring
    have hμ_le : ‖μ‖ ≤ θ := le_of_mul_le_mul_right hrow (mul_pos hM_pos (hv_pos i₀))
    calc (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm
      _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal hμ_le

end RealSpectralRadiusAndNorms

/-! ### 2. Irreducible Row-Stochastic Stationary Consensus Helpers -/

section ConsensusPrelims

/-- An irreducible matrix with a strictly positive diagonal entry has cyclic period `1`. -/
theorem matrixPeriod_eq_one_of_pos_diag' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hdiag : ∃ i : ι, 0 < A i i) :
    Matrix.matrixPeriod A = 1 := by
  obtain ⟨i, hi⟩ := hdiag
  rw [Matrix.matrixPeriod_eq_statePeriod hA i]
  exact Nat.dvd_one.mp (Matrix.statePeriod_dvd_of_pow_pos (k := 1) le_rfl (by simpa using hi))

/-- Unique strictly positive stationary distribution of an irreducible row-stochastic matrix. -/
theorem existsUnique_stationaryVec_of_isIrreducible_rowStochastic' {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ ι) (hirr : A.IsIrreducible) :
    ∃! π : ι → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A = π := by
  obtain ⟨s, _, v₀, hv₀, hv₀A⟩ := hirr.transpose.exists_mulVec_eq_smul
  rw [Matrix.mulVec_transpose] at hv₀A
  have hv₀_sum : 0 < ∑ i, v₀ i := Finset.sum_pos (fun i _ ↦ hv₀ i) Finset.univ_nonempty
  have hs_eq : s = 1 := by
    have hpair : s * (v₀ ⬝ᵥ 1) = v₀ ⬝ᵥ 1 := calc
      s * (v₀ ⬝ᵥ 1) = (s • v₀) ⬝ᵥ 1 := by rw [smul_dotProduct, smul_eq_mul]
      _ = (v₀ ᵥ* A) ⬝ᵥ 1 := by rw [hv₀A]
      _ = v₀ ⬝ᵥ (A *ᵥ 1) := (Matrix.dotProduct_mulVec v₀ A 1).symm
      _ = v₀ ⬝ᵥ 1 := by rw [Matrix.one_vecMul_of_mem_rowStochastic hA]
    have hdot : v₀ ⬝ᵥ 1 = ∑ i, v₀ i := by simp [dotProduct]
    rw [hdot] at hpair
    exact mul_right_cancel₀ hv₀_sum.ne' (by linarith)
  rw [hs_eq, one_smul] at hv₀A
  let π : ι → ℝ := (∑ i, v₀ i)⁻¹ • v₀
  have hπ_pos : ∀ i, 0 < π i := fun i ↦ mul_pos (inv_pos.mpr hv₀_sum) (hv₀ i)
  have hπ_sum : ∑ i, π i = 1 := by
    simp only [π, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hv₀_sum.ne'
  refine ⟨π, ⟨hπ_pos, hπ_sum, by rw [Matrix.smul_vecMul, hv₀A]⟩,
    fun π' ⟨_, hπ'_sum, hπ'A⟩ ↦ ?_⟩
  have hTπ : Aᵀ *ᵥ π = (1 : ℝ) • π := by
    rw [Matrix.mulVec_transpose, one_smul, Matrix.smul_vecMul, hv₀A]
  have hTπ' : Aᵀ *ᵥ π' = (1 : ℝ) • π' := by
    rwa [Matrix.mulVec_transpose, one_smul]
  obtain ⟨c, hc⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul hπ_pos hTπ hTπ'
  have hc_eq : c = 1 := by
    have hs : ∑ k, π' k = c := by
      simp [hc, ← Finset.mul_sum, hπ_sum]
    linarith
  rw [hc, hc_eq, one_smul]

/-- Power convergence `A ^ t → vecMulVec 1 π` for an irreducible row-stochastic matrix of
period 1. -/
theorem tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one' {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ ι) (hirr : A.IsIrreducible)
    (hper : Matrix.matrixPeriod A = 1) {π : ι → ℝ} (hπ_pos : ∀ i, 0 < π i)
    (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π) :
    Tendsto (fun t : ℕ ↦ A ^ t) atTop (𝓝 (Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π)) := by
  have hu_pos : ∀ _ : ι, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hAu : A *ᵥ (fun _ : ι ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : ι ↦ (1 : ℝ)) := by
    have h1 := Matrix.one_vecMul_of_mem_rowStochastic hA
    exact h1.trans (one_smul ℝ (1 : ι → ℝ)).symm
  have hvA : π ᵥ* A = (1 : ℝ) • π := by simpa using hπA
  have hvu : π ⬝ᵥ (fun _ : ι ↦ (1 : ℝ)) = 1 := by simpa [dotProduct] using hπ_sum
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  obtain ⟨q₀, _, hq₀⟩ := hirr.hasAccess i j
  have hcyc := Matrix.tendsto_pow_cyclic_of_isIrreducible hirr zero_lt_one hu_pos hπ_pos
    hAu hvA hvu i j 0 ⟨q₀, by simpa [hper] using hq₀⟩
  simpa [hper, Matrix.vecMulVec_apply] using hcyc

end ConsensusPrelims

/-! ### 3. Digraph Zero/Nonzero Patterns, Root Clustering, and Observability Helpers -/

section DigraphAndObservabilityPrelims

/-- Zero/non-zero pattern equivalence class of a square matrix `A : Matrix V V R`. -/
def samePattern {V R : Type*} [Zero R] (A : Matrix V V R) : Set (Matrix V V R) :=
  {B | ∀ i j, B i j ≠ 0 ↔ A i j ≠ 0}

/-- Membership characterization for `samePattern`. -/
@[simp]
theorem mem_samePattern_iff {V R : Type*} [Zero R] {A B : Matrix V V R} :
    B ∈ samePattern A ↔ ∀ i j, B i j ≠ 0 ↔ A i j ≠ 0 :=
  Iff.rfl

/-- Influence digraph `G(A)` with directed arc `j → i` iff `A i j ≠ 0`. -/
def influenceDigraph {V R : Type*} [Zero R] (A : Matrix V V R) : Digraph V where
  Adj j i := A i j ≠ 0

/-- Adjacency characterization for `influenceDigraph`. -/
@[simp]
theorem influenceDigraph_adj {V R : Type*} [Zero R] (A : Matrix V V R) (j i : V) :
    (influenceDigraph A).Adj j i ↔ A i j ≠ 0 :=
  Iff.rfl

/-- Structured matrix family `Q(D; R) = {A | ∀ i j, A i j ≠ 0 ↔ D.Adj j i}`. -/
def structuredMatrices {V : Type*} (D : Digraph V) (R : Type*) [Zero R] : Set (Matrix V V R) :=
  {A | ∀ i j, A i j ≠ 0 ↔ D.Adj j i}

/-- Membership characterization for `structuredMatrices`. -/
@[simp]
theorem mem_structuredMatrices_iff {V : Type*} (D : Digraph V) {R : Type*} [Zero R]
    {A : Matrix V V R} :
    A ∈ structuredMatrices D R ↔ ∀ i j, A i j ≠ 0 ↔ D.Adj j i :=
  Iff.rfl

/-- `samePattern A` coincides with `structuredMatrices (influenceDigraph A) R`. -/
theorem samePattern_eq_structuredMatrices_influenceDigraph {V R : Type*} [Zero R]
    (A : Matrix V V R) : samePattern A = structuredMatrices (influenceDigraph A) R :=
  rfl

/-- Characteristic-polynomial coefficient continuity along convergent matrix families. -/
theorem tendsto_charpoly_coeff' {α ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝕂] [TopologicalSpace 𝕂] [IsTopologicalRing 𝕂]
    {l : Filter α} {B : α → Matrix ι ι 𝕂} {L : Matrix ι ι 𝕂}
    (hBL : Tendsto B l (𝓝 L)) (k : ℕ) :
    Tendsto (fun i ↦ (B i).charpoly.coeff k) l (𝓝 (L.charpoly.coeff k)) :=
  (Matrix.continuous_charpoly_coeff k).continuousAt.tendsto.comp hBL

/-- Root-multiplicity preservation in disjoint open balls around the roots of a monic limit
polynomial over `ℂ` (`TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic`). -/
theorem eventually_countP_roots_mem_ball_eq {α : Type*} {l : Filter α}
    {P : α → ℂ[X]} {Q : ℂ[X]} {d : ℕ}
    (hP_mon : ∀ i, (P i).Monic) (hQ_mon : Q.Monic)
    (hP_deg : ∀ i, (P i).natDegree = d) (hQ_deg : Q.natDegree = d)
    (hcoeff : ∀ k : ℕ, Tendsto (fun i ↦ (P i).coeff k) l (𝓝 (Q.coeff k)))
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ ν₁ ∈ Q.roots, ∀ ν₂ ∈ Q.roots, ν₁ ≠ ν₂ → 2 * r ≤ ‖ν₁ - ν₂‖)
    (ν : ℂ) (hν : ν ∈ Q.roots) [DecidablePred (· ∈ Metric.ball ν r)] :
    ∀ᶠ i in l, Multiset.countP (· ∈ Metric.ball ν r) (P i).roots = Q.roots.count ν := by
  obtain ⟨δ, hδ, hball⟩ := hQ_mon.exists_countP_roots_mem_ball_eq_rootMultiplicity hr hsep
  have hev_coeff : ∀ᶠ i in l, ∀ k < Q.natDegree, ‖(P i).coeff k - Q.coeff k‖ < δ := by
    have hrange : ∀ᶠ i in l, ∀ k ∈ Finset.range d, ‖(P i).coeff k - Q.coeff k‖ < δ := by
      refine (eventually_all_finset (Finset.range d)).mpr fun k _ ↦ ?_
      filter_upwards [Metric.tendsto_nhds.mp (hcoeff k) δ hδ] with i hi
      simpa [dist_eq_norm] using hi
    filter_upwards [hrange] with i hi k hk
    exact hi k (Finset.mem_range.mpr (hQ_deg ▸ hk))
  filter_upwards [hev_coeff] with i hi
  have hdeg_eq : (P i).natDegree = Q.natDegree := (hP_deg i).trans hQ_deg.symm
  have h1 := (hball (P i) (hP_mon i) hdeg_eq hi).1 ν hν
  rw [Polynomial.count_roots]
  convert h1

/-- Finite-horizon Kalman observability matrix stacking `G * M ^ t` for `t : Fin (card ι)`. -/
def kalmanObsMatrix {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (G : Matrix κ ι R) :
    Matrix (Fin (Fintype.card ι) × κ) ι R :=
  Matrix.of fun p j ↦ (G * M ^ p.1.val) p.2 j

/-- Entrywise evaluation of `kalmanObsMatrix`. -/
@[simp]
theorem kalmanObsMatrix_apply {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (G : Matrix κ ι R) (p : Fin (Fintype.card ι) × κ) (j : ι) :
    kalmanObsMatrix M G p j = (G * M ^ p.1.val) p.2 j :=
  rfl

/-- Over a field, `kalmanObsMatrix M G` has injective `mulVec` iff `(M, G)` is observable. -/
theorem mulVec_kalmanObsMatrix_injective_iff_isObservable {ι κ K : Type*}
    [Fintype ι] [DecidableEq ι] [Field K]
    (M : Matrix ι ι K) (G : Matrix κ ι K) :
    Function.Injective (kalmanObsMatrix M G).mulVec ↔ Matrix.IsObservable M G := by
  rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]
  constructor
  · intro hinj x hx
    refine hinj ?_
    rw [Matrix.mulVec_zero]
    ext ⟨t, r⟩
    have ht := (Matrix.mem_unobservableSubmoduleUpTo_iff.mp hx) t.val t.isLt
    simpa [kalmanObsMatrix, Matrix.mulVec, dotProduct] using congrFun ht r
  · intro hbot x₁ x₂ heq
    have hmem : x₁ - x₂ ∈ Matrix.unobservableSubmoduleUpTo M G (Fintype.card ι) := by
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
      intro k hk
      ext r
      have hsub : (kalmanObsMatrix M G *ᵥ (x₁ - x₂)) (⟨k, hk⟩, r) = 0 := by
        rw [Matrix.mulVec_sub, heq, sub_self, Pi.zero_apply]
      simpa [kalmanObsMatrix, Matrix.mulVec, dotProduct] using hsub
    exact sub_eq_zero.mp (hbot (x₁ - x₂) hmem)

/-- **One-step delayed output-injection stabilization**: if `(M, G)` is observable over `ℝ`,
there exists a gain `L : Matrix α β ℝ` such that `(M - L * G * M).IsSchurStable`. -/
theorem exists_gain_mul_isSchurStable_of_isObservable {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    {M : Matrix α α ℝ} {G : Matrix β α ℝ} (hobs : Matrix.IsObservable M G) :
    ∃ L : Matrix α β ℝ, (M - L * G * M).IsSchurStable := by
  classical
  rcases isEmpty_or_nonempty α with _ | _
  · exact ⟨0, Matrix.isSchurStable_of_isEmpty _⟩
  · have hctrl : Matrix.IsControllable Mᵀ Gᵀ :=
      Matrix.isObservable_iff_isControllable_transpose.mp hobs
    let A : Matrix α α ℝ := Mᵀ
    let B : Matrix α β ℝ := Gᵀ
    let B' : Matrix α β ℝ := A * B
    let d : ℕ := Fintype.card α
    have hd_pos : 1 ≤ d := Nat.succ_le_of_lt Fintype.card_pos
    let W : Matrix α α ℝ := Matrix.controllabilityGramian A B d
    have hW : W.PosDef := Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hctrl
    let Q₁ : Matrix α α ℝ := 1
    let R₁ : Matrix β β ℝ := 1
    have hQ₁ : Q₁.PosSemidef := Matrix.PosDef.one.posSemidef
    have hR₁ : R₁.PosDef := Matrix.PosDef.one
    let F : ℕ → Matrix β α ℝ := fun j ↦
      if j < d then -(Bᵀ * (Aᵀ ^ (d - 1 - j)) * W⁻¹ * (A ^ (d - 1))) else 0
    let G_seq : ℕ → Matrix α α ℝ := fun j ↦ Nat.rec 1 (fun i Gi ↦ A * Gi + B' * F i) j
    let M₀ : Matrix α α ℝ := ∑ j ∈ Finset.range d, ((G_seq j)ᵀ * G_seq j + (F j)ᵀ * F j)
    have hM₀_psd : M₀.PosSemidef := Matrix.posSemidef_sum (Finset.range d) fun j _ ↦ by
      have h1 : ((G_seq j)ᵀ * G_seq j).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (G_seq j)
      have h2 : ((F j)ᵀ * F j).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (F j)
      exact h1.add h2
    let uSteer : (α → ℝ) → ℕ → β → ℝ := fun x₀ ↦
      Matrix.gramianSteeringControl A B d
        (W⁻¹ *ᵥ (-((A ^ (d - 1)) *ᵥ x₀) - (A ^ d) *ᵥ (0 : α → ℝ)))
    have huF : ∀ (x₀ : α → ℝ) (j : ℕ), uSteer x₀ j = F j *ᵥ x₀ := fun x₀ j ↦ by
      by_cases hj : j < d
      · simp only [uSteer, F, hj, ↓reduceIte, Matrix.gramianSteeringControl_of_lt A B d _ hj,
          Matrix.mulVec_zero, sub_zero, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      · simp only [uSteer, F, hj, ↓reduceIte,
          Matrix.gramianSteeringControl_of_le A B d _ (Nat.le_of_not_lt hj), Matrix.zero_mulVec]
    have hxG : ∀ (x₀ : α → ℝ) (j : ℕ),
        Matrix.controlTrajectory A B' x₀ (uSteer x₀) j = G_seq j *ᵥ x₀ := by
      intro x₀ j
      induction j with
      | zero => simp [G_seq]
      | succ j ih =>
        change Matrix.controlTrajectory A B' x₀ (uSteer x₀) (j + 1) =
          (A * G_seq j + B' * F j) *ᵥ x₀
        rw [Matrix.controlTrajectory_succ, ih, huF x₀ j, Matrix.add_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have htraj_rel : ∀ (x₀ : α → ℝ) (u : ℕ → β → ℝ) (k : ℕ),
        Matrix.controlTrajectory A B' x₀ u k =
          (A ^ k) *ᵥ x₀ + A *ᵥ Matrix.controlTrajectory A B 0 u k := by
      intro x₀ u k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Matrix.controlTrajectory_succ A B' x₀ u k, ih,
          Matrix.controlTrajectory_succ A B 0 u k, Matrix.mulVec_add, Matrix.mulVec_add]
        dsimp [B']
        rw [Matrix.mulVec_mulVec x₀ A (A ^ k), ← pow_succ',
          ← Matrix.mulVec_mulVec (u k) A B, add_assoc]
    have hx_after_d : ∀ (x₀ : α → ℝ) (j : ℕ), d ≤ j →
        Matrix.controlTrajectory A B' x₀ (uSteer x₀) j = 0 := fun x₀ j hj ↦ by
      rw [htraj_rel x₀ (uSteer x₀) j]
      have hη : W *ᵥ (W⁻¹ *ᵥ (-((A ^ (d - 1)) *ᵥ x₀) - (A ^ d) *ᵥ (0 : α → ℝ))) =
          -((A ^ (d - 1)) *ᵥ x₀) - (A ^ d) *ᵥ (0 : α → ℝ) := by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit),
          Matrix.one_mulVec]
      rw [Matrix.controlTrajectory_gramianSteeringControl_eq_pow_mulVec_of_le hη hj,
        Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hexp : 1 + (j - d) + (d - 1) = j := by omega
      have hpow_eq : A * A ^ (j - d) * A ^ (d - 1) = A ^ j := by
        calc A * A ^ (j - d) * A ^ (d - 1)
            = A ^ 1 * A ^ (j - d) * A ^ (d - 1) := by rw [pow_one]
          _ = A ^ (1 + (j - d) + (d - 1)) := by rw [← pow_add, ← pow_add]
          _ = A ^ j := by rw [hexp]
      rw [hpow_eq, add_neg_cancel]
    have hbdd : ∀ k : ℕ, (M₀ - Matrix.riccatiIter A B' Q₁ R₁ 0 k).PosSemidef := fun k ↦ by
      have hPk_symm : (Matrix.riccatiIter A B' Q₁ R₁ 0 k).IsSymm :=
        (Matrix.posSemidef_riccatiIter A B' hQ₁ hR₁ Matrix.PosSemidef.zero k).isHermitian.isSymm
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr (hM₀_psd.isHermitian.isSymm.sub hPk_symm)) fun x₀ ↦ ?_
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
      have hopt := Matrix.lqrFiniteCost_lqrOptimalControl_le A B' hQ₁ hR₁ Matrix.PosSemidef.zero
        k x₀ (uSteer x₀)
      rw [Matrix.lqrFiniteCost_lqrOptimalControl A B' hQ₁ hR₁ Matrix.PosSemidef.zero k x₀] at hopt
      refine hopt.trans ?_
      rw [Matrix.lqrFiniteCost_def, Matrix.zero_mulVec, dotProduct_zero, add_zero]
      have hM₀_quad : x₀ ⬝ᵥ (M₀ *ᵥ x₀) =
          ∑ j ∈ Finset.range d,
            ((G_seq j *ᵥ x₀) ⬝ᵥ (G_seq j *ᵥ x₀) + (F j *ᵥ x₀) ⬝ᵥ (F j *ᵥ x₀)) := by
        simp only [M₀, Matrix.sum_mulVec, dotProduct_sum, Matrix.add_mulVec, dotProduct_add,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hM₀_quad]
      let stage (j : ℕ) : ℝ :=
        Matrix.controlTrajectory A B' x₀ (uSteer x₀) j ⬝ᵥ
            (Q₁ *ᵥ Matrix.controlTrajectory A B' x₀ (uSteer x₀) j) +
          uSteer x₀ j ⬝ᵥ (R₁ *ᵥ uSteer x₀ j)
      have hstage_eq : ∀ j : ℕ,
          stage j = (G_seq j *ᵥ x₀) ⬝ᵥ (G_seq j *ᵥ x₀) + (F j *ᵥ x₀) ⬝ᵥ (F j *ᵥ x₀) := by
        intro j
        simp only [stage, Q₁, R₁, Matrix.one_mulVec, hxG x₀ j, huF x₀ j]
      have hstage_zero : ∀ j : ℕ, d ≤ j → stage j = 0 := fun j hj ↦ by
        simp only [stage, Q₁, R₁, Matrix.one_mulVec, hx_after_d x₀ j hj, uSteer,
          Matrix.gramianSteeringControl_of_le A B d _ hj, zero_dotProduct, add_zero]
      have hstage_nn : ∀ j : ℕ, 0 ≤ stage j := fun j ↦ by
        rw [hstage_eq j]
        exact add_nonneg (dotProduct_self_star_nonneg _) (dotProduct_self_star_nonneg _)
      simp_rw [← hstage_eq]
      by_cases hkd : k ≤ d
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkd)
          fun j _ _ ↦ hstage_nn j
      · refine le_of_eq (Finset.sum_subset (Finset.range_mono (Nat.le_of_not_ge hkd)) ?_).symm
        intro j _ hjd
        exact hstage_zero j (Nat.le_of_not_lt fun hlt ↦ hjd (Finset.mem_range.mpr hlt))
    have hstab_AB' : Matrix.IsStabilizable A B' := by
      rw [Matrix.isStabilizable_iff]
      have hmono := Matrix.posSemidef_riccatiIter_succ_sub A B' hQ₁ hR₁
      let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B' Q₁ R₁ 0)
      have hP₁ : Matrix.riccatiIter A B' Q₁ R₁ 0 1 = 1 := by
        rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero, Matrix.riccatiStep_def]
        simp [Q₁]
      have hPstar_sub_one : (Pstar - 1).PosSemidef := by
        have hsub1 := Matrix.posSemidef_loewnerLim_sub hmono hbdd 1
        rwa [hP₁] at hsub1
      have hPstar_pos : Pstar.PosDef :=
        Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one hPstar_sub_one
      have hlim : Tendsto (Matrix.riccatiIter A B' Q₁ R₁ 0) atTop (𝓝 Pstar) :=
        Matrix.tendsto_loewnerLim hmono hbdd
      have hSinv : ContinuousAt (fun P ↦ (Matrix.lqrControlHessian B' R₁ P)⁻¹) Pstar := by
        simp only [Matrix.lqrControlHessian_def]
        exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
          continuous_const)).continuousAt.matrix_inv
            (Matrix.posDef_lqrControlHessian B' hR₁ hPstar_pos.posSemidef).det_pos.ne'
      have hg : Continuous fun p : Matrix α α ℝ × Matrix β β ℝ ↦
          Q₁ + Aᵀ * p.1 * A - Aᵀ * p.1 * B' * p.2 * (B'ᵀ * p.1 * A) :=
        (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
          continuous_const)).sub
          ((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_mul
            continuous_snd).matrix_mul ((continuous_const.matrix_mul continuous_fst).matrix_mul
              continuous_const))
      have hlim_step : Tendsto (fun k ↦ Matrix.riccatiStep A B' Q₁ R₁
          (Matrix.riccatiIter A B' Q₁ R₁ 0 k)) atTop
          (𝓝 (Matrix.riccatiStep A B' Q₁ R₁ Pstar)) := by
        simpa only [Function.comp_def, Matrix.riccatiStep_def] using
          (hg.tendsto (Pstar, (Matrix.lqrControlHessian B' R₁ Pstar)⁻¹)).comp
            (hlim.prodMk_nhds (hSinv.tendsto.comp hlim))
      have hdare : Matrix.riccatiStep A B' Q₁ R₁ Pstar = Pstar :=
        tendsto_nhds_unique hlim_step (hlim.comp (tendsto_add_atTop_nat 1))
      let Kstar := Matrix.lqrGain A B' R₁ Pstar
      have hstein := Matrix.steinLinearMap_of_dare hQ₁ hR₁ hPstar_pos.posSemidef hdare
      have hRHS_pos : (Q₁ + Kstarᵀ * R₁ * Kstar).PosDef :=
        Matrix.PosDef.one.add_posSemidef (by
          rw [Matrix.mul_one]
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_conjTranspose_mul_self Kstar)
      exact ⟨Kstar, Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
        ⟨Pstar, Q₁ + Kstarᵀ * R₁ * Kstar, hPstar_pos, hRHS_pos, hstein⟩⟩
    obtain ⟨Kstar, hstab_T⟩ := Matrix.isStabilizable_iff.mp hstab_AB'
    refine ⟨Kstarᵀ, ?_⟩
    have htr : (A - B' * Kstar)ᵀ = M - Kstarᵀ * G * M := by
      dsimp [A, B', B]
      rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    rw [← htr]
    exact hstab_T.transpose

end DigraphAndObservabilityPrelims

end Papers.arxiv_2104_00394
