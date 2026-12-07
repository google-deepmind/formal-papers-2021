module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2103_15154.SelfInterference
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Algorithm 2 Fixed-`ζ` Convergence and Large-`ζ` Residual Bounds (Eq. (34))

Formalizes the fixed-penalty convergence and large-`ζ` update collapse of Algorithm 2:
1. fixed-`ζ` alternating update sequence (`alg2Pair`, `alg2Phi`, `alg2PhiPrime`), two-step
   monotonic descent chain (`alg2FixedZeta_step_chain`, Eq. (34)), and convergence via
   `tendsto_atTop_ciInf` (`alg2FixedZeta_tendsto_ciInf`);
2. consensus residuals (`siPhiConsensusResidual`, `siPhiPrimeConsensusResidual`), variational
   and quantitative `O(1/ζ^2)` residual bounds, and large-`ζ` collapse
   (`tendsto_siPhiUpdate_atTop`, `tendsto_siPhiPrimeUpdate_atTop`).

## Main declarations

* `alg2Pair`, `alg2Phi`, `alg2PhiPrime`, `alg2Phi_zero`, `alg2PhiPrime_zero`, `alg2Phi_succ`,
  `alg2PhiPrime_succ`
* `alg2FixedZeta_step_chain`, `alg2FixedZeta_antitone`, `alg2FixedZeta_tendsto_ciInf`
* `siPhiConsensusResidual`, `siPhiPrimeConsensusResidual`,
  `penalty_mul_vecNormSq_siPhiUpdate_le_cost`, `sq_penalty_mul_vecNormSq_siPhiUpdate_le`,
  `sq_penalty_mul_vecNormSq_siPhiPrimeUpdate_le`, `tendsto_siPhiUpdate_atTop`,
  `tendsto_siPhiPrimeUpdate_atTop`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section VI-A: Algorithm 2 fixed-`ζ` descent chain Eq. (34) and large-`ζ`
  asymptotics via Eqs. (30)-(31).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter
open scoped Topology ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-- Alternating update sequence `(φ^t, (φ')^t)` for Algorithm 2 at a fixed penalty `ζ`. -/
def alg2Pair (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    ℕ → (Fin sys.N → ℂ) × (Fin sys.N → ℂ)
  | 0 => (φ₀, φ'₀)
  | t + 1 =>
    let p := alg2Pair sys H ψOpt ζ φ₀ φ'₀ t
    let φNext := siPhiUpdate sys H ψOpt ζ p.2
    (φNext, siPhiPrimeUpdate sys H ψOpt ζ φNext)

/-- Primal sequence `φ^t` of Algorithm 2 at fixed penalty `ζ`. -/
def alg2Phi (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ₀ φ'₀ : Fin sys.N → ℂ) (t : ℕ) : Fin sys.N → ℂ :=
  (alg2Pair sys H ψOpt ζ φ₀ φ'₀ t).1

/-- Auxiliary splitting sequence `(φ')^t` of Algorithm 2 at fixed penalty `ζ`. -/
def alg2PhiPrime (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ₀ φ'₀ : Fin sys.N → ℂ) (t : ℕ) : Fin sys.N → ℂ :=
  (alg2Pair sys H ψOpt ζ φ₀ φ'₀ t).2

@[simp] lemma alg2Phi_zero (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    alg2Phi sys H ψOpt ζ φ₀ φ'₀ 0 = φ₀ := by
  unfold alg2Phi alg2Pair
  rfl

@[simp] lemma alg2PhiPrime_zero (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ 0 = φ'₀ := by
  unfold alg2PhiPrime alg2Pair
  rfl

lemma alg2Phi_succ (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ₀ φ'₀ : Fin sys.N → ℂ) (t : ℕ) :
    alg2Phi sys H ψOpt ζ φ₀ φ'₀ (t + 1) =
      siPhiUpdate sys H ψOpt ζ (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t) := by
  unfold alg2Phi alg2Pair
  rfl

lemma alg2PhiPrime_succ (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ₀ φ'₀ : Fin sys.N → ℂ) (t : ℕ) :
    alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ (t + 1) =
      siPhiPrimeUpdate sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ (t + 1)) := by
  unfold alg2PhiPrime alg2Pair alg2Phi
  rfl

/-- Two-step monotonic descent chain `q(φ^{t+1}, (φ')^{t+1}) ≤ q(φ^{t+1}, (φ')^t) ≤ q(φ^t, (φ')^t)`
for fixed `0 < ζ`. -/
theorem alg2FixedZeta_step_chain (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ₀ φ'₀ : Fin sys.N → ℂ) (t : ℕ) :
    siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ (t + 1))
        (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ (t + 1)) ≤
      siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ (t + 1))
        (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t) ∧
    siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ (t + 1))
        (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t) ≤
      siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ t)
        (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t) := by
  refine ⟨?_, ?_⟩
  · rw [alg2PhiPrime_succ]
    exact siPhiPrimeUpdate_isMin sys H ψOpt hζ _ _
  · rw [alg2Phi_succ]
    exact siPhiUpdate_isMin sys H ψOpt hζ _ _

/-- Monotone non-increase of `t ↦ q(ζ, φ^t, (φ')^t)` for fixed `0 < ζ`. -/
theorem alg2FixedZeta_antitone (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    Antitone (fun t ↦ siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ t)
      (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rcases alg2FixedZeta_step_chain sys H ψOpt hζ φ₀ φ'₀ t with ⟨ha, hb⟩
  exact ha.trans hb

/-- **Algorithm 2 fixed-`ζ` convergence**: for any `0 < ζ`, the sequence
`t ↦ q(ζ, φ^t, (φ')^t)` is monotonically non-increasing, bounded below by `0`, and converges to its
infimum `⨅ t, q(ζ, φ^t, (φ')^t) ≥ 0`. -/
theorem alg2FixedZeta_tendsto_ciInf (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ) (φ₀ φ'₀ : Fin sys.N → ℂ) :
    Tendsto (fun t ↦ siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ t)
        (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t))
      atTop (𝓝 (⨅ t, siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ t)
        (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t))) ∧
      0 ≤ ⨅ t, siPenalizedCostQ sys H ψOpt ζ (alg2Phi sys H ψOpt ζ φ₀ φ'₀ t)
        (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t) := by
  have hbdd : BddBelow (Set.range fun t ↦ siPenalizedCostQ sys H ψOpt ζ
      (alg2Phi sys H ψOpt ζ φ₀ φ'₀ t) (alg2PhiPrime sys H ψOpt ζ φ₀ φ'₀ t)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact siPenalizedCostQ_nonneg sys H ψOpt hζ.le _ _⟩
  exact ⟨tendsto_atTop_ciInf (alg2FixedZeta_antitone sys H ψOpt hζ φ₀ φ'₀) hbdd,
    le_ciInf fun t ↦ siPenalizedCostQ_nonneg sys H ψOpt hζ.le _ _⟩

private lemma norm_star_dotProduct_sq_le_vecNormSq {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  have h2 : (∑ i, ‖u i‖ * ‖v i‖) ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  have h1sq : ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ * ‖v i‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (star u ⬝ᵥ v)]) h1
  simpa only [vecNormSq_apply] using h1sq.trans h2

private lemma gram_avg_posSemidef_conv {K N : ℕ} (M : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    ((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k).PosSemidef := by
  have hsum : (∑ k : Fin K, (M k)ᴴ * M k).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_conjTranspose_mul_self (M k)
  have hsmul : ((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k) =
      (1 / (K : ℝ)) • ∑ k : Fin K, (M k)ᴴ * M k := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact hsum.smul (div_nonneg zero_le_one (Nat.cast_nonneg K))

private lemma psd_add_smul_one_vecNormSq_bound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) {ζ : ℝ} (hζ : 0 < ζ) {d r : Fin N → ℂ}
    (heq : (A + (ζ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ d = r) :
    ζ ^ 2 * vecNormSq d ≤ vecNormSq r := by
  have hre : (star d ⬝ᵥ (A *ᵥ d)).re + ζ * vecNormSq d = (star d ⬝ᵥ r).re := by
    have hmul : star d ⬝ᵥ ((A + (ζ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ d) =
        star d ⬝ᵥ r := by
      rw [heq]
    have hre0 := congrArg Complex.re hmul
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← vecNormSq_eq_re_dotProduct] at hre0
    exact hre0
  have hpsd : 0 ≤ (star d ⬝ᵥ (A *ᵥ d)).re :=
    (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg d)).1
  have hle_norm : ζ * vecNormSq d ≤ ‖star d ⬝ᵥ r‖ := by
    have h1 : ζ * vecNormSq d ≤ (star d ⬝ᵥ r).re := by linarith
    exact h1.trans (Complex.re_le_norm _)
  have hsq : (ζ * vecNormSq d) ^ 2 ≤ vecNormSq d * vecNormSq r := by
    have hnonneg : 0 ≤ ζ * vecNormSq d := mul_nonneg hζ.le (vecNormSq_nonneg d)
    have hsq1 : (ζ * vecNormSq d) ^ 2 ≤ ‖star d ⬝ᵥ r‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (star d ⬝ᵥ r)]) hle_norm
    exact hsq1.trans (norm_star_dotProduct_sq_le_vecNormSq d r)
  rcases eq_or_lt_of_le (vecNormSq_nonneg d) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact vecNormSq_nonneg r
  · have hmul : (ζ ^ 2 * vecNormSq d) * vecNormSq d ≤ vecNormSq r * vecNormSq d := by
      nlinarith
    exact (mul_le_mul_iff_left₀ hpos).mp hmul

/-- Residual vector for the `φ`-update at `φ'`:
`(1/K) ∑_k B_kᴴ (ψ^{opt} - B_k φ')`. -/
def siPhiConsensusResidual (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ' : Fin sys.N → ℂ) : Fin sys.N → ℂ :=
  (1 / (sys.K : ℂ)) •
    ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ *ᵥ (ψOpt - siMatB sys H φ' k *ᵥ φ')

lemma siPhiConsensusResidual_def (sys : ActiveRISSystem) :
    siPhiConsensusResidual sys = fun H ψOpt φ' ↦
      (1 / (sys.K : ℂ)) •
        ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ *ᵥ (ψOpt - siMatB sys H φ' k *ᵥ φ') := by rfl

@[simp] lemma siPhiConsensusResidual_apply (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt φ' : Fin sys.N → ℂ) :
    siPhiConsensusResidual sys H ψOpt φ' =
      (1 / (sys.K : ℂ)) •
        ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ *ᵥ (ψOpt - siMatB sys H φ' k *ᵥ φ') := by rfl

/-- Residual vector for the `φ'`-update at `φ`:
`(1/K) ∑_k D_kᴴ (ψ^{opt} - φ - D_k φ)`. -/
def siPhiPrimeConsensusResidual (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ : Fin sys.N → ℂ) : Fin sys.N → ℂ :=
  (1 / (sys.K : ℂ)) •
    ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ - siMatD sys H φ k *ᵥ φ)

lemma siPhiPrimeConsensusResidual_def (sys : ActiveRISSystem) :
    siPhiPrimeConsensusResidual sys = fun H ψOpt φ ↦
      (1 / (sys.K : ℂ)) •
        ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ - siMatD sys H φ k *ᵥ φ) := by rfl

@[simp] lemma siPhiPrimeConsensusResidual_apply (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt φ : Fin sys.N → ℂ) :
    siPhiPrimeConsensusResidual sys H ψOpt φ =
      (1 / (sys.K : ℂ)) •
        ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ - siMatD sys H φ k *ᵥ φ) := by rfl

/-- Variational penalty bound on the `φ`-update: `ζ ‖φ' - φ_new‖^2 ≤ f(φ')` for any `0 < ζ`. -/
theorem penalty_mul_vecNormSq_siPhiUpdate_le_cost (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ)
    (φ' : Fin sys.N → ℂ) :
    ζ * vecNormSq (φ' - siPhiUpdate sys H ψOpt ζ φ') ≤ siCostF sys H ψOpt φ' := by
  have hmin := siPhiUpdate_isMin sys H ψOpt hζ φ' φ'
  rw [siPenalizedCostQ_apply, siPenalizedCostQ_diag] at hmin
  linarith [siBilinCostF_nonneg sys H ψOpt (siPhiUpdate sys H ψOpt ζ φ') φ']

private lemma sq_penalty_gram_update_le {K N : ℕ}
    (M : Fin K → Matrix (Fin N) (Fin N) ℂ) (d v : Fin N → ℂ) {ζ : ℝ} (hζ : 0 < ζ)
    {u : Fin N → ℂ}
    (hstat : ((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k + (ζ : ℂ) • 1) *ᵥ u =
      (ζ : ℂ) • v + (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ d) :
    ζ ^ 2 * vecNormSq (u - v) ≤
      vecNormSq ((1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ (d - M k *ᵥ v)) := by
  let A : Matrix (Fin N) (Fin N) ℂ := (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ * M k
  have hA : A.PosSemidef := gram_avg_posSemidef_conv M
  have heq : (A + (ζ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ (u - v) =
      (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ (d - M k *ᵥ v) := by
    rw [Matrix.mulVec_sub, hstat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    have hres : (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ d -
        ((1 / (K : ℂ)) • ((∑ k : Fin K, (M k)ᴴ * M k) *ᵥ v)) =
        (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ (d - M k *ᵥ v) := by
      rw [← smul_sub, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    calc
      (ζ : ℂ) • v + (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ d -
          ((1 / (K : ℂ)) • ((∑ k : Fin K, (M k)ᴴ * M k) *ᵥ v) + (ζ : ℂ) • v)
          = (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ d -
              ((1 / (K : ℂ)) • ((∑ k : Fin K, (M k)ᴴ * M k) *ᵥ v)) := by abel
      _ = (1 / (K : ℂ)) • ∑ k : Fin K, (M k)ᴴ *ᵥ (d - M k *ᵥ v) := hres
  exact psd_add_smul_one_vecNormSq_bound hA hζ heq

/-- Quantitative `O(1/ζ^2)` consensus bound for the `φ`-update:
`ζ^2 ‖φ_new - φ'‖^2 ≤ ‖siPhiConsensusResidual‖^2` whenever `0 < ζ`. -/
theorem sq_penalty_mul_vecNormSq_siPhiUpdate_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ)
    (φ' : Fin sys.N → ℂ) :
    ζ ^ 2 * vecNormSq (siPhiUpdate sys H ψOpt ζ φ' - φ') ≤
      vecNormSq (siPhiConsensusResidual sys H ψOpt φ') := by
  have hpos := siPhiMatrix_posDef sys H hζ φ'
  have hdet : IsUnit (siPhiMatrix sys H ζ φ').det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hstat :
      ((1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ * siMatB sys H φ' k +
          (ζ : ℂ) • 1) *ᵥ siPhiUpdate sys H ψOpt ζ φ' =
        (ζ : ℂ) • φ' + (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatB sys H φ' k)ᴴ *ᵥ ψOpt := by
    rw [← siPhiMatrix_apply, ← siPhiRHS_apply, siPhiUpdate_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [siPhiConsensusResidual_apply]
  exact sq_penalty_gram_update_le (siMatB sys H φ') ψOpt φ' hζ hstat

/-- Quantitative `O(1/ζ^2)` consensus bound for the `φ'`-update:
`ζ^2 ‖φ'_new - φ‖^2 ≤ ‖siPhiPrimeConsensusResidual‖^2` whenever `0 < ζ`. -/
theorem sq_penalty_mul_vecNormSq_siPhiPrimeUpdate_le (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 < ζ)
    (φ : Fin sys.N → ℂ) :
    ζ ^ 2 * vecNormSq (siPhiPrimeUpdate sys H ψOpt ζ φ - φ) ≤
      vecNormSq (siPhiPrimeConsensusResidual sys H ψOpt φ) := by
  have hpos := siPhiPrimeMatrix_posDef sys H hζ φ
  have hdet : IsUnit (siPhiPrimeMatrix sys H ζ φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hstat :
      ((1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ * siMatD sys H φ k +
          (ζ : ℂ) • 1) *ᵥ siPhiPrimeUpdate sys H ψOpt ζ φ =
        (ζ : ℂ) • φ +
          (1 / (sys.K : ℂ)) • ∑ k : Fin sys.K, (siMatD sys H φ k)ᴴ *ᵥ (ψOpt - φ) := by
    rw [← siPhiPrimeMatrix_apply, ← siPhiPrimeRHS_apply, siPhiPrimeUpdate_apply,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [siPhiPrimeConsensusResidual_apply]
  exact sq_penalty_gram_update_le (siMatD sys H φ) (ψOpt - φ) φ hζ hstat

private lemma vecNormSq_neg {N : ℕ} (x : Fin N → ℂ) : vecNormSq (-x) = vecNormSq x := by
  simp [vecNormSq_apply]

private lemma vecNormSq_sub_comm {N : ℕ} (x y : Fin N → ℂ) :
    vecNormSq (x - y) = vecNormSq (y - x) := by
  rw [← neg_sub y x, vecNormSq_neg]

private lemma tendsto_pi_of_vecNormSq_tendsto_zero {α : Type*} {l : Filter α} {N : ℕ}
    {u : α → Fin N → ℂ} {v : Fin N → ℂ}
    (h : Tendsto (fun a ↦ vecNormSq (u a - v)) l (𝓝 0)) :
    Tendsto u l (𝓝 v) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun a ↦ ‖u a i - v i‖ ^ 2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun a ↦ sq_nonneg _) (fun a ↦ ?_)
    rw [vecNormSq_apply]
    exact Finset.single_le_sum (f := fun j ↦ ‖u a j - v j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsqrt : Tendsto (fun a ↦ Real.sqrt (‖u a i - v i‖ ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma continuous_siBilinCostF_fst (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt φ' : Fin sys.N → ℂ) :
    Continuous (fun φ ↦ siBilinCostF sys H ψOpt φ φ') := by
  simp only [siBilinCostF_def, vecNormSq_def]
  refine Continuous.mul continuous_const (continuous_finsetSum _ fun k _ ↦
    continuous_finsetSum _ fun i _ ↦ ?_)
  have hlin : Continuous (fun φ : Fin sys.N → ℂ ↦
      (φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) i) := by
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
    exact ((continuous_apply i).add (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_finsetSum _ fun l _ ↦
        continuous_const.mul (continuous_apply l)))).sub continuous_const
  exact (hlin.norm).pow 2

private lemma continuous_siBilinCostF_snd (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt φ : Fin sys.N → ℂ) :
    Continuous (fun φ' ↦ siBilinCostF sys H ψOpt φ φ') := by
  simp only [siBilinCostF_def, vecNormSq_def]
  refine Continuous.mul continuous_const (continuous_finsetSum _ fun k _ ↦
    continuous_finsetSum _ fun i _ ↦ ?_)
  have hlin : Continuous (fun φ' : Fin sys.N → ℂ ↦
      (φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) i) := by
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]
    exact (continuous_const.add ((continuous_apply i).mul continuous_const)).sub continuous_const
  exact (hlin.norm).pow 2

private lemma tendsto_pen_and_vecNormSq_of_sq_bound {α : Type*} {l : Filter α} {N : ℕ}
    (C : ℝ) {ζ : α → ℝ} (hζ_pos : ∀ᶠ a in l, 0 < ζ a) (hζ_top : Tendsto ζ l atTop)
    {u v : α → Fin N → ℂ}
    (hbd : ∀ᶠ a in l, (ζ a) ^ 2 * vecNormSq (u a - v a) ≤ C) :
    Tendsto (fun a ↦ ζ a * vecNormSq (u a - v a)) l (𝓝 0) ∧
      Tendsto (fun a ↦ vecNormSq (u a - v a)) l (𝓝 0) := by
  have hpen : Tendsto (fun a ↦ ζ a * vecNormSq (u a - v a)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hζ_top : Tendsto (fun a ↦ C / ζ a) l (𝓝 0))
      (hζ_pos.mono fun _ ha ↦ mul_nonneg ha.le (vecNormSq_nonneg _)) ?_
    filter_upwards [hζ_pos, hbd] with a ha hba
    rw [le_div_iff₀ ha]
    nlinarith
  have hsq : Tendsto (fun a ↦ vecNormSq (u a - v a)) l (𝓝 0) := by
    have hζ2 : Tendsto (fun a ↦ (ζ a) ^ 2) l atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hζ_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hζ2 : Tendsto (fun a ↦ C / (ζ a) ^ 2) l (𝓝 0))
      (Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) ?_
    filter_upwards [hζ_pos, hbd] with a ha hba
    rw [le_div_iff₀ (pow_pos ha 2), mul_comm]
    exact hba
  exact ⟨hpen, hsq⟩

/-- **Large-`ζ` collapse of the `φ`-update**: as `ζ → ∞`,
`siPhiUpdate sys H ψOpt ζ φ' → φ'`, the penalty term `ζ ‖φ' - φ_new‖^2 → 0`, and
`q(ζ, φ_new, φ') → f(φ')`. -/
theorem tendsto_siPhiUpdate_atTop (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt φ' : Fin sys.N → ℂ) :
    Tendsto (fun ζ : ℝ ↦ siPhiUpdate sys H ψOpt ζ φ') atTop (𝓝 φ') ∧
      Tendsto (fun ζ : ℝ ↦ ζ * vecNormSq (φ' - siPhiUpdate sys H ψOpt ζ φ')) atTop (𝓝 0) ∧
      Tendsto (fun ζ : ℝ ↦ siPenalizedCostQ sys H ψOpt ζ (siPhiUpdate sys H ψOpt ζ φ') φ')
        atTop (𝓝 (siCostF sys H ψOpt φ')) := by
  have ⟨hpen0, hsq⟩ := tendsto_pen_and_vecNormSq_of_sq_bound
    (vecNormSq (siPhiConsensusResidual sys H ψOpt φ')) (eventually_gt_atTop (0 : ℝ)) tendsto_id
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hζ ↦
      sq_penalty_mul_vecNormSq_siPhiUpdate_le sys H ψOpt hζ φ')
  have hpen : Tendsto (fun ζ : ℝ ↦ ζ * vecNormSq (φ' - siPhiUpdate sys H ψOpt ζ φ'))
      atTop (𝓝 0) := by
    simpa only [vecNormSq_sub_comm] using hpen0
  have hphi : Tendsto (fun ζ : ℝ ↦ siPhiUpdate sys H ψOpt ζ φ') atTop (𝓝 φ') :=
    tendsto_pi_of_vecNormSq_tendsto_zero hsq
  have hcost : Tendsto (fun ζ : ℝ ↦ siPenalizedCostQ sys H ψOpt ζ
      (siPhiUpdate sys H ψOpt ζ φ') φ') atTop (𝓝 (siCostF sys H ψOpt φ')) := by
    have hf : Tendsto (fun ζ : ℝ ↦ siBilinCostF sys H ψOpt (siPhiUpdate sys H ψOpt ζ φ') φ')
        atTop (𝓝 (siBilinCostF sys H ψOpt φ' φ')) :=
      ((continuous_siBilinCostF_fst sys H ψOpt φ').tendsto φ').comp hphi
    rw [siBilinCostF_diag] at hf
    simpa only [siPenalizedCostQ_apply, add_zero] using hf.add hpen
  exact ⟨hphi, hpen, hcost⟩

/-- **Large-`ζ` collapse of the `φ'`-update**: as `ζ → ∞`,
`siPhiPrimeUpdate sys H ψOpt ζ φ → φ`, the penalty term `ζ ‖φ'_new - φ‖^2 → 0`, and
`q(ζ, φ, φ'_new) → f(φ)`. -/
theorem tendsto_siPhiPrimeUpdate_atTop (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt φ : Fin sys.N → ℂ) :
    Tendsto (fun ζ : ℝ ↦ siPhiPrimeUpdate sys H ψOpt ζ φ) atTop (𝓝 φ) ∧
      Tendsto (fun ζ : ℝ ↦ ζ * vecNormSq (siPhiPrimeUpdate sys H ψOpt ζ φ - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ζ : ℝ ↦ siPenalizedCostQ sys H ψOpt ζ φ (siPhiPrimeUpdate sys H ψOpt ζ φ))
        atTop (𝓝 (siCostF sys H ψOpt φ)) := by
  have ⟨hpen, hsq⟩ := tendsto_pen_and_vecNormSq_of_sq_bound
    (vecNormSq (siPhiPrimeConsensusResidual sys H ψOpt φ)) (eventually_gt_atTop (0 : ℝ)) tendsto_id
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hζ ↦
      sq_penalty_mul_vecNormSq_siPhiPrimeUpdate_le sys H ψOpt hζ φ)
  have hphi : Tendsto (fun ζ : ℝ ↦ siPhiPrimeUpdate sys H ψOpt ζ φ) atTop (𝓝 φ) :=
    tendsto_pi_of_vecNormSq_tendsto_zero hsq
  have hcost : Tendsto (fun ζ : ℝ ↦ siPenalizedCostQ sys H ψOpt ζ φ
      (siPhiPrimeUpdate sys H ψOpt ζ φ)) atTop (𝓝 (siCostF sys H ψOpt φ)) := by
    have hf : Tendsto (fun ζ : ℝ ↦ siBilinCostF sys H ψOpt φ (siPhiPrimeUpdate sys H ψOpt ζ φ))
        atTop (𝓝 (siBilinCostF sys H ψOpt φ φ)) :=
      ((continuous_siBilinCostF_snd sys H ψOpt φ).tendsto φ).comp hphi
    rw [siBilinCostF_diag] at hf
    simpa only [siPenalizedCostQ_apply, add_zero] using hf.add hpen
  exact ⟨hphi, hpen, hcost⟩

end Papers.arxiv_2103_15154
