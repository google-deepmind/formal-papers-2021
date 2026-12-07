module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.Bochner.CramerWold
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Moments.Covariance

/-!
# Cramér–Wold Gaussian Limits and Continuous-Time Slutsky Helpers (`arXiv:2107.06658`)

Probabilistic limit infrastructure along the continuous horizon `(T : ℝ) → ∞` used in the proof of
Lemma 8.1 (`\label{lem:1}`) and Theorem 5.2 (`\label{t:erge}`) of Matthew E. Levine and
Andrew M. Stuart, *A Framework for Machine Learning of Model Error in Dynamical Systems*
(`arXiv:2107.06658v3`):

1. **Cramér–Wold existence of centered multivariate Gaussian limits along `(T : ℝ) → ∞`**
   (`exists_multivariateGaussian_of_forall_inner_clt`): if every directional projection
   `⟪X T ·, u⟫` converges in distribution to a centered 1D Gaussian `N(0, σ(u)²)`, then
   `u ↦ exp(-σ(u)² / 2)` is continuous at `0`, so Lévy's continuity theorem yields a centered
   multivariate Gaussian limit `multivariateGaussian 0 M` with `M.PosSemidef`.
2. **Continuous-time convergence-in-distribution helpers**: transferring `TendstoInDistribution`
   along `atTop : Filter ℝ` across `P`-a.e. eventual equality, random matrix Slutsky
   multiplication, scalar Slutsky multiplication, and equal pushforward laws.

## Main declarations

* `Papers.arxiv_2107_06658.exists_multivariateGaussian_of_forall_inner_clt`: Cramér–Wold
  existence of centered `multivariateGaussian 0 M` limits along `atTop : Filter ℝ`.
* `Papers.arxiv_2107_06658.tendstoInDistribution_congr_ae_eventually_eq_real`:
  `TendstoInDistribution` invariance under `P`-a.e. eventual equality along `ℝ`.
* `Papers.arxiv_2107_06658.continuous_matrix_toEuclideanLin`: continuity of matrix-vector
  application `Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`.
* `Papers.arxiv_2107_06658.tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_ae_real`:
  continuous-time matrix Slutsky theorem.
* `Papers.arxiv_2107_06658.tendstoInDistribution_smul_of_tendsto_ae_real`: continuous-time
  scalar Slutsky theorem.
* `Papers.arxiv_2107_06658.tendstoInDistribution_congr_target`: target law congruence for
  `TendstoInDistribution`.

## Source correspondence

Corresponds to the probabilistic CLT / Slutsky step in Section 5.2 and Section 8.1 (Appendix)
(`main.tex`, `arXiv:2107.06658v3`).
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_06658

section CramerWoldGaussian

private lemma one_sub_cos_add_le (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  rw [Real.cos_add]
  have h1 : (Real.sin a - Real.sin b) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : (1 - Real.cos a) * (1 - Real.cos b) ≥ 0 :=
    mul_nonneg (by linarith [Real.cos_le_one a]) (by linarith [Real.cos_le_one b])
  have hca : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  have hcb : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  have h5 : 1 - Real.cos a ^ 2 ≤ 2 * (1 - Real.cos a) := by
    nlinarith [Real.cos_le_one a, Real.neg_one_le_cos a]
  have h6 : 1 - Real.cos b ^ 2 ≤ 2 * (1 - Real.cos b) := by
    nlinarith [Real.cos_le_one b, Real.neg_one_le_cos b]
  nlinarith

private lemma one_sub_re_charFun_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (u v : E) :
    1 - (charFun ν (u + v)).re ≤ 2 * (1 - (charFun ν u).re) + 2 * (1 - (charFun ν v).re) := by
  have hcos_int (w : E) : Integrable (fun x : E ↦ Real.cos ⟪x, w⟫_ℝ) ν :=
    Integrable.of_bound
      (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hc_int (w : E) : Integrable (fun x : E ↦ 1 - Real.cos ⟪x, w⟫_ℝ) ν :=
    (integrable_const 1).sub (hcos_int w)
  have h1 (w : E) : 1 - (charFun ν w).re = ∫ x, (1 - Real.cos ⟪x, w⟫_ℝ) ∂ν := by
    rw [MeasureTheory.charFun_re ν w, integral_sub (integrable_const 1) (hcos_int w)]
    simp
  rw [h1 (u + v), h1 u, h1 v, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hc_int u).const_mul 2) ((hc_int v).const_mul 2)]
  refine integral_mono (hc_int (u + v)) (((hc_int u).const_mul 2).add ((hc_int v).const_mul 2))
    fun x ↦ ?_
  dsimp only [Pi.add_apply]
  rw [inner_add_right]
  exact one_sub_cos_add_le ⟪x, u⟫_ℝ ⟪x, v⟫_ℝ

private lemma continuousAt_zero_exp_neg_half_of_ray_limits {m : ℕ}
    {μn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    {v : EuclideanSpace ℝ (Fin m) → ℝ≥0}
    (hlim : ∀ (u : EuclideanSpace ℝ (Fin m)) (s : ℝ),
      Tendsto (fun n ↦ charFun (μn n : Measure (EuclideanSpace ℝ (Fin m))) (s • u)) atTop
        (𝓝 (Complex.exp (-((v u : ℂ) * (s : ℂ) ^ 2 / 2))))) :
    ContinuousAt (fun u : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-((v u : ℂ) / 2))) 0 := by
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ Real.exp (-((v u : ℝ) / 2))
  have hf_eq (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
      Tendsto (fun n ↦ (charFun (μn n : Measure (EuclideanSpace ℝ (Fin m))) (s • u)).re) atTop
        (𝓝 (Real.exp (-((v u : ℝ) * s ^ 2 / 2)))) := by
    have hc := (Complex.continuous_re.continuousAt.tendsto).comp (hlim u s)
    have hre : (Complex.exp (-((v u : ℂ) * (s : ℂ) ^ 2 / 2))).re =
        Real.exp (-((v u : ℝ) * s ^ 2 / 2)) := by
      have hcast : (-((v u : ℂ) * (s : ℂ) ^ 2 / 2) : ℂ) =
          ((-((v u : ℝ) * s ^ 2 / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.exp_ofReal_re]
    rwa [Function.comp_def, hre] at hc
  have hf1 (u : EuclideanSpace ℝ (Fin m)) :
      Tendsto (fun n ↦ (charFun (μn n : Measure (EuclideanSpace ℝ (Fin m))) u).re) atTop
        (𝓝 (f u)) := by
    simpa [f] using hf_eq u 1
  have hsub_add (u w : EuclideanSpace ℝ (Fin m)) :
      1 - f (u + w) ≤ 2 * (1 - f u) + 2 * (1 - f w) := by
    have hle_n (n : ℕ) :
        1 - (charFun (μn n : Measure (EuclideanSpace ℝ (Fin m))) (u + w)).re ≤
          2 * (1 - (charFun (μn n : Measure (EuclideanSpace ℝ (Fin m))) u).re) +
            2 * (1 - (charFun (μn n : Measure (EuclideanSpace ℝ (Fin m))) w).re) :=
      one_sub_re_charFun_add_le (μn n : Measure (EuclideanSpace ℝ (Fin m))) u w
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hf1 (u + w)))
      (((tendsto_const_nhds.sub (hf1 u)).const_mul 2).add
        ((tendsto_const_nhds.sub (hf1 w)).const_mul 2))
      (Eventually.of_forall hle_n)
  have hf_zero : f 0 = 1 := by
    have h0 := hf_eq 0 0
    simp only [zero_smul, sq, mul_zero, zero_div, neg_zero, Real.exp_zero] at h0
    exact tendsto_nhds_unique (by simpa [zero_smul] using hf1 0) h0
  have hfin_sum : ∀ (s : Finset (Fin m)) (g : Fin m → EuclideanSpace ℝ (Fin m)),
      1 - f (∑ i ∈ s, g i) ≤ (2 : ℝ) ^ s.card * ∑ i ∈ s, (1 - f (g i)) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp [hf_zero]
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.card_cons, Finset.sum_cons]
      have h1 := hsub_add (g a) (∑ i ∈ s, g i)
      have hnn : 0 ≤ 1 - f (g a) := by
        dsimp [f]
        have : -((v (g a) : ℝ) / 2) ≤ 0 := by linarith [(v (g a)).coe_nonneg]
        linarith [Real.exp_le_one_iff.mpr this]
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
      calc
        1 - f (g a + ∑ i ∈ s, g i) ≤ 2 * (1 - f (g a)) + 2 * (1 - f (∑ i ∈ s, g i)) := h1
        _ ≤ 2 * (1 - f (g a)) + 2 * ((2 : ℝ) ^ s.card * ∑ i ∈ s, (1 - f (g i))) := by linarith
        _ ≤ 2 * ((2 : ℝ) ^ s.card * (1 - f (g a))) +
              2 * ((2 : ℝ) ^ s.card * ∑ i ∈ s, (1 - f (g i))) := by nlinarith
        _ = (2 : ℝ) ^ (s.card + 1) * ((1 - f (g a)) + ∑ i ∈ s, (1 - f (g i))) := by ring
  let e : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ EuclideanSpace.single i 1
  have hf_ray (i : Fin m) (t : ℝ) : f (t • e i) = Real.exp (-((v (e i) : ℝ) * t ^ 2 / 2)) :=
    tendsto_nhds_unique (hf1 (t • e i)) (hf_eq (e i) t)
  have hcont_f : ContinuousAt f 0 := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hray_cont (i : Fin m) :
        Tendsto (fun u : EuclideanSpace ℝ (Fin m) ↦ (2 : ℝ) ^ m * (1 - f (u.ofLp i • e i)))
          (𝓝 0) (𝓝 0) := by
      simp_rw [hf_ray i]
      have hc : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
          (2 : ℝ) ^ m * (1 - Real.exp (-((v (e i) : ℝ) * (u.ofLp i) ^ 2 / 2)))) := by
        have hcoord : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp i) :=
          PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i
        fun_prop
      simpa using hc.continuousAt (x := 0) |>.tendsto
    have hsum_tendsto :
        Tendsto (fun u : EuclideanSpace ℝ (Fin m) ↦
          ∑ i : Fin m, (2 : ℝ) ^ m * (1 - f (u.ofLp i • e i))) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hray_cont i
    filter_upwards [hsum_tendsto.eventually (gt_mem_nhds hε)] with u hu
    have hu_sum : u = ∑ i : Fin m, u.ofLp i • e i := by
      ext j
      simp [e, Pi.single_apply]
    have hbound : 1 - f u ≤ ∑ i : Fin m, (2 : ℝ) ^ m * (1 - f (u.ofLp i • e i)) := by
      conv_lhs => rw [hu_sum]
      have h1 := hfin_sum Finset.univ (fun i ↦ u.ofLp i • e i)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      rwa [← Finset.mul_sum]
    have hfu_le : f u ≤ 1 := by
      dsimp [f]
      exact Real.exp_le_one_iff.mpr (by linarith [(v u).coe_nonneg])
    rw [Real.dist_eq, hf_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfu_le)]
    exact hbound.trans_lt hu
  have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-((v u : ℂ) / 2))) =
      fun u ↦ (f u : ℂ) := by
    ext u
    dsimp [f]
    have hcast : (-((v u : ℂ) / 2) : ℂ) = ((-((v u : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_exp]
  rw [heq]
  exact Complex.continuous_ofReal.continuousAt.comp hcont_f

/-- **Cramér–Wold existence of centered multivariate Gaussian limits along `(T : ℝ) → ∞`**:
given a family of random vectors `X : ℝ → Ω → EuclideanSpace ℝ (Fin m)` on `(Ω, P)` that are
`P`-a.e. measurable for every `T`, if for every direction `u : EuclideanSpace ℝ (Fin m)` there
exists `σ(u) : ℝ≥0` such that `⟪X T ·, u⟫` converges in distribution along `atTop` to
`gaussianReal 0 (σ(u)^2)`, then there exists a positive semidefinite matrix
`M : Matrix (Fin m) (Fin m) ℝ` such that `X T` converges in distribution along `atTop` to
`multivariateGaussian 0 M`. -/
theorem exists_multivariateGaussian_of_forall_inner_clt {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hX_meas : ∀ T : ℝ, AEMeasurable (X T) P)
    (h1d : ∀ u : EuclideanSpace ℝ (Fin m), ∃ σ : ℝ≥0,
      TendstoInDistribution (fun (T : ℝ) ω ↦ ⟪X T ω, u⟫_ℝ) atTop (id : ℝ → ℝ)
        (fun _ ↦ P) (gaussianReal 0 (σ ^ 2))) :
    ∃ M : Matrix (Fin m) (Fin m) ℝ, M.PosSemidef ∧
      TendstoInDistribution X atTop (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
        (fun _ ↦ P) (multivariateGaussian 0 M) := by
  choose σ hσ using h1d
  let v : EuclideanSpace ℝ (Fin m) → ℝ≥0 := fun u ↦ σ u ^ 2
  let μn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    fun n ↦ ⟨P.map (X (n : ℝ)), inferInstance⟩
  have hchar_T (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
      Tendsto (fun T : ℝ ↦ charFun (P.map (X T)) (s • u)) atTop
        (𝓝 (Complex.exp (-((v u : ℂ) * (s : ℂ) ^ 2 / 2)))) := by
    have hchar_eq (T : ℝ) :
        charFun (P.map (X T)) (s • u) = charFun (P.map (fun ω ↦ ⟪X T ω, u⟫_ℝ)) s := by
      have hproj : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, u⟫_ℝ) :=
        (continuous_id.inner continuous_const).measurable
      have hmap : (P.map (X T)).directionalMarginal u = P.map (fun ω ↦ ⟪X T ω, u⟫_ℝ) := by
        rw [Measure.directionalMarginal_def]
        exact AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (hX_meas T)
      rw [← charFun_directionalMarginal (P.map (X T)) u s, hmap]
    simp_rw [hchar_eq]
    have hseq : ∀ seq : ℕ → ℝ, Tendsto seq atTop atTop →
        Tendsto (fun k ↦ charFun (P.map (fun ω ↦ ⟪X (seq k) ω, u⟫_ℝ)) s) atTop
          (𝓝 (Complex.exp (-((v u : ℂ) * (s : ℂ) ^ 2 / 2)))) := by
      intro seq hseq
      have htd_seq : TendstoInDistribution (fun k ω ↦ ⟪X (seq k) ω, u⟫_ℝ) atTop (id : ℝ → ℝ)
          (fun _ ↦ P) (gaussianReal 0 (v u)) :=
        ⟨fun k ↦ (hσ u).forall_aemeasurable (seq k), (hσ u).aemeasurable_limit,
          (hσ u).tendsto.comp hseq⟩
      have hc := htd_seq.tendsto_charFun s
      rw [Measure.map_id, charFun_gaussianReal] at hc
      simpa [v] using hc
    exact Filter.tendsto_iff_seq_tendsto.mpr hseq
  have hchar_nat (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
      Tendsto (fun n : ℕ ↦ charFun (μn n : Measure (EuclideanSpace ℝ (Fin m))) (s • u)) atTop
        (𝓝 (Complex.exp (-((v u : ℂ) * (s : ℂ) ^ 2 / 2)))) :=
    (hchar_T u s).comp tendsto_natCast_atTop_atTop
  have hcont0 :
      ContinuousAt (fun u : EuclideanSpace ℝ (Fin m) ↦ Complex.exp (-((v u : ℂ) / 2))) 0 :=
    continuousAt_zero_exp_neg_half_of_ray_limits hchar_nat
  obtain ⟨μ₀, ⟨hμ₀_char, _⟩, _⟩ := TauCeti.exists_probabilityMeasure_of_tendsto_charFun hcont0
    fun u ↦ by simpa using hchar_nat u 1
  have hgauss : IsGaussian (μ₀ : Measure (EuclideanSpace ℝ (Fin m))) := by
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let uL : EuclideanSpace ℝ (Fin m) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm L
    have hL_eq : ∀ z, L z = ⟪uL, z⟫_ℝ := fun z ↦ by
      simp [uL]
    refine ⟨0, v uL, Measure.ext_of_charFun (funext fun s ↦ ?_)⟩
    have hmap_L : (μ₀ : Measure (EuclideanSpace ℝ (Fin m))).map L =
        (μ₀ : Measure (EuclideanSpace ℝ (Fin m))).directionalMarginal uL := by
      rw [Measure.directionalMarginal_def]
      congr 1; ext z; simp [hL_eq z, real_inner_comm uL z]
    have hray : charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin m))) (s • uL) =
        Complex.exp (-((v uL : ℂ) * (s : ℂ) ^ 2 / 2)) := by
      have h1 : charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin m))) (s • uL) =
          Complex.exp (-((v (s • uL) : ℂ) / 2)) := congrFun hμ₀_char (s • uL)
      have h2 := tendsto_nhds_unique
        (by simpa [one_smul] using hchar_nat (s • uL) 1) (hchar_nat uL s)
      simpa using h1.trans h2
    rw [hmap_L, charFun_directionalMarginal, hray, charFun_gaussianReal]
    simp
  let _ : IsGaussian (μ₀ : Measure (EuclideanSpace ℝ (Fin m))) := hgauss
  let M : Matrix (Fin m) (Fin m) ℝ := TauCeti.covMatrix (μ₀ : Measure (EuclideanSpace ℝ (Fin m)))
  have hLp2 : MemLp id 2 (μ₀ : Measure (EuclideanSpace ℝ (Fin m))) := IsGaussian.memLp_two_id
  have hM_psd : M.PosSemidef := TauCeti.posSemidef_covMatrix _ hLp2
  have hmean0 : ∫ x, x ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin m))) = 0 := by
    ext i
    let hL : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hmap_i : (μ₀ : Measure (EuclideanSpace ℝ (Fin m))).map hL =
        gaussianReal (∫ x, hL x ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin m))))
          (Var[hL; (μ₀ : Measure (EuclideanSpace ℝ (Fin m)))].toNNReal) :=
      IsGaussian.map_eq_gaussianReal hL
    have him_t (t : ℝ) : (charFun ((μ₀ : Measure (EuclideanSpace ℝ (Fin m))).map hL) t).im = 0 := by
      have hmap_dir : (μ₀ : Measure (EuclideanSpace ℝ (Fin m))).map hL =
          (μ₀ : Measure (EuclideanSpace ℝ (Fin m))).directionalMarginal
            (EuclideanSpace.single i 1) := by
        rw [Measure.directionalMarginal_def]
        congr 1; ext z; simp [hL, PiLp.inner_apply, PiLp.single_apply]
      rw [hmap_dir, charFun_directionalMarginal,
        congrFun hμ₀_char (t • EuclideanSpace.single i 1)]
      have hcast : (-((v (t • EuclideanSpace.single i 1) : ℂ) / 2) : ℂ) =
          ((-((v (t • EuclideanSpace.single i 1) : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.exp_ofReal_im]
    set mi : ℝ := ∫ x, hL x ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin m)))
    set vi : ℝ := (Var[hL; (μ₀ : Measure (EuclideanSpace ℝ (Fin m)))].toNNReal : ℝ)
    have hsin0 (t : ℝ) : Real.exp (-(vi * t ^ 2 / 2)) * Real.sin (t * mi) = 0 := by
      have hct : charFun ((μ₀ : Measure (EuclideanSpace ℝ (Fin m))).map hL) t =
          Complex.exp (((t * mi : ℝ) : ℂ) * I - ((vi * t ^ 2 / 2 : ℝ) : ℂ)) := by
        rw [hmap_i, charFun_gaussianReal]
        congr 1
        dsimp [mi, vi]
        push_cast; ring
      have him := him_t t
      rw [hct, sub_eq_add_neg, Complex.exp_add, Complex.exp_mul_I] at him
      have hexp_re : Complex.exp (-((vi * t ^ 2 / 2 : ℝ) : ℂ)) =
          ((Real.exp (-(vi * t ^ 2 / 2)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, Complex.ofReal_exp]
      rw [hexp_re] at him
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, add_zero, mul_one, zero_add] at him
      linarith
    have hmi0 : mi = 0 := by
      by_contra hne
      have h1 := hsin0 (Real.pi / (2 * mi))
      have hmul : (Real.pi / (2 * mi)) * mi = Real.pi / 2 := by field_simp
      rw [hmul, Real.sin_pi_div_two, mul_one] at h1
      exact (Real.exp_pos _).ne' h1
    have hint_id : Integrable id (μ₀ : Measure (EuclideanSpace ℝ (Fin m))) :=
      IsGaussian.integrable_id
    have hproj_int : hL (∫ x, x ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin m)))) = mi := by
      simpa [mi] using (hL.integral_comp_id_comm hint_id).symm
    change hL (∫ x, x ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin m)))) = 0
    exact hproj_int.trans hmi0
  have hμ₀_eq : (μ₀ : Measure (EuclideanSpace ℝ (Fin m))) = multivariateGaussian 0 M := by
    apply IsGaussian.ext
    · simp [hmean0]
    · ext x y
      rw [TauCeti.covarianceBilin_eq_covMatrix _ hLp2 x y,
        covarianceBilin_multivariateGaussian hM_psd x y]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ * x.ofLp i = x.ofLp i * ∑ j : Fin m, M i j * y.ofLp j
      ring
  refine ⟨M, hM_psd, ⟨hX_meas, aemeasurable_id, ?_⟩⟩
  have hseq_tendsto : ∀ seq : ℕ → ℝ, Tendsto seq atTop atTop →
      Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
        (fun n ↦ ⟨P.map (X (seq n)), inferInstance⟩) atTop
        (𝓝 ⟨(multivariateGaussian 0 M).map id, inferInstance⟩) := by
    intro seq hseq
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_
    have htarget_char : charFun ((multivariateGaussian 0 M).map id) u =
        Complex.exp (-((v u : ℂ) / 2)) := by
      rw [Measure.map_id, ← hμ₀_eq, hμ₀_char]
    change Tendsto (fun n ↦ charFun (P.map (X (seq n))) u) atTop
      (𝓝 (charFun ((multivariateGaussian 0 M).map id) u))
    rw [htarget_char]
    simpa [Function.comp_def] using (hchar_T u 1).comp hseq
  exact Filter.tendsto_iff_seq_tendsto.mpr hseq_tendsto

/-- Transfer `TendstoInDistribution` along `(T : ℝ) → ∞` under `P`-a.e. eventual equality. -/
lemma tendstoInDistribution_congr_ae_eventually_eq_real {Ω Ω' E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ℝ → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : ∀ T : ℝ, AEMeasurable (Y T) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ T : ℝ in atTop, Y T ω = X T ω) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε hε ↦ ?_
  refine Filter.tendsto_iff_seq_tendsto.mpr fun seq hseq ↦ ?_
  have heq_seq : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, Y (seq k) ω = X (seq k) ω :=
    heq.mono fun ω hω ↦ hseq.eventually hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ measureReal_mono ?_)
    (tendsto_measureReal_ne_of_ae_eventually_eq (fun k ↦ hY (seq k))
      (fun k ↦ hXZ.forall_aemeasurable (seq k)) heq_seq)
  intro ω hω hEq
  have hω' : ε ≤ dist (Y (seq k) ω) (X (seq k) ω) := Set.mem_ofPred.mp hω
  rw [hEq, dist_self] at hω'
  exact not_le_of_gt hε hω'

/-- Joint continuity of matrix-vector multiplication `Matrix.toEuclideanLin`. -/
lemma continuous_matrix_toEuclideanLin {m n : ℕ} :
    Continuous (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1.toEuclideanLin q.2) := by
  have hpi : Continuous (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      fun k : Fin m ↦ ∑ j : Fin n, q.1 k j * q.2.ofLp j) :=
    continuous_pi fun k ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (Continuous.matrix_elem continuous_fst k j).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_snd)
  have heq : (fun q : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1.toEuclideanLin q.2) =
      fun q ↦ WithLp.toLp 2 (fun k : Fin m ↦ ∑ j : Fin n, q.1 k j * q.2.ofLp j) := by
    ext ⟨M, v⟩ k
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hpi

/-- Continuous-time matrix Slutsky lemma for `A T ω → A₀` almost surely as `(T : ℝ) → ∞`. -/
lemma tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_ae_real
    {Ω Ω' : Type*} {m n : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω' → EuclideanSpace ℝ (Fin n)}
    {A : ℝ → Ω → Matrix (Fin m) (Fin n) ℝ} {A₀ : Matrix (Fin m) (Fin n) ℝ}
    (hWZ : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    (hA : ∀ T : ℝ, AEMeasurable (A T) P)
    (hA_ae : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ A T ω) atTop (𝓝 A₀)) :
    TendstoInDistribution (fun T ω ↦ (A T ω).toEuclideanLin (W T ω)) atTop
      (fun ω' ↦ A₀.toEuclideanLin (Z ω')) (fun _ ↦ P) P' := by
  refine hWZ.matrix_toEuclideanLin_of_tendsto_measure_entrywise hA fun r c ε hε ↦ ?_
  refine Filter.tendsto_iff_seq_tendsto.mpr fun seq hseq ↦ ?_
  have hrc : ∀ k, AEMeasurable (fun ω ↦ A (seq k) ω r c) P := fun k ↦
    Matrix.measurable_apply.comp_aemeasurable (hA (seq k))
  have hrc_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ A (seq k) ω r c) atTop (𝓝 (A₀ r c)) :=
    hA_ae.mono fun ω hω ↦
      ((Continuous.matrix_elem continuous_id r c).continuousAt.tendsto.comp (hω.comp hseq))
  simpa only [Real.dist_eq, Function.comp_def] using
    tendsto_measureReal_dist_ge_of_tendsto_ae hrc hrc_ae hε

/-- Continuous-time scalar Slutsky lemma for `s T ω → s₀` almost surely as `(T : ℝ) → ∞`. -/
lemma tendstoInDistribution_smul_of_tendsto_ae_real
    {Ω Ω' : Type*} {m : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    {s : ℝ → Ω → ℝ} {s₀ : ℝ}
    (hWZ : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    (hs : ∀ T : ℝ, AEMeasurable (s T) P)
    (hs_ae : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ s T ω) atTop (𝓝 s₀)) :
    TendstoInDistribution (fun T ω ↦ s T ω • W T ω) atTop (fun ω' ↦ s₀ • Z ω') (fun _ ↦ P) P' := by
  let A : ℝ → Ω → Matrix (Fin m) (Fin m) ℝ := fun T ω ↦ s T ω • (1 : Matrix (Fin m) (Fin m) ℝ)
  let A₀ : Matrix (Fin m) (Fin m) ℝ := s₀ • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hA_meas (T : ℝ) : AEMeasurable (A T) P :=
    (continuous_id.smul continuous_const).measurable.comp_aemeasurable (hs T)
  have hA_ae : ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ A T ω) atTop (𝓝 A₀) :=
    hs_ae.mono fun ω hω ↦ hω.smul tendsto_const_nhds
  have h := tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_ae_real hWZ hA_meas hA_ae
  have heq1 : (fun T ω ↦ (A T ω).toEuclideanLin (W T ω)) = fun T ω ↦ s T ω • W T ω := by
    ext T ω i; simp [A]
  have heq2 : (fun ω' ↦ A₀.toEuclideanLin (Z ω')) = fun ω' ↦ s₀ • Z ω' := by
    ext ω' i; simp [A₀]
  rwa [heq1, heq2] at h

/-- Congruence of the limiting law in `TendstoInDistribution`. -/
lemma tendstoInDistribution_congr_target {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : J) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter J}
    (hX : TendstoInDistribution X l Z₁ P P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₂ P P₂ := by
  have _ : AEMeasurable Z₁ P₁ := hX.aemeasurable_limit
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨hX.forall_aemeasurable, hZ₂, hpm ▸ hX.tendsto⟩

end CramerWoldGaussian

end Papers.arxiv_2107_06658
