module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.StabilityDefs

import PaperLib.Optimization.Control.Controllability.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Stability Necessity Infrastructure: No Spatial Diversity, Canonical Realization, and Bounds

Formalizes the foundational components of Theorem 1(b) of `arXiv:2109.12562v5` under standard
Lean axioms (`StabilityNecessityMain.lean` builds on this module to prove the full necessary
conditions, Theorem 1(b), the error-probability verification lemma, and Example 1):

1. **No spatial diversity and combinatorial equivalence**: `HasNoSpatialDiversity`,
   `stabilityIndex_lt_one_iff_of_noSpatialDiversity`, and `exists_wncsRealization`.
2. **Complex left eigenvector and controllability positivity**:
   `exists_left_eigenvector_norm_eq_matSpectralRadius` and
   `re_star_dotProduct_mulVec_pos_of_isControllable`.
3. **Shock factorization, downlink/uplink peeling, and noise moments**:
   `simRun_eq_closedLoop`, `maskedSimRun_x_obs_factors`, `shrink_downlink_step`,
   `shrink_uplink_step`, and `eta_moments`.

## Main declarations

- `Papers.«arxiv-2109.12562».HasNoSpatialDiversity`,
  `Papers.«arxiv-2109.12562».stabilityIndex_lt_one_iff_of_noSpatialDiversity`,
  `Papers.«arxiv-2109.12562».exists_wncsRealization`.
- `Papers.«arxiv-2109.12562».exists_left_eigenvector_norm_eq_matSpectralRadius`,
  `Papers.«arxiv-2109.12562».re_star_dotProduct_mulVec_pos_of_isControllable`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section III (Theorem 1(b), lines 402–403): `HasNoSpatialDiversity`,
    `stabilityIndex_lt_one_iff_of_noSpatialDiversity`, `exists_wncsRealization`.
  - Self-contained necessity proof infrastructure (detailed proof deferred to [28] in
    `Manuscript.tex:414`): spectral/controllability positivity, downlink/uplink link peeling,
    and Cesàro contradiction.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### No spatial diversity, combinatorial equivalence, and canonical realization -/

section NoSpatialDiversity

/-- Predicate stating that all uplink and downlink links at each frequency channel have identical
packet error (equivalently, packet success) probabilities (`Manuscript.tex:402`). -/
def HasNoSpatialDiversity (net : WncsNetwork) : Prop :=
  ∀ (m : Fin net.M) (i : Fin net.N),
    net.xiS m i = net.xiS m ⟨0, net.hN⟩ ∧ net.xiC m i = net.xiS m ⟨0, net.hN⟩

/-- Definitional unfolding of `HasNoSpatialDiversity`. -/
lemma hasNoSpatialDiversity_def :
    HasNoSpatialDiversity = fun net ↦
      ∀ (m : Fin net.M) (i : Fin net.N),
        net.xiS m i = net.xiS m ⟨0, net.hN⟩ ∧ net.xiC m i = net.xiS m ⟨0, net.hN⟩ := by
  unfold HasNoSpatialDiversity; rfl

/-- Characterization of `HasNoSpatialDiversity` in terms of packet error probabilities
`xiSBar` and `xiCBar`. -/
lemma hasNoSpatialDiversity_iff (net : WncsNetwork) :
    HasNoSpatialDiversity net ↔
      ∀ (m : Fin net.M) (i : Fin net.N),
        net.xiSBar m i = net.xiSBar m ⟨0, net.hN⟩ ∧
          net.xiCBar m i = net.xiSBar m ⟨0, net.hN⟩ := by
  refine forall₂_congr fun m i ↦ ?_
  simp only [WncsNetwork.xiSBar_apply, WncsNetwork.xiCBar_apply, sub_right_inj]

/-- Simplification characterization of `HasNoSpatialDiversity` via `xiS` and `xiC`. -/
@[simp, grind =]
lemma hasNoSpatialDiversity_iff_xiS (net : WncsNetwork) :
    HasNoSpatialDiversity net ↔
      ∀ (m : Fin net.M) (i : Fin net.N),
        net.xiS m i = net.xiS m ⟨0, net.hN⟩ ∧ net.xiC m i = net.xiS m ⟨0, net.hN⟩ := by
  unfold HasNoSpatialDiversity; rfl

/-- Under `HasNoSpatialDiversity`, `stabilityIndex net < 1` is equivalent to every unstable plant
satisfying `ρ(A_i)^2 * min_m xiSBar_{m, i} < 1`. -/
theorem stabilityIndex_lt_one_iff_of_noSpatialDiversity {net : WncsNetwork}
    (hNoDiv : HasNoSpatialDiversity net) :
    stabilityIndex net < 1 ↔
      ∀ i ∈ unstablePlants net,
        plantSpectralRadius (net.plants i) ^ 2 *
          Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiSBar m i) < 1 := by
  have hm_ne : (Finset.univ : Finset (Fin net.M)).Nonempty := ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩
  rw [stabilityIndex_lt_one_iff]
  constructor
  · rintro ⟨F, hF, hbound⟩ i hi
    rw [isUnstablePartition_iff] at hF
    obtain ⟨m, _, him⟩ := Finset.mem_biUnion.mp (hF.2 ▸ hi)
    have hinf_nn : 0 ≤ Finset.univ.inf' hm_ne (fun m' ↦ net.xiSBar m' i) :=
      Finset.le_inf' hm_ne _ fun m' _ ↦ (net.xiSBar_mem_Icc m' i).1
    exact lt_of_le_of_lt (mul_le_mul (le_blockRhoMax him)
      (le_trans (Finset.inf'_le (fun m' ↦ net.xiSBar m' i) (Finset.mem_univ m))
        (le_blockXiBarMax_left him)) hinf_nn (blockRhoMax_nonneg net (F m))) (hbound m ⟨i, him⟩)
  · intro hinst
    let i₀ : Fin net.N := ⟨0, net.hN⟩
    obtain ⟨mStar, _, hmStar⟩ := Finset.exists_mem_eq_inf' hm_ne (fun m ↦ net.xiSBar m i₀)
    let F : Fin net.M → Finset (Fin net.N) :=
      fun m ↦ if m = mStar then unstablePlants net else ∅
    refine ⟨F, (isUnstablePartition_iff net F).mpr ⟨fun m₁ m₂ hne ↦ ?_, ?_⟩, fun m hm ↦ ?_⟩
    · by_cases h₁ : m₁ = mStar
      · simp [F, h₁, show m₂ ≠ mStar from fun h ↦ hne (h₁.trans h.symm)]
      · simp [F, h₁]
    · ext j; simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨m', hm'⟩ ↦ by by_cases h : m' = mStar <;> simp_all,
        fun hj ↦ ⟨mStar, by simpa using hj⟩⟩
    · have hm_eq : m = mStar := by by_contra hne; simp [F, hne] at hm
      rw [hm_eq] at hm ⊢
      have hFm_eq : F mStar = unstablePlants net := ite_eq_left rfl
      rw [hFm_eq] at hm ⊢
      have hxi : blockXiBarMax net mStar (unstablePlants net) ≤ net.xiSBar mStar i₀ := by
        rw [blockXiBarMax_apply, dite_eq_left hm]
        refine Finset.sup'_le hm _ fun i _ ↦ ?_
        obtain ⟨hs, hc⟩ := (hasNoSpatialDiversity_iff net).mp hNoDiv mStar i
        rw [hs, hc, max_self]
      obtain ⟨i_max, hi_max, hi_eq⟩ :=
        Finset.exists_mem_eq_sup' hm (fun i ↦ plantSpectralRadius (net.plants i) ^ 2)
      have hfun : (fun m' ↦ net.xiSBar m' i_max) = (fun m' ↦ net.xiSBar m' i₀) :=
        funext fun m' ↦ ((hasNoSpatialDiversity_iff net).mp hNoDiv m' i_max).1
      calc
        blockRhoMax net (unstablePlants net) * blockXiBarMax net mStar (unstablePlants net)
            ≤ plantSpectralRadius (net.plants i_max) ^ 2 * net.xiSBar mStar i₀ := by
              rw [blockRhoMax_apply, dite_eq_left hm, hi_eq]
              exact mul_le_mul_of_nonneg_left hxi (sq_nonneg _)
        _ = plantSpectralRadius (net.plants i_max) ^ 2 *
              Finset.univ.inf' hm_ne (fun m' ↦ net.xiSBar m' i_max) := by rw [hfun, hmStar]
        _ < 1 := hinst i_max hi_max

end NoSpatialDiversity

/-! ### Existence of canonical `WncsRealization` -/

section CanonicalRealization

private def shiftShockIdx {N M : ℕ} : WncsShockIdx N M → WncsShockIdx N M
  | Sum.inl () => Sum.inl ()
  | Sum.inr (Sum.inl p) => Sum.inr (Sum.inl p)
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => Sum.inr (Sum.inr (Sum.inl (i, k + 1)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))

private lemma shiftShockIdx_injective {N M : ℕ} :
    Function.Injective (shiftShockIdx (N := N) (M := M)) := by
  intro a b h
  rcases a with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩ <;>
    rcases b with ⟨⟩ | ⟨i', k'⟩ | ⟨i', k'⟩ | ⟨m', i', k'⟩ | ⟨m', i', k'⟩ <;>
    simp only [shiftShockIdx, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Nat.add_right_cancel_iff, reduceCtorEq] at h ⊢ <;> tauto

private noncomputable def shockDist (net : WncsNetwork) :
    (idx : WncsShockIdx net.N net.M) → Measure (WncsShockType net idx)
  | Sum.inl () =>
      (Measure.pi fun i : Fin net.N ↦
        ProbabilityTheory.multivariateGaussian 0 (net.plants i).steadyErrCov).map
        (fun z i ↦ ((0 : Fin (net.plants i).n → ℝ), WithLp.ofLp (z i)))
  | Sum.inr (Sum.inl (i, _)) =>
      (ProbabilityTheory.multivariateGaussian 0 (net.plants i).Qw).map WithLp.ofLp
  | Sum.inr (Sum.inr (Sum.inl (i, _))) =>
      (ProbabilityTheory.multivariateGaussian 0 (net.plants i).Qv).map WithLp.ofLp
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, _)))) =>
      ProbabilityTheory.bernoulliMeasure true false ⟨net.xiS m i, net.hxiS m i⟩
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, _)))) =>
      ProbabilityTheory.bernoulliMeasure true false ⟨net.xiC m i, net.hxiC m i⟩

private lemma isProbabilityMeasure_shockDist (net : WncsNetwork)
    (idx : WncsShockIdx net.N net.M) : IsProbabilityMeasure (shockDist net idx) := by
  rcases idx with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩
  · unfold shockDist
    exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun i ↦
      measurable_const.prodMk ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i))
      ).aemeasurable).mpr inferInstance
  · unfold shockDist; exact (Measure.isProbabilityMeasure_map_iff
      (WithLp.measurable_ofLp 2 (Fin (net.plants i).n → ℝ)).aemeasurable).mpr inferInstance
  · unfold shockDist; exact (Measure.isProbabilityMeasure_map_iff
      (WithLp.measurable_ofLp 2 (Fin (net.plants i).p → ℝ)).aemeasurable).mpr inferInstance
  · unfold shockDist; infer_instance
  · unfold shockDist; infer_instance

private lemma hasLaw_toLp_of_map_ofLp {Ω d : Type*} [MeasurableSpace Ω] [Finite d]
    {P : Measure Ω} {Y : Ω → d → ℝ} {μ : Measure (EuclideanSpace ℝ d)}
    (hY : Measurable Y) (hLaw : HasLaw Y (μ.map WithLp.ofLp) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Y ω)) μ P := by
  have := Fintype.ofFinite d
  refine ⟨(WithLp.measurable_toLp 2 _).comp_aemeasurable hY.aemeasurable, ?_⟩
  change P.map (WithLp.toLp 2 ∘ Y) = μ
  rw [← Measure.map_map (WithLp.measurable_toLp 2 _) hY, hLaw.map_eq,
    Measure.map_map (WithLp.measurable_toLp 2 _) (WithLp.measurable_ofLp 2 _),
    show (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ d → _) = id from rfl, Measure.map_id]

private lemma prob_true_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Bool} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hY : Measurable Y)
    (hLaw : HasLaw Y (ProbabilityTheory.bernoulliMeasure true false ⟨p, hp⟩) P) :
    P {ω | Y ω = true} = ENNReal.ofReal p := by
  change P (Y ⁻¹' {true}) = _
  rw [← Measure.map_apply hY (measurableSet_singleton true), hLaw.map_eq,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal hp.1]; rfl

private lemma moments_of_hasLaw_zero_gaussian {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {S : Matrix d d ℝ} (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (ProbabilityTheory.multivariateGaussian 0 S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧
      ProbabilityTheory.vecMean P X = 0 ∧ ProbabilityTheory.vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hS_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω))
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (0 : d → ℝ)) S) P := hLaw
  have hXi : ∀ i : d, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 (S i i).toNNReal) P := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 0) hS (i := i)).hasLaw.comp
      hS_law
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
  ext i j; rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ d ↦ z i) (Y := fun z : EuclideanSpace ℝ d ↦ z j)
    (Z := fun ω ↦ WithLp.toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hS_law.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

/-- Every `WncsNetwork` admits a genuine probability space and `WncsRealization` satisfying
Assumption 1 (`HasBoundedInitEnergy`), built via `ProbabilityTheory.exists_hasLaw_indepFun`. -/
theorem exists_wncsRealization (net : WncsNetwork) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (R : WncsRealization net Ω P),
      HasBoundedInitEnergy R := by
  have : ∀ idx, IsProbabilityMeasure (shockDist net idx) := isProbabilityMeasure_shockDist net
  obtain ⟨Ω, mΩ, P, X, hX_meas, hX_law, hX_indep, hP⟩ :=
    ProbabilityTheory.exists_hasLaw_indepFun (WncsShockType net) (shockDist net)
  let φ : ((j : Fin net.N) → EuclideanSpace ℝ (Fin (net.plants j).n)) →
      WncsShockType net (Sum.inl ()) :=
    fun z j ↦ ((0 : Fin (net.plants j).n → ℝ), WithLp.ofLp (z j))
  have hφ : Measurable φ := Measurable.of_eval fun j ↦ measurable_const.prodMk
    ((WithLp.measurable_ofLp 2 (Fin (net.plants j).n → ℝ)).comp (measurable_pi_apply j))
  have hes0_mom : ∀ i : Fin net.N,
      (∀ j, MemLp (fun ω ↦ (X (Sum.inl ()) ω i).2 j) 2 P) ∧
        ProbabilityTheory.vecMean P (fun ω ↦ (X (Sum.inl ()) ω i).2) = 0 ∧
        ProbabilityTheory.vecCov P (fun ω ↦ (X (Sum.inl ()) ω i).2) =
          (net.plants i).steadyErrCov := by
    intro i; refine moments_of_hasLaw_zero_gaussian (net.plants i).posSemidef_steadyErrCov ?_
    let ψ : WncsShockType net (Sum.inl ()) → EuclideanSpace ℝ (Fin (net.plants i).n) :=
      fun f ↦ WithLp.toLp 2 (f i).2
    have hψ : Measurable ψ :=
      (WithLp.measurable_toLp 2 _).comp (measurable_snd.comp (measurable_pi_apply i))
    refine ⟨hψ.aemeasurable.comp_aemeasurable (hX_meas (Sum.inl ())).aemeasurable, ?_⟩
    change P.map (ψ ∘ X (Sum.inl ())) = _
    rw [← Measure.map_map hψ (hX_meas (Sum.inl ())), (hX_law (Sum.inl ())).map_eq]
    change ((Measure.pi fun j : Fin net.N ↦
      ProbabilityTheory.multivariateGaussian 0 (net.plants j).steadyErrCov).map φ).map ψ = _
    rw [Measure.map_map hψ hφ, show ψ ∘ φ = Function.eval i from rfl]
    exact (MeasureTheory.measurePreserving_eval _ i).map_eq
  have hx0_law : ∀ i : Fin net.N, HasLaw (fun ω ↦ (X (Sum.inl ()) ω i).1) (Measure.dirac 0) P := by
    intro i
    let ψ₀ : WncsShockType net (Sum.inl ()) → (Fin (net.plants i).n → ℝ) := fun f ↦ (f i).1
    have hψ₀ : Measurable ψ₀ := measurable_fst.comp (measurable_pi_apply i)
    refine ⟨hψ₀.aemeasurable.comp_aemeasurable (hX_meas (Sum.inl ())).aemeasurable, ?_⟩
    change P.map (ψ₀ ∘ X (Sum.inl ())) = _
    rw [← Measure.map_map hψ₀ (hX_meas (Sum.inl ())), (hX_law (Sum.inl ())).map_eq]
    change ((Measure.pi fun j : Fin net.N ↦
      ProbabilityTheory.multivariateGaussian 0 (net.plants j).steadyErrCov).map φ).map ψ₀ = _
    rw [Measure.map_map hψ₀ hφ, show ψ₀ ∘ φ = fun _ ↦ 0 from rfl, Measure.map_const,
      measure_univ, one_smul]
  let R : WncsRealization net Ω P :=
    { x0 := fun i ω ↦ (X (Sum.inl ()) ω i).1, es0 := fun i ω ↦ (X (Sum.inl ()) ω i).2,
      w := fun i k ↦ X (Sum.inr (Sum.inl (i, k))),
      v := fun i k ↦ X (Sum.inr (Sum.inr (Sum.inl (i, k)))),
      chS := fun m i k ↦ X (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k))))),
      chC := fun m i k ↦ X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k))))),
      hProb := hP,
      hx0_meas := fun i ↦ measurable_fst.comp ((measurable_pi_apply i).comp (hX_meas (Sum.inl ()))),
      hes0_meas := fun i ↦
        measurable_snd.comp ((measurable_pi_apply i).comp (hX_meas (Sum.inl ()))),
      hes0_L2 := fun i ↦ (hes0_mom i).1, hes0_mean := fun i ↦ (hes0_mom i).2.1,
      hes0_cov := fun i ↦ (hes0_mom i).2.2,
      hw_gauss := fun i k ↦ hasLaw_toLp_of_map_ofLp (hX_meas _) (hX_law _),
      hv_gauss := fun i k ↦ hasLaw_toLp_of_map_ofLp (hX_meas _) (hX_law _),
      hchS_meas := fun m i k ↦ hX_meas (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k))))),
      hchS_prob := fun m i k ↦ prob_true_of_hasLaw_bernoulli (net.hxiS m i) (hX_meas _) (hX_law _),
      hchC_meas := fun m i k ↦ hX_meas (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k))))),
      hchC_prob := fun m i k ↦ prob_true_of_hasLaw_bernoulli (net.hxiC m i) (hX_meas _) (hX_law _),
      hIndep := by
        let g : (idx : WncsShockIdx net.N net.M) →
            WncsShockType net (shiftShockIdx idx) → WncsShockType net idx
          | Sum.inl () => fun f i ↦ ((f i).1, (f i).2)
          | Sum.inr (Sum.inl _) => id | Sum.inr (Sum.inr (Sum.inl _)) => id
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => id
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => id
        have hg : ∀ idx, Measurable (g idx) := by
          intro idx; rcases idx with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩
          · exact Measurable.of_eval fun i ↦
              (measurable_fst.comp (measurable_pi_apply i)).prodMk
                (measurable_snd.comp (measurable_pi_apply i))
          all_goals exact measurable_id
        convert (hX_indep.precomp shiftShockIdx_injective).comp g hg using 1
        funext idx ω; rcases idx with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩ <;> rfl }
  refine ⟨Ω, mΩ, P, R, (hasBoundedInitEnergy_iff_integrable_dotProduct R).mpr fun i ↦ ?_⟩
  exact (hx0_law i).integrable_comp (f := fun x : Fin (net.plants i).n → ℝ ↦ x ⬝ᵥ x)
    (integrable_dirac (by simp))

end CanonicalRealization

/-! ### Complex left eigenvector and noise controllability strict positivity -/

section SpectralAndControllability

/-- Every real square matrix on a nonempty finite index type has a nonzero complex left
eigenvector whose eigenvalue modulus equals `matSpectralRadius A`. -/
theorem exists_left_eigenvector_norm_eq_matSpectralRadius {n : Type*} [Fintype n]
    [Nonempty n] (A : Matrix n n ℝ) :
    ∃ (μ : ℂ) (v : n → ℂ),
      v ≠ 0 ∧ ‖μ‖ = matSpectralRadius A ∧ (A.map Complex.ofRealHom)ᵀ *ᵥ v = μ • v := by
  classical
  open scoped Matrix.Norms.Frobenius in
  let AC : Matrix n n ℂ := A.map Complex.ofRealHom
  obtain ⟨μ, hμ_mem, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ ACᵀ)
  obtain ⟨v, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
  have hnorm : ‖μ‖ = matSpectralRadius A := by
    have htoReal := congrArg ENNReal.toReal hμ_rad
    rw [ENNReal.coe_toReal, coe_nnNorm, Matrix.spectralRadius_transpose] at htoReal
    simpa [matSpectralRadius_apply] using htoReal
  exact ⟨μ, v, hv, hnorm, heig⟩

/-- If `(A, Qw)` is controllable and `Qw` is positive semidefinite, then every nonzero complex
left eigenvector `v` of `A` satisfies `0 < (star v ⬝ᵥ (Qw_C *ᵥ v)).re`. -/
theorem re_star_dotProduct_mulVec_pos_of_isControllable {n : Type*} [Fintype n] [DecidableEq n]
    {A Qw : Matrix n n ℝ} (hCtrl : Matrix.IsControllable A Qw) (hQw : Qw.PosSemidef)
    {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ} (heig : (A.map Complex.ofRealHom)ᵀ *ᵥ v = μ • v) :
    0 < (star v ⬝ᵥ ((Qw.map Complex.ofRealHom) *ᵥ v)).re := by
  let S : Matrix n n ℝ := CFC.sqrt Qw
  have hS_symm : Sᵀ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Qw)).isHermitian.isSymm.eq
  let SC : Matrix n n ℂ := S.map Complex.ofRealHom
  let QwC : Matrix n n ℂ := Qw.map Complex.ofRealHom
  have hQwC_eq : QwC = SC * SC := by
    dsimp [QwC, SC]; rw [← CFC.sqrt_mul_sqrt_self Qw hQw.nonneg, Matrix.map_mul]
  let w : n → ℂ := SC *ᵥ v
  have hquad : (star v ⬝ᵥ (QwC *ᵥ v)).re = ∑ i : n, ‖w i‖ ^ 2 := by
    have hdot : star v ⬝ᵥ (QwC *ᵥ v) = star w ⬝ᵥ w := by
      rw [hQwC_eq, ← mulVec_mulVec, dotProduct_mulVec]
      congr 1; ext j
      simp only [w, vecMul, mulVec, dotProduct, Pi.star_apply, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_mul, Complex.star_def, show SC j i = (S j i : ℂ) from rfl, Complex.conj_ofReal,
        show (S j i : ℂ) = SC i j from by rw [← hS_symm]; rfl, mul_comm]
    rw [hdot]; simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      simpa [mul_comm, Complex.normSq_eq_norm_sq] using Complex.mul_conj (w i)
    change (star (w i) * w i).re = ‖w i‖ ^ 2; rw [hmul, Complex.ofReal_re]
  rcases (show 0 ≤ (star v ⬝ᵥ (QwC *ᵥ v)).re by
      rw [hquad]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have hw0 : w = 0 := by
      have hsum0 : ∑ i : n, ‖w i‖ ^ 2 = 0 := hquad.symm.trans hzero.symm
      ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i
          (Finset.mem_univ i)))
    have hQwCv : QwC *ᵥ v = 0 := by
      rw [hQwC_eq, ← mulVec_mulVec]; change SC *ᵥ w = 0; rw [hw0, mulVec_zero]
    have hQwC_symm : QwCᵀ = QwC := by ext i j; simp [QwC, hQw.isHermitian.isSymm.apply i j]
    let AC : Matrix n n ℂ := A.map Complex.ofRealHom
    have hv_pow : ∀ (k : ℕ) (z : n → ℂ), v ⬝ᵥ ((AC ^ k) *ᵥ z) = μ ^ k * (v ⬝ᵥ z) := by
      intro k; induction k with
      | zero => intro z; simp
      | succ k ih =>
        intro z; rw [pow_succ, ← mulVec_mulVec, ih (AC *ᵥ z), dotProduct_mulVec]
        rw [show v ᵥ* AC = ACᵀ *ᵥ v from by ext i; simp [vecMul, mulVec, dotProduct, mul_comm],
          heig, smul_dotProduct, smul_eq_mul]; ring
    let φ : (n → ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun x ↦ v ⬝ᵥ (fun j ↦ (x j : ℂ))
        map_add' := fun x y ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [dotProduct, Finset.mul_sum, mul_left_comm] }
    have hker : Matrix.reachableSubmodule A Qw ≤ LinearMap.ker φ := by
      rw [Matrix.reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]
      change v ⬝ᵥ (fun j ↦ (((A ^ k * Qw) *ᵥ u) j : ℂ)) = 0
      have hmap : (fun j ↦ (((A ^ k * Qw) *ᵥ u) j : ℂ)) =
          (AC ^ k * QwC) *ᵥ (fun j ↦ (u j : ℂ)) := by
        rw [← show (A ^ k * Qw).map Complex.ofRealHom = AC ^ k * QwC by
          rw [Matrix.map_mul, Matrix.map_pow]]
        ext j; simp [mulVec, dotProduct]
      rw [hmap, ← mulVec_mulVec, hv_pow k]
      have hvQ : v ⬝ᵥ (QwC *ᵥ (fun j ↦ (u j : ℂ))) = 0 := by
        rw [dotProduct_mulVec,
          show v ᵥ* QwC = QwCᵀ *ᵥ v from by ext i; simp [vecMul, mulVec, dotProduct, mul_comm],
          hQwC_symm, hQwCv, zero_dotProduct]
      rw [hvQ, mul_zero]
    rw [Matrix.isControllable_iff] at hCtrl; rw [hCtrl, top_le_iff] at hker
    apply hv; ext j
    have hj : Pi.single j (1 : ℝ) ∈ LinearMap.ker φ := hker ▸ Submodule.mem_top
    simpa [φ, dotProduct, Pi.single_apply, apply_ite Complex.ofReal] using LinearMap.mem_ker.mp hj

end SpectralAndControllability

/-! ### Transparent trajectory recursion, shock factorization, orthogonality, and moments -/

section ShockAndOrthogonality

/-- Indexed family of all independent stochastic primitives of a `WncsRealization`. -/
def necShockFun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) : (idx : WncsShockIdx net.N net.M) → Ω → WncsShockType net idx
  | Sum.inl () => fun ω i ↦ (R.x0 i ω, R.es0 i ω)
  | Sum.inr (Sum.inl (i, k)) => R.w i k
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => R.v i (k + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k)))) => R.chS m i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k)))) => R.chC m i k

/-- Evaluation of `necShockFun` on process noise index. -/
@[simp] lemma necShockFun_w {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    necShockFun R (Sum.inr (Sum.inl (i, k))) = R.w i k := by rfl

lemma aemeasurable_necShockFun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (idx : WncsShockIdx net.N net.M) :
    AEMeasurable (necShockFun R idx) P := by
  rcases idx with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩
  · exact (Measurable.of_eval fun i ↦ (R.hx0_meas i).prodMk (R.hes0_meas i)).aemeasurable
  · exact (WithLp.measurable_ofLp 2 _).comp_aemeasurable (R.hw_gauss i k).aemeasurable
  · exact (WithLp.measurable_ofLp 2 _).comp_aemeasurable (R.hv_gauss i (k + 1)).aemeasurable
  · exact (R.hchS_meas m i k).aemeasurable
  · exact (R.hchC_meas m i k).aemeasurable

/-- Restriction of the stochastic primitives `necShockFun R` to a finite index set `S`. -/
def shockRestr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (S : Finset (WncsShockIdx net.N net.M)) (ω : Ω) :
    (idx : S) → WncsShockType net idx.1 := fun idx ↦ necShockFun R idx.1 ω

/-- Evaluation of `shockRestr` at an index in `S`. -/
@[simp] lemma shockRestr_apply {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (S : Finset (WncsShockIdx net.N net.M)) (ω : Ω) (idx : S) :
    shockRestr R S ω idx = necShockFun R idx.1 ω := by rfl

lemma aemeasurable_shockRestr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (S : Finset (WncsShockIdx net.N net.M)) :
    AEMeasurable (shockRestr R S) P :=
  AEMeasurable.of_eval fun idx ↦ aemeasurable_necShockFun R idx.1

lemma indepFun_shockRestr_singleton {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    {S : Finset (WncsShockIdx net.N net.M)} {idx : WncsShockIdx net.N net.M} (hnot : idx ∉ S) :
    IndepFun (shockRestr R S) (necShockFun R idx) P := by
  have h := R.hIndep.indepFun_finset₀ S {idx} (Finset.disjoint_singleton_right.mpr hnot)
    (aemeasurable_necShockFun R)
  exact h.comp₀ (aemeasurable_shockRestr R S) (aemeasurable_shockRestr R {idx}) aemeasurable_id
    (measurable_pi_apply (⟨idx, Finset.mem_singleton_self idx⟩ :
      ({idx} : Finset (WncsShockIdx net.N net.M)))).aemeasurable

lemma factors_of_subset {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    {S₁ S₂ : Finset (WncsShockIdx net.N net.M)} (hsub : S₁ ⊆ S₂)
    {α : Type*} [MeasurableSpace α] {f : Ω → α}
    (hf : ∃ g : ((idx : S₁) → WncsShockType net idx.1) → α,
      Measurable g ∧ f = g ∘ shockRestr R S₁) :
    ∃ g' : ((idx : S₂) → WncsShockType net idx.1) → α,
      Measurable g' ∧ f = g' ∘ shockRestr R S₂ := by
  obtain ⟨g, hg, rfl⟩ := hf
  let proj : ((idx : S₂) → WncsShockType net idx.1) → ((idx : S₁) → WncsShockType net idx.1) :=
    fun p idx ↦ p (⟨idx.1, hsub idx.2⟩ : S₂)
  exact ⟨g ∘ proj, hg.comp (Measurable.of_eval fun idx ↦
    measurable_pi_apply (⟨idx.1, hsub idx.2⟩ : S₂)), rfl⟩

lemma setFactors_of_subset {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    {S₁ S₂ : Finset (WncsShockIdx net.N net.M)} (hsub : S₁ ⊆ S₂) {s : Set Ω}
    (hs : ∃ A : Set ((idx : S₁) → WncsShockType net idx.1),
      MeasurableSet A ∧ s = shockRestr R S₁ ⁻¹' A) :
    ∃ A' : Set ((idx : S₂) → WncsShockType net idx.1),
      MeasurableSet A' ∧ s = shockRestr R S₂ ⁻¹' A' := by
  obtain ⟨A, hA, rfl⟩ := hs
  let proj : ((idx : S₂) → WncsShockType net idx.1) → ((idx : S₁) → WncsShockType net idx.1) :=
    fun p idx ↦ p (⟨idx.1, hsub idx.2⟩ : S₂)
  exact ⟨proj ⁻¹' A, (Measurable.of_eval fun idx ↦
    measurable_pi_apply (⟨idx.1, hsub idx.2⟩ : S₂)) hA, rfl⟩

lemma nullMeasurableSet_of_setFactors {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : WncsRealization net Ω P}
    {S : Finset (WncsShockIdx net.N net.M)} {s : Set Ω}
    (hs : ∃ A : Set ((idx : S) → WncsShockType net idx.1),
      MeasurableSet A ∧ s = shockRestr R S ⁻¹' A) :
    NullMeasurableSet s P := by
  obtain ⟨A, hA, rfl⟩ := hs; exact (aemeasurable_shockRestr R S).nullMeasurableSet_preimage hA

/-- Transparent simulation state for causal closed-loop trajectories under masked shocks. -/
structure SimState (net : WncsNetwork) where
  /-- Plant states. -/ x : (i : Fin net.N) → Fin (net.plants i).n → ℝ
  /-- Smart-sensor Kalman estimates. -/ xs : (i : Fin net.N) → Fin (net.plants i).n → ℝ
  /-- Controller remote estimates. -/ xhat : (i : Fin net.N) → Fin (net.plants i).n → ℝ
  /-- Actuator control buffer from the previous slot. -/
  bufPrev : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ
  /-- Past controller observations. -/ obs : ℕ → ControllerObs net

private local instance instMeasurableSpaceSimState (net : WncsNetwork) :
    MeasurableSpace (SimState net) :=
  MeasurableSpace.comap (fun st : SimState net ↦ (st.x, st.xs, st.xhat, st.bufPrev, st.obs))
    inferInstance

/-- Single-slot deterministic update of `SimState net`. -/
noncomputable def simStep (net : WncsNetwork) (π : CausalPolicy net) (k : ℕ)
    (st : SimState net) (chS chC : Fin net.M → Fin net.N → Bool)
    (w : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (vNext : (i : Fin net.N) → Fin (net.plants i).p → ℝ) : SimState net :=
  let a := π.choose k (fun t : Fin k ↦ st.obs t)
  let beta : Fin net.N → Bool :=
    fun i ↦ match a.uplinkFreq i with | some m => chS m i | none => false
  let gamma : Fin net.N → Bool :=
    fun i ↦ match a.downlinkFreq i with | some m => chC m i | none => false
  let buf := fun i ↦ if gamma i then predictiveCmd (net.plants i) (st.xhat i)
    else shiftBuffer (net.plants i) (st.bufPrev i)
  let u := fun i ↦ buf i ⟨0, (net.plants i).hv⟩
  let xNext := fun i ↦ (net.plants i).A *ᵥ st.x i + (net.plants i).B *ᵥ u i + w i
  let xhatNext := fun i ↦ if beta i then (net.plants i).A *ᵥ st.xs i + (net.plants i).B *ᵥ u i
    else (net.plants i).A *ᵥ st.xhat i + (net.plants i).B *ᵥ u i
  let xsNext := fun i ↦ let P := net.plants i; let xPred := P.A *ᵥ st.xs i + P.B *ᵥ u i
    let y := P.C *ᵥ xNext i + vNext i; xPred + P.steadyGain *ᵥ (y - P.C *ᵥ xPred)
  { x := xNext, xs := xsNext, xhat := xhatNext, bufPrev := buf,
    obs := fun t ↦ if t = k then fun i ↦ (beta i, gamma i, if beta i then st.xs i else 0)
      else st.obs t }

/-- Trajectory of `SimState net` driven by explicit disturbance and channel sequences. -/
noncomputable def simRun (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (init : (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ))
    (w : ℕ → (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (v : ℕ → (i : Fin net.N) → Fin (net.plants i).p → ℝ)
    (chS chC : ℕ → Fin net.M → Fin net.N → Bool) : ℕ → SimState net
  | 0 => ⟨fun i ↦ (init i).1, fun i ↦ (init i).1 - (init i).2,
      xhat0, buf0, fun _ _ ↦ (false, false, 0)⟩
  | k + 1 =>
    simStep net π k (simRun net π xhat0 buf0 init w v chS chC k) (chS k) (chC k) (w k) (v k)

lemma simStep_def (net : WncsNetwork) (π : CausalPolicy net) (k : ℕ) (st : SimState net)
    (chS chC : Fin net.M → Fin net.N → Bool)
    (w : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (vNext : (i : Fin net.N) → Fin (net.plants i).p → ℝ) :
    simStep net π k st chS chC w vNext =
      let a := π.choose k (fun t : Fin k ↦ st.obs t)
      let beta : Fin net.N → Bool :=
        fun i ↦ match a.uplinkFreq i with | some m => chS m i | none => false
      let gamma : Fin net.N → Bool :=
        fun i ↦ match a.downlinkFreq i with | some m => chC m i | none => false
      let buf := fun i ↦ if gamma i then predictiveCmd (net.plants i) (st.xhat i)
        else shiftBuffer (net.plants i) (st.bufPrev i)
      let u := fun i ↦ buf i ⟨0, (net.plants i).hv⟩
      { x := fun i ↦ (net.plants i).A *ᵥ st.x i + (net.plants i).B *ᵥ u i + w i,
        xs := fun i ↦ let P := net.plants i; let xPred := P.A *ᵥ st.xs i + P.B *ᵥ u i
          let y := P.C *ᵥ ((net.plants i).A *ᵥ st.x i + (net.plants i).B *ᵥ u i + w i) + vNext i
          xPred + P.steadyGain *ᵥ (y - P.C *ᵥ xPred),
        xhat := fun i ↦ if beta i then (net.plants i).A *ᵥ st.xs i + (net.plants i).B *ᵥ u i
          else (net.plants i).A *ᵥ st.xhat i + (net.plants i).B *ᵥ u i,
        bufPrev := buf,
        obs := fun t ↦ if t = k then fun i ↦ (beta i, gamma i, if beta i then st.xs i else 0)
          else st.obs t } := by unfold simStep; rfl

@[simp]
lemma simRun_zero (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (init : (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ))
    (w : ℕ → (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (v : ℕ → (i : Fin net.N) → Fin (net.plants i).p → ℝ)
    (chS chC : ℕ → Fin net.M → Fin net.N → Bool) :
    simRun net π xhat0 buf0 init w v chS chC 0 =
      ⟨fun i ↦ (init i).1, fun i ↦ (init i).1 - (init i).2,
        xhat0, buf0, fun _ _ ↦ (false, false, 0)⟩ := by rfl

@[simp]
lemma simRun_succ (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (init : (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ))
    (w : ℕ → (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (v : ℕ → (i : Fin net.N) → Fin (net.plants i).p → ℝ)
    (chS chC : ℕ → Fin net.M → Fin net.N → Bool) (k : ℕ) :
    simRun net π xhat0 buf0 init w v chS chC (k + 1) =
      simStep net π k (simRun net π xhat0 buf0 init w v chS chC k)
        (chS k) (chC k) (w k) (v k) := by rfl

lemma simRun_congr (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (init₁ init₂ : (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ))
    (w₁ w₂ : ℕ → (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (v₁ v₂ : ℕ → (i : Fin net.N) → Fin (net.plants i).p → ℝ)
    (chS₁ chS₂ chC₁ chC₂ : ℕ → Fin net.M → Fin net.N → Bool)
    {k : ℕ} (hinit : init₁ = init₂) (hw : ∀ t < k, w₁ t = w₂ t) (hv : ∀ t < k, v₁ t = v₂ t)
    (hS : ∀ t < k, chS₁ t = chS₂ t) (hC : ∀ t < k, chC₁ t = chC₂ t) :
    simRun net π xhat0 buf0 init₁ w₁ v₁ chS₁ chC₁ k =
      simRun net π xhat0 buf0 init₂ w₂ v₂ chS₂ chC₂ k := by
  induction k with
  | zero => simp [simRun, hinit]
  | succ k ih =>
    simp only [simRun]
    rw [ih (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hv t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hS t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hC t (Nat.lt_succ_of_lt ht)),
      hw k (Nat.lt_succ_self k), hv k (Nat.lt_succ_self k),
      hS k (Nat.lt_succ_self k), hC k (Nat.lt_succ_self k)]

lemma simRun_eq_closedLoop {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ω : Ω) (k : ℕ) :
    let run := simRun net π xhat0 buf0 (fun j ↦ (R.x0 j ω, R.es0 j ω))
      (fun t j ↦ R.w j t ω) (fun t j ↦ R.v j (t + 1) ω)
      (fun t m j ↦ R.chS m j t ω) (fun t m j ↦ R.chC m j t ω)
    (∀ i, (run k).x i = clPlant π R xhat0 buf0 i k ω) ∧
    (∀ i, (run k).xs i = clSensorEst π R xhat0 buf0 i k ω) ∧
    (∀ i, (run k).xhat i = clRemoteEst π R xhat0 buf0 i k ω) ∧
    (∀ t < k, (run k).obs t = (clState π R xhat0 buf0 ω k).obs t) ∧
    (∀ i, (run k).bufPrev i = if k = 0 then buf0 i else clBuf π R xhat0 buf0 i (k - 1) ω) := by
  dsimp only
  let run := simRun net π xhat0 buf0 (fun j ↦ (R.x0 j ω, R.es0 j ω))
    (fun t j ↦ R.w j t ω) (fun t j ↦ R.v j (t + 1) ω)
    (fun t m j ↦ R.chS m j t ω) (fun t m j ↦ R.chC m j t ω)
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun t ht ↦ (Nat.not_lt_zero t ht).elim,
      fun _ ↦ (ite_eq_left rfl).symm⟩
    · rw [clPlant_eq_plantState, plantState_zero]; rfl
    · rw [clSensorEst_eq_sensorEstimate, sensorEstimate_zero]; rfl
    · rw [clRemoteEst_eq_remoteEstimate, remoteEstimate_zero]; rfl
  | succ k ih =>
    obtain ⟨hxk, hxsk, hxhatk, hobsk, hbufk⟩ := ih
    have hrun1 : run (k + 1) = simStep net π k (run k)
        (fun m j ↦ R.chS m j k ω) (fun m j ↦ R.chC m j k ω)
        (fun j ↦ R.w j k ω) (fun j ↦ R.v j (k + 1) ω) := rfl
    have hact : π.choose k (fun t : Fin k ↦ (run k).obs t) = clAction π R xhat0 buf0 k ω := by
      rw [clAction_def]; congr 1; funext t; exact hobsk t.1 t.2
    have hbeta : ∀ i, (match (clAction π R xhat0 buf0 k ω).uplinkFreq i with
        | some m => R.chS m i k ω | none => false) = clBeta π R xhat0 buf0 i k ω := fun i ↦ by
      rw [clBeta_def]; cases (clAction π R xhat0 buf0 k ω).uplinkFreq i <;> rfl
    have hgamma : ∀ i, (match (clAction π R xhat0 buf0 k ω).downlinkFreq i with
        | some m => R.chC m i k ω | none => false) = clGamma π R xhat0 buf0 i k ω := fun i ↦ by
      rw [clGamma_def]; cases (clAction π R xhat0 buf0 k ω).downlinkFreq i <;> rfl
    have hbuf : ∀ i, (run (k + 1)).bufPrev i = clBuf π R xhat0 buf0 i k ω := fun i ↦ by
      rw [hrun1]; dsimp only [simStep]; simp only [hact, hgamma i]
      rw [hxhatk i, clBuf_eq_controlBuffer]
      rcases k with _ | k
      · rw [controlBuffer_zero, hbufk i]; simp [clRemoteEst_eq_remoteEstimate, remoteEstimate_zero]
      · rw [controlBuffer_succ, hbufk i, clBuf_eq_controlBuffer]; simp
    have hu : ∀ i, (run (k + 1)).bufPrev i ⟨0, (net.plants i).hv⟩ =
        clControl π R xhat0 buf0 i k ω := fun i ↦ by
      rw [hbuf i, clControl_eq_appliedControl, appliedControl_apply, clBuf_eq_controlBuffer]
    have hxNext : ∀ i, (run (k + 1)).x i = clPlant π R xhat0 buf0 i (k + 1) ω := fun i ↦ by
      rw [hrun1]; dsimp only [simStep]
      change (net.plants i).A *ᵥ (run k).x i +
        (net.plants i).B *ᵥ ((run (k + 1)).bufPrev i ⟨0, (net.plants i).hv⟩) + R.w i k ω = _
      rw [hxk i, hu i, clPlant_eq_plantState π R xhat0 buf0 i (k + 1), plantState_succ,
        ← clPlant_eq_plantState]
    refine ⟨hxNext, fun i ↦ ?_, fun i ↦ ?_, fun t ht ↦ ?_, fun i ↦ by
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]; exact hbuf i⟩
    · change (run (k + 1)).xs i = _; rw [hrun1]; dsimp only [simStep]
      change (net.plants i).A *ᵥ (run k).xs i +
          (net.plants i).B *ᵥ (run (k + 1)).bufPrev i ⟨0, (net.plants i).hv⟩ +
          (net.plants i).steadyGain *ᵥ ((net.plants i).C *ᵥ (run (k + 1)).x i + R.v i (k + 1) ω -
            (net.plants i).C *ᵥ ((net.plants i).A *ᵥ (run k).xs i +
              (net.plants i).B *ᵥ (run (k + 1)).bufPrev i ⟨0, (net.plants i).hv⟩)) = _
      rw [hxsk i, hu i, hxNext i, clSensorEst_eq_sensorEstimate π R xhat0 buf0 i (k + 1),
        sensorEstimate_succ, ← clSensorEst_eq_sensorEstimate, ← clPlant_eq_plantState]
    · change (run (k + 1)).xhat i = _; rw [hrun1]; dsimp only [simStep]
      change (if (match (π.choose k (fun t : Fin k ↦ (run k).obs t)).uplinkFreq i with
            | some m => R.chS m i k ω | none => false) = true then
          (net.plants i).A *ᵥ (run k).xs i +
            (net.plants i).B *ᵥ ((run (k + 1)).bufPrev i ⟨0, (net.plants i).hv⟩)
        else (net.plants i).A *ᵥ (run k).xhat i +
            (net.plants i).B *ᵥ ((run (k + 1)).bufPrev i ⟨0, (net.plants i).hv⟩)) = _
      simp only [hact, hbeta i]
      rw [hxsk i, hxhatk i, hu i, clRemoteEst_eq_remoteEstimate π R xhat0 buf0 i (k + 1),
        remoteEstimate_succ, ← clSensorEst_eq_sensorEstimate, ← clRemoteEst_eq_remoteEstimate]
    · change (run (k + 1)).obs t = _; rw [hrun1]; dsimp only [simStep]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · simp only [hlt.ne, ↓reduceIte]
        rw [hobsk t hlt, clState_obs_lt π R xhat0 buf0 ω hlt, clState_obs_lt π R xhat0 buf0 ω ht]
      · rw [clState_obs_lt π R xhat0 buf0 ω ht]
        simp only [↓reduceIte]; funext i
        simp only [hact, hbeta i, hgamma i]
        by_cases h : clBeta π R xhat0 buf0 i t ω = true
        · simp only [h, ↓reduceIte]; dsimp only [run]; rw [hxsk i]
        · simp [h]

private lemma measurable_freqBool {net : WncsNetwork} {α : Type*} [MeasurableSpace α]
    (actAt : α → SchedAction net.N net.M)
    (ha : let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤; Measurable actAt)
    (freq : SchedAction net.N net.M → Option (Fin net.M))
    (f : α → Fin net.M → Bool) (hf : Measurable f) :
    Measurable (fun a ↦ match freq (actAt a) with | some m => f a m | none => false) := by
  let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
  let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
  refine measurable_to_countable fun a ↦ ?_
  let b := match freq (actAt a) with | some m => f a m | none => false
  have hset : ((fun x ↦ match freq (actAt x) with | some m => f x m | none => false) ⁻¹' {b}) =
      ⋃ act : SchedAction net.N net.M, {x | actAt x = act} ∩
        match freq act with | some m => {x | f x m = b} | none => {x | false = b} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hx ↦ ⟨actAt x, rfl, ?_⟩, fun ⟨act, hact, hx⟩ ↦ ?_⟩
    · cases h : freq (actAt x) <;> simpa [h] using hx
    · subst hact; cases h : freq (actAt x) <;> simpa [h] using hx
  rw [hset]
  refine MeasurableSet.iUnion fun act ↦ (ha (measurableSet_singleton act)).inter ?_
  rcases freq act with _ | m
  · by_cases hb : false = b <;> simp [hb]
  · exact ((measurable_pi_apply m).comp hf) (measurableSet_singleton b)

private lemma measurable_mulVec_apply {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) {α : Type*} [MeasurableSpace α] {f : α → m → ℝ}
    (hf : Measurable f) : Measurable (fun a ↦ M *ᵥ f a) :=
  Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const (a := M i j)).mul ((measurable_pi_apply j).comp hf)

private lemma measurable_simState_mk {net : WncsNetwork} {α : Type*} [MeasurableSpace α]
    {fx fxs fxhat : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ}
    {fbuf : α → (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ}
    {fobs : α → ℕ → ControllerObs net} (hx : Measurable fx) (hxs : Measurable fxs)
    (hxhat : Measurable fxhat) (hbuf : Measurable fbuf) (hobs : Measurable fobs) :
    Measurable (fun a ↦ SimState.mk (fx a) (fxs a) (fxhat a) (fbuf a) (fobs a)) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceSimState, MeasurableSpace.comap_comp]
  exact (hx.prodMk (hxs.prodMk (hxhat.prodMk (hbuf.prodMk hobs)))).comap_le

private lemma measurable_simState_tuple {net : WncsNetwork} :
    Measurable (fun st : SimState net ↦ (st.x, st.xs, st.xhat, st.bufPrev, st.obs)) :=
  Measurable.of_comap_le le_rfl

private lemma measurable_simStep {net : WncsNetwork} (π : CausalPolicy net) (k : ℕ)
    {α : Type*} [MeasurableSpace α]
    {fst : α → SimState net} {fS fC : α → Fin net.M → Fin net.N → Bool}
    {fw : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ}
    {fv : α → (i : Fin net.N) → Fin (net.plants i).p → ℝ}
    (hst : Measurable fst) (hS : Measurable fS) (hC : Measurable fC)
    (hw : Measurable fw) (hv : Measurable fv) :
    Measurable (fun a ↦ simStep net π k (fst a) (fS a) (fC a) (fw a) (fv a)) := by
  let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
  let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
  have hx_st : Measurable (fun st : SimState net ↦ st.x) :=
    measurable_fst.comp measurable_simState_tuple
  have hxs_st : Measurable (fun st : SimState net ↦ st.xs) :=
    (measurable_fst.comp measurable_snd).comp measurable_simState_tuple
  have hxhat_st : Measurable (fun st : SimState net ↦ st.xhat) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_simState_tuple
  have hbuf_st : Measurable (fun st : SimState net ↦ st.bufPrev) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
      measurable_simState_tuple
  have hobs_st : Measurable (fun st : SimState net ↦ st.obs) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
      measurable_simState_tuple
  let actAt : α → SchedAction net.N net.M := fun a ↦ π.choose k fun t : Fin k ↦ (fst a).obs t
  have ha : Measurable actAt := measurable_to_countable fun a ↦
    (π.measurable_choose k (actAt a)).preimage
      (Measurable.of_eval fun t ↦ (measurable_pi_apply (t : ℕ)).comp (hobs_st.comp hst))
  let betaAt : α → Fin net.N → Bool := fun a i ↦
    match (actAt a).uplinkFreq i with | some m => fS a m i | none => false
  let gammaAt : α → Fin net.N → Bool := fun a i ↦
    match (actAt a).downlinkFreq i with | some m => fC a m i | none => false
  have hbeta : Measurable betaAt := Measurable.of_eval fun i ↦ measurable_freqBool actAt ha
    (fun a ↦ a.uplinkFreq i) (fun a m ↦ fS a m i)
    (Measurable.of_eval fun m ↦ (measurable_pi_apply i).comp ((measurable_pi_apply m).comp hS))
  have hgamma : Measurable gammaAt := Measurable.of_eval fun i ↦ measurable_freqBool actAt ha
    (fun a ↦ a.downlinkFreq i) (fun a m ↦ fC a m i)
    (Measurable.of_eval fun m ↦ (measurable_pi_apply i).comp ((measurable_pi_apply m).comp hC))
  let bufAt : α → (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ :=
    fun a i ↦ if gammaAt a i then predictiveCmd (net.plants i) ((fst a).xhat i)
      else shiftBuffer (net.plants i) ((fst a).bufPrev i)
  have hbuf : Measurable bufAt := by
    refine Measurable.of_eval fun i ↦ Measurable.ite
      (((measurable_pi_apply i).comp hgamma) (measurableSet_singleton true)) ?_ ?_
    · refine Measurable.of_eval fun j ↦ ?_
      simp only [predictiveCmd_apply]
      exact measurable_mulVec_apply _ ((measurable_pi_apply i).comp (hxhat_st.comp hst))
    · refine Measurable.of_eval fun j ↦ ?_
      simp only [shiftBuffer_apply]; split_ifs with h
      · exact (measurable_pi_apply ⟨(j : ℕ) + 1, h⟩).comp
          ((measurable_pi_apply i).comp (hbuf_st.comp hst))
      · exact measurable_const
  let idx0 (i : Fin net.N) : Fin (net.plants i).v := ⟨0, (net.plants i).hv⟩
  let uAt : α → (i : Fin net.N) → Fin (net.plants i).m → ℝ := fun a i ↦ bufAt a i (idx0 i)
  have hu : Measurable uAt := Measurable.of_eval fun i ↦
    (measurable_pi_apply (idx0 i)).comp ((measurable_pi_apply i).comp hbuf)
  let xNextAt : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun a i ↦
    (net.plants i).A *ᵥ (fst a).x i + (net.plants i).B *ᵥ uAt a i + fw a i
  have hxNext : Measurable xNextAt := Measurable.of_eval fun i ↦
    ((measurable_mulVec_apply _ ((measurable_pi_apply i).comp (hx_st.comp hst))).add
      (measurable_mulVec_apply _ ((measurable_pi_apply i).comp hu))).add
      ((measurable_pi_apply i).comp hw)
  let xhatNextAt : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun a i ↦
    if betaAt a i then (net.plants i).A *ᵥ (fst a).xs i + (net.plants i).B *ᵥ uAt a i
    else (net.plants i).A *ᵥ (fst a).xhat i + (net.plants i).B *ᵥ uAt a i
  have hxhatNext : Measurable xhatNextAt := Measurable.of_eval fun i ↦ Measurable.ite
    (((measurable_pi_apply i).comp hbeta) (measurableSet_singleton true))
    ((measurable_mulVec_apply _ ((measurable_pi_apply i).comp (hxs_st.comp hst))).add
      (measurable_mulVec_apply _ ((measurable_pi_apply i).comp hu)))
    ((measurable_mulVec_apply _ ((measurable_pi_apply i).comp (hxhat_st.comp hst))).add
      (measurable_mulVec_apply _ ((measurable_pi_apply i).comp hu)))
  let xsNextAt : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun a i ↦
    let P := net.plants i; let xPred := P.A *ᵥ (fst a).xs i + P.B *ᵥ uAt a i
    let y := P.C *ᵥ xNextAt a i + fv a i; xPred + P.steadyGain *ᵥ (y - P.C *ᵥ xPred)
  have hxsNext : Measurable xsNextAt := Measurable.of_eval fun i ↦ by
    have hxPred : Measurable (fun a ↦
        (net.plants i).A *ᵥ (fst a).xs i + (net.plants i).B *ᵥ uAt a i) :=
      (measurable_mulVec_apply _ ((measurable_pi_apply i).comp (hxs_st.comp hst))).add
        (measurable_mulVec_apply _ ((measurable_pi_apply i).comp hu))
    have hy : Measurable (fun a ↦ (net.plants i).C *ᵥ xNextAt a i + fv a i) :=
      (measurable_mulVec_apply _ ((measurable_pi_apply i).comp hxNext)).add
        ((measurable_pi_apply i).comp hv)
    exact hxPred.add (measurable_mulVec_apply _ (hy.sub (measurable_mulVec_apply _ hxPred)))
  let obsNextAt : α → ℕ → ControllerObs net := fun a t ↦
    if t = k then fun i ↦ (betaAt a i, gammaAt a i, if betaAt a i then (fst a).xs i else 0)
    else (fst a).obs t
  have hobsNext : Measurable obsNextAt := Measurable.of_eval fun t ↦ by
    by_cases htk : t = k
    · simp only [obsNextAt, htk, ↓reduceIte]
      exact Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp hbeta).prodMk
        (((measurable_pi_apply i).comp hgamma).prodMk (Measurable.ite
          (((measurable_pi_apply i).comp hbeta) (measurableSet_singleton true))
          ((measurable_pi_apply i).comp (hxs_st.comp hst)) measurable_const))
    · simp only [obsNextAt, htk, ↓reduceIte]; exact (measurable_pi_apply t).comp (hobs_st.comp hst)
  exact measurable_simState_mk hxNext hxsNext hxhatNext hbuf hobsNext

private lemma measurable_simRun {net : WncsNetwork} (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {α : Type*} [MeasurableSpace α]
    {finit : α → (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ)}
    {fw : ℕ → α → (i : Fin net.N) → Fin (net.plants i).n → ℝ}
    {fv : ℕ → α → (i : Fin net.N) → Fin (net.plants i).p → ℝ}
    {fS fC : ℕ → α → Fin net.M → Fin net.N → Bool}
    (hinit : Measurable finit) (hw : ∀ t, Measurable (fw t)) (hv : ∀ t, Measurable (fv t))
    (hS : ∀ t, Measurable (fS t)) (hC : ∀ t, Measurable (fC t)) (k : ℕ) :
    Measurable (fun a ↦ simRun net π xhat0 buf0 (finit a) (fun t ↦ fw t a)
      (fun t ↦ fv t a) (fun t ↦ fS t a) (fun t ↦ fC t a) k) := by
  induction k with
  | zero =>
    exact measurable_simState_mk
      (Measurable.of_eval fun i ↦ measurable_fst.comp ((measurable_pi_apply i).comp hinit))
      (Measurable.of_eval fun i ↦ (measurable_fst.comp ((measurable_pi_apply i).comp hinit)).sub
        (measurable_snd.comp ((measurable_pi_apply i).comp hinit)))
      measurable_const measurable_const measurable_const
  | succ k ih => exact measurable_simStep π k ih (hS k) (hC k) (hw k) (hv k)

private lemma maskedSimRun_factors {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (S : Finset (WncsShockIdx net.N net.M)) (maskW maskV : ℕ → Fin net.N → Bool)
    (hinit : Sum.inl () ∈ S)
    (hW : ∀ t < k, ∀ j, maskW t j = true →
      (Sum.inr (Sum.inl (j, t)) : WncsShockIdx net.N net.M) ∈ S)
    (hV : ∀ t < k, ∀ j, maskV t j = true →
      (Sum.inr (Sum.inr (Sum.inl (j, t))) : WncsShockIdx net.N net.M) ∈ S)
    (hS : ∀ t < k, ∀ m j,
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j, t)))) : WncsShockIdx net.N net.M) ∈ S)
    (hC : ∀ t < k, ∀ m j,
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, j, t)))) : WncsShockIdx net.N net.M) ∈ S) :
    ∃ f : ((idx : S) → WncsShockType net idx.1) → SimState net, Measurable f ∧
      (fun ω ↦ simRun net π xhat0 buf0 (fun j ↦ (R.x0 j ω, R.es0 j ω))
        (fun t j ↦ if maskW t j then R.w j t ω else 0)
        (fun t j ↦ if maskV t j then R.v j (t + 1) ω else 0)
        (fun t m j ↦ R.chS m j t ω) (fun t m j ↦ R.chC m j t ω) k) = f ∘ shockRestr R S := by
  classical
  let fInit : ((idx : S) → WncsShockType net idx.1) →
      (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ) :=
    fun p ↦ p (⟨Sum.inl (), hinit⟩ : S)
  let fw : ℕ → ((idx : S) → WncsShockType net idx.1) → (i : Fin net.N) → Fin (net.plants i).n → ℝ :=
    fun t p j ↦ if h : maskW t j = true ∧ (Sum.inr (Sum.inl (j, t)) : WncsShockIdx net.N net.M) ∈ S
      then p (⟨Sum.inr (Sum.inl (j, t)), h.2⟩ : S) else 0
  let fv : ℕ → ((idx : S) → WncsShockType net idx.1) → (i : Fin net.N) → Fin (net.plants i).p → ℝ :=
    fun t p j ↦ if h : maskV t j = true ∧
        (Sum.inr (Sum.inr (Sum.inl (j, t))) : WncsShockIdx net.N net.M) ∈ S
      then p (⟨Sum.inr (Sum.inr (Sum.inl (j, t))), h.2⟩ : S) else 0
  let fS : ℕ → ((idx : S) → WncsShockType net idx.1) → Fin net.M → Fin net.N → Bool :=
    fun t p m j ↦ if h : (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j, t)))) :
        WncsShockIdx net.N net.M) ∈ S
      then p (⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j, t)))), h⟩ : S) else false
  let fC : ℕ → ((idx : S) → WncsShockType net idx.1) → Fin net.M → Fin net.N → Bool :=
    fun t p m j ↦ if h : (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, j, t)))) :
        WncsShockIdx net.N net.M) ∈ S
      then p (⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, j, t)))), h⟩ : S) else false
  have hfInit : Measurable fInit := measurable_pi_apply _
  have hfw : ∀ t, Measurable (fw t) := fun t ↦ Measurable.of_eval fun j ↦ by
    dsimp [fw]; split_ifs; exacts [measurable_pi_apply _, measurable_const]
  have hfv : ∀ t, Measurable (fv t) := fun t ↦ Measurable.of_eval fun j ↦ by
    dsimp [fv]; split_ifs; exacts [measurable_pi_apply _, measurable_const]
  have hfS : ∀ t, Measurable (fS t) := fun t ↦ Measurable.of_eval fun m ↦
    Measurable.of_eval fun j ↦ by
      dsimp [fS]; split_ifs; exacts [measurable_pi_apply _, measurable_const]
  have hfC : ∀ t, Measurable (fC t) := fun t ↦ Measurable.of_eval fun m ↦
    Measurable.of_eval fun j ↦ by
      dsimp [fC]; split_ifs; exacts [measurable_pi_apply _, measurable_const]
  refine ⟨fun p ↦ simRun net π xhat0 buf0 (fInit p) (fun t ↦ fw t p) (fun t ↦ fv t p)
      (fun t ↦ fS t p) (fun t ↦ fC t p) k,
    measurable_simRun π xhat0 buf0 hfInit hfw hfv hfS hfC k, ?_⟩
  ext1; rename_i ω; dsimp only [Function.comp_apply]
  refine simRun_congr net π xhat0 buf0 _ _ _ _ _ _ _ _ _ _ rfl ?_ ?_ ?_ ?_
  · intro t ht; ext j; by_cases h : maskW t j = true <;>
      simp [fw, h, (fun h' ↦ hW t ht j h'), shockRestr, necShockFun]
  · intro t ht; ext j; by_cases h : maskV t j = true <;>
      simp [fv, h, (fun h' ↦ hV t ht j h'), shockRestr, necShockFun]
  · intro t ht; ext m j; simp [fS, hS t ht m j, shockRestr, necShockFun]
  · intro t ht; ext m j; simp [fC, hC t ht m j, shockRestr, necShockFun]

lemma maskedSimRun_x_obs_factors {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) (S : Finset (WncsShockIdx net.N net.M))
    (maskW maskV : ℕ → Fin net.N → Bool) (hinit : Sum.inl () ∈ S)
    (hW : ∀ t < k, ∀ j, maskW t j = true →
      (Sum.inr (Sum.inl (j, t)) : WncsShockIdx net.N net.M) ∈ S)
    (hV : ∀ t < k, ∀ j, maskV t j = true →
      (Sum.inr (Sum.inr (Sum.inl (j, t))) : WncsShockIdx net.N net.M) ∈ S)
    (hS : ∀ t < k, ∀ m j,
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, j, t)))) : WncsShockIdx net.N net.M) ∈ S)
    (hC : ∀ t < k, ∀ m j,
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, j, t)))) : WncsShockIdx net.N net.M) ∈ S) :
    (∃ fx : ((idx : S) → WncsShockType net idx.1) → Fin (net.plants i).n → ℝ,
      Measurable fx ∧ (fun ω ↦ (simRun net π xhat0 buf0 (fun j ↦ (R.x0 j ω, R.es0 j ω))
        (fun t j ↦ if maskW t j then R.w j t ω else 0)
        (fun t j ↦ if maskV t j then R.v j (t + 1) ω else 0)
        (fun t m j ↦ R.chS m j t ω) (fun t m j ↦ R.chC m j t ω) k).x i) =
          fx ∘ shockRestr R S) ∧
    (∃ fobs : ((idx : S) → WncsShockType net idx.1) → Fin k → ControllerObs net,
      Measurable fobs ∧ (fun ω (t : Fin k) ↦ (simRun net π xhat0 buf0
        (fun j ↦ (R.x0 j ω, R.es0 j ω)) (fun t j ↦ if maskW t j then R.w j t ω else 0)
        (fun t j ↦ if maskV t j then R.v j (t + 1) ω else 0)
        (fun t m j ↦ R.chS m j t ω) (fun t m j ↦ R.chC m j t ω) k).obs t) =
          fobs ∘ shockRestr R S) := by
  obtain ⟨g, hg, hEq⟩ := maskedSimRun_factors π R xhat0 buf0 k S maskW maskV hinit hW hV hS hC
  refine ⟨⟨fun p ↦ (g p).x i, ((measurable_pi_apply i).comp
    (measurable_fst.comp measurable_simState_tuple)).comp hg, ?_⟩,
    ⟨fun p (t : Fin k) ↦ (g p).obs t, Measurable.of_eval fun t ↦ (measurable_pi_apply (t : ℕ)).comp
      (((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
        measurable_simState_tuple).comp hg), ?_⟩⟩
  · ext ω j; exact congrArg (fun fn ↦ (fn ω).x i j) hEq
  · funext ω t; exact congrArg (fun fn ↦ (fn ω).obs t) hEq

private lemma clState_factors_past {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ) (k : ℕ) :
    ∃ f : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → SimState net, Measurable f ∧
      (fun ω ↦ simRun net π xhat0 buf0 (fun j ↦ (R.x0 j ω, R.es0 j ω))
        (fun t j ↦ R.w j t ω) (fun t j ↦ R.v j (t + 1) ω)
        (fun t m j ↦ R.chS m j t ω) (fun t m j ↦ R.chC m j t ω) k) =
        f ∘ shockRestr R (pastShockIndices net k) := by
  simpa using maskedSimRun_factors π R xhat0 buf0 k (pastShockIndices net k)
    (fun _ _ ↦ true) (fun _ _ ↦ true) (mem_pastShockIndices_init net k)
    (fun _ ht j _ ↦ mem_pastShockIndices_w j ht) (fun _ ht j _ ↦ mem_pastShockIndices_v j ht)
    (fun _ ht m j ↦ mem_pastShockIndices_chS m j ht)
    (fun _ ht m j ↦ mem_pastShockIndices_chC m j ht)

lemma clPlant_factors_past {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) :
    ∃ f : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → Fin (net.plants i).n → ℝ,
      Measurable f ∧
      (fun ω ↦ clPlant π R xhat0 buf0 i k ω) = f ∘ shockRestr R (pastShockIndices net k) := by
  obtain ⟨g, hg, hEq⟩ := clState_factors_past π R xhat0 buf0 k
  refine ⟨fun p ↦ (g p).x i,
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_simState_tuple)).comp hg, ?_⟩
  ext ω j; rw [← (simRun_eq_closedLoop π R xhat0 buf0 ω k).1 i]
  exact congrArg (fun fn ↦ (fn ω).x i j) hEq

lemma clAction_factors_past {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ) (k : ℕ) :
    let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
    ∃ f : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → SchedAction net.N net.M,
      Measurable f ∧
      (fun ω ↦ clAction π R xhat0 buf0 k ω) = f ∘ shockRestr R (pastShockIndices net k) := by
  let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
  let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
  obtain ⟨g, hg, hEq⟩ := clState_factors_past π R xhat0 buf0 k
  have hobs_fin : Measurable (fun p (t : Fin k) ↦ (g p).obs t) :=
    Measurable.of_eval fun t ↦ (measurable_pi_apply (t : ℕ)).comp
      (((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
        measurable_simState_tuple).comp hg)
  let f : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → SchedAction net.N net.M :=
    fun p ↦ π.choose k fun t : Fin k ↦ (g p).obs t
  refine ⟨f, measurable_to_countable fun p ↦ (π.measurable_choose k (f p)).preimage hobs_fin, ?_⟩
  ext1; rename_i ω; rw [clAction_def]; dsimp [f]; congr 1; funext t
  rw [← (simRun_eq_closedLoop π R xhat0 buf0 ω k).2.2.2.1 t.1 t.2]
  exact congrArg (fun fn ↦ (fn ω).obs t) hEq

private lemma clLink_factors_of_mem {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {S : Finset (WncsShockIdx net.N net.M)} {s : ℕ} (hpast : pastShockIndices net s ⊆ S)
    (freq : SchedAction net.N net.M → Option (Fin net.M))
    (wIdx : Fin net.M → WncsShockIdx net.N net.M) (hw : ∀ m, wIdx m ∈ S) (ind : Ω → Bool)
    (toBool : (m : Fin net.M) → WncsShockType net (wIdx m) → Bool)
    (htb : ∀ m, Measurable (toBool m))
    (hind : ∀ ω, ind ω = match freq (clAction π R xhat0 buf0 s ω) with
      | some m => toBool m (necShockFun R (wIdx m) ω) | none => false) :
    ∃ f : ((idx : S) → WncsShockType net idx.1) → Bool,
      Measurable f ∧ ind = f ∘ shockRestr R S := by
  let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
  obtain ⟨fa, hfa, haEq⟩ := factors_of_subset R hpast (clAction_factors_past π R xhat0 buf0 s)
  let getB : ((idx : S) → WncsShockType net idx.1) → Fin net.M → Bool :=
    fun p m ↦ toBool m (p (⟨wIdx m, hw m⟩ : S))
  have hgetB : Measurable getB :=
    Measurable.of_eval fun m ↦ (htb m).comp (measurable_pi_apply (⟨wIdx m, hw m⟩ : S))
  refine ⟨fun p ↦ match freq (fa p) with | some m => getB p m | none => false,
    measurable_freqBool fa hfa freq getB hgetB, ?_⟩
  ext ω; rw [hind ω]
  have hactω : clAction π R xhat0 buf0 s ω = fa (shockRestr R S ω) :=
    congrArg (fun fn ↦ fn ω) haEq
  rw [hactω]
  cases hfr : freq (fa (shockRestr R S ω)) <;> simp [hfr, getB, shockRestr]

lemma clBeta_factors_of_mem {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {S : Finset (WncsShockIdx net.N net.M)} {i : Fin net.N} {s : ℕ}
    (hpast : pastShockIndices net s ⊆ S)
    (hch : ∀ m : Fin net.M,
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, s)))) : WncsShockIdx net.N net.M) ∈ S) :
    ∃ f : ((idx : S) → WncsShockType net idx.1) → Bool,
      Measurable f ∧ (fun ω ↦ clBeta π R xhat0 buf0 i s ω) = f ∘ shockRestr R S :=
  clLink_factors_of_mem π R xhat0 buf0 hpast (fun a ↦ a.uplinkFreq i)
    (fun m ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, s))))) hch
    (fun ω ↦ clBeta π R xhat0 buf0 i s ω) (fun _ b ↦ b) (fun _ ↦ measurable_id)
    (fun ω ↦ clBeta_def π R xhat0 buf0 i s ω)

lemma clGamma_factors_of_mem {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {S : Finset (WncsShockIdx net.N net.M)} {i : Fin net.N} {s : ℕ}
    (hpast : pastShockIndices net s ⊆ S)
    (hch : ∀ m : Fin net.M,
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, s)))) : WncsShockIdx net.N net.M) ∈ S) :
    ∃ f : ((idx : S) → WncsShockType net idx.1) → Bool,
      Measurable f ∧ (fun ω ↦ clGamma π R xhat0 buf0 i s ω) = f ∘ shockRestr R S :=
  clLink_factors_of_mem π R xhat0 buf0 hpast (fun a ↦ a.downlinkFreq i)
    (fun m ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, s))))) hch
    (fun ω ↦ clGamma π R xhat0 buf0 i s ω) (fun _ b ↦ b) (fun _ ↦ measurable_id)
    (fun ω ↦ clGamma_def π R xhat0 buf0 i s ω)

lemma setIntegral_eq_sum_inter {Ω α E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t : Finset α}
    {Eset : α → Set Ω} (hE_null : ∀ a ∈ t, NullMeasurableSet (Eset a) P)
    (hE_disj : Set.PairwiseDisjoint (t : Set α) Eset)
    {s : Set Ω} (hs : NullMeasurableSet s P) (hsub : s ⊆ ⋃ a ∈ t, Eset a)
    {f : Ω → E} (hf : Integrable f P) :
    ∫ ω in s, f ω ∂P = ∑ a ∈ t, ∫ ω in s ∩ Eset a, f ω ∂P := by
  classical
  rw [← integral_indicator₀ hs]
  have hsum_ind : ∀ ω, s.indicator f ω = ∑ a ∈ t, (s ∩ Eset a).indicator f ω := fun ω ↦ by
    by_cases hωs : ω ∈ s
    · obtain ⟨a₀, ha₀t, ha₀ω⟩ := Set.mem_iUnion₂.mp (hsub hωs)
      rw [Set.indicator_of_mem hωs, Finset.sum_eq_single a₀]
      · exact (Set.indicator_of_mem (⟨hωs, ha₀ω⟩ : ω ∈ s ∩ Eset a₀) f).symm
      · intro b hbt hba; rw [Set.indicator_of_notMem]; rintro ⟨_, hbω⟩
        exact (hE_disj hbt ha₀t hba).le_bot ⟨hbω, ha₀ω⟩
      · intro h; exact (h ha₀t).elim
    · simp [Set.indicator_of_notMem, hωs]
  simp_rw [hsum_ind]
  rw [integral_finsetSum _ fun a ha ↦ hf.indicator₀ (hs.inter (hE_null a ha))]
  exact Finset.sum_congr rfl fun a ha ↦ integral_indicator₀ (hs.inter (hE_null a ha))

lemma setIntegral_mono_disjoint_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Finset ℕ} {Eset : ℕ → Set Ω} (hE_null : ∀ j ∈ t, NullMeasurableSet (Eset j) P)
    (hE_disj : Set.PairwiseDisjoint (t : Set ℕ) Eset)
    {f : Ω → ℝ} (hf : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω) :
    ∑ j ∈ t, ∫ ω in Eset j, f ω ∂P ≤ ∫ ω, f ω ∂P := by
  have hU_null : NullMeasurableSet (⋃ j ∈ t, Eset j) P :=
    NullMeasurableSet.biUnion t.countable_toSet hE_null
  have hsum := setIntegral_eq_sum_inter hE_null hE_disj hU_null Set.Subset.rfl hf
  have heq : ∑ j ∈ t, ∫ ω in Eset j, f ω ∂P = ∫ ω in ⋃ j ∈ t, Eset j, f ω ∂P := by
    rw [hsum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hinter : (⋃ a ∈ t, Eset a) ∩ Eset j = Eset j :=
      Set.inter_eq_right.mpr fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨j, hj, hω⟩
    rw [hinter]
  rw [heq, ← integral_indicator₀ hU_null]
  refine integral_mono (hf.indicator₀ hU_null) hf fun ω ↦ ?_
  by_cases hω : ω ∈ ⋃ j ∈ t, Eset j <;> simp [hω, hf_nn ω]

lemma complex_norm_sq_add (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  have hmul (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hmul (a + b), ← hmul a, ← hmul b, star_add]
  have hexp : (a + b) * (star a + star b) =
      a * star a + b * star b + (a * star b + star (a * star b)) := by
    simp only [star_mul, star_star]; ring
  rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re]
  simp only [Complex.star_def, Complex.conj_re]; ring

lemma setIntegral_norm_sq_add_of_indep {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    {S : Finset (WncsShockIdx net.N net.M)} {wIdx : WncsShockIdx net.N net.M}
    (hnot : wIdx ∉ S) {s : Set Ω}
    (hs : ∃ A : Set ((idx : S) → WncsShockType net idx.1),
      MeasurableSet A ∧ s = shockRestr R S ⁻¹' A)
    {X Y : Ω → ℂ}
    (hX_fac : ∃ g : ((idx : S) → WncsShockType net idx.1) → ℂ,
      Measurable g ∧ X = g ∘ shockRestr R S)
    (hY_fac : ∃ g : WncsShockType net wIdx → ℂ, Measurable g ∧ Y = g ∘ necShockFun R wIdx)
    (hX_L2 : MemLp X 2 P) (hY_L2 : MemLp Y 2 P) (hY_mean : ∫ ω, Y ω ∂P = 0) (μ : ℂ) :
    ∫ ω in s, ‖μ * X ω + Y ω‖ ^ 2 ∂P =
      ‖μ‖ ^ 2 * ∫ ω in s, ‖X ω‖ ^ 2 ∂P + P.real s * ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  have := R.hProb
  obtain ⟨A, hA, rfl⟩ := hs; obtain ⟨gX, hgX, rfl⟩ := hX_fac; obtain ⟨gY, hgY, rfl⟩ := hY_fac
  have hs_null : NullMeasurableSet (shockRestr R S ⁻¹' A) P :=
    (aemeasurable_shockRestr R S).nullMeasurableSet_preimage hA
  let ind : Ω → ℝ := (shockRestr R S ⁻¹' A).indicator (fun _ ↦ 1)
  let XI : Ω → ℂ := (shockRestr R S ⁻¹' A).indicator (gX ∘ shockRestr R S)
  have hind_m : Measurable (A.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hA
  have hXI_m : Measurable (A.indicator gX) := hgX.indicator hA
  have hind_eq : ind = (A.indicator (fun _ ↦ (1 : ℝ))) ∘ shockRestr R S := rfl
  have hXI_eq : XI = (A.indicator gX) ∘ shockRestr R S := rfl
  have hInd := indepFun_shockRestr_singleton R hnot
  have hInd_ind : IndepFun ind (fun ω ↦ ‖gY (necShockFun R wIdx ω)‖ ^ 2) P := by
    rw [hind_eq]
    exact hInd.comp₀ (aemeasurable_shockRestr R S) (aemeasurable_necShockFun R wIdx)
      hind_m.aemeasurable ((continuous_norm.pow 2).measurable.comp hgY).aemeasurable
  have hInd_XI : IndepFun XI (fun ω ↦ star (gY (necShockFun R wIdx ω))) P := by
    rw [hXI_eq]
    exact hInd.comp₀ (aemeasurable_shockRestr R S) (aemeasurable_necShockFun R wIdx)
      hXI_m.aemeasurable (continuous_star.measurable.comp hgY).aemeasurable
  have hX_sq_int : Integrable (fun ω ↦ ‖gX (shockRestr R S ω)‖ ^ 2) P :=
    (hX_L2.norm.integrable_mul hX_L2.norm).congr (Eventually.of_forall fun ω ↦ by simp [sq])
  have hY_sq_int : Integrable (fun ω ↦ ‖gY (necShockFun R wIdx ω)‖ ^ 2) P :=
    (hY_L2.norm.integrable_mul hY_L2.norm).congr (Eventually.of_forall fun ω ↦ by simp [sq])
  have hXI_L2 : MemLp XI 2 P := hX_L2.indicator hs_null
  have hY_star_L2 : MemLp (fun ω ↦ star (gY (necShockFun R wIdx ω))) 2 P :=
    hY_L2.norm.mono (continuous_star.aestronglyMeasurable.comp_aemeasurable
      hY_L2.aestronglyMeasurable.aemeasurable) (Eventually.of_forall fun _ ↦ by simp)
  have hcross_int : Integrable (fun ω ↦ XI ω * star (gY (necShockFun R wIdx ω))) P :=
    hXI_L2.integrable_mul hY_star_L2
  have hIY_int : Integrable (fun ω ↦ ind ω * ‖gY (necShockFun R wIdx ω)‖ ^ 2) P :=
    hInd_ind.integrable_mul ((integrable_const (1 : ℝ)).indicator₀ hs_null) hY_sq_int
  have hpw : ∀ ω,
      (shockRestr R S ⁻¹' A).indicator
        (fun ω ↦ ‖μ * (gX ∘ shockRestr R S) ω + (gY ∘ necShockFun R wIdx) ω‖ ^ 2) ω =
      ‖μ‖ ^ 2 * (shockRestr R S ⁻¹' A).indicator (fun ω ↦ ‖(gX ∘ shockRestr R S) ω‖ ^ 2) ω +
      ind ω * ‖gY (necShockFun R wIdx ω)‖ ^ 2 +
      2 * (μ * (XI ω * star (gY (necShockFun R wIdx ω)))).re := fun ω ↦ by
    by_cases hω : ω ∈ shockRestr R S ⁻¹' A
    · simp only [Set.indicator_of_mem hω, ind, XI, Function.comp_apply]
      rw [complex_norm_sq_add, norm_mul, mul_pow, one_mul, mul_assoc]
    · simp only [Set.indicator_of_notMem hω, ind, XI]; simp
  rw [← integral_indicator₀ hs_null]; simp_rw [hpw]
  have ht1 : Integrable
      (fun ω ↦ ‖μ‖ ^ 2 * (shockRestr R S ⁻¹' A).indicator
        (fun ω ↦ ‖(gX ∘ shockRestr R S) ω‖ ^ 2) ω) P := (hX_sq_int.indicator₀ hs_null).const_mul _
  have ht12 : Integrable (fun ω ↦
      ‖μ‖ ^ 2 * (shockRestr R S ⁻¹' A).indicator (fun ω ↦ ‖(gX ∘ shockRestr R S) ω‖ ^ 2) ω +
        ind ω * ‖gY (necShockFun R wIdx ω)‖ ^ 2) P := ht1.add hIY_int
  have ht3 : Integrable (fun ω ↦ 2 * (μ * (XI ω * star (gY (necShockFun R wIdx ω)))).re) P :=
    (Complex.reCLM.integrable_comp (hcross_int.const_mul μ)).const_mul 2
  rw [integral_add ht12 ht3, integral_add ht1 hIY_int]
  have h1 : ∫ ω, ‖μ‖ ^ 2 * (shockRestr R S ⁻¹' A).indicator
        (fun ω ↦ ‖(gX ∘ shockRestr R S) ω‖ ^ 2) ω ∂P =
      ‖μ‖ ^ 2 * ∫ ω in shockRestr R S ⁻¹' A, ‖(gX ∘ shockRestr R S) ω‖ ^ 2 ∂P := by
    rw [integral_const_mul, integral_indicator₀ hs_null]
  have h2 : ∫ ω, ind ω * ‖gY (necShockFun R wIdx ω)‖ ^ 2 ∂P =
      P.real (shockRestr R S ⁻¹' A) * ∫ ω, ‖gY (necShockFun R wIdx ω)‖ ^ 2 ∂P := by
    rw [hInd_ind.integral_fun_mul_eq_mul_integral
        (hind_m.aestronglyMeasurable.comp_aemeasurable (aemeasurable_shockRestr R S))
        ((continuous_norm.pow 2).measurable.comp hgY |>.aestronglyMeasurable.comp_aemeasurable
          (aemeasurable_necShockFun R wIdx))]
    congr 1; rw [integral_indicator₀ hs_null, setIntegral_const, smul_eq_mul, mul_one]
  have h3 : ∫ ω, 2 * (μ * (XI ω * star (gY (necShockFun R wIdx ω)))).re ∂P = 0 := by
    rw [integral_const_mul]
    have hre : ∫ ω, (μ * (XI ω * star (gY (necShockFun R wIdx ω)))).re ∂P =
        (μ * ∫ ω, XI ω * star (gY (necShockFun R wIdx ω)) ∂P).re := by
      have hre0 := Complex.reCLM.integral_comp_comm (hcross_int.const_mul μ)
      change ∫ ω, (μ * (XI ω * star (gY (necShockFun R wIdx ω)))).re ∂P =
        (∫ ω, μ * (XI ω * star (gY (necShockFun R wIdx ω))) ∂P).re at hre0
      rw [hre0, integral_const_mul]
    rw [hre, hInd_XI.integral_fun_mul_eq_mul_integral
      (hXI_m.aestronglyMeasurable.comp_aemeasurable (aemeasurable_shockRestr R S))
      (continuous_star.measurable.comp hgY |>.aestronglyMeasurable.comp_aemeasurable
        (aemeasurable_necShockFun R wIdx))]
    have hstar0 : ∫ ω, star (gY (necShockFun R wIdx ω)) ∂P = 0 := by
      have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (hY_L2.integrable one_le_two)
      change ∫ ω, star (gY (necShockFun R wIdx ω)) ∂P =
        star (∫ ω, (gY ∘ necShockFun R wIdx) ω ∂P) at hconj
      rw [hconj, hY_mean, star_zero]
    rw [hstar0, mul_zero, mul_zero, Complex.zero_re, mul_zero]
  rw [h1, h2, h3, add_zero]; rfl

private lemma shrink_link_step {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ) (k : ℕ)
    {S : Set Ω} (hS : ∃ A : Set ((idx : pastShockIndices net k) → WncsShockType net idx.1),
      MeasurableSet A ∧ S = shockRestr R (pastShockIndices net k) ⁻¹' A)
    {f : Ω → ℝ}
    (hf_fac : ∃ g : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable g ∧ f = g ∘ shockRestr R (pastShockIndices net k))
    (hf_int : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω)
    (freq : SchedAction net.N net.M → Option (Fin net.M))
    (wIdx : Fin net.M → WncsShockIdx net.N net.M) (ch : Fin net.M → Ω → Bool)
    (link : Ω → Bool) (prob : Fin net.M → ℝ) (ξmin : ℝ)
    (hlink : ∀ ω, link ω = match freq (clAction π R xhat0 buf0 k ω) with
      | some m => ch m ω | none => false)
    (hlink_fac : ∃ A : Set ((idx : pastShockIndices net (k + 1)) → WncsShockType net idx.1),
      MeasurableSet A ∧ {ω | link ω = false} = shockRestr R (pastShockIndices net (k + 1)) ⁻¹' A)
    (hnot : ∀ m, wIdx m ∉ pastShockIndices net k)
    (indC : (m : Fin net.M) → WncsShockType net (wIdx m) → ℝ)
    (hindC_m : ∀ m, Measurable (indC m))
    (hindC_eq : ∀ m ω, indC m (necShockFun R (wIdx m) ω) =
      {ω | ch m ω = false}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hch_meas : ∀ m, MeasurableSet {ω | ch m ω = false})
    (hch_prob : ∀ m, P.real {ω | ch m ω = false} = prob m)
    (hξ_le : ∀ m, ξmin ≤ prob m) (hξ_one : ξmin ≤ 1) :
    ξmin * ∫ ω in S, f ω ∂P ≤ ∫ ω in S ∩ {ω | link ω = false}, f ω ∂P := by
  have := R.hProb
  let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
  let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
  obtain ⟨AS, hAS, rfl⟩ := hS; obtain ⟨gf, hgf, rfl⟩ := hf_fac
  let SΩ : Set Ω := shockRestr R (pastShockIndices net k) ⁻¹' AS
  have hS_null : NullMeasurableSet SΩ P :=
    (aemeasurable_shockRestr R _).nullMeasurableSet_preimage hAS
  obtain ⟨fa, hfa, haEq⟩ := clAction_factors_past π R xhat0 buf0 k
  let Ea : SchedAction net.N net.M → Set Ω := fun a ↦ {ω | clAction π R xhat0 buf0 k ω = a}
  have hEa_fac : ∀ a, ∃ A',
      MeasurableSet A' ∧ Ea a = shockRestr R (pastShockIndices net k) ⁻¹' A' :=
    fun a ↦ ⟨fa ⁻¹' {a}, hfa (measurableSet_singleton a), by
      ext ω; simp [Ea, congrArg (fun fn ↦ fn ω) haEq]⟩
  have hEa_null : ∀ a ∈ (Finset.univ : Finset (SchedAction net.N net.M)),
      NullMeasurableSet (Ea a) P := fun a _ ↦ nullMeasurableSet_of_setFactors (hEa_fac a)
  have hEa_disj : Set.PairwiseDisjoint (Finset.univ : Finset (SchedAction net.N net.M)) Ea := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hab (h1.symm.trans h2)
  have hS_sub : SΩ ⊆ ⋃ a ∈ (Finset.univ : Finset (SchedAction net.N net.M)), Ea a :=
    fun ω _ ↦ Set.mem_iUnion₂.mpr ⟨clAction π R xhat0 buf0 k ω, Finset.mem_univ _, rfl⟩
  let G : Set Ω := {ω | link ω = false}
  have hG_null : NullMeasurableSet G P := nullMeasurableSet_of_setFactors hlink_fac
  rw [setIntegral_eq_sum_inter hEa_null hEa_disj hS_null hS_sub hf_int,
    setIntegral_eq_sum_inter hEa_null hEa_disj (hS_null.inter hG_null)
      (fun _ h ↦ hS_sub h.1) hf_int,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [show (SΩ ∩ G) ∩ Ea a = (SΩ ∩ Ea a) ∩ G by ext ω; simp only [Set.mem_inter_iff]; tauto]
  cases hfr : freq a with
  | none =>
    have hsub : SΩ ∩ Ea a ⊆ (SΩ ∩ Ea a) ∩ G := fun ω ⟨h1, h2⟩ ↦
      ⟨⟨h1, h2⟩, by simp [G, hlink ω, show clAction π R xhat0 buf0 k ω = a from h2, hfr]⟩
    rw [Set.Subset.antisymm Set.inter_subset_left hsub]
    exact mul_le_of_le_one_left (setIntegral_nonneg_of_ae (Eventually.of_forall hf_nn)) hξ_one
  | some m =>
    have heqG : (SΩ ∩ Ea a) ∩ G = (SΩ ∩ Ea a) ∩ {ω | ch m ω = false} := by
      ext ω; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨h1, h2⟩, ?_⟩ <;>
        simpa [G, hlink ω, show clAction π R xhat0 buf0 k ω = a from h2, hfr] using h3
    rw [heqG]
    have hInd := indepFun_shockRestr_singleton R (hnot m)
    obtain ⟨AE, hAE, hAE_eq⟩ := hEa_fac a
    let indSE : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → ℝ :=
      (AS ∩ AE).indicator gf
    have hindSE_m : Measurable indSE := hgf.indicator (hAS.inter hAE)
    have hSE_null : NullMeasurableSet (SΩ ∩ Ea a) P :=
      hS_null.inter (hEa_null a (Finset.mem_univ a))
    have hL_eq : ((SΩ ∩ Ea a) ∩ {ω | ch m ω = false}).indicator
        (gf ∘ shockRestr R (pastShockIndices net k)) =
        fun ω ↦ indSE (shockRestr R (pastShockIndices net k) ω) *
          indC m (necShockFun R (wIdx m) ω) := by
      ext ω
      have hωE : ω ∈ Ea a ↔ shockRestr R (pastShockIndices net k) ω ∈ AE := by rw [hAE_eq]; rfl
      rw [hindC_eq m ω]
      by_cases h1 : ω ∈ SΩ ∩ Ea a <;> by_cases h2 : ch m ω = false
      · have h1p : shockRestr R (pastShockIndices net k) ω ∈ AS ∩ AE := ⟨h1.1, hωE.mp h1.2⟩
        rw [Set.indicator_of_mem (⟨h1, h2⟩ : ω ∈ (SΩ ∩ Ea a) ∩ {ω | ch m ω = false}) _,
          Set.indicator_of_mem h2 _, mul_one]
        exact (Set.indicator_of_mem h1p gf).symm
      · simp [Set.indicator_of_notMem, h1, h2]
      · have h1p : shockRestr R (pastShockIndices net k) ω ∉ AS ∩ AE :=
          fun h ↦ h1 ⟨h.1, hωE.mpr h.2⟩
        rw [Set.indicator_of_notMem (by rintro ⟨h, _⟩; exact h1 h) _,
          Set.indicator_of_mem h2 _, mul_one]
        exact (Set.indicator_of_notMem h1p gf).symm
      · simp [Set.indicator_of_notMem, h1, h2]
    rw [← integral_indicator₀ (hSE_null.inter (hch_meas m).nullMeasurableSet), hL_eq]
    have hIndC := hInd.comp₀ (aemeasurable_shockRestr R _) (aemeasurable_necShockFun R (wIdx m))
      hindSE_m.aemeasurable (hindC_m m).aemeasurable
    change _ ≤ ∫ ω, (indSE ∘ shockRestr R (pastShockIndices net k)) ω *
        (indC m ∘ necShockFun R (wIdx m)) ω ∂P
    rw [hIndC.integral_fun_mul_eq_mul_integral
      (hindSE_m.aestronglyMeasurable.comp_aemeasurable (aemeasurable_shockRestr R _))
      ((hindC_m m).aestronglyMeasurable.comp_aemeasurable (aemeasurable_necShockFun R (wIdx m)))]
    have hfirst : ∫ ω, (indSE ∘ shockRestr R (pastShockIndices net k)) ω ∂P =
        ∫ ω in SΩ ∩ Ea a, (gf ∘ shockRestr R (pastShockIndices net k)) ω ∂P := by
      rw [← integral_indicator₀ hSE_null]; congr 1; ext ω
      have hωE : ω ∈ Ea a ↔ shockRestr R (pastShockIndices net k) ω ∈ AE := by rw [hAE_eq]; rfl
      by_cases h1 : ω ∈ SΩ ∩ Ea a
      · exact (Set.indicator_of_mem (⟨h1.1, hωE.mp h1.2⟩ :
          shockRestr R (pastShockIndices net k) ω ∈ AS ∩ AE) gf).trans
          (Set.indicator_of_mem h1 (gf ∘ shockRestr R (pastShockIndices net k))).symm
      · have h1p : shockRestr R (pastShockIndices net k) ω ∉ AS ∩ AE :=
          fun h ↦ h1 ⟨h.1, hωE.mpr h.2⟩
        exact (Set.indicator_of_notMem h1p gf).trans
          (Set.indicator_of_notMem h1 (gf ∘ shockRestr R (pastShockIndices net k))).symm
    have hsecond : ∫ ω, (indC m ∘ necShockFun R (wIdx m)) ω ∂P = prob m := by
      change ∫ ω, indC m (necShockFun R (wIdx m) ω) ∂P = prob m
      simp_rw [hindC_eq m]
      rw [integral_indicator (hch_meas m), setIntegral_const, smul_eq_mul, mul_one, hch_prob m]
    rw [hfirst, hsecond, mul_comm ξmin]
    exact mul_le_mul_of_nonneg_left (hξ_le m)
      (setIntegral_nonneg_of_ae (Eventually.of_forall hf_nn))

private lemma ch_false_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ch : Ω → Bool} {p : ℝ} (hp : 0 ≤ p) (hm : Measurable ch)
    (hprob : P {ω | ch ω = true} = ENNReal.ofReal p) :
    P.real {ω | ch ω = false} = 1 - p := by
  have heq : {ω | ch ω = false} = ({ω | ch ω = true} : Set Ω)ᶜ := by
    ext ω; simp [Bool.not_eq_true]
  rw [heq, measureReal_compl (s := {ω | ch ω = true}) (hm (measurableSet_singleton true)),
    measureReal_def, measure_univ, ENNReal.toReal_one, measureReal_def, hprob,
    ENNReal.toReal_ofReal hp]

lemma shrink_downlink_step {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) {S : Set Ω}
    (hS : ∃ A : Set ((idx : pastShockIndices net k) → WncsShockType net idx.1),
      MeasurableSet A ∧ S = shockRestr R (pastShockIndices net k) ⁻¹' A)
    {f : Ω → ℝ}
    (hf_fac : ∃ g : ((idx : pastShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable g ∧ f = g ∘ shockRestr R (pastShockIndices net k))
    (hf_int : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω) :
    Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i) *
        ∫ ω in S, f ω ∂P ≤
      ∫ ω in S ∩ {ω | clGamma π R xhat0 buf0 i k ω = false}, f ω ∂P := by
  have := R.hProb
  obtain ⟨fg, hfg, hgEq⟩ := clGamma_factors_of_mem π R xhat0 buf0
    (pastShockIndices_mono net (Nat.le_succ k))
    (fun m ↦ mem_pastShockIndices_chC m i (Nat.lt_succ_self k))
  refine shrink_link_step π R xhat0 buf0 k hS hf_fac hf_int hf_nn (fun a ↦ a.downlinkFreq i)
    (fun m ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k))))) (fun m ↦ R.chC m i k)
    (fun ω ↦ clGamma π R xhat0 buf0 i k ω) (fun m ↦ net.xiCBar m i)
    (Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiCBar m i))
    (fun ω ↦ clGamma_def π R xhat0 buf0 i k ω)
    ⟨fg ⁻¹' {false}, hfg (measurableSet_singleton false),
      by ext ω; simp [congrArg (fun fn ↦ fn ω) hgEq]⟩
    (fun m ↦ notMem_pastShockIndices_chC m i le_rfl)
    (fun _ b ↦ if b = false then 1 else 0) (fun _ ↦ Measurable.of_discrete)
    (fun m ω ↦ by by_cases h : R.chC m i k ω = false <;> simp [necShockFun, h])
    (fun m ↦ (R.hchC_meas m i k) (measurableSet_singleton false))
    (fun m ↦ by
      rw [WncsNetwork.xiCBar_apply]
      exact ch_false_prob_eq (net.hxiC m i).1 (R.hchC_meas m i k) (R.hchC_prob m i k))
    (fun m ↦ Finset.inf'_le (fun m' ↦ net.xiCBar m' i) (Finset.mem_univ m))
    ((Finset.inf'_le (fun m' ↦ net.xiCBar m' i) (Finset.mem_univ ⟨0, net.hM⟩)).trans
      (net.xiCBar_mem_Icc ⟨0, net.hM⟩ i).2)

lemma shrink_uplink_step {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) {S : Set Ω}
    (hS : ∃ A : Set ((idx : pastShockIndices net k) → WncsShockType net idx.1),
      MeasurableSet A ∧ S = shockRestr R (pastShockIndices net k) ⁻¹' A) :
    Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiSBar m i) * P.real S ≤
      P.real (S ∩ {ω | clBeta π R xhat0 buf0 i k ω = false}) := by
  have := R.hProb
  obtain ⟨fb, hfb, hbEq⟩ := clBeta_factors_of_mem π R xhat0 buf0
    (pastShockIndices_mono net (Nat.le_succ k)) (fun m ↦ mem_pastShockIndices_chS m i (by omega))
  have h1 := shrink_link_step π R xhat0 buf0 k hS ⟨fun _ ↦ 1, measurable_const, rfl⟩
    (integrable_const 1) (fun _ ↦ zero_le_one) (fun a ↦ a.uplinkFreq i)
    (fun m ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k))))) (fun m ↦ R.chS m i k)
    (fun ω ↦ clBeta π R xhat0 buf0 i k ω) (fun m ↦ net.xiSBar m i)
    (Finset.univ.inf' ⟨⟨0, net.hM⟩, Finset.mem_univ _⟩ (fun m ↦ net.xiSBar m i))
    (fun ω ↦ clBeta_def π R xhat0 buf0 i k ω)
    ⟨fb ⁻¹' {false}, hfb (measurableSet_singleton false),
      by ext ω; simp [congrArg (fun fn ↦ fn ω) hbEq]⟩
    (fun m ↦ notMem_pastShockIndices_chS m i le_rfl)
    (fun _ b ↦ if b = false then 1 else 0) (fun _ ↦ Measurable.of_discrete)
    (fun m ω ↦ by by_cases h : R.chS m i k ω = false <;> simp [necShockFun, h])
    (fun m ↦ (R.hchS_meas m i k) (measurableSet_singleton false))
    (fun m ↦ by
      rw [WncsNetwork.xiSBar_apply]
      exact ch_false_prob_eq (net.hxiS m i).1 (R.hchS_meas m i k) (R.hchS_prob m i k))
    (fun m ↦ Finset.inf'_le (fun m' ↦ net.xiSBar m' i) (Finset.mem_univ m))
    ((Finset.inf'_le (fun m' ↦ net.xiSBar m' i) (Finset.mem_univ ⟨0, net.hM⟩)).trans
      (net.xiSBar_mem_Icc ⟨0, net.hM⟩ i).2)
  simpa [setIntegral_const, smul_eq_mul, mul_one] using h1

lemma dotProduct_complex_norm_sq_le {n : Type*} [Fintype n] (v : n → ℂ) (x : n → ℝ) :
    ‖v ⬝ᵥ (fun j ↦ (x j : ℂ))‖ ^ 2 ≤ (∑ j : n, ‖v j‖ ^ 2) * (x ⬝ᵥ x) := by
  have h1 : ‖v ⬝ᵥ (fun j ↦ (x j : ℂ))‖ ≤ ∑ j : n, ‖v j‖ * |x j| :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖v j‖) (fun j ↦ |x j|)
  have h3 : (∑ j : n, |x j| ^ 2) = x ⬝ᵥ x :=
    Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, sq]
  rw [← h3]; exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

lemma eta_moments {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (i : Fin net.N) (v : Fin (net.plants i).n → ℂ) (k : ℕ) :
    MemLp (fun ω ↦ v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ))) 2 P ∧
      ∫ ω, v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ)) ∂P = 0 ∧
      ∫ ω, ‖v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ))‖ ^ 2 ∂P =
        (star v ⬝ᵥ (((net.plants i).Qw.map Complex.ofRealHom) *ᵥ v)).re := by
  have := R.hProb
  have hwC : ∀ j, MemLp (fun ω ↦ (R.w i k ω j : ℂ)) 2 P :=
    fun j ↦ Complex.ofRealCLM.comp_memLp' (R.memLp_w i k j)
  have hmem : MemLp (fun ω ↦ v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ))) 2 P := by
    simp only [dotProduct]; exact memLp_finsetSum Finset.univ fun j _ ↦ (hwC j).const_mul (v j)
  have hmean : ∫ ω, v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ)) ∂P = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun j _ ↦ ((hwC j).const_mul (v j)).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hm0 : ∫ ω, R.w i k ω j ∂P = 0 := by
      simpa [vecMean_apply] using congrFun (R.vecMean_w i k) j
    have hofR : ∫ a : Ω, (R.w i k a j : ℂ) ∂P = ((∫ a : Ω, R.w i k a j ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm ((R.memLp_w i k j).integrable one_le_two)
    rw [integral_const_mul, hofR, hm0, Complex.ofReal_zero, mul_zero]
  have hcov : ∀ a b, ∫ ω, R.w i k ω a * R.w i k ω b ∂P = (net.plants i).Qw a b := fun a b ↦ by
    have hvc := congrFun (congrFun (R.vecCov_w i k) a) b
    rw [vecCov_apply, covariance_eq_sub (R.memLp_w i k a) (R.memLp_w i k b)] at hvc
    have ha0 : P[fun ω ↦ R.w i k ω a] = 0 := by simpa using congrFun (R.vecMean_w i k) a
    have hb0 : P[fun ω ↦ R.w i k ω b] = 0 := by simpa using congrFun (R.vecMean_w i k) b
    simpa [ha0, hb0] using hvc
  have hvar : ∫ ω, ‖v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ))‖ ^ 2 ∂P =
      (star v ⬝ᵥ (((net.plants i).Qw.map Complex.ofRealHom) *ᵥ v)).re := by
    have hpw : ∀ ω, ‖v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ))‖ ^ 2 =
        ∑ a, ∑ b, (star (v a) * v b).re * (R.w i k ω a * R.w i k ω b) := fun ω ↦ by
      let z : ℂ := v ⬝ᵥ (fun j ↦ (R.w i k ω j : ℂ))
      have hmul : ‖z‖ ^ 2 = (star z * z).re := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [hmul, show star z * z = ∑ a, ∑ b, (star (v a) * v b) *
          ((R.w i k ω a * R.w i k ω b : ℝ) : ℂ) by
          simp only [z, dotProduct, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Complex.ofReal_mul]; ring, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp_rw [hpw]
    have hint_ab : ∀ a b,
        Integrable (fun ω ↦ (star (v a) * v b).re * (R.w i k ω a * R.w i k ω b)) P := fun a b ↦
      ((R.memLp_w i k a).integrable_mul (R.memLp_w i k b)).const_mul _
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b]
    have hsum_int : ∀ a, ∫ ω, ∑ b, (star (v a) * v b).re * (R.w i k ω a * R.w i k ω b) ∂P =
        ∑ b, (star (v a) * v b).re * (net.plants i).Qw a b := fun a ↦ by
      rw [integral_finsetSum _ fun b _ ↦ hint_ab a b]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_const_mul, hcov a b]
    simp_rw [hsum_int]; symm
    have hcoe : ∀ r : ℝ, (Complex.ofRealHom r : ℂ) = (r : ℂ) := fun _ ↦ rfl
    simp only [dotProduct, mulVec, Matrix.map_apply, hcoe, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm, mul_left_comm]; ring
  exact ⟨hmem, hmean, hvar⟩
end ShockAndOrthogonality
end Papers.arxiv_2109_12562
