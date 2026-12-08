module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2112_12806.DiscreteExistence
public import Papers.arxiv_2112_12806.MeanFieldWellPosed

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Stability of the Mean-Field Limit, Propagation of Chaos, and Fokker–Planck Non-Closure

Global 1-Wasserstein stability of mean-field trajectory laws with respect to the initial law,
quantitative and asymptotic convergence of empirical $N$-particle Cucker–Smale solutions to the
mean-field solution, weak phase-space transport along $(X_t, V_t)\#\rho$, and an explicit two-law
counterexample proving non-closure of $g_t := (X_t, V_t)\#\rho$ (`arXiv:2112.12806`, §§2.3,
5.3–5.4).

## Main declarations

* `charLipConst_mono`, `stabilityConst`, `stabilityConst_def`, `stabilityConst_pos`,
  `dist_meanFieldSol_le`, `dist_of_isMeanFieldSol_le`: stability.
* `WT.dist_empirical_le`, `WT.map_empirical`, `WT.restrPush_empirical`, `discreteTrajToRepPath`,
  `mfForce_empirical`, `particleErrorConst`, `dist_empirical_meanFieldSol_le`,
  `tendsto_empirical_meanFieldSol`, `tendsto_empirical_meanFieldSol_nat`,
  `tendsto_empirical_nhds_meanFieldSol`: particle error and convergence.
* `phaseSpaceEval`, `phaseSpaceMarginal`, `hasDerivWithinAt_integral_phaseSpaceMarginal`,
  `isInfluenceFn_const_one`, `fokker_planck_nonclosure`: transport & non-closure.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_12806

section Stability

/-- Monotonicity of `charLipConst c s · Lψ` on `[0, ∞)` when `0 ≤ s < c` and `0 ≤ Lψ`. -/
lemma charLipConst_mono {c s t₁ t₂ Lψ : ℝ} (hs : 0 ≤ s) (hsc : s < c) (hL : 0 ≤ Lψ)
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) : charLipConst c s t₁ Lψ ≤ charLipConst c s t₂ Lψ := by
  have hc : 0 < c := hs.trans_lt hsc; have hcs : 0 < c - s := sub_pos.mpr hsc
  let A : ℝ := 2 * s / (c - s) * (c * Lψ + 1); have hA : 0 ≤ A := by positivity
  rw [charLipConst_def, charLipConst_def]; refine add_le_add le_rfl (mul_le_mul (by linarith)
    (mul_le_mul (max_le_max le_rfl (mul_le_mul_of_nonneg_left ht hA))
      (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁ ht 2) hA)
        ht)) (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _)))
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le) (by linarith))

/-- Explicit 1-Wasserstein stability factor `M_T > 0`. -/
noncomputable def stabilityConst (c s T Lψ : ℝ) : ℝ :=
  charLipConst c s T Lψ * Real.exp (((1 + T) * zGronwallBarRate c s Lψ T) * T)

/-- Definitional unfolding of `stabilityConst`. -/
lemma stabilityConst_def (c s T Lψ : ℝ) :
    stabilityConst c s T Lψ =
      charLipConst c s T Lψ * Real.exp (((1 + T) * zGronwallBarRate c s Lψ T) * T) := by rfl

/-- Strict positivity of `stabilityConst c s T Lψ` for `T ≥ 0`. -/
lemma stabilityConst_pos {c s T Lψ : ℝ} (hT : 0 ≤ T) : 0 < stabilityConst c s T Lψ :=
  stabilityConst_def c s T Lψ ▸
    mul_pos (zero_lt_one.trans_le (one_le_charLipConst hT)) (Real.exp_pos _)

private lemma dist_map_extendConstVelFrom_restrPush_le {s t₁ t₂ : ℝ} {d : ℕ} (h₁₂ : t₁ ≤ t₂)
    (hs0 : 0 ≤ s) (σ : WT s t₂ d) :
    dist σ (WT.map (RepPathSpace.extendConstVelFrom h₁₂)
      (RepPathSpace.lipschitzWith_extendConstVelFrom h₁₂).continuous.measurable
      (RepPathSpace.lipschitzWith_extendConstVelFrom h₁₂) (WT.restrPush h₁₂ σ)) ≤
      2 * s * (1 + (t₂ - t₁)) * (t₂ - t₁) := by
  let hLip := RepPathSpace.lipschitzWith_extendConstVelFrom (s := s) (d := d) h₁₂
  have hf_lip := hLip.comp (RepPathSpace.lipschitzWith_restr h₁₂)
  have hcomp : WT.map (RepPathSpace.extendConstVelFrom h₁₂) hLip.continuous.measurable hLip
      (WT.restrPush h₁₂ σ) = WT.map _ hf_lip.continuous.measurable hf_lip σ :=
    WT.ext (ProbabilityMeasure.toMeasure_injective (by
      have hrm : (WT.restrPush h₁₂ σ).toMeasure = σ.toMeasure.map (RepPathSpace.restr h₁₂) :=
        WT.toMeasure_map _ _ _ σ
      change (WT.map _ _ _ _).toMeasure = (WT.map _ _ _ _).toMeasure
      rw [WT.toMeasure_map, WT.toMeasure_map, hrm,
        Measure.map_map hLip.continuous.measurable (RepPathSpace.measurable_restr h₁₂)]))
  have hid : WT.map id measurable_id LipschitzWith.id σ = σ :=
    WT.ext (ProbabilityMeasure.toMeasure_injective (by
      change (WT.map _ _ _ _).toMeasure = σ.toMeasure; rw [WT.toMeasure_map, Measure.map_id]))
  have _ : Nonempty (RepPathSpace s t₂ d) := RepPathSpace.nonempty_of_nonneg hs0
  rw [hcomp, show dist σ (WT.map _ hf_lip.continuous.measurable hf_lip σ) =
    dist (WT.map id measurable_id LipschitzWith.id σ)
      (WT.map _ hf_lip.continuous.measurable hf_lip σ) by rw [hid]]
  exact WT.dist_map_le_sup_of_lipschitz measurable_id LipschitzWith.id
    hf_lip.continuous.measurable hf_lip σ (RepPathSpace.dist_extendConstVelFrom_restr_le h₁₂)

private lemma dist_restrPush_min_mono {s T : ℝ} {d : ℕ} (ρ ν : WT s T d) :
    Monotone (fun u ↦
      dist (WT.restrPush (min_le_right u T) ρ) (WT.restrPush (min_le_right u T) ν)) := by
  intro u₁ u₂ hu; have h₁₂ : min u₁ T ≤ min u₂ T := min_le_min_right T hu; dsimp only
  rw [← WT.restrPush_comp h₁₂ (min_le_right u₂ T) ρ,
    ← WT.restrPush_comp h₁₂ (min_le_right u₂ T) ν]; exact WT.dist_restrPush_le h₁₂ _ _

private lemma continuousOn_dist_restrPush_min {s T : ℝ} {d : ℕ} (hs0 : 0 ≤ s) (hT : 0 ≤ T)
    (ρ ν : WT s T d) :
    ContinuousOn (fun t ↦ dist (WT.restrPush (min_le_right t T) ρ)
      (WT.restrPush (min_le_right t T) ν)) (Icc 0 T) := by
  let φ : ℝ → ℝ := fun t ↦
    dist (WT.restrPush (min_le_right t T) ρ) (WT.restrPush (min_le_right t T) ν)
  have hφ_mono : Monotone φ := dist_restrPush_min_mono ρ ν; let K : ℝ := φ T + 4 * s * (1 + T)
  refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
  have hstep {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      |φ a - φ b| ≤ K * |a - b| := by
    have hm₁₂ : min a T ≤ min b T := min_le_min_right T hab
    have hm_sub : min b T - min a T = b - a := by rw [min_eq_left ha.2, min_eq_left hb.2]
    let ρ₁ := WT.restrPush (min_le_right a T) ρ; let ρ₂ := WT.restrPush (min_le_right b T) ρ
    let ν₁ := WT.restrPush (min_le_right a T) ν; let ν₂ := WT.restrPush (min_le_right b T) ν
    let hLip := RepPathSpace.lipschitzWith_extendConstVelFrom (s := s) (d := d) hm₁₂
    let ext (σ : WT s (min a T) d) := WT.map _ hLip.continuous.measurable hLip σ
    have h_ext (σ : WT s T d) : dist (WT.restrPush (min_le_right b T) σ)
        (ext (WT.restrPush (min_le_right a T) σ)) ≤ 2 * s * (1 + T) * (b - a) := by
      have h := dist_map_extendConstVelFrom_restrPush_le hm₁₂ hs0
        (WT.restrPush (min_le_right b T) σ)
      rw [WT.restrPush_comp hm₁₂ (min_le_right b T) σ] at h; refine h.trans ?_; rw [hm_sub]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) (by positivity)) (sub_nonneg.mpr hab)
    have hd_mid : dist (ext ρ₁) (ext ν₁) ≤ (1 + (b - a)) * φ a :=
      (WT.dist_map_le (RepPathSpace.extendConstVelFrom hm₁₂)
        hLip.continuous.measurable hLip ρ₁ ν₁).trans_eq
        (by rw [Real.coe_toNNReal _ (by linarith [sub_nonneg.mpr hm₁₂]), hm_sub])
    have htri : φ b ≤ dist ρ₂ (ext ρ₁) + (dist (ext ρ₁) (ext ν₁) + dist (ext ν₁) ν₂) :=
      (dist_triangle ρ₂ (ext ρ₁) ν₂).trans (add_le_add le_rfl (dist_triangle _ _ _))
    have h1 := h_ext ρ; have h2 := dist_comm ν₂ (ext ν₁) ▸ h_ext ν; have hφT := hφ_mono ha.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hφ_mono hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    dsimp only [K]; nlinarith [sub_nonneg.mpr hab]
  rw [Real.coe_toNNReal K (add_nonneg dist_nonneg (by positivity)), Real.dist_eq, Real.dist_eq]
  rcases le_total t₁ t₂ with hle | hle
  · exact hstep ht₁ ht₂ hle
  · rw [abs_sub_comm (φ t₁), abs_sub_comm t₁]; exact hstep ht₂ ht₁ hle

private lemma dist_le_of_approx_meanFieldSol {ψ : ℝ → ℝ} {Lψ s T c ε : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c) (hT : 0 ≤ T)
    (μ₀ ρ₀ : WT s 0 d) (μ : WT s T d) (hdefect : dist μ (charPush hψ hsc hT μ μ₀) ≤ ε) :
    dist μ (meanFieldSol hψ hsc hT ρ₀) ≤
      (ε + charLipConst c s T Lψ * dist μ₀ ρ₀) *
        Real.exp (((1 + T) * zGronwallBarRate c s Lψ T) * T) := by
  let ν := meanFieldSol hψ hsc hT ρ₀
  let φ : ℝ → ℝ := fun t ↦
    dist (WT.restrPush (min_le_right t T) μ) (WT.restrPush (min_le_right t T) ν)
  let R : ℝ := (1 + T) * zGronwallBarRate c s Lψ T
  have hR : 0 ≤ R := mul_nonneg (by linarith) (zGronwallBarRate_pos c s Lψ T).le
  have hgron_hyp : ∀ t ∈ Icc 0 T,
      φ t ≤ (ε + charLipConst c s T Lψ * dist μ₀ ρ₀) + R * ∫ u in (0 : ℝ)..t, φ u := fun t ht ↦ by
    have hmt0 : 0 ≤ min t T := le_min ht.1 hT; have hmtT : min t T ≤ T := min_le_right t T
    let μt := WT.restrPush hmtT μ; let νt := WT.restrPush hmtT ν
    have hνt_eq : νt = charPush hψ hsc hmt0 νt ρ₀ := by
      rw [show νt = meanFieldSol hψ hsc hmt0 ρ₀ from
        restrPush_meanFieldSol hψ hsc hT hmt0 hmtT ρ₀, charPush_meanFieldSol]
    have hd_def : dist μt (charPush hψ hsc hmt0 μt μ₀) ≤ ε := by
      rw [← restrPush_charPush_eq hψ hsc hT hmt0 hmtT μ μ₀]
      exact (WT.dist_restrPush_le hmtT _ _).trans hdefect
    have hd_right : dist (charPush hψ hsc hmt0 νt μ₀) (charPush hψ hsc hmt0 νt ρ₀) ≤
        charLipConst c s T Lψ * dist μ₀ ρ₀ :=
      (dist_charPush_right_le hψ hsc hmt0 νt μ₀ ρ₀).trans (mul_le_mul_of_nonneg_right
        (charLipConst_mono hs0 hsc hψ.nonneg_lip hmt0 hmtT) dist_nonneg)
    have hd_left : dist (charPush hψ hsc hmt0 μt μ₀) (charPush hψ hsc hmt0 νt μ₀) ≤
        R * ∫ u in (0 : ℝ)..t, φ u := by
      have hint_le : ∫ u in (0 : ℝ)..min t T, dist (WT.restrPush (min_le_right u (min t T)) μt)
          (WT.restrPush (min_le_right u (min t T)) νt) ≤ ∫ u in (0 : ℝ)..t, φ u := by
        conv_rhs => rw [← min_eq_left ht.2]
        refine intervalIntegral.integral_mono_on hmt0
          ((dist_restrPush_min_mono μt νt).intervalIntegrable (μ := volume))
          ((dist_restrPush_min_mono μ ν).intervalIntegrable (μ := volume)) fun u _ ↦ ?_
        have hle : min u (min t T) ≤ min u T := min_le_min_left u hmtT; dsimp only [μt, νt, φ]
        rw [WT.restrPush_comp _ hmtT μ, WT.restrPush_comp _ hmtT ν, ← WT.restrPush_comp hle
          (min_le_right u T) μ, ← WT.restrPush_comp hle (min_le_right u T) ν]
        exact WT.dist_restrPush_le hle _ _
      exact (dist_charPush_left_le_integral hψ hsc hmt0 μt νt μ₀).trans (mul_le_mul
        (mul_le_mul (by linarith) (zGronwallBarRate_mono hs0 hsc hψ.nonneg_lip hmt0 hmtT)
          (zGronwallBarRate_pos c s Lψ (min t T)).le (by linarith))
        hint_le (intervalIntegral.integral_nonneg hmt0 fun _ _ ↦ dist_nonneg) hR)
    have htri : φ t ≤ dist μt (charPush hψ hsc hmt0 μt μ₀) +
        (dist (charPush hψ hsc hmt0 μt μ₀) (charPush hψ hsc hmt0 νt μ₀) +
          dist (charPush hψ hsc hmt0 νt μ₀) (charPush hψ hsc hmt0 νt ρ₀)) := by
      change dist μt νt ≤ _; conv_lhs => rw [hνt_eq]
      exact (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral
    (continuousOn_dist_restrPush_min hs0 hT μ ν) hR hgron_hyp T ⟨hT, le_rfl⟩
  rw [sub_zero] at hgron; have hle : T ≤ min T T := le_min le_rfl le_rfl
  calc dist μ ν = dist (WT.restrPush hle (WT.restrPush (min_le_right T T) μ))
        (WT.restrPush hle (WT.restrPush (min_le_right T T) ν)) := by
          rw [WT.restrPush_comp, WT.restrPush_refl, WT.restrPush_comp, WT.restrPush_refl]
    _ ≤ φ T := WT.dist_restrPush_le hle _ _
    _ ≤ _ := hgron

/-- Global 1-Wasserstein stability of mean-field trajectory solutions (`\label{thm:stability}`,
`\eqref{stability}`): `dist (meanFieldSol ... ρ₀) (meanFieldSol ... ν₀) ≤ M_T * dist ρ₀ ν₀`. -/
theorem dist_meanFieldSol_le {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ ν₀ : WT s 0 d) :
    dist (meanFieldSol hψ hsc hT ρ₀) (meanFieldSol hψ hsc hT ν₀) ≤
      stabilityConst c s T Lψ * dist ρ₀ ν₀ := by
  have hs0 : 0 ≤ s := (Measure.nonempty_of_neZero (μ := ρ₀.toMeasure)).some.nonneg_speed
  refine (dist_le_of_approx_meanFieldSol hψ hs0 hsc hT ρ₀ ν₀ (meanFieldSol hψ hsc hT ρ₀)
    (by rw [charPush_meanFieldSol, dist_self])).trans_eq ?_
  rw [zero_add, stabilityConst_def]; ring

/-- Stability bound for any two `IsMeanFieldSol` laws. -/
theorem dist_of_isMeanFieldSol_le {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    {hψ : IsInfluenceFn ψ Lψ} {hsc : s < c} {hT : 0 ≤ T} {ρ₀ ν₀ : WT s 0 d} {ρ ν : WT s T d}
    (hρ : IsMeanFieldSol hψ hsc hT ρ₀ ρ) (hν : IsMeanFieldSol hψ hsc hT ν₀ ν) :
    dist ρ ν ≤ stabilityConst c s T Lψ * dist ρ₀ ν₀ := by
  rw [eq_meanFieldSol_of_isMeanFieldSol hψ hsc hT ρ₀ hρ,
    eq_meanFieldSol_of_isMeanFieldSol hψ hsc hT ν₀ hν]; exact dist_meanFieldSol_le hψ hsc hT ρ₀ ν₀

end Stability

section ParticleApproximation

namespace WT

private lemma toMeasure_empirical_eq {s T : ℝ} {d N : ℕ} [Nonempty (Fin N)] (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) :
    (WT.empirical hN γ).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype γ : Measure (RepPathSpace s T d)) := by
  rw [WT.toMeasure_empirical, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin]

/-- Coupling bound for empirical measures in `WT s T d`: the 1-Wasserstein distance between two
`N`-particle empirical laws is bounded by the average trajectory distance. -/
lemma dist_empirical_le {s T : ℝ} {d N : ℕ} (hN : 0 < N) (γ ξ : Fin N → RepPathSpace s T d) :
    dist (WT.empirical hN γ) (WT.empirical hN ξ) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, dist (γ i) (ξ i) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hπ : TauCeti.IsCoupling ((TauCeti.Probability.empiricalMeasureOfFintype
        fun i : Fin N ↦ (γ i, ξ i)) : Measure _)
      (WT.empirical hN γ).toMeasure (WT.empirical hN ξ).toMeasure := by
    rw [toMeasure_empirical_eq hN γ, toMeasure_empirical_eq hN ξ, TauCeti.isCoupling_toMeasure_iff]
    exact ⟨TauCeti.Probability.map_empiricalMeasureOfFintype measurable_fst _,
      TauCeti.Probability.map_empiricalMeasureOfFintype measurable_snd _⟩
  refine (WT.dist_le_integral hπ).trans_eq ?_
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (measurable_dist_repPathSpace s T d).stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul, one_div]

/-- Pushing an empirical law forward along a measurable Lipschitz map acts pointwise on the
particles. -/
lemma map_empirical {s₁ s₂ T₁ T₂ : ℝ} {d₁ d₂ N : ℕ} {K : ℝ≥0}
    (f : RepPathSpace s₁ T₁ d₁ → RepPathSpace s₂ T₂ d₂)
    (hf : Measurable f) (hLip : LipschitzWith K f) (hN : 0 < N)
    (γ : Fin N → RepPathSpace s₁ T₁ d₁) :
    WT.map f hf hLip (WT.empirical hN γ) = WT.empirical hN (fun i ↦ f (γ i)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine WT.ext (ProbabilityMeasure.toMeasure_injective ?_)
  change (WT.map f hf hLip (WT.empirical hN γ)).toMeasure =
    (WT.empirical hN (fun i ↦ f (γ i))).toMeasure
  have h2 : (WT.empirical hN (fun i ↦ f (γ i))).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype (f ∘ γ) :
        Measure (RepPathSpace s₂ T₂ d₂)) := toMeasure_empirical_eq hN (f ∘ γ)
  rw [WT.toMeasure_map, toMeasure_empirical_eq hN γ, h2, ← ProbabilityMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalMeasureOfFintype hf]

/-- Time-restriction pushforward of an empirical law restricts each particle trajectory. -/
@[simp]
lemma restrPush_empirical {s T₁ T₂ : ℝ} {d N : ℕ} (hT : T₁ ≤ T₂) (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T₂ d) :
    WT.restrPush hT (WT.empirical hN γ) = WT.empirical hN (fun i ↦ (γ i).restr hT) :=
  map_empirical (RepPathSpace.restr hT) (RepPathSpace.measurable_restr hT)
    (RepPathSpace.lipschitzWith_restr hT) hN γ

end WT

/-- Lift of a discrete Cucker–Smale trajectory `(x, v)` solving `IsDiscreteSolOn` on `(-∞, T]`
from initial histories `γ₀ : Fin N → RepPathSpace s 0 d` into `Fin N → RepPathSpace s T d`
(`\eqref{atomic}`). -/
noncomputable def discreteTrajToRepPath {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ) (hT : 0 ≤ T)
    (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v) :
    Fin N → RepPathSpace s T d := fun i ↦
  have hs0 : 0 ≤ s := (γ₀ i).nonneg_speed
  have hv := inVelSpace_of_isDiscreteSolOn hψ hs0 (RepPathSpace.vel_mem_inVelSpace γ₀) hsol
  RepPathSpace.extendFromZero hT (γ₀ i) (v i) (hsol.vel_eq_ic i le_rfl)
    ((hv.continuousOn i).mono Icc_subset_Iic_self)
    (fun _ ht ↦ hv.norm_le i ht.2) (isDiscreteSolOn_vel_lip hψ hs0 hsol hv i)

/-- Definitional unfolding of `discreteTrajToRepPath`. -/
lemma discreteTrajToRepPath_def {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ) (hT : 0 ≤ T)
    (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v) (i : Fin N) :
    discreteTrajToRepPath hψ hT γ₀ hsol i =
      let hs0 : 0 ≤ s := (γ₀ i).nonneg_speed
      let hv₀ : InVelSpace s 0 (fun j ↦ (γ₀ j).vel) := RepPathSpace.vel_mem_inVelSpace γ₀
      let hv : InVelSpace s T v := inVelSpace_of_isDiscreteSolOn hψ hs0 hv₀ hsol
      RepPathSpace.extendFromZero hT (γ₀ i) (v i) (hsol.vel_eq_ic i le_rfl)
        ((hv.continuousOn i).mono Icc_subset_Iic_self)
        (fun _ ht ↦ hv.norm_le i ht.2) (isDiscreteSolOn_vel_lip hψ hs0 hsol hv i) := by rfl

/-- Physical-time position evaluation of `discreteTrajToRepPath` recovers `x i t` on `(-∞, T]`. -/
@[simp]
lemma discreteTrajToRepPath_pos {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ) (hT : 0 ≤ T)
    (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v)
    (i : Fin N) {t : ℝ} (ht : t ≤ T) :
    (discreteTrajToRepPath hψ hT γ₀ hsol i).pos t = x i t := by
  rw [discreteTrajToRepPath_def]; rcases le_or_gt t 0 with ht0 | hgt
  · rw [RepPathSpace.extendFromZero_pos_le hT (γ₀ i) _ _ _ _ _ ht0, hsol.pos_eq_ic i ht0]
  · rw [RepPathSpace.extendFromZero_pos_mem hT (γ₀ i) _ _ _ _ _ ⟨hgt.le, ht⟩,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hgt.le
        ((hsol.continuousOn_pos i).mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht)))
        (fun u hu ↦ ((hsol.hasDerivWithinAt_pos i ⟨hu.1.le, hu.2.le.trans ht⟩).hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le ht))).hasDerivWithinAt)
        ((hsol.continuousOn_vel i).mono ((uIcc_of_le hgt.le).symm ▸
          Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht))).intervalIntegrable,
      ← hsol.pos_eq_ic i le_rfl]; abel

/-- Physical-time velocity evaluation of `discreteTrajToRepPath` recovers `v i t` on `(-∞, T]`. -/
@[simp]
lemma discreteTrajToRepPath_vel {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ) (hT : 0 ≤ T)
    (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v)
    (i : Fin N) {t : ℝ} (ht : t ≤ T) :
    (discreteTrajToRepPath hψ hT γ₀ hsol i).vel t = v i t := by
  rw [discreteTrajToRepPath_def]; rcases le_or_gt t 0 with ht0 | hgt
  · rw [RepPathSpace.extendFromZero_vel_le hT (γ₀ i) _ _ _ _ _ ht0, hsol.vel_eq_ic i ht0]
  · exact RepPathSpace.extendFromZero_vel_mem hT (γ₀ i) _ _ _ _ _ ⟨hgt.le, ht⟩

/-- Initial-history restriction of `discreteTrajToRepPath` recovers `γ₀ i`. -/
@[simp]
lemma discreteTrajToRepPath_initRestr {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ) (hT : 0 ≤ T)
    (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v) (i : Fin N) :
    (discreteTrajToRepPath hψ hT γ₀ hsol i).initRestr hT = γ₀ i := by
  rw [discreteTrajToRepPath_def]; exact RepPathSpace.restr_extendFromZero hT (γ₀ i) _ _ _ _ _

/-- Time-restriction compatibility of `discreteTrajToRepPath` on `[0, t] ⊆ [0, T]`. -/
@[simp]
lemma discreteTrajToRepPath_restr {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T t : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ : IsInfluenceFn ψ Lψ) (hT : 0 ≤ T)
    (ht0 : 0 ≤ t) (ht : t ≤ T) (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v) (i : Fin N) :
    (discreteTrajToRepPath hψ hT γ₀ hsol i).restr ht =
      discreteTrajToRepPath hψ ht0 γ₀ (hsol.mono_time ht) i :=
  RepPathSpace.ext_of_Iic
    (fun _ hu ↦ by simp [RepPathSpace.restr_pos ht _ hu, hu.trans ht, hu])
    (fun _ hu ↦ by simp [RepPathSpace.restr_vel ht _ hu, hu.trans ht, hu])

/-- Evaluation of the mean-field force operator `mfForce` on an empirical trajectory measure
`WT.empirical hN γ` as the `1 / N`-weighted discrete Cucker–Smale sum (`\eqref{atomic}`). -/
theorem mfForce_empirical {s T : ℝ} {d N : ℕ} (ψ : ℝ → ℝ) (c t : ℝ) (hN : 0 < N)
    (γ : Fin N → RepPathSpace s T d) (x_pt v_pt : EuclideanSpace ℝ (Fin d)) :
    mfForce ψ c t (WT.empirical hN γ) x_pt v_pt =
      (1 / (N : ℝ)) • ∑ j : Fin N,
        ψ ‖(γ j).pos (t - delayTime c (γ j).pos x_pt t) - x_pt‖ •
          ((γ j).vel (t - delayTime c (γ j).pos x_pt t) - v_pt) := by
  have heq : (WT.empirical hN γ).toMeasure =
      (TauCeti.Probability.empiricalFiniteMeasure γ : Measure (RepPathSpace s T d)) := by
    rw [WT.toMeasure_empirical, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
      Fintype.card_fin]
  rw [mfForce_def, heq,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin, ← one_div]; simp only [mfGamma_def, mfPi_def]

/-- Explicit propagation-of-chaos error constant scaling the `O(1 / N)` discrepancy between the
`(N - 1)⁻¹`-normalized discrete particle dynamics and the `N⁻¹`-normalized mean-field force. -/
noncomputable def particleErrorConst (c s T Lψ : ℝ) : ℝ :=
  let s0 := max s 0; let T0 := max T 0; let A := 2 * s0 / (c - s) * (c * Lψ + 1)
  (1 + T0) * (2 * s0 * T0 * Real.exp ((A * T0 + 1) * T0)) *
    Real.exp (((1 + T0) * zGronwallBarRate c s Lψ T) * T0)

/-- Definitional unfolding of `particleErrorConst`. -/
lemma particleErrorConst_def (c s T Lψ : ℝ) :
    particleErrorConst c s T Lψ =
      let s0 := max s 0; let T0 := max T 0; let A := 2 * s0 / (c - s) * (c * Lψ + 1)
      (1 + T0) * (2 * s0 * T0 * Real.exp ((A * T0 + 1) * T0)) *
        Real.exp (((1 + T0) * zGronwallBarRate c s Lψ T) * T0) := by rfl

/-- Nonnegativity of `particleErrorConst c s T Lψ`. -/
lemma particleErrorConst_nonneg (c s T Lψ : ℝ) : 0 ≤ particleErrorConst c s T Lψ := by
  rw [particleErrorConst_def]; positivity [le_max_right s 0, le_max_right T 0]

private lemma discrete_char_dist_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsc : s < c) (hT : 0 ≤ T)
    (hN2 : 2 ≤ N) (hN : 0 < N) (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v) (i : Fin N) :
    let γ := discreteTrajToRepPath hψ hT γ₀ hsol; let ρ_N := WT.empirical hN γ
    let A := 2 * s / (c - s) * (c * Lψ + 1)
    dist (γ i) (charMap hψ hsc hT ρ_N (γ₀ i)) ≤
      (1 + T) * (2 * s * T * Real.exp ((A * T + 1) * T) / (N : ℝ)) := by
  intro γ ρ_N A
  have hc0 : 0 < c := hs0.trans_lt hsc; have hcs : 0 < c - s := sub_pos.mpr hsc
  have hA : 0 ≤ A := by have hL : 0 ≤ Lψ := hψ.nonneg_lip; positivity
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let ζi := charMap hψ hsc hT ρ_N (γ₀ i); have hζ := isMeanFieldChar_charMap hψ hsc hT ρ_N (γ₀ i)
  let M : ℝ := 2 * s * T * Real.exp ((A * T + 1) * T) / (N : ℝ); have hM : 0 ≤ M := by positivity
  obtain ⟨τ, hτ, hv_deriv⟩ := hsol.exists_delay
  let S_sum : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ ∑ j : Fin N,
    ψ ‖mfGamma c u ((γ i).pos u) (γ j) - (γ i).pos u‖ •
      (mfPi c u ((γ i).pos u) (γ j) - (γ i).vel u)
  let D_i : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ (1 / ((N : ℝ) - 1)) • S_sum u
  have hmf_S (u : ℝ) : mfForce ψ c u ρ_N ((γ i).pos u) ((γ i).vel u) = (1 / (N : ℝ)) • S_sum u :=
    by rw [mfForce_empirical ψ c u hN γ]; simp only [S_sum, mfGamma_def, mfPi_def]
  have hF_along (η : RepPathSpace s T d) :
      ContinuousOn (fun u ↦ mfForce ψ c u ρ_N (η.pos u) (η.vel u)) (Icc 0 T) :=
    (continuousOn_mfForce hψ hsc ρ_N).comp (f := fun t ↦ (t, (η.pos t, η.vel t)))
      (continuous_id.prodMk (η.continuous_pos.prodMk η.continuous_vel)).continuousOn
      fun _ hu ↦ ⟨hu.2, mem_univ _⟩
  have hD_cont : ContinuousOn D_i (Icc 0 T) :=
    ((hF_along (γ i)).const_smul ((N : ℝ) / ((N : ℝ) - 1))).congr fun u _ ↦ by
      change D_i u = ((N : ℝ) / ((N : ℝ) - 1)) • mfForce ψ c u ρ_N ((γ i).pos u) ((γ i).vel u)
      dsimp only [D_i]; rw [hmf_S u, smul_smul]; congr 1; field_simp [hN_real.ne', hN1_pos.ne']
  have hγ_deriv : ∀ u ∈ Icc 0 T, HasDerivWithinAt (γ i).vel (D_i u) (Icc 0 T) u := fun u hu ↦ by
    refine ((hv_deriv i u hu).congr (fun w hw ↦ discreteTrajToRepPath_vel hψ hT γ₀ hsol i hw.2)
      (discreteTrajToRepPath_vel hψ hT γ₀ hsol i hu.2)).congr_deriv
      (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
    have hst := (hτ i j u hu).2.1
    rw [stateDelayEq_iff, ← discreteTrajToRepPath_pos hψ hT γ₀ hsol i hu.2,
      ← discreteTrajToRepPath_pos hψ hT γ₀ hsol j (by linarith [(hτ i j u hu).1, hu.2])] at hst
    have hτ_eq : τ i j u = delayTime c (γ j).pos ((γ i).pos u) u := eq_delayTime_of_stateDelayEq
      hsc (fun a ha b hb ↦ (γ j).norm_pos_sub_le (ha.trans hu.2) (hb.trans hu.2))
      (hτ i j u hu).1 ((stateDelayEq_iff _ _ _ _ _).mpr hst)
    have hret' : u - delayTime c (γ j).pos ((γ i).pos u) u ≤ T := by
      linarith [delayTime_nonneg c (γ j).pos ((γ i).pos u) u, hu.2]
    rw [hτ_eq, ← discreteTrajToRepPath_pos hψ hT γ₀ hsol j hret',
      ← discreteTrajToRepPath_pos hψ hT γ₀ hsol i hu.2,
      ← discreteTrajToRepPath_vel hψ hT γ₀ hsol j hret',
      ← discreteTrajToRepPath_vel hψ hT γ₀ hsol i hu.2, ← mfGamma_def, ← mfPi_def]
  have hγ_vel_eq (r : ℝ) (hr : r ∈ Icc 0 T) :
      (γ i).vel r = (γ₀ i).vel 0 + ∫ u in (0 : ℝ)..r, D_i u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1
      ((γ i).continuousOn_vel.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hr.2)))
      (fun u hu ↦ ((hγ_deriv u ⟨hu.1.le, hu.2.le.trans hr.2⟩).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le hr.2))).hasDerivWithinAt) ((hD_cont.mono
          (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable),
      ← RepPathSpace.initRestr_vel hT (γ i) le_rfl, discreteTrajToRepPath_initRestr]; abel
  have hdisc_bd : ∀ u ∈ Icc 0 T,
      ‖D_i u - mfForce ψ c u ρ_N ((γ i).pos u) ((γ i).vel u)‖ ≤ 2 * s / (N : ℝ) := fun u hu ↦ by
    have hS_norm : ‖S_sum u‖ ≤ ((N : ℝ) - 1) * (2 * s) := by
      dsimp only [S_sum]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mfPi_def,
        delayTime_self hsc fun a ha b hb ↦ (γ i).norm_pos_sub_le (ha.trans hu.2) (hb.trans hu.2),
        sub_zero, sub_self, smul_zero, zero_add]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * s) fun j _ ↦ ?_).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]))
      rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
      exact (mul_le_mul (hψ.le_one (norm_nonneg _)) ((norm_sub_le _ _).trans
        (add_le_add (norm_mfPi_le _ _ _ _) ((γ i).norm_vel_le u))) (norm_nonneg _) zero_le_one
        ).trans_eq (by ring)
    rw [hmf_S u, show D_i u - (1 / (N : ℝ)) • S_sum u = (1 / ((N : ℝ) * ((N : ℝ) - 1))) • S_sum u
        by dsimp only [D_i]; rw [← sub_smul]; congr 1; field_simp [hN_real.ne', hN1_pos.ne']; ring,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hS_norm (by positivity)).trans_eq
      (by field_simp [hN_real.ne', hN1_pos.ne'])
  let vSub : ℝ → ℝ := fun r ↦ ‖(γ i).vel r - ζi.vel r‖
  have hv_cont : ContinuousOn vSub (Icc 0 T) :=
    ((γ i).continuous_vel.sub ζi.continuous_vel).norm.continuousOn
  have hpos_int :
      ∀ u ∈ Icc 0 T, ‖(γ i).pos u - ζi.pos u‖ ≤ ∫ w in (0 : ℝ)..u, vSub w := fun u hu ↦ by
    have hp0 : (γ i).pos 0 = ζi.pos 0 := by
      rw [← RepPathSpace.initRestr_pos hT (γ i) le_rfl, ← RepPathSpace.initRestr_pos hT ζi le_rfl,
        discreteTrajToRepPath_initRestr, initRestr_charMap]
    rw [show (γ i).pos u - ζi.pos u = ∫ w in (0 : ℝ)..u, ((γ i).vel w - ζi.vel w) by
      rw [intervalIntegral.integral_sub ((γ i).continuous_vel.intervalIntegrable 0 u)
        (ζi.continuous_vel.intervalIntegrable 0 u), ← (γ i).pos_sub_eq_integral hT hu.2,
        ← ζi.pos_sub_eq_integral hT hu.2, hp0]; abel]
    exact intervalIntegral.norm_integral_le_integral_norm hu.1
  have hgron_hyp : ∀ r ∈ Icc 0 T,
      vSub r ≤ (2 * s * T / (N : ℝ)) + (A * T + 1) * ∫ u in (0 : ℝ)..r, vSub u := fun r hr ↦ by
    have hsub_r : uIcc 0 r ⊆ Icc 0 T := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have hD_int := (hD_cont.mono hsub_r).intervalIntegrable (μ := volume)
    have hF_int := ((hF_along ζi).mono hsub_r).intervalIntegrable (μ := volume)
    have hv_int := (hv_cont.mono hsub_r).intervalIntegrable (μ := volume)
    have hbd1 : vSub r ≤ ∫ u in (0 : ℝ)..r, ‖D_i u - mfForce ψ c u ρ_N (ζi.pos u) (ζi.vel u)‖ := by
      change ‖(γ i).vel r - ζi.vel r‖ ≤ _; rw [hγ_vel_eq r hr, hζ.vel_eq hr,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hD_int hF_int]
      exact intervalIntegral.norm_integral_le_integral_norm hr.1
    have hbd2 : ∫ u in (0 : ℝ)..r, ‖D_i u - mfForce ψ c u ρ_N (ζi.pos u) (ζi.vel u)‖ ≤
        ∫ u in (0 : ℝ)..r, (2 * s / (N : ℝ) + A * (∫ w in (0 : ℝ)..r, vSub w) + vSub u) := by
      refine intervalIntegral.integral_mono_on hr.1 (hD_int.sub hF_int).norm
        (intervalIntegrable_const.add hv_int) fun u hu ↦ ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hr.2⟩
      have htri := norm_sub_le_norm_sub_add_norm_sub (D_i u)
        (mfForce ψ c u ρ_N ((γ i).pos u) ((γ i).vel u)) (mfForce ψ c u ρ_N (ζi.pos u) (ζi.vel u))
      have hcoeff : Lψ * (c / (c - s)) * (s + ‖(γ i).vel u‖) + 2 * s / (c - s) ≤ A :=
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((γ i).norm_vel_le u))
          (mul_nonneg hψ.nonneg_lip (div_nonneg hc0.le hcs.le))) le_rfl).trans_eq
          (by dsimp only [A]; field_simp [hcs.ne']; ring)
      have hsp := (norm_mfForce_sub_space_le hψ huT.2 hsc ρ_N ((γ i).pos u) (ζi.pos u) ((γ i).vel u)
        (ζi.vel u)).trans (add_le_add ((mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ((hpos_int u huT).trans (intervalIntegral.integral_mono_interval
          le_rfl hu.1 hu.2 (.of_forall fun _ ↦ norm_nonneg _) hv_int)) hA)) le_rfl)
      linarith [hdisc_bd u huT]
    have hconst : ∫ u in (0 : ℝ)..r, (2 * s / (N : ℝ) + A * (∫ w in (0 : ℝ)..r, vSub w) + vSub u) =
        r * (2 * s / (N : ℝ) + A * ∫ w in (0 : ℝ)..r, vSub w) + ∫ u in (0 : ℝ)..r, vSub u := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hv_int,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hrT : r * (2 * s / (N : ℝ) + A * ∫ w in (0 : ℝ)..r, vSub w) ≤
        T * (2 * s / (N : ℝ) + A * ∫ w in (0 : ℝ)..r, vSub w) :=
      mul_le_mul_of_nonneg_right hr.2 (add_nonneg (by positivity)
        (mul_nonneg hA (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ norm_nonneg _)))
    exact (hbd1.trans (hbd2.trans_eq hconst)).trans ((add_le_add hrT le_rfl).trans_eq (by ring))
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hv_cont (by positivity) hgron_hyp
  have hv_bd (r : ℝ) (hr : r ∈ Icc 0 T) : vSub r ≤ M :=
    (hgron r hr).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show (A * T + 1) * (r - 0)
      ≤ (A * T + 1) * T by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hr.2 (by positivity)))
      (by positivity)).trans_eq (by dsimp only [M]; ring))
  refine (RepPathSpace.dist_le_add_of_bounds (mul_nonneg hT hM) hM (M₁ := T * M) (M₂ := M)
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)).trans_eq (by ring)
  · rcases le_or_gt r 0 with hr0 | hgt
    · rw [← RepPathSpace.initRestr_pos hT (γ i) hr0, ← RepPathSpace.initRestr_pos hT ζi hr0,
        discreteTrajToRepPath_initRestr, initRestr_charMap, sub_self, norm_zero]
      exact mul_nonneg hT hM
    · refine (hpos_int r ⟨hgt.le, hr⟩).trans ((intervalIntegral.integral_mono_on hgt.le
        ((hv_cont.mono (by rw [uIcc_of_le hgt.le]; exact Icc_subset_Icc_right hr)
          ).intervalIntegrable (μ := volume)) intervalIntegrable_const
        fun w hw ↦ hv_bd w ⟨hw.1, hw.2.trans hr⟩).trans ?_)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hr hM
  · rcases le_or_gt r 0 with hr0 | hgt
    · rw [← RepPathSpace.initRestr_vel hT (γ i) hr0, ← RepPathSpace.initRestr_vel hT ζi hr0,
        discreteTrajToRepPath_initRestr, initRestr_charMap, sub_self, norm_zero]; exact hM
    · exact hv_bd r ⟨hgt.le, hr⟩

private lemma discrete_charPush_defect_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (hN2 : 2 ≤ N) (hN : 0 < N)
    (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v) :
    let γ := discreteTrajToRepPath hψ hT γ₀ hsol; let ρ_N := WT.empirical hN γ
    let A := 2 * s / (c - s) * (c * Lψ + 1)
    dist ρ_N (charPush hψ hsc hT ρ_N (WT.empirical hN γ₀)) ≤
      (1 + T) * (2 * s * T * Real.exp ((A * T + 1) * T)) / (N : ℝ) := by
  intro γ ρ_N A
  have hs0 : 0 ≤ s := (γ₀ ⟨0, hN⟩).nonneg_speed
  let ζ : Fin N → RepPathSpace s T d := fun i ↦ charMap hψ hsc hT ρ_N (γ₀ i)
  rw [charPush_def, WT.map_empirical _ (measurable_charMap hψ hsc hT ρ_N)
    (lipschitzWith_charMap hψ hsc hT ρ_N) hN γ₀]
  let M : ℝ := 2 * s * T * Real.exp ((A * T + 1) * T) / (N : ℝ)
  have hsum : ∑ i : Fin N, dist (γ i) (ζ i) ≤ (N : ℝ) * ((1 + T) * M) :=
    (Finset.sum_le_card_nsmul Finset.univ _ ((1 + T) * M) fun i _ ↦
      discrete_char_dist_le hψ hs0 hsc hT hN2 hN γ₀ hsol i).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  exact (WT.dist_empirical_le hN γ ζ).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [M]; field_simp))

/-- Quantitative propagation-of-chaos estimate (`\label{cor:convergence}`, `\eqref{atomic}`):
`dist (WT.empirical hN (discreteTrajToRepPath ...)) (meanFieldSol ... ρ₀) ≤ M_T * W₀ + C_T / N`. -/
theorem dist_empirical_meanFieldSol_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (hN2 : 2 ≤ N) (hN : 0 < N)
    (γ₀ : Fin N → RepPathSpace s 0 d)
    (hsol : IsDiscreteSolOn ψ c (fun i ↦ (γ₀ i).pos) (fun i ↦ (γ₀ i).vel) T x v)
    (ρ₀ : WT s 0 d) :
    dist (WT.empirical hN (discreteTrajToRepPath hψ hT γ₀ hsol)) (meanFieldSol hψ hsc hT ρ₀) ≤
      stabilityConst c s T Lψ * dist (WT.empirical hN γ₀) ρ₀ +
        particleErrorConst c s T Lψ / (N : ℝ) := by
  have hs0 : 0 ≤ s := (γ₀ ⟨0, hN⟩).nonneg_speed
  refine (dist_le_of_approx_meanFieldSol hψ hs0 hsc hT (WT.empirical hN γ₀) ρ₀ _
    (discrete_charPush_defect_le hψ hsc hT hN2 hN γ₀ hsol)).trans_eq ?_
  rw [stabilityConst_def, particleErrorConst_def]; simp only [max_eq_left hs0, max_eq_left hT]; ring

/-- Particle convergence along any sequence `N_seq → ∞`. -/
theorem tendsto_empirical_meanFieldSol {d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d)
    {N_seq : ℕ → ℕ} (hN : ∀ k, 2 ≤ N_seq k) (hN_top : Tendsto N_seq atTop atTop)
    (γ₀ : ∀ k, Fin (N_seq k) → RepPathSpace s 0 d)
    {x v : ∀ k, Fin (N_seq k) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : ∀ k, IsDiscreteSolOn ψ c (fun i ↦ (γ₀ k i).pos) (fun i ↦ (γ₀ k i).vel) T (x k) (v k))
    (hconv : Tendsto (fun k ↦ dist (WT.empirical (zero_lt_two.trans_le (hN k)) (γ₀ k)) ρ₀)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (WT.empirical (zero_lt_two.trans_le (hN k))
      (discreteTrajToRepPath hψ hT (γ₀ k) (hsol k))) (meanFieldSol hψ hsc hT ρ₀))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ dist_empirical_meanFieldSol_le hψ hsc hT
    (hN k) (zero_lt_two.trans_le (hN k)) (γ₀ k) (hsol k) ρ₀) (by
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      (hconv.const_mul (stabilityConst c s T Lψ)).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN_top)))

/-- Direct particle-count convergence indexed by `k ↦ k + 2`. -/
theorem tendsto_empirical_meanFieldSol_nat {d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d)
    (γ₀ : ∀ k : ℕ, Fin (k + 2) → RepPathSpace s 0 d)
    {x v : ∀ k : ℕ, Fin (k + 2) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : ∀ k, IsDiscreteSolOn ψ c (fun i ↦ (γ₀ k i).pos) (fun i ↦ (γ₀ k i).vel) T (x k) (v k))
    (hconv : Tendsto (fun k ↦ dist (WT.empirical (Nat.succ_pos _) (γ₀ k)) ρ₀) atTop (𝓝 0)) :
    Tendsto (fun k ↦ dist (WT.empirical (Nat.succ_pos _)
      (discreteTrajToRepPath hψ hT (γ₀ k) (hsol k))) (meanFieldSol hψ hsc hT ρ₀))
      atTop (𝓝 0) :=
  (tendsto_empirical_meanFieldSol hψ hsc hT ρ₀ (fun k ↦ Nat.le_add_left 2 k)
    (tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 2) tendsto_id) γ₀ hsol
    (hconv.congr fun _ ↦ rfl)).congr fun _ ↦ rfl

/-- Topological convergence in `WT s T d` of empirical laws. -/
theorem tendsto_empirical_nhds_meanFieldSol {d : ℕ} {ψ : ℝ → ℝ} {Lψ c s T : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d)
    {N_seq : ℕ → ℕ} (hN : ∀ k, 2 ≤ N_seq k) (hN_top : Tendsto N_seq atTop atTop)
    (γ₀ : ∀ k, Fin (N_seq k) → RepPathSpace s 0 d)
    {x v : ∀ k, Fin (N_seq k) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : ∀ k, IsDiscreteSolOn ψ c (fun i ↦ (γ₀ k i).pos) (fun i ↦ (γ₀ k i).vel) T (x k) (v k))
    (hconv : Tendsto (fun k ↦ WT.empirical (zero_lt_two.trans_le (hN k)) (γ₀ k)) atTop (𝓝 ρ₀)) :
    Tendsto (fun k ↦ WT.empirical (zero_lt_two.trans_le (hN k))
      (discreteTrajToRepPath hψ hT (γ₀ k) (hsol k))) atTop (𝓝 (meanFieldSol hψ hsc hT ρ₀)) :=
  tendsto_iff_dist_tendsto_zero.mpr <| tendsto_empirical_meanFieldSol hψ hsc hT ρ₀ hN hN_top γ₀ hsol
    (tendsto_iff_dist_tendsto_zero.mp hconv)

end ParticleApproximation

section FokkerPlanck

/-- Phase-space evaluation map `(X_t, V_t) : RepPathSpace s T d → ℝ^d × ℝ^d` (`\eqref{XtVt}`). -/
noncomputable def phaseSpaceEval {s T : ℝ} {d : ℕ} (t : ℝ) (γ : RepPathSpace s T d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := (γ.pos t, γ.vel t)

/-- Definitional unfolding of `phaseSpaceEval`. -/
lemma phaseSpaceEval_def {s T : ℝ} {d : ℕ} (t : ℝ) (γ : RepPathSpace s T d) :
    phaseSpaceEval t γ = (γ.pos t, γ.vel t) := by rfl

/-- `1`-Lipschitz continuity of `phaseSpaceEval t` on `RepPathSpace s T d`. -/
lemma lipschitzWith_phaseSpaceEval {s T : ℝ} {d : ℕ} (t : ℝ) :
    LipschitzWith 1 (phaseSpaceEval (s := s) (T := T) (d := d) t) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, phaseSpaceEval_def, phaseSpaceEval_def, Prod.dist_eq]
    exact max_le ((RepPathSpace.lipschitzWith_pos_apply t).dist_le_mul γ ξ |>.trans_eq
      (one_mul _)) ((RepPathSpace.lipschitzWith_vel_apply t).dist_le_mul γ ξ |>.trans_eq
      (one_mul _))

/-- Continuity of `phaseSpaceEval t`. -/
lemma continuous_phaseSpaceEval {s T : ℝ} {d : ℕ} (t : ℝ) :
    Continuous (phaseSpaceEval (s := s) (T := T) (d := d) t) :=
  (lipschitzWith_phaseSpaceEval t).continuous

/-- Borel measurability of `phaseSpaceEval t`. -/
lemma measurable_phaseSpaceEval {s T : ℝ} {d : ℕ} (t : ℝ) :
    Measurable (phaseSpaceEval (s := s) (T := T) (d := d) t) :=
  (continuous_phaseSpaceEval t).measurable

/-- Single-time phase-space marginal `g_t := (X_t, V_t)#ρ` on `ℝ^d × ℝ^d`. -/
noncomputable def phaseSpaceMarginal {s T : ℝ} {d : ℕ} (t : ℝ) (ρ : WT s T d) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  ρ.toMeasure.map (phaseSpaceEval t)

/-- Definitional unfolding of `phaseSpaceMarginal`. -/
lemma phaseSpaceMarginal_def {s T : ℝ} {d : ℕ} (t : ℝ) (ρ : WT s T d) :
    phaseSpaceMarginal t ρ = ρ.toMeasure.map (phaseSpaceEval t) := by rfl

/-- `phaseSpaceMarginal t ρ` is a Borel probability measure on `ℝ^d × ℝ^d`. -/
instance instIsProbabilityMeasurePhaseSpaceMarginal {s T : ℝ} {d : ℕ} (t : ℝ) (ρ : WT s T d) :
    IsProbabilityMeasure (phaseSpaceMarginal t ρ) :=
  phaseSpaceMarginal_def t ρ ▸
    (Measure.isProbabilityMeasure_map_iff (measurable_phaseSpaceEval t).aemeasurable).mpr
      inferInstance

private lemma continuousOn_joint {s T : ℝ} {d : ℕ} (hs0 : 0 ≤ s) :
    ContinuousOn (fun p : ℝ × RepPathSpace s T d ↦ p.2.pos p.1) (Iic T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × RepPathSpace s T d ↦ p.2.vel p.1) (Iic T ×ˢ univ) := by
  refine ⟨(LipschitzOnWith.of_dist_le_mul (K := (1 + s).toNNReal) fun p hp q hq ↦ ?_
    ).continuousOn, (LipschitzOnWith.of_dist_le_mul (K := (1 + 2 * s).toNNReal) fun p hp q hq ↦
    ?_).continuousOn⟩
  · rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, Prod.dist_eq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
      (((RepPathSpace.lipschitzWith_pos_apply p.1).dist_le_mul p.2 q.2).trans (by
        simpa only [NNReal.coe_one, one_mul] using le_max_right (dist p.1 q.1) (dist p.2 q.2)))
      ((q.2.norm_pos_sub_le hp.1 hq.1).trans (mul_le_mul_of_nonneg_left
        (le_max_left (dist p.1 q.1) (dist p.2 q.2)) hs0))).trans_eq
      (by simp only [Real.dist_eq]; ring))
  · rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, Prod.dist_eq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
      (((RepPathSpace.lipschitzWith_vel_apply p.1).dist_le_mul p.2 q.2).trans (by
        simpa only [NNReal.coe_one, one_mul] using le_max_right (dist p.1 q.1) (dist p.2 q.2)))
      ((q.2.norm_vel_sub_le hp.1 hq.1).trans (mul_le_mul_of_nonneg_left
        (le_max_left (dist p.1 q.1) (dist p.2 q.2)) (mul_nonneg zero_le_two hs0)))).trans_eq
      (by simp only [Real.dist_eq]; ring))

/-- Weak transport identity for `g_t := (X_t, V_t)#ρ` along `meanFieldSol`. -/
theorem hasDerivWithinAt_integral_phaseSpaceMarginal {ψ : ℝ → ℝ} {Lψ s T c : ℝ} {d : ℕ}
    (hψ : IsInfluenceFn ψ Lψ) (hsc : s < c) (hT : 0 ≤ T) (ρ₀ : WT s 0 d)
    {φ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    {φ' : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
    (hφ_deriv : ∀ p, HasFDerivAt φ (φ' p) p) (hφ'_cont : Continuous φ')
    (hφ'_bdd : ∃ M, ∀ p, ‖φ' p‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let ρ := meanFieldSol hψ hsc hT ρ₀
    (∫ p, φ p ∂(phaseSpaceMarginal t ρ) = ∫ γ, φ (phaseSpaceEval t γ) ∂ρ.toMeasure) ∧
      HasDerivWithinAt (fun u ↦ ∫ p, φ p ∂(phaseSpaceMarginal u ρ))
        (∫ γ, φ' (γ.pos t, γ.vel t) (γ.vel t, mfForce ψ c t ρ (γ.pos t) (γ.vel t)) ∂ρ.toMeasure)
        (Icc 0 T) t := by
  intro ρ; have hs0 : 0 ≤ s := (Measure.nonempty_of_neZero (μ := ρ₀.toMeasure)).some.nonneg_speed
  obtain ⟨M₀, hM₀⟩ := hφ'_bdd; let M := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hφ'_le : ∀ p, ‖φ' p‖ ≤ M := fun p ↦ (hM₀ p).trans (le_max_left M₀ 0)
  have hφ_lip : LipschitzWith M.toNNReal φ := LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [Real.coe_toNNReal M hM, Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hφ_deriv z).hasFDerivWithinAt) (fun z _ ↦ hφ'_le z) (mem_univ q) (mem_univ p)
  have hpush_eq (u : ℝ) :
      ∫ p, φ p ∂(phaseSpaceMarginal u ρ) = ∫ γ, φ (phaseSpaceEval u γ) ∂ρ.toMeasure := by
    rw [phaseSpaceMarginal_def, integral_map (measurable_phaseSpaceEval u).aemeasurable
      hφ_lip.continuous.aestronglyMeasurable]
  refine ⟨hpush_eq t, ?_⟩
  let Z := charMap hψ hsc hT ρ; have hZ_meas := measurable_charMap hψ hsc hT ρ
  have hZ_lip := lipschitzWith_charMap hψ hsc hT ρ
  have hρ_map : ρ.toMeasure = ρ₀.toMeasure.map Z := by
    have hcp : ρ = charPush hψ hsc hT ρ ρ₀ := (charPush_meanFieldSol hψ hsc hT ρ₀).symm
    conv_lhs => rw [hcp]; rw [charPush_def, WT.toMeasure_map]
  let Ψ : ℝ → RepPathSpace s T d → ℝ := fun u γ ↦
    φ' (γ.pos u, γ.vel u) (γ.vel u, mfForce ψ c u ρ (γ.pos u) (γ.vel u))
  have hΨ_joint : ContinuousOn (Function.uncurry Ψ) (Icc 0 T ×ˢ univ) := by
    have hj := continuousOn_joint (T := T) (d := d) hs0
    have hpos_j := hj.1.mono (Set.prod_mono (Icc_subset_Iic_self (a := (0 : ℝ))) Subset.rfl)
    have hvel_j := hj.2.mono (Set.prod_mono (Icc_subset_Iic_self (a := (0 : ℝ))) Subset.rfl)
    have hmf_j := (continuousOn_mfForce hψ hsc ρ).comp
      (f := fun p : ℝ × RepPathSpace s T d ↦ (p.1, (p.2.pos p.1, p.2.vel p.1)))
      (continuous_fst.continuousOn.prodMk (hpos_j.prodMk hvel_j)) fun _ hp ↦ ⟨hp.1.2, mem_univ _⟩
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((hφ'_cont.comp_continuousOn (hpos_j.prodMk hvel_j)).prodMk (hvel_j.prodMk hmf_j))
  have hΨ_bd : ∀ u ∈ Icc 0 T, ∀ γ : RepPathSpace s T d, ‖Ψ u γ‖ ≤ M * (2 * s) := fun u _ γ ↦ by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hφ'_le _) ?_ (norm_nonneg _) hM)
    rw [Prod.norm_mk]; exact max_le ((γ.norm_vel_le u).trans (by linarith))
      ((norm_mfForce_le hψ ρ (γ.pos u) (γ.vel u)).trans (by linarith [γ.norm_vel_le u]))
  let G : ℝ → ℝ := fun u ↦ ∫ γ, Ψ u γ ∂ρ.toMeasure
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    continuousOn_of_dominated (bound := fun _ ↦ M * (2 * s))
      (fun u hu ↦ (hΨ_joint.comp_continuous (continuous_const.prodMk continuous_id)
        fun γ ↦ ⟨hu, mem_univ γ⟩).aestronglyMeasurable)
      (fun u hu ↦ .of_forall fun γ ↦ hΨ_bd u hu γ) (integrable_const _)
      (.of_forall fun γ ↦ hΨ_joint.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu ↦ ⟨hu, mem_univ γ⟩)
  have hrep_Icc : ∀ u ∈ Icc 0 T, ∫ p, φ p ∂(phaseSpaceMarginal u ρ) =
      (∫ γ₀, φ (phaseSpaceEval 0 (Z γ₀)) ∂ρ₀.toMeasure) + ∫ r in (0 : ℝ)..u, G r := fun u hu ↦ by
    rw [hpush_eq u, hρ_map, integral_map (f := fun γ ↦ φ (phaseSpaceEval u γ)) hZ_meas.aemeasurable
      (hφ_lip.continuous.comp (continuous_phaseSpaceEval u)).aestronglyMeasurable]
    have hpt (γ₀ : RepPathSpace s 0 d) : φ (phaseSpaceEval u (Z γ₀)) =
        φ (phaseSpaceEval 0 (Z γ₀)) + ∫ r in (0 : ℝ)..u, Ψ r (Z γ₀) := by
      have hchar := (isMeanFieldChar_iff_hasDerivWithinAt hψ hsc hT ρ γ₀ (Z γ₀)).mp
        (isMeanFieldChar_charMap hψ hsc hT ρ γ₀)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
        (hφ_lip.continuous.comp ((Z γ₀).continuous_pos.prodMk (Z γ₀).continuous_vel)).continuousOn
        (fun r hr ↦ (((hφ_deriv (phaseSpaceEval r (Z γ₀))).comp_hasDerivWithinAt r
          (HasDerivAtFilter.prodMk ((Z γ₀).hasDerivWithinAt_pos_Icc ⟨hr.1.le, hr.2.le.trans hu.2⟩)
            (hchar.2 r ⟨hr.1.le, hr.2.le.trans hu.2⟩))).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hu.2))).hasDerivWithinAt)
        ((hΨ_joint.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦
          ⟨Icc_subset_Icc_right hu.2 hr, mem_univ _⟩).mono (by rw [uIcc_of_le hu.1])
          ).intervalIntegrable
      change ∫ r in (0 : ℝ)..u, Ψ r (Z γ₀) =
        φ (phaseSpaceEval u (Z γ₀)) - φ (phaseSpaceEval 0 (Z γ₀)) at hftc; rw [hftc]; abel
    have hprod_int : Integrable (Function.uncurry fun r γ₀ ↦ Ψ r (Z γ₀))
        ((volume.restrict (uIoc 0 u)).prod ρ₀.toMeasure) := by
      have := Real.isFiniteMeasure_restrict_Icc 0 u
      have : IsFiniteMeasure ((volume.prod ρ₀.toMeasure).restrict (Icc 0 u ×ˢ univ)) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]; infer_instance
      have hprod_cont : ContinuousOn (fun p : ℝ × RepPathSpace s 0 d ↦ Ψ p.1 (Z p.2))
          (Icc 0 u ×ˢ univ) := hΨ_joint.comp (f := fun p : ℝ × RepPathSpace s 0 d ↦ (p.1, Z p.2))
        (continuous_fst.prodMk (hZ_lip.continuous.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hu.2⟩, mem_univ _⟩
      have hIcc : IntegrableOn (Function.uncurry fun r γ₀ ↦ Ψ r (Z γ₀))
          (Icc 0 u ×ˢ univ) (volume.prod ρ₀.toMeasure) := Integrable.of_bound
        (hprod_cont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)) (M * (2 * s))
        ((ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).mpr
          (.of_forall fun p hp ↦ hΨ_bd p.1 ⟨hp.1.1, hp.1.2.trans hu.2⟩ (Z p.2)))
      rw [uIoc_of_le hu.1]
      have h1 := (hIcc.mono_set (Set.prod_mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := u))
        Subset.rfl)).integrable
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
    have hint_φ0 : Integrable (fun γ₀ ↦ φ (phaseSpaceEval 0 (Z γ₀))) ρ₀.toMeasure :=
      ρ₀.hasFiniteMoment.integrable_of_lipschitzWith
        (hφ_lip.comp ((lipschitzWith_phaseSpaceEval 0).comp hZ_lip))
    have hint_int : Integrable (fun γ₀ ↦ ∫ r in (0 : ℝ)..u, Ψ r (Z γ₀)) ρ₀.toMeasure :=
      hprod_int.integral_prod_right.congr (.of_forall fun γ₀ ↦ by
        dsimp only [Function.uncurry]; rw [intervalIntegral.integral_of_le hu.1, uIoc_of_le hu.1])
    change (∫ γ₀, (fun γ ↦ φ (phaseSpaceEval u γ)) (Z γ₀) ∂ρ₀.toMeasure) = _
    dsimp only; rw [show (fun γ₀ : RepPathSpace s 0 d ↦ φ (phaseSpaceEval u (Z γ₀))) =
        fun γ₀ ↦ φ (phaseSpaceEval 0 (Z γ₀)) + ∫ r in (0 : ℝ)..u, Ψ r (Z γ₀) from funext hpt,
      integral_add hint_φ0 hint_int, ← MeasureTheory.intervalIntegral_integral_swap hprod_int]
    refine congrArg _ (intervalIntegral.integral_congr fun r hr ↦ ?_)
    rw [uIcc_of_le hu.1] at hr; exact (integral_map (f := Ψ r) hZ_meas.aemeasurable
      (hΨ_joint.comp_continuous (continuous_const.prodMk continuous_id)
        fun γ ↦ ⟨⟨hr.1, hr.2.trans hu.2⟩, mem_univ γ⟩).aestronglyMeasurable).symm.trans
      (by rw [← hρ_map])
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
    (hG_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    (hG_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hG_cont t ht)).const_add (∫ γ₀, φ (phaseSpaceEval 0 (Z γ₀)) ∂ρ₀.toMeasure)).congr
    hrep_Icc (hrep_Icc t ht)

/-- Constant influence function `ψ ≡ 1` satisfies `IsInfluenceFn (fun _ ↦ 1) 0`. -/
lemma isInfluenceFn_const_one : IsInfluenceFn (fun _ : ℝ ↦ (1 : ℝ)) 0 :=
  ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ ↦ by simp⟩

private noncomputable def nonclosureWitnessPos : BoundedPath 0 1 :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic (0 : ℝ) ↦
      ((7 / 4 : ℝ) + (1 / 2) * (1 - (t : ℝ))⁻¹ - (1 / 4) * ((1 - (t : ℝ))⁻¹) ^ 2) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (by
      have hne : ∀ t : Set.Iic (0 : ℝ), 1 - (t : ℝ) ≠ 0 := fun t ↦ by
        have ht : (t : ℝ) ≤ 0 := t.2; linarith
      have hc : Continuous (fun t : Set.Iic (0 : ℝ) ↦ (1 - (t : ℝ))⁻¹) :=
        (continuous_const.sub continuous_subtype_val).inv₀ hne
      exact ((continuous_const.add (continuous_const.mul hc)).sub
        (continuous_const.mul (hc.pow 2))).smul continuous_const)
    2
    (fun t ↦ by
      have ht : (t : ℝ) ≤ 0 := t.2
      set u : ℝ := (1 - (t : ℝ))⁻¹
      have hu0 : 0 ≤ u := (inv_pos.mpr (by linarith)).le
      have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have he₀ : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
        simp [PiLp.norm_single]
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg u, sq_nonneg (1 - u)])

private lemma nonclosureWitnessPos_apply (t : Set.Iic (0 : ℝ)) :
    nonclosureWitnessPos t =
      ((7 / 4 : ℝ) + (1 / 2) * (1 - (t : ℝ))⁻¹ - (1 / 4) * ((1 - (t : ℝ))⁻¹) ^ 2) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

private noncomputable def nonclosureWitnessVel : BoundedPath 0 1 :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic (0 : ℝ) ↦
      ((1 / 2 : ℝ) * ((1 - (t : ℝ))⁻¹) ^ 2 * (1 - (1 - (t : ℝ))⁻¹)) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (by
      have hne : ∀ t : Set.Iic (0 : ℝ), 1 - (t : ℝ) ≠ 0 := fun t ↦ by
        have ht : (t : ℝ) ≤ 0 := t.2; linarith
      have hc : Continuous (fun t : Set.Iic (0 : ℝ) ↦ (1 - (t : ℝ))⁻¹) :=
        (continuous_const.sub continuous_subtype_val).inv₀ hne
      exact ((continuous_const.mul (hc.pow 2)).mul (continuous_const.sub hc)).smul
        continuous_const)
    1
    (fun t ↦ by
      have ht : (t : ℝ) ≤ 0 := t.2
      set u : ℝ := (1 - (t : ℝ))⁻¹
      have hu0 : 0 ≤ u := (inv_pos.mpr (by linarith)).le
      have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have he₀ : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
        simp [PiLp.norm_single]
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [sq_nonneg u])]
      nlinarith [sq_nonneg u])

private lemma nonclosureWitnessVel_apply (t : Set.Iic (0 : ℝ)) :
    nonclosureWitnessVel t =
      ((1 / 2 : ℝ) * ((1 - (t : ℝ))⁻¹) ^ 2 * (1 - (1 - (t : ℝ))⁻¹)) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

private noncomputable def nonclosureWitnessPath : RepPathSpace 1 0 1 :=
  RepPathSpace.mk nonclosureWitnessPos nonclosureWitnessVel <| by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hu_mem : ∀ t : Set.Iic (0 : ℝ), (1 - (t : ℝ))⁻¹ ∈ Ioc (0 : ℝ) 1 := fun t ↦ by
      have ht : (t : ℝ) ≤ 0 := t.2
      exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
    rw [isRepPath_iff]
    refine ⟨fun t ↦ ?_, fun t₁ t₂ ↦ ?_, fun t₁ t₂ ↦ ?_⟩
    · rw [nonclosureWitnessVel_apply]
      set u : ℝ := (1 - (t : ℝ))⁻¹
      have hu0 : 0 ≤ u := (hu_mem t).1.le
      have hu1 : u ≤ 1 := (hu_mem t).2
      change ‖((1 / 2 : ℝ) * u ^ 2 * (1 - u)) • e₀‖ ≤ 1
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [sq_nonneg u])]
      nlinarith [sq_nonneg u]
    · set u₁ : ℝ := (1 - (t₁ : ℝ))⁻¹
      set u₂ : ℝ := (1 - (t₂ : ℝ))⁻¹
      have hlip_u : |u₁ - u₂| ≤ |(t₁ : ℝ) - (t₂ : ℝ)| := by
        have h1 : u₁ - u₂ = ((t₁ : ℝ) - (t₂ : ℝ)) * (u₁ * u₂) := by
          dsimp only [u₁, u₂]
          have hne1 : 1 - (t₁ : ℝ) ≠ 0 := by have ht₁ : (t₁ : ℝ) ≤ 0 := t₁.2; linarith
          have hne2 : 1 - (t₂ : ℝ) ≠ 0 := by have ht₂ : (t₂ : ℝ) ≤ 0 := t₂.2; linarith
          field_simp [hne1, hne2]
          ring
        rw [h1, abs_mul, abs_of_pos (mul_pos (hu_mem t₁).1 (hu_mem t₂).1)]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((mul_le_mul_of_nonneg_left (hu_mem t₂).2 (hu_mem t₁).1.le).trans
            ((mul_one _).trans_le (hu_mem t₁).2))
      have hpoly : |(1 / 2 : ℝ) * u₁ ^ 2 * (1 - u₁) - (1 / 2) * u₂ ^ 2 * (1 - u₂)| ≤
          2 * |u₁ - u₂| := by
        rw [show (1 / 2 : ℝ) * u₁ ^ 2 * (1 - u₁) - (1 / 2) * u₂ ^ 2 * (1 - u₂) =
            ((1 / 2 : ℝ) * (u₁ + u₂ - (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2))) * (u₁ - u₂) by ring,
          abs_mul]
        refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
        · nlinarith [(hu_mem t₁).1, (hu_mem t₁).2, (hu_mem t₂).1, (hu_mem t₂).2]
        · nlinarith [(hu_mem t₁).1, (hu_mem t₁).2, (hu_mem t₂).1, (hu_mem t₂).2,
            sq_nonneg u₁, sq_nonneg u₂]
      rw [nonclosureWitnessVel_apply, nonclosureWitnessVel_apply]
      change ‖((1 / 2 : ℝ) * u₁ ^ 2 * (1 - u₁)) • e₀ -
          ((1 / 2 : ℝ) * u₂ ^ 2 * (1 - u₂)) • e₀‖ ≤ 2 * 1 * |(t₁ : ℝ) - (t₂ : ℝ)|
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs]
      exact hpoly.trans ((mul_le_mul_of_nonneg_left hlip_u zero_le_two).trans_eq (by ring))
    · let f : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ ((7 / 4 : ℝ) + (1 / 2) * (1 - t)⁻¹ - (1 / 4) * ((1 - t)⁻¹) ^ 2) • e₀
      have hsub : uIcc (t₁ : ℝ) (t₂ : ℝ) ⊆ Iic 0 := fun t ht ↦ by
        rcases mem_uIcc.mp ht with ⟨_, h⟩ | ⟨_, h⟩
        · exact h.trans t₂.2
        · exact h.trans t₁.2
      have hder : ∀ t ∈ uIcc (t₁ : ℝ) (t₂ : ℝ),
          HasDerivAt f (nonclosureWitnessVel (clampIic 0 t)) t := fun t ht ↦ by
        rw [nonclosureWitnessVel_apply]
        have ht0 : t ≤ 0 := hsub ht
        have hd_inv : HasDerivAt (fun x ↦ (1 - x)⁻¹) (((1 - t)⁻¹) ^ 2) t :=
          ((hasDerivAt_inv (by linarith : (1 - t) ≠ 0)).comp t
            (by simpa using (hasDerivAt_id t).const_sub 1)).congr_deriv (by rw [inv_pow]; ring)
        have hd_sq : HasDerivAt (fun x ↦ ((1 - x)⁻¹) ^ 2) (2 * ((1 - t)⁻¹) ^ 3) t :=
          ((hd_inv.mul hd_inv).congr_of_eventuallyEq (.of_forall fun x ↦ sq ((1 - x)⁻¹))
            ).congr_deriv (by ring)
        refine ((((hd_inv.const_mul (1 / 2 : ℝ)).const_add (7 / 4 : ℝ)).sub
          (hd_sq.const_mul (1 / 4 : ℝ))).congr_deriv ?_).smul_const e₀
        rw [clampIic_of_le ht0]
        ring
      have hint : IntervalIntegrable (fun t ↦ nonclosureWitnessVel (clampIic 0 t))
          volume (t₁ : ℝ) (t₂ : ℝ) :=
        (nonclosureWitnessVel.continuous.comp (continuous_clampIic 0)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint,
        nonclosureWitnessPos_apply, nonclosureWitnessPos_apply]

private lemma nonclosureWitnessPath_eval :
    nonclosureWitnessPath.pos 0 = (2 : ℝ) • EuclideanSpace.single 0 1 ∧
      nonclosureWitnessPath.vel 0 = 0 ∧ ∀ {t : ℝ}, t < 0 → 0 < nonclosureWitnessPath.vel t 0 :=
  ⟨by rw [RepPathSpace.pos_def, clampIic_of_le le_rfl]
      change nonclosureWitnessPos ⟨0, le_rfl⟩ = _
      rw [nonclosureWitnessPos_apply]
      congr 1; norm_num,
   by rw [RepPathSpace.vel_def, clampIic_of_le le_rfl]
      change nonclosureWitnessVel ⟨0, le_rfl⟩ = _
      rw [nonclosureWitnessVel_apply]
      norm_num,
   fun {t} ht ↦ by
     rw [RepPathSpace.vel_def, clampIic_of_le ht.le]
     change 0 < (nonclosureWitnessVel ⟨t, ht.le⟩) 0
     rw [nonclosureWitnessVel_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
     exact mul_pos (mul_pos (by positivity) (sq_pos_of_pos (inv_pos.mpr (by linarith))))
       (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))⟩

private lemma phaseSpaceMarginal_zero_eq_restrPush {s T : ℝ} {d : ℕ} (hT : 0 ≤ T)
    (ρ : WT s T d) : phaseSpaceMarginal 0 ρ = phaseSpaceMarginal 0 (WT.restrPush hT ρ) := by
  have hrm : (WT.restrPush hT ρ).toMeasure = ρ.toMeasure.map (RepPathSpace.restr hT) :=
    WT.toMeasure_map _ _ _ ρ
  rw [phaseSpaceMarginal_def, phaseSpaceMarginal_def, hrm,
    Measure.map_map (measurable_phaseSpaceEval 0) (RepPathSpace.measurable_restr hT),
    show phaseSpaceEval 0 ∘ RepPathSpace.restr (s := s) (d := d) hT = phaseSpaceEval 0 from
      funext fun γ ↦ by simp only [Function.comp_apply, phaseSpaceEval_def,
        RepPathSpace.restr_pos hT γ le_rfl, RepPathSpace.restr_vel hT γ le_rfl]]

/-- Fokker–Planck non-closure obstruction: for `d = 1, s = 1, c = 2, T = 1`
and `ψ ≡ 1`, there exist initial laws `ρ₀₁, ρ₀₂ : WT 1 0 1` whose global solutions `ρ₁, ρ₂` have
identical `g_0` yet `F_0[ρ₁](0, 0) ≠ F_0[ρ₂](0, 0)` and `g_t(ρ₁) ≠ g_t(ρ₂)` for some `t ∈ (0, 1]`.
-/
theorem fokker_planck_nonclosure :
    ∃ ρ₀₁ ρ₀₂ : WT 1 0 1,
      let ρ₁ := meanFieldSol isInfluenceFn_const_one (by norm_num : (1 : ℝ) < 2) zero_le_one ρ₀₁
      let ρ₂ := meanFieldSol isInfluenceFn_const_one (by norm_num : (1 : ℝ) < 2) zero_le_one ρ₀₂
      phaseSpaceMarginal 0 ρ₁ = phaseSpaceMarginal 0 ρ₂ ∧
        mfForce (fun _ ↦ 1) 2 0 ρ₁ 0 0 ≠ mfForce (fun _ ↦ 1) 2 0 ρ₂ 0 0 ∧
        ∃ t ∈ Ioc (0 : ℝ) 1, phaseSpaceMarginal t ρ₁ ≠ phaseSpaceMarginal t ρ₂ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let α : RepPathSpace 1 0 1 := RepPathSpace.const zero_le_one 0
  let β₁ : RepPathSpace 1 0 1 := RepPathSpace.const zero_le_one ((2 : ℝ) • e₀)
  let β₂ : RepPathSpace 1 0 1 := nonclosureWitnessPath; let hsc : (1 : ℝ) < 2 := by norm_num
  refine ⟨WT.empirical zero_lt_two ![α, β₁], WT.empirical zero_lt_two ![α, β₂], ?_⟩
  let ρ₁ := meanFieldSol isInfluenceFn_const_one hsc zero_le_one (WT.empirical zero_lt_two ![α, β₁])
  let ρ₂ := meanFieldSol isInfluenceFn_const_one hsc zero_le_one (WT.empirical zero_lt_two ![α, β₂])
  let α_T : RepPathSpace 1 1 1 := RepPathSpace.const zero_le_one 0
  let β₁_T : RepPathSpace 1 1 1 := RepPathSpace.const zero_le_one ((2 : ℝ) • e₀)
  let σ₁ := WT.empirical zero_lt_two ![α_T, β₁_T]
  have hσ₁_force (u x) : mfForce (fun _ ↦ 1) 2 u σ₁ x 0 = 0 := by
    rw [mfForce_empirical (fun _ ↦ 1) 2 u zero_lt_two ![α_T, β₁_T] x 0, Fin.sum_univ_two]
    simp [α_T, β₁_T]
  have hconst_char (x₀) : charMap isInfluenceFn_const_one hsc zero_le_one σ₁
      (RepPathSpace.const zero_le_one x₀) = RepPathSpace.const zero_le_one x₀ :=
    (eq_charMap_of_isMeanFieldChar isInfluenceFn_const_one hsc zero_le_one σ₁
      ((isMeanFieldChar_iff _ _ _ _ _ _).mpr
        ⟨RepPathSpace.ext_of_Iic
          (fun _ ht ↦ by simp [RepPathSpace.initRestr_pos zero_le_one _ ht])
          (fun _ ht ↦ by simp [RepPathSpace.initRestr_vel zero_le_one _ ht]),
          fun u _ ↦ by simp [hσ₁_force]⟩)).symm
  have hρ₁_eq : ρ₁ = σ₁ := by
    refine (eq_meanFieldSol_of_isMeanFieldSol isInfluenceFn_const_one hsc zero_le_one _ ?_).symm
    rw [isMeanFieldSol_iff]; refine ⟨?_, ?_⟩
    · rw [WT.restrPush_empirical]; exact congrArg (WT.empirical zero_lt_two) <| funext fun i ↦ by
        fin_cases i <;> exact RepPathSpace.ext_of_Iic
          (fun _ ht ↦ by simp [RepPathSpace.restr_pos zero_le_one _ ht, α_T, β₁_T, α, β₁])
          (fun _ ht ↦ by simp [RepPathSpace.restr_vel zero_le_one _ ht, α_T, β₁_T, α, β₁])
    · rw [charPush_def, WT.map_empirical]; exact congrArg (WT.empirical zero_lt_two) <|
        funext fun i ↦ by fin_cases i; exacts [hconst_char 0, hconst_char ((2 : ℝ) • e₀)]
  have hmarg0 : phaseSpaceMarginal 0 ρ₁ = phaseSpaceMarginal 0 ρ₂ := by
    rw [phaseSpaceMarginal_zero_eq_restrPush zero_le_one ρ₁,
      phaseSpaceMarginal_zero_eq_restrPush zero_le_one ρ₂, restrPush_meanFieldSol_init,
      restrPush_meanFieldSol_init, phaseSpaceMarginal_def, phaseSpaceMarginal_def,
      WT.toMeasure_empirical_eq zero_lt_two _, WT.toMeasure_empirical_eq zero_lt_two _,
      ← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_phaseSpaceEval 0),
      TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_phaseSpaceEval 0),
      show phaseSpaceEval 0 ∘ ![α, β₁] = phaseSpaceEval 0 ∘ ![α, β₂] by
        ext i : 1; fin_cases i; · rfl
        change phaseSpaceEval 0 β₁ = phaseSpaceEval 0 β₂
        rw [phaseSpaceEval_def, phaseSpaceEval_def, RepPathSpace.const_pos zero_le_one _ 0,
          RepPathSpace.const_vel zero_le_one _ 0, nonclosureWitnessPath_eval.1,
          nonclosureWitnessPath_eval.2.1]]
  have hforce2_ne : mfForce (fun _ ↦ 1) 2 0 ρ₂ 0 0 ≠ 0 := by
    rw [← mfForce_restrPush isInfluenceFn_const_one zero_le_one hsc ρ₂ 0 0,
      restrPush_meanFieldSol_init, mfForce_empirical (fun _ ↦ 1) 2 0 zero_lt_two ![α, β₂] 0 0,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, sub_zero, zero_sub, α,
      RepPathSpace.const_vel, zero_add]
    have hτ_ge := sub_pos_div_le_delayTime 0 hsc fun u hu w hw ↦ β₂.norm_pos_sub_le hu hw
    have hnorm_b : ‖(0 : EuclideanSpace ℝ (Fin 1)) - β₂.pos 0‖ = 2 := by
      rw [zero_sub, norm_neg, nonclosureWitnessPath_eval.1, norm_smul, he₀_norm]; norm_num
    have hv_pos := nonclosureWitnessPath_eval.2.2 (neg_neg_of_pos (by linarith))
    intro h0; have hc := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) h0
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hc; linarith
  refine ⟨hmarg0, by
    change mfForce (fun _ ↦ 1) 2 0 ρ₁ 0 0 ≠ mfForce (fun _ ↦ 1) 2 0 ρ₂ 0 0
    rw [hρ₁_eq, hσ₁_force]; exact hforce2_ne.symm, ?_⟩
  let γ_α := charMap isInfluenceFn_const_one hsc zero_le_one ρ₂ α
  let γ_β := charMap isInfluenceFn_const_one hsc zero_le_one ρ₂ β₂
  have hex_t : ∃ t ∈ Ioc (0 : ℝ) 1, γ_α.vel t ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hv0_α : γ_α.vel 0 = 0 := by
      rw [← RepPathSpace.initRestr_vel zero_le_one γ_α le_rfl, initRestr_charMap]; simp [α]
    have hp0_α : γ_α.pos 0 = 0 := by
      rw [← RepPathSpace.initRestr_pos zero_le_one γ_α le_rfl, initRestr_charMap]; simp [α]
    have hder_mf : HasDerivWithinAt γ_α.vel (mfForce (fun _ ↦ 1) 2 0 ρ₂ 0 0) (Icc 0 1) 0 := by
      have hc := ((isMeanFieldChar_iff_hasDerivWithinAt isInfluenceFn_const_one hsc
        zero_le_one ρ₂ α γ_α).mp (isMeanFieldChar_charMap isInfluenceFn_const_one hsc
        zero_le_one ρ₂ α)).2 0 ⟨le_rfl, zero_le_one⟩; rwa [hp0_α, hv0_α] at hc
    exact hforce2_ne (UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
      (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩) hder_mf
      ((hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : EuclideanSpace ℝ (Fin 1))).congr
        (fun t ht ↦ (eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ hv0_α) fun h ↦ hnot t ⟨h, ht.2⟩)
        hv0_α))
  obtain ⟨t, ht_mem, hvt_ne⟩ := hex_t; refine ⟨t, ht_mem, fun hm_eq ↦ ?_⟩
  have hf_meas : StronglyMeasurable (fun γ : RepPathSpace 1 1 1 ↦ ‖(phaseSpaceEval t γ).2‖) :=
    (continuous_snd.norm.comp (continuous_phaseSpaceEval t)).stronglyMeasurable
  have hint1 : ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖p.2‖ ∂(phaseSpaceMarginal t ρ₁) = 0 := by
    rw [hρ₁_eq, phaseSpaceMarginal_def, integral_map (measurable_phaseSpaceEval t).aemeasurable
      continuous_snd.norm.aestronglyMeasurable, WT.toMeasure_empirical_eq zero_lt_two _,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hf_meas, Fin.sum_univ_two]
    simp [phaseSpaceEval_def, α_T, β₁_T]
  have hρ₂_emp : ρ₂ = WT.empirical zero_lt_two ![γ_α, γ_β] :=
    (charPush_meanFieldSol isInfluenceFn_const_one hsc zero_le_one _).symm.trans <| by
      rw [charPush_def, WT.map_empirical]
      exact congrArg (WT.empirical zero_lt_two) <| funext fun i ↦ by fin_cases i <;> rfl
  have hint2_pos : 0 < ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖p.2‖ ∂(phaseSpaceMarginal t ρ₂) := by
    rw [hρ₂_emp, phaseSpaceMarginal_def, integral_map (measurable_phaseSpaceEval t).aemeasurable
      continuous_snd.norm.aestronglyMeasurable, WT.toMeasure_empirical_eq zero_lt_two _,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hf_meas, Fintype.card_fin,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, phaseSpaceEval_def, smul_eq_mul]
    have hpos_α : 0 < ‖γ_α.vel t‖ := norm_pos_iff.mpr hvt_ne
    have hnn_β : 0 ≤ ‖γ_β.vel t‖ := norm_nonneg _; positivity
  rw [show phaseSpaceMarginal t ρ₁ = phaseSpaceMarginal t ρ₂ from hm_eq] at hint1; linarith

end FokkerPlanck

end Papers.arxiv_2112_12806
