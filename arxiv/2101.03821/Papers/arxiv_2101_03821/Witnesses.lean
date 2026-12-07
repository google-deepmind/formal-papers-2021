module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii Novitskii, Alexander Gasnikov,
   "Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous
   Bandit", arXiv:2101.03821v2, https://arxiv.org/abs/2101.03821. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03821.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discrepancy Witnesses and Full 3D Joint-Hypothesis Witness (`arXiv:2101.03821v2`)

Supplements `Papers.arxiv_2101_03821.Convex` with:
* `Papers.arxiv_2101_03821.theorem2_G_without_diam_counterexample`: full joint-hypothesis
  witness showing that substituting `f`'s Lipschitz constant `G` (instead of the regularized
  objective's Lipschitz constant `G_γ = G + γ (diam Q + τ₁)`) into Theorem 2's iteration
  complexity threshold `N(ε)` fails to guarantee `𝔼[f(\overline{x}_N) - f(x^*)] ≤ ε`.
* `Papers.arxiv_2101_03821.section4QuadraticObj_joint_theorem1_and_theorem2_witness`: full
  3-dimensional non-degenerate joint-hypothesis witness on Section 4's quadratic objective
  `section4QuadraticObj` invoking both `theorem_1_legendreKernel` and
  `theorem_2_legendreKernel` with nonzero adversarial noise.
-/

noncomputable section

open MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti.Probability
open scoped InnerProductSpace

namespace Papers.arxiv_2101_03821

public section

section DiscrepancyAndJointWitnesses

private lemma adversarialNoiseAssumptions_infinitePi_constNoise
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    {g : E → ℝ} (hg_cont : Continuous g) {K : ℝ → ℝ} (hK_cont : Continuous K)
    (α τ : ℕ → ℝ) (x₁ : E) (c₁ c₂ σ : ℝ) (hc₁ : c₁ ^ 2 ≤ σ ^ 2) (hc₂ : c₂ ^ 2 ≤ σ ^ 2)
    (hσ : 0 ≤ σ) :
    let Ω := ℕ → ℝ × sphere (0 : E) 1
    let P : Measure Ω :=
      Measure.infinitePi (fun _ ↦ (uniformMeasure (-1) 1).prod (uniformSphereMeasure E))
    let r : ℕ → Ω → ℝ := fun k ω ↦ (ω k).1
    let e : ℕ → Ω → sphere (0 : E) 1 := fun k ω ↦ (ω k).2
    let ξ : ℕ → Ω → ℝ := fun _ _ ↦ c₁
    let ξ' : ℕ → Ω → ℝ := fun _ _ ↦ c₂
    let x := algorithm1Iterate hQ_ne hQ_closed hQ_conv (finrank ℝ E) g K α τ r ξ ξ' e
      (fun _ ↦ x₁)
    AdversarialNoiseAssumptions P x r ξ ξ' e σ := by
  intro Ω P r e ξ ξ' x
  have : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (uniformSphereMeasure E) := inferInstance
  have : IsProbabilityMeasure
      ((uniformMeasure (-1 : ℝ) 1).prod (uniformSphereMeasure E)) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hproj : Continuous (GameTheory.hilbertProjection Q hQ_ne hQ_closed.isComplete hQ_conv) :=
    GameTheory.continuous_hilbertProjection Q hQ_ne hQ_closed.isComplete hQ_conv
  have hstep_cont : ∀ k : ℕ, Continuous (fun p : E × (ℝ × sphere (0 : E) 1) ↦
      GameTheory.hilbertProjection Q hQ_ne hQ_closed.isComplete hQ_conv
        (p.1 - (α (k + 1)) •
          gradientEstimator (finrank ℝ E) K (τ (k + 1)) p.2.1 p.2.2
            (g (p.1 + (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₁)
            (g (p.1 - (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₂))) := by
    intro k
    apply hproj.comp
    have hδ : Continuous (fun p : E × (ℝ × sphere (0 : E) 1) ↦
        (τ (k + 1) * p.2.1) • (p.2.2 : E)) :=
      (continuous_const.mul (continuous_fst.comp continuous_snd)).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hy : Continuous (fun p : E × (ℝ × sphere (0 : E) 1) ↦
        g (p.1 + (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₁) :=
      (hg_cont.comp (continuous_fst.add hδ)).add continuous_const
    have hy' : Continuous (fun p : E × (ℝ × sphere (0 : E) 1) ↦
        g (p.1 - (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₂) :=
      (hg_cont.comp (continuous_fst.sub hδ)).add continuous_const
    have hgrad : Continuous (fun p : E × (ℝ × sphere (0 : E) 1) ↦
        gradientEstimator (finrank ℝ E) K (τ (k + 1)) p.2.1 p.2.2
          (g (p.1 + (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₁)
          (g (p.1 - (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₂)) := by
      simp_rw [gradientEstimator_def]
      exact ((continuous_const.mul (hy.sub hy')).mul
        (hK_cont.comp (continuous_fst.comp continuous_snd))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact continuous_fst.sub (Continuous.const_smul hgrad (α (k + 1)))
  have hfactor : ∀ k : ℕ, ∃ φ : (Finset.Icc 1 k → ℝ × sphere (0 : E) 1) → E,
      Measurable φ ∧ ∀ ω, x k ω = φ (fun i ↦ ω i.1) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ ↦ x₁, measurable_const, fun ω ↦ by simp [x]⟩
    | succ k ih =>
      rcases ih with ⟨φ, hφ_meas, hφ_eq⟩
      let rest : (Finset.Icc 1 (k + 1) → ℝ × sphere (0 : E) 1) →
          (Finset.Icc 1 k → ℝ × sphere (0 : E) 1) :=
        fun v i ↦ v ⟨i.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp i.2).2⟩⟩
      let cur : (Finset.Icc 1 (k + 1) → ℝ × sphere (0 : E) 1) → ℝ × sphere (0 : E) 1 :=
        fun v ↦ v ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩⟩
      let step : E × (ℝ × sphere (0 : E) 1) → E := fun p ↦
        GameTheory.hilbertProjection Q hQ_ne hQ_closed.isComplete hQ_conv
          (p.1 - (α (k + 1)) •
            gradientEstimator (finrank ℝ E) K (τ (k + 1)) p.2.1 p.2.2
              (g (p.1 + (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₁)
              (g (p.1 - (τ (k + 1) * p.2.1) • (p.2.2 : E)) + c₂))
      refine ⟨fun v ↦ step (φ (rest v), cur v), ?_, fun ω ↦ ?_⟩
      · have hrest : Measurable rest :=
          Measurable.of_eval (fun i ↦ measurable_pi_apply _)
        have hcur : Measurable cur := measurable_pi_apply _
        exact (hstep_cont k).measurable.comp ((hφ_meas.comp hrest).prodMk hcur)
      · dsimp only [step, rest, cur]
        rw [← hφ_eq ω]
        rfl
  have hmeas_x : ∀ k, Measurable (x k) := fun k ↦ by
    rcases hfactor k with ⟨φ, hφ_meas, hφ_eq⟩
    have : x k = fun ω ↦ φ (fun i ↦ ω i.1) := funext hφ_eq
    rw [this]
    exact hφ_meas.comp (Measurable.of_eval (fun i ↦ measurable_pi_apply i.1))
  have hlaw_coord : ∀ k, HasLaw (fun ω : Ω ↦ ω k)
      ((uniformMeasure (-1) 1).prod (uniformSphereMeasure E)) P := fun k ↦
    { aemeasurable := (measurable_pi_apply k).aemeasurable
      map_eq := Measure.infinitePi_map_eval _ k }
  have hiIndep : iIndepFun (fun (k : ℕ) (ω : Ω) ↦ ω k) P :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ ↦ (uniformMeasure (-1) 1).prod (uniformSphereMeasure E))
      (fun _ ↦ measurable_id)
  refine
    { nonneg_sigma := hσ
      hasLaw_r := fun k _ ↦ by
        refine ⟨(measurable_fst.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
        change P.map (Prod.fst ∘ fun ω : Ω ↦ ω k) = _
        rw [← Measure.map_map measurable_fst (measurable_pi_apply k),
          (hlaw_coord k).map_eq, Measure.map_fst_prod]
        simp
      hasLaw_e := fun k _ ↦ by
        refine ⟨(measurable_snd.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
        change P.map (Prod.snd ∘ fun ω : Ω ↦ ω k) = _
        rw [← Measure.map_map measurable_snd (measurable_pi_apply k),
          (hlaw_coord k).map_eq, Measure.map_snd_prod]
        simp
      measurable_x := hmeas_x
      memLp_xi := fun _ _ ↦ memLp_const _
      memLp_xi' := fun _ _ ↦ memLp_const _
      integral_xi_sq_le := fun _ _ ↦ by
        simpa [ξ, integral_const, probReal_univ] using hc₁
      integral_xi'_sq_le := fun _ _ ↦ by
        simpa [ξ', integral_const, probReal_univ] using hc₂
      indep_re_hist := fun k _ ↦ by
        rcases hfactor (k - 1) with ⟨φ, hφ_meas, hφ_eq⟩
        have hdisj : Disjoint ({k} : Finset ℕ) (Finset.Icc 1 (k - 1)) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
          omega
        have hind := hiIndep.indepFun_finset ({k} : Finset ℕ) (Finset.Icc 1 (k - 1)) hdisj
          (fun i ↦ measurable_pi_apply i)
        have h1 : Measurable (fun v : ({k} : Finset ℕ) → ℝ × sphere (0 : E) 1 ↦
            v ⟨k, Finset.mem_singleton_self k⟩) := measurable_pi_apply _
        have h2 : Measurable (fun v : Finset.Icc 1 (k - 1) → ℝ × sphere (0 : E) 1 ↦
            (φ v, c₁, c₂)) :=
          hφ_meas.prodMk (measurable_const.prodMk measurable_const)
        have hcomp := hind.comp h1 h2
        have hEq1 : (fun ω : Ω ↦ (r k ω, e k ω)) =
            (fun v : ({k} : Finset ℕ) → ℝ × sphere (0 : E) 1 ↦
              v ⟨k, Finset.mem_singleton_self k⟩) ∘
              (fun ω : Ω ↦ fun i : ({k} : Finset ℕ) ↦ ω i.1) :=
          funext fun ω ↦ Prod.eta (ω k)
        have hEq2 : (fun ω : Ω ↦ (x (k - 1) ω, ξ k ω, ξ' k ω)) =
            (fun v : Finset.Icc 1 (k - 1) → ℝ × sphere (0 : E) 1 ↦
              (φ v, c₁, c₂)) ∘ (fun ω : Ω ↦ fun i : Finset.Icc 1 (k - 1) ↦ ω i.1) :=
          funext fun ω ↦ by simp [hφ_eq, ξ, ξ']
        rw [hEq1, hEq2]
        exact hcomp
      indep_r_e := fun k _ ↦ by
        have hmap := (hlaw_coord k).map_eq
        have hr_meas : AEMeasurable (r k) P :=
          (measurable_fst.comp (measurable_pi_apply k)).aemeasurable
        have he_meas : AEMeasurable (e k) P :=
          (measurable_snd.comp (measurable_pi_apply k)).aemeasurable
        refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hr_meas he_meas).mpr ?_
        have hprod : (fun ω : Ω ↦ (r k ω, e k ω)) = fun ω ↦ ω k :=
          funext fun ω ↦ Prod.eta (ω k)
        rw [hprod, hmap]
        have hr_map : P.map (r k) = uniformMeasure (-1) 1 := by
          change P.map (Prod.fst ∘ fun ω : Ω ↦ ω k) = _
          rw [← Measure.map_map measurable_fst (measurable_pi_apply k), hmap, Measure.map_fst_prod]
          simp
        have he_map : P.map (e k) = uniformSphereMeasure E := by
          change P.map (Prod.snd ∘ fun ω : Ω ↦ ω k) = _
          rw [← Measure.map_map measurable_snd (measurable_pi_apply k), hmap, Measure.map_snd_prod]
          simp
        rw [hr_map, he_map] }

/-- **Full joint-hypothesis counterexample for `G` vs. `G_γ` in `Theorem 2` (`main.tex` lines
594–600, 620–635)**: replacing the regularized Lipschitz constant `G_γ = G + γ (diam Q + τ₁)`
by `f`'s Lipschitz constant `G` in `theorem2IterationBound` gives an iteration threshold
`N_unreg` independent of `diam Q`. On `Q = [0, M]` (`M = N`), `f(x) = x` (`G = 1`, `L = 1`),
`x₀ = 1`, `x^* = 0`, `R = 1`, `ε = 1 / 2`, `γ = ε / R^2 = 1 / 2`, `β = 3`, `σ = 1`, `ρ = 1`,
`K = polyakTsybakovKernel 3`, and `x₁ = M`, all hypotheses of `Theorem 2` (with `N ≥ N_unreg`)
hold, yet `𝔼[f(\overline{x}_N) - f(x^*)] ≥ 1 > ε`. -/
theorem theorem2_G_without_diam_counterexample :
    let E := ℝ
    let V : Set E := univ
    let K := Polynomial.polyakTsybakovKernel 3
    let f : E → ℝ := fun x ↦ x
    let β : ℝ := 3
    let L : ℝ := 1
    let G : ℝ := 1
    let σ : ℝ := 1
    let R : ℝ := 1
    let ε : ℝ := 1 / 2
    let ρ : ℝ := 1
    let A₁ := theorem1ConstA1 K β L σ
    let A₂ := theorem1ConstA2 K G
    let c' := (ρ + 1) / ρ
    let N_unreg : ℝ := max
      ((R * Real.sqrt (4 * A₁)) ^ ((2 * β) / (β - 1)) *
        ((finrank ℝ E : ℝ) ^ (2 + 1 / (β - 1)) / ε ^ (2 + 2 / (β - 1))))
      ((R * Real.sqrt (4 * c' * A₂)) ^ (2 * (1 + ρ)) *
        ((finrank ℝ E : ℝ) ^ (1 + ρ) / ε ^ (2 * (1 + ρ))))
    let N : ℕ := max 1 (⌈N_unreg⌉₊ + 1)
    let M : ℝ := (N : ℝ)
    let Q : Set E := Icc 0 M
    let γ : ℝ := ε / R ^ 2
    let τ := theorem1Tau K β L σ (finrank ℝ E)
    let α := theorem1Alpha γ
    let Ω := ℕ → ℝ × sphere (0 : E) 1
    let P : Measure Ω :=
      Measure.infinitePi (fun _ ↦ (uniformMeasure (-1) 1).prod (uniformSphereMeasure E))
    let r : ℕ → Ω → ℝ := fun k ω ↦ (ω k).1
    let e : ℕ → Ω → sphere (0 : E) 1 := fun k ω ↦ (ω k).2
    let ξ : ℕ → Ω → ℝ := fun _ _ ↦ 0
    let ξ' : ℕ → Ω → ℝ := fun _ _ ↦ 0
    let x₁ : Ω → E := fun _ ↦ M
    have hM_ge_one : (1 : ℝ) ≤ M := by
      change (1 : ℝ) ≤ (N : ℝ)
      exact_mod_cast le_max_left 1 (⌈N_unreg⌉₊ + 1)
    have hQ_ne : Q.Nonempty := ⟨0, left_mem_Icc.mpr (by linarith)⟩
    have hQ_closed : IsClosed Q := isClosed_Icc
    have hQ_conv : Convex ℝ Q := convex_Icc 0 M
    let x := algorithm1Iterate hQ_ne hQ_closed hQ_conv (finrank ℝ E)
      (regularizedObj f γ 1) K α τ r ξ ξ' e x₁
    IsProbabilityMeasure P ∧
      1 ≤ finrank ℝ E ∧ Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧ IsOpen V ∧
      ConvexOn ℝ Q f ∧
      Metric.cthickening (τ 1) Q ⊆ V ∧
      ContDiffOn ℝ (⌈β⌉₊ - 1) f V ∧
      IsHigherOrderHolderSmoothOn (Metric.cthickening (τ 1) Q) β L f ∧
      (∀ y ∈ Metric.cthickening (τ 1) Q, ∀ w ∈ Metric.cthickening (τ 1) Q,
        |f y - f w| ≤ G * ‖y - w‖) ∧
      (1 : ℝ) ∈ Q ∧ (0 : ℝ) ∈ Q ∧ ‖(1 : ℝ) - 0‖ ≤ R ∧
      (∀ ω, x₁ ω ∈ Q) ∧
      AdversarialNoiseAssumptions P x r ξ ξ' e σ ∧
      1 ≤ N ∧ N_unreg ≤ (N : ℝ) ∧
      ε < ∫ ω, (f (averagedIterate x N ω) - f 0) ∂P := by
  intro E V K f β L G σ R ε ρ A₁ A₂ c' N_unreg N M Q γ τ α Ω P r e ξ ξ' x₁
    hM_ge_one hQ_ne hQ_closed hQ_conv x
  have : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure
      ((uniformMeasure (-1 : ℝ) 1).prod (uniformSphereMeasure E)) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hQ_compact : IsCompact Q := isCompact_Icc
  have hN_ge1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have hN_ge_unreg : N_unreg ≤ (N : ℝ) := by
    have h1 : N_unreg ≤ (⌈N_unreg⌉₊ : ℝ) := Nat.le_ceil N_unreg
    have h2 : (⌈N_unreg⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 (⌈N_unreg⌉₊ + 1))
    exact h1.trans h2
  have hf_conv : ConvexOn ℝ Q f := convexOn_id hQ_conv
  have hfV : ContDiffOn ℝ (⌈β⌉₊ - 1) f V := contDiff_id.contDiffOn
  have hl_eq : ⌈β⌉₊ - 1 = 2 := by
    have hceil : ⌈(3 : ℝ)⌉₊ = 3 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    dsimp only [β]
    omega
  have hf_smooth : IsHigherOrderHolderSmoothOn (Metric.cthickening (τ 1) Q) β L f := by
    refine ⟨hfV.mono (subset_univ _), fun u _ v _ ↦ ?_⟩
    rw [hl_eq]
    have h0 : iteratedFDeriv ℝ 0 f u (fun _ : Fin 0 ↦ v - u) = u := by
      simp [f, iteratedFDeriv_zero_apply]
    have h1 : iteratedFDeriv ℝ 1 f u (fun _ : Fin 1 ↦ v - u) = v - u := by
      rw [iteratedFDeriv_one_apply]
      change fderiv ℝ (id : ℝ → ℝ) u (v - u) = v - u
      simp
    have h1_fn : iteratedFDeriv ℝ 1 f =
        fun _ : ℝ ↦ (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) := by
      funext w
      apply ContinuousMultilinearMap.ext
      intro z
      rw [iteratedFDeriv_one_apply]
      change fderiv ℝ (id : ℝ → ℝ) w (z 0) = z 0
      simp
    have h2 : iteratedFDeriv ℝ 2 f u (fun _ : Fin 2 ↦ v - u) = 0 := by
      rw [iteratedFDeriv_succ_apply_left, h1_fn, (hasFDerivAt_const _ u).fderiv]
      simp
    have hsum : ∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
        iteratedFDeriv ℝ j f u (fun _ : Fin j ↦ v - u) = v := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
      rw [h0, h1, h2]
      ring
    rw [hsum, sub_self, abs_zero]
    positivity
  have hf_lip : ∀ y ∈ Metric.cthickening (τ 1) Q, ∀ w ∈ Metric.cthickening (τ 1) Q,
      |f y - f w| ≤ G * ‖y - w‖ := by
    intro y _ w _
    dsimp only [E] at y w ⊢
    simp [f, G, Real.norm_eq_abs]
  have hf_reg_cont : Continuous (regularizedObj f γ 1) := by
    have : regularizedObj f γ 1 = fun z : ℝ ↦ z + (γ / 2) * (z - 1) ^ 2 := by
      ext z
      dsimp only [E, f]
      rw [regularizedObj_apply, Real.norm_eq_abs, sq_abs]
    rw [this]
    fun_prop
  have hK_cont : Continuous K := Polynomial.continuous_polyakTsybakovKernel 3
  have hnoise : AdversarialNoiseAssumptions P x r ξ ξ' e σ := by
    have h0 := adversarialNoiseAssumptions_infinitePi_constNoise
      (E := ℝ) hQ_ne hQ_closed hQ_conv hf_reg_cont hK_cont α τ M 0 0 σ
      (by norm_num [σ]) (by norm_num [σ]) (by norm_num [σ])
    dsimp only [E, P, x, r, ξ, ξ', e]
    simpa only [finrank_self] using h0
  have hx₁_mem : ∀ ω, x₁ ω ∈ Q := fun _ ↦ ⟨by linarith, le_rfl⟩
  have hx_mem : ∀ k ω, x k ω ∈ Q := fun k ω ↦
    algorithm1Iterate_mem hQ_ne hQ_closed hQ_conv (finrank ℝ E)
      (regularizedObj f γ 1) K α τ r ξ ξ' e x₁ (hx₁_mem ω) k
  have hval_ge : ∀ ω, (1 : ℝ) ≤ f (averagedIterate x N ω) - f 0 := by
    intro ω
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le zero_lt_one hN_ge1)
    have hsum_ge : M ≤ ∑ k ∈ Finset.range N, x k ω := by
      calc M = x 0 ω := by simp [x, x₁]
        _ ≤ ∑ k ∈ Finset.range N, x k ω :=
          Finset.single_le_sum (fun k _ ↦ (hx_mem k ω).1) h0
    rw [averagedIterate_def]
    simp only [f, sub_zero, smul_eq_mul]
    calc (1 : ℝ) = (1 / (N : ℝ)) * M := by simp only [M]; field_simp [hN_pos.ne']
      _ ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, x k ω :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hint : Integrable (fun ω ↦ f (averagedIterate x N ω) - f 0) P := by
    have havg_eq : averagedIterate x N = fun ω ↦ (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, x k ω :=
      funext fun ω ↦ averagedIterate_def x N ω
    have havg_meas : Measurable (averagedIterate x N) := by
      rw [havg_eq]
      exact (Finset.measurable_fun_sum (Finset.range N) fun k _ ↦ hnoise.measurable_x k).const_smul
        (1 / (N : ℝ))
    refine Integrable.of_bound (continuous_id.measurable.comp havg_meas |>.sub
      measurable_const).aestronglyMeasurable M (ae_of_all P fun ω ↦ ?_)
    have havg_mem : averagedIterate x N ω ∈ Q :=
      averagedIterate_mem hQ_conv hN_ge1 fun k _ ↦ hx_mem k ω
    dsimp only [E]
    rw [Real.norm_eq_abs]
    simp only [f, sub_zero]
    exact abs_le.mpr ⟨by linarith [havg_mem.1], havg_mem.2⟩
  have hint_ge : (1 : ℝ) ≤ ∫ ω, (f (averagedIterate x N ω) - f 0) ∂P := by
    have h1 := integral_mono (integrable_const (1 : ℝ)) hint hval_ge
    simpa [integral_const, probReal_univ] using h1
  refine ⟨inferInstance, by dsimp only [E]; simp, hQ_ne, hQ_compact, hQ_conv, isOpen_univ,
    hf_conv, subset_univ _, hfV, hf_smooth, hf_lip,
    ⟨by norm_num, hM_ge_one⟩, ⟨le_rfl, by linarith⟩, by norm_num [R],
    hx₁_mem, hnoise, hN_ge1, hN_ge_unreg, by dsimp only [ε]; linarith⟩

/-- Full 3-dimensional non-degenerate joint-hypothesis witness on Section 4's quadratic objective
`section4QuadraticObj` (`Q = closedBall 0 1 ⊆ ℝ³`, `K = polyakTsybakovKernel 3`, nonzero
adversarial noise `ξ = 1`, `ξ' = -1/2`, `σ = 1`), directly instantiating both
`theorem_1_legendreKernel` and `theorem_2_legendreKernel`. -/
theorem section4QuadraticObj_joint_theorem1_and_theorem2_witness :
    let E := EuclideanSpace ℝ (Fin 3)
    let Q : Set E := closedBall 0 1
    let K := Polynomial.polyakTsybakovKernel 3
    let τ := theorem1Tau K 3 1 1 3
    let G : ℝ := 11 * (1 + τ 1)
    let x₀ : E := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let N₂ : ℕ := max 1 (⌈theorem2IterationBound Q K 3 1 G 1 1 1 1 3⌉₊ + 1)
    let Ω := ℕ → ℝ × sphere (0 : E) 1
    let P : Measure Ω :=
      Measure.infinitePi (fun _ ↦ (uniformMeasure (-1) 1).prod (uniformSphereMeasure E))
    let r : ℕ → Ω → ℝ := fun k ω ↦ (ω k).1
    let e : ℕ → Ω → sphere (0 : E) 1 := fun k ω ↦ (ω k).2
    let ξ : ℕ → Ω → ℝ := fun _ _ ↦ 1
    let ξ' : ℕ → Ω → ℝ := fun _ _ ↦ -(1 / 2 : ℝ)
    have hQ_ne : Q.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
    have hQ_compact : IsCompact Q := isCompact_closedBall 0 1
    have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
    let xT1 := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv 3 section4QuadraticObj K
      (theorem1Alpha (1 / 2)) τ r ξ ξ' e (fun _ ↦ x₀)
    let xT2 := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv 3
      (regularizedObj section4QuadraticObj (1 / 1 ^ 2) x₀) K
      (theorem1Alpha (1 / 1 ^ 2)) τ r ξ ξ' e (fun _ ↦ x₀)
    IsProbabilityMeasure P ∧
      AdversarialNoiseAssumptions P xT1 r ξ ξ' e 1 ∧
      AdversarialNoiseAssumptions P xT2 r ξ ξ' e 1 ∧
      (∫ ω, (section4QuadraticObj (averagedIterate xT1 10 ω) - section4QuadraticObj 0) ∂P ≤
        (1 / (1 / 2 : ℝ)) *
          ((3 : ℝ) ^ (2 - 1 / (3 : ℝ)) * theorem1ConstA1 K 3 1 1 /
              (10 : ℝ) ^ (((3 : ℝ) - 1) / 3) +
            theorem1ConstA2 K G * ((3 : ℝ) * (1 + Real.log (10 : ℝ)) / (10 : ℝ)))) ∧
      (∫ ω, (section4QuadraticObj (averagedIterate xT2 N₂ ω) - section4QuadraticObj 0) ∂P ≤ 1) := by
  intro E Q K τ G x₀ N₂ Ω P r e ξ ξ' hQ_ne hQ_compact hQ_conv xT1 xT2
  have : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have : Nontrivial E := ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have := congrArg (fun v : E ↦ v 0) h
    simp at this⟩
  have : IsProbabilityMeasure (uniformSphereMeasure E) := inferInstance
  have : IsProbabilityMeasure
      ((uniformMeasure (-1 : ℝ) 1).prod (uniformSphereMeasure E)) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  rcases section4QuadraticObj_joint_hypotheses with ⟨hn, _, _, _, hsc, hsmooth, hlip, _⟩
  have hfin : finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hG_nn : 0 ≤ G := by
    have : 0 < τ 1 := theorem1Tau_pos (by norm_num) (by norm_num) (by norm_num)
      (isPolyakTsybakovKernel_polyakTsybakovKernel (by norm_num)) (by norm_num) (by norm_num)
    dsimp only [G]
    positivity
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [x₀, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Real.norm_eq_abs, sq_abs]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hx₀_mem : x₀ ∈ Q := by
    simp only [Q, mem_closedBall_zero_iff, hx₀_norm]
    norm_num
  have hcont_quad : ContDiff ℝ ⊤ section4QuadraticObj := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun x : E ↦ x i) := fun i ↦
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
    have heq : section4QuadraticObj = fun x : E ↦
        (1 / 4 : ℝ) * x 0 ^ 2 + x 1 ^ 2 + 4 * x 2 ^ 2 := rfl
    rw [heq]
    exact ((contDiff_const.mul ((hp 0).pow 2)).add ((hp 1).pow 2)).add
      (contDiff_const.mul ((hp 2).pow 2))
  have hf_cont : Continuous section4QuadraticObj := hcont_quad.continuous
  have hf_reg_cont : Continuous (regularizedObj section4QuadraticObj (1 / 1 ^ 2) x₀) := by
    have heq : regularizedObj section4QuadraticObj (1 / 1 ^ 2) x₀ = fun x : E ↦
        section4QuadraticObj x + ((1 / 1 ^ 2 : ℝ) / 2) * ‖x - x₀‖ ^ 2 := by
      ext x
      exact regularizedObj_apply _ _ _ _
    rw [heq]
    exact hf_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hK_cont : Continuous K := Polynomial.continuous_polyakTsybakovKernel 3
  have hnoise1 : AdversarialNoiseAssumptions P xT1 r ξ ξ' e 1 := by
    have h0 := adversarialNoiseAssumptions_infinitePi_constNoise hQ_ne hQ_compact.isClosed
      hQ_conv hf_cont hK_cont (theorem1Alpha (1 / 2)) τ x₀ 1 (-(1 / 2 : ℝ)) 1
      (by norm_num) (by norm_num) zero_le_one
    dsimp only [E, P, xT1, r, ξ, ξ', e]
    simpa only [hfin] using h0
  have hnoise2 : AdversarialNoiseAssumptions P xT2 r ξ ξ' e 1 := by
    have h0 := adversarialNoiseAssumptions_infinitePi_constNoise hQ_ne hQ_compact.isClosed
      hQ_conv hf_reg_cont hK_cont (theorem1Alpha (1 / 1 ^ 2)) τ x₀ 1 (-(1 / 2 : ℝ)) 1
      (by norm_num) (by norm_num) zero_le_one
    dsimp only [E, P, xT2, r, ξ, ξ', e]
    simpa only [hfin] using h0
  have h1 := theorem_1_legendreKernel (P := P) (E := E) hn hQ_ne hQ_compact hQ_conv
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
    hG_nn (by norm_num : (0 : ℝ) < 1) hsc
    (by simpa only [hfin, Q, τ] using hsmooth)
    (by simpa only [hfin, Q, τ, G] using hlip)
    (fun _ ↦ hx₀_mem)
    (by simpa only [hfin, xT1, τ] using hnoise1)
    (mem_closedBall_self zero_le_one)
    (by norm_num : 1 ≤ 10)
  have hf_smooth_univ :
      ContDiffOn ℝ ((⌈(3 : ℝ)⌉₊ - 1 : ℕ) : WithTop ℕ∞) section4QuadraticObj univ :=
    (hcont_quad.of_le le_top).contDiffOn
  have hconv : ConvexOn ℝ Q section4QuadraticObj :=
    hsc.convexOn (fun r ↦ by positivity)
  have hN2_ge : theorem2IterationBound Q K 3 1 G 1 1 1 1 (finrank ℝ E) ≤ (N₂ : ℝ) := by
    rw [hfin]
    have hle : theorem2IterationBound Q K 3 1 G 1 1 1 1 3 ≤
        (⌈theorem2IterationBound Q K 3 1 G 1 1 1 1 3⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hcast :
        ((⌈theorem2IterationBound Q K 3 1 G 1 1 1 1 3⌉₊ + 1 : ℕ) : ℝ) ≤ (N₂ : ℝ) := by
      exact_mod_cast le_max_right 1 _
    push_cast at hcast
    linarith
  have h2 := theorem_2_legendreKernel (P := P) (E := E) hn hQ_ne hQ_compact hQ_conv isOpen_univ
    (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1) hG_nn
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)
    hconv (subset_univ _) hf_smooth_univ
    (by simpa only [hfin, Q, τ] using hsmooth)
    (by simpa only [hfin, Q, τ, G] using hlip)
    hx₀_mem (mem_closedBall_self zero_le_one)
    (by simp only [sub_zero, hx₀_norm]; norm_num)
    (fun _ ↦ hx₀_mem)
    (by simpa only [hfin, xT2, τ] using hnoise2)
    (le_max_left 1 _)
    hN2_ge
  refine ⟨inferInstance, hnoise1, hnoise2, ?_, ?_⟩
  · dsimp only [xT1, τ, K]
    simpa only [hfin, Nat.cast_ofNat] using h1
  · dsimp only [xT2, τ, K]
    simpa only [hfin] using h2

end DiscrepancyAndJointWitnesses

end

end Papers.arxiv_2101_03821
