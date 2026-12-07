module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.Defs

import Papers.arxiv_2104_01513.ConcavityBlowUp
import Papers.arxiv_2104_01513.EnergyIdentity
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Finite-Time Blow-Up Theorem for the Constant Mean Curvature `H`-Surface Heat Flow

This module formalizes **Theorem 1** of Haixia Li, *Finite time blow-up for the
heat flow of H-surface with constant mean curvature*, arXiv:2104.01513v1:

1. **Step I (Section 2, (2.5)–(2.10))**:
   `step1_no_global_of_energy_nonneg` proves that when `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`, no global regular
   solution can maintain `E(u(t)) ≥ 0` for all `t ≥ 0`, by combining the Gronwall exponential lower
   bound `‖u(t)‖₂² ≥ (‖u₀‖₂² - (6 / λ₁) E(u₀)) exp(λ₁ t)` with the Bochner +
   Cauchy-Schwarz + energy-identity upper bound `‖u(t)‖₂ ≤ ‖u₀‖₂ + √(E(u₀) t)`.
2. **Step II (Section 2, (2.11)–(2.18))**:
   `theorem_main_lifespan_bound` establishes the explicit finite-time upper bound
   `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))` for every regular solution on `[0, T)` via Levine's
   auxiliary functional `F(t) = ∫₀ᵗ ‖u(s)‖₂² ds + (T - t) ‖u₀‖₂² + β (t + σ)²` and Lemma 2.
3. **Theorem 1**:
   `theorem_main` combines Steps I and II to prove both non-existence of global regular solutions
   and the explicit lifespan upper bound `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))`.

## Main declarations

* `Papers.arxiv_2104_01513.step1_no_global_of_energy_nonneg`: Step I contradiction for global
  regular solutions with nonnegative potential energy.
* `Papers.arxiv_2104_01513.theorem_main_lifespan_bound`: Step II explicit upper bound
  `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))` on `[0, T)`.
* `Papers.arxiv_2104_01513.ne_zero_of_init`: automatic non-degeneracy `H₀ ≠ 0 ∧ u₀ ≠ 0` from
  `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`.
* `Papers.arxiv_2104_01513.theorem_main`: **Theorem 1** — finite-time
  blow-up and explicit lifespan upper bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma h10Vec3_eq_of_ae_eq {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ : H10Vec3 Omega} {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (h1 : ∀ i : Fin 3,
      (TauCeti.W1p.value (v₁ i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ f x i)
    (h2 : ∀ i : Fin 3,
      (TauCeti.W1p.value (v₂ i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ f x i) :
    v₁ = v₂ := by
  refine PiLp.ext fun i ↦ Subtype.ext ?_
  exact TauCeti.W1p.ext_value (p := 2) (Lp.ext ((h1 i).trans (h2 i).symm))

private lemma l2NormSq_pos_of_ne_zero {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : H10Vec3 Omega} (hu₀ : u₀ ≠ 0) :
    0 < l2NormSq u₀ := by
  by_contra hle
  push Not at hle
  have hzero : l2NormSq u₀ = 0 := le_antisymm hle (l2NormSq_nonneg u₀)
  rw [l2NormSq_def] at hzero
  have hcomp : ∀ i : Fin 3,
      ‖TauCeti.W1p.value (u₀ i : TauCeti.W1p volume Omega 2)‖ ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hzero i (Finset.mem_univ i)
  apply hu₀
  refine PiLp.ext fun i ↦ Subtype.ext ?_
  have hval0 : TauCeti.W1p.value (u₀ i : TauCeti.W1p volume Omega 2) = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (hcomp i))
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  exact TauCeti.W1p.ext_value (p := 2) (hval0.trans hv0.symm)

private lemma l2NormSq_pos_of_init {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) :
    0 < l2NormSq u₀ := by
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    simp [potentialEnergy_zero, l2NormSq_zero] at hinit
  · exact l2NormSq_pos_of_ne_zero hu₀

private lemma continuous_l2NormSq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous (fun v : H10Vec3 Omega ↦ l2NormSq v) := by
  rw [funext l2NormSq_def]
  have hcomp (i : Fin 3) : Continuous (fun v : H10Vec3 Omega ↦
      ‖TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2)‖ ^ 2) := by
    have hv : Continuous (fun v : H10Vec3 Omega ↦
        TauCeti.W1p.valueL (v i : TauCeti.W1p volume Omega 2)) :=
      TauCeti.W1p.valueL.continuous.comp
        ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
          (PiLp.continuous_apply (p := 2)
            (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
    exact ((continuous_norm.comp hv).pow 2).congr fun v ↦ by simp [TauCeti.W1p.valueL_apply]
  simp_rw [Fin.sum_univ_three]
  exact ((hcomp 0).add ((hcomp 1).add (hcomp 2))).congr fun v ↦ by simp [Pi.add_apply]; ring

private lemma continuous_dirichletNormSq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous (fun v : H10Vec3 Omega ↦ dirichletNormSq v) := by
  rw [funext dirichletNormSq_def]
  have hcomp (i : Fin 3) : Continuous (fun v : H10Vec3 Omega ↦
      ‖TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega 2)‖ ^ 2) := by
    have hg : Continuous (fun v : H10Vec3 Omega ↦
        TauCeti.W1p.gradientL (v i : TauCeti.W1p volume Omega 2)) :=
      TauCeti.W1p.gradientL.continuous.comp
        ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
          (PiLp.continuous_apply (p := 2)
            (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
    exact ((continuous_norm.comp hg).pow 2).congr fun v ↦ by simp [TauCeti.W1p.gradientL_apply]
  simp_rw [Fin.sum_univ_three]
  exact ((hcomp 0).add ((hcomp 1).add (hcomp 2))).congr fun v ↦ by simp [Pi.add_apply]; ring

private lemma continuous_potentialEnergy {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (H₀ : ℝ) :
    Continuous (fun v : H10Vec3 Omega ↦ potentialEnergy H₀ v) := by
  rw [funext (potentialEnergy_def H₀)]
  exact (continuous_const.mul continuous_dirichletNormSq).add
    (continuous_const.mul continuous_tripleVolumeIntegral)

private def valLpVec {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    PiLp 2 (fun _ : Fin 3 ↦
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2))

private lemma norm_valLpVec_sq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    ‖valLpVec u‖ ^ 2 = l2NormSq u := by
  rw [PiLp.norm_sq_eq_of_L2, l2NormSq_def]
  rfl

private lemma inner_valLpVec {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u v : H10Vec3 Omega) :
    ⟪valLpVec u, valLpVec v⟫_ℝ =
      ∑ i : Fin 3, ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2)⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

private lemma hasDerivAt_l2NormSq_eq_two_inner
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {uSob : ℝ → H10Vec3 Omega} {utSob : H10Vec3 Omega} {t : ℝ}
    (hu_deriv : HasDerivAt uSob utSob t) :
    HasDerivAt (fun s ↦ l2NormSq (uSob s)) (2 * ⟪valLpVec (uSob t), valLpVec utSob⟫_ℝ) t := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let L_val (i : Fin 3) : H10Vec3 Omega →L[ℝ] Lp ℝ 2 μ :=
    TauCeti.W1p.valueL.comp
      ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.comp
        (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
  have hterm (i : Fin 3) :
      HasDerivAt (fun s ↦ ‖TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2)‖ ^ 2)
        (2 * ⟪TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2)⟫_ℝ) t := by
    have hL (v : H10Vec3 Omega) :
        L_val i v = TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2) :=
      TauCeti.W1p.valueL_apply _
    have hd : HasDerivAt (fun s ↦ TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2))
        (TauCeti.W1p.value (utSob i : TauCeti.W1p volume Omega 2)) t := by
      simpa only [Function.comp_def, hL] using (L_val i).hasFDerivAt.comp_hasDerivAt t hu_deriv
    exact hd.norm_sq
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm i
  rw [← Finset.mul_sum, ← inner_valLpVec] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ l2NormSq_def (uSob s))

/-! ### 1. Step I: Non-Existence of Global Regular Solutions with `E(u(t)) ≥ 0` -/

/-- **Theorem 1, Step I (Section 2, (2.5)–(2.10))**:
suppose `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` on a bounded nonempty open domain `Ω ⊆ ℝ²`. Then there cannot
exist a global regular solution `u : ℝ → ℝ² → ℝ³` to the `H₀`-surface heat flow ((1.2))
with `E(u(t)) ≥ 0` for all `t ≥ 0`. -/
theorem step1_no_global_of_energy_nonneg
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hglobal : ∀ T > (0 : ℝ), IsRegularHSurfaceFlow H₀ Omega u₀ T u)
    (hE_nonneg : ∀ T > (0 : ℝ), ∀ (uSob : ℝ → H10Vec3 Omega),
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) →
      ∀ t ∈ Ico 0 T, 0 ≤ potentialEnergy H₀ (uSob t)) :
    False := by
  let lam1 := firstDirichletEigenvalue2D Omega
  have hlam1 : 0 < lam1 := firstDirichletEigenvalue2D_pos hOmega_bdd hOmega_ne
  let y₀ := l2NormSq u₀
  let E₀ := potentialEnergy H₀ u₀
  have hy₀_nn : 0 ≤ y₀ := l2NormSq_nonneg u₀
  have hc_pos : 0 < y₀ - (6 / lam1) * E₀ := by
    have hmul : 6 * E₀ < lam1 * y₀ := by linarith
    have hdiv : (6 / lam1) * E₀ < y₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hlam1]
      linarith
    linarith
  have hE₀_nn : 0 ≤ E₀ := by
    obtain ⟨uSob₁, _, _, huSob₁_0, _, huSob₁_ae, _⟩ :=
      energy_identity (hglobal 1 zero_lt_one)
    have h1 := hE_nonneg 1 zero_lt_one uSob₁ huSob₁_ae 0 ⟨le_rfl, zero_lt_one⟩
    rwa [huSob₁_0] at h1
  obtain ⟨t₀, ht₀_nn, ht₀_contra⟩ :=
    not_exists_global_exponential_vs_sqrt hlam1 hc_pos hy₀_nn hE₀_nn
  let T := t₀ + 1
  have hT : 0 < T := by linarith
  have hflow := hglobal T hT
  obtain ⟨uSob₁, _, _, huSob₁_ae, hy_deriv⟩ := hasDerivAt_l2NormSq hflow
  obtain ⟨uSob₂, utSob₂, _, _, _, huSob₂_ae, hE_reg₂⟩ := hasDerivAt_potentialEnergy hflow
  obtain ⟨uSob, utSob, ut, huSob_0, huSob_cont, huSob_ae, hreg_ei, hutSob_int, _, hei⟩ :=
    energy_identity hflow
  have huniq1 : ∀ t ∈ Ico 0 T, uSob₁ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₁_ae t ht) (huSob_ae t ht)
  have huniq2 : ∀ t ∈ Ico 0 T, uSob₂ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₂_ae t ht) (huSob_ae t ht)
  let y : ℝ → ℝ := fun t ↦ l2NormSq (uSob t)
  let e : ℝ → ℝ := fun t ↦ potentialEnergy H₀ (uSob t)
  let d : ℝ → ℝ := fun t ↦ l2NormSq (utSob t)
  let y' : ℝ → ℝ := fun t ↦ -2 * nehariFunctional H₀ (uSob t)
  have hy_cont : ContinuousOn y (Ico 0 T) := fun t ht ↦
    continuous_l2NormSq.continuousAt.tendsto.comp (huSob_cont t ht)
  have he_cont : ContinuousOn e (Ico 0 T) := fun t ht ↦
    (continuous_potentialEnergy H₀).continuousAt.tendsto.comp (huSob_cont t ht)
  have hy_deriv' : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t := by
    intro t ht
    have h1 := (hy_deriv t ht).congr_of_eventuallyEq
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact congrArg l2NormSq (huniq1 s (Ioo_subset_Ico_self hs)).symm)
    have h2 : y' t = -2 * nehariFunctional H₀ (uSob₁ t) := by
      dsimp only [y']
      rw [huniq1 t (Ioo_subset_Ico_self ht)]
    rwa [← h2] at h1
  have he_deriv' : ∀ t ∈ Ioo 0 T, HasDerivAt e (-d t) t := by
    intro t ht
    have huSob_eq : uSob₂ =ᶠ[𝓝 t] uSob := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact huniq2 s (Ioo_subset_Ico_self hs)
    have hut_eq : utSob₂ t = utSob t :=
      ((hE_reg₂ t ht).1.congr_of_eventuallyEq huSob_eq.symm).unique (hreg_ei t ht).1
    have h1 := ((hE_reg₂ t ht).2.2.2.2).congr_of_eventuallyEq
      (huSob_eq.mono fun _ hs ↦ congrArg (potentialEnergy H₀) hs.symm)
    dsimp only [e, d]
    rwa [← hut_eq]
  have ht₀_mem : t₀ ∈ Ico 0 T := ⟨ht₀_nn, by linarith⟩
  have he_t₀_nn : 0 ≤ e t₀ := hE_nonneg T hT uSob huSob_ae t₀ ht₀_mem
  have hlower := step1_l2NormSq_lower_bound hT hlam1 hy_cont he_cont hy_deriv' he_deriv'
    (fun _ _ ↦ l2NormSq_nonneg _)
    (fun t _ ↦ by
      have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob t)
      dsimp only [y', e, y]
      linarith)
    (fun t ht ↦ hE_nonneg T hT uSob huSob_ae t ht) t₀ ht₀_mem
  have hlower' : (y₀ - (6 / lam1) * E₀) * Real.exp (lam1 * t₀) ≤ y t₀ := by
    have hy0 : y 0 = y₀ := by dsimp only [y, y₀]; rw [huSob_0]
    have he0 : e 0 = E₀ := by dsimp only [e, E₀]; rw [huSob_0]
    rwa [hy0, he0] at hlower
  have hupper_norm := bochner_l2_growth_bound hT huSob_0 huSob_cont
    (fun s hs ↦ (hreg_ei s hs).1) hutSob_int t₀ ht₀_mem
  have hint_le_E₀ : ∫ s in (0 : ℝ)..t₀, d s ≤ E₀ := by
    have hei0 := hei le_rfl ht₀_nn ht₀_mem.2
    have he0 : e 0 = E₀ := by dsimp only [e, E₀]; rw [huSob_0]
    have hint_eq : ∫ s in (0 : ℝ)..t₀, d s =
        ∫ s in (0 : ℝ)..t₀, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht₀_nn, intervalIntegral.integral_of_le ht₀_nn,
        MeasureTheory.setIntegral_congr_ae measurableSet_Ioc]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t₀ := compl_mem_ae_iff.2 (measure_singleton t₀)
      filter_upwards [hae_ne] with s hne hs
      have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hne).trans ht₀_mem.2⟩
      exact (hreg_ei s hs_oo).2.2.2
    dsimp only [e] at hei0 he0 he_t₀_nn
    linarith
  have hsqrt_y : √(y t₀) ≤ √y₀ + √(E₀ * t₀) := by
    have h1 : √(∫ s in (0 : ℝ)..t₀, d s) ≤ √E₀ := Real.sqrt_le_sqrt hint_le_E₀
    have h2 : √(∫ s in (0 : ℝ)..t₀, d s) * √t₀ ≤ √E₀ * √t₀ :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    rw [← Real.sqrt_mul hE₀_nn] at h2
    dsimp only [y, y₀, d] at hupper_norm ⊢
    linarith
  have hupper_sq : y t₀ ≤ (√y₀ + √(E₀ * t₀)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_y 2
    rwa [Real.sq_sqrt (l2NormSq_nonneg _)] at hsq
  linarith

/-! ### 2. Step II: Explicit Finite-Time Blow-Up Upper Bound ((2.18)) -/

/-- **Theorem 1, Step II (Section 2, (2.11)–(2.18))**:
for every bounded nonempty open domain `Ω ⊆ ℝ²` and every regular solution
`u : Ω × [0, T) → ℝ³` (`T > 0`) to (1.2) with `H ≡ H₀`, `χ = 0`, and initial datum
`u₀ ∈ H¹₀(Ω; ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`, the existence time `T` satisfies
`T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))`. -/
theorem theorem_main_lifespan_bound
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    T ≤ 16 * l2NormSq u₀ /
      (firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀) := by
  let lam1 := firstDirichletEigenvalue2D Omega
  have hlam1 : 0 < lam1 := firstDirichletEigenvalue2D_pos hOmega_bdd hOmega_ne
  let y₀ := l2NormSq u₀
  let E₀ := potentialEnergy H₀ u₀
  have hy₀_pos : 0 < y₀ := l2NormSq_pos_of_init hinit
  have hgap : 0 < lam1 * y₀ - 6 * E₀ := by dsimp only [lam1, y₀, E₀]; linarith
  refine step2_optimize_bound hy₀_pos hgap fun β hβ σ hσ ↦ ?_
  obtain ⟨uSob₁, _, _, huSob₁_ae, hy_deriv₁⟩ := hasDerivAt_l2NormSq hflow
  obtain ⟨uSob₂, utSob₂, _, _, _, huSob₂_ae, hE_reg₂⟩ := hasDerivAt_potentialEnergy hflow
  obtain ⟨uSob, utSob, ut, hu₀, huSob_cont, hu_ae, hreg_ei, hutSob_int, _, hei⟩ :=
    energy_identity hflow
  have hT : 0 < T := hflow.1
  have huniq1 : ∀ t ∈ Ico 0 T, uSob₁ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₁_ae t ht) (hu_ae t ht)
  have huniq2 : ∀ t ∈ Ico 0 T, uSob₂ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₂_ae t ht) (hu_ae t ht)
  let y : ℝ → ℝ := fun t ↦ l2NormSq (uSob t)
  let e : ℝ → ℝ := fun t ↦ potentialEnergy H₀ (uSob t)
  let d : ℝ → ℝ := fun t ↦ l2NormSq (utSob t)
  let y' : ℝ → ℝ := fun t ↦ -2 * nehariFunctional H₀ (uSob t)
  let c : ℝ → ℝ := fun t ↦ ⟪valLpVec (uSob t), valLpVec (utSob t)⟫_ℝ
  have hy0 : y 0 = y₀ := by dsimp only [y, y₀]; rw [hu₀]
  have he0 : e 0 = E₀ := by dsimp only [e, E₀]; rw [hu₀]
  have hy_cont : ContinuousOn y (Ico 0 T) := fun t ht ↦
    continuous_l2NormSq.continuousAt.tendsto.comp (huSob_cont t ht)
  have he_cont : ContinuousOn e (Ico 0 T) := fun t ht ↦
    (continuous_potentialEnergy H₀).continuousAt.tendsto.comp (huSob_cont t ht)
  have hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t := by
    intro t ht
    have h1 := (hy_deriv₁ t ht).congr_of_eventuallyEq
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact congrArg l2NormSq (huniq1 s (Ioo_subset_Ico_self hs)).symm)
    have h2 : y' t = -2 * nehariFunctional H₀ (uSob₁ t) := by
      dsimp only [y']
      rw [huniq1 t (Ioo_subset_Ico_self ht)]
    rwa [← h2] at h1
  have he_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt e (-d t) t := by
    intro t ht
    have huSob_eq : uSob₂ =ᶠ[𝓝 t] uSob := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact huniq2 s (Ioo_subset_Ico_self hs)
    have hut_eq : utSob₂ t = utSob t :=
      ((hE_reg₂ t ht).1.congr_of_eventuallyEq huSob_eq.symm).unique (hreg_ei t ht).1
    have h1 := ((hE_reg₂ t ht).2.2.2.2).congr_of_eventuallyEq
      (huSob_eq.mono fun _ hs ↦ congrArg (potentialEnergy H₀) hs.symm)
    dsimp only [e, d]
    rwa [← hut_eq]
  have hy'_eq_c : ∀ s ∈ Ioo 0 T, y' s = 2 * c s := fun s hs ↦
    (hy_deriv s hs).unique (hasDerivAt_l2NormSq_eq_two_inner (hreg_ei s hs).1)
  have hy'_nonneg : ∀ s ∈ Ioo 0 T, 0 ≤ y' s := by
    intro s hs_mem
    have hlower := step1_gronwall_lower_bound hT hlam1 hy_cont he_cont hy_deriv he_deriv
      (fun _ _ ↦ l2NormSq_nonneg _)
      (fun r _ ↦ by
        have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob r)
        dsimp only [y', e, y]
        linarith)
      s (Ioo_subset_Ico_self hs_mem)
    rw [hy0, he0] at hlower
    have hc_pos : 0 < y₀ - (6 / lam1) * E₀ := by
      have hdiv : (6 / lam1) * E₀ < y₀ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hlam1]
        linarith
      linarith
    have hpos_gron : 0 ≤ y s - (6 / lam1) * e s :=
      (mul_nonneg hc_pos.le (Real.exp_pos _).le).trans hlower
    have hmul_lam : 0 ≤ lam1 * (y s - (6 / lam1) * e s) := mul_nonneg hlam1.le hpos_gron
    have hlam_eq : lam1 * (y s - (6 / lam1) * e s) = lam1 * y s - 6 * e s := by
      field_simp [hlam1.ne']
    have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob s)
    dsimp only [y', e, y] at hlam_eq hmul_lam ⊢
    linarith
  have hy_mono_Ico : MonotoneOn y (Ico 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 T) hy_cont ?_ ?_
    · intro s hs
      rw [interior_Ico] at hs
      exact (hy_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hy_deriv s hs).deriv]
      exact hy'_nonneg s hs
  refine levine_functional_lifespan_le hT hy0 hy₀_pos.le hβ.1 hσ
    (fun s _ ↦ l2NormSq_nonneg _) hy_cont hy_deriv
    (continuousOn_levineFunctional hy_cont) fun t ht ↦ ?_
  let B : ℝ := ∫ s in (0 : ℝ)..t, d s
  let C : ℝ := ∫ s in (0 : ℝ)..t, c s
  have hB_nn : 0 ≤ B :=
    intervalIntegral.integral_nonneg ht.1.le fun s _ ↦ l2NormSq_nonneg _
  have hC_int : IntervalIntegrable c volume 0 t := by
    have hy'_int : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * y' s) volume 0 t := by
      have hy_uIcc : ContinuousOn y (uIcc 0 t) := by
        rw [uIcc_of_le ht.1.le]
        exact hy_cont.mono (Icc_subset_Ico_right ht.2)
      have hftc_int := intervalIntegral.intervalIntegrable_deriv_of_nonneg hy_uIcc
        (fun s hs ↦ by
          rw [min_eq_left ht.1.le, max_eq_right ht.1.le] at hs
          exact hy_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
        (fun s hs ↦ by
          rw [min_eq_left ht.1.le, max_eq_right ht.1.le] at hs
          exact hy'_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
      exact hftc_int.const_mul (1 / 2)
    refine hy'_int.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1.le]
    have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
    filter_upwards [hae_ne] with s hne hs
    have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hne).trans ht.2⟩
    rw [hy'_eq_c s hs_oo]
    ring
  have hCS : C ^ 2 ≤ (∫ s in (0 : ℝ)..t, y s) * B := by
    let μt := volume.restrict (Ioc 0 t)
    have hmem_A : MemLp (fun s ↦ √(y s)) 2 μt := by
      have hy_on : IntegrableOn y (Ioc 0 t) :=
        ((hy_cont.mono (Icc_subset_Ico_right ht.2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hy_on.aestronglyMeasurable)]
      refine hy_on.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      exact (Real.sq_sqrt (l2NormSq_nonneg _)).symm
    have hmem_B : MemLp (fun s ↦ √(d s)) 2 μt := by
      have hd_on : IntegrableOn d (Ioc 0 t) := hutSob_int t (Ioo_subset_Ico_self ht)
      rw [memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hd_on.aestronglyMeasurable)]
      refine hd_on.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      exact (Real.sq_sqrt (l2NormSq_nonneg _)).symm
    have hcs_t := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_A hmem_B
    have hA_eq : ∫ s in Ioc 0 t, √(y s) ^ 2 = ∫ s in (0 : ℝ)..t, y s := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ Real.sq_sqrt (l2NormSq_nonneg _)
    have hB_eq : ∫ s in Ioc 0 t, √(d s) ^ 2 = B := by
      dsimp only [B]
      rw [intervalIntegral.integral_of_le ht.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ Real.sq_sqrt (l2NormSq_nonneg _)
    rw [hA_eq, hB_eq] at hcs_t
    have hpt : ∀ s ∈ Ioc 0 t, |c s| ≤ √(y s) * √(d s) := by
      intro s _
      dsimp only [c, y, d]
      rw [← norm_valLpVec_sq, Real.sqrt_sq (norm_nonneg _),
        ← norm_valLpVec_sq, Real.sqrt_sq (norm_nonneg _)]
      exact abs_real_inner_le_norm (valLpVec (uSob s)) (valLpVec (utSob s))
    have hC_abs : |C| ≤ ∫ s in Ioc 0 t, √(y s) * √(d s) := by
      dsimp only [C]
      rw [intervalIntegral.integral_of_le ht.1.le]
      calc |∫ s in Ioc 0 t, c s| ≤ ∫ s in Ioc 0 t, |c s| := abs_integral_le_integral_abs
        _ ≤ ∫ s in Ioc 0 t, √(y s) * √(d s) :=
          setIntegral_mono_on hC_int.1.abs (hmem_A.integrable_mul hmem_B) measurableSet_Ioc hpt
    calc C ^ 2 = |C| ^ 2 := (sq_abs C).symm
      _ ≤ (∫ s in Ioc 0 t, √(y s) * √(d s)) ^ 2 := pow_le_pow_left₀ (abs_nonneg C) hC_abs 2
      _ ≤ (∫ s in (0 : ℝ)..t, y s) * B := hcs_t
  have hC_eq : 2 * C = y t - y₀ := by
    have h2C : 2 * C = ∫ s in (0 : ℝ)..t, y' s := by
      dsimp only [C]
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
        MeasureTheory.setIntegral_congr_ae measurableSet_Ioc]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
      filter_upwards [hae_ne] with s hne hs
      have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hne).trans ht.2⟩
      exact (hy'_eq_c s hs_oo).symm
    have h2C_int : IntervalIntegrable y' volume 0 t := by
      refine (hC_int.const_mul 2).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
        uIoc_of_le ht.1.le]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
      filter_upwards [hae_ne] with s hne hs
      have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hne).trans ht.2⟩
      exact (hy'_eq_c s hs_oo).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (hy_cont.mono (Icc_subset_Ico_right ht.2))
      (fun s hs ↦ hy_deriv s ⟨hs.1, hs.2.trans ht.2⟩) h2C_int
    rw [h2C, hftc, hy0]
  have hEI : e t + B = E₀ := by
    have h := hei le_rfl ht.1.le ht.2
    have hB_eq : B =
        ∫ s in (0 : ℝ)..t, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2 := by
      dsimp only [B]
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
        MeasureTheory.setIntegral_congr_ae measurableSet_Ioc]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
      filter_upwards [hae_ne] with s hne hs
      have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hne).trans ht.2⟩
      exact (hreg_ei s hs_oo).2.2.2
    rw [← hB_eq, hu₀] at h
    dsimp only [e, E₀]
    linarith
  have hy_mono : y₀ ≤ y t := by
    rw [← hy0]
    exact hy_mono_Ico ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1.le
  have hy'_ineq : lam1 * y t - 6 * e t ≤ y' t := by
    have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob t)
    dsimp only [y', e, y]
    linarith
  exact levine_concavity_ineq (Ioo_subset_Ico_self ht)
    (fun s _ ↦ l2NormSq_nonneg _) hy₀_pos.le hβ.1.le hB_nn hCS hC_eq hEI hy_mono hy'_ineq
    (by linarith [hβ.2]) hlam1.le

/-! ### 3. Main Theorem (Theorem 1) -/

/-- Any initial datum `u₀ ∈ H¹₀(Ω; ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` ((2.4))
automatically satisfies `H₀ ≠ 0` and `u₀ ≠ 0`. -/
theorem ne_zero_of_init
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) :
    H₀ ≠ 0 ∧ u₀ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hpoinc := firstDirichletEigenvalue2D_mul_l2NormSq_le hOmega_bdd u₀
    have hdir := dirichletNormSq_nonneg u₀
    rw [potentialEnergy_def] at hinit
    linarith
  · rintro rfl
    simp [potentialEnergy_zero, l2NormSq_zero] at hinit

/-- **Theorem 1 (Section 2)**:
for any bounded nonempty open domain `Ω ⊆ ℝ²`, constant mean curvature `H₀ ∈ ℝ`, and initial datum
`u₀ ∈ H¹₀(Ω; ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` ((2.4)), where `λ₁ > 0` is
the first Dirichlet eigenvalue of `-Δ` on `Ω`:
1. Any regular solution `u` to problem (1.2) blows up in finite time (there is no global
   regular solution on `Ω × [0, ∞)`), and
2. For every regular solution `u` on `Ω × [0, T)`, the lifespan `T` satisfies the explicit upper
   bound `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))`. -/
theorem theorem_main
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) :
    (∀ u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ¬ ∀ T > (0 : ℝ), IsRegularHSurfaceFlow H₀ Omega u₀ T u) ∧
    (∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)},
      IsRegularHSurfaceFlow H₀ Omega u₀ T u →
      T ≤ 16 * l2NormSq u₀ /
        (firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀)) := by
  refine ⟨?_, fun hflow ↦ theorem_main_lifespan_bound hOmega_bdd hOmega_ne hinit hflow⟩
  intro u hglobal
  let B₀ : ℝ := 16 * l2NormSq u₀ /
    (firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀)
  have hB₀_nn : 0 ≤ B₀ := by
    have hy₀ : 0 ≤ l2NormSq u₀ := l2NormSq_nonneg u₀
    have hgap : 0 < firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀ := by
      linarith
    positivity
  have hT : 0 < B₀ + 1 := by linarith
  have hle := theorem_main_lifespan_bound hOmega_bdd hOmega_ne hinit (hglobal (B₀ + 1) hT)
  dsimp only [B₀] at hle
  linarith

end Papers.arxiv_2104_01513
