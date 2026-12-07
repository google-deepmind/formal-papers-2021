module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, Hatem Zaag, "The Blow-Up
   Rate for a Non-Scaling Invariant Semilinear Heat Equation", arXiv:2102.00768v2,
   https://arxiv.org/abs/2102.00768, DOI: https://doi.org/10.1007/s00205-022-01760-w. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_00768.GlobalSimilarityBounds

/-!
# Global Similarity Energy Bounds Corollary 3 and Section 3.3 Corollary Engine

Specializes `exists_globalSimilarityBounds_of_dissipation` in two ways:
1. `exists_globalSimilarityBounds_of_derivSq_dissipation` (`\label{4dec1}`): deduces
   $\gamma = 0$ `HasGlobalSimilarityBounds` and structural inequalities purely from uniform
   unit-slab $L^2$-dissipation of $\partial_s w$ and a bounded perturbed energy combination.
2. `exists_global_similarity_energy_bounds` (Corollary 3, `\label{19dec3}`): establishes global
   weighted similarity energy and unit-slab dissipation bounds at polynomial rate $s^{b+1}$
   ($b = m_0(p + 3)/2$) for any blow-up solution `u`.

## Main declarations

- `exists_globalSimilarityBounds_of_derivSq_dissipation`: reusable Section 3.3 corollary engine
  (`\label{4dec1}`).
- `exists_global_similarity_energy_bounds`: Corollary 3 (`\label{19dec3}`, `\eqref{2018N0}`,
  `\eqref{18jan1bis}`, `\eqref{18jan1}`, `\eqref{30ct1}`).

## Source correspondence

Formalizes Corollary 3 (`\label{19dec3}`) and the reusable deduction underlying Corollary 4
(`\label{4dec1}`) in `main.tex` (`arXiv:2102.00768v2`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_00768

private lemma log_two_add_sq_pos'''' (u : ℝ) : 0 < Real.log (2 + u ^ 2) :=
  Real.log_pos (by nlinarith [sq_nonneg u])

private lemma rpow_neg_ge_of_Icc_one'' {s τ r : ℝ} (hs1 : 1 ≤ s) (hτ : τ ∈ Icc s (s + 1)) :
    (2 : ℝ) ^ (-|r|) * s ^ (-r) ≤ τ ^ (-r) := by
  have hs0 : 0 < s := by linarith
  have hτ_le : τ ≤ 2 * s := by linarith [hτ.2]
  rcases le_or_gt 0 r with hr | hr
  · have h1 : (2 * s) ^ (-r) ≤ τ ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hτ.1]) hτ_le (by linarith)
    rw [Real.mul_rpow zero_le_two hs0.le] at h1
    rw [abs_of_nonneg hr]
    exact h1
  · have h1 : s ^ (-r) ≤ τ ^ (-r) := Real.rpow_le_rpow hs0.le hτ.1 (by linarith)
    have h2 : (2 : ℝ) ^ (-|r|) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (abs_nonneg r))
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hs0.le (-r)) h2).trans h1

private lemma derivSq_pointwise_bound {N : ℕ} {p a T S₀ E₀ C_J C₀ C_sub Mρ α_min S₁ D_yng C_pw : ℝ}
    (hp : 1 < p) (hpm : 0 < p - 1) (hp1 : 0 < p + 1)
    (hC₀ : 0 < C₀) (hC_sub : 0 < C_sub) (hE₀ : 0 < E₀) (hCJ_nn : 0 ≤ C_J)
    (hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ)
    (hα_pos : 0 < α_min) (hα1 : α_min ≤ (p - 1) / 2) (hα2 : α_min ≤ 1 / 2)
    (hD_def : D_yng = 2 / α_min)
    (hS₀_S₁ : S₀ ≤ S₁) (hS₁_ge1 : 1 ≤ S₁)
    (hS₁_coef : 4 * ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) +
      |a| / (p - 1) + (p + 1) * C_J) / α_min ≤ S₁)
    (hC_pw_def : C_pw = ((p + 1) * E₀ + (p + 1) * C_sub * Mρ +
      (p + 1) * C_sub * C₀ * (E₀ + C₀ * Mρ) + D_yng / 2) / (α_min / 2))
    (hpot_eq : ∀ s ≥ 1, ∀ z : ℝ,
      C₀⁻¹ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a) ≤
        Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) + C₀ * Real.exp (-s) ∧
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
          potential p a (scalingPhi p a s * z) ≤
        C₀ * Real.exp (-s) + C₀ * (s ^ (-a) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a))
    (hsub_bd : ∀ s ≥ 1, ∀ z : ℝ,
      Real.exp (-(p + 1) * s / (p - 1)) * s ^ (2 * a / (p - 1)) *
        |potential p a (scalingPhi p a s * z) -
          scalingPhi p a s * z * nonlinearity p a (scalingPhi p a s * z) / (p + 1)| ≤
        C_sub * Real.exp (-s) + C_sub / s ^ (a + 1) * |z| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a s) ^ 2 * z ^ 2)) ^ a)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsSemilinearHeatBlowUpSol N p a T u)
    {c_J : ℝ → ℝ} (hcJ : ∀ {s : ℝ}, S₀ ≤ s → |c_J s| ≤ C_J / s)
    (h_E_c : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ}, max (1 - Real.log T) S₀ ≤ s →
      |naturalEnergy p a s (similarityTransform p a T x₀ u s) +
        c_J s * (∫ y, (similarityTransform p a T x₀ u s y) ^ 2 * gaussianWeight y)| ≤ E₀)
    (x₀ : EuclideanSpace ℝ (Fin N)) {τ : ℝ} (hτ : max (1 - Real.log T) S₁ ≤ τ) :
    let w := similarityTransform p a T x₀ u
    (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
      C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ∧
    τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
      C₀ * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) *
        (C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
        E₀ + C₀ * Mρ) := by
  intro w
  let _ := hE₀
  have hτ_S₀ : max (1 - Real.log T) S₀ ≤ τ := (max_le_max_left _ hS₀_S₁).trans hτ
  have hτS₁ : S₁ ≤ τ := (le_max_right _ _).trans hτ
  have hτ1 : 1 ≤ τ := hS₁_ge1.trans hτS₁
  have hτ0 : 0 < τ := by linarith only [hτ1]
  have hτT : -Real.log T < τ := by linarith only [le_max_left (1 - Real.log T) S₁, hτ]
  have hEτ_c := h_E_c x₀ hτ_S₀
  obtain ⟨Bτ, hBτ, hsubτ⟩ := exists_subslab_bounds_similarityTransform hp hu hτ0 hτT le_rfl
  obtain ⟨hBτ_pt, _, _, _, _⟩ := hsubτ x₀
  have hint_gw2 := integrable_grad_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_dt2 := integrable_deriv_w_sq_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_nl := integrable_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  let Wτ : ℝ := Real.exp (-(p + 1) * τ / (p - 1)) * τ ^ (2 * a / (p - 1))
  have hWτ_nn : 0 ≤ Wτ := by dsimp only [Wτ]; positivity
  have hint_F := integrable_potential_gaussianWeight hp x₀ hu hτ0 hτT
  have hint_rem := integrable_potential_sub_nonlinearity_gaussianWeight hp x₀ hu hτ0 hτT
  have hE_eq : naturalEnergy p a τ (w τ) =
      1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
      Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) := by
    let t1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 1 / 2 * (‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)
    let t2 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ 1 / (2 * (p - 1)) * ((w τ y) ^ 2 * gaussianWeight y)
    let t3 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y)
    have ht1 : Integrable t1 := hint_gw2.const_mul _
    have ht2 : Integrable t2 := hint_w2.const_mul _
    have ht3 : Integrable t3 := hint_F.const_mul _
    have ht12 : Integrable (fun y ↦ t1 y + t2 y) := ht1.add ht2
    have hsub : ∫ y, (t1 y + t2 y - t3 y) = (∫ y, (t1 y + t2 y)) - ∫ y, t3 y :=
      integral_sub ht12 ht3
    have hadd : ∫ y, (t1 y + t2 y) = (∫ y, t1 y) + ∫ y, t2 y := integral_add ht1 ht2
    have hpt : ∀ y, (1 / 2 * ‖∇ (w τ) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w τ y) ^ 2 -
        Wτ * potential p a (scalingPhi p a τ * w τ y)) * gaussianWeight y =
        t1 y + t2 y - t3 y := fun y ↦ by dsimp only [t1, t2, t3]; ring
    rw [naturalEnergy_def]; dsimp only [Wτ] at hpt ⊢
    rw [integral_congr_ae (ae_of_all _ hpt), hsub, hadd]
    dsimp only [t1, t2, t3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hid := integral_mul_deriv_similarityTransform_gaussianWeight_eq hp x₀ hu hτ0 hτT
  have hexp_le1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hτ0])
  have hF_low : C₀⁻¹ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) ≤
      Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) + C₀ * Mρ := by
    let f1 : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y)
    let f2 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (C₀ * Real.exp (-τ)) * gaussianWeight y
    have hf1 : Integrable f1 := hint_F.const_mul _
    have hf2 : Integrable f2 := integrable_gaussianWeight.const_mul _
    have hf12 : Integrable (fun y ↦ f1 y + f2 y) := hf1.add hf2
    have hmono_f := integral_mono ((hint_nl.const_mul (τ ^ (-a))).const_mul C₀⁻¹) hf12 fun y ↦ by
      have hpt := mul_le_mul_of_nonneg_right (hpot_eq τ hτ1 (w τ y)).1 (gaussianWeight_pos y).le
      dsimp only [f1, f2, Wτ] at hpt ⊢; linarith only [hpt]
    have hadd_f : ∫ y, (f1 y + f2 y) = (∫ y, f1 y) + ∫ y, f2 y := integral_add hf1 hf2
    rw [hadd_f] at hmono_f; dsimp only [f1, f2] at hmono_f
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono_f
    have hCM : (C₀ * Real.exp (-τ)) * ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ C₀ * Mρ :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 hC₀.le) hMρ_bd
        integral_gaussianWeight_pos.le (by positivity)).trans_eq (by ring)
    linarith only [hmono_f, hCM]
  have hF_split : Wτ * (∫ y, potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) =
      1 / (p + 1) * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
      Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y) := by
    let s1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (1 / (p + 1) * τ ^ (-a)) *
      (|w τ y| ^ (p + 1) * (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a *
        gaussianWeight y)
    let s2 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
      Wτ * ((potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y)
    have hs1 : Integrable s1 := hint_nl.const_mul _
    have hs2 : Integrable s2 := hint_rem.const_mul _
    have hpt : ∀ y, Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y) =
        s1 y + s2 y := fun y ↦ by
      have hsc := scaling_nonlinearity_identity hp a hτ0 (w τ y)
      dsimp only [s1, s2, Wτ] at hsc ⊢
      calc Wτ * (potential p a (scalingPhi p a τ * w τ y) * gaussianWeight y)
          = 1 / (p + 1) * (Wτ * (scalingPhi p a τ * w τ y *
              nonlinearity p a (scalingPhi p a τ * w τ y))) * gaussianWeight y +
            Wτ * ((potential p a (scalingPhi p a τ * w τ y) -
              scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
              gaussianWeight y) := by field_simp [hp1.ne']; ring
        _ = _ := by rw [hsc]; ring
    have hadd : ∫ y, (s1 y + s2 y) = (∫ y, s1 y) + ∫ y, s2 y := integral_add hs1 hs2
    rw [← integral_const_mul (μ := volume) Wτ, integral_congr_ae (ae_of_all _ hpt), hadd]
    dsimp only [s1, s2]; rw [integral_const_mul, integral_const_mul]; ring
  have hgw2τ_nn : 0 ≤ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hw2τ_nn : 0 ≤ ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hdt2τ_nn : 0 ≤ ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
  have hnl_tau_bd : τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
      C₀ * (1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        (-naturalEnergy p a τ (w τ)) + C₀ * Mρ) := by
    have hF_bd : C₀⁻¹ * (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) ≤
        1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        (-naturalEnergy p a τ (w τ)) + C₀ * Mρ := by linarith only [hF_low, hE_eq]
    have hmul := mul_le_mul_of_nonneg_left hF_bd hC₀.le
    rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at hmul
    exact hmul
  have hpos_id : (p - 1) / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
      1 / 2 * (∫ y, (w τ y) ^ 2 * gaussianWeight y) =
      (p + 1) * naturalEnergy p a τ (w τ) +
      (p + 1) * Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y) -
      a / ((p - 1) * τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
      ∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y := by
    rw [hE_eq, hF_split, hid]; dsimp only [Wτ]; field_simp [hp1.ne', hpm.ne', hτ0.ne']; ring
  have hpos_rem : (p + 1) * Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
        scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
        gaussianWeight y) ≤
      (p + 1) * C_sub * Mρ * Real.exp (-τ) + (p + 1) * C_sub / τ *
        (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) := by
    let r1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (C_sub * Real.exp (-τ)) * gaussianWeight y
    let r2 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (C_sub / τ ^ (a + 1)) * (|w τ y| ^ (p + 1) *
      (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)
    have hr1 : Integrable r1 := integrable_gaussianWeight.const_mul _
    have hr2 : Integrable r2 := hint_nl.const_mul _
    have hr12 : Integrable (fun y ↦ r1 y + r2 y) := hr1.add hr2
    have hmono_r := integral_mono (hint_rem.const_mul Wτ) hr12 fun y ↦ by
      have h1 := mul_le_mul_of_nonneg_left
        (le_abs_self (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)))
        hWτ_nn
      have hpt1 := mul_le_mul_of_nonneg_right (h1.trans (hsub_bd τ hτ1 (w τ y)))
        (gaussianWeight_pos y).le
      dsimp only [r1, r2, Wτ] at hpt1 ⊢; linarith only [hpt1]
    have hadd_r : ∫ y, (r1 y + r2 y) = (∫ y, r1 y) + ∫ y, r2 y := integral_add hr1 hr2
    rw [hadd_r] at hmono_r; dsimp only [r1, r2] at hmono_r
    rw [integral_const_mul, integral_const_mul, integral_const_mul] at hmono_r
    have h_const_c : (C_sub * Real.exp (-τ)) *
        (∫ z : EuclideanSpace ℝ (Fin N), gaussianWeight z) ≤ C_sub * Mρ * Real.exp (-τ) :=
      (mul_le_mul_of_nonneg_left hMρ_bd (by positivity : 0 ≤ C_sub * Real.exp (-τ))).trans_eq
        (by ring)
    have hint_abs : Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
          scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
          gaussianWeight y) ≤
        C_sub * Mρ * Real.exp (-τ) + C_sub / τ ^ (a + 1) *
          (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) := by
      linarith only [hmono_r, h_const_c]
    calc (p + 1) * Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
            gaussianWeight y)
        = (p + 1) * (Wτ * (∫ y, (potential p a (scalingPhi p a τ * w τ y) -
            scalingPhi p a τ * w τ y * nonlinearity p a (scalingPhi p a τ * w τ y) / (p + 1)) *
            gaussianWeight y)) := by ring
      _ ≤ (p + 1) * (C_sub * Mρ * Real.exp (-τ) + C_sub / τ ^ (a + 1) *
            (∫ y, |w τ y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) :=
          mul_le_mul_of_nonneg_left hint_abs hp1.le
      _ = (p + 1) * C_sub * Mρ * Real.exp (-τ) + (p + 1) * C_sub / τ *
            (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) := by
          rw [show a + 1 = a + (1 : ℝ) by ring, Real.rpow_add hτ0, Real.rpow_one,
            Real.rpow_neg hτ0.le]; ring
  have hc_abs : |c_J τ| ≤ C_J / τ := hcJ (hS₀_S₁.trans hτS₁)
  have hE_abs : |naturalEnergy p a τ (w τ)| ≤
      E₀ + C_J / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
    have htri := abs_add_le
      (naturalEnergy p a τ (w τ) + c_J τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y))
      (-(c_J τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y)))
    simp only [add_neg_cancel_right, abs_neg] at htri
    have hc_mul : |c_J τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y)| ≤
        C_J / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
      rw [abs_mul, abs_of_nonneg hw2τ_nn]
      exact mul_le_mul_of_nonneg_right hc_abs hw2τ_nn
    linarith only [htri, hEτ_c, hc_mul]
  have hE_pos : naturalEnergy p a τ (w τ) ≤
      E₀ + C_J / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := (abs_le.mp hE_abs).2
  have hE_neg : -naturalEnergy p a τ (w τ) ≤
      E₀ + C_J / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
    linarith only [(abs_le.mp hE_abs).1]
  have hcs_wdt : ∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y ≤
      α_min / 4 * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        D_yng / 2 * (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
    have hint_wdt : Integrable (fun y ↦ w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y) :=
      integrable_mul_gaussianWeight_of_bound (C := Bτ ^ 2) (k := 1)
        ((contDiff_three_similarityTransform hp x₀ hu hτT).continuous.mul
          (contDiff_one_deriv_similarityTransform hp x₀ hu hτ0 hτT).continuous
          ).aestronglyMeasurable fun y ↦ by
        rw [abs_mul, pow_one]
        exact (mul_le_mul (hBτ_pt τ ⟨le_rfl, le_rfl⟩ y).1
          (hBτ_pt τ ⟨le_rfl, le_rfl⟩ y).2.2.2.2.2.1 (abs_nonneg _) hBτ.le).trans_eq (by ring)
    have hcs : |∫ y, w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y| ≤
        Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have habs_eq : (fun y ↦ |w τ y * deriv (fun r ↦ w r y) τ * gaussianWeight y|) =
          fun y ↦ |w τ y * deriv (fun r ↦ w r y) τ| * gaussianWeight y :=
        funext fun y ↦ by rw [abs_mul, abs_of_pos (gaussianWeight_pos y)]
      rw [habs_eq]
      exact integral_abs_mul_le_sqrt_mul_sqrt (fun y ↦ (gaussianWeight_pos y).le)
        (hint_wdt.abs.congr (ae_of_all _ fun y ↦ by
          dsimp only; rw [abs_mul, abs_of_pos (gaussianWeight_pos y)]))
        hint_w2 hint_dt2
    have h1 := (le_abs_self _).trans hcs
    have hyng : Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) *
          Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤
        α_min / 4 * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
          D_yng / 2 * (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
      have hsq : 0 ≤ (Real.sqrt (α_min / 2) * Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
          Real.sqrt D_yng *
            Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) ^ 2 := sq_nonneg _
      have h_prod : Real.sqrt (α_min / 2) * Real.sqrt D_yng = 1 := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ α_min / 2), hD_def,
          show (α_min / 2) * (2 / α_min) = 1 by field_simp [hα_pos.ne'], Real.sqrt_one]
      have h_w2 : (Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y)) ^ 2 =
          ∫ y, (w τ y) ^ 2 * gaussianWeight y := Real.sq_sqrt hw2τ_nn
      have h_dt2 : (Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) ^ 2 =
          ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y := Real.sq_sqrt hdt2τ_nn
      have h_a : (Real.sqrt (α_min / 2)) ^ 2 = α_min / 2 :=
        Real.sq_sqrt (by positivity : 0 ≤ α_min / 2)
      have h_d : (Real.sqrt D_yng) ^ 2 = D_yng := Real.sq_sqrt (by rw [hD_def]; positivity)
      have hexp :
          (Real.sqrt (α_min / 2) * Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
            Real.sqrt D_yng *
              Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) ^ 2 =
          (α_min / 2) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
            D_yng * (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) -
            2 * (Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) *
              Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) := by
        rw [sub_sq, mul_pow, mul_pow, h_a, h_w2, h_d, h_dt2]
        calc
          _ = (α_min / 2) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) -
              2 * ((Real.sqrt (α_min / 2) * Real.sqrt D_yng) *
                (Real.sqrt (∫ y, (w τ y) ^ 2 * gaussianWeight y) *
                  Real.sqrt (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y))) +
              D_yng * (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by ring
          _ = _ := by rw [h_prod, one_mul]; ring
      linarith only [hsq, hexp]
    linarith only [h1, hyng]
  have hτ_coef : ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) +
      |a| / (p - 1) + (p + 1) * C_J) / τ ≤ α_min / 4 := by
    have hs_c : 4 * ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) +
        |a| / (p - 1) + (p + 1) * C_J) / α_min ≤ τ := hS₁_coef.trans hτS₁
    rw [div_le_iff₀ hα_pos] at hs_c
    rw [div_le_div_iff₀ hτ0 (by norm_num : (0 : ℝ) < 4)]
    linarith only [hs_c]
  have hCJ_tau : C_J / τ ≤ C_J := div_le_self hCJ_nn hτ1
  have hE_neg' : -naturalEnergy p a τ (w τ) ≤
      E₀ + C_J * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
    have hmul := mul_le_mul_of_nonneg_right hCJ_tau hw2τ_nn
    linarith only [hE_neg, hmul]
  have hrem_plug : (p + 1) * C_sub / τ *
        (τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) ≤
      ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ) *
        ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + (∫ y, (w τ y) ^ 2 * gaussianWeight y)) +
      (p + 1) * C_sub * C₀ * (E₀ + C₀ * Mρ) := by
    have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
    have hmul := mul_le_mul_of_nonneg_left hnl_tau_bd (by positivity : 0 ≤ (p + 1) * C_sub / τ)
    have hE_mul := mul_le_mul_of_nonneg_left hE_neg'
      (by positivity : 0 ≤ (p + 1) * C_sub / τ * C₀)
    have hEC_div : (p + 1) * C_sub / τ * C₀ * (E₀ + C₀ * Mρ) ≤
        (p + 1) * C_sub * C₀ * (E₀ + C₀ * Mρ) := by
      rw [show (p + 1) * C_sub / τ * C₀ * (E₀ + C₀ * Mρ) =
        ((p + 1) * C_sub * C₀ * (E₀ + C₀ * Mρ)) / τ by ring]
      exact div_le_self (by positivity) hτ1
    have ha : (p + 1) * C_sub * C₀ * (1 / 2) / τ ≤
        (p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right (a := (1 / 2 : ℝ))
              (by positivity : 0 ≤ 1 / (2 * (p - 1)))).trans
            (le_add_of_nonneg_right hCJ_nn))
          (by positivity)) hτ0.le
    have hb : (p + 1) * C_sub * C₀ * (1 / (2 * (p - 1)) + C_J) / τ ≤
        (p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (by linarith only : 1 / (2 * (p - 1)) + C_J ≤ 1 / 2 + 1 / (2 * (p - 1)) + C_J)
          (by positivity)) hτ0.le
    have ha_m := mul_le_mul_of_nonneg_right ha hgw2τ_nn
    have hb_m := mul_le_mul_of_nonneg_right hb hw2τ_nn
    have h_alg1 : (p + 1) * C_sub / τ *
        (C₀ * (1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
          (-naturalEnergy p a τ (w τ)) + C₀ * Mρ)) =
        (p + 1) * C_sub * C₀ * (1 / 2) / τ * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (p + 1) * C_sub * C₀ * (1 / (2 * (p - 1))) / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        (p + 1) * C_sub / τ * C₀ * (-naturalEnergy p a τ (w τ)) +
        (p + 1) * C_sub / τ * C₀ * (C₀ * Mρ) := by ring
    have h_alg2 : (p + 1) * C_sub / τ * C₀ * (E₀ + C_J * (∫ y, (w τ y) ^ 2 * gaussianWeight y)) +
        (p + 1) * C_sub / τ * C₀ * (C₀ * Mρ) =
        (p + 1) * C_sub * C₀ * C_J / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        (p + 1) * C_sub / τ * C₀ * (E₀ + C₀ * Mρ) := by ring
    have h_alg3 : (p + 1) * C_sub * C₀ * (1 / (2 * (p - 1))) / τ *
          (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
        (p + 1) * C_sub * C₀ * C_J / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y) =
        (p + 1) * C_sub * C₀ * (1 / (2 * (p - 1)) + C_J) / τ *
          (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by ring
    have h_alg4 : ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ) *
          (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ) *
          (∫ y, (w τ y) ^ 2 * gaussianWeight y) =
        ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ) *
          ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
            (∫ y, (w τ y) ^ 2 * gaussianWeight y)) := by ring
    linarith only [hmul, hE_mul, hEC_div, ha_m, hb_m, h_alg1, h_alg2, h_alg3, h_alg4]
  have hE_plug : (p + 1) * naturalEnergy p a τ (w τ) ≤
      (p + 1) * E₀ + ((p + 1) * C_J / τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
    have hmul := mul_le_mul_of_nonneg_left hE_pos hp1.le
    have hdist : (p + 1) * (E₀ + C_J / τ * (∫ y, (w τ y) ^ 2 * gaussianWeight y)) =
        (p + 1) * E₀ + ((p + 1) * C_J / τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by ring
    linarith only [hmul, hdist]
  have ha_plug : -a / ((p - 1) * τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
      (|a| / (p - 1) / τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
    refine mul_le_mul_of_nonneg_right ?_ hw2τ_nn
    rw [show -a / ((p - 1) * τ) = ((-a) / (p - 1)) / τ by field_simp [hpm.ne', hτ0.ne']]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (neg_le_abs a) hpm.le) hτ0.le
  have h_lhs_low : α_min * ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (∫ y, (w τ y) ^ 2 * gaussianWeight y)) ≤
      (p - 1) / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        1 / 2 * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
    have h1 := mul_le_mul_of_nonneg_right hα1 hgw2τ_nn
    have h2 := mul_le_mul_of_nonneg_right hα2 hw2τ_nn
    linarith only [h1, h2]
  have h_rhs_tau : (((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ) *
        ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + (∫ y, (w τ y) ^ 2 * gaussianWeight y)) +
      ((p + 1) * C_J / τ + |a| / (p - 1) / τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y)) ≤
      (α_min / 4) * ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (∫ y, (w τ y) ^ 2 * gaussianWeight y)) := by
    have hpos : 0 ≤ (|a| / (p - 1) + (p + 1) * C_J) / τ := by positivity
    have heq1 : (p + 1) * C_J / τ + |a| / (p - 1) / τ =
        (|a| / (p - 1) + (p + 1) * C_J) / τ := by ring
    have h1 : ((p + 1) * C_J / τ + |a| / (p - 1) / τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
        ((|a| / (p - 1) + (p + 1) * C_J) / τ) *
          ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + (∫ y, (w τ y) ^ 2 * gaussianWeight y)) := by
      rw [heq1]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgw2τ_nn) hpos
    have hm2 := mul_le_mul_of_nonneg_right hτ_coef (add_nonneg hgw2τ_nn hw2τ_nn)
    have hcoef_eq : ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) +
          |a| / (p - 1) + (p + 1) * C_J) / τ =
        ((p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) / τ) +
          ((|a| / (p - 1) + (p + 1) * C_J) / τ) := by ring
    rw [hcoef_eq, add_mul] at hm2
    linarith only [h1, hm2]
  have h_exp_c : (p + 1) * C_sub * Mρ * Real.exp (-τ) ≤ (p + 1) * C_sub * Mρ := by
    have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
    exact mul_le_of_le_one_right (by positivity) hexp_le1
  have h_w2_part : α_min / 4 * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
      α_min / 4 * ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (∫ y, (w τ y) ^ 2 * gaussianWeight y)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgw2τ_nn) (by positivity)
  have h_pw_step : (α_min / 2) * ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (∫ y, (w τ y) ^ 2 * gaussianWeight y)) ≤
      ((p + 1) * E₀ + (p + 1) * C_sub * Mρ + (p + 1) * C_sub * C₀ * (E₀ + C₀ * Mρ) +
        D_yng / 2) * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
    have hD_nn : 0 ≤ D_yng / 2 := by rw [hD_def]; positivity
    have hD_pos_mul : D_yng / 2 * (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤
        D_yng / 2 * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
      linarith only [hD_nn]
    have hC_nn : 0 ≤ ((p + 1) * E₀ + (p + 1) * C_sub * Mρ +
        (p + 1) * C_sub * C₀ * (E₀ + C₀ * Mρ)) := by
      have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
      positivity
    have hC_mul := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (a := (1 : ℝ)) hdt2τ_nn) hC_nn
    have ha_neg_eq : -(a / ((p - 1) * τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y)) =
        -a / ((p - 1) * τ) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by ring
    linarith only [hpos_id, hpos_rem, hrem_plug, hE_plug, ha_plug, ha_neg_eq, hcs_wdt, h_lhs_low,
      h_rhs_tau, h_exp_c, h_w2_part, hD_pos_mul, hC_mul]
  have hpw_main : (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
      C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
    have hα2' : 0 < α_min / 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right h_pw_step hα2'.le
    rw [mul_comm (α_min / 2), mul_div_cancel_right₀ _ hα2'.ne'] at hdiv
    rw [hC_pw_def, div_mul_eq_mul_div]; exact hdiv
  have hnl_main : τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
      C₀ * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) *
        (C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
        E₀ + C₀ * Mρ) := by
    have hcoef_le : 1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
          C_J * (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
        (1 / 2 + 1 / (2 * (p - 1)) + C_J) *
          ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
            (∫ y, (w τ y) ^ 2 * gaussianWeight y)) := by
      have h1 : 0 ≤ (1 / (2 * (p - 1)) + C_J) * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) := by
        positivity
      have h2 : 0 ≤ 1 / 2 * (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by positivity
      linarith only [h1, h2]
    have hpw_m := mul_le_mul_of_nonneg_left hpw_main
      (by positivity : 0 ≤ 1 / 2 + 1 / (2 * (p - 1)) + C_J)
    have hcomb : 1 / 2 * (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
          1 / (2 * (p - 1)) * (∫ y, (w τ y) ^ 2 * gaussianWeight y) +
          (-naturalEnergy p a τ (w τ)) + C₀ * Mρ ≤
        (1 / 2 + 1 / (2 * (p - 1)) + C_J) *
          (C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
          E₀ + C₀ * Mρ := by linarith only [hE_neg', hcoef_le, hpw_m]
    exact hnl_tau_bd.trans (mul_le_mul_of_nonneg_left hcomb hC₀.le)
  exact ⟨hpw_main, hnl_main⟩

/-- Reusable Section 3.3 corollary engine (`\label{4dec1}`): uniform unit-slab $L^2$-dissipation of
$\partial_s w$ together with a perturbed energy bound $|E(w, s) + c_J(s) \int w^2 \rho| \le E_0$
where $|c_J(s)| \le C_J / s$ yields `HasGlobalSimilarityBounds` at rate $\gamma = 0$ and the full
structural inequalities. -/
theorem exists_globalSimilarityBounds_of_derivSq_dissipation {N : ℕ} {p a T S₀ E₀ C_J : ℝ}
    (hp : 1 < p) {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsSemilinearHeatBlowUpSol N p a T u)
    (hS₀ : 1 ≤ S₀) (hE₀ : 0 < E₀) (hCJ_nn : 0 ≤ C_J)
    {c_J : ℝ → ℝ} (hcJ : ∀ {s : ℝ}, S₀ ≤ s → |c_J s| ≤ C_J / s)
    (h_dissip : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
      max (1 - Real.log T) S₀ ≤ s →
      let w := similarityTransform p a T x₀ u
      |naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y)| ≤ E₀ ∧
      ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤ E₀) :
    ∃ (S₁ C K : ℝ), S₀ ≤ S₁ ∧ 1 ≤ S₁ ∧ 0 < C ∧ 0 < K ∧
      HasGlobalSimilarityBounds N p a T 0 S₁ K u ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
        max (1 - Real.log T) S₁ ≤ s →
        let w := similarityTransform p a T x₀ u
        s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) ≤
          C * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) + K ∧
        ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
          C * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) + K ∧
        ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
          C * Real.sqrt (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) + K := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith only [hp]
  obtain ⟨C₀, hC₀, hpot_eq⟩ := exists_scaled_potential_equiv_bounds hp a
  obtain ⟨C_sub, hC_sub, hsub_bd⟩ := exists_scaled_potential_sub_main_bound hp a
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  have hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ := le_max_right 1 _
  let α_min : ℝ := min ((p - 1) / 2) (1 / 2 : ℝ)
  have hα_pos : 0 < α_min := by dsimp only [α_min]; positivity
  let coef_tau : ℝ := (p + 1) * C_sub * C₀ * (1 / 2 + 1 / (2 * (p - 1)) + C_J) +
    |a| / (p - 1) + (p + 1) * C_J
  let S₁ : ℝ := max S₀ (max (4 * coef_tau / α_min) 1)
  have hS₀_S₁ : S₀ ≤ S₁ := le_max_left _ _
  have hS₁_ge1 : 1 ≤ S₁ := hS₀.trans hS₀_S₁
  have hS₁_T : ∀ {s : ℝ}, max (1 - Real.log T) S₁ ≤ s → max (1 - Real.log T) S₀ ≤ s :=
    fun {s} hs ↦ (max_le_max_left _ hS₀_S₁).trans hs
  let D_yng : ℝ := 2 / α_min
  let C_pw : ℝ := ((p + 1) * E₀ + (p + 1) * C_sub * Mρ +
    (p + 1) * C_sub * C₀ * (E₀ + C₀ * Mρ) + D_yng / 2) / (α_min / 2)
  have hC_pw_pos : 0 < C_pw := by dsimp only [C_pw, D_yng]; positivity
  have hpw_bd : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {τ : ℝ},
      max (1 - Real.log T) S₁ ≤ τ →
      let w := similarityTransform p a T x₀ u
      (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤
        C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ∧
      τ ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        C₀ * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) *
          (C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
          E₀ + C₀ * Mρ) := fun x₀ {τ} hτ ↦
    derivSq_pointwise_bound hp hpm hp1 hC₀ hC_sub hE₀ hCJ_nn hMρ_bd hα_pos (min_le_left _ _)
      (min_le_right _ _) rfl hS₀_S₁ hS₁_ge1 ((le_max_left _ _).trans (le_max_right _ _))
      rfl hpot_eq hsub_bd hu hcJ (fun x₀ {s} hs ↦ (h_dissip x₀ hs).1) x₀ hτ
  let K₀ : ℝ := max E₀ (max (C_pw * (1 + E₀))
    ((2 : ℝ) ^ |a| * (C₀ * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) * (C_pw * (1 + E₀)) +
      E₀ + C₀ * Mρ))))
  have hK₀_pos : 0 < K₀ := lt_max_of_lt_left hE₀
  have hcJ_S₁ : ∀ {s : ℝ}, S₁ ≤ s → |c_J s| ≤ C_J := fun {s} hs ↦
    (hcJ (hS₀_S₁.trans hs)).trans (div_le_self hCJ_nn (hS₁_ge1.trans hs))
  have hdiss_S₁ : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
      max (1 - Real.log T) S₁ ≤ s →
      let w := similarityTransform p a T x₀ u
      |naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y)| ≤
        K₀ * s ^ (0 : ℝ) ∧
      ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤
        K₀ * s ^ (0 : ℝ) ∧
      ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤ K₀ * s ^ (0 : ℝ) ∧
      ∫ τ in Icc s (s + 1), (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ (0 : ℝ) ∧
      s ^ (-a) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        K₀ * s ^ (0 : ℝ) := by
    intro x₀ s hs w
    have hsS₁ : S₁ ≤ s := (le_max_right _ _).trans hs
    have hs1 : 1 ≤ s := hS₁_ge1.trans hsS₁
    have hs0 : 0 < s := by linarith only [hs1]
    have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₁, hs]
    have hs_le : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
    rw [Real.rpow_zero, mul_one]
    obtain ⟨hE_s, hdt_s⟩ := h_dissip x₀ (hS₁_T hs)
    have hca := continuousOn_integral_grad_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
    have hcb := continuousOn_integral_deriv_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
    have hcc := continuousOn_integral_w_sq_gaussianWeight hp x₀ hu hs0 hsT hs_le
    have hcnl :=
      continuousOn_integral_scaled_log_nonlinearity_gaussianWeight hp x₀ hu hs0 hsT hs_le
    have hE₀_K₀ : E₀ ≤ K₀ := le_max_left _ _
    have hpw_int : ∫ τ in Icc s (s + 1),
          ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + (∫ y, (w τ y) ^ 2 * gaussianWeight y)) ≤
        C_pw * (1 + E₀) := by
      let u1 : ℝ → ℝ := fun τ ↦ C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)
      have hu1_c : ContinuousOn u1 (Icc s (s + 1)) :=
        continuousOn_const.mul (continuousOn_const.add hcb)
      have hmono := setIntegral_mono_on
        ((hca.add hcc).integrableOn_Icc (μ := volume))
        (hu1_c.integrableOn_Icc (μ := volume))
        measurableSet_Icc fun τ hτ ↦ (hpw_bd x₀ (hs.trans hτ.1)).1
      dsimp only [u1] at hmono
      have hc_1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc s (s + 1)) volume :=
        (continuousOn_const : ContinuousOn _ (Icc s (s + 1))).integrableOn_Icc
      have hadd_1 : ∫ τ in Icc s (s + 1),
          ((1 : ℝ) + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) =
          1 + ∫ τ in Icc s (s + 1), ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y := by
        rw [integral_add hc_1 hcb.integrableOn_Icc,
          setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      rw [integral_const_mul, hadd_1] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith only [hdt_s]) hC_pw_pos.le)
    have hgw_nn : ∀ τ ∈ Icc s (s + 1), 0 ≤ ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y := fun τ _ ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hw2_nn : ∀ τ ∈ Icc s (s + 1), 0 ≤ ∫ y, (w τ y) ^ 2 * gaussianWeight y := fun τ _ ↦
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have h_add_pw : ∫ τ in Icc s (s + 1),
          ((∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) + (∫ y, (w τ y) ^ 2 * gaussianWeight y)) =
        (∫ τ in Icc s (s + 1), ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) +
        (∫ τ in Icc s (s + 1), ∫ y, (w τ y) ^ 2 * gaussianWeight y) :=
      integral_add hca.integrableOn_Icc hcc.integrableOn_Icc
    have hgw_nn_int : 0 ≤ ∫ τ in Icc s (s + 1), ∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y :=
      setIntegral_nonneg measurableSet_Icc hgw_nn
    have hw2_nn_int : 0 ≤ ∫ τ in Icc s (s + 1), ∫ y, (w τ y) ^ 2 * gaussianWeight y :=
      setIntegral_nonneg measurableSet_Icc hw2_nn
    have hCpw_K₀ : C_pw * (1 + E₀) ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hnl_K₀ : (2 : ℝ) ^ |a| * (C₀ * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) *
        (C_pw * (1 + E₀)) + E₀ + C₀ * Mρ)) ≤ K₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hnl_mono : s ^ (-a) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        K₀ := by
      let B_nl : ℝ := (2 : ℝ) ^ |a| * C₀
      have hB_nl_nn : 0 ≤ B_nl := by dsimp only [B_nl]; positivity
      have hpt : ∀ τ ∈ Icc s (s + 1),
          s ^ (-a) * (∫ y, |w τ y| ^ (p + 1) *
              (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
            B_nl * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) *
              (C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
              (E₀ + C₀ * Mρ)) := fun τ hτ ↦ by
        have hr := rpow_neg_ge_of_Icc_one'' hs1 hτ (r := a)
        have h_sa : s ^ (-a) ≤ (2 : ℝ) ^ |a| * τ ^ (-a) :=
          calc s ^ (-a)
              = (2 : ℝ) ^ |a| * ((2 : ℝ) ^ (-|a|) * s ^ (-a)) := by
                rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
            _ ≤ (2 : ℝ) ^ |a| * τ ^ (-a) := mul_le_mul_of_nonneg_left hr (by positivity)
        have hnl_nn : 0 ≤ ∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y :=
          integral_nonneg fun y ↦ by
            have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
              rw [← mul_pow]; exact (log_two_add_sq_pos'''' _).le
            have := gaussianWeight_pos y; positivity
        have hpw2 := (hpw_bd x₀ (hs.trans hτ.1)).2
        have hstep1 := mul_le_mul_of_nonneg_right h_sa hnl_nn
        have hstep2 := mul_le_mul_of_nonneg_left hpw2 (by positivity : 0 ≤ (2 : ℝ) ^ |a|)
        dsimp only [B_nl]
        linarith only [hstep1, hstep2]
      let g_dt : ℝ → ℝ := fun τ ↦
        (1 / 2 + 1 / (2 * (p - 1)) + C_J) *
          (C_pw * (1 + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y))
      let g_rhs : ℝ → ℝ := fun τ ↦ B_nl * (g_dt τ + (E₀ + C₀ * Mρ))
      have hg_dt_c : ContinuousOn g_dt (Icc s (s + 1)) :=
        continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add hcb))
      have hg_rhs_c : ContinuousOn g_rhs (Icc s (s + 1)) :=
        continuousOn_const.mul (hg_dt_c.add continuousOn_const)
      have hint_mono := setIntegral_mono_on
        ((hcnl.const_mul (s ^ (-a))).integrableOn_Icc (μ := volume))
        (hg_rhs_c.integrableOn_Icc (μ := volume)) measurableSet_Icc fun τ hτ ↦ by
          have h := hpt τ hτ
          dsimp only [g_rhs, g_dt]
          exact h
      have hc_E0 : IntegrableOn (fun _ : ℝ ↦ E₀ + C₀ * Mρ) (Icc s (s + 1)) volume :=
        (continuousOn_const : ContinuousOn _ (Icc s (s + 1))).integrableOn_Icc
      have hc_1' : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc s (s + 1)) volume :=
        (continuousOn_const : ContinuousOn _ (Icc s (s + 1))).integrableOn_Icc
      have hadd_g : ∫ τ in Icc s (s + 1), (g_dt τ + (E₀ + C₀ * Mρ)) =
          (∫ τ in Icc s (s + 1), g_dt τ) + (E₀ + C₀ * Mρ) := by
        rw [integral_add hg_dt_c.integrableOn_Icc hc_E0,
          setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      have hadd_dt : ∫ τ in Icc s (s + 1),
          ((1 : ℝ) + ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) =
          1 + ∫ τ in Icc s (s + 1), ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y := by
        rw [integral_add hc_1' hcb.integrableOn_Icc,
          setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
          ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      dsimp only [g_rhs, g_dt] at hint_mono
      rw [integral_const_mul, integral_const_mul, hadd_g, integral_const_mul,
        integral_const_mul, hadd_dt] at hint_mono
      have hMρ_nn : 0 ≤ Mρ := integral_gaussianWeight_pos.le.trans hMρ_bd
      have h_fin : B_nl * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) *
          (C_pw * (1 + ∫ τ in Icc s (s + 1),
            ∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
          (E₀ + C₀ * Mρ)) ≤
          (2 : ℝ) ^ |a| * (C₀ * ((1 / 2 + 1 / (2 * (p - 1)) + C_J) *
            (C_pw * (1 + E₀)) + E₀ + C₀ * Mρ)) := by
        have hm1 := mul_le_mul_of_nonneg_left hdt_s (by positivity : 0 ≤
          B_nl * (1 / 2 + 1 / (2 * (p - 1)) + C_J) * C_pw)
        dsimp only [B_nl] at hm1 ⊢
        linarith only [hm1]
      exact (hint_mono.trans h_fin).trans hnl_K₀
    exact ⟨hE_s.trans hE₀_K₀, hdt_s.trans hE₀_K₀,
      by linarith only [h_add_pw, hpw_int, hCpw_K₀, hw2_nn_int],
      by linarith only [h_add_pw, hpw_int, hCpw_K₀, hgw_nn_int], hnl_mono⟩
  obtain ⟨C, K, hC_pos, hK_pos, hgb, hstr⟩ := exists_globalSimilarityBounds_of_dissipation hp hu
    le_rfl hS₁_ge1 hK₀_pos hCJ_nn hcJ_S₁ hdiss_S₁
  refine ⟨S₁, C, K, hS₀_S₁, hS₁_ge1, hC_pos, hK_pos, hgb, fun x₀ {s} hs ↦ ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := hstr x₀ hs
  simp only [Real.rpow_zero, mul_one, zero_div] at hs1 hs2 hs3
  exact ⟨hs1, hs2, hs3⟩

/-- Corollary 3 (`\label{19dec3}`): global similarity energy and unit-slab dissipation bounds at
rate $s^{b+1}$ ($b = m_0(p + 3)/2$), together with `-1 ≤ N_{m₀}(w(s), s) ≤ K` (`\eqref{2018N0}`)
and `|H_{m₀}(w(s), s)| ≤ K * s ^ b` (`\eqref{18jan1bis}`), for any subcritical blow-up solution
`u`. -/
theorem exists_global_similarity_energy_bounds {N : ℕ} {p a : ℝ} (hp : 1 < p) :
    ∃ m₀ > (1 : ℝ), ∃ A₀ > (0 : ℝ), ∃ S₀ ≥ (1 : ℝ),
      let b := m₀ * (p + 3) / 2
      ∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
        IsSemilinearHeatBlowUpSol N p a T u →
        ∃ C > (0 : ℝ), ∃ K > (0 : ℝ),
          HasGlobalSimilarityBounds N p a T (b + 1) S₀ K u ∧
          ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
            max (1 - Real.log T) S₀ ≤ s →
            let w := similarityTransform p a T x₀ u
            (-1 ≤ dampedFunctional p a m₀ A₀ s (w s) ∧
              dampedFunctional p a m₀ A₀ s (w s) ≤ K) ∧
            |perturbedEnergy p a m₀ s (w s)| ≤ K * s ^ b ∧
            s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) ≤
              C * (∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y) + K * s ^ (b + 1) ∧
            ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
              C * s ^ (-a) * (∫ y, |w s y| ^ (p + 1) *
                (Real.log (2 + (scalingPhi p a s) ^ 2 * (w s y) ^ 2)) ^ a * gaussianWeight y) +
                K * s ^ (b + 1) ∧
            ∫ y, ‖∇ (w s) y‖ ^ 2 * gaussianWeight y ≤
              C * s ^ ((b + 1) / 2) *
                Real.sqrt (∫ y, (deriv (fun τ ↦ w τ y) s) ^ 2 * gaussianWeight y) +
                K * s ^ (b + 1) := by
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨m₀, hm₀, A₀, hA₀, S₁, hS₁, lam₁, hlam₁, S₂, hS₂, hlyap⟩ :=
    exists_dampedFunctional_lyapunov (N := N) hp (a := a)
  let b : ℝ := m₀ * (p + 3) / 2
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hS₂_ge1 : 1 ≤ S₂ := hS₁.trans hS₂
  refine ⟨m₀, hm₀, A₀, hA₀, S₂, hS₂_ge1, fun {T u} hu ↦ ?_⟩
  let s₀ : ℝ := max (1 - Real.log T) S₂
  have hs₀_ge1 : 1 ≤ s₀ := hS₂_ge1.trans (le_max_right _ _)
  have hs₀_pos : 0 < s₀ := by linarith
  have hs₀_T : -Real.log T < s₀ := by linarith [le_max_left (1 - Real.log T) S₂]
  have hs₀_S₂ : S₂ ≤ s₀ := le_max_right _ _
  obtain ⟨B₀, hB₀, hsub₀⟩ := exists_subslab_bounds_similarityTransform hp hu hs₀_pos hs₀_T le_rfl
  let Mρ : ℝ := max 1 (∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y)
  have hMρ_pos : 0 < Mρ := by dsimp only [Mρ]; positivity
  have hMρ_bd : ∫ y : EuclideanSpace ℝ (Fin N), gaussianWeight y ≤ Mρ := le_max_right 1 _
  let U₀ : ℝ := |scalingPhi p a s₀| * B₀
  obtain ⟨MF₀, hMF₀⟩ := (isCompact_Icc (a := -U₀) (b := U₀)).exists_bound_of_continuousOn
    (continuous_potential hp a).continuousOn
  let W₀ : ℝ := Real.exp (-(p + 1) * s₀ / (p - 1)) * s₀ ^ (2 * a / (p - 1))
  let E₀_bound : ℝ := (1 / 2 * B₀ ^ 2 + 1 / (2 * (p - 1)) * B₀ ^ 2 + W₀ * max 1 MF₀ +
    m₀ / (2 * s₀) * B₀ ^ 2) * Mρ
  let N₀_bound : ℝ := max 1 (s₀ ^ (-b) * E₀_bound + A₀)
  have hN₀_pos : 0 < N₀_bound := by dsimp only [N₀_bound]; positivity
  have hN₀_le : ∀ x₀ : EuclideanSpace ℝ (Fin N),
      dampedFunctional p a m₀ A₀ s₀ (similarityTransform p a T x₀ u s₀) ≤ N₀_bound := fun x₀ ↦ by
    let w := similarityTransform p a T x₀ u
    obtain ⟨hB_pt, _, _, _, _⟩ := hsub₀ x₀
    have hE₀_bd : |perturbedEnergy p a m₀ s₀ (w s₀)| ≤ E₀_bound := by
      have hint_F := integrable_potential_gaussianWeight hp x₀ hu hs₀_pos hs₀_T
      have hint_gw := integrable_grad_w_sq_gaussianWeight hp x₀ hu hs₀_pos hs₀_T
      have hint_w2 := integrable_w_sq_gaussianWeight hp x₀ hu hs₀_pos hs₀_T
      let e1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 1 / 2 * (‖∇ (w s₀) y‖ ^ 2 * gaussianWeight y)
      let e2 : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun y ↦ 1 / (2 * (p - 1)) * ((w s₀ y) ^ 2 * gaussianWeight y)
      let e3 : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun y ↦ W₀ * (potential p a (scalingPhi p a s₀ * w s₀ y) * gaussianWeight y)
      let e4 : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun y ↦ m₀ / (2 * s₀) * ((w s₀ y) ^ 2 * gaussianWeight y)
      have he1 : Integrable e1 := hint_gw.const_mul _
      have he2 : Integrable e2 := hint_w2.const_mul _
      have he3 : Integrable e3 := hint_F.const_mul _
      have he4 : Integrable e4 := hint_w2.const_mul _
      have he12 : Integrable (fun y ↦ e1 y + e2 y) := he1.add he2
      have he123 : Integrable (fun y ↦ e1 y + e2 y - e3 y) := he12.sub he3
      have hint_H : Integrable (fun y ↦
          ((1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
              W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) -
            m₀ / (2 * s₀) * (w s₀ y) ^ 2) * gaussianWeight y) :=
        (he123.sub he4).congr (ae_of_all _ fun y ↦ by
          dsimp only [Pi.sub_apply, e1, e2, e3, e4]; simp only [sub_mul, add_mul, mul_assoc])
      have hH_eq : perturbedEnergy p a m₀ s₀ (w s₀) =
          ∫ y, ((1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
              W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) -
            m₀ / (2 * s₀) * (w s₀ y) ^ 2) * gaussianWeight y := by
        have hsub4 : ∫ y, (e1 y + e2 y - e3 y - e4 y) =
            (∫ y, (e1 y + e2 y - e3 y)) - ∫ y, e4 y := integral_sub he123 he4
        have hsub3 : ∫ y, (e1 y + e2 y - e3 y) = (∫ y, (e1 y + e2 y)) - ∫ y, e3 y :=
          integral_sub he12 he3
        have hadd12 : ∫ y, (e1 y + e2 y) = (∫ y, e1 y) + ∫ y, e2 y := integral_add he1 he2
        have heq_f : ∀ y, ((1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
              W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) -
            m₀ / (2 * s₀) * (w s₀ y) ^ 2) * gaussianWeight y =
            e1 y + e2 y - e3 y - e4 y := fun y ↦ by dsimp only [e1, e2, e3, e4]; ring
        have heq_E : ∀ y, (1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
              Real.exp (-(p + 1) * s₀ / (p - 1)) * s₀ ^ (2 * a / (p - 1)) *
                potential p a (scalingPhi p a s₀ * w s₀ y)) * gaussianWeight y =
            e1 y + e2 y - e3 y := fun y ↦ by dsimp only [e1, e2, e3, W₀]; ring
        rw [perturbedEnergy_def, naturalEnergy_def, quadraticFunctional_def]
        rw [integral_congr_ae (ae_of_all _ heq_E), integral_congr_ae (ae_of_all _ heq_f),
          hsub4, hsub3, hadd12]
        dsimp only [e1, e2, e3, e4]
        rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        ring
      rw [hH_eq]
      refine (abs_integral_le_integral_abs).trans ?_
      have hint_bd : ∫ y, |((1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
              W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) -
            m₀ / (2 * s₀) * (w s₀ y) ^ 2) * gaussianWeight y| ≤
          ∫ y : EuclideanSpace ℝ (Fin N), (1 / 2 * B₀ ^ 2 + 1 / (2 * (p - 1)) * B₀ ^ 2 +
            W₀ * max 1 MF₀ + m₀ / (2 * s₀) * B₀ ^ 2) * gaussianWeight y := by
        refine integral_mono hint_H.abs ((integrable_gaussianWeight (N := N)).const_mul _)
          fun y ↦ ?_
        rw [abs_mul, abs_of_pos (gaussianWeight_pos y)]
        have hw0 := (hB_pt s₀ ⟨le_rfl, le_rfl⟩ y).1
        have hgw0 := (hB_pt s₀ ⟨le_rfl, le_rfl⟩ y).2.1
        have hw_sq : (w s₀ y) ^ 2 ≤ B₀ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0 2
        have hgw_sq : ‖∇ (w s₀) y‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgw0 2
        have hF_bd : |potential p a (scalingPhi p a s₀ * w s₀ y)| ≤ max 1 MF₀ := by
          have hmem : scalingPhi p a s₀ * w s₀ y ∈ Icc (-U₀) U₀ := abs_le.mp (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw0 (abs_nonneg _))
          exact (Real.norm_eq_abs _ ▸ hMF₀ _ hmem).trans (le_max_right _ _)
        have hW0_nn : 0 ≤ W₀ := by dsimp only [W₀]; positivity
        have hm0_nn : 0 ≤ m₀ / (2 * s₀) := by positivity
        have htri : |(1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
              W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) -
            m₀ / (2 * s₀) * (w s₀ y) ^ 2| ≤
            1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 +
              W₀ * |potential p a (scalingPhi p a s₀ * w s₀ y)| + m₀ / (2 * s₀) * (w s₀ y) ^ 2 := by
          have h1 := abs_sub (1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2)
            (W₀ * potential p a (scalingPhi p a s₀ * w s₀ y))
          have h2 := abs_sub (1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 -
            W₀ * potential p a (scalingPhi p a s₀ * w s₀ y)) (m₀ / (2 * s₀) * (w s₀ y) ^ 2)
          have hnn1 : 0 ≤ 1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 := by
            positivity
          have hnn2 : 0 ≤ m₀ / (2 * s₀) * (w s₀ y) ^ 2 := by positivity
          rw [abs_of_nonneg hnn1, abs_mul, abs_of_nonneg hW0_nn] at h1
          rw [abs_of_nonneg hnn2] at h2
          linarith only [h1, h2]
        have h_all : 1 / 2 * ‖∇ (w s₀) y‖ ^ 2 + 1 / (2 * (p - 1)) * (w s₀ y) ^ 2 +
              W₀ * |potential p a (scalingPhi p a s₀ * w s₀ y)| + m₀ / (2 * s₀) * (w s₀ y) ^ 2 ≤
            1 / 2 * B₀ ^ 2 + 1 / (2 * (p - 1)) * B₀ ^ 2 + W₀ * max 1 MF₀ +
              m₀ / (2 * s₀) * B₀ ^ 2 := by
          have hW_F := mul_le_mul_of_nonneg_left hF_bd hW0_nn
          have h1 := mul_le_mul_of_nonneg_left hgw_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h2 := mul_le_mul_of_nonneg_left hw_sq (by positivity : 0 ≤ 1 / (2 * (p - 1)))
          have h3 := mul_le_mul_of_nonneg_left hw_sq hm0_nn
          linarith only [hW_F, h1, h2, h3]
        exact mul_le_mul_of_nonneg_right (htri.trans h_all) (gaussianWeight_pos y).le
      rw [integral_const_mul] at hint_bd
      exact hint_bd.trans (mul_le_mul_of_nonneg_left hMρ_bd (by positivity))
    rw [dampedFunctional_def]
    have h_abs1 : |s₀ ^ (-b) * perturbedEnergy p a m₀ s₀ (w s₀)| ≤ s₀ ^ (-b) * E₀_bound := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs₀_pos.le _)]
      exact mul_le_mul_of_nonneg_left hE₀_bd (Real.rpow_nonneg hs₀_pos.le _)
    have hexp1 : Real.exp (-s₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs₀_pos])
    have h_fin : s₀ ^ (-b) * perturbedEnergy p a m₀ s₀ (w s₀) + A₀ * Real.exp (-s₀) ≤
        s₀ ^ (-b) * E₀_bound + A₀ := by
      nlinarith only [(le_abs_self _).trans h_abs1, mul_le_of_le_one_right hA₀.le hexp1]
    exact h_fin.trans (le_max_right _ _)
  let K₀ : ℝ := max (N₀_bound + A₀ + 1) ((N₀_bound + 1) / lam₁)
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  let c_J : ℝ → ℝ := fun τ ↦ -(m₀ / (2 * τ))
  have hcJ_nn : 0 ≤ m₀ / 2 := by positivity
  have hcJ : ∀ {s : ℝ}, S₂ ≤ s → |c_J s| ≤ m₀ / 2 := fun {s} hs ↦ by
    have hs1 : 1 ≤ s := hS₂_ge1.trans hs
    dsimp only [c_J]
    rw [abs_neg, abs_of_pos (by positivity)]
    rw [show m₀ / (2 * s) = (m₀ / 2) / s by ring]
    exact div_le_self hcJ_nn hs1
  have hNH : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
      max (1 - Real.log T) S₂ ≤ s →
      let w := similarityTransform p a T x₀ u
      (-1 ≤ dampedFunctional p a m₀ A₀ s (w s) ∧
        dampedFunctional p a m₀ A₀ s (w s) ≤ N₀_bound) ∧
      |perturbedEnergy p a m₀ s (w s)| ≤ (N₀_bound + A₀ + 1) * s ^ b := by
    intro x₀ s hs w
    have hs1 : 1 ≤ s := hS₂_ge1.trans ((le_max_right _ _).trans hs)
    have hs0 : 0 < s := by linarith only [hs1]
    have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₂, hs]
    obtain ⟨h_slab, h_low⟩ := hlyap hu x₀
    have hN_dec : dampedFunctional p a m₀ A₀ s (w s) ≤
        dampedFunctional p a m₀ A₀ s₀ (w s₀) := by
      have hs₀_s : s₀ ≤ s := hs
      have hmono : ∀ r ∈ Icc s₀ s,
          HasDerivAt (fun τ ↦ -dampedFunctional p a m₀ A₀ τ (w τ))
            (-deriv (fun τ ↦ dampedFunctional p a m₀ A₀ τ (w τ)) r) r := fun r hr ↦
        ((h_slab (hS₂.trans (hs₀_S₂.trans hr.1)) (hs₀_T.trans_le hr.1)).1.hasDerivAt).neg
      have hcont : ContinuousOn (fun τ ↦ -dampedFunctional p a m₀ A₀ τ (w τ)) (Icc s₀ s) :=
        fun r hr ↦ (hmono r hr).continuousAt.continuousWithinAt
      have hdiff := monotoneOn_of_deriv_nonneg (convex_Icc s₀ s) hcont
        (fun r hr ↦ (hmono r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          have hd := (hmono r (interior_subset hr)).deriv
          rw [hd]
          linarith only [(h_slab (hS₂.trans (hs₀_S₂.trans (interior_subset hr).1))
            (hs₀_T.trans_le (interior_subset hr).1)).2.1])
      have := hdiff ⟨le_rfl, hs₀_s⟩ ⟨hs₀_s, le_rfl⟩ hs₀_s
      linarith only [this]
    have hN_s : dampedFunctional p a m₀ A₀ s (w s) ≤ N₀_bound := hN_dec.trans (hN₀_le x₀)
    have hN_low_s : -1 ≤ dampedFunctional p a m₀ A₀ s (w s) :=
      h_low ((le_max_right _ _).trans hs) hsT
    have hH_abs : |perturbedEnergy p a m₀ s (w s)| ≤ (N₀_bound + A₀ + 1) * s ^ b := by
      have hN₀_ge1 : (1 : ℝ) ≤ N₀_bound := le_max_left _ _
      have hN_abs : |dampedFunctional p a m₀ A₀ s (w s)| ≤ N₀_bound :=
        abs_le.mpr ⟨by linarith only [hN_low_s, hN₀_ge1], hN_s⟩
      have hA_exp : A₀ * Real.exp (-s) ≤ A₀ := mul_le_of_le_one_right hA₀.le
        (Real.exp_le_one_iff.mpr (by linarith only [hs0]))
      have hsb_inv : |s ^ (-b) * perturbedEnergy p a m₀ s (w s)| ≤ N₀_bound + A₀ := by
        rw [dampedFunctional_def] at hN_abs
        have hexp_nn : 0 ≤ A₀ * Real.exp (-s) := by positivity
        refine abs_le.mpr ⟨?_, ?_⟩ <;>
          linarith only [(abs_le.mp hN_abs).1, (abs_le.mp hN_abs).2, hexp_nn, hA_exp]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le (-b))] at hsb_inv
      have hmul := mul_le_mul_of_nonneg_left hsb_inv (Real.rpow_nonneg hs0.le b)
      rw [← mul_assoc, ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero, one_mul,
        mul_comm (s ^ b)] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg hs0.le b))
    exact ⟨⟨hN_low_s, hN_s⟩, hH_abs⟩
  have hdiss : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {s : ℝ},
      max (1 - Real.log T) S₂ ≤ s →
      let w := similarityTransform p a T x₀ u
      |naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y)| ≤
        K₀ * s ^ (b + 1) ∧
      ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤
        K₀ * s ^ (b + 1) ∧
      ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤ K₀ * s ^ (b + 1) ∧
      ∫ τ in Icc s (s + 1), (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ (b + 1) ∧
      s ^ (-a) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        K₀ * s ^ (b + 1) := by
    intro x₀ s hs w
    have hs1 : 1 ≤ s := hS₂_ge1.trans ((le_max_right _ _).trans hs)
    have hs0 : 0 < s := by linarith only [hs1]
    have hsT : -Real.log T < s := by linarith only [le_max_left (1 - Real.log T) S₂, hs]
    obtain ⟨h_slab, h_low⟩ := hlyap hu x₀
    obtain ⟨⟨_, hN_s⟩, hH_abs⟩ := hNH x₀ hs
    have hN_s1 : -1 ≤ dampedFunctional p a m₀ A₀ (s + 1) (w (s + 1)) :=
      h_low ((le_max_right _ _).trans hs |>.trans (by linarith)) (by linarith)
    have h_diff_bd : dampedFunctional p a m₀ A₀ s (w s) -
        dampedFunctional p a m₀ A₀ (s + 1) (w (s + 1)) ≤ N₀_bound + 1 := by linarith
    obtain ⟨_, _, hslab_le⟩ := h_slab (hS₂.trans ((le_max_right _ _).trans hs)) hsT
    have h_sum_dissip :
        (lam₁ / s ^ b) * (∫ τ in Icc s (s + 1),
          (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) +
        (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
          (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)) +
        (lam₁ / s ^ (a + b + 1)) * (∫ τ in Icc s (s + 1),
          (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) +
        (lam₁ / s ^ (b + 1)) * (∫ τ in Icc s (s + 1),
          (∫ y, (w τ y) ^ 2 * gaussianWeight y)) ≤ N₀_bound + 1 :=
      by linarith only [hslab_le, h_diff_bd]
    have hi1 : 0 ≤ ∫ τ in Icc s (s + 1),
        (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) :=
      setIntegral_nonneg measurableSet_Icc fun τ _ ↦
        integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hi2 : 0 ≤ ∫ τ in Icc s (s + 1),
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) :=
      setIntegral_nonneg measurableSet_Icc fun τ _ ↦
        integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have hi3 : 0 ≤ ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) :=
      setIntegral_nonneg measurableSet_Icc fun τ _ ↦ integral_nonneg fun y ↦ by
        have : 0 ≤ Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2) := by
          rw [← mul_pow]; exact (log_two_add_sq_pos'''' _).le
        have := gaussianWeight_pos y; positivity
    have hi4 : 0 ≤ ∫ τ in Icc s (s + 1), (∫ y, (w τ y) ^ 2 * gaussianWeight y) :=
      setIntegral_nonneg measurableSet_Icc fun τ _ ↦
        integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (gaussianWeight_pos y).le
    have ht1_nn : 0 ≤ (lam₁ / s ^ b) * ∫ τ in Icc s (s + 1),
        (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) :=
      mul_nonneg (by positivity) hi1
    have ht2_nn : 0 ≤ (lam₁ / s ^ (b + 1)) * ∫ τ in Icc s (s + 1),
        (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) :=
      mul_nonneg (by positivity) hi2
    have ht3_nn : 0 ≤ (lam₁ / s ^ (a + b + 1)) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
        (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) :=
      mul_nonneg (by positivity) hi3
    have ht4_nn : 0 ≤ (lam₁ / s ^ (b + 1)) * ∫ τ in Icc s (s + 1),
        (∫ y, (w τ y) ^ 2 * gaussianWeight y) :=
      mul_nonneg (by positivity) hi4
    have h_i1_le : ∫ τ in Icc s (s + 1),
          (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ (b + 1) := by
      have h1 : (lam₁ / s ^ b) * ∫ τ in Icc s (s + 1),
          (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) ≤ N₀_bound + 1 :=
        by linarith only [h_sum_dissip, ht2_nn, ht3_nn, ht4_nn]
      have hs_b_le : s ^ b ≤ s ^ (b + 1) :=
        Real.rpow_le_rpow_of_exponent_le hs1 (by linarith only)
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ lam₁ / s ^ b)
      have heq : (N₀_bound + 1) / (lam₁ / s ^ b) = (N₀_bound + 1) / lam₁ * s ^ b := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 b).ne']
      have heq_l : (lam₁ / s ^ b * ∫ τ in Icc s (s + 1),
            (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y)) / (lam₁ / s ^ b) =
          ∫ τ in Icc s (s + 1), (∫ y, (deriv (fun r ↦ w r y) τ) ^ 2 * gaussianWeight y) := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 b).ne']
      rw [heq_l, heq] at hdiv
      have hK_r : (N₀_bound + 1) / lam₁ ≤ K₀ := le_max_right _ _
      exact hdiv.trans (mul_le_mul hK_r hs_b_le (Real.rpow_nonneg hs0.le b) hK₀_pos.le)
    have h_i2_le : ∫ τ in Icc s (s + 1),
          (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤ K₀ * s ^ (b + 1) := by
      have h1 : (lam₁ / s ^ (b + 1)) * ∫ τ in Icc s (s + 1),
          (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) ≤ N₀_bound + 1 :=
        by linarith only [h_sum_dissip, ht1_nn, ht3_nn, ht4_nn]
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ lam₁ / s ^ (b + 1))
      have heq : (N₀_bound + 1) / (lam₁ / s ^ (b + 1)) = (N₀_bound + 1) / lam₁ * s ^ (b + 1) := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 (b + 1)).ne']
      have heq_l : (lam₁ / s ^ (b + 1) * ∫ τ in Icc s (s + 1),
            (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y)) / (lam₁ / s ^ (b + 1)) =
          ∫ τ in Icc s (s + 1), (∫ y, ‖∇ (w τ) y‖ ^ 2 * gaussianWeight y) := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 (b + 1)).ne']
      rw [heq_l, heq] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hs0.le (b + 1)))
    have h_i4_le : ∫ τ in Icc s (s + 1),
        (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ K₀ * s ^ (b + 1) := by
      have h1 : (lam₁ / s ^ (b + 1)) * ∫ τ in Icc s (s + 1),
          (∫ y, (w τ y) ^ 2 * gaussianWeight y) ≤ N₀_bound + 1 :=
        by linarith only [h_sum_dissip, ht1_nn, ht2_nn, ht3_nn]
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ lam₁ / s ^ (b + 1))
      have heq : (N₀_bound + 1) / (lam₁ / s ^ (b + 1)) = (N₀_bound + 1) / lam₁ * s ^ (b + 1) := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 (b + 1)).ne']
      have heq_l : (lam₁ / s ^ (b + 1) * ∫ τ in Icc s (s + 1),
            (∫ y, (w τ y) ^ 2 * gaussianWeight y)) / (lam₁ / s ^ (b + 1)) =
          ∫ τ in Icc s (s + 1), (∫ y, (w τ y) ^ 2 * gaussianWeight y) := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 (b + 1)).ne']
      rw [heq_l, heq] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hs0.le (b + 1)))
    have h_i3_le : s ^ (-a) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
        K₀ * s ^ (b + 1) := by
      have h1 : (lam₁ / s ^ (a + b + 1)) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
          (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) ≤
          N₀_bound + 1 :=
        by linarith only [h_sum_dissip, ht1_nn, ht2_nn, ht4_nn]
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ lam₁ / s ^ (a + b + 1))
      have h_pow_eq : s ^ (-a) * s ^ (a + b + 1) = s ^ (b + 1) := by
        rw [← Real.rpow_add hs0]; congr 1; ring
      have heq : (N₀_bound + 1) / (lam₁ / s ^ (a + b + 1)) =
          (N₀_bound + 1) / lam₁ * s ^ (a + b + 1) := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 (a + b + 1)).ne']
      have heq_l : (lam₁ / s ^ (a + b + 1) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)) /
            (lam₁ / s ^ (a + b + 1)) =
          ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y) := by
        field_simp [hlam₁.ne', (Real.rpow_pos_of_pos hs0 (a + b + 1)).ne']
      rw [heq_l, heq] at hdiv
      calc s ^ (-a) * ∫ τ in Icc s (s + 1), (∫ y, |w τ y| ^ (p + 1) *
            (Real.log (2 + (scalingPhi p a τ) ^ 2 * (w τ y) ^ 2)) ^ a * gaussianWeight y)
          ≤ s ^ (-a) * ((N₀_bound + 1) / lam₁ * s ^ (a + b + 1)) :=
            mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hs0.le (-a))
        _ = (N₀_bound + 1) / lam₁ * (s ^ (-a) * s ^ (a + b + 1)) := by ring
        _ = (N₀_bound + 1) / lam₁ * s ^ (b + 1) := by rw [h_pow_eq]
        _ ≤ K₀ * s ^ (b + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hs0.le (b + 1))
    have hE_c : |naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y)| ≤
        K₀ * s ^ (b + 1) := by
      have hH_eq : naturalEnergy p a s (w s) + c_J s * (∫ y, (w s y) ^ 2 * gaussianWeight y) =
          perturbedEnergy p a m₀ s (w s) := by
        rw [perturbedEnergy_def, quadraticFunctional_def]
        dsimp only [c_J]; ring
      rw [hH_eq]
      have hs_b_le : s ^ b ≤ s ^ (b + 1) :=
        Real.rpow_le_rpow_of_exponent_le hs1 (by linarith only)
      have hK_l : N₀_bound + A₀ + 1 ≤ K₀ := le_max_left _ _
      exact hH_abs.trans (mul_le_mul hK_l hs_b_le (Real.rpow_nonneg hs0.le b) hK₀_pos.le)
    exact ⟨hE_c, h_i1_le, h_i2_le, h_i4_le, h_i3_le⟩
  obtain ⟨C, K, hC_pos, hK_pos, hgb, hstr⟩ := exists_globalSimilarityBounds_of_dissipation hp hu
    (add_nonneg hb_pos.le zero_le_one) hS₂_ge1 hK₀_pos hcJ_nn hcJ hdiss
  let K' : ℝ := max K (N₀_bound + A₀ + 1)
  have hK_le : K ≤ K' := le_max_left _ _
  have hK'_pos : 0 < K' := lt_of_lt_of_le hK_pos hK_le
  have hgb' : HasGlobalSimilarityBounds N p a T (b + 1) S₂ K' u := by
    rw [hasGlobalSimilarityBounds_iff] at hgb ⊢
    refine ⟨hgb.1, hK'_pos, fun x₀ {s} hs ↦ ?_⟩
    have hs0 : 0 ≤ s := by linarith only [hS₂_ge1, le_max_right (1 - Real.log T) S₂, hs]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hgb.2.2 x₀ hs
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs0 _)),
      h2.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs0 _)),
      h3.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs0 _)),
      h4.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs0 _)),
      h5.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs0 _)),
      h6.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs0 _))⟩
  refine ⟨C, hC_pos, K', hK'_pos, hgb', fun x₀ {s} hs ↦ ?_⟩
  have hs0 : 0 ≤ s := by linarith only [hS₂_ge1, le_max_right (1 - Real.log T) S₂, hs]
  obtain ⟨⟨hN_lo, hN_hi⟩, hH_hi⟩ := hNH x₀ hs
  obtain ⟨hs1, hs2, hs3⟩ := hstr x₀ hs
  have hN₀_le_K' : N₀_bound ≤ K' :=
    (by linarith only [hA₀] : N₀_bound ≤ N₀_bound + A₀ + 1).trans (le_max_right _ _)
  have hK_pow : K * s ^ (b + 1) ≤ K' * s ^ (b + 1) :=
    mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hs0 _)
  exact ⟨⟨hN_lo, hN_hi.trans hN₀_le_K'⟩,
    hH_hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs0 b)),
    by linarith only [hs1, hK_pow], by linarith only [hs2, hK_pow], by linarith only [hs3, hK_pow]⟩

end Papers.arxiv_2102_00768

end
