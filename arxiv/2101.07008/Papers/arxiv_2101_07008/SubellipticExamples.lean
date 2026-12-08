module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_07008.HardyBessel

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Papers.arxiv_2101_07008.BaouendiGrushinRegularity

/-!
# Subelliptic Examples: Euclidean, Heisenberg, and Baouendi–Grushin

Formalization of the first three Section 2 examples from Michael Ruzhansky and Bolys Sabitbek,
*"Hardy and Rellich inequalities with Bessel pairs"* (`arXiv:2101.07008`), deriving weighted `L^2`
Hardy inequalities from `hardy_bessel` for:

* the Euclidean Laplacian on `ℝ^n` (`n ≥ 3`);
* the Heisenberg group `\mathbb{H}^1` sub-Laplacian `\mathcal{L}_{\mathbb{H}}` (Corollary 2.6),
  with explicit verification of `(A_{\mathbb{H}} x).PosSemidef`,
  `div(A_{\mathbb{H}} ∇f) = \mathcal{L}_{\mathbb{H}} f`, the kernel
  `\Psi_{\mathcal{L}_{\mathbb{H}}}(x) = (x₁^2 + x₂^2) d_{\mathbb{H}}(x)^{-2}`, and
  `\mathcal{L}_{\mathbb{H}}(d_{\mathbb{H}}^{-2}) = 0`;
* the Baouendi–Grushin operator `\mathcal{L}_{\gamma}` on `ℝ^k × ℝ^l` (Corollary 2.7),
  using the corrected `(γ + 1)`-scaled coefficient matrix and gauge (the Engel and Cartan group
  examples appear in `Papers.arxiv_2101_07008.SubellipticGroups`).

## Source correspondence

* `main.tex`, Section 2 (`sec_Hardy`), lines 400–482.

## Formalization notes

* In the Baouendi–Grushin example (`main.tex`, lines 453–482), the preprint writes `γ |ξ|^γ I_l` in
  the matrix `A(x)` (instead of `(γ + 1)^2 |ξ|^{2γ} I_l`) and `d_γ(x) = (|ξ|^{2γ} + |ζ|^2)^{1/(2γ)}`
  (for which `|∇_γ d_γ|^2 ≠ |ξ|^{2γ} d_γ^{-2γ}` when `γ ≠ 1`). Here `baouendiGrushinMatrix`,
  `baouendiGrushinGauge`, and `hardy_bessel_baouendiGrushin` formalize the corrected `(γ + 1)`
  formulation, for which both `|∇_{BG} d_{BG}|^2 = |ξ|^{2γ} d_{BG}^{-2γ}` and
  `\mathcal{L}_{BG}(d_{BG}^{2-Q}) = 0` hold identically for all `γ > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ContDiff Distributions Gradient Laplacian RealInnerProductSpace

section Helpers

private lemma fderiv_coord_eq_inner_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) :
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp

private lemma differentiableAt_fderiv_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  exact (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma contDiff_coord {n : ℕ} (k : WithTop ℕ∞) (i : Fin n) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma posSemidef_rankTwo {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun i j ↦ v₁ i * v₁ j + v₂ i * v₂ j).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
  · ext i j
    simp
    ring
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
    have hexp : ∀ a : Fin n → ℝ,
        (∑ r : Fin n, z r * ∑ c : Fin n, a r * a c * z c) = (∑ r : Fin n, z r * a r) ^ 2 :=
      fun a ↦ by
        rw [sq, Finset.sum_mul Finset.univ]
        refine Finset.sum_congr (M := ℝ) (s₁ := (Finset.univ : Finset (Fin n)))
          (s₂ := (Finset.univ : Finset (Fin n))) rfl fun r _ ↦ ?_
        rw [Finset.mul_sum (s := Finset.univ) (f := fun c ↦ z c * a c) (a := z r * a r),
          Finset.mul_sum]
        refine Finset.sum_congr (M := ℝ) (s₁ := (Finset.univ : Finset (Fin n)))
          (s₂ := (Finset.univ : Finset (Fin n))) rfl fun c _ ↦ ?_
        ring
    have hsplit : (∑ r : Fin n, z r * ∑ c : Fin n, (v₁ r * v₁ c + v₂ r * v₂ c) * z c) =
        (∑ r : Fin n, z r * v₁ r) ^ 2 + (∑ r : Fin n, z r * v₂ r) ^ 2 := by
      calc ∑ r : Fin n, z r * ∑ c : Fin n, (v₁ r * v₁ c + v₂ r * v₂ c) * z c
          = ∑ r : Fin n, (z r * ∑ c : Fin n, v₁ r * v₁ c * z c +
              z r * ∑ c : Fin n, v₂ r * v₂ c * z c) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
        _ = (∑ r : Fin n, z r * v₁ r) ^ 2 + (∑ r : Fin n, z r * v₂ r) ^ 2 := by
            rw [Finset.sum_add_distrib, hexp v₁, hexp v₂]
    rw [hsplit]
    positivity

private lemma vecDiv_add {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    vecDiv (fun y ↦ F y + G y) x = vecDiv F x + vecDiv G x := by
  simp only [vecDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hFi : DifferentiableAt ℝ (fun y ↦ F y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hF
  have hGi : DifferentiableAt ℝ (fun y ↦ G y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hG
  change fderiv ℝ ((fun y ↦ F y i) + (fun y ↦ G y i)) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [fderiv_add hFi hGi, add_apply]

private lemma fderiv_coord_zero_of_const_along {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) (hg : DifferentiableAt ℝ g x)
    (hconst : ∀ t : ℝ, g (x + t • EuclideanSpace.single i (1 : ℝ)) = g x) :
    fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have h0 : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i (1 : ℝ))) 0 0 := by
    simpa [hconst] using hasDerivAt_const (0 : ℝ) (g x)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have h1 : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) 0 :=
    (by simpa using hg.hasFDerivAt :
      HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))).comp_hasDerivAt
      (0 : ℝ) hline
  exact h1.unique h0

end Helpers

section EuclideanExample

/-- **Euclidean weighted `L^2` Hardy inequality** (Section 2, first example, lines 400–413):
for `n ≥ 3`, `r₀ > 0`, an open domain `Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | r₀ < ‖x‖}`, and
positive continuous radial functions `W_rad, H_rad` on `[r₀, ∞)` satisfying the
Agarwal–Bohner–Li conditions,
`∫ x in Ω, H_rad ‖x‖ * ‖u x‖ ^ 2 ∂μ ≤ ∫ x in Ω, W_rad ‖x‖ * (‖∇(Re u) x‖^2 + ‖∇(Im u) x‖^2) ∂μ`
for every `u : 𝓓^{1}(Ω, ℂ)`. -/
theorem hardy_bessel_euclidean {n : ℕ} (hn : 3 ≤ n) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {W_rad H_rad : ℝ → ℝ}
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀)) (hW_pos : ∀ r ∈ Set.Ici r₀, 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀)) (hH_pos : ∀ r ∈ Set.Ici r₀, 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ ((n : ℝ) - 1) * H_rad s) (Set.Ici r₀))
    (hcond_int : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ ((n : ℝ) - 1) * H_rad t) s /
        (s ^ ((n : ℝ) - 1) * W_rad s)) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀,
      ablPhi (fun t ↦ t ^ ((n : ℝ) - 1) * H_rad t) s /
        (s ^ ((n : ℝ) - 1) * W_rad s) ≤ 1 / 2)
    (hr₀_dom : ∀ x ∈ Ω, r₀ < ‖x‖) (u : 𝓓^{1}(Ω, ℂ)) :
    ∫ x in (Ω : Set _), H_rad ‖x‖ * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set _), W_rad ‖x‖ *
        (‖gradient (fun y ↦ ((u : _ → ℂ) y).re) x‖ ^ 2 +
          ‖gradient (fun y ↦ ((u : _ → ℂ) y).im) x‖ ^ 2) ∂μ := by
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ 1
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ (2 - (n : ℝ))
  have h1_psd : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
    · ext i j
      simp [Matrix.one_apply, eq_comm]
    · simp only [dotProduct, Matrix.one_mulVec, star_trivial]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  have hA_psd : ∀ x ∈ Ω, (A x).PosSemidef := fun _ _ ↦ h1_psd
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ Ω := by
    rw [Ω.isOpen.contDiffOn_iff]
    intro x hx
    have hx_pos : 0 < ‖x‖ := lt_trans hr₀ (hr₀_dom x hx)
    have hx2 : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hx_pos).ne'
    have hcomp : ContDiffAt ℝ 2 ((fun t : ℝ ↦ t ^ ((2 - (n : ℝ)) / 2)) ∘
        fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x :=
      (Real.contDiffAt_rpow_const_of_ne hx2).comp x (contDiff_norm_sq ℝ).contDiffAt
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp [Φ]
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
    congr 1; push_cast; ring
  have hΦ_pos : ∀ x ∈ Ω, 0 < Φ x := fun x hx ↦
    Real.rpow_pos_of_pos (lt_trans hr₀ (hr₀_dom x hx)) _
  have hd_eq : ∀ x ∈ Ω, quasiNorm 2 (n : ℝ) Φ x = ‖x‖ := fun x hx ↦ by
    rw [quasiNorm_of_pos (hΦ_pos x hx)]
    dsimp [Φ]
    rw [← Real.rpow_mul (norm_nonneg x)]
    have hn_ne : (2 : ℝ) - n ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hexp : (2 - (n : ℝ)) * ((2 - 1) / (2 - n)) = 1 := by field_simp; ring
    rw [hexp, Real.rpow_one]
  have hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A (fun _ ↦ 1) 2 Φ) Ω :=
    contDiffOn_matrixWeightedFlux_two (fun _ _ ↦ contDiffOn_const) contDiffOn_const hΦ_cd2
      Ω.isOpen
  have hflux_div : ∀ x ∈ Ω, matrixPLaplacian A 2 Φ x = 0 := fun x hx ↦ by
    have hnear : matrixWeightedFlux A (fun _ ↦ 1) 2 Φ =ᶠ[𝓝 x] gradient Φ := by
      filter_upwards with y
      rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, one_mul, one_smul]
      ext i
      simp [A]
    rw [matrixPLaplacian_apply, vecDiv_congr_nhds hnear,
      vecDiv_gradient_eq_laplacian (hΦ_cd2.contDiffAt (Ω.isOpen.mem_nhds hx))]
    have hx_pos : 0 < ‖x‖ := lt_trans hr₀ (hr₀_dom x hx)
    have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
    let β : ℝ := 2 - (n : ℝ)
    let F : ℝ → ℝ := fun t ↦ t ^ (β / 2)
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
    have hF : ContDiffAt ℝ 2 F (q x) := Real.contDiffAt_rpow_const_of_ne hx2_pos.ne'
    have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
    have hfun : Φ = F ∘ q := by
      ext y
      dsimp [Φ, F, q]
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      congr 1; push_cast; ring
    have hd1 : deriv F =ᶠ[𝓝 (q x)] fun t ↦ (β / 2) * t ^ (β / 2 - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx2_pos] with t ht
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).deriv
    have hd2 : deriv (deriv F) (q x) = (β / 2) * (β / 2 - 1) * (q x) ^ (β / 2 - 2) := by
      rw [hd1.deriv_eq]
      have h := (Real.hasDerivAt_rpow_const (p := β / 2 - 1) (Or.inl hx2_pos.ne')).const_mul
        (β / 2)
      simpa [q, mul_assoc, show β / 2 - 1 - 1 = β / 2 - 2 by ring] using h.deriv
    have hgrad_q : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hg : gradient q x = (2 : ℝ) • x := by
        have hfd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
        rw [gradient, hfd.fderiv]
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
        ext w
        simp [InnerProductSpace.toDual_apply_apply]
      rw [hg, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      ring
    have hΔq : Δ q x = 2 * (n : ℝ) := by
      rw [TauCeti.laplacian_norm_sq x]
      simp
    have hpow1 : (q x) ^ (β / 2 - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (β - 2) := by
      dsimp [q]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    have hpow2 : (q x) ^ (β / 2 - 1) = ‖x‖ ^ (β - 2) := by
      dsimp [q]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      congr 1; push_cast; ring
    rw [hfun, hF.laplacian_comp hq, hd2, hd1.eq_of_nhds, hgrad_q, hΔq]
    have hsum : (β / 2) * (β / 2 - 1) * (q x) ^ (β / 2 - 2) * (4 * ‖x‖ ^ 2) +
          (β / 2) * (q x) ^ (β / 2 - 1) * (2 * (n : ℝ)) =
        β * (β + (n : ℝ) - 2) * ‖x‖ ^ (β - 2) := by
      calc (β / 2) * (β / 2 - 1) * (q x) ^ (β / 2 - 2) * (4 * ‖x‖ ^ 2) +
            (β / 2) * (q x) ^ (β / 2 - 1) * (2 * (n : ℝ))
          = 4 * (β / 2) * (β / 2 - 1) * ((q x) ^ (β / 2 - 2) * ‖x‖ ^ 2) +
              2 * (β / 2) * (n : ℝ) * (q x) ^ (β / 2 - 1) := by ring
        _ = (β * (β - 2) + β * (n : ℝ)) * ‖x‖ ^ (β - 2) := by rw [hpow1, hpow2]; ring
        _ = β * (β + (n : ℝ) - 2) * ‖x‖ ^ (β - 2) := by ring
    rw [hsum]
    dsimp [β]
    ring
  have hpQ : (2 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hineq := hardy_bessel (μ := μ) (by norm_num : (1 : ℝ) < 2) hpQ hr₀ hA_psd
    continuousOn_const (hΦ_cd2.of_le (by norm_num)) hΦ_pos hflux_cd hflux_div hW_cont hW_pos
    hH_cont hH_pos hH_int (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_int)
    (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_le)
    (fun x hx ↦ by rw [hd_eq x hx]; exact hr₀_dom x hx) u
  have hgn_d : ∀ x ∈ Ω, matrixGradNormReal A (quasiNorm 2 (n : ℝ) Φ) x = 1 := fun x hx ↦ by
    have hnear : quasiNorm 2 (n : ℝ) Φ =ᶠ[𝓝 x] fun y ↦ ‖y‖ := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      exact hd_eq y hy
    have hx_pos : 0 < ‖x‖ := lt_trans hr₀ (hr₀_dom x hx)
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
    have hgrad_norm : gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
      have hsq_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) =
          fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2) :=
        funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y‖ ^ 2))
          ((1 / (2 * √(‖x‖ ^ 2))) • 2 • innerSL ℝ x) x :=
        (Real.hasDerivAt_sqrt (sq_pos_of_pos hx_pos).ne').comp_hasFDerivAt x
          (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      rw [hsq_eq, gradient, hfd.fderiv]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      ext w
      simp [InnerProductSpace.toDual_apply_apply, Real.sqrt_sq hx_pos.le]
      field_simp
    rw [matrixGradNormReal_apply, matrixGradNormSqReal_apply, matrixGradInner_apply, gradient,
      Filter.EventuallyEq.fderiv_eq hnear, ← gradient, hgrad_norm]
    have hinner1 : TauCeti.PDE.matrixBilinearForm (A x) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = 1 := by
      rw [← inner_matrixApply, show matrixApply (A x) (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x by
        ext i; simp [A]]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
      field_simp
    rw [hinner1, Real.sqrt_one]
  have hgn_u : ∀ x, matrixGradNorm A (u : _ → ℂ) x ^ (2 : ℝ) =
      ‖gradient (fun y ↦ ((u : _ → ℂ) y).re) x‖ ^ 2 +
        ‖gradient (fun y ↦ ((u : _ → ℂ) y).im) x‖ ^ 2 := fun x ↦ by
    rw [Real.rpow_two, matrixGradNorm_apply, Real.sq_sqrt (matrixGradNormSq_nonneg h1_psd _),
      matrixGradNormSq_apply]
    have h1 : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        matrixGradNormSqReal A f x = ‖gradient f x‖ ^ 2 := fun f ↦ by
      rw [matrixGradNormSqReal_apply, matrixGradInner_apply, ← inner_matrixApply,
        show matrixApply (A x) (gradient f x) = gradient f x by ext i; simp [A],
        real_inner_self_eq_norm_sq]
    rw [h1, h1]
  have hL : ∫ x in (Ω : Set _),
      matrixGradNormReal A (quasiNorm 2 (n : ℝ) Φ) x ^ (2 : ℝ) *
        H_rad (quasiNorm 2 (n : ℝ) Φ x) * ‖(u : _ → ℂ) x‖ ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), H_rad ‖x‖ * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [hgn_d x hx, hd_eq x hx]
    simp
  have hR : ∫ x in (Ω : Set _),
      W_rad (quasiNorm 2 (n : ℝ) Φ x) * matrixGradNorm A (u : _ → ℂ) x ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), W_rad ‖x‖ *
        (‖gradient (fun y ↦ ((u : _ → ℂ) y).re) x‖ ^ 2 +
          ‖gradient (fun y ↦ ((u : _ → ℂ) y).im) x‖ ^ 2) ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [hd_eq x hx, hgn_u x]
  dsimp only at hineq
  rw [hL, hR] at hineq
  exact hineq

end EuclideanExample

section HeisenbergGroup

/-- The Heisenberg group `\mathbb{H}^1` coefficient matrix `A(x)` from Section 2 (line 416). -/
noncomputable def heisenbergMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, -(x 1 / 2);
     0, 1, x 0 / 2;
     -(x 1 / 2), x 0 / 2, (x 0 ^ 2 + x 1 ^ 2) / 4]

/-- First horizontal vector field `X₁ f = ∂₁ f - (x₂/2) ∂₃ f` on `\mathbb{H}^1`. -/
noncomputable def heisenbergX₁ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) - (x 1 / 2) * fderiv ℝ f x (EuclideanSpace.single 2 1)

/-- Second horizontal vector field `X₂ f = ∂₂ f + (x₁/2) ∂₃ f` on `\mathbb{H}^1`. -/
noncomputable def heisenbergX₂ (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single 1 1) + (x 0 / 2) * fderiv ℝ f x (EuclideanSpace.single 2 1)

/-- Squared horizontal gradient `|∇_{\mathbb{H}} f|^2 = (X₁ f)^2 + (X₂ f)^2` on `\mathbb{H}^1`. -/
noncomputable def heisenbergGradNormSq (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  heisenbergX₁ f x ^ 2 + heisenbergX₂ f x ^ 2

/-- Complex squared horizontal gradient `|∇_{\mathbb{H}} u|^2 = |∇_{\mathbb{H}} Re u|^2 +
|∇_{\mathbb{H}} Im u|^2` on `\mathbb{H}^1`. -/
noncomputable def heisenbergGradNormSqC (u : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  heisenbergGradNormSq (fun y ↦ (u y).re) x + heisenbergGradNormSq (fun y ↦ (u y).im) x

/-- Heisenberg sub-Laplacian `\mathcal{L}_{\mathbb{H}} f = X₁^2 f + X₂^2 f`. -/
noncomputable def heisenbergSubLaplacian (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  heisenbergX₁ (heisenbergX₁ f) x + heisenbergX₂ (heisenbergX₂ f) x

/-- Heisenberg Kaplan quasi-norm (`\mathcal{L}`-gauge)
`d_{\mathbb{H}}(x) = ((x₁^2 + x₂^2)^2 + 16 x₃^2)^{1/4}` (line 427). -/
noncomputable def heisenbergGauge (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((x 0 ^ 2 + x 1 ^ 2) ^ 2 + 16 * x 2 ^ 2) ^ (1 / 4 : ℝ)

private noncomputable def heisenbergV₁ (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, -(x 1 / 2)]

private noncomputable def heisenbergV₂ (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, x 0 / 2]

private lemma heisenbergMatrix_eq_rankTwo (x : EuclideanSpace ℝ (Fin 3)) :
    heisenbergMatrix x = Matrix.of fun i j ↦
      heisenbergV₁ x i * heisenbergV₁ x j + heisenbergV₂ x i * heisenbergV₂ x j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisenbergMatrix, heisenbergV₁, heisenbergV₂]; ring

/-- The Heisenberg coefficient matrix `heisenbergMatrix x` is symmetric positive semidefinite at
every `x`. -/
theorem heisenbergMatrix_posSemidef (x : EuclideanSpace ℝ (Fin 3)) :
    (heisenbergMatrix x).PosSemidef := by
  rw [heisenbergMatrix_eq_rankTwo]
  exact posSemidef_rankTwo _ _

private lemma contDiff_heisenbergV₁ : ContDiff ℝ 1 heisenbergV₁ := by
  have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := contDiff_coord 1 1
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (hc1.div_const 2).neg

private lemma contDiff_heisenbergV₂ : ContDiff ℝ 1 heisenbergV₂ := by
  have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := contDiff_coord 1 0
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact hc0.div_const 2

/-- Smoothness of each entry of `heisenbergMatrix`. -/
theorem contDiff_heisenbergMatrix_entry (i j : Fin 3) :
    ContDiff ℝ 1 (fun x ↦ heisenbergMatrix x i j) := by
  have heq : (fun x ↦ heisenbergMatrix x i j) =
      fun x ↦ heisenbergV₁ x i * heisenbergV₁ x j + heisenbergV₂ x i * heisenbergV₂ x j := by
    ext x
    rw [heisenbergMatrix_eq_rankTwo, Matrix.of_apply]
  rw [heq]
  exact (((contDiff_coord 1 i).comp contDiff_heisenbergV₁).mul
    ((contDiff_coord 1 j).comp contDiff_heisenbergV₁)).add
    (((contDiff_coord 1 i).comp contDiff_heisenbergV₂).mul
      ((contDiff_coord 1 j).comp contDiff_heisenbergV₂))

/-- Continuity of `heisenbergMatrix`. -/
theorem continuous_heisenbergMatrix : Continuous heisenbergMatrix :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (contDiff_heisenbergMatrix_entry i j).continuous

private lemma heisenbergApply_eq (x ξ : EuclideanSpace ℝ (Fin 3)) :
    matrixApply (heisenbergMatrix x) ξ =
      (ξ 0 - (x 1 / 2) * ξ 2) • heisenbergV₁ x + (ξ 1 + (x 0 / 2) * ξ 2) • heisenbergV₂ x := by
  ext i
  fin_cases i <;>
    simp [heisenbergMatrix, heisenbergV₁, heisenbergV₂, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

private lemma inner_gradient_heisenbergV₁ (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradient g x, heisenbergV₁ x⟫_ℝ = heisenbergX₁ g x := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, heisenbergV₁, heisenbergX₁,
    fderiv_coord_eq_inner_gradient]
  norm_num [Fin.isValue]
  ring

private lemma inner_gradient_heisenbergV₂ (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradient g x, heisenbergV₂ x⟫_ℝ = heisenbergX₂ g x := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, heisenbergV₂, heisenbergX₂,
    fderiv_coord_eq_inner_gradient]
  norm_num [Fin.isValue]

/-- The real `A_{\mathbb{H}}`-weighted squared gradient norm equals `(X₁ f)^2 + (X₂ f)^2`. -/
theorem matrixGradNormSqReal_heisenbergMatrix (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    matrixGradNormSqReal heisenbergMatrix f x = heisenbergGradNormSq f x := by
  rw [matrixGradNormSqReal_apply, matrixGradInner_apply, ← inner_matrixApply,
    heisenbergApply_eq, inner_add_right, inner_smul_right, inner_smul_right,
    inner_gradient_heisenbergV₁, inner_gradient_heisenbergV₂]
  simp only [fderiv_coord_eq_inner_gradient, heisenbergX₁, heisenbergX₂, heisenbergGradNormSq]
  ring

/-- The complex `A_{\mathbb{H}}`-weighted squared gradient norm equals `|∇_{\mathbb{H}} u|^2`. -/
theorem matrixGradNorm_sq_heisenbergMatrix (u : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    matrixGradNorm heisenbergMatrix u x ^ 2 = heisenbergGradNormSqC u x := by
  rw [matrixGradNorm_apply, Real.sq_sqrt
    (matrixGradNormSq_nonneg (heisenbergMatrix_posSemidef x) _),
    matrixGradNormSq_apply, matrixGradNormSqReal_heisenbergMatrix,
    matrixGradNormSqReal_heisenbergMatrix, heisenbergGradNormSqC]

/-- The divergence of the `A_{\mathbb{H}}`-weighted flux of a `C^2` function `f` equals the
Heisenberg sub-Laplacian `\mathcal{L}_{\mathbb{H}} f = X₁^2 f + X₂^2 f`. -/
theorem vecDiv_matrixWeightedFlux_heisenberg {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f x) :
    vecDiv (matrixWeightedFlux heisenbergMatrix (fun _ ↦ 1) 2 f) x =
      heisenbergSubLaplacian f x := by
  have hflux_eq : ∀ y, matrixWeightedFlux heisenbergMatrix (fun _ ↦ 1) 2 f y =
      heisenbergX₁ f y • heisenbergV₁ y + heisenbergX₂ f y • heisenbergV₂ y := fun y ↦ by
    have h1 : gradient f y 0 - (y 1 / 2) * gradient f y 2 = heisenbergX₁ f y := by
      rw [← inner_gradient_heisenbergV₁, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, heisenbergV₁]
      norm_num [Fin.isValue]
      ring
    have h2 : gradient f y 1 + (y 0 / 2) * gradient f y 2 = heisenbergX₂ f y := by
      rw [← inner_gradient_heisenbergV₂, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, heisenbergV₂]
      norm_num [Fin.isValue]
    rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, one_mul, one_smul,
      heisenbergApply_eq, h1, h2]
  rw [funext hflux_eq]
  have hX₁_diff : DifferentiableAt ℝ (heisenbergX₁ f) x := by
    refine (differentiableAt_fderiv_coord hf 0).sub ?_
    exact (((contDiff_coord 1 1).div_const 2).differentiable one_ne_zero x).mul
      (differentiableAt_fderiv_coord hf 2)
  have hX₂_diff : DifferentiableAt ℝ (heisenbergX₂ f) x := by
    refine (differentiableAt_fderiv_coord hf 1).add ?_
    exact (((contDiff_coord 1 0).div_const 2).differentiable one_ne_zero x).mul
      (differentiableAt_fderiv_coord hf 2)
  have hv₁_cd : ContDiff ℝ 1 heisenbergV₁ := contDiff_heisenbergV₁
  have hv₂_cd : ContDiff ℝ 1 heisenbergV₂ := contDiff_heisenbergV₂
  have hv₁_div : vecDiv heisenbergV₁ x = 0 := by
    rw [vecDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine fderiv_coord_zero_of_const_along i
      (((contDiff_coord 1 i).comp hv₁_cd).differentiable one_ne_zero x) fun t ↦ ?_
    fin_cases i <;> simp [heisenbergV₁, PiLp.add_apply, PiLp.smul_apply]
  have hv₂_div : vecDiv heisenbergV₂ x = 0 := by
    rw [vecDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine fderiv_coord_zero_of_const_along i
      (((contDiff_coord 1 i).comp hv₂_cd).differentiable one_ne_zero x) fun t ↦ ?_
    fin_cases i <;> simp [heisenbergV₂, PiLp.add_apply, PiLp.smul_apply]
  have hs1 : DifferentiableAt ℝ (fun y ↦ heisenbergX₁ f y • heisenbergV₁ y) x :=
    hX₁_diff.smul (hv₁_cd.differentiable one_ne_zero x)
  have hs2 : DifferentiableAt ℝ (fun y ↦ heisenbergX₂ f y • heisenbergV₂ y) x :=
    hX₂_diff.smul (hv₂_cd.differentiable one_ne_zero x)
  rw [vecDiv_add hs1 hs2,
    vecDiv_smul hX₁_diff (hv₁_cd.differentiable one_ne_zero x),
    vecDiv_smul hX₂_diff (hv₂_cd.differentiable one_ne_zero x),
    inner_gradient_heisenbergV₁, inner_gradient_heisenbergV₂, hv₁_div, hv₂_div, mul_zero,
    mul_zero, add_zero, add_zero, heisenbergSubLaplacian]

private lemma heisenbergRho_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    0 < (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 16 * x 2 ^ 2 := by
  by_contra hle
  have hle' : (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 16 * x 2 ^ 2 ≤ 0 := not_lt.mp hle
  have h1 : (x 0 ^ 2 + x 1 ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x 2)]
  have h2 : x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  have h01 : x 0 ^ 2 + x 1 ^ 2 = 0 := sq_eq_zero_iff.mp h1
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp h2
  apply hx
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2]

private lemma heisenbergRho_contDiff (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 16 * x 2 ^ 2) :=
  ((((contDiff_coord k 0).pow 2).add ((contDiff_coord k 1).pow 2)).pow 2).add
    (contDiff_const.mul ((contDiff_coord k 2).pow 2))

private lemma heisenbergX₁_rho (x : EuclideanSpace ℝ (Fin 3)) :
    heisenbergX₁ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2 + 16 * y 2 ^ 2) x =
      4 * (x 0 ^ 2 + x 1 ^ 2) * x 0 - 16 * x 1 * x 2 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (p 0 y ^ 2 + p 1 y ^ 2) ^ 2 + 16 * p 2 y ^ 2
  have hfd : HasFDerivAt ρ
      ((2 * (p 0 x ^ 2 + p 1 x ^ 2)) • ((2 * p 0 x) • p 0 + (2 * p 1 x) • p 1) +
        (32 * p 2 x) • p 2) x := by
    have h0 : HasFDerivAt (fun y ↦ p 0 y ^ 2) ((2 * p 0 x) • p 0) x := by
      simpa [pow_two] using (p 0).hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun y ↦ p 1 y ^ 2) ((2 * p 1 x) • p 1) x := by
      simpa [pow_two] using (p 1).hasFDerivAt.pow 2
    have h01 : HasFDerivAt (fun y ↦ (p 0 y ^ 2 + p 1 y ^ 2) ^ 2)
        ((2 * (p 0 x ^ 2 + p 1 x ^ 2)) • ((2 * p 0 x) • p 0 + (2 * p 1 x) • p 1)) x :=
      ((h0.add h1).pow 2).congr_fderiv (by ext v; simp; ring)
    have h2 : HasFDerivAt (fun y ↦ 16 * p 2 y ^ 2) ((32 * p 2 x) • p 2) x :=
      (((p 2).hasFDerivAt.pow 2).const_mul 16).congr_fderiv (by ext v; simp; ring)
    exact h01.add h2
  change heisenbergX₁ ρ x = _
  rw [heisenbergX₁, hfd.fderiv]
  simp [p]
  ring

private lemma heisenbergX₂_rho (x : EuclideanSpace ℝ (Fin 3)) :
    heisenbergX₂ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2 + 16 * y 2 ^ 2) x =
      4 * (x 0 ^ 2 + x 1 ^ 2) * x 1 + 16 * x 0 * x 2 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (p 0 y ^ 2 + p 1 y ^ 2) ^ 2 + 16 * p 2 y ^ 2
  have hfd : HasFDerivAt ρ
      ((2 * (p 0 x ^ 2 + p 1 x ^ 2)) • ((2 * p 0 x) • p 0 + (2 * p 1 x) • p 1) +
        (32 * p 2 x) • p 2) x := by
    have h0 : HasFDerivAt (fun y ↦ p 0 y ^ 2) ((2 * p 0 x) • p 0) x := by
      simpa [pow_two] using (p 0).hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun y ↦ p 1 y ^ 2) ((2 * p 1 x) • p 1) x := by
      simpa [pow_two] using (p 1).hasFDerivAt.pow 2
    have h01 : HasFDerivAt (fun y ↦ (p 0 y ^ 2 + p 1 y ^ 2) ^ 2)
        ((2 * (p 0 x ^ 2 + p 1 x ^ 2)) • ((2 * p 0 x) • p 0 + (2 * p 1 x) • p 1)) x :=
      ((h0.add h1).pow 2).congr_fderiv (by ext v; simp; ring)
    have h2 : HasFDerivAt (fun y ↦ 16 * p 2 y ^ 2) ((32 * p 2 x) • p 2) x :=
      (((p 2).hasFDerivAt.pow 2).const_mul 16).congr_fderiv (by ext v; simp; ring)
    exact h01.add h2
  change heisenbergX₂ ρ x = _
  rw [heisenbergX₂, hfd.fderiv]
  simp [p]
  ring

private lemma heisenberg_chain_X {f : EuclideanSpace ℝ (Fin 3) → ℝ} {F : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F (f x)) :
    heisenbergX₁ (fun y ↦ F (f y)) x = deriv F (f x) * heisenbergX₁ f x ∧
      heisenbergX₂ (fun y ↦ F (f y)) x = deriv F (f x) * heisenbergX₂ f x := by
  have hfd : HasFDerivAt (fun y ↦ F (f y)) (deriv F (f x) • fderiv ℝ f x) x :=
    hF.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt
  rw [heisenbergX₁, heisenbergX₂, hfd.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, heisenbergX₁, heisenbergX₂]
  constructor <;> ring

/-- Exact formula `\Psi_{\mathcal{L}_{\mathbb{H}}}(x) = |∇_{\mathbb{H}} d_{\mathbb{H}}|^2(x) =
(x₁^2 + x₂^2) * d_{\mathbb{H}}(x)^{-2}` on `\mathbb{H}^1 \setminus \{0\}` (line 435). -/
theorem heisenbergGauge_psi {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    heisenbergGradNormSq heisenbergGauge x =
      (x 0 ^ 2 + x 1 ^ 2) * heisenbergGauge x ^ (-2 : ℝ) := by
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2 + 16 * y 2 ^ 2
  have hρ_pos : 0 < ρ x := heisenbergRho_pos hx
  have hF_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) (ρ x) :=
    (Real.hasDerivAt_rpow_const (Or.inl hρ_pos.ne')).differentiableAt
  have hF_deriv : deriv (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) (ρ x) = (1 / 4 : ℝ) * ρ x ^ (-3 / 4 : ℝ) := by
    rw [(Real.hasDerivAt_rpow_const (Or.inl hρ_pos.ne')).deriv]
    norm_num
  obtain ⟨hX₁, hX₂⟩ := heisenberg_chain_X
    ((heisenbergRho_contDiff 1).differentiable one_ne_zero x) hF_diff
  change heisenbergX₁ (fun y ↦ ρ y ^ (1 / 4 : ℝ)) x ^ 2 +
      heisenbergX₂ (fun y ↦ ρ y ^ (1 / 4 : ℝ)) x ^ 2 = _
  rw [hX₁, hX₂, hF_deriv, heisenbergX₁_rho, heisenbergX₂_rho]
  have hpow : (ρ x ^ (-3 / 4 : ℝ)) ^ 2 * ρ x = ρ x ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (ρ x ^ (-3 / 4 : ℝ)) 2, ← Real.rpow_mul hρ_pos.le,
      ← Real.rpow_add_one hρ_pos.ne']
    congr 1; push_cast; norm_num
  have hd2 : heisenbergGauge x ^ (-2 : ℝ) = ρ x ^ (-1 / 2 : ℝ) := by
    dsimp [heisenbergGauge, ρ]
    rw [← Real.rpow_mul hρ_pos.le]
    congr 1; norm_num
  rw [hd2, ← hpow]
  ring

/-- The Heisenberg fundamental solution `Φ_{\mathbb{H}}(x) = d_{\mathbb{H}}(x)^{-2}` is
`\mathcal{L}_{\mathbb{H}}`-harmonic on `\mathbb{H}^1 \setminus \{0\}`. -/
theorem heisenbergSubLaplacian_fundSol {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    heisenbergSubLaplacian (fun y ↦ heisenbergGauge y ^ (-2 : ℝ)) x = 0 := by
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2 + 16 * y 2 ^ 2
  have hρ_pos : 0 < ρ x := heisenbergRho_pos hx
  have hPhi_eq : (fun y ↦ heisenbergGauge y ^ (-2 : ℝ)) = fun y ↦ ρ y ^ (-1 / 2 : ℝ) := by
    ext y
    dsimp [heisenbergGauge, ρ]
    rw [← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  rw [hPhi_eq]
  have hX₁_eq : ∀ᶠ y in 𝓝 x,
      heisenbergX₁ (fun z ↦ ρ z ^ (-1 / 2 : ℝ)) y =
        (-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ) * (4 * (y 0 ^ 2 + y 1 ^ 2) * y 0 - 16 * y 1 * y 2) := by
    filter_upwards [((heisenbergRho_contDiff 1).continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds
      hρ_pos] with y hy
    have hy_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (ρ y) :=
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).differentiableAt
    have hderiv : deriv (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (ρ y) =
        (-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ) := by
      rw [(Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv]
      dsimp [ρ]
      norm_num
    rw [(heisenberg_chain_X ((heisenbergRho_contDiff 1).differentiable one_ne_zero y) hy_diff).1,
      hderiv, heisenbergX₁_rho]
  have hX₂_eq : ∀ᶠ y in 𝓝 x,
      heisenbergX₂ (fun z ↦ ρ z ^ (-1 / 2 : ℝ)) y =
        (-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ) * (4 * (y 0 ^ 2 + y 1 ^ 2) * y 1 + 16 * y 0 * y 2) := by
    filter_upwards [((heisenbergRho_contDiff 1).continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds
      hρ_pos] with y hy
    have hy_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (ρ y) :=
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).differentiableAt
    have hderiv : deriv (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (ρ y) =
        (-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ) := by
      rw [(Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv]
      dsimp [ρ]
      norm_num
    rw [(heisenberg_chain_X ((heisenbergRho_contDiff 1).differentiable one_ne_zero y) hy_diff).2,
      hderiv, heisenbergX₂_rho]
  have hX₁_congr : heisenbergX₁ (heisenbergX₁ fun z ↦ ρ z ^ (-1 / 2 : ℝ)) x =
      heisenbergX₁ (fun y ↦ (-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ) *
        (4 * (y 0 ^ 2 + y 1 ^ 2) * y 0 - 16 * y 1 * y 2)) x := by
    rw [heisenbergX₁, heisenbergX₁, Filter.EventuallyEq.fderiv_eq hX₁_eq]
  have hX₂_congr : heisenbergX₂ (heisenbergX₂ fun z ↦ ρ z ^ (-1 / 2 : ℝ)) x =
      heisenbergX₂ (fun y ↦ (-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ) *
        (4 * (y 0 ^ 2 + y 1 ^ 2) * y 1 + 16 * y 0 * y 2)) x := by
    rw [heisenbergX₂, heisenbergX₂, Filter.EventuallyEq.fderiv_eq hX₂_eq]
  have hρ_rpow_fd : HasFDerivAt (fun y ↦ (-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ))
      (((3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ)) • fderiv ℝ ρ x) x := by
    have h1 := ((Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ))
      (Or.inl hρ_pos.ne')).const_mul (-1 / 2 : ℝ)).comp_hasFDerivAt x
      ((heisenbergRho_contDiff 1).differentiable one_ne_zero x).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hexp : (-3 / 2 : ℝ) - 1 = -5 / 2 := by norm_num
    rw [hexp]
    ring
  let g₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 4 * (y 0 ^ 2 + y 1 ^ 2) * y 0 - 16 * y 1 * y 2
  let g₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 4 * (y 0 ^ 2 + y 1 ^ 2) * y 1 + 16 * y 0 * y 2
  have hg₁_cd : ContDiff ℝ 1 g₁ := by
    dsimp [g₁]
    exact ((contDiff_const.mul (((contDiff_coord 1 0).pow 2).add ((contDiff_coord 1 1).pow 2))).mul
      (contDiff_coord 1 0)).sub ((contDiff_const.mul (contDiff_coord 1 1)).mul (contDiff_coord 1 2))
  have hg₂_cd : ContDiff ℝ 1 g₂ := by
    dsimp [g₂]
    exact ((contDiff_const.mul (((contDiff_coord 1 0).pow 2).add ((contDiff_coord 1 1).pow 2))).mul
      (contDiff_coord 1 1)).add ((contDiff_const.mul (contDiff_coord 1 0)).mul (contDiff_coord 1 2))
  have hg₁_val : heisenbergX₁ g₁ x = 12 * (x 0 ^ 2 + x 1 ^ 2) := by
    let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
    have hfd : HasFDerivAt g₁
        (((8 * p 0 x ^ 2 + 4 * (p 0 x ^ 2 + p 1 x ^ 2)) • p 0 +
          (8 * p 0 x * p 1 x - 16 * p 2 x) • p 1) - (16 * p 1 x) • p 2) x := by
      have ha : HasFDerivAt (fun y ↦ 4 * p 0 y ^ 3) ((12 * p 0 x ^ 2) • p 0) x := by
        simpa using (((p 0).hasFDerivAt.pow 3).const_mul 4).congr_fderiv (by ext v; simp; ring)
      have hb : HasFDerivAt (fun y ↦ 4 * p 1 y ^ 2 * p 0 y)
          ((4 * p 1 x ^ 2) • p 0 + (8 * p 0 x * p 1 x) • p 1) x := by
        have hsq := (((p 1).hasFDerivAt (x := x)).pow 2).const_mul 4
        exact (hsq.mul (p 0).hasFDerivAt).congr_fderiv (by ext v; simp; ring)
      have hc : HasFDerivAt (fun y ↦ 16 * p 1 y * p 2 y)
          ((16 * p 2 x) • p 1 + (16 * p 1 x) • p 2) x := by
        exact (((p 1).hasFDerivAt.const_mul 16).mul (p 2).hasFDerivAt).congr_fderiv
          (by ext v; simp; ring)
      have heq : g₁ = fun y ↦ (4 * p 0 y ^ 3 + 4 * p 1 y ^ 2 * p 0 y) - 16 * p 1 y * p 2 y := by
        ext y; dsimp [g₁, p]; ring
      rw [heq]
      exact ((ha.add hb).sub hc).congr_fderiv (by ext v; simp; ring)
    rw [heisenbergX₁, hfd.fderiv]
    simp [p]
    ring
  have hg₂_val : heisenbergX₂ g₂ x = 12 * (x 0 ^ 2 + x 1 ^ 2) := by
    let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
    have hfd : HasFDerivAt g₂
        (((8 * p 0 x * p 1 x + 16 * p 2 x) • p 0 +
          (8 * p 1 x ^ 2 + 4 * (p 0 x ^ 2 + p 1 x ^ 2)) • p 1) + (16 * p 0 x) • p 2) x := by
      have ha : HasFDerivAt (fun y ↦ 4 * p 1 y ^ 3) ((12 * p 1 x ^ 2) • p 1) x := by
        simpa using (((p 1).hasFDerivAt.pow 3).const_mul 4).congr_fderiv (by ext v; simp; ring)
      have hb : HasFDerivAt (fun y ↦ 4 * p 0 y ^ 2 * p 1 y)
          ((8 * p 0 x * p 1 x) • p 0 + (4 * p 0 x ^ 2) • p 1) x := by
        have hsq := (((p 0).hasFDerivAt (x := x)).pow 2).const_mul 4
        exact (hsq.mul (p 1).hasFDerivAt).congr_fderiv (by ext v; simp; ring)
      have hc : HasFDerivAt (fun y ↦ 16 * p 0 y * p 2 y)
          ((16 * p 2 x) • p 0 + (16 * p 0 x) • p 2) x := by
        exact (((p 0).hasFDerivAt.const_mul 16).mul (p 2).hasFDerivAt).congr_fderiv
          (by ext v; simp; ring)
      have heq : g₂ = fun y ↦ (4 * p 1 y ^ 3 + 4 * p 0 y ^ 2 * p 1 y) + 16 * p 0 y * p 2 y := by
        ext y; dsimp [g₂, p]; ring
      rw [heq]
      exact ((ha.add hb).add hc).congr_fderiv (by ext v; simp; ring)
    rw [heisenbergX₂, hfd.fderiv]
    simp [p]
    ring
  have hp1_fd := hρ_rpow_fd.fun_mul (hg₁_cd.differentiable one_ne_zero x).hasFDerivAt
  have hp2_fd := hρ_rpow_fd.fun_mul (hg₂_cd.differentiable one_ne_zero x).hasFDerivAt
  rw [heisenbergSubLaplacian, hX₁_congr, hX₂_congr]
  change heisenbergX₁ (fun y ↦ ((-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ)) * g₁ y) x +
      heisenbergX₂ (fun y ↦ ((-1 / 2 : ℝ) * ρ y ^ (-3 / 2 : ℝ)) * g₂ y) x = 0
  rw [heisenbergX₁, heisenbergX₂, hp1_fd.fderiv, hp2_fd.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsum1 : ((-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * fderiv ℝ g₁ x (EuclideanSpace.single 0 1) +
        g₁ x * ((3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * fderiv ℝ ρ x (EuclideanSpace.single 0 1))) -
      (x 1 / 2) * ((-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * fderiv ℝ g₁ x (EuclideanSpace.single 2 1) +
        g₁ x * ((3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * fderiv ℝ ρ x (EuclideanSpace.single 2 1))) =
      (3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * g₁ x * heisenbergX₁ ρ x +
        (-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * heisenbergX₁ g₁ x := by
    simp only [heisenbergX₁]; ring
  have hsum2 : ((-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * fderiv ℝ g₂ x (EuclideanSpace.single 1 1) +
        g₂ x * ((3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * fderiv ℝ ρ x (EuclideanSpace.single 1 1))) +
      (x 0 / 2) * ((-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * fderiv ℝ g₂ x (EuclideanSpace.single 2 1) +
        g₂ x * ((3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * fderiv ℝ ρ x (EuclideanSpace.single 2 1))) =
      (3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * g₂ x * heisenbergX₂ ρ x +
        (-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * heisenbergX₂ g₂ x := by
    simp only [heisenbergX₂]; ring
  rw [hsum1, hsum2, heisenbergX₁_rho, heisenbergX₂_rho, hg₁_val, hg₂_val]
  have hsq_id : g₁ x * (4 * (x 0 ^ 2 + x 1 ^ 2) * x 0 - 16 * x 1 * x 2) +
      g₂ x * (4 * (x 0 ^ 2 + x 1 ^ 2) * x 1 + 16 * x 0 * x 2) =
      16 * (x 0 ^ 2 + x 1 ^ 2) * ρ x := by
    dsimp [g₁, g₂, ρ]
    ring
  have hpow_ρ : ρ x ^ (-5 / 2 : ℝ) * ρ x = ρ x ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hρ_pos.ne']
    congr 1; norm_num
  calc (3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * g₁ x * (4 * (x 0 ^ 2 + x 1 ^ 2) * x 0 - 16 * x 1 * x 2) +
        (-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * (12 * (x 0 ^ 2 + x 1 ^ 2)) +
      ((3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * g₂ x * (4 * (x 0 ^ 2 + x 1 ^ 2) * x 1 + 16 * x 0 * x 2) +
        (-1 / 2 : ℝ) * ρ x ^ (-3 / 2 : ℝ) * (12 * (x 0 ^ 2 + x 1 ^ 2)))
      = (3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) *
          (g₁ x * (4 * (x 0 ^ 2 + x 1 ^ 2) * x 0 - 16 * x 1 * x 2) +
            g₂ x * (4 * (x 0 ^ 2 + x 1 ^ 2) * x 1 + 16 * x 0 * x 2)) -
          12 * (x 0 ^ 2 + x 1 ^ 2) * ρ x ^ (-3 / 2 : ℝ) := by ring
    _ = (3 / 4 : ℝ) * ρ x ^ (-5 / 2 : ℝ) * (16 * (x 0 ^ 2 + x 1 ^ 2) * ρ x) -
          12 * (x 0 ^ 2 + x 1 ^ 2) * ρ x ^ (-3 / 2 : ℝ) := by rw [hsq_id]
    _ = 12 * (x 0 ^ 2 + x 1 ^ 2) * (ρ x ^ (-5 / 2 : ℝ) * ρ x) -
          12 * (x 0 ^ 2 + x 1 ^ 2) * ρ x ^ (-3 / 2 : ℝ) := by ring
    _ = 0 := by rw [hpow_ρ]; ring

/-- **Corollary 2.6 (Heisenberg group `\mathbb{H}^1` weighted `L^2` Hardy inequality,
lines 438–450)**: with homogeneous dimension `Q = 4`, for any open `Ω` where
`r₀ < d_{\mathbb{H}}(x)`, and positive continuous `W_rad, H_rad` on `[r₀, ∞)` satisfying the
Agarwal–Bohner–Li condition with `Q = 4`,
`∫ x in Ω, ((x₁^2 + x₂^2) * d_{\mathbb{H}}(x)^{-2}) * H_rad(d_{\mathbb{H}}(x)) * ‖u x‖^2 ∂μ ≤`
`∫ x in Ω, W_rad(d_{\mathbb{H}}(x)) * |∇_{\mathbb{H}} u x|^2 ∂μ`. -/
theorem hardy_bessel_heisenberg {r₀ : ℝ} (hr₀ : 0 < r₀)
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {W_rad H_rad : ℝ → ℝ}
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀)) (hW_pos : ∀ r ∈ Set.Ici r₀, 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀)) (hH_pos : ∀ r ∈ Set.Ici r₀, 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ (3 : ℝ) * H_rad s) (Set.Ici r₀))
    (hcond_int : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ (3 : ℝ) * H_rad t) s / (s ^ (3 : ℝ) * W_rad s))
      (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀,
      ablPhi (fun t ↦ t ^ (3 : ℝ) * H_rad t) s / (s ^ (3 : ℝ) * W_rad s) ≤ 1 / 2)
    (hr₀_dom : ∀ x ∈ Ω, r₀ < heisenbergGauge x) (u : 𝓓^{1}(Ω, ℂ)) :
    ∫ x in (Ω : Set _),
        ((x 0 ^ 2 + x 1 ^ 2) * heisenbergGauge x ^ (-2 : ℝ)) * H_rad (heisenbergGauge x) *
          ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set _), W_rad (heisenbergGauge x) * heisenbergGradNormSqC (u : _ → ℂ) x ∂μ := by
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ heisenbergGauge x ^ (-2 : ℝ)
  have hx_ne0 : ∀ x ∈ Ω, x ≠ 0 := fun x hx h0 ↦ by
    have hgt := hr₀_dom x hx
    simp [heisenbergGauge, h0] at hgt
    linarith
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ Ω := by
    rw [Ω.isOpen.contDiffOn_iff]
    intro x hx
    have hρ_pos : 0 < (x 0 ^ 2 + x 1 ^ 2) ^ 2 + 16 * x 2 ^ 2 := heisenbergRho_pos (hx_ne0 x hx)
    have hcomp : ContDiffAt ℝ 2 ((fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) ∘
        fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 ^ 2 + y 1 ^ 2) ^ 2 + 16 * y 2 ^ 2) x :=
      (Real.contDiffAt_rpow_const_of_ne hρ_pos.ne').comp x (heisenbergRho_contDiff 2).contDiffAt
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp [Φ, heisenbergGauge]
    rw [← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hΦ_pos : ∀ x ∈ Ω, 0 < Φ x := fun x hx ↦ by
    dsimp [Φ, heisenbergGauge]
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (heisenbergRho_pos (hx_ne0 x hx)) _) _
  have hd_eq : ∀ x ∈ Ω, quasiNorm 2 4 Φ x = heisenbergGauge x := fun x hx ↦ by
    rw [quasiNorm_of_pos (hΦ_pos x hx)]
    dsimp [Φ, heisenbergGauge]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux heisenbergMatrix (fun _ ↦ 1) 2 Φ) Ω :=
    contDiffOn_matrixWeightedFlux_two (fun i j ↦ (contDiff_heisenbergMatrix_entry i j).contDiffOn)
      contDiffOn_const hΦ_cd2 Ω.isOpen
  have hflux_div : ∀ x ∈ Ω, matrixPLaplacian heisenbergMatrix 2 Φ x = 0 := fun x hx ↦ by
    rw [matrixPLaplacian_apply, vecDiv_matrixWeightedFlux_heisenberg
      (hΦ_cd2.contDiffAt (Ω.isOpen.mem_nhds hx))]
    exact neg_eq_zero.mpr (heisenbergSubLaplacian_fundSol (hx_ne0 x hx))
  have hineq := hardy_bessel (μ := μ) (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4) hr₀
    (fun x _ ↦ heisenbergMatrix_posSemidef x) continuous_heisenbergMatrix.continuousOn
    (hΦ_cd2.of_le (by norm_num)) hΦ_pos hflux_cd hflux_div hW_cont hW_pos hH_cont hH_pos
    (by simpa [show (4 : ℝ) - 1 = 3 by norm_num] using hH_int)
    (by simpa [show (4 : ℝ) - 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] using hcond_int)
    (by simpa [show (4 : ℝ) - 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] using hcond_le)
    (fun x hx ↦ by rw [hd_eq x hx]; exact hr₀_dom x hx) u
  have hL : ∫ x in (Ω : Set _),
      matrixGradNormReal heisenbergMatrix (quasiNorm 2 4 Φ) x ^ (2 : ℝ) *
        H_rad (quasiNorm 2 4 Φ x) * ‖(u : _ → ℂ) x‖ ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _),
        ((x 0 ^ 2 + x 1 ^ 2) * heisenbergGauge x ^ (-2 : ℝ)) * H_rad (heisenbergGauge x) *
          ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hnear : quasiNorm 2 4 Φ =ᶠ[𝓝 x] heisenbergGauge := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      exact hd_eq y hy
    have hgn : matrixGradNormReal heisenbergMatrix (quasiNorm 2 4 Φ) x ^ (2 : ℝ) =
        (x 0 ^ 2 + x 1 ^ 2) * heisenbergGauge x ^ (-2 : ℝ) := by
      rw [Real.rpow_two, matrixGradNormReal_apply,
        Real.sq_sqrt (matrixGradNormSqReal_nonneg (heisenbergMatrix_posSemidef x) _),
        matrixGradNormSqReal_heisenbergMatrix]
      have hXeq : heisenbergGradNormSq (quasiNorm 2 4 Φ) x =
          heisenbergGradNormSq heisenbergGauge x := by
        simp only [heisenbergGradNormSq, heisenbergX₁, heisenbergX₂,
          Filter.EventuallyEq.fderiv_eq hnear]
      rw [hXeq, heisenbergGauge_psi (hx_ne0 x hx)]
    rw [hgn, hd_eq x hx, Real.rpow_two]
  have hR : ∫ x in (Ω : Set _),
      W_rad (quasiNorm 2 4 Φ x) * matrixGradNorm heisenbergMatrix (u : _ → ℂ) x ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), W_rad (heisenbergGauge x) * heisenbergGradNormSqC (u : _ → ℂ) x ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [hd_eq x hx, Real.rpow_two, matrixGradNorm_sq_heisenbergMatrix]
  dsimp only at hineq
  rw [hL, hR] at hineq
  exact hineq

end HeisenbergGroup

section BaouendiGrushin

/-- First-component norm squared `|ξ|^2 = ∑_{i<k} ξ_i^2` on `ℝ^k × ℝ^l`. -/
def bgXiNormSq (k l : ℕ) (x : EuclideanSpace ℝ (Fin (k + l))) : ℝ :=
  ∑ i : Fin k, x (Fin.castAdd l i) ^ 2

/-- Second-component norm squared `|ζ|^2 = ∑_{j<l} ζ_j^2` on `ℝ^k × ℝ^l`. -/
def bgZetaNormSq (k l : ℕ) (x : EuclideanSpace ℝ (Fin (k + l))) : ℝ :=
  ∑ j : Fin l, x (Fin.natAdd k j) ^ 2

/-- Corrected Baouendi–Grushin matrix `A_{BG}(x) = diag(I_k, (γ + 1)^2 |ξ|^{2γ} I_l)` on
`ℝ^k × ℝ^l`. -/
noncomputable def baouendiGrushinMatrix (k l : ℕ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin (k + l))) : Matrix (Fin (k + l)) (Fin (k + l)) ℝ :=
  Matrix.diagonal fun p : Fin (k + l) ↦
    if (p : ℕ) < k then (1 : ℝ) else (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ

/-- Corrected Baouendi–Grushin squared horizontal gradient
`|∇_γ f|^2 = ∑_{i<k} (∂_{ξ_i} f)^2 + (γ + 1)^2 |ξ|^{2γ} ∑_{j<l} (∂_{ζ_j} f)^2`. -/
noncomputable def baouendiGrushinGradNormSq (k l : ℕ) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin (k + l)) → ℝ) (x : EuclideanSpace ℝ (Fin (k + l))) : ℝ :=
  ∑ i : Fin k, fderiv ℝ f x (EuclideanSpace.single (Fin.castAdd l i) 1) ^ 2 +
    (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
      ∑ j : Fin l, fderiv ℝ f x (EuclideanSpace.single (Fin.natAdd k j) 1) ^ 2

/-- Complex squared Baouendi–Grushin horizontal gradient. -/
noncomputable def baouendiGrushinGradNormSqC (k l : ℕ) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (k + l)) → ℂ) (x : EuclideanSpace ℝ (Fin (k + l))) : ℝ :=
  baouendiGrushinGradNormSq k l γ (fun y ↦ (u y).re) x +
    baouendiGrushinGradNormSq k l γ (fun y ↦ (u y).im) x

/-- Corrected Baouendi–Grushin operator
`\mathcal{L}_γ f = Δ_ξ f + (γ + 1)^2 |ξ|^{2γ} Δ_ζ f`. -/
noncomputable def baouendiGrushinOp (k l : ℕ) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin (k + l)) → ℝ) (x : EuclideanSpace ℝ (Fin (k + l))) : ℝ :=
  ∑ i : Fin k, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single (Fin.castAdd l i) 1)) x
      (EuclideanSpace.single (Fin.castAdd l i) 1) +
    (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
      ∑ j : Fin l, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single (Fin.natAdd k j) 1)) x
        (EuclideanSpace.single (Fin.natAdd k j) 1)

/-- Corrected Baouendi–Grushin quasi-norm
`d_γ(x) = (|ξ|^{2(γ+1)} + |ζ|^2)^{1/(2(γ+1))}`. -/
noncomputable def baouendiGrushinGauge (k l : ℕ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin (k + l))) : ℝ :=
  (bgXiNormSq k l x ^ (γ + 1) + bgZetaNormSq k l x) ^ (1 / (2 * (γ + 1)))

/-- `baouendiGrushinMatrix` is symmetric positive semidefinite for every `x` and `γ`. -/
theorem baouendiGrushinMatrix_posSemidef (k l : ℕ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin (k + l))) :
    (baouendiGrushinMatrix k l γ x).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [baouendiGrushinMatrix, Matrix.diagonal_apply_ne _ hij, Ne.symm hij]
  · simp only [dotProduct, star_trivial]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [baouendiGrushinMatrix, Matrix.mulVec_diagonal]
    have hd : 0 ≤ (if (p : ℕ) < k then (1 : ℝ) else (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ) := by
      split_ifs
      · exact zero_le_one
      · exact mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    nlinarith [sq_nonneg (z p)]

/-- Continuity of `baouendiGrushinMatrix` when `0 ≤ γ`. -/
theorem continuous_baouendiGrushinMatrix (k l : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (baouendiGrushinMatrix k l γ) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  by_cases hpq : p = q
  · subst hpq
    simp only [baouendiGrushinMatrix, Matrix.diagonal_apply_eq]
    split_ifs
    · exact continuous_const
    · have hxi_cont : Continuous (bgXiNormSq k l) := by
        unfold bgXiNormSq
        fun_prop
      exact continuous_const.mul (hxi_cont.rpow_const fun _ ↦ Or.inr hγ)
  · simp [baouendiGrushinMatrix, Matrix.diagonal_apply_ne _ hpq, continuous_const]

/-- The real `A_{BG}`-weighted squared gradient norm equals `baouendiGrushinGradNormSq`. -/
theorem matrixGradNormSqReal_baouendiGrushin (k l : ℕ) (γ : ℝ)
    (f : EuclideanSpace ℝ (Fin (k + l)) → ℝ) (x : EuclideanSpace ℝ (Fin (k + l))) :
    matrixGradNormSqReal (baouendiGrushinMatrix k l γ) f x =
      baouendiGrushinGradNormSq k l γ f x := by
  rw [matrixGradNormSqReal_apply, matrixGradInner_apply, TauCeti.PDE.matrixBilinearForm_apply,
    dotProduct]
  have hdiag : ∀ p : Fin (k + l),
      (gradient f x).ofLp p * (baouendiGrushinMatrix k l γ x).mulVec (gradient f x).ofLp p =
        (if (p : ℕ) < k then (1 : ℝ) else (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ) *
          gradient f x p ^ 2 := fun p ↦ by
    rw [baouendiGrushinMatrix, Matrix.mulVec_diagonal]
    ring
  simp_rw [hdiag, Fin.sum_univ_add]
  have h1 : ∀ i : Fin k, (Fin.castAdd l i : ℕ) < k := fun i ↦ by simp
  have h2 : ∀ j : Fin l, ¬((Fin.natAdd k j : ℕ) < k) := fun j ↦ by simp
  simp only [h1, ite_true, one_mul, h2, ite_false, ← Finset.mul_sum,
    baouendiGrushinGradNormSq, fderiv_coord_eq_inner_gradient]

/-- On the locus where `bgXiNormSq k l x ≠ 0` (or `1 ≤ γ`), each entry of `baouendiGrushinMatrix`
is `C^1`, and `vecDiv` of the unit flux equals `baouendiGrushinOp`. -/
theorem vecDiv_matrixWeightedFlux_baouendiGrushin (k l : ℕ) (γ : ℝ)
    {f : EuclideanSpace ℝ (Fin (k + l)) → ℝ} {x : EuclideanSpace ℝ (Fin (k + l))}
    (hf : ContDiffAt ℝ 2 f x) (hξ : 0 < bgXiNormSq k l x) :
    vecDiv (matrixWeightedFlux (baouendiGrushinMatrix k l γ) (fun _ ↦ 1) 2 f) x =
      baouendiGrushinOp k l γ f x := by
  have hflux_eq : ∀ y, matrixWeightedFlux (baouendiGrushinMatrix k l γ) (fun _ ↦ 1) 2 f y =
      WithLp.toLp 2 fun p : Fin (k + l) ↦
        (if (p : ℕ) < k then (1 : ℝ) else (γ + 1) ^ 2 * bgXiNormSq k l y ^ γ) *
          gradient f y p := fun y ↦ by
    rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, one_mul, one_smul]
    ext p
    simp [baouendiGrushinMatrix, Matrix.mulVec_diagonal]
  rw [funext hflux_eq, vecDiv_apply, Fin.sum_univ_add]
  have hξ_cd : ContDiffAt ℝ 1 (bgXiNormSq k l) x := by
    have : ContDiff ℝ 1 (bgXiNormSq k l) :=
      ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).contDiff.pow 2
    exact this.contDiffAt
  have hcoeff_cd : ContDiffAt ℝ 1 (fun y ↦ (γ + 1) ^ 2 * bgXiNormSq k l y ^ γ) x :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hξ.ne').comp x hξ_cd)
  have h1 : ∀ i : Fin k,
      fderiv ℝ (fun y ↦ (if (Fin.castAdd l i : ℕ) < k then (1 : ℝ) else
          (γ + 1) ^ 2 * bgXiNormSq k l y ^ γ) * gradient f y (Fin.castAdd l i)) x
        (EuclideanSpace.single (Fin.castAdd l i) 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single (Fin.castAdd l i) 1)) x
        (EuclideanSpace.single (Fin.castAdd l i) 1) := fun i ↦ by
    have hi : (Fin.castAdd l i : ℕ) < k := by simp
    simp only [hi, ite_true, one_mul, fderiv_coord_eq_inner_gradient]
  have h2 : ∀ j : Fin l,
      fderiv ℝ (fun y ↦ (if (Fin.natAdd k j : ℕ) < k then (1 : ℝ) else
          (γ + 1) ^ 2 * bgXiNormSq k l y ^ γ) * gradient f y (Fin.natAdd k j)) x
        (EuclideanSpace.single (Fin.natAdd k j) 1) =
      (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single (Fin.natAdd k j) 1)) x
          (EuclideanSpace.single (Fin.natAdd k j) 1) := fun j ↦ by
    have hj : ¬((Fin.natAdd k j : ℕ) < k) := by simp
    simp only [hj, ite_false]
    have hgj : DifferentiableAt ℝ (fun y ↦ gradient f y (Fin.natAdd k j)) x := by
      simp_rw [← fderiv_coord_eq_inner_gradient]
      exact differentiableAt_fderiv_coord hf (Fin.natAdd k j)
    rw [fderiv_fun_mul (hcoeff_cd.differentiableAt one_ne_zero) hgj]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hcoeff_deriv_zero :
        fderiv ℝ (fun y ↦ (γ + 1) ^ 2 * bgXiNormSq k l y ^ γ) x
          (EuclideanSpace.single (Fin.natAdd k j) 1) = 0 := by
      refine fderiv_coord_zero_of_const_along (Fin.natAdd k j)
        (hcoeff_cd.differentiableAt one_ne_zero) fun t ↦ ?_
      congr 1
      refine congrArg (· ^ γ) ?_
      simp only [bgXiNormSq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : Fin.castAdd l i ≠ Fin.natAdd k j := by
        intro heq
        have := congrArg Fin.val heq
        simp at this
        omega
      simp [PiLp.add_apply, PiLp.smul_apply, hne]
    rw [hcoeff_deriv_zero, mul_zero, add_zero]
    simp_rw [← fderiv_coord_eq_inner_gradient]
  simp only [h1, h2, ← Finset.mul_sum, baouendiGrushinOp]

private lemma bgXi_fderiv {k l : ℕ} (x : EuclideanSpace ℝ (Fin (k + l))) :
    HasFDerivAt (bgXiNormSq k l)
      (∑ i : Fin k, (2 * x (Fin.castAdd l i)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i))
      x := by
  have hsum : ∀ i : Fin k,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ y (Fin.castAdd l i) ^ 2)
        ((2 * x (Fin.castAdd l i)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) x :=
    fun i ↦ by
      simpa [pow_two] using (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).hasFDerivAt.pow 2
  convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hsum i using 1
  ext y
  simp [bgXiNormSq]

private lemma bgZeta_fderiv {k l : ℕ} (x : EuclideanSpace ℝ (Fin (k + l))) :
    HasFDerivAt (bgZetaNormSq k l)
      (∑ j : Fin l, (2 * x (Fin.natAdd k j)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j))
      x := by
  have hsum : ∀ j : Fin l,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + l)) ↦ y (Fin.natAdd k j) ^ 2)
        ((2 * x (Fin.natAdd k j)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)) x :=
    fun j ↦ by
      simpa [pow_two] using (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).hasFDerivAt.pow 2
  convert HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hsum j using 1
  ext y
  simp [bgZetaNormSq]

/-- Exact formula `\Psi_{\mathcal{L}_\gamma}(x) = |∇_\gamma d_\gamma|^2(x) =
|\xi|^{2\gamma} d_\gamma(x)^{-2\gamma}` on `{x | 0 < |ξ|^2}` for `γ > 0`. -/
theorem baouendiGrushinGauge_psi {k l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin (k + l))} (hξ : 0 < bgXiNormSq k l x) :
    baouendiGrushinGradNormSq k l γ (baouendiGrushinGauge k l γ) x =
      bgXiNormSq k l x ^ γ * baouendiGrushinGauge k l γ x ^ (-2 * γ) := by
  let ρ : EuclideanSpace ℝ (Fin (k + l)) → ℝ :=
    fun y ↦ bgXiNormSq k l y ^ (γ + 1) + bgZetaNormSq k l y
  have hρ_pos : 0 < ρ x :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hξ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hγ1 : 0 < γ + 1 := by linarith
  have hρ_fd : HasFDerivAt ρ
      (((γ + 1) * bgXiNormSq k l x ^ γ) •
        (∑ i : Fin k, (2 * x (Fin.castAdd l i)) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) +
        ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)) x := by
    have h1 : HasFDerivAt ρ
        (((γ + 1) * bgXiNormSq k l x ^ (γ + 1 - 1)) •
          (∑ i : Fin k, (2 * x (Fin.castAdd l i)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) +
          ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)) x :=
      ((Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hξ.ne')).comp_hasFDerivAt x
        (bgXi_fderiv x)).add (bgZeta_fderiv x)
    rwa [add_sub_cancel_right] at h1
  have hd_fd := (Real.hasDerivAt_rpow_const (p := 1 / (2 * (γ + 1)))
    (Or.inl hρ_pos.ne')).comp_hasFDerivAt x hρ_fd
  change baouendiGrushinGradNormSq k l γ ((fun t : ℝ ↦ t ^ (1 / (2 * (γ + 1)))) ∘ ρ) x = _
  rw [baouendiGrushinGradNormSq, hd_fd.fderiv]
  have hcoord1 : ∀ i : Fin k,
      ((1 / (2 * (γ + 1)) * ρ x ^ (1 / (2 * (γ + 1)) - 1)) •
          (((γ + 1) * bgXiNormSq k l x ^ γ) •
            ∑ i' : Fin k, (2 * x (Fin.castAdd l i')) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i') +
            ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)))
          (EuclideanSpace.single (Fin.castAdd l i) 1) =
        ρ x ^ (1 / (2 * (γ + 1)) - 1) * bgXiNormSq k l x ^ γ * x (Fin.castAdd l i) := fun i ↦ by
    have hzero : ∀ j : Fin l, Fin.natAdd k j ≠ Fin.castAdd l i := fun j heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp [hzero]
    field_simp
  have hcoord2 : ∀ j : Fin l,
      ((1 / (2 * (γ + 1)) * ρ x ^ (1 / (2 * (γ + 1)) - 1)) •
          (((γ + 1) * bgXiNormSq k l x ^ γ) •
            ∑ i : Fin k, (2 * x (Fin.castAdd l i)) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i) +
            ∑ j' : Fin l, (2 * x (Fin.natAdd k j')) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j')))
          (EuclideanSpace.single (Fin.natAdd k j) 1) =
        (1 / (γ + 1)) * ρ x ^ (1 / (2 * (γ + 1)) - 1) * x (Fin.natAdd k j) := fun j ↦ by
    have hzero : ∀ i : Fin k, Fin.castAdd l i ≠ Fin.natAdd k j := fun i heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp [hzero]
    field_simp
  simp_rw [hcoord1, hcoord2, mul_pow, ← Finset.mul_sum]
  change (ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 * (bgXiNormSq k l x ^ γ) ^ 2 * bgXiNormSq k l x +
      (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
        ((1 / (γ + 1)) ^ 2 * (ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 * bgZetaNormSq k l x) =
      bgXiNormSq k l x ^ γ * baouendiGrushinGauge k l γ x ^ (-2 * γ)
  have hxi_pow : (bgXiNormSq k l x ^ γ) ^ 2 * bgXiNormSq k l x =
      bgXiNormSq k l x ^ γ * bgXiNormSq k l x ^ (γ + 1) := by
    rw [← Real.rpow_natCast (bgXiNormSq k l x ^ γ) 2, ← Real.rpow_mul hξ.le,
      ← Real.rpow_add_one hξ.ne', ← Real.rpow_add hξ]
    congr 1; push_cast; ring
  have hρ_pow1 : (ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 * ρ x =
      ρ x ^ (-γ / (γ + 1)) := by
    rw [← Real.rpow_natCast (ρ x ^ _) 2, ← Real.rpow_mul hρ_pos.le,
      ← Real.rpow_add_one hρ_pos.ne']
    congr 1; push_cast; field_simp; ring
  have hd_pow : baouendiGrushinGauge k l γ x ^ (-2 * γ) = ρ x ^ (-γ / (γ + 1)) := by
    dsimp [baouendiGrushinGauge, ρ]
    rw [← Real.rpow_mul hρ_pos.le]
    congr 1; field_simp
  calc (ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 * (bgXiNormSq k l x ^ γ) ^ 2 * bgXiNormSq k l x +
        (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
          ((1 / (γ + 1)) ^ 2 * (ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 * bgZetaNormSq k l x)
      = (ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 *
          (bgXiNormSq k l x ^ γ * bgXiNormSq k l x ^ (γ + 1)) +
          ((γ + 1) ^ 2 * (1 / (γ + 1)) ^ 2) * bgXiNormSq k l x ^ γ *
            (ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 * bgZetaNormSq k l x := by
        rw [mul_assoc ((ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2), hxi_pow]; ring
    _ = bgXiNormSq k l x ^ γ * ((ρ x ^ (1 / (2 * (γ + 1)) - 1)) ^ 2 * ρ x) := by
        rw [show (γ + 1) ^ 2 * (1 / (γ + 1)) ^ 2 = 1 by field_simp]; dsimp [ρ]; ring
    _ = bgXiNormSq k l x ^ γ * baouendiGrushinGauge k l γ x ^ (-2 * γ) := by
        rw [hρ_pow1, hd_pow]

/-- The Baouendi–Grushin fundamental solution `Φ_γ(x) = d_γ(x)^{2 - Q}` with homogeneous
dimension `Q = k + (γ + 1) l` is `\mathcal{L}_γ`-harmonic on `{x | 0 < |ξ|^2}` for `γ > 0`. -/
theorem baouendiGrushinOp_fundSol {k l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin (k + l))} (hξ : 0 < bgXiNormSq k l x) :
    baouendiGrushinOp k l γ
      (fun y ↦ baouendiGrushinGauge k l γ y ^ (2 - ((k : ℝ) + (γ + 1) * l))) x = 0 := by
  let Q : ℝ := (k : ℝ) + (γ + 1) * l
  let α : ℝ := (2 - Q) / (2 * (γ + 1))
  let ρ : EuclideanSpace ℝ (Fin (k + l)) → ℝ :=
    fun y ↦ bgXiNormSq k l y ^ (γ + 1) + bgZetaNormSq k l y
  have hγ1_pos : 0 < γ + 1 := by linarith
  have hγ1_ne : γ + 1 ≠ 0 := hγ1_pos.ne'
  have hξ_nonneg : ∀ y, 0 ≤ bgXiNormSq k l y := fun y ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hζ_nonneg : ∀ y, 0 ≤ bgZetaNormSq k l y := fun y ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hρ_pos_of_ξ : ∀ y, 0 < bgXiNormSq k l y → 0 < ρ y := fun y hy ↦
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy _) (hζ_nonneg y)
  have hρx_pos : 0 < ρ x := hρ_pos_of_ξ x hξ
  have hPhi_eq : (fun y ↦ baouendiGrushinGauge k l γ y ^ (2 - Q)) = fun y ↦ ρ y ^ α := by
    ext y
    dsimp [baouendiGrushinGauge, ρ, α]
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (hξ_nonneg y) _) (hζ_nonneg y))]
    congr 1; ring
  rw [hPhi_eq]
  have hξ_cont : Continuous (bgXiNormSq k l) := by
    unfold bgXiNormSq; fun_prop
  have hρ_fd_at : ∀ y, 0 < bgXiNormSq k l y →
      HasFDerivAt ρ
        (((γ + 1) * bgXiNormSq k l y ^ γ) •
          (∑ i : Fin k, (2 * y (Fin.castAdd l i)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) +
          ∑ j : Fin l, (2 * y (Fin.natAdd k j)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)) y := fun y hy ↦ by
    have h1 := ((Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hy.ne')).comp_hasFDerivAt y
      (bgXi_fderiv y)).add (bgZeta_fderiv y)
    rwa [add_sub_cancel_right] at h1
  have h2Q_eq : α * (2 * (γ + 1)) = 2 - Q := by
    dsimp [α]; field_simp
  have hrho_rpow : ∀ (p : ℝ) (y : EuclideanSpace ℝ (Fin (k + l))),
      0 < bgXiNormSq k l y →
      HasFDerivAt (fun z ↦ ρ z ^ p)
        ((p * ρ y ^ (p - 1)) •
          (((γ + 1) * bgXiNormSq k l y ^ γ) •
            (∑ i : Fin k, (2 * y (Fin.castAdd l i)) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) +
            ∑ j : Fin l, (2 * y (Fin.natAdd k j)) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j))) y := fun p y hy ↦
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hρ_pos_of_ξ y hy).ne')).comp_hasFDerivAt y
      (hρ_fd_at y hy)
  have hderiv_xi_near : ∀ i : Fin k,
      (fun y ↦ fderiv ℝ (fun z ↦ ρ z ^ α) y (EuclideanSpace.single (Fin.castAdd l i) 1)) =ᶠ[𝓝 x]
        fun y ↦ (2 - Q) * (ρ y ^ (α - 1) * (bgXiNormSq k l y ^ γ * y (Fin.castAdd l i))) := by
    intro i
    filter_upwards [(hξ_cont.isOpen_preimage _ isOpen_Ioi).mem_nhds hξ] with y hy
    rw [(hrho_rpow α y hy).fderiv]
    have hzero : ∀ j : Fin l, Fin.natAdd k j ≠ Fin.castAdd l i := fun j heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp only [smul_add, add_apply, smul_apply, sum_apply, PiLp.proj_apply, PiLp.single_apply,
      Fin.castAdd_inj, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hzero, Finset.sum_const_zero, add_zero]
    calc α * ρ y ^ (α - 1) * ((γ + 1) * bgXiNormSq k l y ^ γ * (2 * y (Fin.castAdd l i)))
        = (α * (2 * (γ + 1))) * (ρ y ^ (α - 1) * (bgXiNormSq k l y ^ γ * y (Fin.castAdd l i))) := by
          ring
      _ = (2 - Q) * (ρ y ^ (α - 1) * (bgXiNormSq k l y ^ γ * y (Fin.castAdd l i))) := by
          rw [h2Q_eq]
  have hderiv_zeta_near : ∀ j : Fin l,
      (fun y ↦ fderiv ℝ (fun z ↦ ρ z ^ α) y (EuclideanSpace.single (Fin.natAdd k j) 1)) =ᶠ[𝓝 x]
        fun y ↦ (2 * α) * (ρ y ^ (α - 1) * y (Fin.natAdd k j)) := by
    intro j
    filter_upwards [(hξ_cont.isOpen_preimage _ isOpen_Ioi).mem_nhds hξ] with y hy
    rw [(hrho_rpow α y hy).fderiv]
    have hzero : ∀ i : Fin k, Fin.castAdd l i ≠ Fin.natAdd k j := fun i heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp [hzero]
    ring
  have hρ_am1_fd : HasFDerivAt (fun y ↦ ρ y ^ (α - 1))
      (((α - 1) * ρ x ^ (α - 2)) •
        (((γ + 1) * bgXiNormSq k l x ^ γ) •
          (∑ i : Fin k, (2 * x (Fin.castAdd l i)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) +
          ∑ j : Fin l, (2 * x (Fin.natAdd k j)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j))) x := by
    have h1 := hrho_rpow (α - 1) x hξ
    rwa [show α - 1 - 1 = α - 2 by ring] at h1
  have hξ_pow_fd : HasFDerivAt (fun y ↦ bgXiNormSq k l y ^ γ)
      ((γ * bgXiNormSq k l x ^ (γ - 1)) •
        ∑ i : Fin k, (2 * x (Fin.castAdd l i)) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)) x :=
    (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hξ.ne')).comp_hasFDerivAt x (bgXi_fderiv x)
  have h2_xi : ∀ i : Fin k,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ρ z ^ α) y (EuclideanSpace.single (Fin.castAdd l i) 1)) x
        (EuclideanSpace.single (Fin.castAdd l i) 1) =
      (2 - Q) * (2 * (γ + 1) * (α - 1) * ρ x ^ (α - 2) * bgXiNormSq k l x ^ (2 * γ) *
          x (Fin.castAdd l i) ^ 2 +
        2 * γ * ρ x ^ (α - 1) * bgXiNormSq k l x ^ (γ - 1) * x (Fin.castAdd l i) ^ 2 +
        ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ) := by
    intro i
    rw [(hderiv_xi_near i).fderiv_eq]
    have hprod1 := hξ_pow_fd.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).hasFDerivAt
    have hprod2 : HasFDerivAt
        (fun y ↦ (2 - Q) * (ρ y ^ (α - 1) * (bgXiNormSq k l y ^ γ * y (Fin.castAdd l i))))
        ((2 - Q) •
          (ρ x ^ (α - 1) •
              (bgXiNormSq k l x ^ γ • EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i) +
                x (Fin.castAdd l i) •
                  (γ * bgXiNormSq k l x ^ (γ - 1)) •
                    ∑ i', (2 * x (Fin.castAdd l i')) •
                      EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i')) +
            (bgXiNormSq k l x ^ γ * x (Fin.castAdd l i)) •
              ((α - 1) * ρ x ^ (α - 2)) •
                (((γ + 1) * bgXiNormSq k l x ^ γ) •
                    ∑ i', (2 * x (Fin.castAdd l i')) •
                      EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i') +
                  ∑ j', (2 * x (Fin.natAdd k j')) •
                    EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j')))) x :=
      (hρ_am1_fd.fun_mul hprod1).const_mul (2 - Q)
    rw [hprod2.fderiv]
    have hzero : ∀ j : Fin l, Fin.natAdd k j ≠ Fin.castAdd l i := fun j heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp only [smul_add, add_apply, smul_apply, PiLp.proj_apply, PiLp.single_eq_same, smul_eq_mul,
      mul_one, sum_apply, PiLp.single_apply, Fin.castAdd_inj, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hzero, Finset.sum_const_zero, add_zero]
    have h2g : bgXiNormSq k l x ^ (2 * γ) = bgXiNormSq k l x ^ γ * bgXiNormSq k l x ^ γ := by
      rw [← Real.rpow_add hξ, two_mul]
    rw [h2g]
    ring
  have h2_zeta : ∀ j : Fin l,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ρ z ^ α) y (EuclideanSpace.single (Fin.natAdd k j) 1)) x
        (EuclideanSpace.single (Fin.natAdd k j) 1) =
      (2 * α) * (2 * (α - 1) * ρ x ^ (α - 2) * x (Fin.natAdd k j) ^ 2 + ρ x ^ (α - 1)) := by
    intro j
    rw [(hderiv_zeta_near j).fderiv_eq]
    have hprod : HasFDerivAt
        (fun y ↦ 2 * α * (ρ y ^ (α - 1) * y (Fin.natAdd k j)))
        ((2 * α) •
          (ρ x ^ (α - 1) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j) +
            x (Fin.natAdd k j) •
              ((α - 1) * ρ x ^ (α - 2)) •
                (((γ + 1) * bgXiNormSq k l x ^ γ) •
                    ∑ i', (2 * x (Fin.castAdd l i')) •
                      EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i') +
                  ∑ j', (2 * x (Fin.natAdd k j')) •
                    EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j')))) x :=
      (hρ_am1_fd.fun_mul
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).hasFDerivAt).const_mul (2 * α)
    rw [hprod.fderiv]
    have hzero : ∀ i : Fin k, Fin.castAdd l i ≠ Fin.natAdd k j := fun i heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp [hzero]
    ring
  rw [baouendiGrushinOp]
  simp_rw [h2_xi, h2_zeta, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  change (2 - Q) *
      (2 * (γ + 1) * (α - 1) * ρ x ^ (α - 2) * bgXiNormSq k l x ^ (2 * γ) * bgXiNormSq k l x +
        2 * γ * ρ x ^ (α - 1) * bgXiNormSq k l x ^ (γ - 1) * bgXiNormSq k l x +
        (k : ℝ) * (ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ)) +
    (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
      (2 * α * (2 * (α - 1) * ρ x ^ (α - 2) * bgZetaNormSq k l x + (l : ℝ) * ρ x ^ (α - 1))) = 0
  have hxi_gm1 : bgXiNormSq k l x ^ (γ - 1) * bgXiNormSq k l x = bgXiNormSq k l x ^ γ := by
    rw [← Real.rpow_add_one hξ.ne', sub_add_cancel]
  have hxi_2g1 : bgXiNormSq k l x ^ (2 * γ) * bgXiNormSq k l x =
      bgXiNormSq k l x ^ γ * bgXiNormSq k l x ^ (γ + 1) := by
    rw [← Real.rpow_add_one hξ.ne', ← Real.rpow_add hξ]
    congr 1; ring
  have hρ_am2 : ρ x ^ (α - 2) * ρ x = ρ x ^ (α - 1) := by
    rw [← Real.rpow_add_one hρx_pos.ne']
    congr 1; ring
  simp_rw [mul_assoc, hxi_gm1, hxi_2g1]
  have hcombine :
      (2 - Q) * (2 * (γ + 1) * (α - 1) * ρ x ^ (α - 2) *
          (bgXiNormSq k l x ^ γ * bgXiNormSq k l x ^ (γ + 1))) +
        (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
          (2 * α * (2 * (α - 1) * ρ x ^ (α - 2) * bgZetaNormSq k l x)) =
      (2 - Q) * 2 * (γ + 1) * (α - 1) * bgXiNormSq k l x ^ γ * (ρ x ^ (α - 2) * ρ x) := by
    have h1 : (γ + 1) ^ 2 * (2 * α) = (2 - Q) * (γ + 1) := by
      calc (γ + 1) ^ 2 * (2 * α) = (γ + 1) * (α * (2 * (γ + 1))) := by ring
        _ = (2 - Q) * (γ + 1) := by rw [h2Q_eq]; ring
    calc _ = (2 - Q) * 2 * (γ + 1) * (α - 1) * bgXiNormSq k l x ^ γ *
            (ρ x ^ (α - 2) * (bgXiNormSq k l x ^ (γ + 1) + bgZetaNormSq k l x)) := by
          calc _ = (2 - Q) * (2 * (γ + 1) * (α - 1) * ρ x ^ (α - 2) *
                  (bgXiNormSq k l x ^ γ * bgXiNormSq k l x ^ (γ + 1))) +
                ((γ + 1) ^ 2 * (2 * α)) * bgXiNormSq k l x ^ γ *
                  (2 * (α - 1) * ρ x ^ (α - 2) * bgZetaNormSq k l x) := by ring
            _ = _ := by rw [h1]; ring
      _ = (2 - Q) * 2 * (γ + 1) * (α - 1) * bgXiNormSq k l x ^ γ * (ρ x ^ (α - 2) * ρ x) := rfl
  have hzeta_linear :
      (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ * (2 * α * ((l : ℝ) * ρ x ^ (α - 1))) =
        (2 - Q) * ((γ + 1) * (l : ℝ)) * ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ := by
    calc _ = ((γ + 1) * (α * (2 * (γ + 1)))) * bgXiNormSq k l x ^ γ *
            ((l : ℝ) * ρ x ^ (α - 1)) := by ring
      _ = (2 - Q) * ((γ + 1) * (l : ℝ)) * ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ := by
          rw [h2Q_eq]; ring
  calc _ = ((2 - Q) * (2 * (γ + 1) * (α - 1) * ρ x ^ (α - 2) *
            (bgXiNormSq k l x ^ γ * bgXiNormSq k l x ^ (γ + 1))) +
          (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ *
            (2 * α * (2 * (α - 1) * ρ x ^ (α - 2) * bgZetaNormSq k l x))) +
        (γ + 1) ^ 2 * bgXiNormSq k l x ^ γ * (2 * α * ((l : ℝ) * ρ x ^ (α - 1))) +
        (2 - Q) * (2 * γ + (k : ℝ)) * ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ := by ring
    _ = (2 - Q) * 2 * (γ + 1) * (α - 1) * bgXiNormSq k l x ^ γ * (ρ x ^ (α - 1)) +
        (2 - Q) * ((γ + 1) * (l : ℝ)) * ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ +
        (2 - Q) * (2 * γ + (k : ℝ)) * ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ := by
        rw [hcombine, hρ_am2, hzeta_linear]
    _ = (2 - Q) * (α * (2 * (γ + 1)) - 2 * (γ + 1) + ((k : ℝ) + (γ + 1) * (l : ℝ)) + 2 * γ) *
          ρ x ^ (α - 1) * bgXiNormSq k l x ^ γ := by ring
    _ = 0 := by rw [h2Q_eq]; dsimp [Q]; ring

/-- **Corollary 2.7 (Baouendi–Grushin weighted `L^2` Hardy inequality, lines 470–482)**
in the corrected `(γ + 1)` formulation with homogeneous dimension `Q = k + (γ + 1) * l`,
valid on any open set `Ω ⊆ {x | r₀ < d_γ(x)}` for all `γ > 0`. -/
theorem hardy_bessel_baouendiGrushin {k l : ℕ} {γ r₀ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (hQ : 2 < (k : ℝ) + (γ + 1) * l)
    {μ : Measure (EuclideanSpace ℝ (Fin (k + l)))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (k + l)))}
    {W_rad H_rad : ℝ → ℝ}
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀)) (hW_pos : ∀ r ∈ Set.Ici r₀, 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀)) (hH_pos : ∀ r ∈ Set.Ici r₀, 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ ((k : ℝ) + (γ + 1) * l - 1) * H_rad s) (Set.Ici r₀))
    (hcond_int : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ ((k : ℝ) + (γ + 1) * l - 1) * H_rad t) s /
        (s ^ ((k : ℝ) + (γ + 1) * l - 1) * W_rad s)) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀,
      ablPhi (fun t ↦ t ^ ((k : ℝ) + (γ + 1) * l - 1) * H_rad t) s /
        (s ^ ((k : ℝ) + (γ + 1) * l - 1) * W_rad s) ≤ 1 / 2)
    (hr₀_dom : ∀ x ∈ Ω, r₀ < baouendiGrushinGauge k l γ x) (u : 𝓓^{1}(Ω, ℂ)) :
    ∫ x in (Ω : Set _),
        (bgXiNormSq k l x ^ γ * baouendiGrushinGauge k l γ x ^ (-2 * γ)) *
          H_rad (baouendiGrushinGauge k l γ x) * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set _), W_rad (baouendiGrushinGauge k l γ x) *
        baouendiGrushinGradNormSqC k l γ (u : _ → ℂ) x ∂μ := by
  have hξ_cd1 : ContDiff ℝ 1 (bgXiNormSq k l) :=
    ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd l i)).contDiff.pow 2
  have hA_def : ∀ x p q, baouendiGrushinMatrix k l γ x p q = if p = q then
      (if (p : ℕ) < k then (1 : ℝ) else
        (γ + 1) ^ 2 * (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ) else 0 := by
    intro x p q
    simp [baouendiGrushinMatrix, Matrix.diagonal_apply, bgXiNormSq]
  have hd_def : ∀ x, baouendiGrushinGauge k l γ x =
      ((∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ (γ + 1) +
        ∑ j : Fin l, x (Fin.natAdd k j) ^ 2) ^ (1 / (2 * (γ + 1))) := fun _ ↦ rfl
  have hgn_eq : ∀ u' : 𝓓^{1}(Ω, ℂ), ∀ x,
      matrixGradNorm (baouendiGrushinMatrix k l γ) (u' : _ → ℂ) x ^ (2 : ℝ) =
        baouendiGrushinGradNormSqC k l γ (u' : _ → ℂ) x := fun u' x ↦ by
    rw [Real.rpow_two, matrixGradNorm_apply,
      Real.sq_sqrt (matrixGradNormSq_nonneg (baouendiGrushinMatrix_posSemidef k l γ x) _),
      matrixGradNormSq_apply, matrixGradNormSqReal_baouendiGrushin,
      matrixGradNormSqReal_baouendiGrushin]; rfl
  have hgrad_sqC_cont : ∀ u' : 𝓓^{1}(Ω, ℂ),
      Continuous (baouendiGrushinGradNormSqC k l γ (u' : _ → ℂ)) := fun u' ↦ by
    have hre : ContDiff ℝ 1 (fun y ↦ ((u' : _ → ℂ) y).re) :=
      Complex.reCLM.contDiff.comp u'.contDiff
    have him : ContDiff ℝ 1 (fun y ↦ ((u' : _ → ℂ) y).im) :=
      Complex.imCLM.contDiff.comp u'.contDiff
    have hcomp : ∀ f : EuclideanSpace ℝ (Fin (k + l)) → ℝ, ContDiff ℝ 1 f →
        Continuous (baouendiGrushinGradNormSq k l γ f) := fun f hf ↦ by
      have hf_fd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
      have hsum_cont : ∀ {m : ℕ} (G : Fin m → EuclideanSpace ℝ (Fin (k + l)) → ℝ),
          (∀ a : Fin m, Continuous (G a)) → Continuous (fun x ↦ ∑ a : Fin m, G a x) := by
        intro m G hG
        have : ∀ s : Finset (Fin m), Continuous (fun x ↦ ∑ a ∈ s, G a x) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp [continuous_const]
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hG a).add ih
        exact this Finset.univ
      refine (hsum_cont _ fun i ↦ (hf_fd.clm_apply continuous_const).pow 2).add
        ((continuous_const.mul (hξ_cd1.continuous.rpow_const fun _ ↦ Or.inr hγ.le)).mul
          (hsum_cont _ fun j ↦ (hf_fd.clm_apply continuous_const).pow 2))
    exact (hcomp _ hre).add (hcomp _ him)
  have hgrad_sqC_supp0 : ∀ (u' : 𝓓^{1}(Ω, ℂ)) x,
      x ∉ tsupport (u' : _ → ℂ) → baouendiGrushinGradNormSqC k l γ (u' : _ → ℂ) x = 0 := by
    intro u' x hnx
    have h0 : ∀ (f : EuclideanSpace ℝ (Fin (k + l)) → ℝ),
        (∀ y ∈ (tsupport (u' : _ → ℂ))ᶜ, f y = 0) →
        baouendiGrushinGradNormSq k l γ f x = 0 := fun f hf0 ↦ by
      have heq : f =ᶠ[𝓝 x] 0 :=
        Eventually.mono ((isClosed_tsupport (u' : _ → ℂ)).isOpen_compl.mem_nhds hnx) fun y hy ↦
          hf0 y hy
      simp [baouendiGrushinGradNormSq, heq.fderiv_eq]
    have hre0 := h0 _ fun y hy ↦ by
      have hu0 : (u' : _ → ℂ) y = 0 := image_eq_zero_of_notMem_tsupport hy
      exact congrArg Complex.re hu0
    have him0 := h0 _ fun y hy ↦ by
      have hu0 : (u' : _ → ℂ) y = 0 := image_eq_zero_of_notMem_tsupport hy
      exact congrArg Complex.im hu0
    simp [baouendiGrushinGradNormSqC, hre0, him0]
  have hpsi : ∀ x, 0 < (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) →
      matrixGradNormReal (baouendiGrushinMatrix k l γ) (baouendiGrushinGauge k l γ) x ^ (2 : ℝ) =
        (∑ i : Fin k, x (Fin.castAdd l i) ^ 2) ^ γ *
          baouendiGrushinGauge k l γ x ^ (-2 * γ) := fun x hξ ↦ by
    rw [Real.rpow_two, matrixGradNormReal_apply,
      Real.sq_sqrt (matrixGradNormSqReal_nonneg (baouendiGrushinMatrix_posSemidef k l γ x) _),
      matrixGradNormSqReal_baouendiGrushin, baouendiGrushinGauge_psi hγ hξ]
    rfl
  have hfund : ∀ z, 0 < (∑ i : Fin k, z (Fin.castAdd l i) ^ 2) →
      matrixPLaplacian (baouendiGrushinMatrix k l γ) 2
        (fun y ↦ baouendiGrushinGauge k l γ y ^ (2 - ((k : ℝ) + (γ + 1) * l))) z = 0 :=
    fun z hz ↦ by
      have hρ_pos : 0 < bgXiNormSq k l z ^ (γ + 1) + bgZetaNormSq k l z :=
        add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hz _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hρ_cd2 : ContDiff ℝ 2 (fun y ↦ bgXiNormSq k l y ^ (γ + 1) + bgZetaNormSq k l y) :=
        (contDiff_bgXiNormSq_rpow_add_one hγ).add
          (ContDiff.sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd k j)).contDiff.pow 2)
      have hΦ_at : ContDiffAt ℝ 2
          (fun y ↦ baouendiGrushinGauge k l γ y ^ (2 - ((k : ℝ) + (γ + 1) * l))) z := by
        have hcomp : ContDiffAt ℝ 2 ((fun t : ℝ ↦
            t ^ ((2 - ((k : ℝ) + (γ + 1) * l)) / (2 * (γ + 1)))) ∘
            (fun y ↦ bgXiNormSq k l y ^ (γ + 1) + bgZetaNormSq k l y)) z :=
          (Real.contDiffAt_rpow_const_of_ne hρ_pos.ne').comp z hρ_cd2.contDiffAt
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Function.comp_def, baouendiGrushinGauge]
        have hρ_nn : 0 ≤ bgXiNormSq k l y ^ (γ + 1) + bgZetaNormSq k l y :=
          add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [← Real.rpow_mul hρ_nn]
        congr 1; ring
      rw [matrixPLaplacian_apply, vecDiv_matrixWeightedFlux_baouendiGrushin k l γ hΦ_at hz]
      exact neg_eq_zero.mpr (baouendiGrushinOp_fundSol hγ hz)
  exact hardy_bessel_baouendiGrushin_core hγ hr₀ hQ hW_cont hW_pos hH_cont hH_pos hH_int
    hcond_int hcond_le (baouendiGrushinMatrix k l γ) (baouendiGrushinGauge k l γ)
    (baouendiGrushinGradNormSqC k l γ) hA_def hd_def (baouendiGrushinMatrix_posSemidef k l γ)
    hgn_eq hgrad_sqC_cont hgrad_sqC_supp0 hpsi hfund hr₀_dom u

end BaouendiGrushin

end Papers.arxiv_2101_07008
