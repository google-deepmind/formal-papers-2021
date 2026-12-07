module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13260.HalfBallExtension
public import Papers.arxiv_2105_13260.WeylPapapetrou4D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 4D Pole Expansions of $\alpha$ and Uniform Rod Decay

Derivation of the pole expansions of the conformal factor $\alpha$ at north and south poles of
horizon and negative-mass singularity (NMS) rods directly from the 4D vacuum quadrature equations
`IsWp4VacuumOn meridionalHalfPlane u α` and $C^1$ regularity of the renormalized potentials,
together with uniform decay $\rho\,\partial_\rho f\,\partial_z f \to 0$ along compact subintervals
of an open axis rod.

## Main declarations

- **Core half-ball quadrature expansion**: `wp4_alpha_expansion_of_quadrature`.
- **Horizon pole $\alpha$ expansions**: `wp4_alpha_expansion_horizon_north`,
  `wp4_alpha_expansion_horizon_south`.
- **NMS pole $\alpha$ expansions**: `wp4_alpha_expansion_nms_north`,
  `wp4_alpha_expansion_nms_south`.
- **Uniform rod derivative product decay**: `wp4_unif_rod_decay_of_contDiffOn`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 3 (``), horizon pole expansions below `` and NMS
  pole expansions below ``, and uniform quadrature decay along the rod
  interior (`` and ``).

## Formalization Notes

None.
-/

public section

open scoped ContDiff Topology
open Filter Metric Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

section PoleExpansions

/-- Core 4D half-ball quadrature expansion: if `α` is $C^1$ and solves the 4D quadrature
equations for `u` on a half-ball `W ∩ meridionalHalfPlane`, while `u = g + f` on a half-ball near
`(0, z₀)` with `f` being $C^1$ on a neighborhood `U` of `(0, z₀)` and `g` matching the upper
(`s = 1`) or lower (`s = -1`) ray Green's function derivatives, then `α` admits a continuous
pole remainder `c + err p` across `(0, z₀)`. -/
theorem wp4_alpha_expansion_of_quadrature {u α g f : ℝ × ℝ → ℝ} {z₀ s : ℝ} {U W : Set (ℝ × ℝ)}
    (hs : s = 1 ∨ s = -1) (hU : U ∈ 𝓝 (0, z₀)) (hW : W ∈ 𝓝 (0, z₀))
    (hf : ContDiffOn ℝ 1 f U)
    (hα_cd : ContDiffOn ℝ 1 α (W ∩ meridionalHalfPlane))
    (hquad : ∀ p ∈ W ∩ meridionalHalfPlane,
      partialRho α p = wp4AlphaRhoRhs u p ∧ partialZ α p = wp4AlphaZRhs u p)
    (hg_r : ∀ p ∈ meridionalHalfPlane,
      partialRho g p = 1 / p.1 + s * (p.2 - z₀) / (p.1 * poleDist z₀ p))
    (hg_z : ∀ p ∈ meridionalHalfPlane, partialZ g p = -s / poleDist z₀ p)
    (hg_diff : ∀ p ∈ meridionalHalfPlane, DifferentiableAt ℝ g p)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z₀), 0 < p.1 → u p = g p + f p) :
    ∃ c : ℝ, ∃ err : ℝ × ℝ → ℝ, (∃ V ∈ 𝓝 (0, z₀), ContinuousOn err V) ∧
      ∀ᶠ p in 𝓝 (0, z₀), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z₀ p) +
          s * ((p.2 - z₀) / (2 * poleDist z₀ p)) * (f p - f (0, z₀)) + c + err p := by
  obtain ⟨δ₁, hδ₁, M, hM, hball1, hbd_f⟩ := exists_bound_of_contDiffOn_nhds hU hf
  let V_eq : Set (ℝ × ℝ) := interior {p | 0 < p.1 → u p = g p + f p}
  have hT_mem : interior W ∩ V_eq ∈ 𝓝 (0, z₀) :=
    Filter.inter_mem (interior_mem_nhds.mpr hW) (interior_mem_nhds.mpr hu_eq)
  obtain ⟨δ₂, hδ₂, hball2⟩ := Metric.mem_nhds_iff.mp hT_mem
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set B : Set (ℝ × ℝ) := ball (0, z₀) δ ∩ meridionalHalfPlane
  have hB_open : IsOpen B := isOpen_ball.inter isOpen_meridionalHalfPlane
  have hB_sub_W : B ⊆ W ∩ meridionalHalfPlane := fun p hp ↦
    ⟨interior_subset (hball2 (ball_subset_ball (min_le_right _ _) hp.1)).1, hp.2⟩
  have hu_eqOn : EqOn u (fun q ↦ g q + f q) B := fun p hp ↦
    interior_subset (hball2 (ball_subset_ball (min_le_right _ _) hp.1)).2 hp.2
  let S : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2) * Real.log (poleDist z₀ p) +
    s * ((p.2 - z₀) / (2 * poleDist z₀ p)) * (f p - f (0, z₀))
  let R : ℝ × ℝ → ℝ := fun p ↦ α p - S p
  have hf_at : ∀ p ∈ B, DifferentiableAt ℝ f p := fun p hp ↦
    (hf.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds
      (ball_subset_ball (min_le_left _ _) hp.1)) hball1)).differentiableAt one_ne_zero
  have hα_at : ∀ p ∈ B, DifferentiableAt ℝ α p := fun p hp ↦
    (hα_cd.contDiffAt (mem_nhds_iff.mpr ⟨B, hB_sub_W, hB_open, hp⟩)).differentiableAt one_ne_zero
  have hdiff_R : ∀ p ∈ B, DifferentiableAt ℝ R p := fun p hp ↦ by
    have hp_pos : 0 < p.1 := hp.2
    have hr_ne : poleDist z₀ p ≠ 0 := (poleDist_pos_of_fst_pos hp_pos).ne'
    have hpd : DifferentiableAt ℝ (poleDist z₀) p :=
      (contDiffAt_poleDist (n := 1) (Or.inl hp_pos.ne')).differentiableAt one_ne_zero
    have hlog : DifferentiableAt ℝ (fun q ↦ -(1 / 2) * Real.log (poleDist z₀ q)) p :=
      (hpd.log hr_ne).const_mul (-(1 / 2))
    have hrat : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.2 - z₀) / (2 * poleDist z₀ q)) p := by
      simpa [div_eq_mul_inv] using
        (differentiableAt_snd.sub_const z₀).fun_mul
          ((hpd.const_mul 2).fun_inv (mul_ne_zero two_ne_zero hr_ne))
    exact (hα_at p hp).sub
      (hlog.add ((hrat.const_mul s).mul ((hf_at p hp).sub_const (f (0, z₀)))))
  have hR_partials : ∀ p ∈ B,
      partialRho R p = s * ((p.1 / (2 * poleDist z₀ p)) * partialZ f p +
          (p.1 * (p.2 - z₀) / (2 * poleDist z₀ p ^ 3)) * (f p - f (0, z₀))) +
          (p.1 / 4) * (partialRho f p ^ 2 - partialZ f p ^ 2) ∧
        partialZ R p = s * (-(p.1 / (2 * poleDist z₀ p)) * partialRho f p -
          (p.1 ^ 2 / (2 * poleDist z₀ p ^ 3)) * (f p - f (0, z₀))) +
          (p.1 / 2) * partialRho f p * partialZ f p := by
    intro p hp
    have hp_pos : 0 < p.1 := hp.2
    have hρ_ne : p.1 ≠ 0 := hp_pos.ne'
    set r := poleDist z₀ p
    have hr_pos : 0 < r := poleDist_pos_of_fst_pos hp_pos
    have hr_ne : poleDist z₀ p ≠ 0 := hr_pos.ne'
    have hr_sq : poleDist z₀ p ^ 2 = p.1 ^ 2 + (p.2 - z₀) ^ 2 := poleDist_sq z₀ p
    have hf_d := hf_at p hp
    have hα_d := hα_at p hp
    have hur : partialRho u p = partialRho g p + partialRho f p := by
      rw [partialRho_congr_open hB_open hu_eqOn hp]
      exact partialRho_add (hg_diff p hp.2) hf_d
    have huz : partialZ u p = partialZ g p + partialZ f p := by
      rw [partialZ_congr_open hB_open hu_eqOn hp]
      exact partialZ_add (hg_diff p hp.2) hf_d
    have hr_fst : HasDerivAt (fun x ↦ poleDist z₀ (x, p.2)) (p.1 / r) p.1 :=
      hasDerivAt_poleDist_fst (Or.inl hρ_ne)
    have hlog_fst : HasDerivAt (fun x ↦ -(1 / 2) * Real.log (poleDist z₀ (x, p.2)))
        (-(1 / 2) * ((p.1 / r) / r)) p.1 := (hr_fst.log hr_ne).const_mul (-(1 / 2))
    have hquot_fst : HasDerivAt (fun x ↦ (p.2 - z₀) / (2 * poleDist z₀ (x, p.2)))
        ((0 * (2 * r) - (p.2 - z₀) * (2 * (p.1 / r))) / (2 * r) ^ 2) p.1 :=
      (hasDerivAt_const p.1 (p.2 - z₀)).div (hr_fst.const_mul 2) (mul_ne_zero two_ne_zero hr_ne)
    have hS_fst : HasDerivAt (fun x ↦ S (x, p.2))
        (-(1 / 2) * ((p.1 / r) / r) +
          (s * ((0 * (2 * r) - (p.2 - z₀) * (2 * (p.1 / r))) / (2 * r) ^ 2) * (f p - f (0, z₀)) +
            s * ((p.2 - z₀) / (2 * r)) * partialRho f p)) p.1 :=
      hlog_fst.add ((hquot_fst.const_mul s).mul
        ((hasDerivAt_partialRho_slice hf_d).sub_const (f (0, z₀))))
    have hR_fst : HasDerivAt (fun x ↦ R (x, p.2))
        (partialRho α p - (-(1 / 2) * ((p.1 / r) / r) +
          (s * ((0 * (2 * r) - (p.2 - z₀) * (2 * (p.1 / r))) / (2 * r) ^ 2) * (f p - f (0, z₀)) +
            s * ((p.2 - z₀) / (2 * r)) * partialRho f p))) p.1 :=
      (hasDerivAt_partialRho_slice hα_d).sub hS_fst
    have hr_snd : HasDerivAt (fun y ↦ poleDist z₀ (p.1, y)) ((p.2 - z₀) / r) p.2 :=
      hasDerivAt_poleDist_snd (Or.inl hρ_ne)
    have hlog_snd : HasDerivAt (fun y ↦ -(1 / 2) * Real.log (poleDist z₀ (p.1, y)))
        (-(1 / 2) * (((p.2 - z₀) / r) / r)) p.2 := (hr_snd.log hr_ne).const_mul (-(1 / 2))
    have hquot_snd : HasDerivAt (fun y ↦ (y - z₀) / (2 * poleDist z₀ (p.1, y)))
        ((1 * (2 * r) - (p.2 - z₀) * (2 * ((p.2 - z₀) / r))) / (2 * r) ^ 2) p.2 :=
      ((hasDerivAt_id p.2).sub_const z₀).div (hr_snd.const_mul 2) (mul_ne_zero two_ne_zero hr_ne)
    have hS_snd : HasDerivAt (fun y ↦ S (p.1, y))
        (-(1 / 2) * (((p.2 - z₀) / r) / r) +
          (s * ((1 * (2 * r) - (p.2 - z₀) * (2 * ((p.2 - z₀) / r))) / (2 * r) ^ 2) *
              (f p - f (0, z₀)) +
            s * ((p.2 - z₀) / (2 * r)) * partialZ f p)) p.2 :=
      hlog_snd.add ((hquot_snd.const_mul s).mul
        ((hasDerivAt_partialZ_slice hf_d).sub_const (f (0, z₀))))
    have hR_snd : HasDerivAt (fun z ↦ R (p.1, z))
        (partialZ α p - (-(1 / 2) * (((p.2 - z₀) / r) / r) +
          (s * ((1 * (2 * r) - (p.2 - z₀) * (2 * ((p.2 - z₀) / r))) / (2 * r) ^ 2) *
              (f p - f (0, z₀)) +
            s * ((p.2 - z₀) / (2 * r)) * partialZ f p))) p.2 :=
      (hasDerivAt_partialZ_slice hα_d).sub hS_snd
    have hq := hquad p (hB_sub_W hp)
    have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hr_cube : poleDist z₀ p ^ 3 = poleDist z₀ p * (p.1 ^ 2 + (p.2 - z₀) ^ 2) := by
      rw [pow_succ, hr_sq]; ring
    constructor
    · rw [partialRho_def, hR_fst.deriv, hq.1, wp4AlphaRhoRhs_def, hur, huz,
        hg_r p hp.2, hg_z p hp.2]
      dsimp only [r]
      ring_nf
      field_simp [hρ_ne, hr_ne]
      ring_nf
      rw [hs_sq, hr_cube, hr_sq]; ring
    · rw [partialZ_def, hR_snd.deriv, hq.2, wp4AlphaZRhs_def, hur, huz,
        hg_r p hp.2, hg_z p hp.2]
      dsimp only [r]
      ring_nf
      field_simp [hρ_ne, hr_ne]
      ring_nf
      rw [hs_sq, hr_cube, hr_sq]; ring
  set K : ℝ := M / 2 + M + (δ / 2) * M ^ 2
  have hK : 0 ≤ K := by positivity
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hbd_R : ∀ p ∈ B, |partialRho R p| ≤ K ∧ |partialZ R p| ≤ K := by
    intro p hp
    have hp_pos : 0 < p.1 := hp.2
    set r := poleDist z₀ p
    have hr_pos : 0 < r := poleDist_pos_of_fst_pos hp_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hρ_le_r : p.1 ≤ r := by
      have := abs_fst_le_poleDist z₀ p; rwa [abs_of_pos hp_pos] at this
    have hz_le_r : |p.2 - z₀| ≤ r := abs_sub_le_poleDist z₀ p
    have hp_ball1 : p ∈ ball (0, z₀) δ₁ := ball_subset_ball (min_le_left _ _) hp.1
    obtain ⟨hr_bd, hz_bd, hlip_bd⟩ := hbd_f p hp_ball1
    have hρ_lt_δ : p.1 ≤ δ := by
      have hdist := hp.1
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero] at hdist
      have h1 : |p.1| < δ := lt_of_le_of_lt (le_max_left _ _) hdist
      rw [abs_of_pos hp_pos] at h1
      exact h1.le
    obtain ⟨hRr, hRz⟩ := hR_partials p hp
    have h_t1 : |p.1 / (2 * r) * partialZ f p| ≤ M / 2 := by
      rw [abs_mul, abs_div, abs_of_pos hp_pos, abs_of_pos (mul_pos two_pos hr_pos)]
      have hfrac : p.1 / (2 * r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos two_pos hr_pos) two_pos]; linarith
      linarith [mul_le_mul hfrac hz_bd (abs_nonneg _) (by norm_num)]
    have h_t1z : |-(p.1 / (2 * r)) * partialRho f p| ≤ M / 2 := by
      rw [abs_mul, abs_neg, abs_div, abs_of_pos hp_pos, abs_of_pos (mul_pos two_pos hr_pos)]
      have hfrac : p.1 / (2 * r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos two_pos hr_pos) two_pos]; linarith
      linarith [mul_le_mul hfrac hr_bd (abs_nonneg _) (by norm_num)]
    have h_t2 : |p.1 * (p.2 - z₀) / (2 * r ^ 3) * (f p - f (0, z₀))| ≤ M := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hp_pos,
        abs_of_pos (mul_pos two_pos (pow_pos hr_pos 3))]
      have hnum : p.1 * |p.2 - z₀| ≤ r * r :=
        mul_le_mul hρ_le_r hz_le_r (abs_nonneg _) hr_pos.le
      calc (p.1 * |p.2 - z₀|) / (2 * r ^ 3) * |f p - f (0, z₀)|
          ≤ ((r * r) / (2 * r ^ 3)) * (2 * M * r) :=
            mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hlip_bd (abs_nonneg _)
              (by positivity)
        _ = M := by field_simp [hr_ne]
    have h_t2z : |-(p.1 ^ 2 / (2 * r ^ 3) * (f p - f (0, z₀)))| ≤ M := by
      rw [abs_neg, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hp_pos),
        abs_of_pos (mul_pos two_pos (pow_pos hr_pos 3))]
      have hnum : p.1 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hp_pos.le hρ_le_r 2
      calc p.1 ^ 2 / (2 * r ^ 3) * |f p - f (0, z₀)|
          ≤ (r ^ 2 / (2 * r ^ 3)) * (2 * M * r) :=
            mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hlip_bd (abs_nonneg _)
              (by positivity)
        _ = M := by field_simp [hr_ne]
    have h_t3r : |(p.1 / 4) * (partialRho f p ^ 2 - partialZ f p ^ 2)| ≤ (δ / 2) * M ^ 2 := by
      rw [abs_mul, abs_of_pos (div_pos hp_pos (by norm_num))]
      have hsq : |partialRho f p ^ 2 - partialZ f p ^ 2| ≤ 2 * M ^ 2 := by
        calc |partialRho f p ^ 2 - partialZ f p ^ 2|
            ≤ |partialRho f p ^ 2| + |partialZ f p ^ 2| := abs_sub _ _
          _ = |partialRho f p| ^ 2 + |partialZ f p| ^ 2 := by rw [abs_pow, abs_pow]
          _ ≤ M ^ 2 + M ^ 2 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hr_bd 2)
                (pow_le_pow_left₀ (abs_nonneg _) hz_bd 2)
          _ = 2 * M ^ 2 := by ring
      calc (p.1 / 4) * |partialRho f p ^ 2 - partialZ f p ^ 2|
          ≤ (δ / 4) * (2 * M ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hρ_lt_δ (by norm_num)) hsq (abs_nonneg _)
              (by positivity)
        _ = (δ / 2) * M ^ 2 := by ring
    have h_t3z : |(p.1 / 2) * partialRho f p * partialZ f p| ≤ (δ / 2) * M ^ 2 := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (half_pos hp_pos)]
      calc (p.1 / 2) * (|partialRho f p| * |partialZ f p|)
          ≤ (δ / 2) * (M * M) :=
            mul_le_mul (div_le_div_of_nonneg_right hρ_lt_δ two_pos.le)
              (mul_le_mul hr_bd hz_bd (abs_nonneg _) hM) (by positivity) (by positivity)
        _ = (δ / 2) * M ^ 2 := by ring
    constructor
    · rw [hRr]
      calc |s * (p.1 / (2 * r) * partialZ f p +
                p.1 * (p.2 - z₀) / (2 * r ^ 3) * (f p - f (0, z₀))) +
              p.1 / 4 * (partialRho f p ^ 2 - partialZ f p ^ 2)|
          ≤ |s * (p.1 / (2 * r) * partialZ f p +
                p.1 * (p.2 - z₀) / (2 * r ^ 3) * (f p - f (0, z₀)))| +
              |p.1 / 4 * (partialRho f p ^ 2 - partialZ f p ^ 2)| := abs_add_le _ _
        _ = |s| * |p.1 / (2 * r) * partialZ f p +
                p.1 * (p.2 - z₀) / (2 * r ^ 3) * (f p - f (0, z₀))| +
              |p.1 / 4 * (partialRho f p ^ 2 - partialZ f p ^ 2)| := by rw [abs_mul]
        _ ≤ 1 * (M / 2 + M) + (δ / 2) * M ^ 2 := by
            rw [hs_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add h_t1 h_t2)) zero_le_one) h_t3r
        _ = K := by ring
    · rw [hRz]
      have hneg : |-(p.1 / (2 * r)) * partialRho f p -
            p.1 ^ 2 / (2 * r ^ 3) * (f p - f (0, z₀))| ≤ M / 2 + M := by
        simpa [sub_eq_add_neg] using (abs_add_le _ _).trans (add_le_add h_t1z h_t2z)
      calc |s * (-(p.1 / (2 * r)) * partialRho f p - p.1 ^ 2 / (2 * r ^ 3) * (f p - f (0, z₀))) +
              p.1 / 2 * partialRho f p * partialZ f p|
          ≤ |s * (-(p.1 / (2 * r)) * partialRho f p -
                p.1 ^ 2 / (2 * r ^ 3) * (f p - f (0, z₀)))| +
              |p.1 / 2 * partialRho f p * partialZ f p| := abs_add_le _ _
        _ = |s| * |-(p.1 / (2 * r)) * partialRho f p -
                p.1 ^ 2 / (2 * r ^ 3) * (f p - f (0, z₀))| +
              |p.1 / 2 * partialRho f p * partialZ f p| := by rw [abs_mul]
        _ ≤ 1 * (M / 2 + M) + (δ / 2) * M ^ 2 := by
            rw [hs_abs]; exact add_le_add (mul_le_mul_of_nonneg_left hneg zero_le_one) h_t3z
        _ = K := by ring
  obtain ⟨c, err, herr_cont, hR_ev⟩ :=
    exists_continuous_extension_of_bounded_partials hδ hK hdiff_R hbd_R
  refine ⟨c, err, herr_cont, hR_ev.mono fun p hp hρ ↦ ?_⟩
  have hRp := hp hρ
  dsimp only [R, S] at hRp; linarith

/-- Horizon north-pole $\alpha$ expansion: for a 4D vacuum solution `(u, α)` on
`meridionalHalfPlane` with $u = G_{\{z > z_n\}} + \hat{u}_n$ near $(0, z_n)$ and $\hat{u}_n$
of class $C^1$ on a neighborhood of $(0, z_n)$,
$$\alpha = -\frac{1}{2}\log r_{z_n} + \frac{z - z_n}{2 r_{z_n}}(\hat{u}_n - \hat{u}_n(0, z_n)) +
c_n + \mathrm{err}_n.$$ -/
theorem wp4_alpha_expansion_horizon_north {u α uHatN : ℝ × ℝ → ℝ} {z_n : ℝ}
    {U : Set (ℝ × ℝ)} (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hU : U ∈ 𝓝 (0, z_n))
    (huN : ContDiffOn ℝ 1 uHatN U)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 → u p = upperRayGreen z_n p + uHatN p) :
    ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_n), ContinuousOn errN W) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_n p) +
          ((p.2 - z_n) / (2 * poleDist z_n p)) * (uHatN p - uHatN (0, z_n)) + c_n + errN p := by
  rcases (isWp4VacuumOn_def _ _ _).mp hvac with ⟨_, hα_cd, _, hquad⟩
  have h1 := wp4_alpha_expansion_of_quadrature (u := u) (α := α) (g := upperRayGreen z_n)
    (f := uHatN) (z₀ := z_n) (s := 1) (U := U) (W := Set.univ) (Or.inl rfl) hU univ_mem huN
    ((hα_cd.of_le one_le_two).mono Set.inter_subset_right) (fun p hp ↦ hquad p hp.2)
    (fun p hp ↦ by
      rw [partialRho_upperRayGreen hp]
      have hρ : p.1 ≠ 0 := hp.ne'
      have hr : poleDist z_n p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
      field_simp)
    (fun p hp ↦ by rw [partialZ_upperRayGreen hp])
    (fun p hp ↦ ((contDiffOn_upperRayGreen z_n (n := 1)).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero)
    huN_eq
  simpa using h1

/-- Horizon south-pole $\alpha$ expansion: for a 4D vacuum solution `(u, α)` on
`meridionalHalfPlane` with $u = G_{\{z < z_s\}} + \hat{u}_s$ near $(0, z_s)$ and $\hat{u}_s$
of class $C^1$ on a neighborhood of $(0, z_s)$,
$$\alpha = -\frac{1}{2}\log r_{z_s} - \frac{z - z_s}{2 r_{z_s}}(\hat{u}_s - \hat{u}_s(0, z_s)) +
c_s + \mathrm{err}_s.$$ -/
theorem wp4_alpha_expansion_horizon_south {u α uHatS : ℝ × ℝ → ℝ} {z_s : ℝ}
    {V : Set (ℝ × ℝ)} (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hV : V ∈ 𝓝 (0, z_s))
    (huS : ContDiffOn ℝ 1 uHatS V)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 → u p = lowerRayGreen z_s p + uHatS p) :
    ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_s), ContinuousOn errS W) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = -(1 / 2) * Real.log (poleDist z_s p) -
          ((p.2 - z_s) / (2 * poleDist z_s p)) * (uHatS p - uHatS (0, z_s)) + c_s + errS p := by
  rcases (isWp4VacuumOn_def _ _ _).mp hvac with ⟨_, hα_cd, _, hquad⟩
  obtain ⟨c_s, errS, herr, hev⟩ := wp4_alpha_expansion_of_quadrature (u := u) (α := α)
    (g := lowerRayGreen z_s) (f := uHatS) (z₀ := z_s) (s := -1) (U := V) (W := Set.univ)
    (Or.inr rfl) hV univ_mem huS
    ((hα_cd.of_le one_le_two).mono Set.inter_subset_right) (fun p hp ↦ hquad p hp.2)
    (fun p hp ↦ by
      rw [partialRho_lowerRayGreen hp]
      have hρ : p.1 ≠ 0 := hp.ne'
      have hr : poleDist z_s p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
      field_simp; ring)
    (fun p hp ↦ by rw [partialZ_lowerRayGreen hp]; ring)
    (fun p hp ↦ ((contDiffOn_lowerRayGreen z_s (n := 1)).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero)
    huS_eq
  refine ⟨c_s, errS, herr, hev.mono fun p hp hρ ↦ ?_⟩
  linarith [hp hρ]

private theorem wp4_alpha_expansion_nms_aux {u α g f : ℝ × ℝ → ℝ} {z₀ s : ℝ}
    {U : Set (ℝ × ℝ)} (hs : s = 1 ∨ s = -1)
    (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hU : U ∈ 𝓝 (0, z₀))
    (hf : ContDiffOn ℝ 1 f U)
    (hg_cd : ContDiffOn ℝ 1 g meridionalHalfPlane)
    (hg_r : ∀ p ∈ meridionalHalfPlane,
      partialRho g p = 1 / p.1 + s * (p.2 - z₀) / (p.1 * poleDist z₀ p))
    (hg_z : ∀ p ∈ meridionalHalfPlane, partialZ g p = -s / poleDist z₀ p)
    (hu_eq : ∀ᶠ p in 𝓝 (0, z₀), 0 < p.1 → u p = zAxisGreen p + g p + f p) :
    ∃ c : ℝ, ∃ err : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z₀), ContinuousOn err W) ∧
      ∀ᶠ p in 𝓝 (0, z₀), 0 < p.1 →
        α p = g p + f p - (1 / 2) * Real.log (poleDist z₀ p) +
          s * ((p.2 - z₀) / (2 * poleDist z₀ p)) * (f p - f (0, z₀)) + c + err p := by
  rcases (isWp4VacuumOn_def _ _ _).mp hvac with ⟨_, hα_cd, _, hquad⟩
  let w : ℝ × ℝ → ℝ := fun p ↦ g p + f p
  let α' : ℝ × ℝ → ℝ := fun p ↦ α p - w p
  let V_eq : Set (ℝ × ℝ) := interior {p | 0 < p.1 → u p = zAxisGreen p + g p + f p}
  let W : Set (ℝ × ℝ) := interior U ∩ V_eq
  have hW : W ∈ 𝓝 (0, z₀) :=
    Filter.inter_mem (interior_mem_nhds.mpr hU) (interior_mem_nhds.mpr hu_eq)
  have hW_open : IsOpen W := isOpen_interior.inter isOpen_interior
  have hWm_open : IsOpen (W ∩ meridionalHalfPlane) := hW_open.inter isOpen_meridionalHalfPlane
  have hf_W : ContDiffOn ℝ 1 f W := hf.mono (fun _ hp ↦ interior_subset hp.1)
  have hw_cd : ContDiffOn ℝ 1 w (W ∩ meridionalHalfPlane) :=
    (hg_cd.mono Set.inter_subset_right).add (hf_W.mono Set.inter_subset_left)
  have hα'_cd : ContDiffOn ℝ 1 α' (W ∩ meridionalHalfPlane) :=
    ((hα_cd.of_le one_le_two).mono Set.inter_subset_right).sub hw_cd
  have hquad' : ∀ p ∈ W ∩ meridionalHalfPlane,
      partialRho α' p = wp4AlphaRhoRhs w p ∧ partialZ α' p = wp4AlphaZRhs w p := by
    intro p hp
    have hp_pos : 0 < p.1 := hp.2
    have hρ_ne : p.1 ≠ 0 := hp_pos.ne'
    have hw_d : DifferentiableAt ℝ w p :=
      (hw_cd.contDiffAt (hWm_open.mem_nhds hp)).differentiableAt one_ne_zero
    have hα_d : DifferentiableAt ℝ α p :=
      ((hα_cd.of_le one_le_two).contDiffAt
        (isOpen_meridionalHalfPlane.mem_nhds hp.2)).differentiableAt one_ne_zero
    have hu_r : (fun r ↦ u (r, p.2)) =ᶠ[𝓝 p.1] fun r ↦ 2 * Real.log r + w (r, p.2) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hWm_open.mem_nhds hp)] with r hr
      have h1 : u (r, p.2) = zAxisGreen (r, p.2) + g (r, p.2) + f (r, p.2) :=
        interior_subset hr.1.2 hr.2
      rw [zAxisGreen_apply] at h1
      dsimp only [w]; linarith
    have hu_z : (fun z ↦ u (p.1, z)) =ᶠ[𝓝 p.2] fun z ↦ 2 * Real.log p.1 + w (p.1, z) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hWm_open.mem_nhds hp)] with z hz
      have h1 : u (p.1, z) = zAxisGreen (p.1, z) + g (p.1, z) + f (p.1, z) :=
        interior_subset hz.1.2 hz.2
      rw [zAxisGreen_apply] at h1
      dsimp only [w]; linarith
    have hur : partialRho u p = 2 / p.1 + partialRho w p := by
      have hd : HasDerivAt (fun r ↦ 2 * Real.log r + w (r, p.2))
          (2 / p.1 + partialRho w p) p.1 := by
        simpa [div_eq_mul_inv] using
          ((Real.hasDerivAt_log hρ_ne).const_mul 2).fun_add (hasDerivAt_partialRho_slice hw_d)
      rw [partialRho_def, hu_r.deriv_eq, hd.deriv]
    have huz : partialZ u p = partialZ w p := by
      have hd : HasDerivAt (fun z ↦ 2 * Real.log p.1 + w (p.1, z)) (partialZ w p) p.2 := by
        simpa using (hasDerivAt_const p.2 (2 * Real.log p.1)).fun_add
          (hasDerivAt_partialZ_slice hw_d)
      rw [partialZ_def, hu_z.deriv_eq, hd.deriv]
    have hα'_r : partialRho α' p = partialRho α p - partialRho w p := by
      rw [partialRho_def]
      exact ((hasDerivAt_partialRho_slice hα_d).sub (hasDerivAt_partialRho_slice hw_d)).deriv
    have hα'_z : partialZ α' p = partialZ α p - partialZ w p := by
      rw [partialZ_def]
      exact ((hasDerivAt_partialZ_slice hα_d).sub (hasDerivAt_partialZ_slice hw_d)).deriv
    have hq := hquad p hp.2
    constructor
    · rw [hα'_r, hq.1, wp4AlphaRhoRhs_def, wp4AlphaRhoRhs_def, hur, huz]
      field_simp [hρ_ne]; ring
    · rw [hα'_z, hq.2, wp4AlphaZRhs_def, wp4AlphaZRhs_def, hur, huz]
      field_simp [hρ_ne]; ring
  obtain ⟨c, err, herr, hα'_ev⟩ := wp4_alpha_expansion_of_quadrature hs hU hW hf hα'_cd
    hquad' hg_r hg_z
    (fun p hp ↦ (hg_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt
      one_ne_zero)
    (Eventually.of_forall fun _ _ ↦ rfl)
  refine ⟨c, err, herr, hα'_ev.mono fun p hp hρ ↦ ?_⟩
  have h1 := hp hρ
  dsimp only [α'] at h1; linarith

/-- NMS north-pole $\alpha$ expansion: for a 4D vacuum solution `(u, α)` on `meridionalHalfPlane`
with $u = 2\log\rho + G_{\{z < z_n\}} + \tilde{u}_n$ near $(0, z_n)$ and $\tilde{u}_n$ of class
$C^1$ on a neighborhood of $(0, z_n)$,
$$\alpha = G_{\{z < z_n\}} + \tilde{u}_n - \frac{1}{2}\log r_{z_n} -
\frac{z - z_n}{2 r_{z_n}}(\tilde{u}_n - \tilde{u}_n(0, z_n)) + c_n + \mathrm{err}_n.$$ -/
theorem wp4_alpha_expansion_nms_north {u α uTildeN : ℝ × ℝ → ℝ} {z_n : ℝ}
    {U : Set (ℝ × ℝ)} (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hU : U ∈ 𝓝 (0, z_n))
    (huN : ContDiffOn ℝ 1 uTildeN U)
    (huN_eq : ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
      u p = zAxisGreen p + lowerRayGreen z_n p + uTildeN p) :
    ∃ c_n : ℝ, ∃ errN : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_n), ContinuousOn errN W) ∧
      ∀ᶠ p in 𝓝 (0, z_n), 0 < p.1 →
        α p = lowerRayGreen z_n p + uTildeN p - (1 / 2) * Real.log (poleDist z_n p) -
          ((p.2 - z_n) / (2 * poleDist z_n p)) * (uTildeN p - uTildeN (0, z_n)) + c_n + errN p := by
  obtain ⟨c_n, errN, herr, hev⟩ := wp4_alpha_expansion_nms_aux (u := u) (α := α)
    (g := lowerRayGreen z_n) (f := uTildeN) (z₀ := z_n) (s := -1) (Or.inr rfl) hvac hU huN
    (contDiffOn_lowerRayGreen z_n)
    (fun p hp ↦ by
      rw [partialRho_lowerRayGreen hp]
      have hρ : p.1 ≠ 0 := hp.ne'
      have hr : poleDist z_n p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
      field_simp; ring)
    (fun p hp ↦ by rw [partialZ_lowerRayGreen hp]; ring)
    huN_eq
  refine ⟨c_n, errN, herr, hev.mono fun p hp hρ ↦ ?_⟩
  linarith [hp hρ]

/-- NMS south-pole $\alpha$ expansion: for a 4D vacuum solution `(u, α)` on `meridionalHalfPlane`
with $u = 2\log\rho + G_{\{z > z_s\}} + \tilde{u}_s$ near $(0, z_s)$ and $\tilde{u}_s$ of class
$C^1$ on a neighborhood of $(0, z_s)$,
$$\alpha = G_{\{z > z_s\}} + \tilde{u}_s - \frac{1}{2}\log r_{z_s} +
\frac{z - z_s}{2 r_{z_s}}(\tilde{u}_s - \tilde{u}_s(0, z_s)) + c_s + \mathrm{err}_s.$$ -/
theorem wp4_alpha_expansion_nms_south {u α uTildeS : ℝ × ℝ → ℝ} {z_s : ℝ}
    {V : Set (ℝ × ℝ)} (hvac : IsWp4VacuumOn meridionalHalfPlane u α) (hV : V ∈ 𝓝 (0, z_s))
    (huS : ContDiffOn ℝ 1 uTildeS V)
    (huS_eq : ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
      u p = zAxisGreen p + upperRayGreen z_s p + uTildeS p) :
    ∃ c_s : ℝ, ∃ errS : ℝ × ℝ → ℝ, (∃ W ∈ 𝓝 (0, z_s), ContinuousOn errS W) ∧
      ∀ᶠ p in 𝓝 (0, z_s), 0 < p.1 →
        α p = upperRayGreen z_s p + uTildeS p - (1 / 2) * Real.log (poleDist z_s p) +
          ((p.2 - z_s) / (2 * poleDist z_s p)) * (uTildeS p - uTildeS (0, z_s)) + c_s + errS p := by
  simpa using wp4_alpha_expansion_nms_aux (u := u) (α := α)
    (g := upperRayGreen z_s) (f := uTildeS) (z₀ := z_s) (s := 1) (Or.inl rfl) hvac hV huS
    (contDiffOn_upperRayGreen z_s)
    (fun p hp ↦ by
      rw [partialRho_upperRayGreen hp]
      have hρ : p.1 ≠ 0 := hp.ne'
      have hr : poleDist z_s p ≠ 0 := (poleDist_pos_of_fst_pos hp).ne'
      field_simp)
    (fun p hp ↦ by rw [partialZ_upperRayGreen hp])
    huS_eq

/-- Uniform decay of $\rho\,\partial_\rho f(\rho, z)\,\partial_z f(\rho, z) \to 0$ as
$\rho \to 0^+$ across compact subintervals $[z_s + \varepsilon, z_n - \varepsilon]$ of an open
rod $\{0\} \times (z_s, z_n)$ whenever $f$ is $C^1$ on an open neighborhood $W$ of the rod. -/
theorem wp4_unif_rod_decay_of_contDiffOn {f : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} {z_s z_n : ℝ}
    (hW : IsOpen W) (hsub : ∀ z ∈ Ioo z_s z_n, ((0 : ℝ), z) ∈ W) (hf : ContDiffOn ℝ 1 f W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (z_s + ε) (z_n - ε),
        |ρ * partialRho f (ρ, z) * partialZ f (ρ, z)| ≤ E ρ := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨δ, hδ, M, hM, hbd⟩ := exists_unif_rod_bound_of_contDiffOn hW hsub hf hε
  refine ⟨fun ρ ↦ ρ * M ^ 2, ?_, ?_⟩
  · have ht : Tendsto (fun ρ : ℝ ↦ ρ * M ^ 2) (𝓝[>] 0) (𝓝 (0 * M ^ 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_id : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝 0) (𝓝 0)).mul tendsto_const_nhds)
    simpa using ht
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ z hz
    obtain ⟨hr, hz_bd⟩ := hbd ρ hρ z hz
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos hρ.1]
    calc ρ * (|partialRho f (ρ, z)| * |partialZ f (ρ, z)|)
        ≤ ρ * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hr hz_bd (abs_nonneg _) hM) hρ.1.le
      _ = ρ * M ^ 2 := by ring

end PoleExpansions

end Papers.arxiv_2105_13260
