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

public import Papers.arxiv_2105_13260.WeylPapapetrou5D
public import Papers.arxiv_2105_13260.MultiRodPotentials
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 5D Logarithmic Angle Defects, Force of Axis Struts, and Multi-Rod Superposition Vacuum

Logarithmic angle defects on $(1, 0)$ and $(0, 1)$ axis rods and their constancy under the 5D
vacuum quadrature system, Gauss–Bonnet derivation and non-constancy of the 5D axis strut force,
and vacuum Einstein verification with vanishing semi-infinite north/south angle defects for general
asymptotically flat 5D multi-rod superpositions.

## Main declarations

- **5D logarithmic angle defects & constancy**: `wp5AngleDefectExpr10`, `wp5AngleDefectExpr01`,
  `HasWp5LogAngleDefect10At`, `HasWp5LogAngleDefect01At`, `partialZ_wp5AngleDefectExpr10_eq`,
  `partialZ_wp5AngleDefectExpr01_eq`, `tendsto_wp5AngleDefectExpr10_sub_of_vacuum`,
  `hasWp5LogAngleDefect10At_of_vacuum`, `tendsto_wp5AngleDefectExpr01_sub_of_vacuum`,
  `hasWp5LogAngleDefect01At_of_vacuum`.
- **5D axis strut force**: `wp5DiscGeodesicCurv`, `wp5DiscBoundaryLength`,
  `wp5IntegratedGeodesicCurv`, `wp5GaussBonnetDefect`, `tendsto_wp5GaussBonnetDefect`,
  `wp5StressMeasure11`, `wp5AxisForce10`, `wp5AxisForce01`, `wp5AxisForce10_eq_zero_iff`,
  `wp5AxisForce01_eq_zero_iff`, `wp5AxisForce10_pos_iff`, `wp5AxisForce10_lt_zero_iff`,
  `wp5AxisForce10_ne_of_ne`.
- **5D multi-rod superposition vacuum**: `isWp5VacuumOn_wp5RayCombo`,
  `hasWp5LogAngleDefect10At_wp5RayCombo_north`, `hasWp5LogAngleDefect01At_wp5RayCombo_south`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- ``, ``: $(1, 0)$ and $(0, 1)$ logarithmic angle defects and constancy.
- ``, ``, ``, ``: force of axis struts in 5D.
- `` (first paragraph), `` (lines 1288–1290): general 5D multi-rod
  superposition vacuum spacetimes and vanishing north/south semi-infinite rod defects.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. 5D Logarithmic Angle Defects and Constancy Along Axis Rods -/

section AngleDefects

/-- Logarithmic angle defect expression $\log \rho + \alpha(\rho, z) - \frac{1}{2} u(\rho, z)$
associated with a $(1, 0)$ axis rod. -/
noncomputable def wp5AngleDefectExpr10 (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log p.1 + α p - (1 / 2) * u p

theorem wp5AngleDefectExpr10_def (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5AngleDefectExpr10 u α p = Real.log p.1 + α p - (1 / 2) * u p := by rfl

/-- When $u(\rho, z) = 2 \log \rho + \bar{u}(\rho, z)$, the $(1, 0)$ logarithmic angle defect
expression simplifies to $\alpha(\rho, z) - \frac{1}{2} \bar{u}(\rho, z)$. -/
theorem wp5AngleDefectExpr10_eq_of_two_log_add {u uBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : u p = 2 * Real.log p.1 + uBar p) :
    wp5AngleDefectExpr10 u α p = α p - (1 / 2) * uBar p := by
  rw [wp5AngleDefectExpr10_def, hu]; ring

/-- Logarithmic angle defect expression $\log \rho + \alpha(\rho, z) - \frac{1}{2} v(\rho, z)$
associated with a $(0, 1)$ axis rod. -/
noncomputable def wp5AngleDefectExpr01 (v α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log p.1 + α p - (1 / 2) * v p

theorem wp5AngleDefectExpr01_def (v α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5AngleDefectExpr01 v α p = Real.log p.1 + α p - (1 / 2) * v p := by rfl

/-- When $v(\rho, z) = 2 \log \rho + \bar{v}(\rho, z)$, the $(0, 1)$ logarithmic angle defect
expression simplifies to $\alpha(\rho, z) - \frac{1}{2} \bar{v}(\rho, z)$. -/
theorem wp5AngleDefectExpr01_eq_of_two_log_add {v vBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hv : v p = 2 * Real.log p.1 + vBar p) :
    wp5AngleDefectExpr01 v α p = α p - (1 / 2) * vBar p := by
  rw [wp5AngleDefectExpr01_def, hv]; ring

/-- Predicate asserting that $(u, \alpha)$ has $(1, 0)$ logarithmic angle defect $b$ at $(0, z_0)$,
meaning $\lim_{\rho \to 0^+} (\log \rho + \alpha(\rho, z_0) - \frac{1}{2} u(\rho, z_0)) = b$. -/
def HasWp5LogAngleDefect10At (u α : ℝ × ℝ → ℝ) (z₀ b : ℝ) : Prop :=
  Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z₀)) (𝓝[>] 0) (𝓝 b)

theorem hasWp5LogAngleDefect10At_iff (u α : ℝ × ℝ → ℝ) (z₀ b : ℝ) :
    HasWp5LogAngleDefect10At u α z₀ b ↔
      Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z₀)) (𝓝[>] 0) (𝓝 b) := by rfl

/-- Predicate asserting that $(v, \alpha)$ has $(0, 1)$ logarithmic angle defect $b$ at $(0, z_0)$,
meaning $\lim_{\rho \to 0^+} (\log \rho + \alpha(\rho, z_0) - \frac{1}{2} v(\rho, z_0)) = b$. -/
def HasWp5LogAngleDefect01At (v α : ℝ × ℝ → ℝ) (z₀ b : ℝ) : Prop :=
  Tendsto (fun ρ ↦ wp5AngleDefectExpr01 v α (ρ, z₀)) (𝓝[>] 0) (𝓝 b)

theorem hasWp5LogAngleDefect01At_iff (v α : ℝ × ℝ → ℝ) (z₀ b : ℝ) :
    HasWp5LogAngleDefect01At v α z₀ b ↔
      Tendsto (fun ρ ↦ wp5AngleDefectExpr01 v α (ρ, z₀)) (𝓝[>] 0) (𝓝 b) := by rfl

/-- Under the 5D axial quadrature equation $\alpha_z = Q_5(u, v)$ and the $(1, 0)$ axis rod
decomposition $u_\rho = 2 / \rho + \bar{u}_\rho$, $u_z = \bar{u}_z$, the $1 / \rho$ singular terms
cancel identically in $\partial_z (\log \rho + \alpha - \frac{1}{2} u)$, leaving an $O(\rho)$
remainder. -/
theorem partialZ_wp5AngleDefectExpr10_eq {u uBar v α : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p.1 ≠ 0) (hu_z : DifferentiableAt ℝ (fun w ↦ u (p.1, w)) p.2)
    (hα_z : DifferentiableAt ℝ (fun w ↦ α (p.1, w)) p.2)
    (hu_rho : partialRho u p = 2 / p.1 + partialRho uBar p)
    (hu_dz : partialZ u p = partialZ uBar p)
    (hα_dz : partialZ α p = wp5AlphaZRhs u v p) :
    partialZ (wp5AngleDefectExpr10 u α) p =
      (p.1 / 4) * (2 * partialRho uBar p * partialZ uBar p +
        2 * partialRho v p * partialZ v p +
        partialRho uBar p * partialZ v p +
        partialZ uBar p * partialRho v p) := by
  have hd : HasDerivAt (fun w ↦ wp5AngleDefectExpr10 u α (p.1, w))
      (0 + partialZ α p - (1 / 2) * partialZ u p) p.2 := by
    have hα_hd : HasDerivAt (fun w ↦ α (p.1, w)) (partialZ α p) p.2 := by
      rw [partialZ_def]; exact hα_z.hasDerivAt
    have hu_hd : HasDerivAt (fun w ↦ u (p.1, w)) (partialZ u p) p.2 := by
      rw [partialZ_def]; exact hu_z.hasDerivAt
    exact (((hasDerivAt_const p.2 (Real.log p.1)).fun_add hα_hd).fun_sub
      (hu_hd.const_mul (1 / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (wp5AngleDefectExpr10_def u α (p.1, w)).symm)
  rw [partialZ_def (wp5AngleDefectExpr10 u α), hd.deriv, hα_dz, wp5AlphaZRhs_def, hu_rho, hu_dz]
  field_simp [hp]; ring

/-- Under the 5D axial quadrature equation $\alpha_z = Q_5(u, v)$ and the $(0, 1)$ axis rod
decomposition $v_\rho = 2 / \rho + \bar{v}_\rho$, $v_z = \bar{v}_z$, the $1 / \rho$ singular terms
cancel identically in $\partial_z (\log \rho + \alpha - \frac{1}{2} v)$, leaving an $O(\rho)$
remainder. -/
theorem partialZ_wp5AngleDefectExpr01_eq {u v vBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p.1 ≠ 0) (hv_z : DifferentiableAt ℝ (fun w ↦ v (p.1, w)) p.2)
    (hα_z : DifferentiableAt ℝ (fun w ↦ α (p.1, w)) p.2)
    (hv_rho : partialRho v p = 2 / p.1 + partialRho vBar p)
    (hv_dz : partialZ v p = partialZ vBar p)
    (hα_dz : partialZ α p = wp5AlphaZRhs u v p) :
    partialZ (wp5AngleDefectExpr01 v α) p =
      (p.1 / 4) * (2 * partialRho vBar p * partialZ vBar p +
        2 * partialRho u p * partialZ u p +
        partialRho vBar p * partialZ u p +
        partialZ vBar p * partialRho u p) := by
  exact partialZ_wp5AngleDefectExpr10_eq hp hv_z hα_z hv_rho hv_dz
    (hα_dz.trans (wp5AlphaZRhs_comm u v p))

/-- Along any open convex $(1, 0)$ axis rod interval $s \subseteq \mathbb{R}$ of a 5D vacuum
solution $(u, v, \alpha)$ on which $u = 2 \log \rho + \bar{u}$ and $\bar{u}, v$ extend
$C^1$-smoothly across $(-\delta, \delta) \times s$, the difference of $(1, 0)$ angle defect
expressions at any two points $z_0, z \in s$ converges to $0$ as $\rho \to 0^+$. -/
theorem tendsto_wp5AngleDefectExpr10_sub_of_vacuum {u uBar v α : ℝ × ℝ → ℝ} {s : Set ℝ} {δ : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hδ : 0 < δ)
    (hu : ∀ w ∈ s, ∀ ρ > 0, u (ρ, w) = 2 * Real.log ρ + uBar (ρ, w))
    (huBar_cd : ContDiffOn ℝ 1 uBar (Ioo (-δ) δ ×ˢ s))
    (hv_cd : ContDiffOn ℝ 1 v (Ioo (-δ) δ ×ˢ s))
    {z₀ z : ℝ} (hz₀ : z₀ ∈ s) (hz : z ∈ s) :
    Tendsto (fun ρ ↦ wp5AngleDefectExpr10 u α (ρ, z) - wp5AngleDefectExpr10 u α (ρ, z₀))
      (𝓝[>] 0) (𝓝 0) := by
  rw [isWp5VacuumOn_def] at hvac
  rcases hvac with ⟨hu_cd, _, hα_cd, _, _, hquad⟩
  have hΩ_open : IsOpen (Ioo (-δ) δ ×ˢ s) := isOpen_Ioo.prod hs_open
  have hJ_sub : uIcc z₀ z ⊆ s := by
    intro w hw; rw [mem_uIcc] at hw
    rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · exact hs_conv.ordConnected.out hz₀ hz ⟨hw1, hw2⟩
    · exact hs_conv.ordConnected.out hz hz₀ ⟨hw1, hw2⟩
  set K : Set (ℝ × ℝ) := Icc 0 (δ / 2) ×ˢ uIcc z₀ z
  have hK_sub : K ⊆ Ioo (-δ) δ ×ˢ s := fun q hq ↦
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hJ_sub hq.2⟩
  let G : ℝ × ℝ → ℝ := fun q ↦
    2 * partialRho uBar q * partialZ uBar q + 2 * partialRho v q * partialZ v q +
      partialRho uBar q * partialZ v q + partialZ uBar q * partialRho v q
  have hG_cont : ContinuousOn G K := by
    refine ContinuousOn.mono ?_ hK_sub
    intro q hq
    have hu_at := huBar_cd.contDiffAt (hΩ_open.mem_nhds hq)
    have hv_at := hv_cd.contDiffAt (hΩ_open.mem_nhds hq)
    have h1 := (contDiffAt_partialRho (m := 0) hu_at (by norm_num)).continuousAt
    have h2 := (contDiffAt_partialZ (m := 0) hu_at (by norm_num)).continuousAt
    have h3 := (contDiffAt_partialRho (m := 0) hv_at (by norm_num)).continuousAt
    have h4 := (contDiffAt_partialZ (m := 0) hv_at (by norm_num)).continuousAt
    exact (((((continuousAt_const.mul h1).mul h2).add
      ((continuousAt_const.mul h3).mul h4)).add (h1.mul h4)).add (h2.mul h3)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hG_cont
  set M := max C 0
  have h_bound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      |wp5AngleDefectExpr10 u α (ρ, z) - wp5AngleDefectExpr10 u α (ρ, z₀)| ≤
        (ρ / 4) * M * |z - z₀| := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ρ ⟨hρ_pos, hρ_lt⟩
    have hd_slice : ∀ w ∈ uIcc z₀ z,
        HasDerivAt (fun y ↦ wp5AngleDefectExpr10 u α (ρ, y))
          ((ρ / 4) * G (ρ, w)) w := by
      intro w hw
      have hw_s : w ∈ s := hJ_sub hw
      have hp_mem : (ρ, w) ∈ meridionalHalfPlane := hρ_pos
      have hp_Ω : (ρ, w) ∈ Ioo (-δ) δ ×ˢ s := ⟨⟨by linarith, by linarith⟩, hw_s⟩
      have hu_diff : DifferentiableAt ℝ u (ρ, w) :=
        (hu_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp_mem)).differentiableAt
          (by norm_num)
      have hα_diff : DifferentiableAt ℝ α (ρ, w) :=
        (hα_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp_mem)).differentiableAt
          (by norm_num)
      have huBar_diff : DifferentiableAt ℝ uBar (ρ, w) :=
        (huBar_cd.contDiffAt (hΩ_open.mem_nhds hp_Ω)).differentiableAt one_ne_zero
      have hu_rho : partialRho u (ρ, w) = 2 / ρ + partialRho uBar (ρ, w) := by
        have hev : (fun r ↦ u (r, w)) =ᶠ[𝓝 ρ] fun r ↦ 2 * Real.log r + uBar (r, w) := by
          filter_upwards [Ioi_mem_nhds hρ_pos] with r hr; exact hu w hw_s r hr
        rw [partialRho_def, hev.deriv_eq]
        exact (((Real.hasDerivAt_log hρ_pos.ne').const_mul 2).fun_add
          (hasDerivAt_partialRho_slice huBar_diff)).deriv.trans (by ring)
      have hu_dz : partialZ u (ρ, w) = partialZ uBar (ρ, w) := by
        have hev : (fun y ↦ u (ρ, y)) =ᶠ[𝓝 w] fun y ↦ 2 * Real.log ρ + uBar (ρ, y) := by
          filter_upwards [hs_open.mem_nhds hw_s] with y hy; exact hu y hy ρ hρ_pos
        rw [partialZ_def, hev.deriv_eq]
        simpa using ((hasDerivAt_const w (2 * Real.log ρ)).fun_add
          (hasDerivAt_partialZ_slice huBar_diff)).deriv
      have hd_raw : HasDerivAt (fun y ↦ wp5AngleDefectExpr10 u α (ρ, y))
          (partialZ (wp5AngleDefectExpr10 u α) (ρ, w)) w := by
        have h1 : HasDerivAt (fun y ↦ α (ρ, y)) (partialZ α (ρ, w)) w :=
          hasDerivAt_partialZ_slice hα_diff
        have h2 : HasDerivAt (fun y ↦ u (ρ, y)) (partialZ u (ρ, w)) w :=
          hasDerivAt_partialZ_slice hu_diff
        have h3 : HasDerivAt (fun y ↦ wp5AngleDefectExpr10 u α (ρ, y))
            (0 + partialZ α (ρ, w) - (1 / 2) * partialZ u (ρ, w)) w :=
          (((hasDerivAt_const w (Real.log ρ)).fun_add h1).fun_sub
            (h2.const_mul (1 / 2))).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ (wp5AngleDefectExpr10_def u α (ρ, y)).symm)
        rw [partialZ_def]; dsimp only; rwa [h3.deriv]
      rwa [partialZ_wp5AngleDefectExpr10_eq hρ_pos.ne'
        (hasDerivAt_partialZ_slice hu_diff).differentiableAt
        (hasDerivAt_partialZ_slice hα_diff).differentiableAt
        hu_rho hu_dz (hquad (ρ, w) hp_mem).2] at hd_raw
    have hint : IntervalIntegrable (fun w ↦ (ρ / 4) * G (ρ, w)) MeasureTheory.volume z₀ z :=
      (continuousOn_const.mul
        (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun w hw ↦
          ⟨⟨hρ_pos.le, hρ_lt.le⟩, hw⟩)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_slice hint
    rw [← hftc, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw ↦ ?_
    have hq_K : (ρ, w) ∈ K := ⟨⟨hρ_pos.le, hρ_lt.le⟩, uIoc_subset_uIcc hw⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hρ_pos (by norm_num))]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs (G (ρ, w)) ▸ hC (ρ, w) hq_K).trans (le_max_left C 0))
      (div_pos hρ_pos (by norm_num)).le
  have h_zero : Tendsto (fun ρ : ℝ ↦ (ρ / 4) * M * |z - z₀|) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ρ : ℝ ↦ (ρ / 4) * M * |z - z₀|) (𝓝 0)
        (𝓝 ((0 / 4) * M * |z - z₀|)) :=
      (by fun_prop : Continuous fun ρ : ℝ ↦ (ρ / 4) * M * |z - z₀|).tendsto 0
    simpa using tendsto_nhdsWithin_of_tendsto_nhds h0
  have h_neg : Tendsto (fun ρ : ℝ ↦ -((ρ / 4) * M * |z - z₀|)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h_zero.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_neg h_zero
    (h_bound.mono fun _ hρ ↦ (abs_le.mp hρ).1)
    (h_bound.mono fun _ hρ ↦ (abs_le.mp hρ).2)

/-- Constancy of the $(1, 0)$ logarithmic angle defect along an open convex axis rod $s$ of a 5D
vacuum solution $(u, v, \alpha)$. -/
theorem hasWp5LogAngleDefect10At_of_vacuum {u uBar v α : ℝ × ℝ → ℝ} {s : Set ℝ} {δ : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hδ : 0 < δ)
    (hu : ∀ w ∈ s, ∀ ρ > 0, u (ρ, w) = 2 * Real.log ρ + uBar (ρ, w))
    (huBar_cd : ContDiffOn ℝ 1 uBar (Ioo (-δ) δ ×ˢ s))
    (hv_cd : ContDiffOn ℝ 1 v (Ioo (-δ) δ ×ˢ s))
    {z₀ z b : ℝ} (hz₀ : z₀ ∈ s) (hz : z ∈ s)
    (hb : HasWp5LogAngleDefect10At u α z₀ b) :
    HasWp5LogAngleDefect10At u α z b := by
  rw [hasWp5LogAngleDefect10At_iff] at hb ⊢
  have hdiff := tendsto_wp5AngleDefectExpr10_sub_of_vacuum hvac hs_open hs_conv hδ hu
    huBar_cd hv_cd hz₀ hz
  simpa using hb.add hdiff

/-- Exchange symmetry `IsWp5VacuumOn s v u α` from `IsWp5VacuumOn s u v α`. -/
theorem IsWp5VacuumOn.swap {s : Set (ℝ × ℝ)} {u v α : ℝ × ℝ → ℝ}
    (h : IsWp5VacuumOn s u v α) : IsWp5VacuumOn s v u α := by
  rw [isWp5VacuumOn_def] at h ⊢
  rcases h with ⟨hu, hv, hα, hdu, hdv, hq⟩
  exact ⟨hv, hu, hα, hdv, hdu, fun p hp ↦
    ⟨(hq p hp).1.trans (wp5AlphaRhoRhs_comm u v p),
      (hq p hp).2.trans (wp5AlphaZRhs_comm u v p)⟩⟩

/-- Along any open convex $(0, 1)$ axis rod interval $s \subseteq \mathbb{R}$ of a 5D vacuum
solution $(u, v, \alpha)$ on which $v = 2 \log \rho + \bar{v}$ and $\bar{v}, u$ extend
$C^1$-smoothly across $(-\delta, \delta) \times s$, the difference of $(0, 1)$ angle defect
expressions at any two points $z_0, z \in s$ converges to $0$ as $\rho \to 0^+$. -/
theorem tendsto_wp5AngleDefectExpr01_sub_of_vacuum {u v vBar α : ℝ × ℝ → ℝ} {s : Set ℝ} {δ : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hδ : 0 < δ)
    (hv : ∀ w ∈ s, ∀ ρ > 0, v (ρ, w) = 2 * Real.log ρ + vBar (ρ, w))
    (hvBar_cd : ContDiffOn ℝ 1 vBar (Ioo (-δ) δ ×ˢ s))
    (hu_cd : ContDiffOn ℝ 1 u (Ioo (-δ) δ ×ˢ s))
    {z₀ z : ℝ} (hz₀ : z₀ ∈ s) (hz : z ∈ s) :
    Tendsto (fun ρ ↦ wp5AngleDefectExpr01 v α (ρ, z) - wp5AngleDefectExpr01 v α (ρ, z₀))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_wp5AngleDefectExpr10_sub_of_vacuum hvac.swap hs_open hs_conv hδ hv hvBar_cd hu_cd hz₀ hz

/-- Constancy of the $(0, 1)$ logarithmic angle defect along an open convex axis rod $s$ of a 5D
vacuum solution $(u, v, \alpha)$. -/
theorem hasWp5LogAngleDefect01At_of_vacuum {u v vBar α : ℝ × ℝ → ℝ} {s : Set ℝ} {δ : ℝ}
    (hvac : IsWp5VacuumOn meridionalHalfPlane u v α)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hδ : 0 < δ)
    (hv : ∀ w ∈ s, ∀ ρ > 0, v (ρ, w) = 2 * Real.log ρ + vBar (ρ, w))
    (hvBar_cd : ContDiffOn ℝ 1 vBar (Ioo (-δ) δ ×ˢ s))
    (hu_cd : ContDiffOn ℝ 1 u (Ioo (-δ) δ ×ˢ s))
    {z₀ z b : ℝ} (hz₀ : z₀ ∈ s) (hz : z ∈ s)
    (hb : HasWp5LogAngleDefect01At v α z₀ b) :
    HasWp5LogAngleDefect01At v α z b :=
  hasWp5LogAngleDefect10At_of_vacuum hvac.swap hs_open hs_conv hδ hv hvBar_cd hu_cd hz₀ hz hb

end AngleDefects

/-! ### 2. Force of Axis Struts in 5D -/

section AxisStrutForce

/-- Geodesic curvature $\kappa = \frac{1}{2} e^{-\alpha} u_\rho$ of the boundary $\partial D_\rho$
of the transverse disc $D_\rho$ with induced metric $ds^2 = e^{2\alpha}\,d\rho^2 + e^u\,d\phi^2$
around a $(1, 0)$ axis rod. -/
noncomputable def wp5DiscGeodesicCurv (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * Real.exp (-α p) * partialRho u p

theorem wp5DiscGeodesicCurv_def (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5DiscGeodesicCurv u α p = (1 / 2) * Real.exp (-α p) * partialRho u p := by rfl

/-- Induced Riemannian length $2\pi e^{u / 2}$ of the boundary circle $\partial D_\rho$ for
$\phi \in [0, 2\pi)$. -/
noncomputable def wp5DiscBoundaryLength (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * Real.pi * Real.exp (u p / 2)

theorem wp5DiscBoundaryLength_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5DiscBoundaryLength u p = 2 * Real.pi * Real.exp (u p / 2) := by rfl

/-- Total integrated geodesic curvature $\int_{\partial D_\rho} \kappa\,ds$ of $\partial D_\rho$. -/
noncomputable def wp5IntegratedGeodesicCurv (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  wp5DiscBoundaryLength u p * wp5DiscGeodesicCurv u α p

theorem wp5IntegratedGeodesicCurv_def (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5IntegratedGeodesicCurv u α p =
      wp5DiscBoundaryLength u p * wp5DiscGeodesicCurv u α p := by rfl

/-- Explicit product formula $\int_{\partial D_\rho} \kappa = \pi e^{u / 2 - \alpha} u_\rho$. -/
theorem wp5IntegratedGeodesicCurv_eq (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5IntegratedGeodesicCurv u α p =
      Real.pi * Real.exp (u p / 2 - α p) * partialRho u p := by
  rw [wp5IntegratedGeodesicCurv_def, wp5DiscBoundaryLength_def, wp5DiscGeodesicCurv_def,
    sub_eq_add_neg, Real.exp_add]; ring

/-- Regularized expansion $\int_{\partial D_\rho} \kappa = \pi e^{\bar{u}/2 - \alpha}(2 +
\rho \bar{u}_\rho)$ when $u(r, z) = 2 \log r + \bar{u}(r, z)$ for $r > 0$. -/
theorem wp5IntegratedGeodesicCurv_eq_of_two_log_add {u uBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.1) (hu : ∀ r > 0, u (r, p.2) = 2 * Real.log r + uBar (r, p.2))
    (huBar : DifferentiableAt ℝ (fun r ↦ uBar (r, p.2)) p.1) :
    wp5IntegratedGeodesicCurv u α p =
      Real.pi * Real.exp (uBar p / 2 - α p) * (2 + p.1 * partialRho uBar p) := by
  have hp_ne : p.1 ≠ 0 := hp.ne'
  have h_ev : (fun r ↦ u (r, p.2)) =ᶠ[𝓝 p.1] fun r ↦ 2 * Real.log r + uBar (r, p.2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hp] with r hr; exact hu r hr
  have hd : HasDerivAt (fun r ↦ 2 * Real.log r + uBar (r, p.2))
      (2 * p.1⁻¹ + partialRho uBar p) p.1 := by
    refine ((Real.hasDerivAt_log hp_ne).const_mul 2).fun_add ?_
    rw [partialRho_def]; exact huBar.hasDerivAt
  have hur : partialRho u p = 2 * p.1⁻¹ + partialRho uBar p := by
    rw [partialRho_def, h_ev.deriv_eq, hd.deriv]
  have hexp : Real.exp (u p / 2 - α p) = p.1 * Real.exp (uBar p / 2 - α p) := by
    rw [hu p.1 hp, show (2 * Real.log p.1 + uBar p) / 2 - α p =
      Real.log p.1 + (uBar p / 2 - α p) by ring, Real.exp_add, Real.exp_log hp]
  rw [wp5IntegratedGeodesicCurv_eq, hexp, hur]; field_simp [hp_ne]

/-- Gauss–Bonnet curvature defect $\mu_K(D_\rho) = 2\pi - \int_{\partial D_\rho} \kappa$ of the
transverse disc $D_\rho$. -/
noncomputable def wp5GaussBonnetDefect (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * Real.pi - wp5IntegratedGeodesicCurv u α p

theorem wp5GaussBonnetDefect_def (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp5GaussBonnetDefect u α p = 2 * Real.pi - wp5IntegratedGeodesicCurv u α p := by rfl

/-- Gauss–Bonnet conical defect limit: if $(u, \alpha)$ has $(1, 0)$ logarithmic angle defect $b$
at $z_0$, $u(r, z_0) = 2 \log r + \bar{u}(r, z_0)$ for $r > 0$, and
$\rho \bar{u}_\rho(\rho, z_0) \to 0$ as $\rho \to 0^+$, then
$2\pi - \int_{\partial D_\rho} \kappa \to 2\pi(1 - e^{-b})$. -/
theorem tendsto_wp5GaussBonnetDefect {u uBar α : ℝ × ℝ → ℝ} {z₀ b : ℝ}
    (hu : ∀ r > 0, u (r, z₀) = 2 * Real.log r + uBar (r, z₀))
    (huBar : ∀ r > 0, DifferentiableAt ℝ (fun s ↦ uBar (s, z₀)) r)
    (hb : HasWp5LogAngleDefect10At u α z₀ b)
    (h_decay : Tendsto (fun ρ ↦ ρ * partialRho uBar (ρ, z₀)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ ↦ wp5GaussBonnetDefect u α (ρ, z₀)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * (1 - Real.exp (-b)))) := by
  rw [hasWp5LogAngleDefect10At_iff] at hb
  have h_exp_arg : Tendsto (fun ρ ↦ uBar (ρ, z₀) / 2 - α (ρ, z₀)) (𝓝[>] 0) (𝓝 (-b)) := by
    refine hb.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [wp5AngleDefectExpr10_eq_of_two_log_add (hu ρ hρ)]; ring
  have h_int : Tendsto (fun ρ ↦ wp5IntegratedGeodesicCurv u α (ρ, z₀)) (𝓝[>] 0)
      (𝓝 (Real.pi * Real.exp (-b) * (2 + 0))) := by
    refine (((Real.continuous_exp.tendsto (-b)).comp h_exp_arg).const_mul Real.pi |>.mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add h_decay)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact (wp5IntegratedGeodesicCurv_eq_of_two_log_add hρ hu (huBar ρ hρ)).symm
  rw [show 2 * Real.pi * (1 - Real.exp (-b)) =
    2 * Real.pi - Real.pi * Real.exp (-b) * (2 + 0) by ring]
  exact (tendsto_const_nhds.sub h_int).congr'
    (Eventually.of_forall fun ρ ↦ (wp5GaussBonnetDefect_def u α (ρ, z₀)).symm)

/-- Limiting normal stress measure
$\lim_{\rho \to 0} \mu_{T_{11}}(D_\rho) = -\frac{1}{8\pi} \cdot 2\pi(1 - e^{-b}) =
\frac{1}{4}(e^{-b} - 1)$ derived from $8\pi T_{11} = -K + \text{bounded terms}$. -/
noncomputable def wp5StressMeasure11 (b : ℝ) : ℝ :=
  -(1 / (8 * Real.pi)) * (2 * Real.pi * (1 - Real.exp (-b)))

theorem wp5StressMeasure11_def (b : ℝ) :
    wp5StressMeasure11 b = -(1 / (8 * Real.pi)) * (2 * Real.pi * (1 - Real.exp (-b))) := by rfl

/-- Simplified expression $\frac{1}{4}(e^{-b} - 1)$ for `wp5StressMeasure11 b`. -/
theorem wp5StressMeasure11_eq (b : ℝ) :
    wp5StressMeasure11 b = (1 / 4) * (Real.exp (-b) - 1) := by
  rw [wp5StressMeasure11_def]; field_simp [Real.pi_ne_zero]; ring

/-- Force $F(p) = \frac{\pi e^{v(p) / 2}}{2} (e^{-b} - 1)$ along a $(1, 0)$ axis rod at a point $p$
with transverse toroidal metric exponent $v(p)$ and logarithmic angle defect $b$. -/
noncomputable def wp5AxisForce10 (vVal b : ℝ) : ℝ :=
  (Real.pi * Real.exp (vVal / 2) / 2) * (Real.exp (-b) - 1)

theorem wp5AxisForce10_def (vVal b : ℝ) :
    wp5AxisForce10 vVal b = (Real.pi * Real.exp (vVal / 2) / 2) * (Real.exp (-b) - 1) := by rfl

/-- Fiber integral derivation of the $(1, 0)$ axis strut force over $\psi \in [0, 2\pi)$:
$\int_0^{2\pi} \mu_{T_{11}} e^{v(p) / 2}\,d\psi = \frac{\pi e^{v(p) / 2}}{2} (e^{-b} - 1)$. -/
theorem integral_wp5StressMeasure11_eq_wp5AxisForce10 (vVal b : ℝ) :
    (∫ _ψ in (0 : ℝ)..(2 * Real.pi), wp5StressMeasure11 b * Real.exp (vVal / 2)) =
      wp5AxisForce10 vVal b := by
  rw [intervalIntegral.integral_const, smul_eq_mul, wp5StressMeasure11_eq, wp5AxisForce10_def]; ring

/-- Force $F(p) = \frac{\pi e^{u(p) / 2}}{2} (e^{-b} - 1)$ along a $(0, 1)$ axis rod at a point $p$
with transverse toroidal metric exponent $u(p)$ and logarithmic angle defect $b$. -/
noncomputable def wp5AxisForce01 (uVal b : ℝ) : ℝ :=
  (Real.pi * Real.exp (uVal / 2) / 2) * (Real.exp (-b) - 1)

theorem wp5AxisForce01_def (uVal b : ℝ) :
    wp5AxisForce01 uVal b = (Real.pi * Real.exp (uVal / 2) / 2) * (Real.exp (-b) - 1) := by rfl

/-- The 5D $(1, 0)$ axis strut force vanishes if and only if the logarithmic angle defect
$b = 0$. -/
@[simp, grind =] theorem wp5AxisForce10_eq_zero_iff (vVal b : ℝ) :
    wp5AxisForce10 vVal b = 0 ↔ b = 0 := by
  rw [wp5AxisForce10_def, mul_eq_zero]
  have h1 : 0 < Real.pi * Real.exp (vVal / 2) / 2 :=
    div_pos (mul_pos Real.pi_pos (Real.exp_pos _)) two_pos
  simp [ne_of_gt h1, sub_eq_zero]

/-- The 5D $(0, 1)$ axis strut force vanishes if and only if the logarithmic angle defect
$b = 0$. -/
@[simp, grind =] theorem wp5AxisForce01_eq_zero_iff (uVal b : ℝ) :
    wp5AxisForce01 uVal b = 0 ↔ b = 0 :=
  wp5AxisForce10_eq_zero_iff uVal b

/-- Angle surplus ($b < 0$) produces a strictly positive (repulsive strut) axis force $F > 0$. -/
theorem wp5AxisForce10_pos_iff (vVal b : ℝ) : 0 < wp5AxisForce10 vVal b ↔ b < 0 := by
  rw [wp5AxisForce10_def]
  have h1 : 0 < Real.pi * Real.exp (vVal / 2) / 2 :=
    div_pos (mul_pos Real.pi_pos (Real.exp_pos _)) two_pos
  rw [mul_pos_iff_of_pos_left h1, sub_pos, Real.one_lt_exp_iff, neg_pos]

/-- Angle deficit ($0 < b$) produces a strictly negative (attractive cosmic string) axis force
$F < 0$. -/
theorem wp5AxisForce10_lt_zero_iff (vVal b : ℝ) : wp5AxisForce10 vVal b < 0 ↔ 0 < b := by
  rw [wp5AxisForce10_def]
  have h1 : 0 < Real.pi * Real.exp (vVal / 2) / 2 :=
    div_pos (mul_pos Real.pi_pos (Real.exp_pos _)) two_pos
  have h2 : Real.pi * Real.exp (vVal / 2) / 2 * (Real.exp (-b) - 1) < 0 ↔ Real.exp (-b) - 1 < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg h1 h⟩
  rw [h2, sub_neg, Real.exp_lt_one_iff, neg_lt_zero]

/-- Non-constancy of the 5D axis strut force: whenever $b \neq 0$, any variation $v(p_1) \neq
v(p_2)$ of the transverse toroidal metric exponent along a $(1, 0)$ axis rod produces distinct
forces $F(p_1) \neq F(p_2)$. -/
theorem wp5AxisForce10_ne_of_ne {vVal₁ vVal₂ b : ℝ} (hb : b ≠ 0) (hv : vVal₁ ≠ vVal₂) :
    wp5AxisForce10 vVal₁ b ≠ wp5AxisForce10 vVal₂ b := by
  intro h; rw [wp5AxisForce10_def, wp5AxisForce10_def] at h
  have h_eb : Real.exp (-b) - 1 ≠ 0 := by
    rw [sub_ne_zero, ne_eq, Real.exp_eq_one_iff, neg_eq_zero]; exact hb
  have h_cancel := mul_right_cancel₀ h_eb h
  have h_exp : Real.exp (vVal₁ / 2) = Real.exp (vVal₂ / 2) :=
    mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  exact hv (by linarith [Real.exp_injective h_exp])

end AxisStrutForce

/-! ### 3. General 5D Multi-Rod Superposition Vacuum Spacetimes -/

section MultiRodVacuum5D

/-- Any asymptotically flat 5D multi-rod superposition `(wp5RayComboU I pw a, wp5RayComboV J qw c,
wp5RayComboAlpha I J pw a qw c)` with total weights $\sum_{i \in I} p_i = -1$ and
$\sum_{j \in J} q_j = 1$ satisfies the 5D Weyl–Papapetrou vacuum Einstein system on
`meridionalHalfPlane` (so its 5D spacetime Ricci tensor vanishes identically on `wp5Domain`). -/
theorem isWp5VacuumOn_wp5RayCombo {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1) :
    IsWp5VacuumOn meridionalHalfPlane (wp5RayComboU I pw a) (wp5RayComboV J qw c)
      (wp5RayComboAlpha I J pw a qw c) := by
  rw [isWp5VacuumOn_def]
  exact ⟨contDiffOn_wp5RayComboU I pw a, contDiffOn_wp5RayComboV J qw c,
    contDiffOn_wp5RayComboAlpha I J pw a qw c,
    isAxisymmetricHarmonicOn_wp5RayComboU I pw a,
    isAxisymmetricHarmonicOn_wp5RayComboV J qw c,
    fun p hp ↦
      ⟨(partialRho_wp5RayComboAlpha_eq I J pw a qw c hpw hqw hp).trans
          (wp5AlphaRhoRhs_def _ _ p).symm,
        (partialZ_wp5RayComboAlpha_eq I J pw a qw c hpw hqw hp).trans
          (wp5AlphaZRhs_def _ _ p).symm⟩⟩

/-- Vanishing $(1, 0)$ logarithmic angle defect on the semi-infinite north axis rod ($z > a_i, c_j$
for all $i, j$) for any asymptotically flat 5D multi-rod superposition with $\sum p_i = -1$ and
$\sum q_j = 1$. -/
theorem hasWp5LogAngleDefect10At_wp5RayCombo_north {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {z : ℝ} (ha : ∀ i ∈ I, a i < z) (hc : ∀ j ∈ J, c j < z) :
    HasWp5LogAngleDefect10At (wp5RayComboU I pw a) (wp5RayComboAlpha I J pw a qw c) z 0 := by
  rw [hasWp5LogAngleDefect10At_iff]
  exact (tendsto_wp5RayCombo_defect_north I J pw a qw c hpw hqw ha hc).congr
    fun ρ ↦ (wp5AngleDefectExpr10_def _ _ (ρ, z)).symm

/-- Vanishing $(0, 1)$ logarithmic angle defect on the semi-infinite south axis rod ($z < a_i, c_j$
for all $i, j$) for any asymptotically flat 5D multi-rod superposition with $\sum p_i = -1$ and
$\sum q_j = 1$. -/
theorem hasWp5LogAngleDefect01At_wp5RayCombo_south {ι₁ ι₂ : Type*} (I : Finset ι₁) (J : Finset ι₂)
    (pw a : ι₁ → ℝ) (qw c : ι₂ → ℝ) (hpw : ∑ i ∈ I, pw i = -1) (hqw : ∑ j ∈ J, qw j = 1)
    {z : ℝ} (ha : ∀ i ∈ I, z < a i) (hc : ∀ j ∈ J, z < c j) :
    HasWp5LogAngleDefect01At (wp5RayComboV J qw c) (wp5RayComboAlpha I J pw a qw c) z 0 := by
  rw [hasWp5LogAngleDefect01At_iff]
  exact (tendsto_wp5RayCombo_defect_south I J pw a qw c hpw hqw ha hc).congr
    fun ρ ↦ (wp5AngleDefectExpr01_def _ _ (ρ, z)).symm

end MultiRodVacuum5D

end Papers.arxiv_2105_13260
