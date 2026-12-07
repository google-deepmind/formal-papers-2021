module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Minimum Norm Duality Theorem in General Normed Spaces

Formalizes Theorem `thm:MND` ([Nir61], `main.tex` lines 746–763) in general real normed spaces:

- `normed_infDist_eq_iSup_sub_supportFun` and `normed_iInf_supportFun_unitBall_eq_neg_infDist`:
  for a nonempty closed convex subset `C` of an arbitrary real normed space `X` and any
  `z̄ ∈ X`, `dist(z̄ | C) = sup_{‖v*‖_* ≤ 1} (v* z̄ - δ^*_C(v*))` and
  `inf_{‖v*‖_* ≤ 1} δ^*_C(v*) = -dist(0 | C)`.
- `strongDual_infDist_eq_iSup_sub_supportFun` and
  `strongDual_iInf_supportFun_unitBall_eq_neg_infDist`: the dual-space form for a nonempty
  weak*-closed convex subset `C ⊆ StrongDual ℝ X` and `z̄ ∈ StrongDual ℝ X`, taking the
  supremum/infimum over `v ∈ Metric.closedBall (0 : X) 1`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2107_04918

section NormedMinimumNormDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extended-real support function `δ^*_C(v) = ⨆ x ∈ C, (v x : EReal)` for `C : Set X` and
`v : StrongDual ℝ X`. -/
@[expose]
noncomputable def supportFunNormed (C : Set X) (v : StrongDual ℝ X) : EReal :=
  ⨆ x ∈ C, (v x : EReal)

private lemma le_supportFunNormed {C : Set X} {v : StrongDual ℝ X} {x : X} (hx : x ∈ C) :
    (v x : EReal) ≤ supportFunNormed C v :=
  le_iSup₂ (f := fun y (_ : y ∈ C) ↦ (v y : EReal)) x hx

private lemma supportFunNormed_le {C : Set X} {v : StrongDual ℝ X} {z : EReal}
    (hz : ∀ x ∈ C, (v x : EReal) ≤ z) :
    supportFunNormed C v ≤ z :=
  iSup₂_le hz

/-- **Minimum Norm Duality Theorem** (`thm:MND` [Nir61], primal normed-space form): for a
nonempty closed convex subset `C` of an arbitrary real normed space `X` and `z̄ ∈ X`,
`Metric.infDist z̄ C = sSup {r | ∃ v ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
  supportFunNormed C v ≠ ⊤ ∧ r = v z̄ - (supportFunNormed C v).toReal}`. -/
theorem normed_infDist_eq_iSup_sub_supportFun {C : Set X}
    (hne : C.Nonempty) (_hclosed : IsClosed C) (hconv : Convex ℝ C) (zbar : X) :
    Metric.infDist zbar C =
      sSup {r : ℝ | ∃ v ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
        supportFunNormed C v ≠ ⊤ ∧ r = v zbar - (supportFunNormed C v).toReal} := by
  obtain ⟨c₀, hc₀⟩ := id hne
  have h0_sup : supportFunNormed C 0 = 0 := le_antisymm
    (supportFunNormed_le fun _ _ ↦ by simp) (by simpa using le_supportFunNormed (v := 0) hc₀)
  let S : Set ℝ := {r : ℝ | ∃ v ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
    supportFunNormed C v ≠ ⊤ ∧ r = v zbar - (supportFunNormed C v).toReal}
  have hSne : S.Nonempty :=
    ⟨-(supportFunNormed C 0).toReal, 0, Metric.mem_closedBall_self zero_le_one,
      by simp [h0_sup], by simp⟩
  have hSbdd : BddAbove S := by
    refine ⟨Metric.infDist zbar C, ?_⟩
    rintro r ⟨v, hv, htop, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hbot : supportFunNormed C v ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunNormed hc₀))
    rw [Metric.le_infDist hne]
    intro x hx
    have hle : v x ≤ (supportFunNormed C v).toReal :=
      EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact le_supportFunNormed hx)
    calc v zbar - (supportFunNormed C v).toReal
        ≤ v zbar - v x := by linarith
      _ = v (zbar - x) := (map_sub v zbar x).symm
      _ ≤ ‖v‖ * ‖zbar - x‖ := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using v.le_opNorm (zbar - x))
      _ ≤ 1 * ‖zbar - x‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = dist zbar x := by rw [one_mul, dist_eq_norm]
  refine le_antisymm ?_ (csSup_le hSne fun r hr ↦ ?_)
  · by_cases hd0 : Metric.infDist zbar C ≤ 0
    · have h0 : Metric.infDist zbar C = 0 := le_antisymm hd0 Metric.infDist_nonneg
      rw [h0]
      exact le_csSup hSbdd ⟨0, Metric.mem_closedBall_self zero_le_one,
        by simp [h0_sup], by simp [h0_sup]⟩
    · push Not at hd0
      refine le_of_forall_lt fun r hr_lt ↦ ?_
      let r' : ℝ := max (Metric.infDist zbar C / 2) ((r + Metric.infDist zbar C) / 2)
      have hr'_pos : 0 < r' := by
        dsimp [r']
        exact lt_of_lt_of_le (half_pos hd0) (le_max_left _ _)
      have hr'_lt : r' < Metric.infDist zbar C := by
        dsimp [r']
        exact max_lt (by linarith) (by linarith)
      have hr_lt_r' : r < r' := by
        dsimp [r']
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hdisj : Disjoint (Metric.ball zbar r') C := by
        rw [Set.disjoint_left]
        intro y hy hyC
        rw [Metric.mem_ball, dist_comm] at hy
        have hle := Metric.infDist_le_dist_of_mem (x := zbar) hyC
        linarith
      obtain ⟨f, α, hfb, hfc⟩ := geometric_hahn_banach_open (convex_ball zbar r')
        Metric.isOpen_ball hconv hdisj
      let g : StrongDual ℝ X := -f
      let β : ℝ := -α
      have hgc : ∀ c ∈ C, g c ≤ β := fun c hc ↦ neg_le_neg (hfc c hc)
      have hgb : ∀ y ∈ Metric.ball zbar r', β < g y := fun y hy ↦ neg_lt_neg (hfb y hy)
      have hg_ne : g ≠ 0 := by
        intro h0
        have h1 := hgc c₀ hc₀
        have h2 := hgb zbar (Metric.mem_ball_self hr'_pos)
        simp [h0] at h1 h2
        linarith
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
      have hgb_zbar : β < g zbar := hgb zbar (Metric.mem_ball_self hr'_pos)
      have hbound_s : ∀ s : ℝ, 0 < s → s < r' → s * ‖g‖ ≤ g zbar - β := fun s hs0 hsr ↦ by
        have hnorm_le : ‖g‖ ≤ (g zbar - β) / s := by
          refine ContinuousLinearMap.opNorm_le_bound g
            (div_nonneg (by linarith) hs0.le) fun x ↦ ?_
          by_cases hx0 : ‖x‖ = 0
          · simp [norm_eq_zero.1 hx0]
          · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
            have hmem1 : zbar - (s * ‖x‖⁻¹) • x ∈ Metric.ball zbar r' := by
              rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hx_pos.ne',
                mul_one]
              exact hsr
            have hmem2 : zbar + (s * ‖x‖⁻¹) • x ∈ Metric.ball zbar r' := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hx_pos.ne',
                mul_one]
              exact hsr
            have hg1 := hgb _ hmem1
            have hg2 := hgb _ hmem2
            rw [map_sub, map_smul, smul_eq_mul] at hg1
            rw [map_add, map_smul, smul_eq_mul] at hg2
            have habs : |g x| ≤ ((g zbar - β) / s) * ‖x‖ := by
              have hupper : s * g x ≤ (g zbar - β) * ‖x‖ := by
                have h1 : (s * ‖x‖⁻¹) * g x < g zbar - β := by linarith
                have hmul := mul_le_mul_of_nonneg_right h1.le hx_pos.le
                have heq : s * ‖x‖⁻¹ * g x * ‖x‖ = s * g x := by field_simp [hx_pos.ne']
                linarith
              have hlower : -((g zbar - β) * ‖x‖) ≤ s * g x := by
                have h2 : -(g zbar - β) < (s * ‖x‖⁻¹) * g x := by linarith
                have hmul := mul_le_mul_of_nonneg_right h2.le hx_pos.le
                have heq : s * ‖x‖⁻¹ * g x * ‖x‖ = s * g x := by field_simp [hx_pos.ne']
                linarith
              rw [abs_le, div_mul_eq_mul_div, le_div_iff₀ hs0]
              constructor
              · rw [← mul_le_mul_iff_left₀ hs0]
                have heq : s * -(((g zbar - β) * ‖x‖) / s) = -((g zbar - β) * ‖x‖) := by
                  field_simp [hs0.ne']
                linarith
              · linarith
            exact Real.norm_eq_abs (g x) ▸ habs
        rw [mul_comm]
        exact (le_div_iff₀ hs0).1 hnorm_le
      have hr'g : r' * ‖g‖ ≤ g zbar - β := by
        by_contra hlt
        push Not at hlt
        let s : ℝ := r' - min (r' / 2) ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖))
        have hs_pos : 0 < s := by
          have : min (r' / 2) ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖)) ≤ r' / 2 := min_le_left _ _
          linarith
        have hs_lt : s < r' := by
          have : 0 < min (r' / 2) ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖)) :=
            lt_min (half_pos hr'_pos) (by positivity)
          linarith
        have hs_le : (r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖) ≥
            min (r' / 2) ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖)) := min_le_right _ _
        have h1 := hbound_s s hs_pos hs_lt
        have h2 : s * ‖g‖ ≥ r' * ‖g‖ - (r' * ‖g‖ - (g zbar - β)) / 2 := by
          have : (min (r' / 2) ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖))) * ‖g‖ ≤
              ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖)) * ‖g‖ :=
            mul_le_mul_of_nonneg_right hs_le hg_pos.le
          have heq : ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖)) * ‖g‖ =
              (r' * ‖g‖ - (g zbar - β)) / 2 := by field_simp [hg_pos.ne']
          nlinarith [show s * ‖g‖ = r' * ‖g‖ -
            min (r' / 2) ((r' * ‖g‖ - (g zbar - β)) / (2 * ‖g‖)) * ‖g‖ by ring]
        linarith
      let v : StrongDual ℝ X := ‖g‖⁻¹ • g
      have hv_ball : v ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
      have hsup_le : supportFunNormed C v ≤ ((‖g‖⁻¹ * β : ℝ) : EReal) :=
        supportFunNormed_le fun c hc ↦ EReal.coe_le_coe_iff.2 (by
          simpa [v] using mul_le_mul_of_nonneg_left (hgc c hc) (inv_nonneg.2 hg_pos.le))
      have htop_v : supportFunNormed C v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup_le
      have hbot_v : supportFunNormed C v ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunNormed hc₀))
      have hsup_real : (supportFunNormed C v).toReal ≤ ‖g‖⁻¹ * β :=
        EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal htop_v hbot_v])
      have hval_ge : r' ≤ v zbar - (supportFunNormed C v).toReal := by
        have hvz : v zbar = ‖g‖⁻¹ * g zbar := rfl
        have hdiv : r' ≤ ‖g‖⁻¹ * (g zbar - β) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hg_pos]; exact hr'g
        linarith
      exact lt_of_lt_of_le hr_lt_r' (hval_ge.trans (le_csSup hSbdd ⟨v, hv_ball, htop_v, rfl⟩))
  · rcases hr with ⟨v, hv, htop, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hbot : supportFunNormed C v ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunNormed hc₀))
    rw [Metric.le_infDist hne]
    intro x hx
    have hle : v x ≤ (supportFunNormed C v).toReal :=
      EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact le_supportFunNormed hx)
    calc v zbar - (supportFunNormed C v).toReal
        ≤ v zbar - v x := by linarith
      _ = v (zbar - x) := (map_sub v zbar x).symm
      _ ≤ ‖v‖ * ‖zbar - x‖ := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using v.le_opNorm (zbar - x))
      _ ≤ 1 * ‖zbar - x‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = dist zbar x := by rw [one_mul, dist_eq_norm]

/-- **Minimum Norm Duality at the Origin** (`thm:MND`, primal normed-space form, `z̄ = 0`): for a
nonempty closed convex subset `C` of an arbitrary real normed space `X`,
`⨅ v ∈ Metric.closedBall (0 : StrongDual ℝ X) 1, supportFunNormed C v =
  (-Metric.infDist 0 C : EReal)`. -/
theorem normed_iInf_supportFun_unitBall_eq_neg_infDist {C : Set X}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    (⨅ v ∈ Metric.closedBall (0 : StrongDual ℝ X) 1, supportFunNormed C v) =
      ((-Metric.infDist 0 C : ℝ) : EReal) := by
  obtain ⟨c₀, hc₀⟩ := id hne
  have hd_eq := normed_infDist_eq_iSup_sub_supportFun hne hclosed hconv 0
  let S : Set ℝ := {r : ℝ | ∃ v ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
    supportFunNormed C v ≠ ⊤ ∧ r = -(supportFunNormed C v).toReal}
  have hd_eq' : Metric.infDist 0 C = sSup S := by simpa [S] using hd_eq
  have hSbdd : BddAbove S := ⟨Metric.infDist 0 C, by
    rintro r ⟨v, hv, htop, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hbot : supportFunNormed C v ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunNormed hc₀))
    rw [Metric.le_infDist hne]
    intro x hx
    have hle : v x ≤ (supportFunNormed C v).toReal :=
      EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact le_supportFunNormed hx)
    have hneg : -v x ≤ ‖v‖ * ‖x‖ := (le_abs_self (-v x)).trans
      (by simpa [Real.norm_eq_abs, norm_neg] using v.le_opNorm (-x))
    calc -(supportFunNormed C v).toReal ≤ -v x := by linarith
      _ ≤ ‖v‖ * ‖x‖ := hneg
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = dist 0 x := by rw [one_mul, dist_zero_left]⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) (le_iInf₂ fun v hv ↦ ?_)
  · cases y using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hy).elim
    | top => exact le_top
    | coe y =>
      rw [EReal.coe_lt_coe_iff] at hy
      have hlt : Metric.infDist 0 C - (y + Metric.infDist 0 C) < sSup S := by
        rw [← hd_eq']; linarith
      have hSne : S.Nonempty := ⟨-(supportFunNormed C 0).toReal, 0,
        Metric.mem_closedBall_self zero_le_one, by
          have h0 : supportFunNormed C 0 = 0 := le_antisymm
            (supportFunNormed_le fun _ _ ↦ by simp)
            (by simpa using le_supportFunNormed (v := 0) hc₀)
          simp [h0], by simp⟩
      obtain ⟨r, ⟨v, hv, htop, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSne hlt
      have hbot : supportFunNormed C v ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunNormed hc₀))
      refine (iInf₂_le v hv).trans ?_
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      linarith
  · by_cases htop : supportFunNormed C v = ⊤
    · simp [htop]
    · have hbot : supportFunNormed C v ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunNormed hc₀))
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      have hle : -(supportFunNormed C v).toReal ≤ sSup S := le_csSup hSbdd ⟨v, hv, htop, rfl⟩
      linarith [hd_eq']

/-- Extended-real support function `δ^*_C(v) = ⨆ c ∈ C, (c v : EReal)` for
`C : Set (StrongDual ℝ X)` and `v : X`. -/
@[expose]
noncomputable def supportFunDual (C : Set (StrongDual ℝ X)) (v : X) : EReal :=
  ⨆ c ∈ C, (c v : EReal)

private lemma le_supportFunDual {C : Set (StrongDual ℝ X)} {v : X} {c : StrongDual ℝ X}
    (hc : c ∈ C) : (c v : EReal) ≤ supportFunDual C v :=
  le_iSup₂ (f := fun y (_ : y ∈ C) ↦ (y v : EReal)) c hc

private lemma supportFunDual_le {C : Set (StrongDual ℝ X)} {v : X} {z : EReal}
    (hz : ∀ c ∈ C, (c v : EReal) ≤ z) : supportFunDual C v ≤ z :=
  iSup₂_le hz

/-- **Minimum Norm Duality Theorem** (`thm:MND` [Nir61], dual normed-space form): for a nonempty
convex weak*-closed subset `C ⊆ StrongDual ℝ X` of the dual of a real normed space `X` and
`z̄ ∈ StrongDual ℝ X`,
`Metric.infDist z̄ C = sSup {r | ∃ v ∈ Metric.closedBall (0 : X) 1,
  supportFunDual C v ≠ ⊤ ∧ r = z̄ v - (supportFunDual C v).toReal}`. -/
theorem strongDual_infDist_eq_iSup_sub_supportFun {C : Set (StrongDual ℝ X)}
    (hne : C.Nonempty)
    (hwclosed : IsClosed (StrongDual.toWeakDual ⁻¹' C : Set (WeakDual ℝ X)))
    (hconv : Convex ℝ C) (zbar : StrongDual ℝ X) :
    Metric.infDist zbar C =
      sSup {r : ℝ | ∃ v ∈ Metric.closedBall (0 : X) 1,
        supportFunDual C v ≠ ⊤ ∧ r = zbar v - (supportFunDual C v).toReal} := by
  obtain ⟨c₀, hc₀⟩ := id hne
  have h0_sup : supportFunDual C 0 = 0 := le_antisymm
    (supportFunDual_le fun _ _ ↦ by simp) (by simpa using le_supportFunDual (v := 0) hc₀)
  let S : Set ℝ := {r : ℝ | ∃ v ∈ Metric.closedBall (0 : X) 1,
    supportFunDual C v ≠ ⊤ ∧ r = zbar v - (supportFunDual C v).toReal}
  have hSne : S.Nonempty :=
    ⟨-(supportFunDual C 0).toReal, 0, Metric.mem_closedBall_self zero_le_one,
      by simp [h0_sup], by simp⟩
  have hbound : ∀ v ∈ Metric.closedBall (0 : X) 1, supportFunDual C v ≠ ⊤ →
      zbar v - (supportFunDual C v).toReal ≤ Metric.infDist zbar C := fun v hv htop ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hbot : supportFunDual C v ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunDual hc₀))
    rw [Metric.le_infDist hne]
    intro c hc
    have hle : c v ≤ (supportFunDual C v).toReal :=
      EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact le_supportFunDual hc)
    calc zbar v - (supportFunDual C v).toReal ≤ zbar v - c v := by linarith
      _ = (zbar - c) v := rfl
      _ ≤ ‖zbar - c‖ * ‖v‖ := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using (zbar - c).le_opNorm v)
      _ ≤ ‖zbar - c‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = dist zbar c := by rw [mul_one, dist_eq_norm]
  have hSbdd : BddAbove S := ⟨Metric.infDist zbar C, by
    rintro r ⟨v, hv, htop, rfl⟩; exact hbound v hv htop⟩
  refine le_antisymm ?_ (csSup_le hSne fun r ⟨v, hv, htop, hr⟩ ↦ hr ▸ hbound v hv htop)
  by_cases hd0 : Metric.infDist zbar C ≤ 0
  · rw [le_antisymm hd0 Metric.infDist_nonneg]
    exact le_csSup hSbdd
      ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [h0_sup], by simp [h0_sup]⟩
  · push Not at hd0
    refine le_of_forall_lt fun r hr_lt ↦ ?_
    let r' : ℝ := max (Metric.infDist zbar C / 2) ((r + Metric.infDist zbar C) / 2)
    have hr'_pos : 0 < r' := by
      dsimp [r']
      exact lt_of_lt_of_le (half_pos hd0) (le_max_left _ _)
    have hr'_lt : r' < Metric.infDist zbar C := by
      dsimp [r']
      exact max_lt (by linarith) (by linarith)
    have hr_lt_r' : r < r' := by
      dsimp [r']
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let B_w : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall zbar r'
    let C_w : Set (WeakDual ℝ X) := StrongDual.toWeakDual ⁻¹' C
    have hBw_conv : Convex ℝ B_w :=
      (convex_closedBall zbar r').linear_preimage WeakDual.toStrongDual.toLinearMap
    have hBw_comp : IsCompact B_w := WeakDual.isCompact_closedBall zbar r'
    have hCw_conv : Convex ℝ C_w :=
      hconv.linear_preimage StrongDual.toWeakDual.toLinearMap
    have hdisj : Disjoint B_w C_w := by
      rw [Set.disjoint_left]
      intro y hyB hyC
      have hyB' : WeakDual.toStrongDual y ∈ Metric.closedBall zbar r' := hyB
      have hyC' : WeakDual.toStrongDual y ∈ C := hyC
      have hle := Metric.infDist_le_dist_of_mem (x := zbar) hyC'
      rw [Metric.mem_closedBall, dist_comm] at hyB'
      linarith
    have : LocallyConvexSpace ℝ (WeakDual ℝ X) := WeakBilin.locallyConvexSpace
    obtain ⟨φ, u, v', hφB, huv, hφC⟩ :=
      geometric_hahn_banach_compact_closed hBw_conv hBw_comp hCw_conv hwclosed hdisj
    obtain ⟨w₀, hw₀⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) φ
    let w : X := -w₀
    have hwc : ∀ c ∈ C, c w < -v' := fun c hc ↦ by
      have h1 := hφC (StrongDual.toWeakDual c) hc
      have heq : φ (StrongDual.toWeakDual c) = c w₀ := by rw [← hw₀]; rfl
      rw [map_neg]; linarith
    have hwb : ∀ z ∈ Metric.closedBall zbar r', -u < z w := fun z hz ↦ by
      have h1 := hφB (StrongDual.toWeakDual z) hz
      have heq : φ (StrongDual.toWeakDual z) = z w₀ := by rw [← hw₀]; rfl
      rw [map_neg]; linarith
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 := hwc c₀ hc₀
      have h2 := hwb zbar (Metric.mem_closedBall_self hr'_pos.le)
      simp [h0] at h1 h2
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    obtain ⟨ψ, hψ_norm, hψ_apply⟩ := exists_dual_vector ℝ w hw_pos.ne'
    have hz_mem : zbar - r' • ψ ∈ Metric.closedBall zbar r' := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr'_pos.le, hψ_norm, mul_one]
    have hz_gt := hwb (zbar - r' • ψ) hz_mem
    rw [sub_apply, smul_apply, smul_eq_mul, hψ_apply] at hz_gt
    change -u < zbar w - r' * ‖w‖ at hz_gt
    let v : X := ‖w‖⁻¹ • w
    have hv_ball : v ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hsup_le : supportFunDual C v ≤ ((‖w‖⁻¹ * (-v') : ℝ) : EReal) :=
      supportFunDual_le fun c hc ↦ EReal.coe_le_coe_iff.2 (by
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hwc c hc).le (inv_nonneg.2 hw_pos.le))
    have htop_v : supportFunDual C v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hsup_le
    have hbot_v : supportFunDual C v ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunDual hc₀))
    have hsup_real : (supportFunDual C v).toReal ≤ ‖w‖⁻¹ * (-v') :=
      EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal htop_v hbot_v])
    have hval_ge : r' ≤ zbar v - (supportFunDual C v).toReal := by
      have hzv : zbar v = ‖w‖⁻¹ * zbar w := by simp [v]
      have hrw : r' ≤ ‖w‖⁻¹ * (zbar w - (-v')) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hw_pos]; linarith
      linarith
    exact lt_of_lt_of_le hr_lt_r' (hval_ge.trans (le_csSup hSbdd ⟨v, hv_ball, htop_v, rfl⟩))

/-- **Minimum Norm Duality at the Origin** (`thm:MND`, dual normed-space form, `z̄ = 0`): for a
nonempty convex weak*-closed subset `C ⊆ StrongDual ℝ X`,
`⨅ v ∈ Metric.closedBall (0 : X) 1, supportFunDual C v = (-Metric.infDist 0 C : EReal)`. -/
theorem strongDual_iInf_supportFun_unitBall_eq_neg_infDist {C : Set (StrongDual ℝ X)}
    (hne : C.Nonempty)
    (hwclosed : IsClosed (StrongDual.toWeakDual ⁻¹' C : Set (WeakDual ℝ X)))
    (hconv : Convex ℝ C) :
    (⨅ v ∈ Metric.closedBall (0 : X) 1, supportFunDual C v) =
      ((-Metric.infDist 0 C : ℝ) : EReal) := by
  obtain ⟨c₀, hc₀⟩ := id hne
  have hd_eq := strongDual_infDist_eq_iSup_sub_supportFun hne hwclosed hconv 0
  let S : Set ℝ := {r : ℝ | ∃ v ∈ Metric.closedBall (0 : X) 1,
    supportFunDual C v ≠ ⊤ ∧ r = -(supportFunDual C v).toReal}
  have hd_eq' : Metric.infDist 0 C = sSup S := by simpa [S] using hd_eq
  have hSbdd : BddAbove S := ⟨Metric.infDist 0 C, by
    rintro r ⟨v, hv, htop, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hbot : supportFunDual C v ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunDual hc₀))
    rw [Metric.le_infDist hne]
    intro c hc
    have hle : c v ≤ (supportFunDual C v).toReal :=
      EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal htop hbot]; exact le_supportFunDual hc)
    have hneg : -c v ≤ ‖c‖ * ‖v‖ := (le_abs_self (-c v)).trans
      (by simpa [Real.norm_eq_abs, norm_neg] using c.le_opNorm (-v))
    calc -(supportFunDual C v).toReal ≤ -c v := by linarith
      _ ≤ ‖c‖ * ‖v‖ := hneg
      _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = dist 0 c := by rw [mul_one, dist_zero_left]⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) (le_iInf₂ fun v hv ↦ ?_)
  · cases y using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hy).elim
    | top => exact le_top
    | coe y =>
      rw [EReal.coe_lt_coe_iff] at hy
      have hlt : Metric.infDist 0 C - (y + Metric.infDist 0 C) < sSup S := by
        rw [← hd_eq']; linarith
      have hSne : S.Nonempty := ⟨-(supportFunDual C 0).toReal, 0,
        Metric.mem_closedBall_self zero_le_one, by
          have h0 : supportFunDual C 0 = 0 := le_antisymm
            (supportFunDual_le fun _ _ ↦ by simp)
            (by simpa using le_supportFunDual (v := 0) hc₀)
          simp [h0], by simp⟩
      obtain ⟨r, ⟨v, hv, htop, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSne hlt
      have hbot : supportFunDual C v ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunDual hc₀))
      refine (iInf₂_le v hv).trans ?_
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      linarith
  · by_cases htop : supportFunDual C v = ⊤
    · simp [htop]
    · have hbot : supportFunDual C v ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_supportFunDual hc₀))
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      have hle : -(supportFunDual C v).toReal ≤ sSup S := le_csSup hSbdd ⟨v, hv, htop, rfl⟩
      linarith [hd_eq']

end NormedMinimumNormDuality

end Papers.arxiv_2107_04918
