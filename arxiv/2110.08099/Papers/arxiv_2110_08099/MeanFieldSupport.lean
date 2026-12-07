module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.MeanFieldPDE

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Priori Support Contraction and Density Propagation for the Mean-Field PDE

This module establishes the a priori phase-space support contraction (``) and
$L^\infty$ density bound (`main.tex:1052-1060` & `1072-1077`) for weak solutions of the
topological Cucker–Smale equation in Section 4 of Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`),
along with integral Grönwall perturbation tools used in Theorem 4.1 (`MeanFieldWellPosedness`).

## Main declarations

* Integral Grönwall perturbation helper: `dist_nonautonomousFlow_perturbation_integral_le`.
* A priori support and $L^\infty$ density propagation (``):
  `support_and_density_of_isWeakTopCuckerSmaleSol`.

## Source correspondence

* Section 4 (`main.tex:1051-1060`, `1072-1077`, ``):
  `Papers.arxiv_2110_08099.support_and_density_of_isWeakTopCuckerSmaleSol`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PhaseSpace (d : ℕ) := Space d × Space d

section Helpers

private def radialProj {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (R : ℝ) (x : E) : E :=
  min 1 (R / ‖x‖) • x

private theorem norm_radialProj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialProj R x‖ ≤ R := by
  rw [radialProj, norm_smul,
    Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hR (norm_nonneg x)))]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [← hx0, hR]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hx_pos.le).trans_eq
      (div_mul_cancel₀ R hx_pos.ne')

private theorem radialProj_eq_self {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialProj R x = x := by
  rw [radialProj]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [norm_eq_zero.mp hx0.symm]
  · rw [min_eq_left ((one_le_div hx_pos).mpr hx), one_smul]

private theorem radialProj_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (x z : E) (hz : ‖z‖ ≤ R) :
    inner ℝ (x - radialProj R x) (z - radialProj R x) ≤ 0 := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · rw [norm_eq_zero.mp hx0.symm]; simp [radialProj]
  · rw [radialProj]; set α := min 1 (R / ‖x‖); have hα1 : α ≤ 1 := min_le_left _ _
    rcases eq_or_lt_of_le hα1 with hα_eq | hα_lt
    · simp [hα_eq]
    · have hα_lt' : R / ‖x‖ < 1 := by simpa [α] using hα_lt
      have hαx : α * ‖x‖ = R := by
        dsimp only [α]; rw [min_eq_right hα_lt'.le, div_mul_cancel₀ R hx_pos.ne']
      rw [show x - α • x = (1 - α) • x by rw [sub_smul, one_smul], inner_smul_left,
        RCLike.conj_to_real]
      refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα1) ?_
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hin : inner ℝ x z ≤ ‖x‖ * R :=
        (real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg x))
      nlinarith

private theorem lipschitzWith_radialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 1 (radialProj (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := radialProj R x; set py := radialProj R y
  have h1 := radialProj_orth x py (norm_radialProj_le hR y)
  have h2 := radialProj_orth y px (norm_radialProj_le hR x)
  have hsum : inner ℝ ((x - y) - (px - py)) (px - py) ≥ 0 := by
    have h_id : inner ℝ ((x - y) - (px - py)) (px - py) =
        -(inner ℝ (x - px) (py - px) + inner ℝ (y - py) (px - py)) := by
      have hsub1 : (x - y) - (px - py) = (x - px) - (y - py) := by abel
      rw [hsub1, inner_sub_left, show py - px = -(px - py) by abel, inner_neg_right]; ring
    linarith
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum
  have hsq : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ :=
    (sub_nonneg.mp hsum).trans (real_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (px - py)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hpos

private theorem volume_real_closedBall_euclidean (d : ℕ) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space d)).real (Metric.closedBall x r) =
      (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d := by
  rw [Measure.real_def, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real_def, mul_comm]

private theorem pow_sub_pow_le_of_le {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R) (d : ℕ) :
    b ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  have haR : a ≤ R := hab.trans hbR
  rw [← geom_sum₂_mul b a d]
  have hsum : (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i)) ≤ (d : ℝ) * R ^ (d - 1) := by
    calc (∑ i ∈ Finset.range d, b ^ i * a ^ (d - 1 - i))
        ≤ ∑ _i ∈ Finset.range d, R ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          calc b ^ i * a ^ (d - 1 - i)
              ≤ R ^ i * R ^ (d - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ hb hbR i) (pow_le_pow_left₀ ha haR _)
                  (pow_nonneg ha _) (pow_nonneg (ha.trans haR) i)
            _ = R ^ (d - 1) := by rw [← pow_add, Nat.add_sub_of_le hid]
      _ = (d : ℝ) * R ^ (d - 1) := by simp
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hab)

private theorem abs_pow_sub_pow_le {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haR : a ≤ R)
    (hbR : b ≤ R) (d : ℕ) : |a ^ d - b ^ d| ≤ (d : ℝ) * R ^ (d - 1) * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab d)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact pow_sub_pow_le_of_le ha hab hbR d
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hba d)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact pow_sub_pow_le_of_le hb hba haR d

private theorem measurable_topCommWeight {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] (x : Space d) :
    Measurable fun p : PhaseSpace d ↦ K (rankMass ρ x (dist x p.1)) := by
  have hr : Measurable fun p : PhaseSpace d ↦ rankMass ρ x (dist x p.1) :=
    (Monotone.measurable fun _ _ h ↦ rankMass_mono ρ x h).comp
      (continuous_const.dist continuous_fst).measurable
  exact (continuousOn_iff_continuous_domRestrict.mp hK.2.2.1.continuousOn).measurable.comp
    (hr.subtype_mk (h := fun p ↦ rankMass_mem_Icc ρ x (dist x p.1)))

private theorem integrable_topCommWeight_smul_snd {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {ρ : Measure (Space d)} [IsProbabilityMeasure ρ] {f : Measure (PhaseSpace d)}
    [IsProbabilityMeasure f] {Rv : ℝ}
    (hsupp : f (Set.univ ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) (x : Space d) :
    Integrable (fun p : PhaseSpace d ↦ K (rankMass ρ x (dist x p.1)) • p.2) f := by
  refine Integrable.of_bound
    ((measurable_topCommWeight hK ρ x).aestronglyMeasurable.smul
      continuous_snd.aestronglyMeasurable)
    (K 0 * max Rv 0) ?_
  filter_upwards [ae_iff.mpr hsupp] with p hp
  simp only [Set.mem_prod, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_and] at hp
  have hm := rankMass_mem_Icc ρ x (dist x p.1)
  rw [norm_smul, Real.norm_of_nonneg (hK.nonneg hm)]
  exact mul_le_mul (hK.le_zero hm) (hp.trans (le_max_left _ _))
    (norm_nonneg p.2) (hK.nonneg ⟨le_rfl, zero_le_one⟩)

private theorem norm_sub_le_integral_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X V : ℝ → E} {T B : ℝ}
    (hX_cont : ContinuousOn X (Set.Icc 0 T)) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hX_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt X (V t) t)
    (hV_bound : ∀ t ∈ Set.Icc 0 T, ‖V t‖ ≤ B) :
    ∀ t ∈ Set.Icc 0 T, ‖X t‖ ≤ ‖X 0‖ + t * B := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · have hint_V : IntervalIntegrable V volume 0 t :=
      (hV_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hX_eq : X t - X 0 = ∫ s in (0 : ℝ)..t, V s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
        (fun s hs ↦ hX_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) hint_V
        ((hX_cont 0 ⟨le_rfl, ht_pos.le.trans ht.2⟩).mono_left
          (nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsGT ht_pos] with s hs
            exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)))
        ((hX_cont t ht).mono_left
          (nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
            exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)))).symm
    have hnorm_diff : ‖X t - X 0‖ ≤ t * B := by
      rw [hX_eq]
      have hb : ∀ s ∈ Set.uIoc 0 t, ‖V s‖ ≤ B := fun s hs ↦ by
        rw [Set.uIoc_of_le ht.1] at hs; exact hV_bound s ⟨hs.1.le, hs.2.trans ht.2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
      rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
    linarith [norm_le_norm_add_norm_sub' (X t) (X 0)]

private lemma pos_of_prob_hasBoundedDensity_prod_closedBall {d : ℕ} [NeZero d]
    {f₀ : ProbabilityMeasure (PhaseSpace d)} {M₀ Rx Rv : ℝ}
    (hf₀_dens : HasBoundedDensity (f₀ : Measure (PhaseSpace d)) M₀)
    (hf₀_supp : (f₀ : Measure (PhaseSpace d))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0) :
    0 < M₀ ∧ 0 < Rx ∧ 0 < Rv := by
  have hnt : Nontrivial (Space d) := by
    have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    infer_instance
  have hvol0 : (volume : Measure (Space d)) {0} = 0 := by simp
  have hM : 0 < M₀ := by
    by_contra hle
    have h0 : (f₀ : Measure (PhaseSpace d)) univ ≤ 0 := by
      simpa [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] using hf₀_dens.measure_le univ
    exact absurd (le_antisymm h0 bot_le) (by simp)
  have hRx : 0 < Rx := by
    by_contra hle
    have hsub : Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
        ({0} : Set (Space d)) ×ˢ univ := fun p hp ↦
      ⟨Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp
        ((show ‖p.1‖ ≤ Rx by simpa [Metric.mem_closedBall] using hp.1).trans
          (not_lt.mp hle))), trivial⟩
    have hv_zero : (volume : Measure (PhaseSpace d)) (({0} : Set (Space d)) ×ˢ univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hvol0, zero_mul]
    have hcb0 : (f₀ : Measure (PhaseSpace d))
        (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) = 0 :=
      le_antisymm ((measure_mono hsub).trans ((hf₀_dens.measure_le _).trans_eq
        (by rw [hv_zero, mul_zero]))) bot_le
    have huniv : (f₀ : Measure (PhaseSpace d)) univ ≤
        (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) +
          (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ :=
      (measure_mono (by simp)).trans (measure_union_le _ _)
    rw [hcb0, hf₀_supp, add_zero, measure_univ] at huniv
    exact absurd huniv (by simp)
  refine ⟨hM, hRx, ?_⟩
  by_contra hle
  have hsub : Metric.closedBall (0 : Space d) Rx ×ˢ Metric.closedBall (0 : Space d) Rv ⊆
      (univ : Set (Space d)) ×ˢ ({0} : Set (Space d)) := fun p hp ↦
    ⟨trivial, Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp
      ((show ‖p.2‖ ≤ Rv by simpa [Metric.mem_closedBall] using hp.2).trans
        (not_lt.mp hle)))⟩
  have hv_zero : (volume : Measure (PhaseSpace d)) ((univ : Set (Space d)) ×ˢ {0}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvol0, mul_zero]
  have hcb0 : (f₀ : Measure (PhaseSpace d))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) = 0 :=
    le_antisymm ((measure_mono hsub).trans ((hf₀_dens.measure_le _).trans_eq
      (by rw [hv_zero, mul_zero]))) bot_le
  have huniv : (f₀ : Measure (PhaseSpace d)) univ ≤
      (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv) +
        (f₀ : Measure (PhaseSpace d)) (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ :=
    (measure_mono (by simp)).trans (measure_union_le _ _)
  rw [hcb0, hf₀_supp, add_zero, measure_univ] at huniv
  exact absurd huniv (by simp)

private lemma eq_zero_of_le_const_mul_integral {C T : ℝ} (hC : 0 ≤ C)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ t ∈ Icc 0 T, 0 ≤ h t)
    (hh_le : ∀ t ∈ Icc 0 T, h t ≤ C * ∫ s in (0 : ℝ)..t, h s) :
    ∀ t ∈ Icc 0 T, h t = 0 := by
  let I_fn : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, h s
  let G : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * I_fn t
  have hI_deriv (s : ℝ) : HasDerivAt I_fn (h s) s :=
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 s)
      hh_cont.stronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
  have hG_deriv (s : ℝ) :
      HasDerivAt G (Real.exp (-C * s) * (h s - C * I_fn s)) s := by
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-C * r)) (Real.exp (-C * s) * (-C)) s := by
      simpa using (hasDerivAt_id s |>.const_mul (-C)).exp
    exact (hd_exp.mul (hI_deriv s)).congr_deriv (by ring)
  have hG_cont : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Differentiable.continuous fun s ↦ (hI_deriv s).differentiableAt)
  intro t ht
  have hGt_le : G t ≤ 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [G, I_fn]
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G
        (fun s ↦ Real.exp (-C * s) * (h s - C * I_fn s)) ht_pos
        (hG_cont.continuousOn) fun s _ ↦ hG_deriv s
      have hcIcc : c ∈ Icc 0 T := ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
      have hd_nonpos : Real.exp (-C * c) * (h c - C * I_fn c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hh_le c hcIcc))
      have hG0 : G 0 = 0 := by simp [G, I_fn]
      rw [hG0, sub_zero, sub_zero] at hc_eq
      have hdiv_le : G t / t ≤ 0 := hc_eq ▸ hd_nonpos
      exact ((div_nonpos_iff.mp hdiv_le).resolve_left fun h ↦ absurd ht_pos (not_lt.mpr h.2)).1
  have hIt_le : I_fn t ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hGt_le (Real.exp_pos (C * t)).le
    rwa [mul_zero, ← mul_assoc, ← Real.exp_add, show C * t + -C * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
  exact le_antisymm ((hh_le t ht).trans (mul_nonpos_of_nonneg_of_nonpos hC hIt_le)) (hh_nn t ht)

/-- Integral Grönwall bound comparing two `ODE.nonautonomousFlow` trajectories along a continuous
source discrepancy `B`. -/
theorem dist_nonautonomousFlow_perturbation_integral_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (v₁ v₂ : ℝ → F → F) {L₁ L₂ : ℝ≥0}
    (hv₁_cont : Continuous (uncurry v₁)) (hv₁_lip : ∀ s, LipschitzWith L₁ (v₁ s))
    (hv₁_bound : ∃ M, ∀ s, ‖v₁ s 0‖ ≤ M)
    (hv₂_cont : Continuous (uncurry v₂)) (hv₂_lip : ∀ s, LipschitzWith L₂ (v₂ s))
    (hv₂_bound : ∃ M, ∀ s, ‖v₂ s 0‖ ≤ M)
    {T : ℝ} {B : ℝ → ℝ} (hB_cont : Continuous B) (hB_nn : ∀ s ∈ Icc 0 T, 0 ≤ B s)
    (z : F)
    (hdiff : ∀ s ∈ Icc 0 T,
      ‖v₁ s (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 s z) -
        v₂ s (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 s z)‖ ≤ B s) :
    ∀ t ∈ Icc 0 T,
      dist (ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 t z)
        (ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 t z) ≤
        Real.exp ((L₁ : ℝ) * T) * ∫ s in (0 : ℝ)..t, B s := by
  let u₁ : ℝ → F := fun s ↦ ODE.nonautonomousFlow v₁ hv₁_cont hv₁_lip hv₁_bound 0 s z
  let u₂ : ℝ → F := fun s ↦ ODE.nonautonomousFlow v₂ hv₂_cont hv₂_lip hv₂_bound 0 s z
  have hu₁_cont : Continuous u₁ :=
    ODE.continuous_nonautonomousFlow_right v₁ hv₁_cont hv₁_lip hv₁_bound 0 z
  have hu₂_cont : Continuous u₂ :=
    ODE.continuous_nonautonomousFlow_right v₂ hv₂_cont hv₂_lip hv₂_bound 0 z
  let q : ℝ → ℝ := fun s ↦ dist (u₁ s) (u₂ s)
  have hq_cont : Continuous q := hu₁_cont.dist hu₂_cont
  let g_rhs : ℝ → ℝ := fun r ↦ (L₁ : ℝ) * q r + B r
  have hg_cont : Continuous g_rhs := (continuous_const.mul hq_cont).add hB_cont
  let Q : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g_rhs r
  have hQ_deriv (s : ℝ) : HasDerivAt Q (g_rhs s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hq_le_Q : ∀ s ∈ Icc 0 T, q s ≤ Q s := fun s hs ↦ by
    have h1 := ODE.nonautonomousFlow_eq_integral v₁ hv₁_cont hv₁_lip hv₁_bound 0 s z
    have h2 := ODE.nonautonomousFlow_eq_integral v₂ hv₂_cont hv₂_lip hv₂_bound 0 s z
    have hf₁_cont : Continuous (fun r ↦ v₁ r (u₁ r)) :=
      hv₁_cont.comp (continuous_id.prodMk hu₁_cont)
    have hf₂_cont : Continuous (fun r ↦ v₂ r (u₂ r)) :=
      hv₂_cont.comp (continuous_id.prodMk hu₂_cont)
    have hsub_eq : u₁ s - u₂ s = ∫ r in (0 : ℝ)..s, (v₁ r (u₁ r) - v₂ r (u₂ r)) := by
      rw [intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable 0 s)
        (hf₂_cont.intervalIntegrable 0 s)]
      dsimp only [u₁, u₂]; rw [h1, h2]; abel
    dsimp only [q, Q]
    rw [dist_eq_norm, hsub_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (.of_forall fun r hr ↦ ?_)
      (hg_cont.intervalIntegrable 0 s)
    have hrIcc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
    have htri : ‖v₁ r (u₁ r) - v₂ r (u₂ r)‖ ≤
        ‖v₁ r (u₁ r) - v₁ r (u₂ r)‖ + ‖v₁ r (u₂ r) - v₂ r (u₂ r)‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (v₁ r (u₁ r) - v₁ r (u₂ r)) (v₁ r (u₂ r) - v₂ r (u₂ r))
    have hlip_r : ‖v₁ r (u₁ r) - v₁ r (u₂ r)‖ ≤ (L₁ : ℝ) * q r := by
      simpa only [q, dist_eq_norm] using (hv₁_lip r).dist_le_mul (u₁ r) (u₂ r)
    exact htri.trans (add_le_add hlip_r (hdiff r hrIcc))
  let b_exp : ℝ → ℝ := fun r ↦ Real.exp (-(L₁ : ℝ) * r) * B r
  have hb_exp_cont : Continuous b_exp :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hB_cont
  let H : ℝ → ℝ := fun s ↦ Real.exp (-(L₁ : ℝ) * s) * Q s - ∫ r in (0 : ℝ)..s, b_exp r
  have hH_deriv (s : ℝ) :
      HasDerivAt H (Real.exp (-(L₁ : ℝ) * s) * ((L₁ : ℝ) * (q s - Q s))) s := by
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (-(L₁ : ℝ) * r))
        (Real.exp (-(L₁ : ℝ) * s) * (-(L₁ : ℝ))) s := by
      simpa using (hasDerivAt_id s |>.const_mul (-(L₁ : ℝ))).exp
    have hd_int : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, b_exp r) (b_exp s) s :=
      intervalIntegral.integral_hasDerivAt_right (hb_exp_cont.intervalIntegrable 0 s)
        hb_exp_cont.stronglyMeasurable.stronglyMeasurableAtFilter hb_exp_cont.continuousAt
    exact ((hd_exp.mul (hQ_deriv s)).sub hd_int).congr_deriv (by
      dsimp only [g_rhs, b_exp]; ring)
  have hH_cont : Continuous H :=
    Differentiable.continuous fun s ↦ (hH_deriv s).differentiableAt
  intro t ht
  have hHt_le : H t ≤ 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [H, Q]
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope H
        (fun s ↦ Real.exp (-(L₁ : ℝ) * s) * ((L₁ : ℝ) * (q s - Q s))) ht_pos
        hH_cont.continuousOn fun s _ ↦ hH_deriv s
      have hcIcc : c ∈ Icc 0 T := ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
      have hd_nonpos : Real.exp (-(L₁ : ℝ) * c) * ((L₁ : ℝ) * (q c - Q c)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos L₁.coe_nonneg (sub_nonpos.mpr (hq_le_Q c hcIcc)))
      have hH0 : H 0 = 0 := by simp [H, Q]
      rw [hH0, sub_zero, sub_zero] at hc_eq
      have hdiv_le : H t / t ≤ 0 := hc_eq ▸ hd_nonpos
      exact ((div_nonpos_iff.mp hdiv_le).resolve_left fun h ↦ absurd ht_pos (not_lt.mpr h.2)).1
  have hint_le : (∫ r in (0 : ℝ)..t, b_exp r) ≤ ∫ r in (0 : ℝ)..t, B r := by
    refine intervalIntegral.integral_mono_on ht.1 (hb_exp_cont.intervalIntegrable 0 t)
      (hB_cont.intervalIntegrable 0 t) fun r hr ↦ ?_
    have hexp1 : Real.exp (-(L₁ : ℝ) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [L₁.coe_nonneg, hr.1])
    calc Real.exp (-(L₁ : ℝ) * r) * B r ≤ 1 * B r :=
          mul_le_mul_of_nonneg_right hexp1 (hB_nn r ⟨hr.1, hr.2.trans ht.2⟩)
      _ = B r := one_mul _
  have hQ_exp_le : Real.exp (-(L₁ : ℝ) * t) * Q t ≤ ∫ r in (0 : ℝ)..t, B r :=
    (sub_nonpos.mp hHt_le).trans hint_le
  have hQt_le : Q t ≤ Real.exp ((L₁ : ℝ) * T) * ∫ r in (0 : ℝ)..t, B r := by
    have hmul := mul_le_mul_of_nonneg_left hQ_exp_le (Real.exp_pos ((L₁ : ℝ) * t)).le
    rw [← mul_assoc, ← Real.exp_add, show (L₁ : ℝ) * t + -(L₁ : ℝ) * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..t, B r :=
      intervalIntegral.integral_nonneg ht.1 fun r hr ↦ hB_nn r ⟨hr.1, hr.2.trans ht.2⟩
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L₁.coe_nonneg)) hint_nn)
  exact (hq_le_Q t ht).trans hQt_le

end Helpers

/-! ### 2. A Priori Support Contraction and $L^\infty$ Density Propagation -/
section APrioriSupportAndDensity

private lemma inner_topCuckerSmaleField_le_excess {d : ℕ}
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ] {B_v Rv : ℝ} (hBv : 0 ≤ B_v)
    (hsupp_v : μ (Set.univ ×ˢ Metric.closedBall 0 B_v)ᶜ = 0)
    (x v : Space d) (hv : Rv < ‖v‖) :
    inner ℝ v (topCuckerSmaleField K (spatialMarginal μ) μ x v) ≤
      K 0 * ‖v‖ * max 0 (B_v - Rv) := by
  rw [topCuckerSmaleField_def]
  have hint1 := integrable_topCommWeight_smul_snd (ρ := spatialMarginal μ) (f := μ) hK hsupp_v x
  have hint2 : Integrable (fun p : PhaseSpace d ↦
      K (rankMass (spatialMarginal μ) x (dist x p.1)) • v) μ :=
    (Integrable.of_bound (measurable_topCommWeight hK (spatialMarginal μ) x).aestronglyMeasurable
      (K 0) (.of_forall fun p ↦ by
        have hm := rankMass_mem_Icc (spatialMarginal μ) x (dist x p.1)
        rw [Real.norm_of_nonneg (hK.nonneg hm)]; exact hK.le_zero hm)).smul_const v
  have hint : Integrable (fun p : PhaseSpace d ↦
      K (rankMass (spatialMarginal μ) x (dist x p.1)) • (p.2 - v)) μ := by
    simp_rw [smul_sub]; exact hint1.sub hint2
  change (innerSL ℝ v) (∫ p, _ ∂μ) ≤ _
  rw [← (innerSL ℝ v).integral_comp_comm hint]
  have hae : ∀ᵐ p ∂μ,
      inner ℝ v (K (rankMass (spatialMarginal μ) x (dist x p.1)) • (p.2 - v)) ≤
        K 0 * ‖v‖ * max 0 (B_v - Rv) := by
    filter_upwards [ae_iff.mpr hsupp_v] with p hp
    simp only [Set.mem_prod, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_and] at hp
    have hm := rankMass_mem_Icc (spatialMarginal μ) x (dist x p.1)
    rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    have hin : inner ℝ v p.2 ≤ ‖v‖ * B_v :=
      (real_inner_le_norm v p.2).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg v))
    have hK_nn := hK.nonneg hm
    have hK_le := hK.le_zero hm
    have hK0_nn := hK.nonneg ⟨le_rfl, zero_le_one⟩
    rcases le_or_gt B_v ‖v‖ with hle | hgt
    · calc K (rankMass (spatialMarginal μ) x (dist x p.1)) * (inner ℝ v p.2 - ‖v‖ ^ 2)
          ≤ K (rankMass (spatialMarginal μ) x (dist x p.1)) * (‖v‖ * B_v - ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hK_nn
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_nn (by nlinarith [norm_nonneg v])
        _ ≤ K 0 * ‖v‖ * max 0 (B_v - Rv) :=
            mul_nonneg (mul_nonneg hK0_nn (norm_nonneg v)) (le_max_left _ _)
    · have hsub_le : B_v - ‖v‖ ≤ max 0 (B_v - Rv) :=
        (sub_le_sub_left hv.le B_v).trans (le_max_right 0 (B_v - Rv))
      calc K (rankMass (spatialMarginal μ) x (dist x p.1)) * (inner ℝ v p.2 - ‖v‖ ^ 2)
          ≤ K (rankMass (spatialMarginal μ) x (dist x p.1)) * (‖v‖ * (B_v - ‖v‖)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hK_nn
        _ ≤ K 0 * (‖v‖ * (B_v - ‖v‖)) :=
            mul_le_mul_of_nonneg_right hK_le (mul_nonneg (norm_nonneg v) (by linarith))
        _ ≤ K 0 * (‖v‖ * max 0 (B_v - Rv)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsub_le (norm_nonneg v)) hK0_nn
        _ = K 0 * ‖v‖ * max 0 (B_v - Rv) := by ring
  exact (integral_mono_ae ((innerSL ℝ v).integrable_comp hint)
    (integrable_const _) hae).trans_eq (by simp)

/-- **A priori support contraction and $L^\infty$ density bound (``,
`main.tex:1052-1060` & `1072-1077`)**: any weakly continuous bounded-density weak solution
`IsWeakTopCuckerSmaleSol K f₀ f T` with bounded support on `[0, T]` satisfies
`HasBoundedDensity (f t) (M₀ * exp (d * γ * t))` and
`(f t) (closedBall 0 (Rx + t * Rv) ×ˢ closedBall 0 Rv)ᶜ = 0` for all `t ∈ [0, T]`. -/
theorem support_and_density_of_isWeakTopCuckerSmaleSol {d : ℕ} [NeZero d]
    {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ} (hK : StandingKernelAssumptions K L_K γ)
    {f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {M₀ Rx Rv T : ℝ} (hT : 0 < T)
    (hf₀_dens : HasBoundedDensity
      (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M₀)
    (hf₀_supp : (f₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)ᶜ = 0)
    {f : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hsol : IsWeakTopCuckerSmaleSol K f₀ f T)
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    {M_f R_max : ℝ}
    (hf_dens : ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) M_f)
    (hf_supp : ∀ t ∈ Set.Icc 0 T,
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 R_max ×ˢ Metric.closedBall 0 R_max)ᶜ = 0) :
    ∀ t ∈ Set.Icc 0 T,
      HasBoundedDensity (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (M₀ * Real.exp ((d : ℝ) * γ * t)) ∧
      (f t : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall 0 (Rx + t * Rv) ×ˢ Metric.closedBall 0 Rv)ᶜ = 0 := by
  obtain ⟨hM₀_pos, hRx_pos, hRv_pos⟩ :=
    pos_of_prob_hasBoundedDensity_prod_closedBall hf₀_dens hf₀_supp
  set M_f' : ℝ := max M_f 0; have hMf' : 0 ≤ M_f' := le_max_right _ _
  set R_m : ℝ := max R_max (max Rx Rv)
  have hRm_pos : 0 < R_m := lt_of_lt_of_le hRx_pos ((le_max_left Rx Rv).trans (le_max_right _ _))
  have hf_dens' : ∀ t ∈ Icc 0 T, HasBoundedDensity (f t : Measure (PhaseSpace d)) M_f' :=
    fun t ht ↦ hasBoundedDensity_mono (le_max_left _ _) (hf_dens t ht)
  have hf_supp' : ∀ t ∈ Icc 0 T,
      (f t : Measure (PhaseSpace d)) (Metric.closedBall 0 R_m ×ˢ Metric.closedBall 0 R_m)ᶜ = 0 :=
    fun t ht ↦ measure_mono_null (compl_subset_compl.mpr (prod_mono
      (Metric.closedBall_subset_closedBall (le_max_left R_max _))
      (Metric.closedBall_subset_closedBall (le_max_left R_max _)))) (hf_supp t ht)
  have hsupp_v' (t : ℝ) (ht : t ∈ Icc 0 T) :
      (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 R_m)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (prod_mono_left (subset_univ _))) (hf_supp' t ht)
  set c_d := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hc_nn : 0 ≤ c_d := ENNReal.toReal_nonneg
  set M_ρ : ℝ := M_f' * c_d * R_m ^ d; have hM_ρ : 0 ≤ M_ρ := by positivity
  have hρ_bound (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasBoundedDensity (spatialMarginal (f t : Measure (PhaseSpace d))) M_ρ := by
    have h1 := hasBoundedDensity_spatialMarginal (hsupp_v' t ht) (hf_dens' t ht)
    rwa [volume_real_closedBall_euclidean d 0 hRm_pos.le, ← mul_assoc] at h1
  set R_x0 : ℝ := Rx + T * R_m; have hRx0 : 0 ≤ R_x0 := by positivity
  set clampT : ℝ → ℝ := fun t ↦ max 0 (min t T)
  have hclampT_mem (t : ℝ) : clampT t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclampT_eq {t : ℝ} (ht : t ∈ Icc 0 T) : clampT t = t := by
    simp [clampT, min_eq_left ht.2, max_eq_right ht.1]
  let A_trunc : ℝ → Space d → Space d := fun t x ↦
    topAvgVelocityField K (spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
      (f (clampT t) : Measure (PhaseSpace d)) (radialProj R_x0 x)
  have hA_cont : Continuous (uncurry A_trunc) :=
    (continuousOn_topAvgVelocityField hK hf_cont hMf' hRm_pos.le hRm_pos.le hf_dens'
      hf_supp').comp_continuous
      (((continuous_const.max (continuous_id.min continuous_const)).comp continuous_fst).prodMk
        ((lipschitzWith_radialProj hRx0).continuous.comp continuous_snd))
      fun q ↦ ⟨hclampT_mem q.1, trivial⟩
  set L_A : ℝ≥0 := ⟨(L_K : ℝ) * (2 * (d : ℝ) * c_d * M_ρ * (R_x0 + R_m) ^ (d - 1)) * R_m,
    by positivity⟩
  have hA_lip (t : ℝ) : LipschitzWith L_A (A_trunc t) := by
    have hlip_on := lipschitzOnWith_topAvgVelocityField_closedBall hK hM_ρ hRm_pos.le hRm_pos.le
      hRx0 (hρ_bound _ (hclampT_mem t)) (hf_supp' _ (hclampT_mem t))
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hx : radialProj R_x0 x ∈ Metric.closedBall 0 R_x0 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRx0 x
    have hy : radialProj R_x0 y ∈ Metric.closedBall 0 R_x0 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_radialProj_le hRx0 y
    exact (hlip_on.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_left
      (by simpa using (lipschitzWith_radialProj hRx0).dist_le_mul x y) L_A.coe_nonneg)
  have hv_cont := continuous_uncurry_shearDampedField hA_cont γ
  have hv_lip := lipschitzWith_shearDampedField γ hA_lip
  have hv_bound := exists_norm_zero_le_shearDampedField (A := A_trunc) γ
    ⟨K 0 * R_m, fun t ↦ by
      have h := norm_topCuckerSmaleField_le K
        (ρ := spatialMarginal (f (clampT t) : Measure (PhaseSpace d)))
        (hsupp_v' _ (hclampT_mem t)) (fun z hz ↦ ⟨hK.nonneg hz, hK.le_zero hz⟩)
        (radialProj R_x0 0) 0
      simpa [topCuckerSmaleField_def, topAvgVelocityField_def, A_trunc] using h⟩
  let Ψ : ℝ → PhaseSpace d → PhaseSpace d := fun t z ↦
    ODE.nonautonomousFlow (shearDampedField A_trunc γ) hv_cont hv_lip hv_bound 0 t z
  let K₀ : Set (PhaseSpace d) := Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv
  have hf₀_K₀ : (f₀ : Measure (PhaseSpace d)) K₀ᶜ = 0 := hf₀_supp
  obtain ⟨_, Φ, hΦ_ae, hmap_Φ⟩ := (isWeakTopCuckerSmaleSol_iff_map K f₀ f T).mp hsol
  have hae_eq : ∀ᵐ z ∂(f₀ : Measure (PhaseSpace d)), ∀ t ∈ Icc 0 T, Φ t z = Ψ t z := by
    filter_upwards [ae_iff.mpr hf₀_supp, hΦ_ae.2] with z hzK₀ ⟨hΦ0, hΦ_cont, hΦ_deriv⟩
    have hz_x : ‖z.1‖ ≤ Rx := by simpa [K₀, Metric.mem_closedBall] using hzK₀.1
    have hz_v : ‖z.2‖ ≤ R_m :=
      (by simpa [K₀, Metric.mem_closedBall] using hzK₀.2 : ‖z.2‖ ≤ Rv).trans
      ((le_max_right Rx Rv).trans (le_max_right R_max _))
    have hbound := apriori_topTrajectory_bound hK hRm_pos.le hsupp_v'
      (continuous_fst.comp_continuousOn hΦ_cont) (continuous_snd.comp_continuousOn hΦ_cont)
      (fun s hs ↦ (hΦ_deriv s hs).1) (fun s hs ↦ (hΦ_deriv s hs).2)
    have hode : ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ Φ r z) (shearDampedField A_trunc γ s (Φ s z)) s := fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      have hvel_int : Integrable Prod.snd (f s : Measure (PhaseSpace d)) :=
        Integrable.of_bound continuous_snd.aestronglyMeasurable R_m
          (by filter_upwards [ae_iff.mpr (hsupp_v' s hsIcc)] with p hp; simpa using hp)
      refine (hΦ_deriv s hs).1.prodMk ((hΦ_deriv s hs).2.congr_deriv ?_)
      rw [topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
        (hρ_bound s hsIcc) hvel_int hK.2.2.1.continuousOn (Φ s z).1 (Φ s z).2, hK.2.2.2]
      have h_norm : ‖(Φ s z).1‖ ≤ R_x0 := by
        have hb := (hbound s hsIcc).2
        change ‖(Φ s z).1‖ ≤ ‖(Φ 0 z).1‖ + T * max ‖(Φ 0 z).2‖ R_m at hb
        rw [hΦ0] at hb
        exact hb.trans (add_le_add hz_x
          (mul_le_mul_of_nonneg_left (max_le hz_v le_rfl) hT.le))
      dsimp only [A_trunc]; rw [hclampT_eq hsIcc, radialProj_eq_self h_norm]
    have heq := eq_nonautonomousFlow_of_hasDerivAt_Ioo (shearDampedField A_trunc γ) hv_cont hv_lip
      hv_bound hΦ_cont hode
    intro t ht; simpa [Ψ, hΦ0] using heq t ht
  have hmap_Ψ (t : ℝ) (ht : t ∈ Icc 0 T) :
      (f t : Measure (PhaseSpace d)) = (f₀ : Measure (PhaseSpace d)).map (Ψ t) := by
    rw [hmap_Φ t ht]
    exact Measure.map_congr (hae_eq.mono fun z hz ↦ hz t ht)
  have hΨ_ball : ∀ z ∈ K₀, ∀ t ∈ Icc 0 T, ‖(Ψ t z).1‖ ≤ R_x0 := by
    intro z hz t ht
    have hz_x : ‖z.1‖ ≤ Rx := by simpa [K₀, Metric.mem_closedBall] using hz.1
    have hz_v : ‖z.2‖ ≤ R_m := (by simpa [K₀, Metric.mem_closedBall] using hz.2 : ‖z.2‖ ≤ Rv).trans
      ((le_max_right Rx Rv).trans (le_max_right R_max _))
    have hΨ_cont := ODE.continuous_nonautonomousFlow_right (shearDampedField A_trunc γ)
      hv_cont hv_lip hv_bound 0 z
    have hΨ_deriv (s : ℝ) := ODE.hasDerivAt_nonautonomousFlow (shearDampedField A_trunc γ)
      hv_cont hv_lip hv_bound 0 s z
    have hV_le : ∀ s ∈ Icc 0 T, ‖(Ψ s z).2‖ ≤ R_m := by
      intro s hs; by_contra hgt; push Not at hgt
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦ by
        subst h0; simp [Ψ] at hgt; linarith
      set φ : ℝ → ℝ := fun u ↦ ‖(Ψ u z).2‖ ^ 2
      have hφ_cont : Continuous φ := (continuous_norm.comp (continuous_snd.comp hΨ_cont)).pow 2
      set S : Set ℝ := {u ∈ Icc 0 s | φ u ≤ R_m ^ 2}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hs.1⟩, by
        dsimp only [φ]; simp only [Ψ, ODE.nonautonomousFlow_self]
        exact pow_le_pow_left₀ (norm_nonneg _) hz_v 2⟩
      have hS_bdd : BddAbove S := ⟨s, fun _ hu ↦ hu.1.2⟩
      set s₀ : ℝ := sSup S
      have hs₀_mem : s₀ ∈ S :=
        (isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)).csSup_mem hS_ne hS_bdd
      have hlt2 : R_m ^ 2 < φ s := pow_lt_pow_left₀ hgt hRm_pos.le (by norm_num)
      have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
      have hgt_on : ∀ u ∈ Ioc s₀ s, R_m ^ 2 < φ u := fun u hu ↦ by
        by_contra hle; push Not at hle
        exact hu.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
      have hne_s₀ : (𝓝[Ioc s₀ s] s₀).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
      have hφ_s₀ : φ s₀ = R_m ^ 2 := le_antisymm hs₀_mem.2 (ge_of_tendsto
        ((hφ_cont.continuousAt (x := s₀)).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_iff.mpr (.of_forall fun u hu ↦ (hgt_on u hu).le)))
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
        (fun u ↦ 2 * inner ℝ (Ψ u z).2 (shearDampedField A_trunc γ u (Ψ u z)).2) hs₀_lt
        hφ_cont.continuousOn fun u _ ↦
          ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt u
            (hΨ_deriv u)).norm_sq
      have hcIcc : c ∈ Icc 0 T := ⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le.trans hs.2⟩
      have hVc_gt : R_m < ‖(Ψ c z).2‖ :=
        lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hgt_on c ⟨hc_mem.1, hc_mem.2.le⟩)
      have hvel_int : Integrable Prod.snd (f c : Measure (PhaseSpace d)) :=
        Integrable.of_bound continuous_snd.aestronglyMeasurable R_m
          (by filter_upwards [ae_iff.mpr (hsupp_v' c hcIcc)] with p hp; simpa using hp)
      have hderiv_eq : (shearDampedField A_trunc γ c (Ψ c z)).2 =
          topCuckerSmaleField K (spatialMarginal (f c : Measure (PhaseSpace d)))
            (f c : Measure (PhaseSpace d)) (radialProj R_x0 (Ψ c z).1) (Ψ c z).2 := by
        rw [shearDampedField_def,
          topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
          (hρ_bound c hcIcc) hvel_int hK.2.2.1.continuousOn _ _, hK.2.2.2]
        dsimp only [A_trunc]; rw [hclampT_eq hcIcc]
      have hdiss := inner_topCuckerSmaleField_le_excess hK hRm_pos.le (hsupp_v' c hcIcc)
        (radialProj R_x0 (Ψ c z).1) (Ψ c z).2 hVc_gt
      simp only [sub_self, max_self, mul_zero] at hdiss
      rw [hderiv_eq] at hc_eq
      have hpos_slope : 0 < (φ s - φ s₀) / (s - s₀) := div_pos (by linarith) (sub_pos.mpr hs₀_lt)
      linarith
    have hX_le := norm_sub_le_integral_of_hasDerivAt
      (continuous_fst.comp hΨ_cont).continuousOn (continuous_snd.comp hΨ_cont).continuousOn
      (fun s _ ↦ (ContinuousLinearMap.fst ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
        (hΨ_deriv s)) hV_le t ht
    change ‖(Ψ t z).1‖ ≤ ‖(Ψ 0 z).1‖ + t * R_m at hX_le
    have h0 : (Ψ 0 z).1 = z.1 := by simp [Ψ]
    rw [h0] at hX_le
    exact hX_le.trans (add_le_add hz_x (mul_le_mul_of_nonneg_right ht.2 hRm_pos.le))
  have hK₀_comp : IsCompact K₀ := (isCompact_closedBall 0 Rx).prod (isCompact_closedBall 0 Rv)
  have hK₀_ne : K₀.Nonempty := ⟨(0, 0), by simp [K₀, hRx_pos.le, hRv_pos.le]⟩
  let B_v : ℝ → ℝ := fun t ↦ sSup ((fun z : PhaseSpace d ↦ ‖(Ψ t z).2‖) '' K₀)
  have hBv_ge (t : ℝ) {z : PhaseSpace d} (hz : z ∈ K₀) : ‖(Ψ t z).2‖ ≤ B_v t :=
    le_csSup (hK₀_comp.image (continuous_norm.comp (continuous_snd.comp
      (ODE.lipschitzWith_nonautonomousFlow _ hv_cont hv_lip hv_bound 0 t).continuous))).bddAbove
      ⟨z, hz, rfl⟩
  have hBv_nn (t : ℝ) : 0 ≤ B_v t :=
    (norm_nonneg (Ψ t (0, 0)).2).trans (hBv_ge t ⟨by simp [hRx_pos.le], by simp [hRv_pos.le]⟩)
  have hBv_cont : Continuous B_v := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [Metric.continuousAt_iff]; intro ε hε
    have hΨ_joint : Continuous fun p : ℝ × PhaseSpace d ↦ ‖(Ψ p.1 p.2).2‖ :=
      continuous_norm.comp (continuous_snd.comp
        ((ODE.continuous_nonautonomousFlow (shearDampedField A_trunc γ)
          hv_cont hv_lip hv_bound).comp
          (((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk continuous_snd)))
    have hunif := Metric.uniformContinuousOn_iff.mp
      (((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
        hK₀_comp).uniformContinuousOn_of_continuous hΨ_joint.continuousOn)
      (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t ht ↦ ?_⟩
    have ht_mem : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
      have hlt1 : |t - t₀| < 1 := (Real.dist_eq t t₀ ▸ ht).trans_le (min_le_right δ 1)
      rw [abs_lt] at hlt1; constructor <;> linarith
    have ht₀_mem : t₀ ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
    have hdiff_z (z : PhaseSpace d) (hz : z ∈ K₀) :
        |‖(Ψ t z).2‖ - ‖(Ψ t₀ z).2‖| ≤ ε / 2 := by
      have hd : dist (t, z) (t₀, z) < δ := by
        simpa [Prod.dist_eq] using ht.trans_le (min_le_left δ 1)
      exact (Real.dist_eq _ _ ▸ hδ (t, z) ⟨ht_mem, hz⟩ (t₀, z) ⟨ht₀_mem, hz⟩ hd).le
    have hle1 : B_v t ≤ B_v t₀ + ε / 2 :=
      csSup_le (hK₀_ne.image _) (by
        rintro _ ⟨z, hz, rfl⟩
        linarith [(abs_le.mp (hdiff_z z hz)).2, hBv_ge t₀ hz])
    have hle2 : B_v t₀ ≤ B_v t + ε / 2 :=
      csSup_le (hK₀_ne.image _) (by
        rintro _ ⟨z, hz, rfl⟩
        linarith [(abs_le.mp (hdiff_z z hz)).1, hBv_ge t hz])
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hsupp_Bv (t : ℝ) (ht : t ∈ Icc 0 T) :
      (f t : Measure (PhaseSpace d)) (Set.univ ×ˢ Metric.closedBall 0 (B_v t))ᶜ = 0 := by
    rw [hmap_Ψ t ht, Measure.map_apply
      (ODE.lipschitzWith_nonautonomousFlow _ hv_cont hv_lip hv_bound 0 t).continuous.measurable
      (MeasurableSet.univ.prod isClosed_closedBall.measurableSet).compl]
    refine measure_mono_null (t := K₀ᶜ) (fun z hz hzK₀ ↦ hz ⟨trivial, ?_⟩) hf₀_K₀
    rw [Metric.mem_closedBall, dist_zero_right]; exact hBv_ge t hzK₀
  let h_exc : ℝ → ℝ := fun t ↦ max 0 (B_v t - Rv)
  have hh_cont : Continuous h_exc := continuous_const.max (hBv_cont.sub continuous_const)
  have hh_nn (t : ℝ) : 0 ≤ h_exc t := le_max_left 0 _
  have hV_z_bound (z : PhaseSpace d) (hz : z ∈ K₀) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖(Ψ t z).2‖ ≤ Rv + K 0 * ∫ s in (0 : ℝ)..t, h_exc s := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / (1 + T)
    have hε : 0 < ε := div_pos hδ (by positivity)
    let w : ℝ → ℝ := fun s ↦ Rv + ε * (1 + s) + K 0 * ∫ r in (0 : ℝ)..s, h_exc r
    suffices hw_le : ‖(Ψ t z).2‖ ≤ w t by
      refine hw_le.trans ?_
      dsimp only [w, ε]
      have hle_t : (δ / (1 + T)) * (1 + t) ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hδ.le
      linarith
    by_contra hgt; push Not at hgt
    have hz_v : ‖z.2‖ ≤ Rv := by simpa [K₀, Metric.mem_closedBall] using hz.2
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by
      subst h0; simp [Ψ, w] at hgt; linarith
    have hΨ_cont := ODE.continuous_nonautonomousFlow_right (shearDampedField A_trunc γ)
      hv_cont hv_lip hv_bound 0 z
    have hΨ_deriv (s : ℝ) := ODE.hasDerivAt_nonautonomousFlow (shearDampedField A_trunc γ)
      hv_cont hv_lip hv_bound 0 s z
    have hw_deriv (s : ℝ) : HasDerivAt w (ε + K 0 * h_exc s) s := by
      have hd_int : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, h_exc r) (h_exc s) s :=
        intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 s)
          hh_cont.stronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
      have hd_lin : HasDerivAt (fun u : ℝ ↦ Rv + ε * (1 + u)) ε s := by
        simpa using ((hasDerivAt_id s).const_add 1 |>.const_mul ε).const_add Rv
      exact hd_lin.add (hd_int.const_mul (K 0))
    let φ : ℝ → ℝ := fun s ↦ ‖(Ψ s z).2‖ - w s
    have hφ_cont : Continuous φ :=
      (continuous_norm.comp (continuous_snd.comp hΨ_cont)).sub
        (Differentiable.continuous fun s ↦ (hw_deriv s).differentiableAt)
    set S : Set ℝ := {s ∈ Icc 0 t | φ s ≤ 0}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, by
      dsimp only [φ, w]; simp only [Ψ, ODE.nonautonomousFlow_self,
        intervalIntegral.integral_same, mul_zero, add_zero]
      linarith⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    set s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S :=
      (isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)).csSup_mem hS_ne hS_bdd
    have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
      have : 0 < φ t := sub_pos.mpr hgt
      linarith [heq ▸ hs₀_mem.2]
    have hgt_on : ∀ u ∈ Ioc s₀ t, 0 < φ u := fun u hu ↦ by
      by_contra hle; push Not at hle
      exact hu.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
    have hne_s₀ : (𝓝[Ioc s₀ t] s₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
    have hφ_s₀ : φ s₀ = 0 := le_antisymm hs₀_mem.2 (ge_of_tendsto
      ((hφ_cont.continuousAt (x := s₀)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_iff.mpr (.of_forall fun u hu ↦ (hgt_on u hu).le)))
    have hφ_deriv_Ioo : ∀ u ∈ Ioo s₀ t, HasDerivAt φ
        (inner ℝ (Ψ u z).2 (shearDampedField A_trunc γ u (Ψ u z)).2 / ‖(Ψ u z).2‖ -
          (ε + K 0 * h_exc u)) u := fun u hu ↦ by
      have hu0 : 0 ≤ u := hs₀_mem.1.1.trans hu.1.le
      have hwu_gt : Rv < w u := by
        have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..u, h_exc r :=
          intervalIntegral.integral_nonneg hu0 fun r _ ↦ hh_nn r
        have hK0_nn := hK.nonneg ⟨le_rfl, zero_le_one⟩
        dsimp only [w]; nlinarith [hu0, hε, mul_nonneg hK0_nn hint_nn]
      have hVu_gt : Rv < ‖(Ψ u z).2‖ := hwu_gt.trans (sub_pos.mp (hgt_on u ⟨hu.1, hu.2.le⟩))
      have hVu_pos : 0 < ‖(Ψ u z).2‖ := hRv_pos.trans hVu_gt
      have hd_sq : HasDerivAt (fun r ↦ ‖(Ψ r z).2‖ ^ 2)
          (2 * inner ℝ (Ψ u z).2 (shearDampedField A_trunc γ u (Ψ u z)).2) u :=
        ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt u
          (hΨ_deriv u)).norm_sq
      have hd_norm : HasDerivAt (fun r ↦ ‖(Ψ r z).2‖)
          (inner ℝ (Ψ u z).2 (shearDampedField A_trunc γ u (Ψ u z)).2 / ‖(Ψ u z).2‖) u := by
        have heq_fn : (fun r ↦ ‖(Ψ r z).2‖) = fun r ↦ Real.sqrt (‖(Ψ r z).2‖ ^ 2) :=
          funext fun r ↦ (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq_fn]
        refine (hd_sq.sqrt (pow_pos hVu_pos 2).ne').congr_deriv ?_
        rw [Real.sqrt_sq hVu_pos.le]; field_simp [hVu_pos.ne']
      exact hd_norm.sub (hw_deriv u)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
      (fun u ↦ inner ℝ (Ψ u z).2 (shearDampedField A_trunc γ u (Ψ u z)).2 / ‖(Ψ u z).2‖ -
        (ε + K 0 * h_exc u)) hs₀_lt hφ_cont.continuousOn hφ_deriv_Ioo
    have hcIcc : c ∈ Icc 0 T := ⟨hs₀_mem.1.1.trans hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
    have hwc_gt : Rv < w c := by
      have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..c, h_exc r :=
        intervalIntegral.integral_nonneg hcIcc.1 fun r _ ↦ hh_nn r
      have hK0_nn := hK.nonneg ⟨le_rfl, zero_le_one⟩
      dsimp only [w]; nlinarith [hcIcc.1, hε, mul_nonneg hK0_nn hint_nn]
    have hVc_gt : Rv < ‖(Ψ c z).2‖ := hwc_gt.trans (sub_pos.mp (hgt_on c ⟨hc_mem.1, hc_mem.2.le⟩))
    have hVc_pos : 0 < ‖(Ψ c z).2‖ := hRv_pos.trans hVc_gt
    have hvel_int : Integrable Prod.snd (f c : Measure (PhaseSpace d)) :=
      Integrable.of_bound continuous_snd.aestronglyMeasurable R_m
        (by filter_upwards [ae_iff.mpr (hsupp_v' c hcIcc)] with p hp; simpa using hp)
    have hderiv_eq : (shearDampedField A_trunc γ c (Ψ c z)).2 =
        topCuckerSmaleField K (spatialMarginal (f c : Measure (PhaseSpace d)))
          (f c : Measure (PhaseSpace d)) (Ψ c z).1 (Ψ c z).2 := by
      rw [shearDampedField_def, topCuckerSmaleField_eq_topAvgVelocityField_sub_smul_of_continuousOn
        (hρ_bound c hcIcc) hvel_int hK.2.2.1.continuousOn _ _, hK.2.2.2]
      dsimp only [A_trunc]; rw [hclampT_eq hcIcc, radialProj_eq_self (hΨ_ball z hz c hcIcc)]
    have hdiss := inner_topCuckerSmaleField_le_excess hK (hBv_nn c) (hsupp_Bv c hcIcc)
      (Ψ c z).1 (Ψ c z).2 hVc_gt
    have hquot_le : inner ℝ (Ψ c z).2 (shearDampedField A_trunc γ c (Ψ c z)).2 / ‖(Ψ c z).2‖ ≤
        K 0 * h_exc c := by
      rw [hderiv_eq, div_le_iff₀ hVc_pos]
      exact hdiss.trans_eq (by dsimp only [h_exc]; ring)
    have hpos_slope : 0 < (φ t - φ s₀) / (t - s₀) :=
      div_pos (by rw [hφ_s₀, sub_zero]; exact sub_pos.mpr hgt) (sub_pos.mpr hs₀_lt)
    linarith
  have hh_zero : ∀ t ∈ Icc 0 T, h_exc t = 0 := by
    refine eq_zero_of_le_const_mul_integral (hK.nonneg ⟨le_rfl, zero_le_one⟩)
      hh_cont (fun t _ ↦ hh_nn t) fun t ht ↦ ?_
    have hBv_le : B_v t ≤ Rv + K 0 * ∫ s in (0 : ℝ)..t, h_exc s :=
      csSup_le (hK₀_ne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hV_z_bound z hz t ht)
    have hint_nn : 0 ≤ K 0 * ∫ s in (0 : ℝ)..t, h_exc s :=
      mul_nonneg (hK.nonneg ⟨le_rfl, zero_le_one⟩)
        (intervalIntegral.integral_nonneg ht.1 fun r _ ↦ hh_nn r)
    exact max_le hint_nn (by linarith)
  have hBv_le_Rv (t : ℝ) (ht : t ∈ Icc 0 T) : B_v t ≤ Rv := by
    have h0 := hh_zero t ht; dsimp only [h_exc] at h0
    have : B_v t - Rv ≤ 0 := (le_max_right 0 (B_v t - Rv)).trans h0.le
    linarith
  intro t ht
  refine ⟨?_, ?_⟩
  · rw [hmap_Ψ t ht]
    exact hasBoundedDensity_map_shearDampedFlow hA_cont hA_lip hv_cont hv_lip hv_bound
      hf₀_dens ht.1
  rw [hmap_Ψ t ht, Measure.map_apply
    (ODE.lipschitzWith_nonautonomousFlow _ hv_cont hv_lip hv_bound 0 t).continuous.measurable
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet.compl]
  refine measure_mono_null (t := K₀ᶜ) (fun z hz hzK₀ ↦ hz ?_) hf₀_K₀
  have hΨ_cont := ODE.continuous_nonautonomousFlow_right (shearDampedField A_trunc γ)
    hv_cont hv_lip hv_bound 0 z
  have hΨ_deriv (s : ℝ) := ODE.hasDerivAt_nonautonomousFlow (shearDampedField A_trunc γ)
    hv_cont hv_lip hv_bound 0 s z
  have hV_z : ∀ s ∈ Icc 0 T, ‖(Ψ s z).2‖ ≤ Rv :=
    fun s hs ↦ (hBv_ge s hzK₀).trans (hBv_le_Rv s hs)
  have hX_z := norm_sub_le_integral_of_hasDerivAt
    (continuous_fst.comp hΨ_cont).continuousOn (continuous_snd.comp hΨ_cont).continuousOn
    (fun s _ ↦ (ContinuousLinearMap.fst ℝ (Space d) (Space d)).hasFDerivAt.comp_hasDerivAt s
      (hΨ_deriv s)) hV_z t ht
  have hz_x : ‖z.1‖ ≤ Rx := by simpa [K₀, Metric.mem_closedBall] using hzK₀.1
  change ‖(Ψ t z).1‖ ≤ ‖(Ψ 0 z).1‖ + t * Rv at hX_z
  have h0 : (Ψ 0 z).1 = z.1 := by simp [Ψ]
  rw [h0] at hX_z
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith,
    by rw [Metric.mem_closedBall, dist_zero_right]; exact hV_z t ht⟩

end APrioriSupportAndDensity

end Papers.arxiv_2110_08099
end
