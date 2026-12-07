module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Andre Milzarek, Junwen Qiu,
   "Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality",
   arXiv:2110.04926 (v1), https://arxiv.org/abs/2110.04926. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04926.WeakConvergence

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Accumulation Point Set Properties and Uniformized Kurdyka--Łojasiewicz Inequalities

Limit-point set properties and uniformized Kurdyka--Łojasiewicz (`KL`) inequalities on compact
constant-level sets for both `QuasiAdditiveClass` and `LojasiewiczClass` from Xiao Li, Andre
Milzarek, and Junwen Qiu, *Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz
Inequality* (`arXiv:2110.04926v4`).

## Main declarations

* `Papers.arxiv_2110_04926.accumPointSet_nonempty_isCompact_tendsto_infDist`,
  `Papers.arxiv_2110_04926.accumPointSet_properties`,
  `Papers.arxiv_2110_04926.rr_limit_point_set`,
  `Papers.arxiv_2110_04926.rr_limit_point_set_eventually`: nonemptiness, compactness,
  stationarity, constant objective value, and distance-to-limit convergence of the accumulation
  point set.
* `Papers.arxiv_2110_04926.exists_uniform_kl_quasiAdditive`,
  `Papers.arxiv_2110_04926.exists_uniform_kl_lojasiewicz`,
  `Papers.arxiv_2110_04926.rr_uniform_kl_quasiAdditive`,
  `Papers.arxiv_2110_04926.rr_uniform_kl_lojasiewicz`: uniformized KL inequalities on compact
  constant-level sets for both `QuasiAdditiveClass` and `LojasiewiczClass`.

## Source correspondence

From `shuffling_kl_v10.tex`:

* `\label{lemma:limit point set}`: `accumPointSet_properties`, `rr_limit_point_set`,
  `rr_limit_point_set_eventually`.
* `\label{lemma:uniform KL}`, `\label{app:sec-unikl}`:
  `exists_uniform_kl_quasiAdditive`, `exists_uniform_kl_lojasiewicz`,
  `rr_uniform_kl_quasiAdditive`, `rr_uniform_kl_lojasiewicz`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2110_04926

/-! ### Accumulation Point Set and Uniformized Kurdyka--Łojasiewicz Inequality -/

section LimitPointAndUniformKL

private lemma accumPointSet_subset_closure_range {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    accumPointSet x ⊆ closure (Set.range x) := by
  intro xBar hxBar
  rw [mem_accumPointSet_iff] at hxBar
  obtain ⟨φ, _, hlim⟩ := hxBar
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun ℓ ↦ Set.mem_range_self (φ ℓ))

/-- For any bounded sequence `x : ℕ → EuclideanSpace ℝ (Fin n)`, its accumulation point set is
nonempty, compact, and approached in distance: `Metric.infDist (x t) (accumPointSet x) → 0`. -/
theorem accumPointSet_nonempty_isCompact_tendsto_infDist {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hB1 : SatisfiesAssumptionB1 x) :
    (accumPointSet x).Nonempty ∧ IsCompact (accumPointSet x) ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (accumPointSet x)) atTop (𝓝 0) := by
  have hbdd : Bornology.IsBounded (Set.range x) :=
    satisfiesAssumptionB1_iff_isBounded_range.1 hB1
  obtain ⟨xBar, _, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hbdd (fun t ↦ Set.mem_range_self t)
  refine ⟨⟨xBar, mem_accumPointSet_iff.2 ⟨φ, hφ, hlim⟩⟩,
    hbdd.isCompact_closure.of_isClosed_subset (isClosed_accumPointSet x)
      (accumPointSet_subset_closure_range x), ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ t in atTop, ε ≤ Metric.infDist (x t) (accumPointSet x) := by
    rw [Filter.frequently_atTop]
    intro N; obtain ⟨t, ht, hd⟩ := hnot N
    exact ⟨t, ht, by rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd⟩
  have hsub : ∃ᶠ t in atTop,
      x t ∈ Set.range x ∩ {y | ε ≤ Metric.infDist y (accumPointSet x)} :=
    hfreq.mono fun t ht ↦ ⟨Set.mem_range_self t, ht⟩
  obtain ⟨yBar, hy_clos, ψ, hψ, hy_lim⟩ :=
    tendsto_subseq_of_frequently_bounded (hbdd.subset Set.inter_subset_left) hsub
  have hy_in : yBar ∈ {y : EuclideanSpace ℝ (Fin n) | ε ≤ Metric.infDist y (accumPointSet x)} :=
    (isClosed_le continuous_const
      (Metric.continuous_infDist_pt (accumPointSet x))).closure_subset_iff.2
      Set.inter_subset_right hy_clos
  have hinf0 : Metric.infDist yBar (accumPointSet x) = 0 :=
    Metric.infDist_zero_of_mem (mem_accumPointSet_iff.2 ⟨ψ, hψ, hy_lim⟩)
  change ε ≤ Metric.infDist yBar (accumPointSet x) at hy_in; linarith

/-- General properties of the accumulation point set of a bounded sequence whose objective values
converge and whose accumulation points are stationary. -/
theorem accumPointSet_properties {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {fStar : ℝ}
    (hf_cont : Continuous f) (hB1 : SatisfiesAssumptionB1 x)
    (hlim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 fStar))
    (hcrit : accumPointSet x ⊆ critSet f) :
    (accumPointSet x).Nonempty ∧ IsCompact (accumPointSet x) ∧
      accumPointSet x ⊆ critSet f ∧ (∀ xBar ∈ accumPointSet x, f xBar = fStar) ∧
      Tendsto (fun t ↦ Metric.infDist (x t) (accumPointSet x)) atTop (𝓝 0) := by
  obtain ⟨hne, hcomp, hdist⟩ := accumPointSet_nonempty_isCompact_tendsto_infDist hB1
  refine ⟨hne, hcomp, hcrit, fun xBar hxBar ↦ ?_, hdist⟩
  obtain ⟨φ, hφ, hφ_lim⟩ := (mem_accumPointSet_iff).1 hxBar
  exact tendsto_nhds_unique ((hf_cont.tendsto xBar).comp hφ_lim) (hlim.comp hφ.tendsto_atTop)

/-- Eventual-step-size limit-point set properties for Random Reshuffling. -/
theorem rr_limit_point_set_eventually {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∃ t₁ ≥ 1, ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ α σ)) :
    (accumPointSet (rrIter fComp x₀ α σ)).Nonempty ∧
      IsCompact (accumPointSet (rrIter fComp x₀ α σ)) ∧
      accumPointSet (rrIter fComp x₀ α σ) ⊆ critSet (finiteSumObj fComp) ∧
      ∃ fStar : ℝ, ∀ xBar ∈ accumPointSet (rrIter fComp x₀ α σ),
        finiteSumObj fComp xBar = fStar := by
  obtain ⟨⟨fStar, hlim⟩, _, hcrit⟩ :=
    rr_weak_convergence_eventually hN hA1 x₀ α σ hα_mem hα_div hα_cube
  obtain ⟨hne, hcomp, hcrit', hconst, _⟩ :=
    accumPointSet_properties (hA1.differentiable_finiteSumObj).continuous hB1 hlim hcrit
  exact ⟨hne, hcomp, hcrit', fStar, hconst⟩

/-- Limit-point set properties for Random Reshuffling under diminishing step sizes. -/
theorem rr_limit_point_set {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ α σ)) :
    (accumPointSet (rrIter fComp x₀ α σ)).Nonempty ∧
      IsCompact (accumPointSet (rrIter fComp x₀ α σ)) ∧
      accumPointSet (rrIter fComp x₀ α σ) ⊆ critSet (finiteSumObj fComp) ∧
      ∃ fStar : ℝ, ∀ xBar ∈ accumPointSet (rrIter fComp x₀ α σ),
        finiteSumObj fComp xBar = fStar :=
  rr_limit_point_set_eventually hN hA1 x₀ α σ ⟨1, le_refl 1, hα_mem⟩ hα_div hα_cube hB1

private lemma exists_tube_subcover_of_isCompact {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    {r : C → ℝ} (hr : ∀ x : C, 0 < r x) :
    ∃ (s : Finset C) (hs : s.Nonempty),
      0 < s.inf' hs (fun x ↦ r x / 2) ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        Metric.infDist y C < s.inf' hs (fun x ↦ r x / 2) → ∃ x ∈ s, y ∈ Metric.ball x.1 (r x) := by
  obtain ⟨s, hs_cover⟩ := hC_comp.elim_finite_subcover (fun x : C ↦ Metric.ball x.1 (r x / 2))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ Set.mem_iUnion.2
      ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  have ⟨w₀, hw₀⟩ := hC_ne
  obtain ⟨x₀, hx₀, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw₀)
  refine ⟨s, ⟨x₀, hx₀⟩, (Finset.lt_inf'_iff ⟨x₀, hx₀⟩).2 fun x _ ↦ half_pos (hr x), fun y hy ↦ ?_⟩
  obtain ⟨w, hwC, hyw⟩ := (Metric.infDist_lt_iff hC_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs_cover hwC)
  rw [Metric.mem_ball] at hwx
  exact ⟨x, hxs, Metric.mem_ball.2 (by
    linarith [Finset.inf'_le (f := fun z ↦ r z / 2) hxs, dist_triangle y w x.1])⟩

private lemma exists_pos_real_ofReal_le {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η := by
  rcases eq_or_ne η ⊤ with rfl | htop
  · exact ⟨1, zero_lt_one, le_top⟩
  · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, ENNReal.ofReal_toReal_le⟩

/-- Uniformized Kurdyka--Łojasiewicz inequality on a nonempty compact constant-level set `C` under
local quasi-additive KL hypotheses. -/
theorem exists_uniform_kl_quasiAdditive {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))} {fStar : ℝ}
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (hconst : ∀ xBar ∈ C, f xBar = fStar)
    (hB2 : ∀ xBar ∈ C, ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ QuasiAdditiveClass η,
      SatisfiesKLWithFunAt f xBar η U ϱ) :
    ∃ δ > 0, ∃ η : ℝ, 0 < η ∧ ∃ ϱ ∈ QuasiAdditiveClass (ENNReal.ofReal η),
      ∀ xBar ∈ C, ∀ x : EuclideanSpace ℝ (Fin n),
        Metric.infDist x C < δ → 0 < |f x - f xBar| → |f x - f xBar| < η →
        1 ≤ deriv ϱ |f x - f xBar| * ‖gradient f x‖ := by
  have hex : ∀ z : C, ∃ (r η' c' : ℝ) (ϱ : ℝ → ℝ),
      0 < r ∧ 0 < η' ∧ VariationalAnalysis.IsQuasiAdditiveDesingularizingOn η' c' ϱ ∧
        ∀ x ∈ Metric.ball z.1 r, 0 < |f x - fStar| → |f x - fStar| < η' →
          1 ≤ deriv ϱ |f x - fStar| * ‖gradient f x‖ := fun z ↦ by
    obtain ⟨η, hη, U, hU, ϱ, hϱQ, _, hkl⟩ := hB2 z.1 z.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨η', hη', hη'_le⟩ := exists_pos_real_ofReal_le hη
    obtain ⟨c', _, hqa⟩ := isQuasiAdditiveDesingularizingOn_of_mem_quasiAdditiveClass hϱQ hη' hη'_le
    exact ⟨r, η', c', ϱ, hr, hη', hqa, fun x hx hpos hlt ↦ by
      rw [← hconst z.1 z.2]
      exact hkl x (hball hx) (by rwa [hconst z.1 z.2])
        ((ENNReal.ofReal_lt_ofReal_iff hη' |>.2 (by rwa [hconst z.1 z.2])).trans_le hη'_le)⟩
  choose r η' c' ϱ hr_pos hη'_pos hqa hkl using hex
  obtain ⟨s, hs, hδ_pos, htube⟩ := exists_tube_subcover_of_isCompact hC_comp hC_ne hr_pos
  let η₀ : ℝ := s.inf' hs η'
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs).2 fun z _ ↦ hη'_pos z
  let ϱSum : ℝ → ℝ := fun t ↦ ∑ z ∈ s, ϱ z t
  refine ⟨s.inf' hs (fun z ↦ r z / 2), hδ_pos, η₀, hη₀_pos, ϱSum,
    mem_quasiAdditiveClass_of_isQuasiAdditiveDesingularizingOn
      (VariationalAnalysis.isQuasiAdditiveDesingularizingOn_finset_sum hs hη₀_pos fun z hz ↦
        (hqa z).mono_eta hη₀_pos (Finset.inf'_le (f := η') hz)),
    fun xBar hxBar x hx_dist hpos hlt ↦ ?_⟩
  rw [hconst xBar hxBar] at hpos hlt ⊢
  obtain ⟨z, hzs, hxz⟩ := htube x hx_dist
  have ht_oo : |f x - fStar| ∈ Set.Ioo 0 η₀ := ⟨hpos, hlt⟩
  have hderiv_eq : deriv ϱSum |f x - fStar| = ∑ w ∈ s, deriv (ϱ w) |f x - fStar| :=
    (HasDerivAt.fun_sum fun w hw ↦ (((hqa w).isDesingularizingOn.mono hη₀_pos
      (Finset.inf'_le (f := η') hw)).differentiableAt ht_oo).hasDerivAt).deriv
  have hderiv_le : deriv (ϱ z) |f x - fStar| ≤ deriv ϱSum |f x - fStar| :=
    hderiv_eq ▸ Finset.single_le_sum (fun w hw ↦ (((hqa w).isDesingularizingOn.mono hη₀_pos
      (Finset.inf'_le (f := η') hw)).deriv_pos ht_oo).le) hzs
  exact (hkl z x hxz hpos (hlt.trans_le (Finset.inf'_le (f := η') hzs))).trans
    (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg _))

/-- Uniformized Łojasiewicz inequality on a nonempty compact constant-level set `C` under local
Łojasiewicz KL hypotheses, returning a single power desingularizing function `lojasiewiczFun c θ`
in `LojasiewiczClass`. -/
theorem exists_uniform_kl_lojasiewicz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))} {fStar : ℝ}
    (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (hconst : ∀ xBar ∈ C, f xBar = fStar)
    (hB3 : ∀ xBar ∈ C, ∃ η : ℝ≥0∞, 0 < η ∧ ∃ U ∈ 𝓝 xBar, ∃ ϱ ∈ LojasiewiczClass,
      SatisfiesKLWithFunAt f xBar η U ϱ) :
    ∃ δ > 0, ∃ η > 0, ∃ c > 0, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      lojasiewiczFun c θ ∈ LojasiewiczClass ∧
      ∀ xBar ∈ C, ∀ x : EuclideanSpace ℝ (Fin n),
        Metric.infDist x C < δ → 0 < |f x - f xBar| → |f x - f xBar| < η →
        1 ≤ deriv (lojasiewiczFun c θ) |f x - f xBar| * ‖gradient f x‖ := by
  have hex : ∀ z : C, ∃ (r η' c' θ' : ℝ),
      0 < r ∧ 0 < η' ∧ 0 < c' ∧ θ' ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ x ∈ Metric.ball z.1 r, 0 < |f x - fStar| → |f x - fStar| < η' →
          1 ≤ deriv (lojasiewiczFun c' θ') |f x - fStar| * ‖gradient f x‖ := fun z ↦ by
    obtain ⟨η, hη, U, hU, ϱ, ⟨c', hc', θ', hθ', hϱ_eq⟩, _, hkl⟩ := hB3 z.1 z.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨η', hη', hη'_le⟩ := exists_pos_real_ofReal_le hη
    exact ⟨r, η', c', θ', hr, hη', hc', hθ', fun x hx hpos hlt ↦ by
      have hev : ϱ =ᶠ[𝓝 |f x - fStar|] lojasiewiczFun c' θ' := Filter.eventuallyEq_of_mem
        (isOpen_Ioi.mem_nhds hpos) fun w hw ↦ by rw [hϱ_eq w hw.le, lojasiewiczFun_of_nonneg hw.le]
      rw [← hev.deriv_eq, ← hconst z.1 z.2]
      exact hkl x (hball hx) (by rwa [hconst z.1 z.2])
        ((ENNReal.ofReal_lt_ofReal_iff hη' |>.2 (by rwa [hconst z.1 z.2])).trans_le hη'_le)⟩
  choose r η' c' θ' hr_pos hη'_pos hc'_pos hθ'_mem hkl using hex
  obtain ⟨s, hs, hδ_pos, htube⟩ := exists_tube_subcover_of_isCompact hC_comp hC_ne hr_pos
  let θ : ℝ := s.sup' hs θ'
  have ⟨z₀, hz₀⟩ := hs
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(hθ'_mem z₀).1.trans (Finset.le_sup' (f := θ') hz₀),
      (Finset.sup'_lt_iff hs).2 fun z _ ↦ (hθ'_mem z).2⟩
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ_mem.2
  let c : ℝ := s.sup' hs (fun z ↦ c' z * (1 - θ' z)) / (1 - θ)
  have hc_pos : 0 < c := div_pos ((mul_pos (hc'_pos z₀) (sub_pos.2 (hθ'_mem z₀).2)).trans_le
    (Finset.le_sup' (f := fun z ↦ c' z * (1 - θ' z)) hz₀)) h1θ_pos
  let η₀ : ℝ := min 1 (s.inf' hs η')
  refine ⟨s.inf' hs (fun z ↦ r z / 2), hδ_pos, η₀,
    lt_min zero_lt_one ((Finset.lt_inf'_iff hs).2 fun z _ ↦ hη'_pos z), c, hc_pos, θ, hθ_mem,
    lojasiewiczFun_mem_lojasiewiczClass hc_pos hθ_mem, fun xBar hxBar x hx_dist hpos hlt ↦ ?_⟩
  rw [hconst xBar hxBar] at hpos hlt ⊢
  obtain ⟨z, hzs, hxz⟩ := htube x hx_dist
  have h1 := hkl z x hxz hpos
    (hlt.trans_le ((min_le_right 1 _).trans (Finset.inf'_le (f := η') hzs)))
  have hderiv_le :
      deriv (lojasiewiczFun (c' z) (θ' z)) |f x - fStar| ≤
        deriv (lojasiewiczFun c θ) |f x - fStar| := by
    rw [deriv_lojasiewiczFun (hθ'_mem z).2 hpos, deriv_lojasiewiczFun hθ_mem.2 hpos]
    have ha_le : c' z * (1 - θ' z) ≤ c * (1 - θ) := by
      dsimp only [c]; rw [div_mul_cancel₀ _ h1θ_pos.ne']
      exact Finset.le_sup' (f := fun w ↦ c' w * (1 - θ' w)) hzs
    exact mul_le_mul ha_le (Real.rpow_le_rpow_of_exponent_ge hpos
      (hlt.trans_le (min_le_left 1 _)).le (neg_le_neg (Finset.le_sup' (f := θ') hzs)))
      (Real.rpow_pos_of_pos hpos _).le (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg _))

/-- Uniformized quasi-additive KL inequality for Random Reshuffling under assumption (B.2). -/
theorem rr_uniform_kl_quasiAdditive {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ α σ))
    (hB2 : SatisfiesAssumptionB2 (finiteSumObj fComp) (rrIter fComp x₀ α σ)) :
    ∃ δ > 0, ∃ η : ℝ, 0 < η ∧ ∃ ϱ ∈ QuasiAdditiveClass (ENNReal.ofReal η),
      ∀ xBar ∈ accumPointSet (rrIter fComp x₀ α σ), ∀ x : EuclideanSpace ℝ (Fin n),
        Metric.infDist x (accumPointSet (rrIter fComp x₀ α σ)) < δ →
        0 < |finiteSumObj fComp x - finiteSumObj fComp xBar| →
        |finiteSumObj fComp x - finiteSumObj fComp xBar| < η →
        1 ≤ deriv ϱ |finiteSumObj fComp x - finiteSumObj fComp xBar| *
          ‖gradient (finiteSumObj fComp) x‖ := by
  obtain ⟨hne, hcomp, _, fStar, hconst⟩ :=
    rr_limit_point_set hN hA1 x₀ α σ hα_mem hα_div hα_cube hB1
  exact exists_uniform_kl_quasiAdditive hcomp hne hconst
    (satisfiesAssumptionB2_iff.1 hB2)

/-- Uniformized Łojasiewicz inequality for Random Reshuffling under assumption (B.3). -/
theorem rr_uniform_kl_lojasiewicz {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ α σ))
    (hB3 : SatisfiesAssumptionB3 (finiteSumObj fComp) (rrIter fComp x₀ α σ)) :
    ∃ δ > 0, ∃ η > 0, ∃ c > 0, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      lojasiewiczFun c θ ∈ LojasiewiczClass ∧
      ∀ xBar ∈ accumPointSet (rrIter fComp x₀ α σ), ∀ x : EuclideanSpace ℝ (Fin n),
        Metric.infDist x (accumPointSet (rrIter fComp x₀ α σ)) < δ →
        0 < |finiteSumObj fComp x - finiteSumObj fComp xBar| →
        |finiteSumObj fComp x - finiteSumObj fComp xBar| < η →
        1 ≤ deriv (lojasiewiczFun c θ) |finiteSumObj fComp x - finiteSumObj fComp xBar| *
          ‖gradient (finiteSumObj fComp) x‖ := by
  obtain ⟨hne, hcomp, _, fStar, hconst⟩ :=
    rr_limit_point_set hN hA1 x₀ α σ hα_mem hα_div hα_cube hB1
  exact exists_uniform_kl_lojasiewicz hcomp hne hconst
    (satisfiesAssumptionB3_iff.1 hB3)

end LimitPointAndUniformKL

end Papers.arxiv_2110_04926

end
