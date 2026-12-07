module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02135.SectorCounting

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Scale Sector Counting Non-Vacuity and Counterexamples (`\label{pro3}` and Example 4.2)

Formalization of the two-scale sector counting theorem (`\label{pro3}`, `LMPrevised1.tex`, lines
565–572) and Example 4.2 (`LMPrevised1.tex`, lines 577–583) in Section 4.2 of Zhituo Wang,
*"On the sector counting lemma"* (`arXiv:2109.02135v3`), under standard Lean axioms:

1. `exists_metricTrimmed_isSectorization` and `twoScale_standing_hypotheses`: existence of genuine
   metric-trimmed collar-sector sectorizations satisfying all two-scale length, scale, and coarse
   separation hypotheses on `circleFermiCurve !₂[-1/4, 1/4] 1`.
2. `not_pro3_collarShell` and `not_pro3`: standard-Lean-axioms disproofs of Theorem `\label{pro3}`
   (even when restricted to metric-trimmed collar-shell sectorizations at scales `j` and `i` and
   with `k ≠ r`, `r.1 + 2 ≠ n`): for `n = 4`, `i = 4m`, `j = 6m`, `l = M^{-3m}`, `l' = M^{-2m}`,
   `ω' = 4 l'`, `#Cons(s₁; s'₂, s'₃, s'₄) ≥ M^{2m} / 1048576` while the claimed bound is
   `≤ 2 K M^m`.
3. `not_example4_2`: standard-Lean-axioms disproof of the `O(1)' M^{(j - i) / 2}` bound in
   Example 4.2.

## Main declarations

* `Papers.arxiv_2109_02135.exists_metricTrimmed_isSectorization`,
  `Papers.arxiv_2109_02135.twoScale_standing_hypotheses`.
* `Papers.arxiv_2109_02135.not_pro3_collarShell`, `Papers.arxiv_2109_02135.not_pro3`,
  `Papers.arxiv_2109_02135.not_example4_2`.

## Source correspondence

* `LMPrevised1.tex`, Section 4.2 (lines 558–583):
  - Two-scale sectorization & `Cons` hypotheses (lines 558–568): `twoScale_standing_hypotheses`.
  - Theorem `\label{pro3}` (lines 565–572): refuted in `not_pro3_collarShell` and `not_pro3`.
  - Example 4.2 (lines 577–583): refuted in `not_example4_2`.
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Measure Metric Module Set Topology EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace ENNReal NNReal

/-! ### Section 1: Metric-Trimmed Collar-Shell Sectorizations -/

private def trimCollar (F : FermiCurve) (w : ℝ) (s : Set Plane) : Set Plane :=
  {x ∈ s | dist x (nearestPointProj (F : Set Plane) x) ≤ w}

private lemma trimCollar_inter_carrier (F : FermiCurve) {w : ℝ} (hw : 0 ≤ w) (s : Set Plane) :
    trimCollar F w s ∩ (F : Set Plane) = s ∩ (F : Set Plane) := by
  ext x
  simp only [trimCollar, mem_inter_iff, mem_ofPred_eq, FermiCurve.mem_coe]
  refine ⟨fun ⟨⟨hxs, _⟩, hxF⟩ ↦ ⟨hxs, hxF⟩, fun ⟨hxs, hxF⟩ ↦ ⟨⟨hxs, ?_⟩, hxF⟩⟩
  rw [nearestPointProj_of_mem hxF, dist_self]
  exact hw

/-- Every Fermi curve admits a sectorization of length `l` at scale `j` (`0 < l ≤ F.length / 15`,
`0 < M`, `0 ≤ w`) whose sectors lie inside `collarShell F.dispersion 0 M j`, satisfy
`dist x (nearestPointProj F x) ≤ w`, project into `s ∩ F`, and cover every parameter `t` with
`l / 32`-margins. -/
theorem exists_metricTrimmed_isSectorization (F : FermiCurve) {M w : ℝ} (hM : 0 < M)
    (hw : 0 ≤ w) (j : ℕ) {l : ℝ} (hl0 : 0 < l) (hl_le : l ≤ F.length / 15) :
    ∃ S : Set (Set Plane), F.IsSectorization l S ∧
      (∀ s ∈ S, s ⊆ collarShell F.dispersion 0 M j ∧
        ∀ x ∈ s, dist x (nearestPointProj (F : Set Plane) x) ≤ w ∧
          nearestPointProj (F : Set Plane) x ∈ s ∩ (F : Set Plane)) ∧
      (∀ t : ℝ, ∃ s ∈ S, F.param '' Icc (t - l / 32) (t + l / 32) ⊆ s ∩ (F : Set Plane)) := by
  classical
  obtain ⟨S₀, hS₀, harc₀, hcov₀⟩ := exists_collarSector_isSectorization F hM j 0 hl0 hl_le
  obtain ⟨_, hcovF₀, harcS₀, hnbS₀, hovS₀⟩ := F.isSectorization_iff.mp hS₀
  let f : Set Plane → Set Plane := trimCollar F w
  have hf_inter : ∀ s : Set Plane, f s ∩ (F : Set Plane) = s ∩ (F : Set Plane) :=
    trimCollar_inter_carrier F hw
  have hf_inj : Set.InjOn f S₀ := by
    intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨I₁, hI₁, rfl⟩ := harc₀ s₁ hs₁
    obtain ⟨I₂, hI₂, rfl⟩ := harc₀ s₂ hs₂
    have h1 := F.collarSector_inter_carrier hM j hI₁.subset_carrier
    have h2 := F.collarSector_inter_carrier hM j hI₂.subset_carrier
    have hIeq : I₁ = I₂ := by
      rw [← h1, ← hf_inter, heq, hf_inter, h2]
    rw [hIeq]
  have hf_non : ∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀, (f s₁ ∩ f s₂).Nonempty ↔ (s₁ ∩ s₂).Nonempty := by
    intro s₁ hs₁ s₂ hs₂
    refine ⟨fun ⟨x, hx₁, hx₂⟩ ↦ ⟨x, hx₁.1, hx₂.1⟩, fun ⟨x, hx₁, hx₂⟩ ↦ ?_⟩
    obtain ⟨I₁, hI₁, rfl⟩ := harc₀ s₁ hs₁
    obtain ⟨I₂, hI₂, rfl⟩ := harc₀ s₂ hs₂
    let q := nearestPointProj (F : Set Plane) x
    have hq₁ : q ∈ I₁ := (FermiCurve.mem_collarSector.mp hx₁).2
    have hq₂ : q ∈ I₂ := (FermiCurve.mem_collarSector.mp hx₂).2
    have hqF : q ∈ F := hI₁.subset_carrier hq₁
    have hqs₁ : q ∈ F.collarSector F.dispersion 0 M j I₁ :=
      ((F.collarSector_inter_carrier hM j hI₁.subset_carrier).symm ▸ hq₁ :
        q ∈ F.collarSector F.dispersion 0 M j I₁ ∩ (F : Set Plane)).1
    have hqs₂ : q ∈ F.collarSector F.dispersion 0 M j I₂ :=
      ((F.collarSector_inter_carrier hM j hI₂.subset_carrier).symm ▸ hq₂ :
        q ∈ F.collarSector F.dispersion 0 M j I₂ ∩ (F : Set Plane)).1
    have hqd : dist q (nearestPointProj (F : Set Plane) q) ≤ w := by
      rw [nearestPointProj_of_mem hqF, dist_self]; exact hw
    exact ⟨q, ⟨hqs₁, hqd⟩, ⟨hqs₂, hqd⟩⟩
  have hf_nb : ∀ s₁ ∈ S₀, ∀ s₂ ∈ S₀,
      AreSectorNeighbors (f s₁) (f s₂) ↔ AreSectorNeighbors s₁ s₂ := fun s₁ hs₁ s₂ hs₂ ↦ by
    rw [areSectorNeighbors_iff, areSectorNeighbors_iff, hf_inj.ne_iff hs₁ hs₂,
      hf_non s₁ hs₁ s₂ hs₂]
  refine ⟨f '' S₀, F.isSectorization_iff.mpr ⟨hl0, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hxF
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp (hcovF₀ hxF)
    refine Set.mem_sUnion.mpr ⟨f s, ⟨s, hs, rfl⟩, ⟨hxs, ?_⟩⟩
    rw [nearestPointProj_of_mem hxF, dist_self]; exact hw
  · rintro _ ⟨s, hs, rfl⟩
    rw [hf_inter]; exact harcS₀ s hs
  · rintro _ ⟨s, hs, rfl⟩
    have hset : {u ∈ f '' S₀ | AreSectorNeighbors (f s) u} =
        f '' {u₀ ∈ S₀ | AreSectorNeighbors s u₀} := by
      ext u; simp only [mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨⟨u₀, hu₀, rfl⟩, hnb⟩
        exact ⟨u₀, ⟨hu₀, (hf_nb s hs u₀ hu₀).mp hnb⟩, rfl⟩
      · rintro ⟨u₀, ⟨hu₀, hnb⟩, rfl⟩
        exact ⟨⟨u₀, hu₀, rfl⟩, (hf_nb s hs u₀ hu₀).mpr hnb⟩
    rw [hset]
    have hinj_sub : Set.InjOn f {u₀ ∈ S₀ | AreSectorNeighbors s u₀} :=
      hf_inj.mono fun _ hu ↦ hu.1
    exact ⟨(hnbS₀ s hs).1.image f, hinj_sub.ncard_image.trans (hnbS₀ s hs).2⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hnb
    have h_eq : f s₁ ∩ f s₂ ∩ (F : Set Plane) = s₁ ∩ s₂ ∩ (F : Set Plane) := by
      ext x
      simp only [f, trimCollar, mem_inter_iff, mem_ofPred_eq, FermiCurve.mem_coe]
      refine ⟨fun ⟨⟨h1, h2⟩, hxF⟩ ↦ ⟨⟨h1.1, h2.1⟩, hxF⟩, fun ⟨⟨h1, h2⟩, hxF⟩ ↦ ?_⟩
      have hd : dist x (nearestPointProj (F : Set Plane) x) ≤ w := by
        rw [nearestPointProj_of_mem hxF, dist_self]; exact hw
      exact ⟨⟨⟨h1, hd⟩, ⟨h2, hd⟩⟩, hxF⟩
    rw [h_eq]
    exact hovS₀ s₁ hs₁ s₂ hs₂ ((hf_nb s₁ hs₁ s₂ hs₂).mp hnb)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨I, hI, rfl⟩ := harc₀ s hs
    have hI_inter := F.collarSector_inter_carrier hM j hI.subset_carrier
    refine ⟨fun x hx ↦ (FermiCurve.mem_collarSector.mp hx.1).1, fun x hx ↦ ⟨hx.2, ?_⟩⟩
    rw [hf_inter, hI_inter]
    exact (FermiCurve.mem_collarSector.mp hx.1).2
  · intro t
    obtain ⟨s, hs, hsub⟩ := hcov₀ t
    exact ⟨f s, ⟨s, hs, rfl⟩, by rwa [hf_inter]⟩

/-! ### Section 2: Core Two-Scale Counterexample Construction on `circleFermiCurve` -/

private lemma abs_arcsin_le_four_thirds {y : ℝ} (hy : |y| ≤ 1 / 4) :
    |Real.arcsin y| ≤ (4 / 3 : ℝ) * |y| := by
  let α := Real.arcsin y
  have hy_mem := abs_le.mp hy
  have hsin : Real.sin α = y := Real.sin_arcsin (by linarith) (by linarith)
  have hα_mem : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := Real.arcsin_mem_Icc y
  have hα_abs_le_pi2 : |α| ≤ Real.pi / 2 := abs_le.mpr hα_mem
  have hsin_abs : Real.sin |α| = |y| := by
    rcases le_total 0 α with h0 | h0
    · rw [abs_of_nonneg h0, hsin, abs_of_nonneg (hsin ▸ Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [hα_mem.2, Real.pi_pos]))]
    · have hn0 : 0 ≤ -α := neg_nonneg.mpr h0
      have hsin_neg : 0 ≤ Real.sin (-α) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hn0 (by linarith [hα_mem.1, Real.pi_pos])
      rw [abs_of_nonpos h0, ← hsin, show |Real.sin α| = |-Real.sin α| from (abs_neg _).symm,
        ← Real.sin_neg, abs_of_nonneg hsin_neg]
  have hα_le_half : |α| ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    have h1 := sin_ge_of_nonneg_le_half (x := (1 / 2 : ℝ)) (by norm_num) le_rfl
    have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 1 / 2)
      hα_abs_le_pi2 hgt.le
    linarith [hy_mem.2]
  have hlow := sin_ge_of_nonneg_le_half (abs_nonneg α) hα_le_half
  rw [hsin_abs] at hlow
  linarith

private lemma curveArc_diam_le {F : FermiCurve} {I : Set Plane} {l : ℝ} (hI : F.IsCurveArc I l)
    {x y : Plane} (hx : x ∈ I) (hy : y ∈ I) : dist x y ≤ l := by
  obtain ⟨_, _, s₀, rfl⟩ := F.isCurveArc_iff.mp hI
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have hlip := F.lipschitzWith_param.dist_le_mul u v
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  exact hlip.trans (abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)

private lemma twoScale_pair_sol {l l' : ℝ} (hl_pos : 0 < l) (hl'_pos : 0 < l')
    (_hl_le_small : l ≤ 1 / 10000) (hl'_le_small : l' ≤ 1 / 100000000)
    (hl'2_le_l : (l') ^ 2 ≤ l / 10000) (hl_lt_l'4 : l < l' / 4)
    {S_j : Set (Set Plane)} {s₁ s'₂ s'₃ s'₄ : Set Plane}
    (hSj_covF : (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos :
        Set Plane) ⊆ ⋃₀ S_j)
    (hs₁_cov : (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos).param ''
      Icc (0 - l / 32) (0 + l / 32) ⊆
        s₁ ∩ (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos : Set Plane))
    (hs'₂_cov : (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos).param ''
      Icc (-Real.pi / 2 - 10 * l' - l' / 32) (-Real.pi / 2 - 10 * l' + l' / 32) ⊆
        s'₂ ∩ (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos : Set Plane))
    (hs'₃_cov : (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos).param ''
      Icc (-Real.pi / 2 + 10 * l' - l' / 32) (-Real.pi / 2 + 10 * l' + l' / 32) ⊆
        s'₃ ∩ (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos : Set Plane))
    (hs'₄_cov : (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos).param ''
      Icc (Real.pi / 2 - l' / 32) (Real.pi / 2 + l' / 32) ⊆
        s'₄ ∩ (circleFermiCurve (WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]) 1 one_pos : Set Plane))
    {N_g : ℕ} (hNg_le : (N_g : ℝ) * (2 * l) ≤ l' / 256) (q₂ q₃ : Fin N_g) :
    let c₀ : Plane := WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]
    let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
    ∃ s₂ s₃ s₄ : Set Plane,
      F.param (-Real.pi / 2 - 10 * l' + (q₂.1 : ℝ) * (2 * l)) ∈ s₂ ∩ (F : Set Plane) ∧
      F.param (-Real.pi / 2 + 10 * l' + (q₃.1 : ℝ) * (2 * l)) ∈ s₃ ∩ (F : Set Plane) ∧
      (![s₂, s₃, s₄] : Fin 3 → Set Plane) ∈ consSectors S_j s₁ ![s'₂, s'₃, s'₄] := by
  let c₀ : Plane := WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]
  let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
  let u₂ : ℝ := (q₂.1 : ℝ) * (2 * l)
  let u₃ : ℝ := (q₃.1 : ℝ) * (2 * l)
  have hq₂_le : (q₂.1 : ℝ) ≤ (N_g : ℝ) := by exact_mod_cast q₂.2.le
  have hq₃_le : (q₃.1 : ℝ) ≤ (N_g : ℝ) := by exact_mod_cast q₃.2.le
  have hu₂_lo : 0 ≤ u₂ := by positivity
  have hu₂_hi : u₂ ≤ l' / 256 :=
    (mul_le_mul_of_nonneg_right hq₂_le (by positivity)).trans hNg_le
  have hu₃_lo : 0 ≤ u₃ := by positivity
  have hu₃_hi : u₃ ≤ l' / 256 :=
    (mul_le_mul_of_nonneg_right hq₃_le (by positivity)).trans hNg_le
  let τ₂ : ℝ := -10 * l' + u₂
  let τ₃ : ℝ := 10 * l' + u₃
  have hτ₂_abs : |τ₂| ≤ 11 * l' := abs_le.mpr ⟨by dsimp [τ₂]; linarith, by dsimp [τ₂]; linarith⟩
  have hτ₃_abs : |τ₃| ≤ 11 * l' := abs_le.mpr ⟨by dsimp [τ₃]; linarith, by dsimp [τ₃]; linarith⟩
  have hl'2_tiny : (l') ^ 2 ≤ l' / 100000000 := by
    rw [sq]; simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hl'_le_small hl'_pos.le
  have hcube : (11 * l') ^ 3 / 6 ≤ l' / 1000 := by
    have h1 : (11 * l') ^ 3 / 6 = (1331 / 6 : ℝ) * l' * (l') ^ 2 := by ring
    have h2 : (l') ^ 2 ≤ 1 / 1000000 := hl'2_tiny.trans (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1331 / 6 : ℝ) * l')
    linarith
  have hsin_sum_abs : |Real.sin τ₂ + Real.sin τ₃| ≤ l' / 64 := by
    have hdecomp : Real.sin τ₂ + Real.sin τ₃ =
        (u₂ + u₃) + (Real.sin τ₂ - τ₂) + (Real.sin τ₃ - τ₃) := by dsimp [τ₂, τ₃]; ring
    have hs₂ : |Real.sin τ₂ - τ₂| ≤ (11 * l') ^ 3 / 6 :=
      (abs_sin_sub_self_le τ₂).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hτ₂_abs 3) (by norm_num))
    have hs₃ : |Real.sin τ₃ - τ₃| ≤ (11 * l') ^ 3 / 6 :=
      (abs_sin_sub_self_le τ₃).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hτ₃_abs 3) (by norm_num))
    have ht1 := abs_add_le ((u₂ + u₃) + (Real.sin τ₂ - τ₂)) (Real.sin τ₃ - τ₃)
    have ht2 := abs_add_le (u₂ + u₃) (Real.sin τ₂ - τ₂)
    have hu_abs : |u₂ + u₃| ≤ l' / 128 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hdecomp]; linarith
  let arg₄ : ℝ → ℝ := fun t ↦ (Real.cos t - 1) + Real.sin τ₂ + Real.sin τ₃
  let τ₄ : ℝ → ℝ := fun t ↦ Real.arcsin (arg₄ t)
  have harg₄_bound : ∀ t ∈ Icc (-l / 32) (l / 32), |arg₄ t| ≤ l' / 50 := fun t ht ↦ by
    have ht_abs : |t| ≤ l / 32 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hc0 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
    have ht2 : t ^ 2 ≤ (l / 32) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
    have hc1 : 1 - Real.cos t ≤ (l / 32) ^ 2 / 2 :=
      (one_sub_cos_le_sq_div_two t).trans (by linarith)
    have hl2_small : l ^ 2 ≤ l := by
      have hl1 : l ≤ 1 := by linarith
      rw [sq]; simpa using mul_le_mul_of_nonneg_left hl1 hl_pos.le
    have hc_abs : |Real.cos t - 1| ≤ l' / 1000 := by
      rw [abs_sub_comm, abs_of_nonneg hc0]
      have : (l / 32) ^ 2 / 2 = l ^ 2 / 2048 := by ring
      linarith
    have htri := abs_add_le (Real.cos t - 1) (Real.sin τ₂ + Real.sin τ₃)
    rw [show arg₄ t = (Real.cos t - 1) + (Real.sin τ₂ + Real.sin τ₃) by dsimp [arg₄]; ring]
    linarith
  have hτ₄_bound : ∀ t ∈ Icc (-l / 32) (l / 32), |τ₄ t| ≤ l' / 32 := fun t ht ↦ by
    have ha := harg₄_bound t ht
    have ha4 : |arg₄ t| ≤ 1 / 4 := ha.trans (by linarith)
    exact (abs_arcsin_le_four_thirds ha4).trans (by linarith)
  let g : ℝ → ℝ := fun t ↦
    Real.sin t + (1 - Real.cos τ₂) + (1 - Real.cos τ₃) - (1 - Real.cos (τ₄ t))
  have hg_cont : Continuous g := by dsimp [g, τ₄, arg₄]; fun_prop
  have herr_bound : ∀ t ∈ Icc (-l / 32) (l / 32),
      |(1 - Real.cos τ₂) + (1 - Real.cos τ₃) - (1 - Real.cos (τ₄ t))| ≤ 122 * (l') ^ 2 := by
    intro t ht
    have hτ₄_t := hτ₄_bound t ht
    have hsq₂ : τ₂ ^ 2 ≤ (11 * l') ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg τ₂) hτ₂_abs 2
    have hsq₃ : τ₃ ^ 2 ≤ (11 * l') ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg τ₃) hτ₃_abs 2
    have hsq₄ : (τ₄ t) ^ 2 ≤ (l' / 32) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hτ₄_t 2
    have hc₂ : 0 ≤ 1 - Real.cos τ₂ ∧ 1 - Real.cos τ₂ ≤ 121 / 2 * (l') ^ 2 :=
      ⟨by linarith [Real.cos_le_one τ₂], (one_sub_cos_le_sq_div_two τ₂).trans (by linarith)⟩
    have hc₃ : 0 ≤ 1 - Real.cos τ₃ ∧ 1 - Real.cos τ₃ ≤ 121 / 2 * (l') ^ 2 :=
      ⟨by linarith [Real.cos_le_one τ₃], (one_sub_cos_le_sq_div_two τ₃).trans (by linarith)⟩
    have hc₄ : 0 ≤ 1 - Real.cos (τ₄ t) ∧ 1 - Real.cos (τ₄ t) ≤ (1 / 2048) * (l') ^ 2 :=
      ⟨by linarith [Real.cos_le_one (τ₄ t)],
       (one_sub_cos_le_sq_div_two (τ₄ t)).trans (by linarith)⟩
    rw [abs_le]; constructor <;> linarith
  have hsin_end : 3 * l / 128 ≤ Real.sin (l / 32) := by
    have := sin_ge_of_nonneg_le_half (x := l / 32) (by positivity) (by linarith)
    linarith
  have hg_lo : g (-l / 32) ≤ 0 := by
    have he := (abs_le.mp (herr_bound (-l / 32) ⟨le_rfl, by linarith⟩)).2
    have hs : Real.sin (-l / 32) = -Real.sin (l / 32) := by
      rw [show -l / 32 = -(l / 32) by ring, Real.sin_neg]
    dsimp [g]; rw [hs]; linarith
  have hg_hi : 0 ≤ g (l / 32) := by
    have he := (abs_le.mp (herr_bound (l / 32) ⟨by linarith, le_rfl⟩)).1
    dsimp [g]; linarith
  obtain ⟨τ₁, hτ₁_mem, hg₀⟩ : ∃ τ₁ ∈ Icc (-l / 32) (l / 32), g τ₁ = 0 :=
    intermediate_value_Icc (by linarith : -l / 32 ≤ l / 32) hg_cont.continuousOn ⟨hg_lo, hg_hi⟩
  let p₁ : Plane := F.param τ₁
  let p₂ : Plane := F.param (-Real.pi / 2 + τ₂)
  let p₃ : Plane := F.param (-Real.pi / 2 + τ₃)
  let p₄ : Plane := F.param (Real.pi / 2 + τ₄ τ₁)
  have hp₁_mem : p₁ ∈ s₁ ∩ (F : Set Plane) :=
    hs₁_cov ⟨τ₁, ⟨by linarith [hτ₁_mem.1], by linarith [hτ₁_mem.2]⟩, rfl⟩
  have hp₂_s' : p₂ ∈ s'₂ ∩ (F : Set Plane) :=
    hs'₂_cov ⟨-Real.pi / 2 + τ₂, ⟨by dsimp [τ₂]; linarith, by dsimp [τ₂]; linarith⟩, rfl⟩
  have hp₃_s' : p₃ ∈ s'₃ ∩ (F : Set Plane) :=
    hs'₃_cov ⟨-Real.pi / 2 + τ₃, ⟨by dsimp [τ₃]; linarith, by dsimp [τ₃]; linarith⟩, rfl⟩
  have hτ₄_τ₁ := abs_le.mp (hτ₄_bound τ₁ hτ₁_mem)
  have hp₄_s' : p₄ ∈ s'₄ ∩ (F : Set Plane) :=
    hs'₄_cov ⟨Real.pi / 2 + τ₄ τ₁, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨s₂, hs₂_Sj, hp₂_s₂⟩ := Set.mem_sUnion.mp (hSj_covF hp₂_s'.2)
  obtain ⟨s₃, hs₃_Sj, hp₃_s₃⟩ := Set.mem_sUnion.mp (hSj_covF hp₃_s'.2)
  obtain ⟨s₄, hs₄_Sj, hp₄_s₄⟩ := Set.mem_sUnion.mp (hSj_covF hp₄_s'.2)
  have hsin_τ₄ : Real.sin (τ₄ τ₁) = arg₄ τ₁ := by
    have ha := abs_le.mp (harg₄_bound τ₁ hτ₁_mem)
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hsum_zero : p₁ + p₂ + p₃ + p₄ = 0 := by
    have htrig_c2 : Real.cos (-Real.pi / 2 + τ₂) = Real.sin τ₂ := by
      rw [show -Real.pi / 2 + τ₂ = τ₂ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    have htrig_s2 : Real.sin (-Real.pi / 2 + τ₂) = -Real.cos τ₂ := by
      rw [show -Real.pi / 2 + τ₂ = τ₂ - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    have htrig_c3 : Real.cos (-Real.pi / 2 + τ₃) = Real.sin τ₃ := by
      rw [show -Real.pi / 2 + τ₃ = τ₃ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    have htrig_s3 : Real.sin (-Real.pi / 2 + τ₃) = -Real.cos τ₃ := by
      rw [show -Real.pi / 2 + τ₃ = τ₃ - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    have htrig_c4 : Real.cos (Real.pi / 2 + τ₄ τ₁) = -Real.sin (τ₄ τ₁) := by
      rw [add_comm, Real.cos_add_pi_div_two]
    have htrig_s4 : Real.sin (Real.pi / 2 + τ₄ τ₁) = Real.cos (τ₄ τ₁) := by
      rw [add_comm, Real.sin_add_pi_div_two]
    dsimp [p₁, p₂, p₃, p₄, F]
    rw [circleFermiCurve_param_one, circleFermiCurve_param_one, circleFermiCurve_param_one,
      circleFermiCurve_param_one, htrig_c2, htrig_s2, htrig_c3, htrig_s3, htrig_c4, htrig_s4,
      hsin_τ₄]
    ext k; fin_cases k
    · simp [c₀, arg₄]; ring
    · simp only [Fin.mk_one, PiLp.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, PiLp.zero_apply, c₀]
      dsimp [g] at hg₀; linarith
  refine ⟨s₂, s₃, s₄, ?_, ?_, mem_consSectors.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [show -Real.pi / 2 - 10 * l' + (q₂.1 : ℝ) * (2 * l) = -Real.pi / 2 + τ₂ by
        dsimp [τ₂, u₂]; ring]
    exact ⟨hp₂_s₂, hp₂_s'.2⟩
  · rw [show -Real.pi / 2 + 10 * l' + (q₃.1 : ℝ) * (2 * l) = -Real.pi / 2 + τ₃ by
        dsimp [τ₃, u₃]; ring]
    exact ⟨hp₃_s₃, hp₃_s'.2⟩
  · intro r; fin_cases r <;> assumption
  · intro r; fin_cases r
    · exact ⟨p₂, hp₂_s₂, hp₂_s'.1⟩
    · exact ⟨p₃, hp₃_s₃, hp₃_s'.1⟩
    · exact ⟨p₄, hp₄_s₄, hp₄_s'.1⟩
  · rw [isMomentumConserving_iff]
    refine ⟨![p₁, p₂, p₃, p₄], fun r ↦ ?_, ?_⟩
    · fin_cases r
      · exact hp₁_mem.1
      · exact hp₂_s₂
      · exact hp₃_s₃
      · exact hp₄_s₄
    · simpa [Fin.sum_univ_four, add_assoc] using hsum_zero

private lemma exists_twoScale_witness {M : ℝ} (hM : 10 ≤ M) {m : ℕ} (hm : 4 ≤ m) :
    let c₀ : Plane := WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]
    let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
    let i : ℕ := 4 * m
    let j : ℕ := 6 * m
    let l : ℝ := (M ^ (3 * m))⁻¹
    let l' : ℝ := (M ^ (2 * m))⁻¹
    let ω' : ℝ := 4 * l'
    F.IsCr 2 ∧ F.IsStrictlyConvex ∧ 2 ≤ i ∧ i < j ∧
      l = M ^ (-(j : ℝ) / 2) ∧ l' = M ^ (-(i : ℝ) / 2) ∧
      1 / M ^ ((j : ℝ) - 3 / 2) ≤ l ∧ l ≤ 1 / M ^ (((j : ℝ) - 1) / 2) ∧
      1 / M ^ ((i : ℝ) - 3 / 2) ≤ l' ∧ l' ≤ 1 / M ^ (((i : ℝ) - 1) / 2) ∧
      l < l' / 4 ∧ 4 * l' ≤ ω' ∧
      ∃ (S_j S_i : Set (Set Plane)) (s₁ : Set Plane) (s' : Fin 3 → Set Plane),
        F.IsSectorization l S_j ∧ F.IsSectorization l' S_i ∧
        (∀ s ∈ S_j, s ⊆ collarShell F.dispersion 0 M j) ∧
        (∀ s ∈ S_i, s ⊆ collarShell F.dispersion 0 M i) ∧
        s₁ ∈ S_j ∧ (∀ r, s' r ∈ S_i) ∧
        ω' ≤ setDist (s' 0) (s' 1) ∧ ω' ≤ setDist (s' 0) (F.antipodal '' (s' 1)) ∧
        (M ^ m) ^ 2 / 1048576 ≤ ((consSectors S_j s₁ s').ncard : ℝ) := by
  classical
  have hM_pos : 0 < M := by linarith
  have hM_ge1 : 1 ≤ M := by linarith
  let c₀ : Plane := WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]
  let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
  let i : ℕ := 4 * m
  let j : ℕ := 6 * m
  let l : ℝ := (M ^ (3 * m))⁻¹
  let l' : ℝ := (M ^ (2 * m))⁻¹
  let ω' : ℝ := 4 * l'
  have hMm_ge : (10000 : ℝ) ≤ M ^ m := by
    have h1 : (10000 : ℝ) = (10 : ℝ) ^ 4 := by norm_num
    rw [h1]
    exact (pow_le_pow_right₀ (by norm_num) hm).trans (pow_le_pow_left₀ (by norm_num) hM m)
  have hMm_pos : 0 < M ^ m := pow_pos hM_pos m
  have hl_pos : 0 < l := inv_pos.mpr (pow_pos hM_pos _)
  have hl'_pos : 0 < l' := inv_pos.mpr (pow_pos hM_pos _)
  have hl'_eq_pow : l' = ((M ^ m)⁻¹) ^ 2 := by
    dsimp [l']; rw [inv_pow, ← pow_mul, mul_comm m 2]
  have hl_eq_pow : l = ((M ^ m)⁻¹) ^ 3 := by
    dsimp [l]; rw [inv_pow, ← pow_mul, mul_comm m 3]
  have hinv_Mm_le : (M ^ m)⁻¹ ≤ 1 / 10000 :=
    (inv_le_comm₀ hMm_pos (by norm_num)).mpr (by simpa using hMm_ge)
  have hl'_le_small : l' ≤ 1 / 100000000 := by
    rw [hl'_eq_pow]
    calc ((M ^ m)⁻¹) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hMm_pos.le) hinv_Mm_le 2
      _ = 1 / 100000000 := by norm_num
  have hl_le_small : l ≤ 1 / 10000 := by
    rw [hl_eq_pow]
    calc ((M ^ m)⁻¹) ^ 3 ≤ (1 / 10000 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hMm_pos.le) hinv_Mm_le 3
      _ ≤ 1 / 10000 := by norm_num
  have hl'2_le_l : (l') ^ 2 ≤ l / 10000 := by
    have h1 : (l') ^ 2 = l * (M ^ m)⁻¹ := by rw [hl'_eq_pow, hl_eq_pow]; ring
    rw [h1]
    have := mul_le_mul_of_nonneg_left hinv_Mm_le hl_pos.le
    linarith
  have hdiv_l'l : l' / l = M ^ m := by
    rw [hl'_eq_pow, hl_eq_pow]
    field_simp [hMm_pos.ne']
  have hl_rpow : l = M ^ (-(j : ℝ) / 2) := by
    have hexp : -(j : ℝ) / 2 = (-(3 * m : ℕ) : ℤ) := by dsimp [j]; push_cast; ring
    rw [hexp, Real.rpow_intCast, zpow_neg, zpow_natCast]
  have hl'_rpow : l' = M ^ (-(i : ℝ) / 2) := by
    have hexp : -(i : ℝ) / 2 = (-(2 * m : ℕ) : ℤ) := by dsimp [i]; push_cast; ring
    rw [hexp, Real.rpow_intCast, zpow_neg, zpow_natCast]
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hj_lo : 1 / M ^ ((j : ℝ) - 3 / 2) ≤ l := by
    rw [one_div, ← Real.rpow_neg hM_pos.le, hl_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by dsimp [j]; push_cast; linarith)
  have hj_hi : l ≤ 1 / M ^ (((j : ℝ) - 1) / 2) := by
    rw [one_div, ← Real.rpow_neg hM_pos.le, hl_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by dsimp [j]; push_cast; linarith)
  have hi_lo : 1 / M ^ ((i : ℝ) - 3 / 2) ≤ l' := by
    rw [one_div, ← Real.rpow_neg hM_pos.le, hl'_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by dsimp [i]; push_cast; linarith)
  have hi_hi : l' ≤ 1 / M ^ (((i : ℝ) - 1) / 2) := by
    rw [one_div, ← Real.rpow_neg hM_pos.le, hl'_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by dsimp [i]; push_cast; linarith)
  have hl_lt_l'4 : l < l' / 4 := by
    have h1 : l' = M ^ m * l := (div_eq_iff hl_pos.ne').mp hdiv_l'l
    have h2 : 10000 * l ≤ M ^ m * l := mul_le_mul_of_nonneg_right hMm_ge hl_pos.le
    linarith
  have hl_le_len : l ≤ F.length / 15 := by
    rw [circleFermiCurve_length]; linarith [Real.pi_gt_three]
  have hl'_le_len : l' ≤ F.length / 15 := by
    rw [circleFermiCurve_length]; linarith [Real.pi_gt_three]
  obtain ⟨S_j, hSj, hSj_shell, hSj_cov⟩ :=
    exists_metricTrimmed_isSectorization F hM_pos hl_pos.le j hl_pos hl_le_len
  obtain ⟨S_i, hSi, hSi_shell, hSi_cov⟩ :=
    exists_metricTrimmed_isSectorization F hM_pos hl'_pos.le i hl'_pos hl'_le_len
  obtain ⟨s₁, hs₁_mem, hs₁_cov⟩ := hSj_cov 0
  obtain ⟨s'₂, hs'₂_mem, hs'₂_cov⟩ := hSi_cov (-Real.pi / 2 - 10 * l')
  obtain ⟨s'₃, hs'₃_mem, hs'₃_cov⟩ := hSi_cov (-Real.pi / 2 + 10 * l')
  obtain ⟨s'₄, hs'₄_mem, hs'₄_cov⟩ := hSi_cov (Real.pi / 2)
  let s' : Fin 3 → Set Plane := ![s'₂, s'₃, s'₄]
  have hs'_mem : ∀ r : Fin 3, s' r ∈ S_i := fun r ↦ by
    fin_cases r <;> dsimp [s'] <;> assumption
  let p₂₀ : Plane := F.param (-Real.pi / 2 - 10 * l')
  let p₃₀ : Plane := F.param (-Real.pi / 2 + 10 * l')
  have hp₂₀_mem : p₂₀ ∈ s'₂ ∩ (F : Set Plane) :=
    hs'₂_cov ⟨-Real.pi / 2 - 10 * l', ⟨by linarith, by linarith⟩, rfl⟩
  have hp₃₀_mem : p₃₀ ∈ s'₃ ∩ (F : Set Plane) :=
    hs'₃_cov ⟨-Real.pi / 2 + 10 * l', ⟨by linarith, by linarith⟩, rfl⟩
  have hSi_arc := (F.isSectorization_iff.mp hSi).2.2.1
  have hdist_s'₂ : ∀ x ∈ s'₂, dist x p₂₀ ≤ 2 * l' := fun x hx ↦ by
    have hproj := (hSi_shell s'₂ hs'₂_mem).2 x hx
    have hd1 : dist (nearestPointProj (F : Set Plane) x) p₂₀ ≤ l' :=
      curveArc_diam_le (hSi_arc s'₂ hs'₂_mem) hproj.2 hp₂₀_mem
    linarith [dist_triangle x (nearestPointProj (F : Set Plane) x) p₂₀, hproj.1]
  have hdist_s'₃ : ∀ x ∈ s'₃, dist x p₃₀ ≤ 2 * l' := fun x hx ↦ by
    have hproj := (hSi_shell s'₃ hs'₃_mem).2 x hx
    have hd1 : dist (nearestPointProj (F : Set Plane) x) p₃₀ ≤ l' :=
      curveArc_diam_le (hSi_arc s'₃ hs'₃_mem) hproj.2 hp₃₀_mem
    linarith [dist_triangle x (nearestPointProj (F : Set Plane) x) p₃₀, hproj.1]
  have hdist_centers : 15 * l' ≤ dist p₂₀ p₃₀ := by
    dsimp [p₂₀, p₃₀]
    rw [circleFermiCurve_dist_param,
      show (-Real.pi / 2 - 10 * l' - (-Real.pi / 2 + 10 * l')) / 2 = -(10 * l') by ring,
      Real.sin_neg, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_gt_three]))]
    have hsin := sin_ge_of_nonneg_le_half (x := 10 * l') (by linarith) (by linarith)
    linarith
  have hpair_dist : ∀ x₂ ∈ s'₂, ∀ x₃ ∈ s'₃, 11 * l' ≤ dist x₂ x₃ := fun x₂ hx₂ x₃ hx₃ ↦ by
    have ht1 := dist_triangle p₂₀ x₂ p₃₀
    have ht2 := dist_triangle x₂ x₃ p₃₀
    rw [dist_comm p₂₀ x₂] at ht1
    linarith [hdist_s'₂ x₂ hx₂, hdist_s'₃ x₃ hx₃]
  have hsetDist_01 : ω' ≤ setDist (s' 0) (s' 1) := by
    change ω' ≤ setDist s'₂ s'₃
    refine le_setDist_of_nonempty ⟨p₂₀, hp₂₀_mem.1⟩ ⟨p₃₀, hp₃₀_mem.1⟩ fun x₂ hx₂ x₃ hx₃ ↦ ?_
    dsimp [ω']; linarith [hpair_dist x₂ hx₂ x₃ hx₃]
  have hsetDist_anti : ω' ≤ setDist (s' 0) (F.antipodal '' (s' 1)) := by
    change ω' ≤ setDist s'₂ (F.antipodal '' s'₃)
    refine le_setDist_of_nonempty ⟨p₂₀, hp₂₀_mem.1⟩ (Set.Nonempty.image _ ⟨p₃₀, hp₃₀_mem.1⟩) ?_
    rintro x₂ hx₂ _ ⟨x₃, hx₃, rfl⟩
    by_cases hx₃F : x₃ ∈ F
    · rw [circleFermiCurve_antipodal_of_mem c₀ hx₃F]
      have hanti_p₃₀ : (2 : ℝ) • c₀ - p₃₀ = F.param (Real.pi / 2 + 10 * l') := by
        dsimp [p₃₀]
        rw [circleFermiCurve_param_one, circleFermiCurve_param_one,
          show Real.pi / 2 + 10 * l' = (-Real.pi / 2 + 10 * l') + Real.pi by ring,
          Real.cos_add_pi, Real.sin_add_pi]
        ext k; fin_cases k <;> simp <;> ring
      have hd_anti_centers : 1 ≤ dist p₂₀ ((2 : ℝ) • c₀ - p₃₀) := by
        rw [hanti_p₃₀]; dsimp [p₂₀]
        rw [circleFermiCurve_dist_param,
          show (-Real.pi / 2 - 10 * l' - (Real.pi / 2 + 10 * l')) / 2 =
            -(Real.pi / 2 + 10 * l') by ring,
          Real.sin_neg, abs_neg,
          show Real.pi / 2 + 10 * l' = 10 * l' + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
        have hc : 1 / 2 ≤ Real.cos (10 * l') := by
          have := one_sub_cos_le_sq_div_two (10 * l')
          have hsq : (10 * l') ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          linarith
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hd_ref : dist ((2 : ℝ) • c₀ - x₃) ((2 : ℝ) • c₀ - p₃₀) = dist x₃ p₃₀ := by
        rw [dist_eq_norm, dist_eq_norm,
          show ((2 : ℝ) • c₀ - x₃) - ((2 : ℝ) • c₀ - p₃₀) = -(x₃ - p₃₀) by abel, norm_neg]
      have ht1 := dist_triangle p₂₀ x₂ ((2 : ℝ) • c₀ - p₃₀)
      have ht2 := dist_triangle x₂ ((2 : ℝ) • c₀ - x₃) ((2 : ℝ) • c₀ - p₃₀)
      rw [dist_comm p₂₀ x₂] at ht1
      dsimp [ω']
      linarith [hdist_s'₂ x₂ hx₂, hdist_s'₃ x₃ hx₃]
    · rw [circleFermiCurve_antipodal_of_notMem c₀ hx₃F]
      dsimp [ω']; linarith [hpair_dist x₂ hx₂ x₃ hx₃]
  let N_g : ℕ := ⌊(l' / 256) / (2 * l)⌋₊
  have hNg_ratio : (l' / 256) / (2 * l) = M ^ m / 512 := by
    rw [show (l' / 256) / (2 * l) = (l' / l) / 512 by ring, hdiv_l'l]
  have hNg_ge : M ^ m / 1024 ≤ (N_g : ℝ) := by
    have hgt : (l' / 256) / (2 * l) - 1 < (N_g : ℝ) := Nat.sub_one_lt_floor _
    rw [hNg_ratio] at hgt
    linarith
  have hNg_le : (N_g : ℝ) * (2 * l) ≤ l' / 256 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hSj_covF := (F.isSectorization_iff.mp hSj).2.1
  have hSj_arc := (F.isSectorization_iff.mp hSj).2.2.1
  choose f₂ f₃ f₄ hf₂ hf₃ hf_cons using fun q : Fin N_g × Fin N_g ↦
    twoScale_pair_sol hl_pos hl'_pos hl_le_small hl'_le_small hl'2_le_l hl_lt_l'4
      hSj_covF hs₁_cov hs'₂_cov hs'₃_cov hs'₄_cov hNg_le q.1 q.2
  let C_set : Set (Fin 3 → Set Plane) := consSectors S_j s₁ s'
  have hC_fin : C_set.Finite := by
    have hSj_fin : S_j.Finite := hSj.finite
    let e : (Set.pi Set.univ fun _ : Fin 3 ↦ S_j) ≃ (Fin 3 → S_j) :=
      { toFun := fun g r ↦ ⟨g.1 r, g.2 r (mem_univ r)⟩
        invFun := fun g ↦ ⟨fun r ↦ (g r).1, fun r _ ↦ (g r).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have _ : Finite S_j := hSj_fin.to_subtype
    have _ : Finite (Set.pi Set.univ fun _ : Fin 3 ↦ S_j) := Finite.of_equiv _ e.symm
    exact (Set.toFinite (Set.pi Set.univ fun _ : Fin 3 ↦ S_j)).subset
      fun s hs r _ ↦ (mem_consSectors.mp hs).1 r
  let Φ : Fin N_g × Fin N_g → C_set := fun q ↦ ⟨![f₂ q, f₃ q, f₄ q], hf_cons q⟩
  have hgrid_sep : ∀ (φ₀ : ℝ) {a b : Fin N_g}, a ≠ b →
      (3 / 2 : ℝ) * l ≤ dist (F.param (φ₀ + (a.1 : ℝ) * (2 * l)))
        (F.param (φ₀ + (b.1 : ℝ) * (2 * l))) := fun φ₀ {a b} hab ↦ by
    have hne_val : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    have hge1 : (1 : ℝ) ≤ |(a.1 : ℝ) - (b.1 : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (by omega) : (1 : ℤ) ≤ |(a.1 : ℤ) - (b.1 : ℤ)|)
    have ha_le : (a.1 : ℝ) * (2 * l) ≤ l' / 256 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast a.2.le) (by positivity)).trans hNg_le
    have hb_le : (b.1 : ℝ) * (2 * l) ≤ l' / 256 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast b.2.le) (by positivity)).trans hNg_le
    let Δ := ((a.1 : ℝ) - (b.1 : ℝ)) * l
    have hΔ_ge : l ≤ |Δ| := by
      dsimp [Δ]; rw [abs_mul, abs_of_pos hl_pos]
      simpa using mul_le_mul_of_nonneg_right hge1 hl_pos.le
    have hΔ_le : |Δ| ≤ 1 / 2 := by
      have h1 : |Δ| ≤ l' / 512 := by
        rw [show Δ = ((a.1 : ℝ) * (2 * l) - (b.1 : ℝ) * (2 * l)) / 2 by dsimp [Δ]; ring]
        simp only [abs_div, Nat.abs_ofNat]
        have ha0 : 0 ≤ (a.1 : ℝ) * (2 * l) := by positivity
        have hb0 : 0 ≤ (b.1 : ℝ) * (2 * l) := by positivity
        have := abs_le.mpr ⟨(by linarith : -(l' / 256) ≤
            (a.1 : ℝ) * (2 * l) - (b.1 : ℝ) * (2 * l)), by linarith⟩
        linarith
      linarith
    rw [circleFermiCurve_dist_param,
      show (φ₀ + (a.1 : ℝ) * (2 * l) - (φ₀ + (b.1 : ℝ) * (2 * l))) / 2 = Δ by dsimp [Δ]; ring]
    have habs_sin : |Real.sin Δ| = Real.sin |Δ| := by
      rcases le_total 0 Δ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [abs_of_nonneg h0, Real.pi_gt_three]))]
      · have hneg : Real.sin Δ = -Real.sin (-Δ) := by
          conv_lhs => rw [show Δ = -(-Δ) by ring]
          exact Real.sin_neg (-Δ)
        rw [hneg, abs_neg, abs_of_nonpos h0,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith [abs_of_nonpos h0, Real.pi_gt_three]))]
    rw [habs_sin]
    linarith [sin_ge_of_nonneg_le_half (abs_nonneg Δ) hΔ_le]
  have hΦ_inj : Function.Injective Φ := by
    intro q q' hqq'
    have hs₂_eq : f₂ q = f₂ q' := congrFun (congrArg Subtype.val hqq') 0
    have hs₃_eq : f₃ q = f₃ q' := congrFun (congrArg Subtype.val hqq') 1
    have hq1 : q.1 = q'.1 := by
      by_contra hne
      have hd_ge := hgrid_sep (-Real.pi / 2 - 10 * l') hne
      have hs₂_Sj : f₂ q ∈ S_j := (mem_consSectors.mp (hf_cons q)).1 0
      have hp_q' : F.param (-Real.pi / 2 - 10 * l' + (q'.1.1 : ℝ) * (2 * l)) ∈
          f₂ q ∩ (F : Set Plane) := by rw [hs₂_eq]; exact hf₂ q'
      have hd_le := curveArc_diam_le (hSj_arc (f₂ q) hs₂_Sj) (hf₂ q) hp_q'
      linarith
    have hq2 : q.2 = q'.2 := by
      by_contra hne
      have hd_ge := hgrid_sep (-Real.pi / 2 + 10 * l') hne
      have hs₃_Sj : f₃ q ∈ S_j := (mem_consSectors.mp (hf_cons q)).1 1
      have hp_q' : F.param (-Real.pi / 2 + 10 * l' + (q'.2.1 : ℝ) * (2 * l)) ∈
          f₃ q ∩ (F : Set Plane) := by rw [hs₃_eq]; exact hf₃ q'
      have hd_le := curveArc_diam_le (hSj_arc (f₃ q) hs₃_Sj) (hf₃ q) hp_q'
      linarith
    exact Prod.ext hq1 hq2
  have _ : Finite C_set := hC_fin.to_subtype
  have hcard_nat : N_g * N_g ≤ C_set.ncard := by
    have h1 := Nat.card_le_card_of_injective Φ hΦ_inj
    rwa [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq] at h1
  have hncard_ge : (M ^ m) ^ 2 / 1048576 ≤ (C_set.ncard : ℝ) := by
    have h1 : (M ^ m / 1024) ^ 2 ≤ (N_g : ℝ) * (N_g : ℝ) := by
      rw [sq]; exact mul_self_le_mul_self (by positivity) hNg_ge
    have h2 : (N_g : ℝ) * (N_g : ℝ) ≤ (C_set.ncard : ℝ) := by exact_mod_cast hcard_nat
    calc (M ^ m) ^ 2 / 1048576 = (M ^ m / 1024) ^ 2 := by ring
      _ ≤ (N_g : ℝ) * (N_g : ℝ) := h1
      _ ≤ (C_set.ncard : ℝ) := h2
  exact ⟨circleFermiCurve_isCr c₀ 1 one_pos (by norm_num),
    circleFermiCurve_isStrictlyConvex c₀ 1 one_pos,
    by omega, by omega,
    hl_rpow, hl'_rpow, hj_lo, hj_hi, hi_lo, hi_hi, hl_lt_l'4, le_rfl,
    S_j, S_i, s₁, s', hSj, hSi, fun s hs ↦ (hSj_shell s hs).1, fun s hs ↦ (hSi_shell s hs).1,
    hs₁_mem, hs'_mem, hsetDist_01, hsetDist_anti, hncard_ge⟩

/-! ### Section 3: Two-Scale Non-Vacuity and Disproofs of `\label{pro3}` and Example 4.2 -/

/-- **Standing-hypothesis non-vacuity for Section 4.2 two-scale sector counting (`LMPrevised1.tex`,
lines 558–568):** for every `M ≥ 10` and `m ≥ 4`, `F = circleFermiCurve !₂[-1/4, 1/4] 1` with
`i = 4m`, `j = 6m`, `l = M^{-3m}`, `l' = M^{-2m}`, and `ω' = 4 l'` satisfies all regularity,
strict convexity, scale-exponent, sectorization, collar-shell, and coarse separation hypotheses of
Theorem `\label{pro3}` and Example 4.2. -/
theorem twoScale_standing_hypotheses (M : ℝ) (hM : 10 ≤ M) (m : ℕ) (hm : 4 ≤ m) :
    let c₀ : Plane := WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]
    let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
    let i : ℕ := 4 * m
    let j : ℕ := 6 * m
    let l : ℝ := (M ^ (3 * m))⁻¹
    let l' : ℝ := (M ^ (2 * m))⁻¹
    let ω' : ℝ := 4 * l'
    F.IsCr 2 ∧ F.IsStrictlyConvex ∧ 2 ≤ i ∧ i < j ∧
      1 / M ^ ((j : ℝ) - 3 / 2) ≤ l ∧ l ≤ 1 / M ^ (((j : ℝ) - 1) / 2) ∧
      1 / M ^ ((i : ℝ) - 3 / 2) ≤ l' ∧ l' ≤ 1 / M ^ (((i : ℝ) - 1) / 2) ∧
      l < l' / 4 ∧ 4 * l' ≤ ω' ∧
      ∃ (S_j S_i : Set (Set Plane)) (s₁ : Set Plane) (s' : Fin 3 → Set Plane),
        F.IsSectorization l S_j ∧ F.IsSectorization l' S_i ∧
        (∀ s ∈ S_j, s ⊆ collarShell F.dispersion 0 M j) ∧
        (∀ s ∈ S_i, s ⊆ collarShell F.dispersion 0 M i) ∧
        s₁ ∈ S_j ∧ (∀ r, s' r ∈ S_i) ∧
        ω' ≤ setDist (s' 0) (s' 1) ∧ ω' ≤ setDist (s' 0) (F.antipodal '' (s' 1)) := by
  obtain ⟨hcr, hconv, hi2, hij, _, _, hj_lo, hj_hi, hi_lo, hi_hi, hl_lt, hω',
    S_j, S_i, s₁, s', hSj, hSi, hsh_j, hsh_i, hs₁, hs', hd1, hd2, _⟩ :=
    exists_twoScale_witness hM hm
  exact ⟨hcr, hconv, hi2, hij, hj_lo, hj_hi, hi_lo, hi_hi, hl_lt, hω',
    S_j, S_i, s₁, s', hSj, hSi, hsh_j, hsh_i, hs₁, hs', hd1, hd2⟩

/-- **Strengthened collar-shell disproof of Theorem `\label{pro3}` (`LMPrevised1.tex`, lines
565–572):** even when `S_j` and `S_i` are restricted to collar-shell sectorizations at scales `j`
and `i` and the separated indices `(k, r)` additionally avoid the final index `n`, the claimed bound
`#Cons(s₁; s'₂, ..., s'ₙ) ≤ K (l' / l)^{n-3} (1 + 1 / (M^{j-1} l ω'))` is false for every
`M ≥ 10`. -/
theorem not_pro3_collarShell (M : ℝ) (hM : 10 ≤ M) :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      ∃ K > 0, ∀ (i j n : ℕ) (l l' ω' : ℝ) (S_j S_i : Set (Set Plane))
        (s₁ : Set Plane) (s' : Fin (n - 1) → Set Plane),
        2 ≤ i → i < j → 3 ≤ n →
        1 / M ^ ((j : ℝ) - 3 / 2) ≤ l → l ≤ 1 / M ^ (((j : ℝ) - 1) / 2) →
        1 / M ^ ((i : ℝ) - 3 / 2) ≤ l' → l' ≤ 1 / M ^ (((i : ℝ) - 1) / 2) →
        F.IsSectorization l S_j → F.IsSectorization l' S_i →
        (∀ s ∈ S_j, s ⊆ collarShell F.dispersion 0 M j) →
        (∀ s ∈ S_i, s ⊆ collarShell F.dispersion 0 M i) →
        l < l' / 4 → 4 * l' ≤ ω' →
        s₁ ∈ S_j → (∀ r, s' r ∈ S_i) →
        (∃ k r : Fin (n - 1), k ≠ r ∧ r.1 + 2 ≠ n ∧
          ω' ≤ setDist (s' k) (s' r) ∧ ω' ≤ setDist (s' k) (F.antipodal '' (s' r))) →
        ((consSectors S_j s₁ s').ncard : ℝ) ≤
          K * (l' / l) ^ (n - 3) * (1 + 1 / (M ^ (j - 1) * l * ω')) := by
  intro H
  have hM_pos : 0 < M := by linarith
  let c₀ : Plane := WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]
  let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
  obtain ⟨K, hK_pos, hK⟩ := H F (circleFermiCurve_isCr c₀ 1 one_pos (by norm_num))
    (circleFermiCurve_isStrictlyConvex c₀ 1 one_pos)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2097152 * K)
  let m : ℕ := max m₀ 4
  have hm4 : 4 ≤ m := le_max_right m₀ 4
  have hMm_gt_K : 2097152 * K < M ^ m := by
    have h1 : 2097152 * K < (m : ℝ) := hm₀.trans_le (by exact_mod_cast le_max_left m₀ 4)
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact h1.trans_le (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) m))
  obtain ⟨_, _, hi2, hij, _, _, hj_lo, hj_hi, hi_lo, hi_hi, hl_lt, hω',
    S_j, S_i, s₁, s', hSj, hSi, hsh_j, hsh_i, hs₁, hs', hd1, hd2, hncard_ge⟩ :=
    exists_twoScale_witness hM hm4
  have hbound := hK (4 * m) (6 * m) 4 (M ^ (3 * m))⁻¹ (M ^ (2 * m))⁻¹ (4 * (M ^ (2 * m))⁻¹)
    S_j S_i s₁ s' hi2 hij (by norm_num) hj_lo hj_hi hi_lo hi_hi
    hSj hSi hsh_j hsh_i hl_lt hω' hs₁ hs' ⟨0, 1, by decide, by decide, hd1, hd2⟩
  have hdiv : (M ^ (2 * m))⁻¹ / (M ^ (3 * m))⁻¹ = M ^ m := by
    have h3 : M ^ (3 * m) = M ^ (2 * m) * M ^ m := by
      rw [← pow_add, show 2 * m + m = 3 * m by ring]
    rw [h3]; field_simp [(pow_pos hM_pos (2 * m)).ne', (pow_pos hM_pos m).ne']
  have hdenom_ge : 1 ≤ M ^ (6 * m - 1) * (M ^ (3 * m))⁻¹ * (4 * (M ^ (2 * m))⁻¹) := by
    have hj_split : 6 * m - 1 = (3 * m + 2 * m) + (m - 1) := by omega
    rw [hj_split, pow_add, pow_add]
    have hcancel : M ^ (3 * m) * M ^ (2 * m) * M ^ (m - 1) * (M ^ (3 * m))⁻¹ *
        (4 * (M ^ (2 * m))⁻¹) = 4 * M ^ (m - 1) := by
      field_simp [(pow_pos hM_pos (3 * m)).ne', (pow_pos hM_pos (2 * m)).ne']
    rw [hcancel]
    have hpow_ge1 : (1 : ℝ) ≤ M ^ (m - 1) := one_le_pow₀ (by linarith)
    linarith
  have hfrac_le1 : 1 / (M ^ (6 * m - 1) * (M ^ (3 * m))⁻¹ * (4 * (M ^ (2 * m))⁻¹)) ≤ 1 :=
    div_le_one_of_le₀ hdenom_ge (by linarith)
  rw [show 4 - 3 = 1 by norm_num, pow_one, hdiv] at hbound
  have hrhs_le :
      K * M ^ m * (1 + 1 / (M ^ (6 * m - 1) * (M ^ (3 * m))⁻¹ * (4 * (M ^ (2 * m))⁻¹))) ≤
        2 * K * M ^ m := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith [hfrac_le1] :
      1 + 1 / (M ^ (6 * m - 1) * (M ^ (3 * m))⁻¹ * (4 * (M ^ (2 * m))⁻¹)) ≤ 2)
      (mul_pos hK_pos (pow_pos hM_pos m)).le
    linarith
  have hlhs_gt : 2 * K * M ^ m < (M ^ m) ^ 2 / 1048576 := by
    rw [lt_div_iff₀ (by norm_num), sq, show 2 * K * M ^ m * 1048576 = (2097152 * K) * M ^ m by ring]
    exact mul_lt_mul_of_pos_right hMm_gt_K (pow_pos hM_pos m)
  linarith

/-- **Disproof of Theorem `\label{pro3}` (`LMPrevised1.tex`, lines 565–572):** for every
`M ≥ 10`, the claimed two-scale sector counting bound
`#Cons(s₁; s'₂, ..., s'ₙ) ≤ K (l' / l)^{n-3} (1 + 1 / (M^{j-1} l ω'))` is false. -/
theorem not_pro3 (M : ℝ) (hM : 10 ≤ M) :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      ∃ K > 0, ∀ (i j n : ℕ) (l l' ω' : ℝ) (S_j S_i : Set (Set Plane))
        (s₁ : Set Plane) (s' : Fin (n - 1) → Set Plane),
        2 ≤ i → i < j → 3 ≤ n →
        1 / M ^ ((j : ℝ) - 3 / 2) ≤ l → l ≤ 1 / M ^ (((j : ℝ) - 1) / 2) →
        1 / M ^ ((i : ℝ) - 3 / 2) ≤ l' → l' ≤ 1 / M ^ (((i : ℝ) - 1) / 2) →
        F.IsSectorization l S_j → F.IsSectorization l' S_i →
        l < l' / 4 → 4 * l' ≤ ω' →
        s₁ ∈ S_j → (∀ r, s' r ∈ S_i) →
        (∃ k r : Fin (n - 1), k ≠ r ∧
          ω' ≤ setDist (s' k) (s' r) ∧ ω' ≤ setDist (s' k) (F.antipodal '' (s' r))) →
        ((consSectors S_j s₁ s').ncard : ℝ) ≤
          K * (l' / l) ^ (n - 3) * (1 + 1 / (M ^ (j - 1) * l * ω')) := by
  intro H
  refine not_pro3_collarShell M hM fun F hcr hconv ↦ ?_
  obtain ⟨K, hK_pos, hK⟩ := H F hcr hconv
  exact ⟨K, hK_pos, fun i j n l l' ω' S_j S_i s₁ s' hi2 hij hn hj_lo hj_hi hi_lo hi_hi
    hSj hSi _ _ hl_lt hω' hs₁ hs' ⟨k, r, hkr, _, hd1, hd2⟩ ↦
      hK i j n l l' ω' S_j S_i s₁ s' hi2 hij hn hj_lo hj_hi hi_lo hi_hi
        hSj hSi hl_lt hω' hs₁ hs' ⟨k, r, hkr, hd1, hd2⟩⟩

/-- **Disproof of Example 4.2 (`LMPrevised1.tex`, lines 577–583):** for every `M ≥ 10`, on
two-scale anisotropic collar-shell sectorizations of lengths `l = M^{-j/2}` and `l' = M^{-i/2}`, the
claimed bound `#Cons(s^{(j)}_1; s^{(i)}_2, ..., s^{(i)}_n) ≤ C' M^{(j - i) / 2}` fails even for
`n = 4` with coarse separation `ω' = 4 l'`. -/
theorem not_example4_2 (M : ℝ) (hM : 10 ≤ M) :
    ¬ ∀ (F : FermiCurve), F.IsCr 2 → F.IsStrictlyConvex →
      ∃ C' > 0, ∀ (i j n : ℕ) (ω' : ℝ) (S_j S_i : Set (Set Plane))
        (s₁ : Set Plane) (s' : Fin (n - 1) → Set Plane),
        2 ≤ i → i < j → 3 ≤ n →
        F.IsSectorization (M ^ (-(j : ℝ) / 2)) S_j →
        F.IsSectorization (M ^ (-(i : ℝ) / 2)) S_i →
        (∀ s ∈ S_j, s ⊆ collarShell F.dispersion 0 M j) →
        (∀ s ∈ S_i, s ⊆ collarShell F.dispersion 0 M i) →
        M ^ (-(j : ℝ) / 2) < M ^ (-(i : ℝ) / 2) / 4 →
        4 * M ^ (-(i : ℝ) / 2) ≤ ω' →
        s₁ ∈ S_j → (∀ r, s' r ∈ S_i) →
        (∃ k r : Fin (n - 1), k ≠ r ∧
          ω' ≤ setDist (s' k) (s' r) ∧ ω' ≤ setDist (s' k) (F.antipodal '' (s' r))) →
        ((consSectors S_j s₁ s').ncard : ℝ) ≤ C' * M ^ (((j : ℝ) - (i : ℝ)) / 2) := by
  intro H
  have hM_pos : 0 < M := by linarith
  let c₀ : Plane := WithLp.toLp 2 ![-(1 / 4 : ℝ), (1 / 4 : ℝ)]
  let F : FermiCurve := circleFermiCurve c₀ 1 one_pos
  obtain ⟨C', _, hC'⟩ := H F (circleFermiCurve_isCr c₀ 1 one_pos (by norm_num))
    (circleFermiCurve_isStrictlyConvex c₀ 1 one_pos)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1048576 * C')
  let m : ℕ := max m₀ 4
  have hm4 : 4 ≤ m := le_max_right m₀ 4
  have hMm_gt_C' : 1048576 * C' < M ^ m := by
    have h1 : 1048576 * C' < (m : ℝ) := hm₀.trans_le (by exact_mod_cast le_max_left m₀ 4)
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact h1.trans_le (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) m))
  obtain ⟨_, _, hi2, hij, hl_rpow, hl'_rpow, _, _, _, _, hl_lt, hω',
    S_j, S_i, s₁, s', hSj, hSi, hsh_j, hsh_i, hs₁, hs', hd1, hd2, hncard_ge⟩ :=
    exists_twoScale_witness hM hm4
  let i : ℕ := 4 * m
  let j : ℕ := 6 * m
  let ω' : ℝ := 4 * (M ^ (2 * m))⁻¹
  have hbound := hC' i j 4 ω' S_j S_i s₁ s' hi2 hij (by norm_num)
    (hl_rpow ▸ hSj) (hl'_rpow ▸ hSi) hsh_j hsh_i
    (by rwa [← hl_rpow, ← hl'_rpow]) (by rw [← hl'_rpow])
    hs₁ hs' ⟨0, 1, by decide, hd1, hd2⟩
  have hexp : ((j : ℝ) - (i : ℝ)) / 2 = (m : ℝ) := by dsimp [i, j]; push_cast; ring
  rw [hexp, Real.rpow_natCast] at hbound
  have hlhs_gt : C' * M ^ m < (M ^ m) ^ 2 / 1048576 := by
    rw [lt_div_iff₀ (by norm_num), sq, show C' * M ^ m * 1048576 = (1048576 * C') * M ^ m by ring]
    exact mul_lt_mul_of_pos_right hMm_gt_C' (pow_pos hM_pos m)
  linarith

end Papers.arxiv_2109_02135
