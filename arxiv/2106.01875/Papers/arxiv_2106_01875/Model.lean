module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Probability.Distributions.Pareto

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Cliques in Geometric Inhomogeneous Random Graphs: Model & Probability Space (`arxiv-2106.01875`)

This module formalizes the Geometric Inhomogeneous Random Graph (GIRG) model from Section 1 of
`arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*, R. Michielan,
C. Stegehuis): i.i.d. Pareto vertex weights, i.i.d. uniform positions on the $d$-dimensional torus
$\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ with $\ell_\infty$ distance, connection probabilities,
and the joint attribute-graph probability measure on `GirgSampleSpace d n`.

## Main declarations

* **Pareto weight law and mean**: `girgMean`, `girgMean_def`, `girgMean_pos`, `girgMean_nonneg`,
  `girgMean_gt_two_mul`, `paretoMeasure_real_Ioi`, `paretoPDFReal_girg`,
  `integral_id_paretoMeasure_eq_girgMean`, `not_integrable_sq_paretoMeasure_girg`.
* **Torus ground space and $\ell_\infty$ distance**: `unitAddCircle_norm_sub_eq_min`,
  `unitAddCircle_norm_le_half`, `unitAddTorus_norm_sub_eq_sup'`, `unitAddTorus_norm_sub_le_half`,
  `unitAddCircle_volume_real_image_Icc`, `unitAddTorus_volume_real_box`,
  `unitAddTorus_volume_real_norm_le`.
* **Connection probabilities and joint GIRG probability measure**: `GirgAttrSpace`,
  `girgAttrSpace_def`, `GirgSampleSpace`, `girgSampleSpace_def`, `girgAttrMeasure`,
  `girgAttrMeasure_def`, `isProbabilityMeasure_girgAttrMeasure`, `girgConnProb`,
  `girgConnProb_def`, `girgConnProb_nonneg`, `girgConnProb_le_one`, `girgConnProb_symm`,
  `girgConnProb_of_pos`, `measurable_girgConnProb`, `girgEdgeProb`, `girgEdgeProb_def`,
  `girgEdgeProb_mk`, `girgEdgeProb_mk_of_ne`, `measurable_girgEdgeProb_coe`, `girgGraphKernel`,
  `girgGraphKernel_def`, `girgGraphKernel_apply`, `instIsMarkovKernelGirgGraphKernel`,
  `girgMeasure`, `girgMeasure_def`, `isProbabilityMeasure_girgMeasure`, `girgMeasure_fst`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``, ``: `paretoMeasure_real_Ioi`, `paretoPDFReal_girg`,
  `girgMean`, `integral_id_paretoMeasure_eq_girgMean`, `not_integrable_sq_paretoMeasure_girg`.
- ``: `unitAddTorus_volume_real_box`, `unitAddCircle_norm_sub_eq_min`,
  `unitAddTorus_norm_sub_eq_sup'`.
- ``: `girgConnProb`, `girgEdgeProb`, `girgEdgeProb_mk_of_ne`,
  `girgGraphKernel`, `girgMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Pareto Weight Law and Mean -/

/-- The mean vertex weight $\mu = \frac{\tau - 1}{\tau - 2} w_0$ of the GIRG Pareto law. -/
def girgMean (w₀ τ : ℝ) : ℝ := (τ - 1) / (τ - 2) * w₀

/-- Definitional unfolding of `girgMean`. -/
theorem girgMean_def (w₀ τ : ℝ) : girgMean w₀ τ = (τ - 1) / (τ - 2) * w₀ := by rfl

/-- When $w_0 > 0$ and $\tau > 2$, `girgMean w₀ τ` is strictly positive. -/
theorem girgMean_pos {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 2 < τ) : 0 < girgMean w₀ τ := by
  rw [girgMean_def]; exact mul_pos (div_pos (by linarith) (by linarith)) hw₀

/-- When $w_0 \ge 0$ and $\tau > 2$, `girgMean w₀ τ` is nonnegative. -/
theorem girgMean_nonneg {w₀ τ : ℝ} (hw₀ : 0 ≤ w₀) (hτ : 2 < τ) : 0 ≤ girgMean w₀ τ := by
  rw [girgMean_def]; exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hw₀

/-- When $w_0 > 0$ and $\tau \in (2, 3)$, the GIRG mean weight satisfies $2 w_0 < \mu$. -/
theorem girgMean_gt_two_mul {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ) (hτ₃ : τ < 3) :
    2 * w₀ < girgMean w₀ τ := by
  rw [girgMean_def]
  have hquot : 2 < (τ - 1) / (τ - 2) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  nlinarith

/-- Complementary CDF of the GIRG Pareto weight law above $w_0 > 0$:
$\mathbb{P}(\mathbf{w} > w) = (w_0 / w)^{\tau - 1}$. -/
theorem paretoMeasure_real_Ioi {w₀ τ : ℝ} (w : ℝ) (hw₀ : 0 < w₀) (hτ : 1 < τ) (hw : w₀ ≤ w) :
    (paretoMeasure w₀ (τ - 1)).real (Set.Ioi w) = (w₀ / w) ^ (τ - 1) := by
  have hr : 0 < τ - 1 := sub_pos.mpr hτ
  let _ := isProbabilityMeasure_paretoMeasure hw₀ hr
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq hw₀ hr w,
    ite_eq_right_iff.mpr (fun h ↦ (hw.not_gt h).elim)]
  ring

/-- PDF of the GIRG Pareto weight law above $w_0 > 0$:
$f_{\mathbf{w}}(w) = (\tau - 1) w_0^{\tau - 1} / w^\tau$. -/
theorem paretoPDFReal_girg {w₀ : ℝ} (τ w : ℝ) (hw₀ : 0 < w₀) (hw : w₀ ≤ w) :
    paretoPDFReal w₀ (τ - 1) w = (τ - 1) * w₀ ^ (τ - 1) / w ^ τ := by
  rw [paretoPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h hw).elim),
    show -(τ - 1 + 1) = -τ by ring, Real.rpow_neg (hw₀.trans_le hw).le, div_eq_mul_inv]

/-- For $w_0 > 0$ and $\tau > 2$, the mean of `paretoMeasure w₀ (τ - 1)` equals `girgMean w₀ τ`. -/
theorem integral_id_paretoMeasure_eq_girgMean {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 2 < τ) :
    (∫ w, w ∂paretoMeasure w₀ (τ - 1)) = girgMean w₀ τ := by
  rw [TauCeti.Probability.integral_id_paretoMeasure hw₀ (by linarith), girgMean_def]; ring

/-- For $w_0 > 0$ and $\tau \in (2, 3)$, the second moment of `paretoMeasure w₀ (τ - 1)`
diverges. -/
theorem not_integrable_sq_paretoMeasure_girg {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ₂ : 2 < τ)
    (hτ₃ : τ < 3) : ¬ Integrable (fun w : ℝ ↦ w ^ 2) (paretoMeasure w₀ (τ - 1)) :=
  TauCeti.Probability.not_integrable_sq_paretoMeasure hw₀ (by linarith) (by linarith)

/-! ### 2. Torus Ground Space and Norms -/

private lemma unitAddCircle_norm_sub_eq_min_of_le {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hba : b ≤ a) :
    ‖(a : UnitAddCircle) - (b : UnitAddCircle)‖ = min |a - b| (1 - |a - b|) := by
  have h0 : 0 ≤ a - b := sub_nonneg.mpr hba
  rw [← QuotientAddGroup.mk_sub, abs_of_nonneg h0]
  rcases eq_or_lt_of_le (by linarith [ha.2, hb.1] : a - b ≤ 1) with hEq | hlt
  · rw [hEq, AddCircle.coe_period, norm_zero, sub_self, min_eq_right zero_le_one]
  · rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨h0, hlt⟩]

/-- For $a, b \in [0, 1]$,
$\|(a : \mathbb{T}^1) - (b : \mathbb{T}^1)\| = \min(|a - b|, 1 - |a - b|)$. -/
theorem unitAddCircle_norm_sub_eq_min {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    ‖(a : UnitAddCircle) - (b : UnitAddCircle)‖ = min |a - b| (1 - |a - b|) := by
  rcases le_total b a with hba | hab
  · exact unitAddCircle_norm_sub_eq_min_of_le ha hb hba
  · rw [norm_sub_rev, abs_sub_comm]; exact unitAddCircle_norm_sub_eq_min_of_le hb ha hab

/-- Every element of the unit circle $\mathbb{T}^1$ has norm at most $1 / 2$. -/
theorem unitAddCircle_norm_le_half (u : UnitAddCircle) : ‖u‖ ≤ 1 / 2 := by
  have huniv : u ∈ (((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (0 + 1)) := by
    rw [AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (0 : ℝ)]; trivial
  obtain ⟨x, hx, rfl⟩ := huniv
  rw [zero_add] at hx
  rw [show ‖(x : UnitAddCircle)‖ = ‖(x : UnitAddCircle) - ((0 : ℝ) : UnitAddCircle)‖ by simp,
    unitAddCircle_norm_sub_eq_min hx ⟨le_rfl, zero_le_one⟩, sub_zero, abs_of_nonneg hx.1]
  linarith [min_le_left x (1 - x), min_le_right x (1 - x)]

/-- For $d > 0$ and $x, y \in \mathbb{T}^d$, the $\ell_\infty$ norm on `UnitAddTorus (Fin d)` equals
$\max_{i} \|x_i - y_i\|$. -/
theorem unitAddTorus_norm_sub_eq_sup' {d : ℕ} (hd : 0 < d) (x y : UnitAddTorus (Fin d)) :
    ‖x - y‖ = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i ↦ ‖x i - y i‖) := by
  let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [Pi.norm_def, ← Finset.sup'_eq_sup hne]
  simpa [Function.comp_def, coe_nnNorm] using
    Finset.apply_sup'_eq_sup'_comp hne (f := fun i : Fin d ↦ ‖(x - y) i‖₊)
      (g := ((↑) : ℝ≥0 → ℝ)) (fun _ _ ↦ NNReal.coe_max _ _)

/-- For $d > 0$ and $x, y \in \mathbb{T}^d$, the $\ell_\infty$ torus distance satisfies
$\|x - y\| \le 1 / 2$. -/
theorem unitAddTorus_norm_sub_le_half {d : ℕ} (hd : 0 < d) (x y : UnitAddTorus (Fin d)) :
    ‖x - y‖ ≤ 1 / 2 := by
  rw [unitAddTorus_norm_sub_eq_sup' hd x y]
  exact Finset.sup'_le _ _ fun h _ ↦ unitAddCircle_norm_le_half (x h - y h)

private lemma eq_of_mk_eq_on_Ioo {y x : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx0 : 0 < x)
    (hx1 : x < 1) (hyx : (y : UnitAddCircle) = (x : UnitAddCircle)) : y = x := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hyx)
  simp only [zsmul_eq_mul, mul_one] at hm
  have hm0 : (m : ℝ) = 0 := by
    exact_mod_cast (show m = 0 by
      have hlo : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
      have hhi : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      omega)
  linarith

private lemma unitAddCircle_volume_image_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a ≤ b) :
    (volume : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) =
      ENNReal.ofReal (b - a) := by
  set U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b
  have hmeasU : MeasurableSet U :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
    · have hU : U = Set.univ := by
        simpa [U, zero_add] using AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (0 : ℝ)
      rw [hU, UnitAddCircle.measure_univ, sub_zero, ENNReal.ofReal_one]
    · rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hmeasU, zero_add]
      have hset : QuotientAddGroup.mk ⁻¹' U ∩ Set.Ioc 0 1 = {1} ∪ Set.Ioc 0 b := by
        ext x
        simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Icc,
          Set.mem_Ioc, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨y, ⟨hy0, hyb⟩, hyx⟩, hx0, hx1⟩
          rcases eq_or_lt_of_le hx1 with rfl | hx_lt
          · exact Or.inl rfl
          · exact Or.inr ⟨hx0, eq_of_mk_eq_on_Ioo hy0 (hyb.trans hb_lt.le) hx0 hx_lt hyx ▸ hyb⟩
        · rintro (rfl | ⟨hx0, hxb⟩)
          · exact ⟨⟨0, ⟨le_rfl, hab⟩, (QuotientAddGroup.mk_zero _).trans
              (AddCircle.coe_period (1 : ℝ)).symm⟩, zero_lt_one, le_rfl⟩
          · exact ⟨⟨x, ⟨hx0.le, hxb⟩, rfl⟩, hx0, hxb.trans hb_lt.le⟩
      rw [hset]
      exact le_antisymm ((measure_union_le _ _).trans (by simp [Real.volume_Ioc]))
        (Real.volume_Ioc ▸ measure_mono Set.subset_union_right)
  · rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 hmeasU, zero_add]
    have hset : QuotientAddGroup.mk ⁻¹' U ∩ Set.Ioc 0 1 = Set.Icc a b := by
      ext x
      simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Icc, Set.mem_Ioc]
      refine ⟨?_, fun ⟨hxa, hxb⟩ ↦ ⟨⟨x, ⟨hxa, hxb⟩, rfl⟩, ha_pos.trans_le hxa, hxb.trans hb.2⟩⟩
      rintro ⟨⟨y, ⟨hya, hyb⟩, hyx⟩, hx0, hx1⟩
      rcases eq_or_lt_of_le hx1 with rfl | hx_lt
      · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hyx)
        simp only [zsmul_eq_mul, mul_one] at hm
        have hm0 : (m : ℝ) = 0 := by
          exact_mod_cast (show m = 0 by
            have hlo : 0 ≤ m := by exact_mod_cast (by linarith [ha_pos] : (-1 : ℝ) < (m : ℝ))
            have hhi : m ≤ 0 := by exact_mod_cast (by linarith [hb.2] : (m : ℝ) ≤ 0)
            omega)
        exact ⟨by linarith, by linarith⟩
      · have hy := eq_of_mk_eq_on_Ioo (ha.1.trans hya) (hyb.trans hb.2) hx0 hx_lt hyx
        exact ⟨hy ▸ hya, hy ▸ hyb⟩
    rw [hset, Real.volume_Icc]

/-- Real-valued Haar measure of the projected interval $[a, b] \subseteq [0, 1]$ on
`UnitAddCircle`. -/
theorem unitAddCircle_volume_real_image_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a ≤ b) :
    (volume : Measure UnitAddCircle).real (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) = b - a := by
  rw [measureReal_def, unitAddCircle_volume_image_Icc ha hb hab,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Uniform box probability on `UnitAddTorus (Fin d)`: for $a, b \in [0, 1]^d$ with $a_j \le b_j$,
the Haar measure of $\prod_j [a_j, b_j]$ equals $\prod_j (b_j - a_j)$. -/
theorem unitAddTorus_volume_real_box {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, a j ∈ Set.Icc 0 1) (hb : ∀ j, b j ∈ Set.Icc 0 1) (hab : ∀ j, a j ≤ b j) :
    (volume : Measure (UnitAddTorus (Fin d))).real
        (Set.univ.pi fun j ↦ ((↑) : ℝ → UnitAddCircle) '' Set.Icc (a j) (b j)) =
      ∏ j : Fin d, (b j - a j) := by
  rw [measureReal_def, volume_pi, Measure.pi_pi]
  simp_rw [fun j ↦ unitAddCircle_volume_image_Icc (ha j) (hb j) (hab j)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hab j)),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab j))]

private lemma unitAddCircle_volume_real_norm_le {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure UnitAddCircle).real {u : UnitAddCircle | ‖u‖ ≤ r} ≤ 2 * r := by
  rcases le_or_gt (1 / 2 : ℝ) r with hhalf | hhalf
  · exact ((measureReal_mono (Set.subset_univ _)).trans probReal_univ.le).trans (by linarith)
  · have hsub : {u : UnitAddCircle | ‖u‖ ≤ r} ⊆
        (((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 r) ∪
          (((↑) : ℝ → UnitAddCircle) '' Set.Icc (1 - r) 1) := fun u hu ↦ by
      have huniv : u ∈ (((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 (0 + 1)) := by
        rw [AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (0 : ℝ)]; trivial
      obtain ⟨x, hx, rfl⟩ := huniv; rw [zero_add] at hx
      rw [Set.mem_ofPred_eq,
        show ‖(x : UnitAddCircle)‖ = ‖(x : UnitAddCircle) - ((0 : ℝ) : UnitAddCircle)‖ by simp,
        unitAddCircle_norm_sub_eq_min hx ⟨le_rfl, zero_le_one⟩, sub_zero, abs_of_nonneg hx.1] at hu
      exact (min_le_iff.mp hu).elim (fun h1 ↦ Or.inl ⟨x, ⟨hx.1, h1⟩, rfl⟩)
        fun h2 ↦ Or.inr ⟨x, ⟨by linarith, hx.2⟩, rfl⟩
    refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
    rw [unitAddCircle_volume_real_image_Icc ⟨le_rfl, zero_le_one⟩ ⟨hr, by linarith⟩ hr,
      unitAddCircle_volume_real_image_Icc ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩
        (by linarith)]
    linarith

/-- Upper bound on the Haar measure of a closed $\ell_\infty$ ball of radius $r \ge 0$ in
`UnitAddTorus (Fin d)`. -/
theorem unitAddTorus_volume_real_norm_le {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (UnitAddTorus (Fin d))).real {z : UnitAddTorus (Fin d) | ‖z‖ ≤ r} ≤
      (min 1 (2 * r)) ^ d := by
  have hset : {z : UnitAddTorus (Fin d) | ‖z‖ ≤ r} =
      Set.univ.pi (fun _ : Fin d ↦ {u : UnitAddCircle | ‖u‖ ≤ r}) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    rw [show ‖z‖ = ‖z - 0‖ by simp, unitAddTorus_norm_sub_eq_sup' hd z 0]
    exact ⟨fun h i ↦ by simpa using (Finset.le_sup'
      (fun j : Fin d ↦ ‖z j - (0 : UnitAddTorus (Fin d)) j‖) (Finset.mem_univ i)).trans h,
      fun h ↦ Finset.sup'_le _ _ fun i _ ↦ by simpa using h i⟩
  rw [hset, measureReal_def, volume_pi, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg (le_min ?_ ?_) d <;> rw [← measureReal_def]
  · exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  · exact unitAddCircle_volume_real_norm_le hr

/-! ### 3. Edge Probability and Joint GIRG Probability Space -/

/-- Vertex attribute space `(Fin n → ℝ) × (Fin n → UnitAddTorus (Fin d))`. -/
abbrev GirgAttrSpace (d n : ℕ) : Type := (Fin n → ℝ) × (Fin n → UnitAddTorus (Fin d))

/-- Definitional unfolding of `GirgAttrSpace`. -/
theorem girgAttrSpace_def (d n : ℕ) :
    GirgAttrSpace d n = ((Fin n → ℝ) × (Fin n → UnitAddTorus (Fin d))) := by rfl

/-- Joint GIRG sample space `GirgAttrSpace d n × SimpleGraph (Fin n)`. -/
abbrev GirgSampleSpace (d n : ℕ) : Type := GirgAttrSpace d n × SimpleGraph (Fin n)

/-- Definitional unfolding of `GirgSampleSpace`. -/
theorem girgSampleSpace_def (d n : ℕ) :
    GirgSampleSpace d n = (GirgAttrSpace d n × SimpleGraph (Fin n)) := by rfl

/-- Product law of i.i.d. Pareto weights and i.i.d. uniform torus positions on `GirgAttrSpace`. -/
def girgAttrMeasure (d : ℕ) (w₀ τ : ℝ) (n : ℕ) : Measure (GirgAttrSpace d n) :=
  (Measure.pi fun _ : Fin n ↦ paretoMeasure w₀ (τ - 1)).prod
    (Measure.pi fun _ : Fin n ↦ (volume : Measure (UnitAddTorus (Fin d))))

/-- Definitional unfolding of `girgAttrMeasure`. -/
theorem girgAttrMeasure_def (d : ℕ) (w₀ τ : ℝ) (n : ℕ) :
    girgAttrMeasure d w₀ τ n = (Measure.pi fun _ : Fin n ↦ paretoMeasure w₀ (τ - 1)).prod
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (UnitAddTorus (Fin d)))) := by rfl

/-- When $w_0 > 0$ and $\tau > 1$, `girgAttrMeasure d w₀ τ n` is a probability measure. -/
theorem isProbabilityMeasure_girgAttrMeasure {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ)
    (n : ℕ) : IsProbabilityMeasure (girgAttrMeasure d w₀ τ n) := by
  rw [girgAttrMeasure_def]
  let _ : IsProbabilityMeasure (paretoMeasure w₀ (τ - 1)) :=
    isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  infer_instance

/-- Raw GIRG connection probability: $1$ at $r = 0$, and
$\min((\max(w_1, 0)\max(w_2, 0) / (\max(\mathrm{scale}, 0)|r|^d))^\gamma, 1)$ for $r \ne 0$. -/
def girgConnProb (d : ℕ) (γ scale w₁ w₂ r : ℝ) : ℝ :=
  if r = 0 then 1 else min (((max w₁ 0 * max w₂ 0) / (max scale 0 * |r| ^ d)) ^ γ) 1

/-- Definitional unfolding of `girgConnProb`. -/
theorem girgConnProb_def (d : ℕ) (γ scale w₁ w₂ r : ℝ) :
    girgConnProb d γ scale w₁ w₂ r =
      if r = 0 then 1 else min (((max w₁ 0 * max w₂ 0) / (max scale 0 * |r| ^ d)) ^ γ) 1 := by rfl

/-- `girgConnProb` is always nonnegative. -/
theorem girgConnProb_nonneg (d : ℕ) (γ scale w₁ w₂ r : ℝ) :
    0 ≤ girgConnProb d γ scale w₁ w₂ r := by
  rw [girgConnProb_def]; split_ifs
  · exact zero_le_one
  · exact le_min (Real.rpow_nonneg (by positivity) γ) zero_le_one

/-- `girgConnProb` is always bounded above by $1$. -/
theorem girgConnProb_le_one (d : ℕ) (γ scale w₁ w₂ r : ℝ) :
    girgConnProb d γ scale w₁ w₂ r ≤ 1 := by
  rw [girgConnProb_def]; split_ifs
  · exact le_rfl
  · exact min_le_right _ 1

/-- `girgConnProb` is symmetric in `w₁` and `w₂`. -/
theorem girgConnProb_symm (d : ℕ) (γ scale w₁ w₂ r : ℝ) :
    girgConnProb d γ scale w₁ w₂ r = girgConnProb d γ scale w₂ w₁ r := by
  rw [girgConnProb_def, girgConnProb_def, mul_comm (max w₁ 0) (max w₂ 0)]

/-- For $w_1, w_2 \ge 0$, $\mathrm{scale} > 0$, and $r > 0$, `girgConnProb` simplifies to
$\min\left(\left(\frac{w_1 w_2}{\mathrm{scale} \cdot r^d}\right)^\gamma, 1\right)$. -/
theorem girgConnProb_of_pos {d : ℕ} {γ scale w₁ w₂ r : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hscale : 0 < scale) (hr : 0 < r) :
    girgConnProb d γ scale w₁ w₂ r = min (((w₁ * w₂) / (scale * r ^ d)) ^ γ) 1 := by
  rw [girgConnProb_def, ite_eq_right_iff.mpr (fun h ↦ (hr.ne' h).elim),
    max_eq_left hw₁, max_eq_left hw₂, max_eq_left hscale.le, abs_of_pos hr]

/-- Joint measurability of `(w₁, w₂, r) ↦ girgConnProb d γ scale w₁ w₂ r`. -/
@[fun_prop]
theorem measurable_girgConnProb (d : ℕ) (γ scale : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ girgConnProb d γ scale p.1 p.2.1 p.2.2) := by
  have hzero : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 = 0} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
  refine Measurable.ite hzero measurable_const ?_
  have hnum : Measurable (fun p : ℝ × ℝ × ℝ ↦ max p.1 0 * max p.2.1 0) :=
    Continuous.measurable (by fun_prop)
  have hden : Measurable (fun p : ℝ × ℝ × ℝ ↦ max scale 0 * |p.2.2| ^ d) :=
    Continuous.measurable (by fun_prop)
  exact ((hnum.div hden).pow_const γ).min measurable_const

/-- Edge connection probability assignment `Sym2 (Fin n) → unitInterval` of the GIRG given vertex
weights `w` and torus positions `x`. -/
def girgEdgeProb (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) (w : Fin n → ℝ)
    (x : Fin n → UnitAddTorus (Fin d)) : Sym2 (Fin n) → unitInterval :=
  Sym2.lift ⟨fun u v ↦
    ⟨girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w u) (w v) ‖x u - x v‖,
      Set.mem_Icc.mpr ⟨girgConnProb_nonneg .., girgConnProb_le_one ..⟩⟩,
    fun u v ↦ Subtype.ext <| by
      dsimp only
      rw [girgConnProb_symm, norm_sub_rev]⟩

/-- Definitional unfolding of `girgEdgeProb`. -/
theorem girgEdgeProb_def (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) (w : Fin n → ℝ)
    (x : Fin n → UnitAddTorus (Fin d)) :
    girgEdgeProb d w₀ τ γ n w x =
      Sym2.lift ⟨fun u v ↦
        ⟨girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w u) (w v) ‖x u - x v‖,
          Set.mem_Icc.mpr ⟨girgConnProb_nonneg .., girgConnProb_le_one ..⟩⟩,
        fun u v ↦ Subtype.ext <| by dsimp only; rw [girgConnProb_symm, norm_sub_rev]⟩ := by rfl

@[simp, grind =]
theorem girgEdgeProb_mk (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) (w : Fin n → ℝ)
    (x : Fin n → UnitAddTorus (Fin d)) (u v : Fin n) :
    (girgEdgeProb d w₀ τ γ n w x s(u, v) : ℝ) =
      girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (w u) (w v) ‖x u - x v‖ := by rfl

/-- Explicit GIRG edge probability for $x_u \ne x_v$ and $w_u, w_v \ge 0$ when $w_0 > 0$,
$\tau > 2$, and $n > 0$: $p_{uv} = \min((w_u w_v / (n \mu \|x_u - x_v\|^d))^\gamma, 1)$. -/
theorem girgEdgeProb_mk_of_ne {d : ℕ} {w₀ τ γ : ℝ} {n : ℕ} {w : Fin n → ℝ}
    {x : Fin n → UnitAddTorus (Fin d)} {u v : Fin n} (hwu : 0 ≤ w u) (hwv : 0 ≤ w v)
    (hw₀ : 0 < w₀) (hτ : 2 < τ) (hn : 0 < n) (hx : x u ≠ x v) :
    (girgEdgeProb d w₀ τ γ n w x s(u, v) : ℝ) =
      min (((w u * w v) / ((n : ℝ) * girgMean w₀ τ * ‖x u - x v‖ ^ d)) ^ γ) 1 := by
  rw [girgEdgeProb_mk, girgConnProb_of_pos hwu hwv
    (mul_pos (Nat.cast_pos.mpr hn) (girgMean_pos hw₀ hτ)) (norm_sub_pos_iff.mpr hx)]

private lemma measurable_norm_sub_torus {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → UnitAddTorus (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ ‖f a - g a‖) := by
  simp_rw [← dist_eq_norm]; exact continuous_dist.measurable.comp (hf.prodMk hg)

/-- Measurability of the edge connection probability `wx ↦ (girgEdgeProb ... e : ℝ)` on
`GirgAttrSpace d n`. -/
@[fun_prop]
theorem measurable_girgEdgeProb_coe (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) (e : Sym2 (Fin n)) :
    Measurable (fun wx : GirgAttrSpace d n ↦ (girgEdgeProb d w₀ τ γ n wx.1 wx.2 e : ℝ)) := by
  induction e using Sym2.ind with | _ u v =>
  simp only [girgEdgeProb_mk]
  have hw1 : Measurable (fun wx : GirgAttrSpace d n ↦ wx.1 u) :=
    (measurable_pi_apply u).comp measurable_fst
  have hw2 : Measurable (fun wx : GirgAttrSpace d n ↦ wx.1 v) :=
    (measurable_pi_apply v).comp measurable_fst
  have hnorm : Measurable (fun wx : GirgAttrSpace d n ↦ ‖wx.2 u - wx.2 v‖) :=
    measurable_norm_sub_torus ((measurable_pi_apply u).comp measurable_snd)
      ((measurable_pi_apply v).comp measurable_snd)
  exact (measurable_girgConnProb d γ ((n : ℝ) * girgMean w₀ τ)).comp (hw1.prodMk (hw2.prodMk hnorm))

/-- Markov kernel from `GirgAttrSpace d n` to `SimpleGraph (Fin n)` sampling edges independently
with probabilities `girgEdgeProb d w₀ τ γ n wx.1 wx.2`. -/
def girgGraphKernel (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) :
    Kernel (GirgAttrSpace d n) (SimpleGraph (Fin n)) where
  toFun wx := SimpleGraph.inhomogeneousRandomMeasure (Fin n) (girgEdgeProb d w₀ τ γ n wx.1 wx.2)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    simp_rw [SimpleGraph.inhomogeneousRandomMeasure_apply]
    refine Finset.measurable_sum Finset.univ fun G _ ↦ ?_
    by_cases hG : G ∈ s
    · simp only [Set.indicator_of_mem hG, SimpleGraph.inhomogeneousWeight_def]
      refine Measurable.ennreal_ofReal (Finset.measurable_prod _ fun e _ ↦ ?_)
      by_cases he : e ∈ G.edgeSet
      · simp only [ite_eq_left_iff.mpr (fun h ↦ (h he).elim)]
        exact measurable_girgEdgeProb_coe d w₀ τ γ n e
      · simp only [ite_eq_right_iff.mpr (fun h ↦ (he h).elim)]
        exact measurable_const.sub (measurable_girgEdgeProb_coe d w₀ τ γ n e)
    · simp [Set.indicator_of_notMem hG]

/-- Definitional unfolding of `girgGraphKernel`. -/
theorem girgGraphKernel_def (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) :
    (girgGraphKernel d w₀ τ γ n : GirgAttrSpace d n → Measure (SimpleGraph (Fin n))) =
      fun wx ↦ SimpleGraph.inhomogeneousRandomMeasure (Fin n)
        (girgEdgeProb d w₀ τ γ n wx.1 wx.2) := by rfl

@[simp]
theorem girgGraphKernel_apply (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) (wx : GirgAttrSpace d n) :
    girgGraphKernel d w₀ τ γ n wx =
      SimpleGraph.inhomogeneousRandomMeasure (Fin n) (girgEdgeProb d w₀ τ γ n wx.1 wx.2) := by rfl

/-- `girgGraphKernel d w₀ τ γ n` is a Markov kernel. -/
instance instIsMarkovKernelGirgGraphKernel (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) :
    IsMarkovKernel (girgGraphKernel d w₀ τ γ n) where
  isProbabilityMeasure wx := by rw [girgGraphKernel_apply]; infer_instance

/-- Joint GIRG probability measure on `GirgSampleSpace d n`. -/
def girgMeasure (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) : Measure (GirgSampleSpace d n) :=
  (girgAttrMeasure d w₀ τ n).compProd (girgGraphKernel d w₀ τ γ n)

/-- Definitional unfolding of `girgMeasure`. -/
theorem girgMeasure_def (d : ℕ) (w₀ τ γ : ℝ) (n : ℕ) :
    girgMeasure d w₀ τ γ n =
      (girgAttrMeasure d w₀ τ n).compProd (girgGraphKernel d w₀ τ γ n) := by rfl

/-- When $w_0 > 0$ and $\tau > 1$, `girgMeasure d w₀ τ γ n` is a probability measure. -/
theorem isProbabilityMeasure_girgMeasure {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ)
    (γ : ℝ) (n : ℕ) : IsProbabilityMeasure (girgMeasure d w₀ τ γ n) := by
  rw [girgMeasure_def]
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ n
  infer_instance

/-- When $w_0 > 0$ and $\tau > 1$, the first marginal of `girgMeasure` is `girgAttrMeasure`. -/
theorem girgMeasure_fst {d : ℕ} {w₀ τ : ℝ} (hw₀ : 0 < w₀) (hτ : 1 < τ) (γ : ℝ) (n : ℕ) :
    (girgMeasure d w₀ τ γ n).fst = girgAttrMeasure d w₀ τ n := by
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ n
  rw [girgMeasure_def, Measure.fst_compProd]

end Papers.arxiv_2106_01875

end

end
