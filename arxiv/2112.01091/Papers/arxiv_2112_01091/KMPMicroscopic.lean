module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# KMP Model: Microscopic Dynamics and Exponential Product Reversibility

Formalization of the microscopic KMP energy-redistribution dynamics and exponential product
reversibility from Section 10 (`\label{sap3}`, *KMP model*, lines 2534–2614) of Angèle Bouley and
Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak contact with
boundary reservoirs* (`arXiv:2112.01091v2`), proved under standard Lean axioms:

1. **Microscopic KMP operators and generator** (`kmpBondRedistrib`, `kmpSiteReplace`,
   `kmpExtNeighbors`, `kmpBulkGen`, `kmpBdGen`, `kmpGen`, `kmpProdMeasure`,
   `isProbabilityMeasure_kmpProdMeasure`, `kmpProdMeasure_mean`).
2. **Product exponential reversibility and stationarity** (`kmp_bond_integral_eq`,
   `kmp_bond_symmetric`, `kmp_site_integral_eq`, `kmp_site_symmetric`, `kmpGen_symmetric`,
   `kmpGen_stationary`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal unitInterval

namespace Papers.arxiv_2112_01091

/-! ### 1. Microscopic KMP Dynamics and Product Exponential Reversibility -/

section MicroscopicKMP

variable {d : ℕ}

/-- Two-site KMP energy redistribution `σ^{x, y}_r η` replacing `η_x` by `r(η_x + η_y)` and `η_y`
by `(1 - r)(η_x + η_y)` when `x ≠ y`. -/
def kmpBondRedistrib {α : Type*} [DecidableEq α] (x y : α) (r : ℝ) (eta : α → ℝ) : α → ℝ :=
  if x = y then eta
  else Function.update (Function.update eta x (r * (eta x + eta y))) y ((1 - r) * (eta x + eta y))

/-- Definitional expansion of `kmpBondRedistrib`. -/
theorem kmpBondRedistrib_def {α : Type*} [DecidableEq α] (x y : α) (r : ℝ) (eta : α → ℝ) :
    kmpBondRedistrib x y r eta = if x = y then eta else Function.update
      (Function.update eta x (r * (eta x + eta y))) y ((1 - r) * (eta x + eta y)) := by rfl

/-- Pointwise evaluation of `kmpBondRedistrib` when `x ≠ y`. -/
theorem kmpBondRedistrib_apply_of_ne {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (r : ℝ) (eta : α → ℝ) (z : α) :
    kmpBondRedistrib x y r eta z = if z = y then (1 - r) * (eta x + eta y)
      else if z = x then r * (eta x + eta y) else eta z := by
  rw [kmpBondRedistrib_def, ite_eq_right_iff.mpr fun h ↦ absurd h hxy,
    Function.update_apply, Function.update_apply]

/-- Swapping `x` and `y` in `kmpBondRedistrib` sends `r` to `1 - r`. -/
theorem kmpBondRedistrib_comm_one_sub {α : Type*} [DecidableEq α] (x y : α) (r : ℝ)
    (eta : α → ℝ) : kmpBondRedistrib x y r eta = kmpBondRedistrib y x (1 - r) eta := by
  by_cases hxy : x = y
  · subst hxy; simp [kmpBondRedistrib_def]
  · ext z; rw [kmpBondRedistrib_apply_of_ne hxy, kmpBondRedistrib_apply_of_ne (Ne.symm hxy)]
    by_cases hzy : z = y
    · subst hzy; simp [Ne.symm hxy, add_comm]
    · by_cases hzx : z = x
      · subst hzx; simp [hxy, add_comm]
      · simp [hzy, hzx]

/-- Single-site KMP boundary replacement `σ^x_r η` updating site `x` to energy `r`. -/
def kmpSiteReplace {α : Type*} [DecidableEq α] (x : α) (r : ℝ) (eta : α → ℝ) : α → ℝ :=
  Function.update eta x r
/-- Definitional expansion of `kmpSiteReplace`. -/
theorem kmpSiteReplace_def {α : Type*} [DecidableEq α] (x : α) (r : ℝ) (eta : α → ℝ) :
    kmpSiteReplace x r eta = Function.update eta x r := by rfl
/-- Pointwise evaluation of `kmpSiteReplace`. -/
@[simp, grind =] theorem kmpSiteReplace_apply {α : Type*} [DecidableEq α] (x : α) (r : ℝ)
    (eta : α → ℝ) (z : α) : kmpSiteReplace x r eta z = if z = x then r else eta z := by
  rw [kmpSiteReplace_def, Function.update_apply]

/-- Exterior nearest-neighbor grid points `y ∉ Ω_N` at distance `1 / N` from `x ∈ ℝ^d`. -/
def kmpExtNeighbors (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Finset.univ : Finset (Fin d)).biUnion fun i ↦
    {x + (1 / (N : ℝ)) • EuclideanSpace.single i (1 : ℝ),
      x - (1 / (N : ℝ)) • EuclideanSpace.single i (1 : ℝ)}).filter
    fun y ↦ y ∉ Ω_N ∧ ‖y - x‖ = 1 / (N : ℝ)
/-- Definitional expansion of `kmpExtNeighbors`. -/
theorem kmpExtNeighbors_def (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kmpExtNeighbors Ω_N N x = ((Finset.univ : Finset (Fin d)).biUnion fun i ↦
      {x + (1 / (N : ℝ)) • EuclideanSpace.single i (1 : ℝ),
        x - (1 / (N : ℝ)) • EuclideanSpace.single i (1 : ℝ)}).filter
      fun y ↦ y ∉ Ω_N ∧ ‖y - x‖ = 1 / (N : ℝ) := by rfl

/-- Bulk Markov generator `L^{bulk}_{t, N}` of the KMP process on `Ω_N`, written as `(1/2) N^2`
times the ordered nearest-neighbor sum over `(x, y) ∈ Ω_N × Ω_N`. -/
def kmpBulkGen (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (f : (Ω_N → ℝ) → ℝ) (eta : Ω_N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (N : ℝ) ^ 2 * ∑ x : Ω_N, ∑ y : Ω_N,
    if ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ) then
      ∫ r in (0 : ℝ)..1, (f (kmpBondRedistrib x y r eta) - f eta) else 0
/-- Definitional expansion of `kmpBulkGen`. -/
theorem kmpBulkGen_def (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (f : (Ω_N → ℝ) → ℝ) (eta : Ω_N → ℝ) :
    kmpBulkGen N Ω_N f eta = (1 / 2 : ℝ) * (N : ℝ) ^ 2 * ∑ x : Ω_N, ∑ y : Ω_N,
      if ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ) then
        ∫ r in (0 : ℝ)..1, (f (kmpBondRedistrib x y r eta) - f eta) else 0 := by rfl

/-- Symmetry of each bond term in `r ↦ 1 - r`: swapping `x` and `y` leaves the uniform
redistribution integral unchanged. -/
theorem kmp_bond_integral_comm {α : Type*} [DecidableEq α] (x y : α)
    (f : (α → ℝ) → ℝ) (eta : α → ℝ) :
    (∫ r in (0 : ℝ)..1, (f (kmpBondRedistrib x y r eta) - f eta)) =
      ∫ r in (0 : ℝ)..1, (f (kmpBondRedistrib y x r eta) - f eta) := by
  have h1 : (fun r ↦ f (kmpBondRedistrib x y r eta) - f eta) =
      fun r ↦ f (kmpBondRedistrib y x (1 - r) eta) - f eta :=
    funext fun r ↦ by rw [kmpBondRedistrib_comm_one_sub]
  rw [h1, intervalIntegral.integral_comp_sub_left (fun r ↦ f (kmpBondRedistrib y x r eta) - f eta)
    1]; simp

/-- Boundary Markov generator `L^{bd}_{t, N}` of the KMP process on `Ω_N` (`lam < 0`). -/
def kmpBdGen (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → ℝ) → ℝ) (eta : Ω_N → ℝ) : ℝ :=
  (N : ℝ) * ∑ x : Ω_N, ∑ y ∈ kmpExtNeighbors Ω_N N x,
    ∫ r, (f (kmpSiteReplace x r eta) - f eta) ∂(ProbabilityTheory.expMeasure (-lam y))
/-- Definitional expansion of `kmpBdGen`. -/
theorem kmpBdGen_def (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → ℝ) → ℝ) (eta : Ω_N → ℝ) :
    kmpBdGen N Ω_N lam f eta = (N : ℝ) * ∑ x : Ω_N, ∑ y ∈ kmpExtNeighbors Ω_N N x,
      ∫ r, (f (kmpSiteReplace x r eta) - f eta) ∂(ProbabilityTheory.expMeasure (-lam y)) := by rfl

/-- Explicit density-weighted `(0, ∞)` integral expression for `kmpBdGen` when `lam < 0`. -/
theorem kmpBdGen_eq_integral_Ioi (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    {lam : EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ∀ y, lam y < 0)
    (f : (Ω_N → ℝ) → ℝ) (eta : Ω_N → ℝ) :
    kmpBdGen N Ω_N lam f eta = (N : ℝ) * ∑ x : Ω_N, ∑ y ∈ kmpExtNeighbors Ω_N N x,
      ∫ r in Set.Ioi 0,
        ((-lam y) * Real.exp (lam y * r)) * (f (kmpSiteReplace x r eta) - f eta) := by
  rw [kmpBdGen_def]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (neg_pos.mpr (hlam y))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  simp only [smul_eq_mul, neg_mul, neg_neg]

/-- Total Markov generator `L_{t, N} = L^{bulk}_{t, N} + L^{bd}_{t, N}` of the KMP process. -/
def kmpGen (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → ℝ) → ℝ) (eta : Ω_N → ℝ) : ℝ :=
  kmpBulkGen N Ω_N f eta + kmpBdGen N Ω_N lam f eta
/-- Definitional expansion of `kmpGen`. -/
theorem kmpGen_def (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (f : (Ω_N → ℝ) → ℝ) (eta : Ω_N → ℝ) :
    kmpGen N Ω_N lam f eta = kmpBulkGen N Ω_N f eta + kmpBdGen N Ω_N lam f eta := by rfl

/-- Product exponential probability measure `μ^λ_N = ∏_{x ∈ Ω_N} expMeasure (-λ)` on `α → ℝ`. -/
def kmpProdMeasure (α : Type*) [Fintype α] (l : ℝ) : Measure (α → ℝ) :=
  Measure.pi fun _ : α ↦ ProbabilityTheory.expMeasure (-l)
/-- Definitional expansion of `kmpProdMeasure`. -/
theorem kmpProdMeasure_def (α : Type*) [Fintype α] (l : ℝ) :
    kmpProdMeasure α l = Measure.pi fun _ : α ↦ ProbabilityTheory.expMeasure (-l) := by rfl

/-- For `l < 0`, `kmpProdMeasure α l` is a probability measure. -/
theorem isProbabilityMeasure_kmpProdMeasure (α : Type*) [Fintype α] {l : ℝ} (hl : l < 0) :
    IsProbabilityMeasure (kmpProdMeasure α l) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  rw [kmpProdMeasure_def]; infer_instance

/-- Marginal expectation identity `∫ F(η_x) dμ^λ_N(η) = ∫ F(u) dm_λ(u)` for `l < 0`. -/
theorem kmpProdMeasure_marginal_integral {α : Type*} [Fintype α] {l : ℝ} (hl : l < 0)
    (x : α) {F : ℝ → ℝ} (hF : AEStronglyMeasurable F (ProbabilityTheory.expMeasure (-l))) :
    ∫ eta, F (eta x) ∂(kmpProdMeasure α l) = ∫ u, F u ∂(ProbabilityTheory.expMeasure (-l)) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  rw [kmpProdMeasure_def]
  exact integral_comp_eval (μ := fun _ : α ↦ ProbabilityTheory.expMeasure (-l)) hF

/-- Mean site energy `∫ η_x dμ^λ_N(η) = -λ⁻¹` for `l < 0`. -/
theorem kmpProdMeasure_mean {α : Type*} [Fintype α] {l : ℝ} (hl : l < 0) (x : α) :
    ∫ eta, eta x ∂(kmpProdMeasure α l) = -l⁻¹ := by
  have h1 := kmpProdMeasure_marginal_integral (α := α) hl x
    (continuous_id.aestronglyMeasurable :
      AEStronglyMeasurable id (ProbabilityTheory.expMeasure (-l)))
  simpa [TauCeti.Probability.integral_id_expMeasure (neg_pos.mpr hl), inv_neg] using h1

private lemma lintegral_Ioi_add_left_shift (u : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ v in Set.Ioi 0, f (u + v) = ∫⁻ t in Set.Ioi u, f t := by
  have h := (measurePreserving_add_left volume u).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft u).measurableEmbedding f (Set.Ioi u)
  rwa [show (fun v : ℝ ↦ u + v) ⁻¹' Set.Ioi u = Set.Ioi 0 by ext; simp] at h

private lemma lintegral_Ioo_scale {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u in Set.Ioo 0 t, f u = ENNReal.ofReal t * ∫⁻ s in Set.Ioo 0 1, f (s * t) := by
  have hmap : volume.map (fun s : ℝ ↦ t * s) = ENNReal.ofReal t⁻¹ • volume := by
    rw [Real.map_volume_mul_left ht.ne', abs_of_pos (inv_pos.mpr ht)]
  have hpre : (fun s : ℝ ↦ t * s) ⁻¹' Set.Ioo 0 t = Set.Ioo 0 1 := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨pos_of_mul_pos_right h1 ht.le, (mul_lt_iff_lt_one_right ht).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨mul_pos ht h1, by nlinarith⟩⟩
  have hcomp : ∫⁻ s in Set.Ioo 0 1, f (s * t) =
      ∫⁻ u in Set.Ioo 0 t, f u ∂(volume.map fun s : ℝ ↦ t * s) := by
    rw [show (fun s : ℝ ↦ f (s * t)) = fun s ↦ f (t * s) from funext fun _ ↦ by rw [mul_comm],
      setLIntegral_map measurableSet_Ioo hf (measurable_const_mul t), hpre]
  rw [hcomp, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_expMeasure_prod_eq {r : ℝ} (hr : 0 < r) {G : ℝ × ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ p : ℝ × ℝ, G p ∂((ProbabilityTheory.expMeasure r).prod (ProbabilityTheory.expMeasure r)) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2 * Real.exp (-(r * (x + y)))) * G (x, y) := by
  let dens : ℝ → ℝ≥0∞ := ProbabilityTheory.exponentialPDF r
  have hdens : Measurable dens :=
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_exponentialPDFReal r)
  have hdp : Measurable (fun p : ℝ × ℝ ↦ dens p.1 * dens p.2) :=
    (hdens.comp measurable_fst).mul (hdens.comp measurable_snd)
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r, prod_withDensity hdens hdens,
    lintegral_withDensity_eq_lintegral_mul _ hdp hG, Measure.prod_restrict,
    setLIntegral_prod _ (hdp.mul hG).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  dsimp [Pi.mul_apply, dens]
  rw [ProbabilityTheory.exponentialPDF_eq, ProbabilityTheory.exponentialPDF_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, ite_eq_left_iff.mpr fun h ↦ absurd hy.le h,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, ← neg_add, ← mul_add]

private lemma lintegral_Ioi_triangle_swap {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi x, Φ x t) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioo 0 t, Φ x t := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h1 : (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi x, Φ x t) =
      ∫⁻ p : ℝ × ℝ, S.indicator (Function.uncurry Φ) p ∂(volume.prod volume) := by
    rw [lintegral_prod _ (hΦ.indicator hS).aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_; by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_; by_cases ht : x < t
      · rw [Set.indicator_of_mem (show (x, t) ∈ S from ⟨hx, ht⟩), Set.indicator_of_mem ht]; rfl
      · rw [Set.indicator_of_notMem (s := S) (fun h ↦ ht h.2), Set.indicator_of_notMem ht]
    · rw [Set.indicator_of_notMem hx]
      exact ((lintegral_eq_zero_iff ((hΦ.indicator hS).comp measurable_prodMk_left)).mpr
        (Eventually.of_forall fun _ ↦ Set.indicator_of_notMem (s := S) (fun h ↦ hx h.1) _)).symm
  have h2 : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioo 0 t, Φ x t) =
      ∫⁻ p : ℝ × ℝ, S.indicator (Function.uncurry Φ) p ∂(volume.prod volume) := by
    rw [lintegral_prod_symm _ (hΦ.indicator hS).aemeasurable,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_; by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ Set.Ioo 0 t
      · rw [Set.indicator_of_mem (show (x, t) ∈ S from hx), Set.indicator_of_mem hx]; rfl
      · rw [Set.indicator_of_notMem (s := S) (fun h ↦ hx h), Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem ht]
      exact ((lintegral_eq_zero_iff ((hΦ.indicator hS).comp measurable_prodMk_right)).mpr
        (Eventually.of_forall fun _ ↦
          Set.indicator_of_notMem (s := S) (fun h ↦ ht (h.1.trans h.2)) _)).symm
  exact h1.trans h2.symm

private lemma lintegral_expMeasure_prod_bond {r : ℝ} (hr : 0 < r) {F : ℝ × ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p : ℝ × ℝ, (∫⁻ s in Set.Ioo (0 : ℝ) 1, F (s * (p.1 + p.2), (1 - s) * (p.1 + p.2)))
        ∂((ProbabilityTheory.expMeasure r).prod (ProbabilityTheory.expMeasure r)) =
      ∫⁻ p : ℝ × ℝ, F p
        ∂((ProbabilityTheory.expMeasure r).prod (ProbabilityTheory.expMeasure r)) := by
  let A : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (r ^ 2 * Real.exp (-(r * t)))
  have hA : Measurable A := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const_mul r).neg))
  let H : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s in Set.Ioo (0 : ℝ) 1, F (s * t, (1 - s) * t)
  have hH : Measurable H := by
    have hmp : Measurable (fun ts : ℝ × ℝ ↦ F (ts.2 * ts.1, (1 - ts.2) * ts.1)) :=
      hF.comp ((measurable_snd.mul measurable_fst).prodMk
        ((measurable_const.sub measurable_snd).mul measurable_fst))
    simpa only [Function.uncurry_def] using
      Measurable.lintegral_prod_right (ν := volume.restrict (Set.Ioo (0 : ℝ) 1)) hmp
  have hLHS : ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), A (x + y) * H (x + y) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (ENNReal.ofReal t * A t) * H t := by
    simp_rw [lintegral_Ioi_add_left_shift (f := fun t ↦ A t * H t)]
    rw [lintegral_Ioi_triangle_swap (Φ := fun _ t ↦ A t * H t) ((hA.mul hH).comp measurable_snd)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm (A t * H t), ← mul_assoc]
  have hRHS : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioi (0 : ℝ), A (u + v) * F (u, v) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (ENNReal.ofReal t * A t) * H t := by
    have hsh (u : ℝ) : (∫⁻ v in Set.Ioi (0 : ℝ), A (u + v) * F (u, v)) =
        ∫⁻ t in Set.Ioi u, A t * F (u, t - u) := by
      simpa [add_sub_cancel_left] using lintegral_Ioi_add_left_shift u (fun t ↦ A t * F (u, t - u))
    simp_rw [hsh]
    rw [lintegral_Ioi_triangle_swap (Φ := fun u t ↦ A t * F (u, t - u))
      ((hA.comp measurable_snd).mul
        (hF.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [lintegral_Ioo_scale ht (fun u ↦ A t * F (u, t - u)) (measurable_const.mul
      (hF.comp (measurable_id.prodMk (measurable_const.sub measurable_id)))),
      lintegral_const_mul (A t) (f := fun s ↦ F (s * t, t - s * t))
        (hF.comp ((measurable_id.mul_const t).prodMk
          (measurable_const.sub (measurable_id.mul_const t)))), ← mul_assoc]
    congr 2; ext s; rw [show t - s * t = (1 - s) * t by ring]
  rw [lintegral_expMeasure_prod_eq hr (G := fun p ↦ H (p.1 + p.2))
      (hH.comp (measurable_fst.add measurable_snd)),
    lintegral_expMeasure_prod_eq hr hF]; exact hLHS.trans hRHS.symm

private lemma integral_expMeasure_prod_bond_bounded {r : ℝ} (hr : 0 < r) {F : ℝ × ℝ → ℝ}
    (hF_meas : Measurable F) {C : ℝ} (hF_bd : ∀ p, |F p| ≤ C) :
    ∫ p : ℝ × ℝ, (∫ s in (0 : ℝ)..1, F (s * (p.1 + p.2), (1 - s) * (p.1 + p.2)))
        ∂((ProbabilityTheory.expMeasure r).prod (ProbabilityTheory.expMeasure r)) =
      ∫ p : ℝ × ℝ, F p
        ∂((ProbabilityTheory.expMeasure r).prod (ProbabilityTheory.expMeasure r)) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  let μ := (ProbabilityTheory.expMeasure r).prod (ProbabilityTheory.expMeasure r)
  let K : ℝ := max C 0; let G : ℝ × ℝ → ℝ := fun p ↦ F p + K
  let φ : ℝ × ℝ → ℝ → ℝ × ℝ := fun p s ↦ (s * (p.1 + p.2), (1 - s) * (p.1 + p.2))
  have hG_m : Measurable G := hF_meas.add measurable_const
  have hG_nn (p) : 0 ≤ G p := by linarith [neg_abs_le (F p), hF_bd p, le_max_left C 0]
  have hG_le (p) : G p ≤ 2 * K := by linarith [le_abs_self (F p), hF_bd p, le_max_left C 0]
  have hsum_m : Measurable (fun ps : (ℝ × ℝ) × ℝ ↦ ps.1.1 + ps.1.2) :=
    (measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
  have hφ_m : Measurable (fun ps : (ℝ × ℝ) × ℝ ↦ φ ps.1 ps.2) :=
    (measurable_snd.mul hsum_m).prodMk ((measurable_const.sub measurable_snd).mul hsum_m)
  have hφ_s (p) : Measurable (φ p) := hφ_m.comp measurable_prodMk_left
  have havg_m (H : ℝ × ℝ → ℝ) (hH : Measurable H) :
      Measurable (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, H (φ p s)) := by
    rw [show (fun p ↦ ∫ s in (0 : ℝ)..1, H (φ p s)) = fun p ↦ ∫ s in Set.Ioc (0 : ℝ) 1, H (φ p s)
      from funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
    exact (hH.comp hφ_m).stronglyMeasurable.integral_prod_right' |>.measurable
  have hG_eq : ∫ p, (∫ s in (0 : ℝ)..1, G (φ p s)) ∂μ = ∫ p, G p ∂μ := by
    have hinner (p) : ENNReal.ofReal (∫ s in (0 : ℝ)..1, G (φ p s)) =
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (G (φ p s)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hG_nn _)
          (hG_m.comp (hφ_s p)).aestronglyMeasurable, ENNReal.ofReal_toReal]
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * K))
        ((lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (hG_le _)).trans_eq ?_)
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
          hG_nn _) (havg_m G hG_m).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG_nn) hG_m.aestronglyMeasurable]
    simp_rw [hinner]
    exact congrArg ENNReal.toReal (lintegral_expMeasure_prod_bond hr
      (ENNReal.measurable_ofReal.comp hG_m))
  have hF_int : Integrable F μ :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C (Eventually.of_forall hF_bd)
  have havgF_int : Integrable (fun p ↦ ∫ s in (0 : ℝ)..1, F (φ p s)) μ :=
    Integrable.of_bound (havg_m F hF_meas).aestronglyMeasurable K (Eventually.of_forall fun p ↦ by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := K) (f := fun s ↦ F (φ p s)) fun _ _ ↦ (hF_bd _).trans (le_max_left _ _))
  have hsplit (p) : (∫ s in (0 : ℝ)..1, G (φ p s)) = (∫ s in (0 : ℝ)..1, F (φ p s)) + K := by
    have hvi : IntervalIntegrable (fun s ↦ F (φ p s)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (Integrable.of_bound (hF_meas.comp (hφ_s p)).aestronglyMeasurable C
          (Eventually.of_forall fun _ ↦ hF_bd _))
    rw [intervalIntegral.integral_add hvi intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, one_smul]
  simp_rw [hsplit] at hG_eq
  rw [integral_add havgF_int (integrable_const K),
    integral_add hF_int (integrable_const K)] at hG_eq; linarith

private lemma kmp_bond_avg_measurable {α : Type*} [DecidableEq α] {x y : α}
    (hxy : x ≠ y) {g : (α → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (fun eta : α → ℝ ↦ ∫ r in (0 : ℝ)..1, g (kmpBondRedistrib x y r eta)) := by
  have hm : Measurable (fun q : (α → ℝ) × ℝ ↦ g (kmpBondRedistrib x y q.2 q.1)) := by
    refine hg.comp (measurable_pi_iff.mpr fun z ↦ ?_)
    rw [show (fun q : (α → ℝ) × ℝ ↦ kmpBondRedistrib x y q.2 q.1 z) = fun q ↦
      if z = y then (1 - q.2) * (q.1 x + q.1 y)
      else if z = x then q.2 * (q.1 x + q.1 y) else q.1 z from
      funext fun q ↦ kmpBondRedistrib_apply_of_ne hxy q.2 q.1 z]
    have hs : Measurable (fun q : (α → ℝ) × ℝ ↦ q.1 x + q.1 y) :=
      ((measurable_pi_apply x).comp measurable_fst).add
        ((measurable_pi_apply y).comp measurable_fst)
    split_ifs <;> [exact (measurable_const.sub measurable_snd).mul hs;
      exact measurable_snd.mul hs; exact (measurable_pi_apply z).comp measurable_fst]
  rw [show (fun eta : α → ℝ ↦ ∫ r in (0 : ℝ)..1, g (kmpBondRedistrib x y r eta)) =
    fun eta ↦ ∫ r in Set.Ioc (0 : ℝ) 1, g (kmpBondRedistrib x y r eta) from
      funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
  exact hm.stronglyMeasurable.integral_prod_right' |>.measurable
private lemma kmp_bond_avg_bound {α : Type*} [DecidableEq α] (x y : α) {v : (α → ℝ) → ℝ} {Cv : ℝ}
    (hv_bd : ∀ eta, |v eta| ≤ Cv) (eta : α → ℝ) :
    |∫ r in (0 : ℝ)..1, v (kmpBondRedistrib x y r eta)| ≤ max Cv 0 := by
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 1) (C := max Cv 0) (f := fun r ↦ v (kmpBondRedistrib x y r eta))
    fun _ _ ↦ (hv_bd _).trans (le_max_left _ _)
private lemma kmp_bond_sub_integral {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    {v : (α → ℝ) → ℝ} (hv_meas : Measurable v) {Cv : ℝ} (hv_bd : ∀ eta, |v eta| ≤ Cv)
    (eta : α → ℝ) :
    (∫ r in (0 : ℝ)..1, (v (kmpBondRedistrib x y r eta) - v eta)) =
      (∫ r in (0 : ℝ)..1, v (kmpBondRedistrib x y r eta)) - v eta := by
  have hm : Measurable (fun r : ℝ ↦ kmpBondRedistrib x y r eta) := measurable_pi_iff.mpr fun z ↦ by
    rw [show (fun r : ℝ ↦ kmpBondRedistrib x y r eta z) = fun r ↦
      if z = y then (1 - r) * (eta x + eta y) else if z = x then r * (eta x + eta y) else eta z
      from funext fun r ↦ kmpBondRedistrib_apply_of_ne hxy r eta z]
    split_ifs <;> [exact (measurable_const.sub measurable_id).mul measurable_const;
      exact measurable_id.mul measurable_const; exact measurable_const]
  have hvi : IntervalIntegrable (fun r ↦ v (kmpBondRedistrib x y r eta)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (Integrable.of_bound (hv_meas.comp hm).aestronglyMeasurable Cv
        (Eventually.of_forall fun _ ↦ hv_bd _))
  rw [intervalIntegral.integral_sub hvi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, one_smul]
private lemma kmp_mul_bound {α : Type*} {u v : (α → ℝ) → ℝ} {Cu Cv : ℝ}
    (hu : ∀ eta, |u eta| ≤ Cu) (hv : ∀ eta, |v eta| ≤ Cv) (eta : α → ℝ) :
    |u eta * v eta| ≤ max Cu 0 * max Cv 0 := by
  rw [abs_mul]; exact mul_le_mul ((hu eta).trans (le_max_left _ _))
    ((hv eta).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
private lemma kmp_integrable_mul {α : Type*} [Fintype α] {l : ℝ} (hl : l < 0) {u v : (α → ℝ) → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v) {Cu Cv : ℝ} (hu_b : ∀ eta, |u eta| ≤ Cu)
    (hv_b : ∀ eta, |v eta| ≤ Cv) :
    Integrable (fun eta ↦ u eta * v eta) (kmpProdMeasure α l) := by
  have := isProbabilityMeasure_kmpProdMeasure α hl
  exact Integrable.of_bound (hu_m.mul hv_m).aestronglyMeasurable (max Cu 0 * max Cv 0)
    (Eventually.of_forall fun eta ↦ kmp_mul_bound hu_b hv_b eta)

/-- Single-bond invariance under `kmpProdMeasure α l` for bounded measurable observables when
`l < 0` and `x ≠ y`. -/
theorem kmp_bond_integral_eq {α : Type*} [Fintype α] [DecidableEq α] {l : ℝ} (hl : l < 0)
    {x y : α} (hxy : x ≠ y) {g : (α → ℝ) → ℝ} (hg_meas : Measurable g) {C : ℝ}
    (hg_bd : ∀ eta, |g eta| ≤ C) :
    ∫ eta, (∫ r in (0 : ℝ)..1, g (kmpBondRedistrib x y r eta)) ∂(kmpProdMeasure α l) =
      ∫ eta, g eta ∂(kmpProdMeasure α l) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  have := isProbabilityMeasure_kmpProdMeasure α hl
  have hg_int : Integrable g (kmpProdMeasure α l) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (Eventually.of_forall hg_bd)
  have havg_int : Integrable
      (fun eta ↦ ∫ r in (0 : ℝ)..1, g (kmpBondRedistrib x y r eta)) (kmpProdMeasure α l) :=
    Integrable.of_bound (kmp_bond_avg_measurable hxy hg_meas).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun eta ↦ kmp_bond_avg_bound x y hg_bd eta)
  rw [kmpProdMeasure_def, TauCeti.integral_pi_eq_integral_integral_update _ hxy havg_int,
    TauCeti.integral_pi_eq_integral_integral_update _ hxy hg_int]
  refine integral_congr_ae (Eventually.of_forall fun eta ↦ ?_)
  let F : ℝ × ℝ → ℝ := fun p ↦ g (Function.update (Function.update eta x p.1) y p.2)
  have hF_meas : Measurable F := hg_meas.comp (measurable_pi_iff.mpr fun z ↦ by
    rw [show (fun p : ℝ × ℝ ↦ Function.update (Function.update eta x p.1) y p.2 z) = fun p ↦
      if z = y then p.2 else if z = x then p.1 else eta z from
      funext fun _ ↦ by rw [Function.update_apply, Function.update_apply]]
    split_ifs <;> [exact measurable_snd; exact measurable_fst; exact measurable_const])
  have hcongr (p : ℝ × ℝ) (s : ℝ) :
      g (kmpBondRedistrib x y s (Function.update (Function.update eta x p.1) y p.2)) =
        F (s * (p.1 + p.2), (1 - s) * (p.1 + p.2)) := by
    dsimp only [F]; congr 1; ext z
    rw [kmpBondRedistrib_apply_of_ne hxy, Function.update_apply, Function.update_apply,
      Function.update_apply, Function.update_apply, Function.update_apply, Function.update_apply]
    by_cases hzy : z = y
    · subst hzy; simp [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    · by_cases hzx : z = x
      · subst hzx; simp [hzy]
      · simp [hzy, hzx]
  dsimp only; simp_rw [hcongr]
  exact integral_expMeasure_prod_bond_bounded (neg_pos.mpr hl) hF_meas fun _ ↦ hg_bd _

/-- Reversibility (`L²(μ^λ_N)` symmetry) of each bond operator for bounded measurable `f, g` when
`l < 0` and `x ≠ y`. -/
theorem kmp_bond_symmetric {α : Type*} [Fintype α] [DecidableEq α] {l : ℝ} (hl : l < 0)
    {x y : α} (hxy : x ≠ y) {f g : (α → ℝ) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {Cf Cg : ℝ} (hf_bd : ∀ eta, |f eta| ≤ Cf) (hg_bd : ∀ eta, |g eta| ≤ Cg) :
    ∫ eta, f eta * (∫ r in (0 : ℝ)..1, (g (kmpBondRedistrib x y r eta) - g eta))
        ∂(kmpProdMeasure α l) =
      ∫ eta, g eta * (∫ r in (0 : ℝ)..1, (f (kmpBondRedistrib x y r eta) - f eta))
        ∂(kmpProdMeasure α l) := by
  have hidem (r s : ℝ) (eta : α → ℝ) :
      kmpBondRedistrib x y r (kmpBondRedistrib x y s eta) = kmpBondRedistrib x y r eta := by
    ext z; simp only [kmpBondRedistrib_apply_of_ne hxy]
    have hs : s * (eta x + eta y) + (1 - s) * (eta x + eta y) = eta x + eta y := by ring
    by_cases hzy : z = y
    · subst hzy; simp [ite_eq_right_iff.mpr fun h ↦ absurd h hxy, hs]
    · by_cases hzx : z = x
      · subst hzx; simp [hzy, hs]
      · simp [hzy, hzx]
  have hinv (u v : (α → ℝ) → ℝ) (hu_m : Measurable u) (hv_m : Measurable v) {Cu Cv : ℝ}
      (hu_b : ∀ eta, |u eta| ≤ Cu) (hv_b : ∀ eta, |v eta| ≤ Cv) :
      ∫ eta, u eta * (∫ r in (0 : ℝ)..1, v (kmpBondRedistrib x y r eta)) ∂(kmpProdMeasure α l) =
        ∫ eta, (∫ r in (0 : ℝ)..1, u (kmpBondRedistrib x y r eta)) *
            (∫ r in (0 : ℝ)..1, v (kmpBondRedistrib x y r eta)) ∂(kmpProdMeasure α l) := by
    rw [← kmp_bond_integral_eq hl hxy
      (g := fun eta ↦ u eta * ∫ r in (0 : ℝ)..1, v (kmpBondRedistrib x y r eta))
      (hu_m.mul (kmp_bond_avg_measurable hxy hv_m))
      (fun eta ↦ kmp_mul_bound hu_b (kmp_bond_avg_bound x y hv_b) eta)]
    refine integral_congr_ae (Eventually.of_forall fun eta ↦ ?_)
    have hc (r : ℝ) : (∫ s in (0 : ℝ)..1, v (kmpBondRedistrib x y s (kmpBondRedistrib x y r eta))) =
        ∫ s in (0 : ℝ)..1, v (kmpBondRedistrib x y s eta) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [hidem s r eta]
    simp_rw [hc, intervalIntegral.integral_mul_const]
  simp_rw [kmp_bond_sub_integral hxy hg_meas hg_bd, kmp_bond_sub_integral hxy hf_meas hf_bd,
    mul_sub]
  rw [integral_sub (kmp_integrable_mul hl hf_meas (kmp_bond_avg_measurable hxy hg_meas) hf_bd
        (kmp_bond_avg_bound x y hg_bd)) (kmp_integrable_mul hl hf_meas hg_meas hf_bd hg_bd),
    integral_sub (kmp_integrable_mul hl hg_meas (kmp_bond_avg_measurable hxy hf_meas) hg_bd
        (kmp_bond_avg_bound x y hf_bd)) (kmp_integrable_mul hl hg_meas hf_meas hg_bd hf_bd),
    hinv f g hf_meas hg_meas hf_bd hg_bd, hinv g f hg_meas hf_meas hg_bd hf_bd]
  congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Single-site boundary replacement invariance under `kmpProdMeasure α l` for bounded measurable
observables when `l < 0`. -/
theorem kmp_site_integral_eq {α : Type*} [Fintype α] [DecidableEq α] {l : ℝ} (hl : l < 0)
    (x : α) {g : (α → ℝ) → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bd : ∀ eta, |g eta| ≤ C) :
    ∫ eta, (∫ r, g (kmpSiteReplace x r eta) ∂(ProbabilityTheory.expMeasure (-l)))
        ∂(kmpProdMeasure α l) = ∫ eta, g eta ∂(kmpProdMeasure α l) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  have := isProbabilityMeasure_kmpProdMeasure α hl
  have hg_int : Integrable g (kmpProdMeasure α l) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (Eventually.of_forall hg_bd)
  rw [kmpProdMeasure_def]; simp_rw [kmpSiteReplace_def]
  exact TauCeti.integral_integral_update_pi (fun _ : α ↦ ProbabilityTheory.expMeasure (-l)) x hg_int

private lemma kmp_site_avg_measurable {α : Type*} [DecidableEq α] (x : α) {g : (α → ℝ) → ℝ}
    (hg : Measurable g) (mu : Measure ℝ) [SFinite mu] :
    Measurable (fun eta : α → ℝ ↦ ∫ r, g (kmpSiteReplace x r eta) ∂mu) := by
  have hm : Measurable (fun q : (α → ℝ) × ℝ ↦ g (kmpSiteReplace x q.2 q.1)) :=
    hg.comp (measurable_pi_iff.mpr fun z ↦ by
      rw [show (fun q : (α → ℝ) × ℝ ↦ kmpSiteReplace x q.2 q.1 z) = fun q ↦
        if z = x then q.2 else q.1 z from funext fun q ↦ kmpSiteReplace_apply x q.2 q.1 z]
      split_ifs <;> [exact measurable_snd; exact (measurable_pi_apply z).comp measurable_fst])
  exact hm.stronglyMeasurable.integral_prod_right' |>.measurable
private lemma kmp_site_avg_bound {α : Type*} [DecidableEq α] {l : ℝ} (hl : l < 0) (x : α)
    {v : (α → ℝ) → ℝ} {Cv : ℝ} (hv_bd : ∀ eta, |v eta| ≤ Cv) (eta : α → ℝ) :
    |∫ r, v (kmpSiteReplace x r eta) ∂(ProbabilityTheory.expMeasure (-l))| ≤ max Cv 0 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const
    (μ := ProbabilityTheory.expMeasure (-l)) (f := fun r ↦ v (kmpSiteReplace x r eta))
    (C := max Cv 0) (Eventually.of_forall fun _ ↦ (hv_bd _).trans (le_max_left _ _))
private lemma kmp_site_sub_integral {α : Type*} [DecidableEq α] {l : ℝ} (hl : l < 0) (x : α)
    {v : (α → ℝ) → ℝ} (hv_meas : Measurable v) {Cv : ℝ} (hv_bd : ∀ eta, |v eta| ≤ Cv)
    (eta : α → ℝ) :
    (∫ r, (v (kmpSiteReplace x r eta) - v eta) ∂(ProbabilityTheory.expMeasure (-l))) =
      (∫ r, v (kmpSiteReplace x r eta) ∂(ProbabilityTheory.expMeasure (-l))) - v eta := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  have hm : Measurable (fun r : ℝ ↦ kmpSiteReplace x r eta) := measurable_pi_iff.mpr fun z ↦ by
    simp only [kmpSiteReplace_apply]; split_ifs <;> [exact measurable_id; exact measurable_const]
  have hvi : Integrable (fun r ↦ v (kmpSiteReplace x r eta)) (ProbabilityTheory.expMeasure (-l)) :=
    Integrable.of_bound (hv_meas.comp hm).aestronglyMeasurable Cv
      (Eventually.of_forall fun _ ↦ hv_bd _)
  rw [integral_sub hvi (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Reversibility (`L²(μ^λ_N)` symmetry) of each single-site boundary jump operator when `l < 0`. -/
theorem kmp_site_symmetric {α : Type*} [Fintype α] [DecidableEq α] {l : ℝ} (hl : l < 0)
    (x : α) {f g : (α → ℝ) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {Cf Cg : ℝ} (hf_bd : ∀ eta, |f eta| ≤ Cf) (hg_bd : ∀ eta, |g eta| ≤ Cg) :
    ∫ eta, f eta *
          (∫ r, (g (kmpSiteReplace x r eta) - g eta) ∂(ProbabilityTheory.expMeasure (-l)))
        ∂(kmpProdMeasure α l) =
      ∫ eta, g eta *
          (∫ r, (f (kmpSiteReplace x r eta) - f eta) ∂(ProbabilityTheory.expMeasure (-l)))
        ∂(kmpProdMeasure α l) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  have hinv (u v : (α → ℝ) → ℝ) (hu_m : Measurable u) (hv_m : Measurable v) {Cu Cv : ℝ}
      (hu_b : ∀ eta, |u eta| ≤ Cu) (hv_b : ∀ eta, |v eta| ≤ Cv) :
      ∫ eta, u eta * (∫ r, v (kmpSiteReplace x r eta) ∂(ProbabilityTheory.expMeasure (-l)))
          ∂(kmpProdMeasure α l) =
        ∫ eta, (∫ r, u (kmpSiteReplace x r eta) ∂(ProbabilityTheory.expMeasure (-l))) *
            (∫ r, v (kmpSiteReplace x r eta) ∂(ProbabilityTheory.expMeasure (-l)))
          ∂(kmpProdMeasure α l) := by
    rw [← kmp_site_integral_eq hl x
      (g := fun eta ↦ u eta * ∫ r, v (kmpSiteReplace x r eta) ∂(ProbabilityTheory.expMeasure (-l)))
      (hu_m.mul (kmp_site_avg_measurable x hv_m _))
      (fun eta ↦ kmp_mul_bound hu_b (kmp_site_avg_bound hl x hv_b) eta)]
    refine integral_congr_ae (Eventually.of_forall fun eta ↦ ?_)
    have hc (r : ℝ) : (∫ s, v (kmpSiteReplace x s (kmpSiteReplace x r eta))
          ∂(ProbabilityTheory.expMeasure (-l))) =
        ∫ s, v (kmpSiteReplace x s eta) ∂(ProbabilityTheory.expMeasure (-l)) :=
      integral_congr_ae (Eventually.of_forall fun s ↦ by
        dsimp only; congr 1; ext z; simp only [kmpSiteReplace_apply]; split_ifs <;> rfl)
    simp_rw [hc, integral_mul_const]
  simp_rw [kmp_site_sub_integral hl x hg_meas hg_bd, kmp_site_sub_integral hl x hf_meas hf_bd,
    mul_sub]
  rw [integral_sub (kmp_integrable_mul hl hf_meas (kmp_site_avg_measurable x hg_meas _) hf_bd
        (kmp_site_avg_bound hl x hg_bd)) (kmp_integrable_mul hl hf_meas hg_meas hf_bd hg_bd),
    integral_sub (kmp_integrable_mul hl hg_meas (kmp_site_avg_measurable x hf_meas _) hg_bd
        (kmp_site_avg_bound hl x hf_bd)) (kmp_integrable_mul hl hg_meas hf_meas hg_bd hf_bd),
    hinv f g hf_meas hg_meas hf_bd hg_bd, hinv g f hg_meas hf_meas hg_bd hf_bd]
  congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma integral_double_finsetSum_eq {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (t : ι → Finset κ) {F G : ι → κ → α → ℝ}
    (hF : ∀ i ∈ s, ∀ j ∈ t i, Integrable (F i j) μ)
    (hG : ∀ i ∈ s, ∀ j ∈ t i, Integrable (G i j) μ)
    (heq : ∀ i ∈ s, ∀ j ∈ t i, ∫ a, F i j a ∂μ = ∫ a, G i j a ∂μ) :
    ∫ a, ∑ i ∈ s, ∑ j ∈ t i, F i j a ∂μ = ∫ a, ∑ i ∈ s, ∑ j ∈ t i, G i j a ∂μ := by
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum (t i) (hF i hi),
    integral_finsetSum s fun i hi ↦ integrable_finsetSum (t i) (hG i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [integral_finsetSum (t i) (hF i hi), integral_finsetSum (t i) (hG i hi)]
    exact Finset.sum_congr rfl fun j hj ↦ heq i hi j hj

/-- Reversibility (`L²(μ^λ_N)` symmetry) of the full KMP generator `kmpGen N Ω_N (fun _ ↦ l)`
at constant chemical potential `l < 0` for bounded measurable observables. -/
theorem kmpGen_symmetric (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) {l : ℝ} (hl : l < 0)
    {f g : (Ω_N → ℝ) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {Cf Cg : ℝ} (hf_bd : ∀ eta, |f eta| ≤ Cf) (hg_bd : ∀ eta, |g eta| ≤ Cg) :
    ∫ eta, f eta * kmpGen N Ω_N (fun _ ↦ l) g eta ∂(kmpProdMeasure Ω_N l) =
      ∫ eta, g eta * kmpGen N Ω_N (fun _ ↦ l) f eta ∂(kmpProdMeasure Ω_N l) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [kmpGen_def, kmpBulkGen_def, kmpBdGen_def]
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (neg_pos.mpr hl)
  have hne_of_norm {x y : Ω_N} (h : ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ)) :
      x ≠ y := by
    rintro rfl; simp only [sub_self, norm_zero, one_div] at h; exact absurd h.symm (by positivity)
  have hbond_int (u v : (Ω_N → ℝ) → ℝ) (hu_m : Measurable u) (hv_m : Measurable v)
      {Cu Cv : ℝ} (hu_b : ∀ eta, |u eta| ≤ Cu) (hv_b : ∀ eta, |v eta| ≤ Cv) (x y : Ω_N) :
      Integrable (fun eta ↦ u eta *
          if ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ) then
            ∫ r in (0 : ℝ)..1, (v (kmpBondRedistrib x y r eta) - v eta) else 0)
        (kmpProdMeasure Ω_N l) := by
    by_cases hxy : ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ)
    · have hne := hne_of_norm hxy
      exact ((kmp_integrable_mul hl hu_m (kmp_bond_avg_measurable hne hv_m) hu_b
          (kmp_bond_avg_bound x y hv_b)).sub (kmp_integrable_mul hl hu_m hv_m hu_b hv_b)).congr
        (Eventually.of_forall fun eta ↦ by
          dsimp only [Pi.sub_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h, kmp_bond_sub_integral hne hv_m hv_b,
            mul_sub])
    · exact (integrable_zero _ _ _).congr (Eventually.of_forall fun eta ↦ by
        dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy, mul_zero]; rfl)
  have hsite_int (u v : (Ω_N → ℝ) → ℝ) (hu_m : Measurable u) (hv_m : Measurable v)
      {Cu Cv : ℝ} (hu_b : ∀ eta, |u eta| ≤ Cu) (hv_b : ∀ eta, |v eta| ≤ Cv) (x : Ω_N) :
      Integrable (fun eta ↦ u eta *
          ∫ r, (v (kmpSiteReplace x r eta) - v eta) ∂(ProbabilityTheory.expMeasure (-l)))
        (kmpProdMeasure Ω_N l) :=
    ((kmp_integrable_mul hl hu_m (kmp_site_avg_measurable x hv_m _) hu_b
        (kmp_site_avg_bound hl x hv_b)).sub (kmp_integrable_mul hl hu_m hv_m hu_b hv_b)).congr
      (Eventually.of_forall fun eta ↦ by
        dsimp only [Pi.sub_apply]; rw [kmp_site_sub_integral hl x hv_m hv_b, mul_sub])
  have hbulk_sym : ∫ eta, f eta * kmpBulkGen N Ω_N g eta ∂(kmpProdMeasure Ω_N l) =
      ∫ eta, g eta * kmpBulkGen N Ω_N f eta ∂(kmpProdMeasure Ω_N l) := by
    simp only [kmpBulkGen_def, mul_left_comm _ ((1 / 2 : ℝ) * (N : ℝ) ^ 2), integral_const_mul]
    congr 1; simp_rw [Finset.mul_sum]
    refine integral_double_finsetSum_eq Finset.univ (fun _ ↦ Finset.univ)
      (fun x _ y _ ↦ hbond_int f g hf_meas hg_meas hf_bd hg_bd x y)
      (fun x _ y _ ↦ hbond_int g f hg_meas hf_meas hg_bd hf_bd x y) fun x _ y _ ↦ ?_
    by_cases hnorm : ‖(y : EuclideanSpace ℝ (Fin d)) - x‖ = 1 / (N : ℝ)
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hnorm h]
      exact kmp_bond_symmetric hl (hne_of_norm hnorm) hf_meas hg_meas hf_bd hg_bd
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnorm]; simp
  have hbd_sym : ∫ eta, f eta * kmpBdGen N Ω_N (fun _ ↦ l) g eta ∂(kmpProdMeasure Ω_N l) =
      ∫ eta, g eta * kmpBdGen N Ω_N (fun _ ↦ l) f eta ∂(kmpProdMeasure Ω_N l) := by
    simp only [kmpBdGen_def, mul_left_comm _ (N : ℝ), integral_const_mul]
    congr 1; simp_rw [Finset.mul_sum]
    exact integral_double_finsetSum_eq Finset.univ (fun x : Ω_N ↦ kmpExtNeighbors Ω_N N x)
      (fun x _ _ _ ↦ hsite_int f g hf_meas hg_meas hf_bd hg_bd x)
      (fun x _ _ _ ↦ hsite_int g f hg_meas hf_meas hg_bd hf_bd x)
      fun x _ _ _ ↦ kmp_site_symmetric hl x hf_meas hg_meas hf_bd hg_bd
  have hgen_int (u v : (Ω_N → ℝ) → ℝ) (hu_m : Measurable u) (hv_m : Measurable v)
      {Cu Cv : ℝ} (hu_b : ∀ eta, |u eta| ≤ Cu) (hv_b : ∀ eta, |v eta| ≤ Cv) :
      Integrable (fun eta ↦ u eta * kmpBulkGen N Ω_N v eta) (kmpProdMeasure Ω_N l) ∧
      Integrable (fun eta ↦ u eta * kmpBdGen N Ω_N (fun _ ↦ l) v eta) (kmpProdMeasure Ω_N l) :=
    ⟨by simp only [kmpBulkGen_def, mul_left_comm _ ((1 / 2 : ℝ) * (N : ℝ) ^ 2)]
        refine Integrable.const_mul ?_ _; simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
          hbond_int u v hu_m hv_m hu_b hv_b x y,
     by simp only [kmpBdGen_def, mul_left_comm _ (N : ℝ)]
        refine Integrable.const_mul ?_ _; simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun _ _ ↦
          hsite_int u v hu_m hv_m hu_b hv_b x⟩
  have hfg := hgen_int f g hf_meas hg_meas hf_bd hg_bd
  have hgf := hgen_int g f hg_meas hf_meas hg_bd hf_bd
  simp only [kmpGen_def, mul_add]
  rw [integral_add hfg.1 hfg.2, integral_add hgf.1 hgf.2, hbulk_sym, hbd_sym]

/-- Stationarity (`∫ L_{l, N} f dμ^λ_N = 0`) of `kmpProdMeasure Ω_N l` for the KMP generator at
constant chemical potential `l < 0`. -/
theorem kmpGen_stationary (N : ℕ) (Ω_N : Finset (EuclideanSpace ℝ (Fin d))) {l : ℝ} (hl : l < 0)
    {f : (Ω_N → ℝ) → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bd : ∀ eta, |f eta| ≤ C) :
    ∫ eta, kmpGen N Ω_N (fun _ ↦ l) f eta ∂(kmpProdMeasure Ω_N l) = 0 := by
  have hsym := kmpGen_symmetric N Ω_N hl measurable_const hf_meas
    (fun _ ↦ by norm_num) hf_bd (Cf := 1) (f := fun _ ↦ 1) (g := f)
  have hzero : kmpGen N Ω_N (fun _ ↦ l) (fun _ ↦ 1) = 0 := by
    ext; simp [kmpGen_def, kmpBulkGen_def, kmpBdGen_def]
  simpa [one_mul, hzero] using hsym

end MicroscopicKMP

end Papers.arxiv_2112_01091

end
