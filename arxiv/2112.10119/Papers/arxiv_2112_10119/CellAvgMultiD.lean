module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Amat, David Levin, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Explicit multivariate approximations from cell-average
   data", arXiv:2112.10119v1, https://arxiv.org/abs/2112.10119v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10119.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2112_10119.CellAvgPoint1D

/-!
# Multivariate Cell-Average Factorization and Polynomial Exactness

Formalizes the tensor-product structure and polynomial exactness from Section 2.2 ($k$D case)
and Appendix A (2D case) of Amat–Levin–Ruiz-Alvarez–Yáñez (`arXiv:2112.10119`):
iterated 1D coordinate factorization of `multiCellAverage` and `multiCellAvgApprox`
(Eq. (63)–Eq. (66)) and exact reproduction of multivariate
tensor-product polynomials $\Pi_k^{(2\mathbf{m}+\mathbf{1})}$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_10119.axisCellAvgOp`: 1D cell-average reconstruction along coordinate `l`.
* `Papers.arxiv_2112_10119.cellBox`, `Papers.arxiv_2112_10119.stencilBox`:
  canonical cell and stencil neighborhood boxes in `Fin k → ℝ`.
* `Papers.arxiv_2112_10119.multiCellAverage_succ_outer`,
  `Papers.arxiv_2112_10119.multiCellAverage_succ_inner`:
  Fubini coordinate factorizations of `multiCellAverage`.
* `Papers.arxiv_2112_10119.multiCellAvgApprox_succ_outer`,
  `Papers.arxiv_2112_10119.multiCellAvgApprox_succ_inner`:
  tensor-product factorizations of `multiCellAvgApprox`.
* `Papers.arxiv_2112_10119.multiCellAvgApprox_poly_eq`,
  `Papers.arxiv_2112_10119.cellAvgApprox2D_poly_eq`:
  exactness on tensor-product polynomials $\Pi_k^{(2\mathbf{m}+\mathbf{1})}$.

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`):
Section 2.2 (lines 374–397, Equation (28) and Corollary 2.7) and
Appendix A (lines 860–1002, Corollary A.1).
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory MvPolynomial
open scoped Topology

/-! ### 1. Coordinate Slice Operator and Box Geometry -/

/-- Apply 1D order-`m` cell-average reconstruction along coordinate `l` of `g`. -/
noncomputable def axisCellAvgOp {k : ℕ} (l : Fin k) (h : ℝ) (m : ℕ)
    (g : (Fin k → ℝ) → ℝ) (s : Fin k → ℝ) : ℝ :=
  cellAvgApprox (fun t ↦ g (Function.update s l t)) h m (s l)

theorem axisCellAvgOp_def {k : ℕ} (l : Fin k) (h : ℝ) (m : ℕ) (g : (Fin k → ℝ) → ℝ) :
    axisCellAvgOp l h m g =
      fun s ↦ cellAvgApprox (fun t ↦ g (Function.update s l t)) h m (s l) := by
  unfold axisCellAvgOp; rfl

@[simp, grind =] theorem axisCellAvgOp_apply {k : ℕ} (l : Fin k) (h : ℝ) (m : ℕ)
    (g : (Fin k → ℝ) → ℝ) (s : Fin k → ℝ) :
    axisCellAvgOp l h m g s = cellAvgApprox (fun t ↦ g (Function.update s l t)) h m (s l) := by
  unfold axisCellAvgOp; rfl

/-- Unit cell box centered at `s` with side lengths `h`. -/
noncomputable def cellBox {k : ℕ} (s h : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun l ↦ Set.Icc (s l - h l / 2) (s l + h l / 2)

theorem cellBox_def {k : ℕ} (s h : Fin k → ℝ) :
    cellBox s h = Set.pi Set.univ fun l ↦ Set.Icc (s l - h l / 2) (s l + h l / 2) := by
  unfold cellBox; rfl

@[simp, grind =] theorem mem_cellBox {k : ℕ} (s h x : Fin k → ℝ) :
    x ∈ cellBox s h ↔ ∀ l, x l ∈ Set.Icc (s l - h l / 2) (s l + h l / 2) := by
  simp only [cellBox_def, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Full stencil neighborhood box `[s l - (m l + 1/2) h l, s l + (m l + 1/2) h l]` in `ℝ^k`. -/
noncomputable def stencilBox {k : ℕ} (s h : Fin k → ℝ) (m : Fin k → ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun l ↦
    Set.Icc (s l - ((m l : ℝ) + 1 / 2) * h l) (s l + ((m l : ℝ) + 1 / 2) * h l)

theorem stencilBox_def {k : ℕ} (s h : Fin k → ℝ) (m : Fin k → ℕ) :
    stencilBox s h m = Set.pi Set.univ fun l ↦
      Set.Icc (s l - ((m l : ℝ) + 1 / 2) * h l) (s l + ((m l : ℝ) + 1 / 2) * h l) := by
  unfold stencilBox; rfl

@[simp, grind =] theorem mem_stencilBox {k : ℕ} (s h : Fin k → ℝ) (m : Fin k → ℕ)
    (x : Fin k → ℝ) :
    x ∈ stencilBox s h m ↔
      ∀ l, x l ∈ Set.Icc (s l - ((m l : ℝ) + 1 / 2) * h l)
        (s l + ((m l : ℝ) + 1 / 2) * h l) := by
  simp only [stencilBox_def, Set.mem_pi, Set.mem_univ, forall_true_left]

theorem isCompact_cellBox {k : ℕ} (s h : Fin k → ℝ) : IsCompact (cellBox s h) := by
  rw [cellBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem isCompact_stencilBox {k : ℕ} (s h : Fin k → ℝ) (m : Fin k → ℕ) :
    IsCompact (stencilBox s h m) := by
  rw [stencilBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem uniqueDiffOn_stencilBox {k : ℕ} {s h : Fin k → ℝ} (hh : ∀ l, 0 < h l)
    (m : Fin k → ℕ) : UniqueDiffOn ℝ (stencilBox s h m) := by
  rw [stencilBox_def]; exact UniqueDiffOn.univ_pi fun l ↦ uniqueDiffOn_Icc (by nlinarith [hh l])

theorem self_mem_stencilBox {k : ℕ} (s : Fin k → ℝ) {h : Fin k → ℝ} (hh : ∀ l, 0 < h l)
    (m : Fin k → ℕ) : s ∈ stencilBox s h m :=
  (mem_stencilBox s h m s).mpr fun l ↦ ⟨by nlinarith [hh l], by nlinarith [hh l]⟩

theorem shifted_cellBox_subset_stencilBox {k : ℕ} {s h : Fin k → ℝ} (hh : ∀ l, 0 ≤ h l)
    {m : Fin k → ℕ} {j : Fin k → ℤ} (hj : ∀ l, -(m l : ℤ) ≤ j l ∧ j l ≤ m l) :
    cellBox (fun l ↦ s l + (j l : ℝ) * h l) h ⊆ stencilBox s h m := by
  intro x hx
  rw [mem_cellBox] at hx
  rw [mem_stencilBox]
  intro l
  have hjl : -((m l : ℝ)) ≤ (j l : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using Int.cast_le (R := ℝ).mpr (hj l).1
  have hju : (j l : ℝ) ≤ (m l : ℝ) := by
    simpa only [Int.cast_natCast] using Int.cast_le (R := ℝ).mpr (hj l).2
  have hxl := hx l
  exact ⟨by nlinarith [hh l, hxl.1], by nlinarith [hh l, hxl.2]⟩

theorem sum_piFinset_finSucc {k : ℕ} {α β : Type*} [AddCommMonoid β]
    (S : Fin (k + 1) → Finset α) (F : (Fin (k + 1) → α) → β) :
    ∑ x ∈ Fintype.piFinset S, F x =
      ∑ a ∈ S 0, ∑ y ∈ Fintype.piFinset (fun l : Fin k ↦ S l.succ), F (Fin.cons a y) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ (x 0, Fin.tail x))
    (fun x hx ↦ Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hx 0,
      Fintype.mem_piFinset.mpr fun l ↦ Fintype.mem_piFinset.mp hx l.succ⟩)
    (fun x₁ _ x₂ _ heq ↦ by
      have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst heq
      have ht : Fin.tail x₁ = Fin.tail x₂ := congrArg Prod.snd heq
      ext l
      refine Fin.cases h0 (fun j ↦ congrFun ht j) l)
    (fun p hp ↦ ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr fun l ↦ by
        refine Fin.cases ?_ ?_ l
        · exact (Finset.mem_product.mp hp).1
        · intro j; exact Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2 j,
      Prod.ext rfl (by ext l; simp)⟩)
    (fun x _ ↦ by simp)

theorem sum_piFinset_const {k : ℕ} {α : Type*}
    (S : Fin k → Finset α) (F : Fin k → α → ℝ) :
    ∑ x ∈ Fintype.piFinset S, ∏ l : Fin k, F l (x l) = ∏ l : Fin k, ∑ a ∈ S l, F l a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_piFinset_finSucc]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih,
      ← Finset.sum_mul]

theorem multiCellAverage_zero_dim (f : (Fin 0 → ℝ) → ℝ) (h s : Fin 0 → ℝ) :
    multiCellAverage f h s = f s := by
  rw [multiCellAverage_apply, Fin.prod_univ_zero, inv_one, one_mul]
  have hpi : (Set.pi Set.univ fun l : Fin 0 ↦ Set.Icc (s l - h l / 2) (s l + h l / 2)) =
      Set.univ := by ext x; simp
  have hcon : (fun x : Fin 0 → ℝ ↦ f x) = fun _ ↦ f s := funext fun x ↦
    congrArg f (Subsingleton.elim x s)
  rw [hpi, setIntegral_univ, hcon, integral_const, smul_eq_mul]
  have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 := Measure.pi_empty_univ _
  rw [measureReal_def, hvol, ENNReal.toReal_one, one_mul]

theorem multiCellAvgApprox_zero_dim (f : (Fin 0 → ℝ) → ℝ) (h : Fin 0 → ℝ)
    (m : Fin 0 → ℕ) (s : Fin 0 → ℝ) :
    multiCellAvgApprox f h m s = f s := by
  rw [multiCellAvgApprox_apply]
  have hu : (Fintype.piFinset fun l : Fin 0 ↦ Finset.range (m l + 1)) =
      {(Fin.elim0 : Fin 0 → ℕ)} := by
    ext r; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ by ext l; exact l.elim0, fun _ l ↦ l.elim0⟩
  rw [hu, Finset.sum_singleton, Fin.prod_univ_zero, one_mul, iterateAxisEvenDiff_apply]
  have hu2 : (Fintype.piFinset fun l : Fin 0 ↦ Finset.range (2 * Fin.elim0 l + 1)) =
      {(Fin.elim0 : Fin 0 → ℕ)} := by
    ext j; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ ↦ by ext l; exact l.elim0, fun _ l ↦ l.elim0⟩
  rw [hu2, Finset.sum_singleton, Fin.prod_univ_zero, one_mul, multiCellAverage_zero_dim]
  exact congrArg f (Subsingleton.elim _ s)

/-! ### 2. Fubini Factorization of Multi-Dimensional Cell Averages -/

private lemma cellBox_finSucc_preimage {k : ℕ} (s h : Fin (k + 1) → ℝ) :
    (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons p.1 p.2) ⁻¹' cellBox s h =
      Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2) ×ˢ cellBox (Fin.tail s) (Fin.tail h) := by
  ext p
  simp only [Set.mem_preimage, mem_cellBox, Set.mem_prod, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.tail]

private lemma setIntegral_cellBox_succ_outer {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {s h : Fin (k + 1) → ℝ} (hf : ContinuousOn f (cellBox s h)) :
    ∫ x in cellBox s h, f x =
      ∫ t in Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2),
        ∫ w in cellBox (Fin.tail s) (Fin.tail h), f (Fin.cons t w) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
  have he_apply : ∀ p : ℝ × (Fin k → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
    ext l; refine Fin.cases ?_ ?_ l <;> simp [e]
  have hpre : e ⁻¹' cellBox s h =
      Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2) ×ˢ cellBox (Fin.tail s) (Fin.tail h) := by
    rw [show (⇑e ⁻¹' cellBox s h) =
        (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons p.1 p.2) ⁻¹' cellBox s h from by
      ext p; simp only [Set.mem_preimage, he_apply]]
    exact cellBox_finSucc_preimage s h
  have hf_comp : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (e p))
      (Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2) ×ˢ cellBox (Fin.tail s) (Fin.tail h)) := by
    simp_rw [he_apply]
    refine hf.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_
    have hp' : e p ∈ cellBox s h := Set.mem_preimage.mp (hpre.symm ▸ hp)
    rwa [he_apply] at hp'
  have hint : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ f (e p))
      (Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2) ×ˢ cellBox (Fin.tail s) (Fin.tail h))
      (volume.prod volume) :=
    hf_comp.integrableOn_compact (isCompact_Icc.prod (isCompact_cellBox _ _))
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding f (cellBox s h), hpre,
    Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [he_apply]

private lemma setIntegral_cellBox_succ_inner {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {s h : Fin (k + 1) → ℝ} (hf : ContinuousOn f (cellBox s h)) :
    ∫ x in cellBox s h, f x =
      ∫ w in cellBox (Fin.tail s) (Fin.tail h),
        ∫ t in Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2), f (Fin.cons t w) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
  have he_apply : ∀ p : ℝ × (Fin k → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
    ext l; refine Fin.cases ?_ ?_ l <;> simp [e]
  have hpre : e ⁻¹' cellBox s h =
      Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2) ×ˢ cellBox (Fin.tail s) (Fin.tail h) := by
    rw [show (⇑e ⁻¹' cellBox s h) =
        (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons p.1 p.2) ⁻¹' cellBox s h from by
      ext p; simp only [Set.mem_preimage, he_apply]]
    exact cellBox_finSucc_preimage s h
  have hf_comp : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (e p))
      (Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2) ×ˢ cellBox (Fin.tail s) (Fin.tail h)) := by
    simp_rw [he_apply]
    refine hf.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_
    have hp' : e p ∈ cellBox s h := Set.mem_preimage.mp (hpre.symm ▸ hp)
    rwa [he_apply] at hp'
  have hint : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ f (e p))
      (Set.Icc (s 0 - h 0 / 2) (s 0 + h 0 / 2) ×ˢ cellBox (Fin.tail s) (Fin.tail h))
      (volume.prod volume) :=
    hf_comp.integrableOn_compact (isCompact_Icc.prod (isCompact_cellBox _ _))
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding f (cellBox s h), hpre,
    Measure.volume_eq_prod, ← setIntegral_prod_swap,
    setIntegral_prod (fun z ↦ f (e z.swap)) hint.swap]
  simp_rw [Prod.swap_prod_mk, he_apply]

private lemma cellAverage_eq_setIntegral_Icc {g : ℝ → ℝ} {a h : ℝ} (hh : 0 ≤ h) :
    BSpline.cellAverage g h a = h⁻¹ * ∫ t in Set.Icc (a - h / 2) (a + h / 2), g t := by
  rw [BSpline.cellAverage_apply, intervalIntegral.integral_of_le (by linarith),
    setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Iterated outer 1D cell average factorization for `multiCellAverage`
(Eq. (63)). -/
theorem multiCellAverage_succ_outer {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {s h : Fin (k + 1) → ℝ} (hh : ∀ l, 0 ≤ h l) (hf : ContinuousOn f (cellBox s h)) :
    multiCellAverage f h s =
      BSpline.cellAverage
        (fun t ↦ multiCellAverage (fun w ↦ f (Fin.cons t w)) (Fin.tail h) (Fin.tail s))
        (h 0) (s 0) := by
  rw [multiCellAverage_apply, ← cellBox_def, Fin.prod_univ_succ, mul_inv,
    setIntegral_cellBox_succ_outer hf, cellAverage_eq_setIntegral_Icc (hh 0), mul_assoc]
  congr 1
  simp_rw [multiCellAverage_apply, ← cellBox_def, ← integral_const_mul]
  rfl

/-- Iterated inner 1D cell average factorization for `multiCellAverage` (Fubini swap). -/
theorem multiCellAverage_succ_inner {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {s h : Fin (k + 1) → ℝ} (hh : ∀ l, 0 ≤ h l) (hf : ContinuousOn f (cellBox s h)) :
    multiCellAverage f h s =
      multiCellAverage
        (fun w ↦ BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0) (s 0))
        (Fin.tail h) (Fin.tail s) := by
  rw [multiCellAverage_apply, ← cellBox_def, Fin.prod_univ_succ, mul_inv,
    setIntegral_cellBox_succ_inner hf, multiCellAverage_apply, ← cellBox_def, mul_comm (h 0)⁻¹,
    mul_assoc]
  congr 1
  simp_rw [cellAverage_eq_setIntegral_Icc (hh 0), ← integral_const_mul]

theorem continuousOn_cellAverage_param {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {I : Set ℝ} {S : Set (Fin k → ℝ)} {h₀ : ℝ} {a : ℝ}
    (hIS : (Set.Icc (a - h₀ / 2) (a + h₀ / 2)) ×ˢ S ⊆ I ×ˢ S)
    (hh : 0 ≤ h₀) (hS : IsCompact S)
    (hf : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (Fin.cons p.1 p.2)) (I ×ˢ S)) :
    ContinuousOn (fun w ↦ BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) h₀ a) S := by
  have hcomp : IsCompact (Set.Icc (a - h₀ / 2) (a + h₀ / 2) ×ˢ S) := isCompact_Icc.prod hS
  have hunif : UniformContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (Fin.cons p.1 p.2))
      (Set.Icc (a - h₀ / 2) (a + h₀ / 2) ×ˢ S) :=
    hcomp.uniformContinuousOn_of_continuous (hf.mono hIS)
  by_cases h0 : h₀ = 0
  · subst h0; simp only [BSpline.cellAverage_apply, inv_zero, zero_mul]; exact continuousOn_const
  have hh_pos : 0 < h₀ := lt_of_le_of_ne hh (Ne.symm h0)
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  have hε' : 0 < (ε * h₀) / (h₀ + 1) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif _ hε'
  refine ⟨δ, hδ_pos, fun w' hw' hdist ↦ ?_⟩
  have hsub_le : |∫ t in (a - h₀ / 2)..(a + h₀ / 2), (f (Fin.cons t w') - f (Fin.cons t w))| ≤
      ((ε * h₀) / (h₀ + 1)) * |(a + h₀ / 2) - (a - h₀ / 2)| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    have ht_mem : t ∈ Set.Icc (a - h₀ / 2) (a + h₀ / 2) := ⟨ht.1.le, ht.2⟩
    have hdp : dist (t, w') (t, w) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hdist
    exact (hδ (t, w') ⟨ht_mem, hw'⟩ (t, w) ⟨ht_mem, hw⟩ hdp).le
  have hint_sub : BSpline.cellAverage (fun t ↦ f (Fin.cons t w')) h₀ a -
      BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) h₀ a =
      h₀⁻¹ * ∫ t in (a - h₀ / 2)..(a + h₀ / 2), (f (Fin.cons t w') - f (Fin.cons t w)) := by
    simp only [BSpline.cellAverage_apply, ← mul_sub]
    congr 1
    rw [intervalIntegral.integral_sub]
    · exact ((hf.mono hIS).comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun t ht ↦ ⟨by rw [Set.uIcc_of_le (by linarith)] at ht; exact ht, hw'⟩).intervalIntegrable
    · exact ((hf.mono hIS).comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun t ht ↦ ⟨by rw [Set.uIcc_of_le (by linarith)] at ht; exact ht, hw⟩).intervalIntegrable
  rw [Real.dist_eq, hint_sub, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  have hlen : |(a + h₀ / 2) - (a - h₀ / 2)| = h₀ := by
    rw [show (a + h₀ / 2) - (a - h₀ / 2) = h₀ by ring, abs_of_pos hh_pos]
  calc
    h₀⁻¹ * |∫ t in (a - h₀ / 2)..(a + h₀ / 2), f (Fin.cons t w') - f (Fin.cons t w)|
      ≤ h₀⁻¹ * ((ε * h₀ / (h₀ + 1)) * h₀) := by gcongr; simpa only [hlen] using hsub_le
    _ = ε * (h₀ / (h₀ + 1)) := by field_simp [hh_pos.ne']
    _ < ε := by
        have hdiv : h₀ / (h₀ + 1) < 1 := (div_lt_one (by linarith : 0 < h₀ + 1)).mpr (by linarith)
        simpa only [mul_one] using mul_lt_mul_of_pos_left hdiv hε

/-! ### 3. Tensor-Product Factorization of `multiCellAvgApprox` -/

theorem multiCellAvgApprox_linear_comb {k : ℕ} (c₁ c₂ : ℝ)
    (g₁ g₂ : (Fin k → ℝ) → ℝ) (h : Fin k → ℝ) (m : Fin k → ℕ) (s : Fin k → ℝ)
    (hg₁ : ∀ j ∈ Fintype.piFinset fun l ↦ Finset.Icc (-(m l : ℤ)) (m l : ℤ),
      ContinuousOn g₁ (cellBox (fun l ↦ s l + (j l : ℝ) * h l) h))
    (hg₂ : ∀ j ∈ Fintype.piFinset fun l ↦ Finset.Icc (-(m l : ℤ)) (m l : ℤ),
      ContinuousOn g₂ (cellBox (fun l ↦ s l + (j l : ℝ) * h l) h)) :
    multiCellAvgApprox (fun x ↦ c₁ * g₁ x + c₂ * g₂ x) h m s =
      c₁ * multiCellAvgApprox g₁ h m s + c₂ * multiCellAvgApprox g₂ h m s := by
  have havg : ∀ j ∈ Fintype.piFinset fun l ↦ Finset.Icc (-(m l : ℤ)) (m l : ℤ),
      multiCellAverage (fun x ↦ c₁ * g₁ x + c₂ * g₂ x) h (fun l ↦ s l + (j l : ℝ) * h l) =
        c₁ * multiCellAverage g₁ h (fun l ↦ s l + (j l : ℝ) * h l) +
          c₂ * multiCellAverage g₂ h (fun l ↦ s l + (j l : ℝ) * h l) := by
    intro j hj
    let B := cellBox (fun l ↦ s l + (j l : ℝ) * h l) h
    have hi1 : IntegrableOn g₁ B := (hg₁ j hj).integrableOn_compact (isCompact_cellBox _ _)
    have hi2 : IntegrableOn g₂ B := (hg₂ j hj).integrableOn_compact (isCompact_cellBox _ _)
    simp only [multiCellAverage_apply, ← cellBox_def]
    change _ * ∫ x in B, c₁ * g₁ x + c₂ * g₂ x = _
    rw [integral_add (hi1.const_mul c₁) (hi2.const_mul c₂), integral_const_mul,
      integral_const_mul]
    ring
  simp only [multiCellAvgApprox_apply, iterateAxisEvenDiff_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hr_mem := Fintype.mem_piFinset.mp hr
  have hj_mem := Fintype.mem_piFinset.mp hj
  let j' : Fin k → ℤ := fun l ↦ (j l : ℤ) - (r l : ℤ)
  have hj'_mem : j' ∈ Fintype.piFinset fun l ↦ Finset.Icc (-(m l : ℤ)) (m l : ℤ) :=
    Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_Icc.mpr (by
      have hrl := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr_mem l))
      have hjl := Finset.mem_range.mp (hj_mem l)
      dsimp only [j']
      omega)
  have havg_j := havg j' hj'_mem
  dsimp only [j'] at havg_j
  rw [havg_j]
  ring

private lemma cellBox_finCons_subset_stencilBox {k : ℕ} {s h : Fin (k + 1) → ℝ}
    {m : Fin (k + 1) → ℕ} (hh : ∀ l, 0 ≤ h l)
    {r₀ : ℕ} (hr₀ : r₀ ≤ m 0) {j₀ : ℕ} (hj₀ : j₀ ∈ Finset.range (2 * r₀ + 1))
    {r' : Fin k → ℕ} (hr' : r' ∈ Fintype.piFinset fun l ↦ Finset.range (m l.succ + 1))
    {j' : Fin k → ℕ} (hj' : j' ∈ Fintype.piFinset fun l ↦ Finset.range (2 * r' l + 1)) :
    cellBox (Fin.cons (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0)
      (fun l : Fin k ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ)) h ⊆
      stencilBox s h m := by
  let shift : Fin (k + 1) → ℤ :=
    Fin.cons ((j₀ : ℤ) - (r₀ : ℤ)) (fun l ↦ (j' l : ℤ) - (r' l : ℤ))
  have hs_sub := shifted_cellBox_subset_stencilBox (s := s) hh (m := m) (j := shift) fun l ↦ by
    refine Fin.cases ?_ ?_ l
    · have hj0_lt := Finset.mem_range.mp hj₀
      change -(m 0 : ℤ) ≤ (j₀ : ℤ) - (r₀ : ℤ) ∧ (j₀ : ℤ) - (r₀ : ℤ) ≤ m 0
      omega
    · intro l'
      have hrl := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' l'))
      have hjl := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj' l')
      change -(m l'.succ : ℤ) ≤ (j' l' : ℤ) - (r' l' : ℤ) ∧ (j' l' : ℤ) - (r' l' : ℤ) ≤ m l'.succ
      omega
  convert hs_sub using 2
  ext l; refine Fin.cases rfl (fun _ ↦ rfl) l

private lemma continuousOn_multiCellAverage_first {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {s h : Fin (k + 1) → ℝ} {m : Fin (k + 1) → ℕ}
    (hh : ∀ l, 0 ≤ h l) (hf : ContinuousOn f (stencilBox s h m))
    {j' : Fin k → ℤ} (hj' : ∀ l, -(m l.succ : ℤ) ≤ j' l ∧ j' l ≤ m l.succ) :
    ContinuousOn
      (fun t ↦ multiCellAverage (fun w ↦ f (Fin.cons t w)) (Fin.tail h)
        (fun l ↦ s l.succ + (j' l : ℝ) * h l.succ))
      (Set.Icc (s 0 - ((m 0 : ℝ) + 1 / 2) * h 0) (s 0 + ((m 0 : ℝ) + 1 / 2) * h 0)) := by
  let I₀ := Set.Icc (s 0 - ((m 0 : ℝ) + 1 / 2) * h 0) (s 0 + ((m 0 : ℝ) + 1 / 2) * h 0)
  let B := cellBox (fun l : Fin k ↦ s l.succ + (j' l : ℝ) * h l.succ) (Fin.tail h)
  have hf_prod : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (Fin.cons p.1 p.2)) (I₀ ×ˢ B) := by
    refine hf.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦ ?_
    rw [mem_stencilBox]
    intro l
    refine Fin.cases hp.1 (fun l' ↦ ?_) l
    have hpl := (mem_cellBox _ _ _).mp hp.2 l'
    dsimp only [Fin.tail] at hpl
    simp only [Fin.cons_succ]
    have hjl : -((m l'.succ : ℝ)) ≤ (j' l' : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using Int.cast_le (R := ℝ).mpr (hj' l').1
    have hju : (j' l' : ℝ) ≤ (m l'.succ : ℝ) := by
      simpa only [Int.cast_natCast] using Int.cast_le (R := ℝ).mpr (hj' l').2
    exact ⟨by nlinarith [hh l'.succ, hpl.1], by nlinarith [hh l'.succ, hpl.2]⟩
  have hcomp : IsCompact (I₀ ×ˢ B) := isCompact_Icc.prod (isCompact_cellBox _ _)
  have hunif := hcomp.uniformContinuousOn_of_continuous hf_prod
  simp_rw [multiCellAverage_apply, ← cellBox_def]
  have hBvol : ContinuousOn (fun t ↦ ∫ w in B, f (Fin.cons t w)) I₀ := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    have hvol_nn : 0 ≤ volume.real B := measureReal_nonneg
    have hε' : 0 < ε / (volume.real B + 1) := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif _ hε'
    refine ⟨δ, hδ_pos, fun t' ht' hdist ↦ ?_⟩
    have hi_t' : IntegrableOn (fun w ↦ f (Fin.cons t' w)) B :=
      (hf_prod.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        fun w hw ↦ ⟨ht', hw⟩).integrableOn_compact (isCompact_cellBox _ _)
    have hi_t : IntegrableOn (fun w ↦ f (Fin.cons t w)) B :=
      (hf_prod.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        fun w hw ↦ ⟨ht, hw⟩).integrableOn_compact (isCompact_cellBox _ _)
    have hnorm : ‖∫ w in B, (f (Fin.cons t' w) - f (Fin.cons t w))‖ ≤
        (ε / (volume.real B + 1)) * volume.real B := by
      refine norm_setIntegral_le_of_norm_le_const (isCompact_cellBox _ _).measure_lt_top
        fun w hw ↦ ?_
      have hdp : dist (t', w) (t, w) < δ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)] using hdist
      exact (hδ (t', w) ⟨ht', hw⟩ (t, w) ⟨ht, hw⟩ hdp).le
    rw [Real.dist_eq, ← integral_sub hi_t' hi_t]
    calc
      ‖∫ w in B, f (Fin.cons t' w) - f (Fin.cons t w)‖
        ≤ (ε / (volume.real B + 1)) * volume.real B := hnorm
      _ = ε * (volume.real B / (volume.real B + 1)) := by ring
      _ < ε := by
        have hdiv : volume.real B / (volume.real B + 1) < 1 :=
          (div_lt_one (by linarith : 0 < volume.real B + 1)).mpr (by linarith)
        simpa only [mul_one] using mul_lt_mul_of_pos_left hdiv hε
  exact continuousOn_const.mul hBvol

/-- Outer coordinate factorization of `multiCellAvgApprox` on `Fin (k + 1)`. -/
theorem multiCellAvgApprox_succ_outer {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {s h : Fin (k + 1) → ℝ} {m : Fin (k + 1) → ℕ}
    (hh : ∀ l, 0 ≤ h l) (hf : ContinuousOn f (stencilBox s h m)) :
    multiCellAvgApprox f h m s =
      cellAvgApprox
        (fun t ↦ multiCellAvgApprox (fun w ↦ f (Fin.cons t w))
          (Fin.tail h) (Fin.tail m) (Fin.tail s))
        (h 0) (m 0) (s 0) := by
  have hcell : ∀ r₀ ≤ m 0, ∀ j₀ ∈ Finset.range (2 * r₀ + 1),
      ∀ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
      ∀ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
      multiCellAverage f h
        (Fin.cons (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0)
          (fun l : Fin k ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ)) =
        BSpline.cellAverage
          (fun t ↦ multiCellAverage (fun w ↦ f (Fin.cons t w)) (Fin.tail h)
            (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ))
          (h 0) (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0) :=
    fun r₀ hr₀ j₀ hj₀ r' hr' j' hj' ↦ by
      simpa [Fin.tail] using multiCellAverage_succ_outer hh
        (hf.mono (cellBox_finCons_subset_stencilBox hh hr₀ hj₀ hr' hj'))
  rw [multiCellAvgApprox_apply, sum_piFinset_finSucc]
  simp only [cellAvgApprox_apply, centralEvenDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀ hr₀ ↦ ?_
  have hr₀_le : r₀ ≤ m 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  trans ∑ j₀ ∈ Finset.range (2 * r₀ + 1),
      ∑ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
        (cellAvgCoeff r₀ : ℝ) * (∏ i : Fin k, (cellAvgCoeff (r' i) : ℝ)) *
          ((-1 : ℝ) ^ j₀ * ((2 * r₀).choose j₀ : ℝ) *
            ∑ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
              (∏ i : Fin k, (-1 : ℝ) ^ j' i * ((2 * r' i).choose (j' i) : ℝ)) *
                BSpline.cellAverage
                  (fun t ↦ multiCellAverage (fun w ↦ f (Fin.cons t w)) (Fin.tail h)
                    (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ))
                  (h 0) (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    simp_rw [iterateAxisEvenDiff_apply, sum_piFinset_finSucc, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hcons_s : (fun l : Fin (k + 1) ↦ s l +
        ((((Fin.cons j₀ j' : Fin (k + 1) → ℕ) l : ℤ) -
          ((Fin.cons r₀ r' : Fin (k + 1) → ℕ) l : ℤ) : ℤ) : ℝ) * h l) =
        Fin.cons (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0)
          (fun l : Fin k ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ) := by
      ext l; refine Fin.cases rfl (fun _ ↦ rfl) l
    rw [hcons_s, hcell r₀ hr₀_le j₀ hj₀ r' hr' j' hj']
    ring
  · refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
    have hcont : ∀ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
        ∀ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
        ContinuousOn
          (fun t ↦ multiCellAverage (fun w ↦ f (Fin.cons t w)) (Fin.tail h)
            (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ))
          (Set.Icc (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0 - h 0 / 2)
            (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0 + h 0 / 2)) := by
      intro r' hr' j' hj'
      have hj0_lt := Finset.mem_range.mp hj₀
      have hIsub : Set.Icc (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0 - h 0 / 2)
          (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0 + h 0 / 2) ⊆
          Set.Icc (s 0 - ((m 0 : ℝ) + 1 / 2) * h 0) (s 0 + ((m 0 : ℝ) + 1 / 2) * h 0) := by
        intro t ht
        have hl : -((m 0 : ℝ)) ≤ (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using
            Int.cast_le (R := ℝ).mpr (by omega : -(m 0 : ℤ) ≤ (j₀ : ℤ) - (r₀ : ℤ))
        have hu : (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) ≤ (m 0 : ℝ) := by
          simpa only [Int.cast_natCast] using
            Int.cast_le (R := ℝ).mpr (by omega : (j₀ : ℤ) - (r₀ : ℤ) ≤ m 0)
        exact ⟨by nlinarith [hh 0, ht.1], by nlinarith [hh 0, ht.2]⟩
      refine (continuousOn_multiCellAverage_first hh hf fun l' ↦ ?_).mono hIsub
      have hrl := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' l'))
      have hjl := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj' l')
      omega
    have hint_lin :
        BSpline.cellAverage
            (fun t ↦ ∑ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
              (∏ i : Fin k, (cellAvgCoeff (r' i) : ℝ)) *
                ∑ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
                  (∏ i : Fin k, (-1 : ℝ) ^ j' i * ((2 * r' i).choose (j' i) : ℝ)) *
                    multiCellAverage (fun w ↦ f (Fin.cons t w)) (Fin.tail h)
                      (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ))
            (h 0) (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0) =
          ∑ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
            (∏ i : Fin k, (cellAvgCoeff (r' i) : ℝ)) *
              ∑ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
                (∏ i : Fin k, (-1 : ℝ) ^ j' i * ((2 * r' i).choose (j' i) : ℝ)) *
                  BSpline.cellAverage
                    (fun t ↦ multiCellAverage (fun w ↦ f (Fin.cons t w)) (Fin.tail h)
                      (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ))
                    (h 0) (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0) := by
      rw [BSpline.cellAverage_apply, intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' hr' ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' hj' ↦ ?_
          rw [intervalIntegral.integral_const_mul, BSpline.cellAverage_apply]; ring
        · intro j' hj'
          refine (ContinuousOn.const_mul ?_ _).intervalIntegrable_of_Icc (by linarith [hh 0])
          exact hcont r' hr' j' hj'
      · intro r' hr'
        refine (ContinuousOn.const_mul ?_ _).intervalIntegrable_of_Icc (by linarith [hh 0])
        refine continuousOn_finsetSum _ fun j' hj' ↦ ?_
        exact ContinuousOn.const_mul (hcont r' hr' j' hj') _
    simp_rw [multiCellAvgApprox_apply, iterateAxisEvenDiff_apply]
    dsimp only [Fin.tail]
    rw [hint_lin]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    exact Finset.sum_congr rfl fun j' hj' ↦ by ring

/-- Inner coordinate factorization of `multiCellAvgApprox` on `Fin (k + 1)` (Fubini swap). -/
theorem multiCellAvgApprox_succ_inner {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {s h : Fin (k + 1) → ℝ} {m : Fin (k + 1) → ℕ}
    (hh : ∀ l, 0 ≤ h l) (hf : ContinuousOn f (stencilBox s h m)) :
    multiCellAvgApprox f h m s =
      multiCellAvgApprox
        (fun w ↦ cellAvgApprox (fun t ↦ f (Fin.cons t w)) (h 0) (m 0) (s 0))
        (Fin.tail h) (Fin.tail m) (Fin.tail s) := by
  have hcell : ∀ r₀ ≤ m 0, ∀ j₀ ∈ Finset.range (2 * r₀ + 1),
      ∀ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
      ∀ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
      multiCellAverage f h
        (Fin.cons (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0)
          (fun l : Fin k ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ)) =
        multiCellAverage
          (fun w ↦ BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0)
            (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0))
          (Fin.tail h)
          (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ) :=
    fun r₀ hr₀ j₀ hj₀ r' hr' j' hj' ↦ by
      simpa [Fin.tail] using multiCellAverage_succ_inner hh
        (hf.mono (cellBox_finCons_subset_stencilBox hh hr₀ hj₀ hr' hj'))
  rw [multiCellAvgApprox_apply, sum_piFinset_finSucc]
  have hswap :
      (∑ r₀ ∈ Finset.range (m 0 + 1),
        ∑ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
          (∏ l : Fin (k + 1), (cellAvgCoeff ((Fin.cons r₀ r' : Fin (k + 1) → ℕ) l) : ℝ)) *
            iterateAxisEvenDiff (multiCellAverage f h) h (Fin.cons r₀ r') s) =
      ∑ r' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (m l.succ + 1)),
        (∏ l : Fin k, (cellAvgCoeff (r' l) : ℝ)) *
          ∑ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
            (∏ l : Fin k, (-1 : ℝ) ^ j' l * ((2 * r' l).choose (j' l) : ℝ)) *
              ∑ r₀ ∈ Finset.range (m 0 + 1),
                (cellAvgCoeff r₀ : ℝ) *
                  ∑ j₀ ∈ Finset.range (2 * r₀ + 1),
                    (-1 : ℝ) ^ j₀ * ((2 * r₀).choose j₀ : ℝ) *
                      multiCellAverage
                        (fun w ↦ BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0)
                          (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0))
                        (Fin.tail h)
                        (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, iterateAxisEvenDiff_apply,
      sum_piFinset_finSucc, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]
    have hpull :
        (∑ r₀ ∈ Finset.range (m 0 + 1),
          ∑ j₀ ∈ Finset.range (2 * r₀ + 1),
            ∑ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
              (cellAvgCoeff r₀ : ℝ) * (∏ i : Fin k, (cellAvgCoeff (r' i) : ℝ)) *
                ((-1 : ℝ) ^ j₀ * ((2 * r₀).choose j₀ : ℝ) *
                  (∏ i : Fin k, (-1 : ℝ) ^ j' i * ((2 * r' i).choose (j' i) : ℝ)) *
                    multiCellAverage f h
                      (fun l ↦ s l + (((Fin.cons j₀ j' : Fin (k + 1) → ℕ) l : ℤ) -
                        ((Fin.cons r₀ r' : Fin (k + 1) → ℕ) l : ℤ) : ℤ) * h l))) =
        ∑ r₀ ∈ Finset.range (m 0 + 1),
          ∑ j' ∈ Fintype.piFinset (fun l : Fin k ↦ Finset.range (2 * r' l + 1)),
            ∑ j₀ ∈ Finset.range (2 * r₀ + 1),
              (∏ i : Fin k, (cellAvgCoeff (r' i) : ℝ)) *
                ((∏ i : Fin k, (-1 : ℝ) ^ j' i * ((2 * r' i).choose (j' i) : ℝ)) *
                  ((cellAvgCoeff r₀ : ℝ) * ((-1 : ℝ) ^ j₀ * ((2 * r₀).choose j₀ : ℝ) *
                    multiCellAverage
                      (fun w ↦ BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0)
                        (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0))
                      (Fin.tail h)
                      (fun l ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ)))) := by
      refine Finset.sum_congr rfl fun r₀ hr₀ ↦ ?_
      have hr₀_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' hj' ↦ Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
      have hcons_s : (fun l : Fin (k + 1) ↦ s l +
          ((((Fin.cons j₀ j' : Fin (k + 1) → ℕ) l : ℤ) -
            ((Fin.cons r₀ r' : Fin (k + 1) → ℕ) l : ℤ) : ℤ) : ℝ) * h l) =
          Fin.cons (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0)
            (fun l : Fin k ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ) := by
        ext l; refine Fin.cases rfl (fun _ ↦ rfl) l
      rw [hcons_s, hcell r₀ hr₀_le j₀ hj₀ r' hr' j' hj']
      ring
    rw [hpull, Finset.sum_comm]
  rw [hswap, multiCellAvgApprox_apply]
  refine Finset.sum_congr rfl fun r' hr' ↦ ?_
  congr 1
  rw [iterateAxisEvenDiff_apply]
  refine Finset.sum_congr rfl fun j' hj' ↦ ?_
  congr 1
  let B := cellBox (fun l : Fin k ↦ s l.succ + (((j' l : ℤ) - (r' l : ℤ) : ℤ) : ℝ) * h l.succ)
    (Fin.tail h)
  have hsubB : ∀ r₀ ≤ m 0, ∀ j₀ ∈ Finset.range (2 * r₀ + 1),
      (Set.Icc (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0 - h 0 / 2)
        (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0 + h 0 / 2)) ×ˢ B ⊆
      (Set.Icc (s 0 - ((m 0 : ℝ) + 1 / 2) * h 0) (s 0 + ((m 0 : ℝ) + 1 / 2) * h 0)) ×ˢ B := by
    intro r₀ hr₀ j₀ hj₀ p hp
    have hj0_lt := Finset.mem_range.mp hj₀
    have hl : -((m 0 : ℝ)) ≤ (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using
        Int.cast_le (R := ℝ).mpr (by omega : -(m 0 : ℤ) ≤ (j₀ : ℤ) - (r₀ : ℤ))
    have hu : (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) ≤ (m 0 : ℝ) := by
      simpa only [Int.cast_natCast] using
        Int.cast_le (R := ℝ).mpr (by omega : (j₀ : ℤ) - (r₀ : ℤ) ≤ m 0)
    exact ⟨⟨by nlinarith [hh 0, hp.1.1], by nlinarith [hh 0, hp.1.2]⟩, hp.2⟩
  have hf_prod : ContinuousOn (fun p : ℝ × (Fin k → ℝ) ↦ f (Fin.cons p.1 p.2))
      (Set.Icc (s 0 - ((m 0 : ℝ) + 1 / 2) * h 0) (s 0 + ((m 0 : ℝ) + 1 / 2) * h 0) ×ˢ B) := by
    refine hf.comp (Continuous.continuousOn (by fun_prop)) fun p hp l _ ↦ ?_
    refine Fin.cases hp.1 (fun l' ↦ ?_) l
    have hrl := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr' l'))
    dsimp only [Fin.tail] at hrl
    have hjl := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj' l')
    have hl1 : -((m l'.succ : ℝ)) ≤ (((j' l' : ℤ) - (r' l' : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using
        Int.cast_le (R := ℝ).mpr (by omega : -(m l'.succ : ℤ) ≤ (j' l' : ℤ) - (r' l' : ℤ))
    have hl2 : (((j' l' : ℤ) - (r' l' : ℤ) : ℤ) : ℝ) ≤ (m l'.succ : ℝ) := by
      simpa only [Int.cast_natCast] using
        Int.cast_le (R := ℝ).mpr (by omega : (j' l' : ℤ) - (r' l' : ℤ) ≤ m l'.succ)
    have hpl := hp.2 l' (Set.mem_univ l')
    dsimp only [Fin.tail] at hpl
    simp only [Fin.cons_succ]
    exact ⟨by nlinarith [hh l'.succ, hpl.1], by nlinarith [hh l'.succ, hpl.2]⟩
  have hint_fn : ∀ r₀ ∈ Finset.range (m 0 + 1), ∀ j₀ ∈ Finset.range (2 * r₀ + 1),
      IntegrableOn (fun w ↦ BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0)
        (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0)) B := by
    intro r₀ hr₀ j₀ hj₀
    have hr₀_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀)
    exact (continuousOn_cellAverage_param (hsubB r₀ hr₀_le j₀ hj₀) (hh 0)
      (isCompact_cellBox _ _) hf_prod).integrableOn_compact (isCompact_cellBox _ _)
  simp only [multiCellAverage_apply, ← cellBox_def]
  have hfac_lhs :
      (∑ r₀ ∈ Finset.range (m 0 + 1),
        (cellAvgCoeff r₀ : ℝ) *
          ∑ j₀ ∈ Finset.range (2 * r₀ + 1),
            (-1 : ℝ) ^ j₀ * ((2 * r₀).choose j₀ : ℝ) *
              ((∏ l : Fin k, Fin.tail h l)⁻¹ *
                ∫ w in B, BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0)
                  (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0))) =
      (∏ l : Fin k, Fin.tail h l)⁻¹ *
        ∑ r₀ ∈ Finset.range (m 0 + 1),
          (cellAvgCoeff r₀ : ℝ) *
            ∑ j₀ ∈ Finset.range (2 * r₀ + 1),
              (-1 : ℝ) ^ j₀ * ((2 * r₀).choose j₀ : ℝ) *
                ∫ w in B, BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0)
                  (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ by ring
  change (∑ r₀ ∈ Finset.range (m 0 + 1),
      (cellAvgCoeff r₀ : ℝ) *
        ∑ j₀ ∈ Finset.range (2 * r₀ + 1),
          (-1 : ℝ) ^ j₀ * ((2 * r₀).choose j₀ : ℝ) *
            ((∏ l : Fin k, Fin.tail h l)⁻¹ *
              ∫ w in B, BSpline.cellAverage (fun t ↦ f (Fin.cons t w)) (h 0)
                (s 0 + (((j₀ : ℤ) - (r₀ : ℤ) : ℤ) : ℝ) * h 0))) =
    (∏ l : Fin k, Fin.tail h l)⁻¹ *
      ∫ w in B, cellAvgApprox (fun t ↦ f (Fin.cons t w)) (h 0) (m 0) (s 0)
  rw [hfac_lhs]
  congr 1
  simp only [cellAvgApprox_apply, centralEvenDiff_apply]
  rw [integral_finsetSum _ fun r₀ hr₀ ↦ by
      refine Integrable.const_mul ?_ _
      refine integrable_finsetSum _ fun j₀ hj₀ ↦ ?_
      exact (hint_fn r₀ hr₀ j₀ hj₀).const_mul _]
  refine Finset.sum_congr rfl fun r₀ hr₀ ↦ ?_
  rw [integral_const_mul,
    integral_finsetSum _ fun j₀ hj₀ ↦ (hint_fn r₀ hr₀ j₀ hj₀).const_mul _,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
  rw [integral_const_mul, ← mul_assoc]

/-! ### 4. Exactness on Tensor-Product Polynomials $\Pi_k^{(2\mathbf{m}+\mathbf{1})}$ -/

private lemma degreeOf_eval_finSuccEquiv_C {k : ℕ} (P : MvPolynomial (Fin (k + 1)) ℝ)
    (s₀ : ℝ) (l : Fin k) :
    (Polynomial.eval (MvPolynomial.C s₀) (MvPolynomial.finSuccEquiv ℝ k P)).degreeOf l ≤
      P.degreeOf l.succ := by
  rw [Polynomial.eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le l _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le l _ _).trans ?_
  have hpow : (MvPolynomial.C s₀ ^ i : MvPolynomial (Fin k) ℝ).degreeOf l = 0 := by
    rw [← map_pow, MvPolynomial.degreeOf_C]
  rw [hpow, add_zero, MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hcons : m.cons i ∈ P.support :=
    (MvPolynomial.mem_support_coeff_finSuccEquiv).mp hm
  simpa using MvPolynomial.monomial_le_degreeOf l.succ hcons

private lemma eval_eval_finSuccEquiv_C {k : ℕ} (P : MvPolynomial (Fin (k + 1)) ℝ)
    (s₀ : ℝ) (w : Fin k → ℝ) :
    MvPolynomial.eval w (Polynomial.eval (MvPolynomial.C s₀) (MvPolynomial.finSuccEquiv ℝ k P)) =
      MvPolynomial.eval (Fin.cons s₀ w) P := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval_eq_sum_range]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C]

private lemma continuous_mvPolynomial_eval {k : ℕ} (P : MvPolynomial (Fin k) ℝ) :
    Continuous fun x : Fin k → ℝ ↦ MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous fun _ : Fin k → ℝ ↦ a)
  | add p q hp hq =>
    have hsum : Continuous fun x : Fin k → ℝ ↦ MvPolynomial.eval x p + MvPolynomial.eval x q :=
      hp.add hq
    simpa only [map_add] using hsum
  | mul_X p l hp =>
    have hmul : Continuous fun x : Fin k → ℝ ↦ MvPolynomial.eval x p * x l :=
      hp.mul (continuous_apply l)
    simpa only [map_mul, MvPolynomial.eval_X] using hmul

/-- $k$D polynomial exactness Corollary (Section 2.2, line 392):
`multiCellAvgApprox` exactly reproduces every tensor-product polynomial in
$\Pi_k^{(2 m_1 + 1, \dots, 2 m_k + 1)}(\mathbb{R})$. -/
theorem multiCellAvgApprox_poly_eq :
    ∀ {k : ℕ} (m : Fin k → ℕ) {h : Fin k → ℝ}, (∀ l, 0 < h l) →
      ∀ {P : MvPolynomial (Fin k) ℝ}, (∀ l, P.degreeOf l ≤ 2 * m l + 1) →
      ∀ s : Fin k → ℝ,
        multiCellAvgApprox (fun x ↦ MvPolynomial.eval x P) h m s = MvPolynomial.eval s P := by
  intro k
  induction k with
  | zero =>
    intro m h _ P _ s
    exact multiCellAvgApprox_zero_dim _ h m s
  | @succ k ih =>
    intro m h hh P hP s
    have hcont : ContinuousOn (fun x : Fin (k + 1) → ℝ ↦ MvPolynomial.eval x P)
        (stencilBox s h m) :=
      (continuous_mvPolynomial_eval P).continuousOn
    rw [multiCellAvgApprox_succ_inner (fun l ↦ (hh l).le) hcont]
    have h1d : ∀ w : Fin k → ℝ,
        cellAvgApprox (fun t ↦ MvPolynomial.eval (Fin.cons t w) P) (h 0) (m 0) (s 0) =
          MvPolynomial.eval (Fin.cons (s 0) w) P := by
      intro w
      let Qw : Polynomial ℝ :=
        Polynomial.map (MvPolynomial.eval w) (MvPolynomial.finSuccEquiv ℝ k P)
      have hQw_eval : ∀ t, MvPolynomial.eval (Fin.cons t w) P = Qw.eval t :=
        fun t ↦ MvPolynomial.eval_eq_eval_mv_eval' w t P
      have hQw_deg : Qw.natDegree ≤ 2 * m 0 + 1 := by
        refine Polynomial.natDegree_map_le.trans ?_
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact hP 0
      simp_rw [hQw_eval]
      exact cellAvgApprox_poly_eq (m 0) (hh 0).ne' hQw_deg (s 0)
    have hsame :
        multiCellAvgApprox (fun w ↦ cellAvgApprox (fun t ↦ MvPolynomial.eval (Fin.cons t w) P)
            (h 0) (m 0) (s 0)) (Fin.tail h) (Fin.tail m) (Fin.tail s) =
          multiCellAvgApprox (fun w ↦ MvPolynomial.eval (Fin.cons (s 0) w) P)
            (Fin.tail h) (Fin.tail m) (Fin.tail s) := by
      rw [multiCellAvgApprox_apply, multiCellAvgApprox_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; rw [iterateAxisEvenDiff_apply, iterateAxisEvenDiff_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; ext w; exact h1d w
    let P_tail : MvPolynomial (Fin k) ℝ :=
      Polynomial.eval (MvPolynomial.C (s 0)) (MvPolynomial.finSuccEquiv ℝ k P)
    have hP_tail_eval : ∀ w, MvPolynomial.eval (Fin.cons (s 0) w) P = MvPolynomial.eval w P_tail :=
      fun w ↦ (eval_eval_finSuccEquiv_C P (s 0) w).symm
    have hP_tail_deg : ∀ l : Fin k, P_tail.degreeOf l ≤ 2 * Fin.tail m l + 1 := fun l ↦
      (degreeOf_eval_finSuccEquiv_C P (s 0) l).trans (hP l.succ)
    rw [hsame]
    simp_rw [hP_tail_eval]
    rw [ih (Fin.tail m) (h := Fin.tail h) (fun l ↦ hh l.succ) hP_tail_deg (Fin.tail s),
      ← hP_tail_eval]
    exact congrArg (fun x ↦ MvPolynomial.eval x P)
      (by ext l; refine Fin.cases rfl (fun _ ↦ rfl) l)

/-- 2D polynomial exactness Corollary (Appendix A, line 941). -/
theorem cellAvgApprox2D_poly_eq (m₀ m₁ : ℕ) {h₀ h₁ : ℝ} (hh₀ : 0 < h₀) (hh₁ : 0 < h₁)
    {P : MvPolynomial (Fin 2) ℝ} (hP₀ : P.degreeOf 0 ≤ 2 * m₀ + 1)
    (hP₁ : P.degreeOf 1 ≤ 2 * m₁ + 1) (a b : ℝ) :
    multiCellAvgApprox (fun x ↦ MvPolynomial.eval x P) ![h₀, h₁] ![m₀, m₁] ![a, b] =
      MvPolynomial.eval ![a, b] P :=
  multiCellAvgApprox_poly_eq ![m₀, m₁] (fun l ↦ by fin_cases l <;> assumption)
    (fun l ↦ by fin_cases l <;> assumption) ![a, b]

end Papers.arxiv_2112_10119
