module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13440.ThirdOrderExample

import PaperLib.Analysis.Calculus.PlanarPartial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Third-Order Lagrangian Symmetry Classification (Section 5)

Necessity direction of the 9-parameter variational symmetry classification for the third-order
Lagrangian $L = \dddot{x}^2 / 2$ of Section 5 of Coban–Gahramanov–Kosva
(`varsym.tex:489–504`, `arXiv:2112.13440v2`).

## Main declarations

* `thirdOrderSymmetry_classification_on`: local 9-parameter necessity and classification on any
  nonempty open convex interval `I`.
* `thirdOrderSymmetry_classification`: global 9-parameter necessity and classification on `ℝ`.

## Source correspondence

* `varsym.tex:489–504`: determination of `ζ` `(491)`, `η` `(497)`, and gauge `G` `(503)` from
  the third-order variational symmetry identity along cubic test jets.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma hasDerivAt_iter {k m : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f t) (hm : k + 1 ≤ m) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_of_contDiffAt
    (hf.of_le (by exact_mod_cast hm))).hasDerivAt

private lemma curve1D_const (x : ℝ → ℝ) (s : ℝ) : curve1D x s = fun _ ↦ x s :=
  funext (curve1D_apply x s)

private lemma ev_nhds {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) {f g : ℝ → ℝ}
    (h : ∀ s ∈ I, f s = g s) : f =ᶠ[𝓝 t] g :=
  eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, h⟩

private lemma iter2_mul {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t)
    (hg : ContDiffAt ℝ 2 g t) : iteratedDeriv 2 (fun s ↦ f s * g s) t =
      f t * iteratedDeriv 2 g t + 2 * deriv f t * deriv g t + iteratedDeriv 2 f t * g t := by
  have hm := iteratedDeriv_fun_mul (n := 2) hf hg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self, Nat.sub_self] at hm
  rw [hm]; norm_num

private lemma iter3_mul {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 3 f t)
    (hg : ContDiffAt ℝ 3 g t) : iteratedDeriv 3 (fun s ↦ f s * g s) t =
      f t * iteratedDeriv 3 g t + 3 * deriv f t * iteratedDeriv 2 g t +
        3 * iteratedDeriv 2 f t * deriv g t + iteratedDeriv 3 f t * g t := by
  have hm := iteratedDeriv_fun_mul (n := 3) hf hg
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hm
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
    Nat.choose_one_right, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self, Nat.sub_self,
    Nat.choose_succ_self_right] at hm
  rw [hm]; norm_num

private def poly5 (a₅ a₄ a₃ a₂ a₁ a₀ t : ℝ) : ℝ :=
  a₅ * t ^ 5 + a₄ * t ^ 4 + a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀
private lemma poly5_hasDerivAt (a₅ a₄ a₃ a₂ a₁ a₀ t : ℝ) :
    HasDerivAt (poly5 a₅ a₄ a₃ a₂ a₁ a₀)
      (poly5 0 (5 * a₅) (4 * a₄) (3 * a₃) (2 * a₂) a₁ t) t :=
  (((((((hasDerivAt_pow 5 t).const_mul a₅).add ((hasDerivAt_pow 4 t).const_mul a₄)).add
    ((hasDerivAt_pow 3 t).const_mul a₃)).add ((hasDerivAt_pow 2 t).const_mul a₂)).add
    ((hasDerivAt_id' t).const_mul a₁)).add_const a₀).congr_deriv (by simp only [poly5]; ring)
private lemma poly5_deriv (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    deriv (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 (5 * a₅) (4 * a₄) (3 * a₃) (2 * a₂) a₁ :=
  funext fun t ↦ (poly5_hasDerivAt a₅ a₄ a₃ a₂ a₁ a₀ t).deriv
private lemma poly5_iter2 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 2 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) =
      poly5 0 0 (20 * a₅) (12 * a₄) (6 * a₃) (2 * a₂) := funext fun t ↦ by
  rw [iteratedDeriv_succ, iteratedDeriv_one, poly5_deriv, poly5_deriv]; simp only [poly5]; ring
private lemma poly5_iter3 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 3 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 0 0 (60 * a₅) (24 * a₄) (6 * a₃) :=
  funext fun t ↦ by rw [iteratedDeriv_succ, poly5_iter2, poly5_deriv]; simp only [poly5]; ring
private lemma poly5_iter4 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 4 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 0 0 0 (120 * a₅) (24 * a₄) :=
  funext fun t ↦ by rw [iteratedDeriv_succ, poly5_iter3, poly5_deriv]; simp only [poly5]; ring
private lemma poly5_iter5 (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    iteratedDeriv 5 (poly5 a₅ a₄ a₃ a₂ a₁ a₀) = poly5 0 0 0 0 0 (120 * a₅) :=
  funext fun t ↦ by rw [iteratedDeriv_succ, poly5_iter4, poly5_deriv]; simp only [poly5]; ring

private lemma eq_zero_of_quad {A B C : ℝ} (h : ∀ a : ℝ, A * a ^ 2 + B * a + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); norm_num at h0 h1 hm1
  exact ⟨by linarith, by linarith, h0⟩

private lemma eq_of_hasDerivAt_univ {f g : ℝ → ℝ}
    (h : ∀ v, HasDerivAt (fun u ↦ f u - g u) 0 v) (v₀ : ℝ) : f v₀ = g v₀ + (f 0 - g 0) := by
  linarith [isOpen_univ.is_const_of_deriv_eq_zero convex_univ.isPreconnected (fun v _ ↦
    (h v).differentiableAt.differentiableWithinAt) (fun v _ ↦ (h v).deriv) (x := v₀) (y := 0)
    trivial trivial]

private lemma eq_add_fst_mul_of_partialFst {I : Set ℝ} (hI : IsOpen I) {f : ℝ × ℝ → ℝ}
    (g : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f ((Set.univ : Set ℝ) ×ˢ I))
    (h : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ I, partialFst f p = g p.2) (q₀ : ℝ) {t : ℝ} (ht : t ∈ I) :
    f (q₀, t) = q₀ * g t + f (0, t) := by
  have h0 := eq_of_hasDerivAt_univ (f := fun u ↦ f (u, t)) (g := fun u ↦ u * g t) (fun v ↦
    ((hf.differentiableAt_fst (isOpen_univ.prod hI) le_rfl (p := (v, t))
      ⟨trivial, ht⟩).hasDerivAt.sub ((hasDerivAt_id' v).mul_const (g t))).congr_deriv
      (by rw [← partialFst_def f (v, t), h (v, t) ⟨trivial, ht⟩]; ring)) q₀
  linarith

private lemma deriv_affine_add_fst {F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 1 F Ω) {u₀ t₀ : ℝ} (hp : (u₀, t₀) ∈ Ω) (a b : ℝ) :
    deriv (fun u ↦ a * u + b + F (u, t₀)) u₀ = a + partialFst F (u₀, t₀) :=
  ((((hasDerivAt_id' u₀).const_mul a).add_const b).add
    (hF.differentiableAt_fst hΩ le_rfl hp).hasDerivAt).deriv.trans (by
      rw [← partialFst_def]; ring)

private lemma contDiffOn_succ_of_deriv {k : ℕ} {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f I) (hdf : ContDiffOn ℝ k (deriv f) I) :
    ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f I := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨hf1.differentiableOn one_ne_zero, fun h ↦ absurd h WithTop.coe_ne_top, hdf⟩

private lemma contDiffOn_add_two_of_iter {k : ℕ} {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f I)
    (hdf : ContDiffOn ℝ 1 (iteratedDeriv (k + 1) f) I) :
    ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f I := by
  induction k generalizing f with
  | zero => exact contDiffOn_succ_of_deriv hI hf (by simpa [iteratedDeriv_one] using hdf)
  | succ k ih => exact contDiffOn_succ_of_deriv hI (hf.of_le (by exact_mod_cast (by omega :
      1 ≤ k + 2))) (ih (hf.deriv_of_isOpen hI (by exact_mod_cast (by omega :
        k + 2 ≤ k + 2))) (by simpa [iteratedDeriv_succ'] using hdf))

private lemma exists_poly_of_iteratedDeriv_eq_zero {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hIne : I.Nonempty) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f I) (h0 : ∀ t ∈ I, iteratedDeriv n f t = 0) :
    ∃ a : Fin n → ℝ, ∀ t ∈ I, f t = ∑ k : Fin n, a k * t ^ (k : ℕ) := by
  induction n generalizing f with
  | zero => exact ⟨Fin.elim0, fun t ht ↦ by simpa [iteratedDeriv_zero] using h0 t ht⟩
  | succ n ih =>
    have hf1 : ContDiffOn ℝ 1 f I := hf.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
    have hderiv_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (deriv f) I := by
      rw [Nat.cast_add, Nat.cast_one] at hf; exact hf.deriv_of_isOpen hI le_rfl
    obtain ⟨b, hb⟩ := ih hderiv_cd fun t ht ↦ by rw [← iteratedDeriv_succ']; exact h0 t ht
    let g : ℝ → ℝ := fun t ↦ ∑ k : Fin n, b k / ((k : ℕ) + 1 : ℝ) * t ^ ((k : ℕ) + 1)
    have hg : ∀ t, HasDerivAt g (∑ k : Fin n, b k * t ^ (k : ℕ)) t := fun t ↦
      HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pow ((k : ℕ) + 1) t).const_mul
        (b k / ((k : ℕ) + 1 : ℝ))).congr_deriv (by
          have hne : ((k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp)
    obtain ⟨t₀, ht₀⟩ := hIne
    have hconst : ∀ t ∈ I, f t - g t = f t₀ - g t₀ := fun t ht ↦
      hI.is_const_of_deriv_eq_zero (f := fun s ↦ f s - g s) hIc (fun s hs ↦ ((hf1.contDiffAt
        (hI.mem_nhds hs)).differentiableAt one_ne_zero).fun_sub
        (hg s).differentiableAt |>.differentiableWithinAt) (fun s hs ↦
          (((hf1.contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt.fun_sub
            (hg s)).deriv.trans (by rw [hb s hs, sub_self]; rfl)) ht ht₀
    refine ⟨Fin.cons (f t₀ - g t₀) fun k ↦ b k / ((k : ℕ) + 1 : ℝ), fun t ht ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
    linarith [hconst t ht]

private lemma deriv_comp_graph_eventually {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) {x : ℝ → ℝ} {t : ℝ} (ht : (x t, t) ∈ Ω) (hx : ContDiffAt ℝ 1 x t) :
    deriv (fun r ↦ F (x r, r)) =ᶠ[𝓝 t]
      fun s ↦ deriv x s * partialFst F (x s, s) + partialSnd F (x s, s) := by
  filter_upwards [(hx.continuousAt.prodMk continuous_id.continuousAt).preimage_mem_nhds
    (hΩ.mem_nhds ht), hx.eventually (by simp)] with s hsΩ hxs
  simpa [smul_eq_mul] using (hasDerivAt_comp_curve hΩ hF hsΩ
    (hxs.differentiableAt one_ne_zero).hasDerivAt (hasDerivAt_id' s)).deriv

private lemma iteratedDeriv_two_comp_graph_left {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ω) {x : ℝ → ℝ} {t : ℝ}
    (ht : (x t, t) ∈ Ω) (hx : ContDiffAt ℝ 2 x t) :
    iteratedDeriv 2 (fun s ↦ F (x s, s)) t = iteratedDeriv 2 x t * partialFst F (x t, t) +
      deriv x t ^ 2 * partialFst (partialFst F) (x t, t) + 2 * deriv x t *
      partialFst (partialSnd F) (x t, t) + partialSnd (partialSnd F) (x t, t) := by
  have hx0 := (hx.differentiableAt (by norm_num)).hasDerivAt
  have hfst := hasDerivAt_comp_curve hΩ (hF.partialFst hΩ) ht hx0 (hasDerivAt_id' t)
  have hsnd := hasDerivAt_comp_curve hΩ (hF.partialSnd hΩ) ht hx0 (hasDerivAt_id' t)
  simp only [smul_eq_mul, one_mul] at hfst hsnd
  have hx1 : HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iter (k := 1) hx le_rfl
  rw [iteratedDeriv_succ, iteratedDeriv_one, (deriv_comp_graph_eventually hΩ (hF.of_le one_le_two)
    ht (hx.of_le one_le_two)).deriv_eq, ((hx1.fun_mul hfst).fun_add hsnd).deriv,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hF ht]; ring

private noncomputable def gd2 (F : ℝ × ℝ → ℝ) (q₀ v₀ a₀ t₀ : ℝ) : ℝ :=
  a₀ * partialFst F (q₀, t₀) + v₀ ^ 2 * partialFst (partialFst F) (q₀, t₀) +
    2 * v₀ * partialFst (partialSnd F) (q₀, t₀) + partialSnd (partialSnd F) (q₀, t₀)
private noncomputable def gd3 (F : ℝ × ℝ → ℝ) (q₀ v₀ a₀ t₀ : ℝ) : ℝ :=
  2 * a₀ * (v₀ * partialFst (partialFst F) (q₀, t₀) + partialSnd (partialFst F) (q₀, t₀)) +
    v₀ * gd2 (partialFst F) q₀ v₀ a₀ t₀ + gd2 (partialSnd F) q₀ v₀ a₀ t₀

private lemma iteratedDeriv_three_comp_graph_left {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 3 F Ω) {x : ℝ → ℝ} {t : ℝ}
    (ht : (x t, t) ∈ Ω) (hx : ContDiffAt ℝ 3 x t) :
    iteratedDeriv 3 (fun s ↦ F (x s, s)) t = iteratedDeriv 3 x t * partialFst F (x t, t) +
      gd3 F (x t) (deriv x t) (iteratedDeriv 2 x t) t := by
  have hF3 : ContDiffOn ℝ (2 + 1) F Ω := (show (3 : WithTop ℕ∞) = 2 + 1 by norm_num) ▸ hF
  have hF1 := hF3.partialFst hΩ; have hF2 := hF3.partialSnd hΩ
  have hdx_cd : ContDiffAt ℝ 2 (deriv x) t := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_of_add (k := 1) (m := 2) hx
  have hF1_cd : ContDiffAt ℝ 2 (fun s ↦ partialFst F (x s, s)) t :=
    (hF1.contDiffAt (hΩ.mem_nhds ht)).comp₂ (hx.of_le (by norm_num)) contDiffAt_id
  have hF2_cd : ContDiffAt ℝ 2 (fun s ↦ partialSnd F (x s, s)) t :=
    (hF2.contDiffAt (hΩ.mem_nhds ht)).comp₂ (hx.of_le (by norm_num)) contDiffAt_id
  have h3 : iteratedDeriv 2 (deriv x) t = iteratedDeriv 3 x t :=
    congrFun (iteratedDeriv_succ' (n := 2) (f := x)).symm t
  have h2 : deriv (deriv x) t = iteratedDeriv 2 x t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hd1 : deriv (fun s ↦ partialFst F (x s, s)) t =
      deriv x t * partialFst (partialFst F) (x t, t) + partialSnd (partialFst F) (x t, t) := by
    simpa [smul_eq_mul] using (hasDerivAt_comp_curve hΩ (hF1.of_le one_le_two) ht
      ((hx.of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt (hasDerivAt_id' t)).deriv
  rw [iteratedDeriv_succ', (deriv_comp_graph_eventually hΩ (hF.of_le (by norm_num)) ht
    (hx.of_le (by norm_num))).iteratedDeriv_eq, iteratedDeriv_fun_add (hdx_cd.mul hF1_cd) hF2_cd,
    iter2_mul hdx_cd hF1_cd, h3, h2, hd1,
    iteratedDeriv_two_comp_graph_left hΩ hF1 ht (hx.of_le (by norm_num)),
    iteratedDeriv_two_comp_graph_left hΩ hF2 ht (hx.of_le (by norm_num))]
  simp only [gd3, gd2]; ring

private def thirdOrderJet3 (x₀ x₁ x₂ : ℝ) : Fin 3 → Fin 1 → ℝ :=
  ![fun _ ↦ x₀, fun _ ↦ x₁, fun _ ↦ x₂]
private lemma contDiff_thirdOrderJet3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁) (h₂ : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun p ↦ thirdOrderJet3 (f₀ p) (f₁ p) (f₂ p)) :=
  contDiff_pi.2 fun k ↦ contDiff_pi.2 fun _ ↦ by
    fin_cases k <;> simp only [thirdOrderJet3] <;> [exact h₀; exact h₁; exact h₂]
private lemma jetTrunc_jetVec_curve1D_3 (x : ℝ → ℝ) (s : ℝ) :
    jetTrunc 3 (jetVec 3 (curve1D x) s) =
      thirdOrderJet3 (x s) (deriv x s) (iteratedDeriv 2 x s) :=
  by ext k i; fin_cases k <;> fin_cases i <;>
    simp [thirdOrderJet3, jetTrunc_apply, jetVec_apply, curve1D_apply]
private lemma patchJet_thirdOrderJet3 (x₀ x₁ x₂ u : ℝ) :
    patchJet (thirdOrderJet3 x₀ x₁ x₂) 0 0 u = thirdOrderJet3 u x₁ x₂ ∧
    patchJet (thirdOrderJet3 x₀ x₁ x₂) 1 0 u = thirdOrderJet3 x₀ u x₂ ∧
    patchJet (thirdOrderJet3 x₀ x₁ x₂) 2 0 u = thirdOrderJet3 x₀ x₁ u :=
  ⟨by ext k i; fin_cases k <;> fin_cases i <;> simp [thirdOrderJet3, patchJet_apply],
   by ext k i; fin_cases k <;> fin_cases i <;> simp [thirdOrderJet3, patchJet_apply],
   by ext k i; fin_cases k <;> fin_cases i <;> simp [thirdOrderJet3, patchJet_apply]⟩
private noncomputable def cubicPoly (q₀ v₀ a₀ j₀ t₀ t : ℝ) : ℝ :=
  q₀ + v₀ * (t - t₀) + a₀ * (t - t₀) ^ 2 / 2 + j₀ * (t - t₀) ^ 3 / 6
private lemma contDiff_cubicPoly (q₀ v₀ a₀ j₀ t₀ : ℝ) :
    ContDiff ℝ ⊤ (cubicPoly q₀ v₀ a₀ j₀ t₀) := by
  change ContDiff ℝ ⊤ (fun t ↦ q₀ + v₀ * (t - t₀) + a₀ * (t - t₀) ^ 2 / 2 +
    j₀ * (t - t₀) ^ 3 / 6); fun_prop
private lemma cubicPoly_derivs (q₀ v₀ a₀ j₀ t₀ : ℝ) :
    cubicPoly q₀ v₀ a₀ j₀ t₀ t₀ = q₀ ∧ deriv (cubicPoly q₀ v₀ a₀ j₀ t₀) t₀ = v₀ ∧
      iteratedDeriv 2 (cubicPoly q₀ v₀ a₀ j₀ t₀) t₀ = a₀ ∧
      iteratedDeriv 3 (cubicPoly q₀ v₀ a₀ j₀ t₀) t₀ = j₀ := by
  have heq : cubicPoly q₀ v₀ a₀ j₀ t₀ = fun t ↦ poly5 0 0 (j₀ / 6) (a₀ / 2) v₀ q₀ (t - t₀) :=
    funext fun t ↦ by simp only [cubicPoly, poly5]; ring
  rw [heq]; refine ⟨by simp [poly5], ?_, ?_, ?_⟩
  · rw [deriv_comp_sub_const, poly5_deriv]; simp [poly5]
  · rw [iteratedDeriv_comp_sub_const, poly5_iter2]; simp [poly5]; ring
  · rw [iteratedDeriv_comp_sub_const, poly5_iter3]; simp [poly5]; ring

private lemma deriv_gauge_cubic {G : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) ((Set.univ : Set (Fin 3 → Fin 1 → ℝ)) ×ˢ I))
    {q₀ v₀ a₀ j₀ t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    deriv (fun s ↦ G (jetTrunc 3 (jetVec 3 (curve1D (cubicPoly q₀ v₀ a₀ j₀ t₀)) s)) s) t₀ =
      timePartial G (thirdOrderJet3 q₀ v₀ a₀) t₀ +
        jetPartial G 0 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ * v₀ +
        jetPartial G 1 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ * a₀ +
        jetPartial G 2 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ * j₀ := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := cubicPoly_derivs q₀ v₀ a₀ j₀ t₀
  have hcx : ContDiffAt ℝ 4 (curve1D (cubicPoly q₀ v₀ a₀ j₀ t₀)) t₀ :=
    contDiffAt_curve1D ((contDiff_cubicPoly q₀ v₀ a₀ j₀ t₀).contDiffAt.of_le le_top)
  have hJ3 : thirdOrderJet3 q₀ v₀ a₀ =
      jetTrunc 3 (jetVec 3 (curve1D (cubicPoly q₀ v₀ a₀ j₀ t₀)) t₀) := by
    rw [jetTrunc_jetVec_curve1D_3, hx0, hx1, hx2]
  have hGL := ((hG.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht₀⟩)
    (x := (thirdOrderJet3 q₀ v₀ a₀, t₀))).of_le one_le_two).differentiableAt
    one_ne_zero |>.hasFDerivAt
  rw [hJ3] at hGL
  have hGd := (hasDerivAt_jet_comp hGL (hasDerivAt_jetTrunc_jetVec hcx)).deriv
  rw [Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, ← hJ3] at hGd
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add, iteratedDeriv_one,
    curve1D_apply, hx1, hx2, hx3] at hGd
  rw [hGd]; ring

section ThirdOrderClassification

/-- Full 9-parameter necessity and symmetry classification on any nonempty open convex interval
`I`. -/
theorem thirdOrderSymmetry_classification_on {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hIne : I.Nonempty) {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)} {ζ : (Fin 1 → ℝ) → ℝ → ℝ}
    {G : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiffOn ℝ 3 (Function.uncurry fun q s ↦ η q s) ((Set.univ : Set (Fin 1 → ℝ)) ×ˢ I))
    (hζ : ContDiffOn ℝ 3 (Function.uncurry ζ) ((Set.univ : Set (Fin 1 → ℝ)) ×ˢ I))
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) ((Set.univ : Set (Fin 3 → Fin 1 → ℝ)) ×ˢ I))
    (hSym : ∀ q₀ v₀ a₀ j₀ t₀, t₀ ∈ I →
      VariationalSymmetryCondHigh 3 thirdOrderLagrangian η ζ G I
        (curve1D fun t ↦ q₀ + v₀ * (t - t₀) + a₀ * (t - t₀) ^ 2 / 2 + j₀ * (t - t₀) ^ 3 / 6)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ,
      (∀ q : Fin 1 → ℝ, ∀ t ∈ I, ζ q t = thirdOrderZeta c₁ c₂ c₃ q t) ∧
      (∀ q : Fin 1 → ℝ, ∀ t ∈ I, η q t = thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ q t) ∧
      (∀ J : Fin 3 → Fin 1 → ℝ, ∀ t ∈ I, G J t = thirdOrderGauge c₁ c₄ c₅ c₆ J t + c₀) := by
  let ηp : ℝ × ℝ → ℝ := fun p ↦ η (fun _ ↦ p.1) p.2 0
  let ζp : ℝ × ℝ → ℝ := fun p ↦ ζ (fun _ ↦ p.1) p.2
  let Ω : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ I; have hΩ : IsOpen Ω := isOpen_univ.prod hI
  have hpl : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ ((fun _ : Fin 1 ↦ p.1), p.2)) Ω :=
    ((contDiff_pi.2 fun _ ↦ contDiff_fst).prodMk contDiff_snd).contDiffOn
  have hηp_cd : ContDiffOn ℝ 3 ηp Ω := ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp_contDiffOn hη).comp (hpl.of_le le_top)
    fun _ h ↦ ⟨trivial, h.2⟩
  have hζp_cd : ContDiffOn ℝ 3 ζp Ω := hζ.comp (hpl.of_le le_top) fun _ h ↦ ⟨trivial, h.2⟩
  have hs0 : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ ((0 : ℝ), t)) I := contDiffOn_const.prodMk contDiffOn_id
  have hGcdAt : ∀ J {t}, t ∈ I → ContDiffAt ℝ 2 (Function.uncurry G) (J, t) := fun J {_} ht ↦
    hG.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht⟩)
  have hStep1 (q₀ v₀ a₀ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
      (partialFst ηp (q₀, t₀) - (7 / 2 : ℝ) * v₀ * partialFst ζp (q₀, t₀) -
        (5 / 2 : ℝ) * partialSnd ζp (q₀, t₀) = 0) ∧
      (timePartial G (thirdOrderJet3 q₀ v₀ a₀) t₀ + jetPartial G 0 0 (thirdOrderJet3 q₀ v₀ a₀) t₀
        * v₀ + jetPartial G 1 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ * a₀ = 0) := by
    have hq := eq_zero_of_quad
      (A := partialFst ηp (q₀, t₀) - (7 / 2 : ℝ) * v₀ * partialFst ζp (q₀, t₀) -
        (5 / 2 : ℝ) * partialSnd ζp (q₀, t₀))
      (B := gd3 ηp q₀ v₀ a₀ t₀ - 3 * a₀ * gd2 ζp q₀ v₀ a₀ t₀ - v₀ * gd3 ζp q₀ v₀ a₀ t₀ -
        jetPartial G 2 0 (thirdOrderJet3 q₀ v₀ a₀) t₀)
      (C := -(timePartial G (thirdOrderJet3 q₀ v₀ a₀) t₀ +
        jetPartial G 0 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ * v₀ +
        jetPartial G 1 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ * a₀)) fun j₀ ↦ by
      let x := cubicPoly q₀ v₀ a₀ j₀ t₀
      have hx_cd : ContDiff ℝ ⊤ x := contDiff_cubicPoly q₀ v₀ a₀ j₀ t₀
      obtain ⟨hx0, hx1, hx2, hx3⟩ := cubicPoly_derivs q₀ v₀ a₀ j₀ t₀
      change x t₀ = q₀ at hx0; change deriv x t₀ = v₀ at hx1
      change iteratedDeriv 2 x t₀ = a₀ at hx2; change iteratedDeriv 3 x t₀ = j₀ at hx3
      have hcond := (variationalSymmetryCondHigh_iff 3 thirdOrderLagrangian η ζ G I
        (curve1D x)).mp (hSym q₀ v₀ a₀ j₀ t₀ ht₀) t₀ ht₀
      rw [variationalSymmetryLHS_thirdOrderLagrangian_of_contDiffAt
        (hη.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht₀⟩))
        (hζ.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht₀⟩))
        (hx_cd.contDiffAt.of_le le_top)] at hcond; simp only [curve1D_const] at hcond
      have hζ1' : deriv (fun s ↦ ζp (x s, s)) t₀ =
          v₀ * partialFst ζp (q₀, t₀) + partialSnd ζp (q₀, t₀) := by
        simpa [smul_eq_mul, hx0, hx1] using (hasDerivAt_comp_curve hΩ (hζp_cd.of_le (by norm_num))
          ⟨trivial, ht₀⟩ (hx_cd.differentiable (by simp) t₀).hasDerivAt (hasDerivAt_id' t₀)).deriv
      have hζ2' : iteratedDeriv 2 (fun s ↦ ζp (x s, s)) t₀ = gd2 ζp q₀ v₀ a₀ t₀ := by
        rw [iteratedDeriv_two_comp_graph_left hΩ (hζp_cd.of_le (by norm_num)) ⟨trivial, ht₀⟩
          (hx_cd.contDiffAt.of_le le_top), hx0, hx1, hx2]; simp [gd2]
      have hζ3' : iteratedDeriv 3 (fun s ↦ ζp (x s, s)) t₀ =
          j₀ * partialFst ζp (q₀, t₀) + gd3 ζp q₀ v₀ a₀ t₀ := by
        rw [iteratedDeriv_three_comp_graph_left hΩ hζp_cd ⟨trivial, ht₀⟩
          (hx_cd.contDiffAt.of_le le_top), hx0, hx1, hx2, hx3]
      have hη3' : iteratedDeriv 3 (fun s ↦ ηp (x s, s)) t₀ =
          j₀ * partialFst ηp (q₀, t₀) + gd3 ηp q₀ v₀ a₀ t₀ := by
        rw [iteratedDeriv_three_comp_graph_left hΩ hηp_cd ⟨trivial, ht₀⟩
          (hx_cd.contDiffAt.of_le le_top), hx0, hx1, hx2, hx3]
      change iteratedDeriv 3 x t₀ * (iteratedDeriv 3 (fun s ↦ ηp (x s, s)) t₀ -
        3 * iteratedDeriv 2 x t₀ * iteratedDeriv 2 (fun s ↦ ζp (x s, s)) t₀ -
        deriv x t₀ * iteratedDeriv 3 (fun s ↦ ζp (x s, s)) t₀) -
        5 / 2 * iteratedDeriv 3 x t₀ ^ 2 * deriv (fun s ↦ ζp (x s, s)) t₀ = _ at hcond
      rw [hζ1', hζ2', hζ3', hη3', hx1, hx2, hx3, deriv_gauge_cubic hI hG ht₀] at hcond; linarith
    exact ⟨hq.1, by linarith [hq.2.2]⟩
  have hζ_fst : ∀ p ∈ Ω, partialFst ζp p = 0 := fun ⟨q₀, t₀⟩ ⟨_, ht₀⟩ ↦ by
    linarith [(hStep1 q₀ 0 0 ht₀).1, (hStep1 q₀ 1 0 ht₀).1]
  let Z : ℝ → ℝ := fun t ↦ ζp (0, t); let A : ℝ → ℝ := fun t ↦ ηp (0, t)
  have hζ_eq : ∀ q₀, ∀ t ∈ I, ζp (q₀, t) = Z t := fun q₀ t ht ↦ eq_of_partialFst_eq_zero
    isOpen_univ convex_univ hI (hζp_cd.of_le (by norm_num)) (fun p hp ↦ hζ_fst p hp)
    trivial trivial ht
  have hZ_cd3 : ContDiffOn ℝ 3 Z I := hζp_cd.comp (hs0.of_le le_top) fun t ht ↦ ⟨trivial, ht⟩
  have hA_cd3 : ContDiffOn ℝ 3 A I := hηp_cd.comp (hs0.of_le le_top) fun t ht ↦ ⟨trivial, ht⟩
  have hsnd_Z : EqOn (partialSnd ζp) (fun p ↦ deriv Z p.2) Ω := fun ⟨q₀, t₀⟩ ⟨_, ht₀⟩ ↦ by
    rw [partialSnd_def]; exact (ev_nhds hI ht₀ (hζ_eq q₀)).deriv_eq
  have hη_fst : ∀ p ∈ Ω, partialFst ηp p = 5 / 2 * deriv Z p.2 := fun ⟨q₀, t₀⟩ ⟨_, ht₀⟩ ↦ by
    have h0 := (hStep1 q₀ 0 0 ht₀).1; rw [hζ_fst (q₀, t₀) ⟨trivial, ht₀⟩, hsnd_Z ⟨trivial, ht₀⟩]
      at h0; linarith
  have hη_eq : ∀ q₀, ∀ t ∈ I, ηp (q₀, t) = 5 / 2 * q₀ * deriv Z t + A t := fun q₀ t ht ↦ by
    linarith [eq_add_fst_mul_of_partialFst hI (fun s ↦ 5 / 2 * deriv Z s)
      (hηp_cd.of_le (by norm_num)) (fun p hp ↦ hη_fst p hp) q₀ ht]
  have hdZ_cd3 : ContDiffOn ℝ 3 (deriv Z) I := ((contDiffOn_const (c := (2 / 5 : ℝ))).mul
    ((hηp_cd.comp ((contDiffOn_const (c := (1 : ℝ))).prodMk contDiffOn_id) fun t ht ↦
      ⟨trivial, ht⟩).sub hA_cd3)).congr fun t ht ↦ by
    rw [Function.comp_apply, id_eq, hη_eq 1 t ht]; ring
  have hZ_cd4 : ContDiffOn ℝ 4 Z I :=
    contDiffOn_succ_of_deriv hI (hZ_cd3.of_le (by norm_num)) hdZ_cd3
  have hG_x2 : ∀ q₀ v₀ a₀, ∀ t ∈ I, jetPartial G 2 0 (thirdOrderJet3 q₀ v₀ a₀) t =
      9 / 2 * a₀ * iteratedDeriv 2 Z t + 13 / 2 * v₀ * iteratedDeriv 3 Z t +
        5 / 2 * q₀ * iteratedDeriv 4 Z t + iteratedDeriv 3 A t := by
    intro q₀ v₀ a₀ t₀ ht₀; let x := cubicPoly q₀ v₀ a₀ 1 t₀
    have hx_cd : ContDiff ℝ ⊤ x := contDiff_cubicPoly q₀ v₀ a₀ 1 t₀
    obtain ⟨hx0, hx1, hx2, hx3⟩ := cubicPoly_derivs q₀ v₀ a₀ 1 t₀
    change x t₀ = q₀ at hx0; change deriv x t₀ = v₀ at hx1
    change iteratedDeriv 2 x t₀ = a₀ at hx2; change iteratedDeriv 3 x t₀ = 1 at hx3
    have hcond := (variationalSymmetryCondHigh_iff 3 thirdOrderLagrangian η ζ G I
      (curve1D x)).mp (hSym q₀ v₀ a₀ 1 t₀ ht₀) t₀ ht₀
    have hζ_ev : (fun s ↦ ζ (curve1D x s) s) =ᶠ[𝓝 t₀] Z := ev_nhds hI ht₀ fun s hs ↦ by
      rw [curve1D_const]; exact hζ_eq (x s) s hs
    have hη_ev : (fun s ↦ η (curve1D x s) s 0) =ᶠ[𝓝 t₀]
        fun s ↦ (5 / 2 : ℝ) * (x s * deriv Z s) + A s := ev_nhds hI ht₀ fun s hs ↦ by
      rw [curve1D_const]; change ηp (x s, s) = _; rw [hη_eq (x s) s hs]; ring
    have hη3_val : iteratedDeriv 3 (fun s ↦ η (curve1D x s) s 0) t₀ =
        5 / 2 * (iteratedDeriv 3 x t₀ * deriv Z t₀ +
          3 * iteratedDeriv 2 x t₀ * iteratedDeriv 2 Z t₀ +
          3 * deriv x t₀ * iteratedDeriv 3 Z t₀ + x t₀ * iteratedDeriv 4 Z t₀) +
          iteratedDeriv 3 A t₀ := by
      have hm := iter3_mul (hx_cd.contDiffAt.of_le (by norm_num)) (hdZ_cd3.contDiffAt
        (hI.mem_nhds ht₀))
      rw [hη_ev.iteratedDeriv_eq, iteratedDeriv_fun_add (contDiffAt_const.mul
        ((hx_cd.contDiffAt.of_le (by norm_num)).mul (hdZ_cd3.contDiffAt (hI.mem_nhds ht₀))))
        (hA_cd3.contDiffAt (hI.mem_nhds ht₀)), iteratedDeriv_const_mul_field, hm,
        show deriv (deriv Z) t₀ = iteratedDeriv 2 Z t₀ by simp [iteratedDeriv_succ],
        congrFun (iteratedDeriv_succ' (n := 2) (f := Z)).symm t₀,
        congrFun (iteratedDeriv_succ' (n := 3) (f := Z)).symm t₀]; ring
    rw [variationalSymmetryLHS_thirdOrderLagrangian_of_contDiffAt
      (hη.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht₀⟩))
      (hζ.contDiffAt ((isOpen_univ.prod hI).mem_nhds ⟨trivial, ht₀⟩))
      (hx_cd.contDiffAt.of_le le_top), hη3_val, hζ_ev.deriv_eq, hζ_ev.iteratedDeriv_eq 2,
      hζ_ev.iteratedDeriv_eq 3, deriv_gauge_cubic hI hG ht₀, hx0, hx1, hx2, hx3,
      (hStep1 q₀ v₀ a₀ ht₀).2, zero_add] at hcond; linarith
  have hd3A_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 3 A) I := (hI.contDiffOn_iff.mpr fun t ht ↦
    (contDiffAt_jetPartial (m := 1) (hGcdAt (thirdOrderJet3 0 0 0) ht) 2 0).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).congr fun t ht ↦ by
    dsimp; rw [hG_x2 0 0 0 t ht]; ring
  have hA_cd4 : ContDiffOn ℝ 4 A I := contDiffOn_add_two_of_iter hI hA_cd3 hd3A_cd1
  have hd4Z_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 4 Z) I :=
    ((contDiffOn_const (c := (2 / 5 : ℝ))).mul ((hI.contDiffOn_iff.mpr fun t ht ↦
      (contDiffAt_jetPartial (m := 1) (hGcdAt (thirdOrderJet3 1 0 0) ht) 2 0).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).sub hd3A_cd1)).congr fun t ht ↦ by
      dsimp; rw [hG_x2 1 0 0 t ht]; ring
  have hZ_cd5 : ContDiffOn ℝ 5 Z I := contDiffOn_add_two_of_iter hI hZ_cd4 hd4Z_cd1
  have hG_formula_raw : ∀ q₀ v₀ a₀, ∀ t ∈ I, G (thirdOrderJet3 q₀ v₀ a₀) t =
      9 / 4 * a₀ ^ 2 * iteratedDeriv 2 Z t + a₀ * (13 / 2 * v₀ * iteratedDeriv 3 Z t +
        5 / 2 * q₀ * iteratedDeriv 4 Z t + iteratedDeriv 3 A t) +
        G (thirdOrderJet3 q₀ v₀ 0) t := fun q₀ v₀ a₀ t ht ↦ by
    let p : ℝ → ℝ := fun u ↦ 9 / 4 * u ^ 2 * iteratedDeriv 2 Z t +
      u * (13 / 2 * v₀ * iteratedDeriv 3 Z t + 5 / 2 * q₀ * iteratedDeriv 4 Z t +
        iteratedDeriv 3 A t)
    have h := eq_of_hasDerivAt_univ (f := fun u ↦ G (thirdOrderJet3 q₀ v₀ u) t) (g := p)
      fun v ↦ by
      have harg := (contDiff_thirdOrderJet3 (contDiff_const (c := q₀))
        (contDiff_const (c := v₀)) contDiff_id).prodMk (contDiff_const (c := t))
      have hdiff : DifferentiableAt ℝ
          (Function.uncurry G ∘ fun u ↦ (thirdOrderJet3 q₀ v₀ u, t)) v :=
        DifferentiableAt.comp v (((hGcdAt (thirdOrderJet3 q₀ v₀ v) ht).of_le
          one_le_two).differentiableAt one_ne_zero) (harg.differentiable (by simp) v)
      have hGd : HasDerivAt (fun u ↦ G (thirdOrderJet3 q₀ v₀ u) t)
          (jetPartial G 2 0 (thirdOrderJet3 q₀ v₀ v) t) v := by
        rw [jetPartial_def, show (fun u ↦ G (patchJet (thirdOrderJet3 q₀ v₀ v) 2 0 u) t) =
            fun u ↦ G (thirdOrderJet3 q₀ v₀ u) t from
            funext fun u ↦ by rw [(patchJet_thirdOrderJet3 q₀ v₀ v u).2.2]]
        exact hdiff.hasDerivAt
      let c : ℝ := 13 / 2 * v₀ * iteratedDeriv 3 Z t + 5 / 2 * q₀ * iteratedDeriv 4 Z t +
        iteratedDeriv 3 A t
      have hpd := (((hasDerivAt_pow 2 v).const_mul (9 / 4 : ℝ)).mul_const
        (iteratedDeriv 2 Z t)).fun_add ((hasDerivAt_id' v).mul_const c)
      exact (hGd.fun_sub hpd).congr_deriv (by rw [hG_x2 q₀ v₀ v t ht]; dsimp [c]; norm_num; ring)
    have h0 := h a₀; dsimp only [p] at h0; linarith
  let Bx₀ : ℝ → ℝ × ℝ → ℝ := fun v₀ p ↦ G (thirdOrderJet3 p.1 v₀ 0) p.2
  let Bx₁ : ℝ → ℝ × ℝ → ℝ := fun q₀ p ↦ G (thirdOrderJet3 q₀ p.1 0) p.2
  have hBcd : ∀ f₀ f₁ : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f₀ → ContDiff ℝ ⊤ f₁ →
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ G (thirdOrderJet3 (f₀ p) (f₁ p) 0) p.2) Ω :=
    fun _ _ hf₀ hf₁ ↦ hG.comp (((contDiff_thirdOrderJet3 hf₀ hf₁ contDiff_const).prodMk
      contDiff_snd).contDiffOn.of_le le_top) fun _ hp ↦ ⟨trivial, hp.2⟩
  have hBx₀_cd2 := fun v₀ ↦ hBcd Prod.fst (fun _ ↦ v₀) contDiff_fst contDiff_const
  have hBx₁_cd2 := fun q₀ ↦ hBcd (fun _ ↦ q₀) Prod.fst contDiff_const contDiff_fst
  have hStep1_diff (q₀ v₀ a₀ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
      9 / 4 * a₀ ^ 2 * iteratedDeriv 3 Z t₀ + a₀ * (13 / 2 * v₀ * iteratedDeriv 4 Z t₀ +
        5 / 2 * q₀ * iteratedDeriv 5 Z t₀ + iteratedDeriv 4 A t₀ +
        partialFst (Bx₁ q₀) (v₀, t₀) + 13 / 2 * a₀ * iteratedDeriv 3 Z t₀) +
        (partialSnd (Bx₀ v₀) (q₀, t₀) + v₀ * (5 / 2 * a₀ * iteratedDeriv 4 Z t₀ +
          partialFst (Bx₀ v₀) (q₀, t₀))) = 0 := by
    have h0 := (hStep1 q₀ v₀ a₀ ht₀).2
    have hGx0 : jetPartial G 0 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ =
        5 / 2 * a₀ * iteratedDeriv 4 Z t₀ + partialFst (Bx₀ v₀) (q₀, t₀) := by
      rw [jetPartial_def, show (fun u ↦ G (patchJet (thirdOrderJet3 q₀ v₀ a₀) 0 0 u) t₀) =
          fun u ↦ (5 / 2 * a₀ * iteratedDeriv 4 Z t₀) * u +
            (9 / 4 * a₀ ^ 2 * iteratedDeriv 2 Z t₀ +
              a₀ * (13 / 2 * v₀ * iteratedDeriv 3 Z t₀ + iteratedDeriv 3 A t₀)) +
            Bx₀ v₀ (u, t₀) from
          funext fun u ↦ by rw [(patchJet_thirdOrderJet3 q₀ v₀ a₀ u).1,
            hG_formula_raw u v₀ a₀ t₀ ht₀]; dsimp only [Bx₀]; ring]
      exact deriv_affine_add_fst hΩ ((hBx₀_cd2 v₀).of_le one_le_two) ⟨trivial, ht₀⟩ _ _
    have hGx1 : jetPartial G 1 0 (thirdOrderJet3 q₀ v₀ a₀) t₀ =
        13 / 2 * a₀ * iteratedDeriv 3 Z t₀ + partialFst (Bx₁ q₀) (v₀, t₀) := by
      rw [jetPartial_def, show (fun u ↦ G (patchJet (thirdOrderJet3 q₀ v₀ a₀) 1 0 u) t₀) =
          fun u ↦ (13 / 2 * a₀ * iteratedDeriv 3 Z t₀) * u +
            (9 / 4 * a₀ ^ 2 * iteratedDeriv 2 Z t₀ + a₀ * (5 / 2 * q₀ * iteratedDeriv 4 Z t₀ +
              iteratedDeriv 3 A t₀)) + Bx₁ q₀ (u, t₀) from funext fun u ↦ by
            rw [(patchJet_thirdOrderJet3 q₀ v₀ a₀ u).2.1, hG_formula_raw q₀ u a₀ t₀ ht₀]
            dsimp only [Bx₁]; ring]
      exact deriv_affine_add_fst hΩ ((hBx₁_cd2 q₀).of_le one_le_two) ⟨trivial, ht₀⟩ _ _
    have hGt : timePartial G (thirdOrderJet3 q₀ v₀ a₀) t₀ =
        9 / 4 * a₀ ^ 2 * iteratedDeriv 3 Z t₀ + a₀ * (13 / 2 * v₀ * iteratedDeriv 4 Z t₀ +
          5 / 2 * q₀ * iteratedDeriv 5 Z t₀ + iteratedDeriv 4 A t₀) +
          partialSnd (Bx₀ v₀) (q₀, t₀) := by
      rw [timePartial_def, (ev_nhds hI ht₀ (hG_formula_raw q₀ v₀ a₀)).deriv_eq]
      have hZ2 := hasDerivAt_iter (k := 2) (hZ_cd5.contDiffAt (hI.mem_nhds ht₀)) (by norm_num)
      have hZ3 := hasDerivAt_iter (k := 3) (hZ_cd5.contDiffAt (hI.mem_nhds ht₀)) (by norm_num)
      have hZ4 := hasDerivAt_iter (k := 4) (hZ_cd5.contDiffAt (hI.mem_nhds ht₀)) (by norm_num)
      have hA3 := hasDerivAt_iter (k := 3) (hA_cd4.contDiffAt (hI.mem_nhds ht₀)) (by norm_num)
      have hBt := ((hBx₀_cd2 v₀).of_le one_le_two).differentiableAt_snd hΩ le_rfl
        (p := (q₀, t₀)) ⟨trivial, ht₀⟩ |>.hasDerivAt
      exact (((hZ2.const_mul (9 / 4 * a₀ ^ 2)).add
        ((((hZ3.const_mul (13 / 2 * v₀)).add (hZ4.const_mul (5 / 2 * q₀))).add hA3).const_mul
          a₀)).add hBt).deriv.trans (by rw [partialSnd_def])
    rw [hGx0, hGx1, hGt] at h0; linarith
  have hZ3_0 : ∀ t ∈ I, iteratedDeriv 3 Z t = 0 := fun t₀ ht₀ ↦ by
    have ⟨h, _⟩ := eq_zero_of_quad (A := 35 / 4 * iteratedDeriv 3 Z t₀)
      (B := iteratedDeriv 4 A t₀ + partialFst (Bx₁ 0) (0, t₀))
      (C := partialSnd (Bx₀ 0) (0, t₀)) fun a₀ ↦ by linarith [hStep1_diff 0 0 a₀ ht₀]
    linarith
  have hZ4_0 : ∀ t ∈ I, iteratedDeriv 4 Z t = 0 := fun t ht ↦ by
    rw [iteratedDeriv_succ, (ev_nhds hI ht hZ3_0).deriv_eq, deriv_const]
  have hZ5_0 : ∀ t ∈ I, iteratedDeriv 5 Z t = 0 := fun t ht ↦ by
    rw [iteratedDeriv_succ, (ev_nhds hI ht hZ4_0).deriv_eq, deriv_const]
  have hB_x1 : ∀ q₀ v₀, ∀ t ∈ I, partialFst (Bx₁ q₀) (v₀, t) = -iteratedDeriv 4 A t :=
    fun q₀ v₀ t₀ ht₀ ↦ by
      have ⟨_, hB, _⟩ := eq_zero_of_quad (A := 0)
        (B := iteratedDeriv 4 A t₀ + partialFst (Bx₁ q₀) (v₀, t₀))
        (C := partialSnd (Bx₀ v₀) (q₀, t₀) + v₀ * partialFst (Bx₀ v₀) (q₀, t₀)) fun a₀ ↦ by
          have hs := hStep1_diff q₀ v₀ a₀ ht₀
          rw [hZ3_0 t₀ ht₀, hZ4_0 t₀ ht₀, hZ5_0 t₀ ht₀] at hs; linarith
      linarith
  have hd4A_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 4 A) I :=
    (((hBx₁_cd2 0).partialFst hΩ).comp (hs0.of_le le_top) fun t ht ↦ ⟨trivial, ht⟩).neg.congr
      fun t ht ↦ by rw [Function.comp_apply, hB_x1 0 0 t ht, neg_neg]
  have hA_cd5 : ContDiffOn ℝ 5 A I := contDiffOn_add_two_of_iter hI hA_cd4 hd4A_cd1
  let C : ℝ × ℝ → ℝ := fun p ↦ G (thirdOrderJet3 p.1 0 0) p.2
  have hC_cd2 : ContDiffOn ℝ 2 C Ω := hBx₀_cd2 0
  have hB_eq_C : ∀ q₀ v₀, ∀ t ∈ I, Bx₀ v₀ (q₀, t) = -v₀ * iteratedDeriv 4 A t + C (q₀, t) :=
    fun q₀ v₀ t ht ↦ by
      have h := eq_add_fst_mul_of_partialFst hI (fun s ↦ -iteratedDeriv 4 A s)
        ((hBx₁_cd2 q₀).of_le one_le_two) (fun ⟨v, s⟩ ⟨_, hs⟩ ↦ hB_x1 q₀ v s hs) v₀ ht
      change Bx₀ v₀ (q₀, t) = v₀ * -iteratedDeriv 4 A t + C (q₀, t) at h; linarith
  have hC_eq : ∀ q₀, ∀ t ∈ I,
      partialSnd C (q₀, t) = 0 ∧ partialFst C (q₀, t) = iteratedDeriv 5 A t := fun q₀ t₀ ht₀ ↦ by
    have hBx_fst : partialFst (Bx₀ 1) (q₀, t₀) = partialFst C (q₀, t₀) := by
      rw [partialFst_congrOn hΩ ⟨trivial, ht₀⟩ (fun p hp ↦ hB_eq_C p.1 1 p.2 hp.2),
        partialFst_def, show (fun x ↦ -1 * iteratedDeriv 4 A t₀ + C (x, t₀)) =
          fun x ↦ 0 * x + (-1 * iteratedDeriv 4 A t₀) + C (x, t₀) from funext fun x ↦ by ring]
      simpa using deriv_affine_add_fst hΩ (hC_cd2.of_le one_le_two) ⟨trivial, ht₀⟩ 0
        (-1 * iteratedDeriv 4 A t₀)
    have hBx_snd : ∀ v₀ : ℝ,
        partialSnd (Bx₀ v₀) (q₀, t₀) = -v₀ * iteratedDeriv 5 A t₀ + partialSnd C (q₀, t₀) :=
      fun v₀ ↦ by
        rw [partialSnd_congrOn hΩ ⟨trivial, ht₀⟩ (fun p hp ↦ hB_eq_C p.1 v₀ p.2 hp.2),
          partialSnd_def]
        have hA4 := hasDerivAt_iter (k := 4) (hA_cd5.contDiffAt (hI.mem_nhds ht₀)) le_rfl
        have hCt := ((hC_cd2.of_le one_le_two).differentiableAt_snd hΩ le_rfl (p := (q₀, t₀))
          ⟨trivial, ht₀⟩).hasDerivAt
        exact (((hA4.const_mul (-v₀)).add hCt).deriv).trans (by rw [← partialSnd_def])
    have h0 := hStep1_diff q₀ 0 0 ht₀; have h1 := hStep1_diff q₀ 1 0 ht₀
    rw [hBx_snd 0] at h0; rw [hBx_snd 1, hBx_fst] at h1; exact ⟨by linarith, by linarith⟩
  have hd5A_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 5 A) I :=
    (((hC_cd2.partialFst hΩ).comp (hs0.of_le le_top) fun t ht ↦ ⟨trivial, ht⟩)).congr
      fun t ht ↦ (hC_eq 0 t ht).2.symm
  have hA_cd6 : ContDiffOn ℝ 6 A I := contDiffOn_add_two_of_iter hI hA_cd5 hd5A_cd1
  have hA6_0 : ∀ t ∈ I, iteratedDeriv 6 A t = 0 := fun t₀ ht₀ ↦ by
    have hp0 : (0, t₀) ∈ Ω := ⟨trivial, ht₀⟩
    have hsymm := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hC_cd2 hp0
    rw [partialFst_congrOn hΩ hp0 (fun p hp ↦ (hC_eq p.1 p.2 hp.2).1),
      partialSnd_congrOn hΩ hp0 (fun p hp ↦ (hC_eq p.1 p.2 hp.2).2),
      partialFst_const, partialSnd_def] at hsymm
    have h6 := (hasDerivAt_iter (k := 5) (hA_cd6.contDiffAt (hI.mem_nhds ht₀)) le_rfl).deriv
    linarith
  obtain ⟨aZ, haZ⟩ := exists_poly_of_iteratedDeriv_eq_zero hI hIc.isPreconnected hIne
    (hZ_cd5.of_le (by norm_num)) hZ3_0
  obtain ⟨aA, haA⟩ := exists_poly_of_iteratedDeriv_eq_zero hI hIc.isPreconnected hIne hA_cd6 hA6_0
  have hZ_poly : ∀ t ∈ I, Z t = poly5 0 0 0 (aZ 2) (aZ 1) (aZ 0) t := fun t ht ↦ by
    rw [haZ t ht, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, poly5]; ring
  have hA_poly : ∀ t ∈ I, A t = poly5 (aA 5) (aA 4) (aA 3) (aA 2) (aA 1) (aA 0) t := fun t ht ↦ by
    rw [haA t ht, Fin.sum_univ_six]
    have hv3 : ((3 : Fin 6) : ℕ) = 3 := rfl; have hv4 : ((4 : Fin 6) : ℕ) = 4 := rfl
    have hv5 : ((5 : Fin 6) : ℕ) = 5 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, hv5, pow_zero, pow_one, poly5]
    ring
  obtain ⟨t_anchor, ht_anchor⟩ := hIne
  have hC_fst : ∀ q₀, ∀ t ∈ I, C (q₀, t) = q₀ * iteratedDeriv 5 A t + C (0, t) :=
    fun q₀ t ht ↦ eq_add_fst_mul_of_partialFst hI (iteratedDeriv 5 A) (hC_cd2.of_le one_le_two)
      (fun ⟨q, s⟩ ⟨_, hs⟩ ↦ (hC_eq q s hs).2) q₀ ht
  have hC0_const : ∀ t ∈ I, C (0, t) = C (0, t_anchor) := fun t ht ↦
    hI.is_const_of_deriv_eq_zero (f := fun s ↦ C (0, s)) hIc.isPreconnected
      (fun s hs ↦ ((hC_cd2.of_le one_le_two).differentiableAt_snd hΩ le_rfl
        (p := (0, s)) ⟨trivial, hs⟩).differentiableWithinAt)
      (fun s hs ↦ (partialSnd_def C (0, s)).symm.trans (hC_eq 0 s hs).1) ht ht_anchor
  refine ⟨C (0, t_anchor), aZ 2, aZ 1, aZ 0, aA 5, aA 4, aA 3, aA 2, aA 1, aA 0,
    fun q t ht ↦ ?_, fun q t ht ↦ ?_, fun J t ht ↦ ?_⟩
  · rw [show q = fun _ ↦ q 0 from funext fun i ↦ by rw [Subsingleton.elim i 0],
      thirdOrderZeta_apply]
    exact (hζ_eq (q 0) t ht).trans (by simpa [poly5] using hZ_poly t ht)
  · ext i; fin_cases i; dsimp
    rw [show q = fun _ ↦ q 0 from funext fun j ↦ by rw [Subsingleton.elim j 0]]
    change ηp (q 0, t) = _
    rw [hη_eq (q 0) t ht, (ev_nhds hI ht hZ_poly).deriv_eq, poly5_deriv, hA_poly t ht]
    simp only [poly5, thirdOrderEta_apply]; ring
  · conv_lhs =>
      rw [show J = thirdOrderJet3 (J 0 0) (J 1 0) (J 2 0) from by
        ext k i; fin_cases k <;> fin_cases i <;> rfl]
    rw [hG_formula_raw (J 0 0) (J 1 0) (J 2 0) t ht, hZ3_0 t ht, hZ4_0 t ht,
      show G (thirdOrderJet3 (J 0 0) (J 1 0) 0) t = Bx₀ (J 1 0) (J 0 0, t) from rfl,
      hB_eq_C (J 0 0) (J 1 0) t ht, hC_fst (J 0 0) t ht, hC0_const t ht, thirdOrderGauge_apply]
    have hZ_ev := ev_nhds hI ht hZ_poly; have hA_ev := ev_nhds hI ht hA_poly
    rw [hZ_ev.iteratedDeriv_eq 2, poly5_iter2, hA_ev.iteratedDeriv_eq 3, poly5_iter3,
      hA_ev.iteratedDeriv_eq 4, poly5_iter4, hA_ev.iteratedDeriv_eq 5, poly5_iter5]
    simp only [poly5]; ring

/-- Global 9-parameter necessity and symmetry classification on `ℝ`. -/
theorem thirdOrderSymmetry_classification {η : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)}
    {ζ : (Fin 1 → ℝ) → ℝ → ℝ} {G : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ}
    (hη : ContDiff ℝ 3 (Function.uncurry fun q s ↦ η q s))
    (hζ : ContDiff ℝ 3 (Function.uncurry ζ)) (hG : ContDiff ℝ 2 (Function.uncurry G))
    (hSym : ∀ q₀ v₀ a₀ j₀ t₀, VariationalSymmetryCondHigh 3 thirdOrderLagrangian η ζ G Set.univ
      (curve1D fun t ↦ q₀ + v₀ * (t - t₀) + a₀ * (t - t₀) ^ 2 / 2 + j₀ * (t - t₀) ^ 3 / 6)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ,
      ζ = thirdOrderZeta c₁ c₂ c₃ ∧ η = thirdOrderEta c₁ c₂ c₄ c₅ c₆ c₇ c₈ c₉ ∧
      ∀ (J : Fin 3 → Fin 1 → ℝ) (t : ℝ), G J t = thirdOrderGauge c₁ c₄ c₅ c₆ J t + c₀ := by
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hZ, hE, hG_eq⟩ :=
    thirdOrderSymmetry_classification_on isOpen_univ convex_univ Set.univ_nonempty
      hη.contDiffOn hζ.contDiffOn hG.contDiffOn (fun q₀ v₀ a₀ j₀ t₀ _ ↦ hSym q₀ v₀ a₀ j₀ t₀)
  exact ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, funext fun q ↦ funext fun t ↦ hZ q t trivial,
    funext fun q ↦ funext fun t ↦ hE q t trivial, fun J t ↦ hG_eq J t trivial⟩

end ThirdOrderClassification

end Papers.arxiv_2112_13440
