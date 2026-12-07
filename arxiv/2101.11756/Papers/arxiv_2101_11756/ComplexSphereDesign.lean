module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Iverson, Emily J. King, Dustin G.
   Mixon, "A note on tight projective 2-designs", arXiv:2101.11756 (v2),
   https://arxiv.org/abs/2101.11756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11756.ComplexDefs
public import PaperLib.MeasureTheory.Integral.SphereMonomial

import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Complex Projective $t$-Designs: Cubature, Symmetric Projection, and Frame Potential

Formalization of Section 1 (`prop.proj2design`, dimension of
$(\mathbb{C}^d)^{\otimes t}_{\mathrm{sym}}$, and downward $t$-design inheritance) together with
the weighted frame-potential characterization for Iverson–King–Mixon,
*A note on tight projective $2$-designs* (`arXiv:2101.11756v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11756.integral_complexSphere_homMonomial`,
  `Papers.arxiv_2101_11756.scaled_symProjMatrix_eq_integral_homMonomial`:
  exact sphere integral of bihomogeneous monomials $z^\alpha \overline{z}^\beta$ and entrywise
  identification with $\binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$.
- `Papers.arxiv_2101_11756.finrank_symTensorSubspace`:
  $\dim_{\mathbb{C}} (\mathbb{C}^d)^{\otimes t}_{\mathrm{sym}} = \binom{d+t-1}{t}$ for $0 < d$.
- `Papers.arxiv_2101_11756.prop_proj2design`,
  `Papers.arxiv_2101_11756.prop_proj2design_a_iff_b`,
  `Papers.arxiv_2101_11756.prop_proj2design_b_iff_c`,
  `Papers.arxiv_2101_11756.prop_proj2design_a_iff_c`: equivalence of the cubature,
  symmetric-projection, and frame-potential characterizations of complex projective $t$-designs.
- `Papers.arxiv_2101_11756.isWeightedComplexProjectiveTDesign_iff_potential`:
  weighted frame-potential characterization of `IsWeightedComplexProjectiveTDesign`.
- `Papers.arxiv_2101_11756.IsComplexProjectiveTDesign.of_succ`: every complex projective
  $(t+1)$-design is a complex projective $t$-design.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 1 `L60-L84`,
  `prop.proj2design` `L66-L77`; Section 2 weighted designs `L183-L194`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Preliminary Helpers on Dimension, Multi-Indices, and Sphere Integrals -/

/-- Any space `CSpace d` admitting a vector of norm `1` has positive dimension `0 < d`. -/
theorem pos_of_norm_eq_one {d : ℕ} {x : CSpace d} (hx : ‖x‖ = 1) : 0 < d := by
  by_contra hd
  obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd
  rw [Subsingleton.elim x 0, norm_zero] at hx
  exact zero_ne_one hx

/-- Multi-index histogram counting occurrences of each coordinate `j : Fin d` in `f`. -/
def multiIndexCount {d t : ℕ} (f : Fin t → Fin d) (j : Fin d) : ℕ :=
  (Finset.univ.filter fun r : Fin t ↦ f r = j).card

theorem multiIndexCount_def {d t : ℕ} (f : Fin t → Fin d) (j : Fin d) :
    multiIndexCount f j = (Finset.univ.filter fun r : Fin t ↦ f r = j).card := by rfl

@[simp, grind =]
theorem multiIndexCount_apply {d t : ℕ} (f : Fin t → Fin d) (j : Fin d) :
    multiIndexCount f j = (Finset.univ.filter fun r : Fin t ↦ f r = j).card := by rfl

private theorem sum_multiIndexCount {d t : ℕ} (f : Fin t → Fin d) :
    ∑ j : Fin d, multiIndexCount f j = t := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin t)))
    (t := (Finset.univ : Finset (Fin d))) (f := f) (fun _ _ ↦ Finset.mem_univ _)
  simpa [multiIndexCount_apply] using h.symm

private theorem prod_apply_eq_prod_pow_multiIndexCount {d t : ℕ} (f : Fin t → Fin d)
    (g : Fin d → ℂ) : (∏ r : Fin t, g (f r)) = ∏ j : Fin d, g j ^ multiIndexCount f j := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin t)))
    (t := (Finset.univ : Finset (Fin d))) (g := f) (fun _ _ ↦ Finset.mem_univ _)
    (fun r ↦ g (f r))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2], Finset.prod_const,
    multiIndexCount_apply]

private theorem tensorOpMatrix_rankOneProj_tensorPower {d t : ℕ} (z : CSpace d)
    (f g : Fin t → Fin d) :
    tensorOpMatrix (rankOneProj (tensorPower z t)) f g =
      homMonomial (multiIndexCount f) (multiIndexCount g) z := by
  rw [tensorOpMatrix_rankOneProj, tensorPower_apply, tensorPower_apply, star_prod,
    homMonomial_apply, prod_apply_eq_prod_pow_multiIndexCount f (fun j ↦ z j),
    prod_apply_eq_prod_pow_multiIndexCount g (fun j ↦ star (z j))]

private theorem exists_multiIndexCount_eq {d t : ℕ} {α : Fin d → ℕ} (hα : ∑ j, α j = t) :
    ∃ f : Fin t → Fin d, multiIndexCount f = α := by
  have hcard : Fintype.card (Fin t) = Fintype.card (Σ j : Fin d, Fin (α j)) := by
    simp [Fintype.card_sigma, hα]
  let e : Fin t ≃ Σ j : Fin d, Fin (α j) := Fintype.equivOfCardEq hcard
  refine ⟨fun r ↦ (e r).1, funext fun j ↦ ?_⟩
  rw [multiIndexCount_apply, ← Fintype.card_subtype]
  have he1 : {r : Fin t // (e r).1 = j} ≃ {p : Σ i : Fin d, Fin (α i) // p.1 = j} :=
    Equiv.subtypeEquiv e fun _ ↦ Iff.rfl
  have he2 : {p : Σ i : Fin d, Fin (α i) // p.1 = j} ≃ Fin (α j) :=
    { toFun := fun ⟨⟨i, k⟩, hi⟩ ↦ hi ▸ k
      invFun := fun k ↦ ⟨⟨j, k⟩, rfl⟩
      left_inv := fun ⟨⟨i, k⟩, hi⟩ ↦ by subst hi; rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr (he1.trans he2)

private theorem complexSphereMeasure_eq_uniformSphereMeasure (d : ℕ) :
    MeasureTheory.complexSphereMeasure d =
      TauCeti.Probability.uniformSphereMeasure (CSpace d) := by
  rw [MeasureTheory.complexSphereMeasure_def, TauCeti.Probability.uniformSphereMeasure_def]

private theorem continuous_homMonomial {d : ℕ} (α β : Fin d → ℕ) :
    Continuous (homMonomial α β) := by
  have heq : homMonomial α β =
      fun z : CSpace d ↦ (∏ j : Fin d, z j ^ α j) * (∏ j : Fin d, star (z j) ^ β j) :=
    funext (homMonomial_apply α β)
  rw [heq]
  have hprod : ∀ (s : Finset (Fin d)) (F : Fin d → CSpace d → ℂ),
      (∀ j ∈ s, Continuous (F j)) → Continuous (fun z ↦ ∏ j ∈ s, F j z) := by
    intro s F hF
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      simp_rw [Finset.prod_cons]
      exact (hF a (Finset.mem_cons_self a s)).mul
        (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))
  exact (hprod Finset.univ _ fun j _ ↦ (PiLp.continuous_apply 2 _ j).pow (α j)).mul
    (hprod Finset.univ _ fun j _ ↦
      (continuous_star.comp (PiLp.continuous_apply 2 _ j)).pow (β j))

/-- Real linear isometry on `CSpace d` multiplying coordinate `j₀` by $e^{i\theta}$. -/
private def coordPhaseIsometry {d : ℕ} (j₀ : Fin d) (θ : ℝ) :
    CSpace d ≃ₗᵢ[ℝ] CSpace d := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hstar_mul : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hu, one_pow, Complex.ofReal_one]
  have hmul_star : u * star u = 1 := by rw [mul_comm, hstar_mul]
  let fwd : CSpace d → CSpace d := fun z ↦
    WithLp.toLp 2 fun j ↦ if j = j₀ then u * z j else z j
  let bwd : CSpace d → CSpace d := fun z ↦
    WithLp.toLp 2 fun j ↦ if j = j₀ then star u * z j else z j
  have hnorm : ∀ z : CSpace d, ‖fwd z‖ = ‖z‖ := fun z ↦ by
    have hsq : ‖fwd z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [fwd]; split_ifs with h
      · rw [norm_mul, hu, one_mul]
      · rfl
    nlinarith [norm_nonneg (fwd z), norm_nonneg z]
  refine
    { toFun := fwd
      invFun := bwd
      map_add' := fun x y ↦ by
        ext j
        change (if j = j₀ then u * (x j + y j) else x j + y j) =
          (if j = j₀ then u * x j else x j) + (if j = j₀ then u * y j else y j)
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext j
        change (if j = j₀ then u * ((c : ℂ) * x j) else (c : ℂ) * x j) =
          (c : ℂ) * (if j = j₀ then u * x j else x j)
        split_ifs <;> ring
      left_inv := fun z ↦ by
        ext j
        change (if j = j₀ then star u * (if j = j₀ then u * z j else z j) else
          if j = j₀ then u * z j else z j) = z j
        split_ifs
        · rw [← mul_assoc, hstar_mul, one_mul]
        · rfl
      right_inv := fun z ↦ by
        ext j
        change (if j = j₀ then u * (if j = j₀ then star u * z j else z j) else
          if j = j₀ then star u * z j else z j) = z j
        split_ifs
        · rw [← mul_assoc, hmul_star, one_mul]
        · rfl
      norm_map' := hnorm }

private theorem homMonomial_coordPhaseIsometry {d : ℕ} (α β : Fin d → ℕ) (j₀ : Fin d)
    (θ : ℝ) (z : CSpace d) :
    homMonomial α β (coordPhaseIsometry j₀ θ z) =
      (Complex.exp ((θ : ℂ) * Complex.I) ^ α j₀ *
        star (Complex.exp ((θ : ℂ) * Complex.I)) ^ β j₀) * homMonomial α β z := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have h1 : (∏ j : Fin d, (coordPhaseIsometry j₀ θ z) j ^ α j) =
      u ^ α j₀ * ∏ j : Fin d, z j ^ α j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ z j ^ α j) (Finset.mem_univ j₀)]
    have hj₀ : (coordPhaseIsometry j₀ θ z) j₀ ^ α j₀ = u ^ α j₀ * z j₀ ^ α j₀ := by
      change (if j₀ = j₀ then u * z j₀ else z j₀) ^ α j₀ = _; simp [mul_pow]
    rw [hj₀, mul_assoc]; congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    change (if j = j₀ then u * z j else z j) ^ α j = z j ^ α j
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj h)]
  have h2 : (∏ j : Fin d, star ((coordPhaseIsometry j₀ θ z) j) ^ β j) =
      star u ^ β j₀ * ∏ j : Fin d, star (z j) ^ β j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ star (z j) ^ β j) (Finset.mem_univ j₀)]
    have hj₀ : star ((coordPhaseIsometry j₀ θ z) j₀) ^ β j₀ =
        star u ^ β j₀ * star (z j₀) ^ β j₀ := by
      change star (if j₀ = j₀ then u * z j₀ else z j₀) ^ β j₀ = _; simp [mul_pow]
    rw [hj₀, mul_assoc]; congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    change star (if j = j₀ then u * z j else z j) ^ β j = star (z j) ^ β j
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hj h)]
  rw [homMonomial_apply, homMonomial_apply, h1, h2]; ring

/-- Exact sphere integral of any bihomogeneous monomial $z^\alpha \overline{z}^\beta$ on
$S(\mathbb{C}^d)$ ($0 < d$). -/
theorem integral_complexSphere_homMonomial {d : ℕ} (hd : 0 < d) (α β : Fin d → ℕ) :
    ∫ z : Metric.sphere (0 : CSpace d) 1, homMonomial α β z.1
        ∂(MeasureTheory.complexSphereMeasure d) =
      if α = β then
        (((d - 1).factorial : ℂ) * (∏ j : Fin d, ((α j).factorial : ℂ)) /
          (((∑ j : Fin d, α j) + d - 1).factorial : ℂ))
      else 0 := by
  split_ifs with hαβ
  · subst hαβ
    have hpt : ∀ z : Metric.sphere (0 : CSpace d) 1,
        homMonomial α α z.1 = RCLike.ofReal (K := ℂ) (∏ j : Fin d, ‖z.1 j‖ ^ (2 * α j)) := by
      intro z
      change homMonomial α α z.1 = ((∏ j : Fin d, ‖z.1 j‖ ^ (2 * α j) : ℝ) : ℂ)
      rw [homMonomial_apply, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow, ← pow_mul]
    simp_rw [hpt]
    rw [integral_ofReal, MeasureTheory.integral_complexSphere_monomial hd α]
    change (((((d - 1).factorial : ℝ) * ∏ j : Fin d, ((α j).factorial : ℝ)) /
      (((∑ j : Fin d, α j) + d - 1).factorial : ℝ) : ℝ) : ℂ) = _
    push_cast; rfl
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hαβ
    let δ : ℝ := (α j₀ : ℝ) - (β j₀ : ℝ)
    have hδ : δ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hj₀)
    let θ : ℝ := Real.pi / δ
    let f := coordPhaseIsometry j₀ θ
    let g : Metric.sphere (0 : CSpace d) 1 → Metric.sphere (0 : CSpace d) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    have hmap : (MeasureTheory.complexSphereMeasure d).map g =
        MeasureTheory.complexSphereMeasure d := by
      rw [complexSphereMeasure_eq_uniformSphereMeasure]; exact f.map_uniformSphereMeasure
    have hmeas : Measurable g := f.continuous.measurable.subtype_map _
    have hcont : Continuous (fun z : Metric.sphere (0 : CSpace d) 1 ↦ homMonomial α β z.1) :=
      (continuous_homMonomial α β).comp continuous_subtype_val
    have hint_eq : (∫ z : Metric.sphere (0 : CSpace d) 1, homMonomial α β z.1
          ∂(MeasureTheory.complexSphereMeasure d)) =
        ∫ z : Metric.sphere (0 : CSpace d) 1, homMonomial α β (f z.1)
          ∂(MeasureTheory.complexSphereMeasure d) := by
      conv_lhs => rw [← hmap]
      rw [MeasureTheory.integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]; rfl
    have hphase : Complex.exp ((θ : ℂ) * Complex.I) ^ α j₀ *
        star (Complex.exp ((θ : ℂ) * Complex.I)) ^ β j₀ = -1 := by
      have hconj : star (Complex.exp ((θ : ℂ) * Complex.I)) =
          Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      rw [hconj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hmul : δ * θ = Real.pi := mul_div_cancel₀ Real.pi hδ
      have hexp : (α j₀ : ℂ) * ((θ : ℂ) * Complex.I) +
          (β j₀ : ℂ) * -((θ : ℂ) * Complex.I) = Real.pi * Complex.I := by
        calc
          (α j₀ : ℂ) * ((θ : ℂ) * Complex.I) + (β j₀ : ℂ) * -((θ : ℂ) * Complex.I)
              = ((δ * θ : ℝ) : ℂ) * Complex.I := by push_cast [δ]; ring
          _ = Real.pi * Complex.I := by rw [hmul]
      rw [hexp, Complex.exp_pi_mul_I]
    dsimp only [f] at hint_eq
    simp_rw [homMonomial_coordPhaseIsometry, hphase, neg_one_mul] at hint_eq
    rw [integral_neg] at hint_eq
    linear_combination (1 / 2 : ℂ) * hint_eq

/-! ### Fiber Permutation Count and Symmetric Projection Matrix Entries -/

private theorem card_perm_comp_eq {d t : ℕ} (f g : Fin t → Fin d) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦ f ∘ σ = g).card =
      if multiIndexCount f = multiIndexCount g then
        ∏ j : Fin d, (multiIndexCount f j).factorial
      else 0 := by
  rw [← Fintype.card_subtype]
  have hequiv : {σ : Equiv.Perm (Fin t) // f ∘ σ = g} ≃
      ∀ j : Fin d, ({r : Fin t // g r = j} ≃ {r : Fin t // f r = j}) :=
    { toFun := fun ⟨σ, hσ⟩ j ↦
        { toFun := fun ⟨r, hr⟩ ↦ ⟨σ r, by rw [← hr]; exact congrFun hσ r⟩
          invFun := fun ⟨s, hs⟩ ↦ ⟨σ.symm s, by
            have h1 : f (σ (σ.symm s)) = g (σ.symm s) := congrFun hσ (σ.symm s)
            rw [σ.apply_symm_apply] at h1
            exact h1.symm.trans hs⟩
          left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (σ.symm_apply_apply r)
          right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (σ.apply_symm_apply s) }
      invFun := fun E ↦
        ⟨{ toFun := fun r ↦ (E (g r) ⟨r, rfl⟩).1
           invFun := fun s ↦ (E (f s) |>.symm ⟨s, rfl⟩).1
           left_inv := fun r ↦ by
             dsimp
             have hcast : ∀ (j : Fin d) (hj : j = g r),
                 ((E j).symm ⟨(E (g r) ⟨r, rfl⟩).1, hj.symm ▸ (E (g r) ⟨r, rfl⟩).2⟩).1 =
                   ((E (g r)).symm (E (g r) ⟨r, rfl⟩)).1 := by
               intro j hj; subst hj; rfl
             exact (hcast (f (E (g r) ⟨r, rfl⟩).1) (E (g r) ⟨r, rfl⟩).2).trans
               (congrArg Subtype.val ((E (g r)).symm_apply_apply ⟨r, rfl⟩))
           right_inv := fun s ↦ by
             dsimp
             have hcast : ∀ (j : Fin d) (hj : j = f s),
                 (E j ⟨((E (f s)).symm ⟨s, rfl⟩).1, hj.symm ▸ ((E (f s)).symm ⟨s, rfl⟩).2⟩).1 =
                   (E (f s) ((E (f s)).symm ⟨s, rfl⟩)).1 := by
               intro j hj; subst hj; rfl
             exact (hcast (g ((E (f s)).symm ⟨s, rfl⟩).1) ((E (f s)).symm ⟨s, rfl⟩).2).trans
               (congrArg Subtype.val ((E (f s)).apply_symm_apply ⟨s, rfl⟩)) },
         funext fun r ↦ (E (g r) ⟨r, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext r; rfl
      right_inv := fun E ↦ by funext j; ext ⟨r, hr⟩; subst hr; rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_pi]
  split_ifs with hfg
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcf : Fintype.card {r : Fin t // f r = j} = multiIndexCount f j :=
      Fintype.card_subtype _
    have hcg : Fintype.card {r : Fin t // g r = j} = multiIndexCount f j := by
      rw [congrFun hfg j]; exact Fintype.card_subtype _
    have hev : ({r : Fin t // g r = j} ≃ {r : Fin t // f r = j}) ≃
        Equiv.Perm (Fin (multiIndexCount f j)) :=
      Equiv.equivCongr (Fintype.equivFinOfCardEq hcg) (Fintype.equivFinOfCardEq hcf)
    rw [Fintype.card_congr hev, Fintype.card_perm, Fintype.card_fin]
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hfg
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun e ↦ hj₀ ?_⟩
    rw [multiIndexCount_apply, multiIndexCount_apply, ← Fintype.card_subtype,
      ← Fintype.card_subtype]
    exact (Fintype.card_congr e).symm

/-- Entrywise identity relating $\binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$ to the sphere integral of
bihomogeneous monomials ($0 < d$). -/
theorem scaled_symProjMatrix_eq_integral_homMonomial {d t : ℕ} (hd : 0 < d)
    (f g : Fin t → Fin d) :
    ((Nat.choose (d + t - 1) t : ℂ)⁻¹) * symProjMatrix d t f g =
      ∫ z : Metric.sphere (0 : CSpace d) 1,
        homMonomial (multiIndexCount f) (multiIndexCount g) z.1
        ∂(MeasureTheory.complexSphereMeasure d) := by
  rw [symProjMatrix_apply, card_perm_comp_eq, integral_complexSphere_homMonomial hd]
  split_ifs with hfg
  · rw [sum_multiIndexCount]
    have hle : t ≤ d + t - 1 := by omega
    have hsub : d + t - 1 - t = d - 1 := by omega
    have hadd : t + d - 1 = d + t - 1 := by omega
    have hchoose := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hchoose
    have hcast : ((Nat.choose (d + t - 1) t : ℂ) * (t.factorial : ℂ) *
        ((d - 1).factorial : ℂ)) = ((d + t - 1).factorial : ℂ) := by
      exact_mod_cast hchoose
    have hch_ne : (Nat.choose (d + t - 1) t : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    have htf_ne : (t.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'
    have hdtf_ne : ((d + t - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (d + t - 1)).ne'
    rw [hadd]; push_cast
    field_simp [hch_ne, htf_ne, hdtf_ne]
    linear_combination -(∏ x : Fin d, ((multiIndexCount f x).factorial : ℂ)) * hcast
  · simp

/-! ### Operator Matrix Linearity, Trace of `Π_d^{(t)}`, and `dim (ℂ^d)^{⊗ t}_{sym}` -/

private theorem ofLp_sum_apply {d t : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → CTensor d t) (f : Fin t → Fin d) :
    (∑ i ∈ s, v i) f = ∑ i ∈ s, v i f := by
  simp [WithLp.ofLp_sum]

private theorem tensorBasisVec_sum_repr {d t : ℕ} (v : CTensor d t) :
    ∑ g : Fin t → Fin d, v g • tensorBasisVec d t g = v := by
  ext f
  rw [ofLp_sum_apply]
  simp only [PiLp.smul_apply, tensorBasisVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- Two continuous linear operators on `CTensor d t` with equal matrix representations are equal. -/
theorem tensorOpMatrix_injective {d t : ℕ}
    {L₁ L₂ : CTensor d t →L[ℂ] CTensor d t}
    (h : tensorOpMatrix L₁ = tensorOpMatrix L₂) : L₁ = L₂ := by
  ext v f
  rw [← tensorBasisVec_sum_repr v, map_sum, map_sum, ofLp_sum_apply, ofLp_sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [map_smul, PiLp.smul_apply]
  have hfg := congrFun (congrFun h f) g
  simp only [tensorOpMatrix_apply] at hfg
  rw [hfg]

/-- `tensorOpMatrix` preserves subtraction. -/
theorem tensorOpMatrix_sub {d t : ℕ} (L₁ L₂ : CTensor d t →L[ℂ] CTensor d t) :
    tensorOpMatrix (L₁ - L₂) = tensorOpMatrix L₁ - tensorOpMatrix L₂ := by
  ext f g; rfl

/-- `tensorOpMatrix` preserves scalar multiplication. -/
theorem tensorOpMatrix_smul {d t : ℕ} (c : ℂ) (L : CTensor d t →L[ℂ] CTensor d t) :
    tensorOpMatrix (c • L) = c • tensorOpMatrix L := by
  ext f g; rfl

/-- `tensorOpMatrix` commutes with finite sums. -/
theorem tensorOpMatrix_sum {d t : ℕ} {ι : Type*} (s : Finset ι)
    (L : ι → CTensor d t →L[ℂ] CTensor d t) :
    tensorOpMatrix (∑ i ∈ s, L i) = ∑ i ∈ s, tensorOpMatrix (L i) := by
  ext f g
  rw [tensorOpMatrix_apply, FunLike.coe_sum, Finset.sum_apply, ofLp_sum_apply, Matrix.sum_apply]
  rfl

private theorem integrable_finset_sum_sphere {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Metric.sphere (0 : CSpace d) 1 → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i) (MeasureTheory.complexSphereMeasure d)) :
    Integrable (fun z ↦ ∑ i ∈ s, F i z) (MeasureTheory.complexSphereMeasure d) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hF a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_sphere {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Metric.sphere (0 : CSpace d) 1 → ℂ)
    (hF : ∀ i ∈ s, Integrable (F i) (MeasureTheory.complexSphereMeasure d)) :
    (∫ z, (∑ i ∈ s, F i z) ∂(MeasureTheory.complexSphereMeasure d)) =
      ∑ i ∈ s, ∫ z, F i z ∂(MeasureTheory.complexSphereMeasure d) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_int := hF a (Finset.mem_cons_self a s)
    have hs_int := integrable_finset_sum_sphere s F fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)]

/-- The matrix trace of $\Pi_d^{(t)}$ equals $\binom{d+t-1}{t}$ for $0 < d$. -/
theorem trace_symProjMatrix {d t : ℕ} (hd : 0 < d) :
    (symProjMatrix d t).trace = (Nat.choose (d + t - 1) t : ℂ) := by
  have : IsProbabilityMeasure (MeasureTheory.complexSphereMeasure d) :=
    MeasureTheory.isProbabilityMeasure_complexSphereMeasure hd
  have hle : t ≤ d + t - 1 := by omega
  have hch_ne : (Nat.choose (d + t - 1) t : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  have hsum : ((Nat.choose (d + t - 1) t : ℂ)⁻¹) * ∑ f : Fin t → Fin d, symProjMatrix d t f f =
      1 := by
    rw [Finset.mul_sum]
    simp_rw [scaled_symProjMatrix_eq_integral_homMonomial hd]
    have hint : ∀ f : Fin t → Fin d, Integrable
        (fun z : Metric.sphere (0 : CSpace d) 1 ↦
          homMonomial (multiIndexCount f) (multiIndexCount f) z.1)
        (MeasureTheory.complexSphereMeasure d) := fun f ↦
      ((continuous_homMonomial _ _).comp continuous_subtype_val).integrable_of_compactSpace
    rw [← integral_finset_sum_sphere Finset.univ _ fun f _ ↦ hint f]
    have hpt : ∀ z : Metric.sphere (0 : CSpace d) 1,
        (∑ f : Fin t → Fin d, homMonomial (multiIndexCount f) (multiIndexCount f) z.1) = 1 := by
      intro z
      have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      have hterm : ∀ f : Fin t → Fin d,
          homMonomial (multiIndexCount f) (multiIndexCount f) z.1 =
            ∏ r : Fin t, (z.1 (f r) * star (z.1 (f r))) := fun f ↦ by
        rw [homMonomial_apply, ← prod_apply_eq_prod_pow_multiIndexCount f (fun j ↦ z.1 j),
          ← prod_apply_eq_prod_pow_multiIndexCount f (fun j ↦ star (z.1 j)),
          ← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin t) (j : Fin d) ↦ z.1 j * star (z.1 j)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 : ∑ j : Fin d, z.1 j * star (z.1 j) = ((∑ j : Fin d, ‖z.1 j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, ← EuclideanSpace.norm_sq_eq, hz, one_pow, Complex.ofReal_one, one_pow]
    simp_rw [hpt]
    simp [integral_const]
  simp only [Matrix.trace, Matrix.diag_apply]
  exact ((inv_mul_eq_one₀ hch_ne).mp hsum).symm

/-- For $0 < d$, the complex dimension of $(\mathbb{C}^d)^{\otimes t}_{\mathrm{sym}}$ is
$\binom{d+t-1}{t}$. -/
theorem finrank_symTensorSubspace {d t : ℕ} (hd : 0 < d) :
    Module.finrank ℂ (symTensorSubspace d t) = Nat.choose (d + t - 1) t := by
  let b := EuclideanSpace.basisFun (Fin t → Fin d) ℂ
  have hb : ∀ g : Fin t → Fin d, b.toBasis g = tensorBasisVec d t g := fun g ↦ by
    ext f; simp [b, EuclideanSpace.basisFun_apply, tensorBasisVec_apply]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (symProjComplex d t).toLinearMap =
      symProjMatrix d t := by
    ext f g
    rw [LinearMap.toMatrix_apply, hb, symProjMatrix_def, tensorOpMatrix_apply]
    simp [b, EuclideanSpace.basisFun_repr]
  have hproj : LinearMap.IsProj (symTensorSubspace d t) (symProjComplex d t).toLinearMap :=
    ⟨fun v ↦ by
        change symProjComplex d t v ∈ symTensorSubspace d t
        rw [symProjComplex_eq_symmetrizeTensor]
        exact symmetrizeTensor_mem_symTensorSubspace v,
      fun v hv ↦ (symTensorSubspace d t).starProjection_eq_self_iff.mpr hv⟩
  have htr1 := hproj.trace
  have htr2 := LinearMap.trace_eq_matrix_trace ℂ b.toBasis (symProjComplex d t).toLinearMap
  rw [hmat, trace_symProjMatrix hd] at htr2
  exact Nat.cast_injective (R := ℂ) (htr1.symm.trans htr2)

/-! ### Proposition 1: Equivalent Characterizations of Complex Projective $t$-Designs -/

private theorem symProjMatrix_conjTranspose (d t : ℕ) :
    (symProjMatrix d t)ᴴ = symProjMatrix d t := by
  ext f g
  rw [Matrix.conjTranspose_apply, symProjMatrix_apply, symProjMatrix_apply]
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦ g ∘ σ = f).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦ f ∘ σ = g).card := by
    refine Finset.card_bij (fun σ _ ↦ σ⁻¹) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ inv_injective h)
      (fun σ hσ ↦ ⟨σ⁻¹, ?_, inv_inv σ⟩)
    · rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, funext fun r ↦ ?_⟩
      have h1 : g (σ (σ⁻¹ r)) = f (σ⁻¹ r) := congrFun hσ.2 (σ⁻¹ r)
      simpa using h1.symm
    · rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, funext fun r ↦ ?_⟩
      have h1 : f (σ (σ⁻¹ r)) = g (σ⁻¹ r) := congrFun hσ.2 (σ⁻¹ r)
      simpa using h1.symm
  rw [hcard]
  simp

private theorem symProjMatrix_mul_vec_of_mem {d t : ℕ} {u : CTensor d t}
    (hu : u ∈ symTensorSubspace d t) (f : Fin t → Fin d) :
    (∑ g : Fin t → Fin d, symProjMatrix d t f g * u g) = u f := by
  have hu' : symProjComplex d t u = u :=
    (symTensorSubspace d t).starProjection_eq_self_iff.mpr hu
  calc
    (∑ g : Fin t → Fin d, symProjMatrix d t f g * u g)
        = ∑ g : Fin t → Fin d, (u g • symProjComplex d t (tensorBasisVec d t g)) f := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [PiLp.smul_apply, smul_eq_mul, mul_comm, symProjMatrix_def, tensorOpMatrix_apply]
    _ = (symProjComplex d t (∑ g : Fin t → Fin d, u g • tensorBasisVec d t g)) f := by
          rw [map_sum, ofLp_sum_apply]
          exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul]
    _ = (symProjComplex d t u) f := by rw [tensorBasisVec_sum_repr]
    _ = u f := by rw [hu']

private theorem sum_norm_sq_symProjMatrix {d t : ℕ} (hd : 0 < d) :
    (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖symProjMatrix d t f g‖ ^ 2) =
      (Nat.choose (d + t - 1) t : ℝ) := by
  have hmul : ∀ f : Fin t → Fin d,
      (∑ g : Fin t → Fin d, symProjMatrix d t f g * star (symProjMatrix d t f g)) =
        symProjMatrix d t f f := by
    intro f
    let w : CTensor d t := WithLp.toLp 2 fun g ↦ star (symProjMatrix d t f g)
    have hcol : w = symProjComplex d t (tensorBasisVec d t f) := by
      ext g
      have hher := congrFun (congrFun (symProjMatrix_conjTranspose d t) g) f
      rw [Matrix.conjTranspose_apply] at hher
      change star (symProjMatrix d t f g) = _
      rw [hher, symProjMatrix_def, tensorOpMatrix_apply]
    have hmem : w ∈ symTensorSubspace d t := by
      rw [hcol, symProjComplex_eq_symmetrizeTensor]
      exact symmetrizeTensor_mem_symTensorSubspace _
    have happ := symProjMatrix_mul_vec_of_mem hmem f
    have hdiag := congrFun (congrFun (symProjMatrix_conjTranspose d t) f) f
    rw [Matrix.conjTranspose_apply] at hdiag
    exact happ.trans hdiag
  have hcast : (((∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖symProjMatrix d t f g‖ ^ 2 : ℝ) :
      ℂ)) = (Nat.choose (d + t - 1) t : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have hterm : ∀ f g : Fin t → Fin d,
        ((‖symProjMatrix d t f g‖ ^ 2 : ℝ) : ℂ) =
          symProjMatrix d t f g * star (symProjMatrix d t f g) := fun f g ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, hmul]
    exact trace_symProjMatrix hd
  exact Complex.ofReal_injective (hcast.trans (by push_cast; rfl))

private theorem sum_pair_comm {α β : Type*} [Fintype α] [Fintype β]
    (F : α → α → β → β → ℂ) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β, F a₁ a₂ b₁ b₂) =
      ∑ b₁ : β, ∑ b₂ : β, ∑ a₁ : α, ∑ a₂ : α, F a₁ a₂ b₁ b₂ := by
  calc
    (∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β, F a₁ a₂ b₁ b₂)
        = ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β, F a₁ a₂ b₁ b₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b₁ : β, ∑ a₁ : α, ∑ b₂ : β, ∑ a₂ : α, F a₁ a₂ b₁ b₂ :=
          Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    _ = ∑ b₁ : β, ∑ b₂ : β, ∑ a₁ : α, ∑ a₂ : α, F a₁ a₂ b₁ b₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Weighted Frobenius norm identity for the design defect operator
$\Delta = \sum_k w_k (x_k^{\otimes t})(x_k^{\otimes t})^* - \binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$
($0 < d$, $\sum_k w_k = 1$): its squared Frobenius norm equals
$\sum_{k,\ell} w_k w_\ell |\langle x_k, x_\ell \rangle|^{2t} - \binom{d+t-1}{t}^{-1}$. -/
theorem weighted_design_defect_frobenius_norm_sq {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} (hx : ∀ k, ‖x k‖ = 1) {w : Fin n → ℝ} (hw_sum : ∑ k : Fin n, w k = 1)
    (t : ℕ) :
    let Δ := tensorOpMatrix
      ((∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) t)) -
        ((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t)
    (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) =
      (∑ k : Fin n, ∑ ℓ : Fin n, w k * w ℓ * ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t)) -
        (Nat.choose (d + t - 1) t : ℝ)⁻¹ := by
  intro Δ
  have hle : t ≤ d + t - 1 := by omega
  have hch_pos : (0 : ℝ) < Nat.choose (d + t - 1) t :=
    Nat.cast_pos.mpr (Nat.choose_pos hle)
  let M₁ := tensorOpMatrix (∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) t))
  let c : ℝ := (Nat.choose (d + t - 1) t : ℝ)⁻¹
  let M₂ := (c : ℂ) • symProjMatrix d t
  have hΔ : Δ = M₁ - M₂ := by
    ext f g
    change tensorOpMatrix (_ - _) f g = M₁ f g - (c : ℂ) * symProjMatrix d t f g
    rw [tensorOpMatrix_sub, Matrix.sub_apply, tensorOpMatrix_smul, Matrix.smul_apply,
      smul_eq_mul, ← symProjMatrix_def]
    dsimp only [M₁, c]
    push_cast
    rfl
  have hM₁_apply : ∀ f g, M₁ f g =
      ∑ k : Fin n, (w k : ℂ) * (tensorPower (x k) t f * star (tensorPower (x k) t g)) := by
    intro f g
    change tensorOpMatrix (∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) t)) f g = _
    rw [tensorOpMatrix_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tensorOpMatrix_smul, Matrix.smul_apply, smul_eq_mul, tensorOpMatrix_rankOneProj]
  have hterm1 : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖M₁ f g‖ ^ 2) =
      ∑ k : Fin n, ∑ ℓ : Fin n, w k * w ℓ * ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have hpt : ∀ f g, ((‖M₁ f g‖ ^ 2 : ℝ) : ℂ) = M₁ f g * star (M₁ f g) := fun f g ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hpt, hM₁_apply, star_sum, star_mul', star_star]
    have hconj_w : ∀ ℓ : Fin n, star (w ℓ : ℂ) = (w ℓ : ℂ) := fun ℓ ↦ by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp_rw [hconj_w, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [sum_pair_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hfact :
        (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d,
          (w k : ℂ) * (tensorPower (x k) t f * star (tensorPower (x k) t g)) *
            ((w ℓ : ℂ) * (star (tensorPower (x ℓ) t f) * tensorPower (x ℓ) t g))) =
        (w k : ℂ) * (w ℓ : ℂ) *
          ((∑ f : Fin t → Fin d, star (tensorPower (x ℓ) t f) * tensorPower (x k) t f) *
            (∑ g : Fin t → Fin d, star (tensorPower (x k) t g) * tensorPower (x ℓ) t g)) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
    rw [hfact]
    suffices hinner :
        (∑ f : Fin t → Fin d, star (tensorPower (x ℓ) t f) * tensorPower (x k) t f) *
          (∑ g : Fin t → Fin d, star (tensorPower (x k) t g) * tensorPower (x ℓ) t g) =
        ((‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t) : ℝ) : ℂ) by
      rw [hinner]; push_cast; ring
    rw [← inner_cTensor_eq_sum, ← inner_cTensor_eq_sum, ← inner_conj_symm (tensorPower (x ℓ) t),
      inner_tensorPower, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm t 2]
  have hterm2 : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖M₂ f g‖ ^ 2) = c := by
    have hsmul : ∀ f g, ‖M₂ f g‖ ^ 2 = c ^ 2 * ‖symProjMatrix d t f g‖ ^ 2 := fun f g ↦ by
      change ‖(c : ℂ) * symProjMatrix d t f g‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c), mul_pow]
    simp_rw [hsmul, ← Finset.mul_sum, sum_norm_sq_symProjMatrix hd]
    dsimp only [c]
    field_simp [hch_pos.ne']
  have hcross : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d,
      star (M₁ f g) * M₂ f g) = (c : ℂ) := by
    have hM₂_apply : ∀ f g, M₂ f g = (c : ℂ) * symProjMatrix d t f g := fun _ _ ↦ rfl
    have hconj_w : ∀ k : Fin n, star (w k : ℂ) = (w k : ℂ) := fun k ↦ by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hstep : ∀ f g,
        star (M₁ f g) * M₂ f g =
          ∑ k : Fin n, (w k : ℂ) * (star (tensorPower (x k) t f) * tensorPower (x k) t g) *
            ((c : ℂ) * symProjMatrix d t f g) := fun f g ↦ by
      rw [hM₁_apply, hM₂_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul', star_mul', star_star, hconj_w]
    simp_rw [hstep]
    have hswap2 :
        (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ∑ k : Fin n,
          (w k : ℂ) * (star (tensorPower (x k) t f) * tensorPower (x k) t g) *
            ((c : ℂ) * symProjMatrix d t f g)) =
        ∑ k : Fin n, ∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d,
          (w k : ℂ) * (star (tensorPower (x k) t f) * tensorPower (x k) t g) *
            ((c : ℂ) * symProjMatrix d t f g) :=
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap2]
    have hk : ∀ k : Fin n,
        (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d,
          (w k : ℂ) * (star (tensorPower (x k) t f) * tensorPower (x k) t g) *
            ((c : ℂ) * symProjMatrix d t f g)) = (w k : ℂ) * (c : ℂ) := by
      intro k
      have h1 : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d,
          (w k : ℂ) * (star (tensorPower (x k) t f) * tensorPower (x k) t g) *
            ((c : ℂ) * symProjMatrix d t f g)) =
          (w k : ℂ) * (c : ℂ) * ∑ f : Fin t → Fin d, star (tensorPower (x k) t f) *
            (∑ g : Fin t → Fin d, symProjMatrix d t f g * tensorPower (x k) t g) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
      rw [h1]
      simp_rw [symProjMatrix_mul_vec_of_mem (tensorPower_mem_symTensorSubspace (x k) t)]
      have htp1 : ‖tensorPower (x k) t‖ = 1 := norm_tensorPower_eq_one (hx k) t
      rw [← inner_cTensor_eq_sum, inner_self_eq_norm_sq_to_K, htp1]
      norm_num
    simp_rw [hk, ← Finset.sum_mul, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_mul]
  have hexpand : ∀ f g, ‖(M₁ - M₂) f g‖ ^ 2 =
      ‖M₁ f g‖ ^ 2 + ‖M₂ f g‖ ^ 2 - 2 * (star (M₁ f g) * M₂ f g).re := fun f g ↦ by
    change ‖M₁ f g - M₂ f g‖ ^ 2 = _
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hΔ]
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.re_sum, hterm1, hterm2, hcross, Complex.ofReal_re]
  dsimp only [c]
  ring

/-- Frobenius norm identity for the unweighted design defect operator
$\Delta = \frac{1}{n}\sum_{k} (x_k^{\otimes t})(x_k^{\otimes t})^* -
\binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$. -/
theorem design_defect_frobenius_norm_sq {d n : ℕ} (hn : 0 < n) {x : Fin n → CSpace d}
    (hx : ∀ k, ‖x k‖ = 1) (t : ℕ) :
    let Δ := tensorOpMatrix
      (((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) -
        ((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t)
    (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) =
      ((n : ℝ) ^ 2)⁻¹ * (∑ k : Fin n, ∑ ℓ : Fin n, ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t)) -
        (Nat.choose (d + t - 1) t : ℝ)⁻¹ := by
  intro Δ
  have hd : 0 < d := pos_of_norm_eq_one (hx ⟨0, hn⟩)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hw_sum : ∑ _k : Fin n, (n : ℝ)⁻¹ = 1 := by simp [Finset.sum_const, hn_ne]
  have hw := weighted_design_defect_frobenius_norm_sq hd hx hw_sum t
  have hL : (∑ k : Fin n, (((n : ℝ)⁻¹ : ℝ) : ℂ) • rankOneProj (tensorPower (x k) t)) =
      ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) := by
    simp [Finset.smul_sum]
  have hR : (∑ k : Fin n, ∑ ℓ : Fin n,
        (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t)) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ∑ ℓ : Fin n, ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa only [hL, hR] using hw

/-- Weighted frame-potential characterization of `IsWeightedComplexProjectiveTDesign` ($0 < d$):
unit vectors $\{x_k\}_{k \in [n]}$ with nonnegative weights summing to $1$ form a weighted
projective $t$-design if and only if
$\sum_{k,\ell} w_k w_\ell |\langle x_k, x_\ell \rangle|^{2t} = \binom{d+t-1}{t}^{-1}$. -/
theorem isWeightedComplexProjectiveTDesign_iff_potential {d n : ℕ} (hd : 0 < d)
    (x : Fin n → CSpace d) (w : Fin n → ℝ) (t : ℕ) :
    IsWeightedComplexProjectiveTDesign x w t ↔
      (∀ k, ‖x k‖ = 1) ∧ (∀ k, 0 ≤ w k) ∧ (∑ k : Fin n, w k = 1) ∧
        (∑ k : Fin n, ∑ ℓ : Fin n, w k * w ℓ * ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t)) =
          (Nat.choose (d + t - 1) t : ℝ)⁻¹ := by
  rw [isWeightedComplexProjectiveTDesign_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ and_congr_right fun hw_sum ↦ ?_
  let L₁ := ∑ k : Fin n, (w k : ℂ) • rankOneProj (tensorPower (x k) t)
  let L₂ := ((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t
  let Δ := tensorOpMatrix (L₁ - L₂)
  have hfrob := weighted_design_defect_frobenius_norm_sq hd hx hw_sum t
  change (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) = _ at hfrob
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · have hΔ0 : Δ = 0 := by
      change tensorOpMatrix (L₁ - L₂) = 0
      rw [sub_eq_zero.mpr h]
      ext f g; simp [tensorOpMatrix_apply]
    have h0 : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) = 0 := by rw [hΔ0]; simp
    linarith
  · have h0 : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) = 0 := by linarith
    have hfg : ∀ f g : Fin t → Fin d, Δ f g = 0 := fun f g ↦ by
      have hsum_f := (Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦
        Finset.sum_nonneg fun g' _ ↦ sq_nonneg ‖Δ f' g'‖).mp h0 f (Finset.mem_univ f)
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun g' _ ↦
        sq_nonneg ‖Δ f g'‖).mp hsum_f g (Finset.mem_univ g)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine tensorOpMatrix_injective (Matrix.ext fun f g ↦ ?_)
    have hsub := congrFun (congrFun (tensorOpMatrix_sub L₁ L₂) f) g
    rw [Matrix.sub_apply] at hsub
    exact sub_eq_zero.mp (hsub.symm.trans (hfg f g))

private theorem eq_integral_of_mem_homComplexSubspace {d n t : ℕ} (hd : 0 < d)
    (x : Fin n → CSpace d)
    (hgen : ∀ α β : Fin d → ℕ, ∑ j, α j = t → ∑ j, β j = t →
      ((n : ℂ)⁻¹) * ∑ k : Fin n, homMonomial α β (x k) =
        ∫ z : Metric.sphere (0 : CSpace d) 1, homMonomial α β z.1
          ∂(MeasureTheory.complexSphereMeasure d))
    {p : CSpace d → ℂ} (hp : p ∈ homComplexSubspace d t) :
    ((n : ℂ)⁻¹) * ∑ k : Fin n, p (x k) =
      ∫ z : Metric.sphere (0 : CSpace d) 1, p z.1
        ∂(MeasureTheory.complexSphereMeasure d) := by
  have : IsProbabilityMeasure (MeasureTheory.complexSphereMeasure d) :=
    MeasureTheory.isProbabilityMeasure_complexSphereMeasure hd
  suffices h : Integrable (fun z : Metric.sphere (0 : CSpace d) 1 ↦ p z.1)
      (MeasureTheory.complexSphereMeasure d) ∧
      ((n : ℂ)⁻¹) * ∑ k : Fin n, p (x k) =
        ∫ z : Metric.sphere (0 : CSpace d) 1, p z.1
          ∂(MeasureTheory.complexSphereMeasure d) from h.2
  rw [homComplexSubspace_def] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨α, β, hα, hβ, rfl⟩
    exact ⟨((continuous_homMonomial α β).comp continuous_subtype_val).integrable_of_compactSpace,
      hgen α β hα hβ⟩
  · simp
  · intro p₁ p₂ _ _ ⟨hi₁, he₁⟩ ⟨hi₂, he₂⟩
    refine ⟨hi₁.add hi₂, ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
    rw [he₁, he₂, ← integral_add hi₁ hi₂]
  · intro c p₁ _ ⟨hi₁, he₁⟩
    refine ⟨hi₁.smul c, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show (n : ℂ)⁻¹ * (c * ∑ k : Fin n, p₁ (x k)) =
        c * ((n : ℂ)⁻¹ * ∑ k : Fin n, p₁ (x k)) by ring,
      he₁, ← integral_const_mul]

/-- For a nonempty family of unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{C}^d$ and any
$t \in \mathbb{N}$, exact cubature on $\mathrm{Hom}_d(t)$ against the uniform sphere measure is
equivalent to the symmetric-projection identity
$\frac{1}{n} \sum_{k \in [n]} (x_k^{\otimes t})(x_k^{\otimes t})^* =
\binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$. -/
theorem prop_proj2design_a_iff_b {d n : ℕ} (hn : 0 < n) {x : Fin n → CSpace d}
    (hx : ∀ k, ‖x k‖ = 1) (t : ℕ) :
    (∀ p ∈ homComplexSubspace d t,
        ((n : ℂ)⁻¹) * ∑ k : Fin n, p (x k) =
          ∫ z : Metric.sphere (0 : CSpace d) 1, p z.1
            ∂(MeasureTheory.complexSphereMeasure d)) ↔
      ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) =
        ((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t := by
  have hd : 0 < d := pos_of_norm_eq_one (hx ⟨0, hn⟩)
  refine ⟨fun ha ↦ ?_, fun hb p hp ↦ ?_⟩
  · apply tensorOpMatrix_injective
    ext f g
    rw [tensorOpMatrix_smul, tensorOpMatrix_sum, tensorOpMatrix_smul]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      tensorOpMatrix_rankOneProj_tensorPower, ← symProjMatrix_def]
    rw [ha _ (homMonomial_mem_homComplexSubspace (sum_multiIndexCount f)
      (sum_multiIndexCount g)), scaled_symProjMatrix_eq_integral_homMonomial hd]
  · refine eq_integral_of_mem_homComplexSubspace hd x (fun α β hα hβ ↦ ?_) hp
    obtain ⟨f, rfl⟩ := exists_multiIndexCount_eq hα
    obtain ⟨g, rfl⟩ := exists_multiIndexCount_eq hβ
    have hfg := congrFun (congrFun (congrArg tensorOpMatrix hb) f) g
    rw [tensorOpMatrix_smul, tensorOpMatrix_sum, tensorOpMatrix_smul] at hfg
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      tensorOpMatrix_rankOneProj_tensorPower, ← symProjMatrix_def] at hfg
    exact hfg.trans (scaled_symProjMatrix_eq_integral_homMonomial hd f g)

/-- For a nonempty family of unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{C}^d$ and any
$t \in \mathbb{N}$, the symmetric-projection identity
$\frac{1}{n} \sum_{k \in [n]} (x_k^{\otimes t})(x_k^{\otimes t})^* =
\binom{d+t-1}{t}^{-1} \Pi_d^{(t)}$ is equivalent to the $t$-th frame-potential equality
$\frac{1}{n^2} \sum_{k,\ell \in [n]} |\langle x_k, x_\ell \rangle|^{2t} =
\binom{d+t-1}{t}^{-1}$. -/
theorem prop_proj2design_b_iff_c {d n : ℕ} (hn : 0 < n) {x : Fin n → CSpace d}
    (hx : ∀ k, ‖x k‖ = 1) (t : ℕ) :
    ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) =
        ((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t ↔
      ((n : ℝ) ^ 2)⁻¹ * (∑ k : Fin n, ∑ ℓ : Fin n, ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t)) =
        (Nat.choose (d + t - 1) t : ℝ)⁻¹ := by
  let L₁ := ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t)
  let L₂ := ((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t
  let Δ := tensorOpMatrix (L₁ - L₂)
  have hfrob := design_defect_frobenius_norm_sq hn hx t
  change (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) = _ at hfrob
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · have hsub : L₁ - L₂ = 0 := sub_eq_zero.mpr h
    have hΔ0 : Δ = 0 := by
      change tensorOpMatrix (L₁ - L₂) = 0
      rw [hsub]
      ext f g
      simp [tensorOpMatrix_apply]
    have h0 : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) = 0 := by
      rw [hΔ0]; simp
    linarith
  · have h0 : (∑ f : Fin t → Fin d, ∑ g : Fin t → Fin d, ‖Δ f g‖ ^ 2) = 0 := by linarith
    have hfg : ∀ f g : Fin t → Fin d, Δ f g = 0 := by
      intro f g
      have hsum_f := (Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦
        Finset.sum_nonneg fun g' _ ↦ sq_nonneg ‖Δ f' g'‖).mp h0 f (Finset.mem_univ f)
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun g' _ ↦
        sq_nonneg ‖Δ f g'‖).mp hsum_f g (Finset.mem_univ g)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine tensorOpMatrix_injective (Matrix.ext fun f g ↦ ?_)
    have hsub := congrFun (congrFun (tensorOpMatrix_sub L₁ L₂) f) g
    rw [Matrix.sub_apply] at hsub
    exact sub_eq_zero.mp (hsub.symm.trans (hfg f g))

/-- For a nonempty family of unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{C}^d$ and any
$t \in \mathbb{N}$, exact cubature on $\mathrm{Hom}_d(t)$ against the uniform sphere measure is
equivalent to the $t$-th frame-potential equality
$\frac{1}{n^2} \sum_{k,\ell \in [n]} |\langle x_k, x_\ell \rangle|^{2t} =
\binom{d+t-1}{t}^{-1}$. -/
theorem prop_proj2design_a_iff_c {d n : ℕ} (hn : 0 < n) {x : Fin n → CSpace d}
    (hx : ∀ k, ‖x k‖ = 1) (t : ℕ) :
    (∀ p ∈ homComplexSubspace d t,
        ((n : ℂ)⁻¹) * ∑ k : Fin n, p (x k) =
          ∫ z : Metric.sphere (0 : CSpace d) 1, p z.1
            ∂(MeasureTheory.complexSphereMeasure d)) ↔
      ((n : ℝ) ^ 2)⁻¹ * (∑ k : Fin n, ∑ ℓ : Fin n, ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t)) =
        (Nat.choose (d + t - 1) t : ℝ)⁻¹ :=
  (prop_proj2design_a_iff_b hn hx t).trans (prop_proj2design_b_iff_c hn hx t)

/-- For a nonempty family of unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{C}^d$ ($0 < n$) and
$t \in \mathbb{N}$, the cubature rule on $\mathrm{Hom}_d(t)$, the symmetric-projection operator
identity, and the $t$-th frame-potential equality are all equivalent. -/
theorem prop_proj2design {d n : ℕ} (hn : 0 < n) {x : Fin n → CSpace d}
    (hx : ∀ k, ‖x k‖ = 1) (t : ℕ) :
    [∀ p ∈ homComplexSubspace d t,
        ((n : ℂ)⁻¹) * ∑ k : Fin n, p (x k) =
          ∫ z : Metric.sphere (0 : CSpace d) 1, p z.1
            ∂(MeasureTheory.complexSphereMeasure d),
      ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) t) =
        ((Nat.choose (d + t - 1) t : ℂ)⁻¹) • symProjComplex d t,
      ((n : ℝ) ^ 2)⁻¹ * (∑ k : Fin n, ∑ ℓ : Fin n, ‖inner ℂ (x k) (x ℓ)‖ ^ (2 * t)) =
        (Nat.choose (d + t - 1) t : ℝ)⁻¹].TFAE := by
  tfae_have 1 ↔ 2 := prop_proj2design_a_iff_b hn hx t
  tfae_have 2 ↔ 3 := prop_proj2design_b_iff_c hn hx t
  tfae_finish

/-- Every complex projective $(t+1)$-design is also a complex projective $t$-design
(obtained by summing over one coordinate factor). -/
theorem IsComplexProjectiveTDesign.of_succ {d n t : ℕ} {x : Fin n → CSpace d}
    (h : IsComplexProjectiveTDesign x (t + 1)) :
    IsComplexProjectiveTDesign x t := by
  obtain ⟨hn, hx, hb_succ⟩ := h
  have hd : 0 < d := pos_of_norm_eq_one (hx ⟨0, hn⟩)
  have : IsProbabilityMeasure (MeasureTheory.complexSphereMeasure d) :=
    MeasureTheory.isProbabilityMeasure_complexSphereMeasure hd
  refine ⟨hn, hx, (prop_proj2design_a_iff_b hn hx t).mp ?_⟩
  have ha_succ := (prop_proj2design_a_iff_b hn hx (t + 1)).mpr hb_succ
  intro p hp
  refine eq_integral_of_mem_homComplexSubspace hd x (fun α β hα hβ ↦ ?_) hp
  let bump (γ : Fin d → ℕ) (i j : Fin d) : ℕ := γ j + if j = i then 1 else 0
  have hunit : ∀ z : CSpace d, ‖z‖ = 1 →
      homMonomial α β z = ∑ i : Fin d, homMonomial (bump α i) (bump β i) z := by
    intro z hz
    have hnorm : ∑ i : Fin d, z i * star (z i) = 1 := by
      have h1 : ∑ i : Fin d, z i * star (z i) = ((∑ i : Fin d, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, ← EuclideanSpace.norm_sq_eq, hz, one_pow, Complex.ofReal_one]
    have hprod_bump : ∀ (γ : Fin d → ℕ) (g : Fin d → ℂ) (i : Fin d),
        (∏ j : Fin d, g j ^ bump γ i j) = g i * ∏ j : Fin d, g j ^ γ j := by
      intro γ g i
      simp_rw [bump, pow_add, Finset.prod_mul_distrib]
      have hite : (∏ j : Fin d, g j ^ (if j = i then 1 else 0)) = g i := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, pow_one]
        rw [Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj], mul_one]
      rw [hite, mul_comm]
    have hterm : ∀ i : Fin d,
        homMonomial (bump α i) (bump β i) z = (z i * star (z i)) * homMonomial α β z := by
      intro i
      rw [homMonomial_apply, homMonomial_apply, hprod_bump, hprod_bump]
      ring
    simp_rw [hterm, ← Finset.sum_mul, hnorm, one_mul]
  have hsum_bump : ∀ (γ : Fin d → ℕ), ∑ j, γ j = t → ∀ i : Fin d, ∑ j, bump γ i j = t + 1 := by
    intro γ hγ i; simp [bump, Finset.sum_add_distrib, hγ]
  have hlhs : ((n : ℂ)⁻¹) * ∑ k : Fin n, homMonomial α β (x k) =
      ∑ i : Fin d, ((n : ℂ)⁻¹) * ∑ k : Fin n, homMonomial (bump α i) (bump β i) (x k) := by
    simp_rw [fun k ↦ hunit (x k) (hx k)]
    rw [Finset.sum_comm, Finset.mul_sum]
  have hrhs : (∫ z : Metric.sphere (0 : CSpace d) 1, homMonomial α β z.1
        ∂(MeasureTheory.complexSphereMeasure d)) =
      ∑ i : Fin d, ∫ z : Metric.sphere (0 : CSpace d) 1,
        homMonomial (bump α i) (bump β i) z.1 ∂(MeasureTheory.complexSphereMeasure d) := by
    simp_rw [show ∀ z : Metric.sphere (0 : CSpace d) 1,
        homMonomial α β z.1 = ∑ i : Fin d, homMonomial (bump α i) (bump β i) z.1 from
      fun z ↦ hunit z.1 (mem_sphere_zero_iff_norm.mp z.2)]
    exact integral_finset_sum_sphere Finset.univ _ fun i _ ↦
      ((continuous_homMonomial _ _).comp continuous_subtype_val).integrable_of_compactSpace
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun i _ ↦ ha_succ _
    (homMonomial_mem_homComplexSubspace (hsum_bump α hα i) (hsum_bump β hβ i))

end Papers.arxiv_2101_11756

