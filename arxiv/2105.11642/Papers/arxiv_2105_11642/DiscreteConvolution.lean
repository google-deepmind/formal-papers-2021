module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2105_11642.DualConjugation

import Papers.arxiv_2105_11642.CircleMaximizer

/-!
# Convolution on the Integers and Discrete Groups (Section 4)

This module formalizes Section 4 of John J. F. Fournier,
*Fourier majorants that match norms* (`arXiv:2105.11642`):

1. **Theorem 4.1**: for every $g \in L^{2j}(\mathbb{T}_T)$ ($j \ge 1$),
   there exists $G \in L^{2j}(\mathbb{T}_T)$ with $\widehat{G} \ge 0$,
   $\widehat{G}(n) = 0$ wherever $\widehat{(g\overline{g})^{j-1}g}(n) = 0$,
   $\|G\|_{2j} = \|g\|_{2j}$, and $(G\overline{G})^{j-1}G$ majorizing $(g\overline{g})^{j-1}g$,
   together with its trigonometric-polynomial specialization (`theorem_powers_of_g_trigPoly`).
2. **Theorem 4.2**: discrete convolution formulation on `AddMonoidAlgebra ℂ ℤ`
   with involution $\tilde a(n) = \overline{a(-n)}$.
3. **Remark 4.3**: polynomial derivative at $t = 0$ of
   $[(\tilde d * d)^{*j}](1)$ for $d = b + t \delta_\gamma$ on any discrete group $\Gamma$.

Remarks 4.4–4.6 are formalized in `Papers.arxiv_2105_11642.GroupConvolution`.

## Main declarations

* `Papers.arxiv_2105_11642.theorem_powers_of_g`: Theorem 4.1.
* `Papers.arxiv_2105_11642.theorem_powers_of_g_trigPoly`: light version for trigonometric
  polynomials.
* `Papers.arxiv_2105_11642.discreteInvolution`, `Papers.arxiv_2105_11642.discreteGramPow`,
  `Papers.arxiv_2105_11642.discreteAltPow`, `Papers.arxiv_2105_11642.theorem_light_int`:
  Theorem 4.2.
* `Papers.arxiv_2105_11642.groupInvolution`, `Papers.arxiv_2105_11642.groupGramPow`,
  `Papers.arxiv_2105_11642.groupAltPow`,
  `Papers.arxiv_2105_11642.hasDerivAt_groupGramPow_one`,
  `Papers.arxiv_2105_11642.hasDerivAt_discreteGramPow_zero`:
  Remark 4.3.

## Source correspondence

* `main.tex`: Section 4, Theorems 4.1 (`main.tex:1000-1054`) and 4.2 (`main.tex:1176-1220`),
  and Remark 4.3 (`main.tex:1229-1268`).

## Formalization Notes

None.
-/

public section

open AddCircle Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Finset Matrix NNReal

namespace Papers.arxiv_2105_11642

/-! ### Part 1: Theorem 4.1 on $L^{2j}(\mathbb{T}_T)$ -/

section PowersOfG

/-- **Theorem 4.1**: for every positive integer $j \ge 1$ and every
$g \in L^{2j}(\mathbb{T}_T)$, there exists $G \in L^{2j}(\mathbb{T}_T)$ such that:
1. $\widehat{G} \ge 0$;
2. $\widehat{G}(n) = 0$ wherever $\widehat{(g\overline{g})^{j-1}g}(n) = 0$;
3. $\|G\|_{2j} = \|g\|_{2j}$;
4. $(G\overline{G})^{j-1}G$ majorizes $(g\overline{g})^{j-1}g$. -/
theorem theorem_powers_of_g {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 ≤ j)
    {g : AddCircle T → ℂ} (hg : MemLp g (dualEvenExponent j) haarAddCircle) :
    ∃ G : AddCircle T → ℂ, MemLp G (dualEvenExponent j) haarAddCircle ∧
      IsFourierMajorant G G ∧
      (∀ n : ℤ, fourierCoeff (primalPower j g) n = 0 → fourierCoeff G n = 0) ∧
      eLpNorm G (dualEvenExponent j) haarAddCircle =
        eLpNorm g (dualEvenExponent j) haarAddCircle ∧
      IsFourierMajorant (primalPower j g) (primalPower j G) := by
  set f : AddCircle T → ℂ := primalPower j g
  have hf : MemLp f (specialExponent j) haarAddCircle := memLp_primalPower hj hg
  obtain ⟨G_lp, ⟨⟨⟨hG_pd, hG_supp⟩, hG_norm⟩, _, _, hF_maj⟩, _⟩ := theorem_maximizer hj hf
  have h1le_2j : (1 : ℝ≥0∞) ≤ dualEvenExponent j := by
    rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)
  have hG_maj : IsFourierMajorant (G_lp : AddCircle T → ℂ) (G_lp : AddCircle T → ℂ) := by
    rw [isFourierMajorant_iff]
    refine ⟨(Lp.memLp G_lp).integrable h1le_2j, (Lp.memLp G_lp).integrable h1le_2j, fun n ↦ ?_⟩
    have hc : ((fourierCoeff (G_lp : AddCircle T → ℂ) n).re : ℂ) =
        fourierCoeff (G_lp : AddCircle T → ℂ) n :=
      Complex.ext rfl (hG_pd n).1.symm
    refine ⟨(hG_pd n).1, ?_⟩
    conv_lhs => rw [← hc]
    rw [Complex.norm_real, Real.norm_of_nonneg (hG_pd n).2]
  have hnorm_eq : eLpNorm (G_lp : AddCircle T → ℂ) (dualEvenExponent j) haarAddCircle =
      eLpNorm g (dualEvenExponent j) haarAddCircle := by
    have hconj : dualConjugate j f = g := dualConjugate_primalPower hj g
    rw [hconj] at hG_norm
    rw [← ENNReal.ofReal_toReal (Lp.memLp G_lp).eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top, ← Lp.norm_def, hG_norm]
  exact ⟨(G_lp : AddCircle T → ℂ), Lp.memLp G_lp, hG_maj, hG_supp, hnorm_eq, hF_maj⟩

private lemma fourierCoeff_primalPower_trigExpSum_eq_zero {T : ℝ} [Fact (0 < T)]
    {j : ℕ} (hj : 1 ≤ j) (S : Finset ℤ) (a : ℤ → ℂ) :
    ∃ Sf : Finset ℤ, ∀ n ∉ Sf,
      fourierCoeff (primalPower j (trigExpSum (T := T) S a)) n = 0 := by
  let Sconj : Finset ℤ := S.image Neg.neg
  let Ssum : Finset ℤ :=
    (Fintype.piFinset fun _ : Fin (2 * j - 1) ↦ S ∪ Sconj).image (fun u ↦ ∑ i, u i)
  refine ⟨Ssum, fun n hn ↦ ?_⟩
  let g : AddCircle T → ℂ := trigExpSum S a
  have hpt : primalPower j g = g ^ j * (star ∘ g) ^ (j - 1) := by
    ext x
    rw [primalPower_apply, primalOfDualPointwise_def, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply,
      Function.comp_apply]
    have hmul_conj : g x * star (g x) = ((‖g x‖ : ℝ) : ℂ) * ((‖g x‖ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
    have hexp : j = 1 + (j - 1) := by omega
    calc ((‖g x‖ ^ (2 * (j - 1)) : ℝ) : ℂ) * g x
        = (((‖g x‖ : ℝ) : ℂ) * ((‖g x‖ : ℝ) : ℂ)) ^ (j - 1) * g x := by
            rw [Complex.ofReal_pow, pow_mul, sq]
      _ = (g x * star (g x)) ^ (j - 1) * g x := by rw [hmul_conj]
      _ = (g x * g x ^ (j - 1)) * star (g x) ^ (j - 1) := by rw [mul_pow]; ring
      _ = g x ^ j * star (g x) ^ (j - 1) := by rw [← pow_succ']; congr 2; omega
  have hstar_trig : (star ∘ g : AddCircle T → ℂ) =
      trigExpSum Sconj (fun m ↦ star (a (-m))) := by
    ext x
    simp only [Function.comp_apply, g, trigExpSum_apply, star_sum, star_mul', Sconj]
    rw [Finset.sum_image (fun x _ y _ h ↦ neg_inj.mp h)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  let b : ℤ → ℂ := fun m ↦
    (if m ∈ S then a m else 0) + (if m ∈ Sconj then star (a (-m)) else 0)
  have hg_in : ∀ x : AddCircle T,
      g x = trigExpSum (S ∪ Sconj) (fun m ↦ if m ∈ S then a m else 0) x := by
    intro x
    simp only [g, trigExpSum_apply]
    rw [← Finset.sum_subset Finset.subset_union_left (fun m _ hm ↦ by simp [hm])]
    refine Finset.sum_congr rfl fun m hm ↦ by simp [hm]
  have hsg_in : ∀ x : AddCircle T,
      (star ∘ g) x = trigExpSum (S ∪ Sconj) (fun m ↦ if m ∈ Sconj then star (a (-m)) else 0) x := by
    intro x
    rw [hstar_trig]
    simp only [trigExpSum_apply]
    rw [← Finset.sum_subset Finset.subset_union_right (fun m _ hm ↦ by simp [hm])]
    refine Finset.sum_congr rfl fun m hm ↦ by simp [hm]
  have hprod_expand : ∀ x : AddCircle T,
      primalPower j g x =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin (2 * j - 1) ↦ S ∪ Sconj),
          (∏ i : Fin (2 * j - 1),
            (if i.1 < j then (if u i ∈ S then a (u i) else 0)
             else (if u i ∈ Sconj then star (a (-(u i))) else 0))) *
            fourier (∑ i : Fin (2 * j - 1), u i) x := by
    intro x
    rw [hpt, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, hg_in x, hsg_in x]
    set U := S ∪ Sconj
    set c₁ : ℤ → ℂ := fun m ↦ if m ∈ S then a m else 0
    set c₂ : ℤ → ℂ := fun m ↦ if m ∈ Sconj then star (a (-m)) else 0
    have hpow_g : ∀ (k : ℕ) (d : ℤ → ℂ),
        (trigExpSum U d x) ^ k =
          ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ U),
            (∏ i : Fin k, d (u i)) * fourier (∑ i : Fin k, u i) x := by
      intro k d
      induction k with
      | zero =>
          simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty,
            fourier_zero, one_mul]
          have huniv : (Fintype.piFinset fun _ : Fin 0 ↦ U) = {fun _ ↦ 0} := by
            ext u
            simp only [Fintype.mem_piFinset, Finset.mem_singleton]
            refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
          rw [huniv, Finset.sum_singleton]
      | succ k ih =>
          rw [pow_succ', ih, trigExpSum_apply, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun (p : ℤ × (Fin k → ℤ)) _ ↦ Fin.cons p.1 p.2)
            (fun p hp ↦ ?_)
            (fun p₁ _ p₂ _ h ↦ Prod.ext (congrFun h 0) (funext fun i ↦ congrFun h i.succ))
            (fun u hu ↦ ?_) (fun p _ ↦ ?_)
          · simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
            intro i; refine Fin.cases hp.1 (fun r ↦ hp.2 r) i
          · simp only [Fintype.mem_piFinset] at hu
            refine ⟨(u 0, Fin.tail u), ?_, Fin.cons_self_tail u⟩
            simp only [Finset.mem_product, Fintype.mem_piFinset]
            exact ⟨hu 0, fun r ↦ hu r.succ⟩
          · simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
              fourier_add]
            ring
    rw [hpow_g j c₁, hpow_g (j - 1) c₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let e : (Fin j → ℤ) × (Fin (j - 1) → ℤ) ≃ (Fin (2 * j - 1) → ℤ) :=
      { toFun := fun p i ↦ if h : i.1 < j then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - j, by omega⟩
        invFun := fun u ↦ (fun r ↦ u ⟨r.1, by omega⟩, fun r ↦ u ⟨j + r.1, by omega⟩)
        left_inv := fun p ↦ Prod.ext
          (funext fun r ↦ by simp [r.2])
          (funext fun r ↦ by
            have h1 : ¬ (j + r.1 < j) := by omega
            simp [h1])
        right_inv := fun u ↦ funext fun i ↦ by
          dsimp only
          split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h)) }
    refine Finset.sum_bij (fun p _ ↦ e p)
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ e.injective h) (fun u hu ↦ ?_) (fun p _ ↦ ?_)
    · simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro i
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs with hlt
      · exact hp.1 _
      · exact hp.2 _
    · refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      simp only [Fintype.mem_piFinset] at hu
      simp only [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨fun r ↦ hu _, fun r ↦ hu _⟩
    · have hsum_eq : ∑ i : Fin (2 * j - 1), e p i =
          (∑ i : Fin j, p.1 i) + ∑ i : Fin (j - 1), p.2 i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * j - 1) ↦ i.1 < j)]
        congr 1
        · refine Finset.sum_bij (fun (i : Fin (2 * j - 1)) hi ↦
              (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin j → ℕ) h))
            (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
            (fun i hi ↦ ?_)
          have hlt : i.1 < j := (Finset.mem_filter.mp hi).2
          simp only [e, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
        · refine Finset.sum_bij (fun (i : Fin (2 * j - 1)) hi ↦
              (⟨i.1 - j, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (j - 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ h ↦ by
              have h1 := (Finset.mem_filter.mp hi₁).2
              have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg (Fin.val : Fin (j - 1) → ℕ) h
              ext; dsimp at hv; omega)
            (fun r _ ↦ ⟨⟨j + r.1, by have hr := r.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (Nat.add_sub_cancel_left j r.1)⟩)
            (fun i hi ↦ ?_)
          have hge : ¬ i.1 < j := (Finset.mem_filter.mp hi).2
          simp only [e, Equiv.coe_fn_mk, hge, ↓reduceDIte]
      have hprod_eq : (∏ i : Fin (2 * j - 1),
          if i.1 < j then c₁ (e p i) else c₂ (e p i)) =
          (∏ i : Fin j, c₁ (p.1 i)) * ∏ i : Fin (j - 1), c₂ (p.2 i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin (2 * j - 1) ↦ i.1 < j)]
        congr 1
        · refine Finset.prod_bij (fun (i : Fin (2 * j - 1)) hi ↦
              (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin j → ℕ) h))
            (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
            (fun i hi ↦ ?_)
          have hlt : i.1 < j := (Finset.mem_filter.mp hi).2
          simp only [e, Equiv.coe_fn_mk, hlt, ↓reduceDIte, ↓reduceIte]
        · refine Finset.prod_bij (fun (i : Fin (2 * j - 1)) hi ↦
              (⟨i.1 - j, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (j - 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ h ↦ by
              have h1 := (Finset.mem_filter.mp hi₁).2
              have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg (Fin.val : Fin (j - 1) → ℕ) h
              ext; dsimp at hv; omega)
            (fun r _ ↦ ⟨⟨j + r.1, by have hr := r.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (Nat.add_sub_cancel_left j r.1)⟩)
            (fun i hi ↦ ?_)
          have hge : ¬ i.1 < j := (Finset.mem_filter.mp hi).2
          simp only [e, Equiv.coe_fn_mk, hge, ↓reduceDIte, ↓reduceIte]
      rw [hsum_eq, hprod_eq, fourier_add]
      ring
  dsimp only [g] at hprod_expand
  change ∫ x : AddCircle T, fourier (-n) x • primalPower j (trigExpSum S a) x ∂haarAddCircle = 0
  simp_rw [fun x ↦ hprod_expand x, Finset.smul_sum]
  let PiU := Fintype.piFinset (fun _ : Fin (2 * j - 1) ↦ S ∪ Sconj)
  let coeffU : (Fin (2 * j - 1) → ℤ) → ℂ := fun u ↦
    ∏ i : Fin (2 * j - 1),
      if i.1 < j then (if u i ∈ S then a (u i) else 0)
      else (if u i ∈ Sconj then star (a (-(u i))) else 0)
  have hint_u : ∀ u : Fin (2 * j - 1) → ℤ, Integrable (fun x : AddCircle T ↦
      fourier (-n) x • (coeffU u * fourier (∑ i, u i) x)) haarAddCircle := fun u ↦
    (((fourier _).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _).bdd_mul
      (fourier (-n)).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])
  have hsum_int : ∀ s : Finset (Fin (2 * j - 1) → ℤ),
      (∫ x : AddCircle T, ∑ u ∈ s,
        fourier (-n) x • (coeffU u * fourier (∑ i, u i) x) ∂haarAddCircle) =
      ∑ u ∈ s, ∫ x : AddCircle T,
        fourier (-n) x • (coeffU u * fourier (∑ i, u i) x) ∂haarAddCircle := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hu ih =>
        simp_rw [Finset.sum_insert hu]
        have hint_s : Integrable (fun x : AddCircle T ↦
            ∑ v ∈ s, fourier (-n) x • (coeffU v * fourier (∑ i, v i) x)) haarAddCircle := by
          clear ih hu u
          induction s using Finset.induction_on with
          | empty => simp
          | @insert v s hv ihs => simp_rw [Finset.sum_insert hv]; exact (hint_u v).add ihs
        rw [MeasureTheory.integral_add (hint_u u) hint_s, ih]
  rw [hsum_int]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  change fourierCoeff (fun x : AddCircle T ↦ coeffU u * fourier (∑ i, u i) x) n = 0
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  have hne : ∑ i : Fin (2 * j - 1), u i ≠ n := fun h ↦ hn (Finset.mem_image.mpr ⟨u, hu, h⟩)
  simp [Ne.symm hne]

/-- **Light version of Theorem 4.1 (`main.tex:1052-1054`)**: when $g$ is a
trigonometric polynomial, the function $G$ of Theorem 4.1 is also a trigonometric polynomial. -/
theorem theorem_powers_of_g_trigPoly {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 ≤ j)
    (S : Finset ℤ) (a : ℤ → ℂ) :
    let g : AddCircle T → ℂ := trigExpSum S a
    ∃ (Sf : Finset ℤ) (b : ℤ → ℂ),
      let G : AddCircle T → ℂ := trigExpSum Sf b
      IsFourierMajorant G G ∧
      (∀ n : ℤ, fourierCoeff (primalPower j g) n = 0 → fourierCoeff G n = 0) ∧
      eLpNorm G (dualEvenExponent j) haarAddCircle =
        eLpNorm g (dualEvenExponent j) haarAddCircle ∧
      IsFourierMajorant (primalPower j g) (primalPower j G) := by
  intro g
  have hg_cont : Continuous g := continuous_trigExpSum S a
  have hg_mem : MemLp g (dualEvenExponent j) haarAddCircle :=
    hg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨G₀, hG₀_mem, hG₀_maj, hG₀_supp, hG₀_norm, hF₀_maj⟩ := theorem_powers_of_g hj hg_mem
  obtain ⟨Sf, hSf⟩ := fourierCoeff_primalPower_trigExpSum_eq_zero (T := T) hj S a
  let b : ℤ → ℂ := fun n ↦ fourierCoeff G₀ n
  let G : AddCircle T → ℂ := trigExpSum Sf b
  have hG_cont : Continuous G := continuous_trigExpSum Sf b
  have hG_mem : MemLp G (dualEvenExponent j) haarAddCircle :=
    hG_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hfc_eq : ∀ n : ℤ, fourierCoeff G n = fourierCoeff G₀ n := by
    intro n
    dsimp [G]
    rw [fourierCoeff_trigExpSum]
    split_ifs with hn
    · rfl
    · exact (hG₀_supp n (hSf n hn)).symm
  have hG_ae : G =ᵐ[haarAddCircle] G₀ := by
    have hG2 : MemLp G 2 haarAddCircle := hG_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
    have h2le : (2 : ℝ≥0∞) ≤ dualEvenExponent j := by
      rw [dualEvenExponent_def]; exact_mod_cast (show 2 ≤ 2 * j by omega)
    have hG₀_in2 : MemLp G₀ 2 haarAddCircle := hG₀_mem.mono_exponent h2le
    have hu_eq : hG2.toLp G = hG₀_in2.toLp G₀ := by
      apply (fourierBasis (T := T)).repr.injective
      ext n
      rw [fourierBasis_repr, fourierBasis_repr,
        fourierCoeff_congr_ae hG2.coeFn_toLp,
        fourierCoeff_congr_ae hG₀_in2.coeFn_toLp, hfc_eq n]
    filter_upwards [hG2.coeFn_toLp, hG₀_in2.coeFn_toLp, Lp.ext_iff.mp hu_eq] with x hx1 hx2 hx3
    rw [← hx1, ← hx2, hx3]
  refine ⟨Sf, b, ?_, ?_, ?_, ?_⟩
  · rw [isFourierMajorant_iff] at hG₀_maj ⊢
    have h1le : (1 : ℝ≥0∞) ≤ dualEvenExponent j := by
      rw [dualEvenExponent_def]; exact_mod_cast (show 1 ≤ 2 * j by omega)
    refine ⟨hG_mem.integrable h1le, hG_mem.integrable h1le, fun n ↦ ?_⟩
    rw [hfc_eq n]
    exact hG₀_maj.2.2 n
  · intro n hfn
    rw [hfc_eq n]
    exact hG₀_supp n hfn
  · rw [eLpNorm_congr_ae hG_ae, hG₀_norm]
  · have hF_ae : primalPower j G =ᵐ[haarAddCircle] primalPower j G₀ := by
      filter_upwards [hG_ae] with x hx
      rw [primalPower_apply, primalPower_apply, hx]
    rw [isFourierMajorant_iff] at hF₀_maj ⊢
    refine ⟨(memLp_primalPower hj hg_mem).integrable (one_le_specialExponent hj),
      (memLp_primalPower hj hG_mem).integrable (one_le_specialExponent hj), fun n ↦ ?_⟩
    rw [fourierCoeff_congr_ae hF_ae]
    exact hF₀_maj.2.2 n

end PowersOfG

/-! ### Part 2: Discrete Convolution on `ℤ` and Theorem 4.2 -/

section IntConvolution

/-- The involution $\tilde a(n) = \overline{a(-n)}$ on finitely supported sequences on $\mathbb{Z}$,
corresponding to complex conjugation of trigonometric polynomials. -/
noncomputable def discreteInvolution (a : AddMonoidAlgebra ℂ ℤ) : AddMonoidAlgebra ℂ ℤ :=
  AddMonoidAlgebra.ofCoeff
    ((a.coeff.embDomain (Equiv.neg ℤ)).mapRange (starRingEnd ℂ) (map_zero _))

@[simp]
lemma coeff_discreteInvolution (a : AddMonoidAlgebra ℂ ℤ) (n : ℤ) :
    (discreteInvolution a).coeff n = starRingEnd ℂ (a.coeff (-n)) := by
  unfold discreteInvolution
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, Finsupp.embDomain_apply]
  have hex : ∃ x : ℤ, (Equiv.neg ℤ) x = n := ⟨-n, neg_neg n⟩
  split_ifs with h
  · have hch : h.choose = -n := by
      have hspec : -h.choose = n := h.choose_spec
      linarith
    rw [hch]
  · exact absurd hex h

/-- The $j$-th convolution power $(\tilde a * a)^{*j}$ in `AddMonoidAlgebra ℂ ℤ`. -/
noncomputable def discreteGramPow (j : ℕ) (a : AddMonoidAlgebra ℂ ℤ) : AddMonoidAlgebra ℂ ℤ :=
  (discreteInvolution a * a) ^ j

theorem discreteGramPow_def (j : ℕ) (a : AddMonoidAlgebra ℂ ℤ) :
    discreteGramPow j a = (discreteInvolution a * a) ^ j := by rfl

/-- The alternating $(2j-1)$-fold convolution product $(a * \tilde a)^{*(j-1)} * a$ in
`AddMonoidAlgebra ℂ ℤ`. -/
noncomputable def discreteAltPow (j : ℕ) (a : AddMonoidAlgebra ℂ ℤ) : AddMonoidAlgebra ℂ ℤ :=
  (a * discreteInvolution a) ^ (j - 1) * a

theorem discreteAltPow_def (j : ℕ) (a : AddMonoidAlgebra ℂ ℤ) :
    discreteAltPow j a = (a * discreteInvolution a) ^ (j - 1) * a := by rfl

/-- The trigonometric polynomial $\sum_{n \in \mathrm{supp}(a)} a(n) e_n$ associated to a
finitely supported sequence $a \in \mathbb{C}[\mathbb{Z}]$. -/
noncomputable def trigPolyOfSeq {T : ℝ} (a : AddMonoidAlgebra ℂ ℤ) : AddCircle T → ℂ :=
  trigExpSum a.coeff.support (fun n ↦ a.coeff n)

lemma trigPolyOfSeq_eq_sum {T : ℝ} (a : AddMonoidAlgebra ℂ ℤ) (S : Finset ℤ)
    (hS : a.coeff.support ⊆ S) (x : AddCircle T) :
    trigPolyOfSeq a x = ∑ n ∈ S, a.coeff n * fourier n x := by
  unfold trigPolyOfSeq
  rw [trigExpSum_apply]
  refine Finset.sum_subset hS fun n _ hn ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

lemma fourierCoeff_trigPolyOfSeq {T : ℝ} [Fact (0 < T)] (a : AddMonoidAlgebra ℂ ℤ) (n : ℤ) :
    fourierCoeff (trigPolyOfSeq (T := T) a) n = a.coeff n := by
  unfold trigPolyOfSeq
  rw [fourierCoeff_trigExpSum]
  split_ifs with hn
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hn).symm

lemma trigPolyOfSeq_discreteInvolution {T : ℝ} (a : AddMonoidAlgebra ℂ ℤ) :
    trigPolyOfSeq (T := T) (discreteInvolution a) = star ∘ trigPolyOfSeq (T := T) a := by
  ext x
  simp only [Function.comp_apply, trigPolyOfSeq, trigExpSum_apply, star_sum]
  refine Finset.sum_bij (fun (n : ℤ) _ ↦ (-n : ℤ))
    (fun n hn ↦ ?_) (fun n₁ _ n₂ _ h ↦ neg_inj.mp h) (fun m hm ↦ ?_) (fun n _ ↦ ?_)
  · simp only [Finsupp.mem_support_iff, coeff_discreteInvolution, ne_eq, map_eq_zero] at hn ⊢
    exact hn
  · refine ⟨-m, ?_, neg_neg m⟩
    simp only [Finsupp.mem_support_iff, coeff_discreteInvolution, neg_neg, ne_eq,
      map_eq_zero] at hm ⊢
    exact hm
  · simp [coeff_discreteInvolution]

lemma trigPolyOfSeq_mul {T : ℝ} (a b : AddMonoidAlgebra ℂ ℤ) :
    trigPolyOfSeq (T := T) (a * b) = trigPolyOfSeq (T := T) a * trigPolyOfSeq (T := T) b := by
  ext x
  let S : Finset ℤ :=
    ((a.coeff.support ×ˢ b.coeff.support).image (fun p ↦ p.1 + p.2)) ∪ (a * b).coeff.support
  rw [trigPolyOfSeq_eq_sum (a * b) S Finset.subset_union_right x]
  simp only [Pi.mul_apply, trigPolyOfSeq, trigExpSum_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hcoeff : ∀ n : ℤ, (a * b).coeff n =
      ∑ m₁ ∈ a.coeff.support, ∑ m₂ ∈ b.coeff.support,
        if m₁ + m₂ = n then a.coeff m₁ * b.coeff m₂ else 0 := by
    intro n
    rw [AddMonoidAlgebra.coeff_mul]
    rfl
  simp_rw [hcoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  have hmem : m₁ + m₂ ∈ S :=
    Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, rfl⟩))
  rw [Finset.sum_eq_single (m₁ + m₂)]
  · simp only [↓reduceIte, fourier_add]
    ring
  · intro n _ hne
    simp [Ne.symm hne]
  · intro hnot; exact absurd hmem hnot

lemma trigPolyOfSeq_one {T : ℝ} :
    trigPolyOfSeq (T := T) (1 : AddMonoidAlgebra ℂ ℤ) = fun _ ↦ 1 := by
  ext x
  unfold trigPolyOfSeq
  rw [trigExpSum_apply, Finset.sum_eq_single 0]
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    simp
  · intro n _ hn
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    simp [Ne.symm hn]
  · intro h0
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at h0
    simp at h0

lemma trigPolyOfSeq_pow {T : ℝ} (a : AddMonoidAlgebra ℂ ℤ) (k : ℕ) :
    trigPolyOfSeq (T := T) (a ^ k) = (trigPolyOfSeq (T := T) a) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, trigPolyOfSeq_one]; rfl
  | succ k ih => rw [pow_succ, pow_succ, trigPolyOfSeq_mul, ih]

lemma trigPolyOfSeq_discreteGramPow {T : ℝ} (j : ℕ) (a : AddMonoidAlgebra ℂ ℤ) (x : AddCircle T) :
    trigPolyOfSeq (T := T) (discreteGramPow j a) x =
      ((‖trigPolyOfSeq (T := T) a x‖ ^ (2 * j) : ℝ) : ℂ) := by
  unfold discreteGramPow
  rw [trigPolyOfSeq_pow, Pi.pow_apply, trigPolyOfSeq_mul, Pi.mul_apply,
    trigPolyOfSeq_discreteInvolution, Function.comp_apply, Complex.star_def,
    mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, ← pow_mul]
  exact (Complex.ofReal_pow (‖trigPolyOfSeq (T := T) a x‖) (2 * j)).symm

lemma trigPolyOfSeq_discreteAltPow {T : ℝ} {j : ℕ} (_hj : 1 ≤ j) (a : AddMonoidAlgebra ℂ ℤ) :
    trigPolyOfSeq (T := T) (discreteAltPow j a) = primalPower j (trigPolyOfSeq (T := T) a) := by
  ext x
  unfold discreteAltPow
  rw [primalPower_apply, primalOfDualPointwise_def, trigPolyOfSeq_mul, Pi.mul_apply,
    trigPolyOfSeq_pow, Pi.pow_apply, trigPolyOfSeq_mul, Pi.mul_apply,
    trigPolyOfSeq_discreteInvolution, Function.comp_apply]
  have hmul_star : trigPolyOfSeq (T := T) a x * star (trigPolyOfSeq (T := T) a x) =
      ((‖trigPolyOfSeq (T := T) a x‖ : ℝ) : ℂ) * ((‖trigPolyOfSeq (T := T) a x‖ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
  rw [hmul_star, ← sq, ← pow_mul, ← Complex.ofReal_pow]

lemma discreteGramPow_zero_eq_eLpNorm_pow {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 ≤ j)
    (a : AddMonoidAlgebra ℂ ℤ) :
    (discreteGramPow j a).coeff 0 =
      (((eLpNorm (trigPolyOfSeq (T := T) a) (dualEvenExponent j) haarAddCircle).toReal ^
        (2 * j) : ℝ) : ℂ) := by
  rw [← fourierCoeff_trigPolyOfSeq (T := T)]
  change ∫ x : AddCircle T, fourier (-(0 : ℤ)) x •
    trigPolyOfSeq (T := T) (discreteGramPow j a) x ∂haarAddCircle = _
  simp_rw [neg_zero, fourier_zero, one_smul, trigPolyOfSeq_discreteGramPow]
  have hcont : Continuous (trigPolyOfSeq (T := T) a) := by
    unfold trigPolyOfSeq
    exact continuous_trigExpSum _ _
  have hint_r : Integrable (fun x : AddCircle T ↦
      ‖trigPolyOfSeq (T := T) a x‖ ^ (2 * j)) haarAddCircle :=
    (hcont.norm.pow (2 * j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint_r
  change ∫ x : AddCircle T,
    Complex.ofRealCLM (‖trigPolyOfSeq (T := T) a x‖ ^ (2 * j)) ∂haarAddCircle = _
  rw [hcomm]
  have hcoe : ∀ y : ℝ, Complex.ofRealCLM y = (y : ℂ) := fun _ ↦ rfl
  rw [hcoe]
  congr 1
  have hmem : MemLp (trigPolyOfSeq (T := T) a) (dualEvenExponent j) haarAddCircle :=
    hcont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hfp := hmem.eLpNorm_eq_integral_rpow_norm (dualEvenExponent_ne_zero hj)
    (dualEvenExponent_ne_top j)
  have hfp_r := congrArg ENNReal.toReal hfp
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)] at hfp_r
  rw [dualEvenExponent_def] at hfp_r ⊢
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at hfp_r ⊢
  rw [hfp_r, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : 2 * j ≠ 0)), Real.rpow_one]

/-- **Theorem 4.2** on `AddMonoidAlgebra ℂ ℤ`: given a positive integer $j$
and a finitely supported sequence $a \in \mathbb{C}[\mathbb{Z}]$, let
$c = (a * \tilde a)^{*(j-1)} * a$. There exists $b \in \mathbb{C}[\mathbb{Z}]$ such that:
1. $b \ge 0$ ($\mathrm{Im}\,b(n) = 0$ and $\mathrm{Re}\,b(n) \ge 0$ for all $n$);
2. $b$ vanishes off $\mathrm{supp}(c)$;
3. $[(\tilde b * b)^{*j}](0) = [(\tilde a * a)^{*j}](0)$;
4. $(b * \tilde b)^{*(j-1)} * b \ge |c|$ pointwise on $\mathbb{Z}$. -/
theorem theorem_light_int {j : ℕ} (hj : 1 ≤ j) (a : AddMonoidAlgebra ℂ ℤ) :
    let c : AddMonoidAlgebra ℂ ℤ := discreteAltPow j a
    ∃ b : AddMonoidAlgebra ℂ ℤ,
      (∀ n : ℤ, (b.coeff n).im = 0 ∧ 0 ≤ (b.coeff n).re) ∧
      (∀ n : ℤ, c.coeff n = 0 → b.coeff n = 0) ∧
      (discreteGramPow j b).coeff 0 = (discreteGramPow j a).coeff 0 ∧
      (∀ n : ℤ, ((discreteAltPow j b).coeff n).im = 0 ∧
        ‖c.coeff n‖ ≤ ((discreteAltPow j b).coeff n).re) := by
  intro c
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨Sf, coeff_b, hG_maj, hG_supp, hG_norm, hF_maj⟩ :=
    theorem_powers_of_g_trigPoly (T := (1 : ℝ)) hj a.coeff.support (fun n ↦ a.coeff n)
  let hsupp_b : ∀ n : ℤ, (if n ∈ Sf then coeff_b n else 0) ≠ 0 → n ∈ Sf := fun n hn ↦ by
    by_contra hnot
    simp [hnot] at hn
  let b : AddMonoidAlgebra ℂ ℤ :=
    AddMonoidAlgebra.ofCoeff (Finsupp.onFinset Sf (fun n ↦ if n ∈ Sf then coeff_b n else 0) hsupp_b)
  have hb_eq_sf : ∀ n ∈ Sf, b.coeff n = coeff_b n := by
    intro n hn
    change (Finsupp.onFinset Sf (fun n ↦ if n ∈ Sf then coeff_b n else 0) hsupp_b) n = coeff_b n
    rw [Finsupp.onFinset_apply]
    simp only [hn, ↓reduceIte]
  have hb_coeff : ∀ n : ℤ, b.coeff n = fourierCoeff (trigExpSum (T := (1 : ℝ)) Sf coeff_b) n := by
    intro n
    change (Finsupp.onFinset Sf (fun n ↦ if n ∈ Sf then coeff_b n else 0) hsupp_b) n = _
    rw [Finsupp.onFinset_apply, fourierCoeff_trigExpSum]
  have htrig_b : trigPolyOfSeq (T := (1 : ℝ)) b = trigExpSum (T := (1 : ℝ)) Sf coeff_b := by
    ext x
    unfold trigPolyOfSeq
    rw [trigExpSum_apply, trigExpSum_apply]
    have hsub : b.coeff.support ⊆ Sf := by
      intro n hn
      rw [Finsupp.mem_support_iff, hb_coeff n, fourierCoeff_trigExpSum] at hn
      by_contra hnot
      simp [hnot] at hn
    rw [← Finset.sum_subset hsub fun n hnSf hn ↦ by
      rw [← hb_eq_sf n hnSf, Finsupp.notMem_support_iff.mp hn, zero_mul]]
    refine Finset.sum_congr rfl fun n hnSupp ↦ ?_
    rw [← hb_eq_sf n (hsub hnSupp)]
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hb_coeff n]
    refine ⟨(hG_maj.2.2 n).1, ?_⟩
    have hc : ((fourierCoeff (trigExpSum (T := (1 : ℝ)) Sf coeff_b) n).re : ℂ) =
        fourierCoeff (trigExpSum (T := (1 : ℝ)) Sf coeff_b) n :=
      Complex.ext rfl (hG_maj.2.2 n).1.symm
    have h1 := (hG_maj.2.2 n).2
    conv_lhs at h1 => rw [← hc]
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [(abs_le.mp h1).1]
  · intro n hcn
    rw [hb_coeff n]
    refine hG_supp n ?_
    change fourierCoeff (primalPower j (trigPolyOfSeq (T := (1 : ℝ)) a)) n = 0
    rw [← trigPolyOfSeq_discreteAltPow (T := (1 : ℝ)) hj a, fourierCoeff_trigPolyOfSeq]
    exact hcn
  · rw [discreteGramPow_zero_eq_eLpNorm_pow (T := (1 : ℝ)) hj b,
      discreteGramPow_zero_eq_eLpNorm_pow (T := (1 : ℝ)) hj a, htrig_b]
    congr 2
    exact congrArg ENNReal.toReal hG_norm
  · intro n
    have hc_eq : c.coeff n = fourierCoeff (primalPower j (trigPolyOfSeq (T := (1 : ℝ)) a)) n := by
      rw [← trigPolyOfSeq_discreteAltPow (T := (1 : ℝ)) hj a, fourierCoeff_trigPolyOfSeq]
    have hFb_eq : (discreteAltPow j b).coeff n =
        fourierCoeff (primalPower j (trigExpSum (T := (1 : ℝ)) Sf coeff_b)) n := by
      rw [← htrig_b, ← trigPolyOfSeq_discreteAltPow (T := (1 : ℝ)) hj b, fourierCoeff_trigPolyOfSeq]
    rw [hc_eq, hFb_eq]
    exact hF_maj.2.2 n

end IntConvolution

/-! ### Part 3: Discrete Groups $\Gamma$ and Trace Ideals (Remarks 4.3–4.6) -/

section GroupAndTraceCounterparts

/-- The involution $\tilde a(\gamma) = \overline{a(\gamma^{-1})}$ on the group algebra
`MonoidAlgebra ℂ Γ` of any discrete group $\Gamma$. -/
noncomputable def groupInvolution {Γ : Type*} [Group Γ] (a : MonoidAlgebra ℂ Γ) :
    MonoidAlgebra ℂ Γ :=
  MonoidAlgebra.ofCoeff
    ((a.coeff.embDomain (Equiv.inv Γ)).mapRange (starRingEnd ℂ) (map_zero _))

@[simp]
lemma coeff_groupInvolution {Γ : Type*} [Group Γ] (a : MonoidAlgebra ℂ Γ) (γ : Γ) :
    (groupInvolution a).coeff γ = starRingEnd ℂ (a.coeff γ⁻¹) := by
  unfold groupInvolution
  rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, Finsupp.embDomain_apply]
  have hex : ∃ x : Γ, (Equiv.inv Γ) x = γ := ⟨γ⁻¹, inv_inv γ⟩
  split_ifs with h
  · have hch : h.choose = γ⁻¹ := by
      have hspec : (h.choose)⁻¹ = γ := h.choose_spec
      rw [← inv_inv h.choose, hspec]
    rw [hch]
  · exact absurd hex h

@[simp]
lemma groupInvolution_add {Γ : Type*} [Group Γ] (a b : MonoidAlgebra ℂ Γ) :
    groupInvolution (a + b) = groupInvolution a + groupInvolution b := by
  ext γ; simp

@[simp]
lemma groupInvolution_single {Γ : Type*} [Group Γ] (γ : Γ) (z : ℂ) :
    groupInvolution (MonoidAlgebra.single γ z) = MonoidAlgebra.single γ⁻¹ (starRingEnd ℂ z) := by
  ext δ
  simp only [coeff_groupInvolution, MonoidAlgebra.coeff_single]
  by_cases h : γ = δ⁻¹
  · subst h; simp
  · have h' : γ⁻¹ ≠ δ := fun heq ↦ h (by rw [← heq, inv_inv])
    simp [h, h']

lemma coeff_mul_one_comm {Γ : Type*} [Group Γ] (u v : MonoidAlgebra ℂ Γ) :
    (u * v).coeff 1 = (v * u).coeff 1 := by
  classical
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  change (∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
      if x * y = 1 then u.coeff x * v.coeff y else 0) =
    ∑ y ∈ v.coeff.support, ∑ x ∈ u.coeff.support,
      if y * x = 1 then v.coeff y * u.coeff x else 0
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : x * y = 1 ↔ y * x = 1 := mul_eq_one_iff_eq_inv.trans
    ⟨fun h ↦ by rw [h, mul_inv_cancel], fun h ↦ eq_inv_of_mul_eq_one_right h⟩
  by_cases h : x * y = 1
  · simp [h, hiff.mp h, mul_comm]
  · simp [h, mt hiff.mpr h]

lemma coeff_single_inv_mul_one {Γ : Type*} [Group Γ] (γ : Γ) (u : MonoidAlgebra ℂ Γ) :
    (MonoidAlgebra.single γ⁻¹ (1 : ℂ) * u).coeff 1 = u.coeff γ := by
  classical
  rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff γ (fun m' _ ↦
    ⟨fun h ↦ by simpa using congrArg (γ * ·) h, fun h ↦ by simp [h]⟩), one_mul]

lemma coeff_mul_single_one {Γ : Type*} [Group Γ] (u : MonoidAlgebra ℂ Γ) (γ : Γ) :
    (u * MonoidAlgebra.single γ (1 : ℂ)).coeff 1 = u.coeff γ⁻¹ := by
  classical
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul γ⁻¹ (fun m' _ ↦
    ⟨fun h ↦ by simpa using congrArg (· * γ⁻¹) h, fun h ↦ by simp [h]⟩), mul_one]

lemma coeff_groupInvolution_altPow {Γ : Type*} [Group Γ] (j : ℕ) (b : MonoidAlgebra ℂ Γ) :
    groupInvolution ((b * groupInvolution b) ^ (j - 1) * b) =
      (groupInvolution b * b) ^ (j - 1) * groupInvolution b := by
  have hmul : ∀ u v : MonoidAlgebra ℂ Γ,
      groupInvolution (u * v) = groupInvolution v * groupInvolution u := by
    intro u v
    ext γ
    classical
    rw [coeff_groupInvolution, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
    change starRingEnd ℂ (∑ x ∈ u.coeff.support, ∑ y ∈ v.coeff.support,
      if x * y = γ⁻¹ then u.coeff x * v.coeff y else 0) =
      ∑ x ∈ (groupInvolution v).coeff.support, ∑ y ∈ (groupInvolution u).coeff.support,
        if x * y = γ then (groupInvolution v).coeff x * (groupInvolution u).coeff y else 0
    simp only [map_sum, map_mul, apply_ite (starRingEnd ℂ), map_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_bij (fun x _ ↦ x⁻¹)
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ inv_inj.mp h) (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    · simp only [Finsupp.mem_support_iff, coeff_groupInvolution, inv_inv, ne_eq,
        map_eq_zero] at hx ⊢
      exact hx
    · refine ⟨x⁻¹, ?_, inv_inv x⟩
      simp only [Finsupp.mem_support_iff, coeff_groupInvolution, ne_eq, map_eq_zero] at hx ⊢
      exact hx
    · refine Finset.sum_bij (fun y _ ↦ y⁻¹)
        (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ inv_inj.mp h) (fun y hy ↦ ?_) (fun y _ ↦ ?_)
      · simp only [Finsupp.mem_support_iff, coeff_groupInvolution, inv_inv, ne_eq,
          map_eq_zero] at hy ⊢
        exact hy
      · refine ⟨y⁻¹, ?_, inv_inv y⟩
        simp only [Finsupp.mem_support_iff, coeff_groupInvolution, ne_eq, map_eq_zero] at hy ⊢
        exact hy
      · simp only [coeff_groupInvolution, inv_inv]
        have hiff : y * x = γ⁻¹ ↔ x⁻¹ * y⁻¹ = γ := by
          rw [← _root_.mul_inv_rev, inv_eq_iff_eq_inv]
        by_cases h : y * x = γ⁻¹
        · simp [h, hiff.mp h, mul_comm]
        · simp [h, mt hiff.mpr h]
  have hinv_inv : ∀ u : MonoidAlgebra ℂ Γ, groupInvolution (groupInvolution u) = u := by
    intro u; ext γ; simp
  have hshift : ∀ k : ℕ, (b * groupInvolution b) ^ k * b = b * (groupInvolution b * b) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc (b * groupInvolution b) ^ (k + 1) * b
            = ((b * groupInvolution b) ^ k * (b * groupInvolution b)) * b := by rw [pow_succ]
          _ = ((b * groupInvolution b) ^ k * b) * (groupInvolution b * b) := by
                simp only [mul_assoc]
          _ = (b * (groupInvolution b * b) ^ k) * (groupInvolution b * b) := by rw [ih]
          _ = b * ((groupInvolution b * b) ^ k * (groupInvolution b * b)) := by
                simp only [mul_assoc]
          _ = b * (groupInvolution b * b) ^ (k + 1) := by rw [← pow_succ]
  have hpow : ∀ k : ℕ, groupInvolution ((groupInvolution b * b) ^ k) =
      (groupInvolution b * b) ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [pow_zero]
        ext γ
        simp only [coeff_groupInvolution, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
        by_cases h : (1 : Γ) = γ
        · subst h; simp
        · have h' : (1 : Γ) ≠ γ⁻¹ := fun heq ↦ h (by rw [← inv_inv γ, ← heq, inv_one])
          simp [h, h']
    | succ k ih =>
        calc groupInvolution ((groupInvolution b * b) ^ (k + 1))
            = groupInvolution ((groupInvolution b * b) ^ k * (groupInvolution b * b)) := by
                rw [pow_succ]
          _ = groupInvolution (groupInvolution b * b) *
                groupInvolution ((groupInvolution b * b) ^ k) := hmul _ _
          _ = (groupInvolution b * b) * (groupInvolution b * b) ^ k := by
                rw [hmul, hinv_inv, ih]
          _ = (groupInvolution b * b) ^ (k + 1) := (pow_succ' _ k).symm
  rw [hshift (j - 1), hmul, hpow]

/-- The $j$-th convolution power $[(\tilde a * a)^{*j}]$ in `MonoidAlgebra ℂ Γ`. -/
noncomputable def groupGramPow {Γ : Type*} [Group Γ] (j : ℕ) (a : MonoidAlgebra ℂ Γ) :
    MonoidAlgebra ℂ Γ :=
  (groupInvolution a * a) ^ j

theorem groupGramPow_def {Γ : Type*} [Group Γ] (j : ℕ) (a : MonoidAlgebra ℂ Γ) :
    groupGramPow j a = (groupInvolution a * a) ^ j := by rfl

/-- The alternating $(2j-1)$-fold convolution product $(a * \tilde a)^{*(j-1)} * a$ in
`MonoidAlgebra ℂ Γ`. -/
noncomputable def groupAltPow {Γ : Type*} [Group Γ] (j : ℕ) (a : MonoidAlgebra ℂ Γ) :
    MonoidAlgebra ℂ Γ :=
  (a * groupInvolution a) ^ (j - 1) * a

theorem groupAltPow_def {Γ : Type*} [Group Γ] (j : ℕ) (a : MonoidAlgebra ℂ Γ) :
    groupAltPow j a = (a * groupInvolution a) ^ (j - 1) * a := by rfl

/-- **Remark 4.3**: for any discrete group $\Gamma$, $j \ge 1$,
$b \in \mathbb{C}[\Gamma]$, and $\gamma \in \Gamma$, setting $d(t) = b + t \delta_\gamma$,
the derivative at $t = 0$ of $\mathrm{Re}([(\tilde d(t) * d(t))^{*j}](1))$ is
$2j \, \mathrm{Re}([(b * \tilde b)^{*(j-1)} * b](\gamma))$. -/
theorem hasDerivAt_groupGramPow_one {Γ : Type*} [Group Γ] {j : ℕ} (hj : 1 ≤ j)
    (b : MonoidAlgebra ℂ Γ) (γ : Γ) :
    HasDerivAt
      (fun t : ℝ ↦ ((groupGramPow j (b + MonoidAlgebra.single γ (t : ℂ))).coeff 1).re)
      (2 * (j : ℝ) * ((groupAltPow j b).coeff γ).re) 0 := by
  let P : MonoidAlgebra ℂ Γ := groupInvolution b * b
  let δγ : MonoidAlgebra ℂ Γ := MonoidAlgebra.single γ 1
  let δγ' : MonoidAlgebra ℂ Γ := MonoidAlgebra.single γ⁻¹ 1
  let Q : MonoidAlgebra ℂ Γ := δγ' * b + groupInvolution b * δγ
  let S : MonoidAlgebra ℂ Γ := δγ' * δγ
  have hd_prod : ∀ t : ℝ,
      groupInvolution (b + MonoidAlgebra.single γ (t : ℂ)) *
        (b + MonoidAlgebra.single γ (t : ℂ)) =
      P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S := by
    intro t
    have h1 : MonoidAlgebra.single γ (t : ℂ) = (t : ℂ) • δγ := by
      ext x; simp [δγ, MonoidAlgebra.coeff_single]
    have h2 : groupInvolution (MonoidAlgebra.single γ (t : ℂ)) = (t : ℂ) • δγ' := by
      ext x; simp [δγ', MonoidAlgebra.coeff_single]
    rw [groupInvolution_add, h2, h1]
    dsimp [P, Q, S]
    simp only [add_mul, mul_add, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_smul, sq]
    module
  -- Expand `(P + t • Q + (t^2) • S)^j` as a finite sum over `Fin j → Fin 3`
  have hpoly : ∃ (rem : ℝ → ℝ) (C : ℝ),
      (∀ t : ℝ, ((groupGramPow j (b + MonoidAlgebra.single γ (t : ℂ))).coeff 1).re =
        ((P ^ j).coeff 1).re + t * (2 * (j : ℝ) * ((groupAltPow j b).coeff γ).re) +
          t ^ 2 * rem t) ∧
      (∀ t : ℝ, |t| ≤ 1 → |rem t| ≤ C) := by
    let term : Fin 3 → MonoidAlgebra ℂ Γ := ![P, Q, S]
    let weight : (Fin j → Fin 3) → ℕ := fun u ↦ ∑ i : Fin j, (u i).1
    let wordProd : ∀ {m : ℕ}, (Fin m → Fin 3) → MonoidAlgebra ℂ Γ :=
      fun u ↦ (List.ofFn fun i ↦ term (u i)).prod
    have hprod_expand : ∀ (m : ℕ) (t : ℝ),
        (P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S) ^ m =
          ∑ u : Fin m → Fin 3,
            ((t ^ (∑ i : Fin m, (u i).1) : ℝ) : ℂ) • wordProd u := by
      intro m t
      have hsum3 : P + (t : ℂ) • Q + ((t ^ 2 : ℝ) : ℂ) • S =
          ∑ k : Fin 3, ((t ^ k.1 : ℝ) : ℂ) • term k := by
        simp [Fin.sum_univ_three, term, add_assoc]
      rw [hsum3]
      clear hsum3
      induction m with
      | zero =>
          simp only [pow_zero]
          rw [Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
          · simp [wordProd]
          · intro u _ hu; exfalso; apply hu; ext i; exact Fin.elim0 i
          · intro h; exfalso; apply h; exact Finset.mem_univ _
      | succ k ih =>
          rw [pow_succ', ih, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun (p : Fin 3 × (Fin k → Fin 3)) _ ↦ Fin.cons p.1 p.2)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun p₁ _ p₂ _ h ↦ Prod.ext
              (Fin.ext (congrArg Fin.val (congrFun h 0)))
              (funext fun i ↦ Fin.ext (congrArg Fin.val (congrFun h i.succ))))
            (fun u _ ↦ ⟨(u 0, Fin.tail u), Finset.mem_univ _, Fin.cons_self_tail u⟩)
            (fun p _ ↦ ?_)
          simp only [wordProd, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ,
            Fin.cons_zero, Fin.cons_succ, pow_add, Complex.ofReal_mul, smul_smul,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          rw [mul_comm ((t ^ ∑ i : Fin k, (p.2 i).1 : ℝ) : ℂ)]
    let c_coeff : (Fin j → Fin 3) → ℝ := fun u ↦ ((wordProd u).coeff 1).re
    have hcoeff_finset_sum : ∀ (s : Finset (Fin j → Fin 3))
        (f : (Fin j → Fin 3) → MonoidAlgebra ℂ Γ) (x : Γ),
        (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
      intro s f x
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
            Finset.sum_insert ha]
    have hcoeff_sum : ∀ t : ℝ,
        ((groupGramPow j (b + MonoidAlgebra.single γ (t : ℂ))).coeff 1).re =
          ∑ u : Fin j → Fin 3, t ^ weight u * c_coeff u := by
      intro t
      unfold groupGramPow
      rw [hd_prod t, hprod_expand j t, hcoeff_finset_sum Finset.univ]
      simp only [Complex.re_sum, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, c_coeff, weight]
    -- Partition `Fin j → Fin 3` by `weight u = 0`, `weight u = 1`, `weight u ≥ 2`
    let U0 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ weight u = 0)
    let U1 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ weight u = 1)
    let U2 := Finset.univ.filter (fun u : Fin j → Fin 3 ↦ 2 ≤ weight u)
    have hU0_eq : ∑ u ∈ U0, c_coeff u = ((P ^ j).coeff 1).re := by
      rw [Finset.sum_eq_single (fun _ ↦ 0)]
      · simp [c_coeff, wordProd, term, List.ofFn_const, List.prod_replicate]
      · intro u hu hne
        simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and, weight] at hu
        exfalso; apply hne; ext i
        have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Nat.zero_le _) |>.mp hu i
          (Finset.mem_univ i)
        exact h0
      · intro hnot; exfalso; apply hnot; simp [U0, weight]
    have hU1_eq : ∑ u ∈ U1, c_coeff u =
        2 * (j : ℝ) * ((groupAltPow j b).coeff γ).re := by
      have hbij : ∑ r ∈ Finset.range j, ((P ^ r * Q * P ^ (j - 1 - r)).coeff 1).re =
          ∑ u ∈ U1, c_coeff u := by
        refine Finset.sum_bij (fun r _ ↦ fun i : Fin j ↦ if i.1 = r then 1 else 0)
          (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun u hu ↦ ?_) (fun r hr ↦ ?_)
        · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, weight, Finset.mem_range]
            at hr ⊢
          have hsum_ite : (∑ i : Fin j, (if i.1 = r then (1 : Fin 3) else 0).1) =
              ∑ i : Fin j, if i = ⟨r, hr⟩ then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = ⟨r, hr⟩
            · subst hi; simp
            · have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
              simp [hi, hne]
          rw [hsum_ite, Finset.sum_ite_eq']
          simp
        · have hr₁_lt : r₁ < j := Finset.mem_range.mp hr₁
          have hval := congrFun h ⟨r₁, hr₁_lt⟩
          simp only [↓reduceIte] at hval
          split_ifs at hval with heq
          · exact heq
          · exact absurd (congrArg Fin.val hval) (by simp)
        · simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and, weight] at hu
          have hex : ∃ i₀ : Fin j, (u i₀).1 = 1 ∧ ∀ i : Fin j, i ≠ i₀ → (u i).1 = 0 := by
            by_contra! hall
            have hle : ∀ i : Fin j, (u i).1 ≤ 1 := fun i ↦ by
              have hle1 : (u i).1 ≤ ∑ r : Fin j, (u r).1 :=
                Finset.single_le_sum (f := fun r : Fin j ↦ (u r).1)
                  (fun r _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              omega
            have hne0 : ∃ i₀ : Fin j, (u i₀).1 ≠ 0 := by
              by_contra! h0
              simp [h0] at hu
            obtain ⟨i₀, hi₀⟩ := hne0
            have hi₀_eq : (u i₀).1 = 1 := by have := hle i₀; omega
            obtain ⟨i₁, hi₁_ne, hi₁_pos⟩ := hall i₀ hi₀_eq
            have hge2 : 2 ≤ ∑ r : Fin j, (u r).1 := by
              have hsub : ({i₀, i₁} : Finset (Fin j)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun r : Fin j ↦ (u r).1) hsub (fun r _ _ ↦ Nat.zero_le _)
              rw [Finset.sum_pair hi₁_ne.symm] at hsum2
              omega
            omega
          obtain ⟨i₀, hi₀_1, hi₀_0⟩ := hex
          refine ⟨i₀.1, Finset.mem_range.mpr i₀.2, ?_⟩
          ext i
          by_cases hi : i = i₀
          · subst hi; simp only [↓reduceIte]; exact hi₀_1.symm
          · have hne_val : i.1 ≠ i₀.1 := fun h ↦ hi (Fin.ext h)
            simp only [hne_val, ↓reduceIte]
            exact (hi₀_0 i hi).symm
        · have hr_lt : r < j := Finset.mem_range.mp hr
          dsimp [c_coeff, wordProd]
          congr 1
          have hprod : ∀ (m : ℕ) (s : ℕ) (hs : s < m),
              (List.ofFn fun i : Fin m ↦ term (if i.1 = s then (1 : Fin 3) else 0)).prod =
                P ^ s * Q * P ^ (m - 1 - s) := by
            intro m
            induction m with
            | zero => intro s hs; omega
            | succ k ih =>
                intro s hs
                rw [List.ofFn_succ, List.prod_cons]
                rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
                · simp only [Fin.val_zero, ↓reduceIte, term, Matrix.cons_val_zero,
                    Matrix.cons_val_one, pow_zero, one_mul, Nat.sub_zero]
                  have htail : (List.ofFn fun i : Fin k ↦
                      (![P, Q, S] : Fin 3 → MonoidAlgebra ℂ Γ)
                        (if (i.succ).1 = 0 then 1 else 0)).prod = P ^ k := by
                    simp [List.ofFn_const, List.prod_replicate]
                  rw [htail]
                  simp
                · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
                  have hs'_lt : s' < k := Nat.lt_of_succ_lt_succ hs
                  have h0 : ¬ ((0 : Fin (k + 1)).1 = s' + 1) := by simp
                  simp only [h0, ↓reduceIte, term, Matrix.cons_val_zero, Fin.val_succ,
                    Nat.succ_inj]
                  rw [ih s' hs'_lt]
                  have hexp : k + 1 - 1 - s'.succ = k - 1 - s' := by omega
                  rw [hexp, pow_succ', ← mul_assoc, ← mul_assoc]
          have hcoeff_eq := congrArg MonoidAlgebra.coeff (hprod j r hr_lt).symm
          exact congrFun (congrArg DFunLike.coe hcoeff_eq) 1
      rw [← hbij]
      have hterm_eq : ∀ r ∈ Finset.range j,
          ((P ^ r * Q * P ^ (j - 1 - r)).coeff 1).re =
            2 * ((groupAltPow j b).coeff γ).re := by
        intro r hr
        have hr_lt : r < j := Finset.mem_range.mp hr
        have hsum_exp : (j - 1 - r) + r = j - 1 := by omega
        have hcyc : (P ^ r * Q * P ^ (j - 1 - r)).coeff 1 = (Q * P ^ (j - 1)).coeff 1 := by
          rw [mul_assoc (P ^ r), coeff_mul_one_comm (P ^ r) (Q * P ^ (j - 1 - r)),
            mul_assoc Q, ← pow_add, hsum_exp]
        rw [hcyc]
        dsimp [Q, P, δγ', δγ, groupAltPow]
        rw [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, Complex.add_re]
        have ht1 : ((MonoidAlgebra.single γ⁻¹ 1 * b * (groupInvolution b * b) ^ (j - 1)).coeff 1) =
            ((b * groupInvolution b) ^ (j - 1) * b).coeff γ := by
          rw [mul_assoc (MonoidAlgebra.single γ⁻¹ 1), coeff_single_inv_mul_one]
          congr 2
          clear hr hr_lt hsum_exp
          induction j - 1 with
          | zero => simp
          | succ m ih =>
              calc b * (groupInvolution b * b) ^ (m + 1)
                  = b * ((groupInvolution b * b) ^ m * (groupInvolution b * b)) := by rw [pow_succ]
                _ = (b * (groupInvolution b * b) ^ m) * (groupInvolution b * b) := by
                      simp only [mul_assoc]
                _ = ((b * groupInvolution b) ^ m * b) * (groupInvolution b * b) := by rw [ih]
                _ = ((b * groupInvolution b) ^ m * (b * groupInvolution b)) * b := by
                      simp only [mul_assoc]
                _ = (b * groupInvolution b) ^ (m + 1) * b := by rw [← pow_succ]
        have ht2 : ((groupInvolution b * MonoidAlgebra.single γ 1 *
            (groupInvolution b * b) ^ (j - 1)).coeff 1) =
            starRingEnd ℂ (((b * groupInvolution b) ^ (j - 1) * b).coeff γ) := by
          rw [coeff_mul_one_comm (groupInvolution b * MonoidAlgebra.single γ 1),
            ← mul_assoc, coeff_mul_single_one]
          have hinv := coeff_groupInvolution_altPow j b
          have hγ := congrArg (fun x : MonoidAlgebra ℂ Γ ↦ x.coeff γ⁻¹) hinv
          rw [coeff_groupInvolution, inv_inv] at hγ
          exact hγ.symm
        rw [ht1, ht2, Complex.conj_re]
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    refine ⟨fun t ↦ ∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u,
      ∑ u ∈ U2, |c_coeff u|, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hcoeff_sum t]
      have hpart : (Finset.univ : Finset (Fin j → Fin 3)) = U0 ∪ U1 ∪ U2 := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_union, U0, U1, U2, Finset.mem_filter, true_and,
          true_iff]
        omega
      have hdisj01 : Disjoint U0 U1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hdisj012 : Disjoint (U0 ∪ U1) U2 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
      rw [hpart, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
      have hs0 : ∑ u ∈ U0, t ^ weight u * c_coeff u = ((P ^ j).coeff 1).re := by
        rw [← hU0_eq]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      have hs1 : ∑ u ∈ U1, t ^ weight u * c_coeff u =
          t * (2 * (j : ℝ) * ((groupAltPow j b).coeff γ).re) := by
        rw [← hU1_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      have hs2 : ∑ u ∈ U2, t ^ weight u * c_coeff u =
          t ^ 2 * ∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [← mul_assoc, ← pow_add]
        congr 2; omega
      rw [hs0, hs1, hs2]
    · calc |∑ u ∈ U2, t ^ (weight u - 2) * c_coeff u|
          ≤ ∑ u ∈ U2, |t ^ (weight u - 2) * c_coeff u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ U2, |c_coeff u| := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [abs_mul, abs_pow]
            have hp : |t| ^ (weight u - 2) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
            exact mul_le_of_le_one_left (abs_nonneg _) hp
  obtain ⟨rem, C, hrem_eq, hrem_bdd⟩ := hpoly
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := min 1 (ε / (|C| + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine eventually_nhdsWithin_iff.mpr
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht_ball ht_ne ↦ ?_)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
  have ht_le1 : |t| ≤ 1 := le_trans ht_ball.le (min_le_left _ _)
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, zero_add, hrem_eq t, hrem_eq 0]
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [add_assoc ((P ^ j).coeff 1).re, add_sub_cancel_left]
  have hdiff : (t * (2 * (j : ℝ) * ((groupAltPow j b).coeff γ).re) + t ^ 2 * rem t) / t -
      2 * (j : ℝ) * ((groupAltPow j b).coeff γ).re = t * rem t := by
    rw [add_div, mul_div_cancel_left₀ _ ht_ne, sq, mul_assoc t t (rem t),
      mul_div_cancel_left₀ _ ht_ne]
    ring
  rw [hdiff, abs_mul]
  have h1 : |t| < ε / (|C| + 1) := lt_of_lt_of_le ht_ball (min_le_right _ _)
  have h2 : |rem t| ≤ |C| := le_trans (hrem_bdd t ht_le1) (le_abs_self C)
  calc |t| * |rem t| ≤ |t| * |C| := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    _ ≤ (ε / (|C| + 1)) * |C| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg C)
    _ < (ε / (|C| + 1)) * (|C| + 1) := by
        exact mul_lt_mul_of_pos_left (lt_add_one |C|) (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- **Remark 4.3** specialized to `AddMonoidAlgebra ℂ ℤ`. -/
theorem hasDerivAt_discreteGramPow_zero {j : ℕ} (hj : 1 ≤ j)
    (b : AddMonoidAlgebra ℂ ℤ) (n : ℤ) :
    HasDerivAt
      (fun t : ℝ ↦ ((discreteGramPow j (b + AddMonoidAlgebra.single n (t : ℂ))).coeff 0).re)
      (2 * (j : ℝ) * ((discreteAltPow j b).coeff n).re) 0 := by
  let e : AddMonoidAlgebra ℂ ℤ ≃+* MonoidAlgebra ℂ (Multiplicative ℤ) :=
    AddMonoidAlgebra.toMultiplicative ℂ ℤ
  have he_coeff : ∀ (u : AddMonoidAlgebra ℂ ℤ) (m : ℤ),
      (e u).coeff (Multiplicative.ofAdd m) = u.coeff m := by
    intro u m
    change (u.coeff.mapDomain Multiplicative.ofAdd) (Multiplicative.ofAdd m) = u.coeff m
    rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; simp
  have he_inv : ∀ u : AddMonoidAlgebra ℂ ℤ, e (discreteInvolution u) = groupInvolution (e u) := by
    intro u
    ext γ
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
    rw [he_coeff, coeff_discreteInvolution, coeff_groupInvolution, ← ofAdd_neg, he_coeff]
  have he_gram : ∀ u : AddMonoidAlgebra ℂ ℤ, e (discreteGramPow j u) = groupGramPow j (e u) := by
    intro u
    unfold discreteGramPow groupGramPow
    rw [map_pow, map_mul, he_inv]
  have he_alt : ∀ u : AddMonoidAlgebra ℂ ℤ, e (discreteAltPow j u) = groupAltPow j (e u) := by
    intro u
    unfold discreteAltPow groupAltPow
    rw [map_mul, map_pow, map_mul, he_inv]
  have h := hasDerivAt_groupGramPow_one (Γ := Multiplicative ℤ) hj (e b) (Multiplicative.ofAdd n)
  have hfun : (fun t : ℝ ↦ ((groupGramPow j (e b + MonoidAlgebra.single (Multiplicative.ofAdd n)
      (t : ℂ))).coeff 1).re) =
      (fun t : ℝ ↦ ((discreteGramPow j (b + AddMonoidAlgebra.single n (t : ℂ))).coeff 0).re) := by
    ext t
    have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (0 : ℤ) := rfl
    have hs : e (AddMonoidAlgebra.single n (t : ℂ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd n) (t : ℂ) := by
      ext γ
      obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
      rw [he_coeff]
      change (Finsupp.single n (t : ℂ)) m =
        (Finsupp.single (Multiplicative.ofAdd n) (t : ℂ)) (Multiplicative.ofAdd m)
      simp [Finsupp.single_apply]
    rw [← hs, ← map_add, ← he_gram, h1, he_coeff]
  have hderiv : 2 * (j : ℝ) * ((groupAltPow j (e b)).coeff (Multiplicative.ofAdd n)).re =
      2 * (j : ℝ) * ((discreteAltPow j b).coeff n).re := by
    rw [← he_alt, he_coeff]
  rwa [hfun, hderiv] at h

end GroupAndTraceCounterparts

end Papers.arxiv_2105_11642
