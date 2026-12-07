module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Nonlinear Fourier transform
   and probability distributions", arXiv:2108.10158 (v1), https://arxiv.org/abs/2108.10158.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2108_10158.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Dyson Expansion, Ordered Simplices, and Alternating Polytopes

This module formalizes the continuous ordered simplex `Δ_d(x)`, the alternating-sum polytopes
`\widehat{D}_d(l)` and `D_d(l)`, the Dyson series terms for the gauged AKNS–ZS initial value
problem (`Eq. (6)`), their specialization to real-valued potentials (`Eq. (9)`),
and their constant-potential factorization (`Eq. (10)`) from Sections 1–2 of
Pavle Saksida's *Nonlinear Fourier transform and probability distributions* (`arXiv:2108.10158v1`).

## Main declarations

* `Papers.arxiv_2108_10158.orderedSimplex`: the `d`-dimensional ordered simplex
  `Δ_d(x) = {t ∈ ℝ^d | x ≥ t_0 ≥ ⋯ ≥ t_{d-1} ≥ 0}`.
* `Papers.arxiv_2108_10158.altSumReal`: alternating coordinate sum `∑_{j=0}^{d-1} (-1)^j t_j`.
* `Papers.arxiv_2108_10158.polytopeHat`, `polytopeProj`: polytope `\widehat{D}_d(l)` and its
  orthogonal projection `D_d(l)` onto `x_d = 0`.
* `Papers.arxiv_2108_10158.volume_orderedSimplex`: `volume (Δ_d(x)) = ENNReal.ofReal (x^d / d!)`.
* `Papers.arxiv_2108_10158.dysonTerm`, `dysonSeries`: iterated simplex integrals and Dyson
  series (`Eq. (6)`).
* `Papers.arxiv_2108_10158.dysonTerm_ofReal_entry`: real-potential reduction (`Eq. (9)`).
* `Papers.arxiv_2108_10158.dysonTerm_const_entry`: constant-potential term factorization
  (`Eq. (10)`).
-/

public section

namespace Papers.arxiv_2108_10158

open Complex Matrix MeasureTheory Set
open scoped Interval ENNReal

/-! ### Ordered Simplex `Δ_d(x)` and Alternating-Sum Polytopes -/

/-- The `d`-dimensional ordered simplex `Δ_d(x) = {t ∈ ℝ^d | x ≥ t_0 ≥ ⋯ ≥ t_{d-1} ≥ 0}`. -/
def orderedSimplex (d : ℕ) (x : ℝ) : Set (Fin d → ℝ) :=
  {t | (∀ i : Fin d, 0 ≤ t i ∧ t i ≤ x) ∧ Antitone t}

/-- Alternating sum `∑_{j=0}^{d-1} (-1)^j t_j` on `Fin d → ℝ`. -/
def altSumReal {d : ℕ} (t : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (-1 : ℝ) ^ (j : ℕ) * t j

/-- The polytope `\widehat{D}_d(l) = {t ∈ Δ_d(1) | ∑_{j=0}^{d-1} (-1)^j t_j = l}`. -/
def polytopeHat (d : ℕ) (l : ℝ) : Set (Fin d → ℝ) :=
  {t ∈ orderedSimplex d 1 | altSumReal t = l}

/-- Orthogonal projection `D_d(l)` of `\widehat{D}_d(l)` onto the hyperplane `x_d = 0`. -/
def polytopeProj (d : ℕ) (l : ℝ) : Set (Fin (d - 1) → ℝ) :=
  {y | ∃ t ∈ polytopeHat d l,
    ∀ i : Fin (d - 1), t ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ = y i}

theorem mem_orderedSimplex_iff {d : ℕ} {x : ℝ} {t : Fin d → ℝ} :
    t ∈ orderedSimplex d x ↔ (∀ i : Fin d, 0 ≤ t i ∧ t i ≤ x) ∧ Antitone t := by
  rfl

theorem mem_polytopeHat_iff {d : ℕ} {l : ℝ} {t : Fin d → ℝ} :
    t ∈ polytopeHat d l ↔ t ∈ orderedSimplex d 1 ∧ altSumReal t = l := by
  rfl

theorem mem_polytopeProj_iff {d : ℕ} {l : ℝ} {y : Fin (d - 1) → ℝ} :
    y ∈ polytopeProj d l ↔
      ∃ t ∈ polytopeHat d l,
        ∀ i : Fin (d - 1), t ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ = y i := by
  rfl

theorem altSumReal_apply {d : ℕ} (t : Fin d → ℝ) :
    altSumReal t = ∑ j : Fin d, (-1 : ℝ) ^ (j : ℕ) * t j := by
  rfl

@[simp]
theorem orderedSimplex_zero (x : ℝ) : orderedSimplex 0 x = univ := by
  ext t
  simp [orderedSimplex, Antitone]

theorem orderedSimplex_eq_empty_of_neg {d : ℕ} {x : ℝ} (hd : 0 < d) (hx : x < 0) :
    orderedSimplex d x = ∅ := by
  ext t
  simp only [orderedSimplex, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h _
  obtain ⟨h0, h1⟩ := h ⟨0, hd⟩
  linarith

theorem isClosed_orderedSimplex (d : ℕ) (x : ℝ) : IsClosed (orderedSimplex d x) := by
  have heq : orderedSimplex d x =
      (⋂ i : Fin d, {t : Fin d → ℝ | 0 ≤ t i}) ∩
      (⋂ i : Fin d, {t : Fin d → ℝ | t i ≤ x}) ∩
      (⋂ p : {p : Fin d × Fin d // p.1 ≤ p.2}, {t : Fin d → ℝ | t p.1.2 ≤ t p.1.1}) := by
    ext t
    simp only [orderedSimplex, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall,
      Prod.forall, Antitone]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun i ↦ (h1 i).1, fun i ↦ (h1 i).2⟩, fun a b hab ↦ h2 hab⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun i ↦ ⟨h1 i, h2 i⟩, fun a b hab ↦ h3 a b hab⟩⟩
  rw [heq]
  refine ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const)).inter ?_
  exact isClosed_iInter fun p ↦
    isClosed_le (continuous_apply p.1.2) (continuous_apply p.1.1)

theorem measurableSet_orderedSimplex (d : ℕ) (x : ℝ) : MeasurableSet (orderedSimplex d x) :=
  (isClosed_orderedSimplex d x).measurableSet

theorem isCompact_orderedSimplex (d : ℕ) (x : ℝ) : IsCompact (orderedSimplex d x) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := 0) (b := x))
    (isClosed_orderedSimplex d x) ?_
  intro t ht
  simp only [mem_pi, mem_univ, mem_Icc, forall_true_left]
  exact ht.1

theorem mem_orderedSimplex_succ_iff {d : ℕ} {x : ℝ} {t : Fin (d + 1) → ℝ} :
    t ∈ orderedSimplex (d + 1) x ↔
      t 0 ∈ Icc (0 : ℝ) x ∧ Fin.tail t ∈ orderedSimplex d (t 0) := by
  constructor
  · rintro ⟨hb, hant⟩
    refine ⟨hb 0, ⟨fun i ↦ ⟨(hb i.succ).1, hant (Fin.zero_le i.succ)⟩, fun i j hij ↦ ?_⟩⟩
    exact hant (Fin.succ_le_succ_iff.mpr hij)
  · rintro ⟨h0, htail, hant⟩
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.cases h0 (fun i ↦ ?_) j
      exact ⟨(htail i).1, (htail i).2.trans h0.2⟩
    · by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; exact le_rfl
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
          exact (htail j').2
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
        by_cases hj : j = 0
        · subst hj
          exact absurd (le_antisymm hij (Fin.zero_le _)) (Fin.succ_ne_zero i')
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
          exact hant (Fin.succ_le_succ_iff.mp hij)

theorem altSumReal_succ {d : ℕ} (t : Fin (d + 1) → ℝ) :
    altSumReal t = t 0 - altSumReal (Fin.tail t) := by
  simp only [altSumReal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ', neg_mul, Fin.tail, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem altSumReal_nonneg_and_le {d : ℕ} {x : ℝ} (hx : 0 ≤ x) {t : Fin d → ℝ}
    (ht : t ∈ orderedSimplex d x) : 0 ≤ altSumReal t ∧ altSumReal t ≤ x := by
  induction d generalizing x with
  | zero =>
    simp [altSumReal, hx]
  | succ d ih =>
    rw [mem_orderedSimplex_succ_iff] at ht
    obtain ⟨h0, htail⟩ := ht
    rw [mem_Icc] at h0
    obtain ⟨ih1, ih2⟩ := ih h0.1 htail
    rw [altSumReal_succ]
    constructor <;> linarith

theorem polytopeHat_eq_empty_of_lt_zero {d : ℕ} {l : ℝ} (hl : l < 0) :
    polytopeHat d l = ∅ := by
  ext t
  simp only [polytopeHat, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro ht _
  linarith [(altSumReal_nonneg_and_le zero_le_one ht).1]

theorem polytopeHat_eq_empty_of_one_lt {d : ℕ} {l : ℝ} (hl : 1 < l) :
    polytopeHat d l = ∅ := by
  ext t
  simp only [polytopeHat, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro ht _
  linarith [(altSumReal_nonneg_and_le zero_le_one ht).2]

/-! ### Recursive Integration and Volume of `Δ_d(x)` -/

private def headTailEquiv (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0

private lemma measurePreserving_headTailEquiv (d : ℕ) :
    MeasurePreserving (headTailEquiv d) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0

private def sliceSimplex (d : ℕ) (x : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {p | p.1 ∈ Icc (0 : ℝ) x ∧ p.2 ∈ orderedSimplex d p.1}

private lemma isClosed_sliceSimplex (d : ℕ) (x : ℝ) : IsClosed (sliceSimplex d x) := by
  have heq : sliceSimplex d x = (Icc (0 : ℝ) x ×ˢ univ) ∩
      (⋂ i : Fin d, {p : ℝ × (Fin d → ℝ) | 0 ≤ p.2 i}) ∩
      (⋂ i : Fin d, {p : ℝ × (Fin d → ℝ) | p.2 i ≤ p.1}) ∩
      (⋂ q : {q : Fin d × Fin d // q.1 ≤ q.2},
        {p : ℝ × (Fin d → ℝ) | p.2 q.1.2 ≤ p.2 q.1.1}) := by
    ext p
    simp only [sliceSimplex, orderedSimplex, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ,
      and_true, mem_iInter, Subtype.forall, Prod.forall, Antitone]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨⟨⟨h0, fun i ↦ (h1 i).1⟩, fun i ↦ (h1 i).2⟩,
        fun a b hab ↦ h2 hab⟩,
      fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦ ⟨h0, fun i ↦ ⟨h1 i, h2 i⟩, fun a b hab ↦ h3 a b hab⟩⟩
  rw [heq]
  refine (((isClosed_Icc.prod isClosed_univ).inter
    (isClosed_iInter fun i ↦
      isClosed_le continuous_const
        ((continuous_apply i).comp (continuous_snd (X := ℝ) (Y := Fin d → ℝ))))).inter
    (isClosed_iInter fun i ↦
      isClosed_le ((continuous_apply i).comp (continuous_snd (X := ℝ) (Y := Fin d → ℝ)))
        (continuous_fst (X := ℝ) (Y := Fin d → ℝ)))).inter ?_
  exact isClosed_iInter fun q ↦
    isClosed_le ((continuous_apply q.1.2).comp (continuous_snd (X := ℝ) (Y := Fin d → ℝ)))
      ((continuous_apply q.1.1).comp (continuous_snd (X := ℝ) (Y := Fin d → ℝ)))

private lemma isCompact_sliceSimplex (d : ℕ) (x : ℝ) : IsCompact (sliceSimplex d x) := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := x)).prod
      (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := (0 : ℝ)) (b := x)))
    (isClosed_sliceSimplex d x) ?_
  rintro ⟨t₀, s⟩ ⟨ht₀, hs, _⟩
  exact ⟨ht₀, fun i _ ↦ ⟨(hs i).1, (hs i).2.trans ht₀.2⟩⟩

private lemma preimage_headTailEquiv_sliceSimplex (d : ℕ) (x : ℝ) :
    (headTailEquiv d) ⁻¹' sliceSimplex d x = orderedSimplex (d + 1) x := by
  ext t
  simp only [mem_preimage, headTailEquiv, MeasurableEquiv.piFinSuccAbove_apply, sliceSimplex,
    mem_ofPred_eq]
  exact mem_orderedSimplex_succ_iff.symm

/-- Lebesgue measure of the `d`-dimensional ordered simplex `Δ_d(x)` for `0 ≤ x`. -/
theorem volume_orderedSimplex (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    volume (orderedSimplex d x) = ENNReal.ofReal (x ^ d / (d.factorial : ℝ)) := by
  induction d generalizing x with
  | zero =>
    have hvol : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
      have hpi : (univ : Set (Fin 0 → ℝ)) = univ.pi (fun _ ↦ univ) := by ext; simp
      rw [hpi]
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) (univ.pi fun _ ↦ univ) = 1
      rw [Measure.pi_pi]
      simp
    simp [hvol]
  | succ d ih =>
    have hmp := measurePreserving_headTailEquiv d
    have hset : MeasurableSet (sliceSimplex d x) := (isClosed_sliceSimplex d x).measurableSet
    rw [← preimage_headTailEquiv_sliceSimplex d x, hmp.measure_preimage hset.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hset]
    have hsec : ∀ t₀ : ℝ, volume (Prod.mk t₀ ⁻¹' sliceSimplex d x) =
        (Icc (0 : ℝ) x).indicator (fun s ↦ ENNReal.ofReal (s ^ d / (d.factorial : ℝ))) t₀ := by
      intro t₀
      by_cases ht₀ : t₀ ∈ Icc (0 : ℝ) x
      · have hpre : Prod.mk t₀ ⁻¹' sliceSimplex d x = orderedSimplex d t₀ := by
          ext s; simp only [mem_preimage, sliceSimplex, mem_ofPred_eq, ht₀, true_and]
        rw [hpre, indicator_of_mem ht₀, ih ht₀.1]
      · have hpre : Prod.mk t₀ ⁻¹' sliceSimplex d x = ∅ := by
          ext s
          simp only [mem_preimage, sliceSimplex, mem_ofPred_eq, ht₀, false_and, mem_empty_iff_false]
        rw [hpre, indicator_of_notMem ht₀, measure_empty]
    simp_rw [hsec]
    have hIcc_eq : Icc (0 : ℝ) x = insert 0 (Ioc 0 x) := by
      ext a
      simp only [mem_Icc, mem_insert_iff, mem_Ioc]
      constructor
      · rintro ⟨ha0, hax⟩
        rcases eq_or_lt_of_le ha0 with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr ⟨hpos, hax⟩
      · rintro (rfl | ⟨hpos, hax⟩)
        · exact ⟨le_rfl, hx⟩
        · exact ⟨hpos.le, hax⟩
    rw [lintegral_indicator measurableSet_Icc, hIcc_eq, lintegral_insert (by simp)]
    have hint : ∫ t₀ in (0 : ℝ)..x, t₀ ^ d / (d.factorial : ℝ) =
        x ^ (d + 1) / ((d + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero,
        Nat.factorial_succ]
      push_cast
      field_simp
    have hnonneg : ∀ t₀ ∈ Ioc (0 : ℝ) x, 0 ≤ t₀ ^ d / (d.factorial : ℝ) :=
      fun t₀ ht₀ ↦ div_nonneg (pow_nonneg ht₀.1.le d) (Nat.cast_nonneg _)
    have hint_on : IntegrableOn (fun t₀ : ℝ ↦ t₀ ^ d / (d.factorial : ℝ)) (Ioc 0 x) volume :=
      (by fun_prop : Continuous fun t₀ : ℝ ↦ t₀ ^ d / (d.factorial : ℝ)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)]
    rw [← intervalIntegral.integral_of_le hx, hint]
    simp

/-- Recursive Fubini identity for `ℂ`-valued functions on `orderedSimplex (d + 1) x` (`0 ≤ x`). -/
theorem setIntegral_orderedSimplex_succ (d : ℕ) {x : ℝ} (hx : 0 ≤ x)
    {f : (Fin (d + 1) → ℝ) → ℂ} (hf : Continuous f) :
    ∫ t in orderedSimplex (d + 1) x, f t =
      ∫ t₀ in (0 : ℝ)..x, ∫ s in orderedSimplex d t₀, f (Fin.cons t₀ s) := by
  have hmp := measurePreserving_headTailEquiv d
  have hS : MeasurableSet (sliceSimplex d x) := (isClosed_sliceSimplex d x).measurableSet
  have hcons_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2)) :=
    hf.comp (continuous_pi fun j ↦
      Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j)
  have hcomp_eq : ∀ t : Fin (d + 1) → ℝ,
      f (Fin.cons (headTailEquiv d t).1 (headTailEquiv d t).2) = f t := by
    intro t
    congr 1
    ext j
    refine Fin.cases rfl (fun _ ↦ rfl) j
  have h1 : ∫ t in orderedSimplex (d + 1) x, f t =
      ∫ p in sliceSimplex d x, f (Fin.cons p.1 p.2) := by
    rw [← preimage_headTailEquiv_sliceSimplex d x]
    have hpre := hmp.setIntegral_preimage_emb (headTailEquiv d).measurableEmbedding
      (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2)) (sliceSimplex d x)
    simpa [hcomp_eq] using hpre
  rw [h1, ← integral_indicator hS, Measure.volume_eq_prod]
  have hint_ind : Integrable ((sliceSimplex d x).indicator
      (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hcons_cont.continuousOn.integrableOn_compact
      (isCompact_sliceSimplex d x)).integrable_indicator hS
  rw [integral_prod _ hint_ind]
  have hslice_int : ∀ t₀ : ℝ,
      ∫ s : Fin d → ℝ,
        (sliceSimplex d x).indicator (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2)) (t₀, s) =
      (Icc (0 : ℝ) x).indicator
        (fun a ↦ ∫ s in orderedSimplex d a, f (Fin.cons a s)) t₀ := by
    intro t₀
    by_cases ht₀ : t₀ ∈ Icc (0 : ℝ) x
    · have hind : (fun s : Fin d → ℝ ↦
          (sliceSimplex d x).indicator (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2)) (t₀, s)) =
          (orderedSimplex d t₀).indicator (fun s ↦ f (Fin.cons t₀ s)) := by
        ext s
        by_cases hs : s ∈ orderedSimplex d t₀
        · have hp : (t₀, s) ∈ sliceSimplex d x := ⟨ht₀, hs⟩
          simp [hp, hs]
        · have hp : (t₀, s) ∉ sliceSimplex d x := fun h ↦ hs h.2
          simp [hp, hs]
      rw [hind, integral_indicator (measurableSet_orderedSimplex d t₀), indicator_of_mem ht₀]
    · have hind : (fun s : Fin d → ℝ ↦
          (sliceSimplex d x).indicator (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2)) (t₀, s)) =
          0 := by
        ext s
        have hp : (t₀, s) ∉ sliceSimplex d x := fun h ↦ ht₀ h.1
        simp [hp]
      rw [hind, show integral (volume : Measure (Fin d → ℝ)) (0 : (Fin d → ℝ) → ℂ) = 0 from
          MeasureTheory.integral_zero _ _, indicator_of_notMem ht₀]
  simp_rw [hslice_int]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx]

/-! ### Dyson Series Expansion (`Eq. (6)`) and Potential Specializations -/

/-- Ordered matrix product `L^G(t_0, n) ⋯ L^G(t_{d-1}, n)` on `Fin d → ℝ`. -/
noncomputable def orderedAknsGaugeProd (u : ℝ → ℂ) (n : ℤ) (d : ℕ) (t : Fin d → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun k : Fin d ↦ aknsGaugeMatrix u (t k) n).prod

@[simp]
theorem orderedAknsGaugeProd_zero (u : ℝ → ℂ) (n : ℤ) (t : Fin 0 → ℝ) :
    orderedAknsGaugeProd u n 0 t = 1 := by
  simp [orderedAknsGaugeProd]

theorem orderedAknsGaugeProd_succ (u : ℝ → ℂ) (n : ℤ) (d : ℕ) (t : Fin (d + 1) → ℝ) :
    orderedAknsGaugeProd u n (d + 1) t =
      aknsGaugeMatrix u (t 0) n * orderedAknsGaugeProd u n d (Fin.tail t) := by
  simp [orderedAknsGaugeProd, List.ofFn_succ, Fin.tail]

/-- The `d`-th iterated simplex integral `∫_{Δ_d(x)} L^G(t_0, n) ⋯ L^G(t_{d-1}, n) dt`. -/
noncomputable def dysonTerm (u : ℝ → ℂ) (n : ℤ) (d : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ∫ t in orderedSimplex d x, orderedAknsGaugeProd u n d t i j

@[simp]
theorem dysonTerm_zero (u : ℝ → ℂ) (n : ℤ) (x : ℝ) : dysonTerm u n 0 x = 1 := by
  have hvol : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
    have hpi : (univ : Set (Fin 0 → ℝ)) = univ.pi (fun _ ↦ univ) := by ext; simp
    rw [hpi]
    change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) (univ.pi fun _ ↦ univ) = 1
    rw [Measure.pi_pi]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dysonTerm, Measure.real, hvol]

@[simp]
theorem dysonTerm_succ_zero (u : ℝ → ℂ) (n : ℤ) (d : ℕ) : dysonTerm u n (d + 1) 0 = 0 := by
  ext i j
  simp only [dysonTerm, Matrix.of_apply]
  have hvol : volume (orderedSimplex (d + 1) 0) = 0 := by
    rw [volume_orderedSimplex (d + 1) le_rfl]
    simp
  rw [setIntegral_measure_zero _ hvol]
  rfl

/-- Real-potential reduction (`Eq. (9)` integrand): for `u : ℝ → ℝ`,
    `L^G(t_0, n) ⋯ L^G(t_{d-1}, n) = (∏ u(t_j)) • (E(-2 altSumReal t, n) * J^d)`. -/
theorem orderedAknsGaugeProd_ofReal (u : ℝ → ℝ) (n : ℤ) (d : ℕ) (t : Fin d → ℝ) :
    orderedAknsGaugeProd (fun s ↦ (u s : ℂ)) n d t =
      ((∏ k : Fin d, u (t k) : ℝ) : ℂ) • (E (-2 * altSumReal t) (n : ℝ) * J ^ d) := by
  induction d with
  | zero =>
    simp [altSumReal]
  | succ d ih =>
    rw [orderedAknsGaugeProd_succ, aknsGaugeMatrix_ofReal, ih (Fin.tail t),
      Fin.prod_univ_succ, Complex.ofReal_mul, smul_mul_smul_comm]
    congr 1
    have hcomm : J * E (-2 * altSumReal (Fin.tail t)) (n : ℝ) =
        E (2 * altSumReal (Fin.tail t)) (n : ℝ) * J := by
      simpa using J_mul_E (-2 * altSumReal (Fin.tail t)) (n : ℝ)
    calc (E (-2 * t 0) (n : ℝ) * J) *
            (E (-2 * altSumReal (Fin.tail t)) (n : ℝ) * J ^ d)
        = E (-2 * t 0) (n : ℝ) *
            (J * E (-2 * altSumReal (Fin.tail t)) (n : ℝ)) * J ^ d := by
          simp only [mul_assoc]
      _ = (E (-2 * t 0) (n : ℝ) * E (2 * altSumReal (Fin.tail t)) (n : ℝ)) *
            (J * J ^ d) := by
          rw [hcomm]; simp only [mul_assoc]
      _ = E (-2 * altSumReal t) (n : ℝ) * J ^ (d + 1) := by
          rw [← E_add_left, ← pow_succ', altSumReal_succ]
          congr 2; ring

/-- Integrated real-potential Dyson term (`Eq. (9)`). -/
theorem dysonTerm_ofReal_entry (u : ℝ → ℝ) (n : ℤ) (d : ℕ) (i j : Fin 2) :
    dysonTerm (fun s ↦ (u s : ℂ)) n d 1 i j =
      ∫ t in orderedSimplex d 1,
        (((∏ k : Fin d, u (t k) : ℝ) : ℂ) • (E (-2 * altSumReal t) (n : ℝ) * J ^ d)) i j := by
  simp only [dysonTerm, Matrix.of_apply, orderedAknsGaugeProd_ofReal]

/-- Constant-potential Dyson term (`u_c(x) ≡ u`) factored out by `u ^ d` (`Eq. (10)`). -/
theorem dysonTerm_const_entry (u : ℝ) (n : ℤ) (d : ℕ) (i j : Fin 2) :
    dysonTerm (fun _ ↦ (u : ℂ)) n d 1 i j =
      (u : ℂ) ^ d * ∫ t in orderedSimplex d 1, (E (-2 * altSumReal t) (n : ℝ) * J ^ d) i j := by
  rw [dysonTerm_ofReal_entry]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow,
    Matrix.smul_apply, smul_eq_mul, integral_const_mul]

end Papers.arxiv_2108_10158
