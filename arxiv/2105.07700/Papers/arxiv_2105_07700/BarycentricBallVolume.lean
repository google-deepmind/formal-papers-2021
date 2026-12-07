module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Properties of a
   Regular Simplex Inscribed into a Ball", arXiv:2105.07700v1, https://arxiv.org/abs/2105.07700v1,
   DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07700.LegendrePolytope

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Barycentric $\ell^1$-Ball Volume Formula

Section 3 (Eq. (11)) of Mikhail Nevskii, *On Properties of a Regular
Simplex Inscribed into a Ball* (`arXiv:2105.07700`):

* `barycentricL1Ball`: the barycentric $\ell^1$-sublevel set
  $\{x \in \mathbb{R}^n : \sum_{j=0}^n |\lambda_j(x)| \le t\}$.
* `volume_barycentricL1Ball_eq_stdLegendre_mul`: the exact volume identity
  $\mathrm{vol}(\{x \in \mathbb{R}^n : \sum_{j=0}^n |\lambda_j(x)| \le t\}) =
  \chi_n(t) \mathrm{vol}(S)$ for any nondegenerate $n$-simplex $S$ and $t \ge 1$.

## Source correspondence

* Section 3, Eq. (11).

-/

public section

noncomputable section

open Finset MeasureTheory Module Metric
open scoped ENNReal InnerProductSpace Matrix Nat Real

namespace Papers.arxiv_2105_07700

-- ## Barycentric $\ell^1$-ball volume formula

/-- The barycentric $\ell^1$-sublevel set
$\{x \in \mathbb{R}^n : \sum_{j=0}^n |\lambda_j(x)| \le t\}$ associated with a nondegenerate
$n$-simplex $S$. -/
@[expose]
def barycentricL1Ball {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lebesgueFun s x ≤ t}

/-- Definitional unfolding of `barycentricL1Ball`. -/
theorem barycentricL1Ball_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (t : ℝ) :
    barycentricL1Ball s t = {x | lebesgueFun s x ≤ t} :=
  rfl

/-- Membership characterization for `barycentricL1Ball`. -/
@[simp, grind =]
theorem mem_barycentricL1Ball_iff {n : ℕ} {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ barycentricL1Ball s t ↔ lebesgueFun s x ≤ t :=
  Iff.rfl

/-- Standard barycentric coordinates on $\mathbb{R}^n$ with respect to the coordinate simplex. -/
@[expose] def stdBaryCoord (n : ℕ) (j : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  Fin.lastCases (1 - ∑ i : Fin n, x i) (fun i ↦ x i) j

/-- Definitional unfolding of `stdBaryCoord`. -/
theorem stdBaryCoord_def (n : ℕ) (j : Fin (n + 1)) (x : Fin n → ℝ) :
    stdBaryCoord n j x = Fin.lastCases (1 - ∑ i : Fin n, x i) (fun i ↦ x i) j :=
  rfl

lemma sum_stdBaryCoord (n : ℕ) (x : Fin n → ℝ) :
    ∑ j : Fin (n + 1), stdBaryCoord n j x = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [stdBaryCoord]

private def stdSimplexSet (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) :=
  {v | (∀ i : Fin k, 0 ≤ v i) ∧ ∑ i : Fin k, v i ≤ r}

private lemma measurableSet_stdSimplexSet (k : ℕ) (r : ℝ) :
    MeasurableSet (stdSimplexSet k r) := by
  have hset : stdSimplexSet k r = (⋂ i : Fin k, {v : Fin k → ℝ | 0 ≤ v i}) ∩
      {v : Fin k → ℝ | ∑ i : Fin k, v i ≤ r} := by
    ext v; simp [stdSimplexSet]
  rw [hset]
  have h1 : MeasurableSet (⋂ i : Fin k, {v : Fin k → ℝ | 0 ≤ v i}) :=
    MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {v : Fin k → ℝ | ∑ i : Fin k, v i ≤ r} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  exact h1.inter h2

private lemma stdSimplexSet_volume (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (stdSimplexSet k r)).toReal = r ^ k / (k.factorial : ℝ) := by
  induction k generalizing r with
  | zero =>
    have huniv : stdSimplexSet 0 r = Set.pi Set.univ (fun _ : Fin 0 ↦ Set.univ) := by
      ext v; simp [stdSimplexSet, hr]
    rw [huniv, volume_pi_pi]
    simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have he_mp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have he1 (v : Fin (k + 1) → ℝ) : (e v).1 = v 0 := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    have he2 (v : Fin (k + 1) → ℝ) (j : Fin k) : (e v).2 j = v j.succ := by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    let S_prod : Set (ℝ × (Fin k → ℝ)) :=
      {p | p.1 ∈ Set.Icc 0 r ∧ p.2 ∈ stdSimplexSet k (r - p.1)}
    have hpre : e ⁻¹' S_prod = stdSimplexSet (k + 1) r := by
      ext v
      simp only [Set.mem_preimage, S_prod, Set.mem_ofPred_eq, Set.mem_Icc, stdSimplexSet,
        he1, he2]
      constructor
      · rintro ⟨⟨ht0, htr⟩, hw0, hwsum⟩
        refine ⟨fun i ↦ Fin.cases ht0 hw0 i, ?_⟩
        rw [Fin.sum_univ_succ]
        linarith
      · rintro ⟨hv0, hvsum⟩
        rw [Fin.sum_univ_succ] at hvsum
        have hw0 : ∀ j : Fin k, 0 ≤ v j.succ := fun j ↦ hv0 j.succ
        have hwsum0 : 0 ≤ ∑ j : Fin k, v j.succ := Finset.sum_nonneg fun j _ ↦ hw0 j
        exact ⟨⟨hv0 0, by linarith⟩, hw0, by linarith⟩
    have hmeas_prod : MeasurableSet S_prod := by
      have hset : S_prod = {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc 0 r} ∩
          ((⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 j}) ∩
            {p : ℝ × (Fin k → ℝ) | ∑ j : Fin k, p.2 j ≤ r - p.1}) := by
        ext p; simp [S_prod, stdSimplexSet]
      rw [hset]
      have h1 : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Icc 0 r} :=
        measurableSet_Icc.preimage measurable_fst
      have h2 : MeasurableSet (⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | 0 ≤ p.2 j}) :=
        MeasurableSet.iInter fun j ↦
          measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
      have h3 : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∑ j : Fin k, p.2 j ≤ r - p.1} :=
        measurableSet_le
          ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      exact h1.inter (h2.inter h3)
    rw [← hpre, he_mp.measure_preimage hmeas_prod.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply hmeas_prod]
    have hfiber : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S_prod) =
        if t ∈ Set.Icc 0 r then ENNReal.ofReal ((r - t) ^ k / (k.factorial : ℝ)) else 0 := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 r
      · simp only [ht, ↓reduceIte]
        simp only [Set.mem_Icc] at ht
        have hsec : Prod.mk t ⁻¹' S_prod = stdSimplexSet k (r - t) := by
          ext w; simp [S_prod, ht.1, ht.2]
        rw [hsec, ← ih (show 0 ≤ r - t by linarith [ht.2]),
          ENNReal.ofReal_toReal (by
            have hsub : stdSimplexSet k (r - t) ⊆ Set.univ.pi (fun _ ↦ Set.Icc 0 (r - t)) := by
              intro w hw j _
              refine ⟨hw.1 j, ?_⟩
              calc w j ≤ ∑ i : Fin k, w i :=
                    Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ j)
                _ ≤ r - t := hw.2
            exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) (by
              rw [volume_pi_pi]
              exact ENNReal.prod_lt_top fun _ _ ↦ by simp)))]
      · simp only [ht, ↓reduceIte]
        have hsec : Prod.mk t ⁻¹' S_prod = ∅ := by
          ext w
          simp only [Set.mem_preimage, S_prod, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ ht h.1
        rw [hsec, measure_empty]
    have hfiber_ind : (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' S_prod)) =
        (Set.Icc 0 r).indicator (fun t ↦ ENNReal.ofReal ((r - t) ^ k / (k.factorial : ℝ))) := by
      ext t; rw [hfiber, Set.indicator_apply]
    rw [hfiber_ind, MeasureTheory.lintegral_indicator measurableSet_Icc]
    have hint_eq : (∫⁻ t in Set.Icc 0 r, ENNReal.ofReal ((r - t) ^ k / (k.factorial : ℝ))).toReal =
        ∫ t in (0 : ℝ)..r, (r - t) ^ k / (k.factorial : ℝ) := by
      have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Icc 0 r)]
          fun t ↦ (r - t) ^ k / (k.factorial : ℝ) := by
        change ∀ᵐ t ∂volume.restrict (Set.Icc 0 r), 0 ≤ (r - t) ^ k / (k.factorial : ℝ)
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        have : 0 ≤ r - t := by linarith [ht.2]
        positivity
      rw [intervalIntegral.integral_of_le hr, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg (by fun_prop)]
    rw [hint_eq, intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left
      (fun s ↦ s ^ k) r, sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

private lemma stdSimplexSet_integral (q : ℕ) (hq : 1 ≤ q) {u : ℝ} (hu : 0 ≤ u)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ v in stdSimplexSet q u, g (∑ i : Fin q, v i) =
      ∫ s in (0 : ℝ)..u, (s ^ (q - 1) / ((q - 1).factorial : ℝ)) * g s := by
  induction q, hq using Nat.le_induction generalizing u g with
  | base =>
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he_mp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' Set.Icc 0 u = stdSimplexSet 1 u := by
      ext v
      simp [e, stdSimplexSet, Fin.forall_fin_one]
    have hfun : (fun v : Fin 1 → ℝ ↦ g (∑ i : Fin 1, v i)) = fun v ↦ g (e v) := by
      ext v; simp [e, MeasurableEquiv.funUnique]
    rw [← hpre, hfun,
      he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun t ↦ g t) (Set.Icc 0 u),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp
  | succ q hq ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ ℝ) 0
    have he_mp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ ℝ) 0
    have he1 (v : Fin (q + 1) → ℝ) : (e v).1 = v 0 := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    have he2 (v : Fin (q + 1) → ℝ) (j : Fin q) : (e v).2 j = v j.succ := by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    let S_prod : Set (ℝ × (Fin q → ℝ)) :=
      {p | p.1 ∈ Set.Icc 0 u ∧ p.2 ∈ stdSimplexSet q (u - p.1)}
    have hpre : e ⁻¹' S_prod = stdSimplexSet (q + 1) u := by
      ext v
      simp only [Set.mem_preimage, S_prod, Set.mem_ofPred_eq, Set.mem_Icc, stdSimplexSet,
        he1, he2]
      constructor
      · rintro ⟨⟨ht0, htu⟩, hw0, hwsum⟩
        refine ⟨fun i ↦ Fin.cases ht0 hw0 i, ?_⟩
        rw [Fin.sum_univ_succ]; linarith
      · rintro ⟨hv0, hvsum⟩
        rw [Fin.sum_univ_succ] at hvsum
        have hw0 : ∀ j : Fin q, 0 ≤ v j.succ := fun j ↦ hv0 j.succ
        have hwsum0 : 0 ≤ ∑ j : Fin q, v j.succ := Finset.sum_nonneg fun j _ ↦ hw0 j
        exact ⟨⟨hv0 0, by linarith⟩, hw0, by linarith⟩
    have hmeas_prod : MeasurableSet S_prod := by
      have hset : S_prod = {p : ℝ × (Fin q → ℝ) | p.1 ∈ Set.Icc 0 u} ∩
          ((⋂ j : Fin q, {p : ℝ × (Fin q → ℝ) | 0 ≤ p.2 j}) ∩
            {p : ℝ × (Fin q → ℝ) | ∑ j : Fin q, p.2 j ≤ u - p.1}) := by
        ext p; simp [S_prod, stdSimplexSet]
      rw [hset]
      have h1 : MeasurableSet {p : ℝ × (Fin q → ℝ) | p.1 ∈ Set.Icc 0 u} :=
        measurableSet_Icc.preimage measurable_fst
      have h2 : MeasurableSet (⋂ j : Fin q, {p : ℝ × (Fin q → ℝ) | 0 ≤ p.2 j}) :=
        MeasurableSet.iInter fun j ↦
          measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
      have h3 : MeasurableSet {p : ℝ × (Fin q → ℝ) | ∑ j : Fin q, p.2 j ≤ u - p.1} :=
        measurableSet_le
          ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      exact h1.inter (h2.inter h3)
    have hfun : (fun v : Fin (q + 1) → ℝ ↦ g (∑ i : Fin (q + 1), v i)) =
        fun v ↦ g ((e v).1 + ∑ j : Fin q, (e v).2 j) := by
      ext v
      rw [Fin.sum_univ_succ]
      simp [he1, he2]
    rw [← hpre, hfun, he_mp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin q → ℝ) ↦ g (p.1 + ∑ j : Fin q, p.2 j)) S_prod]
    rw [Measure.volume_eq_prod]
    have hinner_eq : ∀ t ∈ Set.Icc 0 u,
        ∫ w in stdSimplexSet q (u - t), g (t + ∑ j : Fin q, w j) =
          ∫ s in Set.Ioc t u,
            ((s - t) ^ (q - 1) / ((q - 1).factorial : ℝ)) * g s := by
      intro t ht
      have h1 := ih (show 0 ≤ u - t by linarith [ht.2])
        (hg.comp (continuous_const.add continuous_id : Continuous fun s : ℝ ↦ t + s))
      simp only [Function.comp_apply, Pi.add_apply] at h1
      have hshift : ∫ s in (0 : ℝ)..u - t, (s ^ (q - 1) / ((q - 1).factorial : ℝ)) * g (t + s) =
          ∫ s in (t + 0)..(t + (u - t)),
            ((s - t) ^ (q - 1) / ((q - 1).factorial : ℝ)) * g s := by
        rw [← intervalIntegral.integral_comp_add_left
          (fun s ↦ ((s - t) ^ (q - 1) / ((q - 1).factorial : ℝ)) * g s) t]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [add_sub_cancel_left]
      rw [h1, hshift, add_zero, add_sub_cancel, intervalIntegral.integral_of_le ht.2]
    have hint_prod : ∫ p in S_prod, g (p.1 + ∑ j : Fin q, p.2 j) ∂(volume.prod volume) =
        ∫ t in Set.Icc 0 u, ∫ w in stdSimplexSet q (u - t), g (t + ∑ j : Fin q, w j) := by
      have hcont_g : Continuous fun p : ℝ × (Fin q → ℝ) ↦ g (p.1 + ∑ j : Fin q, p.2 j) := by
        fun_prop
      have hint_on : IntegrableOn (fun p : ℝ × (Fin q → ℝ) ↦ g (p.1 + ∑ j : Fin q, p.2 j))
          S_prod (volume.prod volume) := by
        refine (hcont_g.continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc) :
            IsCompact (Set.Icc 0 u ×ˢ Set.univ.pi fun _ : Fin q ↦ Set.Icc 0 u))).mono_set ?_
        rintro ⟨t, w⟩ ⟨ht, hw0, hwsum⟩
        refine ⟨ht, fun j _ ↦ ⟨hw0 j, ?_⟩⟩
        calc w j ≤ ∑ i : Fin q, w i :=
              Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ j)
          _ ≤ u - t := hwsum
          _ ≤ u := by linarith [ht.1]
      rw [← MeasureTheory.integral_indicator hmeas_prod,
        MeasureTheory.integral_prod _ (hint_on.integrable_indicator hmeas_prod)]
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc 0 u
      · simp only [Set.indicator_of_mem ht]
        rw [← MeasureTheory.integral_indicator (measurableSet_stdSimplexSet q (u - t))]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ stdSimplexSet q (u - t)
        · have hmem : (t, w) ∈ S_prod := ⟨ht, hw⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hw]
        · have hnot : (t, w) ∉ S_prod := fun h ↦ hw h.2
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hw]
      · simp only [Set.indicator_of_notMem ht]
        refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        have hnot : (t, w) ∉ S_prod := fun h ↦ ht h.1
        simp [Set.indicator_of_notMem hnot]
    rw [hint_prod, MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      (fun t ht ↦ hinner_eq t ht), MeasureTheory.integral_Icc_eq_integral_Ioc]
    -- Swap `t` and `s` over `{(t, s) | 0 < t ∧ t < s ∧ s ≤ u}`
    let T_tri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ u}
    have hmeas_tri : MeasurableSet T_tri :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
    let F_tri : ℝ × ℝ → ℝ := fun p ↦
      ((p.2 - p.1) ^ (q - 1) / ((q - 1).factorial : ℝ)) * g p.2
    have hint_tri : IntegrableOn F_tri T_tri (volume.prod volume) := by
      have hcont : Continuous F_tri := by
        dsimp only [F_tri]
        fun_prop
      refine (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Set.Icc 0 u ×ˢ Set.Icc 0 u))).mono_set ?_
      rintro ⟨t, s⟩ ⟨ht0, hts, hsu⟩
      exact ⟨⟨ht0.le, hts.le.trans hsu⟩, ⟨ht0.le.trans hts.le, hsu⟩⟩
    have hswap1 : ∫ t in Set.Ioc 0 u, ∫ s in Set.Ioc t u, F_tri (t, s) =
        ∫ p in T_tri, F_tri p := by
      rw [Measure.volume_eq_prod, ← MeasureTheory.integral_indicator hmeas_tri,
        MeasureTheory.integral_prod _ (hint_tri.integrable_indicator hmeas_tri),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioc 0 u
      · simp only [Set.indicator_of_mem ht]
        rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Set.Ioc t u
        · have hmem : (t, s) ∈ T_tri := ⟨ht.1, hs.1, hs.2⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
        · have hnot : (t, s) ∉ T_tri := fun h ↦ hs ⟨h.2.1, h.2.2⟩
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
      · simp only [Set.indicator_of_notMem ht]
        symm
        refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        have hnot : (t, s) ∉ T_tri := fun h ↦ ht ⟨h.1, h.2.1.le.trans h.2.2⟩
        simp [Set.indicator_of_notMem hnot]
    have hswap2 : ∫ s in Set.Ioc 0 u, ∫ t in Set.Ioo 0 s, F_tri (t, s) =
        ∫ p in T_tri, F_tri p := by
      rw [Measure.volume_eq_prod, ← MeasureTheory.integral_indicator hmeas_tri,
        MeasureTheory.integral_prod_symm _ (hint_tri.integrable_indicator hmeas_tri),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Set.Ioc 0 u
      · simp only [Set.indicator_of_mem hs]
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Set.Ioo 0 s
        · have hmem : (t, s) ∈ T_tri := ⟨ht.1, ht.2, hs.2⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem ht]
        · have hnot : (t, s) ∉ T_tri := fun h ↦ ht ⟨h.1, h.2.1⟩
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem ht]
      · simp only [Set.indicator_of_notMem hs]
        symm
        refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        have hnot : (t, s) ∉ T_tri := fun h ↦ hs ⟨h.1.trans h.2.1, h.2.2⟩
        simp [Set.indicator_of_notMem hnot]
    rw [hswap1, ← hswap2, ← intervalIntegral.integral_of_le hu]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu] at hs
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1]
    dsimp only [F_tri]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (q - 1)) s, sub_self, sub_zero,
      integral_pow, zero_pow (by omega), sub_zero]
    have hq_sub : q - 1 + 1 = q := Nat.sub_add_cancel hq
    have hq_real : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hq_sub
    rw [hq_sub, hq_real, Nat.add_sub_cancel]
    have hfac : (q.factorial : ℝ) = ((q - 1).factorial : ℝ) * (q : ℝ) := by
      have hnat : q.factorial = (q - 1).factorial * q := by
        calc q.factorial = (q - 1 + 1).factorial := by rw [hq_sub]
          _ = (q - 1 + 1) * (q - 1).factorial := Nat.factorial_succ (q - 1)
          _ = (q - 1).factorial * q := by rw [hq_sub, mul_comm]
      exact_mod_cast hnat
    rw [hfac]
    field_simp

private def chamberVol (n p : ℕ) (u : ℝ) : ℝ :=
  if p = n + 1 then 1 / (n.factorial : ℝ)
  else ∫ s in (0 : ℝ)..u,
    (s ^ (n - p) / ((n - p).factorial : ℝ)) * ((1 + s) ^ (p - 1) / ((p - 1).factorial : ℝ))

private def stdChamber (n : ℕ) (I : Finset (Fin (n + 1))) (u : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ j ∈ I, 0 ≤ stdBaryCoord n j x) ∧
       (∀ j ∈ Iᶜ, stdBaryCoord n j x < 0) ∧
       ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) ≤ u}

private lemma measurableSet_stdChamber (n : ℕ) (I : Finset (Fin (n + 1))) (u : ℝ) :
    MeasurableSet (stdChamber n I u) := by
  have hmeas_bary : ∀ j : Fin (n + 1), Measurable (stdBaryCoord n j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · unfold stdBaryCoord; simp only [Fin.lastCases_last]
      exact measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    · unfold stdBaryCoord; simp only [Fin.lastCases_castSucc]
      exact measurable_pi_apply i
  have hset : stdChamber n I u =
      (⋂ j ∈ I, {x : Fin n → ℝ | 0 ≤ stdBaryCoord n j x}) ∩
      ((⋂ j ∈ Iᶜ, {x : Fin n → ℝ | stdBaryCoord n j x < 0}) ∩
        {x : Fin n → ℝ | ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) ≤ u}) := by
    ext x; simp [stdChamber]
  rw [hset]
  have h1 : MeasurableSet (⋂ j ∈ I, {x : Fin n → ℝ | 0 ≤ stdBaryCoord n j x}) :=
    MeasurableSet.biInter I.countable_toSet fun j _ ↦
      measurableSet_le measurable_const (hmeas_bary j)
  have h2 : MeasurableSet (⋂ j ∈ Iᶜ, {x : Fin n → ℝ | stdBaryCoord n j x < 0}) :=
    MeasurableSet.biInter Iᶜ.countable_toSet fun j _ ↦
      measurableSet_lt (hmeas_bary j) measurable_const
  have h3 : MeasurableSet {x : Fin n → ℝ | ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) ≤ u} :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ (hmeas_bary j).neg) measurable_const
  exact h1.inter (h2.inter h3)

private lemma toReal_setLIntegral_ofReal_eq_setIntegral {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [BorelSpace α] (μ : Measure α) {s : Set α} (hs : MeasurableSet s)
    {f : α → ℝ} (hf_nonneg : ∀ x ∈ s, 0 ≤ f x) (hf_cont : Continuous f) :
    (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ).toReal = ∫ x in s, f x ∂μ := by
  have hnonneg : (0 : α → ℝ) ≤ᵐ[μ.restrict s] f := by
    change ∀ᵐ x ∂μ.restrict s, 0 ≤ f x
    rw [MeasureTheory.ae_restrict_iff' hs]
    exact Filter.Eventually.of_forall hf_nonneg
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hf_cont.aestronglyMeasurable]

private lemma volume_stdChamber_of_last_mem {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (Fin (n + 1))} (hlast : Fin.last n ∈ I) (hIn : I.card ≤ n + 1)
    {u : ℝ} (hu : 0 ≤ u) :
    (volume (stdChamber n I u)).toReal = chamberVol n I.card u := by
  classical
  let I₀ : Finset (Fin n) := I.preimage Fin.castSucc (Fin.castSucc_injective (n := n)).injOn
  have hI₀_card : I₀.card = I.card - 1 := by
    have himg : I₀.image Fin.castSucc = I.erase (Fin.last n) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [I₀]
      · simp [I₀, Fin.castSucc_inj]
    have hcard_img : (I₀.image Fin.castSucc).card = I₀.card :=
      Finset.card_image_of_injective _ (Fin.castSucc_injective (n := n))
    rw [← hcard_img, himg, Finset.card_erase_of_mem hlast]
  let p_pred : Fin n → Prop := fun i ↦ i ∉ I₀
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p_pred
  have he_mp : MeasurePreserving e_split volume volume :=
    MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p_pred
  have hiff : ∀ x : Fin n → ℝ, x ∈ stdChamber n I u ↔
      (∀ i : {i // p_pred i}, 0 < -x i.1) ∧
      (∑ i : {i // p_pred i}, (-x i.1) ≤ u) ∧
      (∀ i : {i // ¬ p_pred i}, 0 ≤ x i.1) ∧
      (∑ i : {i // ¬ p_pred i}, x i.1 ≤ 1 + ∑ i : {i // p_pred i}, (-x i.1)) := by
    intro x
    have hsplit_sum : ∑ i : Fin n, x i =
        (∑ i : {i // p_pred i}, x i.1) + (∑ i : {i // ¬ p_pred i}, x i.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p_pred x,
        Finset.sum_subtype (p := p_pred) (Finset.univ.filter p_pred) (fun _ ↦ by simp) x,
        Finset.sum_subtype (p := fun i ↦ ¬ p_pred i)
          (Finset.univ.filter fun i ↦ ¬ p_pred i) (fun _ ↦ by simp) x]
    have hcompl_eq : ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) = ∑ i : {i // p_pred i}, (-x i.1) := by
      have hbi : ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) =
          ∑ i ∈ Finset.univ.filter p_pred, (-x i) := by
        refine Finset.sum_bij (fun (j : Fin (n + 1)) (_ : j ∈ Iᶜ) ↦ j.castPred (by
          intro h0; subst h0; simp [hlast] at *))
          (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
        · simp only [Finset.mem_compl] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, p_pred, I₀,
            Finset.mem_preimage]
          intro hmem
          have hcs : (j.castPred (by intro h0; subst h0; simp [hlast] at *)).castSucc = j :=
            Fin.castSucc_castPred j _
          exact hj (hcs ▸ hmem)
        · exact Fin.castPred_inj.mp heq
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, p_pred, I₀,
            Finset.mem_preimage] at hi
          refine ⟨i.castSucc, Finset.mem_compl.mpr hi, ?_⟩
          simp
        · have hcs : (j.castPred (by intro h0; subst h0; simp [hlast] at *)).castSucc = j :=
            Fin.castSucc_castPred j _
          conv_lhs => rw [← hcs]
          simp only [stdBaryCoord, Fin.lastCases_castSucc]
      rw [hbi, Finset.sum_subtype (p := p_pred) (Finset.univ.filter p_pred)
        (fun _ ↦ by simp) (fun i ↦ -x i)]
    simp only [stdChamber, Set.mem_ofPred_eq, hcompl_eq]
    constructor
    · rintro ⟨hpos, hneg, hsum⟩
      refine ⟨fun i ↦ ?_, hsum, fun i ↦ ?_, ?_⟩
      · have hi_compl : i.1.castSucc ∈ Iᶜ := by
          have hp := i.2
          simp only [p_pred, I₀, Finset.mem_preimage] at hp
          exact Finset.mem_compl.mpr hp
        have hlt := hneg i.1.castSucc hi_compl
        simp only [stdBaryCoord, Fin.lastCases_castSucc] at hlt
        linarith
      · have hi_mem : i.1.castSucc ∈ I := by
          have := i.2
          simp only [p_pred, not_not, I₀, Finset.mem_preimage] at this
          exact this
        have hge := hpos i.1.castSucc hi_mem
        simpa [stdBaryCoord] using hge
      · have hlast_ge := hpos (Fin.last n) hlast
        simp only [stdBaryCoord, Fin.lastCases_last] at hlast_ge
        rw [hsplit_sum] at hlast_ge
        have hneg_sum : ∑ i : {i // p_pred i}, (-x i.1) = -∑ i : {i // p_pred i}, x i.1 :=
          Finset.sum_neg_distrib (f := fun i : {i // p_pred i} ↦ x i.1)
        linarith
    · rintro ⟨hz, hsum, hw, hwsum⟩
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, hsum⟩
      · revert hj
        refine Fin.lastCases ?_ (fun i hj ↦ ?_) j
        · intro _
          simp only [stdBaryCoord, Fin.lastCases_last]
          rw [hsplit_sum]
          have hneg_sum : ∑ i : {i // p_pred i}, (-x i.1) = -∑ i : {i // p_pred i}, x i.1 :=
            Finset.sum_neg_distrib (f := fun i : {i // p_pred i} ↦ x i.1)
          linarith
        · have hi_not : ¬ p_pred i := by
            simp only [p_pred, not_not, I₀, Finset.mem_preimage]
            exact hj
          simpa [stdBaryCoord] using hw ⟨i, hi_not⟩
      · revert hj
        refine Fin.lastCases ?_ (fun i hj ↦ ?_) j
        · intro hj
          exact absurd hlast (Finset.mem_compl.mp hj)
        · have hi_p : p_pred i := by
            simp only [Finset.mem_compl, p_pred, I₀, Finset.mem_preimage] at hj ⊢
            exact hj
          have hlt := hz ⟨i, hi_p⟩
          simp only [stdBaryCoord, Fin.lastCases_castSucc]
          linarith
  have hcard_p : Fintype.card {i // p_pred i} = n + 1 - I.card := by
    rw [Fintype.card_subtype]
    have hcomp : (Finset.univ.filter p_pred).card = n - I₀.card := by
      have : Finset.univ.filter p_pred = I₀ᶜ := by ext i; simp [p_pred]
      rw [this, Finset.card_compl, Fintype.card_fin]
    have hI1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨Fin.last n, hlast⟩
    rw [hcomp, hI₀_card]
    omega
  have hcard_np : Fintype.card {i // ¬ p_pred i} = I.card - 1 := by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun i ↦ ¬ p_pred i) = I₀ := by ext i; simp [p_pred]
    rw [this, hI₀_card]
  let eq_q : Fin (n + 1 - I.card) ≃ {i // p_pred i} := (Fintype.equivFinOfCardEq hcard_p).symm
  let eq_r : Fin (I.card - 1) ≃ {i // ¬ p_pred i} := (Fintype.equivFinOfCardEq hcard_np).symm
  let e_q := MeasurableEquiv.piCongrLeft (fun _ : {i // p_pred i} ↦ ℝ) eq_q
  let e_r := MeasurableEquiv.piCongrLeft (fun _ : {i // ¬ p_pred i} ↦ ℝ) eq_r
  have he_q : MeasurePreserving e_q volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft _ eq_q
  have he_r : MeasurePreserving e_r volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft _ eq_r
  let e_neg := MeasurableEquiv.neg (Fin (n + 1 - I.card) → ℝ)
  have he_neg : MeasurePreserving e_neg volume volume :=
    (Measure.measurePreserving_neg volume)
  let e_tot : (Fin n → ℝ) ≃ᵐ (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) :=
    e_split.trans ((e_q.symm.trans e_neg).prodCongr e_r.symm)
  have he_tot : MeasurePreserving e_tot volume volume :=
    he_mp.trans ((he_q.symm.trans he_neg).prod he_r.symm)
  have he_tot_1 (x : Fin n → ℝ) (j : Fin (n + 1 - I.card)) :
      (e_tot x).1 j = -x (eq_q j).1 := rfl
  have he_tot_2 (x : Fin n → ℝ) (k : Fin (I.card - 1)) :
      (e_tot x).2 k = x (eq_r k).1 := rfl
  let S_target : Set ((Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ)) :=
    {p | (∀ i, 0 ≤ p.1 i) ∧ ∑ i, p.1 i ≤ u ∧ p.2 ∈ stdSimplexSet (I.card - 1) (1 + ∑ i, p.1 i)}
  let S_open : Set ((Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ)) :=
    {p | (∀ i, 0 < p.1 i) ∧ ∑ i, p.1 i ≤ u ∧ p.2 ∈ stdSimplexSet (I.card - 1) (1 + ∑ i, p.1 i)}
  have hpre_open : e_tot ⁻¹' S_open = stdChamber n I u := by
    ext x
    rw [hiff]
    simp only [Set.mem_preimage, S_open, stdSimplexSet, Set.mem_ofPred_eq, he_tot_1, he_tot_2]
    rw [eq_q.forall_congr_left, eq_r.forall_congr_left,
      eq_q.sum_comp (fun i : {i // p_pred i} ↦ -x i.1),
      eq_r.sum_comp (fun i : {i // ¬ p_pred i} ↦ x i.1)]
    simp
  have hmeas_open : MeasurableSet S_open := by
    have hset : S_open =
        (⋂ i, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 < p.1 i}) ∩
        ({p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | ∑ i, p.1 i ≤ u} ∩
          ((⋂ j, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 ≤ p.2 j}) ∩
            {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) |
              ∑ j, p.2 j ≤ 1 + ∑ i, p.1 i})) := by
      ext p; simp [S_open, stdSimplexSet]
    rw [hset]
    have h1 : MeasurableSet
        (⋂ i, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 < p.1 i}) :=
      MeasurableSet.iInter fun i ↦
        measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)
    have h2 : MeasurableSet {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) |
        ∑ i, p.1 i ≤ u} :=
      measurableSet_le
        ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).comp measurable_fst)
        measurable_const
    have h3 : MeasurableSet
        (⋂ j, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 ≤ p.2 j}) :=
      MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
    have h4 : MeasurableSet {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) |
        ∑ j, p.2 j ≤ 1 + ∑ i, p.1 i} :=
      measurableSet_le
        ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).comp measurable_snd)
        (measurable_const.add
          ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).comp measurable_fst))
    exact h1.inter (h2.inter (h3.inter h4))
  have hmeas_target : MeasurableSet S_target := by
    have hset : S_target =
        (⋂ i, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 ≤ p.1 i}) ∩
        ({p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | ∑ i, p.1 i ≤ u} ∩
          ((⋂ j, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 ≤ p.2 j}) ∩
            {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) |
              ∑ j, p.2 j ≤ 1 + ∑ i, p.1 i})) := by
      ext p; simp [S_target, stdSimplexSet]
    rw [hset]
    have h1 : MeasurableSet
        (⋂ i, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 ≤ p.1 i}) :=
      MeasurableSet.iInter fun i ↦
        measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)
    have h2 : MeasurableSet {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) |
        ∑ i, p.1 i ≤ u} :=
      measurableSet_le
        ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).comp measurable_fst)
        measurable_const
    have h3 : MeasurableSet
        (⋂ j, {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) | 0 ≤ p.2 j}) :=
      MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
    have h4 : MeasurableSet {p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ) |
        ∑ j, p.2 j ≤ 1 + ∑ i, p.1 i} :=
      measurableSet_le
        ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).comp measurable_snd)
        (measurable_const.add
          ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).comp measurable_fst))
    exact h1.inter (h2.inter (h3.inter h4))
  have hae_eq : volume S_open = volume S_target := by
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    have hnull : ∀ i : Fin (n + 1 - I.card),
        ∀ᵐ (p : (Fin (n + 1 - I.card) → ℝ) × (Fin (I.card - 1) → ℝ)), p.1 i ≠ 0 := by
      intro i
      rw [Measure.volume_eq_prod]
      have hcoord : volume {z : Fin (n + 1 - I.card) → ℝ | z i = 0} = 0 := by
        obtain ⟨m', hm'⟩ : ∃ m', n + 1 - I.card = m' + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Fin.pos i))
        revert i
        rw [hm']
        intro i
        let sw := MeasurableEquiv.piCongrLeft (fun _ : Fin (m' + 1) ↦ ℝ) (Equiv.swap 0 i)
        let sp := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) 0
        have hmp : MeasurePreserving (sw.trans sp) volume volume :=
          (MeasureTheory.volume_measurePreserving_piCongrLeft _ (Equiv.swap 0 i)).trans
            (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) 0)
        have hpre_i : (sw.trans sp) ⁻¹' (({0} : Set ℝ) ×ˢ (Set.univ : Set (Fin m' → ℝ))) =
            {z : Fin (m' + 1) → ℝ | z i = 0} := by
          ext z
          have hsw0 : sw z 0 = z i := by
            simpa [sw, MeasurableEquiv.piCongrLeft] using
              Equiv.piCongrLeft_apply_apply (fun _ : Fin (m' + 1) ↦ ℝ) (Equiv.swap 0 i) z i
          simp [sp, MeasurableEquiv.piFinSuccAbove, hsw0]
        rw [← hpre_i, hmp.measure_preimage
          ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hprod0 : (volume.prod (volume : Measure (Fin (I.card - 1) → ℝ)))
          ({z : Fin (n + 1 - I.card) → ℝ | z i = 0} ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, hcoord, zero_mul]
      rw [ae_iff]
      exact measure_mono_null (fun p hp ↦ Set.mem_prod.mpr ⟨not_not.mp hp, Set.mem_univ _⟩) hprod0
    filter_upwards [ae_all_iff.mpr hnull] with p hp
    simp only [S_open, S_target, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ (h1 i).le, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ lt_of_le_of_ne (h1 i) (hp i).symm, h2, h3⟩⟩
  rw [← hpre_open, he_tot.measure_preimage hmeas_open.nullMeasurableSet, hae_eq,
    Measure.volume_eq_prod, Measure.prod_apply hmeas_target]
  have hfiber : ∀ z : Fin (n + 1 - I.card) → ℝ, volume (Prod.mk z ⁻¹' S_target) =
      if z ∈ stdSimplexSet (n + 1 - I.card) u then
        ENNReal.ofReal ((1 + ∑ i, z i) ^ (I.card - 1) / ((I.card - 1).factorial : ℝ))
      else 0 := by
    intro z
    by_cases hz : z ∈ stdSimplexSet (n + 1 - I.card) u
    · simp only [hz, ↓reduceIte]
      have hsec : Prod.mk z ⁻¹' S_target = stdSimplexSet (I.card - 1) (1 + ∑ i, z i) := by
        ext w
        simp only [Set.mem_preimage, S_target, stdSimplexSet, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hz.1, hz.2, h⟩⟩
      have hsum_nonneg : 0 ≤ 1 + ∑ i, z i := by
        have := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hz.1 i
        linarith
      rw [hsec, ← stdSimplexSet_volume (I.card - 1) hsum_nonneg,
        ENNReal.ofReal_toReal (by
          have hsub : stdSimplexSet (I.card - 1) (1 + ∑ i, z i) ⊆
              Set.univ.pi (fun _ ↦ Set.Icc 0 (1 + ∑ i, z i)) := by
            intro w hw j _
            refine ⟨hw.1 j, ?_⟩
            calc w j ≤ ∑ i, w i := Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ j)
              _ ≤ 1 + ∑ i, z i := hw.2
          exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) (by
            rw [volume_pi_pi]
            exact ENNReal.prod_lt_top fun _ _ ↦ by simp)))]
    · simp only [hz, ↓reduceIte]
      have hsec : Prod.mk z ⁻¹' S_target = ∅ := by
        ext w
        simp only [Set.mem_preimage, S_target, stdSimplexSet, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hz ⟨h.1, h.2.1⟩
      rw [hsec, measure_empty]
  have hfiber_ind : (fun z : Fin (n + 1 - I.card) → ℝ ↦ volume (Prod.mk z ⁻¹' S_target)) =
      (stdSimplexSet (n + 1 - I.card) u).indicator (fun z ↦
        ENNReal.ofReal ((1 + ∑ i, z i) ^ (I.card - 1) / ((I.card - 1).factorial : ℝ))) := by
    ext z; rw [hfiber, Set.indicator_apply]
  rw [hfiber_ind, MeasureTheory.lintegral_indicator (measurableSet_stdSimplexSet _ _)]
  clear hfiber_ind hfiber hae_eq hmeas_target hmeas_open hpre_open S_open S_target
    he_tot_2 he_tot_1 he_tot e_tot he_neg e_neg he_r he_q e_r e_q eq_r eq_q
    hcard_np hcard_p hiff he_mp e_split p_pred hI₀_card I₀
  unfold chamberVol
  split_ifs with hp_top
  · have hq0 : n + 1 - I.card = 0 := by omega
    have hrn : I.card - 1 = n := by omega
    generalize n + 1 - I.card = q at hq0 ⊢
    subst hq0
    have huniv : stdSimplexSet 0 u = Set.univ := by
      ext z; simp [stdSimplexSet, hu]
    have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) := by
        ext z; simp
      rw [hpi, volume_pi_pi]
      simp
    simp only [hrn, Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_pow]
    rw [huniv, MeasureTheory.setLIntegral_univ, MeasureTheory.lintegral_const, hvol0, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  · have hq1 : 1 ≤ n + 1 - I.card := by omega
    have hq_sub : n + 1 - I.card - 1 = n - I.card := by omega
    generalize n + 1 - I.card = q at hq1 hq_sub ⊢
    have hg : Continuous (fun s : ℝ ↦
        (1 + s) ^ (I.card - 1) / ((I.card - 1).factorial : ℝ)) := by fun_prop
    rw [toReal_setLIntegral_ofReal_eq_setIntegral volume (measurableSet_stdSimplexSet q u)
      (fun z hz ↦ by
        have : 0 ≤ 1 + ∑ i, z i := by
          linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hz.1 i]
        positivity)
      (by fun_prop), stdSimplexSet_integral q hq1 hu hg, hq_sub]

private lemma volume_stdChamber {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (Fin (n + 1))} (hI : I.Nonempty) {u : ℝ} (hu : 0 ≤ u) :
    (volume (stdChamber n I u)).toReal = chamberVol n I.card u := by
  by_cases hlast : Fin.last n ∈ I
  · exact volume_stdChamber_of_last_mem hn hlast (by simpa using Finset.card_le_univ I) hu
  · obtain ⟨j₀, hj₀⟩ := hI
    obtain ⟨i₀, hi₀_eq⟩ : ∃ i₀ : Fin n, i₀.castSucc = j₀ := by
      revert hj₀
      refine Fin.lastCases ?_ (fun i _ ↦ ⟨i, rfl⟩) j₀
      intro hj₀; exfalso; exact hlast hj₀
    subst hi₀_eq
    let T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun x ↦ Function.update x i₀ (-∑ i : Fin n, x i)
        invFun := fun x ↦ Function.update x i₀ (-∑ i : Fin n, x i)
        map_add' := fun x y ↦ by
          ext i
          rcases eq_or_ne i₀ i with rfl | hi
          · simp [Finset.sum_add_distrib]; ring
          · simp [hi.symm]
        map_smul' := fun c x ↦ by
          ext i
          rcases eq_or_ne i₀ i with rfl | hi
          · simp [Finset.mul_sum]
          · simp [hi.symm]
        left_inv := fun x ↦ by
          ext i
          rcases eq_or_ne i₀ i with rfl | hi
          · simp only [Function.update_self]
            have hsum : ∑ k : Fin n, Function.update x i₀ (-∑ m : Fin n, x m) k = -x i₀ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
              have her : ∑ k ∈ Finset.univ.erase i₀,
                  Function.update x i₀ (-∑ m : Fin n, x m) k =
                  ∑ k ∈ Finset.univ.erase i₀, x k :=
                Finset.sum_congr rfl fun k hk ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
              rw [her, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              ring
            rw [hsum, neg_neg]
          · simp [hi.symm]
        right_inv := fun x ↦ by
          ext i
          rcases eq_or_ne i₀ i with rfl | hi
          · simp only [Function.update_self]
            have hsum : ∑ k : Fin n, Function.update x i₀ (-∑ m : Fin n, x m) k = -x i₀ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
              have her : ∑ k ∈ Finset.univ.erase i₀,
                  Function.update x i₀ (-∑ m : Fin n, x m) k =
                  ∑ k ∈ Finset.univ.erase i₀, x k :=
                Finset.sum_congr rfl fun k hk ↦
                  Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
              rw [her, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              ring
            rw [hsum, neg_neg]
          · simp [hi.symm] }
    have hdetT : |LinearMap.det T.toLinearMap| = 1 := by
      have hcomp : T.toLinearMap.comp T.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ T.left_inv x
      have hsq : (LinearMap.det T.toLinearMap) ^ 2 = 1 := by
        rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
      have hcases := sq_eq_one_iff.mp hsq
      rcases hcases with h1 | h1 <;> simp [h1]
    let Φ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
      T.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (Pi.single i₀ (1 : ℝ)))
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
    have hΦ_bary : ∀ (j : Fin (n + 1)) (x : Fin n → ℝ),
        stdBaryCoord n (σ j) (Φ x) = stdBaryCoord n j x := by
      intro j x
      have hΦ_apply (i : Fin n) : Φ x i =
          if i = i₀ then 1 - ∑ m : Fin n, x m else x i := by
        dsimp only [Φ, T, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
          LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rcases eq_or_ne i₀ i with rfl | hi
        · simp [sub_eq_add_neg, add_comm]
        · simp [hi.symm]
      have hΦ_sum : ∑ i : Fin n, Φ x i = 1 - x i₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hΦ_apply i₀]
        simp only [↓reduceIte]
        have her : ∑ i ∈ Finset.univ.erase i₀, Φ x i = ∑ i ∈ Finset.univ.erase i₀, x i :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [hΦ_apply i, Finset.ne_of_mem_erase hi]
        rw [her, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        ring
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hσ : σ (Fin.last n) = i₀.castSucc := Equiv.swap_apply_right _ _
        rw [hσ]
        simp only [stdBaryCoord, Fin.lastCases_castSucc, Fin.lastCases_last, hΦ_apply i₀,
          ite_true]
      · rcases eq_or_ne i₀ i with rfl | hi
        · have hσ : σ i₀.castSucc = Fin.last n := Equiv.swap_apply_left _ _
          rw [hσ]
          simp only [stdBaryCoord, Fin.lastCases_last, Fin.lastCases_castSucc, hΦ_sum]
          ring
        · have hne1 : i.castSucc ≠ i₀.castSucc := fun h ↦ hi.symm (Fin.castSucc_inj.mp h)
          have hne2 : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
          have hσi : σ i.castSucc = i.castSucc := Equiv.swap_apply_of_ne_of_ne hne1 hne2
          rw [hσi]
          simp only [stdBaryCoord, Fin.lastCases_castSucc, hΦ_apply i, hi.symm, ite_false]
    let I' : Finset (Fin (n + 1)) := I.map σ.toEmbedding
    have hΦ_img : Φ '' stdChamber n I u = stdChamber n I' u := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
          rw [Equiv.coe_toEmbedding, hΦ_bary]
          exact hx.1 k hk
        · have hk_not : σ.symm j ∉ I := fun hmem ↦ by
            have hj_mem : j ∈ I' := by
              rw [← σ.apply_symm_apply j]
              exact Finset.mem_map.mpr ⟨σ.symm j, hmem, rfl⟩
            exact Finset.mem_compl.mp hj hj_mem
          have h1 := hx.2.1 (σ.symm j) (Finset.mem_compl.mpr hk_not)
          have h2 := hΦ_bary (σ.symm j) x
          simp only [Equiv.apply_symm_apply] at h2
          rwa [h2]
        · have hbij : ∑ j ∈ I'ᶜ, (-stdBaryCoord n j (Φ x)) =
              ∑ k ∈ Iᶜ, (-stdBaryCoord n k x) := by
            refine Finset.sum_bij (fun (j : Fin (n + 1)) (_ : j ∈ I'ᶜ) ↦ σ.symm j)
              (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.symm.injective h)
              (fun k hk ↦ ⟨σ k, ?_, σ.symm_apply_apply k⟩)
              (fun j _ ↦ ?_)
            · simp only [Finset.mem_compl, I', Finset.mem_map, Equiv.coe_toEmbedding] at hj ⊢
              exact fun h ↦ hj ⟨σ.symm j, h, σ.apply_symm_apply j⟩
            · simp only [Finset.mem_compl, I', Finset.mem_map, Equiv.coe_toEmbedding] at hk ⊢
              rintro ⟨m, hm, hmq⟩
              exact hk (σ.injective hmq ▸ hm)
            · have h2 := hΦ_bary (σ.symm j) x
              simp only [Equiv.apply_symm_apply] at h2
              rw [h2]
          rw [hbij]
          exact hx.2.2
      · intro hy
        refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
        · have h1 := hy.1 (σ k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
          have h2 := hΦ_bary k (Φ.symm y)
          simp only [AffineEquiv.apply_symm_apply] at h2
          rwa [← h2]
        · have h1 := hy.2.1 (σ k) (Finset.mem_compl.mpr fun hmem ↦ by
            obtain ⟨m, hm, hmq⟩ := Finset.mem_map.mp hmem
            exact Finset.mem_compl.mp hk (σ.injective hmq ▸ hm))
          have h2 := hΦ_bary k (Φ.symm y)
          simp only [AffineEquiv.apply_symm_apply] at h2
          rwa [← h2]
        · have hbij : ∑ k ∈ Iᶜ, (-stdBaryCoord n k (Φ.symm y)) =
              ∑ j ∈ I'ᶜ, (-stdBaryCoord n j y) := by
            refine Finset.sum_bij (fun (k : Fin (n + 1)) (_ : k ∈ Iᶜ) ↦ σ k)
              (fun k hk ↦ Finset.mem_compl.mpr fun hmem ↦ by
                obtain ⟨m, hm, hmq⟩ := Finset.mem_map.mp hmem
                exact Finset.mem_compl.mp hk (σ.injective hmq ▸ hm))
              (fun k₁ _ k₂ _ h ↦ σ.injective h)
              (fun j hj ↦ ⟨σ.symm j, Finset.mem_compl.mpr fun hmem ↦
                Finset.mem_compl.mp hj (Finset.mem_map.mpr ⟨σ.symm j, hmem, σ.apply_symm_apply j⟩),
                σ.apply_symm_apply j⟩)
              (fun k _ ↦ ?_)
            have h2 := hΦ_bary k (Φ.symm y)
            simp only [AffineEquiv.apply_symm_apply] at h2
            rw [h2]
          rw [hbij]
          exact hy.2.2
    have hlast' : Fin.last n ∈ I' :=
      Finset.mem_map.mpr ⟨i₀.castSucc, hj₀, Equiv.swap_apply_left _ _⟩
    have hcard' : I'.card = I.card := Finset.card_map _
    have hΦlin : Φ.linear.toLinearMap = T.toLinearMap := by ext x; rfl
    have hvol_eq : volume (stdChamber n I u) = volume (stdChamber n I' u) := by
      rw [← hΦ_img, Measure.addHaar_image_affineEquiv volume Φ, hΦlin, hdetT,
        ENNReal.ofReal_one, one_mul]
    rw [hvol_eq, volume_stdChamber_of_last_mem hn hlast' (by simpa using Finset.card_le_univ I') hu,
      hcard']

private lemma sum_choose_chamberVol_eq_stdLegendre {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    ∑ p ∈ Finset.Icc 1 (n + 1), ((n + 1).choose p : ℝ) * chamberVol n p u =
      (1 / (n.factorial : ℝ)) * stdLegendre n (1 + 2 * u) := by
  let F : ℝ → ℝ := fun v ↦
    ∑ p ∈ Finset.Icc (1 : ℕ) (n + 1), ((n + 1).choose p : ℝ) * chamberVol n p v
  let G : ℝ → ℝ := fun v ↦
    (1 / (n.factorial : ℝ)) * stdLegendre n (1 + 2 * v)
  suffices hFG : F u = G u from hFG
  have hrest_eq : (Finset.Icc (1 : ℕ) (n + 1)).erase (n + 1) = Finset.Icc (1 : ℕ) n := by
    ext p; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hF_split : ∀ v : ℝ, F v =
      ((n + 1).choose (n + 1) : ℝ) * chamberVol n (n + 1) v +
        ∑ p ∈ Finset.Icc (1 : ℕ) n, ((n + 1).choose p : ℝ) * chamberVol n p v := by
    intro v
    dsimp only [F]
    rw [← Finset.add_sum_erase (Finset.Icc (1 : ℕ) (n + 1))
      (fun p ↦ ((n + 1).choose p : ℝ) * chamberVol n p v)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), hrest_eq]
  have hF0 : F 0 = 1 / (n.factorial : ℝ) := by
    rw [hF_split 0]
    have her : ∑ p ∈ Finset.Icc (1 : ℕ) n, ((n + 1).choose p : ℝ) * chamberVol n p 0 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      have hne : p ≠ n + 1 := by omega
      simp [chamberVol, hne]
    rw [her, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
    simp [chamberVol]
  have hG0 : G 0 = 1 / (n.factorial : ℝ) := by
    simp [G]
  have hF_deriv : ∀ v : ℝ, HasDerivAt F
      (∑ r ∈ Finset.range n,
        (((n + 1).choose (r + 1) : ℝ) * (n : ℝ) * ((n - 1).choose r : ℝ) / (n.factorial : ℝ)) *
          (1 + v) ^ r * v ^ (n - 1 - r)) v := by
    intro v
    have hF_eq : F = fun x : ℝ ↦
        ((n + 1).choose (n + 1) : ℝ) * chamberVol n (n + 1) x +
          ∑ p ∈ Finset.Icc (1 : ℕ) n, ((n + 1).choose p : ℝ) * chamberVol n p x :=
      funext hF_split
    rw [hF_eq]
    have htop_deriv :
        HasDerivAt (fun x : ℝ ↦ ((n + 1).choose (n + 1) : ℝ) * chamberVol n (n + 1) x) 0 v := by
      simp only [chamberVol, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
      exact hasDerivAt_const v _
    have hrest_deriv : HasDerivAt
        (fun x : ℝ ↦ ∑ p ∈ Finset.Icc (1 : ℕ) n, ((n + 1).choose p : ℝ) * chamberVol n p x)
        (∑ p ∈ Finset.Icc (1 : ℕ) n,
          ((n + 1).choose p : ℝ) *
            ((v ^ (n - p) / ((n - p).factorial : ℝ)) *
              ((1 + v) ^ (p - 1) / ((p - 1).factorial : ℝ)))) v := by
      refine HasDerivAt.fun_sum fun p hp ↦ ?_
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      have hp_ne : p ≠ n + 1 := by omega
      have hfn_eq : (fun x : ℝ ↦ ((n + 1).choose p : ℝ) * chamberVol n p x) = fun x : ℝ ↦
          ((n + 1).choose p : ℝ) *
            ∫ s in (0 : ℝ)..x, (s ^ (n - p) / ((n - p).factorial : ℝ)) *
              ((1 + s) ^ (p - 1) / ((p - 1).factorial : ℝ)) := by
        ext x; simp [chamberVol, hp_ne]
      rw [hfn_eq]
      refine HasDerivAt.const_mul _ ?_
      have hcont : Continuous fun s : ℝ ↦
          (s ^ (n - p) / ((n - p).factorial : ℝ)) *
            ((1 + s) ^ (p - 1) / ((p - 1).factorial : ℝ)) := by fun_prop
      exact intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable _ _) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    convert htop_deriv.add hrest_deriv using 1
    rw [zero_add]
    symm
    refine Finset.sum_bij (s := Finset.Icc (1 : ℕ) n) (t := Finset.range n)
      (fun p _ ↦ p - 1)
      (fun p hp ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hp).1; have := (Finset.mem_Icc.mp hp).2; omega))
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have := (Finset.mem_Icc.mp hp₁).1; have := (Finset.mem_Icc.mp hp₂).1; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
        Nat.add_sub_cancel r 1⟩)
      (fun p hp ↦ ?_)
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
    have hpsub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
    have hnsub : n - 1 - (p - 1) = n - p := by omega
    rw [hpsub, hnsub]
    have hbin : (n : ℝ) * ((n - 1).choose (p - 1) : ℝ) / (n.factorial : ℝ) =
        1 / (((n - p).factorial : ℝ) * ((p - 1).factorial : ℝ)) := by
      have hnat1 : (n - 1).choose (p - 1) * (p - 1).factorial * (n - p).factorial =
          (n - 1).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ n - 1 by omega)
        have hsub' : n - 1 - (p - 1) = n - p := by omega
        rwa [hsub'] at h
      have hnat2 : n * (n - 1).factorial = n.factorial := by
        have h := Nat.factorial_succ (n - 1)
        rw [Nat.sub_add_cancel hn] at h
        linarith
      have hreal1 : ((n - 1).choose (p - 1) : ℝ) * ((p - 1).factorial : ℝ) *
          ((n - p).factorial : ℝ) = ((n - 1).factorial : ℝ) := by exact_mod_cast hnat1
      have hreal2 : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast hnat2
      have ha : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hb : ((n - p).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hc : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [ha, hb, hc]
      linarith [show (n : ℝ) * (((n - 1).choose (p - 1) : ℝ) * ((p - 1).factorial : ℝ) *
        ((n - p).factorial : ℝ)) = (n : ℝ) * ((n - 1).factorial : ℝ) by rw [hreal1]]
    calc ((n + 1).choose p : ℝ) * ((v ^ (n - p) / ((n - p).factorial : ℝ)) *
          ((1 + v) ^ (p - 1) / ((p - 1).factorial : ℝ)))
        = ((n + 1).choose p : ℝ) * (1 / (((n - p).factorial : ℝ) * ((p - 1).factorial : ℝ))) *
            (1 + v) ^ (p - 1) * v ^ (n - p) := by ring
      _ = ((n + 1).choose p : ℝ) * ((n : ℝ) * ((n - 1).choose (p - 1) : ℝ) / (n.factorial : ℝ)) *
            (1 + v) ^ (p - 1) * v ^ (n - p) := by rw [hbin]
      _ = (((n + 1).choose p : ℝ) * (n : ℝ) * ((n - 1).choose (p - 1) : ℝ) / (n.factorial : ℝ)) *
            (1 + v) ^ (p - 1) * v ^ (n - p) := by ring
  have hG_deriv : ∀ v : ℝ, HasDerivAt G
      (∑ r ∈ Finset.range n,
        (((n + 1).choose (r + 1) : ℝ) * (n : ℝ) * ((n - 1).choose r : ℝ) / (n.factorial : ℝ)) *
          (1 + v) ^ r * v ^ (n - 1 - r)) v := by
    intro v
    have hG_eq : G = fun x : ℝ ↦
        (1 / (n.factorial : ℝ)) *
          ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * (1 + x) ^ r * x ^ (n - r) := by
      ext x
      dsimp only [G]
      rw [stdLegendre_eq_sum_choose_sq]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : (1 + 2 * x + 1) / 2 = 1 + x := by ring
      have h2 : (1 + 2 * x - 1) / 2 = x := by ring
      rw [h1, h2]
    rw [hG_eq]
    have hsum_deriv : HasDerivAt
        (fun x : ℝ ↦ ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) ^ 2 * (1 + x) ^ r * x ^ (n - r))
        (∑ r ∈ Finset.range (n + 1),
          ((n.choose r : ℝ) ^ 2 * ((r : ℝ) * (1 + v) ^ (r - 1)) * v ^ (n - r) +
           (n.choose r : ℝ) ^ 2 * (1 + v) ^ r * (((n - r : ℕ) : ℝ) * v ^ (n - r - 1)))) v := by
      refine HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun r _ ↦ ?_
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ r) ((r : ℝ) * (1 + v) ^ (r - 1) * 1) v :=
        ((hasDerivAt_id v).const_add 1).pow r
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (n - r)) (((n - r : ℕ) : ℝ) * v ^ (n - r - 1)) v := by
        convert (hasDerivAt_id v).pow (n - r) using 1
        · rfl
        · simp
      have hd_prod := (hd1.const_mul ((n.choose r : ℝ) ^ 2)).mul hd2
      convert hd_prod using 1
      ring
    refine (hsum_deriv.const_mul (1 / (n.factorial : ℝ))).congr_deriv ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := Finset.mem_range.mp hr
    have hsub1 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    have hsub2 : n - (r + 1) = n - 1 - r := by omega
    have hsub3 : n - r - 1 = n - 1 - r := by omega
    rw [hsub1, hsub2, hsub3, Nat.cast_add_one]
    have hcomb_nat : n.choose (r + 1) ^ 2 * (r + 1) + n.choose r ^ 2 * (n - r) =
        (n + 1).choose (r + 1) * n * (n - 1).choose r := by
      have h1 : n.choose (r + 1) * (r + 1) = n.choose r * (n - r) :=
        Nat.choose_succ_right_eq n r
      have h2 : (n.choose (r + 1) + n.choose r) = (n + 1).choose (r + 1) := by
        rw [add_comm, Nat.choose_succ_succ]
      have h3 : n.choose r * (n - r) = n * (n - 1).choose r := by
        have h := Nat.choose_mul_succ_eq (n - 1) r
        rw [Nat.sub_add_cancel hn] at h
        linarith
      calc n.choose (r + 1) ^ 2 * (r + 1) + n.choose r ^ 2 * (n - r)
          = n.choose (r + 1) * (n.choose (r + 1) * (r + 1)) +
              n.choose r * (n.choose r * (n - r)) := by ring
        _ = (n.choose (r + 1) + n.choose r) * (n.choose r * (n - r)) := by rw [h1]; ring
        _ = (n + 1).choose (r + 1) * (n * (n - 1).choose r) := by rw [h2, h3]
        _ = (n + 1).choose (r + 1) * n * (n - 1).choose r := by ring
    have hcomb_real : (n.choose (r + 1) : ℝ) ^ 2 * ((r : ℝ) + 1) +
        (n.choose r : ℝ) ^ 2 * ((n - r : ℕ) : ℝ) =
        ((n + 1).choose (r + 1) : ℝ) * (n : ℝ) * ((n - 1).choose r : ℝ) := by
      exact_mod_cast hcomb_nat
    calc 1 / (n.factorial : ℝ) *
          ((n.choose (r + 1) : ℝ) ^ 2 * (((r : ℝ) + 1) * (1 + v) ^ r) * v ^ (n - 1 - r) +
           (n.choose r : ℝ) ^ 2 * (1 + v) ^ r * (((n - r : ℕ) : ℝ) * v ^ (n - 1 - r)))
        = (((n.choose (r + 1) : ℝ) ^ 2 * ((r : ℝ) + 1) +
            (n.choose r : ℝ) ^ 2 * ((n - r : ℕ) : ℝ)) / (n.factorial : ℝ)) *
            (1 + v) ^ r * v ^ (n - 1 - r) := by ring
      _ = (((n + 1).choose (r + 1) : ℝ) * (n : ℝ) * ((n - 1).choose r : ℝ) / (n.factorial : ℝ)) *
            (1 + v) ^ r * v ^ (n - 1 - r) := by rw [hcomb_real]
  have hdiff_deriv : ∀ v : ℝ, HasDerivAt (fun x ↦ F x - G x) 0 v := fun v ↦ by
    convert (hF_deriv v).sub (hG_deriv v) using 1
    ring
  have hdiff_const : F u - G u = F 0 - G 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
      (fun v _ ↦ hdiff_deriv v) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    linarith
  linarith [hF0, hG0, hdiff_const]

/-- Volume of the standard barycentric $\ell^1$-ball on `Fin n → ℝ`:
$\mathrm{vol}(\{x \in \mathbb{R}^n : \sum_{j=0}^n |\lambda_j^{\mathrm{std}}(x)| \le 1 + 2u\})
= \frac{1}{n!}\chi_n(1 + 2u)$ for $u \ge 0$ ($n \ge 1$). -/
private theorem volume_stdL1Ball {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    (volume {x : Fin n → ℝ | ∑ j : Fin (n + 1), |stdBaryCoord n j x| ≤ 1 + 2 * u}).toReal =
      (1 / (n.factorial : ℝ)) * stdLegendre n (1 + 2 * u) := by
  let S_ball : Set (Fin n → ℝ) :=
    {x | ∑ j : Fin (n + 1), |stdBaryCoord n j x| ≤ 1 + 2 * u}
  let chambers : Finset (Finset (Fin (n + 1))) :=
    (Finset.univ : Finset (Finset (Fin (n + 1)))).erase ∅
  have hunion : S_ball = ⋃ I ∈ chambers, stdChamber n I u := by
    ext x
    simp only [S_ball, stdChamber, chambers, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hx
      let I : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ 0 ≤ stdBaryCoord n j x
      have hI_ne : I ≠ ∅ := by
        intro h0
        have hneg : ∀ j : Fin (n + 1), stdBaryCoord n j x < 0 := by
          intro j
          have : j ∉ I := by simp [h0]
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
          exact this
        have hsum_neg : ∑ j : Fin (n + 1), stdBaryCoord n j x < 0 :=
          Finset.sum_neg (fun j _ ↦ hneg j) Finset.univ_nonempty
        linarith [sum_stdBaryCoord n x]
      refine ⟨I, hI_ne, fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ ?_, ?_⟩
      · simp only [Finset.mem_compl, I, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          at hj
        exact hj
      · have hsum_split := Finset.sum_add_sum_compl I (fun j ↦ stdBaryCoord n j x)
        have habs_split := Finset.sum_add_sum_compl I (fun j ↦ |stdBaryCoord n j x|)
        have hpos_sum : ∑ j ∈ I, |stdBaryCoord n j x| = ∑ j ∈ I, stdBaryCoord n j x :=
          Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (Finset.mem_filter.mp hj).2
        have hneg_sum : ∑ j ∈ Iᶜ, |stdBaryCoord n j x| = ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) := by
          refine Finset.sum_congr rfl fun j hj ↦ abs_of_neg ?_
          simp only [Finset.mem_compl, I, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
            at hj
          exact hj
        rw [sum_stdBaryCoord] at hsum_split
        rw [hpos_sum, hneg_sum] at habs_split
        have h2u : 2 * ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) =
            (∑ j : Fin (n + 1), |stdBaryCoord n j x|) - 1 := by
          rw [← habs_split, ← hsum_split, Finset.sum_neg_distrib]
          ring
        linarith
    · rintro ⟨I, _, hpos, hneg, hsum⟩
      have hsum_split := Finset.sum_add_sum_compl I (fun j ↦ stdBaryCoord n j x)
      have habs_split := Finset.sum_add_sum_compl I (fun j ↦ |stdBaryCoord n j x|)
      have hpos_sum : ∑ j ∈ I, |stdBaryCoord n j x| = ∑ j ∈ I, stdBaryCoord n j x :=
        Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (hpos j hj)
      have hneg_sum : ∑ j ∈ Iᶜ, |stdBaryCoord n j x| = ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) :=
        Finset.sum_congr rfl fun j hj ↦ abs_of_neg (hneg j hj)
      rw [sum_stdBaryCoord] at hsum_split
      rw [hpos_sum, hneg_sum] at habs_split
      have h2u : ∑ j : Fin (n + 1), |stdBaryCoord n j x| =
          1 + 2 * ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) := by
        rw [← habs_split, ← hsum_split, Finset.sum_neg_distrib]
        ring
      linarith
  have hdisj : (chambers : Set (Finset (Fin (n + 1)))).PairwiseDisjoint
      (fun I ↦ stdChamber n I u) := by
    intro I₁ _ I₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext j
    constructor
    · intro hj₁
      by_contra hj₂
      have h1 := hx₁.1 j hj₁
      have h2 := hx₂.2.1 j (Finset.mem_compl.mpr hj₂)
      linarith
    · intro hj₂
      by_contra hj₁
      have h1 := hx₁.2.1 j (Finset.mem_compl.mpr hj₁)
      have h2 := hx₂.1 j hj₂
      linarith
  change (volume S_ball).toReal = _
  rw [hunion, measure_biUnion_finset hdisj (fun I _ ↦ measurableSet_stdChamber n I u)]
  have hfin : ∀ I ∈ chambers, volume (stdChamber n I u) ≠ ⊤ := by
    intro I _
    have hsub : stdChamber n I u ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-u) (1 + u)) := by
      intro x hx i _
      have hcs_bary : stdBaryCoord n i.castSucc x = x i := by simp [stdBaryCoord]
      have hsum_neg_le : ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) ≤ u := hx.2.2
      have hlower : -u ≤ x i := by
        by_cases hi : i.castSucc ∈ I
        · linarith [hx.1 i.castSucc hi, hcs_bary]
        · have h1 : -x i ≤ ∑ j ∈ Iᶜ, (-stdBaryCoord n j x) := by
            rw [← hcs_bary]
            exact Finset.single_le_sum (f := fun j ↦ -stdBaryCoord n j x)
              (fun j hj ↦ by linarith [hx.2.1 j hj]) (Finset.mem_compl.mpr hi)
          linarith
      have hupper : x i ≤ 1 + u := by
        have hpos_le : ∀ k : Fin (n + 1), stdBaryCoord n k x ≤ 1 + u := by
          intro k
          by_cases hk : k ∈ I
          · have hk_le : stdBaryCoord n k x ≤ ∑ j ∈ I, stdBaryCoord n j x :=
              Finset.single_le_sum (fun j hj ↦ hx.1 j hj) hk
            have hsum_split := Finset.sum_add_sum_compl I (fun j ↦ stdBaryCoord n j x)
            rw [sum_stdBaryCoord] at hsum_split
            have hcompl_eq : ∑ j ∈ Iᶜ, stdBaryCoord n j x = -∑ j ∈ Iᶜ, (-stdBaryCoord n j x) := by
              rw [Finset.sum_neg_distrib, neg_neg]
            linarith
          · linarith [hx.2.1 k (Finset.mem_compl.mpr hk)]
        simpa [hcs_bary] using hpos_le i.castSucc
      exact ⟨hlower, hupper⟩
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) (by
      rw [volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by simp))
  rw [ENNReal.toReal_sum hfin]
  have hgroup : ∑ I ∈ chambers, (volume (stdChamber n I u)).toReal =
      ∑ p ∈ Finset.Icc 1 (n + 1), ((n + 1).choose p : ℝ) * chamberVol n p u := by
    have hfib := Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 (n + 1))
      (s := chambers) (fun I hI ↦ by
        simp only [chambers, Finset.mem_erase, Finset.mem_univ, and_true] at hI
        exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI),
          by simpa using Finset.card_le_univ I⟩)
      (fun I ↦ (volume (stdChamber n I u)).toReal)
    rw [← hfib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_bounds := Finset.mem_Icc.mp hp
    have hcard_filter : (chambers.filter fun I ↦ I.card = p).card = (n + 1).choose p := by
      have heq_pow : chambers.filter (fun I ↦ I.card = p) =
          (Finset.univ : Finset (Fin (n + 1))).powersetCard p := by
        ext I
        simp only [chambers, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · exact fun h ↦ h.2
        · intro hcard
          exact ⟨fun h0 ↦ by simp [h0] at hcard; omega, hcard⟩
      rw [heq_pow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsum_const : ∑ I ∈ chambers.filter (fun I ↦ I.card = p),
        (volume (stdChamber n I u)).toReal =
        ∑ _I ∈ chambers.filter (fun I ↦ I.card = p), chamberVol n p u := by
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      obtain ⟨hI_ne, hI_card⟩ := Finset.mem_filter.mp hI
      simp only [chambers, Finset.mem_erase, Finset.mem_univ, and_true] at hI_ne
      rw [volume_stdChamber hn (Finset.nonempty_iff_ne_empty.mpr hI_ne) hu, hI_card]
    rw [hsum_const, Finset.sum_const, hcard_filter, nsmul_eq_mul]
  rw [hgroup, sum_choose_chamberVol_eq_stdLegendre hn u]

/-- **Volume of the barycentric $\ell^1$-ball** (Section 3, Eq. (11)):
For any nondegenerate $n$-simplex $S$ in $\mathbb{R}^n$ ($n \ge 1$) and any $t \ge 1$,
$\mathrm{vol}(\{x \in \mathbb{R}^n : \sum_{j=0}^n |\lambda_j(x)| \le t\}) =
\chi_n(t) \mathrm{vol}(S)$. -/
theorem volume_barycentricL1Ball_eq_stdLegendre_mul {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) {t : ℝ} (ht : 1 ≤ t) :
    (volume (barycentricL1Ball s t)).toReal =
      stdLegendre n t * (volume s.closedInterior).toReal := by
  set u : ℝ := (t - 1) / 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have ht_eq : 1 + 2 * u = t := by dsimp only [u]; ring
  let pts_coord : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.lastCases 0 (fun i ↦ EuclideanSpace.single i 1)
  have hind_coord : AffineIndependent ℝ pts_coord := by
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n} :=
      { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun j ↦ j.1.castPred j.2
        left_inv := fun i ↦ Fin.castPred_castSucc (Fin.castSucc_ne_last i)
        right_inv := fun j ↦ Subtype.ext (Fin.castSucc_castPred j.1 j.2) }
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts_coord (Fin.last n),
      ← linearIndependent_equiv e]
    change LinearIndependent ℝ (fun i : Fin n ↦ pts_coord (e i) -ᵥ pts_coord (Fin.last n))
    have heq_fn : (fun i : Fin n ↦ pts_coord (e i) -ᵥ pts_coord (Fin.last n)) =
        (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
      ext i
      simp [e, pts_coord, vsub_eq_sub]
    rw [heq_fn]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent
  let s_coord : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n := ⟨pts_coord, hind_coord⟩
  have hlag_coord : ∀ (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)),
      lagrangePoly s_coord j x = stdBaryCoord n j x.ofLp := by
    intro j x
    let w : Fin (n + 1) → ℝ := fun m ↦ stdBaryCoord n m x.ofLp
    have hw1 : ∑ m : Fin (n + 1), w m = 1 := sum_stdBaryCoord n x.ofLp
    have hcomb : Finset.univ.affineCombination ℝ s_coord.points w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_castSucc]
      ext i
      simp [w, s_coord, pts_coord, stdBaryCoord, PiLp.ofLp_single, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
    conv_lhs => rw [← hcomb]
    rw [lagrangePoly_def, FiniteElement.barycentricCoord_def]
    exact (FiniteElement.simplexAffineBasis s_coord).coord_apply_combination_of_mem
      (Finset.mem_univ j) hw1
  have hmeas_ball (r : ℝ) : MeasurableSet (barycentricL1Ball s_coord r) :=
    (continuous_lebesgueFun s_coord).measurable measurableSet_Iic
  have hvol_coord_ball : (volume (barycentricL1Ball s_coord t)).toReal =
      (1 / (n.factorial : ℝ)) * stdLegendre n t := by
    have hpres :=
      (PiLp.volume_preserving_toLp (Fin n)).measure_preimage (hmeas_ball t).nullMeasurableSet
    have hpre : (WithLp.toLp 2) ⁻¹' barycentricL1Ball s_coord t =
        {y : Fin n → ℝ | ∑ j : Fin (n + 1), |stdBaryCoord n j y| ≤ 1 + 2 * u} := by
      ext y
      simp only [Set.mem_preimage, barycentricL1Ball, lebesgueFun_def, Set.mem_ofPred_eq,
        hlag_coord, ht_eq]
    rw [hpre] at hpres
    rw [← hpres, volume_stdL1Ball hn hu, ht_eq]
  have hball_one : barycentricL1Ball s_coord 1 = s_coord.closedInterior := by
    ext x
    simp only [barycentricL1Ball, lebesgueFun_def, Set.mem_ofPred_eq]
    constructor
    · intro hle
      refine ⟨fun j ↦ lagrangePoly s_coord j x, sum_lagrangePoly_eq_one s_coord x, fun j ↦ ?_,
        (Finset.affineCombination_eq_linear_combination _ _ _
          (sum_lagrangePoly_eq_one s_coord x)).trans
          (sum_lagrangePoly_smul_points_eq s_coord x)⟩
      have hsum1 := sum_lagrangePoly_eq_one s_coord x
      have hj_ge0 : 0 ≤ lagrangePoly s_coord j x := by
        by_contra hlt
        push Not at hlt
        have hstrict : lagrangePoly s_coord j x < |lagrangePoly s_coord j x| := by
          rw [abs_of_neg hlt]; linarith
        have hlt_sum : ∑ m : Fin (n + 1), lagrangePoly s_coord m x <
            ∑ m : Fin (n + 1), |lagrangePoly s_coord m x| :=
          Finset.sum_lt_sum (fun m _ ↦ le_abs_self _) ⟨j, Finset.mem_univ j, hstrict⟩
        linarith
      have hj_le1 : lagrangePoly s_coord j x ≤ 1 := by
        calc lagrangePoly s_coord j x ≤ |lagrangePoly s_coord j x| := le_abs_self _
          _ ≤ ∑ m : Fin (n + 1), |lagrangePoly s_coord m x| :=
              Finset.single_le_sum (f := fun m ↦ |lagrangePoly s_coord m x|)
                (fun m _ ↦ abs_nonneg _) (Finset.mem_univ j)
          _ ≤ 1 := hle
      exact ⟨hj_ge0, hj_le1⟩
    · rintro ⟨w, hw1, hw01, rfl⟩
      have hcoord (j : Fin (n + 1)) :
          lagrangePoly s_coord j (Finset.univ.affineCombination ℝ s_coord.points w) = w j :=
        (FiniteElement.simplexAffineBasis s_coord).coord_apply_combination_of_mem
          (Finset.mem_univ j) hw1
      simp_rw [hcoord]
      calc ∑ j : Fin (n + 1), |w j| = ∑ j : Fin (n + 1), w j :=
            Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hw01 j).1
        _ ≤ 1 := hw1.le
  have hvol_coord_simplex : (volume s_coord.closedInterior).toReal = 1 / (n.factorial : ℝ) := by
    have h1 := volume_stdL1Ball hn le_rfl
    have hpres :=
      (PiLp.volume_preserving_toLp (Fin n)).measure_preimage (hmeas_ball 1).nullMeasurableSet
    have hpre : (WithLp.toLp 2) ⁻¹' barycentricL1Ball s_coord 1 =
        {y : Fin n → ℝ | ∑ j : Fin (n + 1), |stdBaryCoord n j y| ≤ 1 + 2 * 0} := by
      ext y
      simp only [Set.mem_preimage, barycentricL1Ball, lebesgueFun_def, Set.mem_ofPred_eq,
        hlag_coord, mul_zero, add_zero]
    rw [hpre] at hpres
    rw [← hball_one, ← hpres, h1, mul_zero, add_zero, stdLegendre_one, mul_one]
  obtain ⟨F, hF_pts, _⟩ := (existsUnique_affineEquiv_simplex s_coord s).1
  have hmap : s_coord.map F.toAffineMap F.injective = s := Affine.Simplex.ext hF_pts
  have hlag_F (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
      lagrangePoly s j (F x) = lagrangePoly s_coord j x := by
    have h := lagrangePoly_map_affineEquiv s_coord F j x
    change lagrangePoly (s_coord.map F.toAffineMap F.injective) j (F x) = _ at h
    rwa [hmap] at h
  have himg_ball : F '' barycentricL1Ball s_coord t = barycentricL1Ball s t := by
    ext y
    simp only [Set.mem_image, barycentricL1Ball, lebesgueFun_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [hlag_F] using hx
    · intro hy
      refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
      have h1 : ∑ j : Fin (n + 1), |lagrangePoly s j (F (F.symm y))| ≤ t := by
        rw [F.apply_symm_apply y]
        exact hy
      simpa only [hlag_F] using h1
  have himg_simp : F '' s_coord.closedInterior = s.closedInterior := by
    have h1 := Affine.Simplex.closedInterior_map s_coord (f := F.toAffineMap) F.injective
    change (s_coord.map F.toAffineMap F.injective).closedInterior =
      F '' s_coord.closedInterior at h1
    rw [hmap] at h1
    exact h1.symm
  rw [← himg_ball, ← himg_simp, Measure.addHaar_image_affineEquiv volume F,
    Measure.addHaar_image_affineEquiv volume F, ENNReal.toReal_mul, ENNReal.toReal_mul,
    hvol_coord_ball, hvol_coord_simplex]
  ring


end Papers.arxiv_2105_07700
