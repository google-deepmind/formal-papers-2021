module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Alho, Simone Calogero, Astrid
   Liljenberg, "Self-gravitating static balls of power-law elastic matter", arXiv:2104.11131
   (v1), https://arxiv.org/abs/2104.11131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11131.StaticBallLocal

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Global Continuation, Free Boundary, and Uniqueness for Static Elastic Balls

Global Picard continuation via `ODE.globalSolution`, finite-radius radial-pressure zero crossing,
and global uniqueness (`ODE_solution_unique`) for strongly regular static self-gravitating elastic
balls, providing the general existence and uniqueness engine underlying Theorems 1–3 of
`arXiv:2104.11131v2`.

## Main declarations

- `existsUnique_stronglyRegularStaticBall`: existence, monotonicity bounds, and uniqueness of
  strongly regular static balls for any hyperbolic constitutive model with $\delta_c > 1$.
-/

public section

namespace Papers.arxiv_2104_11131

open Real Set Filter MeasureTheory
open scoped NNReal Topology

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampIcc a b x = x := by
  rw [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) := by
  unfold clampIcc; fun_prop

private lemma lipschitzWith_max_const (a : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ max a x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]; exact abs_nonneg _

private lemma lipschitzWith_min_const (b : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ min b x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
  · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hxb, min_eq_right hyb]

private lemma lipschitzWith_clampIcc (a b : ℝ) : LipschitzWith 1 (clampIcc a b) := by
  have h := (lipschitzWith_max_const a).comp (lipschitzWith_min_const b)
  rw [mul_one] at h; exact h

private lemma lipschitzWith_const_mul (c : ℝ) : LipschitzWith ‖c‖₊ (fun x : ℝ ↦ c * x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq, ← mul_sub, abs_mul]

private lemma lipschitzOnWith_comp_lipschitzWith {α β γ : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {Kf Kg : ℝ≥0} {s : Set β} {f : β → γ} {g : α → β}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzWith Kg g) (hgs : ∀ x, g x ∈ s) :
    LipschitzWith (Kf * Kg) (f ∘ g) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (f (g x)) (f (g y))
        ≤ (Kf : ℝ) * dist (g x) (g y) := hf.dist_le_mul _ (hgs x) _ (hgs y)
      _ ≤ (Kf : ℝ) * ((Kg : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hg.dist_le_mul x y) (NNReal.coe_nonneg Kf)
      _ = ↑(Kf * Kg) * dist x y := by push_cast; ring

private lemma hasDerivAt_triple_fst {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_triple_snd_fst {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).2.1) v.2.1 t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_triple_snd_snd {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).2.2) v.2.2 t :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h


/-! ### 4. Global Continuation, Free Boundary, and Uniqueness -/

private def projT (δc : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (min (clampIcc 1 δc p.1) (clampIcc 1 δc p.2), max (clampIcc 1 δc p.1) (clampIcc 1 δc p.2))

private lemma projT_mem {δc : ℝ} (hδc : 1 ≤ δc) (p : ℝ × ℝ) :
    1 ≤ (projT δc p).1 ∧ (projT δc p).1 ≤ (projT δc p).2 ∧ (projT δc p).2 ≤ δc := by
  have h1 := clampIcc_mem hδc p.1; have h2 := clampIcc_mem hδc p.2
  exact ⟨le_min h1.1 h2.1, min_le_max, max_le h1.2 h2.2⟩

private lemma projT_of_mem {δc : ℝ} {p : ℝ × ℝ} (h1 : 1 ≤ p.1) (h12 : p.1 ≤ p.2) (h2 : p.2 ≤ δc) :
    projT δc p = p := by
  ext <;> simp [projT, clampIcc_of_mem ⟨h1, h12.trans h2⟩, clampIcc_of_mem ⟨h1.trans h12, h2⟩,
    min_eq_left h12, max_eq_right h12]

private lemma lipschitzWith_projT (δc : ℝ) : LipschitzWith 1 (projT δc) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Real.dist_eq, projT]
  have h1 : |clampIcc 1 δc p.1 - clampIcc 1 δc q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := by
    have h := (lipschitzWith_clampIcc 1 δc).dist_le_mul p.1 q.1
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans (le_max_left _ _)
  have h2 : |clampIcc 1 δc p.2 - clampIcc 1 δc q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := by
    have h := (lipschitzWith_clampIcc 1 δc).dist_le_mul p.2 q.2
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h; exact h.trans (le_max_right _ _)
  set u₁ := clampIcc 1 δc p.1; set v₁ := clampIcc 1 δc p.2
  set u₂ := clampIcc 1 δc q.1; set v₂ := clampIcc 1 δc q.2
  set D := max |p.1 - q.1| |p.2 - q.2|
  have hu := abs_le.mp h1; have hv := abs_le.mp h2
  have hmin_ge : -D ≤ min u₁ v₁ - min u₂ v₂ := by
    have : min u₂ v₂ ≤ min u₁ v₁ + D := by
      rcases le_total u₁ v₁ with h | h
      · rw [min_eq_left h]; linarith [min_le_left u₂ v₂]
      · rw [min_eq_right h]; linarith [min_le_right u₂ v₂]
    linarith
  have hmin_le : min u₁ v₁ - min u₂ v₂ ≤ D := by
    have : min u₁ v₁ ≤ min u₂ v₂ + D := by
      rcases le_total u₂ v₂ with h | h
      · rw [min_eq_left h]; linarith [min_le_left u₁ v₁]
      · rw [min_eq_right h]; linarith [min_le_right u₁ v₁]
    linarith
  have hmax_ge : -D ≤ max u₁ v₁ - max u₂ v₂ := by
    have : max u₂ v₂ ≤ max u₁ v₁ + D :=
      max_le (by linarith [le_max_left u₁ v₁]) (by linarith [le_max_right u₁ v₁])
    linarith
  have hmax_le : max u₁ v₁ - max u₂ v₂ ≤ D := by
    have : max u₁ v₁ ≤ max u₂ v₂ + D :=
      max_le (by linarith [le_max_left u₂ v₂]) (by linarith [le_max_right u₂ v₂])
    linarith
  exact max_le (abs_le.mpr ⟨hmin_ge, hmin_le⟩) (abs_le.mpr ⟨hmax_ge, hmax_le⟩)

/-- Global clamped ODE vector field on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ for
continuation beyond $r_0$. -/
private noncomputable def clampedBallVF (aHat bHat : ℝ → ℝ → ℝ) (Cgrav δc r₀ Rmax : ℝ)
    (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let rc := clampIcc r₀ Rmax z.1
  let p := projT δc z.2
  (1, qFn aHat bHat p * (p.2 - p.1) / rc - hFn aHat Cgrav p * rc,
    -3 / rc * (clampIcc 0 (δc + 1) z.2.2 - clampIcc 0 (δc + 1) z.2.1))

private lemma lipschitzWith_clampedBallVF
    {aHat bHat : ℝ → ℝ → ℝ} {Cgrav δc a b m_a r₀ Rmax : ℝ} {La Lb : ℝ≥0}
    (hCgrav : 0 < Cgrav) (hδc : 1 < δc) (ha : 0 < a) (ha1 : a < 1) (hb : δc < b)
    (hm_a : 0 < m_a) (hr₀ : 0 < r₀) (hR : r₀ ≤ Rmax)
    (hb_diag : ∀ d ∈ Set.Icc a b, bHat d d = 0)
    (ha_lip : LipschitzOnWith La (Function.uncurry aHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (hb_lip : LipschitzOnWith Lb (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (ha_T : ∀ p : ℝ × ℝ, 1 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ δc → m_a ≤ aHat p.1 p.2) :
    ∃ Kv : ℝ≥0, LipschitzWith Kv (clampedBallVF aHat bHat Cgrav δc r₀ Rmax) := by
  let T : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ δc}
  have hT_sub : T ⊆ Set.Icc a b ×ˢ Set.Icc a b := fun p hp ↦
    ⟨⟨by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩,
     ⟨by linarith [hp.1, hp.2.1], by linarith [hp.2.2]⟩⟩
  obtain ⟨Lq, Lh, hLq, hLh⟩ := subset_quotient_lipschitz ha (by linarith) hm_a hT_sub
    hb_diag ha_lip hb_lip (fun p hp ↦ ha_T p hp.1 hp.2.1 hp.2.2)
  have hp_lip : LipschitzWith 1 (fun z : ℝ × ℝ × ℝ ↦ projT δc z.2) := by
    have := (lipschitzWith_projT δc).comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ))
    rw [mul_one] at this; exact this
  have hrc_lip : LipschitzWith 1 (fun z : ℝ × ℝ × ℝ ↦ clampIcc r₀ Rmax z.1) := by
    have := (lipschitzWith_clampIcc r₀ Rmax).comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ × ℝ))
    rw [mul_one] at this; exact this
  have hrc_inv : LipschitzWith (1 / ⟨r₀, hr₀.le⟩ ^ 2)
      (fun z : ℝ × ℝ × ℝ ↦ (clampIcc r₀ Rmax z.1)⁻¹) :=
    lipschitzWith_inv_of_bdd (c := ⟨r₀, hr₀.le⟩) (by exact_mod_cast hr₀) hrc_lip fun z ↦ by
      have hm := clampIcc_mem hR z.1
      rw [abs_of_pos (lt_of_lt_of_le hr₀ hm.1)]; exact hm.1
  have hq_lip : LipschitzWith Lq (fun z : ℝ × ℝ × ℝ ↦ qFn aHat bHat (projT δc z.2)) := by
    have h := lipschitzOnWith_comp_lipschitzWith hLq hp_lip (fun z ↦ projT_mem hδc.le z.2)
    rw [mul_one] at h; exact h
  have hh_lip : LipschitzWith Lh (fun z : ℝ × ℝ × ℝ ↦ hFn aHat Cgrav (projT δc z.2)) := by
    have h := lipschitzOnWith_comp_lipschitzWith hLh hp_lip (fun z ↦ projT_mem hδc.le z.2)
    rw [mul_one] at h; exact h
  have hdiff_lip : LipschitzWith (1 + 1)
      (fun z : ℝ × ℝ × ℝ ↦ (projT δc z.2).2 - (projT δc z.2).1) := by
    have hs := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp hp_lip
    have hf := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp hp_lip
    rw [one_mul] at hs hf; exact hs.sub hf
  have hq_bd : ∀ z : ℝ × ℝ × ℝ, |qFn aHat bHat (projT δc z.2)| ≤
      ↑(Lb * ⟨δc, by linarith⟩ / ⟨m_a, hm_a.le⟩) := fun z ↦ by
    have hm := projT_mem hδc.le z.2; have hab := hT_sub hm
    rw [qFn_def, abs_div, abs_of_pos (lt_of_lt_of_le hm_a (ha_T _ hm.1 hm.2.1 hm.2.2))]
    have hb1 := bHat_abs_le_of_lip_diag hb_diag hb_lip hab.1 hab.2
    have hed : |(projT δc z.2).2 - (projT δc z.2).1| ≤ δc := by
      rw [abs_of_nonneg (sub_nonneg.mpr hm.2.1)]; linarith [hm.1, hm.2.2]
    exact div_le_div₀ (by positivity)
      (hb1.trans (mul_le_mul_of_nonneg_left hed (NNReal.coe_nonneg Lb)))
      hm_a (ha_T _ hm.1 hm.2.1 hm.2.2)
  have hh_bd : ∀ z : ℝ × ℝ × ℝ, |hFn aHat Cgrav (projT δc z.2)| ≤
      ↑(⟨Cgrav * δc ^ 2 / m_a, by positivity⟩ : ℝ≥0) := fun z ↦ by
    have hm := projT_mem hδc.le z.2
    rw [hFn_def, abs_of_pos (div_pos (mul_pos (mul_pos hCgrav (by linarith [hm.1, hm.2.1]))
      (by linarith [hm.1])) (lt_of_lt_of_le hm_a (ha_T _ hm.1 hm.2.1 hm.2.2)))]
    have hmul : (projT δc z.2).2 * (projT δc z.2).1 ≤ δc ^ 2 := by
      rw [sq]; exact mul_le_mul hm.2.2 (hm.2.1.trans hm.2.2) (by linarith [hm.1]) (by linarith)
    exact div_le_div₀ (by positivity) (by nlinarith) hm_a (ha_T _ hm.1 hm.2.1 hm.2.2)
  have h1 := lipschitzWith_mul_of_bdd hq_lip hdiff_lip hq_bd fun z ↦ by
    have hm := projT_mem hδc.le z.2
    change |(projT δc z.2).2 - (projT δc z.2).1| ≤ (⟨δc, by linarith⟩ : ℝ≥0)
    rw [abs_of_nonneg (sub_nonneg.mpr hm.2.1)]; linarith [hm.1, hm.2.2]
  have hδc0 : 0 ≤ δc := by linarith
  have h1d := lipschitzWith_mul_of_bdd h1 hrc_inv
    (Mf := Lb * ⟨δc, hδc0⟩ / ⟨m_a, hm_a.le⟩ * ⟨δc, hδc0⟩)
    (Mg := ⟨r₀⁻¹, inv_nonneg.mpr hr₀.le⟩)
    (fun z ↦ by
      have hm := projT_mem hδc.le z.2
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hm.2.1)]
      have hdiff_le : (projT δc z.2).2 - (projT δc z.2).1 ≤ δc := by linarith [hm.1, hm.2.2]
      have hq' : |qFn aHat bHat (projT δc z.2)| ≤ ↑(Lb * ⟨δc, hδc0⟩ / ⟨m_a, hm_a.le⟩) := hq_bd z
      have hmul := mul_le_mul hq' hdiff_le (sub_nonneg.mpr hm.2.1) (NNReal.coe_nonneg _)
      exact hmul)
    (fun z ↦ by
      have hm := clampIcc_mem hR z.1; change |(clampIcc r₀ Rmax z.1)⁻¹| ≤ r₀⁻¹
      rw [abs_inv, abs_of_pos (lt_of_lt_of_le hr₀ hm.1)]; exact inv_anti₀ hr₀ hm.1)
  have h2 := lipschitzWith_mul_of_bdd hh_lip hrc_lip hh_bd fun z ↦ by
    have hm := clampIcc_mem hR z.1
    change |clampIcc r₀ Rmax z.1| ≤ (⟨Rmax, hr₀.le.trans hR⟩ : ℝ≥0)
    rw [abs_of_pos (lt_of_lt_of_le hr₀ hm.1)]; exact hm.2
  have hcomp2_eq : (fun z : ℝ × ℝ × ℝ ↦ (clampedBallVF aHat bHat Cgrav δc r₀ Rmax z).2.1) =
      (fun x ↦ qFn aHat bHat (projT δc x.2) * ((projT δc x.2).2 - (projT δc x.2).1) *
          (clampIcc r₀ Rmax x.1)⁻¹ - hFn aHat Cgrav (projT δc x.2) * clampIcc r₀ Rmax x.1) := by
    ext z; simp [clampedBallVF, div_eq_mul_inv]
  have hcomp2 := hcomp2_eq ▸ (h1d.sub h2)
  have h0e : LipschitzWith 1 (fun z : ℝ × ℝ × ℝ ↦ clampIcc 0 (δc + 1) z.2.2) := by
    have := (lipschitzWith_clampIcc 0 (δc + 1)).comp
      ((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp
        (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)))
    simpa [Function.comp_def] using this
  have h0d : LipschitzWith 1 (fun z : ℝ × ℝ × ℝ ↦ clampIcc 0 (δc + 1) z.2.1) := by
    have := (lipschitzWith_clampIcc 0 (δc + 1)).comp
      ((LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp
        (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)))
    simpa [Function.comp_def] using this
  have h3 := lipschitzWith_mul_of_bdd hrc_inv (h0e.sub h0d)
    (Mf := ⟨r₀⁻¹, inv_nonneg.mpr hr₀.le⟩) (Mg := ⟨δc + 1, by linarith⟩)
    (fun z ↦ by
      have hm := clampIcc_mem hR z.1; change |(clampIcc r₀ Rmax z.1)⁻¹| ≤ r₀⁻¹
      rw [abs_inv, abs_of_pos (lt_of_lt_of_le hr₀ hm.1)]; exact inv_anti₀ hr₀ hm.1)
    (fun z ↦ by
      have he := clampIcc_mem (by linarith : (0 : ℝ) ≤ δc + 1) z.2.2
      have hd := clampIcc_mem (by linarith : (0 : ℝ) ≤ δc + 1) z.2.1
      change |clampIcc 0 (δc + 1) z.2.2 - clampIcc 0 (δc + 1) z.2.1| ≤ δc + 1
      rw [abs_le]; constructor <;> linarith [he.1, he.2, hd.1, hd.2])
  have hcomp3_eq : (fun z : ℝ × ℝ × ℝ ↦ (clampedBallVF aHat bHat Cgrav δc r₀ Rmax z).2.2) =
      (fun x ↦ -3 * x) ∘ (fun x ↦ (clampIcc r₀ Rmax x.1)⁻¹ *
        (clampIcc 0 (δc + 1) x.2.2 - clampIcc 0 (δc + 1) x.2.1)) := by
    ext z; simp [clampedBallVF]; ring
  have hcomp3 := hcomp3_eq ▸ ((lipschitzWith_const_mul (-3 : ℝ)).comp h3)
  exact ⟨_, (LipschitzWith.const (1 : ℝ)).prodMk (hcomp2.prodMk hcomp3)⟩

/-- Local right-hand ODE uniqueness on $[t_*, t_{\mathrm{hi}}] \subset (0, R_{\min})$ around
a point $(u_0, v_0) \in T$ where $\widehat{a} \ge m_a > 0$. -/
private lemma ode_extend_eqOn_pos
    {aHat bHat : ℝ → ℝ → ℝ} {Cgrav δc a b m_a r₁ Rmin t_star : ℝ} {La Lb : ℝ≥0}
    {δ' δ_full : ℝ → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : δc < b) (hm_a : 0 < m_a)
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < Rmin) (hr₁_le_t : r₁ ≤ t_star) (ht_lt : t_star < Rmin)
    (hbHat_diag : ∀ δ ∈ Set.Icc a b, bHat δ δ = 0)
    (hLa : LipschitzOnWith La (Function.uncurry aHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (hLb : LipschitzOnWith Lb (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (htri_t : 1 ≤ δ_full t_star ∧ δ_full t_star ≤ meanDensityRatio δ_full t_star ∧
      meanDensityRatio δ_full t_star ≤ δc)
    (ha_t : m_a ≤ aHat (δ_full t_star) (meanDensityRatio δ_full t_star))
    (hδ'_c : ContinuousOn δ' (Set.Icc 0 Rmin)) (hδf_c : ContinuousOn δ_full (Set.Icc 0 Rmin))
    (hδ'_d : ∀ r ∈ Set.Ioo 0 Rmin, DifferentiableAt ℝ δ' r)
    (hδf_d : ∀ r ∈ Set.Ioo 0 Rmin, DifferentiableAt ℝ δ_full r)
    (hode' : ∀ r ∈ Set.Ioo 0 Rmin, deriv δ' r =
      qFn aHat bHat (δ' r, meanDensityRatio δ' r) * (meanDensityRatio δ' r - δ' r) / r -
      hFn aHat Cgrav (δ' r, meanDensityRatio δ' r) * r)
    (hodef : ∀ r ∈ Set.Ioo 0 Rmin, deriv δ_full r =
      qFn aHat bHat (δ_full r, meanDensityRatio δ_full r) *
        (meanDensityRatio δ_full r - δ_full r) / r -
      hFn aHat Cgrav (δ_full r, meanDensityRatio δ_full r) * r)
    (heq_tstar : Set.EqOn δ' δ_full (Set.Icc 0 t_star)) :
    ∃ t_hi, t_star < t_hi ∧ t_hi < Rmin ∧ Set.EqOn δ' δ_full (Set.Icc t_star t_hi) := by
  have ht_pos : 0 < t_star := lt_of_lt_of_le hr₁ hr₁_le_t
  have hRmin : 0 < Rmin := lt_trans ht_pos ht_lt
  set u₀ := δ_full t_star
  set v₀ := meanDensityRatio δ_full t_star
  have hη'_t : meanDensityRatio δ' t_star = v₀ := meanDensityRatio_congr ht_pos.le heq_tstar
  have hδ'_t : δ' t_star = u₀ := heq_tstar ⟨ht_pos.le, le_rfl⟩
  set ρ_b : ℝ := min (min (1 - a) (b - δc)) (m_a / (2 * ((La : ℝ) + 1)))
  have hρ_b : 0 < ρ_b :=
    lt_min (lt_min (by linarith) (by linarith)) (div_pos hm_a (by positivity))
  let B : Set (ℝ × ℝ) := Set.Icc (u₀ - ρ_b) (u₀ + ρ_b) ×ˢ Set.Icc (v₀ - ρ_b) (v₀ + ρ_b)
  have hB_sub : B ⊆ Set.Icc a b ×ˢ Set.Icc a b := fun p hp ↦ by
    have h1 : ρ_b ≤ 1 - a := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ρ_b ≤ b - δc := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨⟨by linarith [hp.1.1, htri_t.1], by linarith [hp.1.2, htri_t.2.1, htri_t.2.2]⟩,
           ⟨by linarith [hp.2.1, htri_t.1, htri_t.2.1], by linarith [hp.2.2, htri_t.2.2]⟩⟩
  have hT_uv : (u₀, v₀) ∈ Set.Icc a b ×ˢ Set.Icc a b :=
    ⟨⟨by linarith [htri_t.1], by linarith [htri_t.2.1, htri_t.2.2]⟩,
     ⟨by linarith [htri_t.1, htri_t.2.1], by linarith [htri_t.2.2]⟩⟩
  have ha_B : ∀ p ∈ B, m_a / 2 ≤ aHat p.1 p.2 := fun p hp ↦ by
    have hdist : dist p (u₀, v₀) ≤ ρ_b := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    have hlip := (hLa.dist_le_mul p (hB_sub hp) (u₀, v₀) hT_uv).trans
      (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg La))
    simp only [Real.dist_eq, Function.uncurry] at hlip
    have hρa : (La : ℝ) * ρ_b ≤ m_a / 2 := by
      have h1 : ρ_b ≤ m_a / (2 * ((La : ℝ) + 1)) := min_le_right _ _
      have hfrac : (La : ℝ) / ((La : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have h2 : (La : ℝ) * (m_a / (2 * ((La : ℝ) + 1))) =
          ((La : ℝ) / ((La : ℝ) + 1)) * (m_a / 2) := by
        field_simp [show (La : ℝ) + 1 ≠ 0 by positivity]
      exact (mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg La)).trans
        (by rw [h2]; exact mul_le_of_le_one_left (half_pos hm_a).le hfrac)
    linarith only [(abs_le.mp (hlip.trans hρa)).1, ha_t]
  have hη'_c := continuousOn_meanDensityRatio hRmin hδ'_c
  have hηf_c := continuousOn_meanDensityRatio hRmin hδf_c
  have ht_mem : t_star ∈ Set.Icc 0 Rmin := ⟨ht_pos.le, ht_lt.le⟩
  obtain ⟨τ1, hτ1, hτ1_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hδ'_c t_star ht_mem) ρ_b hρ_b
  obtain ⟨τ2, hτ2, hτ2_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hη'_c t_star ht_mem) ρ_b hρ_b
  obtain ⟨τ3, hτ3, hτ3_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hδf_c t_star ht_mem) ρ_b hρ_b
  obtain ⟨τ4, hτ4, hτ4_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hηf_c t_star ht_mem) ρ_b hρ_b
  set τ : ℝ := min ((Rmin - t_star) / 2) (min (min τ1 τ2) (min τ3 τ4) / 2)
  have hτ : 0 < τ := lt_min (by linarith) (half_pos (lt_min (lt_min hτ1 hτ2) (lt_min hτ3 hτ4)))
  set t_hi : ℝ := t_star + τ
  have ht_hi_lt : t_hi < Rmin := by
    have : τ ≤ (Rmin - t_star) / 2 := min_le_left _ _; linarith
  have hinB : ∀ r ∈ Set.Icc t_star t_hi,
      (δ' r, meanDensityRatio δ' r) ∈ B ∧ (δ_full r, meanDensityRatio δ_full r) ∈ B :=
    fun r hr ↦ by
      have hr_m : r ∈ Set.Icc 0 Rmin := ⟨ht_pos.le.trans hr.1, hr.2.trans ht_hi_lt.le⟩
      have hd_le : dist r t_star ≤ τ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2]
      have hτ_half : τ ≤ min (min τ1 τ2) (min τ3 τ4) / 2 := min_le_right _ _
      have h1 := (hτ1_bd hr_m (lt_of_le_of_lt hd_le (by
        have := (min_le_left (min τ1 τ2) (min τ3 τ4)).trans (min_le_left τ1 τ2); linarith))).le
      have h2 := (hτ2_bd hr_m (lt_of_le_of_lt hd_le (by
        have := (min_le_left (min τ1 τ2) (min τ3 τ4)).trans (min_le_right τ1 τ2); linarith))).le
      have h3 := (hτ3_bd hr_m (lt_of_le_of_lt hd_le (by
        have := (min_le_right (min τ1 τ2) (min τ3 τ4)).trans (min_le_left τ3 τ4); linarith))).le
      have h4 := (hτ4_bd hr_m (lt_of_le_of_lt hd_le (by
        have := (min_le_right (min τ1 τ2) (min τ3 τ4)).trans (min_le_right τ3 τ4); linarith))).le
      rw [Real.dist_eq, hδ'_t, abs_le] at h1
      rw [Real.dist_eq, hη'_t, abs_le] at h2
      rw [Real.dist_eq, abs_le] at h3
      rw [Real.dist_eq, abs_le] at h4
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
             ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hab : a ≤ b := by linarith [htri_t.1, htri_t.2.1, htri_t.2.2]
  obtain ⟨LqB, LhB, hLqB, hLhB⟩ := subset_quotient_lipschitz ha hab
    (half_pos hm_a) hB_sub hbHat_diag hLa hLb ha_B
  let clB : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (clampIcc (u₀ - ρ_b) (u₀ + ρ_b) p.1, clampIcc (v₀ - ρ_b) (v₀ + ρ_b) p.2)
  have hclB_mem : ∀ p, clB p ∈ B := fun p ↦
    ⟨clampIcc_mem (by linarith) p.1, clampIcc_mem (by linarith) p.2⟩
  have hclB_eq : ∀ p ∈ B, clB p = p := fun p hp ↦
    Prod.ext (clampIcc_of_mem hp.1) (clampIcc_of_mem hp.2)
  have hclB_lip : LipschitzWith 1 clB := by
    have h1 := (lipschitzWith_clampIcc (u₀ - ρ_b) (u₀ + ρ_b)).comp
      (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
    have h2 := (lipschitzWith_clampIcc (v₀ - ρ_b) (v₀ + ρ_b)).comp
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ))
    rw [mul_one] at h1 h2
    simpa using h1.prodMk h2
  let v2 : ℝ → ℝ × ℝ → ℝ × ℝ := fun r p ↦
    let rc := clampIcc r₁ Rmin r
    let q := clB p
    (qFn aHat bHat q * (q.2 - q.1) / rc - hFn aHat Cgrav q * rc,
      -3 / rc * (q.2 - q.1))
  have hqB_lip : LipschitzWith LqB (fun p ↦ qFn aHat bHat (clB p)) := by
    have h := lipschitzOnWith_comp_lipschitzWith hLqB hclB_lip hclB_mem
    rw [mul_one] at h; exact h
  have hhB_lip : LipschitzWith LhB (fun p ↦ hFn aHat Cgrav (clB p)) := by
    have h := lipschitzOnWith_comp_lipschitzWith hLhB hclB_lip hclB_mem
    rw [mul_one] at h; exact h
  have hdiffB_lip : LipschitzWith (1 + 1) (fun p ↦ (clB p).2 - (clB p).1) := by
    have hs := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp hclB_lip
    have hf := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp hclB_lip
    rw [one_mul] at hs hf; exact hs.sub hf
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hqB_bd : ∀ p, |qFn aHat bHat (clB p)| ≤
      ↑(Lb * ⟨b - a, hba0⟩ / ⟨m_a / 2, (half_pos hm_a).le⟩) := fun p ↦ by
    have hm := hclB_mem p; have hpab := hB_sub hm
    rw [qFn_def, abs_div, abs_of_pos (lt_of_lt_of_le (half_pos hm_a) (ha_B _ hm))]
    have hb1 := bHat_abs_le_of_lip_diag hbHat_diag hLb hpab.1 hpab.2
    have hed : |(clB p).2 - (clB p).1| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hpab.1.1, hpab.1.2, hpab.2.1, hpab.2.2]
    exact div_le_div₀ (by positivity)
      (hb1.trans (mul_le_mul_of_nonneg_left hed (NNReal.coe_nonneg Lb)))
      (half_pos hm_a) (ha_B _ hm)
  have hdiffB_bd : ∀ p, |(clB p).2 - (clB p).1| ≤ ↑(⟨b - a, hba0⟩ : ℝ≥0) := fun p ↦ by
    have hpab := hB_sub (hclB_mem p)
    change |(clB p).2 - (clB p).1| ≤ b - a
    rw [abs_le]; constructor <;> linarith [hpab.1.1, hpab.1.2, hpab.2.1, hpab.2.2]
  have hprodB_lip := lipschitzWith_mul_of_bdd hqB_lip hdiffB_lip hqB_bd hdiffB_bd
  set K1 : ℝ≥0 :=
    ⟨r₁⁻¹, inv_nonneg.mpr hr₁.le⟩ *
      (LqB * ⟨b - a, hba0⟩ +
        Lb * ⟨b - a, hba0⟩ / ⟨m_a / 2, (half_pos hm_a).le⟩ * (1 + 1)) +
    ⟨Rmin, hRmin.le⟩ * LhB
  set K2 : ℝ≥0 := ⟨3 / r₁, by positivity⟩ * (1 + 1)
  have hv2_lip : ∀ r : ℝ, LipschitzWith (max K1 K2) (v2 r) := fun r ↦ by
    have hrc := clampIcc_mem hr₁_lt.le r
    have hrc_pos : 0 < clampIcc r₁ Rmin r := lt_of_lt_of_le hr₁ hrc.1
    have hinv_le : ‖(clampIcc r₁ Rmin r)⁻¹‖₊ ≤ (⟨r₁⁻¹, inv_nonneg.mpr hr₁.le⟩ : ℝ≥0) := by
      refine NNReal.coe_le_coe.mp ?_
      change |(clampIcc r₁ Rmin r)⁻¹| ≤ r₁⁻¹
      rw [abs_inv, abs_of_pos hrc_pos]
      exact inv_anti₀ hr₁ hrc.1
    have hrc_le : ‖clampIcc r₁ Rmin r‖₊ ≤ (⟨Rmin, hRmin.le⟩ : ℝ≥0) := by
      refine NNReal.coe_le_coe.mp ?_
      change |clampIcc r₁ Rmin r| ≤ Rmin
      rw [abs_of_pos hrc_pos]
      exact hrc.2
    have h3_le : ‖-3 / clampIcc r₁ Rmin r‖₊ ≤ (⟨3 / r₁, by positivity⟩ : ℝ≥0) := by
      refine NNReal.coe_le_coe.mp ?_
      change |-3 / clampIcc r₁ Rmin r| ≤ 3 / r₁
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hrc_pos]
      exact div_le_div_of_nonneg_left (by norm_num) hr₁ hrc.1
    have hc1a : LipschitzWith (⟨r₁⁻¹, inv_nonneg.mpr hr₁.le⟩ *
        (LqB * ⟨b - a, hba0⟩ + Lb * ⟨b - a, hba0⟩ / ⟨m_a / 2, (half_pos hm_a).le⟩ * (1 + 1))) _ :=
      ((lipschitzWith_const_mul (clampIcc r₁ Rmin r)⁻¹).comp hprodB_lip).weaken
        (mul_le_mul_of_nonneg_right hinv_le zero_le)
    have hc1b : LipschitzWith (⟨Rmin, hRmin.le⟩ * LhB) _ :=
      ((lipschitzWith_const_mul (clampIcc r₁ Rmin r)).comp hhB_lip).weaken
        (mul_le_mul_of_nonneg_right hrc_le zero_le)
    have hc1_eq : (fun p ↦ (v2 r p).1) =
        fun p ↦ ((fun x ↦ (clampIcc r₁ Rmin r)⁻¹ * x) ∘
          (fun p ↦ qFn aHat bHat (clB p) * ((clB p).2 - (clB p).1))) p -
        ((fun x ↦ clampIcc r₁ Rmin r * x) ∘ (fun p ↦ hFn aHat Cgrav (clB p))) p := by
      ext p; simp [v2, div_eq_mul_inv]; ring
    have hc1 : LipschitzWith K1 (fun p ↦ (v2 r p).1) := hc1_eq ▸ (hc1a.sub hc1b)
    have hc2_eq : (fun p ↦ (v2 r p).2) =
        (fun x ↦ -3 / clampIcc r₁ Rmin r * x) ∘ (fun p ↦ (clB p).2 - (clB p).1) := by
      ext p; simp [v2]
    have hc2 : LipschitzWith K2 (fun p ↦ (v2 r p).2) := hc2_eq ▸
      (((lipschitzWith_const_mul (-3 / clampIcc r₁ Rmin r)).comp hdiffB_lip).weaken
        (mul_le_mul_of_nonneg_right h3_le zero_le))
    exact hc1.prodMk hc2
  have hsol_eq : Set.EqOn (fun r ↦ (δ' r, meanDensityRatio δ' r))
      (fun r ↦ (δ_full r, meanDensityRatio δ_full r)) (Set.Icc t_star t_hi) := by
    refine ODE_solution_unique hv2_lip
      ((hδ'_c.mono (Set.Icc_subset_Icc ht_pos.le ht_hi_lt.le)).prodMk
        (hη'_c.mono (Set.Icc_subset_Icc ht_pos.le ht_hi_lt.le)))
      (fun r hr ↦ ?_)
      ((hδf_c.mono (Set.Icc_subset_Icc ht_pos.le ht_hi_lt.le)).prodMk
        (hηf_c.mono (Set.Icc_subset_Icc ht_pos.le ht_hi_lt.le)))
      (fun r hr ↦ ?_) (Prod.ext hδ'_t hη'_t)
    · have hr_oo : r ∈ Set.Ioo 0 Rmin := ⟨lt_of_lt_of_le ht_pos hr.1, hr.2.trans ht_hi_lt⟩
      have hcl_r : clampIcc r₁ Rmin r = r :=
        clampIcc_of_mem ⟨hr₁_le_t.trans hr.1, hr_oo.2.le⟩
      have hcl_p : clB (δ' r, meanDensityRatio δ' r) = (δ' r, meanDensityRatio δ' r) :=
        hclB_eq _ (hinB r ⟨hr.1, hr.2.le⟩).1
      have hd1 : HasDerivAt δ' (v2 r (δ' r, meanDensityRatio δ' r)).1 r := by
        have h := (hδ'_d r hr_oo).hasDerivAt
        rw [hode' r hr_oo] at h; simpa only [v2, hcl_r, hcl_p] using h
      have hd2 : HasDerivAt (meanDensityRatio δ') (v2 r (δ' r, meanDensityRatio δ' r)).2 r := by
        have h := hasDerivAt_meanDensityRatio hRmin hδ'_c hr_oo
        simpa only [v2, hcl_r, hcl_p] using h
      exact HasDerivAt.hasDerivWithinAt (hd1.prodMk hd2)
    · have hr_oo : r ∈ Set.Ioo 0 Rmin := ⟨lt_of_lt_of_le ht_pos hr.1, hr.2.trans ht_hi_lt⟩
      have hcl_r : clampIcc r₁ Rmin r = r :=
        clampIcc_of_mem ⟨hr₁_le_t.trans hr.1, hr_oo.2.le⟩
      have hcl_p : clB (δ_full r, meanDensityRatio δ_full r) =
          (δ_full r, meanDensityRatio δ_full r) := hclB_eq _ (hinB r ⟨hr.1, hr.2.le⟩).2
      have hd1 : HasDerivAt δ_full (v2 r (δ_full r, meanDensityRatio δ_full r)).1 r := by
        have h := (hδf_d r hr_oo).hasDerivAt
        rw [hodef r hr_oo] at h; simpa only [v2, hcl_r, hcl_p] using h
      have hd2 : HasDerivAt (meanDensityRatio δ_full)
          (v2 r (δ_full r, meanDensityRatio δ_full r)).2 r := by
        have h := hasDerivAt_meanDensityRatio hRmin hδf_c hr_oo
        simpa only [v2, hcl_r, hcl_p] using h
      exact HasDerivAt.hasDerivWithinAt (hd1.prodMk hd2)
  exact ⟨t_hi, by linarith, ht_hi_lt, fun r hr ↦ congrArg Prod.fst (hsol_eq hr)⟩

/-- Main existence, monotonicity, and uniqueness theorem for strongly regular static
self-gravitating elastic balls on any constitutive model satisfying hyperbolicity and
sign bounds on the compact triangle $1 \le \delta \le \eta \le \delta_c$. -/
theorem existsUnique_stronglyRegularStaticBall
    {pRad pTan aHat bHat : ℝ → ℝ → ℝ} {G K δc a b : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hδc : 1 < δc)
    (ha : 0 < a) (ha1 : a < 1) (hb : δc < b)
    (hpRad_diff : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (Function.uncurry pRad) p)
    (hptan_diag : ∀ δ > 0, pTan δ δ = pRad δ δ)
    (haHat_eq : ∀ δ > 0, ∀ η > 0, generalAHat pRad δ η = aHat δ η)
    (hbHat_eq : ∀ δ > 0, ∀ η > 0, δ ≠ η → generalBHat pRad pTan δ η = bHat δ η)
    (hbHat_diag : ∀ δ ∈ Set.Icc a b, bHat δ δ = 0)
    (haHat_lip : ∃ L : ℝ≥0,
      LipschitzOnWith L (Function.uncurry aHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (hbHat_lip : ∃ L : ℝ≥0,
      LipschitzOnWith L (Function.uncurry bHat) (Set.Icc a b ×ˢ Set.Icc a b))
    (haHat_pos : ∀ δ η, 1 ≤ δ → δ ≤ η → η ≤ δc → 0 < aHat δ η)
    (hbHat_nonpos : ∀ δ η, 1 ≤ δ → δ ≤ η → η ≤ δc → bHat δ η ≤ 0)
    (hpRad_center : 0 < pRad δc δc)
    (hpRad_one : ∀ η ∈ Set.Icc 1 δc, pRad 1 η ≤ 0) :
    (∃ R δ, IsStronglyRegularStaticBall pRad pTan G K (K * δc) R δ ∧
      (∀ r ∈ Set.Icc 0 R, 1 ≤ δ r ∧ δ r ≤ meanDensityRatio δ r ∧
        meanDensityRatio δ r ≤ δc) ∧
      (∀ r ∈ Set.Ioc 0 R, δ r < meanDensityRatio δ r ∧ meanDensityRatio δ r < δc)) ∧
    (∀ R₁ R₂ δ₁ δ₂,
      IsStronglyRegularStaticBall pRad pTan G K (K * δc) R₁ δ₁ →
      IsStronglyRegularStaticBall pRad pTan G K (K * δc) R₂ δ₂ →
      R₁ = R₂ ∧ Set.EqOn δ₁ δ₂ (Set.Icc 0 R₁)) := by
  obtain ⟨La, hLa⟩ := haHat_lip; obtain ⟨Lb, hLb⟩ := hbHat_lip
  set Cgrav : ℝ := 4 * Real.pi * G * K ^ 2 / 3
  have hCgrav : 0 < Cgrav := by positivity
  -- Compact triangle T = {1 ≤ δ ≤ η ≤ δc} and uniform bounds on aHat
  let T : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ δc}
  have hT_sub : T ⊆ Set.Icc a b ×ˢ Set.Icc a b := fun p hp ↦
    ⟨⟨by linarith [hp.1], by linarith [hp.2.1, hp.2.2]⟩,
     ⟨by linarith [hp.1, hp.2.1], by linarith [hp.2.2]⟩⟩
  have hT_closed : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hT_comp : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hT_closed
      fun p hp ↦ ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
  have hT_ne : T.Nonempty := ⟨(1, 1), le_rfl, le_rfl, hδc.le⟩
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := hT_comp.exists_isMinOn hT_ne (hLa.continuousOn.mono hT_sub)
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := hT_comp.exists_isMaxOn hT_ne (hLa.continuousOn.mono hT_sub)
  set m_a : ℝ := aHat pmin.1 pmin.2; set M_a : ℝ := aHat pmax.1 pmax.2
  have hm_a : 0 < m_a := haHat_pos pmin.1 pmin.2 hpmin_mem.1 hpmin_mem.2.1 hpmin_mem.2.2
  have ha_T : ∀ p ∈ T, m_a ≤ aHat p.1 p.2 ∧ aHat p.1 p.2 ≤ M_a :=
    fun p hp ↦ ⟨hpmin hp, hpmax hp⟩
  have hmM : m_a ≤ M_a := (ha_T pmax hpmax_mem).1
  -- Center box [δc - εc, δc + εc]^2 where aHat ≥ m_a/2 and pRad > 0
  have hpRad_cont_c : ContinuousAt (Function.uncurry pRad) (δc, δc) :=
    (hpRad_diff (δc, δc) ⟨zero_lt_one.trans hδc, zero_lt_one.trans hδc⟩).continuousAt
  obtain ⟨ρp, hρp, hpRad_pos_ball⟩ :=
    Metric.continuousAt_iff.mp hpRad_cont_c (pRad δc δc) hpRad_center
  set εc : ℝ := min (min ((δc - 1) / 2) (min (b - δc) (ρp / 2))) (m_a / (2 * ((La : ℝ) + 1)))
  have hεc : 0 < εc := lt_min (lt_min (by linarith) (lt_min (by linarith) (half_pos hρp)))
    (div_pos hm_a (by positivity))
  have hε_lo1 : 1 < δc - εc := by
    have : εc ≤ (δc - 1) / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hε_lo : a ≤ δc - εc := by linarith
  have hε_hi : δc + εc ≤ b := by
    have : εc ≤ b - δc := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have ha_box : ∀ p ∈ Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc),
      m_a / 2 ≤ aHat p.1 p.2 ∧ aHat p.1 p.2 ≤ M_a + m_a / 2 := fun p hp ↦ by
    have hp_ab : p ∈ Set.Icc a b ×ˢ Set.Icc a b :=
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hδc_ab : (δc, δc) ∈ Set.Icc a b ×ˢ Set.Icc a b :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hdist : dist p (δc, δc) ≤ εc := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    have hlip := (hLa.dist_le_mul p hp_ab (δc, δc) hδc_ab).trans
      (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg La))
    simp only [Real.dist_eq, Function.uncurry] at hlip
    have hεa : (La : ℝ) * εc ≤ m_a / 2 := by
      have h1 : εc ≤ m_a / (2 * ((La : ℝ) + 1)) := min_le_right _ _
      have hfrac : (La : ℝ) / ((La : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h2 : (La : ℝ) * (m_a / (2 * ((La : ℝ) + 1))) =
          ((La : ℝ) / ((La : ℝ) + 1)) * (m_a / 2) := by
        field_simp [show (La : ℝ) + 1 ≠ 0 by positivity]
      exact (mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg La)).trans
        (by rw [h2]; exact mul_le_of_le_one_left (half_pos hm_a).le hfrac)
    have hc_mem : (δc, δc) ∈ T := ⟨hδc.le, le_rfl, le_rfl⟩
    have hbounds := ha_T (δc, δc) hc_mem
    have habs := abs_le.mp (hlip.trans hεa)
    exact ⟨by linarith, by linarith⟩
  have hpRad_box : ∀ p ∈ Set.Icc (δc - εc) (δc + εc) ×ˢ Set.Icc (δc - εc) (δc + εc),
      0 < pRad p.1 p.2 := fun p hp ↦ by
    have hdist : dist p (δc, δc) < ρp := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hεp : εc ≤ ρp / 2 :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      exact max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    have h1 := hpRad_pos_ball hdist
    simp only [Real.dist_eq, Function.uncurry] at h1; linarith [(abs_lt.mp h1).1]
  -- Step 1: Local existence on [0, r₀]
  obtain ⟨r₀, hr₀, δ_loc, hδ_loc0, hδ_loc_c, hδ_loc_anti, hδ_loc_box, hδ_loc_d, hδ_loc_r0,
      hδ_loc_0d, hδ_loc_0c⟩ :=
    local_staticBall_exists hCgrav ha hεc (half_pos hm_a) (by linarith) hε_lo hε_lo1 hε_hi
      hbHat_diag hLa hLb ha_box
  -- Step 2: Global continuation beyond r₀ via ODE.globalSolution
  set R_upper : ℝ := Real.sqrt (r₀ ^ 2 + 2 * δc / (Cgrav / M_a))
  have hM_a_pos : 0 < M_a := lt_of_lt_of_le hm_a hmM
  have hR_upper_sq : R_upper ^ 2 = r₀ ^ 2 + 2 * δc / (Cgrav / M_a) :=
    Real.sq_sqrt (by positivity)
  have hr₀_lt_Ru : r₀ < R_upper := by
    have hsq : r₀ ^ 2 < R_upper ^ 2 := by
      rw [hR_upper_sq]
      have : 0 < 2 * δc / (Cgrav / M_a) := by positivity
      linarith
    have hRu_nn : 0 ≤ R_upper := Real.sqrt_nonneg _
    nlinarith
  set Rmax : ℝ := R_upper + 1
  have hRmax : r₀ ≤ Rmax := by linarith
  obtain ⟨Kv, hKv⟩ := lipschitzWith_clampedBallVF hCgrav hδc ha ha1 hb hm_a hr₀ hRmax
    hbHat_diag hLa hLb (fun p h1 h12 h2 ↦ (ha_T p ⟨h1, h12, h2⟩).1)
  let V := clampedBallVF aHat bHat Cgrav δc r₀ Rmax
  let γ := ODE.globalSolution V hKv (r₀, δ_loc r₀, meanDensityRatio δ_loc r₀)
  have hγ_fst : ∀ t : ℝ, (γ t).1 = r₀ + t := fun t ↦ by
    have hconst : ∀ s : ℝ, deriv (fun u ↦ (γ u).1 - (r₀ + u)) s = 0 := fun s ↦ by
      have hd1 : HasDerivAt (fun u ↦ (γ u).1) 1 s := by
        simpa [V, clampedBallVF] using
          hasDerivAt_triple_fst (ODE.hasDerivAt_globalSolution V hKv _ s)
      have hd2 : HasDerivAt (fun u ↦ r₀ + u) 1 s := by simpa using (hasDerivAt_id s).const_add r₀
      have hsub : HasDerivAt (fun u ↦ (γ u).1 - (r₀ + u)) (1 - 1) s := hd1.sub hd2
      rw [hsub.deriv, sub_self]
    have hdiff : Differentiable ℝ (fun u ↦ (γ u).1 - (r₀ + u)) := fun s ↦
      (hasDerivAt_triple_fst (ODE.hasDerivAt_globalSolution V hKv _ s)).differentiableAt.sub
        ((differentiableAt_id).const_add r₀)
    have h0 := is_const_of_deriv_eq_zero hdiff hconst t 0
    simp only [γ, ODE.globalSolution_zero, add_zero, sub_self] at h0; linarith
  let δ_ode : ℝ → ℝ := fun r ↦ (γ (r - r₀)).2.1
  let η_ode : ℝ → ℝ := fun r ↦ (γ (r - r₀)).2.2
  have hδ_ode_r0 : δ_ode r₀ = δ_loc r₀ := by simp [δ_ode, γ]
  have hη_ode_r0 : η_ode r₀ = meanDensityRatio δ_loc r₀ := by simp [η_ode, γ]
  have hδ_ode_d : ∀ r : ℝ, HasDerivAt δ_ode (V (r, δ_ode r, η_ode r)).2.1 r := fun r ↦ by
    have h1 := (hasDerivAt_triple_snd_fst (ODE.hasDerivAt_globalSolution V hKv
      (r₀, δ_loc r₀, meanDensityRatio δ_loc r₀) (r - r₀))).comp r ((hasDerivAt_id r).sub_const r₀)
    have h2 : γ (r - r₀) = (r, δ_ode r, η_ode r) := by
      ext
      · rw [hγ_fst]; ring
      · rfl
      · rfl
    dsimp only [γ] at h2; rw [h2, mul_one] at h1; exact h1
  have hη_ode_d : ∀ r : ℝ, HasDerivAt η_ode (V (r, δ_ode r, η_ode r)).2.2 r := fun r ↦ by
    have h1 := (hasDerivAt_triple_snd_snd (ODE.hasDerivAt_globalSolution V hKv
      (r₀, δ_loc r₀, meanDensityRatio δ_loc r₀) (r - r₀))).comp r ((hasDerivAt_id r).sub_const r₀)
    have h2 : γ (r - r₀) = (r, δ_ode r, η_ode r) := by
      ext
      · rw [hγ_fst]; ring
      · rfl
      · rfl
    dsimp only [γ] at h2; rw [h2, mul_one] at h1; exact h1
  have hδ_ode_deriv_le : ∀ r : ℝ, deriv δ_ode r ≤ -(Cgrav / M_a) * clampIcc r₀ Rmax r := fun r ↦ by
    rw [(hδ_ode_d r).deriv]
    simp only [V, clampedBallVF]
    set p := projT δc (δ_ode r, η_ode r)
    have hp := projT_mem hδc.le (δ_ode r, η_ode r)
    have ha_p := ha_T p hp
    have ha_pos : 0 < aHat p.1 p.2 := lt_of_lt_of_le hm_a ha_p.1
    have hrc_pos : 0 < clampIcc r₀ Rmax r := lt_of_lt_of_le hr₀ (clampIcc_mem hRmax r).1
    have hq_nonpos : qFn aHat bHat p * (p.2 - p.1) / clampIcc r₀ Rmax r ≤ 0 := by
      rw [qFn_def]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (hbHat_nonpos p.1 p.2 hp.1 hp.2.1 hp.2.2) ha_pos.le)
        (sub_nonneg.mpr hp.2.1)) hrc_pos.le
    have hgrav_ge : Cgrav / M_a ≤ hFn aHat Cgrav p := by
      rw [hFn_def]
      have hed : 1 ≤ p.2 * p.1 := by nlinarith [hp.1, hp.2.1]
      exact div_le_div₀ (by nlinarith [hCgrav, hed]) (by nlinarith [hCgrav, hed]) ha_pos ha_p.2
    nlinarith
  have hδ_ode_anti : StrictAnti δ_ode := strictAnti_of_deriv_neg fun r ↦ by
    have hrc : 0 < clampIcc r₀ Rmax r := lt_of_lt_of_le hr₀ (clampIcc_mem hRmax r).1
    have : 0 < Cgrav / M_a * clampIcc r₀ Rmax r := by positivity
    linarith [hδ_ode_deriv_le r]
  have hδ_ode_cont : Continuous δ_ode :=
    continuous_iff_continuousAt.mpr fun r ↦ (hδ_ode_d r).continuousAt
  have hη_ode_cont : Continuous η_ode :=
    continuous_iff_continuousAt.mpr fun r ↦ (hη_ode_d r).continuousAt
  have hδ_ode_Ru : δ_ode R_upper < 1 := by
    have ha : AntitoneOn (fun r ↦ δ_ode r + Cgrav / (2 * M_a) * r ^ 2) (Set.Icc r₀ R_upper) :=
      antitoneOn_of_deriv_nonpos (convex_Icc r₀ R_upper)
        (hδ_ode_cont.continuousOn.add
          (continuousOn_const.mul (continuous_pow 2).continuousOn))
        (fun r _ ↦ ((hδ_ode_d r).differentiableAt.add
          ((differentiableAt_pow 2).const_mul _)).differentiableWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hsq : HasDerivAt (fun x : ℝ ↦ Cgrav / (2 * M_a) * x ^ 2) (Cgrav / M_a * r) r := by
            convert (hasDerivAt_pow 2 r).const_mul (Cgrav / (2 * M_a)) using 1; ring
          have hadd : HasDerivAt (fun x : ℝ ↦ δ_ode x + Cgrav / (2 * M_a) * x ^ 2)
              ((V (r, δ_ode r, η_ode r)).2.1 + Cgrav / M_a * r) r := (hδ_ode_d r).add hsq
          rw [hadd.deriv]
          have hcl : clampIcc r₀ Rmax r = r := clampIcc_of_mem ⟨hr.1.le, by linarith [hr.2]⟩
          have hd := hδ_ode_deriv_le r; rw [(hδ_ode_d r).deriv, hcl] at hd; linarith)
    have hle := ha ⟨le_rfl, hr₀_lt_Ru.le⟩ ⟨hr₀_lt_Ru.le, le_rfl⟩ hr₀_lt_Ru.le
    have hcalc : Cgrav / (2 * M_a) * (R_upper ^ 2 - r₀ ^ 2) = δc := by
      rw [hR_upper_sq]; field_simp [hCgrav.ne', hM_a_pos.ne']; ring
    have hδr0_le : δ_ode r₀ ≤ δc := by rw [hδ_ode_r0]; exact (hδ_loc_box r₀ ⟨hr₀.le, le_rfl⟩).1.2
    linarith
  have hδ_ode_r0_gt1 : 1 < δ_ode r₀ := by
    rw [hδ_ode_r0]; linarith [(hδ_loc_box r₀ ⟨hr₀.le, le_rfl⟩).1.1, hε_lo1]
  obtain ⟨R₁, hR₁_mem, hδ_ode_R1⟩ := intermediate_value_Icc' hr₀_lt_Ru.le
    hδ_ode_cont.continuousOn ⟨hδ_ode_Ru.le, hδ_ode_r0_gt1.le⟩
  have hr₀_lt_R1 : r₀ < R₁ := lt_of_le_of_ne hR₁_mem.1 fun heq ↦ by
    subst heq; linarith
  have hR₁_pos : 0 < R₁ := lt_trans hr₀ hr₀_lt_R1
  -- Glued profile δ_full on [0, R₁]
  let δ_full : ℝ → ℝ := fun r ↦ if r ≤ r₀ then δ_loc (clampIcc 0 r₀ r) else δ_ode r
  have hδ_full_le : ∀ r ∈ Set.Icc 0 r₀, δ_full r = δ_loc r := fun r hr ↦ by
    simp only [δ_full, hr.2, ↓reduceIte, clampIcc_of_mem hr]
  have hδ_full_ge : ∀ r, r₀ ≤ r → δ_full r = δ_ode r := fun r hr ↦ by
    by_cases heq : r = r₀
    · subst heq; simp [δ_full, clampIcc_of_mem ⟨hr₀.le, le_rfl⟩, hδ_ode_r0]
    · simp [δ_full, not_le.mpr (lt_of_le_of_ne hr (Ne.symm heq))]
  have hδ_full_cont : Continuous δ_full :=
    Continuous.if_le (hδ_loc_c.comp_continuous (continuous_clampIcc 0 r₀) (clampIcc_mem hr₀.le))
      hδ_ode_cont continuous_id continuous_const fun r hr ↦ by
        rw [hr, clampIcc_of_mem ⟨hr₀.le, le_rfl⟩, hδ_ode_r0]
  have hδ_full_anti : StrictAntiOn δ_full (Set.Icc 0 R₁) := fun x hx y hy hxy ↦ by
    rcases le_or_gt y r₀ with hyr | hyr
    · rw [hδ_full_le x ⟨hx.1, hxy.le.trans hyr⟩, hδ_full_le y ⟨hy.1, hyr⟩]
      exact hδ_loc_anti ⟨hx.1, hxy.le.trans hyr⟩ ⟨hy.1, hyr⟩ hxy
    · rcases le_or_gt x r₀ with hxr | hxr
      · rw [hδ_full_le x ⟨hx.1, hxr⟩, hδ_full_ge y hyr.le]
        have h1 : δ_loc r₀ ≤ δ_loc x := hδ_loc_anti.antitoneOn ⟨hx.1, hxr⟩ ⟨hr₀.le, le_rfl⟩ hxr
        have h2 : δ_ode y < δ_ode r₀ := hδ_ode_anti hyr
        linarith [hδ_ode_r0]
      · rw [hδ_full_ge x hxr.le, hδ_full_ge y hyr.le]; exact hδ_ode_anti hxy
  have hδ_full_tri : ∀ r ∈ Set.Icc 0 R₁, 1 ≤ δ_full r ∧ δ_full r ≤ meanDensityRatio δ_full r ∧
      meanDensityRatio δ_full r ≤ δc := fun r hr ↦ by
    have h1 : 1 ≤ δ_full r := by
      have := hδ_full_anti.antitoneOn hr ⟨hR₁_pos.le, le_rfl⟩ hr.2
      rw [hδ_full_ge R₁ hR₁_mem.1, hδ_ode_R1] at this; exact this
    have h2 : δ_full r ≤ δc := by
      have := hδ_full_anti.antitoneOn ⟨le_rfl, hR₁_pos.le⟩ hr hr.1
      rw [hδ_full_le 0 ⟨le_rfl, hr₀.le⟩, hδ_loc0] at this; exact this
    by_cases hr0 : r = 0
    · subst hr0; simp [h1, h2]
    · have hlt := delta_lt_meanDensityRatio_lt_zero (lt_of_le_of_ne hr.1 (Ne.symm hr0))
        (hδ_full_cont.continuousOn.mono (Set.Icc_subset_Icc_right hr.2))
        (hδ_full_anti.mono (Set.Icc_subset_Icc_right hr.2))
      rw [hδ_full_le 0 ⟨le_rfl, hr₀.le⟩, hδ_loc0] at hlt
      exact ⟨h1, hlt.1.le, hlt.2.le⟩
  -- Identify η_ode = meanDensityRatio δ_full on [r₀, R₁] via 1D ODE_solution_unique
  have hη_eq : Set.EqOn (meanDensityRatio δ_full) η_ode (Set.Icc r₀ R₁) := by
    let w : ℝ → ℝ → ℝ := fun r y ↦
      -3 / clampIcc r₀ Rmax r * (clampIcc 0 (δc + 1) y - clampIcc 0 (δc + 1) (δ_ode r))
    have hw_lip : ∀ r : ℝ, LipschitzWith (⟨3 / r₀, by positivity⟩ : ℝ≥0) (w r) := fun r ↦ by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      simp only [w, Real.dist_eq]
      have hrc := (clampIcc_mem hRmax r).1
      rw [show -3 / clampIcc r₀ Rmax r * (clampIcc 0 (δc + 1) y₁ - clampIcc 0 (δc + 1) (δ_ode r)) -
          -3 / clampIcc r₀ Rmax r * (clampIcc 0 (δc + 1) y₂ - clampIcc 0 (δc + 1) (δ_ode r)) =
          (-3 / clampIcc r₀ Rmax r) * (clampIcc 0 (δc + 1) y₁ - clampIcc 0 (δc + 1) y₂) by ring,
        abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (lt_of_lt_of_le hr₀ hrc)]
      have hcl := (lipschitzWith_clampIcc 0 (δc + 1)).dist_le_mul y₁ y₂
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hcl
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hr₀ hrc)
        hcl (abs_nonneg _) (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hr₀.le)
    refine ODE_solution_unique hw_lip
      ((continuousOn_meanDensityRatio hR₁_pos hδ_full_cont.continuousOn).mono
        (Set.Icc_subset_Icc_left hr₀.le))
      (fun r hr ↦ ?_) hη_ode_cont.continuousOn
      (fun r _ ↦ (hη_ode_d r).hasDerivWithinAt) ?_
    · have hrIoo : r ∈ Set.Ioo 0 R₁ := ⟨lt_of_lt_of_le hr₀ hr.1, hr.2⟩
      have htri := hδ_full_tri r ⟨hrIoo.1.le, hr.2.le⟩
      have hcl_r : clampIcc r₀ Rmax r = r := clampIcc_of_mem ⟨hr.1, by linarith [hr.2, hR₁_mem.2]⟩
      have hcl_η : clampIcc 0 (δc + 1) (meanDensityRatio δ_full r) = meanDensityRatio δ_full r :=
        clampIcc_of_mem ⟨by linarith [htri.1, htri.2.1], by linarith [htri.2.2]⟩
      have hcl_δ : clampIcc 0 (δc + 1) (δ_ode r) = δ_full r := by
        rw [← hδ_full_ge r hr.1]
        exact clampIcc_of_mem ⟨by linarith [htri.1], by linarith [htri.2.1, htri.2.2]⟩
      have hw_eq : w r (meanDensityRatio δ_full r) =
          -3 / r * (meanDensityRatio δ_full r - δ_full r) := by
        simp only [w, hcl_r, hcl_η, hcl_δ]
      rw [hw_eq]
      exact (hasDerivAt_meanDensityRatio hR₁_pos hδ_full_cont.continuousOn hrIoo).hasDerivWithinAt
    · rw [hη_ode_r0]; exact meanDensityRatio_congr hr₀.le hδ_full_le
  -- δ_full solves ODE (1.3a) on all of (0, R₁)
  have hδ_full_d : ∀ r ∈ Set.Ioo 0 R₁, HasDerivAt δ_full
      (qFn aHat bHat (δ_full r, meanDensityRatio δ_full r) *
          (meanDensityRatio δ_full r - δ_full r) / r -
        hFn aHat Cgrav (δ_full r, meanDensityRatio δ_full r) * r) r := fun r hr ↦ by
    rcases lt_trichotomy r r₀ with hlt | hEq | hgt
    · have hη_eq' : meanDensityRatio δ_full r = meanDensityRatio δ_loc r :=
        meanDensityRatio_congr hr.1.le (fun s hs ↦ hδ_full_le s ⟨hs.1, hs.2.trans hlt.le⟩)
      have hd := (hδ_loc_d r ⟨hr.1, hlt⟩).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hlt)
          fun s hs ↦ hδ_full_le s ⟨hs.1.le, hs.2.le⟩)
      rwa [← hδ_full_le r ⟨hr.1.le, hlt.le⟩, ← hη_eq'] at hd
    · rw [hEq]
      have hη_eq' : meanDensityRatio δ_full r₀ = meanDensityRatio δ_loc r₀ :=
        meanDensityRatio_congr hr₀.le hδ_full_le
      have hL : HasDerivWithinAt δ_full
          (qFn aHat bHat (δ_full r₀, meanDensityRatio δ_full r₀) *
            (meanDensityRatio δ_full r₀ - δ_full r₀) / r₀ -
            hFn aHat Cgrav (δ_full r₀, meanDensityRatio δ_full r₀) * r₀) (Set.Iic r₀) r₀ := by
        rw [hδ_full_le r₀ ⟨hr₀.le, le_rfl⟩, hη_eq']
        refine hδ_loc_r0.congr_of_eventuallyEq ?_ (hδ_full_le r₀ ⟨hr₀.le, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀),
          self_mem_nhdsWithin] with s hs0 hsr
        exact hδ_full_le s ⟨hs0.le, hsr⟩
      have hR' : HasDerivWithinAt δ_full
          (qFn aHat bHat (δ_full r₀, meanDensityRatio δ_full r₀) *
            (meanDensityRatio δ_full r₀ - δ_full r₀) / r₀ -
            hFn aHat Cgrav (δ_full r₀, meanDensityRatio δ_full r₀) * r₀) (Set.Ici r₀) r₀ := by
        have htri := hδ_full_tri r₀ ⟨hr₀.le, hr₀_lt_R1.le⟩
        have hV : (V (r₀, δ_ode r₀, η_ode r₀)).2.1 =
            qFn aHat bHat (δ_full r₀, meanDensityRatio δ_full r₀) *
              (meanDensityRatio δ_full r₀ - δ_full r₀) / r₀ -
              hFn aHat Cgrav (δ_full r₀, meanDensityRatio δ_full r₀) * r₀ := by
          simp only [V, clampedBallVF, clampIcc_of_mem ⟨le_rfl, hRmax⟩, ← hδ_full_ge r₀ le_rfl,
            ← hη_eq ⟨le_rfl, hr₀_lt_R1.le⟩,
            projT_of_mem (p := (δ_full r₀, meanDensityRatio δ_full r₀)) htri.1 htri.2.1 htri.2.2]
        rw [← hV]
        exact (hδ_ode_d r₀).hasDerivWithinAt.congr (fun s hs ↦ hδ_full_ge s hs)
          (hδ_full_ge r₀ le_rfl)
      have hunion := hL.union hR'
      rw [Set.Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · have htri := hδ_full_tri r ⟨hr.1.le, hr.2.le⟩
      have hV : (V (r, δ_ode r, η_ode r)).2.1 =
          qFn aHat bHat (δ_full r, meanDensityRatio δ_full r) *
            (meanDensityRatio δ_full r - δ_full r) / r -
            hFn aHat Cgrav (δ_full r, meanDensityRatio δ_full r) * r := by
        have hR1_le_Rmax : R₁ ≤ Rmax := hR₁_mem.2.trans (by linarith : R_upper ≤ Rmax)
        simp only [V, clampedBallVF, clampIcc_of_mem ⟨hgt.le, hr.2.le.trans hR1_le_Rmax⟩,
          ← hδ_full_ge r hgt.le, ← hη_eq ⟨hgt.le, hr.2.le⟩,
          projT_of_mem (p := (δ_full r, meanDensityRatio δ_full r)) htri.1 htri.2.1 htri.2.2]
      rw [← hV]
      exact (hδ_ode_d r).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs ↦ hδ_full_ge s hs.le)
  -- Free boundary R = sInf {r ∈ [r₀, R₁] | pRad(δ_full r, η_full r) ≤ 0}
  let p_prof : ℝ → ℝ := fun r ↦ pRad (δ_full r) (meanDensityRatio δ_full r)
  have hp_cont : ContinuousOn p_prof (Set.Icc 0 R₁) := fun r hr ↦ by
    have htri := hδ_full_tri r hr
    have hdiff := hpRad_diff (δ_full r, meanDensityRatio δ_full r)
      ⟨zero_lt_one.trans_le htri.1, zero_lt_one.trans_le (htri.1.trans htri.2.1)⟩
    have hc : ContinuousWithinAt
        (Function.uncurry pRad ∘ fun x ↦ (δ_full x, meanDensityRatio δ_full x))
        (Set.Icc 0 R₁) r :=
      ContinuousAt.comp_continuousWithinAt
        (f := fun x ↦ (δ_full x, meanDensityRatio δ_full x)) hdiff.continuousAt
        ((hδ_full_cont.continuousOn.prodMk
          (continuousOn_meanDensityRatio hR₁_pos hδ_full_cont.continuousOn)) r hr)
    exact hc
  let S : Set ℝ := {r ∈ Set.Icc r₀ R₁ | p_prof r ≤ 0}
  have hR₁_S : R₁ ∈ S := by
    refine ⟨⟨hr₀_lt_R1.le, le_rfl⟩, ?_⟩
    have htri := hδ_full_tri R₁ ⟨hR₁_pos.le, le_rfl⟩
    change pRad (δ_full R₁) (meanDensityRatio δ_full R₁) ≤ 0
    rw [hδ_full_ge R₁ hR₁_mem.1, hδ_ode_R1]
    exact hpRad_one _ ⟨htri.1.trans htri.2.1, htri.2.2⟩
  have hS_closed : IsClosed S := by
    have hcont' : ContinuousOn p_prof (Set.Icc r₀ R₁) :=
      hp_cont.mono (Set.Icc_subset_Icc_left hr₀.le)
    exact hcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set R : ℝ := sInf S
  have hR_S : R ∈ S := hS_closed.csInf_mem ⟨R₁, hR₁_S⟩ ⟨r₀, fun r hr ↦ hr.1.1⟩
  have hR_pos_r0 : ∀ r ∈ Set.Icc 0 r₀, 0 < p_prof r := fun r hr ↦ by
    have hη_eq' : meanDensityRatio δ_full r = meanDensityRatio δ_loc r :=
      meanDensityRatio_congr hr.1 (fun s hs ↦ hδ_full_le s ⟨hs.1, hs.2.trans hr.2⟩)
    change 0 < pRad (δ_full r) (meanDensityRatio δ_full r)
    rw [hδ_full_le r hr, hη_eq']
    have hbox := hδ_loc_box r hr
    exact hpRad_box (δ_loc r, meanDensityRatio δ_loc r)
      ⟨⟨hbox.1.1, hbox.1.2.trans (by linarith)⟩, ⟨hbox.2.1, hbox.2.2.trans (by linarith)⟩⟩
  have hr₀_lt_R : r₀ < R := lt_of_le_of_ne hR_S.1.1 fun heq ↦ by
    have h1 := hR_pos_r0 r₀ ⟨hr₀.le, le_rfl⟩; linarith [heq ▸ hR_S.2]
  have hR_pos : 0 < R := lt_trans hr₀ hr₀_lt_R
  have hp_pos_Ico : ∀ r ∈ Set.Ico 0 R, 0 < p_prof r := fun r hr ↦ by
    rcases le_or_gt r r₀ with hle | hgt
    · exact hR_pos_r0 r ⟨hr.1, hle⟩
    · by_contra hle0; push Not at hle0
      have hrS : r ∈ S := ⟨⟨hgt.le, hr.2.le.trans hR_S.1.2⟩, hle0⟩
      exact not_le_of_gt hr.2 (csInf_le ⟨r₀, fun s hs ↦ hs.1.1⟩ hrS)
  have hp_bdry : p_prof R = 0 := by
    refine le_antisymm hR_S.2 ?_
    have htend : Tendsto (fun n : ℕ ↦ p_prof (R - R / (n + 2 : ℝ))) atTop (𝓝 (p_prof R)) := by
      have harg : Tendsto (fun n : ℕ ↦ R - R / (n + 2 : ℝ)) atTop (𝓝[Set.Icc 0 R₁] R) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
        · have h0 : Tendsto (fun n : ℕ ↦ R / (n + 2 : ℝ)) atTop (𝓝 0) := by
            simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
              (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 2)
          simpa using tendsto_const_nhds.sub h0
        · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h1 : R / ((n : ℝ) + 2) ≤ R := div_le_self hR_pos.le (by linarith)
          exact ⟨by linarith, by linarith [hR_S.1.2, div_pos hR_pos hpos]⟩
      exact (hp_cont R ⟨hR_pos.le, hR_S.1.2⟩).tendsto.comp harg
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : R - R / ((n : ℝ) + 2) < R := sub_lt_self R (div_pos hR_pos hpos)
      have hge : 0 ≤ R - R / ((n : ℝ) + 2) := sub_nonneg.mpr (div_le_self hR_pos.le (by linarith))
      exact (hp_pos_Ico _ ⟨hge, hlt⟩).le)
  let d_full : ℝ → ℝ := fun r ↦
    if r = 0 then 0
    else qFn aHat bHat (δ_full r, meanDensityRatio δ_full r) *
        (meanDensityRatio δ_full r - δ_full r) / r -
      hFn aHat Cgrav (δ_full r, meanDensityRatio δ_full r) * r
  have hd_full_within : ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt δ_full (d_full r) (Set.Icc 0 R) r := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp only [d_full, ↓reduceIte]
      have hev : δ_full =ᶠ[nhdsWithin 0 (Set.Icc 0 R)] δ_loc := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hr₀), self_mem_nhdsWithin] with
          s hs0 hsIcc
        exact hδ_full_le s ⟨hsIcc.1, hs0.le⟩
      exact (hδ_loc_0d.mono Set.Icc_subset_Ici_self).congr_of_eventuallyEq hev
        (hδ_full_le 0 ⟨le_rfl, hr₀.le⟩)
    · by_cases hrR : r = R
      · subst hrR
        simp only [d_full, hR_pos.ne', ↓reduceIte]
        have htri := hδ_full_tri R ⟨hR_pos.le, hR_S.1.2⟩
        have hR_le_Rmax : R ≤ Rmax := hR_S.1.2.trans (hR₁_mem.2.trans (by linarith))
        have hV : (V (R, δ_ode R, η_ode R)).2.1 =
            qFn aHat bHat (δ_full R, meanDensityRatio δ_full R) *
                (meanDensityRatio δ_full R - δ_full R) / R -
              hFn aHat Cgrav (δ_full R, meanDensityRatio δ_full R) * R := by
          simp only [V, clampedBallVF, clampIcc_of_mem ⟨hr₀_lt_R.le, hR_le_Rmax⟩,
            ← hδ_full_ge R hr₀_lt_R.le, ← hη_eq ⟨hr₀_lt_R.le, hR_S.1.2⟩,
            projT_of_mem (p := (δ_full R, meanDensityRatio δ_full R)) htri.1 htri.2.1 htri.2.2]
        have hev : δ_full =ᶠ[nhdsWithin R (Set.Icc 0 R)] δ_ode := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_lt_R)] with s hs
          exact hδ_full_ge s hs.le
        rw [← hV]
        exact (hδ_ode_d R).hasDerivWithinAt.congr_of_eventuallyEq hev
          (hδ_full_ge R hr₀_lt_R.le)
      · have hrIoo : r ∈ Set.Ioo 0 R₁ :=
          ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), (lt_of_le_of_ne hr.2 hrR).trans_le hR_S.1.2⟩
        simp only [d_full, hr0, ↓reduceIte]
        exact (hδ_full_d r hrIoo).hasDerivWithinAt
  have hd_full_cont : ContinuousOn d_full (Set.Icc 0 R) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      have hnh : nhdsWithin (0 : ℝ) (Set.Icc 0 R) ≤ nhdsWithin (0 : ℝ) (Set.Icc 0 r₀) := by
        rw [nhdsWithin_le_iff]
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hr₀), self_mem_nhdsWithin] with
          s hs0 hsIcc
        exact ⟨hsIcc.1, hs0.le⟩
      have hev : (fun s ↦ if s = 0 then 0 else
            qFn aHat bHat (δ_loc s, meanDensityRatio δ_loc s) *
                (meanDensityRatio δ_loc s - δ_loc s) / s -
              hFn aHat Cgrav (δ_loc s, meanDensityRatio δ_loc s) * s) =ᶠ[
          nhdsWithin 0 (Set.Icc 0 R)] d_full := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hr₀), self_mem_nhdsWithin] with
          s hs0 hsIcc
        by_cases hs : s = 0
        · simp [d_full, hs]
        · have hηs : meanDensityRatio δ_full s = meanDensityRatio δ_loc s :=
            meanDensityRatio_congr hsIcc.1 fun u hu ↦ hδ_full_le u ⟨hu.1, hu.2.trans hs0.le⟩
          simp [d_full, hs, hδ_full_le s ⟨hsIcc.1, hs0.le⟩, hηs]
      have h0' : ContinuousWithinAt (fun s ↦ if s = 0 then 0 else
            qFn aHat bHat (δ_loc s, meanDensityRatio δ_loc s) *
                (meanDensityRatio δ_loc s - δ_loc s) / s -
              hFn aHat Cgrav (δ_loc s, meanDensityRatio δ_loc s) * s) (Set.Icc 0 R) 0 :=
        hδ_loc_0c.mono_left hnh
      exact h0'.congr_of_eventuallyEq hev.symm (by simp [d_full])
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      let p_full : ℝ → ℝ × ℝ := fun s ↦ (δ_full s, meanDensityRatio δ_full s)
      have hp_cont : ContinuousOn p_full (Set.Icc 0 R) :=
        hδ_full_cont.continuousOn.prodMk
          ((continuousOn_meanDensityRatio hR₁_pos hδ_full_cont.continuousOn).mono
            (Set.Icc_subset_Icc_right hR_S.1.2))
      have hp_mem : ∀ s ∈ Set.Icc 0 R, p_full s ∈ T := fun s hs ↦
        hδ_full_tri s ⟨hs.1, hs.2.trans hR_S.1.2⟩
      have ha_cont : ContinuousOn (fun s ↦ aHat (p_full s).1 (p_full s).2) (Set.Icc 0 R) :=
        (hLa.continuousOn.mono hT_sub).comp hp_cont hp_mem
      have hb_cont : ContinuousOn (fun s ↦ bHat (p_full s).1 (p_full s).2) (Set.Icc 0 R) :=
        (hLb.continuousOn.mono hT_sub).comp hp_cont hp_mem
      have ha_ne : aHat (p_full r).1 (p_full r).2 ≠ 0 :=
        (lt_of_lt_of_le hm_a (ha_T _ (hp_mem r hr)).1).ne'
      have hq_cont : ContinuousWithinAt
          (fun s ↦ qFn aHat bHat (p_full s) * ((p_full s).2 - (p_full s).1) / s -
            hFn aHat Cgrav (p_full s) * s) (Set.Icc 0 R) r := by
        have hq1 : ContinuousWithinAt (fun s ↦ qFn aHat bHat (p_full s)) (Set.Icc 0 R) r := by
          simp_rw [qFn_def]
          exact (hb_cont r hr).div (ha_cont r hr) ha_ne
        have hh1 : ContinuousWithinAt (fun s ↦ hFn aHat Cgrav (p_full s)) (Set.Icc 0 R) r := by
          simp_rw [hFn_def]
          exact ((continuousWithinAt_const.mul (hp_cont.snd r hr)).mul (hp_cont.fst r hr)).div
            (ha_cont r hr) ha_ne
        exact ((hq1.mul ((hp_cont.snd r hr).sub (hp_cont.fst r hr))).div
          continuousWithinAt_id hr0).sub (hh1.mul continuousWithinAt_id)
      have hev : (fun s ↦ qFn aHat bHat (p_full s) * ((p_full s).2 - (p_full s).1) / s -
            hFn aHat Cgrav (p_full s) * s) =ᶠ[nhdsWithin r (Set.Icc 0 R)] d_full := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hrpos)] with s hs
        simp [d_full, p_full, hs.ne']
      exact hq_cont.congr_of_eventuallyEq hev.symm (by simp [d_full, p_full, hr0])
  have hδ_full_c1 : ContDiffOn ℝ 1 δ_full (Set.Icc 0 R) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR_pos)]
    exact ⟨fun r hr ↦ (hd_full_within r hr).differentiableWithinAt,
      hd_full_cont.congr fun r hr ↦
        (hd_full_within r hr).derivWithin (uniqueDiffOn_Icc hR_pos r hr)⟩
  have hball : IsStronglyRegularStaticBall pRad pTan G K (K * δc) R δ_full := by
    refine ⟨⟨hR_pos, hδ_full_c1, fun r hr ↦ by
        linarith [(hδ_full_tri r ⟨hr.1, hr.2.trans hR_S.1.2⟩).1],
      by rw [hδ_full_le 0 ⟨le_rfl, hr₀.le⟩, hδ_loc0],
      fun r hr ↦ ?_, hp_pos_Ico, hp_bdry⟩, fun r hr ↦ ?_⟩
    · have htri := hδ_full_tri r ⟨hr.1.le, hr.2.le.trans hR_S.1.2⟩
      have hd_pos : 0 < δ_full r := by linarith [htri.1]
      have he_pos : 0 < meanDensityRatio δ_full r := by linarith [htri.1, htri.2.1]
      rw [eulerStaticEq_iff_deltaSystem (bHat := bHat) hR_pos hr hδ_full_cont.continuousOn
        (hδ_full_d r ⟨hr.1, hr.2.trans_le hR_S.1.2⟩).differentiableAt
        (hpRad_diff _ ⟨hd_pos, he_pos⟩) (fun heq ↦ by rw [← heq]; exact hptan_diag _ hd_pos)
        (fun hne ↦ (hbHat_eq _ hd_pos _ he_pos hne).symm)]
      rw [haHat_eq _ hd_pos _ he_pos, (hδ_full_d r ⟨hr.1, hr.2.trans_le hR_S.1.2⟩).deriv]
      have ha_pos : 0 < aHat (δ_full r) (meanDensityRatio δ_full r) :=
        haHat_pos _ _ htri.1 htri.2.1 htri.2.2
      simp only [qFn_def, hFn_def, Cgrav]; field_simp [ha_pos.ne', hr.1.ne']
    · have htri := hδ_full_tri r ⟨hr.1, hr.2.trans hR_S.1.2⟩
      rw [haHat_eq _ (by linarith [htri.1]) _ (by linarith [htri.1, htri.2.1])]
      exact haHat_pos _ _ htri.1 htri.2.1 htri.2.2
  -- Step 3: Global uniqueness against any strongly regular ball (R', δ')
  have huniq : ∀ R' δ', IsStronglyRegularStaticBall pRad pTan G K (K * δc) R' δ' →
      R' = R ∧ Set.EqOn δ' δ_full (Set.Icc 0 R) := by
    intro R' δ' h'
    set Rmin := min R R'
    have hRmin : 0 < Rmin := lt_min hR_pos h'.toRegular.radius_pos
    have hRmin_le_R : Rmin ≤ R := min_le_left R R'
    have hRmin_le_R' : Rmin ≤ R' := min_le_right R R'
    have hode_of : ∀ (Rx : ℝ) (δx : ℝ → ℝ),
        IsStronglyRegularStaticBall pRad pTan G K (K * δc) Rx δx →
        ∀ r ∈ Set.Ioo 0 Rx, deriv δx r =
          qFn aHat bHat (δx r, meanDensityRatio δx r) * (meanDensityRatio δx r - δx r) / r -
          hFn aHat Cgrav (δx r, meanDensityRatio δx r) * r := fun Rx δx hx r hr ↦ by
      have hd_pos : 0 < δx r := hx.toRegular.pos r ⟨hr.1.le, hr.2.le⟩
      have he_pos : 0 < meanDensityRatio δx r := by
        have hcomp : IsCompact (Set.Icc 0 r) := isCompact_Icc
        have hc_sub : ContinuousOn δx (Set.Icc 0 r) :=
          hx.toRegular.continuousOn.mono (Set.Icc_subset_Icc_right hr.2.le)
        obtain ⟨s0, hs0, hmin⟩ := hcomp.exists_isMinOn ⟨0, le_rfl, hr.1.le⟩ hc_sub
        obtain ⟨s1, hs1, hmax⟩ := hcomp.exists_isMaxOn ⟨0, le_rfl, hr.1.le⟩ hc_sub
        have hs0_pos : 0 < δx s0 := hx.toRegular.pos s0 ⟨hs0.1, hs0.2.trans hr.2.le⟩
        have hmem := (meanDensityRatio_mem_Icc hx.toRegular.continuousOn ⟨hr.1.le, hr.2.le⟩
          (a := δx s0) (b := δx s1) (fun s hs ↦ ⟨hmin hs, hmax hs⟩)).1
        exact lt_of_lt_of_le hs0_pos hmem
      have heq := (eulerStaticEq_iff_deltaSystem (bHat := bHat) hx.toRegular.radius_pos hr
        hx.toRegular.continuousOn (hx.toRegular.differentiableAt r hr)
        (hpRad_diff _ ⟨hd_pos, he_pos⟩)
        (fun hde ↦ by rw [← hde]; exact hptan_diag _ hd_pos)
        (fun hne ↦ (hbHat_eq _ hd_pos _ he_pos hne).symm)).mp (hx.toRegular.euler_eq r hr)
      have ha_pos : 0 < aHat (δx r) (meanDensityRatio δx r) := by
        rw [← haHat_eq _ hd_pos _ he_pos]
        exact hx.hyperbolic r ⟨hr.1.le, hr.2.le⟩
      rw [haHat_eq _ hd_pos _ he_pos] at heq
      simp only [qFn_def, hFn_def, Cgrav]
      have hne : aHat (δx r) (meanDensityRatio δx r) ≠ 0 := ha_pos.ne'
      have heq' : aHat (δx r) (meanDensityRatio δx r) * deriv δx r * r =
          bHat (δx r) (meanDensityRatio δx r) * (meanDensityRatio δx r - δx r) -
          4 * Real.pi * G / 3 * K ^ 2 * meanDensityRatio δx r * δx r * r ^ 2 := by
        have h := congrArg (· * r) heq
        field_simp [hr.1.ne'] at h
        linarith
      field_simp [hne, hr.1.ne']
      linarith
    have hδ'_0 : δ' 0 = δc := by
      rw [regularStaticBall_delta_zero hK.ne' h'.toRegular, mul_div_cancel_left₀ _ hK.ne']
    have hδf_0 : δ_full 0 = δc := by
      rw [hδ_full_le 0 ⟨le_rfl, hr₀.le⟩, hδ_loc0]
    have hδ'_c : ContinuousOn δ' (Set.Icc 0 Rmin) :=
      h'.toRegular.continuousOn.mono (Set.Icc_subset_Icc_right hRmin_le_R')
    have hδf_c : ContinuousOn δ_full (Set.Icc 0 Rmin) :=
      hδ_full_cont.continuousOn.mono (Set.Icc_subset_Icc_right hRmin_le_R)
    have hδ'_d : ∀ r ∈ Set.Ioo 0 Rmin, DifferentiableAt ℝ δ' r := fun r hr ↦
      h'.toRegular.differentiableAt r ⟨hr.1, hr.2.trans_le hRmin_le_R'⟩
    have hδf_d : ∀ r ∈ Set.Ioo 0 Rmin, DifferentiableAt ℝ δ_full r := fun r hr ↦
      (hδ_full_d r ⟨hr.1, hr.2.trans_le (hRmin_le_R.trans hR_S.1.2)⟩).differentiableAt
    have hode' : ∀ r ∈ Set.Ioo 0 Rmin, deriv δ' r =
        qFn aHat bHat (δ' r, meanDensityRatio δ' r) * (meanDensityRatio δ' r - δ' r) / r -
        hFn aHat Cgrav (δ' r, meanDensityRatio δ' r) * r := fun r hr ↦
      hode_of R' δ' h' r ⟨hr.1, hr.2.trans_le hRmin_le_R'⟩
    have hodef : ∀ r ∈ Set.Ioo 0 Rmin, deriv δ_full r =
        qFn aHat bHat (δ_full r, meanDensityRatio δ_full r) *
          (meanDensityRatio δ_full r - δ_full r) / r -
        hFn aHat Cgrav (δ_full r, meanDensityRatio δ_full r) * r := fun r hr ↦
      hode_of R δ_full hball r ⟨hr.1, hr.2.trans_le hRmin_le_R⟩
    obtain ⟨r₁, hr₁, hr₁_lt, heq_r1⟩ := local_staticBall_unique hCgrav ha hεc (half_pos hm_a)
      hRmin hε_lo hε_hi hbHat_diag hLa hLb (fun p hp ↦ (ha_box p hp).1)
      hδ'_0 hδf_0 hδ'_c hδf_c hδ'_d hδf_d hode' hodef
    -- Extend agreement from [0, r₁] to all of [0, Rmin] via supremum + ODE_solution_unique
    let E : Set ℝ := {t ∈ Set.Icc r₁ Rmin | Set.EqOn δ' δ_full (Set.Icc 0 t)}
    have hr₁_E : r₁ ∈ E := ⟨⟨le_rfl, hr₁_lt.le⟩, heq_r1⟩
    have hE_bdd : BddAbove E := ⟨Rmin, fun _ ht ↦ ht.1.2⟩
    set t_star : ℝ := sSup E
    have hr₁_le_t : r₁ ≤ t_star := le_csSup hE_bdd hr₁_E
    have ht_le_Rmin : t_star ≤ Rmin := csSup_le ⟨r₁, hr₁_E⟩ fun _ ht ↦ ht.1.2
    have ht_pos : 0 < t_star := lt_of_lt_of_le hr₁ hr₁_le_t
    have heq_tstar_lt : ∀ s ∈ Set.Ico 0 t_star, δ' s = δ_full s := fun s hs ↦ by
      obtain ⟨t, htE, hst⟩ := exists_lt_of_lt_csSup ⟨r₁, hr₁_E⟩ hs.2
      exact htE.2 ⟨hs.1, hst.le⟩
    have heq_tstar : Set.EqOn δ' δ_full (Set.Icc 0 t_star) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hseq : Tendsto (fun n : ℕ ↦ t_star - t_star / ((n : ℝ) + 2)) atTop
            (𝓝[Set.Icc 0 Rmin] t_star) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
          · have h0 : Tendsto (fun n : ℕ ↦ t_star / ((n : ℝ) + 2)) atTop (𝓝 0) := by
              simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
                (tendsto_const_div_atTop_nhds_zero_nat t_star).comp (tendsto_add_atTop_nat 2)
            simpa using tendsto_const_nhds.sub h0
          · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have h1 : t_star / ((n : ℝ) + 2) ≤ t_star := div_le_self ht_pos.le (by linarith)
            exact ⟨by linarith, by linarith [div_pos ht_pos hpos]⟩
        have h1 := (hδ'_c t_star ⟨ht_pos.le, ht_le_Rmin⟩).tendsto.comp hseq
        have h2 := (hδf_c t_star ⟨ht_pos.le, ht_le_Rmin⟩).tendsto.comp hseq
        have hcongr : (δ' ∘ fun n : ℕ ↦ t_star - t_star / ((n : ℝ) + 2)) =
            (δ_full ∘ fun n : ℕ ↦ t_star - t_star / ((n : ℝ) + 2)) := by
          ext n
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          exact heq_tstar_lt _ ⟨sub_nonneg.mpr (div_le_self ht_pos.le (by linarith)),
            sub_lt_self t_star (div_pos ht_pos hpos)⟩
        rw [hcongr] at h1
        exact tendsto_nhds_unique h1 h2
      · exact heq_tstar_lt s ⟨hs.1, hlt⟩
    have ht_eq_Rmin : t_star = Rmin := by
      by_contra hne
      have ht_lt : t_star < Rmin := lt_of_le_of_ne ht_le_Rmin hne
      have htri_t := hδ_full_tri t_star ⟨ht_pos.le, ht_le_Rmin.trans (hRmin_le_R.trans hR_S.1.2)⟩
      obtain ⟨t_hi, ht_hi_gt, ht_hi_lt, heq_hi⟩ := ode_extend_eqOn_pos ha ha1 hb hm_a hr₁ hr₁_lt
        hr₁_le_t ht_lt hbHat_diag hLa hLb htri_t
        (ha_T (δ_full t_star, meanDensityRatio δ_full t_star)
          ⟨htri_t.1, htri_t.2.1, htri_t.2.2⟩).1 hδ'_c hδf_c hδ'_d hδf_d hode' hodef
        heq_tstar
      have ht_hi_E : t_hi ∈ E := by
        refine ⟨⟨hr₁_le_t.trans ht_hi_gt.le, ht_hi_lt.le⟩, fun s hs ↦ ?_⟩
        rcases le_total s t_star with hle | hge
        · exact heq_tstar ⟨hs.1, hle⟩
        · exact heq_hi ⟨hge, hs.2⟩
      have hle_sup : t_hi ≤ t_star := le_csSup hE_bdd ht_hi_E
      linarith
    have heq_Rmin : Set.EqOn δ' δ_full (Set.Icc 0 Rmin) := by rwa [ht_eq_Rmin] at heq_tstar
    have hR'_eq_R : R' = R := by
      rcases lt_trichotomy R' R with hlt | heq | hgt
      · exfalso
        have hRm : Rmin = R' := min_eq_right hlt.le
        have heq_on : Set.EqOn δ' δ_full (Set.Icc 0 R') := by rwa [hRm] at heq_Rmin
        have hδ_at : δ' R' = δ_full R' := heq_on ⟨h'.toRegular.radius_pos.le, le_rfl⟩
        have hη_at : meanDensityRatio δ' R' = meanDensityRatio δ_full R' :=
          meanDensityRatio_congr h'.toRegular.radius_pos.le heq_on
        have h0 := h'.toRegular.prad_boundary
        have hpos := hp_pos_Ico R' ⟨h'.toRegular.radius_pos.le, hlt⟩
        rw [hδ_at, hη_at] at h0; exact (ne_of_gt hpos) h0
      · exact heq
      · exfalso
        have hRm : Rmin = R := min_eq_left hgt.le
        have heq_on : Set.EqOn δ' δ_full (Set.Icc 0 R) := by rwa [hRm] at heq_Rmin
        have hδ_at : δ' R = δ_full R := heq_on ⟨hR_pos.le, le_rfl⟩
        have hη_at : meanDensityRatio δ' R = meanDensityRatio δ_full R :=
          meanDensityRatio_congr hR_pos.le heq_on
        have h0 := hp_bdry
        have hpos := h'.toRegular.prad_pos R ⟨hR_pos.le, hgt⟩
        rw [hδ_at, hη_at] at hpos; exact (ne_of_gt hpos) h0
    refine ⟨hR'_eq_R, ?_⟩
    have hRm : Rmin = R := by simp [Rmin, hR'_eq_R]
    rwa [hRm] at heq_Rmin
  refine ⟨⟨R, δ_full, hball, fun r hr ↦ hδ_full_tri r ⟨hr.1, hr.2.trans hR_S.1.2⟩,
    fun r hr ↦ by
      have hlt := delta_lt_meanDensityRatio_lt_zero hr.1
        (hδ_full_cont.continuousOn.mono (Set.Icc_subset_Icc_right (hr.2.trans hR_S.1.2)))
        (hδ_full_anti.mono (Set.Icc_subset_Icc_right (hr.2.trans hR_S.1.2)))
      rwa [hδ_full_le 0 ⟨le_rfl, hr₀.le⟩, hδ_loc0] at hlt⟩,
    fun R₁ R₂ δ₁ δ₂ h₁ h₂ ↦ by
      obtain ⟨rfl, heq1⟩ := huniq R₁ δ₁ h₁
      obtain ⟨rfl, heq2⟩ := huniq R₂ δ₂ h₂
      exact ⟨rfl, heq1.trans heq2.symm⟩⟩

end Papers.arxiv_2104_11131
