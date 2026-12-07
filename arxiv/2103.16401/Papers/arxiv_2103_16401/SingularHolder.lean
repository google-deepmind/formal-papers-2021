module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.WeierstrassHolder

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Recursive Singular-Integral $1/2$-Hölder Construction

This module carries out the single-interval chord-rescaling step (`\eqref{exeq3}`–`\eqref{exeq7}`)
and the multi-scale recursive construction (`\eqref{exeq9}`–`\eqref{exeq18}`) in Example 7.2
(`\label{ex4}`) of Pertti Mattila's *Parabolic rectifiability, tangent planes and tangent
measures* (`arXiv:2103.16401v4`), producing a full-measure Borel subset $A \subseteq [0, 1]$ and
a continuous function $f : [0, 1] \to \mathbb{R}$ that is $L_k$-Hölder ($1/2$) on each level-$k$
interval $I_{k, j}$ while having almost-everywhere divergent Calderón singular integral
$\int_A \frac{|f(s) - f(t)|^2}{|s - t|^2}\,ds = \infty$.

## Main declarations

* `singularHolderScale`, `singularHolderIntervals`, `singularHolderSet`,
  `measurableSet_singularHolderSet`, `volume_Icc_diff_singularHolderSet`,
  `volume_singularHolderSet`: scale sequence $L_k = 1 / \sqrt{k + 2}$, nested interval families
  $I_{k, j}$, and full-measure Borel set $A \subseteq [0, 1]$ with $\mathcal{L}^1(A) = 1$.
* `singularHolderFun`, `continuousOn_singularHolderFun_Icc`, `measurable_singularHolderFun`,
  `abs_singularHolderFun_sub_le_on_interval`: limit function $f$ satisfying
  $|f(x) - f(y)| \le L_k \sqrt{|x - y|}$ on every $I_{k, j}$ (`\eqref{exeq15}`).
* `ae_lintegral_singularHolderFun_div_sq_eq_top`: for almost every $t \in A$, the Calderón
  singular integral over $A$ diverges (`\eqref{exeq18}`).

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 7 `\label{example}`,
  Example 7.2 `\label{ex4}`, lines 958–1063, `\eqref{exeq3}`–`\eqref{exeq18}`):
  `singularHolderScale`, `singularHolderIntervals`, `singularHolderSet`, `singularHolderFun`,
  `abs_singularHolderFun_sub_le_on_interval`, `ae_lintegral_singularHolderFun_div_sq_eq_top`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

section SingularIntegralHolder

/-- Scale sequence $L_k = 1 / \sqrt{k + 2}$ for the recursive singular-integral construction. -/
noncomputable def singularHolderScale (k : ℕ) : ℝ := 1 / √((k : ℝ) + 2)

/-- Definitional formula for `singularHolderScale`. -/
theorem singularHolderScale_def (k : ℕ) : singularHolderScale k = 1 / √((k : ℝ) + 2) := by rfl

/-- Strict positivity of `singularHolderScale`. -/
theorem singularHolderScale_pos (k : ℕ) : 0 < singularHolderScale k := by
  rw [singularHolderScale_def]; positivity

private lemma singularHolderScale_le_one (k : ℕ) : singularHolderScale k ≤ 1 := by
  rw [singularHolderScale_def, div_le_one (by positivity)]
  exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma singularHolderScale_strictAnti : StrictAnti singularHolderScale :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [singularHolderScale_def, singularHolderScale_def]
    exact one_div_lt_one_div_of_lt (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) (by push_cast; linarith))

/-- `singularHolderScale` converges to $0$ as $k \to \infty$. -/
theorem tendsto_singularHolderScale_atTop :
    Tendsto singularHolderScale atTop (𝓝 0) := by
  have heq : singularHolderScale = fun k : ℕ ↦ (((k : ℝ) + 2) ^ (1 / 2 : ℝ))⁻¹ := by
    ext k; rw [singularHolderScale_def, Real.sqrt_eq_rpow, one_div]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))

private lemma not_summable_singularHolderScale_sq :
    ¬ Summable (fun k : ℕ ↦ (singularHolderScale k) ^ 2) := fun hsum ↦ by
  have heq : (fun k : ℕ ↦ (singularHolderScale k) ^ 2) = fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ) := by
    ext k
    rw [singularHolderScale_def, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    push_cast; rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp (heq ▸ hsum))

private noncomputable def singularSubdivCount : ℕ :=
  ⌊(256 / weierstrassHolderConst ^ 2 : ℝ)⌋₊ + 4

private lemma singularSubdivCount_pos : 0 < singularSubdivCount := by
  dsimp [singularSubdivCount]; omega

private lemma inv_singularSubdivCount_le_ratio :
    1 / (singularSubdivCount : ℝ) ≤ min (1 / 4 : ℝ) ((weierstrassHolderConst / 16) ^ 2) := by
  refine le_min ?_ ?_
  · exact one_div_le_one_div_of_le (by norm_num)
      (by dsimp [singularSubdivCount]; push_cast; linarith)
  · have hc := weierstrassHolderConst_pos
    have h256 : 256 / weierstrassHolderConst ^ 2 ≤ (singularSubdivCount : ℝ) := by
      have h1 := Nat.lt_floor_add_one (256 / weierstrassHolderConst ^ 2)
      dsimp [singularSubdivCount]; push_cast; linarith
    rw [show (weierstrassHolderConst / 16) ^ 2 = 1 / (256 / weierstrassHolderConst ^ 2) by
      field_simp [hc.ne']; ring]
    exact one_div_le_one_div_of_le (by positivity) h256

private lemma inv_sqrt_singularSubdivCount_le :
    1 / √(singularSubdivCount : ℝ) ≤ weierstrassHolderConst / 16 := by
  have hc := weierstrassHolderConst_pos
  have hle := (inv_singularSubdivCount_le_ratio).trans (min_le_right _ _)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / √(singularSubdivCount : ℝ)),
    ← Real.sqrt_sq (by positivity : 0 ≤ weierstrassHolderConst / 16),
    div_pow, one_pow, Real.sq_sqrt (by exact_mod_cast singularSubdivCount_pos.le)]
  exact Real.sqrt_le_sqrt hle

private noncomputable def refineSubIntervals (a b : ℝ) (N : ℕ) (hN : 0 < N) (j : ℕ) : ℝ × ℝ :=
  let mw := (finProdListEquivNat N hN).symm j
  chordChosen (a + (mw.1.1 : ℝ) * ((b - a) / (N : ℝ)))
    (a + ((mw.1.1 : ℝ) + 1) * ((b - a) / (N : ℝ))) mw.2

private noncomputable def refineFunOnIntervals (iv : ℕ → ℝ × ℝ) (L L' : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ℝ := by
  classical
  exact if ht : ∃ j : ℕ, (iv j).1 < (iv j).2 ∧ t ∈ Ioo (iv j).1 (iv j).2 then
    (L' / L) * (f t - f (iv ht.choose).1) + f (iv ht.choose).1
  else f t

private lemma refineFunOnIntervals_pos {iv : ℕ → ℝ × ℝ} {L L' : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hex : ∃ j : ℕ, (iv j).1 < (iv j).2 ∧ t ∈ Ioo (iv j).1 (iv j).2) :
    refineFunOnIntervals iv L L' f t =
      (L' / L) * (f t - f (iv hex.choose).1) + f (iv hex.choose).1 := by
  classical
  dsimp [refineFunOnIntervals]
  exact dite_eq_left_of_eq_true (eq_true hex)

private lemma refineFunOnIntervals_neg {iv : ℕ → ℝ × ℝ} {L L' : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hneg : ¬ ∃ j : ℕ, (iv j).1 < (iv j).2 ∧ t ∈ Ioo (iv j).1 (iv j).2) :
    refineFunOnIntervals iv L L' f t = f t := by
  classical
  dsimp [refineFunOnIntervals]
  exact dite_eq_right_of_eq_false (eq_false hneg)

/-- Hölder preservation under chord-rescaling on any non-overlapping family `iv`: if `g` rescales
`f` by `L' / L` (`0 < L' < L`) on each `iv j` where `f (iv j).1 = f (iv j).2`, then any `M`-Hölder
bound on `f` over an interval `[u, v]` transfers to `g`. -/
private lemma holder_preserved_of_chord_rescaling {iv : ℕ → ℝ × ℝ} {L L' M u v : ℝ} {f g : ℝ → ℝ}
    (hL' : 0 < L') (hLL' : L' < L) (hM : 0 ≤ M)
    (hord : ∀ i j, i ≠ j → (iv i).2 ≤ (iv j).1 ∨ (iv j).2 ≤ (iv i).1)
    (hend : ∀ j, f (iv j).1 = f (iv j).2)
    (hgon : ∀ j, ∀ t ∈ Icc (iv j).1 (iv j).2, g t = (L' / L) * (f t - f (iv j).1) + f (iv j).1)
    (hgoff : ∀ x, (∀ j, x ∉ Ioo (iv j).1 (iv j).2) → g x = f x)
    (hfM : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |f x - f y| ≤ M * √|x - y|) :
    ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |g x - g y| ≤ M * √|x - y| := by
  have hL_pos : 0 < L := hL'.trans hLL'
  have hcoef0 : 0 ≤ 1 - L' / L := sub_nonneg.mpr ((div_le_one hL_pos).mpr hLL'.le)
  have hconv : ∀ {x y w₁ w₂ : ℝ}, x ∈ Icc u v → y ∈ Icc u v → w₁ ∈ Icc u v → w₂ ∈ Icc u v →
      x ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ y →
      |(L' / L) * (f x - f y) + (1 - L' / L) * (f w₁ - f w₂)| ≤ M * √(y - x) := by
    intro x y w₁ w₂ hx hy hw₁ hw₂ hxw₁ hw₁w₂ hw₂y
    have hf1 : |f x - f y| ≤ M * √(y - x) := by
      have h := hfM x hx y hy
      rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (hxw₁.trans (hw₁w₂.trans hw₂y)))] at h
    have hf2 : |f w₁ - f w₂| ≤ M * √(y - x) := by
      refine (hfM w₁ hw₁ w₂ hw₂).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hM)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hw₁w₂)]; linarith
    calc |(L' / L) * (f x - f y) + (1 - L' / L) * (f w₁ - f w₂)|
        ≤ (L' / L) * |f x - f y| + (1 - L' / L) * |f w₁ - f w₂| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (div_pos hL' hL_pos), abs_of_nonneg hcoef0]
      _ ≤ (L' / L) * (M * √(y - x)) + (1 - L' / L) * (M * √(y - x)) :=
          add_le_add (mul_le_mul_of_nonneg_left hf1 (by positivity))
            (mul_le_mul_of_nonneg_left hf2 hcoef0)
      _ = M * √(y - x) := by field_simp [hL_pos.ne']; ring
  have hpair : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y → |g x - g y| ≤ M * √(y - x) := by
    intro x hx y hy hxy
    by_cases hxi_ex : ∃ i, x ∈ Ioo (iv i).1 (iv i).2
    · obtain ⟨i, hxi⟩ := hxi_ex
      have hbi_mem : y ∉ Ioo (iv i).1 (iv i).2 → (iv i).2 ∈ Icc u v := fun hynot ↦ by
        have hbi_le_y : (iv i).2 ≤ y := le_of_not_gt fun hlt ↦ hynot ⟨hxi.1.trans_le hxy, hlt⟩
        exact ⟨hx.1.trans hxi.2.le, hbi_le_y.trans hy.2⟩
      by_cases hyj_ex : ∃ j, y ∈ Ioo (iv j).1 (iv j).2
      · obtain ⟨j, hyj⟩ := hyj_ex
        rcases eq_or_ne i j with rfl | hij
        · rw [hgon i x ⟨hxi.1.le, hxi.2.le⟩, hgon i y ⟨hyj.1.le, hyj.2.le⟩]
          simpa [show ((L' / L) * (f x - f (iv i).1) + f (iv i).1) -
            ((L' / L) * (f y - f (iv i).1) + f (iv i).1) =
            (L' / L) * (f x - f y) + (1 - L' / L) * (f x - f x) by ring] using
            hconv hx hy hx hx le_rfl le_rfl hxy
        · have hord_ij : (iv i).2 ≤ (iv j).1 :=
            (hord i j hij).resolve_right (by linarith [hxi.1, hyj.2])
          have hynot_i : y ∉ Ioo (iv i).1 (iv i).2 := fun hyi ↦ by linarith [hyi.2, hyj.1]
          have haj_mem : (iv j).1 ∈ Icc u v := ⟨hx.1.trans (hxi.2.le.trans hord_ij),
            hyj.1.le.trans hy.2⟩
          rw [hgon i x ⟨hxi.1.le, hxi.2.le⟩, hgon j y ⟨hyj.1.le, hyj.2.le⟩, hend i,
            show ((L' / L) * (f x - f (iv i).2) + f (iv i).2) -
              ((L' / L) * (f y - f (iv j).1) + f (iv j).1) =
              (L' / L) * (f x - f y) + (1 - L' / L) * (f (iv i).2 - f (iv j).1) by ring]
          exact hconv hx hy (hbi_mem hynot_i) haj_mem hxi.2.le hord_ij hyj.1.le
      · push Not at hyj_ex
        have hbi_le_y : (iv i).2 ≤ y := le_of_not_gt fun hlt ↦ hyj_ex i ⟨hxi.1.trans_le hxy, hlt⟩
        rw [hgon i x ⟨hxi.1.le, hxi.2.le⟩, hgoff y hyj_ex, hend i,
          show ((L' / L) * (f x - f (iv i).2) + f (iv i).2) - f y =
            (L' / L) * (f x - f y) + (1 - L' / L) * (f (iv i).2 - f y) by ring]
        exact hconv hx hy (hbi_mem (hyj_ex i)) hy hxi.2.le hbi_le_y le_rfl
    · push Not at hxi_ex
      by_cases hyj_ex : ∃ j, y ∈ Ioo (iv j).1 (iv j).2
      · obtain ⟨j, hyj⟩ := hyj_ex
        have hx_le_aj : x ≤ (iv j).1 := le_of_not_gt fun hlt ↦ hxi_ex j ⟨hlt, hxy.trans_lt hyj.2⟩
        have haj_mem : (iv j).1 ∈ Icc u v := ⟨hx.1.trans hx_le_aj, hyj.1.le.trans hy.2⟩
        rw [hgoff x hxi_ex, hgon j y ⟨hyj.1.le, hyj.2.le⟩,
          show f x - ((L' / L) * (f y - f (iv j).1) + f (iv j).1) =
            (L' / L) * (f x - f y) + (1 - L' / L) * (f x - f (iv j).1) by ring]
        exact hconv hx hy hx haj_mem le_rfl hx_le_aj hyj.1.le
      · push Not at hyj_ex
        rw [hgoff x hxi_ex, hgoff y hyj_ex]
        have h := hfM x hx y hy
        rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hpair x hx y hy hxy
  · rw [abs_sub_comm (g x) (g y), abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hpair y hy x hx hyx

private lemma refineSingleInterval_spec {a b L L' α : ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hab : a ≤ b) (hlen : b - a ≤ 1) (hL' : 0 < L') (hLL' : L' < L) (hN : 0 < N)
    (hf_aff : ∀ t ∈ Icc a b, f t = L * weierstrassHolderFun t + α)
    (hf_hold : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * √|x - y|) :
    let iv := refineSubIntervals a b N hN
    let g := refineFunOnIntervals iv L L' f
    (∀ j, a ≤ (iv j).1 ∧ (iv j).1 ≤ (iv j).2 ∧ (iv j).2 ≤ b) ∧
    (∀ j, (iv j).2 - (iv j).1 ≤ (b - a) / (N : ℝ)) ∧
    (∀ i j, i ≠ j → (iv i).2 ≤ (iv j).1 ∨ (iv j).2 ≤ (iv i).1) ∧
    volume (Icc a b \ ⋃ j : ℕ, Icc (iv j).1 (iv j).2) = 0 ∧
    (∀ j, ∀ t ∈ Icc (iv j).1 (iv j).2, g t = (L' / L) * (f t - f (iv j).1) + f (iv j).1) ∧
    (∀ j, ∃ α' : ℝ, ∀ t ∈ Icc (iv j).1 (iv j).2, g t = L' * weierstrassHolderFun t + α') ∧
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * √|x - y|) ∧
    (∀ x ∈ Icc a b, |g x - f x| ≤ L * √((b - a) / (N : ℝ))) := by
  classical
  have hL_pos : 0 < L := hL'.trans hLL'
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let d := (b - a) / (N : ℝ)
  have hd_nn : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
  have hd_le1 : d ≤ 1 := (div_le_self (sub_nonneg.mpr hab) (by exact_mod_cast hN)).trans hlen
  let subA : Fin N → ℝ := fun m ↦ a + (m.1 : ℝ) * d
  let subB : Fin N → ℝ := fun m ↦ a + ((m.1 : ℝ) + 1) * d
  have hsub_in : ∀ m : Fin N, a ≤ subA m ∧ subA m ≤ subB m ∧ subB m ≤ b ∧ subB m - subA m = d := by
    intro m
    have hm1 : (m.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast m.2
    have hadd_nn : 0 ≤ (m.1 : ℝ) * d := by positivity
    refine ⟨by dsimp [subA]; linarith, by dsimp [subA, subB]; linarith, ?_,
      by dsimp [subA, subB]; ring⟩
    dsimp [subB]
    linarith [mul_le_mul_of_nonneg_right hm1 hd_nn, mul_div_cancel₀ (b - a) hN_pos.ne']
  let iv := refineSubIntervals a b N hN
  let g := refineFunOnIntervals iv L L' f
  have hiv_eq : ∀ j, iv j = chordChosen (subA ((finProdListEquivNat N hN).symm j).1)
      (subB ((finProdListEquivNat N hN).symm j).1)
      ((finProdListEquivNat N hN).symm j).2 := fun _ ↦ rfl
  have hiv_in_sub : ∀ j,
      let m := ((finProdListEquivNat N hN).symm j).1
      subA m ≤ (iv j).1 ∧ (iv j).1 ≤ (iv j).2 ∧ (iv j).2 ≤ subB m ∧
        weierstrassHolderFun (iv j).1 = weierstrassHolderFun (iv j).2 := fun j ↦ by
    obtain ⟨_, h2, _, h4⟩ := hsub_in ((finProdListEquivNat N hN).symm j).1
    exact chordChosen_spec h2 (h4.trans_le hd_le1) ((finProdListEquivNat N hN).symm j).2
  have hiv_bounds : ∀ j, a ≤ (iv j).1 ∧ (iv j).1 ≤ (iv j).2 ∧ (iv j).2 ≤ b := fun j ↦ by
    obtain ⟨hs1, hs2, hs3, _⟩ := hiv_in_sub j
    obtain ⟨ha1, _, hb1, _⟩ := hsub_in ((finProdListEquivNat N hN).symm j).1
    exact ⟨ha1.trans hs1, hs2, hs3.trans hb1⟩
  have hiv_len : ∀ j, (iv j).2 - (iv j).1 ≤ d := fun j ↦ by
    obtain ⟨hs1, _, hs3, _⟩ := hiv_in_sub j
    linarith [(hsub_in ((finProdListEquivNat N hN).symm j).1).2.2.2]
  have hiv_ord : ∀ i j, i ≠ j → (iv i).2 ≤ (iv j).1 ∨ (iv j).2 ≤ (iv i).1 := fun i j hij ↦ by
    have hne_mw : (finProdListEquivNat N hN).symm i ≠ (finProdListEquivNat N hN).symm j :=
      fun heq ↦ hij ((finProdListEquivNat N hN).symm.injective heq)
    set mwi := (finProdListEquivNat N hN).symm i
    set mwj := (finProdListEquivNat N hN).symm j
    by_cases hm : mwi.1 = mwj.1
    · obtain ⟨_, h2, _, h4⟩ := hsub_in mwi.1
      rw [hiv_eq i, hiv_eq j, ← hm]
      exact chordChosen_order h2 (h4.trans_le hd_le1) mwi.2 mwj.2 fun hw ↦ hne_mw (Prod.ext hm hw)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
      · left
        have hcast : (mwi.1.1 : ℝ) + 1 ≤ (mwj.1.1 : ℝ) := by exact_mod_cast hlt
        exact (hiv_in_sub i).2.2.1.trans
          ((by dsimp [subA, subB]; nlinarith : subB mwi.1 ≤ subA mwj.1).trans (hiv_in_sub j).1)
      · right
        have hcast : (mwj.1.1 : ℝ) + 1 ≤ (mwi.1.1 : ℝ) := by exact_mod_cast hgt
        exact (hiv_in_sub j).2.2.1.trans
          ((by dsimp [subA, subB]; nlinarith : subB mwj.1 ≤ subA mwi.1).trans (hiv_in_sub i).1)
  have hf_eq_end : ∀ j, f (iv j).1 = f (iv j).2 := fun j ↦ by
    obtain ⟨hb1, hb2, hb3⟩ := hiv_bounds j
    rw [hf_aff _ ⟨hb1, hb2.trans hb3⟩, hf_aff _ ⟨hb1.trans hb2, hb3⟩, (hiv_in_sub j).2.2.2]
  have hg_off : ∀ x, (∀ j, x ∉ Ioo (iv j).1 (iv j).2) → g x = f x := fun x hx ↦
    refineFunOnIntervals_neg fun ⟨j, _, hxj⟩ ↦ hx j hxj
  have hg_on_iv : ∀ j, ∀ t ∈ Icc (iv j).1 (iv j).2,
      g t = (L' / L) * (f t - f (iv j).1) + f (iv j).1 := fun j t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with heq1 | hlt1
    · rw [← heq1, hg_off (iv j).1 fun k hmem ↦ ?_]; · ring
      rcases eq_or_ne k j with rfl | hkj
      · exact lt_irrefl _ hmem.1
      · rcases hiv_ord k j hkj with h1 | h2 <;> linarith [hmem.1, hmem.2, (hiv_bounds j).2.1]
    · rcases eq_or_lt_of_le ht.2 with heq2 | hlt2
      · rw [heq2, hg_off (iv j).2 fun k hmem ↦ ?_, hf_eq_end j]; · ring
        rcases eq_or_ne k j with rfl | hkj
        · exact lt_irrefl _ hmem.2
        · rcases hiv_ord k j hkj with h1 | h2 <;> linarith [hmem.1, hmem.2, (hiv_bounds j).2.1]
      · have hex : ∃ k : ℕ, (iv k).1 < (iv k).2 ∧ t ∈ Ioo (iv k).1 (iv k).2 :=
          ⟨j, hlt1.trans hlt2, hlt1, hlt2⟩
        rw [show g t = _ from refineFunOnIntervals_pos hex]
        have hkj : hex.choose = j := by
          by_contra hne
          rcases hiv_ord hex.choose j hne with h1 | h2 <;>
            linarith [hex.choose_spec.2.1, hex.choose_spec.2.2]
        rw [hkj]
  have hg_aff : ∀ j, ∃ α' : ℝ, ∀ t ∈ Icc (iv j).1 (iv j).2,
      g t = L' * weierstrassHolderFun t + α' := fun j ↦
    ⟨(1 - L' / L) * f (iv j).1 + (L' / L) * α, fun t ht ↦ by
      obtain ⟨hb1, _, hb3⟩ := hiv_bounds j
      rw [hg_on_iv j t ht, hf_aff t ⟨hb1.trans ht.1, ht.2.trans hb3⟩]
      field_simp [hL_pos.ne']; ring⟩
  have hvol_zero : volume (Icc a b \ ⋃ j : ℕ, Icc (iv j).1 (iv j).2) = 0 := by
    have hcov_ab : Icc a b ⊆ ⋃ m : Fin N, Icc (subA m) (subB m) := fun x hx ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt_ab
      · have hx_eq : x = a := le_antisymm hx.2 hx.1
        subst hx_eq; refine mem_iUnion.mpr ⟨⟨0, hN⟩, ?_⟩
        dsimp [subA, subB, d]; simp
      · have hd_pos : 0 < d := div_pos (sub_pos.mpr hlt_ab) hN_pos
        let idx_nat := min (N - 1) ⌊(x - a) / d⌋₊
        refine mem_iUnion.mpr ⟨⟨idx_nat,
          Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩, ?_⟩
        rcases le_or_gt (N - 1) ⌊(x - a) / d⌋₊ with htop | hmid
        · have hlo := (le_div_iff₀ hd_pos).mp ((Nat.cast_le.mpr htop).trans
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hd_pos.le)))
          have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
          dsimp [subA, subB]; rw [show idx_nat = N - 1 from min_eq_left htop]
          exact ⟨by linarith, by rw [hN1, mul_div_cancel₀ (b - a) hN_pos.ne']; linarith [hx.2]⟩
        · have hlo := (le_div_iff₀ hd_pos).mp
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hd_pos.le))
          have hhi := (div_lt_iff₀ hd_pos).mp (Nat.lt_floor_add_one ((x - a) / d))
          dsimp [subA, subB]; rw [show idx_nat = ⌊(x - a) / d⌋₊ from min_eq_right hmid.le]
          exact ⟨by linarith, by linarith⟩
    have hdiff_sub : Icc a b \ (⋃ j : ℕ, Icc (iv j).1 (iv j).2) ⊆
        ⋃ m : Fin N, (Icc (subA m) (subB m) \
          ⋃ w : List Bool, Icc (chordChosen (subA m) (subB m) w).1
            (chordChosen (subA m) (subB m) w).2) := fun x ⟨hx_ab, hx_not⟩ ↦ by
      obtain ⟨m, hxm⟩ := mem_iUnion.mp (hcov_ab hx_ab)
      refine mem_iUnion.mpr ⟨m, hxm, fun hmem ↦ hx_not ?_⟩
      obtain ⟨w, hxw⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨finProdListEquivNat N hN (m, w),
        by simpa [hiv_eq, Equiv.symm_apply_apply] using hxw⟩
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun m ↦ ?_)
    obtain ⟨_, h2, _, h4⟩ := hsub_in m
    exact volume_Icc_diff_chordChosen_eq_zero h2 (h4.trans_le hd_le1)
  have hg_hold : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * √|x - y| :=
    holder_preserved_of_chord_rescaling hL' hLL' hL_pos.le hiv_ord hf_eq_end hg_on_iv hg_off
      hf_hold
  have hcoef0 : 0 ≤ 1 - L' / L := sub_nonneg.mpr ((div_le_one hL_pos).mpr hLL'.le)
  have hg_close : ∀ x ∈ Icc a b, |g x - f x| ≤ L * √d := fun x hx ↦ by
    by_cases hex : ∃ j : ℕ, x ∈ Ioo (iv j).1 (iv j).2
    · obtain ⟨j, hxj⟩ := hex
      rw [hg_on_iv j x ⟨hxj.1.le, hxj.2.le⟩, show (L' / L) * (f x - f (iv j).1) + f (iv j).1 - f x =
        -(1 - L' / L) * (f x - f (iv j).1) by ring, abs_mul, abs_neg, abs_of_nonneg hcoef0]
      obtain ⟨hb1, hb2, hb3⟩ := hiv_bounds j
      have hcoef1 : 1 - L' / L ≤ 1 := by linarith [div_pos hL' hL_pos]
      calc (1 - L' / L) * |f x - f (iv j).1|
          ≤ 1 * (L * √|x - (iv j).1|) :=
            mul_le_mul hcoef1 (hf_hold x hx (iv j).1 ⟨hb1, hb2.trans hb3⟩)
              (abs_nonneg _) zero_le_one
        _ = L * √|x - (iv j).1| := one_mul _
        _ ≤ L * √d := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (by rw [abs_of_pos (sub_pos.mpr hxj.1)]; linarith [hxj.2, hiv_len j])) hL_pos.le
    · push Not at hex; rw [hg_off x hex, sub_self, abs_zero]; positivity
  exact ⟨hiv_bounds, hiv_len, hiv_ord, hvol_zero, hg_on_iv, hg_aff, hg_hold, hg_close⟩

private noncomputable def refineLevelIntervals (iv : ℕ → ℝ × ℝ) (N : ℕ) (hN : 0 < N) (j : ℕ) :
    ℝ × ℝ :=
  let pq := Nat.pairEquiv.symm j
  refineSubIntervals (iv pq.1).1 (iv pq.1).2 N hN pq.2

private noncomputable def singularHolderLevel : ℕ → (ℕ → ℝ × ℝ) × (ℝ → ℝ)
  | 0 =>
    let iv := refineSubIntervals 0 1 singularSubdivCount singularSubdivCount_pos
    (iv, refineFunOnIntervals iv 1 (singularHolderScale 0) weierstrassHolderFun)
  | k + 1 =>
    let prev := singularHolderLevel k
    let iv' := refineLevelIntervals prev.1 singularSubdivCount singularSubdivCount_pos
    (iv', refineFunOnIntervals iv' (singularHolderScale k) (singularHolderScale (k + 1)) prev.2)

/-- Closed intervals $I_{k, j} \subseteq [0, 1]$ at recursion level $k$ for the singular-integral
construction. -/
noncomputable def singularHolderIntervals (k j : ℕ) : Set ℝ :=
  Icc ((singularHolderLevel k).1 j).1 ((singularHolderLevel k).1 j).2

/-- Closedness of each `singularHolderIntervals k j`. -/
theorem isClosed_singularHolderIntervals (k j : ℕ) :
    IsClosed (singularHolderIntervals k j) := isClosed_Icc

/-- Full-measure intersection $A = \bigcap_{k=0}^\infty \bigcup_{j=0}^\infty I_{k, j} \subseteq
[0, 1]$ on which the recursive singular-integral function is constructed. -/
noncomputable def singularHolderSet : Set ℝ :=
  Icc 0 1 ∩ ⋂ k : ℕ, ⋃ j : ℕ, singularHolderIntervals k j

/-- Borel measurability of `singularHolderSet`. -/
theorem measurableSet_singularHolderSet : MeasurableSet singularHolderSet :=
  measurableSet_Icc.inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun j ↦
      (isClosed_singularHolderIntervals k j).measurableSet)

/-- Inclusion `singularHolderSet ⊆ Icc 0 1`. -/
theorem singularHolderSet_subset_Icc : singularHolderSet ⊆ Icc 0 1 := inter_subset_left

/-- Covering `singularHolderSet ⊆ ⋃ j, singularHolderIntervals k j` at every level `k`. -/
theorem singularHolderSet_subset_iUnion_singularHolderIntervals (k : ℕ) :
    singularHolderSet ⊆ ⋃ j : ℕ, singularHolderIntervals k j :=
  inter_subset_right.trans (iInter_subset _ k)

private lemma singularHolderLevel_spec :
    ∀ k : ℕ,
      let iv := (singularHolderLevel k).1
      let fk := (singularHolderLevel k).2
      (∀ j, 0 ≤ (iv j).1 ∧ (iv j).1 ≤ (iv j).2 ∧ (iv j).2 ≤ 1) ∧
      (∀ j, (iv j).2 - (iv j).1 ≤ (1 / 4 : ℝ) ^ (k + 1)) ∧
      (∀ i j, i ≠ j → (iv i).2 ≤ (iv j).1 ∨ (iv j).2 ≤ (iv i).1) ∧
      volume (Icc 0 1 \ ⋃ j : ℕ, Icc (iv j).1 (iv j).2) = 0 ∧
      (∀ j, ∃ α : ℝ, ∀ t ∈ Icc (iv j).1 (iv j).2,
        fk t = singularHolderScale k * weierstrassHolderFun t + α) ∧
      (∀ l ≤ k, ∀ m, ∃ r,
        ((singularHolderLevel l).1 r).1 ≤ (iv m).1 ∧
        (iv m).2 ≤ ((singularHolderLevel l).1 r).2 ∧
        (iv m).2 - (iv m).1 ≤
          (((singularHolderLevel l).1 r).2 - ((singularHolderLevel l).1 r).1) *
            (1 / 4 : ℝ) ^ (k - l)) ∧
      (∀ l ≤ k, ∀ j, ∀ x ∈ Icc ((singularHolderLevel l).1 j).1 ((singularHolderLevel l).1 j).2,
        ∀ y ∈ Icc ((singularHolderLevel l).1 j).1 ((singularHolderLevel l).1 j).2,
          |fk x - fk y| ≤ singularHolderScale l * √|x - y|) ∧
      (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |fk x - fk y| ≤ √|x - y|) ∧
      (k ≠ 0 → ∀ x ∈ Icc 0 1,
        |fk x - (singularHolderLevel (k - 1)).2 x| ≤
          (weierstrassHolderConst / 16) * singularHolderScale (k - 1) * (1 / 2 : ℝ) ^ k) ∧
      (k ≠ 0 → ∀ l ≤ k - 1, ∀ r,
        ∀ x ∈ Icc ((singularHolderLevel l).1 r).1 ((singularHolderLevel l).1 r).2,
          |fk x - (singularHolderLevel (k - 1)).2 x| ≤
            (weierstrassHolderConst / 16) * singularHolderScale (k - 1) *
              (1 / 2 : ℝ) ^ (k - 1 - l) *
              √(((singularHolderLevel l).1 r).2 - ((singularHolderLevel l).1 r).1))
  | 0 => by
    have hL0_lt1 : singularHolderScale 0 < 1 := by
      rw [singularHolderScale_def, Nat.cast_zero, zero_add]
      exact (div_lt_one (by positivity)).mpr
        (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two)
    obtain ⟨hbnd, hlen, hord, hvol, _, hgaff, hghold, _⟩ :=
      refineSingleInterval_spec (a := 0) (b := 1) (L := 1) (L' := singularHolderScale 0)
        (α := 0) (f := weierstrassHolderFun) (N := singularSubdivCount) (by norm_num)
        (by norm_num) (singularHolderScale_pos 0) hL0_lt1 singularSubdivCount_pos
        (fun t _ ↦ by ring) (fun x _ y _ ↦ by simpa using abs_weierstrassHolderFun_sub_le_sqrt x y)
    dsimp [singularHolderLevel]
    refine ⟨hbnd, fun j ↦ (hlen j).trans ?_, hord, hvol, hgaff,
      fun l hl m ↦ ?_, fun l hl j x hx y hy ↦ ?_,
      fun x hx y hy ↦ by simpa only [one_mul] using hghold x hx y hy,
      fun h0 ↦ absurd rfl h0, fun h0 ↦ absurd rfl h0⟩
    · rw [sub_zero, pow_one]
      exact inv_singularSubdivCount_le_ratio.trans (min_le_left _ _)
    · have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hl0; dsimp [singularHolderLevel]
      exact ⟨m, le_rfl, le_rfl, by simp⟩
    · have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hl0
      obtain ⟨α, hα⟩ := hgaff j
      dsimp [singularHolderLevel] at hx hy
      rw [hα x hx, hα y hy, show (singularHolderScale 0 * weierstrassHolderFun x + α) -
        (singularHolderScale 0 * weierstrassHolderFun y + α) =
        singularHolderScale 0 * (weierstrassHolderFun x - weierstrassHolderFun y) by ring,
        abs_mul, abs_of_pos (singularHolderScale_pos 0)]
      exact mul_le_mul_of_nonneg_left (abs_weierstrassHolderFun_sub_le_sqrt x y)
        (singularHolderScale_pos 0).le
  | k + 1 => by
    classical
    obtain ⟨hbnd_k, hlen_k, hord_k, hvol_k, haff_k, hanc_k, hhold_lk, hhold_glob_k, _, _⟩ :=
      singularHolderLevel_spec k
    set ivk := (singularHolderLevel k).1
    set fk := (singularHolderLevel k).2
    set N := singularSubdivCount
    have hN : 0 < N := singularSubdivCount_pos
    set Lk := singularHolderScale k
    set Lk1 := singularHolderScale (k + 1)
    have hLk1_pos : 0 < Lk1 := singularHolderScale_pos (k + 1)
    have hLL : Lk1 < Lk := singularHolderScale_strictAnti (Nat.lt_succ_self k)
    have hLk_pos : 0 < Lk := hLk1_pos.trans hLL
    set ivk1 := (singularHolderLevel (k + 1)).1
    set fk1 := (singularHolderLevel (k + 1)).2
    have hivk1_eq : ∀ j, ivk1 j = refineSubIntervals (ivk (Nat.pairEquiv.symm j).1).1
        (ivk (Nat.pairEquiv.symm j).1).2 N hN (Nat.pairEquiv.symm j).2 := fun j ↦ by
      dsimp [ivk1, singularHolderLevel, refineLevelIntervals]
    have hloc : ∀ p : ℕ,
        let subIv := refineSubIntervals (ivk p).1 (ivk p).2 N hN
        (∀ q, (ivk p).1 ≤ (subIv q).1 ∧ (subIv q).1 ≤ (subIv q).2 ∧ (subIv q).2 ≤ (ivk p).2) ∧
        (∀ q, (subIv q).2 - (subIv q).1 ≤ ((ivk p).2 - (ivk p).1) / (N : ℝ)) ∧
        (∀ q₁ q₂, q₁ ≠ q₂ → (subIv q₁).2 ≤ (subIv q₂).1 ∨ (subIv q₂).2 ≤ (subIv q₁).1) ∧
        volume (Icc (ivk p).1 (ivk p).2 \ ⋃ q : ℕ, Icc (subIv q).1 (subIv q).2) = 0 ∧
        (∀ q, fk (subIv q).1 = fk (subIv q).2) := fun p ↦ by
      obtain ⟨h1, h2, h3⟩ := hbnd_k p
      obtain ⟨α, hα⟩ := haff_k p
      have hp_spec := refineSingleInterval_spec h2 (by linarith)
        hLk1_pos hLL hN hα (hhold_lk k le_rfl p)
      refine ⟨hp_spec.1, hp_spec.2.1, hp_spec.2.2.1, hp_spec.2.2.2.1, fun q ↦ ?_⟩
      obtain ⟨hb1, hb2, hb3⟩ := hp_spec.1 q
      set mw := (finProdListEquivNat N hN).symm q
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
      have hd_nn : 0 ≤ ((ivk p).2 - (ivk p).1) / (N : ℝ) :=
        div_nonneg (sub_nonneg.mpr h2) hN_pos.le
      have hd_le1 : ((ivk p).2 - (ivk p).1) / (N : ℝ) ≤ 1 :=
        (div_le_self (sub_nonneg.mpr h2) (by exact_mod_cast hN)).trans (by linarith)
      have hsub_len : ((ivk p).1 + ((mw.1.1 : ℝ) + 1) * (((ivk p).2 - (ivk p).1) / (N : ℝ))) -
          ((ivk p).1 + (mw.1.1 : ℝ) * (((ivk p).2 - (ivk p).1) / (N : ℝ))) ≤ 1 := by
        linarith [show ((ivk p).1 + ((mw.1.1 : ℝ) + 1) * (((ivk p).2 - (ivk p).1) / (N : ℝ))) -
          ((ivk p).1 + (mw.1.1 : ℝ) * (((ivk p).2 - (ivk p).1) / (N : ℝ))) =
          ((ivk p).2 - (ivk p).1) / (N : ℝ) by ring]
      have hch_eq := (chordChosen_spec (a := (ivk p).1 + (mw.1.1 : ℝ) *
          (((ivk p).2 - (ivk p).1) / (N : ℝ)))
        (b := (ivk p).1 + ((mw.1.1 : ℝ) + 1) * (((ivk p).2 - (ivk p).1) / (N : ℝ)))
        (by linarith) hsub_len mw.2).2.2.2
      rw [hα _ ⟨hb1, hb2.trans hb3⟩, hα _ ⟨hb1.trans hb2, hb3⟩]
      exact congrArg (fun z ↦ Lk * z + α) hch_eq
    have hinvN_4 : 1 / (N : ℝ) ≤ 1 / 4 := inv_singularSubdivCount_le_ratio.trans (min_le_left _ _)
    have hinvN_sqrt : 1 / √(N : ℝ) ≤ weierstrassHolderConst / 16 := inv_sqrt_singularSubdivCount_le
    have hbnd_k1 : ∀ j, 0 ≤ (ivk1 j).1 ∧ (ivk1 j).1 ≤ (ivk1 j).2 ∧ (ivk1 j).2 ≤ 1 := fun j ↦ by
      obtain ⟨h1, h2, h3⟩ := (hloc (Nat.pairEquiv.symm j).1).1 (Nat.pairEquiv.symm j).2
      rw [hivk1_eq j]
      exact ⟨(hbnd_k _).1.trans h1, h2, h3.trans (hbnd_k _).2.2⟩
    have hlen_k1 : ∀ j, (ivk1 j).2 - (ivk1 j).1 ≤ (1 / 4 : ℝ) ^ (k + 2) := fun j ↦ by
      set pq := Nat.pairEquiv.symm j
      have hsub := (hloc pq.1).2.1 pq.2
      rw [hivk1_eq j]
      calc (refineSubIntervals (ivk pq.1).1 (ivk pq.1).2 N hN pq.2).2 -
              (refineSubIntervals (ivk pq.1).1 (ivk pq.1).2 N hN pq.2).1
          ≤ ((ivk pq.1).2 - (ivk pq.1).1) * (1 / (N : ℝ)) := by simpa [div_eq_mul_inv] using hsub
        _ ≤ (1 / 4 : ℝ) ^ (k + 1) * (1 / 4) :=
            mul_le_mul (hlen_k pq.1) hinvN_4 (by positivity) (by positivity)
        _ = (1 / 4 : ℝ) ^ (k + 2) := by ring
    have hord_k1 : ∀ i j, i ≠ j → (ivk1 i).2 ≤ (ivk1 j).1 ∨ (ivk1 j).2 ≤ (ivk1 i).1 :=
      fun i j hij ↦ by
        have hne_pq : Nat.pairEquiv.symm i ≠ Nat.pairEquiv.symm j :=
          fun heq ↦ hij (Nat.pairEquiv.symm.injective heq)
        set pqi := Nat.pairEquiv.symm i
        set pqj := Nat.pairEquiv.symm j
        rw [hivk1_eq i, hivk1_eq j]
        by_cases hp : pqi.1 = pqj.1
        · rw [← hp]
          exact (hloc pqi.1).2.2.1 pqi.2 pqj.2 fun h ↦ hne_pq (Prod.ext hp h)
        · rcases hord_k pqi.1 pqj.1 hp with h1 | h2
          · exact Or.inl (((hloc pqi.1).1 pqi.2).2.2.trans (h1.trans ((hloc pqj.1).1 pqj.2).1))
          · exact Or.inr (((hloc pqj.1).1 pqj.2).2.2.trans (h2.trans ((hloc pqi.1).1 pqi.2).1))
    have hend_k1 : ∀ j, fk (ivk1 j).1 = fk (ivk1 j).2 := fun j ↦
      hivk1_eq j ▸ (hloc (Nat.pairEquiv.symm j).1).2.2.2.2 (Nat.pairEquiv.symm j).2
    have hfk1_off : ∀ x, (∀ j, x ∉ Ioo (ivk1 j).1 (ivk1 j).2) → fk1 x = fk x := fun x hx ↦
      refineFunOnIntervals_neg fun ⟨j, _, hxj⟩ ↦ hx j hxj
    have hfk1_on : ∀ j, ∀ t ∈ Icc (ivk1 j).1 (ivk1 j).2,
        fk1 t = (Lk1 / Lk) * (fk t - fk (ivk1 j).1) + fk (ivk1 j).1 := fun j t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with heq1 | hlt1
      · rw [← heq1, hfk1_off (ivk1 j).1 fun r hmr ↦ ?_]; · ring
        rcases eq_or_ne r j with rfl | hrj
        · exact lt_irrefl _ hmr.1
        · rcases hord_k1 r j hrj with h1 | h2 <;> linarith [hmr.1, hmr.2, (hbnd_k1 j).2.1]
      · rcases eq_or_lt_of_le ht.2 with heq2 | hlt2
        · rw [heq2, hfk1_off (ivk1 j).2 fun r hmr ↦ ?_, hend_k1 j]; · ring
          rcases eq_or_ne r j with rfl | hrj
          · exact lt_irrefl _ hmr.2
          · rcases hord_k1 r j hrj with h1 | h2 <;> linarith [hmr.1, hmr.2, (hbnd_k1 j).2.1]
        · have hex : ∃ r : ℕ, (ivk1 r).1 < (ivk1 r).2 ∧ t ∈ Ioo (ivk1 r).1 (ivk1 r).2 :=
            ⟨j, hlt1.trans hlt2, hlt1, hlt2⟩
          have hchoose : hex.choose = j := by
            by_contra hne
            rcases hord_k1 hex.choose j hne with h1 | h2 <;>
              linarith [hex.choose_spec.2.1, hex.choose_spec.2.2]
          exact (refineFunOnIntervals_pos hex).trans (by rw [hchoose])
    have hvol_k1 : volume (Icc 0 1 \ ⋃ j : ℕ, Icc (ivk1 j).1 (ivk1 j).2) = 0 := by
      have hsub : Icc 0 1 \ (⋃ j : ℕ, Icc (ivk1 j).1 (ivk1 j).2) ⊆
          (Icc 0 1 \ ⋃ p : ℕ, Icc (ivk p).1 (ivk p).2) ∪
            ⋃ p : ℕ, (Icc (ivk p).1 (ivk p).2 \
              ⋃ q : ℕ, Icc (refineSubIntervals (ivk p).1 (ivk p).2 N hN q).1
                (refineSubIntervals (ivk p).1 (ivk p).2 N hN q).2) := fun x ⟨hx01, hxnot⟩ ↦ by
        by_cases hxp : x ∈ ⋃ p : ℕ, Icc (ivk p).1 (ivk p).2
        · obtain ⟨p, hxp_mem⟩ := mem_iUnion.mp hxp
          refine Or.inr (mem_iUnion.mpr ⟨p, hxp_mem, fun hxq ↦ hxnot ?_⟩)
          obtain ⟨q, hxq_mem⟩ := mem_iUnion.mp hxq
          exact mem_iUnion.mpr ⟨Nat.pairEquiv (p, q),
            by simpa [ivk1, singularHolderLevel, refineLevelIntervals] using hxq_mem⟩
        · exact Or.inl ⟨hx01, hxp⟩
      exact measure_mono_null hsub
        (measure_union_null hvol_k (measure_iUnion_null fun p ↦ (hloc p).2.2.2.1))
    have haff_k1 : ∀ j, ∃ α : ℝ, ∀ t ∈ Icc (ivk1 j).1 (ivk1 j).2,
        fk1 t = Lk1 * weierstrassHolderFun t + α := fun j ↦ by
      set pq := Nat.pairEquiv.symm j
      obtain ⟨α, hα⟩ := haff_k pq.1
      obtain ⟨h1, _, h3⟩ := (hloc pq.1).1 pq.2
      rw [← hivk1_eq j] at h1 h3
      refine ⟨(1 - Lk1 / Lk) * fk (ivk1 j).1 + (Lk1 / Lk) * α, fun t ht ↦ ?_⟩
      rw [hfk1_on j t ht, hα t ⟨h1.trans ht.1, ht.2.trans h3⟩]
      field_simp [hLk_pos.ne']; ring
    have hanc_k1 : ∀ l ≤ k + 1, ∀ m, ∃ r,
        ((singularHolderLevel l).1 r).1 ≤ (ivk1 m).1 ∧
        (ivk1 m).2 ≤ ((singularHolderLevel l).1 r).2 ∧
        (ivk1 m).2 - (ivk1 m).1 ≤
          (((singularHolderLevel l).1 r).2 - ((singularHolderLevel l).1 r).1) *
            (1 / 4 : ℝ) ^ (k + 1 - l) := fun l hl m ↦ by
      rcases Nat.of_le_succ hl with hlk | rfl
      · set pq := Nat.pairEquiv.symm m
        obtain ⟨h1, _, h3⟩ := (hloc pq.1).1 pq.2
        have hsub := (hloc pq.1).2.1 pq.2
        rw [← hivk1_eq m] at h1 h3 hsub
        obtain ⟨r, hr1, hr2, hr_len⟩ := hanc_k l hlk pq.1
        refine ⟨r, hr1.trans h1, h3.trans hr2, ?_⟩
        have hexp : k + 1 - l = (k - l) + 1 := Nat.succ_sub hlk
        calc (ivk1 m).2 - (ivk1 m).1
            ≤ ((ivk pq.1).2 - (ivk pq.1).1) * (1 / (N : ℝ)) := by simpa [div_eq_mul_inv] using hsub
          _ ≤ (((singularHolderLevel l).1 r).2 - ((singularHolderLevel l).1 r).1) *
                (1 / 4 : ℝ) ^ (k - l) * (1 / 4) :=
              mul_le_mul hr_len hinvN_4 (by positivity)
                (mul_nonneg (sub_nonneg.mpr ((singularHolderLevel_spec l).1 r).2.1) (by positivity))
          _ = (((singularHolderLevel l).1 r).2 - ((singularHolderLevel l).1 r).1) *
                (1 / 4 : ℝ) ^ (k + 1 - l) := by rw [hexp, pow_succ, mul_assoc]
      · exact ⟨m, le_rfl, le_rfl, by simp [ivk1]⟩
    have hhold_lk1 : ∀ l ≤ k + 1, ∀ j,
        ∀ x ∈ Icc ((singularHolderLevel l).1 j).1 ((singularHolderLevel l).1 j).2,
        ∀ y ∈ Icc ((singularHolderLevel l).1 j).1 ((singularHolderLevel l).1 j).2,
          |fk1 x - fk1 y| ≤ singularHolderScale l * √|x - y| := fun l hl j x hx y hy ↦ by
      rcases Nat.of_le_succ hl with hlk | rfl
      · exact holder_preserved_of_chord_rescaling hLk1_pos hLL
          (singularHolderScale_pos l).le hord_k1 hend_k1 hfk1_on hfk1_off
          (hhold_lk l hlk j) x hx y hy
      · obtain ⟨α, hα⟩ := haff_k1 j
        rw [hα x hx, hα y hy, show (Lk1 * weierstrassHolderFun x + α) -
          (Lk1 * weierstrassHolderFun y + α) =
          Lk1 * (weierstrassHolderFun x - weierstrassHolderFun y) by ring,
          abs_mul, abs_of_pos hLk1_pos]
        exact mul_le_mul_of_nonneg_left (abs_weierstrassHolderFun_sub_le_sqrt x y) hLk1_pos.le
    have hhold_glob_k1 : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |fk1 x - fk1 y| ≤ √|x - y| := by
      have h1 := holder_preserved_of_chord_rescaling hLk1_pos hLL zero_le_one
        hord_k1 hend_k1 hfk1_on hfk1_off
        (fun x hx y hy ↦ by simpa using hhold_glob_k x hx y hy)
      exact fun x hx y hy ↦ by simpa using h1 x hx y hy
    -- Helper: on any interval where `x ∈ Ioo (ivk1 m)` implies `(ivk pq.1).2 - (ivk pq.1).1 ≤ B`,
    -- `|fk1 x - fk x| ≤ (c / 16) * Lk * √B`.
    have hstep_bound : ∀ {x B : ℝ}, 0 ≤ B →
        (∀ m, x ∈ Ioo (ivk1 m).1 (ivk1 m).2 →
          (ivk (Nat.pairEquiv.symm m).1).2 - (ivk (Nat.pairEquiv.symm m).1).1 ≤ B) →
        |fk1 x - fk x| ≤ (weierstrassHolderConst / 16) * Lk * √B := by
      intro x B hB hB_cond
      by_cases hex : ∃ m, x ∈ Ioo (ivk1 m).1 (ivk1 m).2
      · obtain ⟨m, hxm⟩ := hex
        rw [hfk1_on m x ⟨hxm.1.le, hxm.2.le⟩,
          show (Lk1 / Lk) * (fk x - fk (ivk1 m).1) + fk (ivk1 m).1 - fk x =
            -(1 - Lk1 / Lk) * (fk x - fk (ivk1 m).1) by ring,
          abs_mul, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr ((div_le_one hLk_pos).mpr hLL.le))]
        set pq := Nat.pairEquiv.symm m
        obtain ⟨h1, h2, h3⟩ := (hloc pq.1).1 pq.2
        rw [← hivk1_eq m] at h1 h2 h3
        have hfk_diff := hhold_lk k le_rfl pq.1 x ⟨h1.trans hxm.1.le, hxm.2.le.trans h3⟩
          (ivk1 m).1 ⟨h1, h2.trans h3⟩
        have hcoef1 : 1 - Lk1 / Lk ≤ 1 := by linarith [div_pos hLk1_pos hLk_pos]
        have hlen_m : |x - (ivk1 m).1| ≤ B / (N : ℝ) := by
          rw [abs_of_pos (sub_pos.mpr hxm.1)]
          have hsub_len := (hloc pq.1).2.1 pq.2
          rw [← hivk1_eq m] at hsub_len
          have hdiv_le := div_le_div_of_nonneg_right (hB_cond m hxm) (by positivity : 0 ≤ (N : ℝ))
          linarith [hxm.2]
        calc (1 - Lk1 / Lk) * |fk x - fk (ivk1 m).1|
            ≤ 1 * (Lk * √|x - (ivk1 m).1|) :=
              mul_le_mul hcoef1 hfk_diff (abs_nonneg _) zero_le_one
          _ ≤ Lk * √(B / (N : ℝ)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen_m) hLk_pos.le
          _ = Lk * √B * (1 / √(N : ℝ)) := by rw [Real.sqrt_div hB]; ring
          _ ≤ Lk * √B * (weierstrassHolderConst / 16) :=
              mul_le_mul_of_nonneg_left hinvN_sqrt (by positivity)
          _ = (weierstrassHolderConst / 16) * Lk * √B := by ring
      · push Not at hex
        rw [hfk1_off x hex, sub_self, abs_zero]
        have hc := weierstrassHolderConst_pos
        positivity
    have hclose_glob : k + 1 ≠ 0 → ∀ x ∈ Icc 0 1,
        |fk1 x - fk x| ≤ (weierstrassHolderConst / 16) * Lk * (1 / 2 : ℝ) ^ (k + 1) :=
      fun _ x _ ↦ by
        refine (hstep_bound (B := (1 / 4 : ℝ) ^ (k + 1)) (by positivity)
          fun m _ ↦ hlen_k _).trans_eq ?_
        rw [show (1 / 4 : ℝ) ^ (k + 1) = ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
    have hclose_loc : k + 1 ≠ 0 → ∀ l ≤ k + 1 - 1, ∀ r,
        ∀ x ∈ Icc ((singularHolderLevel l).1 r).1 ((singularHolderLevel l).1 r).2,
          |fk1 x - fk x| ≤ (weierstrassHolderConst / 16) * Lk * (1 / 2 : ℝ) ^ (k + 1 - 1 - l) *
            √(((singularHolderLevel l).1 r).2 - ((singularHolderLevel l).1 r).1) := by
      intro _ l hlk r x hx
      have hsub_eq : k + 1 - 1 = k := rfl
      rw [hsub_eq] at hlk ⊢
      set d_lr := ((singularHolderLevel l).1 r).2 - ((singularHolderLevel l).1 r).1
      have hd_nn : 0 ≤ d_lr := sub_nonneg.mpr ((singularHolderLevel_spec l).1 r).2.1
      refine (hstep_bound (B := d_lr * (1 / 4 : ℝ) ^ (k - l)) (by positivity)
        fun m hxm ↦ ?_).trans_eq ?_
      · set pq := Nat.pairEquiv.symm m
        obtain ⟨h1, _, h3⟩ := (hloc pq.1).1 pq.2
        rw [← hivk1_eq m] at h1 h3
        obtain ⟨r', hr'1, hr'2, hr'_len⟩ := hanc_k l hlk pq.1
        have hrr' : r' = r := by
          by_contra hne
          rcases (singularHolderLevel_spec l).2.2.1 r' r hne with ho1 | ho2 <;>
            linarith [hxm.1, hxm.2, hx.1, hx.2]
        rwa [hrr'] at hr'_len
      · rw [Real.sqrt_mul hd_nn,
          show (1 / 4 : ℝ) ^ (k - l) = ((1 / 2 : ℝ) ^ (k - l)) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          Real.sqrt_sq (by positivity)]
        ring
    exact ⟨hbnd_k1, hlen_k1, hord_k1, hvol_k1, haff_k1, hanc_k1, hhold_lk1, hhold_glob_k1,
      hclose_glob, hclose_loc⟩

/-- Full measure of `singularHolderSet` inside $[0, 1]$. -/
theorem volume_Icc_diff_singularHolderSet :
    volume (Icc 0 1 \ singularHolderSet) = 0 := by
  have hdiff : Icc 0 1 \ singularHolderSet =
      ⋃ k : ℕ, (Icc 0 1 \ ⋃ j : ℕ, singularHolderIntervals k j) := by
    ext x
    simp only [singularHolderSet, Set.mem_sdiff, mem_inter_iff, mem_iInter, mem_iUnion]
    exact ⟨fun ⟨hx, hnot⟩ ↦ by
        have h := not_forall.mp fun hall ↦ hnot ⟨hx, hall⟩
        exact ⟨h.choose, hx, h.choose_spec⟩,
      fun ⟨k, hx, hnk⟩ ↦ ⟨hx, fun ⟨_, hall⟩ ↦ hnk (hall k)⟩⟩
  rw [hdiff]
  exact measure_iUnion_null fun k ↦ (singularHolderLevel_spec k).2.2.2.1

/-- Lebesgue measure of `singularHolderSet` equals $1$. -/
theorem volume_singularHolderSet : volume singularHolderSet = 1 := by
  have hunion : Icc 0 1 = singularHolderSet ∪ (Icc 0 1 \ singularHolderSet) :=
    (Set.union_sdiff_cancel singularHolderSet_subset_Icc).symm
  have h1 : volume (Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  rw [hunion, measure_union disjoint_sdiff_self_right
    (measurableSet_Icc.diff measurableSet_singularHolderSet),
    volume_Icc_diff_singularHolderSet, add_zero] at h1
  exact h1

/-- Recursive singular-integral function $f : \mathbb{R} \to \mathbb{R}$, defined as the pointwise
limit of `f_k` on $[0, 1]$ and $0$ off $[0, 1]$. -/
noncomputable def singularHolderFun (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) 1 then limUnder atTop (fun k ↦ (singularHolderLevel k).2 t) else 0

private lemma summable_global_step :
    Summable (fun k : ℕ ↦
      (weierstrassHolderConst / 16) * singularHolderScale k * (1 / 2 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ by have := weierstrassHolderConst_pos; have := singularHolderScale_pos k; positivity)
    (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (weierstrassHolderConst / 16))
  have hc := weierstrassHolderConst_pos
  have h1 := singularHolderScale_le_one k
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  calc (weierstrassHolderConst / 16) * singularHolderScale k * (1 / 2 : ℝ) ^ (k + 1)
      ≤ (weierstrassHolderConst / 16) * 1 * (1 / 2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    _ ≤ (weierstrassHolderConst / 16) * (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; nlinarith

private lemma tendsto_singularHolderLevel_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k ↦ (singularHolderLevel k).2 x) atTop (𝓝 (singularHolderFun x)) := by
  have hcauchy : CauchySeq (fun k ↦ (singularHolderLevel k).2 x) :=
    cauchySeq_of_dist_le_of_summable _
      (fun k ↦ by
        rw [Real.dist_eq, abs_sub_comm]
        exact (singularHolderLevel_spec (k + 1)).2.2.2.2.2.2.2.2.1 (Nat.succ_ne_zero k) x hx)
      summable_global_step
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfun : singularHolderFun x = y := by
    rw [singularHolderFun, ite_eq_left_iff.mpr fun h ↦ absurd hx h, hy.limUnder_eq]
  rwa [hfun]

/-- Refined $1/2$-Hölder bound on each recursion interval $I_{k, j}$: for $x, y \in I_{k, j}$,
$|f(x) - f(y)| \le L_k \sqrt{|x - y|}$. -/
theorem abs_singularHolderFun_sub_le_on_interval (k j : ℕ) {x y : ℝ}
    (hx : x ∈ singularHolderIntervals k j) (hy : y ∈ singularHolderIntervals k j) :
    |singularHolderFun x - singularHolderFun y| ≤ singularHolderScale k * √|x - y| := by
  obtain ⟨hb1, _, hb3⟩ := (singularHolderLevel_spec k).1 j
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hb1.trans hx.1, hx.2.trans hb3⟩
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hb1.trans hy.1, hy.2.trans hb3⟩
  refine le_of_tendsto (((tendsto_singularHolderLevel_of_mem_Icc hx01).sub
    (tendsto_singularHolderLevel_of_mem_Icc hy01)).abs) ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  exact (singularHolderLevel_spec m).2.2.2.2.2.2.1 k hm j x hx y hy

/-- Global $1/2$-Hölder bound $|f(x) - f(y)| \le \sqrt{|x - y|}$ on $[0, 1]$ for
`singularHolderFun`. -/
theorem abs_singularHolderFun_sub_le_sqrt {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |singularHolderFun x - singularHolderFun y| ≤ √|x - y| :=
  le_of_tendsto (((tendsto_singularHolderLevel_of_mem_Icc hx).sub
    (tendsto_singularHolderLevel_of_mem_Icc hy)).abs)
    (Eventually.of_forall fun k ↦ (singularHolderLevel_spec k).2.2.2.2.2.2.2.1 x hx y hy)

/-- Continuity of `singularHolderFun` on $[0, 1]$. -/
theorem continuousOn_singularHolderFun_Icc : ContinuousOn singularHolderFun (Icc 0 1) := by
  refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  exact (abs_singularHolderFun_sub_le_sqrt hy hx).trans_lt
    ((Real.sqrt_lt_sqrt (abs_nonneg _) hxy).trans_eq (Real.sqrt_sq hε.le))

/-- Borel measurability of `singularHolderFun`. -/
theorem measurable_singularHolderFun : Measurable singularHolderFun := by
  classical
  have heq : singularHolderFun = (Icc (0 : ℝ) 1).piecewise singularHolderFun 0 := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [singularHolderFun, Set.piecewise, ht]
  rw [heq]
  exact ContinuousOn.measurable_piecewise continuousOn_singularHolderFun_Icc continuousOn_const
    measurableSet_Icc

private lemma abs_singularHolderFun_sub_level_le (k j : ℕ) {x : ℝ}
    (hx : x ∈ singularHolderIntervals k j) :
    |singularHolderFun x - (singularHolderLevel k).2 x| ≤
      (weierstrassHolderConst / 8) * singularHolderScale k *
        √(((singularHolderLevel k).1 j).2 - ((singularHolderLevel k).1 j).1) := by
  set d := ((singularHolderLevel k).1 j).2 - ((singularHolderLevel k).1 j).1
  obtain ⟨hb1, hb2, hb3⟩ := (singularHolderLevel_spec k).1 j
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hb2
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hb1.trans hx.1, hx.2.trans hb3⟩
  have htel : ∀ M : ℕ,
      |(singularHolderLevel (k + M)).2 x - (singularHolderLevel k).2 x| ≤
        (weierstrassHolderConst / 8) * singularHolderScale k * √d := by
    intro M
    have hsum_step :
        |(singularHolderLevel (k + M)).2 x - (singularHolderLevel k).2 x| ≤
          ∑ m ∈ Finset.range M,
            (weierstrassHolderConst / 16) * singularHolderScale k * (1 / 2 : ℝ) ^ m * √d := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have hstep := (singularHolderLevel_spec (k + M + 1)).2.2.2.2.2.2.2.2.2
          (Nat.succ_ne_zero _) k (by omega) j x hx
        have hsub_idx : k + M + 1 - 1 - k = M := by omega
        have hsub_1 : k + M + 1 - 1 = k + M := rfl
        rw [hsub_idx, hsub_1] at hstep
        have hLk_mono : singularHolderScale (k + M) ≤ singularHolderScale k := by
          rcases eq_or_ne M 0 with rfl | hM
          · simp
          · exact (singularHolderScale_strictAnti (by omega : k < k + M)).le
        have hstep' : |(singularHolderLevel (k + M + 1)).2 x -
            (singularHolderLevel (k + M)).2 x| ≤
            (weierstrassHolderConst / 16) * singularHolderScale k * (1 / 2 : ℝ) ^ M * √d := by
          refine hstep.trans ?_
          have hc := weierstrassHolderConst_pos
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLk_mono (by positivity)) (by positivity))
            (Real.sqrt_nonneg d)
        calc |(singularHolderLevel (k + (M + 1))).2 x - (singularHolderLevel k).2 x|
            = |((singularHolderLevel (k + M + 1)).2 x - (singularHolderLevel (k + M)).2 x) +
                ((singularHolderLevel (k + M)).2 x - (singularHolderLevel k).2 x)| := by
              rw [← add_assoc]; ring_nf
          _ ≤ |(singularHolderLevel (k + M + 1)).2 x - (singularHolderLevel (k + M)).2 x| +
                |(singularHolderLevel (k + M)).2 x - (singularHolderLevel k).2 x| :=
              abs_add_le _ _
          _ ≤ _ := by linarith
    refine hsum_step.trans ?_
    have hgeom : (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) ≤ 2 := by
      have h1 := (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).sum_le_tsum (Finset.range M) fun m _ ↦ by positivity
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
      linarith
    have hpull : (∑ m ∈ Finset.range M,
        (weierstrassHolderConst / 16) * singularHolderScale k * (1 / 2 : ℝ) ^ m * √d) =
        ((weierstrassHolderConst / 16) * singularHolderScale k * √d) *
          ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hpull]
    have hc := weierstrassHolderConst_pos
    have hLk := singularHolderScale_pos k
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
  have htend_shift : Tendsto (fun M ↦ |(singularHolderLevel (k + M)).2 x -
      (singularHolderLevel k).2 x|) atTop
      (𝓝 |singularHolderFun x - (singularHolderLevel k).2 x|) := by
    have h1 : Tendsto (fun M ↦ (singularHolderLevel (M + k)).2 x) atTop
        (𝓝 (singularHolderFun x)) :=
      (tendsto_add_atTop_iff_nat k).mpr (tendsto_singularHolderLevel_of_mem_Icc hx01)
    simpa only [add_comm k] using (h1.sub_const _).abs
  exact le_of_tendsto htend_shift (Eventually.of_forall htel)

/-- Lower oscillation of `singularHolderFun` on every nontrivial recursion interval $I_{k, j}$. -/
private lemma exists_singularHolderFun_oscillation_on_interval (k j : ℕ)
    (hlt : ((singularHolderLevel k).1 j).1 < ((singularHolderLevel k).1 j).2) :
    ∃ u ∈ singularHolderIntervals k j, ∃ v ∈ singularHolderIntervals k j,
      (weierstrassHolderConst / 2) * singularHolderScale k *
        √(((singularHolderLevel k).1 j).2 - ((singularHolderLevel k).1 j).1) <
        |singularHolderFun u - singularHolderFun v| := by
  set a := ((singularHolderLevel k).1 j).1
  set b := ((singularHolderLevel k).1 j).2
  obtain ⟨hb1, _, hb3⟩ := (singularHolderLevel_spec k).1 j
  obtain ⟨u, hu, v, hv, hosc⟩ := exists_weierstrassHolderFun_oscillation_gt hlt (by linarith)
  refine ⟨u, hu, v, hv, ?_⟩
  obtain ⟨α, hα⟩ := (singularHolderLevel_spec k).2.2.2.2.1 j
  have hfk_osc : weierstrassHolderConst * singularHolderScale k * √(b - a) <
      |(singularHolderLevel k).2 u - (singularHolderLevel k).2 v| := by
    rw [hα u hu, hα v hv, show (singularHolderScale k * weierstrassHolderFun u + α) -
      (singularHolderScale k * weierstrassHolderFun v + α) =
      singularHolderScale k * (weierstrassHolderFun u - weierstrassHolderFun v) by ring,
      abs_mul, abs_of_pos (singularHolderScale_pos k)]
    have := mul_lt_mul_of_pos_left hosc (singularHolderScale_pos k)
    linarith
  have herr_u : |singularHolderFun u - (singularHolderLevel k).2 u| ≤
      (weierstrassHolderConst / 8) * singularHolderScale k * √(b - a) :=
    abs_singularHolderFun_sub_level_le k j hu
  have herr_v : |singularHolderFun v - (singularHolderLevel k).2 v| ≤
      (weierstrassHolderConst / 8) * singularHolderScale k * √(b - a) :=
    abs_singularHolderFun_sub_level_le k j hv
  have htri : |(singularHolderLevel k).2 u - (singularHolderLevel k).2 v| ≤
      |singularHolderFun u - singularHolderFun v| +
        |singularHolderFun u - (singularHolderLevel k).2 u| +
        |singularHolderFun v - (singularHolderLevel k).2 v| := by
    have h1 := abs_add_le (singularHolderFun u - singularHolderFun v)
      (((singularHolderLevel k).2 u - singularHolderFun u) +
        (singularHolderFun v - (singularHolderLevel k).2 v))
    have h2 := abs_add_le ((singularHolderLevel k).2 u - singularHolderFun u)
      (singularHolderFun v - (singularHolderLevel k).2 v)
    rw [abs_sub_comm ((singularHolderLevel k).2 u) (singularHolderFun u)] at h2
    have heq : (singularHolderFun u - singularHolderFun v) +
        (((singularHolderLevel k).2 u - singularHolderFun u) +
          (singularHolderFun v - (singularHolderLevel k).2 v)) =
        (singularHolderLevel k).2 u - (singularHolderLevel k).2 v := by ring
    rw [heq] at h1; linarith
  have hc_pos := weierstrassHolderConst_pos
  have hLk_pos := singularHolderScale_pos k
  have hsq_pos : 0 < √(b - a) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hpos_prod : 0 < weierstrassHolderConst * singularHolderScale k * √(b - a) := by positivity
  linarith

/-- Almost-everywhere divergence of the Calderón-type singular integral (`\eqref{exeq18}`): for
every measurable subset $B \subseteq A$, $\int_B \frac{|f(s) - f(t)|^2}{|s - t|^2}\,ds = \infty$
at almost every $t \in B$. -/
theorem ae_lintegral_singularHolderFun_div_sq_eq_top_of_subset {B : Set ℝ}
    (hBm : MeasurableSet B) (hBA : B ⊆ singularHolderSet) :
    ∀ᵐ t ∂(volume.restrict B),
      ∫⁻ s in B,
        ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) = ∞ := by
  let E_end : Set ℝ := ⋃ (k : ℕ) (j : ℕ),
    {((singularHolderLevel k).1 j).1, ((singularHolderLevel k).1 j).2}
  have hE_end_null : ∀ᵐ t ∂volume, t ∉ E_end := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    refine measure_iUnion_null fun k ↦ measure_iUnion_null fun j ↦ ?_
    exact (Set.toFinite _).countable.measure_zero volume
  have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hBm
  rw [ae_restrict_iff' hBm]
  filter_upwards [hdens, hE_end_null] with t htdens ht_not_end htB
  have htA : t ∈ singularHolderSet := hBA htB
  simp only [htB, indicator_of_mem, Pi.one_apply] at htdens
  -- Extract radius `r₀ > 0` below which `B` has relative density `> 1 - η` in
  -- `closedBall t r = [t - r, t + r]`.
  let η : ℝ := min (1 / 4 : ℝ) (weierstrassHolderConst ^ 2 / 128)
  have hη_pos : 0 < η := lt_min (by norm_num) (by have := weierstrassHolderConst_pos; positivity)
  have h1_sub : ENNReal.ofReal (1 - η / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hev := htdens.eventually (lt_mem_nhds h1_sub)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀_cond⟩ := hev
  have hex_jk : ∀ k : ℕ, ∃ j : ℕ,
      t ∈ Ioo ((singularHolderLevel k).1 j).1 ((singularHolderLevel k).1 j).2 := fun k ↦ by
    obtain ⟨j, htj⟩ := mem_iUnion.mp (singularHolderSet_subset_iUnion_singularHolderIntervals k htA)
    have hne1 : t ≠ ((singularHolderLevel k).1 j).1 := fun h ↦
      ht_not_end (mem_iUnion₂.mpr ⟨k, j, Or.inl h⟩)
    have hne2 : t ≠ ((singularHolderLevel k).1 j).2 := fun h ↦
      ht_not_end (mem_iUnion₂.mpr ⟨k, j, Or.inr h⟩)
    exact ⟨j, lt_of_le_of_ne htj.1 hne1.symm, lt_of_le_of_ne htj.2 hne2⟩
  choose jk hjk using hex_jk
  have hjk_mem : ∀ k, t ∈ singularHolderIntervals k (jk k) :=
    fun k ↦ ⟨(hjk k).1.le, (hjk k).2.le⟩
  obtain ⟨K₀, hK₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds hr₀_pos) |>.exists
  let Sk : ℕ → Set ℝ := fun k ↦
    singularHolderIntervals k (jk k) \ singularHolderIntervals (k + 1) (jk (k + 1))
  have hSk_sub : ∀ k, B ∩ Sk k ⊆ B := fun _ ↦ inter_subset_left
  have hSk_meas : ∀ k, MeasurableSet (B ∩ Sk k) := fun k ↦
    hBm.inter
      ((isClosed_singularHolderIntervals k _).measurableSet.diff
        (isClosed_singularHolderIntervals (k + 1) _).measurableSet)
  have hnest : ∀ k, singularHolderIntervals (k + 1) (jk (k + 1)) ⊆
      singularHolderIntervals k (jk k) := fun k ↦ by
    obtain ⟨r, hr1, hr2, _⟩ := (singularHolderLevel_spec (k + 1)).2.2.2.2.2.1 k
      (Nat.le_succ k) (jk (k + 1))
    have hr_eq : r = jk k := by
      by_contra hne
      rcases (singularHolderLevel_spec k).2.2.1 r (jk k) hne with h1 | h2 <;>
        linarith [(hjk k).1, (hjk k).2, (hjk (k + 1)).1, (hjk (k + 1)).2]
    rw [hr_eq] at hr1 hr2
    exact Icc_subset_Icc hr1 hr2
  have hnest_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      singularHolderIntervals k₂ (jk k₂) ⊆ singularHolderIntervals k₁ (jk k₁) := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact (hnest _).trans ih
  have hdisj_Sk : Pairwise (Disjoint on fun k ↦ B ∩ Sk k) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine Set.disjoint_left.mpr fun s ⟨_, hs1_in, hs1_out⟩ ⟨_, hs2_in, _⟩ ↦ hs1_out ?_
    exact hnest_le (Nat.succ_le_of_lt hlt) hs2_in
  let c₀ : ℝ := weierstrassHolderConst ^ 4 / 8192
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; have := weierstrassHolderConst_pos; positivity
  have hterm_lb : ∀ k ≥ K₀,
      ENNReal.ofReal (c₀ * (singularHolderScale k) ^ 2) ≤
        ∫⁻ s in B ∩ Sk k,
          ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) := by
    intro k hk
    set a := ((singularHolderLevel k).1 (jk k)).1
    set b := ((singularHolderLevel k).1 (jk k)).2
    set d := b - a
    have hd_pos : 0 < d := sub_pos.mpr ((hjk k).1.trans (hjk k).2)
    have hd_lt_r0 : d < r₀ := by
      have h1 := (singularHolderLevel_spec k).2.1 (jk k)
      have h2 : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ (K₀ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hk 1)
      exact (h1.trans h2).trans_lt hK₀
    -- Density estimate on `B(t, d) = closedBall t d`:
    have hd_dist : dist d 0 < r₀ := by simpa [Real.dist_eq, abs_of_pos hd_pos] using hd_lt_r0
    have hdens_d := hr₀_cond hd_dist hd_pos
    have hball_vol : volume (Metric.closedBall t d) = ENNReal.ofReal (2 * d) := by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc]; ring_nf
    have hcompl_small : volume (Icc a b \ B) ≤ ENNReal.ofReal (η * d) := by
      have hsub_ball : Icc a b \ B ⊆ Metric.closedBall t d \ B := by
        rw [Real.closedBall_eq_Icc]
        refine sdiff_subset_sdiff ?_ Subset.rfl
        exact Icc_subset_Icc (by linarith [(hjk k).1, (hjk k).2])
          (by linarith [(hjk k).1, (hjk k).2])
      have hinter_gt : ENNReal.ofReal ((1 - η / 2) * (2 * d)) <
          volume (B ∩ Metric.closedBall t d) := by
        rw [hball_vol] at hdens_d
        have h2d_ne0 : ENNReal.ofReal (2 * d) ≠ 0 :=
          ENNReal.ofReal_pos.mpr (by positivity) |>.ne'
        have h2d_top : ENNReal.ofReal (2 * d) ≠ ∞ := ENNReal.ofReal_ne_top
        have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl h2d_ne0) (Or.inl h2d_top)).mp hdens_d
        rwa [← ENNReal.ofReal_mul (by linarith [
          show η ≤ 1 / 4 from min_le_left _ _])] at hmul
      have hpart : volume (B ∩ Metric.closedBall t d) +
          volume (Metric.closedBall t d \ B) = ENNReal.ofReal (2 * d) := by
        rw [inter_comm, measure_inter_add_sdiff _ hBm, hball_vol]
      have hdiff_le : volume (Metric.closedBall t d \ B) ≤
          ENNReal.ofReal (η * d) := by
        have hsum_le : volume (B ∩ Metric.closedBall t d) +
            volume (Metric.closedBall t d \ B) ≤
            volume (B ∩ Metric.closedBall t d) + ENNReal.ofReal (η * d) := by
          rw [hpart, show 2 * d = (1 - η / 2) * (2 * d) + η * d by ring,
            ENNReal.ofReal_add (by nlinarith [show η ≤ 1 / 4 from min_le_left _ _])
              (by positivity)]
          exact add_le_add hinter_gt.le le_rfl
        have hfin : volume (B ∩ Metric.closedBall t d) ≠ ∞ :=
          ((measure_mono inter_subset_right).trans_lt
            (hball_vol.trans_lt ENNReal.ofReal_lt_top)).ne
        exact (ENNReal.add_le_add_iff_left hfin).mp hsum_le
      exact (measure_mono hsub_ball).trans hdiff_le
    -- Oscillation on `Icc a b`: find `u, v ∈ Icc a b` with `|f u - f v| > (c/2) L_k √d`, hence one
    -- of `u, v` (call it `w`) satisfies `|f w - f t| ≥ (c/4) L_k √d`.
    obtain ⟨u, hu, v, hv, hosc_uv⟩ :=
      exists_singularHolderFun_oscillation_on_interval k (jk k) ((hjk k).1.trans (hjk k).2)
    have hex_w : ∃ w ∈ singularHolderIntervals k (jk k),
        (weierstrassHolderConst / 4) * singularHolderScale k * √d ≤
          |singularHolderFun w - singularHolderFun t| := by
      by_contra! hall
      have h1 := hall u hu
      have h2 := hall v hv
      have htri := abs_sub_le (singularHolderFun u) (singularHolderFun t) (singularHolderFun v)
      rw [abs_sub_comm (singularHolderFun t)] at htri
      linarith
    obtain ⟨w, hw, hw_osc⟩ := hex_w
    -- Consider the subinterval `J_w` around `w` of radius `r_w = (c^2 / 64) * d` intersected with
    -- `[a, b]`: its length inside `[a, b]` is at least `r_w`, and on `J_w` we have
    -- `|f s - f w| ≤ L_k √r_w = (c / 8) L_k √d`, hence `|f s - f t| ≥ (c / 8) L_k √d`!
    -- Moreover, on `I_{k+1, jk (k+1)}`, its length is bounded by `d * (c / 16)^2`:
    -- `d(I_{k+1, jk (k+1)}) ≤ d * (c / 16)^2` because `1 / N ≤ (c / 16)^2`!
    -- So for `s ∈ I_{k+1, jk (k+1)}`, `|s - t| ≤ d * (c / 16)^2`, hence
    -- `|f s - f t| ≤ L_k √(d * (c / 16)^2) = (c / 16) L_k √d < (c / 8) L_k √d`!
    -- THEREFORE `J_w` IS AUTOMATICALLY DISJOINT FROM `I_{k+1, jk (k+1)}`!
    let rw_rad : ℝ := (weierstrassHolderConst ^ 2 / 64) * d
    have hrw_pos : 0 < rw_rad := by dsimp [rw_rad]; have := weierstrassHolderConst_pos; positivity
    have hrw_le_half : rw_rad ≤ d / 2 := by
      dsimp [rw_rad]; rw [weierstrassHolderConst_def]; nlinarith
    let Jw : Set ℝ := Icc (max a (w - rw_rad)) (min b (w + rw_rad))
    have hJw_sub : Jw ⊆ singularHolderIntervals k (jk k) :=
      Icc_subset_Icc ( le_max_left _ _ ) ( min_le_left _ _ )
    have hJw_len : rw_rad ≤ min b (w + rw_rad) - max a (w - rw_rad) := by
      have hw_ab : a ≤ w ∧ w ≤ b := hw
      rcases le_total a (w - rw_rad) with h1 | h1 <;>
        rcases le_total b (w + rw_rad) with h2 | h2
      · rw [max_eq_right h1, min_eq_left h2]; linarith
      · rw [max_eq_right h1, min_eq_right h2]; linarith
      · rw [max_eq_left h1, min_eq_left h2]; linarith
      · rw [max_eq_left h1, min_eq_right h2]; linarith
    have hJw_on : ∀ s ∈ Jw,
        (weierstrassHolderConst / 8) * singularHolderScale k * √d ≤
          |singularHolderFun s - singularHolderFun t| := fun s hs ↦ by
      have hs_ik : s ∈ singularHolderIntervals k (jk k) := hJw_sub hs
      have hsw_dist : |s - w| ≤ rw_rad := abs_sub_le_iff.mpr
        ⟨by linarith [hs.2, min_le_right b (w + rw_rad)],
          by linarith [hs.1, le_max_right a (w - rw_rad)]⟩
      have hsw_hold : |singularHolderFun s - singularHolderFun w| ≤
          (weierstrassHolderConst / 8) * singularHolderScale k * √d := by
        calc |singularHolderFun s - singularHolderFun w|
            ≤ singularHolderScale k * √|s - w| :=
              abs_singularHolderFun_sub_le_on_interval k (jk k) hs_ik hw
          _ ≤ singularHolderScale k * √rw_rad :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsw_dist)
                (singularHolderScale_pos k).le
          _ = (weierstrassHolderConst / 8) * singularHolderScale k * √d := by
              dsimp [rw_rad]
              rw [show weierstrassHolderConst ^ 2 / 64 * d =
                (weierstrassHolderConst / 8) ^ 2 * d by ring,
                Real.sqrt_mul (by positivity),
                Real.sqrt_sq (by have := weierstrassHolderConst_pos; positivity)]
              ring
      have htri := abs_sub_le (singularHolderFun w) (singularHolderFun s) (singularHolderFun t)
      rw [abs_sub_comm (singularHolderFun w) (singularHolderFun s)] at htri
      linarith
    have hJw_disj_next : Disjoint Jw (singularHolderIntervals (k + 1) (jk (k + 1))) := by
      refine Set.disjoint_left.mpr fun s hsJ hs_next ↦ ?_
      have hlb := hJw_on s hsJ
      -- On `I_{k+1, jk (k+1)}`, length is `≤ d / N ≤ d * (c / 16)^2`.
      have hlen_next : ((singularHolderLevel (k + 1)).1 (jk (k + 1))).2 -
          ((singularHolderLevel (k + 1)).1 (jk (k + 1))).1 ≤
          (weierstrassHolderConst / 16) ^ 2 * d := by
        set pq := Nat.pairEquiv.symm (jk (k + 1))
        obtain ⟨h1, h2, h3⟩ := (singularHolderLevel_spec k).1 pq.1
        obtain ⟨α, hα⟩ := (singularHolderLevel_spec k).2.2.2.2.1 pq.1
        have hp_spec := refineSingleInterval_spec h2 (by linarith)
          (singularHolderScale_pos (k + 1))
          (singularHolderScale_strictAnti (Nat.lt_succ_self k))
          singularSubdivCount_pos hα
          ((singularHolderLevel_spec k).2.2.2.2.2.2.1 k le_rfl pq.1)
        have hp_eq : pq.1 = jk k := by
          have ht_pq : t ∈ singularHolderIntervals k pq.1 :=
            ⟨(hp_spec.1 pq.2).1.trans (hjk_mem (k + 1)).1,
              (hjk_mem (k + 1)).2.trans (hp_spec.1 pq.2).2.2⟩
          by_contra hne
          rcases (singularHolderLevel_spec k).2.2.1 pq.1 (jk k) hne with ho1 | ho2 <;>
            linarith [(hjk k).1, (hjk k).2, ht_pq.1, ht_pq.2]
        have hsub : ((singularHolderLevel (k + 1)).1 (jk (k + 1))).2 -
            ((singularHolderLevel (k + 1)).1 (jk (k + 1))).1 ≤
            (((singularHolderLevel k).1 pq.1).2 - ((singularHolderLevel k).1 pq.1).1) /
              (singularSubdivCount : ℝ) := hp_spec.2.1 pq.2
        have hinv := inv_singularSubdivCount_le_ratio.trans (min_le_right _ _)
        calc ((singularHolderLevel (k + 1)).1 (jk (k + 1))).2 -
              ((singularHolderLevel (k + 1)).1 (jk (k + 1))).1
            ≤ (((singularHolderLevel k).1 pq.1).2 - ((singularHolderLevel k).1 pq.1).1) *
                (1 / (singularSubdivCount : ℝ)) := by simpa [div_eq_mul_inv] using hsub
          _ = d * (1 / (singularSubdivCount : ℝ)) := by rw [hp_eq]
          _ ≤ d * (weierstrassHolderConst / 16) ^ 2 := mul_le_mul_of_nonneg_left hinv hd_pos.le
          _ = (weierstrassHolderConst / 16) ^ 2 * d := mul_comm _ _
      have hst_le : |s - t| ≤ (weierstrassHolderConst / 16) ^ 2 * d := by
        have ht_next := hjk_mem (k + 1)
        exact (abs_sub_le_iff.mpr ⟨by linarith [hs_next.2, ht_next.1],
          by linarith [ht_next.2, hs_next.1]⟩).trans hlen_next
      have hub : |singularHolderFun s - singularHolderFun t| ≤
          (weierstrassHolderConst / 16) * singularHolderScale k * √d := by
        calc |singularHolderFun s - singularHolderFun t|
            ≤ singularHolderScale k * √|s - t| :=
              abs_singularHolderFun_sub_le_on_interval k (jk k) (hnest k hs_next) (hjk_mem k)
          _ ≤ singularHolderScale k * √((weierstrassHolderConst / 16) ^ 2 * d) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst_le) (singularHolderScale_pos k).le
          _ = (weierstrassHolderConst / 16) * singularHolderScale k * √d := by
              rw [Real.sqrt_mul (by positivity),
                Real.sqrt_sq (by have := weierstrassHolderConst_pos; positivity)]; ring
      have hc_pos := weierstrassHolderConst_pos
      have hLk_pos := singularHolderScale_pos k
      have hsqd_pos : 0 < √d := Real.sqrt_pos.mpr hd_pos
      have : 0 < weierstrassHolderConst * singularHolderScale k * √d := by positivity
      linarith
    have hJw_sub_Sk : B ∩ Jw ⊆ B ∩ Sk k := fun s ⟨hsB, hsJ⟩ ↦
      ⟨hsB, hJw_sub hsJ, Set.disjoint_left.mp hJw_disj_next hsJ⟩
    have hvol_AJw : ENNReal.ofReal ((weierstrassHolderConst ^ 2 / 128) * d) ≤
        volume (B ∩ Jw) := by
      have hpart : volume (B ∩ Jw) + volume (Jw \ B) = volume Jw := by
        rw [inter_comm, measure_inter_add_sdiff _ hBm]
      have hJw_vol : ENNReal.ofReal rw_rad ≤ volume Jw := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal hJw_len
      have hdiff_Jw : volume (Jw \ B) ≤ ENNReal.ofReal (η * d) :=
        (measure_mono (sdiff_subset_sdiff hJw_sub Subset.rfl)).trans hcompl_small
      have hsum_ge : ENNReal.ofReal ((weierstrassHolderConst ^ 2 / 128) * d) +
          volume (Jw \ B) ≤ volume (B ∩ Jw) + volume (Jw \ B) := by
        rw [hpart]
        refine ((add_le_add le_rfl hdiff_Jw).trans ?_).trans hJw_vol
        rw [← ENNReal.ofReal_add (by have := weierstrassHolderConst_pos; positivity)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hη_le : η ≤ weierstrassHolderConst ^ 2 / 128 := min_le_right _ _
        dsimp [rw_rad]; nlinarith
      have hfin_Jw : volume (Jw \ B) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt isCompact_Icc.measure_lt_top).ne
      exact (ENNReal.add_le_add_iff_right hfin_Jw).mp hsum_ge
    have hintegrand_lb : ∀ s ∈ B ∩ Jw,
        ENNReal.ofReal ((weierstrassHolderConst ^ 2 / 64) * (singularHolderScale k) ^ 2 / d) ≤
          ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) := by
      rintro s ⟨_, hsJ⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hnum_lb := hJw_on s hsJ
      have hs_ik := hJw_sub hsJ
      have hst_ne : s ≠ t := fun hst ↦ by
        subst hst
        have := hJw_on s hsJ
        simp only [sub_self, abs_zero] at this
        have hc := weierstrassHolderConst_pos
        have hLk := singularHolderScale_pos k
        have hsqd : 0 < √d := Real.sqrt_pos.mpr hd_pos
        have : 0 < (weierstrassHolderConst / 8) * singularHolderScale k * √d := by positivity
        linarith
      have hst_pos : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst_ne)
      have hst_le : |s - t| ≤ d := abs_sub_le_iff.mpr
        ⟨by linarith [hs_ik.2, (hjk k).1], by linarith [(hjk k).2, hs_ik.1]⟩
      have hden_le : (s - t) ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hst_le 2
      have hsq_num : ((weierstrassHolderConst / 8) * singularHolderScale k * √d) ^ 2 ≤
          (singularHolderFun s - singularHolderFun t) ^ 2 := by
        rw [← sq_abs (singularHolderFun s - singularHolderFun t)]
        exact pow_le_pow_left₀
          (by have := weierstrassHolderConst_pos; have := singularHolderScale_pos k; positivity)
          hnum_lb 2
      calc (weierstrassHolderConst ^ 2 / 64) * (singularHolderScale k) ^ 2 / d
          = ((weierstrassHolderConst / 8) * singularHolderScale k * √d) ^ 2 / d ^ 2 := by
            have hsqd : √d ^ 2 = d := Real.sq_sqrt hd_pos.le
            field_simp [hd_pos.ne']; rw [hsqd]; ring
        _ ≤ (singularHolderFun s - singularHolderFun t) ^ 2 / d ^ 2 :=
            div_le_div_of_nonneg_right hsq_num (by positivity)
        _ ≤ (singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) hst_pos hden_le
    calc ENNReal.ofReal (c₀ * (singularHolderScale k) ^ 2)
        = ENNReal.ofReal ((weierstrassHolderConst ^ 2 / 64) * (singularHolderScale k) ^ 2 / d) *
            ENNReal.ofReal ((weierstrassHolderConst ^ 2 / 128) * d) := by
          rw [← ENNReal.ofReal_mul (by
            have := weierstrassHolderConst_pos; have := singularHolderScale_pos k; positivity)]
          congr 1; dsimp [c₀]; field_simp [hd_pos.ne']; ring
      _ ≤ ENNReal.ofReal ((weierstrassHolderConst ^ 2 / 64) * (singularHolderScale k) ^ 2 / d) *
            volume (B ∩ Jw) :=
          mul_le_mul_right hvol_AJw _
      _ = ∫⁻ _ in B ∩ Jw,
            ENNReal.ofReal ((weierstrassHolderConst ^ 2 / 64) *
              (singularHolderScale k) ^ 2 / d) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      _ ≤ ∫⁻ s in B ∩ Jw,
            ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) :=
          setLIntegral_mono' (hBm.inter measurableSet_Icc) hintegrand_lb
      _ ≤ ∫⁻ s in B ∩ Sk k,
            ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) :=
          lintegral_mono_set hJw_sub_Sk
  have htsum_top : (∑' m : ℕ, ENNReal.ofReal (c₀ * (singularHolderScale (m + K₀)) ^ 2)) = ∞ := by
    by_contra hne
    have hnn_sum : Summable (fun m : ℕ ↦ (c₀ * (singularHolderScale (m + K₀)) ^ 2).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    have hreal_sum : Summable (fun m : ℕ ↦ c₀ * (singularHolderScale (m + K₀)) ^ 2) := by
      have hc := NNReal.summable_coe.mpr hnn_sum
      refine hc.congr fun m ↦ ?_
      exact Real.coe_toNNReal _ (by have := singularHolderScale_pos (m + K₀); positivity)
    have h1 : Summable (fun m : ℕ ↦ (singularHolderScale (m + K₀)) ^ 2) := by
      simpa [inv_mul_cancel_left₀ hc₀_pos.ne'] using hreal_sum.mul_left c₀⁻¹
    exact not_summable_singularHolderScale_sq ((summable_nat_add_iff K₀).mp h1)
  have hdisj_shift : Pairwise (Disjoint on fun m : ℕ ↦ B ∩ Sk (m + K₀)) :=
    fun m₁ m₂ hne ↦ hdisj_Sk (by omega)
  have hunion_sub : (⋃ m : ℕ, B ∩ Sk (m + K₀)) ⊆ B :=
    iUnion_subset fun m ↦ hSk_sub (m + K₀)
  refine top_unique ?_
  calc ∞ = ∑' m : ℕ, ENNReal.ofReal (c₀ * (singularHolderScale (m + K₀)) ^ 2) := htsum_top.symm
    _ ≤ ∑' m : ℕ, ∫⁻ s in B ∩ Sk (m + K₀),
          ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) :=
        tsum_le_tsum fun m ↦ hterm_lb (m + K₀) (Nat.le_add_left K₀ m)
    _ = ∫⁻ s in ⋃ m : ℕ, (B ∩ Sk (m + K₀)),
          ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) := by
        symm
        exact lintegral_iUnion (fun m ↦ hSk_meas (m + K₀)) hdisj_shift _
    _ ≤ ∫⁻ s in B,
          ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) :=
        lintegral_mono_set hunion_sub

/-- Almost-everywhere divergence of the Calderón-type singular integral
$\int_A \frac{|f(s) - f(t)|^2}{|s - t|^2}\,ds = \infty$ on `singularHolderSet`. -/
theorem ae_lintegral_singularHolderFun_div_sq_eq_top :
    ∀ᵐ t ∂(volume.restrict singularHolderSet),
      ∫⁻ s in singularHolderSet,
        ENNReal.ofReal ((singularHolderFun s - singularHolderFun t) ^ 2 / (s - t) ^ 2) = ∞ :=
  ae_lintegral_singularHolderFun_div_sq_eq_top_of_subset measurableSet_singularHolderSet Subset.rfl

end SingularIntegralHolder

end Papers.arxiv_2103_16401
