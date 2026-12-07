module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_03250.JumpPaths
public import Papers.arxiv_2101_03250.SpacetimeIto
public import Papers.arxiv_2101_03250.StieltjesIntegral

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Regime-Switching Itô Formula and Stratonovich Integral Limit

Telescoping decomposition along jump epochs (Eq. (2.2)), Theorem 2.3 (Eq. (2.1)) for `C¹` /
bounded-variation drivers and continuous Brownian Itô processes, and Remark 2.4 (Eqs. (2.3)–(2.4))
establishing the Wong--Zakai / Stratonovich integral limit with regime switching, formalizing
Section 2 (lines 318--376) of `On_Wong_Zakai_approximations_for_MMSDE.tex` (`arXiv:2101.03250v2`).

## Main declarations

* `regimeSwitching_telescoping`: pathwise jump-epoch telescoping identity (Eq. (2.2)).
* `IsC12.comp_sub_eq_integral_of_hasDerivWithinAt_Ici`,
  `regimeSwitching_ito_formula_of_hasDerivWithinAt`, `regimeSwitching_ito_formula_of_hasDerivAt`,
  `regimeSwitching_ito_formula_of_differentiable`, `regimeSwitching_ito_bv_stieltjes`,
  `regimeSwitching_ito_bv_pathwise`: finite-variation / `C¹` regime-switching Itô formulas.
* `predictableJumpLeftLimit`, `isFilteredPreBrownianReal_regimeSwitching_ito_formula`,
  `regimeSwitching_ito_formula`: Brownian Itô process regime-switching Itô formula (Theorem 2.3).
* `partial2_integral_zero_left`, `partial22_integral_zero_left`, `partial1_integral_zero_left`,
  `isC12_integral_zero_left`, `regimeSwitching_stratonovich_limit`: `𝒞^{1,2}` antiderivative
  regularity and Stratonovich integral limit (Remark 2.4, Eq. (2.4)).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2101_03250

/-! ### 1. Telescoping Decomposition Along Jump Epochs (Eq. (2.2)) -/

section TelescopingAndSplitting

/-- **Jump-epoch telescoping identity (Eq. (2.2))**: decomposes
`f (J t) t (Z t) - f (J 0) 0 (Z 0)` into continuous-regime increments on `[t_k, t_{k+1})` and
`[t_{N_t}, t]` plus jump terms across `jumpTimesFinset J t`. -/
theorem regimeSwitching_telescoping {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    (Z : ℝ≥0 → ℝ) (f : E → ℝ → ℝ → ℝ) (t : ℝ≥0) :
    f (J t) (t : ℝ) (Z t) - f (J 0) 0 (Z 0) =
      (∑ k : Fin (jumpCount J t),
        (f (J (jumpEpoch J t k.castSucc)) (jumpEpoch J t k.succ : ℝ) (Z (jumpEpoch J t k.succ)) -
          f (J (jumpEpoch J t k.castSucc)) (jumpEpoch J t k.castSucc : ℝ)
            (Z (jumpEpoch J t k.castSucc)))) +
      (f (J (jumpEpoch J t (Fin.last (jumpCount J t)))) (t : ℝ) (Z t) -
        f (J (jumpEpoch J t (Fin.last (jumpCount J t))))
          (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ)
          (Z (jumpEpoch J t (Fin.last (jumpCount J t))))) +
      ∑ s ∈ jumpTimesFinset J t, (f (J s) (s : ℝ) (Z s) - f (jumpLeftLimit J s) (s : ℝ) (Z s)) := by
  have h := hJ.sub_eq_sum_jumpEpochs t (fun s e ↦ f e (s : ℝ) (Z s))
  rw [NNReal.coe_zero] at h; linarith

private lemma ae_mem_Ioc_ne_right {α : Type*} [LinearOrder α] [MeasurableSpace α]
    (μ : Measure α) [NullSingletonClass μ] (a b : α) : ∀ᵐ x ∂μ, x ∈ Ioc a b → x ≠ b :=
  ((ae_iff.mpr (by simp)) : ∀ᵐ x ∂μ, x ∉ ({b} : Set α)).mono fun _ hx _ hxb ↦ hx hxb

private lemma toNNReal_mem_Ico_of_Ioo {a b : ℝ≥0} {r : ℝ} (hr : r ∈ Ioo (a : ℝ) (b : ℝ)) :
    r.toNNReal ∈ Ico a b :=
  ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (a.coe_nonneg.trans hr.1.le)]; exact hr.1.le,
    (Real.toNNReal_lt_iff_lt_coe (a.coe_nonneg.trans hr.1.le)).mpr hr.2⟩

private lemma intervalIntegrable_on_Ioo_congr (g : ℝ → ℝ) {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : IntervalIntegrable h volume a b) (hgh : ∀ r ∈ Ioo a b, g r = h r) :
    IntervalIntegrable g volume a b ∧ ∫ r in a..b, g r = ∫ r in a..b, h r := by
  have hae : ∀ᵐ r ∂volume, r ∈ uIoc a b → g r = h r := by
    rw [uIoc_of_le hab]; exact (ae_mem_Ioc_ne_right volume a b).mono fun r hne hm ↦
      hgh r ⟨hm.1, lt_of_le_of_ne hm.2 (hne hm)⟩
  refine ⟨hh.congr_ae ?_, intervalIntegral.integral_congr_ae hae⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  exact hae.mono fun _ h hm ↦ (h hm).symm

private lemma integrableOn_Ioc_of_eq_Ico (g : ℝ≥0 → ℝ) {h : ℝ≥0 → ℝ} (a b : ℝ≥0)
    (hh : IntegrableOn h (Ioc a b) nnvolume) (hgh : ∀ s ∈ Ico a b, g s = h s) :
    IntegrableOn g (Ioc a b) nnvolume ∧
      ∫ s in Ioc a b, g s ∂nnvolume = ∫ s in Ioc a b, h s ∂nnvolume := by
  have hae : ∀ᵐ s ∂nnvolume, s ∈ Ioc a b → g s = h s :=
    (ae_mem_Ioc_ne_right nnvolume a b).mono fun s hne hs ↦
      hgh s ⟨hs.1.le, lt_of_le_of_ne hs.2 (hne hs)⟩
  refine ⟨Integrable.congr hh ?_, setIntegral_congr_ae (μ := nnvolume) measurableSet_Ioc hae⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  exact hae.mono fun _ h hm ↦ (h hm).symm

private lemma disjoint_Ioc_self {α : Type*} [Preorder α] (a b c : α) :
    Disjoint (Ioc a b) (Ioc b c) := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1

private lemma fold_jumpEpochs_to_end {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) (t : ℝ≥0)
    (P : ℝ≥0 → ℝ≥0 → Prop) (v : ℝ≥0 → ℝ≥0 → ℝ) (h0 : P 0 0 ∧ v 0 0 = 0)
    (hstep : ∀ a b c : ℝ≥0, a ≤ b → b ≤ c → P a b → P b c → P a c ∧ v a b + v b c = v a c)
    (h_sub : ∀ k : Fin (jumpCount J t), P (jumpEpoch J t k.castSucc) (jumpEpoch J t k.succ))
    (h_last : P (jumpEpoch J t (Fin.last (jumpCount J t))) t) :
    P 0 t ∧ (∑ k : Fin (jumpCount J t), v (jumpEpoch J t k.castSucc) (jumpEpoch J t k.succ)) +
      v (jumpEpoch J t (Fin.last (jumpCount J t))) t = v 0 t := by
  have hp : ∀ m : ℕ, (hm : m ≤ jumpCount J t) → P 0 (jumpEpoch J t ⟨m, Nat.lt_succ_of_le hm⟩) ∧
      (∑ k : Fin m, v (jumpEpoch J t ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 hm)⟩)
        (jumpEpoch J t ⟨k.1 + 1, Nat.add_lt_add_right (Nat.lt_of_lt_of_le k.2 hm) 1⟩)) =
      v 0 (jumpEpoch J t ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m; induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm; obtain ⟨hPm, hvm⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hPs, hvs⟩ := hstep 0 (jumpEpoch J t ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)
        (jumpEpoch J t ⟨m + 1, Nat.lt_succ_of_le hm⟩) zero_le
        ((strictMono_jumpEpoch hJ).monotone (Fin.castSucc_le_succ ⟨m, hm⟩)) hPm (h_sub ⟨m, hm⟩)
      refine ⟨hPs, ?_⟩
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, hvm]; exact hvs
  obtain ⟨hPn, hvn⟩ := hp (jumpCount J t) le_rfl
  obtain ⟨hPt, hvt⟩ := hstep 0 (jumpEpoch J t (Fin.last (jumpCount J t))) t
    zero_le (jumpEpoch_le hJ _) hPn h_last
  refine ⟨hPt, ?_⟩
  change (∑ k : Fin (jumpCount J t),
    v (jumpEpoch J t ⟨k.1, _⟩) (jumpEpoch J t ⟨k.1 + 1, _⟩)) + _ = _
  rw [hvn]; exact hvt

private lemma integral_add_jumpEpochs {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {g : ℝ → ℝ} {t : ℝ≥0} (h_sub : ∀ k : Fin (jumpCount J t),
      IntervalIntegrable g volume (jumpEpoch J t k.castSucc : ℝ) (jumpEpoch J t k.succ : ℝ))
    (h_last : IntervalIntegrable g volume (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ) (t : ℝ)) :
    IntervalIntegrable g volume 0 (t : ℝ) ∧
      (∑ k : Fin (jumpCount J t),
        ∫ r in (jumpEpoch J t k.castSucc : ℝ)..(jumpEpoch J t k.succ : ℝ), g r) +
        (∫ r in (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ)..(t : ℝ), g r) =
      ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  simpa only [NNReal.coe_zero] using fold_jumpEpochs_to_end hJ t
    (fun a b ↦ IntervalIntegrable g volume (a : ℝ) (b : ℝ)) (fun a b ↦ ∫ r in (a : ℝ)..(b : ℝ), g r)
    ⟨IntervalIntegrable.refl, intervalIntegral.integral_same⟩
    (fun _ _ _ _ _ h1 h2 ↦ ⟨h1.trans h2, intervalIntegral.integral_add_adjacent_intervals h1 h2⟩)
    h_sub h_last

private lemma setIntegral_Ioc_add_jumpEpochs {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {d : ℝ≥0 → ℝ} {t : ℝ≥0} (h_sub : ∀ k : Fin (jumpCount J t),
      IntegrableOn d (Ioc (jumpEpoch J t k.castSucc) (jumpEpoch J t k.succ)) nnvolume)
    (h_last : IntegrableOn d (Ioc (jumpEpoch J t (Fin.last (jumpCount J t))) t) nnvolume) :
    IntegrableOn d (Iic t) nnvolume ∧
      (∑ k : Fin (jumpCount J t),
        ∫ s in Ioc (jumpEpoch J t k.castSucc) (jumpEpoch J t k.succ), d s ∂nnvolume) +
        (∫ s in Ioc (jumpEpoch J t (Fin.last (jumpCount J t))) t, d s ∂nnvolume) =
      ∫ s in Iic t, d s ∂nnvolume := by
  obtain ⟨hint, hsum⟩ := fold_jumpEpochs_to_end hJ t
    (fun a b ↦ IntegrableOn d (Ioc a b) nnvolume) (fun a b ↦ ∫ s in Ioc a b, d s ∂nnvolume)
    (by simp) (fun a b c hab hbc h1 h2 ↦ ⟨(Ioc_union_Ioc_eq_Ioc hab hbc) ▸ (h1.union h2), by
      rw [← setIntegral_union (disjoint_Ioc_self _ _ _) measurableSet_Ioc h1 h2,
        Ioc_union_Ioc_eq_Ioc hab hbc]⟩) h_sub h_last
  unfold IntegrableOn; rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; exact ⟨hint, hsum⟩

private lemma forAll_jumpEpochs_and_last {E : Type*} {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    (t : ℝ≥0) (P : ℝ≥0 → ℝ≥0 → Prop)
    (hp : ∀ (i : E) (a b : ℝ≥0), a ≤ b → b ≤ t → (∀ s ∈ Ico a b, J s = i) → P a b) :
    (∀ k : Fin (jumpCount J t), P (jumpEpoch J t k.castSucc) (jumpEpoch J t k.succ)) ∧
      P (jumpEpoch J t (Fin.last (jumpCount J t))) t :=
  ⟨fun k ↦ hp _ _ _ ((strictMono_jumpEpoch hJ).monotone (Fin.castSucc_le_succ k))
    (jumpEpoch_le hJ k.succ) fun _ hs ↦ hJ.eq_on_Ico_jumpEpoch k hs,
   hp _ _ _ (jumpEpoch_le hJ _) le_rfl fun _ hs ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hs.1, hs.2.le⟩⟩

private lemma intervalIntegrable_piecewise_jumpPath_of_continuousOn {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (g : E → ℝ → ℝ) {t : ℝ≥0}
    (hg : ∀ i : E, ContinuousOn (g i) (Icc (0 : ℝ) (t : ℝ))) :
    IntervalIntegrable (fun r : ℝ ↦ g (J r.toNNReal) r) volume 0 (t : ℝ) := by
  obtain ⟨h1, h2⟩ := forAll_jumpEpochs_and_last hJ t
    (fun a b ↦ IntervalIntegrable (fun r : ℝ ↦ g (J r.toNNReal) r) volume (a : ℝ) (b : ℝ))
    fun i a b hab hbt hc ↦ (intervalIntegrable_on_Ioo_congr (fun r : ℝ ↦ g (J r.toNNReal) r)
      (NNReal.coe_le_coe.mpr hab) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (NNReal.coe_le_coe.mpr hab)).mpr (((hg i).mono (Icc_subset_Icc a.coe_nonneg
          (NNReal.coe_le_coe.mpr hbt))).integrableOn_Icc.mono_set Ioc_subset_Icc_self))
      fun r hr ↦ by rw [hc r.toNNReal (toNNReal_mem_Ico_of_Ioo hr)]).1
  exact (integral_add_jumpEpochs hJ h1 h2).1

private lemma integrableOn_Iic_piecewise_jumpPath {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (d : E → ℝ≥0 → ℝ) (t : ℝ≥0)
    (hd : ∀ (i : E) (a b : ℝ≥0), a ≤ b → b ≤ t → IntegrableOn (d i) (Ioc a b) nnvolume) :
    IntegrableOn (fun s : ℝ≥0 ↦ d (J s) s) (Iic t) nnvolume := by
  obtain ⟨h1, h2⟩ := forAll_jumpEpochs_and_last hJ t
    (fun a b ↦ IntegrableOn (fun s : ℝ≥0 ↦ d (J s) s) (Ioc a b) nnvolume)
    fun i a b hab hbt hc ↦ (integrableOn_Ioc_of_eq_Ico (fun s : ℝ≥0 ↦ d (J s) s) a b
      (hd i a b hab hbt) fun s hs ↦ by rw [hc s hs]).1
  exact (setIntegral_Ioc_add_jumpEpochs hJ h1 h2).1

private lemma tendsto_finset_sum_rs {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end TelescopingAndSplitting

/-! ### 2. Pathwise `C¹` and Bounded-Variation Regime-Switching Itô Formulas -/

section PathwiseRegimeSwitchingIto

/-- **Fundamental Theorem of Calculus chain rule for `IsC12` along right-differentiable paths on
`[a, b] ⊆ [0, ∞)`**: if `0 ≤ a ≤ b`, `Z` is continuous on `[a, b]` and has derivative `Z' r`
within `Ici 0` for all `r ∈ [a, b]` with `Z'` continuous on `[a, b]`, then
`f b (Z b) - f a (Z a) = ∫ r in a..b, (∂₁ f(r, Z r) + ∂₂ f(r, Z r) Z' r)`. -/
theorem IsC12.comp_sub_eq_integral_of_hasDerivWithinAt_Ici {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    {Z Z' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hZ : ∀ r ∈ Icc a b, HasDerivWithinAt Z (Z' r) (Ici 0) r)
    (hZ' : ContinuousOn Z' (Icc a b)) :
    f b (Z b) - f a (Z a) =
      ∫ r in a..b, (partial1 f r (Z r) + partial2 f r (Z r) * Z' r) := by
  have hZ_cont : ContinuousOn Z (Icc a b) := fun r hr ↦
    (hZ r hr).continuousWithinAt.mono fun x hx ↦ ha.trans hx.1
  have hp_cont : ContinuousOn (fun r ↦ (r, Z r)) (Icc a b) :=
    continuousOn_id.prodMk hZ_cont
  have hint : IntervalIntegrable (fun r ↦ partial1 f r (Z r) + partial2 f r (Z r) * Z' r)
      volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((((hf.isC11.continuous_partial1.comp_continuousOn hp_cont).add
        ((hf.isC11.continuous_partial2.comp_continuousOn hp_cont).mul
          hZ')).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  have hf_cont : ContinuousOn (fun r ↦ f r (Z r)) (Icc a b) :=
    hf.isC00.comp_continuousOn hp_cont
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf_cont
    (fun r hr ↦ ?_) hint).symm
  exact hf.isC11.hasDerivAt_comp
    ((hZ r (Ioo_subset_Icc_self hr)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hr.1)))

/-- **Theorem 2.3 (right-differentiable `C¹` driver on `[0, t]`)**:
regime-switching chain rule for `f_i ∈ 𝒞^{1,2}`, a càdlàg jump path `J`, and a path `Z : ℝ≥0 → ℝ`
differentiable within `Ici 0` on `[0, t]` with continuous derivative `Z'`. -/
theorem regimeSwitching_ito_formula_of_hasDerivWithinAt {E : Type*} {f : E → ℝ → ℝ → ℝ}
    (hf : ∀ i : E, IsC12 (f i)) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {Z : ℝ≥0 → ℝ} {Z' : ℝ → ℝ} {t : ℝ≥0}
    (hZ : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), HasDerivWithinAt (fun u : ℝ ↦ Z u.toNNReal) (Z' r) (Ici 0) r)
    (hZ' : ContinuousOn Z' (Icc (0 : ℝ) (t : ℝ))) :
    f (J t) (t : ℝ) (Z t) - f (J 0) 0 (Z 0) =
      (∫ r in (0 : ℝ)..(t : ℝ), (partial1 (f (J r.toNNReal)) r (Z r.toNNReal) +
        partial2 (f (J r.toNNReal)) r (Z r.toNNReal) * Z' r)) +
      ∑ s ∈ jumpTimesFinset J t, (f (J s) (s : ℝ) (Z s) - f (jumpLeftLimit J s) (s : ℝ) (Z s)) := by
  let Zr : ℝ → ℝ := fun r ↦ Z r.toNNReal
  let g : ℝ → ℝ := fun r ↦
    partial1 (f (J r.toNNReal)) r (Zr r) + partial2 (f (J r.toNNReal)) r (Zr r) * Z' r
  have hZr_cont : ContinuousOn Zr (Icc (0 : ℝ) (t : ℝ)) :=
    fun r hr ↦ (hZ r hr).continuousWithinAt.mono fun x hx ↦ hx.1
  obtain ⟨hsub, hlast⟩ := forAll_jumpEpochs_and_last hJ t
    (fun a b ↦ IntervalIntegrable g volume (a : ℝ) (b : ℝ) ∧
      f (J a) (b : ℝ) (Z b) - f (J a) (a : ℝ) (Z a) = ∫ r in (a : ℝ)..(b : ℝ), g r)
    fun i a b hab hbt hconst ↦ by
      have hab_r : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
      have hsub := Icc_subset_Icc a.coe_nonneg (NNReal.coe_le_coe.mpr hbt)
      let hp := continuousOn_id.prodMk (hZr_cont.mono hsub)
      have hint_i : IntervalIntegrable
          (fun r ↦ partial1 (f i) r (Zr r) + partial2 (f i) r (Zr r) * Z' r) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_r).mpr
          ((((hf i).isC11.continuous_partial1.comp_continuousOn hp).add
            (((hf i).isC11.continuous_partial2.comp_continuousOn hp).mul
              (hZ'.mono hsub))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      obtain ⟨hint_g, heq_int⟩ := intervalIntegrable_on_Ioo_congr g hab_r hint_i
        fun r hr ↦ by dsimp only [g]; rw [hconst r.toNNReal (toNNReal_mem_Ico_of_Ioo hr)]
      refine ⟨hint_g, ?_⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hftc := (hf i).comp_sub_eq_integral_of_hasDerivWithinAt_Ici (Z := Zr) (Z' := Z')
          a.coe_nonneg hab_r (fun r hr ↦ hZ r (hsub hr)) (hZ'.mono hsub)
        dsimp only [Zr] at hftc; rw [Real.toNNReal_coe, Real.toNNReal_coe] at hftc
        rw [hconst a ⟨le_rfl, hlt⟩]; exact hftc.trans heq_int.symm
  obtain ⟨_, hsum_int⟩ := integral_add_jumpEpochs hJ (fun k ↦ (hsub k).1) hlast.1
  rw [regimeSwitching_telescoping hJ Z f t]; simp_rw [fun k ↦ (hsub k).2, hlast.2]; rw [hsum_int]

/-- **Theorem 2.3 (`C¹` driver version)**: regime-switching chain rule for
`f_i ∈ 𝒞^{1,2}`, a càdlàg jump path `J`, and a path `Z : ℝ≥0 → ℝ` differentiable on `[0, t]` with
continuous derivative `Z'`. -/
theorem regimeSwitching_ito_formula_of_hasDerivAt {E : Type*} {f : E → ℝ → ℝ → ℝ}
    (hf : ∀ i : E, IsC12 (f i)) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {Z : ℝ≥0 → ℝ} {Z' : ℝ → ℝ} {t : ℝ≥0}
    (hZ : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), HasDerivAt (fun u : ℝ ↦ Z u.toNNReal) (Z' r) r)
    (hZ' : ContinuousOn Z' (Icc (0 : ℝ) (t : ℝ))) :
    f (J t) (t : ℝ) (Z t) - f (J 0) 0 (Z 0) =
      (∫ r in (0 : ℝ)..(t : ℝ), (partial1 (f (J r.toNNReal)) r (Z r.toNNReal) +
        partial2 (f (J r.toNNReal)) r (Z r.toNNReal) * Z' r)) +
      ∑ s ∈ jumpTimesFinset J t, (f (J s) (s : ℝ) (Z s) - f (jumpLeftLimit J s) (s : ℝ) (Z s)) :=
  regimeSwitching_ito_formula_of_hasDerivWithinAt hf hJ
    (fun r hr ↦ (hZ r hr).hasDerivWithinAt) hZ'

/-- Corollary of `regimeSwitching_ito_formula_of_hasDerivAt` written with `deriv`. -/
theorem regimeSwitching_ito_formula_of_differentiable {E : Type*} {f : E → ℝ → ℝ → ℝ}
    (hf : ∀ i : E, IsC12 (f i)) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {Z : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hZ : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), DifferentiableAt ℝ (fun u : ℝ ↦ Z u.toNNReal) r)
    (hZ' : ContinuousOn (deriv (fun u : ℝ ↦ Z u.toNNReal)) (Icc (0 : ℝ) (t : ℝ))) :
    f (J t) (t : ℝ) (Z t) - f (J 0) 0 (Z 0) =
      (∫ r in (0 : ℝ)..(t : ℝ), (partial1 (f (J r.toNNReal)) r (Z r.toNNReal) +
        partial2 (f (J r.toNNReal)) r (Z r.toNNReal) * deriv (fun u : ℝ ↦ Z u.toNNReal) r)) +
      ∑ s ∈ jumpTimesFinset J t, (f (J s) (s : ℝ) (Z s) - f (jumpLeftLimit J s) (s : ℝ) (Z s)) :=
  regimeSwitching_ito_formula_of_hasDerivAt hf hJ (fun r hr ↦ (hZ r hr).hasDerivAt) hZ'

/-- **Theorem 2.3 (Eq. (2.4) for continuous bounded-variation drivers)**:
for `f_i ∈ 𝒞^{1,2}`, a càdlàg jump path `J`, and a continuous bounded-variation path `Z` on
`[0, t]`, `f_{J_t}(t, Z_t) - f_{J_0}(0, Z_0)` equals
`∫_0^t ∂₁ f_{J_s}(s, Z_s) ds + ∫_0^t ∂₂ f_{J_{s-}}(s, Z_s) dZ_s + ∑_{s ≤ t} Δ f_{J_s}(s, Z_s)`
in terms of `riemannStieltjesBVIntegral`. -/
theorem regimeSwitching_ito_bv_stieltjes {E : Type*} {f : E → ℝ → ℝ → ℝ}
    (hf : ∀ i : E, IsC12 (f i)) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {Z : ℝ → ℝ} {t : ℝ≥0} (hZ_cont : ContinuousOn Z (Icc (0 : ℝ) (t : ℝ)))
    (hZ_bv : BoundedVariationOn Z (Icc (0 : ℝ) (t : ℝ))) :
    f (J t) (t : ℝ) (Z t) - f (J 0) 0 (Z 0) =
      (∫ r in (0 : ℝ)..(t : ℝ), partial1 (f (J r.toNNReal)) r (Z r)) +
      riemannStieltjesBVIntegral
        (fun r ↦ partial2 (f (jumpLeftLimit J r.toNNReal)) r (Z r)) Z 0 (t : ℝ) +
      ∑ s ∈ jumpTimesFinset J t, (f (J s) (s : ℝ) (Z s) - f (jumpLeftLimit J s) (s : ℝ) (Z s)) := by
  let g1 : ℝ → ℝ := fun r ↦ partial1 (f (J r.toNNReal)) r (Z r)
  let g2 : ℝ → ℝ := fun r ↦ partial2 (f (jumpLeftLimit J r.toNNReal)) r (Z r)
  let Vp := jordanPosStieltjes Z 0 (t : ℝ) t.coe_nonneg hZ_cont hZ_bv
  let Vn := jordanNegStieltjes Z 0 (t : ℝ) t.coe_nonneg hZ_cont hZ_bv
  obtain ⟨hsub, hlast⟩ := forAll_jumpEpochs_and_last hJ t
    (fun a b ↦ (IntervalIntegrable g1 volume (a : ℝ) (b : ℝ) ∧
        IntegrableOn g2 (Ioc (a : ℝ) (b : ℝ)) Vp.measure ∧
        IntegrableOn g2 (Ioc (a : ℝ) (b : ℝ)) Vn.measure) ∧
      f (J a) (b : ℝ) (Z b) - f (J a) (a : ℝ) (Z a) =
        (∫ r in (a : ℝ)..(b : ℝ), g1 r) +
          ((∫ r in Ioc (a : ℝ) (b : ℝ), g2 r ∂Vp.measure) -
            ∫ r in Ioc (a : ℝ) (b : ℝ), g2 r ∂Vn.measure))
    fun i a b hab hbt hconst ↦ by
      have hab_r : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
      have hbt_r : (b : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hbt
      have hsub := Icc_subset_Icc a.coe_nonneg hbt_r
      have hint_i : IntervalIntegrable (fun r ↦ partial1 (f i) r (Z r)) volume (a : ℝ) (b : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_r).mpr
          (((hf i).isC11.continuous_partial1.comp_continuousOn
            (continuousOn_id.prodMk (hZ_cont.mono hsub))).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
      obtain ⟨hint_g1, heq_g1⟩ := intervalIntegrable_on_Ioo_congr g1 hab_r hint_i fun r hr ↦ by
        dsimp only [g1]; rw [hconst r.toNNReal (toNNReal_mem_Ico_of_Ioo hr)]
      have hcont2 : ContinuousOn (fun r ↦ partial2 (f (J a)) r (Z r)) (Icc (a : ℝ) (b : ℝ)) :=
        (hf (J a)).isC11.continuous_partial2.comp_continuousOn
          (continuousOn_id.prodMk (hZ_cont.mono hsub))
      have hcongr_Ioc : EqOn g2 (fun r ↦ partial2 (f (J a)) r (Z r)) (Ioc (a : ℝ) (b : ℝ)) := by
        intro r hr
        have hr_gt : a < r.toNNReal := (Real.lt_toNNReal_iff_coe_lt).mpr hr.1
        have hr_le : r.toNNReal ≤ b := (Real.toNNReal_le_iff_le_coe).mpr hr.2
        have hll : jumpLeftLimit J r.toNNReal = J a :=
          jumpLeftLimit_eq_of_const_on_Ioo hr_gt fun u hu ↦
            (hconst u ⟨hu.1.le, hu.2.trans_le hr_le⟩).trans
              (hconst a ⟨le_rfl, hr_gt.trans_le hr_le⟩).symm
        dsimp only [g2]; rw [hll]
      have hint_vp : IntegrableOn g2 (Ioc (a : ℝ) (b : ℝ)) Vp.measure :=
        ((hcont2.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
          hcongr_Ioc.symm measurableSet_Ioc
      have hint_vn : IntegrableOn g2 (Ioc (a : ℝ) (b : ℝ)) Vn.measure :=
        ((hcont2.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
          hcongr_Ioc.symm measurableSet_Ioc
      refine ⟨⟨hint_g1, hint_vp, hint_vn⟩, ?_⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have heq_g2 : (∫ r in Ioc (a : ℝ) (b : ℝ), g2 r ∂Vp.measure) -
            (∫ r in Ioc (a : ℝ) (b : ℝ), g2 r ∂Vn.measure) =
            riemannStieltjesBVIntegral (fun r ↦ partial2 (f (J a)) r (Z r)) Z (a : ℝ) (b : ℝ) := by
          rw [riemannStieltjesBVIntegral_eq_setIntegral_sub t.coe_nonneg hab_r a.coe_nonneg hbt_r
            hZ_cont hZ_bv]
          congr 1 <;> exact setIntegral_congr_fun measurableSet_Ioc hcongr_Ioc
        have hbv_i := tendsto_spacetime_bv_isC12 hab_r (hZ_cont.mono hsub) (hZ_bv.mono hsub)
          (uniformGridIcc_mono hab_r) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
          (fun m k ↦ (uniformGridIcc_step a b m k).le) (tendsto_uniformGridIcc_mesh a b)
          (hf (J a))
        have hrs_i := tendsto_riemannStieltjesBVIntegral_of_continuousOn hab_r hcont2
          (hZ_cont.mono hsub) (hZ_bv.mono hsub)
          (uniformGridIcc_mono hab_r) (uniformGridIcc_zero a b) (uniformGridIcc_last a b)
          (fun m k ↦ (uniformGridIcc_step a b m k).le) (tendsto_uniformGridIcc_mesh a b)
        have hval := tendsto_nhds_unique hbv_i hrs_i
        rw [hconst a ⟨le_rfl, hlt⟩] at hval
        rw [← heq_g1] at hval; rw [heq_g2, hconst a ⟨le_rfl, hlt⟩]; linarith
  obtain ⟨_, hsum_g1⟩ := integral_add_jumpEpochs hJ (fun k ↦ (hsub k).1.1) hlast.1.1
  have hfold_st (V : StieltjesFunction ℝ)
      (hV_sub : ∀ k : Fin (jumpCount J t),
        IntegrableOn g2 (Ioc (jumpEpoch J t k.castSucc : ℝ) (jumpEpoch J t k.succ : ℝ)) V.measure)
      (hV_last : IntegrableOn g2
        (Ioc (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ) (t : ℝ)) V.measure) :
      (∑ k : Fin (jumpCount J t),
        ∫ r in Ioc (jumpEpoch J t k.castSucc : ℝ) (jumpEpoch J t k.succ : ℝ), g2 r ∂V.measure) +
      (∫ r in Ioc (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ) (t : ℝ), g2 r ∂V.measure) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), g2 r ∂V.measure := by
    simpa only [NNReal.coe_zero] using (fold_jumpEpochs_to_end hJ t
      (fun u v ↦ IntegrableOn g2 (Ioc (u : ℝ) (v : ℝ)) V.measure)
      (fun u v ↦ ∫ r in Ioc (u : ℝ) (v : ℝ), g2 r ∂V.measure)
      (by simp)
      (fun u v w huv hvw h1 h2 ↦
        ⟨(Ioc_union_Ioc_eq_Ioc (NNReal.coe_le_coe.mpr huv) (NNReal.coe_le_coe.mpr hvw)) ▸
          (h1.union h2), by
          rw [← setIntegral_union (disjoint_Ioc_self _ _ _) measurableSet_Ioc h1 h2,
            Ioc_union_Ioc_eq_Ioc (NNReal.coe_le_coe.mpr huv) (NNReal.coe_le_coe.mpr hvw)]⟩)
      hV_sub hV_last).2
  have hsum_vp := hfold_st Vp (fun k ↦ (hsub k).1.2.1) hlast.1.2.1
  have hsum_vn := hfold_st Vn (fun k ↦ (hsub k).1.2.2) hlast.1.2.2
  rw [riemannStieltjesBVIntegral_def, dite_eq_left t.coe_nonneg, riemannStieltjesBVIntegralOn_def,
    dite_eq_left ⟨hZ_cont, hZ_bv⟩, Finset.sum_sub_distrib]
  have htel := regimeSwitching_telescoping hJ (fun u ↦ Z (u : ℝ)) f t
  rw [NNReal.coe_zero] at htel
  simp_rw [fun k ↦ (hsub k).2, hlast.2, Finset.sum_add_distrib] at htel
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htel
  dsimp only [g1, g2, Vp, Vn] at hsum_g1 hsum_vp hsum_vn htel ⊢
  linarith [htel, hsum_g1, hsum_vp, hsum_vn]

/-- **Theorem 2.3 (continuous bounded-variation driver)**: along vanishing-mesh
monotone partitions of each jump-free subinterval `[t_k, t_{k+1}]` and `[t_{N_t}, t]`, the spatial
Riemann--Stieltjes sums of `∂₂ f_{J_s}(s, Z_s)` converge to
`f_{J_t}(t, Z_t) - f_{J_0}(0, Z_0) - ∫_0^t ∂₁ f_{J_s}(s, Z_s) ds - ∑_{s ≤ t} Δ f_{J_s}(s, Z_s)`. -/
theorem regimeSwitching_ito_bv_pathwise {E : Type*} {f : E → ℝ → ℝ → ℝ}
    (hf : ∀ i : E, IsC12 (f i)) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {Z : ℝ → ℝ} {t : ℝ≥0} (hZ_cont : ContinuousOn Z (Icc (0 : ℝ) (t : ℝ)))
    (hZ_bv : BoundedVariationOn Z (Icc (0 : ℝ) (t : ℝ)))
    {κ : Type*} {l : Filter κ}
    {N : Fin (jumpCount J t) → κ → ℕ}
    {τ : ∀ k : Fin (jumpCount J t), ∀ m, Fin (N k m + 1) → ℝ}
    (hτ_mono : ∀ k m, Monotone (τ k m))
    (hτ_zero : ∀ k m, τ k m 0 = (jumpEpoch J t k.castSucc : ℝ))
    (hτ_last : ∀ k m, τ k m (Fin.last (N k m)) = (jumpEpoch J t k.succ : ℝ))
    {δ : Fin (jumpCount J t) → κ → ℝ}
    (hmesh : ∀ k m (i : Fin (N k m)), τ k m i.succ - τ k m i.castSucc ≤ δ k m)
    (hδ : ∀ k, Tendsto (δ k) l (𝓝 0))
    {N_last : κ → ℕ} {τ_last : ∀ m, Fin (N_last m + 1) → ℝ}
    (hτl_mono : ∀ m, Monotone (τ_last m))
    (hτl_zero : ∀ m, τ_last m 0 = (jumpEpoch J t (Fin.last (jumpCount J t)) : ℝ))
    (hτl_last : ∀ m, τ_last m (Fin.last (N_last m)) = (t : ℝ))
    {δ_last : κ → ℝ}
    (hmeshl : ∀ m (i : Fin (N_last m)), τ_last m i.succ - τ_last m i.castSucc ≤ δ_last m)
    (hδl : Tendsto δ_last l (𝓝 0)) :
    Tendsto (fun m ↦
      (∑ k : Fin (jumpCount J t), ∑ i : Fin (N k m),
        partial2 (f (J (jumpEpoch J t k.castSucc))) (τ k m i.castSucc) (Z (τ k m i.castSucc)) *
          (Z (τ k m i.succ) - Z (τ k m i.castSucc))) +
      ∑ i : Fin (N_last m),
        partial2 (f (J (jumpEpoch J t (Fin.last (jumpCount J t)))))
          (τ_last m i.castSucc) (Z (τ_last m i.castSucc)) *
          (Z (τ_last m i.succ) - Z (τ_last m i.castSucc))) l
      (𝓝 (f (J t) (t : ℝ) (Z t) - f (J 0) 0 (Z 0) -
        (∫ r in (0 : ℝ)..(t : ℝ), partial1 (f (J r.toNNReal)) r (Z r)) -
        ∑ s ∈ jumpTimesFinset J t,
          (f (J s) (s : ℝ) (Z s) - f (jumpLeftLimit J s) (s : ℝ) (Z s)))) := by
  classical
  let g1 : ℝ → ℝ := fun r ↦ partial1 (f (J r.toNNReal)) r (Z r)
  obtain ⟨hsub_int, hlast_int⟩ := forAll_jumpEpochs_and_last hJ t
    (fun a b ↦ IntervalIntegrable g1 volume (a : ℝ) (b : ℝ) ∧
      ∫ r in (a : ℝ)..(b : ℝ), g1 r = ∫ r in (a : ℝ)..(b : ℝ), partial1 (f (J a)) r (Z r))
    fun i a b hab hbt hconst ↦ by
      have hab_r : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
      have hint_i : IntervalIntegrable (fun r ↦ partial1 (f i) r (Z r)) volume (a : ℝ) (b : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab_r).mpr
          (((hf i).isC11.continuous_partial1.comp_continuousOn (continuousOn_id.prodMk
            (hZ_cont.mono (Icc_subset_Icc a.coe_nonneg
              (NNReal.coe_le_coe.mpr hbt))))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      obtain ⟨h1, h2⟩ := intervalIntegrable_on_Ioo_congr g1 hab_r hint_i fun r hr ↦ by
        dsimp only [g1]; rw [hconst r.toNNReal (toNNReal_mem_Ico_of_Ioo hr)]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ⟨h1, by simp⟩
      · rw [hconst a ⟨le_rfl, hlt⟩]; exact ⟨h1, h2⟩
  obtain ⟨_, hsum_g1⟩ := integral_add_jumpEpochs hJ (fun k ↦ (hsub_int k).1) hlast_int.1
  have hbv_sub {a b : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t) {M : κ → ℕ}
      {σp : ∀ m, Fin (M m + 1) → ℝ} (hm : ∀ m, Monotone (σp m)) (h0 : ∀ m, σp m 0 = a)
      (hl : ∀ m, σp m (Fin.last (M m)) = b) {d : κ → ℝ}
      (hms : ∀ m (i : Fin (M m)), σp m i.succ - σp m i.castSucc ≤ d m) (hd : Tendsto d l (𝓝 0))
      (heq : ∫ r in (a : ℝ)..(b : ℝ), g1 r =
        ∫ r in (a : ℝ)..(b : ℝ), partial1 (f (J a)) r (Z r)) := by
    have hsub := Icc_subset_Icc a.coe_nonneg (NNReal.coe_le_coe.mpr hbt)
    have h := tendsto_spacetime_bv_isC12 (NNReal.coe_le_coe.mpr hab) (hZ_cont.mono hsub)
      (hZ_bv.mono hsub) hm h0 hl hms hd (hf (J a))
    rwa [← heq] at h
  convert (tendsto_finset_sum_rs Finset.univ fun k _ ↦
    hbv_sub ((strictMono_jumpEpoch hJ).monotone (Fin.castSucc_le_succ k)) (jumpEpoch_le hJ k.succ)
      (hτ_mono k) (hτ_zero k) (hτ_last k) (hmesh k) (hδ k) (hsub_int k).2).add
    (hbv_sub (jumpEpoch_le hJ (Fin.last (jumpCount J t))) le_rfl
      hτl_mono hτl_zero hτl_last hmeshl hδl hlast_int.2) using 2
  have htel := regimeSwitching_telescoping hJ (fun u ↦ Z (u : ℝ)) f t
  rw [NNReal.coe_zero] at htel; dsimp only [g1] at hsum_g1 ⊢
  simp_rw [Finset.sum_sub_distrib] at htel ⊢; linarith [hsum_g1, htel]

end PathwiseRegimeSwitchingIto

/-! ### 3. Brownian Itô Process Regime-Switching Itô Formula (Theorem 2.3) -/

section BrownianRegimeSwitchingIto

private def qnn (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

private lemma integrableOn_Iic_iff_Ioc_rs {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn g (Iic t) nnvolume ↔ IntegrableOn g (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, ← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc_rs {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, g s ∂nnvolume = ∫ s in Ioc 0 t, g s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Ioc_nnvolume_sub {g : ℝ≥0 → ℝ} {a b v : ℝ≥0} (hab : a ≤ b) (hbv : b ≤ v)
    (hg : IntegrableOn g (Iic v) nnvolume) :
    ∫ s in Ioc a b, g s ∂nnvolume =
      (∫ s in Iic b, g s ∂nnvolume) - ∫ s in Iic a, g s ∂nnvolume := by
  rw [integral_Iic_eq_Ioc_rs, integral_Iic_eq_Ioc_rs, ← Ioc_union_Ioc_eq_Ioc zero_le hab,
    setIntegral_union (disjoint_Ioc_self _ _ _) measurableSet_Ioc
      ((hg.mono_set (Iic_subset_Iic.mpr (hab.trans hbv))).mono_set Ioc_subset_Iic_self)
      ((hg.mono_set (Iic_subset_Iic.mpr hbv)).mono_set Ioc_subset_Iic_self)]; ring

private lemma integrableOn_isC12_drift_rs {f : ℝ → ℝ → ℝ} (hf : IsC12 f)
    {x b σ : ℝ≥0 → ℝ} (hx : Continuous x) {t : ℝ≥0}
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : IntegrableOn (fun s ↦ (σ s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s : ℝ≥0 ↦ partial1 f s (x s) + partial2 f s (x s) * b s +
      (1 / 2) * partial22 f s (x s) * (σ s) ^ 2) (Iic t) nnvolume := by
  have hsub : ∀ s ∈ Iic t, s ∈ Icc (0 : ℝ≥0) t := fun _ hs ↦ ⟨zero_le, hs⟩
  have hmul_cont {g w : ℝ≥0 → ℝ} (hg : Continuous g) (hw : IntegrableOn w (Iic t) nnvolume) :
      IntegrableOn (fun s ↦ g s * w s) (Iic t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 t))
    refine Integrable.mono' (hw.norm.const_mul (max C 0))
      (((hg.continuousOn.mono hsub).aestronglyMeasurable measurableSet_Iic).mul
        hw.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
      ((by simpa [Real.norm_eq_abs] using hC s (hsub s hs) : |g s| ≤ C).trans (le_max_left C 0))
      (abs_nonneg _)
  have hI0 := hmul_cont (hf.isC11.continuous_partial1.comp (NNReal.continuous_coe.prodMk hx))
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
  have hI1 := hmul_cont (hf.isC11.continuous_partial2.comp (NNReal.continuous_coe.prodMk hx)) hb
  have hI2 := hmul_cont ((continuous_const : Continuous fun _ : ℝ≥0 ↦ (1 / 2 : ℝ)).mul
    (hf.continuous_partial22.comp (NNReal.continuous_coe.prodMk hx)))
    ((integrableOn_Iic_iff_Ioc_rs t).mpr hσ)
  convert (hI0.add hI1).add hI2 using 1; ext s; simp [mul_one]

private lemma localItoIntegral_sub_eq_of_const_regime_ae {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H Hi : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H)
    (hHi : LocallyBrownianIntegrable ℱ P Hi) {J : ℝ≥0 → Ω → E} {i : E}
    (h_eq : ∀ᵐ ω ∂P, ∀ s, J s ω = i → H s ω = Hi s ω) {a b : ℝ≥0} (hab : a ≤ b) :
    ∀ᵐ ω ∂P, (∀ s ∈ Ioc a b, J s ω = i) →
      hW.localItoIntegral H b ω - hW.localItoIntegral H a ω =
        hW.localItoIntegral Hi b ω - hW.localItoIntegral Hi a ω := by
  let D : ℝ≥0 → Ω → ℝ := H - Hi
  have hD : LocallyBrownianIntegrable ℱ P D := hH.sub hHi
  let K : ℝ≥0 → Ω → ℝ :=
    (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : WithTop ℝ≥0) ≤ (b : WithTop ℝ≥0) then D t ω else 0) -
      fun (t : ℝ≥0) (ω : Ω) ↦ if (t : WithTop ℝ≥0) ≤ (a : WithTop ℝ≥0) then D t ω else 0
  have hK : LocallyBrownianIntegrable ℱ P K :=
    (hD.ite_le (isStoppingTime_const ℱ b)).sub (hD.ite_le (isStoppingTime_const ℱ a))
  filter_upwards [h_eq, hW.localItoIntegral_eq_zero_on_event_ae hc hK b,
    (hW.localItoIntegral_sub_indist hc (hD.ite_le (isStoppingTime_const ℱ b))
      (hD.ite_le (isStoppingTime_const ℱ a))).ae_eq_eval b,
    (hW.localItoIntegral_ite_le_indist hc hD (isStoppingTime_const ℱ b)).ae_eq_eval b,
    (hW.localItoIntegral_ite_le_indist hc hD (isStoppingTime_const ℱ a)).ae_eq_eval b,
    (hW.localItoIntegral_sub_indist hc hH hHi).ae_eq_eval b,
    (hW.localItoIntegral_sub_indist hc hH hHi).ae_eq_eval a]
    with ω heq_ω hz hsub_K hb_eq ha_eq hD_b hD_a hJ_const
  have hK0 : hW.localItoIntegral K b ω = 0 := hz fun s hs ↦ by
    dsimp only [K, Pi.sub_apply, D]; simp only [WithTop.coe_le_coe]
    by_cases hsa : s ≤ a
    · rw [ite_eq_left (hsa.trans hab), ite_eq_left hsa, sub_self]
    · rw [ite_eq_left hs.2, ite_eq_right hsa, sub_zero,
        heq_ω s (hJ_const s ⟨lt_of_not_ge hsa, hs.2⟩), sub_self]
  have h1 := hsub_K; dsimp only [Pi.sub_apply] at h1; rw [hK0, hb_eq, ha_eq] at h1
  simp only [stoppedProcess, ← WithTop.coe_min, min_eq_left le_rfl, min_eq_right hab] at h1
  change 0 = hW.localItoIntegral D b ω - hW.localItoIntegral D a ω at h1
  have hbD := hD_b; have haD := hD_a; dsimp only [D, Pi.sub_apply] at hbD haD; linarith

private lemma exists_qnn_btwn {x y : ℝ≥0} (hxy : x < y) : ∃ q : ℚ, x < qnn q ∧ qnn q < y := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hxy)
  refine ⟨q, ?_, ?_⟩ <;> dsimp only [qnn] <;>
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (x.coe_nonneg.trans hq1.le)] <;> assumption

private lemma tendsto_qnn_of_one_div {s : ℕ → ℚ} {w : ℝ≥0}
    (hb : ∀ m : ℕ, ‖(qnn (s m) : ℝ) - (w : ℝ)‖ ≤ 1 / ((m : ℝ) + 1)) :
    Tendsto (fun m ↦ qnn (s m)) atTop (𝓝 w) := by
  rw [← NNReal.tendsto_coe, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hb
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma exists_rat_seq_tendsto_gt {u v : ℝ≥0} (huv : u < v) :
    ∃ a : ℕ → ℚ, (∀ m, u < qnn (a m) ∧ qnn (a m) < v) ∧
      Tendsto (fun m ↦ qnn (a m)) atTop (𝓝 u) := by
  choose a ha using fun m : ℕ ↦ exists_qnn_btwn
    (lt_min huv (lt_add_of_pos_right u (by positivity : (0 : ℝ≥0) < 1 / ((m : ℝ≥0) + 1))))
  refine ⟨a, fun m ↦ ⟨(ha m).1, lt_of_lt_of_le (ha m).2 (min_le_left _ _)⟩,
    tendsto_qnn_of_one_div fun m ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ha m).1.le))]
  have hle := NNReal.coe_le_coe.mpr ((ha m).2.le.trans (min_le_right _ _))
  push_cast at hle; rw [one_div] at hle ⊢; linarith

private lemma exists_rat_seq_tendsto_lt {u v : ℝ≥0} (huv : u < v) :
    ∃ b : ℕ → ℚ, (∀ m, u < qnn (b m) ∧ qnn (b m) < v) ∧
      Tendsto (fun m ↦ qnn (b m)) atTop (𝓝 v) := by
  choose b hb using fun m : ℕ ↦ exists_qnn_btwn (max_lt huv
    (tsub_lt_self (lt_of_le_of_lt zero_le huv) (by positivity : (0 : ℝ≥0) < 1 / ((m : ℝ≥0) + 1))))
  refine ⟨b, fun m ↦ ⟨lt_of_le_of_lt (le_max_left u _) (hb m).1, (hb m).2⟩,
    tendsto_qnn_of_one_div fun m ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (hb m).2.le)), neg_sub]
  have hle' := NNReal.coe_le_coe.mpr (tsub_le_iff_right.mp ((le_max_right u _).trans (hb m).1.le))
  push_cast at hle'; rw [one_div] at hle' ⊢; linarith

/-- Canonical raw-filtration predictable left-limit regularization of a jump process
`J : ℝ≥0 → Ω → E`, defined via `predictableLeftSample` under the discrete topology on `E`. -/
def predictableJumpLeftLimit {Ω E : Type*} [Nonempty E]
    (J : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  @predictableLeftSample Ω E (⊥ : TopologicalSpace E) _ J t ω

/-- On any càdlàg jump sample path `s ↦ J s ω`, `predictableJumpLeftLimit J t ω` agrees
pointwise with `jumpLeftLimit (fun s ↦ J s ω) t` for all `t ≥ 0`. -/
theorem predictableJumpLeftLimit_eq_jumpLeftLimit {Ω E : Type*} [Nonempty E]
    {J : ℝ≥0 → Ω → E} {ω : Ω} (hJ : IsCadlagJumpPath (fun s ↦ J s ω)) (t : ℝ≥0) :
    predictableJumpLeftLimit J t ω = jumpLeftLimit (fun s ↦ J s ω) t := by
  let : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · have hconst : (fun n : ℕ ↦
        J (((⌈(0 : ℝ≥0) * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)) ω) =
        fun _ ↦ J 0 ω := by ext n; simp
    rw [predictableJumpLeftLimit, predictableLeftSample_apply, hconst,
      tendsto_const_nhds.limUnder_eq, jumpLeftLimit_zero]
  · have ht : 0 < t := pos_iff_ne_zero.mpr ht0
    obtain ⟨δ, hδ, hconst⟩ := jumpLeftLimit_spec hJ ht
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 : ℝ) / (δ : ℝ))
    have hev : ∀ᶠ n : ℕ in atTop,
        J (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)) ω =
          jumpLeftLimit (fun s ↦ J s ω) t := by
      refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ hconst _ ?_ ?_⟩
      · have hn_pos : (0 : ℝ≥0) < n + 1 := by positivity
        have hc : 1 ≤ ⌈t * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht hn_pos)
        rw [div_lt_iff₀ hn_pos]
        exact ((Nat.ceil_eq_iff (by omega : ⌈t * (n + 1)⌉₊ ≠ 0)).mp rfl).1
      · have hn_pos : (0 : ℝ≥0) < n + 1 := by positivity
        have hc : 1 ≤ ⌈t * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht hn_pos)
        have hle : t ≤ (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)) + 1 / (n + 1) := by
          rw [← add_div, le_div_iff₀ hn_pos]
          have hcast : (((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1) = (⌈t * (n + 1)⌉₊ : ℝ≥0) := by
            exact_mod_cast Nat.sub_add_cancel hc
          rw [hcast]
          exact ((Nat.ceil_eq_iff (by omega : ⌈t * (n + 1)⌉₊ ≠ 0)).mp rfl).2
        have h1_lt : (1 : ℝ≥0) / (n + 1) < δ := by
          rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add,
            NNReal.coe_natCast, NNReal.coe_one, div_lt_iff₀ (by positivity), mul_comm]
          exact (div_lt_iff₀ (NNReal.coe_pos.mpr hδ)).mp
            (hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hn))
        exact hle.trans_lt (add_lt_add_right h1_lt _)
    rw [predictableJumpLeftLimit, predictableLeftSample_apply]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq

/-- Predictable measurability of the level sets of `predictableJumpLeftLimit J` for any
adapted process `J : ℝ≥0 → Ω → E` in a countable state space `E`. -/
theorem measurableSet_predictable_predictableJumpLeftLimit_eq {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [Countable E] [Nonempty E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {J : ℝ≥0 → Ω → E} (hJ_ad : Adapted ℱ J) (i : E) :
    MeasurableSet[ℱ.predictable]
      {p : ℝ≥0 × Ω | predictableJumpLeftLimit J p.1 p.2 = i} := by
  let g (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)
  have hB : ∀ (n : ℕ) (j : E),
      MeasurableSet[ℱ.predictable] ((fun p : ℝ≥0 × Ω ↦ J (g n p.1) p.2) ⁻¹' {j}) := by
    intro n j
    rw [show (fun p : ℝ≥0 × Ω ↦ J (g n p.1) p.2) ⁻¹' {j} =
        ({0} ×ˢ (J 0 ⁻¹' {j})) ∪ ⋃ k : ℕ,
          Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1)) ×ˢ (J (k / (n + 1)) ⁻¹' {j}) by
      ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_iUnion, g]
      constructor
      · intro hp; by_cases ht : p.1 = 0
        · exact Or.inl ⟨ht, by simpa [ht] using hp⟩
        · have hn : (0 : ℝ≥0) < n + 1 := by positivity
          have hc_pos : 1 ≤ ⌈p.1 * (n + 1)⌉₊ :=
            Nat.one_le_ceil_iff.mpr (mul_pos (pos_iff_ne_zero.mpr ht) hn)
          refine Or.inr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_, hp⟩
          rw [Set.mem_Ioc, div_lt_iff₀ hn, le_div_iff₀ hn]
          have hsub_add : (((⌈p.1 * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1) = (⌈p.1 * (n + 1)⌉₊ : ℝ≥0) := by
            exact_mod_cast Nat.sub_add_cancel hc_pos
          have hceil := (Nat.ceil_eq_iff (by omega : ⌈p.1 * (n + 1)⌉₊ ≠ 0)).mp rfl
          refine ⟨hceil.1, ?_⟩
          rw [Nat.cast_add, Nat.cast_one, hsub_add]; exact hceil.2
      · rintro (⟨ht, hp⟩ | ⟨k, ht, hp⟩)
        · simpa [ht] using hp
        · have hn : (0 : ℝ≥0) < n + 1 := by positivity
          have hc : ⌈p.1 * (n + 1)⌉₊ = k + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
            (by simpa using And.intro ((div_lt_iff₀ hn).mp ht.1) ((le_div_iff₀ hn).mp ht.2))
          simpa [hc] using hp]
    exact (measurableSet_predictable_singleton_bot_prod
      ((hJ_ad 0) (measurableSet_singleton j))).union
      (.iUnion fun k ↦
        measurableSet_predictable_Ioc_prod _ _ ((hJ_ad _) (measurableSet_singleton j)))
  let C (j : E) : Set (ℝ≥0 × Ω) :=
    ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), ((fun p : ℝ≥0 × Ω ↦ J (g n p.1) p.2) ⁻¹' {j})
  have hC : ∀ j : E, MeasurableSet[ℱ.predictable] (C j) := fun j ↦
    .iUnion fun N ↦ .iInter fun n ↦ .iInter fun _ ↦ hB n j
  let U : Set (ℝ≥0 × Ω) := ⋃ j : E, C j
  have hU : MeasurableSet[ℱ.predictable] U := .iUnion hC
  let : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have hC_lim : ∀ {j : E} {p : ℝ≥0 × Ω}, p ∈ C j → predictableJumpLeftLimit J p.1 p.2 = j := by
    intro j p hp
    rcases Set.mem_iUnion.mp hp with ⟨N, hN⟩
    have hev : ∀ᶠ n in atTop, J (g n p.1) p.2 = j :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have := Set.mem_iInter.mp (Set.mem_iInter.mp hN n) hn
        simpa using this⟩
    rw [predictableJumpLeftLimit, predictableLeftSample_apply]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq
  have hnotU_lim : ∀ {p : ℝ≥0 × Ω}, p ∉ U →
      predictableJumpLeftLimit J p.1 p.2 = Classical.arbitrary E := by
    intro p hpU
    have hno : ¬ ∃ j : E, Tendsto (fun n : ℕ ↦ J (g n p.1) p.2) atTop (𝓝 j) := by
      rintro ⟨j, hj⟩
      have hev := hj.eventually ((isOpen_discrete ({j} : Set E)).mem_nhds rfl)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine hpU (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨N, ?_⟩⟩)
      exact Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun hn ↦ hN n hn
    have h_not : ¬ ∃ x : E, Filter.map (fun n : ℕ ↦ J (g n p.1) p.2) atTop ≤ 𝓝 x := hno
    rw [predictableJumpLeftLimit, predictableLeftSample_apply, limUnder, Filter.lim,
      Classical.epsilon, Classical.strongIndefiniteDescription, dite_eq_right h_not]
  by_cases hi : i = Classical.arbitrary E
  · subst hi
    have hset : {p : ℝ≥0 × Ω | predictableJumpLeftLimit J p.1 p.2 = Classical.arbitrary E} =
        C (Classical.arbitrary E) ∪ Uᶜ := by
      ext p; constructor
      · intro hp; by_cases hpU : p ∈ U
        · rcases Set.mem_iUnion.mp hpU with ⟨j, hj⟩
          have hj_eq : j = Classical.arbitrary E := (hC_lim hj).symm.trans hp
          exact Or.inl (hj_eq ▸ hj)
        · exact Or.inr hpU
      · rintro (hpC | hpU)
        · exact hC_lim hpC
        · exact hnotU_lim hpU
    rw [hset]; exact (hC _).union hU.compl
  · have hset : {p : ℝ≥0 × Ω | predictableJumpLeftLimit J p.1 p.2 = i} = C i := by
      ext p; constructor
      · intro hp; by_cases hpU : p ∈ U
        · rcases Set.mem_iUnion.mp hpU with ⟨j, hj⟩
          have hj_eq : j = i := (hC_lim hj).symm.trans hp
          exact hj_eq ▸ hj
        · exact (hi (hp.symm.trans (hnotU_lim hpU))).elim
      · exact fun hpC ↦ hC_lim hpC
    rw [hset]; exact hC i

/-- Strong predictability of `s ↦ g (predictableJumpLeftLimit J s ω) s (X s ω)` for half-plane
continuous coefficients `g i` (`IsC00HalfPlane (g i)`), an adapted jump process `J` in a countable
state space `E`, and a strongly predictable process `X`. -/
theorem isStronglyPredictable_predictableJumpLeftLimit_comp {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [Countable E] [Nonempty E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {J : ℝ≥0 → Ω → E} {X : ℝ≥0 → Ω → ℝ}
    {g : E → ℝ → ℝ → ℝ} (hg : ∀ i : E, IsC00HalfPlane (g i))
    (hJ_ad : Adapted ℱ J) (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun s ω ↦ g (predictableJumpLeftLimit J s ω) (s : ℝ) (X s ω)) := by
  have hcoe : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
    (StronglyAdapted.isStronglyPredictable_of_continuous (ℱ := ℱ)
      (fun _ ↦ stronglyMeasurable_const) fun _ ↦ NNReal.continuous_coe).measurable
  have hg_meas : ∀ i : E, Measurable (fun q : ℝ × ℝ ↦ g i (max q.1 0) q.2) := fun i ↦
    ((hg i).comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun q ↦ ⟨le_max_right q.1 0, trivial⟩).measurable
  have hgi_pred : ∀ i : E,
      Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ g i (p.1 : ℝ) (X p.1 p.2)) := fun i ↦ by
    have heq : (fun p : ℝ≥0 × Ω ↦ g i (p.1 : ℝ) (X p.1 p.2)) =
        fun p : ℝ≥0 × Ω ↦ g i (max (p.1 : ℝ) 0) (X p.1 p.2) := by
      ext p; rw [max_eq_left p.1.coe_nonneg]
    rw [heq]
    exact (hg_meas i).comp (hcoe.prodMk hX.measurable)
  refine Measurable.stronglyMeasurable fun A hA ↦ ?_
  change MeasurableSet[ℱ.predictable]
    ((fun p : ℝ≥0 × Ω ↦ g (predictableJumpLeftLimit J p.1 p.2) (p.1 : ℝ) (X p.1 p.2)) ⁻¹' A)
  have hpre : (fun p : ℝ≥0 × Ω ↦
        g (predictableJumpLeftLimit J p.1 p.2) (p.1 : ℝ) (X p.1 p.2)) ⁻¹' A =
      ⋃ i : E, {p : ℝ≥0 × Ω | predictableJumpLeftLimit J p.1 p.2 = i} ∩
        ((fun p : ℝ≥0 × Ω ↦ g i (p.1 : ℝ) (X p.1 p.2)) ⁻¹' A) := by
    ext p; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦
    (measurableSet_predictable_predictableJumpLeftLimit_eq hJ_ad i).inter ((hgi_pred i) hA)

private lemma memLp_finset_sum_nn {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma locallyBrownianIntegrable_jumpLeftLimit_comp {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {J : ℝ≥0 → Ω → E} (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω))
    {G : E → ℝ≥0 → Ω → ℝ} (hG : ∀ i : E, LocallyBrownianIntegrable ℱ P (G i)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ G (predictableJumpLeftLimit J s ω) s ω) := by
  classical
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ G (predictableJumpLeftLimit J s ω) s ω) := by
    refine Measurable.stronglyMeasurable fun A hA ↦ ?_
    change MeasurableSet[ℱ.predictable]
      ((fun p : ℝ≥0 × Ω ↦ G (predictableJumpLeftLimit J p.1 p.2) p.1 p.2) ⁻¹' A)
    have hpre : (fun p : ℝ≥0 × Ω ↦ G (predictableJumpLeftLimit J p.1 p.2) p.1 p.2) ⁻¹' A =
        ⋃ i : E, {p : ℝ≥0 × Ω | predictableJumpLeftLimit J p.1 p.2 = i} ∩
          ((fun p : ℝ≥0 × Ω ↦ G i p.1 p.2) ⁻¹' A) := by
      ext p; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_predictable_predictableJumpLeftLimit_eq hJ_ad i).inter
        ((hG i).isStronglyPredictable.measurable hA)
  refine ⟨hpred, ?_⟩
  have hae_mem : ∀ᵐ ω ∂P, ∀ (i : E) (T : ℝ≥0),
      MemLp (fun s ↦ G i s ω) 2 (Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ)))) :=
    ae_all_iff.mpr fun i ↦ (hG i).ae_memLp
  filter_upwards [hJ_path, hae_mem] with ω hJω hmemω T
  let Jω : ℝ≥0 → E := fun s ↦ J s ω
  let S_J : Finset E := Finset.univ.image fun k : Fin (jumpCount Jω T + 1) ↦ Jω (jumpEpoch Jω T k)
  let μT := Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (T : ℝ)))
  have hsum_mem : MemLp (fun s : ℝ≥0 ↦ ∑ i ∈ S_J, ‖G i s ω‖) 2 μT :=
    memLp_finset_sum_nn S_J fun i _ ↦ (hmemω i T).norm
  have haesm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ G (predictableJumpLeftLimit J s ω) s ω) μT :=
    (((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  have hae_le : ∀ᵐ s ∂μT, s ≤ T := by
    dsimp only [μT]
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2
  refine hsum_mem.mono haesm (hae_le.mono fun s hsT ↦ ?_)
  have hnorm_sum : ‖∑ i ∈ S_J, ‖G i s ω‖‖ = ∑ i ∈ S_J, ‖G i s ω‖ :=
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [hnorm_sum]
  have hll_mem : predictableJumpLeftLimit J s ω ∈ S_J := by
    rw [predictableJumpLeftLimit_eq_jumpLeftLimit hJω]
    rcases mem_Ico_or_Icc_jumpEpoch Jω hsT with ⟨k, hk⟩ | hk
    · rcases eq_or_lt_of_le hk.1 with heq | hlt
      · by_cases hk0 : k.1 = 0
        · have hc : jumpEpoch Jω T k.castSucc = 0 := by
            have : k.castSucc = 0 := Fin.ext hk0; rw [this, jumpEpoch_zero]
          rw [← heq, hc, jumpLeftLimit_zero]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [Jω]⟩
        · obtain ⟨kp, hkp⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hc : k.castSucc = (⟨kp, by omega⟩ : Fin (jumpCount Jω T)).succ :=
            Fin.ext (by simp [Fin.val_castSucc, hkp])
          rw [← heq, hc, hJω.jumpLeftLimit_jumpEpoch_succ]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · have hll : jumpLeftLimit Jω s = Jω (jumpEpoch Jω T k.castSucc) :=
          jumpLeftLimit_eq_of_const_on_Ioo hlt fun u hu ↦
            hJω.eq_on_Ico_jumpEpoch k ⟨hu.1.le, hu.2.trans hk.2⟩
        rw [hll]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rcases eq_or_lt_of_le hk.1 with heq | hlt
      · by_cases hn0 : jumpCount Jω T = 0
        · have hc : jumpEpoch Jω T (Fin.last (jumpCount Jω T)) = 0 := by
            have : Fin.last (jumpCount Jω T) = 0 := Fin.ext hn0; rw [this, jumpEpoch_zero]
          rw [← heq, hc, jumpLeftLimit_zero]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [Jω]⟩
        · obtain ⟨kp, hkp⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          have hc : Fin.last (jumpCount Jω T) = (⟨kp, by omega⟩ : Fin (jumpCount Jω T)).succ :=
            Fin.ext (by simp [Fin.val_last, hkp])
          rw [← heq, hc, hJω.jumpLeftLimit_jumpEpoch_succ]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · have hll : jumpLeftLimit Jω s =
            Jω (jumpEpoch Jω T (Fin.last (jumpCount Jω T))) :=
          jumpLeftLimit_eq_of_const_on_Ioo hlt fun u hu ↦
            hJω.eq_on_Icc_last_jumpEpoch ⟨hu.1.le, hu.2.le.trans hk.2⟩
        rw [hll]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact Finset.single_le_sum (f := fun i ↦ ‖G i s ω‖) (fun _ _ ↦ norm_nonneg _) hll_mem

/-- **Theorem 2.3 (Eq. (2.1), Brownian semimartingale version)**:
for `f_i ∈ 𝒞^{1,2}`, a continuous adapted Brownian semimartingale `X`, and an adapted càdlàg
jump process `J` in a countable state space `E`, `P`-a.s. for all `t ≥ 0`,
`f_{J_t}(t, X_t) - f_{J_0}(0, X_0)` equals the Lebesgue drift integral plus the localized
Brownian Itô integral (with predictable left-limit regime `predictableJumpLeftLimit J`) and jump
sum. -/
theorem isFilteredPreBrownianReal_regimeSwitching_ito_formula {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X σ b : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : E → ℝ → ℝ → ℝ} (hf : ∀ i : E, IsC12 (f i))
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    (hb : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX_eq : X ≡ᵐ[P] fun t ω ↦ X 0 ω + hW.localItoIntegral σ t ω + ∫ s in Iic t, b s ω ∂nnvolume)
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      f (J t ω) (t : ℝ) (X t ω) - f (J 0 ω) 0 (X 0 ω) =
        (∫ s in Iic t, (partial1 (f (J s ω)) s (X s ω) +
          partial2 (f (J s ω)) s (X s ω) * b s ω +
          (1 / 2) * partial22 (f (J s ω)) s (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        hW.localItoIntegral
          (fun s ω' ↦
            partial2 (f (predictableJumpLeftLimit J s ω')) s (predictableLeftSample X s ω') *
              σ s ω') t ω +
        ∑ s ∈ jumpTimesFinset (fun u ↦ J u ω) t,
          (f (J s ω) (s : ℝ) (X s ω) - f (jumpLeftLimit (fun u ↦ J u ω) s) (s : ℝ) (X s ω)) := by
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦
    partial2 (f (predictableJumpLeftLimit J s ω)) s (predictableLeftSample X s ω) * σ s ω
  let Hi (i : E) : ℝ≥0 → Ω → ℝ := fun s ω ↦ partial2 (f i) s (predictableLeftSample X s ω) * σ s ω
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    locallyBrownianIntegrable_jumpLeftLimit_comp hJ_ad hJ_path fun i ↦
      isC12_locallyBrownianIntegrable_partial2_comp_mul (hf i) hX_ad hX_cont hσ
  let d (i : E) (s : ℝ≥0) (ω : Ω) : ℝ := partial1 (f i) s (X s ω) +
    partial2 (f i) s (X s ω) * b s ω + (1 / 2) * partial22 (f i) s (X s ω) * (σ s ω) ^ 2
  have hIto_i : ∀ᵐ ω ∂P, ∀ (i : E) (t : ℝ≥0), f i (t : ℝ) (X t ω) - f i 0 (X 0 ω) =
      hW.localItoIntegral (Hi i) t ω + ∫ s in Iic t, d i s ω ∂nnvolume :=
    ae_all_iff.mpr fun i ↦ isFilteredPreBrownianReal_ito_formula_isC12_all_time hW hc (hf i)
      hX_ad hX_cont hσ (fun T ↦ hb.mono fun _ h ↦ h T) hX_eq
  have hrat_congr : ∀ᵐ ω ∂P, ∀ (i : E) (p q : ℚ), qnn p ≤ qnn q →
      (∀ s ∈ Ioc (qnn p) (qnn q), predictableJumpLeftLimit J s ω = i) →
      hW.localItoIntegral H (qnn q) ω - hW.localItoIntegral H (qnn p) ω =
        hW.localItoIntegral (Hi i) (qnn q) ω - hW.localItoIntegral (Hi i) (qnn p) ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro q
    by_cases hpq : qnn p ≤ qnn q
    · have heq_i : ∀ᵐ ω ∂P, ∀ s, predictableJumpLeftLimit J s ω = i → H s ω = Hi i s ω :=
        .of_forall fun _ s hJs ↦ by dsimp only [H, Hi]; rw [hJs]
      exact (localItoIntegral_sub_eq_of_const_regime_ae hW hc hH_loc
        (isC12_locallyBrownianIntegrable_partial2_comp_mul (hf i) hX_ad hX_cont hσ)
        heq_i hpq).mono fun _ h _ hconst ↦ h hconst
    · exact .of_forall fun _ hle ↦ (hpq hle).elim
  filter_upwards [hJ_path, hX_cont, hb, hσ.ae_integrableOn_sq,
    hW.ae_continuous_localItoIntegral hc hH_loc, hW.localItoIntegral_zero_time_ae_eq hc hH_loc,
    hIto_i, hrat_congr] with ω hJω hcX hbω hσsq hcH hH0 hItoω hratω t
  let Jω : ℝ≥0 → E := fun s ↦ J s ω
  let dω (s : ℝ≥0) : ℝ := partial1 (f (Jω s)) s (X s ω) +
    partial2 (f (Jω s)) s (X s ω) * b s ω + (1 / 2) * partial22 (f (Jω s)) s (X s ω) * (σ s ω) ^ 2
  obtain ⟨hsub, hlast⟩ := forAll_jumpEpochs_and_last hJω t
    (fun u v ↦ IntegrableOn dω (Ioc u v) nnvolume ∧
      f (Jω u) (v : ℝ) (X v ω) - f (Jω u) (u : ℝ) (X u ω) =
        (hW.localItoIntegral H v ω - hW.localItoIntegral H u ω) + ∫ s in Ioc u v, dω s ∂nnvolume)
    fun i u v huv _ hconst ↦ by
      have hint_i := integrableOn_isC12_drift_rs (hf i) hcX (hbω v) (hσsq v)
      obtain ⟨hint_dω, heq_dω⟩ := integrableOn_Ioc_of_eq_Ico dω u v
        (hint_i.mono_set Ioc_subset_Iic_self) fun s hs ↦ by dsimp only [Jω, dω, d]; rw [hconst s hs]
      refine ⟨hint_dω, ?_⟩; rw [heq_dω]
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · dsimp only [Jω]; rw [hconst u ⟨le_rfl, hlt⟩]
        obtain ⟨a, ha_mem, ha_lim⟩ := exists_rat_seq_tendsto_gt hlt
        obtain ⟨b_seq, hb_mem, hb_lim⟩ := exists_rat_seq_tendsto_lt hlt
        have hev_ab : ∀ᶠ m in atTop, qnn (a m) ≤ qnn (b_seq m) := by
          obtain ⟨mid, hm1, hm2⟩ := exists_between hlt
          filter_upwards [ha_lim.eventually (eventually_lt_nhds hm1),
            hb_lim.eventually (eventually_gt_nhds hm2)] with m ham hbm using (ham.trans hbm).le
        have hcont_f : Continuous (fun s : ℝ≥0 ↦ f i (s : ℝ) (X s ω)) :=
          (hf i).isC00.comp (NNReal.continuous_coe.prodMk hcX)
        have hcont_int : ContinuousOn (fun s : ℝ≥0 ↦ ∫ r in Iic s, d i r ω ∂nnvolume) (Icc 0 v) :=
          ((continuousOn_and_boundedVariationOn_integral_Ioc
            ((integrableOn_Iic_iff_Ioc_rs v).mp hint_i)).1).congr fun s hs ↦ by
              dsimp only; rw [min_eq_left hs.2, integral_Iic_eq_Ioc_rs]
        have hlim_int {w : ℝ≥0} (hw : w ∈ Icc 0 v) {s : ℕ → ℚ} (hs_mem : ∀ m, qnn (s m) < v)
            (hs_lim : Tendsto (fun m ↦ qnn (s m)) atTop (𝓝 w)) :
            Tendsto (fun m ↦ ∫ r in Iic (qnn (s m)), d i r ω ∂nnvolume)
              atTop (𝓝 (∫ r in Iic w, d i r ω ∂nnvolume)) :=
          (hcont_int w hw).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hs_lim (.of_forall fun m ↦ ⟨zero_le, (hs_mem m).le⟩))
        exact tendsto_nhds_unique
          ((((hcont_f.tendsto v).comp hb_lim).sub ((hcont_f.tendsto u).comp ha_lim)).congr'
            (hev_ab.mono fun m hab_m ↦ by
              have hH_eq := hratω i (a m) (b_seq m) hab_m fun s hs ↦ by
                rw [predictableJumpLeftLimit_eq_jumpLeftLimit hJω]
                have hll : jumpLeftLimit Jω s = Jω u :=
                  jumpLeftLimit_eq_of_const_on_Ioo (lt_of_le_of_lt (ha_mem m).1.le hs.1) fun w hw ↦
                    (hconst w ⟨hw.1.le, hw.2.trans (hs.2.trans_lt (hb_mem m).2)⟩).trans
                      (hconst u ⟨le_rfl, hlt⟩).symm
                exact hll.trans (hconst u ⟨le_rfl, hlt⟩)
              have hIb := hItoω i (qnn (b_seq m)); have hIa := hItoω i (qnn (a m))
              have hsp := integral_Ioc_nnvolume_sub hab_m (hb_mem m).2.le hint_i
              dsimp only [Function.comp, H] at hH_eq hIb hIa ⊢; linarith))
          ((((hcH.tendsto v).comp hb_lim).sub ((hcH.tendsto u).comp ha_lim)).add
            (by rw [integral_Ioc_nnvolume_sub huv le_rfl hint_i]
                exact ((hlim_int ⟨zero_le, le_rfl⟩ (fun m ↦ (hb_mem m).2) hb_lim).sub
                  (hlim_int ⟨zero_le, huv⟩ (fun m ↦ (ha_mem m).2) ha_lim)).congr'
                  (hev_ab.mono fun m hab_m ↦
                    (integral_Ioc_nnvolume_sub hab_m (hb_mem m).2.le hint_i).symm)))
  obtain ⟨_, hsum_d⟩ := setIntegral_Ioc_add_jumpEpochs hJω (fun k ↦ (hsub k).1) hlast.1
  obtain ⟨_, htel_t⟩ := fold_jumpEpochs_to_end hJω t (fun _ _ ↦ True)
    (fun u v ↦ hW.localItoIntegral H v ω - hW.localItoIntegral H u ω) ⟨trivial, sub_self _⟩
    (fun _ _ _ _ _ _ _ ↦ ⟨trivial, by ring⟩) (fun _ ↦ trivial) trivial
  rw [regimeSwitching_telescoping hJω (fun s ↦ X s ω) f t]
  dsimp only [Jω, dω, H, Pi.zero_apply] at hsub hlast htel_t hsum_d hH0
  simp only [fun k ↦ (hsub k).2, hlast.2]; rw [Finset.sum_add_distrib]; linarith

/-- **Theorem 2.3 (Eq. (2.1), `IsItoProcess` version)**:
for `f_i ∈ 𝒞^{1,2}`, a continuous Brownian Itô process `X`, and an adapted càdlàg jump process
`J` in a countable state space `E`, `P`-a.s. for all `t ≥ 0`, `f_{J_t}(t, X_t) - f_{J_0}(0, X_0)`
equals the Lebesgue drift integral plus the localized Brownian Itô integral and jump sum. -/
theorem regimeSwitching_ito_formula {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    {J : ℝ≥0 → Ω → E}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (hX : ProbabilityTheory.IsItoProcess ℱ W P X μ σ)
    {f : E → ℝ → ℝ → ℝ} (hf : ∀ i : E, IsC12 (f i))
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      f (J t ω) (t : ℝ) (X t ω) - f (J 0 ω) 0 (X 0 ω) =
        (∫ s in Iic t, (partial1 (f (J s ω)) s (X s ω) +
          partial2 (f (J s ω)) s (X s ω) * μ s ω +
          (1 / 2) * partial22 (f (J s ω)) s (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ partial2 (f (predictableJumpLeftLimit J s ω')) s (X s ω') * σ s ω') t ω +
        ∑ s ∈ jumpTimesFinset (fun u ↦ J u ω) t,
          (f (J s ω) (s : ℝ) (X s ω) - f (jumpLeftLimit (fun u ↦ J u ω) s) (s : ℝ) (X s ω)) := by
  classical
  have hX_ad : Adapted ℱ X := fun t ↦ (hX.isStronglyPredictable_X.stronglyAdapted t).measurable
  have hpred_p2 : IsStronglyPredictable ℱ
      (fun s ω ↦ partial2 (f (predictableJumpLeftLimit J s ω)) s (X s ω)) := by
    refine Measurable.stronglyMeasurable fun A hA ↦ ?_
    change MeasurableSet[ℱ.predictable]
      ((fun p : ℝ≥0 × Ω ↦ partial2 (f (predictableJumpLeftLimit J p.1 p.2)) p.1 (X p.1 p.2)) ⁻¹' A)
    have hpre : (fun p : ℝ≥0 × Ω ↦
          partial2 (f (predictableJumpLeftLimit J p.1 p.2)) p.1 (X p.1 p.2)) ⁻¹' A =
        ⋃ i : E, {p : ℝ≥0 × Ω | predictableJumpLeftLimit J p.1 p.2 = i} ∩
          ((fun p : ℝ≥0 × Ω ↦ partial2 (f i) p.1 (X p.1 p.2)) ⁻¹' A) := by
      ext p; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_predictable_predictableJumpLeftLimit_eq hJ_ad i).inter
        ((isC12_isStronglyPredictable_partial2_comp (hf i)
          hX.isStronglyPredictable_X).measurable hA)
  have hloc_pred : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ partial2 (f (predictableJumpLeftLimit J s ω)) s (predictableLeftSample X s ω) *
        σ s ω) :=
    locallyBrownianIntegrable_jumpLeftLimit_comp hJ_ad hJ_path fun i ↦
      isC12_locallyBrownianIntegrable_partial2_comp_mul (hf i) hX_ad hX.ae_continuous_X
        hX.locallyBrownianIntegrable_diff
  have hloc_X : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ partial2 (f (predictableJumpLeftLimit J s ω)) s (X s ω) * σ s ω) := by
    refine ⟨hpred_p2.mul hX.locallyBrownianIntegrable_diff.isStronglyPredictable, ?_⟩
    filter_upwards [hX.ae_continuous_X, hloc_pred.ae_memLp] with ω hcX hmem T
    have heq_fn : (fun s : ℝ≥0 ↦
        partial2 (f (predictableJumpLeftLimit J s ω)) (s : ℝ) (predictableLeftSample X s ω) *
          σ s ω) =
        fun s : ℝ≥0 ↦ partial2 (f (predictableJumpLeftLimit J s ω)) (s : ℝ) (X s ω) * σ s ω :=
      funext fun s ↦ by rw [predictableLeftSample_eq_of_continuous hcX s]
    exact heq_fn ▸ hmem T
  have hcongr := hX.isFilteredPreBrownian.localItoIntegral_congr_indist hX.ae_continuous_W
    hloc_pred hloc_X.isStronglyPredictable
    (fun _ ↦ hX.ae_continuous_X.mono fun _ hcX ↦ Eventually.of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcX s])
  filter_upwards [isFilteredPreBrownianReal_regimeSwitching_ito_formula hX.isFilteredPreBrownian
    hX.ae_continuous_W hf hX_ad hX.ae_continuous_X hX.locallyBrownianIntegrable_diff
    (hX.ae_integrableOn_drift.mono fun _ h T ↦ (integrableOn_Iic_iff_Ioc_rs T).mpr (h T))
    (hX.eq_indist.mono fun _ h t ↦ by rw [h t]; dsimp only; rw [← integral_Iic_eq_Ioc_rs]; ring)
    hJ_ad hJ_path, hcongr] with ω hito hceq t
  rw [hito t, hceq t]

end BrownianRegimeSwitchingIto

/-! ### 4. `𝒞^{1,2}` Antiderivatives and Stratonovich Limit (Remark 2.4, Eq. (2.4)) -/

section StratonovichLimit

private lemma hasDerivAt_integral_zero_left_right {ψ : ℝ → ℝ → ℝ} (hψ : IsC11 ψ) (t x : ℝ) :
    HasDerivAt (fun y ↦ ∫ z in (0 : ℝ)..y, ψ t z) (ψ t x) x := by
  have hint : Continuous (fun z : ℝ ↦ ψ t z) :=
    hψ.isC00.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable 0 x)
    hint.aestronglyMeasurable.stronglyMeasurableAtFilter hint.continuousAt

/-- Spatial derivative `∂₂ (∫_0^x ψ(t, y) dy) = ψ(t, x)` for `ψ ∈ 𝒞^{1,1}`. -/
theorem partial2_integral_zero_left {ψ : ℝ → ℝ → ℝ} (hψ : IsC11 ψ) (t x : ℝ) :
    partial2 (fun s y ↦ ∫ z in (0 : ℝ)..y, ψ s z) t x = ψ t x :=
  (hasDerivAt_integral_zero_left_right hψ t x).deriv

/-- Second spatial derivative `∂₂₂ (∫_0^x ψ(t, y) dy) = ∂₂ ψ(t, x)` for `ψ ∈ 𝒞^{1,1}`. -/
theorem partial22_integral_zero_left {ψ : ℝ → ℝ → ℝ} (hψ : IsC11 ψ) (t x : ℝ) :
    partial22 (fun s y ↦ ∫ z in (0 : ℝ)..y, ψ s z) t x = partial2 ψ t x := by
  rw [partial22_def, funext₂ (partial2_integral_zero_left hψ)]

private lemma hasDerivAt_setIntegral_Ioc_fst {g : ℝ → ℝ → ℝ} (hg : IsC00 g)
    (hd : ∀ x, Differentiable ℝ (fun t ↦ g t x))
    (hc1 : Continuous (Function.uncurry (partial1 g))) (a b t₀ : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in Ioc a b, g r y) (∫ y in Ioc a b, partial1 g t₀ y) t₀ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc1.continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (min a b) (max a b)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (μ := volume.restrict (Ioc a b)) (F := fun r y ↦ g r y) (F' := fun r y ↦ partial1 g r y)
    (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun _ ↦ max K 0)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (.of_forall fun r ↦ (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hg.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc)
    ((hc1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy r hr ↦ le_trans (hK (r, y)
      ⟨⟨hr.1.le, hr.2.le⟩, ⟨(min_le_left a b).trans hy.1.le, hy.2.trans (le_max_right a b)⟩⟩)
      (le_max_left K 0))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (.of_forall fun y r _ ↦ (hd y r).hasDerivAt)).2

private lemma hasDerivAt_integral_zero_left_fst {ψ : ℝ → ℝ → ℝ} (hψ : IsC11 ψ) (t₀ x : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..x, ψ r y) (∫ y in (0 : ℝ)..x, partial1 ψ t₀ y) t₀ := by
  rcases le_total 0 x with hx | hx
  · simp_rw [intervalIntegral.integral_of_le hx]
    exact hasDerivAt_setIntegral_Ioc_fst
      hψ.isC00 hψ.differentiable_fst hψ.continuous_partial1 0 x t₀
  · simp_rw [intervalIntegral.integral_of_ge hx]
    exact (hasDerivAt_setIntegral_Ioc_fst
      hψ.isC00 hψ.differentiable_fst hψ.continuous_partial1 x 0 t₀).neg

/-- Time derivative `∂₁ (∫_0^x ψ(t, y) dy) = ∫_0^x ∂₁ ψ(t, y) dy` for `ψ ∈ 𝒞^{1,1}`. -/
theorem partial1_integral_zero_left {ψ : ℝ → ℝ → ℝ} (hψ : IsC11 ψ) (t x : ℝ) :
    partial1 (fun s y ↦ ∫ z in (0 : ℝ)..y, ψ s z) t x = ∫ y in (0 : ℝ)..x, partial1 ψ t y :=
  (hasDerivAt_integral_zero_left_fst hψ t x).deriv

private lemma continuous_uncurry_integral_zero_left {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (Function.uncurry fun t x ↦ ∫ y in (0 : ℝ)..x, g t y) := by
  rw [Metric.continuous_iff]; rintro ⟨t₀, x₀⟩ ε hε
  let R : ℝ := |x₀| + 1
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max B 0 + 1
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) (ε / (2 * (R + 1)))
    (div_pos hε (by dsimp only [R]; positivity))
  refine ⟨min 1 (min δ (ε / (2 * M))),
    lt_min zero_lt_one (lt_min hδ (by dsimp only [M]; positivity)), fun ⟨t, x⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hdist
  have hdt1 : |t - t₀| < 1 := hdist.1.trans_le (min_le_left _ _)
  have hdt_δ : |t - t₀| ≤ δ := hdist.1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdx1 : |x - x₀| < 1 := hdist.2.trans_le (min_le_left _ _)
  have hdx_M : |x - x₀| < ε / (2 * M) :=
    hdist.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hxR : |x| ≤ R := by have := abs_sub_abs_le_abs_sub x x₀; dsimp only [R]; linarith
  have ht1 : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hdt1.le; exact ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ Icc (-R) R := abs_le.mp hxR
  have hc (s a b : ℝ) : IntervalIntegrable (fun y ↦ g s y) volume a b :=
    (hg.comp (continuous_const.prodMk continuous_id (X := ℝ))).intervalIntegrable a b
  have h1 : ‖∫ y in (0 : ℝ)..x, (g t y - g t₀ y)‖ ≤ (ε / (2 * (R + 1))) * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      have hym := uIcc_subset_Icc (abs_le.mp (by rw [abs_zero]; dsimp only [R]; positivity))
        hx_mem (uIoc_subset_uIcc hy)
      simpa [Function.uncurry_apply_pair, Real.dist_eq] using
        hosc (t, y) ⟨ht1, hym⟩ (t₀, y) ⟨⟨by linarith, by linarith⟩, hym⟩
          (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
              exact max_le hdt_δ hδ.le)
  have h2 : ‖∫ y in x₀..x, g t₀ y‖ ≤ M * |x - x₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      (hB (t₀, y) ⟨⟨by linarith, by linarith⟩, uIcc_subset_Icc
        (abs_le.mp (by dsimp only [R]; linarith [abs_nonneg x₀])) hx_mem
        (uIoc_subset_uIcc hy)⟩).trans (by dsimp only [M]; linarith [le_max_left B 0])
  rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair, show
    (∫ y in (0 : ℝ)..x, g t y) - (∫ y in (0 : ℝ)..x₀, g t₀ y) =
      (∫ y in (0 : ℝ)..x, (g t y - g t₀ y)) + ∫ y in x₀..x, g t₀ y by
    have := intervalIntegral.integral_add_adjacent_intervals (hc t₀ 0 x₀) (hc t₀ x₀ x)
    rw [intervalIntegral.integral_sub (hc t 0 x) (hc t₀ 0 x)]; linarith]
  rw [Real.norm_eq_abs, sub_zero] at h1; rw [Real.norm_eq_abs] at h2
  have hb1 : (ε / (2 * (R + 1))) * |x| < ε / 2 :=
    (mul_le_mul_of_nonneg_left hxR (by dsimp only [R]; positivity)).trans_lt <|
      (mul_lt_mul_of_pos_left (by linarith : R < R + 1)
        (div_pos hε (by dsimp only [R]; positivity))).trans_eq (by dsimp only [R]; field_simp)
  have hb2 : M * |x - x₀| < ε / 2 := (mul_lt_mul_of_pos_left hdx_M
    (by dsimp only [M]; positivity)).trans_eq (by dsimp only [M]; field_simp)
  linarith [abs_add_le (∫ y in (0 : ℝ)..x, (g t y - g t₀ y)) (∫ y in x₀..x, g t₀ y)]

/-- If `ψ ∈ 𝒞^{1,1}`, then `f(t, x) := ∫_0^x ψ(t, y) dy` belongs to `𝒞^{1,2}`. -/
theorem isC12_integral_zero_left {ψ : ℝ → ℝ → ℝ} (hψ : IsC11 ψ) :
    IsC12 (fun t x ↦ ∫ y in (0 : ℝ)..x, ψ t y) := by
  have hp2 : partial2 (fun t x ↦ ∫ y in (0 : ℝ)..x, ψ t y) = ψ :=
    funext₂ (partial2_integral_zero_left hψ)
  have hp1 : partial1 (fun t x ↦ ∫ y in (0 : ℝ)..x, ψ t y) =
      fun t x ↦ ∫ y in (0 : ℝ)..x, partial1 ψ t y := funext₂ (partial1_integral_zero_left hψ)
  refine ⟨⟨continuous_uncurry_integral_zero_left hψ.isC00,
      fun x t ↦ (hasDerivAt_integral_zero_left_fst hψ t x).differentiableAt,
      fun t x ↦ (hasDerivAt_integral_zero_left_right hψ t x).differentiableAt,
      by rw [hp1]; exact continuous_uncurry_integral_zero_left hψ.continuous_partial1,
      by rw [hp2]; exact hψ.isC00⟩, fun t ↦ by rw [hp2]; exact hψ.differentiable_snd t, ?_⟩
  rw [partial22_def, hp2]; exact hψ.continuous_partial2

private lemma integral_Ioc_real_eq_nnvolume_rs {h : ℝ → ℝ} (t : ℝ≥0)
    (hh : ContinuousOn h (Icc 0 (t : ℝ))) :
    ∫ r in Ioc (0 : ℝ) (t : ℝ), h r = ∫ s in Iic t, h (s : ℝ) ∂nnvolume := by
  let V1 := densityStieltjes (fun _ ↦ zero_le_one) (fun _ ↦ integrableOn_const (hs := by simp))
  have hV1 (x : ℝ) (hx : 0 ≤ x) : V1 x = x := by
    simp [V1, densityStieltjes_apply, Measure.real, Real.toNNReal_of_nonneg hx]
  have hm_eq : volume.restrict (Ioc (0 : ℝ) (t : ℝ)) =
      V1.measure.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    simp only [Measure.restrict_apply measurableSet_Ioc]
    by_cases hle : min b (t : ℝ) ≤ max a 0
    · rw [Set.Ioc_inter_Ioc, Set.Ioc_eq_empty (not_lt.mpr hle), measure_empty, measure_empty]
    · push Not at hle; rw [Set.Ioc_inter_Ioc, Real.volume_Ioc, StieltjesFunction.measure_Ioc,
        hV1 _ ((le_max_right a 0).trans hle.le), hV1 _ (le_max_right a 0)]
  rw [hm_eq, setIntegral_densityStieltjes_eq _ _ t hh, integral_Iic_eq_Ioc_rs]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_one _

private lemma continuousOn_nnreal_of_continuousOn_Icc {g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn (fun r : ℝ ↦ g (Real.toNNReal r)) (Icc (0 : ℝ) (t : ℝ))) :
    ContinuousOn g (Icc 0 t) := by
  have hcomp : ContinuousOn ((fun r : ℝ ↦ g (Real.toNNReal r)) ∘ NNReal.toReal) (Icc 0 t) :=
    hg.comp NNReal.continuous_coe.continuousOn fun _ hu ↦
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hu.2⟩
  exact hcomp.congr fun u _ ↦ by simp

/-- **Remark 2.4 (Eq. (2.4), Stratonovich limit for continuous BV approximations)**:
for `ψ_i ∈ 𝒞^{1,1}`, an adapted càdlàg jump process `J` in a countable state space `E`, and a
family `F^λ` of continuous bounded-variation paths converging uniformly on `[0, t]` to `W`,
`∫_0^t ψ_{J_{s-}}(s, F^λ_s) dF^λ_s` converges `P`-a.s. as `λ → ∞` to
`∫_0^t ψ_{J_{s-}}(s, W_s) dW_s + (1/2) ∫_0^t ∂₂ ψ_{J_s}(s, W_s) ds`. -/
theorem regimeSwitching_stratonovich_limit {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : E → ℝ → ℝ → ℝ} (hψ : ∀ i : E, IsC11 (ψ i))
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω))
    (t : ℝ≥0) {F : ℝ → ℝ≥0 → Ω → ℝ}
    (hF_cont : ∀ᵐ ω ∂P, ∀ lam : ℝ,
      ContinuousOn (fun r : ℝ ↦ F lam r.toNNReal ω) (Icc (0 : ℝ) (t : ℝ)))
    (hF_bv : ∀ᵐ ω ∂P, ∀ lam : ℝ,
      BoundedVariationOn (fun r : ℝ ↦ F lam r.toNNReal ω) (Icc (0 : ℝ) (t : ℝ)))
    (hF_conv : ∀ᵐ ω ∂P, Tendsto (fun lam ↦ supNormOn t (fun s ↦ F lam s ω - W s ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun lam ↦ riemannStieltjesBVIntegral
        (fun r ↦ ψ (jumpLeftLimit (fun u ↦ J u ω) r.toNNReal) r (F lam r.toNNReal ω))
        (fun r ↦ F lam r.toNNReal ω) 0 (t : ℝ))
      atTop (𝓝 (hW.localItoIntegral
          (fun s ω' ↦ ψ (predictableJumpLeftLimit J s ω') s (predictableLeftSample W s ω')) t ω +
        (1 / 2) * ∫ s in Iic t, partial2 (ψ (J s ω)) s (W s ω) ∂nnvolume)) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f (i : E) (s x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, ψ i s y
  have hf (i : E) : IsC12 (f i) := isC12_integral_zero_left (hψ i)
  have hp2 (i : E) : partial2 (f i) = ψ i := funext₂ (partial2_integral_zero_left (hψ i))
  have hp22 (i : E) : partial22 (f i) = partial2 (ψ i) :=
    funext₂ (partial22_integral_zero_left (hψ i))
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hW_ito := isFilteredPreBrownianReal_regimeSwitching_ito_formula hW hc hf hW.adapted hc
    h1_bi.locallyBrownianIntegrable (.of_forall fun _ _ ↦ integrableOn_zero)
    (by filter_upwards [hW.eval_zero_ae_eq_zero, hW.localItoIntegral_one_indist hc] with ω h0 h1 s
        simp [h0, h1 s]) hJ_ad hJ_path
  filter_upwards [hJ_path, hc, hW_ito, hF_cont, hF_bv, hF_conv]
    with ω hJω hcW hItoW hF_contω hF_bvω hF_convω
  let Jω : ℝ≥0 → E := fun s ↦ J s ω
  have hpt_conv : ∀ u ≤ t, Tendsto (fun lam ↦ F lam u ω) atTop (𝓝 (W u ω)) := fun u hu ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun lam ↦ ?_) hF_convω
    rw [Real.norm_eq_abs]
    exact abs_le_supNormOn_of_continuousOn
      ((continuousOn_nnreal_of_continuousOn_Icc (g := fun s ↦ F lam s ω)
        (hF_contω lam)).sub hcW.continuousOn) hu
  have hflim : ∀ (i : E) (u : ℝ≥0), u ≤ t →
      Tendsto (fun lam ↦ f i (u : ℝ) (F lam u ω)) atTop (𝓝 (f i (u : ℝ) (W u ω))) :=
    fun i u hu ↦ (((hf i).isC00.comp (continuous_const.prodMk continuous_id)).tendsto
      (W u ω)).comp (hpt_conv u hu)
  let S_J : Finset E := Finset.univ.image fun k : Fin (jumpCount Jω t + 1) ↦ Jω (jumpEpoch Jω t k)
  let R : ℝ := supNormOn t (fun s ↦ W s ω) + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [supNormOn_nonneg t (fun s ↦ W s ω)]
  choose B_fn hB_fn using fun i : E ↦
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((hf i).isC11.continuous_partial1.continuousOn (s := Icc (0 : ℝ) (t : ℝ) ×ˢ Icc (-R) R))
  have hint1 (lam : ℝ) := intervalIntegrable_piecewise_jumpPath_of_continuousOn hJω
    (fun i r ↦ partial1 (f i) r (F lam r.toNNReal ω)) fun i ↦
      (hf i).isC11.continuous_partial1.comp_continuousOn (continuousOn_id.prodMk (hF_contω lam))
  have hp1_eq_nn : ∫ r in Ioc (0 : ℝ) (t : ℝ), partial1 (f (Jω r.toNNReal)) r (W r.toNNReal ω) =
      ∫ s in Iic t, partial1 (f (Jω s)) s (W s ω) ∂nnvolume := by
    obtain ⟨hk, hl⟩ := forAll_jumpEpochs_and_last hJω t
      (fun a b ↦ IntervalIntegrable (fun r : ℝ ↦ partial1 (f (Jω r.toNNReal)) r (W r.toNNReal ω))
          volume (a : ℝ) (b : ℝ) ∧
        IntegrableOn (fun s : ℝ≥0 ↦ partial1 (f (Jω s)) s (W s ω)) (Ioc a b) nnvolume ∧
        ∫ r in (a : ℝ)..(b : ℝ), partial1 (f (Jω r.toNNReal)) r (W r.toNNReal ω) =
          ∫ s in Ioc a b, partial1 (f (Jω s)) s (W s ω) ∂nnvolume)
      fun i a b hab _ hconst ↦ by
        have hcr : Continuous (fun r : ℝ ↦ partial1 (f i) r (W r.toNNReal ω)) :=
          (hf i).isC11.continuous_partial1.comp
            (continuous_id.prodMk (hcW.comp continuous_real_toNNReal))
        have hcs : Continuous (fun s : ℝ≥0 ↦ partial1 (f i) s (W s ω)) :=
          (hf i).isC11.continuous_partial1.comp (NNReal.continuous_coe.prodMk hcW)
        obtain ⟨hr1, hr2⟩ := intervalIntegrable_on_Ioo_congr
          (fun r : ℝ ↦ partial1 (f (Jω r.toNNReal)) r (W r.toNNReal ω)) (NNReal.coe_le_coe.mpr hab)
          (hcr.intervalIntegrable _ _) fun r hr ↦ by
            dsimp only [Jω]; rw [hconst r.toNNReal (toNNReal_mem_Ico_of_Ioo hr)]
        obtain ⟨hs1, hs2⟩ := integrableOn_Ioc_of_eq_Ico
          (fun s : ℝ≥0 ↦ partial1 (f (Jω s)) s (W s ω)) a b hcs.integrableOn_Ioc
          fun s hs ↦ by dsimp only [Jω]; rw [hconst s hs]
        refine ⟨hr1, hs1, ?_⟩; rw [hr2, hs2]
        have hadj_r := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcr.intervalIntegrable 0 (a : ℝ)) (hcr.intervalIntegrable (a : ℝ) (b : ℝ))
        rw [intervalIntegral.integral_of_le a.coe_nonneg,
          intervalIntegral.integral_of_le b.coe_nonneg,
          integral_Ioc_real_eq_nnvolume_rs a hcr.continuousOn,
          integral_Ioc_real_eq_nnvolume_rs b hcr.continuousOn] at hadj_r
        simp_rw [Real.toNNReal_coe] at hadj_r
        have hadj_s := integral_Ioc_nnvolume_sub hab le_rfl
          ((integrableOn_Iic_iff_Ioc_rs b).mpr hcs.integrableOn_Ioc)
        linarith
    rw [← intervalIntegral.integral_of_le t.coe_nonneg,
      ← (integral_add_jumpEpochs hJω (fun k ↦ (hk k).1) hl.1).2,
      ← (setIntegral_Ioc_add_jumpEpochs hJω (fun k ↦ (hk k).2.1) hl.2.1).2]
    simp only [fun k ↦ (hk k).2.2, hl.2.2]
  have hp1_lim : Tendsto
      (fun lam ↦ ∫ r in (0 : ℝ)..(t : ℝ), partial1 (f (Jω r.toNNReal)) r (F lam r.toNNReal ω))
      atTop (𝓝 (∫ s in Iic t, partial1 (f (Jω s)) s (W s ω) ∂nnvolume)) := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]; rw [← hp1_eq_nn]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ∑ i ∈ S_J, max (B_fn i) 0)
      (.of_forall fun lam ↦ (hint1 lam).aestronglyMeasurable)
      ((hF_convω.eventually (Iio_mem_nhds zero_lt_one)).mono fun lam hlam ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
        (((hf (Jω r.toNNReal)).isC11.continuous_partial1.comp
          (continuous_const.prodMk continuous_id)).tendsto (W r.toNNReal ω)).comp
          (hpt_conv _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
    have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have hJ_mem : Jω r.toNNReal ∈ S_J := by
      rcases mem_Ico_or_Icc_jumpEpoch Jω hr_le with ⟨k, hk⟩ | hk
      · dsimp only [Jω]; rw [hJω.eq_on_Ico_jumpEpoch k hk]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · dsimp only [Jω]; rw [hJω.eq_on_Icc_last_jumpEpoch hk]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hdiff_le : |F lam r.toNNReal ω - W r.toNNReal ω| ≤ 1 :=
      (abs_le_supNormOn_of_continuousOn
        ((continuousOn_nnreal_of_continuousOn_Icc (hF_contω lam)).sub hcW.continuousOn)
        hr_le).trans hlam.le
    have hW_le : |W r.toNNReal ω| ≤ supNormOn t (fun s ↦ W s ω) :=
      abs_le_supNormOn_of_continuousOn hcW.continuousOn hr_le
    have hx_R : F lam r.toNNReal ω ∈ Icc (-R) R := abs_le.mp <| by
      have htri : |F lam r.toNNReal ω| ≤ |F lam r.toNNReal ω - W r.toNNReal ω| + |W r.toNNReal ω| :=
        by simpa using abs_add_le (F lam r.toNNReal ω - W r.toNNReal ω) (W r.toNNReal ω)
      dsimp only [R]; linarith
    rw [Real.norm_eq_abs]; exact (hB_fn _ (r, F lam r.toNNReal ω) ⟨⟨hr.1.le, hr.2⟩, hx_R⟩).trans
      ((le_max_left _ _).trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) hJ_mem))
  refine ((((hflim (Jω t) t le_rfl).sub (hflim (Jω 0) 0 zero_le)).sub hp1_lim).sub
    (tendsto_finset_sum_rs (jumpTimesFinset Jω t) fun s hs ↦
      (hflim _ s (mem_jumpTimesSet_iff.mp ((mem_jumpTimesFinset_iff hJω).mp hs)).2.1).sub
        (hflim _ s
          (mem_jumpTimesSet_iff.mp ((mem_jumpTimesFinset_iff hJω).mp hs)).2.1))).congr'
            (.of_forall fun lam ↦ by
      have h0 := regimeSwitching_ito_bv_stieltjes hf hJω
        (Z := fun r : ℝ ↦ F lam r.toNNReal ω) (hF_contω lam) (hF_bvω lam)
      simp_rw [Real.toNNReal_coe, Real.toNNReal_zero, hp2] at h0
      dsimp only [Jω]; rw [NNReal.coe_zero]; linarith) |>.trans_eq ?_
  have hd_split : ∫ s in Iic t,
      (partial1 (f (Jω s)) s (W s ω) + (1 / 2) * partial2 (ψ (Jω s)) s (W s ω)) ∂nnvolume =
      (∫ s in Iic t, partial1 (f (Jω s)) s (W s ω) ∂nnvolume) +
      (1 / 2) * ∫ s in Iic t, partial2 (ψ (Jω s)) s (W s ω) ∂nnvolume := by
    rw [integral_add
        (integrableOn_Iic_piecewise_jumpPath hJω (fun i (s : ℝ≥0) ↦ partial1 (f i) s (W s ω)) t
          fun i _ _ _ _ ↦ ((hf i).isC11.continuous_partial1.comp
            (NNReal.continuous_coe.prodMk hcW)).integrableOn_Ioc)
        (integrableOn_Iic_piecewise_jumpPath hJω
          (fun i (s : ℝ≥0) ↦ (1 / 2) * partial2 (ψ i) s (W s ω)) t fun i _ _ _ _ ↦
            (continuous_const.mul ((hψ i).continuous_partial2.comp
              (NNReal.continuous_coe.prodMk hcW))).integrableOn_Ioc),
      integral_const_mul]
  have hW_at_t := hItoW t
  simp only [hp2, hp22, Pi.one_apply, mul_one, mul_zero, add_zero, one_pow] at hW_at_t
  congr 1; dsimp only [Jω] at *; simp only [NNReal.coe_zero] at *; linarith [hW_at_t, hd_split]

end StratonovichLimit

end Papers.arxiv_2101_03250
