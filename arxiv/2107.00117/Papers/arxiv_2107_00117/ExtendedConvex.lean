module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.PolarityHorizon
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Extended-Real Convex Functions, Epigraphical Closure, Relative Closedness, and Support Duality

Extended-real convex-analytic preliminaries from Section 2 (lines 334–414),
affine majorization from Section 4.2–4.3, and support-function / indicator conjugacy bridges from
Section 4.1 (lines 1100–1118) of `arXiv:2107.00117v1` under standard Lean axioms:
`horizonCone_closedConvexHull_eq`, `effDom`, `IsProperFun`, `epigraph`, `strictEpigraph`,
`graphEReal`, `IsConvexFun`, Lemma 2 (`isConvexFun_of_tendsto`), `IsClosedFun`, `gammaSet`,
`gamma0Set`, `clFun` and finite-dimensional relative-interior / affine-minorant properties,
`IsAffineMajorantOn`, `HasAffineMajorantOn`, `IsRelClosedFun`, `gamma0OnSet`, Lemma 3
(`mem_gamma0OnSet_effDom_iff_eq_clFun`), Remark 4 (`mem_gamma0OnSet_of_mem_gamma0Set`,
`charIndicator_Ioo_mem_gamma0OnSet_not_gamma0Set`), and support-function duality
(`supportFun_closedConvexHull_eq`, `supportFun_add_eq`,
`supportFun_cone_eq_charIndicator_polarCone`).

On line 352 of `arXiv:2107.00117v1`, `\epi f` is written with `<` instead of `\le`, whereas lines
374, 380, 405–408, and 413 use `f(x) \le \alpha`; convexity of the strict and non-strict epigraphs
is proved equivalent in `convex_strictEpigraph_iff_isConvexFun`.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Closed convex hull and horizon cone -/

/-- Remark 33: the horizon cone of `closedConvexHull ℝ S` coincides with that
of `convexHull ℝ S`. -/
@[simp] theorem horizonCone_closedConvexHull_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Set E) :
    horizonCone (closedConvexHull ℝ S) = horizonCone (convexHull ℝ S) := by
  rw [closedConvexHull_eq_closure_convexHull, horizonCone_closure_eq]

/-! ### Extended-real functions, convexity, pointwise limits, and lower semicontinuity -/

section ExtendedRealDefs

private lemma ereal_le_iff_forall_coe_ge {a b : EReal} :
    a ≤ b ↔ ∀ r : ℝ, b ≤ (r : EReal) → a ≤ (r : EReal) := by
  refine ⟨fun hab _ hbr ↦ hab.trans hbr, fun h ↦ ?_⟩
  induction b with
  | top => exact le_top
  | coe r => exact h r le_rfl
  | bot =>
    induction a with
    | bot => exact le_rfl
    | coe s => exact absurd (h (s - 1) bot_le) (by norm_cast; linarith)
    | top => exact absurd (top_le_iff.mp (h 0 bot_le)) (EReal.coe_ne_top 0)

private lemma ereal_eq_iff_forall_coe_ge {a b : EReal} :
    a = b ↔ ∀ r : ℝ, a ≤ (r : EReal) ↔ b ≤ (r : EReal) :=
  ⟨fun h r ↦ by rw [h], fun h ↦ le_antisymm
    (ereal_le_iff_forall_coe_ge.mpr fun r hr ↦ (h r).mpr hr)
    (ereal_le_iff_forall_coe_ge.mpr fun r hr ↦ (h r).mp hr)⟩

private lemma exists_coe_between_ereal {a b : EReal} (hab : a < b) :
    ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  induction a with
  | bot =>
    induction b with
    | bot => exact absurd hab (lt_irrefl ⊥)
    | coe s => exact ⟨s - 1, EReal.bot_lt_coe _, by norm_cast; linarith⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe r =>
    induction b with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | coe s =>
      have hrs := EReal.coe_lt_coe_iff.mp hab
      exact ⟨(r + s) / 2, by norm_cast; linarith, by norm_cast; linarith⟩
    | top => exact ⟨r + 1, by norm_cast; linarith, EReal.coe_lt_top _⟩
  | top => exact absurd hab (not_lt_of_ge le_top)

/-- The *effective domain* $\mathrm{dom}\, f = \{x \mid f(x) < +\infty\}$. -/
def effDom {E : Type*} (f : E → EReal) : Set E := {x | f x < ⊤}
lemma effDom_def {E : Type*} (f : E → EReal) : effDom f = {x | f x < ⊤} := by rfl
@[simp, grind =] lemma mem_effDom_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effDom f ↔ f x < ⊤ := by rfl

/-- An extended-real function $f$ is *proper* if $\mathrm{dom}\, f \neq \emptyset$ and
$\forall x,\, f(x) \neq -\infty$. -/
def IsProperFun {E : Type*} (f : E → EReal) : Prop := (effDom f).Nonempty ∧ ∀ x, f x ≠ ⊥
lemma isProperFun_def {E : Type*} (f : E → EReal) :
    IsProperFun f = ((effDom f).Nonempty ∧ ∀ x, f x ≠ ⊥) := by rfl
@[simp, grind =] lemma isProperFun_iff {E : Type*} {f : E → EReal} :
    IsProperFun f ↔ (effDom f).Nonempty ∧ ∀ x, f x ≠ ⊥ := by rfl

/-- The *epigraph* $\mathrm{epi}\, f = \{(x, \alpha) \mid f(x) \le \alpha\}$. -/
def epigraph {E : Type*} (f : E → EReal) : Set (E × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}
lemma epigraph_def {E : Type*} (f : E → EReal) :
    epigraph f = {p | f p.1 ≤ (p.2 : EReal)} := by rfl
@[simp, grind =] lemma mem_epigraph_iff {E : Type*} {f : E → EReal} {p : E × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) := by rfl

/-- The *strict epigraph* $\{(x, \alpha) \mid f(x) < \alpha\}$. -/
def strictEpigraph {E : Type*} (f : E → EReal) : Set (E × ℝ) := {p | f p.1 < (p.2 : EReal)}
lemma strictEpigraph_def {E : Type*} (f : E → EReal) :
    strictEpigraph f = {p | f p.1 < (p.2 : EReal)} := by rfl
@[simp, grind =] lemma mem_strictEpigraph_iff {E : Type*} {f : E → EReal} {p : E × ℝ} :
    p ∈ strictEpigraph f ↔ f p.1 < (p.2 : EReal) := by rfl

/-- The *real graph* $\{(x, \alpha) \mid f(x) = \alpha\}$. -/
def graphEReal {E : Type*} (f : E → EReal) : Set (E × ℝ) := {p | f p.1 = (p.2 : EReal)}
lemma graphEReal_def {E : Type*} (f : E → EReal) :
    graphEReal f = {p | f p.1 = (p.2 : EReal)} := by rfl
@[simp, grind =] lemma mem_graphEReal_iff {E : Type*} {f : E → EReal} {p : E × ℝ} :
    p ∈ graphEReal f ↔ f p.1 = (p.2 : EReal) := by rfl

end ExtendedRealDefs

section ConvexFunctions
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- An extended-real function $f$ is *convex* if $\mathrm{epi}\, f$ is convex. -/
def IsConvexFun (f : E → EReal) : Prop := Convex ℝ (epigraph f)
lemma isConvexFun_def (f : E → EReal) : IsConvexFun f = Convex ℝ (epigraph f) := by rfl
@[simp, grind =] lemma isConvexFun_iff {f : E → EReal} :
    IsConvexFun f ↔ Convex ℝ (epigraph f) := by rfl

/-- The strict epigraph of `f` is convex if and only if `f` is convex (`epigraph f` is convex). -/
theorem convex_strictEpigraph_iff_isConvexFun {f : E → EReal} :
    Convex ℝ (strictEpigraph f) ↔ IsConvexFun f := by
  rw [isConvexFun_iff]; constructor
  · rintro hstrict ⟨x, α⟩ hp ⟨y, β⟩ hq a b ha hb hab
    rw [mem_epigraph_iff] at hp hq ⊢; dsimp only at hp hq
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    by_contra hlt; push Not at hlt; obtain ⟨r, hcr, hrf⟩ := exists_coe_between_ereal hlt
    set ε := r - (a * α + b * β)
    have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcr)
    have hcomb := hstrict (x := (x, α + ε)) (y := (y, β + ε))
      (mem_strictEpigraph_iff.mpr
        (hp.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α hε))))
      (mem_strictEpigraph_iff.mpr
        (hq.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right β hε)))) ha hb hab
    rw [mem_strictEpigraph_iff] at hcomb
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hr_eq : a * (α + ε) + b * (β + ε) = r := by dsimp only [ε]; linear_combination ε * hab
    rw [hr_eq] at hcomb; exact (lt_self_iff_false _).mp (hrf.trans hcomb)
  · rintro hepi ⟨x, α⟩ hp ⟨y, β⟩ hq a b ha hb hab
    rw [mem_strictEpigraph_iff] at hp hq ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hq
    · rcases hb.eq_or_lt with rfl | hb_pos
      · simp only [add_zero] at hab; subst hab; simpa using hp
      · obtain ⟨α', hpα', hα'⟩ := exists_coe_between_ereal hp
        obtain ⟨β', hqβ', hβ'⟩ := exists_coe_between_ereal hq
        replace hα' := EReal.coe_lt_coe_iff.mp hα'; replace hβ' := EReal.coe_lt_coe_iff.mp hβ'
        have hcomb := hepi (x := (x, α')) (y := (y, β'))
          (mem_epigraph_iff.mpr hpα'.le) (mem_epigraph_iff.mpr hqβ'.le) ha hb hab
        rw [mem_epigraph_iff] at hcomb
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb ⊢
        exact hcomb.trans_lt (EReal.coe_lt_coe_iff.mpr (by nlinarith))

/-- For `f : E → EReal` never taking `⊥`, `IsConvexFun f` is equivalent to
`ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal)`. -/
theorem isConvexFun_iff_convexOn_toReal {f : E → EReal} (hf_bot : ∀ x, f x ≠ ⊥) :
    IsConvexFun f ↔ ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal) := by
  have hdom : {x : E | f x ≠ ⊤} = effDom f := by ext x; simp [lt_top_iff_ne_top]
  rw [isConvexFun_iff, epigraph_def]
  refine ⟨fun hf ↦ hdom ▸ TauCeti.convexOn_toReal hf hf_bot, fun hconv ↦ ?_⟩
  classical
  have hf_ite : ∀ x : E, (if x ∈ effDom f then ((f x).toReal : EReal) else ⊤) = f x := fun x ↦ by
    split_ifs with hx
    · exact EReal.coe_toReal (lt_top_iff_ne_top.mp hx) (hf_bot x)
    · rw [mem_effDom_iff, not_lt_top_iff] at hx; exact hx.symm
  simpa only [hf_ite] using (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := effDom f) (u := fun x ↦ (f x).toReal)).mp hconv

/-- Secant characterization of `IsConvexFun` when `∀ x, f x ≠ ⊥`. -/
theorem isConvexFun_iff_secant {f : E → EReal} (hf_bot : ∀ x, f x ≠ ⊥) :
    IsConvexFun f ↔ Convex ℝ (effDom f) ∧
      ∀ x ∈ effDom f, ∀ y ∈ effDom f, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        f (α • x + (1 - α) • y) ≤ (α : EReal) * f x + ((1 - α : ℝ) : EReal) * f y := by
  rw [isConvexFun_iff_convexOn_toReal hf_bot]
  have hcoe : ∀ {z : E}, z ∈ effDom f → f z = ((f z).toReal : EReal) := fun hz ↦
    (EReal.coe_toReal (lt_top_iff_ne_top.mp hz) (hf_bot _)).symm
  refine ⟨fun ⟨hdom, hsec⟩ ↦ ⟨hdom, fun x hx y hy α hα ↦ ?_⟩, fun ⟨hdom, hsec⟩ ↦ ⟨hdom, ?_⟩⟩
  · have hz := hdom hx hy hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
    rw [hcoe hx, hcoe hy, hcoe hz, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hsec hx hy hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
  · intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simp
    · rcases hb.eq_or_lt with rfl | hb_pos
      · simp only [add_zero] at hab; subst hab; simp
      · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
        have hle := hsec x hx y hy a ⟨ha_pos, by linarith⟩
        rw [hcoe hx, hcoe hy, hcoe (hdom hx hy ha hb_pos.le hab), ← EReal.coe_mul,
          ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        dsimp only [smul_eq_mul]; exact hle

/-- Pointwise convergence preserves convexity (Lemma 2). -/
theorem isConvexFun_of_tendsto {fseq : ℕ → E → EReal} {f : E → EReal}
    (hlim : ∀ x, Tendsto (fun k ↦ fseq k x) atTop (𝓝 (f x)))
    (hconv : ∀ᶠ k in atTop, IsConvexFun (fseq k)) : IsConvexFun f := by
  rw [isConvexFun_iff]; rintro ⟨x, α⟩ hp ⟨y, β⟩ hq a b ha hb hab
  rw [mem_epigraph_iff] at hp hq ⊢; dsimp only at hp hq
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  by_contra hlt; push Not at hlt; obtain ⟨r, hcr, hrf⟩ := exists_coe_between_ereal hlt
  set ε := r - (a * α + b * β)
  have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcr)
  have hp_ev := (hlim x).eventually
    (Iio_mem_nhds (hp.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α hε))))
  have hq_ev := (hlim y).eventually
    (Iio_mem_nhds (hq.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right β hε))))
  have hcomb_ev : ∀ᶠ k in atTop, fseq k (a • x + b • y) ≤ (r : EReal) := by
    filter_upwards [hconv, hp_ev, hq_ev] with k hk hkp hkq
    have hmem := hk (x := (x, α + ε)) (y := (y, β + ε))
      (mem_epigraph_iff.mpr hkp.le) (mem_epigraph_iff.mpr hkq.le) ha hb hab
    rw [mem_epigraph_iff] at hmem; simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
    have hr_eq : a * (α + ε) + b * (β + ε) = r := by dsimp only [ε]; linear_combination ε * hab
    rwa [hr_eq] at hmem
  exact (lt_self_iff_false _).mp (hrf.trans_le (le_of_tendsto (hlim (a • x + b • y)) hcomb_ev))

end ConvexFunctions

/-- The class $\Gamma(E)$ of proper convex extended-real functions on $E$. -/
def gammaSet (E : Type*) [AddCommMonoid E] [Module ℝ E] : Set (E → EReal) :=
  {f | IsProperFun f ∧ IsConvexFun f}
lemma gammaSet_def (E : Type*) [AddCommMonoid E] [Module ℝ E] :
    gammaSet E = {f | IsProperFun f ∧ IsConvexFun f} := by rfl
@[simp, grind =] lemma mem_gammaSet_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} : f ∈ gammaSet E ↔ IsProperFun f ∧ IsConvexFun f := by rfl

section ClosedFunctions
variable {E : Type*} [TopologicalSpace E]

/-- An extended-real function $f$ is *closed* if $\mathrm{epi}\, f$ is closed in
$E \times \mathbb{R}$. -/
def IsClosedFun (f : E → EReal) : Prop := IsClosed (epigraph f)
lemma isClosedFun_def (f : E → EReal) : IsClosedFun f = IsClosed (epigraph f) := by rfl
@[simp, grind =] lemma isClosedFun_iff {f : E → EReal} :
    IsClosedFun f ↔ IsClosed (epigraph f) := by rfl

/-- Over any topological space `E`, `IsClosedFun f` is equivalent to `LowerSemicontinuous f`. -/
theorem isClosedFun_iff_lowerSemicontinuous {f : E → EReal} :
    IsClosedFun f ↔ LowerSemicontinuous f := by
  rw [isClosedFun_iff]
  refine ⟨fun hcl ↦ lowerSemicontinuous_iff_isClosed_preimage.mpr fun y ↦ ?_, fun hlsc ↦
    hlsc.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))⟩
  induction y with
  | top => convert isClosed_univ using 1; ext x; simp
  | coe r => exact hcl.preimage (continuous_id.prodMk continuous_const)
  | bot =>
    have hEq : f ⁻¹' Set.Iic ⊥ = ⋂ r : ℝ, (fun x : E ↦ (x, r)) ⁻¹' epigraph f := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, mem_epigraph_iff]
      exact ⟨fun h r ↦ h.trans bot_le, fun h ↦ ereal_le_iff_forall_coe_ge.mpr fun r _ ↦ h r⟩
    rw [hEq]; exact isClosed_iInter fun r ↦ hcl.preimage (continuous_id.prodMk continuous_const)

/-! ### Epigraphical closure `clFun` and finite-dimensional convex envelopes -/

/-- The *epigraphical closure* (lower-semicontinuous hull) $\mathrm{cl}\, f$. -/
noncomputable def clFun (f : E → EReal) (x : E) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (x, r) ∈ closure (epigraph f)})
lemma clFun_def (f : E → EReal) : clFun f = fun x ↦
    sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (x, r) ∈ closure (epigraph f)}) := by rfl
@[simp, grind =] lemma clFun_apply (f : E → EReal) (x : E) :
    clFun f x = sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (x, r) ∈ closure (epigraph f)}) := by
  rfl

private lemma mem_closure_epigraph_of_le {f : E → EReal} {x : E} {r s : ℝ}
    (hr : (x, r) ∈ closure (epigraph f)) (hrs : r ≤ s) : (x, s) ∈ closure (epigraph f) := by
  let g : E × ℝ → E × ℝ := fun p ↦ (p.1, p.2 + (s - r))
  have hg : Continuous g := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hsub : g '' epigraph f ⊆ epigraph f := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_epigraph_iff.mpr
      ((mem_epigraph_iff.mp hp).trans (EReal.coe_le_coe_iff.mpr (by linarith)))
  simpa [g] using closure_mono hsub (image_closure_subset_closure_image hg ⟨(x, r), hr, rfl⟩)

/-- Over any topological space `E`, `epigraph (clFun f) = closure (epigraph f)`. -/
theorem epigraph_clFun_eq_closure_epigraph (f : E → EReal) :
    epigraph (clFun f) = closure (epigraph f) := by
  ext ⟨x, α⟩; rw [mem_epigraph_iff, clFun_apply]; dsimp only
  refine ⟨fun hle ↦ ?_, fun hmem ↦ sInf_le ⟨α, hmem, rfl⟩⟩
  have hseq : ∀ k : ℕ, (x, α + 1 / ((k : ℝ) + 1)) ∈ closure (epigraph f) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨r, hr, rfl⟩, hr_lt⟩ := sInf_lt_iff.mp
      (hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α hk_pos)))
    exact mem_closure_epigraph_of_le hr (EReal.coe_lt_coe_iff.mp hr_lt).le
  have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun k : ℕ ↦ (x, α + 1 / ((k : ℝ) + 1))) atTop (𝓝 (x, α)) :=
    tendsto_const_nhds.prodMk_nhds (by simpa using (tendsto_const_nhds (x := α)).add ht0)
  exact isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall hseq)

/-- `clFun f` is always closed. -/
theorem isClosedFun_clFun (f : E → EReal) : IsClosedFun (clFun f) := by
  rw [isClosedFun_iff, epigraph_clFun_eq_closure_epigraph]; exact isClosed_closure

/-- Pointwise minorization `clFun f x ≤ f x`. -/
theorem clFun_le (f : E → EReal) (x : E) : clFun f x ≤ f x := by
  refine ereal_le_iff_forall_coe_ge.mpr fun r hr ↦ ?_
  change (x, r) ∈ epigraph (clFun f)
  rw [epigraph_clFun_eq_closure_epigraph]; exact subset_closure (mem_epigraph_iff.mpr hr)

/-- If `f` is already closed, `clFun f = f`. -/
theorem clFun_eq_self_of_isClosedFun {f : E → EReal} (hf : IsClosedFun f) : clFun f = f := by
  ext x; refine ereal_eq_iff_forall_coe_ge.mpr fun r ↦ ?_
  change (x, r) ∈ epigraph (clFun f) ↔ (x, r) ∈ epigraph f
  rw [epigraph_clFun_eq_closure_epigraph, hf.closure_eq]

/-- Inclusion of effective domains `effDom f ⊆ effDom (clFun f)`. -/
theorem effDom_subset_effDom_clFun (f : E → EReal) : effDom f ⊆ effDom (clFun f) :=
  fun x hx ↦ (clFun_le f x).trans_lt hx

private lemma effDom_clFun_subset_closure_effDom (f : E → EReal) :
    effDom (clFun f) ⊆ closure (effDom f) := by
  intro x hx; obtain ⟨r, hrf, _⟩ := exists_coe_between_ereal hx
  have hxr : (x, r) ∈ closure (epigraph f) := by
    rw [← epigraph_clFun_eq_closure_epigraph]; exact mem_epigraph_iff.mpr hrf.le
  have himg : Prod.fst '' epigraph f ⊆ effDom f := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_effDom_iff.mpr ((mem_epigraph_iff.mp hp).trans_lt (EReal.coe_lt_top _))
  exact closure_mono himg (image_closure_subset_closure_image continuous_fst ⟨(x, r), hxr, rfl⟩)

/-- Epigraphical closure of a characteristic indicator equals the indicator of the closure. -/
theorem clFun_charIndicator_eq (S : Set E) :
    clFun (VariationalAnalysis.charIndicator S) =
      VariationalAnalysis.charIndicator (closure S) := by
  have hepi : ∀ T : Set E,
      epigraph (VariationalAnalysis.charIndicator T) = T ×ˢ Set.Ici (0 : ℝ) := fun T ↦ by
    ext ⟨x, r⟩; by_cases hx : x ∈ T <;> simp [hx]
  ext x; refine ereal_eq_iff_forall_coe_ge.mpr fun r ↦ ?_
  change (x, r) ∈ epigraph (clFun _) ↔ (x, r) ∈ epigraph _
  rw [epigraph_clFun_eq_closure_epigraph, hepi S, hepi (closure S), closure_prod_eq,
    isClosed_Ici.closure_eq]

end ClosedFunctions

/-- The class $\Gamma_0(E)$ of closed proper convex extended-real functions on $E$. -/
def gamma0Set (E : Type*) [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] :
    Set (E → EReal) := {f | f ∈ gammaSet E ∧ IsClosedFun f}
lemma gamma0Set_def (E : Type*) [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] :
    gamma0Set E = {f | f ∈ gammaSet E ∧ IsClosedFun f} := by rfl
@[simp, grind =] lemma mem_gamma0Set_iff {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {f : E → EReal} : f ∈ gamma0Set E ↔ f ∈ gammaSet E ∧ IsClosedFun f := by rfl

/-- If `f` is convex in a topological real vector space with continuous operations, `clFun f` is
convex. -/
theorem isConvexFun_clFun {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] {f : E → EReal} (hf : IsConvexFun f) :
    IsConvexFun (clFun f) := by
  rw [isConvexFun_iff, epigraph_clFun_eq_closure_epigraph]; exact (isConvexFun_iff.mp hf).closure

section FiniteDimConvexEnvelope
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `f ∈ gammaSet E` in finite dimension, `clFun f x = f x` on
`intrinsicInterior ℝ (effDom f)`. -/
theorem clFun_eq_on_intrinsicInterior_effDom {f : E → EReal} (hf : f ∈ gammaSet E) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (effDom f)) : clFun f x = f x := by
  rcases hf with ⟨⟨_, hf_bot⟩, hf_conv⟩
  have hxD : x ∈ effDom f := intrinsicInterior_subset hx
  have hconvOn := (isConvexFun_iff_convexOn_toReal hf_bot).mp hf_conv
  refine le_antisymm (clFun_le f x) ?_
  rw [← EReal.coe_toReal (lt_top_iff_ne_top.mp hxD) (hf_bot x)]
  refine ereal_le_iff_forall_coe_ge.mpr fun r hr ↦ EReal.coe_le_coe_iff.mpr ?_
  have hxr : (x, r) ∈ closure (epigraph f) := by
    rw [← epigraph_clFun_eq_closure_epigraph]; exact mem_epigraph_iff.mpr hr
  obtain ⟨p, hp_epi, hp_lim⟩ := mem_closure_iff_seq_limit.mp hxr
  have hp1_lim := (continuous_fst.tendsto (x, r)).comp hp_lim
  obtain ⟨x', hx'_int, rfl⟩ := mem_intrinsicInterior.mp hx
  have hp1_aff : ∀ k, (p k).1 ∈ affineSpan ℝ (effDom f) := fun k ↦
    subset_affineSpan ℝ (effDom f)
      (mem_effDom_iff.mpr ((mem_epigraph_iff.mp (hp_epi k)).trans_lt (EReal.coe_lt_top _)))
  have hp1_sub : Tendsto (fun k ↦ (⟨(p k).1, hp1_aff k⟩ : affineSpan ℝ (effDom f)))
      atTop (𝓝 x') := tendsto_subtype_rng.mpr hp1_lim
  have hp1_ri : ∀ᶠ k in atTop, (p k).1 ∈ intrinsicInterior ℝ (effDom f) := by
    filter_upwards [hp1_sub.eventually (isOpen_interior.mem_nhds hx'_int)] with k hk
    exact mem_intrinsicInterior.mpr ⟨⟨(p k).1, hp1_aff k⟩, hk, rfl⟩
  have hflim : Tendsto (fun k ↦ (f (p k).1).toReal) atTop (𝓝 (f x').toReal) :=
    (hconvOn.continuousOn_intrinsicInterior (x' : E) hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp1_lim, hp1_ri⟩)
  have hfle : ∀ᶠ k in atTop, (f (p k).1).toReal ≤ (p k).2 :=
    Filter.Eventually.of_forall fun k ↦ by
      simpa using EReal.toReal_le_toReal (mem_epigraph_iff.mp (hp_epi k)) (hf_bot _)
        (EReal.coe_ne_top _)
  exact le_of_tendsto_of_tendsto hflim ((continuous_snd.tendsto ((x' : E), r)).comp hp_lim) hfle

/-- In a finite-dimensional real inner product space, `f ∈ gammaSet E` implies
`clFun f ∈ gamma0Set E`. -/
theorem clFun_mem_gamma0Set {f : E → EReal} (hf : f ∈ gammaSet E) : clFun f ∈ gamma0Set E := by
  have hD_conv := ((isConvexFun_iff_convexOn_toReal hf.1.2).mp hf.2).1
  obtain ⟨x₀, hx₀⟩ := hf.1.1.intrinsicInterior hD_conv
  have hx₀D : x₀ ∈ effDom f := intrinsicInterior_subset hx₀
  have hcl_x₀ : clFun f x₀ = f x₀ := clFun_eq_on_intrinsicInterior_effDom hf hx₀
  have hcl_conv : IsConvexFun (clFun f) := isConvexFun_clFun hf.2
  refine mem_gamma0Set_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨⟨⟨x₀, effDom_subset_effDom_clFun f hx₀D⟩,
    fun z hz_bot ↦ ?_⟩, hcl_conv⟩, isClosedFun_clFun f⟩
  set A := affineSpan ℝ (effDom f)
  have hzA : z ∈ A := by
    have hsub_epi : epigraph f ⊆ (A : Set E) ×ˢ Set.univ := fun p hp ↦
      ⟨subset_affineSpan ℝ (effDom f)
        (mem_effDom_iff.mpr ((mem_epigraph_iff.mp hp).trans_lt (EReal.coe_lt_top _))), trivial⟩
    have hz0 : (z, (0 : ℝ)) ∈ closure (epigraph f) := by
      rw [← epigraph_clFun_eq_closure_epigraph, mem_epigraph_iff, hz_bot]; exact bot_le
    exact (closure_minimal hsub_epi
      ((AffineSubspace.isClosed_of_finiteDimensional A).prod isClosed_univ) hz0).1
  obtain ⟨δ, hδ_pos, hδ_dom⟩ := Metric.eventually_nhds_iff_ball.mp
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx₀).2
  set ε := δ / (2 * (‖z - x₀‖ + 1)); have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  let w : E := x₀ - ε • (z - x₀)
  have hwD : w ∈ effDom f := by
    refine hδ_dom w ?_ ?_
    · simp only [w, Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hε_pos]
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (z - x₀)]
    · have hz_x₀ : z - x₀ ∈ A.direction := by
        simpa only [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction hzA (subset_affineSpan ℝ (effDom f) hx₀D)
      have hv : -(ε • (z - x₀)) ∈ A.direction :=
        Submodule.neg_mem _ (Submodule.smul_mem _ ε hz_x₀)
      simpa only [w, vadd_eq_add, sub_eq_neg_add] using
        AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ (effDom f) hx₀D)
  set r₀ := (f x₀).toReal; set rw := (f w).toReal; set m := ((1 + ε) * (r₀ - 1) - rw) / ε
  have hcomb := hcl_conv (x := (z, m)) (y := (w, rw))
    (by rw [mem_epigraph_iff, hz_bot]; exact bot_le)
    (mem_epigraph_iff.mpr ((clFun_le f w).trans (EReal.le_coe_toReal (lt_top_iff_ne_top.mp hwD))))
    (a := ε / (1 + ε)) (b := 1 / (1 + ε)) (by positivity) (by positivity) (by field_simp; ring)
  rw [mem_epigraph_iff] at hcomb
  have hx₀_eq : (ε / (1 + ε)) • z + (1 / (1 + ε)) • w = x₀ := by
    dsimp only [w]; match_scalars <;> field_simp <;> ring
  have hm_eq : (ε / (1 + ε)) * m + (1 / (1 + ε)) * rw = r₀ - 1 := by
    dsimp only [m]; field_simp; ring
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx₀_eq, hm_eq] at hcomb
  rw [hcl_x₀, ← EReal.coe_toReal (lt_top_iff_ne_top.mp hx₀D) (hf.1.2 x₀),
    EReal.coe_le_coe_iff] at hcomb
  linarith

/-- Every `f ∈ gammaSet E` on a finite-dimensional real inner product space admits an affine
minorant `x ↦ inner ℝ a x + β`. -/
theorem exists_affine_minorant_of_mem_gammaSet {f : E → EReal} (hf : f ∈ gammaSet E) :
    ∃ (a : E) (β : ℝ), ∀ x : E, ((inner ℝ a x + β : ℝ) : EReal) ≤ f x := by
  obtain ⟨⟨⟨⟨x₀, hx₀⟩, hbot⟩, hconv⟩, hclosed⟩ := clFun_mem_gamma0Set hf
  have ht : (((clFun f x₀).toReal - 1 : ℝ) : EReal) < clFun f x₀ := by
    conv_rhs => rw [← EReal.coe_toReal (lt_top_iff_ne_top.mp hx₀) (hbot x₀)]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨ℓ, β, hle, -⟩ := TauCeti.exists_affine_le_of_lt hconv
    (isClosedFun_iff_lowerSemicontinuous.mp hclosed) hbot ht
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, β, fun x ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]; exact (hle x).trans (clFun_le f x)

/-- In finite dimension, taking `clFun` preserves `intrinsicInterior` of `effDom f`. -/
theorem intrinsicInterior_effDom_clFun_eq {f : E → EReal} (hf : f ∈ gammaSet E) :
    intrinsicInterior ℝ (effDom (clFun f)) = intrinsicInterior ℝ (effDom f) := by
  have hsub₁ := effDom_subset_effDom_clFun f
  have hsub₂ := effDom_clFun_subset_closure_effDom f
  have haff_eq : affineSpan ℝ (effDom (clFun f)) = affineSpan ℝ (effDom f) :=
    le_antisymm ((affineSpan_mono ℝ hsub₂).trans_eq (affineSpan_closure_eq (effDom f)))
      (affineSpan_mono ℝ hsub₁)
  have hD_conv := ((isConvexFun_iff_convexOn_toReal hf.1.2).mp hf.2).1
  refine Set.Subset.antisymm ?_
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq hsub₁ haff_eq.symm)
  have haff_cl : affineSpan ℝ (effDom (clFun f)) = affineSpan ℝ (closure (effDom f)) := by
    rw [affineSpan_closure_eq, haff_eq]
  exact (TauCeti.intrinsicInterior_mono_of_affineSpan_eq hsub₂ haff_cl).trans_eq
    (intrinsicInterior_closure_eq_intrinsicInterior hD_conv)

/-- Radial approximation from `intrinsicInterior ℝ (effDom f)` to `clFun f x` on
`effDom (clFun f)`. -/
theorem exists_seq_intrinsicInterior_tendsto_clFun {f : E → EReal} (hf : f ∈ gammaSet E)
    {x : E} (hx : x ∈ effDom (clFun f)) :
    ∃ seq : ℕ → E, (∀ k, seq k ∈ intrinsicInterior ℝ (effDom f)) ∧
      Tendsto seq atTop (𝓝 x) ∧ Tendsto (fun k ↦ f (seq k)) atTop (𝓝 (clFun f x)) := by
  obtain ⟨⟨⟨_, hcl_bot⟩, hcl_conv⟩, hcl_closed⟩ := clFun_mem_gamma0Set hf
  have hD_conv := ((isConvexFun_iff_convexOn_toReal hf.1.2).mp hf.2).1
  obtain ⟨x₀, hx₀⟩ := hf.1.1.intrinsicInterior hD_conv
  have hx_ic : x ∈ intrinsicClosure ℝ (effDom f) := by
    rw [intrinsicClosure_eq_closure]; exact effDom_clFun_subset_closure_effDom f hx
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let seq : ℕ → E := fun k ↦ t k • x₀ + (1 - t k) • x
  have hmem : ∀ k, seq k ∈ intrinsicInterior ℝ (effDom f) := fun k ↦
    hD_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀ hx_ic
      ⟨t k, 1 - t k, by dsimp only [t]; positivity,
        sub_pos.mpr (by dsimp only [t]; rw [div_lt_one (by positivity)]; linarith),
        add_sub_cancel _ _, rfl⟩
  have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    simpa using (ht0.smul_const x₀).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).smul_const x)
  refine ⟨seq, hmem, hseq_lim, ?_⟩
  have hx₀_dom := effDom_subset_effDom_clFun f (intrinsicInterior_subset hx₀)
  set r := (clFun f x).toReal; set r₀ := (clFun f x₀).toReal
  have hr_eq : clFun f x = (r : EReal) :=
    (EReal.coe_toReal (lt_top_iff_ne_top.mp hx) (hcl_bot x)).symm
  have hdom_k : ∀ k, seq k ∈ effDom (clFun f) := fun k ↦
    effDom_subset_effDom_clFun f (intrinsicInterior_subset (hmem k))
  have hfeq : ∀ k, f (seq k) = ((clFun f (seq k)).toReal : EReal) := fun k ↦
    (clFun_eq_on_intrinsicInterior_effDom hf (hmem k)).symm.trans
      (EReal.coe_toReal (lt_top_iff_ne_top.mp (hdom_k k)) (hcl_bot _)).symm
  have hreal_lim : Tendsto (fun k ↦ (clFun f (seq k)).toReal) atTop (𝓝 r) := by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hlsc := isClosedFun_iff_lowerSemicontinuous.mp hcl_closed
      have hx_mem : x ∈ clFun f ⁻¹' Set.Ioi (a : EReal) := by
        simp only [Set.mem_preimage, Set.mem_Ioi, hr_eq, EReal.coe_lt_coe_iff]; exact ha
      filter_upwards [hseq_lim.eventually ((hlsc.isOpen_preimage a).mem_nhds hx_mem)] with k hk
      simp only [Set.mem_Ioi] at hk
      rwa [← EReal.coe_toReal (lt_top_iff_ne_top.mp (hdom_k k)) (hcl_bot _),
        EReal.coe_lt_coe_iff] at hk
    · have hub_lim : Tendsto (fun k ↦ t k * r₀ + (1 - t k) * r) atTop (𝓝 r) := by
        simpa using (ht0.mul_const r₀).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).mul_const r)
      filter_upwards [hub_lim.eventually (Iio_mem_nhds hb)] with k hk_lt
      have ht1_nn : 0 ≤ 1 - t k := by
        dsimp only [t]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hle_k := TauCeti.le_coe_of_convex_epigraph hcl_conv
        (lt_top_iff_ne_top.mp hx₀_dom) (lt_top_iff_ne_top.mp hx)
        (by dsimp only [t]; positivity) ht1_nn (add_sub_cancel _ _)
      rw [← EReal.coe_toReal (lt_top_iff_ne_top.mp (hdom_k k)) (hcl_bot _),
        EReal.coe_le_coe_iff] at hle_k
      exact hle_k.trans_lt hk_lt
  rw [hr_eq, funext hfeq]; exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_lim

end FiniteDimConvexEnvelope

/-! ### Relative `D`-closedness, `\Gamma_0(D)`, Lemma 3, and Remark 4 -/

section RelativeClosedness
variable {E : Type*} [TopologicalSpace E]

/-- An extended-real function $f$ is *$D$-closed* if $\mathrm{epi}\, f$ is closed in
$D \times \mathbb{R}$. -/
def IsRelClosedFun (D : Set E) (f : E → EReal) : Prop :=
  IsClosed ((Subtype.val : D ×ˢ (Set.univ : Set ℝ) → E × ℝ) ⁻¹' epigraph f)
lemma isRelClosedFun_def (D : Set E) (f : E → EReal) : IsRelClosedFun D f =
    IsClosed ((Subtype.val : D ×ˢ (Set.univ : Set ℝ) → E × ℝ) ⁻¹' epigraph f) := by rfl

/-- Characterization of `IsRelClosedFun D f` via intersection with a closed subset of `E × ℝ`. -/
theorem isRelClosedFun_iff_exists_closed {D : Set E} {f : E → EReal} :
    IsRelClosedFun D f ↔
      ∃ C : Set (E × ℝ), IsClosed C ∧ epigraph f ∩ (D ×ˢ Set.univ) = C ∩ (D ×ˢ Set.univ) := by
  rw [isRelClosedFun_def, isClosed_induced_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext p; by_cases hp : p ∈ D ×ˢ (Set.univ : Set ℝ)
    · have hsub := Set.ext_iff.mp h ⟨p, hp⟩
      simp only [Set.mem_preimage] at hsub; simp [hp, hsub]
    · simp [hp]
  · ext ⟨p, hp⟩; simpa [hp] using (Set.ext_iff.mp h p).symm

/-- Subspace-closure characterization of `IsRelClosedFun D f` for arbitrary `D ⊆ E`. -/
theorem isRelClosedFun_iff_closure_inter {D : Set E} {f : E → EReal} :
    IsRelClosedFun D f ↔
      epigraph f ∩ (D ×ˢ Set.univ) =
        closure (epigraph f ∩ (D ×ˢ Set.univ)) ∩ (D ×ˢ Set.univ) := by
  rw [isRelClosedFun_iff_exists_closed]
  refine ⟨?_, fun h ↦ ⟨closure (epigraph f ∩ (D ×ˢ Set.univ)), isClosed_closure, h⟩⟩
  rintro ⟨C, hC, hEq⟩
  refine Set.Subset.antisymm (fun p hp ↦ ⟨subset_closure hp, hp.2⟩) fun p ⟨hp_cl, hpD⟩ ↦ ?_
  rw [hEq]; exact ⟨closure_minimal (hEq.trans_subset Set.inter_subset_left) hC hp_cl, hpD⟩

/-- When `effDom f ⊆ D`, `IsRelClosedFun D f` holds iff
`epigraph f = closure (epigraph f) ∩ (D ×ˢ Set.univ)`. -/
theorem isRelClosedFun_iff_closure_epigraph_inter {D : Set E} {f : E → EReal}
    (hD : effDom f ⊆ D) :
    IsRelClosedFun D f ↔ epigraph f = closure (epigraph f) ∩ (D ×ˢ Set.univ) := by
  have hinter : epigraph f ∩ (D ×ˢ Set.univ) = epigraph f :=
    Set.inter_eq_left.mpr fun p hp ↦
      ⟨hD (mem_effDom_iff.mpr ((mem_epigraph_iff.mp hp).trans_lt (EReal.coe_lt_top _))), trivial⟩
  rw [isRelClosedFun_iff_closure_inter, hinter]

/-- The class $\Gamma_0(D)$ of proper convex `$D$-closed` extended-real functions on $E$. -/
def gamma0OnSet [AddCommMonoid E] [Module ℝ E] (D : Set E) : Set (E → EReal) :=
  {f | f ∈ gammaSet E ∧ IsRelClosedFun D f}
lemma gamma0OnSet_def [AddCommMonoid E] [Module ℝ E] (D : Set E) :
    gamma0OnSet D = {f | f ∈ gammaSet E ∧ IsRelClosedFun D f} := by rfl
@[simp, grind =] lemma mem_gamma0OnSet_iff [AddCommMonoid E] [Module ℝ E] {D : Set E}
    {f : E → EReal} : f ∈ gamma0OnSet D ↔ f ∈ gammaSet E ∧ IsRelClosedFun D f := by rfl

/-- Lemma 3: for `f ∈ gammaSet E`,
`f ∈ gamma0OnSet (effDom f)` iff `∀ x ∈ effDom f, f x = clFun f x`. -/
theorem mem_gamma0OnSet_effDom_iff_eq_clFun [AddCommMonoid E] [Module ℝ E] {f : E → EReal}
    (hf : f ∈ gammaSet E) :
    f ∈ gamma0OnSet (effDom f) ↔ ∀ x ∈ effDom f, f x = clFun f x := by
  rw [mem_gamma0OnSet_iff, and_iff_right hf,
    isRelClosedFun_iff_closure_epigraph_inter Set.Subset.rfl,
    ← epigraph_clFun_eq_closure_epigraph]
  refine ⟨fun hepi x hx ↦ ereal_eq_iff_forall_coe_ge.mpr fun r ↦ by
    simpa [hx] using Set.ext_iff.mp hepi (x, r), fun hEq ↦ ?_⟩
  ext ⟨x, r⟩
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, mem_epigraph_iff]
  refine ⟨fun hfx ↦ ?_, fun ⟨hclx, hx⟩ ↦ (hEq x hx).trans_le hclx⟩
  have hx : x ∈ effDom f := mem_effDom_iff.mpr (hfx.trans_lt (EReal.coe_lt_top r))
  exact ⟨(hEq x hx).symm.trans_le hfx, hx⟩

/-- Every `f ∈ gamma0Set E` belongs to `gamma0OnSet D` (Remark 4). -/
theorem mem_gamma0OnSet_of_mem_gamma0Set [AddCommMonoid E] [Module ℝ E] (D : Set E)
    {f : E → EReal} (hf : f ∈ gamma0Set E) : f ∈ gamma0OnSet D :=
  ⟨hf.1, hf.2.preimage continuous_subtype_val⟩

end RelativeClosedness

/-- Sequential `liminf` characterization of `$D$-closedness` in a metric space. -/
theorem isRelClosedFun_iff_seq_liminf {E : Type*} [MetricSpace E] {D : Set E} {f : E → EReal} :
    IsRelClosedFun D f ↔ ∀ (seq : ℕ → E) (x : E), (∀ k, seq k ∈ D) → x ∈ D →
      Tendsto seq atTop (𝓝 x) → f x ≤ liminf (fun k ↦ f (seq k)) atTop := by
  rw [isRelClosedFun_iff_closure_inter]; constructor
  · intro hcl seq x hseqD hxD hlim
    by_contra hlt; push Not at hlt; obtain ⟨r, hlr, hrf⟩ := exists_coe_between_ereal hlt
    have hfreq_mem : ∃ᶠ k in atTop, (seq k, r) ∈ epigraph f ∩ (D ×ˢ Set.univ) :=
      (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlr).mp
        (Filter.Eventually.of_forall fun k hk ↦ ⟨mem_epigraph_iff.mpr hk.le, hseqD k, trivial⟩)
    have hxr_cl := mem_closure_of_frequently_of_tendsto hfreq_mem
      (hlim.prodMk_nhds tendsto_const_nhds)
    have hxr_epi : (x, r) ∈ epigraph f ∩ (D ×ˢ Set.univ) := hcl.symm ▸ ⟨hxr_cl, hxD, trivial⟩
    exact (lt_self_iff_false _).mp (hrf.trans_le (mem_epigraph_iff.mp hxr_epi.1))
  · intro hseq
    refine Set.Subset.antisymm (fun p hp ↦ ⟨subset_closure hp, hp.2⟩) fun p ⟨hp_cl, hpD⟩ ↦ ?_
    refine ⟨mem_epigraph_iff.mpr ?_, hpD⟩
    obtain ⟨q, hq_mem, hq_lim⟩ := mem_closure_iff_seq_limit.mp hp_cl
    have hq2_lim : Tendsto (fun k ↦ ((q k).2 : EReal)) atTop (𝓝 (p.2 : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp ((continuous_snd.tendsto p).comp hq_lim)
    have hle1 := hseq (fun k ↦ (q k).1) p.1 (fun k ↦ (hq_mem k).2.1) hpD.1
      ((continuous_fst.tendsto p).comp hq_lim)
    have hle2 : liminf (fun k ↦ f (q k).1) atTop ≤ liminf (fun k ↦ ((q k).2 : EReal)) atTop :=
      Filter.liminf_le_liminf
        (Filter.Eventually.of_forall fun k ↦ mem_epigraph_iff.mp (hq_mem k).1)
    exact hle1.trans (hle2.trans_eq hq2_lim.liminf_eq)

/-- Counterexample from Remark 4:
`charIndicator (Set.Ioo 0 1) ∈ gamma0OnSet (Set.Ioo 0 1) \ gamma0Set ℝ`. -/
theorem charIndicator_Ioo_mem_gamma0OnSet_not_gamma0Set :
    VariationalAnalysis.charIndicator (Set.Ioo (0 : ℝ) 1) ∈
      gamma0OnSet (Set.Ioo (0 : ℝ) 1) \ gamma0Set ℝ := by
  set S := Set.Ioo (0 : ℝ) 1; set δ := VariationalAnalysis.charIndicator S
  have hmem_half : (1 / 2 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
  have hgamma : δ ∈ gammaSet ℝ := by
    refine ⟨⟨⟨1 / 2, ?_⟩, VariationalAnalysis.charIndicator_ne_bot S⟩,
      VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_Ioo 0 1)⟩
    dsimp only [δ]; rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_mem hmem_half]
    exact EReal.coe_lt_top 0
  have hrel : IsRelClosedFun S δ := by
    rw [isRelClosedFun_def]
    have hEq : (Subtype.val : S ×ˢ (Set.univ : Set ℝ) → ℝ × ℝ) ⁻¹' epigraph δ =
        (fun q : S ×ˢ (Set.univ : Set ℝ) ↦ q.1.2) ⁻¹' Set.Ici (0 : ℝ) := by
      ext ⟨⟨x, r⟩, hx, _⟩; simp [δ, VariationalAnalysis.charIndicator_of_mem hx]
    rw [hEq]; exact isClosed_Ici.preimage (continuous_snd.comp continuous_subtype_val)
  refine ⟨⟨hgamma, hrel⟩, fun h0 ↦ ?_⟩
  have hcl_S : IsClosed S := VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mp
    (isClosedFun_iff_lowerSemicontinuous.mp h0.2)
  have h0_mem : (0 : ℝ) ∈ closure S := by
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact Set.left_mem_Icc.mpr zero_le_one
  rw [hcl_S.closure_eq] at h0_mem; exact (lt_self_iff_false (0 : ℝ)).mp h0_mem.1

/-! ### Affine majorants of extended-real functions -/

section AffineMajorants
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine functional `φ : E →ᵃ[ℝ] ℝ` is an *affine majorant* of `f : E → EReal` on `S ⊆ E` if
`f x ≤ φ x` for all `x ∈ S`. -/
def IsAffineMajorantOn (S : Set E) (f : E → EReal) (φ : E →ᵃ[ℝ] ℝ) : Prop :=
  ∀ x ∈ S, f x ≤ (φ x : EReal)
lemma isAffineMajorantOn_def (S : Set E) (f : E → EReal) (φ : E →ᵃ[ℝ] ℝ) :
    IsAffineMajorantOn S f φ = (∀ x ∈ S, f x ≤ (φ x : EReal)) := by rfl
@[simp, grind =] lemma isAffineMajorantOn_iff {S : Set E} {f : E → EReal} {φ : E →ᵃ[ℝ] ℝ} :
    IsAffineMajorantOn S f φ ↔ ∀ x ∈ S, f x ≤ (φ x : EReal) := by rfl

/-- An extended-real function `f : E → EReal` *has an affine majorant* on `S ⊆ E` if there exists
`φ : E →ᵃ[ℝ] ℝ` majorizing `f` on `S`. -/
def HasAffineMajorantOn (S : Set E) (f : E → EReal) : Prop :=
  ∃ φ : E →ᵃ[ℝ] ℝ, IsAffineMajorantOn S f φ
lemma hasAffineMajorantOn_def (S : Set E) (f : E → EReal) :
    HasAffineMajorantOn S f = ∃ φ : E →ᵃ[ℝ] ℝ, IsAffineMajorantOn S f φ := by rfl
@[simp, grind =] lemma hasAffineMajorantOn_iff {S : Set E} {f : E → EReal} :
    HasAffineMajorantOn S f ↔ ∃ φ : E →ᵃ[ℝ] ℝ, IsAffineMajorantOn S f φ := by rfl

end AffineMajorants

/-- On a finite-dimensional real inner product space, `HasAffineMajorantOn S f` is equivalent to
the inner-product form `∃ (a : E) (β : ℝ), ∀ x ∈ S, f x ≤ inner ℝ a x + β`. -/
theorem hasAffineMajorantOn_iff_exists_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} {f : E → EReal} :
    HasAffineMajorantOn S f ↔
      ∃ (a : E) (β : ℝ), ∀ x ∈ S, f x ≤ ((inner ℝ a x + β : ℝ) : EReal) := by
  rw [hasAffineMajorantOn_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    let ℓ : E →L[ℝ] ℝ := φ.linear.toContinuousLinearMap
    refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, φ 0, fun x hx ↦ ?_⟩
    have hval : φ x = inner ℝ ((InnerProductSpace.toDual ℝ E).symm ℓ) x + φ 0 := by
      rw [InnerProductSpace.toDual_symm_apply]
      change φ x = φ.linear x + φ 0
      simpa using φ.map_vadd 0 x
    simpa [hval] using hφ x hx
  · rintro ⟨a, β, h⟩
    let φ : E →ᵃ[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ E a).toLinearMap.toAffineMap + AffineMap.const ℝ E β
    refine ⟨φ, fun x hx ↦ ?_⟩
    have hval : φ x = inner ℝ a x + β := by simp [φ]
    simpa [hval] using h x hx

/-! ### Support-function and indicator conjugacy bridges -/

section SupportDuality
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- On a real inner product space, `supportFun` of `closedConvexHull ℝ S` equals that of `S`. -/
theorem supportFun_closedConvexHull_eq (S : Set G) :
    VariationalAnalysis.supportFun (innerₗ G) (closedConvexHull ℝ S) =
      VariationalAnalysis.supportFun (innerₗ G) S := by
  refine le_antisymm (fun y ↦ ereal_le_iff_forall_coe_ge.mpr fun r hr ↦ ?_)
    (VariationalAnalysis.supportFun_mono (innerₗ G) (subset_closedConvexHull (𝕜 := ℝ)))
  rw [VariationalAnalysis.supportFun_le_iff] at hr ⊢
  have hsub : S ⊆ {x : G | inner ℝ x y ≤ r} := fun x hx ↦ by
    simpa [innerₗ_apply_apply] using EReal.coe_le_coe_iff.mp (hr x hx)
  have hconv : Convex ℝ {x : G | inner ℝ x y ≤ r} := fun u hu v hv a b ha hb hab ↦ by
    change inner ℝ (a • u + b • v) y ≤ r
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a * inner ℝ u y + b * inner ℝ v y ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = r := by linear_combination r * hab
  have hcl : IsClosed {x : G | inner ℝ x y ≤ r} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  intro x hx
  simpa [innerₗ_apply_apply] using
    EReal.coe_le_coe_iff.mpr (closedConvexHull_min hsub hconv hcl hx)

/-- On a complete real inner product space, the Fenchel conjugate of `supportFun (innerₗ G) S`
equals `charIndicator (closedConvexHull ℝ S)`. -/
theorem fenchelConjugate_supportFun_eq_charIndicator_closedConvexHull [CompleteSpace G]
    (S : Set G) :
    TauCeti.fenchelConjugate (innerₗ G) (VariationalAnalysis.supportFun (innerₗ G) S) =
      VariationalAnalysis.charIndicator (closedConvexHull ℝ S) := by
  rw [← supportFun_closedConvexHull_eq S]
  exact VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator
    convex_closedConvexHull isClosed_closedConvexHull

/-- Minkowski set-additivity of support functions. -/
theorem supportFun_add_eq (S T : Set G) :
    VariationalAnalysis.supportFun (innerₗ G) (S + T) =
      VariationalAnalysis.supportFun (innerₗ G) S +
        VariationalAnalysis.supportFun (innerₗ G) T := by
  rw [← VariationalAnalysis.fenchelConjugate_charIndicator,
    ← VariationalAnalysis.infConv_charIndicator_eq,
    VariationalAnalysis.fenchelConjugate_infConv (innerₗ G)
      (VariationalAnalysis.charIndicator_ne_bot S) (VariationalAnalysis.charIndicator_ne_bot T),
    VariationalAnalysis.fenchelConjugate_charIndicator,
    VariationalAnalysis.fenchelConjugate_charIndicator]

/-- The support function of a cone `K` equals `charIndicator (polarCone K)`. -/
theorem supportFun_cone_eq_charIndicator_polarCone {K : Set G} (hK : IsCone K) :
    VariationalAnalysis.supportFun (innerₗ G) K =
      VariationalAnalysis.charIndicator (polarCone K) := by
  ext y; by_cases hy : y ∈ polarCone K
  · rw [VariationalAnalysis.charIndicator_of_mem hy]
    refine le_antisymm (VariationalAnalysis.supportFun_le_iff (innerₗ G) |>.mpr fun x hx ↦ ?_)
      (by simpa using VariationalAnalysis.le_supportFun (innerₗ G) hK.zero_mem y)
    simpa [innerₗ_apply_apply] using EReal.coe_nonpos.mpr (mem_polarCone_iff.mp hy x hx)
  · rw [VariationalAnalysis.charIndicator_of_notMem hy, eq_top_iff]
    rw [mem_polarCone_iff] at hy; push Not at hy; obtain ⟨x, hxK, hxy_pos⟩ := hy
    by_contra hlt; push Not at hlt; obtain ⟨r, hrf, _⟩ := exists_coe_between_ereal hlt
    set t := (max r 0 + 1) / inner ℝ x y
    have ht_pos : 0 < t := div_pos (by positivity) hxy_pos
    have hle := VariationalAnalysis.le_supportFun (innerₗ G) (hK.smul_mem hxK ht_pos.le) y
    have hval : innerₗ G (t • x) y = max r 0 + 1 := by
      rw [innerₗ_apply_apply, real_inner_smul_left, div_mul_cancel₀ _ hxy_pos.ne']
    rw [hval] at hle; linarith [EReal.coe_lt_coe_iff.mp (hle.trans_lt hrf), le_max_left r 0]

end SupportDuality

end Papers.arxiv_2107_00117

end
