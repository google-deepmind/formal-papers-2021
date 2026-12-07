module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.Scalarization
public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convex-Convex Composite Functions, Horizon Cones, and Beyond $K$-Monotonicity

Formalizes Section 5 (lines 1821–2006) of `arXiv:2107.00117v1` under standard
Lean axioms: $K$-increasing functions and extended compositions (Definition 54,
Eq. (18)), horizon functions and horizon level cones, $K_F$-characterization,
counterexample, and decomposition
(Proposition 57, line 1955), and monotonicity beyond
$K$-monotonicity (Eq. (19), Propositions 59–61).

In Section 5.3 (lines 1968 and 1973), the clerical subscript typos $g \in \Gamma(\mathbb{E}_1)$
and $g \in \Gamma_0(\mathbb{E}_1)$ for functions on the codomain $\mathbb{E}_2$ of $F$ are typed
on $E_2$.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### $K$-increasing functions and extended composition (Definition 54 & Eq. (18)) -/

section KIncreasingAndComp

private lemma ereal_eq_of_forall_coe_ge {a b : EReal}
    (h : ∀ r : ℝ, a ≤ (r : EReal) ↔ b ≤ (r : EReal)) : a = b := by
  have le_of : ∀ x y : EReal, (∀ r : ℝ, y ≤ (r : EReal) → x ≤ (r : EReal)) → x ≤ y := by
    intro x y hxy; induction y with
    | top => exact le_top
    | coe r => exact hxy r le_rfl
    | bot => induction x with
      | bot => exact le_rfl
      | coe s => exact absurd (hxy (s - 1) bot_le) (by norm_cast; linarith)
      | top => exact absurd (top_le_iff.mp (hxy 0 bot_le)) (EReal.coe_ne_top 0)
  exact le_antisymm (le_of a b fun r hr ↦ (h r).mpr hr) (le_of b a fun r hr ↦ (h r).mp hr)

private lemma coe_mem_gamma0Set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty E]
    {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    (fun x ↦ (f x : EReal)) ∈ gamma0Set E := by
  have hbot : ∀ x, (f x : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hdom : effDom (fun x ↦ (f x : EReal)) = Set.univ := by ext x; simp [EReal.coe_lt_top]
  exact mem_gamma0Set_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_iff.mpr
    ⟨⟨Classical.arbitrary E, by rw [hdom]; trivial⟩, hbot⟩,
    (isConvexFun_iff_convexOn_toReal hbot).mpr (by simpa [hdom, EReal.toReal_coe] using hconv)⟩,
    isClosedFun_iff_lowerSemicontinuous.mpr
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩

/-- Definition 54: `g` is *$K$-increasing* if `coneLE K x y → g x ≤ g y`. -/
def IsKIncreasing {E₂ : Type*} [AddCommGroup E₂] (K : Set E₂) (g : E₂ → EReal) : Prop :=
  ∀ ⦃x y : E₂⦄, coneLE K x y → g x ≤ g y
lemma isKIncreasing_def {E₂ : Type*} [AddCommGroup E₂] (K : Set E₂) (g : E₂ → EReal) :
    IsKIncreasing K g = ∀ ⦃x y : E₂⦄, coneLE K x y → g x ≤ g y := by rfl
@[simp, grind =] lemma isKIncreasing_iff {E₂ : Type*} [AddCommGroup E₂] {K : Set E₂}
    {g : E₂ → EReal} : IsKIncreasing K g ↔ ∀ ⦃x y : E₂⦄, coneLE K x y → g x ≤ g y := by rfl

/-- Antitonicity of `IsKIncreasing` in the cone argument. -/
theorem IsKIncreasing.anti {E₂ : Type*} [AddCommGroup E₂] {K₁ K₂ : Set E₂} {g : E₂ → EReal}
    (hsub : K₁ ⊆ K₂) (hg : IsKIncreasing K₂ g) : IsKIncreasing K₁ g := fun _ _ hxy ↦
  isKIncreasing_iff.mp hg (coneLE_iff.mpr (hsub (coneLE_iff.mp hxy)))

/-- Extended composition `(g ∘ F) : E₁ → EReal` (Eq. (18)). -/
noncomputable def compExtended {E₁ E₂ : Type*} (g : E₂ → EReal) (F : E₁ → WithTop E₂) (x : E₁) :
    EReal :=
  match F x with | (y : E₂) => g y | ⊤ => ⊤
lemma compExtended_def {E₁ E₂ : Type*} (g : E₂ → EReal) (F : E₁ → WithTop E₂) (x : E₁) :
    compExtended g F x = match F x with | (y : E₂) => g y | ⊤ => ⊤ := by rfl
/-- Evaluation of `compExtended g F x` when `F x = (y : WithTop E₂)`. -/
theorem compExtended_of_eq_coe {E₁ E₂ : Type*} {g : E₂ → EReal} {F : E₁ → WithTop E₂} {x : E₁}
    {y : E₂} (h : F x = (y : WithTop E₂)) : compExtended g F x = g y := by
  rw [compExtended_def, h]
/-- Evaluation of `compExtended g F x` when `F x = ⊤`. -/
theorem compExtended_of_eq_top {E₁ E₂ : Type*} {g : E₂ → EReal} {F : E₁ → WithTop E₂} {x : E₁}
    (h : F x = ⊤) : compExtended g F x = ⊤ := by rw [compExtended_def, h]
@[simp] lemma compExtended_liftTotal_apply {E₁ E₂ : Type*} (g : E₂ → EReal) (f : E₁ → E₂)
    (x : E₁) : compExtended g (liftTotal f) x = g (f x) := by
  rw [compExtended_def, liftTotal_apply]
/-- Evaluation of `compExtended g (extendFromDom D f)` on `D`. -/
theorem compExtended_extendFromDom_of_mem {E₁ E₂ : Type*} {D : Set E₁} (g : E₂ → EReal)
    (f : D → E₂) {x : E₁} (hx : x ∈ D) : compExtended g (extendFromDom D f) x = g (f ⟨x, hx⟩) :=
  compExtended_of_eq_coe (extendFromDom_apply_of_mem f hx)
/-- Evaluation of `compExtended g (extendFromDom D f)` outside `D`. -/
theorem compExtended_extendFromDom_of_notMem {E₁ E₂ : Type*} {D : Set E₁} (g : E₂ → EReal)
    (f : D → E₂) {x : E₁} (hx : x ∉ D) : compExtended g (extendFromDom D f) x = ⊤ :=
  compExtended_of_eq_top (extendFromDom_apply_of_notMem f hx)

private theorem isProperMap_of_isProperFun_compExtended {E₁ E₂ : Type*} {g : E₂ → EReal}
    {F : E₁ → WithTop E₂} (hprop : IsProperFun (compExtended g F)) : IsProperMap F := by
  obtain ⟨⟨x₀, hx₀⟩, -⟩ := isProperFun_iff.mp hprop
  exact isProperMap_iff.mpr ⟨x₀, mem_domMap_iff.mpr fun htop ↦
    lt_irrefl ⊤ (compExtended_of_eq_top htop ▸ mem_effDom_iff.mp hx₀)⟩

/-- Line 1844: when `∀ y, g y ≠ ⊥`, `compExtended g F` is proper iff
`(rangeMap F ∩ effDom g).Nonempty`. -/
theorem isProperFun_compExtended_iff {E₁ E₂ : Type*} {g : E₂ → EReal} (hg_bot : ∀ y, g y ≠ ⊥)
    {F : E₁ → WithTop E₂} :
    IsProperFun (compExtended g F) ↔ (rangeMap F ∩ effDom g).Nonempty := by
  have hno_bot : ∀ x, compExtended g F x ≠ ⊥ := fun x ↦ by
    cases hFx : F x <;> [rw [compExtended_of_eq_top hFx]; rw [compExtended_of_eq_coe hFx]]
    · exact top_ne_bot
    · exact hg_bot _
  rw [isProperFun_iff]; refine ⟨fun ⟨⟨x, hx⟩, _⟩ ↦ ?_, fun ⟨_, hy_r, hy_d⟩ ↦ ⟨?_, hno_bot⟩⟩
  · cases hFx : F x with
    | top => exact absurd (compExtended_of_eq_top hFx ▸ mem_effDom_iff.mp hx) (lt_irrefl ⊤)
    | coe y =>
      have hgy : g y < ⊤ := by
        rw [← compExtended_of_eq_coe (g := g) hFx]; exact mem_effDom_iff.mp hx
      exact ⟨y, mem_rangeMap_iff.mpr ⟨x, hFx⟩, mem_effDom_iff.mpr hgy⟩
  · obtain ⟨x, hFx⟩ := mem_rangeMap_iff.mp hy_r
    exact ⟨x, mem_effDom_iff.mpr (by rw [compExtended_of_eq_coe hFx]; exact mem_effDom_iff.mp hy_d)⟩

private lemma isConvexFun_compExtended_aux {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {F : E₁ → WithTop E₂} {g : E₂ → EReal} (hg : g ∈ gammaSet E₂)
    (hstep : ∀ ⦃x₁ x₂ : E₁⦄ ⦃y₁ y₂ : E₂⦄ ⦃a b : ℝ⦄, F x₁ = (y₁ : WithTop E₂) →
      F x₂ = (y₂ : WithTop E₂) → 0 ≤ a → 0 ≤ b → a + b = 1 →
      compExtended g F (a • x₁ + b • x₂) ≤ g (a • y₁ + b • y₂)) :
    IsConvexFun (compExtended g F) := by
  have hg_conv : Convex ℝ (epigraph g) := isConvexFun_iff.mp (mem_gammaSet_iff.mp hg).2
  rw [isConvexFun_iff]; rintro ⟨x₁, α₁⟩ hp₁ ⟨x₂, α₂⟩ hp₂ a b ha hb hab
  rw [mem_epigraph_iff] at hp₁ hp₂ ⊢; simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  cases hFx₁ : F x₁ with
  | top => exact absurd (top_le_iff.mp (compExtended_of_eq_top hFx₁ ▸ hp₁)) (EReal.coe_ne_top α₁)
  | coe y₁ => cases hFx₂ : F x₂ with
    | top => exact absurd (top_le_iff.mp (compExtended_of_eq_top hFx₂ ▸ hp₂)) (EReal.coe_ne_top α₂)
    | coe y₂ =>
      rw [compExtended_of_eq_coe hFx₁] at hp₁; rw [compExtended_of_eq_coe hFx₂] at hp₂
      have hg_comb : g (a • y₁ + b • y₂) ≤ ((a * α₁ + b * α₂ : ℝ) : EReal) := by
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using mem_epigraph_iff.mp
          (hg_conv (mem_epigraph_iff (p := (y₁, α₁)).mpr hp₁)
            (mem_epigraph_iff (p := (y₂, α₂)).mpr hp₂) ha hb hab)
      exact (hstep hFx₁ hFx₂ ha hb hab).trans hg_comb

/-- Line 1844: if `K ⊆ E₂` is a cone, `F` is $K$-convex, `g ∈ gammaSet E₂`, and `g` is
$K$-increasing, then `compExtended g F` is convex. -/
theorem isConvexFun_compExtended {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {K : Set E₂} (hK : IsCone K) {F : E₁ → WithTop E₂}
    (hF : IsKConvex K F) {g : E₂ → EReal} (hg : g ∈ gammaSet E₂) (hinc : IsKIncreasing K g) :
    IsConvexFun (compExtended g F) :=
  isConvexFun_compExtended_aux hg fun x₁ x₂ y₁ y₂ a b hFx₁ hFx₂ ha hb hab ↦ by
    have hk₁ : (x₁, y₁) ∈ kEpigraph K F := mem_kEpigraph_iff.mpr ⟨y₁, hFx₁, coneLE_refl hK y₁⟩
    have hk₂ : (x₂, y₂) ∈ kEpigraph K F := mem_kEpigraph_iff.mpr ⟨y₂, hFx₂, coneLE_refl hK y₂⟩
    have hcomb : (a • x₁ + b • x₂, a • y₁ + b • y₂) ∈ kEpigraph K F := by
      simpa [Prod.smul_mk, Prod.mk_add_mk] using (isKConvex_iff.mp hF) hk₁ hk₂ ha hb hab
    obtain ⟨yz, hyz, hleK⟩ := mem_kEpigraph_iff.mp hcomb
    rw [compExtended_of_eq_coe hyz]; exact isKIncreasing_iff.mp hinc hleK

end KIncreasingAndComp

/-! ### Section 5.1: Horizon function, horizon level cone, Proposition 55 & Example 56 -/

section HorizonFunction

private lemma tauCeti_isProper_of_isProperFun {E : Type*} {f : E → EReal} (hf : IsProperFun f) :
    TauCeti.IsProper f :=
  let ⟨⟨x₀, hx₀⟩, hbot⟩ := isProperFun_iff.mp hf
  TauCeti.isProper_iff.mpr ⟨hbot, x₀, lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₀)⟩

private lemma isProperFun_of_tauCeti_isProper {E : Type*} {f : E → EReal}
    (hf : TauCeti.IsProper f) : IsProperFun f :=
  let ⟨hbot, x₀, hx₀⟩ := TauCeti.isProper_iff.mp hf
  isProperFun_iff.mpr ⟨⟨x₀, mem_effDom_iff.mpr (lt_top_iff_ne_top.mpr hx₀)⟩, hbot⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *horizon function* $f^\infty : E \to \overline{\mathbb{R}}$ (Section 5.1, line 1851). -/
noncomputable def horizonFun (f : E → EReal) (u : E) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (u, r) ∈ horizonCone (epigraph f)})
lemma horizonFun_def (f : E → EReal) : horizonFun f = fun u ↦
    sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (u, r) ∈ horizonCone (epigraph f)}) := by rfl
@[simp, grind =] lemma horizonFun_apply (f : E → EReal) (u : E) : horizonFun f u =
    sInf ((fun r : ℝ ↦ (r : EReal)) '' {r : ℝ | (u, r) ∈ horizonCone (epigraph f)}) := by rfl

private lemma mem_horizonCone_epigraph_of_le {f : E → EReal} {u : E} {r s : ℝ}
    (hr : (u, r) ∈ horizonCone (epigraph f)) (hrs : r ≤ s) :
    (u, s) ∈ horizonCone (epigraph f) := by
  obtain ⟨t, p, ht_pos, ht0, hp_epi, hlim⟩ := mem_horizonCone_iff_seq.mp hr
  refine mem_horizonCone_iff_seq.mpr ⟨t, fun k ↦ ((p k).1, (p k).2 + (s - r) / t k), ht_pos, ht0,
    fun k ↦ mem_epigraph_iff.mpr ((mem_epigraph_iff.mp (hp_epi k)).trans
      (EReal.coe_le_coe_iff.mpr (by linarith [div_nonneg (sub_nonneg.mpr hrs) (ht_pos k).le]))),
    ?_⟩
  have hEq : (fun k ↦ t k • ((p k).1, (p k).2 + (s - r) / t k)) =
      fun k ↦ (t k • (p k).1, t k * (p k).2 + (s - r)) := by
    ext k <;> simp only [Prod.smul_mk, smul_eq_mul]
    rw [mul_add, mul_div_cancel₀ _ (ht_pos k).ne']
  rw [hEq]
  exact ((continuous_fst.tendsto (u, r)).comp hlim).prodMk_nhds (by
    simpa using ((continuous_snd.tendsto (u, r)).comp hlim).add (tendsto_const_nhds (x := s - r)))

/-- Defining epigraph identity $\mathrm{epi}\, f^\infty = (\mathrm{epi}\, f)^\infty$
(line 1851). -/
theorem epigraph_horizonFun_eq_horizonCone (f : E → EReal) :
    epigraph (horizonFun f) = horizonCone (epigraph f) := by
  ext ⟨u, α⟩; rw [mem_epigraph_iff, horizonFun_apply]; dsimp only
  refine ⟨fun hle ↦ ?_, fun hmem ↦ sInf_le ⟨α, hmem, rfl⟩⟩
  refine (isClosed_horizonCone (epigraph f)).mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (by
    simpa using (tendsto_const_nhds (x := α)).add tendsto_one_div_add_atTop_nhds_zero_nat))
    (Filter.Eventually.of_forall fun k : ℕ ↦ ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨_, ⟨r, hr, rfl⟩, hr_lt⟩ := sInf_lt_iff.mp
    (hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α hk_pos)))
  exact mem_horizonCone_epigraph_of_le hr
    (by simpa [one_div] using (EReal.coe_lt_coe_iff.mp hr_lt).le)

/-- Uniqueness of `horizonFun` from its epigraph. -/
theorem eq_horizonFun_of_epigraph_eq {f h : E → EReal}
    (hepi : epigraph h = horizonCone (epigraph f)) : h = horizonFun f :=
  funext fun u ↦ ereal_eq_of_forall_coe_ge fun r ↦ by
    rw [← mem_epigraph_iff (p := (u, r)), ← mem_epigraph_iff (p := (u, r)), hepi,
      epigraph_horizonFun_eq_horizonCone]

/-- Line 1856: for `g ∈ gamma0Set E`, `horizonFun g = TauCeti.recessionFun g`. -/
theorem horizonFun_eq_recessionFun_of_mem_gamma0Set {g : E → EReal} (hg : g ∈ gamma0Set E) :
    horizonFun g = TauCeti.recessionFun g := by
  obtain ⟨hg_gam, hg_cl⟩ := mem_gamma0Set_iff.mp hg
  obtain ⟨hg_prop, hg_conv⟩ := mem_gammaSet_iff.mp hg_gam
  obtain ⟨⟨x₀, hx₀⟩, _⟩ := isProperFun_iff.mp hg_prop
  have hepi_ne : (epigraph g).Nonempty := ⟨(x₀, (g x₀).toReal), mem_epigraph_iff.mpr
    (EReal.le_coe_toReal (lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₀)))⟩
  symm; refine eq_horizonFun_of_epigraph_eq ?_
  rw [epigraph_def, TauCeti.epigraph_recessionFun_eq_recessionCone
    (tauCeti_isProper_of_isProperFun hg_prop), ← epigraph_def,
    eq_recessionCone_of_closed_convex hepi_ne (isClosedFun_iff.mp hg_cl)
      (isConvexFun_iff.mp hg_conv)]

/-- The *horizon cone* $\mathrm{hzn}\, f = \{u \in E \mid f^\infty(u) \le 0\}$ (line 1854). -/
def horizonLevelCone (f : E → EReal) : Set E := {u : E | horizonFun f u ≤ 0}
lemma horizonLevelCone_def (f : E → EReal) :
    horizonLevelCone f = {u : E | horizonFun f u ≤ 0} := by rfl
@[simp, grind =] lemma mem_horizonLevelCone_iff {f : E → EReal} {u : E} :
    u ∈ horizonLevelCone f ↔ horizonFun f u ≤ 0 := by rfl

/-- Proposition 55a: `horizonFun g ∈ gamma0Set E`. -/
theorem horizonFun_mem_gamma0Set {g : E → EReal} (hg : g ∈ gamma0Set E) :
    horizonFun g ∈ gamma0Set E := by
  obtain ⟨hg_prop, hg_conv⟩ := mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp hg).1
  refine mem_gamma0Set_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [horizonFun_eq_recessionFun_of_mem_gamma0Set hg]
    exact isProperFun_of_tauCeti_isProper (tauCeti_isProper_of_isProperFun hg_prop).recessionFun
  · rw [isConvexFun_iff, epigraph_horizonFun_eq_horizonCone]
    exact convex_horizonCone (isConvexFun_iff.mp hg_conv)
  · rw [isClosedFun_iff, epigraph_horizonFun_eq_horizonCone]
    exact isClosed_horizonCone (epigraph g)

/-- Proposition 55a: `horizonFun g 0 = 0`. -/
theorem horizonFun_zero {g : E → EReal} (hg : g ∈ gamma0Set E) : horizonFun g 0 = 0 := by
  rw [horizonFun_eq_recessionFun_of_mem_gamma0Set hg]
  exact TauCeti.recessionFun_zero
    (tauCeti_isProper_of_isProperFun (mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp hg).1).1)

/-- Proposition 55a: positive homogeneity of `horizonFun g`. -/
theorem horizonFun_smul_of_pos {g : E → EReal} (hg : g ∈ gamma0Set E) {t : ℝ} (ht : 0 < t)
    (u : E) : horizonFun g (t • u) = (t : EReal) * horizonFun g u := by
  rw [horizonFun_eq_recessionFun_of_mem_gamma0Set hg]; exact TauCeti.recessionFun_smul_of_pos ht u

/-- Proposition 55a: nonnegative homogeneity of `horizonFun g`. -/
theorem horizonFun_smul_nonneg {g : E → EReal} (hg : g ∈ gamma0Set E) {t : ℝ} (ht : 0 ≤ t)
    (u : E) : horizonFun g (t • u) = (t : EReal) * horizonFun g u := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, EReal.coe_zero, zero_mul, horizonFun_zero hg]
  · exact horizonFun_smul_of_pos hg ht_pos u

/-- Proposition 55b: difference-quotient supremum formula. -/
theorem horizonFun_eq_iSup_quotient {g : E → EReal} (hg : g ∈ gamma0Set E) {x : E}
    (hx : x ∈ effDom g) (u : E) :
    horizonFun g u =
      ⨆ t : {t : ℝ // 0 < t}, (((t : ℝ)⁻¹ : ℝ) : EReal) * (g (x + (t : ℝ) • u) - g x) := by
  obtain ⟨hg_gamma, hg_cl⟩ := mem_gamma0Set_iff.mp hg
  obtain ⟨hg_prop, hg_conv⟩ := mem_gammaSet_iff.mp hg_gamma
  have hx_top : g x ≠ ⊤ := lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx)
  have hgx : ((g x).toReal : EReal) = g x :=
    EReal.coe_toReal hx_top ((isProperFun_iff.mp hg_prop).2 x)
  rw [horizonFun_eq_recessionFun_of_mem_gamma0Set hg,
    TauCeti.recessionFun_eq_sSup_Ioi (tauCeti_isProper_of_isProperFun hg_prop)
      (epigraph_def g ▸ isConvexFun_iff.mp hg_conv)
      (isClosedFun_iff_lowerSemicontinuous.mp hg_cl) hx_top u, sSup_image']
  exact iSup_congr fun _ ↦ by rw [hgx]

/-- Proposition 55b: ray-descent characterization. -/
theorem mem_horizonLevelCone_iff_forall_add_smul_le {g : E → EReal} (hg : g ∈ gamma0Set E)
    {u : E} :
    u ∈ horizonLevelCone g ↔ ∀ x ∈ effDom g, ∀ t : ℝ, 0 < t → g (x + t • u) ≤ g x := by
  have hg_bot := (isProperFun_iff.mp (mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp hg).1).1).2
  have hstep : ∀ (x : E) (hx_top : g x ≠ ⊤) (t : ℝ) (ht : 0 < t),
      (((t⁻¹ : ℝ) : EReal) * (g (x + t • u) - ((g x).toReal : EReal)) ≤ 0 ↔
        g (x + t • u) ≤ g x) := fun x hx_top t ht ↦ by
    have hpos : (0 : EReal) < ((t⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr ht)
    rw [EReal.coe_toReal hx_top (hg_bot x), EReal.mul_nonpos_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ EReal.sub_nonpos.mp h1.2)
        (fun h2 ↦ absurd h2.1 (not_le.mpr hpos)),
      fun hle ↦ Or.inl ⟨hpos.le, EReal.sub_nonpos.mpr hle⟩⟩
  rw [mem_horizonLevelCone_iff, horizonFun_eq_recessionFun_of_mem_gamma0Set hg,
    TauCeti.recessionFun_le_iff]
  exact ⟨fun h x hx t ht ↦ (hstep x (lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx)) t ht).mp
      (h x (lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx)) (hg_bot x) t ht),
    fun h x hx_top _ t ht ↦ (hstep x hx_top t ht).mpr
      (h x (mem_effDom_iff.mpr (lt_top_iff_ne_top.mpr hx_top)) t ht)⟩

/-- Proposition 55c: `horizonLevelCone g` is a cone. -/
theorem isCone_horizonLevelCone {g : E → EReal} (hg : g ∈ gamma0Set E) :
    IsCone (horizonLevelCone g) :=
  isCone_iff.mpr ⟨⟨0, mem_horizonLevelCone_iff.mpr (by rw [horizonFun_zero hg])⟩,
    fun u hu t ht ↦ mem_horizonLevelCone_iff.mpr (by
      rw [horizonFun_smul_nonneg hg ht u]
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr ht)
        (mem_horizonLevelCone_iff.mp hu))⟩

/-- Proposition 55c: `horizonLevelCone f` is closed. -/
theorem isClosed_horizonLevelCone (f : E → EReal) : IsClosed (horizonLevelCone f) := by
  have hEq : horizonLevelCone f = (fun u : E ↦ (u, (0 : ℝ))) ⁻¹' horizonCone (epigraph f) := by
    ext u; rw [mem_horizonLevelCone_iff, Set.mem_preimage, ← epigraph_horizonFun_eq_horizonCone,
      mem_epigraph_iff, EReal.coe_zero]
  exact hEq ▸ (isClosed_horizonCone (epigraph f)).preimage (continuous_id.prodMk continuous_const)

/-- Proposition 55c: `horizonLevelCone g` is convex. -/
theorem convex_horizonLevelCone {g : E → EReal} (hg : g ∈ gamma0Set E) :
    Convex ℝ (horizonLevelCone g) := by
  have hconv := isConvexFun_iff.mp
    (mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp (horizonFun_mem_gamma0Set hg)).1).2
  have hEq : horizonLevelCone g = (LinearMap.inl ℝ E ℝ) ⁻¹' epigraph (horizonFun g) := by
    ext u; rw [mem_horizonLevelCone_iff, Set.mem_preimage, LinearMap.inl_apply, mem_epigraph_iff,
      EReal.coe_zero]
  exact hEq ▸ hconv.linear_preimage (LinearMap.inl ℝ E ℝ)

/-- Proposition 55d: `g` is `(-horizonLevelCone g)`-increasing. -/
theorem isKIncreasing_neg_horizonLevelCone {g : E → EReal} (hg : g ∈ gamma0Set E) :
    IsKIncreasing (-horizonLevelCone g) g := fun x y hxy ↦ by
  by_cases hy : y ∈ effDom g
  · have hmem : x - y ∈ horizonLevelCone g := by
      simpa only [neg_sub] using Set.mem_neg.mp (coneLE_iff.mp hxy)
    have hle := (mem_horizonLevelCone_iff_forall_add_smul_le hg).mp hmem y hy 1 zero_lt_one
    rwa [one_smul, add_sub_cancel] at hle
  · rw [not_lt_top_iff.mp (mt mem_effDom_iff.mpr hy)]; exact le_top

/-- Proposition 55e:
`IsKIncreasing K g ↔ K ⊆ -horizonLevelCone g`. -/
theorem isKIncreasing_iff_subset_neg_horizonLevelCone {g : E → EReal} (hg : g ∈ gamma0Set E)
    {K : Set E} (hK : IsCone K) : IsKIncreasing K g ↔ K ⊆ -horizonLevelCone g :=
  ⟨fun hinc v hv ↦ Set.mem_neg.mpr <| (mem_horizonLevelCone_iff_forall_add_smul_le hg).mpr
      fun x _ t ht ↦ isKIncreasing_iff.mp hinc (coneLE_iff.mpr <| by
        rw [smul_neg, show x - (x + -(t • v)) = t • v by abel]; exact hK.smul_mem hv ht.le),
    fun hsub ↦ (isKIncreasing_neg_horizonLevelCone hg).anti hsub⟩

end HorizonFunction

/-! ### Example 56: Nonconvex counterexample for `horizonFun` -/

section NonconvexExample

/-- Example 56: continuous nonconvex function on `ℝ`. -/
noncomputable def noncvxExampleFun (x : ℝ) : ℝ :=
  if x < -1 then 1 + x else if x ≤ 1 then 0 else 1 - x
lemma noncvxExampleFun_def (x : ℝ) :
    noncvxExampleFun x = if x < -1 then 1 + x else if x ≤ 1 then 0 else 1 - x := by rfl

private lemma noncvxExampleFun_eq_min (x : ℝ) : noncvxExampleFun x = min 0 (1 - |x|) := by
  rw [noncvxExampleFun_def]; split_ifs with h1 h2
  · rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  · exact (min_eq_left (by linarith [abs_le.mpr ⟨by linarith, h2⟩])).symm
  · rw [abs_of_pos (by linarith), min_eq_right (by linarith)]

/-- Example 56: `noncvxExampleFun` is continuous. -/
theorem continuous_noncvxExampleFun : Continuous noncvxExampleFun :=
  (funext noncvxExampleFun_eq_min) ▸ continuous_const.min (continuous_const.sub continuous_abs)

/-- Example 56: `noncvxExampleFun` is not convex on `Set.univ`. -/
theorem not_convexOn_noncvxExampleFun : ¬ ConvexOn ℝ Set.univ noncvxExampleFun := fun hconv ↦ by
  have hmid := hconv.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [noncvxExampleFun_def] at hmid

/-- Example 56: lifted `noncvxExampleFun` is not convex. -/
theorem not_isConvexFun_noncvxExampleFun :
    ¬ IsConvexFun (fun x : ℝ ↦ (noncvxExampleFun x : EReal)) := fun hconv ↦ by
  have hconvOn := (isConvexFun_iff_convexOn_toReal (fun _ ↦ EReal.coe_ne_bot _)).mp hconv
  have hdom : effDom (fun x : ℝ ↦ (noncvxExampleFun x : EReal)) = Set.univ := by
    ext x; simp [EReal.coe_lt_top]
  exact not_convexOn_noncvxExampleFun (by simpa [hdom, EReal.toReal_coe] using hconvOn)

/-- Example 56: `horizonFun` of `noncvxExampleFun` equals `u ↦ -|u|`. -/
theorem horizonFun_noncvxExampleFun (u : ℝ) :
    horizonFun (fun x : ℝ ↦ (noncvxExampleFun x : EReal)) u = ((-|u| : ℝ) : EReal) := by
  refine ereal_eq_of_forall_coe_ge fun r ↦ ?_
  rw [← mem_epigraph_iff (p := (u, r)), epigraph_horizonFun_eq_horizonCone, EReal.coe_le_coe_iff]
  constructor
  · intro hmem; obtain ⟨t, p, ht_pos, _, hp_epi, hlim⟩ := mem_horizonCone_iff_seq.mp hmem
    refine le_of_tendsto_of_tendsto
      (((continuous_abs.tendsto u).comp ((continuous_fst.tendsto (u, r)).comp hlim)).neg)
      ((continuous_snd.tendsto (u, r)).comp hlim) (Filter.Eventually.of_forall fun k ↦ ?_)
    have hp_le := EReal.coe_le_coe_iff.mp
      (mem_epigraph_iff (f := fun x : ℝ ↦ (noncvxExampleFun x : EReal)).mp (hp_epi k))
    have hmin_ge : -|(p k).1| ≤ noncvxExampleFun (p k).1 := by
      rw [noncvxExampleFun_eq_min]; by_cases h1 : |(p k).1| ≤ 1
      · rw [min_eq_left (by linarith)]; linarith [abs_nonneg (p k).1]
      · rw [min_eq_right (by linarith)]; linarith
    change -|t k * (p k).1| ≤ t k * (p k).2
    rw [abs_mul, abs_of_pos (ht_pos k)]; nlinarith [ht_pos k]
  · intro hle
    refine mem_horizonCone_iff_seq.mpr
      ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun k ↦ (((k : ℝ) + 1) * u, ((k : ℝ) + 1) * r + 1),
        fun k ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
        fun k ↦ mem_epigraph_iff.mpr (EReal.coe_le_coe_iff.mpr (by
          rw [noncvxExampleFun_eq_min]; refine (min_le_right 0 _).trans ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; nlinarith)), ?_⟩
    have hEq : (fun k : ℕ ↦
        (1 / ((k : ℝ) + 1)) • (((k : ℝ) + 1) * u, ((k : ℝ) + 1) * r + 1)) =
        fun k : ℕ ↦ (u, r + 1 / ((k : ℝ) + 1)) := by
      ext k <;> simp only [Prod.smul_mk, smul_eq_mul] <;>
        field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
    exact hEq ▸ tendsto_const_nhds.prodMk_nhds (by
      simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat)

private lemma noncvxExampleFun_sub_le_abs (a b : ℝ) :
    noncvxExampleFun a - noncvxExampleFun b ≤ |a - b| := by
  rw [noncvxExampleFun_eq_min, noncvxExampleFun_eq_min]; by_cases hb : 0 ≤ 1 - |b|
  · rw [min_eq_left hb]; linarith [min_le_left 0 (1 - |a|), abs_nonneg (a - b)]
  · rw [min_eq_right (le_of_not_ge hb)]
    have htri := abs_sub_le b a 0; rw [sub_zero, sub_zero, abs_sub_comm] at htri
    linarith [min_le_right 0 (1 - |a|)]

/-- Example 56: supremum of difference quotients equals `|u|`. -/
theorem iSup_quotient_noncvxExampleFun (u : ℝ) :
    (⨆ (x : ℝ) (t : {t : ℝ // 0 < t}),
      (((noncvxExampleFun (x + (t : ℝ) * u) - noncvxExampleFun x) / (t : ℝ) : ℝ) : EReal)) =
      ((|u| : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x t ↦ EReal.coe_le_coe_iff.mpr <| (div_le_iff₀ t.2).mpr ?_) ?_
  · have hlip := noncvxExampleFun_sub_le_abs (x + (t : ℝ) * u) x
    rw [add_sub_cancel_left, abs_mul, abs_of_pos t.2] at hlip; linarith
  · rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · refine le_iSup₂_of_le (1 - u) ⟨1, zero_lt_one⟩ (EReal.coe_le_coe_iff.mpr ?_)
      change |u| ≤ (noncvxExampleFun (1 - u + 1 * u) - noncvxExampleFun (1 - u)) / 1
      rw [noncvxExampleFun_eq_min, noncvxExampleFun_eq_min, show 1 - u + 1 * u = 1 by ring,
        abs_one, sub_self, min_self, abs_of_neg hu_neg, abs_of_pos (by linarith : 0 < 1 - u),
        min_eq_right (by linarith), div_one]; linarith
    · exact le_iSup₂_of_le 0 ⟨1, zero_lt_one⟩ (EReal.coe_le_coe_iff.mpr (by simp))
    · refine le_iSup₂_of_le (-1 - u) ⟨1, zero_lt_one⟩ (EReal.coe_le_coe_iff.mpr ?_)
      change |u| ≤ (noncvxExampleFun (-1 - u + 1 * u) - noncvxExampleFun (-1 - u)) / 1
      rw [noncvxExampleFun_eq_min, noncvxExampleFun_eq_min, show -1 - u + 1 * u = -1 by ring,
        abs_neg, abs_one, sub_self, min_self, abs_of_pos hu_pos,
        abs_of_neg (by linarith : -1 - u < 0), min_eq_right (by linarith), div_one]; linarith

/-- Example 56: for `u ≠ 0`, `horizonFun` differs from the quotient sup. -/
theorem horizonFun_noncvxExampleFun_ne_iSup_quotient {u : ℝ} (hu : u ≠ 0) :
    horizonFun (fun x : ℝ ↦ (noncvxExampleFun x : EReal)) u ≠
      ⨆ (x : ℝ) (t : {t : ℝ // 0 < t}),
        (((noncvxExampleFun (x + (t : ℝ) * u) - noncvxExampleFun x) / (t : ℝ) : ℝ) : EReal) := by
  rw [horizonFun_noncvxExampleFun, iSup_quotient_noncvxExampleFun]
  exact fun hEq ↦ hu (abs_eq_zero.mp (by linarith [EReal.coe_eq_coe_iff.mp hEq]))

end NonconvexExample

/-! ### Section 5.2: Proposition 57, Example 58, and universal decomposition -/

section KIncreasingCharacterization

private lemma polarCone_eq_dualCone_neg {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] (S : Set E₂) : polarCone S = dualCone (-S) := by
  ext v; simp only [mem_polarCone_iff, mem_dualCone_iff, Set.mem_neg]
  exact ⟨fun h u hu ↦ by have hle := h (-u) hu; rwa [inner_neg_left, neg_nonpos] at hle,
    fun h u hu ↦ by
      have hge := h (-u) (by simpa); rwa [inner_neg_left, Left.nonneg_neg_iff] at hge⟩

/-- Proposition 57 (i ↔ ii). -/
theorem exists_cone_isKIncreasing_and_isKConvex_iff {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {g : E₂ → EReal}
    (hg : g ∈ gamma0Set E₂) {F : E₁ → WithTop E₂} (hdom : Convex ℝ (domMap F)) :
    (∃ K : Set E₂, IsCone K ∧ IsKIncreasing K g ∧ IsKConvex K F) ↔
      IsKIncreasing (kFCone F) g := by
  refine ⟨fun ⟨K, hK, hinc, hF⟩ ↦ ?_, fun hinc ↦
    ⟨kFCone F, isCone_kFCone F, hinc, isKConvex_kFCone hdom⟩⟩
  have hsub := (isKIncreasing_iff_subset_neg_horizonLevelCone hg hK).mp hinc
  have hF_neg := hF.mono hK (isCone_horizonLevelCone hg).neg (convex_horizonLevelCone hg).neg hsub
  exact (isKIncreasing_iff_subset_neg_horizonLevelCone hg (isCone_kFCone F)).mpr
    (kFCone_subset (isCone_horizonLevelCone hg).neg (isClosed_horizonLevelCone g).neg
      (convex_horizonLevelCone hg).neg hF_neg)

/-- Proposition 57 (lines 1916–1942):
4-way TFAE. -/
theorem exists_cone_isKIncreasing_and_isKConvex_tfae {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {g : E₂ → EReal} (hg : g ∈ gamma0Set E₂) {F : E₁ → WithTop E₂}
    (hdom : Convex ℝ (domMap F)) (hprop : IsProperFun (compExtended g F)) :
    [∃ K : Set E₂, IsCone K ∧ IsKIncreasing K g ∧ IsKConvex K F,
      IsKIncreasing (kFCone F) g,
      kFCone F ⊆ -horizonLevelCone g,
      polarCone (horizonLevelCone g) ⊆ dualCone (kFCone F)].TFAE := by
  have hFprop : IsProperMap F := isProperMap_of_isProperFun_compExtended hprop
  tfae_have 1 → 2 := fun ⟨K, hK, hinc, hF⟩ ↦ by
    have hsub := (isKIncreasing_iff_subset_neg_horizonLevelCone hg hK).mp hinc
    have hF_neg := hF.mono hK
      (isCone_horizonLevelCone hg).neg (convex_horizonLevelCone hg).neg hsub
    exact (isKIncreasing_iff_subset_neg_horizonLevelCone hg (isCone_kFCone F)).mpr
      (kFCone_subset_of_isClosed hFprop (isCone_horizonLevelCone hg).neg
        (isClosed_horizonLevelCone g).neg hF_neg)
  tfae_have 2 → 3 := (isKIncreasing_iff_subset_neg_horizonLevelCone hg (isCone_kFCone F)).mp
  tfae_have 3 → 4 := fun hsub ↦
    polarCone_eq_dualCone_neg (horizonLevelCone g) ▸ dualCone_anti hsub
  tfae_have 4 → 3 := fun hpol ↦ by
    rw [polarCone_eq_dualCone_neg] at hpol; have hanti := dualCone_anti hpol
    rwa [dualCone_dualCone_eq_self (isCone_kFCone F) (isClosed_kFCone F) (convex_kFCone F),
      dualCone_dualCone_eq_self (isCone_horizonLevelCone hg).neg (isClosed_horizonLevelCone g).neg
        (convex_horizonLevelCone hg).neg] at hanti
  tfae_have 3 → 1 := fun hsub ↦ ⟨kFCone F, isCone_kFCone F,
    (isKIncreasing_iff_subset_neg_horizonLevelCone hg (isCone_kFCone F)).mpr hsub,
    isKConvex_kFCone hdom⟩
  tfae_finish

end KIncreasingCharacterization

/-! ### Example 58 & Remark -/

section CounterexampleAndDecomposition

/-- Example 58:
`g(x,y) = |x|`. -/
def ex58G (p : EuclideanSpace ℝ (Fin 2)) : EReal := ((|p 0| : ℝ) : EReal)
lemma ex58G_def (p : EuclideanSpace ℝ (Fin 2)) : ex58G p = ((|p 0| : ℝ) : EReal) := by rfl
@[simp] lemma ex58G_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex58G p = ((|p 0| : ℝ) : EReal) := by rfl

/-- Example 58:
`F(x,y) = (x^2, y)`. -/
noncomputable def ex58F : EuclideanSpace ℝ (Fin 2) → WithTop (EuclideanSpace ℝ (Fin 2)) :=
  liftTotal fun p ↦ WithLp.toLp 2 ![(p 0) ^ 2, p 1]
lemma ex58F_def :
    ex58F = liftTotal fun p : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![(p 0) ^ 2, p 1] := by rfl
@[simp] lemma ex58F_apply (p : EuclideanSpace ℝ (Fin 2)) :
    ex58F p = ((WithLp.toLp 2 ![(p 0) ^ 2, p 1] : EuclideanSpace ℝ (Fin 2)) :
      WithTop (EuclideanSpace ℝ (Fin 2))) := by rw [ex58F_def, liftTotal_apply]

/-- Example 58: `ex58G ∈ gamma0Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem ex58G_mem_gamma0Set : ex58G ∈ gamma0Set (EuclideanSpace ℝ (Fin 2)) := by
  refine coe_mem_gamma0Set ⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩
    (PiLp.continuous_apply 2 _ 0).abs
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * p 0 + b * q 0| ≤ |a * p 0| + |b * q 0| := abs_add_le _ _
    _ = a * |p 0| + b * |q 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Example 58: `(compExtended ex58G ex58F) p = (((p 0) ^ 2 : ℝ) : EReal)`. -/
@[simp] theorem compExtended_ex58G_ex58F_eq (p : EuclideanSpace ℝ (Fin 2)) :
    compExtended ex58G ex58F p = (((p 0) ^ 2 : ℝ) : EReal) := by
  rw [ex58F_def, compExtended_liftTotal_apply, ex58G_apply]
  simp [abs_of_nonneg (sq_nonneg (p 0))]

private lemma convex_combination_sq_le {a x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ 1 - a) :
    (a * x + (1 - a) * y) ^ 2 ≤ a * x ^ 2 + (1 - a) * y ^ 2 := by
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)),
    show a * x ^ 2 + (1 - a) * y ^ 2 - (a * x + (1 - a) * y) ^ 2 =
      a * (1 - a) * (x - y) ^ 2 by ring]

/-- Example 58: `compExtended ex58G ex58F ∈ gamma0Set (EuclideanSpace ℝ (Fin 2))`. -/
theorem compExtended_ex58G_ex58F_mem_gamma0Set :
    compExtended ex58G ex58F ∈ gamma0Set (EuclideanSpace ℝ (Fin 2)) := by
  rw [funext compExtended_ex58G_ex58F_eq]
  refine coe_mem_gamma0Set ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
    ((PiLp.continuous_apply 2 _ 0).pow 2)
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    convex_combination_sq_le (x := p 0) (y := q 0) ha hb

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Example 58: `kFCone ex58F = ℝ_+ × {0}`. -/
theorem kFCone_ex58F_eq :
    kFCone ex58F = {q : EuclideanSpace ℝ (Fin 2) | 0 ≤ q 0 ∧ q 1 = 0} := by
  have hdom : Convex ℝ (domMap ex58F) := by rw [ex58F_def, domMap_liftTotal]; exact convex_univ
  have hdual : dualCone (kFCone ex58F) = {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} := by
    rw [dualCone_kFCone_eq hdom]; ext u; simp only [Set.mem_ofPred]
    rw [isConvexFun_iff_convexOn_toReal (scalarize_ne_bot u ex58F), effDom_scalarize, ex58F_def,
      domMap_liftTotal]
    have hval : ∀ p : EuclideanSpace ℝ (Fin 2),
        (scalarize u (liftTotal fun p : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![(p 0) ^ 2, p 1]) p).toReal = u 0 * (p 0) ^ 2 + u 1 * p 1 := fun p ↦ by
      rw [scalarize_liftTotal_apply, EReal.toReal_coe, inner_fin2_eq]; simp
    refine ⟨fun hconv ↦ ?_, fun hu0 ↦ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩⟩
    · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
      let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have hmid := hconv.2 (Set.mem_univ p) (Set.mem_univ q)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = 0 := by ext i; fin_cases i <;> simp [p, q]
      dsimp only at hmid; rw [hpq, hval 0, hval p, hval q] at hmid; simp [p, q] at hmid; linarith
    · simp only [smul_eq_mul, hval, PiLp.add_apply, PiLp.smul_apply]
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
      linarith [mul_le_mul_of_nonneg_left
        (convex_combination_sq_le (x := p 0) (y := q 0) ha hb) hu0]
  rw [← dualCone_dualCone_eq_self (isCone_kFCone ex58F) (isClosed_kFCone ex58F)
    (convex_kFCone ex58F), hdual]
  ext q; simp only [mem_dualCone_iff, Set.mem_ofPred, inner_fin2_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hq0, hq1⟩ u hu0 ↦ by
    rw [hq1, mul_zero, add_zero]; exact mul_nonneg hu0 hq0⟩
  have h1 : 0 ≤ q 0 := by simpa using h (WithLp.toLp 2 ![1, 0]) (by norm_num)
  have h2 : 0 ≤ q 1 := by simpa using h (WithLp.toLp 2 ![0, 1]) le_rfl
  have h3 : 0 ≤ -q 1 := by simpa using h (WithLp.toLp 2 ![0, -1]) le_rfl
  exact ⟨h1, by linarith⟩

/-- Example 58: `ex58G` is not `(kFCone ex58F)`-increasing. -/
theorem not_isKIncreasing_kFCone_ex58 : ¬ IsKIncreasing (kFCone ex58F) ex58G := fun hinc ↦ by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hle : coneLE (kFCone ex58F) p 0 :=
    coneLE_iff.mpr (by rw [kFCone_ex58F_eq]; exact ⟨by simp [p], by simp [p]⟩)
  have hg_le := isKIncreasing_iff.mp hinc hle
  simp only [ex58G_apply, PiLp.zero_apply, abs_zero, EReal.coe_zero, p] at hg_le
  have h1 : (1 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp (by simpa using hg_le)
  linarith

/-- Example 58: no cone `K` makes `ex58G` $K$-increasing and `ex58F` $K$-convex. -/
theorem not_exists_cone_ex58 :
    ¬ ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCone K ∧ IsKIncreasing K ex58G ∧ IsKConvex K ex58F := by
  have hdom : Convex ℝ (domMap ex58F) := by rw [ex58F_def, domMap_liftTotal]; exact convex_univ
  rw [exists_cone_isKIncreasing_and_isKConvex_iff ex58G_mem_gamma0Set hdom]
  exact not_isKIncreasing_kFCone_ex58

/-- Line 1955 decomposition remark: every `φ ∈ gammaSet E₁` decomposes on any nontrivial real
inner product space `E₂` as `φ = compExtended g F` with `g ∈ gamma0Set E₂`, `IsProperMap F`,
`IsKConvex {t • e₀ | 0 ≤ t} F`, `IsKIncreasing {t • e₀ | 0 ≤ t} g`, and
`IsKIncreasing (kFCone F) g`. -/
theorem exists_decomposition_compExtended_of_isProper_convex {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [Nontrivial E₂]
    {φ : E₁ → EReal} (hφ : φ ∈ gammaSet E₁) :
    ∃ (e₀ : E₂) (g : E₂ → EReal) (F : E₁ → WithTop E₂),
      ‖e₀‖ = 1 ∧ g ∈ gamma0Set E₂ ∧ IsProperMap F ∧ compExtended g F = φ ∧
        IsKConvex {y : E₂ | ∃ t : ℝ, 0 ≤ t ∧ y = t • e₀} F ∧
        IsKIncreasing {y : E₂ | ∃ t : ℝ, 0 ≤ t ∧ y = t • e₀} g ∧
        IsKIncreasing (kFCone F) g := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E₂)
  let e₀ : E₂ := ‖v‖⁻¹ • v
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let g : E₂ → EReal := fun y ↦ ((inner ℝ e₀ y : ℝ) : EReal)
  let F : E₁ → WithTop E₂ := fun x ↦
    if φ x = ⊤ then ⊤ else (((φ x).toReal • e₀ : E₂) : WithTop E₂)
  let K₀ : Set E₂ := {y : E₂ | ∃ t : ℝ, 0 ≤ t ∧ y = t • e₀}
  obtain ⟨hφ_prop, hφ_conv⟩ := mem_gammaSet_iff.mp hφ
  obtain ⟨⟨x₀, hx₀⟩, hφ_bot⟩ := isProperFun_iff.mp hφ_prop
  have hg_gamma0 : g ∈ gamma0Set E₂ := coe_mem_gamma0Set
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [inner_add_right, real_inner_smul_right, smul_eq_mul, le_rfl]⟩
    (continuous_const.inner continuous_id)
  have hdom_eq : domMap F = effDom φ := by
    ext x; rw [mem_domMap_iff, mem_effDom_iff, lt_top_iff_ne_top]
    by_cases htop : φ x = ⊤ <;> simp [F, htop]
  have hF_prop : IsProperMap F := isProperMap_iff.mpr (hdom_eq ▸ ⟨x₀, hx₀⟩)
  have ⟨hdom_phi, hsec_phi⟩ := (isConvexFun_iff_secant hφ_bot).mp hφ_conv
  have hdom_conv : Convex ℝ (domMap F) := hdom_eq ▸ hdom_phi
  have hcomp : compExtended g F = φ := by
    ext x; cases hφx : φ x with
    | bot => exact absurd hφx (hφ_bot x)
    | top => rw [compExtended_of_eq_top (by simp [F, hφx])]
    | coe r =>
      have hFx : F x = ((r • e₀ : E₂) : WithTop E₂) := by simp [F, hφx]
      rw [compExtended_of_eq_coe hFx]; dsimp only [g]
      rw [real_inner_smul_right, he₀_inner, mul_one]
  have hK₀_cone : IsCone K₀ := isCone_iff.mpr ⟨⟨0, 0, le_rfl, (zero_smul ℝ e₀).symm⟩,
    fun _ ⟨t, ht, hy⟩ s hs ↦ ⟨s * t, mul_nonneg hs ht, by rw [hy, smul_smul]⟩⟩
  have hK₀_conv : Convex ℝ K₀ := fun _ ⟨t₁, ht₁, hy₁⟩ _ ⟨t₂, ht₂, hy₂⟩ a b ha hb _ ↦
    ⟨a * t₁ + b * t₂, add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂),
      by rw [hy₁, hy₂]; module⟩
  have hF_Kconv : IsKConvex K₀ F := by
    rw [isKConvex_iff_secant hK₀_cone hF_prop]
    refine ⟨hK₀_conv, hdom_conv, fun x₁ x₂ y₁ y₂ hFx₁ hFx₂ α hα ↦ ?_⟩
    have hx₁ : x₁ ∈ effDom φ :=
      hdom_eq ▸ mem_domMap_iff.mpr (by rw [hFx₁]; exact WithTop.coe_ne_top)
    have hx₂ : x₂ ∈ effDom φ :=
      hdom_eq ▸ mem_domMap_iff.mpr (by rw [hFx₂]; exact WithTop.coe_ne_top)
    have hy₁ : y₁ = (φ x₁).toReal • e₀ := by
      simpa [F, lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₁)] using hFx₁.symm
    have hy₂ : y₂ = (φ x₂).toReal • e₀ := by
      simpa [F, lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₂)] using hFx₂.symm
    have hz_ne : φ (α • x₁ + (1 - α) • x₂) ≠ ⊤ := lt_top_iff_ne_top.mp (mem_effDom_iff.mp
      (hdom_phi hx₁ hx₂ hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)))
    have hsec := hsec_phi x₁ hx₁ x₂ hx₂ α hα
    rw [← EReal.coe_toReal (lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₁)) (hφ_bot _),
      ← EReal.coe_toReal (lt_top_iff_ne_top.mp (mem_effDom_iff.mp hx₂)) (hφ_bot _),
      ← EReal.coe_toReal hz_ne (hφ_bot _), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hsec
    refine ⟨(φ (α • x₁ + (1 - α) • x₂)).toReal • e₀, by simp [F, hz_ne], coneLE_iff.mpr
      ⟨α * (φ x₁).toReal + (1 - α) * (φ x₂).toReal - (φ (α • x₁ + (1 - α) • x₂)).toReal,
        sub_nonneg.mpr hsec, by rw [hy₁, hy₂]; module⟩⟩
  have hg_Kinc : IsKIncreasing K₀ g := fun y₁ y₂ hle ↦ by
    obtain ⟨t, ht, hdiff⟩ := coneLE_iff.mp hle
    have hinner : inner ℝ e₀ (y₂ - y₁) = t := by
      rw [hdiff, real_inner_smul_right, he₀_inner, mul_one]
    rw [inner_sub_right] at hinner; simp only [g, EReal.coe_le_coe_iff]; linarith
  exact ⟨e₀, g, F, he₀_norm, hg_gamma0, hF_prop, hcomp, hF_Kconv, hg_Kinc,
    (exists_cone_isKIncreasing_and_isKConvex_iff hg_gamma0 hdom_conv).mp
      ⟨K₀, hK₀_cone, hg_Kinc, hF_Kconv⟩⟩

end CounterexampleAndDecomposition

/-! ### Section 5.3: Beyond $K$-monotonicity (Propositions 59, 60, and 61) -/

section BeyondKMonotonicity

/-- Monotonicity with respect to `kEpigraph K F` (Eq. (19), lines 1961–1964). -/
def IsKEpiIncreasing {E₁ E₂ : Type*} [AddCommGroup E₂] (K : Set E₂) (F : E₁ → WithTop E₂)
    (g : E₂ → EReal) : Prop :=
  ∀ ⦃x : E₁⦄ ⦃y₀ y : E₂⦄, F x = (y₀ : WithTop E₂) → (x, y) ∈ kEpigraph K F → g y₀ ≤ g y
lemma isKEpiIncreasing_def {E₁ E₂ : Type*} [AddCommGroup E₂] (K : Set E₂) (F : E₁ → WithTop E₂)
    (g : E₂ → EReal) : IsKEpiIncreasing K F g =
      ∀ ⦃x : E₁⦄ ⦃y₀ y : E₂⦄, F x = (y₀ : WithTop E₂) → (x, y) ∈ kEpigraph K F → g y₀ ≤ g y := by
  rfl
@[simp, grind =] lemma isKEpiIncreasing_iff {E₁ E₂ : Type*} [AddCommGroup E₂] {K : Set E₂}
    {F : E₁ → WithTop E₂} {g : E₂ → EReal} : IsKEpiIncreasing K F g ↔
      ∀ ⦃x : E₁⦄ ⦃y₀ y : E₂⦄, F x = (y₀ : WithTop E₂) → (x, y) ∈ kEpigraph K F → g y₀ ≤ g y := by
  rfl

/-- Every $K$-increasing function is increasing with respect to `kEpigraph K F`. -/
theorem IsKIncreasing.isKEpiIncreasing {E₁ E₂ : Type*} [AddCommGroup E₂] {K : Set E₂}
    {g : E₂ → EReal} (hg : IsKIncreasing K g) (F : E₁ → WithTop E₂) :
    IsKEpiIncreasing K F g := fun _ _ _ hFx hmem ↦ by
  obtain ⟨y₀', hFx', hle⟩ := mem_kEpigraph_iff.mp hmem
  rw [hFx, WithTop.coe_inj] at hFx'; subst hFx'; exact isKIncreasing_iff.mp hg hle

/-- Antitonicity of `IsKEpiIncreasing` in the cone argument. -/
theorem IsKEpiIncreasing.anti {E₁ E₂ : Type*} [AddCommGroup E₂] {K₁ K₂ : Set E₂}
    {F : E₁ → WithTop E₂} {g : E₂ → EReal} (hsub : K₁ ⊆ K₂) (hinc : IsKEpiIncreasing K₂ F g) :
    IsKEpiIncreasing K₁ F g := fun _ _ _ hFx hmem ↦ hinc hFx (kEpigraph_mono hsub F hmem)

/-- Monotonicity with respect to `convexHull ℝ (graphMap F)` (Eq. (20)). -/
def IsConvGraphIncreasing {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂]
    [Module ℝ E₂] (F : E₁ → WithTop E₂) (g : E₂ → EReal) : Prop :=
  ∀ ⦃x : E₁⦄ ⦃y₀ y : E₂⦄, F x = (y₀ : WithTop E₂) → (x, y) ∈ convexHull ℝ (graphMap F) →
    g y₀ ≤ g y
lemma isConvGraphIncreasing_def {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [AddCommMonoid E₂] [Module ℝ E₂] (F : E₁ → WithTop E₂) (g : E₂ → EReal) :
    IsConvGraphIncreasing F g = ∀ ⦃x : E₁⦄ ⦃y₀ y : E₂⦄,
      F x = (y₀ : WithTop E₂) → (x, y) ∈ convexHull ℝ (graphMap F) → g y₀ ≤ g y := by rfl
@[simp, grind =] lemma isConvGraphIncreasing_iff {E₁ E₂ : Type*} [AddCommMonoid E₁]
    [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂] {F : E₁ → WithTop E₂} {g : E₂ → EReal} :
    IsConvGraphIncreasing F g ↔ ∀ ⦃x : E₁⦄ ⦃y₀ y : E₂⦄,
      F x = (y₀ : WithTop E₂) → (x, y) ∈ convexHull ℝ (graphMap F) → g y₀ ≤ g y := by rfl

/-- When `K` is a cone and `F` is $K$-convex, `IsKEpiIncreasing K F g` implies
`IsConvGraphIncreasing F g` (line 1989). -/
theorem IsKEpiIncreasing.isConvGraphIncreasing {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {K : Set E₂} (hK : IsCone K) {F : E₁ → WithTop E₂}
    (hF : IsKConvex K F) {g : E₂ → EReal} (hinc : IsKEpiIncreasing K F g) :
    IsConvGraphIncreasing F g :=
  let hsub := convexHull_min (graphMap_subset_kEpigraph hK F) (isKConvex_iff.mp hF)
  fun _ _ _ hFx hmem ↦ hinc hFx (hsub hmem)

/-- Proposition 61 (lines 1991–2005): if `domMap F` is convex, `g ∈ gammaSet E₂`, and
`IsConvGraphIncreasing F g`, then `compExtended g F` is convex. -/
theorem isConvexFun_compExtended_of_isConvGraphIncreasing {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] {F : E₁ → WithTop E₂}
    (hdom : Convex ℝ (domMap F)) {g : E₂ → EReal} (hg : g ∈ gammaSet E₂)
    (hinc : IsConvGraphIncreasing F g) : IsConvexFun (compExtended g F) :=
  isConvexFun_compExtended_aux hg fun x₁ x₂ y₁ y₂ a b hFx₁ hFx₂ ha hb hab ↦ by
    obtain ⟨yz, hyz⟩ := WithTop.ne_top_iff_exists.mp (mem_domMap_iff.mp <| hdom
      (mem_domMap_iff.mpr (by rw [hFx₁]; exact WithTop.coe_ne_top))
      (mem_domMap_iff.mpr (by rw [hFx₂]; exact WithTop.coe_ne_top)) ha hb hab)
    have hgm₁ : (x₁, y₁) ∈ graphMap F := mem_graphMap_iff.mpr hFx₁
    have hgm₂ : (x₂, y₂) ∈ graphMap F := mem_graphMap_iff.mpr hFx₂
    have hcomb_co : (a • x₁ + b • x₂, a • y₁ + b • y₂) ∈ convexHull ℝ (graphMap F) := by
      simpa [Prod.smul_mk, Prod.mk_add_mk] using (convex_convexHull ℝ (graphMap F))
        (subset_convexHull ℝ (graphMap F) hgm₁) (subset_convexHull ℝ (graphMap F) hgm₂) ha hb hab
    rw [compExtended_of_eq_coe hyz.symm]
    exact isConvGraphIncreasing_iff.mp hinc hyz.symm hcomb_co

/-- Proposition 59 ([BHN 21, Proposition 1]): if `K ⊆ E₂` is a cone,
`F` is $K$-convex, `g ∈ gammaSet E₂`, and `IsKEpiIncreasing K F g`, then `compExtended g F` is
convex. -/
theorem isConvexFun_compExtended_of_isKEpiIncreasing {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] {K : Set E₂} (hK : IsCone K)
    {F : E₁ → WithTop E₂} (hF : IsKConvex K F) {g : E₂ → EReal} (hg : g ∈ gammaSet E₂)
    (hinc : IsKEpiIncreasing K F g) : IsConvexFun (compExtended g F) := by
  have hdom : Convex ℝ (domMap F) := by
    by_cases hprop : IsProperMap F
    · exact ((isKConvex_iff_secant hK hprop).mp hF).2.1
    · have hempty : domMap F = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (mt isProperMap_iff.mpr hprop)
      exact hempty ▸ convex_empty
  exact isConvexFun_compExtended_of_isConvGraphIncreasing hdom hg
    (hinc.isConvGraphIncreasing hK hF)

/-- Proposition 60 (closed convex cone version, lines 1975–1985). -/
theorem exists_closed_convex_cone_isKEpiIncreasing_iff {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {F : E₁ → WithTop E₂}
    (hdom : Convex ℝ (domMap F)) {g : E₂ → EReal} :
    (∃ K : Set E₂, IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧ IsKEpiIncreasing K F g ∧ IsKConvex K F) ↔
      IsKEpiIncreasing (kFCone F) F g :=
  ⟨fun ⟨_, hK, hcl, hconv, hinc, hF⟩ ↦ hinc.anti (kFCone_subset hK hcl hconv hF),
    fun hinc ↦ ⟨kFCone F, isCone_kFCone F, isClosed_kFCone F, convex_kFCone F, hinc,
      isKConvex_kFCone hdom⟩⟩

/-- Proposition 60 (closed cone version, lines 1975–1985). -/
theorem exists_closed_cone_isKEpiIncreasing_iff {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {F : E₁ → WithTop E₂}
    (hdom : Convex ℝ (domMap F)) {g : E₂ → EReal} (hprop : IsProperFun (compExtended g F)) :
    (∃ K : Set E₂, IsCone K ∧ IsClosed K ∧ IsKEpiIncreasing K F g ∧ IsKConvex K F) ↔
      IsKEpiIncreasing (kFCone F) F g :=
  ⟨fun ⟨_, hK, hcl, hinc, hF⟩ ↦
      hinc.anti (kFCone_subset_of_isClosed
        (isProperMap_of_isProperFun_compExtended hprop) hK hcl hF),
    fun hinc ↦ ⟨kFCone F, isCone_kFCone F, isClosed_kFCone F, hinc, isKConvex_kFCone hdom⟩⟩

end BeyondKMonotonicity

end Papers.arxiv_2107_00117

end
