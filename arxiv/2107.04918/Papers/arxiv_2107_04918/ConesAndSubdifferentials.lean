module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.AsymptoticCone
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Cones, Pointedness, Horizon Cones, and Clarke Subdifferential Relationships

Formalizes Section 2.1–2.2 of Burke and Lin (`arXiv:2107.04918`) on finite-dimensional real inner
product and Euclidean spaces:

1. **Cones, pointedness, horizon cones, polars, and barrier cones**: `IsCone`, `IsPointedCone`,
   `horizonCone`, `polarSet`, `barrierCone`, `supportFunEReal`, and `indicatorEReal`.
2. **Pointedness and projection estimates**: characterization of pointed closed convex cones via
   `K ∩ (-K) = {0}` and `interior (polarSet K) ≠ ∅`, strict inner-product separation on `K`,
   the projection inner-product lower bound under `z - proj_C(z) ∈ interior (C^∞)^*`, and the
   normal/barrier/horizon cone identities (`ri(bar C) ⊆ K ⊆ bar C`, `C^∞ = (bar C)^*`,
   `cl K = cl(bar C) = (C^∞)^*`).
3. **Subdifferential relationships**: Clarke horizon subdifferential
   `innerErealClarkeHorizonSubdiff`, `ε`-approximate Clarke subdifferential `epsClarkeSubdiff`,
   regular tangent cone `regularTangentCone`, regular subderivative `regularSubderiv`, horizon
   cone identity `horizonCone (∂̄ f(x)) = ∂̄^∞ f(x)`, and exact pointed decomposition
   `∂̄ f(x) = conv ∂f(x) + conv ∂^∞f(x)`.

## Main declarations

- `Papers.arxiv_2107_04918.IsCone`, `Papers.arxiv_2107_04918.IsPointedCone`,
  `Papers.arxiv_2107_04918.horizonCone`, `Papers.arxiv_2107_04918.polarSet`,
  `Papers.arxiv_2107_04918.barrierCone`, `Papers.arxiv_2107_04918.supportFunEReal`,
  `Papers.arxiv_2107_04918.indicatorEReal`.
- `Papers.arxiv_2107_04918.isPointedCone_iff_inter_neg_eq_singleton_zero`,
  `Papers.arxiv_2107_04918.mem_interior_polarSet_iff_exists_pos`,
  `Papers.arxiv_2107_04918.isPointedCone_iff_nonempty_interior_polarSet`,
  `Papers.arxiv_2107_04918.inner_sub_gt_mul_norm_sq_of_sub_proj_mem_interior_polar`,
  `Papers.arxiv_2107_04918.intrinsicInterior_barrierCone_subset_normalUnion`,
  `Papers.arxiv_2107_04918.horizonCone_eq_polarSet_barrierCone`,
  `Papers.arxiv_2107_04918.closure_barrierCone_eq_polarSet_horizonCone`,
  `Papers.arxiv_2107_04918.closure_normalUnion_eq_polarSet_horizonCone`.
- `Papers.arxiv_2107_04918.innerErealClarkeHorizonSubdiff`,
  `Papers.arxiv_2107_04918.epsClarkeSubdiff`,
  `Papers.arxiv_2107_04918.regularTangentCone`,
  `Papers.arxiv_2107_04918.regularSubderiv`,
  `Papers.arxiv_2107_04918.horizonCone_innerErealClarkeSubdiff_eq`,
  `Papers.arxiv_2107_04918.innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone`,
  `Papers.arxiv_2107_04918.innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone`.

## Source correspondence

Anchored to `main.tex`:
- Section 2.1: `IsCone`, `IsPointedCone`, `horizonCone`, `polarSet`,
  `barrierCone`, `supportFunEReal`, `indicatorEReal`, `innerErealClarkeHorizonSubdiff`,
  `epsClarkeSubdiff`, `regularTangentCone`, `regularSubderiv`,
  `horizonCone_innerErealClarkeSubdiff_eq`,
  `innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone`,
  `innerErealClarkeSubdiff_eq_convexHull_add_of_isPointedCone`.
- Section 2.2: `isPointedCone_iff_inter_neg_eq_singleton_zero`,
  `mem_interior_polarSet_iff_exists_pos`, `isPointedCone_iff_nonempty_interior_polarSet`,
  `inner_sub_gt_mul_norm_sq_of_sub_proj_mem_interior_polar`,
  `intrinsicInterior_barrierCone_subset_normalUnion`,
  `horizonCone_eq_polarSet_barrierCone`, `closure_barrierCone_eq_polarSet_horizonCone`,
  `closure_normalUnion_eq_polarSet_horizonCone`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2107_04918

/-! ### Cones, Pointedness, Horizon Cones, and Polars -/

section ConesAndPolars

variable {E : Type*}

/-- A subset `K : Set E` is a cone if it contains `0` and is closed under multiplication by
nonnegative scalars `t ≥ 0`. -/
@[expose]
def IsCone [AddCommMonoid E] [Module ℝ E] (K : Set E) : Prop :=
  (0 : E) ∈ K ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K

/-- Definitional unfolding of `IsCone`. -/
theorem isCone_def [AddCommMonoid E] [Module ℝ E] (K : Set E) :
    IsCone K ↔ (0 : E) ∈ K ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K := Iff.rfl

/-- Membership characterization for `IsCone`. -/
@[grind =]
theorem isCone_iff [AddCommMonoid E] [Module ℝ E] {K : Set E} :
    IsCone K ↔ (0 : E) ∈ K ∧ ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K := Iff.rfl

/-- A cone `K : Set E` is pointed if for every `k ≥ 2` and `x : Fin k → E` in `K`,
`∑ i, x i = 0` holds if and only if `x i = 0` for all `i`. -/
@[expose]
def IsPointedCone [AddCommMonoid E] [Module ℝ E] (K : Set E) : Prop :=
  IsCone K ∧ ∀ (k : ℕ) (x : Fin k → E), 2 ≤ k → (∀ i, x i ∈ K) →
    (∑ i, x i = 0 ↔ ∀ i, x i = 0)

/-- Definitional unfolding of `IsPointedCone`. -/
theorem isPointedCone_def [AddCommMonoid E] [Module ℝ E] (K : Set E) :
    IsPointedCone K ↔ IsCone K ∧ ∀ (k : ℕ) (x : Fin k → E), 2 ≤ k → (∀ i, x i ∈ K) →
      (∑ i, x i = 0 ↔ ∀ i, x i = 0) := Iff.rfl

/-- Logical characterization for `IsPointedCone`. -/
@[grind =]
theorem isPointedCone_iff [AddCommMonoid E] [Module ℝ E] {K : Set E} :
    IsPointedCone K ↔ IsCone K ∧ ∀ (k : ℕ) (x : Fin k → E), 2 ≤ k → (∀ i, x i ∈ K) →
      (∑ i, x i = 0 ↔ ∀ i, x i = 0) := Iff.rfl

/-- Every pointed cone satisfies `K ∩ (-K) = {0}`. -/
theorem IsPointedCone.inter_neg_eq_singleton_zero [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : IsPointedCone K) : K ∩ (-K) = {0} := by
  ext x
  simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff]
  refine ⟨fun ⟨hxK, hnegK⟩ ↦ ?_, ?_⟩
  · have h := (hK.2 2 ![x, -x] (by norm_num) fun i ↦ by
      fin_cases i
      · exact hxK
      · exact hnegK).1 (by simp)
    exact h 0
  · rintro rfl
    exact ⟨hK.1.1, by simpa using hK.1.1⟩

private lemma sum_mem_of_convex_isCone [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hconv : Convex ℝ K) (hcone : IsCone K)
    {ι : Type*} (s : Finset ι) {x : ι → E} (hx : ∀ i ∈ s, x i ∈ K) :
    ∑ i ∈ s, x i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hcone.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have haK : (2 : ℝ) • x a ∈ K :=
      hcone.2 (x a) (hx a (Finset.mem_insert_self a s)) 2 (by norm_num)
    have hsK : (2 : ℝ) • ∑ i ∈ s, x i ∈ K :=
      hcone.2 _ (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)) 2 (by norm_num)
    have hcomb := hconv haK hsK (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert hcomb using 1
    module

/-- For a convex cone `K`, pointedness is equivalent to `K ∩ (-K) = {0}`. -/
theorem isPointedCone_iff_inter_neg_eq_singleton_zero [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hconv : Convex ℝ K) (hcone : IsCone K) :
    IsPointedCone K ↔ K ∩ (-K) = {0} := by
  refine ⟨IsPointedCone.inter_neg_eq_singleton_zero, fun hinter ↦ ⟨hcone, fun k x _ hxK ↦ ?_⟩⟩
  refine ⟨fun hsum i₀ ↦ ?_, fun h0 ↦ Finset.sum_eq_zero fun i _ ↦ h0 i⟩
  have hsplit : x i₀ + ∑ i ∈ Finset.univ.erase i₀, x i = 0 := by
    rw [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
    exact hsum
  have hneg_mem : -x i₀ ∈ K := by
    have heq : -x i₀ = ∑ i ∈ Finset.univ.erase i₀, x i :=
      (eq_neg_of_add_eq_zero_right hsplit).symm
    rw [heq]
    exact sum_mem_of_convex_isCone hconv hcone _ fun i _ ↦ hxK i
  have hmem : x i₀ ∈ K ∩ (-K) := ⟨hxK i₀, by simpa using hneg_mem⟩
  rwa [hinter, mem_singleton_iff] at hmem

/-- The horizon cone `C^∞` of `C : Set E`, defined via Mathlib's `asymptoticCone ℝ C`. -/
@[expose]
noncomputable def horizonCone [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) : Set E :=
  asymptoticCone ℝ C

/-- Definitional unfolding of `horizonCone`. -/
theorem horizonCone_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (C : Set E) :
    horizonCone C = asymptoticCone ℝ C := rfl

/-- Membership characterization for `horizonCone`. -/
@[simp, grind =]
theorem mem_horizonCone_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {C : Set E} {w : E} :
    w ∈ horizonCone C ↔ w ∈ asymptoticCone ℝ C := Iff.rfl

/-- Sequential characterization of the horizon cone in a real normed space: `w ∈ horizonCone C`
iff there exist `x : ℕ → E` in `C` and `t : ℕ → ℝ` with `0 < t k`, `t k → 0`, and
`t k • x k → w`. -/
theorem mem_horizonCone_iff_exists_seq [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {w : E} :
    w ∈ horizonCone C ↔ ∃ (x : ℕ → E) (t : ℕ → ℝ),
      (∀ k, x k ∈ C) ∧ (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto (fun k ↦ t k • x k) atTop (𝓝 w) := by
  rw [mem_horizonCone_iff, mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul]
  have hfreq_iff : (∃ᶠ p in (atTop : Filter ℝ) • 𝓝 w, p ∈ C) ↔
      ∃ᶠ q in (atTop : Filter ℝ) ×ˢ 𝓝 w, q.1 • q.2 ∈ C := by
    simp only [Filter.frequently_iff, Filter.mem_smul, Filter.mem_prod_iff]
    constructor
    · intro h U ⟨s, hs, t, ht, hsub⟩
      obtain ⟨_, ⟨c, hc, y, hy, rfl⟩, hcyC⟩ := h ⟨s, hs, t, ht, Subset.rfl⟩
      exact ⟨(c, y), hsub ⟨hc, hy⟩, hcyC⟩
    · intro h U ⟨s, hs, t, ht, hsub⟩
      obtain ⟨⟨c, y⟩, ⟨hc, hy⟩, hcyC⟩ := h ⟨s, hs, t, ht, Subset.rfl⟩
      exact ⟨c • y, hsub (Set.smul_mem_smul hc hy), hcyC⟩
  rw [hfreq_iff]
  constructor
  · intro hfreq
    have hstep (k : ℕ) : ∃ q : ℝ × E,
        q ∈ Set.Ioi (k : ℝ) ×ˢ Metric.ball w ((1 : ℝ) / ((k : ℝ) + 1)) ∧ q.1 • q.2 ∈ C :=
      Filter.frequently_iff.1 hfreq
        (Filter.prod_mem_prod (Ioi_mem_atTop (k : ℝ)) (Metric.ball_mem_nhds w (by positivity)))
    choose p hp_mem hpC using hstep
    have hc_top : Tendsto (fun k ↦ (p k).1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge b
        refine ⟨N, fun k hk ↦ hN.trans ((Nat.cast_le.2 hk).trans (hp_mem k).1.le)⟩
    have hu_lim : Tendsto (fun k ↦ (p k).2) atTop (𝓝 w) :=
      Metric.tendsto_atTop.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
        refine ⟨N + 1, fun k hk ↦ (hp_mem k).2.trans ?_⟩
        rw [one_div]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hlt : ε⁻¹ < (k : ℝ) + 1 := by
          have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (by omega)
          linarith
        exact inv_lt_of_inv_lt₀ hε hlt
    refine ⟨fun k ↦ (p k).1 • (p k).2, fun k ↦ ((p k).1)⁻¹, hpC,
      fun k ↦ inv_pos.2 (lt_of_le_of_lt (Nat.cast_nonneg k) (hp_mem k).1),
      tendsto_inv_atTop_zero.comp hc_top, hu_lim.congr fun k ↦ ?_⟩
    have hpos : 0 < (p k).1 := lt_of_le_of_lt (Nat.cast_nonneg k) (hp_mem k).1
    rw [inv_smul_smul₀ hpos.ne']
  · rintro ⟨x, t, hxC, ht_pos, ht0, htx⟩
    have ht0_gt : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (Eventually.of_forall fun k ↦ ht_pos k)
    have hc_top : Tendsto (fun k ↦ (t k)⁻¹) atTop atTop := ht0_gt.inv_tendsto_nhdsGT_zero
    refine (hc_top.prodMk htx).frequently ((Eventually.of_forall fun k ↦ ?_).frequently)
    dsimp only
    rw [inv_smul_smul₀ (ht_pos k).ne']
    exact hxC k

/-- `horizonCone C` is closed for every `C : Set E`. -/
theorem isClosed_horizonCone [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) :
    IsClosed (horizonCone C) :=
  isClosed_asymptoticCone

/-- `horizonCone C` is convex whenever `C` is convex. -/
theorem convex_horizonCone [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) : Convex ℝ (horizonCone C) :=
  Convex.asymptoticCone hC

/-- When `C` is nonempty, `horizonCone C` is a cone. -/
theorem isCone_horizonCone_of_nonempty [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : C.Nonempty) : IsCone (horizonCone C) :=
  ⟨zero_mem_asymptoticCone.2 hC, fun _ hw _ ht ↦ smul_mem_asymptoticCone ht hw⟩

/-- For a nonempty closed convex set `C`, `horizonCone C` coincides with `Set.recessionCone ℝ C`. -/
theorem horizonCone_eq_recessionCone [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hconv : Convex ℝ C) (hclosed : IsClosed C) (hne : C.Nonempty) :
    horizonCone C = (Set.recessionCone ℝ C : Set E) :=
  (Convex.recessionCone_eq_asymptoticCone hconv hclosed hne).symm

/-- When `C` is bounded, `horizonCone C ⊆ {0}`. -/
theorem horizonCone_subset_singleton_zero_of_isBounded [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Bornology.IsBounded C) : horizonCone C ⊆ {0} :=
  asymptoticCone_subset_singleton_of_bounded hC

/-- When `C` is nonempty and bounded, `horizonCone C = {0}`. -/
theorem horizonCone_eq_singleton_zero_of_isBounded [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hne : C.Nonempty) (hC : Bornology.IsBounded C) : horizonCone C = {0} :=
  Subset.antisymm (horizonCone_subset_singleton_zero_of_isBounded hC)
    (singleton_subset_iff.2 (zero_mem_asymptoticCone.2 hne))

/-- The polar set `C^* = {v | ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ 1}` in a real inner product space. -/
@[expose]
def polarSet [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) : Set E :=
  {v | ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ 1}

/-- Definitional unfolding of `polarSet`. -/
theorem polarSet_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) :
    polarSet C = {v | ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ 1} := rfl

/-- Membership characterization for `polarSet`. -/
@[grind =]
theorem mem_polarSet_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {v : E} :
    v ∈ polarSet C ↔ ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ 1 := Iff.rfl

/-- `polarSet C` is always closed. -/
theorem isClosed_polarSet [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) :
    IsClosed (polarSet C) := by
  rw [show polarSet C = ⋂ x ∈ C, {v : E | ⟪v, x⟫_ℝ ≤ 1} by ext v; simp [mem_polarSet_iff]]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- `polarSet C` is always convex. -/
theorem convex_polarSet [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) :
    Convex ℝ (polarSet C) := by
  intro u hu v hv a b ha hb hab x hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪u, x⟫_ℝ + b * ⟪v, x⟫_ℝ
      ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hu x hx) ha)
        (mul_le_mul_of_nonneg_left (hv x hx) hb)
    _ = 1 := by linarith

/-- Polarity reverses inclusions. -/
theorem polarSet_antitone [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C D : Set E} (hCD : C ⊆ D) : polarSet D ⊆ polarSet C :=
  fun _ hv _ hx ↦ hv _ (hCD hx)

/-- On any cone `K`, the polar set `polarSet K` coincides with `Optimization.polarCone K`. -/
theorem polarSet_eq_polarCone_of_isCone [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : IsCone K) : polarSet K = Optimization.polarCone K := by
  ext v
  simp only [mem_polarSet_iff, Optimization.mem_polarCone_iff]
  refine ⟨fun hv w hw ↦ ?_, fun hv w hw ↦ (hv w hw).trans zero_le_one⟩
  by_contra hpos
  push Not at hpos
  have ht : 0 ≤ 2 / ⟪v, w⟫_ℝ := div_nonneg zero_le_two hpos.le
  have hle := hv ((2 / ⟪v, w⟫_ℝ) • w) (hK.2 w hw _ ht)
  rw [real_inner_smul_right, div_mul_cancel₀ _ hpos.ne'] at hle
  linarith

/-- For a bounded set `C`, `polarSet (horizonCone C) = Set.univ`. -/
theorem polarSet_horizonCone_eq_univ_of_isBounded [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : Bornology.IsBounded C) : polarSet (horizonCone C) = Set.univ := by
  ext v
  simp only [mem_polarSet_iff, mem_univ, iff_true]
  intro w hw
  have hw0 := horizonCone_subset_singleton_zero_of_isBounded hC hw
  simp [mem_singleton_iff.1 hw0]

/-- The barrier cone `bar C = {v | ∃ M : ℝ, ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ M}` of `C : Set E`. -/
@[expose]
def barrierCone [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) : Set E :=
  {v | ∃ M : ℝ, ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ M}

/-- Definitional unfolding of `barrierCone`. -/
theorem barrierCone_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) :
    barrierCone C = {v | ∃ M : ℝ, ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ M} := rfl

/-- Membership characterization for `barrierCone`. -/
@[grind =]
theorem mem_barrierCone_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {v : E} :
    v ∈ barrierCone C ↔ ∃ M : ℝ, ∀ x ∈ C, ⟪v, x⟫_ℝ ≤ M := Iff.rfl

/-- `barrierCone C` is always a cone. -/
theorem isCone_barrierCone [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) :
    IsCone (barrierCone C) := by
  refine ⟨⟨0, fun _ _ ↦ by simp⟩, fun v ⟨M, hM⟩ t ht ↦ ⟨t * max M 0, fun x hx ↦ ?_⟩⟩
  rw [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) ht

/-- `barrierCone C` is convex. -/
theorem convex_barrierCone [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) :
    Convex ℝ (barrierCone C) := by
  rintro u ⟨M₁, hM₁⟩ v ⟨M₂, hM₂⟩ a b ha hb _
  refine ⟨a * M₁ + b * M₂, fun x hx ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM₁ x hx) ha)
    (mul_le_mul_of_nonneg_left (hM₂ x hx) hb)

/-- Extended-real support function `δ^*_C(v) = ⨆ x ∈ C, (⟪v, x⟫_ℝ : EReal)`. -/
@[expose]
noncomputable def supportFunEReal [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (v : E) : EReal :=
  ⨆ x ∈ C, (⟪v, x⟫_ℝ : EReal)

/-- Definitional unfolding of `supportFunEReal`. -/
theorem supportFunEReal_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (v : E) :
    supportFunEReal C v = ⨆ x ∈ C, (⟪v, x⟫_ℝ : EReal) := rfl

/-- Convex indicator function `δ_C : E → EReal`, equal to `0` on `C` and `⊤` off `C`. -/
@[expose]
noncomputable def indicatorEReal (C : Set E) (x : E) : EReal :=
  Optimization.erealIndicator C x

/-- Definitional unfolding of `indicatorEReal`. -/
theorem indicatorEReal_def (C : Set E) (x : E) :
    indicatorEReal C x = Optimization.erealIndicator C x := rfl

/-! ### Pointedness, Projections, and Horizon/Barrier Cone Identities -/

section PointednessAndProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of interior points of `polarSet K` for a cone `K`:
`z ∈ interior (polarSet K)` iff there exists `ε > 0` such that `⟪z, w⟫_ℝ ≤ -ε * ‖w‖` for all
`w ∈ K`. -/
theorem mem_interior_polarSet_iff_exists_pos {K : Set H} (hK : IsCone K) {z : H} :
    z ∈ interior (polarSet K) ↔ ∃ ε > (0 : ℝ), ∀ w ∈ K, ⟪z, w⟫_ℝ ≤ -ε * ‖w‖ := by
  rw [polarSet_eq_polarCone_of_isCone hK, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      let u : H := ((ε / 2) / ‖w‖) • w
      have hu_norm : ‖u‖ = ε / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hε).le hw_pos.le),
          div_mul_cancel₀ _ hw_pos.ne']
      have hzu : z + u ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu_norm]
        exact half_lt_self hε
      have hpol := Optimization.mem_polarCone_iff.1 (hball hzu) w hw
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpol
      have hterm : ((ε / 2) / ‖w‖) * ‖w‖ ^ 2 = (ε / 2) * ‖w‖ := by
        field_simp [hw_pos.ne']
      linarith
  · rintro ⟨ε, hε, hineq⟩
    refine ⟨ε, hε, fun y hy w hw ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hsplit : ⟪y, w⟫_ℝ = ⟪z, w⟫_ℝ + ⟪y - z, w⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hcs : ⟪y - z, w⟫_ℝ ≤ ε * ‖w‖ :=
      (real_inner_le_norm (y - z) w).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg w))
    linarith [hineq w hw]

/-- For a closed convex cone `K` in a finite-dimensional real inner product space `H`,
pointedness is equivalent to `interior (polarSet K)` being nonempty. -/
theorem isPointedCone_iff_nonempty_interior_polarSet [FiniteDimensional ℝ H]
    {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K) (hcone : IsCone K) :
    IsPointedCone K ↔ (interior (polarSet K)).Nonempty := by
  classical
  rw [isPointedCone_iff_inter_neg_eq_singleton_zero hconv hcone]
  constructor
  · intro hinter
    let S₁ : Set H := K ∩ Metric.sphere (0 : H) 1
    by_cases hS₁ : S₁.Nonempty
    · have hS₁_cpt : IsCompact S₁ := (isCompact_sphere 0 1).inter_left hclosed
      have hC₁_cpt : IsCompact (convexHull ℝ S₁) := hS₁_cpt.convexHull
      have h0_not : (0 : H) ∉ convexHull ℝ S₁ := by
        intro h0
        obtain ⟨ι, _, w, y, hw_nn, hw_sum, hyS, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h0
        have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
          by_contra hall
          push Not at hall
          have hzero : ∑ i : ι, w i = 0 :=
            Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hw_nn i)
          linarith
        obtain ⟨i₀, hi₀⟩ := hex_pos
        have hw₀_mem : w i₀ • y i₀ ∈ K := hcone.2 (y i₀) (hyS i₀).1 (w i₀) (hw_nn i₀)
        have hrest_mem : ∑ i ∈ Finset.univ.erase i₀, w i • y i ∈ K :=
          sum_mem_of_convex_isCone hconv hcone _ fun i _ ↦
            hcone.2 (y i) (hyS i).1 (w i) (hw_nn i)
        have hsplit : w i₀ • y i₀ + ∑ i ∈ Finset.univ.erase i₀, w i • y i = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun i ↦ w i • y i) (Finset.mem_univ i₀)]
          exact hsum
        have hneg_mem : -(w i₀ • y i₀) ∈ K := by
          rw [← eq_neg_of_add_eq_zero_right hsplit]
          exact hrest_mem
        have hmem_inter : w i₀ • y i₀ ∈ K ∩ (-K) := ⟨hw₀_mem, by simpa using hneg_mem⟩
        rw [hinter, mem_singleton_iff, smul_eq_zero] at hmem_inter
        rcases hmem_inter with hwi | hyi
        · linarith
        · have hnorm := (hyS i₀).2
          rw [Metric.mem_sphere, dist_zero_right, hyi, norm_zero] at hnorm
          norm_num at hnorm
      obtain ⟨f, u, hf0, hfu⟩ :=
        geometric_hahn_banach_point_closed (convex_convexHull ℝ S₁) hC₁_cpt.isClosed h0_not
      rw [map_zero] at hf0
      let z : H := -((InnerProductSpace.toDual ℝ H).symm f)
      refine ⟨z, (mem_interior_polarSet_iff_exists_pos hcone).2
        ⟨u / 2, half_pos hf0, fun w hw ↦ ?_⟩⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have hw_sph : ‖w‖⁻¹ • w ∈ S₁ := by
          refine ⟨hcone.2 w hw ‖w‖⁻¹ (inv_nonneg.2 hw_pos.le), ?_⟩
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
        have hf_gt : u < f (‖w‖⁻¹ • w) := hfu _ (subset_convexHull ℝ S₁ hw_sph)
        have hz_apply : ⟪z, ‖w‖⁻¹ • w⟫_ℝ = -f (‖w‖⁻¹ • w) := by
          simp [z, InnerProductSpace.toDual_symm_apply]
        rw [real_inner_smul_right] at hz_apply
        have h1 : ‖w‖⁻¹ * ⟪z, w⟫_ℝ ≤ -(u / 2) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hw_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul] at h2
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS₁
      have hK0 : K = {0} := by
        ext w
        refine ⟨fun hw ↦ ?_, ?_⟩
        · by_contra hw0
          have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
          have hw_sph : ‖w‖⁻¹ • w ∈ S₁ := by
            refine ⟨hcone.2 w hw ‖w‖⁻¹ (inv_nonneg.2 hw_pos.le), ?_⟩
            rw [Metric.mem_sphere, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
          rw [hS₁] at hw_sph
          exact hw_sph
        · rintro rfl; exact hcone.1
      refine ⟨0, (mem_interior_polarSet_iff_exists_pos hcone).2
        ⟨1, zero_lt_one, fun w hw ↦ ?_⟩⟩
      rw [hK0, mem_singleton_iff] at hw
      simp [hw]
  · rintro ⟨z, hz⟩
    obtain ⟨ε, hε, hineq⟩ := (mem_interior_polarSet_iff_exists_pos hcone).1 hz
    ext w
    simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff]
    refine ⟨fun ⟨hwK, hnegK⟩ ↦ ?_, fun h0 ↦ by subst h0; exact ⟨hcone.1, by simpa using hcone.1⟩⟩
    have h1 := hineq w hwK
    have h2 := hineq (-w) hnegK
    rw [inner_neg_right, norm_neg] at h2
    have hnorm0 : ‖w‖ ≤ 0 := by nlinarith
    exact norm_le_zero_iff.1 hnorm0

/-- **Pointedness and Projections** (`lem:dist bd and pointed hzn`): if `C` is a nonempty closed
convex subset of a finite-dimensional real inner product space `H` with
`IsPointedCone (horizonCone C)`, `z ∉ C`, `p ∈ C` is the metric projection of `z` onto `C`, and
`z - p ∈ interior (polarSet (horizonCone C))`, then for every `β ∈ (0, 1)` there exists `δ > 0`
such that `β * ‖z - u‖ ^ 2 < ⟪z - v, z - u⟫_ℝ` whenever `u, v ∈ C` satisfy
`‖z - u‖ ≤ Metric.infDist z C + δ`. -/
theorem inner_sub_gt_mul_norm_sq_of_sub_proj_mem_interior_polar [FiniteDimensional ℝ H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (_hconv : Convex ℝ C)
    (_hpointed : IsPointedCone (horizonCone C))
    {z p : H} (hzC : z ∉ C) (hpC : p ∈ C) (hp_proj : ∀ y ∈ C, ⟪z - p, y - p⟫_ℝ ≤ 0)
    (hint : z - p ∈ interior (polarSet (horizonCone C)))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ δ > (0 : ℝ), ∀ u ∈ C, ∀ v ∈ C,
      ‖z - u‖ ≤ Metric.infDist z C + δ → β * ‖z - u‖ ^ 2 < ⟪z - v, z - u⟫_ℝ := by
  have hdist_eq : Metric.infDist z C = ‖z - p‖ := by
    refine le_antisymm (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpC) ?_
    rw [Metric.le_infDist hne]
    intro y hy
    rw [dist_eq_norm]
    have hpy : ⟪z - p, y - p⟫_ℝ ≤ 0 := hp_proj y hy
    have hsq : ‖z - p‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
      have hdecomp : z - y = (z - p) - (y - p) := by abel
      have hnorm_sub : ‖(z - p) - (y - p)‖ ^ 2 =
          ‖z - p‖ ^ 2 - 2 * ⟪z - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 :=
        norm_sub_sq_real (z - p) (y - p)
      rw [hdecomp, hnorm_sub]
      have hnn : 0 ≤ ‖y - p‖ ^ 2 := sq_nonneg _
      nlinarith
    nlinarith [norm_nonneg (z - p), norm_nonneg (z - y)]
  have hdist_pos : 0 < Metric.infDist z C := by
    rw [hdist_eq, norm_pos_iff, sub_ne_zero]
    rintro rfl
    exact hzC hpC
  by_contra hfalse
  push Not at hfalse
  have hfalse' : ∀ δ > (0 : ℝ), ∃ u, u ∈ C ∧ ∃ v, v ∈ C ∧
      ‖z - u‖ ≤ Metric.infDist z C + δ ∧ ⟪z - v, z - u⟫_ℝ ≤ β * ‖z - u‖ ^ 2 := by
    intro δ hδ
    obtain ⟨u, hu, v, hv, h1, h2⟩ := hfalse δ hδ
    exact ⟨u, hu, v, hv, h1, h2⟩
  choose u huC v hvC hu_bd hinner_le using
    fun k : ℕ ↦ hfalse' ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
  have hu_bdd : Bornology.IsBounded (range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖z‖ + Metric.infDist z C + 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ‖u k‖ = ‖z - (z - u k)‖ := by abel_nf
      _ ≤ ‖z‖ + ‖z - u k‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + (Metric.infDist z C + 1) := by linarith [hu_bd k]
      _ = ‖z‖ + Metric.infDist z C + 1 := by ring
  obtain ⟨ubar, _, φ, hφ, hu_lim⟩ :=
    (hu_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
  have hubarC : ubar ∈ C :=
    hclosed.mem_of_tendsto hu_lim (Eventually.of_forall fun k ↦ huC (φ k))
  have hubar_norm : ‖z - ubar‖ = Metric.infDist z C := by
    refine le_antisymm ?_ (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hubarC)
    have hlim_norm : Tendsto (fun k ↦ ‖z - u (φ k)‖) atTop (𝓝 ‖z - ubar‖) :=
      (tendsto_const_nhds.sub hu_lim).norm
    have hlim_rhs : Tendsto (fun k ↦ Metric.infDist z C + (1 : ℝ) / ((φ k : ℝ) + 1))
        atTop (𝓝 (Metric.infDist z C)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto' hlim_norm hlim_rhs fun k ↦ hu_bd (φ k)
  have hubar_eq_p : ubar = p := by
    have h1 : ⟪z - p, ubar - p⟫_ℝ ≤ 0 := hp_proj ubar hubarC
    have hdecomp : z - ubar = (z - p) - (ubar - p) := by abel
    have hsq : ‖z - ubar‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, ubar - p⟫_ℝ + ‖ubar - p‖ ^ 2 := by
      rw [hdecomp, norm_sub_sq_real]
    rw [hubar_norm, hdist_eq] at hsq
    have hup0 : ‖ubar - p‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hup0 (sq_nonneg _))))
  rw [hubar_eq_p] at hu_lim
  by_cases hv_bdd : Bornology.IsBounded (range (fun k ↦ v (φ k)))
  · obtain ⟨vbar, _, ψ, hψ, hv_lim⟩ :=
      (hv_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k))
    have hvbarC : vbar ∈ C :=
      hclosed.mem_of_tendsto hv_lim (Eventually.of_forall fun k ↦ hvC (φ (ψ k)))
    have hlim_lhs : Tendsto (fun k ↦ ⟪z - v (φ (ψ k)), z - u (φ (ψ k))⟫_ℝ)
        atTop (𝓝 ⟪z - vbar, z - p⟫_ℝ) :=
      (tendsto_const_nhds.sub hv_lim).inner
        (tendsto_const_nhds.sub (hu_lim.comp hψ.tendsto_atTop))
    have hlim_rhs : Tendsto (fun k ↦ β * ‖z - u (φ (ψ k))‖ ^ 2)
        atTop (𝓝 (β * ‖z - p‖ ^ 2)) :=
      tendsto_const_nhds.mul
        (((tendsto_const_nhds.sub (hu_lim.comp hψ.tendsto_atTop)).norm).pow 2)
    have hle_lim : ⟪z - vbar, z - p⟫_ℝ ≤ β * ‖z - p‖ ^ 2 :=
      le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ hinner_le (φ (ψ k))
    have hproj_vbar : ‖z - p‖ ^ 2 ≤ ⟪z - vbar, z - p⟫_ℝ := by
      have hsplit : ⟪z - vbar, z - p⟫_ℝ = ⟪z - p, z - p⟫_ℝ - ⟪vbar - p, z - p⟫_ℝ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [hsplit, real_inner_self_eq_norm_sq, real_inner_comm (z - p) (vbar - p)]
      linarith [hp_proj vbar hvbarC]
    have hp_norm_pos : 0 < ‖z - p‖ ^ 2 := by rw [← hdist_eq]; positivity
    nlinarith
  · have hex_sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (∀ k, 0 < ‖v (φ (ψ k))‖) ∧
        Tendsto (fun k ↦ ‖v (φ (ψ k))‖) atTop atTop := by
      have hstep : ∀ N : ℕ, ∃ n > N, ((N : ℝ) + 1) < ‖v (φ n)‖ := by
        intro N
        by_contra hall
        push Not at hall
        apply hv_bdd
        rw [isBounded_iff_forall_norm_le]
        refine ⟨max ((N : ℝ) + 1) (∑ i ∈ Finset.range (N + 1), ‖v (φ i)‖), ?_⟩
        rintro _ ⟨n, rfl⟩
        by_cases hn : n ≤ N
        · exact (Finset.single_le_sum (f := fun i ↦ ‖v (φ i)‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
        · exact (hall n (Nat.lt_of_not_ge hn)).trans (le_max_left _ _)
      choose next hnext_gt hnext_norm using hstep
      let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (ψ k)
      refine ⟨ψ, hψ_mono, fun k ↦ ?_, tendsto_atTop_atTop.2 fun b ↦ ?_⟩
      · cases k with
        | zero =>
          change 0 < ‖v (φ (next 0))‖
          linarith [hnext_norm 0]
        | succ k' =>
          change 0 < ‖v (φ (next (ψ k')))‖
          exact lt_of_lt_of_le (by positivity) (hnext_norm (ψ k')).le
      · obtain ⟨M, _⟩ := exists_nat_gt b
        refine ⟨M + 1, fun k hk ↦ ?_⟩
        cases k with
        | zero => omega
        | succ k' =>
          have h1 : (Nat.cast (ψ k') : ℝ) + 1 < ‖v (φ (ψ (k' + 1)))‖ := by
            change (Nat.cast (ψ k') : ℝ) + 1 < ‖v (φ (next (ψ k')))‖
            exact hnext_norm (ψ k')
          have hk'_ge : M ≤ ψ k' := le_trans (Nat.le_of_lt_succ hk) (hψ_mono.id_le k')
          have hk'_cast : (M : ℝ) ≤ (Nat.cast (ψ k') : ℝ) := Nat.cast_le.2 hk'_ge
          linarith
    obtain ⟨ψ, hψ, hnorm_pos, hnorm_top⟩ := hex_sub
    let w : ℕ → H := fun k ↦ ‖v (φ (ψ k))‖⁻¹ • v (φ (ψ k))
    have hw_sph : ∀ k, w k ∈ Metric.sphere (0 : H) 1 := by
      intro k
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (hnorm_pos k).le), inv_mul_cancel₀ (hnorm_pos k).ne']
    obtain ⟨vbar, hvbar_sph, χ, hχ, hw_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hw_sph
    have hvbar_norm : ‖vbar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvbar_sph
    have hvbar_hzn : vbar ∈ horizonCone C := by
      rw [mem_horizonCone_iff_exists_seq]
      refine ⟨fun k ↦ v (φ (ψ (χ k))), fun k ↦ ‖v (φ (ψ (χ k)))‖⁻¹,
        fun k ↦ hvC (φ (ψ (χ k))), fun k ↦ inv_pos.2 (hnorm_pos (χ k)),
        tendsto_inv_atTop_zero.comp (hnorm_top.comp hχ.tendsto_atTop), hw_lim⟩
    have hinner_ge : 0 ≤ ⟪vbar, z - p⟫_ℝ := by
      have hlim1 : Tendsto (fun k ↦ ⟪w (χ k), z - u (φ (ψ (χ k)))⟫_ℝ)
          atTop (𝓝 ⟪vbar, z - p⟫_ℝ) :=
        hw_lim.inner
          (tendsto_const_nhds.sub ((hu_lim.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop))
      have hlim2 : Tendsto (fun k ↦ ‖v (φ (ψ (χ k)))‖⁻¹ *
          (⟪z, z - u (φ (ψ (χ k)))⟫_ℝ - β * ‖z - u (φ (ψ (χ k)))‖ ^ 2)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k ↦ ‖v (φ (ψ (χ k)))‖⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (hnorm_top.comp hχ.tendsto_atTop)
        have hfac : Tendsto (fun k ↦ ⟪z, z - u (φ (ψ (χ k)))⟫_ℝ -
            β * ‖z - u (φ (ψ (χ k)))‖ ^ 2) atTop
            (𝓝 (⟪z, z - p⟫_ℝ - β * ‖z - p‖ ^ 2)) :=
          (tendsto_const_nhds.inner
              (tendsto_const_nhds.sub
                ((hu_lim.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop))).sub
            (tendsto_const_nhds.mul
              (((tendsto_const_nhds.sub
                ((hu_lim.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop)).norm).pow 2))
        simpa using hinv.mul hfac
      refine le_of_tendsto_of_tendsto' hlim2 hlim1 fun k ↦ ?_
      set idx := φ (ψ (χ k))
      have hpos := hnorm_pos (χ k)
      have hdiv := div_le_div_of_nonneg_right (hinner_le idx) hpos.le
      have hsplit : ⟪z - v idx, z - u idx⟫_ℝ = ⟪z, z - u idx⟫_ℝ - ⟪v idx, z - u idx⟫_ℝ :=
        inner_sub_left z (v idx) (z - u idx)
      rw [hsplit, div_eq_inv_mul, div_eq_inv_mul] at hdiv
      have hw_inner : ⟪w (χ k), z - u idx⟫_ℝ = ‖v idx‖⁻¹ * ⟪v idx, z - u idx⟫_ℝ :=
        real_inner_smul_left (v idx) (z - u idx) ‖v idx‖⁻¹
      linarith
    obtain ⟨_, hε, hineq⟩ :=
      (mem_interior_polarSet_iff_exists_pos (isCone_horizonCone_of_nonempty hne)).1 hint
    have hcontra := hineq vbar hvbar_hzn
    rw [real_inner_comm, hvbar_norm, mul_one] at hcontra
    linarith

/-- Specialization of `inner_sub_gt_mul_norm_sq_of_sub_proj_mem_interior_polar` at `z = 0`: if
`0 ∉ C`, `p ∈ C` is the nearest point of `C` to `0`, and `-p ∈ interior (polarSet (horizonCone C))`,
then for every `β ∈ (0, 1)` there exists `δ > 0` such that `β * ‖u‖ ^ 2 < ⟪v, u⟫_ℝ` whenever
`u, v ∈ C` satisfy `‖u‖ ≤ Metric.infDist 0 C + δ`. -/
theorem inner_gt_mul_norm_sq_of_neg_proj_mem_interior_polar [FiniteDimensional ℝ H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (_hconv : Convex ℝ C)
    (_hpointed : IsPointedCone (horizonCone C))
    {p : H} (h0C : (0 : H) ∉ C) (hpC : p ∈ C) (hp_proj : ∀ y ∈ C, ⟪-p, y - p⟫_ℝ ≤ 0)
    (hint : -p ∈ interior (polarSet (horizonCone C)))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ δ > (0 : ℝ), ∀ u ∈ C, ∀ v ∈ C,
      ‖u‖ ≤ Metric.infDist 0 C + δ → β * ‖u‖ ^ 2 < ⟪v, u⟫_ℝ := by
  have hp_proj' : ∀ y ∈ C, ⟪(0 : H) - p, y - p⟫_ℝ ≤ 0 := by simpa using hp_proj
  have hint' : (0 : H) - p ∈ interior (polarSet (horizonCone C)) := by simpa using hint
  obtain ⟨δ, hδ, hmain⟩ := inner_sub_gt_mul_norm_sq_of_sub_proj_mem_interior_polar
    hne hclosed _hconv _hpointed h0C hpC hp_proj' hint' hβ₀ hβ₁
  refine ⟨δ, hδ, fun u hu v hv hubd ↦ ?_⟩
  have h1 := hmain u hu v hv (by simpa using hubd)
  simpa using h1

/-- Every normal vector to `C` at any point `x ∈ C` belongs to `barrierCone C`. -/
theorem normalUnion_subset_barrierCone (C : Set H) :
    (⋃ x ∈ C, Optimization.normalCone C x) ⊆ barrierCone C := by
  intro v hv
  rw [mem_iUnion₂] at hv
  rcases hv with ⟨x, _, _, hnorm⟩
  refine ⟨⟪v, x⟫_ℝ, fun y hy ↦ ?_⟩
  have h := hnorm y hy
  rw [inner_sub_right] at h
  linarith

/-- For a nonempty closed convex set `C`, the closure of `⋃ x ∈ C, normalCone C x` equals the
closure of `barrierCone C`. -/
theorem closure_normalUnion_eq_closure_barrierCone [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    closure (⋃ x ∈ C, Optimization.normalCone C x) = closure (barrierCone C) := by
  refine Subset.antisymm (closure_mono (normalUnion_subset_barrierCone C)) ?_
  refine closure_minimal (fun v hv ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_) isClosed_closure
  obtain ⟨M, hM⟩ := hv
  obtain ⟨x₀, hx₀⟩ := id hne
  let K : ℝ := |⟪v, x₀⟫_ℝ| + |M| + (1 / 2) * ‖x₀‖ ^ 2 + 1
  let δ : ℝ := min 1 (ε ^ 2 / (2 * K))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨x₁, hx₁C, hx₁_inf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv (δ⁻¹ • v)
  have hx₁_proj : ∀ y ∈ C, ⟪δ⁻¹ • v - x₁, y - x₁⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hx₁C).1 hx₁_inf
  have hnorm_mem : v - δ • x₁ ∈ ⋃ x ∈ C, Optimization.normalCone C x := by
    refine mem_iUnion₂.2 ⟨x₁, hx₁C, hx₁C, fun y hy ↦ ?_⟩
    have h1 := hx₁_proj y hy
    have h2 := mul_nonpos_of_nonneg_of_nonpos hδ_pos.le h1
    rw [← real_inner_smul_left, smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul] at h2
    exact h2
  refine ⟨v - δ • x₁, hnorm_mem, ?_⟩
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ_pos.le]
  have hx₁_le_x₀ : ‖δ⁻¹ • v - x₁‖ ^ 2 ≤ ‖δ⁻¹ • v - x₀‖ ^ 2 := by
    have hle : ‖δ⁻¹ • v - x₁‖ ≤ ‖δ⁻¹ • v - x₀‖ :=
      hx₁_inf.trans_le (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨x₀, hx₀⟩ : C))
    exact sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hquad_raw : (δ / 2) * ‖x₁‖ ^ 2 - ⟪v, x₁⟫_ℝ ≤ (δ / 2) * ‖x₀‖ ^ 2 - ⟪v, x₀⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hx₁_le_x₀ (show (0 : ℝ) ≤ δ ^ 2 / 2 by positivity)
    rw [norm_sub_sq_real (δ⁻¹ • v) x₁, norm_sub_sq_real (δ⁻¹ • v) x₀] at hmul
    ring_nf at hmul
    have h_inner (y : H) : δ ^ 2 * ⟪δ⁻¹ • v, y⟫_ℝ = δ * ⟪v, y⟫_ℝ := by
      rw [real_inner_smul_left]
      field_simp [hδ_pos.ne']
    have h_sq (y : H) : δ ^ 2 * ‖y‖ ^ 2 * (1 / 2) = δ * ((δ / 2) * ‖y‖ ^ 2) := by ring
    rw [h_inner x₁, h_inner x₀, h_sq x₁, h_sq x₀] at hmul
    nlinarith
  have hquad : (δ / 2) * ‖x₁‖ ^ 2 < K := by
    have h2 : ⟪v, x₁⟫_ℝ ≤ M := hM x₁ hx₁C
    have h3 : -⟪v, x₀⟫_ℝ ≤ |⟪v, x₀⟫_ℝ| := neg_le_abs _
    have h4 : M ≤ |M| := le_abs_self _
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have h5 : (δ / 2) * ‖x₀‖ ^ 2 ≤ (1 / 2) * ‖x₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x₀‖)
    dsimp [K]
    linarith
  have hsq_lt : (δ * ‖x₁‖) ^ 2 < ε ^ 2 := by
    have hδ_le : δ ≤ (ε ^ 2 / 2) / K := by
      rw [div_div]
      exact min_le_right _ _
    have hmul1 : δ * K ≤ ε ^ 2 / 2 := (le_div_iff₀ (by positivity)).1 hδ_le
    calc (δ * ‖x₁‖) ^ 2 = 2 * δ * ((δ / 2) * ‖x₁‖ ^ 2) := by ring
      _ < 2 * δ * K := mul_lt_mul_of_pos_left hquad (by positivity)
      _ ≤ 2 * (ε ^ 2 / 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmul1 zero_le_two
      _ = ε ^ 2 := by ring
  have hlt := (sq_lt_sq.1 hsq_lt).trans_le (by rw [abs_of_nonneg hε.le])
  rwa [abs_of_nonneg (mul_nonneg hδ_pos.le (norm_nonneg x₁))] at hlt

/-- **Horizon Cone as Polar of Barrier Cone** (`lem:nbh cones`): for a nonempty closed convex set
`C` in a Hilbert space, `horizonCone C = polarSet (barrierCone C)`. -/
theorem horizonCone_eq_polarSet_barrierCone [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    horizonCone C = polarSet (barrierCone C) := by
  rw [horizonCone_eq_recessionCone hconv hclosed hne,
    polarSet_eq_polarCone_of_isCone (isCone_barrierCone C)]
  ext w
  simp only [SetLike.mem_coe, Set.mem_recessionCone, Optimization.mem_polarCone_iff,
    mem_barrierCone_iff]
  constructor
  · intro hw v ⟨M, hM⟩
    obtain ⟨x₀, hx₀⟩ := hne
    by_contra hpos
    push Not at hpos
    rw [real_inner_comm] at hpos
    let t : ℝ := (|M - ⟪v, x₀⟫_ℝ| + 1) / ⟪v, w⟫_ℝ
    have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
    have hle := hM (x₀ + t • w) (hw x₀ hx₀ t ht)
    rw [inner_add_right, real_inner_smul_right] at hle
    have hcancel : t * ⟪v, w⟫_ℝ = |M - ⟪v, x₀⟫_ℝ| + 1 :=
      div_mul_cancel₀ _ hpos.ne'
    linarith [le_abs_self (M - ⟪v, x₀⟫_ℝ)]
  · intro hpol x hx t ht
    by_contra hnot
    obtain ⟨f, α, hfx, hfc⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
    let v : H := -((InnerProductSpace.toDual ℝ H).symm f)
    have hv_apply (y : H) : ⟪v, y⟫_ℝ = -f y := by
      simp [v, InnerProductSpace.toDual_symm_apply]
    have hv_bar : ∃ M : ℝ, ∀ y ∈ C, ⟪v, y⟫_ℝ ≤ M := by
      refine ⟨-α, fun y hy ↦ ?_⟩
      rw [hv_apply]
      exact neg_le_neg (hfc y hy).le
    have hw_le := hpol v hv_bar
    rw [real_inner_comm] at hw_le
    have h1 : ⟪v, x + t • w⟫_ℝ > -α := by
      rw [hv_apply]
      exact neg_lt_neg hfx
    have h2 : ⟪v, x⟫_ℝ < -α := by
      rw [hv_apply]
      exact neg_lt_neg (hfc x hx)
    rw [inner_add_right, real_inner_smul_right] at h1
    nlinarith

/-- **Closure of Barrier Cone as Polar of Horizon Cone** (`lem:nbh cones`): for a nonempty closed
convex set `C` in a Hilbert space, `closure (barrierCone C) = polarSet (horizonCone C)`. -/
theorem closure_barrierCone_eq_polarSet_horizonCone [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    closure (barrierCone C) = polarSet (horizonCone C) := by
  rw [horizonCone_eq_polarSet_barrierCone hne hclosed hconv]
  refine Subset.antisymm (closure_minimal (fun v hv w hw ↦ ?_) (isClosed_polarSet _))
    fun u hu ↦ ?_
  · rw [real_inner_comm]
    exact hw v hv
  · by_contra hnot
    obtain ⟨f, α, hfu, hfcl⟩ :=
      geometric_hahn_banach_point_closed (convex_barrierCone C).closure isClosed_closure hnot
    let w : H := -((InnerProductSpace.toDual ℝ H).symm f)
    have hw_apply (y : H) : ⟪w, y⟫_ℝ = -f y := by
      simp [w, InnerProductSpace.toDual_symm_apply]
    have hα_neg : α < 0 := by
      have h0 : α < f 0 := hfcl 0 (subset_closure (isCone_barrierCone C).1)
      simpa using h0
    have hw_pol : w ∈ polarSet (barrierCone C) := by
      rw [polarSet_eq_polarCone_of_isCone (isCone_barrierCone C)]
      intro v hv
      by_contra hpos
      push Not at hpos
      let t : ℝ := (-α + 1) / ⟪w, v⟫_ℝ
      have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have hmem : t • v ∈ closure (barrierCone C) :=
        subset_closure ((isCone_barrierCone C).2 v hv t ht)
      have hlt : α < f (t • v) := hfcl (t • v) hmem
      have heq : f (t • v) = -(t * ⟪w, v⟫_ℝ) := by
        have h1 := hw_apply (t • v)
        rw [real_inner_smul_right] at h1
        linarith
      rw [heq, div_mul_cancel₀ _ hpos.ne'] at hlt
      linarith
    let s : ℝ := 2 / (-α)
    have hs : 0 < s := div_pos zero_lt_two (neg_pos.2 hα_neg)
    have hsw_pol : s • w ∈ polarSet (barrierCone C) := by
      rw [polarSet_eq_polarCone_of_isCone (isCone_barrierCone C),
        Optimization.mem_polarCone_iff] at hw_pol ⊢
      intro v hv
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (hw_pol v hv)
    have hu_le := hu (s • w) hsw_pol
    rw [real_inner_smul_right] at hu_le
    have hu_gt : -α < ⟪w, u⟫_ℝ := by
      rw [hw_apply]
      exact neg_lt_neg hfu
    rw [real_inner_comm] at hu_le
    have hmul : s * (-α) = 2 := div_mul_cancel₀ 2 (neg_ne_zero.2 hα_neg.ne)
    nlinarith

/-- **Normal-Cone Union Closure** (`lem:nbh cones`): for a nonempty closed convex set `C` in a
Hilbert space, `closure (⋃ x ∈ C, Optimization.normalCone C x) = polarSet (horizonCone C)`. -/
theorem closure_normalUnion_eq_polarSet_horizonCone [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    closure (⋃ x ∈ C, Optimization.normalCone C x) = polarSet (horizonCone C) := by
  rw [closure_normalUnion_eq_closure_barrierCone hne hclosed hconv,
    closure_barrierCone_eq_polarSet_horizonCone hne hclosed hconv]

/-- For a nonempty set `C`, `barrierCone C = {v | supportFunEReal C v < ⊤}`, matching
`bar C := dom(σ_C)` in `lem:nbh cones`. -/
theorem barrierCone_eq_dom_supportFunEReal {C : Set H} (hne : C.Nonempty) :
    barrierCone C = {v : H | supportFunEReal C v < ⊤} := by
  ext v
  simp only [mem_barrierCone_iff, mem_ofPred_eq, supportFunEReal, lt_top_iff_ne_top]
  constructor
  · rintro ⟨M, hM⟩
    refine ne_top_of_le_ne_top (EReal.coe_ne_top M) ?_
    exact iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 (hM x hx)
  · intro hne_top
    have hbot : (⨆ x ∈ C, (⟪v, x⟫_ℝ : EReal)) ≠ ⊥ := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
        (le_iSup₂ (f := fun y (_ : y ∈ C) ↦ (⟪v, y⟫_ℝ : EReal)) x₀ hx₀))
    refine ⟨(⨆ x ∈ C, (⟪v, x⟫_ℝ : EReal)).toReal, fun x hx ↦ ?_⟩
    have hle : (⟪v, x⟫_ℝ : EReal) ≤ ⨆ y ∈ C, (⟪v, y⟫_ℝ : EReal) :=
      le_iSup₂ (f := fun y (_ : y ∈ C) ↦ (⟪v, y⟫_ℝ : EReal)) x hx
    exact EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal hne_top hbot])

/-- **Relative Interior of Barrier Cone in Normal-Cone Union** (`lem:nbh cones`): for a nonempty
closed convex set `C` in a finite-dimensional real inner product space,
`intrinsicInterior ℝ (barrierCone C) ⊆ ⋃ x ∈ C, Optimization.normalCone C x`. -/
theorem intrinsicInterior_barrierCone_subset_normalUnion [FiniteDimensional ℝ H] {C : Set H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    intrinsicInterior ℝ (barrierCone C) ⊆ ⋃ x ∈ C, Optimization.normalCone C x := by
  intro v hv
  obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.1 hv
  have hv_bar : (y : H) ∈ barrierCone C := intrinsicInterior_subset hv
  obtain ⟨M, hM⟩ := hv_bar
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy_int
  obtain ⟨r, hr_pos, hr_ball⟩ := hy_int
  set L : Submodule ℝ H := (affineSpan ℝ (barrierCone C)).direction
  have hbar_sub_L : ∀ w ∈ barrierCone C, w ∈ L := fun w hw ↦ by
    have h0 : (0 : H) ∈ barrierCone C := (isCone_barrierCone C).1
    simpa [L, vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hw) (subset_affineSpan ℝ _ h0)
  have hproj_mem_C : ∀ z ∈ C, (L.starProjection z : H) ∈ C := fun z hz ↦ by
    have horth : z - L.starProjection z ∈ Lᗮ := L.sub_starProjection_mem_orthogonal z
    have hneg_hor : -(z - L.starProjection z) ∈ horizonCone C := by
      rw [horizonCone_eq_polarSet_barrierCone hne hclosed hconv, mem_polarSet_iff]
      intro w hw
      have hwL : w ∈ L := hbar_sub_L w hw
      have h0 : ⟪w, z - L.starProjection z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal L _).1 horth w hwL
      rw [inner_neg_left, real_inner_comm, h0, neg_zero]
      exact zero_le_one
    rw [horizonCone_eq_recessionCone hconv hclosed hne, SetLike.mem_coe,
      Set.mem_recessionCone] at hneg_hor
    have hmem := hneg_hor z hz 1 zero_le_one
    simpa [one_smul, sub_eq_add_neg, add_assoc] using hmem
  have hproj_inner : ∀ z : H, ⟪(y : H), L.starProjection z⟫_ℝ = ⟪(y : H), z⟫_ℝ := fun z ↦ by
    have horth : z - L.starProjection z ∈ Lᗮ := L.sub_starProjection_mem_orthogonal z
    have hyL : (y : H) ∈ L := hbar_sub_L (y : H) (intrinsicInterior_subset hv)
    have h0 : ⟪(y : H), z - L.starProjection z⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal L _).1 horth (y : H) hyL
    rw [inner_sub_right] at h0
    linarith
  let S : Set ℝ := (fun z : H ↦ ⟪(y : H), z⟫_ℝ) '' C
  have hSne : S.Nonempty := hne.image _
  have hSbdd : BddAbove S := ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩
  set α : ℝ := sSup S
  have hseq : ∀ k : ℕ, ∃ z : H, z ∈ C ∧ z ∈ L ∧
      α - 1 / ((k : ℝ) + 1) < ⟪(y : H), z⟫_ℝ ∧ ⟪(y : H), z⟫_ℝ ≤ α := fun k ↦ by
    have hlt : α - 1 / ((k : ℝ) + 1) < α := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hSne hlt
    refine ⟨L.starProjection z₀, hproj_mem_C z₀ hz₀, L.starProjection_apply_mem z₀, ?_, ?_⟩
    · rw [hproj_inner]; exact hgt
    · rw [hproj_inner]; exact le_csSup hSbdd ⟨z₀, hz₀, rfl⟩
  choose z hzC hzL hz_gt hz_le using hseq
  have hzbdd : Bornology.IsBounded (range z) := by
    by_contra hunbdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : H)] at hunbdd
    push Not at hunbdd
    have hstep : ∀ (N : ℕ) (R : ℝ), ∃ n ≥ N, R < ‖z n‖ := fun N R ↦ by
      let B₀ : ℝ := (Finset.range (N + 1)).sup'
        ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ (fun i ↦ ‖z i‖)
      let M₀ : ℝ := max R B₀
      obtain ⟨_, ⟨n, rfl⟩, hnot⟩ := Set.not_subset.1 (hunbdd M₀)
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hnN : N ≤ n := by
        by_contra hlt; push Not at hlt
        have hle1 : ‖z n‖ ≤ B₀ := Finset.le_sup' (fun i ↦ ‖z i‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hlt))
        linarith [le_max_right R B₀]
      exact ⟨n, hnN, lt_of_le_of_lt (le_max_left R B₀) hnot⟩
    let φ : ℕ → ℕ := Nat.rec
      (Classical.choose (hstep 0 1))
      (fun k prev ↦ Classical.choose (hstep (prev + 1) ((k : ℝ) + 2)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hstep (φ k + 1) ((k : ℝ) + 2))).1
    have hφ_gt : ∀ k : ℕ, (k : ℝ) + 1 < ‖z (φ k)‖ := fun k ↦ by
      cases k with
      | zero =>
        simpa [φ] using (Classical.choose_spec (hstep 0 1)).2
      | succ k =>
        have h := (Classical.choose_spec (hstep (φ k + 1) ((k : ℝ) + 2))).2
        have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        exact h
    have hφ_pos : ∀ k : ℕ, 0 < ‖z (φ k)‖ := fun k ↦
      lt_trans (by positivity) (hφ_gt k)
    have hnorm_top : Tendsto (fun k ↦ ‖z (φ k)‖) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hφ_gt k).le)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let u : ℕ → H := fun k ↦ ‖z (φ k)‖⁻¹ • z (φ k)
    have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.2 (hφ_pos k).le), inv_mul_cancel₀ (hφ_pos k).ne']
    obtain ⟨ubar, hubar_sph, ψ, hψ_mono, hu_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq hu_sph
    have hubar_n : ‖ubar‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hubar_sph
    have hubar_L : ubar ∈ L := by
      have hL_closed : IsClosed (L : Set H) := Submodule.isClosed_of_finiteDimensional L
      exact hL_closed.mem_of_tendsto hu_lim (Eventually.of_forall fun k ↦
        L.smul_mem _ (hzL (φ (ψ k))))
    have hubar_hor : ubar ∈ horizonCone C := by
      rw [mem_horizonCone_iff_exists_seq]
      exact ⟨fun k ↦ z (φ (ψ k)), fun k ↦ ‖z (φ (ψ k))‖⁻¹,
        fun k ↦ hzC _, fun k ↦ inv_pos.2 (hφ_pos _),
        tendsto_inv_atTop_zero.comp (hnorm_top.comp hψ_mono.tendsto_atTop), hu_lim⟩
    have hy_ubar : ⟪(y : H), ubar⟫_ℝ = 0 := by
      have h_inner_lim : Tendsto (fun k ↦ ⟪(y : H), u (ψ k)⟫_ℝ) atTop (𝓝 ⟪(y : H), ubar⟫_ℝ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_lim
      have h_inner_zero : Tendsto (fun k ↦ ⟪(y : H), u (ψ k)⟫_ℝ) atTop (𝓝 0) := by
        have h_eq : (fun k ↦ ⟪(y : H), u (ψ k)⟫_ℝ) =
            fun k ↦ ‖z (φ (ψ k))‖⁻¹ * ⟪(y : H), z (φ (ψ k))⟫_ℝ := by
          ext k; simp [u, real_inner_smul_right]
        rw [h_eq]
        refine squeeze_zero_norm' (a := fun k ↦ ‖z (φ (ψ k))‖⁻¹ * max |α - 1| |α|)
          (Eventually.of_forall fun k ↦ ?_) ?_
        · rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (hφ_pos _).le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hφ_pos _).le)
          have h1 : α - 1 < ⟪(y : H), z (φ (ψ k))⟫_ℝ := by
            have hle1 : 1 / ((Nat.cast (φ (ψ k)) : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact le_add_of_nonneg_left (Nat.cast_nonneg _)
            linarith [hz_gt (φ (ψ k))]
          have h2 := hz_le (φ (ψ k))
          rw [Real.norm_eq_abs]
          exact abs_le.2
            ⟨by linarith [neg_abs_le (α - 1), le_max_left |α - 1| |α|],
             by linarith [le_abs_self α, le_max_right |α - 1| |α|]⟩
        · simpa using (tendsto_inv_atTop_zero.comp
            (hnorm_top.comp hψ_mono.tendsto_atTop)).mul_const (max |α - 1| |α|)
      exact tendsto_nhds_unique h_inner_lim h_inner_zero
    have hy_pert_mem_aff : (y : H) + (r / 2) • ubar ∈ affineSpan ℝ (barrierCone C) := by
      have hvadd := AffineSubspace.vadd_mem_of_mem_direction (L.smul_mem (r / 2) hubar_L) y.2
      simpa [vadd_eq_add, add_comm] using hvadd
    have hy_pert_bar : (y : H) + (r / 2) • ubar ∈ barrierCone C := by
      have hdist : dist (⟨(y : H) + (r / 2) • ubar, hy_pert_mem_aff⟩ :
          affineSpan ℝ (barrierCone C)) y < r := by
        rw [Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr_pos).le, hubar_n, mul_one]
        linarith
      exact hr_ball hdist
    have hpol : ubar ∈ polarSet (barrierCone C) := by
      rwa [← horizonCone_eq_polarSet_barrierCone hne hclosed hconv]
    rw [polarSet_eq_polarCone_of_isCone (isCone_barrierCone C),
      Optimization.mem_polarCone_iff] at hpol
    have hle0 := hpol ((y : H) + (r / 2) • ubar) hy_pert_bar
    have heq_pos : ⟪ubar, (y : H) + (r / 2) • ubar⟫_ℝ = r / 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_comm, hy_ubar,
        real_inner_self_eq_norm_sq, hubar_n]
      ring
    linarith
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).1 hzbdd
  obtain ⟨x, _, φ, hφ_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : H) R).tendsto_subseq (fun k ↦ hR (mem_range_self k))
  have hxC : x ∈ C := hclosed.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hzC (φ k))
  have hx_inner : ⟪(y : H), x⟫_ℝ = α := by
    have h_lim : Tendsto (fun k ↦ ⟪(y : H), z (φ k)⟫_ℝ) atTop (𝓝 ⟪(y : H), x⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hx_lim
    have h_inv0 : Tendsto (fun k : ℕ ↦ α - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (α - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h_nat : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have h_inv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h_nat
      simpa [one_div] using h_inv
    rw [sub_zero] at h_inv0
    exact tendsto_nhds_unique h_lim (tendsto_of_tendsto_of_tendsto_of_le_of_le h_inv0
      tendsto_const_nhds (fun k ↦ (hz_gt (φ k)).le) (fun k ↦ hz_le (φ k)))
  refine mem_iUnion₂.2 ⟨x, hxC, hxC, fun w hw ↦ ?_⟩
  rw [inner_sub_right]
  have hw_le : ⟪(y : H), w⟫_ℝ ≤ α := le_csSup hSbdd ⟨w, hw, rfl⟩
  linarith

end PointednessAndProjections

/-! ### Subdifferential Relationships -/

section SubdifferentialRelationships

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The primal Clarke horizon subdifferential `∂̄^∞ f(x) = {v | (v, 0) ∈ N̄_{epi f}(x, f(x))}`. -/
@[expose]
def innerErealClarkeHorizonSubdiff (f : H → EReal) (x : H) : Set H :=
  {g | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
    (innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ H ℝ) ∈
      closure (convexHull ℝ (VariationalAnalysis.limitingNormalCone
        (VariationalAnalysis.epigraph f) (x, (f x).toReal)))}

/-- Definitional unfolding of `innerErealClarkeHorizonSubdiff`. -/
theorem innerErealClarkeHorizonSubdiff_def (f : H → EReal) (x : H) :
    innerErealClarkeHorizonSubdiff f x =
      {g | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        (innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ H ℝ) ∈
          closure (convexHull ℝ (VariationalAnalysis.limitingNormalCone
            (VariationalAnalysis.epigraph f) (x, (f x).toReal)))} := rfl

/-- Membership characterization for `innerErealClarkeHorizonSubdiff`. -/
@[grind =]
theorem mem_innerErealClarkeHorizonSubdiff_iff {f : H → EReal} {x g : H} :
    g ∈ innerErealClarkeHorizonSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      (innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ H ℝ) ∈
        closure (convexHull ℝ (VariationalAnalysis.limitingNormalCone
          (VariationalAnalysis.epigraph f) (x, (f x).toReal))) := Iff.rfl

/-- `innerErealClarkeHorizonSubdiff f x` is norm-closed. -/
theorem isClosed_innerErealClarkeHorizonSubdiff (f : H → EReal) (x : H) :
    IsClosed (innerErealClarkeHorizonSubdiff f x) := by
  by_cases hfin : f x ≠ ⊥ ∧ f x ≠ ⊤
  · have hc : Continuous (fun g : H ↦ (innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ H ℝ)) :=
      ((ContinuousLinearMap.compL ℝ (H × ℝ) H ℝ).flip
        (ContinuousLinearMap.fst ℝ H ℝ)).continuous.comp (innerSL ℝ).continuous
    rw [show innerErealClarkeHorizonSubdiff f x =
        (fun g : H ↦ (innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ H ℝ)) ⁻¹'
          closure (convexHull ℝ (VariationalAnalysis.limitingNormalCone
            (VariationalAnalysis.epigraph f) (x, (f x).toReal))) by
      ext g; simp [mem_innerErealClarkeHorizonSubdiff_iff, hfin.1, hfin.2]]
    exact isClosed_closure.preimage hc
  · rw [show innerErealClarkeHorizonSubdiff f x = ∅ from
      eq_empty_of_forall_notMem fun _ h ↦ hfin ⟨h.1, h.2.1⟩]
    exact isClosed_empty

/-- `innerErealClarkeHorizonSubdiff f x` is convex. -/
theorem convex_innerErealClarkeHorizonSubdiff (f : H → EReal) (x : H) :
    Convex ℝ (innerErealClarkeHorizonSubdiff f x) := by
  rintro g₁ hg₁ g₂ hg₂ a b ha hb hab
  refine ⟨hg₁.1, hg₁.2.1, ?_⟩
  have hlin : (innerSL ℝ (a • g₁ + b • g₂)).comp (ContinuousLinearMap.fst ℝ H ℝ) =
      a • ((innerSL ℝ g₁).comp (ContinuousLinearMap.fst ℝ H ℝ)) +
        b • ((innerSL ℝ g₂).comp (ContinuousLinearMap.fst ℝ H ℝ)) := by
    ext <;> simp [innerSL_apply_apply]
  rw [hlin]
  exact (convex_convexHull ℝ _).closure hg₁.2.2 hg₂.2.2 ha hb hab

/-- `innerHorizonSubdiff f x` is contained in `innerErealClarkeHorizonSubdiff f x` under local
lower semicontinuity in finite dimension. -/
theorem innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x) :
    VariationalAnalysis.innerHorizonSubdiff f x ⊆ innerErealClarkeHorizonSubdiff f x := by
  intro g hg
  refine ⟨hf.ne_bot, hf.ne_top, subset_closure (subset_convexHull ℝ _ ?_)⟩
  exact (VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf).2 hg

/-- When `innerErealClarkeHorizonSubdiff f x` is nonempty, it is a closed convex cone. -/
theorem isCone_innerErealClarkeHorizonSubdiff_of_nonempty {f : H → EReal} {x : H}
    (hne : (innerErealClarkeHorizonSubdiff f x).Nonempty) :
    IsCone (innerErealClarkeHorizonSubdiff f x) := by
  obtain ⟨g₀, hg₀⟩ := hne
  have hconeN : ∀ (t : ℝ), 0 ≤ t → ∀ Φ ∈ closure (convexHull ℝ
      (VariationalAnalysis.limitingNormalCone (VariationalAnalysis.epigraph f) (x, (f x).toReal))),
      t • Φ ∈ closure (convexHull ℝ
        (VariationalAnalysis.limitingNormalCone
          (VariationalAnalysis.epigraph f) (x, (f x).toReal))) := by
    intro t ht Φ hΦ
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_smul]
      obtain ⟨Ψ, hΨ_lim⟩ := mem_closure_iff_seq_limit.1 hg₀.2.2
      have ht0 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • Ψ k) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul hΨ_lim.2
        rwa [zero_smul] at h1
      refine mem_closure_of_tendsto ht0 (Eventually.of_forall fun k ↦ ?_)
      let L : ((H × ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ((H × ℝ) →L[ℝ] ℝ) :=
        ((1 : ℝ) / ((k : ℝ) + 1)) • LinearMap.id
      have hmem : L (Ψ k) ∈ L '' convexHull ℝ _ := ⟨Ψ k, hΨ_lim.1 k, rfl⟩
      rw [L.image_convexHull] at hmem
      exact convexHull_mono (by
        rintro _ ⟨_, hN, rfl⟩
        exact VariationalAnalysis.smul_mem_limitingNormalCone (by positivity) hN) hmem
    · let L : ((H × ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ((H × ℝ) →L[ℝ] ℝ) := t • LinearMap.id
      have hcont : Continuous (fun Ξ : (H × ℝ) →L[ℝ] ℝ ↦ t • Ξ) :=
        (continuous_const : Continuous fun _ : (H × ℝ) →L[ℝ] ℝ ↦ t).smul continuous_id
      have hmem : t • Φ ∈ closure (L '' convexHull ℝ _) :=
        image_closure_subset_closure_image hcont ⟨Φ, hΦ, rfl⟩
      rw [L.image_convexHull] at hmem
      exact closure_mono (convexHull_mono (by
        rintro _ ⟨_, hN, rfl⟩
        exact VariationalAnalysis.smul_mem_limitingNormalCone ht_pos.le hN)) hmem
  refine ⟨⟨hg₀.1, hg₀.2.1, ?_⟩, fun g hg t ht ↦ ⟨hg.1, hg.2.1, ?_⟩⟩
  · have h0 := hconeN 0 le_rfl _ hg₀.2.2
    simpa using h0
  · have ht' := hconeN t ht _ hg.2.2
    convert ht' using 1
    ext <;> simp [innerSL_apply_apply]

/-- `ε`-approximate Clarke subdifferential `∂̄_ε f(x̄) = ⋃ x ∈ x̄ + ε B, ∂̄ f(x)`. -/
@[expose]
def epsClarkeSubdiff (f : H → ℝ) (ε : ℝ) (x : H) : Set H :=
  {v | ∃ y ∈ Metric.closedBall x ε,
    v ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) y}

/-- Definitional unfolding of `epsClarkeSubdiff`. -/
theorem epsClarkeSubdiff_def (f : H → ℝ) (ε : ℝ) (x : H) :
    epsClarkeSubdiff f ε x =
      {v | ∃ y ∈ Metric.closedBall x ε,
        v ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) y} := rfl

/-- Membership characterization for `epsClarkeSubdiff`. -/
@[grind =]
theorem mem_epsClarkeSubdiff_iff {f : H → ℝ} {ε : ℝ} {x v : H} :
    v ∈ epsClarkeSubdiff f ε x ↔ ∃ y ∈ Metric.closedBall x ε,
      v ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) y := Iff.rfl

/-- Regular tangent cone `T̂_S(p) = (N̄_S(p))^*` as the dual polar of the limiting normal cone. -/
@[expose]
def regularTangentCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (p : E) : Set E :=
  {v : E | ∀ Φ ∈ VariationalAnalysis.limitingNormalCone S p, Φ v ≤ 0}

/-- Definitional unfolding of `regularTangentCone`. -/
theorem regularTangentCone_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (p : E) :
    regularTangentCone S p =
      {v : E | ∀ Φ ∈ VariationalAnalysis.limitingNormalCone S p, Φ v ≤ 0} :=
  rfl

/-- Regular subderivative `d̂ f(x)(d) : EReal`, whose epigraph equals
`regularTangentCone (epigraph f) (x, (f x).toReal)`. -/
@[expose]
noncomputable def regularSubderiv (f : H → EReal) (x : H) (d : H) : EReal :=
  sInf ((fun μ : ℝ ↦ (μ : EReal)) ''
    {μ : ℝ | (d, μ) ∈ regularTangentCone (VariationalAnalysis.epigraph f) (x, (f x).toReal)})

/-- Definitional unfolding of `regularSubderiv`. -/
theorem regularSubderiv_def (f : H → EReal) (x : H) (d : H) :
    regularSubderiv f x d =
      sInf ((fun μ : ℝ ↦ (μ : EReal)) ''
        {μ : ℝ | (d, μ) ∈ regularTangentCone (VariationalAnalysis.epigraph f) (x, (f x).toReal)}) :=
  rfl

/-- **Subdifferential Relationships — nonemptiness equivalence** (`thm:basic sd` (3)):
under local lower semicontinuity in finite dimension, `∂̄ f(x)` is nonempty iff `∂ f(x)` is
nonempty. -/
theorem nonempty_innerErealClarkeSubdiff_iff_nonempty_innerLimitingSubdiff [FiniteDimensional ℝ H]
    {f : H → EReal} {x : H} (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x) :
    (VariationalAnalysis.innerErealClarkeSubdiff f x).Nonempty ↔
      (VariationalAnalysis.innerLimitingSubdiff f x).Nonempty := by
  rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hf]
  constructor
  · rintro ⟨_, hg⟩
    by_contra hlim
    rw [Set.not_nonempty_iff_eq_empty] at hlim
    simp [hlim] at hg
  · rintro ⟨g, hg⟩
    have h0 : (0 : H) ∈ VariationalAnalysis.innerHorizonSubdiff f x := by
      rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero]
      exact VariationalAnalysis.zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff
        ⟨innerSL ℝ g, VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 hg⟩
    refine ⟨g + 0, subset_closure (Set.add_mem_add (subset_convexHull ℝ _ hg)
      (subset_convexHull ℝ _ h0))⟩

/-- **Subdifferential Relationships — horizon equality** (`thm:basic sd` (3)):
when `∂̄ f(x)` is nonempty, `horizonCone (∂̄ f(x)) = ∂̄^∞ f(x)`. -/
theorem horizonCone_innerErealClarkeSubdiff_eq
    {f : H → EReal} {x : H} (hne : (VariationalAnalysis.innerErealClarkeSubdiff f x).Nonempty) :
    horizonCone (VariationalAnalysis.innerErealClarkeSubdiff f x) =
      innerErealClarkeHorizonSubdiff f x := by
  obtain ⟨g₀, hg₀⟩ := hne
  let N := VariationalAnalysis.limitingNormalCone (VariationalAnalysis.epigraph f) (x, (f x).toReal)
  have hconvN : Convex ℝ (closure (convexHull ℝ N)) := (convex_convexHull ℝ N).closure
  ext w
  constructor
  · intro hw
    rw [mem_horizonCone_iff_exists_seq] at hw
    obtain ⟨g, t, hg_mem, ht_pos, ht0, htg⟩ := hw
    refine ⟨hg₀.1, hg₀.2.1, ?_⟩
    have hseq_mem : ∀ k, t k • VariationalAnalysis.epigraphLinear (innerSL ℝ (g k)) ∈
        closure (convexHull ℝ N) := by
      intro k
      let L : ((H × ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ((H × ℝ) →L[ℝ] ℝ) := t k • LinearMap.id
      have hcont : Continuous (fun Ξ : (H × ℝ) →L[ℝ] ℝ ↦ t k • Ξ) :=
        (continuous_const : Continuous fun _ : (H × ℝ) →L[ℝ] ℝ ↦ t k).smul continuous_id
      have h1 : t k • VariationalAnalysis.epigraphLinear (innerSL ℝ (g k)) ∈
          closure (L '' convexHull ℝ N) :=
        image_closure_subset_closure_image hcont ⟨_, (hg_mem k).2.2, rfl⟩
      rw [L.image_convexHull] at h1
      exact closure_mono (convexHull_mono (by
        rintro _ ⟨_, hN, rfl⟩
        exact VariationalAnalysis.smul_mem_limitingNormalCone (ht_pos k).le hN)) h1
    have hlim : Tendsto (fun k ↦ t k • VariationalAnalysis.epigraphLinear (innerSL ℝ (g k)))
        atTop (𝓝 ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ H ℝ))) := by
      have hc1 : Continuous (fun u : H ↦ (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H ℝ)) :=
        ((ContinuousLinearMap.compL ℝ (H × ℝ) H ℝ).flip
          (ContinuousLinearMap.fst ℝ H ℝ)).continuous.comp (innerSL ℝ).continuous
      have hsub := (hc1.tendsto w).comp htg
      have h2 := hsub.sub (by
        simpa [zero_smul] using ht0.smul_const (ContinuousLinearMap.snd ℝ H ℝ))
      rw [sub_zero] at h2
      refine h2.congr fun k ↦ ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ ?_
      simp [VariationalAnalysis.epigraphLinear_apply, mul_sub]
    exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall hseq_mem)
  · intro hw
    rw [mem_horizonCone_iff_exists_seq]
    refine ⟨fun k ↦ g₀ + ((k : ℝ) + 1) • w, fun k ↦ (1 : ℝ) / ((k : ℝ) + 1),
      fun k ↦ ?_, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), ?_⟩
    · refine ⟨hg₀.1, hg₀.2.1, ?_⟩
      have heq : VariationalAnalysis.epigraphLinear (innerSL ℝ (g₀ + ((k : ℝ) + 1) • w)) =
          (1 / 2 : ℝ) • ((2 : ℝ) • VariationalAnalysis.epigraphLinear (innerSL ℝ g₀)) +
            (1 / 2 : ℝ) • ((2 * ((k : ℝ) + 1)) •
              ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ H ℝ))) := by
        ext <;>
          simp [VariationalAnalysis.epigraphLinear_apply, innerSL_apply_apply];
          ring
      have hscale (c : ℝ) (hc : 0 < c) {Φ : (H × ℝ) →L[ℝ] ℝ} (hΦ : Φ ∈ closure (convexHull ℝ N)) :
          c • Φ ∈ closure (convexHull ℝ N) := by
        let L : ((H × ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ((H × ℝ) →L[ℝ] ℝ) := c • LinearMap.id
        have hcont : Continuous (fun Ξ : (H × ℝ) →L[ℝ] ℝ ↦ c • Ξ) :=
          (continuous_const : Continuous fun _ : (H × ℝ) →L[ℝ] ℝ ↦ c).smul continuous_id
        have h1 : c • Φ ∈ closure (L '' convexHull ℝ N) :=
          image_closure_subset_closure_image hcont ⟨Φ, hΦ, rfl⟩
        rw [L.image_convexHull] at h1
        exact closure_mono (convexHull_mono (by
          rintro _ ⟨_, hN, rfl⟩
          exact VariationalAnalysis.smul_mem_limitingNormalCone hc.le hN)) h1
      rw [heq]
      exact hconvN (hscale 2 two_pos hg₀.2.2) (hscale (2 * ((k : ℝ) + 1)) (by positivity) hw.2.2)
        (by norm_num) (by norm_num) (by norm_num)
    · have hcongr : (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • (g₀ + ((k : ℝ) + 1) • w)) =
          fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 1)) • g₀ + w := by
        ext k
        rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul]
      rw [hcongr]
      simpa [zero_smul] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const g₀).add tendsto_const_nhds

end SubdifferentialRelationships

end ConesAndPolars

end Papers.arxiv_2107_04918
