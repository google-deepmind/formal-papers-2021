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

public import Papers.arxiv_2103_16401.RectifiabilityDefs

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Parabolic Lipschitz Graphs, Projections, Differentiability, and Rectifiable Decompositions

This module develops the geometric and measure-theoretic properties of parabolic Lipschitz graphs
over homogeneous planes in $\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$ (`ParabolicSpace n`),
corresponding to Section 3 and Proposition 4.11 of Pertti Mattila's *Parabolic rectifiability,
tangent planes and tangent measures* (`arXiv:2103.16401v4`).

## Main declarations

* `ParabolicSpace.dist_le_dist_graphMap`, `ParabolicSpace.dist_graphMap_le`,
  `ParabolicSpace.hausdorffMeasure_le_parabolicGraph`,
  `ParabolicSpace.hausdorffMeasure_parabolicGraph_le`,
  `ParabolicSpace.isLocallyFiniteMeasure_restrict_of_isLipschitzGraph`,
  `ParabolicSpace.IsParabolicLipschitzGraphFun.isADRegular_parabolicGraph`: bi-Lipschitz graph-map
  bounds, $\mathcal{H}^m$ comparison, local finiteness, and AD-$m$-regularity (Remark 3.2(1)).
* `ParabolicSpace.exists_isClosed_extension_of_isParabolicLipschitzGraphFun`: constant-preserving
  closed-domain extension of $L$-Lipschitz graph maps (`main.tex` line 326).
* `ParabolicSpace.ae_tendsto_quadratic_chain`,
  `ParabolicSpace.IsParabolicLipschitzGraphFun.ae_parabolicDifferentiableWithinAt`,
  `ParabolicSpace.volume_image_t_eq_zero_of_isHorizontalLipschitzGraph`,
  `ParabolicSpace.exists_null_time_set_of_isHorizontallyLGRectifiable`,
  `ParabolicSpace.isEuclideanRectifiable_of_isHorizontalLipschitzGraph`,
  `ParabolicSpace.isVerticalLipschitzGraph_inter_closedBall_of_euclideanLipschitz`: quadratic chain
  lemma, $\mathcal{H}^m$-a.e. parabolic differentiability on horizontal graphs, Remark 3.2(2)–(3),
  and Proposition 4.11.
* `ParabolicSpace.euclideanDimH_le_of_isVerticalLipschitzGraph`,
  `ParabolicSpace.euclideanHausdorff_eq_zero_of_isVerticalLipschitzGraph_succ`,
  `ParabolicSpace.exists_euclideanHausdorff_le_mul_sq_of_isVerticalPlane`,
  `ParabolicSpace.euclideanHausdorff_eq_zero_of_isVerticallyLGRectifiable`: Lemma 3.3 and vertical
  $(m, L)$-subbox scaling.
* `ParabolicSpace.hausdorffMeasure_inter_eq_zero_of_horizontal_vertical`: Corollary 3.4.
* `ParabolicSpace.isPurelyParabolicLipUnrectifiableWith_iff_forall_graph`,
  `ParabolicSpace.exists_parabolicLipRectifiableWith_decomposition`,
  `ParabolicSpace.exists_lgRectifiable_decomposition`: rectifiable / purely unrectifiable
  decompositions (`main.tex` lines 324–329).

## Source correspondence

* Section 3, Remarks 3.2 (`\label{graphrem}`, lines 251–261), Lemma 3.3 (`\label{HVlm1}`, lines
  263–271), Corollary 3.4 (`\label{HVlm}`, lines 273–279), and decompositions (lines 324–329).
* Section 4, boundary remarks and Proposition 4.11 (lines 574–580).

## Formalization notes

* Remark 3.2(2) and Proposition 4.11 hold for $1 \le m \le 2$ (for $m \ge 3$, see
  `README.md#formalization-notes`).
* In Lemma 3.3 (`\label{HVlm1}`), a vertical $m$-Lipschitz graph satisfies
  $\dim_{\mathrm{H}, E}(G) \le (m + n) / 2$ (giving $m - 1 / 2$ and $\mathcal{H}^{n+1}_E(G) = 0$ at
  $m = n + 1$), while $\mathcal{H}^m_E(F) \le C(m) L^2 \mathcal{H}^m(F)$ for $0 < L \le 1$ yields
  $\mathcal{H}^m_E(E) = 0$ on vertically LG $m$-rectifiable sets, and Corollary 3.4 holds for all
  $n, m$.
-/

public section

namespace Papers.arxiv_2103_16401

open Bornology Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 1. Bi-Lipschitz Graph Maps, Closed Extensions, Local Finiteness, and AD-Regularity -/

section GraphBiLipschitz
variable {n m : ℕ}

/-- Squared parabolic distance identity along a graph over $V \in P(n, m)$. -/
theorem IsParabolicLipschitzGraphFun.dist_graphMap_sq {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {L : ℝ} {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g)
    {x y : ParabolicSpace n} (hx : x ∈ A) (hy : y ∈ A) :
    dist (graphMap g x) (graphMap g y) ^ 2 = dist x y ^ 2 + dist (g x) (g y) ^ 2 := by
  obtain ⟨hpx, hox⟩ := hg.proj_graphMap hx
  obtain ⟨hpy, hoy⟩ := hg.proj_graphMap hy
  rw [dist_eq, homNorm_sq_eq_proj_add_orthCompl hV, map_sub, map_sub, hpx, hpy, hox, hoy, ← dist_eq,
    ← dist_eq]

/-- Lower bi-Lipschitz bound $d(x, y) \le d(x + g(x), y + g(y))$ for $x, y \in A$ (Remark
3.2(1)). -/
theorem dist_le_dist_graphMap {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {L : ℝ} {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g)
    {x y : ParabolicSpace n} (hx : x ∈ A) (hy : y ∈ A) :
    dist x y ≤ dist (graphMap g x) (graphMap g y) := by
  have h1 : dist x y ^ 2 ≤ dist (graphMap g x) (graphMap g y) ^ 2 := by
    rw [hg.dist_graphMap_sq hV hx hy]; exact le_add_of_nonneg_right (sq_nonneg _)
  simpa [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt h1

/-- Upper bi-Lipschitz bound $d(x + g(x), y + g(y)) \le \sqrt{L^2 + 1} \, d(x, y)$ for $x, y \in A$
(Remark 3.2(1)). -/
theorem dist_graphMap_le {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {L : ℝ} {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g)
    {x y : ParabolicSpace n} (hx : x ∈ A) (hy : y ∈ A) :
    dist (graphMap g x) (graphMap g y) ≤ √(L ^ 2 + 1) * dist x y := by
  have hrhs : 0 ≤ √(L ^ 2 + 1) * dist x y := by positivity
  have hlip := (isParabolicLipschitzGraphFun_iff.1 hg).2.2 x hx y hy
  have hsq : dist (g x) (g y) ^ 2 ≤ (L * dist x y) ^ 2 := pow_le_pow_left₀ dist_nonneg hlip 2
  have h1 : dist (graphMap g x) (graphMap g y) ^ 2 ≤ (√(L ^ 2 + 1) * dist x y) ^ 2 := by
    rw [hg.dist_graphMap_sq hV hx hy, mul_pow, Real.sq_sqrt (by positivity)]; linarith
  simpa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hrhs] using Real.sqrt_le_sqrt h1

/-- On $A$, `graphMap g` is $\sqrt{L^2 + 1}$-Lipschitz. -/
theorem IsParabolicLipschitzGraphFun.lipschitzOnWith_graphMap {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {L : ℝ} {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g) :
    LipschitzOnWith (Real.toNNReal √(L ^ 2 + 1)) (graphMap g) A :=
  LipschitzOnWith.of_dist_le' fun _ hx _ hy ↦ dist_graphMap_le hV hg hx hy

/-- Orthogonal projection $P_V$ maps `parabolicGraph B g` back onto $B$ for $B \subseteq A$. -/
theorem IsParabolicLipschitzGraphFun.proj_image_parabolicGraph {V : Submodule ℝ (ParabolicSpace n)}
    {L : ℝ} {A B : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) (hBA : B ⊆ A) :
    proj V '' parabolicGraph B g = B := by
  rw [parabolicGraph_def]
  ext x; exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [(hg.proj_graphMap (hBA hy)).1],
    fun hx ↦ ⟨graphMap g x, ⟨x, hx, rfl⟩, (hg.proj_graphMap (hBA hx)).1⟩⟩

/-- Lower Hausdorff measure bound $\mathcal{H}^m(B) \le \mathcal{H}^m(G_{g|_B})$ for
$B \subseteq A$ over $V \in P(n, m)$. -/
theorem hausdorffMeasure_le_parabolicGraph {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {L : ℝ} {A B : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g)
    (hBA : B ⊆ A) :
    μH[(m : ℝ)] B ≤ μH[(m : ℝ)] (parabolicGraph B g) := by
  have h1 := (lipschitzWith_proj hV).hausdorffMeasure_image_le (Nat.cast_nonneg m)
    (parabolicGraph B g)
  rwa [hg.proj_image_parabolicGraph hBA, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1

/-- Upper Hausdorff measure bound
$\mathcal{H}^m(G_{g|_B}) \le (L^2 + 1)^{m/2} \mathcal{H}^m(B)$ for $B \subseteq A$ over
$V \in P(n, m)$. -/
theorem hausdorffMeasure_parabolicGraph_le {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {L : ℝ} {A B : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g)
    (hBA : B ⊆ A) :
    μH[(m : ℝ)] (parabolicGraph B g) ≤
      ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) * μH[(m : ℝ)] B := by
  rw [parabolicGraph_def]
  refine (((hg.mono_set hBA).lipschitzOnWith_graphMap hV).hausdorffMeasure_image_le
    (Nat.cast_nonneg m)).trans ?_
  have hpos : 0 < L ^ 2 + 1 := by positivity
  have hsqrt_pos : 0 < √(L ^ 2 + 1) := Real.sqrt_pos.2 hpos
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hsqrt_pos.le,
    ENNReal.ofReal_rpow_of_pos hsqrt_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le,
    one_div_mul_eq_div]

/-- Whenever $A \subseteq V$ is closed and $g$ is $L$-Lipschitz, `parabolicGraph A g` is closed. -/
theorem isClosed_parabolicGraph_of_isClosed {V : Submodule ℝ (ParabolicSpace n)} {L : ℝ}
    {A : Set (ParabolicSpace n)} (hA : IsClosed A)
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g) :
    IsClosed (parabolicGraph A g) := by
  rw [← closure_subset_iff_isClosed]
  intro q hq
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1 hq
  have hx_eq : ∀ k, ∃ x ∈ A, u k = x + g x ∧ proj V (u k) = x := fun k ↦ by
    obtain ⟨x, hxA, hxeq⟩ := mem_parabolicGraph.1 (hu_mem k)
    have hp := (hg.proj_graphMap hxA).1; rw [graphMap_apply, hxeq] at hp
    exact ⟨x, hxA, hxeq.symm, hp⟩
  have hx_mem : ∀ k, proj V (u k) ∈ A := fun k ↦ by
    obtain ⟨x, hxA, _, hp⟩ := hx_eq k; exact hp ▸ hxA
  have hx_lim : Tendsto (fun k ↦ proj V (u k)) atTop (𝓝 (proj V q)) :=
    (proj V).continuous.continuousAt.tendsto.comp hu_lim
  have hqV : proj V q ∈ A := hA.mem_of_tendsto hx_lim (Eventually.of_forall hx_mem)
  have hg_lip : LipschitzOnWith (Real.toNNReal L) g A :=
    LipschitzOnWith.of_dist_le' fun _ hx _ hy ↦
      (isParabolicLipschitzGraphFun_iff.1 hg).2.2 _ hx _ hy
  have hg_lim : Tendsto (fun k ↦ g (proj V (u k))) atTop (𝓝 (g (proj V q))) :=
    (hg_lip.continuousOn.continuousWithinAt hqV).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall hx_mem))
  have hsum_lim : Tendsto u atTop (𝓝 (proj V q + g (proj V q))) :=
    (hx_lim.add hg_lim).congr fun k ↦ by obtain ⟨x, _, h1, h2⟩ := hx_eq k; rw [h2, ← h1]
  exact mem_parabolicGraph.2 ⟨proj V q, hqV, (tendsto_nhds_unique hu_lim hsum_lim).symm⟩

/-- Constant-preserving extension of an $L$-Lipschitz graph function $(A, g)$ ($L \ge 0$) to
$\overline{A} \subseteq V$, producing a closed parabolic graph containing `parabolicGraph A g`
(`main.tex` line 326). -/
theorem exists_isClosed_extension_of_isParabolicLipschitzGraphFun
    {V : Submodule ℝ (ParabolicSpace n)} {L : ℝ} (hL : 0 ≤ L) {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g) :
    ∃ g' : ParabolicSpace n → ParabolicSpace n,
      EqOn g' g A ∧ IsParabolicLipschitzGraphFun V L (closure A) g' ∧
        parabolicGraph A g ⊆ parabolicGraph (closure A) g' ∧
        IsClosed (parabolicGraph (closure A) g') := by
  classical
  obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  let e : A → closure A := inclusion subset_closure
  have he_ui : IsUniformInducing e := (isUniformEmbedding_set_inclusion subset_closure).1
  have he_dense : DenseRange e := (denseRange_inclusion_iff subset_closure).2 Subset.rfl
  let f : A → ParabolicSpace n := fun x ↦ g x.1
  have hf_lip : LipschitzWith (Real.toNNReal L) f :=
    LipschitzWith.of_dist_le' fun x y ↦ hgLip x.1 x.2 y.1 y.2
  let ψ : closure A → ParabolicSpace n := (he_ui.isDenseInducing he_dense).extend f
  have hψ_uc : UniformContinuous ψ :=
    uniformContinuous_uniformly_extend he_ui he_dense hf_lip.uniformContinuous
  have hψ_eq : ∀ x : A, ψ (e x) = g x.1 :=
    uniformly_extend_of_ind he_ui he_dense hf_lip.uniformContinuous
  let g' : ParabolicSpace n → ParabolicSpace n :=
    fun x ↦ if hx : x ∈ closure A then ψ ⟨x, hx⟩ else 0
  have heqOn : EqOn g' g A := fun x hx ↦ by
    have hxc : x ∈ closure A := subset_closure hx; simpa [g', hxc] using hψ_eq ⟨x, hx⟩
  have hg'_cont : ContinuousOn g' (closure A) :=
    continuousOn_iff_continuous_domRestrict.2 (hψ_uc.continuous.congr fun y ↦ by simp [g', y.2])
  have hg_lip_A : LipschitzOnWith (Real.toNNReal L) g A :=
    LipschitzOnWith.of_dist_le' fun _ hx _ hy ↦ hgLip _ hx _ hy
  have hg'_lip_A : LipschitzOnWith (Real.toNNReal L) g' A := fun x hx y hy ↦ by
    rw [heqOn hx, heqOn hy]; exact hg_lip_A hx hy
  have hg'_lip_cl : LipschitzOnWith (Real.toNNReal L) g' (closure A) :=
    hg'_lip_A.closure hg'_cont
  have hψ_orth : ∀ y : closure A, ψ y ∈ (orthCompl V : Set (ParabolicSpace n)) :=
    isClosed_property he_dense ((isClosed_submodule (orthCompl V)).preimage hψ_uc.continuous)
      fun x ↦ by change ψ (e x) ∈ orthCompl V; rw [hψ_eq x]; exact hgO x.1 x.2
  have hg'_fun : IsParabolicLipschitzGraphFun V L (closure A) g' :=
    isParabolicLipschitzGraphFun_iff.2 ⟨closure_minimal hAV (isClosed_submodule V),
      fun x hx ↦ by simpa [g', hx] using hψ_orth ⟨x, hx⟩,
      fun x hx y hy ↦ by simpa [Real.coe_toNNReal L hL] using hg'_lip_cl.dist_le_mul x hx y hy⟩
  have hsub : parabolicGraph A g ⊆ parabolicGraph (closure A) g' := by
    rw [parabolicGraph_def, parabolicGraph_def]
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, subset_closure hx, by simp [graphMap_apply, heqOn hx]⟩
  exact ⟨g', heqOn, hg'_fun, hsub, isClosed_parabolicGraph_of_isClosed isClosed_closure hg'_fun⟩

/-- Every $(m, L)$-Lipschitz graph is contained in a closed $(m, L)$-Lipschitz graph. -/
theorem exists_isClosed_superset_of_isLipschitzGraphWith {L : ℝ} {G : Set (ParabolicSpace n)}
    (hG : IsLipschitzGraphWith n m L G) :
    ∃ G' : Set (ParabolicSpace n), G ⊆ G' ∧ IsClosed G' ∧ IsLipschitzGraphWith n m L G' := by
  obtain ⟨V, hGV⟩ := isLipschitzGraphWith_iff.1 hG
  obtain ⟨hL, hV, A, g, hg, rfl⟩ := isLipschitzGraphOver_iff.1 hGV
  obtain ⟨g', _, hg', hsub, hcl⟩ :=
    exists_isClosed_extension_of_isParabolicLipschitzGraphFun hL.le hg
  exact ⟨parabolicGraph (closure A) g', hsub, hcl,
    isLipschitzGraphWith_iff.2 ⟨V, isLipschitzGraphOver_iff.2 ⟨hL, hV, closure A, g', hg', rfl⟩⟩⟩

/-- Every vertical $(m, L)$-Lipschitz graph is contained in a closed vertical $(m, L)$-Lipschitz
graph. -/
theorem exists_isClosed_superset_of_isVerticalLipschitzGraphWith {L : ℝ}
    {G : Set (ParabolicSpace n)} (hG : IsVerticalLipschitzGraphWith n m L G) :
    ∃ G' : Set (ParabolicSpace n),
      G ⊆ G' ∧ IsClosed G' ∧ IsVerticalLipschitzGraphWith n m L G' := by
  obtain ⟨hL, V, hV, A, g, hg, rfl⟩ := isVerticalLipschitzGraphWith_iff.1 hG
  obtain ⟨g', _, hg', hsub, hcl⟩ :=
    exists_isClosed_extension_of_isParabolicLipschitzGraphFun hL.le hg
  exact ⟨parabolicGraph (closure A) g', hsub, hcl,
    isVerticalLipschitzGraphWith_iff.2 ⟨hL, V, hV, closure A, g', hg', rfl⟩⟩

/-- Monotonicity of `IsLipschitzGraphWith` in the Lipschitz constant $L \le L'$. -/
theorem IsLipschitzGraphWith.mono_const {L L' : ℝ} {G : Set (ParabolicSpace n)}
    (hG : IsLipschitzGraphWith n m L G) (hLL' : L ≤ L') :
    IsLipschitzGraphWith n m L' G := by
  obtain ⟨V, hGV⟩ := isLipschitzGraphWith_iff.1 hG
  obtain ⟨hL, hV, A, g, hg, rfl⟩ := isLipschitzGraphOver_iff.1 hGV
  exact isLipschitzGraphWith_iff.2
    ⟨V, isLipschitzGraphOver_iff.2 ⟨hL.trans_le hLL', hV, A, g, hg.mono_const hLL', rfl⟩⟩

/-- Every $m$-Lipschitz graph has finite $\mathcal{H}^m$-measure on every closed ball. -/
theorem hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph
    {G : Set (ParabolicSpace n)} (hG : IsLipschitzGraph n m G) (p : ParabolicSpace n) (R : ℝ) :
    μH[(m : ℝ)] (G ∩ closedBall p R) < ⊤ := by
  obtain ⟨L, hGL⟩ := isLipschitzGraph_iff.1 hG
  obtain ⟨V, hGV⟩ := isLipschitzGraphWith_iff.1 hGL
  obtain ⟨_, hV, A, g, hg, rfl⟩ := isLipschitzGraphOver_iff.1 hGV
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : parabolicGraph A g ∩ closedBall p R ⊆
      parabolicGraph (A ∩ closedBall (proj V p) R') g := by
    rw [parabolicGraph_def, parabolicGraph_def]
    rintro _ ⟨⟨x, hxA, rfl⟩, hxp⟩
    refine ⟨x, ⟨hxA, mem_closedBall.2 ?_⟩, rfl⟩
    calc dist x (proj V p)
        = dist (proj V (graphMap g x)) (proj V p) := by rw [(hg.proj_graphMap hxA).1]
      _ ≤ 1 * dist (graphMap g x) p := (lipschitzWith_proj hV).dist_le_mul _ _
      _ ≤ R' := by linarith [mem_closedBall.1 hxp, le_max_left R 1]
  refine (measure_mono hsub).trans_lt ((hausdorffMeasure_parabolicGraph_le hV hg
    inter_subset_left).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))
  refine (measure_mono (inter_subset_inter_left _ (isParabolicLipschitzGraphFun_iff.1 hg).1)
    ).trans_lt ?_
  rw [hausdorffMeasure_inter_closedBall_eq hV (proj_mem V p) hR'_pos]
  exact ENNReal.ofReal_lt_top

/-- For any parabolic $m$-Lipschitz graph $G$, $\mathcal{H}^m \mathbin{\llcorner} G$ is locally
finite. -/
theorem isLocallyFiniteMeasure_restrict_of_isLipschitzGraph {G : Set (ParabolicSpace n)}
    (hG : IsLipschitzGraph n m G) :
    IsLocallyFiniteMeasure (μH[(m : ℝ)].restrict G) :=
  ⟨fun p ↦ ⟨closedBall p 1, closedBall_mem_nhds p one_pos, by
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    exact hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph hG p 1⟩⟩

/-- **Remark 3.2(1)** (`\label{graphrem}`, lines 253–254): if $A \subseteq V \in P(n, m)$ is
AD-$m$-regular and $g : A \to V^\perp$ is $L$-Lipschitz, then $G_g$ is AD-$m$-regular. -/
theorem IsParabolicLipschitzGraphFun.isADRegular_parabolicGraph
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) {L : ℝ}
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) (hA : IsADRegular (m : ℝ) A) :
    IsADRegular (m : ℝ) (parabolicGraph A g) := by
  obtain ⟨c, _, hc, _, hreg⟩ := isADRegular_iff.1 hA
  let K : ℝ := √(L ^ 2 + 1)
  have hK_pos : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hKm_pos : 0 < K ^ m := pow_pos hK_pos m
  let c' : ℝ := c / K ^ m
  let C' : ℝ := max (K ^ m * planeBallConst V m) (c' + 1)
  have hediam_le : ediam (parabolicGraph A g) ≤ ENNReal.ofReal K * ediam A := by
    rw [parabolicGraph_def]
    refine ediam_le fun p₁ ⟨x₁, hx₁, hx₁_eq⟩ p₂ ⟨x₂, hx₂, hx₂_eq⟩ ↦ ?_
    rw [← hx₁_eq, ← hx₂_eq]
    calc edist (graphMap g x₁) (graphMap g x₂)
        ≤ ENNReal.ofReal (K * dist x₁ x₂) :=
          (edist_dist _ _).trans_le (ENNReal.ofReal_le_ofReal (dist_graphMap_le hV hg hx₁ hx₂))
      _ = ENNReal.ofReal K * edist x₁ x₂ := by rw [ENNReal.ofReal_mul hK_pos.le, ← edist_dist]
      _ ≤ ENNReal.ofReal K * ediam A := by gcongr; exact edist_le_ediam_of_mem hx₁ hx₂
  refine isADRegular_iff.2 ⟨c', C', div_pos hc hKm_pos,
    lt_of_lt_of_le (lt_add_one c') (le_max_right _ _), fun p hp r hr hrdiam ↦ ?_⟩
  rw [parabolicGraph_def] at hp
  obtain ⟨x, hxA, rfl⟩ := hp
  have hrK_diam : ENNReal.ofReal (r / K) < ediam A := by
    by_contra! hge
    have hmul : ENNReal.ofReal K * ediam A ≤ ENNReal.ofReal r :=
      (mul_le_mul_right hge _).trans_eq
        (by rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ r hK_pos.ne'])
    exact (hrdiam.trans_le (hediam_le.trans hmul)).false
  constructor
  · have hsub_lo : parabolicGraph (A ∩ closedBall x (r / K)) g ⊆
        parabolicGraph A g ∩ closedBall (graphMap g x) r := by
      rw [parabolicGraph_def, parabolicGraph_def]
      rintro _ ⟨y, ⟨hyA, hyB⟩, rfl⟩
      exact ⟨⟨y, hyA, rfl⟩, mem_closedBall.2 ((dist_graphMap_le hV hg hyA hxA).trans
        ((mul_le_mul_of_nonneg_left (mem_closedBall.1 hyB) hK_pos.le).trans_eq
          (mul_div_cancel₀ r hK_pos.ne')))⟩
    have halg : c' * r ^ (m : ℝ) = c * (r / K) ^ (m : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow]; dsimp [c']; field_simp [hKm_pos.ne']
    rw [halg]
    exact (hreg x hxA (r / K) (div_pos hr hK_pos) hrK_diam).1.trans
      ((hausdorffMeasure_le_parabolicGraph hV hg inter_subset_left).trans (measure_mono hsub_lo))
  · have hsub_hi : parabolicGraph A g ∩ closedBall (graphMap g x) r ⊆
        parabolicGraph (A ∩ closedBall x r) g := by
      rw [parabolicGraph_def, parabolicGraph_def]
      rintro _ ⟨⟨y, hyA, rfl⟩, hyB⟩
      exact ⟨y, ⟨hyA, mem_closedBall.2
        ((dist_le_dist_graphMap hV hg hyA hxA).trans (mem_closedBall.1 hyB))⟩, rfl⟩
    have hKpow : (L ^ 2 + 1) ^ ((m : ℝ) / 2) = K ^ m := by
      have hpos : 0 < L ^ 2 + 1 := by positivity
      dsimp [K]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul hpos.le,
        one_div_mul_eq_div]
    calc μH[(m : ℝ)] (parabolicGraph A g ∩ closedBall (graphMap g x) r)
        ≤ ENNReal.ofReal (K ^ m) * μH[(m : ℝ)] (A ∩ closedBall x r) :=
          (measure_mono hsub_hi).trans (by
            simpa [hKpow] using hausdorffMeasure_parabolicGraph_le hV hg inter_subset_left)
      _ ≤ ENNReal.ofReal (K ^ m) * μH[(m : ℝ)] ((V : Set _) ∩ closedBall x r) := by
          gcongr; exact (isParabolicLipschitzGraphFun_iff.1 hg).1
      _ = ENNReal.ofReal (K ^ m * planeBallConst V m * r ^ (m : ℝ)) := by
          rw [hausdorffMeasure_inter_closedBall_eq hV
            ((isParabolicLipschitzGraphFun_iff.1 hg).1 hxA) hr, Real.rpow_natCast,
            ← ENNReal.ofReal_mul hKm_pos.le, mul_assoc]
      _ ≤ ENNReal.ofReal (C' * r ^ (m : ℝ)) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))

end GraphBiLipschitz

/-! ### 2. Quadratic Chain Lemma, Horizontal Differentiability, and Remarks 3.2(2)–(3) -/

section HorizontalGraphs

private lemma ae_imp_of_ae_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}
    {P : α → Prop} (h : ∀ᵐ x ∂μ.restrict B, P x) :
    ∀ᵐ x ∂μ, x ∈ B → P x := by
  have h0 : (μ.restrict B) {x | ¬ P x} = 0 := ae_iff.1 h
  let N : Set α := toMeasurable (μ.restrict B) {x | ¬ P x}
  have hN0 : μ (N ∩ B) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _), measure_toMeasurable, h0]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hN0
  rw [mem_ofPred_eq, not_imp] at hx
  exact ⟨subset_toMeasurable _ _ hx.2, hx.1⟩

private lemma ennreal_eq_zero_of_le_mul_pos {X : ℝ≥0∞} {K : ℝ} (hK : 0 < K)
    (h : ∀ ε : ℝ, 0 < ε → X ≤ ENNReal.ofReal (K * ε)) : X = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
  simpa [zero_add, mul_div_cancel₀ _ hK.ne'] using
    h ((δ : ℝ) / K) (div_pos (NNReal.coe_pos.2 hδ) hK)

/-- **Density-point quadratic chain lemma**: if $B \subseteq \mathbb{R}^m$ and
$|f(u) - f(v)| \le C \|u - v\|^2$ for all $u, v \in B$, then at Lebesgue almost every $u_0 \in B$,
$|f(u) - f(u_0)| / \|u - u_0\|^2 \to 0$ as $u \to u_0$ within $B \setminus \{u_0\}$. -/
theorem ae_tendsto_quadratic_chain {m : ℕ} {B : Set (EuclideanSpace ℝ (Fin m))} {C : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ u ∈ B, ∀ v ∈ B, |f u - f v| ≤ C * ‖u - v‖ ^ 2) :
    ∀ᵐ u₀ ∂volume, u₀ ∈ B →
      Tendsto (fun u ↦ |f u - f u₀| / ‖u - u₀‖ ^ 2) (𝓝[B \ {u₀}] u₀) (𝓝 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin m)) := volume
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hf' : ∀ u ∈ B, ∀ v ∈ B, |f u - f v| ≤ C' * ‖u - v‖ ^ 2 := fun u hu v hv ↦
    (hf u hu v hv).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  have hae_N : ∀ N : ℕ, ∀ᵐ u₀ ∂μ.restrict B,
      ∀ {ι : Type} {l : Filter ι} (w : ι → EuclideanSpace ℝ (Fin m)) (δ : ι → ℝ),
        Tendsto δ l (𝓝[>] 0) → (∀ᶠ j in l, u₀ ∈ closedBall (w j) ((4 * ((N : ℝ) + 1)) * δ j)) →
        Tendsto (fun j ↦ μ (B ∩ closedBall (w j) (δ j)) / μ (closedBall (w j) (δ j)))
          l (𝓝 1) := fun N ↦
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := μ) B (4 * ((N : ℝ) + 1))
  filter_upwards [ae_imp_of_ae_restrict (ae_all_iff.2 hae_N)] with u₀ hu₀ hu₀B
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 * C' / ε)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hbound_ε : 4 * C' / (M : ℝ) < ε := by
    have hlt : 4 * C' / ε < (M : ℝ) := hN_gt.trans (by dsimp [M]; push_cast; linarith)
    exact (div_lt_iff₀ hM_pos).2 (((div_lt_iff₀ hε).1 hlt).trans_eq (mul_comm _ _))
  let l : Filter (EuclideanSpace ℝ (Fin m)) := 𝓝[B \ {u₀}] u₀
  let δ : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ ‖u - u₀‖ / (4 * (M : ℝ))
  have hδ_lim : Tendsto δ l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(by simp [δ] : δ u₀ = 0) ▸
      (((continuous_id.sub continuous_const).norm.div_const
        (4 * (M : ℝ))).continuousWithinAt.tendsto),
      by filter_upwards [self_mem_nhdsWithin] with u hu
         exact div_pos (norm_sub_pos_iff.2 hu.2) (by positivity)⟩
  let w : Fin (M + 1) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun k u ↦ u₀ + ((k.1 : ℝ) / (M : ℝ)) • (u - u₀)
  have hk_ev : ∀ k : Fin (M + 1), ∀ᶠ u in l, (B ∩ closedBall (w k u) (δ u)).Nonempty := fun k ↦ by
    have hu₀_mem : ∀ᶠ u in l, u₀ ∈ closedBall (w k u) ((4 * ((N : ℝ) + 1)) * δ u) := by
      filter_upwards [self_mem_nhdsWithin] with u _
      rw [mem_closedBall, dist_eq_norm, show u₀ - w k u = -(((k.1 : ℝ) / (M : ℝ)) • (u - u₀)) by
        dsimp [w]; abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hk_le : (k.1 : ℝ) / (M : ℝ) ≤ 1 :=
        (div_le_one hM_pos).2 (by exact_mod_cast Nat.le_of_lt_succ k.2)
      exact (mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)).trans_eq
        (by dsimp [δ, M]; push_cast; field_simp [hM_pos.ne'])
    filter_upwards [(hu₀ hu₀B N (w k) δ hδ_lim hu₀_mem).eventually
      (Ioi_mem_nhds (zero_lt_one' ℝ≥0∞))] with u hu_pos
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.1 hemp, measure_empty, ENNReal.zero_div] at hu_pos
    exact lt_irrefl 0 hu_pos
  filter_upwards [self_mem_nhdsWithin, (Finset.univ : Finset (Fin (M + 1))).eventually_all.2
    fun k _ ↦ hk_ev k] with u hu hne
  classical
  let z : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
    if k = 0 then u₀
    else if k = M then u
    else if hk : k < M then (hne ⟨k, by omega⟩ (Finset.mem_univ _)).some
    else u₀
  have hz_mem : ∀ k ≤ M, z k ∈ B ∧
      ‖z k - (u₀ + ((k : ℝ) / (M : ℝ)) • (u - u₀))‖ ≤ δ u := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [z, ↓reduceIte, CharP.cast_eq_zero, zero_div, zero_smul, add_zero, sub_self,
        norm_zero]
      exact ⟨hu₀B, by dsimp [δ]; positivity⟩
    · by_cases hkM : k = M
      · subst hkM
        simp only [z, hk0, ↓reduceIte, div_self hM_pos.ne', one_smul, add_sub_cancel, sub_self,
          norm_zero]
        exact ⟨hu.1, by dsimp [δ]; positivity⟩
      · have hlt : k < M := by omega
        have hspec := (hne ⟨k, by omega⟩ (Finset.mem_univ _)).some_mem
        simp only [z, hk0, hkM, hlt, ↓reduceIte, ↓reduceDIte]
        exact ⟨hspec.1, mem_closedBall.1 hspec.2⟩
  have hstep : ∀ k < M, |f (z (k + 1)) - f (z k)| ≤
      C' * (4 / (M : ℝ) ^ 2) * ‖u - u₀‖ ^ 2 := fun k hk ↦ by
    obtain ⟨hz1_B, hz1_d⟩ := hz_mem (k + 1) (by omega)
    obtain ⟨hz0_B, hz0_d⟩ := hz_mem k (by omega)
    let m1 := u₀ + (((k + 1 : ℕ) : ℝ) / (M : ℝ)) • (u - u₀)
    let m0 := u₀ + ((k : ℝ) / (M : ℝ)) • (u - u₀)
    have hm_diff : ‖m1 - m0‖ = (1 / (M : ℝ)) * ‖u - u₀‖ := by
      have heq : m1 - m0 = (1 / (M : ℝ)) • (u - u₀) := by
        dsimp [m1, m0]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm_step : ‖z (k + 1) - z k‖ ≤ (2 / (M : ℝ)) * ‖u - u₀‖ := by
      calc ‖z (k + 1) - z k‖
          = ‖(z (k + 1) - m1) + (m1 - m0) + (m0 - z k)‖ := by congr 1; abel
        _ ≤ ‖z (k + 1) - m1‖ + ‖m1 - m0‖ + ‖z k - m0‖ := by
            have htri1 : ‖(z (k + 1) - m1) + (m1 - m0) + (m0 - z k)‖ ≤
                ‖(z (k + 1) - m1) + (m1 - m0)‖ + ‖m0 - z k‖ := norm_add_le _ _
            have htri2 : ‖(z (k + 1) - m1) + (m1 - m0)‖ ≤
                ‖z (k + 1) - m1‖ + ‖m1 - m0‖ := norm_add_le _ _
            rw [norm_sub_rev m0 (z k)] at htri1
            linarith
        _ ≤ δ u + (1 / (M : ℝ)) * ‖u - u₀‖ + δ u := by
            have h1 : ‖z (k + 1) - m1‖ ≤ δ u := hz1_d
            have h2 : ‖z k - m0‖ ≤ δ u := hz0_d
            have h3 : ‖m1 - m0‖ = 1 / (M : ℝ) * ‖u - u₀‖ := hm_diff
            linarith
        _ = (3 / (2 * (M : ℝ))) * ‖u - u₀‖ := by dsimp [δ]; field_simp [hM_pos.ne']; ring
        _ ≤ (2 / (M : ℝ)) * ‖u - u₀‖ := mul_le_mul_of_nonneg_right
            (by rw [div_le_div_iff₀ (by positivity) hM_pos]; linarith) (norm_nonneg _)
    calc |f (z (k + 1)) - f (z k)|
        ≤ C' * ‖z (k + 1) - z k‖ ^ 2 := hf' _ hz1_B _ hz0_B
      _ ≤ C' * ((2 / (M : ℝ)) * ‖u - u₀‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_step 2) hC'_nonneg
      _ = C' * (4 / (M : ℝ) ^ 2) * ‖u - u₀‖ ^ 2 := by ring
  have htel : f u - f u₀ = ∑ k ∈ Finset.range M, (f (z (k + 1)) - f (z k)) := by
    rw [Finset.sum_range_sub (fun k ↦ f (z k)) M]
    have hM0 : M ≠ 0 := by omega
    simp [z, hM0]
  have htot : |f u - f u₀| ≤ (4 * C' / (M : ℝ)) * ‖u - u₀‖ ^ 2 := by
    rw [htel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.1 hk)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h4 : (M : ℝ) * (C' * (4 / (M : ℝ) ^ 2) * ‖u - u₀‖ ^ 2) =
        (4 * C' / (M : ℝ)) * ‖u - u₀‖ ^ 2 := by field_simp [hM_pos.ne']
    exact h4.le
  have hu_pos : 0 < ‖u - u₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hu.2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hu_pos.le)]
  exact ((div_le_iff₀ hu_pos).2 htot).trans_lt hbound_ε

private noncomputable def horizCoordEquiv {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) :
    spatialSubmodule V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((stdOrthonormalBasis ℝ (spatialSubmodule V)).reindex
    (Fintype.equivFinOfCardEq
      (by simp [finrank_spatialSubmodule_of_le_horizontal hV.2.2.1, hV.2.2.2]))).repr

private noncomputable def horizEmbed {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ParabolicSpace n :=
  (inlLM n).comp ((spatialSubmodule V).subtype.comp
    (horizCoordEquiv hV).symm.toLinearEquiv.toLinearMap)

private noncomputable def horizProj {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (q : ParabolicSpace n) :
    EuclideanSpace ℝ (Fin m) :=
  horizCoordEquiv hV ((spatialSubmodule V).orthogonalProjectionOnto q.x)

private lemma horizEmbed_mem {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (u : EuclideanSpace ℝ (Fin m)) :
    horizEmbed hV u ∈ V :=
  ((horizCoordEquiv hV).symm u).2

private lemma horizEmbed_t {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (u : EuclideanSpace ℝ (Fin m)) :
    (horizEmbed hV u).t = 0 := rfl

private lemma homNorm_horizEmbed {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (u : EuclideanSpace ℝ (Fin m)) :
    (horizEmbed hV u).homNorm = ‖u‖ := by
  rw [homNorm_def, horizEmbed_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  exact (horizCoordEquiv hV).symm.norm_map u

private lemma isometry_horizEmbed {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : Isometry (horizEmbed hV) :=
  Isometry.of_dist_eq fun u v ↦ by rw [dist_eq, ← map_sub, homNorm_horizEmbed, dist_eq_norm]

private lemma horizProj_horizEmbed {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (u : EuclideanSpace ℝ (Fin m)) :
    horizProj hV (horizEmbed hV u) = u := by
  dsimp [horizProj, horizEmbed]
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    LinearIsometryEquiv.apply_symm_apply]

private lemma horizEmbed_horizProj_of_mem {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) {q : ParabolicSpace n} (hq : q ∈ V) :
    horizEmbed hV (horizProj hV q) = q := by
  have hqt : q.t = 0 := hV.2.2.1 hq
  have hqx : q.x ∈ spatialSubmodule V := by
    rw [mem_spatialSubmodule]; convert hq; ext <;> simp [hqt]
  have horth : (spatialSubmodule V).orthogonalProjectionOnto q.x = ⟨q.x, hqx⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨q.x, hqx⟩
  dsimp [horizEmbed, horizProj]
  rw [horth, LinearIsometryEquiv.symm_apply_apply]; ext <;> simp [hqt]

private lemma continuous_horizProj {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : Continuous (horizProj hV) :=
  (horizCoordEquiv hV).continuous.comp
    ((spatialSubmodule V).orthogonalProjectionOnto.continuous.comp continuous_x)

private lemma hausdorffMeasure_horizEmbed_image_null {n m : ℕ}
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHorizontalPlane n m V)
    {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : (volume : Measure (EuclideanSpace ℝ (Fin m))) S = 0) :
    μH[(m : ℝ)] (horizEmbed hV '' S) = 0 := by
  rw [(isometry_horizEmbed hV).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  have hvol := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure m) S)
  rw [hS, smul_apply, smul_eq_mul, eq_comm, mul_eq_zero] at hvol
  exact hvol.resolve_left (EuclideanSpace.volume_ball_div_two_pow_ne_zero m)

/-- **Horizontal Lipschitz graphs are $\mathcal{H}^m$-a.e. parabolically differentiable**: if
$V \in H(n, m)$ and $(A, g)$ is an $L$-Lipschitz graph function over $V$ ($L \ge 0$), then $g$ is
parabolically differentiable within $A$ at $\mathcal{H}^m$-almost every $p \in A$. -/
theorem IsParabolicLipschitzGraphFun.ae_parabolicDifferentiableWithinAt_of_isHorizontalPlane
    {n m : ℕ} {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHorizontalPlane n m V) {L : ℝ}
    (_hL : 0 ≤ L) {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ A → ParabolicDifferentiableWithinAt V g A p := by
  obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  let ι := horizEmbed hV
  let B : Set (EuclideanSpace ℝ (Fin m)) := ι ⁻¹' A
  have hTV_orth : verticalAxis n ≤ orthCompl V := by
    simpa only [orthCompl_horizontalHyperplane] using orthCompl_anti hV.2.2.1
  have hgx_mem : ∀ p ∈ A, (g p).x ∈ spatialSubmodule (orthCompl V) := fun p hp ↦ by
    rw [mem_spatialSubmodule, show inlLM n (g p).x = g p - inrLM n (g p).t by ext <;> simp]
    exact (orthCompl V).sub_mem (hgO p hp) (hTV_orth (inrLM_mem_verticalAxis _))
  let fx : EuclideanSpace ℝ (Fin m) → spatialSubmodule (orthCompl V) :=
    fun u ↦ (spatialSubmodule (orthCompl V)).orthogonalProjectionOnto (g (ι u)).x
  have hfx_coe : ∀ u ∈ B, (fx u : EuclideanSpace ℝ (Fin n)) = (g (ι u)).x := fun u hu ↦
    congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨(g (ι u)).x, hgx_mem (ι u) hu⟩)
  have hfx_lip : LipschitzOnWith (Real.toNNReal L) fx B := by
    refine LipschitzOnWith.of_dist_le' fun u hu v hv ↦ ?_
    rw [Subtype.dist_eq, dist_eq_norm, hfx_coe u hu, hfx_coe v hv, ← sub_x]
    exact (norm_x_le_homNorm _).trans
      ((hgLip _ hu _ hv).trans_eq (by rw [(isometry_horizEmbed hV).dist_eq]))
  let ft : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ (g (ι u)).t
  have hft_quad : ∀ u ∈ B, ∀ v ∈ B, |ft u - ft v| ≤ L ^ 2 * ‖u - v‖ ^ 2 := fun u hu v hv ↦
    (abs_t_le_homNorm_sq (g (ι u) - g (ι v))).trans
      ((pow_le_pow_left₀ dist_nonneg (hgLip _ hu _ hv) 2).trans_eq
        (by rw [(isometry_horizEmbed hV).dist_eq, dist_eq_norm, mul_pow]))
  have hae_B : ∀ᵐ u₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), u₀ ∈ B →
      ParabolicDifferentiableWithinAt V g A (ι u₀) := by
    filter_upwards [hfx_lip.ae_differentiableWithinAt_of_mem, ae_tendsto_quadratic_chain hft_quad]
      with u₀ hdiff hchain hu₀B
    let D : EuclideanSpace ℝ (Fin m) →L[ℝ] spatialSubmodule (orthCompl V) :=
      fderivWithin ℝ fx B u₀
    let Λ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V) :=
      D ∘L (horizCoordEquiv hV).toContinuousLinearEquiv.toContinuousLinearMap
    refine parabolicDifferentiableWithinAt_iff.2 ⟨Λ, hasParabolicDerivWithinAt_iff.2 ?_⟩
    have hspatial : Tendsto (fun u ↦ ‖fx u - fx u₀ - D (u - u₀)‖ / ‖u - u₀‖)
        (𝓝[B \ {u₀}] u₀) (𝓝 0) :=
      ((hasFDerivWithinAt_iff_tendsto.1 (hdiff hu₀B).hasFDerivWithinAt).mono_left
        (nhdsWithin_mono u₀ (sdiff_subset : B \ {u₀} ⊆ B))).congr fun u ↦ by
        rw [inv_mul_eq_div]
    have hsq_tend : Tendsto (fun u ↦
        (‖fx u - fx u₀ - D (u - u₀)‖ / ‖u - u₀‖) ^ 2 + |ft u - ft u₀| / ‖u - u₀‖ ^ 2)
        (𝓝[B \ {u₀}] u₀) (𝓝 0) := by
      simpa using (hspatial.pow 2).add (hchain hu₀B)
    have hsqrt_tend : Tendsto (fun u ↦
        √((‖fx u - fx u₀ - D (u - u₀)‖ / ‖u - u₀‖) ^ 2 + |ft u - ft u₀| / ‖u - u₀‖ ^ 2))
        (𝓝[B \ {u₀}] u₀) (𝓝 0) := by
      have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
      rwa [Real.sqrt_zero] at h0
    let π := horizProj hV
    have hπ_maps : MapsTo π (A \ {ι u₀}) (B \ {u₀}) := fun q hq ↦ by
      have hιq : ι (π q) = q := horizEmbed_horizProj_of_mem hV (hAV hq.1)
      refine ⟨by change ι (π q) ∈ A; rw [hιq]; exact hq.1, fun heq ↦ hq.2 ?_⟩
      rw [mem_singleton_iff] at heq ⊢; rw [← hιq, heq]
    have hπ_tend : Tendsto π (𝓝[A \ {ι u₀}] (ι u₀)) (𝓝[B \ {u₀}] u₀) := by
      have h1 : Tendsto π (𝓝[A \ {ι u₀}] (ι u₀)) (𝓝[B \ {u₀}] (π (ι u₀))) :=
        (continuous_horizProj hV).continuousWithinAt.tendsto_nhdsWithin hπ_maps
      have hπ0 : π (ι u₀) = u₀ := horizProj_horizEmbed hV u₀
      rwa [hπ0] at h1
    refine (hsqrt_tend.comp hπ_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    dsimp [Function.comp]
    have hιq : ι (π q) = q := horizEmbed_horizProj_of_mem hV (hAV hq.1)
    have hπB : π q ∈ B := (hπ_maps hq).1
    have hdiff_q : q - ι u₀ = ι (π q - u₀) := by rw [map_sub, hιq]
    have hnorm_eq : (q - ι u₀).homNorm = ‖π q - u₀‖ := by rw [hdiff_q, homNorm_horizEmbed]
    have hnorm_pos : 0 < ‖π q - u₀‖ := hnorm_eq ▸ homNorm_pos.2 (sub_ne_zero.2 hq.2)
    have heval_x : (evalParabolicDiff V Λ (q - ι u₀)).x = (D (π q - u₀)).1 := by
      rw [hdiff_q, evalParabolicDiff_x]
      dsimp [Λ, ι, horizEmbed]
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        LinearIsometryEquiv.apply_symm_apply]
    have hnum_x : ‖(g q - g (ι u₀) - evalParabolicDiff V Λ (q - ι u₀)).x‖ =
        ‖fx (π q) - fx u₀ - D (π q - u₀)‖ := by
      change ‖_‖ = ‖((fx (π q) - fx u₀ - D (π q - u₀) : spatialSubmodule _) :
        EuclideanSpace ℝ (Fin n))‖
      congr 1
      rw [Submodule.coe_sub, Submodule.coe_sub, hfx_coe (π q) hπB, hfx_coe u₀ hu₀B, hιq,
        sub_x, sub_x, heval_x]
    have hnum_t : |(g q - g (ι u₀) - evalParabolicDiff V Λ (q - ι u₀)).t| =
        |ft (π q) - ft u₀| := by
      rw [sub_t, sub_t, evalParabolicDiff_t, sub_zero]; dsimp [ft]; rw [hιq]
    rw [homNorm_def, hnum_x, hnum_t, hnorm_eq, ← Real.sqrt_sq hnorm_pos.le,
      ← Real.sqrt_div (by positivity)]
    congr 1; rw [add_div, div_pow, Real.sq_sqrt (sq_nonneg _)]; rfl
  rw [ae_iff]
  have hbad_sub : {p : ParabolicSpace n | ¬ (p ∈ A → ParabolicDifferentiableWithinAt V g A p)} ⊆
      ι '' {u₀ : EuclideanSpace ℝ (Fin m) |
        ¬ (u₀ ∈ B → ParabolicDifferentiableWithinAt V g A (ι u₀))} := fun p hp ↦ by
    rw [mem_ofPred_eq, not_imp] at hp
    have hιp : ι (horizProj hV p) = p := horizEmbed_horizProj_of_mem hV (hAV hp.1)
    exact ⟨horizProj hV p, by
      rw [mem_ofPred_eq, not_imp]
      refine ⟨?_, ?_⟩
      · change ι (horizProj hV p) ∈ A; rw [hιp]; exact hp.1
      · rw [hιp]; exact hp.2, hιp⟩
  exact measure_mono_null hbad_sub (hausdorffMeasure_horizEmbed_image_null hV (ae_iff.1 hae_B))

private lemma volume_image_le_mul_hausdorffMeasure_two {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {C : ℝ} (hC : 0 ≤ C) {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ C * ‖x - y‖ ^ 2) :
    volume (f '' S) ≤ (Real.toNNReal C : ℝ≥0∞) * μH[2] S := by
  have hhold : HolderOnWith (Real.toNNReal C) 2 f S := fun x hx y hy ↦ by
    have hcoe : (Real.toNNReal C : ℝ) = C := Real.coe_toNNReal C hC
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat,
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
      ← ENNReal.ofReal_coe_nnreal, hcoe, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hf x hx y hy)
  have h1 := hhold.hausdorffMeasure_image_le (by positivity : (0 : ℝ≥0) < 2) zero_le_one
  rwa [MeasureTheory.hausdorffMeasure_real, ENNReal.rpow_one, NNReal.coe_ofNat, mul_one] at h1

/-- **Remark 3.2(2) (Euclidean quadratic Sard lemma, $1 \le m \le 2$)** (`main.tex` line 258): if
$1 \le m \le 2$, $A \subseteq \mathbb{R}^m$, and $|f(x) - f(y)| \le C \|x - y\|^2$ for all
$x, y \in A$, then $\mathcal{L}^1(f(A)) = 0$. -/
theorem volume_image_eq_zero_of_quadratic_bound {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    {A : Set (EuclideanSpace ℝ (Fin m))} {C : ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ C * ‖x - y‖ ^ 2) :
    volume (f '' A) = 0 := by
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hf' : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ C' * ‖x - y‖ ^ 2 := fun x hx y hy ↦
    (hf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  have hvol_cube : ∀ Q : Set (EuclideanSpace ℝ (Fin m)),
      (∃ (x₀ : EuclideanSpace ℝ (Fin m)) (r : ℝ), 0 < r ∧ Q = closedBall x₀ r) →
      volume (f '' (A ∩ Q)) = 0 := by
    rintro Q ⟨x₀, r, hr, rfl⟩
    let S : Set (EuclideanSpace ℝ (Fin m)) := A ∩ closedBall x₀ r
    have hae := ae_tendsto_quadratic_chain (B := S)
      (fun u hu v hv ↦ hf' u hu.1 v hv.1)
    let Good : Set (EuclideanSpace ℝ (Fin m)) :=
      {u₀ ∈ S | Tendsto (fun u ↦ |f u - f u₀| / ‖u - u₀‖ ^ 2) (𝓝[S \ {u₀}] u₀) (𝓝 0)}
    have hS_diff_vol : volume (S \ Good) = 0 := by
      refine measure_mono_null (fun u₀ hu₀ ↦ ?_) (ae_iff.1 hae)
      exact not_imp.2 ⟨hu₀.1, fun ht ↦ hu₀.2 ⟨hu₀.1, ht⟩⟩
    have hS_diff_H : μH[(2 : ℝ)] (S \ Good) = 0 := by
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · have h0 : (μH[(2 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 1))) = 0 :=
          Real.hausdorffMeasure_of_finrank_lt (by simp)
        rw [h0]; rfl
      · have hvol_smul := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure 2) (S \ Good))
        rw [hS_diff_vol, smul_apply, smul_eq_mul, eq_comm, mul_eq_zero] at hvol_smul
        exact hvol_smul.resolve_left (EuclideanSpace.volume_ball_div_two_pow_ne_zero 2)
    have himg_diff : volume (f '' (S \ Good)) = 0 :=
      nonpos_iff_eq_zero.1 ((volume_image_le_mul_hausdorffMeasure_two (S := S \ Good) hC'
        (fun x hx y hy ↦ hf' x hx.1.1 y hy.1.1)).trans_eq (by rw [hS_diff_H, mul_zero]))
    have himg_good : volume (f '' Good) = 0 := by
      let ω : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
      have hω_pos : ω ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.2 zero_lt_one)).ne'
      have hω_top : ω ≠ ⊤ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
        ).measure_lt_top.trans_le' (measure_mono ball_subset_closedBall)).ne
      let M_const : ℝ≥0∞ := (50 / ω) * volume (closedBall x₀ (r + 1))
      have hM_top : M_const ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) hω_pos)
          (isCompact_closedBall x₀ (r + 1)).measure_lt_top.ne
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
      rw [zero_add]
      let ε : ℝ := ((δ : ℝ≥0∞) / (M_const + 1)).toReal / 2
      have hε_pos : 0 < ε := by
        dsimp [ε]
        refine half_pos (ENNReal.toReal_pos (ENNReal.div_ne_zero.2
          ⟨ENNReal.coe_ne_zero.2 hδ.ne', ENNReal.add_ne_top.2 ⟨hM_top, ENNReal.one_ne_top⟩⟩)
          (ENNReal.div_ne_top ENNReal.coe_ne_top (by simp)))
      let G_k (k : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
        {u₀ ∈ Good | ∀ u ∈ S, ‖u - u₀‖ < 1 / ((k : ℝ) + 1) →
          |f u - f u₀| ≤ ε * ‖u - u₀‖ ^ 2}
      have hG_mono : Monotone G_k := fun k l hkl u₀ hu₀ ↦ ⟨hu₀.1, fun u huS hlt ↦
        hu₀.2 u huS (hlt.trans_le (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hkl 1)))⟩
      have hG_cov : Good ⊆ ⋃ k : ℕ, G_k k := fun u₀ hu₀ ↦ by
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
          Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hu₀.2 ε hε_pos)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ₀_pos
        refine mem_iUnion.2 ⟨k, hu₀, fun u huS hdist ↦ ?_⟩
        by_cases hu0 : u = u₀
        · subst hu0; simp
        · have h_in : u ∈ ball u₀ δ₀ ∩ (S \ {u₀}) :=
            ⟨mem_ball.2 ((dist_eq_norm u u₀).symm ▸ hdist.trans hk), huS, hu0⟩
          have hlt : dist (|f u - f u₀| / ‖u - u₀‖ ^ 2) 0 < ε := hδ₀ h_in
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          exact ((div_le_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.2 hu0))).1 hlt.le)
      have hG_inc : ∀ k : ℕ, volume (f '' G_k k) ≤ ENNReal.ofReal ε * M_const := fun k ↦ by
        let rad : ℝ := min r (1 / (6 * ((k : ℝ) + 1)))
        have hrad_pos : 0 < rad := lt_min hr (by positivity)
        have hrad_le_1 : rad ≤ 1 / 6 := (min_le_right _ _).trans (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        have hrad_lt : 5 * rad < 1 / ((k : ℝ) + 1) := by
          have h1 : rad ≤ 1 / (6 * ((k : ℝ) + 1)) := min_le_right _ _
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          linarith [show 5 * (1 / (6 * ((k : ℝ) + 1))) < 1 / ((k : ℝ) + 1) by
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) hk_pos]; linarith]
        obtain ⟨I_set, hIG, hI_disj, hI_cov⟩ :=
          Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (G_k k) _root_.id
            (fun _ ↦ rad) rad (fun _ _ ↦ le_rfl) 5 (by norm_num)
        have hI_cnt : I_set.Countable :=
          (hI_disj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
            (fun _ _ ↦ isOpen_ball) (fun p _ ↦ ⟨p, mem_ball_self hrad_pos⟩)
        have : Countable I_set := hI_cnt.to_subtype
        have hG_sub : G_k k ⊆ ⋃ p : I_set, G_k k ∩ closedBall p.1 (5 * rad) := fun u hu ↦ by
          obtain ⟨p, hpI, hball⟩ := hI_cov u hu
          exact mem_iUnion.2 ⟨⟨p, hpI⟩, hu, hball (mem_closedBall_self hrad_pos.le)⟩
        have h2m_ne : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
        have h2m_top : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
        let c_term : ℝ≥0∞ := ENNReal.ofReal ε * (50 / ω)
        have hterm : ∀ p : I_set, volume (f '' (G_k k ∩ closedBall p.1 (5 * rad))) ≤
            c_term * volume (closedBall p.1 rad) := fun p ↦ by
          have hpG : p.1 ∈ G_k k := hIG p.2
          have himg_sub : f '' (G_k k ∩ closedBall p.1 (5 * rad)) ⊆
              closedBall (f p.1) (ε * (5 * rad) ^ 2) := by
            rintro _ ⟨u, ⟨huG, huB⟩, rfl⟩
            rw [mem_closedBall, Real.dist_eq]
            have hnorm_lt : ‖u - p.1‖ < 1 / ((k : ℝ) + 1) := by
              rw [← dist_eq_norm]
              exact (mem_closedBall.1 huB).trans_lt hrad_lt
            have hle := hpG.2 u huG.1.1 hnorm_lt
            have hsq : ‖u - p.1‖ ^ 2 ≤ (5 * rad) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _)
                (by simpa [dist_eq_norm] using mem_closedBall.1 huB) 2
            exact hle.trans (mul_le_mul_of_nonneg_left hsq hε_pos.le)
          have hvol_ball : volume (closedBall (f p.1) (ε * (5 * rad) ^ 2)) =
              ENNReal.ofReal (2 * (ε * (5 * rad) ^ 2)) := by
            rw [Real.volume_closedBall]
          have hrad_m_le : 2 * (5 * rad) ^ 2 ≤ 50 * rad ^ m := by
            rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
            · rw [pow_one]; nlinarith
            · nlinarith [sq_nonneg rad]
          have hvol_E : volume (closedBall p.1 rad) = ω * ENNReal.ofReal (rad ^ m) := by
            rw [EuclideanSpace.volume_closedBall_eq_div_mul p.1 hrad_pos.le,
              ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * rad), Real.rpow_natCast,
              mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
              ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ m)⁻¹,
              ENNReal.inv_mul_cancel h2m_ne h2m_top, one_mul]
          calc volume (f '' (G_k k ∩ closedBall p.1 (5 * rad)))
              ≤ volume (closedBall (f p.1) (ε * (5 * rad) ^ 2)) := measure_mono himg_sub
            _ = ENNReal.ofReal (2 * (ε * (5 * rad) ^ 2)) := hvol_ball
            _ ≤ ENNReal.ofReal (ε * (50 * rad ^ m)) :=
                ENNReal.ofReal_le_ofReal (by nlinarith)
            _ = ENNReal.ofReal ε * (ENNReal.ofReal 50 * ENNReal.ofReal (rad ^ m)) := by
                rw [ENNReal.ofReal_mul hε_pos.le, ENNReal.ofReal_mul (by norm_num)]
            _ = c_term * volume (closedBall p.1 rad) := by
                dsimp [c_term]
                rw [hvol_E]
                have h50 : ENNReal.ofReal 50 = (50 : ℝ≥0∞) := by norm_num
                have hcan : (50 / ω) * ω = 50 := by
                  rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hω_pos hω_top, mul_one]
                rw [h50, mul_assoc, ← mul_assoc (50 / ω) ω _, hcan]
        have hI_meas : ∀ p : I_set, MeasurableSet (closedBall p.1 rad) :=
          fun _ ↦ measurableSet_closedBall
        have hI_pair : Pairwise (Disjoint on fun p : I_set ↦ closedBall p.1 rad) :=
          fun p₁ p₂ hne ↦ hI_disj p₁.2 p₂.2 (Subtype.coe_ne_coe.2 hne)
        have hI_sub : (⋃ p : I_set, closedBall p.1 rad) ⊆ closedBall x₀ (r + 1) := by
          refine iUnion_subset fun p z hz ↦ mem_closedBall.2 ?_
          have hpS : p.1 ∈ closedBall x₀ r := (hIG p.2).1.1.2
          linarith [dist_triangle z p.1 x₀, mem_closedBall.1 hz, mem_closedBall.1 hpS]
        calc volume (f '' G_k k)
            ≤ volume (f '' (⋃ p : I_set, G_k k ∩ closedBall p.1 (5 * rad))) :=
              measure_mono (image_mono hG_sub)
          _ = volume (⋃ p : I_set, f '' (G_k k ∩ closedBall p.1 (5 * rad))) := by
              rw [image_iUnion]
          _ ≤ ∑' p : I_set, volume (f '' (G_k k ∩ closedBall p.1 (5 * rad))) :=
              measure_iUnion_le _
          _ ≤ ∑' p : I_set, c_term * volume (closedBall p.1 rad) := tsum_le_tsum hterm
          _ = c_term * ∑' p : I_set, volume (closedBall p.1 rad) := ENNReal.tsum_mul_left
          _ = c_term * volume (⋃ p : I_set, closedBall p.1 rad) := by
              rw [measure_iUnion hI_pair hI_meas]
          _ ≤ c_term * volume (closedBall x₀ (r + 1)) := by gcongr
          _ = ENNReal.ofReal ε * M_const := by dsimp [c_term, M_const]; ring
      have h_iUnion_le : volume (⋃ k : ℕ, f '' G_k k) ≤ ENNReal.ofReal ε * M_const := by
        have htend := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ))
          (s := fun k ↦ f '' G_k k) (fun k l hkl ↦ image_mono (hG_mono hkl))
        exact le_of_tendsto htend (Eventually.of_forall hG_inc)
      have hε_bound : ENNReal.ofReal ε * M_const ≤ (δ : ℝ≥0∞) := by
        have hε_le : ENNReal.ofReal ε ≤ (δ : ℝ≥0∞) / (M_const + 1) := by
          rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top ENNReal.coe_ne_top (by simp))]
          exact ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        calc ENNReal.ofReal ε * M_const
            ≤ ((δ : ℝ≥0∞) / (M_const + 1)) * M_const := by gcongr
          _ = (δ : ℝ≥0∞) * (M_const / (M_const + 1)) := by
              rw [div_eq_mul_inv, mul_assoc, mul_comm ((M_const + 1)⁻¹) M_const, ← div_eq_mul_inv]
          _ ≤ (δ : ℝ≥0∞) * 1 := by
              gcongr; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
          _ = δ := mul_one _
      exact (measure_mono (image_mono hG_cov)).trans
        ((measure_mono (by rw [image_iUnion])).trans (h_iUnion_le.trans hε_bound))
    have hsplit : A ∩ closedBall x₀ r ⊆ Good ∪ (S \ Good) := fun x hx ↦ by
      by_cases hxG : x ∈ Good <;> [exact Or.inl hxG; exact Or.inr ⟨hx, hxG⟩]
    exact nonpos_iff_eq_zero.1 ((measure_mono (image_mono hsplit)).trans
      ((measure_mono (image_union f Good (S \ Good)).le).trans
        ((measure_union_le _ _).trans_eq (by rw [himg_good, himg_diff, add_zero]))))
  have hcov : (univ : Set (EuclideanSpace ℝ (Fin m))) = ⋃ k : ℕ, closedBall 0 ((k : ℝ) + 1) := by
    ext x; refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.2 ⟨k, mem_closedBall.2 (by rw [dist_eq_norm, sub_zero]; linarith)⟩
  have hA_cov : A ⊆ ⋃ k : ℕ, A ∩ closedBall (0 : EuclideanSpace ℝ (Fin m)) ((k : ℝ) + 1) := by
    rw [← inter_iUnion, ← hcov, inter_univ]
  refine measure_mono_null (image_mono hA_cov) ?_
  rw [image_iUnion, measure_iUnion_null_iff]
  intro k
  exact hvol_cube _ ⟨0, (k : ℝ) + 1, by positivity, rfl⟩

end HorizontalGraphs

end ParabolicSpace

end Papers.arxiv_2103_16401
