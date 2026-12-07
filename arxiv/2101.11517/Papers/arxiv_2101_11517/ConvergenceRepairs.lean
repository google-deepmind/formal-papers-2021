module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_11517.Convergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Convex, Polyak–Łojasiewicz, and One-Dimensional Repairs for Gradient-Norm Bi-Level Convergence

Sharp sufficient regimes under which the partial-gradient norm alternative `HasUniformLLGradApprox`
(and hence the full disjunctive hypothesis `HasUniformLLApprox`) guarantees global and local
optimality convergence for unrolled bi-level optimization, formalized under standard Lean axioms:

1. **Convex lower-level repair**: `hasUniformLLValueApprox_of_convex`,
   `convergence_global_min_of_convex`, and `convergence_local_min_of_convex`.
2. **Polyak–Łojasiewicz lower-level repair**: `hasUniformLLValueApprox_of_isPolyakLojasiewicz`
   (using canonical `TauCeti.IsPolyakLojasiewicz`), `convergence_global_min_of_isPolyakLojasiewicz`,
   and `convergence_local_min_of_isPolyakLojasiewicz`.
3. **One-dimensional convex-domain continuous-iterate convergence**:
   `convergence_global_min_fin1_of_continuousOn` establishing global convergence on any convex
   compact upper-level domain `X` with `V = EuclideanSpace ℝ (Fin 1)` and continuous iterates
   `y_T`, without requiring convexity or a Polyak–Łojasiewicz inequality on `f(x, ·)`.

## Main declarations

- `Papers.«arxiv-2101.11517».hasUniformLLValueApprox_of_convex`,
  `Papers.«arxiv-2101.11517».convergence_global_min_of_convex`,
  `Papers.«arxiv-2101.11517».convergence_local_min_of_convex`
- `Papers.«arxiv-2101.11517».hasUniformLLValueApprox_of_isPolyakLojasiewicz`,
  `Papers.«arxiv-2101.11517».convergence_global_min_of_isPolyakLojasiewicz`,
  `Papers.«arxiv-2101.11517».convergence_local_min_of_isPolyakLojasiewicz`
- `Papers.«arxiv-2101.11517».convergence_global_min_fin1_of_continuousOn`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section VIII-B, Property (1) and Theorem 1 (`Clean.tex` lines 1556–1609):
  repaired global and local optimality convergence under `HasUniformLLApprox`.

Note: Repairs the partial-gradient norm alternative of Section VIII-B Property (1) (`Clean.tex`
lines 1561–1563) in Theorem 1. For counterexamples showing why additional structure is needed on
general nonconvex lower-level objectives, see `ConvergenceWitnesses.lean` and `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_11517

open scoped RealInnerProductSpace Topology

/-! ### 1. Convex and Polyak–Łojasiewicz Lower-Level Repairs -/

section ConvexAndPLRepairs

variable {U V : Type*}

private lemma sub_le_inner_gradient_of_convexOn
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {g : V → ℝ} (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g) (y z : V) :
    g y - g z ≤ ⟪gradient g y, y - z⟫ := by
  let ψ : ℝ → ℝ := fun t ↦ g (y + t • (z - y))
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have hcomb : y + (u * a + v * b) • (z - y) = u • (y + a • (z - y)) + v • (y + b • (z - y)) := by
      calc y + (u * a + v * b) • (z - y)
        _ = (u + v) • y + (u * a) • (z - y) + (v * b) • (z - y) := by
          rw [huv, one_smul, add_smul, add_assoc]
        _ = u • (y + a • (z - y)) + v • (y + b • (z - y)) := by
          rw [add_smul, smul_add, smul_add, mul_smul, mul_smul]; abel
    dsimp [ψ]; rw [hcomb]; exact hg_conv.2 trivial trivial hu hv huv
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have hψ_deriv : HasDerivAt ψ ⟪gradient g y, z - y⟫ 0 := by
    rw [inner_gradient_left]
    have hfd : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • (z - y)) := by
      simpa using (hg_diff y).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have hsl := hψ_conv.le_slope_of_hasDerivAt trivial trivial zero_lt_one hψ_deriv
  have hsl_eq : slope ψ 0 1 = g z - g y := by simp [slope_def_field, ψ]
  have hneg : ⟪gradient g y, z - y⟫ = -⟪gradient g y, y - z⟫ := by
    rw [← inner_neg_right, neg_sub]
  linarith

/-- Convex lower-level repair: on an unconstrained Hilbert space `V`, if `f(x, ·)` is
differentiable and convex for every `x ∈ X` and `{y_T}` satisfies `HasPointwiseISBApprox`, then
uniform lower-level partial-gradient decay implies uniform lower-level value approximation. -/
theorem hasUniformLLValueApprox_of_convex
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {F f : U → V → ℝ} {X : Set U} {ySeq : ℕ → U → V}
    (hf : ∀ x ∈ X, Differentiable ℝ (f x) ∧ ConvexOn ℝ Set.univ (f x))
    (hisb : HasPointwiseISBApprox F f X Set.univ ySeq)
    (hgrad : HasUniformLLGradApprox f X Set.univ ySeq) :
    HasUniformLLValueApprox f X Set.univ ySeq := by
  rcases hasUniformLLGradApprox_iff.mp hgrad with ⟨hbnd, hgrad_ε⟩
  rcases isUniformlyBoundedIn_iff.mp hbnd with ⟨_, R, hyR⟩
  let M : ℝ := 2 * max R 0 + 1
  have hM_pos : 0 < M := by positivity
  refine hasUniformLLValueApprox_iff.mpr ⟨hbnd, fun ε hε ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hgrad_ε (ε / M) (div_pos hε hM_pos)
  refine ⟨t₀, fun T hT x hx ↦ ?_⟩
  rcases (hasPointwiseISBApprox_iff.mp hisb) x hx with ⟨hne, hdist⟩
  obtain ⟨T₀, hT₀⟩ := (hdist.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨yStar, hyStar_isb, hyStar_dist⟩ := (Metric.infDist_lt_iff hne).mp hT₀
  have hval_star : f x yStar ≤ llValueFn f Set.univ x :=
    (mem_llSolSet_iff.mp (optimisticISBSolSet_subset_llSolSet F f Set.univ x hyStar_isb)).2
  have hnorm_diff : ‖ySeq T x - yStar‖ ≤ M := by
    have h1 : ‖ySeq T x‖ ≤ max R 0 := (hyR T x hx).trans (le_max_left R 0)
    have h2 : ‖ySeq T₀ x‖ ≤ max R 0 := (hyR T₀ x hx).trans (le_max_left R 0)
    have h3 : ‖ySeq T₀ x - yStar‖ < 1 := by simpa [dist_eq_norm] using hyStar_dist
    have htri : ‖ySeq T x - yStar‖ ≤ ‖ySeq T x‖ + ‖ySeq T₀ x‖ + ‖ySeq T₀ x - yStar‖ := by
      calc ‖ySeq T x - yStar‖
        _ = ‖(ySeq T x - ySeq T₀ x) + (ySeq T₀ x - yStar)‖ := by abel_nf
        _ ≤ ‖ySeq T x - ySeq T₀ x‖ + ‖ySeq T₀ x - yStar‖ := norm_add_le _ _
        _ ≤ ‖ySeq T x‖ + ‖ySeq T₀ x‖ + ‖ySeq T₀ x - yStar‖ := by gcongr; exact norm_sub_le _ _
    dsimp [M]; linarith
  have hconv_ineq :
      f x (ySeq T x) - f x yStar ≤ ⟪partialGradY f x (ySeq T x), ySeq T x - yStar⟫ := by
    rw [partialGradY_def]
    exact sub_le_inner_gradient_of_convexOn (hf x hx).1 (hf x hx).2 (ySeq T x) yStar
  have hprod : ‖partialGradY f x (ySeq T x)‖ * ‖ySeq T x - yStar‖ ≤ (ε / M) * M :=
    mul_le_mul (ht₀ T hT x hx) hnorm_diff (norm_nonneg _) (div_pos hε hM_pos).le
  rw [div_mul_cancel₀ ε hM_pos.ne'] at hprod
  linarith [real_inner_le_norm (partialGradY f x (ySeq T x)) (ySeq T x - yStar)]

/-- Global optimality and optimal-value convergence under the full disjunctive assumption
`HasUniformLLApprox` when `f(x, ·)` is differentiable and convex on `V`. -/
theorem convergence_global_min_of_convex
    [TopologicalSpace U] [FirstCountableTopology U] [T2Space U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {ySeq : ℕ → U → V} {xSeq : ℕ → U}
    (hXcomp : IsCompact X)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hf_conv : ∀ x ∈ X, Differentiable ℝ (f x) ∧ ConvexOn ℝ Set.univ (f x))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Set.univ))
    (hll : HasUniformLLApprox f X Set.univ ySeq)
    (hisb : HasPointwiseISBApprox F f X Set.univ ySeq)
    (hxSeq : ∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T)) :
    (∃ xBar ∈ X, MapClusterPt xBar Filter.atTop xSeq) ∧
      (∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
        xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Set.univ) X xBar) ∧
      Filter.Tendsto (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop
        (𝓝 (sInf (optimisticValueFn F f Set.univ '' X))) :=
  convergence_global_min_of_valueApprox hXcomp isClosed_univ hF hf hbdd
    ((hasUniformLLApprox_iff.mp hll).elim id (hasUniformLLValueApprox_of_convex hf_conv hisb))
    hisb hxSeq

/-- Local optimality convergence with uniform modulus `δ > 0` under the full disjunctive assumption
`HasUniformLLApprox` when `f(x, ·)` is differentiable and convex on `V`. -/
theorem convergence_local_min_of_convex
    [MetricSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {ySeq : ℕ → U → V} {xSeq : ℕ → U} {δ : ℝ}
    (hXcomp : IsCompact X)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hf_conv : ∀ x ∈ X, Differentiable ℝ (f x) ∧ ConvexOn ℝ Set.univ (f x))
    (hbdd : ∀ x ∈ X, BddBelow (f x '' Set.univ))
    (hll : HasUniformLLApprox f X Set.univ ySeq)
    (hisb : HasPointwiseISBApprox F f X Set.univ ySeq)
    (hδ : 0 < δ)
    (hxSeq : ∀ T, xSeq T ∈ X ∧
      IsMinOn (fun x ↦ F x (ySeq T x)) (Metric.ball (xSeq T) δ ∩ X) (xSeq T)) :
    ∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
      xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Set.univ) (Metric.ball xBar δ ∩ X) xBar ∧
        IsLocalMinOn (optimisticValueFn F f Set.univ) X xBar :=
  convergence_local_min_of_valueApprox hXcomp isClosed_univ hF hf hbdd
    ((hasUniformLLApprox_iff.mp hll).elim id (hasUniformLLValueApprox_of_convex hf_conv hisb))
    hisb hδ hxSeq

/-- Polyak–Łojasiewicz lower-level repair: if `f(x, ·)` satisfies `TauCeti.IsPolyakLojasiewicz`
with uniform modulus `μ > 0` on `X`, then uniform lower-level partial-gradient decay implies
uniform lower-level value approximation. -/
theorem hasUniformLLValueApprox_of_isPolyakLojasiewicz
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : U → V → ℝ} {X : Set U} {ySeq : ℕ → U → V} {μ : ℝ} (hμ : 0 < μ)
    (hpl : ∀ x ∈ X,
      TauCeti.IsPolyakLojasiewicz μ (llValueFn f Set.univ x) (f x) (partialGradY f x))
    (hgrad : HasUniformLLGradApprox f X Set.univ ySeq) :
    HasUniformLLValueApprox f X Set.univ ySeq := by
  rcases hasUniformLLGradApprox_iff.mp hgrad with ⟨hbnd, hgrad_ε⟩
  refine hasUniformLLValueApprox_iff.mpr ⟨hbnd, fun ε hε ↦ ?_⟩
  let δ : ℝ := Real.sqrt (2 * μ * ε)
  obtain ⟨t₀, ht₀⟩ := hgrad_ε δ (Real.sqrt_pos.mpr (by positivity))
  refine ⟨t₀, fun T hT x hx ↦ ?_⟩
  have hpl_x := (TauCeti.isPolyakLojasiewicz_iff.mp (hpl x hx)).2 (ySeq T x)
  have hsq_le : ‖partialGradY f x (ySeq T x)‖ ^ 2 ≤ 2 * μ * ε := by
    have h1 : ‖partialGradY f x (ySeq T x)‖ ^ 2 ≤ δ ^ 2 :=
      sq_le_sq'
        (by linarith [norm_nonneg (partialGradY f x (ySeq T x)), Real.sqrt_nonneg (2 * μ * ε)])
        (ht₀ T hT x hx)
    rwa [Real.sq_sqrt (by positivity)] at h1
  exact le_of_mul_le_mul_left (hpl_x.2.trans hsq_le) (by positivity)

/-- Global optimality and optimal-value convergence under the full disjunctive assumption
`HasUniformLLApprox` when `f(x, ·)` satisfies a uniform Polyak–Łojasiewicz condition on `X`. -/
theorem convergence_global_min_of_isPolyakLojasiewicz
    [TopologicalSpace U] [FirstCountableTopology U] [T2Space U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {ySeq : ℕ → U → V} {xSeq : ℕ → U} {μ : ℝ}
    (hXcomp : IsCompact X)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hpl : ∀ x ∈ X,
      TauCeti.IsPolyakLojasiewicz μ (llValueFn f Set.univ x) (f x) (partialGradY f x))
    (hll : HasUniformLLApprox f X Set.univ ySeq)
    (hisb : HasPointwiseISBApprox F f X Set.univ ySeq)
    (hxSeq : ∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T)) :
    (∃ xBar ∈ X, MapClusterPt xBar Filter.atTop xSeq) ∧
      (∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
        xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Set.univ) X xBar) ∧
      Filter.Tendsto (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop
        (𝓝 (sInf (optimisticValueFn F f Set.univ '' X))) := by
  have hμ : 0 < μ := (TauCeti.isPolyakLojasiewicz_iff.mp (hpl (xSeq 0) (hxSeq 0).1)).1
  have hbdd : ∀ x ∈ X, BddBelow (f x '' Set.univ) := fun x hx ↦
    ⟨llValueFn f Set.univ x, by
      rintro _ ⟨y, _, rfl⟩; exact ((TauCeti.isPolyakLojasiewicz_iff.mp (hpl x hx)).2 y).1⟩
  have hval := (hasUniformLLApprox_iff.mp hll).elim id
    (hasUniformLLValueApprox_of_isPolyakLojasiewicz hμ hpl)
  exact convergence_global_min_of_valueApprox hXcomp isClosed_univ hF hf hbdd hval hisb hxSeq

/-- Local optimality convergence with uniform modulus `δ > 0` under the full disjunctive assumption
`HasUniformLLApprox` when `f(x, ·)` satisfies a uniform Polyak–Łojasiewicz condition on `X`. -/
theorem convergence_local_min_of_isPolyakLojasiewicz
    [MetricSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    {F f : U → V → ℝ} {X : Set U} {ySeq : ℕ → U → V} {xSeq : ℕ → U} {μ δ : ℝ}
    (hXcomp : IsCompact X)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hpl : ∀ x ∈ X,
      TauCeti.IsPolyakLojasiewicz μ (llValueFn f Set.univ x) (f x) (partialGradY f x))
    (hll : HasUniformLLApprox f X Set.univ ySeq)
    (hisb : HasPointwiseISBApprox F f X Set.univ ySeq)
    (hδ : 0 < δ)
    (hxSeq : ∀ T, xSeq T ∈ X ∧
      IsMinOn (fun x ↦ F x (ySeq T x)) (Metric.ball (xSeq T) δ ∩ X) (xSeq T)) :
    ∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
      xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Set.univ) (Metric.ball xBar δ ∩ X) xBar ∧
        IsLocalMinOn (optimisticValueFn F f Set.univ) X xBar := by
  have hμ : 0 < μ := (TauCeti.isPolyakLojasiewicz_iff.mp (hpl (xSeq 0) (hxSeq 0).1)).1
  have hbdd : ∀ x ∈ X, BddBelow (f x '' Set.univ) := fun x hx ↦
    ⟨llValueFn f Set.univ x, by
      rintro _ ⟨y, _, rfl⟩; exact ((TauCeti.isPolyakLojasiewicz_iff.mp (hpl x hx)).2 y).1⟩
  have hval := (hasUniformLLApprox_iff.mp hll).elim id
    (hasUniformLLValueApprox_of_isPolyakLojasiewicz hμ hpl)
  exact convergence_local_min_of_valueApprox hXcomp isClosed_univ hF hf hbdd hval hisb hδ hxSeq

end ConvexAndPLRepairs

/-! ### 2. One-Dimensional Convex-Domain Continuous-Iterate Convergence -/

section OneDimContinuousIterates

variable {U : Type*}

private lemma continuousOn_snd_of_uncurry [TopologicalSpace U] {V : Type*} [TopologicalSpace V]
    {g : U → V → ℝ} {X : Set U} {Y : Set V}
    (hg : ContinuousOn (Function.uncurry g) (X ×ˢ Y)) {x : U} (hx : x ∈ X) :
    ContinuousOn (g x) Y :=
  hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩

private lemma fin1_eq_smul_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = (v 0) • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i; simp

private lemma exists_subseq_mem_llSolSet_fin1_of_gradApprox
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F f : U → EuclideanSpace ℝ (Fin 1) → ℝ} {X : Set U}
    {ySeq : ℕ → U → EuclideanSpace ℝ (Fin 1)} {xSeq : ℕ → U} {xBar : U}
    (hXconv : Convex ℝ X) (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hgrad_cont : ContinuousOn (Function.uncurry (partialGradY f)) (X ×ˢ Set.univ))
    (hf_diff : ∀ x ∈ X, Differentiable ℝ (f x)) (hbdd : ∀ x ∈ X, BddBelow (f x '' Set.univ))
    (hy_cont : ∀ T, ContinuousOn (ySeq T) X) (hgrad : HasUniformLLGradApprox f X Set.univ ySeq)
    (hisb : HasPointwiseISBApprox F f X Set.univ ySeq)
    (hxSeq : ∀ T, xSeq T ∈ X) (hxBar : xBar ∈ X) (hclus : MapClusterPt xBar Filter.atTop xSeq) :
    ∃ (φ : ℕ → ℕ) (yBar : EuclideanSpace ℝ (Fin 1)),
      StrictMono φ ∧ yBar ∈ llSolSet f Set.univ xBar ∧
      Filter.Tendsto (xSeq ∘ φ) Filter.atTop (𝓝 xBar) ∧
      Filter.Tendsto (fun m ↦ ySeq (φ m) (xSeq (φ m))) Filter.atTop (𝓝 yBar) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  rcases hasUniformLLGradApprox_iff.mp hgrad with ⟨hbnd, hgrad_ε⟩
  rcases isUniformlyBoundedIn_iff.mp hbnd with ⟨_, R, hyR⟩
  obtain ⟨φ₁, hφ₁_mono, hφ₁_tend⟩ := hclus.tendsto_subseq
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨yBar, _, φ₂, hφ₂_mono, hφ₂_tend⟩ := hK.tendsto_subseq fun k ↦
    Metric.mem_closedBall.mpr (by simpa using hyR (φ₁ k) _ (hxSeq (φ₁ k)))
  obtain ⟨yTilde, _, φ₃, hφ₃_mono, hφ₃_tend⟩ := hK.tendsto_subseq fun k ↦
    Metric.mem_closedBall.mpr (by simpa using hyR (φ₁ (φ₂ k)) xBar hxBar)
  let φ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ_mono : StrictMono φ := hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono)
  have hx_tend : Filter.Tendsto (xSeq ∘ φ) Filter.atTop (𝓝 xBar) :=
    hφ₁_tend.comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hy_tend : Filter.Tendsto (fun m ↦ ySeq (φ m) (xSeq (φ m))) Filter.atTop (𝓝 yBar) :=
    hφ₂_tend.comp hφ₃_mono.tendsto_atTop
  refine ⟨φ, yBar, hφ_mono, ?_, hx_tend, hy_tend⟩
  rcases (hasPointwiseISBApprox_iff.mp hisb) xBar hxBar with ⟨hne_isb, hdist_isb⟩
  have hcl_isb : IsClosed (optimisticISBSolSet F f Set.univ xBar) :=
    isClosed_optimisticISBSolSet isClosed_univ
      (continuousOn_snd_of_uncurry hf hxBar) (continuousOn_snd_of_uncurry hF hxBar)
  have hyTilde_ll : yTilde ∈ llSolSet f Set.univ xBar :=
    optimisticISBSolSet_subset_llSolSet F f Set.univ xBar <|
      (hcl_isb.mem_iff_infDist_zero hne_isb).mpr <| tendsto_nhds_unique
        ((Metric.continuous_infDist_pt _).continuousAt.tendsto.comp hφ₃_tend)
        (hdist_isb.comp hφ_mono.tendsto_atTop)
  have hf_tilde : f xBar yTilde = llValueFn f Set.univ xBar :=
    eval_eq_llValueFn_of_mem_llSolSet (hbdd xBar hxBar) hyTilde_ll
  let a : ℝ := min (yTilde 0) (yBar 0)
  let b : ℝ := max (yTilde 0) (yBar 0)
  by_cases hab : a = b
  · have h0 : yBar 0 = yTilde 0 := by
      linarith [le_max_left (yTilde 0) (yBar 0), min_le_left (yTilde 0) (yBar 0),
        le_max_right (yTilde 0) (yBar 0), min_le_right (yTilde 0) (yBar 0)]
    have heq : yBar = yTilde := by
      rw [fin1_eq_smul_single yBar, fin1_eq_smul_single yTilde, h0]
    exact heq ▸ hyTilde_ll
  · have hab_lt : a < b := lt_of_le_of_ne min_le_max hab
    have hgrad_zero_oo : ∀ c ∈ Set.Ioo a b, partialGradY f xBar (c • e₀) = 0 := by
      rintro c ⟨hac, hcb⟩
      have hproj_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      have h0_tilde := hproj_cont.continuousAt.tendsto.comp hφ₃_tend
      have h0_bar := hproj_cont.continuousAt.tendsto.comp hy_tend
      have hev_c : ∀ᶠ m in Filter.atTop,
          c ∈ Set.uIcc (ySeq (φ m) xBar 0) (ySeq (φ m) (xSeq (φ m)) 0) := by
        rcases le_total (yTilde 0) (yBar 0) with hle | hle
        · have hac' : yTilde 0 < c := by dsimp [a] at hac; linarith [min_eq_left hle]
          have hcb' : c < yBar 0 := by dsimp [b] at hcb; linarith [max_eq_right hle]
          filter_upwards [h0_tilde.eventually (gt_mem_nhds hac'),
            h0_bar.eventually (lt_mem_nhds hcb')] with _ hm1 hm2
          exact Set.mem_uIcc.mpr (Or.inl ⟨hm1.le, hm2.le⟩)
        · have hac' : yBar 0 < c := by dsimp [a] at hac; linarith [min_eq_right hle]
          have hcb' : c < yTilde 0 := by dsimp [b] at hcb; linarith [max_eq_left hle]
          filter_upwards [h0_bar.eventually (gt_mem_nhds hac'),
            h0_tilde.eventually (lt_mem_nhds hcb')] with _ hm1 hm2
          exact Set.mem_uIcc.mpr (Or.inr ⟨hm1.le, hm2.le⟩)
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_c
      have hex_s : ∀ m ≥ M₀, ∃ s ∈ Set.Icc (0 : ℝ) 1,
          ySeq (φ m) ((1 - s) • xBar + s • xSeq (φ m)) 0 = c := by
        intro m hm
        let γ : ℝ → U := fun s ↦ (1 - s) • xBar + s • xSeq (φ m)
        have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X := fun s ⟨hs0, hs1⟩ ↦
          hXconv hxBar (hxSeq (φ m)) (by linarith) hs0 (by ring)
        have hγ_cont : ContinuousOn (fun s ↦ ySeq (φ m) (γ s) 0) (Set.uIcc (0 : ℝ) 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          have h1 : Continuous γ :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          exact hproj_cont.comp_continuousOn ((hy_cont (φ m)).comp h1.continuousOn hγ_maps)
        have hmem_img := intermediate_value_uIcc hγ_cont (by simpa [γ] using hM₀ m hm)
        rwa [Set.uIcc_of_le zero_le_one] at hmem_img
      classical
      let sSeq : ℕ → ℝ := fun m ↦ if hm : m ≥ M₀ then (hex_s m hm).choose else 0
      let ξSeq : ℕ → U := fun m ↦ (1 - sSeq m) • xBar + sSeq m • xSeq (φ m)
      have hs_mem : ∀ m, sSeq m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
        dsimp [sSeq]; split_ifs with hm
        · exact (hex_s m hm).choose_spec.1
        · exact ⟨le_rfl, zero_le_one⟩
      have hξ_X : ∀ m, ξSeq m ∈ X := fun m ↦
        hXconv hxBar (hxSeq (φ m)) (by linarith [(hs_mem m).2]) (hs_mem m).1 (by ring)
      have hξ_tend : Filter.Tendsto ξSeq Filter.atTop (𝓝 xBar) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hx_tend) ε hε
        refine ⟨M₁, fun m hm ↦ ?_⟩
        have hdiff : ξSeq m - xBar = sSeq m • (xSeq (φ m) - xBar) := by
          dsimp [ξSeq]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs_mem m).1]
        have hlt := hM₁ m hm; rw [dist_eq_norm] at hlt
        exact (mul_le_mul_of_nonneg_right (hs_mem m).2 (norm_nonneg _)).trans_lt
          (by simpa using hlt)
      have hyξ_eq : ∀ m ≥ M₀, ySeq (φ m) (ξSeq m) = c • e₀ := fun m hm ↦ by
        have hc_eq : ySeq (φ m) (ξSeq m) 0 = c := by
          dsimp [ξSeq, sSeq]; simp only [hm, ↓reduceDIte]; exact (hex_s m hm).choose_spec.2
        rw [fin1_eq_smul_single (ySeq (φ m) (ξSeq m)), hc_eq]
      have hyξ_tend : Filter.Tendsto (fun m ↦ ySeq (φ m) (ξSeq m)) Filter.atTop (𝓝 (c • e₀)) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M₀, fun m hm ↦ (hyξ_eq m hm).symm⟩)
      have hgrad_lim1 := (hgrad_cont (xBar, c • e₀) ⟨hxBar, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hξ_tend.prodMk_nhds hyξ_tend,
          Filter.Eventually.of_forall fun m ↦ ⟨hξ_X m, trivial⟩⟩)
      have hgrad_lim2 :
          Filter.Tendsto (fun m ↦ partialGradY f (ξSeq m) (ySeq (φ m) (ξSeq m)))
            Filter.atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
        obtain ⟨t₀, ht₀⟩ := hgrad_ε (ε / 2) (by positivity)
        obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
          (hφ_mono.tendsto_atTop.eventually (Filter.eventually_gt_atTop t₀))
        refine ⟨M₁, fun m hm ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        linarith [ht₀ (φ m) (hM₁ m hm) (ξSeq m) (hξ_X m)]
      exact tendsto_nhds_unique hgrad_lim1 hgrad_lim2
    have hgrad_zero_a : partialGradY f xBar (a • e₀) = 0 := by
      let cSeq : ℕ → ℝ := fun j ↦ a + (b - a) / ((j : ℝ) + 2)
      have hc_oo : ∀ j, cSeq j ∈ Set.Ioo a b := fun j ↦
        ⟨by dsimp [cSeq]
            linarith [div_pos (sub_pos.mpr hab_lt) (by positivity : (0 : ℝ) < (j : ℝ) + 2)],
         by dsimp [cSeq]
            linarith [div_lt_self (sub_pos.mpr hab_lt) (by linarith : (1 : ℝ) < (j : ℝ) + 2)]⟩
      have hc_tend : Filter.Tendsto cSeq Filter.atTop (𝓝 a) := by
        have h0 : Filter.Tendsto (fun j : ℕ ↦ (b - a) / ((j : ℝ) + 2)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [cSeq] using (tendsto_const_nhds (x := a)).add h0
      have hlim := (hgrad_cont (xBar, a • e₀) ⟨hxBar, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_const_nhds.prodMk_nhds (hc_tend.smul tendsto_const_nhds),
            Filter.Eventually.of_forall fun _ ↦ ⟨hxBar, trivial⟩⟩)
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr fun j ↦ (hgrad_zero_oo (cSeq j) (hc_oo j)).symm)
    let g : ℝ → ℝ := fun t ↦ f xBar (t • e₀)
    have hg_deriv : ∀ c ∈ Set.Ico a b, HasDerivWithinAt g 0 (Set.Ici c) c := by
      rintro c ⟨hac, hcb⟩
      have hgz : partialGradY f xBar (c • e₀) = 0 :=
        (eq_or_lt_of_le hac).elim (fun h ↦ h ▸ hgrad_zero_a) (fun hlt ↦ hgrad_zero_oo c ⟨hlt, hcb⟩)
      have hline : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ c := by
        simpa using (hasDerivAt_id c).smul_const e₀
      have hcomp : HasDerivAt g ⟪partialGradY f xBar (c • e₀), e₀⟫ c := by
        rw [partialGradY_def, inner_gradient_left]
        exact ((hf_diff xBar hxBar (c • e₀)).hasFDerivAt).comp_hasDerivAt c hline
      rw [hgz, inner_zero_left] at hcomp; exact hcomp.hasDerivWithinAt
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      ((hf_diff xBar hxBar).continuous.comp (continuous_id.smul continuous_const)).continuousOn
    have hba : g b = g a := constant_of_has_deriv_right_zero hg_cont hg_deriv b ⟨hab_lt.le, le_rfl⟩
    have hbar_eq_tilde : g (yBar 0) = g (yTilde 0) := by
      rcases le_total (yTilde 0) (yBar 0) with hle | hle
      · rwa [show a = yTilde 0 from min_eq_left hle, show b = yBar 0 from max_eq_right hle] at hba
      · rw [show a = yBar 0 from min_eq_right hle, show b = yTilde 0 from max_eq_left hle] at hba
        exact hba.symm
    have hyBar_g : f xBar yBar = g (yBar 0) := congrArg (f xBar) (fin1_eq_smul_single yBar)
    have hyTilde_g : f xBar yTilde = g (yTilde 0) := congrArg (f xBar) (fin1_eq_smul_single yTilde)
    exact mem_llSolSet_iff.mpr ⟨trivial, by linarith⟩

/-- Unconditional one-dimensional convergence on convex compact domains with continuous iterates:
when `V = EuclideanSpace ℝ (Fin 1)`, `X` is convex and compact, and each `y_T` is continuous on
`X`, the full disjunctive hypothesis `HasUniformLLApprox` together with `HasPointwiseISBApprox`
implies global optimality of every cluster point and convergence of optimal values without any
convexity or Polyak–Łojasiewicz assumption on `f(x, ·)`. -/
theorem convergence_global_min_fin1_of_continuousOn
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F f : U → EuclideanSpace ℝ (Fin 1) → ℝ} {X : Set U}
    {ySeq : ℕ → U → EuclideanSpace ℝ (Fin 1)} {xSeq : ℕ → U}
    (hXconv : Convex ℝ X) (hXcomp : IsCompact X)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hgrad_cont : ContinuousOn (Function.uncurry (partialGradY f)) (X ×ˢ Set.univ))
    (hf_diff : ∀ x ∈ X, Differentiable ℝ (f x)) (hbdd : ∀ x ∈ X, BddBelow (f x '' Set.univ))
    (hy_cont : ∀ T, ContinuousOn (ySeq T) X) (hll : HasUniformLLApprox f X Set.univ ySeq)
    (hisb : HasPointwiseISBApprox F f X Set.univ ySeq)
    (hxSeq : ∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T)) :
    (∃ xBar ∈ X, MapClusterPt xBar Filter.atTop xSeq) ∧
      (∀ xBar, MapClusterPt xBar Filter.atTop xSeq →
        xBar ∈ X ∧ IsMinOn (optimisticValueFn F f Set.univ) X xBar) ∧
      Filter.Tendsto (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop
        (𝓝 (sInf (optimisticValueFn F f Set.univ '' X))) := by
  rcases hasUniformLLApprox_iff.mp hll with hval | hgrad
  · exact convergence_global_min_of_valueApprox hXcomp isClosed_univ hF hf hbdd hval hisb hxSeq
  · refine convergence_global_min_of_step2 hXcomp isClosed_univ hF hf
      (hasUniformLLGradApprox_iff.mp hgrad).1 hisb hxSeq fun ns hns xBar hxBar hclus ↦ ?_
    have hgrad_ns : HasUniformLLGradApprox f X Set.univ (ySeq ∘ ns) := by
      rcases hasUniformLLGradApprox_iff.mp hgrad with ⟨hbnd, hε_app⟩
      rcases isUniformlyBoundedIn_iff.mp hbnd with ⟨_, R, hR⟩
      refine hasUniformLLGradApprox_iff.mpr ⟨isUniformlyBoundedIn_iff.mpr
        ⟨fun _ _ _ ↦ trivial, ⟨R, fun k x hx ↦ hR (ns k) x hx⟩⟩, fun ε hε ↦ ?_⟩
      obtain ⟨t₀, ht₀⟩ := hε_app ε hε
      obtain ⟨k₀, hk₀⟩ :=
        Filter.eventually_atTop.mp (hns.eventually (Filter.eventually_gt_atTop t₀))
      exact ⟨k₀, fun k hk x hx ↦ ht₀ (ns k) (hk₀ k hk.le) x hx⟩
    have hisb_ns : HasPointwiseISBApprox F f X Set.univ (ySeq ∘ ns) :=
      hasPointwiseISBApprox_iff.mpr fun x hx ↦
        ⟨((hasPointwiseISBApprox_iff.mp hisb) x hx).1,
         ((hasPointwiseISBApprox_iff.mp hisb) x hx).2.comp hns⟩
    exact exists_subseq_mem_llSolSet_fin1_of_gradApprox hXconv hF hf hgrad_cont hf_diff hbdd
      (fun k ↦ hy_cont (ns k)) hgrad_ns hisb_ns (fun k ↦ (hxSeq (ns k)).1) hxBar hclus

end OneDimContinuousIterates

end Papers.arxiv_2101_11517
