module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Pan Mu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A General Descent Aggregation Framework for Gradient-based
   Bi-level Optimization", arXiv:2102.07976 (v3), https://arxiv.org/abs/2102.07976. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2102_07976.Defs

import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Bi-level Descent Aggregation: General Convergence Analysis Recipe

General convergence template for gradient-based bi-level optimization methods under the
upper-level (`ULObjConvergence`) and lower-level (`LLObjConvergence`) objective convergence
properties: feasibility/nonemptiness of `Y ∩ S(x)`, subsequential lower semi-continuity along
approximate trajectories, convergence of `ε_K`-global minimizers and optimal values (Theorem 1),
convergence of uniform-radius `ε_K`-local minimizers when `ε_K → 0` (Theorem 2), and a genuine
counterexample demonstrating that `ε_K → 0` cannot be omitted in Theorem 2.

## Main declarations

- `Papers.arxiv_2102_07976.nonempty_inter_lowerSolSet_of_llObjConvergence`
- `Papers.arxiv_2102_07976.subseq_optimisticVal_le_approxVal`
- `Papers.arxiv_2102_07976.thm_general_clusterPt`,
  `Papers.arxiv_2102_07976.thm_general_inf`,
  `Papers.arxiv_2102_07976.thm_general`
- `Papers.arxiv_2102_07976.thm_local`,
  `Papers.arxiv_2102_07976.thm_local_closedBall`,
  `Papers.arxiv_2102_07976.thm_local_exists_radius`
- `Papers.arxiv_2102_07976.thm_local_counterexample_without_eps_tendsto_zero`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`):
  - Section 4.1 (lines 234–250): UL and LL objective convergence properties.
  - Section 4.2 (``, lines 253–318): Theorem 1 (global minimum & infima).
  - Section 4.3 (``, lines 320–377): Theorem 2 (local minimum).

## Formalization Notes

In `bda_final.tex`, Theorem 2 (``, lines 323–332) omits the hypothesis
`ε_K → 0` from the theorem statement while explicitly invoking `ε_m → 0` in the proof at
line 366. Theorem `thm_local_counterexample_without_eps_tendsto_zero` proves on
`EuclideanSpace ℝ (Fin 1)` that without `ε_K → 0` the conclusion of Theorem 2 fails under all
standing assumptions; `thm_local` includes `Tendsto εSeq atTop (𝓝 0)` as used in line 366.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Boundedness guards and feasibility under LL objective convergence -/

private theorem continuous_apply_of_continuousOn_prod_univ {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (X ×ˢ Set.univ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    Continuous (g x) := by
  rw [← continuousOn_univ]
  exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun y _ ↦ ⟨hx, trivial⟩

/-- If `F(x, ·)` is bounded below by `M₀` on `Y`, then `F x '' (Y ∩ S(x))` is bounded below. -/
theorem bddBelow_image_inter_lowerSolSet {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M₀ : ℝ}
    (hF : ∀ y ∈ Y, M₀ ≤ F x y) :
    BddBelow (F x '' (Y ∩ lowerSolSet f x)) := by
  refine ⟨M₀, ?_⟩
  rintro _ ⟨y, ⟨hyY, _⟩, rfl⟩
  exact hF y hyY

/-- Lower bound `M₀ ≤ φ(x)` whenever `Y ∩ S(x)` is nonempty and `M₀ ≤ F(x, y)` on `Y`. -/
theorem le_optimisticVal_of_forall_le {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {M₀ : ℝ}
    (hne : (Y ∩ lowerSolSet f x).Nonempty)
    (hF : ∀ y ∈ Y, M₀ ≤ F x y) :
    M₀ ≤ optimisticVal Y F f x :=
  le_optimisticVal hne fun y hyY _ ↦ hF y hyY

/-- Boundedness below of `φ '' X` when `Y ∩ S(x)` is nonempty on `X` and `F ≥ M₀` on `X × Y`. -/
theorem bddBelow_image_optimisticVal {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {M₀ : ℝ}
    (hne : ∀ x ∈ X, (Y ∩ lowerSolSet f x).Nonempty)
    (hF : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y) :
    BddBelow (optimisticVal Y F f '' X) := by
  refine ⟨M₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact le_optimisticVal_of_forall_le (hne x hx) (hF x hx)

/-- Boundedness below of `φ_K '' X` when `y_K(x) ∈ Y` on `X` and `F ≥ M₀` on `X × Y`. -/
theorem bddBelow_image_approxVal {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M₀ : ℝ} {K : ℕ}
    (hyY : ∀ x ∈ X, ySeq K x ∈ Y)
    (hF : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y) :
    BddBelow (approxVal F ySeq K '' X) := by
  refine ⟨M₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [approxVal_apply]
  exact hF x hx (ySeq K x) (hyY x hx)

/-- Under `LLObjConvergence` with `Y` closed and `y_K(x) ∈ Y`, every `x ∈ X` admits at least
one feasible lower-level minimizer `ȳ ∈ Y ∩ S(x)`. -/
theorem nonempty_inter_lowerSolSet_of_llObjConvergence {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hY : IsClosed Y)
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hLL : LLObjConvergence X f ySeq)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    (Y ∩ lowerSolSet f x).Nonempty := by
  obtain ⟨⟨R, hR⟩, hLL_eps⟩ := llObjConvergence_iff.mp hLL
  have hmemB : ∀ K, ySeq K x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
    fun K ↦ mem_closedBall_zero_iff.mpr (hR K x hx)
  obtain ⟨yBar, _, φ, hφ, hyBar_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).tendsto_subseq hmemB
  have hyBarY : yBar ∈ Y :=
    hY.mem_of_tendsto hyBar_lim (Filter.Eventually.of_forall fun j ↦ hyY (φ j) x hx)
  have hf_cont : Continuous (f x) := continuous_apply_of_continuousOn_prod_univ hf hx
  have hf_lim : Tendsto (fun j ↦ f x (ySeq (φ j) x)) atTop (𝓝 (f x yBar)) :=
    (hf_cont.tendsto yBar).comp hyBar_lim
  have hle_opt : f x yBar ≤ lowerOptVal f x := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := hLL_eps ε hε
    have hev : ∀ᶠ j in atTop, f x (ySeq (φ j) x) ≤ lowerOptVal f x + ε := by
      filter_upwards [hφ.tendsto_atTop (eventually_gt_atTop k₀)] with j hj
      linarith [hk₀ (φ j) hj x hx]
    exact le_of_tendsto hf_lim hev
  have hyBarS : yBar ∈ lowerSolSet f x := by
    rw [mem_lowerSolSet_iff_eq_lowerOptVal (hbdd_f x hx)]
    exact le_antisymm hle_opt (lowerOptVal_le (hbdd_f x hx) yBar)
  exact ⟨yBar, hyBarY, hyBarS⟩

/-! ### Core subsequential lower-bound lemma (Theorems 1 and 2 shared argument) -/

/-- Along any subsequence `x_{φ(l)} → x̄ ∈ X`, under `IsClosed Y`, continuity of `F` and `f` on
`X × ℝ^m`, lower boundedness, `y_K(x) ∈ Y`, and `LLObjConvergence`, the sequence
`y_{φ(l)}(x_{φ(l)})` admits a further subsequence converging to some `ȳ ∈ Y ∩ S(x̄)` along which
`φ(x̄) ≤ φ_{φ(ψ(m))}(x_{φ(ψ(m))}) + ε` holds eventually for every `ε > 0`. -/
theorem subseq_optimisticVal_le_approxVal {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M₀ : ℝ}
    (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y)
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hLL : LLObjConvergence X f ySeq)
    (hφ : StrictMono φ)
    (hxSeq : ∀ l, xSeq (φ l) ∈ X)
    (hxBar : xBar ∈ X)
    (htendsto : Tendsto (fun l ↦ xSeq (φ l)) atTop (𝓝 xBar)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ yBar ∈ Y ∩ lowerSolSet f xBar,
        Tendsto (fun m ↦ ySeq (φ (ψ m)) (xSeq (φ (ψ m)))) atTop (𝓝 yBar) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
          optimisticVal Y F f xBar ≤
            approxVal F ySeq (φ (ψ m)) (xSeq (φ (ψ m))) + ε := by
  obtain ⟨⟨R, hR⟩, hLL_eps⟩ := llObjConvergence_iff.mp hLL
  have hmemB : ∀ l, ySeq (φ l) (xSeq (φ l)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
    fun l ↦ mem_closedBall_zero_iff.mpr (hR (φ l) (xSeq (φ l)) (hxSeq l))
  obtain ⟨yBar, _, ψ, hψ, hyBar_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).tendsto_subseq hmemB
  set K_m : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hKm : StrictMono K_m := hφ.comp hψ
  have hxKm : ∀ m, xSeq (K_m m) ∈ X := fun m ↦ hxSeq (ψ m)
  have hx_lim : Tendsto (fun m ↦ xSeq (K_m m)) atTop (𝓝 xBar) :=
    htendsto.comp hψ.tendsto_atTop
  have hyBarY : yBar ∈ Y :=
    hY.mem_of_tendsto hyBar_lim
      (Filter.Eventually.of_forall fun m ↦ hyY (K_m m) (xSeq (K_m m)) (hxKm m))
  have hpair_within : Tendsto (fun m ↦ (xSeq (K_m m), ySeq (K_m m) (xSeq (K_m m))))
      atTop (𝓝[X ×ˢ Set.univ] (xBar, yBar)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_lim.prodMk_nhds hyBar_lim,
      Filter.Eventually.of_forall fun m ↦ ⟨hxKm m, trivial⟩⟩
  have hf_lim : Tendsto (fun m ↦ f (xSeq (K_m m)) (ySeq (K_m m) (xSeq (K_m m))))
      atTop (𝓝 (f xBar yBar)) :=
    (hf (xBar, yBar) ⟨hxBar, trivial⟩).tendsto.comp hpair_within
  have hF_lim : Tendsto (fun m ↦ F (xSeq (K_m m)) (ySeq (K_m m) (xSeq (K_m m))))
      atTop (𝓝 (F xBar yBar)) :=
    (hF (xBar, yBar) ⟨hxBar, trivial⟩).tendsto.comp hpair_within
  have husc := upperSemicontinuousOn_lowerOptVal hf hbdd_f
  have hx_within : Tendsto (fun m ↦ xSeq (K_m m)) atTop (𝓝[X] xBar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Filter.Eventually.of_forall hxKm⟩
  have hyBarS : yBar ∈ lowerSolSet f xBar := by
    rw [mem_lowerSolSet_iff_eq_lowerOptVal (hbdd_f xBar hxBar)]
    refine le_antisymm ?_ (lowerOptVal_le (hbdd_f xBar hxBar) yBar)
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨k₀, hk₀⟩ := hLL_eps (δ / 2) (half_pos hδ)
    have hev_ll : ∀ᶠ m in atTop,
        f (xSeq (K_m m)) (ySeq (K_m m) (xSeq (K_m m))) -
          lowerOptVal f (xSeq (K_m m)) ≤ δ / 2 := by
      filter_upwards [hKm.tendsto_atTop (eventually_gt_atTop k₀)] with m hm
      exact hk₀ (K_m m) hm (xSeq (K_m m)) (hxKm m)
    have hev_usc : ∀ᶠ m in atTop,
        lowerOptVal f (xSeq (K_m m)) < lowerOptVal f xBar + δ / 2 :=
      hx_within.eventually (husc xBar hxBar (lowerOptVal f xBar + δ / 2) (by linarith))
    have hev_tot : ∀ᶠ m in atTop,
        f (xSeq (K_m m)) (ySeq (K_m m) (xSeq (K_m m))) ≤ lowerOptVal f xBar + δ := by
      filter_upwards [hev_ll, hev_usc] with m h1 h2
      linarith
    exact le_of_tendsto hf_lim hev_tot
  refine ⟨ψ, hψ, yBar, ⟨hyBarY, hyBarS⟩, hyBar_lim, fun ε hε ↦ ?_⟩
  have hopt_le : optimisticVal Y F f xBar ≤ F xBar yBar :=
    optimisticVal_le (bddBelow_image_inter_lowerSolSet (hbdd_F xBar hxBar)) hyBarY hyBarS
  have hev_F : ∀ᶠ m in atTop,
      F xBar yBar - ε < F (xSeq (K_m m)) (ySeq (K_m m) (xSeq (K_m m))) :=
    hF_lim.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev_F] with m hm
  rw [approxVal_apply]
  linarith

/-! ### Global minimum and infimum convergence (``) -/

/-- If `x_K ∈ X` is an `ε_K`-global minimizer of `φ_K` on closed `X` with `ε_K → 0`, then under
the upper- and lower-level objective convergence properties, every cluster point `x̄` of `{x_K}`
lies in `X` and globally minimizes `φ` on `X`. -/
theorem thm_general_clusterPt {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M₀ : ℝ}
    (hX : IsClosed X) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y)
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hUL : ULObjConvergence X Y F f ySeq)
    (hLL : LLObjConvergence X f ySeq)
    (hxSeq : ∀ K, xSeq K ∈ X)
    (heps_min : ∀ K, ∀ x ∈ X, approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0))
    (hclus : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧ IsMinOn (optimisticVal Y F f) X xBar := by
  obtain ⟨φ, hφ, hx_lim⟩ := hclus.tendsto_subseq
  have hxBar : xBar ∈ X :=
    hX.mem_of_tendsto hx_lim (Filter.Eventually.of_forall fun l ↦ hxSeq (φ l))
  obtain ⟨ψ, hψ, _, _, _, hlow⟩ := subseq_optimisticVal_le_approxVal
    hY hF hf hbdd_f hbdd_F hyY hLL hφ (fun l ↦ hxSeq (φ l)) hxBar hx_lim
  refine ⟨hxBar, isMinOn_iff.mpr fun x hx ↦ ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hKm : StrictMono (fun m ↦ φ (ψ m)) := hφ.comp hψ
  have hrhs_lim : Tendsto
      (fun m ↦ approxVal F ySeq (φ (ψ m)) x + εSeq (φ (ψ m)) + ε)
      atTop (𝓝 (optimisticVal Y F f x + ε)) := by
    have h1 := (ulObjConvergence_iff.mp hUL x hx).comp hKm.tendsto_atTop
    have h2 := heps.comp hKm.tendsto_atTop
    simpa [add_zero] using (h1.add h2).add_const ε
  have hev : ∀ᶠ m in atTop,
      optimisticVal Y F f xBar ≤ approxVal F ySeq (φ (ψ m)) x + εSeq (φ (ψ m)) + ε := by
    filter_upwards [hlow ε hε] with m hm
    linarith [heps_min (φ (ψ m)) x hx]
  exact ge_of_tendsto hrhs_lim hev

/-- When `X` is nonempty and compact, under the upper- and lower-level objective convergence
properties, `inf_{x ∈ X} φ_K(x) → inf_{x ∈ X} φ(x)` as `K → ∞`. -/
theorem thm_general_inf {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {M₀ : ℝ}
    (hX : IsCompact X) (hXne : X.Nonempty) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y)
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hUL : ULObjConvergence X Y F f ySeq)
    (hLL : LLObjConvergence X f ySeq) :
    Tendsto (fun K ↦ sInf (approxVal F ySeq K '' X))
      atTop (𝓝 (sInf (optimisticVal Y F f '' X))) := by
  set I_approx : ℕ → ℝ := fun K ↦ sInf (approxVal F ySeq K '' X)
  set I_opt : ℝ := sInf (optimisticVal Y F f '' X)
  have hne_inter : ∀ x ∈ X, (Y ∩ lowerSolSet f x).Nonempty :=
    fun x hx ↦ nonempty_inter_lowerSolSet_of_llObjConvergence hY hf hbdd_f hyY hLL hx
  have hbdd_opt : BddBelow (optimisticVal Y F f '' X) :=
    bddBelow_image_optimisticVal hne_inter hbdd_F
  have hbdd_app : ∀ K, BddBelow (approxVal F ySeq K '' X) :=
    fun K ↦ bddBelow_image_approxVal (hyY K) hbdd_F
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h_upper : ∀ᶠ K in atTop, I_approx K < I_opt + δ := by
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ :=
      exists_lt_of_csInf_lt (hXne.image (optimisticVal Y F f))
        (lt_add_of_pos_right I_opt (half_pos hδ))
    have hev := (ulObjConvergence_iff.mp hUL x₀ hx₀).eventually
      (gt_mem_nhds (lt_add_of_pos_right (optimisticVal Y F f x₀) (half_pos hδ)))
    filter_upwards [hev] with K hK
    have hle : I_approx K ≤ approxVal F ySeq K x₀ :=
      csInf_le (hbdd_app K) ⟨x₀, hx₀, rfl⟩
    linarith
  have h_lower : ∀ᶠ K in atTop, I_opt - δ < I_approx K := by
    by_contra hnot
    have hfreq : ∃ᶠ K in atTop, I_approx K ≤ I_opt - δ := by
      simpa [not_lt] using Filter.not_eventually.mp hnot
    obtain ⟨φ, hφ, hφ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hex_z : ∀ K : ℕ, ∃ z ∈ X,
        approxVal F ySeq K z < I_approx K + 1 / ((K : ℝ) + 1) := by
      intro K
      have hpos : 0 < 1 / ((K : ℝ) + 1) := by positivity
      obtain ⟨_, ⟨z, hz, rfl⟩, hz_lt⟩ :=
        exists_lt_of_csInf_lt (hXne.image (approxVal F ySeq K))
          (lt_add_of_pos_right (I_approx K) hpos)
      exact ⟨z, hz, hz_lt⟩
    choose z hzX hz_lt using hex_z
    obtain ⟨xBar, hxBar, θ, hθ, hz_lim⟩ := hX.tendsto_subseq (fun l ↦ hzX (φ l))
    obtain ⟨ψ, hψ, _, _, _, hlow⟩ := subseq_optimisticVal_le_approxVal
      hY hF hf hbdd_f hbdd_F hyY hLL (hφ.comp hθ)
      (fun l ↦ hzX (φ (θ l))) hxBar hz_lim
    set K_m : ℕ → ℕ := fun m ↦ φ (θ (ψ m))
    have hKm : StrictMono K_m := (hφ.comp hθ).comp hψ
    have hinv_lim : Tendsto (fun m ↦ 1 / ((K_m m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hKm.tendsto_atTop
    have hev1 := hlow (δ / 3) (by positivity)
    have hev2 := hinv_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
    obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
    have hI_le_xBar : I_opt ≤ optimisticVal Y F f xBar :=
      csInf_le hbdd_opt ⟨xBar, hxBar, rfl⟩
    have h_zK := hz_lt (K_m m)
    have h_IK := hφ_le (θ (ψ m))
    dsimp only [Function.comp_apply, K_m] at hm1 h_zK
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_upper
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h_lower
  refine ⟨max N₁ N₂, fun K hK ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ K ((le_max_right N₁ N₂).trans hK)],
    by linarith [hN₁ K ((le_max_left N₁ N₂).trans hK)]⟩

/-- Global cluster-point optimality and infimum convergence packaged jointly under `Assumption1`
and compactness of nonempty `X`. -/
theorem thm_general {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    {L_F L_f M₀ : ℝ}
    (hA1 : Assumption1 X F f L_F L_f M₀)
    (hX : IsCompact X) (hXne : X.Nonempty) (hY : IsClosed Y)
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hUL : ULObjConvergence X Y F f ySeq)
    (hLL : LLObjConvergence X f ySeq)
    (hxSeq : ∀ K, xSeq K ∈ X)
    (heps_min : ∀ K, ∀ x ∈ X, approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0)) :
    (∀ xBar, MapClusterPt xBar atTop xSeq →
      xBar ∈ X ∧ IsMinOn (optimisticVal Y F f) X xBar) ∧
    Tendsto (fun K ↦ sInf (approxVal F ySeq K '' X))
      atTop (𝓝 (sInf (optimisticVal Y F f '' X))) := by
  have hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y :=
    fun x hx y _ ↦ hA1.lower_bound_F hx y
  exact ⟨fun xBar hclus ↦ thm_general_clusterPt hX.isClosed hY
      hA1.continuousOn_F hA1.continuousOn_f hbdd_f hbdd_F hyY hUL hLL hxSeq heps_min heps hclus,
    thm_general_inf hX hXne hY hA1.continuousOn_F hA1.continuousOn_f hbdd_f hbdd_F hyY hUL hLL⟩

/-! ### Local minimum convergence (``) and counterexample without `ε_K → 0` -/

/-- If `x_K ∈ X` is a local `ε_K`-minimizer of `φ_K` on `Metric.ball (x_K) δ ∩ X` with uniform
radius `δ > 0` and `ε_K → 0`, then every cluster point `x̄` of `{x_K}` lies in `X` and minimizes
`φ` on `Metric.ball x̄ (δ / 2) ∩ X`. -/
theorem thm_local {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M₀ δ : ℝ}
    (hX : IsClosed X) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y)
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hUL : ULObjConvergence X Y F f ySeq)
    (hLL : LLObjConvergence X f ySeq)
    (hxSeq : ∀ K, xSeq K ∈ X)
    (hδ : 0 < δ)
    (heps_min : ∀ K, ∀ x ∈ Metric.ball (xSeq K) δ ∩ X,
      approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0))
    (hclus : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧
      ∀ x ∈ Metric.ball xBar (δ / 2) ∩ X,
        optimisticVal Y F f xBar ≤ optimisticVal Y F f x := by
  obtain ⟨φ, hφ, hx_lim⟩ := hclus.tendsto_subseq
  have hxBar : xBar ∈ X :=
    hX.mem_of_tendsto hx_lim (Filter.Eventually.of_forall fun l ↦ hxSeq (φ l))
  obtain ⟨ψ, hψ, _, _, _, hlow⟩ := subseq_optimisticVal_le_approxVal
    hY hF hf hbdd_f hbdd_F hyY hLL hφ (fun l ↦ hxSeq (φ l)) hxBar hx_lim
  have hKm : StrictMono (fun m ↦ φ (ψ m)) := hφ.comp hψ
  have hxKm_lim : Tendsto (fun m ↦ xSeq (φ (ψ m))) atTop (𝓝 xBar) :=
    hx_lim.comp hψ.tendsto_atTop
  have hev_ball : ∀ᶠ m in atTop, xSeq (φ (ψ m)) ∈ Metric.ball xBar (δ / 2) :=
    hxKm_lim.eventually (Metric.ball_mem_nhds xBar (half_pos hδ))
  refine ⟨hxBar, fun x ⟨hxB, hxX⟩ ↦ ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hrhs_lim : Tendsto
      (fun m ↦ approxVal F ySeq (φ (ψ m)) x + εSeq (φ (ψ m)) + ε)
      atTop (𝓝 (optimisticVal Y F f x + ε)) := by
    have h1 := (ulObjConvergence_iff.mp hUL x hxX).comp hKm.tendsto_atTop
    have h2 := heps.comp hKm.tendsto_atTop
    simpa [add_zero] using (h1.add h2).add_const ε
  have hev : ∀ᶠ m in atTop,
      optimisticVal Y F f xBar ≤ approxVal F ySeq (φ (ψ m)) x + εSeq (φ (ψ m)) + ε := by
    filter_upwards [hlow ε hε, hev_ball] with m hm hmB
    have hx_in_Km : x ∈ Metric.ball (xSeq (φ (ψ m))) δ ∩ X := by
      refine ⟨Metric.mem_ball.mpr ?_, hxX⟩
      have h1 : dist x xBar < δ / 2 := Metric.mem_ball.mp hxB
      have h2 : dist xBar (xSeq (φ (ψ m))) < δ / 2 := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hmB
      linarith [dist_triangle x xBar (xSeq (φ (ψ m)))]
    linarith [heps_min (φ (ψ m)) x hx_in_Km]
  exact ge_of_tendsto hrhs_lim hev

/-- Closed-ball variant of local minimizer convergence: if uniform-radius `ε_K`-optimality holds
on `Metric.closedBall (x_K) δ ∩ X` with `δ > 0` and `ε_K → 0`, then every cluster point `x̄`
minimizes `φ` on `Metric.closedBall x̄ (δ / 3) ∩ X`. -/
theorem thm_local_closedBall {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M₀ δ : ℝ}
    (hX : IsClosed X) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y)
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hUL : ULObjConvergence X Y F f ySeq)
    (hLL : LLObjConvergence X f ySeq)
    (hxSeq : ∀ K, xSeq K ∈ X)
    (hδ : 0 < δ)
    (heps_min : ∀ K, ∀ x ∈ Metric.closedBall (xSeq K) δ ∩ X,
      approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0))
    (hclus : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧
      ∀ x ∈ Metric.closedBall xBar (δ / 3) ∩ X,
        optimisticVal Y F f xBar ≤ optimisticVal Y F f x := by
  have heps_open : ∀ K, ∀ x ∈ Metric.ball (xSeq K) δ ∩ X,
      approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K :=
    fun K x ⟨hxB, hxX⟩ ↦ heps_min K x ⟨Metric.ball_subset_closedBall hxB, hxX⟩
  obtain ⟨hxBar, hmin⟩ := thm_local hX hY hF hf hbdd_f hbdd_F hyY hUL hLL hxSeq hδ
    heps_open heps hclus
  refine ⟨hxBar, fun x ⟨hxCB, hxX⟩ ↦ hmin x ⟨?_, hxX⟩⟩
  rw [Metric.mem_ball]
  have hle : dist x xBar ≤ δ / 3 := Metric.mem_closedBall.mp hxCB
  linarith

/-- Existential-radius and `IsLocalMinOn` corollary of `thm_local`. -/
theorem thm_local_exists_radius {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M₀ δ : ℝ}
    (hX : IsClosed X) (hY : IsClosed Y)
    (hF : ContinuousOn (Function.uncurry F) (X ×ˢ Set.univ))
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Set.univ))
    (hbdd_f : ∀ x ∈ X, BddBelow (Set.range (f x)))
    (hbdd_F : ∀ x ∈ X, ∀ y ∈ Y, M₀ ≤ F x y)
    (hyY : ∀ K, ∀ x ∈ X, ySeq K x ∈ Y)
    (hUL : ULObjConvergence X Y F f ySeq)
    (hLL : LLObjConvergence X f ySeq)
    (hxSeq : ∀ K, xSeq K ∈ X)
    (hδ : 0 < δ)
    (heps_min : ∀ K, ∀ x ∈ Metric.ball (xSeq K) δ ∩ X,
      approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K)
    (heps : Tendsto εSeq atTop (𝓝 0))
    (hclus : MapClusterPt xBar atTop xSeq) :
    xBar ∈ X ∧
      (∃ δ' > 0, ∀ x ∈ Metric.ball xBar δ' ∩ X,
        optimisticVal Y F f xBar ≤ optimisticVal Y F f x) ∧
      IsLocalMinOn (optimisticVal Y F f) X xBar := by
  obtain ⟨hxBar, hmin⟩ := thm_local hX hY hF hf hbdd_f hbdd_F hyY hUL hLL hxSeq hδ
    heps_min heps hclus
  refine ⟨hxBar, ⟨δ / 2, half_pos hδ, hmin⟩, ?_⟩
  have hmem : Metric.ball xBar (δ / 2) ∩ X ∈ 𝓝[X] xBar :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds xBar (half_pos hδ)))
      self_mem_nhdsWithin
  filter_upwards [hmem] with x hx
  exact hmin x hx

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` demonstrating that local `ε_K`-minimizer
cluster-point optimality fails when `ε_K → 0` is omitted: for `X = Y = closedBall 0 1`,
`F(x, y) = ‖x‖^2 / 2`, `f(x, y) = ‖y‖^2 / 2`, `y_K(x) = 0`, `x_K = 1`, `δ = 1`, and `ε_K = 1`,
compactness, convexity, `Assumption1`, `ULObjConvergence`, `LLObjConvergence`, and uniform local
`ε_K`-optimality (for both open and closed balls) all hold, yet `x̄ = 1` is not a local minimizer
of `φ(x) = ‖x‖^2 / 2` on `X`. -/
theorem thm_local_counterexample_without_eps_tendsto_zero :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x _ ↦ 1 / 2 * ‖x‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ y ↦ 1 / 2 * ‖y‖ ^ 2
    let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ 0
    let xOne : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ xOne
    let εSeq : ℕ → ℝ := fun _ ↦ 1
    (IsCompact X ∧ Convex ℝ X ∧ IsCompact Y ∧ Convex ℝ Y) ∧
    Assumption1 X F f 1 1 0 ∧
    (ULObjConvergence X Y F f ySeq ∧ LLObjConvergence X f ySeq) ∧
    ((∀ K, xSeq K ∈ X) ∧
      (∀ K, ∀ x ∈ Metric.ball (xSeq K) 1 ∩ X,
        approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K) ∧
      (∀ K, ∀ x ∈ Metric.closedBall (xSeq K) 1 ∩ X,
        approxVal F ySeq K (xSeq K) ≤ approxVal F ySeq K x + εSeq K)) ∧
    MapClusterPt xOne atTop xSeq ∧
    ¬ ∃ δ' > 0, ∀ x ∈ Metric.ball xOne δ' ∩ X,
        optimisticVal Y F f xOne ≤ optimisticVal Y F f x := by
  intro X Y F f ySeq xOne xSeq εSeq
  have hnorm_xOne : ‖xOne‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [xOne]
  have hgrad_F : ∀ x y : EuclideanSpace ℝ (Fin 1), gradient (F x) y = 0 := by
    intro x y
    have hfd : HasFDerivAt (F x) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) y :=
      hasFDerivAt_const (1 / 2 * ‖x‖ ^ 2) y
    have hgrad : HasGradientAt (F x) 0 y := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact hfd
    exact hgrad.gradient
  have hhalf_eq : ∀ x : EuclideanSpace ℝ (Fin 1), f x = fun y ↦ ‖y‖ ^ 2 / 2 := by
    intro x; ext y; ring
  have hgrad_f : ∀ x y : EuclideanSpace ℝ (Fin 1), gradient (f x) y = y := by
    intro x y
    rw [hhalf_eq x]
    have hfd := (TauCeti.hasLipschitzGrad_half_norm_sq
      (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt y
    have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 / 2) y y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp
    exact hgrad.gradient
  have hconv_f : ∀ x : EuclideanSpace ℝ (Fin 1), ConvexOn ℝ Set.univ (f x) := by
    intro x
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have htri : ‖a • y₁ + b • y₂‖ ≤ a * ‖y₁‖ + b * ‖y₂‖ := by
      calc ‖a • y₁ + b • y₂‖
          ≤ ‖a • y₁‖ + ‖b • y₂‖ := norm_add_le _ _
        _ = a * ‖y₁‖ + b * ‖y₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • y₁ + b • y₂‖ ^ 2 ≤ (a * ‖y₁‖ + b * ‖y₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖y₁‖ + b * ‖y₂‖) ^ 2 ≤ a * ‖y₁‖ ^ 2 + b * ‖y₂‖ ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      have hdiff : a * ‖y₁‖ ^ 2 + (1 - a) * ‖y₂‖ ^ 2 -
          (a * ‖y₁‖ + (1 - a) * ‖y₂‖) ^ 2 =
          a * (1 - a) * (‖y₁‖ - ‖y₂‖) ^ 2 := by ring
      have hnn : 0 ≤ a * (1 - a) * (‖y₁‖ - ‖y₂‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
      linarith
    linarith
  have hsol_f : ∀ x : EuclideanSpace ℝ (Fin 1), lowerSolSet f x = {0} := by
    intro x
    ext y
    simp only [mem_lowerSolSet_iff, mem_singleton_iff, f]
    constructor
    · intro hy
      have h0 := hy 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at h0
      have hsq0 : ‖y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · rintro rfl y'
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  have hopt_val : ∀ x : EuclideanSpace ℝ (Fin 1),
      optimisticVal Y F f x = 1 / 2 * ‖x‖ ^ 2 := by
    intro x
    have h0Y : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Y :=
      Metric.mem_closedBall_self zero_le_one
    have hinter : Y ∩ lowerSolSet f x = {0} := by
      rw [hsol_f x]
      ext y
      simp [h0Y]
    rw [optimisticVal_def, hinter, image_singleton, csInf_singleton]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
      isCompact_closedBall 0 1, convex_closedBall 0 1⟩
  · rw [assumption1_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)).continuousOn
    · have hfn : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          gradient (F p.1) p.2) = fun _ ↦ 0 := by ext p i; simp [hgrad_F]
      rw [hfn]
      exact continuousOn_const
    · exact (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2)).continuousOn
    · have hfn : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          gradient (f p.1) p.2) = Prod.snd := by ext p i; simp [hgrad_f]
      rw [hfn]
      exact continuous_snd.continuousOn
    · intro x _
      rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨zero_le_one, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
      · rw [hgrad_F x y, map_zero]
        exact hasFDerivAt_const (1 / 2 * ‖x‖ ^ 2) y
      · simp [hgrad_F]
    · intro x _
      exact convexOn_const (1 / 2 * ‖x‖ ^ 2) convex_univ
    · intro x _ y
      dsimp only [F]
      positivity
    · intro x _
      have hg_eq : gradient (f x) = id := funext (hgrad_f x)
      rw [hg_eq, hhalf_eq x]
      exact TauCeti.hasLipschitzGrad_half_norm_sq
    · intro x _
      exact hconv_f x
  · constructor
    · rw [ulObjConvergence_iff]
      intro x _
      simp only [approxVal_apply, ySeq, F, hopt_val x]
      exact tendsto_const_nhds
    · rw [llObjConvergence_iff]
      refine ⟨⟨0, fun _ _ _ ↦ by simp [ySeq]⟩, fun ε hε ↦ ⟨0, fun _ _ x _ ↦ ?_⟩⟩
      have h0S : (0 : EuclideanSpace ℝ (Fin 1)) ∈ lowerSolSet f x := by
        rw [hsol_f x]; rfl
      rw [← eq_lowerOptVal_of_mem_lowerSolSet h0S]
      simp [ySeq, hε.le]
  · refine ⟨fun _ ↦ ?_, fun _ x _ ↦ ?_, fun _ x _ ↦ ?_⟩
    · simp [X, xSeq, Metric.mem_closedBall, hnorm_xOne]
    · simp only [approxVal_apply, xSeq, ySeq, εSeq, F, hnorm_xOne, one_pow, mul_one]
      have hnn : 0 ≤ 1 / 2 * ‖x‖ ^ 2 := by positivity
      linarith
    · simp only [approxVal_apply, xSeq, ySeq, εSeq, F, hnorm_xOne, one_pow, mul_one]
      have hnn : 0 ≤ 1 / 2 * ‖x‖ ^ 2 := by positivity
      linarith
  · exact tendsto_const_nhds.mapClusterPt
  · rintro ⟨δ', hδ', hmin⟩
    set t : ℝ := max (1 - δ' / 2) 0
    have ht_nonneg : 0 ≤ t := le_max_right _ _
    have ht_lt_one : t < 1 := max_lt (by linarith) zero_lt_one
    have h1_sub_t : 1 - t ≤ δ' / 2 := by
      have : 1 - δ' / 2 ≤ t := le_max_left _ _
      linarith
    set xTest : EuclideanSpace ℝ (Fin 1) := t • xOne
    have hxTest_norm : ‖xTest‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, hnorm_xOne, mul_one]
    have hxTest_X : xTest ∈ X := by
      simp [X, Metric.mem_closedBall, hxTest_norm, ht_lt_one.le]
    have hxTest_B : xTest ∈ Metric.ball xOne δ' := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : xTest - xOne = (t - 1) • xOne := by
        simp [xTest, sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hnorm_xOne, mul_one,
        abs_of_neg (by linarith), neg_sub]
      linarith
    have hle := hmin xTest ⟨hxTest_B, hxTest_X⟩
    rw [hopt_val xOne, hopt_val xTest, hnorm_xOne, hxTest_norm] at hle
    have ht_sq : t ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ ht_lt_one ht_nonneg (by decide)
    linarith

end Papers.arxiv_2102_07976
