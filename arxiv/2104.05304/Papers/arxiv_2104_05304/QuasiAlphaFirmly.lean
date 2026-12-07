module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, Gabriele Steidl, "On
   α-Firmly Nonexpansive Operators in r-Uniformly Convex Spaces", arXiv:2104.05304v3,
   https://arxiv.org/abs/2104.05304, DOI: https://doi.org/10.1007/s00025-021-01481-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.PowerUniformConvexity
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Papers.arxiv_2104_05304.Defs

import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
import PaperLib.Analysis.NormedSpace.LpPowerConvexity
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Quasi $\alpha$-Firmly Nonexpansive Operators (`arXiv:2104.05304v3`)

This module formalizes Section 4 of Arian Bërdëllima and Gabriele Steidl,
*On $\alpha$-Firmly Nonexpansive Operators in $r$-Uniformly Convex Spaces* (`arXiv:2104.05304v3`),
together with real-carrier counterexamples and sharp repairs for the final sentence of
Proposition 3.3 and the zero-weight boundary case of
Proposition 4.2, proved under standard Lean axioms:

1. **Lemma 4.1**: for any quasi nonexpansive operator `T : X → X`
   (`IsQuasiNonexpansiveWithFix T`), `Function.fixedPoints T` is nonempty and closed on any normed
   group, and convex on any strictly convex (in particular, $r$-uniformly convex) real normed
   space; finite compositions remain nonexpansive toward common fixed points.
2. **Proposition 4.2**: for quasi $\alpha_i$-firmly
   nonexpansive operators `Ts : Fin n → X → X` with `(⋂ i, Function.fixedPoints (Ts i)).Nonempty`,
   `Function.fixedPoints (operatorFinComp Ts) = ⋂ i, Function.fixedPoints (Ts i)`, while for
   `S = operatorConvComb Finset.univ w Ts` (`w i ∈ [0, 1]`, `∑ i, w i = 1`) the sharp identity is
   `Function.fixedPoints S = ⋂ (i : Fin n) (_ : 0 < w i), Function.fixedPoints (Ts i)` (reducing to
   `⋂ i, Function.fixedPoints (Ts i)` when `w i ∈ (0, 1]`, with a `w = ![1, 0]` counterexample).
3. **Proposition 4.3 & Proposition 3.3 final sentence**:
   counterexamples on `ℝ` when `⋂ i, Fix (Ts i) = ∅`, and closure of quasi $\alpha$-firmly
   nonexpansive operators under convex combinations (`α_max`) and compositions
   (`(1 + (1 - α_max) / (n ^ (r - 1) * α_max))⁻¹`) when `(⋂ i, Fix (Ts i)).Nonempty`.

## Main declarations

* `Papers.arxiv_2104_05304.IsQuasiNonexpansiveWithFix.isClosed_fixedPoints`,
  `Papers.arxiv_2104_05304.IsQuasiNonexpansiveWithFix.convex_fixedPoints`,
  `Papers.arxiv_2104_05304.IsQuasiNonexpansiveWithFix.nonempty_isClosed_convex_fixedPoints`,
  `Papers.arxiv_2104_05304.IsQuasiAlphaFirmlyNonexpansive.nonempty_isClosed_convex_fixedPoints`,
  `Papers.arxiv_2104_05304.norm_operatorFinComp_sub_le_of_mem_iInter_fixedPoints`.
* `Papers.arxiv_2104_05304.fixedPoints_operatorFinComp_eq_iInter`,
  `Papers.arxiv_2104_05304.nonempty_isClosed_convex_fixedPoints_operatorFinComp`,
  `Papers.arxiv_2104_05304.fixedPoints_operatorConvComb_ne_iInter_counterexample`,
  `Papers.arxiv_2104_05304.fixedPoints_operatorConvComb_eq_biInter_pos`,
  `Papers.arxiv_2104_05304.fixedPoints_operatorConvComb_eq_iInter`,
  `Papers.arxiv_2104_05304.nonempty_isClosed_convex_fixedPoints_operatorConvComb`.
* `Papers.arxiv_2104_05304.not_isQuasiAlphaFirmlyNonexpansive_operatorConvComb_counterexample`,
  `Papers.arxiv_2104_05304.not_isQuasiAlphaFirmlyNonexpansive_operatorFinComp_counterexample`,
  `Papers.arxiv_2104_05304.isQuasiAlphaFirmlyNonexpansive_operatorConvComb`,
  `Papers.arxiv_2104_05304.isQuasiAlphaFirmlyNonexpansive_operatorFinComp`.

## Source correspondence

* `fne_Berdellima--Steidl.tex`:
  - Lemma 4.1 (`\label{l:fixedpointset}`, lines 611–632), Proposition 4.2
    (`\label{p:fixedpointset-compositions}`, lines 637–689), Proposition 3.3 final sentence
    (line 409), and Proposition 4.3 (`\label{p:calculus-quasi}`, lines 694–705).

## Formalization Notes

* Proposition 3.3 (`fne_Berdellima--Steidl.tex:409`): without $\bigcap_{i=1}^n \mathrm{Fix}\,T_i
  \neq \emptyset$, convex combinations and compositions of quasi $\alpha$-firmly nonexpansive
  operators can have empty fixed-point set
  (`not_isQuasiAlphaFirmlyNonexpansive_operatorConvComb_counterexample`,
  `not_isQuasiAlphaFirmlyNonexpansive_operatorFinComp_counterexample`); Proposition 4.3 supplies the
  sharp nonempty-intersection hypothesis.
* Proposition 4.2 (`fne_Berdellima--Steidl.tex:639-642,686-688`): when some $w_i = 0$,
  $\mathrm{Fix}\,S$ equals $\bigcap_{w_i > 0} \mathrm{Fix}\,T_i$
  (`fixedPoints_operatorConvComb_eq_biInter_pos`) rather than $\bigcap_{i=1}^n \mathrm{Fix}\,T_i$
  (`fixedPoints_operatorConvComb_ne_iInter_counterexample`), coinciding with
  $\bigcap_{i=1}^n \mathrm{Fix}\,T_i$ when $w_i \in (0, 1]$
  (`fixedPoints_operatorConvComb_eq_iInter`).
-/

public section

namespace Papers.arxiv_2104_05304

open Filter NormedSpace Real Set
open scoped Topology

/-! ### Lemma 4.1: Structure of the fixed-point set of a quasi nonexpansive operator -/

section FixedPointSet

/-- Lemma 4.1 (nonemptiness): the fixed-point set of a quasi nonexpansive operator is nonempty. -/
theorem IsQuasiNonexpansiveWithFix.fixedPoints_nonempty {X : Type*} [SeminormedAddCommGroup X]
    {T : X → X} (hT : IsQuasiNonexpansiveWithFix T) :
    (Function.fixedPoints T).Nonempty :=
  (isQuasiNonexpansiveWithFix_iff.mp hT).1

/-- Lemma 4.1 (closedness): on any normed group, the fixed-point set of a quasi nonexpansive
operator is closed (`0 ≤ ‖T x - x‖ ≤ ‖T x - x_n‖ + ‖x_n - x‖ ≤ 2 ‖x_n - x‖ → 0`). -/
theorem IsQuasiNonexpansiveWithFix.isClosed_fixedPoints {X : Type*} [NormedAddCommGroup X]
    {T : X → X} (hT : IsQuasiNonexpansiveWithFix T) :
    IsClosed (Function.fixedPoints T) := by
  have hineq := (isQuasiNonexpansiveWithFix_iff.mp hT).2
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  have h2_zero : Tendsto (fun n : ℕ ↦ 2 * ‖u n - x‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul (2 : ℝ)
  have hbound : ∀ n : ℕ, ‖T x - x‖ ≤ 2 * ‖u n - x‖ := fun n ↦
    calc ‖T x - x‖ = ‖(T x - u n) + (u n - x)‖ := by abel_nf
      _ ≤ ‖T x - u n‖ + ‖u n - x‖ := norm_add_le _ _
      _ ≤ ‖x - u n‖ + ‖u n - x‖ := add_le_add (hineq x (u n) (hu n)) le_rfl
      _ = 2 * ‖u n - x‖ := by rw [norm_sub_rev x (u n), two_mul]
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds h2_zero (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Lemma 4.1 (convexity): on a strictly convex real normed space, the fixed-point set of a quasi
nonexpansive operator is convex. -/
theorem IsQuasiNonexpansiveWithFix.convex_fixedPoints {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [StrictConvexSpace ℝ X] {T : X → X} (hT : IsQuasiNonexpansiveWithFix T) :
    Convex ℝ (Function.fixedPoints T) := by
  rw [← fixedPointsOn_univ]
  refine convex_fixedPointsOn_of_norm_sub_le convex_univ fun x _ p hp ↦ ?_
  rw [fixedPointsOn_univ] at hp
  exact (isQuasiNonexpansiveWithFix_iff.mp hT).2 x p hp

/-- Lemma 4.1: on a strictly convex real normed space, `Function.fixedPoints T` is nonempty,
closed, and convex for every quasi nonexpansive operator `T`. -/
theorem IsQuasiNonexpansiveWithFix.nonempty_isClosed_convex_fixedPoints {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X] {T : X → X}
    (hT : IsQuasiNonexpansiveWithFix T) :
    (Function.fixedPoints T).Nonempty ∧
      IsClosed (Function.fixedPoints T) ∧ Convex ℝ (Function.fixedPoints T) :=
  ⟨hT.fixedPoints_nonempty, hT.isClosed_fixedPoints, hT.convex_fixedPoints⟩

/-- Lemma 4.1 ($r$-uniformly convex specialization): on an $r$-uniformly convex real normed space,
`Function.fixedPoints T` is nonempty, closed, and convex for every quasi nonexpansive operator
`T`. -/
theorem IsQuasiNonexpansiveWithFix.nonempty_isClosed_convex_fixedPoints_of_isRUniformConvexWith
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r c : ℝ}
    (hX : IsRUniformConvexWith X r c) {T : X → X} (hT : IsQuasiNonexpansiveWithFix T) :
    (Function.fixedPoints T).Nonempty ∧
      IsClosed (Function.fixedPoints T) ∧ Convex ℝ (Function.fixedPoints T) := by
  have : StrictConvexSpace ℝ X := hX.strictConvexSpace
  exact hT.nonempty_isClosed_convex_fixedPoints

/-- Every quasi $\alpha$-firmly nonexpansive operator on an $r$-uniformly convex real normed space
has a nonempty, closed, convex fixed-point set. -/
theorem IsQuasiAlphaFirmlyNonexpansive.nonempty_isClosed_convex_fixedPoints {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {r c α : ℝ}
    (hX : IsRUniformConvexWith X r c) {T : X → X}
    (hT : IsQuasiAlphaFirmlyNonexpansive r c α T) :
    (Function.fixedPoints T).Nonempty ∧
      IsClosed (Function.fixedPoints T) ∧ Convex ℝ (Function.fixedPoints T) := by
  obtain ⟨hr, hc, _⟩ := isRUniformConvexWith_iff.mp hX
  exact (hT.isQuasiNonexpansiveWithFix (by linarith) hc.le)
    |>.nonempty_isClosed_convex_fixedPoints_of_isRUniformConvexWith hX

/-- Finite composition of quasi nonexpansive operators is nonexpansive toward every common fixed
point `y ∈ ⋂ i, Function.fixedPoints (Ts i)`. -/
theorem norm_operatorFinComp_sub_le_of_mem_iInter_fixedPoints {X : Type*}
    [SeminormedAddCommGroup X] {n : ℕ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiNonexpansiveWithFix (Ts i)) (x : X) {y : X}
    (hy : y ∈ ⋂ i, Function.fixedPoints (Ts i)) :
    ‖operatorFinComp Ts x - y‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [operatorFinComp_succ_last, Function.comp_apply]
    have hy_all : ∀ i, y ∈ Function.fixedPoints (Ts i) := Set.mem_iInter.mp hy
    have hy_init : y ∈ ⋂ i : Fin n, Function.fixedPoints (Fin.init Ts i) :=
      Set.mem_iInter.mpr fun i ↦ hy_all i.castSucc
    have hlast := (isQuasiNonexpansiveWithFix_iff.mp (hT (Fin.last n))).2
      (operatorFinComp (Fin.init Ts) x) y (hy_all (Fin.last n))
    exact hlast.trans (ih (fun i ↦ hT i.castSucc) hy_init)

end FixedPointSet

/-! ### Proposition 4.2: Fixed-point sets of compositions and convex combinations -/

section FixedPointsCompositionsAndCombinations

private lemma norm_sum_smul_rpow_le {X ι : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Finset ι} {w : ι → ℝ} {r : ℝ} (hr : 1 ≤ r) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (v : ι → X) :
    ‖∑ i ∈ s, w i • v i‖ ^ r ≤ ∑ i ∈ s, w i * ‖v i‖ ^ r := by
  have hconv := (TauCeti.convexOn_norm_rpow (E := X) hr).map_sum_le hw0 hw1
    (fun i _ ↦ Set.mem_univ (v i))
  simpa only [smul_eq_mul] using hconv

/-- Proposition 4.2 (part 1, general `0 < r`, `0 < c` form): for finitely many quasi
$\alpha_i$-firmly nonexpansive operators with nonempty common fixed-point set, the fixed-point set
of `operatorFinComp Ts` equals `⋂ i, Function.fixedPoints (Ts i)`. -/
theorem fixedPoints_operatorFinComp_eq_iInter_of_pos {X : Type*} [NormedAddCommGroup X]
    {n : ℕ} {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {α : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    Function.fixedPoints (operatorFinComp Ts) = ⋂ i, Function.fixedPoints (Ts i) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    apply Set.Subset.antisymm
    · intro x hx
      rcases hinter with ⟨y, hy⟩
      have hy_all : ∀ i, y ∈ Function.fixedPoints (Ts i) := Set.mem_iInter.mp hy
      have hy_init : y ∈ ⋂ i : Fin n, Function.fixedPoints (Fin.init Ts i) :=
        Set.mem_iInter.mpr fun i ↦ hy_all i.castSucc
      have hih : Function.fixedPoints (operatorFinComp (Fin.init Ts)) =
          ⋂ i : Fin n, Function.fixedPoints (Fin.init Ts i) :=
        ih (Ts := Fin.init Ts) (fun i ↦ hT i.castSucc) ⟨y, hy_init⟩
      have hx_eq : Ts (Fin.last n) (operatorFinComp (Fin.init Ts) x) = x := by
        simpa only [operatorFinComp_succ_last, Function.comp_apply] using hx.eq
      have hmem_of_both (hx_init : x ∈ Function.fixedPoints (operatorFinComp (Fin.init Ts)))
          (hx_last : x ∈ Function.fixedPoints (Ts (Fin.last n))) :
          x ∈ ⋂ i : Fin (n + 1), Function.fixedPoints (Ts i) := by
        rw [hih] at hx_init
        exact Set.mem_iInter.mpr (Fin.lastCases hx_last fun i ↦ Set.mem_iInter.mp hx_init i)
      by_cases hcase1 : operatorFinComp (Fin.init Ts) x ∈ Function.fixedPoints (Ts (Fin.last n))
      · have h1 : Ts (Fin.last n) (operatorFinComp (Fin.init Ts) x) =
            operatorFinComp (Fin.init Ts) x := hcase1
        have hx_init : operatorFinComp (Fin.init Ts) x = x := h1.symm.trans hx_eq
        exact hmem_of_both hx_init
          (by change Ts (Fin.last n) x = x; nth_rw 1 [← hx_init]; exact hx_eq)
      · by_cases hcase2 : x ∈ Function.fixedPoints (operatorFinComp (Fin.init Ts))
        · have h2 : operatorFinComp (Fin.init Ts) x = x := hcase2
          exact hmem_of_both hcase2
            (by change Ts (Fin.last n) x = x; nth_rw 1 [← h2]; exact hx_eq)
        · exfalso
          have hnorm_pos :
              0 < ‖Ts (Fin.last n) (operatorFinComp (Fin.init Ts) x) -
                operatorFinComp (Fin.init Ts) x‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr hcase1)
          obtain ⟨hα_last, _, hineq_last⟩ :=
            isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt.mp (hT (Fin.last n))
          have hpen_pos :
              0 < c / 2 * ((1 - α (Fin.last n)) / α (Fin.last n)) *
                ‖Ts (Fin.last n) (operatorFinComp (Fin.init Ts) x) -
                  operatorFinComp (Fin.init Ts) x‖ ^ r :=
            mul_pos (mul_pos (half_pos hc) (div_pos (sub_pos.mpr hα_last.2) hα_last.1))
              (Real.rpow_pos_of_pos hnorm_pos r)
          have hstep := hineq_last (operatorFinComp (Fin.init Ts) x) y (hy_all (Fin.last n))
          have hlt : ‖x - y‖ ^ r < ‖operatorFinComp (Fin.init Ts) x - y‖ ^ r := by
            have hnorm_eq : ‖Ts (Fin.last n) (operatorFinComp (Fin.init Ts) x) - y‖ ^ r =
                ‖x - y‖ ^ r := by rw [hx_eq]
            linarith
          have hqne_init : ∀ i : Fin n, IsQuasiNonexpansiveWithFix (Fin.init Ts i) :=
            fun i ↦ (hT i.castSucc).isQuasiNonexpansiveWithFix hr hc.le
          have hle_norm : ‖operatorFinComp (Fin.init Ts) x - y‖ ≤ ‖x - y‖ :=
            norm_operatorFinComp_sub_le_of_mem_iInter_fixedPoints hqne_init x hy_init
          exact hlt.not_ge (Real.rpow_le_rpow (norm_nonneg _) hle_norm hr.le)
    · exact fun x hx ↦ mem_fixedPoints_operatorFinComp_of_forall (Set.mem_iInter.mp hx)

/-- Proposition 4.2 (part 1): in an $r$-uniformly convex space, if
`⋂ i, Function.fixedPoints (Ts i)` is nonempty, then
`Function.fixedPoints (operatorFinComp Ts) = ⋂ i, Function.fixedPoints (Ts i)`. -/
theorem fixedPoints_operatorFinComp_eq_iInter {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    Function.fixedPoints (operatorFinComp Ts) = ⋂ i, Function.fixedPoints (Ts i) := by
  obtain ⟨hr, hc, _⟩ := isRUniformConvexWith_iff.mp hX
  exact fixedPoints_operatorFinComp_eq_iInter_of_pos (by linarith) hc hT hinter

/-- Proposition 4.2 (part 1 corollary): under `(⋂ i, Function.fixedPoints (Ts i)).Nonempty` in an
$r$-uniformly convex space, `Function.fixedPoints (operatorFinComp Ts)` is nonempty, closed, and
convex, and `operatorFinComp Ts` is quasi nonexpansive. -/
theorem nonempty_isClosed_convex_fixedPoints_operatorFinComp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    (Function.fixedPoints (operatorFinComp Ts)).Nonempty ∧
      IsClosed (Function.fixedPoints (operatorFinComp Ts)) ∧
      Convex ℝ (Function.fixedPoints (operatorFinComp Ts)) ∧
      IsQuasiNonexpansiveWithFix (operatorFinComp Ts) := by
  obtain ⟨hr, hc, _⟩ := isRUniformConvexWith_iff.mp hX
  have heq := fixedPoints_operatorFinComp_eq_iInter hX hT hinter
  have hqne : ∀ i, IsQuasiNonexpansiveWithFix (Ts i) :=
    fun i ↦ (hT i).isQuasiNonexpansiveWithFix (by linarith) hc.le
  have hcomp_qne : IsQuasiNonexpansiveWithFix (operatorFinComp Ts) := by
    rw [isQuasiNonexpansiveWithFix_iff, heq]
    exact ⟨hinter, fun x y hy ↦
      norm_operatorFinComp_sub_le_of_mem_iInter_fixedPoints hqne x hy⟩
  obtain ⟨hne, hcl, hconv⟩ :=
    hcomp_qne.nonempty_isClosed_convex_fixedPoints_of_isRUniformConvexWith hX
  exact ⟨hne, hcl, hconv, hcomp_qne⟩

/-- Counterexample for the zero-weight boundary case of Proposition 4.2
(`fne_Berdellima--Steidl.tex:639-642,686-688`): on `ℝ` (`r = 2`, `c = 2`), `Ts = ![id, 0]`,
`α = ![1 / 2, 1 / 2]`, and `w = ![1, 0]` satisfy every hypothesis of Proposition 4.2
(`0 ∈ ⋂ i, Fix (Ts i)`), yet `Fix (∑ i, w i • Ts i) = Set.univ ≠ {0} = ⋂ i, Fix (Ts i)`. -/
theorem fixedPoints_operatorConvComb_ne_iInter_counterexample :
    let Ts : Fin 2 → ℝ → ℝ := ![id, fun _ ↦ (0 : ℝ)]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w : Fin 2 → ℝ := ![1, 0]
    IsRUniformConvexWith ℝ 2 2 ∧
      (∀ i, IsQuasiAlphaFirmlyNonexpansive 2 2 (α i) (Ts i)) ∧
      (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i, w i = 1) ∧
      (⋂ i, Function.fixedPoints (Ts i)).Nonempty ∧
      Function.fixedPoints (operatorConvComb Finset.univ w Ts) ≠
        ⋂ i, Function.fixedPoints (Ts i) := by
  intro Ts α w
  refine ⟨isRUniformConvexWith_real_two_two, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Ts, α]
    · rw [isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨0, rfl⟩, fun x y _ ↦ by simp⟩
    · rw [isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨0, rfl⟩, fun x y hy ↦ ?_⟩
      have hy0 : (0 : ℝ) = y := hy
      subst hy0
      norm_num
  · intro i
    fin_cases i <;> simp [w]
  · simp [w, Fin.sum_univ_two]
  · refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
    fin_cases i <;> rfl
  · intro heq
    have h1_lhs : (1 : ℝ) ∈ Function.fixedPoints (operatorConvComb Finset.univ w Ts) := by
      rw [Function.mem_fixedPoints, Function.IsFixedPt, operatorConvComb_apply]
      simp [w, Ts, Fin.sum_univ_two]
    rw [heq] at h1_lhs
    have h1_rhs : Ts 1 1 = 1 := Set.mem_iInter.mp h1_lhs 1
    norm_num [Ts] at h1_rhs

/-- Proposition 4.2 (part 2, sharp repair for general `w i ∈ [0, 1]`): in an $r$-uniformly convex
space, if `w i ∈ [0, 1]`, `∑ i, w i = 1`, and `⋂ i, Function.fixedPoints (Ts i)` is nonempty, then
`Function.fixedPoints (operatorConvComb Finset.univ w Ts)` equals the intersection over positive
weights `⋂ (i : Fin n) (_ : 0 < w i), Function.fixedPoints (Ts i)`. -/
theorem fixedPoints_operatorConvComb_eq_biInter_pos {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α w : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hw_sum : ∑ i, w i = 1)
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    Function.fixedPoints (operatorConvComb Finset.univ w Ts) =
      ⋂ (i : Fin n) (_ : 0 < w i), Function.fixedPoints (Ts i) := by
  obtain ⟨hr, hc, _⟩ := isRUniformConvexWith_iff.mp hX
  have hr1 : 1 ≤ r := by linarith
  let S : X → X := operatorConvComb Finset.univ w Ts
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := hinter
    have hy_all : ∀ i, y ∈ Function.fixedPoints (Ts i) := Set.mem_iInter.mp hy
    have hSx : S x = x := hx
    have hSy : S y = y := mem_fixedPoints_operatorConvComb_of_forall hw_sum fun i _ ↦ hy_all i
    have hjensen : ‖x - y‖ ^ r ≤ ∑ i, w i * ‖Ts i x - y‖ ^ r := by
      calc ‖x - y‖ ^ r
          = ‖S x - S y‖ ^ r := by rw [hSx, hSy]
        _ = ‖∑ i, w i • (Ts i x - Ts i y)‖ ^ r := by
            rw [operatorConvComb_sub_operatorConvComb]
        _ ≤ ∑ i, w i * ‖Ts i x - Ts i y‖ ^ r :=
            norm_sum_smul_rpow_le hr1 (fun i _ ↦ (hw i).1) hw_sum (fun i ↦ Ts i x - Ts i y)
        _ = ∑ i, w i * ‖Ts i x - y‖ ^ r :=
            Finset.sum_congr rfl fun i _ ↦ by rw [(hy_all i).eq]
    have hsum_ineq :
        ∑ i, w i * ‖Ts i x - y‖ ^ r ≤
          ‖x - y‖ ^ r -
            c / 2 * ∑ i, w i * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r := by
      calc ∑ i, w i * ‖Ts i x - y‖ ^ r
          ≤ ∑ i, w i * (‖x - y‖ ^ r -
              c / 2 * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              ((isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt.mp (hT i)).2.2 x y (hy_all i))
              (hw i).1
        _ = (∑ i, w i) * ‖x - y‖ ^ r -
              c / 2 * ∑ i, w i * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r := by
            have hring : ∀ i : Fin n,
                w i * (‖x - y‖ ^ r - c / 2 * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r) =
                  w i * ‖x - y‖ ^ r -
                    c / 2 * (w i * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r) :=
              fun _ ↦ by ring
            simp_rw [hring]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = ‖x - y‖ ^ r -
              c / 2 * ∑ i, w i * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r := by
            rw [hw_sum, one_mul]
    have hterm_nn : ∀ i : Fin n, 0 ≤ w i * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r := fun i ↦ by
      have hαi := (isQuasiAlphaFirmlyNonexpansive_iff.mp (hT i)).1
      exact mul_nonneg
        (mul_nonneg (hw i).1 (div_nonneg (sub_nonneg.mpr hαi.2.le) hαi.1.le))
        (Real.rpow_nonneg (norm_nonneg _) r)
    have hsum_nonpos : ∑ i, w i * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith : c / 2 * _ ≤ 0) (half_pos hc)
    have hsum_zero : ∑ i, w i * ((1 - α i) / α i) * ‖Ts i x - x‖ ^ r = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg fun i _ ↦ hterm_nn i)
    have hall_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hsum_zero
    refine Set.mem_iInter₂.mpr fun i hwi ↦ ?_
    have hαi := (isQuasiAlphaFirmlyNonexpansive_iff.mp (hT i)).1
    have hcoeff_pos : 0 < w i * ((1 - α i) / α i) :=
      mul_pos hwi (div_pos (sub_pos.mpr hαi.2) hαi.1)
    have hrpow_zero : ‖Ts i x - x‖ ^ r = 0 :=
      (mul_eq_zero.mp (hall_zero i (Finset.mem_univ i))).resolve_left hcoeff_pos.ne'
    have hnorm_zero : ‖Ts i x - x‖ = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) r).ne' hrpow_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  · intro x hx
    rw [Function.mem_fixedPoints, Function.IsFixedPt, operatorConvComb_apply]
    have hterm : ∀ i : Fin n, w i • Ts i x = w i • x := fun i ↦ by
      rcases eq_or_lt_of_le (hw i).1 with hwi0 | hwi_pos
      · rw [← hwi0, zero_smul, zero_smul]
      · have hfix : Ts i x = x := Set.mem_iInter₂.mp hx i hwi_pos
        rw [hfix]
    calc ∑ i, w i • Ts i x
        = ∑ i, w i • x := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i, w i) • x := Finset.sum_smul.symm
      _ = x := by rw [hw_sum, one_smul]

/-- Proposition 4.2 (part 2, strictly positive weights `w i ∈ (0, 1]`): when every weight is
strictly positive (`w i ∈ (0, 1]`, `∑ i, w i = 1`) and `⋂ i, Function.fixedPoints (Ts i)` is
nonempty, `Function.fixedPoints (operatorConvComb Finset.univ w Ts) = ⋂ i, Fix (Ts i)`. -/
theorem fixedPoints_operatorConvComb_eq_iInter {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α w : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hw : ∀ i, w i ∈ Set.Ioc (0 : ℝ) 1) (hw_sum : ∑ i, w i = 1)
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    Function.fixedPoints (operatorConvComb Finset.univ w Ts) =
      ⋂ i, Function.fixedPoints (Ts i) := by
  rw [fixedPoints_operatorConvComb_eq_biInter_pos hX hT
    (fun i ↦ ⟨(hw i).1.le, (hw i).2⟩) hw_sum hinter]
  ext x
  simp only [Set.mem_iInter]
  exact ⟨fun h i ↦ h i (hw i).1, fun h i _ ↦ h i⟩

/-- For any weights `w i ∈ [0, 1]` with `∑ i, w i = 1` and nonempty common fixed-point set in an
$r$-uniformly convex space, `Function.fixedPoints (operatorConvComb Finset.univ w Ts)` is nonempty,
closed, and convex. -/
theorem nonempty_isClosed_convex_fixedPoints_operatorConvComb {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α w : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hw_sum : ∑ i, w i = 1)
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    (Function.fixedPoints (operatorConvComb Finset.univ w Ts)).Nonempty ∧
      IsClosed (Function.fixedPoints (operatorConvComb Finset.univ w Ts)) ∧
      Convex ℝ (Function.fixedPoints (operatorConvComb Finset.univ w Ts)) := by
  have ⟨y, hy⟩ := hinter
  have hne : (Function.fixedPoints (operatorConvComb Finset.univ w Ts)).Nonempty :=
    ⟨y, mem_fixedPoints_operatorConvComb_of_forall hw_sum fun i _ ↦ Set.mem_iInter.mp hy i⟩
  rw [fixedPoints_operatorConvComb_eq_biInter_pos hX hT hw hw_sum hinter] at hne ⊢
  refine ⟨hne,
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      ((hT i).nonempty_isClosed_convex_fixedPoints hX).2.1,
    convex_iInter fun i ↦ convex_iInter fun _ ↦
      ((hT i).nonempty_isClosed_convex_fixedPoints hX).2.2⟩

end FixedPointsCompositionsAndCombinations

/-! ### Proposition 4.3 & Proposition 3.3 final sentence: Calculus of quasi $\alpha$-firmly
nonexpansive operators -/

section QuasiAlphaFirmlyCalculus

/-- Counterexample for the convex-combination part of Proposition 3.3's final sentence
(`fne_Berdellima--Steidl.tex:409`) when `⋂ i, Fix (Ts i) = ∅`: on `ℝ` (`r = 2`, `c = 2`),
`T₁ x = 0` (`Fix T₁ = {0}`) and `T₂ x = if x = 1 / 2 then 3 / 4 else 1` (`Fix T₂ = {1}`) are both
quasi $(1 / 2)$-firmly nonexpansive, yet `(1 / 2) • T₁ + (1 / 2) • T₂` has empty fixed-point set
and is therefore not quasi $\beta$-firmly nonexpansive for any `β : ℝ`. -/
theorem not_isQuasiAlphaFirmlyNonexpansive_operatorConvComb_counterexample :
    let T₁ : ℝ → ℝ := fun _ ↦ 0
    let T₂ : ℝ → ℝ := fun x ↦ if x = 1 / 2 then 3 / 4 else 1
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    IsRUniformConvexWith ℝ 2 2 ∧
      (∀ i : Fin 2, IsQuasiAlphaFirmlyNonexpansive 2 2 (1 / 2) (![T₁, T₂] i)) ∧
      (∀ i : Fin 2, w i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i : Fin 2, w i = 1) ∧
      Function.fixedPoints (operatorConvComb Finset.univ w ![T₁, T₂]) = ∅ ∧
      ∀ β : ℝ,
        ¬ IsQuasiAlphaFirmlyNonexpansive 2 2 β (operatorConvComb Finset.univ w ![T₁, T₂]) := by
  intro T₁ T₂ w
  have hfix_empty : Function.fixedPoints (operatorConvComb Finset.univ w ![T₁, T₂]) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [Function.mem_fixedPoints, Function.IsFixedPt, operatorConvComb_apply] at hx
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      w, T₁, T₂, smul_eq_mul] at hx
    split_ifs at hx with h
    · linarith
    · exact h (by linarith)
  refine ⟨isRUniformConvexWith_real_two_two, ?_, ?_, ?_, hfix_empty, fun β hβ ↦ ?_⟩
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨0, rfl⟩, fun x y hy ↦ ?_⟩
      have hy0 : (0 : ℝ) = y := hy
      subst hy0
      norm_num [T₁]
    · rw [isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨1, by change T₂ 1 = 1; norm_num [T₂]⟩,
        fun x y hy ↦ ?_⟩
      have hy1 : y = 1 := by
        change (if y = 1 / 2 then (3 / 4 : ℝ) else 1) = y at hy
        split_ifs at hy with h <;> linarith
      subst hy1
      simp only [T₂, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      split_ifs with h
      · subst h; norm_num
      · nlinarith
  · intro i
    fin_cases i <;> simp [w] <;> norm_num
  · simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · obtain ⟨_, hne, _⟩ := isQuasiAlphaFirmlyNonexpansive_iff.mp hβ
    rw [hfix_empty] at hne
    exact Set.not_nonempty_empty hne

/-- Counterexample for the composition part of Proposition 3.3's final sentence
(`fne_Berdellima--Steidl.tex:409`) when `⋂ i, Fix (Ts i) = ∅`: on `ℝ` (`r = 2`, `c = 2`),
`T₁ x = if x = 3 / 4 then 1 / 2 else 0` (`Fix T₁ = {0}`) and
`T₂ x = if x = 0 then 3 / 4 else if x = 1 / 2 then 7 / 8 else 1` (`Fix T₂ = {1}`) are both quasi
$(1 / 2)$-firmly nonexpansive, yet `operatorFinComp ![T₁, T₂] = T₂ ∘ T₁` has empty fixed-point set
and is therefore not quasi $\beta$-firmly nonexpansive for any `β : ℝ`. -/
theorem not_isQuasiAlphaFirmlyNonexpansive_operatorFinComp_counterexample :
    let T₁ : ℝ → ℝ := fun x ↦ if x = 3 / 4 then 1 / 2 else 0
    let T₂ : ℝ → ℝ := fun x ↦ if x = 0 then 3 / 4 else if x = 1 / 2 then 7 / 8 else 1
    IsRUniformConvexWith ℝ 2 2 ∧
      (∀ i : Fin 2, IsQuasiAlphaFirmlyNonexpansive 2 2 (1 / 2) (![T₁, T₂] i)) ∧
      Function.fixedPoints (operatorFinComp ![T₁, T₂]) = ∅ ∧
      ∀ β : ℝ, ¬ IsQuasiAlphaFirmlyNonexpansive 2 2 β (operatorFinComp ![T₁, T₂]) := by
  intro T₁ T₂
  have hfix_empty : Function.fixedPoints (operatorFinComp ![T₁, T₂]) = ∅ := by
    rw [operatorFinComp_two]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    change T₂ (T₁ x) = x at hx
    by_cases hx34 : x = 3 / 4
    · subst hx34; norm_num [T₁, T₂] at hx
    · have h1 : T₁ x = 0 := ite_eq_right_iff.mpr fun h ↦ (hx34 h).elim
      rw [h1] at hx
      norm_num [T₂] at hx
      exact hx34 hx.symm
  refine ⟨isRUniformConvexWith_real_two_two, ?_, hfix_empty, fun β hβ ↦ ?_⟩
  · intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨0, by change T₁ 0 = 0; norm_num [T₁]⟩,
        fun x y hy ↦ ?_⟩
      have hy0 : y = 0 := by
        change (if y = 3 / 4 then (1 / 2 : ℝ) else 0) = y at hy
        split_ifs at hy with h <;> linarith
      subst hy0
      simp only [T₁, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      split_ifs with h
      · subst h; norm_num
      · norm_num
    · rw [isQuasiAlphaFirmlyNonexpansive_iff_sub_fixedPt]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨1, by change T₂ 1 = 1; norm_num [T₂]⟩,
        fun x y hy ↦ ?_⟩
      have hy1 : y = 1 := by
        change (if y = 0 then (3 / 4 : ℝ) else if y = 1 / 2 then 7 / 8 else 1) = y at hy
        split_ifs at hy <;> linarith
      subst hy1
      simp only [T₂, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      split_ifs with h0 h12
      · subst h0; norm_num
      · subst h12; norm_num
      · nlinarith
  · obtain ⟨_, hne, _⟩ := isQuasiAlphaFirmlyNonexpansive_iff.mp hβ
    rw [hfix_empty] at hne
    exact Set.not_nonempty_empty hne

/-- Proposition 4.3 (convex combinations): in an $r$-uniformly convex space, if
`Ts : Fin n → X → X` (`0 < n`) are quasi $\alpha_i$-firmly nonexpansive with nonempty common
fixed-point set `⋂ i, Function.fixedPoints (Ts i)` and `w i ∈ [0, 1]` satisfy `∑ i, w i = 1`, then
`operatorConvComb Finset.univ w Ts` is quasi $\alpha_{\max}$-firmly nonexpansive with
`α_max = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α`. -/
theorem isQuasiAlphaFirmlyNonexpansive_operatorConvComb {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (hn : 0 < n) {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α w : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hw_sum : ∑ i, w i = 1)
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    IsQuasiAlphaFirmlyNonexpansive r c
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α)
      (operatorConvComb Finset.univ w Ts) := by
  obtain ⟨hr, hc_pos, _⟩ := isRUniformConvexWith_iff.mp hX
  have hr1 : 1 ≤ r := by linarith
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let α_max : ℝ := Finset.univ.sup' hne α
  have hα_max_lt : α_max < 1 :=
    (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (isQuasiAlphaFirmlyNonexpansive_iff.mp (hT i)).1.2
  have hα_max_pos : 0 < α_max :=
    lt_of_lt_of_le (isQuasiAlphaFirmlyNonexpansive_iff.mp (hT ⟨0, hn⟩)).1.1
      (Finset.le_sup' α (Finset.mem_univ ⟨0, hn⟩))
  have hT_max : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c α_max (Ts i) := fun i ↦
    (hT i).mono_alpha hc_pos.le (Finset.le_sup' α (Finset.mem_univ i)) hα_max_lt
  let S : X → X := operatorConvComb Finset.univ w Ts
  have ⟨y₀, hy₀⟩ := hinter
  have hS_ne : (Function.fixedPoints S).Nonempty :=
    ⟨y₀, mem_fixedPoints_operatorConvComb_of_forall hw_sum fun i _ ↦ Set.mem_iInter.mp hy₀ i⟩
  have hfix_S := fixedPoints_operatorConvComb_eq_biInter_pos hX hT hw hw_sum hinter
  rw [isQuasiAlphaFirmlyNonexpansive_iff]
  refine ⟨⟨hα_max_pos, hα_max_lt⟩, hS_ne, fun x y hy ↦ ?_⟩
  have hy_pos : ∀ i : Fin n, 0 < w i → y ∈ Function.fixedPoints (Ts i) := fun i hwi ↦
    Set.mem_iInter₂.mp (hfix_S ▸ hy) i hwi
  have hS_diff : ‖S x - S y‖ ^ r ≤ ∑ i, w i * ‖Ts i x - Ts i y‖ ^ r := by
    rw [operatorConvComb_sub_operatorConvComb]
    exact norm_sum_smul_rpow_le hr1 (fun i _ ↦ (hw i).1) hw_sum (fun i ↦ Ts i x - Ts i y)
  have hS_res : ‖(x - S x) - (y - S y)‖ ^ r ≤ ∑ i, w i * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r := by
    rw [sub_operatorConvComb_sub_of_sum_eq_one hw_sum Ts x y]
    exact norm_sum_smul_rpow_le hr1 (fun i _ ↦ (hw i).1) hw_sum
      (fun i ↦ (x - Ts i x) - (y - Ts i y))
  have hterm_bound : ∀ i : Fin n,
      w i * ‖Ts i x - Ts i y‖ ^ r ≤
        w i * (‖x - y‖ ^ r -
          c / 2 * ((1 - α_max) / α_max) * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r) := fun i ↦ by
    rcases eq_or_lt_of_le (hw i).1 with hwi0 | hwi_pos
    · rw [← hwi0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        ((isQuasiAlphaFirmlyNonexpansive_iff.mp (hT_max i)).2.2 x y (hy_pos i hwi_pos))
        hwi_pos.le
  have hsum_bound :
      ∑ i, w i * ‖Ts i x - Ts i y‖ ^ r ≤
        ‖x - y‖ ^ r - c / 2 * ((1 - α_max) / α_max) *
          ∑ i, w i * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r := by
    calc ∑ i, w i * ‖Ts i x - Ts i y‖ ^ r
        ≤ ∑ i, w i * (‖x - y‖ ^ r -
            c / 2 * ((1 - α_max) / α_max) * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r) :=
          Finset.sum_le_sum fun i _ ↦ hterm_bound i
      _ = (∑ i, w i) * ‖x - y‖ ^ r -
            c / 2 * ((1 - α_max) / α_max) * ∑ i, w i * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r := by
          have hring : ∀ i : Fin n,
              w i * (‖x - y‖ ^ r -
                c / 2 * ((1 - α_max) / α_max) * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r) =
              w i * ‖x - y‖ ^ r -
                c / 2 * ((1 - α_max) / α_max) * (w i * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r) :=
            fun _ ↦ by ring
          simp_rw [hring]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = ‖x - y‖ ^ r -
            c / 2 * ((1 - α_max) / α_max) * ∑ i, w i * ‖(x - Ts i x) - (y - Ts i y)‖ ^ r := by
          rw [hw_sum, one_mul]
  have hcoeff_nn : 0 ≤ c / 2 * ((1 - α_max) / α_max) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hα_max_lt.le) hα_max_pos.le)
  have hpen := mul_le_mul_of_nonneg_left hS_res hcoeff_nn
  linarith

private lemma norm_operatorFinComp_sub_rpow_le_telescoping_of_forall_fixedPt {Y : Type*}
    [SeminormedAddCommGroup Y] {m : ℕ} {r c β : ℝ} {U : Fin m → Y → Y}
    (hU : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c β (U i)) (x : Y) {y : Y}
    (hy : ∀ i, y ∈ Function.fixedPoints (U i)) :
    ‖operatorFinComp U x - operatorFinComp U y‖ ^ r ≤
      ‖x - y‖ ^ r - c / 2 * ((1 - β) / β) *
        ∑ k : Fin m,
          ‖(operatorFinComp (U ∘ Fin.castLE k.isLt.le) x -
              U k (operatorFinComp (U ∘ Fin.castLE k.isLt.le) x)) -
            (operatorFinComp (U ∘ Fin.castLE k.isLt.le) y -
              U k (operatorFinComp (U ∘ Fin.castLE k.isLt.le) y))‖ ^ r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [operatorFinComp_succ_last, Function.comp_apply, Function.comp_apply, Fin.sum_univ_castSucc]
    have hy_init_eq : operatorFinComp (Fin.init U) y = y :=
      mem_fixedPoints_operatorFinComp_of_forall fun i ↦ hy i.castSucc
    have hy_last : operatorFinComp (Fin.init U) y ∈ Function.fixedPoints (U (Fin.last m)) := by
      rw [hy_init_eq]
      exact hy (Fin.last m)
    have hlast := (isQuasiAlphaFirmlyNonexpansive_iff.mp (hU (Fin.last m))).2.2
      (operatorFinComp (Fin.init U) x) (operatorFinComp (Fin.init U) y) hy_last
    have hih := ih (U := Fin.init U) (fun i ↦ hU i.castSucc) (fun i ↦ hy i.castSucc)
    have hcast_eq :
        (∑ i : Fin m,
          ‖(operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) x -
              U i.castSucc (operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) x)) -
            (operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) y -
              U i.castSucc (operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) y))‖ ^ r) =
        ∑ i : Fin m,
          ‖(operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) x -
              Fin.init U i (operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) x)) -
            (operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) y -
              Fin.init U i (operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) y))‖ ^ r :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hlast_eq :
        operatorFinComp (U ∘ Fin.castLE (Fin.last m).isLt.le) = operatorFinComp (Fin.init U) := rfl
    rw [hcast_eq, hlast_eq, mul_add]
    linarith

private lemma norm_sum_univ_rpow_le_card_rpow_sub_one {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 ≤ r) (d : Fin n → X) :
    ‖∑ k : Fin n, d k‖ ^ r ≤ (n : ℝ) ^ (r - 1) * ∑ k : Fin n, ‖d k‖ ^ r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_sum : ∑ _k : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, mul_inv_cancel₀ hn_pos.ne']
  have hjensen := norm_sum_smul_rpow_le hr (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hw_sum d
  have hrewrite : ∑ k : Fin n, d k = (n : ℝ) • ∑ k : Fin n, (n : ℝ)⁻¹ • d k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_inv_smul₀ hn_pos.ne' (d k)).symm
  rw [hrewrite, norm_smul, Real.norm_of_nonneg hn_pos.le,
    Real.mul_rpow hn_pos.le (norm_nonneg _)]
  calc (n : ℝ) ^ r * ‖∑ k : Fin n, (n : ℝ)⁻¹ • d k‖ ^ r
      ≤ (n : ℝ) ^ r * ∑ k : Fin n, (n : ℝ)⁻¹ * ‖d k‖ ^ r :=
        mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hn_pos.le r)
    _ = ((n : ℝ) ^ r * (n : ℝ)⁻¹) * ∑ k : Fin n, ‖d k‖ ^ r := by
        rw [← Finset.mul_sum]; ring
    _ = (n : ℝ) ^ (r - 1) * ∑ k : Fin n, ‖d k‖ ^ r := by
        have hpow : (n : ℝ) ^ r * (n : ℝ)⁻¹ = (n : ℝ) ^ (r - 1) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
          ring_nf
        rw [hpow]

/-- Proposition 4.3 (compositions): in an $r$-uniformly convex space, if `Ts : Fin n → X → X`
(`0 < n`) are quasi $\alpha_i$-firmly nonexpansive with nonempty common fixed-point set
`⋂ i, Function.fixedPoints (Ts i)`, then `operatorFinComp Ts` is quasi
$\alpha_{\mathrm{comp}}$-firmly nonexpansive with
`α_comp = (1 + (1 - α_max) / ((n : ℝ) ^ (r - 1) * α_max))⁻¹`. -/
theorem isQuasiAlphaFirmlyNonexpansive_operatorFinComp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (hn : 0 < n) {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {α : Fin n → ℝ} {Ts : Fin n → X → X}
    (hT : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c (α i) (Ts i))
    (hinter : (⋂ i, Function.fixedPoints (Ts i)).Nonempty) :
    IsQuasiAlphaFirmlyNonexpansive r c
      ((1 + (1 - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α) /
        ((n : ℝ) ^ (r - 1) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α))⁻¹)
      (operatorFinComp Ts) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let α_max : ℝ := Finset.univ.sup' hne α
  obtain ⟨hr, hc_pos, _⟩ := isRUniformConvexWith_iff.mp hX
  have hr1 : 1 ≤ r := by linarith
  have hα_max_lt : α_max < 1 :=
    (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (isQuasiAlphaFirmlyNonexpansive_iff.mp (hT i)).1.2
  have hα_max_pos : 0 < α_max :=
    lt_of_lt_of_le (isQuasiAlphaFirmlyNonexpansive_iff.mp (hT ⟨0, hn⟩)).1.1
      (Finset.le_sup' α (Finset.mem_univ ⟨0, hn⟩))
  have hT_max : ∀ i, IsQuasiAlphaFirmlyNonexpansive r c α_max (Ts i) := fun i ↦
    (hT i).mono_alpha hc_pos.le (Finset.le_sup' α (Finset.mem_univ i)) hα_max_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnr_pos : 0 < (n : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn_pos (r - 1)
  let q : ℝ := (1 - α_max) / ((n : ℝ) ^ (r - 1) * α_max)
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hα_max_lt) (mul_pos hnr_pos hα_max_pos)
  have h1q_pos : 0 < 1 + q := by linarith
  have hα_comp_pos : 0 < (1 + q)⁻¹ := inv_pos.mpr h1q_pos
  have hα_comp_lt : (1 + q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hratio : (1 - (1 + q)⁻¹) / (1 + q)⁻¹ = q := by
    field_simp [h1q_pos.ne', hα_comp_pos.ne']
    ring
  have hfix_eq := fixedPoints_operatorFinComp_eq_iInter hX hT hinter
  obtain ⟨y₀, hy₀⟩ := hinter
  have hcomp_ne : (Function.fixedPoints (operatorFinComp Ts)).Nonempty :=
    ⟨y₀, mem_fixedPoints_operatorFinComp_of_forall (Set.mem_iInter.mp hy₀)⟩
  rw [isQuasiAlphaFirmlyNonexpansive_iff]
  refine ⟨⟨hα_comp_pos, hα_comp_lt⟩, hcomp_ne, fun x y hy ↦ ?_⟩
  have hy_all : ∀ i, y ∈ Function.fixedPoints (Ts i) :=
    Set.mem_iInter.mp (hfix_eq ▸ hy)
  have htele := norm_operatorFinComp_sub_rpow_le_telescoping_of_forall_fixedPt hT_max x hy_all
  let d : Fin n → X := fun k ↦
    (operatorFinComp (Ts ∘ Fin.castLE k.isLt.le) x -
        Ts k (operatorFinComp (Ts ∘ Fin.castLE k.isLt.le) x)) -
      (operatorFinComp (Ts ∘ Fin.castLE k.isLt.le) y -
        Ts k (operatorFinComp (Ts ∘ Fin.castLE k.isLt.le) y))
  have hres_norm : ‖(x - operatorFinComp Ts x) - (y - operatorFinComp Ts y)‖ ^ r ≤
      (n : ℝ) ^ (r - 1) * ∑ k : Fin n, ‖d k‖ ^ r := by
    rw [sub_operatorFinComp_sub_apply Ts x y]
    exact norm_sum_univ_rpow_le_card_rpow_sub_one hn hr1 d
  have hdiv_res : ((n : ℝ) ^ (r - 1))⁻¹ *
      ‖(x - operatorFinComp Ts x) - (y - operatorFinComp Ts y)‖ ^ r ≤ ∑ k : Fin n, ‖d k‖ ^ r := by
    have hmul := mul_le_mul_of_nonneg_left hres_norm (inv_nonneg.mpr hnr_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hnr_pos.ne', one_mul] at hmul
  have hcoeff_nn : 0 ≤ c / 2 * ((1 - α_max) / α_max) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hα_max_lt.le) hα_max_pos.le)
  have hpen := mul_le_mul_of_nonneg_left hdiv_res hcoeff_nn
  have hq_eq : c / 2 * q * ‖(x - operatorFinComp Ts x) - (y - operatorFinComp Ts y)‖ ^ r =
      c / 2 * ((1 - α_max) / α_max) *
        (((n : ℝ) ^ (r - 1))⁻¹ *
          ‖(x - operatorFinComp Ts x) - (y - operatorFinComp Ts y)‖ ^ r) := by
    dsimp [q]; field_simp [hnr_pos.ne', hα_max_pos.ne']
  rw [hratio, hq_eq]
  linarith

end QuasiAlphaFirmlyCalculus

end Papers.arxiv_2104_05304
