/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.DouglasRachford

/-!
# Conditional Gradient and Inexact Operators (`arXiv:2105.13005`, Section 3)

Faithful formalization of Section 3 (lines 122–267) of
`main.tex` (R. Díaz Millán, O. P. Ferreira, and J. Ugon,
*"Approximate Douglas-Rachford algorithm for two-sets convex feasibility problems"*,
`arXiv:2105.13005v2`, dedicated under CC0 1.0) on the canonical Euclidean carrier
`EuclideanSpace ℝ (Fin n)` (`n : ℕ`), built directly on `Optimization.convexProj`,
`Optimization.convexReflect`, `Optimization.douglasRachfordOp`, `Optimization.inexactProjSet`,
`Optimization.inexactReflectSet`, `Optimization.inexactDouglasRachfordSet`,
`Optimization.condGStepSize`, and `Optimization.IsCondGProjSeq`:

1. **Conditional Gradient (`CondG`) subroutine (Algorithm 1)**:
   feasibility invariance `w l ∈ C`, exact `[0, 1]` line-search minimality of
   `Optimization.condGStepSize`, inexact-projection validity upon stopping (Eq. (6)),
   trajectory existence on nonempty compact sets, and finite termination for `0 < ε` and `y ≠ v`.
2. **Feasible inexact projection operator (Definition 1 & Remark 1)**:
   membership characterization with the intended `u - y^+` inner product of Eq. (6),
   inclusion of the exact projection `Optimization.convexProj C u` and nonemptiness for `0 ≤ ε`,
   and singleton collapse `{Optimization.convexProj C u}` at `ε = 0`.
3. **Firm nonexpansiveness and distance bounds (Propositions 3 & 4)**:
   perturbed firm nonexpansiveness up to `2 * ε * ‖yC - v‖ ^ 2` and the error bound
   `‖yCPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖yC - v‖`.
4. **Inexact reflection and inexact Douglas–Rachford operators (Definitions 2–3, Remark 2, &
   Propositions 5–6)**:
   inexact reflection characterization and perturbed nonexpansiveness up to `4 * ε * ‖yC - v‖ ^ 2`,
   equivalence of the projection-update (Eq. (9)) and reflection-averaging
   (Eq. (10)) forms of `Optimization.inexactDouglasRachfordSet`, exact singleton collapse
   at zero tolerances, and the one-step quasi-Fejér inequality relative to fixed points of
   `Optimization.douglasRachfordOp A B`.
5. **Two-dimensional Euclidean witness**:
   joint verification of Propositions 3, 4, 5, and 6 on strictly inexact projections onto the
   closed unit disk and an intersecting closed half-space in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Algorithm 1**:
  `Papers.arxiv_2105_13005.alg1_condG_mem`,
  `Papers.arxiv_2105_13005.alg1_condG_dualityGap`,
  `Papers.arxiv_2105_13005.alg1_condG_exactLineSearch`,
  `Papers.arxiv_2105_13005.alg1_condG_stop_mem_inexactProj`,
  `Papers.arxiv_2105_13005.alg1_exists_condGSeq`,
  `Papers.arxiv_2105_13005.alg1_condG_terminates`.
- **Definition 1 & Remark 1**:
  `Papers.arxiv_2105_13005.def1_mem_inexactProj_iff`,
  `Papers.arxiv_2105_13005.remark1_proj_mem_inexactProj`,
  `Papers.arxiv_2105_13005.remark1_inexactProj_zero_eq`.
- **Propositions 3 & 4**:
  `Papers.arxiv_2105_13005.prop3_inexactProj_firm_nonexpansive`,
  `Papers.arxiv_2105_13005.prop4_inexactProj_dist_le`.
- **Definition 2 & Proposition 5**:
  `Papers.arxiv_2105_13005.def2_inexactReflect_iff`,
  `Papers.arxiv_2105_13005.prop5_inexactReflect_nonexpansive`.
- **Definition 3, Remark 2, & Proposition 6**:
  `Papers.arxiv_2105_13005.def3_mem_inexactDR_iff`,
  `Papers.arxiv_2105_13005.def3_inexactDR_eq_reflect`,
  `Papers.arxiv_2105_13005.remark2_zero_params`,
  `Papers.arxiv_2105_13005.prop6_inexactDR_fejer_step`.
- **Concrete `EuclideanSpace ℝ (Fin 2)` witness**:
  `Papers.arxiv_2105_13005.inexactOperators_fin2_witness`.

## Source correspondence

Read against Section 3 (lines 122–267) of
`main.tex` (`arXiv:2105.13005v2`):

- Algorithm 1 (Eq. (4), Eq. (5), Eq. (6), lines 127–148, including the quadratic majorization
  and duality-gap nonnegativity inequalities on lines 142–144):
  `Papers.arxiv_2105_13005.alg1_condG_mem`,
  `Papers.arxiv_2105_13005.alg1_condG_dualityGap`,
  `Papers.arxiv_2105_13005.alg1_condG_exactLineSearch`,
  `Papers.arxiv_2105_13005.alg1_condG_stop_mem_inexactProj`,
  `Papers.arxiv_2105_13005.alg1_exists_condGSeq`,
  `Papers.arxiv_2105_13005.alg1_condG_terminates`.
- Definition 1 (Eq. (7), lines 150–156, repaired with `u - y^+` as in Eq. (6)) and Remark 1
  (lines 157–159):
  `Papers.arxiv_2105_13005.def1_mem_inexactProj_iff`,
  `Papers.arxiv_2105_13005.remark1_proj_mem_inexactProj`,
  `Papers.arxiv_2105_13005.remark1_inexactProj_zero_eq`.
- Proposition 3 (lines 161–177):
  `Papers.arxiv_2105_13005.prop3_inexactProj_firm_nonexpansive`.
- Proposition 4 (lines 178–189):
  `Papers.arxiv_2105_13005.prop4_inexactProj_dist_le`.
- Definition 2 (Eq. (8), lines 191–197):
  `Papers.arxiv_2105_13005.def2_inexactReflect_iff`.
- Proposition 5 (lines 199–212):
  `Papers.arxiv_2105_13005.prop5_inexactReflect_nonexpansive`.
- Definition 3 (Eq. (9), Eq. (10), lines 215–224):
  `Papers.arxiv_2105_13005.def3_mem_inexactDR_iff`,
  `Papers.arxiv_2105_13005.def3_inexactDR_eq_reflect`.
- Remark 2 (lines 225–227):
  `Papers.arxiv_2105_13005.remark2_zero_params`.
- Proposition 6 (lines 229–267):
  `Papers.arxiv_2105_13005.prop6_inexactDR_fejer_step`.
- Concrete two-dimensional Euclidean witness verifying Propositions 3–6 jointly:
  `Papers.arxiv_2105_13005.inexactOperators_fin2_witness`.

## Formalization notes

Two statement discrepancies in Section 3 of `main.tex`
(`arXiv:2105.13005v2`, with formal counterexamples in `Papers/arxiv_2105_13005/Errata.lean`):

1. Definition 1 (Eq. (7), line 153) prints
   `⟨v - y^+, z - y^+⟩ ≤ ε ‖y - v‖^2` with `v - y^+` in place of the intended `u - y^+` from
   Eq. (6) (line 147); this module uses `Optimization.inexactProjSet` (`u - y^+`),
   matching Remark 1 and Propositions 3–6.
2. Algorithm 1 (Step 1 line 130 and line 144) omits `y ≠ v`; finite
   termination (`Papers.arxiv_2105_13005.alg1_condG_terminates`) includes `y ≠ v` so that the
   stopping threshold `ε ‖y - v‖^2` is strictly positive when `0 < ε`.
-/

public section

namespace Papers.arxiv_2105_13005

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Conditional gradient (`CondG`) subroutine (Algorithm 1) -/

section CondGSubroutine

/-- Feasibility invariance of Algorithm 1 (`CondG_C`): for any convex set
`C ⊆ EuclideanSpace ℝ (Fin n)`, initial point `y ∈ C`, target `u`, and conditional gradient
trajectory `(w, z)` satisfying `Optimization.IsCondGProjSeq C u y w z`, every iterate `w l`
belongs to `C`. -/
theorem alg1_condG_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {u y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C)
    {w z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsCondGProjSeq C u y w z) (l : ℕ) :
    w l ∈ C :=
  hseq.mem hC hy l

/-- Quadratic majorization, linear-oracle optimality, duality-gap nonnegativity
`-s_l^* = ⟪u - w l, z l - w l⟫_ℝ ≥ 0`, and unit-interval step-size inclusion
`Optimization.condGStepSize u (w l) (z l) ∈ Set.Icc (0 : ℝ) 1` for Algorithm 1 (Section 3,
lines 142–144). -/
theorem alg1_condG_dualityGap {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {u y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C)
    {w z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsCondGProjSeq C u y w z) (l : ℕ) :
    (∀ p ∈ C, ‖w l - u‖ ^ 2 / 2 + ⟪w l - u, p - w l⟫_ℝ ≤ ‖p - u‖ ^ 2 / 2) ∧
      (∀ p ∈ C, ⟪w l - u, z l - w l⟫_ℝ ≤ ⟪w l - u, p - w l⟫_ℝ) ∧
      0 ≤ ⟪u - w l, z l - w l⟫_ℝ ∧
      Optimization.condGStepSize u (w l) (z l) ∈ Set.Icc (0 : ℝ) 1 := by
  have hmin : ∀ p ∈ C, ⟪w l - u, z l - w l⟫_ℝ ≤ ⟪w l - u, p - w l⟫_ℝ :=
    ((Optimization.isCondGProjSeq_iff.mp hseq).2.1 l).2
  have hwl : w l ∈ C := hseq.mem hC hy l
  have hgap : 0 ≤ ⟪u - w l, z l - w l⟫_ℝ := by
    have hle : ⟪w l - u, z l - w l⟫_ℝ ≤ 0 := by
      simpa only [sub_self, inner_zero_right] using hmin (w l) hwl
    rw [← neg_sub (w l) u, inner_neg_left]
    exact neg_nonneg.mpr hle
  refine ⟨fun p _hp ↦ ?_, hmin, hgap, Optimization.condGStepSize_mem_Icc hgap⟩
  have hp_eq : p - u = (w l - u) + (p - w l) := by abel
  rw [hp_eq, norm_add_sq_real]
  nlinarith [sq_nonneg ‖p - w l‖]

/-- Exact line-search optimality in Step 3 of Algorithm 1: the step size
`Optimization.condGStepSize u (w l) (z l) = min 1 (⟪u - w l, z l - w l⟫_ℝ / ‖z l - w l‖ ^ 2)`
minimizes `ψ_u(w l + α • (z l - w l)) = ‖(w l + α • (z l - w l)) - u‖ ^ 2 / 2` over
`α ∈ Set.Icc (0 : ℝ) 1`. -/
theorem alg1_condG_exactLineSearch {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (w z : ℕ → EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    IsMinOn (fun α : ℝ ↦ ‖(w l + α • (z l - w l)) - u‖ ^ 2 / 2)
      (Set.Icc (0 : ℝ) 1) (Optimization.condGStepSize u (w l) (z l)) :=
  Optimization.condGStepSize_isMinOn u (w l) (z l)

/-- Stopping validity of Algorithm 1: whenever a conditional gradient iterate satisfies the
stopping criterion `-s_l^* = ⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2` on a convex set `C` with
`y ∈ C`, the output `w l` belongs to `Optimization.inexactProjSet C ε y v u`. -/
theorem alg1_condG_stop_mem_inexactProj {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) {u y v : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C)
    {w z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsCondGProjSeq C u y w z) {ε : ℝ} {l : ℕ}
    (hstop : ⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2) :
    w l ∈ Optimization.inexactProjSet C ε y v u :=
  hseq.mem_inexactProjSet_of_stop hC hy hstop

/-- Existence of an exact-line-search conditional gradient trajectory `(w, z)` for Algorithm 1 on
any nonempty compact subset `C ⊆ EuclideanSpace ℝ (Fin n)` via continuous linear minimization over
`C`. -/
theorem alg1_exists_condGSeq {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCcmp : IsCompact C) (u y : EuclideanSpace ℝ (Fin n)) :
    ∃ w z : ℕ → EuclideanSpace ℝ (Fin n), Optimization.IsCondGProjSeq C u y w z :=
  Optimization.exists_isCondGProjSeq hCne hCcmp u y

/-- Finite termination of Algorithm 1 (repaired with `hyv : y ≠ v`): on a compact convex set
`C ⊆ EuclideanSpace ℝ (Fin n)` with `y ∈ C` (hence `C.Nonempty`), `0 < ε`, and `y ≠ v`, every
conditional gradient trajectory `(w, z)` reaches `-s_l^* = ⟪u - w l, z l - w l⟫_ℝ ≤
ε * ‖y - v‖ ^ 2` at some finite step `l : ℕ`, producing `w l ∈
Optimization.inexactProjSet C ε y v u`. -/
theorem alg1_condG_terminates {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCcmp : IsCompact C) (hC : Convex ℝ C) {u y v : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C)
    {ε : ℝ} (hε : 0 < ε) (hyv : y ≠ v)
    {w z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsCondGProjSeq C u y w z) :
    ∃ l : ℕ, ⟪u - w l, z l - w l⟫_ℝ ≤ ε * ‖y - v‖ ^ 2 ∧
      w l ∈ Optimization.inexactProjSet C ε y v u :=
  let ⟨l, hl⟩ := Optimization.exists_condG_stop hCcmp hε hyv hseq
  ⟨l, hl, hseq.mem_inexactProjSet_of_stop hC hy hl⟩

end CondGSubroutine

/-! ### 2. Feasible inexact projection operator (Definition 1, Remark 1, Propositions 3–4) -/

section InexactProjection

/-- Membership characterization for the feasible inexact projection operator of Definition 1,
formalized via `Optimization.inexactProjSet` with the intended `u - yPlus` inner product of the
Algorithm 1 stopping inequality `⟪u - yPlus, z - yPlus⟫_ℝ ≤ ε * ‖y - v‖ ^ 2` (matching Remark 1
and Propositions 3–6, rather than the literal `v - yPlus` misprint in the displayed Definition 1
formula). -/
theorem def1_mem_inexactProj_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {y v u yPlus : EuclideanSpace ℝ (Fin n)} :
    yPlus ∈ Optimization.inexactProjSet C ε y v u ↔
      yPlus ∈ C ∧ ∀ z ∈ C, ⟪u - yPlus, z - yPlus⟫_ℝ ≤ ε * ‖y - v‖ ^ 2 :=
  Optimization.mem_inexactProjSet_iff

/-- Remark 1 (inclusion and nonemptiness): under Definition 1 formalized with the intended
`u - y^+` inner product (matching Remark 1 and Propositions 3–6), for any nonempty closed convex
set `C ⊆ EuclideanSpace ℝ (Fin n)` and `0 ≤ ε`, the exact projection `Optimization.convexProj C u`
lies in `Optimization.inexactProjSet C ε y v u`, so `Optimization.inexactProjSet C ε y v u` is
nonempty. -/
theorem remark1_proj_mem_inexactProj {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) {ε : ℝ} (hε : 0 ≤ ε)
    (y v u : EuclideanSpace ℝ (Fin n)) :
    Optimization.convexProj C u ∈ Optimization.inexactProjSet C ε y v u ∧
      (Optimization.inexactProjSet C ε y v u).Nonempty :=
  ⟨Optimization.convexProj_mem_inexactProjSet hCne hCcl hC hε y v u,
    Optimization.inexactProjSet_nonempty hCne hCcl hC hε y v u⟩

/-- Remark 1 (zero-tolerance collapse): under Definition 1 formalized with the intended `u - y^+`
inner product, for any nonempty closed convex set `C ⊆ EuclideanSpace ℝ (Fin n)` and arbitrary
`y, v, u`, setting `ε = 0` collapses `Optimization.inexactProjSet C 0 y v u` to the singleton
`{Optimization.convexProj C u}`. -/
theorem remark1_inexactProj_zero_eq {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (y v u : EuclideanSpace ℝ (Fin n)) :
    Optimization.inexactProjSet C 0 y v u = {Optimization.convexProj C u} :=
  Optimization.inexactProjSet_zero_eq_singleton hCne hCcl hC y v u

/-- Proposition 3 (perturbed firm nonexpansiveness of feasible inexact projections): for a nonempty
closed convex set `C ⊆ EuclideanSpace ℝ (Fin n)`, if `yCPlus ∈
Optimization.inexactProjSet C ε yC v u`, then for every `wbar`,
`‖yCPlus - Optimization.convexProj C wbar‖ ^ 2 ≤ ‖u - wbar‖ ^ 2 -
‖(u - yCPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 + 2 * ε * ‖yC - v‖ ^ 2`
(without needing separate `yC ∈ C` or `0 ≤ ε` hypotheses once `hyCPlus` holds). -/
theorem prop3_inexactProj_firm_nonexpansive {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) {ε : ℝ}
    {yC v u wbar yCPlus : EuclideanSpace ℝ (Fin n)}
    (hyCPlus : yCPlus ∈ Optimization.inexactProjSet C ε yC v u) :
    ‖yCPlus - Optimization.convexProj C wbar‖ ^ 2 ≤
      ‖u - wbar‖ ^ 2 - ‖(u - yCPlus) - (wbar - Optimization.convexProj C wbar)‖ ^ 2 +
        2 * ε * ‖yC - v‖ ^ 2 :=
  Optimization.norm_sub_sq_le_of_mem_inexactProjSet hCne hCcl hC hyCPlus

/-- Proposition 4 (distance bound to the exact projection): for a nonempty closed convex set
`C ⊆ EuclideanSpace ℝ (Fin n)`, every `yCPlus ∈ Optimization.inexactProjSet C ε yC v u` satisfies
`‖yCPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖yC - v‖` (note that `hyCPlus`
itself implies `0 ≤ ε * ‖yC - v‖ ^ 2`, forcing `0 ≤ ε` whenever `yC ≠ v` and `yCPlus =
Optimization.convexProj C u` when `yC = v`, so separate `yC ∈ C` and `0 ≤ ε` hypotheses are
unnecessary). -/
theorem prop4_inexactProj_dist_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) {ε : ℝ}
    {yC v u yCPlus : EuclideanSpace ℝ (Fin n)}
    (hyCPlus : yCPlus ∈ Optimization.inexactProjSet C ε yC v u) :
    ‖yCPlus - Optimization.convexProj C u‖ ≤ Real.sqrt (2 * ε) * ‖yC - v‖ :=
  Optimization.norm_sub_convexProj_le_of_mem_inexactProjSet hCne hCcl hC hyCPlus

end InexactProjection

/-! ### 3. Inexact reflection operator (Definition 2 & Proposition 5) -/

section InexactReflection

/-- Definition 2 (inexact reflection operator): `z ∈ Optimization.inexactReflectSet C ε yC v u`
holds if and only if `z = (2 : ℝ) • yPlus - u` for some feasible inexact projection
`yPlus ∈ Optimization.inexactProjSet C ε yC v u`. -/
theorem def2_inexactReflect_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    {yC v u z : EuclideanSpace ℝ (Fin n)} :
    z ∈ Optimization.inexactReflectSet C ε yC v u ↔
      ∃ yPlus ∈ Optimization.inexactProjSet C ε yC v u, (2 : ℝ) • yPlus - u = z :=
  Optimization.mem_inexactReflectSet_iff

/-- Proposition 5 (perturbed nonexpansiveness of the inexact reflection operator): for a nonempty
closed convex set `C ⊆ EuclideanSpace ℝ (Fin n)` and `yCPlus ∈
Optimization.inexactProjSet C ε yC v u`, the reflection `(2 : ℝ) • yCPlus - u` belongs to
`Optimization.inexactReflectSet C ε yC v u`, the exact reflection satisfies
`Optimization.convexReflect C wbar = (2 : ℝ) • Optimization.convexProj C wbar - wbar`, and
`‖((2 : ℝ) • yCPlus - u) - ((2 : ℝ) • Optimization.convexProj C wbar - wbar)‖ ^ 2 ≤
‖u - wbar‖ ^ 2 + 4 * ε * ‖yC - v‖ ^ 2`. The stray unused parameter `δ ≥ 0` (along with ambient
`yC ∈ C` and `ε ≥ 0` assumptions) from the printed header is omitted. -/
theorem prop5_inexactReflect_nonexpansive {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) {ε : ℝ}
    {yC v u wbar yCPlus : EuclideanSpace ℝ (Fin n)}
    (hyCPlus : yCPlus ∈ Optimization.inexactProjSet C ε yC v u) :
    (2 : ℝ) • yCPlus - u ∈ Optimization.inexactReflectSet C ε yC v u ∧
      Optimization.convexReflect C wbar =
        (2 : ℝ) • Optimization.convexProj C wbar - wbar ∧
      ‖((2 : ℝ) • yCPlus - u) -
          ((2 : ℝ) • Optimization.convexProj C wbar - wbar)‖ ^ 2 ≤
        ‖u - wbar‖ ^ 2 + 4 * ε * ‖yC - v‖ ^ 2 := by
  refine ⟨Optimization.mem_inexactReflectSet_iff.mpr ⟨yCPlus, hyCPlus, rfl⟩,
    Optimization.convexReflect_apply C wbar, ?_⟩
  rw [← Optimization.convexReflect_apply C wbar]
  exact Optimization.norm_sub_convexReflect_sq_le_of_mem_inexactProjSet hCne hCcl hC hyCPlus

end InexactReflection

/-! ### 4. Inexact Douglas–Rachford operator (Definition 3, Remark 2, & Proposition 6) -/

section InexactDouglasRachford

/-- Definition 3 (projection-update characterization): `w` belongs to
`Optimization.inexactDouglasRachfordSet A B ε δ yA yB u` if and only if `w = u + yBPlus - yAPlus`
for some `yAPlus ∈ Optimization.inexactProjSet A ε yA yB u` and
`yBPlus ∈ Optimization.inexactProjSet B δ yB yA ((2 : ℝ) • yAPlus - u)`. -/
theorem def3_mem_inexactDR_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {ε δ : ℝ}
    {yA yB u w : EuclideanSpace ℝ (Fin n)} :
    w ∈ Optimization.inexactDouglasRachfordSet A B ε δ yA yB u ↔
      ∃ yAPlus ∈ Optimization.inexactProjSet A ε yA yB u,
        ∃ yBPlus ∈ Optimization.inexactProjSet B δ yB yA ((2 : ℝ) • yAPlus - u),
          u + yBPlus - yAPlus = w :=
  Optimization.mem_inexactDouglasRachfordSet_iff

/-- Definition 3 (equivalence with averaged composition of inexact reflections):
`Optimization.inexactDouglasRachfordSet A B ε δ yA yB u` equals the `(1 / 2)`-averaged image of
`⋃ r ∈ Optimization.inexactReflectSet A ε yA yB u, Optimization.inexactReflectSet B δ yB yA r`
with `u`. -/
theorem def3_inexactDR_eq_reflect {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n)))
    (ε δ : ℝ) (yA yB u : EuclideanSpace ℝ (Fin n)) :
    Optimization.inexactDouglasRachfordSet A B ε δ yA yB u =
      (fun z ↦ (1 / 2 : ℝ) • (z + u)) ''
        ⋃ r ∈ Optimization.inexactReflectSet A ε yA yB u,
          Optimization.inexactReflectSet B δ yB yA r :=
  Optimization.inexactDouglasRachfordSet_eq_reflect A B ε δ yA yB u

/-- Remark 2 (recovery of exact operators at zero forcing parameters): for nonempty closed convex
sets `A, B ⊆ EuclideanSpace ℝ (Fin n)` and any `yA, yB, u`, setting `ε = 0` and `δ = 0` collapses
`Optimization.inexactProjSet A 0 yA yB u`, `Optimization.inexactReflectSet A 0 yA yB u`, and
`Optimization.inexactDouglasRachfordSet A B 0 0 yA yB u` to the exact singletons
`{Optimization.convexProj A u}`, `{Optimization.convexReflect A u}`, and
`{Optimization.douglasRachfordOp A B u}`. -/
theorem remark2_zero_params {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (yA yB u : EuclideanSpace ℝ (Fin n)) :
    Optimization.inexactProjSet A 0 yA yB u = {Optimization.convexProj A u} ∧
      Optimization.inexactReflectSet A 0 yA yB u = {Optimization.convexReflect A u} ∧
      Optimization.inexactDouglasRachfordSet A B 0 0 yA yB u =
        {Optimization.douglasRachfordOp A B u} :=
  ⟨Optimization.inexactProjSet_zero_eq_singleton hAne hAcl hAc yA yB u,
    Optimization.inexactReflectSet_zero_eq_singleton hAne hAcl hAc yA yB u,
    Optimization.inexactDouglasRachfordSet_zero_eq_singleton
      hAne hAcl hAc hBne hBcl hBc yA yB u⟩

/-- Proposition 6 (one-step quasi-Fejér inequality for the inexact Douglas–Rachford operator):
for nonempty closed convex sets `A, B ⊆ EuclideanSpace ℝ (Fin n)`, any fixed point
`xbar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B)`, and any inexact step
`yAPlus ∈ Optimization.inexactProjSet A ε yA yB x`,
`yBPlus ∈ Optimization.inexactProjSet B δ yB yA ((2 : ℝ) • yAPlus - x)`, and
`xPlus = x + yBPlus - yAPlus`, we have
`‖xPlus - xbar‖ ^ 2 ≤ ‖x - xbar‖ ^ 2 - ‖x - xPlus‖ ^ 2 + 2 * (ε + δ) * ‖yA - yB‖ ^ 2`.
Note that `(A ∩ B).Nonempty` is already entailed by `hxbar` when `A, B` are nonempty closed convex,
and separate `yA ∈ A`, `yB ∈ B`, `0 ≤ ε`, `0 ≤ δ` hypotheses are not needed once `hyAPlus` and
`hyBPlus` hold. -/
theorem prop6_inexactDR_fejer_step {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B) {ε δ : ℝ}
    {yA yB x xbar yAPlus yBPlus xPlus : EuclideanSpace ℝ (Fin n)}
    (hxbar : xbar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B))
    (hyAPlus : yAPlus ∈ Optimization.inexactProjSet A ε yA yB x)
    (hyBPlus : yBPlus ∈ Optimization.inexactProjSet B δ yB yA ((2 : ℝ) • yAPlus - x))
    (hxPlus : xPlus = x + yBPlus - yAPlus) :
    ‖xPlus - xbar‖ ^ 2 ≤
      ‖x - xbar‖ ^ 2 - ‖x - xPlus‖ ^ 2 + 2 * (ε + δ) * ‖yA - yB‖ ^ 2 :=
  Optimization.norm_sub_sq_le_of_mem_inexactProjSet_douglasRachford
    hAne hAcl hAc hBne hBcl hBc hxbar hyAPlus hyBPlus hxPlus

end InexactDouglasRachford

/-! ### 5. Joint concrete witness on `EuclideanSpace ℝ (Fin 2)` -/

section Fin2Witness

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma e0_ne_zero_fin2 :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp at h0

private lemma norm_sq_e0_fin2 :
    ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
  rw [norm_sq_fin2]
  norm_num

/-- Concrete two-dimensional witness in `EuclideanSpace ℝ (Fin 2)` on the closed unit disk
`A = Metric.closedBall 0 1` and intersecting closed half-space
`B = Optimization.closedHalfSpace (1, 0) (1 / 2)` with feasible distinct anchors `yA = (-1, 0) ∈ A`
and `yB = (1, 0) ∈ B`, tolerances `ε = δ = 1 / 8` (`2 * (ε + δ) = 1 / 2 < 1`), fixed point
`xbar = (1 / 2, 0) ∈ A ∩ B`, iterate `x = (2, 0)`, and strictly inexact projections
`yAPlus = (3 / 4, 0) ≠ Optimization.convexProj A x` and
`yBPlus = (5 / 8, 0) ≠ Optimization.convexProj B ((2 : ℝ) • yAPlus - x)`, jointly instantiating
Propositions 3, 4, 5, and 6 with `xPlus = x + yBPlus - yAPlus = (15 / 8, 0) ≠
Optimization.douglasRachfordOp A B x`. -/
theorem inexactOperators_fin2_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Optimization.closedHalfSpace e₀ (1 / 2)
    let yA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let yB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let yAPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
    let yBPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 8, 0]
    let xPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![15 / 8, 0]
    let ε : ℝ := 1 / 8
    let δ : ℝ := 1 / 8
    IsCompact A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧
      yA ∈ A ∧ yB ∈ B ∧ yA ≠ yB ∧
      xbar ∈ A ∩ B ∧ xbar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B) ∧
      yAPlus ∈ Optimization.inexactProjSet A ε yA yB x ∧
      yAPlus ≠ Optimization.convexProj A x ∧
      yBPlus ∈ Optimization.inexactProjSet B δ yB yA ((2 : ℝ) • yAPlus - x) ∧
      yBPlus ≠ Optimization.convexProj B ((2 : ℝ) • yAPlus - x) ∧
      xPlus ∈ Optimization.inexactDouglasRachfordSet A B ε δ yA yB x ∧
      xPlus ≠ Optimization.douglasRachfordOp A B x ∧
      ‖yAPlus - Optimization.convexProj A xbar‖ ^ 2 ≤
        ‖x - xbar‖ ^ 2 - ‖(x - yAPlus) - (xbar - Optimization.convexProj A xbar)‖ ^ 2 +
          2 * ε * ‖yA - yB‖ ^ 2 ∧
      ‖yAPlus - Optimization.convexProj A x‖ ≤ Real.sqrt (2 * ε) * ‖yA - yB‖ ∧
      ((2 : ℝ) • yAPlus - x ∈ Optimization.inexactReflectSet A ε yA yB x ∧
        ‖((2 : ℝ) • yAPlus - x) -
            ((2 : ℝ) • Optimization.convexProj A xbar - xbar)‖ ^ 2 ≤
          ‖x - xbar‖ ^ 2 + 4 * ε * ‖yA - yB‖ ^ 2) ∧
      ‖xPlus - xbar‖ ^ 2 ≤
        ‖x - xbar‖ ^ 2 - ‖x - xPlus‖ ^ 2 + 2 * (ε + δ) * ‖yA - yB‖ ^ 2 := by
  intro A e₀ B yA yB x xbar yAPlus yBPlus xPlus ε δ
  have hAne : A.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hAcmp : IsCompact A := isCompact_closedBall 0 1
  have hAcl : IsClosed A := Metric.isClosed_closedBall
  have hAc : Convex ℝ A := convex_closedBall 0 1
  have hBne : B.Nonempty := Optimization.nonempty_closedHalfSpace e0_ne_zero_fin2 (1 / 2)
  have hBcl : IsClosed B := Optimization.isClosed_closedHalfSpace e₀ (1 / 2)
  have hBc : Convex ℝ B := Optimization.convex_closedHalfSpace e₀ (1 / 2)
  have hyA : yA ∈ A := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖yA‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [yA]
    nlinarith [norm_nonneg yA]
  have hyB : yB ∈ B := by
    rw [Optimization.mem_closedHalfSpace_iff, inner_fin2]
    simp [e₀, yB]
    norm_num
  have hyAB_ne : yA ≠ yB := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [yA, yB] at h0
    norm_num at h0
  have hyAB_sq : ‖yA - yB‖ ^ 2 = 4 := by
    rw [norm_sq_fin2]
    simp [yA, yB]
    norm_num
  have hxbarA : xbar ∈ A := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖xbar‖ ^ 2 = 1 / 4 := by rw [norm_sq_fin2]; simp [xbar]; norm_num
    nlinarith [norm_nonneg xbar]
  have hxbarB : xbar ∈ B := by
    rw [Optimization.mem_closedHalfSpace_iff, inner_fin2]
    simp [e₀, xbar]
  have hxbar_inter : xbar ∈ A ∩ B := ⟨hxbarA, hxbarB⟩
  have hxbar_fix : xbar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B) :=
    Optimization.mem_fixedPoints_douglasRachfordOp_of_mem_inter hAc hBc hxbar_inter
  have hyAPlus_mem : yAPlus ∈ Optimization.inexactProjSet A ε yA yB x := by
    rw [Optimization.mem_inexactProjSet_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖yAPlus‖ ^ 2 = 9 / 16 := by rw [norm_sq_fin2]; simp [yAPlus]; norm_num
      nlinarith [norm_nonneg yAPlus]
    · rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hsq : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by rw [← norm_sq_fin2]; nlinarith [norm_nonneg z]
      have hz0 : z 0 ≤ 1 := by nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
      rw [inner_fin2, hyAB_sq]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, x, yAPlus, ε]
      linarith
  have hx_projA : Optimization.convexProj A x = e₀ :=
    Optimization.convexProj_closedBall_fin2_witness
  have hyAPlus_ne : yAPlus ≠ Optimization.convexProj A x := by
    rw [hx_projA]
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [yAPlus, e₀] at h0
    norm_num at h0
  have hrA_eq : (2 : ℝ) • yAPlus - x = WithLp.toLp 2 ![-1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [yAPlus, x]; norm_num
  have hyBPlus_mem :
      yBPlus ∈ Optimization.inexactProjSet B δ yB yA ((2 : ℝ) • yAPlus - x) := by
    rw [Optimization.mem_inexactProjSet_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [Optimization.mem_closedHalfSpace_iff, inner_fin2]
      simp [e₀, yBPlus]
      norm_num
    · rw [Optimization.mem_closedHalfSpace_iff, inner_fin2] at hz
      simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at hz
      rw [hrA_eq, norm_sub_rev yB yA, hyAB_sq, inner_fin2]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, yBPlus, δ]
      linarith
  have hrA_projB :
      Optimization.convexProj B ((2 : ℝ) • yAPlus - x) = xbar := by
    rw [hrA_eq, Optimization.convexProj_closedHalfSpace e0_ne_zero_fin2 (1 / 2), norm_sq_e0_fin2,
      inner_fin2]
    ext i
    fin_cases i <;> simp [xbar]; norm_num
  have hyBPlus_ne :
      yBPlus ≠ Optimization.convexProj B ((2 : ℝ) • yAPlus - x) := by
    rw [hrA_projB]
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [yBPlus, xbar] at h0
    norm_num at h0
  have hxPlus_eq : xPlus = x + yBPlus - yAPlus := by
    ext i
    fin_cases i <;> simp [xPlus, x, yBPlus, yAPlus]; norm_num
  have hxPlus_mem : xPlus ∈ Optimization.inexactDouglasRachfordSet A B ε δ yA yB x :=
    Optimization.mem_inexactDouglasRachfordSet_iff.mpr
      ⟨yAPlus, hyAPlus_mem, yBPlus, hyBPlus_mem, hxPlus_eq.symm⟩
  have hxPlus_ne_DR : xPlus ≠ Optimization.douglasRachfordOp A B x := by
    have hrA_exact : Optimization.convexReflect A x = 0 := by
      rw [Optimization.convexReflect_apply, hx_projA]
      ext i
      fin_cases i <;> simp [e₀, x]
    have hDR_x : Optimization.douglasRachfordOp A B x = WithLp.toLp 2 ![3 / 2, 0] := by
      rw [Optimization.douglasRachfordOp_eq_add_sub, hx_projA, hrA_exact,
        Optimization.closedHalfSpace_fin2_witness.2.2.2.1]
      ext i
      fin_cases i <;> simp [x, e₀]; norm_num
    rw [hDR_x]
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [xPlus] at h0
    norm_num at h0
  have hprop3 := prop3_inexactProj_firm_nonexpansive hAne hAcl hAc (wbar := xbar) hyAPlus_mem
  have hprop4 := prop4_inexactProj_dist_le hAne hAcl hAc hyAPlus_mem
  have hprop5 := prop5_inexactReflect_nonexpansive hAne hAcl hAc (wbar := xbar) hyAPlus_mem
  have hprop6 := prop6_inexactDR_fejer_step hAne hAcl hAc hBne hBcl hBc hxbar_fix
    hyAPlus_mem hyBPlus_mem hxPlus_eq
  exact ⟨hAcmp, hAc, hBcl, hBc, hyA, hyB, hyAB_ne, hxbar_inter, hxbar_fix, hyAPlus_mem,
    hyAPlus_ne, hyBPlus_mem, hyBPlus_ne, hxPlus_mem, hxPlus_ne_DR, hprop3, hprop4,
    ⟨hprop5.1, hprop5.2.2⟩, hprop6⟩

end Fin2Witness

end Papers.arxiv_2105_13005
