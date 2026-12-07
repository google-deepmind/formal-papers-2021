/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2105_13005.InexactOperators
public import Papers.arxiv_2105_13005.Preliminaries

/-!
# Approximate Douglas–Rachford Algorithm and Convergence (`arXiv:2105.13005`, Section 4)

Formalization of Section 4 (lines 269–355) of
`main.tex` (R. Díaz Millán, O. P. Ferreira, and J. Ugon,
*"Approximate Douglas-Rachford algorithm for two-sets convex feasibility problems"*,
`arXiv:2105.13005v2`, dedicated under CC0 1.0) on `EuclideanSpace ℝ (Fin n)`, connecting the
preliminaries (`Preliminaries.lean`), Conditional Gradient and inexact operators
(`InexactOperators.lean`), and general Hilbert/proper-space Douglas–Rachford infrastructure
(`Optimization.douglasRachfordOp`, `Optimization.inexactProjSet`,
`Optimization.inexactDouglasRachfordSet`, `Optimization.IsInexactDRSeq`,
`Optimization.IsCondGProjSeq`):

1. **Classical Douglas–Rachford iteration (Eq. (14))**: algebraic equivalence between
   the averaged reflection formula, composition form, and `Optimization.douglasRachfordOp`,
   together with convergence to a fixed point of `Optimization.douglasRachfordOp A B`.
2. **Approximate Douglas–Rachford (`ApDR`) algorithm (Algorithm 2)**:
   characterization via `Optimization.IsInexactDRSeq`, step membership in
   `Optimization.inexactDouglasRachfordSet` (Eq. (17)), stopping feasibility upon
   `yB (k + 1) = yA (k + 1)`, general trajectory existence, and explicit coupled runs driven by
   finitely terminating `CondG` subroutines (both when both projections use `CondG` and when the
   `B`-projection is exact).
3. **Section 4 remarks**: exact Douglas–Rachford operator recovery at zero forcing parameters
   `ε = 0, δ = 0`, acceptance of exact projections inside `Optimization.inexactProjSet`, and
   closed-form acceptance for `Optimization.closedHalfSpace`.
4. **Global convergence (Theorem 7)**: strong convergence of `x`, `yA`, and
   `yB` whenever `A` is compact convex, `B` is closed convex, `(A ∩ B).Nonempty`, and
   `2 * (ε (k + 1) + δ (k + 1)) ≤ εbar < 1`, generalizing to `εbar = 0`.
5. **Exact second-projection special case (Corollary 8)**: convergence when
   `yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))` and
   `2 * ε (k + 1) ≤ εbar < 1`.
6. **Two-dimensional Euclidean non-vacuity witness**: concrete strictly inexact trajectory on the
   closed unit disk and an intersecting closed half-space instantiating Theorem 7 and Corollary 8.

## Main declarations

- **Classical DR iteration**:
  `Papers.arxiv_2105_13005.classicDR_step_eq`,
  `Papers.arxiv_2105_13005.classicDR_iter_tendsto`.
- **Algorithm 2**:
  `Papers.arxiv_2105_13005.alg2_seq_iff`,
  `Papers.arxiv_2105_13005.alg2_next_mem_inexactDR`,
  `Papers.arxiv_2105_13005.alg2_stopping_solution`,
  `Papers.arxiv_2105_13005.alg2_exists_trajectory`,
  `Papers.arxiv_2105_13005.alg2_exists_condG_run`,
  `Papers.arxiv_2105_13005.alg2_exists_condG_exact_second_run`.
- **Section 4 remarks**:
  `Papers.arxiv_2105_13005.section4_remark_exact_recovery`,
  `Papers.arxiv_2105_13005.section4_remark_exact_proj_accepted`.
- **Theorem 7 & Corollary 8**:
  `Papers.arxiv_2105_13005.theorem7_apdr_convergence`,
  `Papers.arxiv_2105_13005.theorem7_apdr_yB_convergence`,
  `Papers.arxiv_2105_13005.corollary8_apdr_exact_second_proj`.
- **Non-vacuity witness**:
  `Papers.arxiv_2105_13005.apdrAlgorithm_fin2_witness`.

## Source correspondence

Read against Section 4 (lines 269–355) of
`main.tex` (`arXiv:2105.13005v2`):

- Eq. (14) (lines 272–274):
  `Papers.arxiv_2105_13005.classicDR_step_eq`,
  `Papers.arxiv_2105_13005.classicDR_iter_tendsto`.
- Algorithm 2 (Eq. (15), Eq. (16), Eq. (17), lines 277–296):
  `Papers.arxiv_2105_13005.alg2_seq_iff`,
  `Papers.arxiv_2105_13005.alg2_next_mem_inexactDR`,
  `Papers.arxiv_2105_13005.alg2_stopping_solution`,
  `Papers.arxiv_2105_13005.alg2_exists_trajectory`,
  `Papers.arxiv_2105_13005.alg2_exists_condG_run`,
  `Papers.arxiv_2105_13005.alg2_exists_condG_exact_second_run`.
- Remark on zero forcing parameters (lines 297–311):
  `Papers.arxiv_2105_13005.section4_remark_exact_recovery`.
- Remark on accepting exact projections (lines 312–314):
  `Papers.arxiv_2105_13005.section4_remark_exact_proj_accepted`.
- Theorem 7 (lines 316–347):
  `Papers.arxiv_2105_13005.theorem7_apdr_convergence`,
  `Papers.arxiv_2105_13005.theorem7_apdr_yB_convergence`.
- Corollary 8 (lines 348–355):
  `Papers.arxiv_2105_13005.corollary8_apdr_exact_second_proj`.
- Two-dimensional Euclidean non-vacuity witness:
  `Papers.arxiv_2105_13005.apdrAlgorithm_fin2_witness`.

## Formalization notes

Formalization notes for Section 4 of `main.tex`
(`arXiv:2105.13005v2`):

1. **Unused `εbar ≠ 0` and omitted standing convexity/closedness hypotheses in Theorem 7 &
   Corollary 8 (lines 317 & 350)**: both statements add `εbar ≠ 0` (used only to write `0 < εbar`
   at line 332, whereas the proof only uses `0 < 1 - εbar`, i.e. `εbar < 1`) and suppress the
   standing Section 2 assumptions `Convex ℝ A`, `IsClosed B`, `Convex ℝ B`. Here
   `theorem7_apdr_convergence`, `theorem7_apdr_yB_convergence`, and
   `corollary8_apdr_exact_second_proj` make those standing convexity/closedness hypotheses explicit
   and omit `εbar ≠ 0`, strictly generalizing to the exact case `εbar = 0`.
2. **Stopping justification (line 296)**: the prose attributes `y_A^k = y_B^k ∈ A ∩ B` to
   Proposition 2, which concerns exact fixed points of `T_{A,B}` rather than
   `x^k ∈ T_{A,B}^{\epsilon_k,\delta_k}(y_A^{k-1}, y_B^{k-1}, x^k)`; feasibility of `y_A^k = y_B^k`
   instead follows directly from `y_A^k ∈ A` and `y_B^k ∈ B` (`alg2_stopping_solution`).
3. **Minor typographical slips**: line 308 writes `R_B(x^k)` instead of `R_B(R_A(x^k))`; line 310
   writes "last inequality" for "last equality" and "Conditional Douglas-Rachford algorithm" for
   "Approximate Douglas-Rachford algorithm"; line 320 writes `y_A^+ = y_A^{k-1}, y_B^+ = y_B^{k-1}`
   instead of `y_A^k, y_B^k`; line 344 prints `lim_{j → +∞}` instead of `lim_{k → +∞}`.
-/

public section

namespace Papers.arxiv_2105_13005

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Classical Douglas–Rachford iteration -/

section ClassicalDouglasRachford

/-- Algebraic identity for the classical Douglas–Rachford step:
`(1 / 2 : ℝ) • (Optimization.convexReflect B (Optimization.convexReflect A x) + x)` equals
`(1 / 2 : ℝ) • ((Optimization.convexReflect B ∘ Optimization.convexReflect A + id) x)` and
`Optimization.douglasRachfordOp A B x`. -/
theorem classicDR_step_eq {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) • (Optimization.convexReflect B (Optimization.convexReflect A x) + x) =
        (1 / 2 : ℝ) •
          (((Optimization.convexReflect B ∘ Optimization.convexReflect A + id) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) ∧
      (1 / 2 : ℝ) •
          (((Optimization.convexReflect B ∘ Optimization.convexReflect A + id) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) =
        Optimization.douglasRachfordOp A B x :=
  ⟨rfl, (douglasRachford_eq_half_reflect_comp A B x).symm⟩

/-- Convergence of the classical Douglas–Rachford iteration: for closed convex subsets
`A, B ⊆ EuclideanSpace ℝ (Fin n)` with `(A ∩ B).Nonempty`, any sequence satisfying
`x (k + 1) = (1 / 2 : ℝ) • (R_B (R_A (x k)) + x k)` for all `k : ℕ` converges to some fixed point
`xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B)`. -/
theorem classicDR_iter_tendsto {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k : ℕ, x (k + 1) =
      (1 / 2 : ℝ) •
        (Optimization.convexReflect B (Optimization.convexReflect A (x k)) + x k)) :
    ∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
      Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
  have hiter : ∀ k : ℕ, x k = (Optimization.douglasRachfordOp A B)^[k] (x 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      have hstep := classicDR_step_eq A B (x m)
      rw [hx m, hstep.1, hstep.2, ih, Function.iterate_succ_apply']
  obtain ⟨xStar, hxStar, hlim, -, -⟩ :=
    Optimization.exists_mem_fixedPoints_tendsto_iterate_douglasRachfordOp
      hAcl hAc hBcl hBc hAB (x 0)
  exact ⟨xStar, hxStar, hlim.congr fun k ↦ (hiter k).symm⟩

end ClassicalDouglasRachford

/-! ### 2. Algorithm 2 (`ApDR`) and Conditional Gradient (`CondG`) coupling -/

section Algorithm2

/-- Explicit characterization of an Approximate Douglas–Rachford (`ApDR`) sequence triple
`(x, yA, yB)` via `Optimization.IsInexactDRSeq A B ε δ x yA yB`: initial feasibility `yA 0 ∈ A`,
`yB 0 ∈ B`, relative feasible inexact projection updates onto `A` and `B`, and the extrapolation
step `x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)`. -/
theorem alg2_seq_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {ε δ : ℕ → ℝ}
    {x yA yB : ℕ → EuclideanSpace ℝ (Fin n)} :
    Optimization.IsInexactDRSeq A B ε δ x yA yB ↔
      yA 0 ∈ A ∧ yB 0 ∈ B ∧ ∀ k : ℕ,
        yA (k + 1) ∈ Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1)) ∧
        yB (k + 1) ∈
          Optimization.inexactProjSet B (δ (k + 1)) (yB k) (yA k)
            ((2 : ℝ) • yA (k + 1) - x (k + 1)) ∧
        x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) :=
  Optimization.isInexactDRSeq_iff

/-- Step inclusion in the relative inexact Douglas–Rachford operator set: along any
`Optimization.IsInexactDRSeq A B ε δ x yA yB` trajectory, `x (k + 2)` lies in
`Optimization.inexactDouglasRachfordSet A B (ε (k + 1)) (δ (k + 1)) (yA k) (yB k) (x (k + 1))`. -/
theorem alg2_next_mem_inexactDR {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {ε δ : ℕ → ℝ}
    {x yA yB : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsInexactDRSeq A B ε δ x yA yB) (k : ℕ) :
    x (k + 2) ∈
      Optimization.inexactDouglasRachfordSet A B
        (ε (k + 1)) (δ (k + 1)) (yA k) (yB k) (x (k + 1)) :=
  def3_mem_inexactDR_iff.mpr
    ⟨yA (k + 1), ((alg2_seq_iff.mp hseq).2.2 k).1,
      yB (k + 1), ((alg2_seq_iff.mp hseq).2.2 k).2.1,
      ((alg2_seq_iff.mp hseq).2.2 k).2.2.symm⟩

/-- Stopping validity for Approximate Douglas–Rachford: if `yB (k + 1) = yA (k + 1)` at step `k`
of `Optimization.IsInexactDRSeq A B ε δ x yA yB`, then `yA (k + 1) ∈ A ∩ B`,
`yB (k + 1) ∈ A ∩ B`, `x (k + 2) = x (k + 1)`, and `x (k + 1)` belongs to
`Optimization.inexactDouglasRachfordSet A B (ε (k + 1)) (δ (k + 1)) (yA k) (yB k) (x (k + 1))`. -/
theorem alg2_stopping_solution {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} {ε δ : ℕ → ℝ}
    {x yA yB : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsInexactDRSeq A B ε δ x yA yB) {k : ℕ}
    (hstop : yB (k + 1) = yA (k + 1)) :
    yA (k + 1) ∈ A ∩ B ∧ yB (k + 1) ∈ A ∩ B ∧ x (k + 2) = x (k + 1) ∧
      x (k + 1) ∈
        Optimization.inexactDouglasRachfordSet A B
          (ε (k + 1)) (δ (k + 1)) (yA k) (yB k) (x (k + 1)) := by
  have hk := (alg2_seq_iff.mp hseq).2.2 k
  have hyA : yA (k + 1) ∈ A := (def1_mem_inexactProj_iff.mp hk.1).1
  have hyB : yB (k + 1) ∈ B := (def1_mem_inexactProj_iff.mp hk.2.1).1
  have hx_eq : x (k + 2) = x (k + 1) := by
    rw [hk.2.2, hstop, add_sub_cancel_right]
  have hnext :
      x (k + 1) ∈
        Optimization.inexactDouglasRachfordSet A B
          (ε (k + 1)) (δ (k + 1)) (yA k) (yB k) (x (k + 1)) :=
    def3_mem_inexactDR_iff.mpr ⟨yA (k + 1), hk.1, yB (k + 1), hk.2.1, hk.2.2.symm.trans hx_eq⟩
  exact ⟨⟨hyA, hstop ▸ hyB⟩, ⟨hstop.symm ▸ hyA, hyB⟩, hx_eq, hnext⟩

/-- Existence of an `Optimization.IsInexactDRSeq` trajectory on closed convex subsets
`A, B ⊆ EuclideanSpace ℝ (Fin n)` from any feasible initial pair `yA₀ ∈ A`, `yB₀ ∈ B` and
starting point `x₁` under nonnegative tolerances `ε, δ`, together with feasibility invariance
`yA k ∈ A` and `yB k ∈ B` for all `k : ℕ`. -/
theorem alg2_exists_trajectory {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcl : IsClosed A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    {ε δ : ℕ → ℝ} (hε : ∀ k : ℕ, 0 ≤ ε k) (hδ : ∀ k : ℕ, 0 ≤ δ k)
    {yA₀ yB₀ : EuclideanSpace ℝ (Fin n)} (hyA₀ : yA₀ ∈ A) (hyB₀ : yB₀ ∈ B)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    ∃ x yA yB : ℕ → EuclideanSpace ℝ (Fin n),
      yA 0 = yA₀ ∧ yB 0 = yB₀ ∧ x 1 = x₁ ∧
      Optimization.IsInexactDRSeq A B ε δ x yA yB ∧
      (∀ k : ℕ, yA k ∈ A) ∧ (∀ k : ℕ, yB k ∈ B) := by
  obtain ⟨x, yA, yB, h0A, h0B, h1x, hseq⟩ :=
    Optimization.exists_isInexactDRSeq hAcl hAc hBcl hBc hε hδ hyA₀ hyB₀ x₁
  exact ⟨x, yA, yB, h0A, h0B, h1x, hseq, hseq.yA_mem, hseq.yB_mem⟩

private lemma condG_step_exists {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hCcmp : IsCompact C) (hC : Convex ℝ C) {y v : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ C) {tol : ℝ} (htol : 0 < tol) (hyv : y ≠ v)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∃ yPlus : EuclideanSpace ℝ (Fin n),
      (∃ w z : ℕ → EuclideanSpace ℝ (Fin n), ∃ l : ℕ,
        Optimization.IsCondGProjSeq C u y w z ∧
        ⟪u - w l, z l - w l⟫_ℝ ≤ tol * ‖y - v‖ ^ 2 ∧
        yPlus = w l) ∧
      yPlus ∈ Optimization.inexactProjSet C tol y v u ∧
      yPlus ∈ C := by
  obtain ⟨w, z, hseq⟩ := alg1_exists_condGSeq ⟨y, hy⟩ hCcmp u y
  obtain ⟨l, hstop, hmem⟩ := alg1_condG_terminates hCcmp hC hy htol hyv hseq
  exact ⟨w l, ⟨w, z, l, hseq, hstop, rfl⟩, hmem, (def1_mem_inexactProj_iff.mp hmem).1⟩

/-- Existence of a Conditional-Gradient-driven Approximate Douglas–Rachford (`ApDR`) run for
compact convex subsets `A, B ⊆ EuclideanSpace ℝ (Fin n)`, feasible initial anchors `yA₀ ∈ A`,
`yB₀ ∈ B`, initial point `x₁`, and positive tolerances `∀ k, 0 < ε (k + 1)` and
`∀ k, 0 < δ (k + 1)`: either there is a finite run reaching `yA K = yB K ∈ A ∩ B` where every
preceding step `k < K` has `yA k ≠ yB k` and computes both `yA (k + 1)` and `yB (k + 1)` via
finitely terminating `Optimization.IsCondGProjSeq` trajectories, or there is an infinite
`Optimization.IsInexactDRSeq A B ε δ x yA yB` trajectory where at every step `k : ℕ` one has
`yA k ≠ yB k` and both `yA (k + 1)` and `yB (k + 1)` are outputs of finitely terminating
`Optimization.IsCondGProjSeq` trajectories. -/
theorem alg2_exists_condG_run {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcmp : IsCompact A) (hAc : Convex ℝ A) (hBcmp : IsCompact B) (hBc : Convex ℝ B)
    {ε δ : ℕ → ℝ} (hε : ∀ k : ℕ, 0 < ε (k + 1)) (hδ : ∀ k : ℕ, 0 < δ (k + 1))
    {yA₀ yB₀ : EuclideanSpace ℝ (Fin n)} (hyA₀ : yA₀ ∈ A) (hyB₀ : yB₀ ∈ B)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    (∃ (K : ℕ) (x yA yB : ℕ → EuclideanSpace ℝ (Fin n)),
      yA 0 = yA₀ ∧ yB 0 = yB₀ ∧ x 1 = x₁ ∧
      yA K = yB K ∧ yA K ∈ A ∩ B ∧
      (∀ k : ℕ, k ≤ K → yA k ∈ A ∧ yB k ∈ B) ∧
      ∀ k : ℕ, k < K →
        yA k ≠ yB k ∧
        (∃ wA zA : ℕ → EuclideanSpace ℝ (Fin n), ∃ lA : ℕ,
          Optimization.IsCondGProjSeq A (x (k + 1)) (yA k) wA zA ∧
          ⟪x (k + 1) - wA lA, zA lA - wA lA⟫_ℝ ≤ ε (k + 1) * ‖yA k - yB k‖ ^ 2 ∧
          yA (k + 1) = wA lA ∧
          yA (k + 1) ∈
            Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1))) ∧
        (∃ wB zB : ℕ → EuclideanSpace ℝ (Fin n), ∃ lB : ℕ,
          Optimization.IsCondGProjSeq B ((2 : ℝ) • yA (k + 1) - x (k + 1)) (yB k) wB zB ∧
          ⟪((2 : ℝ) • yA (k + 1) - x (k + 1)) - wB lB, zB lB - wB lB⟫_ℝ ≤
            δ (k + 1) * ‖yB k - yA k‖ ^ 2 ∧
          yB (k + 1) = wB lB ∧
          yB (k + 1) ∈
            Optimization.inexactProjSet B (δ (k + 1)) (yB k) (yA k)
              ((2 : ℝ) • yA (k + 1) - x (k + 1))) ∧
        x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)) ∨
    (∃ x yA yB : ℕ → EuclideanSpace ℝ (Fin n),
      yA 0 = yA₀ ∧ yB 0 = yB₀ ∧ x 1 = x₁ ∧
      Optimization.IsInexactDRSeq A B ε δ x yA yB ∧
      ∀ k : ℕ,
        yA k ≠ yB k ∧
        (∃ wA zA : ℕ → EuclideanSpace ℝ (Fin n), ∃ lA : ℕ,
          Optimization.IsCondGProjSeq A (x (k + 1)) (yA k) wA zA ∧
          ⟪x (k + 1) - wA lA, zA lA - wA lA⟫_ℝ ≤ ε (k + 1) * ‖yA k - yB k‖ ^ 2 ∧
          yA (k + 1) = wA lA) ∧
        (∃ wB zB : ℕ → EuclideanSpace ℝ (Fin n), ∃ lB : ℕ,
          Optimization.IsCondGProjSeq B ((2 : ℝ) • yA (k + 1) - x (k + 1)) (yB k) wB zB ∧
          ⟪((2 : ℝ) • yA (k + 1) - x (k + 1)) - wB lB, zB lB - wB lB⟫_ℝ ≤
            δ (k + 1) * ‖yB k - yA k‖ ^ 2 ∧
          yB (k + 1) = wB lB)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let State := { s : E × E × E // s.2.1 ∈ A ∧ s.2.2 ∈ B }
  let step : ℕ → State → State := fun k cur ↦
    if hneq : cur.1.2.1 ≠ cur.1.2.2 then
      let hA := condG_step_exists hAcmp hAc cur.2.1 (hε k) hneq cur.1.1
      let yANext := Classical.choose hA
      let hyANext := Classical.choose_spec hA
      let hB := condG_step_exists hBcmp hBc cur.2.2 (hδ k) hneq.symm
        ((2 : ℝ) • yANext - cur.1.1)
      let yBNext := Classical.choose hB
      let hyBNext := Classical.choose_spec hB
      ⟨(cur.1.1 + yBNext - yANext, yANext, yBNext), ⟨hyANext.2.2, hyBNext.2.2⟩⟩
    else
      cur
  let state : ℕ → State := Nat.rec ⟨(x₁, yA₀, yB₀), ⟨hyA₀, hyB₀⟩⟩ step
  let x : ℕ → E := fun
    | 0 => x₁
    | k + 1 => (state k).1.1
  let yA : ℕ → E := fun k ↦ (state k).1.2.1
  let yB : ℕ → E := fun k ↦ (state k).1.2.2
  have hstep_spec : ∀ (k : ℕ), yA k ≠ yB k →
      (∃ wA zA : ℕ → E, ∃ lA : ℕ,
        Optimization.IsCondGProjSeq A (x (k + 1)) (yA k) wA zA ∧
        ⟪x (k + 1) - wA lA, zA lA - wA lA⟫_ℝ ≤ ε (k + 1) * ‖yA k - yB k‖ ^ 2 ∧
        yA (k + 1) = wA lA ∧
        yA (k + 1) ∈ Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1))) ∧
      (∃ wB zB : ℕ → E, ∃ lB : ℕ,
        Optimization.IsCondGProjSeq B ((2 : ℝ) • yA (k + 1) - x (k + 1)) (yB k) wB zB ∧
        ⟪((2 : ℝ) • yA (k + 1) - x (k + 1)) - wB lB, zB lB - wB lB⟫_ℝ ≤
          δ (k + 1) * ‖yB k - yA k‖ ^ 2 ∧
        yB (k + 1) = wB lB ∧
        yB (k + 1) ∈
          Optimization.inexactProjSet B (δ (k + 1)) (yB k) (yA k)
            ((2 : ℝ) • yA (k + 1) - x (k + 1))) ∧
      x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) := by
    intro k hneq
    have hstate : state (k + 1) = step k (state k) := rfl
    change (state k).1.2.1 ≠ (state k).1.2.2 at hneq
    let hexA := condG_step_exists hAcmp hAc (state k).2.1 (hε k) hneq (state k).1.1
    have hspecA := Classical.choose_spec hexA
    let hexB := condG_step_exists hBcmp hBc (state k).2.2 (hδ k) hneq.symm
      ((2 : ℝ) • Classical.choose hexA - (state k).1.1)
    have hspecB := Classical.choose_spec hexB
    have hyA_eq : yA (k + 1) = Classical.choose hexA := by
      change (state (k + 1)).1.2.1 = _
      rw [hstate]
      dsimp only [step]
      rw [dite_eq_left hneq]
    have hyB_eq : yB (k + 1) = Classical.choose hexB := by
      change (state (k + 1)).1.2.2 = _
      rw [hstate]
      dsimp only [step]
      rw [dite_eq_left hneq]
    have hx_eq : x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) := by
      change (state (k + 1)).1.1 = (state k).1.1 + yB (k + 1) - yA (k + 1)
      rw [hyA_eq, hyB_eq, hstate]
      dsimp only [step]
      rw [dite_eq_left hneq]
    refine ⟨?_, ?_, hx_eq⟩
    · obtain ⟨⟨wA, zA, lA, hseqA, hstopA, hwA⟩, hmemA, -⟩ := hspecA
      refine ⟨wA, zA, lA, hseqA, hstopA, hyA_eq.trans hwA, ?_⟩
      rw [hyA_eq]
      exact hmemA
    · obtain ⟨⟨wB, zB, lB, hseqB, hstopB, hwB⟩, hmemB, -⟩ := hspecB
      have hyA_symm : Classical.choose hexA = yA (k + 1) := hyA_eq.symm
      have hmemB' : yB (k + 1) ∈
          Optimization.inexactProjSet B (δ (k + 1)) (yB k) (yA k)
            ((2 : ℝ) • yA (k + 1) - x (k + 1)) := by
        change yB (k + 1) ∈
          Optimization.inexactProjSet B (δ (k + 1)) (state k).1.2.2 (state k).1.2.1
            ((2 : ℝ) • yA (k + 1) - (state k).1.1)
        rw [hyB_eq, ← hyA_symm]
        exact hmemB
      rw [hyA_symm] at hseqB hstopB
      exact ⟨wB, zB, lB, hseqB, hstopB, hyB_eq.trans hwB, hmemB'⟩
  by_cases hex : ∃ K : ℕ, yA K = yB K
  · left
    let K := Nat.find hex
    have hK_eq : yA K = yB K := Nat.find_spec hex
    have hK_inter : yA K ∈ A ∩ B := ⟨(state K).2.1, hK_eq ▸ (state K).2.2⟩
    refine ⟨K, x, yA, yB, rfl, rfl, rfl, hK_eq, hK_inter,
      fun k _ ↦ ⟨(state k).2.1, (state k).2.2⟩, fun k hk ↦ ?_⟩
    have hneq : yA k ≠ yB k := Nat.find_min hex hk
    exact ⟨hneq, hstep_spec k hneq⟩
  · right
    push Not at hex
    have hseq : Optimization.IsInexactDRSeq A B ε δ x yA yB := by
      refine alg2_seq_iff.mpr ⟨hyA₀, hyB₀, fun k ↦ ?_⟩
      obtain ⟨⟨wA, zA, lA, -, -, -, hmemA⟩, ⟨wB, zB, lB, -, -, -, hmemB⟩, hx_eq⟩ :=
        hstep_spec k (hex k)
      exact ⟨hmemA, hmemB, hx_eq⟩
    refine ⟨x, yA, yB, rfl, rfl, rfl, hseq, fun k ↦ ?_⟩
    obtain ⟨⟨wA, zA, lA, hseqA, hstopA, hwA, -⟩,
      ⟨wB, zB, lB, hseqB, hstopB, hwB, -⟩, -⟩ := hstep_spec k (hex k)
    exact ⟨hex k, ⟨wA, zA, lA, hseqA, hstopA, hwA⟩, ⟨wB, zB, lB, hseqB, hstopB, hwB⟩⟩

/-- Existence of a Conditional-Gradient-driven Approximate Douglas–Rachford (`ApDR`) run when `A`
is compact convex, `B` is closed convex, `∀ k, 0 < ε (k + 1)`, and the second projection is exact:
`yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))`. Either a finite run
reaches `yA K = yB K ∈ A ∩ B` with every preceding step `k < K` having `yA k ≠ yB k` and a
terminating `Optimization.IsCondGProjSeq` trajectory on `A`, or an infinite
`Optimization.IsInexactDRSeq A B ε (fun _ ↦ 0) x yA yB` trajectory satisfies `yA k ≠ yB k` with
a terminating `Optimization.IsCondGProjSeq` trajectory on `A` and exact projection onto `B` at
every step `k : ℕ`. -/
theorem alg2_exists_condG_exact_second_run {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcmp : IsCompact A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    {ε : ℕ → ℝ} (hε : ∀ k : ℕ, 0 < ε (k + 1))
    {yA₀ yB₀ : EuclideanSpace ℝ (Fin n)} (hyA₀ : yA₀ ∈ A) (hyB₀ : yB₀ ∈ B)
    (x₁ : EuclideanSpace ℝ (Fin n)) :
    (∃ (K : ℕ) (x yA yB : ℕ → EuclideanSpace ℝ (Fin n)),
      yA 0 = yA₀ ∧ yB 0 = yB₀ ∧ x 1 = x₁ ∧
      yA K = yB K ∧ yA K ∈ A ∩ B ∧
      (∀ k : ℕ, k ≤ K → yA k ∈ A ∧ yB k ∈ B) ∧
      ∀ k : ℕ, k < K →
        yA k ≠ yB k ∧
        (∃ wA zA : ℕ → EuclideanSpace ℝ (Fin n), ∃ lA : ℕ,
          Optimization.IsCondGProjSeq A (x (k + 1)) (yA k) wA zA ∧
          ⟪x (k + 1) - wA lA, zA lA - wA lA⟫_ℝ ≤ ε (k + 1) * ‖yA k - yB k‖ ^ 2 ∧
          yA (k + 1) = wA lA ∧
          yA (k + 1) ∈
            Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1))) ∧
        yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) ∧
        x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)) ∨
    (∃ x yA yB : ℕ → EuclideanSpace ℝ (Fin n),
      yA 0 = yA₀ ∧ yB 0 = yB₀ ∧ x 1 = x₁ ∧
      Optimization.IsInexactDRSeq A B ε (fun _ ↦ 0) x yA yB ∧
      ∀ k : ℕ,
        yA k ≠ yB k ∧
        (∃ wA zA : ℕ → EuclideanSpace ℝ (Fin n), ∃ lA : ℕ,
          Optimization.IsCondGProjSeq A (x (k + 1)) (yA k) wA zA ∧
          ⟪x (k + 1) - wA lA, zA lA - wA lA⟫_ℝ ≤ ε (k + 1) * ‖yA k - yB k‖ ^ 2 ∧
          yA (k + 1) = wA lA) ∧
        yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))) := by
  classical
  have hBne : B.Nonempty := ⟨yB₀, hyB₀⟩
  let E := EuclideanSpace ℝ (Fin n)
  let State := { s : E × E × E // s.2.1 ∈ A ∧ s.2.2 ∈ B }
  let step : ℕ → State → State := fun k cur ↦
    if hneq : cur.1.2.1 ≠ cur.1.2.2 then
      let hA := condG_step_exists hAcmp hAc cur.2.1 (hε k) hneq cur.1.1
      let yANext := Classical.choose hA
      let hyANext := Classical.choose_spec hA
      let yBNext := Optimization.convexProj B ((2 : ℝ) • yANext - cur.1.1)
      have hyBNext : yBNext ∈ B := Optimization.convexProj_mem hBne hBcl hBc _
      ⟨(cur.1.1 + yBNext - yANext, yANext, yBNext), ⟨hyANext.2.2, hyBNext⟩⟩
    else
      cur
  let state : ℕ → State := Nat.rec ⟨(x₁, yA₀, yB₀), ⟨hyA₀, hyB₀⟩⟩ step
  let x : ℕ → E := fun
    | 0 => x₁
    | k + 1 => (state k).1.1
  let yA : ℕ → E := fun k ↦ (state k).1.2.1
  let yB : ℕ → E := fun k ↦ (state k).1.2.2
  have hstep_spec : ∀ (k : ℕ), yA k ≠ yB k →
      (∃ wA zA : ℕ → E, ∃ lA : ℕ,
        Optimization.IsCondGProjSeq A (x (k + 1)) (yA k) wA zA ∧
        ⟪x (k + 1) - wA lA, zA lA - wA lA⟫_ℝ ≤ ε (k + 1) * ‖yA k - yB k‖ ^ 2 ∧
        yA (k + 1) = wA lA ∧
        yA (k + 1) ∈ Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1))) ∧
      yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) ∧
      x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) := by
    intro k hneq
    have hstate : state (k + 1) = step k (state k) := rfl
    change (state k).1.2.1 ≠ (state k).1.2.2 at hneq
    have hspecA := Classical.choose_spec
      (condG_step_exists hAcmp hAc (state k).2.1 (hε k) hneq (state k).1.1)
    have hyA_eq : yA (k + 1) = Classical.choose
        (condG_step_exists hAcmp hAc (state k).2.1 (hε k) hneq (state k).1.1) := by
      change (state (k + 1)).1.2.1 = _
      rw [hstate]
      dsimp only [step]
      rw [dite_eq_left hneq]
    have hyB_eq :
        yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) := by
      change (state (k + 1)).1.2.2 =
        Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - (state k).1.1)
      rw [hyA_eq, hstate]
      dsimp only [step]
      rw [dite_eq_left hneq]
    have hx_eq : x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) := by
      change (state (k + 1)).1.1 = (state k).1.1 + yB (k + 1) - yA (k + 1)
      rw [hyB_eq, hyA_eq, hstate]
      dsimp only [step]
      rw [dite_eq_left hneq]
    obtain ⟨⟨wA, zA, lA, hseqA, hstopA, hwA⟩, hmemA, -⟩ := hspecA
    refine ⟨⟨wA, zA, lA, hseqA, hstopA, hyA_eq.trans hwA, ?_⟩, hyB_eq, hx_eq⟩
    rw [hyA_eq]
    exact hmemA
  by_cases hex : ∃ K : ℕ, yA K = yB K
  · left
    let K := Nat.find hex
    have hK_eq : yA K = yB K := Nat.find_spec hex
    have hK_inter : yA K ∈ A ∩ B := ⟨(state K).2.1, hK_eq ▸ (state K).2.2⟩
    refine ⟨K, x, yA, yB, rfl, rfl, rfl, hK_eq, hK_inter,
      fun k _ ↦ ⟨(state k).2.1, (state k).2.2⟩, fun k hk ↦ ?_⟩
    have hneq : yA k ≠ yB k := Nat.find_min hex hk
    exact ⟨hneq, hstep_spec k hneq⟩
  · right
    push Not at hex
    have hseq : Optimization.IsInexactDRSeq A B ε (fun _ ↦ 0) x yA yB := by
      refine alg2_seq_iff.mpr ⟨hyA₀, hyB₀, fun k ↦ ?_⟩
      obtain ⟨⟨wA, zA, lA, -, -, -, hmemA⟩, hyB_eq, hx_eq⟩ := hstep_spec k (hex k)
      refine ⟨hmemA, ?_, hx_eq⟩
      rw [hyB_eq]
      exact (remark1_proj_mem_inexactProj hBne hBcl hBc le_rfl (yB k) (yA k)
        ((2 : ℝ) • yA (k + 1) - x (k + 1))).1
    refine ⟨x, yA, yB, rfl, rfl, rfl, hseq, fun k ↦ ?_⟩
    obtain ⟨⟨wA, zA, lA, hseqA, hstopA, hwA, -⟩, hyB_eq, -⟩ := hstep_spec k (hex k)
    exact ⟨hex k, ⟨wA, zA, lA, hseqA, hstopA, hwA⟩, hyB_eq⟩

end Algorithm2

/-! ### 3. Section 4 remarks: zero-parameter recovery and exact-projection acceptance -/

section Remarks

/-- Zero-tolerance recovery: for nonempty closed convex sets `A, B ⊆ EuclideanSpace ℝ (Fin n)`,
when `ε = 0` and `δ = 0`, any `yAPlus ∈ Optimization.inexactProjSet A 0 yAPrev yBPrev x` and
`yBPlus ∈ Optimization.inexactProjSet B 0 yBPrev yAPrev ((2 : ℝ) • yAPlus - x)` equal the exact
projections `Optimization.convexProj A x` and `Optimization.convexProj B ((2 : ℝ) • yAPlus - x)`,
and the update `x + yBPlus - yAPlus` recovers `Optimization.douglasRachfordOp A B x =
(1 / 2 : ℝ) • (Optimization.convexReflect B (Optimization.convexReflect A x) + x)`. -/
theorem section4_remark_exact_recovery {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    {yAPrev yBPrev x yAPlus yBPlus : EuclideanSpace ℝ (Fin n)}
    (hyA : yAPlus ∈ Optimization.inexactProjSet A 0 yAPrev yBPrev x)
    (hyB : yBPlus ∈ Optimization.inexactProjSet B 0 yBPrev yAPrev ((2 : ℝ) • yAPlus - x)) :
    yAPlus = Optimization.convexProj A x ∧
      yBPlus = Optimization.convexProj B ((2 : ℝ) • yAPlus - x) ∧
      x + yBPlus - yAPlus = Optimization.douglasRachfordOp A B x ∧
      Optimization.douglasRachfordOp A B x =
        (1 / 2 : ℝ) • (Optimization.convexReflect B (Optimization.convexReflect A x) + x) := by
  have hremA := remark2_zero_params hAne hAcl hAc hBne hBcl hBc yAPrev yBPrev x
  have hremB :=
    remark2_zero_params hBne hBcl hBc hAne hAcl hAc yBPrev yAPrev ((2 : ℝ) • yAPlus - x)
  have hyA_eq : yAPlus = Optimization.convexProj A x := by
    rwa [hremA.1, Set.mem_singleton_iff] at hyA
  have hyB_eq : yBPlus = Optimization.convexProj B ((2 : ℝ) • yAPlus - x) := by
    rwa [hremB.1, Set.mem_singleton_iff] at hyB
  have hdr_eq : x + yBPlus - yAPlus = Optimization.douglasRachfordOp A B x := by
    have hmem :
        x + yBPlus - yAPlus ∈ Optimization.inexactDouglasRachfordSet A B 0 0 yAPrev yBPrev x :=
      def3_mem_inexactDR_iff.mpr ⟨yAPlus, hyA, yBPlus, hyB, rfl⟩
    rwa [hremA.2.2, Set.mem_singleton_iff] at hmem
  have hdr_alg :
      x + Optimization.convexProj B (Optimization.convexReflect A x) -
        Optimization.convexProj A x =
      (1 / 2 : ℝ) • (Optimization.convexReflect B (Optimization.convexReflect A x) + x) := by
    rw [← douglasRachford_eq_add_sub A B x]
    exact (classicDR_step_eq A B x).1.symm.trans (classicDR_step_eq A B x).2 |>.symm
  have hdr_refl :
      Optimization.douglasRachfordOp A B x =
        (1 / 2 : ℝ) • (Optimization.convexReflect B (Optimization.convexReflect A x) + x) := by
    rw [douglasRachford_eq_add_sub A B x]
    exact hdr_alg
  exact ⟨hyA_eq, hyB_eq, hdr_eq, hdr_refl⟩

/-- Exact-projection acceptance: for nonempty closed convex sets `A, B ⊆ EuclideanSpace ℝ (Fin n)`
and nonnegative tolerances `0 ≤ ε`, `0 ≤ δ`, exact projections belong to
`Optimization.inexactProjSet`; moreover, for any `a ≠ 0` and `c : ℝ`, the closed-form projection
onto `Optimization.closedHalfSpace a c` belongs to
`Optimization.inexactProjSet (Optimization.closedHalfSpace a c) δ yBPrev yAPrev u`. -/
theorem section4_remark_exact_proj_accepted {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAcl : IsClosed A) (hAc : Convex ℝ A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (c : ℝ)
    (yAPrev yBPrev x yA u : EuclideanSpace ℝ (Fin n)) :
    Optimization.convexProj A x ∈ Optimization.inexactProjSet A ε yAPrev yBPrev x ∧
      Optimization.convexProj B ((2 : ℝ) • yA - x) ∈
        Optimization.inexactProjSet B δ yBPrev yAPrev ((2 : ℝ) • yA - x) ∧
      Optimization.convexProj (Optimization.closedHalfSpace a c) u =
        u + (max (c - ⟪a, u⟫_ℝ) 0 / ‖a‖ ^ 2) • a ∧
      u + (max (c - ⟪a, u⟫_ℝ) 0 / ‖a‖ ^ 2) • a ∈
        Optimization.inexactProjSet (Optimization.closedHalfSpace a c) δ yBPrev yAPrev u := by
  have hA := (remark1_proj_mem_inexactProj hAne hAcl hAc hε yAPrev yBPrev x).1
  have hB := (remark1_proj_mem_inexactProj hBne hBcl hBc hδ yBPrev yAPrev ((2 : ℝ) • yA - x)).1
  have hhalf_eq :
      Optimization.convexProj (Optimization.closedHalfSpace a c) u =
        u + (max (c - ⟪a, u⟫_ℝ) 0 / ‖a‖ ^ 2) • a :=
    Optimization.convexProj_closedHalfSpace ha c u
  have hhalf_mem :
      u + (max (c - ⟪a, u⟫_ℝ) 0 / ‖a‖ ^ 2) • a ∈
        Optimization.inexactProjSet (Optimization.closedHalfSpace a c) δ yBPrev yAPrev u := by
    rw [← hhalf_eq]
    exact (remark1_proj_mem_inexactProj (Optimization.nonempty_closedHalfSpace ha c)
      (Optimization.isClosed_closedHalfSpace a c) (Optimization.convex_closedHalfSpace a c)
      hδ yBPrev yAPrev u).1
  exact ⟨hA, hB, hhalf_eq, hhalf_mem⟩

end Remarks

/-! ### 4. Global convergence of Approximate Douglas–Rachford -/

section Convergence

/-- Global convergence of Approximate Douglas–Rachford: for compact convex
`A ⊆ EuclideanSpace ℝ (Fin n)`, closed convex `B ⊆ EuclideanSpace ℝ (Fin n)` with
`(A ∩ B).Nonempty`, and nonnegative tolerances `ε, δ` satisfying
`2 * (ε (k + 1) + δ (k + 1)) ≤ εbar < 1` for all `k : ℕ` (including `εbar = 0`), any trajectory
satisfying `Optimization.IsInexactDRSeq A B ε δ x yA yB` converges to a fixed point
`xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B)`, and `yA` converges to
`Optimization.convexProj A xStar ∈ A ∩ B`. -/
theorem theorem7_apdr_convergence {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcmp : IsCompact A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) {ε δ : ℕ → ℝ} (hε : ∀ k : ℕ, 0 ≤ ε k)
    (hδ : ∀ k : ℕ, 0 ≤ δ k) {εbar : ℝ}
    (hsum_le : ∀ k : ℕ, 2 * (ε (k + 1) + δ (k + 1)) ≤ εbar) (hεbar : εbar < 1)
    {x yA yB : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsInexactDRSeq A B ε δ x yA yB) :
    ∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
      Filter.Tendsto yA Filter.atTop (𝓝 (Optimization.convexProj A xStar)) ∧
      Optimization.convexProj A xStar ∈ A ∩ B :=
  Optimization.exists_tendsto_of_isInexactDRSeq hAcmp hAc hBcl hBc hAB hε hδ hsum_le hεbar hseq

/-- Joint convergence of `x`, `yA`, and `yB` for Approximate Douglas–Rachford: under the hypotheses
of `theorem7_apdr_convergence`, both `yA` and `yB` converge to the feasible shadow projection
`Optimization.convexProj A xStar ∈ A ∩ B`. -/
theorem theorem7_apdr_yB_convergence {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcmp : IsCompact A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) {ε δ : ℕ → ℝ} (hε : ∀ k : ℕ, 0 ≤ ε k)
    (hδ : ∀ k : ℕ, 0 ≤ δ k) {εbar : ℝ}
    (hsum_le : ∀ k : ℕ, 2 * (ε (k + 1) + δ (k + 1)) ≤ εbar) (hεbar : εbar < 1)
    {x yA yB : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : Optimization.IsInexactDRSeq A B ε δ x yA yB) :
    ∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
      Filter.Tendsto yA Filter.atTop (𝓝 (Optimization.convexProj A xStar)) ∧
      Filter.Tendsto yB Filter.atTop (𝓝 (Optimization.convexProj A xStar)) ∧
      Optimization.convexProj A xStar ∈ A ∩ B := by
  obtain ⟨xStar, hxStar, hx_lim, hyA_lim, hproj_mem⟩ :=
    theorem7_apdr_convergence hAcmp hAc hBcl hBc hAB hε hδ hsum_le hεbar hseq
  obtain ⟨-, hgap_lim, -, -⟩ :=
    Optimization.tendsto_sub_douglasRachfordOp_zero_of_isInexactDRSeq
      hAcmp.isClosed hAc hBcl hBc hAB hε hδ hsum_le hεbar hseq
  have hyB_lim : Filter.Tendsto yB Filter.atTop (𝓝 (Optimization.convexProj A xStar)) := by
    have hsub : Filter.Tendsto (fun k ↦ yA k - (yA k - yB k)) Filter.atTop
        (𝓝 (Optimization.convexProj A xStar - 0)) := hyA_lim.sub hgap_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ sub_sub_cancel (yA k) (yB k)
  exact ⟨xStar, hxStar, hx_lim, hyA_lim, hyB_lim, hproj_mem⟩

/-- Convergence of Approximate Douglas–Rachford with exact second projection
(`yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))`) under `A` compact
convex, `B` closed convex, `(A ∩ B).Nonempty`, `0 ≤ ε k`, and `2 * ε (k + 1) ≤ εbar < 1`
(including `εbar = 0`): `x` converges to a fixed point
`xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B)` and `yA` converges to
`Optimization.convexProj A xStar ∈ A ∩ B`. -/
theorem corollary8_apdr_exact_second_proj {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcmp : IsCompact A) (hAc : Convex ℝ A) (hBcl : IsClosed B) (hBc : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) {ε : ℕ → ℝ} (hε : ∀ k : ℕ, 0 ≤ ε k) {εbar : ℝ}
    (hsum_le : ∀ k : ℕ, 2 * ε (k + 1) ≤ εbar) (hεbar : εbar < 1)
    {x yA yB : ℕ → EuclideanSpace ℝ (Fin n)} (hyA0 : yA 0 ∈ A) (hyB0 : yB 0 ∈ B)
    (hyA_step : ∀ k : ℕ,
      yA (k + 1) ∈ Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1)))
    (hyB_exact : ∀ k : ℕ,
      yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)))
    (hx_step : ∀ k : ℕ, x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)) :
    ∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
      Filter.Tendsto yA Filter.atTop (𝓝 (Optimization.convexProj A xStar)) ∧
      Optimization.convexProj A xStar ∈ A ∩ B := by
  have hBne : B.Nonempty := hAB.mono Set.inter_subset_right
  have hseq : Optimization.IsInexactDRSeq A B ε (fun _ ↦ 0) x yA yB := by
    refine alg2_seq_iff.mpr ⟨hyA0, hyB0, fun k ↦ ⟨hyA_step k, ?_, hx_step k⟩⟩
    rw [hyB_exact k]
    exact Optimization.convexProj_mem_inexactProjSet hBne hBcl hBc le_rfl (yB k) (yA k)
      ((2 : ℝ) • yA (k + 1) - x (k + 1))
  exact theorem7_apdr_convergence hAcmp hAc hBcl hBc hAB hε (fun _ ↦ le_rfl)
    (fun k ↦ by simpa only [add_zero] using hsum_le k) hεbar hseq

end Convergence

/-! ### 5. Two-dimensional Euclidean non-vacuity witness -/

section Witness

/-- Concrete two-dimensional Euclidean witness on `A = Metric.closedBall 0 1` and
`B = Optimization.closedHalfSpace (WithLp.toLp 2 ![1, 0]) (1 / 2)` with `ε = fun _ ↦ 1 / 8`,
`yA₀ = (-1, 0)`, `yB₀ = (1, 0)`, and `x₁ = (2, 0)`: exhibits both a strictly inexact two-sided
trajectory (`δ = fun _ ↦ 1 / 8`) instantiating `theorem7_apdr_convergence` and a strictly inexact
exact-second-projection trajectory (`yB (k + 1) = Optimization.convexProj B (...)`) instantiating
`corollary8_apdr_exact_second_proj`, `theorem7_apdr_convergence`, and
`theorem7_apdr_yB_convergence`. -/
theorem apdrAlgorithm_fin2_witness :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Optimization.closedHalfSpace e₀ (1 / 2)
    let ε : ℕ → ℝ := fun _ ↦ 1 / 8
    let yA₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let yB₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    IsCompact A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧
      yA₀ ∈ A ∧ yB₀ ∈ B ∧
      (WithLp.toLp 2 ![1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        Function.fixedPoints (Optimization.douglasRachfordOp A B) ∧
      ∃ x yA yB : ℕ → EuclideanSpace ℝ (Fin 2),
        yA 0 = yA₀ ∧ yB 0 = yB₀ ∧ x 1 = x₁ ∧
        yA 1 ≠ Optimization.convexProj A (x 1) ∧
        (∀ k : ℕ,
          yA (k + 1) ∈ Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1)) ∧
          yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) ∧
          x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)) ∧
        Optimization.IsInexactDRSeq A B ε (fun _ ↦ 0) x yA yB ∧
        Optimization.IsInexactDRSeq A B ε ε x yA yB ∧
        (∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
          Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
          Filter.Tendsto yA Filter.atTop (𝓝 (Optimization.convexProj A xStar)) ∧
          Optimization.convexProj A xStar ∈ A ∩ B) ∧
        (∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B),
          Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
          Filter.Tendsto yA Filter.atTop (𝓝 (Optimization.convexProj A xStar)) ∧
          Filter.Tendsto yB Filter.atTop (𝓝 (Optimization.convexProj A xStar)) ∧
          Optimization.convexProj A xStar ∈ A ∩ B) := by
  intro A e₀ B ε yA₀ yB₀ x₁
  obtain ⟨hAcmp, hAc, hBcl, hBc, hyA₀, hyB₀, -, hxbar_inter, hxbar_fix, hyA₁_mem, hyA₁_ne,
    -, -, -, -, -, -, -, -⟩ := inexactOperators_fin2_witness
  have hAne : A.Nonempty := ⟨yA₀, hyA₀⟩
  have hBne : B.Nonempty := ⟨yB₀, hyB₀⟩
  have hAB : (A ∩ B).Nonempty := ⟨WithLp.toLp 2 ![1 / 2, 0], hxbar_inter⟩
  let yA₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
  let state : ℕ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (x₁, yA₀, yB₀) fun k cur ↦
      let yANext := if k = 0 then yA₁ else Optimization.convexProj A cur.1
      let yBNext := Optimization.convexProj B ((2 : ℝ) • yANext - cur.1)
      (cur.1 + yBNext - yANext, yANext, yBNext)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun
    | 0 => x₁
    | k + 1 => (state k).1
  let yA : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2.1
  let yB : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (state k).2.2
  have hyA_step : ∀ k : ℕ,
      yA (k + 1) ∈ Optimization.inexactProjSet A (ε (k + 1)) (yA k) (yB k) (x (k + 1)) := by
    intro k
    cases k with
    | zero => exact hyA₁_mem
    | succ m =>
      have hyA_eq : yA (m + 2) = Optimization.convexProj A (x (m + 2)) := rfl
      rw [hyA_eq]
      exact (remark1_proj_mem_inexactProj hAne hAcmp.isClosed hAc
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (yA (m + 1)) (yB (m + 1)) (x (m + 2))).1
  have hyB_exact : ∀ k : ℕ,
      yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1)) := fun _ ↦ rfl
  have hx_step : ∀ k : ℕ, x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1) := fun _ ↦ rfl
  have hseq : Optimization.IsInexactDRSeq A B ε (fun _ ↦ 0) x yA yB := by
    refine alg2_seq_iff.mpr ⟨hyA₀, hyB₀, fun k ↦ ⟨hyA_step k, ?_, hx_step k⟩⟩
    rw [hyB_exact k]
    exact (remark1_proj_mem_inexactProj hBne hBcl hBc le_rfl (yB k) (yA k)
      ((2 : ℝ) • yA (k + 1) - x (k + 1))).1
  have hseq_eps : Optimization.IsInexactDRSeq A B ε ε x yA yB := by
    refine alg2_seq_iff.mpr ⟨hyA₀, hyB₀, fun k ↦ ⟨hyA_step k, ?_, hx_step k⟩⟩
    rw [hyB_exact k]
    exact (remark1_proj_mem_inexactProj hBne hBcl hBc
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (yB k) (yA k)
      ((2 : ℝ) • yA (k + 1) - x (k + 1))).1
  have hcor := corollary8_apdr_exact_second_proj hAcmp hAc hBcl hBc hAB
    (ε := ε) (fun _ ↦ by norm_num) (εbar := 1 / 4) (fun _ ↦ by norm_num) (by norm_num)
    (x := x) (yA := yA) (yB := yB) hyA₀ hyB₀ hyA_step hyB_exact hx_step
  have hthm := theorem7_apdr_convergence hAcmp hAc hBcl hBc hAB
    (ε := ε) (δ := ε) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (εbar := 1 / 2)
    (fun _ ↦ by norm_num) (by norm_num) hseq_eps
  have hthm_yB := theorem7_apdr_yB_convergence hAcmp hAc hBcl hBc hAB
    (ε := ε) (δ := fun _ ↦ 0) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (εbar := 1 / 4)
    (fun _ ↦ by norm_num) (by norm_num) hseq
  have hcor_eq : hcor.choose = hthm.choose :=
    tendsto_nhds_unique hcor.choose_spec.2.1 hthm.choose_spec.2.1
  refine ⟨hAcmp, hAc, hBcl, hBc, hAB, hyA₀, hyB₀, hxbar_fix, x, yA, yB, rfl, rfl, rfl,
    hyA₁_ne, fun k ↦ ⟨hyA_step k, hyB_exact k, hx_step k⟩, hseq, hseq_eps, ?_, hthm_yB⟩
  exact ⟨hcor.choose, hcor.choose_spec.1, hcor.choose_spec.2.1,
    hcor_eq.symm ▸ hthm.choose_spec.2.2.1, hcor_eq.symm ▸ hthm.choose_spec.2.2.2⟩

end Witness

end Papers.arxiv_2105_13005
