module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 5", arXiv:2111.07813 (v3), https://arxiv.org/abs/2111.07813.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07813.Preliminaries
public import PaperLib.Topology.FixedPoint.WeakContraction
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weakly Compatible Mappings in Digital Metric Spaces

Formalization of Section 4 of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital
Topology, 5* (`arXiv:2111.07813v3`), reusing `Function.WeaklyCompatible` and
`IsWeaklyContractiveWrt.existsUnique_commonFixedPt` from
`PaperLib.Topology.FixedPoint.WeakContraction`, covering the collapse result for Theorem 3.1 of
Barve, Kabir, and Daheriya (Theorem 4.2, ``), the distinction between points of
coincidence and coincidence points, the critique of Example 3.1 of Barve et al. (Figure 10), and the
analysis and repaired versions of Corollary 3.2 (Figure 11).

## Main declarations

- **Barve et al. Theorem 3.1 and Boxer Theorem 4.2 (Section 4.1, Figure 9)**:
  - `Papers.arxiv_2111_07813.barveDGH`: the corrected `d_{G,H}(x, y)` quantity of Equation `(6)`.
  - `Papers.arxiv_2111_07813.barve_thm3_1_collapse`: Theorem 4.2 (`G = H = P = Q` and constancy
    on `N`).
  - `Papers.arxiv_2111_07813.barve_thm3_1_unique_point_of_coincidence`: unique common point of
    coincidence in `X` for any nonempty `N`.
  - `Papers.arxiv_2111_07813.barve_thm3_1_unique_common_fixed_point_on`,
    `Papers.arxiv_2111_07813.barve_thm3_1_unique_common_fixed_point`: unique common fixed point
    in the collapsed theorem.
  - `Papers.arxiv_2111_07813.barve_thm3_1_unique_coincidence_point_iff`: unique common coincidence
    point in `N` if and only if `Subsingleton N`.
  - `Papers.arxiv_2111_07813.boxer_thm4_2_repaired`: combined repaired Theorem 4.2.
  - `Papers.arxiv_2111_07813.boxer_thm4_2_counterexample`: counterexample on a two-point subset
    `N` showing uniqueness of the common point of coincidence does not require `Subsingleton N`.
- **Example 3.1 of Barve et al. (Section 4.2, Figure 10)**:
  - `Papers.arxiv_2111_07813.barveEx31P`, `Papers.arxiv_2111_07813.barveEx31GSpec`,
    `Papers.arxiv_2111_07813.barveEx31HSpec`, `Papers.arxiv_2111_07813.barveEx31QSpec`,
    `Papers.arxiv_2111_07813.barveEx31_flaws`.
- **Corollary 3.2 of Barve et al. (Section 4.3, Figure 11)**:
  - `Papers.arxiv_2111_07813.barveCor32_not_from_thm31`,
    `Papers.arxiv_2111_07813.barveCor32_counterexample_without_closed_range`,
    `Papers.arxiv_2111_07813.barveCor32_k1_repaired`,
    `Papers.arxiv_2111_07813.barveCor32_weaklyCompatible_counterexample_k2`,
    `Papers.arxiv_2111_07813.barveCor32_repaired_commuting`,
    `Papers.arxiv_2111_07813.barveCor32_repaired_commuting_lattice`.

## Source correspondence

- `4-4-22notInAGTformat.tex`, Section 4 (`lines 883–1044`),
  Definition 4.1 (``, `Function.WeaklyCompatible`), Theorem 4.2
  (``), Figures 9–11 (`BarveTheorem3.1.eps`, `BarveExl3.1.eps`, `BarveCor3.2.eps`),
  and Equations `(4)`–`(6)`.
-/

public section

namespace Papers.arxiv_2111_07813

open Filter Topology
open scoped ENNReal

/-! ### Section 4.1: Definition 4.1 and Theorem 4.2 -/

/-- Recall of Definition 4.1 (``, `Function.WeaklyCompatible` from
`PaperLib.Topology.FixedPoint.WeakContraction`): `S` and `T` are weakly compatible if
`S x = T x → S (T x) = T (S x)` for all `x`. -/
theorem weaklyCompatible_def_eq {X : Type*} (S T : X → X) :
    Function.WeaklyCompatible S T ↔ ∀ x : X, S x = T x → S (T x) = T (S x) :=
  Function.weaklyCompatible_iff

/-- The corrected metric combination `d_{G,H}(x, y)` of Equation `(6)` in `arXiv:2111.07813v3`:
`max { d(Gx, Hy), d(Gx, Px), d(Hy, Qy), (d(Gx, Qy) + d(Hy, Px)) / 2 }`. -/
@[expose]
noncomputable def barveDGH {X : Type*} [MetricSpace X] {N : Set X} (G H : N → X) (P Q : N → N)
    (x y : N) : ℝ :=
  max (dist (G x) (H y))
    (max (dist (G x) (P x : X))
      (max (dist (H y) (Q y : X)) ((dist (G x) (Q y : X) + dist (H y) (P x : X)) / 2)))

/-- Definitional unfolding of `barveDGH`. -/
lemma barveDGH_def {X : Type*} [MetricSpace X] {N : Set X} (G H : N → X) (P Q : N → N)
    (x y : N) :
    barveDGH G H P Q x y =
      max (dist (G x) (H y))
        (max (dist (G x) (P x : X))
          (max (dist (H y) (Q y : X)) ((dist (G x) (Q y : X) + dist (H y) (P x : X)) / 2))) :=
  rfl

/-- `barveDGH` is always non-negative. -/
lemma barveDGH_nonneg {X : Type*} [MetricSpace X] {N : Set X} (G H : N → X) (P Q : N → N)
    (x y : N) : 0 ≤ barveDGH G H P Q x y :=
  le_max_of_le_left dist_nonneg

/-- Theorem 4.2 (``, collapse part): if `G, H, P, Q` satisfy the inequality of
Theorem 3.1 of Barve et al. (Figure 9) with `N.Nonempty`, `Ψ ≥ 0`, and `Ψ(t) = 0 ↔ t = 0`, then
`P(x) = Q(y)` for all `x, y ∈ N`, `G = H = P = Q` on `N`, and all four maps take a single constant
value `z₀ ∈ X` on `N`. (Completeness of `X`, closedness of `N` and the ranges, `Q(N) ⊆ H(N)`,
continuity of `Ψ`, and all auxiliary hypotheses on `φ` in Figure 9 are not required.) -/
theorem barve_thm3_1_collapse {X : Type*} [MetricSpace X] {N : Set X} {P Q : N → N}
    {G H : N → X} (hN_ne : N.Nonempty) {Ψ φ : ℝ → ℝ}
    (hΨ_nonneg : ∀ t ≥ 0, 0 ≤ Ψ t) (hΨ_zero : ∀ t ≥ 0, Ψ t = 0 ↔ t = 0)
    (hineq : ∀ x y : N,
      Ψ (dist (P x : X) (Q y : X)) ≤
        φ (barveDGH G H P Q x y) - (1 / 2) * Ψ (barveDGH G H P Q x y) -
          φ (barveDGH G H P Q x y)) :
    (∀ x y : N, (P x : X) = (Q y : X)) ∧
      (∀ x : N, G x = (P x : X) ∧ (P x : X) = (Q x : X) ∧ (Q x : X) = H x) ∧
      (∃ z₀ : X, ∀ x : N, G x = z₀ ∧ (P x : X) = z₀ ∧ (Q x : X) = z₀ ∧ H x = z₀) := by
  have hPQ : ∀ x y : N, (P x : X) = (Q y : X) := by
    intro x y
    have h1 := hineq x y
    have h2 : Ψ (dist (P x : X) (Q y : X)) ≤ -(1 / 2) * Ψ (barveDGH G H P Q x y) := by linarith
    have h3 : 0 ≤ Ψ (dist (P x : X) (Q y : X)) := hΨ_nonneg _ dist_nonneg
    have h4 : 0 ≤ Ψ (barveDGH G H P Q x y) := hΨ_nonneg _ (barveDGH_nonneg G H P Q x y)
    have h5 : Ψ (dist (P x : X) (Q y : X)) = 0 := by linarith
    have h6 : dist (P x : X) (Q y : X) = 0 := (hΨ_zero _ dist_nonneg).mp h5
    exact dist_eq_zero.mp h6
  have hdGH_zero : ∀ x y : N, barveDGH G H P Q x y = 0 := by
    intro x y
    have h1 := hineq x y
    have h2 : Ψ (dist (P x : X) (Q y : X)) ≤ -(1 / 2) * Ψ (barveDGH G H P Q x y) := by linarith
    have h3 : 0 ≤ Ψ (dist (P x : X) (Q y : X)) := hΨ_nonneg _ dist_nonneg
    have h4 : 0 ≤ Ψ (barveDGH G H P Q x y) := hΨ_nonneg _ (barveDGH_nonneg G H P Q x y)
    have h5 : Ψ (barveDGH G H P Q x y) = 0 := by linarith
    exact (hΨ_zero _ (barveDGH_nonneg G H P Q x y)).mp h5
  have heq : ∀ x : N, G x = (P x : X) ∧ (P x : X) = (Q x : X) ∧ (Q x : X) = H x := by
    intro x
    have hd0 := hdGH_zero x x
    simp only [barveDGH] at hd0
    have hGxPx_le : dist (G x) (P x : X) ≤ 0 := by
      have h1 : dist (G x) (P x : X) ≤
          max (dist (G x) (P x : X))
            (max (dist (H x) (Q x : X)) ((dist (G x) (Q x : X) + dist (H x) (P x : X)) / 2)) :=
        le_max_left _ _
      have h2 : max (dist (G x) (P x : X))
            (max (dist (H x) (Q x : X)) ((dist (G x) (Q x : X) + dist (H x) (P x : X)) / 2)) ≤ 0 :=
        hd0 ▸ le_max_right _ _
      exact h1.trans h2
    have hHxQx_le : dist (H x) (Q x : X) ≤ 0 := by
      have h1 : dist (H x) (Q x : X) ≤
          max (dist (H x) (Q x : X)) ((dist (G x) (Q x : X) + dist (H x) (P x : X)) / 2) :=
        le_max_left _ _
      have h2 : max (dist (H x) (Q x : X)) ((dist (G x) (Q x : X) + dist (H x) (P x : X)) / 2) ≤
          max (dist (G x) (P x : X))
            (max (dist (H x) (Q x : X)) ((dist (G x) (Q x : X) + dist (H x) (P x : X)) / 2)) :=
        le_max_right _ _
      have h3 : max (dist (G x) (P x : X))
            (max (dist (H x) (Q x : X)) ((dist (G x) (Q x : X) + dist (H x) (P x : X)) / 2)) ≤ 0 :=
        hd0 ▸ le_max_right _ _
      exact h1.trans (h2.trans h3)
    have hGxPx : G x = (P x : X) := dist_eq_zero.mp (le_antisymm hGxPx_le dist_nonneg)
    have hHxQx : H x = (Q x : X) := dist_eq_zero.mp (le_antisymm hHxQx_le dist_nonneg)
    exact ⟨hGxPx, hPQ x x, hHxQx.symm⟩
  rcases hN_ne with ⟨x₀, hx₀⟩
  let n₀ : N := ⟨x₀, hx₀⟩
  refine ⟨hPQ, heq, (P n₀ : X), fun x ↦ ?_⟩
  have hPx : (P x : X) = (P n₀ : X) := (hPQ x n₀).trans (hPQ n₀ n₀).symm
  have hQx : (Q x : X) = (P n₀ : X) := (hPQ n₀ x).symm
  exact ⟨(heq x).1.trans hPx, hPx, hQx, (heq x).2.2.symm.trans hQx⟩

/-- Under the hypotheses of `barve_thm3_1_collapse` (in particular under those of Theorem 3.1 of
Barve et al.), `(P, G)` and `(Q, H)` always have a unique common point of coincidence `z ∈ X`
(the common constant image of `N`). -/
theorem barve_thm3_1_unique_point_of_coincidence {X : Type*} [MetricSpace X] {N : Set X}
    {P Q : N → N} {G H : N → X} (hN_ne : N.Nonempty) {Ψ φ : ℝ → ℝ}
    (hΨ_nonneg : ∀ t ≥ 0, 0 ≤ Ψ t) (hΨ_zero : ∀ t ≥ 0, Ψ t = 0 ↔ t = 0)
    (hineq : ∀ x y : N,
      Ψ (dist (P x : X) (Q y : X)) ≤
        φ (barveDGH G H P Q x y) - (1 / 2) * Ψ (barveDGH G H P Q x y) -
          φ (barveDGH G H P Q x y)) :
    ∃! z : X, (∃ x : N, (P x : X) = z ∧ G x = z) ∧ (∃ y : N, (Q y : X) = z ∧ H y = z) := by
  rcases hN_ne with ⟨x₀, hx₀⟩
  let n₀ : N := ⟨x₀, hx₀⟩
  rcases barve_thm3_1_collapse ⟨x₀, hx₀⟩ hΨ_nonneg hΨ_zero hineq with ⟨_, _, z₀, hz₀⟩
  refine ⟨z₀, ⟨⟨n₀, (hz₀ n₀).2.1, (hz₀ n₀).1⟩, ⟨n₀, (hz₀ n₀).2.2.1, (hz₀ n₀).2.2.2⟩⟩, ?_⟩
  rintro z ⟨⟨x, hPx, _⟩, _⟩
  exact hPx.symm.trans (hz₀ x).2.1

/-- Under the hypotheses of `barve_thm3_1_collapse` (in particular under those of Theorem 3.1 of
Barve et al.), `P, Q, G, H` always have a unique common fixed point in `N` (automatically lying at
their constant value in `N`). -/
theorem barve_thm3_1_unique_common_fixed_point_on {X : Type*} [MetricSpace X] {N : Set X}
    {P Q : N → N} {G H : N → X} (hN_ne : N.Nonempty) {Ψ φ : ℝ → ℝ}
    (hΨ_nonneg : ∀ t ≥ 0, 0 ≤ Ψ t) (hΨ_zero : ∀ t ≥ 0, Ψ t = 0 ↔ t = 0)
    (hineq : ∀ x y : N,
      Ψ (dist (P x : X) (Q y : X)) ≤
        φ (barveDGH G H P Q x y) - (1 / 2) * Ψ (barveDGH G H P Q x y) -
          φ (barveDGH G H P Q x y)) :
    ∃! z : N, P z = z ∧ Q z = z ∧ G z = z.1 ∧ H z = z.1 := by
  rcases hN_ne with ⟨x₀, hx₀⟩
  let n₀ : N := ⟨x₀, hx₀⟩
  rcases barve_thm3_1_collapse ⟨x₀, hx₀⟩ hΨ_nonneg hΨ_zero hineq with ⟨_, _, z₀, hz₀⟩
  have hz₀_mem : z₀ ∈ N := by
    rw [← (hz₀ n₀).2.1]
    exact (P n₀).2
  let w₀ : N := ⟨z₀, hz₀_mem⟩
  refine ⟨w₀, ⟨Subtype.ext (hz₀ w₀).2.1, Subtype.ext (hz₀ w₀).2.2.1, (hz₀ w₀).1,
    (hz₀ w₀).2.2.2⟩, fun y ⟨hyP, _, _, _⟩ ↦ ?_⟩
  apply Subtype.ext
  rw [← hyP, (hz₀ y).2.1]

/-- Global specialization (`N = Set.univ`) of Theorem 3.1 of Barve et al.: weak compatibility holds
automatically since `P = G` and `Q = H`, and `P, Q, G, H` have a unique common fixed point. -/
theorem barve_thm3_1_unique_common_fixed_point {X : Type*} [MetricSpace X] [Nonempty X]
    {P Q G H : X → X} {Ψ φ : ℝ → ℝ} (hΨ_nonneg : ∀ t ≥ 0, 0 ≤ Ψ t)
    (hΨ_zero : ∀ t ≥ 0, Ψ t = 0 ↔ t = 0)
    (hineq : ∀ x y : X,
      let dGH := max (dist (G x) (H y))
        (max (dist (G x) (P x))
          (max (dist (H y) (Q y)) ((dist (G x) (Q y) + dist (H y) (P x)) / 2)))
      Ψ (dist (P x) (Q y)) ≤ φ dGH - (1 / 2) * Ψ dGH - φ dGH) :
    Function.WeaklyCompatible P G ∧ Function.WeaklyCompatible Q H ∧
      ∃! z : X, P z = z ∧ Q z = z ∧ G z = z ∧ H z = z := by
  let U : Set X := Set.univ
  let P' : U → U := fun x ↦ ⟨P x.1, Set.mem_univ _⟩
  let Q' : U → U := fun x ↦ ⟨Q x.1, Set.mem_univ _⟩
  let G' : U → X := fun x ↦ G x.1
  let H' : U → X := fun x ↦ H x.1
  have hineq' : ∀ x y : U,
      Ψ (dist (P' x : X) (Q' y : X)) ≤
        φ (barveDGH G' H' P' Q' x y) - (1 / 2) * Ψ (barveDGH G' H' P' Q' x y) -
          φ (barveDGH G' H' P' Q' x y) := fun x y ↦ hineq x.1 y.1
  rcases barve_thm3_1_collapse Set.univ_nonempty hΨ_nonneg hΨ_zero hineq' with ⟨_, _, z₀, hz₀⟩
  have hall : ∀ x : X, G x = z₀ ∧ P x = z₀ ∧ Q x = z₀ ∧ H x = z₀ := fun x ↦
    hz₀ ⟨x, Set.mem_univ _⟩
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, z₀, ?_, fun y ⟨hyP, _⟩ ↦ ?_⟩
  · simp [(hall (G x)).2.1, (hall (P x)).1]
  · simp [(hall (H x)).2.2.1, (hall (Q x)).2.2.2]
  · exact ⟨(hall z₀).2.1, (hall z₀).2.2.1, (hall z₀).1, (hall z₀).2.2.2⟩
  · rw [← hyP, (hall y).2.1]

/-- Repaired coincidence-point characterization for Theorem 4.2: under the hypotheses of
`barve_thm3_1_collapse` (in particular under those of Theorem 3.1 of Barve et al.), `(P, G)` and
`(Q, H)` have a unique common coincidence point in `N` if and only if `N` consists of a single
point (`Subsingleton N`). -/
theorem barve_thm3_1_unique_coincidence_point_iff {X : Type*} [MetricSpace X] {N : Set X}
    {P Q : N → N} {G H : N → X} (hN_ne : N.Nonempty) {Ψ φ : ℝ → ℝ}
    (hΨ_nonneg : ∀ t ≥ 0, 0 ≤ Ψ t) (hΨ_zero : ∀ t ≥ 0, Ψ t = 0 ↔ t = 0)
    (hineq : ∀ x y : N,
      Ψ (dist (P x : X) (Q y : X)) ≤
        φ (barveDGH G H P Q x y) - (1 / 2) * Ψ (barveDGH G H P Q x y) -
          φ (barveDGH G H P Q x y)) :
    (∃! x : N, (P x : X) = G x ∧ (Q x : X) = H x) ↔ Subsingleton N := by
  rcases hN_ne with ⟨x₀, hx₀⟩
  rcases barve_thm3_1_collapse ⟨x₀, hx₀⟩ hΨ_nonneg hΨ_zero hineq with ⟨_, heq, _⟩
  have hall : ∀ x : N, (P x : X) = G x ∧ (Q x : X) = H x := fun x ↦
    ⟨(heq x).1.symm, (heq x).2.2⟩
  constructor
  · rintro ⟨x₁, _, huniq⟩
    refine ⟨fun a b ↦ ?_⟩
    rw [huniq a (hall a), huniq b (hall b)]
  · intro _
    let n₀ : N := ⟨x₀, hx₀⟩
    exact ⟨n₀, hall n₀, fun y _ ↦ Subsingleton.elim y n₀⟩

/-- Repaired statement of Theorem 4.2 (``): under the collapse hypotheses (and hence
for any maps satisfying Theorem 3.1 of Barve et al.), `G = H = P = Q` on `N`, `(P, G)` and `(Q, H)`
always have a unique common point of coincidence in `X`, and they have a unique common coincidence
point in `N` if and only if `N` is a singleton (`Subsingleton N`). -/
theorem boxer_thm4_2_repaired {X : Type*} [MetricSpace X] {N : Set X}
    {P Q : N → N} {G H : N → X} (hN_ne : N.Nonempty) {Ψ φ : ℝ → ℝ}
    (hΨ_nonneg : ∀ t ≥ 0, 0 ≤ Ψ t) (hΨ_zero : ∀ t ≥ 0, Ψ t = 0 ↔ t = 0)
    (hineq : ∀ x y : N,
      Ψ (dist (P x : X) (Q y : X)) ≤
        φ (barveDGH G H P Q x y) - (1 / 2) * Ψ (barveDGH G H P Q x y) -
          φ (barveDGH G H P Q x y)) :
    (∀ x : N, G x = (P x : X) ∧ (P x : X) = (Q x : X) ∧ (Q x : X) = H x) ∧
      (∃! z : X, (∃ x : N, (P x : X) = z ∧ G x = z) ∧ (∃ y : N, (Q y : X) = z ∧ H y = z)) ∧
      ((∃! x : N, (P x : X) = G x ∧ (Q x : X) = H x) ↔ Subsingleton N) :=
  ⟨(barve_thm3_1_collapse hN_ne hΨ_nonneg hΨ_zero hineq).2.1,
    barve_thm3_1_unique_point_of_coincidence hN_ne hΨ_nonneg hΨ_zero hineq,
    barve_thm3_1_unique_coincidence_point_iff hN_ne hΨ_nonneg hΨ_zero hineq⟩

/-- Counterexample showing that in Theorem 4.2 (``), `(P, G)` and `(Q, H)` can
have a unique common point of coincidence in `X` even when `N` has more than one point, while
satisfying all hypotheses of Theorem 3.1 of Barve et al. -/
theorem boxer_thm4_2_counterexample :
    let m : MetricSpace (Fin 1 → ℤ) := euclideanLatticeMetric 1
    let X : Type := Fin 1 → ℤ
    let N : Set X := {![0], ![1]}
    let n₀ : N := ⟨![0], by simp [N]⟩
    let P : N → N := fun _ ↦ n₀
    let Q : N → N := fun _ ↦ n₀
    let G : N → X := fun _ ↦ ![0]
    let H : N → X := fun _ ↦ ![0]
    @CompleteSpace X m.toUniformSpace ∧
      N.Nonempty ∧
      @IsClosed X m.toUniformSpace.toTopologicalSpace N ∧
      Set.range (fun x : N ↦ (Q x : X)) ⊆ Set.range H ∧
      (∃ (Ψ φ : ℝ → ℝ),
        ContinuousOn Ψ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ Ψ t) ∧ (∀ t ≥ 0, Ψ t = 0 ↔ t = 0) ∧
        LowerSemicontinuousOn φ (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ φ t) ∧
        (∀ t ≥ 0, φ t = 0 ↔ t = 0) ∧
        ∀ x y : N,
          Ψ (@dist _ m.toDist (P x : X) (Q y : X)) ≤
            φ (@barveDGH X m N G H P Q x y) -
              (1 / 2) * Ψ (@barveDGH X m N G H P Q x y) -
              φ (@barveDGH X m N G H P Q x y)) ∧
      @IsClosed X m.toUniformSpace.toTopologicalSpace (Set.range G) ∧
      (∃! z : X, (∃ x : N, (P x : X) = z ∧ G x = z) ∧ (∃ y : N, (Q y : X) = z ∧ H y = z)) ∧
      ¬ Subsingleton N := by
  let m : MetricSpace (Fin 1 → ℤ) := euclideanLatticeMetric 1
  let X : Type := Fin 1 → ℤ
  let N : Set X := {![0], ![1]}
  let n₀ : N := ⟨![0], by simp [N]⟩
  let P : N → N := fun _ ↦ n₀
  let Q : N → N := fun _ ↦ n₀
  let G : N → X := fun _ ↦ ![0]
  let H : N → X := fun _ ↦ ![0]
  have hcomp : @CompleteSpace X m.toUniformSpace := lpLattice_completeSpace_univ (n := 1) 2
  have hN_ne : N.Nonempty := ⟨![0], by simp [N]⟩
  have hclosedN : @IsClosed X m.toUniformSpace.toTopologicalSpace N :=
    lpLattice_isClosed (n := 1) 2 N
  have hQH : Set.range (fun x : N ↦ (Q x : X)) ⊆ Set.range H := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have hclosedG : @IsClosed X m.toUniformSpace.toTopologicalSpace (Set.range G) :=
    lpLattice_isClosed (n := 1) 2 (Set.range G)
  have hineq : ∀ x y : N,
      id (@dist _ m.toDist (P x : X) (Q y : X)) ≤
        id (@barveDGH X m N G H P Q x y) -
          (1 / 2) * id (@barveDGH X m N G H P Q x y) -
          id (@barveDGH X m N G H P Q x y) := by
    intro x y
    simp [P, Q, G, H, n₀, barveDGH, @dist_self X m.toPseudoMetricSpace]
  refine ⟨hcomp, hN_ne, hclosedN, hQH,
    ⟨id, id, continuousOn_id, fun _ ht ↦ ht, fun _ _ ↦ Iff.rfl,
      continuousOn_id.lowerSemicontinuousOn, fun _ ht ↦ ht, fun _ _ ↦ Iff.rfl, hineq⟩,
    hclosedG, ?_, fun hsub ↦ ?_⟩
  · exact @barve_thm3_1_unique_point_of_coincidence X m N P Q G H hN_ne
      id id (fun _ ht ↦ ht) (fun _ _ ↦ Iff.rfl) hineq
  · have h01 : (⟨![0], by simp [N]⟩ : N) = ⟨![1], by simp [N]⟩ := Subsingleton.elim _ _
    have hval : (![0] : Fin 1 → ℤ) 0 = (![1] : Fin 1 → ℤ) 0 := congr_arg (fun z : N ↦ z.1 0) h01
    simp at hval

/-! ### Section 4.2: Example 3.1 of Barve et al. (Figure 10) -/

/-- The constant map `P(x) = 4` from Example 3.1 of Barve et al. (Figure 10). -/
def barveEx31P (_ : ℝ) : ℝ := 4

/-- The literal piecewise specification of `G(x)` from Figure 10 (`BarveExl3.1.eps`). -/
def barveEx31GSpec (x y : ℝ) : Prop :=
  (x ≤ 16 ∧ y = x) ∨
    (16 < x ∧ x < 22 ∧ y = 16) ∨
    (16 ≤ x ∧ x ≤ 25 ∧ y = (x + 18) / 5) ∨
    (25 < x ∧ y = (x + 15) / 5)

/-- The literal piecewise specification of `H(x)` from Figure 10 (`BarveExl3.1.eps`). -/
def barveEx31HSpec (x y : ℝ) : Prop :=
  ((x = 4 ∨ x = 12) ∧ y = 4) ∨
    (4 < x ∧ x < 8 ∧ y = 24 + x) ∨
    (13 ≤ x ∧ x ≤ 14 ∧ y = 16) ∨
    (13 ≤ x ∧ x ≤ 14 ∧ y = 17 + x)

/-- The literal piecewise specification of `Q(x)` from Figure 10 (`BarveExl3.1.eps`). -/
def barveEx31QSpec (x y : ℝ) : Prop :=
  ((x < 8 ∨ 12 < x) ∧ y = 4) ∨
    (14 ≤ x ∧ x ≤ 15 ∧ y = 4 + x)

/-- Observations on Example 3.1 of Barve et al. (Figure 10), verified directly against the
piecewise specifications `barveEx31P`, `barveEx31GSpec`, `barveEx31HSpec`, and `barveEx31QSpec`:
1. `[4, 40] ⊂ ℝ` contains non-integers (`9/2`), so it is not a digital image.
2. `barveEx31GSpec` is double-valued at `x = 16` (`16 ≠ (16 + 18)/5`) and takes non-integer
   values (`(26 + 15)/5 = 41/5 ∉ ℤ`).
3. `barveEx31HSpec` is undefined on `{8, 9, 10, 11}` and `(14, 40]`, and double-valued on
   `{13, 14}`.
4. `barveEx31QSpec` is undefined on `{8, 9, 10, 11, 12}` and double-valued on `{14, 15}`.
5. `barveEx31P 5 = 4 ≠ 29` while `barveEx31HSpec 5 29`, violating `G = H = P = Q`. -/
theorem barveEx31_flaws :
    ((9 / 2 : ℝ) ∈ Set.Icc 4 40 ∧ ¬ ∃ z : ℤ, (z : ℝ) = 9 / 2) ∧
    ((∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧ barveEx31GSpec 16 y₁ ∧ barveEx31GSpec 16 y₂) ∧
      (∃ y : ℝ, barveEx31GSpec 26 y ∧ ¬ ∃ z : ℤ, (z : ℝ) = y)) ∧
    ((∀ x ∈ ({8, 9, 10, 11} : Set ℤ), ¬ ∃ y : ℝ, barveEx31HSpec (x : ℝ) y) ∧
      (∀ x : ℝ, 14 < x → x ≤ 40 → ¬ ∃ y : ℝ, barveEx31HSpec x y) ∧
      (∀ x ∈ ({13, 14} : Set ℤ),
        ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧ barveEx31HSpec (x : ℝ) y₁ ∧ barveEx31HSpec (x : ℝ) y₂)) ∧
    ((∀ x ∈ ({8, 9, 10, 11, 12} : Set ℤ), ¬ ∃ y : ℝ, barveEx31QSpec (x : ℝ) y) ∧
      (∀ x ∈ ({14, 15} : Set ℤ),
        ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧ barveEx31QSpec (x : ℝ) y₁ ∧ barveEx31QSpec (x : ℝ) y₂)) ∧
    (barveEx31HSpec 5 29 ∧ barveEx31P 5 ≠ 29) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨z, hz⟩
    have h1 : (4 : ℤ) < z := by exact_mod_cast (by linarith : (4 : ℝ) < (z : ℝ))
    have h2 : z < 5 := by exact_mod_cast (by linarith : (z : ℝ) < 5)
    omega
  · refine ⟨16, (16 + 18) / 5, by norm_num, Or.inl ⟨le_rfl, rfl⟩,
      Or.inr (Or.inr (Or.inl ⟨le_rfl, by norm_num, rfl⟩))⟩
  · refine ⟨(26 + 15) / 5, Or.inr (Or.inr (Or.inr ⟨by norm_num, rfl⟩)), ?_⟩
    rintro ⟨z, hz⟩
    have h1 : (8 : ℤ) < z := by exact_mod_cast (by linarith : (8 : ℝ) < (z : ℝ))
    have h2 : z < 9 := by exact_mod_cast (by linarith : (z : ℝ) < 9)
    omega
  · intro x hx ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp only [barveEx31HSpec, Int.cast_ofNat] at hy <;>
      rcases hy with ⟨h1 | h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> linarith
  · intro x hx14 _ ⟨y, hy⟩
    simp only [barveEx31HSpec] at hy
    rcases hy with ⟨h1 | h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> linarith
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨16, 17 + 13, by norm_num,
        Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)),
        Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩))⟩
    · refine ⟨16, 17 + 14, by norm_num,
        Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)),
        Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩))⟩
  · intro x hx ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      simp only [barveEx31QSpec, Int.cast_ofNat] at hy <;>
      rcases hy with ⟨h1 | h1, _⟩ | ⟨h1, h2, _⟩ <;> linarith
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨4, 4 + 14, by norm_num, Or.inl ⟨Or.inr (by norm_num), rfl⟩,
        Or.inr ⟨by norm_num, by norm_num, rfl⟩⟩
    · refine ⟨4, 4 + 15, by norm_num, Or.inl ⟨Or.inr (by norm_num), rfl⟩,
        Or.inr ⟨by norm_num, by norm_num, rfl⟩⟩
  · exact ⟨Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩), by norm_num [barveEx31P]⟩

/-! ### Section 4.3: Corollary 3.2 of Barve et al. (Figure 11) -/

/-- Corollary 3.2 of Barve et al. does not follow from Theorem 3.1: on `X = {0, 1} ⊂ ℤ` with
Euclidean metric, `P(x) = 0` and `Q(x) = x` are weakly compatible, satisfy `P(X) ⊆ Q(X)` and
`d(P¹ x, P¹ y) ≤ (1/2) d(Q x, Q y)`, yet `P ≠ Q` (whereas Theorem 3.1 forces `P = Q`). -/
theorem barveCor32_not_from_thm31 :
    let m : MetricSpace (Fin 1 → ℤ) := euclideanLatticeMetric 1
    let X : Set (Fin 1 → ℤ) := {![0], ![1]}
    let mX : MetricSpace X := @Subtype.metricSpace _ _ m
    let p0 : X := ⟨![0], by simp [X]⟩
    let P : X → X := fun _ ↦ p0
    let Q : X → X := id
    @CompleteSpace X mX.toUniformSpace ∧
      Function.WeaklyCompatible P Q ∧ Set.range P ⊆ Set.range Q ∧
      (∀ x y : X, @dist _ mX.toDist (P^[1] x) (P^[1] y) ≤
        (1 / 2 : ℝ) * @dist _ mX.toDist (Q x) (Q y)) ∧
      P ≠ Q := by
  let m : MetricSpace (Fin 1 → ℤ) := euclideanLatticeMetric 1
  let X : Set (Fin 1 → ℤ) := {![0], ![1]}
  let mX : MetricSpace X := @Subtype.metricSpace _ _ m
  let p0 : X := ⟨![0], by simp [X]⟩
  let P : X → X := fun _ ↦ p0
  let Q : X → X := id
  refine ⟨lpLattice_completeSpace 2 X, fun x hx ↦ by simp [hx], ?_, fun x y ↦ ?_, fun heq ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨p0, rfl⟩
  · simp only [Function.iterate_one, @dist_self _ mX.toPseudoMetricSpace, id_eq]
    exact mul_nonneg (by norm_num) (@dist_nonneg _ mX.toPseudoMetricSpace _ _)
  · have h := congr_fun heq ⟨![1], by simp⟩
    have hval : (![0] : Fin 1 → ℤ) 0 = (![1] : Fin 1 → ℤ) 0 := congr_arg (fun z : X ↦ z.1 0) h
    simp at hval

/-- Without closedness of `Q(X)`, Corollary 3.2 fails even for weakly compatible self-maps on a
nonempty complete metric space: on `X = [0, 1] ⊂ ℝ`, `Q(0) = 1`, `Q(x) = x` (`x > 0`), and
`P(0) = 1/2`, `P(x) = x/2` (`x > 0`) satisfy `Function.WeaklyCompatible P Q`, `P(X) ⊆ Q(X)`, and
`d(P x, P y) ≤ (1/2) d(Q x, Q y)`, yet `Q(X) = (0, 1]` is not closed and `P, Q` have no common
fixed point. -/
theorem barveCor32_counterexample_without_closed_range :
    let X := Set.Icc (0 : ℝ) 1
    let Q : X → X := fun x ↦ if x.1 = 0 then ⟨1, by simp [X]⟩ else x
    let P : X → X := fun x ↦ if x.1 = 0 then ⟨1 / 2, by norm_num [X]⟩
      else ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    CompleteSpace X ∧
      Function.WeaklyCompatible P Q ∧ Set.range P ⊆ Set.range Q ∧ ¬ IsClosed (Set.range Q) ∧
      (∀ x y : X, dist (P^[1] x) (P^[1] y) ≤ (1 / 2 : ℝ) * dist (Q x) (Q y)) ∧
      ¬ ∃ c : X, P c = c ∧ Q c = c := by
  let X := Set.Icc (0 : ℝ) 1
  let Q : X → X := fun x ↦ if x.1 = 0 then ⟨1, by simp [X]⟩ else x
  let P : X → X := fun x ↦ if x.1 = 0 then ⟨1 / 2, by norm_num [X]⟩
    else ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  have hno_coinc : ∀ x : X, P x ≠ Q x := by
    intro x h
    have hv := congr_arg Subtype.val h
    dsimp only [P, Q] at hv
    split_ifs at hv with hx0
    · norm_num at hv
    · apply hx0
      linarith
  refine ⟨isClosed_Icc.completeSpace_coe, fun x hx ↦ absurd hx (hno_coinc x), ?_, ?_, ?_,
    fun ⟨c, hcP, hcQ⟩ ↦ hno_coinc c (hcP.trans hcQ.symm)⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx0 : x.1 = 0
    · refine ⟨⟨1 / 2, by norm_num [X]⟩, ?_⟩
      ext
      simp [hx0]
    · have hx_pos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
      refine ⟨⟨x.1 / 2, ⟨by linarith, by linarith [x.2.2]⟩⟩, ?_⟩
      ext
      have hne : x.1 / 2 ≠ 0 := ne_of_gt (by linarith)
      simp [hx0, hne]
  · intro hclosed
    let u : ℕ → X := fun n ↦ ⟨(1 : ℝ) / (n + 2), by positivity, by
      have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_one_of_le₀ (by linarith) (by linarith)⟩
    have hu_mem : ∀ n : ℕ, u n ∈ Set.range Q := fun n ↦ by
      refine ⟨u n, ?_⟩
      have hne : (u n).1 ≠ 0 := by dsimp only [u]; positivity
      ext
      dsimp only [Q]
      split_ifs with h0
      · exact absurd h0 hne
      · rfl
    have hu_lim : Tendsto u atTop (nhds ⟨0, by norm_num, by norm_num⟩) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) + 1)) atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
      simpa [u, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h1
    rcases hclosed.mem_of_tendsto hu_lim (Eventually.of_forall hu_mem) with ⟨x, hx⟩
    have hval := congr_arg Subtype.val hx
    dsimp only [Q] at hval
    split_ifs at hval with hx0
    · norm_num at hval
    · exact hx0 hval
  · intro x y
    simp only [Function.iterate_one, Subtype.dist_eq, Real.dist_eq]
    by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
    · simp [hx0, hy0]
    · have hy_pos : 0 < y.1 := lt_of_le_of_ne y.2.1 (Ne.symm hy0)
      have hy_le : y.1 ≤ 1 := y.2.2
      simp only [hx0, hy0, ↓reduceIte]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hx_pos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
      have hx_le : x.1 ≤ 1 := x.2.2
      simp only [hx0, hy0, ↓reduceIte]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [hx0, hy0, ↓reduceIte]
      have habs : |x.1 / 2 - y.1 / 2| = (1 / 2) * |x.1 - y.1| := by
        rw [show x.1 / 2 - y.1 / 2 = (1 / 2) * (x.1 - y.1) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith

/-- Repaired `k = 1` version of Corollary 3.2 (using
`IsWeaklyContractiveWrt.existsUnique_commonFixedPt` from `WeakContraction`): weak compatibility
together with `P(X) ⊆ Q(X)` and closedness of `Q(X)` suffices when `k = 1`. -/
theorem barveCor32_k1_repaired {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {P Q : X → X} (hcompat : Function.WeaklyCompatible P Q)
    (hsub : Set.range P ⊆ Set.range Q) (hclosed : IsClosed (Set.range Q))
    {α : ℝ} (hα : 0 < α ∧ α < 1)
    (hcontr : ∀ x y : X, dist (P x) (P y) ≤ α * dist (Q x) (Q y)) :
    ∃! c : X, P c = c ∧ Q c = c := by
  have hwc : IsWeaklyContractiveWrt P Q := by
    refine ⟨fun t ↦ (1 - α) * t, isWeakContractionFun_const_mul (sub_pos.mpr hα.2), fun x y ↦ ?_⟩
    linarith [hcontr x y]
  exact hwc.existsUnique_commonFixedPt hcompat hsub hclosed.isComplete

/-- For `k = 2` (and hence `k ≥ 1`), weak compatibility plus closedness of `Q(X)` is still
insufficient for Corollary 3.2 without commutativity: on the finite complete digital metric space
`X = {0, 1, 2} ⊂ ℤ`, `P = [1, 1, 0]` and `Q = [0, 2, 1]` are weakly compatible (having no
coincidence points), satisfy `P(X) ⊆ Q(X) = X` (closed) and
`d(P² x, P² y) ≤ (1/2) d(Q x, Q y)`, yet have no common fixed point. -/
theorem barveCor32_weaklyCompatible_counterexample_k2 :
    let m : MetricSpace (Fin 1 → ℤ) := euclideanLatticeMetric 1
    let X : Set (Fin 1 → ℤ) := {![0], ![1], ![2]}
    let mX : MetricSpace X := @Subtype.metricSpace _ _ m
    let p0 : X := ⟨![0], by simp [X]⟩
    let p1 : X := ⟨![1], by simp [X]⟩
    let p2 : X := ⟨![2], by simp [X]⟩
    let P : X → X := fun x ↦ if x.1 0 = 2 then p0 else p1
    let Q : X → X := fun x ↦ if x.1 0 = 0 then p0 else if x.1 0 = 1 then p2 else p1
    @CompleteSpace X mX.toUniformSpace ∧
      Function.WeaklyCompatible P Q ∧ Set.range P ⊆ Set.range Q ∧
      @IsClosed X mX.toUniformSpace.toTopologicalSpace (Set.range Q) ∧
      (∀ x y : X, @dist _ mX.toDist (P^[2] x) (P^[2] y) ≤
        (1 / 2 : ℝ) * @dist _ mX.toDist (Q x) (Q y)) ∧
      ¬ ∃ c : X, P c = c ∧ Q c = c := by
  let m : MetricSpace (Fin 1 → ℤ) := euclideanLatticeMetric 1
  let X : Set (Fin 1 → ℤ) := {![0], ![1], ![2]}
  let mX : MetricSpace X := @Subtype.metricSpace _ _ m
  let p0 : X := ⟨![0], by simp [X]⟩
  let p1 : X := ⟨![1], by simp [X]⟩
  let p2 : X := ⟨![2], by simp [X]⟩
  let P : X → X := fun x ↦ if x.1 0 = 2 then p0 else p1
  let Q : X → X := fun x ↦ if x.1 0 = 0 then p0 else if x.1 0 = 1 then p2 else p1
  have hmem : ∀ x : X, x = p0 ∨ x = p1 ∨ x = p2 := by
    rintro ⟨xv, hx⟩
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h0 | h1 | h2
    · left; exact Subtype.ext h0
    · right; left; exact Subtype.ext h1
    · right; right; exact Subtype.ext h2
  have hno_coinc : ∀ x : X, P x ≠ Q x := by
    intro x heq
    have hval := congr_arg (fun z : X ↦ z.1 0) heq
    rcases hmem x with rfl | rfl | rfl <;> simp [P, Q, p0, p1, p2] at hval
  have hrangeQ : Set.range Q = Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    rcases hmem x with rfl | rfl | rfl
    · exact ⟨p0, by dsimp only [Q]; simp [p0]⟩
    · exact ⟨p2, by dsimp only [Q]; simp [p2]⟩
    · exact ⟨p1, by dsimp only [Q]; simp [p1]⟩
  have hP2_const : ∀ x : X, P^[2] x = p1 := by
    intro x
    dsimp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply, P]
    rcases hmem x with rfl | rfl | rfl <;> simp [p0, p1, p2]
  refine ⟨lpLattice_completeSpace 2 X, fun x hx ↦ absurd hx (hno_coinc x),
    fun _ _ ↦ hrangeQ ▸ Set.mem_univ _, ?_, fun x y ↦ ?_,
    fun ⟨c, hcP, hcQ⟩ ↦ hno_coinc c (hcP.trans hcQ.symm)⟩
  · rw [hrangeQ]
    exact @isClosed_univ X mX.toUniformSpace.toTopologicalSpace
  · rw [hP2_const x, hP2_const y, @dist_self _ mX.toPseudoMetricSpace]
    exact mul_nonneg (by norm_num) (@dist_nonneg _ mX.toPseudoMetricSpace _ _)

/-- Repaired version of Corollary 3.2: if `(X, d)` is a complete metric space, `P, Q : X → X`
commute, `P(X) ⊆ Q(X)` with `Q(X)` closed, `1 ≤ k`, and `d(P^k x, P^k y) ≤ α d(Q x, Q y)` for
some `α ∈ (0, 1)`, then `P` and `Q` have a unique common fixed point. -/
theorem barveCor32_repaired_commuting {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {P Q : X → X} (hcomm : Function.Commute P Q) (hsub : Set.range P ⊆ Set.range Q)
    (hclosed : IsClosed (Set.range Q)) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hcontr : ∀ x y : X, dist (P^[k] x) (P^[k] y) ≤ α * dist (Q x) (Q y)) :
    ∃! c : X, P c = c ∧ Q c = c := by
  have hPk_sub : Set.range (P^[k]) ⊆ Set.range Q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rintro _ ⟨x, rfl⟩
    rw [Nat.add_comm 1 m, Function.iterate_succ_apply']
    exact hsub ⟨P^[m] x, rfl⟩
  have hchoose : ∀ z : X, ∃ w : X, Q w = P^[k] z := fun z ↦ hPk_sub ⟨z, rfl⟩
  choose g hg using hchoose
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let x : ℕ → X := fun n ↦ g^[n] x₀
  let y : ℕ → X := fun n ↦ Q (x n)
  have hy_step : ∀ n : ℕ, y (n + 1) = P^[k] (x n) := by
    intro n
    simp only [y, x, Function.iterate_succ_apply']
    exact hg (g^[n] x₀)
  have hgeom : ∀ n : ℕ, dist (y n) (y (n + 1)) ≤ dist (y 0) (y 1) * α ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc dist (y (m + 1)) (y (m + 2))
          = dist (P^[k] (x m)) (P^[k] (x (m + 1))) := by rw [hy_step m, hy_step (m + 1)]
        _ ≤ α * dist (Q (x m)) (Q (x (m + 1))) := hcontr (x m) (x (m + 1))
        _ = α * dist (y m) (y (m + 1)) := rfl
        _ ≤ α * (dist (y 0) (y 1) * α ^ m) := mul_le_mul_of_nonneg_left ih hα0.le
        _ = dist (y 0) (y 1) * α ^ (m + 1) := by ring
  have hcauchy : CauchySeq y := cauchySeq_of_le_geometric α (dist (y 0) (y 1)) hα1 hgeom
  rcases CompleteSpace.complete hcauchy with ⟨z, hz0⟩
  have hz : Tendsto y atTop (nhds z) := hz0
  have hz_mem : z ∈ Set.range Q :=
    hclosed.mem_of_tendsto hz (Eventually.of_forall fun n ↦ ⟨x n, rfl⟩)
  rcases hz_mem with ⟨u, rfl⟩
  have hPku_eq : P^[k] u = Q u := by
    have hbound : ∀ n : ℕ, dist (y (n + 1)) (P^[k] u) ≤ α * dist (y n) (Q u) := by
      intro n
      rw [hy_step n]
      exact hcontr (x n) u
    have hlim1 : Tendsto (fun n ↦ dist (y (n + 1)) (P^[k] u)) atTop (nhds (dist (Q u) (P^[k] u))) :=
      (hz.comp (tendsto_add_atTop_nat 1)).dist tendsto_const_nhds
    have hlim2 : Tendsto (fun n ↦ α * dist (y n) (Q u)) atTop (nhds (α * dist (Q u) (Q u))) :=
      tendsto_const_nhds.mul (hz.dist tendsto_const_nhds)
    have hle : dist (Q u) (P^[k] u) ≤ α * dist (Q u) (Q u) :=
      le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hbound)
    simp only [dist_self, mul_zero] at hle
    exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm
  set c : X := Q u
  have hQ_coinc : Q c = P^[k] c := by
    have hcomm_k : Function.Commute (P^[k]) Q := hcomm.iterate_left k
    calc Q c = Q (P^[k] u) := by simp [c, hPku_eq]
      _ = P^[k] (Q u) := (hcomm_k u).symm
      _ = P^[k] c := rfl
  have hc_fix_Pk : P^[k] c = c := by
    have hd : dist (P^[k] c) c ≤ 0 := by
      have h1 : dist (P^[k] c) c ≤ α * dist (P^[k] c) c := by
        calc dist (P^[k] c) c = dist (P^[k] c) (P^[k] u) := by simp [c, hPku_eq]
          _ ≤ α * dist (Q c) (Q u) := hcontr c u
          _ = α * dist (P^[k] c) c := by simp [c, hQ_coinc]
      nlinarith [dist_nonneg (x := P^[k] c) (y := c)]
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  have hc_fix_Q : Q c = c := hQ_coinc.trans hc_fix_Pk
  have hc_fix_P : P c = c := by
    have hP_Pk : P^[k] (P c) = P c := by
      calc P^[k] (P c) = P^[k + 1] c := (Function.iterate_succ_apply P k c).symm
        _ = P (P^[k] c) := Function.iterate_succ_apply' P k c
        _ = P c := by rw [hc_fix_Pk]
    have hP_Q : Q (P c) = P c := by
      rw [← hcomm c, hc_fix_Q]
    have hd : dist (P c) c ≤ 0 := by
      have h1 : dist (P c) c ≤ α * dist (P c) c := by
        calc dist (P c) c = dist (P^[k] (P c)) (P^[k] c) := by rw [hP_Pk, hc_fix_Pk]
          _ ≤ α * dist (Q (P c)) (Q c) := hcontr (P c) c
          _ = α * dist (P c) c := by rw [hP_Q, hc_fix_Q]
      nlinarith [dist_nonneg (x := P c) (y := c)]
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  refine ⟨c, ⟨hc_fix_P, hc_fix_Q⟩, fun d ⟨hdP, hdQ⟩ ↦ ?_⟩
  have hdPk : P^[k] d = d := by
    have hrec : ∀ m : ℕ, P^[m] d = d :=
      Nat.rec rfl fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hdP]
    exact hrec k
  have hd : dist d c ≤ 0 := by
    have h1 : dist d c ≤ α * dist d c := by
      calc dist d c = dist (P^[k] d) (P^[k] c) := by rw [hdPk, hc_fix_Pk]
        _ ≤ α * dist (Q d) (Q c) := hcontr d c
        _ = α * dist d c := by rw [hdQ, hc_fix_Q]
    nlinarith [dist_nonneg (x := d) (y := c)]
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

/-- Specialization of the repaired Corollary 3.2 to any nonempty subset `X ⊆ ℤ^n` with any `ℓ_p`
metric (`1 ≤ p ≤ ∞`), where completeness of `X` and closedness of `Q(X)` hold automatically
(`L905–908`). -/
theorem barveCor32_repaired_commuting_lattice {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Set (Fin n → ℤ)) [Nonempty X] {P Q : X → X}
    (hcomm : Function.Commute P Q) (hsub : Set.range P ⊆ Set.range Q)
    {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hcontr : ∀ x y : X,
      @dist _ (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toDist (P^[k] x) (P^[k] y) ≤
        α * @dist _ (@Subtype.metricSpace _ _ (lpLatticeMetric n p)).toDist (Q x) (Q y)) :
    ∃! c : X, P c = c ∧ Q c = c := by
  let mX : MetricSpace X := @Subtype.metricSpace _ _ (lpLatticeMetric n p)
  have hclosedQ : @IsClosed X mX.toUniformSpace.toTopologicalSpace (Set.range Q) := by
    have hpre :
        (Subtype.val ⁻¹' (Subtype.val '' Set.range Q) : Set X) = Set.range Q := by
      ext x
      simp
    rw [← hpre]
    exact @IsClosed.preimage X (Fin n → ℤ) mX.toUniformSpace.toTopologicalSpace
      (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace Subtype.val
      (@continuous_subtype_val (Fin n → ℤ) (lpLatticeMetric n p).toUniformSpace.toTopologicalSpace
        (fun x ↦ x ∈ X))
      (Subtype.val '' Set.range Q) (lpLattice_isClosed p (Subtype.val '' Set.range Q))
  exact @barveCor32_repaired_commuting X mX (lpLattice_completeSpace p X) ‹Nonempty X› P Q hcomm
    hsub hclosedQ k hk α hα0 hα1 hcontr

end Papers.arxiv_2111_07813
