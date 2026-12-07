module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01275.DisplacementGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-!
# Clearances, Multiple Displacements, and Periodic Lattice Tiling

This module formalizes Subsections 3.3 (``), 3.4
(``), and 3.5 (``) of `arXiv:2106.01275v2`:

- **Clearances (``)**: `dispNeighborhood_add_subset_of_l1_le`,
  `dispNeighborhood_sub_subset_of_l1_le`, `clearance_axis_displacement`
  ($N(\mathbf{0}, p \pm \lambda, k - \lambda) \subseteq N(\mathbf{0}, p, k)$ for $\lambda \le k$),
  and `torusDispNeighborhood_add_subset_of_l1_le`.
- **Multiple displacements (``)**: `multiDispNeighborhood`
  $N(x, [p_1, \dots, p_n], k) = \bigcup_{r=1}^n N(x, p_r, k)$ and the sequential clearance
  inclusion `multiDispNeighborhood_clearance`.
- **Periodic tiling (``, ``)**: quotient graph homomorphisms
  `torusProjDispGraphHom` and `torusDivHomDispGraphHom`, chromatic-number monotonicity
  `chromaticNumber_dispGraph_le_torusDispGraph` and `chromaticNumber_torusDispGraph_le_tile`,
  and the power-of-two clamped LQCD tile rule `lqcdTileDim` (`lqcdTile_colorable_full`).

## Main declarations

- `Papers.arxiv_2106_01275.dispNeighborhood_add_subset_of_l1_le`,
  `Papers.arxiv_2106_01275.dispNeighborhood_sub_subset_of_l1_le`,
  `Papers.arxiv_2106_01275.clearance_axis_displacement`,
  `Papers.arxiv_2106_01275.torusDispNeighborhood_add_subset_of_l1_le`
- `Papers.arxiv_2106_01275.multiDispNeighborhood`,
  `Papers.arxiv_2106_01275.multiDispNeighborhood_clearance`
- `Papers.arxiv_2106_01275.torusProjDispGraphHom`,
  `Papers.arxiv_2106_01275.chromaticNumber_dispGraph_le_torusDispGraph`,
  `Papers.arxiv_2106_01275.torusDivHomDispGraphHom`,
  `Papers.arxiv_2106_01275.chromaticNumber_torusDispGraph_le_tile`,
  `Papers.arxiv_2106_01275.colorable_torusDispGraph_of_tile`,
  `Papers.arxiv_2106_01275.lqcdTileDim`, `Papers.arxiv_2106_01275.lqcdTile_colorable_full`

## Source correspondence

- `Sections/Probing_w_Displacements.tex` (`arXiv:2106.01275v2`):
  ``, `` (lines 266–276),
  `` (lines 278–312), `` (lines 317–341).
- `Sections/Appendix.tex`: proof of `\cref{thm:Clearance}`
  (lines 156–180).
- `Tables/TileSizesTab.tex`: ``.

## Formalization Notes

None.
-/

public section

open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2106_01275

section ClearancesAndMultipleDisplacements

/-- Positive-shift clearance inclusion: if $\|\Lambda\|_1 \le \lambda \le k$, then
$N^d(x, p + \Lambda, k - \lambda) \subseteq N^d(x, p, k)$. -/
theorem dispNeighborhood_add_subset_of_l1_le {d : ℕ} (x p Λ : Fin d → ℤ) {l k : ℕ}
    (hΛ : intL1Norm Λ ≤ l) (hlk : l ≤ k) :
    dispNeighborhood x (p + Λ) (k - l) ⊆ dispNeighborhood x p k := by
  intro y hy
  rw [mem_dispNeighborhood] at hy ⊢
  rcases hy with h | h
  · left
    calc
      intL1Dist (x + p) y ≤ intL1Dist (x + p) (x + (p + Λ)) + intL1Dist (x + (p + Λ)) y :=
        intL1Dist_triangle _ _ _
      _ = intL1Norm Λ + intL1Dist (x + (p + Λ)) y := by
        congr 1
        rw [intL1Dist_def, ← intL1Norm_neg]
        exact congrArg intL1Norm (by abel)
      _ ≤ l + (k - l) := Nat.add_le_add hΛ h
      _ = k := Nat.add_sub_of_le hlk
  · right
    calc
      intL1Dist (x - p) y ≤ intL1Dist (x - p) (x - (p + Λ)) + intL1Dist (x - (p + Λ)) y :=
        intL1Dist_triangle _ _ _
      _ = intL1Norm Λ + intL1Dist (x - (p + Λ)) y := by
        congr 1
        rw [intL1Dist_def]
        exact congrArg intL1Norm (by abel)
      _ ≤ l + (k - l) := Nat.add_le_add hΛ h
      _ = k := Nat.add_sub_of_le hlk

/-- Negative-shift clearance inclusion: if $\|\Lambda\|_1 \le \lambda \le k$, then
$N^d(x, p - \Lambda, k - \lambda) \subseteq N^d(x, p, k)$. -/
theorem dispNeighborhood_sub_subset_of_l1_le {d : ℕ} (x p Λ : Fin d → ℤ) {l k : ℕ}
    (hΛ : intL1Norm Λ ≤ l) (hlk : l ≤ k) :
    dispNeighborhood x (p - Λ) (k - l) ⊆ dispNeighborhood x p k := by
  rw [sub_eq_add_neg]
  exact dispNeighborhood_add_subset_of_l1_le x p (-Λ) (by simpa using hΛ) hlk

/-- Axis-displacement clearance inclusion: for any integer displacement $p$ along coordinate $0$
and any $0 \le \lambda \le k$,
$N^d(\mathbf{0}, (p \pm \lambda) e_0, k - \lambda) \subseteq N^d(\mathbf{0}, p e_0, k)$. -/
theorem clearance_axis_displacement {d : ℕ} (hd : 0 < d) (p : ℤ) {l k : ℕ} (hlk : l ≤ k) :
    dispNeighborhood 0 (intAxisPoint d ⟨0, hd⟩ (p + l)) (k - l) ⊆
      dispNeighborhood 0 (intAxisPoint d ⟨0, hd⟩ p) k ∧
    dispNeighborhood 0 (intAxisPoint d ⟨0, hd⟩ (p - l)) (k - l) ⊆
      dispNeighborhood 0 (intAxisPoint d ⟨0, hd⟩ p) k := by
  have h1 : intAxisPoint d ⟨0, hd⟩ (p + l) =
      intAxisPoint d ⟨0, hd⟩ p + intAxisPoint d ⟨0, hd⟩ l := intAxisPoint_add d ⟨0, hd⟩ p l
  have h2 : intAxisPoint d ⟨0, hd⟩ (p - l) =
      intAxisPoint d ⟨0, hd⟩ p - intAxisPoint d ⟨0, hd⟩ l := by
    rw [sub_eq_add_neg, intAxisPoint_add, ← intAxisPoint_neg, sub_eq_add_neg]
  have hnorm : intL1Norm (intAxisPoint d ⟨0, hd⟩ l) ≤ l := by simp
  rw [h1, h2]
  exact ⟨dispNeighborhood_add_subset_of_l1_le 0 _ _ hnorm hlk,
    dispNeighborhood_sub_subset_of_l1_le 0 _ _ hnorm hlk⟩

/-- Toroidal clearance inclusion on $\mathbb{Z}^d_D$: if
$\|\Lambda\|_{1,\mathrm{tor}} \le \lambda \le k$, then
$N^d_D(x, p + \Lambda, k - \lambda) \subseteq N^d_D(x, p, k)$. -/
theorem torusDispNeighborhood_add_subset_of_l1_le {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x p Λ : (i : Fin d) → ZMod (D i)) {l k : ℕ} (hΛ : torusL1Norm Λ ≤ l) (hlk : l ≤ k) :
    torusDispNeighborhood D x (p + Λ) (k - l) ⊆ torusDispNeighborhood D x p k := by
  intro y hy
  rw [mem_torusDispNeighborhood] at hy ⊢
  rcases hy with h | h
  · left
    calc
      torusL1Dist (x + p) y ≤
          torusL1Dist (x + p) (x + (p + Λ)) + torusL1Dist (x + (p + Λ)) y :=
        torusL1Dist_triangle _ _ _
      _ = torusL1Norm Λ + torusL1Dist (x + (p + Λ)) y := by
        congr 1
        rw [torusL1Dist_def, ← torusL1Norm_neg]
        exact congrArg torusL1Norm (by abel)
      _ ≤ l + (k - l) := Nat.add_le_add hΛ h
      _ = k := Nat.add_sub_of_le hlk
  · right
    calc
      torusL1Dist (x - p) y ≤
          torusL1Dist (x - p) (x - (p + Λ)) + torusL1Dist (x - (p + Λ)) y :=
        torusL1Dist_triangle _ _ _
      _ = torusL1Norm Λ + torusL1Dist (x - (p + Λ)) y := by
        congr 1
        rw [torusL1Dist_def]
        exact congrArg torusL1Norm (by abel)
      _ ≤ l + (k - l) := Nat.add_le_add hΛ h
      _ = k := Nat.add_sub_of_le hlk

/-- Multiple-displacement neighborhood
$N^d(x, [p_1, \dots, p_n], k) = \bigcup_{r=1}^n N^d(x, p_r, k)$. -/
def multiDispNeighborhood {d : ℕ} (x : Fin d → ℤ) (ps : List (Fin d → ℤ)) (k : ℕ) :
    Finset (Fin d → ℤ) :=
  ps.toFinset.biUnion fun p ↦ dispNeighborhood x p k

/-- Definitional unfolding of `multiDispNeighborhood`. -/
lemma multiDispNeighborhood_def {d : ℕ} (x : Fin d → ℤ) (ps : List (Fin d → ℤ)) (k : ℕ) :
    multiDispNeighborhood x ps k = ps.toFinset.biUnion fun p ↦ dispNeighborhood x p k := by rfl

/-- Membership characterization for `multiDispNeighborhood`. -/
@[simp, grind =]
lemma mem_multiDispNeighborhood {d : ℕ} {x y : Fin d → ℤ} {ps : List (Fin d → ℤ)} {k : ℕ} :
    y ∈ multiDispNeighborhood x ps k ↔ ∃ p ∈ ps, y ∈ dispNeighborhood x p k := by
  simp [multiDispNeighborhood_def]

/-- Each single-displacement neighborhood `dispNeighborhood x p k` is contained in
`multiDispNeighborhood x ps k` whenever `p ∈ ps`. -/
lemma dispNeighborhood_subset_multiDispNeighborhood {d : ℕ} (x : Fin d → ℤ)
    {ps : List (Fin d → ℤ)} {p : Fin d → ℤ} (hp : p ∈ ps) (k : ℕ) :
    dispNeighborhood x p k ⊆ multiDispNeighborhood x ps k :=
  fun _ hy ↦ mem_multiDispNeighborhood.2 ⟨p, hp, hy⟩

/-- Clearance inclusion for multiple displacements: if every displacement in `qs` lies within
$\ell_1$ distance $l \le k$ of some displacement in `ps`, then
$N^d(x, qs, k - l) \subseteq N^d(x, ps, k)$. -/
theorem multiDispNeighborhood_clearance {d : ℕ} (x : Fin d → ℤ) {ps qs : List (Fin d → ℤ)}
    {l k : ℕ} (hlk : l ≤ k) (hcov : ∀ q ∈ qs, ∃ p ∈ ps, intL1Dist q p ≤ l) :
    multiDispNeighborhood x qs (k - l) ⊆ multiDispNeighborhood x ps k := by
  intro y hy
  rw [mem_multiDispNeighborhood] at hy ⊢
  obtain ⟨q, hq, hyq⟩ := hy
  obtain ⟨p, hp, hqp⟩ := hcov q hq
  refine ⟨p, hp, dispNeighborhood_add_subset_of_l1_le x p (q - p) ?_ hlk ?_⟩
  · simpa [intL1Dist_def, intL1Norm_neg, neg_sub] using hqp
  · simpa [add_sub_cancel] using hyq

end ClearancesAndMultipleDisplacements

section PeriodicTiling

/-- Quotient graph homomorphism from `dispGraph d hd p k` to `torusDispGraph` whenever every tile
dimension $T_i$ satisfies the no-wraparound condition $2(|p_i| + k) < T_i$. -/
def torusProjDispGraphHom {d : ℕ} (hd : 0 < d) (T : Fin d → ℕ) [∀ i, NeZero (T i)]
    (p k : ℕ) (hT : ∀ i : Fin d, 2 * ((dispAxisVec d hd p i).natAbs + k) < T i) :
    dispGraph d hd p k →g torusDispGraph T (torusProj T (dispAxisVec d hd p)) k where
  toFun := torusProj T
  map_rel' := by
    intro x y hadj
    rw [dispGraph_adj] at hadj
    rcases hadj with ⟨hne, hy⟩
    rw [torusDispGraph_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      apply hne
      refine (torusProj_eq_iff_natAbs_lt (D := T) (x := x) (y := y) fun i ↦ Or.inr ?_).1 heq
      have hi := natAbs_sub_le_of_mem_dispNeighborhood hy i
      have hTi := hT i
      omega
    · rw [mem_dispNeighborhood] at hy
      rw [mem_torusDispNeighborhood]
      rcases hy with h | h
      · left
        simpa [map_add] using (torusL1Dist_torusProj_le T (x + dispAxisVec d hd p) y).trans h
      · right
        simpa [map_sub] using (torusL1Dist_torusProj_le T (x - dispAxisVec d hd p) y).trans h

/-- Any proper coloring of `torusDispGraph T (torusProj T (dispAxisVec d hd p)) k` on a
no-wraparound tile $T$ ($T_0 > 2(p + k)$ and $T_i > 2k$ for $i > 0$) lifts via `torusProj T`
to a proper coloring of the infinite lattice graph `dispGraph d hd p k`. -/
theorem colorable_dispGraph_of_torus {d : ℕ} (hd : 0 < d) (T : Fin d → ℕ) [∀ i, NeZero (T i)]
    (p k m : ℕ) (hT0 : 2 * (p + k) < T ⟨0, hd⟩)
    (hTi : ∀ i : Fin d, i ≠ ⟨0, hd⟩ → 2 * k < T i)
    (hcol : (torusDispGraph T (torusProj T (dispAxisVec d hd p)) k).Colorable m) :
    (dispGraph d hd p k).Colorable m := by
  obtain ⟨c⟩ := hcol
  have hbound : ∀ i : Fin d, 2 * ((dispAxisVec d hd p i).natAbs + k) < T i := fun i ↦ by
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; simpa using hT0
    · simpa [hi] using hTi i hi
  exact ⟨c.comp (torusProjDispGraphHom hd T p k hbound)⟩

/-- Chromatic-number upper bound on $\mathbb{Z}^d_\infty$ from any no-wraparound toroidal tile $T$:
$\chi(G(\mathbb{Z}^d_\infty, p, k)) \le \chi(G(\mathbb{Z}^d_T, p, k))$. -/
theorem chromaticNumber_dispGraph_le_torusDispGraph {d : ℕ} (hd : 0 < d) (T : Fin d → ℕ)
    [∀ i, NeZero (T i)] (p k : ℕ) (hT0 : 2 * (p + k) < T ⟨0, hd⟩)
    (hTi : ∀ i : Fin d, i ≠ ⟨0, hd⟩ → 2 * k < T i) :
    (dispGraph d hd p k).chromaticNumber ≤
      (torusDispGraph T (torusProj T (dispAxisVec d hd p)) k).chromaticNumber := by
  have hbound : ∀ i : Fin d, 2 * ((dispAxisVec d hd p i).natAbs + k) < T i := fun i ↦ by
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; simpa using hT0
    · simpa [hi] using hTi i hi
  exact SimpleGraph.chromaticNumber_mono_of_hom (torusProjDispGraphHom hd T p k hbound)

/-- Periodic tile covering homomorphism: whenever $T_i \mid D_i$ and every dimension $i$ either
matches the full lattice ($T_i = D_i$) or avoids wrap-around ($2(|p_i| + k) < T_i$),
`torusDivHom hTD` is a graph homomorphism from `torusDispGraph D (torusProj D p) k` to
`torusDispGraph T (torusProj T p) k`. -/
def torusDivHomDispGraphHom {d : ℕ} (T D : Fin d → ℕ) [∀ i, NeZero (T i)] [∀ i, NeZero (D i)]
    (hTD : ∀ i : Fin d, T i ∣ D i) (p : Fin d → ℤ) (k : ℕ)
    (hnowrap : ∀ i : Fin d, T i = D i ∨ 2 * ((p i).natAbs + k) < T i) :
    torusDispGraph D (torusProj D p) k →g torusDispGraph T (torusProj T p) k where
  toFun := torusDivHom hTD
  map_rel' := by
    intro x y hadj
    rw [torusDispGraph_adj] at hadj ⊢
    rcases hadj with ⟨hne, hy⟩
    obtain ⟨s, hs, rfl⟩ := exists_mem_dispNeighborhood_of_mem_torusDispNeighborhood D hy
    refine ⟨?_, ?_⟩
    · refine torusDivHom_ne_of_natAbs_lt hTD hne fun i ↦ ?_
      rcases hnowrap i with hEq | hlt
      · exact Or.inl hEq
      · right
        have hsi : (s i).natAbs ≤ (p i).natAbs + k := by
          simpa using natAbs_sub_le_of_mem_dispNeighborhood hs i
        have hleD : T i ≤ D i := Nat.le_of_dvd (NeZero.pos (D i)) (hTD i)
        have h2D : 2 * (s i).natAbs < D i := by omega
        have hsub : x i - (x + torusProj D s) i = ((-s i : ℤ) : ZMod (D i)) := by
          simp only [Pi.add_apply, torusProj_apply, Int.cast_neg]; ring
        rw [hsub]
        have hval : (ZMod.valMinAbs ((-s i : ℤ) : ZMod (D i))).natAbs = (s i).natAbs := by
          rw [Int.cast_neg, ZMod.natAbs_valMinAbs_neg]
          have hspec : ZMod.valMinAbs ((s i : ℤ) : ZMod (D i)) = s i :=
            (ZMod.valMinAbs_spec ((s i : ℤ) : ZMod (D i)) (s i)).2 ⟨rfl, by constructor <;> omega⟩
          rw [hspec]
        omega
    · have hproj : torusDivHom hTD (torusProj D p) = torusProj T p := by
        ext i; simp only [torusDivHom_apply, torusProj_apply, map_intCast]
      rw [mem_torusDispNeighborhood] at hy ⊢
      rcases hy with h | h
      · left
        have hmap : torusDivHom hTD (x + torusProj D p) = torusDivHom hTD x + torusProj T p := by
          rw [map_add, hproj]
        rw [← hmap]
        exact (torusL1Dist_torusDivHom_le hTD _ _).trans h
      · right
        have hmap : torusDivHom hTD (x - torusProj D p) = torusDivHom hTD x - torusProj T p := by
          rw [map_sub, hproj]
        rw [← hmap]
        exact (torusL1Dist_torusDivHom_le hTD _ _).trans h

/-- Periodic tile pullback: any proper $m$-coloring of a valid periodic tile $T$ pulls back via
`torusDivHom` to a proper $m$-coloring of $\mathbb{Z}^d_D$. -/
theorem colorable_torusDispGraph_of_tile {d : ℕ} (T D : Fin d → ℕ)
    [∀ i, NeZero (T i)] [∀ i, NeZero (D i)]
    (hTD : ∀ i : Fin d, T i ∣ D i) (p : Fin d → ℤ) (k m : ℕ)
    (hnowrap : ∀ i : Fin d, T i = D i ∨ 2 * ((p i).natAbs + k) < T i)
    (hcol : (torusDispGraph T (torusProj T p) k).Colorable m) :
    (torusDispGraph D (torusProj D p) k).Colorable m := by
  obtain ⟨c⟩ := hcol
  exact ⟨c.comp (torusDivHomDispGraphHom T D hTD p k hnowrap)⟩

/-- Chromatic-number monotonicity under periodic tiling:
$\chi(G(\mathbb{Z}^d_D, p, k)) \le \chi(G(\mathbb{Z}^d_T, p, k))$. -/
theorem chromaticNumber_torusDispGraph_le_tile {d : ℕ} (T D : Fin d → ℕ)
    [∀ i, NeZero (T i)] [∀ i, NeZero (D i)]
    (hTD : ∀ i : Fin d, T i ∣ D i) (p : Fin d → ℤ) (k : ℕ)
    (hnowrap : ∀ i : Fin d, T i = D i ∨ 2 * ((p i).natAbs + k) < T i) :
    (torusDispGraph D (torusProj D p) k).chromaticNumber ≤
      (torusDispGraph T (torusProj T p) k).chromaticNumber :=
  SimpleGraph.chromaticNumber_mono_of_hom (torusDivHomDispGraphHom T D hTD p k hnowrap)

/-- Smallest power of two greater than or equal to `n`. -/
@[expose]
def nextPow2 (n : ℕ) : ℕ :=
  2 ^ Nat.clog 2 n

/-- Definitional unfolding of `nextPow2`. -/
lemma nextPow2_def (n : ℕ) : nextPow2 n = 2 ^ Nat.clog 2 n := by rfl

/-- `nextPow2 n` is always positive. -/
lemma nextPow2_pos (n : ℕ) : 0 < nextPow2 n :=
  pow_pos (by decide) _

/-- `nextPow2 n` is at least `n`. -/
lemma self_le_nextPow2 (n : ℕ) : n ≤ nextPow2 n :=
  Nat.le_pow_clog (by decide) n

/-- Power-of-two clamped tile dimension $\min(D_i, 2^{\lceil \log_2 \mathrm{req} \rceil})$. -/
@[expose]
def clampedTileDim (Di req : ℕ) : ℕ :=
  min Di (nextPow2 req)

/-- Definitional unfolding of `clampedTileDim`. -/
lemma clampedTileDim_def (Di req : ℕ) : clampedTileDim Di req = min Di (nextPow2 req) := by rfl

/-- `clampedTileDim Di req` is positive whenever `0 < Di`. -/
lemma clampedTileDim_pos {Di : ℕ} (hDi : 0 < Di) (req : ℕ) : 0 < clampedTileDim Di req :=
  lt_min hDi (nextPow2_pos req)

/-- `clampedTileDim Di req` is non-zero whenever `Di` is non-zero. -/
scoped instance instNeZeroClampedTileDim (Di req : ℕ) [NeZero Di] :
    NeZero (clampedTileDim Di req) :=
  ⟨Nat.ne_of_gt (clampedTileDim_pos (NeZero.pos Di) req)⟩

/-- `clampedTileDim Di req` is either clamped to `Di` or satisfies `req ≤ clampedTileDim Di req`.
-/
lemma clampedTileDim_eq_or_ge (Di req : ℕ) :
    clampedTileDim Di req = Di ∨ req ≤ clampedTileDim Di req := by
  rw [clampedTileDim_def]
  by_cases h : Di ≤ nextPow2 req
  · exact Or.inl (min_eq_left h)
  · right
    rw [min_eq_right (le_of_not_ge h)]
    exact self_le_nextPow2 req

/-- Whenever $D_i = 2^e$, `clampedTileDim Di req` divides $D_i$. -/
lemma clampedTileDim_dvd_of_pow_two {Di e : ℕ} (hD : Di = 2 ^ e) (req : ℕ) :
    clampedTileDim Di req ∣ Di := by
  rw [clampedTileDim_def, nextPow2_def, hD]
  by_cases h : e ≤ Nat.clog 2 req
  · rw [min_eq_left (Nat.pow_le_pow_right (by decide) h)]
  · rw [min_eq_right (Nat.pow_le_pow_right (by decide) (le_of_not_ge h))]
    exact Nat.pow_dvd_pow 2 (le_of_not_ge h)

/-- Power-of-two clamped tile dimension rule: in dimension $i$, takes the smallest power of two at
least $2(|p_i| + k) + 1$, clamped at $D_i$. -/
@[expose]
def lqcdTileDim {d : ℕ} (D : Fin d → ℕ) (p : Fin d → ℤ) (k : ℕ) (i : Fin d) : ℕ :=
  clampedTileDim (D i) (2 * ((p i).natAbs + k) + 1)

/-- Definitional unfolding of `lqcdTileDim`. -/
lemma lqcdTileDim_def {d : ℕ} (D : Fin d → ℕ) (p : Fin d → ℤ) (k : ℕ) (i : Fin d) :
    lqcdTileDim D p k i = clampedTileDim (D i) (2 * ((p i).natAbs + k) + 1) := by rfl

/-- `lqcdTileDim D p k i` is non-zero whenever `D i` is non-zero. -/
scoped instance instNeZeroLqcdTileDim {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (p : Fin d → ℤ) (k : ℕ) (i : Fin d) : NeZero (lqcdTileDim D p k i) :=
  instNeZeroClampedTileDim (D i) (2 * ((p i).natAbs + k) + 1)

/-- On any power-of-two toroidal lattice $D$, any proper $m$-coloring of the
`lqcdTileDim D p k` tile pulls back to a proper $m$-coloring of the full lattice
`torusDispGraph D (torusProj D p) k`. -/
theorem lqcdTile_colorable_full {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (hpow : ∀ i : Fin d, ∃ e : ℕ, D i = 2 ^ e) (p : Fin d → ℤ) (k m : ℕ)
    (hcol : (torusDispGraph (lqcdTileDim D p k) (torusProj (lqcdTileDim D p k) p) k).Colorable m) :
    (torusDispGraph D (torusProj D p) k).Colorable m := by
  refine colorable_torusDispGraph_of_tile (lqcdTileDim D p k) D
    (fun i ↦ by obtain ⟨e, he⟩ := hpow i; exact clampedTileDim_dvd_of_pow_two he _)
    p k m (fun i ↦ ?_) hcol
  rcases clampedTileDim_eq_or_ge (D i) (2 * ((p i).natAbs + k) + 1) with hEq | hge
  · exact Or.inl hEq
  · exact Or.inr (by rw [lqcdTileDim_def]; omega)

end PeriodicTiling

end Papers.arxiv_2106_01275
