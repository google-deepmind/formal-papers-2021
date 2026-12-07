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

public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2106_01275.ClearancesAndTiling

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Chromatic Number and Non-Overlapping Regime ($p \ge k$) on Infinite Lattices

This module formalizes the infinite-lattice chromatic number $col(\mathbb{Z}^d_\infty, p, k)$ and
the non-overlapping regime $p \ge k$ (``, ``, ``) of
Section 3.2 (``) and Appendix A of `arXiv:2106.01275v2`:

- **Chromatic number and clique bound**: `dispChromaticNum`, exact bridge
  `chromaticNumber_dispGraph_eq` to Mathlib's `SimpleGraph.chromaticNumber`, finite colorability
  `dispGraph_colorable`, and `card_le_dispChromaticNum_of_clique`.
- **Dimension reduction for $p \ge k$ (``)**: `not_mem_dispNeighborhood_of_fst_eq`
  showing that for $p \ge k$, distinct nodes sharing their first coordinate $y_0 = x_0$ are never
  displaced neighbors, `colorable_dispGraph_of_one_dim`, and `dispChromaticNum_eq_one_dim`.
- **Exact chromatic number for $p = k$ (``)**: `dispChromaticNum_eq_of_eq` and
  `chromaticNumber_dispGraph_of_eq`, proving $col(\mathbb{Z}^d_\infty, k, k) = 2k + 1$.
- **Exact chromatic number for $p > k$ (``)**: `dispChromaticNum_eq_of_lt`,
  `dispChromaticNum_eq_ceil_of_lt`, and `chromaticNumber_dispGraph_of_lt`, proving
  $col(\mathbb{Z}^d_\infty, p, k) = \lceil \frac{2p}{p - k} \rceil =
  \lceil \frac{2k}{p - k} \rceil + 2$.

## Main declarations

- `Papers.arxiv_2106_01275.dispChromaticNum`,
  `Papers.arxiv_2106_01275.chromaticNumber_dispGraph_eq`,
  `Papers.arxiv_2106_01275.dispGraph_colorable`,
  `Papers.arxiv_2106_01275.card_le_dispChromaticNum_of_clique`
- `Papers.arxiv_2106_01275.not_mem_dispNeighborhood_of_fst_eq`,
  `Papers.arxiv_2106_01275.colorable_dispGraph_of_one_dim`,
  `Papers.arxiv_2106_01275.dispChromaticNum_eq_one_dim`
- `Papers.arxiv_2106_01275.dispChromaticNum_eq_of_eq`,
  `Papers.arxiv_2106_01275.chromaticNumber_dispGraph_of_eq`
- `Papers.arxiv_2106_01275.dispChromaticNum_eq_of_lt`,
  `Papers.arxiv_2106_01275.dispChromaticNum_eq_ceil_of_lt`,
  `Papers.arxiv_2106_01275.chromaticNumber_dispGraph_of_lt`

## Source correspondence

- `Sections/Probing_w_Displacements.tex` (`arXiv:2106.01275v2`):
  `` (lines 112–170), `` (lines 136–139), ``
  (lines 162–165), `` (lines 167–170).
- `Sections/Appendix.tex`: proofs of `\cref{thm:1}` (lines 4–10),
  `\cref{thm:2}` (lines 13–16), and `\cref{thm:3}` (lines 18–28).

## Formalization Notes

None.
-/

public section

open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2106_01275

section ChromaticNumberAndDimensionReduction

/-- Infinite-lattice displacement chromatic number $col(\mathbb{Z}^d_\infty, p, k)$. -/
noncomputable def dispChromaticNum (d : ℕ) (hd : 0 < d) (p k : ℕ) : ℕ :=
  sInf {m : ℕ | (dispGraph d hd p k).Colorable m}

/-- Definitional unfolding of `dispChromaticNum`. -/
lemma dispChromaticNum_def (d : ℕ) (hd : 0 < d) (p k : ℕ) :
    dispChromaticNum d hd p k = sInf {m : ℕ | (dispGraph d hd p k).Colorable m} := by rfl

/-- Finite colorability of `dispGraph d hd p k` for every `d ≥ 1` and `p, k : ℕ`. -/
theorem dispGraph_colorable (d : ℕ) (hd : 0 < d) (p k : ℕ) :
    ∃ m : ℕ, (dispGraph d hd p k).Colorable m := by
  let T : Fin d → ℕ := fun _ ↦ 2 * (p + k + 1)
  have instNZ : ∀ i, NeZero (T i) := fun _ ↦ ⟨by dsimp [T]; omega⟩
  exact ⟨_, colorable_dispGraph_of_torus hd T p k _
    (by dsimp [T]; omega) (fun _ _ ↦ by dsimp [T]; omega)
    (dispGreedyColoring_colorable T _ k)⟩

/-- Exact bridge between Mathlib's `SimpleGraph.chromaticNumber` (`ℕ∞`) and `dispChromaticNum`
(`ℕ`) on `dispGraph d hd p k`. -/
theorem chromaticNumber_dispGraph_eq (d : ℕ) (hd : 0 < d) (p k : ℕ) :
    (dispGraph d hd p k).chromaticNumber = dispChromaticNum d hd p k := by
  obtain ⟨m, hm⟩ := dispGraph_colorable d hd p k
  rw [hm.chromaticNumber_eq_sInf, dispChromaticNum_def]

/-- Characterization of `dispChromaticNum d hd p k = M` via an upper coloring and a lower bound.
-/
lemma dispChromaticNum_eq_of_le_of_colorable {d : ℕ} (hd : 0 < d) {p k M : ℕ}
    (hcol : (dispGraph d hd p k).Colorable M)
    (hlb : ∀ m : ℕ, (dispGraph d hd p k).Colorable m → M ≤ m) :
    dispChromaticNum d hd p k = M :=
  le_antisymm (Nat.sInf_le hcol) (le_csInf ⟨M, hcol⟩ hlb)

/-- Every finite clique in `dispGraph d hd p k` has cardinality at most any proper coloring size.
-/
lemma card_le_of_clique {d : ℕ} (hd : 0 < d) {p k m : ℕ} (C : Finset (Fin d → ℤ))
    (hC : ∀ x ∈ C, ∀ y ∈ C, y ∈ dispNeighborhood x (dispAxisVec d hd p) k)
    (hcol : (dispGraph d hd p k).Colorable m) :
    C.card ≤ m := by
  obtain ⟨c⟩ := hcol
  have hinj : Set.InjOn c C := fun x hx y hy hxy ↦ by
    by_contra hne
    exact c.valid ((dispGraph_adj d hd p k x y).2 ⟨hne, hC x hx y hy⟩) hxy
  simpa using Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ _) hinj

/-- Every finite clique in `dispGraph d hd p k` has cardinality at most
`dispChromaticNum d hd p k`. -/
theorem card_le_dispChromaticNum_of_clique {d : ℕ} (hd : 0 < d) {p k : ℕ}
    (C : Finset (Fin d → ℤ))
    (hC : ∀ x ∈ C, ∀ y ∈ C, y ∈ dispNeighborhood x (dispAxisVec d hd p) k) :
    C.card ≤ dispChromaticNum d hd p k := by
  obtain ⟨M, hM⟩ := dispGraph_colorable d hd p k
  exact le_csInf ⟨M, hM⟩ fun m hm ↦ card_le_of_clique hd C hC hm

private lemma coord_sub_le_intL1Dist {d : ℕ} (c y : Fin d → ℤ) (i : Fin d) :
    (c i - y i).natAbs ≤ intL1Dist c y :=
  Finset.single_le_sum (f := fun j : Fin d ↦ (c j - y j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma intAxisPoint_disp_dist {d : ℕ} (hd : 0 < d) (a s b : ℤ) :
    intL1Dist (intAxisPoint d ⟨0, hd⟩ a + intAxisPoint d ⟨0, hd⟩ s)
      (intAxisPoint d ⟨0, hd⟩ b) = (a + s - b).natAbs := by
  rw [← intAxisPoint_add, intL1Dist_def]
  have hsub : intAxisPoint d ⟨0, hd⟩ (a + s) - intAxisPoint d ⟨0, hd⟩ b =
      intAxisPoint d ⟨0, hd⟩ (a + s - b) := by
    ext i; simp only [Pi.sub_apply, intAxisPoint_apply]; split_ifs <;> simp
  rw [hsub, intL1Norm_intAxisPoint]

/-- First-coordinate separation in the non-overlapping regime: for $x \in \mathbb{Z}^d_\infty$, if
$p \ge k$, then every $y \ne x$ with $y_0 = x_0$ satisfies $y \notin N^d(x, p, k)$. -/
theorem not_mem_dispNeighborhood_of_fst_eq {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : k ≤ p)
    {x y : Fin d → ℤ} (hne : y ≠ x) (hfst : y ⟨0, hd⟩ = x ⟨0, hd⟩) :
    y ∉ dispNeighborhood x (dispAxisVec d hd p) k := by
  intro hy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hi0 : i ≠ ⟨0, hd⟩ := fun h ↦ hi (h ▸ hfst)
  have hle_sum : ∀ c : Fin d → ℤ,
      (c ⟨0, hd⟩ - y ⟨0, hd⟩).natAbs + (c i - y i).natAbs ≤ intL1Dist c y := fun c ↦ by
    rw [intL1Dist_def, intL1Norm_def]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({⟨0, hd⟩, i} : Finset (Fin d)))
      (fun j _ _ ↦ Nat.zero_le ((c j - y j).natAbs))
    rwa [Finset.sum_pair hi0.symm] at hsum
  rw [mem_dispNeighborhood] at hy
  rcases hy with h | h
  · have h1 := hle_sum (x + dispAxisVec d hd p)
    have h0 : ((x + dispAxisVec d hd p) ⟨0, hd⟩ - y ⟨0, hd⟩).natAbs = p := by simp [hfst]
    have hi1 : ((x + dispAxisVec d hd p) i - y i).natAbs = (x i - y i).natAbs := by simp [hi0]
    omega
  · have h1 := hle_sum (x - dispAxisVec d hd p)
    have h0 : ((x - dispAxisVec d hd p) ⟨0, hd⟩ - y ⟨0, hd⟩).natAbs = p := by simp [hfst]
    have hi1 : ((x - dispAxisVec d hd p) i - y i).natAbs = (x i - y i).natAbs := by simp [hi0]
    omega

/-- Dimension reduction for $p \ge k$: any proper $m$-coloring of the 1D graph
`dispGraph 1 Nat.one_pos p k` lifts via the first coordinate to a proper $m$-coloring of
`dispGraph d hd p k`. -/
theorem colorable_dispGraph_of_one_dim {d : ℕ} (hd : 0 < d) {p k m : ℕ} (hpk : k ≤ p)
    (h1 : (dispGraph 1 Nat.one_pos p k).Colorable m) :
    (dispGraph d hd p k).Colorable m := by
  obtain ⟨c⟩ := h1
  refine ⟨Coloring.mk (fun x ↦ c (fun _ ↦ x ⟨0, hd⟩)) fun {x y} hadj ↦ ?_⟩
  rw [dispGraph_adj] at hadj
  rcases hadj with ⟨hne, hy⟩
  have hfst : x ⟨0, hd⟩ ≠ y ⟨0, hd⟩ := fun h ↦
    not_mem_dispNeighborhood_of_fst_eq hd hpk hne.symm h.symm hy
  refine c.valid ?_
  rw [dispGraph_adj, mem_dispNeighborhood]
  refine ⟨fun h ↦ hfst (congrArg (fun f ↦ f ⟨0, Nat.one_pos⟩) h), ?_⟩
  rw [mem_dispNeighborhood] at hy
  rcases hy with h | h
  · left
    have h0 := (coord_sub_le_intL1Dist (x + dispAxisVec d hd p) y ⟨0, hd⟩).trans h
    simpa [intL1Dist_def, intL1Norm_def] using h0
  · right
    have h0 := (coord_sub_le_intL1Dist (x - dispAxisVec d hd p) y ⟨0, hd⟩).trans h
    simpa [intL1Dist_def, intL1Norm_def] using h0

/-- Exact 1D chromatic-number reduction: for $p \ge k$,
$col(\mathbb{Z}^d_\infty, p, k) = col(\mathbb{Z}^1_\infty, p, k)$. -/
theorem dispChromaticNum_eq_one_dim {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : k ≤ p) :
    dispChromaticNum d hd p k = dispChromaticNum 1 Nat.one_pos p k := by
  apply le_antisymm
  · obtain ⟨M, hM⟩ := dispGraph_colorable 1 Nat.one_pos p k
    exact le_csInf ⟨M, hM⟩ fun m hm ↦
      Nat.sInf_le (colorable_dispGraph_of_one_dim hd hpk hm)
  · obtain ⟨M, hM⟩ := dispGraph_colorable d hd p k
    refine le_csInf ⟨M, hM⟩ fun m hm ↦ ?_
    obtain ⟨c⟩ := hm
    refine Nat.sInf_le ⟨Coloring.mk
      (fun u ↦ c (intAxisPoint d ⟨0, hd⟩ (u ⟨0, Nat.one_pos⟩))) fun {u v} hadj ↦ ?_⟩
    rw [dispGraph_adj, mem_dispNeighborhood] at hadj
    rcases hadj with ⟨hne, huv⟩
    refine c.valid ?_
    rw [dispGraph_adj, mem_dispNeighborhood]
    refine ⟨fun heq ↦ hne (funext fun j ↦ by
      obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
      have h0 := congrArg (fun f : Fin d → ℤ ↦ f ⟨0, hd⟩) heq
      simpa using h0), ?_⟩
    have hu_eq : intL1Dist (u + dispAxisVec 1 Nat.one_pos p) v =
        (u ⟨0, Nat.one_pos⟩ + p - v ⟨0, Nat.one_pos⟩).natAbs := by
      simp [intL1Dist_def, intL1Norm_def]
    have hu_sub : intL1Dist (u - dispAxisVec 1 Nat.one_pos p) v =
        (u ⟨0, Nat.one_pos⟩ - p - v ⟨0, Nat.one_pos⟩).natAbs := by
      simp [intL1Dist_def, intL1Norm_def]
    rcases huv with h | h
    · left; rw [hu_eq] at h; rw [dispAxisVec_def, intAxisPoint_disp_dist hd]; exact h
    · right; rw [hu_sub] at h
      have hneg : -dispAxisVec d hd p = intAxisPoint d ⟨0, hd⟩ (-(p : ℤ)) := by
        rw [dispAxisVec_def, intAxisPoint_neg]
      rw [sub_eq_add_neg, hneg, intAxisPoint_disp_dist hd]
      simpa [sub_eq_add_neg] using h

end ChromaticNumberAndDimensionReduction

section ExactChromaticNumPGeK

/-- Periodic `(2 * k + 1)`-colorability of `dispGraph d hd k k`. -/
theorem dispGraph_colorable_of_eq {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (dispGraph d hd k k).Colorable (2 * k + 1) := by
  refine colorable_dispGraph_of_one_dim hd le_rfl ?_
  let M : ℕ := 2 * k + 1
  have hMpos : (0 : ℤ) < M := by omega
  refine ⟨Coloring.mk
    (fun x ↦ ⟨(x ⟨0, Nat.one_pos⟩ % M).toNat, by
      have hlt := Int.emod_lt_of_pos (x ⟨0, Nat.one_pos⟩) hMpos
      have hnn := Int.emod_nonneg (x ⟨0, Nat.one_pos⟩) (by omega : (M : ℤ) ≠ 0)
      omega⟩)
    fun {x y} hadj hcol ↦ ?_⟩
  rw [dispGraph_adj] at hadj
  rcases hadj with ⟨hne, hy⟩
  have hfst : y ⟨0, Nat.one_pos⟩ ≠ x ⟨0, Nat.one_pos⟩ := fun h ↦
    not_mem_dispNeighborhood_of_fst_eq Nat.one_pos le_rfl hne.symm h hy
  have hdiff : (x ⟨0, Nat.one_pos⟩ - y ⟨0, Nat.one_pos⟩).natAbs ≤ 2 * k := by
    have h1 := natAbs_sub_le_of_mem_dispNeighborhood hy ⟨0, Nat.one_pos⟩
    simp only [dispAxisVec_apply, ↓reduceIte, Int.natAbs_natCast] at h1
    omega
  have heq_val : (x ⟨0, Nat.one_pos⟩ % M).toNat =
      (y ⟨0, Nat.one_pos⟩ % M).toNat := Fin.ext_iff.1 hcol
  have hmod : x ⟨0, Nat.one_pos⟩ % M = y ⟨0, Nat.one_pos⟩ % M := by
    have h1 := Int.emod_nonneg (x ⟨0, Nat.one_pos⟩) (by omega : (M : ℤ) ≠ 0)
    have h2 := Int.emod_nonneg (y ⟨0, Nat.one_pos⟩) (by omega : (M : ℤ) ≠ 0)
    omega
  have hdvd : (M : ℤ) ∣ (x ⟨0, Nat.one_pos⟩ - y ⟨0, Nat.one_pos⟩) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h ↦ hfst (by rw [h, mul_zero] at hq; omega)
  have habs : (x ⟨0, Nat.one_pos⟩ - y ⟨0, Nat.one_pos⟩).natAbs = M * q.natAbs := by
    rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
  have hmul : M ≤ M * q.natAbs := Nat.le_mul_of_pos_right M (Int.natAbs_pos.mpr hq0)
  omega

/-- Exact chromatic number at equality: if $p = k$, then $col(\mathbb{Z}^d_\infty, p, k) = 2k + 1$.
-/
theorem dispChromaticNum_eq_of_eq {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : p = k) :
    dispChromaticNum d hd p k = 2 * k + 1 := by
  subst hpk
  refine dispChromaticNum_eq_of_le_of_colorable hd (dispGraph_colorable_of_eq hd p) fun m hm ↦ ?_
  let C : Finset (Fin d → ℤ) := (Finset.Icc (-(p : ℤ)) (p : ℤ)).image (intAxisPoint d ⟨0, hd⟩)
  have hinj : Function.Injective (intAxisPoint d ⟨0, hd⟩) := fun a b h ↦ by
    simpa using congrArg (fun f : Fin d → ℤ ↦ f ⟨0, hd⟩) h
  have hcard : C.card = 2 * p + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    omega
  rw [← hcard]
  refine card_le_of_clique hd C (fun u hu v hv ↦ ?_) hm
  rw [Finset.mem_image] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  rw [Finset.mem_Icc] at ha hb
  rw [mem_dispNeighborhood]
  by_cases hab : a ≤ b
  · left; rw [dispAxisVec_def, intAxisPoint_disp_dist hd a p b]; omega
  · right
    have hneg : -dispAxisVec d hd p = intAxisPoint d ⟨0, hd⟩ (-(p : ℤ)) := by
      rw [dispAxisVec_def, intAxisPoint_neg]
    rw [sub_eq_add_neg, hneg, intAxisPoint_disp_dist hd a (-p) b]
    omega

/-- Exact `SimpleGraph.chromaticNumber` at equality: if $p = k$, then
$\chi(G(\mathbb{Z}^d_\infty, p, k)) = 2k + 1$. -/
theorem chromaticNumber_dispGraph_of_eq {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : p = k) :
    (dispGraph d hd p k).chromaticNumber = 2 * k + 1 := by
  rw [chromaticNumber_dispGraph_eq, dispChromaticNum_eq_of_eq hd hpk]
  push_cast
  rfl

/-- Ceiling quotient $\lceil a / b \rceil = (a + b - 1) / b$ in $\mathbb{N}$. -/
@[expose]
def ceilDivNat (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Definitional unfolding of `ceilDivNat`. -/
lemma ceilDivNat_def (a b : ℕ) : ceilDivNat a b = (a + b - 1) / b := by rfl

/-- Arithmetic identity $\lceil \frac{2p}{p - k} \rceil = \lceil \frac{2k}{p - k} \rceil + 2$
for $k < p$. -/
lemma ceilDivNat_two_mul_eq {p k : ℕ} (hkp : k < p) :
    ceilDivNat (2 * p) (p - k) = ceilDivNat (2 * k) (p - k) + 2 := by
  rw [ceilDivNat_def, ceilDivNat_def]
  have ha : 0 < p - k := Nat.sub_pos_of_lt hkp
  have heq : 2 * p + (p - k) - 1 = (2 * k + (p - k) - 1) + 2 * (p - k) := by omega
  rw [heq, Nat.add_mul_div_right _ _ ha]

/-- Exact agreement of `ceilDivNat n a` with `Nat.ceil ((n : ℚ) / a)` for every `n : ℕ` and
`0 < a`. -/
lemma ceilDivNat_eq_natCeil_rat_of_pos (n : ℕ) {a : ℕ} (ha : 0 < a) :
    ceilDivNat n a = Nat.ceil ((n : ℚ) / a) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ceilDivNat_def, zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have haq : (0 : ℚ) < a := Nat.cast_pos.mpr ha
    let C : ℕ := ceilDivNat n a
    have h1 : C * a ≤ n + a - 1 := by
      rw [mul_comm]; exact Nat.mul_div_le (n + a - 1) a
    have hlt_mul := Nat.lt_mul_div_succ (n + a - 1) ha
    have hCa_add : (C + 1) * a = C * a + a := by ring
    have h2 : n + a - 1 < C * a + a := by
      change n + a - 1 < a * (C + 1) at hlt_mul
      rw [mul_comm a (C + 1), hCa_add] at hlt_mul
      exact hlt_mul
    have hle : n ≤ C * a := by omega
    have hCpos : 0 < C := by
      by_contra h0
      rw [Nat.le_zero.1 (le_of_not_gt h0), zero_mul] at hle
      omega
    change C = Nat.ceil ((n : ℚ) / a)
    symm
    refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le, div_le_iff₀ haq]
      exact_mod_cast hle
    · by_contra hlt
      have hcm1 : Nat.ceil ((n : ℚ) / a) ≤ C - 1 := by omega
      have hqle : (n : ℚ) / a ≤ ((C - 1 : ℕ) : ℚ) := Nat.ceil_le.1 hcm1
      rw [div_le_iff₀ haq] at hqle
      have hnat : n ≤ (C - 1) * a := by exact_mod_cast hqle
      have hmul : (C - 1) * a + a = C * a := by
        calc
          (C - 1) * a + a = (C - 1 + 1) * a := by ring
          _ = C * a := by rw [Nat.sub_add_cancel hCpos]
      have hcontra : n + a ≤ C * a := by rw [← hmul]; exact Nat.add_le_add_right hnat a
      omega

/-- Rational ceiling equivalence for $2p / (p - k)$ when $k < p$. -/
lemma ceilDivNat_eq_natCeil_rat {p k : ℕ} (hkp : k < p) :
    ceilDivNat (2 * p) (p - k) = Nat.ceil ((2 * p : ℚ) / (p - k)) := by
  have ha_sub : ((p : ℚ) - k) = ((p - k : ℕ) : ℚ) := by rw [Nat.cast_sub hkp.le]
  have hnum : (2 * (p : ℚ)) = ((2 * p : ℕ) : ℚ) := by push_cast; rfl
  rw [ha_sub, hnum]
  exact ceilDivNat_eq_natCeil_rat_of_pos (2 * p) (Nat.sub_pos_of_lt hkp)

/-- Periodic block colorability for $k < p$: `dispGraph d hd p k` is colorable with
`ceilDivNat (2 * p) (p - k)` colors. -/
theorem dispGraph_colorable_of_lt {d : ℕ} (hd : 0 < d) {p k : ℕ} (hkp : k < p) :
    (dispGraph d hd p k).Colorable (ceilDivNat (2 * p) (p - k)) := by
  refine colorable_dispGraph_of_one_dim hd hkp.le ?_
  let a : ℕ := p - k
  let C : ℕ := ceilDivNat (2 * p) a
  have ha : 0 < a := Nat.sub_pos_of_lt hkp
  have h2p_pos : (0 : ℤ) < 2 * p := by omega
  have hlt_mul := Nat.lt_mul_div_succ (2 * p + a - 1) ha
  have hCa_add : (C + 1) * a = C * a + a := by ring
  have hCa : 2 * p ≤ C * a := by
    change 2 * p + a - 1 < a * (C + 1) at hlt_mul
    rw [mul_comm a (C + 1), hCa_add] at hlt_mul
    omega
  refine ⟨Coloring.mk
    (fun x ↦ ⟨(x ⟨0, Nat.one_pos⟩ % (2 * p)).toNat / a, by
      have hlt := Int.emod_lt_of_pos (x ⟨0, Nat.one_pos⟩) h2p_pos
      have hnn := Int.emod_nonneg (x ⟨0, Nat.one_pos⟩) (by omega : (2 * (p : ℤ)) ≠ 0)
      have htoNat : (x ⟨0, Nat.one_pos⟩ % (2 * p)).toNat < C * a := by omega
      exact Nat.div_lt_of_lt_mul (mul_comm C a ▸ htoNat)⟩)
    fun {x y} hadj hcol ↦ ?_⟩
  rw [dispGraph_adj] at hadj
  rcases hadj with ⟨_hne, hy⟩
  let x₀ : ℤ := x ⟨0, Nat.one_pos⟩
  let y₀ : ℤ := y ⟨0, Nat.one_pos⟩
  let rx : ℕ := (x₀ % (2 * p)).toNat
  let ry : ℕ := (y₀ % (2 * p)).toNat
  have hrx_nonneg : 0 ≤ x₀ % (2 * p) := Int.emod_nonneg x₀ (by omega)
  have hry_nonneg : 0 ≤ y₀ % (2 * p) := Int.emod_nonneg y₀ (by omega)
  have hrx_lt : rx < 2 * p := by have := Int.emod_lt_of_pos x₀ h2p_pos; omega
  have hry_lt : ry < 2 * p := by have := Int.emod_lt_of_pos y₀ h2p_pos; omega
  let q : ℕ := rx / a
  have hdiv_eq : ry / a = q := (Fin.ext_iff.1 hcol).symm
  have hr_diff : ((rx : ℤ) - ry).natAbs ≤ a - 1 := by
    have h1 : a * q ≤ rx := mul_comm q a ▸ Nat.div_mul_le_self rx a
    have h2 : rx < a * q + a := by
      have h := Nat.lt_mul_div_succ rx ha
      rw [mul_add, mul_one] at h
      exact h
    have h3 : a * q ≤ ry := by
      have h := Nat.div_mul_le_self ry a
      rw [hdiv_eq, mul_comm] at h
      exact h
    have h4 : ry < a * q + a := by
      have h := Nat.lt_mul_div_succ ry ha
      rw [hdiv_eq, mul_add, mul_one] at h
      exact h
    omega
  let qx : ℤ := x₀ / (2 * p)
  let qy : ℤ := y₀ / (2 * p)
  have hx_decomp : x₀ = (2 * p : ℤ) * qx + rx := by
    dsimp [qx, rx]
    rw [Int.toNat_of_nonneg hrx_nonneg, Int.mul_ediv_add_emod]
  have hy_decomp : y₀ = (2 * p : ℤ) * qy + ry := by
    dsimp [qy, ry]
    rw [Int.toNat_of_nonneg hry_nonneg, Int.mul_ediv_add_emod]
  have hgap : (x₀ - y₀).natAbs ≤ p - k - 1 ∨ p + k + 1 ≤ (x₀ - y₀).natAbs := by
    by_cases hq : qx = qy
    · left
      have hdiff_eq : x₀ - y₀ = rx - ry := by rw [hx_decomp, hy_decomp, hq]; ring
      omega
    · right
      have hq_ne : qx + 1 ≤ qy ∨ qy + 1 ≤ qx := by omega
      rcases hq_ne with hq1 | hq2
      · have hmul : (2 * p : ℤ) ≤ (2 * p : ℤ) * (qy - qx) := by
          simpa using mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ qy - qx) (by omega)
        have hsub_eq : y₀ - x₀ = (2 * p : ℤ) * (qy - qx) + (ry - rx) := by
          rw [hx_decomp, hy_decomp]; ring
        omega
      · have hmul : (2 * p : ℤ) ≤ (2 * p : ℤ) * (qx - qy) := by
          simpa using mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ qx - qy) (by omega)
        have hsub_eq : x₀ - y₀ = (2 * p : ℤ) * (qx - qy) + (rx - ry) := by
          rw [hx_decomp, hy_decomp]; ring
        omega
  rw [mem_dispNeighborhood] at hy
  rcases hy with h | h
  · have h0 : (x₀ + p - y₀).natAbs ≤ k := by
      simpa [x₀, y₀] using (coord_sub_le_intL1Dist (x + dispAxisVec 1 Nat.one_pos p) y
        ⟨0, Nat.one_pos⟩).trans h
    omega
  · have h0 : (x₀ - p - y₀).natAbs ≤ k := by
      simpa [x₀, y₀] using (coord_sub_le_intL1Dist (x - dispAxisVec 1 Nat.one_pos p) y
        ⟨0, Nat.one_pos⟩).trans h
    omega

/-- Exact chromatic number for $p > k$:
$col(\mathbb{Z}^d_\infty, p, k) = \lceil \frac{2p}{p - k} \rceil$. -/
theorem dispChromaticNum_eq_of_lt {d : ℕ} (hd : 0 < d) {p k : ℕ} (hkp : k < p) :
    dispChromaticNum d hd p k = ceilDivNat (2 * p) (p - k) := by
  refine dispChromaticNum_eq_of_le_of_colorable hd (dispGraph_colorable_of_lt hd hkp)
    fun m hm ↦ ?_
  obtain ⟨c⟩ := hm
  let a : ℕ := p - k
  have ha : 0 < a := Nat.sub_pos_of_lt hkp
  let f : Fin (2 * p) → Fin m := fun t ↦ c (intAxisPoint d ⟨0, hd⟩ (t : ℕ))
  have hsep : ∀ u v : Fin (2 * p), f u = f v →
      ¬(a ≤ ((u : ℤ) - v).natAbs ∧ ((u : ℤ) - v).natAbs ≤ p + k) := by
    intro u v huv ⟨hlo, hhi⟩
    have hne : u ≠ v := fun h ↦ by subst h; simp [a] at hlo; omega
    have hne_pt : intAxisPoint d ⟨0, hd⟩ (u : ℕ) ≠ intAxisPoint d ⟨0, hd⟩ (v : ℕ) :=
      fun h ↦ hne (Fin.ext (by
        have h0 := congrArg (fun g : Fin d → ℤ ↦ g ⟨0, hd⟩) h
        simp only [intAxisPoint_apply, ↓reduceIte] at h0
        exact Nat.cast_injective h0))
    have hadj : (dispGraph d hd p k).Adj (intAxisPoint d ⟨0, hd⟩ (u : ℕ))
        (intAxisPoint d ⟨0, hd⟩ (v : ℕ)) := by
      rw [dispGraph_adj, mem_dispNeighborhood]
      refine ⟨hne_pt, ?_⟩
      by_cases huv_le : (u : ℕ) ≤ (v : ℕ)
      · left; rw [dispAxisVec_def, intAxisPoint_disp_dist hd]; omega
      · right
        have hneg : -dispAxisVec d hd p = intAxisPoint d ⟨0, hd⟩ (-(p : ℤ)) := by
          rw [dispAxisVec_def, intAxisPoint_neg]
        rw [sub_eq_add_neg, hneg, intAxisPoint_disp_dist hd]
        omega
    exact c.valid hadj huv
  have hfiber : ∀ j : Fin m, (Finset.univ.filter (fun t : Fin (2 * p) ↦ f t = j)).card ≤ a := by
    intro j
    by_cases hne : (Finset.univ.filter (fun t : Fin (2 * p) ↦ f t = j)).Nonempty
    · let F : Finset (Fin (2 * p)) := Finset.univ.filter (fun t : Fin (2 * p) ↦ f t = j)
      let t₀ : Fin (2 * p) := F.min' hne
      have ht₀_val : f t₀ = j := (Finset.mem_filter.1 (F.min'_mem hne)).2
      let φ : Fin (2 * p) → Fin a := fun t ↦
        if h : (t : ℕ) - (t₀ : ℕ) < a then ⟨(t : ℕ) - (t₀ : ℕ), h⟩
        else ⟨(t : ℕ) - (t₀ : ℕ) - (p + k), by omega⟩
      refine (Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) ?_).trans
        (by simp)
      intro t₁ ht₁ t₂ ht₂ hφ
      have ht₁_le : (t₀ : ℕ) ≤ (t₁ : ℕ) := Fin.mk_le_mk.1 (F.min'_le t₁ ht₁)
      have ht₂_le : (t₀ : ℕ) ≤ (t₂ : ℕ) := Fin.mk_le_mk.1 (F.min'_le t₂ ht₂)
      have hnot₁ := hsep t₀ t₁ (ht₀_val.trans (Finset.mem_filter.1 ht₁).2.symm)
      have hnot₂ := hsep t₀ t₂ (ht₀_val.trans (Finset.mem_filter.1 ht₂).2.symm)
      have hnot₁₂ := hsep t₁ t₂
        ((Finset.mem_filter.1 ht₁).2.trans (Finset.mem_filter.1 ht₂).2.symm)
      ext
      dsimp only [φ] at hφ
      split_ifs at hφ with h1 h2 h2 <;> simp only [Fin.mk.injEq] at hφ <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
      exact Nat.zero_le a
  have hsum : 2 * p ≤ m * a := by
    calc
      2 * p = (Finset.univ : Finset (Fin (2 * p))).card := by simp
      _ = ∑ j : Fin m, (Finset.univ.filter (fun t : Fin (2 * p) ↦ f t = j)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset (Fin m)))
          (fun _ _ ↦ Finset.mem_univ _)]
      _ ≤ ∑ _j : Fin m, a := Finset.sum_le_sum fun j _ ↦ hfiber j
      _ = m * a := by simp
  rw [ceilDivNat_def]
  calc
    (2 * p + a - 1) / a ≤ (m * a + (a - 1)) / a := Nat.div_le_div_right (by omega)
    _ = m + (a - 1) / a := by rw [mul_comm m a, Nat.mul_add_div ha m (a - 1)]
    _ = m := by rw [Nat.div_eq_of_lt (by omega), add_zero]

/-- Rational ceiling forms for $p > k$:
$col(\mathbb{Z}^d_\infty, p, k) = \lceil \frac{2p}{p - k} \rceil =
\lceil \frac{2k}{p - k} \rceil + 2$. -/
theorem dispChromaticNum_eq_ceil_of_lt {d : ℕ} (hd : 0 < d) {p k : ℕ} (hkp : k < p) :
    dispChromaticNum d hd p k = Nat.ceil ((2 * p : ℚ) / (p - k)) ∧
      dispChromaticNum d hd p k = Nat.ceil ((2 * k : ℚ) / (p - k)) + 2 := by
  have h1 : dispChromaticNum d hd p k = Nat.ceil ((2 * p : ℚ) / (p - k)) := by
    rw [dispChromaticNum_eq_of_lt hd hkp, ceilDivNat_eq_natCeil_rat hkp]
  refine ⟨h1, ?_⟩
  rw [dispChromaticNum_eq_of_lt hd hkp, ceilDivNat_two_mul_eq hkp]
  congr 1
  have ha_sub : ((p : ℚ) - k) = ((p - k : ℕ) : ℚ) := by rw [Nat.cast_sub hkp.le]
  have hnum : (2 * (k : ℚ)) = ((2 * k : ℕ) : ℚ) := by push_cast; rfl
  rw [ha_sub, hnum]
  exact ceilDivNat_eq_natCeil_rat_of_pos (2 * k) (Nat.sub_pos_of_lt hkp)

/-- Exact `SimpleGraph.chromaticNumber` for $p > k$:
$\chi(G(\mathbb{Z}^d_\infty, p, k)) = \lceil \frac{2p}{p - k} \rceil =
\lceil \frac{2k}{p - k} \rceil + 2$. -/
theorem chromaticNumber_dispGraph_of_lt {d : ℕ} (hd : 0 < d) {p k : ℕ} (hkp : k < p) :
    (dispGraph d hd p k).chromaticNumber = (Nat.ceil ((2 * p : ℚ) / (p - k)) : ℕ∞) ∧
      (dispGraph d hd p k).chromaticNumber = (Nat.ceil ((2 * k : ℚ) / (p - k)) : ℕ∞) + 2 := by
  obtain ⟨h1, h2⟩ := dispChromaticNum_eq_ceil_of_lt hd hkp
  rw [chromaticNumber_dispGraph_eq]
  exact ⟨by rw [h1], by rw [h2]; push_cast; rfl⟩

end ExactChromaticNumPGeK

end Papers.arxiv_2106_01275
