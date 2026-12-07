module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Papers.arxiv_2102_04746.MeshPoincare
import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace

/-!
# Hyperrectangular and Simplicial Mesh Partitions

This module formalizes concrete hyperrectangular (`RectMesh`, `cartesianRectMesh`,
`unitCubeRectMesh`) and simplicial 2D (`uniformTriConvexMesh`, `unitSquareSimplexMesh`) mesh
partitions over open bounded domains $\Omega \subset \mathbb{R}^d$, lifting to the general
`ConvexMesh` partition API of `Papers/arxiv-2102.04746/MeshPoincare.lean`, for Mats K. Brun,
Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth, *Modeling the process of speciation
using a multi-scale framework including error estimates* (`arXiv:2102.04746v2`), under standard
Lean axioms.

## Main declarations

- `closure_openBox_eq`, `diam_openBox_eq`, `boxMeshSize_le_diam_openBox`: closure and Euclidean
  diameter identities for non-degenerate hyperrectangles `FiniteElement.openBox a b`.
- `RectMesh`, `RectMesh.cell`, `RectMesh.toConvexMesh`, `RectMesh.elemDiam`, `RectMesh.maxDiam`,
  `RectMesh.volume_diff_iUnion_cells_eq_zero`, `RectMesh.integral_eq_sum_cells`: finite
  hyperrectangular mesh partitions $\mathcal{Z}_h$ and canonical embedding into `ConvexMesh`.
- `cartesianRectMesh`, `unitCubeRectMesh`, `elemDiam_unitCubeRectMesh`, `cell_unitCubeRectMesh_one`:
  concrete uniform $N^d$ Cartesian mesh partitions of arbitrary hyperrectangles and of the benchmark
  unit cube $\Omega = (0, 1)^3$.
- `unitSquareOpen2D`, `coe_unitSquareOpen2D`, `uniformTriConvexMesh`,
  `elemDiam_uniformTriConvexMesh`, `unitSquareSimplexMesh`, `elemDiam_unitSquareSimplexMesh`:
  concrete uniform structured and two-triangle simplicial `ConvexMesh` partitions of $(0, 1)^2$.

## Source correspondence

- Section 4.1 (`\label{sec:eestimates}`): `RectMesh`, `RectMesh.toConvexMesh`, `RectMesh.elemDiam`,
  `RectMesh.maxDiam`, `cartesianRectMesh`, `unitCubeRectMesh`, `uniformTriConvexMesh`,
  `unitSquareSimplexMesh`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746
open MeasureTheory Set Filter TopologicalSpace Bornology Matrix
open scoped Distributions ENNReal InnerProductSpace Topology NNReal

variable {d : ℕ} {Ω : Opens (Euc d)}

/-! ### 1. Closure and Euclidean diameter of hyperrectangles -/
/-- The closure of a non-degenerate open hyperrectangle `(a, b)` is `[a, b]`. -/
theorem closure_openBox_eq {a b : Fin d → ℝ} (hab : ∀ j : Fin d, a j < b j) :
    closure (FiniteElement.openBox a b : Set (Euc d)) =
      {x : Euc d | ∀ j : Fin d, a j ≤ x j ∧ x j ≤ b j} := by
  have hclosed : IsClosed {x : Euc d | ∀ j : Fin d, a j ≤ x j ∧ x j ≤ b j} := by
    have hEq : {x : Euc d | ∀ j : Fin d, a j ≤ x j ∧ x j ≤ b j} =
        ⋂ j : Fin d, (fun x : Euc d => x j) ⁻¹' Icc (a j) (b j) := by ext x; simp [mem_Icc]
    rw [hEq]; exact isClosed_iInter fun j => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  refine Subset.antisymm (closure_minimal (fun x hx j => ?_) hclosed) fun x hx => ?_
  · rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx; exact ⟨(hx j).1.le, (hx j).2.le⟩
  · let mid : Euc d := WithLp.toLp 2 (fun j => (a j + b j) / 2)
    let tSeq : ℕ → ℝ := fun n => ((n : ℝ) + 1 + 1)⁻¹
    let seq : ℕ → Euc d := fun n => (1 - tSeq n) • x + tSeq n • mid
    have hmem : ∀ n : ℕ, seq n ∈ (FiniteElement.openBox a b : Set (Euc d)) := fun n => by
      rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]; intro j
      have ht0 : 0 < tSeq n := inv_pos.mpr (by positivity)
      have ht1 : tSeq n < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg' (α := ℝ) n])
      have hxj := hx j; have hj := hab j
      change a j < (1 - tSeq n) * x j + tSeq n * ((a j + b j) / 2) ∧
        (1 - tSeq n) * x j + tSeq n * ((a j + b j) / 2) < b j
      constructor <;> nlinarith
    have htend_t : Tendsto tSeq atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact (h1.comp (tendsto_add_atTop_nat 1)).congr fun n => by simp [tSeq, Nat.cast_add]
    have htend : Tendsto seq atTop (𝓝 x) := by
      simpa [seq] using (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_t).smul_const x).add
        (htend_t.smul_const mid)
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)
/-- The Euclidean diameter of `openBox a b` equals $(\sum_j (b_j - a_j)^2)^{1/2}$. -/
theorem diam_openBox_eq {a b : Fin d → ℝ} (hab : ∀ j : Fin d, a j < b j) :
    Metric.diam (FiniteElement.openBox a b : Set (Euc d)) =
      Real.sqrt (∑ j : Fin d, (b j - a j) ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy => ?_
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx hy; rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    have hxj := hx j; have hyj := hy j
    have habs : |x j - y j| ≤ b j - a j := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [Real.dist_eq] using sq_le_sq' (by linarith [abs_nonneg (x j - y j)]) habs
  · rw [← Metric.diam_closure]
    have ha_mem : WithLp.toLp 2 a ∈ closure (FiniteElement.openBox a b : Set (Euc d)) := by
      rw [closure_openBox_eq hab]; exact fun j => ⟨le_rfl, (hab j).le⟩
    have hb_mem : WithLp.toLp 2 b ∈ closure (FiniteElement.openBox a b : Set (Euc d)) := by
      rw [closure_openBox_eq hab]; exact fun j => ⟨(hab j).le, le_rfl⟩
    have hdist : dist (WithLp.toLp 2 b : Euc d) (WithLp.toLp 2 a : Euc d) =
        Real.sqrt (∑ j : Fin d, (b j - a j) ^ 2) := by
      rw [EuclideanSpace.dist_eq]; congr 1
      exact Finset.sum_congr rfl fun j _ => by simp [Real.dist_eq]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (FiniteElement.isBounded_openBox a b).closure hb_mem ha_mem
/-- Maximal coordinate side length `boxMeshSize a b` is at most `diam (openBox a b)`. -/
theorem boxMeshSize_le_diam_openBox {a b : Fin d → ℝ} (hab : ∀ j : Fin d, a j < b j) :
    FiniteElement.boxMeshSize a b ≤ Metric.diam (FiniteElement.openBox a b : Set (Euc d)) := by
  rw [diam_openBox_eq hab, FiniteElement.boxMeshSize_def]
  split_ifs with h
  · refine Finset.sup'_le h _ fun j _ => ?_
    rw [← Real.sqrt_sq (sub_nonneg.mpr (hab j).le)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (b i - a i))
      (Finset.mem_univ j))
  · exact Real.sqrt_nonneg _

/-! ### 2. Hyperrectangular mesh partitions `RectMesh` -/
/-- A finite hyperrectangular mesh partition $\mathcal{Z}_h$ of $\Omega \subset \mathbb{R}^d$. -/
@[ext] structure RectMesh (d : ℕ) (Ω : Opens (Euc d)) (ι : Type*) [Fintype ι] where
  /-- Lower coordinate corners $a_K \in \mathbb{R}^d$ for each element $K \in \mathcal{Z}_h$. -/
  a : ι → Fin d → ℝ
  /-- Upper coordinate corners $b_K \in \mathbb{R}^d$ for each element $K \in \mathcal{Z}_h$. -/
  b : ι → Fin d → ℝ
  /-- Coordinatewise non-degeneracy $a_{K, j} < b_{K, j}$. -/
  lt : ∀ K : ι, ∀ j : Fin d, a K j < b K j
  /-- Every open mesh element lies inside $\Omega$. -/
  cell_sub : ∀ K : ι, (FiniteElement.openBox (a K) (b K) : Set (Euc d)) ⊆ (Ω : Set (Euc d))
  /-- Distinct open mesh elements are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun K L : ι =>
    Disjoint (FiniteElement.openBox (a K) (b K) : Set (Euc d))
      (FiniteElement.openBox (a L) (b L) : Set (Euc d))
  /-- The closures of the mesh elements cover $\overline{\Omega}$. -/
  closure_eq : closure (Ω : Set (Euc d)) =
    ⋃ K : ι, closure (FiniteElement.openBox (a K) (b K) : Set (Euc d))

namespace RectMesh
variable {ι : Type*} [Fintype ι]
/-- The open hyperrectangular element $K \in \mathcal{Z}_h$ as an `Opens (Euc d)`. -/
def cell (mesh : RectMesh d Ω ι) (K : ι) : Opens (Euc d) :=
  FiniteElement.openBox (mesh.a K) (mesh.b K)
/-- Definitional unfolding of `RectMesh.cell`. -/
lemma cell_def (mesh : RectMesh d Ω ι) (K : ι) :
    mesh.cell K = FiniteElement.openBox (mesh.a K) (mesh.b K) := by rfl
/-- Open-set inclusion `mesh.cell K ≤ Ω`. -/
lemma cell_le (mesh : RectMesh d Ω ι) (K : ι) : mesh.cell K ≤ Ω := mesh.cell_sub K
/-- Canonical lift of a hyperrectangular mesh `RectMesh` to a `ConvexMesh`. -/
def toConvexMesh (mesh : RectMesh d Ω ι) : ConvexMesh d Ω ι where
  cell := mesh.cell
  convex := fun K => FiniteElement.convex_openBox (mesh.a K) (mesh.b K)
  isBounded := fun K => FiniteElement.isBounded_openBox (mesh.a K) (mesh.b K)
  nonempty := fun K => FiniteElement.nonempty_openBox (mesh.lt K)
  cell_sub := mesh.cell_sub
  pairwise_disjoint := mesh.pairwise_disjoint
  closure_eq := mesh.closure_eq
/-- Cells of `mesh.toConvexMesh` coincide with `mesh.cell`. -/
@[simp] lemma toConvexMesh_cell (mesh : RectMesh d Ω ι) (K : ι) :
    mesh.toConvexMesh.cell K = mesh.cell K := by rfl
/-- Every mesh element has finite Lebesgue volume. -/
lemma volume_cell_ne_top (mesh : RectMesh d Ω ι) (K : ι) :
    volume (mesh.cell K : Set (Euc d)) ≠ (⊤ : ℝ≥0∞) :=
  mesh.toConvexMesh.volume_cell_ne_top K
/-- Every mesh element has strictly positive Lebesgue volume. -/
lemma volume_cell_pos (mesh : RectMesh d Ω ι) (K : ι) :
    0 < volume (mesh.cell K : Set (Euc d)) := mesh.toConvexMesh.volume_cell_pos K
/-- The Euclidean diameter $h_K := \mathrm{diam}(K)$ of element $K \in \mathcal{Z}_h$. -/
def elemDiam (mesh : RectMesh d Ω ι) (K : ι) : ℝ := mesh.toConvexMesh.elemDiam K
/-- Definitional unfolding of `RectMesh.elemDiam`. -/
lemma elemDiam_def (mesh : RectMesh d Ω ι) (K : ι) :
    mesh.elemDiam K = Metric.diam (mesh.cell K : Set (Euc d)) :=
  mesh.toConvexMesh.elemDiam_def K
/-- `mesh.toConvexMesh.elemDiam K` equals `mesh.elemDiam K`. -/
@[simp] lemma toConvexMesh_elemDiam (mesh : RectMesh d Ω ι) (K : ι) :
    mesh.toConvexMesh.elemDiam K = mesh.elemDiam K := by rfl
/-- Explicit diagonal formula for `mesh.elemDiam K`. -/
lemma elemDiam_eq_sqrt (mesh : RectMesh d Ω ι) (K : ι) :
    mesh.elemDiam K = Real.sqrt (∑ j : Fin d, (mesh.b K j - mesh.a K j) ^ 2) := by
  rw [elemDiam_def]; exact diam_openBox_eq (mesh.lt K)
/-- Non-negativity $0 \le h_K$ of the element diameter. -/
lemma elemDiam_nonneg (mesh : RectMesh d Ω ι) (K : ι) : 0 ≤ mesh.elemDiam K :=
  mesh.toConvexMesh.elemDiam_nonneg K
/-- Strict positivity $0 < h_K$ of the element diameter in positive dimension $d > 0$. -/
lemma elemDiam_pos (mesh : RectMesh d Ω ι) (hd : 0 < d) (K : ι) : 0 < mesh.elemDiam K :=
  mesh.toConvexMesh.elemDiam_pos hd K
/-- Maximal coordinate side length is bounded by the Euclidean element diameter $h_K$. -/
lemma boxMeshSize_le_elemDiam (mesh : RectMesh d Ω ι) (K : ι) :
    FiniteElement.boxMeshSize (mesh.a K) (mesh.b K) ≤ mesh.elemDiam K := by
  rw [elemDiam_def]; exact boxMeshSize_le_diam_openBox (mesh.lt K)
/-- Global mesh diameter $h := \max_{K \in \mathcal{Z}_h} h_K$ (`0` if empty). -/
def maxDiam (mesh : RectMesh d Ω ι) : ℝ := mesh.toConvexMesh.maxDiam
/-- `mesh.toConvexMesh.maxDiam` equals `mesh.maxDiam`. -/
@[simp] lemma toConvexMesh_maxDiam (mesh : RectMesh d Ω ι) :
    mesh.toConvexMesh.maxDiam = mesh.maxDiam := by rfl
/-- Every element diameter satisfies $h_K \le h$. -/
lemma elemDiam_le_maxDiam (mesh : RectMesh d Ω ι) (K : ι) : mesh.elemDiam K ≤ mesh.maxDiam :=
  mesh.toConvexMesh.elemDiam_le_maxDiam K
/-- Non-negativity $0 \le h$ of the global mesh diameter. -/
lemma maxDiam_nonneg (mesh : RectMesh d Ω ι) : 0 ≤ mesh.maxDiam :=
  mesh.toConvexMesh.maxDiam_nonneg
/-- The mesh skeleton $\Omega \setminus \bigcup_{K \in \mathcal{Z}_h} K$ has measure zero. -/
theorem volume_diff_iUnion_cells_eq_zero (mesh : RectMesh d Ω ι) :
    volume ((Ω : Set (Euc d)) \ ⋃ K : ι, (mesh.cell K : Set (Euc d))) = 0 :=
  mesh.toConvexMesh.volume_diff_iUnion_cells_eq_zero
/-- Almost-everywhere set equality $\bigcup_{K \in \mathcal{Z}_h} K =^{\text{a.e.}} \Omega$. -/
theorem iUnion_cells_ae_eq (mesh : RectMesh d Ω ι) :
    (⋃ K : ι, (mesh.cell K : Set (Euc d))) =ᵐ[volume] (Ω : Set (Euc d)) :=
  mesh.toConvexMesh.iUnion_cells_ae_eq
/-- Any `domainMeasure Ω`-integrable Bochner integrand decomposes additively over the open cells of
a hyperrectangular mesh `mesh`. -/
theorem integral_eq_sum_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mesh : RectMesh d Ω ι) {f : Euc d → E} (hf : Integrable f (domainMeasure Ω)) :
    ∫ x, f x ∂(domainMeasure Ω) =
      ∑ K : ι, ∫ x in (mesh.cell K : Set (Euc d)), f x ∂volume :=
  mesh.toConvexMesh.integral_eq_sum_cells hf
end RectMesh

/-! ### 3. Uniform $N^d$ Cartesian meshes (`cartesianRectMesh` and `unitCubeRectMesh`) -/
/-- Lower corner of cell $\alpha \in \{0, \dots, N - 1\}^d$ in the uniform $N^d$ Cartesian grid. -/
def cartesianCellLower (A B : Fin d → ℝ) (N : ℕ) (α : Fin d → Fin N) (i : Fin d) : ℝ :=
  A i + (α i : ℝ) * (B i - A i) / (N : ℝ)
/-- Upper corner of cell $\alpha \in \{0, \dots, N - 1\}^d$ in the uniform $N^d$ Cartesian grid. -/
def cartesianCellUpper (A B : Fin d → ℝ) (N : ℕ) (α : Fin d → Fin N) (i : Fin d) : ℝ :=
  A i + ((α i : ℝ) + 1) * (B i - A i) / (N : ℝ)
/-- Uniform $N^d$ Cartesian mesh partition of `openBox A B` for any $N \ge 1$. -/
def cartesianRectMesh {A B : Fin d → ℝ} (hAB : ∀ i : Fin d, A i < B i) (N : ℕ) (hN : 0 < N) :
    RectMesh d (FiniteElement.openBox A B) (Fin d → Fin N) where
  a := cartesianCellLower A B N
  b := cartesianCellUpper A B N
  lt := fun α i => by
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdiff : cartesianCellUpper A B N α i - cartesianCellLower A B N α i =
        (B i - A i) / (N : ℝ) := by dsimp only [cartesianCellLower, cartesianCellUpper]; ring
    linarith [div_pos (sub_pos.mpr (hAB i)) hN']
  cell_sub := fun α x hx => by
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx ⊢; intro i
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hBA : 0 < B i - A i := sub_pos.mpr (hAB i)
    have hα1 : (α i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (α i).2
    have hlow : A i ≤ cartesianCellLower A B N α i :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hBA.le) hN'.le)
    have hhigh : cartesianCellUpper A B N α i ≤ B i := by
      dsimp only [cartesianCellUpper]
      have hle : ((α i : ℝ) + 1) * (B i - A i) / (N : ℝ) ≤ B i - A i := by
        rw [div_le_iff₀ hN']; nlinarith
      linarith
    exact ⟨lt_of_le_of_lt hlow (hx i).1, lt_of_lt_of_le (hx i).2 hhigh⟩
  pairwise_disjoint := fun α β hne => by
    refine Set.disjoint_left.mpr fun x hxα hxβ => ?_
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hxα hxβ
    have hex : ∃ i : Fin d, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hBA : 0 < B i - A i := sub_pos.mpr (hAB i)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have h1 : (α i : ℝ) + 1 ≤ (β i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : cartesianCellUpper A B N α i ≤ cartesianCellLower A B N β i :=
        add_le_add_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 hBA.le) hN'.le) _
      linarith [(hxα i).2, (hxβ i).1]
    · have h1 : (β i : ℝ) + 1 ≤ (α i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hle : cartesianCellUpper A B N β i ≤ cartesianCellLower A B N α i :=
        add_le_add_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 hBA.le) hN'.le) _
      linarith [(hxβ i).2, (hxα i).1]
  closure_eq := by
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlt_cell : ∀ α : Fin d → Fin N, ∀ i : Fin d,
        cartesianCellLower A B N α i < cartesianCellUpper A B N α i := fun α i => by
      have hdiff : cartesianCellUpper A B N α i - cartesianCellLower A B N α i =
          (B i - A i) / (N : ℝ) := by dsimp only [cartesianCellLower, cartesianCellUpper]; ring
      linarith [div_pos (sub_pos.mpr (hAB i)) hN']
    rw [closure_openBox_eq hAB]
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun α x hx => ?_)
    · let α : Fin d → Fin N := fun i =>
        ⟨min ⌊(x i - A i) / (B i - A i) * (N : ℝ)⌋₊ (N - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
      refine mem_iUnion.mpr ⟨α, ?_⟩; rw [closure_openBox_eq (hlt_cell α)]; intro i
      have hBA : 0 < B i - A i := sub_pos.mpr (hAB i); have hxi := hx i
      set t : ℝ := (x i - A i) / (B i - A i) * (N : ℝ)
      have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (sub_nonneg.mpr hxi.1) hBA.le) hN'.le
      have htN : t ≤ (N : ℝ) := by
        have hdiv : (x i - A i) / (B i - A i) ≤ 1 := (div_le_one hBA).mpr (by linarith [hxi.2])
        nlinarith
      have hxt : x i = A i + t * (B i - A i) / (N : ℝ) := by
        dsimp only [t]; field_simp [hBA.ne', hN'.ne']; ring
      dsimp only [cartesianCellLower, cartesianCellUpper, α]
      by_cases hle : ⌊t⌋₊ ≤ N - 1
      · rw [Nat.min_eq_left hle, hxt]
        exact ⟨add_le_add_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.floor_le ht0) hBA.le) hN'.le) _,
          add_le_add_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le hBA.le) hN'.le) _⟩
      · have hgt : N - 1 < ⌊t⌋₊ := not_le.mp hle
        rw [Nat.min_eq_right hgt.le, hxt]
        have hN_le_t : (N : ℝ) ≤ t := le_trans (by exact_mod_cast (show N ≤ ⌊t⌋₊ by omega))
          (Nat.floor_le ht0)
        have ht_eq : t = (N : ℝ) := le_antisymm htN hN_le_t
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          simpa using (Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hN))
        rw [ht_eq, hcast]
        exact ⟨add_le_add_right (div_le_div_of_nonneg_right (by nlinarith) hN'.le) _,
          by ring_nf; exact le_rfl⟩
    · rw [closure_openBox_eq (hlt_cell α)] at hx; intro i
      have hBA : 0 < B i - A i := sub_pos.mpr (hAB i)
      have hα1 : (α i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (α i).2
      have hlow : A i ≤ cartesianCellLower A B N α i :=
        le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hBA.le) hN'.le)
      have hhigh : cartesianCellUpper A B N α i ≤ B i := by
        dsimp only [cartesianCellUpper]
        have hle : ((α i : ℝ) + 1) * (B i - A i) / (N : ℝ) ≤ B i - A i := by
          rw [div_le_iff₀ hN']; nlinarith
        linarith
      exact ⟨le_trans hlow (hx i).1, le_trans (hx i).2 hhigh⟩
/-- Equality identifying `unitCube3D` with `FiniteElement.openBox 0 1`. -/
lemma unitCube3D_eq_openBox :
    unitCube3D = FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) := by
  ext x; simp
/-- Uniform $N^3$ Cartesian mesh partition of the benchmark unit cube $\Omega = (0, 1)^3$. -/
def unitCubeRectMesh (N : ℕ) (hN : 0 < N) : RectMesh 3 unitCube3D (Fin 3 → Fin N) where
  a := cartesianCellLower 0 1 N
  b := cartesianCellUpper 0 1 N
  lt := (cartesianRectMesh (fun _ : Fin 3 => zero_lt_one) N hN).lt
  cell_sub := fun α => by
    rw [unitCube3D_eq_openBox]
    exact (cartesianRectMesh (fun _ : Fin 3 => zero_lt_one) N hN).cell_sub α
  pairwise_disjoint := (cartesianRectMesh (fun _ : Fin 3 => zero_lt_one) N hN).pairwise_disjoint
  closure_eq := by
    rw [unitCube3D_eq_openBox]
    exact (cartesianRectMesh (fun _ : Fin 3 => zero_lt_one) N hN).closure_eq
/-- Every cell of `unitCubeRectMesh N hN` has Euclidean diameter $\sqrt{3} / N$. -/
lemma elemDiam_unitCubeRectMesh (N : ℕ) (hN : 0 < N) (α : Fin 3 → Fin N) :
    (unitCubeRectMesh N hN).elemDiam α = Real.sqrt 3 / (N : ℝ) := by
  rw [(unitCubeRectMesh N hN).elemDiam_eq_sqrt α]
  have hdiff : ∀ j : Fin 3,
      ((unitCubeRectMesh N hN).b α j - (unitCubeRectMesh N hN).a α j) ^ 2 = 1 / (N : ℝ) ^ 2 := by
    intro j
    have h1 : (unitCubeRectMesh N hN).b α j - (unitCubeRectMesh N hN).a α j = 1 / (N : ℝ) := by
      dsimp only [unitCubeRectMesh, cartesianCellLower, cartesianCellUpper, Pi.zero_apply,
        Pi.one_apply]
      ring
    rw [h1, div_pow, one_pow]
  simp only [hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [mul_one_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (Nat.cast_nonneg N)]
/-- On the single-cell mesh `unitCubeRectMesh 1`, the unique cell equals `unitCube3D`. -/
lemma cell_unitCubeRectMesh_one (α : Fin 3 → Fin 1) :
    (unitCubeRectMesh 1 zero_lt_one).cell α = unitCube3D := by
  ext x; change x ∈ FiniteElement.openBox _ _ ↔ x ∈ unitCube3D
  rw [FiniteElement.mem_openBox_iff, mem_unitCube3D_iff]
  refine forall_congr' fun j => ?_
  simp [unitCubeRectMesh, cartesianCellLower, cartesianCellUpper, Set.mem_Ioo]

/-! ### 4. Simplicial 2D partitions on the unit square $(0, 1)^2$ -/
/-- The open unit square $(0, 1)^2 \subset \mathbb{R}^2$ as an `Opens (Euc 2)`. -/
abbrev unitSquareOpen2D : Opens (Euc 2) :=
  FiniteElement.openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
/-- Carrier set identification of `unitSquareOpen2D` with
`FiniteElement.TaylorHood.unitSquareOpen`. -/
lemma coe_unitSquareOpen2D :
    (unitSquareOpen2D : Set (Euc 2)) = FiniteElement.TaylorHood.unitSquareOpen := by
  ext x
  rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff,
    FiniteElement.TaylorHood.mem_unitSquareOpen_iff, Fin.forall_fin_two]
  simp [Set.mem_Ioo]
/-- Uniform $N \times N$ structured diagonal-split simplicial partition of $(0, 1)^2$ into $2N^2$
open triangles as a `ConvexMesh`. -/
def uniformTriConvexMesh (N : ℕ) (hN : 0 < N) :
    ConvexMesh 2 unitSquareOpen2D (Fin N × Fin N × Bool) where
  cell idx :=
    ⟨interior (FiniteElement.TaylorHood.meshTriOfIdx N hN idx).closedInterior, isOpen_interior⟩
  convex idx := by
    have hc : Convex ℝ (FiniteElement.TaylorHood.meshTriOfIdx N hN idx).closedInterior := by
      rw [← (FiniteElement.TaylorHood.meshTriOfIdx N hN idx).convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    exact hc.interior
  isBounded idx :=
    FiniteElement.isBounded_interior_closedInterior (FiniteElement.TaylorHood.meshTriOfIdx N hN idx)
  nonempty idx :=
    FiniteElement.nonempty_interior_closedInterior (FiniteElement.TaylorHood.meshTriOfIdx N hN idx)
  cell_sub idx x hx := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    change x ∈ interior (FiniteElement.TaylorHood.meshTriOfIdx N hN idx).closedInterior at hx
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff, Fin.forall_fin_two]
    have hbounds : ∀ (i j : Fin N), (i : ℝ) / N < x 0 → x 0 < ((i : ℝ) + 1) / N →
        (j : ℝ) / N < x 1 → x 1 < ((j : ℝ) + 1) / N →
        ((0 : Fin 2 → ℝ) 0 < x 0 ∧ x 0 < (1 : Fin 2 → ℝ) 0) ∧
          ((0 : Fin 2 → ℝ) 1 < x 1 ∧ x 1 < (1 : Fin 2 → ℝ) 1) := by
      intro i j hx0l hx0u hx1l hx1u
      have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
      have hi1 : ((i : ℝ) + 1) / N ≤ 1 :=
        (div_le_one hNpos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2)
      have hj1 : ((j : ℝ) + 1) / N ≤ 1 :=
        (div_le_one hNpos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2)
      simp only [Pi.zero_apply, Pi.one_apply]
      exact ⟨⟨lt_of_le_of_lt hi0 hx0l, lt_of_lt_of_le hx0u hi1⟩,
        ⟨lt_of_le_of_lt hj0 hx1l, lt_of_lt_of_le hx1u hj1⟩⟩
    rcases idx with ⟨i, j, b⟩
    cases b
    · have htri : FiniteElement.TaylorHood.meshTriOfIdx N hN (i, j, false) =
          FiniteElement.TaylorHood.lowerTri N hN i j := rfl
      rw [htri] at hx
      obtain ⟨hx0l, hx0u, hx1l, hx1u, _⟩ :=
        (FiniteElement.TaylorHood.mem_interior_lowerTri_closedInterior_iff hN i j x).mp hx
      exact hbounds i j hx0l hx0u hx1l hx1u
    · have htri : FiniteElement.TaylorHood.meshTriOfIdx N hN (i, j, true) =
          FiniteElement.TaylorHood.upperTri N hN i j := rfl
      rw [htri] at hx
      obtain ⟨hx0l, hx0u, hx1l, hx1u, _⟩ :=
        (FiniteElement.TaylorHood.mem_interior_upperTri_closedInterior_iff hN i j x).mp hx
      exact hbounds i j hx0l hx0u hx1l hx1u
  pairwise_disjoint idx₁ idx₂ hne := by
    have htri_ne : FiniteElement.TaylorHood.meshTriOfIdx N hN idx₁ ≠
        FiniteElement.TaylorHood.meshTriOfIdx N hN idx₂ :=
      fun h => hne (FiniteElement.TaylorHood.meshTriOfIdx_injective N hN h)
    have hmem₁ : FiniteElement.TaylorHood.meshTriOfIdx N hN idx₁ ∈
        FiniteElement.TaylorHood.uniformTriMesh N hN := by
      classical
      exact Finset.mem_image.mpr ⟨idx₁, Finset.mem_univ _, rfl⟩
    have hmem₂ : FiniteElement.TaylorHood.meshTriOfIdx N hN idx₂ ∈
        FiniteElement.TaylorHood.uniformTriMesh N hN := by
      classical
      exact Finset.mem_image.mpr ⟨idx₂, Finset.mem_univ _, rfl⟩
    exact (FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN).2.1 _ hmem₁
      _ hmem₂ htri_ne
  closure_eq := by
    rw [coe_unitSquareOpen2D,
      ← (FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN).1]
    ext x
    simp only [mem_iUnion, exists_prop, Opens.coe_mk]
    constructor
    · rintro ⟨T, hT, hxT⟩
      classical
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hT
      refine ⟨idx, ?_⟩
      rwa [FiniteElement.closure_interior_closedInterior]
    · rintro ⟨idx, hx⟩
      rw [FiniteElement.closure_interior_closedInterior] at hx
      refine ⟨FiniteElement.TaylorHood.meshTriOfIdx N hN idx, ?_, hx⟩
      classical
      exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
/-- Every triangle of `uniformTriConvexMesh N hN` has Euclidean diameter $\sqrt{2} / N$. -/
lemma elemDiam_uniformTriConvexMesh (N : ℕ) (hN : 0 < N) (idx : Fin N × Fin N × Bool) :
    (uniformTriConvexMesh N hN).elemDiam idx = Real.sqrt 2 / (N : ℝ) := by
  rw [ConvexMesh.elemDiam_def]
  change Metric.diam (interior (FiniteElement.TaylorHood.meshTriOfIdx N hN idx).closedInterior) = _
  rw [← Metric.diam_closure, FiniteElement.closure_interior_closedInterior]
  rcases idx with ⟨i, j, b⟩
  cases b
  · have htri : FiniteElement.TaylorHood.meshTriOfIdx N hN (i, j, false) =
        FiniteElement.TaylorHood.lowerTri N hN i j := rfl
    rw [htri]
    exact FiniteElement.TaylorHood.diam_lowerTri_closedInterior N hN i j
  · have htri : FiniteElement.TaylorHood.meshTriOfIdx N hN (i, j, true) =
        FiniteElement.TaylorHood.upperTri N hN i j := rfl
    rw [htri]
    exact FiniteElement.TaylorHood.diam_upperTri_closedInterior N hN i j
private def fin2ToUnitIdx (k : Fin 2) : Fin 1 × Fin 1 × Bool := (0, 0, decide (k = 1))
private lemma fin2ToUnitIdx_injective : Function.Injective fin2ToUnitIdx := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [fin2ToUnitIdx] at h ⊢
private lemma fin2ToUnitIdx_surjective : Function.Surjective fin2ToUnitIdx := by
  rintro ⟨i, j, b⟩; fin_cases i; fin_cases j
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
/-- Canonical two-triangle simplicial partition of the unit square $(0, 1)^2$ (`0 ↦ lowerTri`,
`1 ↦ upperTri`). -/
def unitSquareSimplexMesh : ConvexMesh 2 unitSquareOpen2D (Fin 2) where
  cell k := (uniformTriConvexMesh 1 zero_lt_one).cell (fin2ToUnitIdx k)
  convex k := (uniformTriConvexMesh 1 zero_lt_one).convex (fin2ToUnitIdx k)
  isBounded k := (uniformTriConvexMesh 1 zero_lt_one).isBounded (fin2ToUnitIdx k)
  nonempty k := (uniformTriConvexMesh 1 zero_lt_one).nonempty (fin2ToUnitIdx k)
  cell_sub k := (uniformTriConvexMesh 1 zero_lt_one).cell_sub (fin2ToUnitIdx k)
  pairwise_disjoint _ _ hne :=
    (uniformTriConvexMesh 1 zero_lt_one).pairwise_disjoint (fin2ToUnitIdx_injective.ne hne)
  closure_eq := by
    rw [(uniformTriConvexMesh 1 zero_lt_one).closure_eq]
    exact (fin2ToUnitIdx_surjective.iUnion_comp fun idx =>
      closure ((uniformTriConvexMesh 1 zero_lt_one).cell idx : Set (Euc 2))).symm
/-- Both triangles of `unitSquareSimplexMesh` have Euclidean diameter $\sqrt{2}$. -/
lemma elemDiam_unitSquareSimplexMesh (k : Fin 2) :
    unitSquareSimplexMesh.elemDiam k = Real.sqrt 2 := by
  rw [ConvexMesh.elemDiam_def]
  change Metric.diam ((uniformTriConvexMesh 1 zero_lt_one).cell (fin2ToUnitIdx k) : Set (Euc 2)) =
    Real.sqrt 2
  rw [← ConvexMesh.elemDiam_def, elemDiam_uniformTriConvexMesh]; simp
end Papers.arxiv_2102_04746
