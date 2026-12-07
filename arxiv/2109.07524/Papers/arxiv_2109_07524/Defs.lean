module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Planar Many-to-Many Point Matching (`arXiv:2109.07524`)

Defines planar minimum-cost many-to-many point matching (`Point2D := EuclideanSpace ℝ (Fin 2)`),
both directly on finite planar point sets `S, T : Finset Point2D` and on indexed planar point
families `s : Fin nS → Point2D`, `t : Fin nT → Point2D`, together with nearest-neighbor maps,
the bipartite perfect matching reduction graph `I = (G, c)` of Lemma 1 (`lem:equiv-many-perfect`,
`main.tex:470-491`), and the 1-feasibility / 1-optimality notions of Gabow and Tarjan
(`main.tex:619-638`).

## Main definitions

* `Point2D`: points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `IsManyToManyMatching`, `m2mCost`, `IsMinCostManyToManyMatching`, `m2mOptCost`: planar
  many-to-many matching on `Finset Point2D`.
* `IsManyToManyIdx`, `m2mIdxCost`, `IsMinCostManyToManyIdx`, `m2mIdxOptCost`: indexed planar
  many-to-many matching on `Fin nS × Fin nT`.
* `nearestNeighbor`, `nnDist`, `nearestIdx`, `nnIdxDist`: nearest neighbors and distances.
* `LeftV`, `RightV`, `reductionGraph`, `reductionCost`, `reductionOptCost`: the bipartite
  reduction instance `I = (R₀ ∪ R₁, B₀ ∪ B₁, E₀ ∪ E₁ ∪ E₂ ∪ E₃)` of Lemma 1, reusing
  `Cslib.Algorithms.Lean.MaxFlow.{IsMatching, IsPerfectMatching, matchingCost,
  IsFeasiblePotential, IsMinCostPerfectMatching}`.
* `IsOneFeasible`, `IsOneOptimal`, `IsEligible`: 1-feasible, 1-optimal, and eligible edges.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

section ManyToManyFinset

/-- A set `M` of pairs in `S × T` is a many-to-many matching between `S` and `T` if every point
of `S` appears as a first coordinate and every point of `T` appears as a second coordinate
(`main.tex:452`). -/
def IsManyToManyMatching (S T : Finset Point2D) (M : Finset (Point2D × Point2D)) : Prop :=
  M ⊆ S ×ˢ T ∧ (∀ u ∈ S, ∃ v ∈ T, (u, v) ∈ M) ∧ (∀ v ∈ T, ∃ u ∈ S, (u, v) ∈ M)

/-- The Euclidean cost of a set of pairs of planar points (`main.tex:452`). -/
noncomputable def m2mCost (M : Finset (Point2D × Point2D)) : ℝ :=
  ∑ e ∈ M, dist e.1 e.2

/-- A many-to-many matching `M` between `S` and `T` has minimum cost (`main.tex:452`). -/
def IsMinCostManyToManyMatching (S T : Finset Point2D) (M : Finset (Point2D × Point2D)) : Prop :=
  IsManyToManyMatching S T M ∧ ∀ M', IsManyToManyMatching S T M' → m2mCost M ≤ m2mCost M'

theorem isManyToManyMatching_iff {S T : Finset Point2D} {M : Finset (Point2D × Point2D)} :
    IsManyToManyMatching S T M ↔
      M ⊆ S ×ˢ T ∧ (∀ u ∈ S, ∃ v ∈ T, (u, v) ∈ M) ∧ (∀ v ∈ T, ∃ u ∈ S, (u, v) ∈ M) :=
  by rfl

theorem isMinCostManyToManyMatching_iff {S T : Finset Point2D}
    {M : Finset (Point2D × Point2D)} :
    IsMinCostManyToManyMatching S T M ↔
      IsManyToManyMatching S T M ∧ ∀ M', IsManyToManyMatching S T M' → m2mCost M ≤ m2mCost M' :=
  by rfl

/-- Total Euclidean cost of a finite set of pairs as a sum of `dist`. -/
theorem m2mCost_eq_sum (M : Finset (Point2D × Point2D)) :
    m2mCost M = ∑ e ∈ M, dist e.1 e.2 := by
  rfl

/-- Every pair cost is nonnegative, so `m2mCost M ≥ 0`. -/
theorem m2mCost_nonneg (M : Finset (Point2D × Point2D)) : 0 ≤ m2mCost M :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

/-- `m2mCost` is monotone under set inclusion. -/
@[gcongr]
theorem m2mCost_mono {M₁ M₂ : Finset (Point2D × Point2D)} (h : M₁ ⊆ M₂) :
    m2mCost M₁ ≤ m2mCost M₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => dist_nonneg

/-- `m2mCost` is subadditive under union. -/
theorem m2mCost_union_le [DecidableEq Point2D] (M₁ M₂ : Finset (Point2D × Point2D)) :
    m2mCost (M₁ ∪ M₂) ≤ m2mCost M₁ + m2mCost M₂ := by
  have hdisj : M₁ ∪ M₂ = M₁ ∪ (M₂ \ M₁) := (Finset.union_sdiff_self_eq_union).symm
  rw [m2mCost, hdisj, Finset.sum_union Finset.disjoint_sdiff]
  have hsub : ∑ e ∈ M₂ \ M₁, dist e.1 e.2 ≤ ∑ e ∈ M₂, dist e.1 e.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => dist_nonneg
  linarith [m2mCost_eq_sum M₁, m2mCost_eq_sum M₂]

/-- The full product `S ×ˢ T` is a many-to-many matching whenever `S` and `T` are nonempty. -/
theorem isManyToManyMatching_product {S T : Finset Point2D} (hS : S.Nonempty) (hT : T.Nonempty) :
    IsManyToManyMatching S T (S ×ˢ T) := by
  refine ⟨Finset.Subset.refl _, fun u hu => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := hT
    exact ⟨v, hv, Finset.mem_product.mpr ⟨hu, hv⟩⟩
  · obtain ⟨u, hu⟩ := hS
    exact ⟨u, hu, Finset.mem_product.mpr ⟨hu, hv⟩⟩

/-- Every nonempty pair `(S, T)` admits a minimum-cost many-to-many matching. -/
theorem exists_isMinCostManyToManyMatching {S T : Finset Point2D}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ M, IsMinCostManyToManyMatching S T M := by
  classical
  let valid : Finset (Finset (Point2D × Point2D)) :=
    (S ×ˢ T).powerset.filter (IsManyToManyMatching S T)
  have hne : valid.Nonempty := ⟨S ×ˢ T, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), isManyToManyMatching_product hS hT⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := valid.exists_min_image m2mCost hne
  refine ⟨M, (Finset.mem_filter.mp hMmem).2, fun M' hM' => hMmin M' ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'.1, hM'⟩

/-- The optimal cost of a many-to-many matching between nonempty finite planar point sets `S`
and `T`. -/
noncomputable def m2mOptCost (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) : ℝ :=
  m2mCost (exists_isMinCostManyToManyMatching hS hT).choose

/-- There exists a many-to-many matching attaining `m2mOptCost S T hS hT`. -/
theorem exists_m2m_eq_optCost (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ M, IsManyToManyMatching S T M ∧ m2mCost M = m2mOptCost S T hS hT :=
  ⟨(exists_isMinCostManyToManyMatching hS hT).choose,
    (exists_isMinCostManyToManyMatching hS hT).choose_spec.1, rfl⟩

/-- Every many-to-many matching has cost at least `m2mOptCost`. -/
theorem m2mOptCost_le {S T : Finset Point2D} (hS : S.Nonempty) (hT : T.Nonempty)
    {M : Finset (Point2D × Point2D)} (hM : IsManyToManyMatching S T M) :
    m2mOptCost S T hS hT ≤ m2mCost M :=
  (exists_isMinCostManyToManyMatching hS hT).choose_spec.2 M hM

/-- A minimum-cost many-to-many matching has cost equal to `m2mOptCost`. -/
theorem IsMinCostManyToManyMatching.cost_eq_optCost {S T : Finset Point2D}
    (hS : S.Nonempty) (hT : T.Nonempty) {M : Finset (Point2D × Point2D)}
    (hM : IsMinCostManyToManyMatching S T M) :
    m2mCost M = m2mOptCost S T hS hT := by
  obtain ⟨M₀, hM₀, hcost⟩ := exists_m2m_eq_optCost S T hS hT
  exact le_antisymm (hcost ▸ hM.2 M₀ hM₀) (m2mOptCost_le hS hT hM.1)

/-- `m2mOptCost` is always nonnegative. -/
theorem m2mOptCost_nonneg (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) :
    0 ≤ m2mOptCost S T hS hT :=
  m2mCost_nonneg _

end ManyToManyFinset

section NearestNeighbor

/-- A nearest neighbor of `p` in a nonempty finite point set `A ⊆ ℝ²`. -/
noncomputable def nearestNeighbor (A : Finset Point2D) (hA : A.Nonempty) (p : Point2D) : Point2D :=
  (A.exists_min_image (fun q => dist p q) hA).choose

/-- The distance from `p` to its nearest neighbor in `A`. -/
noncomputable def nnDist (A : Finset Point2D) (hA : A.Nonempty) (p : Point2D) : ℝ :=
  dist p (nearestNeighbor A hA p)

/-- The chosen nearest neighbor of `p` in `A` belongs to `A`. -/
theorem nearestNeighbor_mem (A : Finset Point2D) (hA : A.Nonempty) (p : Point2D) :
    nearestNeighbor A hA p ∈ A :=
  (A.exists_min_image (fun q => dist p q) hA).choose_spec.1

/-- `nnDist A hA p` equals the distance from `p` to `nearestNeighbor A hA p`. -/
theorem nnDist_eq_dist (A : Finset Point2D) (hA : A.Nonempty) (p : Point2D) :
    nnDist A hA p = dist p (nearestNeighbor A hA p) := by
  rfl

/-- The nearest-neighbor distance is at most the distance to any point in `A`. -/
theorem nnDist_le_dist {A : Finset Point2D} (hA : A.Nonempty) (p : Point2D)
    {q : Point2D} (hq : q ∈ A) :
    nnDist A hA p ≤ dist p q :=
  (A.exists_min_image (fun q => dist p q) hA).choose_spec.2 q hq

/-- Nearest-neighbor distance is nonnegative. -/
theorem nnDist_nonneg (A : Finset Point2D) (hA : A.Nonempty) (p : Point2D) :
    0 ≤ nnDist A hA p :=
  dist_nonneg

/-- A nearest-neighbor index of `p` among an indexed family `pts : Fin m → Point2D` (`0 < m`). -/
noncomputable def nearestIdx {m : ℕ} (hm : 0 < m) (pts : Fin m → Point2D) (p : Point2D) : Fin m :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (Finset.univ.exists_min_image (fun j => dist p (pts j)) Finset.univ_nonempty).choose

/-- The distance from `p` to its nearest neighbor in `pts : Fin m → Point2D`. -/
noncomputable def nnIdxDist {m : ℕ} (hm : 0 < m) (pts : Fin m → Point2D) (p : Point2D) : ℝ :=
  dist p (pts (nearestIdx hm pts p))

theorem nnIdxDist_eq_dist {m : ℕ} (hm : 0 < m) (pts : Fin m → Point2D) (p : Point2D) :
    nnIdxDist hm pts p = dist p (pts (nearestIdx hm pts p)) := by
  rfl

theorem nnIdxDist_le_dist {m : ℕ} (hm : 0 < m) (pts : Fin m → Point2D) (p : Point2D)
    (j : Fin m) :
    nnIdxDist hm pts p ≤ dist p (pts j) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (Finset.univ.exists_min_image (fun j => dist p (pts j))
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

theorem nnIdxDist_nonneg {m : ℕ} (hm : 0 < m) (pts : Fin m → Point2D) (p : Point2D) :
    0 ≤ nnIdxDist hm pts p :=
  dist_nonneg

end NearestNeighbor

section IndexedManyToMany

/-- An indexed many-to-many matching `M ⊆ Fin nS × Fin nT` covers every left index `u : Fin nS`
and every right index `v : Fin nT`. -/
def IsManyToManyIdx {nS nT : ℕ} (M : Finset (Fin nS × Fin nT)) : Prop :=
  (∀ u : Fin nS, ∃ v : Fin nT, (u, v) ∈ M) ∧ (∀ v : Fin nT, ∃ u : Fin nS, (u, v) ∈ M)

/-- Total Euclidean cost of an indexed many-to-many matching for point families `(s, t)`. -/
noncomputable def m2mIdxCost {nS nT : ℕ} (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (M : Finset (Fin nS × Fin nT)) : ℝ :=
  ∑ e ∈ M, dist (s e.1) (t e.2)

/-- Minimum-cost indexed many-to-many matching. -/
def IsMinCostManyToManyIdx {nS nT : ℕ} (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (M : Finset (Fin nS × Fin nT)) : Prop :=
  IsManyToManyIdx M ∧ ∀ M', IsManyToManyIdx M' → m2mIdxCost s t M ≤ m2mIdxCost s t M'

theorem isManyToManyIdx_iff {nS nT : ℕ} {M : Finset (Fin nS × Fin nT)} :
    IsManyToManyIdx M ↔
      (∀ u : Fin nS, ∃ v : Fin nT, (u, v) ∈ M) ∧ (∀ v : Fin nT, ∃ u : Fin nS, (u, v) ∈ M) :=
  by rfl

theorem isMinCostManyToManyIdx_iff {nS nT : ℕ} {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {M : Finset (Fin nS × Fin nT)} :
    IsMinCostManyToManyIdx s t M ↔
      IsManyToManyIdx M ∧ ∀ M', IsManyToManyIdx M' → m2mIdxCost s t M ≤ m2mIdxCost s t M' :=
  by rfl

theorem m2mIdxCost_eq_sum {nS nT : ℕ} (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (M : Finset (Fin nS × Fin nT)) :
    m2mIdxCost s t M = ∑ e ∈ M, dist (s e.1) (t e.2) := by
  rfl

theorem m2mIdxCost_nonneg {nS nT : ℕ} (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (M : Finset (Fin nS × Fin nT)) : 0 ≤ m2mIdxCost s t M :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

@[gcongr]
theorem m2mIdxCost_mono {nS nT : ℕ} (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M₁ M₂ : Finset (Fin nS × Fin nT)} (h : M₁ ⊆ M₂) :
    m2mIdxCost s t M₁ ≤ m2mIdxCost s t M₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => dist_nonneg

theorem isManyToManyIdx_univ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT) :
    IsManyToManyIdx (Finset.univ : Finset (Fin nS × Fin nT)) :=
  ⟨fun _ => ⟨⟨0, hnT⟩, Finset.mem_univ _⟩, fun _ => ⟨⟨0, hnS⟩, Finset.mem_univ _⟩⟩

theorem exists_isMinCostManyToManyIdx {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    ∃ M, IsMinCostManyToManyIdx s t M := by
  classical
  let valid : Finset (Finset (Fin nS × Fin nT)) :=
    Finset.univ.powerset.filter IsManyToManyIdx
  have hne : valid.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), isManyToManyIdx_univ hnS hnT⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := valid.exists_min_image (m2mIdxCost s t) hne
  exact ⟨M, (Finset.mem_filter.mp hMmem).2, fun M' hM' =>
    hMmin M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hM'⟩)⟩

/-- Optimal cost of an indexed many-to-many matching on `(s, t)`. -/
noncomputable def m2mIdxOptCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : ℝ :=
  m2mIdxCost s t (exists_isMinCostManyToManyIdx hnS hnT s t).choose

theorem exists_m2mIdx_eq_optCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    ∃ M, IsManyToManyIdx M ∧ m2mIdxCost s t M = m2mIdxOptCost hnS hnT s t :=
  ⟨(exists_isMinCostManyToManyIdx hnS hnT s t).choose,
    (exists_isMinCostManyToManyIdx hnS hnT s t).choose_spec.1, rfl⟩

theorem m2mIdxOptCost_le {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M : Finset (Fin nS × Fin nT)} (hM : IsManyToManyIdx M) :
    m2mIdxOptCost hnS hnT s t ≤ m2mIdxCost s t M :=
  (exists_isMinCostManyToManyIdx hnS hnT s t).choose_spec.2 M hM

theorem m2mIdxOptCost_nonneg {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    0 ≤ m2mIdxOptCost hnS hnT s t :=
  m2mIdxCost_nonneg s t _

/-- Canonical indexing of a finite planar point set `S` by `Fin S.card`. -/
noncomputable def finsetPoints (S : Finset Point2D) : Fin S.card → Point2D :=
  fun i => (S.equivFin.symm i).1

theorem finsetPoints_injective (S : Finset Point2D) : Function.Injective (finsetPoints S) := by
  intro i j hij
  exact S.equivFin.symm.injective (Subtype.ext hij)

theorem finsetPoints_mem (S : Finset Point2D) (i : Fin S.card) : finsetPoints S i ∈ S :=
  (S.equivFin.symm i).2

/-- Push an indexed many-to-many matching on `Fin S.card × Fin T.card` forward to
`Finset (Point2D × Point2D)`. -/
noncomputable def idxToFinsetMatching (S T : Finset Point2D)
    (M : Finset (Fin S.card × Fin T.card)) : Finset (Point2D × Point2D) := by
  classical
  exact M.image fun e => (finsetPoints S e.1, finsetPoints T e.2)

/-- Pull a finite-set many-to-many matching on `S × T` back to `Fin S.card × Fin T.card`. -/
noncomputable def finsetToIdxMatching (S T : Finset Point2D)
    (M : Finset (Point2D × Point2D)) : Finset (Fin S.card × Fin T.card) := by
  classical
  exact Finset.univ.filter fun e => (finsetPoints S e.1, finsetPoints T e.2) ∈ M

theorem m2mCost_idxToFinsetMatching (S T : Finset Point2D)
    (M : Finset (Fin S.card × Fin T.card)) :
    m2mCost (idxToFinsetMatching S T M) = m2mIdxCost (finsetPoints S) (finsetPoints T) M := by
  classical
  rw [m2mCost, idxToFinsetMatching, Finset.sum_image, m2mIdxCost]
  intro e₁ _ e₂ _ h
  have h1 : e₁.1 = e₂.1 := finsetPoints_injective S (Prod.mk.inj h).1
  have h2 : e₁.2 = e₂.2 := finsetPoints_injective T (Prod.mk.inj h).2
  exact Prod.ext h1 h2

theorem isManyToManyMatching_idxToFinsetMatching {S T : Finset Point2D}
    {M : Finset (Fin S.card × Fin T.card)} (hM : IsManyToManyIdx M) :
    IsManyToManyMatching S T (idxToFinsetMatching S T M) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [idxToFinsetMatching, Finset.mem_image] at he
    obtain ⟨⟨i, j⟩, _, rfl⟩ := he
    exact Finset.mem_product.mpr ⟨finsetPoints_mem S i, finsetPoints_mem T j⟩
  · intro u hu
    let i : Fin S.card := S.equivFin ⟨u, hu⟩
    obtain ⟨j, hij⟩ := hM.1 i
    refine ⟨finsetPoints T j, finsetPoints_mem T j, ?_⟩
    have hfi : finsetPoints S i = u := by
      simp [finsetPoints, i]
    rw [← hfi]
    exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
  · intro v hv
    let j : Fin T.card := T.equivFin ⟨v, hv⟩
    obtain ⟨i, hij⟩ := hM.2 j
    refine ⟨finsetPoints S i, finsetPoints_mem S i, ?_⟩
    have hfj : finsetPoints T j = v := by
      simp [finsetPoints, j]
    rw [← hfj]
    exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩

theorem isManyToManyIdx_finsetToIdxMatching {S T : Finset Point2D}
    {M : Finset (Point2D × Point2D)} (hM : IsManyToManyMatching S T M) :
    IsManyToManyIdx (finsetToIdxMatching S T M) := by
  classical
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, huv⟩ := hM.2.1 (finsetPoints S i) (finsetPoints_mem S i)
    let j : Fin T.card := T.equivFin ⟨v, hv⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [finsetPoints, j] using huv
  · obtain ⟨u, hu, huv⟩ := hM.2.2 (finsetPoints T j) (finsetPoints_mem T j)
    let i : Fin S.card := S.equivFin ⟨u, hu⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [finsetPoints, i] using huv

theorem idxToFinset_finsetToIdx {S T : Finset Point2D}
    {M : Finset (Point2D × Point2D)} (hsub : M ⊆ S ×ˢ T) :
    idxToFinsetMatching S T (finsetToIdxMatching S T M) = M := by
  classical
  ext ⟨u, v⟩
  simp only [idxToFinsetMatching, finsetToIdxMatching, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, hij, h⟩
    cases h
    exact hij
  · intro huv
    have hmem := Finset.mem_product.mp (hsub huv)
    refine ⟨(S.equivFin ⟨u, hmem.1⟩, T.equivFin ⟨v, hmem.2⟩), ?_, ?_⟩ <;>
      simp [finsetPoints, huv]

theorem m2mIdxCost_finsetToIdxMatching {S T : Finset Point2D}
    {M : Finset (Point2D × Point2D)} (hsub : M ⊆ S ×ˢ T) :
    m2mIdxCost (finsetPoints S) (finsetPoints T) (finsetToIdxMatching S T M) = m2mCost M := by
  rw [← m2mCost_idxToFinsetMatching, idxToFinset_finsetToIdx hsub]

theorem m2mOptCost_eq_m2mIdxOptCost (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) :
    m2mOptCost S T hS hT =
      m2mIdxOptCost hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T) := by
  apply le_antisymm
  · obtain ⟨M, hM, hcost⟩ :=
      exists_m2mIdx_eq_optCost hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T)
    rw [← hcost, ← m2mCost_idxToFinsetMatching]
    exact m2mOptCost_le hS hT (isManyToManyMatching_idxToFinsetMatching hM)
  · obtain ⟨M, hM, hcost⟩ := exists_m2m_eq_optCost S T hS hT
    rw [← hcost, ← m2mIdxCost_finsetToIdxMatching hM.1]
    exact m2mIdxOptCost_le hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T)
      (isManyToManyIdx_finsetToIdxMatching hM)

end IndexedManyToMany

section ReductionGraph

/-- Left bipartition `R = R₀ ∪ R₁` of the reduction graph `G` in Lemma 1 (`main.tex:485`),
where `R₀ = Fin nS` indexes `S` and `R₁ = Fin nT` indexes copies `v̂` of `T`. -/
abbrev LeftV (nS nT : ℕ) : Type := Fin nS ⊕ Fin nT

/-- Right bipartition `B = B₀ ∪ B₁` of the reduction graph `G` in Lemma 1 (`main.tex:485`),
where `B₀ = Fin nT` indexes `T` and `B₁ = Fin nS` indexes copies `û` of `S`. -/
abbrev RightV (nS nT : ℕ) : Type := Fin nT ⊕ Fin nS

theorem card_leftV (nS nT : ℕ) : Fintype.card (LeftV nS nT) = nS + nT := by
  simp [LeftV]

theorem card_rightV (nS nT : ℕ) : Fintype.card (RightV nS nT) = nS + nT := by
  simp [RightV, Nat.add_comm]

/-- Edge indicator `G : LeftV nS nT × RightV nS nT → Bool` of the reduction bipartite graph
`E = E₀ ∪ E₁ ∪ E₂ ∪ E₃` in Lemma 1 (`main.tex:485`):
* `E₀ = R₀ × B₀`,
* `E₁ = R₁ × B₁`,
* `E₂ = {(u, û) | u ∈ R₀}`,
* `E₃ = {(v̂, v) | v ∈ B₀}`. -/
def reductionGraph (nS nT : ℕ) : LeftV nS nT × RightV nS nT → Bool
  | (Sum.inl _, Sum.inl _) => true
  | (Sum.inr _, Sum.inr _) => true
  | (Sum.inl u, Sum.inr u') => decide (u = u')
  | (Sum.inr v', Sum.inl v) => decide (v' = v)

@[simp]
theorem reductionGraph_inl_inl (nS nT : ℕ) (u : Fin nS) (v : Fin nT) :
    reductionGraph nS nT (Sum.inl u, Sum.inl v) = true := by
  rfl

@[simp]
theorem reductionGraph_inr_inr (nS nT : ℕ) (v : Fin nT) (u : Fin nS) :
    reductionGraph nS nT (Sum.inr v, Sum.inr u) = true := by
  rfl

@[simp]
theorem reductionGraph_inl_inr (nS nT : ℕ) (u u' : Fin nS) :
    reductionGraph nS nT (Sum.inl u, Sum.inr u') = true ↔ u = u' := by
  simp [reductionGraph]

@[simp]
theorem reductionGraph_inr_inl (nS nT : ℕ) (v' v : Fin nT) :
    reductionGraph nS nT (Sum.inr v', Sum.inl v) = true ↔ v' = v := by
  simp [reductionGraph]

/-- Edge weight function `c : LeftV nS nT × RightV nS nT → ℝ` of the reduction instance `I`
(`main.tex:485`):
* `d(s u, t v)` on `E₀`,
* `0` on `E₁`,
* `nnIdxDist hnT t (s u)` on `E₂`,
* `nnIdxDist hnS s (t v)` on `E₃`. -/
noncomputable def reductionCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    LeftV nS nT × RightV nS nT → ℝ
  | (Sum.inl u, Sum.inl v) => dist (s u) (t v)
  | (Sum.inr _, Sum.inr _) => 0
  | (Sum.inl u, Sum.inr _) => nnIdxDist hnT t (s u)
  | (Sum.inr _, Sum.inl v) => nnIdxDist hnS s (t v)

@[simp]
theorem reductionCost_inl_inl {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (u : Fin nS) (v : Fin nT) :
    reductionCost hnS hnT s t (Sum.inl u, Sum.inl v) = dist (s u) (t v) := by
  rfl

@[simp]
theorem reductionCost_inr_inr {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (v : Fin nT) (u : Fin nS) :
    reductionCost hnS hnT s t (Sum.inr v, Sum.inr u) = 0 := by
  rfl

@[simp]
theorem reductionCost_inl_inr {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (u u' : Fin nS) :
    reductionCost hnS hnT s t (Sum.inl u, Sum.inr u') = nnIdxDist hnT t (s u) := by
  rfl

@[simp]
theorem reductionCost_inr_inl {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (v' v : Fin nT) :
    reductionCost hnS hnT s t (Sum.inr v', Sum.inl v) = nnIdxDist hnS s (t v) := by
  rfl

theorem reductionCost_nonneg {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (e : LeftV nS nT × RightV nS nT) :
    0 ≤ reductionCost hnS hnT s t e := by
  rcases e with ⟨u | v, v' | u'⟩
  · exact dist_nonneg
  · exact nnIdxDist_nonneg hnT t (s u)
  · exact nnIdxDist_nonneg hnS s (t v')
  · exact le_rfl

/-- The canonical copy-matching `E₂ ∪ E₃`, matching each `u ∈ R₀` to `û ∈ B₁` and each `v̂ ∈ R₁`
to `v ∈ B₀`. This is always a perfect matching of `reductionGraph nS nT`. -/
def copyPerfectMatching (nS nT : ℕ) : Finset (LeftV nS nT × RightV nS nT) :=
  (Finset.univ.image fun u : Fin nS => (Sum.inl u, Sum.inr u)) ∪
    (Finset.univ.image fun v : Fin nT => (Sum.inr v, Sum.inl v))

theorem mem_copyPerfectMatching {nS nT : ℕ} {e : LeftV nS nT × RightV nS nT} :
    e ∈ copyPerfectMatching nS nT ↔
      (∃ u : Fin nS, e = (Sum.inl u, Sum.inr u)) ∨ (∃ v : Fin nT, e = (Sum.inr v, Sum.inl v)) := by
  simp [copyPerfectMatching, eq_comm]

/-- `copyPerfectMatching nS nT` is always a perfect matching of `reductionGraph nS nT`. -/
theorem isPerfectMatching_copyPerfectMatching (nS nT : ℕ) :
    IsPerfectMatching (reductionGraph nS nT) (copyPerfectMatching nS nT) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_copyPerfectMatching.mp he with ⟨u, rfl⟩ | ⟨v, rfl⟩ <;> simp
  · intro u v₁ v₂ h₁ h₂
    rcases mem_copyPerfectMatching.mp h₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases mem_copyPerfectMatching.mp h₂ with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      cases ha <;> cases hb <;> rfl
  · intro u₁ u₂ v h₁ h₂
    rcases mem_copyPerfectMatching.mp h₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases mem_copyPerfectMatching.mp h₂ with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      cases ha <;> cases hb <;> rfl
  · ext x
    simp only [mem_matchedLeft, Finset.mem_univ, iff_true]
    rcases x with u | v
    · exact ⟨Sum.inr u, mem_copyPerfectMatching.mpr (.inl ⟨u, rfl⟩)⟩
    · exact ⟨Sum.inl v, mem_copyPerfectMatching.mpr (.inr ⟨v, rfl⟩)⟩
  · ext y
    simp only [mem_matchedRight, Finset.mem_univ, iff_true]
    rcases y with v | u
    · exact ⟨Sum.inr v, mem_copyPerfectMatching.mpr (.inr ⟨v, rfl⟩)⟩
    · exact ⟨Sum.inl u, mem_copyPerfectMatching.mpr (.inl ⟨u, rfl⟩)⟩

/-- Cost of `copyPerfectMatching nS nT` equals the sum of all nearest-neighbor distances. -/
theorem matchingCost_copyPerfectMatching {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    matchingCost (reductionCost hnS hnT s t) (copyPerfectMatching nS nT) =
      (∑ u : Fin nS, nnIdxDist hnT t (s u)) + ∑ v : Fin nT, nnIdxDist hnS s (t v) := by
  have hdisj : Disjoint
      (Finset.univ.image fun u : Fin nS =>
        ((Sum.inl u, Sum.inr u) : LeftV nS nT × RightV nS nT))
      (Finset.univ.image fun v : Fin nT =>
        ((Sum.inr v, Sum.inl v) : LeftV nS nT × RightV nS nT)) := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨u, rfl⟩ := h₁
    obtain ⟨v, h⟩ := h₂
    cases h
  rw [matchingCost, copyPerfectMatching, Finset.sum_union hdisj, Finset.sum_image,
    Finset.sum_image]
  · simp [reductionCost]
  · intro v₁ _ v₂ _ h
    exact Sum.inr.inj (Prod.mk.inj h).1
  · intro u₁ _ u₂ _ h
    exact Sum.inl.inj (Prod.mk.inj h).1

/-- `reductionGraph nS nT` always admits a minimum-cost perfect matching for any cost function. -/
theorem exists_isMinCostPerfectMatching_reduction {nS nT : ℕ}
    (c : LeftV nS nT × RightV nS nT → ℝ) :
    ∃ M, IsMinCostPerfectMatching (reductionGraph nS nT) c M := by
  classical
  let valid : Finset (Finset (LeftV nS nT × RightV nS nT)) :=
    Finset.univ.powerset.filter (IsPerfectMatching (reductionGraph nS nT))
  have hne : valid.Nonempty := ⟨copyPerfectMatching nS nT, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isPerfectMatching_copyPerfectMatching nS nT⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := valid.exists_min_image (matchingCost c) hne
  exact ⟨M, (Finset.mem_filter.mp hMmem).2, fun M' hM' =>
    hMmin M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hM'⟩)⟩

/-- Optimal perfect-matching cost `OPT` on the reduction instance `I = (G, c)`. -/
noncomputable def reductionOptCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : ℝ :=
  matchingCost (reductionCost hnS hnT s t)
    (exists_isMinCostPerfectMatching_reduction (reductionCost hnS hnT s t)).choose

theorem exists_perfectMatching_eq_reductionOptCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    ∃ M, IsPerfectMatching (reductionGraph nS nT) M ∧
      matchingCost (reductionCost hnS hnT s t) M = reductionOptCost hnS hnT s t :=
  ⟨(exists_isMinCostPerfectMatching_reduction (reductionCost hnS hnT s t)).choose,
    (exists_isMinCostPerfectMatching_reduction (reductionCost hnS hnT s t)).choose_spec.1, rfl⟩

theorem reductionOptCost_le {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M : Finset (LeftV nS nT × RightV nS nT)} (hM : IsPerfectMatching (reductionGraph nS nT) M) :
    reductionOptCost hnS hnT s t ≤ matchingCost (reductionCost hnS hnT s t) M :=
  (exists_isMinCostPerfectMatching_reduction (reductionCost hnS hnT s t)).choose_spec.2 M hM

theorem IsMinCostPerfectMatching.cost_eq_reductionOptCost {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hM : IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) M) :
    matchingCost (reductionCost hnS hnT s t) M = reductionOptCost hnS hnT s t := by
  obtain ⟨M₀, hM₀, hcost⟩ := exists_perfectMatching_eq_reductionOptCost hnS hnT s t
  exact le_antisymm (hcost ▸ hM.2 M₀ hM₀) (reductionOptCost_le hnS hnT s t hM.1)

theorem reductionOptCost_nonneg {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    0 ≤ reductionOptCost hnS hnT s t := by
  unfold reductionOptCost matchingCost
  exact Finset.sum_nonneg fun e _ => reductionCost_nonneg hnS hnT s t e

/-- Implicit representation of the reduction instance `I`: stores the `nS + nT` points together
with the `nS + nT` nearest-neighbor distances (`E₂` and `E₃`), using `2 * (nS + nT) = O(n)`
space (`main.tex:485`). -/
structure ImplicitReduction (nS nT : ℕ) where
  /-- Points of `R₀ = S`. -/
  s : Fin nS → Point2D
  /-- Points of `B₀ = T`. -/
  t : Fin nT → Point2D
  /-- Nearest-neighbor distance from each `u ∈ R₀` to `B₀` (`E₂` weights). -/
  e2Weight : Fin nS → ℝ
  /-- Nearest-neighbor distance from each `v ∈ B₀` to `R₀` (`E₃` weights). -/
  e3Weight : Fin nT → ℝ

/-- Total storage records of an `ImplicitReduction`: `2 * (nS + nT)` (`O(n)` space). -/
def ImplicitReduction.spaceSize {nS nT : ℕ} (_ : ImplicitReduction nS nT) : ℕ :=
  2 * (nS + nT)

/-- Build the implicit reduction representation from `(s, t)`. -/
noncomputable def mkImplicitReduction {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : ImplicitReduction nS nT where
  s := s
  t := t
  e2Weight u := nnIdxDist hnT t (s u)
  e3Weight v := nnIdxDist hnS s (t v)

theorem mkImplicitReduction_spaceSize {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    (mkImplicitReduction hnS hnT s t).spaceSize = 2 * (nS + nT) := by
  rfl

/-- Edge-cost function induced by an `ImplicitReduction`. -/
noncomputable def ImplicitReduction.cost {nS nT : ℕ} (red : ImplicitReduction nS nT) :
    LeftV nS nT × RightV nS nT → ℝ
  | (Sum.inl u, Sum.inl v) => dist (red.s u) (red.t v)
  | (Sum.inr _, Sum.inr _) => 0
  | (Sum.inl u, Sum.inr _) => red.e2Weight u
  | (Sum.inr _, Sum.inl v) => red.e3Weight v

/-- Abstract interface for a static planar nearest-neighbor data structure (Voronoi diagram +
triangulation + Kirkpatrick's planar point location, `Kirkpatrick83`, `main.tex:485-486, 567`)
over `k` planar points `pts : Fin k → Point2D` (`0 < k`). -/
structure PlanarNN {k : ℕ} (hk : 0 < k) (pts : Fin k → Point2D) where
  /-- Internal preprocessed point-location state. -/
  State : Type
  /-- Preprocessing/build operation returning `(state, buildCost)`. -/
  build : State × ℕ
  /-- Nearest-neighbor query returning `(idx, queryCost)`. -/
  query : State → Point2D → Fin k × ℕ
  /-- Every query returns a true nearest neighbor of `q` among `pts`. -/
  query_spec : ∀ (q : Point2D) (j : Fin k),
    dist q (pts (query build.1 q).1) ≤ dist q (pts j)

theorem PlanarNN.dist_query_eq_nnIdxDist {k : ℕ} {hk : 0 < k} {pts : Fin k → Point2D}
    (nn : PlanarNN hk pts) (q : Point2D) :
    dist q (pts (nn.query nn.build.1 q).1) = nnIdxDist hk pts q :=
  le_antisymm (nn.query_spec q (nearestIdx hk pts q))
    (nnIdxDist_le_dist hk pts q (nn.query nn.build.1 q).1)

/-- Cost-bound specification for `PlanarNN`: preprocessing costs at most `prepCost k` and each
nearest-neighbor query costs at most `queryCost k`. -/
def PlanarNN.HasCostBounds {k : ℕ} {hk : 0 < k} {pts : Fin k → Point2D}
    (nn : PlanarNN hk pts) (prepCost queryCost : ℕ → ℕ) : Prop :=
  nn.build.2 ≤ prepCost k ∧ ∀ q : Point2D, (nn.query nn.build.1 q).2 ≤ queryCost k

theorem PlanarNN.HasCostBounds.build_le {k : ℕ} {hk : 0 < k} {pts : Fin k → Point2D}
    {nn : PlanarNN hk pts} {prepCost queryCost : ℕ → ℕ}
    (h : nn.HasCostBounds prepCost queryCost) : nn.build.2 ≤ prepCost k :=
  h.1

theorem PlanarNN.HasCostBounds.query_le {k : ℕ} {hk : 0 < k} {pts : Fin k → Point2D}
    {nn : PlanarNN hk pts} {prepCost queryCost : ℕ → ℕ}
    (h : nn.HasCostBounds prepCost queryCost) (q : Point2D) :
    (nn.query nn.build.1 q).2 ≤ queryCost k :=
  h.2 q

/-- Canonical non-vacuity inhabitant of `PlanarNN` with `O(k log k)` build and `O(log k)`
query cost bounds (`C = 1`). -/
noncomputable def PlanarNN.canonical {k : ℕ} (hk : 0 < k) (pts : Fin k → Point2D) :
    PlanarNN hk pts where
  State := Unit
  build := ((), k * (Nat.log 2 k + 1))
  query _ q := (nearestIdx hk pts q, Nat.log 2 k + 1)
  query_spec q j := by
    simpa [nnIdxDist_eq_dist] using nnIdxDist_le_dist hk pts q j

theorem PlanarNN.canonical_hasCostBounds {k : ℕ} (hk : 0 < k) (pts : Fin k → Point2D) :
    (PlanarNN.canonical hk pts).HasCostBounds
      (fun m => m * (Nat.log 2 m + 1)) (fun m => Nat.log 2 m + 1) :=
  ⟨le_rfl, fun _ => le_rfl⟩

/-- Total operation charge of two nearest-neighbor structures (one built on `T` of size `nT` and
queried `nS` times, one built on `S` of size `nS` and queried `nT` times) plus `O(n)` assembly
work (`main.tex:485-486, 567`). -/
def nnChargeTotal (prepCost queryCost : ℕ → ℕ) (nS nT : ℕ) : ℕ :=
  prepCost nT + nS * queryCost nT + prepCost nS + nT * queryCost nS + (nS + nT)

theorem nnChargeTotal_eq (prepCost queryCost : ℕ → ℕ) (nS nT : ℕ) :
    nnChargeTotal prepCost queryCost nS nT =
      prepCost nT + nS * queryCost nT + prepCost nS + nT * queryCost nS + (nS + nT) := by
  rfl

/-- Build the implicit reduction representation `I` (`main.tex:485-486`) by executing `nnT` and
`nnS`, returning `(red, executedNNCost)`. -/
noncomputable def mkImplicitReductionWithNN {nS nT : ℕ} {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) : ImplicitReduction nS nT × ℕ :=
  let bT := nnT.build
  let bS := nnS.build
  let qT := fun u : Fin nS => nnT.query bT.1 (s u)
  let qS := fun v : Fin nT => nnS.query bS.1 (t v)
  let red : ImplicitReduction nS nT :=
    { s := s
      t := t
      e2Weight := fun u => dist (s u) (t (qT u).1)
      e3Weight := fun v => dist (s (qS v).1) (t v) }
  let cost := bT.2 + (∑ u : Fin nS, (qT u).2) + bS.2 + (∑ v : Fin nT, (qS v).2) + (nS + nT)
  (red, cost)

theorem mkImplicitReductionWithNN_fst {nS nT : ℕ} {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) :
    (mkImplicitReductionWithNN nnS nnT).1 = mkImplicitReduction hnS hnT s t := by
  simp only [mkImplicitReductionWithNN, mkImplicitReduction]
  congr 1
  · funext u
    exact nnT.dist_query_eq_nnIdxDist (s u)
  · funext v
    rw [dist_comm]
    exact nnS.dist_query_eq_nnIdxDist (t v)

theorem mkImplicitReductionWithNN_cost_eq {nS nT : ℕ} {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) :
    (mkImplicitReductionWithNN nnS nnT).1.cost = reductionCost hnS hnT s t := by
  funext e
  rcases e with ⟨u | v, v' | u'⟩ <;>
    simp [ImplicitReduction.cost, mkImplicitReductionWithNN, reductionCost,
      nnT.dist_query_eq_nnIdxDist, dist_comm, nnS.dist_query_eq_nnIdxDist]

theorem mkImplicitReductionWithNN_snd_le {nS nT : ℕ} {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t)
    {prepCost queryCost : ℕ → ℕ}
    (hS : nnS.HasCostBounds prepCost queryCost)
    (hT : nnT.HasCostBounds prepCost queryCost) :
    (mkImplicitReductionWithNN nnS nnT).2 ≤ nnChargeTotal prepCost queryCost nS nT := by
  have hsumT : ∑ u : Fin nS, (nnT.query nnT.build.1 (s u)).2 ≤ nS * queryCost nT := by
    calc ∑ u : Fin nS, (nnT.query nnT.build.1 (s u)).2
        ≤ ∑ _u : Fin nS, queryCost nT := Finset.sum_le_sum fun u _ => hT.2 (s u)
      _ = nS * queryCost nT := by simp
  have hsumS : ∑ v : Fin nT, (nnS.query nnS.build.1 (t v)).2 ≤ nT * queryCost nS := by
    calc ∑ v : Fin nT, (nnS.query nnS.build.1 (t v)).2
        ≤ ∑ _v : Fin nT, queryCost nS := Finset.sum_le_sum fun v _ => hS.2 (t v)
      _ = nT * queryCost nS := by simp
  dsimp only [mkImplicitReductionWithNN, nnChargeTotal]
  linarith [hS.1, hT.1, hsumT, hsumS]

end ReductionGraph

section OneFeasible

variable {L R α : Type*}

/-- A matching `M` and vertex potentials `(y, z)` are **1-feasible** on `(G, c)`
(`main.tex:619-623`, Equations (3)–(4)) if `M` is a matching of `G`, `y u + z v ≤ c (u, v) + 1`
for every edge `(u, v)` of `G`, and `y u + z v = c (u, v)` for every matched edge `(u, v) ∈ M`. -/
def IsOneFeasible [Add α] [One α] [LE α]
    (G : L × R → Bool) (c : L × R → α) (y : L → α) (z : R → α) (M : Finset (L × R)) : Prop :=
  IsMatching G M ∧
    (∀ u v, G (u, v) = true → y u + z v ≤ c (u, v) + 1) ∧
    (∀ e ∈ M, y e.1 + z e.2 = c e)

/-- A **1-optimal** matching is a perfect 1-feasible matching (`main.tex:626`). -/
def IsOneOptimal [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] [Add α] [One α] [LE α]
    (G : L × R → Bool) (c : L × R → α) (y : L → α) (z : R → α) (M : Finset (L × R)) : Prop :=
  IsPerfectMatching G M ∧ IsOneFeasible G c y z M

/-- An edge `(u, v)` of `G` is **eligible** with respect to `(M, y, z)` (`main.tex:638`) if it is
matched or satisfies `y u + z v = c (u, v) + 1`. -/
def IsEligible [Add α] [One α]
    (G : L × R → Bool) (c : L × R → α) (y : L → α) (z : R → α) (M : Finset (L × R))
    (e : L × R) : Prop :=
  G e = true ∧ (e ∈ M ∨ y e.1 + z e.2 = c e + 1)

theorem isOneFeasible_iff [Add α] [One α] [LE α]
    {G : L × R → Bool} {c : L × R → α} {y : L → α} {z : R → α} {M : Finset (L × R)} :
    IsOneFeasible G c y z M ↔
      IsMatching G M ∧
        (∀ u v, G (u, v) = true → y u + z v ≤ c (u, v) + 1) ∧
        (∀ e ∈ M, y e.1 + z e.2 = c e) := by
  rfl

theorem isOneOptimal_iff [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [Add α] [One α] [LE α]
    {G : L × R → Bool} {c : L × R → α} {y : L → α} {z : R → α} {M : Finset (L × R)} :
    IsOneOptimal G c y z M ↔ IsPerfectMatching G M ∧ IsOneFeasible G c y z M := by
  rfl

theorem isEligible_iff [Add α] [One α]
    {G : L × R → Bool} {c : L × R → α} {y : L → α} {z : R → α} {M : Finset (L × R)}
    {e : L × R} :
    IsEligible G c y z M e ↔ G e = true ∧ (e ∈ M ∨ y e.1 + z e.2 = c e + 1) := by
  rfl

end OneFeasible

end Papers.arxiv_2109_07524
