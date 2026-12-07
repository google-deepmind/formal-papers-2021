module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Ghosh, Ezequiel Rela, "Weighted
   Inequalities for Fractional maximal functions on the infinite rooted $k$-ary tree",
   arXiv:2112.05494v1, https://arxiv.org/abs/2112.05494v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

import Mathlib.Tactic.FinCases

/-!
# Geometry and Combinatorics of the Infinite Rooted $k$-Ary Tree

This module develops the tree metric, level sets, spheres, balls, and exact cardinality identities
for the infinite rooted $k$-ary tree `SimpleGraph.homogeneousTree k` (`k ≥ 2`), serving as the
geometric foundation for the formalization of Ghosh--Rela (`arXiv:2112.05494v1`).

## Main declarations

* `Papers.arxiv_2112_05494.KaryTreeVertex`, `Papers.arxiv_2112_05494.karyRoot`,
  `Papers.arxiv_2112_05494.karyTree`, `Papers.arxiv_2112_05494.karyLevel`,
  `Papers.arxiv_2112_05494.karySphere`, `Papers.arxiv_2112_05494.karyBall`:
  canonical vertex type, root, tree graph, level sets $\mathcal{T}_j$, spheres $S(x, r)$, and
  closed balls $B(x, r)$.
* `Papers.arxiv_2112_05494.dist_eq_iff_exists_confluent_depth`: characterization of
  `(karyTree k).dist x y = r` for `x ∈ karyLevel k j` and `y ∈ karyLevel k i` in terms of
  `i + 2 * m = j + r` (`m ≤ r`, `m ≤ j`) and the confluent vertex.
* `Papers.arxiv_2112_05494.ncard_karyLevel_inter_karySphere_le` and
  `Papers.arxiv_2112_05494.ncard_filter_karySphere_le`: upper bounds
  `|\mathcal{T}_i ∩ S(x, r)| ≤ k ^ (r - m)` and `|{x ∈ \mathcal{T}_j | y ∈ S(x, r)}| ≤ k ^ m`.
* `Papers.arxiv_2112_05494.ncard_karySphere_eq`,
  `Papers.arxiv_2112_05494.pow_le_ncard_karySphere`,
  `Papers.arxiv_2112_05494.ncard_karySphere_le`, and
  `Papers.arxiv_2112_05494.ncard_karyBall_le_two_mul_ncard_karySphere`: exact sphere cardinality
  formula on `karyTree k` and the paper's volume estimates $k^r \le |S(x, r)| \le 2 k^r$ and
  $|B(x, r)| \le 2 |S(x, r)|$ for $k \ge 2$.

## Source correspondence

* `main.tex`:
  - Section 1 (`main.tex:157-169`): definition of $\mathcal{T}^k$, distance $d$, balls $B(x, r)$,
    spheres $S(x, r)$, $|S(x, r)| \simeq k^r$, and $|B(x, r)| / |S(x, r)| \le 2$.
  - Section 1 & Section 3 (`main.tex:209, 375-380, 454`): level partition
    $\mathcal{T}^k = \bigcup_{j \ge 0} \mathcal{T}_j$, distance-level characterization
    $i = j + r - 2m$, and reverse-counting bound $k^m$.
-/

public section

namespace Papers.arxiv_2112_05494

open SimpleGraph

/-! ### 1. Vertices, Levels, Spheres, and Balls on `homogeneousTree k` -/

/-- Vertex type of the infinite rooted $k$-ary tree $\mathcal{T}^k$: finite sequences of
natural numbers strictly bounded by $k$. -/
abbrev KaryTreeVertex (k : ℕ) := SphericallySymmetricVertex (fun _ ↦ k)

/-- The root vertex `[]` of $\mathcal{T}^k$. -/
abbrev karyRoot (k : ℕ) : KaryTreeVertex k := SphericallySymmetricVertex.root (fun _ ↦ k)

/-- The infinite rooted $k$-ary tree graph on `KaryTreeVertex k`. -/
abbrev karyTree (k : ℕ) : SimpleGraph (KaryTreeVertex k) := homogeneousTree k

/-- The $j$-th level $\mathcal{T}_j$ of vertices at graph distance $j$ from the root. -/
@[expose]
def karyLevel (k j : ℕ) : Set (KaryTreeVertex k) :=
  {x : KaryTreeVertex k | x.1.length = j}

/-- The metric sphere $S(x, r) = \{y \in \mathcal{T}^k : d(x, y) = r\}$. -/
@[expose]
def karySphere (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) : Set (KaryTreeVertex k) :=
  (karyTree k).metricSphere x r

/-- The closed metric ball $B(x, r) = \{y \in \mathcal{T}^k : d(x, y) \le r\}$. -/
@[expose]
def karyBall (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) : Set (KaryTreeVertex k) :=
  (karyTree k).metricBall x r

lemma karyLevel_def (k j : ℕ) : karyLevel k j = {x : KaryTreeVertex k | x.1.length = j} := rfl

lemma karySphere_def (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) :
    karySphere k x r = (karyTree k).metricSphere x r := rfl

lemma karyBall_def (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) :
    karyBall k x r = (karyTree k).metricBall x r := rfl

@[simp, grind =]
lemma mem_karyLevel_iff {k j : ℕ} {x : KaryTreeVertex k} :
    x ∈ karyLevel k j ↔ x.1.length = j := Iff.rfl

@[simp, grind =]
lemma mem_karySphere_iff {k : ℕ} {x y : KaryTreeVertex k} {r : ℕ} :
    y ∈ karySphere k x r ↔ (karyTree k).dist x y = r := by
  rw [karySphere_def, mem_metricSphere_iff,
    ← ((isTree_homogeneousTree k).connected x y).coe_dist_eq_edist, Nat.cast_inj]

@[simp, grind =]
lemma mem_karyBall_iff {k : ℕ} {x y : KaryTreeVertex k} {r : ℕ} :
    y ∈ karyBall k x r ↔ (karyTree k).dist x y ≤ r := by
  rw [karyBall_def, mem_metricBall_iff,
    ← ((isTree_homogeneousTree k).connected x y).coe_dist_eq_edist, Nat.cast_le]

lemma mem_karySphere_comm {k : ℕ} {x y : KaryTreeVertex k} {r : ℕ} :
    y ∈ karySphere k x r ↔ x ∈ karySphere k y r := by
  simp only [mem_karySphere_iff, SimpleGraph.dist_comm]

lemma karySphere_zero (k : ℕ) (x : KaryTreeVertex k) : karySphere k x 0 = {x} :=
  (karyTree k).metricSphere_zero x

lemma karyBall_zero (k : ℕ) (x : KaryTreeVertex k) : karyBall k x 0 = {x} :=
  (karyTree k).metricBall_zero x

lemma karySphere_subset_karyBall (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) :
    karySphere k x r ⊆ karyBall k x r :=
  (karyTree k).metricSphere_subset_metricBall x r

lemma finite_karySphere (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) :
    (karySphere k x r).Finite :=
  (karyTree k).finite_metricSphere x r

lemma finite_karyBall (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) :
    (karyBall k x r).Finite :=
  (karyTree k).finite_metricBall x r

lemma finite_karyLevel (k j : ℕ) : (karyLevel k j).Finite := by
  refine (finite_karyBall k (karyRoot k) j).subset fun x hx ↦ ?_
  rw [mem_karyBall_iff, karyTree, homogeneousTree_def, dist_root_sphericallySymmetricTree]
  exact (mem_karyLevel_iff.mp hx).le

lemma karyLevel_eq_levelFinset (k j : ℕ) :
    karyLevel k j =
      ((isTree_homogeneousTree k).levelFinset (karyRoot k) j : Set (KaryTreeVertex k)) := by
  ext x
  rw [mem_karyLevel_iff, Finset.mem_coe, (isTree_homogeneousTree k).mem_levelFinset_iff,
    homogeneousTree_def, dist_root_sphericallySymmetricTree]

lemma ncard_karyLevel (k j : ℕ) : (karyLevel k j).ncard = k ^ j := by
  rw [karyLevel_eq_levelFinset, Set.ncard_coe_finset, card_levelFinset_homogeneousTree]

lemma karyBall_eq_biUnion_karySphere (k : ℕ) (x : KaryTreeVertex k) (r : ℕ) :
    karyBall k x r = ⋃ s ∈ Finset.range (r + 1), karySphere k x s := by
  ext y
  simp only [mem_karyBall_iff, Set.mem_iUnion, Finset.mem_range, mem_karySphere_iff]
  exact ⟨fun h ↦ ⟨(karyTree k).dist x y, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨s, hs, h⟩ ↦ h ▸ Nat.lt_succ_iff.mp hs⟩

lemma pairwiseDisjoint_karySphere (k : ℕ) (x : KaryTreeVertex k) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (karySphere k x) := by
  intro r _ s _ hrs
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro y hyr hys
  exact hrs ((mem_karySphere_iff.mp hyr).symm.trans (mem_karySphere_iff.mp hys))

lemma dist_root_eq_length (k : ℕ) (x : KaryTreeVertex k) :
    (karyTree k).dist (karyRoot k) x = x.1.length :=
  dist_root_sphericallySymmetricTree (fun _ ↦ k) x

/-! ### 2. Prefix Characterization of Tree Ancestors and Confluents -/

/-- A prefix of a vertex's coordinate list yields a valid vertex of `KaryTreeVertex k`. -/
@[expose]
def takePrefix {k : ℕ} (x : KaryTreeVertex k) (n : ℕ) : KaryTreeVertex k :=
  ⟨x.1.take n, fun i hi ↦ by
    have hil : i < x.1.length := by simp only [List.length_take] at hi; omega
    rw [List.getElem_take]
    exact x.2 i hil⟩

@[simp, grind =]
lemma takePrefix_val {k : ℕ} (x : KaryTreeVertex k) (n : ℕ) :
    (takePrefix x n).1 = x.1.take n := rfl

lemma takePrefix_length_eq {k : ℕ} (x : KaryTreeVertex k) {n : ℕ} (hn : n ≤ x.1.length) :
    (takePrefix x n).1.length = n := by
  simp [hn]

private lemma isChild_iff_snoc {k : ℕ} {u v : KaryTreeVertex k} :
    (isTree_homogeneousTree k).IsChild (karyRoot k) u v ↔
      ∃ (a : ℕ) (ha : a < k), v = u.snoc a ha :=
  isChild_sphericallySymmetricTree_iff (fun _ ↦ k)

lemma isAncestor_iff_isPrefix {k : ℕ} {u v : KaryTreeVertex k} :
    (isTree_homogeneousTree k).IsAncestor (karyRoot k) u v ↔ u.1 <+: v.1 := by
  constructor
  · intro h
    have hadd := (isTree_homogeneousTree k).isAncestor_iff_dist_add_dist_eq.mp h
    rw [dist_root_eq_length, dist_root_eq_length] at hadd
    generalize hd : (karyTree k).dist u v = d at hadd
    induction d generalizing v with
    | zero =>
      have huv : u = v := (isTree_homogeneousTree k).connected.dist_eq_zero_iff.mp hd
      subst huv
      exact List.prefix_rfl
    | succ d ih =>
      have hvne : v ≠ karyRoot k := by
        intro hvr
        rw [hvr, SphericallySymmetricVertex.root_val, List.length_nil] at hadd
        omega
      have hpar := (isTree_homogeneousTree k).isChild_treeParent hvne
      have hpar_len : ((isTree_homogeneousTree k).treeParent (karyRoot k) v).1.length + 1 =
          v.1.length := by
        have h1 := (isTree_homogeneousTree k).vertexLength_treeParent_add_one hvne
        rw [vertexLength_def, vertexLength_def] at h1
        change (karyTree k).dist (karyRoot k)
            ((isTree_homogeneousTree k).treeParent (karyRoot k) v) + 1 =
          (karyTree k).dist (karyRoot k) v at h1
        rwa [dist_root_eq_length, dist_root_eq_length] at h1
      have huv_anc : (isTree_homogeneousTree k).IsAncestor (karyRoot k) u
          ((isTree_homogeneousTree k).treeParent (karyRoot k) v) := by
        rcases ((isTree_homogeneousTree k).isAncestor_iff_eq_or_isAncestor_treeParent
          hvne).mp h with rfl | hpar_anc
        · omega
        · exact hpar_anc
      have hd_par : (karyTree k).dist u
          ((isTree_homogeneousTree k).treeParent (karyRoot k) v) = d := by
        have hp_add := (isTree_homogeneousTree k).isAncestor_iff_dist_add_dist_eq.mp huv_anc
        rw [dist_root_eq_length, dist_root_eq_length] at hp_add
        simp only [karyTree] at *
        omega
      have hpref := ih huv_anc hd_par (by omega)
      obtain ⟨a, ha, hv_snoc⟩ := isChild_iff_snoc.mp hpar
      rw [hv_snoc, SphericallySymmetricVertex.snoc_val]
      exact hpref.trans (List.prefix_append _ _)
  · intro hpref
    obtain ⟨t, ht⟩ := hpref
    suffices hwalk : ∃ p : (karyTree k).Walk u v, p.length = t.length by
      obtain ⟨p, hp⟩ := hwalk
      have hdist_le : (karyTree k).dist u v ≤ t.length := hp ▸ (karyTree k).dist_le p
      have hlen_v : v.1.length = u.1.length + t.length := by
        rw [← ht, List.length_append]
      have htri : (karyTree k).dist (karyRoot k) v ≤
          (karyTree k).dist (karyRoot k) u + (karyTree k).dist u v :=
        (isTree_homogeneousTree k).connected.dist_triangle
      rw [dist_root_eq_length, dist_root_eq_length] at htri
      rw [(isTree_homogeneousTree k).isAncestor_iff_dist_add_dist_eq, dist_root_eq_length,
        dist_root_eq_length]
      simp only [karyTree] at *
      omega
    induction t generalizing u with
    | nil =>
      have huv : u = v := Subtype.ext (by simpa using ht)
      subst huv
      exact ⟨.nil, rfl⟩
    | cons a s ih =>
      have ha : a < k := by
        have hi : u.1.length < v.1.length := by
          rw [← ht, List.length_append, List.length_cons]; omega
        have hget := v.2 u.1.length hi
        have hval : v.1[u.1.length] = a := by
          simp only [← ht, List.getElem_append_right (le_refl u.1.length), Nat.sub_self,
            List.getElem_cons_zero]
        rwa [hval] at hget
      have hsnoc_ht : (u.snoc a ha).1 ++ s = v.1 := by
        simp [← ht]
      obtain ⟨p, hp⟩ := ih (u := u.snoc a ha) hsnoc_ht
      have hadj : (karyTree k).Adj u (u.snoc a ha) :=
        sphericallySymmetricTree_adj.mpr (Or.inl ⟨a, ha, rfl⟩)
      exact ⟨.cons hadj p, by simp [hp]⟩

lemma isAncestor_takePrefix {k : ℕ} (x : KaryTreeVertex k) (n : ℕ) :
    (isTree_homogeneousTree k).IsAncestor (karyRoot k) (takePrefix x n) x := by
  rw [isAncestor_iff_isPrefix, takePrefix_val]
  exact List.take_prefix n x.1

lemma eq_takePrefix_of_isAncestor {k : ℕ} {u x : KaryTreeVertex k}
    (h : (isTree_homogeneousTree k).IsAncestor (karyRoot k) u x) :
    u = takePrefix x u.1.length := by
  rw [isAncestor_iff_isPrefix] at h
  obtain ⟨t, ht⟩ := h
  exact Subtype.ext (by simp [takePrefix_val, ← ht])

/-! ### 3. Level-Sphere Distance Characterization and Counting Bounds -/

/-- Exact level-distance characterization: for `x ∈ karyLevel k j` and
`y ∈ karyLevel k i`, `(karyTree k).dist x y = r` if and only if there exists `m ≤ r` with `m ≤ j`,
`i + 2 * m = j + r`, and the confluent `c` of `x` and `y` satisfies `c = takePrefix x (j - m)`. -/
lemma dist_eq_iff_exists_confluent_depth {k i j r : ℕ} {x y : KaryTreeVertex k}
    (hx : x ∈ karyLevel k j) (hy : y ∈ karyLevel k i) :
    (karyTree k).dist x y = r ↔
      ∃ m ≤ r, m ≤ j ∧ i + 2 * m = j + r ∧
        (isTree_homogeneousTree k).confluent (karyRoot k) x y = takePrefix x (j - m) := by
  constructor
  · intro hdist
    let c := (isTree_homogeneousTree k).confluent (karyRoot k) x y
    have hcx : (isTree_homogeneousTree k).IsAncestor (karyRoot k) c x :=
      (isTree_homogeneousTree k).confluent_isAncestor_left (karyRoot k) x y
    have hcy : (isTree_homogeneousTree k).IsAncestor (karyRoot k) c y :=
      (isTree_homogeneousTree k).confluent_isAncestor_right (karyRoot k) x y
    have hadd_x := (isTree_homogeneousTree k).isAncestor_iff_dist_add_dist_eq.mp hcx
    have hadd_y := (isTree_homogeneousTree k).isAncestor_iff_dist_add_dist_eq.mp hcy
    have hadd_xy : (homogeneousTree k).dist x y =
        (homogeneousTree k).dist x c + (homogeneousTree k).dist c y :=
      (isTree_homogeneousTree k).dist_eq_dist_confluent_add (karyRoot k) x y
    rw [SimpleGraph.dist_comm (u := x) (v := c)] at hadd_xy
    have hlen_x : (karyTree k).dist (karyRoot k) x = j := by
      rw [dist_root_eq_length]; exact mem_karyLevel_iff.mp hx
    have hlen_y : (karyTree k).dist (karyRoot k) y = i := by
      rw [dist_root_eq_length]; exact mem_karyLevel_iff.mp hy
    simp only [karyTree] at *
    refine ⟨(homogeneousTree k).dist c x, by omega, by omega, by omega, ?_⟩
    have hc_eq := eq_takePrefix_of_isAncestor hcx
    have hclen : c.1.length = j - (homogeneousTree k).dist c x := by
      rw [← dist_root_eq_length]; simp only [karyTree] at *; omega
    rwa [hclen] at hc_eq
  · rintro ⟨m, hmr, hmj, hm_eq, hc_eq⟩
    have hconfl := (isTree_homogeneousTree k).dist_add_two_mul_dist_confluent (karyRoot k) x y
    have hlen_x : (karyTree k).dist (karyRoot k) x = j := by
      rw [dist_root_eq_length]; exact mem_karyLevel_iff.mp hx
    have hlen_y : (karyTree k).dist (karyRoot k) y = i := by
      rw [dist_root_eq_length]; exact mem_karyLevel_iff.mp hy
    have hlen_c : (karyTree k).dist (karyRoot k)
        ((isTree_homogeneousTree k).confluent (karyRoot k) x y) = j - m := by
      rw [dist_root_eq_length, hc_eq,
        takePrefix_length_eq _ (by rw [mem_karyLevel_iff.mp hx]; omega)]
    simp only [karyTree] at hlen_x hlen_y hlen_c ⊢
    omega

/-- For `x ∈ karyLevel k j` and `y ∈ karyLevel k i` with `y ∈ karySphere k x r` and
`i + 2 * m = j + r`, `y` shares the prefix `takePrefix x (j - m)` and has `m ≤ min r j`. -/
lemma confluent_of_mem_karyLevel_mem_karySphere {k i j r m : ℕ} {x y : KaryTreeVertex k}
    (hx : x ∈ karyLevel k j) (hy : y ∈ karyLevel k i)
    (hxy : y ∈ karySphere k x r) (hm : i + 2 * m = j + r) :
    m ≤ r ∧ m ≤ j ∧
      (isTree_homogeneousTree k).confluent (karyRoot k) x y = takePrefix x (j - m) ∧
      takePrefix x (j - m) = takePrefix y (j - m) := by
  obtain ⟨m', hm'r, hm'j, hm'eq, hc_eq⟩ :=
    (dist_eq_iff_exists_confluent_depth hx hy).mp (mem_karySphere_iff.mp hxy)
  have hmm' : m = m' := by omega
  subst hmm'
  have hcy := (isTree_homogeneousTree k).confluent_isAncestor_right (karyRoot k) x y
  have hcy_len : ((isTree_homogeneousTree k).confluent (karyRoot k) x y).1.length = j - m := by
    rw [hc_eq, takePrefix_length_eq _ (by rw [mem_karyLevel_iff.mp hx]; omega)]
  have hc_y : (isTree_homogeneousTree k).confluent (karyRoot k) x y = takePrefix y (j - m) := by
    rw [← hcy_len]
    exact eq_takePrefix_of_isAncestor hcy
  exact ⟨hm'r, hm'j, hc_eq, hc_eq.symm.trans hc_y⟩

/-- Injection of vertices in `karyLevel k len` sharing a prefix of length `d ≤ len` into
`Fin (len - d) → Fin k`, bounding their cardinality by `k ^ (len - d)`. -/
private lemma ncard_subset_prefix_le {k d len : ℕ} (hd : d ≤ len) (p : KaryTreeVertex k)
    (hp : p.1.length = d) (S : Set (KaryTreeVertex k))
    (hS : ∀ y ∈ S, y.1.length = len ∧ p.1 <+: y.1) :
    S.ncard ≤ k ^ (len - d) := by
  have hfin : S.Finite := (finite_karyLevel k len).subset fun y hy ↦ (hS y hy).1
  let f : hfin.toFinset → (Fin (len - d) → Fin k) := fun ⟨y, hy⟩ t ↦
    let hyS : y ∈ S := hfin.mem_toFinset.mp hy
    ⟨y.1[d + t.1]'(by rw [(hS y hyS).1]; omega),
      y.2 (d + t.1) (by rw [(hS y hyS).1]; omega)⟩
  have hfinj : Function.Injective f := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hfeq
    obtain ⟨hlen₁, hpref₁⟩ := hS y₁ (hfin.mem_toFinset.mp hy₁)
    obtain ⟨hlen₂, hpref₂⟩ := hS y₂ (hfin.mem_toFinset.mp hy₂)
    refine Subtype.ext (Subtype.ext (List.ext_getElem (by rw [hlen₁, hlen₂]) fun idx h1 h2 ↦ ?_))
    by_cases hidx : idx < d
    · have hget₁ : y₁.1[idx] = p.1[idx]'(by omega) :=
        (List.IsPrefix.getElem hpref₁ (by omega)).symm
      have hget₂ : y₂.1[idx] = p.1[idx]'(by omega) :=
        (List.IsPrefix.getElem hpref₂ (by omega)).symm
      exact hget₁.trans hget₂.symm
    · have ht_lt : idx - d < len - d := by rw [hlen₁] at h1; omega
      have hfeq_t := congrArg (fun g : Fin (len - d) → Fin k ↦ (g ⟨idx - d, ht_lt⟩).1) hfeq
      dsimp only [f] at hfeq_t
      have hadd : d + (idx - d) = idx := by omega
      simpa [hadd] using hfeq_t
  have hcard := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hcard
  rwa [Set.ncard_eq_toFinset_card _ hfin]

/-- Upper bound `|\mathcal{T}_i ∩ S(x, r)| ≤ k ^ (r - m)` for `x ∈ \mathcal{T}_j` and
`i + 2 * m = j + r`. -/
lemma ncard_karyLevel_inter_karySphere_le {k i j r m : ℕ} {x : KaryTreeVertex k}
    (hx : x ∈ karyLevel k j) (hm : i + 2 * m = j + r) :
    (karyLevel k i ∩ karySphere k x r).ncard ≤ k ^ (r - m) := by
  by_cases hne : (karyLevel k i ∩ karySphere k x r).Nonempty
  · obtain ⟨y₀, hy₀_lvl, hy₀_sph⟩ := hne
    obtain ⟨hmr, hmj, -, -⟩ := confluent_of_mem_karyLevel_mem_karySphere hx hy₀_lvl hy₀_sph hm
    have hi_sub : i - (j - m) = r - m := by omega
    rw [← hi_sub]
    refine ncard_subset_prefix_le (by omega) (takePrefix x (j - m))
      (takePrefix_length_eq x (by rw [mem_karyLevel_iff.mp hx]; omega)) _
      fun y ⟨hy_lvl, hy_sph⟩ ↦ ?_
    obtain ⟨-, -, -, hpref⟩ := confluent_of_mem_karyLevel_mem_karySphere hx hy_lvl hy_sph hm
    refine ⟨mem_karyLevel_iff.mp hy_lvl, ?_⟩
    rw [hpref, takePrefix_val]
    exact List.take_prefix _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

/-- Reverse counting bound: for `y ∈ \mathcal{T}_i` and `i + 2 * m = j + r`,
there are at most `k ^ m` vertices `x ∈ \mathcal{T}_j` with `y ∈ S(x, r)`. -/
lemma ncard_filter_karySphere_le {k i j r m : ℕ} {y : KaryTreeVertex k}
    (hy : y ∈ karyLevel k i) (hm : i + 2 * m = j + r) :
    ({x ∈ karyLevel k j | y ∈ karySphere k x r}).ncard ≤ k ^ m := by
  by_cases hne : ({x ∈ karyLevel k j | y ∈ karySphere k x r}).Nonempty
  · obtain ⟨x₀, hx₀_lvl, hx₀_sph⟩ := hne
    obtain ⟨hmr, hmj, -, -⟩ := confluent_of_mem_karyLevel_mem_karySphere hx₀_lvl hy hx₀_sph hm
    have hj_sub : j - (j - m) = m := by omega
    rw [← hj_sub]
    refine ncard_subset_prefix_le (by omega) (takePrefix y (j - m))
      (takePrefix_length_eq y (by rw [mem_karyLevel_iff.mp hy]; omega)) _
      fun x ⟨hx_lvl, hx_sph⟩ ↦ ?_
    obtain ⟨-, -, -, hpref⟩ := confluent_of_mem_karyLevel_mem_karySphere hx_lvl hy hx_sph hm
    refine ⟨mem_karyLevel_iff.mp hx_lvl, ?_⟩
    rw [← hpref, takePrefix_val]
    exact List.take_prefix _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

/-! ### 4. Exact Sphere Cardinality and Ball-to-Sphere Ratio -/

private lemma karySphere_subset_biUnion_level {k : ℕ} (x : KaryTreeVertex k) (r : ℕ) :
    karySphere k x r ⊆ ⋃ m ∈ Finset.range (min r x.1.length + 1),
      karyLevel k ((x.1.length - m) + (r - m)) ∩ karySphere k x r := by
  intro y hy
  have hx : x ∈ karyLevel k x.1.length := rfl
  have hy_lvl : y ∈ karyLevel k y.1.length := rfl
  obtain ⟨m, hmr, hmj, hmeq, -⟩ :=
    (dist_eq_iff_exists_confluent_depth hx hy_lvl).mp (mem_karySphere_iff.mp hy)
  refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_, hy⟩
  rw [mem_karyLevel_iff]
  omega

/-- Exact count of vertices in `S(x, r)` at confluent depth `x.1.length - m` when
`1 ≤ m ≤ min r x.1.length` and `m < r`. -/
private lemma ncard_karyLevel_inter_karySphere_lt {k r m : ℕ} (x : KaryTreeVertex k)
    (hm1 : 1 ≤ m) (hmr : m < r) (hmj : m ≤ x.1.length) :
    (karyLevel k ((x.1.length - m) + (r - m)) ∩ karySphere k x r).ncard =
      (k - 1) * k ^ (r - m - 1) := by
  let d := x.1.length - m
  let len := d + (r - m)
  let c := takePrefix x d
  have hc_len : c.1.length = d := takePrefix_length_eq x (by omega)
  have hxd_lt : d < x.1.length := by omega
  let forbidden : Fin k := ⟨x.1[d]'hxd_lt, x.2 d hxd_lt⟩
  let σ : Type := {a : Fin k // a ≠ forbidden} × (Fin (r - m - 1) → Fin k)
  let toVertex : σ → KaryTreeVertex k := fun ⟨⟨a, _⟩, tail⟩ ↦
    ⟨c.1 ++ a.1 :: List.ofFn (fun t ↦ (tail t).1), fun idx hi ↦ by
      rw [List.length_append, List.length_cons, List.length_ofFn, hc_len] at hi
      by_cases h1 : idx < d
      · rw [List.getElem_append_left (by omega)]
        exact c.2 idx (by omega)
      · rw [List.getElem_append_right (by rw [hc_len]; omega)]
        have hsub : idx - c.1.length = idx - d := by rw [hc_len]
        rcases eq_or_lt_of_le (show d ≤ idx by omega) with hEq | hGt
        · have h0 : idx - c.1.length = 0 := by omega
          simp only [h0, List.getElem_cons_zero]
          exact a.2
        · have hs : idx - c.1.length = (idx - d - 1) + 1 := by omega
          simp only [hs, List.getElem_cons_succ, List.getElem_ofFn]
          exact (tail ⟨idx - d - 1, by omega⟩).2⟩
  have htoVertex_inj : Function.Injective toVertex := by
    rintro ⟨⟨a₁, ha₁⟩, t₁⟩ ⟨⟨a₂, ha₂⟩, t₂⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only [toVertex] at hval
    have hlist := List.append_cancel_left hval
    have ha_eq : a₁ = a₂ := Fin.ext (List.cons.inj hlist).1
    have hofFn := (List.cons.inj hlist).2
    have ht_eq : t₁ = t₂ := by
      funext idx
      have hget : (List.ofFn fun t ↦ (t₁ t).1)[idx.1]'(by simp) =
          (List.ofFn fun t ↦ (t₂ t).1)[idx.1]'(by simp) := by
        simp only [hofFn]
      simp only [List.getElem_ofFn] at hget
      exact Fin.ext hget
    cases ha_eq; cases ht_eq; rfl
  have hdist_toVertex : ∀ z : σ, toVertex z ∈ karyLevel k len ∩ karySphere k x r := by
    rintro ⟨⟨a, ha_ne⟩, tail⟩
    have hy_len : (toVertex (⟨⟨a, ha_ne⟩, tail⟩)).1.length = len := by
      simp [toVertex, hc_len, len]; omega
    refine ⟨hy_len, ?_⟩
    have hc_anc_x : (isTree_homogeneousTree k).IsAncestor (karyRoot k) c x :=
      isAncestor_takePrefix x d
    have hc_anc_y : (isTree_homogeneousTree k).IsAncestor (karyRoot k) c
        (toVertex (⟨⟨a, ha_ne⟩, tail⟩)) := by
      rw [isAncestor_iff_isPrefix]
      exact List.prefix_append _ _
    have hc_conf : (isTree_homogeneousTree k).confluent (karyRoot k) x
        (toVertex (⟨⟨a, ha_ne⟩, tail⟩)) = c := by
      refine (isTree_homogeneousTree k).confluent_eq_of_forall fun u ↦ ⟨fun huc ↦
        ⟨(isTree_homogeneousTree k).isAncestor_trans huc hc_anc_x,
          (isTree_homogeneousTree k).isAncestor_trans huc hc_anc_y⟩, fun ⟨hux, huy⟩ ↦ ?_⟩
      rw [isAncestor_iff_isPrefix] at hux huy ⊢
      by_contra hnot
      have hlt : c.1.length < u.1.length := by
        have hlin := (isTree_homogeneousTree k).isAncestor_linear_of_isAncestor
          (isAncestor_iff_isPrefix.mpr hux) hc_anc_x
        rcases hlin with huc | hcu
        · exact absurd (isAncestor_iff_isPrefix.mp huc) hnot
        · have hle := (isAncestor_iff_isPrefix.mp hcu).length_le
          by_cases heq : u.1.length = c.1.length
          · exact absurd (List.IsPrefix.eq_of_length (isAncestor_iff_isPrefix.mp hcu) heq.symm ▸
              List.prefix_rfl) hnot
          · omega
      have hx_d : x.1[d]'(by omega) = u.1[d]'(by rw [hc_len] at hlt; exact hlt) :=
        (List.IsPrefix.getElem hux (by rw [hc_len] at hlt; exact hlt)).symm
      have hy_d : (toVertex (⟨⟨a, ha_ne⟩, tail⟩)).1[d]'(by rw [hy_len]; omega) =
          u.1[d]'(by rw [hc_len] at hlt; exact hlt) :=
        (List.IsPrefix.getElem huy (by rw [hc_len] at hlt; exact hlt)).symm
      have hy_d_eq : (toVertex (⟨⟨a, ha_ne⟩, tail⟩)).1[d]'(by rw [hy_len]; omega) = a.1 := by
        simp [toVertex, hc_len]
      rw [hy_d_eq] at hy_d
      exact ha_ne (Fin.ext (hy_d.trans hx_d.symm))
    have hsum := (isTree_homogeneousTree k).dist_add_two_mul_dist_confluent (karyRoot k) x
      (toVertex (⟨⟨a, ha_ne⟩, tail⟩))
    rw [hc_conf, dist_root_eq_length, dist_root_eq_length, dist_root_eq_length,
      hc_len, hy_len] at hsum
    rw [mem_karySphere_iff]
    simp only [karyTree] at *
    omega
  have hsurj : Set.range toVertex = karyLevel k len ∩ karySphere k x r := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr hdist_toVertex) fun y ⟨hy_lvl, hy_sph⟩ ↦ ?_
    have hm_eq : len + 2 * m = x.1.length + r := by dsimp only [len, d]; omega
    obtain ⟨-, -, hc_x, hc_xy⟩ := confluent_of_mem_karyLevel_mem_karySphere rfl hy_lvl hy_sph hm_eq
    have hc_y_pref : c.1 <+: y.1 := by
      change (takePrefix x d).1 <+: y.1
      dsimp only [d]
      rw [hc_xy, takePrefix_val]
      exact List.take_prefix _ _
    have hy_len : y.1.length = len := mem_karyLevel_iff.mp hy_lvl
    have hd_lt_y : d < y.1.length := by rw [hy_len]; dsimp only [len]; omega
    let a : Fin k := ⟨y.1[d]'hd_lt_y, y.2 d hd_lt_y⟩
    have ha_ne : a ≠ forbidden := by
      intro heq
      have hget_eq : y.1[d]'hd_lt_y = x.1[d]'hxd_lt := congrArg Fin.val heq
      let c' := takePrefix x (d + 1)
      have hc'_x : (isTree_homogeneousTree k).IsAncestor (karyRoot k) c' x :=
        isAncestor_takePrefix x (d + 1)
      have hc'_y : (isTree_homogeneousTree k).IsAncestor (karyRoot k) c' y := by
        rw [isAncestor_iff_isPrefix, List.prefix_iff_getElem]
        refine ⟨by simp [c', takePrefix_val]; omega, fun idx hi ↦ ?_⟩
        have hc'_len : c'.1.length = d + 1 := takePrefix_length_eq x (by omega)
        have hidx_lt : idx < d + 1 := by omega
        by_cases hidx_d : idx < d
        · have hx_p : c.1 <+: x.1 := List.take_prefix d x.1
          have htake : c'.1[idx] = x.1[idx]'(by omega) := List.getElem_take
          rw [htake, ← List.IsPrefix.getElem hc_y_pref (by omega),
            List.IsPrefix.getElem hx_p (by omega)]
        · have hidx_eq : idx = d := by omega
          subst hidx_eq
          simp [c', takePrefix_val, hget_eq]
      have hle := (isTree_homogeneousTree k).vertexLength_le_of_isAncestor
        ((isTree_homogeneousTree k).isAncestor_confluent_iff.mpr ⟨hc'_x, hc'_y⟩)
      rw [vertexLength_def, vertexLength_def, hc_x, dist_root_eq_length, dist_root_eq_length,
        takePrefix_length_eq x (by omega), takePrefix_length_eq x (by omega)] at hle
      omega
    let tail : Fin (r - m - 1) → Fin k := fun t ↦
      ⟨y.1[d + 1 + t.1]'(by rw [hy_len]; dsimp only [len]; omega),
        y.2 (d + 1 + t.1) (by rw [hy_len]; dsimp only [len]; omega)⟩
    refine ⟨⟨⟨a, ha_ne⟩, tail⟩, Subtype.ext (List.ext_getElem
      (by simp [toVertex, hc_len, hy_len, len]; omega) fun idx h1 h2 ↦ ?_)⟩
    by_cases hidx : idx < d
    · dsimp only [toVertex]
      rw [List.getElem_append_left (by rw [hc_len]; exact hidx)]
      exact List.IsPrefix.getElem hc_y_pref (by omega)
    · rcases eq_or_lt_of_le (show d ≤ idx by omega) with rfl | hgt
      · simp [toVertex, hc_len, a]
      · dsimp only [toVertex]
        rw [List.getElem_append_right (by rw [hc_len]; omega)]
        have hs : idx - c.1.length = (idx - d - 1) + 1 := by rw [hc_len]; omega
        simp [hs, tail, show d + 1 + (idx - d - 1) = idx by omega]
  rw [← hsurj, Set.ncard_range_of_injective htoVertex_inj, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin]
  have huniq : Fintype.card { x : Fin k // x = forbidden } = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨forbidden, rfl⟩, fun ⟨z, hz⟩ ↦ Subtype.ext hz⟩
  rw [huniq]

/-- For `m = 0`, `karyLevel k (x.1.length + r) ∩ karySphere k x r` has cardinality `k ^ r`. -/
private lemma ncard_karyLevel_inter_karySphere_zero {k r : ℕ} (x : KaryTreeVertex k) :
    (karyLevel k (x.1.length + r) ∩ karySphere k x r).ncard = k ^ r := by
  let σ := Fin r → Fin k
  let toVertex : σ → KaryTreeVertex k := fun tail ↦
    ⟨x.1 ++ List.ofFn (fun t ↦ (tail t).1), fun idx hi ↦ by
      rw [List.length_append, List.length_ofFn] at hi
      by_cases h1 : idx < x.1.length
      · rw [List.getElem_append_left h1]; exact x.2 idx h1
      · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
        exact (tail ⟨idx - x.1.length, by omega⟩).2⟩
  have htoVertex_inj : Function.Injective toVertex := by
    intro t₁ t₂ heq
    have hlist := List.append_cancel_left (congrArg Subtype.val heq)
    funext idx
    have hget : (List.ofFn fun t ↦ (t₁ t).1)[idx.1]'(by simp) =
        (List.ofFn fun t ↦ (t₂ t).1)[idx.1]'(by simp) := by
      simp only [hlist]
    simp only [List.getElem_ofFn] at hget
    exact Fin.ext hget
  have hdist_toVertex : ∀ tail : σ,
      toVertex tail ∈ karyLevel k (x.1.length + r) ∩ karySphere k x r := fun tail ↦ by
    have hy_len : (toVertex tail).1.length = x.1.length + r := by simp [toVertex]
    refine ⟨hy_len, ?_⟩
    have hx_anc : (isTree_homogeneousTree k).IsAncestor (karyRoot k) x (toVertex tail) := by
      rw [isAncestor_iff_isPrefix]; exact List.prefix_append _ _
    have hadd := (isTree_homogeneousTree k).isAncestor_iff_dist_add_dist_eq.mp hx_anc
    rw [dist_root_eq_length, dist_root_eq_length, hy_len] at hadd
    rw [mem_karySphere_iff]
    simp only [karyTree] at *
    omega
  have hsurj : Set.range toVertex = karyLevel k (x.1.length + r) ∩ karySphere k x r := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr hdist_toVertex) fun y ⟨hy_lvl, hy_sph⟩ ↦ ?_
    obtain ⟨-, -, hc_x, hc_xy⟩ :=
      confluent_of_mem_karyLevel_mem_karySphere (m := 0) rfl hy_lvl hy_sph rfl
    have hx_pref : x.1 <+: y.1 := by
      have htx : takePrefix x (x.1.length - 0) = x := Subtype.ext (by simp [takePrefix_val])
      rw [htx] at hc_xy
      rw [hc_xy, takePrefix_val]
      exact List.take_prefix _ _
    have hy_len : y.1.length = x.1.length + r := mem_karyLevel_iff.mp hy_lvl
    let tail : Fin r → Fin k := fun t ↦
      ⟨y.1[x.1.length + t.1]'(by rw [hy_len]; omega),
        y.2 (x.1.length + t.1) (by rw [hy_len]; omega)⟩
    refine ⟨tail, Subtype.ext (List.ext_getElem (by simp [toVertex, hy_len]) fun idx h1 h2 ↦ ?_)⟩
    by_cases hidx : idx < x.1.length
    · dsimp only [toVertex]; rw [List.getElem_append_left hidx]
      exact List.IsPrefix.getElem hx_pref hidx
    · dsimp only [toVertex]; rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      simp [tail, show x.1.length + (idx - x.1.length) = idx by omega]
  rw [← hsurj, Set.ncard_range_of_injective htoVertex_inj, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For `1 ≤ r ≤ x.1.length` and `m = r`, `karyLevel k (x.1.length - r) ∩ karySphere k x r` is
the singleton `{takePrefix x (x.1.length - r)}`. -/
private lemma ncard_karyLevel_inter_karySphere_eq_one {k r : ℕ} (x : KaryTreeVertex k)
    (hr : r ≤ x.1.length) :
    (karyLevel k (x.1.length - r) ∩ karySphere k x r).ncard = 1 := by
  have hset : karyLevel k (x.1.length - r) ∩ karySphere k x r =
      {takePrefix x (x.1.length - r)} := by
    ext y
    constructor
    · rintro ⟨hy_lvl, hy_sph⟩
      have hm : (x.1.length - r) + 2 * r = x.1.length + r := by omega
      obtain ⟨-, -, -, hpref⟩ := confluent_of_mem_karyLevel_mem_karySphere rfl hy_lvl hy_sph hm
      have hylen : y.1.length = x.1.length - r := mem_karyLevel_iff.mp hy_lvl
      have hty : takePrefix y (x.1.length - r) = y := Subtype.ext (by simp [takePrefix_val, hylen])
      exact Set.mem_singleton_iff.mpr (hpref.trans hty).symm
    · rintro rfl
      refine ⟨takePrefix_length_eq x (by omega), ?_⟩
      have hanc := isAncestor_takePrefix x (x.1.length - r)
      have hadd := (isTree_homogeneousTree k).isAncestor_iff_dist_add_dist_eq.mp hanc
      rw [dist_root_eq_length, dist_root_eq_length, takePrefix_length_eq x (by omega),
        SimpleGraph.dist_comm] at hadd
      rw [mem_karySphere_iff]
      simp only [karyTree] at *
      omega
  rw [hset, Set.ncard_singleton]

private lemma ncard_biUnion_finset {α : Type*} (s : Finset ℕ) (S : ℕ → Set α)
    (hdisj : Set.PairwiseDisjoint (s : Set ℕ) S) (hfin : ∀ m ∈ s, (S m).Finite) :
    (⋃ m ∈ s, S m).ncard = ∑ m ∈ s, (S m).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hunion : (⋃ m ∈ insert a s, S m) = S a ∪ ⋃ m ∈ s, S m := by
      ext x; simp
    have hda : Disjoint (S a) (⋃ m ∈ s, S m) := by
      rw [Set.disjoint_left]
      intro y hya hyU
      rcases Set.mem_iUnion₂.mp hyU with ⟨m, hm, hym⟩
      have hne : a ≠ m := fun h ↦ has (h ▸ hm)
      exact Set.disjoint_left.mp
        (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) hne) hya hym
    have hfinU : (⋃ m ∈ s, S m).Finite :=
      s.finite_toSet.biUnion fun m hm ↦ hfin m (Finset.mem_insert_of_mem hm)
    rw [hunion, Set.ncard_union_eq hda (hfin a (Finset.mem_insert_self a s)) hfinU,
      Finset.sum_insert has, ih]
    · exact hdisj.subset fun m hm ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)
    · exact fun m hm ↦ hfin m (Finset.mem_insert_of_mem hm)

private lemma sum_pred_pow_eq (k n : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Ico 1 n, (k - 1) * k ^ (n - 1 - m) =
      if n ≤ 1 then 0 else k ^ (n - 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hico : Finset.Ico 1 (m + 2) = insert 1 (Finset.Ico 2 (m + 2)) := by
        ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hshift : ∑ a ∈ Finset.Ico 2 (m + 2), (k - 1) * k ^ (m + 1 - a) =
          ∑ b ∈ Finset.Ico 1 (m + 1), (k - 1) * k ^ (m - b) := by
        refine Finset.sum_bij (fun a _ ↦ a - 1) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
          (fun b hb ↦ ⟨b + 1, ?_, ?_⟩) (fun a ha ↦ ?_)
        · simp only [Finset.mem_Ico] at ha ⊢; omega
        · simp only [Finset.mem_Ico] at ha₁ ha₂; omega
        · simp only [Finset.mem_Ico] at hb ⊢; omega
        · simp only [Finset.mem_Ico] at hb; omega
        · congr 2; simp only [Finset.mem_Ico] at ha; omega
      simp only [Nat.add_sub_cancel]
      rw [hico, Finset.sum_insert (by simp), hshift]
      have ih' := ih
      simp only [Nat.add_sub_cancel] at ih'
      rw [ih']
      cases m with
      | zero => simp
      | succ t =>
        simp only [show ¬(t + 2 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
        have hpos : 1 ≤ k ^ (t + 1) := Nat.one_le_pow _ _ hk
        have hmul : (k - 1) * k ^ (t + 1) = k ^ (t + 2) - k ^ (t + 1) := by
          rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
        have hlepow : k ^ (t + 1) ≤ k ^ (t + 2) := Nat.pow_le_pow_right hk (by omega)
        rw [hmul, Nat.sub_add_sub_cancel hlepow hpos]
        simp [show ¬(t + 1 + 1 + 1 ≤ 1) by omega]

private lemma sum_Icc_pred_pow_eq {k r j : ℕ} (hk : 1 ≤ k) (hjr : j < r) :
    ∑ m ∈ Finset.Icc 1 j, (k - 1) * k ^ (r - 1 - m) = k ^ (r - 1) - k ^ (r - 1 - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    have hpow : (k - 1) * k ^ (r - 1 - (j + 1)) = k ^ (r - 1 - j) - k ^ (r - 1 - (j + 1)) := by
      rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
      congr 2; omega
    have hle1 : k ^ (r - 1 - (j + 1)) ≤ k ^ (r - 1 - j) :=
      Nat.pow_le_pow_right hk (by omega)
    have hle2 : k ^ (r - 1 - j) ≤ k ^ (r - 1) :=
      Nat.pow_le_pow_right hk (by omega)
    omega

/-- Exact sphere cardinality in $\mathcal{T}^k$ (`k ≥ 1`, `r ≥ 1`):
$|S(x, r)| = k^r + k^{r-1}$ if $r \le |x|$, and $|S(x, r)| = k^r + k^{r-1} - k^{r-1-|x|}$
if $|x| < r$. -/
theorem ncard_karySphere_eq {k r : ℕ} (hk : 1 ≤ k) (x : KaryTreeVertex k) (hr : 1 ≤ r) :
    (karySphere k x r).ncard =
      if r ≤ x.1.length then k ^ r + k ^ (r - 1)
      else k ^ r + k ^ (r - 1) - k ^ (r - 1 - x.1.length) := by
  let S : ℕ → Set (KaryTreeVertex k) := fun m ↦
    karyLevel k ((x.1.length - m) + (r - m)) ∩ karySphere k x r
  have hpart : karySphere k x r = ⋃ m ∈ Finset.range (min r x.1.length + 1), S m :=
    Set.Subset.antisymm (karySphere_subset_biUnion_level x r)
      (Set.iUnion₂_subset fun _ _ _ hy ↦ hy.2)
  have hdisj : Set.PairwiseDisjoint (Finset.range (min r x.1.length + 1) : Set ℕ) S := by
    intro m₁ hm₁ m₂ hm₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hlen₁ := mem_karyLevel_iff.mp hy₁.1
    have hlen₂ := mem_karyLevel_iff.mp hy₂.1
    simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    omega
  have hfin_set : ∀ m ∈ Finset.range (min r x.1.length + 1), (S m).Finite :=
    fun m _ ↦ (finite_karySphere k x r).subset Set.inter_subset_right
  have hncard_sum : (karySphere k x r).ncard =
      ∑ m ∈ Finset.range (min r x.1.length + 1), (S m).ncard := by
    rw [hpart, ncard_biUnion_finset _ S hdisj hfin_set]
  rw [hncard_sum, Finset.sum_range_succ']
  have h0 : (S 0).ncard = k ^ r := by
    simpa [S] using ncard_karyLevel_inter_karySphere_zero x
  have hshift : ∑ m ∈ Finset.range (min r x.1.length), (S (m + 1)).ncard =
      ∑ m ∈ Finset.Icc 1 (min r x.1.length), (S m).ncard := by
    refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_Icc] at hb; omega
  rw [h0, hshift, add_comm _ (k ^ r)]
  split_ifs with hrj
  · rw [Nat.min_eq_left hrj]
    have hsplit : ∑ m ∈ Finset.Icc 1 r, (S m).ncard =
        (∑ m ∈ Finset.Ico 1 r, (S m).ncard) + (S r).ncard := by
      rw [← Finset.sum_Ico_succ_top hr]
      rfl
    have hr_one : (S r).ncard = 1 := by
      simpa [S, Nat.sub_self, add_zero] using ncard_karyLevel_inter_karySphere_eq_one x hrj
    have hlt_sum : ∑ m ∈ Finset.Ico 1 r, (S m).ncard =
        ∑ m ∈ Finset.Ico 1 r, (k - 1) * k ^ (r - 1 - m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      simpa [S, Nat.sub_sub, add_comm 1 m] using
        ncard_karyLevel_inter_karySphere_lt x hm.1 hm.2 (hm.2.le.trans hrj)
    rw [hsplit, hlt_sum, hr_one, sum_pred_pow_eq k r hk]
    rcases eq_or_lt_of_le hr with rfl | hr1
    · simp
    · simp only [show ¬(r ≤ 1) by omega, ↓reduceIte]
      have hpos : 1 ≤ k ^ (r - 1) := Nat.one_le_pow _ _ hk
      omega
  · have hjr : x.1.length < r := Nat.lt_of_not_le hrj
    rw [Nat.min_eq_right hjr.le]
    have hlt_sum : ∑ m ∈ Finset.Icc 1 x.1.length, (S m).ncard =
        ∑ m ∈ Finset.Icc 1 x.1.length, (k - 1) * k ^ (r - 1 - m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Icc] at hm
      simpa [S, Nat.sub_sub, add_comm 1 m] using
        ncard_karyLevel_inter_karySphere_lt x hm.1 (hm.2.trans_lt hjr) hm.2
    rw [hlt_sum, sum_Icc_pred_pow_eq hk hjr]
    have hle : k ^ (r - 1 - x.1.length) ≤ k ^ (r - 1) :=
      Nat.pow_le_pow_right hk (Nat.sub_le _ _)
    omega

/-- Sphere lower bound: $k^r \le |S(x, r)|$ for all $k \ge 1$,
$x \in \mathcal{T}^k$, and $r \in \mathbb{N}_0$. -/
theorem pow_le_ncard_karySphere {k : ℕ} (hk : 1 ≤ k) (x : KaryTreeVertex k) (r : ℕ) :
    k ^ r ≤ (karySphere k x r).ncard := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [karySphere_zero]
  · rw [ncard_karySphere_eq hk x hr]
    have hle : k ^ (r - 1 - x.1.length) ≤ k ^ (r - 1) := Nat.pow_le_pow_right hk (Nat.sub_le _ _)
    split_ifs <;> omega

/-- Sphere upper bound: $|S(x, r)| \le 2 k^r$ for all $k \ge 1$,
$x \in \mathcal{T}^k$, and $r \in \mathbb{N}_0$. -/
theorem ncard_karySphere_le {k : ℕ} (hk : 1 ≤ k) (x : KaryTreeVertex k) (r : ℕ) :
    (karySphere k x r).ncard ≤ 2 * k ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [karySphere_zero]
  · rw [ncard_karySphere_eq hk x hr]
    have h1 : k ^ (r - 1) ≤ k ^ r := Nat.pow_le_pow_right hk (Nat.sub_le _ _)
    split_ifs <;> omega

private lemma int_sphere_ball_ineq (k C E : ℤ) (hk : 2 ≤ k) (hE0 : 0 ≤ E) (hEC : E ≤ C) :
    (k * (k * C) - 1) + (k * C - 1) ≤
      (k * E - 1) + 2 * ((k * (k * C) - k * C) + (k * C - C) - (k * E - E)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show (0 : ℤ) ≤ (k + 1) * C - E by nlinarith)]

/-- Ball-to-sphere volume bound: $|B(x, r)| \le 2 |S(x, r)|$ for all $k \ge 2$,
$x \in \mathcal{T}^k$, and $r \in \mathbb{N}_0$. -/
theorem ncard_karyBall_le_two_mul_ncard_karySphere {k : ℕ} (hk : 2 ≤ k) (x : KaryTreeVertex k)
    (r : ℕ) : (karyBall k x r).ncard ≤ 2 * (karySphere k x r).ncard := by
  have hk1 : 1 ≤ k := by omega
  have hpart : (karyBall k x r).ncard = ∑ s ∈ Finset.range (r + 1), (karySphere k x s).ncard := by
    rw [karyBall_eq_biUnion_karySphere, ncard_biUnion_finset]
    · exact (pairwiseDisjoint_karySphere k x).subset (Set.subset_univ _)
    · exact fun s _ ↦ finite_karySphere k x s
  rw [hpart, Finset.sum_range_succ']
  have h0 : (karySphere k x 0).ncard = 1 := by simp [karySphere_zero]
  rw [h0]
  have hgeo_le : ∀ n : ℕ, (k - 1) * (∑ s ∈ Finset.range n, k ^ s) = k ^ n - 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ k ^ n := Nat.one_le_pow _ _ hk1
      have hle : k ^ n ≤ k ^ (n + 1) := Nat.pow_le_pow_right hk1 (Nat.le_succ n)
      have hmul : (k - 1) * k ^ n = k ^ (n + 1) - k ^ n := by
        rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
      rw [hmul]; omega
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [karySphere_zero]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr0)
    have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
    have hshift : ∑ s ∈ Finset.range (r + 1), (karySphere k x (s + 1)).ncard =
        ∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k x s).ncard := by
      refine Finset.sum_bij (fun s _ ↦ s + 1) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega
      · simp only [Finset.mem_Icc] at hb; omega
    rw [hshift]
    have hsum_le : ∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k x s).ncard ≤
        ∑ s ∈ Finset.Icc 1 (r + 1), (k ^ s + k ^ (s - 1)) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      simp only [Finset.mem_Icc] at hs
      rw [ncard_karySphere_eq hk1 x hs.1]
      split_ifs <;> omega
    rcases le_or_gt (r + 1) x.1.length with hle | hgt
    · have hsum_split : ∑ s ∈ Finset.Icc 1 (r + 1), (k ^ s + k ^ (s - 1)) =
          (∑ s ∈ Finset.range (r + 2), k ^ s - 1) + ∑ s ∈ Finset.range (r + 1), k ^ s := by
        rw [Finset.sum_add_distrib]
        have ha : ∑ s ∈ Finset.Icc 1 (r + 1), k ^ s = ∑ s ∈ Finset.range (r + 2), k ^ s - 1 := by
          rw [Finset.sum_range_succ']
          have hsh :
              ∑ s ∈ Finset.range (r + 1), k ^ (s + 1) = ∑ s ∈ Finset.Icc 1 (r + 1), k ^ s := by
            refine Finset.sum_bij (fun s _ ↦ s + 1) (fun s hs ↦ ?_)
              (fun _ _ _ _ h ↦ by omega) (fun b hb ↦ ⟨b - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
            · simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega
            · simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega
            · simp only [Finset.mem_Icc] at hb; omega
          rw [hsh, pow_zero, Nat.add_sub_cancel]
        have hb : ∑ s ∈ Finset.Icc 1 (r + 1), k ^ (s - 1) =
            ∑ s ∈ Finset.range (r + 1), k ^ s := by
          refine Finset.sum_bij (fun s _ ↦ s - 1) (fun s hs ↦ ?_)
            (fun a ha b hb h ↦ ?_) (fun b hb ↦ ⟨b + 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
          · simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
          · simp only [Finset.mem_Icc] at ha hb; omega
          · simp only [Finset.mem_range] at hb; simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_range] at hb; omega
        rw [ha, hb]
      have hmul_lhs : (k - 1) * (∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k x s).ncard + 1) ≤
          (k ^ (r + 2) - 1) + (k ^ (r + 1) - 1) := by
        calc (k - 1) * (∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k x s).ncard + 1)
            ≤ (k - 1) * (∑ s ∈ Finset.Icc 1 (r + 1), (k ^ s + k ^ (s - 1)) + 1) := by gcongr
          _ = (k - 1) *
                (∑ s ∈ Finset.range (r + 2), k ^ s + ∑ s ∈ Finset.range (r + 1), k ^ s) := by
              rw [hsum_split]
              have h1 : 1 ≤ ∑ s ∈ Finset.range (r + 2), k ^ s := by
                rw [Finset.sum_range_succ', pow_zero]; omega
              congr 1; omega
          _ = (k ^ (r + 2) - 1) + (k ^ (r + 1) - 1) := by
              rw [mul_add, hgeo_le (r + 2), hgeo_le (r + 1)]
      have hmul_rhs : (k - 1) * (2 * (karySphere k x (r + 1)).ncard) =
          2 * ((k - 1) * k ^ (r + 1) + (k - 1) * k ^ r) := by
        rw [ncard_karySphere_eq hk1 x hr1]
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel]; ring
      have hdiff : (k ^ (r + 2) - 1) + (k ^ (r + 1) - 1) ≤
          2 * ((k - 1) * k ^ (r + 1) + (k - 1) * k ^ r) := by
        have hp1 : 1 ≤ k ^ (r + 2) := Nat.one_le_pow _ _ hk1
        have hp2 : 1 ≤ k ^ (r + 1) := Nat.one_le_pow _ _ hk1
        have hm1 : (k - 1) * k ^ (r + 1) = k ^ (r + 2) - k ^ (r + 1) := by
          rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
        have hm2 : (k - 1) * k ^ r = k ^ (r + 1) - k ^ r := by
          rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
        have hle_k : 2 * k ^ r ≤ k ^ (r + 1) :=
          (Nat.mul_le_mul_right (k ^ r) hk).trans_eq (pow_succ' k r).symm
        have hk2 : 2 * k ^ (r + 1) ≤ k ^ (r + 2) :=
          (Nat.mul_le_mul_right (k ^ (r + 1)) hk).trans_eq (pow_succ' k (r + 1)).symm
        have hk2' : k ^ (r + 1) ≤ k ^ (r + 2) := Nat.pow_le_pow_right hk1 (by omega)
        have hkr : k ^ r ≤ k ^ (r + 1) := Nat.pow_le_pow_right hk1 (by omega)
        rw [hm1, hm2]
        omega
      exact Nat.le_of_mul_le_mul_left (hmul_lhs.trans (hdiff.trans_eq hmul_rhs.symm)) (by omega)
    · cases hlen : x.1.length with
      | zero =>
        have hroot : x = karyRoot k := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
        subst hroot
        have hsph : ∀ s : ℕ, (karySphere k (karyRoot k) s).ncard = k ^ s := fun s ↦ by
          cases s with
          | zero => simp [karySphere_zero]
          | succ s =>
            rw [ncard_karySphere_eq hk1 _ (Nat.succ_pos s)]
            simp
        have hsum_root : ∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k (karyRoot k) s).ncard + 1 =
            ∑ s ∈ Finset.range (r + 2), k ^ s := by
          rw [Finset.sum_range_succ']
          have hsh : ∑ s ∈ Finset.range (r + 1), k ^ (s + 1) =
              ∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k (karyRoot k) s).ncard := by
            refine Finset.sum_bij (fun s _ ↦ s + 1) (fun s hs ↦ ?_)
              (fun _ _ _ _ h ↦ by omega) (fun b hb ↦ ⟨b - 1, ?_, ?_⟩)
              (fun s _ ↦ (hsph (s + 1)).symm)
            · simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega
            · simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega
            · simp only [Finset.mem_Icc] at hb; omega
          rw [hsh, pow_zero]
        rw [hsum_root, hsph (r + 1)]
        have hmul_lhs :
            (k - 1) * ∑ s ∈ Finset.range (r + 2), k ^ s = k ^ (r + 2) - 1 := hgeo_le (r + 2)
        have hmul_rhs : (k - 1) * (2 * k ^ (r + 1)) = 2 * (k ^ (r + 2) - k ^ (r + 1)) := by
          rw [mul_left_comm, Nat.sub_mul, Nat.one_mul, ← pow_succ']
        have hk2 : 2 * k ^ (r + 1) ≤ k ^ (r + 2) :=
          (Nat.mul_le_mul_right (k ^ (r + 1)) hk).trans_eq (pow_succ' k (r + 1)).symm
        have hp1 : 1 ≤ k ^ (r + 2) := Nat.one_le_pow _ _ hk1
        have hineq : (k - 1) * ∑ s ∈ Finset.range (r + 2), k ^ s ≤
            (k - 1) * (2 * k ^ (r + 1)) := by
          rw [hmul_lhs, hmul_rhs]; omega
        exact Nat.le_of_mul_le_mul_left hineq (by omega)
      | succ j0 =>
        have hj_pos : 1 ≤ x.1.length := by omega
        have hsplit_j : Finset.Icc 1 (r + 1) =
            Finset.Icc 1 x.1.length ∪ Finset.Icc (x.1.length + 1) (r + 1) := by
          ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj_j :
            Disjoint (Finset.Icc 1 x.1.length) (Finset.Icc (x.1.length + 1) (r + 1)) := by
          rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsum1 : ∑ s ∈ Finset.Icc 1 x.1.length, (karySphere k x s).ncard =
            ∑ s ∈ Finset.Icc 1 x.1.length, (k ^ s + k ^ (s - 1)) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [Finset.mem_Icc] at hs
          rw [ncard_karySphere_eq hk1 x hs.1]
          simp only [hs.2, ↓reduceIte]
        have hsum2 : ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1), (karySphere k x s).ncard =
            ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1),
              (k ^ s + k ^ (s - 1) - k ^ (s - 1 - x.1.length)) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [Finset.mem_Icc] at hs
          rw [ncard_karySphere_eq hk1 x (by omega)]
          simp only [show ¬(s ≤ x.1.length) by omega, ↓reduceIte]
        have hterm_le : ∀ s ∈ Finset.Icc (x.1.length + 1) (r + 1),
            k ^ s + k ^ (s - 1) - k ^ (s - 1 - x.1.length) + k ^ (s - 1 - x.1.length) =
              k ^ s + k ^ (s - 1) := fun s hs ↦ by
          simp only [Finset.mem_Icc] at hs
          exact Nat.sub_add_cancel (Nat.le_trans (Nat.pow_le_pow_right hk1 (Nat.sub_le _ _))
            (Nat.le_add_left _ _))
        have hadd_cancel :
            ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1),
                (k ^ s + k ^ (s - 1) - k ^ (s - 1 - x.1.length)) +
              ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1), k ^ (s - 1 - x.1.length) =
            ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1), (k ^ s + k ^ (s - 1)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hterm_le
        have htail_eq : ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1), k ^ (s - 1 - x.1.length) =
            ∑ t ∈ Finset.range (r + 1 - x.1.length), k ^ t := by
          refine Finset.sum_bij (fun s _ ↦ s - 1 - x.1.length)
            (fun s hs ↦ ?_) (fun a ha b hb h ↦ ?_) (fun t ht ↦ ⟨t + x.1.length + 1, ?_, ?_⟩)
            (fun _ _ ↦ rfl)
          · simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
          · simp only [Finset.mem_Icc] at ha hb; omega
          · simp only [Finset.mem_range] at ht; simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_range] at ht; omega
        have hall_eq : ∑ s ∈ Finset.Icc 1 (r + 1), (k ^ s + k ^ (s - 1)) + 1 =
            ∑ s ∈ Finset.range (r + 2), k ^ s + ∑ s ∈ Finset.range (r + 1), k ^ s := by
          have ha : ∑ s ∈ Finset.Icc 1 (r + 1), k ^ s + 1 =
              ∑ s ∈ Finset.range (r + 2), k ^ s := by
            rw [Finset.sum_range_succ']
            have hsh :
                ∑ s ∈ Finset.range (r + 1), k ^ (s + 1) = ∑ s ∈ Finset.Icc 1 (r + 1), k ^ s := by
              refine Finset.sum_bij (fun s _ ↦ s + 1) (fun s hs ↦ ?_)
                (fun _ _ _ _ h ↦ by omega) (fun b hb ↦ ⟨b - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
              · simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega
              · simp only [Finset.mem_Icc] at hb; simp only [Finset.mem_range]; omega
              · simp only [Finset.mem_Icc] at hb; omega
            rw [hsh, pow_zero]
          have hb : ∑ s ∈ Finset.Icc 1 (r + 1), k ^ (s - 1) =
              ∑ s ∈ Finset.range (r + 1), k ^ s := by
            refine Finset.sum_bij (fun s _ ↦ s - 1) (fun s hs ↦ ?_)
              (fun a ha b hb h ↦ ?_) (fun b hb ↦ ⟨b + 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
            · simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
            · simp only [Finset.mem_Icc] at ha hb; omega
            · simp only [Finset.mem_range] at hb; simp only [Finset.mem_Icc]; omega
            · simp only [Finset.mem_range] at hb; omega
          rw [Finset.sum_add_distrib, ← hb, ← ha]
          omega
        have hlhs_mul : (k - 1) * (∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k x s).ncard + 1) +
            (k ^ (r + 1 - x.1.length) - 1) = (k ^ (r + 2) - 1) + (k ^ (r + 1) - 1) := by
          rw [hsplit_j, Finset.sum_union hdisj_j, hsum1, hsum2, ← hgeo_le (r + 1 - x.1.length),
            ← htail_eq]
          calc (k - 1) * (∑ s ∈ Finset.Icc 1 x.1.length, (k ^ s + k ^ (s - 1)) +
                ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1),
                  (k ^ s + k ^ (s - 1) - k ^ (s - 1 - x.1.length)) + 1) +
                (k - 1) * ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1), k ^ (s - 1 - x.1.length)
              = (k - 1) * (∑ s ∈ Finset.Icc 1 x.1.length, (k ^ s + k ^ (s - 1)) +
                  (∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1),
                    (k ^ s + k ^ (s - 1) - k ^ (s - 1 - x.1.length)) +
                    ∑ s ∈ Finset.Icc (x.1.length + 1) (r + 1), k ^ (s - 1 - x.1.length)) + 1) := by
                ring
            _ = (k - 1) * (∑ s ∈ Finset.Icc 1 (r + 1), (k ^ s + k ^ (s - 1)) + 1) := by
                rw [hadd_cancel, hsplit_j, Finset.sum_union hdisj_j]
            _ = (k - 1) *
                  (∑ s ∈ Finset.range (r + 2), k ^ s + ∑ s ∈ Finset.range (r + 1), k ^ s) := by
                rw [hall_eq]
            _ = (k ^ (r + 2) - 1) + (k ^ (r + 1) - 1) := by
                rw [mul_add, hgeo_le (r + 2), hgeo_le (r + 1)]
        have hrhs_mul : (k - 1) * (2 * (karySphere k x (r + 1)).ncard) =
            2 * ((k - 1) * k ^ (r + 1) + (k - 1) * k ^ r -
              (k - 1) * k ^ (r - x.1.length)) := by
          rw [ncard_karySphere_eq hk1 x hr1]
          simp only [show ¬(r + 1 ≤ x.1.length) by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [mul_left_comm, Nat.mul_sub, mul_add]
        have hm1 : (k - 1) * k ^ (r + 1) = k ^ (r + 2) - k ^ (r + 1) := by
          rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
        have hm2 : (k - 1) * k ^ r = k ^ (r + 1) - k ^ r := by
          rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
        have hm3 : (k - 1) * k ^ (r - x.1.length) =
            k ^ (r + 1 - x.1.length) - k ^ (r - x.1.length) := by
          rw [Nat.sub_mul, Nat.one_mul, ← pow_succ']
          congr 2; omega
        have hp1 : 1 ≤ k ^ (r + 2) := Nat.one_le_pow _ _ hk1
        have hp2 : 1 ≤ k ^ (r + 1) := Nat.one_le_pow _ _ hk1
        have hp3 : 1 ≤ k ^ (r + 1 - x.1.length) := Nat.one_le_pow _ _ hk1
        have hk2 : 2 * k ^ (r + 1) ≤ k ^ (r + 2) :=
          (Nat.mul_le_mul_right (k ^ (r + 1)) hk).trans_eq (pow_succ' k (r + 1)).symm
        have hk2' : k ^ (r + 1) ≤ k ^ (r + 2) := Nat.pow_le_pow_right hk1 (by omega)
        have hkr : k ^ r ≤ k ^ (r + 1) := Nat.pow_le_pow_right hk1 (by omega)
        have hle_k : 2 * k ^ r ≤ k ^ (r + 1) :=
          (Nat.mul_le_mul_right (k ^ r) hk).trans_eq (pow_succ' k r).symm
        have hle_j : 2 * k ^ (r - x.1.length) ≤ k ^ (r + 1 - x.1.length) := by
          have : r + 1 - x.1.length = (r - x.1.length) + 1 := by omega
          rw [this]
          exact (Nat.mul_le_mul_right (k ^ (r - x.1.length)) hk).trans_eq
            (pow_succ' k (r - x.1.length)).symm
        have hsub_j : k ^ (r + 1 - x.1.length) ≤ k ^ r :=
          Nat.pow_le_pow_right hk1 (by omega)
        have hsub_j' : k ^ (r - x.1.length) ≤ k ^ (r + 1 - x.1.length) :=
          Nat.pow_le_pow_right hk1 (by omega)
        have hA : k ^ (r + 2) = k * k ^ (r + 1) := pow_succ' k (r + 1)
        have hB : k ^ (r + 1) = k * k ^ r := pow_succ' k r
        have hD : k ^ (r + 1 - x.1.length) = k * k ^ (r - x.1.length) := by
          have : r + 1 - x.1.length = (r - x.1.length) + 1 := by omega
          rw [this, pow_succ']
        have hEr : k ^ (r - x.1.length) ≤ k ^ r := Nat.pow_le_pow_right hk1 (Nat.sub_le _ _)
        have hineq_z :
            ((k ^ (r + 2) - 1 : ℕ) : ℤ) + ((k ^ (r + 1) - 1 : ℕ) : ℤ) ≤
              ((k ^ (r + 1 - x.1.length) - 1 : ℕ) : ℤ) +
                2 * (((k ^ (r + 2) - k ^ (r + 1) : ℕ) : ℤ) +
                  ((k ^ (r + 1) - k ^ r : ℕ) : ℤ) -
                  ((k ^ (r + 1 - x.1.length) - k ^ (r - x.1.length) : ℕ) : ℤ)) := by
          rw [Nat.cast_sub hp1, Nat.cast_sub hp2, Nat.cast_sub hp3, Nat.cast_sub hk2',
            Nat.cast_sub hkr, Nat.cast_sub hsub_j']
          push_cast
          have hzA : (k : ℤ) ^ (r + 2) = (k : ℤ) * (k : ℤ) ^ (r + 1) := by exact_mod_cast hA
          have hzB : (k : ℤ) ^ (r + 1) = (k : ℤ) * (k : ℤ) ^ r := by exact_mod_cast hB
          have hzD : (k : ℤ) ^ (r + 1 - x.1.length) =
              (k : ℤ) * (k : ℤ) ^ (r - x.1.length) := by exact_mod_cast hD
          rw [hzA, hzB, hzD]
          exact int_sphere_ball_ineq k ((k : ℤ) ^ r) ((k : ℤ) ^ (r - x.1.length))
            (by exact_mod_cast hk) (by positivity) (by exact_mod_cast hEr)
        have hsub_le2 : k ^ (r + 1 - x.1.length) - k ^ (r - x.1.length) ≤
            k ^ (r + 2) - k ^ (r + 1) + (k ^ (r + 1) - k ^ r) := by
          calc k ^ (r + 1 - x.1.length) - k ^ (r - x.1.length)
              ≤ k ^ (r + 1 - x.1.length) := Nat.sub_le _ _
            _ ≤ k ^ r := hsub_j
            _ ≤ 2 * k ^ r - k ^ r := by omega
            _ ≤ k ^ (r + 1) - k ^ r := Nat.sub_le_sub_right hle_k _
            _ ≤ _ := Nat.le_add_left _ _
        have hineq : (k ^ (r + 2) - 1) + (k ^ (r + 1) - 1) ≤
            (k ^ (r + 1 - x.1.length) - 1) + 2 * ((k - 1) * k ^ (r + 1) + (k - 1) * k ^ r -
              (k - 1) * k ^ (r - x.1.length)) := by
          rw [hm1, hm2, hm3]
          zify [hsub_le2]
          exact hineq_z
        have hsum_add :
            (k - 1) * (∑ s ∈ Finset.Icc 1 (r + 1), (karySphere k x s).ncard + 1) +
                (k ^ (r + 1 - x.1.length) - 1) ≤
              (k - 1) * (2 * (karySphere k x (r + 1)).ncard) +
                (k ^ (r + 1 - x.1.length) - 1) := by
          rw [hlhs_mul, hrhs_mul, add_comm _ (k ^ (r + 1 - x.1.length) - 1)]
          exact hineq
        exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hsum_add) (by omega)

end Papers.arxiv_2112_05494
