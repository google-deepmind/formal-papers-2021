module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Geneson, Eunjeong Yi, "The distance-k
   dimension of graphs", arXiv:2106.08303v2, https://arxiv.org/abs/2106.08303. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
/-!
# General Bounds for the Distance-$k$ Dimension of Graphs

Formalization of Sections 1 and 2 of Jesse Geneson and Eunjeong Yi, *The distance-$k$ dimension
of graphs* (`arXiv:2106.08303v2`), on `SimpleGraph` and `PaperLib`'s distance-$k$ metric and
rectangular grid APIs:

* **Section 1** (`main.tex`, lines 131–148): `distKResolvingPair`, `distKCode`, `distToSet`, and
  `isTwin_iff_neighborSet_sdiff`.
* **Section 2** (`main.tex`, lines 150–260): `obs_twin` (Obs. 2.1), `obs_bounds` (Obs. 2.2),
  `obs_diam` (Obs. 2.3), `upper_diam` (Thm. 2.4), `dim_bound2` (Thm. 2.5), `cor_bound1` (Cor. 2.6),
  `max_order_distKDim` (Thm. 2.7, sharp order bound), `ternaryGraph` /
  `ternary_construction_distTwoDim` (Rem. 2.8), `subgraph_distKDim_ratio_unbounded` (Cor. 2.9),
  `dim_grid` (Prop. 2.10), `adim_grid` (Thm. 2.11), and `comp_kdim` (Thm. 2.12).

## Main declarations

`Papers.arxiv_2106_08303.distKResolvingPair`, `distKCode`, `distToSet`, `obs_twin`, `obs_bounds`,
`obs_diam`, `upper_diam`, `dim_bound2`, `cor_bound1`, `max_order_distKDim`,
`ternary_construction_distTwoDim`, `subgraph_distKDim_ratio_unbounded`, `dim_grid`, `adim_grid`,
`comp_kdim`.

## Formalization Notes

In Remark 2.8 (`main.tex`, lines 230–232, `arXiv:2106.08303v2`), the ternary construction of order
$k + 3^k$ satisfies $\dim_2(G) = k$ for $k = 1$ and all $k \ge 3$; for $k = 2$, removing both
$(0, 1)$ and $(1, 0)$ breaks the $2$-paths between $(a_0, b_1)$ and $(a_1, b_0)$, causing $b_0$ and
$c_{(0, 2)}$ to share the distance-$2$ code $(1, 3)$. For $k = 2$, the extremal order
$2 + 3^2 = 11$ with $\dim_2(G) = 2$ is still attained by the construction of Theorem 2.7.
-/
@[expose] public section
namespace Papers.arxiv_2106_08303
open SimpleGraph Finset
/-! ### 1. Section 1 Definitions and Twin Characterization -/
section Definitions
variable {V : Type*}
/-- The set $R_k\{x, y\} = \{z \in V(G) : d_k(x, z) \neq d_k(y, z)\}$ of vertices that
distance-$k$ resolve `x` and `y`. -/
noncomputable def distKResolvingPair (G : SimpleGraph V) (k : ℕ) (x y : V) : Set V :=
  {z : V | G.distK k x z ≠ G.distK k y z}
/-- Definitional expansion of `distKResolvingPair`. -/
theorem distKResolvingPair_def (G : SimpleGraph V) (k : ℕ) (x y : V) :
    distKResolvingPair G k x y = {z : V | G.distK k x z ≠ G.distK k y z} := rfl
@[simp, grind =] theorem mem_distKResolvingPair (G : SimpleGraph V) (k : ℕ) (x y z : V) :
    z ∈ distKResolvingPair G k x y ↔ G.distK k x z ≠ G.distK k y z := Iff.rfl
theorem distKResolvingPair_comm (G : SimpleGraph V) (k : ℕ) (x y : V) :
    distKResolvingPair G k x y = distKResolvingPair G k y x :=
  Set.ext fun z ↦ by simp only [mem_distKResolvingPair, ne_comm]
/-- A vertex subset `S` is a distance-$k$ resolving set of `G` iff `S` intersects
`distKResolvingPair G k x y` for every pair of distinct vertices `x ≠ y`. -/
theorem isDistKResolvingSet_iff_inter_distKResolvingPair_nonempty (G : SimpleGraph V) (k : ℕ)
    (S : Set V) : G.IsDistKResolvingSet k S ↔
      ∀ ⦃x y : V⦄, x ≠ y → (S ∩ distKResolvingPair G k x y).Nonempty := by
  rw [G.isDistKResolvingSet_iff_distK]; refine forall₃_congr fun x y _ ↦ ?_
  simp only [Set.Nonempty, Set.mem_inter_iff, mem_distKResolvingPair, G.distK_comm k x,
    G.distK_comm k y]
/-- The distance-$k$ metric code $r_{k, S}(v) = (d_k(v, u_1), \dots, d_k(v, u_\beta))$ of a vertex
`v` with respect to an indexed tuple `s : Fin β → V`. -/
noncomputable def distKCode (G : SimpleGraph V) (k : ℕ) {β : ℕ} (s : Fin β → V) (v : V) :
    Fin β → ℕ := fun i ↦ G.distK k v (s i)
/-- Definitional expansion of `distKCode`. -/
theorem distKCode_def (G : SimpleGraph V) (k : ℕ) {β : ℕ} (s : Fin β → V) (v : V) :
    distKCode G k s v = fun i ↦ G.distK k v (s i) := rfl
@[simp, grind =] theorem distKCode_apply (G : SimpleGraph V) (k : ℕ) {β : ℕ} (s : Fin β → V)
    (v : V) (i : Fin β) : distKCode G k s v i = G.distK k v (s i) := rfl
/-- Injectivity of the distance-$k$ metric code `distKCode G k s` is equivalent to `Set.range s`
being a distance-$k$ resolving set of `G`. -/
theorem distKCode_injective_iff (G : SimpleGraph V) (k : ℕ) {β : ℕ} (s : Fin β → V) :
    Function.Injective (distKCode G k s) ↔ G.IsDistKResolvingSet k (Set.range s) := by
  rw [G.isDistKResolvingSet_iff_distK]; refine ⟨fun hinj x y hxy ↦ ?_, fun hres x y hcode ↦ ?_⟩
  · by_contra hnot; push Not at hnot; apply hxy; apply hinj; funext i
    rw [distKCode_apply, distKCode_apply, G.distK_comm k x, G.distK_comm k y]
    exact hnot (s i) (Set.mem_range_self i)
  · by_contra hxy; obtain ⟨u, ⟨i, rfl⟩, hdiff⟩ := hres hxy
    apply hdiff; rw [G.distK_comm k (s i) x, G.distK_comm k (s i) y]; exact congrFun hcode i
/-- The distance $d(x, S) = \min\{d(x, y) : y \in S\}$ from a vertex `x` to a subset `S`
(taking the `ℕ` infimum `0` when `S` is empty). -/
noncomputable def distToSet (G : SimpleGraph V) (x : V) (S : Set V) : ℕ :=
  sInf {d : ℕ | ∃ y ∈ S, G.dist x y = d}
/-- Definitional expansion of `distToSet`. -/
theorem distToSet_def (G : SimpleGraph V) (x : V) (S : Set V) :
    distToSet G x S = sInf {d : ℕ | ∃ y ∈ S, G.dist x y = d} := rfl
theorem distToSet_le_dist (G : SimpleGraph V) (x : V) {S : Set V} {y : V} (hy : y ∈ S) :
    distToSet G x S ≤ G.dist x y := Nat.sInf_le ⟨y, hy, rfl⟩
theorem exists_mem_dist_eq_distToSet (G : SimpleGraph V) (x : V) {S : Set V} (hS : S.Nonempty) :
    ∃ y ∈ S, G.dist x y = distToSet G x S :=
  hS.elim fun y hy ↦ Nat.sInf_mem (s := {d : ℕ | ∃ y ∈ S, G.dist x y = d}) ⟨G.dist x y, y, hy, rfl⟩
theorem distToSet_eq_zero_of_mem (G : SimpleGraph V) {x : V} {S : Set V} (hx : x ∈ S) :
    distToSet G x S = 0 := Nat.eq_zero_of_le_zero ((distToSet_le_dist G x hx).trans_eq G.dist_self)
/-- Two distinct vertices `u, w` are twins in `G` iff `N(u) \ {w} = N(w) \ {u}`. -/
theorem isTwin_iff_neighborSet_sdiff (G : SimpleGraph V) (u w : V) :
    G.IsTwin u w ↔ u ≠ w ∧ G.neighborSet u \ {w} = G.neighborSet w \ {u} := by
  rw [G.isTwin_iff_forall_adj_of_ne]
  refine and_congr Iff.rfl ⟨fun h ↦ Set.ext fun z ↦ ?_, fun h z hzu hzw ↦ ?_⟩
  · simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]; by_cases hzu : z = u
    · subst hzu; simp
    · by_cases hzw : z = w
      · subst hzw; simp
      · simp [hzu, hzw, h z hzu hzw]
  · simpa [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hzu, hzw] using Set.ext_iff.mp h z
end Definitions
/-! ### 2. Observations 2.1–2.3 and Diameter Upper Bound (Theorem 2.4) -/
section ObservationsAndDiameterBound
variable {V : Type*}
/-- **Observation 2.1**: If `u` and `w` are twin vertices of `G`, then
(a) `S ∩ {u, w}` is nonempty for every resolving set `S` of `G`, and
(b) `S_k ∩ {u, w}` is nonempty for every distance-`k` resolving set `S_k` of `G`. -/
theorem obs_twin {G : SimpleGraph V} {u w : V} (ht : G.IsTwin u w) (k : ℕ)
    {S Sk : Set V} (hS : G.IsMetricGenerator S) (hSk : G.IsDistKResolvingSet k Sk) :
    (S ∩ {u, w}).Nonempty ∧ (Sk ∩ {u, w}).Nonempty :=
  ⟨hS.inter_pair_nonempty_of_isTwin ht, (ht.exists_mem_of_isDistKResolvingSet hSk).elim
    (fun hu ↦ ⟨u, hu, Or.inl rfl⟩) (fun hw ↦ ⟨w, hw, Or.inr rfl⟩)⟩
/-- **Observation 2.2**: On a finite graph `G`, for `1 ≤ k` and `k' < k`,
(a) `G.metricDim ≤ G.distKDim k ≤ G.distKDim 1`, and
(b) `G.distKDim k ≤ G.distKDim k'`. -/
theorem obs_bounds [Finite V] (G : SimpleGraph V) {k k' : ℕ} (hk : 1 ≤ k) (hk' : k' < k) :
    (G.metricDim ≤ G.distKDim k ∧ G.distKDim k ≤ G.distKDim 1) ∧ G.distKDim k ≤ G.distKDim k' :=
  ⟨⟨G.metricDim_le_distKDim k, G.distKDim_le_distKDim_one hk⟩, G.distKDim_anti hk'.le⟩
/-- **Observation 2.3**: Let `G` be a finite connected graph with diameter `d`.
(a) If `d ∈ {1, 2}`, then `G.distKDim k = G.metricDim` for every `1 ≤ k`.
(b) If `2 ≤ d`, then `G.distKDim k = G.distKDim (d - 1)` and `G.distKDim (d - 1) = G.metricDim`
for every `k ≥ d - 1`. -/
theorem obs_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    ((G.diam = 1 ∨ G.diam = 2) → ∀ k : ℕ, 1 ≤ k → G.distKDim k = G.metricDim) ∧
      (2 ≤ G.diam → ∀ k : ℕ, G.diam - 1 ≤ k →
        G.distKDim k = G.distKDim (G.diam - 1) ∧ G.distKDim (G.diam - 1) = G.metricDim) :=
  ⟨fun hd k hk ↦ hconn.distKDim_eq_metricDim_of_diam_le (by omega), fun hd k hk ↦
    ⟨(hconn.distKDim_eq_metricDim_of_diam_le (by omega)).trans
      (hconn.distKDim_eq_metricDim_of_diam_le (by omega)).symm,
      hconn.distKDim_eq_metricDim_of_diam_le (by omega)⟩⟩
private lemma dist_getVert_eq_of_length_eq_dist {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have h1 : G.dist u (p.getVert i) ≤ i := by
    have ht := dist_le (p.take i); rwa [Walk.take_length, min_eq_left hi] at ht
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := by
    have hd := dist_le (p.drop i); rwa [Walk.drop_length] at hd
  have htri := hconn.dist_triangle (u := u) (v := p.getVert i) (w := v); omega
/-- **Theorem 2.4**: If `G` is a connected finite graph of order `n` and
diameter `d`, then `G.distKDim k ≤ n - min d (k + 1)` for all `k`. -/
theorem upper_diam [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (k : ℕ) :
    G.distKDim k ≤ Fintype.card V - min G.diam (k + 1) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := exists_edist_eq_ediam_of_ne_top (connected_iff_ediam_ne_top.mp hconn)
  have hduv : G.dist u v = G.diam := by rw [diam, ← huv, SimpleGraph.dist]
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hp_diam : p.length = G.diam := hp.trans hduv; let m : ℕ := min G.diam (k + 1)
  have hm_le : m ≤ p.length := by omega
  let pathVerts : Finset V := (Finset.Icc 1 m).image fun i ↦ p.getVert i
  have hinj : Set.InjOn (fun i ↦ p.getVert i) (Finset.Icc 1 m : Set ℕ) := by
    intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have hdi := dist_getVert_eq_of_length_eq_dist hconn hp (i := i) (by omega)
    have hdj := dist_getVert_eq_of_length_eq_dist hconn hp (i := j) (by omega)
    exact hdi.symm.trans ((congrArg (G.dist u) hij).trans hdj)
  have hcard_pv : pathVerts.card = m := by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  let S : Finset V := Finset.univ \ pathVerts
  have hu_mem : u ∈ S := by
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, pathVerts, Finset.mem_image,
      Finset.mem_Icc, not_exists, not_and]
    intro i hi heq; have hdi := dist_getVert_eq_of_length_eq_dist hconn hp (i := i) (by omega)
    rw [heq, G.dist_self] at hdi; omega
  have hgen : G.IsDistKResolvingSet k (S : Set V) := by
    rw [hconn.isDistKResolvingSet_iff_dist]; intro x y hxy; by_cases hxS : x ∈ S
    · refine ⟨x, Finset.mem_coe.mpr hxS, ?_⟩
      have := hconn.pos_dist_of_ne hxy; simp only [G.dist_self, ne_eq]; omega
    · by_cases hyS : y ∈ S
      · refine ⟨y, Finset.mem_coe.mpr hyS, ?_⟩
        have := hconn.pos_dist_of_ne hxy.symm; simp only [G.dist_self, ne_eq]; omega
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (by simpa [S] using hxS : x ∈ pathVerts)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (by simpa [S] using hyS : y ∈ pathVerts)
        rw [Finset.mem_Icc] at hi hj; have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
        refine ⟨u, Finset.mem_coe.mpr hu_mem, ?_⟩
        rw [dist_getVert_eq_of_length_eq_dist hconn hp (by omega),
          dist_getVert_eq_of_length_eq_dist hconn hp (by omega)]; omega
  calc G.distKDim k ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
    _ = Fintype.card V - pathVerts.card := by rw [Finset.card_sdiff]; simp [Finset.card_univ]
    _ = Fintype.card V - m := by rw [hcard_pv]
end ObservationsAndDiameterBound
/-! ### 3. Maximum Order Bounds (Theorems 2.5, 2.7 and Corollary 2.6) -/
section MaximumOrderBounds
private lemma natFloor_two_mul_div_three (d : ℕ) : ⌊2 * (d : ℝ) / 3⌋₊ = 2 * d / 3 := by
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h : (((2 * d / 3) * 3 : ℕ) : ℝ) ≤ (2 * d : ℕ) :=
      Nat.cast_le.mpr (Nat.div_mul_le_self (2 * d) 3)
    push_cast at h ⊢; linarith
  · have h : ((2 * d : ℕ) : ℝ) < ((3 * (2 * d / 3 + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (Nat.lt_mul_div_succ (2 * d) (by decide : 0 < 3))
    push_cast at h; linarith
private lemma natCeil_div_three (d : ℕ) : ⌈(d : ℝ) / 3⌉₊ = (d + 2) / 3 := by
  rcases eq_or_ne d 0 with rfl | hd
  · norm_num
  · rw [Nat.ceil_eq_iff (by omega), lt_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    have h2 : ((((d + 2) / 3 - 1) * 3 : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by omega)
    have h : (d : ℝ) ≤ (((d + 2) / 3 : ℕ) : ℝ) * 3 := by
      exact_mod_cast (by omega : d ≤ (d + 2) / 3 * 3)
    push_cast at h2; exact ⟨by linarith, by linarith⟩
/-- General upper bound on `Fintype.card V` from `G.distKDim j = k` in terms of an
arbitrary truncation threshold `c ≤ j`. -/
private lemma card_le_of_distKDim_eq_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    {j k : ℕ} (hdim : G.distKDim j = k) {c : ℕ} (hc : c ≤ j) :
    Fintype.card V ≤ (j - c + 1) ^ k + k * ∑ i ∈ Finset.Icc 1 (c + 1), (2 * i - 1) ^ (k - 1) := by
  classical
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_distKDim j
  rw [hdim] at hScard; rw [G.isDistKResolvingSet_iff_distK] at hS
  let A : Finset V := Finset.univ.filter fun x ↦ ∀ v ∈ S, c + 1 ≤ G.distK j x v
  let N : V → ℕ → Finset V := fun v i ↦ Finset.univ.filter fun x ↦ G.distK j x v = i
  have huniv : (Finset.univ : Finset V) ⊆
      A ∪ S.biUnion fun v ↦ (Finset.Icc 0 c).biUnion fun i ↦ N v i := by
    intro x _; rw [Finset.mem_union]; by_cases hA : ∀ v ∈ S, c + 1 ≤ G.distK j x v
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hA⟩)
    · push Not at hA; obtain ⟨v, hvS, hlt⟩ := hA
      exact Or.inr (Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_biUnion.mpr
        ⟨G.distK j x v, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩⟩)
  have hcardA : A.card ≤ (j - c + 1) ^ k := by
    let f : A → (S → Finset.Icc (c + 1) (j + 1)) := fun x v ↦ ⟨G.distK j x.1 v.1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_filter.mp x.2).2 v.1 v.2, G.distK_le_add_one j x.1 v.1⟩⟩
    have hfinj : Function.Injective f := by
      intro x y hxy; apply Subtype.ext; by_contra hne; obtain ⟨v, hvS, hdiff⟩ := hS hne; apply hdiff
      rw [G.distK_comm j v x.1, G.distK_comm j v y.1]
      exact congrArg Subtype.val (congrFun hxy ⟨v, hvS⟩)
    calc A.card = Fintype.card A := (Fintype.card_coe A).symm
      _ ≤ Fintype.card (S → Finset.Icc (c + 1) (j + 1)) := Fintype.card_le_of_injective f hfinj
      _ = (Fintype.card (Finset.Icc (c + 1) (j + 1))) ^ S.card := by simp
      _ = (j - c + 1) ^ k := by rw [Fintype.card_coe, Nat.card_Icc, hScard]; congr 1; omega
  have hcardN : ∀ v ∈ S, ∀ i ∈ Finset.Icc 0 c, (N v i).card ≤ (2 * i + 1) ^ (k - 1) := by
    intro v hvS i _
    let B : V → Finset ℕ := fun u ↦ Finset.Icc (G.distK j v u - i) (G.distK j v u + i)
    let g : N v i → (u : S.erase v) → B u.1 := fun x u ↦ by
      have hx_eq : G.distK j x.1 v = i := (Finset.mem_filter.mp x.2).2
      have htri1 := G.distK_triangle j x.1 v u.1; have htri2 := G.distK_triangle j v x.1 u.1
      rw [G.distK_comm j v x.1, hx_eq] at htri2; rw [hx_eq] at htri1
      exact ⟨G.distK j x.1 u.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hginj : Function.Injective g := by
      intro x y hxy; apply Subtype.ext; by_contra hne; obtain ⟨u, huS, hdiff⟩ := hS hne; apply hdiff
      by_cases huv : u = v
      · subst huv; rw [G.distK_comm j u x.1, G.distK_comm j u y.1,
          (Finset.mem_filter.mp x.2).2, (Finset.mem_filter.mp y.2).2]
      · rw [G.distK_comm j u x.1, G.distK_comm j u y.1]
        exact congrArg Subtype.val (congrFun hxy ⟨u, Finset.mem_erase.mpr ⟨huv, huS⟩⟩)
    calc (N v i).card = Fintype.card (N v i) := (Fintype.card_coe (N v i)).symm
      _ ≤ Fintype.card ((u : S.erase v) → B u.1) := Fintype.card_le_of_injective g hginj
      _ = ∏ u : S.erase v, Fintype.card (B u.1) := Fintype.card_pi
      _ ≤ ∏ _u : S.erase v, (2 * i + 1) := Finset.prod_le_prod fun u _ ↦ by
            rw [Fintype.card_coe]; dsimp only [B]; rw [Nat.card_Icc]; omega
      _ = (2 * i + 1) ^ (S.erase v).card := by simp
      _ = (2 * i + 1) ^ (k - 1) := by rw [Finset.card_erase_of_mem hvS, hScard]
  have hsum_shift : ∑ i ∈ Finset.Icc 0 c, (2 * i + 1) ^ (k - 1) =
        ∑ i ∈ Finset.Icc 1 (c + 1), (2 * i - 1) ^ (k - 1) :=
    Finset.sum_nbij (fun i ↦ i + 1) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
      (fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp; omega⟩)
      (fun _ _ ↦ by congr 1)
  have hcardB_tot : (S.biUnion fun v ↦ (Finset.Icc 0 c).biUnion fun i ↦ N v i).card ≤
        k * ∑ i ∈ Finset.Icc 1 (c + 1), (2 * i - 1) ^ (k - 1) := by
    calc (S.biUnion fun v ↦ (Finset.Icc 0 c).biUnion fun i ↦ N v i).card
        ≤ ∑ v ∈ S, ((Finset.Icc 0 c).biUnion fun i ↦ N v i).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ S, ∑ i ∈ Finset.Icc 0 c, (N v i).card :=
        Finset.sum_le_sum fun v _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, ∑ i ∈ Finset.Icc 0 c, (2 * i + 1) ^ (k - 1) :=
        Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun i hi ↦ hcardN v hv i hi
      _ = k * ∑ i ∈ Finset.Icc 1 (c + 1), (2 * i - 1) ^ (k - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hScard, hsum_shift]
  rw [← Finset.card_univ]; exact (Finset.card_le_card huniv).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hcardA hcardB_tot))
/-- Upper bound part of **Theorem 2.7**: any finite graph `G` with `G.distKDim j = k`
has order at most
`(⌊2(j+1)/3⌋₊ + 1)^k + k * ∑ i ∈ Icc 1 ⌈(j+1)/3⌉₊, (2*i - 1)^(k - 1)`. -/
theorem card_le_of_distKDim_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {j k : ℕ} (hdim : G.distKDim j = k) :
    Fintype.card V ≤ (⌊2 * ((j + 1 : ℕ) : ℝ) / 3⌋₊ + 1) ^ k +
        k * ∑ i ∈ Finset.Icc 1 ⌈((j + 1 : ℕ) : ℝ) / 3⌉₊, (2 * i - 1) ^ (k - 1) := by
  have h := card_le_of_distKDim_eq_aux G hdim (c := j / 3) (Nat.div_le_self j 3)
  rw [natFloor_two_mul_div_three (j + 1), natCeil_div_three (j + 1)]
  rwa [show j - j / 3 + 1 = 2 * (j + 1) / 3 + 1 by omega,
    show j / 3 + 1 = (j + 1 + 2) / 3 by omega] at h
/-- **Theorem 2.5** (`\label{dim_bound2}`, Hernando et al.): for a finite connected graph `G` of
diameter `d` and metric dimension `β`,
`Fintype.card V ≤ (⌊2d/3⌋₊ + 1)^β + β * ∑ i ∈ Icc 1 ⌈d/3⌉₊, (2*i - 1)^(β - 1)`. -/
theorem dim_bound2 {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {β : ℕ} (hdim : G.metricDim = β) :
    Fintype.card V ≤ (⌊2 * (G.diam : ℝ) / 3⌋₊ + 1) ^ β +
        β * ∑ i ∈ Finset.Icc 1 ⌈(G.diam : ℝ) / 3⌉₊, (2 * i - 1) ^ (β - 1) := by
  have : Nonempty V := hconn.nonempty; rcases Nat.eq_zero_or_pos G.diam with hd0 | hdpos
  · have hsub : Subsingleton V := ⟨fun x y ↦ by
      by_contra hxy; have hpos := hconn.pos_dist_of_ne hxy
      have hle : G.dist x y ≤ G.diam := dist_le_diam (connected_iff_ediam_ne_top.mp hconn); omega⟩
    have hcard1 := Fintype.card_le_one_iff_subsingleton.mpr hsub; rw [hd0]; norm_num; omega
  · have h := card_le_of_distKDim_eq G
      ((hconn.distKDim_eq_metricDim_of_diam_le (k := G.diam - 1) (by omega)).trans hdim)
    rwa [show G.diam - 1 + 1 = G.diam by omega] at h
/-- **Corollary 2.6**: for a finite connected graph `G` with diameter `d`
and `G.distKDim k = β`,
`Fintype.card V ≤ (⌊2d/3⌋₊ + 1)^β + β * ∑ i ∈ Icc 1 ⌈d/3⌉₊, (2*i - 1)^(β - 1)`. -/
theorem cor_bound1 {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (k : ℕ) {β : ℕ} (hdim : G.distKDim k = β) :
    Fintype.card V ≤ (⌊2 * (G.diam : ℝ) / 3⌋₊ + 1) ^ β +
        β * ∑ i ∈ Finset.Icc 1 ⌈(G.diam : ℝ) / 3⌉₊, (2 * i - 1) ^ (β - 1) := by
  have hle : G.metricDim ≤ β := hdim ▸ G.metricDim_le_distKDim k
  rcases eq_or_lt_of_le (Nat.zero_le G.metricDim) with h0 | hpos
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim; rw [← h0] at hcard
    have hsub : Subsingleton V := ⟨fun x y ↦ by
      by_contra hxy; obtain ⟨v, hv, -⟩ := hS hxy
      have hposS : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩; omega⟩
    have hcard1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    have h1 : 1 ≤ (⌊2 * (G.diam : ℝ) / 3⌋₊ + 1) ^ β := Nat.one_le_pow _ _ (by omega); omega
  · have h := dim_bound2 hconn rfl
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ ⌊2 * (G.diam : ℝ) / 3⌋₊ + 1) hle
    have hsum : G.metricDim * ∑ i ∈ Finset.Icc 1 ⌈(G.diam : ℝ) / 3⌉₊,
          (2 * i - 1) ^ (G.metricDim - 1) ≤
        β * ∑ i ∈ Finset.Icc 1 ⌈(G.diam : ℝ) / 3⌉₊, (2 * i - 1) ^ (β - 1) :=
      Nat.mul_le_mul hle (Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact Nat.pow_le_pow_right (by omega) (by omega))
    omega

/-- **Theorem 2.7** (`main.tex`, lines 213–227): For all integers `1 ≤ j` and `1 ≤ k`, the maximum
possible order of a finite graph `G` with `G.distKDim j = k` is
`(⌊2(j+1)/3⌋₊ + 1)^k + k * ∑ i ∈ Icc 1 ⌈(j+1)/3⌉₊, (2*i - 1)^(k - 1)`:
(a) every finite graph `G` with `G.distKDim j = k` satisfies this bound, and
(b) there exists a finite connected graph `G` with `G.distKDim j = k` attaining equality. -/
theorem max_order_distKDim {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.distKDim j = k → Fintype.card V ≤
        (⌊2 * ((j + 1 : ℕ) : ℝ) / 3⌋₊ + 1) ^ k +
          k * ∑ i ∈ Finset.Icc 1 ⌈((j + 1 : ℕ) : ℝ) / 3⌉₊, (2 * i - 1) ^ (k - 1)) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ G.distKDim j = k ∧
        Fintype.card V = (⌊2 * ((j + 1 : ℕ) : ℝ) / 3⌋₊ + 1) ^ k +
            k * ∑ i ∈ Finset.Icc 1 ⌈((j + 1 : ℕ) : ℝ) / 3⌉₊, (2 * i - 1) ^ (k - 1)) := by
  classical
  refine ⟨fun G hdim ↦ card_le_of_distKDim_eq G hdim, ?_⟩
  let M : ℕ := (2 * (j + 1) / 3 + 1) ^ k +
    k * ∑ i ∈ Finset.Icc 1 ((j + 1 + 2) / 3), (2 * i - 1) ^ (k - 1)
  rw [natFloor_two_mul_div_three (j + 1), natCeil_div_three (j + 1)]
  let c := (j + 1 + 2) / 3 - 1; let a := (j + 1) - c; let mid := (a - 1) / 2
  have hc_bounds : 3 * c ≤ j ∧ 2 * c ≤ a - 1 ∧ a + c = j + 1 ∧ 1 ≤ a ∧
      c ≤ mid ∧ mid + c ≤ a - 1 ∧ mid ≤ c + 1 ∧ (a - 1) - (mid + c) ≤ 1 := by
    dsimp only [c, a, mid]; omega
  let X := Fin k → ℤ; let InBox : X → Prop := fun x ↦ ∀ r : Fin k, 0 ≤ x r ∧ x r ≤ (a : ℤ) - 1
  let InHorn : Fin k → ℕ → X → Prop := fun s i x ↦ i ≤ c ∧ x s = -((c : ℤ) + 1) + (i : ℤ) ∧
      ∀ r : Fin k, r ≠ s → (mid : ℤ) - (i : ℤ) ≤ x r ∧ x r ≤ (mid : ℤ) + (i : ℤ)
  let Q : Finset X := (Finset.univ : Finset (Fin k → Fin a)).image fun f r ↦ ((f r).val : ℤ)
  let H : Fin k → ℕ → Finset X := fun s i ↦
    ((Finset.univ : Finset ({r : Fin k // r ≠ s} → Fin (2 * i + 1))).image fun f r ↦
      if h : r = s then -((c : ℤ) + 1) + (i : ℤ)
      else (mid : ℤ) - (i : ℤ) + ((f ⟨r, h⟩).val : ℤ))
  have hQ_mem : ∀ {x : X}, x ∈ Q ↔ InBox x := by
    intro x; simp only [Q, InBox, Finset.mem_image, Finset.mem_univ, true_and]; refine ⟨?_, ?_⟩
    · rintro ⟨f, rfl⟩ r; have := (f r).isLt; dsimp only [a, c] at *; omega
    · intro hx; refine ⟨fun r ↦ ⟨(x r).toNat, by have := hx r; dsimp only [a, c] at *; omega⟩,
        funext fun r ↦ ?_⟩; have := hx r; dsimp only [a, c] at *; omega
  have hH_mem : ∀ {s : Fin k} {i : ℕ} {x : X}, i ≤ c → (x ∈ H s i ↔ InHorn s i x) := by
    intro s i x hi; simp only [H, InHorn, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, rfl⟩; refine ⟨hi, by simp, fun r hrs ↦ ?_⟩
      simp only [hrs, ↓reduceDIte]; have := (f ⟨r, hrs⟩).isLt; omega
    · rintro ⟨_, hxs, hxr⟩
      refine ⟨fun r ↦ ⟨(x r - ((mid : ℤ) - (i : ℤ))).toNat,
        by have := hxr r.1 r.2; omega⟩, ?_⟩
      funext r; by_cases hrs : r = s
      · subst hrs; simp [hxs]
      · simp only [hrs, ↓reduceDIte]; have := hxr r hrs; omega
  have hQ_card : Q.card = a ^ k := by
    rw [Finset.card_image_of_injective _ (fun f g h ↦ funext fun r ↦ Fin.ext (by
      have := congrFun h r; dsimp only [Q, a, c] at this; omega)),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hH_card : ∀ (s : Fin k) (i : ℕ), (H s i).card = (2 * i + 1) ^ (k - 1) := by
    intro s i; have hcard_sub : Fintype.card {r : Fin k // r ≠ s} = k - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase s) (fun _ ↦ by simp),
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_image_of_injective _ (fun f g h ↦ funext fun r ↦
      Fin.ext (Nat.cast_injective (add_left_cancel (by
        have := congrFun h r.1; simp only [r.2, ↓reduceDIte] at this; exact this)))),
      Finset.card_univ, Fintype.card_fun, hcard_sub, Fintype.card_fin]
  let idxSet : Finset (Fin k × ℕ) := (Finset.univ : Finset (Fin k)) ×ˢ Finset.range (c + 1)
  let horns : Finset X := idxSet.biUnion fun p ↦ H p.1 p.2; let Vset : Finset X := Q ∪ horns
  have hdisj_QH : Disjoint Q horns := Finset.disjoint_left.mpr fun x hxQ hxH ↦ by
    rcases Finset.mem_biUnion.mp hxH with ⟨⟨s, i⟩, hp, hxi⟩
    have hi : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    have h1 := (hQ_mem.mp hxQ) s; have h2 := (hH_mem hi).mp hxi
    dsimp only [InBox, InHorn, a, c, mid] at h1 h2; omega
  have hdisj_HH : Set.PairwiseDisjoint (idxSet : Set (Fin k × ℕ)) (fun p ↦ H p.1 p.2) := by
    intro ⟨s, i⟩ hp ⟨s', i'⟩ hp' hne; refine Finset.disjoint_left.mpr fun x hxi hxi' ↦ ?_
    have hi : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    have hi' : i' ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp').2)
    have h1 := (hH_mem hi).mp hxi; have h2 := (hH_mem hi').mp hxi'
    have hss' : s = s' := by
      by_contra hne_s; have := h1.2.2 s' (Ne.symm hne_s)
      dsimp only [InHorn] at h2; omega
    subst hss'; apply hne; dsimp only [InHorn] at h1 h2; ext <;> dsimp; omega
  have hV_card : Vset.card = M := by
    rw [Finset.card_union_of_disjoint hdisj_QH, hQ_card, Finset.card_biUnion hdisj_HH]
    dsimp only [idxSet]; rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hH_card]
    have hsum_eq : ∑ i ∈ Finset.range (c + 1), (2 * i + 1) ^ (k - 1) =
        ∑ i ∈ Finset.Icc 1 (c + 1), (2 * i - 1) ^ (k - 1) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by
          simp only [Finset.mem_Ico] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hb).1; omega,
          by have := (Finset.mem_Icc.mp hb).2; omega⟩, by have := (Finset.mem_Icc.mp hb).1; omega⟩)
        (fun i _ ↦ by congr 1)
    rw [hsum_eq]; dsimp only [M, a, c]
    rw [show 2 * (j + 1) / 3 + 1 = j + 1 - ((j + 1 + 2) / 3 - 1) by omega,
      show (j + 1 + 2) / 3 = (j + 1 + 2) / 3 - 1 + 1 by omega, Nat.add_sub_cancel]
  let V := {x : X // x ∈ Vset}
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∀ r : Fin k, Int.natAbs (u.1 r - v.1 r) ≤ 1
      symm.symm := fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun r ↦ by have := h r; omega⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hwalk_lb : ∀ {u v : V} (p : G.Walk u v) (r : Fin k),
      Int.natAbs (u.1 r - v.1 r) ≤ p.length := fun p r ↦ by induction p with
    | nil => simp
    | @cons u w v h q ih => have hr := h.2 r; rw [Walk.length_cons]; omega
  let basisX : Fin k → X := fun s r ↦ if r = s then -((c : ℤ) + 1) else (mid : ℤ)
  have hmemQ : ∀ {x : X}, InBox x → x ∈ Vset := fun hx ↦ Finset.mem_union_left _ (hQ_mem.mpr hx)
  have hmemH : ∀ {s : Fin k} {i : ℕ} {x : X}, i ≤ c → InHorn s i x → x ∈ Vset := fun {s i x} hi hx ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(s, i),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩,
      (hH_mem hi).mpr hx⟩)
  let basis : Fin k → V := fun s ↦ ⟨basisX s, hmemH (s := s) (i := 0) (Nat.zero_le c)
    ⟨Nat.zero_le c, by simp [basisX], fun r hrs ↦ by simp [basisX, hrs]⟩⟩
  have hhorn_walk : ∀ (s : Fin k) (d : ℕ) (x : V),
      (∃ i ≤ c, InHorn s i x.1 ∧ Int.natAbs (x.1 s - basisX s s) ≤ d ∧
        ∀ r : Fin k, r ≠ s → Int.natAbs (x.1 r - basisX s r) ≤ d) →
      ∃ p : G.Walk (basis s) x, p.length ≤ d := by intro s d; induction d with
    | zero =>
      rintro x ⟨i, hi, hinh, hds, hdr⟩; have hxeq : x = basis s := Subtype.ext (funext fun r ↦ by
        by_cases hrs : r = s
        · subst hrs; simp only [basis, basisX, ↓reduceIte] at hds ⊢; omega
        · have := hdr r hrs; simp only [basis, basisX, hrs, ↓reduceIte] at this ⊢; omega)
      subst hxeq; exact ⟨Walk.nil, le_rfl⟩
    | succ d ih =>
      rintro x ⟨i, hi, ⟨_, hxs, hxr⟩, hds, hdr⟩; by_cases hxeq : x = basis s
      · subst hxeq; exact ⟨Walk.nil, Nat.zero_le _⟩
      · let i' := i - 1; let x'X : X := fun r ↦ if r = s then -((c : ℤ) + 1) + (i' : ℤ)
          else if (mid : ℤ) < x.1 r then x.1 r - 1
          else if x.1 r < (mid : ℤ) then x.1 r + 1 else (mid : ℤ)
        have hx'H : InHorn s i' x'X := ⟨by dsimp only [i']; omega, by simp [x'X], fun r hrs ↦ by
          have := hxr r hrs; simp only [x'X, hrs, ↓reduceIte]; split_ifs <;> omega⟩
        let x' : V := ⟨x'X, hmemH (by dsimp only [i']; omega) hx'H⟩
        have hadj : G.Adj x' x := ⟨fun h ↦ hxeq (Subtype.ext (funext fun r ↦ by
          have hr := congrFun (congrArg Subtype.val h) r; by_cases hrs : r = s
          · subst hrs; simp only [x', x'X, basis, basisX, i', ↓reduceIte] at hr ⊢; omega
          · have := hxr r hrs; simp only [x', x'X, basis, basisX, hrs, ↓reduceIte] at hr ⊢
            split_ifs at hr ⊢ <;> omega)), fun r ↦ by
          by_cases hrs : r = s
          · subst hrs; simp only [x', x'X, i', ↓reduceIte]; omega
          · have := hxr r hrs; simp only [x', x'X, hrs, ↓reduceIte]; split_ifs <;> omega⟩
        obtain ⟨p, hp⟩ := ih x' ⟨i', by dsimp only [i']; omega, hx'H,
          by rw [hxs] at hds; simp only [x', x'X, basisX, i', ↓reduceIte] at hds ⊢; omega,
          fun r hrs ↦ by
            have := hdr r hrs; simp only [x', x'X, basisX, hrs, ↓reduceIte] at this ⊢
            split_ifs at this ⊢ <;> omega⟩
        exact ⟨p.append (Walk.cons hadj Walk.nil), by simp; omega⟩
  have hbox_walk : ∀ (d : ℕ) (u w : V), InBox u.1 → InBox w.1 →
      (∀ r : Fin k, Int.natAbs (u.1 r - w.1 r) ≤ d) → ∃ p : G.Walk u w, p.length ≤ d := by
    intro d; induction d with
    | zero =>
      intro u w _ _ hd; have huw : u = w := Subtype.ext (funext fun r ↦ by have := hd r; omega)
      subst huw; exact ⟨Walk.nil, le_rfl⟩
    | succ d ih =>
      intro u w hu hw hd; by_cases huw : u = w
      · subst huw; exact ⟨Walk.nil, Nat.zero_le _⟩
      · let u'X : X := fun r ↦
          if u.1 r < w.1 r then u.1 r + 1 else if w.1 r < u.1 r then u.1 r - 1 else u.1 r
        have hu'B : InBox u'X := fun r ↦ by
          have := hu r; have := hw r; dsimp only [u'X]; split_ifs <;> omega
        let u' : V := ⟨u'X, hmemQ hu'B⟩
        have hadj : G.Adj u u' := ⟨fun h ↦ huw (Subtype.ext (funext fun r ↦ by
          have hr := congrFun (congrArg Subtype.val h) r
          dsimp only [u', u'X] at hr; split_ifs at hr <;> omega)), fun r ↦ by
          dsimp only [u', u'X]; split_ifs <;> omega⟩
        obtain ⟨p, hp⟩ := ih u' w hu'B hw (fun r ↦ by
          have := hd r; dsimp only [u', u'X]; split_ifs <;> omega)
        exact ⟨Walk.cons hadj p, by simp; omega⟩
  let qApexX : Fin k → X := fun s r ↦ if r = s then 0 else (mid : ℤ)
  have hqApexB : ∀ s : Fin k, InBox (qApexX s) := fun s r ↦ by
    have := hc_bounds.2.2.2.1; have := hc_bounds.2.2.2.2.2.1
    dsimp only [qApexX]; split_ifs <;> omega
  let qApex : Fin k → V := fun s ↦ ⟨qApexX s, hmemQ (hqApexB s)⟩
  have hq0B : InBox (fun _ : Fin k ↦ (0 : ℤ)) := fun _ ↦ ⟨le_rfl, by dsimp only [a, c]; omega⟩
  let q0 : V := ⟨fun _ ↦ 0, hmemQ hq0B⟩
  let uApexX : Fin k → X := fun s r ↦ if r = s then -1 else (mid : ℤ)
  have huApexH : ∀ s : Fin k, InHorn s c (uApexX s) :=
    fun s ↦ ⟨le_rfl, by simp [uApexX], fun r hrs ↦ by simp [uApexX, hrs]⟩
  let uApex : Fin k → V := fun s ↦ ⟨uApexX s, hmemH le_rfl (huApexH s)⟩
  have hwalk_uApex : ∀ s : Fin k, ∃ p : G.Walk (basis s) (uApex s), p.length ≤ c := fun s ↦
    hhorn_walk s c (uApex s) ⟨c, le_rfl, huApexH s,
      by simp [uApex, uApexX, basisX], fun r hrs ↦ by simp [uApex, uApexX, basisX, hrs]⟩
  have hadj_uApex : ∀ s : Fin k, G.Adj (uApex s) (qApex s) := fun s ↦ ⟨fun h ↦ by
    have := congrFun (congrArg Subtype.val h) s; simp [uApex, uApexX, qApex, qApexX] at this,
    fun r ↦ by dsimp only [uApex, uApexX, qApex, qApexX]; split_ifs <;> omega⟩
  have hreach_qApex : ∀ s : Fin k, G.Reachable (basis s) (qApex s) := fun s ↦ by
    obtain ⟨p, _⟩ := hwalk_uApex s; exact (p.append (Walk.cons (hadj_uApex s) Walk.nil)).reachable
  have hwalk_qx : ∀ (s : Fin k) {x : V}, InBox x.1 → ∃ p : G.Walk (qApex s) x, p.length ≤ a + c :=
    fun s {x} hxB ↦ hbox_walk (a + c) (qApex s) x (hqApexB s) hxB fun r ↦ by
      have := hxB r; have := hc_bounds.2.2.2.2.2.1; dsimp only [qApex, qApexX]; split_ifs <;> omega
  have hwalk_horn : ∀ (t : Fin k) (i : ℕ) (x : V), i ≤ c → InHorn t i x.1 →
      ∃ p : G.Walk (basis t) x, p.length ≤ i := fun t i x hi hinh ↦
    hhorn_walk t i x ⟨i, hi, hinh, by simp [basisX, hinh.2.1],
      fun r hrt ↦ by have := hinh.2.2 r hrt; simp [basisX, hrt]; omega⟩
  have hhorn_mem : ∀ {x : V}, x.1 ∈ horns → ∃ t i, i ≤ c ∧ InHorn t i x.1 := fun hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨⟨t, i⟩, hp, hxi⟩
    have hi : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    exact ⟨t, i, hi, (hH_mem hi).mp hxi⟩
  have hhorn_inside : ∀ (t : Fin k) (d : ℕ) (u x : V),
      (∃ i₁ i₂, i₁ ≤ c ∧ i₂ ≤ c ∧ InHorn t i₁ u.1 ∧ InHorn t i₂ x.1 ∧
        Int.natAbs (u.1 t - x.1 t) ≤ d ∧ ∀ r : Fin k, r ≠ t → Int.natAbs (u.1 r - x.1 r) ≤ d) →
      ∃ p : G.Walk u x, p.length ≤ d := by intro t d; induction d with
    | zero =>
      rintro u x ⟨_, _, _, _, _, _, hdt, hdr⟩
      have hux : u = x := Subtype.ext (funext fun r ↦ by
        by_cases hrt : r = t
        · subst hrt; omega
        · have := hdr r hrt; omega); subst hux; exact ⟨Walk.nil, le_rfl⟩
    | succ d ih =>
      rintro u x ⟨i₁, i₂, hi₁, hi₂, ⟨_, hut, hur⟩, hinx, hdt, hdr⟩; by_cases hux : u = x
      · subst hux; exact ⟨Walk.nil, Nat.zero_le _⟩
      · let i' := if i₁ < i₂ then i₁ + 1 else if i₂ < i₁ then i₁ - 1 else i₁
        let u'X : X := fun r ↦ if r = t then -((c : ℤ) + 1) + (i' : ℤ)
          else if u.1 r < x.1 r then u.1 r + 1 else if x.1 r < u.1 r then u.1 r - 1 else u.1 r
        have hu'H : InHorn t i' u'X := ⟨by dsimp only [i']; split_ifs <;> omega, by simp [u'X],
          fun r hrt ↦ by
            have := hur r hrt; have := hinx.2.2 r hrt
            simp only [u'X, hrt, ↓reduceIte, i']; split_ifs <;> omega⟩
        let u' : V := ⟨u'X, hmemH (by dsimp only [i']; split_ifs <;> omega) hu'H⟩
        have hadj : G.Adj u u' := ⟨fun h ↦ hux (Subtype.ext (funext fun r ↦ by
          have hr := congrFun (congrArg Subtype.val h) r; by_cases hrt : r = t
          · subst hrt; simp only [u', u'X, ↓reduceIte, hut, hinx.2.1, i'] at hr ⊢
            split_ifs at hr <;> omega
          · have := hur r hrt; simp only [u', u'X, hrt, ↓reduceIte] at hr ⊢
            split_ifs at hr <;> omega)), fun r ↦ by
          by_cases hrt : r = t
          · subst hrt; simp only [u', u'X, ↓reduceIte, hut, i']; split_ifs <;> omega
          · simp only [u', u'X, hrt, ↓reduceIte]; split_ifs <;> omega⟩
        obtain ⟨p, hp⟩ := ih u' x ⟨i', i₂, by dsimp only [i']; split_ifs <;> omega, hi₂, hu'H, hinx,
          by simp only [u', u'X, ↓reduceIte, hut, hinx.2.1, i'] at hdt ⊢; split_ifs <;> omega,
          fun r hrt ↦ by
            have := hdr r hrt; simp only [u', u'X, hrt, ↓reduceIte] at this ⊢; split_ifs <;> omega⟩
        exact ⟨Walk.cons hadj p, by simp; omega⟩
  have hbox_part : ∀ (s : Fin k) (y : V),
      InBox y.1 → G.dist (basis s) y = (y.1 s).toNat + c + 1 := by
    intro s y hyB; refine le_antisymm ?_ ?_
    · let wsX : X := fun r ↦
        if r = s then -1 else min (max (y.1 r) ((mid : ℤ) - (c : ℤ))) ((mid : ℤ) + (c : ℤ))
      have hwsH : InHorn s c wsX := ⟨le_rfl, by simp [wsX], fun r hrs ↦ by
        have := hyB r; simp only [wsX, hrs, ↓reduceIte]; omega⟩
      let ws : V := ⟨wsX, hmemH le_rfl hwsH⟩
      obtain ⟨pws, hpws⟩ := hhorn_walk s c ws ⟨c, le_rfl, hwsH,
        by simp [ws, wsX, basisX], fun r hrs ↦ by
          have := hyB r; simp only [ws, wsX, basisX, hrs, ↓reduceIte]; omega⟩
      let ws0X : X := Function.update y.1 s 0; have hws0B : InBox ws0X := fun r ↦ by
        have := hyB r; by_cases hrs : r = s
        · subst hrs; simp [ws0X]; omega
        · simp only [ws0X, Function.update_of_ne hrs]; omega
      let ws0 : V := ⟨ws0X, hmemQ hws0B⟩
      have hadj_ws : G.Adj ws ws0 := ⟨fun h ↦ by
        have := congrFun (congrArg Subtype.val h) s; simp [ws, wsX, ws0, ws0X] at this,
        fun r ↦ by
          by_cases hrs : r = s
          · subst hrs; simp [ws, wsX, ws0, ws0X]
          · have := hyB r; obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := hc_bounds
            change Int.natAbs ((if r = s then -1
              else min (max (y.1 r) ((mid : ℤ) - (c : ℤ))) ((mid : ℤ) + (c : ℤ))) -
              Function.update y.1 s 0 r) ≤ 1
            simp only [Function.update_of_ne hrs, hrs, ↓reduceIte]; omega⟩
      obtain ⟨pq, hpq⟩ := hbox_walk (y.1 s).toNat ws0 y hws0B hyB (fun r ↦ by
        have := hyB r; by_cases hrs : r = s
        · subst hrs; simp [ws0, ws0X]; omega
        · simp [ws0, ws0X, Function.update_of_ne hrs])
      have htot := G.dist_le ((pws.append (Walk.cons hadj_ws Walk.nil)).append pq)
      have hyBs := hyB s
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at htot hyBs hpq ⊢
      omega
    · by_cases hreach : G.Reachable (basis s) y
      · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist; rw [← hp]
        have hlb := hwalk_lb p s; have hyBs := hyB s
        simp only [basis, basisX, ↓reduceIte] at hlb hyBs ⊢; omega
      · exfalso; apply hreach; obtain ⟨pqy, _⟩ := hwalk_qx s hyB
        exact (hreach_qApex s).trans pqy.reachable
  have hbasis_dist : ∀ (s : Fin k) (x : V), G.dist (basis s) x ≤ j + 1 ∧
      (InBox x.1 → G.dist (basis s) x = (x.1 s).toNat + c + 1) ∧
      (∀ (t : Fin k) (i : ℕ), i ≤ c → InHorn t i x.1 → (t = s → G.dist (basis s) x = i) ∧
        (t ≠ s → G.dist (basis s) x = (x.1 s).toNat + c + 1)) := by
    intro s x
    have hhorn_part : ∀ (t : Fin k) (i : ℕ), i ≤ c → InHorn t i x.1 →
        (t = s → G.dist (basis s) x = i) ∧
        (t ≠ s → G.dist (basis s) x = (x.1 s).toNat + c + 1) := by
      intro t i hi hinh; refine ⟨?_, ?_⟩
      · rintro rfl; refine le_antisymm ?_ ?_
        · obtain ⟨p, hp⟩ := hwalk_horn t i x hi hinh; exact (G.dist_le p).trans hp
        · by_cases hreach : G.Reachable (basis t) x
          · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist; rw [← hp]; have := hwalk_lb p t
            simp only [basis, basisX, ↓reduceIte, hinh.2.1] at this; omega
          · exfalso; apply hreach; obtain ⟨p, _⟩ := hwalk_horn t i x hi hinh; exact p.reachable
      · intro hts; have hxs_ge := hinh.2.2 s (Ne.symm hts); refine le_antisymm ?_ ?_
        · have hc_mid := hc_bounds.2.2.2.2.1; have hmid_c1 := hc_bounds.2.2.2.2.2.2.1
          by_cases hxs0 : x.1 s = 0
          · let wsX : X := fun r ↦ if r = s then -1 else max (x.1 r) ((mid : ℤ) - (c : ℤ))
            have hwsH : InHorn s c wsX := ⟨le_rfl, by simp [wsX], fun r hrs ↦ by
              by_cases hrt : r = t
              · subst hrt; simp [wsX, hrs, hinh.2.1]; omega
              · have := hinh.2.2 r hrt; simp only [wsX, hrs, ↓reduceIte]; omega⟩
            let ws : V := ⟨wsX, hmemH le_rfl hwsH⟩
            obtain ⟨pws, hpws⟩ := hhorn_walk s c ws ⟨c, le_rfl, hwsH,
              by simp [ws, wsX, basisX], fun r hrs ↦ by
                have := hwsH.2.2 r hrs; simp [ws, wsX, basisX, hrs] at this ⊢; omega⟩
            have hadj_sx : G.Adj ws x := ⟨fun h ↦ by
              have := congrFun (congrArg Subtype.val h) s; simp [ws, wsX, hxs0] at this,
              fun r ↦ by
                by_cases hrs : r = s
                · subst hrs; simp [ws, wsX, hxs0]
                · by_cases hrt : r = t
                  · subst hrt; simp [ws, wsX, hrs, hinh.2.1]; omega
                  · have := hinh.2.2 r hrt; simp [ws, wsX, hrs]; omega⟩
            have htot := G.dist_le (pws.append (Walk.cons hadj_sx Walk.nil))
            simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at htot; omega
          · let clip : X := fun r ↦ min (max (x.1 r) ((mid : ℤ) - (c : ℤ))) ((mid : ℤ) + (c : ℤ))
            let mkHornPt : Fin k → Fin k → X := fun u v r ↦
              if r = u then -1 else if r = v then (mid : ℤ) - (c : ℤ) else clip r
            have hmkH : ∀ u v : Fin k, u ≠ v → InHorn u c (mkHornPt u v) := fun u v huv ↦
              ⟨le_rfl, by simp [mkHornPt], fun r hru ↦ by
                by_cases hrv : r = v
                · subst hrv; simp [mkHornPt, hru]; omega
                · simp [mkHornPt, hru, hrv, clip]; omega⟩
            let wsX := mkHornPt s t; let ws : V := ⟨wsX, hmemH le_rfl (hmkH s t (Ne.symm hts))⟩
            obtain ⟨pws, hpws⟩ := hhorn_walk s c ws ⟨c, le_rfl, hmkH s t (Ne.symm hts),
              by dsimp only [ws, wsX, mkHornPt, basisX]; simp, fun r hrs ↦ by
                have := (hmkH s t (Ne.symm hts)).2.2 r hrs
                dsimp only [ws, wsX, mkHornPt, basisX] at this ⊢; simp [hrs] at this ⊢; omega⟩
            let wtX := mkHornPt t s; let wt : V := ⟨wtX, hmemH le_rfl (hmkH t s hts)⟩
            obtain ⟨ptx, hptx⟩ := hhorn_inside t ((x.1 s).toNat - (mid - c)) wt x
              ⟨c, i, le_rfl, hi, hmkH t s hts, hinh,
              by dsimp only [wt, wtX, mkHornPt]; simp [hinh.2.1]; omega, fun r hrt ↦ by
                by_cases hrs : r = s
                · rw [hrs] at *; dsimp only [wt, wtX, mkHornPt]; simp [Ne.symm hts]; omega
                · have := hinh.2.2 r hrt; dsimp only [wt, wtX, mkHornPt, clip]
                  simp [hrt, hrs]; omega⟩
            by_cases hmc : mid = c
            · have hadj_st : G.Adj ws wt := ⟨fun h ↦ by
                have := congrFun (congrArg Subtype.val h) s
                dsimp only [ws, wsX, wt, wtX, mkHornPt] at this; simp at this; omega,
                fun r ↦ by
                  dsimp only [ws, wsX, wt, wtX, mkHornPt]; by_cases hrs : r = s
                  · subst hrs; simp [Ne.symm hts, hmc]
                  · by_cases hrt : r = t
                    · subst hrt; simp [hrs, hmc]
                    · simp [hrs, hrt]⟩
              have htot := G.dist_le (pws.append (Walk.cons hadj_st ptx))
              simp only [Walk.length_append, Walk.length_cons] at htot; omega
            · let wbX : X := fun r ↦ if r = s ∨ r = t then 0 else clip r
              have hwbB : InBox wbX := fun r ↦ by
                by_cases hrst : r = s ∨ r = t
                · dsimp only [wbX]; simp [hrst]; omega
                · dsimp only [wbX, clip]; simp [hrst]; omega
              let wb : V := ⟨wbX, hmemQ hwbB⟩
              have hadj_sb : G.Adj ws wb := ⟨fun h ↦ by
                have := congrFun (congrArg Subtype.val h) s
                dsimp only [ws, wsX, wb, wbX, mkHornPt] at this; simp at this,
                fun r ↦ by
                  dsimp only [ws, wsX, wb, wbX, mkHornPt]; by_cases hrs : r = s
                  · subst hrs; simp
                  · by_cases hrt : r = t
                    · subst hrt; simp [hrs]; omega
                    · simp [hrs, hrt]⟩
              have hadj_bt : G.Adj wb wt := ⟨fun h ↦ by
                have := congrFun (congrArg Subtype.val h) t
                dsimp only [wb, wbX, wt, wtX, mkHornPt] at this; simp at this,
                fun r ↦ by
                  dsimp only [wb, wbX, wt, wtX, mkHornPt]; by_cases hrs : r = s
                  · subst hrs; simp [Ne.symm hts]; omega
                  · by_cases hrt : r = t
                    · subst hrt; simp [hrs]
                    · simp [hrs, hrt]⟩
              have htot := G.dist_le (pws.append (Walk.cons hadj_sb (Walk.cons hadj_bt ptx)))
              simp only [Walk.length_append, Walk.length_cons] at htot; omega
        · by_cases hreach : G.Reachable (basis s) x
          · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist; rw [← hp]; have := hwalk_lb p s
            dsimp only [basis, basisX, a, c] at this ⊢; simp only [↓reduceIte] at this; omega
          · exfalso; apply hreach
            obtain ⟨p1, _⟩ := hwalk_qx s (x := q0) hq0B
            obtain ⟨p2, _⟩ := hwalk_qx t (x := q0) hq0B
            obtain ⟨p3, _⟩ := hwalk_uApex t; obtain ⟨p4, _⟩ := hwalk_horn t i x hi hinh
            exact (hreach_qApex s).trans (p1.reachable.trans (p2.reverse.reachable.trans
              ((hadj_uApex t).symm.reachable.trans (p3.reverse.reachable.trans p4.reachable))))
    refine ⟨?_, hbox_part s x, hhorn_part⟩; rcases Finset.mem_union.mp x.2 with hxQ | hxH
    · have hxB := hQ_mem.mp hxQ; rw [hbox_part s x hxB]
      have := hxB s; dsimp only [InBox, a, c] at *; omega
    · obtain ⟨t, i, hi, hinh⟩ := hhorn_mem hxH; by_cases hts : t = s
      · rw [(hhorn_part t i hi hinh).1 hts]; omega
      · rw [(hhorn_part t i hi hinh).2 hts]; have := hinh.2.2 s (Ne.symm hts)
        have : mid + 2 * c ≤ j := by dsimp only [mid, a, c]; omega
        omega
  have hconn : G.Connected := by
    have : Nonempty V := ⟨basis ⟨0, hk⟩⟩; refine Connected.mk fun u v ↦ ?_
    have hto : ∀ w : V, G.Reachable (basis ⟨0, hk⟩) w := fun w ↦ by
      rcases Finset.mem_union.mp w.2 with hwQ | hwH
      · obtain ⟨p2, _⟩ := hwalk_qx ⟨0, hk⟩ (hQ_mem.mp hwQ)
        exact (hreach_qApex ⟨0, hk⟩).trans p2.reachable
      · obtain ⟨t, i, hi, hinh⟩ := hhorn_mem hwH; by_cases ht0 : t = ⟨0, hk⟩
        · obtain ⟨pw, _⟩ := hwalk_horn t i w hi hinh; exact ht0 ▸ pw.reachable
        · obtain ⟨p1, _⟩ := hwalk_qx ⟨0, hk⟩ (x := qApex t) (hqApexB t)
          obtain ⟨p2, _⟩ := hwalk_uApex t; obtain ⟨p3, _⟩ := hwalk_horn t i w hi hinh
          exact (hreach_qApex ⟨0, hk⟩).trans (p1.reachable.trans
            ((hadj_uApex t).symm.reachable.trans (p2.reverse.reachable.trans p3.reachable)))
    exact (hto u).symm.trans (hto v)
  let S : Finset V := Finset.univ.image basis
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ (fun s₁ s₂ h ↦ by
      by_contra hne; have := congrFun (congrArg Subtype.val h) s₁
      simp [basis, basisX, hne] at this; omega), Finset.card_fin]
  have hgen : G.IsDistKResolvingSet j (S : Set V) := by
    rw [G.isDistKResolvingSet_iff_distK]; intro u v huv; by_contra hnot; push Not at hnot
    have hall : ∀ s : Fin k, G.dist (basis s) u = G.dist (basis s) v := fun s ↦ by
      have hs := hnot (basis s) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
      rw [hconn.distK_eq_min, hconn.distK_eq_min] at hs
      have h1 := (hbasis_dist s u).1; have h2 := (hbasis_dist s v).1; omega
    have hbox_ne_horn : ∀ {w₁ w₂ : V}, w₁.1 ∈ Q → w₂.1 ∈ horns →
        (∀ s, G.dist (basis s) w₁ = G.dist (basis s) w₂) → False := fun {w₁ w₂} hw₁ hw₂ heq ↦ by
      obtain ⟨t, i, hi, hinh⟩ := hhorn_mem hw₂; have h1 := (hbasis_dist t w₁).2.1 (hQ_mem.mp hw₁)
      have h2 := ((hbasis_dist t w₂).2.2 t i hi hinh).1 rfl; have h3 := heq t
      dsimp only [a, c] at h1 h2; omega
    apply huv; rcases Finset.mem_union.mp u.2 with huQ | huH <;>
      rcases Finset.mem_union.mp v.2 with hvQ | hvH
    · apply Subtype.ext; funext s; have h1 := (hbasis_dist s u).2.1 (hQ_mem.mp huQ)
      have h2 := (hbasis_dist s v).2.1 (hQ_mem.mp hvQ)
      have h3 := hall s; have h4 := (hQ_mem.mp huQ) s; have h5 := (hQ_mem.mp hvQ) s; omega
    · exact (hbox_ne_horn huQ hvH hall).elim
    · exact (hbox_ne_horn hvQ huH fun s ↦ (hall s).symm).elim
    · obtain ⟨t, i, hi, hinh⟩ := hhorn_mem huH; obtain ⟨t', i', hi', hinh'⟩ := hhorn_mem hvH
      have htt' : t = t' := by
        by_contra hne; have h1 := ((hbasis_dist t u).2.2 t i hi hinh).1 rfl
        have h2 := ((hbasis_dist t v).2.2 t' i' hi' hinh').2 (Ne.symm hne); have h3 := hall t; omega
      subst htt'; have hii' : i = i' := by
        have h1 := ((hbasis_dist t u).2.2 t i hi hinh).1 rfl
        have h2 := ((hbasis_dist t v).2.2 t i' hi' hinh').1 rfl; have h3 := hall t; omega
      subst hii'; apply Subtype.ext; funext r; by_cases hrt : r = t
      · subst hrt; rw [hinh.2.1, hinh'.2.1]
      · have h1 := ((hbasis_dist r u).2.2 t i hi hinh).2 (Ne.symm hrt)
        have h2 := ((hbasis_dist r v).2.2 t i hi hinh').2 (Ne.symm hrt)
        have h3 := hall r; have h4 := hinh.2.2 r hrt; have h5 := hinh'.2.2 r hrt; omega
  have hdim_le : G.distKDim j ≤ k := (distKDim_le_of_isDistKResolvingSet hgen).trans_eq hScard
  have hdim_eq : G.distKDim j = k := by
    by_contra hne; have hlt : G.distKDim j < k := by omega
    have hle_card := card_le_of_distKDim_eq G (j := j) rfl
    rw [natFloor_two_mul_div_three (j + 1), natCeil_div_three (j + 1), Fintype.card_coe,
      hV_card] at hle_card; set d := G.distKDim j
    have hpow := Nat.pow_lt_pow_right (by omega : 1 < 2 * (j + 1) / 3 + 1) hlt
    have hsum : d * ∑ i ∈ Finset.Icc 1 ((j + 1 + 2) / 3), (2 * i - 1) ^ (d - 1) ≤
        k * ∑ i ∈ Finset.Icc 1 ((j + 1 + 2) / 3), (2 * i - 1) ^ (k - 1) :=
      Nat.mul_le_mul (by omega) (Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        exact Nat.pow_le_pow_right (by omega : 0 < 2 * i - 1) (by omega : d - 1 ≤ k - 1))
    dsimp only [M] at hle_card; omega
  exact ⟨V, inferInstance, G, hconn, hdim_eq, by rw [Fintype.card_coe, hV_card]⟩

end MaximumOrderBounds
/-! ### 4. Remark 2.8 (Ternary Construction) and Corollary 2.9 (Subgraph Ratio) -/
section RemarkAndSubgraphRatio
/-- The excluded ternary string `w^(m)` matching the distance-`2` code of `b_m`: has `0` at
coordinate `m` and `1` at every coordinate `i ≠ m`. -/
def excludedTernaryWord (k : ℕ) (m : Fin k) : Fin k → Fin 3 := fun i ↦ if i = m then 0 else 1
private lemma excludedTernaryWord_injective (k : ℕ) :
    Function.Injective (excludedTernaryWord k) := by
  intro m₁ m₂ h; by_contra hne; have hm := congrFun h m₁; simp [excludedTernaryWord, hne] at hm
/-- Vertex type of the ternary construction in Remark 2.8: `k` pairs `(a_i, b_i)` together with
all ternary strings `w : Fin k → Fin 3` outside `Set.range (excludedTernaryWord k)`. -/
abbrev TernaryVert (k : ℕ) :=
  (Fin k ⊕ Fin k) ⊕ {w : Fin k → Fin 3 // w ∉ Set.range (excludedTernaryWord k)}
/-- The ternary graph of Remark 2.8 on `k + 3^k` vertices (`1 ≤ k`). -/
def ternaryGraph (k : ℕ) : SimpleGraph (TernaryVert k) where
  Adj u v := match u, v with
    | .inl (.inl i), .inl (.inr m) | .inl (.inr m), .inl (.inl i) => i = m
    | .inl (.inl i), .inr w | .inr w, .inl (.inl i) => w.1 i = 0
    | .inl (.inr m), .inr w | .inr w, .inl (.inr m) => w.1 m = 1
    | _, _ => False
  symm.symm := fun u v ↦ by
    rcases u with (i | m) | w <;> rcases v with (i' | m') | w' <;> simp [eq_comm]
  loopless := ⟨fun x h ↦ by rcases x with (i | m) | w <;> simp at h⟩
/-- The ternary construction of Remark 2.8 has exact order `k + 3^k` for every `k`. -/
theorem card_ternaryVert (k : ℕ) : Fintype.card (TernaryVert k) = k + 3 ^ k := by
  classical
  have hrange : (Finset.univ.image (excludedTernaryWord k)).card = k := by
    rw [Finset.card_image_of_injective _ (excludedTernaryWord_injective k), Finset.card_fin]
  have hcomp : Fintype.card {w : Fin k → Fin 3 // w ∉ Set.range (excludedTernaryWord k)} =
      3 ^ k - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hset : Fintype.card {w : Fin k → Fin 3 // w ∈ Set.range (excludedTernaryWord k)} =
        Fintype.card (Finset.univ.image (excludedTernaryWord k)) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ by simp [Set.mem_range])
    rw [hset, Fintype.card_coe, hrange]
  have hle : k ≤ 3 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hcomp]; omega
private lemma exists_zero_ternaryWord {k : ℕ} (hk : k = 1 ∨ 3 ≤ k) {i m : Fin k} (him : i ≠ m) :
    ∃ w : {w : Fin k → Fin 3 // w ∉ Set.range (excludedTernaryWord k)}, w.1 i = 0 ∧ w.1 m = 0 := by
  rcases hk with rfl | hk3
  · exact (him (Subsingleton.elim i m)).elim
  · obtain ⟨l, hl, hlm⟩ : ∃ l : Fin k, l ∈ Finset.univ.erase i ∧ l ≠ m :=
      Finset.exists_mem_ne (by simp [Finset.card_erase_of_mem]; omega) m
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    refine ⟨⟨fun _ ↦ 0, ?_⟩, rfl, rfl⟩; rintro ⟨r, hr⟩; have hlr : l ≠ r := by
      rintro rfl; have hmr := congrFun hr m; simp [excludedTernaryWord, hlm.symm] at hmr
    have hl0 := congrFun hr l; simp [excludedTernaryWord, hlr] at hl0
private lemma ternaryGraph_two_le_dist {k : ℕ} {u v : TernaryVert k}
    (hreach : (ternaryGraph k).Reachable u v) (hne : u ≠ v) (hnadj : ¬(ternaryGraph k).Adj u v) :
    2 ≤ (ternaryGraph k).dist u v := by
  by_contra hlt; have hle1 : (ternaryGraph k).dist u v ≤ 1 := by omega
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist; rw [← hp] at hle1
  cases p with
  | nil => exact hne rfl
  | cons h1 q => cases q with | nil => exact hnadj h1 | cons _ _ => simp at hle1
private lemma ternaryGraph_dist_a_a {k : ℕ} (hk : k = 1 ∨ 3 ≤ k) (i m : Fin k) :
    (ternaryGraph k).dist (.inl (.inl i)) (.inl (.inl m)) = if i = m then 0 else 2 := by
  split_ifs with him
  · subst him; exact (ternaryGraph k).dist_self
  · obtain ⟨w₀, hwi, hwm⟩ := exists_zero_ternaryWord hk him
    have hadj1 : (ternaryGraph k).Adj (.inl (.inl i)) (.inr w₀) := hwi
    have hadj2 : (ternaryGraph k).Adj (.inr w₀) (.inl (.inl m)) := hwm
    exact le_antisymm (dist_le (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)))
      (ternaryGraph_two_le_dist (hadj1.reachable.trans hadj2.reachable)
        (by simp [him]) (by simp [ternaryGraph]))
private lemma ternaryGraph_dist_a_b {k : ℕ} (hk : k = 1 ∨ 3 ≤ k) (i m : Fin k) :
    (ternaryGraph k).dist (.inl (.inl i)) (.inl (.inr m)) = if i = m then 1 else 2 := by
  split_ifs with him
  · subst him; exact (ternaryGraph k).dist_eq_one_iff_adj.mpr
      (rfl : (ternaryGraph k).Adj (.inl (.inl i)) (.inl (.inr i)))
  · have hhex : ∃ w : {w : Fin k → Fin 3 // w ∉ Set.range (excludedTernaryWord k)},
        w.1 i = 0 ∧ w.1 m = 1 := by
      rcases hk with rfl | hk3
      · exact (him (Subsingleton.elim i m)).elim
      · obtain ⟨l, hl, hlm⟩ : ∃ l : Fin k, l ∈ Finset.univ.erase i ∧ l ≠ m :=
          Finset.exists_mem_ne (by simp [Finset.card_erase_of_mem]; omega) m
        have hli : l ≠ i := (Finset.mem_erase.mp hl).1
        refine ⟨⟨fun c ↦ if c = i then 0 else if c = m then 1 else 2, ?_⟩,
          by simp, by simp [Ne.symm him]⟩
        rintro ⟨r, hr⟩; have hlc := congrFun hr l; by_cases hlr : l = r
        · subst hlr; simp [excludedTernaryWord, hli, hlm] at hlc
        · simp [excludedTernaryWord, hlr, hli, hlm] at hlc
    obtain ⟨w, hwi, hwm⟩ := hhex; have hadj1 : (ternaryGraph k).Adj (.inl (.inl i)) (.inr w) := hwi
    have hadj2 : (ternaryGraph k).Adj (.inr w) (.inl (.inr m)) := hwm
    exact le_antisymm (dist_le (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)))
      (ternaryGraph_two_le_dist (hadj1.reachable.trans hadj2.reachable) (by simp)
        (by simp [ternaryGraph, him]))
private lemma ternaryGraph_distK_a_w (k : ℕ) (i : Fin k)
    (w : {w : Fin k → Fin 3 // w ∉ Set.range (excludedTernaryWord k)}) :
    (ternaryGraph k).distK 2 (.inl (.inl i)) (.inr w) = (w.1 i).val + 1 := by
  have hwlt := (w.1 i).isLt; interval_cases hval : (w.1 i).val
  · have hadj : (ternaryGraph k).Adj (.inl (.inl i)) (.inr w) := Fin.ext hval
    rw [distK_eq_min_of_reachable hadj.reachable,
      (ternaryGraph k).dist_eq_one_iff_adj.mpr hadj]; simp
  · have hadj1 : (ternaryGraph k).Adj (.inl (.inl i)) (.inl (.inr i)) := rfl
    have hadj2 : (ternaryGraph k).Adj (.inl (.inr i)) (.inr w) := Fin.ext hval
    have hreach := hadj1.reachable.trans hadj2.reachable; rw [distK_eq_min_of_reachable hreach]
    have hle2 := dist_le (Walk.cons hadj1 (Walk.cons hadj2 Walk.nil))
    have hge2 := ternaryGraph_two_le_dist hreach (by simp)
      (by simp only [ternaryGraph]; intro h; rw [h] at hval; omega)
    rw [le_antisymm hle2 hge2]; simp
  · by_cases hreach : (ternaryGraph k).Reachable (.inl (.inl i)) (.inr w)
    · rw [distK_eq_min_of_reachable hreach]
      have hge3 : 3 ≤ (ternaryGraph k).dist (.inl (.inl i)) (.inr w) := by
        by_contra hlt; have hle2 : (ternaryGraph k).dist (.inl (.inl i)) (.inr w) ≤ 2 := by omega
        obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist; rw [← hp] at hle2
        cases p with
        | cons h1 q1 => cases q1 with
          | nil => simp only [ternaryGraph] at h1; rw [h1] at hval; omega
          | cons h2 q2 => cases q2 with
            | nil =>
              rename_i z₁; rcases z₁ with (j | j) | w' <;> simp only [ternaryGraph] at h1 h2
              subst h1; rw [h2] at hval; omega
            | cons _ _ => simp at hle2
      simpa using Nat.min_eq_right hge3
    · rw [distK_eq_add_one_of_not_reachable hreach]
/-- **Remark 2.8**: For `k = 1` and every `3 ≤ k`, the ternary construction `ternaryGraph k` has
order `k + 3^k` and `distKDim (ternaryGraph k) 2 = k`. -/
theorem ternary_construction_distTwoDim {k : ℕ} (hk : k = 1 ∨ 3 ≤ k) :
    Fintype.card (TernaryVert k) = k + 3 ^ k ∧ (ternaryGraph k).distKDim 2 = k := by
  refine ⟨card_ternaryVert k, le_antisymm ?_ ?_⟩
  · let S : Finset (TernaryVert k) := Finset.univ.image fun i : Fin k ↦ .inl (.inl i)
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)),
        Finset.card_fin]
    have hgen : (ternaryGraph k).IsDistKResolvingSet 2 (S : Set (TernaryVert k)) := by
      rw [(ternaryGraph k).isDistKResolvingSet_iff_distK]
      have hcode_a : ∀ i m : Fin k,
          (ternaryGraph k).distK 2 (.inl (.inl i)) (.inl (.inl m)) = if i = m then 0 else 2 := by
        intro i m; split_ifs with him
        · subst him; exact (ternaryGraph k).distK_self 2 _
        · have hd := ternaryGraph_dist_a_a hk i m; simp only [him, ↓reduceIte] at hd
          have hreach : (ternaryGraph k).Reachable (.inl (.inl i)) (.inl (.inl m)) := by
            by_contra hnr; rw [(ternaryGraph k).dist_eq_zero_of_not_reachable hnr] at hd; omega
          rw [distK_eq_min_of_reachable hreach, hd]; simp
      have hcode_b : ∀ i m : Fin k,
          (ternaryGraph k).distK 2 (.inl (.inl i)) (.inl (.inr m)) = if i = m then 1 else 2 := by
        intro i m; have hd := ternaryGraph_dist_a_b hk i m
        have hreach : (ternaryGraph k).Reachable (.inl (.inl i)) (.inl (.inr m)) := by
          by_contra hnr; rw [(ternaryGraph k).dist_eq_zero_of_not_reachable hnr] at hd
          split_ifs at hd
        rw [distK_eq_min_of_reachable hreach, hd]; split_ifs <;> simp
      intro x y hxy; by_contra hnot; push Not at hnot
      have hforall : ∀ i : Fin k, (ternaryGraph k).distK 2 (.inl (.inl i)) x =
            (ternaryGraph k).distK 2 (.inl (.inl i)) y := fun i ↦
        hnot (.inl (.inl i)) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have hexcl : ∀ (w : {w : Fin k → Fin 3 // w ∉ Set.range (excludedTernaryWord k)})
          (m : Fin k), (∀ i, (w.1 i).val + 1 = if i = m then 1 else 2) → False := fun w m h ↦
        w.2 ⟨m, funext fun i ↦ by
          have hi := h i; simp only [excludedTernaryWord]
          split_ifs at hi with him <;> simp only [him, ↓reduceIte] at hi ⊢ <;>
            ext <;> dsimp <;> omega⟩
      apply hxy; rcases x with (i₁ | m₁) | w₁ <;> rcases y with (i₂ | m₂) | w₂
      · congr 2; by_contra hne; have hi := hforall i₁; rw [hcode_a, hcode_a] at hi; simp [hne] at hi
      · exfalso; have hi := hforall i₁; rw [hcode_a, hcode_b] at hi; split_ifs at hi <;> omega
      · exfalso; have hi := hforall i₁; rw [hcode_a, ternaryGraph_distK_a_w] at hi; simp at hi
      · exfalso; have hm := hforall m₁; rw [hcode_b, hcode_a] at hm; split_ifs at hm <;> omega
      · congr 2; by_contra hne; have hm := hforall m₁; rw [hcode_b, hcode_b] at hm; simp [hne] at hm
      · exfalso; exact hexcl w₂ m₁ fun i ↦ by
          have hi := hforall i; rwa [hcode_b, ternaryGraph_distK_a_w, eq_comm] at hi
      · exfalso; have hi := hforall i₂; rw [ternaryGraph_distK_a_w, hcode_a] at hi; simp at hi
      · exfalso; exact hexcl w₁ m₂ fun i ↦ by
          have hi := hforall i; rwa [ternaryGraph_distK_a_w, hcode_b] at hi
      · congr 1; apply Subtype.ext; funext i
        have hi := hforall i; rw [ternaryGraph_distK_a_w, ternaryGraph_distK_a_w] at hi; ext; omega
    exact (distKDim_le_of_isDistKResolvingSet hgen).trans_eq hScard
  · by_contra hlt; have hle : (ternaryGraph k).distKDim 2 ≤ k - 1 := by omega
    rcases eq_or_ne ((ternaryGraph k).distKDim 2) 0 with h0 | hne0
    · obtain ⟨S, hcard, hS⟩ := (ternaryGraph k).exists_finset_card_eq_distKDim 2
      rw [h0] at hcard; rw [(ternaryGraph k).isDistKResolvingSet_iff_distK] at hS
      have hkpos : 0 < k := by omega
      obtain ⟨v, hv, -⟩ := hS (x := (.inl (.inl ⟨0, hkpos⟩) : TernaryVert k))
        (y := .inl (.inr ⟨0, hkpos⟩)) (by simp)
      have hposS : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩; omega
    · have h := card_le_of_distKDim_eq (ternaryGraph k) (j := 2) rfl; rw [card_ternaryVert] at h
      rw [natFloor_two_mul_div_three, natCeil_div_three] at h
      simp only [Finset.Icc_self, Finset.sum_singleton, mul_one,
        show (2 + 1 : ℕ) = 3 from rfl, Nat.reduceSub, one_pow] at h
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hle
      have h3 : 3 * 3 ^ (k - 1) = 3 ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
/-- **Corollary 2.9**: For all positive integers `1 ≤ k` and `N`, there exist finite connected
graphs `H` and `G` with an induced embedding `H ↪g G` such that `N * G.distKDim k < H.distKDim k`
(and `(H.distKDim k : ℝ) / (G.distKDim k : ℝ) > N`). -/
theorem subgraph_distKDim_ratio_unbounded {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∃ (VH VG : Type) (_ : Fintype VH) (_ : Fintype VG)
      (H : SimpleGraph VH) (G : SimpleGraph VG),
      H.Connected ∧ G.Connected ∧ Nonempty (H ↪g G) ∧ N * G.distKDim k < H.distKDim k ∧
        (N : ℝ) < (H.distKDim k : ℝ) / (G.distKDim k : ℝ) := by
  let m : ℕ := 2 * N + 3; let VH := {p : Fin m × Fin m // p.2.val ≤ p.1.val}
  let H : SimpleGraph VH := ⊤; let VG := VH ⊕ Fin m; let G : SimpleGraph VG :=
    { Adj := fun u v ↦ match u, v with
        | .inl x, .inl y => x ≠ y
        | .inl x, .inr i | .inr i, .inl x => x.1.1 = i ∨ x.1.2 = i
        | .inr _, .inr _ => False
      symm.symm := fun u v ↦ by rcases u with x | i <;> rcases v with y | j <;> simp [ne_comm]
      loopless := ⟨fun x h ↦ by rcases x with x | i <;> simp at h⟩ }
  have hcard_VH : Fintype.card VH = m * (m + 1) / 2 := by
    have he : VH ≃ Σ i : Fin m, Fin (i.val + 1) :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2.val, Nat.lt_succ_of_le x.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, ⟨p.2.val, by omega⟩), Nat.le_of_lt_succ p.2.isLt⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr he, Fintype.card_sigma]; simp only [Fintype.card_fin]
    have hsum : ∀ n : ℕ, ∑ i : Fin n, (i.val + 1) = n * (n + 1) / 2 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
        have : n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 1 + 1) := by ring
        omega
    exact hsum m
  have hcard_val : Fintype.card VH = 2 * N * N + 7 * N + 6 := by
    rw [hcard_VH, show m * (m + 1) = 2 * (2 * N * N + 7 * N + 6) by dsimp only [m]; ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hntVH : Nontrivial VH := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hH_conn : H.Connected := connected_top; have hH_diam : H.diam = 1 := diam_top
  have hH_dim : H.distKDim k = Fintype.card VH - 1 := by
    refine le_antisymm (H.distKDim_le_card_sub_one_of_connected hH_conn (by omega) k) ?_
    rw [(obs_diam hH_conn).1 (Or.inl hH_diam) k hk]
    obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_metricDim; rw [← hcard]; by_contra hlt
    have hle : 2 ≤ (Finset.univ \ S).card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S); simp at this; omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hle
    have htwin : H.IsTwin u w := (isTwin_iff_forall_adj_of_ne H u w).mpr
      ⟨huw, fun z hzu hzw ↦ by simp [H, hzu.symm, hzw.symm]⟩
    rcases hS.inter_pair_nonempty_of_isTwin htwin with ⟨z, hzS, rfl | rfl⟩
    · exact (Finset.mem_sdiff.mp hu).2 hzS
    · exact (Finset.mem_sdiff.mp hw).2 hzS
  let diag : Fin m → VH := fun i ↦ ⟨(i, i), le_rfl⟩
  have hadj_rd : ∀ {u v : VG}, G.Adj u v → G.Reachable u v ∧ G.dist u v ≤ 2 := fun h ↦
    ⟨h.reachable, (G.dist_eq_one_iff_adj.mpr h) ▸ by omega⟩
  have hwalk2_rd : ∀ {u w v : VG}, G.Adj u w → G.Adj w v → G.Reachable u v ∧ G.dist u v ≤ 2 :=
    fun h1 h2 ↦ ⟨h1.reachable.trans h2.reachable, dist_le (Walk.cons h1 (Walk.cons h2 .nil))⟩
  have hadj_diag : ∀ j : Fin m, G.Adj (.inl (diag j)) (.inr j) := fun j ↦ Or.inl rfl
  have hadj_pair_l : ∀ {i j : Fin m} (h : j ≤ i), G.Adj (.inr i) (.inl ⟨(i, j), h⟩) :=
    fun _ ↦ Or.inl rfl
  have hadj_pair_r : ∀ {i j : Fin m} (h : i ≤ j), G.Adj (.inr i) (.inl ⟨(j, i), h⟩) :=
    fun _ ↦ Or.inr rfl
  have hG_rd : ∀ u v : VG, G.Reachable u v ∧ G.dist u v ≤ 2 := by
    intro u v; rcases u with x | i <;> rcases v with y | j
    · by_cases hxy : x = y
      · subst hxy; exact ⟨Reachable.refl _, by simp⟩
      · exact hadj_rd (hxy : G.Adj (.inl x) (.inl y))
    · by_cases hxj : x.1.1 = j ∨ x.1.2 = j
      · exact hadj_rd (hxj : G.Adj (.inl x) (.inr j))
      · exact hwalk2_rd
          (fun h : x = diag j ↦ hxj (Or.inl (congrArg (fun z : VH ↦ z.1.1) h))) (hadj_diag j)
    · by_cases hxi : y.1.1 = i ∨ y.1.2 = i
      · exact hadj_rd (hxi : G.Adj (.inr i) (.inl y))
      · exact hwalk2_rd (hadj_diag i).symm
          (fun h : diag i = y ↦ hxi (Or.inl (congrArg (fun z : VH ↦ z.1.1) h.symm)))
    · by_cases hij : i = j
      · subst hij; exact ⟨Reachable.refl _, by simp⟩
      · rcases le_total i j with h | h
        · exact hwalk2_rd (hadj_pair_r h) (hadj_pair_l h).symm
        · exact hwalk2_rd (hadj_pair_l h) (hadj_pair_r h).symm
  have hG_conn : G.Connected := Connected.mk fun u v ↦ (hG_rd u v).1
  have hG_diam_le2 : G.diam ≤ 2 := by
    rw [diam]; refine ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun u v ↦ ?_)
    rw [← (hG_conn u v).coe_dist_eq_edist]; exact Nat.cast_le.mpr (hG_rd u v).2
  have hG_dim_eq : G.distKDim k = G.metricDim := hG_conn.distKDim_eq_metricDim_of_diam_le (by omega)
  let S_G : Finset VG := Finset.univ.image Sum.inr; have hSG_card : S_G.card = m := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  have hSG_gen : G.IsMetricGenerator (S_G : Set VG) := by
    rw [hG_conn.isMetricGenerator_iff_dist]; intro u v huv; by_contra hnot; push Not at hnot
    have hall : ∀ i : Fin m, G.dist (.inr i) u = G.dist (.inr i) v :=
      fun i ↦ hnot (.inr i) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    apply huv; rcases u with x | i <;> rcases v with y | j
    · congr 1; apply Subtype.ext
      have h1 : G.dist (.inr x.1.1) (.inl x) = 1 := G.dist_eq_one_iff_adj.mpr (Or.inl rfl)
      have h2 : G.dist (.inr x.1.2) (.inl x) = 1 := G.dist_eq_one_iff_adj.mpr (Or.inr rfl)
      rw [hall x.1.1] at h1; rw [hall x.1.2] at h2
      have hy1 : y.1.1 = x.1.1 ∨ y.1.2 = x.1.1 := G.dist_eq_one_iff_adj.mp h1
      have hy2 : y.1.1 = x.1.2 ∨ y.1.2 = x.1.2 := G.dist_eq_one_iff_adj.mp h2
      have hxle : x.1.2.val ≤ x.1.1.val := x.2; have hyle : y.1.2.val ≤ y.1.1.val := y.2
      rcases hy1 with h1' | h1' <;> rcases hy2 with h2' | h2'
      · have heq : x.1.2 = x.1.1 := h2'.symm.trans h1'
        have hy2d : G.dist (.inr y.1.2) (.inl x) = 1 :=
          hall y.1.2 ▸ G.dist_eq_one_iff_adj.mpr (Or.inr rfl)
        rcases G.dist_eq_one_iff_adj.mp hy2d with h | h
        · exact Prod.ext h1'.symm (heq.trans h)
        · exact Prod.ext h1'.symm h
      · exact Prod.ext h1'.symm h2'.symm
      · have h1v := congrArg Fin.val h1'; have h2v := congrArg Fin.val h2'; ext <;> omega
      · have heq : x.1.2 = x.1.1 := h2'.symm.trans h1'
        have hy1d : G.dist (.inr y.1.1) (.inl x) = 1 :=
          hall y.1.1 ▸ G.dist_eq_one_iff_adj.mpr (Or.inl rfl)
        rcases G.dist_eq_one_iff_adj.mp hy1d with h | h
        · exact Prod.ext h h2'.symm
        · exact Prod.ext (heq.symm.trans h) h2'.symm
    · exfalso; have hj := hall j; rw [G.dist_self] at hj
      exact absurd (hG_conn.dist_eq_zero_iff.mp hj) (by simp)
    · exfalso; have hi := hall i; rw [G.dist_self] at hi
      exact absurd (hG_conn.dist_eq_zero_iff.mp hi.symm) (by simp)
    · congr 1; have hi := hall i; rw [G.dist_self] at hi
      exact Sum.inr.inj (hG_conn.dist_eq_zero_iff.mp hi.symm)
  have hG_dim_le : G.distKDim k ≤ m :=
    hG_dim_eq ▸ (metricDim_le_of_isMetricGenerator hSG_gen).trans_eq hSG_card
  have hG_dim_pos : 1 ≤ G.distKDim k := by
    have : Nontrivial VG := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_sum, Fintype.card_fin]; dsimp only [m]; omega)
    exact G.one_le_distKDim_of_nontrivial k
  have hstrict : N * G.distKDim k < H.distKDim k := by
    have hmul : N * G.distKDim k ≤ N * (2 * N + 3) := Nat.mul_le_mul_left N hG_dim_le
    rw [hH_dim, hcard_val]; zify [show 1 ≤ 2 * N * N + 7 * N + 6 by omega]; nlinarith
  have hreal : (N : ℝ) < (H.distKDim k : ℝ) / (G.distKDim k : ℝ) := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hG_dim_pos)]; exact_mod_cast hstrict
  exact ⟨VH, VG, inferInstance, inferInstance, H, G, hH_conn, hG_conn,
    ⟨⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩⟩, hstrict, hreal⟩
end RemarkAndSubgraphRatio
/-! ### 5. Grid Graphs and Separation of `dim`, `dim_k`, and `dim_1` (Propositions 2.10–2.12) -/
section GridGraphs
open Combinatorics.Grid

/-- **Proposition 2.10**: For `2 ≤ m` and `2 ≤ n`, the metric dimension of the
grid graph `rectGridGraph m n` (`P_m □ P_n`) equals `2`. -/
theorem dim_grid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (rectGridGraph m n).metricDim = 2 := by
  obtain ⟨hm1, hn1⟩ : 1 ≤ m ∧ 1 ≤ n := ⟨by omega, by omega⟩
  have hconn := connected_rectGridGraph_of_pos hm1 hn1; refine le_antisymm ?_ ?_
  · let s₀ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let s₁ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
    let S : Finset (Fin m × Fin n) := {s₀, s₁}
    have hgen : (rectGridGraph m n).IsMetricGenerator (S : Set (Fin m × Fin n)) := by
      rw [hconn.isMetricGenerator_iff_dist]; intro x y hxy; by_contra hnot; push Not at hnot
      have h0 := hnot s₀ (Finset.mem_coe.mpr (by simp [S]))
      have h1 := hnot s₁ (Finset.mem_coe.mpr (by simp [S]))
      rw [rectGridGraph_dist, rectGridGraph_dist, rectGridDist_def, rectGridDist_def] at h0 h1
      dsimp only [s₀, s₁] at h0 h1
      have hcoord : x.1.val = y.1.val ∧ x.2.val = y.2.val := by
        have hx0 := x.1.isLt; have hy0 := y.1.isLt
        have hx1 := x.2.isLt; have hy1 := y.2.isLt; omega
      exact hxy (Prod.ext (Fin.ext hcoord.1) (Fin.ext hcoord.2))
    exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
  · by_contra hlt; have hle1 : (rectGridGraph m n).metricDim ≤ 1 := by omega
    have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm1⟩, ⟨0, hn1⟩)⟩
    obtain ⟨S, hcard, hS⟩ := (rectGridGraph m n).exists_finset_card_eq_metricDim
    rw [hconn.isMetricGenerator_iff_dist] at hS
    rcases Finset.card_le_one_iff_subset_singleton.mp (hcard ▸ hle1) with ⟨v, hv⟩
    have hv_eq : ∀ u ∈ S, u = v := fun u hu ↦ Finset.mem_singleton.mp (hv hu)
    have hcontra : ∀ (x y : Fin m × Fin n),
        x.1.val ≠ y.1.val → (rectGridGraph m n).dist v x = (rectGridGraph m n).dist v y →
          False := by
      intro x y hne heq
      obtain ⟨u, huS, hdiff⟩ := hS (fun h ↦ hne (congrArg (fun p : Fin m × Fin n ↦ p.1.val) h))
      exact hdiff ((hv_eq u (Finset.mem_coe.mp huS)).symm ▸ heq)
    have hv0_lt := v.1.isLt; have hv1_lt := v.2.isLt
    by_cases hv0 : v.1.val = 0 <;> by_cases hv1 : v.2.val = 0
    · exact hcontra (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) (by dsimp; omega)
        (by rw [rectGridGraph_dist, rectGridGraph_dist, rectGridDist_def, rectGridDist_def]; dsimp
            omega)
    · exact hcontra (⟨1, by omega⟩, v.2) (⟨0, by omega⟩, ⟨v.2.val - 1, by omega⟩) (by dsimp; omega)
        (by rw [rectGridGraph_dist, rectGridGraph_dist, rectGridDist_def, rectGridDist_def]; dsimp
            omega)
    · exact hcontra (⟨v.1.val - 1, by omega⟩, v.2) (v.1, ⟨1, by omega⟩) (by dsimp; omega)
        (by rw [rectGridGraph_dist, rectGridGraph_dist, rectGridDist_def, rectGridDist_def]; dsimp
            omega)
    · exact hcontra (⟨v.1.val - 1, by omega⟩, v.2) (v.1, ⟨v.2.val - 1, by omega⟩) (by dsimp; omega)
        (by rw [rectGridGraph_dist, rectGridGraph_dist, rectGridDist_def, rectGridDist_def]; dsimp
            omega)

private lemma exists_uncovered_blocks {m B : ℕ}
    (S : Finset (Fin m × Fin m)) (r : ℕ) (hS : S.card + r ≤ (m / B) ^ 2) :
    ∃ U : Finset (Fin (m / B) × Fin (m / B)), r ≤ U.card ∧
      ∀ p ∈ U, ∀ v ∈ S, ¬(v.1.val / B = p.1.val ∧ v.2.val / B = p.2.val) := by
  set q := m / B
  let proj : Fin m × Fin m → Option (Fin q × Fin q) := fun v ↦
    if h : v.1.val / B < q ∧ v.2.val / B < q then
      some (⟨v.1.val / B, h.1⟩, ⟨v.2.val / B, h.2⟩) else none
  let covered : Finset (Fin q × Fin q) :=
    S.biUnion fun v ↦ match proj v with | some p => {p} | none => ∅
  have hcov_card : covered.card ≤ S.card := Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split <;> simp).trans (by simp))
  have huniv_card : (Finset.univ : Finset (Fin q × Fin q)).card = q ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  refine ⟨Finset.univ \ covered, ?_, fun p hp v hv ⟨ha, hb⟩ ↦ ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ covered); omega
  · apply (Finset.mem_sdiff.mp hp).2; refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    have h1 : v.1.val / B < q := ha ▸ p.1.isLt; have h2 : v.2.val / B < q := hb ▸ p.2.isLt
    simp [proj, ha, hb]

/-- **Theorem 2.11**: For `2 ≤ m`, the distance-`1` dimension (adjacency
dimension) of `P_m □ P_m` satisfies `(m / 4) ^ 2 ≤ dim_1(P_m □ P_m) ≤ m ^ 2` (`Θ(m^2)`), and
`dim_1(P_m □ P_m) / dim(P_m □ P_m)` can be arbitrarily large with respect to `m`. -/
theorem adim_grid :
    (∀ {m : ℕ}, 2 ≤ m →
      (m / 4) ^ 2 ≤ (rectGridGraph m m).distKDim 1 ∧ (rectGridGraph m m).distKDim 1 ≤ m ^ 2) ∧
    (∀ C : ℕ, ∃ m ≥ 2,
      (C : ℝ) < ((rectGridGraph m m).distKDim 1 : ℝ) / ((rectGridGraph m m).metricDim : ℝ)) := by
  have hbounds : ∀ {m : ℕ}, 2 ≤ m →
      (m / 4) ^ 2 ≤ (rectGridGraph m m).distKDim 1 ∧ (rectGridGraph m m).distKDim 1 ≤ m ^ 2 := by
    intro m hm; refine ⟨?_, ?_⟩
    · by_cases hm4 : m < 4
      · rw [Nat.div_eq_of_lt hm4]; simp
      · obtain ⟨S, hScard, hS⟩ := (rectGridGraph m m).exists_finset_card_eq_distKDim 1
        rw [← hScard]; by_contra hlt
        obtain ⟨U, hUcard, hmiss⟩ := exists_uncovered_blocks (B := 4) S 1 (by omega)
        obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        have h4 : 4 * (m / 4) ≤ m := Nat.mul_div_le m 4
        let u₁ : Fin m × Fin m := (⟨4 * a.val + 1, by omega⟩, ⟨4 * b.val + 1, by omega⟩)
        let u₂ : Fin m × Fin m := (⟨4 * a.val + 2, by omega⟩, ⟨4 * b.val + 2, by omega⟩)
        have hu12 : u₁ ≠ u₂ := fun h ↦ by
          have h0 := congrArg Prod.fst h; simp [u₁, u₂, Fin.ext_iff] at h0
        have hconn := connected_rectGridGraph_of_pos (by omega : 1 ≤ m) (by omega : 1 ≤ m)
        rw [(rectGridGraph m m).isDistKResolvingSet_iff_distK] at hS
        obtain ⟨v, hvS, hdiff⟩ := hS hu12; apply hdiff
        have hmv := hmiss ⟨a, b⟩ hab v (Finset.mem_coe.mp hvS)
        have hd1 : 2 ≤ (rectGridGraph m m).dist v u₁ := by
          rw [rectGridGraph_dist, rectGridDist_def]; simp only [u₁] at *; omega
        have hd2 : 2 ≤ (rectGridGraph m m).dist v u₂ := by
          rw [rectGridGraph_dist, rectGridDist_def]; simp only [u₂] at *; omega
        rw [hconn.distK_eq_min, hconn.distK_eq_min]; omega
    · exact ((rectGridGraph m m).distKDim_le_card 1).trans_eq
        (by rw [Fintype.card_prod, Fintype.card_fin, sq])
  refine ⟨fun hm ↦ hbounds hm, fun C ↦ ?_⟩; let m := 4 * (C + 2); refine ⟨m, by omega, ?_⟩
  rw [dim_grid (by omega) (by omega)]
  have hlow : (C + 2) ^ 2 ≤ (rectGridGraph m m).distKDim 1 := by
    have h0 := (hbounds (by omega : 2 ≤ m)).1; rwa [show m / 4 = C + 2 by omega] at h0
  have hlt : C * 2 < (rectGridGraph m m).distKDim 1 := by nlinarith
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℕ))]; exact_mod_cast hlt

private def absDiff (u v : ℕ) : ℕ := if u ≤ v then v - u else u - v
private lemma natAbs_sub_eq_absDiff (u v : ℕ) :
    Int.natAbs ((u : ℤ) - (v : ℤ)) = absDiff u v := by dsimp only [absDiff]; split_ifs <;> omega
private lemma block_center_dist {k B q x : ℕ} (hB : B = 2 * k + 1) (hq : x / B ≠ q) :
    k + 1 ≤ absDiff x (B * q + k) := by
  subst hB; have hdiv : (2 * k + 1) * (x / (2 * k + 1)) ≤ x := Nat.mul_div_le x (2 * k + 1)
  have hlt : x < (2 * k + 1) * (x / (2 * k + 1)) + (2 * k + 1) :=
    Nat.lt_mul_div_succ x (by omega : 0 < 2 * k + 1)
  dsimp only [absDiff]; rcases Nat.lt_or_gt_of_ne hq with h1 | h2
  · have hm := Nat.mul_le_mul_left (2 * k + 1) (Nat.succ_le_of_lt h1)
    rw [Nat.mul_succ] at hm; split_ifs <;> omega
  · have hm := Nat.mul_le_mul_left (2 * k + 1) (Nat.succ_le_of_lt h2)
    rw [Nat.mul_succ] at hm; split_ifs <;> omega
private lemma absDiff_between_eq {A C x y : ℕ}
    (hy : (A ≤ y ∧ y ≤ C) ∨ (C ≤ y ∧ y ≤ A))
    (heqC : absDiff A x + absDiff C x = absDiff A y + absDiff C y)
    (heqA : absDiff A x = absDiff A y) : x = y := by
  dsimp only [absDiff] at heqC heqA ⊢; split_ifs at heqC heqA ⊢ <;> omega
private lemma absDiff_between_sum {A C y : ℕ} (hy : (A ≤ y ∧ y ≤ C) ∨ (C ≤ y ∧ y ≤ A)) :
    absDiff A y + absDiff C y = absDiff A C := by dsimp only [absDiff]; split_ifs <;> omega
private lemma absDiff_triangle {A C x : ℕ} : absDiff A C ≤ absDiff A x + absDiff C x := by
  dsimp only [absDiff]; split_ifs <;> omega
private lemma absDiff_add_opp {A C O x : ℕ}
    (hAC : (A ≤ C ∧ C ≤ O) ∨ (O ≤ C ∧ C ≤ A))
    (heq : absDiff A x + absDiff C x = absDiff A C) :
    absDiff A x + absDiff O x = absDiff O A := by
  dsimp only [absDiff] at heq ⊢; split_ifs at heq ⊢ <;> omega
private lemma grid_quad_resolve (A₀ C₀ O₀ A₁ C₁ O₁ x₀ x₁ y₀ y₁ : ℕ)
    (hAC₀ : (A₀ ≤ C₀ ∧ C₀ ≤ O₀) ∨ (O₀ ≤ C₀ ∧ C₀ ≤ A₀))
    (hAC₁ : (A₁ ≤ C₁ ∧ C₁ ≤ O₁) ∨ (O₁ ≤ C₁ ∧ C₁ ≤ A₁))
    (hy₀ : (A₀ ≤ y₀ ∧ y₀ ≤ C₀) ∨ (C₀ ≤ y₀ ∧ y₀ ≤ A₀))
    (hy₁ : (A₁ ≤ y₁ ∧ y₁ ≤ C₁) ∨ (C₁ ≤ y₁ ∧ y₁ ≤ A₁))
    (hC : absDiff C₀ x₀ + absDiff C₁ x₁ = absDiff C₀ y₀ + absDiff C₁ y₁)
    (hAA : absDiff A₀ x₀ + absDiff A₁ x₁ = absDiff A₀ y₀ + absDiff A₁ y₁)
    (hAO : (absDiff A₀ x₀ + absDiff O₁ x₁ = absDiff A₀ y₀ + absDiff O₁ y₁) ∨
           (absDiff O₀ x₀ + absDiff A₁ x₁ = absDiff O₀ y₀ + absDiff A₁ y₁)) :
    x₀ = y₀ ∧ x₁ = y₁ := by
  have hsum₀ := absDiff_between_sum hy₀; have hsum₁ := absDiff_between_sum hy₁
  have htri₀ := absDiff_triangle (A := A₀) (C := C₀) (x := x₀)
  have htri₁ := absDiff_triangle (A := A₁) (C := C₁) (x := x₁)
  have heqC₀ : absDiff A₀ x₀ + absDiff C₀ x₀ = absDiff A₀ y₀ + absDiff C₀ y₀ := by omega
  have heqC₁ : absDiff A₁ x₁ + absDiff C₁ x₁ = absDiff A₁ y₁ + absDiff C₁ y₁ := by omega
  have hOA₀ := absDiff_add_opp hAC₀ (heqC₀.trans hsum₀)
  have hOA₁ := absDiff_add_opp hAC₁ (heqC₁.trans hsum₁)
  have hOA₀y := absDiff_add_opp hAC₀ hsum₀; have hOA₁y := absDiff_add_opp hAC₁ hsum₁
  exact ⟨absDiff_between_eq hy₀ heqC₀ (by omega), absDiff_between_eq hy₁ heqC₁ (by omega)⟩
private lemma absDiff_mid_le {k L y : ℕ} (hL : L ≤ y) (hR : y ≤ L + (k - 1)) :
    absDiff (L + k / 2) y ≤ k / 2 := by
  dsimp only [absDiff]; by_cases h : L + k / 2 ≤ y <;> simp [h] <;> omega
private lemma grid_cell_resolve {k L₀ L₁ x₀ x₁ y₀ y₁ : ℕ} (hk : 3 ≤ k)
    (hLy₀ : L₀ ≤ y₀) (hRy₀ : y₀ ≤ L₀ + (k - 1))
    (hLy₁ : L₁ ≤ y₁) (hRy₁ : y₁ ≤ L₁ + (k - 1))
    (hcen : absDiff (L₀ + k / 2) x₀ + absDiff (L₁ + k / 2) x₁ =
      absDiff (L₀ + k / 2) y₀ + absDiff (L₁ + k / 2) y₁)
    (hd : ∀ a b : ℕ, (a = L₀ ∨ a = L₀ + (k - 1)) → (b = L₁ ∨ b = L₁ + (k - 1)) →
      absDiff a y₀ + absDiff b y₁ ≤ k → absDiff a x₀ + absDiff b x₁ = absDiff a y₀ + absDiff b y₁) :
    x₀ = y₀ ∧ x₁ = y₁ := by
  set C₀ := L₀ + k / 2 with hC₀; set C₁ := L₁ + k / 2 with hC₁
  set R₀ := L₀ + (k - 1) with hR₀; set R₁ := L₁ + (k - 1) with hR₁
  have hc : ∀ a b, (a = L₀ ∨ a = R₀) → (b = L₁ ∨ b = R₁) →
      (if a = L₀ then y₀ - L₀ else R₀ - y₀) + (if b = L₁ then y₁ - L₁ else R₁ - y₁) ≤ k →
      absDiff a x₀ + absDiff b x₁ = absDiff a y₀ + absDiff b y₁ := fun a b ha hb h ↦
    hd a b ha hb (by
      dsimp only [absDiff]; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        split_ifs at h ⊢ <;> omega)
  have h00 : y₀ - L₀ + (y₁ - L₁) ≤ k → absDiff L₀ x₀ + absDiff L₁ x₁ =
      absDiff L₀ y₀ + absDiff L₁ y₁ := fun h ↦ hc L₀ L₁ (.inl rfl) (.inl rfl) (by simp; omega)
  have h01 : y₀ - L₀ + (R₁ - y₁) ≤ k → absDiff L₀ x₀ + absDiff R₁ x₁ =
      absDiff L₀ y₀ + absDiff R₁ y₁ := fun h ↦
    hc L₀ R₁ (.inl rfl) (.inr rfl) (by simp [Ne.symm (by omega : L₁ ≠ R₁)]; omega)
  have h10 : R₀ - y₀ + (y₁ - L₁) ≤ k → absDiff R₀ x₀ + absDiff L₁ x₁ =
      absDiff R₀ y₀ + absDiff L₁ y₁ := fun h ↦
    hc R₀ L₁ (.inr rfl) (.inl rfl) (by simp [Ne.symm (by omega : L₀ ≠ R₀)]; omega)
  have h11 : R₀ - y₀ + (R₁ - y₁) ≤ k → absDiff R₀ x₀ + absDiff R₁ x₁ =
      absDiff R₀ y₀ + absDiff R₁ y₁ := fun h ↦ hc R₀ R₁ (.inr rfl) (.inr rfl)
      (by simp [Ne.symm (by omega : L₀ ≠ R₀), Ne.symm (by omega : L₁ ≠ R₁)]; omega)
  by_cases hy₀ : y₀ ≤ C₀ <;> by_cases hy₁ : y₁ ≤ C₁
  · exact grid_quad_resolve L₀ C₀ R₀ L₁ C₁ R₁ x₀ x₁ y₀ y₁ (.inl ⟨by omega, by omega⟩)
      (.inl ⟨by omega, by omega⟩) (.inl ⟨hLy₀, hy₀⟩) (.inl ⟨hLy₁, hy₁⟩) hcen (h00 (by omega))
      (if h : y₁ - L₁ ≤ y₀ - L₀ then .inr (h10 (by omega)) else .inl (h01 (by omega)))
  · exact grid_quad_resolve L₀ C₀ R₀ R₁ C₁ L₁ x₀ x₁ y₀ y₁ (.inl ⟨by omega, by omega⟩)
      (.inr ⟨by omega, by omega⟩) (.inl ⟨hLy₀, hy₀⟩) (.inr ⟨by omega, hRy₁⟩) hcen (h01 (by omega))
      (if h : R₁ - y₁ ≤ y₀ - L₀ then .inr (h11 (by omega)) else .inl (h00 (by omega)))
  · exact grid_quad_resolve R₀ C₀ L₀ L₁ C₁ R₁ x₀ x₁ y₀ y₁ (.inr ⟨by omega, by omega⟩)
      (.inl ⟨by omega, by omega⟩) (.inr ⟨by omega, hRy₀⟩) (.inl ⟨hLy₁, hy₁⟩) hcen (h10 (by omega))
      (if h : y₁ - L₁ ≤ R₀ - y₀ then .inr (h00 (by omega)) else .inl (h11 (by omega)))
  · exact grid_quad_resolve R₀ C₀ L₀ R₁ C₁ L₁ x₀ x₁ y₀ y₁ (.inr ⟨by omega, by omega⟩)
      (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, hRy₀⟩) (.inr ⟨by omega, hRy₁⟩) hcen
      (h11 (by omega))
      (if h : R₁ - y₁ ≤ R₀ - y₀ then .inr (h01 (by omega)) else .inl (h10 (by omega)))

/-- **Theorem 2.12**: For every integer `2 ≤ k`, the grid `P_{k^2} □ P_{k^2}`
satisfies `(k^2 / (2k + 1))^2 - 1 ≤ dim_k(P_{k^2} □ P_{k^2}) < 2(k + 2)^2` (`Θ(k^2)`), so both
`dim_k(G) / dim(G)` and `dim_1(G) / dim_k(G)` can simultaneously be arbitrarily large as `k → ∞`. -/
theorem comp_kdim :
    (∀ {k : ℕ}, 2 ≤ k →
        (k ^ 2 / (2 * k + 1)) ^ 2 - 1 ≤ (rectGridGraph (k ^ 2) (k ^ 2)).distKDim k ∧
        (rectGridGraph (k ^ 2) (k ^ 2)).distKDim k < 2 * (k + 2) ^ 2) ∧
    (∀ C : ℕ, ∃ k ≥ 2, (C : ℝ) < ((rectGridGraph (k ^ 2) (k ^ 2)).distKDim k : ℝ) /
        ((rectGridGraph (k ^ 2) (k ^ 2)).metricDim : ℝ) ∧
      (C : ℝ) < ((rectGridGraph (k ^ 2) (k ^ 2)).distKDim 1 : ℝ) /
        ((rectGridGraph (k ^ 2) (k ^ 2)).distKDim k : ℝ)) := by
  have hbounds : ∀ {k : ℕ}, 2 ≤ k →
      (k ^ 2 / (2 * k + 1)) ^ 2 - 1 ≤ (rectGridGraph (k ^ 2) (k ^ 2)).distKDim k ∧
        (rectGridGraph (k ^ 2) (k ^ 2)).distKDim k < 2 * (k + 2) ^ 2 := by
    intro k hk; have hk2 : 4 ≤ k ^ 2 := by nlinarith
    have hk2_1 : 1 ≤ k ^ 2 := by omega
    have hconn := connected_rectGridGraph_of_pos hk2_1 hk2_1; refine ⟨?_, ?_⟩
    · set B := 2 * k + 1; have hB5 : 5 ≤ B := by omega
      have hBk : k < B := by omega
      by_cases hq : k ^ 2 / B ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
        · simp [h0]
        · simp [h1]
      · obtain ⟨S, hScard, hS⟩ := (rectGridGraph (k ^ 2) (k ^ 2)).exists_finset_card_eq_distKDim k
        rw [← hScard]; by_contra hlt
        obtain ⟨U, hUcard, hmiss⟩ := exists_uncovered_blocks (B := B) S 2 (by omega)
        obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hUcard
        have hBq : B * (k ^ 2 / B) ≤ k ^ 2 := Nat.mul_div_le (k ^ 2) B
        have hB_bound : ∀ p : Fin (k ^ 2 / B), B * p.val + k < k ^ 2 := fun p ↦ by
          have h1 := Nat.mul_le_mul_left B (Nat.succ_le_of_lt p.isLt)
          rw [Nat.mul_succ] at h1; omega
        let mkC : Fin (k ^ 2 / B) × Fin (k ^ 2 / B) → Fin (k ^ 2) × Fin (k ^ 2) :=
          fun p ↦ (⟨B * p.1.val + k, hB_bound p.1⟩, ⟨B * p.2.val + k, hB_bound p.2⟩)
        have hc12 : mkC p₁ ≠ mkC p₂ := fun h ↦ by
          have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h
          simp only [mkC, Fin.ext_iff] at h0 h1
          have e1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_right_cancel h0)
          have e2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_right_cancel h1)
          exact hp12 (Prod.ext (Fin.ext e1) (Fin.ext e2))
        rw [(rectGridGraph (k ^ 2) (k ^ 2)).isDistKResolvingSet_iff_distK] at hS
        obtain ⟨v, hvS, hdiff⟩ := hS hc12; apply hdiff
        have hd_block : ∀ p ∈ U, k + 1 ≤ (rectGridGraph (k ^ 2) (k ^ 2)).dist v (mkC p) :=
          fun p hp ↦ by
            have hm := hmiss p hp v (Finset.mem_coe.mp hvS)
            rw [rectGridGraph_dist, rectGridDist_def,
              natAbs_sub_eq_absDiff, natAbs_sub_eq_absDiff]
            simp only [mkC] at *; by_cases h0 : v.1.val / B = p.1.val
            · have h1 : v.2.val / B ≠ p.2.val := fun h1 ↦ hm ⟨h0, h1⟩
              have := block_center_dist (k := k) (B := B) rfl h1; omega
            · have := block_center_dist (k := k) (B := B) rfl h0; omega
        have hd1 := hd_block p₁ hp₁; have hd2 := hd_block p₂ hp₂
        rw [hconn.distK_eq_min, hconn.distK_eq_min]; omega
    · by_cases hk2_eq : k = 2
      · subst hk2_eq; exact ((rectGridGraph (2 ^ 2) (2 ^ 2)).distKDim_le_card 2).trans_lt
          (by rw [Fintype.card_prod, Fintype.card_fin]; decide)
      · have hk3 : 3 ≤ k := by omega
        have hmul_eq : (k - 1) * (k + 1) = k ^ 2 - 1 := by
          zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 by nlinarith]; ring
        have hmul_k : (k - 1) * k + k = k ^ 2 := by
          zify [show 1 ≤ k by omega, show k ≤ k ^ 2 by nlinarith]; ring
        let g₁ : Fin (k + 2) → Fin (k ^ 2) := fun i ↦ ⟨(k - 1) * i.val, by
          have := Nat.mul_le_mul_left (k - 1) (Nat.lt_succ_iff.mp i.isLt); omega⟩
        let g₂ : Fin (k + 1) → Fin (k ^ 2) := fun i ↦ ⟨k / 2 + (k - 1) * i.val, by
          have := Nat.mul_le_mul_left (k - 1) (Nat.lt_succ_iff.mp i.isLt); omega⟩
        let S₁ := (Finset.univ ×ˢ Finset.univ).image
          fun p : Fin (k + 2) × Fin (k + 2) ↦ (g₁ p.1, g₁ p.2)
        let S₂ := (Finset.univ ×ˢ Finset.univ).image
          fun p : Fin (k + 1) × Fin (k + 1) ↦ (g₂ p.1, g₂ p.2)
        let S := S₁ ∪ S₂
        have hScard : S.card < 2 * (k + 2) ^ 2 := by
          have h1 : S₁.card ≤ (k + 2) ^ 2 :=
            Finset.card_image_le.trans (by simp [Fintype.card_fin, sq])
          have h2 : S₂.card ≤ (k + 1) ^ 2 :=
            Finset.card_image_le.trans (by simp [Fintype.card_fin, sq])
          have h3 := Finset.card_union_le S₁ S₂; nlinarith
        have hgen : (rectGridGraph (k ^ 2) (k ^ 2)).IsDistKResolvingSet k (S : Set _) := by
          rw [(rectGridGraph (k ^ 2) (k ^ 2)).isDistKResolvingSet_iff_distK]
          intro x y hxy; by_contra hnot; push Not at hnot
          have hdist_mem : ∀ u v : Fin (k ^ 2), (u, v) ∈ S →
              absDiff u.val y.1.val + absDiff v.val y.2.val ≤ k →
              absDiff u.val x.1.val + absDiff v.val x.2.val =
              absDiff u.val y.1.val + absDiff v.val y.2.val := fun u v huS hd ↦ by
            have h := hnot (u, v) (Finset.mem_coe.mpr huS)
            rw [hconn.distK_eq_min, hconn.distK_eq_min, rectGridGraph_dist, rectGridGraph_dist,
              rectGridDist_def, rectGridDist_def, natAbs_sub_eq_absDiff, natAbs_sub_eq_absDiff,
              natAbs_sub_eq_absDiff, natAbs_sub_eq_absDiff] at h
            dsimp only at h; omega
          have hdist1 : ∀ a b : Fin (k + 2),
              absDiff (g₁ a).val y.1.val + absDiff (g₁ b).val y.2.val ≤ k →
              absDiff (g₁ a).val x.1.val + absDiff (g₁ b).val x.2.val =
              absDiff (g₁ a).val y.1.val + absDiff (g₁ b).val y.2.val := fun a b ↦
            hdist_mem (g₁ a) (g₁ b) (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩))
          have hs₁ : ∀ i : Fin (k + 1), (g₁ i.succ).val = (g₁ i.castSucc).val + (k - 1) :=
            fun i ↦ by dsimp only [g₁, Fin.val_castSucc, Fin.val_succ]; ring
          have hc₂ : ∀ i : Fin (k + 1), (g₂ i).val = (g₁ i.castSucc).val + k / 2 :=
            fun i ↦ by dsimp only [g₂, g₁, Fin.val_castSucc]; ring
          have hcell₁ : ∀ z : Fin (k ^ 2),
              ∃ i : Fin (k + 1), (g₁ i.castSucc).val ≤ z.val ∧ z.val ≤ (g₁ i.succ).val := by
            intro z; have hz_lt : z.val ≤ k ^ 2 - 1 := by have := z.isLt; omega
            refine ⟨⟨min (z.val / (k - 1)) k, by omega⟩, ?_, ?_⟩
            · dsimp only [g₁, Fin.val_castSucc]; by_cases hz : z.val / (k - 1) ≤ k
              · rw [min_eq_left hz]; exact Nat.mul_div_le z.val (k - 1)
              · rw [min_eq_right (by omega)]; have := Nat.mul_div_le z.val (k - 1); nlinarith
            · dsimp only [g₁, Fin.val_succ]; by_cases hz : z.val / (k - 1) ≤ k
              · rw [min_eq_left hz]; have := Nat.lt_mul_div_succ z.val (by omega : 0 < k - 1); omega
              · rw [min_eq_right (by omega)]; omega
          obtain ⟨i₀, hL₀, hR₀⟩ := hcell₁ y.1; obtain ⟨i₁, hL₁, hR₁⟩ := hcell₁ y.2
          have hcen_le : absDiff (g₂ i₀).val y.1.val + absDiff (g₂ i₁).val y.2.val ≤ k := by
            rw [hc₂ i₀, hc₂ i₁]
            exact (Nat.add_le_add (absDiff_mid_le hL₀ (hs₁ i₀ ▸ hR₀))
              (absDiff_mid_le hL₁ (hs₁ i₁ ▸ hR₁))).trans (by omega)
          have hcen_eq := hdist_mem (g₂ i₀) (g₂ i₁) (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i₀, i₁), Finset.mem_univ _, rfl⟩)) hcen_le
          rw [hc₂ i₀, hc₂ i₁] at hcen_eq
          have hcoords := grid_cell_resolve hk3 hL₀ (hs₁ i₀ ▸ hR₀) hL₁ (hs₁ i₁ ▸ hR₁) hcen_eq
            fun a b ha hb hd ↦ by
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact hdist1 i₀.castSucc i₁.castSucc hd
              · rw [← hs₁ i₁] at hd ⊢; exact hdist1 i₀.castSucc i₁.succ hd
              · rw [← hs₁ i₀] at hd ⊢; exact hdist1 i₀.succ i₁.castSucc hd
              · rw [← hs₁ i₀, ← hs₁ i₁] at hd ⊢; exact hdist1 i₀.succ i₁.succ hd
          exact hxy (Prod.ext (Fin.ext hcoords.1) (Fin.ext hcoords.2))
        exact ((rectGridGraph (k ^ 2) (k ^ 2)).distKDim_le_of_isDistKResolvingSet hgen).trans_lt
          hScard
  refine ⟨fun hk ↦ hbounds hk, fun C ↦ ?_⟩; let t := C + 4; let k := 4 * t
  have hk2 : 2 ≤ k := by dsimp only [k, t]; omega
  have hk2_pos : 2 ≤ k ^ 2 := by nlinarith
  have hq_ge : t ≤ k ^ 2 / (2 * k + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k + 1)]; dsimp only [k]; nlinarith
  have hk_low : t ^ 2 - 1 ≤ (rectGridGraph (k ^ 2) (k ^ 2)).distKDim k := by
    have := (hbounds hk2).1; have := Nat.pow_le_pow_left hq_ge 2; omega
  have h1_low : (k ^ 2 / 4) ^ 2 ≤ (rectGridGraph (k ^ 2) (k ^ 2)).distKDim 1 :=
    (adim_grid.1 hk2_pos).1
  have hk_pos : 0 < (rectGridGraph (k ^ 2) (k ^ 2)).distKDim k := by
    have := Nat.pow_le_pow_left (by dsimp only [t]; omega : 4 ≤ t) 2; omega
  have hrat1 : C * 2 < (rectGridGraph (k ^ 2) (k ^ 2)).distKDim k := by
    have ht_sq : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t (by dsimp only [t]; omega)
    have ht_quad : C * 2 < t ^ 2 - 1 := by zify [ht_sq]; dsimp only [t]; push_cast; nlinarith
    omega
  have hdiv : 4 * t ^ 2 ≤ k ^ 2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]; dsimp only [k]; nlinarith
  have hrat2 : C * (2 * (k + 2) ^ 2) ≤ (k ^ 2 / 4) ^ 2 := by
    have hpow2 : 2 * (k + 2) ^ 2 ≤ 50 * t ^ 2 :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
        (by dsimp only [k]; omega : k + 2 ≤ 5 * t) 2)).trans_eq (by ring)
    have h1 := Nat.mul_le_mul_left C hpow2
    have h2 := Nat.mul_le_mul_right (t ^ 2) (by dsimp only [t]; nlinarith : C * 50 ≤ 16 * t ^ 2)
    have hpow1 : 16 * t ^ 4 ≤ (k ^ 2 / 4) ^ 2 :=
      (show 16 * t ^ 4 = (4 * t ^ 2) ^ 2 by ring).trans_le (Nat.pow_le_pow_left hdiv 2)
    nlinarith
  refine ⟨k, hk2, by
      rw [dim_grid hk2_pos hk2_pos, lt_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℕ))]
      exact_mod_cast hrat1, ?_⟩
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hk_pos)]; by_cases hC0 : C = 0
  · subst hC0; simp only [Nat.cast_zero, zero_mul]
    exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (by dsimp only [k, t]; omega)) h1_low
  · exact_mod_cast lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (hbounds hk2).2 (Nat.pos_of_ne_zero hC0)) (hrat2.trans h1_low)
end GridGraphs
end Papers.arxiv_2106_08303
