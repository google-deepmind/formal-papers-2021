module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import Papers.arxiv_2101_12290.Defs

import Mathlib.LinearAlgebra.Vandermonde


/-!
# Near-General-Position Point Configuration (`arXiv:2101.12290v1` §4)

This module constructs and analyzes the Section 4 higher-rank point
configuration realizing $n - 1$ points on the moment curve in a hyperplane $\mathbb{R}^{r-2}
\times \{0\}$ (affine hyperplane $\mathbb{R}^{r-1} \times \{0\}$) together with one extra apex
point increasing the dimension to $\mathbb{R}^r$, giving an orientable simple paving matroid
`nearGeneralMatroid r n` equal to $U_{r-1, n-1} \oplus U_{1, 1}$ with exactly `1` multiple
hyperplane and `Nat.choose (n - 1) (r - 2)` independent hyperplanes.

## Axioms

All results in this module are proved purely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex`,
Section 4 (lines 280–288):

- `nearGeneralPoints`, `nearGeneralMatroid`, `nearGeneralBaseSet`, `nearGeneralApex`,
  `nearGeneralMatroid_eq_disjointSum`, `nearGeneralMatroid_isOrientable`,
  `nearGeneralMatroid_rank`, `nearGeneralMatroid_isPaving`, `nearGeneralMatroid_simple`,
  `nearGeneralMatroid_isHyperplane_iff`, `nearGeneralMatroid_multipleHyperplane_ncard`,
  `nearGeneralMatroid_indepHyperplane_ncard`, `nearGeneralMatroid_summary_dim`.
-/

public section

open Set Matroid

namespace Papers.arxiv_2101_12290

/-! ### Near-General-Position Point Configuration in `ℝ^r` -/

section NearGeneralPosition

/-- Real vector realization in `ℝ^r` (`Fin r → ℝ`) of `n - 1` points on the moment curve in the
hyperplane `x_{r-1} = 0` (`i.val < n - 1`) together with an extra apex basis vector `e_{r-1}`
increasing the dimension (`i.val ≥ n - 1`). -/
noncomputable def nearGeneralPoints (r n : ℕ) : Fin n → (Fin r → ℝ) :=
  fun i k ↦
    if i.val < n - 1 then
      if k.val + 1 < r then ((i.val : ℝ) + 1) ^ k.val else 0
    else
      if k.val + 1 < r then 0 else 1

/-- Unfolded definition of `nearGeneralPoints`. -/
theorem nearGeneralPoints_def (r n : ℕ) :
    nearGeneralPoints r n = fun i k ↦
      if i.val < n - 1 then
        if k.val + 1 < r then ((i.val : ℝ) + 1) ^ k.val else 0
      else
        if k.val + 1 < r then 0 else 1 := by rfl

/-- Evaluation formula for `nearGeneralPoints`. -/
@[simp]
theorem nearGeneralPoints_apply (r n : ℕ) (i : Fin n) (k : Fin r) :
    nearGeneralPoints r n i k =
      if i.val < n - 1 then
        if k.val + 1 < r then ((i.val : ℝ) + 1) ^ k.val else 0
      else
        if k.val + 1 < r then 0 else 1 := by rfl

/-- Vector matroid on `Fin n` realized over `ℝ` by `nearGeneralPoints r n`. -/
noncomputable def nearGeneralMatroid (r n : ℕ) : Matroid (Fin n) :=
  Matroid.vectorMatroid ℝ (nearGeneralPoints r n) Set.univ

/-- Unfolded definition of `nearGeneralMatroid`. -/
theorem nearGeneralMatroid_def (r n : ℕ) :
    nearGeneralMatroid r n = Matroid.vectorMatroid ℝ (nearGeneralPoints r n) Set.univ := by rfl

/-- Ground set of `nearGeneralMatroid r n`. -/
@[simp]
theorem nearGeneralMatroid_ground (r n : ℕ) : (nearGeneralMatroid r n).E = Set.univ := by rfl

/-- Finiteness of `nearGeneralMatroid r n`. -/
instance instFiniteNearGeneralMatroid (r n : ℕ) : (nearGeneralMatroid r n).Finite :=
  ⟨Set.finite_univ⟩

/-- The `(n - 1)`-element base-hyperplane subset `{i : Fin n | i.val < n - 1}`. -/
def nearGeneralBaseSet (n : ℕ) : Set (Fin n) :=
  {i : Fin n | i.val < n - 1}

/-- Unfolded definition of `nearGeneralBaseSet`. -/
theorem nearGeneralBaseSet_def (n : ℕ) :
    nearGeneralBaseSet n = {i : Fin n | i.val < n - 1} := by rfl

/-- Membership characterization for `nearGeneralBaseSet n`. -/
@[simp]
theorem mem_nearGeneralBaseSet_iff (n : ℕ) (i : Fin n) :
    i ∈ nearGeneralBaseSet n ↔ i.val < n - 1 := by rfl

/-- The extra apex element `⟨n - 1, _⟩ : Fin n` for `0 < n`. -/
def nearGeneralApex (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Unfolded definition of `nearGeneralApex`. -/
theorem nearGeneralApex_def (n : ℕ) (hn : 0 < n) :
    nearGeneralApex n hn = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by rfl

/-- Coordinate value of `nearGeneralApex`. -/
@[simp]
theorem nearGeneralApex_val (n : ℕ) (hn : 0 < n) :
    (nearGeneralApex n hn).val = n - 1 := by rfl

/-- `nearGeneralBaseSet n` is disjoint from `{nearGeneralApex n hn}`. -/
theorem disjoint_nearGeneralBaseSet_apex {n : ℕ} (hn : 0 < n) :
    Disjoint (nearGeneralBaseSet n) {nearGeneralApex n hn} := by
  rw [Set.disjoint_singleton_right, mem_nearGeneralBaseSet_iff, nearGeneralApex_val]
  exact lt_irrefl _

/-- Ground-set disjointness between `unifOn (nearGeneralBaseSet n) (r - 1)` and
`freeOn {nearGeneralApex n hn}`. -/
theorem disjoint_nearGeneral_unifOn_freeOn {r n : ℕ} (hn : 0 < n) :
    Disjoint (Matroid.unifOn (nearGeneralBaseSet n) (r - 1)).E
      (Matroid.freeOn ({nearGeneralApex n hn} : Set (Fin n))).E := by
  rw [Matroid.unifOn_ground, Matroid.freeOn_ground]
  exact disjoint_nearGeneralBaseSet_apex hn

/-- `nearGeneralBaseSet n` and `{nearGeneralApex n hn}` partition `Set.univ : Set (Fin n)`. -/
theorem nearGeneralBaseSet_union_apex {n : ℕ} (hn : 0 < n) :
    nearGeneralBaseSet n ∪ {nearGeneralApex n hn} = Set.univ := by
  ext i
  simp only [mem_union, mem_nearGeneralBaseSet_iff, mem_singleton_iff, mem_univ, iff_true]
  rcases Nat.lt_or_ge i.val (n - 1) with hlt | _
  · exact Or.inl hlt
  · right; ext; have := i.isLt; simp only [nearGeneralApex_val]; omega

/-- Cardinality of `nearGeneralBaseSet n` for `0 < n`. -/
theorem nearGeneralBaseSet_ncard {n : ℕ} (hn : 0 < n) :
    (nearGeneralBaseSet n).ncard = n - 1 := by
  have hsum :
      (nearGeneralBaseSet n).ncard + ({nearGeneralApex n hn} : Set (Fin n)).ncard = n := by
    rw [← ncard_union_eq (disjoint_nearGeneralBaseSet_apex hn) (Set.toFinite _) (Set.toFinite _),
      nearGeneralBaseSet_union_apex hn, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [ncard_singleton] at hsum
  omega

/-- `nearGeneralMatroid r n` is representable over `ℝ`. -/
theorem nearGeneralMatroid_isRepresentableOver_real (r n : ℕ) :
    (nearGeneralMatroid r n).IsRepresentableOver ℝ :=
  Matroid.IsRepresentableOver.of_vectorMatroid (nearGeneralMatroid_def r n)

/-- `nearGeneralMatroid r n` is orientable for all `r, n : ℕ`. -/
theorem nearGeneralMatroid_isOrientable (r n : ℕ) :
    (nearGeneralMatroid r n).IsOrientable :=
  (nearGeneralMatroid_isRepresentableOver_real r n).isOrientable

private noncomputable def dropLastCoordMap (r : ℕ) : (Fin (r - 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun y k := if h : k.val + 1 < r then y ⟨k.val, by omega⟩ else 0
  map_add' y z := by ext k; by_cases h : k.val + 1 < r <;> simp [h]
  map_smul' c y := by ext k; by_cases h : k.val + 1 < r <;> simp [h]

private lemma dropLastCoordMap_injective {r : ℕ} : Function.Injective (dropLastCoordMap r) := by
  intro y₁ y₂ hEq; ext m
  have hm : m.val + 1 < r := by omega
  simpa [dropLastCoordMap, hm] using congr_fun hEq ⟨m.val, lt_trans m.isLt (by omega)⟩

private lemma nearGeneralPoints_eq_dropLastCoordMap {r n : ℕ} {i : Fin n}
    (hi : i ∈ nearGeneralBaseSet n) :
    nearGeneralPoints r n i =
      dropLastCoordMap r (fun m : Fin (r - 1) ↦ ((i.val : ℝ) + 1) ^ m.val) := by
  ext k
  have hi' : i.val < n - 1 := (mem_nearGeneralBaseSet_iff n i).mp hi
  by_cases hk : k.val + 1 < r <;> simp [nearGeneralPoints_apply, dropLastCoordMap, hi', hk]

private lemma linearIndepOn_nearGeneralBaseSet {r n : ℕ} {J : Set (Fin n)}
    (hJ : J ⊆ nearGeneralBaseSet n) :
    LinearIndepOn ℝ (nearGeneralPoints r n) J ↔ J.ncard ≤ r - 1 := by
  change LinearIndependent ℝ (fun x : J ↦ nearGeneralPoints r n x.1) ↔ J.ncard ≤ r - 1
  have _ : Fintype J := Fintype.ofFinite J
  have hmap : (fun x : J ↦ nearGeneralPoints r n x.1) =
      dropLastCoordMap r ∘
        (fun x : J ↦ fun m : Fin (r - 1) ↦ ((x.1.val : ℝ) + 1) ^ m.val) := by
    ext x k; exact congr_fun (nearGeneralPoints_eq_dropLastCoordMap (hJ x.2)) k
  rw [hmap, LinearMap.linearIndependent_iff (dropLastCoordMap r)
    (LinearMap.ker_eq_bot.mpr dropLastCoordMap_injective)]
  constructor
  · intro hli
    have hcard := hli.fintype_card_le_finrank
    rwa [Module.finrank_fin_fun ℝ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  · intro hle
    have hcard : Fintype.card J = J.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let e : Fin J.ncard ≃ J := (Fintype.equivFinOfCardEq hcard).symm
    rw [← linearIndependent_equiv e]
    refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
    have hinj : Function.Injective (fun a : Fin J.ncard ↦ ((e a).1.val : ℝ) + 1) := by
      intro a b hab; apply e.injective; ext
      exact Nat.cast_injective (by linarith : ((e a).1.val : ℝ) = (e b).1.val)
    have hpow : ∀ i : Fin J.ncard,
        (∑ a : Fin J.ncard, c a * (((e a).1.val : ℝ) + 1) ^ (i : ℕ)) = 0 := fun i ↦ by
      let m : Fin (r - 1) := ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, m] using congr_fun hc m
    exact congr_fun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hpow) j

private lemma nearGeneralPoints_apex_notMem_span {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    {J : Set (Fin n)} (hJ : J ⊆ nearGeneralBaseSet n) :
    nearGeneralPoints r n (nearGeneralApex n hn) ∉
      Submodule.span ℝ (nearGeneralPoints r n '' J) := by
  intro hmem
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hnot_last : ¬ (last.val + 1 < r) := by simp [last]; omega
  have hzero : ∀ v ∈ nearGeneralPoints r n '' J, v last = 0 := by
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j.val < n - 1 := (mem_nearGeneralBaseSet_iff n j).mp (hJ hj)
    simp [nearGeneralPoints_apply, hj', hnot_last]
  have hspan : (nearGeneralPoints r n (nearGeneralApex n hn)) last = 0 :=
    Submodule.span_induction (p := fun v _ ↦ v last = 0) hzero rfl
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hmem
  simp [nearGeneralPoints_apply, hnot_last] at hspan

/-- For `1 ≤ r` and `0 < n`, `nearGeneralMatroid r n` equals the direct sum of the uniform
matroid `unifOn (nearGeneralBaseSet n) (r - 1)` and the coloop `freeOn {nearGeneralApex n hn}`. -/
theorem nearGeneralMatroid_eq_disjointSum {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) :
    nearGeneralMatroid r n =
      (Matroid.unifOn (nearGeneralBaseSet n) (r - 1)).disjointSum
        (Matroid.freeOn {nearGeneralApex n hn}) (disjoint_nearGeneral_unifOn_freeOn hn) := by
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [nearGeneralMatroid_ground, Matroid.disjointSum_ground_eq, Matroid.unifOn_ground,
      Matroid.freeOn_ground, nearGeneralBaseSet_union_apex hn]
  · rw [nearGeneralMatroid_def, Matroid.vectorMatroid_indep_iff_linearIndepOn,
      Matroid.disjointSum_indep_iff, Matroid.unifOn_ground, Matroid.freeOn_ground,
      Matroid.unifOn_indep_iff, Matroid.freeOn_indep_iff, nearGeneralBaseSet_union_apex hn]
    simp only [subset_univ, inter_subset_right, true_and, and_true]
    rw [← (Set.toFinite (I ∩ nearGeneralBaseSet n)).cast_ncard_eq, Nat.cast_le]
    constructor
    · intro hli
      exact (linearIndepOn_nearGeneralBaseSet inter_subset_right).mp (hli.mono inter_subset_left)
    · intro hle
      have hli_base := (linearIndepOn_nearGeneralBaseSet inter_subset_right).mpr hle
      by_cases hapex : nearGeneralApex n hn ∈ I
      · have hIeq : I = insert (nearGeneralApex n hn) (I ∩ nearGeneralBaseSet n) := by
          ext x; refine ⟨fun hx ↦ ?_, ?_⟩
          · rcases (nearGeneralBaseSet_union_apex hn ▸ mem_univ x) with hxB | hxa
            · exact Or.inr ⟨hx, hxB⟩
            · exact Or.inl (mem_singleton_iff.mp hxa)
          · rintro (rfl | ⟨hx, _⟩) <;> [exact hapex; exact hx]
        rw [hIeq]
        exact hli_base.insert (nearGeneralPoints_apex_notMem_span hr hn inter_subset_right)
      · have hIeq : I = I ∩ nearGeneralBaseSet n :=
          (inter_eq_left.mpr fun x hx ↦
            (nearGeneralBaseSet_union_apex hn ▸ mem_univ x).resolve_right
              fun hxa ↦ hapex (mem_singleton_iff.mp hxa ▸ hx)).symm
        rwa [← hIeq] at hli_base

/-- Rank of `nearGeneralMatroid r n` is `r` whenever `1 ≤ r` and `r ≤ n`. -/
theorem nearGeneralMatroid_rank {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (nearGeneralMatroid r n).rank = r := by
  have hn : 0 < n := lt_of_lt_of_le hr hrn
  rw [nearGeneralMatroid_eq_disjointSum hr hn, Matroid.disjointSum_rank]
  have h1 : (Matroid.unifOn (nearGeneralBaseSet n) (r - 1)).rank = r - 1 := by
    rw [← Matroid.rk_ground, Matroid.unifOn_ground,
      Matroid.unifOn_rk_eq (Set.toFinite _) (r - 1) _, inter_self,
      nearGeneralBaseSet_ncard hn]
    exact min_eq_right (by omega)
  have h2 : (Matroid.freeOn ({nearGeneralApex n hn} : Set (Fin n))).rank = 1 := by
    rw [← Matroid.rk_ground, Matroid.freeOn_ground,
      (Matroid.freeOn_indep Subset.rfl).rk_eq_ncard, ncard_singleton]
  rw [h1, h2]
  omega

/-- For `1 ≤ r` and `0 < n`, `nearGeneralMatroid r n` is a paving matroid. -/
theorem nearGeneralMatroid_isPaving {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) :
    (nearGeneralMatroid r n).IsPaving := by
  have hr_le : (nearGeneralMatroid r n).eRank ≤ r := by
    rw [nearGeneralMatroid_eq_disjointSum hr hn, Matroid.disjointSum_eRank,
      Matroid.unifOn_eRank_eq, Matroid.eRank_freeOn, encard_singleton]
    calc
      min (nearGeneralBaseSet n).encard ↑(r - 1) + 1 ≤ ((r - 1 : ℕ) : ℕ∞) + 1 :=
        add_le_add_left (min_le_right _ _) 1
      _ = (r : ℕ∞) := by norm_cast; omega
  rw [nearGeneralMatroid_eq_disjointSum hr hn, Matroid.isPaving_iff_forall_indep]
  intro I hIE hlt
  rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.freeOn_ground,
    nearGeneralBaseSet_union_apex hn] at hIE
  rw [← nearGeneralMatroid_eq_disjointSum hr hn] at hlt
  have hlt_r : I.encard < r := lt_of_lt_of_le hlt hr_le
  rw [Matroid.disjointSum_indep_iff, Matroid.unifOn_ground, Matroid.freeOn_ground,
    Matroid.unifOn_indep_iff, Matroid.freeOn_indep_iff, nearGeneralBaseSet_union_apex hn]
  simp only [inter_subset_right, subset_univ, true_and, and_true]
  have hfin' : (I ∩ nearGeneralBaseSet n).Finite := Set.toFinite _
  rw [← hfin'.cast_ncard_eq, Nat.cast_le]
  by_cases hapex : nearGeneralApex n hn ∈ I
  · have hss : (I ∩ nearGeneralBaseSet n) ⊂ I :=
      ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦
        (disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl (hEq ▸ hapex).2⟩
    have hlt_nc : (I ∩ nearGeneralBaseSet n).ncard < I.ncard :=
      ncard_lt_ncard hss (Set.toFinite I)
    rw [← (Set.toFinite I).cast_ncard_eq] at hlt_r
    have h2 : I.ncard < r := Nat.cast_lt.mp hlt_r
    omega
  · have hlt' : (I ∩ nearGeneralBaseSet n).encard < r :=
      lt_of_le_of_lt (encard_mono inter_subset_left) hlt_r
    rw [← hfin'.cast_ncard_eq] at hlt'
    have hnat : (I ∩ nearGeneralBaseSet n).ncard < r := Nat.cast_lt.mp hlt'
    omega

/-- For `3 ≤ r` and `r ≤ n`, `nearGeneralMatroid r n` is simple. -/
theorem nearGeneralMatroid_simple {r n : ℕ} (hr : 3 ≤ r) (hrn : r ≤ n) :
    (nearGeneralMatroid r n).Simple :=
  (nearGeneralMatroid_isPaving (by omega) (by omega)).simple_of_three_le_rank
    (by rw [nearGeneralMatroid_rank (by omega) hrn]; exact hr)

private lemma nearGeneralMatroid_rk_of_notMem_apex {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    {X : Set (Fin n)} (hnot : nearGeneralApex n hn ∉ X) :
    (nearGeneralMatroid r n).rk X = min (X ∩ nearGeneralBaseSet n).ncard (r - 1) := by
  rw [nearGeneralMatroid_eq_disjointSum hr hn,
    Matroid.disjointSum_rk (disjoint_nearGeneral_unifOn_freeOn hn)
      ((Matroid.unifOn _ _).isRkFinite_set _) ((Matroid.freeOn _).isRkFinite_set _),
    Matroid.unifOn_rk_eq (Set.toFinite _) (r - 1) X, ← Matroid.rk_inter_ground,
    Matroid.freeOn_ground, (Matroid.freeOn_indep inter_subset_right).rk_eq_ncard,
    inter_singleton_eq_empty.mpr hnot, ncard_empty, add_zero]

private lemma nearGeneralMatroid_rk_of_mem_apex {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    {X : Set (Fin n)} (hmem : nearGeneralApex n hn ∈ X) :
    (nearGeneralMatroid r n).rk X = min (X ∩ nearGeneralBaseSet n).ncard (r - 1) + 1 := by
  rw [nearGeneralMatroid_eq_disjointSum hr hn,
    Matroid.disjointSum_rk (disjoint_nearGeneral_unifOn_freeOn hn)
      ((Matroid.unifOn _ _).isRkFinite_set _) ((Matroid.freeOn _).isRkFinite_set _),
    Matroid.unifOn_rk_eq (Set.toFinite _) (r - 1) X, ← Matroid.rk_inter_ground,
    Matroid.freeOn_ground, (Matroid.freeOn_indep inter_subset_right).rk_eq_ncard,
    inter_eq_self_of_subset_right (singleton_subset_iff.mpr hmem), ncard_singleton]

private lemma nearGeneralMatroid_rk_insert_base {r n : ℕ} (hr : 2 ≤ r) (hrn : r + 1 ≤ n)
    (X : Set (Fin n)) :
    (nearGeneralMatroid r n).rk X + 1 = r ↔
      (nearGeneralApex n (by omega) ∉ X ∧ r - 1 ≤ (X ∩ nearGeneralBaseSet n).ncard) ∨
        (nearGeneralApex n (by omega) ∈ X ∧ (X ∩ nearGeneralBaseSet n).ncard = r - 2) := by
  have hn : 0 < n := by omega
  by_cases hapex : nearGeneralApex n hn ∈ X
  · rw [nearGeneralMatroid_rk_of_mem_apex (by omega) hn hapex]
    exact ⟨fun h ↦ Or.inr ⟨hapex, by omega⟩,
      fun h ↦ h.elim (fun h' ↦ absurd hapex h'.1) (fun h' ↦ by omega)⟩
  · rw [nearGeneralMatroid_rk_of_notMem_apex (by omega) hn hapex]
    exact ⟨fun h ↦ Or.inl ⟨hapex, by omega⟩,
      fun h ↦ h.elim (fun h' ↦ by omega) (fun h' ↦ absurd h'.1 hapex)⟩

/-- In `nearGeneralMatroid r n` (`2 ≤ r`, `r + 1 ≤ n`), the `(n - 1)`-point hyperplane
`nearGeneralBaseSet n` is a multiple hyperplane. -/
theorem nearGeneralMatroid_isMultipleHyperplane_baseSet {r n : ℕ} (hr : 2 ≤ r) (hrn : r + 1 ≤ n) :
    IsMultipleHyperplane (nearGeneralMatroid r n) (nearGeneralBaseSet n) := by
  have hn : 0 < n := by omega
  have hnot : nearGeneralApex n hn ∉ nearGeneralBaseSet n :=
    (disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl
  have hrkH : (nearGeneralMatroid r n).rk (nearGeneralBaseSet n) + 1 =
      (nearGeneralMatroid r n).rank := by
    rw [nearGeneralMatroid_rank (by omega) (by omega),
      nearGeneralMatroid_rk_insert_base hr hrn]
    left; refine ⟨hnot, ?_⟩; rw [inter_self, nearGeneralBaseSet_ncard hn]; omega
  have hflatH : (nearGeneralMatroid r n).IsFlat (nearGeneralBaseSet n) := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      ((nearGeneralMatroid r n).subset_closure _ (subset_univ _))
    by_contra hxnot
    have hxapex : x = nearGeneralApex n hn :=
      mem_singleton_iff.mp ((nearGeneralBaseSet_union_apex hn ▸ mem_univ x).resolve_left hxnot)
    subst hxapex
    have hrk_ins := ((nearGeneralMatroid r n).mem_closure_iff_rk_insert_eq
      ((nearGeneralMatroid r n).isRkFinite_set _) (mem_univ _)).mp hx
    rw [nearGeneralMatroid_rk_of_mem_apex (by omega) hn (mem_insert _ _),
      nearGeneralMatroid_rk_of_notMem_apex (by omega) hn hnot] at hrk_ins
    have hinter : insert (nearGeneralApex n hn) (nearGeneralBaseSet n) ∩ nearGeneralBaseSet n =
        nearGeneralBaseSet n := by
      ext y; simp only [mem_inter_iff, mem_insert_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨Or.inr hy, hy⟩⟩
    rw [inter_self, hinter, nearGeneralBaseSet_ncard hn, min_eq_right (by omega)] at hrk_ins
    omega
  have hH : (nearGeneralMatroid r n).IsHyperplane (nearGeneralBaseSet n) :=
    Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflatH, hrkH⟩
  rw [isMultipleHyperplane_iff]
  refine ⟨hH, fun hS ↦ ?_⟩
  rw [isSimpleHyperplane_iff] at hS
  rcases hS with ⟨_, e, he, hflat_sdiff⟩
  have he' : e ∈ nearGeneralBaseSet n := he
  have hnot_sdiff : nearGeneralApex n hn ∉ nearGeneralBaseSet n \ {e} := fun h ↦ hnot h.1
  have hrk_diff : (nearGeneralMatroid r n).rk (nearGeneralBaseSet n \ {e}) = r - 1 := by
    rw [nearGeneralMatroid_rk_of_notMem_apex (by omega) hn hnot_sdiff,
      inter_eq_self_of_subset_left sdiff_subset, ncard_sdiff_singleton_of_mem he',
      nearGeneralBaseSet_ncard hn]
    exact min_eq_right (by omega)
  have hrk_ins : (nearGeneralMatroid r n).rk (insert e (nearGeneralBaseSet n \ {e})) =
      (nearGeneralMatroid r n).rk (nearGeneralBaseSet n \ {e}) := by
    rw [insert_sdiff_self_of_mem he', hrk_diff]
    rw [nearGeneralMatroid_rank (by omega) (by omega)] at hrkH
    omega
  have he_cl := ((nearGeneralMatroid r n).mem_closure_iff_rk_insert_eq
    ((nearGeneralMatroid r n).isRkFinite_set _) (mem_univ e)).mpr hrk_ins
  rw [hflat_sdiff.closure] at he_cl
  exact he_cl.2 rfl

/-- In `nearGeneralMatroid r n` (`2 ≤ r`, `r + 1 ≤ n`), adjoining the apex to any `(r - 2)`-subset
`I ⊆ nearGeneralBaseSet n` produces an independent hyperplane. -/
theorem nearGeneralMatroid_isIndepHyperplane_insert_apex {r n : ℕ} (hr : 2 ≤ r)
    (hrn : r + 1 ≤ n) {I : Set (Fin n)} (hI : I ⊆ nearGeneralBaseSet n)
    (hcard : I.ncard = r - 2) :
    IsIndepHyperplane (nearGeneralMatroid r n) (insert (nearGeneralApex n (by omega)) I) := by
  have hn : 0 < n := by omega
  let a := nearGeneralApex n hn
  have haI : a ∉ I := fun h ↦ (disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl (hI h)
  have hinter : insert a I ∩ nearGeneralBaseSet n = I := by
    ext x; simp only [mem_inter_iff, mem_insert_iff]
    refine ⟨?_, fun hx ↦ ⟨Or.inr hx, hI hx⟩⟩
    rintro ⟨rfl | hx, hxB⟩
    · exact absurd hxB ((disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl)
    · exact hx
  have hflat : (nearGeneralMatroid r n).IsFlat (insert a I) := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      ((nearGeneralMatroid r n).subset_closure _ (subset_univ _))
    by_contra hxnot
    have hxB : x ∈ nearGeneralBaseSet n :=
      (nearGeneralBaseSet_union_apex hn ▸ mem_univ x).resolve_right
        fun hxa ↦ hxnot (mem_singleton_iff.mp hxa ▸ mem_insert a I)
    have hxI : x ∉ I := fun h ↦ hxnot (mem_insert_of_mem a h)
    have hrk_ins := ((nearGeneralMatroid r n).mem_closure_iff_rk_insert_eq
      ((nearGeneralMatroid r n).isRkFinite_set _) (mem_univ x)).mp hx
    rw [nearGeneralMatroid_rk_of_mem_apex (by omega) hn (mem_insert_of_mem x (mem_insert a I)),
      nearGeneralMatroid_rk_of_mem_apex (by omega) hn (mem_insert a I)] at hrk_ins
    have hinter2 : insert x (insert a I) ∩ nearGeneralBaseSet n = insert x I := by
      ext y; simp only [mem_inter_iff, mem_insert_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl | hy, hyB⟩
        · exact Or.inl rfl
        · exact absurd hyB ((disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl)
        · exact Or.inr hy
      · rintro (rfl | hy)
        · exact ⟨Or.inl rfl, hxB⟩
        · exact ⟨Or.inr (Or.inr hy), hI hy⟩
    rw [hinter, hinter2, ncard_insert_of_notMem hxI (Set.toFinite I), hcard] at hrk_ins
    omega
  have hrk : (nearGeneralMatroid r n).rk (insert a I) + 1 = (nearGeneralMatroid r n).rank := by
    rw [nearGeneralMatroid_rank (by omega) (by omega), nearGeneralMatroid_rk_insert_base hr hrn]
    exact Or.inr ⟨mem_insert a I, by rw [hinter, hcard]⟩
  have hH : (nearGeneralMatroid r n).IsHyperplane (insert a I) :=
    Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflat, hrk⟩
  refine (isIndepHyperplane_iff_ncard_eq_rank_sub_one hH).mpr ?_
  rw [ncard_insert_of_notMem haI (Set.toFinite I), hcard,
    nearGeneralMatroid_rank (by omega) (by omega)]
  omega

/-- Exact classification of hyperplanes of `nearGeneralMatroid r n` (`2 ≤ r`, `r + 1 ≤ n`). -/
theorem nearGeneralMatroid_isHyperplane_iff {r n : ℕ} (hr : 2 ≤ r) (hrn : r + 1 ≤ n)
    {H : Set (Fin n)} :
    (nearGeneralMatroid r n).IsHyperplane H ↔
      H = nearGeneralBaseSet n ∨
        ∃ I ⊆ nearGeneralBaseSet n, I.ncard = r - 2 ∧
          H = insert (nearGeneralApex n (by omega)) I := by
  have hn : 0 < n := by omega
  let a := nearGeneralApex n hn
  constructor
  · intro hH
    obtain ⟨hflat, hrk⟩ := Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH
    rw [nearGeneralMatroid_rank (by omega) (by omega),
      nearGeneralMatroid_rk_insert_base hr hrn] at hrk
    rcases hrk with ⟨haH, hcard⟩ | ⟨haH, hcard⟩
    · left
      have hHsub : H ⊆ nearGeneralBaseSet n := fun x hx ↦
        (nearGeneralBaseSet_union_apex hn ▸ mem_univ x).resolve_right fun hxa ↦
          haH ((mem_singleton_iff.mp hxa) ▸ hx)
      rw [inter_eq_self_of_subset_left hHsub] at hcard
      refine Subset.antisymm hHsub fun x hx ↦ ?_
      rw [← hflat.closure]
      refine ((nearGeneralMatroid r n).mem_closure_iff_rk_insert_eq
        ((nearGeneralMatroid r n).isRkFinite_set _) (mem_univ x)).mpr ?_
      have ha_ins : a ∉ insert x H := by
        rintro (rfl | hxH)
        · exact (disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl hx
        · exact haH hxH
      rw [nearGeneralMatroid_rk_of_notMem_apex (by omega) hn ha_ins,
        nearGeneralMatroid_rk_of_notMem_apex (by omega) hn haH,
        inter_eq_self_of_subset_left hHsub,
        inter_eq_self_of_subset_left (insert_subset hx hHsub)]
      by_cases hxH : x ∈ H
      · rw [insert_eq_of_mem hxH]
      · rw [ncard_insert_of_notMem hxH (Set.toFinite H)]; omega
    · right
      refine ⟨H ∩ nearGeneralBaseSet n, inter_subset_right, hcard, ?_⟩
      ext x
      simp only [mem_insert_iff, mem_inter_iff]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hx, (nearGeneralBaseSet_union_apex hn ▸ mem_univ x).resolve_right
            fun h ↦ hxa (mem_singleton_iff.mp h)⟩
      · rintro (rfl | ⟨hxH, _⟩)
        · exact haH
        · exact hxH
  · rintro (rfl | ⟨I, hI, hcard, rfl⟩)
    · exact (nearGeneralMatroid_isMultipleHyperplane_baseSet hr hrn).isHyperplane
    · exact (nearGeneralMatroid_isIndepHyperplane_insert_apex hr hrn hI hcard).isHyperplane

/-- Exact characterization of multiple hyperplanes of `nearGeneralMatroid r n`. -/
theorem nearGeneralMatroid_isMultipleHyperplane_iff {r n : ℕ} (hr : 2 ≤ r) (hrn : r + 1 ≤ n)
    {H : Set (Fin n)} :
    IsMultipleHyperplane (nearGeneralMatroid r n) H ↔ H = nearGeneralBaseSet n := by
  refine ⟨fun hM ↦ ?_, fun h ↦ h ▸ nearGeneralMatroid_isMultipleHyperplane_baseSet hr hrn⟩
  rcases (nearGeneralMatroid_isHyperplane_iff hr hrn).mp hM.isHyperplane with
    rfl | ⟨I, hI, hcard, rfl⟩
  · rfl
  · have hrk : 2 ≤ (nearGeneralMatroid r n).rank := by
      rw [nearGeneralMatroid_rank (by omega) (by omega)]; exact hr
    let hInd := nearGeneralMatroid_isIndepHyperplane_insert_apex hr hrn hI hcard
    exact absurd (hInd.isSimpleHyperplane_of_two_le_rank hrk) ((isMultipleHyperplane_iff.mp hM).2)

/-- Exact characterization of independent hyperplanes of `nearGeneralMatroid r n`. -/
theorem nearGeneralMatroid_isIndepHyperplane_iff {r n : ℕ} (hr : 2 ≤ r) (hrn : r + 1 ≤ n)
    {H : Set (Fin n)} :
    IsIndepHyperplane (nearGeneralMatroid r n) H ↔
      ∃ I ⊆ nearGeneralBaseSet n, I.ncard = r - 2 ∧
        H = insert (nearGeneralApex n (by omega)) I := by
  refine ⟨fun hI ↦ ?_, fun ⟨I, hI, hcard, h⟩ ↦
    h ▸ nearGeneralMatroid_isIndepHyperplane_insert_apex hr hrn hI hcard⟩
  rcases (nearGeneralMatroid_isHyperplane_iff hr hrn).mp hI.isHyperplane with
    rfl | ⟨I, hIsub, hcard, rfl⟩
  · have hrk : 2 ≤ (nearGeneralMatroid r n).rank := by
      rw [nearGeneralMatroid_rank (by omega) (by omega)]; exact hr
    exact absurd (hI.isSimpleHyperplane_of_two_le_rank hrk)
      ((isMultipleHyperplane_iff.mp (nearGeneralMatroid_isMultipleHyperplane_baseSet hr hrn)).2)
  · exact ⟨I, hIsub, hcard, rfl⟩

/-- In `nearGeneralMatroid r n`, every hyperplane other than `nearGeneralBaseSet n` is
independent. -/
theorem nearGeneralMatroid_isIndepHyperplane_of_ne_baseSet {r n : ℕ} (hr : 2 ≤ r)
    (hrn : r + 1 ≤ n) {H : Set (Fin n)} (hH : (nearGeneralMatroid r n).IsHyperplane H)
    (hne : H ≠ nearGeneralBaseSet n) :
    IsIndepHyperplane (nearGeneralMatroid r n) H :=
  ((nearGeneralMatroid_isHyperplane_iff hr hrn).mp hH).elim (fun h ↦ absurd h hne)
    ((nearGeneralMatroid_isIndepHyperplane_iff hr hrn).mpr)

/-- `nearGeneralMatroid r n` has exactly `1` multiple hyperplane (`2 ≤ r`, `r + 1 ≤ n`). -/
theorem nearGeneralMatroid_multipleHyperplane_ncard {r n : ℕ} (hr : 2 ≤ r) (hrn : r + 1 ≤ n) :
    {H : Set (Fin n) | IsMultipleHyperplane (nearGeneralMatroid r n) H}.ncard = 1 := by
  have heq : {H : Set (Fin n) | IsMultipleHyperplane (nearGeneralMatroid r n) H} =
      {nearGeneralBaseSet n} := by
    ext H; exact nearGeneralMatroid_isMultipleHyperplane_iff hr hrn
  rw [heq, ncard_singleton]

/-- `nearGeneralMatroid r n` has exactly `Nat.choose (n - 1) (r - 2)` independent hyperplanes
(`2 ≤ r`, `r + 1 ≤ n`). -/
theorem nearGeneralMatroid_indepHyperplane_ncard {r n : ℕ} (hr : 2 ≤ r) (hrn : r + 1 ≤ n) :
    {H : Set (Fin n) | IsIndepHyperplane (nearGeneralMatroid r n) H}.ncard =
      Nat.choose (n - 1) (r - 2) := by
  have hn : 0 < n := by omega
  let a := nearGeneralApex n hn
  let B : Finset (Fin n) := (Set.toFinite (nearGeneralBaseSet n)).toFinset
  let coeSet : Finset (Fin n) → Set (Fin n) := fun s ↦ (s : Set (Fin n))
  let ℱ : Set (Set (Fin n)) :=
    coeSet '' ((B.powersetCard (r - 2) : Finset (Finset (Fin n))) : Set (Finset (Fin n)))
  have hℱ_eq : ℱ = {I : Set (Fin n) | I ⊆ nearGeneralBaseSet n ∧ I.ncard = r - 2} := by
    ext I
    simp only [ℱ, coeSet, mem_image, Finset.mem_coe, Finset.mem_powersetCard, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨J, ⟨hJB, hJcard⟩, rfl⟩
      exact ⟨fun x hx ↦ (Set.Finite.mem_toFinset _).mp (hJB hx),
        by simpa [ncard_coe_finset] using hJcard⟩
    · rintro ⟨hIB, hIcard⟩
      refine ⟨(Set.toFinite I).toFinset, ⟨fun x hx ↦ ?_, ?_⟩, Set.Finite.coe_toFinset _⟩
      · exact (Set.Finite.mem_toFinset _).mpr (hIB ((Set.Finite.mem_toFinset _).mp hx))
      · rw [← ncard_eq_toFinset_card I (Set.toFinite I), hIcard]
  have hℱ_card : ℱ.ncard = Nat.choose (n - 1) (r - 2) := by
    rw [ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
      Finset.card_powersetCard, ← ncard_eq_toFinset_card (nearGeneralBaseSet n) (Set.toFinite _),
      nearGeneralBaseSet_ncard hn]
  have him_eq : {H : Set (Fin n) | IsIndepHyperplane (nearGeneralMatroid r n) H} =
      (fun I ↦ insert a I) '' ℱ := by
    ext H
    rw [mem_ofPred_eq, nearGeneralMatroid_isIndepHyperplane_iff hr hrn, mem_image, hℱ_eq]
    exact ⟨fun ⟨I, hIB, hIcard, h⟩ ↦ ⟨I, ⟨hIB, hIcard⟩, h.symm⟩,
      fun ⟨I, ⟨hIB, hIcard⟩, h⟩ ↦ ⟨I, hIB, hIcard, h.symm⟩⟩
  have hinj : Set.InjOn (fun I : Set (Fin n) ↦ insert a I) ℱ := by
    intro I₁ hI₁ I₂ hI₂ hEq
    rw [hℱ_eq] at hI₁ hI₂
    have ha1 : a ∉ I₁ :=
      fun h ↦ (disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl (hI₁.1 h)
    have ha2 : a ∉ I₂ :=
      fun h ↦ (disjoint_nearGeneralBaseSet_apex hn).notMem_of_mem_right rfl (hI₂.1 h)
    have hdiff := congrArg (fun S : Set (Fin n) ↦ S \ {a}) hEq
    rwa [Set.insert_sdiff_self_of_notMem ha1, Set.insert_sdiff_self_of_notMem ha2] at hdiff
  rw [him_eq, hinj.ncard_image, hℱ_card]

/-- Summary of the Section 4 near-general-position construction in terms of ambient dimension `d`:
`n - 1` points in general position in `ℝ^{d-1}` plus one point increasing dimension (`2 ≤ d`,
`d + 2 ≤ n`) yield an orientable simple paving matroid of rank `r = d + 1` with `1` multiple
hyperplane and `Nat.choose (n - 1) (d - 1)` independent hyperplanes. -/
theorem nearGeneralMatroid_summary_dim {d n : ℕ} (hd : 2 ≤ d) (hdn : d + 2 ≤ n) :
    (nearGeneralMatroid (d + 1) n).IsOrientable ∧
    (nearGeneralMatroid (d + 1) n).IsPaving ∧
    (nearGeneralMatroid (d + 1) n).Simple ∧
    (nearGeneralMatroid (d + 1) n).rank = d + 1 ∧
    {H : Set (Fin n) | IsMultipleHyperplane (nearGeneralMatroid (d + 1) n) H}.ncard = 1 ∧
    {H : Set (Fin n) | IsIndepHyperplane (nearGeneralMatroid (d + 1) n) H}.ncard =
      Nat.choose (n - 1) (d - 1) := by
  refine ⟨nearGeneralMatroid_isOrientable (d + 1) n,
    nearGeneralMatroid_isPaving (by omega) (by omega),
    nearGeneralMatroid_simple (by omega) (by omega),
    nearGeneralMatroid_rank (by omega) (by omega),
    nearGeneralMatroid_multipleHyperplane_ncard (by omega) (by omega), ?_⟩
  simpa [show d + 1 - 2 = d - 1 by omega] using
    nearGeneralMatroid_indepHyperplane_ncard (r := d + 1) (n := n) (by omega) (by omega)

end NearGeneralPosition

end Papers.arxiv_2101_12290
