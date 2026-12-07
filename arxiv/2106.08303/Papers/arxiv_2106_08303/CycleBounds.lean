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

public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases

/-!
# Distance-$k$ Dimension of Cycles
Formalization of the cycle results in Section 5 of Jesse Geneson and
Eunjeong Yi, *"The distance-$k$ dimension of graphs"* (`arXiv:2106.08303v2`,
`main.tex`, lines 530--603):
* **Proposition 5.9**: `dim_cycle`.
* **Proposition 5.10**: `adim_c`.
* **Lemma 5.11**: `IsCycleGap`, `lem_cycle`.
* **Theorem 5.12**: `kdim_cycle`.
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2106_08303
open SimpleGraph Finset
lemma cycleGraph_connected {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one
/-- Cyclic shift `(a + t) mod n` on `Fin n`. -/
def finAddNat {n : ℕ} (a : Fin n) (t : ℕ) : Fin n :=
  ⟨(a.val + t) % n, Nat.mod_lt _ a.pos⟩
lemma finAddNat_def {n : ℕ} (a : Fin n) (t : ℕ) :
    finAddNat a t = ⟨(a.val + t) % n, Nat.mod_lt _ a.pos⟩ := rfl
lemma finAddNat_zero {n : ℕ} (a : Fin n) : finAddNat a 0 = a := by
  ext; simp [finAddNat, Nat.mod_eq_of_lt a.isLt]
lemma finAddNat_add {n : ℕ} (a : Fin n) (s t : ℕ) :
    finAddNat (finAddNat a s) t = finAddNat a (s + t) := by
  ext; simp only [finAddNat]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma finAddNat_val {n : ℕ} (a : Fin n) {t : ℕ} (ht : t < n) :
    (finAddNat a t).val = if a.val + t < n then a.val + t else a.val + t - n := by
  have ha := a.isLt; simp only [finAddNat]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Forward cyclic arc length from `x` to `y` in `Fin n`. -/
def cycFwd {n : ℕ} (x y : Fin n) : ℕ :=
  (y.val + n - x.val) % n

lemma cycFwd_def {n : ℕ} (x y : Fin n) : cycFwd x y = (y.val + n - x.val) % n := rfl

lemma cycFwd_lt {n : ℕ} (x y : Fin n) : cycFwd x y < n :=
  Nat.mod_lt _ x.pos

lemma cycFwd_eq_ite {n : ℕ} (x y : Fin n) :
    cycFwd x y = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val := by
  unfold cycFwd; have hx := x.isLt; have hy := y.isLt
  split_ifs with hle
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma finAddNat_cycFwd {n : ℕ} (x y : Fin n) : finAddNat x (cycFwd x y) = y := by
  ext; simp only [finAddNat, cycFwd_eq_ite]; have hx := x.isLt; have hy := y.isLt
  split_ifs with hle
  · have : x.val + (y.val - x.val) = y.val := by omega
    rw [this, Nat.mod_eq_of_lt hy]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

lemma cycFwd_finAddNat {n : ℕ} (x : Fin n) {t : ℕ} (ht : t < n) :
    cycFwd x (finAddNat x t) = t := by
  have hx := x.isLt; simp only [cycFwd_eq_ite, finAddNat_val x ht]; split_ifs <;> omega

lemma cycFwd_add_mod {n : ℕ} (x y z : Fin n) :
    cycFwd x z = (cycFwd x y + cycFwd y z) % n := by
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  unfold cycFwd; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have heq : y.val + n - x.val + (z.val + n - y.val) = (z.val + n - x.val) + n := by omega
  rw [heq, Nat.add_mod_right]

lemma cycFwd_add_symm {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    cycFwd x y + cycFwd y x = n := by
  have hx := x.isLt; have hy := y.isLt; have hne := Fin.val_ne_of_ne hxy
  simp only [cycFwd_eq_ite]; split_ifs <;> omega

/-- Cyclic distance `min (cycFwd x y) (cycFwd y x)` on `Fin n`. -/
def cycDist (n : ℕ) (x y : Fin n) : ℕ :=
  min (cycFwd x y) (cycFwd y x)

lemma cycDist_def (n : ℕ) (x y : Fin n) : cycDist n x y = min (cycFwd x y) (cycFwd y x) := rfl

lemma cycDist_self {n : ℕ} (x : Fin n) : cycDist n x x = 0 := by
  simp [cycDist, cycFwd_eq_ite]

lemma cycDist_comm {n : ℕ} (x y : Fin n) : cycDist n x y = cycDist n y x :=
  min_comm _ _

lemma cycDist_finAddNat {n : ℕ} (x : Fin n) {t : ℕ} (ht : t ≤ n) :
    cycDist n x (finAddNat x t) = min t (n - t) := by
  rcases eq_or_lt_of_le ht with htn | hlt
  · have heq : finAddNat x t = x := by ext; simp [finAddNat, htn, Nat.mod_eq_of_lt x.isLt]
    rw [heq, cycDist_self, htn]; simp
  · rcases eq_or_ne t 0 with rfl | ht0
    · rw [finAddNat_zero, cycDist_self]; simp
    · have hne : x ≠ finAddNat x t := fun h ↦ by
        have := congrArg (cycFwd x) h; rw [cycFwd_finAddNat x hlt] at this
        simp [cycFwd_eq_ite] at this; omega
      have hf := cycFwd_finAddNat x hlt; have hs := cycFwd_add_symm hne
      unfold cycDist; omega

lemma cycDist_eq_one_of_adj {n : ℕ} {x y : Fin n}
    (hadj : (cycleGraph n).Adj x y) : cycDist n x y = 1 := by
  rw [cycleGraph_adj'] at hadj
  have hx := x.isLt; have hy := y.isLt
  have hne : x ≠ y := fun h ↦ by
    subst h; have h0 : (x - x).val = 0 := (Fin.coe_sub_iff_le.mpr le_rfl).trans (Nat.sub_self _)
    omega
  have hxy_val : (x - y).val = cycFwd y x := by
    simp only [cycFwd_eq_ite]
    by_cases hle : y.val ≤ x.val
    · rw [Fin.coe_sub_iff_le.mpr hle, ite_eq_left (by omega)]
    · push Not at hle; rw [Fin.coe_sub_iff_lt.mpr hle, ite_eq_right (by omega)]; omega
  have hyx_val : (y - x).val = cycFwd x y := by
    simp only [cycFwd_eq_ite]
    by_cases hle : x.val ≤ y.val
    · rw [Fin.coe_sub_iff_le.mpr hle, ite_eq_left (by omega)]
    · push Not at hle; rw [Fin.coe_sub_iff_lt.mpr hle, ite_eq_right (by omega)]; omega
  have hs := cycFwd_add_symm hne; unfold cycDist; omega

lemma cycDist_triangle {n : ℕ} (x y z : Fin n) :
    cycDist n x z ≤ cycDist n x y + cycDist n y z := by
  by_cases hxy : x = y; · subst hxy; simp [cycDist_self]
  by_cases hyz : y = z; · subst hyz; simp [cycDist_self]
  by_cases hxz : x = z; · subst hxz; simp [cycDist_self]
  have hs1 := cycFwd_add_symm hxy; have hs2 := cycFwd_add_symm hyz; have hs3 := cycFwd_add_symm hxz
  have hm := cycFwd_add_mod x y z; have hlt1 := cycFwd_lt x y; have hlt2 := cycFwd_lt y z
  unfold cycDist
  rcases le_total (cycFwd x y) (cycFwd y x) with ha | ha <;>
    rcases le_total (cycFwd y z) (cycFwd z y) with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
    by_cases hlt' : cycFwd x y + cycFwd y z < n
    · rw [Nat.mod_eq_of_lt hlt'] at hm; exact (min_le_left _ _).trans_eq hm
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
  · rw [min_eq_left ha, min_eq_right hb]
    by_cases hlt : cycFwd x y + cycFwd y z < n
    · rw [Nat.mod_eq_of_lt hlt] at hm; exact (min_le_right _ _).trans (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right ha, min_eq_left hb]
    by_cases hlt : cycFwd x y + cycFwd y z < n
    · rw [Nat.mod_eq_of_lt hlt] at hm; exact (min_le_right _ _).trans (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right ha, min_eq_right hb]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    exact (min_le_right _ _).trans (by omega)

lemma cycDist_le_walk_length {n : ℕ} {x y : Fin n}
    (p : (cycleGraph n).Walk x y) : cycDist n x y ≤ p.length := by
  induction p with
  | nil => simp [cycDist_self]
  | @cons a b c hab q ih =>
    rw [Walk.length_cons]; have h1 := cycDist_eq_one_of_adj hab
    have h2 := cycDist_triangle a b c; omega

lemma exists_cycleGraph_walk_finAddNat {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    ∀ d : ℕ, ∃ p : (cycleGraph n).Walk x (finAddNat x d), p.length = d
  | 0 => by rw [finAddNat_zero]; exact ⟨.nil, rfl⟩
  | d + 1 => by
    obtain ⟨q, hq⟩ := exists_cycleGraph_walk_finAddNat hn x d
    have hadj : (cycleGraph n).Adj (finAddNat x d) (finAddNat x (d + 1)) := by
      rw [cycleGraph_adj', ← finAddNat_add x d 1]; right
      set u := finAddNat x d; have hu := u.isLt
      by_cases hu1 : u.val + 1 < n
      · have hle : u ≤ finAddNat u 1 := by
          rw [Fin.le_def]; simp [finAddNat, Nat.mod_eq_of_lt hu1]
        rw [Fin.coe_sub_iff_le.mpr hle]; simp [finAddNat, Nat.mod_eq_of_lt hu1]
      · have h0 : (finAddNat u 1).val = 0 := by
          dsimp only [finAddNat]; rw [show u.val + 1 = n by omega, Nat.mod_self]
        have hlt : finAddNat u 1 < u := by
          rw [Fin.lt_def]; omega
        rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp only [finAddNat] at h0 ⊢; omega
    exact ⟨q.append (Walk.cons hadj .nil), by simp [hq]⟩

lemma cycleGraph_dist_eq {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    (cycleGraph n).dist x y = cycDist n x y := by
  have hconn := cycleGraph_connected (by omega : 1 ≤ n)
  refine le_antisymm ?_ ?_
  · unfold cycDist
    rcases le_total (cycFwd x y) (cycFwd y x) with hle | hle
    · rw [min_eq_left hle]
      obtain ⟨p, hp⟩ := exists_cycleGraph_walk_finAddNat hn x (cycFwd x y)
      have h1 : (cycleGraph n).dist x (finAddNat x (cycFwd x y)) ≤ cycFwd x y :=
        (dist_le p).trans_eq hp
      rwa [finAddNat_cycFwd] at h1
    · rw [min_eq_right hle, (cycleGraph n).dist_comm]
      obtain ⟨p, hp⟩ := exists_cycleGraph_walk_finAddNat hn y (cycFwd y x)
      have h1 : (cycleGraph n).dist y (finAddNat y (cycFwd y x)) ≤ cycFwd y x :=
        (dist_le p).trans_eq hp
      rwa [finAddNat_cycFwd] at h1
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    rw [← hp]; exact cycDist_le_walk_length p

/-- Graph automorphism of `cycleGraph n` induced by adding `c` modulo `n`. -/
def cycleGraphShiftIso {n : ℕ} (c : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv :=
    { toFun := fun x ↦ finAddNat x c.val
      invFun := fun x ↦ finAddNat x (n - c.val)
      left_inv := fun x ↦ by
        dsimp only; rw [finAddNat_add]; ext; simp only [finAddNat]
        rw [show x.val + (c.val + (n - c.val)) = x.val + n by have := c.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      right_inv := fun x ↦ by
        dsimp only; rw [finAddNat_add]; ext; simp only [finAddNat]
        rw [show x.val + (n - c.val + c.val) = x.val + n by have := c.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt] }
  map_rel_iff' {a b} := by
    rcases le_or_gt n 2 with hn2 | hn3
    · simp only [cycleGraph_adj', Equiv.coe_fn_mk, finAddNat]
      interval_cases n
      · exact a.elim0
      · fin_cases a; fin_cases b; simp
      · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
    · simp only [Equiv.coe_fn_mk]
      have h1 : ∀ u v : Fin n, (cycleGraph n).Adj u v ↔ cycDist n u v = 1 := fun u v ↦
        ⟨cycDist_eq_one_of_adj, fun hd ↦ by
          by_contra hnadj
          have hne : u ≠ v := fun h ↦ by subst h; simp [cycDist_self] at hd
          have hgt := (cycleGraph_connected (by omega)).one_lt_dist_of_ne_of_not_adj hne hnadj
          rw [cycleGraph_dist_eq hn3] at hgt; omega⟩
      rw [h1, h1]
      have hfwd : ∀ u v : Fin n, cycFwd (finAddNat u c.val) (finAddNat v c.val) = cycFwd u v :=
        fun u v ↦ by
          have hu := u.isLt; have hv := v.isLt; have hc := c.isLt
          simp only [cycFwd_eq_ite, finAddNat_val u hc, finAddNat_val v hc]; split_ifs <;> omega
      simp only [cycDist, hfwd]


/-! ### 3. Cycles (`dim_cycle`, `adim_c`, `lem_cycle`, `kdim_cycle`) -/

section Cycles

private lemma two_le_card_of_isDistKResolvingSet_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {S : Finset (Fin n)} (hres : (cycleGraph n).IsDistKResolvingSet k (S : Set (Fin n))) :
    2 ≤ S.card := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn := cycleGraph_connected (by omega : 1 ≤ n)
  by_contra hlt
  obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp (show S.card ≤ 1 by omega)
  let x := finAddNat v 1; let y := finAddNat v (n - 1)
  have hxy : x ≠ y := fun h ↦ by
    have h1 := congrArg (cycFwd v) h; dsimp only [x, y] at h1
    rw [cycFwd_finAddNat v (by omega), cycFwd_finAddNat v (by omega)] at h1; omega
  rw [hconn.isDistKResolvingSet_iff_dist] at hres
  obtain ⟨w, hwS, hdiff⟩ := hres hxy
  have hwv : w = v := Finset.mem_singleton.mp (hv (Finset.mem_coe.mp hwS))
  subst hwv
  rw [cycleGraph_dist_eq hn, cycleGraph_dist_eq hn,
    cycDist_finAddNat w (by omega), cycDist_finAddNat w (by omega)] at hdiff; omega

/-- **Proposition 5.9**: For `3 ≤ n`, `(cycleGraph n).metricDim = 2`. -/
theorem dim_cycle {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).metricDim = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn := cycleGraph_connected (by omega : 1 ≤ n)
  refine le_antisymm ?_ ?_
  · let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩
    let S : Finset (Fin n) := {u₀, u₁}
    have hgen : (cycleGraph n).IsMetricGenerator (S : Set (Fin n)) := by
      rw [hconn.isMetricGenerator_iff_dist]
      intro x y hxy; by_contra hall; push Not at hall
      have hd0 : cycDist n u₀ x = cycDist n u₀ y := by
        simpa [S, cycleGraph_dist_eq hn] using hall u₀ (by simp [S])
      have hd1 : cycDist n u₁ x = cycDist n u₁ y := by
        simpa [S, cycleGraph_dist_eq hn] using hall u₁ (by simp [S])
      have hx := x.isLt; have hy := y.isLt
      have h0_eq : ∀ z : Fin n, cycDist n u₀ z = min z.val (n - z.val) := fun z ↦ by
        have hz := z.isLt; simp only [cycDist, cycFwd_eq_ite, u₀]
        by_cases hz0 : z.val = 0
        · simp [hz0]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
      have h1_eq : ∀ z : Fin n,
          cycDist n u₁ z = if z.val = 0 then 1 else min (z.val - 1) (n + 1 - z.val) := fun z ↦ by
        have hz := z.isLt; simp only [cycDist, cycFwd_eq_ite, u₁]
        by_cases hz0 : z.val = 0
        · simp [hz0]; omega
        · simp only [hz0, ↓reduceIte]
          by_cases hz1 : z.val = 1
          · simp [hz1]
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
      rw [h0_eq x, h0_eq y] at hd0; rw [h1_eq x, h1_eq y] at hd1
      apply hxy; ext
      by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0 <;>
        simp [hx0, hy0] at hd0 hd1 <;> omega
    exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
  · obtain ⟨S, hScard, hS⟩ := (cycleGraph n).exists_finset_card_eq_metricDim
    rw [← hScard]
    by_contra hlt
    obtain ⟨v, hv⟩ := Finset.card_le_one_iff_subset_singleton.mp (show S.card ≤ 1 by omega)
    let x := finAddNat v 1; let y := finAddNat v (n - 1)
    have hxy : x ≠ y := fun h ↦ by
      have h1 := congrArg (cycFwd v) h; dsimp only [x, y] at h1
      rw [cycFwd_finAddNat v (by omega), cycFwd_finAddNat v (by omega)] at h1; omega
    obtain ⟨w, hwS, hdiff⟩ := (hconn.isMetricGenerator_iff_dist (S : Set (Fin n))).mp hS hxy
    have hwv : w = v := Finset.mem_singleton.mp (hv (Finset.mem_coe.mp hwS))
    subst hwv
    rw [cycleGraph_dist_eq hn, cycleGraph_dist_eq hn,
      cycDist_finAddNat w (by omega), cycDist_finAddNat w (by omega)] at hdiff; omega

/-- A gap of `g` consecutive vertices starting at `a` in `cycleGraph n` with respect to `M`:
the immediately preceding vertex `a - 1` and the right endpoint `a + g` both belong to `M`,
while none of the `g` interior vertices `a + t` (`0 ≤ t < g`) belong to `M`. -/
def IsCycleGap (n : ℕ) (M : Set (Fin n)) (a : Fin n) (g : ℕ) : Prop :=
  (⟨(a.val + (n - 1)) % n, Nat.mod_lt _ a.pos⟩ : Fin n) ∈ M ∧
  (⟨(a.val + g) % n, Nat.mod_lt _ a.pos⟩ : Fin n) ∈ M ∧
  ∀ t < g, (⟨(a.val + t) % n, Nat.mod_lt _ a.pos⟩ : Fin n) ∉ M

/-- Definitional expansion of `IsCycleGap`. -/
theorem isCycleGap_def (n : ℕ) (M : Set (Fin n)) (a : Fin n) (g : ℕ) :
    IsCycleGap n M a g ↔
      (⟨(a.val + (n - 1)) % n, Nat.mod_lt _ a.pos⟩ : Fin n) ∈ M ∧
      (⟨(a.val + g) % n, Nat.mod_lt _ a.pos⟩ : Fin n) ∈ M ∧
      ∀ t < g, (⟨(a.val + t) % n, Nat.mod_lt _ a.pos⟩ : Fin n) ∉ M := Iff.rfl

lemma isCycleGap_iff_finAddNat {n : ℕ} {M : Set (Fin n)} {a : Fin n} {g : ℕ} :
    IsCycleGap n M a g ↔
      finAddNat a (n - 1) ∈ M ∧ finAddNat a g ∈ M ∧ ∀ t < g, finAddNat a t ∉ M := Iff.rfl

private lemma isCycleGap_add_two_le {n : ℕ} {M : Finset (Fin n)} (hM2 : 2 ≤ M.card)
    {a : Fin n} {g : ℕ} (hgap : IsCycleGap n (M : Set (Fin n)) a g) : g + 2 ≤ n := by
  rw [isCycleGap_iff_finAddNat] at hgap
  rcases hgap with ⟨_, hR, hInt⟩
  by_contra hlt; push Not at hlt
  rcases le_or_gt n g with hng | hgn
  · have hmem := hR; rw [← finAddNat_cycFwd a (finAddNat a g)] at hmem
    exact hInt (cycFwd a (finAddNat a g)) ((cycFwd_lt a _).trans_le hng) hmem
  · have hsub : M ⊆ {finAddNat a (n - 1)} := fun v hv ↦ by
      have hge : g ≤ cycFwd a v := by
        by_contra hlt'; exact hInt (cycFwd a v) (by omega) (by rw [finAddNat_cycFwd]; exact hv)
      have hlt_n := cycFwd_lt a v
      rw [Finset.mem_singleton, ← finAddNat_cycFwd a v, show cycFwd a v = n - 1 by omega]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega

private lemma cycDist_ge_of_isCycleGap {n : ℕ} {M : Set (Fin n)} {a : Fin n} {g : ℕ}
    (hgap : IsCycleGap n M a g) {m : Fin n} (hm : m ∈ M)
    {t : ℕ} (ht : t < g) : min (t + 1) (g - t) ≤ cycDist n m (finAddNat a t) := by
  rw [isCycleGap_iff_finAddNat] at hgap
  let s := cycFwd a m; have hs_lt : s < n := cycFwd_lt a m
  have hs_ge : g ≤ s := by
    by_contra hlt; exact hgap.2.2 s (by omega) (by dsimp [s]; rw [finAddNat_cycFwd]; exact hm)
  rw [(finAddNat_cycFwd a m).symm, cycDist_comm,
    show finAddNat a s = finAddNat (finAddNat a t) (s - t) by rw [finAddNat_add]; congr 1; omega,
    cycDist_finAddNat _ (by omega)]
  omega

/-- **Lemma 5.11**: Gap bounds on any distance-`k` resolving set `M` of
`cycleGraph n` (`1 ≤ k`, `2 * k + 3 ≤ n`, `2 ≤ M.card`):
(a) Every gap has at most `2 * k + 1` vertices, and at most one gap has `2 * k + 1` vertices.
(b) If a gap has at least `k + 1` vertices, any neighboring gap has at most `k` vertices. -/
theorem lem_cycle {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ n) {M : Finset (Fin n)}
    (hM_res : (cycleGraph n).IsDistKResolvingSet k (M : Set (Fin n))) (hM2 : 2 ≤ M.card) :
    (∀ {a : Fin n} {g : ℕ}, IsCycleGap n (M : Set (Fin n)) a g → g ≤ 2 * k + 1) ∧
    (∀ {a₁ a₂ : Fin n}, IsCycleGap n (M : Set (Fin n)) a₁ (2 * k + 1) →
      IsCycleGap n (M : Set (Fin n)) a₂ (2 * k + 1) → a₁ = a₂) ∧
    (∀ {a₁ a₂ : Fin n} {g₁ g₂ : ℕ}, IsCycleGap n (M : Set (Fin n)) a₁ g₁ →
      IsCycleGap n (M : Set (Fin n)) a₂ g₂ →
      (a₂ = ⟨(a₁.val + g₁ + 1) % n, Nat.mod_lt _ a₁.pos⟩ ∨
       a₁ = ⟨(a₂.val + g₂ + 1) % n, Nat.mod_lt _ a₂.pos⟩) →
      k + 1 ≤ g₁ → g₂ ≤ k) := by
  have hconn := cycleGraph_connected (by omega : 1 ≤ n)
  rw [hconn.isDistKResolvingSet_iff_dist] at hM_res
  refine ⟨?_, ?_, ?_⟩
  · intro a g hgap; by_contra hgt; push Not at hgt
    have hxy : finAddNat a k ≠ finAddNat a (k + 1) := fun h ↦ by
      have h1 := congrArg (cycFwd a) h
      rw [cycFwd_finAddNat a (by omega), cycFwd_finAddNat a (by omega)] at h1; omega
    obtain ⟨m, hmM, hdiff⟩ := hM_res hxy
    have hdx := cycDist_ge_of_isCycleGap hgap hmM (t := k) (by omega)
    have hdy := cycDist_ge_of_isCycleGap hgap hmM (t := k + 1) (by omega)
    rw [cycleGraph_dist_eq (by omega), cycleGraph_dist_eq (by omega)] at hdiff; omega
  · intro a₁ a₂ hgap₁ hgap₂; by_contra ha12
    have hxy : finAddNat a₁ k ≠ finAddNat a₂ k := fun h ↦ ha12 <| by
      have h1 := congrArg (fun z ↦ finAddNat z (n - k)) h
      rw [finAddNat_add, finAddNat_add] at h1
      have hmod : ∀ u : Fin n, finAddNat u (k + (n - k)) = u := fun u ↦ by
        ext; simp only [finAddNat]; rw [show u.val + (k + (n - k)) = u.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      rwa [hmod, hmod] at h1
    obtain ⟨m, hmM, hdiff⟩ := hM_res hxy
    have hdx := cycDist_ge_of_isCycleGap hgap₁ hmM (t := k) (by omega)
    have hdy := cycDist_ge_of_isCycleGap hgap₂ hmM (t := k) (by omega)
    rw [cycleGraph_dist_eq (by omega), cycleGraph_dist_eq (by omega)] at hdiff; omega
  · suffices hright : ∀ {a₁ a₂ : Fin n} {g₁ g₂ : ℕ},
        IsCycleGap n (M : Set (Fin n)) a₁ g₁ → IsCycleGap n (M : Set (Fin n)) a₂ g₂ →
        a₂ = ⟨(a₁.val + g₁ + 1) % n, Nat.mod_lt _ a₁.pos⟩ → k + 1 ≤ g₁ → g₂ ≤ k by
      intro a₁ a₂ g₁ g₂ hgap₁ hgap₂ hnb hg₁
      rcases hnb with h12 | h21
      · exact hright hgap₁ hgap₂ h12 hg₁
      · by_contra hgt; have := hright hgap₂ hgap₁ h21 (by omega); omega
    intro a₁ a₂ g₁ g₂ hgap₁ hgap₂ ha₂ hg₁
    have hg₁_n := isCycleGap_add_two_le hM2 hgap₁; have hg₂_n := isCycleGap_add_two_le hM2 hgap₂
    by_contra hgt; push Not at hgt
    have ha₂_eq : a₂ = finAddNat a₁ (g₁ + 1) := by ext; exact congrArg Fin.val ha₂
    let v := finAddNat a₁ g₁
    have hxy : finAddNat a₁ (g₁ - 1) ≠ a₂ := fun h ↦ by
      have h1 := congrArg (cycFwd a₁) h
      rw [ha₂_eq, cycFwd_finAddNat a₁ (by omega), cycFwd_finAddNat a₁ (by omega)] at h1; omega
    obtain ⟨m, hmM, hdiff⟩ := hM_res hxy
    rw [cycleGraph_dist_eq (by omega), cycleGraph_dist_eq (by omega)] at hdiff
    rcases eq_or_ne m v with rfl | hmv
    · have hdvx : cycDist n v (finAddNat a₁ (g₁ - 1)) = 1 := by
        have hv_eq : v = finAddNat (finAddNat a₁ (g₁ - 1)) 1 := by
          dsimp [v]; rw [finAddNat_add]; congr 1; omega
        rw [hv_eq, cycDist_comm, cycDist_finAddNat _ (by omega)]; omega
      have hdvy : cycDist n v a₂ = 1 := by
        rw [show a₂ = finAddNat v 1 by dsimp [v]; rw [ha₂_eq, finAddNat_add],
          cycDist_finAddNat _ (by omega)]; omega
      omega
    · let s₁ := cycFwd a₁ m; have hs₁_lt : s₁ < n := cycFwd_lt a₁ m
      have hs₁_ne : s₁ ≠ g₁ := fun h ↦ hmv <| by
        rw [← finAddNat_cycFwd a₁ m]; dsimp [v, s₁] at *; rw [h]
      have hs₁_ge1 : g₁ + 1 ≤ s₁ := by
        by_contra hlt
        exact (isCycleGap_iff_finAddNat.mp hgap₁).2.2 s₁ (by omega)
          (by dsimp [s₁]; rw [finAddNat_cycFwd]; exact hmM)
      have hs₁_ge2 : g₁ + 1 + g₂ ≤ s₁ := by
        by_contra hlt; let r := s₁ - (g₁ + 1)
        have hm_r : finAddNat a₂ r = m := by
          rw [ha₂_eq, finAddNat_add, show g₁ + 1 + r = s₁ by omega]; exact finAddNat_cycFwd a₁ m
        exact (isCycleGap_iff_finAddNat.mp hgap₂).2.2 r (by omega) (hm_r ▸ hmM)
      have hdx : k + 1 ≤ cycDist n m (finAddNat a₁ (g₁ - 1)) := by
        rw [(finAddNat_cycFwd a₁ m).symm, cycDist_comm,
          show finAddNat a₁ s₁ = finAddNat (finAddNat a₁ (g₁ - 1)) (s₁ - (g₁ - 1)) by
            rw [finAddNat_add]; congr 1; omega, cycDist_finAddNat _ (by omega)]; omega
      have hdy : k + 1 ≤ cycDist n m a₂ := by
        rw [(finAddNat_cycFwd a₁ m).symm, cycDist_comm, ha₂_eq,
          show finAddNat a₁ s₁ = finAddNat (finAddNat a₁ (g₁ + 1)) (s₁ - (g₁ + 1)) by
            rw [finAddNat_add]; congr 1; omega, cycDist_finAddNat _ (by omega)]; omega
      omega

/-- Minimum positive forward cyclic distance from `u` to another element of `S`. -/
def cycStep {n : ℕ} (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) (u : Fin n) : ℕ :=
  ((S.erase u).image fun w ↦ cycFwd u w).min'
    (Finset.image_nonempty.mpr (Finset.card_pos.mp (by
      by_cases hu : u ∈ S
      · rw [Finset.card_erase_of_mem hu]; omega
      · rw [Finset.erase_eq_of_notMem hu]; omega)))

lemma cycStep_mem_image {n : ℕ} (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) (u : Fin n) :
    cycStep S hS2 u ∈ (S.erase u).image fun w ↦ cycFwd u w :=
  Finset.min'_mem _ _

lemma cycStep_pos_lt {n : ℕ} (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) (u : Fin n) :
    1 ≤ cycStep S hS2 u ∧ cycStep S hS2 u < n := by
  obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp (cycStep_mem_image S hS2 u)
  rw [← hfw]
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hw).1 ?_, cycFwd_lt u w⟩
  rw [← finAddNat_cycFwd u w, h0, finAddNat_zero]

lemma finAddNat_cycStep_mem {n : ℕ} (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) (u : Fin n) :
    finAddNat u (cycStep S hS2 u) ∈ S := by
  obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp (cycStep_mem_image S hS2 u)
  rw [← hfw, finAddNat_cycFwd]; exact (Finset.mem_erase.mp hw).2

lemma cycStep_le_cycFwd {n : ℕ} (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) {u w : Fin n}
    (hw : w ∈ S) (hwu : w ≠ u) : cycStep S hS2 u ≤ cycFwd u w :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hwu, hw⟩))

private lemma cycStep_pair_left {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (hS2 : 2 ≤ ({u, v} : Finset (Fin n)).card) :
    cycStep ({u, v} : Finset (Fin n)) hS2 u = cycFwd u v := by
  have : ({u, v} : Finset (Fin n)).erase u = {v} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro ⟨h1, h2 | rfl⟩ <;> simp_all [huv.symm]
  simp [cycStep, this]

private lemma cycStep_pair_right {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    (hS2 : 2 ≤ ({u, v} : Finset (Fin n)).card) :
    cycStep ({u, v} : Finset (Fin n)) hS2 v = cycFwd v u := by
  have : ({u, v} : Finset (Fin n)).erase v = {u} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro ⟨h1, h2 | rfl⟩ <;> simp_all
  simp [cycStep, this]

attribute [local irreducible] cycStep

private lemma isCycleGap_cycStep {n : ℕ} {S : Finset (Fin n)} (hS2 : 2 ≤ S.card) {u : Fin n}
    (hu : u ∈ S) : IsCycleGap n (S : Set (Fin n)) (finAddNat u 1) (cycStep S hS2 u - 1) := by
  have hpos := cycStep_pos_lt S hS2 u
  rw [isCycleGap_iff_finAddNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [finAddNat_add]
    have heq : finAddNat u (1 + (n - 1)) = u := by
      ext; simp only [finAddNat, show 1 + (n - 1) = n by have := u.pos; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    rw [heq]; exact hu
  · rw [finAddNat_add, show 1 + (cycStep S hS2 u - 1) = cycStep S hS2 u by omega]
    exact finAddNat_cycStep_mem S hS2 u
  · intro t ht hm; rw [finAddNat_add] at hm
    have hne : finAddNat u (1 + t) ≠ u := fun h ↦ by
      have := congrArg (cycFwd u) h; rw [cycFwd_finAddNat u (by omega)] at this
      simp [cycFwd_eq_ite] at this
    have hle := cycStep_le_cycFwd S hS2 hm hne
    rw [cycFwd_finAddNat u (by omega)] at hle; omega

lemma cycNext_injOn {n : ℕ} (S : Finset (Fin n)) (hS3 : 3 ≤ S.card) :
    Set.InjOn (fun u ↦ finAddNat u (cycStep S (by omega) u)) (S : Set (Fin n)) := by
  intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
  have hs₁ := cycStep_pos_lt S (by omega) u₁; have hs₂ := cycStep_pos_lt S (by omega) u₂
  have hle₁ := cycStep_le_cycFwd S (by omega) hu₂ (Ne.symm hne)
  have hle₂ := cycStep_le_cycFwd S (by omega) hu₁ hne
  have hsym := cycFwd_add_symm hne
  have h2 := congrArg (cycFwd u₁) heq
  have hL := cycFwd_finAddNat u₁ hs₁.2; have hR := cycFwd_finAddNat u₂ hs₂.2
  rw [hL, cycFwd_add_mod u₁ u₂, hR] at h2
  by_cases hlt : cycFwd u₁ u₂ + cycStep S (by omega) u₂ < n
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega

lemma cycStep_sum_eq {n : ℕ} (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) :
    ∑ u ∈ S, cycStep S hS2 u = n := by
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint
      fun u ↦ (Finset.range (cycStep S hS2 u)).image (finAddNat u) := by
    intro u₁ hu₁ u₂ hu₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hz₂
    rw [Finset.mem_range] at ht₁ ht₂
    have hs₁ := cycStep_pos_lt S hS2 u₁; have hs₂ := cycStep_pos_lt S hS2 u₂
    have hle₁ := cycStep_le_cycFwd S hS2 hu₂ (Ne.symm hne)
    have hle₂ := cycStep_le_cycFwd S hS2 hu₁ hne
    have hsym := cycFwd_add_symm hne
    have h1 := congrArg (cycFwd u₁) heq
    have hL := cycFwd_finAddNat u₁ (by omega : t₁ < n)
    have hR := cycFwd_finAddNat u₂ (by omega : t₂ < n)
    rw [hL, cycFwd_add_mod u₁ u₂, hR] at h1
    by_cases hlt : cycFwd u₁ u₂ + t₂ < n
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  have huniv : S.biUnion (fun u ↦ (Finset.range (cycStep S hS2 u)).image (finAddNat u)) =
      Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S (fun u ↦ cycFwd u z)
      (Finset.card_pos.mp (by omega))
    refine ⟨u, huS, cycFwd u z, ?_, finAddNat_cycFwd u z⟩
    by_contra hge; push Not at hge
    let w := finAddNat u (cycStep S hS2 u)
    have hmin_w := hmin w (finAddNat_cycStep_mem S hS2 u)
    have hmod := cycFwd_add_mod u w z
    rw [cycFwd_finAddNat u (cycStep_pos_lt S hS2 u).2] at hmod
    have hlt_uz := cycFwd_lt u z; have hlt_wz := cycFwd_lt w z
    have hpos_u := (cycStep_pos_lt S hS2 u).1
    have hlt : cycStep S hS2 u + cycFwd w z < n := by
      by_contra hge'; push Not at hge'
      have hstp_lt := (cycStep_pos_lt S hS2 u).2
      rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_fin] at hcard
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).symm.trans hcard
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have hs := (cycStep_pos_lt S hS2 u).2; have h1 := congrArg (cycFwd u) hab
  rw [cycFwd_finAddNat u (by omega), cycFwd_finAddNat u (by omega)] at h1; exact h1

private lemma not_finAddNat_in_gap {n : ℕ} (S : Finset (Fin n)) (hS2 : 2 ≤ S.card)
    {a₁ a₂ : Fin n} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha12 : a₁ ≠ a₂) {s₂ d : ℕ}
    (hs₂ : s₂ < cycStep S hS2 a₂ - 1) (hd_pos : 1 ≤ d) (hd_lt : d < cycStep S hS2 a₁) :
    finAddNat a₂ (s₂ + 1) ≠ finAddNat a₁ d := by
  intro h
  have h1 := congrArg (cycFwd a₂) h
  have hs₂_lt : s₂ + 1 < n := by have := (cycStep_pos_lt S hS2 a₂).2; omega
  have hd_lt_n : d < n := by have := (cycStep_pos_lt S hS2 a₁).2; omega
  have hL := cycFwd_finAddNat a₂ hs₂_lt; have hR := cycFwd_finAddNat a₁ hd_lt_n
  rw [hL, cycFwd_add_mod a₂ a₁ (finAddNat a₁ d), hR] at h1
  have hle₁ := cycStep_le_cycFwd S hS2 ha₁ ha12
  have hle₂ := cycStep_le_cycFwd S hS2 ha₂ ha12.symm
  have hsym := cycFwd_add_symm ha12
  have hlt_a := cycFwd_lt a₂ a₁
  have hsum : cycFwd a₂ a₁ + d < n := by omega
  rw [Nat.mod_eq_of_lt hsum] at h1; omega

private lemma min_min_sub_eq {n k L s d : ℕ} (hn : 3 * k + 4 ≤ n) (hL : L ≤ 2 * k + 1)
    (hs : s < L) (hsd : L - s = d) :
    min (min (s + 1) (n - (s + 1))) (k + 1) = min (L + 1 - d) (k + 1) := by
  omega

private lemma min_min_ge_eq {n k a : ℕ} (hn : 3 * k + 4 ≤ n) (ha : a ≤ 2 * k + 2) :
    min (min a (n - a)) (k + 1) = min a (k + 1) := by
  omega

private lemma nat_gap_contra {n k L₁ L₂ d : ℕ} (hn : 3 * k + 4 ≤ n) (hk : 1 ≤ k)
    (hL₁ : L₁ ≤ 2 * k + 1) (hL₂ : L₂ ≤ 2 * k + 1)
    (hd1 : 1 ≤ d) (hdk : d < k + 1) (hdL₁ : d ≤ L₁) (hdL₂ : d ≤ L₂)
    (hnb : k + 1 ≤ L₁ → L₂ ≤ k)
    (h1 : min (L₁ + 1 - d) (k + 1) = min (min (L₁ + 1 + d) (n - (L₁ + 1 + d))) (k + 1))
    (h2 : min (min (L₂ + 1 + d) (n - (L₂ + 1 + d))) (k + 1) = min (L₂ + 1 - d) (k + 1)) :
    False := by
  by_cases hL1k : k + 1 ≤ L₁
  · have := hnb hL1k; omega
  · omega

private lemma eq_of_min_eq_of_le_two_mul_add_one {k L t₁ t₂ : ℕ}
    (hL : L ≤ 2 * k + 1) (ht₁ : t₁ < L) (ht₂ : t₂ < L)
    (h1 : min (t₁ + 1) (k + 1) = min (t₂ + 1) (k + 1))
    (h2 : min (L - t₁) (k + 1) = min (L - t₂) (k + 1)) : t₁ = t₂ := by
  omega

private lemma gap_cond_distinct_contra_left {n k : ℕ} (hn : 3 * k + 4 ≤ n) (hk : 1 ≤ k)
    {S : Finset (Fin n)} (hS2 : 2 ≤ S.card)
    (hmax : ∀ u ∈ S, cycStep S hS2 u - 1 ≤ 2 * k + 1)
    (hnb_prev : ∀ u w, u ∈ S → w ∈ S → finAddNat u (cycStep S hS2 u) = w →
      k + 1 ≤ cycStep S hS2 w - 1 → cycStep S hS2 u - 1 ≤ k)
    {a₁ a₂ : Fin n} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha12 : a₁ ≠ a₂)
    {s₁ s₂ : ℕ} (hs₁ : s₁ < cycStep S hS2 a₁ - 1) (hs₂ : s₂ < cycStep S hS2 a₂ - 1)
    {p q : Fin n} (hp : p = finAddNat a₁ (s₁ + 1)) (hq : q = finAddNat a₂ (s₂ + 1))
    (hdeq : ∀ m ∈ S, min (cycDist n m p) (k + 1) = min (cycDist n m q) (k + 1))
    {d : ℕ} (hd : d = min (s₁ + 1) (cycStep S hS2 a₁ - 1 - s₁))
    (hmin_le : d ≤ min (s₂ + 1) (cycStep S hS2 a₂ - 1 - s₂))
    (hdk : d < k + 1) (hs1d : s₁ + 1 = d) : False := by
  obtain ⟨stp₁, hstp₁⟩ : ∃ stp₁, stp₁ = cycStep S hS2 a₁ := ⟨_, rfl⟩
  obtain ⟨stp₂, hstp₂⟩ : ∃ stp₂, stp₂ = cycStep S hS2 a₂ := ⟨_, rfl⟩
  have hpos₁ : 1 ≤ stp₁ ∧ stp₁ < n := hstp₁ ▸ cycStep_pos_lt S hS2 a₁
  have hpos₂ : 1 ≤ stp₂ ∧ stp₂ < n := hstp₂ ▸ cycStep_pos_lt S hS2 a₂
  have hlt₁ : stp₁ < n := hpos₁.2; have hlt₂ : stp₂ < n := hpos₂.2
  have hf₁ : stp₁ - 1 ≤ 2 * k + 1 := hstp₁ ▸ hmax a₁ ha₁
  have hf₂ : stp₂ - 1 ≤ 2 * k + 1 := hstp₂ ▸ hmax a₂ ha₂
  rw [← hstp₁] at hs₁ hd; rw [← hstp₂] at hs₂ hmin_le
  have hd_lt : d < n := by omega
  have hdp_a₁ : cycDist n a₁ p = d := by rw [hp, cycDist_finAddNat a₁ (by omega)]; omega
  have hdq_a₁ : cycDist n a₁ q = d := by have := hdeq a₁ ha₁; rw [hdp_a₁] at this; omega
  have hq_back : q = finAddNat a₁ (n - d) := by
    have hs₂' : s₂ < cycStep S hS2 a₂ - 1 := by rw [← hstp₂]; exact hs₂
    have hd_lt' : d < cycStep S hS2 a₁ := by rw [← hstp₁]; omega
    have hq_not_fwd : cycFwd a₁ q ≠ d := fun h ↦
      not_finAddNat_in_gap S hS2 ha₁ ha₂ ha12 hs₂' (by omega) hd_lt'
        (hq.symm.trans (by rw [← finAddNat_cycFwd a₁ q, h]))
    unfold cycDist at hdq_a₁
    have hsym := cycFwd_add_symm (fun h : q = a₁ ↦ by subst h; simp at hdq_a₁; omega)
    rw [← finAddNat_cycFwd a₁ q]; congr 1; omega
  obtain ⟨w₂, hw₂_def⟩ : ∃ w₂, w₂ = finAddNat a₂ stp₂ := ⟨_, rfl⟩
  have hw₂S : w₂ ∈ S := by rw [hw₂_def, hstp₂]; exact finAddNat_cycStep_mem S hS2 a₂
  have hw₂_eq_a₁ : w₂ = a₁ := by
    by_contra hw2a1
    have hle_w : stp₁ ≤ cycFwd a₁ w₂ := by rw [hstp₁]; exact cycStep_le_cycFwd S hS2 hw₂S hw2a1
    have hle_a : stp₂ ≤ cycFwd a₂ a₁ := by rw [hstp₂]; exact cycStep_le_cycFwd S hS2 ha₁ ha12
    have hfwd_a2a1 : cycFwd a₂ a₁ = stp₂ + cycFwd w₂ a₁ := by
      have hm := cycFwd_add_mod a₂ w₂ a₁
      rw [hw₂_def, cycFwd_finAddNat a₂ (t := stp₂) hlt₂, ← hw₂_def] at hm
      have hlt_a := cycFwd_lt a₂ a₁; have hlt_w := cycFwd_lt w₂ a₁
      by_cases hsum : stp₂ + cycFwd w₂ a₁ < n
      · rw [Nat.mod_eq_of_lt hsum] at hm; exact hm
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
    have hsym_w := cycFwd_add_symm (Ne.symm hw2a1)
    have hlt_a2a1 := cycFwd_lt a₂ a₁; have hlt_a1w2 := cycFwd_lt a₁ w₂
    have hq_w₂ : q = finAddNat w₂ (n - (stp₂ - 1 - s₂)) := by
      rw [hw₂_def, hq, finAddNat_add]; ext; simp only [finAddNat]
      rw [show a₂.val + (stp₂ + (n - (stp₂ - 1 - s₂))) = a₂.val + (s₂ + 1) + n by omega,
        Nat.add_mod_right]
    have h1 := congrArg (cycFwd a₁) (hq_w₂.symm.trans hq_back)
    have hL := cycFwd_finAddNat a₁ (t := n - d) (by omega)
    have hR := cycFwd_finAddNat w₂ (t := n - (stp₂ - 1 - s₂)) (by omega)
    rw [hL, cycFwd_add_mod a₁ w₂ (finAddNat w₂ (n - (stp₂ - 1 - s₂))), hR] at h1
    have hge_n : n ≤ cycFwd a₁ w₂ + (n - (stp₂ - 1 - s₂)) := by omega
    rw [Nat.mod_eq_sub_mod hge_n, Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hf2d : stp₂ - 1 - s₂ = d := by
    have hq_w₂ : q = finAddNat a₁ (n - (stp₂ - 1 - s₂)) := by
      rw [← hw₂_eq_a₁, hw₂_def, hq, finAddNat_add]; ext; simp only [finAddNat]
      rw [show a₂.val + (stp₂ + (n - (stp₂ - 1 - s₂))) = a₂.val + (s₂ + 1) + n by omega,
        Nat.add_mod_right]
    have h1 := congrArg (cycFwd a₁) (hq_w₂.symm.trans hq_back)
    have hL := cycFwd_finAddNat a₁ (t := n - (stp₂ - 1 - s₂)) (by omega)
    have hR := cycFwd_finAddNat a₁ (t := n - d) (by omega)
    rw [hL, hR] at h1; omega
  obtain ⟨w₁, hw₁_def⟩ : ∃ w₁, w₁ = finAddNat a₁ stp₁ := ⟨_, rfl⟩
  have hw₁S : w₁ ∈ S := by rw [hw₁_def, hstp₁]; exact finAddNat_cycStep_mem S hS2 a₁
  have hnb12 : k + 1 ≤ stp₁ - 1 → stp₂ - 1 ≤ k := fun h ↦ by
    rw [hstp₁] at h; rw [hstp₂]
    exact hnb_prev a₂ a₁ ha₂ ha₁ (by rw [← hstp₂, ← hw₂_def, hw₂_eq_a₁]) h
  have ha_w1 : s₁ + 1 + (stp₁ - 1 + 1 - d) = stp₁ := by omega
  have ha_a2 : stp₂ + (s₁ + 1) = stp₂ - 1 + 1 + d := by omega
  have hw₁_eq_p : w₁ = finAddNat p (stp₁ - 1 + 1 - d) := by
    rw [hw₁_def, hp, finAddNat_add, ha_w1]
  have hw₁_eq_q : w₁ = finAddNat q (stp₁ - 1 + 1 + d) := by
    rw [hw₁_def, hq_back, finAddNat_add]; ext; simp only [finAddNat]
    rw [show a₁.val + (n - d + (stp₁ - 1 + 1 + d)) = a₁.val + stp₁ + n by omega,
      Nat.add_mod_right]
  have hp_eq_a2 : p = finAddNat a₂ (stp₂ - 1 + 1 + d) := by
    rw [hp, ← hw₂_eq_a₁, hw₂_def, finAddNat_add, ha_a2]
  have hdp_w₁ : min (cycDist n w₁ p) (k + 1) = min (stp₁ - 1 + 1 - d) (k + 1) := by
    rw [hw₁_eq_p, cycDist_comm, cycDist_finAddNat p (by omega)]
    exact min_min_ge_eq hn (by omega)
  have hdq_w₁ : cycDist n w₁ q = min (stp₁ - 1 + 1 + d) (n - (stp₁ - 1 + 1 + d)) := by
    rw [hw₁_eq_q, cycDist_comm, cycDist_finAddNat q (by omega)]
  have hdp_a₂ : cycDist n a₂ p = min (stp₂ - 1 + 1 + d) (n - (stp₂ - 1 + 1 + d)) := by
    rw [hp_eq_a2, cycDist_finAddNat a₂ (by omega)]
  have hdq_a₂ : min (cycDist n a₂ q) (k + 1) = min (stp₂ - 1 + 1 - d) (k + 1) := by
    rw [hq, cycDist_finAddNat a₂ (by omega)]
    exact min_min_sub_eq hn hf₂ hs₂ hf2d
  have heq_w₁ := hdeq w₁ hw₁S; have heq_a₂ := hdeq a₂ ha₂
  rw [hdp_w₁, hdq_w₁] at heq_w₁; rw [hdp_a₂, hdq_a₂] at heq_a₂
  exact nat_gap_contra hn hk hf₁ hf₂ (by omega) hdk (by omega) (by omega) hnb12 heq_w₁ heq_a₂

private lemma gap_cond_distinct_contra_right {n k : ℕ} (hn : 3 * k + 4 ≤ n) (hk : 1 ≤ k)
    {S : Finset (Fin n)} (hS2 : 2 ≤ S.card)
    (hmax : ∀ u ∈ S, cycStep S hS2 u - 1 ≤ 2 * k + 1)
    (hnb : ∀ u ∈ S, k + 1 ≤ cycStep S hS2 u - 1 →
      cycStep S hS2 (finAddNat u (cycStep S hS2 u)) - 1 ≤ k)
    {a₁ a₂ : Fin n} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha12 : a₁ ≠ a₂)
    {s₁ s₂ : ℕ} (hs₁ : s₁ < cycStep S hS2 a₁ - 1) (hs₂ : s₂ < cycStep S hS2 a₂ - 1)
    {p q : Fin n} (hp : p = finAddNat a₁ (s₁ + 1)) (hq : q = finAddNat a₂ (s₂ + 1))
    (hdeq : ∀ m ∈ S, min (cycDist n m p) (k + 1) = min (cycDist n m q) (k + 1))
    {d : ℕ} (hd : d = min (s₁ + 1) (cycStep S hS2 a₁ - 1 - s₁))
    (hdk : d < k + 1) (hf1d : cycStep S hS2 a₁ - 1 - s₁ = d) : False := by
  obtain ⟨stp₁, hstp₁⟩ : ∃ stp₁, stp₁ = cycStep S hS2 a₁ := ⟨_, rfl⟩
  obtain ⟨stp₂, hstp₂⟩ : ∃ stp₂, stp₂ = cycStep S hS2 a₂ := ⟨_, rfl⟩
  have hpos₁ : 1 ≤ stp₁ ∧ stp₁ < n := hstp₁ ▸ cycStep_pos_lt S hS2 a₁
  have hpos₂ : 1 ≤ stp₂ ∧ stp₂ < n := hstp₂ ▸ cycStep_pos_lt S hS2 a₂
  have hlt₁ : stp₁ < n := hpos₁.2; have hlt₂ : stp₂ < n := hpos₂.2
  have hf₁ : stp₁ - 1 ≤ 2 * k + 1 := hstp₁ ▸ hmax a₁ ha₁
  have hf₂ : stp₂ - 1 ≤ 2 * k + 1 := hstp₂ ▸ hmax a₂ ha₂
  rw [← hstp₁] at hs₁ hd hf1d; rw [← hstp₂] at hs₂
  have hd_lt : d < n := by omega
  obtain ⟨w₁, hw₁_def⟩ : ∃ w₁, w₁ = finAddNat a₁ stp₁ := ⟨_, rfl⟩
  have hw₁S : w₁ ∈ S := by rw [hw₁_def, hstp₁]; exact finAddNat_cycStep_mem S hS2 a₁
  have ha_w1d : stp₁ = s₁ + 1 + d := by omega
  have hw₁_eq_pd : w₁ = finAddNat p d := by rw [hw₁_def, hp, finAddNat_add, ha_w1d]
  have hdp_w₁ : min (cycDist n w₁ p) (k + 1) = min d (k + 1) := by
    rw [hw₁_eq_pd, cycDist_comm, cycDist_finAddNat p (by omega)]; omega
  have hdq_w₁ : cycDist n w₁ q = d := by have := hdeq w₁ hw₁S; rw [hdp_w₁] at this; omega
  have hq_fwd : q = finAddNat w₁ d := by
    have hq_not_back : cycFwd q w₁ ≠ d := fun h ↦ by
      have hq_eq : w₁ = finAddNat q d := by rw [← finAddNat_cycFwd q w₁, h]
      have ha_stpd : stp₁ - d + d = stp₁ := by omega
      have hq_a1 : q = finAddNat a₁ (stp₁ - d) := by
        have h1 : finAddNat q d = finAddNat (finAddNat a₁ (stp₁ - d)) d := by
          rw [← hq_eq, hw₁_def, finAddNat_add, ha_stpd]
        have h2 := congrArg (fun z ↦ finAddNat z (n - d)) h1
        rw [finAddNat_add, finAddNat_add] at h2
        have hmod : ∀ z : Fin n, finAddNat z (d + (n - d)) = z := fun z ↦ by
          ext; simp only [finAddNat]; rw [show z.val + (d + (n - d)) = z.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
        rwa [hmod, hmod] at h2
      have hs₂' : s₂ < cycStep S hS2 a₂ - 1 := by rw [← hstp₂]; exact hs₂
      have hstpd_lt : stp₁ - d < cycStep S hS2 a₁ := by rw [← hstp₁]; omega
      exact not_finAddNat_in_gap S hS2 ha₁ ha₂ ha12 hs₂' (by omega) hstpd_lt
        (hq.symm.trans hq_a1)
    unfold cycDist at hdq_w₁; rw [← finAddNat_cycFwd w₁ q]; congr 1; omega
  have hw₁_eq_a₂ : w₁ = a₂ := by
    by_contra hw1a2
    have hfw1q : cycFwd w₁ q = d := by rw [hq_fwd, cycFwd_finAddNat w₁ hd_lt]
    have hfa2q : cycFwd a₂ q = s₂ + 1 := by rw [hq, cycFwd_finAddNat a₂ (by omega)]
    have hle_a2w1 : stp₂ ≤ cycFwd a₂ w₁ := by rw [hstp₂]; exact cycStep_le_cycFwd S hS2 hw₁S hw1a2
    have hsym_w := cycFwd_add_symm (Ne.symm hw1a2)
    have hlt_a2w1 := cycFwd_lt a₂ w₁; have hlt_w1a2 := cycFwd_lt w₁ a₂
    have hm := cycFwd_add_mod w₁ a₂ q
    rw [hfw1q, hfa2q, Nat.mod_eq_of_lt (by omega)] at hm
    have hpos_t : 1 ≤ cycFwd w₁ a₂ := Nat.pos_of_ne_zero fun h0 ↦ hw1a2 <| by
      rw [← finAddNat_cycFwd w₁ a₂, h0, finAddNat_zero]
    have ha2_eq_p : a₂ = finAddNat p (d + cycFwd w₁ a₂) := by
      conv_lhs => rw [← finAddNat_cycFwd w₁ a₂]
      rw [hw₁_eq_pd, finAddNat_add]
    have hd_a2p : min (cycDist n a₂ p) (k + 1) = min (d + cycFwd w₁ a₂) (k + 1) := by
      conv_lhs => rw [ha2_eq_p]
      rw [cycDist_comm, cycDist_finAddNat p (by omega)]
      exact min_min_ge_eq hn (a := d + cycFwd w₁ a₂) (by omega)
    have hd_a2q : min (cycDist n a₂ q) (k + 1) = min (s₂ + 1) (k + 1) := by
      rw [hq, cycDist_finAddNat a₂ (by omega)]
      exact min_min_ge_eq hn (by omega)
    have heq := hdeq a₂ ha₂
    rw [hd_a2p, hd_a2q] at heq; omega
  have hs2d : s₂ + 1 = d := by
    have h1 := congrArg (cycFwd a₂) (hq.symm.trans hq_fwd)
    rw [hw₁_eq_a₂, cycFwd_finAddNat a₂ (t := s₂ + 1) (by omega),
      cycFwd_finAddNat a₂ (t := d) hd_lt] at h1
    exact h1
  obtain ⟨w₂, hw₂_def⟩ : ∃ w₂, w₂ = finAddNat a₂ stp₂ := ⟨_, rfl⟩
  have hw₂S : w₂ ∈ S := by rw [hw₂_def, hstp₂]; exact finAddNat_cycStep_mem S hS2 a₂
  have hnb12 : k + 1 ≤ stp₁ - 1 → stp₂ - 1 ≤ k := fun h ↦ by
    rw [hstp₁] at h; have h1 := hnb a₁ ha₁ h
    rw [← hstp₁, ← hw₁_def, hw₁_eq_a₂, ← hstp₂] at h1; exact h1
  have ha_q1 : stp₁ + (s₂ + 1) = stp₁ - 1 + 1 + d := by omega
  have ha_w2p : s₁ + 1 + (stp₂ - 1 + 1 + d) = stp₁ + stp₂ := by omega
  have ha_w2q : s₂ + 1 + (stp₂ - 1 + 1 - d) = stp₂ := by omega
  have hq_eq_a1 : q = finAddNat a₁ (stp₁ - 1 + 1 + d) := by
    rw [hq, ← hw₁_eq_a₂, hw₁_def, finAddNat_add, ha_q1]
  have hw₂_eq_p : w₂ = finAddNat p (stp₂ - 1 + 1 + d) := by
    rw [hw₂_def, hp, finAddNat_add, ha_w2p, ← finAddNat_add, ← hw₁_def, hw₁_eq_a₂]
  have hw₂_eq_q : w₂ = finAddNat q (stp₂ - 1 + 1 - d) := by
    rw [hw₂_def, hq, finAddNat_add, ha_w2q]
  have hdp_a₁ : min (cycDist n a₁ p) (k + 1) = min (stp₁ - 1 + 1 - d) (k + 1) := by
    rw [hp, cycDist_finAddNat a₁ (by omega)]
    exact min_min_sub_eq hn hf₁ hs₁ hf1d
  have hdq_a₁ : cycDist n a₁ q = min (stp₁ - 1 + 1 + d) (n - (stp₁ - 1 + 1 + d)) := by
    rw [hq_eq_a1, cycDist_finAddNat a₁ (by omega)]
  have hdp_w₂ : cycDist n w₂ p = min (stp₂ - 1 + 1 + d) (n - (stp₂ - 1 + 1 + d)) := by
    rw [hw₂_eq_p, cycDist_comm, cycDist_finAddNat p (by omega)]
  have hdq_w₂ : min (cycDist n w₂ q) (k + 1) = min (stp₂ - 1 + 1 - d) (k + 1) := by
    rw [hw₂_eq_q, cycDist_comm, cycDist_finAddNat q (by omega)]
    exact min_min_ge_eq hn (by omega)
  have heq_a₁ := hdeq a₁ ha₁; have heq_w₂ := hdeq w₂ hw₂S
  rw [hdp_a₁, hdq_a₁] at heq_a₁; rw [hdp_w₂, hdq_w₂] at heq_w₂
  exact nat_gap_contra hn hk hf₁ hf₂ (by omega) hdk (by omega) (by omega) hnb12 heq_a₁ heq_w₂

private lemma isDistKResolvingSet_cycleGraph_of_gap_cond {n k : ℕ} (hn : 3 * k + 4 ≤ n)
    (hk : 1 ≤ k) {S : Finset (Fin n)} (hS2 : 2 ≤ S.card)
    (hmax : ∀ u ∈ S, cycStep S hS2 u - 1 ≤ 2 * k + 1)
    (huniq : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      cycStep S hS2 u₁ - 1 = 2 * k + 1 → cycStep S hS2 u₂ - 1 = 2 * k + 1 → u₁ = u₂)
    (hnb : ∀ u ∈ S, k + 1 ≤ cycStep S hS2 u - 1 →
      cycStep S hS2 (finAddNat u (cycStep S hS2 u)) - 1 ≤ k)
    (hnb_prev : ∀ u w, u ∈ S → w ∈ S → finAddNat u (cycStep S hS2 u) = w →
      k + 1 ≤ cycStep S hS2 w - 1 → cycStep S hS2 u - 1 ≤ k) :
    (cycleGraph n).IsDistKResolvingSet k (S : Set (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn := cycleGraph_connected (by omega : 1 ≤ n)
  rw [hconn.isDistKResolvingSet_iff_dist]
  intro x y hxy; by_contra hall; push Not at hall
  have hdist_eq : ∀ m ∈ S, min (cycDist n m x) (k + 1) = min (cycDist n m y) (k + 1) := by
    intro m hm; have h1 := hall m (Finset.mem_coe.mpr hm)
    rwa [cycleGraph_dist_eq (by omega), cycleGraph_dist_eq (by omega)] at h1
  have hxS : x ∉ S := fun hx ↦ by
    have h1 := hdist_eq x hx; rw [cycDist_self] at h1
    have hxy0 : cycDist n x y = 0 := by omega
    apply hxy
    have := cycFwd_add_symm (Ne.symm hxy); unfold cycDist at hxy0
    have h1' : cycFwd x y ≠ 0 := fun h ↦ hxy (by rw [← finAddNat_cycFwd x y, h, finAddNat_zero])
    have h2' : cycFwd y x ≠ 0 := fun h ↦
      hxy (Eq.symm (by rw [← finAddNat_cycFwd y x, h, finAddNat_zero]))
    omega
  have hyS : y ∉ S := fun hy ↦ by
    have h1 := hdist_eq y hy; rw [cycDist_self] at h1
    have hyx0 : cycDist n y x = 0 := by omega
    apply hxy
    have := cycFwd_add_symm hxy; unfold cycDist at hyx0
    have h1' : cycFwd y x ≠ 0 := fun h ↦
      hxy (Eq.symm (by rw [← finAddNat_cycFwd y x, h, finAddNat_zero]))
    have h2' : cycFwd x y ≠ 0 := fun h ↦ hxy (by rw [← finAddNat_cycFwd x y, h, finAddNat_zero])
    omega
  have hloc : ∀ z : Fin n, z ∉ S →
      ∃ u ∈ S, ∃ t < cycStep S hS2 u - 1, z = finAddNat u (t + 1) := by
    intro z hzS
    obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S (fun u ↦ cycFwd u z)
      (Finset.card_pos.mp (by omega))
    have hpos : 1 ≤ cycFwd u z := Nat.pos_of_ne_zero fun h0 ↦ hzS <| by
      rw [← finAddNat_cycFwd u z, h0, finAddNat_zero]; exact huS
    have hlt : cycFwd u z < cycStep S hS2 u := by
      by_contra hge; push Not at hge
      let w := finAddNat u (cycStep S hS2 u)
      have hmin_w := hmin w (finAddNat_cycStep_mem S hS2 u)
      have hmod := cycFwd_add_mod u w z
      rw [cycFwd_finAddNat u (cycStep_pos_lt S hS2 u).2] at hmod
      have hlt_uz := cycFwd_lt u z; have hlt_wz := cycFwd_lt w z
      have hpos_u := (cycStep_pos_lt S hS2 u).1
      have hlt' : cycStep S hS2 u + cycFwd w z < n := by
        by_contra hge'; push Not at hge'
        have hstp_lt := (cycStep_pos_lt S hS2 u).2
        rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      rw [Nat.mod_eq_of_lt hlt'] at hmod; omega
    refine ⟨u, huS, cycFwd u z - 1, by omega, ?_⟩
    rw [show cycFwd u z - 1 + 1 = cycFwd u z by omega, finAddNat_cycFwd]
  obtain ⟨u₁, hu₁, t₁, ht₁, hx_eq⟩ := hloc x hxS
  obtain ⟨u₂, hu₂, t₂, ht₂, hy_eq⟩ := hloc y hyS
  by_cases hu12 : u₁ = u₂
  · subst hu12
    have h1 := hdist_eq u₁ hu₁; have h2 := hdist_eq _ (finAddNat_cycStep_mem S hS2 u₁)
    have hstp := cycStep_pos_lt S hS2 u₁
    have hmax1 := hmax u₁ hu₁
    have hlt_stp := hstp.2
    have hdx1 : min (cycDist n u₁ x) (k + 1) = min (t₁ + 1) (k + 1) := by
      rw [hx_eq, cycDist_finAddNat u₁ (by omega)]; omega
    have hdy1 : min (cycDist n u₁ y) (k + 1) = min (t₂ + 1) (k + 1) := by
      rw [hy_eq, cycDist_finAddNat u₁ (by omega)]; omega
    have hdx2 : min (cycDist n (finAddNat u₁ (cycStep S hS2 u₁)) x) (k + 1) =
        min (cycStep S hS2 u₁ - 1 - t₁) (k + 1) := by
      rw [show finAddNat u₁ (cycStep S hS2 u₁) =
          finAddNat x (cycStep S hS2 u₁ - 1 - t₁) by rw [hx_eq, finAddNat_add]; congr 1; omega,
        cycDist_comm, cycDist_finAddNat x (by omega)]; omega
    have hdy2 : min (cycDist n (finAddNat u₁ (cycStep S hS2 u₁)) y) (k + 1) =
        min (cycStep S hS2 u₁ - 1 - t₂) (k + 1) := by
      rw [show finAddNat u₁ (cycStep S hS2 u₁) =
          finAddNat y (cycStep S hS2 u₁ - 1 - t₂) by rw [hy_eq, finAddNat_add]; congr 1; omega,
        cycDist_comm, cycDist_finAddNat y (by omega)]; omega
    rw [hdx1, hdy1] at h1; rw [hdx2, hdy2] at h2
    apply hxy
    rw [hx_eq, hy_eq, eq_of_min_eq_of_le_two_mul_add_one hmax1 ht₁ ht₂ h1 h2]
  · suffices hmain : ∀ (a₁ a₂ : Fin n) (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (ha12 : a₁ ≠ a₂)
        (s₁ s₂ : ℕ) (hs₁ : s₁ < cycStep S hS2 a₁ - 1)
        (hs₂ : s₂ < cycStep S hS2 a₂ - 1) (p q : Fin n),
        p = finAddNat a₁ (s₁ + 1) → q = finAddNat a₂ (s₂ + 1) →
        (∀ m ∈ S, min (cycDist n m p) (k + 1) = min (cycDist n m q) (k + 1)) →
        min (s₁ + 1) (cycStep S hS2 a₁ - 1 - s₁) ≤
          min (s₂ + 1) (cycStep S hS2 a₂ - 1 - s₂) → False by
      rcases le_total (min (t₁ + 1) (cycStep S hS2 u₁ - 1 - t₁))
          (min (t₂ + 1) (cycStep S hS2 u₂ - 1 - t₂)) with hle | hle
      · exact hmain u₁ u₂ hu₁ hu₂ hu12 t₁ t₂ ht₁ ht₂ x y hx_eq hy_eq hdist_eq hle
      · exact hmain u₂ u₁ hu₂ hu₁ (Ne.symm hu12) t₂ t₁ ht₂ ht₁ y x hy_eq hx_eq
          (fun m hm ↦ (hdist_eq m hm).symm) hle
    intro a₁ a₂ ha₁ ha₂ ha12 s₁ s₂ hs₁ hs₂ p q hp hq hdeq hmin_le
    obtain ⟨d, hd⟩ : ∃ d, d = min (s₁ + 1) (cycStep S hS2 a₁ - 1 - s₁) := ⟨_, rfl⟩
    have hf₁ : cycStep S hS2 a₁ - 1 ≤ 2 * k + 1 := hmax a₁ ha₁
    have hf₂ : cycStep S hS2 a₂ - 1 ≤ 2 * k + 1 := hmax a₂ ha₂
    rw [← hd] at hmin_le
    rcases eq_or_lt_of_le (show d ≤ k + 1 by omega) with hdk1 | hdk
    · exact ha12 (huniq a₁ ha₁ a₂ ha₂ (by omega) (by omega))
    · rcases show s₁ + 1 = d ∨ cycStep S hS2 a₁ - 1 - s₁ = d by omega with hs1d | hf1d
      · exact gap_cond_distinct_contra_left hn hk hS2 hmax hnb_prev ha₁ ha₂ ha12
          hs₁ hs₂ hp hq hdeq hd hmin_le hdk hs1d
      · exact gap_cond_distinct_contra_right hn hk hS2 hmax hnb ha₁ ha₂ ha12
          hs₁ hs₂ hp hq hdeq hd hdk hf1d

private lemma exists_cycleGraph_distKResolvingSet_of_gapSeq {n k : ℕ}
    (hn : 3 * k + 4 ≤ n) (hk : 1 ≤ k) (steps : List ℕ) (hsum : steps.sum = n)
    (hlen : 3 ≤ steps.length) (hpos : ∀ s ∈ steps, 1 ≤ s ∧ s - 1 ≤ 2 * k + 1)
    (huniq : ∀ i < steps.length, ∀ j < steps.length,
      steps[i]! - 1 = 2 * k + 1 → steps[j]! - 1 = 2 * k + 1 → i = j)
    (hnb : ∀ i < steps.length, k + 1 ≤ steps[i]! - 1 →
      steps[(i + 1) % steps.length]! - 1 ≤ k ∧
      steps[(i + steps.length - 1) % steps.length]! - 1 ≤ k)
    (hlong : ∃ i < steps.length, 2 * k ≤ steps[i]! - 1) :
    ∃ S : Finset (Fin n),
      (cycleGraph n).IsDistKResolvingSet k (S : Set (Fin n)) ∧
      S.card = steps.length ∧
      ∃ a : Fin n, ∃ g : ℕ, 2 * k ≤ g ∧ IsCycleGap n (S : Set (Fin n)) a g := by
  have htake_lt : ∀ i < steps.length, (steps.take i).sum < n := fun i hi ↦ by
    have hsplit : (steps.take i).sum + (steps.drop i).sum = steps.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hdrop : 1 ≤ (steps.drop i).sum := by
      obtain ⟨hd, tl, hdt⟩ := List.exists_cons_of_ne_nil
        (by simp [List.drop_eq_nil_iff]; omega : steps.drop i ≠ [])
      rw [hdt, List.sum_cons]
      have := (hpos hd (List.mem_of_mem_drop (hdt ▸ List.mem_cons_self))).1; omega
    omega
  have htake_mono : ∀ {i j : ℕ}, i ≤ j → (steps.take i).sum ≤ (steps.take j).sum := by
    intro i j hij
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · calc (steps.take i).sum ≤ (steps.take j).sum := ih (by omega)
          _ ≤ (steps.take (j + 1)).sum := by
            rw [List.take_add_one, List.sum_append]; omega
  have htake_strict : ∀ {i j : ℕ}, i < j → j ≤ steps.length →
      (steps.take i).sum < (steps.take j).sum := fun {i j} hij hj ↦ by
    have h1 := htake_mono (show i + 1 ≤ j by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.sum_append, List.sum_singleton] at h1
    have := (hpos steps[i] (List.getElem_mem (by omega))).1; omega
  let pt : Fin steps.length → Fin n := fun i ↦ ⟨(steps.take i.val).sum, htake_lt i.val i.isLt⟩
  have hpt_inj : Function.Injective pt := fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact absurd hv (Nat.ne_of_lt (htake_strict hlt j.isLt.le))
    · exact Fin.ext heq
    · exact absurd hv (Nat.ne_of_gt (htake_strict hgt i.isLt.le))
  let S : Finset (Fin n) := Finset.univ.image pt
  have hScard : S.card = steps.length := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  have hpt_step : ∀ i : Fin steps.length,
      finAddNat (pt i) steps[i.val]! =
        pt ⟨(i.val + 1) % steps.length, Nat.mod_lt _ (by omega)⟩ := by
    intro i; ext; simp only [pt, finAddNat]
    have hget : steps[i.val]! = steps[i.val] := by simp [i.isLt]
    have htake1 : (steps.take (i.val + 1)).sum = (steps.take i.val).sum + steps[i.val]! := by
      rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
        List.sum_append, List.sum_singleton, hget]
    by_cases hi1 : i.val + 1 < steps.length
    · rw [Nat.mod_eq_of_lt ((htake_lt (i.val + 1) hi1).trans_eq' htake1),
        Nat.mod_eq_of_lt hi1, htake1]
    · have heq : i.val + 1 = steps.length := by omega
      rw [heq, Nat.mod_self, List.take_zero, List.sum_nil, ← htake1, heq, List.take_length, hsum,
        Nat.mod_self]
  have hstep_pt : ∀ i : Fin steps.length, cycStep S (by omega) (pt i) = steps[i.val]! := by
    intro i
    have hget : steps[i.val]! = steps[i.val] := by simp [i.isLt]
    have hsi : 1 ≤ steps[i.val]! ∧ steps[i.val]! - 1 ≤ 2 * k + 1 := by
      rw [hget]; exact hpos steps[i.val] (List.getElem_mem i.isLt)
    refine le_antisymm ?_ ?_
    · have hmem : pt ⟨(i.val + 1) % steps.length, Nat.mod_lt _ (by omega)⟩ ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hne : pt ⟨(i.val + 1) % steps.length, Nat.mod_lt _ (by omega)⟩ ≠ pt i := fun h ↦ by
        have := congrArg Fin.val (hpt_inj h); simp only at this
        by_cases hi1 : i.val + 1 < steps.length
        · rw [Nat.mod_eq_of_lt hi1] at this; omega
        · rw [show i.val + 1 = steps.length by omega, Nat.mod_self] at this; omega
      have hle := cycStep_le_cycFwd S (by omega) hmem hne
      rwa [← hpt_step i, cycFwd_finAddNat (pt i) (by omega)] at hle
    · obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp (cycStep_mem_image S (by omega) (pt i))
      obtain ⟨hwu, hwS⟩ := Finset.mem_erase.mp hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwS
      have hji : j ≠ i := fun h ↦ hwu (congrArg pt h)
      rw [← hfw]; simp only [cycFwd_eq_ite, pt]
      split_ifs with hle
      · have hij : i.val < j.val := by
          by_contra hge; push Not at hge
          have := htake_strict (lt_of_le_of_ne hge (Fin.val_ne_of_ne hji)) i.isLt.le; omega
        have h1 := htake_mono (show i.val + 1 ≤ j.val by omega)
        rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some,
          List.sum_append, List.sum_singleton, ← hget] at h1; omega
      · have htot : (steps.take i.val).sum + steps[i.val]! ≤ n := by
          have h1 := htake_mono (show i.val + 1 ≤ steps.length by omega)
          rw [List.take_length, hsum, List.take_add_one, List.getElem?_eq_getElem i.isLt,
            Option.toList_some, List.sum_append, List.sum_singleton, ← hget] at h1
          exact h1
        omega
  obtain ⟨il, hil_lt, hil_long⟩ := hlong
  have hS2 : 2 ≤ S.card := by omega
  refine ⟨S, isDistKResolvingSet_cycleGraph_of_gap_cond hn hk hS2 ?_ ?_ ?_ ?_, hScard,
    finAddNat (pt ⟨il, hil_lt⟩) 1, steps[il]! - 1, hil_long, ?_⟩
  · intro u hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hget : steps[i.val]! = steps[i.val] := by simp [i.isLt]
    rw [hstep_pt i, hget]; exact (hpos steps[i.val] (List.getElem_mem i.isLt)).2
  · intro u₁ hu₁ u₂ hu₂ h1 h2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hu₂
    rw [hstep_pt i₁] at h1; rw [hstep_pt i₂] at h2
    congr 1; exact Fin.ext (huniq i₁.val i₁.isLt i₂.val i₂.isLt h1 h2)
  · intro u hu hge; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    rw [hstep_pt i] at hge ⊢; rw [hpt_step i, hstep_pt]; exact (hnb i.val i.isLt hge).1
  · intro u w hu hw hwu hge
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    rw [hstep_pt i] at hwu ⊢; rw [hstep_pt j] at hge
    have hj_eq : j = ⟨(i.val + 1) % steps.length, Nat.mod_lt _ (by omega)⟩ :=
      hpt_inj (hwu.symm.trans (hpt_step i))
    rw [hj_eq] at hge
    have hi_eq : i.val = (((i.val + 1) % steps.length) + steps.length - 1) % steps.length := by
      by_cases hi1 : i.val + 1 < steps.length
      · rw [Nat.mod_eq_of_lt hi1,
          show i.val + 1 + steps.length - 1 = i.val + steps.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · rw [show i.val + 1 = steps.length by omega, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega)]; omega
    rw [hi_eq]; exact (hnb _ (Nat.mod_lt _ (by omega)) hge).2
  · have hg := isCycleGap_cycStep hS2
      (Finset.mem_image_of_mem pt (Finset.mem_univ ⟨il, hil_lt⟩))
    rwa [hstep_pt ⟨il, hil_lt⟩] at hg

private lemma mod_neighbors_step {m iv : ℕ} (hm : 3 ≤ m) (hiv : iv < m) :
    (iv + 1) % m = (if iv + 1 = m then 0 else iv + 1) ∧
    (iv + m - 1) % m = (if iv = 0 then m - 1 else iv - 1) := by
  refine ⟨?_, ?_⟩
  · split_ifs with h1
    · rw [h1, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show iv + m - 1 = (iv - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma exists_cycleGraph_distKResolvingSet_with_long_gap {n k : ℕ}
    (hn : 3 * k + 4 ≤ n) (hk : 1 ≤ k) :
    ∃ S : Finset (Fin n),
      (cycleGraph n).IsDistKResolvingSet k (S : Set (Fin n)) ∧
      S.card = (if k + 3 ≤ n % (3 * k + 2) ∧ n % (3 * k + 2) ≤ (3 * k + 6) / 2 - 1 then
        (2 * n + 4 * k - 1) / (3 * k + 2) else (2 * n + 3 * k - 1) / (3 * k + 2)) ∧
      ∃ a : Fin n, ∃ g : ℕ, 2 * k ≤ g ∧ IsCycleGap n (S : Set (Fin n)) a g := by
  let q := 3 * k + 2; let x := n / q; let j := n % q
  have hqxj : q * x + j = n := Nat.div_add_mod n q
  have hj_lt : j < q := Nat.mod_lt n (by dsimp [q]; omega)
  have hx1 : 1 ≤ x := Nat.div_pos (by dsimp [q]; omega) (by dsimp [q]; omega)
  have hq_def : q = 3 * k + 2 := rfl
  have hj_def : n % (3 * k + 2) = j := rfl
  clear_value x j q
  have hqx_ge : 3 * k + 2 ≤ q * x := by rw [hq_def]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [hj_def]
  have hpair_sum : ∀ m : ℕ, (∑ i : Fin (2 * m), if i.val % 2 = 0 then 2 * k + 1 else k + 1) =
      q * m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hcast : ∀ a b (h : a = b) (g : Fin a → ℕ),
          (∑ i : Fin a, g i) = ∑ i : Fin b, g ⟨i.val, by omega⟩ := fun a b h g ↦ by subst h; rfl
      rw [hcast _ (2 * m + 1 + 1) (by omega), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last,
        show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      rw [ih, hq_def]; ring
  have hsplit2 : ∀ g : Fin (2 * x) → ℕ,
      (∑ i : Fin (2 * x), g i) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ +
        ∑ i : Fin (2 * (x - 1)), g ⟨i.val + 2, by omega⟩ := fun g ↦ by
    have hx_eq : 2 * x = (2 * (x - 1) + 1) + 1 := by omega
    have hcast : ∀ m (hm : 2 * x = m), (∑ i : Fin (2 * x), g i) =
        ∑ i : Fin m, g ⟨i.val, by omega⟩ := fun m hm ↦ by subst hm; rfl
    rw [hcast _ hx_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [Nat.add_assoc]
  have hofFn_get : ∀ {m : ℕ} (f : Fin m → ℕ) (i : ℕ) (hi : i < (List.ofFn f).length),
      (List.ofFn f)[i]! = f ⟨i, by simpa using hi⟩ := fun f i hi ↦ by
    simp only [List.length_ofFn] at hi; simp [hi]
  have hmk : ∀ {m : ℕ} (hm : 3 ≤ m) (f : Fin m → ℕ),
      (∑ i : Fin m, f i = n) →
      (∀ i : Fin m, 1 ≤ f i ∧ f i - 1 ≤ 2 * k + 1) →
      (∀ i r : Fin m, f i - 1 = 2 * k + 1 → f r - 1 = 2 * k + 1 → i = r) →
      (∀ i : Fin m, k + 1 ≤ f i - 1 →
        f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - 1 ≤ k ∧
        f ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ - 1 ≤ k) →
      (∃ i : Fin m, 2 * k ≤ f i - 1) →
      ∃ S : Finset (Fin n),
        (cycleGraph n).IsDistKResolvingSet k (S : Set (Fin n)) ∧
        S.card = m ∧ ∃ a : Fin n, ∃ g : ℕ, 2 * k ≤ g ∧ IsCycleGap n (S : Set (Fin n)) a g := by
    intro m hm f hsum hfpos hfuniq hfnb ⟨i₀, hi₀⟩
    let steps := List.ofFn f; have hlen : steps.length = m := List.length_ofFn
    obtain ⟨S, hres, hScard, a, g, hglong, hgap⟩ := exists_cycleGraph_distKResolvingSet_of_gapSeq
      hn hk steps (List.sum_ofFn.trans hsum) (by omega)
      (fun s hs ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        rw [List.getElem_ofFn hi]; exact hfpos _)
      (fun i hi r hr h1 h2 ↦ by
        rw [hofFn_get f i hi] at h1; rw [hofFn_get f r hr] at h2
        exact congrArg Fin.val (hfuniq _ _ h1 h2))
      (fun i hi hge ↦ by
        dsimp only [steps] at hge ⊢
        have hlen' : 0 < (List.ofFn f).length := by simp; omega
        rw [hofFn_get f i hi] at hge
        rw [hofFn_get f ((i + 1) % (List.ofFn f).length) (Nat.mod_lt _ hlen'),
          hofFn_get f ((i + (List.ofFn f).length - 1) % (List.ofFn f).length)
            (Nat.mod_lt _ hlen')]
        simp only [List.length_ofFn] at hge ⊢
        exact hfnb ⟨i, by simpa [steps] using hi⟩ hge)
      ⟨i₀.val, by rw [hlen]; exact i₀.isLt,
        by rw [hofFn_get f i₀.val (by rw [hlen]; exact i₀.isLt)]; exact hi₀⟩
    exact ⟨S, hres, hScard.trans hlen, a, g, hglong, hgap⟩
  by_cases hj1 : j ≤ 1
  · rw [ite_eq_right (by omega)]
    have hx2 : 2 ≤ x := by
      by_contra hlt; push Not at hlt
      have hx1' : x = 1 := by omega
      rw [hx1', mul_one, hq_def] at hqxj; omega
    let f : Fin (2 * x) → ℕ := fun i ↦
      if i.val = 0 then 2 * k + 2 else if i.val = 1 then k + j
      else if i.val % 2 = 0 then 2 * k + 1 else k + 1
    obtain ⟨S, hres, hScard, a, g, hg_long, hgap⟩ := hmk (by omega) f
      (by
        have hdiff : ∑ i : Fin (2 * x), f i + (2 * k + 1 + (k + 1)) =
            (∑ i : Fin (2 * x), if i.val % 2 = 0 then 2 * k + 1 else k + 1) +
              (2 * k + 2 + (k + j)) := by
          rw [hsplit2 f, hsplit2 (fun i ↦ if i.val % 2 = 0 then 2 * k + 1 else k + 1)]
          dsimp [f]; simp [show ∀ r : ℕ, (r + 2) % 2 = r % 2 from fun r ↦ by omega]; omega
        rw [hpair_sum x] at hdiff; omega)
      (fun ⟨iv, hiv⟩ ↦ by dsimp [f]; split_ifs <;> omega)
      (fun ⟨iv, hiv⟩ ⟨rv, hrv⟩ h1 h2 ↦ by
        simp only [Fin.mk.injEq]; dsimp [f] at h1 h2; split_ifs at h1 h2 <;> omega)
      (fun ⟨iv, hiv⟩ hge ↦ by
        dsimp only; dsimp [f] at hge
        have hi0 : iv % 2 = 0 := by split_ifs at hge <;> omega
        have hf_odd : ∀ (r : ℕ) (hr : r < 2 * x), r % 2 = 1 → f ⟨r, hr⟩ - 1 ≤ k :=
          fun r hr hodd ↦ by dsimp [f]; split_ifs <;> omega
        obtain ⟨h1, h2⟩ := mod_neighbors_step (by omega : 3 ≤ 2 * x) hiv
        split_ifs at h1 h2
        · exact ⟨hf_odd _ _ (by omega), hf_odd _ _ (by omega)⟩
        · exact ⟨hf_odd _ _ (by omega), hf_odd _ _ (by omega)⟩
        · exact ⟨hf_odd _ _ (by omega), hf_odd _ _ (by omega)⟩
        · exact ⟨hf_odd _ _ (by omega), hf_odd _ _ (by omega)⟩)
      ⟨⟨0, by omega⟩, by dsimp [f]; simp⟩
    refine ⟨S, hres, ?_, a, g, hg_long, hgap⟩
    rw [hScard]; refine le_antisymm ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by omega), ← hqxj,
        show (2 * x) * (3 * k + 2) = 2 * (q * x) by rw [hq_def]; ring]; omega
    · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      rw [← hqxj, show (2 * x + 1) * (3 * k + 2) = 2 * (q * x) + 3 * k + 2 by rw [hq_def]; ring]
      omega
  · by_cases hj2 : j ≤ k + 2
    · let f : Fin (2 * x + 1) → ℕ := fun i ↦
        if i.val = 0 then 2 * k + 2 else if i.val = 2 * x then j - 1
        else if i.val % 2 = 0 then 2 * k + 1 else k + 1
      obtain ⟨S, hres, hScard, a, g, hg_long, hgap⟩ := hmk (by omega) f
        (by
          rw [Fin.sum_univ_castSucc]
          have hlast : f (Fin.last (2 * x)) = j - 1 := by
            dsimp [f]; simp [show 2 * x ≠ 0 by omega]
          have htail : (∑ i : Fin (2 * (x - 1)), f ⟨i.val + 2, by omega⟩) =
              ∑ i : Fin (2 * (x - 1)), if (i.val + 2) % 2 = 0 then 2 * k + 1 else k + 1 :=
            Finset.sum_congr rfl fun ⟨iv, hiv⟩ _ ↦ by
              dsimp [f]; simp [show iv + 2 ≠ 2 * x by omega]
          have hinit : (∑ i : Fin (2 * x), f i.castSucc) + (2 * k + 1 + (k + 1)) =
              (∑ i : Fin (2 * x), if i.val % 2 = 0 then 2 * k + 1 else k + 1) +
                (2 * k + 2 + (k + 1)) := by
            have h1 : (∑ i : Fin (2 * x), f i.castSucc) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
                ∑ i : Fin (2 * (x - 1)), f ⟨i.val + 2, by omega⟩ :=
              hsplit2 (fun i ↦ f i.castSucc)
            rw [h1, hsplit2 (fun i ↦ if i.val % 2 = 0 then 2 * k + 1 else k + 1), htail]
            dsimp [f]; simp [show 1 ≠ 2 * x by omega]; omega
          rw [hlast]; rw [hpair_sum x] at hinit; omega)
        (fun ⟨iv, hiv⟩ ↦ by dsimp [f]; split_ifs <;> omega)
        (fun ⟨iv, hiv⟩ ⟨rv, hrv⟩ h1 h2 ↦ by
          simp only [Fin.mk.injEq]; dsimp [f] at h1 h2; split_ifs at h1 h2 <;> omega)
        (fun ⟨iv, hiv⟩ hge ↦ by
          dsimp only; dsimp [f] at hge
          have hi_lt : iv < 2 * x ∧ iv % 2 = 0 := by split_ifs at hge <;> omega
          have hf_small : ∀ (r : ℕ) (hr : r < 2 * x + 1),
              r % 2 = 1 ∨ r = 2 * x → f ⟨r, hr⟩ - 1 ≤ k :=
            fun r hr hcond ↦ by dsimp [f]; split_ifs <;> omega
          obtain ⟨h1, h2⟩ := mod_neighbors_step (by omega : 3 ≤ 2 * x + 1) hiv
          split_ifs at h1 h2 <;> exact ⟨hf_small _ _ (by omega), hf_small _ _ (by omega)⟩)
        ⟨⟨0, by omega⟩, by dsimp [f]; simp⟩
      refine ⟨S, hres, ?_, a, g, hg_long, hgap⟩
      rw [hScard, ite_eq_right (by omega)]; refine le_antisymm ?_ ?_
      · rw [Nat.le_div_iff_mul_le (by omega), ← hqxj,
          show (2 * x + 1) * (3 * k + 2) = 2 * (q * x) + 3 * k + 2 by rw [hq_def]; ring]; omega
      · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
        rw [← hqxj, show (2 * x + 2) * (3 * k + 2) = 2 * (q * x) + 6 * k + 4 by rw [hq_def]; ring]
        omega
    · let r₁ := min (j - 1) (2 * k + 2); let r₂ := j - r₁
      let f : Fin (2 * x + 2) → ℕ := fun i ↦
        if i.val < 2 * x then (if i.val % 2 = 0 then 2 * k + 1 else k + 1)
        else if i.val = 2 * x then r₁ else r₂
      obtain ⟨S, hres, hScard, a, g, hg_long, hgap⟩ := hmk (by omega) f
        (by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have h1 : f (Fin.last (2 * x + 1)) = r₂ := by dsimp [f]; simp
          have h2 : f (Fin.last (2 * x)).castSucc = r₁ := by dsimp [f]; simp
          have h0 : (∑ i : Fin (2 * x), f i.castSucc.castSucc) = q * x := by
            have hcongr : (∑ i : Fin (2 * x), f i.castSucc.castSucc) =
                ∑ i : Fin (2 * x), if i.val % 2 = 0 then 2 * k + 1 else k + 1 :=
              Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; simp [i.isLt]
            rw [hcongr, hpair_sum x]
          rw [h0, h1, h2]; dsimp [r₁, r₂]; omega)
        (fun ⟨iv, hiv⟩ ↦ by dsimp [f, r₁, r₂]; split_ifs <;> omega)
        (fun ⟨iv, hiv⟩ ⟨rv, hrv⟩ h1 h2 ↦ by
          simp only [Fin.mk.injEq]; dsimp [f, r₁, r₂] at h1 h2; split_ifs at h1 h2 <;> omega)
        (fun ⟨iv, hiv⟩ hge ↦ by
          have hr1 : 1 ≤ r₁ ∧ r₁ ≤ 2 * k + 2 := by dsimp [r₁]; omega
          have hr2 : 1 ≤ r₂ ∧ r₂ ≤ k := by dsimp [r₁, r₂]; omega
          dsimp only; dsimp [f] at hge
          have hi_case : (iv < 2 * x ∧ iv % 2 = 0) ∨ iv = 2 * x := by split_ifs at hge <;> omega
          have hf_small : ∀ (r : ℕ) (hr : r < 2 * x + 2),
              (r < 2 * x ∧ r % 2 = 1) ∨ r = 2 * x + 1 → f ⟨r, hr⟩ - 1 ≤ k :=
            fun r hr hcond ↦ by dsimp [f]; split_ifs <;> omega
          obtain ⟨h1, h2⟩ := mod_neighbors_step (by omega : 3 ≤ 2 * x + 2) hiv
          split_ifs at h1 h2 <;> exact ⟨hf_small _ _ (by omega), hf_small _ _ (by omega)⟩)
        ⟨⟨0, by omega⟩, by dsimp [f]; simp [show 0 < x by omega]⟩
      refine ⟨S, hres, ?_, a, g, hg_long, hgap⟩
      rw [hScard]; split_ifs with hmid
      · have hdiv2 : 2 * ((3 * k + 6) / 2) ≤ 3 * k + 6 := Nat.mul_div_le _ 2
        refine le_antisymm ?_ ?_
        · rw [Nat.le_div_iff_mul_le (by omega), ← hqxj,
            show (2 * x + 2) * (3 * k + 2) = 2 * (q * x) + 6 * k + 4 by rw [hq_def]; ring]; omega
        · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
          rw [← hqxj, show (2 * x + 3) * (3 * k + 2) = 2 * (q * x) + 9 * k + 6 by rw [hq_def]; ring]
          omega
      · refine le_antisymm ?_ ?_
        · rw [Nat.le_div_iff_mul_le (by omega), ← hqxj,
            show (2 * x + 2) * (3 * k + 2) = 2 * (q * x) + 6 * k + 4 by rw [hq_def]; ring]; omega
        · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
          rw [← hqxj, show (2 * x + 3) * (3 * k + 2) = 2 * (q * x) + 9 * k + 6 by rw [hq_def]; ring]
          omega

lemma distKDim_lower_bound_of_gap_sum {n k m : ℕ} (hn : 3 * k + 4 ≤ n) (hk : 1 ≤ k)
    (heven : ∀ l : ℕ, m = 2 * l → n ≤ (3 * k + 2) * l + 1)
    (hodd : ∀ l : ℕ, m = 2 * l + 1 → 2 * n + k - 2 ≤ (3 * k + 2) * (2 * l + 1)) :
    (if k + 3 ≤ n % (3 * k + 2) ∧ n % (3 * k + 2) ≤ (3 * k + 6) / 2 - 1 then
      (2 * n + 4 * k - 1) / (3 * k + 2) else (2 * n + 3 * k - 1) / (3 * k + 2)) ≤ m := by
  have hdiv2 : 2 * ((3 * k + 6) / 2) ≤ 3 * k + 6 := Nat.mul_div_le _ 2
  rcases Nat.even_or_odd m with ⟨l, hl⟩ | ⟨l, hl⟩
  · have hl2 : m = 2 * l := by omega
    have hbound := heven l hl2
    split_ifs with hres_mid
    · let q := 3 * k + 2; let x := n / q; let j := n % q
      have hqxj : q * x + j = n := Nat.div_add_mod n q
      have hx1 : 1 ≤ x := Nat.div_pos (by dsimp [q]; omega) (by dsimp [q]; omega)
      dsimp [q, j] at hqxj hres_mid hx1; clear_value x j q
      have hxl : x + 1 ≤ l := by
        by_contra hlt; push Not at hlt
        have hql : (3 * k + 2) * l ≤ (3 * k + 2) * x := Nat.mul_le_mul_left _ (by omega)
        omega
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      rw [hl2, show (2 * l + 1) * (3 * k + 2) = 2 * ((3 * k + 2) * l) + 3 * k + 2 by ring]
      have h1 : (3 * k + 2) * (x + 1) ≤ (3 * k + 2) * l := Nat.mul_le_mul_left _ hxl
      have h2 : (3 * k + 2) * (x + 1) = (3 * k + 2) * x + 3 * k + 2 := by ring
      rw [h2] at h1; omega
    · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      rw [hl2, show (2 * l + 1) * (3 * k + 2) = 2 * ((3 * k + 2) * l) + 3 * k + 2 by ring]
      omega
  · have hbound := hodd l hl
    split_ifs with hres_mid
    · let q := 3 * k + 2; let x := n / q; let j := n % q
      have hqxj : q * x + j = n := Nat.div_add_mod n q
      dsimp [q, j] at hqxj hres_mid; clear_value x j q
      have h1 : (3 * k + 2) * (2 * x + 1) < 2 * n + k - 2 := by
        rw [show (3 * k + 2) * (2 * x + 1) = 2 * ((3 * k + 2) * x) + 3 * k + 2 by ring]; omega
      have hxl : x + 1 ≤ l := by
        by_contra hlt; push Not at hlt
        have hql : (3 * k + 2) * (2 * l + 1) ≤ (3 * k + 2) * (2 * x + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      have hml : (2 * x + 3) * (3 * k + 2) ≤ m.succ * (3 * k + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (2 * x + 3) * (3 * k + 2) = 2 * ((3 * k + 2) * x) + 9 * k + 6 := by ring
      rw [h3] at hml; omega
    · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
      rw [hl, show (2 * l + 1 + 1) * (3 * k + 2) = (3 * k + 2) * (2 * l + 1) + 3 * k + 2 by ring]
      omega

/-- **Theorem 5.12**: Exact distance-`k` dimension (`1 ≤ k`) of
`cycleGraph n` for `3 ≤ n`. -/
theorem kdim_cycle {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (cycleGraph n).distKDim k =
      if n ≤ 3 * k + 3 then 2
      else if k + 3 ≤ n % (3 * k + 2) ∧ n % (3 * k + 2) ≤ (3 * k + 6) / 2 - 1 then
        (2 * n + 4 * k - 1) / (3 * k + 2)
      else (2 * n + 3 * k - 1) / (3 * k + 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn := cycleGraph_connected (by omega : 1 ≤ n)
  by_cases hn3 : n ≤ 3 * k + 3
  · rw [ite_eq_left hn3]
    refine le_antisymm ?_ ?_
    · let α := min (2 * k + 2) (n - 1)
      let u₀ : Fin n := ⟨0, by omega⟩; let uα : Fin n := ⟨α, by omega⟩
      have hres :
          (cycleGraph n).IsDistKResolvingSet k (({u₀, uα} : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_pair, hconn.isDistKResolvingSet_iff_dist]
        intro x y hxy; by_contra hall; push Not at hall
        have hd0 : min (cycDist n u₀ x) (k + 1) = min (cycDist n u₀ y) (k + 1) := by
          have := hall u₀ (by simp); rwa [cycleGraph_dist_eq hn, cycleGraph_dist_eq hn] at this
        have hdα : min (cycDist n uα x) (k + 1) = min (cycDist n uα y) (k + 1) := by
          have := hall uα (by simp); rwa [cycleGraph_dist_eq hn, cycleGraph_dist_eq hn] at this
        have hx := x.isLt; have hy := y.isLt
        have h0_eq : ∀ z : Fin n, cycDist n u₀ z = min z.val (n - z.val) := fun z ↦ by
          have hz := z.isLt; simp only [cycDist, cycFwd_eq_ite, u₀]
          by_cases hz0 : z.val = 0
          · simp [hz0]
          · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
        have hα_eq : ∀ z : Fin n, cycDist n uα z =
            min (if α ≤ z.val then z.val - α else z.val + n - α)
                (if z.val ≤ α then α - z.val else α + n - z.val) := fun z ↦ by
          simp only [cycDist, cycFwd_eq_ite, uα]
        rw [h0_eq x, h0_eq y] at hd0; rw [hα_eq x, hα_eq y] at hdα
        apply hxy; ext; dsimp [α] at hdα
        have hα_le : α ≤ n - 1 := Nat.min_le_right _ _
        split_ifs at hdα <;> omega
      exact (distKDim_le_of_isDistKResolvingSet (S := {u₀, uα}) hres).trans Finset.card_le_two
    · obtain ⟨S, hScard, hS⟩ := (cycleGraph n).exists_finset_card_eq_distKDim k
      rw [← hScard]; exact two_le_card_of_isDistKResolvingSet_cycleGraph hn hk hS
  · rw [ite_eq_right hn3]; push Not at hn3
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hres, hScard, _⟩ := exists_cycleGraph_distKResolvingSet_with_long_gap hn3 hk
      exact (distKDim_le_of_isDistKResolvingSet hres).trans_eq hScard
    · obtain ⟨S, hScard, hS⟩ := (cycleGraph n).exists_finset_card_eq_distKDim k
      rw [← hScard]
      have hS2 := two_le_card_of_isDistKResolvingSet_cycleGraph (by omega) hk hS
      have hlem := lem_cycle hk (by omega) hS hS2
      have hS3 : 3 ≤ S.card := by
        by_contra hlt; push Not at hlt
        obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
        have hgu : IsCycleGap n (S : Set (Fin n)) (finAddNat u 1) (cycFwd u v - 1) := by
          have hg := isCycleGap_cycStep hS2 (by simp [hSuv] : u ∈ S)
          have hst : cycStep S hS2 u = cycFwd u v := by
            subst hSuv; exact cycStep_pair_left huv hS2
          rwa [hst] at hg
        have hgv : IsCycleGap n (S : Set (Fin n)) (finAddNat v 1) (cycFwd v u - 1) := by
          have hg := isCycleGap_cycStep hS2 (by simp [hSuv] : v ∈ S)
          have hst : cycStep S hS2 v = cycFwd v u := by
            subst hSuv; exact cycStep_pair_right huv hS2
          rwa [hst] at hg
        have hsum := cycFwd_add_symm huv
        have h1 := hlem.1 hgu; have h2 := hlem.1 hgv
        have hnb : finAddNat v 1 =
            ⟨((finAddNat u 1).val + (cycFwd u v - 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
          have hpos_uv : 1 ≤ cycFwd u v := Nat.pos_of_ne_zero fun h0 ↦
            huv (by rw [← finAddNat_cycFwd u v, h0, finAddNat_zero])
          change finAddNat v 1 = finAddNat (finAddNat u 1) (cycFwd u v - 1 + 1)
          rw [finAddNat_add, show 1 + (cycFwd u v - 1 + 1) = cycFwd u v + 1 by omega,
            ← finAddNat_add, finAddNat_cycFwd]
        have h3 := hlem.2.2 hgu hgv (Or.inl hnb) (by omega)
        omega
      let g : Fin n → ℕ := fun u ↦ cycStep S hS2 u - 1
      have hsum_g : ∑ u ∈ S, g u + S.card = n := by
        have hsum := cycStep_sum_eq S hS2
        have hpos : ∀ u ∈ S, 1 ≤ cycStep S hS2 u := fun u _ ↦ (cycStep_pos_lt S hS2 u).1
        calc ∑ u ∈ S, g u + S.card = ∑ u ∈ S, (g u + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ u ∈ S, cycStep S hS2 u :=
              Finset.sum_congr rfl fun u hu ↦ by dsimp [g]; have := hpos u hu; omega
          _ = n := hsum
      let L := S.filter fun u ↦ k + 1 ≤ g u
      let nxt : Fin n → Fin n := fun u ↦ finAddNat u (cycStep S hS2 u)
      have hL_img : L.image nxt ⊆ S \ L := by
        intro w hw; obtain ⟨u, huL, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨huS, hgu⟩ := Finset.mem_filter.mp huL
        have hwS : nxt u ∈ S := finAddNat_cycStep_mem S hS2 u
        rw [Finset.mem_sdiff, Finset.mem_filter, not_and_or, not_le]
        refine ⟨hwS, Or.inr ?_⟩
        have hnb : finAddNat (nxt u) 1 =
            ⟨((finAddNat u 1).val + (cycStep S hS2 u - 1) + 1) % n,
              Nat.mod_lt _ (by omega)⟩ := by
          have := (cycStep_pos_lt S hS2 u).1
          change finAddNat (finAddNat u (cycStep S hS2 u)) 1 =
            finAddNat (finAddNat u 1) (cycStep S hS2 u - 1 + 1)
          rw [finAddNat_add, finAddNat_add]; congr 1; omega
        have hle := hlem.2.2 (isCycleGap_cycStep hS2 huS) (isCycleGap_cycStep hS2 hwS)
          (Or.inl hnb) hgu
        dsimp [g]; omega
      have hL2 : 2 * L.card ≤ S.card := by
        have hinj : Set.InjOn nxt (L : Set (Fin n)) :=
          (cycNext_injOn S hS3).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hle := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hL_img)
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hle
        change 2 * L.card ≤ S.card
        dsimp only [L] at hle ⊢; omega
      have hL_sum : ∑ u ∈ L, g u ≤ 2 * k * L.card + 1 := by
        by_cases hex : ∃ u ∈ L, g u = 2 * k + 1
        · obtain ⟨u₀, hu₀L, hgu₀⟩ := hex
          have hsum_rest : ∑ u ∈ L \ {u₀}, g u ≤ ∑ _u ∈ L \ {u₀}, (2 * k) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            obtain ⟨huL, hu_ne⟩ := Finset.mem_sdiff.mp hu
            have huS := (Finset.mem_filter.mp huL).1
            have hle := hlem.1 (isCycleGap_cycStep hS2 huS)
            have hne : g u ≠ 2 * k + 1 := fun heq ↦ hu_ne <| Finset.mem_singleton.mpr <| by
              have hu₀S := (Finset.mem_filter.mp hu₀L).1
              have hg1 := isCycleGap_cycStep hS2 huS; have hg2 := isCycleGap_cycStep hS2 hu₀S
              dsimp [g] at heq hgu₀; rw [heq] at hg1; rw [hgu₀] at hg2
              have := congrArg (fun z ↦ finAddNat z (n - 1)) (hlem.2.1 hg1 hg2)
              rw [finAddNat_add, finAddNat_add] at this
              have hmod : ∀ z : Fin n, finAddNat z (1 + (n - 1)) = z := fun z ↦ by
                ext; simp only [finAddNat]; rw [show z.val + (1 + (n - 1)) = z.val + n by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
              rwa [hmod, hmod] at this
            dsimp [g] at hle hne ⊢; omega
          rw [← Finset.add_sum_erase L g hu₀L, Finset.erase_eq]
          simp only [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset
            (Finset.singleton_subset_iff.mpr hu₀L), Finset.card_singleton] at hsum_rest
          rw [Nat.mul_comm] at hsum_rest
          have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr ⟨u₀, hu₀L⟩
          have hmul : 2 * k * (L.card - 1) + 2 * k = 2 * k * L.card := by
            calc 2 * k * (L.card - 1) + 2 * k = 2 * k * ((L.card - 1) + 1) := by ring
              _ = 2 * k * L.card := by congr 1; omega
          omega
        · push Not at hex
          calc ∑ u ∈ L, g u ≤ ∑ _u ∈ L, (2 * k) := Finset.sum_le_sum fun u hu ↦ by
                have hle := hlem.1 (isCycleGap_cycStep hS2 (Finset.mem_filter.mp hu).1)
                have hne := hex u hu; dsimp [g] at hle hne ⊢; omega
            _ = 2 * k * L.card := by simp [Nat.mul_comm]
            _ ≤ 2 * k * L.card + 1 := by omega
      have hR_sum : ∑ u ∈ S \ L, g u ≤ k * (S.card - L.card) := by
        calc ∑ u ∈ S \ L, g u ≤ ∑ _u ∈ S \ L, k := Finset.sum_le_sum fun u hu ↦ by
              simp only [L, Finset.mem_sdiff, Finset.mem_filter, not_and_or, not_le] at hu
              rcases hu with ⟨huS, huS' | hlt⟩
              · exact absurd huS huS'
              · dsimp [g] at hlt ⊢; omega
          _ = k * (S.card - L.card) := by
              rw [Finset.sum_const, smul_eq_mul,
                Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Nat.mul_comm]
      have htot_g : ∑ u ∈ S, g u = ∑ u ∈ L, g u + ∑ u ∈ S \ L, g u := by
        rw [← Finset.sum_sdiff (Finset.filter_subset (fun u ↦ k + 1 ≤ g u) S), add_comm]
      refine distKDim_lower_bound_of_gap_sum hn3 hk (fun l hl ↦ ?_) (fun l hl ↦ ?_)
      · have hLl : L.card ≤ l := by omega
        have hkl : k * L.card ≤ k * l := Nat.mul_le_mul_left k hLl
        have hkl' : k * (S.card - L.card) ≤ k * (2 * l - L.card) := by rw [hl]
        have hsum_k : k * L.card + k * (2 * l - L.card) = 2 * (k * l) := by
          rw [← Nat.mul_add, show L.card + (2 * l - L.card) = 2 * l by omega]; ring
        have h2kl : 2 * k * L.card = 2 * (k * L.card) := by ring
        rw [show (3 * k + 2) * l = 3 * (k * l) + 2 * l by ring]; omega
      · have hLl : L.card ≤ l := by omega
        have hkl : k * L.card ≤ k * l := Nat.mul_le_mul_left k hLl
        have hkl' : k * (S.card - L.card) ≤ k * (2 * l + 1 - L.card) := by rw [hl]
        have hsum_k : k * L.card + k * (2 * l + 1 - L.card) = 2 * (k * l) + k := by
          rw [← Nat.mul_add, show L.card + (2 * l + 1 - L.card) = 2 * l + 1 by omega]; ring
        have h2kl : 2 * k * L.card = 2 * (k * L.card) := by ring
        have hsum_bound : ∑ u ∈ S, g u ≤ 3 * (k * l) + k + 1 := by omega
        rw [show (3 * k + 2) * (2 * l + 1) = 6 * (k * l) + 3 * k + 4 * l + 2 by ring]; omega

/-- **Proposition 5.10**: For `4 ≤ n`,
`(cycleGraph n).distKDim 1 = (2 * n + 2) / 5`. -/
theorem adim_c {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).distKDim 1 = (2 * n + 2) / 5 := by
  rw [kdim_cycle (by omega) le_rfl]; split_ifs <;> omega

end Cycles

end Papers.arxiv_2106_08303
