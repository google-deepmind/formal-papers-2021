module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, "Metric dimension on
sparse graphs and its applications to zero forcing sets", arXiv:2111.07845,
https://arxiv.org/abs/2111.07845. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension

/-!
# Elementary Metric Dimension Results on Twins, Shortest Walks, Cycles, and Cut Vertices

Formalizes the elementary metric dimension lemmas on twin vertices, shortest walks, isometric
cycles, and vertex-deleted connected components from Section 2.3 of Bousquet, Deschamps, Parreau,
and Pelayo, *Metric dimension on sparse graphs and its applications to zero forcing sets*
(`arXiv:2111.07845v2`, `main.tex`).

## Main declarations

* `Papers.arxiv_2111_07845.AreTwins`,
  `Papers.arxiv_2111_07845.AreTwins.mem_left_or_right_of_isMetricGenerator`: twin vertices and
  resolving-set membership.
* `Papers.arxiv_2111_07845.ne_dist_or_ne_dist_of_length_eq_dist`,
  `Papers.arxiv_2111_07845.ne_edist_or_ne_edist_of_length_eq_edist`: distinct vertices on a
  shortest walk cannot both be equidistant to its endpoints.
* `Papers.arxiv_2111_07845.cycDist`,
  `Papers.arxiv_2111_07845.resolves_range_of_cycle_dist`,
  `Papers.arxiv_2111_07845.resolves_range_of_cycle_dist_finset`,
  `Papers.arxiv_2111_07845.resolves_range_of_odd_cycle_dist`: cyclic index distance and
  resolving criteria on isometric cycles.
* `Papers.arxiv_2111_07845.connectedComponent_induce_compl_eq_of_disjoint`: at most one
  connected component of `G \ {u}` is disjoint from a resolving set.

## Source correspondence

* `main.tex`: `` (`AreTwins`,
  `AreTwins.mem_left_or_right_of_isMetricGenerator`), ``
  (`ne_dist_or_ne_dist_of_length_eq_dist`, `ne_edist_or_ne_edist_of_length_eq_edist`),
  `` (`resolves_range_of_cycle_dist`, `resolves_range_of_cycle_dist_finset`),
  `` isometric-cycle step (`resolves_range_of_odd_cycle_dist`), and
  `` (`connectedComponent_induce_compl_eq_of_disjoint`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Twins and Resolving Sets -/

section Twins

variable {V : Type*} {G : SimpleGraph V}

/-- Two distinct vertices `u` and `v` are *twins* in `G` if they share the same open neighborhood
outside `{u, v}` (covering both true twins and false twins). -/
def AreTwins (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u}

/-- Definitional expansion of `AreTwins`. -/
theorem areTwins_def (G : SimpleGraph V) (u v : V) :
    AreTwins G u v ↔ u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u} := by
  rfl

@[simp] theorem areTwins_iff (G : SimpleGraph V) (u v : V) :
    AreTwins G u v ↔ u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u} := by
  rfl

/-- Twin vertices are distinct. -/
theorem AreTwins.ne {u v : V} (h : AreTwins G u v) : u ≠ v := by
  exact h.1

/-- Symmetry of the twin relation. -/
theorem AreTwins.symm {u v : V} (h : AreTwins G u v) : AreTwins G v u := by
  exact ⟨h.1.symm, h.2.symm⟩

/-- Twin vertices have identical adjacencies to every third vertex `w ∉ {u, v}`. -/
theorem AreTwins.adj_iff_of_ne {u v w : V} (h : AreTwins G u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    G.Adj u w ↔ G.Adj v w := by
  have heq : w ∈ G.neighborSet u \ {v} ↔ w ∈ G.neighborSet v \ {u} := by rw [h.2]
  simpa [mem_neighborSet, hwu, hwv] using heq

private lemma AreTwins.edist_le_of_ne {u v s : V} (h : AreTwins G u v) (hsu : s ≠ u)
    (hsv : s ≠ v) : G.edist s v ≤ G.edist s u := by
  rw [edist_comm (u := s) (v := v), edist_comm (u := s) (v := u)]; refine le_iInf fun q ↦ ?_
  cases q with
  | nil => exact (hsu rfl).elim
  | @cons _ x _ hadj q' =>
    by_cases hxv : x = v
    · subst hxv; exact (edist_le q').trans (Nat.cast_le.mpr (by simp))
    · exact edist_le (Walk.cons ((h.adj_iff_of_ne (G.ne_of_adj hadj).symm hxv).mp hadj) q')

/-- Any vertex `s ∉ {u, v}` has equal extended distance to twin vertices `u` and `v`. -/
theorem AreTwins.edist_eq_of_ne {u v s : V} (h : AreTwins G u v) (hsu : s ≠ u) (hsv : s ≠ v) :
    G.edist s u = G.edist s v := by
  exact le_antisymm (h.symm.edist_le_of_ne hsv hsu) (h.edist_le_of_ne hsu hsv)

/-- Any vertex `s ∉ {u, v}` has equal distance to twin vertices `u` and `v`. -/
theorem AreTwins.dist_eq_of_ne {u v s : V} (h : AreTwins G u v) (hsu : s ≠ u) (hsv : s ≠ v) :
    G.dist s u = G.dist s v := by
  have he := h.edist_eq_of_ne hsu hsv
  by_cases hru : G.Reachable s u
  · have hrv : G.Reachable s v :=
      edist_ne_top_iff_reachable.mp (he ▸ edist_ne_top_iff_reachable.mpr hru)
    exact Nat.cast_injective (hru.coe_dist_eq_edist.trans (he.trans hrv.coe_dist_eq_edist.symm))
  · have hrv : ¬ G.Reachable s v := fun hrv ↦
      hru (edist_ne_top_iff_reachable.mp (he.symm ▸ edist_ne_top_iff_reachable.mpr hrv))
    rw [dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hru),
      dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hrv)]

/-- Every metric generator (resolving set) of `G` contains at least one vertex of any twin
pair. -/
theorem AreTwins.mem_left_or_right_of_isMetricGenerator {u v : V} (h : AreTwins G u v)
    {S : Set V} (hS : G.IsMetricGenerator S) : u ∈ S ∨ v ∈ S := by
  by_contra hnot; push Not at hnot; obtain ⟨s, hsS, hne⟩ := hS h.ne
  exact hne (h.edist_eq_of_ne (fun heq ↦ hnot.1 (heq ▸ hsS)) (fun heq ↦ hnot.2 (heq ▸ hsS)))

end Twins

/-! ### 2. Resolving Vertices on Shortest Walks -/

section ShortestWalk

variable {V : Type*} {G : SimpleGraph V}

private lemma dist_takeUntil_and_dropUntil_of_length_eq_dist {u v x : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) (hx : x ∈ p.support) :
    let _ : DecidableEq V := Classical.decEq V
    G.dist u x = (p.takeUntil x hx).length ∧ G.dist v x = (p.dropUntil x hx).length := by
  classical
  have hlen : (p.takeUntil x hx).length + (p.dropUntil x hx).length = G.dist u v := by
    rw [← Walk.length_append, Walk.take_spec p hx, hp]
  have h1 := dist_le (p.takeUntil x hx)
  have h2 : G.dist v x ≤ (p.dropUntil x hx).length :=
    dist_comm (u := v) (v := x) ▸ dist_le (p.dropUntil x hx)
  have htri : G.dist u v ≤ G.dist u x + G.dist v x :=
    dist_comm (u := v) (v := x) ▸ (p.takeUntil x hx).reachable.dist_triangle_left v
  omega

/-- If `s` and `t` are two distinct vertices on a shortest walk between `u` and `v`, then at
least one of `s` or `t` has different distances to `u` and `v`. -/
theorem ne_dist_or_ne_dist_of_length_eq_dist {u v s t : V} {p : G.Walk u v}
    (hp : p.length = G.dist u v) (hs : s ∈ p.support) (ht : t ∈ p.support) (hst : s ≠ t) :
    G.dist u s ≠ G.dist v s ∨ G.dist u t ≠ G.dist v t := by
  classical
  obtain ⟨hsu, hsv⟩ := dist_takeUntil_and_dropUntil_of_length_eq_dist hp hs
  obtain ⟨htu, htv⟩ := dist_takeUntil_and_dropUntil_of_length_eq_dist hp ht
  have hlen_s : G.dist u s + G.dist v s = G.dist u v := by
    rw [hsu, hsv, ← Walk.length_append, Walk.take_spec, hp]
  have hlen_t : G.dist u t + G.dist v t = G.dist u v := by
    rw [htu, htv, ← Walk.length_append, Walk.take_spec, hp]
  by_contra hnot; push Not at hnot
  have hpos : 0 < G.dist s t := (Walk.reachable_of_mem_support hs ht).pos_dist_of_ne hst
  have ht_split : t ∈ (p.takeUntil s hs).support ∨ t ∈ (p.dropUntil s hs).support := by
    rwa [← Walk.mem_support_append_iff, Walk.take_spec p hs]
  rcases ht_split with ht₁ | ht₂
  · have hlen_take : (p.takeUntil s hs).length = ((p.takeUntil s hs).takeUntil t ht₁).length +
        ((p.takeUntil s hs).dropUntil t ht₁).length := by rw [← Walk.length_append, Walk.take_spec]
    have ht_eq : (p.takeUntil t ht).length = ((p.takeUntil s hs).takeUntil t ht₁).length := by
      rw [Walk.takeUntil_takeUntil]
    have hts : G.dist s t ≤ ((p.takeUntil s hs).dropUntil t ht₁).length :=
      dist_comm (u := s) (v := t) ▸ dist_le _
    have htri : G.dist u s ≤ G.dist u t + G.dist s t := dist_comm (u := s) (v := t) ▸
      (Walk.reachable_of_mem_support hs ht).symm.dist_triangle_right u
    omega
  · have hlen_drop : (p.dropUntil s hs).length = ((p.dropUntil s hs).takeUntil t ht₂).length +
        ((p.dropUntil s hs).dropUntil t ht₂).length := by rw [← Walk.length_append, Walk.take_spec]
    have hst : G.dist s t ≤ ((p.dropUntil s hs).takeUntil t ht₂).length := dist_le _
    have hvt : G.dist v t ≤ ((p.dropUntil s hs).dropUntil t ht₂).length :=
      dist_comm (u := v) (v := t) ▸ dist_le _
    have htri : G.dist v s ≤ G.dist s t + G.dist v t := by
      rw [dist_comm (u := v) (v := s), dist_comm (u := v) (v := t)]
      exact (Walk.reachable_of_mem_support hs ht).dist_triangle_left v
    omega

/-- Extended-distance version of `ne_dist_or_ne_dist_of_length_eq_dist`. -/
theorem ne_edist_or_ne_edist_of_length_eq_edist {u v s t : V} {p : G.Walk u v}
    (hp : (p.length : ℕ∞) = G.edist u v) (hs : s ∈ p.support) (ht : t ∈ p.support)
    (hst : s ≠ t) : G.edist u s ≠ G.edist v s ∨ G.edist u t ≠ G.edist v t := by
  have hpdist : p.length = G.dist u v := by
    rw [← p.reachable.coe_dist_eq_edist] at hp; exact Nat.cast_injective hp
  have hus := (Walk.reachable_of_mem_support p.start_mem_support hs).coe_dist_eq_edist
  have hvs := (Walk.reachable_of_mem_support p.end_mem_support hs).coe_dist_eq_edist
  have hut := (Walk.reachable_of_mem_support p.start_mem_support ht).coe_dist_eq_edist
  have hvt := (Walk.reachable_of_mem_support p.end_mem_support ht).coe_dist_eq_edist
  rw [← hus, ← hvs, ← hut, ← hvt, Nat.cast_injective.ne_iff, Nat.cast_injective.ne_iff]
  exact ne_dist_or_ne_dist_of_length_eq_dist hpdist hs ht hst

end ShortestWalk

/-! ### 3. Resolving Sets on Isometric Cycles -/

section IsometricCycle

variable {V : Type*} {G : SimpleGraph V}

/-- Cyclic distance between indices `i, j : Fin m` on an `m`-cycle. -/
def cycDist (m : ℕ) (i j : Fin m) : ℕ := min (j - i).val (i - j).val

/-- Definitional expansion of `cycDist`. -/
theorem cycDist_def (m : ℕ) (i j : Fin m) :
    cycDist m i j = min (j - i).val (i - j).val := by
  rfl

@[simp] theorem cycDist_self (m : ℕ) (i : Fin m) : cycDist m i i = 0 := by
  cases m with | zero => exact i.elim0 | succ _ => simp [cycDist]

/-- Symmetry of cyclic index distance. -/
theorem cycDist_comm (m : ℕ) (i j : Fin m) : cycDist m i j = cycDist m j i := by
  rw [cycDist_def, cycDist_def, min_comm]

/-- Formula for `cycDist m i j` when `i ≤ j`. -/
theorem cycDist_eq_of_le {m : ℕ} {i j : Fin m} (hij : i ≤ j) :
    cycDist m i j = min (j.1 - i.1) (m - j.1 + i.1) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [cycDist, Fin.sub_val_of_le hij]; by_cases heq : i = j
    · subst heq; simp
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne hij heq)]; congr 1; omega

private lemma cycDist_val_eq {m : ℕ} (i j : Fin m) :
    cycDist m i j =
      if i ≤ j then min (j.1 - i.1) (m - j.1 + i.1) else min (i.1 - j.1) (m - i.1 + j.1) := by
  split_ifs with h
  · exact cycDist_eq_of_le h
  · rw [cycDist_comm, cycDist_eq_of_le (le_of_not_ge h)]

private lemma cycDist_eq_zero_iff {m : ℕ} (i j : Fin m) : cycDist m i j = 0 ↔ i = j := by
  rw [cycDist_val_eq]; split_ifs with h
  · exact ⟨fun _ ↦ Fin.ext (by omega), fun heq ↦ by subst heq; simp⟩
  · exact ⟨fun _ ↦ by exfalso; omega, fun heq ↦ absurd (heq ▸ le_rfl) h⟩

/-- Distinct indices in `Fin m` have positive cyclic distance. -/
theorem cycDist_pos_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) : 0 < cycDist m i j := by
  exact Nat.pos_of_ne_zero (fun h ↦ hij ((cycDist_eq_zero_iff i j).mp h))

/-- Under an isometric `Fin m` indexing of a cycle in `G`, graph distance equals `cycDist`. -/
theorem cycDist_eq_dist {m : ℕ} {v : Fin m → V}
    (hdist : ∀ i j : Fin m, i ≤ j → G.dist (v i) (v j) = min (j.1 - i.1) (m - j.1 + i.1))
    (i j : Fin m) : G.dist (v i) (v j) = cycDist m i j := by
  rcases le_total i j with hij | hji
  · rw [hdist i j hij, cycDist_eq_of_le hij]
  · rw [dist_comm, hdist j i hji, cycDist_comm, cycDist_eq_of_le hji]

/-- Cyclic index distance on `Fin m` is at most `m / 2`. -/
theorem cycDist_le_half {m : ℕ} (i j : Fin m) : cycDist m i j ≤ m / 2 := by
  rw [cycDist_val_eq]; split_ifs <;> omega

/-- Triangle inequality for `cycDist`. -/
theorem cycDist_triangle {m : ℕ} (i k j : Fin m) :
    cycDist m i j ≤ cycDist m i k + cycDist m k j := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    have hval : ∀ x y : Fin (m + 1), (x + y).val ≤ x.val + y.val :=
      fun x y ↦ Fin.val_add x y ▸ Nat.mod_le _ _
    have h1 := (show j - i = (k - i) + (j - k) by abel) ▸ hval (k - i) (j - k)
    have h2 := (show i - j = (i - k) + (k - j) by abel) ▸ hval (i - k) (k - j)
    have h3 : (j - i).val ≤ (i - k).val + (j - k).val ∨
        (i - j).val ≤ (i - k).val + (j - k).val := by
      rcases le_total (i - k) (j - k) with h | h
      · exact Or.inl (by rw [show j - i = (j - k) - (i - k) by abel, Fin.sub_val_of_le h]; omega)
      · exact Or.inr (by rw [show i - j = (i - k) - (j - k) by abel, Fin.sub_val_of_le h]; omega)
    have h4 : (j - i).val ≤ (k - i).val + (k - j).val ∨
        (i - j).val ≤ (k - i).val + (k - j).val := by
      rcases le_total (k - j) (k - i) with h | h
      · exact Or.inl (by rw [show j - i = (k - i) - (k - j) by abel, Fin.sub_val_of_le h]; omega)
      · exact Or.inr (by rw [show i - j = (k - j) - (k - i) by abel, Fin.sub_val_of_le h]; omega)
    simp only [cycDist]; omega

/-- Translation invariance of `cycDist` on `Fin m`. -/
theorem cycDist_shift {m : ℕ} (i j k : Fin m) :
    cycDist m (i - k) (j - k) = cycDist m i j := by
  cases m with | zero => exact i.elim0 | succ _ => simp [cycDist]

private lemma cycDist_zero {m : ℕ} (a : Fin (m + 1)) :
    cycDist (m + 1) a 0 = if a.1 = 0 then 0 else min a.1 (m + 1 - a.1) := by
  split_ifs with h
  · rw [show a = 0 from Fin.ext h, cycDist_self]
  · rw [cycDist_val_eq]; have hnot : ¬ a ≤ 0 := fun hle ↦ h (by simp [Fin.le_zero_iff.mp hle])
    simp [hnot]

/-- Two-sided sum bounds for `cycDist` to an antipodal or near-antipodal pair on `Fin m`. -/
theorem cycDist_sum_of_dist_eq_half {m : ℕ} (hm : 3 ≤ m) {a b : Fin m}
    (hab : cycDist m a b = m / 2) (w : Fin m) :
    m / 2 ≤ cycDist m w a + cycDist m w b ∧ cycDist m w a + cycDist m w b ≤ m / 2 + m % 2 := by
  refine ⟨by rw [← hab, cycDist_comm m w a]; exact cycDist_triangle a w b, ?_⟩
  cases m with
  | zero => omega
  | succ m =>
    let p := b - a; let q := w - a
    have hp : cycDist (m + 1) 0 p = (m + 1) / 2 := by
      simpa [sub_self, p] using (cycDist_shift a b a).trans hab
    rw [show cycDist (m + 1) w a = cycDist (m + 1) q 0 by
        simpa [sub_self, q] using (cycDist_shift w a a).symm,
      show cycDist (m + 1) w b = cycDist (m + 1) q p from (cycDist_shift w b a).symm,
      cycDist_zero q, cycDist_val_eq q p]
    rw [cycDist_eq_of_le (Fin.zero_le p)] at hp
    have h0p : (0 : Fin (m + 1)).1 = 0 := rfl
    have hplt := p.isLt; have hqlt := q.isLt; split_ifs <;> omega

private lemma cycDist_eq_cycDist_unique_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {iu iw s₁ s₂ : Fin m} (hi : iu ≠ iw) (hs₁ : cycDist m s₁ iu = cycDist m s₁ iw)
    (hs₂ : cycDist m s₂ iu = cycDist m s₂ iw) : s₁ = s₂ := by
  cases m with
  | zero => omega
  | succ m =>
    have hadd : ∀ s : Fin (m + 1), cycDist (m + 1) s iu = cycDist (m + 1) s iw →
        (s - iu) + (s - iw) = 0 := fun s hs ↦ Fin.ext <| by
      let a := s - iu; let b := s - iw
      have hab : a.1 ≠ b.1 := fun heq ↦ hi (sub_right_injective (Fin.ext heq))
      have ha0 : cycDist (m + 1) s iu = cycDist (m + 1) a 0 := by
        simpa [a] using (cycDist_shift s iu iu).symm
      have hb0 : cycDist (m + 1) s iw = cycDist (m + 1) b 0 := by
        simpa [b] using (cycDist_shift s iw iw).symm
      rw [ha0, hb0, cycDist_zero a, cycDist_zero b] at hs
      have ha_lt := a.isLt; have hb_lt := b.isLt; rcases hodd with ⟨k, hk⟩
      have hsum : a.1 + b.1 = m + 1 := by split_ifs at hs <;> omega
      rw [Fin.val_add, hsum, Nat.mod_self, Fin.val_zero]
    have hdouble : (s₁ - s₂) + (s₁ - s₂) = 0 := by
      calc (s₁ - s₂) + (s₁ - s₂)
          = ((s₁ - iu) + (s₁ - iw)) - ((s₂ - iu) + (s₂ - iw)) := by abel
        _ = 0 := by rw [hadd s₁ hs₁, hadd s₂ hs₂, sub_self]
    have hval := congrArg Fin.val hdouble; rw [Fin.val_add, Fin.val_zero] at hval
    rcases hodd with ⟨k, hk⟩; rcases Nat.dvd_of_mod_eq_zero hval with ⟨t, ht⟩
    have ht_lt : t < 2 := by nlinarith [(s₁ - s₂).isLt]
    exact sub_eq_zero.mp (Fin.ext (by rw [Fin.val_zero]; interval_cases t <;> omega))

private lemma cycDist_three_ne_of_lt {m : ℕ} {a b c jy : Fin (m + 1)}
    (hjy0 : jy ≠ 0) (hab : a < b) (hbc : b < c)
    (h1 : cycDist (m + 1) a 0 = cycDist (m + 1) a jy)
    (h2 : cycDist (m + 1) b 0 = cycDist (m + 1) b jy)
    (h3 : cycDist (m + 1) c 0 = cycDist (m + 1) c jy) : False := by
  have hnz : ∀ {j : Fin (m + 1)},
      cycDist (m + 1) j 0 = cycDist (m + 1) j jy → j ≠ 0 ∧ j ≠ jy := fun {j} hj ↦
    ⟨fun h0 ↦ hjy0 ((cycDist_eq_zero_iff 0 jy).mp (by simpa [h0, cycDist_self] using hj.symm)).symm,
     fun h0 ↦ hjy0 ((cycDist_eq_zero_iff jy 0).mp (by simpa [h0, cycDist_self] using hj))⟩
  obtain ⟨ha0, hay⟩ := hnz h1; obtain ⟨_, hby⟩ := hnz h2; obtain ⟨_, hcy⟩ := hnz h3
  rw [cycDist_zero a, cycDist_val_eq a jy] at h1; rw [cycDist_zero b, cycDist_val_eq b jy] at h2
  rw [cycDist_zero c, cycDist_val_eq c jy] at h3
  have ha_pos := Fin.pos_iff_ne_zero.mpr ha0; have hy_pos := Fin.pos_iff_ne_zero.mpr hjy0
  have hlt1 : a.1 < b.1 := hab; have hlt2 : b.1 < c.1 := hbc
  have hya : jy.1 ≠ a.1 := fun h ↦ hay (Fin.ext h.symm)
  have hyb : jy.1 ≠ b.1 := fun h ↦ hby (Fin.ext h.symm)
  have hyc : jy.1 ≠ c.1 := fun h ↦ hcy (Fin.ext h.symm)
  have hy_lt := jy.isLt; have hc_lt := c.isLt; split_ifs at h1 h2 h3 <;> omega

private lemma cycDist_three_ne_of_eq {m : ℕ} {j₁ j₂ j₃ jy : Fin (m + 1)}
    (hjy0 : jy ≠ 0) (hj12 : j₁ ≠ j₂) (hj13 : j₁ ≠ j₃) (hj23 : j₂ ≠ j₃)
    (h1 : cycDist (m + 1) j₁ 0 = cycDist (m + 1) j₁ jy)
    (h2 : cycDist (m + 1) j₂ 0 = cycDist (m + 1) j₂ jy)
    (h3 : cycDist (m + 1) j₃ 0 = cycDist (m + 1) j₃ jy) : False := by
  rcases lt_or_gt_of_ne hj12 with h12 | h21 <;> rcases lt_or_gt_of_ne hj13 with h13 | h31 <;>
    rcases lt_or_gt_of_ne hj23 with h23 | h32
  · exact cycDist_three_ne_of_lt hjy0 h12 h23 h1 h2 h3
  · exact cycDist_three_ne_of_lt hjy0 h13 h32 h1 h3 h2
  · exact absurd (lt_trans h12 h23) (lt_asymm h31)
  · exact cycDist_three_ne_of_lt hjy0 h31 h12 h3 h1 h2
  · exact cycDist_three_ne_of_lt hjy0 h21 h13 h2 h1 h3
  · exact absurd (lt_trans h21 h13) (lt_asymm h32)
  · exact cycDist_three_ne_of_lt hjy0 h23 h31 h2 h3 h1
  · exact cycDist_three_ne_of_lt hjy0 h32 h21 h3 h2 h1

/-- Any three vertices on an isometric cycle of length at least `3` resolve the cycle (`Set`
version). -/
theorem resolves_range_of_cycle_dist {m : ℕ} (hm : 3 ≤ m) {v : Fin m → V}
    (hdist : ∀ i j : Fin m, i ≤ j → G.dist (v i) (v j) = min (j.1 - i.1) (m - j.1 + i.1))
    {S : Set V} (hSsub : S ⊆ Set.range v) (hScard : 3 ≤ S.ncard) :
    ∀ x ∈ Set.range v, ∀ y ∈ Set.range v, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y := by
  classical
  have hSfin : S.Finite := (Set.finite_range v).subset hSsub
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23⟩ := Finset.two_lt_card.mp
    (by rwa [Set.ncard_eq_toFinset_card S hSfin] at hScard)
  rw [Set.Finite.mem_toFinset] at hs₁ hs₂ hs₃
  obtain ⟨i₁, rfl⟩ := hSsub hs₁; obtain ⟨i₂, rfl⟩ := hSsub hs₂; obtain ⟨i₃, rfl⟩ := hSsub hs₃
  rintro x ⟨ix, rfl⟩ y ⟨iy, rfl⟩ hxy; by_contra hnot; push Not at hnot
  have hcyc : ∀ s : Fin m, v s ∈ S → cycDist m s ix = cycDist m s iy := fun s hs ↦ by
    rw [← cycDist_eq_dist hdist, ← cycDist_eq_dist hdist]; exact hnot (v s) hs
  have h1 := hcyc i₁ hs₁; have h2 := hcyc i₂ hs₂; have h3 := hcyc i₃ hs₃
  cases m with
  | zero => omega
  | succ m =>
    rw [← cycDist_shift i₁ ix ix, ← cycDist_shift i₁ iy ix] at h1
    rw [← cycDist_shift i₂ ix ix, ← cycDist_shift i₂ iy ix] at h2
    rw [← cycDist_shift i₃ ix ix, ← cycDist_shift i₃ iy ix] at h3
    simp only [sub_self] at h1 h2 h3
    exact cycDist_three_ne_of_eq (sub_ne_zero.mpr (fun h ↦ hxy (congrArg v h.symm)))
      (fun h ↦ h12 (congrArg v (sub_left_injective h)))
      (fun h ↦ h13 (congrArg v (sub_left_injective h)))
      (fun h ↦ h23 (congrArg v (sub_left_injective h))) h1 h2 h3

/-- Any three vertices on an isometric cycle of length at least `3` resolve the cycle (`Finset`
version). -/
theorem resolves_range_of_cycle_dist_finset {m : ℕ} (hm : 3 ≤ m) {v : Fin m → V}
    (hdist : ∀ i j : Fin m, i ≤ j → G.dist (v i) (v j) = min (j.1 - i.1) (m - j.1 + i.1))
    {S : Finset V} (hSsub : (S : Set V) ⊆ Set.range v) (hScard : 3 ≤ S.card) :
    ∀ x ∈ Set.range v, ∀ y ∈ Set.range v, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y := by
  exact resolves_range_of_cycle_dist hm hdist hSsub (by simpa [Set.ncard_coe_finset] using hScard)

/-- Any pair of distinct vertices on an isometric odd cycle resolves the cycle. -/
theorem resolves_range_of_odd_cycle_dist {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {v : Fin m → V}
    (hdist : ∀ i j : Fin m, i ≤ j → G.dist (v i) (v j) = min (j.1 - i.1) (m - j.1 + i.1))
    {s t u w : V} (hs : s ∈ Set.range v) (ht : t ∈ Set.range v) (hst : s ≠ t)
    (hu : u ∈ Set.range v) (hw : w ∈ Set.range v) (huw : u ≠ w) :
    G.dist s u ≠ G.dist s w ∨ G.dist t u ≠ G.dist t w := by
  obtain ⟨is, rfl⟩ := hs; obtain ⟨it, rfl⟩ := ht
  obtain ⟨iu, rfl⟩ := hu; obtain ⟨iw, rfl⟩ := hw
  by_contra hnot; push Not at hnot
  rw [cycDist_eq_dist hdist, cycDist_eq_dist hdist,
    cycDist_eq_dist hdist, cycDist_eq_dist hdist] at hnot
  exact hst (congrArg v (cycDist_eq_cycDist_unique_of_odd hm hodd
    (fun h ↦ huw (congrArg v h)) hnot.1 hnot.2))

end IsometricCycle

/-! ### 4. Connected Components Outside a Vertex and Resolving Sets -/

section CutVertexComponents

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_adj_mem_supp_induce_compl (hG : G.Connected) (u : V)
    (c : (G.induce ({u}ᶜ : Set V)).ConnectedComponent) :
    ∃ v : ({u}ᶜ : Set V), v ∈ c.supp ∧ G.Adj u v.1 := by
  obtain ⟨x, hx⟩ := c.nonempty_supp; obtain ⟨p, hp⟩ := (hG u x.1).exists_isPath
  have haux : ∀ {y : V} (p : G.Walk u y), p.IsPath → y = x.1 →
      ∃ v : ({u}ᶜ : Set V), v ∈ c.supp ∧ G.Adj u v.1 := fun p hp hy ↦ by
    cases p with
    | nil => exact (x.2 hy.symm).elim
    | @cons _ v _ hadj q =>
      subst hy
      have hq_compl : ∀ z ∈ q.support, z ∈ ({u}ᶜ : Set V) := fun z hz hzu ↦
        ((Walk.cons_isPath_iff hadj q).mp hp).2 (hzu ▸ hz)
      have hv_compl : v ∈ ({u}ᶜ : Set V) := hq_compl v q.start_mem_support
      refine ⟨⟨v, hv_compl⟩, ?_, hadj⟩
      rw [c.mem_supp_iff, ConnectedComponent.sound (q.induce ({u}ᶜ) hq_compl).reachable]
      exact (c.mem_supp_iff x).mp hx
  exact haux p hp rfl

/-- At most one connected component of `G \ {u}` is disjoint from a resolving set `S` of a
connected graph `G`. -/
theorem connectedComponent_induce_compl_eq_of_disjoint (hG : G.Connected) (u : V)
    {S : Set V} (hS : G.IsMetricGenerator S)
    {c₁ c₂ : (G.induce ({u}ᶜ : Set V)).ConnectedComponent}
    (hc₁ : Disjoint c₁.supp (Subtype.val ⁻¹' S))
    (hc₂ : Disjoint c₂.supp (Subtype.val ⁻¹' S)) : c₁ = c₂ := by
  by_contra hne
  obtain ⟨v₁, hv₁_supp, hadj₁⟩ := exists_adj_mem_supp_induce_compl hG u c₁
  obtain ⟨v₂, hv₂_supp, hadj₂⟩ := exists_adj_mem_supp_induce_compl hG u c₂
  have hv12 : v₁.1 ≠ v₂.1 := fun heq ↦ hne <| by
    rw [← (c₁.mem_supp_iff v₁).mp hv₁_supp, Subtype.ext heq, (c₂.mem_supp_iff v₂).mp hv₂_supp]
  obtain ⟨s, hsS, hdist_ne⟩ := (hG.isMetricGenerator_iff_dist S).mp hS hv12
  have hsu : s ≠ u := fun heq ↦ hdist_ne <| by
    subst heq; rw [dist_eq_one_iff_adj.mpr hadj₁, dist_eq_one_iff_adj.mpr hadj₂]
  have hdist_eq : ∀ (c : (G.induce ({u}ᶜ : Set V)).ConnectedComponent)
      (_ : Disjoint c.supp (Subtype.val ⁻¹' S)) (v : ({u}ᶜ : Set V)),
      v ∈ c.supp → G.Adj u v.1 → G.dist s v.1 = G.dist s u + 1 := fun c hc v hv_supp hadj ↦ by
    classical
    apply le_antisymm
    · exact hG.dist_triangle.trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj])
    · obtain ⟨q, -, hq⟩ := (hG s v.1).exists_path_of_dist
      have huq : u ∈ q.support := by_contra fun hnot ↦ by
        have hq_compl : ∀ z ∈ q.support, z ∈ ({u}ᶜ : Set V) := fun z hz hzu ↦ hnot (hzu ▸ hz)
        have hs_supp : (⟨s, hsu⟩ : ({u}ᶜ : Set V)) ∈ c.supp := by
          rw [c.mem_supp_iff, ConnectedComponent.sound (q.induce ({u}ᶜ) hq_compl).reachable]
          exact (c.mem_supp_iff v).mp hv_supp
        exact Set.disjoint_left.mp hc hs_supp hsS
      have hlen : q.length = (q.takeUntil u huq).length + (q.dropUntil u huq).length := by
        rw [← Walk.length_append, Walk.take_spec]
      have h1 : G.dist s u ≤ (q.takeUntil u huq).length := dist_le _
      have h2 : 1 ≤ (q.dropUntil u huq).length :=
        dist_eq_one_iff_adj.mpr hadj ▸ dist_le (q.dropUntil u huq)
      omega
  exact hdist_ne ((hdist_eq c₁ hc₁ v₁ hv₁_supp hadj₁).trans
    (hdist_eq c₂ hc₂ v₂ hv₂_supp hadj₂).symm)

end CutVertexComponents

end Papers.arxiv_2111_07845
